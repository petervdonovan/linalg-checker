//! Suffix correspondence at child positions. Position zero is the root,
//! field (r,p) is 1 + r*width + p, and the final position is exhaustion.
use super::*;

struct Position {
    present: Bool,
    transparent: Bool,
    compound: Bool,
    header: Vec<Bool>,
}

struct Positions {
    positions: Vec<Position>, // excludes the sentinel
    edges: Edges,
    width: usize,
}

// A well-formed position has at most one selected constructor. Its binary
// index makes header comparison independent of the size of the one-hot tag.
fn tag_index(tags: &[Bool]) -> Vec<Bool> {
    (0..tags.len().ilog2() + 1)
        .map(|b| {
            Bool::or(
                &tags
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| i & (1 << b) != 0)
                    .map(|(_, tag)| tag.clone())
                    .collect::<Vec<_>>(),
            )
        })
        .collect()
}

impl Positions {
    fn new(tree: &Tree, syntax: &Syntax) -> Self {
        let edges = tree.layout().edges;
        let rows = &tree.rows;
        let width = syntax.width;
        let heads: Vec<_> = rows.iter().map(|r| tag_index(&r.tag)).collect();
        let associative = super::super::assoc::associative_heads(syntax);
        let eligible: Vec<_> = rows
            .iter()
            .map(|r| {
                Bool::and(&[
                    Bool::or(&r.fields[1]),
                    Bool::or(&associative.map(|h| r.tag[h].clone())),
                ])
            })
            .collect();
        let position = |field: &Label, head: &[Bool], transparent| {
            let mut header = tag_index(&field[..=syntax.leaves.len()]);
            header.extend_from_slice(&field[syntax.leaves.len() + 1..]); // literal payload
            header.extend(
                head.iter()
                    .map(|bit| Bool::and(&[field[0].clone(), bit.clone()])),
            );
            Position {
                present: Bool::or(field),
                compound: field[0].clone(),
                transparent,
                header,
            }
        };
        let zero_head = vec![Bool::from_bool(false); syntax.heads.len().ilog2() as usize + 1];
        let mut positions = vec![position(
            &tree.root,
            heads.first().unwrap_or(&zero_head),
            Bool::from_bool(false),
        )];
        for (r, row) in rows.iter().enumerate() {
            for (p, field) in row.fields.iter().enumerate() {
                let targets = &edges[r][p];
                let head: Vec<_> = (0..zero_head.len())
                    .map(|b| {
                        Bool::or(
                            &(r + 1..rows.len())
                                .map(|j| Bool::and(&[targets[j].clone(), heads[j][b].clone()]))
                                .collect::<Vec<_>>(),
                        )
                    })
                    .collect();
                let transparent = Bool::and(&[
                    eligible[r].clone(),
                    selected_match(targets, &eligible),
                    same_label(&heads[r], &head),
                ]);
                positions.push(position(field, &head, transparent));
            }
        }
        Self {
            positions,
            edges,
            width,
        }
    }

    // For fixed values of the other grid coordinate, compute both one-sided
    // lookups. The unique incoming edge supplies the continuation of a row.
    fn shifts(&self, values: &[Bool]) -> (Vec<Bool>, Vec<Bool>) {
        let end = values.last().unwrap();
        let mut after = vec![end.clone()]; // after the root
        let field = |r: usize, p: usize| 1 + r * self.width + p;
        for (r, fields) in self.edges.iter().enumerate() {
            let tail = if r == 0 {
                end.clone()
            } else {
                let mut choices = Vec::new();
                for (i, parent) in self.edges[..r].iter().enumerate() {
                    for (p, targets) in parent.iter().enumerate() {
                        choices.push(Bool::and(&[targets[r].clone(), after[field(i, p)].clone()]));
                    }
                }
                Bool::or(&choices)
            };
            for p in 0..fields.len() {
                let sibling = field(r, p + 1);
                after.push(if p + 1 < self.width {
                    self.positions[sibling].present.ite(&values[sibling], &tail)
                } else {
                    tail.clone()
                });
            }
        }
        let first: Vec<_> = (0..self.edges.len())
            .map(|r| {
                let i = field(r, 0);
                Bool::and(&[self.positions[i].present.clone(), values[i].clone()])
            })
            .collect();
        let has_first: Vec<_> = (0..self.edges.len())
            .map(|r| self.positions[field(r, 0)].present.clone())
            .collect();
        let mut next = vec![if first.is_empty() {
            end.clone()
        } else {
            has_first[0].ite(&first[0], end)
        }];
        for (r, fields) in self.edges.iter().enumerate() {
            for (p, targets) in fields.iter().enumerate() {
                next.push(
                    selected_match(targets, &has_first)
                        .ite(&selected_match(targets, &first), &after[field(r, p)]),
                );
            }
        }
        next.push(end.clone());
        after.push(end.clone());
        (next, after)
    }
}

impl Tree {
    pub(in super::super) fn constrain_assoc(
        &self,
        result: &Tree,
        s: &Syntax,
        solver: &Solver,
        guard: &Bool,
    ) {
        if self.capacity().max(result.capacity()) < 2 {
            solver.assert(guard.not());
            return;
        }
        let left = Positions::new(self, s);
        let right = Positions::new(result, s);
        // Distinct trees with the same flattened form differ at a nested
        // associative occurrence on at least one side.
        solver.assert(
            guard.implies(Bool::or(
                &left
                    .positions
                    .iter()
                    .chain(&right.positions)
                    .map(|p| &p.transparent)
                    .collect::<Vec<_>>(),
            )),
        );
        let (m, n) = (left.positions.len(), right.positions.len());
        let grid: Vec<Vec<_>> = (0..=m)
            .map(|_| (0..=n).map(|_| Bool::fresh_const("assoc_suffix")).collect())
            .collect();
        // Every transparent node has at least two children, hence its suffix
        // contains a retained occurrence. Only two exhausted suffixes match.
        for row in &grid[..m] {
            solver.assert(row[n].not());
        }
        for bit in &grid[m][..n] {
            solver.assert(bit.not());
        }
        solver.assert(&grid[m][n]);
        let columns: Vec<_> = (0..=n)
            .map(|j| left.shifts(&grid.iter().map(|row| row[j].clone()).collect::<Vec<_>>()))
            .collect();
        for (i, x) in left.positions.iter().enumerate() {
            let left_next: Vec<_> = columns.iter().map(|(next, _)| next[i].clone()).collect();
            let left_after: Vec<_> = columns.iter().map(|(_, after)| after[i].clone()).collect();
            let (both_next, _) = right.shifts(&left_next);
            let (_, both_after) = right.shifts(&left_after);
            let (right_next, _) = right.shifts(&grid[i]);
            for (j, right_position) in right.positions.iter().enumerate() {
                let retained = Bool::and(&[
                    same_label(&x.header, &right_position.header),
                    both_next[j].clone(),
                    x.compound.implies(&both_after[j]),
                ]);
                let matches = x.transparent.ite(
                    &left_next[j],
                    &right_position.transparent.ite(&right_next[j], &retained),
                );
                let cell = Bool::and(&[x.present.clone(), right_position.present.clone(), matches]);
                solver.assert(guard.implies(grid[i][j].eq(cell)));
            }
        }
        solver.assert(guard.implies(Bool::and(&[grid[0][0].clone(), self.same(result).not()])));
    }
}
