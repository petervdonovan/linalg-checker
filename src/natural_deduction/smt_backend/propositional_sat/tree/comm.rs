//! A single permutation per source occurrence, shared across every candidate
//! result row. Both the inline label and the original child edge use that pick.
use super::*;

fn permute(picks: &[Bool], fields: &[Vec<Bool>]) -> Vec<Bool> {
    (0..fields[0].len())
        .map(|b| {
            Bool::or(
                &picks
                    .iter()
                    .zip(fields)
                    .map(|(pick, field)| Bool::and(&[pick, &field[b]]))
                    .collect::<Vec<_>>(),
            )
        })
        .collect()
}

impl Tree {
    pub(in super::super) fn constrain_comm(
        &self,
        result: &Tree,
        s: &Syntax,
        solver: &Solver,
        guard: &Bool,
    ) {
        if self.rows.is_empty() || result.rows.is_empty() {
            solver.assert(guard.not());
            return;
        }
        let source_layout = self.layout();
        let result_layout = result.layout();
        // A permutation preserves the number of compound occurrences. The end
        // of the root interval gives that count in the original preorder.
        if self.capacity() == result.capacity() {
            solver
                .assert(guard.implies(same_label(&source_layout.ends[0], &result_layout.ends[0])));
        }
        solver.assert(guard.implies(same_label(&self.rows[0].tag, &result.rows[0].tag)));
        let source_edges = source_layout.edges;
        let result_edges = result_layout.edges;
        let heads = super::super::comm::heads(s);
        let mut grid = vec![Vec::new(); self.capacity()];
        for i in (0..self.capacity()).rev() {
            let row = &self.rows[i];
            let allowed = Bool::or(&heads.map(|h| &row.tag[h]));
            let enabled: Vec<_> = row
                .fields
                .iter()
                .map(|f| Bool::and(&[guard, &Bool::or(f)]))
                .collect();
            // picks[q][p] places original field p at output position q.
            let picks: Vec<Vec<_>> = (0..s.width)
                .map(|_| {
                    (0..s.width)
                        .map(|_| Bool::fresh_const("comm_pick"))
                        .collect()
                })
                .collect();
            for (q, column) in picks.iter().enumerate() {
                choose(solver, &enabled[q], column);
                let source_picks: Vec<_> = picks.iter().map(|c| c[q].clone()).collect();
                choose(solver, &enabled[q], &source_picks);
                for (p, pick) in column.iter().enumerate() {
                    if p != q {
                        solver.assert(pick.implies(&allowed));
                    }
                }
            }
            let fields: Vec<_> = picks
                .iter()
                .map(|column| permute(column, &row.fields))
                .collect();
            let children: Vec<_> = picks
                .iter()
                .map(|column| {
                    let targets = permute(column, &source_edges[i]);
                    child_matches(&targets, i, &grid, result.capacity())
                })
                .collect();
            grid[i] = result
                .rows
                .iter()
                .zip(&result_edges)
                .map(|(other, edges)| {
                    let mut checks = vec![Bool::or(&row.tag), same_label(&row.tag, &other.tag)];
                    for (p, field) in fields.iter().enumerate() {
                        checks.push(same_label(field, &other.fields[p]));
                        checks.push(field[0].implies(selected_match(&edges[p], &children[p])));
                    }
                    Bool::and(&checks)
                })
                .collect();
        }
        solver.assert(guard.implies(Bool::and(&[
            self.compound(),
            result.compound(),
            &grid[0][0],
            &self.same(result).not(),
        ])));
    }
}
