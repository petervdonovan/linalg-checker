use ::markdown::{
    mdast::{Heading, InlineMath, List, ListItem, Node, Paragraph, Root},
    message::{Message, Place},
    unist::Position,
};

use crate::model_finding::parse_markdown;

use super::{
    Argument, ArgumentItem, ArgumentStep, Arguments, Expr, Goal, RawExpr, StepValidationData,
    Tactic,
};

/// A Markdown or TeX parse error at a one-based input location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArgumentParseDiagnostic {
    pub line: usize,
    pub column: usize,
    pub message: String,
}

impl From<Message> for ArgumentParseDiagnostic {
    fn from(error: Message) -> Self {
        let (line, column) = match error.place.as_deref() {
            Some(Place::Position(position)) => (position.start.line, position.start.column),
            Some(Place::Point(point)) => (point.line, point.column),
            None => (1, 1),
        };
        Self {
            line,
            column,
            message: error.reason,
        }
    }
}

impl Arguments {
    /// Parse arguments and collect independent errors in source order.
    pub fn try_parse_str(source: &str) -> Result<Self, Vec<ArgumentParseDiagnostic>> {
        let md = parse_markdown(source).map_err(|error| vec![error.into()])?;
        Self::try_parse_md(&md)
    }

    pub(super) fn try_parse_md(md: &Node) -> Result<Self, Vec<ArgumentParseDiagnostic>> {
        let mut parser = ArgumentParser::default();
        let Node::Root(Root { children, .. }) = md else {
            parser.report(Some(md), "expected a Markdown root");
            return parser.finish(None);
        };
        let mut starts = children
            .iter()
            .enumerate()
            .filter_map(|(index, node)| is_argument_heading(node).then_some(index))
            .peekable();
        if starts.peek().is_none() {
            parser.report(Some(md), "argument collection is empty");
        }
        let mut arguments = Vec::new();
        while let Some(start) = starts.next() {
            let end = starts.peek().copied().unwrap_or(children.len());
            arguments.extend(parser.parse_argument(&children[start..end]));
        }
        parser.finish(Some(Self(arguments)))
    }
}

pub(super) fn panic_on_error<T>(errors: Vec<ArgumentParseDiagnostic>) -> T {
    panic!("{}", errors[0].message);
}

#[derive(Default)]
pub(super) struct ArgumentParser {
    diagnostics: Vec<ArgumentParseDiagnostic>,
}

impl ArgumentParser {
    pub(super) fn finish<T>(mut self, value: Option<T>) -> Result<T, Vec<ArgumentParseDiagnostic>> {
        if self.diagnostics.is_empty() {
            Ok(value.expect("parse failure must have a diagnostic"))
        } else {
            self.diagnostics
                .sort_by_key(|error| (error.line, error.column));
            Err(self.diagnostics)
        }
    }

    fn report(&mut self, node: Option<&Node>, message: impl Into<String>) {
        self.report_at(node.and_then(Node::position), message);
    }

    fn report_at(&mut self, position: Option<&Position>, message: impl Into<String>) {
        let (line, column) = position.map_or((1, 1), |position| {
            (position.start.line, position.start.column)
        });
        self.diagnostics.push(ArgumentParseDiagnostic {
            line,
            column,
            message: message.into(),
        });
    }

    pub(super) fn parse_argument(&mut self, nodes: &[Node]) -> Option<Argument> {
        let [
            heading @ Node::Heading(Heading {
                depth: 1, children, ..
            }),
            body @ ..,
        ] = nodes
        else {
            self.report(
                nodes.first(),
                "argument must start with a level-one heading",
            );
            return None;
        };
        let mut name = String::new();
        for child in children {
            match child {
                Node::Text(text) => name.push_str(&text.value),
                _ => self.report(Some(child), "argument heading must contain plain text"),
            }
        }
        Some(Argument {
            name,
            root: self.parse_goal(body, heading)?,
            error: None,
        })
    }

    fn parse_goal(&mut self, mut nodes: &[Node], anchor: &Node) -> Option<Goal> {
        let mut givens = Vec::new();
        let mut last = anchor;
        if let Some((label, rest)) = nodes.split_first()
            && paragraph_is_label(label, "Given:")
        {
            nodes = rest;
            last = label;
            if let Some((
                list @ Node::List(List {
                    ordered: false,
                    children,
                    ..
                }),
                rest,
            )) = nodes.split_first()
            {
                if children.is_empty() {
                    self.report(Some(list), "Given list must not be empty");
                }
                givens.extend(children.iter().filter_map(|item| self.parse_given(item)));
                nodes = rest;
                last = list;
            } else {
                self.report(
                    Some(label),
                    "Given must be followed by an unordered expression list",
                );
            }
        }

        if let Some(wts) = nodes.iter().position(is_wts_paragraph) {
            for node in &nodes[..wts] {
                self.report(Some(node), "unexpected content before WTS");
            }
            nodes = &nodes[wts..];
        }

        let conclusion = match nodes.split_first() {
            Some((node, rest)) if !is_ordered_list(node) => {
                nodes = rest;
                self.parse_wts(node)
            }
            _ => {
                self.report(nodes.first().or(Some(last)), "goal must contain WTS");
                None
            }
        };

        let mut steps = Vec::new();
        let mut saw_body = false;
        for (index, node) in nodes.iter().enumerate() {
            if let Node::List(List {
                children,
                ordered: true,
                ..
            }) = node
            {
                if saw_body {
                    self.report(Some(node), "unexpected content after goal");
                }
                saw_body = true;
                steps.extend(children.iter().filter_map(|item| self.parse_item(item)));
            } else if index == 0 {
                self.report(Some(node), "goal body must be an ordered list");
            } else {
                self.report(Some(node), "unexpected content after goal");
            }
        }

        let (conclusion, tactic) = conclusion?;
        Some(Goal {
            givens,
            conclusion,
            tactic,
            steps,
            validation: StepValidationData::default(),
        })
    }

    fn parse_given(&mut self, item: &Node) -> Option<Expr<()>> {
        let Node::ListItem(ListItem { children, .. }) = item else {
            self.report(Some(item), "expression list contains a non-list-item node");
            return None;
        };
        let [Node::Paragraph(Paragraph { children, .. })] = children.as_slice() else {
            self.report(
                Some(item),
                "expression list item must contain one paragraph",
            );
            return None;
        };
        let [Node::InlineMath(math)] = children.as_slice() else {
            self.report(
                Some(item),
                "expression list item must contain exactly one inline math expression",
            );
            return None;
        };
        self.parse_math(math, "Given expression")
    }

    fn parse_wts(&mut self, node: &Node) -> Option<(Expr<()>, Option<Tactic>)> {
        let Node::Paragraph(Paragraph { children, .. }) = node else {
            self.report(Some(node), "WTS must be a paragraph");
            return None;
        };
        let [Node::Text(label), Node::InlineMath(math), suffix @ ..] = children.as_slice() else {
            self.report(
                Some(node),
                "WTS must contain one expression and an optional supported tactic",
            );
            return None;
        };
        if label.value != "WTS " {
            self.report(Some(node), "goal paragraph must start with WTS");
        }
        let conclusion = self.parse_math(math, "WTS expression");
        let tactic = match suffix {
            [] => None,
            [label @ Node::Text(text), Node::InlineMath(target)] => {
                if text.value != " by induction on " {
                    self.report(Some(label), "unsupported goal tactic");
                    None
                } else {
                    self.parse_induction_target(target)
                }
            }
            _ => {
                self.report(
                    Some(node),
                    "WTS must contain one expression and an optional supported tactic",
                );
                None
            }
        };
        Some((conclusion?, tactic))
    }

    fn parse_induction_target(&mut self, math: &InlineMath) -> Option<Tactic> {
        let expression = self.parse_math(math, "induction variable")?;
        if let RawExpr::Variable(variable) = &expression.raw {
            Some(Tactic::Induction {
                variable: variable.clone(),
            })
        } else {
            self.report_at(
                math.position.as_ref(),
                "induction target must be a variable",
            );
            None
        }
    }

    fn parse_item(&mut self, item: &Node) -> Option<ArgumentItem> {
        let Node::ListItem(ListItem { children, .. }) = item else {
            self.report(Some(item), "argument item must be a list item");
            return None;
        };
        if children.first().is_some_and(is_goal_item) {
            return self.parse_goal(children, item).map(ArgumentItem::Goal);
        }
        let [Node::Paragraph(Paragraph { children, .. })] = children.as_slice() else {
            self.report(Some(item), "proof sentence must contain one paragraph");
            return None;
        };
        let mut spans = children.iter().filter_map(|child| match child {
            Node::InlineMath(math) => Some(math),
            _ => None,
        });
        let (Some(math), None) = (spans.next(), spans.next()) else {
            self.report(
                Some(item),
                "proof sentence must contain exactly one inline math expression",
            );
            return None;
        };
        Some(ArgumentItem::Sentence(ArgumentStep {
            sentence: self.parse_math(math, "proof sentence")?,
            validation: StepValidationData::default(),
        }))
    }

    fn parse_math(&mut self, math: &InlineMath, context: &str) -> Option<Expr<()>> {
        let nodes = match ratex_parser::parse(&math.value) {
            Ok(nodes) => nodes,
            Err(error) => {
                self.report_at(
                    math.position.as_ref(),
                    format!("invalid TeX in {context}: {error}"),
                );
                return None;
            }
        };
        match crate::from_tex::expr(&nodes) {
            Ok(expression) => Some(expression),
            Err(error) => {
                self.report_at(
                    math.position.as_ref(),
                    format!("unsupported TeX in {context}: {error}"),
                );
                None
            }
        }
    }
}

fn is_argument_heading(node: &Node) -> bool {
    matches!(node, Node::Heading(Heading { depth: 1, .. }))
}

fn is_ordered_list(node: &Node) -> bool {
    matches!(node, Node::List(List { ordered: true, .. }))
}

fn paragraph_is_label(node: &Node, expected: &str) -> bool {
    matches!(node, Node::Paragraph(Paragraph { children, .. })
        if matches!(children.as_slice(), [Node::Text(text)] if text.value == expected))
}

fn is_goal_item(node: &Node) -> bool {
    paragraph_is_label(node, "Given:") || is_wts_paragraph(node)
}

fn is_wts_paragraph(node: &Node) -> bool {
    let Node::Paragraph(Paragraph { children, .. }) = node else {
        return false;
    };
    matches!(children.first(), Some(Node::Text(text)) if text.value == "WTS ")
        || matches!(children.as_slice(), [Node::Text(text)] if
            text.value == "WTS" || text.value.starts_with("WTS "))
}
