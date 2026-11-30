# Equality reflexivity

Given:

- $x \in \mathbb{R}$

WTS $x = x$

<details>
<summary>✅ verified</summary>



Supporting facts:

- $x = 0$

Proof tree:

$$
\dfrac{\dfrac{x = 0}{0 = x}\;(\mathrm{symm}) \qquad \dfrac{x = 0 \qquad x = 0}{0 = 0}\;(\mathrm{subst})}{x = x}\;(\mathrm{subst})
$$
</details>

1. $x = 0$

   <details>
   <summary>Inconclusive</summary>

   SMT proof search: no proof within encoding and budget (2 rule slots, 2 premises, finop arity 2, root dependencies unbounded, expression slots 3 formula, 2 term, 1 type).
   </details>

# Chained implications

Given:

- $x \in \mathbb{R}$
- $x = 0$
- $x = 0 \implies x \le 0$
- $x \le 0 \implies x < 1$

WTS $x < 1$

<details>
<summary>✅ verified by implication elimination</summary>

Applied the established implication to its established antecedent.

Supporting facts:

- $x \le 0 \implies x < 1$
- $x = 0 \implies x \le 0$
- $x = 0$

Proof tree:

$$
\dfrac{x \le 0 \implies x < 1 \qquad \dfrac{x = 0 \implies x \le 0 \qquad x = 0}{x \le 0}\;(\Rightarrow E)}{x < 1}\;(\Rightarrow E)
$$
</details>
