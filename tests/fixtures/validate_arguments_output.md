# Scalar argument

Given:

- $x \in \mathbb{R}$

WTS $x = x$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. $x = x$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>
2. $x = 0$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $x = 0$ is satisfied by:

   - $x = 2$
   </details>

# Matrix argument

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $A = \begin{bmatrix}1 & 0 \\ 0 & 1\end{bmatrix}$

<details>
<summary>❌ counterexample found</summary>

The negation of $A = \begin{bmatrix}1 & 0 \\ 0 & 1\end{bmatrix}$ is satisfied by:

- $A = \begin{bmatrix}\square & \square \\ \square & 2\end{bmatrix}$
</details>

1. $A = A$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Sequence norm sum

Given:

- $\vec{z} \in \operatorname{Seq}_{n}(\mathbb{R}^{d})$

WTS $\sum_{i=1}^{n}\vec{z}_{i}^\top \vec{z}_{i} = 0$

<details>
<summary>❌ counterexample found</summary>

The negation of $\sum_{i=1}^{n}\vec{z}_{i}^\top \vec{z}_{i} = 0$ is satisfied by:

- $d = 1$
- $n = 1$
- $\vec{z}_{1} = \begin{bmatrix}-1\end{bmatrix}$
</details>

1. $\sum_{i=1}^{n}\vec{z}_{i}^\top \vec{z}_{i} \ge 0$

   <details>
   <summary>✅ likely</summary>

   No counterexamples found up to a maximum dimension of 2.

   No premises seemed necessary to show this.
   </details>

# Negating an inequality

Given:

- $x \in \mathbb{R}$
- $y \in \mathbb{R}$
- $x < y$

WTS $-x > -y$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $x < y$
</details>

1. $-x < -y$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $-x < -y$ is satisfied by:

   - $x = 0$
   - $y = \frac{1}{2}$
   </details>

# Independent implicit matrix constants

WTS $\mathbb{0} = \begin{bmatrix}0 \\ 0\end{bmatrix}$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

1. $I = \begin{bmatrix}1\end{bmatrix}$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>
2. $I = \begin{bmatrix}1 & 0 \\ 0 & 1\end{bmatrix}$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>
3. $\mathbb{0} = \begin{bmatrix}0 & 0\end{bmatrix}$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# One-sided orthogonality

Given:

- $U^\top U = I$

WTS $U U^\top = I$

<details>
<summary>❌ counterexample found</summary>

The negation of $U U^\top = I$ is satisfied by:

- $U = \begin{bmatrix}0 \\ -1\end{bmatrix}$
</details>

# Logic-chain preprocessing

Given:

- $x \in \mathbb{R}$
- $x = 0$

WTS $x = 0 \iff x \le 0 \implies x = x$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $x = 0$
</details>

# Scalar square roots

Given:

- $x \in \mathbb{R}$
- $x \ge 0$

WTS $x^{\frac{1}{2}} \ge 0$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Potentially undefined square root

Given:

- $x \in \mathbb{R}$

WTS $x^{\frac{1}{2}} = x^{\frac{1}{2}}$

<details>
<summary>⚠️ conditional</summary>

The expression $x^{\frac{1}{2}}$ may be undefined. For example:

- $x = -1$
</details>

# Assumed matrix square root

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $A^{\frac{1}{2}} = A^{\frac{1}{2}}$

<details>
<summary>⚠️ conditional</summary>

The existence of $A^{\frac{1}{2}}$ was assumed without checking.
</details>

# Dimensionally invalid matrix square root

Given:

- $\vec{A} \in \mathbb{R}^{2}$

WTS $\vec{A}^{\frac{1}{2}} = \vec{A}^{\frac{1}{2}}$

<details>
<summary>⚠️ dimensionally invalid</summary>

This step is not dimensionally meaningful in the following environment:

- $\vec{A} \in \mathbb{R}^{2}$
</details>

# Vector two-norm

Given:

- $\vec{v} \in \mathbb{R}^{2}$

WTS $\left\lVert \vec{v} \right\rVert_{2} \ge 0$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Wide matrix two-norm

Given:

- $A \in \mathbb{R}^{1 \times 2}$

WTS $\left\lVert A \right\rVert_{2} \ge 0$

<details>
<summary>⚠️ dimensionally invalid</summary>

This step is not dimensionally meaningful in the following environment:

- $A \in \mathbb{R}^{1 \times 2}$
</details>

1. $\left\lVert A \right\rVert_{2}^{2} \ge 0$

   <details>
   <summary>Unsupported step</summary>

   a cast to real requires a real scalar or real-valued 1x1 matrix
   </details>

# Block multiplication formula

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $B \in \mathbb{R}^{2 \times 2}$
- $C \in \mathbb{R}^{2 \times 2}$
- $D \in \mathbb{R}^{2 \times 2}$
- $E \in \mathbb{R}^{2 \times 2}$
- $F \in \mathbb{R}^{2 \times 2}$
- $G \in \mathbb{R}^{2 \times 2}$
- $H \in \mathbb{R}^{2 \times 2}$

WTS $\begin{bmatrix}A & B \\ C & D\end{bmatrix} \begin{bmatrix}E & F \\ G & H\end{bmatrix} = \begin{bmatrix}A E + B G & A F + B H \\ C E + D G & C F + D H\end{bmatrix}$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Block selector identity

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $B \in \mathbb{R}^{2 \times 2}$

WTS $\begin{bmatrix}A & B\end{bmatrix} \begin{bmatrix}I \\ \mathbb{0}\end{bmatrix} = A$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Nested error localization

Given:

- $x \in \mathbb{R}$

WTS $x = x$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. WTS $x = x$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

   1. $x = 0$

      <details>
      <summary>❌ counterexample found</summary>

      The negation of $x = 0$ is satisfied by:

      - $x = 2$
      </details>
   2. $x = x$

      <details>
      <summary>✅ verified</summary>

      No premises seemed necessary to show this.
      </details>
2. $x = x$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

# Local givens and sibling names

WTS $0 = 0$

<details>
<summary>✅ verified by universal elimination</summary>

- $y = 0$

Supporting facts:

- $\forall y \in \mathbb{R}, y = 0$

Proof tree:

$$
\dfrac{\forall y \in \mathbb{R}, y = 0}{0 = 0}\;(\forall E)
$$
</details>

1. Given:

   - $y \in \mathbb{R}$

   WTS $y = 0$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $y = 0$ is satisfied by:

   - $y = 2$
   </details>
2. Given:

   - $y \in \mathbb{R}$

   WTS $y = y$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Squaring nonnegative reals

Given:

- $x \in \mathbb{R}$
- $y \in \mathbb{R}$
- $0 \le x$
- $x \le y$

WTS $x x \le y y$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. WTS $0 \le y$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

   1. $x \le y$

      <details>
      <summary>✅ repeats established fact</summary>

      This statement is already established in the current context.
      </details>
   2. $0 \le y$

      <details>
      <summary>✅ verified</summary>

      This follows from the following facts:

      - $0 \le x$
      - $x \le y$
      </details>
2. $0 \le y - x$

   <details>
   <summary>✅ verified</summary>

   This follows from the following facts:

   - $x \le y$
   </details>
3. $0 \le x + y$

   <details>
   <summary>✅ verified</summary>

   This follows from the following facts:

   - $0 \le x$
   - $0 \le y$
   </details>
4. $\left(y - x\right) \left(x + y\right) \ge 0$

   <details>
   <summary>✅ verified</summary>

   This follows from the following facts:

   - $0 \le x$
   - $x \le y$
   </details>
5. $x x \le y y$

   <details>
   <summary>✅ verified</summary>

   This follows from the following facts:

   - $\left(y - x\right) \left(x + y\right) \ge 0$
   </details>

# Powers of two by induction

WTS $2^{n} \ge n + 1$ by induction on $n$

<details>
<summary>✅ verified</summary>

The induction base and step were validated.
</details>

1. WTS $2^{0} \ge 0 + 1$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

   1. $2^{0} \ge 0 + 1$

      <details>
      <summary>✅ verified</summary>

      No premises seemed necessary to show this.
      </details>
2. Given:

   - $2^{n} \ge n + 1$

   WTS $2^{n + 1} \ge n + 1 + 1$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

   1. $2 2^{n} \ge 2 \left(n + 1\right)$

      <details>
      <summary>✅ likely</summary>

      No counterexamples found up to a maximum dimension of 2.

      No premises seemed necessary to show this.
      </details>
   2. $2 \left(n + 1\right) \ge n + 1 + 1$

      <details>
      <summary>✅ likely</summary>

      No counterexamples found up to a maximum dimension of 2.

      No premises seemed necessary to show this.
      </details>
   3. $2^{n + 1} \ge n + 1 + 1$

      <details>
      <summary>✅ likely</summary>

      No counterexamples found up to a maximum dimension of 2.

      No premises seemed necessary to show this.
      </details>

# Squared norm in every dimension

Given:

- $\vec{x} \in \mathbb{R}^{n}$

WTS $\left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$ by induction on $n$

<details>
<summary>✅ verified</summary>

The induction base and step were validated.
</details>

1. Given:

   - $\vec{x} \in \mathbb{R}^{1}$

   WTS $\left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>
2. Given:

   - $\forall \vec{x} \in \mathbb{R}^{n}, \left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$
   - $\vec{x} \in \mathbb{R}^{n + 1}$

   WTS $\left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$

   <details>
   <summary>✅ likely</summary>

   No counterexamples found up to a maximum dimension of 2.

   No premises seemed necessary to show this.
   </details>

# Quantified claims as ordinary steps

Given:

- $y \in \mathbb{R}$
- $1 > 0$
- $1 < y$

WTS $\forall x \in \mathbb{R}, x x \ge 0$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. $\exists z > 0, z < y$

   <details>
   <summary>✅ witness found</summary>

   Witness:

   - $z = 1$

   Matched facts:

   - $1 > 0$
   - $1 < y$

   Proof tree:

   $$
   \dfrac{1 > 0 \qquad 1 < y}{\exists z > 0, z < y}\;(\exists I)
   $$
   </details>
2. $\forall x \in \mathbb{R}, x x \ge 0$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Existential evidence from direct subgoals

Given:

- $y \in \mathbb{R}$
- $1 < y$

WTS $\exists x > 0, x < y$

<details>
<summary>✅ witness found</summary>

Witness:

- $x = 1$

Matched facts:

- $1 > 0$
- $1 < y$

Proof tree:

$$
\dfrac{1 > 0 \qquad 1 < y}{\exists x > 0, x < y}\;(\exists I)
$$
</details>

1. WTS $1 > 0$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>
2. WTS $1 < y$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

# Existential involving inferred dimensions

Given:

- $A \in \mathbb{R}^{n \times n}$
- $A B = I$

WTS $\exists C, C A = I$

<details>
<summary>✅ witness found</summary>

Witness:

- $C = B$

Matched facts:

- $B A = I$

Proof tree:

$$
\dfrac{B A = I}{\exists C, C A = I}\;(\exists I)
$$
</details>

1. $B A = I$

   <details>
   <summary>✅ likely</summary>

   No counterexamples found up to a maximum dimension of 2.

   This may follow from the following facts:

   - $A B = I$
   </details>
2. $\exists C, C A = I$

   <details>
   <summary>✅ witness found</summary>

   Witness:

   - $C = B$

   Matched facts:

   - $B A = I$

   Proof tree:

   $$
   \dfrac{B A = I}{\exists C, C A = I}\;(\exists I)
   $$
   </details>

# Determinant of a diagonal matrix

Given:

- $z \in \operatorname{Seq}_{n}(\mathbb{R})$

WTS $\det(\operatorname{diag}(z)) = \prod_{i=1}^{n}z_{i}$

<details>
<summary>✅ likely</summary>

No counterexamples found up to a maximum dimension of 2.

No premises seemed necessary to show this.
</details>

# Sum of the first naturals by induction

WTS $2 \sum_{i=1}^{n}i = n \left(n + 1\right)$ by induction on $n$

<details>
<summary>✅ verified</summary>

The induction base and step were validated.
</details>

1. WTS $2 \sum_{i=1}^{1}i = 1 \left(1 + 1\right)$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>
2. Given:

   - $2 \sum_{i=1}^{n}i = n \left(n + 1\right)$

   WTS $2 \sum_{i=1}^{n + 1}i = \left(n + 1\right) \left(n + 1 + 1\right)$

   <details>
   <summary>✅ likely</summary>

   No counterexamples found up to a maximum dimension of 2.

   No premises seemed necessary to show this.
   </details>

# Diagonal mapped square roots

Given:

- $\lambda \in \operatorname{Seq}_{2}(\mathbb{R})$
- $\lambda_{1} \ge 0$
- $\lambda_{2} \ge 0$

WTS $\operatorname{diag}(\operatorname{map}_{i=1}^{2}\lambda_{i}^{\frac{1}{2}}) \operatorname{diag}(\operatorname{map}_{i=1}^{2}\lambda_{i}^{\frac{1}{2}}) = \operatorname{diag}(\lambda)$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Ellipsis in a given

Given:

- $n = 2$
- $c \in \operatorname{Seq}_{n}(\mathbb{R})$
- $A = \operatorname{diag}(c_{1}, \ldots, c_{n})$

WTS $A = \operatorname{diag}(c)$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $A = \operatorname{diag}(c_{1}, \ldots, c_{n})$
</details>

# Ellipsis using enclosing givens

Given:

- $n = 2$
- $c \in \operatorname{Seq}_{n}(\mathbb{R})$
- $d \in \operatorname{Seq}_{n}(\mathbb{R})$
- $\operatorname{diag}(c) = \operatorname{diag}(d)$

WTS $\operatorname{diag}(c_{1}, \ldots, d_{n}) = \operatorname{diag}(c)$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. WTS $\operatorname{diag}(c_{1}, \ldots, d_{n}) = \operatorname{diag}(c)$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Ellipsis error localization

Given:

- $n = 2$
- $c \in \operatorname{Seq}_{n}(\mathbb{R})$
- $d \in \operatorname{Seq}_{n}(\mathbb{R})$

WTS $\operatorname{diag}(c) = \operatorname{diag}(c)$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

1. $\operatorname{diag}(c) = \operatorname{diag}(d)$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $\operatorname{diag}(c) = \operatorname{diag}(d)$ is satisfied by:

   - $c_{1} = \square$
   - $c_{2} = 2$
   - $d_{1} = \square$
   - $d_{2} = 3$
   - $n = 2$
   </details>
2. $\operatorname{diag}(c_{1}, \ldots, d_{n}) = \operatorname{diag}(c)$

   <details>
   <summary>Unsupported step</summary>

   no candidate range expression matched the visible sequence elements
   </details>
3. $\operatorname{diag}(c_{1}, \ldots, c_{n}) = \operatorname{diag}(c)$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Scalar set comprehension

Given:

- $y \in \left\{x \in \mathbb{R} : x > 0\right\}$

WTS $y + 1 \in \left\{x \in \mathbb{R} : x > 0\right\}$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $y \in \left\{x \in \mathbb{R} : x > 0\right\}$
</details>

1. $y > 0$

   <details>
   <summary>✅ verified</summary>

   This follows from the following facts:

   - $y \in \left\{x \in \mathbb{R} : x > 0\right\}$
   </details>
2. $-1 \in \left\{x \in \mathbb{R} : x > 0\right\} \implies 0 = 1$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Matrix set comprehension

Given:

- $n = 2$
- $A \in \left\{X \in \mathbb{R}^{n \times n} : \operatorname{tr}(X) > 0\right\}$

WTS $A + A \in \left\{X \in \mathbb{R}^{n \times n} : \operatorname{tr}(X) > 0\right\}$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $A \in \left\{X \in \mathbb{R}^{n \times n} : \operatorname{tr}(X) > 0\right\}$
</details>

# Set membership error localization

Given:

- $\vec{A} \in \mathbb{R}^{2}$

WTS $\vec{A} = \vec{A}$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. $\vec{A} \in \left\{X \in \mathbb{R}^{2 \times 2} : \det(X) > 0\right\}$

   <details>
   <summary>Unsupported step</summary>

   set membership subject has incompatible domain dimensions or type
   </details>
2. $\vec{A} \in \left\{\vec{X} \in \mathbb{R}^{2} : \vec{X}\right\}$

   <details>
   <summary>Unsupported step</summary>

   set comprehension predicate must be Boolean
   </details>
3. $\vec{A} = \vec{A}$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

# Null space is closed under addition

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{x} \in \mathbb{R}^{2}$
- $\vec{y} \in \mathbb{R}^{2}$
- $\vec{x} \in \operatorname{Nul}(A)$
- $\vec{y} \in \operatorname{Nul}(A)$

WTS $\vec{x} + \vec{y} \in \operatorname{Nul}(A)$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $\vec{x} \in \operatorname{Nul}(A)$
- $\vec{y} \in \operatorname{Nul}(A)$
</details>

# Gram matrix has the same null space

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $\operatorname{Nul}(A^\top A) = \operatorname{Nul}(A)$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Type expression is its full universe

WTS $\left\{x \in \mathbb{R} : \operatorname{true}\right\} = \mathbb{R}$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Invertible matrix has full range

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{x} \in \mathbb{R}^{2}$
- $\det(A) \ne 0$

WTS $\vec{x} \in \operatorname{Range}(A)$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $\det(A) \ne 0$
</details>

# Nonzero left-null vector is outside the range

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{z} \in \mathbb{R}^{2}$
- $A^\top \vec{z} = \mathbb{0}$
- $\vec{z} \ne \mathbb{0}$

WTS $\vec{z} \notin \operatorname{Range}(A)$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $A^\top \vec{z} = \mathbb{0}$
- $\vec{z} \ne \mathbb{0}$
</details>

# Range is closed under linear combinations

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{x} \in \mathbb{R}^{2}$
- $\vec{y} \in \mathbb{R}^{2}$
- $a \in \mathbb{R}$
- $b \in \mathbb{R}$
- $\vec{x} \in \operatorname{Range}(A)$
- $\vec{y} \in \operatorname{Range}(A)$

WTS $a \vec{x} + b \vec{y} \in \operatorname{Range}(A)$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. $\vec{x} = A \vec{u}$

   <details>
   <summary>✅ witness introduced</summary>

   From $\vec{x} \in \operatorname{Range}(A)$:

   - $\vec{u}$ as a witness for $w_{preimage of A}$

   Proof tree:

   $$
   \dfrac{\dfrac{\vec{x} \in \operatorname{Range}(A)}{\exists w_{\text{preimage of A}} \in \mathbb{R}^{2}, \vec{x} = A w_{\text{preimage of A}}}\;(\text{elaboration})}{\vec{x} = A \vec{u}}\;(\text{witness opening})
   $$
   </details>
2. $\vec{y} = A \vec{v}$

   <details>
   <summary>✅ witness introduced</summary>

   From $\vec{y} \in \operatorname{Range}(A)$:

   - $\vec{v}$ as a witness for $w_{preimage of A}$

   Proof tree:

   $$
   \dfrac{\dfrac{\vec{y} \in \operatorname{Range}(A)}{\exists w_{\text{preimage of A}} \in \mathbb{R}^{2}, \vec{y} = A w_{\text{preimage of A}}}\;(\text{elaboration})}{\vec{y} = A \vec{v}}\;(\text{witness opening})
   $$
   </details>
3. $a \vec{x} + b \vec{y} = A \left(a \vec{u} + b \vec{v}\right)$

   <details>
   <summary>✅ verified</summary>

   This follows from the following facts:

   - $\vec{x} \in \operatorname{Range}(A)$
   - $\vec{y} \in \operatorname{Range}(A)$
   - $\vec{x} = A \vec{u}$
   - $\vec{y} = A \vec{v}$
   </details>
4. $a \vec{x} + b \vec{y} \in \operatorname{Range}(A)$

   <details>
   <summary>✅ witness found</summary>

   Witness:

   - $w_{preimage of A} = a \vec{u} + b \vec{v}$

   Matched facts:

   - $a \vec{x} + b \vec{y} = A \left(a \vec{u} + b \vec{v}\right)$

   Proof tree:

   $$
   \dfrac{\dfrac{a \vec{x} + b \vec{y} = A \left(a \vec{u} + b \vec{v}\right)}{\exists w_{\text{preimage of A}} \in \mathbb{R}^{2}, a \vec{x} + b \vec{y} = A w_{\text{preimage of A}}}\;(\exists I)}{a \vec{x} + b \vec{y} \in \operatorname{Range}(A)}\;(\text{elaboration})
   $$
   </details>

# Sequence entries form a finite set

Given:

- $s \in \operatorname{Seq}_{2}(\mathbb{R})$

WTS $s_{1} \in \left\{s\right\}$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Empty set has no real members

Given:

- $x \in \mathbb{R}$

WTS $x \notin \emptyset$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Range and transposed null space intersect trivially

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $\operatorname{Nul}(A^\top) \cap \operatorname{Range}(A) = \left\{\mathbb{0}\right\}$

<details>
<summary>✅ verified</summary>

No premises seemed necessary to show this.
</details>

# Positive existential skolemization

Given:

- $c \in \mathbb{R}$
- $c > 0 \land \left(\exists a, a > 0\right)$

WTS $c > 0$

<details>
<summary>✅ verified by conjunction elimination</summary>

Selected conjunct 1.

Supporting facts:

- $c > 0 \land \left(\exists a, a > 0\right)$

Proof tree:

$$
\dfrac{c > 0 \land \left(\exists a, a > 0\right)}{c > 0}\;(\land E_{1})
$$
</details>

# Negative universal skolemization

Given:

- $c \in \mathbb{R}$
- $\left(\forall a, a = a\right) \implies c > 0$

WTS $c > 0$

<details>
<summary>✅ verified</summary>

This follows from the following facts:

- $\left(\forall a, a = a\right) \implies c > 0$
</details>

# Independent facts cross multiple block boundaries

Given:

- $y \in \mathbb{R}$

WTS $\exists x > 0, x = x$

<details>
<summary>✅ witness found</summary>

Witness:

- $x = 1$

Matched facts:

- $1 > 0$
- $1 = 1$

Proof tree:

$$
\dfrac{1 > 0 \qquad 1 = 1}{\exists x > 0, x = x}\;(\exists I)
$$
</details>

1. WTS $0 = 0$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

   1. WTS $0 = 0$

      <details>
      <summary>✅ verified</summary>

      No premises seemed necessary to show this.
      </details>

      1. $1 > 0$

         <details>
         <summary>✅ verified</summary>

         No premises seemed necessary to show this.
         </details>
      2. $1 = 1$

         <details>
         <summary>✅ verified</summary>

         No premises seemed necessary to show this.
         </details>
      3. $y = y$

         <details>
         <summary>✅ verified</summary>

         No premises seemed necessary to show this.
         </details>
2. $y = y$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

# Independent facts survive a failed goal

WTS $\exists x > 0, x = x$

<details>
<summary>Inconclusive</summary>

no common syntactic witness was established
</details>

1. WTS $0 = 1$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $0 = 1$ is satisfied by:


   </details>

   1. $1 > 0$

      <details>
      <summary>✅ verified</summary>

      No premises seemed necessary to show this.
      </details>
   2. $1 = 1$

      <details>
      <summary>✅ verified</summary>

      No premises seemed necessary to show this.
      </details>
2. $0 = 1$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

# Explicit implication introduction exports a discharged fact

Given:

- $x \in \mathbb{R}$

WTS $x > 0 \implies x > 0$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. Given:

   - $x > 0$

   WTS $x = 0$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $x = 0$ is satisfied by:

   - $x = \frac{1}{2}$
   </details>

   1. $x \ge 0$

      <details>
      <summary>✅ verified</summary>

      This follows from the following facts:

      - $x > 0$
      </details>
   2. $x > 0 \implies x > 0$

      <details>
      <summary>✅ verified by implication introduction</summary>

      Discharged 1 assumption(s).

      Discharged assumptions:

      - $a_{1}$: $x > 0$

      Supporting facts:

      - $x > 0$

      Proof tree:

      $$
      \dfrac{\left[x > 0\right]^{a_{1}}}{x > 0 \implies x > 0}\;(\Rightarrow I\,[a_{1}])
      $$
      </details>
2. $x > 0 \implies x > 0$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>
3. $x \ge 0$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $x \ge 0$ is satisfied by:

   - $x = -1$
   </details>

# Explicit universal introduction exports a quantified fact

Given:

- $b \in \mathbb{R}$

WTS $\forall t \in \mathbb{R}, t t \ge 0$

<details>
<summary>✅ verified by universal introduction</summary>

Generalized 1 parameter(s), discharging 1 assumption(s).

- $b$ generalized as $t$

Discharged assumptions:

- $a_{1}$: $b \in \mathbb{R}$

Supporting facts:

- $b b \ge 0$

Proof tree:

$$
\dfrac{b b \ge 0}{\forall t \in \mathbb{R}, t t \ge 0}\;(\forall I\,[a_{1}])
$$
</details>

1. Given:

   - $a \in \mathbb{R}$

   WTS $0 = 0$

   <details>
   <summary>✅ verified</summary>

   No premises seemed necessary to show this.
   </details>

   1. $a a \ge 0$

      <details>
      <summary>✅ verified</summary>

      No premises seemed necessary to show this.
      </details>
   2. $\forall t \in \mathbb{R}, t t \ge 0$

      <details>
      <summary>✅ verified by universal introduction</summary>

      Generalized 1 parameter(s), discharging 1 assumption(s).

      - $a$ generalized as $t$

      Discharged assumptions:

      - $a_{1}$: $a \in \mathbb{R}$

      Supporting facts:

      - $a a \ge 0$

      Proof tree:

      $$
      \dfrac{a a \ge 0}{\forall t \in \mathbb{R}, t t \ge 0}\;(\forall I\,[a_{1}])
      $$
      </details>
2. $\forall t \in \mathbb{R}, t t \ge 0$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>
3. $b b \ge 0$

   <details>
   <summary>✅ verified by universal elimination</summary>

   - $t = b$

   Supporting facts:

   - $\forall t \in \mathbb{R}, t t \ge 0$

   Proof tree:

   $$
   \dfrac{\forall t \in \mathbb{R}, t t \ge 0}{b b \ge 0}\;(\forall E)
   $$
   </details>
4. $a = a$

   <details>
   <summary>Unsupported step</summary>

   reference to undefined variable $a$
   </details>

# Remaining assumptions prevent universal introduction

WTS $\forall t \in \mathbb{R}, t > 0$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. Given:

   - $a \in \mathbb{R}$
   - $a > 0$

   WTS $a > 0$

   <details>
   <summary>✅ repeats established fact</summary>

   This statement is already established in the current context.
   </details>

   1. $\forall t \in \mathbb{R}, t > 0$

      <details>
      <summary>❌ counterexample found</summary>

      The negation of $\forall t \in \mathbb{R}, t > 0$ is satisfied by:

      - $a = \frac{1}{2}$
      - $t = 0$
      </details>
2. $\forall t \in \mathbb{R}, t > 0$

   <details>
   <summary>❌ counterexample found</summary>

   The negation of $\forall t \in \mathbb{R}, t > 0$ is satisfied by:

   - $t = 0$
   </details>

# Local existential witnesses cannot be generalized

Given:

- $\exists x \in \mathbb{R}, x > 0$

WTS $\forall t \in \mathbb{R}, t > 0$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. WTS $a > 0$

   <details>
   <summary>✅ verified by universal elimination</summary>

   - $t = a$

   Supporting facts:

   - $\forall t \in \mathbb{R}, t > 0$

   Proof tree:

   $$
   \dfrac{\forall t \in \mathbb{R}, t > 0}{a > 0}\;(\forall E)
   $$
   </details>

   1. $a > 0$

      <details>
      <summary>✅ witness introduced</summary>

      From $\exists x \in \mathbb{R}, x > 0$:

      - $a$ as a witness for $x$

      Proof tree:

      $$
      \dfrac{\exists x \in \mathbb{R}, x > 0}{a > 0}\;(\text{witness opening})
      $$
      </details>
   2. $\forall t \in \mathbb{R}, t > 0$

      <details>
      <summary>❌ counterexample found</summary>

      The negation of $\forall t \in \mathbb{R}, t > 0$ is satisfied by:

      - $a = \frac{1}{2}$
      - $t = 0$
      </details>
2. $a = a$

   <details>
   <summary>Unsupported step</summary>

   reference to undefined variable $a$
   </details>

# Explicit conjunction rules

Given:

- $x \in \mathbb{R}$
- $y \in \mathbb{R}$
- $x > 0 \land x < 2$
- $y > 0$

WTS $x < 2 \land y > 0$

<details>
<summary>✅ verified by conjunction introduction</summary>

Combined the established conjuncts.

Supporting facts:

- $x > 0 \land x < 2$
- $y > 0$

Proof tree:

$$
\dfrac{\dfrac{x > 0 \land x < 2}{x < 2}\;(\land E_{2}) \qquad y > 0}{x < 2 \land y > 0}\;(\land I)
$$
</details>

1. $x < 2$

   <details>
   <summary>✅ verified by conjunction elimination</summary>

   Selected conjunct 2.

   Supporting facts:

   - $x > 0 \land x < 2$

   Proof tree:

   $$
   \dfrac{x > 0 \land x < 2}{x < 2}\;(\land E_{2})
   $$
   </details>
2. $x > 0 \land y > 0$

   <details>
   <summary>✅ verified by conjunction introduction</summary>

   Combined the established conjuncts.

   Supporting facts:

   - $x > 0 \land x < 2$
   - $y > 0$

   Proof tree:

   $$
   \dfrac{\dfrac{x > 0 \land x < 2}{x > 0}\;(\land E_{1}) \qquad y > 0}{x > 0 \land y > 0}\;(\land I)
   $$
   </details>

# Conjunction preparation for universal elimination

Given:

- $\forall t \in \mathbb{R}, \left(t > 0 \land t < 2\right), t = t$
- $1 > 0 \land 3 > 0$
- $1 < 2 \land 3 < 4$

WTS $1 = 1$

<details>
<summary>✅ repeats established fact</summary>

This statement is already established in the current context.
</details>

1. $1 = 1$

   <details>
   <summary>✅ verified by universal elimination</summary>

   - $t = 1$

   Supporting facts:

   - $\forall t \in \mathbb{R}, \left(t > 0 \land t < 2\right), t = t$
   - $1 > 0 \land 3 > 0$
   - $1 < 2 \land 3 < 4$

   Proof tree:

   $$
   \dfrac{\forall t \in \mathbb{R}, \left(t > 0 \land t < 2\right), t = t \qquad \dfrac{\dfrac{1 > 0 \land 3 > 0}{1 > 0}\;(\land E_{1}) \qquad \dfrac{1 < 2 \land 3 < 4}{1 < 2}\;(\land E_{1})}{1 > 0 \land 1 < 2}\;(\land I)}{1 = 1}\;(\forall E)
   $$
   </details>
