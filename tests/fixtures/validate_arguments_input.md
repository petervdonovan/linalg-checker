# Scalar argument

Given:

- $x \in \mathbb{R}$

WTS $x = x$

1. $x = x$
2. $x = 0$

# Matrix argument

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $A = \begin{bmatrix}1 & 0 \\ 0 & 1\end{bmatrix}$

1. $A = A$

# Sequence norm sum

Given:

- $\vec{z} \in \operatorname{Seq}_{n}(\mathbb{R}^{d})$

WTS $\sum_{i=1}^{n}\vec{z}_{i}^\top \vec{z}_{i} = 0$

1. $\sum_{i=1}^{n}\vec{z}_{i}^\top \vec{z}_{i} \ge 0$

# Negating an inequality

Given:

- $x \in \mathbb{R}$
- $y \in \mathbb{R}$
- $x < y$

WTS $-x > -y$

1. $-x < -y$

# Independent implicit matrix constants

WTS $\mathbb{0} = \begin{bmatrix}0 \\ 0\end{bmatrix}$

1. $I = \begin{bmatrix}1\end{bmatrix}$
2. $I = \begin{bmatrix}1 & 0 \\ 0 & 1\end{bmatrix}$
3. $\mathbb{0} = \begin{bmatrix}0 & 0\end{bmatrix}$

# One-sided orthogonality

Given:

- $U^\top U = I$

WTS $U U^\top = I$

# Logic-chain preprocessing

Given:

- $x \in \mathbb{R}$
- $x = 0$

WTS $x = 0 \iff x \le 0 \implies x = x$

# Scalar square roots

Given:

- $x \in \mathbb{R}$
- $x \ge 0$

WTS $x^{\frac{1}{2}} \ge 0$

# Potentially undefined square root

Given:

- $x \in \mathbb{R}$

WTS $x^{\frac{1}{2}} = x^{\frac{1}{2}}$

# Assumed matrix square root

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $A^{\frac{1}{2}} = A^{\frac{1}{2}}$

# Dimensionally invalid matrix square root

Given:

- $\vec{A} \in \mathbb{R}^{2}$

WTS $\vec{A}^{\frac{1}{2}} = \vec{A}^{\frac{1}{2}}$

# Vector two-norm

Given:

- $\vec{v} \in \mathbb{R}^{2}$

WTS $\left\lVert \vec{v} \right\rVert_{2} \ge 0$

# Wide matrix two-norm

Given:

- $A \in \mathbb{R}^{1 \times 2}$

WTS $\left\lVert A \right\rVert_{2} \ge 0$

1. $\left\lVert A \right\rVert_{2}^{2} \ge 0$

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

# Block selector identity

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $B \in \mathbb{R}^{2 \times 2}$

WTS $\begin{bmatrix}A & B\end{bmatrix} \begin{bmatrix}I \\ \mathbb{0}\end{bmatrix} = A$

# Nested error localization

Given:

- $x \in \mathbb{R}$

WTS $x = x$

1. WTS $x = x$

   1. $x = 0$
   2. $x = x$
2. $x = x$

# Local givens and sibling names

WTS $0 = 0$

1. Given:

   - $y \in \mathbb{R}$

   WTS $y = 0$
2. Given:

   - $y \in \mathbb{R}$

   WTS $y = y$

# Squaring nonnegative reals

Given:

- $x \in \mathbb{R}$
- $y \in \mathbb{R}$
- $0 \le x$
- $x \le y$

WTS $x x \le y y$

1. WTS $0 \le y$

   1. $x \le y$
   2. $0 \le y$
2. $0 \le y - x$
3. $0 \le x + y$
4. $\left(y - x\right) \left(x + y\right) \ge 0$
5. $x x \le y y$

# Powers of two by induction

WTS $2^{n} \ge n + 1$ by induction on $n$

1. WTS $2^{0} \ge 0 + 1$

   1. $2^{0} \ge 0 + 1$
2. Given:

   - $2^{n} \ge n + 1$

   WTS $2^{n + 1} \ge n + 1 + 1$

   1. $2 2^{n} \ge 2 \left(n + 1\right)$
   2. $2 \left(n + 1\right) \ge n + 1 + 1$
   3. $2^{n + 1} \ge n + 1 + 1$

# Squared norm in every dimension

Given:

- $\vec{x} \in \mathbb{R}^{n}$

WTS $\left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$ by induction on $n$

1. Given:

   - $\vec{x} \in \mathbb{R}^{1}$

   WTS $\left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$
2. Given:

   - $\forall \vec{x} \in \mathbb{R}^{n}, \left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$
   - $\vec{x} \in \mathbb{R}^{n + 1}$

   WTS $\left\lVert \vec{x} \right\rVert_{2}^{2} \ge 0$

# Quantified claims as ordinary steps

Given:

- $y \in \mathbb{R}$
- $1 > 0$
- $1 < y$

WTS $\forall x \in \mathbb{R}, x x \ge 0$

1. $\exists z > 0, z < y$
2. $\forall x \in \mathbb{R}, x x \ge 0$

# Existential evidence from direct subgoals

Given:

- $y \in \mathbb{R}$
- $1 < y$

WTS $\exists x > 0, x < y$

1. WTS $1 > 0$
2. WTS $1 < y$

# Existential involving inferred dimensions

Given:

- $A \in \mathbb{R}^{n \times n}$
- $A B = I$

WTS $\exists C, C A = I$

1. $B A = I$
2. $\exists C, C A = I$

# Determinant of a diagonal matrix

Given:

- $z \in \operatorname{Seq}_{n}(\mathbb{R})$

WTS $\det(\operatorname{diag}(z)) = \prod_{i=1}^{n}z_{i}$

# Sum of the first naturals by induction

WTS $2 \sum_{i=1}^{n}i = n \left(n + 1\right)$ by induction on $n$

1. WTS $2 \sum_{i=1}^{1}i = 1 \left(1 + 1\right)$
2. Given:

   - $2 \sum_{i=1}^{n}i = n \left(n + 1\right)$

   WTS $2 \sum_{i=1}^{n + 1}i = \left(n + 1\right) \left(n + 1 + 1\right)$

# Diagonal mapped square roots

Given:

- $\lambda \in \operatorname{Seq}_{2}(\mathbb{R})$
- $\lambda_{1} \ge 0$
- $\lambda_{2} \ge 0$

WTS $\operatorname{diag}(\operatorname{map}_{i=1}^{2}\lambda_{i}^{\frac{1}{2}}) \operatorname{diag}(\operatorname{map}_{i=1}^{2}\lambda_{i}^{\frac{1}{2}}) = \operatorname{diag}(\lambda)$

# Ellipsis in a given

Given:

- $n = 2$
- $c \in \operatorname{Seq}_{n}(\mathbb{R})$
- $A = \operatorname{diag}(c_{1}, \ldots, c_{n})$

WTS $A = \operatorname{diag}(c)$

# Ellipsis using enclosing givens

Given:

- $n = 2$
- $c \in \operatorname{Seq}_{n}(\mathbb{R})$
- $d \in \operatorname{Seq}_{n}(\mathbb{R})$
- $\operatorname{diag}(c) = \operatorname{diag}(d)$

WTS $\operatorname{diag}(c_{1}, \ldots, d_{n}) = \operatorname{diag}(c)$

1. WTS $\operatorname{diag}(c_{1}, \ldots, d_{n}) = \operatorname{diag}(c)$

# Ellipsis error localization

Given:

- $n = 2$
- $c \in \operatorname{Seq}_{n}(\mathbb{R})$
- $d \in \operatorname{Seq}_{n}(\mathbb{R})$

WTS $\operatorname{diag}(c) = \operatorname{diag}(c)$

1. $\operatorname{diag}(c) = \operatorname{diag}(d)$
2. $\operatorname{diag}(c_{1}, \ldots, d_{n}) = \operatorname{diag}(c)$
3. $\operatorname{diag}(c_{1}, \ldots, c_{n}) = \operatorname{diag}(c)$

# Scalar set comprehension

Given:

- $y \in \left\{x \in \mathbb{R} : x > 0\right\}$

WTS $y + 1 \in \left\{x \in \mathbb{R} : x > 0\right\}$

1. $y > 0$
2. $-1 \in \left\{x \in \mathbb{R} : x > 0\right\} \implies 0 = 1$

# Matrix set comprehension

Given:

- $n = 2$
- $A \in \left\{X \in \mathbb{R}^{n \times n} : \operatorname{tr}(X) > 0\right\}$

WTS $A + A \in \left\{X \in \mathbb{R}^{n \times n} : \operatorname{tr}(X) > 0\right\}$

# Set membership error localization

Given:

- $\vec{A} \in \mathbb{R}^{2}$

WTS $\vec{A} = \vec{A}$

1. $\vec{A} \in \left\{X \in \mathbb{R}^{2 \times 2} : \det(X) > 0\right\}$
2. $\vec{A} \in \left\{\vec{X} \in \mathbb{R}^{2} : \vec{X}\right\}$
3. $\vec{A} = \vec{A}$

# Null space is closed under addition

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{x} \in \mathbb{R}^{2}$
- $\vec{y} \in \mathbb{R}^{2}$
- $\vec{x} \in \operatorname{Nul}(A)$
- $\vec{y} \in \operatorname{Nul}(A)$

WTS $\vec{x} + \vec{y} \in \operatorname{Nul}(A)$

# Gram matrix has the same null space

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $\operatorname{Nul}(A^\top A) = \operatorname{Nul}(A)$

# Type expression is its full universe

WTS $\left\{x \in \mathbb{R} : \operatorname{true}\right\} = \mathbb{R}$

# Invertible matrix has full range

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{x} \in \mathbb{R}^{2}$
- $\det(A) \ne 0$

WTS $\vec{x} \in \operatorname{Range}(A)$

# Nonzero left-null vector is outside the range

Given:

- $A \in \mathbb{R}^{2 \times 2}$
- $\vec{z} \in \mathbb{R}^{2}$
- $A^\top \vec{z} = \mathbb{0}$
- $\vec{z} \ne \mathbb{0}$

WTS $\vec{z} \notin \operatorname{Range}(A)$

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

1. $\vec{x} = A \vec{u}$
2. $\vec{y} = A \vec{v}$
3. $a \vec{x} + b \vec{y} = A \left(a \vec{u} + b \vec{v}\right)$
4. $a \vec{x} + b \vec{y} \in \operatorname{Range}(A)$

# Sequence entries form a finite set

Given:

- $s \in \operatorname{Seq}_{2}(\mathbb{R})$

WTS $s_{1} \in \left\{s\right\}$

# Empty set has no real members

Given:

- $x \in \mathbb{R}$

WTS $x \notin \emptyset$

# Range and transposed null space intersect trivially

Given:

- $A \in \mathbb{R}^{2 \times 2}$

WTS $\operatorname{Nul}(A^\top) \cap \operatorname{Range}(A) = \left\{\mathbb{0}\right\}$

# Positive existential skolemization

Given:

- $c \in \mathbb{R}$
- $c > 0 \land \left(\exists a, a > 0\right)$

WTS $c > 0$

# Negative universal skolemization

Given:

- $c \in \mathbb{R}$
- $\left(\forall a, a = a\right) \implies c > 0$

WTS $c > 0$

# Independent facts cross multiple block boundaries

Given:

- $y \in \mathbb{R}$

WTS $\exists x > 0, x = x$

1. WTS $0 = 0$

   1. WTS $0 = 0$

      1. $1 > 0$
      2. $1 = 1$
      3. $y = y$
2. $y = y$

# Independent facts survive a failed goal

WTS $\exists x > 0, x = x$

1. WTS $0 = 1$

   1. $1 > 0$
   2. $1 = 1$
2. $0 = 1$

# Explicit implication introduction exports a discharged fact

Given:

- $x \in \mathbb{R}$

WTS $x > 0 \implies x > 0$

1. Given:

   - $x > 0$

   WTS $x = 0$

   1. $x \ge 0$
   2. $x > 0 \implies x > 0$
2. $x > 0 \implies x > 0$
3. $x \ge 0$

# Explicit universal introduction exports a quantified fact

Given:

- $b \in \mathbb{R}$

WTS $\forall t \in \mathbb{R}, t t \ge 0$

1. Given:

   - $a \in \mathbb{R}$

   WTS $0 = 0$

   1. $a a \ge 0$
   2. $\forall t \in \mathbb{R}, t t \ge 0$
2. $\forall t \in \mathbb{R}, t t \ge 0$
3. $b b \ge 0$
4. $a = a$

# Remaining assumptions prevent universal introduction

WTS $\forall t \in \mathbb{R}, t > 0$

1. Given:

   - $a \in \mathbb{R}$
   - $a > 0$

   WTS $a > 0$

   1. $\forall t \in \mathbb{R}, t > 0$
2. $\forall t \in \mathbb{R}, t > 0$

# Local existential witnesses cannot be generalized

Given:

- $\exists x \in \mathbb{R}, x > 0$

WTS $\forall t \in \mathbb{R}, t > 0$

1. WTS $a > 0$

   1. $a > 0$
   2. $\forall t \in \mathbb{R}, t > 0$
2. $a = a$

# Explicit conjunction rules

Given:

- $x \in \mathbb{R}$
- $y \in \mathbb{R}$
- $x > 0 \land x < 2$
- $y > 0$

WTS $x < 2 \land y > 0$

1. $x < 2$
2. $x > 0 \land y > 0$

# Conjunction preparation for universal elimination

Given:

- $\forall t \in \mathbb{R}, \left(t > 0 \land t < 2\right), t = t$
- $1 > 0 \land 3 > 0$
- $1 < 2 \land 3 < 4$

WTS $1 = 1$

1. $1 = 1$
