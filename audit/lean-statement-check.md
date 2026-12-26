Verdict: EQUIVALENT

# Lean statement of Lemma 9 (Successive pivots) compared with the paper

Date: 2026-12-26. Reviewer: Claude Opus 5.6 (AI), by reading only.

Files reviewed:

| File | SHA-256 |
|---|---|
| `Defs.lean` | `88703bd638c43e1b4a770f7396f05a95b2e2fa2c5907d42459e5319cd7aade86` |
| `Theorems.lean` | `75e08fbd87e22b0381c32161799194a1fdfc44ed5589801e47cf3c5312a790ec` |

Compared with `paper/geometry.tex` (SHA-256 `6d630b9b…`), `paper/deletion.tex` (`f4642188…`) and `paper/exact.tex` (`5bb227e1…`). Mathlib definitions were read in the source of v4.36.0. In the compiled paper the lemma is number 9, as the Lean comments say.

Scope. This report judges the statement and the definitions. The Lean proof is still `sorry`, and nothing was compiled for this check. How the terms elaborate was worked out by hand. `Fin.castLE` and `Nat.succ_le_of_lt` belong to the Lean core library, whose source was not at hand, so they are taken with their standard meaning.

**Defects: none in the statement or the definitions.** Two comments are inaccurate or loose (see "Comments"). Neither affects the mathematics.

## Clause by clause

| Clause | Paper | Lean | Relation | Reason |
|---|---|---|---|---|
| Orthogonal projection | "$P$ an orthogonal projection of order $N$" | `P : Matrix (Fin N) (Fin N) ℝ`, `P.IsSymm`, `IsIdempotentElem P` | equal | The two hypotheses unfold to `Pᵀ = P` and `P * P = P`. A real matrix is an orthogonal projection exactly when both hold. |
| Rank | "rank $r$" | `P.rank = r` with `r : ℕ` | equal | `Matrix.rank` is the dimension of the range of `P` acting on vectors. `r` is determined by `P`, so quantifying over it adds nothing. |
| Entry hypothesis | $\max_{i,j}\lvert P_{ij}-(r/N)1_{i=j}\rvert\le CN^{-1/5}$ | `∀ i j, \|P i j - (if i = j then (r : ℝ) / N else 0)\| ≤ C * (N : ℝ) ^ (-(1 / 5) : ℝ)` | equal | A maximum is at most a number exactly when every term is. `r / N` is real division. The exponent is the real number −1/5. |
| Choice of indices | "Choose $k$ indices one at a time, uniformly without replacement" | uniform law on `Fin k ↪ Fin N`, by counting | equal | Each ordered sequence of `k` distinct indices has probability $1/(N(N-1)\cdots(N-k+1))$ in both. The number of injections is this falling factorial (`Fintype.card_embedding_eq`). |
| Room left | "$r-k\ge cN$ for a fixed $c>0$" | `0 < c`, `c * N ≤ (r : ℝ) - k` | equal | The subtraction is in ℝ, so it is not truncated at zero. |
| Quantifiers and constant | $O_{C,c}(\cdot)$ | `(C c : ℝ) (hc : 0 < c) : ∃ B, ∀ N r k P, …` | equal | `B` is chosen after `C` and `c` and before `N`, `r`, `k`, `P`, so it depends on `C` and `c` only and is uniform in the rest. The Lean bound holds for all `N`, not only large `N`. For $N\ge1$ this is the same claim: a probability is at most 1, so a larger `B` absorbs any finite range of `N`. |
| Failure probability | "Except with probability $O(N^{-11/5})$" | `failureProbability P c k ≤ B * (N : ℝ) ^ (-(11 / 5) : ℝ)` | equal | The bound is on the probability of the complement of the whole conclusion. |
| Ratios of consecutive minors | "the ratio of each principal minor … to the preceding one is at least $c/2$" | for every `t < k`: `0 < minor_t` and `c / 2 ≤ minor_{t+1} / minor_t` | equal | There are `k` ratios in both, starting with $P_{e_0e_0}/1$. The paper needs nonzero denominators for the ratio to make sense. Lean says so explicitly, and this adds nothing (see below). |
| Final minor | "In particular the final minor is at least $(c/2)^k$" | `(c / 2) ^ k ≤ minor P e le_rfl` | equal | `le_rfl` forces `t = k`, so this is the determinant of the full compression. |
| Positive definiteness | "the compression of $P$ to the chosen coordinates is positive definite" | `(P.submatrix e e).PosDef` | equal | `Matrix.PosDef` means Hermitian with $x^{*}Mx>0$ for $x\ne0$. Over ℝ this is symmetric positive definite. |

The Lean event is the conjunction of all these conclusions, while the paper states the ratio bound and derives the others by "in particular". The two events are the same set of ordered choices when `c > 0` and `P` is symmetric:

1. The minor of order 0 is 1. If the minor of order `t` is positive and the next ratio is at least `c/2 > 0`, the minor of order `t+1` is positive. So the ratio bound implies the positivity clause. If a denominator were zero, Lean would give the ratio the value 0, and `c/2 ≤ 0` would fail, so division by zero cannot make the ratio bound true.
2. The product of the `k` ratios is the final minor, so it is at least $(c/2)^k$.
3. All leading principal minors of the symmetric matrix `P.submatrix e e` are positive, so it is positive definite by Sylvester's criterion.

So writing the conjunction neither strengthens nor weakens the lemma.

## The definitions

**`minor`.** `P.submatrix f f` has entries `P (f i) (f j)`. Here `f s = e (Fin.castLE ht s)`, and `Fin.castLE` keeps the value of `s`. So `minor P e ht` is the determinant of the matrix with entries $P_{e_a e_b}$ for $0\le a,b<t$, in the order chosen. Rows and columns use the same map. For `t = 0` it is 1 (`Matrix.det_fin_zero`). The comment is correct.

**`PivotsBounded`.** `ht.le : t ≤ k` gives the minor of order `t`, and `Nat.succ_le_of_lt ht` gives the minor of order `t+1`. The quotient is next over current, which is the pivot $Q_{ll}$ of the proof in the appendix. The power `(c / 2) ^ k` has a natural number exponent. The definition is right. Its comment is loose (see "Comments").

**`failureProbability`.** The numerator counts the injections that violate `PivotsBounded`, the denominator counts all injections, and both are cast to ℝ before the division. The classical decidability instance only allows the set to be filtered and does not affect the count. The denominator is zero only when `k > N`. Lean then returns 0/0 = 0, which is not a probability. The hypotheses exclude this case: they give `k ≤ r - cN ≤ r ≤ N`.

**Real powers.** In `(N : ℝ) ^ (-(1 / 5) : ℝ)` the ascription covers the whole exponent, so `1 / 5` is real division and the exponent is −1/5. It is not integer division, and the minus sign belongs to the exponent. The same holds for `-(11 / 5)`. For `N ≥ 1` the value is $\exp(-\tfrac15\log N)$. For `N = 0` it is 0 (`Real.zero_rpow`, nonzero exponent).

## Degenerate cases

| Case | Status | Reason |
|---|---|---|
| `N = 0` | true | The rank is 0, and `0 ≤ 0 - k` forces `k = 0`. The only choice is the empty one, and it satisfies `PivotsBounded`: no ratios, `1 ≤ 1`, and an empty matrix is positive definite. The claim reads `0 ≤ B * 0`. |
| `k = 0`, `N ≥ 1` | true | The empty choice satisfies the conclusion, so the failure probability is 0. This needs `B ≥ 0`, which the choice of `B` allows. |
| `k = N`, `N ≥ 1` | vacuous | `r ≤ N`, so `r - k ≤ 0 < cN`. The same holds for every `k ≥ r`, in particular for `k > N`. |
| `r = N` | true | An idempotent of full rank is the identity. All minors are 1, and the hypotheses force `c ≤ 1`, so the failure probability is 0. |
| `r = 0`, `N ≥ 1` | vacuous | `0 - k ≥ cN > 0` is impossible. |
| `C < 0` | vacuous for `N ≥ 1` | The entry hypothesis would bound an absolute value by a negative number. `N = 0` is covered above. |
| `C = 0` | true | Then `P = (r/N) I`. Idempotence gives `r/N ∈ {0, 1}`, and `r = 0` is excluded, so `P = I`. |
| `c > 1` | vacuous for `N ≥ 1` | `r - k ≤ N < cN`. |

I found no case that the paper tacitly excludes and in which the Lean statement fails. The one case that the paper's asymptotic notation leaves open is `N = 0`, and there the Lean statement is true.

To answer the question of truth, I also read the proof in the appendix for hidden restrictions on size. The recursion needs $a\ge c$ and an order $j\ge 2$ with $j\ge cN$ at every step. All of this follows from $r-k\ge cN$ for every `N ≥ 1`: at order $j\ge N-k$ we have $a=1-(N-r)/j\ge(r-k)/(N-k)\ge c$, and $N-k\ge r-k\ge cN>0$. The starting estimate and Markov's inequality hold for every `N ≥ 1` with constants that depend on `C` and `c` only. So the paper's argument proves the Lean statement, with `N = 0` handled separately.

## The statement is not vacuous

Let $n=2^a$, let $H$ be the Sylvester–Hadamard matrix of order $n$, and put $X=H/\sqrt n$ and $N=n^2$. On $\mathbb R^{n\times n}$ let
$$PZ=\tfrac12\,(Z+XZ^{\top}X).$$

- $P$ is symmetric and idempotent, since $X$ is orthogonal. Its trace, hence its rank, is $r=n(n+1)/2$, so $0<r<N$ for $n\ge2$.
- The diagonal entries are $\tfrac12+\tfrac1{2n}=r/N$ exactly. The off-diagonal entries are at most $\tfrac1{2n}=\tfrac12N^{-1/2}\le\tfrac12N^{-1/5}$ in absolute value. So the entry hypothesis holds with $C=\tfrac12$.
- With $k=\lfloor N/4\rfloor$ we have $r-k\ge N/4$, so the last hypothesis holds with $c=\tfrac14$.

All hypotheses hold for infinitely many `N` with the same `C` and `c`. The failure event is not empty either. For $n\ge8$ we have $2n\le k$, so some choices contain two full columns $a,b$ of positions. The matrix $Z=X(e_ae_b^{\top}-e_be_a^{\top})$ is nonzero, is supported on those columns and satisfies $PZ=0$, so the compression is singular. The lemma therefore bounds a positive probability in this family.

## The uses in the paper

**Lemma 10 (label `jac`).** The Lean statement gives what is needed.

- Here $r=k+p$ with $p=\lceil\delta N\rceil$, so $r-k\ge\delta N$, and the lemma applies with $c=\delta$. The clause on the final minor is the bound $\det(R_kPR_k^{\top})\ge(\delta/2)^k$ that the proof uses.
- $R_k$ lists the first `k` entries of a random sample in random order. That is a uniform injection.
- $P$ is random and independent of the choice. The proof conditions on $P$, which requires a constant uniform over $P$. The order of quantifiers in Lean provides this.

**Lemma 13 (Local uniqueness).** The Lean statement gives what is needed, after one short step.

- The order is $N_\Delta$, the rank is $N_\Delta-d_\Delta$, `k` is the number of missing entries, $C=1$ and $c=\delta/2$. The clause used is positive definiteness.
- The missing entries form a uniform *set* of given size, while Lean speaks of an ordered choice. Positive definiteness of a compression does not depend on the order, and each set of size `k` comes from exactly `k!` injections, so the probabilities agree. The paper takes this step silently. A formalization of Lemma 13 would have to state it.
- There are $O(n^2)$ maps $\Delta$ and $N_\Delta\ge n^2-2n$, so the exponent −11/5 gives a total of $O(n^{-12/5})$.

**The remark on Hadamard matrices at the end of Section "Exact recovery".** This is the family of the previous section with $k\le(\frac12-\delta)n^2$. Then $r-k\ge\delta n^2$, and the lemma applies with $C=\tfrac12$ and $c=\delta$. The same step from sets to ordered choices is needed.

In all three uses the coordinates are matrix positions rather than elements of `Fin N`. Any numbering of the positions carries the statement over.

## Comments

1. *Loose.* The comment on `PivotsBounded` says that "each principal minor along the chosen indices is positive before the last step and its ratio to the preceding one is at least `c / 2`". Read literally, "its" refers to a minor before the last step, which would leave out the last ratio and include a ratio for the minor of order 0. The Lean text is right. Suggested wording: "for each `t < k` the minor of order `t` is positive, and the ratio of the minor of order `t + 1` to it is at least `c / 2`".
2. *Inaccurate, not mathematical.* The header of `Defs.lean` says that every file of the project is a module that starts with `module`, imports with `public import` and wraps its declarations in a public section. At the time of this check the audit file that prints the axioms starts with a plain `import` and is not a module. "Every file of the library" would be correct.

The other comments agree with the Lean text, including the statement of the lemma above the theorem and the claim that `B` depends on `C` and `c` only.

## Suggestions (optional)

1. Add to the comment on `failureProbability` that it is a probability when `k ≤ N`, which the hypotheses of the theorem imply, and that its value for `k > N` is 0 by convention.
2. Mention beside `PivotsBounded` that for `c > 0` and symmetric `P` the ratio bound implies the other clauses, so that a reader sees that the conjunction is the paper's lemma and not a stronger one.
3. If later results are formalized, add a corollary for a uniformly random `k`-element set, with positive definiteness as its conclusion, and a version for an arbitrary finite index type. These are the forms that Lemma 13 and the remark on Hadamard matrices use.
