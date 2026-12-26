Verdict: EQUIVALENT WITH REMARKS

# Theorem 3(a) in the paper and in Lean: comparison of the statements

Date: 2026-12-26. Examiner: Claude Opus 5.6, reading only. I had not seen this work before.

The Lean theorems say what Theorem 3(a) says, and slightly more. The remarks are about comments. One comment is out of date and has to be changed. No statement has to be changed.

What this examination does not cover: I ran no Lean and judged no proofs. The five Lean files import others that I was not given. The five files contain no `sorry` and no `axiom`, but I cannot say this of the imported files. The statements examined here use only Mathlib and definitions in the five files, so the imported files do not matter for their meaning, unless one of them replaces a standard Mathlib structure. I saw no sign of that.

## Files read

| File | SHA-256 |
|---|---|
| main.tex | `66048fd97a725f873adaca1b3fcde139f6cd42c50f9623f0b990ad2d19d6d523` |
| exact.tex | `5bb227e12d966f0b0d3e5bcbb95478470ae4ab3d3bcf330b50cce61b1ec9e2a8` |
| geometry.tex | `6d630b9b6632f2492c42f9104037637749634a6cac105c2eba4931d885f6ff68` |
| OrbitDefs.lean | `18aa002b3395bfd75f66b07d6aa2a04a6d0ee3e0b3e1c84c54c33de4ce7fd338` |
| ExactCount.lean | `d90b8426ea6f3abe850b987cb10c30ea633d33c70104b1ef460e00c2502dae8f` |
| Impossibility.lean | `7237b2b04d6059db5ac3260f132b5b0737f4fa0544c45f638ab756db80064aa9` |
| RandomOrthogonal.lean | `fee686819b0b04cdc78d399a2eebc99bbbec13b86834209fa69e825bc70a6b69` |
| TitleTheorem.lean | `e9566782216dbd69e28a9a49dfe5ecab757ba1524f9ee19a7e158feebc10c185` |

Of the paper I read the subsections "One list of numbers" and "Results" in main.tex up to Theorem 4 with the paragraphs after it, all of exact.tex, and the part of geometry.tex up to the lemma "The two counts" and its proof. In the Mathlib source (4.36.0) I looked up the orthogonal group, Haar measure, the measurable structure on matrices and on subtypes, `Measure.real`, `Finset.powersetCard` and `LinearMap.funLeft`.

## Question 1: clause by clause

"Fixed set" means `exact_recovery_impossible`. "Random set" means `successProbability_eq_zero`.

| Clause in the paper | Lean | Judgment |
|---|---|---|
| "For each n let S be any nonnegative diagonal matrix, with no bound on its entries" | `s : Fin n → ℝ`, any real numbers, for every `n` | Lean is more general. It also allows negative numbers. Then the speeds are still the singular values of the differential, up to sign, so `exactCount` is still the dimension of the orbit. |
| X = U S Vᵀ | `svdMatrix s U V`, which is `U * diagonal s * Vᵀ` | Same. |
| U, V uniform (Haar) in O(n) | `μ` on `Matrix.orthogonalGroup (Fin n) ℝ` with `IsHaarMeasure` and `IsProbabilityMeasure` | Same. In Mathlib this group is the set of real matrices with A Aᵀ = 1. The two conditions determine `μ`, and `exists_haar_probability` says that such a `μ` exists. |
| U and V independent | product measure `μ.prod μ` | Same. |
| Independent random seed | a second factor `τ`, any probability measure on any measurable space `T` | Same, with no restriction on the kind of seed. |
| Ω is a uniformly random set of m positions, independent of X | Random set: average over all sets in `Finset.powersetCard m univ`. Fixed set: every Ω with `Ω.card < exactCount s` | Random set: same. Fixed set: stronger, because it holds for each Ω and not only on average. |
| "measurable function of S, Ω, the revealed entries and an independent random seed" | `g : (Ω → ℝ) × T → Matrix`, each entry of the output measurable, jointly in data and seed. `g` is chosen after `s`, `Ω`, `μ` and `τ` | Lean covers the paper. If a function is measurable in all its arguments, then it is measurable in the data and the seed when S and Ω are fixed. Lean asks for no measurability in S. Ω has finitely many values, so nothing is needed there. |
| "measurable" means Borel (exact.tex) | product σ-algebra on `Ω → ℝ` and on matrices | Same. For finitely many real coordinates the product σ-algebra is the Borel one. |
| "equals X" | equality of matrices | Same. The output may be any matrix. It need not have the right singular values. |
| "with probability zero" | the measure of the event is `0`. In the random set version, the average of these probabilities is `0` | Same. The event is measurable, and this is shown inside the proof. |
| m < D | `Ω.card < exactCount s`, `m < exactCount s` | Same. See question 2. |

## Question 2: is `exactCount` the paper's D?

Yes, in both forms.

*Number of nonzero speeds.* `exactCount s` counts the pairs i < j with s_i + s_j ≠ 0 and adds the number of pairs i < j with s_i ≠ s_j. A speed (s_i + s_j)/√2 or |s_i − s_j|/√2 is nonzero exactly in these cases. The n zeros that the paper appends to its list do not count in either version.

*Closed formula.* `exactCount_formula` says, for nonnegative s,

2D + 2z(z−1) + Σ m(m−1) = 2n(n−1),

where z is the number of zeros and the sum runs over the distinct nonzero values, which are positive because s ≥ 0. This is twice the paper's formula (2), with the subtracted terms moved to the other side. The natural-number convention 0 − 1 = 0 does no harm, since it occurs only in products such as 0·(0−1).

The hypothesis s ≥ 0 is needed. For s = (1, −1) the count is 1, but the formula would give 2. The paper assumes s ≥ 0, so this is not a difference.

Checks by hand:

| Case | `exactCount` | Paper's formula |
|---|---|---|
| n = 0 | 0 | 0 |
| n = 1, any s | 0 | 0 |
| n = 2, s = (0, 0) | 0 | 2 − 2 = 0 |
| n = 2, s = (1, 1) | 1 | 2 − 1 = 1 |
| n = 2, s = (0, 1) | 2 | 2 |
| n = 2, s = (1, 2) | 2 | 2 |
| all zero | 0 | n(n−1) − n(n−1) = 0 |
| all equal and positive | n(n−1)/2 | n(n−1) − n(n−1)/2 |
| all distinct (at most one is zero) | n(n−1) | n(n−1) |

## Question 3: could the theorem be true for a bad reason?

I found no such reason.

* *Empty hypothesis.* If n ≥ 2 and s ≥ 0 is not zero, then D ≥ n − 1 > 0, so there are sets with fewer than D positions. The Haar probability exists. If n ≤ 1 or S = 0, then D = 0 and no m is smaller than D. The paper's statement is empty in the same cases, and rightly so: for S = 0 the matrix is known, and for n = 1 a guess of the sign is right half of the time.
* *Measurability.* The condition is the one in the paper. It admits arithmetic, comparisons, limits of algorithms, and choices among several candidates by a Borel rule. A method that gives up can return a fixed matrix. No natural method is excluded.
* *Empty family of sets and division by zero.* `successProbability` divides by the number of sets with m positions. That number is zero only if m > n². Since m < D ≤ n(n−1) ≤ n², this never happens under the hypothesis. `exactCount_le` states the bound. The fixed set version has no division at all.
* *Conversion to real numbers.* `Measure.real` turns an infinite value into 0. All measures here are probabilities, so this does not occur.
* *Order of the quantifiers.* The method is chosen after everything except the random matrices, the seed and, in the random set version, the set. This is the strongest order for an impossibility theorem.

*Is something in the paper stronger?* No. *Is something in Lean stronger?* Yes, in four ways: every fixed set is covered, s may have negative entries, no measurability in S is required, and in the fixed set version the seed and its law may depend on Ω.

## Question 4: the two statements for orthogonal matrices

*`orthogonal_recovery_impossible`.* It says what its comment says. X itself has the Haar law, the seed is independent, and Ω has fewer than n(n−1)/2 elements. The division is exact because n(n−1) is even. The set Ω is fixed in advance. The comment does not say this. A method that chooses the next position after seeing earlier entries is not covered, and the paper does not claim it either.

*`random_orthogonal_product_determined`.* It says what its comment says. I compared it with two statements.

* With `random_orthogonal_determined`: the bound on m, the averaging over sets, the property `Determined`, and the order "for all δ, ε there is n₀, for all n ≥ n₀ and all m" are the same. The only difference is the law of X: Haar in one, and U Vᵀ with independent Haar U and V in the other. These laws are equal.
* With Theorem 3(b) for S = I: the matrices with all singular values equal to one are the orthogonal matrices, so "the only matrix with these singular values that has the revealed entries" is `Determined`. D is n(n−1)/2. The paper says "with probability tending to one" for a sequence m = m(n). Lean has one n₀ for all m, which is equivalent to the paper's statement for all such sequences.

If m > n², the quotient is 0/0 = 0 and the inequality holds for no reason of substance. There is no set with m positions then, so nothing is claimed that the paper does not claim. The comment on `ambiguityProbability` explains this convention. The comment on `random_orthogonal_product_determined` does not.

The set of matrices that are not determined is not shown to be measurable. The measure is then an outer measure, and an upper bound for it is at least as strong. The comment on `ambiguityProbability` says so correctly.

## Question 5: `tangentMap`

The definition and the comment are correct. The derivative of (U, V) ↦ U X Vᵀ at the identity in the direction (K, L), with K and L skew-symmetric, is K X + X Lᵀ = K X − X L. With K = A − Aᵀ and L = B − Bᵀ this is the formula in Lean. Every skew-symmetric matrix has the form A − Aᵀ, so the range contains all directions. The set of matrices with the singular values of X is the orbit of X under this action of a compact group. So it is a manifold, and its tangent space at X is the range of the derivative at the identity. This holds for every X.

It agrees with the paper's T(A, B) = AS − SB when X = S. The map `tangentMap` is used in proofs only. It does not occur in the statements of question 1.

## Question 6: the comments

One comment is wrong as the files now stand:

* RandomOrthogonal.lean, at the top: "Such a product is again a Haar matrix, by invariance. That step is not formalized." The second sentence is out of date. `random_orthogonal_product_determined` in Impossibility.lean states the theorem for the product U Vᵀ.

Three comments are loose:

* Impossibility.lean, title at the top and first words of the comment on `exact_recovery_impossible`: "Too few entries do not determine the matrix". The theorem says that no measurable method returns X with positive probability. "Determined" is a defined word in this library (`Determined`: no other orthogonal matrix has the same entries), and Lean does not state that a second matrix exists. This does follow, by a standard theorem on measurable inverses, but it is not one of the Lean statements. The text below the title is exact.
* Impossibility.lean, at the top: "At the end are two consequences for orthogonal matrices, [...] and Theorem 3(b) in the form of the paper, with `X = U Vᵀ`." The second statement is a consequence of the theorem in TitleTheorem.lean, not of the theorem in this file. It is Theorem 3(b) for S = I only. The words "for orthogonal matrices" say this, but it is easy to miss.
* Impossibility.lean, `orthogonal_recovery_impossible`: "every measurable function of fewer than `n (n - 1) / 2` entries of `X`". The positions are fixed in advance.

One comment says less than it could: "Let `s` be any list of singular values". The theorem holds for any list of real numbers.

The other comments on definitions and on the theorems examined here are accurate. TitleTheorem.lean also describes its proof with the words "good" and "linked", which are defined in files that I was not given. The description agrees with the statements in that file, but I could not check the two definitions.

## Required changes

1. RandomOrthogonal.lean, at the top: replace "That step is not formalized." For example: "The theorem for `X = U * Vᵀ` is `random_orthogonal_product_determined` in `Impossibility.lean`."

No change to a definition or a theorem statement is required.

## Optional changes

1. Impossibility.lean, title and first words of the comment on `exact_recovery_impossible`: "No method recovers the matrix from too few entries" is closer to the theorem.
2. Impossibility.lean, at the top: say that the last statement follows from `random_orthogonal_determined` and is Theorem 3(b) for S = I.
3. `orthogonal_recovery_impossible`: write "entries of `X` at fewer than `n (n - 1) / 2` fixed positions".
4. `successProbability` and `random_orthogonal_product_determined`: mention that the value is 0 by convention if m > n². For the first, add that this cannot happen when m < D.
5. `exact_recovery_impossible`: mention that `s` may be any list of real numbers, and that nonnegativity is needed only for the closed formula of D.
