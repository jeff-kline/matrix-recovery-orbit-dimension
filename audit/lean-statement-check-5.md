Verdict: EQUIVALENT

# Theorem "Exact recovery", part (b): the paper's statement against the Lean statement

Date: 2026-12-26. Reviewer: Claude Opus 5.6 (`claude-opus-5-6`).

**Scope.** This report compares two statements by reading. Lean was not run, no numerical experiment was made, and no proof was judged. The proof of the Lean statement is still open and ends in `sorry`, so nothing here says that the theorem has been proved in Lean. The reviewer had not worked on the text or the Lean files. The session did contain general project notes on the status of the formalization, so this was not a blind review. The notes were not used as evidence.

## Files read

SHA-256 values are from `SHA256SUMS`. All eight files matched it.

| File | Part read | SHA-256 |
|---|---|---|
| `Spectrum.lean` | all | `ee5cab21284e0ee07c36f027207ada6199531239cc0360adc8260414ab4aa411` |
| `OrbitDefs.lean` | all | `18aa002b3395bfd75f66b07d6aa2a04a6d0ee3e0b3e1c84c54c33de4ce7fd338` |
| `ExactCount.lean` | all; statements compared, proofs not judged | `9ac93de41c88097a1917b119ef437e35e2d7e5ffa09de7905da9d4b06aaa410b` |
| `RandomOrthogonal.lean` | all; same | `ee5bd3c9d618da96948aa79e6d0b5b1b4f100ccdf931ae3c1755ceeeed03ff03` |
| `Impossibility.lean` | all; same | `754214f575f085a76773d82d5bef0eec5798310b5148883ad0e2e51ac52b4c1d` |
| `main.tex` | the setting, the counts, the theorem and the text around it | `66048fd97a725f873adaca1b3fcde139f6cd42c50f9623f0b990ad2d19d6d523` |
| `exact.tex` | all, for the meaning of the statement | `5bb227e12d966f0b0d3e5bcbb95478470ae4ab3d3bcf330b50cce61b1ec9e2a8` |
| `geometry.tex` | the subsection on speeds and counts | `6d630b9b6632f2492c42f9104037637749634a6cac105c2eba4931d885f6ff68` |

The definitions of the orthogonal group, the measurable structure on matrices, Haar measure, product measure, `Measure.real` and `Finset.powersetCard` were checked in the Mathlib source, version 4.36.0.

## The two statements

**Paper.** For each `n` let `S` be any nonnegative diagonal matrix, with no bound on its entries, and let `D` be the exact count. Let `X = U S Vᵀ` with `U`, `V` independent and Haar distributed on `O(n)`. Reveal a set `Ω` of `m` entries, chosen uniformly and independently of `X`. Fix `δ > 0` and let `m ≥ D + δn²`. Then, with probability tending to one, `X` is the only matrix with singular values `s₁, …, sₙ` that has the revealed entries.

**Lean, in words.** For all `δ, ε > 0` there is an `n₀` such that the following holds for all `n ≥ n₀`, all `m`, all nonnegative `s` with `D(s) + δn² ≤ m`, and every Haar probability measure `μ` on `O(n)`. The probability that `X = U S Vᵀ` is not determined by its entries on a uniformly random set of `m` positions is at most `ε`.

## Clause table

| Clause | Paper | Lean | Comparison |
|---|---|---|---|
| Order | each `n`, as `n → ∞` | `∃ n₀, ∀ n ≥ n₀` | Same. |
| Singular values | any nonnegative diagonal `S`, no bound | `s : Fin n → ℝ` with `∀ i, 0 ≤ s i` | Same. No order, distinctness or bound is assumed. |
| The matrix | `X = U S Vᵀ` | `svdMatrix s U V = U * diagonal s * Vᵀ` | Same. |
| Law of `U` and `V` | independent, Haar on `O(n)` | `μ.prod μ`, where `μ` is a Haar measure of total mass one on `Matrix.orthogonalGroup (Fin n) ℝ` | Same. The group is all of `O(n)`, with both signs of the determinant. Its σ-algebra is the Borel one. A Haar probability measure on a compact group is unique, so "every `μ`" means the one uniform law. |
| Law of `Ω` | uniform among sets of `m` entries, independent of `X` | average over `powersetCard m univ` | Same. By independence the joint probability is the average over `Ω` of the probability for fixed `Ω`. |
| Exact count | number of nonzero speeds, equation (D) | `exactCount`: pairs `i < j` with `sᵢ + sⱼ ≠ 0`, plus pairs `i < j` with `sᵢ ≠ sⱼ` | Same. The statement of `exactCount_formula` is twice equation (D), with the subtracted terms moved to the other side. |
| Condition on `m` | `m ≥ D + δn²` | `(exactCount s : ℝ) + δ * n ^ 2 ≤ m`, in the real numbers | Same. Nothing is rounded. |
| Uniqueness | `X` is the only matrix with singular values `s₁, …, sₙ` that has the revealed entries | `DeterminedBy s Ω X`: every `U' S V'ᵀ` that agrees with `X` on `Ω` equals `X` | Same for the matrices `X` in the theorem. See question 1. |
| Conclusion | probability tends to one | probability of failure at most `ε` for `n ≥ n₀(δ, ε)` | Equivalent. See question 1. |

## Question 1: equivalent, stronger or weaker?

Equivalent. Two clauses need an argument.

**Uniqueness.** Let `s` be nonnegative. A real `n × n` matrix has singular values `s₁, …, sₙ`, counted with multiplicity, exactly when it has the form `U' S V'ᵀ` with `U'`, `V'` orthogonal. One direction is the singular value decomposition, where a permutation that puts the values in the order of `s` is absorbed into `U'` and `V'`. The other direction is immediate. So `DeterminedBy` quantifies over exactly the paper's class of matrices. In the theorem `X` itself belongs to this class and has its own revealed entries, so "every such matrix that agrees with `X` on `Ω` equals `X`" is the same as "`X` is the only one".

**Uniformity.** The paper speaks of a sequence `Sₙ` (and `mₙ`) that is arbitrary for each `n`. Lean gives one `n₀` that serves all `s` and `m`. In Lean `n₀` is chosen after `δ` and `ε` and before `n`, `m`, `s` and `μ`, so it depends on `δ` and `ε` only.

- *Lean implies the paper.* Given sequences `Sₙ` and `mₙ`, apply the Lean statement for each `ε`.
- *The paper implies Lean.* Suppose the Lean statement fails for some `δ` and `ε`. Then for infinitely many `n` there are admissible `sₙ` and `mₙ` with failure probability above `ε`. In particular `mₙ ≤ n²`, because the Lean value is `0` otherwise, and therefore `δ ≤ 1`. For the remaining `n` take `s = 0` and `m = n²`, which is admissible because `D = 0` and `δ ≤ 1`. This is a sequence allowed by the paper whose failure probability does not tend to zero, a contradiction.

So uniformity in `s` and in `m` is already contained in the paper's words "for each `n` let `S` be any". The Lean form makes it explicit and is not stronger.

## Question 2: could the Lean statement be true for a bad reason?

No such reason was found.

- **Empty hypotheses.** A Haar probability measure exists on `O(n)`; `exists_haar_probability` in `RandomOrthogonal.lean` states this. The condition on `m` can be met with `m ≤ n²` in cases with content. For `S = I` it is met whenever `δ ≤ 1/2`. It cannot be met for large `n` when `D/n²` is too close to one, for example when all singular values are distinct. The paper's statement is empty in the same cases.
- **`m > n²` and division by zero.** There is then no set of `m` positions, and Lean assigns the value `0/0 = 0`. The paper's statement does not cover this case, because no such `Ω` exists. The convention adds only true, empty instances. For `m ≤ n²` the divisor is the number of sets of size `m`, which is at least one.
- **Outer measure.** This cannot weaken the statement, since a bound on the outer measure is at least as strong as a bound on the measure of a measurable set. In fact the question does not arise. For fixed `Ω` the failure set is the union over `k ≥ 1` of the projections of the compact sets of quadruples `(U, V, U', V')` for which `U' S V'ᵀ` and `U S Vᵀ` agree on `Ω` and are at distance at least `1/k`. It is therefore a countable union of compact sets, hence Borel, and its outer measure is its probability.
- **Conversion to real numbers.** `Measure.real` sends an infinite measure to `0`. Here `μ.prod μ` is a probability measure, so every value lies between `0` and `1`. Mathlib's product measure has the value `0` by convention if the second factor is not s-finite. A probability measure is s-finite, so this does not apply. `exactCount` is a sum of two cardinalities, with no truncated subtraction.
- **Small `n`.** The choice of `n₀` may exclude finitely many `n`, as "tending to one" also does. The bound must then hold for every larger `n`, every `s` and every admissible `m`.

## Question 3: the docstrings and the header of `Spectrum.lean`

They are accurate for the theorem as stated. The theorem number is right: `th:exact` is the third numbered statement of the paper. The sentence "How large `n` must be depends only on `δ` and `ε`" matches the quantifiers. The docstring of `spectrumAmbiguity` correctly discloses the averaging, the outer measure and the convention for `m > n²`.

One sentence is loose when read apart from the theorem. The docstring of `DeterminedBy` says "`X` is the only matrix of the form `U S Vᵀ` …", but the definition accepts every matrix `X`. If `X` does not have that form and no matrix of that form agrees with it on `Ω`, then `DeterminedBy` holds, although `X` is not such a matrix. This never happens in the theorem, where `X = svdMatrix s U V`.

## Required changes

None, in the statement, the definitions or the docstrings.

## Optional changes

1. `DeterminedBy`, first sentence. Replace it by: "Every matrix of the form `U S Vᵀ`, with `U` and `V` orthogonal, that has the entries of `X` at the positions in `Ω` is equal to `X`. If `X` has this form, then it is the only such matrix with these entries." Keep the sentence about nonnegative `s`.
2. `random_matrix_determined`. Name the law and the class of competitors: "… the matrix `X = U S Vᵀ`, with independent uniformly random orthogonal matrices `U` and `V`, is determined among all matrices with the singular values `s` by its entries at `m` uniformly random positions, except with probability at most `ε`."
3. Header. `δ` and `D` are used without being introduced. Replace "Let `X = U S Vᵀ` with independent random orthogonal matrices `U` and `V`, and reveal `m ≥ D + δ n ^ 2` random entries." by "Let `X = U S Vᵀ` with independent random orthogonal matrices `U` and `V`, and let `D` be the exact count. Fix `δ > 0` and reveal `m ≥ D + δ n ^ 2` random entries."
4. `spectrumAmbiguity`. It could add that the failure set is a countable union of compact sets, so that its outer measure is its probability. This is not needed for the theorem.
5. `OrbitDefs.lean`, header. It says that the definitions are for Theorem 3(a). `svdMatrix` and `exactCount` now serve part (b) as well.
6. If the file is made public before the proof is finished, the header should say that the proof is open. At present it says "This is Theorem 3(b) of the paper" without that qualification.
