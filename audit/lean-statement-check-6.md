Verdict: EQUIVALENT

# Comparison of Theorem "Approximate recovery", part (b), with its Lean statement

## Scope

This report compares two statements: part (b) of the theorem labelled `th:approx` in the paper, and the Lean theorem `approximate_recovery_impossible`. The question is whether they say the same thing. No proof was judged. The Lean proof is open and ends in `sorry`, so the Lean file does not yet establish the theorem.

Lean was not run, so this report does not confirm that the file compiles. The meaning of each Mathlib definition was read in the source of Mathlib v4.36.0. All mathematical checks were made by hand.

Reviewer: Claude Opus 5.6 (model ID `claude-opus-5-6`).

## Files read

All seven files match `SHA256SUMS`.

| File | SHA-256 | Part read |
|---|---|---|
| `Approximate.lean` | `ca7c1dec45ec0fd8ea0625fd092a04d030b8eb28cc5561553cf563538eff9c1a` | all |
| `OrbitDefs.lean` | `066cd9c1f97dbfb53dd3bf42232c3134147b5244c2d1dc1bb6f8ca03eae64de4` | all |
| `RandomOrthogonal.lean` | `ee5bd3c9d618da96948aa79e6d0b5b1b4f100ccdf931ae3c1755ceeeed03ff03` | all |
| `Impossibility.lean` | `754214f575f085a76773d82d5bef0eec5798310b5148883ad0e2e51ac52b4c1d` | all |
| `main.tex` | `66048fd97a725f873adaca1b3fcde139f6cd42c50f9623f0b990ad2d19d6d523` | abstract, introduction and setting through the theorem on missing information; a label search also displayed a few single lines from later sections |
| `geometry.tex` | `6d630b9b6632f2492c42f9104037637749634a6cac105c2eba4931d885f6ff68` | from the start through the lemma "The two counts" and the volume lemma after it |
| `bits.tex` | `f1f499729fbdfe09185fd2b2a24f40313e8018e28f8d51d31e995f35765e334b` | all |

## The two statements in words

**Paper.** For each n let S be a diagonal matrix with entries s_1, ..., s_n in [0, L], where L is fixed. Let X = U S Vᵀ with U and V independent and Haar distributed on O(n). A set Ω of m positions, uniform and independent of X, is revealed. The error is measured by ‖Z‖_F / √n. Suppose that ν_n = (1/2n) Σ (δ_{s_i} + δ_{-s_i}) converges weakly to ν and that m/n² → b. If b < d(ν) = 1 − Σ_x ν({x})², then there is ε > 0 such that the supremum, over all measurable functions X̂ of S, Ω, the revealed entries and an independent seed, of P{‖X̂ − X‖_F/√n ≤ ε} tends to 0.

**Lean.** Let L be real and let `s n` be a list of n numbers in [0, L] for each n. Let ν be a probability measure on ℝ such that the averages (Σ_i (f(s_i) + f(−s_i)))/(2n) converge to ∫ f dν for every bounded continuous f. Let `m n / n^2` converge to b, where b < 1 − Σ_x ν({x})². Then there is ε > 0 such that for every η > 0 there is a threshold in n beyond which the following holds. For every Haar probability measure μ on O(n), every probability space (T, τ), and every family g_Ω of measurable maps from (revealed values, seed) to n × n matrices, the probability that g is within ε of X is at most η. That probability is the average over all sets Ω of size `m n` of the (μ × μ × τ)-measure of the event for that Ω.

## Clause table

| Clause | Paper | Lean | Same? |
|---|---|---|---|
| Singular values | 0 ≤ s_i ≤ L, L fixed, deterministic for each n | `hs`, `hL` for all n and i, `L : ℝ` fixed first | yes |
| Matrix | X = U S Vᵀ | `svdMatrix`: `U * diagonal s * Vᵀ` | yes |
| Law of U, V | independent, Haar on O(n) | `μ.prod μ`, μ a Haar probability measure | yes, μ is unique |
| Law of Ω | uniform on m-subsets, independent of X | average over `powersetCard m univ` | yes |
| Norm | ‖Z‖_F / √n | `√((∑ i, ∑ j, A i j ^ 2) / n)` | yes for n ≥ 1 |
| Limiting law | ν_n ⇒ ν | `SignedLawTendsto` | yes |
| Count | 1 − sum over atoms of ν({x})² | `1 - ∑' x : ℝ, ν.real {x} ^ 2` | yes, the family is summable |
| Sampling rate | m/N → b, N = n² | `m n / n ^ 2` tends to `b` | yes |
| Hypothesis | b < d(ν) | `b < approximateCount ν` | yes |
| Methods | measurable functions of S, Ω, the revealed entries, a seed | any family `g Ω`, each entry measurable in (values, seed), chosen after `s`, n, μ, τ | yes |
| Success | error at most ε | `scaledNorm (...) ≤ ε` | yes |
| Conclusion | there is ε > 0 with sup → 0 | `∃ ε > 0, ∀ η > 0, ∀ᶠ n, ∀ methods, probability ≤ η` | yes |

## Answers to the questions

### 1. Quantifiers

The Lean order is: L, s, ν, m, b; then ε; then η; then "for all large n"; then μ, T, τ, g.

- ε may depend on L, on the whole sequence of lists, on ν, on the sequence m and on b. It may not depend on η, n or the method. The paper fixes the same data before it says "there is ε > 0", so the dependence is the same.
- The threshold in n may depend on η, ε and the fixed data. It may not depend on μ, the seed space, its law or the method, because these are quantified after `∀ᶠ n in atTop`.
- For a fixed n, "every method has probability at most η" is the same as "the supremum is at most η". The probabilities are nonnegative. So "for every η > 0, eventually sup ≤ η" is exactly "sup → 0". The bound is uniform over methods in the sense of the paper.

The seed space ranges over `Type u` for one universe level u, and formally ε could depend on u. This has no effect. The event is measurable (question 6), so by Tonelli the success probability of a method with a seed is the τ-average of the success probabilities of the methods g(·, t) without a seed. Hence the supremum over all methods equals the supremum over deterministic methods, which does not involve u.

### 2. Methods

- **Form.** `g` has type `(Ω : Finset (Fin n × Fin n)) → (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ`. It receives the set, the values on the set, and the seed. It receives nothing else about X: in `approximationProbability` it is applied to `revealed Ω X` and `z.2` only.
- **Measurability.** For each Ω and each entry (i, j), the map `y ↦ g Ω y i j` must be measurable for the product of the Borel σ-algebra on `Ω → ℝ` and the σ-algebra of T. There are finitely many Ω, so this is joint measurability in Ω as well. The condition is also imposed for sets Ω whose size is not m. This excludes nothing, since a method can be set to 0 there.
- **Seed.** T is any measurable space and τ any probability measure on it. The measure `(μ.prod μ).prod τ` makes the seed independent of (U, V), and the average over Ω with the same τ makes it independent of Ω.
- **Dependence on S and n.** `g` is chosen after n and after the lists, so it may depend on them in any way. The paper asks for measurability in S. For a fixed S this is no restriction: a function given at one S extends to a measurable function of S by setting it to 0 elsewhere, because a single point is a Borel set. The two classes give the same supremum for each n.
- **Dependence on μ and τ.** Allowed in Lean, and without effect because μ is unique and the method may always be designed for its seed.

### 3. Convergence of the signed singular values

`SignedLawTendsto s ν` says that for every `f : BoundedContinuousFunction ℝ ℝ`,

(Σ_i (f(s_i) + f(−s_i))) / (2n) → ∫ f dν.

The left side is ∫ f dν_n for the paper's ν_n, with the factor 1/(2n), for every n ≥ 1. The value at n = 0 is 0/0 = 0 and does not affect a limit.

A `BoundedContinuousFunction` in Mathlib is a continuous map whose values have bounded mutual distances, which for real functions means bounded. The theorem `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` states that convergence of these integrals is Mathlib's weak convergence of probability measures. The integral on the right is a true integral and not a default value, since bounded continuous functions are integrable for a finite measure (`BoundedContinuousFunction.integrable`). The measurable structure on ℝ is the Borel one. The expression `f (-s n i)` is f(−(s n i)).

ν is assumed to be a probability measure, as "limiting distribution" says in the paper. Its symmetry and its support in [−L, L] are not assumed in Lean. They follow from the convergence, as they do in the paper.

### 4. The approximate count

`∑' x : ℝ, a x` in Mathlib is the unconditional sum if the family is summable, and 0 otherwise. Here a(x) = ν({x})² ≥ 0. For a finite set F of reals,

Σ_{x∈F} ν({x})² ≤ Σ_{x∈F} ν({x}) = ν(F) ≤ 1,

because 0 ≤ ν({x}) ≤ 1. A nonnegative family with bounded finite partial sums is summable (`summable_of_sum_le`). So the default value 0 is never used for lack of summability.

Points that are not atoms contribute 0, and there are at most countably many atoms. The sum is therefore the paper's sum over atoms. `ν.real {x}` is the real value of ν({x}), which is finite. The exponent applies to `ν.real {x}` and not to the set. Finally 0 ≤ `approximateCount ν` ≤ 1.

### 5. Norm, inequality and conventions

- **Norm.** For n ≥ 1, √((Σ A_ij²)/n) = ‖A‖_F/√n.
- **Inequality.** Both statements use "≤ ε", with a closed ball.
- **n = 0.** The norm is √(0/0) = 0. The conclusion is only about large n, and all hypotheses about limits ignore n = 0.
- **m > n².** Then there is no set of size m and the Lean probability is 0/0 = 0, so the inequality holds trivially. This could hide something only if it happened for infinitely many n. It does not: b < d(ν) ≤ 1 and m/n² → b give m < n² for all large n. For those n the number of sets Ω is a binomial coefficient and is positive.
- **b.** The Lean type allows any real b, but the limit of nonnegative numbers is nonnegative. A negative b makes the hypothesis `hm` false.
- **L.** A negative L contradicts 0 ≤ s_i ≤ L when n ≥ 1, so that case is empty.

### 6. Law of the revealed set, and outer measure

`Finset.powersetCard m univ` is the set of all m-element subsets of the n² positions. The Lean value is the sum over these sets of the conditional success probability, divided by their number. Since Ω is uniform and independent of (U, V, seed), this is the success probability in the paper by the law of total probability.

Mathlib assigns to a set that is not measurable its outer measure. That does not arise here. The entries of X are polynomials in the entries of U and V, hence measurable. The revealed values are some of these entries. The entries of `g Ω (revealed values, seed)` are measurable by the hypothesis on g. `scaledNorm` of the difference is a continuous function of finitely many measurable functions, so the event {error ≤ ε} is measurable. Even without this, an upper bound for the outer measure would be the stronger claim.

The measurable structure on O(n) is the one induced from matrices, and it is the Borel structure of the topology used in `IsHaarMeasure`. The group operation is matrix multiplication, and the orthogonal group is given by A Aᵀ = 1. O(n) is compact, and `isHaarMeasure_eq_of_isProbabilityMeasure` says that two Haar probability measures on it are equal. So "for every μ" speaks about one measure. A Haar probability measure exists (`exists_haar_probability` in `RandomOrthogonal.lean`).

### 7. Vacuity

The hypotheses can be satisfied. Example: L = 1, s_i = 1 for all n and i, ν = ½δ_1 + ½δ_{−1}, m = 0 for all n, b = 0.

- 0 ≤ 1 ≤ 1.
- For n ≥ 1, (n f(1) + n f(−1))/(2n) = (f(1) + f(−1))/2 = ∫ f dν, so the convergence holds.
- m/n² = 0 → 0 = b.
- d(ν) = 1 − (¼ + ¼) = ½ > 0 = b.
- μ exists. For the seed take a one-point space. For g take the zero matrix, which is measurable.

The conclusion can also be checked by hand here. The only set is Ω = ∅, so for a fixed seed the method returns a fixed matrix Y. Let p = P{‖X − Y‖_F ≤ ε√n}, and let X′ be an independent copy of X. Then p² ≤ P{‖X − X′‖_F ≤ 2ε√n}. Since ‖X − X′‖_F² = 2n − 2 tr(XᵀX′), the last event says tr(XᵀX′) ≥ (1 − 2ε²)n. The entries of X are uncorrelated with variance 1/n, so tr(XᵀX′) has second moment n²·(1/n)² = 1. With ε = ½ this gives p² ≤ 4/n², so p ≤ 2/n for every Y. Averaging over the seed gives the same bound for every method. The Lean conclusion is true in this example, with ε = ½ and n ≥ 2/η.

Examples with b > 0 also exist: keep the lists and take m = ⌊n²/4⌋, so that b = ¼ < ½.

### 8. Is the Lean statement weaker or stronger anywhere? Could it be false?

**Weaker:** no place was found. Each paper object that satisfies the hypotheses gives a Lean object that satisfies them. Each paper method gives a Lean method with the same success probability.

**Stronger:** the Lean statement is formally more general in five places. None adds content.

1. No measurability in S is asked of the method. For fixed S this gives the same supremum (question 2).
2. The seed space is an arbitrary measurable space. The supremum equals the one over deterministic methods (question 1).
3. The statement covers every Haar probability measure. There is only one.
4. m may exceed n² for finitely many n. Those n do not matter.
5. Symmetry and bounded support of ν are not assumed. They follow.

**Search for a way to make it false.** The following were tried.

- *ν = δ_0.* The mean square of the singular values tends to 0, so the zero matrix succeeds. Here d(ν) = 0, and b < 0 is impossible. No counterexample.
- *m = 0 or m/n² → 0 with any ν ≠ δ_0.* Let v = ∫ x² dν > 0. For m = 0 the argument in question 7 works with ‖S‖_F²/n → v in place of 1. The entries are uncorrelated with variance ‖S‖_F²/n², so p² is at most about v²/(n²(v − 2ε²)²), which tends to 0 when 2ε² < v. This agrees with the threshold: a symmetric ν has d(ν) = 0 only if ν = δ_0.
- *Clusters of singular values that merge in the limit.* The Lean count uses ν and not the finite lists, so merged values count as equal. That lowers d(ν) and makes the hypothesis harder to satisfy. This is the paper's convention.
- *A law ν with a singular continuous part.* Only atoms enter in both statements.
- *Default values in Lean* (division by zero, sums that do not converge, integrals that do not exist, products of measures that are not s-finite, sets that are not measurable). Each was checked above. None is used for large n.
- *A method that uses the choice of n, S, μ or τ in a way that is not measurable.* These are fixed before the method is chosen, so no measurability in them is needed.
- *An order of quantifiers that would let ε or the threshold be required for all lists at once.* The lists are fixed before ε, so this stronger claim is not made.

No way was found in which the Lean statement could be false while the statement in the paper is true.

## Required changes

None.

## Optional remarks

1. The comment on `approximationProbability` could add that the event is measurable when g is, so that the outer measure plays no role. The comment on `ambiguityProbability` already discusses this point for its own event.
2. The comment on `approximateCount` could add that the family is summable for a probability measure, so that the sum is not the default value 0. A short lemma could record it.
3. The comments could say that "within ε" refers to `scaledNorm`, that is, to ‖·‖_F/√n.
4. A short lemma could link `SignedLawTendsto` to Mathlib's convergence of probability measures. The definition is correct without it.
5. The comment on the theorem could note that m > n² is impossible for large n, because b < d(ν) ≤ 1.
