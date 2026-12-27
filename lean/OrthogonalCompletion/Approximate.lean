module

public import OrthogonalCompletion.Impossibility
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Below the approximate count no method comes close to the matrix

This is the statement of Theorem 1(b) of the paper ("Approximate recovery"). Let `X = U S Vᵀ` with independent random
orthogonal matrices `U` and `V`, where the singular values lie in `[0, L]` and their symmetrized distribution converges
to `ν`. Reveal `m` random entries with `m / n ^ 2 → b`. If `b` is smaller than the approximate count of `ν`, then for some
`ε > 0` the probability that a method returns a matrix within `ε` of `X` tends to zero, uniformly over all methods.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Filter

universe u

/-- The norm `‖A‖ / √n` of an `n × n` matrix, where `‖A‖` is the Frobenius norm. -/
noncomputable def scaledNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  √((∑ i, ∑ j, A i j ^ 2) / n)

/-- The approximate count `d(ν) = 1 - ∑ ν({x}) ^ 2`, where the sum runs over all real `x`. Only the atoms of `ν`
contribute. For a probability measure the finite partial sums are at most one, so the sum converges. -/
noncomputable def approximateCount (ν : Measure ℝ) : ℝ :=
  1 - ∑' x : ℝ, ν.real {x} ^ 2

/-- The laws `(1 / 2n) ∑ (δ_{s i} + δ_{-s i})` of the signed singular values converge weakly to `ν`: the averages of
every bounded continuous function converge. -/
def SignedLawTendsto (s : (n : ℕ) → Fin n → ℝ) (ν : Measure ℝ) : Prop :=
  ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n : ℕ => (∑ i, (f (s n i) + f (-s n i))) / (2 * (n : ℝ))) atTop (𝓝 (∫ x, f x ∂ν))

/-- The probability that the method `g` returns a matrix within `ε` of `X = U S Vᵀ`, in `scaledNorm`. Here `U` and `V` are
independent with law `μ`, the set `Ω` of revealed positions is drawn uniformly from all sets of `m` positions, the seed
has law `τ`, and all are independent. By independence it is the average over `Ω` of the probability for a fixed `Ω`. The
event is measurable if `g` is. If `m > n ^ 2` there is no such `Ω`, and the value is `0` by the convention for division
by zero. -/
noncomputable def approximationProbability {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    {T : Type u} [MeasurableSpace T] (τ : Measure T)
    (g : (Ω : Finset (Fin n × Fin n)) → (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)),
    ((μ.prod μ).prod τ).real
      {z | scaledNorm (g Ω (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) - svdMatrix s z.1.1 z.1.2) ≤ ε}) /
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ)

/-- **Theorem 1(b).** For each `n` let `s n` be a list of `n` singular values in `[0, L]`, and let the laws of the signed
singular values converge weakly to a probability measure `ν`. Let `m n / n ^ 2 → b` with `b < d(ν)`. Then there is `ε > 0`
with the following property. For every `η > 0` and all large `n`, every measurable function of the revealed entries and
of an independent random seed is within `ε` of `X = U S Vᵀ` with probability at most `η`. The function may depend on the
singular values, on `n` and on the revealed positions. How large `n` must be does not depend on the function. The case
`m n > n ^ 2` does not occur for large `n`, because `b < d(ν) ≤ 1`. -/
theorem approximate_recovery_impossible (L : ℝ) (s : (n : ℕ) → Fin n → ℝ) (hs : ∀ n i, 0 ≤ s n i)
    (hL : ∀ n i, s n i ≤ L) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : SignedLawTendsto s ν) (m : ℕ → ℕ) (b : ℝ)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 b)) (hb : b < approximateCount ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
        (T : Type u) [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
        (g : (Ω : Finset (Fin n × Fin n)) → (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ),
        (∀ Ω i j, Measurable fun y => g Ω y i j) → approximationProbability (s n) μ τ g (m n) ε ≤ η := by
  sorry

end OrthogonalCompletion

end
