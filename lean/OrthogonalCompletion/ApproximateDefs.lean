module

public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.OrthogonalGroupNull
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Approximate recovery: definitions

These definitions are for Theorem 1(b) of the paper ("Approximate recovery"). The theorem is in `Approximate.lean`.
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

end OrthogonalCompletion

end
