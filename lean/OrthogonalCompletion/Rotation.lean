module

public import OrthogonalCompletion.GoodDet

/-!
# Rotating two rows rules out good alternatives
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- Let `(j, l)`, `(i, k)` and `(j, k)` be revealed, with `i ≠ j`. For almost every orthogonal matrix `X`, no good
orthogonal matrix with the same revealed entries differs from `X` at `(i, l)`. -/
theorem haar_good_alternative_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i)
    (hjl : (j, l) ∈ Ω) (hik : (i, k) ∈ Ω) (hjk : (j, k) ∈ Ω)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ Good Ω Y ∧
      Y i l ≠ X.1 i l} = 0 := by
  sorry

end OrthogonalCompletion

end
