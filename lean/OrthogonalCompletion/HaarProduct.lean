module

public import OrthogonalCompletion.RandomOrthogonal

/-!
# Products and inverses of random orthogonal matrices

If `U` and `V` are independent random orthogonal matrices, then `U * V⁻¹ = U * Vᵀ` is a random orthogonal matrix, and
so is `U⁻¹ = Uᵀ`. Here a random orthogonal matrix is one whose law is Haar measure.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- If `U` and `V` are independent with law `μ`, then `U * V⁻¹` has law `μ`. -/
theorem measurePreserving_mul_inv {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹)
      (μ.prod μ) μ := by
  sorry

/-- If `U` has law `μ`, then `U⁻¹` has law `μ`. -/
theorem measurePreserving_orthogonal_inv {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun U : Matrix.orthogonalGroup (Fin n) ℝ => U⁻¹) μ μ := by
  sorry

end OrthogonalCompletion

end
