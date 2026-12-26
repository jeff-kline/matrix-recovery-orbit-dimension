module

public import OrthogonalCompletion.Good
public import OrthogonalCompletion.OrthogonalGroupNull

/-!
# If one orthogonal matrix is good, almost every orthogonal matrix is good
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The product of the determinants that decide whether `Z` is good. -/
noncomputable def goodDet {n : ℕ} (Ω : Finset (Fin n × Fin n)) (Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((normalProj Z).submatrix (Subtype.val : (Ωᶜ : Finset (Fin n × Fin n)) → Fin n × Fin n) Subtype.val).det *
    ∏ e : Fin (n - 2) ↪o Fin n, ((normalProj (Z.submatrix e id)).submatrix
      (Subtype.val : ((rowMask e Ω)ᶜ : Finset (Fin (n - 2) × Fin n)) → Fin (n - 2) × Fin n) Subtype.val).det

theorem good_iff_goodDet_ne_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Good Ω Z ↔ goodDet Ω Z ≠ 0 := by
  sorry

theorem continuous_goodDet {n : ℕ} (Ω : Finset (Fin n × Fin n)) : Continuous (goodDet Ω) := by
  sorry

/-- If some orthogonal matrix is good for `Ω`, then almost every orthogonal matrix is good for `Ω`. -/
theorem haar_not_good_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hgood : Good Ω W)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | ¬ Good Ω (X : Matrix (Fin n) (Fin n) ℝ)} = 0 := by
  sorry

end OrthogonalCompletion

end
