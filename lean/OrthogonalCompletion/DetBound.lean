module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities

/-!
# The determinant and the sum of the squares of the entries
-/

@[expose] public section

namespace OrthogonalCompletion

/-- If the squares of the entries of a square matrix with `q` rows add up to at most `q * B ^ 2`, then its determinant is
at most `B ^ q` in absolute value. This is the inequality of the arithmetic and geometric means for the eigenvalues of
`Tᵀ T`. -/
theorem abs_det_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ i, ∑ j, T i j ^ 2 ≤ (Fintype.card ι : ℝ) * B ^ 2) : |T.det| ≤ B ^ Fintype.card ι := by
  sorry

end OrthogonalCompletion

end
