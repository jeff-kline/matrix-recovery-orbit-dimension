module

public import Mathlib.Algebra.Order.Star.Real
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
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  have hq : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hpos
  have hG : (T.transpose * T).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self T
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set ev := hG.1.eigenvalues with hev
  have hev0 : ∀ i, 0 ≤ ev i := fun i => hG.eigenvalues_nonneg i
  have hprod : ∏ i, ev i = T.det ^ 2 := by
    have h1 : (T.transpose * T).det = ∏ i, ev i := hG.1.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    rw [sq]
    exact h1.symm
  have hsum : ∑ i, ev i = ∑ i, ∑ j, T i j ^ 2 := by
    have h1 : (T.transpose * T).trace = ∑ i, ev i := hG.1.trace_eq_sum_eigenvalues
    have h2 : (T.transpose * T).trace = ∑ i, ∑ j, T i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      simp only [sq]
    exact h1.symm.trans h2
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) ev (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hq.ne'])
    (fun i _ => hev0 i)
  have hmean : ∑ i, ((Fintype.card ι : ℝ))⁻¹ * ev i ≤ B ^ 2 := by
    rw [← Finset.mul_sum, hsum, inv_mul_le_iff₀ hq]
    exact h
  have hle : ∏ i, ev i ^ ((Fintype.card ι : ℝ))⁻¹ ≤ B ^ 2 := amgm.trans hmean
  have hpow : ∏ i, ev i ≤ (B ^ 2) ^ Fintype.card ι := by
    have e : ∏ i, ev i = (∏ i, ev i ^ ((Fintype.card ι : ℝ))⁻¹) ^ Fintype.card ι := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (Real.rpow_inv_natCast_pow (hev0 i) hpos.ne').symm
    rw [e]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hev0 i) _) hle _
  refine abs_le_of_sq_le_sq ?_ (pow_nonneg hB _)
  rw [← hprod, ← pow_mul, mul_comm, pow_mul]
  exact hpow

end OrthogonalCompletion

end
