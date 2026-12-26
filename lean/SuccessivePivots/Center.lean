module

public import SuccessivePivots.ProcessDefs

/-!
# Successive pivots: the mean of the diagonal
-/

@[expose] public section

namespace SuccessivePivots

/-- The mean of the diagonal stays at least `c` during all `k` deletions. -/
theorem le_center {N r k t : ℕ} {c : ℝ} (hc : 0 < c) (hN : 0 < N) (hr : r ≤ N) (hk : c * N ≤ (r : ℝ) - k)
    (ht : t ≤ k) : c ≤ center N r t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcN : 0 < c * (N : ℝ) := mul_pos hc hN'
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast hr
  have htk : (t : ℝ) ≤ k := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hpos : (0 : ℝ) < (N : ℝ) - t := by linarith
  have h1 : c * ((N : ℝ) - t) ≤ c * N := mul_le_mul_of_nonneg_left (by linarith) hc.le
  unfold center
  rw [le_div_iff₀ hpos]
  linarith

/-- The mean of the diagonal is at most one. -/
theorem process_center_le_one {N r t : ℕ} (hr : r ≤ N) (ht : t < N) : center N r t ≤ 1 := by
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast hr
  have htN : (t : ℝ) < N := by exact_mod_cast ht
  have hpos : (0 : ℝ) < (N : ℝ) - t := by linarith
  unfold center
  rw [div_le_one hpos]
  linarith

/-- The mean of the diagonal after one more deletion. -/
theorem process_center_succ {N r t : ℕ} (ht : t + 1 < N) :
    center N r (t + 1) = center N r t - (1 - center N r t) / (((N : ℝ) - t) - 1) := by
  have htN : (t : ℝ) + 1 < N := by exact_mod_cast ht
  have h1 : (N : ℝ) - t ≠ 0 := by
    apply ne_of_gt
    linarith
  have h2 : (N : ℝ) - t - 1 ≠ 0 := by
    apply ne_of_gt
    linarith
  have h3 : (N : ℝ) - (t + 1) ≠ 0 := by
    apply ne_of_gt
    linarith
  unfold center
  push_cast
  field_simp
  ring

end SuccessivePivots

end
