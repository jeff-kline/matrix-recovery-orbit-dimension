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
  sorry

end SuccessivePivots

end
