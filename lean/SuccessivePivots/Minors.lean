module

public import SuccessivePivots.Defs
public import SuccessivePivots.Residual

/-!
# Successive pivots: pivots are ratios of principal minors
-/

@[expose] public section

namespace SuccessivePivots

/-- If all diagonal errors stay below `c / 2` during `k` deletions, the conclusion of Lemma 9 holds. -/
theorem pivotsBounded_of_good {N r k : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 < c) (hs : P.IsSymm)
    (hi : IsIdempotentElem P) (hcen : ∀ t < k, c ≤ center N r t) (e : Fin k ↪ Fin N)
    (hg : Good P r (c / 2) k e) : PivotsBounded P c e := by
  sorry

end SuccessivePivots

end
