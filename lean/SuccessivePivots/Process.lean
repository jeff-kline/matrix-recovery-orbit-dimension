module

public import SuccessivePivots.Center
public import SuccessivePivots.OneStep
public import SuccessivePivots.OrderedSample
public import SuccessivePivots.Residual

/-!
# Successive pivots: the probability that a diagonal error becomes large
-/

@[expose] public section

namespace SuccessivePivots

open scoped Classical in
/-- The ordered choices along which some diagonal error reaches `c / 2` are at most a fraction
`B N ^ (-11/5)` of all, with `B` depending on `C` and `c` only. The rank enters only through `r ≤ N`. -/
theorem card_not_good_le (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, ∀ (N r k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ),
      0 < N → P.IsSymm → IsIdempotentElem P → r ≤ N →
      (∀ i j, |P i j - (if i = j then (r : ℝ) / N else 0)| ≤ C * (N : ℝ) ^ (-(1 / 5) : ℝ)) →
      c * N ≤ (r : ℝ) - k →
      ((Finset.univ.filter fun e : Fin k ↪ Fin N => ¬ Good P r (c / 2) k e).card : ℝ) ≤
        B * (N : ℝ) ^ (-(11 / 5) : ℝ) * (Fintype.card (Fin k ↪ Fin N) : ℝ) := by
  sorry

end SuccessivePivots

end
