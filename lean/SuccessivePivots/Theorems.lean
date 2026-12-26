module

public import SuccessivePivots.Defs

/-!
# Successive pivots: the statement of Lemma 9
-/

@[expose] public section

namespace SuccessivePivots

/-- **Lemma 9 (Successive pivots).** For every `C` and every `c > 0` there is a constant `B`, depending on `C`
and `c` only, with the following property. Let `P` be an orthogonal projection of order `N` and rank `r` whose
entries differ from those of `(r / N) I` by at most `C N ^ (-1/5)`, and let `r - k ≥ c N`. Choose `k` indices one
at a time, uniformly without replacement. Except with probability at most `B N ^ (-11/5)`, the ratio of each
principal minor of `P` along these indices to the preceding one is at least `c / 2`, the final minor is at least
`(c / 2) ^ k`, and the compression of `P` to the chosen coordinates is positive definite. -/
theorem successive_pivots (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, ∀ (N r k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ),
      P.IsSymm → IsIdempotentElem P → P.rank = r →
      (∀ i j, |P i j - (if i = j then (r : ℝ) / N else 0)| ≤ C * (N : ℝ) ^ (-(1 / 5) : ℝ)) →
      c * N ≤ (r : ℝ) - k →
      failureProbability P c k ≤ B * (N : ℝ) ^ (-(11 / 5) : ℝ) := by
  sorry

end SuccessivePivots

end
