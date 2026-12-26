module

public import SuccessivePivots

/-!
# Lemma 9 for sets

Lemma 9 is about ordered choices of coordinates. Every set of `k` coordinates has the same number `k!` of
orders, so the positive definiteness in its conclusion holds for a uniformly random set as well.
-/

@[expose] public section

namespace OrthogonalCompletion

open scoped Classical in
/-- Under the hypotheses of Lemma 9, stated for any finite index type, the sets of `k` coordinates to which the
compression of `P` is not positive definite are at most a fraction `B N ^ (-11/5)` of all. -/
theorem card_not_posDef_le (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r k : ℕ) (P : Matrix ι ι ℝ),
      P.IsSymm → IsIdempotentElem P → P.rank = r →
      (∀ i j, |P i j - (if i = j then (r : ℝ) / (Fintype.card ι : ℝ) else 0)| ≤
        C * (Fintype.card ι : ℝ) ^ (-(1 / 5) : ℝ)) →
      c * (Fintype.card ι : ℝ) ≤ (r : ℝ) - k →
      (((Finset.powersetCard k (Finset.univ : Finset ι)).filter fun S =>
          ¬ (P.submatrix (Subtype.val : S → ι) Subtype.val).PosDef).card : ℝ) ≤
        B * (Fintype.card ι : ℝ) ^ (-(11 / 5) : ℝ) * ((Fintype.card ι).choose k : ℝ) := by
  sorry

end OrthogonalCompletion

end
