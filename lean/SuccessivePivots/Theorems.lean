module

public import SuccessivePivots.Minors
public import SuccessivePivots.Process

/-!
# Successive pivots: Lemma 9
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
  classical
  obtain ⟨B, hB⟩ := card_not_good_le C c hc
  refine ⟨B, fun N r k P hs hi hr hent hk => ?_⟩
  -- the rank is used only here
  have hrN : r ≤ N := by
    have h := P.rank_le_card_width
    rwa [hr, Fintype.card_fin] at h
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hcN : 0 ≤ c * (N : ℝ) := by positivity
  have hkN : k ≤ N := by
    have h : (k : ℝ) ≤ N := by linarith
    exact_mod_cast h
  have hcen : ∀ t < k, c ≤ center N r t := fun t ht => le_center hc (by omega) hrN hk ht.le
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- order zero: the only choice is the empty one
    subst hN
    obtain rfl : k = 0 := by omega
    have h2 : failureProbability P c 0 = 0 := by
      unfold failureProbability
      rw [div_eq_zero_iff]
      left
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h
      exact h (pivotsBounded_of_good hc hs hi hcen e fun i => i.elim0)
    have h3 : ((0 : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) = 0 := by
      rw [Nat.cast_zero]
      exact Real.zero_rpow (by norm_num)
    exact le_of_eq (by rw [h2, h3, mul_zero])
  · have hcard : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast Nat.descFactorial_pos.2 hkN
    unfold failureProbability
    rw [div_le_iff₀ hcard]
    refine le_trans ?_ (hB N r k P hN hs hi hrN hent hk)
    refine Nat.cast_le.2 (Finset.card_le_card fun e he => ?_)
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun hg => he.2 (pivotsBounded_of_good hc hs hi hcen e hg)⟩

end SuccessivePivots

end
