module

public import SuccessivePivots.ProcessDefs
public import SuccessivePivots.EntryBound
public import SuccessivePivots.GrowthDiag
public import SuccessivePivots.GrowthOff

/-!
# Successive pivots: the growth of the potential in one deletion
-/

@[expose] public section

namespace SuccessivePivots

/-- Summed over the next deleted coordinate `l` in the current set `S` of size `j`, the next value of the
potential is at most `(j + A) H + A / j ^ 7`, with `A` depending on `γ` only. After division by `j` this is the
one-step inequality of the paper. -/
theorem one_step {γ : ℝ} (hγ : 0 < γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ),
      Q.IsSymm → IsIdempotentElem Q → (∀ i ∉ S, ∀ h, Q i h = 0) → 2 ≤ S.card → 2 * γ ≤ a → a ≤ 1 →
      (∀ i ∈ S, |Q i i - a| < γ) →
      ∑ l ∈ S, potential (elim Q l) (S.erase l) (a - (1 - a) / ((S.card : ℝ) - 1)) ≤
        ((S.card : ℝ) + A) * potential Q S a + A / (S.card : ℝ) ^ 7 := by
  obtain ⟨C, hC, hdiag⟩ := growth_diag hγ
  obtain ⟨D, hD, hoff⟩ := growth_off hγ
  refine ⟨C + D, add_nonneg hC hD, fun N Q S a hs hi hv hcard ha ha1 hu => ?_⟩
  have h1 := hdiag N Q S a hs hi hv hcard ha ha1 hu
  have h2 := hoff N Q S a hs hi hv ha ha1 hu
  have h3 : C / (S.card : ℝ) ^ 7 ≤ (C + D) / (S.card : ℝ) ^ 7 :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity)
  have h4 : ∑ l ∈ S, potential (elim Q l) (S.erase l) (a - (1 - a) / ((S.card : ℝ) - 1))
      = ∑ l ∈ S, diagErr (elim Q l) (S.erase l) (a - (1 - a) / ((S.card : ℝ) - 1))
        + ∑ l ∈ S, offErr (elim Q l) := Finset.sum_add_distrib
  have h5 : ((S.card : ℝ) + (C + D)) * potential Q S a
      = (S.card : ℝ) * diagErr Q S a + C * potential Q S a
        + ((S.card : ℝ) * offErr Q + D * potential Q S a) := by
    unfold potential
    ring
  rw [h4, h5]
  linarith

end SuccessivePivots

end
