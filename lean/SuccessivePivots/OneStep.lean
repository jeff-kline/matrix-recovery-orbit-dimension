module

public import SuccessivePivots.ProcessDefs
public import SuccessivePivots.EntryBound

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
  sorry

end SuccessivePivots

end
