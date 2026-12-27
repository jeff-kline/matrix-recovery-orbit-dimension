module

public import OrthogonalCompletion.RowSpace
public import OrthogonalCompletion.LocalUniqueness

/-!
# Every row has enough revealed entries

For most sets of positions every row has at least `rowDim s` revealed entries.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem most_masks_rowCount (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (exactCount s : ℝ) + δ * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ ∀ i, rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω).card) ≤ ε := by
  sorry

end OrthogonalCompletion

end
