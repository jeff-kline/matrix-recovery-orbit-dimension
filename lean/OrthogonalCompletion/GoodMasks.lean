module

public import OrthogonalCompletion.LocalUniqueness
public import OrthogonalCompletion.CosineMatrix
public import OrthogonalCompletion.Good

/-!
# Most sets of positions have a good orthogonal matrix
-/

@[expose] public section

namespace OrthogonalCompletion

/-- If slightly more than half of the entries are revealed at random positions, then with probability tending to one
some orthogonal matrix is good for these positions. -/
theorem most_masks_good (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (n : ℝ) * (n - 1) / 2 + δ * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ ∃ W ∈ Matrix.orthogonalGroup (Fin n) ℝ, Good Ω W) ≤ ε := by
  sorry

end OrthogonalCompletion

end
