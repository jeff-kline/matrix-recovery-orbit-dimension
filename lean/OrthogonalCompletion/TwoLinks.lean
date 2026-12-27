module

public import OrthogonalCompletion.Positions

/-!
# Every missing position is linked twice

A missing position is linked if the other three corners of some rectangle are revealed. For most sets of positions
every missing position is linked in two ways, with different opposite corners.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- Every missing position `(i, k)` is a corner of two rectangles whose other corners are revealed, with different
opposite corners `(j, l)` and `(j', l')`. -/
def LinkedTwice {n : ℕ} (Ω : Finset (Fin n × Fin n)) : Prop :=
  ∀ i k, (i, k) ∉ Ω → ∃ j l j' l' : Fin n, (j ≠ i ∧ l ≠ k ∧ (i, l) ∈ Ω ∧ (j, k) ∈ Ω ∧ (j, l) ∈ Ω) ∧
    (j' ≠ i ∧ l' ≠ k ∧ (i, l') ∈ Ω ∧ (j', k) ∈ Ω ∧ (j', l') ∈ Ω) ∧ (j, l) ≠ (j', l')

/-- If a fixed proportion of the entries is revealed, then with probability tending to one every missing position is
linked twice. -/
theorem most_masks_linkedTwice (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → δ * (n : ℝ) ^ 2 ≤ m → maskProbability n n m (fun Ω => ¬ LinkedTwice Ω) ≤ ε := by
  sorry

end OrthogonalCompletion

end
