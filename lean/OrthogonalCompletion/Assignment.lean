module

public import OrthogonalCompletion.FlatBlocks
public import OrthogonalCompletion.ExactCount

/-!
# Colors are assigned to the groups of equal singular values

Every group of equal singular values receives whole colors, except for two positions that are kept free. If there are
many colors, the blocks obtained in this way lose only a small proportion of the dimension.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The labels `g` and the map `ι` place the columns with used colors at positions of the list `s`: columns of one block
go to equal numbers, different blocks to different numbers, and the special block to zeros. For every used label `l`
there are two further positions `r₁ l` and `r₂ l` with the same number, which are not taken. -/
structure Assignment {n q K : ℕ} (s : Fin n → ℝ) (f : Fin q → Fin K) (g : Fin K → ℕ) (ι : Fin q → Fin n)
    (r₁ r₂ : ℕ → Fin n) : Prop where
  inj : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → ι x = ι y → x = y
  value : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → (s (ι x) = s (ι y) ↔ g (f x) = g (f y))
  special : ∀ x, g (f x) = 1 → s (ι x) = 0
  first : ∀ x, g (f x) ≠ 0 → s (r₁ (g (f x))) = s (ι x)
  second : ∀ x, g (f x) ≠ 0 → s (r₂ (g (f x))) = s (ι x)
  distinct : ∀ x, g (f x) ≠ 0 → r₁ (g (f x)) ≠ r₂ (g (f x))
  free : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → r₁ (g (f x)) ≠ ι y ∧ r₂ (g (f x)) ≠ ι y

/-- With enough colors, almost the whole codimension `n ^ 2 - D` is available in blocks. -/
theorem exists_assignment (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ f : Fin (n - 2) → Fin K,
      (∀ c, |((Finset.univ.filter fun j => f j = c).card : ℝ) - n / K| ≤ n * (n : ℝ) ^ (-(2 / 5) : ℝ)) →
      ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → ∃ (g : Fin K → ℕ) (ι : Fin (n - 2) → Fin n) (r₁ r₂ : ℕ → Fin n),
        Assignment s f g ι r₁ r₂ ∧ (n : ℝ) ^ 2 - exactCount s - δ * (n : ℝ) ^ 2 ≤ blockDim f g := by
  sorry

end OrthogonalCompletion

end
