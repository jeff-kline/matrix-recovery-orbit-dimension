module

public import OrthogonalCompletion.Coloring
public import OrthogonalCompletion.SetSample

/-!
# Matrices built from colored blocks take any values at most sets of positions

The colors are grouped into blocks. A coefficient matrix is admissible if it links columns of the same block only,
and if it is symmetric on every block, except on one special block, where it is arbitrary. The matrices `u τ vᵀ` with
admissible `τ` form a space with a flat projection, so by Lemma 9 their entries at most sets of positions are
arbitrary, as long as the number of positions is smaller than the dimension by a fixed proportion.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- `g c` is the label of the block that contains the color `c`. Colors with label `0` are not used, and the block with
label `1` is the special one. -/
def Admissible {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (τ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  (∀ j j', τ j j' ≠ 0 → g (f j) = g (f j') ∧ g (f j) ≠ 0) ∧ ∀ j j', g (f j) ≠ 1 → τ j j' = τ j' j

/-- The dimension of the space of admissible matrices: the number of entries that can be chosen freely. -/
def blockDim {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin q × Fin q =>
    g (f p.1) = g (f p.2) ∧ g (f p.1) ≠ 0 ∧ (g (f p.1) = 1 ∨ p.1 ≤ p.2)).card

/-- The entries of `u τ vᵀ` at the positions in `S` can be prescribed, with `τ` admissible. -/
def Prescribable {n q K : ℕ} (u : Matrix (Fin q) (Fin q) ℝ) (v : Matrix (Fin n) (Fin q) ℝ) (f : Fin q → Fin K)
    (g : Fin K → ℕ) (S : Finset (Fin q × Fin n)) : Prop :=
  ∀ y : Fin q × Fin n → ℝ, ∃ τ : Matrix (Fin q) (Fin q) ℝ, Admissible f g τ ∧
    ∀ a ∈ S, (u * τ * v.transpose) a.1 a.2 = y a

open scoped Classical in
/-- At all but a small fraction of the sets of `k` positions the entries can be prescribed, if `k` is smaller than the
dimension by a fixed proportion of `n ^ 2`. -/
theorem card_not_prescribable_le (K : ℕ) (hK : 0 < K) (c : ℝ) (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ, ∀ n : ℕ,
    n₀ ≤ n → ∀ (u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (v : Matrix (Fin n) (Fin (n - 2)) ℝ)
      (f : Fin (n - 2) → Fin K), ColoredFrame ((n : ℝ) ^ (-(2 / 5) : ℝ)) u v f → ∀ (g : Fin K → ℕ) (k : ℕ),
      (k : ℝ) + c * (n : ℝ) ^ 2 ≤ blockDim f g →
      (((Finset.powersetCard k (Finset.univ : Finset (Fin (n - 2) × Fin n))).filter fun S =>
          ¬ Prescribable u v f g S).card : ℝ) ≤
        B * (n : ℝ) ^ (-(22 / 5) : ℝ) * (((n - 2) * n).choose k : ℝ) := by
  sorry

end OrthogonalCompletion

end
