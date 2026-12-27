module

public import OrthogonalCompletion.Assignment
public import OrthogonalCompletion.GenericRank
public import OrthogonalCompletion.GoodMasks

/-!
# The revealed entries outside two rows determine the tangent directions there

This is the lemma "Local uniqueness" of the paper: for most sets of positions, a tangent direction that vanishes at
the revealed positions outside two given rows vanishes everywhere outside these rows.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- A direction in which `X` can move with its singular values fixed, and which is zero at the revealed positions
outside the rows `i` and `j`, is zero at all positions outside these rows. -/
def RowRigid {n : ℕ} (Ω : Finset (Fin n × Fin n)) (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ M ∈ LinearMap.range (tangentMap X), (∀ a ∈ Ω, a.1 ≠ i → a.1 ≠ j → M a.1 a.2 = 0) →
    ∀ a b, a ≠ i → a ≠ j → M a b = 0

/-- If the missing entries outside the rows `i` and `j` can be prescribed by the blocks of an assignment, then there
are matrices `U` and `V` near which the revealed entries are rigid. -/
theorem exists_rowRigid {n K : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) {i j : Fin n} (hij : i ≠ j) {η : ℝ}
    {u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {v : Matrix (Fin n) (Fin (n - 2)) ℝ} {f : Fin (n - 2) → Fin K}
    (hF : ColoredFrame η u v f) {g : Fin K → ℕ} {ι : Fin (n - 2) → Fin n} {r₁ r₂ : ℕ → Fin n}
    (hA : Assignment s f g ι r₁ r₂) (e : Fin (n - 2) ↪o Fin n) (hi : ∀ a, e a ≠ i) (hj : ∀ a, e a ≠ j)
    (hS : Prescribable u v f g (Finset.univ.filter fun a => (e a.1, a.2) ∉ Ω)) :
    ∃ z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ᶠ z in 𝓝 z₀, RowRigid Ω i j (svdMatrix s z.1 z.2) := by
  sorry

/-- For most sets of `m` positions the revealed entries outside any two rows are rigid at almost every matrix. -/
theorem most_masks_rowRigid (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (exactCount s : ℝ) + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        maskProbability n n m (fun Ω => ¬ ∀ i j, i ≠ j →
          ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2)) ≤ ε := by
  sorry

end OrthogonalCompletion

end
