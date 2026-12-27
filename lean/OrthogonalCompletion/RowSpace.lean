module

public import OrthogonalCompletion.RowRigid
public import OrthogonalCompletion.TwoRotations
public import OrthogonalCompletion.OrbitLocal

/-!
# Where a deleted row can lie

This is the lemma "Where a deleted row can lie" of the paper. Delete two rows of `X = U S Vᵀ`. Almost surely both
deleted rows lie in a subspace that depends only on the remaining rows. Its dimension is at most `rowDim s`, and a row
in it is determined by any `rowDim s` of its entries.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- The dimension of the subspace that contains a deleted row: two for every nonzero number that occurs in `s` at least
twice, one for every number that occurs once, and nothing for zero if it occurs at least twice. -/
noncomputable def rowDim {n : ℕ} (s : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
    (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2).card

/-- Near `z₀` the matrices `U S Vᵀ` are good for the rows `i` and `j`. -/
def LocallyRowGood {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j : Fin n)
    (z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  ∃ B ∈ 𝓝 z₀, RowGood Ω i j ((fun z => svdMatrix s z.1 z.2) '' B)

/-- If the revealed entries outside the rows `i` and `j` are rigid, and row `i` has at least `rowDim s` revealed
entries, then almost every matrix has a neighborhood in which the matrices are good for these rows. -/
theorem ae_locallyRowGood {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (Ω : Finset (Fin n × Fin n)) {i j : Fin n}
    (hij : i ≠ j) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hrig : ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2))
    (hrow : rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω).card) :
    ∀ᵐ z ∂(μ.prod μ), LocallyRowGood s Ω i j z := by
  sorry

end OrthogonalCompletion

end
