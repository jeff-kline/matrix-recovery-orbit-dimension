module

public import OrthogonalCompletion.Separation

/-!
# Regular and good matrices

A matrix with orthonormal rows is regular for a set of revealed positions if the normal projection, restricted to
the missing positions, is positive definite. This is the condition behind local uniqueness, and it is stronger. An
orthogonal matrix is good if it is regular and stays regular after any two of its rows are deleted.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The compression of the normal projection at `A` to the missing positions is positive definite. -/
def Regular {p n : ℕ} (Ω : Finset (Fin p × Fin n)) (A : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ((normalProj A).submatrix (Subtype.val : (Ωᶜ : Finset (Fin p × Fin n)) → Fin p × Fin n) Subtype.val).PosDef

/-- The revealed positions in the rows `e 0, e 1, ...`, as positions of the matrix that consists of these rows. -/
def rowMask {p n : ℕ} (e : Fin p → Fin n) (Ω : Finset (Fin n × Fin n)) : Finset (Fin p × Fin n) :=
  Finset.univ.filter fun a => (e a.1, a.2) ∈ Ω

/-- `Z` is regular, and it stays regular when any two of its rows are deleted. The rows that remain are given by an
increasing map `e` from `n - 2` indices to `n` indices. -/
def Good {n : ℕ} (Ω : Finset (Fin n × Fin n)) (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Regular Ω Z ∧ ∀ e : Fin (n - 2) ↪o Fin n, Regular (rowMask e Ω) (Z.submatrix e id)

/-- Each missing position `(i, l)` has a row `j ≠ i` and a column `k` such that the positions `(j, l)`, `(i, k)` and
`(j, k)` are revealed. -/
def Linked {n : ℕ} (Ω : Finset (Fin n × Fin n)) : Prop :=
  ∀ i l : Fin n, (i, l) ∉ Ω → ∃ j k : Fin n, j ≠ i ∧ (j, l) ∈ Ω ∧ (i, k) ∈ Ω ∧ (j, k) ∈ Ω

end OrthogonalCompletion

end
