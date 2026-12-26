module

public import SuccessivePivots

/-!
# Completing an orthogonal matrix: definitions

A set `Ω` of positions is revealed. The other entries are missing. All matrices are real, and the matrices with
which `X` is compared have orthonormal rows, `Y * Yᵀ = 1`. For square matrices these are the orthogonal matrices.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The entries of `X` at the positions in `Ω` determine `X` locally among the matrices with orthonormal rows:
some `ρ > 0` has the property that a matrix `Y` with orthonormal rows which agrees with `X` on `Ω`, and all of
whose entries are within `ρ` of those of `X`, is equal to `X`. The number `ρ` may depend on `X` and on `Ω`. -/
def LocallyDetermined {p n : ℕ} (Ω : Finset (Fin p × Fin n)) (X : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ Y : Matrix (Fin p) (Fin n) ℝ, Y * Y.transpose = 1 →
    (∀ a ∈ Ω, Y a.1 a.2 = X a.1 a.2) → (∀ i j, |Y i j - X i j| < ρ) → Y = X

open scoped Classical in
/-- The probability that a set of `m` positions, drawn uniformly from all sets of `m` positions of a `p × n`
matrix, has the property `E`. There is such a set exactly when `m ≤ p n`; for larger `m` the value is `0` by the
convention for division by zero. -/
noncomputable def maskProbability (p n m : ℕ) (E : Finset (Fin p × Fin n) → Prop) : ℝ :=
  (((Finset.powersetCard m (Finset.univ : Finset (Fin p × Fin n))).filter E).card : ℝ) /
    ((Finset.powersetCard m (Finset.univ : Finset (Fin p × Fin n))).card : ℝ)

end OrthogonalCompletion

end
