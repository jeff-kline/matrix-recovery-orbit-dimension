module

public import OrthogonalCompletion.Defs

/-!
# The normal projection at a matrix with orthonormal rows

Let `A` have orthonormal rows. The matrices `M` with `M * Aᵀ + A * Mᵀ = 0` are the tangent directions at `A` to
the set of matrices with orthonormal rows. The projection onto the orthogonal complement of this space is
`M ↦ (M * Aᵀ + A * Mᵀ) * A / 2`.
-/

@[expose] public section

namespace OrthogonalCompletion

variable {p n : ℕ}

/-- The matrix, indexed by positions, of the map `M ↦ (M * Aᵀ + A * Mᵀ) * A / 2`. -/
noncomputable def normalProj (A : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ :=
  Matrix.of fun a b => ((if a.1 = b.1 then (A.transpose * A) a.2 b.2 else 0) + A a.1 b.2 * A b.1 a.2) / 2

theorem normalProj_mulVec (A M : Matrix (Fin p) (Fin n) ℝ) :
    (normalProj A).mulVec (fun a => M a.1 a.2) =
      fun a => ((M * A.transpose + A * M.transpose) * A) a.1 a.2 / 2 := by
  sorry

theorem normalProj_isSymm (A : Matrix (Fin p) (Fin n) ℝ) : (normalProj A).IsSymm := by
  sorry

theorem normalProj_isIdempotentElem {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) :
    IsIdempotentElem (normalProj A) := by
  sorry

/-- The projection has rank `p (p + 1) / 2`. -/
theorem normalProj_rank {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) :
    2 * (normalProj A).rank = p * (p + 1) := by
  sorry

end OrthogonalCompletion

end
