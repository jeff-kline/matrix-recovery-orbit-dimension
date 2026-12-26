module

public import OrthogonalCompletion.NormalProjection

/-!
# Local uniqueness from the normal projection

If `Y = A + M` and `A` both have orthonormal rows, then `(M * Aᵀ + A * Mᵀ) * A = - M * Mᵀ * A`. So the normal
part of `M` is of second order in `M`. If the compression of the normal projection to the missing positions is
positive definite, then the normal part of a change of the missing entries is of first order.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- If the compression of the normal projection at `A` to the missing positions is positive definite, then the
revealed entries determine `A` locally among the matrices with orthonormal rows. -/
theorem locallyDetermined_of_posDef {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1)
    (Ω : Finset (Fin p × Fin n))
    (hP : ((normalProj A).submatrix (Subtype.val : (Ωᶜ : Finset (Fin p × Fin n)) → Fin p × Fin n)
      Subtype.val).PosDef) :
    LocallyDetermined Ω A := by
  sorry

end OrthogonalCompletion

end
