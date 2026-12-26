module

public import OrthogonalCompletion.OrbitDefs

/-!
# The dimension of the tangent space

The tangent space of the set of matrices with prescribed singular values has dimension equal to the exact count `D`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The derivative of `(U, V) ↦ U S Vᵀ` has rank `D` at every point. -/
theorem finrank_range_tangentMap {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range (tangentMap (svdMatrix s U V))) = exactCount s := by
  sorry

end OrthogonalCompletion

end
