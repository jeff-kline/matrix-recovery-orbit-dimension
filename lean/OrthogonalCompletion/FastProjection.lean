module

public import OrthogonalCompletion.FastDirections
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The projection on the fast directions

The matrix `fastProjection t U V` is an orthogonal projection, its rank is the number of fast directions, and `w ^ 2` times
the projection is at most `T Tᵀ`, where `T` is the matrix `tangentMatrix s U V`.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem fastProjection_isSymm {n : ℕ} (t : Fin n → ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    (fastProjection t U V).IsSymm := by
  sorry

theorem fastProjection_isIdempotentElem {n : ℕ} (t : Fin n → ℕ) {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) : IsIdempotentElem (fastProjection t U V) := by
  sorry

theorem fastProjection_rank {n : ℕ} (t : Fin n → ℕ) {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) : (fastProjection t U V).rank = fastCount t := by
  sorry

/-- Every fast direction has speed at least `w`. -/
theorem posSemidef_tangent_sub {n : ℕ} {w : ℝ} (hw : 0 < w) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    (tangentMatrix s U V * (tangentMatrix s U V).transpose - w ^ 2 • fastProjection (blockLabel w s) U V).PosSemidef := by
  sorry

end OrthogonalCompletion

end
