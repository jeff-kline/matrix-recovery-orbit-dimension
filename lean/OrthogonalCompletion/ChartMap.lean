module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.QuadraticPreimages

/-!
# Observations and extra entries in the coordinates of the Cayley transform

The map `chartMap` sends coordinates `x` of a pair `(U, V)` near `z` to the entries of `U S Vᵀ` at the positions in `Ω`
together with the entries `f j` of the pair. It takes no value at more than `4 ^ (2 n ^ 2)` points where its derivative is
invertible, and its Jacobian is at least `2 ^ (- n ^ 2)` times the determinant of the rows of `tangentMatrix` and `frameMatrix`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The entries of `U S Vᵀ` at the positions in `Ω` and the entries `f j` of `(U, V)`, as functions of the coordinates. -/
noncomputable def chartMap {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (x : Coord n → ℝ) : Coord n → ℝ :=
  fun d => Sum.elim (revealed Ω (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2))
    (fun j => pairEntry ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
      ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) (f j)) (e d)

theorem chartMap_contDiff {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) : ContDiff ℝ 1 (chartMap s z e f) := by
  sorry

/-- The number of regular solutions of `chartMap s z e f x = y`. -/
theorem encard_regular_chart_le {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (y : Coord n → ℝ) :
    {x | chartMap s z e f x = y ∧ (fderiv ℝ (chartMap s z e f) x).det ≠ 0}.encard ≤ ((4 ^ (2 * n ^ 2) : ℕ) : ℕ∞) := by
  sorry

/-- The Jacobian of `chartMap` is not much smaller than the determinant in the coordinates of the tangent space. -/
theorem abs_det_stackRows_le {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (x : Coord n → ℝ) (h1 : 2 * ∑ p, x (Sum.inl p) ^ 2 ≤ n)
    (h2 : 2 * ∑ p, x (Sum.inr p) ^ 2 ≤ n) :
    |(stackRows e ((tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
      (frameMatrix ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)) f).det| ≤
      2 ^ n ^ 2 * |(fderiv ℝ (chartMap s z e f) x).det| := by
  sorry

end OrthogonalCompletion

end
