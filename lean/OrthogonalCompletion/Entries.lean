module

public import OrthogonalCompletion.GenericRank

/-!
# Two properties of the entries of almost every matrix

Entries at different positions have different squares, and a change of signs that affects exactly one corner of some
rectangle does not lead to a matrix with the same singular values.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- At almost every `U S Vᵀ` two entries at different positions have different squares, if `S` is not zero and
`n ≥ 3`. -/
theorem ae_sq_ne {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (hs : s ≠ 0) {a b : Fin n × Fin n} (hab : a ≠ b)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(μ.prod μ), svdMatrix s z.1 z.2 a.1 a.2 ^ 2 ≠ svdMatrix s z.1 z.2 b.1 b.2 ^ 2 := by
  sorry

/-- Change the signs of the entries of `X = U S Vᵀ` at the positions where `H` is true, and suppose that in some
rectangle exactly one corner changes sign. For almost every `X` the new matrix is not of the form `U S Vᵀ`. -/
theorem ae_not_signed {n : ℕ} (s : Fin n → ℝ) (hs : s ≠ 0) (H : Fin n × Fin n → Bool) {i j k l : Fin n} (hij : i ≠ j)
    (hkl : k ≠ l) (hik : H (i, k) = true) (hil : H (i, l) = false) (hjk : H (j, k) = false) (hjl : H (j, l) = false)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(μ.prod μ), ¬ ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ, ∀ a b,
      svdMatrix s U V a b = (if H (a, b) = true then -1 else 1) * svdMatrix s z.1 z.2 a b := by
  sorry

end OrthogonalCompletion

end
