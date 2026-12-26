module

public import OrthogonalCompletion.PolynomialNull
public import OrthogonalCompletion.RandomOrthogonal

/-!
# Null sets on the orthogonal group

A polynomial condition that holds for one orthogonal matrix holds for almost every orthogonal matrix, if the
polynomial is homogeneous and does not change when columns change sign. The proof uses products of reflections.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- Let `f` be a homogeneous polynomial in the entries of a matrix that does not change when columns change sign.
If `f` is not zero at some orthogonal matrix, then its zeros among the orthogonal matrices have Haar measure
zero. -/
theorem haar_zeros_eq_zero {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z, f Z = MvPolynomial.eval (fun a => Z a.1 a.2) p)
    (d : ℕ) (hhom : ∀ (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), f (c • Z) = c ^ d * f Z)
    (hsign : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ Z, f (Z * Matrix.diagonal e) = f Z)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hfW : f W ≠ 0)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | f (X : Matrix (Fin n) (Fin n) ℝ) = 0} = 0 := by
  sorry

end OrthogonalCompletion

end
