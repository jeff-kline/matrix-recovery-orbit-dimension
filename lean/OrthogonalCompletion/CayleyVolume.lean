module

public import OrthogonalCompletion.CayleyPath
public import OrthogonalCompletion.DetBound
public import OrthogonalCompletion.HaarAverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Haar measure and volume in the coordinates of the Cayley transform

The entries above the diagonal are coordinates for the skew-symmetric matrices, and the Cayley transform maps these to
orthogonal matrices. The Haar measure of the image of a set is at most `(2 √n) ^ q` times its volume, where
`q = n (n - 1) / 2` is the number of coordinates. The factor `2 ^ q` is harmless in the applications, and the power of
`√n` is the right one.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The positions above the diagonal. -/
abbrev SkewIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The matrix with entries `a` above the diagonal and zeros elsewhere, as a function of the position. -/
def skewExtend (n : ℕ) : (SkewIndex n → ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun a p := if h : p.1 < p.2 then a ⟨p, h⟩ else 0
  map_add' a b := by
    ext p
    by_cases h : p.1 < p.2 <;> simp [h]
  map_smul' c a := by
    ext p
    by_cases h : p.1 < p.2 <;> simp [h]

/-- The Cayley transform `(1 - K) (1 + K)⁻¹`, where `K` is the skew-symmetric matrix with entries `a` above the
diagonal. -/
noncomputable def cayley (n : ℕ) (a : SkewIndex n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  cha_c n (skewExtend n a)

/-- The Haar measure of the image of a set under the Cayley transform is at most `(2 √n) ^ q` times the volume of the set,
where `q = n (n - 1) / 2`. -/
theorem haar_cayley_image_le {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] {E : Set (SkewIndex n → ℝ)} (hE : MeasurableSet E) :
    μ (cayley n '' E) ≤ ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (SkewIndex n)) * volume E := by
  sorry

end OrthogonalCompletion

end
