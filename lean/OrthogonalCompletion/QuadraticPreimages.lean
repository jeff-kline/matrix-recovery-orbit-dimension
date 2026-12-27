module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card

/-!
# A system of quadratic equations has few regular solutions

Let `F` be a map from `ℝ ^ q` to itself whose coordinates are polynomials of degree at most two. For each `b` the number
of solutions of `F x = b` at which the derivative of `F` is invertible is at most `4 ^ q`. This takes the place of Bézout's
theorem. The derivative `J` of a quadratic map is affine and `F y - F x = J ((x + y) / 2) (y - x)`. If `x` and `y` are
different solutions, then `J ((x + y) / 2)` is singular. So the polynomials `y ↦ det J ((x + y) / 2)`, one for each regular
solution `x`, are linearly independent.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- Let `J` be a matrix whose entries are affine functions on `ℝ ^ q`. If `J` is invertible at every point of `A`, and for
any two points `x`, `y` of `A` its value at the midpoint maps `y - x` to zero, then `A` has at most `4 ^ q` points. -/
theorem encard_le_of_midpoint {ι : Type*} [Fintype ι] [DecidableEq ι] (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ)
    (A : Set (ι → ℝ)) (hdet : ∀ x ∈ A, (J x).det ≠ 0)
    (hmid : ∀ x ∈ A, ∀ y ∈ A, (J (midpoint ℝ x y)).mulVec (y - x) = 0) :
    A.encard ≤ 4 ^ Fintype.card ι := by
  sorry

/-- The number of regular solutions of a square system of quadratic equations. The hypothesis on `F` holds for
polynomials of degree at most two, and `J` is then the derivative of `F`, by `hasFDerivAt_of_midpoint`. -/
theorem encard_regular_solutions_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ) (hF : ∀ x y, F y - F x = (J (midpoint ℝ x y)).mulVec (y - x)) (b : ι → ℝ) :
    {x | F x = b ∧ (J x).det ≠ 0}.encard ≤ 4 ^ Fintype.card ι := by
  sorry

/-- The matrix `J` is the derivative of `F`. -/
theorem hasFDerivAt_of_midpoint {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ) (hF : ∀ x y, F y - F x = (J (midpoint ℝ x y)).mulVec (y - x)) (x : ι → ℝ) :
    HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J x))) x := by
  sorry

end OrthogonalCompletion

end
