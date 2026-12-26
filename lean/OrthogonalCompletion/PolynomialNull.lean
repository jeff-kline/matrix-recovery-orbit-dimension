module

public import OrthogonalCompletion.Defs

/-!
# The zero set of a nonzero polynomial is a null set
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The zeros of a nonzero real polynomial in finitely many variables form a set of Lebesgue measure zero. -/
theorem volume_zeros_eq_zero {σ : Type} [Fintype σ] (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    volume {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  sorry

end OrthogonalCompletion

end
