module

public import OrthogonalCompletion.FastDirections
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Completing the observations to a square system

The rows of `M` can be completed by rows of `W` to a square matrix whose determinant is not much smaller than the Gram
determinant of `M`, if the columns of `W` are orthogonal and have the same length. The proof is an average over all choices
of rows of `W`, in the manner of the formula of Cauchy and Binet.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The columns of `frameMatrix U V` are orthogonal and their squared lengths are two. -/
theorem frameMatrix_gram {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1)
    (hV : V.transpose * V = 1) : (frameMatrix U V).transpose * frameMatrix U V = (2 : ℝ) • 1 := by
  sorry

/-- There is a set `J` of rows of `W` such that the rows of `M` and those in `J`, in any order `f`, form a square matrix with
large determinant. -/
theorem exists_extra_rows {R κ D : Type*} [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ] [Fintype D]
    [DecidableEq D] {l : ℕ} (e : D ≃ R ⊕ Fin l) (M : Matrix R D ℝ) (W : Matrix κ D ℝ)
    (hW : W.transpose * W = (2 : ℝ) • 1) (hM : 0 < (M * M.transpose).det) :
    ∃ J : Finset κ, J.card = l ∧ ∀ f : Fin l → κ, Function.Injective f → (∀ j, f j ∈ J) →
      (M * M.transpose).det * Real.exp (-(Fintype.card κ : ℝ)) ≤ (stackRows e M W f).det ^ 2 := by
  sorry

end OrthogonalCompletion

end
