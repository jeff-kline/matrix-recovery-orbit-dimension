module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.HaarProduct
public import OrthogonalCompletion.PlaneRotation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Random orthogonal matrices are spread out

Let `U` and `V` be independent random orthogonal matrices. Every block of their columns is spread evenly over the rows, up
to an error `n ^ (-2/5)`, except with probability at most a constant over `n`. The proof uses the invariance of Haar
measure under rotations of two columns, which gives recursions for the moments.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- Except with probability `C / n`, a pair of independent random orthogonal matrices is spread out. The constant depends
only on a bound for the number of blocks. -/
theorem not_spreadOut_le (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin n → ℕ, (∀ i, t i < K) →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        (μ.prod μ).real {z | ¬ SpreadOut t (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ)} ≤ C / n := by
  sorry

end OrthogonalCompletion

end
