module

public import OrthogonalCompletion.HaarProduct
public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.OrthogonalGroupNull

/-!
# The rank of the revealed entries is maximal almost everywhere
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- For fixed singular values and a fixed set of positions, the rank of the revealed entries on the tangent space
takes its largest value for almost all `U` and `V`. -/
theorem exists_generic_rank {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∃ r : ℕ, (∀ U V, revealedRank Ω (svdMatrix s U V) ≤ r) ∧
      ∀ᵐ z ∂(μ.prod μ), revealedRank Ω (svdMatrix s z.1 z.2) = r := by
  sorry

end OrthogonalCompletion

end
