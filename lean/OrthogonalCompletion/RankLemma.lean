module

public import OrthogonalCompletion.OrbitDefs

/-!
# Coordinates of maximal rank do not determine a map of larger rank

Let `G` be a map from a real vector space to `ℝ ^ κ`, and consider some of its coordinates. If the rank of these
coordinates is as large as possible at a point, and smaller than the rank of `G` there, then near this point no
measurable function computes `G` from these coordinates, except on a set of volume zero. For smooth maps this fails
without the condition of maximal rank.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- Let the coordinates of `G` in `Ω` have maximal rank at `t₀`, and let `G` have larger rank there. Then for every
measurable `g` there is a neighborhood of `t₀` in which `g` computes `G` from these coordinates only on a set of
volume zero. -/
theorem null_of_rank_lt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure] {κ : Type*} [Fintype κ] (Ω : Finset κ)
    (G : P → κ → ℝ) (hG : ContDiff ℝ 1 G) (t₀ : P)
    (hmax : ∀ t, Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t : P →ₗ[ℝ] κ → ℝ)).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))) ≤
      Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))))
    (hlt : Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))) <
      Module.finrank ℝ (LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)))
    (g : (Ω → ℝ) → κ → ℝ) (hg : Measurable g) :
    ∃ B ∈ 𝓝 t₀, ν {t | t ∈ B ∧ g (fun a => G t a.1) = G t} = 0 := by
  sorry

end OrthogonalCompletion

end
