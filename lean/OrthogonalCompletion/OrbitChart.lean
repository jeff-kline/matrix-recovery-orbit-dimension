module

public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.OrbitPath

/-!
# Coordinates near the identity of the orthogonal group

As in `OrbitPath.lean`, and in addition the coordinates cover a neighborhood of the identity. The Cayley transform
has this property, with an explicit inverse.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- There is a smooth map `c` from `ℝ ^ (n × n)` to the orthogonal group with `c 0 = 1` that maps neighborhoods of `0`
onto neighborhoods of `1`, and for which the derivative of `p ↦ c(p₁) X c(p₂)ᵀ` maps into the tangent space at the image
point, and onto it when `p = 0`. -/
theorem exists_orbit_chart (n : ℕ) : ∃ c : (Fin n × Fin n → ℝ) → Matrix.orthogonalGroup (Fin n) ℝ,
    Continuous c ∧ c 0 = 1 ∧ (∀ N ∈ 𝓝 (0 : Fin n × Fin n → ℝ), c '' N ∈ 𝓝 (1 : Matrix.orthogonalGroup (Fin n) ℝ)) ∧
    ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ 1 (orbitPath c X) ∧
      (∀ p, LinearMap.range (fderiv ℝ (orbitPath c X) p :
          (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) ≤
        (LinearMap.range (tangentMap ((c p.1 : Matrix (Fin n) (Fin n) ℝ) * X *
          (c p.2 : Matrix (Fin n) (Fin n) ℝ).transpose))).map (entriesMap n)) ∧
      (LinearMap.range (tangentMap X)).map (entriesMap n) ≤
        LinearMap.range (fderiv ℝ (orbitPath c X) 0 :
          (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) := by
  sorry

end OrthogonalCompletion

end
