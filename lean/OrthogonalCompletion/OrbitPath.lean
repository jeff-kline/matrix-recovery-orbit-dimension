module

public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.RotationPath

/-!
# Smooth paths of orthogonal matrices

Smooth coordinates near the identity of the orthogonal group, and the derivative of `U X Vᵀ` in these coordinates.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- There is a smooth map `c` from `ℝ ^ (n × n)` to the orthogonal group with `c 0 = 1` for which the derivative of
`p ↦ c(p₁) X c(p₂)ᵀ` maps into the tangent space at the image point, and onto it when `p = 0`. -/
theorem exists_orbit_path (n : ℕ) : ∃ c : (Fin n × Fin n → ℝ) → Matrix.orthogonalGroup (Fin n) ℝ,
    Continuous c ∧ c 0 = 1 ∧ ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ 1 (orbitPath c X) ∧
      (∀ p, LinearMap.range (fderiv ℝ (orbitPath c X) p :
          (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) ≤
        (LinearMap.range (tangentMap ((c p.1 : Matrix (Fin n) (Fin n) ℝ) * X *
          (c p.2 : Matrix (Fin n) (Fin n) ℝ).transpose))).map (entriesMap n)) ∧
      (LinearMap.range (tangentMap X)).map (entriesMap n) ≤
        LinearMap.range (fderiv ℝ (orbitPath c X) 0 :
          (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) := by
  refine ⟨pa_c n, pa_c_continuous n, pa_c_zero n, fun X => ⟨pa_path_contDiff n X, fun p => ?_, ?_⟩⟩
  · rw [pa_path_range]
    refine Submodule.map_mono ?_
    rintro _ ⟨h, rfl⟩
    exact pa_G_fderiv_mem n X p h
  · rw [pa_path_range]
    exact Submodule.map_mono (pa_tangent_le n X)

end OrthogonalCompletion

end
