module

public import OrthogonalCompletion.OrbitChart
public import OrthogonalCompletion.RankLemma
public import OrthogonalCompletion.Impossibility

/-!
# Near a rigid matrix the revealed entries control the others

If the entries at some positions have the same rank as the entries at a larger set of positions, then near this point
the former control the latter.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- Let the coordinates of `G` in `Λ` never have rank larger than `r`, and let the coordinates in `Ω ⊆ Λ` have rank
`r` at `t₀`. Then near `t₀` the changes of the coordinates in `Λ` are bounded by those of the coordinates in `Ω`. -/
theorem bound_of_rank_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type*}
    [Fintype κ] (Ω Λ : Finset κ) (hΩ : Ω ⊆ Λ) (G : P → κ → ℝ) (hG : ContDiff ℝ 1 G) (t₀ : P) (r : ℕ)
    (hr : Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)).map
      (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))) = r)
    (hmax : ∀ t, Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t : P →ₗ[ℝ] κ → ℝ)).map
      (LinearMap.funLeft ℝ ℝ (Subtype.val : Λ → κ))) ≤ r) :
    ∃ B ∈ 𝓝 t₀, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ B, ∀ t' ∈ B, ∀ ρ : ℝ, 0 ≤ ρ → (∀ a ∈ Ω, |G t a - G t' a| ≤ ρ) →
      ∀ a ∈ Λ, |G t a - G t' a| ≤ L * ρ := by
  sorry

/-- The same for the matrices `U S Vᵀ`. -/
theorem orbit_local_bound {n : ℕ} (s : Fin n → ℝ) (Ω Λ : Finset (Fin n × Fin n)) (hΩ : Ω ⊆ Λ) (r : ℕ)
    (z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    (hr : revealedRank Ω (svdMatrix s z₀.1 z₀.2) = r) (hmax : ∀ U V, revealedRank Λ (svdMatrix s U V) ≤ r) :
    ∃ B ∈ 𝓝 z₀, ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ B, ∀ z' ∈ B, ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ a ∈ Ω, |svdMatrix s z.1 z.2 a.1 a.2 - svdMatrix s z'.1 z'.2 a.1 a.2| ≤ ρ) →
      ∀ a ∈ Λ, |svdMatrix s z.1 z.2 a.1 a.2 - svdMatrix s z'.1 z'.2 a.1 a.2| ≤ L * ρ := by
  sorry

end OrthogonalCompletion

end
