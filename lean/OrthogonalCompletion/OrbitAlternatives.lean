module

public import OrthogonalCompletion.OrbitLocal
public import OrthogonalCompletion.Alternatives
public import OrthogonalCompletion.OrbitTangent

/-!
# Almost every matrix has regular alternatives only

An alternative of `X = U S Vᵀ` is a matrix of the same form with the same revealed entries. A packing argument shows
that a property that holds at almost every matrix holds at all alternatives of almost every matrix.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- Let `K` be a compact set of matrices that contains `U S Vᵀ` with probability zero, and let `g` map a set `T` of
pairs `(U, V)` to pairs whose matrices are in `K`, in such a way that distances of matrices from `T` are at most `L`
times the distances of the images. Then `T` is a null set. -/
theorem orbit_null_of_expanding {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (K : Set (Matrix (Fin n) (Fin n) ℝ)) (hK : IsCompact K)
    (hK0 : (μ.prod μ) {z | svdMatrix s z.1 z.2 ∈ K} = 0)
    (T : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ))
    (g : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    (hg : ∀ z ∈ T, svdMatrix s (g z).1 (g z).2 ∈ K) (L : ℝ)
    (hL : ∀ z ∈ T, ∀ z' ∈ T, ∀ ρ : ℝ,
      (∀ a b, |svdMatrix s (g z).1 (g z).2 a b - svdMatrix s (g z').1 (g z').2 a b| ≤ ρ) →
      ∀ a b, |svdMatrix s z.1 z.2 a b - svdMatrix s z'.1 z'.2 a b| ≤ L * ρ) :
    (μ.prod μ) T = 0 := by
  sorry

/-- Let `h` be a continuous function that is nonzero at almost every `U S Vᵀ`, and such that the revealed entries have
full rank where it is nonzero. Then for almost every `X = U S Vᵀ` the function is nonzero at all matrices of this form
that agree with `X` at the revealed positions. -/
theorem ae_alternatives_regular {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : Matrix (Fin n) (Fin n) ℝ → ℝ) (hc : Continuous h) (h0 : ∀ᵐ z ∂(μ.prod μ), h (svdMatrix s z.1 z.2) ≠ 0)
    (hr : ∀ U V, h (svdMatrix s U V) ≠ 0 → revealedRank Ω (svdMatrix s U V) = exactCount s) :
    ∀ᵐ z ∂(μ.prod μ), ∀ U V, (∀ a ∈ Ω, svdMatrix s U V a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
      h (svdMatrix s U V) ≠ 0 := by
  sorry

end OrthogonalCompletion

end
