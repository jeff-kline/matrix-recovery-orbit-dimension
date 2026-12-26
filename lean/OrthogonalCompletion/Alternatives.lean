module

public import OrthogonalCompletion.GoodDet

/-!
# Almost every orthogonal matrix has good alternatives only

An alternative of `X` is an orthogonal matrix with the same revealed entries.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- Let `K` be a compact null set of orthogonal matrices, and let `g` map a set `T` of orthogonal matrices to `K`
in such a way that distances in `T` are at most `L` times the distances of the images. Then `T` is a null set. The
distance of two matrices is the largest difference of two entries at the same position. -/
theorem haar_null_of_expanding {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (K T : Set (Matrix.orthogonalGroup (Fin n) ℝ)) (hK : IsCompact K) (hK0 : μ K = 0)
    (g : Matrix.orthogonalGroup (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ) (hg : ∀ X ∈ T, g X ∈ K) (L : ℝ)
    (hL : ∀ X ∈ T, ∀ X' ∈ T, ∀ r : ℝ, (∀ i j, |(g X).1 i j - (g X').1 i j| ≤ r) →
      ∀ i j, |X.1 i j - X'.1 i j| ≤ L * r) :
    μ T = 0 := by
  sorry

/-- Near a regular orthogonal matrix the revealed entries control all entries. -/
theorem regular_local_bound {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hX₀ : X₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hreg : Regular Ω X₀) :
    ∃ s L : ℝ, 0 < s ∧ ∀ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ Z ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ i j, |Y i j - X₀ i j| < s) → (∀ i j, |Z i j - X₀ i j| < s) →
        ∀ r : ℝ, (∀ a ∈ Ω, |Y a.1 a.2 - Z a.1 a.2| ≤ r) → 0 ≤ r → ∀ i j, |Y i j - Z i j| ≤ L * r := by
  sorry

/-- If almost every orthogonal matrix is good, then almost every orthogonal matrix has good alternatives only. -/
theorem haar_bad_alternative_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : μ {X | ¬ Good Ω (X : Matrix (Fin n) (Fin n) ℝ)} = 0) :
    μ {X | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ ¬ Good Ω Y} = 0 := by
  sorry

end OrthogonalCompletion

end
