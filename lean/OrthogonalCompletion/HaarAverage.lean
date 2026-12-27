module

public import OrthogonalCompletion.Packing

/-!
# Comparing a measure with Haar measure by averaging over translations
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory
open scoped ENNReal

/-- Let `c` map a set `Q` into the orthogonal group. If for every `g` the points `b` of `Q` with `c b * g ∈ S` have measure
at most `K`, then the product of the measure of `Q` and the Haar measure of `S` is at most `K`. -/
theorem measure_mul_haar_le {n : ℕ} {α : Type*} [MeasurableSpace α] (ρ : Measure α) [SFinite ρ]
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {c : α → Matrix.orthogonalGroup (Fin n) ℝ} (hc : Measurable c) {Q : Set α} (hQ : MeasurableSet Q)
    {S : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hS : MeasurableSet S) (K : ℝ≥0∞)
    (h : ∀ g, ρ {b | b ∈ Q ∧ c b * g ∈ S} ≤ K) : ρ Q * μ S ≤ K := by
  have := pack_secondCountable n
  have hT : MeasurableSet {z : α × Matrix.orthogonalGroup (Fin n) ℝ | z.1 ∈ Q ∧ c z.1 * z.2 ∈ S} :=
    (measurable_fst hQ).inter (((hc.comp measurable_fst).mul measurable_snd) hS)
  have h1 : (ρ.prod μ) {z | z.1 ∈ Q ∧ c z.1 * z.2 ∈ S} = ρ Q * μ S := by
    have hsec : ∀ a, μ (Prod.mk a ⁻¹' {z : α × Matrix.orthogonalGroup (Fin n) ℝ | z.1 ∈ Q ∧ c z.1 * z.2 ∈ S}) =
        Q.indicator (fun _ => μ S) a := by
      intro a
      by_cases ha : a ∈ Q
      · have hset : Prod.mk a ⁻¹' {z : α × Matrix.orthogonalGroup (Fin n) ℝ | z.1 ∈ Q ∧ c z.1 * z.2 ∈ S} =
            (fun g => c a * g) ⁻¹' S := by
          ext g
          exact ⟨fun hg => hg.2, fun hg => ⟨ha, hg⟩⟩
        rw [Set.indicator_of_mem ha, hset, measure_preimage_mul]
      · have hset : Prod.mk a ⁻¹' {z : α × Matrix.orthogonalGroup (Fin n) ℝ | z.1 ∈ Q ∧ c z.1 * z.2 ∈ S} = ∅ := by
          ext g
          exact ⟨fun hg => ha hg.1, fun hg => hg.elim⟩
        rw [Set.indicator_of_notMem ha, hset, measure_empty]
    rw [Measure.prod_apply hT, lintegral_congr hsec, lintegral_indicator_const hQ, mul_comm]
  rw [← h1, Measure.prod_apply_symm hT]
  refine (lintegral_mono fun g => h g).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]

end OrthogonalCompletion

end
