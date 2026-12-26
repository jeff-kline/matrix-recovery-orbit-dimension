module

public import OrthogonalCompletion.OrbitDefs

/-!
# A set that is null along small motions is null

If a family of measure-preserving maps is indexed by a real vector space, and for almost every point `x` almost no
small parameter moves `x` into a set `E`, then `E` is a null set. This replaces coordinates on the set of matrices
with given singular values.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology
open scoped ENNReal

theorem null_of_local_null {H P : Type*} [MeasurableSpace H] (lam : Measure H) [IsFiniteMeasure lam]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (ν : Measure P) [ν.IsAddHaarMeasure] (a : P → H → H) (ha : Measurable fun q : P × H => a q.1 q.2)
    (hpres : ∀ p, MeasurePreserving (a p) lam lam) {E : Set H} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂lam, ∃ B ∈ 𝓝 (0 : P), ν {t | t ∈ B ∧ a t x ∈ E} = 0) : lam E = 0 := by
  have hproper : ProperSpace P := FiniteDimensional.proper ℝ P
  let W : Set (P × H) := {q | a q.1 q.2 ∈ E}
  have hW : MeasurableSet W := ha hE
  let b : ℕ → Set P := fun k => Metric.ball 0 (1 / ((k : ℝ) + 1))
  have hbpos : ∀ k, 0 < ν (b k) := fun k => Metric.measure_ball_pos ν 0 Nat.one_div_pos_of_nat
  have hbfin : ∀ k, ν (b k) < ∞ := fun k => measure_ball_lt_top
  have hfin : ∀ k, IsFiniteMeasure (ν.restrict (b k)) := fun k =>
    ⟨by rw [Measure.restrict_apply_univ]; exact hbfin k⟩
  let f : ℕ → H → ℝ≥0∞ := fun k x => (ν.restrict (b k)) ((fun t => (t, x)) ⁻¹' W)
  have hf : ∀ k, Measurable (f k) := fun k => measurable_measure_prodMk_right hW
  let N : ℕ → Set H := fun k => {x | f k x ≠ 0}
  have hN : ∀ k, MeasurableSet (N k) := fun k => (hf k (measurableSet_singleton 0)).compl
  have hle : ∀ k, lam E ≤ lam (N k) := by
    intro k
    have h1 : ((ν.restrict (b k)).prod lam) W = lam E * ν (b k) := by
      have h2 : ∀ t, lam (Prod.mk t ⁻¹' W) = lam E := fun t => (hpres t).measure_preimage hE.nullMeasurableSet
      rw [Measure.prod_apply hW]
      simp only [h2, lintegral_const, Measure.restrict_apply_univ]
    have h3 : ((ν.restrict (b k)).prod lam) W ≤ lam (N k) * ν (b k) := by
      rw [Measure.prod_apply_symm hW]
      have h4 : ∀ x, f k x ≤ (N k).indicator (fun _ => ν (b k)) x := by
        intro x
        by_cases hx : f k x = 0
        · rw [hx]
          exact bot_le
        · rw [Set.indicator_of_mem (show x ∈ N k from hx)]
          refine (measure_mono (Set.subset_univ _)).trans ?_
          rw [Measure.restrict_apply_univ]
      refine (lintegral_mono h4).trans ?_
      rw [lintegral_indicator_const (hN k), mul_comm]
    rw [h1] at h3
    exact (ENNReal.mul_le_mul_iff_left (hbpos k).ne' (hbfin k).ne).1 h3
  have hanti : Antitone N := by
    intro k l hkl x hx h0
    apply hx
    have hsub : b l ⊆ b k := Metric.ball_subset_ball (Nat.one_div_le_one_div hkl)
    exact le_antisymm ((Measure.le_iff'.1 (Measure.restrict_mono hsub le_rfl) _).trans h0.le) bot_le
  have hnull : lam (⋂ k, N k) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    rintro ⟨B, hB, hB0⟩
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iInter.1 hx k ?_
    change (ν.restrict (b k)) ((fun t => (t, x)) ⁻¹' W) = 0
    rw [Measure.restrict_apply (measurable_prodMk_right hW)]
    have hsub : (fun t => (t, x)) ⁻¹' W ∩ b k ⊆ {t | t ∈ B ∧ a t x ∈ E} := fun t ht =>
      ⟨hεB (Metric.ball_subset_ball hk.le ht.2), ht.1⟩
    exact measure_mono_null hsub hB0
  have ht := tendsto_measure_iInter_atTop (μ := lam) (fun k => (hN k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  exact le_antisymm (ge_of_tendsto' ht hle) bot_le

end OrthogonalCompletion

end
