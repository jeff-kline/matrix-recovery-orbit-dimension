module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Volume and maps with few preimages

If a map takes each value at most `M` times on a set, not counting points where its derivative is singular, then the
integral of the absolute value of its Jacobian over the set is at most `M` times the volume of the image.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory
open scoped NNReal ENNReal

/-- At each point, the number of the sets `f '' (R ∩ t n)` which contain it is at most `M`. -/
theorem mlt_tsum_indicator_le {E : Type*} [Zero E] (f : E → E) (R W : Set E) (t : ℕ → Set E)
    (hd : Pairwise (Function.onFun Disjoint t)) (M : ℕ) (y : E)
    (hW : ∀ n, f '' (R ∩ t n) ⊆ W) (hM : {x | x ∈ R ∧ f x = y}.encard ≤ M) :
    ∑' n, (f '' (R ∩ t n)).indicator (fun _ => (1 : ℝ≥0∞)) y ≤ W.indicator (fun _ => (M : ℝ≥0∞)) y := by
  classical
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set G := F.filter (fun n => y ∈ f '' (R ∩ t n)) with hG
  have hsum : ∑ n ∈ F, (f '' (R ∩ t n)).indicator (fun _ => (1 : ℝ≥0∞)) y = (G.card : ℝ≥0∞) := by
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
  rw [hsum]
  rcases G.eq_empty_or_nonempty with h0 | ⟨m, hm⟩
  · simp [h0]
  have hyW : y ∈ W := hW m (Finset.mem_filter.mp hm).2
  rw [Set.indicator_of_mem hyW]
  have hx : ∀ n, ∃ x, n ∈ G → x ∈ R ∩ t n ∧ f x = y := by
    intro n
    by_cases hn : n ∈ G
    · obtain ⟨x, hx, hfx⟩ := (Finset.mem_filter.mp hn).2
      exact ⟨x, fun _ => ⟨hx, hfx⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose x hx using hx
  have hle : (G : Set ℕ).encard ≤ {x | x ∈ R ∧ f x = y}.encard := by
    refine Set.encard_le_encard_of_injOn (f := x) (fun n hn => ⟨(hx n hn).1.1, (hx n hn).2⟩) ?_
    intro a ha b hb hab
    by_contra hne
    have h1 := (hx a ha).1.2
    have h2 := (hx b hb).1.2
    rw [← hab] at h2
    exact Set.disjoint_left.mp (hd hne) h1 h2
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  have : G.card ≤ M := by exact_mod_cast hle.trans hM
  exact_mod_cast this

/-- The change of variables inequality for a map with at most `M` regular preimages of each point. -/
theorem lintegral_abs_det_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} (hf : ContDiff ℝ 1 f)
    {s : Set E} (hs : MeasurableSet s) (M : ℕ)
    (hM : ∀ y, {x | x ∈ s ∧ f x = y ∧ (fderiv ℝ f x).det ≠ 0}.encard ≤ M) :
    ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ ≤ M * μ (f '' s) := by
  classical
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont : Continuous fun x => (fderiv ℝ f x).det :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  set R := s ∩ {x | (fderiv ℝ f x).det ≠ 0} with hRdef
  have hR : MeasurableSet R :=
    hs.inter (isOpen_ne.preimage hcont).measurableSet
  have hint : ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ
      = ∫⁻ x in R, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
    rw [← lintegral_indicator hs, ← lintegral_indicator hR]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s
    · by_cases h0 : (fderiv ℝ f x).det = 0
      · have : x ∉ R := fun h => h.2 h0
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem this, h0, abs_zero, ENNReal.ofReal_zero]
      · have : x ∈ R := ⟨hx, h0⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem this]
    · have : x ∉ R := fun h => hx h.1
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem this]
  rw [hint]
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · simp [hRe]
  have hf' : ∀ x ∈ R, HasFDerivWithinAt f (fderiv ℝ f x) R x := fun x _ =>
    (hdiff x).hasFDerivAt.hasFDerivWithinAt
  let r : (E →L[ℝ] E) → ℝ≥0 := fun A =>
    if h : A.det ≠ 0 then
      if ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : E →L[ℝ] E)‖₊⁻¹ / 2 = 0 then 1
      else ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : E →L[ℝ] E)‖₊⁻¹ / 2
    else 1
  have rpos : ∀ A, r A ≠ 0 := by
    intro A
    simp only [r]
    split_ifs with h1 h2
    · exact one_ne_zero
    · exact h2
    · exact one_ne_zero
  obtain ⟨t, A, hd, ht, hcov, happ, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f R (fderiv ℝ f) hf' r rpos
  have hinj : ∀ n, Set.InjOn f (R ∩ t n) := by
    intro n
    obtain ⟨y, hy, hAy⟩ := hA hRne n
    have hdet : (A n).det ≠ 0 := by rw [hAy]; exact hy.2
    set B := (A n).toContinuousLinearEquivOfDetNeZero hdet with hB
    have hBA : (B : E →L[ℝ] E) = A n := (A n).coe_toContinuousLinearEquivOfDetNeZero hdet
    have h1 : ApproximatesLinearOn f (B : E →L[ℝ] E) (R ∩ t n) (r (A n)) := by
      rw [hBA]
      exact happ n
    refine h1.injOn ?_
    rcases B.subsingleton_or_nnNorm_symm_pos with h | h
    · exact Or.inl h
    refine Or.inr ?_
    have hpos : 0 < ‖(B.symm : E →L[ℝ] E)‖₊⁻¹ := inv_pos.mpr h
    have hr : r (A n) = ‖(B.symm : E →L[ℝ] E)‖₊⁻¹ / 2 := by
      simp only [r]
      split_ifs with h1 h2
      · exact absurd h2 (half_pos hpos).ne'
      · rfl
      · exact absurd hdet h1
    rw [hr]
    exact half_lt_self hpos
  have hmeas : ∀ n, MeasurableSet (R ∩ t n) := fun n => hR.inter (ht n)
  have hwithin : ∀ n, ∀ x ∈ R ∩ t n, HasFDerivWithinAt f (fderiv ℝ f x) (R ∩ t n) x := fun n x _ =>
    (hdiff x).hasFDerivAt.hasFDerivWithinAt
  have himg : ∀ n, MeasurableSet (f '' (R ∩ t n)) := fun n =>
    measurable_image_of_fderivWithin (hmeas n) (hwithin n) (hinj n)
  have hRU : R = ⋃ n, R ∩ t n := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hcov]
  have hsplit : ∫⁻ x in R, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ = ∑' n, μ (f '' (R ∩ t n)) := by
    conv_lhs => rw [hRU]
    rw [lintegral_iUnion hmeas (hd.mono fun a b h => h.mono Set.inter_subset_right Set.inter_subset_right)]
    exact tsum_congr fun n => lintegral_abs_det_fderiv_eq_addHaar_image μ (hmeas n) (hwithin n) (hinj n)
  have hsum : ∑' n, μ (f '' (R ∩ t n))
      = ∫⁻ y, ∑' n, (f '' (R ∩ t n)).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
    rw [lintegral_tsum fun n => (measurable_const.indicator (himg n)).aemeasurable]
    exact tsum_congr fun n => by rw [lintegral_indicator_const (himg n), one_mul]
  rw [hsplit, hsum]
  calc _ ≤ ∫⁻ y, (toMeasurable μ (f '' s)).indicator (fun _ => (M : ℝ≥0∞)) y ∂μ := by
        refine lintegral_mono fun y => mlt_tsum_indicator_le f R _ t hd M y (fun n => ?_) ?_
        · exact (Set.image_mono (Set.inter_subset_left.trans Set.inter_subset_left)).trans
            (subset_toMeasurable _ _)
        · refine le_trans (Set.encard_le_encard ?_) (hM y)
          rintro x ⟨hx, hfx⟩
          exact ⟨hx.1, hfx, hx.2⟩
    _ = M * μ (f '' s) := by
        rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]

end OrthogonalCompletion

end
