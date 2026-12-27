module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.Impossibility
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Volumes for the approximate converse

Haar measure on pairs in the coordinates of the Cayley transform, the volume of a ball, the volume of a set with small
fibres, and the measurability of the set that is estimated in `FixedMask.lean`.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory
open scoped ENNReal

/-- Haar measure on pairs of images of the Cayley transform against volume. -/
theorem cme_prod_cayley {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] {G : Set ((SkewIndex n → ℝ) × (SkewIndex n → ℝ))} (hG : MeasurableSet G) :
    (μ.prod μ) (Prod.map (cayley n) (cayley n) '' G) ≤
      ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (Coord n)) * (volume.prod volume) G := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have := pack_secondCountable n
  have hC : MeasurableEmbedding (cayley n) :=
    (cvl_cayley_continuous n).measurableEmbedding (cvl_cayley_injective n)
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (SkewIndex n → ℝ), ν = Measure.comap (cayley n) μ := ⟨_, rfl⟩
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, hC.comap_apply]
    exact measure_lt_top μ _⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0∞, κ = ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (SkewIndex n)) := ⟨_, rfl⟩
  have hle : ν ≤ κ • volume := by
    refine Measure.le_iff.2 fun E hE => ?_
    rw [hν, hC.comap_apply, Measure.smul_apply, smul_eq_mul, hκ]
    exact haar_cayley_image_le μ hE
  have h1 : (ν.prod ν) G = (μ.prod μ) (Prod.map (cayley n) (cayley n) '' G) := by
    have hm : ν.map (cayley n) = μ.restrict (Set.range (cayley n)) := by
      rw [hν]
      exact hC.map_comap μ
    have h2 : (ν.prod ν).map (Prod.map (cayley n) (cayley n)) =
        (μ.prod μ).restrict (Set.range (cayley n) ×ˢ Set.range (cayley n)) := by
      rw [← Measure.map_prod_map ν ν hC.measurable hC.measurable, hm, Measure.prod_restrict]
    have h3 := congrArg (fun m : Measure (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) =>
      m (Prod.map (cayley n) (cayley n) '' G)) h2
    simp only [] at h3
    rw [(hC.prodMap hC).map_apply,
      Set.preimage_image_eq G (hC.prodMap hC).injective] at h3
    rw [h3]
    refine Measure.restrict_eq_self _ ?_
    rintro w ⟨x, _, rfl⟩
    exact ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩
  have h4 : κ * κ = ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (Coord n)) := by
    rw [hκ, ← ENNReal.ofReal_mul (by positivity), ← pow_add, Fintype.card_sum]
  rw [← h1]
  refine (Measure.prod_mono hle hle G).trans (le_of_eq ?_)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.smul_apply, smul_eq_mul, h4]

/-- Haar measure on pairs of orthogonal matrices against volume, in the coordinates of the Cayley transform around `z`. -/
theorem haar_prod_image_le {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    {F : Set (Coord n → ℝ)} (hF : MeasurableSet F) :
    (μ.prod μ) (pairTranslate z '' F) ≤
      ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (Coord n)) * volume F := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have := pack_secondCountable n
  have := pack_compactSpace n
  have hz : pairTranslate z '' F = (fun w => z * w) '' (pairTranslate 1 '' F) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    exact Prod.ext (by simp [pairTranslate]) (by simp [pairTranslate])
  rw [hz, Set.image_mul_left, measure_preimage_mul]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Coord n → ℝ) ≃ᵐ (SkewIndex n → ℝ) × (SkewIndex n → ℝ),
      Φ = MeasurableEquiv.sumPiEquivProdPi (fun _ : Coord n => ℝ) := ⟨_, rfl⟩
  have hΦm : MeasurePreserving Φ volume (volume.prod volume) := by
    rw [hΦ]
    exact measurePreserving_sumPiEquivProdPi (fun _ : Coord n => (volume : Measure ℝ))
  have hG : MeasurableSet (Φ '' F) := Φ.measurableSet_image.2 hF
  have hGv : (volume.prod volume) (Φ '' F) = volume F := by
    rw [← hΦm.measure_preimage hG.nullMeasurableSet, Set.preimage_image_eq F Φ.injective]
  have h1 : pairTranslate (1 : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) '' F =
      Prod.map (cayley n) (cayley n) '' (Φ '' F) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [hΦ]
    exact Prod.ext (one_mul _) (one_mul _)
  rw [h1, ← hGv]
  exact cme_prod_cayley μ hG

/-- The volume of a ball of radius `ρ` is at most `e ^ (π N) (ρ / √N) ^ d`, for every `N > 0`. -/
theorem volume_ball_le {ι : Type*} [Fintype ι] (c : ι → ℝ) {ρ N : ℝ} (hρ : 0 < ρ) (hN : 0 < N) :
    volume {y : ι → ℝ | ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2} ≤
      ENNReal.ofReal (Real.exp (Real.pi * N) * (ρ / √N) ^ Fintype.card ι) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.pi * N / ρ ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos (mul_pos Real.pi_pos hN) (pow_pos hρ 2)
  have haρ : a * ρ ^ 2 = Real.pi * N := by
    rw [ha]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')
  have hsq : √(Real.pi / a) = ρ / √N := by
    have h : Real.pi / a = ρ ^ 2 / N := by
      rw [ha]
      field_simp
    rw [h, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le]
  obtain ⟨g, hg⟩ : ∃ g : (ι → ℝ) → ℝ, g = fun y => ∏ i, Real.exp (-a * (y i - c i) ^ 2) := ⟨_, rfl⟩
  have hg0 : ∀ y, 0 ≤ g y := by
    intro y
    rw [hg]
    exact Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hgi : Integrable g := by
    rw [hg]
    exact Integrable.fintype_prod (f := fun i t => Real.exp (-a * (t - c i) ^ 2))
      fun i => (integrable_exp_neg_mul_sq ha0).comp_sub_right (c i)
  have hgv : ∫ y, g y = (ρ / √N) ^ Fintype.card ι := by
    rw [hg]
    have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := ι) (E := fun _ => ℝ)
      (fun i t => Real.exp (-a * (t - c i) ^ 2))
    rw [h]
    have h1 : ∀ i, ∫ t : ℝ, Real.exp (-a * (t - c i) ^ 2) = ρ / √N := by
      intro i
      rw [integral_sub_right_eq_self (fun t => Real.exp (-a * t ^ 2)) (c i), integral_gaussian, hsq]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ]
  have hgm : Measurable fun y => ENNReal.ofReal (Real.exp (Real.pi * N) * g y) := by
    rw [hg]
    refine (measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => ?_)).ennreal_ofReal
    exact Real.measurable_exp.comp ((((measurable_pi_apply i).sub_const (c i)).pow_const 2).const_mul (-a))
  have hle : ∀ y ∈ {y : ι → ℝ | ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2},
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (Real.pi * N) * g y) := by
    intro y hy
    rw [hg, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    change 1 ≤ Real.exp (Real.pi * N) * ∏ i, Real.exp (-a * (y i - c i) ^ 2)
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← haρ]
    refine Real.one_le_exp ?_
    have h := mul_le_mul_of_nonneg_left (show ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2 from hy) ha0.le
    linarith
  calc volume {y : ι → ℝ | ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2}
      = ∫⁻ _ in {y : ι → ℝ | ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2}, 1 := (setLIntegral_one _).symm
    _ ≤ ∫⁻ y in {y : ι → ℝ | ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2}, ENNReal.ofReal (Real.exp (Real.pi * N) * g y) :=
      setLIntegral_mono hgm hle
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (Real.pi * N) * g y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, Real.exp (Real.pi * N) * g y) :=
      (ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _)
        (Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (hg0 y))).symm
    _ = ENNReal.ofReal (Real.exp (Real.pi * N) * (ρ / √N) ^ Fintype.card ι) := by
      rw [integral_const_mul, hgv]

/-- The volume of a set whose first coordinates lie in `B` and whose fibres have volume at most `S`. -/
theorem volume_le_of_fibres {D R : Type*} [Fintype D] [Fintype R] {l : ℕ} (e : D ≃ R ⊕ Fin l) {Z : Set (D → ℝ)}
    (hZ : MeasurableSet Z) {B : Set (R → ℝ)} (hB : ∀ y ∈ Z, (fun r => y (e.symm (Sum.inl r))) ∈ B) (S : ℝ≥0∞)
    (hS : ∀ y : R → ℝ, volume {v : Fin l → ℝ | (fun d => Sum.elim y v (e d)) ∈ Z} ≤ S) : volume Z ≤ volume B * S := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (R → ℝ) × (Fin l → ℝ) ≃ᵐ (D → ℝ),
      ψ = (MeasurableEquiv.sumPiEquivProdPi (fun _ : R ⊕ Fin l => ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : R ⊕ Fin l => ℝ) e).symm := ⟨_, rfl⟩
  have hψm : MeasurePreserving ψ (volume.prod volume) volume := by
    rw [hψ]
    exact (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : R ⊕ Fin l => ℝ)).trans
      ((volume_measurePreserving_piCongrLeft (fun _ : R ⊕ Fin l => ℝ) e).symm _)
  have hψa : ∀ y v, ψ (y, v) = fun d => Sum.elim y v (e d) := by
    intro y v
    rw [hψ]
    funext d
    change (MeasurableEquiv.sumPiEquivProdPi (fun _ : R ⊕ Fin l => ℝ)).symm (y, v) (e d) = Sum.elim y v (e d)
    cases e d <;> rfl
  rw [← hψm.measure_preimage hZ.nullMeasurableSet, Measure.prod_apply (ψ.measurable hZ)]
  have h : ∀ y : R → ℝ, volume (Prod.mk y ⁻¹' (ψ ⁻¹' Z)) ≤ (toMeasurable volume B).indicator (fun _ => S) y := by
    intro y
    have hset : Prod.mk y ⁻¹' (ψ ⁻¹' Z) = {v : Fin l → ℝ | (fun d => Sum.elim y v (e d)) ∈ Z} := by
      ext v
      change ψ (y, v) ∈ Z ↔ (fun d => Sum.elim y v (e d)) ∈ Z
      rw [hψa]
    by_cases hy : y ∈ toMeasurable volume B
    · rw [Set.indicator_of_mem hy, hset]
      exact hS y
    · have h0 : Prod.mk y ⁻¹' (ψ ⁻¹' Z) = ∅ := by
        rw [hset]
        refine Set.eq_empty_of_forall_notMem fun v hv => hy (subset_toMeasurable volume B ?_)
        have h1 := hB _ hv
        have h2 : (fun r => (fun d => Sum.elim y v (e d)) (e.symm (Sum.inl r))) = y := by
          funext r
          simp only [Equiv.apply_symm_apply, Sum.elim_inl]
        rwa [h2] at h1
      rw [h0, measure_empty]
      exact zero_le
  refine (lintegral_mono h).trans ?_
  rw [lintegral_indicator_const (measurableSet_toMeasurable volume B), measure_toMeasurable, mul_comm]

/-- The observations `y` for which some pair `(U, V)` has the given extra entries and a product close to `g y`. -/
theorem measurableSet_nearby {n l : ℕ} (s : Fin n → ℝ) {Ω : Finset (Fin n × Fin n)} (e : Coord n ≃ Ω ⊕ Fin l)
    (f : Fin l → PairIndex n) (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) (r : ℝ) :
    MeasurableSet {y : Coord n → ℝ | ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ j, y (e.symm (Sum.inr j)) =
        pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (f j)) ∧
      ∑ i, ∑ j, (svdMatrix s U V i j - g (fun a => y (e.symm (Sum.inl a))) i j) ^ 2 ≤ r} := by
  have := pack_compactSpace n
  obtain ⟨T, hT⟩ : ∃ T : Set (((Matrix.orthogonalGroup (Fin n) ℝ) × (Matrix.orthogonalGroup (Fin n) ℝ)) ×
      ((Fin l → ℝ) × (Fin n → Fin n → ℝ))),
      T = {q | (∀ j, q.2.1 j =
        pairEntry (q.1.1 : Matrix (Fin n) (Fin n) ℝ) (q.1.2 : Matrix (Fin n) (Fin n) ℝ) (f j)) ∧
        ∑ i, ∑ j, (svdMatrix s q.1.1 q.1.2 i j - q.2.2 i j) ^ 2 ≤ r} := ⟨_, rfl⟩
  have h1 : ∀ i k : Fin n, Continuous fun q : ((Matrix.orthogonalGroup (Fin n) ℝ) ×
      (Matrix.orthogonalGroup (Fin n) ℝ)) × ((Fin l → ℝ) × (Fin n → Fin n → ℝ)) =>
      (q.1.1 : Matrix (Fin n) (Fin n) ℝ) i k := fun i k =>
    (continuous_subtype_val.matrix_elem i k).comp (continuous_fst.comp continuous_fst)
  have h2 : ∀ i k : Fin n, Continuous fun q : ((Matrix.orthogonalGroup (Fin n) ℝ) ×
      (Matrix.orthogonalGroup (Fin n) ℝ)) × ((Fin l → ℝ) × (Fin n → Fin n → ℝ)) =>
      (q.1.2 : Matrix (Fin n) (Fin n) ℝ) i k := fun i k =>
    (continuous_subtype_val.matrix_elem i k).comp (continuous_snd.comp continuous_fst)
  have hTc : IsClosed T := by
    rw [hT, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun j => ?_) (isClosed_le ?_ continuous_const)
    · refine isClosed_eq ((continuous_apply j).comp (continuous_fst.comp continuous_snd)) ?_
      rcases f j with a | a
      · exact h1 a.1 a.2
      · exact h2 a.1 a.2
    · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (Continuous.sub ?_ ?_).pow 2
      · simp only [svdMatrix_apply]
        exact continuous_finsetSum _ fun k _ => ((h1 i k).mul continuous_const).mul (h2 j k)
      · exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hP : IsClosed (Prod.snd '' T) := isClosedMap_snd_of_compactSpace _ hTc
  obtain ⟨φ, hφ⟩ : ∃ φ : (Coord n → ℝ) → (Fin l → ℝ) × (Fin n → Fin n → ℝ),
      φ = fun y => (fun j => y (e.symm (Sum.inr j)), fun i k => g (fun a => y (e.symm (Sum.inl a))) i k) := ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    refine Measurable.prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply _)
      (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => ?_)
    exact (hg i k).comp (measurable_pi_lambda _ fun a => measurable_pi_apply _)
  have heq : {y : Coord n → ℝ | ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ j, y (e.symm (Sum.inr j)) =
        pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (f j)) ∧
      ∑ i, ∑ j, (svdMatrix s U V i j - g (fun a => y (e.symm (Sum.inl a))) i j) ^ 2 ≤ r} =
      φ ⁻¹' (Prod.snd '' T) := by
    ext y
    rw [hφ, hT]
    constructor
    · rintro ⟨U, V, h⟩
      exact ⟨((U, V), _), h, rfl⟩
    · rintro ⟨⟨⟨U, V⟩, w⟩, h, hw⟩
      change w = _ at hw
      subst hw
      exact ⟨U, V, h⟩
  rw [heq]
  exact hφm hP.measurableSet

end OrthogonalCompletion

end
