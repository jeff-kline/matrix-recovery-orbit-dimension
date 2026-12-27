module

public import OrthogonalCompletion.ApproximateDefs
public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.Impossibility

/-!
# Averages over the positions and the seed

The success probability of a method is at most the probability that the observations do not see the fast directions, plus
the bound for a fixed set of positions and a fixed seed.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory
open scoped ENNReal

universe u

theorem msa_continuous_fst {n : ℕ} (i j : Fin n) :
    Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      (z.1 : Matrix (Fin n) (Fin n) ℝ) i j :=
  (continuous_subtype_val.matrix_elem i j).comp continuous_fst

theorem msa_continuous_snd {n : ℕ} (i j : Fin n) :
    Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      (z.2 : Matrix (Fin n) (Fin n) ℝ) i j :=
  (continuous_subtype_val.matrix_elem i j).comp continuous_snd

theorem msa_measurableSet_sees {n : ℕ} (κ : ℝ) (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) :
    MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω} := by
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := pack_secondCountable n
  have hT : ∀ a d, Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      tangentMatrix s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) a d := by
    rintro a (p | p)
    · exact (((msa_continuous_fst a.1 p.1.1).mul continuous_const).mul (msa_continuous_snd a.2 p.1.2)).sub
        (((msa_continuous_fst a.1 p.1.2).mul continuous_const).mul (msa_continuous_snd a.2 p.1.1))
    · exact (((msa_continuous_fst a.1 p.1.2).mul continuous_const).mul (msa_continuous_snd a.2 p.1.1)).sub
        (((msa_continuous_fst a.1 p.1.1).mul continuous_const).mul (msa_continuous_snd a.2 p.1.2))
  have hG : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      sampleGram s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω :=
    continuous_matrix fun a b => continuous_finsetSum _ fun d _ => (hT a.1 d).mul (hT b.1 d)
  exact (isClosed_le continuous_const hG.matrix_det).measurableSet

theorem msa_measurableSet_spreadOut {n : ℕ} (t : Fin n → ℕ) :
    MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      SpreadOut t (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ)} := by
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := pack_secondCountable n
  have heq : {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      SpreadOut t (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ)} =
      ⋂ (k : ℕ) (a : Fin n) (b : Fin n),
        {z | |(∑ i ∈ Finset.univ.filter fun i => t i = k,
            (z.1 : Matrix (Fin n) (Fin n) ℝ) a i * (z.1 : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then ((Finset.univ.filter fun i => t i = k).card : ℝ) / n else 0)| ≤
                (n : ℝ) ^ (-(2 / 5) : ℝ)} ∩
          ({z | |(∑ i ∈ Finset.univ.filter fun i => t i = k,
            (z.2 : Matrix (Fin n) (Fin n) ℝ) a i * (z.2 : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then ((Finset.univ.filter fun i => t i = k).card : ℝ) / n else 0)| ≤
                (n : ℝ) ^ (-(2 / 5) : ℝ)} ∩
          {z | |∑ i ∈ Finset.univ.filter fun i => t i = k,
            (z.1 : Matrix (Fin n) (Fin n) ℝ) a i * (z.2 : Matrix (Fin n) (Fin n) ℝ) b i| ≤
              (n : ℝ) ^ (-(2 / 5) : ℝ)}) := by
    ext z
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (isClosed_le ((continuous_finsetSum _ fun i _ => (msa_continuous_fst a i).mul (msa_continuous_fst b i)).sub
      continuous_const).abs continuous_const).measurableSet
  · exact (isClosed_le ((continuous_finsetSum _ fun i _ => (msa_continuous_snd a i).mul (msa_continuous_snd b i)).sub
      continuous_const).abs continuous_const).measurableSet
  · exact (isClosed_le (continuous_finsetSum _ fun i _ => (msa_continuous_fst a i).mul (msa_continuous_snd b i)).abs
      continuous_const).measurableSet

/-- If for every point of `G` at most a fraction `β` of the sets `A Ω` contain it, then the measures of the sets `A Ω` add up
to at most the measure of the complement of `G` plus `β`, times the number of sets. -/
theorem msa_average {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (I : Finset ι)
    {A : ι → Set Z} (hA : ∀ i, MeasurableSet (A i)) {G : Set Z} (hG : MeasurableSet G) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ z ∈ G, ∃ J : Finset ι, (∀ i ∈ I, z ∈ A i → i ∈ J) ∧ (J.card : ℝ) ≤ β * (I.card : ℝ)) :
    ∑ i ∈ I, P.real (A i) ≤ (P.real Gᶜ + β) * (I.card : ℝ) := by
  classical
  have h1 : ∑ i ∈ I, P.real (A i) = ∫ z, ∑ i ∈ I, (A i).indicator (fun _ => (1 : ℝ)) z ∂P := by
    rw [integral_finsetSum I fun i _ => (integrable_const (1 : ℝ)).indicator (hA i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hA i), smul_eq_mul, mul_one]
  have h2 : ∫ z, (Gᶜ.indicator (fun _ => (I.card : ℝ)) z + β * (I.card : ℝ)) ∂P =
      (P.real Gᶜ + β) * (I.card : ℝ) := by
    rw [integral_add ((integrable_const _).indicator hG.compl) (integrable_const _),
      integral_indicator_const _ hG.compl, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, add_mul]
  rw [h1, ← h2]
  refine integral_mono (integrable_finsetSum I fun i _ => (integrable_const (1 : ℝ)).indicator (hA i))
    (((integrable_const _).indicator hG.compl).add (integrable_const _)) fun z => ?_
  have h3 : ∑ i ∈ I, (A i).indicator (fun _ => (1 : ℝ)) z = ((I.filter fun i => z ∈ A i).card : ℝ) := by
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
  change ∑ i ∈ I, (A i).indicator (fun _ => (1 : ℝ)) z ≤ Gᶜ.indicator (fun _ => (I.card : ℝ)) z + β * (I.card : ℝ)
  rw [h3]
  by_cases hz : z ∈ G
  · have hz' : z ∉ Gᶜ := fun h => h hz
    rw [Set.indicator_of_notMem hz', zero_add]
    obtain ⟨J, hJ, hJc⟩ := h z hz
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)) hJc
    exact hJ i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
  · rw [Set.indicator_of_mem (show z ∈ Gᶜ from hz)]
    have h4 : ((I.filter fun i => z ∈ A i).card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have h5 : 0 ≤ β * (I.card : ℝ) := by positivity
    linarith

theorem msa_scaledNorm_le {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (h : scaledNorm (A - B) ≤ ε) :
    ∑ i, ∑ j, (B i j - A i j) ^ 2 ≤ ε ^ 2 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (Real.sqrt_le_iff.1 h).2
  rw [div_le_iff₀ hn0] at h1
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply]
  ring

/-- The success probability for a fixed set of positions, with a random seed. -/
theorem msa_fixed_mask {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {T : Type u} [MeasurableSpace T] (τ : Measure T)
    [IsProbabilityMeasure τ] {κ ε p : ℝ} (hp : 0 ≤ p) (Ω : Finset (Fin n × Fin n))
    (hbound : ∀ g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ, (∀ i j, Measurable fun y => g y i j) →
      (μ.prod μ) {z | Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω ∧
        ∑ i, ∑ j, (svdMatrix s z.1 z.2 i j - g (revealed Ω (svdMatrix s z.1 z.2)) i j) ^ 2 ≤ ε ^ 2 * n} ≤
          ENNReal.ofReal p)
    (g : (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) :
    ((μ.prod μ).prod τ).real
        {z | scaledNorm (g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) - svdMatrix s z.1.1 z.1.2) ≤ ε} ≤
      (μ.prod μ).real {z | ¬ Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω} + p := by
  have hsec : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := pack_secondCountable n
  obtain ⟨N, hN⟩ : ∃ N : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
      N = {z | ¬ Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω} := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Set ((Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T),
      W = {z | Sees κ s (z.1.1 : Matrix (Fin n) (Fin n) ℝ) (z.1.2 : Matrix (Fin n) (Fin n) ℝ) Ω ∧
        ∑ i, ∑ j, (svdMatrix s z.1.1 z.1.2 i j - g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) i j) ^ 2 ≤
          ε ^ 2 * n} := ⟨_, rfl⟩
  have hX : ∀ i j, Measurable fun z : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T =>
      svdMatrix s z.1.1 z.1.2 i j := fun i j => (measurable_svdMatrix s i j).comp measurable_fst
  have hgX : ∀ i j, Measurable fun z : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T =>
      g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) i j := fun i j =>
    (hg i j).comp ((measurable_revealed Ω hX).prodMk measurable_snd)
  have hWm : MeasurableSet W := by
    rw [hW]
    exact (measurable_fst (msa_measurableSet_sees κ s Ω)).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((hX i j).sub (hgX i j)).pow_const 2) measurable_const)
  have hWle : ((μ.prod μ).prod τ) W ≤ ENNReal.ofReal p := by
    rw [Measure.prod_apply_symm hWm]
    refine (lintegral_mono fun t => ?_).trans (le_of_eq (?_ : ∫⁻ _ : T, ENNReal.ofReal p ∂τ = ENNReal.ofReal p))
    · refine le_trans (le_of_eq ?_) (hbound (fun y => g (y, t)) fun i j => (hg i j).comp measurable_prodMk_right)
      rw [hW]
      rfl
    · rw [lintegral_const, measure_univ, mul_one]
  have hNle : ((μ.prod μ).prod τ) (N ×ˢ Set.univ) = (μ.prod μ) N := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hsub : {z : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T |
      scaledNorm (g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) - svdMatrix s z.1.1 z.1.2) ≤ ε} ⊆
      N ×ˢ Set.univ ∪ W := by
    intro z hz
    by_cases hsees : Sees κ s (z.1.1 : Matrix (Fin n) (Fin n) ℝ) (z.1.2 : Matrix (Fin n) (Fin n) ℝ) Ω
    · right
      rw [hW]
      exact ⟨hsees, msa_scaledNorm_le hn _ _ hz⟩
    · left
      rw [hN]
      exact ⟨hsees, Set.mem_univ _⟩
  have hle := (measure_mono hsub).trans ((measure_union_le (μ := (μ.prod μ).prod τ) (N ×ˢ Set.univ) W).trans
    (add_le_add hNle.le hWle))
  rw [← hN, measureReal_def, measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hle).trans ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp]

end OrthogonalCompletion

end
