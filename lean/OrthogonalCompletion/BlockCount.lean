module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.ApproximateDefs
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The number of fast directions in the limit

If `b` is smaller than the approximate count of the limit law, then for blocks of small width the number of fast directions
exceeds `b n ^ 2` by a positive multiple of `n ^ 2`, for all large `n`.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Filter
open scoped ENNReal

/-- The law of the signed singular values. -/
noncomputable def blc_law {n : ℕ} (s : Fin n → ℝ) : Measure ℝ :=
  (2 * (n : ℝ≥0∞))⁻¹ • ∑ i, (Measure.dirac (s i) + Measure.dirac (-s i))

theorem blc_lintegral {n : ℕ} (s : Fin n → ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂blc_law s = (2 * (n : ℝ≥0∞))⁻¹ * ∑ i, (f (s i) + f (-s i)) := by
  rw [blc_law, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]

theorem blc_law_prob {n : ℕ} (s : Fin n → ℝ) (hn : n ≠ 0) : IsProbabilityMeasure (blc_law s) := by
  refine ⟨?_⟩
  rw [← lintegral_one, blc_lintegral, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_add_one_eq_two, mul_comm (n : ℝ≥0∞) 2]
  exact ENNReal.inv_mul_cancel (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn))
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n))

theorem blc_integral {n : ℕ} (s : Fin n → ℝ) (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂blc_law s = (∑ i, (f (s i) + f (-s i))) / (2 * (n : ℝ)) := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a => f.integrable _
  rw [blc_law, integral_smul_measure, integral_finsetSum_measure fun i _ => (hi (s i)).add_measure (hi (-s i))]
  have h : ∀ i, ∫ x, f x ∂(Measure.dirac (s i) + Measure.dirac (-s i)) = f (s i) + f (-s i) := by
    intro i
    rw [integral_add_measure (hi _) (hi _), integral_dirac, integral_dirac]
  rw [Finset.sum_congr rfl fun i _ => h i, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]

/-- The diagonal has at most the mass of the squares of the atoms. -/
theorem blc_diagonal (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} ≤ ENNReal.ofReal (∑' x : ℝ, ν.real {x} ^ 2) := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hsec : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = ν {x} := by
    intro x
    congr 1
    ext y
    exact eq_comm
  have hsum : Summable fun x : ℝ => ν.real {x} ^ 2 := by
    refine summable_of_sum_le (c := 1) (fun x => sq_nonneg _) fun F => ?_
    refine (Finset.sum_le_sum (g := fun x => ν.real {x}) fun x _ => ?_).trans ?_
    · have h0 : 0 ≤ ν.real {x} := measureReal_nonneg
      have h1 : ν.real {x} ≤ 1 := measureReal_le_one
      nlinarith
    · rw [sum_measureReal_singleton]
      exact measureReal_le_one
  have hA : {x : ℝ | 0 < ν {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) (As := fun x : ℝ => ({x} : Set ℝ))
      (fun x => measurableSet_singleton x) fun x y hxy => Set.disjoint_singleton.2 hxy
  have hind : ∀ x : ℝ, ν {x} = {x : ℝ | 0 < ν {x}}.indicator (fun x => ν {x}) x := by
    intro x
    by_cases hx : x ∈ {x : ℝ | 0 < ν {x}}
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact nonpos_iff_eq_zero.1 (not_lt.1 hx)
  have hterm : ∀ x : ℝ, ν {x} * ν {x} = ENNReal.ofReal (ν.real {x} ^ 2) := by
    intro x
    rw [sq, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  rw [Measure.prod_apply hD, lintegral_congr hsec, lintegral_congr hind, lintegral_indicator hA.measurableSet,
    lintegral_countable _ hA, ENNReal.ofReal_tsum_of_nonneg (fun x => sq_nonneg _) hsum]
  rw [tsum_congr fun a : {x : ℝ | 0 < ν {x}} => hterm a]
  exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun x : ℝ => ENNReal.ofReal (ν.real {x} ^ 2)

/-- A strip around the diagonal whose mass is close to that of the diagonal. -/
theorem blc_width (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ) (hT : ∑' x : ℝ, ν.real {x} ^ 2 < T) :
    ∃ w : ℝ, 0 < w ∧ (ν.prod ν) {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} < ENNReal.ofReal T := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Set (ℝ × ℝ), C = fun k : ℕ => {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * (1 / ((k : ℝ) + 1))} :=
    ⟨_, rfl⟩
  have hanti : Antitone C := by
    intro i j hij p hp
    rw [hC] at hp ⊢
    refine le_trans (show |p.1 - p.2| ≤ 2 * (1 / ((j : ℝ) + 1)) from hp) ?_
    exact mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hij) zero_le_two
  have hinter : ⋂ k, C k = {p : ℝ × ℝ | p.1 = p.2} := by
    ext p
    rw [Set.mem_iInter, hC]
    constructor
    · intro h
      have h1 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
      rw [mul_zero] at h1
      have h2 : |p.1 - p.2| ≤ 0 := ge_of_tendsto' h1 h
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
    · intro h k
      change |p.1 - p.2| ≤ 2 * (1 / ((k : ℝ) + 1))
      rw [show p.1 = p.2 from h, sub_self, abs_zero]
      positivity
  have hmeas : ∀ k, MeasurableSet (C k) := by
    intro k
    rw [hC]
    exact (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have h := tendsto_measure_iInter_atTop (μ := ν.prod ν) (fun k => (hmeas k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at h
  have h0 : 0 ≤ ∑' x : ℝ, ν.real {x} ^ 2 := tsum_nonneg fun x => sq_nonneg _
  have hlt : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} < ENNReal.ofReal T :=
    (blc_diagonal ν).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hT)).2 hT)
  obtain ⟨k, hk⟩ := (h.eventually_lt_const hlt).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  rw [hC] at hk
  exact hk

/-- The sum of a symmetric function over all pairs. -/
theorem blc_sum_symm {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) :
    ∑ i, ∑ j, A i j = 2 * (∑ p : SkewIndex n, A p.1.1 p.1.2) + ∑ i, A i i := by
  have h : ∀ i j : Fin n, A i j =
      (if i < j then A i j else 0) + (if j < i then A j i else 0) + (if i = j then A i i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h, hA i j]
  have h1 : ∑ p : SkewIndex n, A p.1.1 p.1.2 = ∑ i, ∑ j, if i < j then A i j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j : Fin n => if i < j then A i j else 0), ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) (fun q => by simp)
      fun q => A q.1 q.2).symm
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if j < i then A j i else 0) =
      ∑ i, ∑ j, if i < j then A i j else 0 := Finset.sum_comm
  have h3 : (∑ i : Fin n, ∑ j : Fin n, if i = j then A i i else 0) = ∑ i, A i i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h i j]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, two_mul]

/-- The points outside the strip for one pair of singular values and all signs. -/
noncomputable def blc_term {n : ℕ} (w : ℝ) (s : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (if |s i - s j| ≤ 2 * w then 0 else 1) + (if |s i - -s j| ≤ 2 * w then 0 else 1) +
    ((if |-s i - s j| ≤ 2 * w then 0 else 1) + if |-s i - -s j| ≤ 2 * w then 0 else 1)

theorem blc_term_le {n : ℕ} {w : ℝ} (hw : 0 < w) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (i j : Fin n) :
    blc_term w s i j ≤ 2 * ((if Far (blockLabel w s i) (blockLabel w s j) then 1 else 0) +
      (if 1 ≤ blockLabel w s i + blockLabel w s j then 1 else 0)) + (if i = j then 4 else 0) := by
  have h01 : ∀ (p : Prop) [Decidable p], (if p then (0 : ℝ) else 1) ≤ 1 := by
    intro p _
    split_ifs <;> norm_num
  have h10 : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := by
    intro p _
    split_ifs <;> norm_num
  have hfar : ∀ a b : Fin n, 2 * w < s b - s a → blockLabel w s a + 2 ≤ blockLabel w s b := by
    intro a b h
    refine Nat.le_floor ?_
    have h1 : (blockLabel w s a : ℝ) ≤ s a / w := Nat.floor_le (div_nonneg (hs a) hw.le)
    have h2 : s a / w + 2 ≤ s b / w := by
      rw [le_div_iff₀ hw, add_mul, div_mul_cancel₀ _ hw.ne']
      linarith
    push_cast
    linarith
  have hone : ∀ a : Fin n, w < s a → 1 ≤ blockLabel w s a := by
    intro a h
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div hw]
    exact h.le
  have hd : (if |s i - s j| ≤ 2 * w then (0 : ℝ) else 1) ≤
      if Far (blockLabel w s i) (blockLabel w s j) then 1 else 0 := by
    by_cases h : |s i - s j| ≤ 2 * w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact h10 _
    · have hF : Far (blockLabel w s i) (blockLabel w s j) := by
        rcases lt_abs.1 (not_le.1 h) with h' | h'
        · exact Or.inr (hfar j i h')
        · exact Or.inl (hfar i j (by linarith))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true hF)]
  have hsum : (if s i + s j ≤ 2 * w then (0 : ℝ) else 1) ≤
      if 1 ≤ blockLabel w s i + blockLabel w s j then 1 else 0 := by
    by_cases h : s i + s j ≤ 2 * w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact h10 _
    · have h1 : 1 ≤ blockLabel w s i + blockLabel w s j := by
        rcases lt_or_ge w (s i) with h' | h'
        · exact le_add_right (hone i h')
        · exact le_add_left (hone j (by linarith [not_le.1 h]))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h1)]
  have hpos : 0 ≤ s i + s j := add_nonneg (hs i) (hs j)
  have e1 : |s i - -s j| = s i + s j := by rw [sub_neg_eq_add, abs_of_nonneg hpos]
  have e2 : |-s i - s j| = s i + s j := by
    rw [show -s i - s j = -(s i + s j) by ring, abs_neg, abs_of_nonneg hpos]
  have e3 : |-s i - -s j| = |s i - s j| := by
    rw [show -s i - -s j = -(s i - s j) by ring, abs_neg]
  rw [blc_term, e1, e2, e3]
  by_cases hij : i = j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hij)]
    have a := h10 (Far (blockLabel w s i) (blockLabel w s j))
    have b := h10 (1 ≤ blockLabel w s i + blockLabel w s j)
    linarith [h01 (|s i - s j| ≤ 2 * w), h01 (s i + s j ≤ 2 * w)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
    linarith

theorem blc_sum_term_le {n : ℕ} {w : ℝ} (hw : 0 < w) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i, ∑ j, blc_term w s i j ≤ 4 * (fastCount (blockLabel w s) : ℝ) + 6 * n := by
  obtain ⟨t, ht⟩ : ∃ t : Fin n → ℕ, t = blockLabel w s := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin n → Fin n → ℝ,
      A = fun i j => (if Far (t i) (t j) then 1 else 0) + (if 1 ≤ t i + t j then 1 else 0) := ⟨_, rfl⟩
  have hsymm : ∀ i j, A i j = A j i := by
    intro i j
    have h1 : Far (t i) (t j) = Far (t j) (t i) := propext Or.comm
    rw [hA]
    simp only [h1, add_comm (t i) (t j)]
  have hfast : ∑ p : SkewIndex n, A p.1.1 p.1.2 = (fastCount t : ℝ) := by
    rw [hA, fastCount, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hdiag : ∑ i, A i i ≤ n := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp)
    have h1 : ¬ Far (t i) (t i) := by
      unfold Far
      omega
    rw [hA]
    simp only [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_add]
    split_ifs <;> norm_num
  have h1 : ∑ i, ∑ j, blc_term w s i j ≤ ∑ i, ∑ j, (2 * A i j + if i = j then 4 else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [hA, ht]
    exact blc_term_le hw s hs i j
  have h2 : ∑ i, ∑ j, (2 * A i j + if i = j then (4 : ℝ) else 0) = 2 * (∑ i, ∑ j, A i j) + 4 * n := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h2, blc_sum_symm A hsymm, hfast] at h1
  rw [← ht]
  linarith

/-- If the strip has small mass under the law of the signed singular values, then there are many fast directions. -/
theorem blc_count {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (hn : n ≠ 0) {w T : ℝ} (hw : 0 < w)
    (h : (blc_law s).prod (blc_law s) {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} < ENNReal.ofReal T) :
    (1 - T) * (n : ℝ) ^ 2 ≤ (fastCount (blockLabel w s) : ℝ) + 3 / 2 * n := by
  have := blc_law_prob s hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hC : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} :=
    (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have hT : ((blc_law s).prod (blc_law s)).real {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} < T :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h
  have hcompl : ((blc_law s).prod (blc_law s)).real {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w}ᶜ =
      (∑ i, ∑ j, blc_term w s i j) / (2 * (n : ℝ)) ^ 2 := by
    have hsec : ∀ x : ℝ, blc_law s (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w}ᶜ) =
        (2 * (n : ℝ≥0∞))⁻¹ * ∑ j, (ENNReal.ofReal (if |x - s j| ≤ 2 * w then 0 else 1) +
          ENNReal.ofReal (if |x - -s j| ≤ 2 * w then 0 else 1)) := by
      intro x
      rw [← lintegral_indicator_one (measurable_prodMk_left hC.compl), blc_lintegral]
      have h1 : ∀ y : ℝ, (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w}ᶜ).indicator (1 : ℝ → ℝ≥0∞) y =
          ENNReal.ofReal (if |x - y| ≤ 2 * w then 0 else 1) := by
        intro y
        by_cases hy : |x - y| ≤ 2 * w
        · rw [Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w}ᶜ from
            fun hc => hc hy), ite_eq_left_of_eq_true _ _ (eq_true hy), ENNReal.ofReal_zero]
        · rw [Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w}ᶜ from hy),
            ite_eq_right_of_eq_false _ _ (eq_false hy), ENNReal.ofReal_one, Pi.one_apply]
      simp only [h1]
    have h2 : (blc_law s).prod (blc_law s) {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w}ᶜ =
        ENNReal.ofReal ((∑ i, ∑ j, blc_term w s i j) / (2 * (n : ℝ)) ^ 2) := by
      have h0 : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 0 else 1 := by
        intro p _
        split_ifs <;> norm_num
      have h3 : (2 * (n : ℝ≥0∞))⁻¹ = ENNReal.ofReal (2 * (n : ℝ))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (mul_pos two_pos hn0), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      rw [Measure.prod_apply hC.compl, lintegral_congr hsec, blc_lintegral, h3]
      have h4 : ∀ x : ℝ, ∑ j, (ENNReal.ofReal (if |x - s j| ≤ 2 * w then 0 else 1) +
            ENNReal.ofReal (if |x - -s j| ≤ 2 * w then 0 else 1)) =
          ENNReal.ofReal (∑ j, ((if |x - s j| ≤ 2 * w then 0 else 1) +
            if |x - -s j| ≤ 2 * w then 0 else 1)) := by
        intro x
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => add_nonneg (h0 _) (h0 _)]
        exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_add (h0 _) (h0 _)).symm
      have h5 : ∀ x : ℝ, (0 : ℝ) ≤ ∑ j, ((if |x - s j| ≤ 2 * w then 0 else 1) +
          if |x - -s j| ≤ 2 * w then 0 else 1) := fun x =>
        Finset.sum_nonneg fun j _ => add_nonneg (h0 _) (h0 _)
      have hi : (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ := inv_nonneg.2 (mul_nonneg zero_le_two hn0.le)
      simp only [h4, ← ENNReal.ofReal_mul hi]
      have h6 : ∀ i, ENNReal.ofReal ((2 * (n : ℝ))⁻¹ * ∑ j, ((if |s i - s j| ≤ 2 * w then 0 else 1) +
              if |s i - -s j| ≤ 2 * w then 0 else 1)) +
            ENNReal.ofReal ((2 * (n : ℝ))⁻¹ * ∑ j, ((if |-s i - s j| ≤ 2 * w then 0 else 1) +
              if |-s i - -s j| ≤ 2 * w then 0 else 1)) =
          ENNReal.ofReal ((2 * (n : ℝ))⁻¹ * ∑ j, blc_term w s i j) := by
        intro i
        rw [← ENNReal.ofReal_add (mul_nonneg hi (h5 _)) (mul_nonneg hi (h5 _)), ← mul_add,
          ← Finset.sum_add_distrib]
        rfl
      have h7 : ∀ i, (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ * ∑ j, blc_term w s i j := fun i =>
        mul_nonneg hi (Finset.sum_nonneg fun j _ =>
          add_nonneg (add_nonneg (h0 _) (h0 _)) (add_nonneg (h0 _) (h0 _)))
      rw [Finset.sum_congr rfl fun i _ => h6 i, ← ENNReal.ofReal_sum_of_nonneg fun i _ => h7 i,
        ← ENNReal.ofReal_mul hi, ← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← sq, inv_mul_eq_div]
    rw [measureReal_def, h2, ENNReal.toReal_ofReal]
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (sq_nonneg _)
    unfold blc_term
    split_ifs <;> norm_num
  rw [probReal_compl_eq_one_sub hC] at hcompl
  have h8 : (1 - T) * (2 * (n : ℝ)) ^ 2 ≤ ∑ i, ∑ j, blc_term w s i j := by
    refine (le_div_iff₀ (pow_pos (mul_pos two_pos hn0) 2)).1 ?_
    rw [← hcompl]
    linarith
  have h9 := h8.trans (blc_sum_term_le hw s hs)
  linear_combination (1 / 4 : ℝ) * h9

theorem exists_block_width (s : (n : ℕ) → Fin n → ℝ) (hs : ∀ n i, 0 ≤ s n i) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : SignedLawTendsto s ν) (m : ℕ → ℕ) (b : ℝ)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 b)) (hb : b < approximateCount ν) :
    ∃ w c : ℝ, 0 < w ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (fastCount (blockLabel w (s n)) : ℝ) - m n := by
  have hm' : Tendsto (fun k : ℕ => (m (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 b) :=
    hm.comp (tendsto_add_atTop_nat 1)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' x : ℝ, ν.real {x} ^ 2 := ⟨_, rfl⟩
  have hbS : b < 1 - S := by
    rw [hS]
    exact hb
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - S - b) / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    linarith
  obtain ⟨w, hw, hwν⟩ := blc_width ν (S + c) (by rw [hS]; linarith)
  have hC : IsClosed {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} :=
    isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ProbabilityMeasure ℝ,
      P = fun k => ⟨blc_law (s (k + 1)), blc_law_prob (s (k + 1)) (Nat.succ_ne_zero k)⟩ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ProbabilityMeasure ℝ, Q = ⟨ν, inferInstance⟩ := ⟨_, rfl⟩
  have hPQ : Tendsto P atTop (𝓝 Q) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h := (hν f).comp (tendsto_add_atTop_nat 1)
    rw [hP, hQ]
    refine h.congr fun k => ?_
    exact (blc_integral (s (k + 1)) f).symm
  have hprod : Tendsto (fun k => (P k).prod (P k)) atTop (𝓝 (Q.prod Q)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (Q, Q)).comp (hPQ.prodMk_nhds hPQ)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprod hC
  have hlt : ((Q.prod Q : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} <
      ENNReal.ofReal (S + c) := by
    rw [hQ]
    exact hwν
  have hev := eventually_lt_of_limsup_lt (hlim.trans_lt hlt)
  have hmev : ∀ᶠ k : ℕ in atTop, (m (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 < b + c :=
    hm'.eventually_lt_const (by linarith)
  have hbig : ∀ᶠ k : ℕ in atTop, 3 / (2 * c) ≤ ((k + 1 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  have hmain : ∀ᶠ k : ℕ in atTop, c * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      (fastCount (blockLabel w (s (k + 1))) : ℝ) - m (k + 1) := by
    filter_upwards [hev, hmev, hbig] with k h1 h2 h3
    have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h4 : (blc_law (s (k + 1))).prod (blc_law (s (k + 1))) {p : ℝ × ℝ | |p.1 - p.2| ≤ 2 * w} <
        ENNReal.ofReal (S + c) := by
      rw [hP] at h1
      exact h1
    have h5 := blc_count (s (k + 1)) (hs (k + 1)) (Nat.succ_ne_zero k) hw h4
    have h6 : (m (k + 1) : ℝ) ≤ (b + c) * ((k + 1 : ℕ) : ℝ) ^ 2 := ((div_lt_iff₀ (pow_pos hn 2)).1 h2).le
    have h7 : 3 / 2 ≤ c * ((k + 1 : ℕ) : ℝ) := by
      have h := (div_le_iff₀ (mul_pos two_pos hc0)).1 h3
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hn.le
    have h9 : 1 - (S + c) = b + 3 * c := by
      rw [hc]
      ring
    rw [h9] at h5
    nlinarith [h5, h6, h8]
  refine ⟨w, c, hw, hc0, ?_⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  exact hmain

end OrthogonalCompletion

end
