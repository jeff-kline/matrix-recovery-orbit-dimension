module

public import OrthogonalCompletion.GoodDet
public import OrthogonalCompletion.Packing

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
  have := pack_compactSpace n
  have := pack_metrizable n
  obtain ⟨M, hM⟩ := pack_doubling μ (4 * ((n : ℝ) + 1) * ((n : ℝ) + 1) * max L 1)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hL1 : (0 : ℝ) < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key : ∀ ε : ENNReal, ε ≠ 0 → μ T ≤ (M : ENNReal) * ε := by
    intro ε hε
    obtain ⟨U, hKU, hUo, hUε⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) K ε (by
      rw [hK0]
      exact pos_iff_ne_zero.2 hε)
    obtain ⟨r, hr, hrad⟩ := pack_radius hK hUo hKU
    obtain ⟨F, hFT, hdisj, hmax⟩ := pack_maximal μ T g hr
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r / 4 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hs0 : 0 < s := hs ▸ div_pos (by linarith) hn
    have hsum : (F.card : ENNReal) * μ (pack_ball 1 s) ≤ ε := by
      have h2 : ∀ X ∈ F, μ (pack_ball 1 s) ≤ μ (pack_ball (g X) (r / 4)) := by
        intro X _
        have h3 := pack_ge μ (g X) hs0
        have h4 : ((n : ℝ) + 1) * s = r / 4 := by rw [hs, mul_div_cancel₀ (r / 4) hn.ne']
        rwa [h4] at h3
      have h5 := Finset.sum_le_sum h2
      rw [Finset.sum_const, nsmul_eq_mul,
        ← measure_biUnion_finset hdisj fun X _ => (pack_isOpen _ _).measurableSet] at h5
      refine h5.trans (le_trans (measure_mono (Set.iUnion₂_subset fun X hX => ?_)) hUε.le)
      intro Y hY
      exact hrad (g X) (hg X (hFT X hX)) fun i j => (hY i j).trans (by linarith)
    have hcover : T ⊆ ⋃ X' ∈ F, pack_ball X' (max L 1 * r) := by
      intro X hX
      obtain ⟨X', hX', hclose⟩ := hmax X hX
      refine Set.mem_iUnion₂.2 ⟨X', hX', fun i j => ?_⟩
      refine (hL X hX X' (hFT X' hX') (r / 2) (fun i j => (hclose i j).le) i j).trans_lt ?_
      exact (mul_le_mul_of_nonneg_right (le_max_left L 1) (by linarith)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) hL1)
    have heach : ∀ X' ∈ F, μ (pack_ball X' (max L 1 * r)) ≤ (M : ENNReal) * μ (pack_ball 1 s) := by
      intro X' _
      have h6 : ((n : ℝ) + 1) * (max L 1 * r) = 4 * ((n : ℝ) + 1) * ((n : ℝ) + 1) * max L 1 * s := by
        rw [hs]
        field_simp
      refine (pack_le μ X' (mul_pos hL1 hr)).trans ?_
      rw [h6]
      exact hM s hs0
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    gcongr
  by_contra h0
  obtain ⟨e, he0, he⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top M) h0
  have h7 := key e (ENNReal.coe_ne_zero.2 he0.ne')
  rw [mul_comm] at h7
  exact lt_irrefl _ (h7.trans_lt he)

/-- The normal part of a change `M` of a matrix with orthonormal rows is of second order in `M`. -/
theorem alt_second_order {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ} (hA : A * A.transpose = 1)
    (hY : (A + M) * (A + M).transpose = 1) : M * A.transpose + A * M.transpose = -(M * M.transpose) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hA] at hY
  refine add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) ℝ)) ?_
  rw [add_zero]
  refine Eq.trans ?_ hY
  abel

theorem alt_triple {n : ℕ} {X M N : Matrix (Fin n) (Fin n) ℝ} (hX : X * X.transpose = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hM : ∀ i j, |M i j| ≤ a) (hN : ∀ i j, |N i j| ≤ b) (i j : Fin n) :
    |(M * N.transpose * X) i j| ≤ (n : ℝ) * ((n : ℝ) * (a * b)) := by
  have hin : ∀ h : Fin n, |(M * N.transpose) i h| ≤ (n : ℝ) * (a * b) := by
    intro h
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => a * b) fun l _ => ?_).trans_eq ?_
    · rw [Matrix.transpose_apply, abs_mul]
      exact mul_le_mul (hM i l) (hN h l) (abs_nonneg _) ha
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (a * b)) fun h _ => ?_).trans_eq ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (proj_abs_le_one hX h j)).trans (hin h)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Near a regular orthogonal matrix the revealed entries control all entries. -/
theorem regular_local_bound {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hX₀ : X₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hreg : Regular Ω X₀) :
    ∃ s L : ℝ, 0 < s ∧ ∀ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ Z ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ i j, |Y i j - X₀ i j| < s) → (∀ i j, |Z i j - X₀ i j| < s) →
        ∀ r : ℝ, (∀ a ∈ Ω, |Y a.1 a.2 - Z a.1 a.2| ≤ r) → 0 ≤ r → ∀ i j, |Y i j - Z i j| ≤ L * r := by
  have hX : X₀ * X₀.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hX₀
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Ωᶜ : Finset (Fin n × Fin n)) (Ωᶜ : Finset (Fin n × Fin n)) ℝ,
      Q = (normalProj X₀).submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  have hP : Q.PosDef := hQ ▸ hreg
  have hinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ a, ∑ b, |Q⁻¹ a b| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  obtain ⟨d, hd⟩ : ∃ d : ℝ,
      d = ∑ b : (Ωᶜ : Finset (Fin n × Fin n)), ∑ a ∈ Ω, |normalProj X₀ b.val a| := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = c * ((n : ℝ) * n) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := hc1 ▸ mul_nonneg hc0 (by positivity)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (2 * (c1 + 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ by positivity
  have hc1s : c1 * s ≤ 1 / 2 := by
    rw [hs, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨s, 2 + 2 * (c * d), hs0, fun Y hY Z hZ hYc hZc r hΩ hr0 i j => ?_⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : Matrix (Fin n) (Fin n) ℝ, H1 = Y - X₀ := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : Matrix (Fin n) (Fin n) ℝ, H2 = Z - X₀ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin n) (Fin n) ℝ, H = Y - Z := ⟨_, rfl⟩
  have hs1 : H1 * X₀.transpose + X₀ * H1.transpose = -(H1 * H1.transpose) := by
    refine alt_second_order hX ?_
    rw [hH1, add_sub_cancel]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hY
  have hs2 : H2 * X₀.transpose + X₀ * H2.transpose = -(H2 * H2.transpose) := by
    refine alt_second_order hX ?_
    rw [hH2, add_sub_cancel]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hZ
  have hHd : H = H1 - H2 := by rw [hH, hH1, hH2, sub_sub_sub_cancel_right]
  have hsum : H * X₀.transpose + X₀ * H.transpose = -(H1 * H.transpose + H * H2.transpose) := by
    have h : H * X₀.transpose + X₀ * H.transpose =
        (H1 * X₀.transpose + X₀ * H1.transpose) - (H2 * X₀.transpose + X₀ * H2.transpose) := by
      rw [hHd, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [h, hs1, hs2, hHd, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hH1s : ∀ i j, |H1 i j| ≤ s := fun i j => by
    rw [hH1, Matrix.sub_apply]
    exact (hYc i j).le
  have hH2s : ∀ i j, |H2 i j| ≤ s := fun i j => by
    rw [hH2, Matrix.sub_apply]
    exact (hZc i j).le
  have hHΩ : ∀ a ∈ Ω, |H a.1 a.2| ≤ r := fun a ha => by
    rw [hH, Matrix.sub_apply]
    exact hΩ a ha
  obtain ⟨x, hx⟩ : ∃ x : (Ωᶜ : Finset (Fin n × Fin n)) → ℝ, x = fun a => H a.val.1 a.val.2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ∑ a, |x a| := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := hh ▸ Finset.sum_nonneg fun a _ => abs_nonneg _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = r + h := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have hHt : ∀ i j, |H i j| ≤ t := by
    intro i j
    by_cases hm : (i, j) ∈ Ω
    · exact (hHΩ (i, j) hm).trans (by linarith)
    · have h1 := Finset.single_le_sum (f := fun a => |x a|) (fun a _ => abs_nonneg _)
        (Finset.mem_univ (⟨(i, j), Finset.mem_compl.mpr hm⟩ : (Ωᶜ : Finset (Fin n × Fin n))))
      rw [← hh] at h1
      have h2 : |H i j| ≤ h := by simpa only [hx] using h1
      linarith
  have hPH : ∀ b : Fin n × Fin n,
      |(normalProj X₀).mulVec (fun a => H a.1 a.2) b| ≤ (n : ℝ) * ((n : ℝ) * (s * t)) := by
    intro b
    have h1 := alt_triple hX hs0.le hH1s hHt b.1 b.2
    have h2 := alt_triple hX ht0 hHt hH2s b.1 b.2
    rw [mul_comm t s] at h2
    rw [normalProj_mulVec, hsum]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.neg_apply, Matrix.add_apply]
    rw [abs_div, abs_neg, abs_two]
    have h3 := abs_add_le ((H1 * H.transpose * X₀) b.1 b.2) ((H * H2.transpose * X₀) b.1 b.2)
    linarith
  have hQx : ∀ b, |Q.mulVec x b| ≤ (n : ℝ) * ((n : ℝ) * (s * t)) + d * r := by
    intro b
    have h1 : Q.mulVec x b = (normalProj X₀).mulVec (fun a => H a.1 a.2) b.val -
        ∑ a ∈ Ω, normalProj X₀ b.val a * H a.1 a.2 := by
      refine eq_sub_of_add_eq ?_
      simp only [Matrix.mulVec, dotProduct, hQ, hx, Matrix.submatrix_apply]
      rw [Finset.sum_coe_sort (Ωᶜ : Finset (Fin n × Fin n)) fun a => normalProj X₀ b.val a * H a.1 a.2]
      exact Finset.sum_compl_add_sum Ω _
    have h2 : |∑ a ∈ Ω, normalProj X₀ b.val a * H a.1 a.2| ≤
        (∑ a ∈ Ω, |normalProj X₀ b.val a|) * r := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hHΩ a ha) (abs_nonneg _)
    have h3 : ∑ a ∈ Ω, |normalProj X₀ b.val a| ≤ d := by
      rw [hd]
      exact Finset.single_le_sum
        (f := fun b : (Ωᶜ : Finset (Fin n × Fin n)) => ∑ a ∈ Ω, |normalProj X₀ b.val a|)
        (fun b _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ b)
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add (hPH b.val) (h2.trans (mul_le_mul_of_nonneg_right h3 hr0)))
  have hxa : ∀ a, |x a| ≤ (∑ b, |Q⁻¹ a b|) * ((n : ℝ) * ((n : ℝ) * (s * t)) + d * r) := by
    intro a
    have h1 : x a = ∑ b, Q⁻¹ a b * Q.mulVec x b := by
      have h : Q⁻¹.mulVec (Q.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      exact (congrFun h a).symm
    rw [h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hQx b) (abs_nonneg _)
  have hhb : h ≤ t / 2 + c * d * r := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun a _ => hxa a
    rw [← hh, ← Finset.sum_mul, ← hc] at h1
    have h2 : c * ((n : ℝ) * ((n : ℝ) * (s * t)) + d * r) = c1 * s * t + c * d * r := by
      rw [hc1]
      ring
    have h3 := mul_le_mul_of_nonneg_right hc1s ht0
    linarith
  have hfin := hHt i j
  rw [hH, Matrix.sub_apply] at hfin
  linarith

/-- If almost every orthogonal matrix is good, then almost every orthogonal matrix has good alternatives only. -/
theorem haar_bad_alternative_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : μ {X | ¬ Good Ω (X : Matrix (Fin n) (Fin n) ℝ)} = 0) :
    μ {X | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ ¬ Good Ω Y} = 0 := by
  have := pack_compactSpace n
  have := pack_secondCountable n
  obtain ⟨K, hKdef⟩ : ∃ K : Set (Matrix.orthogonalGroup (Fin n) ℝ),
      K = {X : Matrix.orthogonalGroup (Fin n) ℝ | ¬ Good Ω X.1} := ⟨_, rfl⟩
  have hK : IsCompact K := by
    have he : K = {X : Matrix.orthogonalGroup (Fin n) ℝ | goodDet Ω X.1 = 0} := by
      rw [hKdef]
      ext X
      change ¬ Good Ω X.1 ↔ goodDet Ω X.1 = 0
      rw [good_iff_goodDet_ne_zero Ω X.2, not_not]
    rw [he]
    exact (isClosed_eq ((continuous_goodDet Ω).comp continuous_subtype_val) continuous_const).isCompact
  have hK0 : μ K = 0 := hKdef ▸ h
  obtain ⟨T, hT⟩ : ∃ T : Set (Matrix.orthogonalGroup (Fin n) ℝ), T = {X | Good Ω X.1 ∧
      ∃ Y : Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y.1 a.1 a.2 = X.1 a.1 a.2) ∧ ¬ Good Ω Y.1} :=
    ⟨_, rfl⟩
  have hchoice : ∀ X : Matrix.orthogonalGroup (Fin n) ℝ, ∃ Z : Matrix.orthogonalGroup (Fin n) ℝ,
      X ∈ T → (∀ a ∈ Ω, Z.1 a.1 a.2 = X.1 a.1 a.2) ∧ ¬ Good Ω Z.1 := by
    intro X
    by_cases hX : X ∈ T
    · rw [hT] at hX
      obtain ⟨_, Z, hZ⟩ := hX
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨X, fun h => absurd h hX⟩
  choose g hg using hchoice
  have hT0 : μ T = 0 := by
    refine measure_null_of_locally_null T fun X₀ hX₀ => ?_
    have hgood : Good Ω X₀.1 := by
      rw [hT] at hX₀
      exact hX₀.1
    obtain ⟨s, L, hs, hbound⟩ := regular_local_bound Ω X₀.1 X₀.2 hgood.1
    refine ⟨T ∩ pack_ball X₀ s,
      inter_mem_nhdsWithin T ((pack_isOpen X₀ s).mem_nhds (pack_center X₀ hs)), ?_⟩
    refine haar_null_of_expanding μ K (T ∩ pack_ball X₀ s) hK hK0 g (fun X hX => ?_) L ?_
    · rw [hKdef]
      exact (hg X hX.1).2
    intro X hX X' hX' r hr i j
    have hr0 : 0 ≤ r := (abs_nonneg _).trans (hr i j)
    refine hbound X.1 X.2 X'.1 X'.2 hX.2 hX'.2 r (fun a ha => ?_) hr0 i j
    rw [← (hg X hX.1).1 a ha, ← (hg X' hX'.1).1 a ha]
    exact hr a.1 a.2
  refine measure_mono_null (fun X hX => ?_) (measure_union_null hK0 hT0)
  by_cases hgX : Good Ω X.1
  · refine Or.inr ?_
    obtain ⟨Y, hY, hagree, hbad⟩ := hX
    rw [hT]
    exact ⟨hgX, ⟨Y, hY⟩, hagree, hbad⟩
  · refine Or.inl ?_
    rw [hKdef]
    exact hgX

end OrthogonalCompletion

end
