module

public import OrthogonalCompletion.Impossibility
public import OrthogonalCompletion.Packing

/-!
# Balls in the set of matrices `U S Vᵀ`

The distance of two matrices is the largest difference of two entries at the same position. A ball is the set of pairs
`(U, V)` whose matrix lies near a given matrix. These are the facts about balls that are used in a packing argument.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The pairs `(U, V)` for which all entries of `U S Vᵀ` differ from those of `X` by less than `r`. -/
def oal_ball {n : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) :=
  {z | ∀ i j, |svdMatrix s z.1 z.2 i j - X i j| < r}

theorem oal_continuous_entry {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) :
    Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      svdMatrix s z.1 z.2 i j := by
  simp only [svdMatrix_apply]
  exact continuous_finsetSum _ fun k _ =>
    (((continuous_subtype_val.matrix_elem i k).comp continuous_fst).mul continuous_const).mul
      ((continuous_subtype_val.matrix_elem j k).comp continuous_snd)

theorem oal_continuous (n : ℕ) (s : Fin n → ℝ) :
    Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      svdMatrix s z.1 z.2 :=
  continuous_matrix fun i j => oal_continuous_entry s i j

theorem oal_isOpen {n : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : IsOpen (oal_ball s X r) := by
  have h : oal_ball s X r = ⋂ i, ⋂ j, {z | |svdMatrix s z.1 z.2 i j - X i j| < r} := by
    ext z
    simp only [oal_ball, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((oal_continuous_entry s i j).sub continuous_const).abs continuous_const

theorem oal_center {n : ℕ} (s : Fin n → ℝ) (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    {r : ℝ} (hr : 0 < r) : z ∈ oal_ball s (svdMatrix s z.1 z.2) r := fun i j => by
  rwa [sub_self, abs_zero]

/-- A ball about one point of the set has at most the measure of a larger ball about any other point. -/
theorem oal_le {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (z w : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    {r : ℝ} (hr : 0 < r) :
    (μ.prod μ) (oal_ball s (svdMatrix s z.1 z.2) r) ≤
      (μ.prod μ) (oal_ball s (svdMatrix s w.1 w.2) (((n : ℝ) + 1) * (((n : ℝ) + 1) * r))) := by
  have := pack_secondCountable n
  obtain ⟨A, hA⟩ : ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, A = w.1 * z.1⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix.orthogonalGroup (Fin n) ℝ, B = w.2 * z.2⁻¹ := ⟨_, rfl⟩
  have hAz : A * z.1 = w.1 := by rw [hA, inv_mul_cancel_right]
  have hBz : B * z.2 = w.2 := by rw [hB, inv_mul_cancel_right]
  have hmp := (measurePreserving_mul_left μ A).prod (measurePreserving_mul_left μ B)
  refine le_of_le_of_eq (measure_mono (fun y hy => ?_))
    (hmp.measure_preimage (oal_isOpen s _ _).measurableSet.nullMeasurableSet)
  intro i j
  have hAo : A.1 * A.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2
  have hBo : B.1 * B.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 B.2
  change |svdMatrix s (A * y.1) (B * y.2) i j - svdMatrix s w.1 w.2 i j| < _
  rw [← hAz, ← hBz, ← svdMatrix_mul, ← svdMatrix_mul, ← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ, M = svdMatrix s y.1 y.2 - svdMatrix s z.1 z.2 := ⟨_, rfl⟩
  rw [← hM]
  have hMr : ∀ i j, |M i j| ≤ r := fun i j => by
    rw [hM, Matrix.sub_apply]
    exact (hy i j).le
  have h1 : ∀ i j, |(A.1 * M) i j| ≤ (n : ℝ) * r := fun i j =>
    pack_mul_le (fun i j => proj_abs_le_one hAo i j) hMr i j
  have h2 : ∀ i j, |(B.1 * (A.1 * M).transpose) i j| ≤ (n : ℝ) * ((n : ℝ) * r) := fun i j =>
    pack_mul_le (fun i j => proj_abs_le_one hBo i j) (fun a b => h1 b a) i j
  have h3 := h2 j i
  have h4 : (B.1 * (A.1 * M).transpose) j i = (A.1 * M * B.1.transpose) i j := by
    rw [← Matrix.transpose_apply (A.1 * M * B.1.transpose), Matrix.transpose_mul (A.1 * M),
      Matrix.transpose_transpose]
  rw [h4] at h3
  refine h3.trans_lt ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [mul_nonneg hn hr.le]

theorem oal_piece {n : ℕ} {a b c r : ℝ} (hr : 0 < r)
    (h : ⌊(a - c) * (((n : ℝ) + 1) * ((n : ℝ) + 1) / r)⌋ = ⌊(b - c) * (((n : ℝ) + 1) * ((n : ℝ) + 1) / r)⌋) :
    |a - b| < r / ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 1) / r := div_pos (mul_pos hn hn) hr
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_mul, abs_mul, abs_of_pos hc, sub_sub_sub_cancel_right] at h1
  rw [← mul_div_assoc, div_lt_one hr] at h1
  rw [div_div, lt_div_iff₀ (mul_pos hn hn)]
  exact h1

theorem oal_index {n : ℕ} {a c q r : ℝ} (hr : 0 < r) (h : |a - c| < q * r) :
    ⌊(a - c) * (((n : ℝ) + 1) * ((n : ℝ) + 1) / r)⌋ ∈
      Finset.Icc (-⌈q * (((n : ℝ) + 1) * ((n : ℝ) + 1))⌉) ⌈q * (((n : ℝ) + 1) * ((n : ℝ) + 1))⌉ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 1) / r := div_pos (mul_pos hn hn) hr
  have h2 : |(a - c) * (((n : ℝ) + 1) * ((n : ℝ) + 1) / r)| ≤ (⌈q * (((n : ℝ) + 1) * ((n : ℝ) + 1))⌉ : ℝ) := by
    rw [abs_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_right h.le hc.le).trans (Eq.trans_le ?_ (Int.le_ceil _))
    field_simp
  rw [abs_le] at h2
  refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
  · rw [Int.cast_neg]
    exact h2.1
  · exact_mod_cast (Int.floor_le _).trans h2.2

/-- A ball of radius `q * r` has at most a fixed multiple of the measure of a ball of radius `r`. -/
theorem oal_doubling {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (w : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) (q : ℝ) :
    ∃ M : ℕ, ∀ r : ℝ, 0 < r → (μ.prod μ) (oal_ball s (svdMatrix s w.1 w.2) (q * r)) ≤
      (M : ENNReal) * (μ.prod μ) (oal_ball s (svdMatrix s w.1 w.2) r) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n → Fin n → ℤ), I = Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
      Finset.Icc (-⌈q * (((n : ℝ) + 1) * ((n : ℝ) + 1))⌉) ⌈q * (((n : ℝ) + 1) * ((n : ℝ) + 1))⌉ := ⟨_, rfl⟩
  refine ⟨I.card, fun r hr => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin n) (Fin n) ℝ, X = svdMatrix s w.1 w.2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → Fin n → Fin n → ℤ,
      f = fun y i j => ⌊(svdMatrix s y.1 y.2 i j - X i j) * (((n : ℝ) + 1) * ((n : ℝ) + 1) / r)⌋ := ⟨_, rfl⟩
  rw [← hX]
  have hcover : oal_ball s X (q * r) ⊆ ⋃ k ∈ I, (oal_ball s X (q * r) ∩ {y | f y = k}) := by
    intro y hy
    refine Set.mem_iUnion₂.2 ⟨f y, ?_, hy, rfl⟩
    rw [hI, hf]
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => oal_index hr (hy i j)
  have hpiece : ∀ k ∈ I, (μ.prod μ) (oal_ball s X (q * r) ∩ {y | f y = k}) ≤ (μ.prod μ) (oal_ball s X r) := by
    intro k _
    rcases (oal_ball s X (q * r) ∩ {y | f y = k}).eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
    · rw [h, measure_empty]
      exact bot_le
    have hsub : oal_ball s X (q * r) ∩ {y | f y = k} ⊆
        oal_ball s (svdMatrix s y₀.1 y₀.2) (r / ((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
      intro y hy i j
      have h : f y = f y₀ := Eq.trans hy.2 (Eq.symm hy₀.2)
      rw [hf] at h
      exact oal_piece hr (congrFun (congrFun h i) j)
    refine (measure_mono hsub).trans ((oal_le s μ y₀ w (div_pos (div_pos hr hn) hn)).trans_eq ?_)
    rw [mul_div_cancel₀ (r / ((n : ℝ) + 1)) hn.ne', mul_div_cancel₀ r hn.ne', hX]
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hpiece).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- An open set that contains all pairs with matrix in a compact set `K` contains all balls of some fixed radius about
the matrices of `K`. -/
theorem oal_radius {n : ℕ} (s : Fin n → ℝ) (K : Set (Matrix (Fin n) (Fin n) ℝ)) (hK : IsCompact K)
    (O : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)) (hO : IsOpen O)
    (hKO : {z | svdMatrix s z.1 z.2 ∈ K} ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ k ∈ K, oal_ball s k r ⊆ O := by
  have := pack_compactSpace n
  obtain ⟨e, he⟩ : ∃ e : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ, e = fun M i j => M i j := ⟨_, rfl⟩
  have hec : Continuous e := by
    rw [he]
    exact continuous_pi fun i => continuous_pi fun j => continuous_id.matrix_elem i j
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → Fin n → Fin n → ℝ,
      φ = fun z i j => svdMatrix s z.1 z.2 i j := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφ]
    exact continuous_pi fun i => continuous_pi fun j => oal_continuous_entry s i j
  have hC : IsClosed (φ '' Oᶜ) := (hO.isClosed_compl.isCompact.image hφc).isClosed
  have hsub : e '' K ⊆ (φ '' Oᶜ)ᶜ := by
    rintro _ ⟨k, hk, rfl⟩ ⟨y, hy, hey⟩
    have h : svdMatrix s y.1 y.2 = k := by
      ext i j
      rw [hφ, he] at hey
      exact congrFun (congrFun hey i) j
    refine hy (hKO ?_)
    change svdMatrix s y.1 y.2 ∈ K
    rwa [h]
  obtain ⟨δ, hδ0, hδ⟩ := (hK.image hec).exists_thickening_subset_open hC.isOpen_compl hsub
  refine ⟨δ, hδ0, fun k hk y hy => ?_⟩
  by_contra hyO
  refine hδ (Metric.mem_thickening_iff.2 ⟨e k, ⟨k, hk, rfl⟩, ?_⟩) ⟨y, hyO, rfl⟩
  refine (dist_pi_lt_iff hδ0).2 fun i => (dist_pi_lt_iff hδ0).2 fun j => ?_
  rw [Real.dist_eq, hφ, he]
  exact hy i j

/-- A largest set of points of `T` whose images have matrices that are far apart. Every image of a point of `T` is
close to the image of one of them, and the balls about their images are disjoint. -/
theorem oal_maximal {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (T : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ))
    (g : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ), (∀ x ∈ F, x ∈ T) ∧
      (F : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)).PairwiseDisjoint
        (fun x => oal_ball s (svdMatrix s (g x).1 (g x).2) (r / 4)) ∧
      ∀ x ∈ T, ∃ x' ∈ F,
        ∀ i j, |svdMatrix s (g x).1 (g x).2 i j - svdMatrix s (g x').1 (g x').2 i j| < r / 2 := by
  classical
  have := pack_secondCountable n
  obtain ⟨D, hD⟩ : ∃ D : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ, D = fun x => svdMatrix s (g x).1 (g x).2 := ⟨_, rfl⟩
  have hD' : ∀ x, svdMatrix s (g x).1 (g x).2 = D x := fun x => by rw [hD]
  simp only [hD']
  obtain ⟨Sep, hSep⟩ : ∃ Sep : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) → Prop,
      Sep = fun F => ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → ¬ ∀ i j, |D x i j - D x' i j| < r / 2 := ⟨_, rfl⟩
  have hdisj : ∀ F, Sep F →
      (F : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)).PairwiseDisjoint
        (fun x => oal_ball s (D x) (r / 4)) := by
    intro F hF x hx x' hx' hne
    rw [hSep] at hF
    refine Set.disjoint_left.2 fun y hy hy' => hF x hx x' hx' hne fun i j => ?_
    have a := hy i j
    have b := hy' i j
    rw [abs_lt] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht : 0 < r / 4 / ((n : ℝ) + 1) / ((n : ℝ) + 1) := div_pos (div_pos (by linarith) hn) hn
  obtain ⟨c, hc⟩ : ∃ c : ENNReal,
      c = (μ.prod μ) (oal_ball s (svdMatrix s 1 1) (r / 4 / ((n : ℝ) + 1) / ((n : ℝ) + 1))) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 :=
    hc ▸ ((oal_isOpen _ _ _).measure_pos (μ.prod μ) ⟨(1, 1), oal_center s (1, 1) ht⟩).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc0 ENNReal.one_ne_top
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {k |
      ∃ F : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
        (∀ x ∈ F, x ∈ T) ∧ Sep F ∧ F.card = k} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨N, fun k hk => ?_⟩
    rw [hS] at hk
    obtain ⟨F, _, hF, rfl⟩ := hk
    have h1 : (F.card : ENNReal) * c ≤ 1 := by
      have h2 : ∀ x ∈ F, c ≤ (μ.prod μ) (oal_ball s (D x) (r / 4)) := by
        intro x _
        have h3 := oal_le s μ (1, 1) (g x) ht
        rwa [mul_div_cancel₀ (r / 4 / ((n : ℝ) + 1)) hn.ne', mul_div_cancel₀ (r / 4) hn.ne', hD', ← hc] at h3
      have h4 := Finset.sum_le_sum h2
      rw [Finset.sum_const, nsmul_eq_mul,
        ← measure_biUnion_finset (hdisj F hF) fun x _ => (oal_isOpen _ _ _).measurableSet] at h4
      exact h4.trans prob_le_one
    by_contra h
    have h5 : (N : ENNReal) * c ≤ (F.card : ENNReal) * c := by
      have h6 : (N : ENNReal) ≤ (F.card : ENNReal) := Nat.cast_le.2 (le_of_not_ge h)
      gcongr
    exact absurd (hN.trans_le (h5.trans h1)) (lt_irrefl _)
  have hne : S.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hS]
    refine ⟨∅, fun x hx => absurd hx (Finset.notMem_empty x), ?_, Finset.card_empty⟩
    rw [hSep]
    exact fun x hx => absurd hx (Finset.notMem_empty x)
  have hmem := Nat.sSup_mem hne hbdd
  have hmem' : sSup S ∈ {k |
      ∃ F : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
        (∀ x ∈ F, x ∈ T) ∧ Sep F ∧ F.card = k} := hS ▸ hmem
  obtain ⟨F, hFT, hF, hcard⟩ := hmem'
  refine ⟨F, hFT, hdisj F hF, fun x hx => ?_⟩
  by_contra h
  have h' : ∀ x' ∈ F, ¬ ∀ i j, |D x i j - D x' i j| < r / 2 := fun x' hx' hcl => h ⟨x', hx', hcl⟩
  have hxF : x ∉ F := fun hm => h' x hm fun i j => by
    rw [sub_self, abs_zero]
    linarith
  have hmore : F.card + 1 ∈ S := by
    rw [hS]
    refine ⟨insert x F, fun a ha => ?_, ?_, Finset.card_insert_of_notMem hxF⟩
    · rcases Finset.mem_insert.1 ha with ha | ha
      · exact ha ▸ hx
      · exact hFT a ha
    rw [hSep] at hF ⊢
    intro a ha b hb hab hcl
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · rw [ha] at hcl
      exact h' b hb hcl
    · rw [hb] at hcl
      refine h' a ha fun i j => ?_
      rw [abs_sub_comm]
      exact hcl i j
    · exact hF a ha b hb hab hcl
  have h6 := le_csSup hbdd hmore
  omega

end OrthogonalCompletion

end
