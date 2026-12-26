module

public import OrthogonalCompletion.OrthogonalGroupNull
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Balls in the orthogonal group

The distance of two matrices is the largest difference of two entries at the same position. These are the facts
about balls for this distance and a Haar measure that are used in a packing argument.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The orthogonal matrices whose entries all differ from those of `X` by less than `r`. -/
def pack_ball {n : ℕ} (X : Matrix.orthogonalGroup (Fin n) ℝ) (r : ℝ) : Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  {Y | ∀ i j, |Y.1 i j - X.1 i j| < r}

theorem pack_compactSpace (n : ℕ) : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)

/-- The entries of an orthogonal matrix embed the orthogonal group into a space of functions. -/
theorem pack_isInducing (n : ℕ) : Topology.IsInducing
    (fun (X : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) => X.1 i j) := by
  have := pack_compactSpace n
  have hc : Continuous (fun (X : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) => X.1 i j) :=
    continuous_pi fun i => continuous_pi fun j => continuous_subtype_val.matrix_elem i j
  have hi : Function.Injective (fun (X : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) => X.1 i j) := by
    intro X Y h
    apply Subtype.ext
    ext i j
    exact congrFun (congrFun h i) j
  exact (hc.isClosedEmbedding hi).isInducing

theorem pack_metrizable (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (pack_isInducing n).pseudoMetrizableSpace

theorem pack_secondCountable (n : ℕ) : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (pack_isInducing n).secondCountableTopology

theorem pack_mul_le {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, |A i j| ≤ 1) {r : ℝ}
    (hM : ∀ i j, |M i j| ≤ r) (i j : Fin n) : |(A * M) i j| ≤ (n : ℝ) * r := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => r) fun k _ => ?_).trans_eq ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hA i k)).trans (hM k j)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pack_mul_inv {n : ℕ} (X Y : Matrix.orthogonalGroup (Fin n) ℝ) : X.1 * (X⁻¹ * Y).1 = Y.1 := by
  change (X * (X⁻¹ * Y)).1 = Y.1
  rw [mul_inv_cancel_left]

theorem pack_subset_preimage {n : ℕ} (X : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    pack_ball X r ⊆ (fun h => X⁻¹ * h) ⁻¹' pack_ball 1 (((n : ℝ) + 1) * r) := by
  intro Y hY i j
  have h1 : X.1 * X.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 X.2
  have h2 : X.1.transpose * X.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 X.2
  have hE : (X⁻¹ * Y).1 - 1 = X.1.transpose * (Y.1 - X.1) := by
    rw [Matrix.mul_sub, h2, ← pack_mul_inv X Y, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h3 := pack_mul_le (A := X.1.transpose) (M := Y.1 - X.1)
    (fun i j => proj_abs_le_one h1 j i) (fun i j => (hY i j).le) i j
  rw [← hE] at h3
  change |((X⁻¹ * Y).1 - 1) i j| < ((n : ℝ) + 1) * r
  exact h3.trans_lt (by linarith)

theorem pack_preimage_subset {n : ℕ} (X : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    (fun h => X⁻¹ * h) ⁻¹' pack_ball 1 r ⊆ pack_ball X (((n : ℝ) + 1) * r) := by
  intro Y hY i j
  have h1 : X.1 * X.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 X.2
  have hE : X.1 * ((X⁻¹ * Y).1 - 1) = Y.1 - X.1 := by
    rw [Matrix.mul_sub, pack_mul_inv, Matrix.mul_one]
  have h3 := pack_mul_le (A := X.1) (M := (X⁻¹ * Y).1 - 1)
    (fun i j => proj_abs_le_one h1 i j) (fun i j => (hY i j).le) i j
  rw [hE] at h3
  change |(Y.1 - X.1) i j| < ((n : ℝ) + 1) * r
  exact h3.trans_lt (by linarith)

theorem pack_le {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    (X : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    μ (pack_ball X r) ≤ μ (pack_ball 1 (((n : ℝ) + 1) * r)) :=
  (measure_mono (pack_subset_preimage X hr)).trans_eq (measure_preimage_mul μ _ _)

theorem pack_ge {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    (X : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    μ (pack_ball 1 r) ≤ μ (pack_ball X (((n : ℝ) + 1) * r)) :=
  (measure_preimage_mul μ X⁻¹ _).symm.trans_le (measure_mono (pack_preimage_subset X hr))

theorem pack_isOpen {n : ℕ} (X : Matrix.orthogonalGroup (Fin n) ℝ) (r : ℝ) : IsOpen (pack_ball X r) := by
  have h : pack_ball X r = ⋂ i, ⋂ j, {Y : Matrix.orthogonalGroup (Fin n) ℝ | |Y.1 i j - X.1 i j| < r} := by
    ext Y
    simp only [pack_ball, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_subtype_val.matrix_elem i j).sub continuous_const).abs continuous_const

theorem pack_center {n : ℕ} (X : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) : X ∈ pack_ball X r :=
  fun i j => by rwa [sub_self, abs_zero]

theorem pack_piece {n : ℕ} (X Y : Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) (i j : Fin n)
    (h : ⌊(Y.1 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * (((n : ℝ) + 1) / r)⌋ =
      ⌊(X.1 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * (((n : ℝ) + 1) / r)⌋) :
    |Y.1 i j - X.1 i j| < r / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1) / r := div_pos hn hr
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_mul, abs_mul, abs_of_pos hc, sub_sub_sub_cancel_right] at h1
  rw [← mul_div_assoc, div_lt_one hr] at h1
  rw [lt_div_iff₀ hn]
  exact h1

theorem pack_index {n : ℕ} (Y : Matrix.orthogonalGroup (Fin n) ℝ) {q r : ℝ} (hr : 0 < r)
    (hY : Y ∈ pack_ball 1 (q * r)) (i j : Fin n) :
    ⌊(Y.1 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * (((n : ℝ) + 1) / r)⌋ ∈
      Finset.Icc (-⌈q * ((n : ℝ) + 1)⌉) ⌈q * ((n : ℝ) + 1)⌉ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < ((n : ℝ) + 1) / r := div_pos hn hr
  have h1 : |Y.1 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ q * r := (hY i j).le
  have h2 : |(Y.1 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * (((n : ℝ) + 1) / r)| ≤
      (⌈q * ((n : ℝ) + 1)⌉ : ℝ) := by
    rw [abs_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_right h1 hc.le).trans (Eq.trans_le ?_ (Int.le_ceil _))
    field_simp
  rw [abs_le] at h2
  refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
  · rw [Int.cast_neg]
    exact h2.1
  · exact_mod_cast (Int.floor_le _).trans h2.2

/-- A ball of radius `q * r` has at most a fixed multiple of the measure of a ball of radius `r`. -/
theorem pack_doubling {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] (q : ℝ) :
    ∃ M : ℕ, ∀ r : ℝ, 0 < r → μ (pack_ball 1 (q * r)) ≤ (M : ENNReal) * μ (pack_ball 1 r) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n → Fin n → ℤ), I = Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
      Finset.Icc (-⌈q * ((n : ℝ) + 1)⌉) ⌈q * ((n : ℝ) + 1)⌉ := ⟨_, rfl⟩
  refine ⟨I.card, fun r hr => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨f, hf⟩ : ∃ f : Matrix.orthogonalGroup (Fin n) ℝ → Fin n → Fin n → ℤ, f = fun Y i j =>
      ⌊(Y.1 i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * (((n : ℝ) + 1) / r)⌋ := ⟨_, rfl⟩
  have hcover : pack_ball 1 (q * r) ⊆
      ⋃ k ∈ I, (pack_ball (1 : Matrix.orthogonalGroup (Fin n) ℝ) (q * r) ∩ {Y | f Y = k}) := by
    intro Y hY
    refine Set.mem_iUnion₂.2 ⟨f Y, ?_, hY, rfl⟩
    rw [hI, hf]
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => pack_index Y hr hY i j
  have hpiece : ∀ k ∈ I, μ (pack_ball (1 : Matrix.orthogonalGroup (Fin n) ℝ) (q * r) ∩ {Y | f Y = k}) ≤
      μ (pack_ball 1 r) := by
    intro k _
    rcases (pack_ball (1 : Matrix.orthogonalGroup (Fin n) ℝ) (q * r) ∩ {Y | f Y = k}).eq_empty_or_nonempty
      with h | ⟨X, hX⟩
    · rw [h, measure_empty]
      exact bot_le
    have hsub : pack_ball (1 : Matrix.orthogonalGroup (Fin n) ℝ) (q * r) ∩ {Y | f Y = k} ⊆
        pack_ball X (r / ((n : ℝ) + 1)) := by
      intro Y hY i j
      have h : f Y = f X := Eq.trans hY.2 (Eq.symm hX.2)
      rw [hf] at h
      exact pack_piece X Y hr i j (congrFun (congrFun h i) j)
    refine (measure_mono hsub).trans ((pack_le μ X (div_pos hr hn)).trans_eq ?_)
    rw [mul_div_cancel₀ r hn.ne']
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hpiece).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- An open set that contains a compact set contains all balls of some fixed radius about its points. -/
theorem pack_radius {n : ℕ} {K U : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ K, pack_ball k r ⊆ U := by
  have := pack_compactSpace n
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix.orthogonalGroup (Fin n) ℝ → Fin n → Fin n → ℝ,
      φ = fun X i j => X.1 i j := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφ]
    exact continuous_pi fun i => continuous_pi fun j => continuous_subtype_val.matrix_elem i j
  have hC : IsClosed (φ '' Uᶜ) := (hU.isClosed_compl.isCompact.image hφc).isClosed
  have hsub : φ '' K ⊆ (φ '' Uᶜ)ᶜ := by
    rintro _ ⟨k, hk, rfl⟩ ⟨Y, hY, he⟩
    have h : Y = k := by
      apply Subtype.ext
      ext i j
      rw [hφ] at he
      exact congrFun (congrFun he i) j
    exact hY (h ▸ hKU hk)
  obtain ⟨δ, hδ0, hδ⟩ := (hK.image hφc).exists_thickening_subset_open hC.isOpen_compl hsub
  refine ⟨δ, hδ0, fun k hk Y hY => ?_⟩
  by_contra hYU
  refine hδ (Metric.mem_thickening_iff.2 ⟨φ k, ⟨k, hk, rfl⟩, ?_⟩) ⟨Y, hYU, rfl⟩
  refine (dist_pi_lt_iff hδ0).2 fun i => (dist_pi_lt_iff hδ0).2 fun j => ?_
  rw [Real.dist_eq, hφ]
  exact hY i j

/-- A largest set of points of `T` whose images are far apart. Every image of a point of `T` is close to the image
of one of them, and the balls about their images are disjoint. -/
theorem pack_maximal {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (T : Set (Matrix.orthogonalGroup (Fin n) ℝ))
    (g : Matrix.orthogonalGroup (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset (Matrix.orthogonalGroup (Fin n) ℝ), (∀ X ∈ F, X ∈ T) ∧
      (F : Set (Matrix.orthogonalGroup (Fin n) ℝ)).PairwiseDisjoint (fun X => pack_ball (g X) (r / 4)) ∧
      ∀ X ∈ T, ∃ X' ∈ F, ∀ i j, |(g X).1 i j - (g X').1 i j| < r / 2 := by
  classical
  obtain ⟨Sep, hSep⟩ : ∃ Sep : Finset (Matrix.orthogonalGroup (Fin n) ℝ) → Prop, Sep = fun F =>
      ∀ X ∈ F, ∀ X' ∈ F, X ≠ X' → ¬ ∀ i j, |(g X).1 i j - (g X').1 i j| < r / 2 := ⟨_, rfl⟩
  have hdisj : ∀ F, Sep F →
      (F : Set (Matrix.orthogonalGroup (Fin n) ℝ)).PairwiseDisjoint (fun X => pack_ball (g X) (r / 4)) := by
    intro F hF X hX X' hX' hne
    rw [hSep] at hF
    refine Set.disjoint_left.2 fun Y hY hY' => hF X hX X' hX' hne fun i j => ?_
    have a := hY i j
    have b := hY' i j
    rw [abs_lt] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : 0 < r / 4 / ((n : ℝ) + 1) := div_pos (by linarith) hn
  obtain ⟨c, hc⟩ : ∃ c : ENNReal, c = μ (pack_ball 1 (r / 4 / ((n : ℝ) + 1))) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ ((pack_isOpen _ _).measure_pos μ ⟨1, pack_center 1 hs⟩).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc0 ENNReal.one_ne_top
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {k | ∃ F : Finset (Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ X ∈ F, X ∈ T) ∧ Sep F ∧ F.card = k} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨N, fun k hk => ?_⟩
    rw [hS] at hk
    obtain ⟨F, _, hF, rfl⟩ := hk
    have h1 : (F.card : ENNReal) * c ≤ 1 := by
      have h2 : ∀ X ∈ F, c ≤ μ (pack_ball (g X) (r / 4)) := by
        intro X _
        have h3 := pack_ge μ (g X) hs
        rwa [mul_div_cancel₀ (r / 4) hn.ne', ← hc] at h3
      have h4 := Finset.sum_le_sum h2
      rw [Finset.sum_const, nsmul_eq_mul,
        ← measure_biUnion_finset (hdisj F hF) fun X _ => (pack_isOpen _ _).measurableSet] at h4
      exact h4.trans prob_le_one
    by_contra h
    have h5 : (N : ENNReal) * c ≤ (F.card : ENNReal) * c := by
      have h6 : (N : ENNReal) ≤ (F.card : ENNReal) := Nat.cast_le.2 (le_of_not_ge h)
      gcongr
    exact absurd (hN.trans_le (h5.trans h1)) (lt_irrefl _)
  have hne : S.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hS]
    refine ⟨∅, fun X hX => absurd hX (Finset.notMem_empty X), ?_, Finset.card_empty⟩
    rw [hSep]
    exact fun X hX => absurd hX (Finset.notMem_empty X)
  have hmem := Nat.sSup_mem hne hbdd
  have hmem' : sSup S ∈ {k | ∃ F : Finset (Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ X ∈ F, X ∈ T) ∧ Sep F ∧ F.card = k} := hS ▸ hmem
  obtain ⟨F, hFT, hF, hcard⟩ := hmem'
  refine ⟨F, hFT, hdisj F hF, fun X hX => ?_⟩
  by_contra h
  have h' : ∀ X' ∈ F, ¬ ∀ i j, |(g X).1 i j - (g X').1 i j| < r / 2 := fun X' hX' hcl => h ⟨X', hX', hcl⟩
  have hXF : X ∉ F := fun hm => h' X hm fun i j => by
    rw [sub_self, abs_zero]
    linarith
  have hmore : F.card + 1 ∈ S := by
    rw [hS]
    refine ⟨insert X F, fun a ha => ?_, ?_, Finset.card_insert_of_notMem hXF⟩
    · rcases Finset.mem_insert.1 ha with ha | ha
      · exact ha ▸ hX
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
