module

public import OrthogonalCompletion.RowBlocks
public import OrthogonalCompletion.GenericRank
public import OrthogonalCompletion.GoodMasks

/-!
# The revealed entries outside two rows determine the tangent directions there

This is the case of two deleted rows of the lemma "Local uniqueness" of the paper: for most sets of positions, a tangent
direction that vanishes at the revealed positions outside two given rows vanishes everywhere outside these rows.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- A direction in which `X` can move with its singular values fixed, and which is zero at the revealed positions
outside the rows `i` and `j`, is zero at all positions outside these rows. -/
def RowRigid {n : ℕ} (Ω : Finset (Fin n × Fin n)) (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ M ∈ LinearMap.range (tangentMap X), (∀ a ∈ Ω, a.1 ≠ i → a.1 ≠ j → M a.1 a.2 = 0) →
    ∀ a b, a ≠ i → a ≠ j → M a b = 0

theorem rig_range {n : ℕ} {i j : Fin n} (hij : i ≠ j) (e : Fin (n - 2) ↪o Fin n) (hi : ∀ a, e a ≠ i)
    (hj : ∀ a, e a ≠ j) (r : Fin n) (hri : r ≠ i) (hrj : r ≠ j) : ∃ a, e a = r := by
  by_contra h
  rw [not_exists] at h
  have h1 : r ∉ Finset.univ.map e.toEmbedding := fun h' => by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h'
    exact h a ha
  have h2 : j ∉ insert r (Finset.univ.map e.toEmbedding) := fun h' => by
    rcases Finset.mem_insert.1 h' with h' | h'
    · exact hrj h'.symm
    · obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h'
      exact hj a ha
  have h3 : i ∉ insert j (insert r (Finset.univ.map e.toEmbedding)) := fun h' => by
    rcases Finset.mem_insert.1 h' with h' | h'
    · exact hij h'
    rcases Finset.mem_insert.1 h' with h' | h'
    · exact hri h'.symm
    · obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h'
      exact hi a ha
  have hc := Finset.card_le_univ (insert i (insert j (insert r (Finset.univ.map e.toEmbedding))))
  rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  omega

/-- The revealed entries outside the rows `i` and `j` are rigid if and only if they have the same rank as all entries
outside these rows. -/
theorem rig_iff_rank {n : ℕ} (Ω : Finset (Fin n × Fin n)) (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    RowRigid Ω i j X ↔ revealedRank (Ω.filter fun a => a.1 ≠ i ∧ a.1 ≠ j) X =
      revealedRank (Finset.univ.filter fun a : Fin n × Fin n => a.1 ≠ i ∧ a.1 ≠ j) X := by
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω', Ω' = Ω.filter fun a => a.1 ≠ i ∧ a.1 ≠ j := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Finset.univ.filter fun a : Fin n × Fin n => a.1 ≠ i ∧ a.1 ≠ j := ⟨_, rfl⟩
  rw [← hΩ', ← hΛ]
  have hΩm : ∀ a, a ∈ Ω' ↔ a ∈ Ω ∧ a.1 ≠ i ∧ a.1 ≠ j := fun a => by rw [hΩ', Finset.mem_filter]
  have hΛm : ∀ a, a ∈ Λ ↔ a.1 ≠ i ∧ a.1 ≠ j := fun a => by
    rw [hΛ, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hsub : ∀ a ∈ Ω', a ∈ Λ := fun a ha => (hΛm a).2 ((hΩm a).1 ha).2
  let W := (LinearMap.range (tangentMap X)).map (entriesMap n)
  let ρ : (Λ → ℝ) →ₗ[ℝ] (Ω' → ℝ) := LinearMap.funLeft ℝ ℝ fun a : Ω' => (⟨a.1, hsub a.1 a.2⟩ : Λ)
  let WΛ := W.map (LinearMap.funLeft ℝ ℝ (Subtype.val : Λ → Fin n × Fin n))
  have hρ : W.map (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω' → Fin n × Fin n)) = WΛ.map ρ := by
    have hcomp : LinearMap.funLeft ℝ ℝ (Subtype.val : Ω' → Fin n × Fin n) =
        ρ ∘ₗ LinearMap.funLeft ℝ ℝ (Subtype.val : Λ → Fin n × Fin n) := rfl
    rw [hcomp]
    exact Submodule.map_comp _ _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker (ρ.domRestrict WΛ)
  rw [LinearMap.range_domRestrict, ← hρ] at hrn
  have hrn' : revealedRank Ω' X + Module.finrank ℝ (LinearMap.ker (ρ.domRestrict WΛ)) = revealedRank Λ X := hrn
  have hker : Module.finrank ℝ (LinearMap.ker (ρ.domRestrict WΛ)) = 0 ↔ RowRigid Ω i j X := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
    constructor
    · intro h M hM h0 a b ha hb
      have h1 := h ⟨_, ⟨entriesMap n M, ⟨M, hM, rfl⟩, rfl⟩⟩ (funext fun a => by
        obtain ⟨h1, h2, h3⟩ := (hΩm a.1).1 a.2
        exact h0 a.1 h1 h2 h3)
      have hab : (a, b) ∈ Λ := (hΛm (a, b)).2 ⟨ha, hb⟩
      exact congrFun (congrArg Subtype.val h1) ⟨(a, b), hab⟩
    · rintro h ⟨_, _, ⟨M, hM, rfl⟩, rfl⟩ h0
      refine Subtype.ext (funext fun a => ?_)
      obtain ⟨h2, h3⟩ := (hΛm a.1).1 a.2
      exact h M hM (fun a haΩ ha1 ha2 => congrFun h0 ⟨a, (hΩm a).2 ⟨haΩ, ha1, ha2⟩⟩) a.1.1 a.1.2 h2 h3
  constructor
  · intro h
    have h0 := hker.2 h
    omega
  · intro h
    exact hker.1 (by omega)

/-- If the revealed entries outside two rows are rigid near one point, then they are rigid almost everywhere. -/
theorem rig_ae {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j : Fin n)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : ∃ z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ᶠ z in 𝓝 z₀, RowRigid Ω i j (svdMatrix s z.1 z.2)) :
    ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2) := by
  obtain ⟨r₁, _, hae₁⟩ := exists_generic_rank s (Ω.filter fun a => a.1 ≠ i ∧ a.1 ≠ j) μ
  obtain ⟨r₂, _, hae₂⟩ := exists_generic_rank s
    (Finset.univ.filter fun a : Fin n × Fin n => a.1 ≠ i ∧ a.1 ≠ j) μ
  obtain ⟨z₀, hz₀⟩ := h
  obtain ⟨B, hB, hBo, hzB⟩ := eventually_nhds_iff.1 hz₀
  have hpos : (μ.prod μ) B ≠ 0 := (hBo.measure_pos (μ.prod μ) ⟨z₀, hzB⟩).ne'
  have heq : r₁ = r₂ := by
    by_contra hne
    refine hpos (measure_mono_null (fun z hz => ?_) (ae_iff.1 (hae₁.and hae₂)))
    intro h'
    exact hne (h'.1.symm.trans (((rig_iff_rank _ _ _ _).1 (hB z hz)).trans h'.2))
  filter_upwards [hae₁, hae₂] with z h1 h2
  exact (rig_iff_rank _ _ _ _).2 (h1.trans (heq.trans h2.symm))

/-- If the missing entries outside the rows `i` and `j` can be prescribed by the blocks of an assignment, then there
are matrices `U` and `V` near which the revealed entries are rigid. -/
theorem exists_rowRigid {n K : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) {i j : Fin n} (hij : i ≠ j) {η : ℝ}
    {u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {v : Matrix (Fin n) (Fin (n - 2)) ℝ} {f : Fin (n - 2) → Fin K}
    (hF : ColoredFrame η u v f) {g : Fin K → ℕ} {ι : Fin (n - 2) → Fin n} {r₁ r₂ : ℕ → Fin n}
    (hA : Assignment s f g ι r₁ r₂) (e : Fin (n - 2) ↪o Fin n) (hi : ∀ a, e a ≠ i) (hj : ∀ a, e a ≠ j)
    (hS : Prescribable u v f g (Finset.univ.filter fun a => (e a.1, a.2) ∉ Ω)) :
    ∃ z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ᶠ z in 𝓝 z₀, RowRigid Ω i j (svdMatrix s z.1 z.2) := by
  classical
  by_cases hne : ∃ x, g (f x) ≠ 0
  swap
  · refine ⟨(1, 1), Filter.Eventually.of_forall fun z M _ hM a b ha hb => ?_⟩
    obtain ⟨a', rfl⟩ := rig_range hij e hi hj a ha hb
    refine hM (e a', b) ?_ ha hb
    by_contra hΩ
    obtain ⟨τ, hτ, h⟩ := hS fun _ => 1
    have h0 : τ = 0 := by
      ext x x'
      by_contra hz
      exact hne ⟨x, (hτ.1 x x' hz).2⟩
    have h1 := h (a', b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hΩ⟩)
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨U₀, V₀, γ, hγ, hN⟩ := rig_witness s hij hF hA e hi hj hne
  obtain ⟨S, hSdef⟩ : ∃ S, S = Finset.univ.filter fun a : Fin (n - 2) × Fin n => (e a.1, a.2) ∉ Ω := ⟨_, rfl⟩
  rw [← hSdef] at hS
  choose τ hτ hτS using fun a₀ : S => hS fun a => if a = a₀ then 1 else 0
  let N : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → S → Matrix (Fin n) (Fin n) ℝ :=
    fun z a₀ => (z.1 : Matrix (Fin n) (Fin n) ℝ) *
      witS s i j (rigE f g ι * τ a₀ * (rigE f g ι).transpose) z.1 * (z.2 : Matrix (Fin n) (Fin n) ℝ).transpose
  let D : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → Matrix S S ℝ :=
    fun z => Matrix.of fun a₀ a => N z a₀ (e a.1.1) a.1.2
  have hDc : Continuous D := by
    refine continuous_matrix fun a₀ a => ?_
    have hU : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        (z.1 : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val.comp continuous_fst
    have hV : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        (z.2 : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val.comp continuous_snd
    have hP := witP_continuous s (fun k => hU.matrix_elem i k) fun k => hU.matrix_elem j k
    exact ((hU.matrix_mul ((hP.matrix_mul continuous_const).matrix_mul hP)).matrix_mul
      hV.matrix_transpose).matrix_elem _ _
  have hD0 : (D (U₀, V₀)).det ≠ 0 := by
    have h : D (U₀, V₀) = γ • 1 := by
      ext a₀ a
      refine (hN _ (hτ a₀) a.1.1 a.1.2).trans ?_
      rw [hτS a₀ a.1 a.2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rcases eq_or_ne a₀ a with rfl | h
      · simp
      · have h' : a.1 ≠ a₀.1 := fun h' => h (Subtype.ext h'.symm)
        simp [h, h']
    rw [h, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hγ
  refine ⟨(U₀, V₀), (hDc.matrix_det.continuousAt.eventually_ne hD0).mono fun z hz M hM hMΩ a b ha hb => ?_⟩
  have hker : (D z).mulVec (fun a : S => M (e a.1.1) a.1.2) = 0 := by
    funext a₀
    change ∑ a : S, N z a₀ (e a.1.1) a.1.2 * M (e a.1.1) a.1.2 = 0
    have hsym := rig_symm hA (hτ a₀)
    have hs2 := witS_symm s i j _ (z.1 : Matrix (Fin n) (Fin n) ℝ) hsym.1 hsym.2
    have h0 := wit_normal s z.1 z.2 _ hs2.1 hs2.2 hM
    rw [← Fintype.sum_prod_type'] at h0
    rw [← h0]
    refine Fintype.sum_of_injective (fun a : S => (e a.1.1, a.1.2)) (fun a a' h => ?_) _ _ (fun p hp => ?_)
      fun a => mul_comm _ _
    · exact Subtype.ext (Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :))
    · obtain ⟨r, b'⟩ := p
      have hrows := witS_rows s i j (rigE f g ι * τ a₀ * (rigE f g ι).transpose)
        (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ).transpose b'
      change M r b' * N z a₀ r b' = 0
      by_cases h1 : r = i
      · rw [h1]
        exact mul_eq_zero_of_right _ hrows.1
      by_cases h2 : r = j
      · rw [h2]
        exact mul_eq_zero_of_right _ hrows.2
      obtain ⟨a', rfl⟩ := rig_range hij e hi hj r h1 h2
      have hin : (e a', b') ∈ Ω := by
        by_contra h
        have hmem : (a', b') ∈ S := by
          rw [hSdef]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        exact hp ⟨⟨(a', b'), hmem⟩, rfl⟩
      exact mul_eq_zero_of_left (hMΩ _ hin h1 h2) _
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hz hker
  obtain ⟨a', rfl⟩ := rig_range hij e hi hj a ha hb
  by_cases hΩ : (e a', b) ∈ Ω
  · exact hMΩ _ hΩ ha hb
  · have hmem : (a', b) ∈ S := by
      rw [hSdef]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hΩ⟩
    exact congrFun hzero ⟨(a', b), hmem⟩

/-- For most sets of `m` positions the revealed entries outside any two rows are rigid at almost every matrix. -/
theorem most_masks_rowRigid (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (exactCount s : ℝ) + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        maskProbability n n m (fun Ω => ¬ ∀ i j, i ≠ j →
          ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2)) ≤ ε := by
  classical
  obtain ⟨K, hK, n₁, h₁⟩ := exists_assignment (δ / 2) (half_pos hδ)
  obtain ⟨n₂, h₂⟩ := exists_coloredFrame K hK
  obtain ⟨B, hB0, n₃, h₃⟩ := card_not_prescribable_le K hK (δ / 2) (half_pos hδ)
  have hlim : Filter.Tendsto (fun n : ℕ => B * (n : ℝ) ^ (-(12 / 5) : ℝ)) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 12 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
    rw [mul_zero] at h
    exact h
  obtain ⟨n₄, h₄⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max 2 (max n₁ (max n₂ (max n₃ n₄))), fun n m hn s hs hm μ _ _ => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn2, hn₁, hn₂, hn₃, hn₄⟩ := hn
  rcases lt_or_ge (n * n) m with hlt | hle
  · unfold maskProbability
    rw [Finset.card_powersetCard, Finset.card_univ, card_positions, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      div_zero]
    exact hε.le
  refine le_trans ?_ (h₄ n hn₄)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨u, v, f, hF⟩ := h₂ n hn₂
  obtain ⟨g, ι, r₁, r₂, hA, hdim⟩ := h₁ n hn₁ f hF.size s hs
  obtain ⟨k, hkdef⟩ : ∃ k, k = n * n - m := ⟨_, rfl⟩
  have hk : (k : ℝ) = (n : ℝ) * n - m := by
    rw [hkdef, Nat.cast_sub hle, Nat.cast_mul]
  have he : ∀ e : Fin (n - 2) ↪o Fin n, (((Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter
        fun S => ¬ Prescribable u v f g (S.preimage (good_emb e) (good_emb e).injective.injOn)).card : ℝ) ≤
      B * (n : ℝ) ^ (-(22 / 5) : ℝ) * ((n * n).choose k : ℝ) := by
    intro e
    have h := good_card_preimage (good_emb e) (fun S => ¬ Prescribable u v f g S)
      (B * (n : ℝ) ^ (-(22 / 5) : ℝ)) (mul_nonneg hB0 (Real.rpow_nonneg hn0.le _)) k (fun j hj => by
        rw [card_positions]
        refine h₃ n hn₃ u v f hF g j ?_
        have hj' : (j : ℝ) ≤ k := Nat.cast_le.2 hj
        nlinarith)
    rwa [card_positions] at h
  refine maskProbability_le hle _ (fun S => ∃ e : Fin (n - 2) ↪o Fin n,
    ¬ Prescribable u v f g (S.preimage (good_emb e) (good_emb e).injective.injOn)) (fun Ω hΩ => ?_) ?_
  · by_contra h
    rw [not_exists] at h
    refine hΩ fun i j hij => rig_ae s Ω i j μ ?_
    have hcard : (({i, j} : Finset (Fin n))ᶜ).card = n - 2 := by
      rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
    have hmem : ∀ a, (({i, j} : Finset (Fin n))ᶜ).orderEmbOfFin hcard a ∈ ({i, j} : Finset (Fin n))ᶜ :=
      Finset.orderEmbOfFin_mem _ hcard
    generalize (({i, j} : Finset (Fin n))ᶜ).orderEmbOfFin hcard = e at hmem
    have hp := not_not.1 (h e)
    have hset : (Ωᶜ).preimage (good_emb e) (good_emb e).injective.injOn =
        Finset.univ.filter fun a : Fin (n - 2) × Fin n => (e a.1, a.2) ∉ Ω := by
      ext a
      simp only [Finset.mem_preimage, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hset] at hp
    refine exists_rowRigid s Ω hij hF hA e (fun a h' => ?_) (fun a h' => ?_) hp
    · exact Finset.mem_compl.1 (hmem a) (by rw [h']; exact Finset.mem_insert_self _ _)
    · exact Finset.mem_compl.1 (hmem a) (by
        rw [h']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [← hkdef, ← Nat.choose_symm hle, ← hkdef]
  have hsub : ((Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
        ∃ e : Fin (n - 2) ↪o Fin n,
          ¬ Prescribable u v f g (S.preimage (good_emb e) (good_emb e).injective.injOn)) ⊆
      (Finset.univ : Finset (Fin (n - 2) ↪o Fin n)).biUnion fun e =>
        (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
          ¬ Prescribable u v f g (S.preimage (good_emb e) (good_emb e).injective.injOn) := by
    intro S hS
    obtain ⟨hS1, e, hS2⟩ := Finset.mem_filter.1 hS
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨hS1, hS2⟩⟩
  refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (n - 2) ↪o Fin n)) _ _ fun e _ => he e
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  have hmaps : (Fintype.card (Fin (n - 2) ↪o Fin n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast good_card_maps n hn2
  refine (hsum.trans (mul_le_mul_of_nonneg_right hmaps (mul_nonneg (mul_nonneg hB0
    (Real.rpow_nonneg hn0.le _)) (Nat.cast_nonneg _)))).trans (le_of_eq ?_)
  have hp : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(22 / 5) : ℝ) = (n : ℝ) ^ (-(12 / 5) : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]
    norm_num
  rw [← hp]
  ring1

end OrthogonalCompletion

end
