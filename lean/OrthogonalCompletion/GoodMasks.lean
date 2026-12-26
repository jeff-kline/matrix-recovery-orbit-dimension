module

public import OrthogonalCompletion.LocalUniqueness
public import OrthogonalCompletion.CosineMatrix
public import OrthogonalCompletion.GoodDet

/-!
# Most sets of positions have a good orthogonal matrix
-/

@[expose] public section

namespace OrthogonalCompletion

open Filter Topology

/-- The compression of the normal projection at `A` to the positions in `S` is not positive definite. -/
def good_bad {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (S : Finset (Fin p × Fin n)) : Prop :=
  ¬ ((normalProj A).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val).PosDef

/-- The positions of the rows `e 0, e 1, ...` among the positions of the whole matrix. -/
def good_emb {p n : ℕ} (e : Fin p ↪o Fin n) : Fin p × Fin n ↪ Fin n × Fin n :=
  ⟨fun a => (e a.1, a.2), fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)⟩

theorem good_rowMask_compl {p n : ℕ} (e : Fin p ↪o Fin n) (Ω : Finset (Fin n × Fin n)) :
    (rowMask e Ω)ᶜ = (Ωᶜ).preimage (good_emb e) (good_emb e).injective.injOn := by
  ext a
  simp only [Finset.mem_compl, Finset.mem_preimage, rowMask, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem good_split {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (ι : β ↪ α) (S T : Finset α)
    (h : S ∩ (Finset.univ.map ι)ᶜ = T) : (S.preimage ι ι.injective.injOn).map ι ∪ T = S := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_preimage.1 hb
    · rw [← h] at hx
      exact (Finset.mem_inter.1 hx).1
  · intro hx
    by_cases hr : x ∈ Finset.univ.map ι
    · obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 hr
      exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨b, Finset.mem_preimage.2 hx, rfl⟩)
    · refine Finset.mem_union_right _ ?_
      rw [← h]
      exact Finset.mem_inter.2 ⟨hx, Finset.mem_compl.2 hr⟩

theorem good_disjoint {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (ι : β ↪ α) (B : Finset β)
    (T : Finset α) (hT : T ⊆ (Finset.univ.map ι)ᶜ) : Disjoint (B.map ι) T := by
  refine Finset.disjoint_left.2 fun x hx hxT => Finset.mem_compl.1 (hT hxT) ?_
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 hx
  exact Finset.mem_map.2 ⟨b, Finset.mem_univ _, rfl⟩

theorem good_mem_iff {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (ι : β ↪ α) (B : Finset β)
    (T : Finset α) (hT : T ⊆ (Finset.univ.map ι)ᶜ) (b : β) : b ∈ B ↔ ι b ∈ B.map ι ∪ T := by
  constructor
  · intro hb
    exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨b, hb, rfl⟩)
  · intro hb
    rcases Finset.mem_union.1 hb with hb | hb
    · exact (Finset.mem_map' ι).1 hb
    · exact absurd (Finset.mem_map.2 ⟨b, Finset.mem_univ _, rfl⟩) (Finset.mem_compl.1 (hT hb))

theorem good_inter {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (ι : β ↪ α) (B : Finset β)
    (T : Finset α) (hT : T ⊆ (Finset.univ.map ι)ᶜ) : (B.map ι ∪ T) ∩ (Finset.univ.map ι)ᶜ = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 h1
      exact absurd (Finset.mem_map.2 ⟨b, Finset.mem_univ _, rfl⟩) (Finset.mem_compl.1 h2)
    · exact h1
  · intro hx
    exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx, hT hx⟩

/-- A bound that holds for the subsets of `β` of every size up to `k` also holds for the `k`-subsets of a larger
set `α`, for a property of their part in `β`. -/
theorem good_card_preimage {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (ι : β ↪ α)
    (F : Finset β → Prop) [DecidablePred F] (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ)
    (h : ∀ j ≤ k, (((Finset.powersetCard j (Finset.univ : Finset β)).filter F).card : ℝ) ≤
      ρ * ((Fintype.card β).choose j : ℝ)) :
    (((Finset.powersetCard k (Finset.univ : Finset α)).filter fun S =>
        F (S.preimage ι ι.injective.injOn)).card : ℝ) ≤ ρ * ((Fintype.card α).choose k : ℝ) := by
  have hmaps : ∀ s : Finset (Finset α), Set.MapsTo (fun S : Finset α => S ∩ (Finset.univ.map ι)ᶜ)
      (s : Set (Finset α)) (((Finset.univ.map ι)ᶜ).powerset : Set (Finset α)) :=
    fun _ _ _ => Finset.mem_coe.2 (Finset.mem_powerset.2 Finset.inter_subset_right)
  have hcho : (Fintype.card α).choose k = (Finset.powersetCard k (Finset.univ : Finset α)).card := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hcho, Finset.card_eq_sum_card_fiberwise (hmaps _),
    Finset.card_eq_sum_card_fiberwise (hmaps (Finset.powersetCard k (Finset.univ : Finset α))),
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have hT' : T ⊆ (Finset.univ.map ι)ᶜ := Finset.mem_powerset.1 hT
  by_cases hTk : T.card ≤ k
  · have h1 : (((Finset.powersetCard k (Finset.univ : Finset α)).filter fun S =>
          F (S.preimage ι ι.injective.injOn)).filter fun S => S ∩ (Finset.univ.map ι)ᶜ = T).card ≤
        ((Finset.powersetCard (k - T.card) (Finset.univ : Finset β)).filter F).card := by
      refine Finset.card_le_card_of_injOn (fun S => S.preimage ι ι.injective.injOn) (fun S hS => ?_)
        fun S₁ hS₁ S₂ hS₂ heq => ?_
      · obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hS)
        obtain ⟨hS3, hS4⟩ := Finset.mem_filter.1 hS1
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, hS4⟩)
        have hc := Finset.card_union_of_disjoint
          (good_disjoint ι (S.preimage ι ι.injective.injOn) T hT')
        rw [good_split ι S T hS2, Finset.card_map, (Finset.mem_powersetCard.1 hS3).2] at hc
        change (S.preimage ι ι.injective.injOn).card = k - T.card
        omega
      · have e1 := good_split ι S₁ T (Finset.mem_filter.1 (Finset.mem_coe.1 hS₁)).2
        have e2 := good_split ι S₂ T (Finset.mem_filter.1 (Finset.mem_coe.1 hS₂)).2
        change S₁.preimage ι ι.injective.injOn = S₂.preimage ι ι.injective.injOn at heq
        rw [heq] at e1
        exact e1.symm.trans e2
    have h2 : (Fintype.card β).choose (k - T.card) ≤ ((Finset.powersetCard k (Finset.univ : Finset α)).filter
        fun S => S ∩ (Finset.univ.map ι)ᶜ = T).card := by
      rw [← Finset.card_univ, ← Finset.card_powersetCard]
      refine Finset.card_le_card_of_injOn (fun B => B.map ι ∪ T) (fun B hB => ?_) fun B₁ _ B₂ _ heq => ?_
      · have hB' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hB)).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, good_inter ι B T hT'⟩)
        change (B.map ι ∪ T).card = k
        rw [Finset.card_union_of_disjoint (good_disjoint ι B T hT'), Finset.card_map, hB']
        omega
      · change B₁.map ι ∪ T = B₂.map ι ∪ T at heq
        ext b
        rw [good_mem_iff ι B₁ T hT', good_mem_iff ι B₂ T hT', heq]
    calc _ ≤ (((Finset.powersetCard (k - T.card) (Finset.univ : Finset β)).filter F).card : ℝ) := Nat.cast_le.2 h1
      _ ≤ ρ * ((Fintype.card β).choose (k - T.card) : ℝ) := h _ (Nat.sub_le _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hρ
  · have h0 : (((Finset.powersetCard k (Finset.univ : Finset α)).filter fun S =>
          F (S.preimage ι ι.injective.injOn)).filter fun S => S ∩ (Finset.univ.map ι)ᶜ = T) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun S hS hST => hTk ?_
      rw [← (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2, ← hST]
      exact Finset.card_le_card Finset.inter_subset_left
    rw [h0, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hρ (Nat.cast_nonneg _)

theorem good_inv_le {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : 1 / (n : ℝ) ≤ ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := by
  have hn : 1 ≤ n := hp.trans hpn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ((p * n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right n hpn
  have hpos : (0 : ℝ) < ((p * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp hn
  calc 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ (n : ℝ) ^ (2 * (-(1 / 5)) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = ((n * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := (cast_sq_rpow n _).symm
    _ ≤ ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)

open scoped Classical in
/-- The count of bad sets of missing positions, for a matrix with orthonormal rows and small entries. -/
theorem good_frame (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p n j : ℕ) (A : Matrix (Fin p) (Fin n) ℝ), A * A.transpose = 1 →
      (∀ i l, A i l ^ 2 ≤ 4 * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) →
      (∀ i l, |(A.transpose * A) i l - (if i = l then (p : ℝ) / n else 0)| ≤
        4 * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) →
      δ / 2 * ((p * n : ℕ) : ℝ) ≤ (p : ℝ) * (p + 1) / 2 - j →
      (((Finset.powersetCard j (Finset.univ : Finset (Fin p × Fin n))).filter (good_bad A)).card : ℝ) ≤
        B * ((p * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) * ((p * n).choose j : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := card_not_posDef_le (4 + 1) (δ / 2) (by positivity)
  refine ⟨B, hB0, fun p n j A hA hent hgram hj => ?_⟩
  have hr := normalProj_rank hA
  have hr' : 2 * ((normalProj A).rank : ℝ) = p * (p + 1) := by exact_mod_cast hr
  have hk : δ / 2 * ((p * n : ℕ) : ℝ) ≤ ((normalProj A).rank : ℝ) - (j : ℝ) := by linarith
  have hentry : ∀ a b : Fin p × Fin n,
      |normalProj A a b - (if a = b then ((normalProj A).rank : ℝ) / ((p * n : ℕ) : ℝ) else 0)| ≤
        (4 + 1) * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := fun a b =>
    normalProj_entry hr (good_inv_le a.1.pos (rows_le_cols hA)) hent hgram a b
  have hmain := hB (Fin p × Fin n) (normalProj A).rank j (normalProj A) (normalProj_isSymm A)
    (normalProj_isIdempotentElem hA) rfl (by rw [card_positions]; exact hentry) (by rw [card_positions]; exact hk)
  rw [card_positions] at hmain
  have e : (Finset.powersetCard j (Finset.univ : Finset (Fin p × Fin n))).filter (good_bad A) =
      (Finset.powersetCard j (Finset.univ : Finset (Fin p × Fin n))).filter fun S : Finset (Fin p × Fin n) =>
        ¬ ((normalProj A).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val).PosDef := by
    ext S
    simp only [Finset.mem_filter]
    rfl
  rw [e]
  exact hmain

theorem good_abs_mul_le {a b c : ℝ} (ha : a ^ 2 ≤ c) (hb : b ^ 2 ≤ c) : |a * b| ≤ c := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + b)]
  · nlinarith [sq_nonneg (a - b)]

/-- The Gram matrix of the cosine matrix with two rows deleted. -/
theorem good_cosine_gram {n : ℕ} (hn : 2 ≤ n) (e : Fin (n - 2) ↪o Fin n) (j l : Fin n) :
    |(((cosineMatrix n).submatrix e id).transpose * (cosineMatrix n).submatrix e id) j l -
      (if j = l then ((n - 2 : ℕ) : ℝ) / n else 0)| ≤ 4 / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n), s = Finset.univ.map e.toEmbedding := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, g = fun r => cosineMatrix n r j * cosineMatrix n r l := ⟨_, rfl⟩
  have h1 : (((cosineMatrix n).submatrix e id).transpose * (cosineMatrix n).submatrix e id) j l =
      ∑ r ∈ s, g r := by
    rw [hs, Finset.sum_map, hg]
    rfl
  have h2 : ∑ r, g r = (1 : Matrix (Fin n) (Fin n) ℝ) j l := by
    rw [← (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (cosineMatrix_mem n), hg]
    rfl
  have h3 := Finset.sum_add_sum_compl s g
  have hc : sᶜ.card = 2 := by
    rw [hs, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have h4 : |∑ r ∈ sᶜ, g r| ≤ 4 / n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul sᶜ (fun r => |g r|) (2 / (n : ℝ)) fun r _ => ?_).trans (le_of_eq ?_)
    · rw [hg]
      exact good_abs_mul_le (cosineMatrix_sq_le n r j) (cosineMatrix_sq_le n r l)
    · rw [hc, nsmul_eq_mul]
      push_cast
      ring
  have h5 : ((n - 2 : ℕ) : ℝ) / n = 1 - 2 / n := by
    rw [Nat.cast_sub hn, Nat.cast_two, sub_div, div_self hn0]
  have h6 : (4 : ℝ) / n = 2 / n + 2 / n := by ring
  have h7 : (0 : ℝ) ≤ 2 / n := by positivity
  rw [h1, h5]
  rw [h2] at h3
  rw [abs_le] at h4 ⊢
  by_cases hjl : j = l
  · have h8 : 0 ≤ ∑ r ∈ sᶜ, g r := by
      refine Finset.sum_nonneg fun r _ => ?_
      rw [hg, hjl]
      exact mul_self_nonneg _
    rw [if_pos_eq hjl]
    rw [hjl, Matrix.one_apply_eq] at h3
    constructor <;> linarith [h4.1, h4.2]
  · rw [if_neg_eq hjl]
    rw [Matrix.one_apply_ne hjl] at h3
    constructor <;> linarith [h4.1, h4.2]

theorem good_small_entry {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) {a : ℝ} (ha : a ≤ 4 / n) :
    a ≤ 4 * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := by
  have h := good_inv_le hp hpn
  have h4 : (4 : ℝ) / n = 4 * (1 / n) := by ring
  linarith

theorem good_power_bound {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ 2 * (((n - 2) * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) ≤
      (2 : ℝ) ^ (11 / 5 : ℝ) * (n : ℝ) ^ (-(12 / 5) : ℝ) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN : (n : ℝ) ^ 2 / 2 ≤ (((n - 2) * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]
    nlinarith
  have h1 : (((n - 2) * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) ≤ ((n : ℝ) ^ 2 / 2) ^ (-(11 / 5) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hN (by norm_num)
  have h2 : ((n : ℝ) ^ 2 / 2) ^ (-(11 / 5) : ℝ) = (2 : ℝ) ^ (11 / 5 : ℝ) * (n : ℝ) ^ (2 * (-(11 / 5)) : ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm, Real.rpow_mul hn0.le, Real.rpow_two]
  have h3 : (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * (-(11 / 5)) : ℝ) = (n : ℝ) ^ (-(12 / 5) : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hn0]
    norm_num
  calc (n : ℝ) ^ 2 * (((n - 2) * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ)
      ≤ (n : ℝ) ^ 2 * ((2 : ℝ) ^ (11 / 5 : ℝ) * (n : ℝ) ^ (2 * (-(11 / 5)) : ℝ)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
    _ = (2 : ℝ) ^ (11 / 5 : ℝ) * (n : ℝ) ^ (-(12 / 5) : ℝ) := by rw [mul_left_comm, h3]

theorem good_card_maps (n : ℕ) (hn : 2 ≤ n) : Fintype.card (Fin (n - 2) ↪o Fin n) ≤ n ^ 2 := by
  have h : (Finset.univ : Finset (Fin (n - 2) ↪o Fin n)).card ≤
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_le_card_of_injOn (fun e => (Finset.univ.map e.toEmbedding)ᶜ) (fun e _ => ?_)
      fun e₁ _ e₂ _ heq => ?_
    · refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩)
      rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    · have h' : Finset.univ.map e₁.toEmbedding = Finset.univ.map e₂.toEmbedding := compl_injective heq
      have hc : (Finset.univ.map e₁.toEmbedding).card = n - 2 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have u1 := Finset.orderEmbOfFin_unique' hc (f := e₁)
        fun x => Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
      have u2 := Finset.orderEmbOfFin_unique' hc (f := e₂)
        fun x => h' ▸ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
      exact u1.trans u2.symm
  rw [Finset.card_univ, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (Nat.choose_le_pow n 2)

/-- If slightly more than half of the entries are revealed at random positions, then with probability tending to one
some orthogonal matrix is good for these positions. -/
theorem most_masks_good (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (n : ℝ) * (n - 1) / 2 + δ * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ ∃ W ∈ Matrix.orthogonalGroup (Fin n) ℝ, Good Ω W) ≤ ε := by
  classical
  obtain ⟨B, hB0, hB⟩ := good_frame δ hδ
  have hlim : Tendsto (fun n : ℕ => B * (1 + (2 : ℝ) ^ (11 / 5 : ℝ)) * (n : ℝ) ^ (-(12 / 5) : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 12 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (B * (1 + (2 : ℝ) ^ (11 / 5 : ℝ)))
    rw [mul_zero] at h
    exact h
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max n₁ (max 4 ⌈4 / δ⌉₊), fun n m hn hm => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnδ : 4 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  rcases lt_or_ge (n * n) m with hlt | hle
  · unfold maskProbability
    rw [Finset.card_powersetCard, Finset.card_univ, card_positions, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      div_zero]
    exact hε.le
  refine le_trans ?_ (h1 n ((le_max_left _ _).trans hn))
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hδn : 4 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).1 hnδ
  have hsq : 4 * (n : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hδn hn0.le
    linarith [show (n : ℝ) * δ * n = δ * (n : ℝ) ^ 2 by ring]
  obtain ⟨k, hkdef⟩ : ∃ k, k = n * n - m := ⟨_, rfl⟩
  have hk : (k : ℝ) = (n : ℝ) * n - m := by
    rw [hkdef, Nat.cast_sub hle, Nat.cast_mul]
  have hW : cosineMatrix n * (cosineMatrix n).transpose = 1 := cosineMatrix_mul_transpose n
  have h0 : (((Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter
        (good_bad (cosineMatrix n))).card : ℝ) ≤
      B * ((n * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) * ((n * n).choose k : ℝ) := by
    refine hB n n k (cosineMatrix n) hW (fun i l => ?_) (fun i l => ?_) ?_
    · refine good_small_entry (by omega) le_rfl ((cosineMatrix_sq_le n i l).trans ?_)
      exact div_le_div_of_nonneg_right (by norm_num) hn0.le
    · rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (cosineMatrix_mem n), Matrix.one_apply,
        div_self hn0.ne', sub_self, abs_zero]
      positivity
    · have hδ2 : 0 ≤ δ * (n : ℝ) ^ 2 := by positivity
      rw [Nat.cast_mul]
      nlinarith
  have he : ∀ e : Fin (n - 2) ↪o Fin n, (((Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter
        fun S => good_bad ((cosineMatrix n).submatrix e id)
          (S.preimage (good_emb e) (good_emb e).injective.injOn)).card : ℝ) ≤
      B * (((n - 2) * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) * ((n * n).choose k : ℝ) := by
    intro e
    have hp : 1 ≤ n - 2 := by omega
    have h := good_card_preimage (good_emb e) (good_bad ((cosineMatrix n).submatrix e id))
      (B * (((n - 2) * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ)) (mul_nonneg hB0 (by positivity)) k (fun j hj => by
        rw [card_positions]
        refine hB (n - 2) n j _ (good_rows_orthonormal hW e) (fun i l => ?_) (fun i l => ?_) ?_
        · refine good_small_entry hp (Nat.sub_le _ _) ((cosineMatrix_sq_le n (e i) l).trans ?_)
          exact div_le_div_of_nonneg_right (by norm_num) hn0.le
        · exact good_small_entry hp (Nat.sub_le _ _) (good_cosine_gram (by omega) e i l)
        · have hj' : (j : ℝ) ≤ k := Nat.cast_le.2 hj
          have hδ2 : 0 ≤ δ * (n : ℝ) := by positivity
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]
          nlinarith)
    rwa [card_positions] at h
  refine maskProbability_le hle _ (fun S => good_bad (cosineMatrix n) S ∨ ∃ e : Fin (n - 2) ↪o Fin n,
    good_bad ((cosineMatrix n).submatrix e id) (S.preimage (good_emb e) (good_emb e).injective.injOn))
    (fun Ω hΩ => ?_) ?_
  · by_contra h
    rw [not_or, not_exists] at h
    refine hΩ ⟨cosineMatrix n, cosineMatrix_mem n, not_not.1 h.1, fun e => ?_⟩
    unfold Regular
    rw [good_rowMask_compl]
    exact not_not.1 (h.2 e)
  rw [← hkdef, ← Nat.choose_symm hle, ← hkdef]
  have hsub : ((Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
        good_bad (cosineMatrix n) S ∨ ∃ e : Fin (n - 2) ↪o Fin n,
          good_bad ((cosineMatrix n).submatrix e id) (S.preimage (good_emb e) (good_emb e).injective.injOn)) ⊆
      (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter (good_bad (cosineMatrix n)) ∪
        (Finset.univ : Finset (Fin (n - 2) ↪o Fin n)).biUnion fun e =>
          (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
            good_bad ((cosineMatrix n).submatrix e id)
              (S.preimage (good_emb e) (good_emb e).injective.injOn) := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
    rcases hS2 with h | ⟨e, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨hS1, h⟩⟩)
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  refine (Nat.cast_le.2 hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_sum]
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (n - 2) ↪o Fin n)) _ _ fun e _ => he e
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  have hmaps : (Fintype.card (Fin (n - 2) ↪o Fin n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast good_card_maps n (by omega)
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hmaps
    (mul_nonneg (mul_nonneg hB0 (by positivity)) (Nat.cast_nonneg _)))
  have ha : ((n * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) ≤ (n : ℝ) ^ (-(12 / 5) : ℝ) := by
    rw [cast_sq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hb := good_power_bound hn4
  have hC : (0 : ℝ) ≤ ((n * n).choose k : ℝ) := Nat.cast_nonneg _
  have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hB0) hC
  have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hB0) hC
  refine (add_le_add (h0.trans t1) hsum').trans ?_
  have e : ∀ x y z w : ℝ, x * w + z * (B * y * w) = x * w + B * (z * y) * w := fun x y z w => by ring
  rw [e]
  refine (add_le_add le_rfl t2).trans (le_of_eq ?_)
  ring

end OrthogonalCompletion

end
