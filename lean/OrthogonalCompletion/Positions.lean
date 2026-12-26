module

public import OrthogonalCompletion.Good

/-!
# Every missing position is linked, with high probability

If at least half of the positions are revealed, uniformly at random, then with probability tending to one each
missing position `(i, l)` has a row `j ≠ i` such that `(j, l)`, `(i, j)` and `(j, j)` are revealed. For a fixed
position the sets of three positions that belong to different `j` are disjoint. So the probability that all of them
have a missing position is at most `(n ^ 2 + 1) (7 / 8) ^ (n - 1)`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- If a family of sets is closed under adding the elements of `t`, and `t` has at most three elements, then at most
`7 / 8` of the sets do not contain `t`. -/
theorem card_avoid_step {α : Type} [DecidableEq α] (t : Finset α) (ht : t.card ≤ 3) (F : Finset (Finset α))
    (hF : ∀ S ∈ F, S ∪ t ∈ F) : 8 * (F.filter fun S => ¬ t ⊆ S).card ≤ 7 * F.card := by
  have h1 : F.card ≤ 8 * (F.filter fun S => t ⊆ S).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun S => S ∪ t)
      (fun S hS => Finset.mem_filter.2 ⟨hF S hS, Finset.subset_union_right⟩) 8 fun T _ => ?_
    have hinj : Set.InjOn (fun S => S ∩ t) ((F.filter fun S => S ∪ t = T : Finset (Finset α)) : Set (Finset α)) := by
      intro A hA B hB hAB
      have e1 : A ∪ t = B ∪ t :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).2.symm
      have e2 : A ∩ t = B ∩ t := hAB
      ext x
      have f1 := Finset.ext_iff.1 e1 x
      have f2 := Finset.ext_iff.1 e2 x
      simp only [Finset.mem_union, Finset.mem_inter] at f1 f2
      tauto
    calc (F.filter fun S => S ∪ t = T).card ≤ t.powerset.card :=
          Finset.card_le_card_of_injOn (fun S => S ∩ t)
            (fun S _ => Finset.mem_coe.2 (Finset.mem_powerset.2 Finset.inter_subset_right)) hinj
      _ = 2 ^ t.card := Finset.card_powerset t
      _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ht
      _ = 8 := by norm_num
  have h2 := Finset.card_filter_add_card_filter_not (s := F) fun S => t ⊆ S
  omega

/-- The number of sets that contain none of the sets `t a`, which are disjoint and have at most three elements. -/
theorem card_avoid_le {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι] (t : ι → Finset α) (I : Finset ι)
    (hcard : ∀ a ∈ I, (t a).card ≤ 3) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (t a) (t b)) :
    8 ^ I.card * ((Finset.univ : Finset (Finset α)).filter fun S => ∀ a ∈ I, ¬ t a ⊆ S).card ≤
      7 ^ I.card * 2 ^ Fintype.card α := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, pow_zero, one_mul, one_mul, ← Fintype.card_finset, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  | insert a s ha ih =>
    have ih' := ih (fun b hb => hcard b (Finset.mem_insert_of_mem hb))
      fun b hb c hc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    obtain ⟨F, hF⟩ : ∃ F : Finset (Finset α),
        F = (Finset.univ : Finset (Finset α)).filter fun S => ∀ b ∈ s, ¬ t b ⊆ S := ⟨_, rfl⟩
    have hsplit : ((Finset.univ : Finset (Finset α)).filter fun S => ∀ b ∈ insert a s, ¬ t b ⊆ S) =
        F.filter fun S => ¬ t a ⊆ S := by
      ext S
      rw [hF, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.forall_mem_insert]
      tauto
    have hstep := card_avoid_step (t a) (hcard a (Finset.mem_insert_self a s)) F fun S hS => by
      rw [hF, Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ _, fun b hb hsub => hS.2 b hb fun x hx => ?_⟩
      have hab : b ≠ a := fun h => ha (h ▸ hb)
      have hd := Finset.disjoint_left.1
        (hdisj b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a s) hab) hx
      exact (Finset.mem_union.1 (hsub hx)).resolve_right hd
    rw [← hF] at ih'
    rw [hsplit, Finset.card_insert_of_notMem ha, pow_succ, pow_succ]
    calc 8 ^ s.card * 8 * (F.filter fun S => ¬ t a ⊆ S).card =
          8 ^ s.card * (8 * (F.filter fun S => ¬ t a ⊆ S).card) := mul_assoc _ _ _
      _ ≤ 8 ^ s.card * (7 * F.card) := Nat.mul_le_mul_left _ hstep
      _ = 7 * (8 ^ s.card * F.card) := by ring
      _ ≤ 7 * (7 ^ s.card * 2 ^ Fintype.card α) := Nat.mul_le_mul_left _ ih'
      _ = 7 ^ s.card * 7 * 2 ^ Fintype.card α := by ring

/-- The same bound for any property that keeps a set from containing one of the `t a`. -/
theorem card_avoid_of_imp {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι] (t : ι → Finset α) (I : Finset ι)
    (hcard : ∀ a ∈ I, (t a).card ≤ 3) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (t a) (t b))
    (bad : Finset α → Prop) [DecidablePred bad] (hbad : ∀ S, bad S → ∀ a ∈ I, ¬ t a ⊆ S) :
    8 ^ I.card * ((Finset.univ : Finset (Finset α)).filter bad).card ≤ 7 ^ I.card * 2 ^ Fintype.card α := by
  refine (Nat.mul_le_mul_left _ (Finset.card_le_card fun S hS => ?_)).trans (card_avoid_le t I hcard hdisj)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad S (Finset.mem_filter.1 hS).2⟩

/-- A property that passes from a set to its subsets is less likely for larger random sets. -/
theorem density_mono {α : Type} [Fintype α] [DecidableEq α] (bad : Finset α → Prop) [DecidablePred bad]
    (hbad : ∀ S T, S ⊆ T → bad T → bad S) {r m : ℕ} (hrm : r ≤ m) :
    (((Finset.powersetCard m (Finset.univ : Finset α)).filter bad).card : ℝ) / ((Fintype.card α).choose m : ℝ) ≤
      (((Finset.powersetCard r (Finset.univ : Finset α)).filter bad).card : ℝ) /
        ((Fintype.card α).choose r : ℝ) := by
  induction m, hrm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine le_trans ?_ ih
    have h := Finset.local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℝ) (r := m + 1)
      (𝒜 := (Finset.powersetCard (m + 1) (Finset.univ : Finset α)).filter bad) (Nat.succ_ne_zero m)
      fun S hS => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hS)).1).2
    rw [Nat.add_sub_cancel] at h
    refine h.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun S hS => ?_))
      (Nat.cast_nonneg _))
    obtain ⟨T, hT, a, ha, rfl⟩ := Finset.mem_shadow_iff.1 hS
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
      hbad _ _ (Finset.erase_subset a T) hT2⟩
    rw [Finset.card_erase_of_mem ha, (Finset.mem_powersetCard.1 hT1).2, Nat.add_sub_cancel]

/-- A bound for the number of all sets with a property gives a bound for random sets of half the size. -/
theorem density_middle_le {α : Type} [Fintype α] [DecidableEq α] (bad : Finset α → Prop) [DecidablePred bad] {x : ℝ}
    (h : (((Finset.univ : Finset (Finset α)).filter bad).card : ℝ) ≤ x * 2 ^ Fintype.card α) (hx : 0 ≤ x) :
    (((Finset.powersetCard (Fintype.card α / 2) (Finset.univ : Finset α)).filter bad).card : ℝ) /
      ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) ≤ ((Fintype.card α : ℝ) + 1) * x := by
  have hpos : (0 : ℝ) < ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ 2)
  have hmid : (2 : ℝ) ^ Fintype.card α ≤
      ((Fintype.card α : ℝ) + 1) * ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) := by
    have h1 : 2 ^ Fintype.card α ≤ (Fintype.card α + 1) * (Fintype.card α).choose (Fintype.card α / 2) := by
      rw [← Nat.sum_range_choose]
      calc ∑ r ∈ Finset.range (Fintype.card α + 1), (Fintype.card α).choose r
          ≤ ∑ _r ∈ Finset.range (Fintype.card α + 1), (Fintype.card α).choose (Fintype.card α / 2) :=
            Finset.sum_le_sum fun r _ => Nat.choose_le_middle r _
        _ = (Fintype.card α + 1) * (Fintype.card α).choose (Fintype.card α / 2) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact_mod_cast h1
  rw [div_le_iff₀ hpos]
  calc (((Finset.powersetCard (Fintype.card α / 2) (Finset.univ : Finset α)).filter bad).card : ℝ)
      ≤ (((Finset.univ : Finset (Finset α)).filter bad).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    _ ≤ x * 2 ^ Fintype.card α := h
    _ ≤ x * (((Fintype.card α : ℝ) + 1) * ((Fintype.card α).choose (Fintype.card α / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmid hx
    _ = ((Fintype.card α : ℝ) + 1) * x * ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) := by ring

/-- The union bound for random sets of positions. -/
theorem maskProbability_le_sum {n m : ℕ} {ι : Type} [Fintype ι] (E : Finset (Fin n × Fin n) → Prop)
    (bad : ι → Finset (Fin n × Fin n) → Prop) [∀ q, DecidablePred (bad q)] (h : ∀ Ω, E Ω → ∃ q, bad q Ω) :
    maskProbability n n m E ≤ ∑ q : ι,
      (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) /
        ((Fintype.card (Fin n × Fin n)).choose m : ℝ) := by
  classical
  unfold maskProbability
  rw [Finset.card_powersetCard, Finset.card_univ, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ((Finset.card_le_card fun Ω hΩ => ?_).trans
    (Finset.card_biUnion_le (s := (Finset.univ : Finset ι))
      (t := fun q => (Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter (bad q))))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΩ
  obtain ⟨q, hq⟩ := h Ω h2
  exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_filter.2 ⟨h1, hq⟩⟩

/-- The positions `(a, l)`, `(i, a)` and `(a, a)`. -/
def linkTriple {n : ℕ} (i l a : Fin n) : Finset (Fin n × Fin n) := {(a, l), (i, a), (a, a)}

theorem linkTriple_disjoint {n : ℕ} {i l a b : Fin n} (ha : a ≠ i) (hb : b ≠ i) (hab : a ≠ b) :
    Disjoint (linkTriple i l a) (linkTriple i l b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [linkTriple, Finset.mem_insert, Finset.mem_singleton] at hxa hxb
  rcases hxa with rfl | rfl | rfl <;> rcases hxb with h | h | h <;>
    first
    | exact hab (congrArg Prod.fst h)
    | exact hab (congrArg Prod.snd h)
    | exact ha (congrArg Prod.fst h)
    | exact hb (congrArg Prod.fst h).symm

theorem maskProbability_not_linked_le {n m : ℕ} (hm : n * n / 2 ≤ m) :
    maskProbability n n m (fun Ω => ¬ Linked Ω) ≤
      (n : ℝ) ^ 2 * (((n : ℝ) ^ 2 + 1) * (7 / 8 : ℝ) ^ (n - 1)) := by
  classical
  have hN : Fintype.card (Fin n × Fin n) = n * n := by rw [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨bad, hbad⟩ : ∃ bad : Fin n × Fin n → Finset (Fin n × Fin n) → Prop,
      bad = fun q Ω => ∀ a ∈ Finset.univ.erase q.1, ¬ linkTriple q.1 q.2 a ⊆ Ω := ⟨_, rfl⟩
  have hone : ∀ q : Fin n × Fin n,
      (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) /
        ((Fintype.card (Fin n × Fin n)).choose m : ℝ) ≤ ((n : ℝ) ^ 2 + 1) * (7 / 8 : ℝ) ^ (n - 1) := by
    intro q
    have hcount := card_avoid_of_imp (linkTriple q.1 q.2) (Finset.univ.erase q.1)
      (fun a _ => Finset.card_le_three)
      (fun a ha b hb hab => linkTriple_disjoint (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab)
      (bad q) fun S hS => by
        rw [hbad] at hS
        exact hS
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcount
    have hall : (((Finset.univ : Finset (Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) ≤
        (7 / 8 : ℝ) ^ (n - 1) * 2 ^ Fintype.card (Fin n × Fin n) := by
      have h8 : (0 : ℝ) < 8 ^ (n - 1) := by positivity
      have hc : (8 : ℝ) ^ (n - 1) * (((Finset.univ : Finset (Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) ≤
          7 ^ (n - 1) * 2 ^ Fintype.card (Fin n × Fin n) := by
        exact_mod_cast hcount
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h8]
      exact (mul_comm _ _).trans_le hc
    have hmono := density_mono (bad q) (fun S T hST hT => by
      rw [hbad] at hT ⊢
      exact fun a ha hsub => hT a ha (hsub.trans hST)) (r := Fintype.card (Fin n × Fin n) / 2) (m := m)
      (by rw [hN]; exact hm)
    refine hmono.trans ((density_middle_le (bad q) hall (by positivity)).trans (le_of_eq ?_))
    rw [hN, Nat.cast_mul, sq]
  have hcover : maskProbability n n m (fun Ω => ¬ Linked Ω) ≤ ∑ q : Fin n × Fin n,
      (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) /
        ((Fintype.card (Fin n × Fin n)).choose m : ℝ) := by
    refine maskProbability_le_sum _ bad fun Ω hΩ => ?_
    simp only [Linked, not_forall] at hΩ
    obtain ⟨i, l, _, hno⟩ := hΩ
    refine ⟨(i, l), ?_⟩
    rw [hbad]
    intro a ha hsub
    exact hno ⟨a, a, Finset.ne_of_mem_erase ha, hsub (by simp [linkTriple]), hsub (by simp [linkTriple]),
      hsub (by simp [linkTriple])⟩
  refine hcover.trans ((Finset.sum_le_sum fun q _ => hone q).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul, Nat.cast_mul, sq]

/-- If slightly more than half of the entries are revealed at random positions, then with probability tending to one
every missing position is linked. -/
theorem most_masks_linked (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (n : ℝ) * (n - 1) / 2 + δ * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ Linked Ω) ≤ ε := by
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 (r := 7 / 8) (by norm_num) (by norm_num)
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := 7 / 8) (by norm_num) (by norm_num)
  have hlim := (h4.add h2).const_mul (8 / 7 : ℝ)
  rw [add_zero, mul_zero] at hlim
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const hε)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (1 / (2 * δ))
  refine ⟨max (max n₁ n₂) 1, fun n m hn hm => ?_⟩
  have hna : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnb : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hhalf : n * n / 2 ≤ m := by
    have h1 : 1 ≤ 2 * δ * n := by
      have h := hn₂.trans hnb
      rwa [div_le_iff₀ (by positivity), mul_comm] at h
    have h2 : ((n * n / 2 : ℕ) : ℝ) ≤ m := by
      refine (Nat.cast_div_le (α := ℝ)).trans (le_trans ?_ hm)
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_right h1 h3]
    exact_mod_cast h2
  have hlast : (8 / 7 : ℝ) * ((n : ℝ) ^ 4 * (7 / 8) ^ n + (n : ℝ) ^ 2 * (7 / 8) ^ n) ≤ ε := hn₁ n hna
  refine (maskProbability_not_linked_le hhalf).trans ((le_of_eq ?_).trans hlast)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn1).symm⟩
  rw [Nat.add_sub_cancel, pow_succ (7 / 8 : ℝ) k]
  ring

end OrthogonalCompletion

end
