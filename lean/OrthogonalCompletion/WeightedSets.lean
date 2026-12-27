module

public import OrthogonalCompletion.Positions

/-!
# Random sets of positions of any density

A set `S` has weight `x ^ S.card`. The weight of the sets that contain none of some disjoint sets with at most three
elements is a small part of the total weight. Comparing with the largest term of the binomial formula gives a bound for
the sets of one size.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The weighted form of `card_avoid_step`. -/
theorem lnk_step {α : Type} [DecidableEq α] {x : ℝ} (hx : 0 < x) (t : Finset α) (ht : t.card ≤ 3)
    (F : Finset (Finset α)) (hF : ∀ S ∈ F, S ∪ t ∈ F) :
    ∑ S ∈ F.filter (fun S => ¬ t ⊆ S), x ^ S.card ≤ (1 - (x / (1 + x)) ^ 3) * ∑ S ∈ F, x ^ S.card := by
  have hx1 : (0 : ℝ) < 1 + x := by linarith
  have hq0 : 0 ≤ x / (1 + x) := (div_pos hx hx1).le
  have hq1 : x / (1 + x) ≤ 1 := by
    rw [div_le_one hx1]
    linarith
  have hfib : ∀ T ∈ F.image (fun S => S ∪ t),
      (x / (1 + x)) ^ t.card * ∑ S ∈ F.filter (fun S => S ∪ t = T), x ^ S.card ≤ x ^ T.card := by
    intro T hT
    obtain ⟨S0, _, hS0⟩ := Finset.mem_image.1 hT
    have htT : t ⊆ T := hS0 ▸ Finset.subset_union_right
    have hdec : ∀ S ∈ F.filter (fun S => S ∪ t = T), S = (T \ t) ∪ (S ∩ t) := by
      intro S hS
      have h := (Finset.mem_filter.1 hS).2
      ext a
      have f := Finset.ext_iff.1 h a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at f ⊢
      tauto
    have hinj : Set.InjOn (fun S => S ∩ t) (F.filter (fun S => S ∪ t = T) : Set (Finset α)) := by
      intro A hA B hB hAB
      have h : A ∩ t = B ∩ t := hAB
      rw [hdec A (Finset.mem_coe.1 hA), hdec B (Finset.mem_coe.1 hB), h]
    have hsum : ∑ S ∈ F.filter (fun S => S ∪ t = T), x ^ S.card ≤ x ^ (T \ t).card * (1 + x) ^ t.card := by
      have h1 : ∑ S ∈ F.filter (fun S => S ∪ t = T), x ^ S.card =
          ∑ A ∈ (F.filter (fun S => S ∪ t = T)).image (fun S => S ∩ t), x ^ ((T \ t) ∪ A).card := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun S hS => by rw [← hdec S hS]
      have h2 : ∑ A ∈ t.powerset, x ^ ((T \ t) ∪ A).card = x ^ (T \ t).card * (1 + x) ^ t.card := by
        have h3 : (∑ A ∈ t.powerset, x ^ A.card) = (1 + x) ^ t.card := by
          have h4 := Finset.sum_pow_mul_eq_add_pow x 1 t
          simp only [one_pow, mul_one] at h4
          rw [h4, add_comm]
        rw [← h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hd : Disjoint (T \ t) A := Finset.sdiff_disjoint.mono_right (Finset.mem_powerset.1 hA)
        rw [Finset.card_union_of_disjoint hd, pow_add]
      rw [h1, ← h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun _ _ _ => pow_nonneg hx.le _
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hA
      exact Finset.mem_powerset.2 Finset.inter_subset_right
    have hT' : x ^ T.card = x ^ (T \ t).card * x ^ t.card := by
      rw [← pow_add, Finset.card_sdiff_add_card_eq_card htT]
    refine (mul_le_mul_of_nonneg_left hsum (pow_nonneg hq0 _)).trans (le_of_eq ?_)
    rw [hT', div_pow]
    have h0 : (1 + x) ^ t.card ≠ 0 := pow_ne_zero _ hx1.ne'
    field_simp
  have himg : F.image (fun S => S ∪ t) ⊆ F.filter (fun S => t ⊆ S) := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hT
    exact Finset.mem_filter.2 ⟨hF S hS, Finset.subset_union_right⟩
  have hkey : (x / (1 + x)) ^ 3 * ∑ S ∈ F, x ^ S.card ≤ ∑ S ∈ F.filter (fun S => t ⊆ S), x ^ S.card := by
    have h1 : (x / (1 + x)) ^ t.card * ∑ S ∈ F, x ^ S.card ≤ ∑ S ∈ F.filter (fun S => t ⊆ S), x ^ S.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image (fun S => S ∪ t)) (g := fun S => S ∪ t)
        (fun S hS => Finset.mem_image_of_mem _ hS) (fun S => x ^ S.card), Finset.mul_sum]
      exact (Finset.sum_le_sum hfib).trans
        (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg hx.le _)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 ht)
      (Finset.sum_nonneg fun _ _ => pow_nonneg hx.le _)).trans h1
  have h2 := Finset.sum_filter_add_sum_filter_not F (fun S => t ⊆ S) (fun S => x ^ S.card)
  rw [sub_mul, one_mul]
  linarith

/-- The weighted form of `card_avoid_le`. -/
theorem lnk_avoid {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι] {x : ℝ} (hx : 0 < x) (t : ι → Finset α)
    (I : Finset ι) (hcard : ∀ a ∈ I, (t a).card ≤ 3)
    (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (t a) (t b)) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ∀ a ∈ I, ¬ t a ⊆ S), x ^ S.card ≤
      (1 - (x / (1 + x)) ^ 3) ^ I.card * (1 + x) ^ Fintype.card α := by
  have hx1 : (0 : ℝ) < 1 + x := by linarith
  have hρ : 0 ≤ 1 - (x / (1 + x)) ^ 3 := by
    have hq0 : 0 ≤ x / (1 + x) := (div_pos hx hx1).le
    have hq1 : x / (1 + x) ≤ 1 := by
      rw [div_le_one hx1]
      linarith
    exact sub_nonneg.2 (pow_le_one₀ hq0 hq1)
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => pow_nonneg hx.le _).trans (le_of_eq ?_)
    have h := Finset.sum_pow_mul_eq_add_pow x 1 (Finset.univ : Finset α)
    simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ] at h
    rw [h, add_comm]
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
    have hstep := lnk_step hx (t a) (hcard a (Finset.mem_insert_self a s)) F fun S hS => by
      rw [hF, Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ _, fun b hb hsub => hS.2 b hb fun y hy => ?_⟩
      have hab : b ≠ a := fun h => ha (h ▸ hb)
      have hd := Finset.disjoint_left.1
        (hdisj b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a s) hab) hy
      exact (Finset.mem_union.1 (hsub hy)).resolve_right hd
    rw [← hF] at ih'
    rw [hsplit, Finset.card_insert_of_notMem ha, pow_succ']
    refine hstep.trans ((mul_le_mul_of_nonneg_left ih' hρ).trans (le_of_eq ?_))
    ring

/-- The term of index `r` is the largest in the binomial formula for `(1 + r / (N - r)) ^ N`. -/
theorem lnk_middle {N r : ℕ} (hr : 1 ≤ r) (hrN : r < N) :
    (1 + (r : ℝ) / ((N : ℝ) - r)) ^ N ≤
      ((N : ℝ) + 1) * ((N.choose r : ℝ) * ((r : ℝ) / ((N : ℝ) - r)) ^ r) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) / ((N : ℝ) - r) := ⟨_, rfl⟩
  rw [← hx]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) < (N : ℝ) - r := sub_pos.2 (by exact_mod_cast hrN)
  have hx0 : 0 < x := hx ▸ div_pos hr0 hd
  have hxd : x * ((N : ℝ) - r) = r := by
    rw [hx, div_mul_cancel₀ _ hd.ne']
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun k => (N.choose k : ℝ) * x ^ k := ⟨_, rfl⟩
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _)
  have hrec : ∀ k, k ≤ N → f (k + 1) * ((k : ℝ) + 1) = f k * (x * ((N : ℝ) - k)) := by
    intro k hk
    have h : (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast Nat.choose_succ_right_eq N k
    simp only [hf, pow_succ]
    linear_combination (x ^ k * x) * h
  have hup : ∀ k, k < r → f k ≤ f (k + 1) := by
    intro k hk
    have hkN : k ≤ N := by omega
    have hk1 : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
    have hge : (k : ℝ) + 1 ≤ x * ((N : ℝ) - k) := by
      have h1 : x * ((N : ℝ) - r) ≤ x * ((N : ℝ) - k) :=
        mul_le_mul_of_nonneg_left (by linarith) hx0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hge (hf0 k)
    rw [← hrec k hkN] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hdown : ∀ k, r ≤ k → f (k + 1) ≤ f k := by
    intro k hk
    rcases lt_or_ge k N with hkN | hkN
    swap
    · have h0 : f (k + 1) = 0 := by
        simp only [hf]
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      rw [h0]
      exact hf0 k
    have hk1 : (r : ℝ) ≤ k := by exact_mod_cast hk
    have hkN' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
    have hle : x * ((N : ℝ) - k) ≤ (k : ℝ) + 1 := by
      have h1 : x * ((N : ℝ) - k) ≤ x * ((N : ℝ) - r) :=
        mul_le_mul_of_nonneg_left (by linarith) hx0.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hle (hf0 k)
    rw [← hrec k hkN.le] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hbelow : ∀ d, d ≤ r → f (r - d) ≤ f r := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd1
      have h := hup (r - (d + 1)) (by omega)
      have e : r - (d + 1) + 1 = r - d := by omega
      rw [e] at h
      exact h.trans (ih (by omega))
  have habove : ∀ k, r ≤ k → f k ≤ f r := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hdown k hk).trans ih
  have hmax : ∀ k, f k ≤ f r := by
    intro k
    rcases le_total k r with h | h
    · have h1 := hbelow (r - k) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self h] at h1
    · exact habove k h
  have hfr : (N.choose r : ℝ) * x ^ r = f r := by simp only [hf]
  rw [hfr, add_comm, add_pow]
  refine (Finset.sum_le_sum (g := fun _ => f r) fun k _ => ?_).trans (le_of_eq ?_)
  · refine le_trans (le_of_eq ?_) (hmax k)
    simp only [hf, one_pow, mul_one, mul_comm]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Among the sets of size `r`, few contain none of the disjoint sets `t a`. -/
theorem lnk_prop {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι] (t : ι → Finset α) (I : Finset ι)
    (hcard : ∀ a ∈ I, (t a).card ≤ 3) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (t a) (t b))
    (bad : Finset α → Prop) [DecidablePred bad] (hbad : ∀ S, bad S → ∀ a ∈ I, ¬ t a ⊆ S) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r < Fintype.card α) :
    (((Finset.powersetCard r (Finset.univ : Finset α)).filter bad).card : ℝ) /
      ((Fintype.card α).choose r : ℝ) ≤
    ((Fintype.card α : ℝ) + 1) *
      (1 - (((r : ℝ) / ((Fintype.card α : ℝ) - r)) / (1 + (r : ℝ) / ((Fintype.card α : ℝ) - r))) ^ 3) ^ I.card := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) / ((Fintype.card α : ℝ) - r) := ⟨_, rfl⟩
  have hmid := lnk_middle hr hrN
  rw [← hx] at hmid ⊢
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd : (0 : ℝ) < (Fintype.card α : ℝ) - r := sub_pos.2 (by exact_mod_cast hrN)
  have hx0 : 0 < x := hx ▸ div_pos hr0 hd
  have hx1 : (0 : ℝ) < 1 + x := by linarith
  have hρ : 0 ≤ 1 - (x / (1 + x)) ^ 3 := by
    have hq0 : 0 ≤ x / (1 + x) := (div_pos hx0 hx1).le
    have hq1 : x / (1 + x) ≤ 1 := by
      rw [div_le_one hx1]
      linarith
    exact sub_nonneg.2 (pow_le_one₀ hq0 hq1)
  have hav := lnk_avoid hx0 t I hcard hdisj
  have hsum : (((Finset.powersetCard r (Finset.univ : Finset α)).filter bad).card : ℝ) * x ^ r ≤
      ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ∀ a ∈ I, ¬ t a ⊆ S), x ^ S.card := by
    have h1 : ∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset α)).filter bad, x ^ S.card =
        (((Finset.powersetCard r (Finset.univ : Finset α)).filter bad).card : ℝ) * x ^ r := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2]
    rw [← h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => pow_nonneg hx0.le _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad S (Finset.mem_filter.1 hS).2⟩
  have hc : (0 : ℝ) < ((Fintype.card α).choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrN.le
  rw [div_le_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ (pow_pos hx0 r)
  refine (hsum.trans (hav.trans (mul_le_mul_of_nonneg_left hmid (pow_nonneg hρ _)))).trans (le_of_eq ?_)
  ring

end OrthogonalCompletion

end
