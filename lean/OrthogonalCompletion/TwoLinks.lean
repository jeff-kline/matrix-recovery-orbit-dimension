module

public import OrthogonalCompletion.WeightedSets

/-!
# Every missing position is linked twice

A missing position is linked if the other three corners of some rectangle are revealed. For most sets of positions
every missing position is linked in two ways, with different opposite corners.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- Every missing position `(i, k)` is a corner of two rectangles whose other corners are revealed, with different
opposite corners `(j, l)` and `(j', l')`. -/
def LinkedTwice {n : ℕ} (Ω : Finset (Fin n × Fin n)) : Prop :=
  ∀ i k, (i, k) ∉ Ω → ∃ j l j' l' : Fin n, (j ≠ i ∧ l ≠ k ∧ (i, l) ∈ Ω ∧ (j, k) ∈ Ω ∧ (j, l) ∈ Ω) ∧
    (j' ≠ i ∧ l' ≠ k ∧ (i, l') ∈ Ω ∧ (j', k) ∈ Ω ∧ (j', l') ∈ Ω) ∧ (j, l) ≠ (j', l')

/-- The indices of one half, without `i` and `k`. -/
def lnk_half {n : ℕ} (i k : Fin n) (h : Bool) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n => decide (2 * a.val < n) = h) \ {i, k}

theorem lnk_half_card {n : ℕ} (i k : Fin n) (h : Bool) : n / 2 - 2 ≤ (lnk_half i k h).card := by
  have h1 : n / 2 ≤ (Finset.univ.filter fun a : Fin n => decide (2 * a.val < n) = h).card := by
    have hlt : ∀ j : Fin (n / 2), (if h then j.val else n - n / 2 + j.val) < n := fun j => by
      have := j.isLt
      split <;> omega
    have h3 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (n / 2))))
      (t := Finset.univ.filter fun a : Fin n => decide (2 * a.val < n) = h)
      (fun j => (⟨if h then j.val else n - n / 2 + j.val, hlt j⟩ : Fin n))
      (fun j _ => by
        have hj := j.isLt
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        cases h
        · refine decide_eq_false ?_
          change ¬ 2 * (n - n / 2 + j.val) < n
          omega
        · refine decide_eq_true ?_
          change 2 * j.val < n
          omega)
      (fun a _ b _ hab => by
        have h4 := congrArg Fin.val hab
        refine Fin.ext ?_
        cases h
        · change n - n / 2 + a.val = n - n / 2 + b.val at h4
          omega
        · exact h4)
    rwa [Finset.card_univ, Fintype.card_fin] at h3
  have h2 := Finset.le_card_sdiff ({i, k} : Finset (Fin n))
    (Finset.univ.filter fun a : Fin n => decide (2 * a.val < n) = h)
  have h5 : ({i, k} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  unfold lnk_half
  omega

/-- The bound before the limit: the density `β` is at most one half. -/
theorem lnk_bound {n m r : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hr : 1 ≤ r) (hrN : r < n * n)
    (hrm : r ≤ m) (hrβ : β / 2 * ((n : ℝ) * n) ≤ r) :
    maskProbability n n m (fun Ω => ¬ LinkedTwice Ω) ≤
      2 * (n : ℝ) ^ 2 * (((n : ℝ) ^ 2 + 1) * (1 - (β / 2) ^ 3) ^ (n / 2 - 2)) := by
  classical
  have hN : Fintype.card (Fin n × Fin n) = n * n := by rw [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨bad, hbad⟩ : ∃ bad : (Fin n × Fin n) × Bool → Finset (Fin n × Fin n) → Prop,
      bad = fun q Ω => ∀ a ∈ lnk_half q.1.1 q.1.2 q.2, ¬ linkTriple q.1.1 q.1.2 a ⊆ Ω := ⟨_, rfl⟩
  have hNr : (r : ℝ) < (n : ℝ) * n := by exact_mod_cast hrN
  have hN0 : (0 : ℝ) < (n : ℝ) * n := lt_of_le_of_lt (Nat.cast_nonneg r) hNr
  have hd : (0 : ℝ) < (n : ℝ) * n - r := sub_pos.2 hNr
  have hratio : ((r : ℝ) / ((n : ℝ) * n - r)) / (1 + (r : ℝ) / ((n : ℝ) * n - r)) = r / ((n : ℝ) * n) := by
    have h1 : 1 + (r : ℝ) / ((n : ℝ) * n - r) = ((n : ℝ) * n) / ((n : ℝ) * n - r) := by
      rw [eq_div_iff hd.ne', add_mul, one_mul, div_mul_cancel₀ _ hd.ne', sub_add_cancel]
    rw [h1, div_div_div_cancel_right₀ hd.ne']
  have hβr : β / 2 ≤ (r : ℝ) / ((n : ℝ) * n) := by
    rw [le_div_iff₀ hN0]
    exact hrβ
  have hr1 : (r : ℝ) / ((n : ℝ) * n) ≤ 1 := by
    rw [div_le_one hN0]
    exact hNr.le
  have hσ0 : 0 ≤ 1 - (β / 2) ^ 3 :=
    sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have hσ1 : 1 - (β / 2) ^ 3 ≤ 1 := by
    have : 0 ≤ (β / 2) ^ 3 := pow_nonneg (by linarith) _
    linarith
  have hone : ∀ q : (Fin n × Fin n) × Bool,
      (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) /
        ((Fintype.card (Fin n × Fin n)).choose m : ℝ) ≤
      ((n : ℝ) ^ 2 + 1) * (1 - (β / 2) ^ 3) ^ (n / 2 - 2) := by
    intro q
    have hmono := density_mono (bad q) (fun S T hST hT => by
      rw [hbad] at hT ⊢
      exact fun a ha hsub => hT a ha (hsub.trans hST)) (r := r) (m := m) hrm
    have hne : ∀ a ∈ lnk_half q.1.1 q.1.2 q.2, a ≠ q.1.1 := fun a ha h => by
      unfold lnk_half at ha
      exact (Finset.mem_sdiff.1 ha).2 (h ▸ Finset.mem_insert_self _ _)
    have h := lnk_prop (linkTriple q.1.1 q.1.2) (lnk_half q.1.1 q.1.2 q.2)
      (fun a _ => Finset.card_le_three)
      (fun a ha b hb hab => linkTriple_disjoint (hne a ha) (hne b hb) hab)
      (bad q) (fun S hS => by
        rw [hbad] at hS
        exact hS) hr (hN.symm ▸ hrN)
    rw [hN] at h hmono ⊢
    rw [Nat.cast_mul, hratio] at h
    refine hmono.trans (h.trans ?_)
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 1 - ((r : ℝ) / ((n : ℝ) * n)) ^ 3 ≤ 1 - (β / 2) ^ 3 :=
      sub_le_sub_left (pow_le_pow_left₀ (by linarith) hβr 3) 1
    have h2 : 0 ≤ 1 - ((r : ℝ) / ((n : ℝ) * n)) ^ 3 :=
      sub_nonneg.2 (pow_le_one₀ (by positivity) hr1)
    exact (pow_le_pow_left₀ h2 h1 _).trans (pow_le_pow_of_le_one hσ0 hσ1 (lnk_half_card _ _ _))
  have hcover : maskProbability n n m (fun Ω => ¬ LinkedTwice Ω) ≤ ∑ q : (Fin n × Fin n) × Bool,
      (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter (bad q)).card : ℝ) /
        ((Fintype.card (Fin n × Fin n)).choose m : ℝ) := by
    refine maskProbability_le_sum _ bad fun Ω hΩ => ?_
    by_contra hcon
    rw [not_exists] at hcon
    refine hΩ fun i k _ => ?_
    have hlink : ∀ h : Bool, ∃ a : Fin n, decide (2 * a.val < n) = h ∧ a ≠ i ∧ a ≠ k ∧ (i, a) ∈ Ω ∧
        (a, k) ∈ Ω ∧ (a, a) ∈ Ω := by
      intro h
      have h1 := hcon ((i, k), h)
      rw [hbad] at h1
      simp only [not_forall, not_not] at h1
      obtain ⟨a, ha, hsub⟩ := h1
      unfold lnk_half at ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha2
      exact ⟨a, (Finset.mem_filter.1 ha1).2, ha2.1, ha2.2, hsub (by simp [linkTriple]),
        hsub (by simp [linkTriple]), hsub (by simp [linkTriple])⟩
    obtain ⟨a, ha, hai, hak, h1, h2, h3⟩ := hlink true
    obtain ⟨b, hb, hbi, hbk, h4, h5, h6⟩ := hlink false
    refine ⟨a, a, b, b, ⟨hai, hak, h1, h2, h3⟩, ⟨hbi, hbk, h4, h5, h6⟩, fun h => ?_⟩
    have hab : a = b := congrArg Prod.fst h
    rw [hab, hb] at ha
    exact Bool.false_ne_true ha
  refine hcover.trans ((Finset.sum_le_sum fun q _ => hone q).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hN, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- If a fixed proportion of the entries is revealed, then with probability tending to one every missing position is
linked twice. -/
theorem most_masks_linkedTwice (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → δ * (n : ℝ) ^ 2 ≤ m → maskProbability n n m (fun Ω => ¬ LinkedTwice Ω) ≤ ε := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min δ (1 / 2) := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ lt_min hδ (by norm_num)
  have hβ1 : β ≤ 1 / 2 := hβ ▸ min_le_right _ _
  have hβδ : β ≤ δ := hβ ▸ min_le_left _ _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 - (β / 2) ^ 3 := ⟨_, rfl⟩
  have hb3 : 0 < (β / 2) ^ 3 := pow_pos (by linarith) _
  have hb4 : (β / 2) ^ 3 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by norm_num)
  have hσ0 : 0 < σ := by
    rw [hσ]
    linarith
  have hσ1 : σ < 1 := by
    rw [hσ]
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.sqrt σ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.sqrt_pos.2 hσ0
  have hτ1 : τ < 1 := by
    rw [hτ, Real.sqrt_lt' one_pos, one_pow]
    exact hσ1
  have hτσ : τ ^ 2 = σ := by rw [hτ, Real.sq_sqrt hσ0.le]
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 hτ0.le hτ1
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hτ0.le hτ1
  have hlim := (h4.add h2).const_mul (2 / τ ^ 5)
  rw [add_zero, mul_zero] at hlim
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const hε)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 / β)
  refine ⟨max (max n₁ n₂) 5, fun n m hn hm => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hna, hnb⟩, hn5⟩ := hn
  rcases lt_or_ge (n * n) m with hlt | hle
  · unfold maskProbability
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      div_zero]
    exact hε.le
  have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hbn : 2 ≤ β * n := by
    have h : 2 / β ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast hnb)
    rwa [div_le_iff₀ hβ0, mul_comm] at h
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = β * ((n : ℝ) * n) := ⟨_, rfl⟩
  have hy2 : 2 ≤ y := by
    have h := mul_le_mul hbn (show (1 : ℝ) ≤ n by linarith) zero_le_one (by linarith)
    rw [hy, ← mul_assoc]
    linarith
  have hy0 : 0 ≤ y := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊y⌋₊ := ⟨_, rfl⟩
  have hry : (r : ℝ) ≤ y := hr ▸ Nat.floor_le hy0
  have hyr : y < (r : ℝ) + 1 := hr ▸ Nat.lt_floor_add_one y
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hnn : (0 : ℝ) < (n : ℝ) * n := mul_pos (by linarith) (by linarith)
  have hrN : r < n * n := by
    have h1 : y ≤ (1 / 2) * ((n : ℝ) * n) := hy ▸ mul_le_mul_of_nonneg_right hβ1 hnn.le
    have h3 : (r : ℝ) < (n : ℝ) * n := by linarith
    exact_mod_cast h3
  have hrm : r ≤ m := by
    have h1 : y ≤ δ * (n : ℝ) ^ 2 := by
      rw [hy, sq]
      exact mul_le_mul_of_nonneg_right hβδ hnn.le
    exact_mod_cast hry.trans (h1.trans hm)
  have hrβ : β / 2 * ((n : ℝ) * n) ≤ r := by
    have h1 : β / 2 * ((n : ℝ) * n) = y / 2 := by
      rw [hy]
      ring
    rw [h1]
    linarith
  refine (lnk_bound hβ0 hβ1 hr1 hrN hrm hrβ).trans (le_trans ?_ (hn₁ n hna))
  rw [← hσ]
  have hpow : σ ^ (n / 2 - 2) ≤ τ ^ n / τ ^ 5 := by
    rw [le_div_iff₀ (pow_pos hτ0 _), ← hτσ, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hτ0.le hτ1.le (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  ring

end OrthogonalCompletion

end
