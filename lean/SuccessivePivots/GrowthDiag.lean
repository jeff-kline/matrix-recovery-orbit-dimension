module

public import SuccessivePivots.GrowthMean

/-!
# Successive pivots: the diagonal errors after one deletion
-/

@[expose] public section

namespace SuccessivePivots

theorem growth_diag {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ),
      Q.IsSymm → IsIdempotentElem Q → (∀ i ∉ S, ∀ h, Q i h = 0) → 2 ≤ S.card → 2 * γ ≤ a → a ≤ 1 →
      (∀ i ∈ S, |Q i i - a| < γ) →
      ∑ l ∈ S, diagErr (elim Q l) (S.erase l) (a - (1 - a) / ((S.card : ℝ) - 1)) ≤
        (S.card : ℝ) * diagErr Q S a + C * potential Q S a + C / (S.card : ℝ) ^ 7 := by
  refine ⟨16 * (1 + 1 / (γ ^ 2) ^ 16) + 2 ^ 16 * (8 + 2 / γ ^ 2 + 2 ^ 31 + 2 ^ 15 / γ ^ 16),
    by positivity, fun N Q S a hs hi hv hcard ha ha1 hu => ?_⟩
  have hj2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (S.card : ℝ) := ⟨_, rfl⟩
  rw [← hj] at hj2 ⊢
  have hj0 : 0 < j := by linarith
  have hj1 : j - 1 ≠ 0 := by
    intro h
    linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 - a) / (j - 1) := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact div_nonneg (by linarith) (by linarith)
  have hβ2 : β ≤ 2 / j := by
    rw [hβ, div_le_div_iff₀ (by linarith) hj0]
    have h1 : (1 - a) * j ≤ 1 * j := mul_le_mul_of_nonneg_right (by linarith) hj0.le
    linarith
  obtain ⟨u, hu'⟩ : ∃ u : Fin N → ℝ, u = fun i => Q i i - a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin N → Fin N → ℝ, w = fun i l => if l = i then 0 else β - Q i l ^ 2 / Q l l :=
    ⟨_, rfl⟩
  have hY : diagErr Q S a = ∑ i ∈ S, u i ^ 16 := by
    rw [hu']
    rfl
  have hY0 : 0 ≤ diagErr Q S a := by
    rw [hY]
    exact Finset.sum_nonneg fun _ _ => Even.pow_nonneg ⟨8, rfl⟩ _
  have hZ0 : 0 ≤ offErr Q := by
    rw [← growth_sum_f]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun h _ => growth_f_nonneg Q i h
  have hd : ∀ l ∈ S, γ < Q l l := fun l hl => growth_diag_gt ha hu hl
  -- the next errors are `u i + w i l`
  have step1 : ∑ l ∈ S, diagErr (elim Q l) (S.erase l) (a - β) ≤ ∑ i ∈ S, ∑ l ∈ S, (u i + w i l) ^ 16 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : diagErr (elim Q l) (S.erase l) (a - β) = ∑ i ∈ S.erase l, (u i + w i l) ^ 16 := by
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hil : l ≠ i := (Finset.ne_of_mem_erase hi').symm
      have h2 : elim Q l i i - (a - β) = u i + w i l := by
        simp only [hu', hw, hil, ↓reduceIte]
        rw [elim_apply, hs.apply i l, ← sq]
        ring
      rw [h2]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => Even.pow_nonneg ⟨8, rfl⟩ _
  -- the mean of `w`
  have hmean : ∀ i ∈ S, ∑ l ∈ S, w i l = u i * (1 - 1 / a) + growth_E Q S a i i := by
    intro i hiS
    have hdi : Q i i ≠ 0 := (hγ.trans (hd i hiS)).ne'
    have h1 : ∀ l ∈ S, w i l =
        (β - Q i l * Q l i / Q l l) - (if l = i then β - Q i l * Q l i / Q l l else 0) := by
      intro l _
      simp only [hw]
      split_ifs
      · rw [sub_self]
      · rw [hs.apply i l, ← sq, sub_zero]
    have h2 : (j - 1) * β = 1 - a := by
      rw [hβ]
      field_simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' S i]
    simp only [hiS, ↓reduceIte]
    rw [Finset.sum_const, nsmul_eq_mul, ← hj, growth_mean a hi hv i i, mul_div_cancel_right₀ _ hdi]
    simp only [hu']
    have h3 : a * (1 / a) = 1 := mul_one_div_cancel ha0.ne'
    linear_combination h2 - h3
  have hlin : ∑ i ∈ S, u i ^ 15 * (∑ l ∈ S, w i l) ≤
      diagErr Q S a + 1 / (γ ^ 2) ^ 16 * diagErr Q S a := by
    have h1 : ∀ i ∈ S, u i ^ 15 * (∑ l ∈ S, w i l) ≤ u i ^ 16 + growth_E Q S a i i ^ 16 := by
      intro i hiS
      rw [hmean i hiS]
      have h2 : 1 - 1 / a ≤ 0 := by
        have : 1 ≤ 1 / a := (le_div_iff₀ ha0).2 (by linarith)
        linarith
      have h3 : u i ^ 16 * (1 - 1 / a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Even.pow_nonneg ⟨8, rfl⟩ _) h2
      have h4 : u i ^ 15 * growth_E Q S a i i ^ 1 ≤ u i ^ 16 + growth_E Q S a i i ^ 16 :=
        growth_young _ _ 15 1 ⟨8, rfl⟩
      rw [pow_one] at h4
      have h5 : u i ^ 15 * (u i * (1 - 1 / a) + growth_E Q S a i i) =
          u i ^ 16 * (1 - 1 / a) + u i ^ 15 * growth_E Q S a i i := by ring
      rw [h5]
      linarith
    have h6 : ∑ i ∈ S, growth_E Q S a i i ^ 16 ≤ diagErr Q S a / (γ ^ 2) ^ 16 := by
      have h7 : ∑ i, ∑ h, growth_E Q S a i h ^ 16 ≤ diagErr Q S a / (γ ^ 2) ^ 16 :=
        growth_E_bound hs hi hγ ha hu (m := 8) (by omega)
      refine le_trans ?_ h7
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ => Finset.sum_nonneg fun h _ => Even.pow_nonneg ⟨8, rfl⟩ _)
      exact Finset.single_le_sum (f := fun h => growth_E Q S a i h ^ 16)
        (fun _ _ => Even.pow_nonneg ⟨8, rfl⟩ _) (Finset.mem_univ i)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← hY, one_div_mul_eq_div]
    linarith
  -- the squares
  have hsq : ∑ i ∈ S, ∑ l ∈ S, u i ^ 14 * w i l ^ 2 ≤
      8 * (diagErr Q S a + 1 / j ^ 7) + 2 / γ ^ 2 * (diagErr Q S a + offErr Q) := by
    have h1 : ∀ i ∈ S, ∀ l ∈ S, u i ^ 14 * w i l ^ 2 ≤
        2 * β ^ 2 * u i ^ 14 + 2 / γ ^ 2 * (Q i l ^ 2 * u i ^ 16 + growth_f Q i l) := by
      intro i _ l hl
      have hu14 : 0 ≤ u i ^ 14 := Even.pow_nonneg ⟨7, rfl⟩ _
      have hA : 0 ≤ 2 * β ^ 2 * u i ^ 14 := mul_nonneg (by positivity) hu14
      have hB : 0 ≤ Q i l ^ 2 * u i ^ 16 := mul_nonneg (sq_nonneg _) (Even.pow_nonneg ⟨8, rfl⟩ _)
      by_cases hil : l = i
      · have h0 : w i l = 0 := by
          simp only [hw, hil, ↓reduceIte]
        rw [h0, zero_pow two_ne_zero, mul_zero]
        exact add_nonneg hA (mul_nonneg (by positivity) (add_nonneg hB (growth_f_nonneg Q i l)))
      · have h0 : w i l = β - Q i l ^ 2 / Q l l := by
          simp only [hw, hil, ↓reduceIte]
        have hf : growth_f Q i l = Q i l ^ 18 := by
          unfold growth_f
          split_ifs with h
          · exact absurd h.symm hil
          · rfl
        have h2 : w i l ^ 2 ≤ 2 * β ^ 2 + 2 * (Q i l ^ 2 / Q l l) ^ 2 := by
          rw [h0]
          nlinarith [sq_nonneg (β + Q i l ^ 2 / Q l l)]
        have h3 : (Q i l ^ 2 / Q l l) ^ 2 ≤ Q i l ^ 4 / γ ^ 2 := by
          rw [div_pow, ← pow_mul]
          exact div_le_div_of_nonneg_left (Even.pow_nonneg ⟨2, rfl⟩ _) (pow_pos hγ 2)
            (pow_le_pow_left₀ hγ.le (hd l hl).le 2)
        have h4 : u i ^ 14 * Q i l ^ 2 ≤ u i ^ 16 + Q i l ^ 16 :=
          growth_young _ _ 14 2 ⟨8, rfl⟩
        have h5 : u i ^ 14 * Q i l ^ 4 ≤ Q i l ^ 2 * u i ^ 16 + growth_f Q i l := by
          have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (Q i l))
          rw [hf]
          linear_combination h6
        calc u i ^ 14 * w i l ^ 2 ≤ u i ^ 14 * (2 * β ^ 2 + 2 * (Q i l ^ 4 / γ ^ 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) hu14
          _ = 2 * β ^ 2 * u i ^ 14 + 2 / γ ^ 2 * (u i ^ 14 * Q i l ^ 4) := by ring
          _ ≤ 2 * β ^ 2 * u i ^ 14 + 2 / γ ^ 2 * (Q i l ^ 2 * u i ^ 16 + growth_f Q i l) := by
              have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 / γ ^ 2 by positivity)
              linarith
    have h7 : ∑ i ∈ S, ∑ l ∈ S, 2 * β ^ 2 * u i ^ 14 ≤ 8 * (diagErr Q S a + 1 / j ^ 7) := by
      have h8 : ∀ i ∈ S, ∑ l ∈ S, 2 * β ^ 2 * u i ^ 14 ≤ 8 * (u i ^ 16 + (1 / j) ^ 8) := by
        intro i _
        have hu14 : 0 ≤ u i ^ 14 := Even.pow_nonneg ⟨7, rfl⟩ _
        rw [Finset.sum_const, nsmul_eq_mul, ← hj]
        have h9 : β ^ 2 ≤ (2 / j) ^ 2 := pow_le_pow_left₀ hβ0 hβ2 2
        have h10 : j * (2 * β ^ 2 * u i ^ 14) ≤ j * (2 * (2 / j) ^ 2 * u i ^ 14) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by norm_num)) hu14) hj0.le
        have h11 : j * (2 * (2 / j) ^ 2 * u i ^ 14) = 8 * ((u i ^ 2) ^ 7 * (1 / j) ^ 1) := by
          field_simp
          ring
        have h12 : (u i ^ 2) ^ 7 * (1 / j) ^ 1 ≤ (u i ^ 2) ^ 8 + (1 / j) ^ 8 :=
          growth_young _ _ 7 1 ⟨4, rfl⟩
        have h13 : (u i ^ 2) ^ 8 = u i ^ 16 := by rw [← pow_mul]
        linarith
      refine (Finset.sum_le_sum h8).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hY, Finset.sum_const, nsmul_eq_mul, ← hj]
      have h14 : j * (1 / j) ^ 8 = 1 / j ^ 7 := by
        field_simp
      rw [h14]
    have h15 : ∑ i ∈ S, ∑ l ∈ S, Q i l ^ 2 * u i ^ 16 ≤ diagErr Q S a := by
      rw [hY]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Even.pow_nonneg ⟨8, rfl⟩ _) (growth_row_sq hs hi S i)
    have h16 := growth_sum_f_sub Q S
    refine (Finset.sum_le_sum fun i hiS => Finset.sum_le_sum fun l hl => h1 i hiS l hl).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum (a := 2 / γ ^ 2)]
    have h17 := mul_le_mul_of_nonneg_left (add_le_add h15 h16) (show 0 ≤ 2 / γ ^ 2 by positivity)
    exact add_le_add h7 h17
  -- the 16th powers
  have hpow : ∑ i ∈ S, ∑ l ∈ S, w i l ^ 16 ≤ 2 ^ 31 * (1 / j ^ 7) + 2 ^ 15 / γ ^ 16 * offErr Q := by
    have h1 : ∀ i ∈ S, ∀ l ∈ S, w i l ^ 16 ≤ 2 ^ 15 * β ^ 16 + 2 ^ 15 / γ ^ 16 * growth_f Q i l := by
      intro i _ l hl
      have hA : 0 ≤ 2 ^ 15 * β ^ 16 := mul_nonneg (by positivity) (pow_nonneg hβ0 _)
      have hB : 0 ≤ 2 ^ 15 / γ ^ 16 * growth_f Q i l := mul_nonneg (by positivity) (growth_f_nonneg Q i l)
      by_cases hil : l = i
      · have h0 : w i l = 0 := by
          simp only [hw, hil, ↓reduceIte]
        rw [h0, zero_pow (by norm_num)]
        exact add_nonneg hA hB
      · have h0 : w i l = β + -(Q i l ^ 2 / Q l l) := by
          simp only [hw, hil, ↓reduceIte, sub_eq_add_neg]
        have hf : growth_f Q i l = Q i l ^ 18 := by
          unfold growth_f
          split_ifs with h
          · exact absurd h.symm hil
          · rfl
        have he : Even 16 := ⟨8, rfl⟩
        have h2 := he.add_pow_le (a := β) (b := -(Q i l ^ 2 / Q l l))
        rw [he.neg_pow, ← h0] at h2
        have h3 : (Q i l ^ 2 / Q l l) ^ 16 ≤ Q i l ^ 18 / γ ^ 16 := by
          rw [div_pow]
          refine div_le_div₀ (Even.pow_nonneg ⟨9, rfl⟩ _) ?_ (pow_pos hγ 16)
            (pow_le_pow_left₀ hγ.le (hd l hl).le 16)
          have h4 : (Q i l ^ 2) ^ 16 ≤ (Q i l ^ 2) ^ 9 :=
            pow_le_pow_of_le_one (sq_nonneg _) (entry_sq_le_one hs hi i l) (by norm_num)
          rwa [← pow_mul (Q i l) 2 9] at h4
        have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ 15 by positivity)
        have h6 : (2 : ℝ) ^ (16 - 1) = 2 ^ 15 := by norm_num
        rw [h6, mul_add] at h2
        rw [hf]
        have h7 : 2 ^ 15 / γ ^ 16 * Q i l ^ 18 = 2 ^ 15 * (Q i l ^ 18 / γ ^ 16) := by ring
        linarith
    have h8 : ∑ i ∈ S, ∑ l ∈ S, (2 : ℝ) ^ 15 * β ^ 16 ≤ 2 ^ 31 * (1 / j ^ 7) := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← hj]
      have h9 : β ^ 16 ≤ (2 / j) ^ 16 := pow_le_pow_left₀ hβ0 hβ2 16
      have h10 : j * (j * (2 ^ 15 * β ^ 16)) ≤ j * (j * (2 ^ 15 * (2 / j) ^ 16)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 (by positivity)) hj0.le) hj0.le
      have h11 : j * (j * (2 ^ 15 * (2 / j) ^ 16)) = 2 ^ 31 * (1 / j ^ 14) := by
        rw [div_pow]
        field_simp
      have h12 : 1 / j ^ 14 ≤ 1 / j ^ 7 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hj0 7) (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h13 := mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 ^ 31 by positivity)
      linarith
    refine (Finset.sum_le_sum fun i hiS => Finset.sum_le_sum fun l hl => h1 i hiS l hl).trans ?_
    simp only [Finset.sum_add_distrib (f := fun _ => (2 : ℝ) ^ 15 * β ^ 16),
      Finset.sum_add_distrib, ← Finset.mul_sum (a := 2 ^ 15 / γ ^ 16)]
    exact add_le_add h8 (mul_le_mul_of_nonneg_left (growth_sum_f_sub Q S) (by positivity))
  -- the expansion
  have step2 : ∑ i ∈ S, ∑ l ∈ S, (u i + w i l) ^ 16 ≤
      j * diagErr Q S a + 16 * (∑ i ∈ S, u i ^ 15 * (∑ l ∈ S, w i l))
        + 2 ^ 16 * ((∑ i ∈ S, ∑ l ∈ S, u i ^ 14 * w i l ^ 2) + ∑ i ∈ S, ∑ l ∈ S, w i l ^ 16) := by
    have h1 : ∀ i ∈ S, ∑ l ∈ S, (u i + w i l) ^ 16 ≤
        j * u i ^ 16 + 16 * (u i ^ 15 * (∑ l ∈ S, w i l))
          + 2 ^ 16 * ((∑ l ∈ S, u i ^ 14 * w i l ^ 2) + ∑ l ∈ S, w i l ^ 16) := by
      intro i _
      refine (Finset.sum_le_sum fun l _ => growth_binom16 (u i) (w i l)).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hj,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← hY]
  have hfin := growth_collect_diag j (diagErr Q S a) (offErr Q) (1 / j ^ 7) (1 / (γ ^ 2) ^ 16) (2 / γ ^ 2)
    (2 ^ 15 / γ ^ 16) (2 ^ 16) (2 ^ 31) hY0 hZ0 (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  rw [mul_one_div (16 * (1 + 1 / (γ ^ 2) ^ 16) + 2 ^ 16 * (8 + 2 / γ ^ 2 + 2 ^ 31 + 2 ^ 15 / γ ^ 16))
    (j ^ 7)] at hfin
  unfold potential
  refine step1.trans (step2.trans (le_trans ?_ hfin))
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlin (by norm_num)))
    (mul_le_mul_of_nonneg_left (add_le_add hsq hpow) (by positivity))

end SuccessivePivots

end
