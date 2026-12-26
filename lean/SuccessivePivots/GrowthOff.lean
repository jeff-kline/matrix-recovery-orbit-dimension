module

public import SuccessivePivots.GrowthMean

/-!
# Successive pivots: the entries off the diagonal after one deletion
-/

@[expose] public section

namespace SuccessivePivots

theorem growth_off {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ),
      Q.IsSymm → IsIdempotentElem Q → (∀ i ∉ S, ∀ h, Q i h = 0) → 2 * γ ≤ a → a ≤ 1 →
      (∀ i ∈ S, |Q i i - a| < γ) →
      ∑ l ∈ S, offErr (elim Q l) ≤ (S.card : ℝ) * offErr Q + C * potential Q S a := by
  refine ⟨18 * (1 + 1 / (γ ^ 2) ^ 18) + 2 ^ 18 * (3 * (1 / γ ^ 2) + 2 * (1 / γ ^ 18)),
    by positivity, fun N Q S a hs hi hv ha ha1 hu => ?_⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (S.card : ℝ) := ⟨_, rfl⟩
  rw [← hj]
  have hd : ∀ l ∈ S, γ < Q l l := fun l hl => growth_diag_gt ha hu hl
  have hY0 : 0 ≤ diagErr Q S a := Finset.sum_nonneg fun _ _ => Even.pow_nonneg ⟨8, rfl⟩ _
  have hZ0 : 0 ≤ offErr Q := by
    rw [← growth_sum_f]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun h _ => growth_f_nonneg Q i h
  obtain ⟨V, hV⟩ : ∃ V : Fin N → Fin N → Fin N → ℝ,
      V = fun i h l => if i = h then 0 else Q i h ^ 16 * (Q i l * Q l h / Q l l) ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin N → Fin N → Fin N → ℝ,
      W = fun i h l => if i = h then 0 else (Q i l * Q l h / Q l l) ^ 18 := ⟨_, rfl⟩
  -- the expansion of one entry, summed over the deleted coordinate
  have hentry : ∀ i h : Fin N, ∑ l ∈ S, (if i = h then 0 else elim Q l i h ^ 18) ≤
      j * growth_f Q i h + 18 * (growth_f Q i h + growth_E Q S a i h ^ 18)
        + 2 ^ 18 * ((∑ l ∈ S, V i h l) + ∑ l ∈ S, W i h l) := by
    intro i h
    have hE : 0 ≤ growth_E Q S a i h ^ 18 := Even.pow_nonneg ⟨9, rfl⟩ _
    by_cases hih : i = h
    · have h0 : growth_f Q i h = 0 := by
        simp only [growth_f, hih, ↓reduceIte]
      have h1 : ∀ l, V i h l = 0 := fun l => by
        simp only [hV, hih, ↓reduceIte]
      have h2 : ∀ l, W i h l = 0 := fun l => by
        simp only [hW, hih, ↓reduceIte]
      have h3 : ∑ l ∈ S, (if i = h then 0 else elim Q l i h ^ 18) = 0 :=
        Finset.sum_eq_zero fun l _ => by simp only [hih, ↓reduceIte]
      rw [h3, h0]
      simp only [h1, h2, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
      positivity
    · have h0 : growth_f Q i h = Q i h ^ 18 := by
        simp only [growth_f, hih, ↓reduceIte]
      have h1 : ∀ l, V i h l = Q i h ^ 16 * (-(Q i l * Q l h / Q l l)) ^ 2 := fun l => by
        simp only [hV, hih, ↓reduceIte, neg_sq]
      have h2 : ∀ l, W i h l = (-(Q i l * Q l h / Q l l)) ^ 18 := fun l => by
        have he : Even 18 := ⟨9, rfl⟩
        simp only [hW, hih, ↓reduceIte, he.neg_pow]
      have h3 : ∀ l ∈ S, (if i = h then 0 else elim Q l i h ^ 18) ≤
          Q i h ^ 18 + 18 * Q i h ^ 17 * (-(Q i l * Q l h / Q l l)) + 2 ^ 18 * (V i h l + W i h l) := by
        intro l _
        have h4 : elim Q l i h = Q i h + -(Q i l * Q l h / Q l l) := by
          rw [elim_apply, sub_eq_add_neg]
        simp only [hih, ↓reduceIte]
        rw [h4, h1, h2]
        exact growth_binom18 _ _
      have h5 : ∑ l ∈ S, -(Q i l * Q l h / Q l l) = -(Q i h / a) + growth_E Q S a i h := by
        rw [Finset.sum_neg_distrib, growth_mean a hi hv i h]
        ring
      have h6 : Q i h ^ 17 * (-(Q i h / a) + growth_E Q S a i h) ≤
          Q i h ^ 18 + growth_E Q S a i h ^ 18 := by
        have h7 : Q i h ^ 17 * growth_E Q S a i h ^ 1 ≤ Q i h ^ 18 + growth_E Q S a i h ^ 18 :=
          growth_young _ _ 17 1 ⟨9, rfl⟩
        rw [pow_one] at h7
        have h8 : 0 ≤ Q i h ^ 18 / a := div_nonneg (Even.pow_nonneg ⟨9, rfl⟩ _) ha0.le
        have h9 : Q i h ^ 17 * (-(Q i h / a) + growth_E Q S a i h) =
            -(Q i h ^ 18 / a) + Q i h ^ 17 * growth_E Q S a i h := by ring
        linarith
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hj,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h5, h0, mul_assoc]
      linarith
  have hE : ∑ i, ∑ h, growth_E Q S a i h ^ 18 ≤ 1 / (γ ^ 2) ^ 18 * diagErr Q S a := by
    have h1 : ∑ i, ∑ h, growth_E Q S a i h ^ 18 ≤ (∑ i ∈ S, (Q i i - a) ^ 18) / (γ ^ 2) ^ 18 :=
      growth_E_bound hs hi hγ ha hu (m := 9) (by omega)
    have h2 : ∑ i ∈ S, (Q i i - a) ^ 18 ≤ diagErr Q S a := by
      refine Finset.sum_le_sum fun i hiS => ?_
      have h3 := abs_lt.1 (hu i hiS)
      have h4 : (Q i i - a) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_le]
        constructor
        · linarith
        · linarith
      have h5 : ((Q i i - a) ^ 2) ^ 9 ≤ ((Q i i - a) ^ 2) ^ 8 :=
        pow_le_pow_of_le_one (sq_nonneg _) h4 (by norm_num)
      rwa [← pow_mul, ← pow_mul] at h5
    rw [one_div_mul_eq_div]
    exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
  -- the squares
  have hsq : ∑ i, ∑ h, ∑ l ∈ S, V i h l ≤ 1 / γ ^ 2 * (3 * offErr Q) := by
    have h1 : ∀ i h : Fin N, ∀ l ∈ S, V i h l ≤ 1 / γ ^ 2 *
        ((if l = i then growth_f Q i h else 0) + growth_f Q i h * Q l h ^ 2 + growth_f Q i l * Q l h ^ 2) := by
      intro i h l hl
      have hA : 0 ≤ (if l = i then growth_f Q i h else 0) := by
        split_ifs
        · exact growth_f_nonneg Q i h
        · exact le_rfl
      have hB : 0 ≤ growth_f Q i h * Q l h ^ 2 := mul_nonneg (growth_f_nonneg Q i h) (sq_nonneg _)
      have hC : 0 ≤ growth_f Q i l * Q l h ^ 2 := mul_nonneg (growth_f_nonneg Q i l) (sq_nonneg _)
      by_cases hih : i = h
      · have h0 : V i h l = 0 := by
          simp only [hV, hih, ↓reduceIte]
        rw [h0]
        exact mul_nonneg (by positivity) (add_nonneg (add_nonneg hA hB) hC)
      · have h0 : V i h l = Q i h ^ 16 * (Q i l * Q l h) ^ 2 / Q l l ^ 2 := by
          simp only [hV, hih, ↓reduceIte]
          ring
        have hf : growth_f Q i h = Q i h ^ 18 := by
          simp only [growth_f, hih, ↓reduceIte]
        have h2 : Q i h ^ 16 * (Q i l * Q l h) ^ 2 ≤
            (if l = i then growth_f Q i h else 0) + growth_f Q i h * Q l h ^ 2
              + growth_f Q i l * Q l h ^ 2 := by
          by_cases hli : l = i
          · have h3 : Q i h ^ 16 * (Q i l * Q l h) ^ 2 = Q i h ^ 18 * Q i i ^ 2 := by
              rw [hli]
              ring
            have h4 : Q i h ^ 18 * Q i i ^ 2 ≤ Q i h ^ 18 :=
              mul_le_of_le_one_right (Even.pow_nonneg ⟨9, rfl⟩ _) (entry_sq_le_one hs hi i i)
            have h5 : (if l = i then growth_f Q i h else 0) = Q i h ^ 18 := by
              simp only [hli, ↓reduceIte, hf]
            linarith
          · have hf' : growth_f Q i l = Q i l ^ 18 := by
              unfold growth_f
              split_ifs with h'
              · exact absurd h'.symm hli
              · rfl
            have h3 : Q i h ^ 16 * Q i l ^ 2 ≤ Q i h ^ 18 + Q i l ^ 18 :=
              growth_young _ _ 16 2 ⟨9, rfl⟩
            have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (Q l h))
            simp only [hli, ↓reduceIte]
            rw [hf, hf']
            linear_combination h4
        rw [h0, one_div_mul_eq_div]
        exact div_le_div₀ (add_nonneg (add_nonneg hA hB) hC) h2 (pow_pos hγ 2)
          (pow_le_pow_left₀ hγ.le (hd l hl).le 2)
    have h6 : ∑ i, ∑ h, ∑ l ∈ S, (if l = i then growth_f Q i h else 0) ≤ offErr Q := by
      rw [← growth_sum_f]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_
      rw [Finset.sum_ite_eq' S i]
      split_ifs
      · exact le_rfl
      · exact growth_f_nonneg Q i h
    have h7 : ∑ i, ∑ h, ∑ l ∈ S, growth_f Q i h * Q l h ^ 2 ≤ offErr Q := by
      rw [← growth_sum_f]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (growth_f_nonneg Q i h) (growth_col_sq hs hi S h)
    have h8 : ∑ i, ∑ h, ∑ l ∈ S, growth_f Q i l * Q l h ^ 2 ≤ offErr Q := by
      rw [← growth_sum_f]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun l _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun l _ _ => growth_f_nonneg Q i l)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (growth_f_nonneg Q i l) (growth_row_sq hs hi Finset.univ l)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun l hl =>
      h1 i h l hl).trans ?_
    simp only [← Finset.mul_sum (a := 1 / γ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Finset.sum_add_distrib]
    linarith
  -- the 18th powers
  have hpow : ∑ i, ∑ h, ∑ l ∈ S, W i h l ≤ 1 / γ ^ 18 * (2 * offErr Q) := by
    have h1 : ∀ i h : Fin N, ∀ l ∈ S, W i h l ≤ 1 / γ ^ 18 *
        (growth_f Q i l * Q l h ^ 2 + Q i l ^ 2 * growth_f Q l h) := by
      intro i h l hl
      have hA : 0 ≤ growth_f Q i l * Q l h ^ 2 := mul_nonneg (growth_f_nonneg Q i l) (sq_nonneg _)
      have hB : 0 ≤ Q i l ^ 2 * growth_f Q l h := mul_nonneg (sq_nonneg _) (growth_f_nonneg Q l h)
      by_cases hih : i = h
      · have h0 : W i h l = 0 := by
          simp only [hW, hih, ↓reduceIte]
        rw [h0]
        exact mul_nonneg (by positivity) (add_nonneg hA hB)
      · have h0 : W i h l = (Q i l * Q l h) ^ 18 / Q l l ^ 18 := by
          simp only [hW, hih, ↓reduceIte, div_pow]
        have hsmall : ∀ x : ℝ, x ^ 2 ≤ 1 → x ^ 18 ≤ x ^ 2 := fun x hx => by
          have h9 : (x ^ 2) ^ 9 ≤ x ^ 2 := pow_le_of_le_one (sq_nonneg _) hx (by norm_num)
          rwa [← pow_mul] at h9
        have h2 : (Q i l * Q l h) ^ 18 ≤ growth_f Q i l * Q l h ^ 2 + Q i l ^ 2 * growth_f Q l h := by
          rw [mul_pow]
          by_cases hil : i = l
          · have hlh : l ≠ h := fun e => hih (hil.trans e)
            have hf : growth_f Q l h = Q l h ^ 18 := by
              simp only [growth_f, hlh, ↓reduceIte]
            have h3 := mul_le_mul_of_nonneg_right (hsmall _ (entry_sq_le_one hs hi i l))
              (Even.pow_nonneg (n := 18) ⟨9, rfl⟩ (Q l h))
            rw [hf] at hB ⊢
            linarith
          · have hf : growth_f Q i l = Q i l ^ 18 := by
              simp only [growth_f, hil, ↓reduceIte]
            have h3 := mul_le_mul_of_nonneg_left (hsmall _ (entry_sq_le_one hs hi l h))
              (Even.pow_nonneg (n := 18) ⟨9, rfl⟩ (Q i l))
            rw [hf] at hA ⊢
            linarith
        rw [h0, one_div_mul_eq_div]
        exact div_le_div₀ (add_nonneg hA hB) h2 (pow_pos hγ 18) (pow_le_pow_left₀ hγ.le (hd l hl).le 18)
    have h4 : ∑ i, ∑ h, ∑ l ∈ S, growth_f Q i l * Q l h ^ 2 ≤ offErr Q := by
      rw [← growth_sum_f]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun l _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun l _ _ => growth_f_nonneg Q i l)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (growth_f_nonneg Q i l) (growth_row_sq hs hi Finset.univ l)
    have h5 : ∑ i, ∑ h, ∑ l ∈ S, Q i l ^ 2 * growth_f Q l h ≤ offErr Q := by
      have h6 : ∑ i, ∑ h, ∑ l ∈ S, Q i l ^ 2 * growth_f Q l h
          = ∑ l ∈ S, ∑ h, (∑ i, Q i l ^ 2) * growth_f Q l h := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        rw [Finset.sum_congr rfl fun h (_ : h ∈ Finset.univ) =>
          Finset.sum_comm (s := Finset.univ) (t := S) (f := fun i l => Q i l ^ 2 * growth_f Q l h)]
        exact Finset.sum_comm
      rw [h6, ← growth_sum_f]
      refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun h _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun l _ _ => Finset.sum_nonneg fun h _ => growth_f_nonneg Q l h)
      exact mul_le_of_le_one_left (growth_f_nonneg Q l h) (growth_col_sq hs hi Finset.univ l)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun l hl =>
      h1 i h l hl).trans ?_
    simp only [← Finset.mul_sum (a := 1 / γ ^ 18)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Finset.sum_add_distrib]
    linarith
  -- assembly
  have hswap : ∑ l ∈ S, offErr (elim Q l) = ∑ i, ∑ h, ∑ l ∈ S, (if i = h then 0 else elim Q l i h ^ 18) := by
    unfold offErr
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have htot : ∑ i, ∑ h, ∑ l ∈ S, (if i = h then 0 else elim Q l i h ^ 18) ≤
      j * offErr Q + 18 * (offErr Q + ∑ i, ∑ h, growth_E Q S a i h ^ 18)
        + 2 ^ 18 * ((∑ i, ∑ h, ∑ l ∈ S, V i h l) + ∑ i, ∑ h, ∑ l ∈ S, W i h l) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => hentry i h).trans (le_of_eq ?_)
    rw [← growth_sum_f]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfin := growth_collect_off j (diagErr Q S a) (offErr Q) (1 / (γ ^ 2) ^ 18) (1 / γ ^ 2)
    (1 / γ ^ 18) (2 ^ 18) hY0 hZ0 (by positivity) (by positivity) (by positivity) (by positivity)
  unfold potential
  rw [hswap]
  refine htot.trans (le_trans ?_ hfin)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) (by norm_num)))
    (mul_le_mul_of_nonneg_left (add_le_add hsq hpow) (by positivity))

end SuccessivePivots

end
