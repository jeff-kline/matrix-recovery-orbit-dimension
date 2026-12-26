module

public import SuccessivePivots.ProcessDefs
public import SuccessivePivots.EntryBound
public import SuccessivePivots.GrowthScalar

/-!
# Successive pivots: the mean of the update over the deleted coordinate
-/

@[expose] public section

namespace SuccessivePivots

variable {N : ℕ}

/-- The difference of the reciprocals of the ratio `a` and of the diagonal entry, on the set `S`. -/
noncomputable def growth_theta (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ) (l : Fin N) : ℝ :=
  if l ∈ S then 1 / a - 1 / Q l l else 0

/-- The matrix `Q diag(θ) Q`. -/
noncomputable def growth_E (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ) (i h : Fin N) : ℝ :=
  ∑ l, Q i l * growth_theta Q S a l * Q l h

theorem growth_diag_gt {Q : Matrix (Fin N) (Fin N) ℝ} {S : Finset (Fin N)} {a γ : ℝ} (ha : 2 * γ ≤ a)
    (hu : ∀ i ∈ S, |Q i i - a| < γ) {l : Fin N} (hl : l ∈ S) : γ < Q l l := by
  have h := (abs_lt.1 (hu l hl)).1
  linarith

theorem growth_mul_sum {Q : Matrix (Fin N) (Fin N) ℝ} {S : Finset (Fin N)} (hi : IsIdempotentElem Q)
    (hv : ∀ i ∉ S, ∀ h, Q i h = 0) (i h : Fin N) : ∑ l ∈ S, Q i l * Q l h = Q i h := by
  have h1 : ∑ l ∈ S, Q i l * Q l h = ∑ l, Q i l * Q l h :=
    Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by rw [hv l hl, mul_zero]
  have h2 := congrFun (congrFun hi.eq i) h
  rw [Matrix.mul_apply] at h2
  rw [h1, h2]

theorem growth_mean {Q : Matrix (Fin N) (Fin N) ℝ} {S : Finset (Fin N)} (a : ℝ) (hi : IsIdempotentElem Q)
    (hv : ∀ i ∉ S, ∀ h, Q i h = 0) (i h : Fin N) :
    ∑ l ∈ S, Q i l * Q l h / Q l l = Q i h / a - growth_E Q S a i h := by
  have h1 : growth_E Q S a i h = ∑ l ∈ S, (Q i l * Q l h / a - Q i l * Q l h / Q l l) := by
    unfold growth_E
    rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by
      unfold growth_theta
      split_ifs
      rw [mul_zero, zero_mul]]
    refine Finset.sum_congr rfl fun l hl => ?_
    unfold growth_theta
    split_ifs
    ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_div, growth_mul_sum hi hv]
  ring

/-- The powers of the entries of `Q diag(θ) Q` are controlled by the diagonal errors. -/
theorem growth_E_bound {Q : Matrix (Fin N) (Fin N) ℝ} {S : Finset (Fin N)} {a γ : ℝ} (hs : Q.IsSymm)
    (hi : IsIdempotentElem Q) (hγ : 0 < γ) (ha : 2 * γ ≤ a) (hu : ∀ i ∈ S, |Q i i - a| < γ) {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ i, ∑ h, growth_E Q S a i h ^ (2 * m) ≤ (∑ i ∈ S, (Q i i - a) ^ (2 * m)) / (γ ^ 2) ^ (2 * m) := by
  refine (entry_power_bound hs hi (growth_theta Q S a) hm).trans ?_
  have h1 : ∑ l, growth_theta Q S a l ^ (2 * m) = ∑ l ∈ S, growth_theta Q S a l ^ (2 * m) :=
    (Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by
      unfold growth_theta
      split_ifs
      exact zero_pow (by omega)).symm
  rw [h1, Finset.sum_div]
  refine Finset.sum_le_sum fun l hl => ?_
  have hd := growth_diag_gt ha hu hl
  have ha0 : 0 < a := by linarith
  have hd0 : 0 < Q l l := hγ.trans hd
  have had : γ ^ 2 ≤ a * Q l l := by
    rw [sq]
    exact mul_le_mul (by linarith) hd.le hγ.le ha0.le
  have h2 : growth_theta Q S a l = (Q l l - a) / (a * Q l l) := by
    unfold growth_theta
    split_ifs
    field_simp
  have h3 : |growth_theta Q S a l| ≤ |Q l l - a| / γ ^ 2 := by
    rw [h2, abs_div, abs_of_pos (mul_pos ha0 hd0)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hγ 2) had
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 (2 * m)
  rwa [div_pow, (even_two_mul m).pow_abs, (even_two_mul m).pow_abs] at h4

/-- The sum of a row of squares of entries, over any set, is at most one. -/
theorem growth_row_sq {Q : Matrix (Fin N) (Fin N) ℝ} (hs : Q.IsSymm) (hi : IsIdempotentElem Q)
    (S : Finset (Fin N)) (i : Fin N) : ∑ l ∈ S, Q i l ^ 2 ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _).trans ?_
  rw [sum_row_sq hs hi]
  exact diag_le_one hs hi i

theorem growth_col_sq {Q : Matrix (Fin N) (Fin N) ℝ} (hs : Q.IsSymm) (hi : IsIdempotentElem Q)
    (S : Finset (Fin N)) (h : Fin N) : ∑ l ∈ S, Q l h ^ 2 ≤ 1 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) (growth_row_sq hs hi S h)
  rw [hs.apply h l]

/-- An 18th power of an entry off the diagonal; zero on the diagonal. -/
noncomputable def growth_f (Q : Matrix (Fin N) (Fin N) ℝ) (i h : Fin N) : ℝ := if i = h then 0 else Q i h ^ 18

theorem growth_f_nonneg (Q : Matrix (Fin N) (Fin N) ℝ) (i h : Fin N) : 0 ≤ growth_f Q i h := by
  unfold growth_f
  split_ifs
  · exact le_rfl
  · exact Even.pow_nonneg ⟨9, rfl⟩ _

theorem growth_sum_f (Q : Matrix (Fin N) (Fin N) ℝ) : ∑ i, ∑ h, growth_f Q i h = offErr Q := rfl

theorem growth_sum_f_sub (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) :
    ∑ i ∈ S, ∑ h ∈ S, growth_f Q i h ≤ offErr Q := by
  rw [← growth_sum_f]
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun i _ _ => Finset.sum_nonneg fun h _ => growth_f_nonneg Q i h)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun h _ _ => growth_f_nonneg Q i h

end SuccessivePivots

end
