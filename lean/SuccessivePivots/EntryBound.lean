module

public import SuccessivePivots.Elimination

/-!
# Successive pivots: a bound on the powers of the entries of `Q diag(θ) Q`
-/

@[expose] public section

namespace SuccessivePivots

variable {n : Type*} [Fintype n]

/-- Jensen's inequality for the `m`-th power with weights of total mass at most one. -/
theorem subweighted_pow_le (w y : n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1) (hy : ∀ i, 0 ≤ y i) {m : ℕ}
    (hm : 1 ≤ m) : (∑ i, w i * y i) ^ m ≤ ∑ i, w i * y i ^ m := by
  have hm0 : m ≠ 0 := by omega
  -- the missing weight is put on an extra point with value zero
  have h1 : ∀ o ∈ (Finset.univ : Finset (Option n)), 0 ≤ o.elim (1 - ∑ i, w i) w := by
    rintro (_ | i) _
    · exact sub_nonneg.2 hw1
    · exact hw i
  have h2 : ∑ o : Option n, o.elim (1 - ∑ i, w i) w = 1 := by
    simp [Fintype.sum_option]
  have h3 : ∀ o ∈ (Finset.univ : Finset (Option n)), 0 ≤ o.elim 0 y := by
    rintro (_ | i) _
    · exact le_rfl
    · exact hy i
  have := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun o : Option n => o.elim (1 - ∑ i, w i) w)
    (fun o : Option n => o.elim 0 y) h1 h2 h3 m
  simpa [Fintype.sum_option, zero_pow hm0] using this

/-- A sum of `m`-th powers of nonnegative numbers is at most the `m`-th power of their sum. -/
theorem sum_pow_le_pow_of_nonneg (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i, f i ^ m ≤ (∑ i, f i) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  calc ∑ i, f i ^ (k + 1) ≤ ∑ i, (∑ j, f j) ^ k * f i := Finset.sum_le_sum fun i _ => by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hf i) (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) k) (hf i)
    _ = (∑ i, f i) ^ (k + 1) := by rw [← Finset.mul_sum, pow_succ]

variable {Q : Matrix n n ℝ}

/-- A symmetric idempotent real matrix does not increase the sum of squares. -/
theorem sum_mulVec_sq_le (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (x : n → ℝ) :
    ∑ i, (∑ l, Q i l * x l) ^ 2 ≤ ∑ l, x l ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : n → ℝ, y = Q.mulVec x := ⟨_, rfl⟩
  have hy' : ∀ i, ∑ l, Q i l * x l = y i := fun i => by rw [hy]; rfl
  have hyy : ∀ l, ∑ i, Q l i * y i = y l := fun l => by
    have h : Q.mulVec (Q.mulVec x) = Q.mulVec x := by rw [Matrix.mulVec_mulVec, hi.eq]
    rw [← hy] at h
    exact congrFun h l
  simp only [hy']
  have h1 : ∑ i, y i ^ 2 = ∑ l, x l * y l := by
    calc ∑ i, y i ^ 2 = ∑ i, ∑ l, Q i l * x l * y i := Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_mul, hy', sq]
      _ = ∑ l, ∑ i, Q i l * x l * y i := Finset.sum_comm
      _ = ∑ l, x l * y l := Finset.sum_congr rfl fun l _ => by
          rw [← hyy l, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hs.apply l i]
          ring
  have h0 : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem entry_power_bound (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (θ : n → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i, ∑ h, (∑ l, Q i l * θ l * Q l h) ^ (2 * m) ≤ ∑ l, θ l ^ (2 * m) := by
  have hsym : ∀ h, ∑ l, Q l h ^ 2 = Q h h := fun h => by
    rw [← sum_row_sq hs hi h]
    exact Finset.sum_congr rfl fun l _ => by rw [hs.apply h l]
  have hcol : ∀ h, ∑ i, (∑ l, Q i l * θ l * Q l h) ^ (2 * m) ≤ ∑ l, Q l h ^ 2 * θ l ^ (2 * m) := fun h => by
    have hw : ∑ l, Q l h ^ 2 ≤ 1 := (hsym h).le.trans (diag_le_one hs hi h)
    calc ∑ i, (∑ l, Q i l * θ l * Q l h) ^ (2 * m)
        = ∑ i, ((∑ l, Q i l * (θ l * Q l h)) ^ 2) ^ m := Finset.sum_congr rfl fun i _ => by
          rw [pow_mul]
          simp only [mul_assoc]
      _ ≤ (∑ i, (∑ l, Q i l * (θ l * Q l h)) ^ 2) ^ m :=
          sum_pow_le_pow_of_nonneg _ (fun _ => sq_nonneg _) hm
      _ ≤ (∑ l, (θ l * Q l h) ^ 2) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_mulVec_sq_le hs hi _) m
      _ = (∑ l, Q l h ^ 2 * θ l ^ 2) ^ m := by
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ l, Q l h ^ 2 * (θ l ^ 2) ^ m :=
          subweighted_pow_le _ _ (fun _ => sq_nonneg _) hw (fun _ => sq_nonneg _) hm
      _ = ∑ l, Q l h ^ 2 * θ l ^ (2 * m) := by simp only [pow_mul]
  rw [Finset.sum_comm]
  calc ∑ h, ∑ i, (∑ l, Q i l * θ l * Q l h) ^ (2 * m)
      ≤ ∑ h, ∑ l, Q l h ^ 2 * θ l ^ (2 * m) := Finset.sum_le_sum fun h _ => hcol h
    _ = ∑ l, ∑ h, Q l h ^ 2 * θ l ^ (2 * m) := Finset.sum_comm
    _ ≤ ∑ l, θ l ^ (2 * m) := Finset.sum_le_sum fun l _ => by
        rw [← Finset.sum_mul, sum_row_sq hs hi l]
        exact mul_le_of_le_one_left (by rw [pow_mul]; positivity) (diag_le_one hs hi l)

end SuccessivePivots

end
