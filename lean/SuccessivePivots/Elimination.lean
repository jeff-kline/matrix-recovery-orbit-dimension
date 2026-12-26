module

public import SuccessivePivots.Defs

/-!
# Successive pivots: eliminating one coordinate

The update `elim Q l` subtracts from `Q` the projection onto the line of `Q e_l`, and elementary facts on the rows
of a symmetric idempotent real matrix.
-/

@[expose] public section

namespace SuccessivePivots

variable {n : Type*} {Q : Matrix n n ℝ}

/-- Delete coordinate `l`: subtract the projection onto the line of `Q e_l`. Row and column `l` become zero. -/
noncomputable def elim (Q : Matrix n n ℝ) (l : n) : Matrix n n ℝ :=
  Matrix.of fun i h => Q i h - Q i l * Q l h / Q l l

theorem elim_apply (Q : Matrix n n ℝ) (l i h : n) : elim Q l i h = Q i h - Q i l * Q l h / Q l l := rfl

theorem elim_isSymm (hs : Q.IsSymm) (l : n) : (elim Q l).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [elim_apply, elim_apply, hs.apply i j, hs.apply l j, hs.apply i l]
  ring

theorem elim_row_self {l : n} (hl : Q l l ≠ 0) (h : n) : elim Q l l h = 0 := by
  rw [elim_apply, mul_div_cancel_left₀ _ hl, sub_self]

theorem elim_col_self {l : n} (hl : Q l l ≠ 0) (i : n) : elim Q l i l = 0 := by
  rw [elim_apply, mul_div_cancel_right₀ _ hl, sub_self]

theorem elim_row_of_zero {i : n} (hz : ∀ h, Q i h = 0) (l h : n) : elim Q l i h = 0 := by
  rw [elim_apply, hz h, hz l, zero_mul, zero_div, sub_zero]

variable [Fintype n]

theorem elim_isIdempotentElem (hs : Q.IsSymm) (hi : IsIdempotentElem Q) {l : n} (hl : Q l l ≠ 0) :
    IsIdempotentElem (elim Q l) := by
  have hmul : ∀ a b, ∑ m, Q a m * Q m b = Q a b := fun a b => by
    have h := congrFun (congrFun hi.eq a) b
    rwa [Matrix.mul_apply] at h
  show elim Q l * elim Q l = elim Q l
  ext i h
  have key : ∑ m, elim Q l i m * elim Q l m h =
      ∑ m, Q i m * Q m h - (Q l h / Q l l) * ∑ m, Q i m * Q m l
        - (Q i l / Q l l) * ∑ m, Q l m * Q m h + (Q i l * Q l h / (Q l l) ^ 2) * ∑ m, Q l m * Q m l := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [elim_apply, hs.apply l m]
    ring
  have hd : Q i l * Q l h / (Q l l) ^ 2 * Q l l = Q i l * Q l h / Q l l := by field_simp
  rw [Matrix.mul_apply, key, hmul i h, hmul i l, hmul l h, hmul l l, hd, elim_apply]
  ring

theorem sum_row_sq (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (i : n) : ∑ h, Q i h ^ 2 = Q i i := by
  have h := congrFun (congrFun hi.eq i) i
  rw [Matrix.mul_apply] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs.apply i j, sq]

theorem diag_nonneg (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (i : n) : 0 ≤ Q i i := by
  rw [← sum_row_sq hs hi i]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_diag (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (i h : n) : Q i h ^ 2 ≤ Q i i := by
  rw [← sum_row_sq hs hi i]
  exact Finset.single_le_sum (f := fun h => Q i h ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ h)

theorem diag_le_one (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (i : n) : Q i i ≤ 1 := by
  have h1 := sq_le_diag hs hi i i
  have h0 := diag_nonneg hs hi i
  nlinarith

theorem entry_sq_le_one (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (i h : n) : Q i h ^ 2 ≤ 1 :=
  (sq_le_diag hs hi i h).trans (diag_le_one hs hi i)

theorem sum_row_pow_le_one (hs : Q.IsSymm) (hi : IsIdempotentElem Q) (i : n) {m : ℕ} (hm : 1 ≤ m) :
    ∑ h, Q i h ^ (2 * m) ≤ 1 := by
  calc ∑ h, Q i h ^ (2 * m) ≤ ∑ h, Q i h ^ 2 := Finset.sum_le_sum fun h _ => by
        rw [pow_mul]
        exact pow_le_of_le_one (sq_nonneg _) (entry_sq_le_one hs hi i h) (by omega)
    _ = Q i i := sum_row_sq hs hi i
    _ ≤ 1 := diag_le_one hs hi i

end SuccessivePivots

end
