module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.CayleyIdentity

/-!
# Sums of squares of the entries, and contracting skew-symmetric matrices
-/

@[expose] public section

namespace OrthogonalCompletion

variable {n : ℕ}

/-- The sum of the squares of the entries. -/
def nbp_sq (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem nbp_sq_transpose (M : Matrix (Fin n) (Fin n) ℝ) : nbp_sq M.transpose = nbp_sq M := by
  unfold nbp_sq
  rw [Finset.sum_comm]
  rfl

theorem nbp_sq_cols (M : Matrix (Fin n) (Fin n) ℝ) :
    nbp_sq M = ∑ j, dotProduct (fun i => M i j) (fun i => M i j) := by
  unfold nbp_sq dotProduct
  rw [Finset.sum_comm]
  simp only [sq]

theorem nbp_sq_sub_comm (M N : Matrix (Fin n) (Fin n) ℝ) : nbp_sq (M - N) = nbp_sq (N - M) := by
  unfold nbp_sq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  ring

theorem nbp_sq_two (M : Matrix (Fin n) (Fin n) ℝ) : nbp_sq ((2 : ℝ) • M) = 4 * nbp_sq M := by
  unfold nbp_sq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

theorem nbp_sq_mul_le (N M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (h : ∀ v : Fin n → ℝ, dotProduct (N.mulVec v) (N.mulVec v) ≤ c * dotProduct v v) :
    nbp_sq (N * M) ≤ c * nbp_sq M := by
  rw [nbp_sq_cols, nbp_sq_cols, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h fun i => M i j

theorem nbp_dot_orth (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.transpose * W = 1) (v : Fin n → ℝ) :
    dotProduct (W.mulVec v) (W.mulVec v) = dotProduct v v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]

theorem nbp_sq_orth_left (U M : Matrix (Fin n) (Fin n) ℝ) (hU : U.transpose * U = 1) : nbp_sq (U * M) = nbp_sq M := by
  rw [nbp_sq_cols, nbp_sq_cols]
  exact Finset.sum_congr rfl fun j _ => nbp_dot_orth U hU fun i => M i j

theorem nbp_sq_orth_right (V M : Matrix (Fin n) (Fin n) ℝ) (hV : V.transpose * V = 1) :
    nbp_sq (M * V.transpose) = nbp_sq M := by
  rw [← nbp_sq_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, nbp_sq_orth_left V _ hV,
    nbp_sq_transpose]

theorem nbp_dot_add (v w : Fin n → ℝ) : dotProduct (v + w) (v + w) ≤ 2 * dotProduct v v + 2 * dotProduct w w := by
  unfold dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (v i - w i)]

theorem nbp_one_add (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ v : Fin n → ℝ, dotProduct (A.mulVec v) (A.mulVec v) ≤ dotProduct v v) (v : Fin n → ℝ) :
    dotProduct ((1 + A).mulVec v) ((1 + A).mulVec v) ≤ 4 * dotProduct v v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have h1 := nbp_dot_add v (A.mulVec v)
  have h2 := hA v
  linarith

theorem nbp_sq_one_add_left (A Z : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ v : Fin n → ℝ, dotProduct (A.mulVec v) (A.mulVec v) ≤ dotProduct v v) :
    nbp_sq ((1 + A) * Z) ≤ 4 * nbp_sq Z :=
  nbp_sq_mul_le _ _ _ (nbp_one_add A hA)

theorem nbp_sq_one_add_right (B Z : Matrix (Fin n) (Fin n) ℝ) (hB : B.transpose = -B)
    (hc : ∀ v : Fin n → ℝ, dotProduct (B.mulVec v) (B.mulVec v) ≤ dotProduct v v) :
    nbp_sq (Z * (1 + B)) ≤ 4 * nbp_sq Z := by
  have h : (Z * (1 + B)).transpose = (1 + -B) * Z.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hB]
  rw [← nbp_sq_transpose, h, ← nbp_sq_transpose Z]
  refine nbp_sq_one_add_left _ _ fun v => ?_
  rw [Matrix.neg_mulVec, neg_dotProduct_neg]
  exact hc v

theorem nbp_sq_inv_right (A M : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    nbp_sq (M * (1 + A)⁻¹) ≤ nbp_sq M := by
  have h : (M * (1 + A)⁻¹).transpose = (1 + -A)⁻¹ * M.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hA]
  have hA' : (-A).transpose = -(-A) := by rw [Matrix.transpose_neg, hA]
  rw [← nbp_sq_transpose, h, ← nbp_sq_transpose M]
  exact cvl_frob (-A) M.transpose hA'

theorem nbp_sq_cayley_sub (a a' : SkewIndex n → ℝ) :
    nbp_sq (cvl_C n a - cvl_C n a') ≤ 4 * nbp_sq (cvl_K n a - cvl_K n a') := by
  have hA := cvl_K_skew n a
  have hA' := cvl_K_skew n a'
  rw [cvl_C_eq, cvl_C_eq, cvl_sub _ _ hA' hA, nbp_sq_two, nbp_sq_sub_comm (cvl_K n a)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (nbp_sq_inv_right _ _ hA).trans ?_
  exact cvl_frob _ _ hA'

theorem nbp_sq_K (a : SkewIndex n → ℝ) : nbp_sq (cvl_K n a) = 2 * ∑ p, a p ^ 2 := by
  have h1 : ∀ i j, cvl_K n a i j ^ 2 = cvl_ext n a (i, j) ^ 2 + cvl_ext n a (j, i) ^ 2 := by
    intro i j
    have h0 : cvl_ext n a (i, j) * cvl_ext n a (j, i) = 0 := by
      by_cases h : i < j
      · have : cvl_ext n a (j, i) = 0 := dite_eq_right (not_lt.2 (le_of_lt h))
        rw [this, mul_zero]
      · have : cvl_ext n a (i, j) = 0 := dite_eq_right h
        rw [this, zero_mul]
    rw [cvl_K_apply]
    linear_combination (-2 : ℝ) * h0
  have h2 : ∑ i, ∑ j, cvl_ext n a (i, j) ^ 2 = ∑ p, a p ^ 2 := by
    have h3 := cvl_sum_ext a (fun k l => cvl_ext n a (k, l))
    have h4 : ∑ i, ∑ j, cvl_ext n a (i, j) ^ 2 =
        ∑ k, ∑ l, (if h : k < l then a ⟨(k, l), h⟩ else 0) * cvl_ext n a (k, l) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    rw [h4, h3]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h5 : cvl_ext n a (q.1.1, q.1.2) = a q := dite_eq_left q.2
    rw [h5, sq]
  have h6 : ∑ i, ∑ j, cvl_ext n a (j, i) ^ 2 = ∑ p, a p ^ 2 := by
    rw [Finset.sum_comm]
    exact h2
  unfold nbp_sq
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, h6, two_mul]

end OrthogonalCompletion

end
