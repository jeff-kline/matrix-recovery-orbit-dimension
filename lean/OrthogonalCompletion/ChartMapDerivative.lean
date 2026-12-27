module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.CayleyIdentity

/-!
# Derivatives of the Cayley transform in the coordinates above the diagonal

Helpers for `ChartMap.lean`: the products with a skew-symmetric matrix, the derivative of the Cayley transform, and the
determinant of the change from the coordinates to the tangent space.
-/

@[expose] public section

namespace OrthogonalCompletion

open scoped Matrix

variable {n : ℕ}

theorem cmp_sum_K (k : SkewIndex n → ℝ) (g : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, cvl_K n k i j * g i j = ∑ q, k q * (g q.1.1 q.1.2 - g q.1.2 q.1.1) := by
  have h : ∑ i, ∑ j, cvl_K n k i j * g i j =
      ∑ i, ∑ j, cvl_ext n k (i, j) * g i j - ∑ i, ∑ j, cvl_ext n k (i, j) * g j i := by
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cvl_K_apply, sub_mul]
  unfold cvl_ext at h
  rw [h, cvl_sum_ext k g, cvl_sum_ext k (fun i j => g j i), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => (mul_sub _ _ _).symm

theorem cmp_sandwich (U W : Matrix (Fin n) (Fin n) ℝ) (k : SkewIndex n → ℝ) (a b : Fin n) :
    (U * cvl_K n k * W) a b = ∑ q, (U a q.1.1 * W q.1.2 b - U a q.1.2 * W q.1.1 b) * k q := by
  have h : (U * cvl_K n k * W) a b = ∑ i, ∑ j, cvl_K n k i j * (U a i * W j b) := by
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, cmp_sum_K]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem cmp_frameBlock_mulVec (U : Matrix (Fin n) (Fin n) ℝ) (k : SkewIndex n → ℝ) (a : Fin n × Fin n) :
    (frameBlock U).mulVec k a = (U * cvl_K n k) a.1 a.2 := by
  have h : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = if j = i then 1 else 0 := by
    intro i j
    rw [Matrix.one_apply]
    simp only [eq_comm]
  rw [← Matrix.mul_one (U * cvl_K n k), cmp_sandwich]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [frameBlock, Matrix.of_apply, h, mul_ite, mul_one, mul_zero]

theorem cmp_frame_mulVec (U V : Matrix (Fin n) (Fin n) ℝ) (k : Coord n → ℝ) :
    (frameMatrix U V).mulVec k = pairEntry (U * cvl_K n (k ∘ Sum.inl)) (V * cvl_K n (k ∘ Sum.inr)) := by
  rw [frameMatrix, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  funext a
  cases a with
  | inl a => exact cmp_frameBlock_mulVec U _ a
  | inr a => exact cmp_frameBlock_mulVec V _ a

theorem cmp_tangent_mulVec (s : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) (k : Coord n → ℝ) (a : Fin n × Fin n) :
    (tangentMatrix s U V).mulVec k a =
      (U * cvl_K n (k ∘ Sum.inl) * Matrix.diagonal s * Vᵀ +
        U * Matrix.diagonal s * (V * cvl_K n (k ∘ Sum.inr))ᵀ) a.1 a.2 := by
  have h2 : U * Matrix.diagonal s * (V * cvl_K n (k ∘ Sum.inr))ᵀ =
      -(U * Matrix.diagonal s * cvl_K n (k ∘ Sum.inr) * Vᵀ) := by
    rw [Matrix.transpose_mul, cvl_K_skew, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (U * Matrix.diagonal s)]
  rw [Matrix.add_apply, h2, Matrix.neg_apply, Matrix.mul_assoc (U * cvl_K n (k ∘ Sum.inl)) (Matrix.diagonal s),
    cmp_sandwich, cmp_sandwich, ← Finset.sum_neg_distrib]
  change ∑ q, tangentMatrix s U V a q * k q = _
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [tangentMatrix, Matrix.of_apply, Sum.elim_inl, Matrix.diagonal_mul, Matrix.transpose_apply,
      Function.comp_apply]
    ring
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [tangentMatrix, Matrix.of_apply, Sum.elim_inr, Matrix.mul_diagonal, Matrix.transpose_apply,
      Function.comp_apply]
    ring

theorem cmp_stack_mulVec {R κ D : Type*} [Fintype D] {l : ℕ} (e : D ≃ R ⊕ Fin l) (M : Matrix R D ℝ)
    (W : Matrix κ D ℝ) (f : Fin l → κ) (v : D → ℝ) (d : D) :
    (stackRows e M W f).mulVec v d = Sum.elim (M.mulVec v) (fun j => W.mulVec v (f j)) (e d) := by
  change dotProduct (Sum.elim (fun r => M r) (fun j => W (f j)) (e d)) v =
    Sum.elim (M.mulVec v) (fun j => W.mulVec v (f j)) (e d)
  cases e d <;> rfl

theorem cmp_K_smul (c : ℝ) (a : SkewIndex n → ℝ) : cvl_K n (c • a) = c • cvl_K n a := by
  have h : cvl_ext n (c • a) = c • cvl_ext n a := by
    funext x
    by_cases hx : x.1 < x.2 <;> simp [cvl_ext, hx]
  rw [cvl_K, h, map_smul]
  rfl

theorem cmp_K_T (P : Matrix (Fin n) (Fin n) ℝ) (h : SkewIndex n → ℝ) :
    cvl_K n ((cvl_T P).mulVec h) = P * cvl_K n h * Pᵀ := by
  have hs : (P * cvl_K n h * Pᵀ)ᵀ = -(P * cvl_K n h * Pᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, cvl_K_skew, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have he : (cvl_T P).mulVec h = fun q => (P * cvl_K n h * Pᵀ) q.1.1 q.1.2 := funext fun q => cvl_sum_T n P h q
  rw [he]
  exact cvl_K_of_skew n _ hs

/-! The derivative of the Cayley transform. -/

theorem cmp_alg (K H D : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K)
    (h0 : D * (1 + K) + (1 - K) * (1 + K)⁻¹ * H = -H) :
    D = (1 - K) * (1 + K)⁻¹ * ((-2 : ℝ) • ((1 - K)⁻¹ * H * ((1 - K)⁻¹)ᵀ)) := by
  have hu : IsUnit (1 + K).det := cvl_unit K hK
  have hu' : IsUnit (1 - K).det := cvl_unit' K hK
  have ht : ((1 - K)⁻¹)ᵀ = (1 + K)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hK, sub_neg_eq_add]
  have hc : (1 - K) * (1 + K)⁻¹ * (1 - K)⁻¹ = (1 + K)⁻¹ := by
    have h1 : (1 + K)⁻¹ * (1 - K)⁻¹ = (1 - K)⁻¹ * (1 + K)⁻¹ := by
      have h2 : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by noncomm_ring
      rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, h2]
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.one_mul]
  have h2 : (1 - K) * (1 + K)⁻¹ * ((-2 : ℝ) • ((1 - K)⁻¹ * H * (1 + K)⁻¹)) =
      (-2 : ℝ) • ((1 + K)⁻¹ * H * (1 + K)⁻¹) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
  have h4 : D * (1 + K) = (-2 : ℝ) • ((1 + K)⁻¹ * H) := by
    rw [eq_sub_of_add_eq h0, cvl_two K hK, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    simp only [neg_smul, two_smul]
    abel
  have h5 : D = D * (1 + K) * (1 + K)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [ht, h2, h5, h4, Matrix.smul_mul]

/-- The matrix of the change from a direction `h` of the coordinates to the direction `k` with `c' h = c K(k)`. -/
noncomputable def cmp_M (a : SkewIndex n → ℝ) : Matrix (SkewIndex n) (SkewIndex n) ℝ :=
  (-2 : ℝ) • cvl_T (1 - cvl_K n a)⁻¹

theorem cmp_ext_line (a h : SkewIndex n → ℝ) (t : ℝ) :
    cvl_ext n (a + t • h) = cvl_ext n a + t • cvl_ext n h := by
  funext x
  by_cases hx : x.1 < x.2 <;> simp [cvl_ext, hx]

section

open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
theorem cmp_C_hasDerivAt (a h : SkewIndex n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cvl_C n (a + t • h) i j)
      ((cvl_C n a * cvl_K n ((cmp_M a).mulVec h)) i j) 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (cha_E n) (cvl_ext n a) (cvl_ext n h) := ⟨_, rfl⟩
  have hE : HasDerivAt (fun t : ℝ => cha_E n (cvl_ext n a + t • cvl_ext n h)) D 0 := by
    rw [hD]
    exact pa_along ((cha_E_contDiff n).differentiable one_ne_zero) (cvl_ext n a) (cvl_ext n h)
  have hK : HasDerivAt (fun t : ℝ => pa_K n (cvl_ext n a + t • cvl_ext n h)) (pa_K n (cvl_ext n h)) 0 :=
    (pa_K n).hasFDerivAt.comp_hasDerivAt 0 (pa_line _ _)
  have hprod := hE.mul (hK.const_add 1)
  have heq : ((fun t : ℝ => cha_E n (cvl_ext n a + t • cvl_ext n h)) *
        fun t : ℝ => 1 + pa_K n (cvl_ext n a + t • cvl_ext n h)) =
      fun t : ℝ => 1 - pa_K n (cvl_ext n a + t • cvl_ext n h) := funext fun t => cha_mul n _
  rw [heq] at hprod
  have h0 := hprod.unique (hK.const_sub 1)
  simp only [zero_smul, add_zero] at h0
  change D * (1 + cvl_K n a) + cvl_C n a * cvl_K n h = -cvl_K n h at h0
  rw [cvl_C_eq] at h0
  have hDv : D = cvl_C n a * cvl_K n ((cmp_M a).mulVec h) := by
    rw [cmp_M, Matrix.smul_mulVec, cmp_K_smul, cmp_K_T, cvl_C_eq]
    exact cmp_alg _ _ D (cvl_K_skew n a) h0
  have hent := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0 hE
  have hf : (fun t : ℝ => cvl_C n (a + t • h) i j) = fun t : ℝ => cha_E n (cvl_ext n a + t • cvl_ext n h) i j := by
    funext t
    rw [cvl_C, cmp_ext_line]
  rw [hf, ← hDv]
  exact hent

set_option backward.isDefEq.respectTransparency false in
theorem cmp_contDiff_entry (i j : Fin n) : ContDiff ℝ 1 (fun a : SkewIndex n → ℝ => cvl_C n a i j) :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff.comp
    ((cha_E_contDiff n).comp (LinearMap.toContinuousLinearMap (skewExtend n)).contDiff)

end

theorem cmp_contDiff_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (A : Matrix (Fin n) (Fin n) ℝ)
    (g : P → SkewIndex n → ℝ) (hg : ContDiff ℝ 1 g) (i j : Fin n) :
    ContDiff ℝ 1 (fun x => (A * cvl_C n (g x)) i j) := by
  change ContDiff ℝ 1 (fun x => ∑ m, A i m * cvl_C n (g x) m j)
  exact ContDiff.sum fun m _ => contDiff_const.mul ((cmp_contDiff_entry m j).comp hg)

theorem cmp_mul_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (a h : SkewIndex n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (A * cvl_C n (a + t • h)) i j)
      ((A * cvl_C n a * cvl_K n ((cmp_M a).mulVec h)) i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ∑ m, A i m * cvl_C n (a + t • h) m j)
      (∑ m, A i m * (cvl_C n a * cvl_K n ((cmp_M a).mulVec h)) m j) 0 :=
    HasDerivAt.fun_sum fun m _ => (cmp_C_hasDerivAt a h m j).const_mul _
  rw [Matrix.mul_assoc]
  exact h1

theorem cmp_prod_hasDerivAt (s : Fin n → ℝ) (U V : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (U' V' : Matrix (Fin n) (Fin n) ℝ) (hU : ∀ i j, HasDerivAt (fun t => U t i j) (U' i j) 0)
    (hV : ∀ i j, HasDerivAt (fun t => V t i j) (V' i j) 0) (i j : Fin n) :
    HasDerivAt (fun t => (U t * Matrix.diagonal s * (V t)ᵀ) i j)
      ((U' * Matrix.diagonal s * (V 0)ᵀ + U 0 * Matrix.diagonal s * V'ᵀ) i j) 0 := by
  have h : ∀ P Q : Matrix (Fin n) (Fin n) ℝ, (P * Matrix.diagonal s * Qᵀ) i j = ∑ m, P i m * s m * Q j m := by
    intro P Q
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [Matrix.add_apply, h, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun m _ => ((hU i m).mul_const (s m)).mul (hV j m)

/-! The determinant of the change of coordinates. -/

/-- The change of coordinates for a pair. -/
noncomputable def cmp_Ch (n : ℕ) (x : Coord n → ℝ) : Matrix (Coord n) (Coord n) ℝ :=
  Matrix.fromBlocks (cmp_M fun p => x (Sum.inl p)) 0 0 (cmp_M fun p => x (Sum.inr p))

theorem cmp_Ch_mulVec (x k : Coord n → ℝ) :
    (cmp_Ch n x).mulVec k = Sum.elim ((cmp_M fun p => x (Sum.inl p)).mulVec fun p => k (Sum.inl p))
      ((cmp_M fun p => x (Sum.inr p)).mulVec fun p => k (Sum.inr p)) := by
  rw [cmp_Ch, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rfl

theorem cmp_T_mul (Q P : Matrix (Fin n) (Fin n) ℝ) (hQP : Q * P = 1) : cvl_T Q * cvl_T P = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun h => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have h1 : cvl_K n ((cvl_T Q).mulVec ((cvl_T P).mulVec h)) = cvl_K n h := by
    rw [cmp_K_T, cmp_K_T]
    have h2 : Q * (P * cvl_K n h * Pᵀ) * Qᵀ = (Q * P) * cvl_K n h * (Q * P)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h2, hQP, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  funext q
  rw [← cvl_K_pos n ((cvl_T Q).mulVec ((cvl_T P).mulVec h)) q, h1, cvl_K_pos]

theorem cmp_size (a : SkewIndex n → ℝ) :
    ∑ i, ∑ j, (1 - cvl_K n a) i j ^ 2 = (n : ℝ) + 2 * ∑ p, a p ^ 2 := by
  have hs : ∀ i j, cvl_K n a j i = -cvl_K n a i j := fun i j => congrFun (congrFun (cvl_K_skew n a) i) j
  have h3 : ∀ i j, (1 - cvl_K n a) i j ^ 2 = (if i = j then (1 : ℝ) else 0) + cvl_K n a i j * cvl_K n a i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h00 : cvl_K n a i i = 0 := by linarith [hs i i]
      simp [h00]
    · simp [hij, sq]
  have h4 : ∑ i, ∑ j, cvl_K n a i j * cvl_K n a i j = 2 * ∑ p, a p ^ 2 := by
    rw [cmp_sum_K a fun i j => cvl_K n a i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hs q.1.1 q.1.2, cvl_K_pos]
    ring
  simp only [h3, Finset.sum_add_distrib, h4, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem cmp_T_bound (a : SkewIndex n → ℝ) (ha : 2 * ∑ p, a p ^ 2 ≤ n) :
    |(cvl_T (1 - cvl_K n a)).det| ≤ 4 ^ Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
  refine abs_det_le_pow _ (by norm_num) ?_
  rcases Nat.eq_zero_or_pos (Fintype.card {p : Fin n × Fin n // p.1 < p.2}) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    simp
  have hn : 2 ≤ n := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 h0
    have h1 : p.1.1.val < p.1.2.val := p.2
    have h2 := p.1.2.isLt
    omega
  have h3 := cvl_T_sq (1 - cvl_K n a)
  have h4 : ∑ i, ∑ j, (1 - cvl_K n a) i j ^ 2 ≤ 2 * (n : ℝ) := by
    rw [cmp_size]
    linarith
  have h5 : (0 : ℝ) ≤ ∑ i, ∑ j, (1 - cvl_K n a) i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h6 : (n : ℝ) * n ≤ n + 2 * (Fintype.card {p : Fin n × Fin n // p.1 < p.2} : ℝ) := by
    exact_mod_cast cvl_card n
  have h7 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine h3.trans ((pow_le_pow_left₀ h5 h4 2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) n)]

theorem cmp_M_det (a : SkewIndex n → ℝ) (ha : 2 * ∑ p, a p ^ 2 ≤ n) :
    1 ≤ 2 ^ Fintype.card (SkewIndex n) * |(cmp_M a).det| := by
  have h1 : (1 - cvl_K n a) * (1 - cvl_K n a)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (cvl_unit' _ (cvl_K_skew n a))
  have h2 := congrArg Matrix.det (cmp_T_mul _ _ h1)
  rw [Matrix.det_mul, Matrix.det_one] at h2
  have h3 := congrArg abs h2
  rw [abs_mul, abs_one] at h3
  have h4 := mul_le_mul_of_nonneg_right (cmp_T_bound a ha) (abs_nonneg (cvl_T (1 - cvl_K n a)⁻¹).det)
  rw [h3] at h4
  have h5 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [cmp_M, Matrix.det_smul, abs_mul, abs_pow, abs_neg, abs_two, ← mul_assoc, ← mul_pow, h5]
  exact h4

theorem cmp_card_le (n : ℕ) : 2 * Fintype.card (SkewIndex n) ≤ n ^ 2 := by
  have h := cvl_pairs (n := n) (fun _ _ => 1) fun _ _ => zero_le_one
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h1 : (Fintype.card (SkewIndex n) : ℝ) * 2 ≤ (n : ℝ) * n := by linarith
  have h2 : Fintype.card (SkewIndex n) * 2 ≤ n * n := by exact_mod_cast h1
  rw [sq]
  omega

theorem cmp_Ch_det (x : Coord n → ℝ) (h1 : 2 * ∑ p, x (Sum.inl p) ^ 2 ≤ n)
    (h2 : 2 * ∑ p, x (Sum.inr p) ^ 2 ≤ n) : 1 ≤ 2 ^ n ^ 2 * |(cmp_Ch n x).det| := by
  have h3 := cmp_M_det (fun p => x (Sum.inl p)) h1
  have h4 := cmp_M_det (fun p => x (Sum.inr p)) h2
  have h5 := one_le_mul_of_one_le_of_one_le h3 h4
  rw [mul_mul_mul_comm, ← pow_add, ← two_mul, ← abs_mul] at h5
  rw [cmp_Ch, Matrix.det_fromBlocks_zero₂₁]
  exact h5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (cmp_card_le n)) (abs_nonneg _))

end OrthogonalCompletion

end
