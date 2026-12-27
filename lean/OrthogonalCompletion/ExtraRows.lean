module

public import OrthogonalCompletion.FastDirections
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Completing the observations to a square system

The rows of `M` can be completed by rows of `W` to a square matrix whose determinant is not much smaller than the Gram
determinant of `M`, if the columns of `W` are orthogonal and have the same length. The proof is an average over all choices
of rows of `W`, in the manner of the formula of Cauchy and Binet.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem exr_prod_sum {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1) (i j k l : Fin n) :
    ∑ a : Fin n × Fin n, (if a.2 = j then U a.1 i else 0) * (if a.2 = l then U a.1 k else 0) =
      (1 : Matrix (Fin n) (Fin n) ℝ) j l * (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
  rw [Fintype.sum_prod_type, ← congrFun (congrFun hU i) k, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), Matrix.one_apply, Matrix.transpose_apply]
  by_cases h : j = l
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]

theorem exr_delta_same {n : ℕ} (p q : SkewIndex n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.2 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.1 =
      if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h1 : p.1.1 = q.1.1
    · have h2 : p.1.2 ≠ q.1.2 := fun h2 => h (Subtype.ext (Prod.ext h1 h2))
      rw [Matrix.one_apply_ne h2, zero_mul]
    · rw [Matrix.one_apply_ne h1, mul_zero]

theorem exr_delta_cross {n : ℕ} (p q : SkewIndex n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.2 = 0 := by
  by_cases h1 : p.1.1 = q.1.2
  · have h2 : p.1.2 ≠ q.1.1 := by
      intro h2
      have hp := p.2
      have hq := q.2
      rw [h1, h2] at hp
      exact lt_asymm hp hq
    rw [Matrix.one_apply_ne h2, zero_mul]
  · rw [Matrix.one_apply_ne h1, mul_zero]

theorem exr_block {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1) :
    (frameBlock U).transpose * frameBlock U = (2 : ℝ) • 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply, frameBlock, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [exr_prod_sum hU, exr_prod_sum hU, exr_prod_sum hU, exr_prod_sum hU]
  have h1 := exr_delta_same p q
  have h2 := exr_delta_cross p q
  have h3 : (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.2 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.1 = 0 := by
    rw [mul_comm]
    exact h2
  have h4 : (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.2 =
      if p = q then 1 else 0 := by
    rw [mul_comm]
    exact h1
  rw [h1, h2, h3, h4]
  ring

/-- The columns of `frameMatrix U V` are orthogonal and their squared lengths are two. -/
theorem frameMatrix_gram {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1)
    (hV : V.transpose * V = 1) : (frameMatrix U V).transpose * frameMatrix U V = (2 : ℝ) • 1 := by
  unfold frameMatrix
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [exr_block hU, exr_block hV, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]

/-- The formula of Cauchy and Binet, over all choices of rows. -/
theorem exr_cauchy_binet {κ : Type*} [Fintype κ] [DecidableEq κ] {l : ℕ} (Y : Matrix κ (Fin l) ℝ) :
    ∑ f : Fin l → κ, (Y.submatrix f id).det ^ 2 = (l.factorial : ℝ) * (Y.transpose * Y).det := by
  have h1 : (Y.transpose * Y).det = ∑ f : Fin l → κ, (∏ i, Y (f i) i) * (Y.submatrix f id).det := by
    rw [Matrix.det_apply']
    have e : ∀ σ : Equiv.Perm (Fin l), ∏ i, (Y.transpose * Y) (σ i) i =
        ∑ f : Fin l → κ, ∏ i, (Y (f i) (σ i) * Y (f i) i) := by
      intro σ
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Fintype.prod_sum fun i x => Y x (σ i) * Y x i
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose (Y.submatrix f id), Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
    ring
  have h2 : ∀ σ : Equiv.Perm (Fin l), (Y.transpose * Y).det =
      ∑ f : Fin l → κ, (∏ i, Y (f (σ i)) i) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix f id).det) := by
    intro σ
    rw [h1]
    refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl κ)) _ _ fun f => ?_).symm
    have hf : Equiv.arrowCongr σ.symm (Equiv.refl κ) f = f ∘ σ := rfl
    rw [hf]
    have hs : Y.submatrix (f ∘ σ) id = (Y.submatrix f id).submatrix σ id := rfl
    rw [hs, Matrix.det_permute]
    rfl
  have h3 : ∀ f : Fin l → κ, (Y.submatrix f id).det =
      ∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Y (f (σ i)) i := by
    intro f
    rw [Matrix.det_apply']
    rfl
  have h4 : ∑ _σ : Equiv.Perm (Fin l), (Y.transpose * Y).det = (l.factorial : ℝ) * (Y.transpose * Y).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← h4, Finset.sum_congr rfl fun σ (_ : σ ∈ Finset.univ) => h2 σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sq]
  conv_lhs => arg 1; rw [h3 f]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- A basis of the kernel of `M`, as the columns of a matrix with positive Gram determinant. -/
theorem exr_kernel {R D : Type*} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D] {l : ℕ}
    (e : D ≃ R ⊕ Fin l) (M : Matrix R D ℝ) (hM : 0 < (M * M.transpose).det) :
    ∃ Q : Matrix D (Fin l) ℝ, M * Q = 0 ∧ 0 < (Q.transpose * Q).det := by
  have hrank : M.rank = Fintype.card R := by
    rw [← Matrix.rank_self_mul_transpose]
    exact Matrix.rank_of_det_ne_zero hM.ne'
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = l := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin] at h
    have h' : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card R := hrank
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker M.mulVecLin) hker
  let Q : Matrix D (Fin l) ℝ := Matrix.of fun d j => (b j : D → ℝ) d
  have hMQ : M * Q = 0 := by
    ext r j
    have h : M.mulVec (b j : D → ℝ) = 0 := (b j).2
    exact congrFun h r
  have hinj : ∀ v : Fin l → ℝ, Q.mulVec v = 0 → v = 0 := by
    intro v hv
    have h : ∑ j, v j • b j = 0 := by
      apply Subtype.ext
      funext d
      have hd := congrFun hv d
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hd
      rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply, ← hd]
      exact Finset.sum_congr rfl fun j _ => by rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v h j
  have hne : (Q.transpose * Q).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (hinj v (dotProduct_self_eq_zero.1 ?_))
    have h : v ⬝ᵥ (Q.transpose * Q).mulVec v = Q.mulVec v ⬝ᵥ Q.mulVec v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [← h, hv0, dotProduct_zero]
  have hpsd : (Q.transpose * Q).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  exact ⟨Q, hMQ, lt_of_le_of_ne hpsd.det_nonneg hne.symm⟩

/-- The determinant of the completed matrix in terms of the kernel of `M`. -/
theorem exr_det_stack {R κ D : Type*} [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq D] [Fintype D]
    {l : ℕ} (e : D ≃ R ⊕ Fin l) (M : Matrix R D ℝ) (W : Matrix κ D ℝ) (Q : Matrix D (Fin l) ℝ) (hQ : M * Q = 0)
    (hM : 0 < (M * M.transpose).det) (f : Fin l → κ) :
    (stackRows e M W f).det ^ 2 * (Q.transpose * Q).det =
      (M * M.transpose).det * ((W * Q).submatrix f id).det ^ 2 := by
  have hQt : Q.transpose * M.transpose = 0 := by
    rw [← Matrix.transpose_mul, hQ, Matrix.transpose_zero]
  have hWf : W.submatrix f id * Q = (W * Q).submatrix f id := by
    ext i j
    rfl
  set B : Matrix D (R ⊕ Fin l) ℝ := Matrix.fromCols M.transpose Q with hB
  set S : Matrix (R ⊕ Fin l) D ℝ := Matrix.fromRows M (W.submatrix f id) with hS
  have hstack : S.submatrix e id = stackRows e M W f := by
    ext d d'
    simp only [hS, stackRows, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    rcases e d with r | j <;> rfl
  have hprod : (stackRows e M W f).submatrix e.symm e.symm * B.submatrix e.symm id = S * B := by
    have h : (stackRows e M W f).submatrix e.symm e.symm = S.submatrix id e.symm := by
      rw [← hstack]
      ext i j
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
    rw [h, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have h1 : (stackRows e M W f).det * (B.submatrix e.symm id).det =
      (M * M.transpose).det * ((W * Q).submatrix f id).det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, hS, hB, Matrix.fromRows_mul_fromCols, hQ,
      Matrix.det_fromBlocks_zero₁₂, hWf] at h
    exact h
  have h2 : (B.submatrix e.symm id).det ^ 2 = (M * M.transpose).det * (Q.transpose * Q).det := by
    have h : (B.submatrix e.symm id).transpose * B.submatrix e.symm id = B.transpose * B := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, hB, Matrix.transpose_fromCols, Matrix.transpose_transpose,
      Matrix.fromRows_mul_fromCols, hQ, hQt, Matrix.det_fromBlocks_zero₁₂] at h'
    rw [hB]
    exact h'
  have h3 : (M * M.transpose).det * ((stackRows e M W f).det ^ 2 * (Q.transpose * Q).det) =
      (M * M.transpose).det * ((M * M.transpose).det * ((W * Q).submatrix f id).det ^ 2) := by
    have h := congrArg (fun x => x ^ 2) h1
    simp only [mul_pow] at h
    rw [h2] at h
    linear_combination h
  exact mul_left_cancel₀ hM.ne' h3

/-- There is a set `J` of rows of `W` such that the rows of `M` and those in `J`, in any order `f`, form a square matrix with
large determinant. -/
theorem exists_extra_rows {R κ D : Type*} [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ] [Fintype D]
    [DecidableEq D] {l : ℕ} (e : D ≃ R ⊕ Fin l) (M : Matrix R D ℝ) (W : Matrix κ D ℝ)
    (hW : W.transpose * W = (2 : ℝ) • 1) (hM : 0 < (M * M.transpose).det) :
    ∃ J : Finset κ, J.card = l ∧ ∀ f : Fin l → κ, Function.Injective f → (∀ j, f j ∈ J) →
      (M * M.transpose).det * Real.exp (-(Fintype.card κ : ℝ)) ≤ (stackRows e M W f).det ^ 2 := by
  obtain ⟨Q, hQ, hH⟩ := exr_kernel e M hM
  set Y : Matrix κ (Fin l) ℝ := W * Q with hY
  have hYY : Y.transpose * Y = (2 : ℝ) • (Q.transpose * Q) := by
    rw [hY, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W.transpose, hW, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have hdetY : (Y.transpose * Y).det = 2 ^ l * (Q.transpose * Q).det := by
    rw [hYY, Matrix.det_smul, Fintype.card_fin]
  have hsum : ∑ f : Fin l → κ, (Y.submatrix f id).det ^ 2 = (l.factorial : ℝ) * (2 ^ l * (Q.transpose * Q).det) := by
    rw [exr_cauchy_binet, hdetY]
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have hpos : (0 : ℝ) < (l.factorial : ℝ) * (2 ^ l * (Q.transpose * Q).det) := by
    have : (0 : ℝ) < 2 ^ l := by positivity
    exact mul_pos hfac (mul_pos this hH)
  have hne : (Finset.univ : Finset (Fin l → κ)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    exact hpos.ne hsum
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) ^ l := by
    have h : 0 < Fintype.card (Fin l → κ) := Finset.card_pos.2 hne
    rw [Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset (Fin l → κ)),
      (l.factorial : ℝ) * (2 ^ l * (Q.transpose * Q).det) / (Fintype.card κ : ℝ) ^ l ≤
        (Y.submatrix f₀ id).det ^ 2 := by
    refine Finset.exists_le_of_sum_le hne ?_
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, mul_div_cancel₀ _ hk.ne']
  have hdet₀ : (Y.submatrix f₀ id).det ≠ 0 := by
    intro h
    rw [h] at hf₀
    have : 0 < (l.factorial : ℝ) * (2 ^ l * (Q.transpose * Q).det) / (Fintype.card κ : ℝ) ^ l := div_pos hpos hk
    norm_num at hf₀
    linarith
  have hinj : Function.Injective f₀ := by
    intro i j hij
    by_contra h
    refine hdet₀ (Matrix.det_zero_of_row_eq h ?_)
    funext c
    simp only [Matrix.submatrix_apply, hij]
  refine ⟨Finset.univ.image f₀, ?_, fun f hf hmem => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · have hg : ∀ j, ∃ i, f₀ i = f j := by
      intro j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hmem j)
      exact ⟨i, hi⟩
    choose g hg using hg
    have hginj : Function.Injective g := by
      intro i j hij
      apply hf
      rw [← hg i, ← hg j, hij]
    let σ : Equiv.Perm (Fin l) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
    have hsub : Y.submatrix f id = (Y.submatrix f₀ id).submatrix σ id := by
      ext i c
      simp only [Matrix.submatrix_apply, id_eq]
      rw [← hg i]
      rfl
    have hsq : (Y.submatrix f id).det ^ 2 = (Y.submatrix f₀ id).det ^ 2 := by
      rw [hsub, Matrix.det_permute, mul_pow]
      have h : (((Equiv.Perm.sign σ : ℤ)) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
      rw [h, one_mul]
    have hstack := exr_det_stack e M W Q hQ hM f
    rw [← hY, hsq] at hstack
    have hexp : Real.exp (-(Fintype.card κ : ℝ)) * (Fintype.card κ : ℝ) ^ l ≤ l.factorial := by
      have h := Real.pow_div_factorial_le_exp (x := (Fintype.card κ : ℝ)) (Nat.cast_nonneg _) l
      rw [div_le_iff₀ hfac] at h
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h
    have h1 : Real.exp (-(Fintype.card κ : ℝ)) * (Q.transpose * Q).det ≤ (Y.submatrix f₀ id).det ^ 2 := by
      refine le_trans ?_ hf₀
      rw [le_div_iff₀ hk]
      have h2 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      calc Real.exp (-(Fintype.card κ : ℝ)) * (Q.transpose * Q).det * (Fintype.card κ : ℝ) ^ l
          = (Real.exp (-(Fintype.card κ : ℝ)) * (Fintype.card κ : ℝ) ^ l) * (1 * (Q.transpose * Q).det) := by
            ring
        _ ≤ (l.factorial : ℝ) * (2 ^ l * (Q.transpose * Q).det) :=
            mul_le_mul hexp (mul_le_mul_of_nonneg_right h2 hH.le) (by rw [one_mul]; exact hH.le) hfac.le
    have h3 : (M * M.transpose).det * Real.exp (-(Fintype.card κ : ℝ)) * (Q.transpose * Q).det ≤
        (stackRows e M W f).det ^ 2 * (Q.transpose * Q).det := by
      rw [hstack, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hM.le
    exact le_of_mul_le_mul_right h3 hH

end OrthogonalCompletion

end
