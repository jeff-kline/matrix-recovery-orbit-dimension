module

public import OrthogonalCompletion.OrbitDefs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The exponential of a skew-symmetric matrix

Helpers for `OrbitPath.lean`: the map `a ↦ exp (A - Aᵀ)` into the orthogonal group, its derivative, and the
derivative of `U X Vᵀ` in these coordinates.
-/

@[expose] public section

namespace OrthogonalCompletion

open scoped Matrix.Norms.Operator

/-- The skew-symmetric matrix `A - Aᵀ`, where `A` has the entries `a`. -/
def pa_skew (n : ℕ) : (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun a := Matrix.of (fun i j => a (i, j)) - (Matrix.of fun i j => a (i, j)).transpose
  map_add' a b := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.add_apply]
    ring
  map_smul' c a := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- `pa_skew` as a continuous linear map. -/
noncomputable def pa_K (n : ℕ) : (Fin n × Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (pa_skew n)

theorem pa_K_apply (n : ℕ) (a : Fin n × Fin n → ℝ) :
    pa_K n a = Matrix.of (fun i j => a (i, j)) - (Matrix.of fun i j => a (i, j)).transpose := rfl

theorem pa_K_transpose (n : ℕ) (a : Fin n × Fin n → ℝ) : (pa_K n a).transpose = -(pa_K n a) := by
  rw [pa_K_apply, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

/-- The exponential of `A - Aᵀ`. -/
noncomputable def pa_E (n : ℕ) (a : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (pa_K n a)

set_option backward.isDefEq.respectTransparency false in
theorem pa_E_orth (n : ℕ) (a : Fin n × Fin n → ℝ) : pa_E n a * (pa_E n a).transpose = 1 := by
  rw [pa_E, ← Matrix.exp_transpose, pa_K_transpose,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (pa_K n a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]

/-- The exponential of `A - Aᵀ` as an element of the orthogonal group. -/
noncomputable def pa_c (n : ℕ) (a : Fin n × Fin n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨pa_E n a, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (pa_E_orth n a)⟩

set_option backward.isDefEq.respectTransparency false in
theorem pa_E_contDiff (n : ℕ) : ContDiff ℝ 1 (pa_E n) := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.completeSpace ℝ _
  exact contDiff_iff_contDiffAt.2 fun x =>
    ((NormedSpace.exp_analytic (𝕂 := ℝ) (pa_K n x)).contDiffAt).comp x (pa_K n).contDiff.contDiffAt

theorem pa_c_continuous (n : ℕ) : Continuous (pa_c n) :=
  (pa_E_contDiff n).continuous.subtype_mk _

set_option backward.isDefEq.respectTransparency false in
theorem pa_E_zero (n : ℕ) : pa_E n 0 = 1 := by
  rw [pa_E, map_zero, NormedSpace.exp_zero]

theorem pa_c_zero (n : ℕ) : pa_c n 0 = 1 :=
  Subtype.ext (pa_E_zero n)

set_option backward.isDefEq.respectTransparency false in
theorem pa_E_fderiv_zero (n : ℕ) (h : Fin n × Fin n → ℝ) : fderiv ℝ (pa_E n) 0 h = pa_K n h := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.completeSpace ℝ _
  have h1 : HasFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (pa_K n 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have h2 : HasFDerivAt (pa_E n)
      ((1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ).comp (pa_K n)) 0 :=
    h1.comp 0 (pa_K n).hasFDerivAt
  rw [h2.fderiv]
  rfl

theorem pa_line {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (a h : P) :
    HasDerivAt (fun t : ℝ => a + t • h) h 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add a
  rw [one_smul] at h1
  exact h1

/-- The derivative along a line is the Fréchet derivative applied to the direction. -/
theorem pa_along {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → F} (hf : Differentiable ℝ f) (a h : P) :
    HasDerivAt (fun t : ℝ => f (a + t • h)) (fderiv ℝ f a h) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]
    exact (hf a).hasFDerivAt
  exact h1.comp_hasDerivAt 0 (pa_line a h)

theorem pa_E_hasDerivAt (n : ℕ) (a h : Fin n × Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => pa_E n (a + t • h)) (fderiv ℝ (pa_E n) a h) 0 :=
  pa_along ((pa_E_contDiff n).differentiable one_ne_zero) a h

/-- Transposition as a continuous linear map. -/
noncomputable def pa_T (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

theorem pa_T_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : pa_T n A = A.transpose := rfl

theorem pa_T_hasDerivAt (n : ℕ) (a h : Fin n × Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => pa_T n (pa_E n (a + t • h))) (pa_T n (fderiv ℝ (pa_E n) a h)) 0 :=
  (pa_T n).hasFDerivAt.comp_hasDerivAt 0 (pa_E_hasDerivAt n a h)

/-- The derivative of the exponential, times the transpose of the exponential, is skew-symmetric. -/
theorem pa_skew_deriv (n : ℕ) (a h : Fin n × Fin n → ℝ) :
    (fderiv ℝ (pa_E n) a h * (pa_E n a).transpose).transpose =
      -(fderiv ℝ (pa_E n) a h * (pa_E n a).transpose) := by
  have hprod := (pa_E_hasDerivAt n a h).mul (pa_T_hasDerivAt n a h)
  have hconst : ((fun t : ℝ => pa_E n (a + t • h)) * fun t : ℝ => pa_T n (pa_E n (a + t • h))) =
      fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) := funext fun t => pa_E_orth n (a + t • h)
  rw [hconst] at hprod
  have h0 := hprod.unique (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : Matrix (Fin n) (Fin n) ℝ)))
  simp only [zero_smul, add_zero, pa_T_apply] at h0
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right h0

/-- The matrix `c(p₁) X c(p₂)ᵀ`. -/
noncomputable def pa_G (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  pa_E n p.1 * X * pa_T n (pa_E n p.2)

theorem pa_G_contDiff (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (pa_G n X) :=
  (((pa_E_contDiff n).comp contDiff_fst).mul contDiff_const).mul
    ((pa_T n).contDiff.comp ((pa_E_contDiff n).comp contDiff_snd))

theorem pa_G_hasDerivAt (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (p h : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    HasDerivAt (fun t : ℝ => pa_G n X (p + t • h))
      (fderiv ℝ (pa_E n) p.1 h.1 * X * (pa_E n p.2).transpose +
        pa_E n p.1 * X * (fderiv ℝ (pa_E n) p.2 h.2).transpose) 0 := by
  have h1 := ((pa_E_hasDerivAt n p.1 h.1).mul_const X).mul (pa_T_hasDerivAt n p.2 h.2)
  simp only [zero_smul, add_zero] at h1
  exact h1

theorem pa_G_fderiv (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (p h : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    fderiv ℝ (pa_G n X) p h =
      fderiv ℝ (pa_E n) p.1 h.1 * X * (pa_E n p.2).transpose +
        pa_E n p.1 * X * (fderiv ℝ (pa_E n) p.2 h.2).transpose :=
  (pa_along ((pa_G_contDiff n X).differentiable one_ne_zero) p h).unique (pa_G_hasDerivAt n X p h)

theorem pa_half (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.transpose = -K) :
    (1 / 2 : ℝ) • K - ((1 / 2 : ℝ) • K).transpose = K := by
  rw [Matrix.transpose_smul, hK, smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

theorem pa_algebra {n : ℕ} (X C C' D D' : Matrix (Fin n) (Fin n) ℝ) (hC : C.transpose * C = 1)
    (hD : D.transpose * D = 1) (hK : (D' * D.transpose).transpose = -(D' * D.transpose)) :
    C' * C.transpose * (C * X * D.transpose) - C * X * D.transpose * (D' * D.transpose) =
      C' * X * D.transpose + C * X * D'.transpose := by
  have h1 : C' * C.transpose * (C * X * D.transpose) = C' * X * D.transpose := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C.transpose C, hC, Matrix.one_mul]
  have hK2 : D' * D.transpose = -(D * D'.transpose) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hK
    rw [hK, neg_neg]
  have h2 : C * X * D.transpose * (D' * D.transpose) = -(C * X * D'.transpose) := by
    rw [hK2, Matrix.mul_neg]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.transpose D, hD, Matrix.one_mul]
  rw [h1, h2, sub_neg_eq_add]

theorem pa_G_fderiv_mem (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (p h : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    fderiv ℝ (pa_G n X) p h ∈ LinearMap.range (tangentMap (pa_G n X p)) := by
  refine ⟨((1 / 2 : ℝ) • (fderiv ℝ (pa_E n) p.1 h.1 * (pa_E n p.1).transpose),
    (1 / 2 : ℝ) • (fderiv ℝ (pa_E n) p.2 h.2 * (pa_E n p.2).transpose)), ?_⟩
  have h1 := pa_half n _ (pa_skew_deriv n p.1 h.1)
  have h2 := pa_half n _ (pa_skew_deriv n p.2 h.2)
  have hC : (pa_E n p.1).transpose * pa_E n p.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (pa_c n p.1).2
  have hD : (pa_E n p.2).transpose * pa_E n p.2 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (pa_c n p.2).2
  have h3 := pa_algebra X (pa_E n p.1) (fderiv ℝ (pa_E n) p.1 h.1) (pa_E n p.2) (fderiv ℝ (pa_E n) p.2 h.2)
    hC hD (pa_skew_deriv n p.2 h.2)
  rw [pa_G_fderiv, ← h3]
  exact congrArg₂ (fun A B : Matrix (Fin n) (Fin n) ℝ => A * pa_G n X p - pa_G n X p * B) h1 h2

theorem pa_tangent_le (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (tangentMap X) ≤
      LinearMap.range (fderiv ℝ (pa_G n X) 0 :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
  rintro _ ⟨q, rfl⟩
  refine ⟨(fun a => q.1 a.1 a.2, fun a => q.2 a.1 a.2), ?_⟩
  change fderiv ℝ (pa_G n X) 0 (fun a => q.1 a.1 a.2, fun a => q.2 a.1 a.2) = tangentMap X q
  rw [pa_G_fderiv]
  simp only [Prod.fst_zero, Prod.snd_zero, pa_E_zero, pa_E_fderiv_zero, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul]
  change (q.1 - q.1.transpose) * X + X * (q.2 - q.2.transpose).transpose =
    (q.1 - q.1.transpose) * X - X * (q.2 - q.2.transpose)
  rw [Matrix.transpose_sub, Matrix.transpose_transpose, ← neg_sub q.2 q.2.transpose, Matrix.mul_neg,
    ← sub_eq_add_neg]

/-- The entries of a matrix, as a continuous linear map. -/
noncomputable def pa_L (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n × Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (entriesMap n)

theorem pa_path_contDiff (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (orbitPath (pa_c n) X) :=
  (pa_L n).contDiff.comp (pa_G_contDiff n X)

theorem pa_path_range (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    LinearMap.range (fderiv ℝ (orbitPath (pa_c n) X) p :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) =
      (LinearMap.range (fderiv ℝ (pa_G n X) p :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)).map (entriesMap n) := by
  have h : HasFDerivAt (orbitPath (pa_c n) X) ((pa_L n).comp (fderiv ℝ (pa_G n X) p)) p :=
    (pa_L n).hasFDerivAt.comp p (((pa_G_contDiff n X).differentiable one_ne_zero) p).hasFDerivAt
  rw [h.fderiv]
  exact LinearMap.range_comp _ (entriesMap n)

end OrthogonalCompletion

end
