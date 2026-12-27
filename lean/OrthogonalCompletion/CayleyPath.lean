module

public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.OrbitPath
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

/-!
# The Cayley transform of a skew-symmetric matrix

Helpers for `OrbitChart.lean`: the map `a ↦ (1 - K) (1 + K)⁻¹` with `K = A - Aᵀ`, the derivative of `U X Vᵀ` in these
coordinates, and the fact that the coordinates cover a neighborhood of the identity.
-/

@[expose] public section

namespace OrthogonalCompletion

open Topology
open scoped Matrix.Norms.Operator

theorem cha_det {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.transpose = -K) : (1 + K).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : dotProduct v (K.mulVec v) = -dotProduct v (K.mulVec v) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, Matrix.neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have h2 : dotProduct v ((1 + K).mulVec v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at h2
  have h3 : dotProduct v v = 0 := by linarith
  exact hv0 (dotProduct_self_eq_zero.1 h3)

/-- The Cayley transform of `A - Aᵀ`. -/
noncomputable def cha_E (n : ℕ) (a : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - pa_K n a) * Ring.inverse (1 + pa_K n a)

theorem cha_E_eq (n : ℕ) (a : Fin n × Fin n → ℝ) : cha_E n a = (1 - pa_K n a) * (1 + pa_K n a)⁻¹ := by
  rw [cha_E, Matrix.nonsing_inv_eq_ringInverse]

theorem cha_unit (n : ℕ) (a : Fin n × Fin n → ℝ) : IsUnit (1 + pa_K n a).det :=
  isUnit_iff_ne_zero.2 (cha_det _ (pa_K_transpose n a))

theorem cha_mul (n : ℕ) (a : Fin n × Fin n → ℝ) : cha_E n a * (1 + pa_K n a) = 1 - pa_K n a := by
  rw [cha_E_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (cha_unit n a), Matrix.mul_one]

theorem cha_orth_aux {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.transpose = -K) :
    (1 - K) * (1 + K)⁻¹ * ((1 - K) * (1 + K)⁻¹).transpose = 1 := by
  have hP : IsUnit (1 + K).det := isUnit_iff_ne_zero.2 (cha_det _ hK)
  have hM : IsUnit (1 - K).det := by
    rw [sub_eq_add_neg]
    exact isUnit_iff_ne_zero.2 (cha_det _ (by rw [Matrix.transpose_neg, hK]))
  have h1 : (1 + K).transpose = 1 - K := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hK, ← sub_eq_add_neg]
  have h2 : (1 - K).transpose = 1 + K := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hK, sub_neg_eq_add]
  have hc : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by noncomm_ring
  have h3 : (1 + K)⁻¹ * (1 - K)⁻¹ = (1 - K)⁻¹ * (1 + K)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hc]
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1, h2, Matrix.mul_assoc,
    ← Matrix.mul_assoc (1 + K)⁻¹, h3, Matrix.mul_assoc (1 - K)⁻¹, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ hM]

theorem cha_E_orth (n : ℕ) (a : Fin n × Fin n → ℝ) : cha_E n a * (cha_E n a).transpose = 1 := by
  rw [cha_E_eq]
  exact cha_orth_aux _ (pa_K_transpose n a)

/-- The Cayley transform as an element of the orthogonal group. -/
noncomputable def cha_c (n : ℕ) (a : Fin n × Fin n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨cha_E n a, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (cha_E_orth n a)⟩

set_option backward.isDefEq.respectTransparency false in
theorem cha_E_contDiff (n : ℕ) : ContDiff ℝ 1 (cha_E n) := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.completeSpace ℝ _
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hu : IsUnit (1 + pa_K n x) := (Matrix.isUnit_iff_isUnit_det _).2 (cha_unit n x)
  obtain ⟨u, hu⟩ := hu
  have h1 := contDiffAt_ringInverse ℝ (n := 1) u
  rw [hu] at h1
  have h2 : ContDiffAt ℝ 1 (fun a => 1 + pa_K n a) x :=
    (contDiff_const.add (pa_K n).contDiff).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun a => 1 - pa_K n a) x :=
    (contDiff_const.sub (pa_K n).contDiff).contDiffAt
  have h4 : ContDiffAt ℝ 1 (fun a => Ring.inverse (1 + pa_K n a)) x :=
    ContDiffAt.comp (g := Ring.inverse) x h1 h2
  exact h3.mul h4

theorem cha_c_continuous (n : ℕ) : Continuous (cha_c n) :=
  (cha_E_contDiff n).continuous.subtype_mk _

set_option backward.isDefEq.respectTransparency false in
theorem cha_E_zero (n : ℕ) : cha_E n 0 = 1 := by
  rw [cha_E, map_zero, sub_zero, add_zero, Ring.inverse_one, mul_one]

theorem cha_c_zero (n : ℕ) : cha_c n 0 = 1 :=
  Subtype.ext (cha_E_zero n)

set_option backward.isDefEq.respectTransparency false in
theorem cha_E_fderiv_zero (n : ℕ) (h : Fin n × Fin n → ℝ) :
    fderiv ℝ (cha_E n) 0 h = -(pa_K n h) - pa_K n h := by
  have hE := pa_along ((cha_E_contDiff n).differentiable one_ne_zero) 0 h
  have hK : HasDerivAt (fun t : ℝ => pa_K n (0 + t • h)) (pa_K n h) 0 :=
    (pa_K n).hasFDerivAt.comp_hasDerivAt 0 (pa_line 0 h)
  have hprod := hE.mul (hK.const_add 1)
  have heq : ((fun t : ℝ => cha_E n (0 + t • h)) * fun t : ℝ => 1 + pa_K n (0 + t • h)) =
      fun t : ℝ => 1 - pa_K n (0 + t • h) := funext fun t => cha_mul n (0 + t • h)
  rw [heq] at hprod
  have h0 := hprod.unique (hK.const_sub 1)
  simp only [zero_smul, add_zero, map_zero, cha_E_zero, mul_one, one_mul] at h0
  exact eq_sub_of_add_eq h0

theorem cha_E_surj (n : ℕ) (q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ h : Fin n × Fin n → ℝ, fderiv ℝ (cha_E n) 0 h = q - q.transpose := by
  refine ⟨fun a => -(1 / 2 : ℝ) * q a.1 a.2, ?_⟩
  have hK : pa_K n (fun a => -(1 / 2 : ℝ) * q a.1 a.2) = -((1 / 2 : ℝ) • (q - q.transpose)) := by
    ext i j
    simp only [pa_K_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [cha_E_fderiv_zero, hK, neg_neg, sub_neg_eq_add, ← add_smul]
  norm_num

/-! Paths of orthogonal matrices. -/

section Path

variable {n : ℕ} (E : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)

theorem cha_path_hasDerivAt (hE : ContDiff ℝ 1 E) (a h : Fin n × Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => E (a + t • h)) (fderiv ℝ E a h) 0 :=
  pa_along (hE.differentiable one_ne_zero) a h

theorem cha_path_transpose_hasDerivAt (hE : ContDiff ℝ 1 E) (a h : Fin n × Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => pa_T n (E (a + t • h))) (pa_T n (fderiv ℝ E a h)) 0 :=
  (pa_T n).hasFDerivAt.comp_hasDerivAt 0 (cha_path_hasDerivAt E hE a h)

theorem cha_path_skew (hE : ContDiff ℝ 1 E) (horth : ∀ a, E a * (E a).transpose = 1) (a h : Fin n × Fin n → ℝ) :
    (fderiv ℝ E a h * (E a).transpose).transpose = -(fderiv ℝ E a h * (E a).transpose) := by
  have hprod := (cha_path_hasDerivAt E hE a h).mul (cha_path_transpose_hasDerivAt E hE a h)
  have hconst : ((fun t : ℝ => E (a + t • h)) * fun t : ℝ => pa_T n (E (a + t • h))) =
      fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) := funext fun t => horth (a + t • h)
  rw [hconst] at hprod
  have h0 := hprod.unique (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : Matrix (Fin n) (Fin n) ℝ)))
  simp only [zero_smul, add_zero, pa_T_apply] at h0
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right h0

/-- The matrix `E(p₁) X E(p₂)ᵀ`. -/
noncomputable def cha_G (X : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  E p.1 * X * pa_T n (E p.2)

theorem cha_G_contDiff (hE : ContDiff ℝ 1 E) (X : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (cha_G E X) :=
  ((hE.comp contDiff_fst).mul contDiff_const).mul ((pa_T n).contDiff.comp (hE.comp contDiff_snd))

theorem cha_G_fderiv (hE : ContDiff ℝ 1 E) (X : Matrix (Fin n) (Fin n) ℝ)
    (p h : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    fderiv ℝ (cha_G E X) p h =
      fderiv ℝ E p.1 h.1 * X * (E p.2).transpose + E p.1 * X * (fderiv ℝ E p.2 h.2).transpose := by
  have h1 := ((cha_path_hasDerivAt E hE p.1 h.1).mul_const X).mul (cha_path_transpose_hasDerivAt E hE p.2 h.2)
  simp only [zero_smul, add_zero] at h1
  exact (pa_along ((cha_G_contDiff E hE X).differentiable one_ne_zero) p h).unique h1

theorem cha_G_fderiv_mem (hE : ContDiff ℝ 1 E) (horth : ∀ a, E a * (E a).transpose = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) (p h : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    fderiv ℝ (cha_G E X) p h ∈ LinearMap.range (tangentMap (cha_G E X p)) := by
  refine ⟨((1 / 2 : ℝ) • (fderiv ℝ E p.1 h.1 * (E p.1).transpose),
    (1 / 2 : ℝ) • (fderiv ℝ E p.2 h.2 * (E p.2).transpose)), ?_⟩
  have h1 := pa_half n _ (cha_path_skew E hE horth p.1 h.1)
  have h2 := pa_half n _ (cha_path_skew E hE horth p.2 h.2)
  have hC : (E p.1).transpose * E p.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (horth p.1))
  have hD : (E p.2).transpose * E p.2 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (horth p.2))
  have h3 := pa_algebra X (E p.1) (fderiv ℝ E p.1 h.1) (E p.2) (fderiv ℝ E p.2 h.2)
    hC hD (cha_path_skew E hE horth p.2 h.2)
  rw [cha_G_fderiv E hE, ← h3]
  exact congrArg₂ (fun A B : Matrix (Fin n) (Fin n) ℝ => A * cha_G E X p - cha_G E X p * B) h1 h2

theorem cha_tangent_le (hE : ContDiff ℝ 1 E) (h0 : E 0 = 1)
    (hs : ∀ q : Matrix (Fin n) (Fin n) ℝ, ∃ h, fderiv ℝ E 0 h = q - q.transpose)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (tangentMap X) ≤
      LinearMap.range (fderiv ℝ (cha_G E X) 0 :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨a, ha⟩ := hs q.1
  obtain ⟨b, hb⟩ := hs q.2
  refine ⟨(a, b), ?_⟩
  change fderiv ℝ (cha_G E X) 0 (a, b) = tangentMap X q
  rw [cha_G_fderiv E hE]
  simp only [Prod.fst_zero, Prod.snd_zero, h0, ha, hb, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  change (q.1 - q.1.transpose) * X + X * (q.2 - q.2.transpose).transpose =
    (q.1 - q.1.transpose) * X - X * (q.2 - q.2.transpose)
  rw [Matrix.transpose_sub, Matrix.transpose_transpose, ← neg_sub q.2 q.2.transpose, Matrix.mul_neg,
    ← sub_eq_add_neg]

end Path

/-! The entries of `c(p₁) X c(p₂)ᵀ`. -/

theorem cha_path_contDiff (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (orbitPath (cha_c n) X) :=
  (pa_L n).contDiff.comp (cha_G_contDiff _ (cha_E_contDiff n) X)

theorem cha_path_range (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) :
    LinearMap.range (fderiv ℝ (orbitPath (cha_c n) X) p :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) =
      (LinearMap.range (fderiv ℝ (cha_G (cha_E n) X) p :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)).map (entriesMap n) := by
  have h : HasFDerivAt (orbitPath (cha_c n) X) ((pa_L n).comp (fderiv ℝ (cha_G (cha_E n) X) p)) p :=
    (pa_L n).hasFDerivAt.comp p
      (((cha_G_contDiff _ (cha_E_contDiff n) X).differentiable one_ne_zero) p).hasFDerivAt
  rw [h.fderiv]
  exact LinearMap.range_comp _ (entriesMap n)

/-! The coordinates cover a neighborhood of the identity. -/

/-- The inverse of the Cayley transform, as a skew-symmetric matrix. -/
theorem cha_inverse {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : U.transpose * U = 1) (hd : (1 + U).det ≠ 0) :
    ((1 - U) * (1 + U)⁻¹).transpose = -((1 - U) * (1 + U)⁻¹) ∧
      U * (1 + (1 - U) * (1 + U)⁻¹) = 1 - (1 - U) * (1 + U)⁻¹ := by
  have hu : IsUnit (1 + U).det := isUnit_iff_ne_zero.2 hd
  have h1 : (1 + U).transpose = 1 + U.transpose := by rw [Matrix.transpose_add, Matrix.transpose_one]
  have hut : IsUnit (1 + U.transpose).det := by rw [← h1, Matrix.det_transpose]; exact hu
  constructor
  · have h2 : (1 - U.transpose) * (1 + U) = -((1 + U.transpose) * (1 - U)) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hU]
      abel
    have h3 : (1 + U.transpose)⁻¹ * (1 - U.transpose) = -((1 - U) * (1 + U)⁻¹) := by
      have h4 := congrArg (fun M => (1 + U.transpose)⁻¹ * M * (1 + U)⁻¹) h2
      simp only [Matrix.mul_neg, Matrix.neg_mul] at h4
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (1 + U), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
        ← Matrix.mul_assoc _ (1 + U.transpose), Matrix.nonsing_inv_mul _ hut, Matrix.one_mul] at h4
      exact h4
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1, Matrix.transpose_sub, Matrix.transpose_one, h3]
  · have h5 : (1 + U) * (1 + U)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    have e1 : 1 + (1 - U) * (1 + U)⁻¹ = ((1 + U) + (1 - U)) * (1 + U)⁻¹ := by rw [Matrix.add_mul, h5]
    have e2 : 1 - (1 - U) * (1 + U)⁻¹ = ((1 + U) - (1 - U)) * (1 + U)⁻¹ := by rw [Matrix.sub_mul (1 + U) (1 - U), h5]
    have e3 : (1 + U) + (1 - U) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [two_smul]; abel
    have e4 : (1 + U) - (1 - U) = (2 : ℝ) • U := by
      rw [two_smul]; abel
    rw [e1, e2, e3, e4, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

theorem cha_nbhd (n : ℕ) (N : Set (Fin n × Fin n → ℝ)) (hN : N ∈ 𝓝 (0 : Fin n × Fin n → ℝ)) :
    cha_c n '' N ∈ 𝓝 (1 : Matrix.orthogonalGroup (Fin n) ℝ) := by
  obtain ⟨g, hg⟩ : ∃ g : Matrix.orthogonalGroup (Fin n) ℝ → Fin n × Fin n → ℝ,
      g = fun U a => (1 / 2 : ℝ) * ((1 - U.1) * (1 + U.1)⁻¹) a.1 a.2 := ⟨_, rfl⟩
  have hdet : Continuous fun U : Matrix.orthogonalGroup (Fin n) ℝ => (1 + U.1).det :=
    (continuous_const.add continuous_subtype_val).matrix_det
  have h11 : (1 + (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
    rw [← two_smul ℝ, Matrix.det_smul, Matrix.det_one, mul_one]
    positivity
  have hV : {U : Matrix.orthogonalGroup (Fin n) ℝ | (1 + U.1).det ≠ 0} ∈ 𝓝 1 :=
    (isOpen_ne_fun hdet continuous_const).mem_nhds h11
  have hinv : ContinuousAt (fun U : Matrix.orthogonalGroup (Fin n) ℝ => (1 + U.1)⁻¹) 1 := by
    have h1 : ContinuousAt Inv.inv (1 + (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ h11
    have h2 : ContinuousAt (fun U : Matrix.orthogonalGroup (Fin n) ℝ => 1 + U.1) 1 :=
      (continuous_const.add continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (g := Inv.inv) h1 h2
  have hprod : ContinuousAt (fun U : Matrix.orthogonalGroup (Fin n) ℝ => (1 - U.1) * (1 + U.1)⁻¹) 1 :=
    (continuous_const.sub continuous_subtype_val).continuousAt.mul hinv
  have hgc : ContinuousAt g 1 := by
    rw [hg]
    refine continuousAt_pi.2 fun a => continuousAt_const.mul ?_
    have he : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M a.1 a.2 := continuous_id.matrix_elem a.1 a.2
    exact he.continuousAt.comp hprod
  have hg0 : g 1 = 0 := by
    rw [hg]
    funext a
    change (1 / 2 : ℝ) * ((1 - (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) a.1 a.2 = 0
    rw [sub_self, Matrix.zero_mul, Matrix.zero_apply, mul_zero]
  have hpre : g ⁻¹' N ∈ 𝓝 1 := hgc.preimage_mem_nhds (by rwa [hg0])
  refine Filter.mem_of_superset (Filter.inter_mem hpre hV) fun U hU => ⟨g U, hU.1, ?_⟩
  have hUo : U.1.transpose * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
  obtain ⟨hskew, hmul⟩ := cha_inverse U.1 hUo hU.2
  have hK : pa_K n (g U) = (1 - U.1) * (1 + U.1)⁻¹ := by
    refine Eq.trans ?_ (pa_half n _ hskew)
    rw [hg]
    ext i j
    simp only [pa_K_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  apply Subtype.ext
  change cha_E n (g U) = U.1
  have hu := cha_unit n (g U)
  have h1 : cha_E n (g U) * (1 + pa_K n (g U)) = U.1 * (1 + pa_K n (g U)) := by
    rw [cha_mul, hK]
    exact hmul.symm
  have h2 := congrArg (fun M => M * (1 + pa_K n (g U))⁻¹) h1
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h2
  exact h2

end OrthogonalCompletion

end
