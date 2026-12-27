module

public import OrthogonalCompletion.CayleyIdentity
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The derivative of the change of coordinates

Helpers for `CayleyVolume.lean`: for an orthogonal matrix `h`, the coordinates `b` with `c b = c e * h` as a function
of `e`, and its derivative.
-/

@[expose] public section

namespace OrthogonalCompletion

open Topology Asymptotics

variable (n : ℕ)

/-- The inverse Cayley transform of `c e * h`. -/
noncomputable def cvl_G (h : Matrix (Fin n) (Fin n) ℝ) (e : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - cvl_C n e * h) * (1 + cvl_C n e * h)⁻¹

theorem cvl_C_det (b : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : (1 + cvl_C n b).det ≠ 0 := by
  have h : 1 + cvl_C n b = (2 : ℝ) • (1 + cvl_K n b)⁻¹ := by
    rw [cvl_C_eq, cvl_two _ (cvl_K_skew n b), add_sub_cancel]
  rw [h, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Matrix.isUnit_nonsing_inv_det _ (cvl_unit _ (cvl_K_skew n b))).ne_zero

theorem cvl_G_eq (h : Matrix (Fin n) (Fin n) ℝ) (e b : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    (hc : cvl_C n b = cvl_C n e * h) : cvl_G n h e = cvl_K n b := by
  have hu : IsUnit (1 + cvl_C n b).det := isUnit_iff_ne_zero.2 (cvl_C_det n b)
  have h1 : cvl_K n b * (1 + cvl_C n b) = 1 - cvl_C n b := by
    have hK := cvl_K_skew n b
    have h2 : cvl_K n b * (1 + cvl_K n b)⁻¹ = 1 - (1 + cvl_K n b)⁻¹ := by
      have h3 := Matrix.mul_nonsing_inv _ (cvl_unit _ hK)
      rw [Matrix.add_mul, Matrix.one_mul] at h3
      exact eq_sub_of_add_eq' h3
    rw [cvl_C_eq, cvl_two _ hK, add_sub_cancel, Matrix.mul_smul, h2, smul_sub, two_smul ℝ (1 : Matrix _ _ ℝ)]
    abel
  rw [cvl_G, ← hc, ← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

theorem cvl_ext_continuous : Continuous (cvl_ext n) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x.1 < x.2
  · simp only [cvl_ext, dite_eq_left hx]
    exact continuous_apply _
  · simp only [cvl_ext, dite_eq_right hx]
    exact continuous_const

theorem cvl_C_continuous : Continuous (cvl_C n) :=
  continuous_subtype_val.comp ((cha_c_continuous n).comp (cvl_ext_continuous n))

theorem cvl_K_continuous : Continuous (cvl_K n) := by
  refine continuous_matrix fun i j => ?_
  exact ((continuous_apply (i, j)).comp (cvl_ext_continuous n)).sub
    ((continuous_apply (j, i)).comp (cvl_ext_continuous n))

theorem cvl_inv_continuousAt {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin n) (Fin n) ℝ} {x : X}
    (hf : Continuous f) (hd : (f x).det ≠ 0) : ContinuousAt (fun y => (f y)⁻¹) x := by
  have h1 : ContinuousAt Inv.inv (f x) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact ContinuousAt.comp (g := Inv.inv) h1 hf.continuousAt

theorem cvl_K_isBigO (e : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (k l : Fin n) :
    (fun x => cvl_K n (x - e) k l) =O[𝓝 e] fun x => ‖x - e‖ := by
  refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun x => ?_)
  have h : ∀ y, ‖cvl_ext n (x - e) y‖ ≤ ‖x - e‖ := by
    intro y
    by_cases hy : y.1 < y.2
    · simp only [cvl_ext, dite_eq_left hy]
      exact norm_le_pi_norm (x - e) _
    · simp only [cvl_ext, dite_eq_right hy, norm_zero]
      exact norm_nonneg _
  rw [cvl_K_apply, norm_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

theorem cvl_hasFDerivAt (h : Matrix (Fin n) (Fin n) ℝ) (hh : h.transpose * h = 1)
    (e b : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (hc : cvl_C n b = cvl_C n e * h) :
    HasFDerivAt (fun x (q : {p : Fin n × Fin n // p.1 < p.2}) => cvl_G n h x q.1.1 q.1.2)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (cvl_T ((1 + cvl_K n b) * (1 + cvl_K n e)⁻¹)))) e := by
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + cvl_K n b) * (1 + cvl_K n e)⁻¹ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ({p : Fin n × Fin n // p.1 < p.2} → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      M = fun x => (1 + cvl_K n x)⁻¹ * h * (1 + cvl_G n h x) := ⟨_, rfl⟩
  rw [← hP]
  have hGe : cvl_G n h e = cvl_K n b := cvl_G_eq n h e b hc
  have hO : Continuous fun x => cvl_C n x * h := (cvl_C_continuous n).matrix_mul continuous_const
  have hdet : (1 + cvl_C n e * h).det ≠ 0 := by
    rw [← hc]
    exact cvl_C_det n b
  have hdetc : Continuous fun x => (1 + cvl_C n x * h).det := (continuous_const.add hO).matrix_det
  have hev : ∀ᶠ x in 𝓝 e, (1 + cvl_C n x * h).det ≠ 0 :=
    (isOpen_ne_fun hdetc continuous_const).mem_nhds hdet
  have hGc : ContinuousAt (cvl_G n h) e := by
    have h1 := cvl_inv_continuousAt n (f := fun x => 1 + cvl_C n x * h) (continuous_const.add hO) hdet
    exact (continuous_const.sub hO).continuousAt.mul h1
  have hMc : ContinuousAt M e := by
    have h1 := cvl_inv_continuousAt n (f := fun x => 1 + cvl_K n x) (x := e)
      (continuous_const.add (cvl_K_continuous n)) (cha_det _ (cvl_K_skew n e))
    rw [hM]
    exact (h1.mul continuousAt_const).mul (continuousAt_const.add hGc)
  have hMe : M e = P.transpose := by
    have h1 := cvl_trans (cvl_K n b) (cvl_K n e) h (cvl_K_skew n b) (cvl_K_skew n e)
      (by rw [← cvl_C_eq, ← cvl_C_eq]; exact hc)
    rw [hM, hP, h1]
    simp only [hGe]
  have hdiff : ∀ᶠ x in 𝓝 e, cvl_G n h x - cvl_K n b = P * cvl_K n (x - e) * M x := by
    filter_upwards [hev] with x hx
    have horth : (cvl_C n x * h).transpose * (cvl_C n x * h) = 1 := by
      have h1 : (cvl_C n x).transpose * cvl_C n x = 1 := mul_eq_one_comm.1 (cha_E_orth n _)
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cvl_C n x).transpose, h1, Matrix.one_mul, hh]
    obtain ⟨hskew, hmul⟩ := cha_inverse (cvl_C n x * h) horth hx
    change (cvl_G n h x).transpose = -(cvl_G n h x) at hskew
    change cvl_C n x * h * (1 + cvl_G n h x) = 1 - cvl_G n h x at hmul
    have hG : (1 - cvl_G n h x) * (1 + cvl_G n h x)⁻¹ = cvl_C n x * h := by
      rw [← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (cvl_unit _ hskew), Matrix.mul_one]
    have h2 := cvl_diff (cvl_K n b) (cvl_G n h x) (cvl_K n e) (cvl_K n x) h (cvl_K_skew n b) hskew
      (cvl_K_skew n e) (cvl_K_skew n x) (by rw [← cvl_C_eq, ← cvl_C_eq]; exact hc) (by rw [hG, ← cvl_C_eq])
    rw [h2, hP, hM, cvl_K_sub]
  refine hasFDerivAt_pi'' fun q => ?_
  rw [hasFDerivAt_iff_isLittleO]
  have heq : ∀ᶠ x in 𝓝 e, ∑ l, ∑ k, P q.1.1 k * cvl_K n (x - e) k l * (M x l q.1.2 - P.transpose l q.1.2) =
      cvl_G n h x q.1.1 q.1.2 - cvl_G n h e q.1.1 q.1.2 -
        ((ContinuousLinearMap.proj q).comp (LinearMap.toContinuousLinearMap (Matrix.toLin' (cvl_T P)))) (x - e) := by
    filter_upwards [hdiff] with x hx
    have h1 : ((ContinuousLinearMap.proj q).comp (LinearMap.toContinuousLinearMap (Matrix.toLin' (cvl_T P)))) (x - e)
        = (P * cvl_K n (x - e) * P.transpose) q.1.1 q.1.2 := cvl_sum_T n P (x - e) q
    have h2 : cvl_G n h x q.1.1 q.1.2 - cvl_G n h e q.1.1 q.1.2 = (P * cvl_K n (x - e) * M x) q.1.1 q.1.2 := by
      rw [hGe, ← hx]
      rfl
    have h3 : (P * cvl_K n (x - e) * M x) q.1.1 q.1.2 - (P * cvl_K n (x - e) * P.transpose) q.1.1 q.1.2 =
        (P * cvl_K n (x - e) * (M x - P.transpose)) q.1.1 q.1.2 := by
      rw [Matrix.mul_sub]
      rfl
    rw [h1, h2, h3, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  refine IsLittleO.congr' ?_ heq Filter.EventuallyEq.rfl
  refine IsLittleO.fun_sum fun l _ => IsLittleO.fun_sum fun k _ => ?_
  have h1 : (fun x => M x l q.1.2 - P.transpose l q.1.2) =o[𝓝 e] fun _ => (1 : ℝ) := by
    refine (isLittleO_one_iff ℝ).2 ?_
    have h2 : ContinuousAt (fun x => M x l q.1.2) e :=
      (continuous_id.matrix_elem l q.1.2).continuousAt.comp hMc
    have h3 := h2.tendsto.sub_const (P.transpose l q.1.2)
    rw [hMe, sub_self] at h3
    exact h3
  have h4 := ((cvl_K_isBigO n e k l).const_mul_left (P q.1.1 k)).mul_isLittleO h1
  simp only [mul_one] at h4
  exact isLittleO_norm_right.1 h4

end OrthogonalCompletion

end
