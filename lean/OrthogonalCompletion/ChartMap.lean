module

public import OrthogonalCompletion.ChartMapCount

/-!
# Observations and extra entries in the coordinates of the Cayley transform

The map `chartMap` sends coordinates `x` of a pair `(U, V)` near `z` to the entries of `U S Vᵀ` at the positions in `Ω`
together with the entries `f j` of the pair. It takes no value at more than `4 ^ (2 n ^ 2)` points where its derivative is
invertible, and its Jacobian is at least `2 ^ (- n ^ 2)` times the determinant of the rows of `tangentMatrix` and `frameMatrix`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The entries of `U S Vᵀ` at the positions in `Ω` and the entries `f j` of `(U, V)`, as functions of the coordinates. -/
noncomputable def chartMap {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (x : Coord n → ℝ) : Coord n → ℝ :=
  fun d => Sum.elim (revealed Ω (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2))
    (fun j => pairEntry ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
      ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) (f j)) (e d)

theorem chartMap_contDiff {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) : ContDiff ℝ 1 (chartMap s z e f) := by
  have hU : ∀ i j, ContDiff ℝ 1 fun x : Coord n → ℝ => ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ) i j :=
    fun i j => cmp_contDiff_mul (z.1 : Matrix (Fin n) (Fin n) ℝ) (fun x : Coord n → ℝ => fun p => x (Sum.inl p))
      (contDiff_pi.2 fun p => contDiff_apply ℝ (fun _ : Coord n => ℝ) (Sum.inl p)) i j
  have hV : ∀ i j, ContDiff ℝ 1 fun x : Coord n → ℝ => ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) i j :=
    fun i j => cmp_contDiff_mul (z.2 : Matrix (Fin n) (Fin n) ℝ) (fun x : Coord n → ℝ => fun p => x (Sum.inr p))
      (contDiff_pi.2 fun p => contDiff_apply ℝ (fun _ : Coord n => ℝ) (Sum.inr p)) i j
  refine contDiff_pi.2 fun d => ?_
  unfold chartMap
  cases e d with
  | inl a =>
    change ContDiff ℝ 1 fun x : Coord n → ℝ => (((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal s * ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ).transpose) a.1.1 a.1.2
    simp only [Matrix.mul_apply (N := Matrix.transpose _), Matrix.mul_diagonal, Matrix.transpose_apply]
    exact ContDiff.sum fun m _ => ((hU _ m).mul contDiff_const).mul (hV _ m)
  | inr j =>
    change ContDiff ℝ 1 fun x : Coord n → ℝ => pairEntry ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
      ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) (f j)
    rcases f j with q | q
    · exact hU q.1 q.2
    · exact hV q.1 q.2

/-- The derivative of `chartMap` along a line. -/
theorem cmp_line {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (x k : Coord n → ℝ) (d : Coord n) :
    HasDerivAt (fun t : ℝ => chartMap s z e f (x + t • k) d)
      ((stackRows e ((tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
          ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
        (frameMatrix ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
          ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)) f * cmp_Ch n x).mulVec k d) 0 := by
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = (cmp_M fun p => x (Sum.inl p)).mulVec fun p => k (Sum.inl p) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2, k2 = (cmp_M fun p => x (Sum.inr p)).mulVec fun p => k (Sum.inr p) := ⟨_, rfl⟩
  have hU : ∀ i j, HasDerivAt (fun t : ℝ => ((pairTranslate z (x + t • k)).1 : Matrix (Fin n) (Fin n) ℝ) i j)
      ((((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ) * cvl_K n k1) i j) 0 := by
    intro i j
    rw [hk1]
    exact cmp_mul_hasDerivAt (z.1 : Matrix (Fin n) (Fin n) ℝ) (fun p => x (Sum.inl p))
      (fun p => k (Sum.inl p)) i j
  have hV : ∀ i j, HasDerivAt (fun t : ℝ => ((pairTranslate z (x + t • k)).2 : Matrix (Fin n) (Fin n) ℝ) i j)
      ((((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) * cvl_K n k2) i j) 0 := by
    intro i j
    rw [hk2]
    exact cmp_mul_hasDerivAt (z.2 : Matrix (Fin n) (Fin n) ℝ) (fun p => x (Sum.inr p))
      (fun p => k (Sum.inr p)) i j
  have h0 : x + (0 : ℝ) • k = x := by rw [zero_smul, add_zero]
  rw [← Matrix.mulVec_mulVec, cmp_Ch_mulVec, ← hk1, ← hk2, cmp_stack_mulVec]
  unfold chartMap
  cases e d with
  | inl a =>
    change HasDerivAt (fun t : ℝ => (((pairTranslate z (x + t • k)).1 : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal s * ((pairTranslate z (x + t • k)).2 : Matrix (Fin n) (Fin n) ℝ).transpose) a.1.1 a.1.2)
      ((tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).mulVec (Sum.elim k1 k2) a.1) 0
    rw [cmp_tangent_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h := cmp_prod_hasDerivAt s
      (fun t : ℝ => ((pairTranslate z (x + t • k)).1 : Matrix (Fin n) (Fin n) ℝ))
      (fun t : ℝ => ((pairTranslate z (x + t • k)).2 : Matrix (Fin n) (Fin n) ℝ)) _ _ hU hV a.1.1 a.1.2
    simp only [h0] at h
    exact h
  | inr j =>
    change HasDerivAt (fun t : ℝ => pairEntry ((pairTranslate z (x + t • k)).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z (x + t • k)).2 : Matrix (Fin n) (Fin n) ℝ) (f j))
      ((frameMatrix ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).mulVec (Sum.elim k1 k2) (f j)) 0
    rw [cmp_frame_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rcases f j with q | q
    · exact hU q.1 q.2
    · exact hV q.1 q.2

/-- The determinant of the derivative of `chartMap`. -/
theorem cmp_det_fderiv {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (x : Coord n → ℝ) :
    (fderiv ℝ (chartMap s z e f) x).det =
      (stackRows e ((tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
          ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
        (frameMatrix ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
          ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)) f).det * (cmp_Ch n x).det := by
  have h : fderiv ℝ (chartMap s z e f) x = LinearMap.toContinuousLinearMap (Matrix.toLin'
      (stackRows e ((tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
          ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
        (frameMatrix ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
          ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)) f * cmp_Ch n x)) := by
    refine ContinuousLinearMap.ext fun k => funext fun d => ?_
    have h1 := pa_along ((chartMap_contDiff s z e f).differentiable one_ne_zero) x k
    exact ((hasDerivAt_pi.1 h1) d).unique (cmp_line s z e f x k d)
  rw [h, ← Matrix.det_mul]
  exact LinearMap.det_toLin' _

/-- The number of regular solutions of `chartMap s z e f x = y`. -/
theorem encard_regular_chart_le {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (y : Coord n → ℝ) :
    {x | chartMap s z e f x = y ∧ (fderiv ℝ (chartMap s z e f) x).det ≠ 0}.encard ≤ ((4 ^ (2 * n ^ 2) : ℕ) : ℕ∞) := by
  have hU : ∀ x : Coord n → ℝ, ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ).transpose *
      ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    fun x => (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (pairTranslate z x).1.2
  have hV : ∀ x : Coord n → ℝ, ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ).transpose *
      ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    fun x => (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (pairTranslate z x).2.2
  obtain ⟨P, hP⟩ : ∃ P : (Coord n → ℝ) → PairIndex n → ℝ, P = fun x =>
      pairEntry ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hinj : Function.Injective P := by
    intro x x' h
    rw [hP] at h
    have h1 : (pairTranslate z x).1 = (pairTranslate z x').1 := Subtype.ext (congrArg cmp_U h)
    have h2 : (pairTranslate z x).2 = (pairTranslate z x').2 := Subtype.ext (congrArg cmp_V h)
    have h3 := cvl_cayley_injective n (mul_left_cancel h1)
    have h4 := cvl_cayley_injective n (mul_left_cancel h2)
    funext d
    cases d with
    | inl p => exact congrFun h3 p
    | inr p => exact congrFun h4 p
  have hcard : Fintype.card (PairIndex n) = 2 * n ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hmain : (P '' {x | chartMap s z e f x = y ∧ (fderiv ℝ (chartMap s z e f) x).det ≠ 0}).encard ≤
      4 ^ Fintype.card (PairIndex n) := by
    refine cmp_quadratic_count (cmp_B s e) (cmp_L e f) (fun i => cmp_rhs y (cmp_sigma n i)) _ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hP]
      have h := cmp_eqns s e f _ _ (hU x) (hV x) y fun d => congrFun hx.1 d
      exact funext fun i => congrFun h (cmp_sigma n i)
    · rintro _ ⟨x, hx, rfl⟩ h h0
      rw [hP] at h0
      have hdet := hx.2
      rw [cmp_det_fderiv] at hdet
      refine cmp_regular s e f _ _ (hU x) (hV x) (left_ne_zero_of_mul hdet) h ?_
      funext t
      have h1 := congrFun h0 ((cmp_sigma n).symm t)
      change cmp_Q s e _ h (cmp_sigma n ((cmp_sigma n).symm t)) +
        cmp_Q s e h _ (cmp_sigma n ((cmp_sigma n).symm t)) +
        cmp_R e f h (cmp_sigma n ((cmp_sigma n).symm t)) = 0 at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1
  rw [hinj.encard_image, hcard] at hmain
  exact_mod_cast hmain

/-- The Jacobian of `chartMap` is not much smaller than the determinant in the coordinates of the tangent space. -/
theorem abs_det_stackRows_le {n l : ℕ} (s : Fin n → ℝ)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (x : Coord n → ℝ) (h1 : 2 * ∑ p, x (Sum.inl p) ^ 2 ≤ n)
    (h2 : 2 * ∑ p, x (Sum.inr p) ^ 2 ≤ n) :
    |(stackRows e ((tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
      (frameMatrix ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
        ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)) f).det| ≤
      2 ^ n ^ 2 * |(fderiv ℝ (chartMap s z e f) x).det| := by
  rw [cmp_det_fderiv, abs_mul, mul_left_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) (cmp_Ch_det x h1 h2)

end OrthogonalCompletion

end
