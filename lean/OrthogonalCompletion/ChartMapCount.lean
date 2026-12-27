module

public import OrthogonalCompletion.ChartMapDerivative
public import OrthogonalCompletion.QuadraticPreimages
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# The quadratic system for a pair of orthogonal matrices

Helpers for `ChartMap.lean`. A square system made of a bilinear and a linear part has few regular solutions. The equations
`Uᵀ U = 1`, `Vᵀ V = 1` together with the observations and the extra entries form such a system.
-/

@[expose] public section

namespace OrthogonalCompletion

open scoped Matrix

/-- The number of regular solutions of `B p p + L p = b` with `B` bilinear and `L` linear. -/
theorem cmp_quadratic_count {ι : Type*} [Fintype ι] [DecidableEq ι] (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ι → ℝ)
    (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (b : ι → ℝ) (A : Set (ι → ℝ)) (h1 : ∀ p ∈ A, B p p + L p = b)
    (h2 : ∀ p ∈ A, ∀ h, B p h + B h p + L h = 0 → h = 0) : A.encard ≤ 4 ^ Fintype.card ι := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ, ∀ p v, (J p).mulVec v = B p v + B v p + L v := by
    refine ⟨((LinearMap.toMatrix' (R := ℝ) (m := ι) (n := ι)).toLinearMap.comp (B + B.flip)).toAffineMap +
      AffineMap.const ℝ (ι → ℝ) (LinearMap.toMatrix' L), fun p v => ?_⟩
    change (LinearMap.toMatrix' (B p + B.flip p) + LinearMap.toMatrix' L).mulVec v = _
    rw [Matrix.add_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.add_apply,
      LinearMap.flip_apply]
  have hF : ∀ x y : ι → ℝ, (fun p => B p p + L p) y - (fun p => B p p + L p) x =
      (J (midpoint ℝ x y)).mulVec (y - x) := by
    intro x y
    rw [hJ, midpoint_eq_smul_add, invOf_eq_inv]
    simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    module
  refine (Set.encard_le_encard fun p hp => ?_).trans (encard_regular_solutions_le (fun p => B p p + L p) J hF b)
  refine ⟨h1 p hp, fun hdet => ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [hJ] at hv
  exact hv0 (h2 p hp v hv)

/-- The positions on and above the diagonal. -/
abbrev cmp_Le (n : ℕ) : Type := {q : Fin n × Fin n // q.1 ≤ q.2}

/-- The indices of the equations. -/
abbrev cmp_Eqn (n : ℕ) : Type := cmp_Le n ⊕ (cmp_Le n ⊕ Coord n)

variable {n l : ℕ}

/-- A matrix is the part on and above the diagonal and the part below it. -/
def cmp_split (n : ℕ) : Fin n × Fin n ≃ cmp_Le n ⊕ SkewIndex n :=
  (Equiv.sumCompl fun q : Fin n × Fin n => q.1 ≤ q.2).symm.trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodComm (Fin n) (Fin n)).subtypeEquiv fun q => by simp [not_le]))

/-- There are as many equations as unknowns. -/
def cmp_sigma (n : ℕ) : PairIndex n ≃ cmp_Eqn n :=
  ((cmp_split n).sumCongr (cmp_split n)).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumAssoc _ _ _))

/-- The first matrix of a pair. -/
def cmp_U (p : PairIndex n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => p (Sum.inl (i, j))

/-- The second matrix of a pair. -/
def cmp_V (p : PairIndex n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => p (Sum.inr (i, j))

theorem cmp_U_add (p q : PairIndex n → ℝ) : cmp_U (p + q) = cmp_U p + cmp_U q := rfl

theorem cmp_V_add (p q : PairIndex n → ℝ) : cmp_V (p + q) = cmp_V p + cmp_V q := rfl

theorem cmp_U_smul (c : ℝ) (p : PairIndex n → ℝ) : cmp_U (c • p) = c • cmp_U p := rfl

theorem cmp_V_smul (c : ℝ) (p : PairIndex n → ℝ) : cmp_V (c • p) = c • cmp_V p := rfl

/-- The bilinear part of the equations. -/
def cmp_Q (s : Fin n → ℝ) {Ω : Finset (Fin n × Fin n)} (e : Coord n ≃ Ω ⊕ Fin l) (p p' : PairIndex n → ℝ) :
    cmp_Eqn n → ℝ :=
  Sum.elim (fun q => ((cmp_U p)ᵀ * cmp_U p') q.1.1 q.1.2)
    (Sum.elim (fun q => ((cmp_V p)ᵀ * cmp_V p') q.1.1 q.1.2)
      fun d => Sum.elim (fun a => (cmp_U p * Matrix.diagonal s * (cmp_V p')ᵀ) a.1.1 a.1.2) (fun _ => 0) (e d))

/-- The linear part of the equations. -/
def cmp_R {Ω : Finset (Fin n × Fin n)} (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n) (p : PairIndex n → ℝ) :
    cmp_Eqn n → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun d => Sum.elim (fun _ => 0) (fun j => p (f j)) (e d))

/-- The right side of the equations. -/
def cmp_rhs (y : Coord n → ℝ) : cmp_Eqn n → ℝ :=
  Sum.elim (fun q => (1 : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2)
    (Sum.elim (fun q => (1 : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2) y)

section

variable (s : Fin n → ℝ) {Ω : Finset (Fin n × Fin n)} (e : Coord n ≃ Ω ⊕ Fin l) (f : Fin l → PairIndex n)

theorem cmp_Q_add_left (p p' r : PairIndex n → ℝ) : cmp_Q s e (p + p') r = cmp_Q s e p r + cmp_Q s e p' r := by
  funext t
  rcases t with q | q | d
  · change ((cmp_U (p + p'))ᵀ * cmp_U r) q.1.1 q.1.2 =
      ((cmp_U p)ᵀ * cmp_U r) q.1.1 q.1.2 + ((cmp_U p')ᵀ * cmp_U r) q.1.1 q.1.2
    rw [cmp_U_add, Matrix.transpose_add, Matrix.add_mul, Matrix.add_apply]
  · change ((cmp_V (p + p'))ᵀ * cmp_V r) q.1.1 q.1.2 =
      ((cmp_V p)ᵀ * cmp_V r) q.1.1 q.1.2 + ((cmp_V p')ᵀ * cmp_V r) q.1.1 q.1.2
    rw [cmp_V_add, Matrix.transpose_add, Matrix.add_mul, Matrix.add_apply]
  · cases h : e d <;> simp [cmp_Q, h, cmp_U_add, Matrix.add_mul]

theorem cmp_Q_add_right (p r r' : PairIndex n → ℝ) : cmp_Q s e p (r + r') = cmp_Q s e p r + cmp_Q s e p r' := by
  funext t
  rcases t with q | q | d
  · change ((cmp_U p)ᵀ * cmp_U (r + r')) q.1.1 q.1.2 =
      ((cmp_U p)ᵀ * cmp_U r) q.1.1 q.1.2 + ((cmp_U p)ᵀ * cmp_U r') q.1.1 q.1.2
    rw [cmp_U_add, Matrix.mul_add, Matrix.add_apply]
  · change ((cmp_V p)ᵀ * cmp_V (r + r')) q.1.1 q.1.2 =
      ((cmp_V p)ᵀ * cmp_V r) q.1.1 q.1.2 + ((cmp_V p)ᵀ * cmp_V r') q.1.1 q.1.2
    rw [cmp_V_add, Matrix.mul_add, Matrix.add_apply]
  · cases h : e d <;> simp [cmp_Q, h, cmp_V_add, Matrix.mul_add]

theorem cmp_Q_smul_left (c : ℝ) (p r : PairIndex n → ℝ) : cmp_Q s e (c • p) r = c • cmp_Q s e p r := by
  funext t
  rcases t with q | q | d
  · change ((cmp_U (c • p))ᵀ * cmp_U r) q.1.1 q.1.2 = c * ((cmp_U p)ᵀ * cmp_U r) q.1.1 q.1.2
    rw [cmp_U_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  · change ((cmp_V (c • p))ᵀ * cmp_V r) q.1.1 q.1.2 = c * ((cmp_V p)ᵀ * cmp_V r) q.1.1 q.1.2
    rw [cmp_V_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  · cases h : e d <;> simp [cmp_Q, h, cmp_U_smul, Matrix.smul_mul]

theorem cmp_Q_smul_right (c : ℝ) (p r : PairIndex n → ℝ) : cmp_Q s e p (c • r) = c • cmp_Q s e p r := by
  funext t
  rcases t with q | q | d
  · change ((cmp_U p)ᵀ * cmp_U (c • r)) q.1.1 q.1.2 = c * ((cmp_U p)ᵀ * cmp_U r) q.1.1 q.1.2
    rw [cmp_U_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · change ((cmp_V p)ᵀ * cmp_V (c • r)) q.1.1 q.1.2 = c * ((cmp_V p)ᵀ * cmp_V r) q.1.1 q.1.2
    rw [cmp_V_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · cases h : e d <;> simp [cmp_Q, h, cmp_V_smul, Matrix.mul_smul]

theorem cmp_R_add (p r : PairIndex n → ℝ) : cmp_R e f (p + r) = cmp_R e f p + cmp_R e f r := by
  funext t
  rcases t with q | q | d
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · cases h : e d <;> simp [cmp_R, h]

theorem cmp_R_smul (c : ℝ) (p : PairIndex n → ℝ) : cmp_R e f (c • p) = c • cmp_R e f p := by
  funext t
  rcases t with q | q | d
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · cases h : e d <;> simp [cmp_R, h]

/-- The bilinear part with the equations numbered like the unknowns. -/
def cmp_B : (PairIndex n → ℝ) →ₗ[ℝ] (PairIndex n → ℝ) →ₗ[ℝ] PairIndex n → ℝ :=
  LinearMap.mk₂ ℝ (fun p p' i => cmp_Q s e p p' (cmp_sigma n i))
    (fun p p' r => funext fun i => congrFun (cmp_Q_add_left s e p p' r) (cmp_sigma n i))
    (fun c p r => funext fun i => congrFun (cmp_Q_smul_left s e c p r) (cmp_sigma n i))
    (fun p r r' => funext fun i => congrFun (cmp_Q_add_right s e p r r') (cmp_sigma n i))
    fun c p r => funext fun i => congrFun (cmp_Q_smul_right s e c p r) (cmp_sigma n i)

/-- The linear part with the equations numbered like the unknowns. -/
def cmp_L : (PairIndex n → ℝ) →ₗ[ℝ] PairIndex n → ℝ where
  toFun p i := cmp_R e f p (cmp_sigma n i)
  map_add' p r := funext fun i => congrFun (cmp_R_add e f p r) (cmp_sigma n i)
  map_smul' c p := funext fun i => congrFun (cmp_R_smul e f c p) (cmp_sigma n i)

theorem cmp_eqns (U V : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (y : Coord n → ℝ)
    (hy : ∀ d, Sum.elim (fun a : Ω => (U * Matrix.diagonal s * Vᵀ) a.1.1 a.1.2) (fun j => pairEntry U V (f j)) (e d)
      = y d) :
    cmp_Q s e (pairEntry U V) (pairEntry U V) + cmp_R e f (pairEntry U V) = cmp_rhs y := by
  have h1 : cmp_U (pairEntry U V) = U := rfl
  have h2 : cmp_V (pairEntry U V) = V := rfl
  funext t
  rcases t with q | q | d
  · change ((cmp_U (pairEntry U V))ᵀ * cmp_U (pairEntry U V)) q.1.1 q.1.2 + 0 =
      (1 : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2
    rw [h1, hU, add_zero]
  · change ((cmp_V (pairEntry U V))ᵀ * cmp_V (pairEntry U V)) q.1.1 q.1.2 + 0 =
      (1 : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2
    rw [h2, hV, add_zero]
  · have h := hy d
    cases hc : e d with
    | inl a =>
      rw [hc] at h
      simp only [Pi.add_apply, cmp_Q, cmp_R, cmp_rhs, Sum.elim_inr, Sum.elim_inl, hc, h1, h2, add_zero]
      exact h
    | inr j =>
      rw [hc] at h
      simp only [Pi.add_apply, cmp_Q, cmp_R, cmp_rhs, Sum.elim_inr, hc, zero_add]
      exact h

theorem cmp_skew (W H : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ q : cmp_Le n, (Wᵀ * H) q.1.1 q.1.2 + (Hᵀ * W) q.1.1 q.1.2 = 0) : (Wᵀ * H)ᵀ = -(Wᵀ * H) := by
  have hs : ∀ a b, (Hᵀ * W) a b = (Wᵀ * H) b a := by
    intro a b
    rw [← Matrix.transpose_apply (Wᵀ * H), Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  rcases le_total i j with hij | hij
  · have h1 := h ⟨(i, j), hij⟩
    rw [hs] at h1
    dsimp only at h1
    linarith
  · have h1 := h ⟨(j, i), hij⟩
    rw [hs] at h1
    dsimp only at h1
    linarith

/-- A solution is regular if the rows of the tangent matrix and the frame matrix are independent. -/
theorem cmp_regular (U V : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hdet : (stackRows e ((tangentMatrix s U V).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
      (frameMatrix U V) f).det ≠ 0) (h : PairIndex n → ℝ)
    (h0 : cmp_Q s e (pairEntry U V) h + cmp_Q s e h (pairEntry U V) + cmp_R e f h = 0) : h = 0 := by
  have h1 : cmp_U (pairEntry U V) = U := rfl
  have h2 : cmp_V (pairEntry U V) = V := rfl
  have s1 : (Uᵀ * cmp_U h)ᵀ = -(Uᵀ * cmp_U h) := by
    refine cmp_skew U (cmp_U h) fun q => ?_
    have := congrFun h0 (Sum.inl q)
    change ((cmp_U (pairEntry U V))ᵀ * cmp_U h) q.1.1 q.1.2 +
      ((cmp_U h)ᵀ * cmp_U (pairEntry U V)) q.1.1 q.1.2 + 0 = 0 at this
    rwa [h1, add_zero] at this
  have s2 : (Vᵀ * cmp_V h)ᵀ = -(Vᵀ * cmp_V h) := by
    refine cmp_skew V (cmp_V h) fun q => ?_
    have := congrFun h0 (Sum.inr (Sum.inl q))
    change ((cmp_V (pairEntry U V))ᵀ * cmp_V h) q.1.1 q.1.2 +
      ((cmp_V h)ᵀ * cmp_V (pairEntry U V)) q.1.1 q.1.2 + 0 = 0 at this
    rwa [h2, add_zero] at this
  obtain ⟨k1, hk1⟩ : ∃ k1 : SkewIndex n → ℝ, cvl_K n k1 = Uᵀ * cmp_U h := ⟨_, cvl_K_of_skew n _ s1⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : SkewIndex n → ℝ, cvl_K n k2 = Vᵀ * cmp_V h := ⟨_, cvl_K_of_skew n _ s2⟩
  have u1 : U * cvl_K n k1 = cmp_U h := by
    rw [hk1, ← Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.one_mul]
  have u2 : V * cvl_K n k2 = cmp_V h := by
    rw [hk2, ← Matrix.mul_assoc, mul_eq_one_comm.1 hV, Matrix.one_mul]
  have hW : (frameMatrix U V).mulVec (Sum.elim k1 k2) = h := by
    rw [cmp_frame_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, u1, u2]
    funext a
    cases a <;> rfl
  have hk : (stackRows e ((tangentMatrix s U V).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
      (frameMatrix U V) f).mulVec (Sum.elim k1 k2) = 0 := by
    funext d
    rw [cmp_stack_mulVec, Pi.zero_apply]
    have hd := congrFun h0 (Sum.inr (Sum.inr d))
    cases hc : e d with
    | inl a =>
      change (tangentMatrix s U V).mulVec (Sum.elim k1 k2) a.1 = 0
      rw [cmp_tangent_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, u1, u2, Matrix.add_apply]
      simp only [Pi.add_apply, cmp_Q, cmp_R, Sum.elim_inr, Sum.elim_inl, hc, h1, h2, add_zero,
        Pi.zero_apply] at hd
      linarith
    | inr j =>
      change (frameMatrix U V).mulVec (Sum.elim k1 k2) (f j) = 0
      rw [hW]
      simp only [Pi.add_apply, cmp_Q, cmp_R, Sum.elim_inr, hc, zero_add, Pi.zero_apply] at hd
      exact hd
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
  rw [← hW, hz, Matrix.mulVec_zero]

end

end OrthogonalCompletion

end
