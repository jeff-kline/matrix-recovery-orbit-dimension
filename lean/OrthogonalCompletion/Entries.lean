module

public import OrthogonalCompletion.EntryWitness
public import OrthogonalCompletion.GenericRank

/-!
# Two properties of the entries of almost every matrix

Entries at different positions have different squares, and a change of signs that affects exactly one corner of some
rectangle does not lead to a matrix with the same singular values.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- If `g` is a homogeneous polynomial that does not change when columns change sign and is nonzero at some orthogonal
matrix, then `g U⁻¹ ≠ 0` for almost every `U`. -/
theorem ent_ae_inv {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hp : refl_IsPoly fun z : Fin n × Fin n → ℝ => g (Matrix.of fun k l => z (k, l)))
    (d : ℕ) (hhom : ∀ (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), g (c • Z) = c ^ d * g Z)
    (hsign : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ Z, g (Z * Matrix.diagonal e) = g Z)
    (W : Matrix.orthogonalGroup (Fin n) ℝ) (hW : g (W : Matrix (Fin n) (Fin n) ℝ) ≠ 0)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ U ∂μ, g ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      g Z = MvPolynomial.eval (fun a => Z a.1 a.2) p := by
    obtain ⟨p, h⟩ := hp
    exact ⟨p, fun Z => h fun a => Z a.1 a.2⟩
  have h0 := haar_zeros_eq_zero g hpoly d hhom hsign (W : Matrix (Fin n) (Fin n) ℝ) W.2 hW μ
  have hgc : Continuous g := by
    obtain ⟨p, h⟩ := hpoly
    rw [funext h]
    exact (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun a => (continuous_apply a.2).comp (continuous_apply a.1))
  have hs : MeasurableSet {X : Matrix.orthogonalGroup (Fin n) ℝ | g (X : Matrix (Fin n) (Fin n) ℝ) = 0} :=
    (isClosed_eq (hgc.comp continuous_subtype_val) continuous_const).measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact ((measurePreserving_orthogonal_inv μ).measure_preimage hs.nullMeasurableSet).trans h0

/-- A homogeneous polynomial in the entries that does not change when rows or columns change sign, and that is nonzero
at some `U S Vᵀ`, is nonzero at almost every `U S Vᵀ`. -/
theorem ent_ae_ne_zero {n : ℕ} (s : Fin n → ℝ) (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hf : ∀ A : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, (∀ i j, refl_IsPoly fun x => A x i j) →
      refl_IsPoly fun x => f (A x))
    (d : ℕ) (hhom : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ), f (c • X) = c ^ d * f X)
    (hrow : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ X, f (Matrix.diagonal e * X) = f X)
    (hcol : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ X, f (X * Matrix.diagonal e) = f X)
    (U₀ V₀ : Matrix.orthogonalGroup (Fin n) ℝ) (h0 : f (svdMatrix s U₀ V₀) ≠ 0)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(μ.prod μ), f (svdMatrix s z.1 z.2) ≠ 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hU : ∀ᵐ U ∂μ, f (svdMatrix s U V₀) ≠ 0 := by
    have h := ent_ae_inv (fun Z => f (Z.transpose * Matrix.diagonal s *
        (V₀ : Matrix (Fin n) (Fin n) ℝ).transpose))
      (hf _ fun i j => gr_poly_matrix_mul _ _
        (fun i j => gr_poly_matrix_mul _ _ (fun k l => refl_poly_coord (l, k))
          (fun k l => refl_poly_const (Matrix.diagonal s k l)) i j)
        (fun k l => refl_poly_const ((V₀ : Matrix (Fin n) (Fin n) ℝ).transpose k l)) i j)
      d (fun c Z => by simp only [Matrix.transpose_smul, Matrix.smul_mul, hhom])
      (fun e he Z => by
        have h : (Z * Matrix.diagonal e).transpose * Matrix.diagonal s *
            (V₀ : Matrix (Fin n) (Fin n) ℝ).transpose =
            Matrix.diagonal e * (Z.transpose * Matrix.diagonal s * (V₀ : Matrix (Fin n) (Fin n) ℝ).transpose) := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
        rw [h, hrow e he])
      U₀⁻¹ (by
        rw [gr_inv_coe, Matrix.transpose_transpose]
        exact h0) μ
    refine h.mono fun U hU => ?_
    rw [gr_inv_coe, Matrix.transpose_transpose] at hU
    exact hU
  have hV : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ, f (svdMatrix s U V₀) ≠ 0 →
      ∀ᵐ V ∂μ, f (svdMatrix s U V) ≠ 0 := by
    intro U hU0
    have h := ent_ae_inv (fun Z => f ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s * Z))
      (hf _ fun i j => gr_poly_matrix_mul _ _
        (fun k l => refl_poly_const (((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s) k l))
        (fun k l => refl_poly_coord (k, l)) i j)
      d (fun c Z => by simp only [Matrix.mul_smul, hhom])
      (fun e he Z => by rw [← Matrix.mul_assoc, hcol e he])
      V₀⁻¹ (by
        rw [gr_inv_coe]
        exact hU0) μ
    refine h.mono fun V hV => ?_
    rw [gr_inv_coe] at hV
    exact hV
  have hcont : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      svdMatrix s z.1 z.2 :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mul continuous_const).matrix_mul
      (continuous_subtype_val.comp continuous_snd).matrix_transpose
  have hfc : Continuous f := by
    obtain ⟨p, hp⟩ := hf (fun x => Matrix.of fun k l => x (k, l)) fun k l => refl_poly_coord (k, l)
    have h : f = fun X => MvPolynomial.eval (fun a => X a.1 a.2) p := funext fun X => hp fun a => X a.1 a.2
    rw [h]
    exact (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun a => (continuous_apply a.2).comp (continuous_apply a.1))
  have hN : MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      f (svdMatrix s z.1 z.2) = 0} :=
    (isClosed_eq (hfc.comp hcont) continuous_const).measurableSet
  have h0N : (μ.prod μ) {z | f (svdMatrix s z.1 z.2) = 0} = 0 := by
    rw [Measure.measure_prod_null hN]
    refine hU.mono fun U hU0 => ?_
    have h := ae_iff.1 (hV U hU0)
    simp only [ne_eq, not_not] at h
    exact h
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h0N

/-- At almost every `U S Vᵀ` two entries at different positions have different squares, if `S` is not zero and
`n ≥ 3`. -/
theorem ae_sq_ne {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (hs : s ≠ 0) {a b : Fin n × Fin n} (hab : a ≠ b)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(μ.prod μ), svdMatrix s z.1 z.2 a.1 a.2 ^ 2 ≠ svdMatrix s z.1 z.2 b.1 b.2 ^ 2 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hs
  have hp0 : s p ≠ 0 := hp
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  have hwit : ∃ σ τ : Equiv.Perm (Fin n), σ p = i ∧ τ p = k ∧ σ.symm j ≠ τ.symm l := by
    have hsw : ∀ x y : Fin n, (Equiv.swap p x).symm x = p ∧ (y ≠ x → (Equiv.swap p x).symm y ≠ p) := by
      intro x y
      refine ⟨by rw [Equiv.symm_swap, Equiv.swap_apply_right], fun h e => h ?_⟩
      have h' := congrArg (Equiv.swap p x) e
      rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h'
      exact h'
    by_cases hji : j = i
    · have hlk : l ≠ k := fun h => hab (by rw [hji, h])
      refine ⟨Equiv.swap p i, Equiv.swap p k, Equiv.swap_apply_left _ _, Equiv.swap_apply_left _ _, ?_⟩
      rw [hji, (hsw i i).1]
      exact ((hsw k l).2 hlk).symm
    by_cases hlk : l = k
    · refine ⟨Equiv.swap p i, Equiv.swap p k, Equiv.swap_apply_left _ _, Equiv.swap_apply_left _ _, ?_⟩
      rw [hlk, (hsw k k).1]
      exact (hsw i j).2 hji
    have hcard : 1 < (Finset.univ.erase p).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨q, hq, q', hq', hqq⟩ := Finset.one_lt_card.1 hcard
    obtain ⟨σ, hσp, hσq⟩ := ent_exists_perm (Finset.mem_erase.1 hq).1.symm (Ne.symm hji)
    obtain ⟨τ, hτp, hτq⟩ := ent_exists_perm (Finset.mem_erase.1 hq').1.symm (Ne.symm hlk)
    refine ⟨σ, τ, hσp, hτp, ?_⟩
    rw [← hσq, ← hτq, σ.symm_apply_apply, τ.symm_apply_apply]
    exact hqq
  obtain ⟨σ, τ, hσ, hτ, hne⟩ := hwit
  have h := ent_ae_ne_zero s (fun X => X i k * X i k - X j l * X j l)
    (fun A hA => refl_poly_sub (refl_poly_mul (hA i k) (hA i k)) (refl_poly_mul (hA j l) (hA j l)))
    2 (fun c X => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring)
    (fun e he X => by
      have h2 : ∀ x, e x * e x = 1 := fun x => by rcases he x with h | h <;> rw [h] <;> norm_num
      simp only [Matrix.diagonal_mul]
      linear_combination (X i k * X i k) * h2 i - (X j l * X j l) * h2 j)
    (fun e he X => by
      have h2 : ∀ x, e x * e x = 1 := fun x => by rcases he x with h | h <;> rw [h] <;> norm_num
      simp only [Matrix.mul_diagonal]
      linear_combination (X i k * X i k) * h2 k - (X j l * X j l) * h2 l)
    (ent_perm σ) (ent_perm τ) (by
      have h1 : σ.symm i = p := by rw [← hσ, σ.symm_apply_apply]
      have h2 : τ.symm k = p := by rw [← hτ, τ.symm_apply_apply]
      rw [ent_svd_perm, ent_svd_perm, h1, h2, if_pos_eq rfl, if_neg_eq hne, mul_zero, sub_zero]
      exact mul_ne_zero hp0 hp0) μ
  refine h.mono fun z hz e => hz ?_
  change _ * _ - _ * _ = 0
  rw [← sq, ← sq]
  exact sub_eq_zero.2 e

/-- Change the signs of the entries of `X = U S Vᵀ` at the positions where `H` is true, and suppose that in some
rectangle exactly one corner changes sign. For almost every `X` the new matrix is not of the form `U S Vᵀ`. -/
theorem ae_not_signed {n : ℕ} (s : Fin n → ℝ) (hs : s ≠ 0) (H : Fin n × Fin n → Bool) {i j k l : Fin n} (hij : i ≠ j)
    (hkl : k ≠ l) (hik : H (i, k) = true) (hil : H (i, l) = false) (hjk : H (j, k) = false) (hjl : H (j, l) = false)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(μ.prod μ), ¬ ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ, ∀ a b,
      svdMatrix s U V a b = (if H (a, b) = true then -1 else 1) * svdMatrix s z.1 z.2 a b := by
  obtain ⟨U₀, V₀, h0⟩ := ent_exists_witness s hs H hij hkl hik hil hjk hjl
  have hsm : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ), ent_tr4 (c • X) = c ^ 4 * ent_tr4 X := by
    intro c X
    have h : ∀ x y, ∑ a, (c • X) a x * (c • X) a y = c ^ 2 * ∑ a, X a x * X a y := by
      intro x y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [ent_tr4, h, Finset.mul_sum (a := c ^ 4)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hfs : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ), ent_flip H (c • X) = c • ent_flip H X := by
    intro c X
    ext a b
    simp only [Matrix.smul_apply, ent_flip_apply, smul_eq_mul]
    ring
  have hr : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ent_tr4 (Matrix.diagonal e * X) = ent_tr4 X := by
    intro e he X
    have h2 : ∀ x, e x * e x = 1 := fun x => by rcases he x with h | h <;> rw [h] <;> norm_num
    have h : ∀ x y, ∑ a, (Matrix.diagonal e * X) a x * (Matrix.diagonal e * X) a y = ∑ a, X a x * X a y := by
      intro x y
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.diagonal_mul]
      linear_combination (X a x * X a y) * h2 a
    simp only [ent_tr4, h]
  have hc : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ent_tr4 (X * Matrix.diagonal e) = ent_tr4 X := by
    intro e he X
    have h2 : ∀ x, e x * e x = 1 := fun x => by rcases he x with h | h <;> rw [h] <;> norm_num
    have h : ∀ x y, ∑ a, (X * Matrix.diagonal e) a x * (X * Matrix.diagonal e) a y =
        (e x * e y) * ∑ a, X a x * X a y := by
      intro x y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mul_diagonal]
      ring
    simp only [ent_tr4, h]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_mul_mul_comm, mul_mul_mul_comm (e x), h2, h2, one_mul, one_mul]
  have hfr : ∀ (e : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
      ent_flip H (Matrix.diagonal e * X) = Matrix.diagonal e * ent_flip H X := by
    intro e X
    ext a b
    simp only [ent_flip_apply, Matrix.diagonal_mul]
    ring
  have hfc : ∀ (e : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
      ent_flip H (X * Matrix.diagonal e) = ent_flip H X * Matrix.diagonal e := by
    intro e X
    ext a b
    simp only [ent_flip_apply, Matrix.mul_diagonal]
    ring
  have hpoly : ∀ A : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, (∀ i j, refl_IsPoly fun x => A x i j) →
      refl_IsPoly fun x => ent_tr4 (A x) := by
    intro A hA
    have h : ∀ c d, refl_IsPoly fun x => ∑ a, A x a c * A x a d := fun c d =>
      refl_poly_sum _ fun a => refl_poly_mul (hA a c) (hA a d)
    exact refl_poly_sum _ fun c => refl_poly_sum _ fun d => refl_poly_mul (h c d) (h c d)
  have h := ent_ae_ne_zero s (fun X => ent_tr4 (ent_flip H X) - ent_tr4 X)
    (fun A hA => refl_poly_sub
      (hpoly (fun x => ent_flip H (A x)) fun a b => refl_poly_mul (refl_poly_const _) (hA a b)) (hpoly A hA))
    4 (fun c X => by simp only [hfs, hsm, mul_sub])
    (fun e he X => by simp only [hfr, hr e he])
    (fun e he X => by simp only [hfc, hc e he])
    U₀ V₀ h0 μ
  refine h.mono fun z hz => ?_
  rintro ⟨U, V, hUV⟩
  apply hz
  have he : ent_flip H (svdMatrix s z.1 z.2) = svdMatrix s U V := by
    ext a b
    exact (hUV a b).symm
  change ent_tr4 (ent_flip H (svdMatrix s z.1 z.2)) - ent_tr4 (svdMatrix s z.1 z.2) = 0
  rw [he, ent_tr4_svd, ent_tr4_svd, sub_self]

end OrthogonalCompletion

end
