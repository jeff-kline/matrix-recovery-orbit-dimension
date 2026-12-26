module

public import OrthogonalCompletion.Good
public import OrthogonalCompletion.OrthogonalGroupNull

/-!
# If one orthogonal matrix is good, almost every orthogonal matrix is good
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The product of the determinants that decide whether `Z` is good. -/
noncomputable def goodDet {n : ℕ} (Ω : Finset (Fin n × Fin n)) (Z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((normalProj Z).submatrix (Subtype.val : (Ωᶜ : Finset (Fin n × Fin n)) → Fin n × Fin n) Subtype.val).det *
    ∏ e : Fin (n - 2) ↪o Fin n, ((normalProj (Z.submatrix e id)).submatrix
      (Subtype.val : ((rowMask e Ω)ᶜ : Finset (Fin (n - 2) × Fin n)) → Fin (n - 2) × Fin n) Subtype.val).det

theorem good_normalProj_posSemidef {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) :
    (normalProj A).PosSemidef := by
  have h : (normalProj A).conjTranspose * normalProj A = normalProj A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (normalProj_isSymm A).eq,
      (normalProj_isIdempotentElem hA).eq]
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (normalProj A)
  rwa [h] at h2

theorem good_regular_iff {p n : ℕ} (Ω : Finset (Fin p × Fin n)) {A : Matrix (Fin p) (Fin n) ℝ}
    (hA : A * A.transpose = 1) : Regular Ω A ↔
      ((normalProj A).submatrix (Subtype.val : (Ωᶜ : Finset (Fin p × Fin n)) → Fin p × Fin n) Subtype.val).det ≠ 0 :=
  ((good_normalProj_posSemidef hA).submatrix _).posDef_iff_det_ne_zero

theorem good_rows_orthonormal {p n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z * Z.transpose = 1)
    (e : Fin p ↪o Fin n) : (Z.submatrix e id) * (Z.submatrix e id).transpose = 1 := by
  rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul Z Z.transpose e id e Function.bijective_id, hZ,
    Matrix.submatrix_one e e.injective]

theorem good_iff_goodDet_ne_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Good Ω Z ↔ goodDet Ω Z ≠ 0 := by
  have h : Z * Z.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hZ
  unfold Good goodDet
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(good_regular_iff Ω h).1 h1, fun e _ => (good_regular_iff _ (good_rows_orthonormal h e)).1 (h2 e)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(good_regular_iff Ω h).2 h1,
      fun e => (good_regular_iff _ (good_rows_orthonormal h e)).2 (h2 e (Finset.mem_univ e))⟩

theorem good_continuous_normalProj {T : Type} [TopologicalSpace T] {p n : ℕ} {A : T → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) : Continuous fun x => normalProj (A x) := by
  refine continuous_matrix fun a b => ?_
  simp only [normalProj, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Continuous.div_const (Continuous.add ?_ ((hA.matrix_elem _ _).mul (hA.matrix_elem _ _))) _
  by_cases h : a.1 = b.1
  · simp only [h, ↓reduceIte]
    exact continuous_finsetSum _ fun k _ => (hA.matrix_elem _ _).mul (hA.matrix_elem _ _)
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem continuous_goodDet {n : ℕ} (Ω : Finset (Fin n × Fin n)) : Continuous (goodDet Ω) := by
  unfold goodDet
  refine Continuous.mul ?_ (continuous_finsetProd _ fun e _ => ?_)
  · exact ((good_continuous_normalProj continuous_id).matrix_submatrix _ _).matrix_det
  · exact ((good_continuous_normalProj (continuous_id.matrix_submatrix e id)).matrix_submatrix _ _).matrix_det

theorem good_poly_add {σ : Type} {g h : (σ → ℝ) → ℝ} (hg : refl_IsPoly g) (hh : refl_IsPoly h) :
    refl_IsPoly fun x => g x + h x := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p + q, fun x => by simp only [map_add, hp, hq]⟩

theorem good_poly_normalProj {σ : Type} {p n : ℕ} (A : (σ → ℝ) → Matrix (Fin p) (Fin n) ℝ)
    (hA : ∀ i j, refl_IsPoly fun x => A x i j) (a b : Fin p × Fin n) :
    refl_IsPoly fun x => normalProj (A x) a b := by
  have h : (fun x => normalProj (A x) a b) = fun x =>
      ((if a.1 = b.1 then ∑ k, A x k a.2 * A x k b.2 else 0) + A x a.1 b.2 * A x b.1 a.2) * (1 / 2) := by
    funext x
    simp only [normalProj, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    ring
  rw [h]
  refine refl_poly_mul (good_poly_add ?_ (refl_poly_mul (hA _ _) (hA _ _))) (refl_poly_const _)
  by_cases h1 : a.1 = b.1
  · simp only [h1, ↓reduceIte]
    exact refl_poly_sum _ fun k => refl_poly_mul (hA _ _) (hA _ _)
  · simp only [h1, ↓reduceIte]
    exact refl_poly_const _

theorem good_poly_det {σ ι : Type} [Fintype ι] [DecidableEq ι] (M : (σ → ℝ) → Matrix ι ι ℝ)
    (h : ∀ i j, refl_IsPoly fun x => M x i j) : refl_IsPoly fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact refl_poly_sum _ fun s => refl_poly_mul (refl_poly_const _) (refl_poly_prod _ fun i => h _ _)

theorem good_poly_goodDet {n : ℕ} (Ω : Finset (Fin n × Fin n)) :
    ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z, goodDet Ω Z = MvPolynomial.eval (fun a => Z a.1 a.2) p := by
  have h : refl_IsPoly fun z : Fin n × Fin n → ℝ => goodDet Ω (Matrix.of fun i j => z (i, j)) := by
    unfold goodDet
    refine refl_poly_mul ?_ (refl_poly_prod _ fun e => ?_)
    · exact good_poly_det _ fun i j => good_poly_normalProj _ (fun k l => refl_poly_coord (k, l)) _ _
    · exact good_poly_det _ fun i j => good_poly_normalProj _ (fun k l => refl_poly_coord (e k, l)) _ _
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun Z => hp fun a => Z a.1 a.2⟩

theorem good_normalProj_smul {p n : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin n) ℝ) :
    normalProj (c • A) = c ^ 2 • normalProj A := by
  ext a b
  simp only [normalProj, Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_eq_mul]
  split_ifs <;> ring

theorem good_det_smul {p n : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin n) ℝ) (S : Finset (Fin p × Fin n)) :
    ((normalProj (c • A)).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val).det =
      c ^ (2 * S.card) * ((normalProj A).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val).det := by
  rw [good_normalProj_smul]
  change Matrix.det (c ^ 2 • (normalProj A).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val) = _
  rw [Matrix.det_smul, Fintype.card_coe, ← pow_mul]

theorem good_goodDet_smul {n : ℕ} (Ω : Finset (Fin n × Fin n)) (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    goodDet Ω (c • Z) =
      c ^ (2 * (Ωᶜ).card + ∑ e : Fin (n - 2) ↪o Fin n, 2 * ((rowMask e Ω)ᶜ).card) * goodDet Ω Z := by
  have h : ∀ e : Fin (n - 2) ↪o Fin n, (c • Z).submatrix e id = c • Z.submatrix e id := fun _ => rfl
  unfold goodDet
  simp only [h, good_det_smul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

theorem good_normalProj_sign {p n : ℕ} (s : Fin n → ℝ) (A : Matrix (Fin p) (Fin n) ℝ) (a b : Fin p × Fin n) :
    normalProj (A * Matrix.diagonal s) a b = s a.2 * normalProj A a b * s b.2 := by
  have h : ((A * Matrix.diagonal s).transpose * (A * Matrix.diagonal s)) a.2 b.2 =
      s a.2 * (A.transpose * A) a.2 b.2 * s b.2 := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.diagonal_mul,
      ← Matrix.mul_assoc, Matrix.mul_diagonal]
    ring
  simp only [normalProj, Matrix.of_apply]
  rw [h, Matrix.mul_diagonal, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem good_det_sign {p n : ℕ} (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) (A : Matrix (Fin p) (Fin n) ℝ)
    (S : Finset (Fin p × Fin n)) :
    ((normalProj (A * Matrix.diagonal s)).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val).det =
      ((normalProj A).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val).det := by
  have h : (normalProj (A * Matrix.diagonal s)).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val =
      Matrix.diagonal (fun i : S => s i.1.2) *
        (normalProj A).submatrix (Subtype.val : S → Fin p × Fin n) Subtype.val *
        Matrix.diagonal (fun i : S => s i.1.2) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.submatrix_apply,
      good_normalProj_sign]
  have h2 : (∏ i : S, s i.1.2) * (∏ i : S, s i.1.2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases hs i.1.2 with h1 | h1 <;> rw [h1] <;> norm_num
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, h2, one_mul]

theorem good_goodDet_sign {n : ℕ} (Ω : Finset (Fin n × Fin n)) (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (Z : Matrix (Fin n) (Fin n) ℝ) : goodDet Ω (Z * Matrix.diagonal s) = goodDet Ω Z := by
  have h : ∀ e : Fin (n - 2) ↪o Fin n,
      (Z * Matrix.diagonal s).submatrix e id = Z.submatrix e id * Matrix.diagonal s := by
    intro e
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, id_eq]
  unfold goodDet
  simp only [h, good_det_sign s hs]

/-- If some orthogonal matrix is good for `Ω`, then almost every orthogonal matrix is good for `Ω`. -/
theorem haar_not_good_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hgood : Good Ω W)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | ¬ Good Ω (X : Matrix (Fin n) (Fin n) ℝ)} = 0 := by
  have h := haar_zeros_eq_zero (goodDet Ω) (good_poly_goodDet Ω) _ (good_goodDet_smul Ω)
    (good_goodDet_sign Ω) W hW ((good_iff_goodDet_ne_zero Ω hW).1 hgood) μ
  refine measure_mono_null (fun X hX => ?_) h
  change goodDet Ω (X : Matrix (Fin n) (Fin n) ℝ) = 0
  by_contra hne
  exact hX ((good_iff_goodDet_ne_zero Ω X.2).2 hne)

end OrthogonalCompletion

end
