module

public import OrthogonalCompletion.OrbitDefs

/-!
# The dimension of the tangent space

The tangent space of the set of matrices with prescribed singular values has dimension equal to the exact count `D`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The map `M ↦ U M Vᵀ` for orthogonal `U` and `V`. -/
def ot_conj {n : ℕ} (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun M := (U : Matrix (Fin n) (Fin n) ℝ) * M * (V : Matrix (Fin n) (Fin n) ℝ).transpose
  invFun M := (U : Matrix (Fin n) (Fin n) ℝ).transpose * M * (V : Matrix (Fin n) (Fin n) ℝ)
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv M := by
    have hU := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
    have hV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
    calc _ = ((U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ)) * M *
          ((V : Matrix (Fin n) (Fin n) ℝ).transpose * (V : Matrix (Fin n) (Fin n) ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    have hU := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2
    have hV := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 V.2
    calc _ = ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ).transpose) * M *
          ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ).transpose) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

theorem ot_skew_conj {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℝ) :
    U.transpose * A * U - (U.transpose * A * U).transpose = U.transpose * (A - A.transpose) * U := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem ot_tangent_conj {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    ot_conj U V (tangentMap (Matrix.diagonal s)
      ((U : Matrix (Fin n) (Fin n) ℝ).transpose * A * (U : Matrix (Fin n) (Fin n) ℝ),
        (V : Matrix (Fin n) (Fin n) ℝ).transpose * B * (V : Matrix (Fin n) (Fin n) ℝ))) =
      tangentMap (svdMatrix s U V) (A, B) := by
  have hU := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2
  have hV := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 V.2
  have key : ∀ P Q S K L : Matrix (Fin n) (Fin n) ℝ, P * P.transpose = 1 → Q * Q.transpose = 1 →
      P * ((P.transpose * K * P) * S - S * (Q.transpose * L * Q)) * Q.transpose =
        K * (P * S * Q.transpose) - (P * S * Q.transpose) * L := by
    intro P Q S K L hP hQ
    calc _ = (P * P.transpose) * K * (P * S * Q.transpose) -
          (P * S * Q.transpose) * L * (Q * Q.transpose) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
  have h := key (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (Matrix.diagonal s)
    (A - A.transpose) (B - B.transpose) hU hV
  rw [← ot_skew_conj, ← ot_skew_conj] at h
  exact h

theorem ot_range_conj {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    LinearMap.range (tangentMap (svdMatrix s U V)) =
      (LinearMap.range (tangentMap (Matrix.diagonal s))).map
        (ot_conj U V : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
  ext Z
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨A, B⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, ot_tangent_conj s U V A B⟩
  · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    refine ⟨((U : Matrix (Fin n) (Fin n) ℝ) * a * (U : Matrix (Fin n) (Fin n) ℝ).transpose,
      (V : Matrix (Fin n) (Fin n) ℝ) * b * (V : Matrix (Fin n) (Fin n) ℝ).transpose), ?_⟩
    have ha : (U : Matrix (Fin n) (Fin n) ℝ).transpose *
        ((U : Matrix (Fin n) (Fin n) ℝ) * a * (U : Matrix (Fin n) (Fin n) ℝ).transpose) *
        (U : Matrix (Fin n) (Fin n) ℝ) = a := (ot_conj U U).left_inv a
    have hb : (V : Matrix (Fin n) (Fin n) ℝ).transpose *
        ((V : Matrix (Fin n) (Fin n) ℝ) * b * (V : Matrix (Fin n) (Fin n) ℝ).transpose) *
        (V : Matrix (Fin n) (Fin n) ℝ) = b := (ot_conj V V).left_inv b
    rw [← ot_tangent_conj, ha, hb]
    rfl

theorem ot_tangent_diag_apply {n : ℕ} (s : Fin n → ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    tangentMap (Matrix.diagonal s) (A, B) i j = (A i j - A j i) * s j - s i * (B i j - B j i) := by
  change ((A - A.transpose) * Matrix.diagonal s - Matrix.diagonal s * (B - B.transpose)) i j = _
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- The differences and sums of opposite entries that see the range of the derivative at a diagonal matrix. -/
def ot_pairs {n : ℕ} (J K : Finset (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((J → ℝ) × (K → ℝ)) where
  toFun M := (fun p => M p.1.1 p.1.2 - M p.1.2 p.1.1, fun p => M p.1.1 p.1.2 + M p.1.2 p.1.1)
  map_add' M N := by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · simp only [Prod.fst_add, Pi.add_apply, Matrix.add_apply]
      ring
    · simp only [Prod.snd_add, Pi.add_apply, Matrix.add_apply]
      ring
  map_smul' c M := by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

theorem ot_finrank_diag {n : ℕ} (s : Fin n → ℝ) (J K : Finset (Fin n × Fin n))
    (hJ : ∀ p, p ∈ J ↔ p.1 < p.2 ∧ s p.1 + s p.2 ≠ 0) (hK : ∀ p, p ∈ K ↔ p.1 < p.2 ∧ s p.1 ≠ s p.2) :
    Module.finrank ℝ (LinearMap.range (tangentMap (Matrix.diagonal s))) = J.card + K.card := by
  let g := (ot_pairs J K).comp (LinearMap.range (tangentMap (Matrix.diagonal s))).subtype
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨M, ⟨⟨A, B⟩, rfl⟩⟩ h0
    have h1 : ∀ i j : Fin n, i < j →
        tangentMap (Matrix.diagonal s) (A, B) i j = 0 ∧ tangentMap (Matrix.diagonal s) (A, B) j i = 0 := by
      intro i j hij
      have hd : tangentMap (Matrix.diagonal s) (A, B) i j - tangentMap (Matrix.diagonal s) (A, B) j i = 0 := by
        by_cases hs : s i + s j = 0
        · have hsj : s j = -s i := by linear_combination hs
          rw [ot_tangent_diag_apply, ot_tangent_diag_apply, hsj]
          ring
        · exact congrFun (congrArg Prod.fst h0) ⟨(i, j), (hJ _).2 ⟨hij, hs⟩⟩
      have hp : tangentMap (Matrix.diagonal s) (A, B) i j + tangentMap (Matrix.diagonal s) (A, B) j i = 0 := by
        by_cases hs : s i = s j
        · rw [ot_tangent_diag_apply, ot_tangent_diag_apply, hs]
          ring
        · exact congrFun (congrArg Prod.snd h0) ⟨(i, j), (hK _).2 ⟨hij, hs⟩⟩
      constructor <;> linarith
    apply Subtype.ext
    change tangentMap (Matrix.diagonal s) (A, B) = 0
    ext i j
    rw [Matrix.zero_apply]
    rcases lt_trichotomy i j with h | h | h
    · exact (h1 i j h).1
    · subst h
      rw [ot_tangent_diag_apply]
      ring
    · exact (h1 j i h).2
  have hsurj : Function.Surjective g := by
    rintro ⟨u, v⟩
    let a : Fin n → Fin n → ℝ := fun i j => (if h : (i, j) ∈ J then u ⟨(i, j), h⟩ else 0) / (s i + s j)
    let b : Fin n → Fin n → ℝ := fun i j => (if h : (i, j) ∈ K then v ⟨(i, j), h⟩ else 0) / (s j - s i)
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i < j then (a i j + b i j) / 2 else 0
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i < j then (b i j - a i j) / 2 else 0
    have hA : ∀ i j : Fin n, i < j → A i j = (a i j + b i j) / 2 ∧ A j i = 0 := fun i j h =>
      ⟨by simp only [A, Matrix.of_apply, h, ↓reduceIte], by simp only [A, Matrix.of_apply, h.not_gt, ↓reduceIte]⟩
    have hB : ∀ i j : Fin n, i < j → B i j = (b i j - a i j) / 2 ∧ B j i = 0 := fun i j h =>
      ⟨by simp only [B, Matrix.of_apply, h, ↓reduceIte], by simp only [B, Matrix.of_apply, h.not_gt, ↓reduceIte]⟩
    refine ⟨⟨_, ⟨(A, B), rfl⟩⟩, Prod.ext (funext fun p => ?_) (funext fun p => ?_)⟩
    · obtain ⟨⟨i, j⟩, hp⟩ := p
      obtain ⟨hij, hs⟩ := (hJ _).1 hp
      change tangentMap (Matrix.diagonal s) (A, B) i j - tangentMap (Matrix.diagonal s) (A, B) j i = u ⟨(i, j), hp⟩
      have ha : a i j * (s i + s j) = u ⟨(i, j), hp⟩ := by
        simp only [a, hp, ↓reduceDIte]
        exact div_mul_cancel₀ _ hs
      rw [ot_tangent_diag_apply, ot_tangent_diag_apply, (hA i j hij).1, (hA i j hij).2, (hB i j hij).1,
        (hB i j hij).2, ← ha]
      ring
    · obtain ⟨⟨i, j⟩, hp⟩ := p
      obtain ⟨hij, hs⟩ := (hK _).1 hp
      change tangentMap (Matrix.diagonal s) (A, B) i j + tangentMap (Matrix.diagonal s) (A, B) j i = v ⟨(i, j), hp⟩
      have hb : b i j * (s j - s i) = v ⟨(i, j), hp⟩ := by
        simp only [b, hp, ↓reduceDIte]
        exact div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hs))
      rw [ot_tangent_diag_apply, ot_tangent_diag_apply, (hA i j hij).1, (hA i j hij).2, (hB i j hij).1,
        (hB i j hij).2, ← hb]
      ring
  rw [(LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe]

/-- The derivative of `(U, V) ↦ U S Vᵀ` has rank `D` at every point. -/
theorem finrank_range_tangentMap {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range (tangentMap (svdMatrix s U V))) = exactCount s := by
  rw [ot_range_conj, LinearEquiv.finrank_map_eq]
  unfold exactCount
  exact ot_finrank_diag s _ _ (fun p => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])
    (fun p => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])

end OrthogonalCompletion

end
