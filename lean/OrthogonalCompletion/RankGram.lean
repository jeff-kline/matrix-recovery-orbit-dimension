module

public import OrthogonalCompletion.GoodDet
public import OrthogonalCompletion.OrbitDefs

/-!
# The rank of the revealed entries as the rank of a matrix

The rank of the revealed entries on the tangent space at `X` is the rank of an explicit matrix whose entries are
linear in `X`. Determinants of its Gram matrix are polynomials in `X` that detect the rank and do not change when
rows or columns of `X` change sign.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The matrix of `(A, B) ↦ tangentMap X (A, B)` in the entries of `A` and `B`. -/
def gr_F {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ :=
  Matrix.of fun a => Sum.elim
    (fun q => (if q.1 = a.1 then X q.2 a.2 else 0) - (if q.2 = a.1 then X q.1 a.2 else 0))
    (fun q => (if q.1 = a.2 then X a.1 q.2 else 0) - (if q.2 = a.2 then X a.1 q.1 else 0))

/-- The Gram determinant of the rows of `gr_F X` in `I`. -/
noncomputable def gr_det {n : ℕ} (I : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((gr_F X).submatrix (Subtype.val : I → Fin n × Fin n) id *
    ((gr_F X).submatrix (Subtype.val : I → Fin n × Fin n) id).transpose).det

theorem gr_sum_fst {n : ℕ} (i : Fin n) (g : Fin n → Fin n → ℝ) :
    (∑ q : Fin n × Fin n, if q.1 = i then g q.1 q.2 else 0) = ∑ k, g i k := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem gr_sum_snd {n : ℕ} (i : Fin n) (g : Fin n → Fin n → ℝ) :
    (∑ q : Fin n × Fin n, if q.2 = i then g q.1 q.2 else 0) = ∑ k, g k i := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem gr_F_mulVec {n : ℕ} (X A B : Matrix (Fin n) (Fin n) ℝ) (a : Fin n × Fin n) :
    (gr_F X).mulVec (Sum.elim (fun q => A q.1 q.2) (fun q => B q.1 q.2)) a =
      tangentMap X (A, B) a.1 a.2 := by
  have h1 : (∑ q : Fin n × Fin n,
      ((if q.1 = a.1 then X q.2 a.2 else 0) - (if q.2 = a.1 then X q.1 a.2 else 0)) * A q.1 q.2) =
      (∑ k, X k a.2 * A a.1 k) - ∑ k, X k a.2 * A k a.1 := by
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    rw [gr_sum_fst a.1 (fun k l => X l a.2 * A k l), gr_sum_snd a.1 (fun k l => X k a.2 * A k l)]
  have h2 : (∑ q : Fin n × Fin n,
      ((if q.1 = a.2 then X a.1 q.2 else 0) - (if q.2 = a.2 then X a.1 q.1 else 0)) * B q.1 q.2) =
      (∑ k, X a.1 k * B a.2 k) - ∑ k, X a.1 k * B k a.2 := by
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    rw [gr_sum_fst a.2 (fun k l => X a.1 l * B k l), gr_sum_snd a.2 (fun k l => X a.1 k * B k l)]
  have h3 : tangentMap X (A, B) a.1 a.2 =
      (∑ k, (A a.1 k - A k a.1) * X k a.2) - ∑ k, X a.1 k * (B k a.2 - B a.2 k) := by
    change ((A - A.transpose) * X - X * (B - B.transpose)) a.1 a.2 = _
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h4 : (gr_F X).mulVec (Sum.elim (fun q => A q.1 q.2) (fun q => B q.1 q.2)) a =
      ((∑ k, X k a.2 * A a.1 k) - ∑ k, X k a.2 * A k a.1) +
        ((∑ k, X a.1 k * B a.2 k) - ∑ k, X a.1 k * B k a.2) := by
    rw [← h1, ← h2]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gr_F, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr]
  have h5 : (∑ k, (A a.1 k - A k a.1) * X k a.2) =
      (∑ k, X k a.2 * A a.1 k) - ∑ k, X k a.2 * A k a.1 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h6 : (∑ k, X a.1 k * (B k a.2 - B a.2 k)) =
      (∑ k, X a.1 k * B k a.2) - ∑ k, X a.1 k * B a.2 k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3, h4, h5, h6]
  ring

theorem gr_revealedRank_eq {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    revealedRank Ω X = ((gr_F X).submatrix (Subtype.val : Ω → Fin n × Fin n) id).rank := by
  have h : (((LinearMap.range (tangentMap X)).map (entriesMap n)).map
      (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → Fin n × Fin n))) =
      LinearMap.range ((gr_F X).submatrix (Subtype.val : Ω → Fin n × Fin n) id).mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨A, B⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Sum.elim (fun q => A q.1 q.2) (fun q => B q.1 q.2), funext fun a => gr_F_mulVec X A B a.1⟩
    · rintro ⟨v, rfl⟩
      refine ⟨_, ⟨_, ⟨(Matrix.of fun i j => v (Sum.inl (i, j)), Matrix.of fun i j => v (Sum.inr (i, j))), rfl⟩,
        rfl⟩, funext fun a => ?_⟩
      have hv : Sum.elim (fun q : Fin n × Fin n => (Matrix.of fun i j => v (Sum.inl (i, j))) q.1 q.2)
          (fun q : Fin n × Fin n => (Matrix.of fun i j => v (Sum.inr (i, j))) q.1 q.2) = v := by
        funext p
        cases p <;> rfl
      have h' := gr_F_mulVec X (Matrix.of fun i j => v (Sum.inl (i, j)))
        (Matrix.of fun i j => v (Sum.inr (i, j))) a.1
      rw [hv] at h'
      exact h'.symm
  unfold revealedRank Matrix.rank
  rw [h]

theorem gr_card_le_of_det_ne_zero {n : ℕ} (I Ω : Finset (Fin n × Fin n)) (hI : I ⊆ Ω)
    (X : Matrix (Fin n) (Fin n) ℝ) (h : gr_det I X ≠ 0) : I.card ≤ revealedRank Ω X := by
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Matrix.rank_self_mul_transpose, Fintype.card_coe] at h1
  rw [gr_revealedRank_eq, ← h1]
  exact Matrix.rank_submatrix_le ((gr_F X).submatrix (Subtype.val : Ω → Fin n × Fin n) id)
    (fun i : I => (⟨i.1, hI i.2⟩ : Ω)) id

theorem gr_det_ne_zero_of_linearIndependent {m k : Type} [Fintype m] [DecidableEq m] [Fintype k]
    (M : Matrix m k ℝ) (h : LinearIndependent ℝ M.row) : (M * M.transpose).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have h1 : M.mulVec (Matrix.vecMul v M) = 0 := by
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
    exact hvM
  have h2 : dotProduct (Matrix.vecMul v M) (Matrix.vecMul v M) = 0 := by
    rw [← Matrix.dotProduct_mulVec, h1, dotProduct_zero]
  have h3 : Matrix.vecMul v M = 0 := dotProduct_self_eq_zero.1 h2
  apply hv
  apply Matrix.vecMul_injective_iff.2 h
  change Matrix.vecMul v M = Matrix.vecMul 0 M
  rw [h3, Matrix.zero_vecMul]

theorem gr_exists_det_ne_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ I ⊆ Ω, I.card = revealedRank Ω X ∧ gr_det I X ≠ 0 := by
  classical
  let M := (gr_F X).submatrix (Subtype.val : Ω → Fin n × Fin n) id
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range M.row)
  have : Fintype b := ((Set.finite_range M.row).subset hb).fintype
  choose g hg using fun x : b => hb x.2
  let g' : b → Fin n × Fin n := fun x => (g x).1
  have hg' : Function.Injective g' := by
    intro x y hxy
    have h : g x = g y := Subtype.ext hxy
    apply Subtype.ext
    rw [← hg x, ← hg y, h]
  let I := Finset.univ.image g'
  have hmem : ∀ x : b, g' x ∈ I := fun x => Finset.mem_image_of_mem g' (Finset.mem_univ x)
  let e : b ≃ I := Equiv.ofBijective (fun x => ⟨g' x, hmem x⟩)
    ⟨fun x y h => hg' (show g' x = g' y from congrArg (fun z : I => z.1) h), fun y => by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨I, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    exact (g x).2
  · have h1 : Module.finrank ℝ (Submodule.span ℝ b) = b.toFinset.card := finrank_span_set_eq_card hli
    rw [gr_revealedRank_eq]
    change I.card = M.rank
    rw [M.rank_eq_finrank_span_row, ← hspan, h1, Set.toFinset_card, Finset.card_image_of_injective _ hg',
      Finset.card_univ]
  · refine gr_det_ne_zero_of_linearIndependent _ ((linearIndependent_equiv e).1 ?_)
    have h : ((gr_F X).submatrix (Subtype.val : I → Fin n × Fin n) id).row ∘ e = (Subtype.val : b → _) := by
      funext x
      exact hg x
    rw [h]
    exact hli

theorem gr_det_sign {n : ℕ} (I : Finset (Fin n × Fin n)) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n × Fin n → ℝ) (t : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ) (hd : ∀ a, d a * d a = 1)
    (ht : ∀ p, t p * t p = 1) (h : ∀ a p, gr_F Y a p = d a * gr_F X a p * t p) : gr_det I Y = gr_det I X := by
  have h1 : (gr_F Y).submatrix (Subtype.val : I → Fin n × Fin n) id =
      Matrix.diagonal (fun a : I => d a.1) * (gr_F X).submatrix (Subtype.val : I → Fin n × Fin n) id *
        Matrix.diagonal t := by
    ext a p
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact h a.1 p
  have h2 : Matrix.diagonal t * Matrix.diagonal t = 1 := by
    rw [Matrix.diagonal_mul_diagonal, funext ht, Matrix.diagonal_one]
  have h3 : (∏ a : I, d a.1) * (∏ a : I, d a.1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => hd a.1
  have h4 : ∀ (D : Matrix I I ℝ) (M : Matrix I ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ),
      D.transpose = D → (D * M * Matrix.diagonal t) * (D * M * Matrix.diagonal t).transpose =
        D * (M * M.transpose) * D := by
    intro D M hD
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal t) (Matrix.diagonal t), h2, Matrix.one_mul]
  unfold gr_det
  rw [h1, h4 _ _ (Matrix.diagonal_transpose _), Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_right_comm, h3, one_mul]

theorem gr_det_sign_rows {n : ℕ} (I : Finset (Fin n × Fin n)) (e : Fin n → ℝ) (he : ∀ j, e j = 1 ∨ e j = -1)
    (X : Matrix (Fin n) (Fin n) ℝ) : gr_det I (Matrix.diagonal e * X) = gr_det I X := by
  have h2 : ∀ j, e j * e j = 1 := fun j => by
    rcases he j with h | h <;> rw [h] <;> norm_num
  refine gr_det_sign I X _ (fun a => e a.1) (Sum.elim (fun q => e q.1 * e q.2) fun _ => 1)
    (fun a => h2 a.1) (fun p => ?_) (fun a p => ?_)
  · rcases p with q | q
    · change (e q.1 * e q.2) * (e q.1 * e q.2) = 1
      rw [mul_mul_mul_comm, h2, h2, one_mul]
    · exact one_mul 1
  · rcases p with q | q
    · have k1 : (if q.1 = a.1 then e q.2 * X q.2 a.2 else 0) =
          e a.1 * (if q.1 = a.1 then X q.2 a.2 else 0) * (e q.1 * e q.2) := by
        split_ifs with h
        · rw [h]
          linear_combination (-(e q.2 * X q.2 a.2)) * h2 a.1
        · ring
      have k2 : (if q.2 = a.1 then e q.1 * X q.1 a.2 else 0) =
          e a.1 * (if q.2 = a.1 then X q.1 a.2 else 0) * (e q.1 * e q.2) := by
        split_ifs with h
        · rw [h]
          linear_combination (-(e q.1 * X q.1 a.2)) * h2 a.1
        · ring
      simp only [gr_F, Matrix.of_apply, Sum.elim_inl, Matrix.diagonal_mul]
      rw [k1, k2]
      ring
    · simp only [gr_F, Matrix.of_apply, Sum.elim_inr, Matrix.diagonal_mul]
      split_ifs <;> ring

theorem gr_det_sign_cols {n : ℕ} (I : Finset (Fin n × Fin n)) (e : Fin n → ℝ) (he : ∀ j, e j = 1 ∨ e j = -1)
    (X : Matrix (Fin n) (Fin n) ℝ) : gr_det I (X * Matrix.diagonal e) = gr_det I X := by
  have h2 : ∀ j, e j * e j = 1 := fun j => by
    rcases he j with h | h <;> rw [h] <;> norm_num
  refine gr_det_sign I X _ (fun a => e a.2) (Sum.elim (fun _ => 1) fun q => e q.1 * e q.2)
    (fun a => h2 a.2) (fun p => ?_) (fun a p => ?_)
  · rcases p with q | q
    · exact one_mul 1
    · change (e q.1 * e q.2) * (e q.1 * e q.2) = 1
      rw [mul_mul_mul_comm, h2, h2, one_mul]
  · rcases p with q | q
    · simp only [gr_F, Matrix.of_apply, Sum.elim_inl, Matrix.mul_diagonal]
      split_ifs <;> ring
    · have k1 : (if q.1 = a.2 then X a.1 q.2 * e q.2 else 0) =
          e a.2 * (if q.1 = a.2 then X a.1 q.2 else 0) * (e q.1 * e q.2) := by
        split_ifs with h
        · rw [h]
          linear_combination (-(e q.2 * X a.1 q.2)) * h2 a.2
        · ring
      have k2 : (if q.2 = a.2 then X a.1 q.1 * e q.1 else 0) =
          e a.2 * (if q.2 = a.2 then X a.1 q.1 else 0) * (e q.1 * e q.2) := by
        split_ifs with h
        · rw [h]
          linear_combination (-(e q.1 * X a.1 q.1)) * h2 a.2
        · ring
      simp only [gr_F, Matrix.of_apply, Sum.elim_inr, Matrix.mul_diagonal]
      rw [k1, k2]
      ring

theorem gr_F_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : gr_F (c • X) = c • gr_F X := by
  ext a p
  rcases p with q | q <;>
  · simp only [gr_F, Matrix.of_apply, Matrix.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    split_ifs <;> ring

theorem gr_det_smul {n : ℕ} (I : Finset (Fin n × Fin n)) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    gr_det I (c • X) = c ^ (2 * I.card) * gr_det I X := by
  unfold gr_det
  rw [gr_F_smul]
  change (c • (gr_F X).submatrix (Subtype.val : I → Fin n × Fin n) id *
    (c • (gr_F X).submatrix (Subtype.val : I → Fin n × Fin n) id).transpose).det = _
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.det_smul, Fintype.card_coe,
    ← pow_two, ← pow_mul]

theorem gr_poly_ite {σ : Type} (P : Prop) [Decidable P] {g : (σ → ℝ) → ℝ} (hg : refl_IsPoly g) :
    refl_IsPoly fun x => if P then g x else 0 := by
  by_cases h : P
  · simp only [h, ↓reduceIte]
    exact hg
  · simp only [h, ↓reduceIte]
    exact refl_poly_const _

theorem gr_poly_det {σ : Type} {n : ℕ} (I : Finset (Fin n × Fin n)) (M : (σ → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, refl_IsPoly fun x => M x i j) : refl_IsPoly fun x => gr_det I (M x) := by
  have hF : ∀ a p, refl_IsPoly fun x => gr_F (M x) a p := by
    intro a p
    rcases p with q | q
    · exact refl_poly_sub (gr_poly_ite _ (hM _ _)) (gr_poly_ite _ (hM _ _))
    · exact refl_poly_sub (gr_poly_ite _ (hM _ _)) (gr_poly_ite _ (hM _ _))
  refine good_poly_det _ fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact refl_poly_sum _ fun p => refl_poly_mul (hF _ _) (hF _ _)

theorem gr_continuous_det {n : ℕ} (I : Finset (Fin n × Fin n)) : Continuous (gr_det I) := by
  have hF : Continuous (gr_F (n := n)) := by
    refine continuous_matrix fun a p => ?_
    have h : ∀ (P : Prop) [Decidable P] (i j : Fin n),
        Continuous fun X : Matrix (Fin n) (Fin n) ℝ => if P then X i j else 0 := by
      intro P _ i j
      by_cases hP : P
      · simp only [hP, ↓reduceIte]
        exact continuous_id.matrix_elem i j
      · simp only [hP, ↓reduceIte]
        exact continuous_const
    rcases p with q | q
    · exact (h _ _ _).sub (h _ _ _)
    · exact (h _ _ _).sub (h _ _ _)
  have h := hF.matrix_submatrix (Subtype.val : I → Fin n × Fin n) id
  exact (h.matrix_mul h.matrix_transpose).matrix_det

end OrthogonalCompletion

end
