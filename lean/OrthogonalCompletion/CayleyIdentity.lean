module

public import OrthogonalCompletion.CayleyPath
public import OrthogonalCompletion.DetBound

/-!
# Identities and size estimates for the Cayley transform

Helpers for `CayleyVolume.lean`: the difference of two values of the transform, a comparison of the sum of the squares
of the entries, and the matrix of the map `H ↦ P H Pᵀ` on skew-symmetric matrices in the entries above the diagonal.
-/

@[expose] public section

namespace OrthogonalCompletion

section Identities

variable {n : ℕ}

theorem cvl_unit (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.transpose = -K) : IsUnit (1 + K).det :=
  isUnit_iff_ne_zero.2 (cha_det K hK)

theorem cvl_unit' (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.transpose = -K) : IsUnit (1 - K).det := by
  rw [sub_eq_add_neg]
  exact cvl_unit _ (by rw [Matrix.transpose_neg, hK])

theorem cvl_two (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.transpose = -K) :
    (1 - K) * (1 + K)⁻¹ = (2 : ℝ) • (1 + K)⁻¹ - 1 := by
  have h : 1 - K = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + K) := by
    rw [two_smul]; abel
  rw [h, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ (cvl_unit K hK)]

theorem cvl_sub (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hB : B.transpose = -B) :
    (1 - B) * (1 + B)⁻¹ - (1 - A) * (1 + A)⁻¹ = (2 : ℝ) • ((1 + A)⁻¹ * (A - B) * (1 + B)⁻¹) := by
  have h : (1 + B)⁻¹ - (1 + A)⁻¹ = (1 + A)⁻¹ * (A - B) * (1 + B)⁻¹ := by
    have e : A - B = (1 + A) - (1 + B) := by abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ (cvl_unit A hA), Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (cvl_unit B hB), Matrix.mul_one]
  rw [cvl_two A hA, cvl_two B hB, ← h, smul_sub]
  abel

theorem cvl_inj (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hB : B.transpose = -B)
    (h : (1 - A) * (1 + A)⁻¹ = (1 - B) * (1 + B)⁻¹) : A = B := by
  rw [cvl_two A hA, cvl_two B hB] at h
  have h1 : (1 + A)⁻¹ = (1 + B)⁻¹ :=
    smul_right_injective (Matrix (Fin n) (Fin n) ℝ) (two_ne_zero (α := ℝ)) (sub_left_inj.1 h)
  have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹) h1
  simp only [Matrix.nonsing_inv_nonsing_inv _ (cvl_unit A hA),
    Matrix.nonsing_inv_nonsing_inv _ (cvl_unit B hB)] at h2
  exact add_left_cancel h2

theorem cvl_diff (B B' E E' h : Matrix (Fin n) (Fin n) ℝ) (hB : B.transpose = -B) (hB' : B'.transpose = -B')
    (hE : E.transpose = -E) (hE' : E'.transpose = -E')
    (h1 : (1 - B) * (1 + B)⁻¹ = (1 - E) * (1 + E)⁻¹ * h)
    (h2 : (1 - B') * (1 + B')⁻¹ = (1 - E') * (1 + E')⁻¹ * h) :
    B' - B = (1 + B) * (1 + E)⁻¹ * (E' - E) * ((1 + E')⁻¹ * h * (1 + B')) := by
  have h3 : (1 + B)⁻¹ * (B - B') * (1 + B')⁻¹ = (1 + E)⁻¹ * (E - E') * (1 + E')⁻¹ * h := by
    apply smul_right_injective (Matrix (Fin n) (Fin n) ℝ) (two_ne_zero (α := ℝ))
    change (2 : ℝ) • ((1 + B)⁻¹ * (B - B') * (1 + B')⁻¹) = (2 : ℝ) • ((1 + E)⁻¹ * (E - E') * (1 + E')⁻¹ * h)
    rw [← cvl_sub B B' hB hB', ← Matrix.smul_mul, ← cvl_sub E E' hE hE', h1, h2]
    exact (Matrix.sub_mul _ _ _).symm
  have h4 := congrArg (fun M => (1 + B) * M * (1 + B')) h3
  simp only [Matrix.mul_assoc] at h4
  rw [Matrix.nonsing_inv_mul _ (cvl_unit B' hB'), Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_left _ _ (cvl_unit B hB)] at h4
  have h5 : B' - B = -(B - B') := by abel
  have h6 : E' - E = -(E - E') := by abel
  rw [h5, h6, h4]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

theorem cvl_trans (B E h : Matrix (Fin n) (Fin n) ℝ) (hB : B.transpose = -B) (hE : E.transpose = -E)
    (h1 : (1 - B) * (1 + B)⁻¹ = (1 - E) * (1 + E)⁻¹ * h) :
    ((1 + B) * (1 + E)⁻¹).transpose = (1 + E)⁻¹ * h * (1 + B) := by
  have t1 : (1 + B).transpose = 1 - B := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hB, ← sub_eq_add_neg]
  have t2 : (1 + E).transpose = 1 - E := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hE, ← sub_eq_add_neg]
  have h2 : 1 - B = (1 - E) * (1 + E)⁻¹ * h * (1 + B) := by
    rw [← h1, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (cvl_unit B hB), Matrix.mul_one]
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, t1, t2, h2]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ (cvl_unit' E hE)]

theorem cvl_vec (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) (x y : Fin n → ℝ)
    (h : (1 + E).mulVec x = y) : dotProduct x x ≤ dotProduct y y := by
  have h1 : dotProduct x (E.mulVec x) = -dotProduct x (E.mulVec x) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hE, Matrix.neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have h2 : dotProduct x (E.mulVec x) = 0 := by linarith
  have h3 : 0 ≤ dotProduct (E.mulVec x) (E.mulVec x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← h, Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (E.mulVec x) x, h2]
  linarith

theorem cvl_frob (E N : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) :
    ∑ i, ∑ j, ((1 + E)⁻¹ * N) i j ^ 2 ≤ ∑ i, ∑ j, N i j ^ 2 := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := cvl_vec E hE (fun i => ((1 + E)⁻¹ * N) i j) (fun i => N i j) (by
    funext i
    change ((1 + E) * ((1 + E)⁻¹ * N)) i j = N i j
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (cvl_unit E hE)])
  simpa only [dotProduct, sq] using h

theorem cvl_size (E B : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) (hB : B.transpose = -B)
    (hb : ∀ i j, B i j ^ 2 ≤ 1 / (n : ℝ)) :
    ∑ i, ∑ j, ((1 + B) * (1 + E)⁻¹) i j ^ 2 ≤ 2 * (n : ℝ) := by
  have t1 : (1 + B).transpose = 1 - B := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hB, ← sub_eq_add_neg]
  have hE' : (-E).transpose = -(-E) := by rw [Matrix.transpose_neg, hE]
  have h1 : ((1 + B) * (1 + E)⁻¹).transpose = (1 + -E)⁻¹ * (1 - B) := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, t1, Matrix.transpose_add, Matrix.transpose_one, hE]
  have h2 : ∑ i, ∑ j, ((1 + B) * (1 + E)⁻¹) i j ^ 2 = ∑ i, ∑ j, ((1 + -E)⁻¹ * (1 - B)) i j ^ 2 := by
    rw [← h1, Finset.sum_comm]
    rfl
  have h3 : ∀ i j, (1 - B) i j ^ 2 = (if i = j then (1 : ℝ) else 0) + B i j ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : B i i = -B i i := congrFun (congrFun hB i) i
      have h00 : B i i = 0 := by linarith
      simp [h00]
    · simp [hij]
  have h4 : ∑ i, ∑ j, (1 - B) i j ^ 2 = (n : ℝ) + ∑ i, ∑ j, B i j ^ 2 := by
    simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h5 : ∑ i, ∑ j, B i j ^ 2 ≤ (n : ℝ) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne (n : ℝ) 0 with h | h
    · simp [h]
    · exact le_of_eq (by field_simp)
  rw [h2]
  refine (cvl_frob (-E) (1 - B) hE').trans ?_
  rw [h4]
  linarith

end Identities

section Pairs

variable {n : ℕ}

theorem cvl_pairs (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (f p.1.1 p.1.2 + f p.1.2 p.1.1) ≤ ∑ i, ∑ j, f i j := by
  have h1 : ∑ x ∈ Finset.univ.image (fun p : {p : Fin n × Fin n // p.1 < p.2} => p.1), f x.1 x.2 =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 :=
    Finset.sum_image fun a _ b _ h => Subtype.ext h
  have h2 : ∑ x ∈ Finset.univ.image (fun p : {p : Fin n × Fin n // p.1 < p.2} => p.1.swap), f x.1 x.2 =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.2 p.1.1 :=
    Finset.sum_image fun a _ b _ h => Subtype.ext (Prod.swap_injective h)
  have hd : Disjoint (Finset.univ.image (fun p : {p : Fin n × Fin n // p.1 < p.2} => p.1))
      (Finset.univ.image (fun p : {p : Fin n × Fin n // p.1 < p.2} => p.1.swap)) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, _, hq⟩ := Finset.mem_image.1 hy
    have h3 : p.1.2 < p.1.1 := by
      rw [← hq]
      exact q.2
    exact lt_irrefl _ (p.2.trans h3)
  rw [Finset.sum_add_distrib, ← h1, ← h2, ← Finset.sum_union hd, ← Fintype.sum_prod_type']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x.1 x.2

theorem cvl_card (n : ℕ) : n * n ≤ n + 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
  let f : Fin n × Fin n → Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}) :=
    fun p => if h : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, h⟩)
      else if h' : p.2 < p.1 then Sum.inr (Sum.inr ⟨p.swap, h'⟩) else Sum.inl p.1
  let g : Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}) → Fin n × Fin n :=
    Sum.elim (fun i => (i, i)) (Sum.elim (fun p => p.1) fun p => p.1.swap)
  have hgf : Function.LeftInverse g f := by
    intro p
    by_cases h : p.1 < p.2
    · simp only [f, dite_eq_left h, g, Sum.elim_inr, Sum.elim_inl]
    by_cases h' : p.2 < p.1
    · simp only [f, dite_eq_right h, dite_eq_left h', g, Sum.elim_inr, Prod.swap_swap]
    · simp only [f, dite_eq_right h, dite_eq_right h', g, Sum.elim_inl]
      exact Prod.ext rfl (le_antisymm (not_lt.1 h') (not_lt.1 h))
  have := Fintype.card_le_of_injective f hgf.injective
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at this
  omega

/-- The matrix of `H ↦ P H Pᵀ` on skew-symmetric matrices, in the entries above the diagonal. -/
def cvl_T (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} ℝ :=
  Matrix.of fun p q => P p.1.1 q.1.1 * P p.1.2 q.1.2 - P p.1.1 q.1.2 * P p.1.2 q.1.1

theorem cvl_T_sq (P : Matrix (Fin n) (Fin n) ℝ) :
    ∑ p, ∑ q, cvl_T P p q ^ 2 ≤ (∑ i, ∑ j, P i j ^ 2) ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℝ, r = fun i => ∑ k, P i k ^ 2 := ⟨_, rfl⟩
  have h1 : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      ∑ q, cvl_T P p q ^ 2 ≤ r p.1.1 * r p.1.2 + r p.1.2 * r p.1.1 := by
    intro p
    have h2 := cvl_pairs (fun k l => P p.1.1 k ^ 2 * P p.1.2 l ^ 2) (fun k l => by positivity)
    have h3 : ∑ k, ∑ l, P p.1.1 k ^ 2 * P p.1.2 l ^ 2 = r p.1.1 * r p.1.2 := by
      rw [hr]
      exact (Finset.sum_mul_sum _ _ _ _).symm
    rw [h3] at h2
    have h4 : ∑ q, cvl_T P p q ^ 2 ≤ ∑ q : {p : Fin n × Fin n // p.1 < p.2},
        2 * (P p.1.1 q.1.1 ^ 2 * P p.1.2 q.1.2 ^ 2 + P p.1.1 q.1.2 ^ 2 * P p.1.2 q.1.1 ^ 2) := by
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [cvl_T, Matrix.of_apply]
      nlinarith [sq_nonneg (P p.1.1 q.1.1 * P p.1.2 q.1.2 + P p.1.1 q.1.2 * P p.1.2 q.1.1)]
    rw [← Finset.mul_sum] at h4
    have h5 : r p.1.2 * r p.1.1 = r p.1.1 * r p.1.2 := mul_comm _ _
    linarith
  have h6 := cvl_pairs (fun i j => r i * r j) (fun i j => by
    rw [hr]
    exact mul_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _))
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (h6.trans (le_of_eq ?_))
  rw [← Finset.sum_mul_sum, sq, hr]

theorem cvl_T_det (E B : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) (hB : B.transpose = -B)
    (hb : ∀ i j, B i j ^ 2 ≤ 1 / (n : ℝ)) :
    |(cvl_T ((1 + B) * (1 + E)⁻¹)).det| ≤ 4 ^ Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
  refine abs_det_le_pow _ (by norm_num) ?_
  rcases Nat.eq_zero_or_pos (Fintype.card {p : Fin n × Fin n // p.1 < p.2}) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    simp
  have hn : 2 ≤ n := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 h0
    have h1 : p.1.1.val < p.1.2.val := p.2
    have h2 := p.1.2.isLt
    omega
  have h3 := cvl_T_sq ((1 + B) * (1 + E)⁻¹)
  have h4 := cvl_size E B hE hB hb
  have h5 : (0 : ℝ) ≤ ∑ i, ∑ j, ((1 + B) * (1 + E)⁻¹) i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h6 : (n : ℝ) * n ≤ n + 2 * (Fintype.card {p : Fin n × Fin n // p.1 < p.2} : ℝ) := by
    exact_mod_cast cvl_card n
  have h7 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine h3.trans ((pow_le_pow_left₀ h5 h4 2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) n)]

theorem cvl_sum_ext (H : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (g : Fin n → Fin n → ℝ) :
    ∑ k, ∑ l, (if h : k < l then H ⟨(k, l), h⟩ else 0) * g k l = ∑ q, H q * g q.1.1 q.1.2 := by
  rw [← Fintype.sum_prod_type' (f := fun k l => (if h : k < l then H ⟨(k, l), h⟩ else 0) * g k l)]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (fun p : {p : Fin n × Fin n // p.1 < p.2} => p.1)))]
  · rw [Finset.sum_image fun a _ b _ h => Subtype.ext h]
    exact Finset.sum_congr rfl fun q _ => by rw [dite_eq_left q.2]
  · intro x _ hx
    have h : ¬x.1 < x.2 := fun h => hx (Finset.mem_image.2 ⟨⟨x, h⟩, Finset.mem_univ _, rfl⟩)
    rw [dite_eq_right h, zero_mul]

end Pairs

/-! The skew-symmetric matrix and the transform in the coordinates above the diagonal. -/

section Coordinates

variable (n : ℕ)

/-- The entries `a` above the diagonal and zeros elsewhere. -/
def cvl_ext (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : Fin n × Fin n → ℝ :=
  fun x => if h : x.1 < x.2 then a ⟨x, h⟩ else 0

/-- The skew-symmetric matrix with entries `a` above the diagonal. -/
noncomputable def cvl_K (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pa_K n (cvl_ext n a)

/-- The Cayley transform of `cvl_K n a`. -/
noncomputable def cvl_C (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cha_E n (cvl_ext n a)

theorem cvl_K_skew (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : (cvl_K n a).transpose = -(cvl_K n a) :=
  pa_K_transpose n _

theorem cvl_C_eq (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
    cvl_C n a = (1 - cvl_K n a) * (1 + cvl_K n a)⁻¹ :=
  cha_E_eq n _

theorem cvl_K_apply (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (i j : Fin n) :
    cvl_K n a i j = cvl_ext n a (i, j) - cvl_ext n a (j, i) := rfl

theorem cvl_K_pos (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (q : {p : Fin n × Fin n // p.1 < p.2}) :
    cvl_K n a q.1.1 q.1.2 = a q := by
  have h1 : cvl_ext n a (q.1.1, q.1.2) = a q := dite_eq_left q.2
  have h2 : cvl_ext n a (q.1.2, q.1.1) = 0 := dite_eq_right (not_lt.2 (le_of_lt q.2))
  rw [cvl_K_apply, h1, h2, sub_zero]

theorem cvl_K_of_skew (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.transpose = -G) :
    cvl_K n (fun q => G q.1.1 q.1.2) = G := by
  have h : ∀ i j, G j i = -G i j := fun i j => congrFun (congrFun hG i) j
  ext i j
  rw [cvl_K_apply]
  unfold cvl_ext
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [dite_eq_left hij, dite_eq_right (not_lt.2 (le_of_lt hij)), sub_zero]
  · subst hij
    rw [sub_self]
    linarith [h i i]
  · rw [dite_eq_right (not_lt.2 (le_of_lt hij)), dite_eq_left hij, zero_sub]
    change -G j i = G i j
    rw [h i j, neg_neg]

theorem cvl_K_sub (a b : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : cvl_K n (a - b) = cvl_K n a - cvl_K n b := by
  have h : cvl_ext n (a - b) = cvl_ext n a - cvl_ext n b := by
    funext x
    by_cases hx : x.1 < x.2 <;> simp [cvl_ext, hx]
  rw [cvl_K, h, map_sub]
  rfl

theorem cvl_K_bound (a : {p : Fin n × Fin n // p.1 < p.2} → ℝ) {r : ℝ} (hr : 0 ≤ r) (ha : ∀ q, |a q| ≤ r)
    (i j : Fin n) : |cvl_K n a i j| ≤ r := by
  rw [cvl_K_apply]
  unfold cvl_ext
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [dite_eq_left hij, dite_eq_right (not_lt.2 (le_of_lt hij)), sub_zero]
    exact ha _
  · subst hij
    rw [sub_self, abs_zero]
    exact hr
  · rw [dite_eq_right (not_lt.2 (le_of_lt hij)), dite_eq_left hij, zero_sub, abs_neg]
    exact ha _

theorem cvl_sum_T (P : Matrix (Fin n) (Fin n) ℝ) (H : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    ∑ q, cvl_T P p q * H q = (P * cvl_K n H * P.transpose) p.1.1 p.1.2 := by
  have h1 : (P * cvl_K n H * P.transpose) p.1.1 p.1.2 =
      ∑ k, ∑ l, cvl_ext n H (k, l) * (P p.1.1 k * P p.1.2 l) -
        ∑ k, ∑ l, cvl_ext n H (k, l) * (P p.1.1 l * P p.1.2 k) := by
    conv_rhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cvl_K_apply, Matrix.transpose_apply]
    ring
  unfold cvl_ext at h1
  rw [h1, cvl_sum_ext H (fun k l => P p.1.1 k * P p.1.2 l), cvl_sum_ext H (fun k l => P p.1.1 l * P p.1.2 k),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cvl_T, Matrix.of_apply]
  ring

end Coordinates

end OrthogonalCompletion

end
