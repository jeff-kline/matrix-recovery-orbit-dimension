module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.NearbyPairsBall
public import OrthogonalCompletion.NearbyPairsFrob
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The pairs of orthogonal matrices whose product is close to a fixed matrix

The pairs `(U, V)` for which `U S Vᵀ` is within `ε √n` of a fixed matrix are covered by few balls of radius `12 (ε / w) √n`:
their number is at most `(4 w / ε)` to the number of slow directions, times a constant to the power `n ^ 2`. The reason is
the identity `(1 + A) (c(A) S - S c(B)) (1 + B) = 2 (S B - A S)` for the Cayley transform `c`, which is linear on the right.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- If the matrix does not increase the length of a vector, then the squares of its entries add up to at most `n`. -/
theorem Contracts.sum_sq_le {n : ℕ} {a : SkewIndex n → ℝ} (h : Contracts a) : 2 * ∑ p, a p ^ 2 ≤ n := by
  rw [← nbp_sq_K, nbp_sq_cols]
  have h1 : ∀ j : Fin n, dotProduct (fun i => cvl_K n a i j) (fun i => cvl_K n a i j) ≤ 1 := by
    intro j
    have h2 := h (Pi.single j 1)
    rw [Matrix.mulVec_single_one, single_dotProduct, Pi.single_eq_same, mul_one] at h2
    exact h2
  refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The linear map of an orthogonal matrix, with its operator norm. -/
noncomputable def nbp_op {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ))

theorem nbp_norm_sq {n : ℕ} (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => sq _

theorem nbp_op_norm {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) : ‖nbp_op U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (le_of_eq ?_)
  have h1 : nbp_op U x = WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℝ).mulVec (WithLp.ofLp x)) := rfl
  have h2 : ‖x‖ ^ 2 = dotProduct (WithLp.ofLp x) (WithLp.ofLp x) := nbp_norm_sq (WithLp.ofLp x)
  rw [h1, h2, nbp_norm_sq]
  exact nbp_dot_orth _ ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2) _

/-- An orthogonal matrix near `U₀` is `U₀` times the Cayley transform of a contraction. -/
theorem nbp_chart {n : ℕ} (U U₀ : Matrix.orthogonalGroup (Fin n) ℝ) (h : ‖nbp_op U - nbp_op U₀‖ < 1) :
    ∃ a : SkewIndex n → ℝ, U = U₀ * cayley n a ∧ Contracts a := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
  have h0 : (U₀ : Matrix (Fin n) (Fin n) ℝ).transpose * U₀.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U₀.2
  have h0' : (U₀ : Matrix (Fin n) (Fin n) ℝ) * U₀.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U₀.2
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin n) ℝ, W = U₀.1.transpose * U.1 := ⟨_, rfl⟩
  have hWo : W.transpose * W = 1 := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U₀.1, h0',
      Matrix.one_mul, hU]
  have hclose : ∀ v : Fin n → ℝ, dotProduct (W.mulVec v - v) (W.mulVec v - v) ≤ dotProduct v v := by
    intro v
    have h1 : W.mulVec v - v = U₀.1.transpose.mulVec (U.1.mulVec v - U₀.1.mulVec v) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hW, h0, Matrix.one_mulVec]
    have h2 : U₀.1.transpose.transpose * U₀.1.transpose = 1 := by
      rw [Matrix.transpose_transpose, h0']
    have h3 : (nbp_op U - nbp_op U₀) (WithLp.toLp 2 v) =
        WithLp.toLp 2 (U.1.mulVec v - U₀.1.mulVec v) := rfl
    have h4 := (nbp_op U - nbp_op U₀).le_opNorm (WithLp.toLp 2 v)
    have h5 : ‖(nbp_op U - nbp_op U₀) (WithLp.toLp 2 v)‖ ≤ ‖WithLp.toLp 2 v‖ :=
      h4.trans (mul_le_of_le_one_left (norm_nonneg _) h.le)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [h3, nbp_norm_sq, nbp_norm_sq] at h6
    rw [h1, nbp_dot_orth _ h2]
    exact h6
  have hhalf : ∀ v : Fin n → ℝ, dotProduct v v ≤ 2 * dotProduct v (W.mulVec v) := by
    intro v
    have h1 := hclose v
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, nbp_dot_orth W hWo,
      dotProduct_comm (W.mulVec v) v] at h1
    linarith
  have hd : (1 + W).det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
    have h1 : W.mulVec v = -v := eq_neg_of_add_eq_zero_right hv
    have h2 := hhalf v
    rw [h1, dotProduct_neg] at h2
    have h3 : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact hv0 (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨hskew, hmul⟩ := cha_inverse W hWo hd
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin n) (Fin n) ℝ, K = (1 - W) * (1 + W)⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hskew hmul
  have hKa : cvl_K n (fun q => K q.1.1 q.1.2) = K := cvl_K_of_skew n K hskew
  have hC : cvl_C n (fun q => K q.1.1 q.1.2) = W := by
    rw [cvl_C_eq, hKa, ← hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (cvl_unit K hskew), Matrix.mul_one]
  refine ⟨fun q => K q.1.1 q.1.2, Subtype.ext ?_, fun v => ?_⟩
  · change U.1 = U₀.1 * cvl_C n (fun q => K q.1.1 q.1.2)
    rw [hC, hW, ← Matrix.mul_assoc, h0', Matrix.one_mul]
  rw [hKa]
  have hu : IsUnit (1 + W).det := isUnit_iff_ne_zero.2 hd
  obtain ⟨u, hudef⟩ : ∃ u, u = (1 + W)⁻¹.mulVec v := ⟨_, rfl⟩
  have hv : v = u + W.mulVec u := by
    have h1 : (1 + W).mulVec u = v := by
      rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h1
    exact h1.symm
  have hKv : K.mulVec v = (1 - W).mulVec u := by
    rw [hK, hudef, Matrix.mulVec_mulVec]
  have h1 : dotProduct (K.mulVec v) (K.mulVec v) = dotProduct (W.mulVec u - u) (W.mulVec u - u) := by
    rw [hKv, Matrix.sub_mulVec, Matrix.one_mulVec, ← neg_sub (W.mulVec u) u, neg_dotProduct_neg]
  have h2 := hclose u
  have h3 := hhalf u
  have h4 : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h5 : dotProduct v v = 2 * dotProduct u u + 2 * dotProduct u (W.mulVec u) := by
    rw [hv, add_dotProduct, dotProduct_add, dotProduct_add, nbp_dot_orth W hWo,
      dotProduct_comm (W.mulVec u) u]
    ring
  rw [h1, h5]
  linarith

/-- Any set of pairs of orthogonal matrices is covered by at most `5 ^ (2 n ^ 2)` translates of a neighborhood of the
identity on which the Cayley transform gives coordinates, with centers in the set. -/
theorem exists_orthogonal_net {n : ℕ} (S : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)) :
    ∃ A : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ z ∈ A, z ∈ S) ∧ A.card ≤ 5 ^ (2 * n ^ 2) ∧ ∀ z ∈ S, ∃ z₀ ∈ A, ∃ x : Coord n → ℝ, z = pairTranslate z₀ x ∧
        Contracts (fun p => x (Sum.inl p)) ∧ Contracts fun p => x (Sum.inr p) := by
  classical
  let Φ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun z => (nbp_op z.1, nbp_op z.2)
  have hdim : Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) = 2 * n ^ 2 := by
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = n * n := by
      rw [← (LinearMap.toContinuousLinearMap : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).finrank_eq, Module.finrank_linearMap,
        finrank_euclideanSpace_fin]
    rw [Module.finrank_prod, h1]
    ring
  have hN : ∀ A : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ), (∀ a ∈ A, a ∈ S) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ ‖Φ a - Φ b‖) → A.card ≤ 5 ^ (2 * n ^ 2) := by
    intro A _ hsep
    have hinj : Set.InjOn Φ A := by
      intro a ha b hb hab
      by_contra hne
      have h1 := hsep a ha b hb hne
      rw [hab, sub_self, norm_zero] at h1
      exact absurd h1 (not_le.2 one_pos)
    rw [← Finset.card_image_of_injOn hinj, ← hdim]
    refine Besicovitch.card_le_of_separated (A.image Φ) (fun c hc => ?_) fun c hc d hd hcd => ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hc
      refine le_trans ?_ (one_le_two (α := ℝ))
      exact max_le (nbp_op_norm a.1) (nbp_op_norm a.2)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
      exact hsep a ha b hb fun h => hcd (by rw [h])
  obtain ⟨A, hAS, hcard, hcov⟩ := nbp_maximal (fun z => z ∈ S) (fun a b => 1 ≤ ‖Φ a - Φ b‖)
    (fun a b h => by rwa [norm_sub_rev]) _ hN
  refine ⟨A, hAS, hcard, fun z hz => ?_⟩
  obtain ⟨z₀, hz₀, h⟩ := hcov z hz
  have h1 : ‖Φ z - Φ z₀‖ < 1 := by
    rcases h with h | h
    · rw [h, sub_self, norm_zero]
      exact one_pos
    · exact not_le.1 h
  obtain ⟨a, ha, hac⟩ := nbp_chart z.1 z₀.1 ((le_max_left _ _).trans_lt h1)
  obtain ⟨b, hb, hbc⟩ := nbp_chart z.2 z₀.2 ((le_max_right _ _).trans_lt h1)
  exact ⟨z₀, hz₀, Sum.elim a b, Prod.ext ha hb, hac, hbc⟩

theorem fastCount_le {n : ℕ} (t : Fin n → ℕ) : fastCount t ≤ Fintype.card (Coord n) := by
  unfold fastCount
  rw [Fintype.card_sum]
  exact Nat.add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _)

/-- The fast directions. -/
def nbp_Fast {n : ℕ} (t : Fin n → ℕ) : Coord n → Prop :=
  Sum.elim (fun p => Far (t p.1.1) (t p.1.2)) fun p => 1 ≤ t p.1.1 + t p.1.2

instance {n : ℕ} (t : Fin n → ℕ) : DecidablePred (nbp_Fast t) := fun c =>
  match c with
  | Sum.inl p => inferInstanceAs (Decidable (Far (t p.1.1) (t p.1.2)))
  | Sum.inr p => inferInstanceAs (Decidable (1 ≤ t p.1.1 + t p.1.2))

theorem nbp_card_slow {n : ℕ} (t : Fin n → ℕ) :
    Fintype.card {c : Coord n // ¬nbp_Fast t c} = Fintype.card (Coord n) - fastCount t := by
  have h : Fintype.card {c : Coord n // nbp_Fast t c} = fastCount t := by
    rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    unfold fastCount
    congr 1
    · exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
    · exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  rw [Fintype.card_subtype_compl, h]

theorem nbp_label_diff {x y w : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x / w⌋₊ + 2 ≤ ⌊y / w⌋₊) :
    w ≤ y - x := by
  have h1 : (⌊y / w⌋₊ : ℝ) ≤ y / w := Nat.floor_le (div_nonneg hy hw.le)
  have h2 : x / w < ⌊x / w⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : (⌊x / w⌋₊ : ℝ) + 2 ≤ ⌊y / w⌋₊ := by exact_mod_cast h
  have h4 : 1 ≤ (y - x) / w := by
    rw [sub_div]
    linarith
  rwa [le_div_iff₀ hw, one_mul] at h4

theorem nbp_label_pos {x w : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (h : 1 ≤ ⌊x / w⌋₊) : w ≤ x := by
  have h1 : (⌊x / w⌋₊ : ℝ) ≤ x / w := Nat.floor_le (div_nonneg hx hw.le)
  have h2 : (1 : ℝ) ≤ ⌊x / w⌋₊ := by exact_mod_cast h
  have h3 := h2.trans h1
  rwa [le_div_iff₀ hw, one_mul] at h3

/-- The speed of a direction, up to sign. -/
def nbp_speed {n : ℕ} (s : Fin n → ℝ) : Coord n → ℝ :=
  Sum.elim (fun p => s p.1.1 - s p.1.2) fun p => s p.1.1 + s p.1.2

theorem nbp_fast_speed {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {w : ℝ} (hw : 0 < w) (c : Coord n)
    (h : nbp_Fast (blockLabel w s) c) : w ^ 2 ≤ nbp_speed s c ^ 2 := by
  rcases c with p | p
  · change Far (blockLabel w s p.1.1) (blockLabel w s p.1.2) at h
    change w ^ 2 ≤ (s p.1.1 - s p.1.2) ^ 2
    rcases h with h | h
    · have h1 := nbp_label_diff hw (hs p.1.1) (hs p.1.2) h
      rw [sub_sq_comm]
      exact pow_le_pow_left₀ hw.le h1 2
    · have h1 := nbp_label_diff hw (hs p.1.2) (hs p.1.1) h
      exact pow_le_pow_left₀ hw.le h1 2
  · change 1 ≤ blockLabel w s p.1.1 + blockLabel w s p.1.2 at h
    change w ^ 2 ≤ (s p.1.1 + s p.1.2) ^ 2
    refine pow_le_pow_left₀ hw.le ?_ 2
    have h1 : 1 ≤ blockLabel w s p.1.1 ∨ 1 ≤ blockLabel w s p.1.2 := by omega
    rcases h1 with h1 | h1
    · exact (nbp_label_pos hw (hs _) h1).trans (le_add_of_nonneg_right (hs _))
    · exact (nbp_label_pos hw (hs _) h1).trans (le_add_of_nonneg_left (hs _))

/-- The identity that is linear on the right. -/
theorem nbp_identity {n : ℕ} (A B D : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hB : B.transpose = -B) :
    (1 + A) * (((1 - A) * (1 + A)⁻¹ * D - D * ((1 - B) * (1 + B)⁻¹)) * (1 + B)) =
      (2 : ℝ) • (D * B - A * D) := by
  have h1 : (1 + A) * ((1 - A) * (1 + A)⁻¹) = 1 - A := by
    have h2 : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (cvl_unit A hA), Matrix.mul_one]
  have h3 : (1 - B) * (1 + B)⁻¹ * (1 + B) = 1 - B := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (cvl_unit B hB), Matrix.mul_one]
  have h4 : (1 + A) * (((1 - A) * (1 + A)⁻¹ * D - D * ((1 - B) * (1 + B)⁻¹)) * (1 + B)) =
      (1 + A) * ((1 - A) * (1 + A)⁻¹) * D * (1 + B) - (1 + A) * D * ((1 - B) * (1 + B)⁻¹ * (1 + B)) := by
    generalize (1 - A) * (1 + A)⁻¹ = P
    generalize (1 - B) * (1 + B)⁻¹ = Q
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h4, h1, h3, two_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- The speeds bound the coordinates of the difference of two nearby points. -/
theorem nbp_speed_bound {n : ℕ} (s : Fin n → ℝ) (a b : SkewIndex n → ℝ) (ha : Contracts a) (hb : Contracts b)
    {E : ℝ} (h : nbp_sq (cvl_C n a * Matrix.diagonal s - Matrix.diagonal s * cvl_C n b) ≤ 4 * E) :
    ∑ c, (Sum.elim (fun p => a p + b p) (fun p => a p - b p) c * nbp_speed s c) ^ 2 ≤ 32 * E := by
  have hA := cvl_K_skew n a
  have hB := cvl_K_skew n b
  have hid := nbp_identity (cvl_K n a) (cvl_K n b) (Matrix.diagonal s) hA hB
  rw [← cvl_C_eq, ← cvl_C_eq] at hid
  have h1 := congrArg nbp_sq hid
  rw [nbp_sq_two, nbp_sq_sub_comm] at h1
  have h2 := nbp_sq_one_add_left (cvl_K n a)
    ((cvl_C n a * Matrix.diagonal s - Matrix.diagonal s * cvl_C n b) * (1 + cvl_K n b)) ha
  have h3 := nbp_sq_one_add_right (cvl_K n b)
    (cvl_C n a * Matrix.diagonal s - Matrix.diagonal s * cvl_C n b) hB hb
  have h4 : nbp_sq (cvl_K n a * Matrix.diagonal s - Matrix.diagonal s * cvl_K n b) ≤ 16 * E := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = cvl_K n a * Matrix.diagonal s - Matrix.diagonal s * cvl_K n b := ⟨_, rfl⟩
  rw [← hM] at h4
  have h5 := cvl_pairs (fun i j => M i j ^ 2) fun i j => sq_nonneg _
  have h6 : ∀ i j, M i j = cvl_K n a i j * s j - s i * cvl_K n b i j := by
    intro i j
    rw [hM, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h7 : ∀ p : SkewIndex n, M p.1.1 p.1.2 ^ 2 + M p.1.2 p.1.1 ^ 2 =
      (((a p + b p) * (s p.1.1 - s p.1.2)) ^ 2 + ((a p - b p) * (s p.1.1 + s p.1.2)) ^ 2) / 2 := by
    intro p
    have s1 : cvl_K n a p.1.2 p.1.1 = -cvl_K n a p.1.1 p.1.2 := congrFun (congrFun hA p.1.1) p.1.2
    have s2 : cvl_K n b p.1.2 p.1.1 = -cvl_K n b p.1.1 p.1.2 := congrFun (congrFun hB p.1.1) p.1.2
    rw [h6, h6, s1, s2, cvl_K_pos, cvl_K_pos]
    ring
  simp only [h7] at h5
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h5
  have h8 : ∑ c, (Sum.elim (fun p => a p + b p) (fun p => a p - b p) c * nbp_speed s c) ^ 2 =
      ∑ p : SkewIndex n, ((a p + b p) * (s p.1.1 - s p.1.2)) ^ 2 +
        ∑ p : SkewIndex n, ((a p - b p) * (s p.1.1 + s p.1.2)) ^ 2 :=
    Fintype.sum_sum_type _
  change _ ≤ nbp_sq M at h5
  rw [h8]
  linarith

/-- The pairs `(U, V)` with `U S Vᵀ` close to `Y` are covered by few balls. -/
theorem exists_ball_cover {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {w ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ w)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∃ A : Finset (PairIndex n → ℝ),
      (A.card : ℝ) ≤ 5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) ∧
      ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ, ∑ i, ∑ j, (svdMatrix s U V i j - Y i j) ^ 2 ≤ ε ^ 2 * n →
        ∃ c ∈ A, ∑ k, (pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) k - c k) ^ 2 ≤
          (12 * ε / w) ^ 2 * n := by
  classical
  have hw : 0 < w := hε.trans_le hεw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t : Fin n → ℕ, t = blockLabel w s := ⟨_, rfl⟩
  rw [← ht]
  obtain ⟨A₀, hA₀S, hA₀, hcov⟩ := exists_orthogonal_net
    {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      ∑ i, ∑ j, (svdMatrix s z.1 z.2 i j - Y i j) ^ 2 ≤ ε ^ 2 * n}
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε / w * √(n : ℝ) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact mul_pos (div_pos hε hw) (Real.sqrt_pos.2 hn0)
  have hρ2 : ρ ^ 2 = (ε / w) ^ 2 * n := by
    rw [hρdef, mul_pow, Real.sq_sqrt hn0.le]
  obtain ⟨T, hT, hTcov⟩ := nbp_ball_cover {c : Coord n // ¬nbp_Fast t c} (R := √(2 * (n : ℝ))) (ρ := ρ)
    (Real.sqrt_nonneg _) hρ
  let ext : ({c : Coord n // ¬nbp_Fast t c} → ℝ) → Coord n → ℝ :=
    fun y' c => if h : nbp_Fast t c then 0 else y' ⟨c, h⟩
  let g : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) ×
      ({c : Coord n // ¬nbp_Fast t c} → ℝ) → PairIndex n → ℝ := fun q =>
    pairEntry (q.1.1.1 * cvl_C n fun p => (ext q.2 (Sum.inr p) + ext q.2 (Sum.inl p)) / 2)
      (q.1.2.1 * cvl_C n fun p => (ext q.2 (Sum.inl p) - ext q.2 (Sum.inr p)) / 2)
  refine ⟨(A₀ ×ˢ T).image g, ?_, fun U V hUV => ?_⟩
  · have h1 : 1 + 2 * √(2 * (n : ℝ)) / ρ ≤ 4 * w / ε := by
      have h2 : 2 * √(2 * (n : ℝ)) / ρ = 2 * √2 * (w / ε) := by
        have h3 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
        rw [hρdef, Real.sqrt_mul zero_le_two]
        field_simp
      have h4 : √(2 : ℝ) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have h5 : 1 ≤ w / ε := by rwa [one_le_div hε]
      have h6 : 4 * w / ε = 4 * (w / ε) := mul_div_assoc _ _ _
      rw [h2, h6]
      nlinarith [mul_le_mul_of_nonneg_right h4 (zero_le_one.trans h5)]
    have h7 : (T.card : ℝ) ≤ (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount t) := by
      rw [← nbp_card_slow t]
      exact hT.trans (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hρ.le)) h1 _)
    have h8 : (((A₀ ×ˢ T).image g).card : ℝ) ≤ (A₀.card : ℝ) * T.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_product _ _).le
    have h9 : (A₀.card : ℝ) ≤ 5 ^ (2 * n ^ 2) := by exact_mod_cast hA₀
    exact h8.trans (mul_le_mul h9 h7 (Nat.cast_nonneg _) (by positivity))
  obtain ⟨z₀, hz₀, x, hz, ha, hb⟩ := hcov (U, V) hUV
  obtain ⟨a, hadef⟩ : ∃ a : SkewIndex n → ℝ, a = fun p => x (Sum.inl p) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : SkewIndex n → ℝ, b = fun p => x (Sum.inr p) := ⟨_, rfl⟩
  rw [← hadef] at ha
  rw [← hbdef] at hb
  have hUe : U.1 = z₀.1.1 * cvl_C n a := by
    rw [hadef]
    exact congrArg (fun z => z.1.1) hz
  have hVe : V.1 = z₀.2.1 * cvl_C n b := by
    rw [hbdef]
    exact congrArg (fun z => z.2.1) hz
  have hU₀ : (z₀.1.1).transpose * z₀.1.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 z₀.1.2
  have hVo : (V.1).transpose * V.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
  have hCb : cvl_C n b * (cvl_C n b).transpose = 1 := cha_E_orth n _
  have hdiff : svdMatrix s U V - svdMatrix s z₀.1 z₀.2 =
      z₀.1.1 * (cvl_C n a * Matrix.diagonal s - Matrix.diagonal s * cvl_C n b) * (V.1).transpose := by
    unfold svdMatrix
    rw [hUe, hVe, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cvl_C n b), hCb, Matrix.one_mul]
  have hclose : nbp_sq (cvl_C n a * Matrix.diagonal s - Matrix.diagonal s * cvl_C n b) ≤ 4 * (ε ^ 2 * n) := by
    have h1 : nbp_sq (svdMatrix s U V - svdMatrix s z₀.1 z₀.2) =
        nbp_sq (cvl_C n a * Matrix.diagonal s - Matrix.diagonal s * cvl_C n b) := by
      rw [hdiff, nbp_sq_orth_right _ _ hVo, nbp_sq_orth_left _ _ hU₀]
    have h2 : nbp_sq (svdMatrix s U V - svdMatrix s z₀.1 z₀.2) ≤
        2 * ∑ i, ∑ j, (svdMatrix s U V i j - Y i j) ^ 2 +
          2 * ∑ i, ∑ j, (svdMatrix s z₀.1 z₀.2 i j - Y i j) ^ 2 := by
      unfold nbp_sq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.sub_apply]
      nlinarith [sq_nonneg (svdMatrix s U V i j - Y i j + (svdMatrix s z₀.1 z₀.2 i j - Y i j))]
    have h3 : ∑ i, ∑ j, (svdMatrix s z₀.1 z₀.2 i j - Y i j) ^ 2 ≤ ε ^ 2 * n := hA₀S z₀ hz₀
    rw [← h1]
    linarith
  obtain ⟨y, hy⟩ : ∃ y : Coord n → ℝ, y = Sum.elim (fun p => a p + b p) (fun p => a p - b p) := ⟨_, rfl⟩
  have hsp : ∑ c, (y c * nbp_speed s c) ^ 2 ≤ 32 * (ε ^ 2 * n) := by
    rw [hy]
    exact nbp_speed_bound s a b ha hb hclose
  have hfast : ∑ c, (if nbp_Fast t c then y c ^ 2 else 0) ≤ 32 * ((ε / w) ^ 2 * n) := by
    have h1 : w ^ 2 * ∑ c, (if nbp_Fast t c then y c ^ 2 else 0) ≤ ∑ c, (y c * nbp_speed s c) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs with h
      · rw [ht] at h
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left (nbp_fast_speed hs hw c h) (sq_nonneg _)
      · rw [mul_zero]
        exact sq_nonneg _
    have h2 : w ^ 2 * (32 * ((ε / w) ^ 2 * n)) = 32 * (ε ^ 2 * n) := by
      field_simp
    exact le_of_mul_le_mul_left ((h1.trans hsp).trans_eq h2.symm) (pow_pos hw 2)
  have hy2 : ∑ c, y c ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 : ∑ c, y c ^ 2 = ∑ p, (a p + b p) ^ 2 + ∑ p, (a p - b p) ^ 2 := by
      rw [hy]
      exact Fintype.sum_sum_type _
    have h2 : ∑ p, (a p + b p) ^ 2 + ∑ p, (a p - b p) ^ 2 = 2 * ∑ p, a p ^ 2 + 2 * ∑ p, b p ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h3 := ha.sum_sq_le
    have h4 := hb.sum_sq_le
    linarith
  have hslow : ∑ c : {c : Coord n // ¬nbp_Fast t c}, y c.1 ^ 2 ≤ √(2 * (n : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hn0.le)]
    have h1 := Fintype.sum_subtype_add_sum_subtype (nbp_Fast t) fun c => y c ^ 2
    have h2 : 0 ≤ ∑ c : {c : Coord n // nbp_Fast t c}, y c.1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  obtain ⟨y', hy', hy'c⟩ := hTcov (fun c => y c.1) hslow
  have hd : ∑ c, (y c - ext y' c) ^ 2 ≤ 33 * ((ε / w) ^ 2 * n) := by
    have h1 : ∀ c, (y c - ext y' c) ^ 2 = (if nbp_Fast t c then y c ^ 2 else 0) +
        (if h : nbp_Fast t c then 0 else (y c - y' ⟨c, h⟩) ^ 2) := by
      intro c
      by_cases h : nbp_Fast t c
      · simp [ext, h]
      · simp [ext, h]
    have h2 : ∑ c, (if h : nbp_Fast t c then 0 else (y c - y' ⟨c, h⟩) ^ 2) =
        ∑ c : {c : Coord n // ¬nbp_Fast t c}, (y c.1 - y' c) ^ 2 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (nbp_Fast t)]
      have h3 : ∑ c : {c : Coord n // nbp_Fast t c},
          (if h : nbp_Fast t c.1 then (0 : ℝ) else (y c.1 - y' ⟨c.1, h⟩) ^ 2) = 0 :=
        Finset.sum_eq_zero fun c _ => dite_eq_left c.2
      rw [h3, zero_add]
      exact Finset.sum_congr rfl fun c _ => dite_eq_right c.2
    simp only [h1, Finset.sum_add_distrib]
    rw [h2]
    rw [hρ2] at hy'c
    linarith
  obtain ⟨a', ha'⟩ : ∃ a' : SkewIndex n → ℝ, a' = fun p => (ext y' (Sum.inr p) + ext y' (Sum.inl p)) / 2 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : SkewIndex n → ℝ, b' = fun p => (ext y' (Sum.inl p) - ext y' (Sum.inr p)) / 2 := ⟨_, rfl⟩
  have hK : nbp_sq (cvl_K n a - cvl_K n a') + nbp_sq (cvl_K n b - cvl_K n b') = ∑ c, (y c - ext y' c) ^ 2 := by
    have h1 : ∑ c, (y c - ext y' c) ^ 2 = ∑ p, (a p + b p - ext y' (Sum.inl p)) ^ 2 +
        ∑ p, (a p - b p - ext y' (Sum.inr p)) ^ 2 := by
      rw [hy]
      exact Fintype.sum_sum_type _
    rw [h1, ← cvl_K_sub, ← cvl_K_sub, nbp_sq_K, nbp_sq_K, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ha', hb', Pi.sub_apply, Pi.sub_apply]
    ring
  refine ⟨g (z₀, y'), Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hz₀, hy'⟩), ?_⟩
  have hsum : ∑ k, (pairEntry U.1 V.1 k - g (z₀, y') k) ^ 2 =
      nbp_sq (U.1 - z₀.1.1 * cvl_C n a') + nbp_sq (V.1 - z₀.2.1 * cvl_C n b') := by
    have h1 : g (z₀, y') = pairEntry (z₀.1.1 * cvl_C n a') (z₀.2.1 * cvl_C n b') := by
      rw [ha', hb']
    rw [h1, Fintype.sum_sum_type]
    unfold nbp_sq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  have h1 : nbp_sq (U.1 - z₀.1.1 * cvl_C n a') = nbp_sq (cvl_C n a - cvl_C n a') := by
    rw [hUe, ← Matrix.mul_sub, nbp_sq_orth_left _ _ hU₀]
  have h2 : nbp_sq (V.1 - z₀.2.1 * cvl_C n b') = nbp_sq (cvl_C n b - cvl_C n b') := by
    have h0 : (z₀.2.1).transpose * z₀.2.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 z₀.2.2
    rw [hVe, ← Matrix.mul_sub, nbp_sq_orth_left _ _ h0]
  rw [hsum, h1, h2]
  have h3 := nbp_sq_cayley_sub a a'
  have h4 := nbp_sq_cayley_sub b b'
  have h5 : (12 * ε / w) ^ 2 * (n : ℝ) = 144 * ((ε / w) ^ 2 * n) := by ring
  have h6 : 0 ≤ (ε / w) ^ 2 * (n : ℝ) := mul_nonneg (sq_nonneg _) hn0.le
  rw [h5]
  linarith

end OrthogonalCompletion

end
