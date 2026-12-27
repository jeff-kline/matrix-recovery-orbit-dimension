module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.CayleyIdentity
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The projection on the fast directions

The matrix `fastProjection t U V` is an orthogonal projection, its rank is the number of fast directions, and `w ^ 2` times
the projection is at most `T Tᵀ`, where `T` is the matrix `tangentMatrix s U V`.

All four statements follow from the factorization `fastProjection t U V = E D Eᵀ`, where the columns of `E` are the
normalized symmetric and skew-symmetric combinations and `D` is the diagonal matrix that marks the fast directions.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The pair of indices of a coordinate. -/
def fpr_p {n : ℕ} : Coord n → SkewIndex n := Sum.elim id id

/-- The sign of a coordinate: symmetric or skew-symmetric. -/
def fpr_sgn {n : ℕ} : Coord n → ℝ := Sum.elim (fun _ => 1) fun _ => -1

/-- The normalized velocities. -/
noncomputable def fpr_E {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin n) (Coord n) ℝ :=
  Matrix.of fun a c => (√2)⁻¹ * (U a.1 (fpr_p c).1.1 * V a.2 (fpr_p c).1.2 +
    fpr_sgn c * (U a.1 (fpr_p c).1.2 * V a.2 (fpr_p c).1.1))

/-- The indicator of the fast directions. -/
def fpr_d {n : ℕ} (t : Fin n → ℕ) : Coord n → ℝ :=
  Sum.elim (fun p => if Far (t p.1.1) (t p.1.2) then 1 else 0) fun p => if 1 ≤ t p.1.1 + t p.1.2 then 1 else 0

theorem fpr_half : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem fpr_sum_pairs {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + ∑ p : SkewIndex n, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  have key : ∀ g : Fin n → Fin n → ℝ,
      ∑ k, ∑ l, (if _h : k < l then (1 : ℝ) else 0) * g k l = ∑ q : SkewIndex n, g q.1.1 q.1.2 := by
    intro g
    rw [cvl_sum_ext (fun _ => (1 : ℝ)) g]
    exact Finset.sum_congr rfl fun q _ => one_mul _
  have split : ∀ i j : Fin n, f i j = (if i = j then f i j else 0) +
      (if _h : i < j then (1 : ℝ) else 0) * f i j + (if _h : j < i then (1 : ℝ) else 0) * f i j := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h1 : ∑ i, ∑ j, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h3 : ∑ i, ∑ j, (if _h : j < i then (1 : ℝ) else 0) * f i j = ∑ q : SkewIndex n, f q.1.2 q.1.1 := by
    rw [Finset.sum_comm]
    exact key fun k l => f l k
  calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i = j then f i j else 0) +
        (if _h : i < j then (1 : ℝ) else 0) * f i j + (if _h : j < i then (1 : ℝ) else 0) * f i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [h1, key f, h3]
        ring

theorem fpr_factor {n : ℕ} (t : Fin n → ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    fastProjection t U V = fpr_E U V * Matrix.diagonal (fpr_d t) * (fpr_E U V).transpose := by
  ext a b
  have hR : (fpr_E U V * Matrix.diagonal (fpr_d t) * (fpr_E U V).transpose) a b =
      ∑ c, fpr_E U V a c * fpr_d t c * fpr_E U V b c := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hR, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [fastProjection, Matrix.of_apply]
  rw [fpr_sum_pairs]
  have hdiag : ∀ i : Fin n, U a.1 i * V a.2 i *
      ((if Far (t i) (t i) then (1 / 2 : ℝ) else 0) * (U b.1 i * V b.2 i + U b.1 i * V b.2 i) +
        (if 1 ≤ t i + t i then (1 / 2 : ℝ) else 0) * (U b.1 i * V b.2 i - U b.1 i * V b.2 i)) = 0 := by
    intro i
    have h : ¬Far (t i) (t i) := by unfold Far; omega
    rw [ite_eq_right h]
    ring
  rw [Finset.sum_eq_zero fun i _ => hdiag i, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hF : Far (t p.1.2) (t p.1.1) ↔ Far (t p.1.1) (t p.1.2) := by unfold Far; omega
  have hA : t p.1.2 + t p.1.1 = t p.1.1 + t p.1.2 := add_comm _ _
  simp only [hF, hA, fpr_E, fpr_d, fpr_p, fpr_sgn, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, id_eq]
  have e : ∀ x y d : ℝ, (√2)⁻¹ * x * d * ((√2)⁻¹ * y) = 1 / 2 * (d * (x * y)) := by
    intro x y d
    rw [← fpr_half]
    ring
  rw [e, e]
  by_cases h1 : Far (t p.1.1) (t p.1.2) <;> by_cases h2 : 1 ≤ t p.1.1 + t p.1.2 <;>
    simp only [h1, h2, ite_true, ite_false] <;> ring

theorem fpr_ee {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (i j k l : Fin n) :
    ∑ a : Fin n × Fin n, (U a.1 i * V a.2 j) * (U a.1 k * V a.2 l) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i k * (1 : Matrix (Fin n) (Fin n) ℝ) j l := by
  rw [← congrFun (congrFun hU i) k, ← congrFun (congrFun hV j) l, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.transpose_apply]
  ring

theorem fpr_delta_same {n : ℕ} (p q : SkewIndex n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.2 =
      if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h1 : p.1.1 = q.1.1
    · have h2 : p.1.2 ≠ q.1.2 := fun h2 => h (Subtype.ext (Prod.ext h1 h2))
      rw [Matrix.one_apply_ne h2, mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

theorem fpr_delta_cross {n : ℕ} (p q : SkewIndex n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.2 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.1 = 0 := by
  by_cases h1 : p.1.1 = q.1.2
  · have h2 : p.1.2 ≠ q.1.1 := by
      intro h2
      have hp := p.2
      have hq := q.2
      rw [h1, h2] at hp
      exact lt_asymm hp hq
    rw [Matrix.one_apply_ne h2, mul_zero]
  · rw [Matrix.one_apply_ne h1, zero_mul]

theorem fpr_inner {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (p q : SkewIndex n) (σ τ : ℝ) :
    ∑ a : Fin n × Fin n,
        ((√2)⁻¹ * (U a.1 p.1.1 * V a.2 p.1.2 + σ * (U a.1 p.1.2 * V a.2 p.1.1))) *
          ((√2)⁻¹ * (U a.1 q.1.1 * V a.2 q.1.2 + τ * (U a.1 q.1.2 * V a.2 q.1.1))) =
      (1 + σ * τ) / 2 * if p = q then 1 else 0 := by
  have e : ∀ x y z w : ℝ, (√2)⁻¹ * (x + σ * y) * ((√2)⁻¹ * (z + τ * w)) =
      1 / 2 * (x * z) + τ / 2 * (x * w) + σ / 2 * (y * z) + σ * τ / 2 * (y * w) := by
    intro x y z w
    have h : (√2)⁻¹ * (x + σ * y) * ((√2)⁻¹ * (z + τ * w)) =
        (√2)⁻¹ * (√2)⁻¹ * ((x + σ * y) * (z + τ * w)) := by ring
    rw [h, fpr_half]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [fpr_ee hU hV, fpr_ee hU hV, fpr_ee hU hV, fpr_ee hU hV]
  have h1 := fpr_delta_same p q
  have h2 := fpr_delta_cross p q
  have h3 : (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.2 = 0 := by
    rw [mul_comm]
    exact h2
  have h4 : (1 : Matrix (Fin n) (Fin n) ℝ) p.1.2 q.1.2 * (1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 q.1.1 =
      if p = q then 1 else 0 := by
    rw [mul_comm]
    exact h1
  rw [h1, h2, h3, h4]
  ring

theorem fpr_orthonormal {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1)
    (hV : V.transpose * V = 1) : (fpr_E U V).transpose * fpr_E U V = 1 := by
  ext c c'
  have h : ((fpr_E U V).transpose * fpr_E U V) c c' =
      (1 + fpr_sgn c * fpr_sgn c') / 2 * if fpr_p c = fpr_p c' then 1 else 0 := by
    rw [Matrix.mul_apply]
    exact fpr_inner hU hV (fpr_p c) (fpr_p c') (fpr_sgn c) (fpr_sgn c')
  rw [h, Matrix.one_apply]
  rcases c with p | p <;> rcases c' with q | q <;>
    simp only [fpr_sgn, fpr_p, Sum.elim_inl, Sum.elim_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, ite_false] <;> by_cases hpq : p = q <;> norm_num [hpq]

theorem fpr_d_sq {n : ℕ} (t : Fin n → ℕ) :
    Matrix.diagonal (fpr_d t) * Matrix.diagonal (fpr_d t) = Matrix.diagonal (fpr_d t) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext c
  rcases c with p | p <;> simp only [fpr_d, Sum.elim_inl, Sum.elim_inr] <;> split <;> norm_num

theorem fpr_sandwich {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1)
    (hV : V.transpose * V = 1) (A B : Matrix (Coord n) (Coord n) ℝ) :
    (fpr_E U V * A * (fpr_E U V).transpose) * (fpr_E U V * B * (fpr_E U V).transpose) =
      fpr_E U V * (A * B) * (fpr_E U V).transpose := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fpr_E U V).transpose (fpr_E U V), fpr_orthonormal hU hV, Matrix.one_mul]

theorem fastProjection_isSymm {n : ℕ} (t : Fin n → ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    (fastProjection t U V).IsSymm := by
  unfold Matrix.IsSymm
  rw [fpr_factor, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem fastProjection_isIdempotentElem {n : ℕ} (t : Fin n → ℕ) {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) : IsIdempotentElem (fastProjection t U V) := by
  unfold IsIdempotentElem
  rw [fpr_factor, fpr_sandwich hU hV, fpr_d_sq]

theorem fpr_card {n : ℕ} (t : Fin n → ℕ) : Fintype.card {c // fpr_d t c ≠ 0} = fastCount t := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  unfold fastCount
  rw [Finset.card_filter, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : Far (t p.1.1) (t p.1.2) <;> simp [fpr_d, h]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : 1 ≤ t p.1.1 + t p.1.2 <;> simp [fpr_d, h]

theorem fastProjection_rank {n : ℕ} (t : Fin n → ℕ) {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) : (fastProjection t U V).rank = fastCount t := by
  classical
  have h1 : fastProjection t U V =
      (fpr_E U V * Matrix.diagonal (fpr_d t)) * (fpr_E U V * Matrix.diagonal (fpr_d t)).transpose := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, fpr_factor, Matrix.mul_assoc (fpr_E U V),
      Matrix.mul_assoc (fpr_E U V), ← Matrix.mul_assoc (Matrix.diagonal (fpr_d t)), fpr_d_sq]
  have h2 : (fpr_E U V * Matrix.diagonal (fpr_d t)).transpose * (fpr_E U V * Matrix.diagonal (fpr_d t)) =
      Matrix.diagonal (fpr_d t) := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fpr_E U V).transpose, fpr_orthonormal hU hV, Matrix.one_mul, fpr_d_sq]
  rw [h1, Matrix.rank_self_mul_transpose, ← Matrix.rank_transpose_mul_self, h2, Matrix.rank_diagonal]
  exact fpr_card t

/-- The squared speeds. -/
def fpr_speed {n : ℕ} (s : Fin n → ℝ) : Coord n → ℝ :=
  Sum.elim (fun p => (s p.1.1 - s p.1.2) ^ 2) fun p => (s p.1.1 + s p.1.2) ^ 2

theorem fpr_tangent {n : ℕ} (s : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    tangentMatrix s U V * (tangentMatrix s U V).transpose =
      fpr_E U V * Matrix.diagonal (fpr_speed s) * (fpr_E U V).transpose := by
  ext a b
  have hR : (fpr_E U V * Matrix.diagonal (fpr_speed s) * (fpr_E U V).transpose) a b =
      ∑ c, fpr_E U V a c * fpr_speed s c * fpr_E U V b c := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hR, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [tangentMatrix, fpr_E, fpr_speed, fpr_p, fpr_sgn, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, id_eq]
  have e : ∀ x y d : ℝ, (√2)⁻¹ * x * d * ((√2)⁻¹ * y) = 1 / 2 * (d * (x * y)) := by
    intro x y d
    rw [← fpr_half]
    ring
  rw [e, e]
  ring

theorem fpr_far_speed {w x y : ℝ} (hw : 0 < w) (hy : 0 ≤ y) (h : ⌊x / w⌋₊ + 2 ≤ ⌊y / w⌋₊) :
    w ≤ y - x := by
  have h1 : (⌊y / w⌋₊ : ℝ) ≤ y / w := Nat.floor_le (div_nonneg hy hw.le)
  have h2 : x / w < (⌊x / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (⌊x / w⌋₊ : ℝ) + 2 ≤ (⌊y / w⌋₊ : ℝ) := by exact_mod_cast h
  have h4 : 1 ≤ y / w - x / w := by linarith
  rw [div_sub_div_same, le_div_iff₀ hw, one_mul] at h4
  exact h4

theorem fpr_label_pos {w x : ℝ} (hw : 0 < w) (h : 1 ≤ ⌊x / w⌋₊) : w ≤ x := by
  have h1 : 1 ≤ x / w := Nat.floor_pos.1 h
  rwa [le_div_iff₀ hw, one_mul] at h1

theorem fpr_speed_le {n : ℕ} {w : ℝ} (hw : 0 < w) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (c : Coord n) :
    w ^ 2 * fpr_d (blockLabel w s) c ≤ fpr_speed s c := by
  rcases c with p | p
  · simp only [fpr_d, fpr_speed, Sum.elim_inl]
    split
    · rename_i h
      rw [mul_one]
      rcases h with h | h
      · have := fpr_far_speed hw (hs _) h
        nlinarith
      · have := fpr_far_speed hw (hs _) h
        nlinarith
    · rw [mul_zero]
      positivity
  · simp only [fpr_d, fpr_speed, Sum.elim_inr]
    split
    · rename_i h
      rw [mul_one]
      have h' : 1 ≤ blockLabel w s p.1.1 ∨ 1 ≤ blockLabel w s p.1.2 := by omega
      have h1 := hs p.1.1
      have h2 := hs p.1.2
      rcases h' with h' | h'
      · have := fpr_label_pos hw h'
        nlinarith
      · have := fpr_label_pos hw h'
        nlinarith
    · rw [mul_zero]
      positivity

/-- Every fast direction has speed at least `w`. -/
theorem posSemidef_tangent_sub {n : ℕ} {w : ℝ} (hw : 0 < w) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    (tangentMatrix s U V * (tangentMatrix s U V).transpose - w ^ 2 • fastProjection (blockLabel w s) U V).PosSemidef := by
  have h : tangentMatrix s U V * (tangentMatrix s U V).transpose - w ^ 2 • fastProjection (blockLabel w s) U V =
      fpr_E U V * Matrix.diagonal (fun c => fpr_speed s c - w ^ 2 * fpr_d (blockLabel w s) c) *
        (fpr_E U V).conjTranspose := by
    have hd : Matrix.diagonal (fun c => fpr_speed s c - w ^ 2 * fpr_d (blockLabel w s) c) =
        Matrix.diagonal (fpr_speed s) - w ^ 2 • Matrix.diagonal (fpr_d (blockLabel w s)) := by
      rw [← Matrix.diagonal_smul, Matrix.diagonal_sub]
      rfl
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, fpr_tangent, fpr_factor]
  rw [h]
  refine (Matrix.PosSemidef.diagonal ?_).mul_mul_conjTranspose_same _
  intro c
  exact sub_nonneg.2 (fpr_speed_le hw hs c)

end OrthogonalCompletion

end
