module

public import OrthogonalCompletion.Assignment
public import OrthogonalCompletion.OrbitDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normal vectors with two rows equal to zero

A matrix `U σ Vᵀ` is orthogonal to the tangent space at `U S Vᵀ` if `σ S` and `S σ` are symmetric. If `σ` is multiplied
from both sides by a suitable matrix, which depends on two rows of `U`, then these rows of `U σ Vᵀ` are zero.
-/

@[expose] public section

namespace OrthogonalCompletion

open Matrix

/-- Orthonormal vectors are columns of an orthogonal matrix, at prescribed places. -/
theorem wit_extend {n : ℕ} {α : Type} [DecidableEq α] (φ : α → Fin n) (hφ : Function.Injective φ)
    (w : α → Fin n → ℝ) (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose * A = 1 ∧ ∀ a k, A k (φ a) = w a k := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := Function.extend φ (fun a => WithLp.toLp 2 (w a)) 0
  have hv : ∀ a, v (φ a) = WithLp.toLp 2 (w a) := fun a => hφ.extend_apply _ _ a
  have ho : Orthonormal ℝ ((Set.range φ).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    change inner ℝ (v (φ a)) (v (φ b)) = _
    rw [hv, hv, EuclideanSpace.inner_eq_star_dotProduct]
    change w b ⬝ᵥ star (w a) = _
    rw [star_trivial, dotProduct_comm, hw a b]
    rcases eq_or_ne a b with rfl | h
    · simp
    · have h' : (⟨φ a, ⟨a, rfl⟩⟩ : Set.range φ) ≠ ⟨φ b, ⟨b, rfl⟩⟩ := fun e => h (hφ (congrArg Subtype.val e))
      simp only [h, h', ite_false]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun k l => b l k, ?_, fun a k => ?_⟩
  · ext l l'
    have h := orthonormal_iff_ite.1 b.orthonormal l l'
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    rw [Matrix.one_apply]
    exact h
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z k) ((hb _ ⟨a, rfl⟩).trans (hv a))

/-- An orthogonal matrix that maps one orthonormal family to another. -/
theorem wit_exists_orthogonal {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] (w w' : α → Fin n → ℝ)
    (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) (hw' : ∀ a b, w' a ⬝ᵥ w' b = if a = b then 1 else 0) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ, ∀ a, (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ w a = w' a := by
  have hcard : Fintype.card α ≤ n := by
    have ho : Orthonormal ℝ fun a => (WithLp.toLp 2 (w a) : EuclideanSpace ℝ (Fin n)) := by
      rw [orthonormal_iff_ite]
      intro a b
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change w b ⬝ᵥ star (w a) = _
      rw [star_trivial, dotProduct_comm]
      exact hw a b
    have h := ho.linearIndependent.fintype_card_le_finrank
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (hcard.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨A, hA, hAw⟩ := wit_extend φ φ.injective w hw
  obtain ⟨A', hA', hAw'⟩ := wit_extend φ φ.injective w' hw'
  have h1 : A' * A'.transpose = 1 := mul_eq_one_comm.1 hA'
  refine ⟨⟨A' * A.transpose, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 ?_⟩, fun a => ?_⟩
  · change A' * A.transpose * star (A' * A.transpose) = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA, Matrix.one_mul, h1]
  · have h2 : w a = A *ᵥ Pi.single (φ a) 1 := by
      rw [Matrix.mulVec_single_one]
      exact funext fun k => (hAw a k).symm
    change (A' * A.transpose) *ᵥ w a = w' a
    rw [h2, Matrix.mulVec_mulVec, Matrix.mul_assoc, hA, Matrix.mul_one, Matrix.mulVec_single_one]
    exact funext fun k => hAw' a k

theorem wit_trace_skew {n : ℕ} (A Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.transpose = Y) :
    ((A - A.transpose) * Y).trace = 0 := by
  rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero]
  calc (A * Y).trace = (Y * A).trace := Matrix.trace_mul_comm _ _
    _ = ((Y * A).transpose).trace := (Matrix.trace_transpose _).symm
    _ = (A.transpose * Y).trace := by rw [Matrix.transpose_mul, hY]

theorem wit_trace_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    (M * N.transpose).trace = ∑ a, ∑ b, M a b * N a b := rfl

/-- `U σ Vᵀ` is orthogonal to the tangent space at `U S Vᵀ` if `σ S` and `S σ` are symmetric. -/
theorem wit_normal {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) (σ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : (σ * Matrix.diagonal s).transpose = σ * Matrix.diagonal s)
    (h₂ : (Matrix.diagonal s * σ).transpose = Matrix.diagonal s * σ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ LinearMap.range (tangentMap (svdMatrix s U V))) :
    ∑ a, ∑ b, M a b * ((U : Matrix (Fin n) (Fin n) ℝ) * σ * (V : Matrix (Fin n) (Fin n) ℝ).transpose) a b = 0 := by
  rw [← wit_trace_eq]
  obtain ⟨⟨A, B⟩, rfl⟩ := hM
  have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
  have hV : (V : Matrix (Fin n) (Fin n) ℝ).transpose * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
  change (((A - A.transpose) * svdMatrix s U V - svdMatrix s U V * (B - B.transpose)) * _).trace = 0
  unfold svdMatrix
  generalize (U : Matrix (Fin n) (Fin n) ℝ) = u at hU ⊢
  generalize (V : Matrix (Fin n) (Fin n) ℝ) = v at hV ⊢
  have e1 : u * Matrix.diagonal s * v.transpose * (u * σ * v.transpose).transpose =
      u * (σ * Matrix.diagonal s) * u.transpose := by
    rw [← h₁, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose]
    calc u * Matrix.diagonal s * v.transpose * (v * (σ.transpose * u.transpose)) =
        u * Matrix.diagonal s * (v.transpose * v) * (σ.transpose * u.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : (u * σ * v.transpose).transpose * (u * Matrix.diagonal s * v.transpose) =
      v * (Matrix.diagonal s * σ) * v.transpose := by
    rw [← h₂, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose]
    calc v * (σ.transpose * u.transpose) * (u * Matrix.diagonal s * v.transpose) =
        v * σ.transpose * (u.transpose * u) * (Matrix.diagonal s * v.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc (A - A.transpose), e1, wit_trace_skew A _ (by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, h₁, Matrix.transpose_transpose, ← Matrix.mul_assoc]),
    zero_sub, neg_eq_zero, Matrix.trace_mul_cycle, e2, Matrix.trace_mul_comm]
  exact wit_trace_skew B _ (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h₂, Matrix.transpose_transpose, ← Matrix.mul_assoc])

/-- The inner product of the parts of `x` and `y` at the indices with the same number in `s` as `k`. -/
noncomputable def witQ {n : ℕ} (s x y : Fin n → ℝ) (k : Fin n) : ℝ := ∑ m, if s m = s k then x m * y m else 0

/-- A symmetric matrix that commutes with the diagonal matrix of `s` and maps `x` and `y` to zero. -/
noncomputable def witP {n : ℕ} (s x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l =>
  if s k = s l then (if k = l then witQ s x x l * witQ s y y l - witQ s x y l ^ 2 else 0) -
    (witQ s y y l * (x k * x l) - witQ s x y l * (x k * y l + y k * x l) + witQ s x x l * (y k * y l)) else 0

theorem witQ_congr {n : ℕ} (s x y : Fin n → ℝ) {k l : Fin n} (h : s k = s l) : witQ s x y k = witQ s x y l := by
  unfold witQ
  simp only [h]

theorem witQ_comm {n : ℕ} (s x y : Fin n → ℝ) (k : Fin n) : witQ s x y k = witQ s y x k := by
  unfold witQ
  simp only [mul_comm]

theorem witP_swap {n : ℕ} (s x y : Fin n → ℝ) : witP s x y = witP s y x := by
  ext k l
  unfold witP
  simp only [Matrix.of_apply, witQ_comm s y x]
  split_ifs <;> ring1

theorem witP_left {n : ℕ} (s x y : Fin n → ℝ) (l : Fin n) : ∑ k, x k * witP s x y k l = 0 := by
  have h : ∀ k, x k * witP s x y k l =
      (if k = l then x k * (witQ s x x l * witQ s y y l - witQ s x y l ^ 2) else 0) +
        ((witQ s x y l * y l - witQ s y y l * x l) * (if s k = s l then x k * x k else 0) +
          (witQ s x y l * x l - witQ s x x l * y l) * (if s k = s l then x k * y k else 0)) := by
    intro k
    unfold witP
    simp only [Matrix.of_apply]
    split_ifs with h1 h2 h2
    · ring1
    · ring1
    · exact absurd (congrArg s h2) h1
    · ring1
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ l]
  simp only [Finset.mem_univ, ite_true]
  change _ + ((_) * witQ s x x l + (_) * witQ s x y l) = 0
  ring1

theorem witP_right {n : ℕ} (s x y : Fin n → ℝ) (l : Fin n) : ∑ k, y k * witP s x y k l = 0 := by
  rw [witP_swap]
  exact witP_left s y x l

theorem witP_transpose {n : ℕ} (s x y : Fin n → ℝ) : (witP s x y).transpose = witP s x y := by
  ext k l
  rw [Matrix.transpose_apply]
  unfold witP
  simp only [Matrix.of_apply]
  by_cases hs : s k = s l
  · rw [witQ_congr s x x hs, witQ_congr s y y hs, witQ_congr s x y hs]
    simp only [hs, eq_comm (a := l) (b := k)]
    split_ifs <;> ring1
  · simp only [hs, Ne.symm hs, ite_false]

theorem witP_comm {n : ℕ} (s x y : Fin n → ℝ) :
    witP s x y * Matrix.diagonal s = Matrix.diagonal s * witP s x y := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hs : s k = s l
  · rw [hs, mul_comm]
  · have h : witP s x y k l = 0 := by
      unfold witP
      simp only [Matrix.of_apply, hs, ite_false]
    rw [h, zero_mul, mul_zero]

theorem witP_continuous {Z : Type*} [TopologicalSpace Z] {n : ℕ} (s : Fin n → ℝ) {x y : Z → Fin n → ℝ}
    (hx : ∀ k, Continuous fun z => x z k) (hy : ∀ k, Continuous fun z => y z k) :
    Continuous fun z => witP s (x z) (y z) := by
  have hq : ∀ {a b : Z → Fin n → ℝ}, (∀ k, Continuous fun z => a z k) → (∀ k, Continuous fun z => b z k) →
      ∀ l, Continuous fun z => witQ s (a z) (b z) l := by
    intro a b ha hb l
    refine continuous_finsetSum _ fun m _ => ?_
    by_cases h : s m = s l
    · simp only [h, ite_true]
      exact (ha m).mul (hb m)
    · simp only [h, ite_false]
      exact continuous_const
  refine continuous_matrix fun k l => ?_
  change Continuous fun z => if s k = s l then
    (if k = l then witQ s (x z) (x z) l * witQ s (y z) (y z) l - witQ s (x z) (y z) l ^ 2 else 0) -
      (witQ s (y z) (y z) l * (x z k * x z l) - witQ s (x z) (y z) l * (x z k * y z l + y z k * x z l) +
        witQ s (x z) (x z) l * (y z k * y z l)) else 0
  have h2 : Continuous fun z => witQ s (y z) (y z) l * (x z k * x z l) -
      witQ s (x z) (y z) l * (x z k * y z l + y z k * x z l) + witQ s (x z) (x z) l * (y z k * y z l) :=
    (((hq hy hy l).mul ((hx k).mul (hx l))).sub ((hq hx hy l).mul (((hx k).mul (hy l)).add ((hy k).mul (hx l))))).add
      ((hq hx hx l).mul ((hy k).mul (hy l)))
  by_cases hs : s k = s l
  · simp only [hs, ite_true]
    refine Continuous.sub ?_ h2
    by_cases hkl : k = l
    · simp only [hkl, ite_true]
      exact ((hq hx hx l).mul (hq hy hy l)).sub ((hq hx hy l).pow 2)
    · simp only [hkl, ite_false]
      exact continuous_const
  · simp only [hs, ite_false]
    exact continuous_const

/-- The matrix `P T P`, for the matrix `P` that belongs to the rows `i` and `j` of `U`. -/
noncomputable def witS {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) (T U : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := witP s (U i) (U j) * T * witP s (U i) (U j)

theorem witS_symm {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) (T U : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : (T * Matrix.diagonal s).transpose = T * Matrix.diagonal s)
    (h₂ : (Matrix.diagonal s * T).transpose = Matrix.diagonal s * T) :
    (witS s i j T U * Matrix.diagonal s).transpose = witS s i j T U * Matrix.diagonal s ∧
      (Matrix.diagonal s * witS s i j T U).transpose = Matrix.diagonal s * witS s i j T U := by
  unfold witS
  have hP := witP_transpose s (U i) (U j)
  have hc := witP_comm s (U i) (U j)
  generalize witP s (U i) (U j) = P at hP hc ⊢
  have e1 : P * T * P * Matrix.diagonal s = P * (T * Matrix.diagonal s) * P := by
    rw [Matrix.mul_assoc (P * T), hc]
    simp only [Matrix.mul_assoc]
  have e2 : Matrix.diagonal s * (P * T * P) = P * (Matrix.diagonal s * T) * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [e1, Matrix.transpose_mul, Matrix.transpose_mul, h₁, hP, ← Matrix.mul_assoc]
  · rw [e2, Matrix.transpose_mul, Matrix.transpose_mul, h₂, hP, ← Matrix.mul_assoc]

theorem witS_rows {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) (T U W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) :
    (U * witS s i j T U * W) i b = 0 ∧ (U * witS s i j T U * W) j b = 0 := by
  have e : U * witS s i j T U * W = U * witP s (U i) (U j) * (T * witP s (U i) (U j) * W) := by
    unfold witS
    simp only [Matrix.mul_assoc]
  have h1 : ∀ k, (U * witP s (U i) (U j)) i k = 0 := fun k => witP_left s (U i) (U j) k
  have h2 : ∀ k, (U * witP s (U i) (U j)) j k = 0 := fun k => witP_right s (U i) (U j) k
  constructor
  · rw [e, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h1 k, zero_mul]
  · rw [e, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h2 k, zero_mul]

/-- The vector with equal entries at the positions in `R`, of length one. -/
noncomputable def witVec {n : ℕ} (R : Finset (Fin n)) (k : Fin n) : ℝ := if k ∈ R then (√(R.card : ℝ))⁻¹ else 0

theorem witVec_of_notMem {n : ℕ} {R : Finset (Fin n)} {k : Fin n} (h : k ∉ R) : witVec R k = 0 := by
  unfold witVec
  simp only [h, ite_false]

theorem witVec_self {n : ℕ} {R : Finset (Fin n)} (hR : R.Nonempty) : witVec R ⬝ᵥ witVec R = 1 := by
  have hc : (0 : ℝ) < R.card := Nat.cast_pos.2 hR.card_pos
  have h : ∀ k, witVec R k * witVec R k = if k ∈ R then (R.card : ℝ)⁻¹ else 0 := by
    intro k
    unfold witVec
    split_ifs
    · rw [← mul_inv, Real.mul_self_sqrt hc.le]
    · rw [mul_zero]
  change ∑ k, witVec R k * witVec R k = 1
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc.ne']

theorem witVec_disjoint {n : ℕ} {R R' : Finset (Fin n)} (h : Disjoint R R') (k : Fin n) :
    witVec R k * witVec R' k = 0 := by
  by_cases hk : k ∈ R
  · rw [witVec_of_notMem (Finset.disjoint_left.1 h hk), mul_zero]
  · rw [witVec_of_notMem hk, zero_mul]

end OrthogonalCompletion

end
