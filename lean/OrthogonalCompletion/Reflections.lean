module

public import OrthogonalCompletion.PolynomialNull
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Products of reflections

The reflection in the hyperplane orthogonal to `x`, written without division as `refl_N x`, and the fact that
products of at most `n` reflections take one orthogonal matrix to any other, up to the signs of the columns.
-/

@[expose] public section

namespace OrthogonalCompletion

open Matrix

/-- The squared length of a vector. -/
def refl_s {n : ℕ} (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x

/-- The reflection in the hyperplane orthogonal to `x`, multiplied by the squared length of `x`. -/
def refl_N {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  refl_s x • (1 : Matrix (Fin n) (Fin n) ℝ) - (2 : ℝ) • vecMulVec x x

/-- The reflection in the hyperplane orthogonal to `x`. -/
noncomputable def refl_H {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (refl_s x)⁻¹ • refl_N x

theorem refl_N_eq_smul {n : ℕ} (x : Fin n → ℝ) (hx : refl_s x ≠ 0) : refl_N x = refl_s x • refl_H x := by
  rw [refl_H, smul_smul, mul_inv_cancel₀ hx, one_smul]

theorem refl_N_transpose {n : ℕ} (x : Fin n → ℝ) : (refl_N x)ᵀ = refl_N x := by
  simp [refl_N]

theorem refl_N_mul_self {n : ℕ} (x : Fin n → ℝ) :
    refl_N x * refl_N x = (refl_s x) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [refl_N, refl_s, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  module

theorem refl_H_mem {n : ℕ} (x : Fin n → ℝ) (hx : refl_s x ≠ 0) :
    refl_H x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin n) ℝ]
  have h : (refl_s x)⁻¹ * (refl_s x)⁻¹ * (refl_s x) ^ 2 = 1 := by field_simp
  rw [refl_H, transpose_smul, refl_N_transpose, Matrix.smul_mul, Matrix.mul_smul, refl_N_mul_self, smul_smul,
    smul_smul, h, one_smul]

theorem refl_N_mulVec {n : ℕ} (x u : Fin n → ℝ) :
    refl_N x *ᵥ u = refl_s x • u - (2 * (x ⬝ᵥ u)) • x := by
  rw [refl_N, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

theorem refl_H_mulVec_fixed {n : ℕ} (x u : Fin n → ℝ) (hx : refl_s x ≠ 0) (h : x ⬝ᵥ u = 0) :
    refl_H x *ᵥ u = u := by
  rw [refl_H, smul_mulVec, refl_N_mulVec, h, mul_zero, zero_smul, sub_zero, smul_smul,
    inv_mul_cancel₀ hx, one_smul]

/-- One reflection takes a unit vector `y` to a unit vector `w`, up to sign, and fixes every vector that is
orthogonal to both. -/
theorem refl_step {n : ℕ} (y w : Fin n → ℝ) (hy : y ⬝ᵥ y = 1) (hw : w ⬝ᵥ w = 1) :
    ∃ x : Fin n → ℝ, refl_s x ≠ 0 ∧ (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ refl_H x *ᵥ y = e • w) ∧
      ∀ u : Fin n → ℝ, y ⬝ᵥ u = 0 → w ⬝ᵥ u = 0 → refl_H x *ᵥ u = u := by
  by_cases hyw : y = w
  · have hs : refl_s w = 1 := hw
    have hs0 : refl_s w ≠ 0 := by
      rw [hs]
      exact one_ne_zero
    refine ⟨w, hs0, ⟨-1, Or.inr rfl, ?_⟩, fun u _ hu => refl_H_mulVec_fixed w u hs0 hu⟩
    rw [hyw, refl_H, smul_mulVec, refl_N_mulVec, hs, hw]
    module
  · have hs0 : refl_s (y - w) ≠ 0 := fun h =>
      hyw (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h))
    have hs : refl_s (y - w) = 2 * ((y - w) ⬝ᵥ y) := by
      simp only [refl_s, sub_dotProduct, dotProduct_sub, hy, hw, dotProduct_comm w y]
      ring
    refine ⟨y - w, hs0, ⟨1, Or.inl rfl, ?_⟩, fun u hu hu' => refl_H_mulVec_fixed _ u hs0 ?_⟩
    · rw [refl_H, smul_mulVec, refl_N_mulVec, ← hs, ← smul_sub, sub_sub_cancel, smul_smul,
        inv_mul_cancel₀ hs0]
    · rw [sub_dotProduct, hu, hu', sub_zero]

/-- The dot product of two columns of an orthogonal matrix. -/
theorem refl_col_dot {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (i k : Fin n) : (fun a => Y a i) ⬝ᵥ (fun a => Y a k) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hY) i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

theorem refl_list_mem {n : ℕ} (l : List (Fin n → ℝ)) (hl : ∀ x ∈ l, refl_s x ≠ 0) :
    (l.map refl_H).prod ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hM
  exact refl_H_mem x (hl x hx)

theorem refl_list_prod {n : ℕ} (l : List (Fin n → ℝ)) (hl : ∀ x ∈ l, refl_s x ≠ 0) :
    (l.map refl_N).prod = (l.map refl_s).prod • (l.map refl_H).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih fun z hz => hl z (List.mem_cons_of_mem _ hz), refl_N_eq_smul x (hl x List.mem_cons_self),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- After `j` reflections the first `j` columns agree with those of `W`, up to sign. -/
theorem refl_columns {n : ℕ} {X W : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (j : ℕ) (hj : j ≤ n) :
    ∃ l : List (Fin n → ℝ), l.length = j ∧ (∀ x ∈ l, refl_s x ≠ 0) ∧
      ∀ i : Fin n, i.val < j →
        ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ a, ((l.map refl_H).prod * X) a i = e * W a i := by
  induction j with
  | zero => exact ⟨[], rfl, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨l, hlen, hl, hcol⟩ := ih (Nat.le_of_succ_le hj)
    set Y := (l.map refl_H).prod * X with hYdef
    have hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem (refl_list_mem l hl) hX
    set c : Fin n := ⟨j, hj⟩
    obtain ⟨x, hx, ⟨e, he, hxe⟩, hfix⟩ := refl_step (fun a => Y a c) (fun a => W a c)
      (by simp [refl_col_dot hY]) (by simp [refl_col_dot hW])
    have hnew : ((x :: l).map refl_H).prod * X = refl_H x * Y := by
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ← hYdef]
    refine ⟨x :: l, by rw [List.length_cons, hlen], List.forall_mem_cons.2 ⟨hx, hl⟩, fun i hi => ?_⟩
    rw [hnew]
    have happ : ∀ a, (refl_H x * Y) a i = (refl_H x *ᵥ fun b => Y b i) a := fun a => rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hij | hij
    · obtain ⟨e', he', hcol'⟩ := hcol i hij
      have hic : i ≠ c := fun h => by
        rw [h] at hij
        exact Nat.lt_irrefl j hij
      have hYi : (fun b => Y b i) = e' • fun b => W b i := funext hcol'
      have hWi : (fun a => W a c) ⬝ᵥ (fun a => W a i) = 0 := by
        simp [refl_col_dot hW, hic.symm]
      have hyi : (fun a => Y a c) ⬝ᵥ (fun a => W a i) = 0 := by
        have h0 : (fun a => Y a c) ⬝ᵥ (fun a => Y a i) = 0 := by
          simp [refl_col_dot hY, hic.symm]
        rw [hYi, dotProduct_smul, smul_eq_mul] at h0
        have he0 : e' ≠ 0 := by
          rcases he' with h | h <;> rw [h] <;> norm_num
        exact (mul_eq_zero.1 h0).resolve_left he0
      refine ⟨e', he', fun a => ?_⟩
      rw [happ, hYi, mulVec_smul, hfix _ hyi hWi]
      rfl
    · have hic : i = c := Fin.ext hij
      refine ⟨e, he, fun a => ?_⟩
      rw [happ, hic, hxe]
      rfl

/-- Reflections take an orthogonal matrix `X` to an orthogonal matrix `W`, up to the signs of the columns. -/
theorem refl_transitive {n : ℕ} {X W : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ l : List (Fin n → ℝ), l.length = n ∧ (∀ x ∈ l, refl_s x ≠ 0) ∧
      ∃ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧ (l.map refl_H).prod * X = W * Matrix.diagonal e := by
  obtain ⟨l, hlen, hl, hcol⟩ := refl_columns hX hW n le_rfl
  choose e he hY using fun i : Fin n => hcol i i.isLt
  refine ⟨l, hlen, hl, e, he, ?_⟩
  ext a i
  rw [Matrix.mul_diagonal, hY, mul_comm]

end OrthogonalCompletion

end
