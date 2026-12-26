module

public import OrthogonalCompletion.Defs

/-!
# The normal projection at a matrix with orthonormal rows

Let `A` have orthonormal rows. The matrices `M` with `M * Aᵀ + A * Mᵀ = 0` are the tangent directions at `A` to
the set of matrices with orthonormal rows. The projection onto the orthogonal complement of this space is
`M ↦ (M * Aᵀ + A * Mᵀ) * A / 2`.
-/

@[expose] public section

namespace OrthogonalCompletion

variable {p n : ℕ}

/-- The matrix, indexed by positions, of the map `M ↦ (M * Aᵀ + A * Mᵀ) * A / 2`. -/
noncomputable def normalProj (A : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ :=
  Matrix.of fun a b => ((if a.1 = b.1 then (A.transpose * A) a.2 b.2 else 0) + A a.1 b.2 * A b.1 a.2) / 2

theorem proj_gram_symm (A : Matrix (Fin p) (Fin n) ℝ) (j l : Fin n) :
    (A.transpose * A) j l = (A.transpose * A) l j :=
  (Matrix.isSymm_transpose_mul_self A).apply l j

theorem proj_sum_diag (M : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ j l, G j l = G l j)
    (i : Fin p) (j : Fin n) :
    ∑ b : Fin p × Fin n, (if i = b.1 then G j b.2 else 0) * M b.1 b.2 = (M * G) i j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hG j l, mul_comm]

theorem proj_sum_cross (A M : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    ∑ b : Fin p × Fin n, A i b.2 * A b.1 j * M b.1 b.2 = (A * M.transpose * A) i j := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem normalProj_mulVec (A M : Matrix (Fin p) (Fin n) ℝ) :
    (normalProj A).mulVec (fun a => M a.1 a.2) =
      fun a => ((M * A.transpose + A * M.transpose) * A) a.1 a.2 / 2 := by
  funext a
  have h : ∀ b : Fin p × Fin n, normalProj A a b * M b.1 b.2 =
      ((if a.1 = b.1 then (A.transpose * A) a.2 b.2 else 0) * M b.1 b.2 +
        A a.1 b.2 * A b.1 a.2 * M b.1 b.2) / 2 := by
    intro b
    simp only [normalProj, Matrix.of_apply]
    ring
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun b _ => h b, ← Finset.sum_div, Finset.sum_add_distrib,
    proj_sum_diag M _ (proj_gram_symm A), proj_sum_cross, Matrix.add_mul, Matrix.add_apply, Matrix.mul_assoc M]

theorem normalProj_isSymm (A : Matrix (Fin p) (Fin n) ℝ) : (normalProj A).IsSymm := by
  refine Matrix.IsSymm.ext fun a b => ?_
  simp only [normalProj, Matrix.of_apply]
  rw [if_congr (eq_comm : b.1 = a.1 ↔ a.1 = b.1) (proj_gram_symm A b.2 a.2) rfl, mul_comm (A b.1 a.2)]

theorem normalProj_isIdempotentElem {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) :
    IsIdempotentElem (normalProj A) := by
  have key : ∀ v : Fin p × Fin n → ℝ,
      (normalProj A * normalProj A).mulVec v = (normalProj A).mulVec v := by
    intro v
    obtain ⟨M, rfl⟩ : ∃ M : Matrix (Fin p) (Fin n) ℝ, v = fun a => M a.1 a.2 :=
      ⟨Matrix.of fun k l => v (k, l), rfl⟩
    obtain ⟨K, hKdef⟩ : ∃ K : Matrix (Fin p) (Fin p) ℝ, K = M * A.transpose + A * M.transpose := ⟨_, rfl⟩
    have hK : K.transpose = K := by
      rw [hKdef, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, add_comm]
    obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin p) (Fin n) ℝ, N = (1 / 2 : ℝ) • (K * A) := ⟨_, rfl⟩
    have e1 : (normalProj A).mulVec (fun a => M a.1 a.2) = fun a => N a.1 a.2 := by
      rw [normalProj_mulVec, ← hKdef]
      funext a
      rw [hN, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : N * A.transpose = (1 / 2 : ℝ) • K := by
      rw [hN, Matrix.smul_mul, Matrix.mul_assoc, hA, Matrix.mul_one]
    have h2 : A * N.transpose = (1 / 2 : ℝ) • K := by
      have h := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, hK] at h
    have e2 : (normalProj A).mulVec (fun a => N a.1 a.2) = fun a => N a.1 a.2 := by
      have h3 : (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • K = K := by
        rw [← add_smul]
        norm_num
      rw [normalProj_mulVec, h1, h2, h3]
      funext a
      rw [hN, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← Matrix.mulVec_mulVec, e1, e2]
  exact Matrix.ext_of_mulVec_single fun i => key _

/-- The projection has rank `p (p + 1) / 2`. -/
theorem normalProj_rank {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) :
    2 * (normalProj A).rank = p * (p + 1) := by
  have h1 : (A * A.transpose).trace = (p : ℝ) := by rw [hA, Matrix.trace_one, Fintype.card_fin]
  have h2 : ∑ j, (A.transpose * A) j j = (p : ℝ) := by
    rw [← h1, Matrix.trace_mul_comm]
    rfl
  have h3 : ∑ i, ∑ j, A i j * A i j = (p : ℝ) := by
    rw [← h1]
    rfl
  have h4 : (normalProj A).trace = ((p : ℝ) * p + p) / 2 := by
    have h : ∀ a : Fin p × Fin n, normalProj A a a = ((A.transpose * A) a.2 a.2 + A a.1 a.2 * A a.1 a.2) / 2 := by
      intro a
      simp only [normalProj, Matrix.of_apply, ↓reduceIte]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_div, Finset.sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type, h3]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 := SuccessivePivots.rank_eq_trace (normalProj_isIdempotentElem hA)
  rw [h4] at h5
  have h6 : ((2 * (normalProj A).rank : ℕ) : ℝ) = ((p * (p + 1) : ℕ) : ℝ) := by
    push_cast
    rw [h5]
    ring
  exact_mod_cast h6

end OrthogonalCompletion

end
