module

public import OrthogonalCompletion.LocalUniqueness

/-!
# The theorems on local uniqueness are not vacuous

Hadamard matrices of every order `2 ^ k` exist, by the construction of Sylvester. So
`hadamard_locally_determined` applies to matrices of arbitrarily large order.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The Hadamard matrix of order two. -/
theorem isHadamard_two : (Matrix.of fun i j : Fin 2 => if i = 1 ∧ j = 1 then (-1 : ℝ) else 1).IsHadamard := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Matrix.of_apply, Unitary.mem_iff]
    split_ifs <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Function.swap]

/-- There is a Hadamard matrix of every order `2 ^ k`. -/
theorem exists_isHadamard (k : ℕ) : ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, H.IsHadamard := by
  induction k with
  | zero =>
    change ∃ H : Matrix (Fin 1) (Fin 1) ℝ, H.IsHadamard
    refine ⟨1, fun i j => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim i j, Matrix.one_apply_eq]
      exact one_mem _
    · rw [Matrix.conjTranspose_one, mul_one, Fintype.card_fin, Nat.cast_one, one_smul]
    · rw [Matrix.conjTranspose_one, mul_one, Fintype.card_fin, Nat.cast_one, one_smul]
  | succ k ih =>
    obtain ⟨H, hH⟩ := ih
    let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) := finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)
    exact ⟨_, (hH.kronecker isHadamard_two).reindex e e⟩

end OrthogonalCompletion

end
