module

public import SuccessivePivots.Theorems

/-!
# Successive pivots: an example that satisfies all hypotheses

The projection of `ℝ ^ N` onto the vectors with sum zero is `I - J / N`, where `J` is the matrix of ones. It has
rank `N - 1` and satisfies the hypotheses of Lemma 9 for every `N ≥ 2`, with `C = 1`, `c = 1 / 2` and every `k` with
`2 (k + 1) ≤ N`. So the lemma is not vacuous.
-/

@[expose] public section

namespace SuccessivePivots

/-- The rank of a real idempotent matrix is its trace. -/
theorem rank_eq_trace {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : IsIdempotentElem M) :
    (M.rank : ℝ) = M.trace := by
  have h : IsIdempotentElem (Matrix.toLin' M) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hM.eq]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h).trace, Matrix.rank,
    Matrix.toLin'_apply']

/-- The projection of `ℝ ^ N` onto the vectors with sum zero. -/
noncomputable def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i h => (if i = h then 1 else 0) - 1 / (N : ℝ)

theorem centering_apply {N : ℕ} (i h : Fin N) : centering N i h = (if i = h then 1 else 0) - 1 / (N : ℝ) := rfl

theorem centering_isSymm (N : ℕ) : (centering N).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [centering_apply, eq_comm]

theorem centering_isIdempotentElem {N : ℕ} (hN : 0 < N) : IsIdempotentElem (centering N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : ∀ i h m : Fin N, centering N i m * centering N m h =
      (if i = m then (if m = h then 1 else 0) else 0) - (if i = m then 1 / (N : ℝ) else 0) -
        (if m = h then 1 / (N : ℝ) else 0) + 1 / (N : ℝ) * (1 / (N : ℝ)) := by
    intro i h m
    rw [centering_apply, centering_apply]
    split_ifs <;> ring
  show centering N * centering N = centering N
  ext i j
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun m _ => h i j m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, centering_apply, ← mul_assoc, mul_one_div_cancel hN']
  simp

theorem centering_rank {N : ℕ} (hN : 0 < N) : (centering N).rank = N - 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : ((centering N).rank : ℝ) = (N : ℝ) - 1 := by
    rw [rank_eq_trace (centering_isIdempotentElem hN), Matrix.trace]
    simp [Matrix.diag, centering_apply, mul_sub, hN']
  have h1 : (((centering N).rank + 1 : ℕ) : ℝ) = (N : ℝ) := by
    push_cast
    linarith
  have h2 : (centering N).rank + 1 = N := by exact_mod_cast h1
  omega

theorem centering_entry {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    |centering N i j - (if i = j then ((N - 1 : ℕ) : ℝ) / N else 0)| ≤ 1 * (N : ℝ) ^ (-(1 / 5) : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcast : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / (N : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one, sub_div, div_self hN']
  have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 5) : ℝ) := by positivity
  rw [centering_apply, hcast, one_mul]
  split_ifs
  · rwa [sub_self, abs_zero]
  · have h1 : 1 / (N : ℝ) = (N : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [zero_sub, sub_zero, abs_neg, abs_of_nonneg (by positivity), h1]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- Lemma 9 applies to `I - J / N` for every `N ≥ 2`, with `C = 1` and `c = 1 / 2`. -/
theorem successive_pivots_centering :
    ∃ B : ℝ, ∀ N k : ℕ, 2 * (k + 1) ≤ N →
      failureProbability (centering N) (1 / 2) k ≤ B * (N : ℝ) ^ (-(11 / 5) : ℝ) := by
  obtain ⟨B, hB⟩ := successive_pivots 1 (1 / 2) (by norm_num)
  refine ⟨B, fun N k hk => ?_⟩
  have hN : 0 < N := by omega
  refine hB N (N - 1) k (centering N) (centering_isSymm N) (centering_isIdempotentElem hN) (centering_rank hN)
    (centering_entry hN) ?_
  have h1 : 2 * ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
  rw [Nat.cast_sub hN, Nat.cast_one]
  linarith

end SuccessivePivots

end
