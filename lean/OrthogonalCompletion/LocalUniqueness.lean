module

public import OrthogonalCompletion.SetSample
public import OrthogonalCompletion.Separation

/-!
# Local uniqueness from slightly more than half of the entries

This is the remark at the end of the section "Exact recovery" of the paper, with a rate, and for all orthogonal
matrices whose entries are small enough. The matrix is fixed. Only the revealed positions are random.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- Matrices with orthonormal rows. The number `p n - p (p + 1) / 2` is the dimension of the set of `p × n`
matrices with orthonormal rows. -/
theorem frame_locally_determined (C δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p n m : ℕ) (A : Matrix (Fin p) (Fin n) ℝ), A * A.transpose = 1 →
      (∀ i j, A i j ^ 2 ≤ C * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) →
      (∀ j l, |(A.transpose * A) j l - (if j = l then (p : ℝ) / n else 0)| ≤
        C * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) →
      (p : ℝ) * n - p * (p + 1) / 2 + δ * (p * n) ≤ m →
      maskProbability p n m (fun Ω => ¬ LocallyDetermined Ω A) ≤ B * ((p * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) := by
  sorry

/-- **Local uniqueness for a fixed orthogonal matrix.** For every `C` and every `δ > 0` there is a constant `B`
with the following property. Let `X` be an orthogonal matrix of order `n` whose entries have squares at most
`C n ^ (-2/5)`, and let `m ≥ (1/2 + δ) n ^ 2`. Reveal the entries of `X` at a uniformly random set of `m`
positions. Except with probability at most `B n ^ (-22/5)`, they determine `X` locally among the orthogonal
matrices. -/
theorem orthogonal_locally_determined (C δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin n) ℝ), X ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      (∀ i j, X i j ^ 2 ≤ C * (n : ℝ) ^ (-(2 / 5) : ℝ)) →
      (1 / 2 + δ) * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ LocallyDetermined Ω X) ≤ B * (n : ℝ) ^ (-(22 / 5) : ℝ) := by
  sorry

/-- **Local uniqueness for normalized Hadamard matrices.** For every `δ > 0` there is a constant `B` such that,
for every real Hadamard matrix `H` of order `n` and every `m ≥ (1/2 + δ) n ^ 2`, the entries of `H / √n` at a
uniformly random set of `m` positions determine `H / √n` locally among the orthogonal matrices, except with
probability at most `B n ^ (-22/5)`. -/
theorem hadamard_locally_determined (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ (n m : ℕ) (H : Matrix (Fin n) (Fin n) ℝ), H.IsHadamard →
      (1 / 2 + δ) * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ LocallyDetermined Ω ((1 / √(n : ℝ)) • H)) ≤
        B * (n : ℝ) ^ (-(22 / 5) : ℝ) := by
  sorry

end OrthogonalCompletion

end
