module

public import OrthogonalCompletion.FastDirections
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
  sorry

/-- Any set of pairs of orthogonal matrices is covered by at most `5 ^ (2 n ^ 2)` translates of a neighborhood of the
identity on which the Cayley transform gives coordinates, with centers in the set. -/
theorem exists_orthogonal_net {n : ℕ} (S : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)) :
    ∃ A : Finset (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ z ∈ A, z ∈ S) ∧ A.card ≤ 5 ^ (2 * n ^ 2) ∧ ∀ z ∈ S, ∃ z₀ ∈ A, ∃ x : Coord n → ℝ, z = pairTranslate z₀ x ∧
        Contracts (fun p => x (Sum.inl p)) ∧ Contracts fun p => x (Sum.inr p) := by
  sorry

theorem fastCount_le {n : ℕ} (t : Fin n → ℕ) : fastCount t ≤ Fintype.card (Coord n) := by
  sorry

/-- The pairs `(U, V)` with `U S Vᵀ` close to `Y` are covered by few balls. -/
theorem exists_ball_cover {n : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {w ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ w)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∃ A : Finset (PairIndex n → ℝ),
      (A.card : ℝ) ≤ 5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) ∧
      ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ, ∑ i, ∑ j, (svdMatrix s U V i j - Y i j) ^ 2 ≤ ε ^ 2 * n →
        ∃ c ∈ A, ∑ k, (pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) k - c k) ^ 2 ≤
          (12 * ε / w) ^ 2 * n := by
  sorry

end OrthogonalCompletion

end
