module

public import OrthogonalCompletion.FastProjection
public import OrthogonalCompletion.SetSample

/-!
# Most sets of positions see the fast directions

If `U` and `V` are spread out, then the entries of the projection on the fast directions are nearly those of a multiple of
the identity. So Lemma 9 applies: for most sets `Ω` with sufficiently fewer elements than there are fast directions, the
Gram determinant of the observations is at least `κ ^ |Ω|`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The entries of the projection on the fast directions of a pair that is spread out. -/
theorem abs_fastProjection_sub_le (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin n → ℕ, (∀ i, t i < K) → ∀ U V : Matrix (Fin n) (Fin n) ℝ,
      SpreadOut t U V → ∀ a b, |fastProjection t U V a b -
        (if a = b then (fastCount t : ℝ) / (Fintype.card (Fin n × Fin n) : ℝ) else 0)| ≤
          C * (Fintype.card (Fin n × Fin n) : ℝ) ^ (-(1 / 5) : ℝ) := by
  sorry

open scoped Classical in
/-- If `m` is smaller than the number of fast directions by at least `c n ^ 2`, then all but a fraction `B / n` of the sets of
`m` positions see the fast directions. -/
theorem most_masks_see (K : ℕ) (w c : ℝ) (hw : 0 < w) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ), 1 ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (∀ i, blockLabel w s i < K) →
      ∀ U V : Matrix (Fin n) (Fin n) ℝ, U.transpose * U = 1 → V.transpose * V = 1 → SpreadOut (blockLabel w s) U V →
        ∀ m : ℕ, c * (n : ℝ) ^ 2 ≤ (fastCount (blockLabel w s) : ℝ) - m →
          (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter fun Ω =>
              ¬ Sees (w ^ 2 * (c / 2)) s U V Ω).card : ℝ) ≤
            B / n * ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) := by
  sorry

end OrthogonalCompletion

end
