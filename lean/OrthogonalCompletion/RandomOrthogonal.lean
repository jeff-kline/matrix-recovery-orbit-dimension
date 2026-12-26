module

public import OrthogonalCompletion.LocalUniqueness

/-!
# A random orthogonal matrix is determined by slightly more than half of its entries

This is Theorem 3(b) of the paper ("Exact recovery") when all singular values are equal to one. The matrix is
drawn from Haar measure on the orthogonal group, and the revealed positions form a uniformly random set that is
independent of the matrix. In the paper `X = U * Vᵀ` with independent Haar matrices `U` and `V`. Such a product is
again a Haar matrix, by invariance. That step is not formalized.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The entries of `X` at the positions in `Ω` determine `X` among all orthogonal matrices: an orthogonal matrix
`Y` that agrees with `X` on `Ω` is equal to `X`. -/
def Determined {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y a.1 a.2 = X a.1 a.2) → Y = X

/-- The probability that `X` is not determined by its entries on `Ω`, where `X` has law `μ` and `Ω` is drawn
uniformly from all sets of `m` positions, independently of `X`. By independence it is the average over `Ω` of the
probability for a fixed `Ω`. The set of these `X` is not assumed to be measurable: `μ` gives its outer measure, so
an upper bound here is at least as strong as one for a measurable set. If `m > n ^ 2` there is no such `Ω`, and the
value is `0` by the convention for division by zero. -/
noncomputable def ambiguityProbability {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) (m : ℕ) : ℝ :=
  (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)),
    μ.real {X | ¬ Determined Ω (X : Matrix (Fin n) (Fin n) ℝ)}) /
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ)

/-- The orthogonal group is compact. -/
theorem isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1 :
      Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox isClosed_unitary fun X hX => ?_
  refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => ?_
  exact Set.mem_Icc.2 (abs_le.1 (proj_abs_le_one ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hX) i j))

/-- The orthogonal group has a Haar measure of total mass one. -/
theorem exists_haar_probability (n : ℕ) :
    ∃ μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)
  refine ⟨Measure.haarMeasure ⊤, inferInstance, ⟨?_⟩⟩
  rw [← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

/-- **A random orthogonal matrix is determined by slightly more than half of its entries.** Let `δ > 0` and
`ε > 0`. If `n` is large enough and `m ≥ n (n - 1) / 2 + δ n ^ 2`, then a random orthogonal matrix of order `n` is,
except with probability at most `ε`, the only orthogonal matrix that has its entries at `m` uniformly random
positions. The number `n (n - 1) / 2` is the dimension of the orthogonal group. How large `n` must be depends only
on `δ` and `ε`. -/
theorem random_orthogonal_determined (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (n : ℝ) * (n - 1) / 2 + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        ambiguityProbability μ m ≤ ε := by
  sorry

end OrthogonalCompletion

end
