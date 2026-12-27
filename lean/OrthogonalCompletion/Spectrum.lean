module

public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.Impossibility

/-!
# A matrix with prescribed singular values and random singular vectors is determined by its revealed entries

This is the statement of Theorem 3(b) of the paper ("Exact recovery"), for every list of singular values. Its proof in
Lean is not finished. Let `X = U S Vᵀ` with independent random orthogonal matrices `U` and `V`, and let `D` be the exact
count. Fix `δ > 0` and reveal `m ≥ D + δ n ^ 2` random entries. Then with probability tending to one `X` is the only
matrix with these singular values that has the revealed entries.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- Every matrix of the form `U S Vᵀ`, with `U` and `V` orthogonal, that has the entries of `X` at the positions in `Ω`
is equal to `X`. If `X` has this form, then it is the only such matrix with these entries. For nonnegative `s` the
matrices of this form are those with the singular values `s`. -/
def DeterminedBy {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, svdMatrix s U V a.1 a.2 = X a.1 a.2) → svdMatrix s U V = X

/-- The probability that `X = U S Vᵀ` is not determined by its entries on `Ω`, when `U` and `V` are independent with
law `μ` and `Ω` is drawn uniformly from all sets of `m` positions, independently of them. It is the average over `Ω`
of the probability for a fixed `Ω`. The set in question is a countable union of compact sets, so its outer measure is
its probability; this is not used. The value is `0` by convention if `m > n ^ 2`. -/
noncomputable def spectrumAmbiguity {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) (m : ℕ) :
    ℝ :=
  (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)),
    (μ.prod μ).real {z | ¬ DeterminedBy s Ω (svdMatrix s z.1 z.2)}) /
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ)

/-- **Theorem 3(b).** Let `δ, ε > 0`. If `n` is large enough, then for every list `s` of `n` nonnegative numbers and
every `m ≥ D + δ n ^ 2`, where `D` is the exact count of `s`, the matrix `X = U S Vᵀ`, with independent uniformly random
orthogonal matrices `U` and `V`, is determined among all matrices with the singular values `s` by its entries at `m`
uniformly random positions, except with probability at most `ε`. How large `n` must be depends only on `δ` and `ε`. -/
theorem random_matrix_determined (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (exactCount s : ℝ) + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        spectrumAmbiguity s μ m ≤ ε := by
  sorry

end OrthogonalCompletion

end
