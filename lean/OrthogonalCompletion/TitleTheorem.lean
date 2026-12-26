module

public import OrthogonalCompletion.Alternatives
public import OrthogonalCompletion.GoodMasks
public import OrthogonalCompletion.Positions
public import OrthogonalCompletion.Rotation

/-!
# Proof that a random orthogonal matrix is determined by slightly more than half of its entries

For most sets of positions some orthogonal matrix is good and every missing position is linked. For such a set
almost every orthogonal matrix has good alternatives only, and almost no orthogonal matrix has a good alternative
that differs from it at a missing position. So almost every orthogonal matrix has no alternative but itself.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- If some orthogonal matrix is good for `Ω` and every missing position is linked, then the entries at the positions
in `Ω` determine almost every orthogonal matrix. -/
theorem haar_not_determined_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hgood : Good Ω W) (hlink : Linked Ω)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | ¬ Determined Ω (X : Matrix (Fin n) (Fin n) ℝ)} = 0 := by
  have h1 := haar_bad_alternative_eq_zero Ω μ (haar_not_good_eq_zero Ω W hW hgood μ)
  have h2 : ∀ q : Fin n × Fin n, μ {X | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ Good Ω Y ∧ Y q.1 q.2 ≠ X.1 q.1 q.2} = 0 := by
    intro q
    by_cases hq : q ∈ Ω
    · refine measure_mono_null (fun X hX => ?_) measure_empty
      obtain ⟨Y, _, hag, _, hne⟩ := hX
      exact hne (hag q hq)
    · obtain ⟨j, k, hji, hjl, hik, hjk⟩ := hlink q.1 q.2 hq
      exact haar_good_alternative_eq_zero Ω hji hjl hik hjk μ
  refine measure_mono_null (fun X hX => ?_) (measure_union_null h1 (measure_iUnion_null h2))
  have hX' : ¬ Determined Ω (X : Matrix (Fin n) (Fin n) ℝ) := hX
  simp only [Determined, not_forall] at hX'
  obtain ⟨Y, hY, hag, hne⟩ := hX'
  by_cases hg : Good Ω Y
  · have hex : ∃ i l, Y i l ≠ X.1 i l := by
      by_contra h
      exact hne (Matrix.ext fun i l => not_not.1 fun hil => h ⟨i, l, hil⟩)
    obtain ⟨i, l, hil⟩ := hex
    exact Or.inr (Set.mem_iUnion.2 ⟨(i, l), Y, hY, hag, hg, hil⟩)
  · exact Or.inl ⟨Y, hY, hag, hg⟩

theorem zero_le_indicator (q : Prop) [Decidable q] : (0 : ℝ) ≤ if q then 1 else 0 := by
  by_cases h : q
  · rw [if_pos_eq h]
    exact zero_le_one
  · rw [if_neg_eq h]

/-- If the matrix is almost surely determined for every set that has neither of two properties, then the probability
of ambiguity is at most the sum of the probabilities of these properties. -/
theorem ambiguityProbability_le {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [IsProbabilityMeasure μ]
    (m : ℕ) (E F : Finset (Fin n × Fin n) → Prop)
    (h : ∀ Ω, ¬ E Ω → ¬ F Ω → μ {X | ¬ Determined Ω (X : Matrix (Fin n) (Fin n) ℝ)} = 0) :
    ambiguityProbability μ m ≤ maskProbability n n m E + maskProbability n n m F := by
  classical
  unfold ambiguityProbability maskProbability
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Ω _ => ?_
  have hone : μ.real {X | ¬ Determined Ω (X : Matrix (Fin n) (Fin n) ℝ)} ≤ 1 := measureReal_le_one
  by_cases hE : E Ω
  · rw [if_pos_eq hE]
    exact hone.trans (le_add_of_nonneg_right (zero_le_indicator _))
  · by_cases hF : F Ω
    · rw [if_pos_eq hF]
      exact hone.trans (le_add_of_nonneg_left (zero_le_indicator _))
    · rw [if_neg_eq hE, if_neg_eq hF, add_zero, measureReal_def, h Ω hE hF, ENNReal.toReal_zero]

/-- **A random orthogonal matrix is determined by slightly more than half of its entries.** Let `δ > 0` and
`ε > 0`. If `n` is large enough and `m ≥ n (n - 1) / 2 + δ n ^ 2`, then a random orthogonal matrix of order `n` is,
except with probability at most `ε`, the only orthogonal matrix that has its entries at `m` uniformly random
positions. The number `n (n - 1) / 2` is the dimension of the orthogonal group. How large `n` must be depends only
on `δ` and `ε`. -/
theorem random_orthogonal_determined (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (n : ℝ) * (n - 1) / 2 + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        ambiguityProbability μ m ≤ ε := by
  obtain ⟨n₁, h₁⟩ := most_masks_good δ (ε / 2) hδ (half_pos hε)
  obtain ⟨n₂, h₂⟩ := most_masks_linked δ (ε / 2) hδ (half_pos hε)
  refine ⟨max n₁ n₂, fun n m hn hm μ _ _ => ?_⟩
  refine (ambiguityProbability_le μ m _ _ fun Ω hE hF => ?_).trans ((add_le_add
    (h₁ n m ((le_max_left _ _).trans hn) hm) (h₂ n m ((le_max_right _ _).trans hn) hm)).trans (add_halves ε).le)
  obtain ⟨W, hW, hgood⟩ := not_not.1 hE
  exact haar_not_determined_eq_zero Ω W hW hgood (not_not.1 hF) μ

end OrthogonalCompletion

end
