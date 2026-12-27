module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Separated sets and the covering of a Euclidean ball

A set of points that are pairwise separated, with the largest number of elements, covers. In dimension `d`, a ball of
radius `R` is covered by at most `(1 + 2 R / ρ) ^ d` balls of radius `ρ`.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- If the sizes of the separated subsets are bounded, then there is a separated subset that covers. -/
theorem nbp_maximal {α : Type*} (P : α → Prop) (r : α → α → Prop) (hr : ∀ a b, r a b → r b a) (N : ℕ)
    (hN : ∀ A : Finset α, (∀ a ∈ A, P a) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r a b) → A.card ≤ N) :
    ∃ A : Finset α, (∀ a ∈ A, P a) ∧ A.card ≤ N ∧ ∀ z, P z → ∃ a ∈ A, z = a ∨ ¬r z a := by
  classical
  let Q : ℕ → Prop := fun k => ∃ A : Finset α, A.card = k ∧ (∀ a ∈ A, P a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r a b
  have h0 : Q 0 := ⟨∅, Finset.card_empty, by simp, by simp⟩
  obtain ⟨A, hA, hP, hsep⟩ : Q (Nat.findGreatest Q N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨A, hP, hN A hP hsep, fun z hz => ?_⟩
  by_contra hcon
  have hz' : ∀ a ∈ A, z ≠ a ∧ r z a := by
    intro a ha
    refine ⟨fun h => hcon ⟨a, ha, Or.inl h⟩, ?_⟩
    by_contra h
    exact hcon ⟨a, ha, Or.inr h⟩
  have hzA : z ∉ A := fun h => (hz' z h).1 rfl
  have hP' : ∀ a ∈ insert z A, P a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with h | ha
    · rw [h]
      exact hz
    · exact hP a ha
  have hsep' : ∀ a ∈ insert z A, ∀ b ∈ insert z A, a ≠ b → r a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with h | ha
    · rcases Finset.mem_insert.1 hb with h' | hb
      · exact absurd (h.trans h'.symm) hab
      · rw [h]
        exact (hz' b hb).2
    · rcases Finset.mem_insert.1 hb with h' | hb
      · rw [h']
        exact hr _ _ (hz' a ha).2
      · exact hsep a ha b hb hab
  have hQ : Q (Nat.findGreatest Q N + 1) :=
    ⟨insert z A, by rw [Finset.card_insert_of_notMem hzA, hA], hP', hsep'⟩
  have hle : Nat.findGreatest Q N + 1 ≤ N := by
    have h1 := hN _ hP' hsep'
    rwa [Finset.card_insert_of_notMem hzA, hA] at h1
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hQ

/-- A separated set in a ball of a Euclidean space is small. -/
theorem nbp_packing {ι : Type*} [Fintype ι] [Nonempty ι] {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (A : Finset (EuclideanSpace ℝ ι)) (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ρ < ‖a - b‖) :
    (A.card : ℝ) ≤ (1 + 2 * R / ρ) ^ Fintype.card ι := by
  have hd : (Set.PairwiseDisjoint (A : Set (EuclideanSpace ℝ ι)) fun a => Metric.ball a (ρ / 2)) := by
    intro a ha b hb hab
    refine Metric.ball_disjoint_ball ?_
    rw [add_halves, dist_eq_norm]
    exact (hsep a ha b hb hab).le
  have hsub : (⋃ a ∈ A, Metric.ball a (ρ / 2)) ⊆ Metric.ball (0 : EuclideanSpace ℝ ι) (R + ρ / 2) := by
    refine Set.iUnion₂_subset fun a ha => Metric.ball_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact add_le_add (hA a ha) le_rfl
  have h1 := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ ι))) hsub
  rw [measure_biUnion_finset hd fun a _ => measurableSet_ball] at h1
  have hball : ∀ (x : EuclideanSpace ℝ ι) (r : ℝ), 0 ≤ r → volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ Fintype.card ι) * volume (Metric.ball (0 : EuclideanSpace ℝ ι) 1) := by
    intro x r hr
    rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace]
  simp only [hball _ _ (half_pos hρ).le, hball _ _ (add_nonneg hR (half_pos hρ).le)] at h1
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ ι) one_pos).ne'
    measure_ball_lt_top.ne).1 h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (pow_nonneg (add_nonneg hR (half_pos hρ).le) _)] at h2
  have h3 : R + ρ / 2 = (1 + 2 * R / ρ) * (ρ / 2) := by
    field_simp
    ring
  rw [h3, mul_pow] at h2
  exact le_of_mul_le_mul_right h2 (pow_pos (half_pos hρ) _)

/-- A ball of radius `R` is covered by at most `(1 + 2 R / ρ) ^ d` balls of radius `ρ`. -/
theorem nbp_ball_cover (ι : Type*) [Fintype ι] {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∃ T : Finset (ι → ℝ), (T.card : ℝ) ≤ (1 + 2 * R / ρ) ^ Fintype.card ι ∧
      ∀ y : ι → ℝ, ∑ i, y i ^ 2 ≤ R ^ 2 → ∃ c ∈ T, ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨{0}, ?_, fun y _ => ⟨0, Finset.mem_singleton_self _, ?_⟩⟩
    · simp [Fintype.card_eq_zero]
    · simp [sq_nonneg]
  have hb : (0 : ℝ) ≤ (1 + 2 * R / ρ) ^ Fintype.card ι :=
    pow_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hR) hρ.le)) _
  obtain ⟨A, _, hcard, hcov⟩ := nbp_maximal (fun a : EuclideanSpace ℝ ι => ‖a‖ ≤ R) (fun a b => ρ < ‖a - b‖)
    (fun a b h => by rwa [norm_sub_rev]) ⌊(1 + 2 * R / ρ) ^ Fintype.card ι⌋₊
    (fun A hA hsep => Nat.le_floor (nbp_packing hR hρ A hA hsep))
  refine ⟨A.image fun a => WithLp.ofLp a, ?_, fun y hy => ?_⟩
  · exact (Nat.cast_le.2 (Finset.card_image_le.trans hcard)).trans (Nat.floor_le hb)
  have hz : ‖WithLp.toLp 2 y‖ ≤ R := by
    refine (sq_le_sq₀ (norm_nonneg _) hR).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hy
  obtain ⟨a, ha, h⟩ := hcov _ hz
  refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
  have h1 : ‖WithLp.toLp 2 y - a‖ ≤ ρ := by
    rcases h with h | h
    · rw [h, sub_self, norm_zero]
      exact hρ.le
    · exact not_lt.1 h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [EuclideanSpace.real_norm_sq_eq] at h2
  exact h2

end OrthogonalCompletion

end
