module

public import OrthogonalCompletion.OrbitDefs

/-!
# The formula for the exact count

The exact count `D` is defined as a number of nonzero speeds. Here it is expressed by the multiplicities of the
singular values, as in the paper.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The number of times that `v` occurs in the list `s`. -/
noncomputable def valueCount {n : ℕ} (s : Fin n → ℝ) (v : ℝ) : ℕ := (Finset.univ.filter fun i => s i = v).card

theorem count_double {n : ℕ} (q : Fin n × Fin n → Prop) [DecidablePred q] (hq : ∀ i j, q (i, j) → q (j, i)) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ q p).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ q p).card := by
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ q p).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ q p).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ r _ h => ?_) fun p hp => ?_
    · have hp' := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.1, hq p.1 p.2 hp'.2⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · have hp' := (Finset.mem_filter.1 hp).2
      exact ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.1, hq p.1 p.2 hp'.2⟩, rfl⟩
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ q p) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ q p) ∪
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ q p) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hp⟩
      exact (lt_or_gt_of_ne h).imp (fun h' => ⟨h', hp⟩) fun h' => ⟨h', hp⟩
    · rintro (⟨h, hp⟩ | ⟨h, hp⟩)
      · exact ⟨h.ne, hp⟩
      · exact ⟨h.ne', hp⟩
  have h3 : Disjoint (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ q p)
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ q p) :=
    Finset.disjoint_left.2 fun p hp hp' => lt_asymm (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hp').2.1
  rw [h2, Finset.card_union_of_disjoint h3, h1, two_mul]

theorem count_split {n : ℕ} (q r : Fin n × Fin n → Prop) [DecidablePred q] [DecidablePred r]
    (hq : ∀ i j, q (i, j) → q (j, i)) (hr : ∀ p, r p ↔ ¬ q p) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ q p).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ r p).card = n * (n - 1) := by
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ q p) =
      (Finset.univ : Finset (Fin n)).offDiag.filter fun p => q p := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ r p) =
      (Finset.univ : Finset (Fin n)).offDiag.filter fun p => ¬ q p := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, hr]
  rw [count_double q hq, h1, h2, Finset.card_filter_add_card_filter_not, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, Nat.mul_sub_one]

theorem count_equal_pairs {n : ℕ} (s : Fin n → ℝ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 = s p.2).card =
      ∑ v ∈ Finset.univ.image s, valueCount s v * (valueCount s v - 1) := by
  refine (Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => s p.1) (t := Finset.univ.image s)
    fun p _ => Finset.mem_coe.2 (Finset.mem_image_of_mem s (Finset.mem_univ p.1))).trans
      (Finset.sum_congr rfl fun v _ => ?_)
  have h : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 = s p.2).filter fun p => s p.1 = v) =
      (Finset.univ.filter fun i => s i = v).offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h2.symm.trans h3, h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3, h1.trans h2.symm⟩, h1⟩
  refine (congrArg Finset.card h).trans ?_
  rw [Finset.offDiag_card, valueCount, Nat.mul_sub_one]

theorem count_zero_pairs {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 + s p.2 = 0).card =
      valueCount s 0 * (valueCount s 0 - 1) := by
  have h : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 + s p.2 = 0) =
      (Finset.univ.filter fun i => s i = 0).offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
      add_eq_zero_iff_of_nonneg (hs p.1) (hs p.2)]
    exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
  rw [h, Finset.offDiag_card, valueCount, Nat.mul_sub_one]

theorem count_sums {n : ℕ} (s : Fin n → ℝ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ s p.1 + s p.2 ≠ 0).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 + s p.2 = 0).card = n * (n - 1) :=
  count_split (fun p : Fin n × Fin n => s p.1 + s p.2 ≠ 0) (fun p : Fin n × Fin n => s p.1 + s p.2 = 0)
    (fun i j h h' => h ((add_comm (s i) (s j)).trans h')) fun _ => not_not.symm

theorem count_differences {n : ℕ} (s : Fin n → ℝ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ s p.1 ≠ s p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ s p.1 = s p.2).card = n * (n - 1) :=
  count_split (fun p : Fin n × Fin n => s p.1 ≠ s p.2) (fun p : Fin n × Fin n => s p.1 = s p.2)
    (fun _ _ h h' => h h'.symm) fun _ => not_not.symm

/-- The formula of the paper, `D = n (n - 1) - z (z - 1) - ½ ∑ m (m - 1)`, without subtraction: `z` of the singular
values are zero, and the sum is over the multiplicities `m` of the distinct positive ones. -/
theorem exactCount_formula {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    2 * exactCount s + 2 * (valueCount s 0 * (valueCount s 0 - 1)) +
      ∑ v ∈ (Finset.univ.image s).erase 0, valueCount s v * (valueCount s v - 1) = 2 * (n * (n - 1)) := by
  have h1 := count_sums s
  have h2 := count_differences s
  rw [count_zero_pairs s hs] at h1
  rw [count_equal_pairs s] at h2
  have h3 : ∑ v ∈ (Finset.univ.image s).erase 0, valueCount s v * (valueCount s v - 1) +
      valueCount s 0 * (valueCount s 0 - 1) = ∑ v ∈ Finset.univ.image s, valueCount s v * (valueCount s v - 1) := by
    by_cases h0 : (0 : ℝ) ∈ Finset.univ.image s
    · exact Finset.sum_erase_add _ _ h0
    · have hz : valueCount s 0 = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => h0 ?_)
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
      rw [Finset.erase_eq_of_notMem h0, hz, Nat.zero_mul, Nat.add_zero]
  unfold exactCount
  omega

/-- The exact count is at most `n (n - 1)`. So there are sets of positions with any smaller number of elements. -/
theorem exactCount_le {n : ℕ} (s : Fin n → ℝ) : exactCount s ≤ n * (n - 1) := by
  have h1 := count_sums s
  have h2 := count_differences s
  unfold exactCount
  omega

/-- For orthogonal matrices the exact count is `n (n - 1) / 2`. -/
theorem exactCount_one (n : ℕ) : exactCount (fun _ : Fin n => (1 : ℝ)) = n * (n - 1) / 2 := by
  have h1 : 2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (1 : ℝ) + 1 ≠ 0).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ (1 : ℝ) + 1 = 0).card = n * (n - 1) :=
    count_sums fun _ : Fin n => (1 : ℝ)
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ (1 : ℝ) + 1 = 0).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => by linarith [h.2])
  have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (1 : ℝ) ≠ 1).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => h.2 rfl)
  change (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (1 : ℝ) + 1 ≠ 0).card +
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (1 : ℝ) ≠ 1).card = n * (n - 1) / 2
  rw [h3]
  omega

end OrthogonalCompletion

end
