module

public import OrthogonalCompletion.Impossibility
public import OrthogonalCompletion.ApproximateDefs
public import OrthogonalCompletion.BlockCount
public import OrthogonalCompletion.FastMasks
public import OrthogonalCompletion.FixedMask
public import OrthogonalCompletion.HaarMoments
public import OrthogonalCompletion.MaskAverage

/-!
# Below the approximate count no method comes close to the matrix

This is the statement of Theorem 1(b) of the paper ("Approximate recovery"). Let `X = U S Vᵀ` with independent random
orthogonal matrices `U` and `V`, where the singular values lie in `[0, L]` and their symmetrized distribution converges
to `ν`. Reveal `m` random entries with `m / n ^ 2 → b`. If `b` is smaller than the approximate count of `ν`, then for some
`ε > 0` the probability that a method returns a matrix within `ε` of `X` tends to zero, uniformly over all methods.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Filter

universe u

/-- The error `ε` for a given constant `C` and a given margin `c`. -/
theorem apx_exists_error {w c C : ℝ} (hw : 0 < w) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ w ∧ C * ε ^ c ≤ 1 / 2 := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have h1 : 0 < (1 / (2 * C)) ^ (1 / c) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min (min 1 w) ((1 / (2 * C)) ^ (1 / c)), lt_min (lt_min one_pos hw) h1,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have h2 : min (min 1 w) ((1 / (2 * C)) ^ (1 / c)) ^ c ≤ ((1 / (2 * C)) ^ (1 / c)) ^ c :=
    Real.rpow_le_rpow (lt_min (lt_min one_pos hw) h1).le (min_le_right _ _) hc.le
  have h3 : 0 ≤ 1 / (2 * C) := by positivity
  rw [← Real.rpow_mul h3, one_div_mul_cancel hc.ne', Real.rpow_one] at h2
  calc C * min (min 1 w) ((1 / (2 * C)) ^ (1 / c)) ^ c ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h2 hC0.le
    _ = 1 / 2 := by field_simp

theorem apx_eventually_le (A : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, A / n + (1 / 2) ^ n ≤ η := by
  have h1 : Tendsto (fun n : ℕ => A / (n : ℝ) + (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at h1
  exact (h1.eventually_lt_const hη).mono fun n hn => hn.le

/-- The bound for a fixed set of positions is at most `2 ^ (-n)` if the margin is `c n ^ 2`. -/
theorem apx_power_le {C ε c : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (h : C * ε ^ c ≤ 1 / 2) {n r m : ℕ}
    (hr : c * (n : ℝ) ^ 2 ≤ (r : ℝ) - m) (hmr : m ≤ r) : C ^ n ^ 2 * ε ^ (r - m) ≤ (1 / 2) ^ n := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have h1 : ε ^ (r - m) ≤ (ε ^ c) ^ n ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    rw [Nat.cast_sub hmr]
    push_cast
    exact hr
  have h2 : 0 ≤ ε ^ c := Real.rpow_nonneg hε.le c
  have h3 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  calc C ^ n ^ 2 * ε ^ (r - m) ≤ C ^ n ^ 2 * (ε ^ c) ^ n ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (C * ε ^ c) ^ n ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (1 / 2) ^ n ^ 2 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3

/-- **Theorem 1(b).** For each `n` let `s n` be a list of `n` singular values in `[0, L]`, and let the laws of the signed
singular values converge weakly to a probability measure `ν`. Let `m n / n ^ 2 → b` with `b < d(ν)`. Then there is `ε > 0`
with the following property. For every `η > 0` and all large `n`, every measurable function of the revealed entries and
of an independent random seed is within `ε` of `X = U S Vᵀ` with probability at most `η`. The function may depend on the
singular values, on `n` and on the revealed positions. How large `n` must be does not depend on the function. The case
`m n > n ^ 2` does not occur for large `n`, because `b < d(ν) ≤ 1`. -/
theorem approximate_recovery_impossible (L : ℝ) (s : (n : ℕ) → Fin n → ℝ) (hs : ∀ n i, 0 ≤ s n i)
    (hL : ∀ n i, s n i ≤ L) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : SignedLawTendsto s ν) (m : ℕ → ℕ) (b : ℝ)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 b)) (hb : b < approximateCount ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
        (T : Type u) [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
        (g : (Ω : Finset (Fin n × Fin n)) → (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ),
        (∀ Ω i j, Measurable fun y => g Ω y i j) → approximationProbability (s n) μ τ g (m n) ε ≤ η := by
  classical
  obtain ⟨w, c, hw, hc, hcount⟩ := exists_block_width s hs ν hν m b hm hb
  have hL0 : 0 < max L 1 := lt_max_of_lt_right one_pos
  have hκ : 0 < w ^ 2 * (c / 2) := by positivity
  obtain ⟨B, hB0, hB⟩ := most_masks_see (⌊max L 1 / w⌋₊ + 1) w c hw hc
  obtain ⟨C₁, hC₁0, hC₁⟩ := not_spreadOut_le (⌊max L 1 / w⌋₊ + 1)
  obtain ⟨C, hC1, hC⟩ := exists_fixed_mask_constant hL0 hw hκ
  obtain ⟨ε, hε0, hε1, hεw, hεC⟩ := apx_exists_error hw hc hC1
  refine ⟨ε, hε0, fun η hη => ?_⟩
  filter_upwards [hcount, apx_eventually_le (C₁ + B) hη, eventually_ge_atTop 1] with n hcn hln hn μ _ _ T _ τ _ g hg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlab : ∀ i, blockLabel w (s n) i < ⌊max L 1 / w⌋₊ + 1 := fun i =>
    Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ((hL n i).trans (le_max_left L 1)) hw.le))
  have hmr : m n ≤ fastCount (blockLabel w (s n)) := by
    have h1 : 0 ≤ c * (n : ℝ) ^ 2 := by positivity
    have h2 : (m n : ℝ) ≤ fastCount (blockLabel w (s n)) := by linarith
    exact_mod_cast h2
  -- the sets of positions that do not see the fast directions
  have hunseen := msa_average (μ.prod μ) (Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n)))
    (A := fun Ω => {z | ¬ Sees (w ^ 2 * (c / 2)) (s n) (z.1 : Matrix (Fin n) (Fin n) ℝ)
      (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω})
    (fun Ω => (msa_measurableSet_sees _ (s n) Ω).compl) (msa_measurableSet_spreadOut (blockLabel w (s n)))
    (β := B / n) (by positivity) fun z hz => ⟨_, fun Ω hΩ h => Finset.mem_filter.2 ⟨hΩ, h⟩,
      hB n hn (s n) (hs n) hlab _ _ ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 z.1.2)
        ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 z.2.2) hz (m n) hcn⟩
  have hspread := hC₁ n hn (blockLabel w (s n)) hlab μ
  -- the bound for each set of positions
  have hp : 0 ≤ C ^ n ^ 2 * ε ^ (fastCount (blockLabel w (s n)) - m n) := by positivity
  have hmask : ∀ Ω ∈ Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n)),
      ((μ.prod μ).prod τ).real {z | scaledNorm (g Ω (revealed Ω (svdMatrix (s n) z.1.1 z.1.2), z.2) -
        svdMatrix (s n) z.1.1 z.1.2) ≤ ε} ≤
      (μ.prod μ).real {z | ¬ Sees (w ^ 2 * (c / 2)) (s n) (z.1 : Matrix (Fin n) (Fin n) ℝ)
        (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω} + C ^ n ^ 2 * ε ^ (fastCount (blockLabel w (s n)) - m n) := by
    intro Ω hΩ
    have hcard := (Finset.mem_powersetCard.1 hΩ).2
    refine msa_fixed_mask hn (s n) μ τ hp Ω (fun g' hg' => ?_) (g Ω) (hg Ω)
    have h := hC n hn (s n) (hs n) (fun i => (hL n i).trans (le_max_left L 1)) ε hε0 hεw Ω (by rwa [hcard]) μ g' hg'
    rwa [hcard] at h
  have hsmall := apx_power_le hC1 hε0 hε1 hεC hcn hmr
  unfold approximationProbability
  refine le_trans ?_ hln
  rcases (Nat.cast_nonneg (α := ℝ)
    (Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n))).card).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    positivity
  rw [div_le_iff₀ h0]
  calc _ ≤ ∑ Ω ∈ Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n)),
        ((μ.prod μ).real {z | ¬ Sees (w ^ 2 * (c / 2)) (s n) (z.1 : Matrix (Fin n) (Fin n) ℝ)
          (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω} + C ^ n ^ 2 * ε ^ (fastCount (blockLabel w (s n)) - m n)) :=
        Finset.sum_le_sum hmask
    _ ≤ (C₁ / n + B / n) * ((Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) +
        (1 / 2) ^ n * ((Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) := by
        rw [Finset.sum_add_distrib]
        refine add_le_add (hunseen.trans (mul_le_mul_of_nonneg_right (add_le_add hspread le_rfl) h0.le)) ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hsmall h0.le
    _ = ((C₁ + B) / n + (1 / 2) ^ n) *
        ((Finset.powersetCard (m n) (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) := by ring

end OrthogonalCompletion

end
