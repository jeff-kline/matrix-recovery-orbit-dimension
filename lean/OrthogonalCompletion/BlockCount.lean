module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.ApproximateDefs
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The number of fast directions in the limit

If `b` is smaller than the approximate count of the limit law, then for blocks of small width the number of fast directions
exceeds `b n ^ 2` by a positive multiple of `n ^ 2`, for all large `n`.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Filter

theorem exists_block_width (s : (n : ℕ) → Fin n → ℝ) (hs : ∀ n i, 0 ≤ s n i) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : SignedLawTendsto s ν) (m : ℕ → ℕ) (b : ℝ)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 b)) (hb : b < approximateCount ν) :
    ∃ w c : ℝ, 0 < w ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (fastCount (blockLabel w (s n)) : ℝ) - m n := by
  sorry

end OrthogonalCompletion

end
