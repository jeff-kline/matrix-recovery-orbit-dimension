module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Volume and maps with few preimages

If a map takes each value at most `M` times on a set, not counting points where its derivative is singular, then the
integral of the absolute value of its Jacobian over the set is at most `M` times the volume of the image.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The change of variables inequality for a map with at most `M` regular preimages of each point. -/
theorem lintegral_abs_det_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} (hf : ContDiff ℝ 1 f)
    {s : Set E} (hs : MeasurableSet s) (M : ℕ)
    (hM : ∀ y, {x | x ∈ s ∧ f x = y ∧ (fderiv ℝ f x).det ≠ 0}.encard ≤ M) :
    ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ ≤ M * μ (f '' s) := by
  sorry

end OrthogonalCompletion

end
