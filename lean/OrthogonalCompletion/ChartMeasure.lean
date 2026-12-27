module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.Impossibility
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Volumes for the approximate converse

Haar measure on pairs in the coordinates of the Cayley transform, the volume of a ball, the volume of a set with small
fibres, and the measurability of the set that is estimated in `FixedMask.lean`.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory
open scoped ENNReal

/-- Haar measure on pairs of orthogonal matrices against volume, in the coordinates of the Cayley transform around `z`. -/
theorem haar_prod_image_le {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    {F : Set (Coord n → ℝ)} (hF : MeasurableSet F) :
    (μ.prod μ) (pairTranslate z '' F) ≤
      ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (Coord n)) * volume F := by
  sorry

/-- The volume of a ball of radius `ρ` is at most `e ^ (π N) (ρ / √N) ^ d`, for every `N > 0`. -/
theorem volume_ball_le {ι : Type*} [Fintype ι] (c : ι → ℝ) {ρ N : ℝ} (hρ : 0 < ρ) (hN : 0 < N) :
    volume {y : ι → ℝ | ∑ i, (y i - c i) ^ 2 ≤ ρ ^ 2} ≤
      ENNReal.ofReal (Real.exp (Real.pi * N) * (ρ / √N) ^ Fintype.card ι) := by
  sorry

/-- The volume of a set whose first coordinates lie in `B` and whose fibres have volume at most `S`. -/
theorem volume_le_of_fibres {D R : Type*} [Fintype D] [Fintype R] {l : ℕ} (e : D ≃ R ⊕ Fin l) {Z : Set (D → ℝ)}
    (hZ : MeasurableSet Z) {B : Set (R → ℝ)} (hB : ∀ y ∈ Z, (fun r => y (e.symm (Sum.inl r))) ∈ B) (S : ℝ≥0∞)
    (hS : ∀ y : R → ℝ, volume {v : Fin l → ℝ | (fun d => Sum.elim y v (e d)) ∈ Z} ≤ S) : volume Z ≤ volume B * S := by
  sorry

/-- The observations `y` for which some pair `(U, V)` has the given extra entries and a product close to `g y`. -/
theorem measurableSet_nearby {n l : ℕ} (s : Fin n → ℝ) {Ω : Finset (Fin n × Fin n)} (e : Coord n ≃ Ω ⊕ Fin l)
    (f : Fin l → PairIndex n) (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) (r : ℝ) :
    MeasurableSet {y : Coord n → ℝ | ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ j, y (e.symm (Sum.inr j)) =
        pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (f j)) ∧
      ∑ i, ∑ j, (svdMatrix s U V i j - g (fun a => y (e.symm (Sum.inl a))) i j) ^ 2 ≤ r} := by
  sorry

end OrthogonalCompletion

end
