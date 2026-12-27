module

public import OrthogonalCompletion.Averaging
public import OrthogonalCompletion.HaarProduct
public import OrthogonalCompletion.Impossibility
public import OrthogonalCompletion.PlaneRotation

/-!
# Rotating two rows and two columns

Let `X = U S Vᵀ`, and let `Y` be a matrix of the same form with the same revealed entries. Rotate two rows and two
columns of `X`. If three corners of the rectangle in these rows and columns are revealed, then the entry of `Y` at the
fourth corner is, up to sign, the entry of `X` there or at the opposite corner.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- A property of a set `B` of matrices. First, two matrices in `B` with the same revealed entries outside the rows `i`
and `j` agree outside these rows. Second, if three matrices in `B` agree outside these rows, then a linear relation
between their rows `i` holds as soon as it holds at the revealed positions. -/
def RowGood {n : ℕ} (Ω : Finset (Fin n × Fin n)) (i j : Fin n) (B : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  (∀ Y ∈ B, ∀ Y' ∈ B, (∀ a ∈ Ω, a.1 ≠ i → a.1 ≠ j → Y a.1 a.2 = Y' a.1 a.2) →
    ∀ a b, a ≠ i → a ≠ j → Y a b = Y' a b) ∧
  ∀ Y₁ ∈ B, ∀ Y₂ ∈ B, ∀ Y₃ ∈ B, (∀ a b, a ≠ i → a ≠ j → Y₁ a b = Y₂ a b) →
    (∀ a b, a ≠ i → a ≠ j → Y₁ a b = Y₃ a b) → ∀ α β : ℝ,
      (∀ b, (i, b) ∈ Ω → Y₃ i b = α * Y₁ i b + β * Y₂ i b) → ∀ b, Y₃ i b = α * Y₁ i b + β * Y₂ i b

/-- A measurable set of positive area contains the nine points of a grid. -/
theorem exists_grid {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (h0 : (volume : Measure (ℝ × ℝ)) E ≠ 0) :
    ∃ x y : Fin 3 → ℝ, Function.Injective x ∧ Function.Injective y ∧ ∀ p q, (x p, y q) ∈ E := by
  sorry

/-- Suppose that the entries of `X` at the corners `(i, l)`, `(j, k)` and `(j, l)` are revealed, that every pair `(U, V)`
in `R` has a neighborhood in which the matrices are good for the rows `i`, `j`, and their transposes for the columns
`k`, `l`, and that almost every `X` has alternatives in `R` only. Then for almost every `X` the entry `(i, k)` of every
alternative is, up to sign, the entry of `X` at `(i, k)` or at `(j, l)`. -/
theorem entry_choice {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i) (hkl : l ≠ k)
    (h₁ : (i, l) ∈ Ω) (h₂ : (j, k) ∈ Ω) (h₃ : (j, l) ∈ Ω)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (R : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ))
    (hR : ∀ z₀ ∈ R, ∃ B ∈ 𝓝 z₀, RowGood Ω i j ((fun z => svdMatrix s z.1 z.2) '' B) ∧
      RowGood (Ω.image Prod.swap) k l ((fun z => (svdMatrix s z.1 z.2).transpose) '' B))
    (hae : ∀ᵐ z ∂(μ.prod μ), ∀ z' : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) → z' ∈ R) :
    ∀ᵐ z ∂(μ.prod μ), ∀ z' : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
        svdMatrix s z'.1 z'.2 i k ^ 2 = svdMatrix s z.1 z.2 i k ^ 2 ∨
        svdMatrix s z'.1 z'.2 i k ^ 2 = svdMatrix s z.1 z.2 j l ^ 2 := by
  sorry

end OrthogonalCompletion

end
