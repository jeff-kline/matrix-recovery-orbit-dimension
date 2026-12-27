module

public import OrthogonalCompletion.CosineMatrix
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Coloring the columns of two flat matrices

The columns of two matrices with small entries are colored in such a way that every color sees the same share of
each row, and different rows are almost orthogonal within each color. A random coloring has this property.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The matrices `u` and `v` have orthonormal columns with a common index set, and `u` is square. The coloring `f` of
the columns with `K` colors is balanced up to `η`: within one color the rows of `u` have inner products close to those
of all of `u`, divided by `K`, the same holds for `v`, and rows of `u` are almost orthogonal to rows of `v`. -/
structure ColoredFrame {n q K : ℕ} (η : ℝ) (u : Matrix (Fin q) (Fin q) ℝ) (v : Matrix (Fin n) (Fin q) ℝ)
    (f : Fin q → Fin K) : Prop where
  u_rows : u * u.transpose = 1
  u_cols : u.transpose * u = 1
  v_cols : v.transpose * v = 1
  size : ∀ c, |((Finset.univ.filter fun j => f j = c).card : ℝ) - n / K| ≤ n * η
  uu : ∀ c a a',
    |(∑ j ∈ Finset.univ.filter (fun j => f j = c), u a j * u a' j) - (if a = a' then 1 / (K : ℝ) else 0)| ≤ η
  vv : ∀ c b b',
    |(∑ j ∈ Finset.univ.filter (fun j => f j = c), v b j * v b' j) - (if b = b' then 1 / (K : ℝ) else 0)| ≤ η
  uv : ∀ c a b, |∑ j ∈ Finset.univ.filter (fun j => f j = c), u a j * v b j| ≤ η

/-- For every number of colors there are such matrices with `n - 2` columns, for all large `n`. -/
theorem exists_coloredFrame (K : ℕ) (hK : 0 < K) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (v : Matrix (Fin n) (Fin (n - 2)) ℝ) (f : Fin (n - 2) → Fin K),
      ColoredFrame ((n : ℝ) ^ (-(2 / 5) : ℝ)) u v f := by
  sorry

end OrthogonalCompletion

end
