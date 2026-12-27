module

public import OrthogonalCompletion.CayleyVolume
public import OrthogonalCompletion.OrbitDefs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fast and slow directions: definitions

Let `X = U S Vᵀ`. If `U` moves with velocity `U K` and `V` with velocity `V K'`, where `K` and `K'` are skew-symmetric, then
`X` moves with velocity `U (K S - S K') Vᵀ`. For `i < j` the direction `K = K'` moves `X` with speed proportional to
`|s i - s j|`, and the direction `K = -K'` with speed proportional to `s i + s j`. The singular values are cut into blocks
of width `w`. A direction is called fast if the blocks of `i` and `j` alone show that its speed is at least `w`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The positions above the diagonal, twice: coordinates for a pair of skew-symmetric matrices. -/
abbrev Coord (n : ℕ) : Type := SkewIndex n ⊕ SkewIndex n

/-- The positions in a pair of matrices. -/
abbrev PairIndex (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- The entries of a pair of matrices. -/
def pairEntry {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) : PairIndex n → ℝ :=
  Sum.elim (fun a => U a.1 a.2) fun a => V a.1 a.2

/-- The matrix of `(K, K') ↦ U (K S - S K') Vᵀ`, where `S` is the diagonal matrix with entries `s`. The rows are the
positions in the result and the columns are the entries of `K` and `K'` above the diagonal. -/
def tangentMatrix {n : ℕ} (s : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin n) (Coord n) ℝ :=
  Matrix.of fun a => Sum.elim
    (fun p => U a.1 p.1.1 * s p.1.2 * V a.2 p.1.2 - U a.1 p.1.2 * s p.1.1 * V a.2 p.1.1)
    fun p => U a.1 p.1.2 * s p.1.2 * V a.2 p.1.1 - U a.1 p.1.1 * s p.1.1 * V a.2 p.1.2

/-- The matrix of `K ↦ U K` on skew-symmetric matrices, in the entries above the diagonal. -/
def frameBlock {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin n) (SkewIndex n) ℝ :=
  Matrix.of fun a p => (if a.2 = p.1.2 then U a.1 p.1.1 else 0) - if a.2 = p.1.1 then U a.1 p.1.2 else 0

/-- The matrix of `(K, K') ↦ (U K, V K')`. -/
def frameMatrix {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (PairIndex n) (Coord n) ℝ :=
  Matrix.fromBlocks (frameBlock U) 0 0 (frameBlock V)

/-- The square matrix with the rows of `M` and the rows `f j` of `W`, in the order given by `e`. -/
def stackRows {R κ D : Type*} {l : ℕ} (e : D ≃ R ⊕ Fin l) (M : Matrix R D ℝ) (W : Matrix κ D ℝ) (f : Fin l → κ) :
    Matrix D D ℝ :=
  Matrix.of fun d => Sum.elim (fun r => M r) (fun j => W (f j)) (e d)

/-- The number of the block of width `w` that contains `s i`. -/
noncomputable def blockLabel {n : ℕ} (w : ℝ) (s : Fin n → ℝ) (i : Fin n) : ℕ := ⌊s i / w⌋₊

/-- Two blocks are far if they are different and not adjacent. -/
def Far (a b : ℕ) : Prop := a + 2 ≤ b ∨ b + 2 ≤ a

instance : DecidableRel Far := fun a b => inferInstanceAs (Decidable (a + 2 ≤ b ∨ b + 2 ≤ a))

/-- The number of fast directions for the block numbers `t`. -/
def fastCount {n : ℕ} (t : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun p : SkewIndex n => Far (t p.1.1) (t p.1.2)).card +
    (Finset.univ.filter fun p : SkewIndex n => 1 ≤ t p.1.1 + t p.1.2).card

/-- The orthogonal projection on the span of the velocities `U Z Vᵀ` in the fast directions: `Z` runs over the
matrices `E i j + E j i` with far blocks and `E i j - E j i` with blocks that are not both the first. -/
noncomputable def fastProjection {n : ℕ} (t : Fin n → ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun a b => ∑ i, ∑ j, U a.1 i * V a.2 j *
    ((if Far (t i) (t j) then (1 / 2 : ℝ) else 0) * (U b.1 i * V b.2 j + U b.1 j * V b.2 i) +
      (if 1 ≤ t i + t j then (1 / 2 : ℝ) else 0) * (U b.1 i * V b.2 j - U b.1 j * V b.2 i))

/-- Every block of columns of `U`, and of `V`, is spread evenly over the rows, and the blocks of `U` and `V` are nearly
orthogonal to each other. The error is at most `n ^ (-2/5)`. -/
def SpreadOut {n : ℕ} (t : Fin n → ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : ℕ) (a b : Fin n),
    |(∑ i ∈ Finset.univ.filter fun i => t i = k, U a i * U b i) -
        (if a = b then ((Finset.univ.filter fun i => t i = k).card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
    |(∑ i ∈ Finset.univ.filter fun i => t i = k, V a i * V b i) -
        (if a = b then ((Finset.univ.filter fun i => t i = k).card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
    |∑ i ∈ Finset.univ.filter fun i => t i = k, U a i * V b i| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ)

/-- The Gram matrix of the rows of `tangentMatrix s U V` at the positions in `Ω`. -/
def sampleGram {n : ℕ} (s : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) (Ω : Finset (Fin n × Fin n)) : Matrix Ω Ω ℝ :=
  (tangentMatrix s U V).submatrix (Subtype.val : Ω → Fin n × Fin n) id *
    ((tangentMatrix s U V).submatrix (Subtype.val : Ω → Fin n × Fin n) id).transpose

/-- The entries at the positions in `Ω` react to small motions of `U` and `V`: the Gram determinant is at least
`κ ^ |Ω|`. -/
def Sees {n : ℕ} (κ : ℝ) (s : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) (Ω : Finset (Fin n × Fin n)) : Prop :=
  κ ^ Ω.card ≤ (sampleGram s U V Ω).det

/-- The pair `(U c(a), V c(b))`, where `c` is the Cayley transform and `x = (a, b)`. -/
noncomputable def pairTranslate {n : ℕ} (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Coord n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ :=
  (z.1 * cayley n fun p => x (Sum.inl p), z.2 * cayley n fun p => x (Sum.inr p))

/-- The skew-symmetric matrix with entries `a` above the diagonal does not increase the length of a vector. -/
def Contracts {n : ℕ} (a : SkewIndex n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, (cvl_K n a).mulVec v ⬝ᵥ (cvl_K n a).mulVec v ≤ v ⬝ᵥ v

end OrthogonalCompletion

end
