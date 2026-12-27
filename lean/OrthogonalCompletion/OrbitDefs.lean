module

public import OrthogonalCompletion.RandomOrthogonal

/-!
# Matrices with prescribed singular values: definitions

These definitions are for Theorem 3 of the paper ("Exact recovery"). The random matrix is `X = U S Vᵀ`, where `S` is a
fixed diagonal matrix and `U`, `V` are independent random orthogonal matrices. Part (a) is in `Impossibility.lean`, and
the statement of part (b) is in `Spectrum.lean`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The matrix `X = U S Vᵀ`, where `S` is the diagonal matrix with entries `s`. -/
def svdMatrix {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s * (V : Matrix (Fin n) (Fin n) ℝ).transpose

/-- The entries of `X` at the positions in `Ω`. -/
def revealed {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Ω → ℝ :=
  fun a => X a.1.1 a.1.2

/-- The exact count `D` of the paper: the number of nonzero speeds in the list that consists of `(s i + s j) / √2`
and `|s i - s j| / √2` for `i < j`. -/
noncomputable def exactCount {n : ℕ} (s : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ s p.1 + s p.2 ≠ 0).card +
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ s p.1 ≠ s p.2).card

/-- The entries of a matrix, listed by position. -/
def entriesMap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun X a := X a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derivative at the identity of `(U, V) ↦ U X Vᵀ`, where the skew-symmetric directions are written as `A - Aᵀ`
and `B - Bᵀ`. Its range is the tangent space at `X` of the set of matrices with the singular values of `X`. -/
def tangentMap {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun p := (p.1 - p.1.transpose) * X - X * (p.2 - p.2.transpose)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.transpose_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.transpose_smul, ← smul_sub, Matrix.smul_mul, Matrix.mul_smul,
      RingHom.id_apply]

/-- The rank of the revealed entries on the tangent space at `X`. -/
noncomputable def revealedRank {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (((LinearMap.range (tangentMap X)).map (entriesMap n)).map
    (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → Fin n × Fin n)))

/-- The entries of `c(p₁) X c(p₂)ᵀ`, for a map `c` into the orthogonal group. -/
def orbitPath {n : ℕ} (c : (Fin n × Fin n → ℝ) → Matrix.orthogonalGroup (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) : Fin n × Fin n → ℝ :=
  entriesMap n ((c p.1 : Matrix (Fin n) (Fin n) ℝ) * X * (c p.2 : Matrix (Fin n) (Fin n) ℝ).transpose)

end OrthogonalCompletion

end
