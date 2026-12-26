module

public import SuccessivePivots.Elimination

/-!
# Successive pivots: the deletion process

Coordinates are deleted one at a time. These definitions describe the matrix that remains, the coordinates still
present, the mean of the diagonal, and the sum of powers that the proof follows.
-/

@[expose] public section

namespace SuccessivePivots

variable {N : ℕ}

/-- The sum of the 16th powers of the diagonal errors `Q i i - a` over the set `S`. -/
noncomputable def diagErr (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ) : ℝ :=
  ∑ i ∈ S, (Q i i - a) ^ 16

/-- The sum of the 18th powers of the entries off the diagonal. -/
noncomputable def offErr (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i, ∑ h, if i = h then 0 else Q i h ^ 18

/-- The quantity followed by the proof: `H = Y + Z` in the paper. -/
noncomputable def potential (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ) : ℝ :=
  diagErr Q S a + offErr Q

/-- The matrix that remains after the coordinates `e 0, e 1, …` are deleted in this order. The rows and columns
of deleted coordinates are kept and are zero. -/
noncomputable def resid (P : Matrix (Fin N) (Fin N) ℝ) : (t : ℕ) → (Fin t → Fin N) → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => P
  | t + 1, e => elim (resid P t (e ∘ Fin.castSucc)) (e (Fin.last t))

/-- The coordinates not yet deleted. -/
def active {t : ℕ} (e : Fin t → Fin N) : Finset (Fin N) := Finset.univ \ Finset.univ.image e

/-- The ratio of rank to order after `t` deletions, for a projection of order `N` and rank `r`. -/
noncomputable def center (N r t : ℕ) : ℝ := ((r : ℝ) - t) / ((N : ℝ) - t)

/-- Every diagonal error has stayed below `γ` at all times up to and including `t`. -/
def Good (P : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (γ : ℝ) : (t : ℕ) → (Fin t → Fin N) → Prop
  | 0, e => ∀ i ∈ active e, |resid P 0 e i i - center N r 0| < γ
  | t + 1, e => Good P r γ t (e ∘ Fin.castSucc) ∧
      ∀ i ∈ active e, |resid P (t + 1) e i i - center N r (t + 1)| < γ

end SuccessivePivots

end
