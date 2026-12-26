module

public import SuccessivePivots.ProcessDefs

/-!
# Successive pivots: the remaining matrix is a projection
-/

@[expose] public section

namespace SuccessivePivots

variable {N r t : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}

/-- While all diagonal errors stay below `γ` and the mean is at least `2 γ`, every pivot exceeds `γ`. -/
theorem lt_pivot {e : Fin (t + 1) → Fin N} (he : Function.Injective e) (hcen : 2 * γ ≤ center N r t)
    (hg : Good P r γ t (e ∘ Fin.castSucc)) :
    γ < resid P t (e ∘ Fin.castSucc) (e (Fin.last t)) (e (Fin.last t)) := by
  sorry

/-- The remaining matrix is symmetric and idempotent, and its rows at deleted coordinates are zero. -/
theorem resid_spec (hs : P.IsSymm) (hi : IsIdempotentElem P) (hγ : 0 < γ) {e : Fin t → Fin N}
    (he : Function.Injective e) (hcen : ∀ s < t, 2 * γ ≤ center N r s) (hg : Good P r γ t e) :
    (resid P t e).IsSymm ∧ IsIdempotentElem (resid P t e) ∧ ∀ i ∉ active e, ∀ h, resid P t e i h = 0 := by
  sorry

end SuccessivePivots

end
