module

public import SuccessivePivots.ProcessDefs

/-!
# Successive pivots: the remaining matrix is a projection
-/

@[expose] public section

namespace SuccessivePivots

variable {N r t : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}

/-- While `Good` holds at time `t`, every remaining diagonal error at time `t` is below `γ`. -/
theorem minors_good_active {e : Fin t → Fin N} (hg : Good P r γ t e) :
    ∀ i ∈ active e, |resid P t e i i - center N r t| < γ := by
  cases t with
  | zero => exact hg
  | succ t => exact hg.2

/-- While all diagonal errors stay below `γ` and the mean is at least `2 γ`, every pivot exceeds `γ`. -/
theorem lt_pivot {e : Fin (t + 1) → Fin N} (he : Function.Injective e) (hcen : 2 * γ ≤ center N r t)
    (hg : Good P r γ t (e ∘ Fin.castSucc)) :
    γ < resid P t (e ∘ Fin.castSucc) (e (Fin.last t)) (e (Fin.last t)) := by
  have hmem : e (Fin.last t) ∈ active (e ∘ Fin.castSucc) := by
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    obtain ⟨s, _, hs⟩ := Finset.mem_image.1 h
    exact (Fin.castSucc_lt_last s).ne (he hs)
  have h := (abs_lt.1 (minors_good_active hg _ hmem)).1
  linarith

/-- The remaining matrix is symmetric and idempotent, and its rows at deleted coordinates are zero. -/
theorem resid_spec (hs : P.IsSymm) (hi : IsIdempotentElem P) (hγ : 0 < γ) {e : Fin t → Fin N}
    (he : Function.Injective e) (hcen : ∀ s < t, 2 * γ ≤ center N r s) (hg : Good P r γ t e) :
    (resid P t e).IsSymm ∧ IsIdempotentElem (resid P t e) ∧ ∀ i ∉ active e, ∀ h, resid P t e i h = 0 := by
  induction t with
  | zero =>
    refine ⟨hs, hi, fun i hn => ?_⟩
    exact absurd (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, by simp⟩) hn
  | succ t ih =>
    have he' : Function.Injective (e ∘ Fin.castSucc) := he.comp (Fin.castSucc_injective t)
    obtain ⟨hs', hi', hz⟩ := ih he' (fun s hst => hcen s (by omega)) hg.1
    have hpiv := lt_pivot he (hcen t (by omega)) hg.1
    have hne : resid P t (e ∘ Fin.castSucc) (e (Fin.last t)) (e (Fin.last t)) ≠ 0 := (hγ.trans hpiv).ne'
    refine ⟨elim_isSymm hs' _, elim_isIdempotentElem hs' hi' hne, fun i hn h => ?_⟩
    show elim (resid P t (e ∘ Fin.castSucc)) (e (Fin.last t)) i h = 0
    by_cases hil : i = e (Fin.last t)
    · rw [hil]
      exact elim_row_self hne h
    · refine elim_row_of_zero (hz i fun hmem => ?_) _ _
      have himg : i ∈ Finset.univ.image e := by
        by_contra hc
        exact hn (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hc⟩)
      obtain ⟨s, _, hse⟩ := Finset.mem_image.1 himg
      have hsl : s ≠ Fin.last t := fun h' => hil (by rw [← hse, h'])
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.2 hsl
      exact (Finset.mem_sdiff.1 hmem).2 (Finset.mem_image.2 ⟨s', Finset.mem_univ _, hse⟩)

end SuccessivePivots

end
