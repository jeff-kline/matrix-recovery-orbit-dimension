module

public import SuccessivePivots.Defs

/-!
# Successive pivots: ordered choices without replacement

A sum over ordered choices of `t + 1` distinct elements splits into the choice of the first `t` and then the
choice of the last one outside them.
-/

@[expose] public section

namespace SuccessivePivots

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_embedding_succ (t : ℕ) (f : (Fin (t + 1) → α) → ℝ) :
    ∑ e : Fin (t + 1) ↪ α, f e =
      ∑ e : Fin t ↪ α, ∑ l ∈ Finset.univ \ Finset.univ.image e, f (Fin.snoc (α := fun _ => α) e l) := by
  rw [Finset.sum_sigma' Finset.univ (fun e : Fin t ↪ α => Finset.univ \ Finset.univ.image e)
    (fun e l => f (Fin.snoc (α := fun _ => α) e l))]
  symm
  refine Finset.sum_bij (fun p hp => Fin.Embedding.snoc p.1 (a := p.2)
    (by simpa using (Finset.mem_sigma.1 hp).2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨e₁, l₁⟩ h₁ ⟨e₂, l₂⟩ h₂ h
    have he : e₁ = e₂ := by
      ext i
      have hi := DFunLike.congr_fun h i.castSucc
      rwa [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc] at hi
    have hl : l₁ = l₂ := by
      have hi := DFunLike.congr_fun h (Fin.last t)
      rwa [Fin.Embedding.snoc_last, Fin.Embedding.snoc_last] at hi
    subst he hl
    rfl
  · intro g _
    have hlast : g (Fin.last t) ∉ Set.range (Fin.Embedding.init g) := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (g.injective hi)
    refine ⟨⟨Fin.Embedding.init g, g (Fin.last t)⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simpa using hlast⟩
    · apply DFunLike.coe_injective
      exact Fin.snoc_init_self (α := fun _ => α) g

/-- The number of elements not used by an ordered choice of `t` elements. -/
theorem card_compl_image {t : ℕ} (e : Fin t ↪ α) :
    (Finset.univ \ Finset.univ.image e).card = Fintype.card α - t := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ e.injective,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq α] in
/-- The number of ordered choices of `t + 1` elements from the number of ordered choices of `t`. -/
theorem card_embedding_succ (t : ℕ) :
    Fintype.card (Fin (t + 1) ↪ α) = Fintype.card (Fin t ↪ α) * (Fintype.card α - t) := by
  rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_succ, mul_comm]

end SuccessivePivots

end
