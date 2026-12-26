module

public import SuccessivePivots

/-!
# Lemma 9 for sets

Lemma 9 is about ordered choices of coordinates. Every set of `k` coordinates has the same number `k!` of
orders, so the positive definiteness in its conclusion holds for a uniformly random set as well.
-/

@[expose] public section

namespace OrthogonalCompletion

open scoped Classical in
/-- Each set of `k` elements is the range of `k!` ordered choices. -/
theorem card_sets_mul_factorial_le {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (bad : Finset α → Prop) :
    ((Finset.powersetCard k (Finset.univ : Finset α)).filter bad).card * k.factorial ≤
      (Finset.univ.filter fun e : Fin k ↪ α => bad (Finset.univ.map e)).card := by
  have hmaps : Set.MapsTo (fun e : Fin k ↪ α => Finset.univ.map e)
      ((Finset.univ.filter fun e : Fin k ↪ α => bad (Finset.univ.map e) : Finset (Fin k ↪ α)) : Set (Fin k ↪ α))
      ((Finset.powersetCard k (Finset.univ : Finset α)).filter bad : Finset (Finset α)) := by
    intro e he
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, he'⟩)
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun S hS => ?_
  obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
  have hcard : S.card = k := (Finset.mem_powersetCard.1 hS1).2
  obtain ⟨e, he⟩ : ∃ e : Fin k ↪ α, Finset.univ.map e = S := by
    refine ⟨(Finset.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    ext a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ((Finset.equivFinOfCardEq hcard).symm i).2
    · intro ha
      refine ⟨Finset.equivFinOfCardEq hcard ⟨a, ha⟩, Finset.mem_univ _, ?_⟩
      change (((Finset.equivFinOfCardEq hcard).symm (Finset.equivFinOfCardEq hcard ⟨a, ha⟩) : S) : α) = a
      rw [Equiv.symm_apply_apply]
  have hperm : ∀ σ : Equiv.Perm (Fin k), Finset.univ.map (σ.toEmbedding.trans e) = S := fun σ => by
    rw [← Finset.map_map, Finset.map_univ_equiv, he]
  calc k.factorial = (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ ≤ _ := by
        refine Finset.card_le_card_of_injOn (fun σ => σ.toEmbedding.trans e) (fun σ _ => ?_) fun σ _ τ _ h => ?_
        · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hperm σ⟩)
          rw [hperm σ]
          exact hS2
        · exact Equiv.ext fun i => e.injective (DFunLike.congr_fun h i)

/-- If the compression of `P` along an ordered choice is positive definite, so is the compression to its range. -/
theorem posDef_range {α : Type} [DecidableEq α] {k : ℕ} (P : Matrix α α ℝ) (e : Fin k ↪ α)
    (h : (P.submatrix e e).PosDef) :
    (P.submatrix (Subtype.val : (Finset.univ.map e : Finset α) → α) Subtype.val).PosDef := by
  have hex : ∀ s : (Finset.univ.map e : Finset α), ∃ a, e a = s.1 := fun s => by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 s.2
    exact ⟨a, ha⟩
  choose g hg using hex
  have hinj : Function.Injective g := fun s t hst => Subtype.ext (by rw [← hg s, ← hg t, hst])
  have h2 := h.submatrix hinj
  have h3 : (P.submatrix e e).submatrix g g =
      P.submatrix (Subtype.val : (Finset.univ.map e : Finset α) → α) Subtype.val := by
    ext s t
    simp only [Matrix.submatrix_apply, hg]
  rwa [h3] at h2

open scoped Classical in
/-- Under the hypotheses of Lemma 9, stated for any finite index type, the sets of `k` coordinates to which the
compression of `P` is not positive definite are at most a fraction `B N ^ (-11/5)` of all. -/
theorem card_not_posDef_le (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r k : ℕ) (P : Matrix ι ι ℝ),
      P.IsSymm → IsIdempotentElem P → P.rank = r →
      (∀ i j, |P i j - (if i = j then (r : ℝ) / (Fintype.card ι : ℝ) else 0)| ≤
        C * (Fintype.card ι : ℝ) ^ (-(1 / 5) : ℝ)) →
      c * (Fintype.card ι : ℝ) ≤ (r : ℝ) - k →
      (((Finset.powersetCard k (Finset.univ : Finset ι)).filter fun S : Finset ι =>
          ¬ (P.submatrix (Subtype.val : S → ι) Subtype.val).PosDef).card : ℝ) ≤
        B * (Fintype.card ι : ℝ) ^ (-(11 / 5) : ℝ) * ((Fintype.card ι).choose k : ℝ) := by
  obtain ⟨B, hB⟩ := SuccessivePivots.successive_pivots C c hc
  refine ⟨max B 0, le_max_right _ _, fun ι _ _ r k P hs hi hr hent hk => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card ι = N := ⟨_, rfl⟩
  have hrN : r ≤ N := by
    have h := P.rank_le_card_width
    rwa [hr, hN] at h
  rw [hN] at hent hk ⊢
  have hkN : k ≤ N := by
    have h1 : (r : ℝ) ≤ N := by exact_mod_cast hrN
    have h2 : 0 ≤ c * (N : ℝ) := by positivity
    have h3 : (k : ℝ) ≤ N := by linarith
    exact_mod_cast h3
  -- transport to `Fin N`
  obtain ⟨φ, -⟩ : ∃ φ : Fin N ≃ ι, φ = φ := ⟨(Fintype.equivFinOfCardEq hN).symm, rfl⟩
  have hQi : IsIdempotentElem (P.submatrix φ φ) := by
    change P.submatrix φ φ * P.submatrix φ φ = P.submatrix φ φ
    rw [Matrix.submatrix_mul_equiv, hi.eq]
  have hQr : (P.submatrix φ φ).rank = r := by rw [Matrix.rank_submatrix, hr]
  have hQe : ∀ i j, |P.submatrix φ φ i j - (if i = j then (r : ℝ) / N else 0)| ≤
      C * (N : ℝ) ^ (-(1 / 5) : ℝ) := fun i j => by
    have h := hent (φ i) (φ j)
    simp only [φ.injective.eq_iff] at h
    exact h
  have hfail := hB N r k (P.submatrix φ φ) (hs.submatrix φ) hQi hQr hQe hk
  have hemb : (Fintype.card (Fin k ↪ Fin N) : ℝ) = (k.factorial : ℝ) * (N.choose k : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hcho : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  unfold SuccessivePivots.failureProbability at hfail
  rw [div_le_iff₀ (by rw [hemb]; positivity), hemb] at hfail
  -- count ordered choices instead of sets
  have h1 := card_sets_mul_factorial_le (α := ι) k fun S =>
    ¬ (P.submatrix (Subtype.val : S → ι) Subtype.val).PosDef
  have h2 : (Finset.univ.filter fun e : Fin k ↪ ι => ¬ (P.submatrix
        (Subtype.val : (Finset.univ.map e : Finset ι) → ι) Subtype.val).PosDef).card ≤
      (Finset.univ.filter fun e : Fin k ↪ Fin N =>
        ¬ SuccessivePivots.PivotsBounded (P.submatrix φ φ) c e).card := by
    refine Finset.card_le_card_of_injOn (fun e => e.trans φ.symm.toEmbedding) (fun e he => ?_) fun e _ f _ h => ?_
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hgood => ?_⟩)
      refine (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2 (posDef_range P e ?_)
      have h3 := hgood.2.2
      have h4 : (P.submatrix φ φ).submatrix (e.trans φ.symm.toEmbedding) (e.trans φ.symm.toEmbedding) =
          P.submatrix e e := by
        ext i j
        simp
      rwa [h4] at h3
    · exact DFunLike.ext _ _ fun i => φ.symm.injective (DFunLike.congr_fun h i)
  have h5 := (Nat.cast_le (α := ℝ)).2 (h1.trans h2)
  rw [Nat.cast_mul] at h5
  have hx : (0 : ℝ) ≤ (N : ℝ) ^ (-(11 / 5) : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hfac
  calc _ ≤ B * (N : ℝ) ^ (-(11 / 5) : ℝ) * ((k.factorial : ℝ) * (N.choose k : ℝ)) := h5.trans hfail
    _ ≤ max B 0 * (N : ℝ) ^ (-(11 / 5) : ℝ) * ((k.factorial : ℝ) * (N.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) (by positivity)
    _ = _ := by ring

end OrthogonalCompletion

end
