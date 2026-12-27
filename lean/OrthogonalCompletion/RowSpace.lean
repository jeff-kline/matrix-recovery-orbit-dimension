module

public import OrthogonalCompletion.RowRigid
public import OrthogonalCompletion.TwoRotations
public import OrthogonalCompletion.OrbitLocal
public import OrthogonalCompletion.RowPlane

/-!
# Where a deleted row can lie

This is the form of the lemma "Where a deleted row can lie" that the proof of Theorem 3(b) uses. Delete two rows of
`X = U S Vᵀ`. Almost surely both deleted rows lie in a subspace that depends only on the remaining rows. Its
dimension is at most `rowDim s`, and a row in it is determined by any `rowDim s` of its entries.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Matrix

/-- The dimension of the subspace that contains a deleted row: two for every nonzero number that occurs in `s` at least
twice, one for every number that occurs once, and nothing for zero if it occurs at least twice. -/
noncomputable def rowDim {n : ℕ} (s : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
    (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2).card

/-- Near `z₀` the matrices `U S Vᵀ` are good for the rows `i` and `j`. -/
def LocallyRowGood {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j : Fin n)
    (z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  ∃ B ∈ 𝓝 z₀, RowGood Ω i j ((fun z => svdMatrix s z.1 z.2) '' B)

/-- If the revealed entries outside the rows `i` and `j` are rigid, and row `i` has at least `rowDim s` revealed
entries, then almost every matrix has a neighborhood in which the matrices are good for these rows. -/
theorem ae_locallyRowGood {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (Ω : Finset (Fin n × Fin n)) {i j : Fin n}
    (hij : i ≠ j) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hrig : ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2))
    (hrow : rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω).card) :
    ∀ᵐ z ∂(μ.prod μ), LocallyRowGood s Ω i j z := by
  have _ := hs
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω', Ω' = Ω.filter fun a => a.1 ≠ i ∧ a.1 ≠ j := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Finset.univ.filter fun a : Fin n × Fin n => a.1 ≠ i ∧ a.1 ≠ j := ⟨_, rfl⟩
  have hΩm : ∀ a, a ∈ Ω' ↔ a ∈ Ω ∧ a.1 ≠ i ∧ a.1 ≠ j := fun a => by rw [hΩ', Finset.mem_filter]
  have hΛm : ∀ a, a ∈ Λ ↔ a.1 ≠ i ∧ a.1 ≠ j := fun a => by
    rw [hΛ, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hsub : Ω' ⊆ Λ := fun a ha => (hΛm a).2 ((hΩm a).1 ha).2
  obtain ⟨r, hmax, hae⟩ := exists_generic_rank s Λ μ
  have hG := spc_ae_G s Ω hij μ hrow
  filter_upwards [hrig, hae, hG] with z₀ h1 h2 h3
  have hr : revealedRank Ω' (svdMatrix s z₀.1 z₀.2) = r := by
    have h := (rig_iff_rank Ω i j _).1 h1
    rw [← hΩ', ← hΛ] at h
    rw [h]
    exact h2
  obtain ⟨B₁, hB₁, L, _, hL⟩ := orbit_local_bound s Ω' Λ hsub r z₀ hr hmax
  refine ⟨B₁ ∩ spc_G s Ω i j, Filter.inter_mem hB₁ ((spc_isOpen_G s Ω i j).mem_nhds h3), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hag a b hai haj
    have hag' : ∀ c ∈ Ω, c.1 ≠ i → c.1 ≠ j →
        svdMatrix s z.1 z.2 c.1 c.2 = svdMatrix s z'.1 z'.2 c.1 c.2 := hag
    change svdMatrix s z.1 z.2 a b = svdMatrix s z'.1 z'.2 a b
    have h := hL z hz.1 z' hz'.1 0 le_rfl (fun c hc => by
      obtain ⟨hcΩ, hci, hcj⟩ := (hΩm c).1 hc
      rw [hag' c hcΩ hci hcj, sub_self, abs_zero]) (a, b) ((hΛm (a, b)).2 ⟨hai, haj⟩)
    rw [mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ _ ⟨z₃, hz₃, rfl⟩ h12 h13 α β hrel b
    have hrel' : ∀ c, (i, c) ∈ Ω → svdMatrix s z₃.1 z₃.2 i c =
        α * svdMatrix s z₁.1 z₁.2 i c + β * svdMatrix s z₂.1 z₂.2 i c := hrel
    change svdMatrix s z₃.1 z₃.2 i b = α * svdMatrix s z₁.1 z₁.2 i b + β * svdMatrix s z₂.1 z₂.2 i b
    have hdel : ∀ Y Y' : Matrix (Fin n) (Fin n) ℝ, (∀ a b, a ≠ i → a ≠ j → Y a b = Y' a b) →
        spc_del i j Y = spc_del i j Y' := by
      intro Y Y' h
      ext a c
      unfold spc_del
      simp only [Matrix.of_apply]
      split_ifs with ha
      · rfl
      · exact h a c (not_or.1 ha).1 (not_or.1 ha).2
    have w1 := (spc_row_inW s z₁.1 z₁.2 hij hz₁.2.1).1
    have w2 := (spc_row_inW s z₂.1 z₂.2 hij hz₂.2.1).1
    have w3 := (spc_row_inW s z₃.1 z₃.2 hij hz₃.2.1).1
    rw [← hdel _ _ h12] at w2
    rw [← hdel _ _ h13] at w3
    obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, p = svdMatrix s z₃.1 z₃.2 i - α • svdMatrix s z₁.1 z₁.2 i -
        β • svdMatrix s z₂.1 z₂.2 i := ⟨_, rfl⟩
    have hpW : spc_InW s (spc_del i j (svdMatrix s z₃.1 z₃.2)) p := by
      rw [← hdel _ _ h13]
      intro v hv q hq
      rw [hp, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, w1 v hv q hq, w2 v hv q hq,
        w3 v hv q hq, smul_zero, smul_zero, sub_zero, sub_zero]
    have hT := spc_mem_T s z₃.1 z₃.2 i j p hpW
    have hVp : (z₃.2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((z₃.2 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ p) = p := by
      rw [Matrix.mulVec_mulVec, spc_orth', Matrix.one_mulVec]
    have h0 := hz₃.2.2 _ hT (fun c hc => by
      change ((z₃.2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((z₃.2 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ p)) c = 0
      rw [hVp, hp, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hrel' c hc]
      ring1)
    rw [h0, Matrix.mulVec_zero] at hVp
    have h := congrFun hVp b
    rw [hp, Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul] at h
    linear_combination -h

end OrthogonalCompletion

end
