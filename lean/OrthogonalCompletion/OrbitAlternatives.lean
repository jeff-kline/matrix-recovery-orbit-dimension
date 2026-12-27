module

public import OrthogonalCompletion.OrbitLocal
public import OrthogonalCompletion.Alternatives
public import OrthogonalCompletion.OrbitTangent
public import OrthogonalCompletion.OrbitPacking

/-!
# Almost every matrix has regular alternatives only

An alternative of `X = U S Vᵀ` is a matrix of the same form with the same revealed entries. A packing argument shows
that a property that holds at almost every matrix holds at all alternatives of almost every matrix.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- Let `K` be a compact set of matrices that contains `U S Vᵀ` with probability zero, and let `g` map a set `T` of
pairs `(U, V)` to pairs whose matrices are in `K`, in such a way that distances of matrices from `T` are at most `L`
times the distances of the images. Then `T` is a null set. -/
theorem orbit_null_of_expanding {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (K : Set (Matrix (Fin n) (Fin n) ℝ)) (hK : IsCompact K)
    (hK0 : (μ.prod μ) {z | svdMatrix s z.1 z.2 ∈ K} = 0)
    (T : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ))
    (g : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ →
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    (hg : ∀ z ∈ T, svdMatrix s (g z).1 (g z).2 ∈ K) (L : ℝ)
    (hL : ∀ z ∈ T, ∀ z' ∈ T, ∀ ρ : ℝ,
      (∀ a b, |svdMatrix s (g z).1 (g z).2 a b - svdMatrix s (g z').1 (g z').2 a b| ≤ ρ) →
      ∀ a b, |svdMatrix s z.1 z.2 a b - svdMatrix s z'.1 z'.2 a b| ≤ L * ρ) :
    (μ.prod μ) T = 0 := by
  have := pack_compactSpace n
  have := pack_secondCountable n
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := pack_metrizable n
  obtain ⟨w, hw⟩ : ∃ w : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ, w = (1, 1) :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := oal_doubling s μ w (4 * (((n : ℝ) + 1) * ((n : ℝ) + 1)) *
    (((n : ℝ) + 1) * ((n : ℝ) + 1)) * max L 1)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hL1 : (0 : ℝ) < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key : ∀ ε : ENNReal, ε ≠ 0 → (μ.prod μ) T ≤ (M : ENNReal) * ε := by
    intro ε hε
    obtain ⟨O, hKO, hOo, hOε⟩ := Set.exists_isOpen_lt_of_lt (μ := μ.prod μ)
      {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ | svdMatrix s z.1 z.2 ∈ K} ε (by
        rw [hK0]
        exact pos_iff_ne_zero.2 hε)
    obtain ⟨r, hr, hrad⟩ := oal_radius s K hK O hOo hKO
    obtain ⟨F, hFT, hdisj, hmax⟩ := oal_maximal s μ T g hr
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = r / 4 / ((n : ℝ) + 1) / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have ht0 : 0 < t := ht ▸ div_pos (div_pos (by linarith) hn) hn
    have h4 : ((n : ℝ) + 1) * (((n : ℝ) + 1) * t) = r / 4 := by
      rw [ht, mul_div_cancel₀ (r / 4 / ((n : ℝ) + 1)) hn.ne', mul_div_cancel₀ (r / 4) hn.ne']
    have hsum : (F.card : ENNReal) * (μ.prod μ) (oal_ball s (svdMatrix s w.1 w.2) t) ≤ ε := by
      have h2 : ∀ x ∈ F, (μ.prod μ) (oal_ball s (svdMatrix s w.1 w.2) t) ≤
          (μ.prod μ) (oal_ball s (svdMatrix s (g x).1 (g x).2) (r / 4)) := by
        intro x _
        have h3 := oal_le s μ w (g x) ht0
        rwa [h4] at h3
      have h5 := Finset.sum_le_sum h2
      rw [Finset.sum_const, nsmul_eq_mul,
        ← measure_biUnion_finset hdisj fun x _ => (oal_isOpen _ _ _).measurableSet] at h5
      refine h5.trans (le_trans (measure_mono (Set.iUnion₂_subset fun x hx => ?_)) hOε.le)
      intro y hy
      exact hrad _ (hg x (hFT x hx)) fun i j => (hy i j).trans (by linarith)
    have hcover : T ⊆ ⋃ x' ∈ F, oal_ball s (svdMatrix s x'.1 x'.2) (max L 1 * r) := by
      intro x hx
      obtain ⟨x', hx', hclose⟩ := hmax x hx
      refine Set.mem_iUnion₂.2 ⟨x', hx', fun i j => ?_⟩
      refine (hL x hx x' (hFT x' hx') (r / 2) (fun i j => (hclose i j).le) i j).trans_lt ?_
      exact (mul_le_mul_of_nonneg_right (le_max_left L 1) (by linarith)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) hL1)
    have heach : ∀ x' ∈ F, (μ.prod μ) (oal_ball s (svdMatrix s x'.1 x'.2) (max L 1 * r)) ≤
        (M : ENNReal) * (μ.prod μ) (oal_ball s (svdMatrix s w.1 w.2) t) := by
      intro x' _
      have h6 : ((n : ℝ) + 1) * (((n : ℝ) + 1) * (max L 1 * r)) = 4 * (((n : ℝ) + 1) * ((n : ℝ) + 1)) *
          (((n : ℝ) + 1) * ((n : ℝ) + 1)) * max L 1 * t := by
        rw [ht]
        field_simp
      refine (oal_le s μ x' w (mul_pos hL1 hr)).trans ?_
      rw [h6]
      exact hM t ht0
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    gcongr
  by_contra h0
  obtain ⟨e, he0, he⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top M) h0
  have h7 := key e (ENNReal.coe_ne_zero.2 he0.ne')
  rw [mul_comm] at h7
  exact lt_irrefl _ (h7.trans_lt he)

/-- Let `h` be a continuous function that is nonzero at almost every `U S Vᵀ`, and such that the revealed entries have
full rank where it is nonzero. Then for almost every `X = U S Vᵀ` the function is nonzero at all matrices of this form
that agree with `X` at the revealed positions. -/
theorem ae_alternatives_regular {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : Matrix (Fin n) (Fin n) ℝ → ℝ) (hc : Continuous h) (h0 : ∀ᵐ z ∂(μ.prod μ), h (svdMatrix s z.1 z.2) ≠ 0)
    (hr : ∀ U V, h (svdMatrix s U V) ≠ 0 → revealedRank Ω (svdMatrix s U V) = exactCount s) :
    ∀ᵐ z ∂(μ.prod μ), ∀ U V, (∀ a ∈ Ω, svdMatrix s U V a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
      h (svdMatrix s U V) ≠ 0 := by
  have := pack_compactSpace n
  have := pack_secondCountable n
  have hcont := oal_continuous n s
  obtain ⟨K, hKdef⟩ : ∃ K : Set (Matrix (Fin n) (Fin n) ℝ), K = (fun z : Matrix.orthogonalGroup (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin n) ℝ => svdMatrix s z.1 z.2) '' {z | h (svdMatrix s z.1 z.2) = 0} := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    exact (isClosed_eq (hc.comp hcont) continuous_const).isCompact.image hcont
  have hpre : {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ | svdMatrix s z.1 z.2 ∈ K} =
      {z | h (svdMatrix s z.1 z.2) = 0} := by
    ext z
    constructor
    · intro hz
      change svdMatrix s z.1 z.2 ∈ K at hz
      rw [hKdef] at hz
      obtain ⟨y, hy, he⟩ := hz
      change h (svdMatrix s z.1 z.2) = 0
      rw [← he]
      exact hy
    · intro hz
      change svdMatrix s z.1 z.2 ∈ K
      rw [hKdef]
      exact ⟨z, hz, rfl⟩
  have hnull : (μ.prod μ) {z | h (svdMatrix s z.1 z.2) = 0} = 0 := by
    have h1 := ae_iff.1 h0
    simpa only [not_not] using h1
  have hK0 : (μ.prod μ) {z | svdMatrix s z.1 z.2 ∈ K} = 0 := by rw [hpre]; exact hnull
  obtain ⟨T, hT⟩ : ∃ T : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
      T = {z | h (svdMatrix s z.1 z.2) ≠ 0 ∧ ∃ y : Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, svdMatrix s y.1 y.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) ∧
        h (svdMatrix s y.1 y.2) = 0} := ⟨_, rfl⟩
  have hchoice : ∀ z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      ∃ y : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ, z ∈ T →
        (∀ a ∈ Ω, svdMatrix s y.1 y.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) ∧ h (svdMatrix s y.1 y.2) = 0 := by
    intro z
    by_cases hz : z ∈ T
    · rw [hT] at hz
      obtain ⟨_, y, hy⟩ := hz
      exact ⟨y, fun _ => hy⟩
    · exact ⟨z, fun h' => absurd h' hz⟩
  choose g hg using hchoice
  have hT0 : (μ.prod μ) T = 0 := by
    refine measure_null_of_locally_null T fun z₀ hz₀ => ?_
    have hz₀' : h (svdMatrix s z₀.1 z₀.2) ≠ 0 := by
      rw [hT] at hz₀
      exact hz₀.1
    obtain ⟨B, hB, L, _, hbound⟩ := orbit_local_bound s Ω Finset.univ (Finset.subset_univ Ω) (exactCount s) z₀
      (hr _ _ hz₀') (fun U V => by
        rw [← finrank_range_tangentMap s U V]
        exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_map_le _ _))
    refine ⟨T ∩ B, inter_mem_nhdsWithin T hB, ?_⟩
    refine orbit_null_of_expanding s μ K hK hK0 (T ∩ B) g (fun z hz => ?_) L ?_
    · rw [hKdef]
      exact ⟨g z, (hg z hz.1).2, rfl⟩
    intro z hz z' hz' ρ hρ a b
    have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ a b)
    refine hbound z hz.2 z' hz'.2 ρ hρ0 (fun p hp => ?_) (a, b) (Finset.mem_univ _)
    rw [← (hg z hz.1).1 p hp, ← (hg z' hz'.1).1 p hp]
    exact hρ p.1 p.2
  refine ae_iff.2 (measure_mono_null (fun z hz => ?_) (measure_union_null hnull hT0))
  by_cases hz0 : h (svdMatrix s z.1 z.2) = 0
  · exact Or.inl hz0
  · refine Or.inr ?_
    rw [hT]
    by_contra hcon
    refine hz fun U V hagree hbad => hcon ⟨hz0, (U, V), hagree, hbad⟩

end OrthogonalCompletion

end
