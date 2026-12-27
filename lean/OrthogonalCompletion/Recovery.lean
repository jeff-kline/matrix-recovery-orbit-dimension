module

public import OrthogonalCompletion.RowSpace
public import OrthogonalCompletion.RowCounts
public import OrthogonalCompletion.TwoLinks
public import OrthogonalCompletion.Entries
public import OrthogonalCompletion.OrbitAlternatives

/-!
# Proof that almost every matrix is determined by its revealed entries

For most sets of positions the entries outside any two rows, and outside any two columns, are rigid, every row and
column has enough revealed entries, and every missing position is linked twice. For such a set almost every matrix
`U S Vᵀ` has regular alternatives only. By the two rotations an alternative has the same entries up to sign, and by the
fourth moment the signs are equal.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

theorem rec_transpose {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (svdMatrix s U V).transpose = svdMatrix s V U := by
  unfold svdMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

theorem rec_rowGood_mono {n : ℕ} {Ω : Finset (Fin n × Fin n)} {i j : Fin n} {B C : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h : RowGood Ω i j C) (hBC : B ⊆ C) : RowGood Ω i j B :=
  ⟨fun Y hY Y' hY' => h.1 Y (hBC hY) Y' (hBC hY'),
    fun Y₁ h₁ Y₂ h₂ Y₃ h₃ => h.2 Y₁ (hBC h₁) Y₂ (hBC h₂) Y₃ (hBC h₃)⟩

/-- Pairs with the same matrix have neighborhoods with the same matrices. -/
theorem rec_same_image {n : ℕ} (s : Fin n → ℝ)
    {z₀ z₁ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ}
    (h : svdMatrix s z₀.1 z₀.2 = svdMatrix s z₁.1 z₁.2)
    {B : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)} (hB : B ∈ 𝓝 z₀) :
    ∃ B' ∈ 𝓝 z₁, ∀ w ∈ B', ∃ w' ∈ B, svdMatrix s w'.1 w'.2 = svdMatrix s w.1 w.2 := by
  have hc : Continuous fun w : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      w * (z₁⁻¹ * z₀) := continuous_id.mul continuous_const
  have h1 : z₁ * (z₁⁻¹ * z₀) = z₀ := mul_inv_cancel_left _ _
  refine ⟨(fun w => w * (z₁⁻¹ * z₀)) ⁻¹' B, hc.continuousAt.preimage_mem_nhds (by rw [h1]; exact hB), fun w hw =>
    ⟨_, hw, ?_⟩⟩
  have hU : (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₁.1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 z₁.1.2
  have hV : (z₁.2 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₁.2 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 z₁.2.2
  have e1 : ((z₁.1⁻¹ * z₀.1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₀.1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← gr_inv_coe]
    rfl
  have e2 : ((z₁.2⁻¹ * z₀.2 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (z₁.2 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₀.2 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← gr_inv_coe]
    rfl
  have key : (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₀.1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s *
      ((z₁.2 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₀.2 : Matrix (Fin n) (Fin n) ℝ)).transpose =
      Matrix.diagonal s := by
    have h2 : (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * svdMatrix s z₀.1 z₀.2 *
        (z₁.2 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal s := by
      rw [h]
      unfold svdMatrix
      calc (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * ((z₁.1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s *
            (z₁.2 : Matrix (Fin n) (Fin n) ℝ).transpose) * (z₁.2 : Matrix (Fin n) (Fin n) ℝ) =
          (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₁.1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s *
            ((z₁.2 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₁.2 : Matrix (Fin n) (Fin n) ℝ)) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    refine Eq.trans ?_ h2
    unfold svdMatrix
    simp only [Matrix.mul_assoc]
  change (w.1 : Matrix (Fin n) (Fin n) ℝ) * ((z₁.1⁻¹ * z₀.1 : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s * ((w.2 : Matrix (Fin n) (Fin n) ℝ) *
      ((z₁.2⁻¹ * z₀.2 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).transpose =
    (w.1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s * (w.2 : Matrix (Fin n) (Fin n) ℝ).transpose
  rw [e1, e2, Matrix.transpose_mul (w.2 : Matrix (Fin n) (Fin n) ℝ)]
  generalize ((z₁.2 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₀.2 : Matrix (Fin n) (Fin n) ℝ)).transpose = q at key ⊢
  generalize (z₁.1 : Matrix (Fin n) (Fin n) ℝ).transpose * (z₀.1 : Matrix (Fin n) (Fin n) ℝ) = p at key ⊢
  calc _ = (w.1 : Matrix (Fin n) (Fin n) ℝ) * (p * Matrix.diagonal s * q) *
        (w.2 : Matrix (Fin n) (Fin n) ℝ).transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [key]

/-- Near `z₀` the transposes of the matrices `U S Vᵀ` are good for the rows `k` and `l`. -/
def LocallyColGood {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (k l : Fin n)
    (z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  ∃ B ∈ 𝓝 z₀, RowGood (Ω.image Prod.swap) k l ((fun z => (svdMatrix s z.1 z.2).transpose) '' B)

/-- The pairs at which everything that is used about the revealed entries holds. -/
def RegularPairs {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) :=
  {z | revealedRank Ω (svdMatrix s z.1 z.2) = exactCount s ∧ (∀ i j, i ≠ j → LocallyRowGood s Ω i j z) ∧
    ∀ k l, k ≠ l → LocallyColGood s Ω k l z}

theorem rec_rank_le {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    revealedRank Ω (svdMatrix s U V) ≤ exactCount s := by
  rw [← finrank_range_tangentMap s U V]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_map_le _ _)

theorem rec_isOpen {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) : IsOpen (RegularPairs s Ω) := by
  have h1 : IsOpen {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      revealedRank Ω (svdMatrix s z.1 z.2) = exactCount s} := by
    refine isOpen_iff_mem_nhds.2 fun z₀ hz₀ => ?_
    obtain ⟨I, hI, hcard, hdet⟩ := gr_exists_det_ne_zero Ω (svdMatrix s z₀.1 z₀.2)
    have hz₀' : revealedRank Ω (svdMatrix s z₀.1 z₀.2) = exactCount s := hz₀
    have hcont := (gr_continuous_det I).comp (oal_continuous n s)
    refine Filter.mem_of_superset (hcont.continuousAt.eventually_ne hdet) fun z hz => ?_
    refine le_antisymm (rec_rank_le s Ω z.1 z.2) ?_
    rw [← hz₀', ← hcard]
    exact gr_card_le_of_det_ne_zero I Ω hI _ hz
  have h2 : ∀ i j, IsOpen {z | LocallyRowGood s Ω i j z} := by
    intro i j
    refine isOpen_iff_mem_nhds.2 fun z₀ hz₀ => ?_
    obtain ⟨B, hB, hg⟩ := hz₀
    exact Filter.mem_of_superset (eventually_mem_nhds_iff.2 hB) fun z hz => ⟨B, hz, hg⟩
  have h3 : ∀ k l, IsOpen {z | LocallyColGood s Ω k l z} := by
    intro k l
    refine isOpen_iff_mem_nhds.2 fun z₀ hz₀ => ?_
    obtain ⟨B, hB, hg⟩ := hz₀
    exact Filter.mem_of_superset (eventually_mem_nhds_iff.2 hB) fun z hz => ⟨B, hz, hg⟩
  have h : RegularPairs s Ω = {z | revealedRank Ω (svdMatrix s z.1 z.2) = exactCount s} ∩
      ((⋂ i, ⋂ j, ⋂ _ : i ≠ j, {z | LocallyRowGood s Ω i j z}) ∩
        ⋂ k, ⋂ l, ⋂ _ : k ≠ l, {z | LocallyColGood s Ω k l z}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [h]
  exact h1.inter ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => h2 i j).inter (isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => h3 k l))

theorem rec_saturated {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    {z₀ z₁ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ}
    (h : svdMatrix s z₀.1 z₀.2 = svdMatrix s z₁.1 z₁.2) (hz₀ : z₀ ∈ RegularPairs s Ω) : z₁ ∈ RegularPairs s Ω := by
  obtain ⟨h1, h2, h3⟩ := hz₀
  refine ⟨by rw [← h]; exact h1, fun i j hij => ?_, fun k l hkl => ?_⟩
  · obtain ⟨B, hB, hg⟩ := h2 i j hij
    obtain ⟨B', hB', hs⟩ := rec_same_image s h hB
    refine ⟨B', hB', rec_rowGood_mono hg ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := hs w hw
    exact ⟨w', hw', he⟩
  · obtain ⟨B, hB, hg⟩ := h3 k l hkl
    obtain ⟨B', hB', hs⟩ := rec_same_image s h hB
    refine ⟨B', hB', rec_rowGood_mono hg ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := hs w hw
    exact ⟨w', hw', congrArg Matrix.transpose he⟩

/-- The distance of a matrix from a set of matrices, with the largest entry as norm. -/
noncomputable def recDist {n : ℕ} (K : Set (Fin n → Fin n → ℝ)) (X : Fin n → Fin n → ℝ) : ℝ := Metric.infDist X K

/-- Almost every matrix has regular alternatives only, if almost every pair is regular. -/
theorem rec_alternatives {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hae : ∀ᵐ z ∂(μ.prod μ), z ∈ RegularPairs s Ω) :
    ∀ᵐ z ∂(μ.prod μ), ∀ z' : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) → z' ∈ RegularPairs s Ω := by
  have := pack_compactSpace n
  let F : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → Fin n → Fin n → ℝ :=
    fun z => svdMatrix s z.1 z.2
  have hF : Continuous F := oal_continuous n s
  let K : Set (Fin n → Fin n → ℝ) := F '' (RegularPairs s Ω)ᶜ
  have hK : IsCompact K := (rec_isOpen s Ω).isClosed_compl.isCompact.image hF
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine Filter.Eventually.of_forall fun z z' _ => ?_
    by_contra h
    have h' : F z' ∈ K := ⟨z', h, rfl⟩
    rw [hempty] at h'
    exact h'
  have hmem : ∀ z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      recDist K (F z) ≠ 0 ↔ z ∈ RegularPairs s Ω := by
    intro z
    constructor
    · intro h
      by_contra hz
      exact h (Metric.infDist_zero_of_mem ⟨z, hz, rfl⟩)
    · intro hz h
      obtain ⟨w, hw, he⟩ := (hK.isClosed.mem_iff_infDist_zero hne).2 h
      exact hw (rec_saturated s Ω he.symm hz)
  have h1 := ae_alternatives_regular s Ω μ (recDist K)
    (Metric.continuous_infDist_pt K) (hae.mono fun z hz => (hmem z).2 hz) fun U V h => ((hmem (U, V)).1 h).1
  exact h1.mono fun z hz z' hz' => (hmem z').1 (hz z'.1 z'.2 hz')

/-- If the revealed entries are rigid outside any two rows, then they have full rank. -/
theorem rec_full_rank {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) (h : ∀ i j, i ≠ j → RowRigid Ω i j (svdMatrix s U V)) :
    revealedRank Ω (svdMatrix s U V) = exactCount s := by
  rw [← finrank_range_tangentMap s U V]
  unfold revealedRank
  rw [← Submodule.map_comp, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨M, hM⟩ h0
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ({a} : Finset (Fin n)) := by
    by_contra hc
    have hc' : (Finset.univ : Finset (Fin n)) ⊆ {a} := fun i _ => not_not.1 fun hi => hc ⟨i, hi⟩
    have := Finset.card_le_card hc'
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, j ∉ ({a, i} : Finset (Fin n)) := by
    by_contra hc
    have hc' : (Finset.univ : Finset (Fin n)) ⊆ {a, i} := fun j _ => not_not.1 fun hj => hc ⟨j, hj⟩
    have := (Finset.card_le_card hc').trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hi hj
  exact h i j (Ne.symm hj.2) M hM (fun p hp _ _ => congrFun h0 ⟨p, hp⟩) a b (Ne.symm hi) (Ne.symm hj.1)

/-- For a good set of positions almost every matrix `U S Vᵀ` is determined by its revealed entries. -/
theorem rec_ae_determined {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hrow : ∀ i j, i ≠ j → ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2))
    (hcol : ∀ i j, i ≠ j → ∀ᵐ z ∂(μ.prod μ), RowRigid (Ω.image Prod.swap) i j (svdMatrix s z.1 z.2))
    (hr : ∀ i, rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω).card)
    (hc : ∀ i, rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω.image Prod.swap).card) (hl : LinkedTwice Ω) :
    ∀ᵐ z ∂(μ.prod μ), ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, svdMatrix s U V a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
        svdMatrix s U V = svdMatrix s z.1 z.2 := by
  by_cases hs0 : s = 0
  · refine Filter.Eventually.of_forall fun z U V _ => ?_
    have h0 : ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ, svdMatrix s U V = 0 := by
      intro U V
      unfold svdMatrix
      rw [hs0, show Matrix.diagonal (0 : Fin n → ℝ) = 0 from Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [h0, h0]
  have h1 : ∀ᵐ z ∂(μ.prod μ), ∀ i j, i ≠ j → RowRigid Ω i j (svdMatrix s z.1 z.2) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun z h => absurd hij h
    · exact (hrow i j hij).mono fun z hz _ => hz
  have h2 : ∀ᵐ z ∂(μ.prod μ), ∀ i j, i ≠ j → LocallyRowGood s Ω i j z := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun z h => absurd hij h
    · exact (ae_locallyRowGood s hs Ω hij μ (hrow i j hij) (hr i)).mono fun z hz _ => hz
  have h3 : ∀ᵐ z ∂(μ.prod μ), ∀ k l, k ≠ l → LocallyColGood s Ω k l z := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun z h => absurd hkl h
    have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (ae_locallyRowGood s hs (Ω.image Prod.swap) hkl μ (hcol k l hkl) (hc k))
    refine h.mono fun z hz _ => ?_
    obtain ⟨B, hB, hg⟩ := hz
    refine ⟨Prod.swap ⁻¹' B, continuous_swap.continuousAt.preimage_mem_nhds hB, rec_rowGood_mono hg ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.swap, hw, (rec_transpose s w.1 w.2).symm⟩
  have h4 : ∀ᵐ z ∂(μ.prod μ), z ∈ RegularPairs s Ω := by
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨rec_full_rank hn s Ω z.1 z.2 hz1, hz2, hz3⟩
  have h5 := rec_alternatives s Ω μ h4
  have h6 : ∀ᵐ z ∂(μ.prod μ), ∀ i k j l : Fin n, (j ≠ i ∧ l ≠ k ∧ (i, l) ∈ Ω ∧ (j, k) ∈ Ω ∧ (j, l) ∈ Ω) →
      ∀ z' : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
          svdMatrix s z'.1 z'.2 i k ^ 2 = svdMatrix s z.1 z.2 i k ^ 2 ∨
          svdMatrix s z'.1 z'.2 i k ^ 2 = svdMatrix s z.1 z.2 j l ^ 2 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases h : j ≠ i ∧ l ≠ k ∧ (i, l) ∈ Ω ∧ (j, k) ∈ Ω ∧ (j, l) ∈ Ω
    · obtain ⟨hji, hlk, a1, a2, a3⟩ := h
      exact (entry_choice s Ω hji hlk a1 a2 a3 μ (RegularPairs s Ω)
        (fun z₀ hz₀ => by
          obtain ⟨B, hB, hg⟩ := hz₀.2.1 i j hji.symm
          obtain ⟨B', hB', hg'⟩ := hz₀.2.2 k l hlk.symm
          exact ⟨B ∩ B', Filter.inter_mem hB hB', rec_rowGood_mono hg (Set.image_mono Set.inter_subset_left),
            rec_rowGood_mono hg' (Set.image_mono Set.inter_subset_right)⟩) h5).mono fun z hz _ => hz
    · exact Filter.Eventually.of_forall fun z h' => absurd h' h
  have h7 : ∀ᵐ z ∂(μ.prod μ), ∀ a b : Fin n × Fin n, a ≠ b →
      svdMatrix s z.1 z.2 a.1 a.2 ^ 2 ≠ svdMatrix s z.1 z.2 b.1 b.2 ^ 2 := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun z h => absurd hab h
    · exact (ae_sq_ne hn s hs0 hab μ).mono fun z hz _ => hz
  have h8 : ∀ᵐ z ∂(μ.prod μ), ∀ (H : Fin n × Fin n → Bool) (i k j l : Fin n), (i ≠ j ∧ k ≠ l ∧ H (i, k) = true ∧
      H (i, l) = false ∧ H (j, k) = false ∧ H (j, l) = false) → ¬ ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ, ∀ a b,
        svdMatrix s U V a b = (if H (a, b) = true then -1 else 1) * svdMatrix s z.1 z.2 a b := by
    refine ae_all_iff.2 fun H => ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun l => ?_
    by_cases h : i ≠ j ∧ k ≠ l ∧ H (i, k) = true ∧ H (i, l) = false ∧ H (j, k) = false ∧ H (j, l) = false
    · obtain ⟨hij, hkl, b1, b2, b3, b4⟩ := h
      exact (ae_not_signed s hs0 H hij hkl b1 b2 b3 b4 μ).mono fun z hz _ => hz
    · exact Filter.Eventually.of_forall fun z h' => absurd h' h
  filter_upwards [h6, h7, h8] with z hz6 hz7 hz8 U V hag
  have hsq : ∀ i k, svdMatrix s U V i k ^ 2 = svdMatrix s z.1 z.2 i k ^ 2 := by
    intro i k
    by_cases hik : (i, k) ∈ Ω
    · rw [hag (i, k) hik]
    obtain ⟨j, l, j', l', hj, hj', hne⟩ := hl i k hik
    rcases hz6 i k j l hj (U, V) hag with h | h
    · exact h
    rcases hz6 i k j' l' hj' (U, V) hag with h' | h'
    · exact h'
    · exact absurd (h.symm.trans h') (hz7 (j, l) (j', l') hne)
  by_contra hne
  obtain ⟨i, k, hik⟩ : ∃ i k, svdMatrix s U V i k ≠ svdMatrix s z.1 z.2 i k := by
    by_contra h
    exact hne (Matrix.ext fun i k => not_not.1 fun hik => h ⟨i, k, hik⟩)
  have hikΩ : (i, k) ∉ Ω := fun h => hik (hag (i, k) h)
  obtain ⟨j, l, _, _, ⟨hji, hlk, a1, a2, a3⟩, _, _⟩ := hl i k hikΩ
  classical
  refine hz8 (fun a => decide (svdMatrix s U V a.1 a.2 ≠ svdMatrix s z.1 z.2 a.1 a.2)) i k j l
    ⟨hji.symm, hlk.symm, decide_eq_true hik, decide_eq_false fun h => h (hag _ a1),
      decide_eq_false fun h => h (hag _ a2), decide_eq_false fun h => h (hag _ a3)⟩ ⟨U, V, fun a b => ?_⟩
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq a b) with h' | h'
    · exact absurd h' h
    · rw [h', neg_one_mul]
  · rw [one_mul]
    exact not_not.1 h

theorem rec_mask_mono {n m : ℕ} {E F : Finset (Fin n × Fin n) → Prop} (h : ∀ Ω, E Ω → F Ω) :
    maskProbability n n m E ≤ maskProbability n n m F := by
  classical
  unfold maskProbability
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun Ω hΩ => ?_)) (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΩ
  exact Finset.mem_filter.2 ⟨h1, h Ω h2⟩

theorem rec_mask_of_or {n m : ℕ} {G E F : Finset (Fin n × Fin n) → Prop} (h : ∀ Ω, G Ω → E Ω ∨ F Ω) :
    maskProbability n n m G ≤ maskProbability n n m E + maskProbability n n m F := by
  classical
  unfold maskProbability
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun Ω hΩ => ?_)
    (Finset.card_union_le _ _))) (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΩ
  rcases h Ω h2 with h3 | h3
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h3⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h3⟩)

theorem rec_mask_or {n m : ℕ} (E F : Finset (Fin n × Fin n) → Prop) :
    maskProbability n n m (fun Ω => E Ω ∨ F Ω) ≤ maskProbability n n m E + maskProbability n n m F :=
  rec_mask_of_or fun _ h => h

/-- Exchanging rows and columns does not change the law of the random set. -/
theorem rec_mask_swap {n m : ℕ} (E : Finset (Fin n × Fin n) → Prop) :
    maskProbability n n m (fun Ω => E (Ω.image Prod.swap)) ≤ maskProbability n n m E := by
  classical
  unfold maskProbability
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun Ω => Ω.image Prod.swap)
    (fun Ω hΩ => ?_) fun Ω _ Ω' _ h => Finset.image_injective Prod.swap_injective h)) (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hΩ)
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, h2⟩)
  rw [Finset.card_image_of_injective _ Prod.swap_injective]
  exact (Finset.mem_powersetCard.1 h1).2

/-- An average over the sets of positions, of numbers between zero and one, is at most the probability of an event
outside which the numbers are zero. -/
theorem rec_average_le {n m : ℕ} (q : Finset (Fin n × Fin n) → ℝ) (E : Finset (Fin n × Fin n) → Prop)
    (h1 : ∀ Ω, q Ω ≤ 1) (h0 : ∀ Ω, ¬ E Ω → q Ω = 0) :
    (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)), q Ω) /
      ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) ≤ maskProbability n n m E := by
  classical
  unfold maskProbability
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun Ω _ => ?_
  by_cases hE : E Ω
  · simp only [hE, ite_true]
    exact h1 Ω
  · simp only [hE, ite_false]
    exact (h0 Ω hE).le

/-- The proof of Theorem 3(b), with the definitions written out. -/
theorem rec_main (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (exactCount s : ℝ) + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)),
          (μ.prod μ).real {z | ¬ ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ,
            (∀ a ∈ Ω, svdMatrix s U V a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
              svdMatrix s U V = svdMatrix s z.1 z.2}) /
          ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) ≤ ε := by
  have hε' : 0 < ε / 5 := by linarith
  obtain ⟨n₁, h₁⟩ := most_masks_rowRigid δ (ε / 5) hδ hε'
  obtain ⟨n₂, h₂⟩ := most_masks_rowCount δ (ε / 5) hδ hε'
  obtain ⟨n₃, h₃⟩ := most_masks_linkedTwice δ (ε / 5) hδ hε'
  refine ⟨max 3 (max n₁ (max n₂ n₃)), fun n m hn s hs hm μ _ _ => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn3, hn₁, hn₂, hn₃⟩ := hn
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n × Fin n) → Prop, A = fun Ω => ¬ ∀ i j, i ≠ j →
      ∀ᵐ z ∂(μ.prod μ), RowRigid Ω i j (svdMatrix s z.1 z.2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n × Fin n) → Prop, C = fun Ω => ¬ ∀ i,
      rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω).card := ⟨_, rfl⟩
  have hPA : maskProbability n n m A ≤ ε / 5 := by
    rw [hA]
    exact h₁ n m hn₁ s hs hm μ
  have hPC : maskProbability n n m C ≤ ε / 5 := by
    rw [hC]
    exact h₂ n m hn₂ s hs hm
  have hPL : maskProbability n n m (fun Ω => ¬ LinkedTwice Ω) ≤ ε / 5 :=
    h₃ n m hn₃ (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hm)
  refine (rec_average_le _ (fun Ω => ((A Ω ∨ A (Ω.image Prod.swap)) ∨ (C Ω ∨ C (Ω.image Prod.swap))) ∨
    ¬ LinkedTwice Ω) (fun Ω => measureReal_le_one) fun Ω hΩ => ?_).trans ?_
  · simp only [not_or, hA, hC, not_not] at hΩ
    obtain ⟨⟨⟨a1, a2⟩, c1, c2⟩, l1⟩ := hΩ
    rw [measureReal_def, ae_iff.1 (rec_ae_determined hn3 s hs Ω μ a1 a2 c1 c2 l1), ENNReal.toReal_zero]
  · have t1 := rec_mask_or (m := m) (fun Ω => (A Ω ∨ A (Ω.image Prod.swap)) ∨ (C Ω ∨ C (Ω.image Prod.swap)))
      (fun Ω => ¬ LinkedTwice Ω)
    have t2 := rec_mask_or (m := m) (fun Ω => A Ω ∨ A (Ω.image Prod.swap)) (fun Ω => C Ω ∨ C (Ω.image Prod.swap))
    have t3 := rec_mask_or (m := m) A (fun Ω => A (Ω.image Prod.swap))
    have t4 := rec_mask_or (m := m) C (fun Ω => C (Ω.image Prod.swap))
    have t5 := rec_mask_swap (m := m) A
    have t6 := rec_mask_swap (m := m) C
    linarith

end OrthogonalCompletion

end
