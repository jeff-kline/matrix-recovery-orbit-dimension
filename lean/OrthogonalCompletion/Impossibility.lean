module

public import OrthogonalCompletion.Averaging
public import OrthogonalCompletion.ExactCount
public import OrthogonalCompletion.GenericRank
public import OrthogonalCompletion.OrbitPath
public import OrthogonalCompletion.OrbitTangent
public import OrthogonalCompletion.RankLemma
public import OrthogonalCompletion.TitleTheorem

/-!
# No method recovers the matrix from too few entries

This is Theorem 3(a) of the paper ("Exact recovery"), for every list of singular values. Let `X = U S Vᵀ` with
independent random orthogonal matrices `U` and `V`, and let fewer than `D` entries of `X` be revealed, where `D` is the
exact count. Then every measurable function of the revealed entries and of an independent random seed equals `X` with
probability zero.

At the end are two statements for orthogonal matrices, where `D = n (n - 1) / 2`. The first is Theorem 3(a) for a single
random orthogonal matrix. The second is Theorem 3(b) for `S = 1` in the form of the paper, with `X = U Vᵀ`. It follows
from the theorem in `TitleTheorem.lean`.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

theorem coe_inv_orthogonal {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ).transpose := by
  ext i j
  exact star_trivial ((U : Matrix (Fin n) (Fin n) ℝ) j i)

theorem coe_mul_orthogonal {n : ℕ} (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((U * V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ) := rfl

theorem svdMatrix_apply {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    svdMatrix s U V i j =
      ∑ k, (U : Matrix (Fin n) (Fin n) ℝ) i k * s k * (V : Matrix (Fin n) (Fin n) ℝ) j k := by
  rw [svdMatrix, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem svdMatrix_one {n : ℕ} (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    svdMatrix (fun _ => 1) U V = ((U * V⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  rw [svdMatrix, Matrix.diagonal_one, Matrix.mul_one, coe_mul_orthogonal, coe_inv_orthogonal]

theorem svdMatrix_mul {n : ℕ} (s : Fin n → ℝ) (A B U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ) * svdMatrix s U V * (B : Matrix (Fin n) (Fin n) ℝ).transpose =
      svdMatrix s (A * U) (B * V) := by
  simp only [svdMatrix, coe_mul_orthogonal, Matrix.transpose_mul, Matrix.mul_assoc]

theorem measurable_entry {n : ℕ} (i j : Fin n) :
    Measurable fun U : Matrix.orthogonalGroup (Fin n) ℝ => (U : Matrix (Fin n) (Fin n) ℝ) i j :=
  (continuous_subtype_val.matrix_elem i j).measurable

theorem measurable_svdMatrix {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) :
    Measurable fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      svdMatrix s z.1 z.2 i j := by
  simp only [svdMatrix_apply]
  exact Finset.measurable_fun_sum _ fun k _ => (((measurable_entry i k).comp measurable_fst).mul_const (s k)).mul
    ((measurable_entry j k).comp measurable_snd)

/-- The set on which two matrix-valued functions agree is measurable if their entries are measurable. -/
theorem measurableSet_matrix_eq {α : Type*} [MeasurableSpace α] {n : ℕ} {f h : α → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j, Measurable fun z => f z i j) (hh : ∀ i j, Measurable fun z => h z i j) :
    MeasurableSet {z | f z = h z} := by
  have heq : {z | f z = h z} = ⋂ i, ⋂ j, {z | f z i j = h z i j} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hz i j => congrFun (congrFun hz i) j, fun hz => Matrix.ext hz⟩
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (hf i j) (hh i j)

theorem measurable_revealed {α : Type*} [MeasurableSpace α] {n : ℕ} (Ω : Finset (Fin n × Fin n))
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i j, Measurable fun z => f z i j) :
    Measurable fun z => revealed Ω (f z) :=
  measurable_pi_iff.2 fun a => hf a.1.1 a.1.2

/-- The rank of the revealed entries is at most their number. -/
theorem revealedRank_le {n : ℕ} (Ω : Finset (Fin n × Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    revealedRank Ω X ≤ Ω.card := by
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_pi, Fintype.card_coe]

/-- Theorem 3(a) for a fixed set of positions and a function without random seed. -/
theorem exact_recovery_impossible_of_measurable {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (hΩ : Ω.card < exactCount s) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) :
    (μ.prod μ) {z | g (revealed Ω (svdMatrix s z.1 z.2)) = svdMatrix s z.1 z.2} = 0 := by
  have hsec : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := pack_secondCountable n
  obtain ⟨r, hle, hae⟩ := exists_generic_rank s Ω μ
  obtain ⟨c, hc, hc0, hpath⟩ := exists_orbit_path n
  have hhaar : (volume : Measure ((Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine null_of_local_null (μ.prod μ) (volume : Measure ((Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)))
    (fun p z => (c p.1 * z.1, c p.2 * z.2)) ?_ (fun p => ?_) ?_ ?_
  · exact ((hc.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (measurable_fst.comp measurable_snd)).prodMk ((hc.measurable.comp (measurable_snd.comp measurable_fst)).mul
        (measurable_snd.comp measurable_snd))
  · exact (measurePreserving_mul_left μ (c p.1)).prod (measurePreserving_mul_left μ (c p.2))
  · exact measurableSet_matrix_eq (fun i j => (hg i j).comp (measurable_revealed Ω (measurable_svdMatrix s)))
      (measurable_svdMatrix s)
  · filter_upwards [hae] with z hz
    obtain ⟨h1, h2, h3⟩ := hpath (svdMatrix s z.1 z.2)
    have hG0 : LinearMap.range (fderiv ℝ (orbitPath c (svdMatrix s z.1 z.2)) 0 :
        (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) =
          (LinearMap.range (tangentMap (svdMatrix s z.1 z.2))).map (entriesMap n) := by
      refine le_antisymm ((h2 0).trans (le_of_eq ?_)) h3
      rw [svdMatrix_mul, Prod.fst_zero, Prod.snd_zero, hc0, one_mul, one_mul]
    have hinj : Function.Injective (entriesMap n) := fun A B hAB => Matrix.ext fun i j => congrFun hAB (i, j)
    obtain ⟨B, hB, hnull⟩ := null_of_rank_lt volume Ω (orbitPath c (svdMatrix s z.1 z.2)) h1 0
      (fun t => by
        rw [hG0]
        refine (Submodule.finrank_mono (Submodule.map_mono (h2 t))).trans ?_
        rw [svdMatrix_mul]
        exact (hle _ _).trans hz.ge)
      (by
        rw [hG0]
        refine ((revealedRank_le Ω (svdMatrix s z.1 z.2)).trans_lt hΩ).trans_le (le_of_eq ?_)
        rw [← finrank_range_tangentMap s z.1 z.2]
        exact (Submodule.equivMapOfInjective (entriesMap n) hinj _).finrank_eq)
      (fun y a => g y a.1 a.2) (measurable_pi_iff.2 fun a => hg a.1 a.2)
    refine ⟨B, hB, le_antisymm ((measure_mono ?_).trans hnull.le) bot_le⟩
    intro t ht
    refine ⟨ht.1, ?_⟩
    have ht2 : g (revealed Ω (svdMatrix s (c t.1 * z.1) (c t.2 * z.2))) =
        svdMatrix s (c t.1 * z.1) (c t.2 * z.2) := ht.2
    rw [← svdMatrix_mul] at ht2
    exact funext fun a => congrFun (congrFun ht2 a.1) a.2

/-- **No method recovers the matrix from too few entries.** Let `s` be any list of singular values and let `Ω` be a
fixed set of fewer than `D` positions, where `D` is the exact count of `s`. Let `U`, `V` and the seed `θ` be independent,
where `U` and `V` have the uniform law on the orthogonal group and `θ` has any law. Then every measurable function of the
entries of `X = U S Vᵀ` in `Ω` and of `θ` equals `X` with probability zero. The function may depend on `s` and `Ω`. The
theorem holds for any real numbers `s`. The formula for `D` in `ExactCount.lean` needs them to be nonnegative. -/
theorem exact_recovery_impossible {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (hΩ : Ω.card < exactCount s)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
    (g : (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) :
    ((μ.prod μ).prod τ) {z | g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) = svdMatrix s z.1.1 z.1.2} = 0 := by
  have hX : ∀ i j, Measurable fun z : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T =>
      svdMatrix s z.1.1 z.1.2 i j := fun i j => (measurable_svdMatrix s i j).comp measurable_fst
  have hgX : ∀ i j, Measurable fun z : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T =>
      g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) i j := fun i j =>
    (hg i j).comp ((measurable_revealed Ω hX).prodMk measurable_snd)
  have hS : MeasurableSet {z : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) × T |
      g (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) = svdMatrix s z.1.1 z.1.2} := measurableSet_matrix_eq hgX hX
  rw [Measure.prod_apply_symm hS]
  refine (lintegral_congr fun t => ?_).trans lintegral_zero
  exact exact_recovery_impossible_of_measurable s Ω hΩ μ (fun y => g (y, t))
    fun i j => (hg i j).comp measurable_prodMk_right

/-- The probability that the method `g` returns `X = U S Vᵀ`, when `U` and `V` are independent with law `μ`, the set
`Ω` of revealed positions is drawn uniformly from all sets of `m` positions, the seed has law `τ`, and all are
independent. By independence it is the average over `Ω` of the probability for a fixed `Ω`. If `m > n ^ 2` there is no
such `Ω`, and the value is `0` by the convention for division by zero. This cannot happen for `m < D`, by
`exactCount_le`. -/
noncomputable def successProbability {n : ℕ} (s : Fin n → ℝ) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    (g : (Ω : Finset (Fin n × Fin n)) → (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : ℝ :=
  (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)),
    ((μ.prod μ).prod τ).real
      {z | g Ω (revealed Ω (svdMatrix s z.1.1 z.1.2), z.2) = svdMatrix s z.1.1 z.1.2}) /
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ)

/-- Theorem 3(a) for a random set of `m < D` positions. -/
theorem successProbability_eq_zero {n : ℕ} (s : Fin n → ℝ) (m : ℕ) (hm : m < exactCount s)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
    (g : (Ω : Finset (Fin n × Fin n)) → (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ Ω i j, Measurable fun y => g Ω y i j) : successProbability s μ τ g m = 0 := by
  unfold successProbability
  rw [Finset.sum_eq_zero fun Ω hΩ => ?_, zero_div]
  rw [measureReal_def, exact_recovery_impossible s Ω (by rwa [(Finset.mem_powersetCard.1 hΩ).2]) μ τ (g Ω) (hg Ω),
    ENNReal.toReal_zero]

/-- For a random orthogonal matrix `X`, every measurable function of the entries of `X` at fewer than `n (n - 1) / 2`
fixed positions and of an independent seed equals `X` with probability zero. -/
theorem orthogonal_recovery_impossible {n : ℕ} (Ω : Finset (Fin n × Fin n)) (hΩ : Ω.card < n * (n - 1) / 2)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
    (g : (Ω → ℝ) × T → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) :
    (μ.prod τ) {z | g (revealed Ω (z.1 : Matrix (Fin n) (Fin n) ℝ), z.2) = (z.1 : Matrix (Fin n) (Fin n) ℝ)} =
      0 := by
  have hX : ∀ i j, Measurable fun z : Matrix.orthogonalGroup (Fin n) ℝ × T =>
      (z.1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => (measurable_entry i j).comp measurable_fst
  have hgX : ∀ i j, Measurable fun z : Matrix.orthogonalGroup (Fin n) ℝ × T =>
      g (revealed Ω (z.1 : Matrix (Fin n) (Fin n) ℝ), z.2) i j := fun i j =>
    (hg i j).comp ((measurable_revealed Ω hX).prodMk measurable_snd)
  have hS : MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × T |
      g (revealed Ω (z.1 : Matrix (Fin n) (Fin n) ℝ), z.2) = (z.1 : Matrix (Fin n) (Fin n) ℝ)} :=
    measurableSet_matrix_eq hgX hX
  have hmp := (measurePreserving_mul_inv μ).prod (MeasurePreserving.id τ)
  rw [← hmp.measure_preimage hS.nullMeasurableSet]
  refine measure_mono_null (fun z hz => ?_)
    (exact_recovery_impossible (fun _ => 1) Ω (by rwa [exactCount_one]) μ τ g hg)
  have hz' : g (revealed Ω ((z.1.1 * z.1.2⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ), z.2) =
      ((z.1.1 * z.1.2⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := hz
  rw [← svdMatrix_one] at hz'
  exact hz'

/-- The title theorem in the form of the paper, where the orthogonal matrix is `X = U Vᵀ` with independent random
orthogonal matrices `U` and `V`. The probability that `X` is not determined among the orthogonal matrices by its
entries at `m` uniformly random positions is at most `ε`, if `n` is large enough and
`m ≥ n (n - 1) / 2 + δ n ^ 2`. As in `ambiguityProbability`, the value is `0` by convention if `m > n ^ 2`. -/
theorem random_orthogonal_product_determined (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (n : ℝ) * (n - 1) / 2 + δ * (n : ℝ) ^ 2 ≤ m →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        (∑ Ω ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)),
          (μ.prod μ).real {z | ¬ Determined Ω (svdMatrix (fun _ => 1) z.1 z.2)}) /
          ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) ≤ ε := by
  obtain ⟨n₀, h₀⟩ := random_orthogonal_determined δ ε hδ hε
  refine ⟨n₀, fun n m hn hm μ _ _ => (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans (h₀ n m hn hm μ)⟩
  refine Finset.sum_le_sum fun Ω _ => ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have hmp := measurePreserving_mul_inv μ
  have h := Measure.le_map_apply (μ := μ.prod μ) hmp.measurable.aemeasurable
    {X : Matrix.orthogonalGroup (Fin n) ℝ | ¬ Determined Ω (X : Matrix (Fin n) (Fin n) ℝ)}
  rw [hmp.map_eq] at h
  refine (measure_mono fun z hz => ?_).trans h
  have hz' : ¬ Determined Ω (svdMatrix (fun _ => 1) z.1 z.2) := hz
  rw [svdMatrix_one] at hz'
  exact hz'

end OrthogonalCompletion

end
