module

public import OrthogonalCompletion.PlaneRotation

/-!
# Rotating two rows rules out good alternatives
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The orthogonal matrices that have a good alternative which differs at `(i, l)` form a measurable set. -/
theorem rot_measurableSet_bad {n : ℕ} (Ω : Finset (Fin n × Fin n)) (i l : Fin n) :
    MeasurableSet {X : Matrix.orthogonalGroup (Fin n) ℝ | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ Good Ω Y ∧ Y i l ≠ X.1 i l} := by
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)
  let G := Matrix.orthogonalGroup (Fin n) ℝ
  have hfst : ∀ a b : Fin n, Continuous fun z : G × G => (z.1 : Matrix (Fin n) (Fin n) ℝ) a b :=
    fun a b => (continuous_subtype_val.comp continuous_fst).matrix_elem a b
  have hsnd : ∀ a b : Fin n, Continuous fun z : G × G => (z.2 : Matrix (Fin n) (Fin n) ℝ) a b :=
    fun a b => (continuous_subtype_val.comp continuous_snd).matrix_elem a b
  have hdet : Continuous fun z : G × G => goodDet Ω (z.2 : Matrix (Fin n) (Fin n) ℝ) :=
    (continuous_goodDet Ω).comp (continuous_subtype_val.comp continuous_snd)
  let K : ℕ → Set (G × G) := fun m => {z |
    (∀ a ∈ Ω, (z.2 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2 = (z.1 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2) ∧
    1 / ((m : ℝ) + 1) ≤ |goodDet Ω (z.2 : Matrix (Fin n) (Fin n) ℝ)| ∧
    1 / ((m : ℝ) + 1) ≤ |(z.2 : Matrix (Fin n) (Fin n) ℝ) i l - (z.1 : Matrix (Fin n) (Fin n) ℝ) i l|}
  have hK : ∀ m, IsClosed (K m) := by
    intro m
    have h1 : IsClosed {z : G × G | ∀ a ∈ Ω,
        (z.2 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2 = (z.1 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2} := by
      have h : {z : G × G | ∀ a ∈ Ω,
            (z.2 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2 = (z.1 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2} =
          ⋂ a ∈ Ω, {z : G × G |
            (z.2 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2 = (z.1 : Matrix (Fin n) (Fin n) ℝ) a.1 a.2} := by
        ext z
        simp only [Set.mem_iInter]
        rfl
      rw [h]
      exact isClosed_biInter fun a _ => isClosed_eq (hsnd a.1 a.2) (hfst a.1 a.2)
    have h2 : IsClosed {z : G × G | 1 / ((m : ℝ) + 1) ≤ |goodDet Ω (z.2 : Matrix (Fin n) (Fin n) ℝ)|} :=
      isClosed_le continuous_const hdet.abs
    have h3 : IsClosed {z : G × G |
        1 / ((m : ℝ) + 1) ≤ |(z.2 : Matrix (Fin n) (Fin n) ℝ) i l - (z.1 : Matrix (Fin n) (Fin n) ℝ) i l|} :=
      isClosed_le continuous_const ((hsnd i l).sub (hfst i l)).abs
    exact h1.inter (h2.inter h3)
  have hunion : {X : G | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ Good Ω Y ∧ Y i l ≠ X.1 i l} = ⋃ m, Prod.fst '' K m := by
    ext X
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨Y, hY, hΩ, hgood, hne⟩
      have h1 : 0 < |goodDet Ω Y| := abs_pos.2 ((good_iff_goodDet_ne_zero Ω hY).1 hgood)
      have h2 : 0 < |Y i l - X.1 i l| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min h1 h2)
      exact ⟨m, (X, ⟨Y, hY⟩), ⟨hΩ, hm.le.trans (min_le_left _ _), hm.le.trans (min_le_right _ _)⟩, rfl⟩
    · rintro ⟨m, z, ⟨hΩ, h1, h2⟩, rfl⟩
      have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      refine ⟨z.2.1, z.2.2, hΩ, ?_, ?_⟩
      · exact (good_iff_goodDet_ne_zero Ω z.2.2).2 (abs_pos.1 (hm.trans_le h1))
      · exact sub_ne_zero.1 (abs_pos.1 (hm.trans_le h2))
  rw [hunion]
  exact MeasurableSet.iUnion fun m => ((hK m).isCompact.image continuous_fst).isClosed.measurableSet

/-- A given entry of a random orthogonal matrix is almost surely not zero. -/
theorem rot_haar_entry_eq_zero {n : ℕ} (i k : Fin n)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | (X : Matrix (Fin n) (Fin n) ℝ) i k = 0} = 0 := by
  have hW : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Equiv.swap i k) id ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact rot_rows_orthonormal (Equiv.swap i k) (Equiv.swap i k).injective
      (by rw [Matrix.transpose_one, Matrix.one_mul])
  have hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      Z i k ^ 2 = MvPolynomial.eval (fun a => Z a.1 a.2) p :=
    ⟨MvPolynomial.X (i, k) ^ 2, fun Z => by rw [map_pow, MvPolynomial.eval_X]⟩
  have h := haar_zeros_eq_zero (fun Z : Matrix (Fin n) (Fin n) ℝ => Z i k ^ 2) hpoly 2
    (fun c Z => by
      change (c * Z i k) ^ 2 = c ^ 2 * Z i k ^ 2
      ring)
    (fun e he Z => by
      change (Z * Matrix.diagonal e) i k ^ 2 = Z i k ^ 2
      rw [Matrix.mul_diagonal]
      rcases he k with h | h <;> rw [h] <;> ring)
    _ hW (by
      change (1 : Matrix (Fin n) (Fin n) ℝ) (Equiv.swap i k i) k ^ 2 ≠ 0
      rw [Equiv.swap_apply_left, Matrix.one_apply_eq]
      norm_num) μ
  exact measure_mono_null (fun X (hX : (X : Matrix (Fin n) (Fin n) ℝ) i k = 0) =>
    show (X : Matrix (Fin n) (Fin n) ℝ) i k ^ 2 = 0 by rw [hX]; ring) h

/-- Let `(j, l)`, `(i, k)` and `(j, k)` be revealed, with `i ≠ j`. For almost every orthogonal matrix `X`, no good
orthogonal matrix with the same revealed entries differs from `X` at `(i, l)`. -/
theorem haar_good_alternative_eq_zero {n : ℕ} (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i)
    (hjl : (j, l) ∈ Ω) (hik : (i, k) ∈ Ω) (hjk : (j, k) ∈ Ω)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ Good Ω Y ∧
      Y i l ≠ X.1 i l} = 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨B, hB⟩ : ∃ B : Set (Matrix.orthogonalGroup (Fin n) ℝ),
      B = {X | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ a ∈ Ω, Y a.1 a.2 = X.1 a.1 a.2) ∧ Good Ω Y ∧
        Y i l ≠ X.1 i l} := ⟨_, rfl⟩
  rw [← hB]
  have hBmeas : MeasurableSet B := hB ▸ rot_measurableSet_bad Ω i l
  have hae : ∀ᵐ X ∂μ, ∀ᵐ t : ℝ, rot_R hij t * X ∉ B := by
    have h0 : ∀ᵐ X : Matrix.orthogonalGroup (Fin n) ℝ ∂μ, (X : Matrix (Fin n) (Fin n) ℝ) i k ≠ 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun X hX => ?_) (rot_haar_entry_eq_zero i k μ)
      exact not_not.1 hX
    refine h0.mono fun X hX => ?_
    have hc : {t : ℝ | rot_R hij t * X ∈ B}.Countable := by
      refine (rot_countable_angles Ω hij hjl hik hjk (X : Matrix (Fin n) (Fin n) ℝ) hX).mono fun t ht => ?_
      have h : rot_R hij t * X ∈ B := ht
      rw [hB] at h
      obtain ⟨Y, hY, hΩ, hgood, hne⟩ := h
      rw [rot_R_mul] at hΩ hne
      exact ⟨Y, hY, hΩ, hgood, hne⟩
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) (hc.measure_zero volume)
    exact not_not.1 ht
  have hcont : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × ℝ => rot_R hij z.2 * z.1 :=
    ((rot_continuous_R hij).comp continuous_snd).mul continuous_fst
  have hmeas : MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × ℝ | rot_R hij z.2 * z.1 ∉ B} :=
    (hcont.measurable hBmeas).compl
  have hswap := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ))
    (p := fun X t => rot_R hij t * X ∉ B) hmeas).1 hae
  obtain ⟨t, ht⟩ := hswap.exists
  rw [← measure_preimage_mul μ (rot_R hij t) B]
  refine measure_mono_null (fun X hX => ?_) (ae_iff.1 ht)
  exact not_not_intro hX

end OrthogonalCompletion

end
