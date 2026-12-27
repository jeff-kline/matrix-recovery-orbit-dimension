module

public import OrthogonalCompletion.HaarProduct
public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.OrthogonalGroupNull
public import OrthogonalCompletion.RankGram

/-!
# The rank of the revealed entries is maximal almost everywhere
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

theorem gr_inv_coe {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ).transpose := by
  change star (U : Matrix (Fin n) (Fin n) ℝ) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem gr_poly_matrix_mul {σ : Type} {n : ℕ} (A B : (σ → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, refl_IsPoly fun x => A x i j) (hB : ∀ i j, refl_IsPoly fun x => B x i j) (i j : Fin n) :
    refl_IsPoly fun x => (A x * B x) i j := by
  simp only [Matrix.mul_apply]
  exact refl_poly_sum _ fun k => refl_poly_mul (hA _ _) (hB _ _)

/-- If `gr_det I (M Z)` is homogeneous in `Z`, does not change when columns of `Z` change sign, and is nonzero at
some orthogonal matrix, then it is nonzero at `U⁻¹` for almost every `U`. -/
theorem gr_ae_ne_zero {n : ℕ} (I : Finset (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (hMc : Continuous M)
    (hMp : ∀ i j, refl_IsPoly fun z : Fin n × Fin n → ℝ => M (Matrix.of fun k l => z (k, l)) i j)
    (hhom : ∀ (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), M (c • Z) = c • M Z)
    (hsign : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ Z, gr_det I (M (Z * Matrix.diagonal e)) =
      gr_det I (M Z))
    (W : Matrix.orthogonalGroup (Fin n) ℝ) (hW : gr_det I (M (W : Matrix (Fin n) (Fin n) ℝ)) ≠ 0)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ U ∂μ, gr_det I (M ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      gr_det I (M Z) = MvPolynomial.eval (fun a => Z a.1 a.2) p := by
    obtain ⟨p, hp⟩ := gr_poly_det I (fun z : Fin n × Fin n → ℝ => M (Matrix.of fun k l => z (k, l))) hMp
    exact ⟨p, fun Z => hp fun a => Z a.1 a.2⟩
  have h0 := haar_zeros_eq_zero (fun Z => gr_det I (M Z)) hpoly (2 * I.card)
    (fun c Z => by simp only [hhom, gr_det_smul]) hsign (W : Matrix (Fin n) (Fin n) ℝ) W.2 hW μ
  have hs : MeasurableSet {X : Matrix.orthogonalGroup (Fin n) ℝ |
      gr_det I (M (X : Matrix (Fin n) (Fin n) ℝ)) = 0} :=
    (isClosed_eq ((gr_continuous_det I).comp (hMc.comp continuous_subtype_val)) continuous_const).measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact ((measurePreserving_orthogonal_inv μ).measure_preimage hs.nullMeasurableSet).trans h0

/-- For fixed singular values and a fixed set of positions, the rank of the revealed entries on the tangent space
takes its largest value for almost all `U` and `V`. -/
theorem exists_generic_rank {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n))
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∃ r : ℕ, (∀ U V, revealedRank Ω (svdMatrix s U V) ≤ r) ∧
      ∀ᵐ z ∂(μ.prod μ), revealedRank Ω (svdMatrix s z.1 z.2) = r := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let R : Set ℕ := Set.range fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
    revealedRank Ω (svdMatrix s z.1 z.2)
  have hbdd : BddAbove R := by
    refine ⟨Fintype.card Ω, ?_⟩
    rintro _ ⟨z, rfl⟩
    change revealedRank Ω (svdMatrix s z.1 z.2) ≤ _
    rw [gr_revealedRank_eq]
    exact Matrix.rank_le_card_height _
  have hne : R.Nonempty := ⟨_, ⟨(1, 1), rfl⟩⟩
  have hle : ∀ U V, revealedRank Ω (svdMatrix s U V) ≤ sSup R := fun U V => le_csSup hbdd ⟨(U, V), rfl⟩
  refine ⟨sSup R, hle, ?_⟩
  obtain ⟨⟨U₀, V₀⟩, h0⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨I, hI, hcard, hdet⟩ := gr_exists_det_ne_zero Ω (svdMatrix s U₀ V₀)
  have hcard' : I.card = sSup R := hcard.trans h0
  have hU : ∀ᵐ U ∂μ, gr_det I (svdMatrix s U V₀) ≠ 0 := by
    have h := gr_ae_ne_zero I (fun Z => Z.transpose * Matrix.diagonal s *
        (V₀ : Matrix (Fin n) (Fin n) ℝ).transpose)
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const)
      (fun i j => gr_poly_matrix_mul _ _
        (fun i j => gr_poly_matrix_mul _ _ (fun k l => refl_poly_coord (l, k))
          (fun k l => refl_poly_const (Matrix.diagonal s k l)) i j)
        (fun k l => refl_poly_const ((V₀ : Matrix (Fin n) (Fin n) ℝ).transpose k l)) i j)
      (fun c Z => by simp only [Matrix.transpose_smul, Matrix.smul_mul])
      (fun e he Z => by
        have h : (Z * Matrix.diagonal e).transpose * Matrix.diagonal s *
            (V₀ : Matrix (Fin n) (Fin n) ℝ).transpose =
            Matrix.diagonal e * (Z.transpose * Matrix.diagonal s * (V₀ : Matrix (Fin n) (Fin n) ℝ).transpose) := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
        rw [h, gr_det_sign_rows I e he])
      U₀⁻¹ (by
        rw [gr_inv_coe, Matrix.transpose_transpose]
        exact hdet) μ
    refine h.mono fun U hU => ?_
    rw [gr_inv_coe, Matrix.transpose_transpose] at hU
    exact hU
  have hV : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ, gr_det I (svdMatrix s U V₀) ≠ 0 →
      ∀ᵐ V ∂μ, gr_det I (svdMatrix s U V) ≠ 0 := by
    intro U hU0
    have h := gr_ae_ne_zero I (fun Z => (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s * Z)
      (continuous_const.matrix_mul continuous_id)
      (fun i j => gr_poly_matrix_mul _ _
        (fun k l => refl_poly_const (((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal s) k l))
        (fun k l => refl_poly_coord (k, l)) i j)
      (fun c Z => by simp only [Matrix.mul_smul])
      (fun e he Z => by rw [← Matrix.mul_assoc, gr_det_sign_cols I e he])
      V₀⁻¹ (by
        rw [gr_inv_coe]
        exact hU0) μ
    refine h.mono fun V hV => ?_
    rw [gr_inv_coe] at hV
    exact hV
  have hcont : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      svdMatrix s z.1 z.2 :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mul continuous_const).matrix_mul
      (continuous_subtype_val.comp continuous_snd).matrix_transpose
  have hN : MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      gr_det I (svdMatrix s z.1 z.2) = 0} :=
    (isClosed_eq ((gr_continuous_det I).comp hcont) continuous_const).measurableSet
  have h0N : (μ.prod μ) {z | gr_det I (svdMatrix s z.1 z.2) = 0} = 0 := by
    rw [Measure.measure_prod_null hN]
    refine hU.mono fun U hU0 => ?_
    have h := ae_iff.1 (hV U hU0)
    simp only [ne_eq, not_not] at h
    exact h
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h0N
  change gr_det I (svdMatrix s z.1 z.2) = 0
  by_contra hne'
  exact hz (le_antisymm (hle _ _) (hcard' ▸ gr_card_le_of_det_ne_zero I Ω hI _ hne'))

end OrthogonalCompletion

end
