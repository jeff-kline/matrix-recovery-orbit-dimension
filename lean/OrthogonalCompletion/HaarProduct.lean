module

public import OrthogonalCompletion.RandomOrthogonal

/-!
# Products and inverses of random orthogonal matrices

If `U` and `V` are independent random orthogonal matrices, then `U * V⁻¹ = U * Vᵀ` is a random orthogonal matrix, and
so is `U⁻¹ = Uᵀ`. Here a random orthogonal matrix is one whose law is Haar measure.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- If `U` and `V` are independent with law `μ`, then `U * V⁻¹` has law `μ`. -/
theorem measurePreserving_mul_inv {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹)
      (μ.prod μ) μ := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)
  have hf : Measurable
      (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) :=
    (continuous_fst.mul continuous_snd.inv).measurable
  refine ⟨hf, ?_⟩
  have : IsProbabilityMeasure (Measure.map
      (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) (μ.prod μ)) :=
    Measure.isProbabilityMeasure_map hf.aemeasurable
  have : (Measure.map
      (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹)
      (μ.prod μ)).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    have hg : Measurable fun x : Matrix.orthogonalGroup (Fin n) ℝ => g * x := measurable_const_mul g
    have h : (fun x => g * x) ∘
        (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) =
        (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) ∘
          Prod.map (fun x => g * x) id := by
      funext z
      exact (mul_assoc g z.1 z.2⁻¹).symm
    rw [Measure.map_map hg hf, h, ← Measure.map_map hf (hg.prodMap measurable_id),
      ← Measure.map_prod_map μ μ hg measurable_id, map_mul_left_eq_self, Measure.map_id]
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map
    (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) (μ.prod μ)) μ
  have h1 : Measure.haarScalarFactor (Measure.map
      (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹)
      (μ.prod μ)) μ = 1 := by
    have h2 := congrArg (fun m : Measure (Matrix.orthogonalGroup (Fin n) ℝ) => m Set.univ) h
    simp only [Measure.smul_apply, measure_univ] at h2
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h2
    exact_mod_cast h2.symm
  exact h.trans (by rw [h1, one_smul])

/-- If `U` has law `μ`, then `U⁻¹` has law `μ`. -/
theorem measurePreserving_orthogonal_inv {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun U : Matrix.orthogonalGroup (Fin n) ℝ => U⁻¹) μ μ := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hf := measurePreserving_mul_inv μ
  have hfs := hf.comp (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hinv : Measurable fun U : Matrix.orthogonalGroup (Fin n) ℝ => U⁻¹ := continuous_inv.measurable
  refine ⟨hinv, ?_⟩
  have h : (fun U : Matrix.orthogonalGroup (Fin n) ℝ => U⁻¹) ∘
      (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) =
      (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹) ∘
        Prod.swap := by
    funext z
    change (z.1 * z.2⁻¹)⁻¹ = z.2 * z.1⁻¹
    rw [mul_inv_rev, inv_inv]
  calc Measure.map (fun U : Matrix.orthogonalGroup (Fin n) ℝ => U⁻¹) μ
      = Measure.map (fun U : Matrix.orthogonalGroup (Fin n) ℝ => U⁻¹) (Measure.map
          (fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ => z.1 * z.2⁻¹)
          (μ.prod μ)) := by rw [hf.map_eq]
    _ = μ := by rw [Measure.map_map hinv hf.measurable, h, hfs.map_eq]

end OrthogonalCompletion

end
