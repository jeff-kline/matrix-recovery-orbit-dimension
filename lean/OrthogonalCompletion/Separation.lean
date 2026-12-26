module

public import OrthogonalCompletion.NormalProjection

/-!
# Local uniqueness from the normal projection

If `Y = A + M` and `A` both have orthonormal rows, then `(M * Aᵀ + A * Mᵀ) * A = - M * Mᵀ * A`. So the normal
part of `M` is of second order in `M`. If the compression of the normal projection to the missing positions is
positive definite, then the normal part of a change of the missing entries is of first order.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem proj_abs_le_one {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) (i : Fin p)
    (j : Fin n) : |A i j| ≤ 1 := by
  have h : ∑ l, A i l * A i l = 1 := by
    have h := congrFun (congrFun hA i) i
    rwa [Matrix.one_apply_eq] at h
  have h1 : A i j * A i j ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun l => A i l * A i l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq (by rw [one_pow, sq]; exact h1) zero_le_one

theorem proj_product_le {p n : ℕ} {A M : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) {s ρ : ℝ}
    (hs : 0 ≤ s) (h1 : ∀ i j, |M i j| ≤ s) (h2 : ∀ i j, |M i j| ≤ ρ) (i : Fin p) (j : Fin n) :
    |(M * M.transpose * A) i j| ≤ (p : ℝ) * ((n : ℝ) * (s * ρ)) := by
  have hin : ∀ h : Fin p, |(M * M.transpose) i h| ≤ (n : ℝ) * (s * ρ) := by
    intro h
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => s * ρ) fun l _ => ?_).trans_eq ?_
    · rw [Matrix.transpose_apply, abs_mul]
      exact mul_le_mul (h1 i l) (h2 h l) (abs_nonneg _) hs
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (s * ρ)) fun h _ => ?_).trans_eq ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (proj_abs_le_one hA h j)).trans (hin h)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- If the compression of the normal projection at `A` to the missing positions is positive definite, then the
revealed entries determine `A` locally among the matrices with orthonormal rows. -/
theorem locallyDetermined_of_posDef {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1)
    (Ω : Finset (Fin p × Fin n))
    (hP : ((normalProj A).submatrix (Subtype.val : (Ωᶜ : Finset (Fin p × Fin n)) → Fin p × Fin n)
      Subtype.val).PosDef) :
    LocallyDetermined Ω A := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Ωᶜ : Finset (Fin p × Fin n)) (Ωᶜ : Finset (Fin p × Fin n)) ℝ,
      Q = (normalProj A).submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  rw [← hQ] at hP
  have hinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ∑ a, ∑ b, |Q⁻¹ a b| := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = κ * ((p : ℝ) * n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ mul_nonneg hκ0 (by positivity)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (c + 1) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ by positivity
  refine ⟨ρ, hρ0, fun Y hY hΩ hclose => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin p) (Fin n) ℝ, M = Y - A := ⟨_, rfl⟩
  have hYM : Y = A + M := by rw [hM, add_sub_cancel]
  have hsum : M * A.transpose + A * M.transpose = -(M * M.transpose) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [hYM, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hA] at hY
    refine add_left_cancel (a := (1 : Matrix (Fin p) (Fin p) ℝ)) ?_
    rw [add_zero]
    refine Eq.trans ?_ hY
    abel
  have hMΩ : ∀ a ∈ Ω, M a.1 a.2 = 0 := fun a ha => by rw [hM, Matrix.sub_apply, hΩ a ha, sub_self]
  have hMρ : ∀ i j, |M i j| ≤ ρ := fun i j => by
    rw [hM, Matrix.sub_apply]
    exact (hclose i j).le
  obtain ⟨x, hx⟩ : ∃ x : (Ωᶜ : Finset (Fin p × Fin n)) → ℝ, x = fun a => M a.val.1 a.val.2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ a, |x a| := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Finset.sum_nonneg fun a _ => abs_nonneg _
  have hMs : ∀ i j, |M i j| ≤ s := by
    intro i j
    by_cases h : (i, j) ∈ Ω
    · rw [hMΩ (i, j) h, abs_zero]
      exact hs0
    · have h1 := Finset.single_le_sum (f := fun a => |x a|) (fun a _ => abs_nonneg _)
        (Finset.mem_univ (⟨(i, j), Finset.mem_compl.mpr h⟩ : (Ωᶜ : Finset (Fin p × Fin n))))
      rw [hs]
      simpa only [hx] using h1
  have hQx : ∀ b, |Q.mulVec x b| ≤ (p : ℝ) * ((n : ℝ) * (s * ρ)) := by
    intro b
    have h1 : Q.mulVec x b = (normalProj A).mulVec (fun a => M a.1 a.2) b.val := by
      simp only [Matrix.mulVec, dotProduct, hQ, hx, Matrix.submatrix_apply]
      rw [Finset.sum_coe_sort (Ωᶜ : Finset (Fin p × Fin n)) fun a => normalProj A b.val a * M a.1 a.2]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      rw [Finset.mem_compl, not_not] at ha
      rw [hMΩ a ha, mul_zero]
    have h2 := proj_product_le hA hs0 hMs hMρ b.val.1 b.val.2
    have h3 : 0 ≤ (p : ℝ) * ((n : ℝ) * (s * ρ)) := (abs_nonneg _).trans h2
    rw [h1, normalProj_mulVec, hsum]
    simp only [Matrix.neg_mul, Matrix.neg_apply]
    rw [abs_div, abs_neg, abs_two]
    linarith
  have hxa : ∀ a, |x a| ≤ (∑ b, |Q⁻¹ a b|) * ((p : ℝ) * ((n : ℝ) * (s * ρ))) := by
    intro a
    have h1 : x a = ∑ b, Q⁻¹ a b * Q.mulVec x b := by
      have h : Q⁻¹.mulVec (Q.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      exact (congrFun h a).symm
    rw [h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hQx b) (abs_nonneg _)
  have hss : s ≤ c * ρ * s := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => hxa a
    rw [← hs, ← Finset.sum_mul, ← hκ] at h
    exact h.trans_eq (by rw [hc]; ring)
  have hcρ' : c * ρ < 1 := by
    rw [hρ, mul_one_div, div_lt_one (by positivity)]
    linarith
  have hs1 : s = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hs0
    exact absurd (hss.trans_lt (mul_lt_of_lt_one_left hpos hcρ')) (lt_irrefl _)
  have hM0 : M = 0 := by
    ext i j
    exact abs_nonpos_iff.mp (hs1 ▸ hMs i j)
  rw [hYM, hM0, add_zero]

end OrthogonalCompletion

end
