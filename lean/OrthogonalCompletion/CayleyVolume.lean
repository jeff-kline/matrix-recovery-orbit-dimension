module

public import OrthogonalCompletion.CayleyDerivative
public import OrthogonalCompletion.CayleyPath
public import OrthogonalCompletion.DetBound
public import OrthogonalCompletion.HaarAverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Haar measure and volume in the coordinates of the Cayley transform

The entries above the diagonal are coordinates for the skew-symmetric matrices, and the Cayley transform maps these to
orthogonal matrices. The Haar measure of the image of a set is at most `(2 √n) ^ q` times its volume, where
`q = n (n - 1) / 2` is the number of coordinates. The factor `2 ^ q` is harmless in the applications, and the power of
`√n` is the right one.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The positions above the diagonal. -/
abbrev SkewIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The matrix with entries `a` above the diagonal and zeros elsewhere, as a function of the position. -/
def skewExtend (n : ℕ) : (SkewIndex n → ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun a p := if h : p.1 < p.2 then a ⟨p, h⟩ else 0
  map_add' a b := by
    ext p
    by_cases h : p.1 < p.2 <;> simp [h]
  map_smul' c a := by
    ext p
    by_cases h : p.1 < p.2 <;> simp [h]

/-- The Cayley transform `(1 - K) (1 + K)⁻¹`, where `K` is the skew-symmetric matrix with entries `a` above the
diagonal. -/
noncomputable def cayley (n : ℕ) (a : SkewIndex n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  cha_c n (skewExtend n a)

theorem cvl_cayley_continuous (n : ℕ) : Continuous (cayley n) :=
  (cha_c_continuous n).comp (skewExtend n).continuous_of_finiteDimensional

theorem cvl_cayley_injective (n : ℕ) : Function.Injective (cayley n) := by
  intro a b h
  have h1 : cvl_C n a = cvl_C n b := congrArg Subtype.val h
  rw [cvl_C_eq, cvl_C_eq] at h1
  have h2 := cvl_inj _ _ (cvl_K_skew n a) (cvl_K_skew n b) h1
  funext q
  rw [← cvl_K_pos n a q, ← cvl_K_pos n b q, h2]

/-- For a fixed `g`, the coordinates `b` in the cube with `c b * g` in the image of `E`. -/
theorem cvl_fixed {n : ℕ} {E : Set (SkewIndex n → ℝ)} (hE : MeasurableSet E)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    volume {b | b ∈ Set.Icc (fun _ : SkewIndex n => -(1 / √(n : ℝ))) (fun _ => 1 / √(n : ℝ)) ∧
        cayley n b * g ∈ cayley n '' E} ≤
      ENNReal.ofReal (4 ^ Fintype.card (SkewIndex n)) * volume E := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (SkewIndex n → ℝ),
      Q = Set.Icc (fun _ : SkewIndex n => -(1 / √(n : ℝ))) (fun _ => 1 / √(n : ℝ)) := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨S, hS⟩ : ∃ S : Set (SkewIndex n → ℝ),
      S = E ∩ (fun e => cayley n e * g⁻¹) ⁻¹' (cayley n '' Q) := ⟨_, rfl⟩
  have hQc : IsCompact Q := by
    rw [hQ]
    exact isCompact_Icc
  have hSm : MeasurableSet S := by
    rw [hS]
    exact hE.inter (((hQc.image (cvl_cayley_continuous n)).isClosed.preimage
      ((cvl_cayley_continuous n).mul continuous_const)).measurableSet)
  obtain ⟨h, hh⟩ : ∃ h : Matrix (Fin n) (Fin n) ℝ, h = (g⁻¹).1 := ⟨_, rfl⟩
  have hho : h.transpose * h = 1 := by
    rw [hh]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (g⁻¹).2
  have hval : ∀ e b, cayley n b = cayley n e * g⁻¹ → cvl_C n b = cvl_C n e * h := by
    intro e b hb
    rw [hh]
    exact congrArg Subtype.val hb
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (SkewIndex n → ℝ) → SkewIndex n → ℝ, ψ = fun x q => cvl_G n h x q.1.1 q.1.2 := ⟨_, rfl⟩
  have hψb : ∀ e b, cayley n b = cayley n e * g⁻¹ → ψ e = b := by
    intro e b hb
    funext q
    rw [hψ]
    change cvl_G n h e q.1.1 q.1.2 = b q
    rw [cvl_G_eq n h e b (hval e b hb), cvl_K_pos n b q]
  have hsub : {b | b ∈ Q ∧ cayley n b * g ∈ cayley n '' E} ⊆ ψ '' S := by
    rintro b ⟨hbQ, e, he, hce⟩
    have h1 : cayley n b = cayley n e * g⁻¹ := by rw [hce, mul_inv_cancel_right]
    refine ⟨e, ?_, hψb e b h1⟩
    rw [hS]
    exact ⟨he, b, hbQ, h1⟩
  obtain ⟨f', hf'⟩ : ∃ f' : (SkewIndex n → ℝ) → (SkewIndex n → ℝ) →L[ℝ] (SkewIndex n → ℝ),
      f' = fun x => LinearMap.toContinuousLinearMap
        (Matrix.toLin' (cvl_T ((1 + cvl_G n h x) * (1 + cvl_K n x)⁻¹))) := ⟨_, rfl⟩
  have hmem : ∀ e ∈ S, ∃ b ∈ Q, cayley n b = cayley n e * g⁻¹ := by
    intro e he
    rw [hS] at he
    exact he.2
  have hder : ∀ e ∈ S, HasFDerivWithinAt ψ (f' e) S e := by
    intro e he
    obtain ⟨b, _, hb⟩ := hmem e he
    have h1 := cvl_hasFDerivAt n h hho e b (hval e b hb)
    rw [← cvl_G_eq n h e b (hval e b hb)] at h1
    rw [hψ, hf']
    exact h1.hasFDerivWithinAt
  have hbound : ∀ e ∈ S, ENNReal.ofReal |(f' e).det| ≤ ENNReal.ofReal (4 ^ Fintype.card (SkewIndex n)) := by
    intro e he
    obtain ⟨b, hbQ, hb⟩ := hmem e he
    have hr : (0 : ℝ) ≤ 1 / √(n : ℝ) := by positivity
    have hbabs : ∀ q, |b q| ≤ 1 / √(n : ℝ) := by
      intro q
      rw [hQ] at hbQ
      exact abs_le.2 ⟨hbQ.1 q, hbQ.2 q⟩
    have hsq : ∀ i j, cvl_K n b i j ^ 2 ≤ 1 / (n : ℝ) := by
      intro i j
      have h1 := cvl_K_bound n b hr hbabs i j
      have h2 : (1 / √(n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [← h2, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (f' e).det = (cvl_T ((1 + cvl_K n b) * (1 + cvl_K n e)⁻¹)).det := by
      rw [hf', ← cvl_G_eq n h e b (hval e b hb)]
      exact LinearMap.det_toLin' _
    rw [h3]
    exact ENNReal.ofReal_le_ofReal (cvl_T_det _ _ (cvl_K_skew n e) (cvl_K_skew n b) hsq)
  refine (measure_mono hsub).trans ((addHaar_image_le_lintegral_abs_det_fderiv volume hSm hder).trans ?_)
  refine (setLIntegral_mono measurable_const hbound).trans ?_
  rw [setLIntegral_const]
  refine mul_le_mul' le_rfl (measure_mono ?_)
  rw [hS]
  exact Set.inter_subset_left

/-- The Haar measure of the image of a set under the Cayley transform is at most `(2 √n) ^ q` times the volume of the set,
where `q = n (n - 1) / 2`. -/
theorem haar_cayley_image_le {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] {E : Set (SkewIndex n → ℝ)} (hE : MeasurableSet E) :
    μ (cayley n '' E) ≤ ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (SkewIndex n)) * volume E := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : IsEmpty (SkewIndex 0) := ⟨fun p => p.1.1.elim0⟩
    rw [Fintype.card_eq_zero, pow_zero, ENNReal.ofReal_one, one_mul]
    rcases E.eq_empty_or_nonempty with h | h
    · rw [h, Set.image_empty, measure_empty]
      exact zero_le
    · have h1 : volume (Set.univ : Set (SkewIndex 0 → ℝ)) = 1 := by
        rw [← Set.pi_univ Set.univ, volume_pi_pi, Finset.univ_eq_empty, Finset.prod_empty]
      rw [h.eq_univ, h1]
      exact prob_le_one
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hQ : volume (Set.Icc (fun _ : SkewIndex n => -(1 / √(n : ℝ))) (fun _ => 1 / √(n : ℝ))) =
      ENNReal.ofReal ((2 * (1 / √(n : ℝ))) ^ Fintype.card (SkewIndex n)) := by
    rw [Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_pow (by positivity)]
  have hS : MeasurableSet (cayley n '' E) :=
    hE.image_of_continuousOn_injOn (cvl_cayley_continuous n).continuousOn (cvl_cayley_injective n).injOn
  have h1 := measure_mul_haar_le volume μ (cvl_cayley_continuous n).measurable
    (measurableSet_Icc (a := fun _ : SkewIndex n => -(1 / √(n : ℝ))) (b := fun _ => 1 / √(n : ℝ)))
    hS _ (cvl_fixed hE)
  rw [hQ] at h1
  have h2 : ENNReal.ofReal ((√(n : ℝ) / 2) ^ Fintype.card (SkewIndex n)) *
      ENNReal.ofReal ((2 * (1 / √(n : ℝ))) ^ Fintype.card (SkewIndex n)) = 1 := by
    have h3 : √(n : ℝ) / 2 * (2 * (1 / √(n : ℝ))) = 1 := by field_simp
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, h3, one_pow, ENNReal.ofReal_one]
  have h4 : ENNReal.ofReal ((√(n : ℝ) / 2) ^ Fintype.card (SkewIndex n)) *
      ENNReal.ofReal (4 ^ Fintype.card (SkewIndex n)) =
      ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (SkewIndex n)) := by
    have h5 : √(n : ℝ) / 2 * 4 = 2 * √(n : ℝ) := by ring
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, h5]
  have h6 := mul_le_mul' (le_refl (ENNReal.ofReal ((√(n : ℝ) / 2) ^ Fintype.card (SkewIndex n)))) h1
  rw [← mul_assoc, h2, one_mul, ← mul_assoc, h4] at h6
  exact h6

end OrthogonalCompletion

end
