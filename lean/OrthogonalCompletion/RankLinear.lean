module

public import OrthogonalCompletion.OrbitDefs
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Steps for the proof that coordinates of maximal rank do not determine a map of larger rank

Linear algebra, constancy along segments, and a criterion for a set to be null.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- If `π` lowers the rank of `L`, then some vector is killed by `π ∘ L` and not by a coordinate of `L`. -/
theorem rk_exists_direction {P W κ : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] (L : P →ₗ[ℝ] κ → ℝ) (π : (κ → ℝ) →ₗ[ℝ] W)
    (hlt : Module.finrank ℝ ((LinearMap.range L).map π) < Module.finrank ℝ (LinearMap.range L)) :
    ∃ w : P, ∃ k : κ, π (L w) = 0 ∧ L w k = 1 := by
  by_contra hc
  have hinj : Function.Injective (π.domRestrict (LinearMap.range L)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, u, rfl⟩ hy
    have hy' : π (L u) = 0 := hy
    apply Subtype.ext
    change L u = 0
    funext k
    by_contra hk
    have hk' : L u k ≠ 0 := hk
    refine hc ⟨(L u k)⁻¹ • u, k, ?_, ?_⟩
    · rw [map_smul, map_smul, hy', smul_zero]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hk']
  have h := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict] at h
  omega

/-- The coordinates in the image of `π`, together with one further coordinate, are independent. -/
theorem rk_surjective {P W κ : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup W] [Module ℝ W]
    (L : P →ₗ[ℝ] κ → ℝ) (π : (κ → ℝ) →ₗ[ℝ] W) (q : W →ₗ[ℝ] (LinearMap.range L).map π)
    (hq : ∀ y : (LinearMap.range L).map π, q y = y) (w : P) (k : κ) (hw : π (L w) = 0) (hk : L w k = 1) :
    Function.Surjective (((q.comp π).prod (LinearMap.proj k)).comp L) := by
  rintro ⟨y, z⟩
  obtain ⟨v, ⟨u, hu⟩, hv⟩ := y.2
  have hy : π (L u) = (y : W) := by rw [hu]; exact hv
  refine ⟨u + (z - L u k) • w, Prod.ext ?_ ?_⟩
  · change q (π (L (u + (z - L u k) • w))) = y
    rw [map_add, map_smul, map_add, map_smul, hw, smul_zero, add_zero, hy, hq]
  · change L (u + (z - L u k) • w) k = z
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hk, smul_eq_mul, mul_one, add_sub_cancel]

/-- If the range of `A` is no larger than `K` and `q ∘ A` is onto `K`, then `q` is injective on the range of `A`. -/
theorem rk_vanish {P W : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (A : P →ₗ[ℝ] W) (K R : Submodule ℝ W) (q : W →ₗ[ℝ] K)
    (hR : LinearMap.range A ≤ R) (hdim : Module.finrank ℝ R ≤ Module.finrank ℝ K)
    (hsurj : ∀ y : K, ∃ v, q (A v) = y) (u : P) (hu : q (A u) = 0) : A u = 0 := by
  have hmem : ∀ v, A v ∈ R := fun v => hR ⟨v, rfl⟩
  have hs : Function.Surjective (q.domRestrict R) := by
    intro y
    obtain ⟨v, hv⟩ := hsurj y
    exact ⟨⟨A v, hmem v⟩, hv⟩
  have hge : Module.finrank ℝ K ≤ Module.finrank ℝ R := by
    have h := (q.domRestrict R).finrank_range_le
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
    exact h
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hdim hge)).2 hs
  have h0 : (⟨A u, hmem u⟩ : R) = 0 := by
    apply hinj
    rw [map_zero]
    exact hu
  exact congrArg Subtype.val h0

/-- A map whose derivative in the direction `u` vanishes on a ball is constant along segments of direction `u`. -/
theorem rk_const {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : P → W) (h' : P → P →L[ℝ] W) (x₀ : P) (ε : ℝ) (hd : ∀ z ∈ Metric.ball x₀ ε, HasFDerivAt h (h' z) z)
    (x u : P) (hx : x ∈ Metric.ball x₀ ε) (hxu : x + u ∈ Metric.ball x₀ ε)
    (h0 : ∀ z ∈ Metric.ball x₀ ε, h' z u = 0) : h (x + u) = h x := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • u ∈ Metric.ball x₀ ε := fun s hs =>
    (convex_ball x₀ ε).add_smul_mem hx hxu hs
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ => h (x + r • u)) 0 (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hline : HasDerivAt (fun r : ℝ => x + r • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add x
    have hc := (hd _ (hmem s hs)).comp_hasDerivAt s hline
    rw [h0 _ (hmem s hs)] at hc
    exact hc.hasDerivWithinAt
  have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
    (fun _ _ => norm_zero.le) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, one_smul, zero_smul, add_zero] at hb
  exact hb

/-- A measurable set that meets every line of a fixed direction in at most one point is null. -/
theorem rk_null_lines {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure] {S : Set P} (hS : MeasurableSet S)
    (v : P) (h : ∀ (x : P) (s s' : ℝ), x + s • v ∈ S → x + s' • v ∈ S → s = s') : ν S = 0 := by
  have hproper : ProperSpace P := FiniteDimensional.proper ℝ P
  have hae : ∀ᵐ y ∂ν, y ∈ Sᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ P v) volume ν hS.compl (fun y => ?_)
    rw [ae_iff]
    refine Set.Subsingleton.measure_zero (fun s hs s' hs' => ?_) volume
    exact h y s s' (not_not.1 hs) (not_not.1 hs')
  rw [ae_iff] at hae
  refine measure_mono_null (fun y hy => ?_) hae
  exact fun hc => hc hy

end OrthogonalCompletion

end
