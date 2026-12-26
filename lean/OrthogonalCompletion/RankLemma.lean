module

public import OrthogonalCompletion.OrbitDefs
public import OrthogonalCompletion.RankLinear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Coordinates of maximal rank do not determine a map of larger rank

Let `G` be a map from a real vector space to `ℝ ^ κ`, and consider some of its coordinates. If the rank of these
coordinates is as large as possible at a point, and smaller than the rank of `G` there, then near this point no
measurable function computes `G` from these coordinates, except on a set of volume zero. For smooth maps this fails
without the condition of maximal rank.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- Let the coordinates of `G` in `Ω` have maximal rank at `t₀`, and let `G` have larger rank there. Then for every
measurable `g` there is a neighborhood of `t₀` in which `g` computes `G` from these coordinates only on a set of
volume zero. -/
theorem null_of_rank_lt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure] {κ : Type*} [Fintype κ] (Ω : Finset κ)
    (G : P → κ → ℝ) (hG : ContDiff ℝ 1 G) (t₀ : P)
    (hmax : ∀ t, Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t : P →ₗ[ℝ] κ → ℝ)).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))) ≤
      Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))))
    (hlt : Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))) <
      Module.finrank ℝ (LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)))
    (g : (Ω → ℝ) → κ → ℝ) (hg : Measurable g) :
    ∃ B ∈ 𝓝 t₀, ν {t | t ∈ B ∧ g (fun a => G t a.1) = G t} = 0 := by
  classical
  have hproper : ProperSpace P := FiniteDimensional.proper ℝ P
  have hcomplete : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  let π : (κ → ℝ) →ₗ[ℝ] (Ω → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ)
  let L : P →ₗ[ℝ] κ → ℝ := (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)
  let K : Submodule ℝ (Ω → ℝ) := (LinearMap.range L).map π
  obtain ⟨q, hq⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hqK : ∀ y : K, q y = y := fun y => LinearMap.congr_fun hq y
  obtain ⟨w, k, hw0, hw1⟩ := rk_exists_direction L π hlt
  -- The coordinates `Fc ∘ G` consist of the revealed ones and one further coordinate.
  let Fc : (κ → ℝ) →L[ℝ] K × ℝ := LinearMap.toContinuousLinearMap ((q.comp π).prod (LinearMap.proj k))
  let Mc : P →L[ℝ] K × ℝ := Fc.comp (fderiv ℝ G t₀)
  have hM : Function.Surjective (Mc : P →ₗ[ℝ] K × ℝ) := rk_surjective L π q hqK w k hw0 hw1
  obtain ⟨σ, hσ⟩ := (Mc : P →ₗ[ℝ] K × ℝ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hM)
  let σc : K × ℝ →L[ℝ] P := LinearMap.toContinuousLinearMap σ
  have hMσ : ∀ z, Mc (σc z) = z := fun z => LinearMap.congr_fun hσ z
  -- The straightening map.
  let Φ : P → P := fun t => t + σc (Fc (G t) - Mc t)
  have hΦ : ContDiff ℝ 1 Φ := contDiff_id.add (σc.contDiff.comp ((Fc.contDiff.comp hG).sub Mc.contDiff))
  have hGd : ∀ t, HasFDerivAt G (fderiv ℝ G t) t := fun t => (hG.differentiable one_ne_zero t).hasFDerivAt
  have hder : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) t₀ := by
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) t₀).add
      (σc.hasFDerivAt.comp t₀ ((Fc.hasFDerivAt.comp t₀ (hGd t₀)).sub Mc.hasFDerivAt))
    have h0 : Fc.comp (fderiv ℝ G t₀) - Mc = 0 := sub_self Mc
    rw [h0, ContinuousLinearMap.comp_zero, add_zero] at h2
    exact h2
  have hΦa : ContDiffAt ℝ 1 Φ t₀ := hΦ.contDiffAt
  let e := hΦa.toOpenPartialHomeomorph Φ hder one_ne_zero
  have ht₀ : t₀ ∈ e.source := hΦa.mem_toOpenPartialHomeomorph_source hder one_ne_zero
  have hx₀ : Φ t₀ ∈ e.target := hΦa.image_mem_toOpenPartialHomeomorph_target hder one_ne_zero
  have hψ : ContDiffAt ℝ 1 e.symm (Φ t₀) := hΦa.to_localInverse hder one_ne_zero
  have hev : ∀ᶠ x in 𝓝 (Φ t₀), x ∈ e.target ∧ ContDiffAt ℝ 1 e.symm x :=
    Filter.Eventually.and (e.open_target.mem_nhds hx₀) (hψ.eventually (by simp))
  obtain ⟨ε, hε, hN⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hfx : ∀ x ∈ Metric.ball (Φ t₀) ε, Fc (G (e.symm x)) = Mc x := by
    intro x hx
    have hr : Φ (e.symm x) = x := e.right_inv (hN x hx).1
    have h1 : Mc (Φ (e.symm x)) = Fc (G (e.symm x)) := by
      change Mc (e.symm x + σc (Fc (G (e.symm x)) - Mc (e.symm x))) = _
      rw [map_add, hMσ, add_sub_cancel]
    rw [hr] at h1
    exact h1.symm
  have hψd : ∀ x ∈ Metric.ball (Φ t₀) ε, HasFDerivAt e.symm (fderiv ℝ e.symm x) x := fun x hx =>
    ((hN x hx).2.differentiableAt one_ne_zero).hasFDerivAt
  -- The revealed coordinates in the new variables.
  let h : P → Ω → ℝ := fun x => π (G (e.symm x))
  let πc : (κ → ℝ) →L[ℝ] (Ω → ℝ) := LinearMap.toContinuousLinearMap π
  let h' : P → P →L[ℝ] (Ω → ℝ) := fun x => πc.comp ((fderiv ℝ G (e.symm x)).comp (fderiv ℝ e.symm x))
  have hhd : ∀ x ∈ Metric.ball (Φ t₀) ε, HasFDerivAt h (h' x) x := fun x hx =>
    πc.hasFDerivAt.comp x ((hGd (e.symm x)).comp x (hψd x hx))
  have hvanish : ∀ z ∈ Metric.ball (Φ t₀) ε, ∀ u, (Mc u).1 = 0 → h' z u = 0 := by
    intro z hz u hu
    have h1 : HasFDerivAt (fun y => Fc (G (e.symm y)))
        (Fc.comp ((fderiv ℝ G (e.symm z)).comp (fderiv ℝ e.symm z))) z :=
      Fc.hasFDerivAt.comp z ((hGd (e.symm z)).comp z (hψd z hz))
    have h2 : HasFDerivAt (fun y => Fc (G (e.symm y))) Mc z :=
      Mc.hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hfx)
    have h3 := h1.unique h2
    have h4 : ∀ v, q (h' z v) = (Mc v).1 := fun v =>
      congrArg Prod.fst (DFunLike.congr_fun h3 v)
    refine rk_vanish (h' z : P →ₗ[ℝ] (Ω → ℝ)) K
      ((LinearMap.range (fderiv ℝ G (e.symm z) : P →ₗ[ℝ] κ → ℝ)).map π) q ?_ (hmax (e.symm z)) ?_ u ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, ⟨fderiv ℝ e.symm z v, rfl⟩, rfl⟩
    · intro y
      obtain ⟨v, hv⟩ := hM (y, 0)
      have hv' : Mc v = (y, 0) := hv
      refine ⟨v, ?_⟩
      change q (h' z v) = y
      rw [h4, hv']
    · change q (h' z u) = 0
      rw [h4, hu]
  have hconst : ∀ x ∈ Metric.ball (Φ t₀) ε, ∀ x' ∈ Metric.ball (Φ t₀) ε, (Mc x).1 = (Mc x').1 → h x' = h x := by
    intro x hx x' hx' h1
    have hu : (Mc (x' - x)).1 = 0 := by rw [map_sub, Prod.fst_sub, h1, sub_self]
    have hxu : x + (x' - x) = x' := add_sub_cancel x x'
    have hc := rk_const h h' (Φ t₀) ε hhd x (x' - x) hx (by rw [hxu]; exact hx')
      (fun z hz => hvanish z hz _ hu)
    rwa [hxu] at hc
  -- The set on which `g` is right, in the new variables.
  let S : Set P := {x | x ∈ Metric.ball (Φ t₀) ε ∧ g (h x) k = (Mc x).2}
  have hSm : MeasurableSet S := by
    let φ : P → Ω → ℝ := (Metric.ball (Φ t₀) ε).piecewise h (fun _ => 0)
    have hφ : Measurable φ :=
      ContinuousOn.measurable_piecewise (fun x hx => (hhd x hx).continuousAt.continuousWithinAt)
        continuousOn_const measurableSet_ball
    have hS' : S = Metric.ball (Φ t₀) ε ∩ {x | g (φ x) k = (Mc x).2} := by
      ext x
      refine and_congr_right (fun hx => ?_)
      have h1 : φ x = h x := Set.piecewise_eq_of_mem _ _ _ hx
      change g (h x) k = (Mc x).2 ↔ g (φ x) k = (Mc x).2
      rw [h1]
    rw [hS']
    exact measurableSet_ball.inter (measurableSet_eq_fun ((measurable_pi_apply k).comp (hg.comp hφ))
      (continuous_snd.comp Mc.continuous).measurable)
  have hS0 : ν S = 0 := by
    refine rk_null_lines ν hSm (σc (0, 1)) (fun x s s' hs hs' => ?_)
    have hMs : ∀ r : ℝ, Mc (x + r • σc (0, 1)) = ((Mc x).1, (Mc x).2 + r) := by
      intro r
      rw [map_add, map_smul, hMσ]
      exact Prod.ext (by simp) (by simp)
    have h1 : h (x + s' • σc (0, 1)) = h (x + s • σc (0, 1)) :=
      hconst _ hs.1 _ hs'.1 (by rw [hMs, hMs])
    have h2 := hs'.2
    rw [h1, hs.2, hMs, hMs] at h2
    exact add_left_cancel h2
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (Φ t₀) ε,
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨ht₀, Metric.mem_ball_self hε⟩, ?_⟩
  have hnull : ν (e.symm '' S) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero ν
      (fun x hx => ((hN x hx.1).2.differentiableAt one_ne_zero).differentiableWithinAt) hS0
  refine measure_mono_null (fun t ht => ?_) hnull
  obtain ⟨⟨hts, htN⟩, htg⟩ := ht
  have hl : e.symm (e t) = t := e.left_inv hts
  refine ⟨e t, ⟨htN, ?_⟩, hl⟩
  change g (π (G (e.symm (e t)))) k = (Mc (e t)).2
  rw [← hfx (e t) htN, hl]
  exact congrFun htg k

end OrthogonalCompletion

end
