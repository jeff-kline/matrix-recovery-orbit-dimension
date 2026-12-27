module

public import OrthogonalCompletion.OrbitChart
public import OrthogonalCompletion.RankLemma
public import OrthogonalCompletion.Impossibility

/-!
# Near a rigid matrix the revealed entries control the others

If the entries at some positions have the same rank as the entries at a larger set of positions, then near this point
the former control the latter.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology

/-- A map with range in `R` is determined by `f` when `f` maps it onto a space of dimension at least that of `R`. -/
theorem loc_vanish {P W K : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup W] [Module ℝ W] [AddCommGroup K]
    [Module ℝ K] [FiniteDimensional ℝ W] [FiniteDimensional ℝ K] (A : P →ₗ[ℝ] W) (R : Submodule ℝ W)
    (f : W →ₗ[ℝ] K) (hR : LinearMap.range A ≤ R) (hdim : Module.finrank ℝ R ≤ Module.finrank ℝ K)
    (hsurj : ∀ y : K, ∃ v, f (A v) = y) (u : P) (hu : f (A u) = 0) : A u = 0 := by
  have hmem : ∀ v, A v ∈ R := fun v => hR ⟨v, rfl⟩
  have hs : Function.Surjective (f.domRestrict R) := by
    intro y
    obtain ⟨v, hv⟩ := hsurj y
    exact ⟨⟨A v, hmem v⟩, hv⟩
  have hge : Module.finrank ℝ K ≤ Module.finrank ℝ R := by
    have h := (f.domRestrict R).finrank_range_le
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
    exact h
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hdim hge)).2 hs
  have h0 : (⟨A u, hmem u⟩ : R) = 0 := by
    apply hinj
    rw [map_zero]
    exact hu
  exact congrArg Subtype.val h0

/-- Let the coordinates of `G` in `Λ` never have rank larger than `r`, and let the coordinates in `Ω ⊆ Λ` have rank
`r` at `t₀`. Then near `t₀` the changes of the coordinates in `Λ` are bounded by those of the coordinates in `Ω`. -/
theorem bound_of_rank_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type*}
    [Fintype κ] (Ω Λ : Finset κ) (hΩ : Ω ⊆ Λ) (G : P → κ → ℝ) (hG : ContDiff ℝ 1 G) (t₀ : P) (r : ℕ)
    (hr : Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)).map
      (LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ))) = r)
    (hmax : ∀ t, Module.finrank ℝ ((LinearMap.range (fderiv ℝ G t : P →ₗ[ℝ] κ → ℝ)).map
      (LinearMap.funLeft ℝ ℝ (Subtype.val : Λ → κ))) ≤ r) :
    ∃ B ∈ 𝓝 t₀, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ B, ∀ t' ∈ B, ∀ ρ : ℝ, 0 ≤ ρ → (∀ a ∈ Ω, |G t a - G t' a| ≤ ρ) →
      ∀ a ∈ Λ, |G t a - G t' a| ≤ L * ρ := by
  classical
  have hproper : ProperSpace P := FiniteDimensional.proper ℝ P
  have hcomplete : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  let π : (κ → ℝ) →ₗ[ℝ] (Ω → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : Ω → κ)
  let πΛ : (κ → ℝ) →ₗ[ℝ] (Λ → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : Λ → κ)
  let ρ' : (Λ → ℝ) →ₗ[ℝ] (Ω → ℝ) := LinearMap.funLeft ℝ ℝ (fun a : Ω => (⟨a.1, hΩ a.2⟩ : Λ))
  let L : P →ₗ[ℝ] κ → ℝ := (fderiv ℝ G t₀ : P →ₗ[ℝ] κ → ℝ)
  let K : Submodule ℝ (Ω → ℝ) := (LinearMap.range L).map π
  have hK : Module.finrank ℝ K = r := hr
  obtain ⟨q, hq⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hqK : ∀ y : K, q y = y := fun y => LinearMap.congr_fun hq y
  let Fc : (κ → ℝ) →L[ℝ] K := LinearMap.toContinuousLinearMap (q.comp π)
  let Mc : P →L[ℝ] K := Fc.comp (fderiv ℝ G t₀)
  have hM : Function.Surjective (Mc : P →ₗ[ℝ] K) := by
    intro y
    obtain ⟨v, ⟨u, hu⟩, hv⟩ := y.2
    refine ⟨u, ?_⟩
    change q (π (L u)) = y
    rw [hu, hv, hqK]
  obtain ⟨σ, hσ⟩ := (Mc : P →ₗ[ℝ] K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hM)
  let σc : K →L[ℝ] P := LinearMap.toContinuousLinearMap σ
  have hMσ : ∀ z, Mc (σc z) = z := fun z => LinearMap.congr_fun hσ z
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
    have hr' : Φ (e.symm x) = x := e.right_inv (hN x hx).1
    have h1 : Mc (Φ (e.symm x)) = Fc (G (e.symm x)) := by
      change Mc (e.symm x + σc (Fc (G (e.symm x)) - Mc (e.symm x))) = _
      rw [map_add, hMσ, add_sub_cancel]
    rw [hr'] at h1
    exact h1.symm
  have hψd : ∀ x ∈ Metric.ball (Φ t₀) ε, HasFDerivAt e.symm (fderiv ℝ e.symm x) x := fun x hx =>
    ((hN x hx).2.differentiableAt one_ne_zero).hasFDerivAt
  let h : P → Λ → ℝ := fun x => πΛ (G (e.symm x))
  let πc : (κ → ℝ) →L[ℝ] (Λ → ℝ) := LinearMap.toContinuousLinearMap πΛ
  let h' : P → P →L[ℝ] (Λ → ℝ) := fun x => πc.comp ((fderiv ℝ G (e.symm x)).comp (fderiv ℝ e.symm x))
  have hhd : ∀ x ∈ Metric.ball (Φ t₀) ε, HasFDerivAt h (h' x) x := fun x hx =>
    πc.hasFDerivAt.comp x ((hGd (e.symm x)).comp x (hψd x hx))
  have hvanish : ∀ z ∈ Metric.ball (Φ t₀) ε, ∀ u, Mc u = 0 → h' z u = 0 := by
    intro z hz u hu
    have h1 : HasFDerivAt (fun y => Fc (G (e.symm y)))
        (Fc.comp ((fderiv ℝ G (e.symm z)).comp (fderiv ℝ e.symm z))) z :=
      Fc.hasFDerivAt.comp z ((hGd (e.symm z)).comp z (hψd z hz))
    have h2 : HasFDerivAt (fun y => Fc (G (e.symm y))) Mc z :=
      Mc.hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hfx)
    have h3 := h1.unique h2
    have h4 : ∀ v, q (ρ' (h' z v)) = Mc v := fun v => DFunLike.congr_fun h3 v
    refine loc_vanish (h' z : P →ₗ[ℝ] (Λ → ℝ))
      ((LinearMap.range (fderiv ℝ G (e.symm z) : P →ₗ[ℝ] κ → ℝ)).map πΛ) (q.comp ρ') ?_
      ((hmax (e.symm z)).trans hK.ge) ?_ u ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, ⟨fderiv ℝ e.symm z v, rfl⟩, rfl⟩
    · intro y
      obtain ⟨v, hv⟩ := hM y
      exact ⟨v, (h4 v).trans hv⟩
    · exact (h4 u).trans hu
  have hconst : ∀ x ∈ Metric.ball (Φ t₀) ε, ∀ x' ∈ Metric.ball (Φ t₀) ε, Mc x = Mc x' → h x' = h x := by
    intro x hx x' hx' h1
    have hu : Mc (x' - x) = 0 := by rw [map_sub, h1, sub_self]
    have hxu : x + (x' - x) = x' := add_sub_cancel x x'
    have hc := rk_const h h' (Φ t₀) ε hhd x (x' - x) hx (by rw [hxu]; exact hx')
      (fun z hz => hvanish z hz _ hu)
    rwa [hxu] at hc
  have hhc : ContDiffAt ℝ 1 h (Φ t₀) :=
    πc.contDiff.contDiffAt.comp (Φ t₀) (hG.contDiffAt.comp (Φ t₀) hψ)
  obtain ⟨C, T, hT, hlip⟩ := hhc.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hT (Metric.ball_mem_nhds (Φ t₀) hε))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + 2 * (‖σc‖ * ‖Mc‖) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ / c := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := hδ' ▸ div_pos hδ hc0
  have hδ'c : δ' * c = δ := by rw [hδ', div_mul_cancel₀ δ hc0.ne']
  have hδ'δ : δ' ≤ δ := by
    refine le_of_le_of_eq (le_mul_of_one_le_right hδ'0.le ?_) hδ'c
    rw [hc]
    exact le_add_of_nonneg_right (by positivity)
  let Qc : (Ω → ℝ) →L[ℝ] K := LinearMap.toContinuousLinearMap q
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (Φ t₀) δ',
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨ht₀, Metric.mem_ball_self hδ'0⟩,
    (C : ℝ) * (‖σc‖ * ‖Qc‖), by positivity, ?_⟩
  intro t ht t' ht' ρ hρ hclose a ha
  obtain ⟨x, hx⟩ : ∃ x, x = e t := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = e t' := ⟨_, rfl⟩
  have hxb : x ∈ Metric.ball (Φ t₀) δ' := hx ▸ ht.2
  have hxb' : x' ∈ Metric.ball (Φ t₀) δ' := hx' ▸ ht'.2
  have hψx : e.symm x = t := by rw [hx]; exact e.left_inv ht.1
  have hψx' : e.symm x' = t' := by rw [hx']; exact e.left_inv ht'.1
  have hin : ∀ y ∈ Metric.ball (Φ t₀) δ', y ∈ T ∩ Metric.ball (Φ t₀) ε := fun y hy =>
    hsub (Metric.ball_subset_ball hδ'δ hy)
  obtain ⟨x'', hx''⟩ : ∃ x'', x'' = x + σc (Mc x' - Mc x) := ⟨_, rfl⟩
  have hMx'' : Mc x'' = Mc x' := by rw [hx'', map_add, hMσ, add_sub_cancel]
  have hstep : ‖σc (Mc x' - Mc x)‖ ≤ ‖σc‖ * ‖Mc x - Mc x'‖ := by
    rw [norm_sub_rev (Mc x)]
    exact σc.le_opNorm _
  have hx''b : x'' ∈ Metric.ball (Φ t₀) δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hxb hxb' ⊢
    have h1 : ‖x' - x‖ ≤ 2 * δ' := by
      have h2 := norm_sub_le (x' - Φ t₀) (x - Φ t₀)
      rw [sub_sub_sub_cancel_right] at h2
      linarith
    have h3 : ‖σc (Mc x' - Mc x)‖ ≤ ‖σc‖ * (‖Mc‖ * (2 * δ')) := by
      refine (σc.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← map_sub]
      exact (Mc.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    have h4 : x'' - Φ t₀ = (x - Φ t₀) + σc (Mc x' - Mc x) := by rw [hx'']; abel
    rw [h4]
    refine (norm_add_le _ _).trans_lt ?_
    have h5 : δ' + ‖σc‖ * (‖Mc‖ * (2 * δ')) = δ := by
      rw [← hδ'c, hc]
      ring
    linarith
  have hx''T := hsub hx''b
  have heq : h x'' = h x' := hconst x' (hin x' hxb').2 x'' hx''T.2 hMx''.symm
  have hxT := hin x hxb
  have hbound : ‖h x - h x'‖ ≤ (C : ℝ) * (‖σc‖ * ‖Mc x - Mc x'‖) := by
    rw [← heq]
    refine (hlip.norm_sub_le hxT.1 hx''T.1).trans (mul_le_mul_of_nonneg_left ?_ C.2)
    have h1 : x - x'' = -σc (Mc x' - Mc x) := by rw [hx'']; abel
    rw [h1, norm_neg]
    exact hstep
  have hM' : ‖Mc x - Mc x'‖ ≤ ‖Qc‖ * ρ := by
    rw [← hfx x hxT.2, ← hfx x' (hin x' hxb').2, hψx, hψx']
    have h1 : Fc (G t) - Fc (G t') = Qc (π (G t) - π (G t')) := by
      rw [map_sub]
      rfl
    rw [h1]
    refine (Qc.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg hρ).2 fun b => ?_
    exact hclose b.1 b.2
  have hfinal : ‖h x - h x'‖ ≤ (C : ℝ) * (‖σc‖ * ‖Qc‖) * ρ := by
    refine hbound.trans ?_
    rw [mul_assoc (C : ℝ), mul_assoc ‖σc‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM' (ContinuousLinearMap.opNorm_nonneg σc)) C.2
  have hcoord := (norm_le_pi_norm (h x - h x') ⟨a, ha⟩).trans hfinal
  have h9 : (h x - h x') ⟨a, ha⟩ = G t a - G t' a := by
    change G (e.symm x) a - G (e.symm x') a = G t a - G t' a
    rw [hψx, hψx']
  rwa [h9, Real.norm_eq_abs] at hcoord

/-- The same for the matrices `U S Vᵀ`. -/
theorem orbit_local_bound {n : ℕ} (s : Fin n → ℝ) (Ω Λ : Finset (Fin n × Fin n)) (hΩ : Ω ⊆ Λ) (r : ℕ)
    (z₀ : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    (hr : revealedRank Ω (svdMatrix s z₀.1 z₀.2) = r) (hmax : ∀ U V, revealedRank Λ (svdMatrix s U V) ≤ r) :
    ∃ B ∈ 𝓝 z₀, ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ B, ∀ z' ∈ B, ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ a ∈ Ω, |svdMatrix s z.1 z.2 a.1 a.2 - svdMatrix s z'.1 z'.2 a.1 a.2| ≤ ρ) →
      ∀ a ∈ Λ, |svdMatrix s z.1 z.2 a.1 a.2 - svdMatrix s z'.1 z'.2 a.1 a.2| ≤ L * ρ := by
  obtain ⟨c, _, hc0, hnbhd, hpath⟩ := exists_orbit_chart n
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = svdMatrix s z₀.1 z₀.2 := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hpath X₀
  have hsvd : ∀ p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ),
      (c p.1 : Matrix (Fin n) (Fin n) ℝ) * X₀ * (c p.2 : Matrix (Fin n) (Fin n) ℝ).transpose =
        svdMatrix s (c p.1 * z₀.1) (c p.2 * z₀.2) := fun p => by rw [hX₀, svdMatrix_mul]
  have hG0 : LinearMap.range (fderiv ℝ (orbitPath c X₀) 0 :
      (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n × Fin n → ℝ) =
        (LinearMap.range (tangentMap X₀)).map (entriesMap n) := by
    refine le_antisymm ((h2 0).trans_eq ?_) h3
    rw [hsvd, Prod.fst_zero, Prod.snd_zero, hc0, one_mul, one_mul, ← hX₀]
  obtain ⟨B, hB, L, hL, hbound⟩ := bound_of_rank_eq Ω Λ hΩ (orbitPath c X₀) h1 0 r
    (by
      rw [hG0, hX₀]
      exact hr)
    (fun t => by
      refine (Submodule.finrank_mono (Submodule.map_mono (h2 t))).trans ?_
      rw [hsvd]
      exact hmax _ _)
  rw [← Prod.mk_zero_zero] at hB
  obtain ⟨B1, hB1, B2, hB2, hBB⟩ := mem_nhds_prod_iff.1 hB
  have hcont : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      ContinuousAt (fun V : Matrix.orthogonalGroup (Fin n) ℝ => V * U⁻¹) U := fun U =>
    (continuous_id.mul continuous_const).continuousAt
  have hmem : ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) (N : Set (Fin n × Fin n → ℝ)), N ∈ 𝓝 0 →
      (fun V : Matrix.orthogonalGroup (Fin n) ℝ => V * U⁻¹) ⁻¹' (c '' N) ∈ 𝓝 U := fun U N hN =>
    (hcont U).preimage_mem_nhds (by
      rw [mul_inv_cancel]
      exact hnbhd N hN)
  refine ⟨_, prod_mem_nhds (hmem z₀.1 B1 hB1) (hmem z₀.2 B2 hB2), L, hL, ?_⟩
  intro z hz z' hz' ρ hρ hclose a ha
  have hlift : ∀ w : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      w ∈ ((fun V : Matrix.orthogonalGroup (Fin n) ℝ => V * z₀.1⁻¹) ⁻¹' (c '' B1)) ×ˢ
        ((fun V : Matrix.orthogonalGroup (Fin n) ℝ => V * z₀.2⁻¹) ⁻¹' (c '' B2)) →
      ∃ p ∈ B, ∀ b : Fin n × Fin n, orbitPath c X₀ p b = svdMatrix s w.1 w.2 b.1 b.2 := by
    intro w hw
    obtain ⟨p1, hp1, e1⟩ := hw.1
    obtain ⟨p2, hp2, e2⟩ := hw.2
    refine ⟨(p1, p2), hBB ⟨hp1, hp2⟩, fun b => ?_⟩
    change ((c p1 : Matrix (Fin n) (Fin n) ℝ) * X₀ * (c p2 : Matrix (Fin n) (Fin n) ℝ).transpose) b.1 b.2 = _
    rw [hsvd (p1, p2)]
    change svdMatrix s (c p1 * z₀.1) (c p2 * z₀.2) b.1 b.2 = _
    rw [e1, e2, inv_mul_cancel_right, inv_mul_cancel_right]
  obtain ⟨p, hp, hpz⟩ := hlift z hz
  obtain ⟨p', hp', hpz'⟩ := hlift z' hz'
  have hfin := hbound p hp p' hp' ρ hρ (fun b hb => by
    rw [hpz, hpz']
    exact hclose b hb) a ha
  rwa [hpz, hpz'] at hfin

end OrthogonalCompletion

end
