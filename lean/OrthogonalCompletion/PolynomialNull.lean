module

public import OrthogonalCompletion.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The zero set of a nonzero polynomial is a null set
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The case of the variables `Fin n`, by induction on `n`. -/
theorem poly_volume_zeros_fin : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
    volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have h := MvPolynomial.eq_C_of_isEmpty p
    have hc : p.coeff 0 ≠ 0 := fun h0 => hp (h.trans (by rw [h0, map_zero]))
    have hS : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hx' : MvPolynomial.eval x p = 0 := hx
      rw [h, MvPolynomial.eval_C] at hx'
      exact hc hx'
    rw [hS, measure_empty]
  | succ n ih =>
    intro p hp
    have hq : MvPolynomial.finSuccEquiv ℝ n p ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ n).injective).2 hp
    obtain ⟨i, hi⟩ : ∃ i, (MvPolynomial.finSuccEquiv ℝ n p).coeff i ≠ 0 :=
      not_forall.1 fun h => hq (Polynomial.ext fun i => by rw [h i, Polynomial.coeff_zero])
    have hae : ∀ᵐ s : Fin n → ℝ,
        MvPolynomial.eval s ((MvPolynomial.finSuccEquiv ℝ n p).coeff i) ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using ih _ hi
    have hT : MeasurableSet {z : ℝ × (Fin n → ℝ) |
        MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) p = 0} :=
      (isClosed_eq ((MvPolynomial.continuous_eval p).comp
        (continuous_fst.finCons continuous_snd)) continuous_const).measurableSet
    have hpre : {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹'
          {z : ℝ × (Fin n → ℝ) |
            MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) p = 0} := by
      ext x
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he
      have hx : Fin.insertNth (α := fun _ => ℝ) 0 (e x).1 (e x).2 = x := e.symm_apply_apply x
      rw [Fin.insertNth_zero'] at hx
      change MvPolynomial.eval x p = 0 ↔
        MvPolynomial.eval (Fin.cons (e x).1 (e x).2 : Fin (n + 1) → ℝ) p = 0
      rw [hx]
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [hpre, hmp.measure_preimage hT.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm hT]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hae] with s hs
    have hmap : Polynomial.map (MvPolynomial.eval s) (MvPolynomial.finSuccEquiv ℝ n p) ≠ 0 := by
      intro h
      apply hs
      have := congrArg (fun r : Polynomial ℝ => r.coeff i) h
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using this
    refine measure_mono_null ?_ ((Polynomial.finite_setOfPred_isRoot hmap).measure_zero volume)
    intro y hy
    have hy' : MvPolynomial.eval (Fin.cons y s : Fin (n + 1) → ℝ) p = 0 := hy
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at hy'
    exact hy'

/-- The zeros of a nonzero real polynomial in finitely many variables form a set of Lebesgue measure zero. -/
theorem volume_zeros_eq_zero {σ : Type} [Fintype σ] (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    volume {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  set f := Fintype.equivFin σ with hf
  have hq : MvPolynomial.rename f p ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective f f.injective)).2 hp
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) f with he
  have hT : MeasurableSet {y : Fin (Fintype.card σ) → ℝ |
      MvPolynomial.eval y (MvPolynomial.rename f p) = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).measurableSet
  have hpre : {x : σ → ℝ | MvPolynomial.eval x p = 0} =
      e ⁻¹' {y : Fin (Fintype.card σ) → ℝ |
        MvPolynomial.eval y (MvPolynomial.rename f p) = 0} := by
    ext x
    have hx : (e x) ∘ f = x :=
      funext fun i => MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (Fintype.card σ) => ℝ) f x i
    change MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval (e x) (MvPolynomial.rename f p) = 0
    rw [MvPolynomial.eval_rename, hx]
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) f
  rw [hpre, hmp.measure_preimage hT.nullMeasurableSet]
  exact poly_volume_zeros_fin _ _ hq

end OrthogonalCompletion

end
