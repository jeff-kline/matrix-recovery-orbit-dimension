module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A system of quadratic equations has few regular solutions

Let `F` be a map from `ℝ ^ q` to itself whose coordinates are polynomials of degree at most two. For each `b` the number
of solutions of `F x = b` at which the derivative of `F` is invertible is at most `4 ^ q`. This takes the place of Bézout's
theorem. The derivative `J` of a quadratic map is affine and `F y - F x = J ((x + y) / 2) (y - x)`. If `x` and `y` are
different solutions, then `J ((x + y) / 2)` is singular. So the polynomials `y ↦ det J ((x + y) / 2)`, one for each regular
solution `x`, are linearly independent.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The entries of an affine matrix function at a midpoint. -/
theorem qpr_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ) (x y : ι → ℝ)
    (i j : ι) : J (midpoint ℝ x y) i j
      = J ((2 : ℝ)⁻¹ • x) i j + ∑ k, (2 : ℝ)⁻¹ * J.linear (fun l => if k = l then 1 else 0) i j * y k := by
  have hm : midpoint ℝ x y = ((2 : ℝ)⁻¹ • y) +ᵥ ((2 : ℝ)⁻¹ • x) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add, vadd_eq_add, add_comm]
  have hl : J.linear y = ∑ k, y k • J.linear (fun l => if k = l then 1 else 0) :=
    LinearMap.pi_apply_eq_sum_univ J.linear y
  rw [hm, J.map_vadd, map_smul, hl, vadd_eq_add, Matrix.add_apply, add_comm, Matrix.smul_apply,
    Matrix.sum_apply, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The number of exponents of total degree at most `q` in `q` variables is at most `4 ^ q`. -/
theorem qpr_finrank_le (ι : Type*) [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    (v : κ → MvPolynomial ι ℝ) (hv : LinearIndependent ℝ v)
    (hdeg : ∀ a, (v a).totalDegree ≤ Fintype.card ι) : Fintype.card κ ≤ 4 ^ Fintype.card ι := by
  classical
  set q := Fintype.card ι with hq
  set S : Set (ι →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ q} with hS
  have hcard : ∀ m : S, Multiset.card ((Finsupp.toMultiset (m : ι →₀ ℕ)).map some
      + Multiset.replicate (q - Multiset.card (Finsupp.toMultiset (m : ι →₀ ℕ))) none) = q := by
    intro m
    have h : Multiset.card (Finsupp.toMultiset (m : ι →₀ ℕ)) ≤ q := by
      rw [Finsupp.card_toMultiset]
      exact m.2
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  let g : S → Sym (Option ι) q := fun m => ⟨_, hcard m⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    ext i
    have h := congrArg (fun s : Sym (Option ι) q => Multiset.count (some i) (s : Multiset (Option ι))) hab
    have key : ∀ m : S, Multiset.count (some i) (g m : Multiset (Option ι)) = (m : ι →₀ ℕ) i := by
      intro m
      change Multiset.count (some i) ((Finsupp.toMultiset (m : ι →₀ ℕ)).map some
        + Multiset.replicate (q - Multiset.card (Finsupp.toMultiset (m : ι →₀ ℕ))) none) = _
      rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ (Option.some_injective ι),
        Multiset.count_replicate, Finsupp.count_toMultiset]
      simp
    simpa only [key] using h
  have : Fintype S := Fintype.ofInjective g hg
  have hSle : Fintype.card S ≤ 4 ^ q := by
    refine (Fintype.card_le_of_injective g hg).trans ?_
    rw [Sym.card_sym_eq_multichoose, Fintype.card_option, Nat.multichoose_eq, ← hq]
    refine (Nat.choose_le_two_pow _ _).trans ?_
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : Module.Basis S ℝ (MvPolynomial.restrictTotalDegree ι ℝ q) :=
    MvPolynomial.basisRestrictSupport ℝ S
  have : Module.Finite ℝ (MvPolynomial.restrictTotalDegree ι ℝ q) := Module.Finite.of_basis b
  let w : κ → MvPolynomial.restrictTotalDegree ι ℝ q := fun a =>
    ⟨v a, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hdeg a)⟩
  have hw : LinearIndependent ℝ w :=
    LinearIndependent.of_comp (MvPolynomial.restrictTotalDegree ι ℝ q).subtype hv
  have h1 := hw.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at h1
  exact h1.trans hSle

/-- Let `J` be a matrix whose entries are affine functions on `ℝ ^ q`. If `J` is invertible at every point of `A`, and for
any two points `x`, `y` of `A` its value at the midpoint maps `y - x` to zero, then `A` has at most `4 ^ q` points. -/
theorem encard_le_of_midpoint {ι : Type*} [Fintype ι] [DecidableEq ι] (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ)
    (A : Set (ι → ℝ)) (hdet : ∀ x ∈ A, (J x).det ≠ 0)
    (hmid : ∀ x ∈ A, ∀ y ∈ A, (J (midpoint ℝ x y)).mulVec (y - x) = 0) :
    A.encard ≤ 4 ^ Fintype.card ι := by
  classical
  have main : ∀ F : Finset (ι → ℝ), (F : Set (ι → ℝ)) ⊆ A → F.card ≤ 4 ^ Fintype.card ι := by
    intro F hF
    let M : (ι → ℝ) → Matrix ι ι (MvPolynomial ι ℝ) := fun x => Matrix.of fun i j =>
      MvPolynomial.C (J ((2 : ℝ)⁻¹ • x) i j)
        + ∑ k, MvPolynomial.C ((2 : ℝ)⁻¹ * J.linear (fun l => if k = l then 1 else 0) i j) * MvPolynomial.X k
    have heval : ∀ x y, MvPolynomial.eval y (M x).det = (J (midpoint ℝ x y)).det := by
      intro x y
      rw [RingHom.map_det]
      congr 1
      ext i j
      rw [qpr_entry J x y i j]
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hentry : ∀ x i j, (M x i j).totalDegree ≤ 1 := by
      intro x i j
      simp only [M, Matrix.of_apply]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    have hdeg : ∀ x, (M x).det.totalDegree ≤ Fintype.card ι := by
      intro x
      rw [Matrix.det_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
      rw [Units.smul_def]
      refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hentry x (σ i) i).trans ?_
      simp
    have hli : LinearIndependent ℝ fun x : F => (M x.1).det := by
      rw [Fintype.linearIndependent_iff]
      intro c hc y
      have h := congrArg (MvPolynomial.eval y.1) hc
      rw [map_sum, map_zero] at h
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, heval] at h
      rw [Finset.sum_eq_single y] at h
      · rw [midpoint_self] at h
        exact (mul_eq_zero.mp h).resolve_right (hdet _ (hF y.2))
      · intro x _ hxy
        have hne : (y.1 - x.1) ≠ 0 := by
          intro h0
          exact hxy (Subtype.ext (sub_eq_zero.mp h0).symm)
        have h0 : (J (midpoint ℝ x.1 y.1)).det = 0 :=
          Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hmid _ (hF x.2) _ (hF y.2)⟩
        rw [h0, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have := qpr_finrank_le ι (fun x : F => (M x.1).det) hli (fun x => hdeg x.1)
    rwa [Fintype.card_coe] at this
  by_cases hfin : A.Finite
  · have h := main hfin.toFinset (by rw [hfin.coe_toFinset])
    rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast h
  · obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hfin (4 ^ Fintype.card ι + 1)
    have := main F hF
    omega

/-- The number of regular solutions of a square system of quadratic equations. The hypothesis on `F` holds for
polynomials of degree at most two, and `J` is then the derivative of `F`, by `hasFDerivAt_of_midpoint`. -/
theorem encard_regular_solutions_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ) (hF : ∀ x y, F y - F x = (J (midpoint ℝ x y)).mulVec (y - x)) (b : ι → ℝ) :
    {x | F x = b ∧ (J x).det ≠ 0}.encard ≤ 4 ^ Fintype.card ι := by
  refine encard_le_of_midpoint J _ (fun x hx => hx.2) fun x hx y hy => ?_
  rw [← hF, hy.1, hx.1, sub_self]

/-- The matrix `J` is the derivative of `F`. -/
theorem hasFDerivAt_of_midpoint {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (J : (ι → ℝ) →ᵃ[ℝ] Matrix ι ι ℝ) (hF : ∀ x y, F y - F x = (J (midpoint ℝ x y)).mulVec (y - x)) (x : ι → ℝ) :
    HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J x))) x := by
  classical
  refine hasFDerivAt_pi'' fun i => ?_
  have hg : ∀ j, DifferentiableAt ℝ (fun y => J (midpoint ℝ x y) i j) x := by
    intro j
    simp only [qpr_entry J x _ i j]
    fun_prop
  let D := fun j => fderiv ℝ (fun y => J (midpoint ℝ x y) i j) x
  have hD : ∀ j, HasFDerivAt (fun y => J (midpoint ℝ x y) i j) (D j) x := fun j => (hg j).hasFDerivAt
  have hprod : ∀ j, HasFDerivAt (fun y => J (midpoint ℝ x y) i j * (y j - x j))
      (J (midpoint ℝ x x) i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
        + (x j - x j) • D j) x := fun j =>
    (hD j).mul ((hasFDerivAt_apply j x).sub_const (x j))
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hprod j).const_add (F x i)
  have e : (fun y => F y i) = fun y => F x i + ∑ j, J (midpoint ℝ x y) i j * (y j - x j) := by
    funext y
    have h := congrFun (hF x y) i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    ring
  rw [e]
  refine hsum.congr_fderiv ?_
  ext v
  simp [midpoint_self, Matrix.mulVec, dotProduct]

end OrthogonalCompletion

end
