module

public import OrthogonalCompletion.PolynomialNull
public import OrthogonalCompletion.RandomOrthogonal
public import OrthogonalCompletion.Reflections

/-!
# Null sets on the orthogonal group

A polynomial condition that holds for one orthogonal matrix holds for almost every orthogonal matrix, if the
polynomial is homogeneous and does not change when columns change sign. The proof uses products of reflections.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- A function of finitely many real variables given by a polynomial. -/
def refl_IsPoly {σ : Type} (g : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, ∀ x, g x = MvPolynomial.eval x p

theorem refl_poly_const {σ : Type} (c : ℝ) : refl_IsPoly fun _ : σ → ℝ => c :=
  ⟨MvPolynomial.C c, fun x => by rw [MvPolynomial.eval_C]⟩

theorem refl_poly_coord {σ : Type} (i : σ) : refl_IsPoly fun x : σ → ℝ => x i :=
  ⟨MvPolynomial.X i, fun x => by rw [MvPolynomial.eval_X]⟩

theorem refl_poly_sub {σ : Type} {g h : (σ → ℝ) → ℝ} (hg : refl_IsPoly g) (hh : refl_IsPoly h) :
    refl_IsPoly fun x => g x - h x := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p - q, fun x => by simp only [map_sub, hp, hq]⟩

theorem refl_poly_mul {σ : Type} {g h : (σ → ℝ) → ℝ} (hg : refl_IsPoly g) (hh : refl_IsPoly h) :
    refl_IsPoly fun x => g x * h x := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p * q, fun x => by simp only [map_mul, hp, hq]⟩

theorem refl_poly_sum {σ ι : Type} (t : Finset ι) {g : ι → (σ → ℝ) → ℝ} (hg : ∀ i, refl_IsPoly (g i)) :
    refl_IsPoly fun x => ∑ i ∈ t, g i x := by
  choose p hp using hg
  exact ⟨∑ i ∈ t, p i, fun x => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hp i x⟩

theorem refl_poly_prod {σ ι : Type} (t : Finset ι) {g : ι → (σ → ℝ) → ℝ} (hg : ∀ i, refl_IsPoly (g i)) :
    refl_IsPoly fun x => ∏ i ∈ t, g i x := by
  choose p hp using hg
  exact ⟨∏ i ∈ t, p i, fun x => by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => hp i x⟩

theorem refl_poly_comp {σ τ : Type} {g : (τ → ℝ) → ℝ} (hg : refl_IsPoly g) {h : τ → (σ → ℝ) → ℝ}
    (hh : ∀ i, refl_IsPoly (h i)) : refl_IsPoly fun x => g fun i => h i x := by
  obtain ⟨p, hp⟩ := hg
  choose q hq using hh
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C q p, fun x => ?_⟩
  change g (fun i => h i x) = _
  rw [hp, ← MvPolynomial.eval_assoc]
  have h' : (fun i => h i x) = (MvPolynomial.eval x ∘ q) := funext fun i => hq i x
  rw [h']

/-- The `i`-th of the `n` vectors stored in `v`. -/
def refl_vec {n : ℕ} (v : Fin n × Fin n → ℝ) (i : Fin n) : Fin n → ℝ := fun a => v (i, a)

/-- The product of the unnormalised reflections given by `v`, applied to `X`. -/
def refl_M {n : ℕ} (v : Fin n × Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((List.ofFn (refl_vec v)).map refl_N).prod * X

/-- The product of the squared lengths of the vectors in `v`. -/
def refl_c {n : ℕ} (v : Fin n × Fin n → ℝ) : ℝ := ∏ i, refl_s (refl_vec v i)

theorem refl_poly_list {σ : Type} {n : ℕ} (l : List ((σ → ℝ) → Matrix (Fin n) (Fin n) ℝ))
    (hl : ∀ A ∈ l, ∀ i j, refl_IsPoly fun x => A x i j) (i j : Fin n) :
    refl_IsPoly fun x => (l.map fun A => A x).prod i j := by
  induction l generalizing i j with
  | nil => exact refl_poly_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  | cons A l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact refl_poly_sum _ fun k => refl_poly_mul (hl A List.mem_cons_self i k)
      (ih (fun B hB => hl B (List.mem_cons_of_mem _ hB)) k j)

theorem refl_poly_s {n : ℕ} (k : Fin n) :
    refl_IsPoly fun v : Fin n × Fin n → ℝ => refl_s (refl_vec v k) := by
  have h : (fun v : Fin n × Fin n → ℝ => refl_s (refl_vec v k)) = fun v => ∑ a, v (k, a) * v (k, a) := rfl
  rw [h]
  exact refl_poly_sum Finset.univ fun a => refl_poly_mul (refl_poly_coord (k, a)) (refl_poly_coord (k, a))

theorem refl_poly_c {n : ℕ} : refl_IsPoly fun v : Fin n × Fin n → ℝ => refl_c v :=
  refl_poly_prod Finset.univ fun k => refl_poly_s k

theorem refl_poly_N {n : ℕ} (k i j : Fin n) :
    refl_IsPoly fun v : Fin n × Fin n → ℝ => refl_N (refl_vec v k) i j := by
  have h : (fun v : Fin n × Fin n → ℝ => refl_N (refl_vec v k) i j) = fun v =>
      refl_s (refl_vec v k) * (1 : Matrix (Fin n) (Fin n) ℝ) i j - 2 * (v (k, i) * v (k, j)) := rfl
  rw [h]
  exact refl_poly_sub (refl_poly_mul (refl_poly_s k) (refl_poly_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)))
    (refl_poly_mul (refl_poly_const 2)
      (refl_poly_mul (refl_poly_coord (k, i)) (refl_poly_coord (k, j))))

theorem refl_poly_M {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    refl_IsPoly fun v => refl_M v X i j := by
  have h : ∀ i k : Fin n, refl_IsPoly fun v : Fin n × Fin n → ℝ =>
      ((List.ofFn (refl_vec v)).map refl_N).prod i k := by
    intro i k
    have hl := refl_poly_list
      (List.ofFn fun m : Fin n => fun v : Fin n × Fin n → ℝ => refl_N (refl_vec v m))
      (fun A hA a b => by
        obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hA
        exact refl_poly_N m a b) i k
    simp only [List.map_ofFn] at hl ⊢
    exact hl
  simp only [refl_M, Matrix.mul_apply]
  exact refl_poly_sum _ fun k => refl_poly_mul (h i k) (refl_poly_const (X k j))

theorem refl_M_eq {n : ℕ} (v : Fin n × Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (hv : ∀ x ∈ List.ofFn (refl_vec v), refl_s x ≠ 0) :
    refl_M v X = refl_c v • (((List.ofFn (refl_vec v)).map refl_H).prod * X) := by
  have hc : ((List.ofFn (refl_vec v)).map refl_s).prod = refl_c v := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [refl_M, refl_list_prod _ hv, hc, Matrix.smul_mul]

theorem refl_exists {n : ℕ} {X W : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (d : ℕ) (hhom : ∀ (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), f (c • Z) = c ^ d * f Z)
    (hsign : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ Z, f (Z * Matrix.diagonal e) = f Z)
    (hfW : f W ≠ 0) : ∃ v : Fin n × Fin n → ℝ, refl_c v * f (refl_M v X) ≠ 0 := by
  obtain ⟨l, hlen, hl, e, he, heq⟩ := refl_transitive hX hW
  let v : Fin n × Fin n → ℝ := fun a => (l[a.1.val]'(by rw [hlen]; exact a.1.isLt)) a.2
  have hv : List.ofFn (refl_vec v) = l :=
    List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h1 h2 => by
      rw [List.getElem_ofFn]
      rfl
  have hl' : ∀ x ∈ List.ofFn (refl_vec v), refl_s x ≠ 0 := by
    rw [hv]
    exact hl
  have hc : refl_c v ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => hl' _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  refine ⟨v, mul_ne_zero hc ?_⟩
  rw [refl_M_eq v X hl', hv, heq, hhom, hsign e he]
  exact mul_ne_zero (pow_ne_zero _ hc) hfW

/-- Let `f` be a homogeneous polynomial in the entries of a matrix that does not change when columns change sign.
If `f` is not zero at some orthogonal matrix, then its zeros among the orthogonal matrices have Haar measure
zero. -/
theorem haar_zeros_eq_zero {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z, f Z = MvPolynomial.eval (fun a => Z a.1 a.2) p)
    (d : ℕ) (hhom : ∀ (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), f (c • Z) = c ^ d * f Z)
    (hsign : ∀ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) → ∀ Z, f (Z * Matrix.diagonal e) = f Z)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hfW : f W ≠ 0)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ {X | f (X : Matrix (Fin n) (Fin n) ℝ) = 0} = 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hfpoly : refl_IsPoly fun z : Fin n × Fin n → ℝ => f (Matrix.of fun i j => z (i, j)) := by
    obtain ⟨p, hp⟩ := hpoly
    exact ⟨p, fun z => hp _⟩
  have hfcont : Continuous f := by
    obtain ⟨p, hp⟩ := hpoly
    rw [funext hp]
    exact (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun a => (continuous_apply a.2).comp (continuous_apply a.1))
  have hae : ∀ X : Matrix.orthogonalGroup (Fin n) ℝ, ∀ᵐ v : Fin n × Fin n → ℝ,
      refl_c v * f (refl_M v (X : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := by
    intro X
    have hfM : refl_IsPoly fun v : Fin n × Fin n → ℝ => f (refl_M v (X : Matrix (Fin n) (Fin n) ℝ)) :=
      refl_poly_comp hfpoly (h := fun a v => refl_M v (X : Matrix (Fin n) (Fin n) ℝ) a.1 a.2)
        fun a => refl_poly_M (X : Matrix (Fin n) (Fin n) ℝ) a.1 a.2
    have hg : refl_IsPoly fun v : Fin n × Fin n → ℝ =>
        refl_c v * f (refl_M v (X : Matrix (Fin n) (Fin n) ℝ)) := refl_poly_mul refl_poly_c hfM
    obtain ⟨q, hq⟩ := hg
    obtain ⟨v, hv⟩ := refl_exists X.2 hW f d hhom hsign hfW
    have hq0 : q ≠ 0 := fun h => by
      apply hv
      exact (hq v).trans (by rw [h, map_zero])
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (volume_zeros_eq_zero q hq0)
    change MvPolynomial.eval w q = 0
    rw [← hq w]
    exact not_not.1 hw
  have hNcont : ∀ k : Fin n, Continuous fun v : Fin n × Fin n → ℝ => refl_N (refl_vec v k) := by
    intro k
    refine continuous_matrix fun i j => ?_
    obtain ⟨q, hq⟩ := refl_poly_N k i j
    rw [funext hq]
    exact MvPolynomial.continuous_eval q
  have hccont : Continuous fun v : Fin n × Fin n → ℝ => refl_c v := by
    obtain ⟨q, hq⟩ := refl_poly_c (n := n)
    rw [funext hq]
    exact MvPolynomial.continuous_eval q
  have hMcont : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n × Fin n → ℝ) =>
      refl_M z.2 (z.1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h : Continuous fun v : Fin n × Fin n → ℝ => ((List.ofFn (refl_vec v)).map refl_N).prod := by
      have h' := continuous_list_prod (f := fun (k : Fin n) (v : Fin n × Fin n → ℝ) => refl_N (refl_vec v k))
        (List.finRange n) fun k _ => hNcont k
      simp only [List.ofFn_eq_map, List.map_map]
      exact h'
    exact (h.comp continuous_snd).matrix_mul (continuous_subtype_val.comp continuous_fst)
  have hmeas : MeasurableSet {z : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n × Fin n → ℝ) |
      refl_c z.2 * f (refl_M z.2 (z.1 : Matrix (Fin n) (Fin n) ℝ)) ≠ 0} :=
    (isOpen_ne_fun ((hccont.comp continuous_snd).mul (hfcont.comp hMcont)) continuous_const).measurableSet
  have hswap := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (Fin n × Fin n → ℝ)))
    (p := fun X v => refl_c v * f (refl_M v (X : Matrix (Fin n) (Fin n) ℝ)) ≠ 0) hmeas).1
    (Filter.Eventually.of_forall hae)
  obtain ⟨v, hv⟩ := hswap.exists
  obtain ⟨X₀, hX₀⟩ := hv.exists
  have hc : refl_c v ≠ 0 := left_ne_zero_of_mul hX₀
  have hl : ∀ x ∈ List.ofFn (refl_vec v), refl_s x ≠ 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Finset.prod_ne_zero_iff.1 hc i (Finset.mem_univ i)
  let U : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨((List.ofFn (refl_vec v)).map refl_H).prod, refl_list_mem _ hl⟩
  rw [← measure_preimage_mul μ U]
  refine measure_mono_null (fun X hX => ?_) (ae_iff.1 hv)
  have h0 : f ((U : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ)) = 0 := hX
  intro hne
  apply hne
  have hU : (U : Matrix (Fin n) (Fin n) ℝ) = ((List.ofFn (refl_vec v)).map refl_H).prod := rfl
  rw [refl_M_eq v _ hl, hhom, ← hU, h0, mul_zero, mul_zero]

end OrthogonalCompletion

end
