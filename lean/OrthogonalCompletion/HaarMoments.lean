module

public import OrthogonalCompletion.FastDirections
public import OrthogonalCompletion.HaarProduct
public import OrthogonalCompletion.PlaneRotation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Random orthogonal matrices are spread out

Let `U` and `V` be independent random orthogonal matrices. Every block of their columns is spread evenly over the rows, up
to an error `n ^ (-2/5)`, except with probability at most a constant over `n`. The proof uses the invariance of Haar
measure under rotations of two columns, which gives recursions for the moments.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The entry `(m, a)` of an orthogonal matrix, as a function of the matrix. -/
def hmo_x {n : ℕ} (a m : Fin n) (X : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ := (X : Matrix (Fin n) (Fin n) ℝ) m a

@[fun_prop]
theorem hmo_continuous_x {n : ℕ} (a m : Fin n) : Continuous (hmo_x a m) :=
  continuous_subtype_val.matrix_elem m a

theorem hmo_integrable {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral of a derivative along a rotation vanishes. -/
theorem hmo_integral_eq_zero {n : ℕ} {i j : Fin n} (hij : j ≠ i)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (F F1 : Matrix.orthogonalGroup (Fin n) ℝ → ℝ) (hF : Continuous F) (hF1 : Continuous F1)
    (h : ∀ X t, HasDerivAt (fun t => F (rot_R hij t * X)) (F1 (rot_R hij t * X)) t) :
    ∫ X, F1 X ∂μ = 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.1 (isCompact_orthogonalGroup n)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hF1.continuousOn (s := (Set.univ : Set (Matrix.orthogonalGroup (Fin n) ℝ))))
  have hmul : ∀ t, Continuous fun X : Matrix.orthogonalGroup (Fin n) ℝ => rot_R hij t * X :=
    fun t => continuous_const.mul continuous_id
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t X => F (rot_R hij t * X)) (F' := fun t X => F1 (rot_R hij t * X)) (x₀ := (0 : ℝ))
    (s := Set.univ) (bound := fun _ => M) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hF.comp (hmul t)).aestronglyMeasurable)
    (hmo_integrable μ (hF.comp (hmul 0))) (hF1.comp (hmul 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X t _ => hM _ (Set.mem_univ _)) (integrable_const M)
    (Filter.Eventually.of_forall fun X t _ => h X t)
  have hconst : (fun t => ∫ X, F (rot_R hij t * X) ∂μ) = fun _ => ∫ X, F X ∂μ :=
    funext fun t => integral_mul_left_eq_self F (rot_R hij t)
  have h0 := hD.2
  rw [hconst] at h0
  have h1 : ∫ X, F1 (rot_R hij 0 * X) ∂μ = 0 := h0.unique (hasDerivAt_const _ _)
  rwa [integral_mul_left_eq_self F1 (rot_R hij 0)] at h1

/-- The derivative of an entry along the rotation in the rows `i` and `j`. -/
theorem hmo_deriv_x {n : ℕ} {i j : Fin n} (hij : j ≠ i) (X : Matrix.orthogonalGroup (Fin n) ℝ) (a m : Fin n)
    (t : ℝ) : HasDerivAt (fun t => hmo_x a m (rot_R hij t * X))
      (if m = i then -hmo_x a j (rot_R hij t * X) else if m = j then hmo_x a i (rot_R hij t * X) else 0) t := by
  simp only [hmo_x, rot_R_mul]
  by_cases hmi : m = i
  · simp only [hmi, ↓reduceIte, rot_act_i, rot_act_j hij]
    have h := ((Real.hasDerivAt_cos t).mul_const ((X : Matrix (Fin n) (Fin n) ℝ) i a)).sub
      ((Real.hasDerivAt_sin t).mul_const ((X : Matrix (Fin n) (Fin n) ℝ) j a))
    exact h.congr_deriv (by ring)
  · by_cases hmj : m = j
    · simp only [hmj, hij, ↓reduceIte, rot_act_i, rot_act_j hij]
      have h := ((Real.hasDerivAt_sin t).mul_const ((X : Matrix (Fin n) (Fin n) ℝ) i a)).add
        ((Real.hasDerivAt_cos t).mul_const ((X : Matrix (Fin n) (Fin n) ℝ) j a))
      exact h.congr_deriv (by ring)
    · simp only [hmi, hmj, ↓reduceIte, rot_act_other hmi hmj]
      exact hasDerivAt_const _ _

theorem hmo_sum_sq {n : ℕ} (a : Fin n) (X : Matrix.orthogonalGroup (Fin n) ℝ) : ∑ m, hmo_x a m X ^ 2 = 1 := by
  have h : ((X : Matrix (Fin n) (Fin n) ℝ).transpose * (X : Matrix (Fin n) (Fin n) ℝ)) a a =
      (1 : Matrix (Fin n) (Fin n) ℝ) a a := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 X.2]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  exact Finset.sum_congr rfl fun m _ => by rw [Matrix.transpose_apply, sq]; rfl

/-- The sum of the squares of the entries of column `a` in the rows of `α`, minus its mean. -/
noncomputable def hmo_h {n : ℕ} (α : Finset (Fin n)) (a : Fin n) (X : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
  ∑ m ∈ α, hmo_x a m X ^ 2 - (α.card : ℝ) / n

@[fun_prop]
theorem hmo_continuous_h {n : ℕ} (α : Finset (Fin n)) (a : Fin n) : Continuous (hmo_h α a) := by
  unfold hmo_h
  fun_prop

theorem hmo_deriv_h {n : ℕ} {i j : Fin n} (hij : j ≠ i) {α : Finset (Fin n)} (hi : i ∈ α) (hj : j ∉ α)
    (X : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n) (t : ℝ) :
    HasDerivAt (fun t => hmo_h α a (rot_R hij t * X))
      (-2 * hmo_x a i (rot_R hij t * X) * hmo_x a j (rot_R hij t * X)) t := by
  have h := HasDerivAt.fun_sum (u := α) fun m (_ : m ∈ α) => (hmo_deriv_x hij X a m t).pow 2
  refine (h.sub_const ((α.card : ℝ) / n)).congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    push_cast
    ring
  · intro m hm hmi
    have hmj : m ≠ j := fun h => hj (h ▸ hm)
    simp only [hmi, hmj, ↓reduceIte, mul_zero]
  · intro h'
    exact absurd hi h'

theorem hmo_deriv_prod {x y h : ℝ → ℝ} {x' y' h' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hh : HasDerivAt h h' t) (k : ℕ) :
    HasDerivAt (fun t => x t * y t * h t ^ k)
      ((x' * y t + x t * y') * h t ^ k + x t * y t * ((k : ℝ) * h t ^ (k - 1) * h')) t :=
  (hx.mul hy).mul (hh.pow k)

theorem hmo_sum_pairs {ι : Type*} (A B : Finset ι) (f : ι → ℝ) (c d : ℝ) :
    ∑ i ∈ A, ∑ j ∈ B, ((f i - f j) * c - d * (f i * f j)) =
      ((B.card : ℝ) * ∑ i ∈ A, f i - (A.card : ℝ) * ∑ j ∈ B, f j) * c - d * ((∑ i ∈ A, f i) * ∑ j ∈ B, f j) := by
  have h : ∀ i, ∑ j ∈ B, ((f i - f j) * c - d * (f i * f j)) =
      ((B.card : ℝ) * c - d * ∑ j ∈ B, f j) * f i - (∑ j ∈ B, f j) * c := by
    intro i
    have e : ∀ j, (f i - f j) * c - d * (f i * f j) = f i * c - (c + d * f i) * f j := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- The identity between the moments of the quadratic form. -/
theorem hmo_quad_identity {n : ℕ} (hn : 1 ≤ n) (α : Finset (Fin n)) (a : Fin n) (k : ℕ)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (n : ℝ) * ∫ X, hmo_h α a X ^ (k + 1) ∂μ =
      2 * k * ∫ X, (∑ m ∈ α, hmo_x a m X ^ 2) * (1 - ∑ m ∈ α, hmo_x a m X ^ 2) * hmo_h α a X ^ (k - 1) ∂μ := by
  let G := Matrix.orthogonalGroup (Fin n) ℝ
  let F1 : Fin n → Fin n → G → ℝ := fun i j X =>
    (hmo_x a i X ^ 2 - hmo_x a j X ^ 2) * hmo_h α a X ^ k -
      (2 * k * hmo_h α a X ^ (k - 1)) * (hmo_x a i X ^ 2 * hmo_x a j X ^ 2)
  have hF1 : ∀ i j, Continuous (F1 i j) := fun i j => by
    simp only [F1]
    fun_prop
  have hzero : ∀ i ∈ α, ∀ j ∈ αᶜ, ∫ X, F1 i j X ∂μ = 0 := by
    intro i hi j hj
    rw [Finset.mem_compl] at hj
    have hij : j ≠ i := fun h => hj (h ▸ hi)
    refine hmo_integral_eq_zero hij μ (fun X => hmo_x a i X * hmo_x a j X * hmo_h α a X ^ k) (F1 i j)
      (by fun_prop) (hF1 i j) fun X t => ?_
    have h1 := hmo_deriv_x hij X a i t
    have h2 := hmo_deriv_x hij X a j t
    simp only [↓reduceIte] at h1
    simp only [hij, ↓reduceIte] at h2
    refine (hmo_deriv_prod h1 h2 (hmo_deriv_h hij hi hj X a t) k).congr_deriv ?_
    simp only [F1]
    ring
  have hsum : ∫ X, ∑ i ∈ α, ∑ j ∈ αᶜ, F1 i j X ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => hmo_integrable μ (continuous_finsetSum _ fun j _ => hF1 i j)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => hmo_integrable μ (hF1 i j)]
    exact Finset.sum_eq_zero fun j hj => hzero i hi j hj
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpt : ∀ X : G, ∑ i ∈ α, ∑ j ∈ αᶜ, F1 i j X = (n : ℝ) * hmo_h α a X ^ (k + 1) -
      2 * k * ((∑ m ∈ α, hmo_x a m X ^ 2) * (1 - ∑ m ∈ α, hmo_x a m X ^ 2) * hmo_h α a X ^ (k - 1)) := by
    intro X
    have hc : (α.card : ℝ) + (αᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl α
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    have hcompl : ∑ m ∈ αᶜ, hmo_x a m X ^ 2 = 1 - ∑ m ∈ α, hmo_x a m X ^ 2 := by
      rw [eq_sub_iff_add_eq', Finset.sum_add_sum_compl, hmo_sum_sq]
    have hh : (n : ℝ) * hmo_h α a X = (n : ℝ) * (∑ m ∈ α, hmo_x a m X ^ 2) - α.card := by
      unfold hmo_h
      field_simp
    simp only [F1]
    rw [hmo_sum_pairs α αᶜ (fun m => hmo_x a m X ^ 2) (hmo_h α a X ^ k) (2 * k * hmo_h α a X ^ (k - 1)),
      hcompl, pow_succ' (hmo_h α a X) k]
    linear_combination (-(hmo_h α a X ^ k)) * hh + ((∑ m ∈ α, hmo_x a m X ^ 2) * hmo_h α a X ^ k) * hc
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hsum
  have i1 : Integrable (fun X => (n : ℝ) * hmo_h α a X ^ (k + 1)) μ := hmo_integrable μ (by fun_prop)
  have i2 : Integrable (fun X => 2 * (k : ℝ) * ((∑ m ∈ α, hmo_x a m X ^ 2) * (1 - ∑ m ∈ α, hmo_x a m X ^ 2) *
      hmo_h α a X ^ (k - 1))) μ := hmo_integrable μ (by fun_prop)
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, sub_eq_zero] at hsum
  exact hsum

/-- The moments of the quadratic form. -/
theorem hmo_quad_moment {n : ℕ} (hn : 1 ≤ n) (α : Finset (Fin n)) (a : Fin n) (r : ℕ)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∫ X, hmo_h α a X ^ (2 * r) ∂μ ≤ (r.factorial : ℝ) / (n : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have h := hmo_quad_identity hn α a (2 * r + 1) μ
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, show 2 * r + 1 - 1 = 2 * r by omega] at h
    have hle : ∫ X, (∑ m ∈ α, hmo_x a m X ^ 2) * (1 - ∑ m ∈ α, hmo_x a m X ^ 2) * hmo_h α a X ^ (2 * r) ∂μ ≤
        ∫ X, (1 / 4 : ℝ) * hmo_h α a X ^ (2 * r) ∂μ := by
      refine integral_mono (hmo_integrable μ (by fun_prop)) (hmo_integrable μ (by fun_prop)) fun X => ?_
      refine mul_le_mul_of_nonneg_right ?_ ((even_two_mul r).pow_nonneg _)
      nlinarith [sq_nonneg (∑ m ∈ α, hmo_x a m X ^ 2 - 1 / 2)]
    rw [integral_const_mul] at hle
    have h0 : 0 ≤ ∫ X, hmo_h α a X ^ (2 * r) ∂μ := integral_nonneg fun X => (even_two_mul r).pow_nonneg _
    have hstep : (n : ℝ) * ∫ X, hmo_h α a X ^ (2 * (r + 1)) ∂μ ≤
        ((r : ℝ) + 1) * ∫ X, hmo_h α a X ^ (2 * r) ∂μ := by
      rw [h]
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
      push_cast
      nlinarith [h0]
    have hstep2 := hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [le_div_iff₀ (pow_pos hn0 _), Nat.factorial_succ]
    rw [mul_div_assoc', le_div_iff₀ (pow_pos hn0 _)] at hstep2
    push_cast
    rw [pow_succ']
    linear_combination hstep2

/-- The linear form of column `a` with coefficients `v`. -/
def hmo_l {n : ℕ} (v : Fin n → ℝ) (a : Fin n) (X : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
  ∑ m, hmo_x a m X * v m

@[fun_prop]
theorem hmo_continuous_l {n : ℕ} (v : Fin n → ℝ) (a : Fin n) : Continuous (hmo_l v a) := by
  unfold hmo_l
  fun_prop

theorem hmo_deriv_l {n : ℕ} {i j : Fin n} (hij : j ≠ i) (v : Fin n → ℝ)
    (X : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n) (t : ℝ) :
    HasDerivAt (fun t => hmo_l v a (rot_R hij t * X))
      (hmo_x a i (rot_R hij t * X) * v j - hmo_x a j (rot_R hij t * X) * v i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
    (hmo_deriv_x hij X a m t).mul_const (v m)
  refine h.congr_deriv ?_
  have e : ∀ m, (if m = i then -hmo_x a j (rot_R hij t * X) else
        if m = j then hmo_x a i (rot_R hij t * X) else 0) * v m =
      (if m = i then -hmo_x a j (rot_R hij t * X) * v i else 0) +
        (if m = j then hmo_x a i (rot_R hij t * X) * v j else 0) := by
    intro m
    rcases eq_or_ne m i with h1 | h1
    · simp [h1, hij.symm]
    · rcases eq_or_ne m j with h2 | h2
      · simp [h2, hij]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

theorem hmo_sum_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (x v : ι → ℝ) (hx : ∑ i, x i ^ 2 = 1) (c d : ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, (-(x i * v i + x j * v j) * c + d * (x i * v j - x j * v i) ^ 2) =
      -(2 * ((Fintype.card ι : ℝ) - 1)) * (∑ i, x i * v i) * c +
        2 * d * (∑ i, v i ^ 2 - (∑ i, x i * v i) ^ 2) := by
  have h : ∀ i, ∑ j ∈ Finset.univ.erase i, (-(x i * v i + x j * v j) * c + d * (x i * v j - x j * v i) ^ 2) =
      (-((Fintype.card ι : ℝ) * (x i * v i)) - ∑ j, x j * v j) * c +
        d * (x i ^ 2 * (∑ j, v j ^ 2) - 2 * (x i * v i) * (∑ j, x j * v j) + v i ^ 2) +
        2 * (x i * v i) * c := by
    intro i
    have e : ∀ j, -(x i * v i + x j * v j) * c + d * (x i * v j - x j * v i) ^ 2 =
        -(x i * v i) * c - c * (x j * v j) + (d * x i ^ 2) * v j ^ 2 - (2 * d * (x i * v i)) * (x j * v j) +
          (d * v i ^ 2) * x j ^ 2 := fun j => by ring
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), e i, Finset.sum_congr rfl fun j _ => e j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i]
  have e : ∀ i, (-((Fintype.card ι : ℝ) * (x i * v i)) - ∑ j, x j * v j) * c +
        d * (x i ^ 2 * (∑ j, v j ^ 2) - 2 * (x i * v i) * (∑ j, x j * v j) + v i ^ 2) +
        2 * (x i * v i) * c =
      (2 * c - (Fintype.card ι : ℝ) * c - 2 * d * (∑ j, x j * v j)) * (x i * v i) +
        (d * ∑ j, v j ^ 2) * x i ^ 2 + d * v i ^ 2 - (∑ j, x j * v j) * c := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The identity between the moments of the linear form. -/
theorem hmo_lin_identity {n : ℕ} (v : Fin n → ℝ) (a : Fin n) (k : ℕ)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ((n : ℝ) - 1) * ∫ X, hmo_l v a X ^ (k + 1) ∂μ =
      k * ∫ X, (∑ m, v m ^ 2 - hmo_l v a X ^ 2) * hmo_l v a X ^ (k - 1) ∂μ := by
  let G := Matrix.orthogonalGroup (Fin n) ℝ
  let F1 : Fin n → Fin n → G → ℝ := fun i j X =>
    -(hmo_x a i X * v i + hmo_x a j X * v j) * hmo_l v a X ^ k +
      ((k : ℝ) * hmo_l v a X ^ (k - 1)) * (hmo_x a i X * v j - hmo_x a j X * v i) ^ 2
  have hF1 : ∀ i j, Continuous (F1 i j) := fun i j => by
    simp only [F1]
    fun_prop
  have hzero : ∀ i, ∀ j ∈ Finset.univ.erase i, ∫ X, F1 i j X ∂μ = 0 := by
    intro i j hj
    have hij : j ≠ i := (Finset.mem_erase.1 hj).1
    refine hmo_integral_eq_zero hij μ
      (fun X => (hmo_x a i X * v j - hmo_x a j X * v i) * hmo_l v a X ^ k) (F1 i j)
      (by fun_prop) (hF1 i j) fun X t => ?_
    have h1 := hmo_deriv_x hij X a i t
    have h2 := hmo_deriv_x hij X a j t
    simp only [↓reduceIte] at h1
    simp only [hij, ↓reduceIte] at h2
    have h3 := (h1.mul_const (v j)).sub (h2.mul_const (v i))
    refine (h3.mul ((hmo_deriv_l hij v X a t).pow k)).congr_deriv ?_
    simp only [F1]
    change (-hmo_x a j (rot_R hij t * X) * v j - hmo_x a i (rot_R hij t * X) * v i) *
          hmo_l v a (rot_R hij t * X) ^ k +
        (hmo_x a i (rot_R hij t * X) * v j - hmo_x a j (rot_R hij t * X) * v i) *
          ((k : ℝ) * hmo_l v a (rot_R hij t * X) ^ (k - 1) *
            (hmo_x a i (rot_R hij t * X) * v j - hmo_x a j (rot_R hij t * X) * v i)) = _
    ring
  have hsum : ∫ X, ∑ i, ∑ j ∈ Finset.univ.erase i, F1 i j X ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => hmo_integrable μ (continuous_finsetSum _ fun j _ => hF1 i j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hmo_integrable μ (hF1 i j)]
    exact Finset.sum_eq_zero fun j hj => hzero i j hj
  have hpt : ∀ X : G, ∑ i, ∑ j ∈ Finset.univ.erase i, F1 i j X =
      (2 * (k : ℝ)) * ((∑ m, v m ^ 2 - hmo_l v a X ^ 2) * hmo_l v a X ^ (k - 1)) -
        (2 * ((n : ℝ) - 1)) * hmo_l v a X ^ (k + 1) := by
    intro X
    simp only [F1]
    rw [hmo_sum_linear (fun m => hmo_x a m X) v (hmo_sum_sq a X) (hmo_l v a X ^ k)
      ((k : ℝ) * hmo_l v a X ^ (k - 1)), Fintype.card_fin, pow_succ' (hmo_l v a X) k]
    unfold hmo_l
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hsum
  have i1 : Integrable (fun X => (2 * (k : ℝ)) * ((∑ m, v m ^ 2 - hmo_l v a X ^ 2) * hmo_l v a X ^ (k - 1))) μ :=
    hmo_integrable μ (by fun_prop)
  have i2 : Integrable (fun X => (2 * ((n : ℝ) - 1)) * hmo_l v a X ^ (k + 1)) μ := hmo_integrable μ (by fun_prop)
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, sub_eq_zero] at hsum
  linear_combination (-1 / 2 : ℝ) * hsum

/-- The moments of the linear form. -/
theorem hmo_lin_moment {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : ∑ m, v m ^ 2 ≤ 1) (a : Fin n) (r : ℕ)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∫ X, hmo_l v a X ^ (2 * r) ∂μ ≤ (4 : ℝ) ^ r * (r.factorial : ℝ) / (n : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h := hmo_lin_identity v a (2 * r + 1) μ
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, show 2 * r + 1 - 1 = 2 * r by omega] at h
    have hle : ∫ X, (∑ m, v m ^ 2 - hmo_l v a X ^ 2) * hmo_l v a X ^ (2 * r) ∂μ ≤
        ∫ X, hmo_l v a X ^ (2 * r) ∂μ := by
      refine integral_mono (hmo_integrable μ (by fun_prop)) (hmo_integrable μ (by fun_prop)) fun X => ?_
      refine mul_le_of_le_one_left ((even_two_mul r).pow_nonneg _) ?_
      nlinarith [sq_nonneg (hmo_l v a X)]
    have h0 : 0 ≤ ∫ X, hmo_l v a X ^ (2 * r) ∂μ := integral_nonneg fun X => (even_two_mul r).pow_nonneg _
    have h1 : 0 ≤ ∫ X, hmo_l v a X ^ (2 * (r + 1)) ∂μ :=
      integral_nonneg fun X => (even_two_mul (r + 1)).pow_nonneg _
    have hstep : (n : ℝ) * ∫ X, hmo_l v a X ^ (2 * (r + 1)) ∂μ ≤
        (4 * ((r : ℝ) + 1)) * ∫ X, hmo_l v a X ^ (2 * r) ∂μ := by
      have h2 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (2 * r + 1))
      rw [← h] at h2
      push_cast at h2
      nlinarith [mul_nonneg (sub_nonneg.2 hn2) h1, h0]
    have hstep2 := hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [le_div_iff₀ (pow_pos hn0 _), Nat.factorial_succ]
    rw [mul_div_assoc', le_div_iff₀ (pow_pos hn0 _)] at hstep2
    push_cast
    rw [pow_succ' (n : ℝ), pow_succ' (4 : ℝ)]
    linear_combination hstep2

/-- The inequality of Markov for an even moment. -/
theorem hmo_markov {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hf : Continuous f) {δ B : ℝ} (hδ : 0 < δ) (r : ℕ)
    (hB : ∫ x, f x ^ (2 * r) ∂μ ≤ B) : μ.real {x | δ < |f x|} ≤ B / δ ^ (2 * r) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => f x ^ (2 * r))
    (Filter.Eventually.of_forall fun x => (even_two_mul r).pow_nonneg _) (hmo_integrable μ (hf.pow _))
    (δ ^ (2 * r))
  have hsub : {x | δ < |f x|} ⊆ {x | δ ^ (2 * r) ≤ f x ^ (2 * r)} := by
    intro x hx
    have h1 := pow_le_pow_left₀ hδ.le (le_of_lt (show δ < |f x| from hx)) (2 * r)
    rwa [(even_two_mul r).pow_abs] at h1
  rw [le_div_iff₀ (pow_pos hδ _), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hδ.le _)).trans (h.trans hB)

theorem hmo_inv_x {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (a m : Fin n) :
    hmo_x a m U⁻¹ = (U : Matrix (Fin n) (Fin n) ℝ) a m :=
  star_trivial _

/-- A property of `U⁻¹` has the same probability as the property of `U`. -/
theorem hmo_measure_inv {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] {s : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hs : IsOpen s) :
    μ.real ((fun U => U⁻¹) ⁻¹' s) = μ.real s := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact (measurePreserving_orthogonal_inv μ).measureReal_preimage hs.measurableSet.nullMeasurableSet

/-- The bound for one event. -/
noncomputable def hmo_M : ℝ := 4 ^ 15 * (Nat.factorial 15 : ℝ)

theorem hmo_delta_pow (n : ℕ) : ((n : ℝ) ^ (-(2 / 5) : ℝ)) ^ (2 * 15) = ((n : ℝ) ^ 12)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    show (-(2 / 5) : ℝ) * ((2 * 15 : ℕ) : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
    Real.rpow_natCast]

theorem hmo_cube {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    c / (n : ℝ) ^ 15 / ((n : ℝ) ^ (-(2 / 5) : ℝ)) ^ (2 * 15) = c / (n : ℝ) ^ 3 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hmo_delta_pow, div_inv_eq_mul]
  field_simp

/-- A block of squares in row `a` is far from its mean with small probability. -/
theorem hmo_prob_quad {n : ℕ} (hn : 1 ≤ n) (α : Finset (Fin n)) (a : Fin n)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ.real {U | (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_h α a U⁻¹|} ≤ (Nat.factorial 15 : ℝ) / (n : ℝ) ^ 3 := by
  have hδ : (0 : ℝ) < (n : ℝ) ^ (-(2 / 5) : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have h := hmo_markov μ (hmo_continuous_h α a) hδ 15 (hmo_quad_moment hn α a 15 μ)
  rw [hmo_cube hn] at h
  exact (hmo_measure_inv μ (isOpen_lt continuous_const (hmo_continuous_h α a).abs)).trans_le h

/-- The product of two different rows over a block is large with small probability. -/
theorem hmo_prob_cross {n : ℕ} (hn : 1 ≤ n) (α : Finset (Fin n)) {a b : Fin n} (hab : b ≠ a)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ.real {U : Matrix.orthogonalGroup (Fin n) ℝ | (n : ℝ) ^ (-(2 / 5) : ℝ) <
        |∑ m ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a m * (U : Matrix (Fin n) (Fin n) ℝ) b m|} ≤
      (Nat.factorial 15 : ℝ) / (n : ℝ) ^ 3 + (Nat.factorial 15 : ℝ) / (n : ℝ) ^ 3 := by
  have hcross : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      ∑ m ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a m * (U : Matrix (Fin n) (Fin n) ℝ) b m =
        (hmo_h α b (rot_R hab (Real.pi / 4) * U)⁻¹ - hmo_h α a (rot_R hab (Real.pi / 4) * U)⁻¹) / 2 := by
    intro U
    have hs : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have e : ∀ m, (U : Matrix (Fin n) (Fin n) ℝ) a m * (U : Matrix (Fin n) (Fin n) ℝ) b m =
        (hmo_x b m (rot_R hab (Real.pi / 4) * U)⁻¹ ^ 2 - hmo_x a m (rot_R hab (Real.pi / 4) * U)⁻¹ ^ 2) / 2 := by
      intro m
      rw [hmo_inv_x, hmo_inv_x, rot_R_mul, rot_act_i, rot_act_j hab, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      linear_combination (-2 * (U : Matrix (Fin n) (Fin n) ℝ) a m * (U : Matrix (Fin n) (Fin n) ℝ) b m) * hs
    rw [Finset.sum_congr rfl fun m _ => e m, ← Finset.sum_div, Finset.sum_sub_distrib]
    unfold hmo_h
    ring
  have hsub : {U : Matrix.orthogonalGroup (Fin n) ℝ | (n : ℝ) ^ (-(2 / 5) : ℝ) <
        |∑ m ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a m * (U : Matrix (Fin n) (Fin n) ℝ) b m|} ⊆
      (fun U => rot_R hab (Real.pi / 4) * U) ⁻¹' {U | (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_h α a U⁻¹|} ∪
        (fun U => rot_R hab (Real.pi / 4) * U) ⁻¹' {U | (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_h α b U⁻¹|} := by
    intro U hU
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have h1 := abs_le.1 (le_of_not_gt (show ¬ (n : ℝ) ^ (-(2 / 5) : ℝ) <
        |hmo_h α a (rot_R hab (Real.pi / 4) * U)⁻¹| from hc.1))
    have h2 := abs_le.1 (le_of_not_gt (show ¬ (n : ℝ) ^ (-(2 / 5) : ℝ) <
        |hmo_h α b (rot_R hab (Real.pi / 4) * U)⁻¹| from hc.2))
    refine (not_lt.2 ?_) (show (n : ℝ) ^ (-(2 / 5) : ℝ) < _ from hU)
    rw [hcross U, abs_le]
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  have hrot : ∀ s : Set (Matrix.orthogonalGroup (Fin n) ℝ),
      μ.real ((fun U => rot_R hab (Real.pi / 4) * U) ⁻¹' s) = μ.real s := by
    intro s
    rw [measureReal_def, measureReal_def, measure_preimage_mul]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hrot, hrot]
  exact add_le_add (hmo_prob_quad hn α a μ) (hmo_prob_quad hn α b μ)

/-- The product of a row of `U` and a row of `V` over a block is large with small probability. -/
theorem hmo_prob_mixed {n : ℕ} (hn : 2 ≤ n) (α : Finset (Fin n)) (a b : Fin n)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (μ.prod μ).real {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
        (n : ℝ) ^ (-(2 / 5) : ℝ) <
          |∑ m ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a m * (z.2 : Matrix (Fin n) (Fin n) ℝ) b m|} ≤
      hmo_M / (n : ℝ) ^ 3 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  have hn1 : 1 ≤ n := by omega
  have hδ : (0 : ℝ) < (n : ℝ) ^ (-(2 / 5) : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hB : 0 ≤ hmo_M / (n : ℝ) ^ 3 := by
    unfold hmo_M
    positivity
  obtain ⟨S, hS⟩ : ∃ S : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
      S = {z | (n : ℝ) ^ (-(2 / 5) : ℝ) <
        |∑ m ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a m * (z.2 : Matrix (Fin n) (Fin n) ℝ) b m|} := ⟨_, rfl⟩
  rw [← hS]
  have hSm : MeasurableSet S := by
    rw [hS]
    refine (isOpen_lt continuous_const (Continuous.abs ?_)).measurableSet
    refine continuous_finsetSum _ fun m _ => Continuous.mul ?_ ?_
    · exact (continuous_subtype_val.comp continuous_fst).matrix_elem a m
    · exact (continuous_subtype_val.comp continuous_snd).matrix_elem b m
  have hsec : ∀ V : Matrix.orthogonalGroup (Fin n) ℝ,
      μ ((fun U => (U, V)) ⁻¹' S) ≤ ENNReal.ofReal (hmo_M / (n : ℝ) ^ 3) := by
    intro V
    let v : Fin n → ℝ := fun m => if m ∈ α then (V : Matrix (Fin n) (Fin n) ℝ) b m else 0
    have hv : ∑ m, v m ^ 2 ≤ 1 := by
      have h1 : ∑ m, hmo_x b m V⁻¹ ^ 2 = 1 := hmo_sum_sq b V⁻¹
      rw [← h1]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [hmo_inv_x]
      simp only [v]
      split
      · exact le_rfl
      · rw [zero_pow two_ne_zero]
        exact sq_nonneg _
    have h := hmo_markov μ (hmo_continuous_l v a) hδ 15 (hmo_lin_moment hn v hv a 15 μ)
    rw [hmo_cube hn1] at h
    have hpre : (fun U => (U, V)) ⁻¹' S =
        (fun U => U⁻¹) ⁻¹' {X | (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_l v a X|} := by
      have e : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ, hmo_l v a U⁻¹ =
          ∑ m ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a m * (V : Matrix (Fin n) (Fin n) ℝ) b m := by
        intro U
        unfold hmo_l
        simp only [hmo_inv_x, v, mul_ite, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      ext U
      rw [hS]
      change (n : ℝ) ^ (-(2 / 5) : ℝ) <
          |∑ m ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a m * (V : Matrix (Fin n) (Fin n) ℝ) b m| ↔
        (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_l v a U⁻¹|
      rw [e U]
    have h2 : μ.real ((fun U => (U, V)) ⁻¹' S) ≤ hmo_M / (n : ℝ) ^ 3 := by
      rw [hpre, hmo_measure_inv μ (isOpen_lt continuous_const (hmo_continuous_l v a).abs)]
      exact h
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB).2 h2
  have h : (μ.prod μ) S ≤ ENNReal.ofReal (hmo_M / (n : ℝ) ^ 3) := by
    rw [Measure.prod_apply_symm hSm]
    refine (lintegral_mono hsec).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB).1 h

/-- The three events for one block and two rows. -/
theorem hmo_prob_block {n : ℕ} (hn : 2 ≤ n) (α : Finset (Fin n)) (a b : Fin n)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (μ.prod μ).real {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
        ¬ (|(∑ i ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a i * (z.1 : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then (α.card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
          |(∑ i ∈ α, (z.2 : Matrix (Fin n) (Fin n) ℝ) a i * (z.2 : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then (α.card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
          |∑ i ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a i * (z.2 : Matrix (Fin n) (Fin n) ℝ) b i| ≤
            (n : ℝ) ^ (-(2 / 5) : ℝ))} ≤ 3 * (hmo_M / (n : ℝ) ^ 3) := by
  have hn1 : 1 ≤ n := by omega
  let E : Set (Matrix.orthogonalGroup (Fin n) ℝ) := {U | (n : ℝ) ^ (-(2 / 5) : ℝ) <
    |(∑ i ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a i * (U : Matrix (Fin n) (Fin n) ℝ) b i) -
      (if a = b then (α.card : ℝ) / n else 0)|}
  have hE : μ.real E ≤ hmo_M / (n : ℝ) ^ 3 := by
    have hc : (Nat.factorial 15 : ℝ) + Nat.factorial 15 ≤ hmo_M := by
      unfold hmo_M
      have h4 : (2 : ℝ) ≤ 4 ^ 15 := by norm_num
      have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (Nat.factorial 15))
      linarith
    have hf0 : (0 : ℝ) ≤ (Nat.factorial 15 : ℝ) := Nat.cast_nonneg _
    have hc' := div_le_div_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3)
    rw [add_div] at hc'
    by_cases hab : a = b
    · have heq : E = {U | (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_h α a U⁻¹|} := by
        have e : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ, hmo_h α a U⁻¹ =
            (∑ i ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a i * (U : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then (α.card : ℝ) / n else 0) := by
          intro U
          unfold hmo_h
          simp only [hmo_inv_x, sq, ← hab, ↓reduceIte]
        ext U
        change (n : ℝ) ^ (-(2 / 5) : ℝ) < _ ↔ (n : ℝ) ^ (-(2 / 5) : ℝ) < |hmo_h α a U⁻¹|
        rw [e U]
      rw [heq]
      refine (hmo_prob_quad hn1 α a μ).trans ((le_add_of_nonneg_right ?_).trans hc')
      exact div_nonneg hf0 (pow_nonneg (Nat.cast_nonneg _) _)
    · have heq : E = {U : Matrix.orthogonalGroup (Fin n) ℝ | (n : ℝ) ^ (-(2 / 5) : ℝ) <
          |∑ i ∈ α, (U : Matrix (Fin n) (Fin n) ℝ) a i * (U : Matrix (Fin n) (Fin n) ℝ) b i|} := by
        ext U
        simp only [E, hab, ↓reduceIte, sub_zero]
      rw [heq]
      exact (hmo_prob_cross hn1 α (Ne.symm hab) μ).trans hc'
  have hsub : {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
        ¬ (|(∑ i ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a i * (z.1 : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then (α.card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
          |(∑ i ∈ α, (z.2 : Matrix (Fin n) (Fin n) ℝ) a i * (z.2 : Matrix (Fin n) (Fin n) ℝ) b i) -
              (if a = b then (α.card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
          |∑ i ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a i * (z.2 : Matrix (Fin n) (Fin n) ℝ) b i| ≤
            (n : ℝ) ^ (-(2 / 5) : ℝ))} ⊆
      E ×ˢ Set.univ ∪ Set.univ ×ˢ E ∪
        {z | (n : ℝ) ^ (-(2 / 5) : ℝ) <
          |∑ m ∈ α, (z.1 : Matrix (Fin n) (Fin n) ℝ) a m * (z.2 : Matrix (Fin n) (Fin n) ℝ) b m|} := by
    intro z hz
    by_contra hc
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine hz ⟨le_of_not_gt fun h => h1 ⟨h, Set.mem_univ _⟩, le_of_not_gt fun h => h2 ⟨Set.mem_univ _, h⟩,
      le_of_not_gt h3⟩
  have h1 : (μ.prod μ).real (E ×ˢ Set.univ) ≤ hmo_M / (n : ℝ) ^ 3 := by
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact hE
  have h2 : (μ.prod μ).real (Set.univ ×ˢ E) ≤ hmo_M / (n : ℝ) ^ 3 := by
    rw [measureReal_prod_prod, probReal_univ, one_mul]
    exact hE
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h12 := (measureReal_union_le (μ := μ.prod μ) (E ×ˢ Set.univ) (Set.univ ×ˢ E)).trans (add_le_add h1 h2)
  exact (add_le_add h12 (hmo_prob_mixed hn α a b μ)).trans (le_of_eq (by ring))

/-- Except with probability `C / n`, a pair of independent random orthogonal matrices is spread out. The constant depends
only on a bound for the number of blocks. -/
theorem not_spreadOut_le (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin n → ℕ, (∀ i, t i < K) →
      ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        (μ.prod μ).real {z | ¬ SpreadOut t (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ)} ≤ C / n := by
  have hM : 0 ≤ hmo_M := by
    unfold hmo_M
    positivity
  have hC : 0 ≤ 3 * (K : ℝ) * hmo_M := mul_nonneg (by positivity) hM
  refine ⟨3 * K * hmo_M + 1, by linarith, fun n hn t ht μ _ _ => ?_⟩
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have h1 : n = 1 := by omega
    subst h1
    rw [Nat.cast_one, div_one]
    exact measureReal_le_one.trans (by linarith)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let α : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun i => t i = k
  let E : ℕ × Fin n × Fin n → Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) :=
    fun p => {z | ¬ (|(∑ i ∈ α p.1, (z.1 : Matrix (Fin n) (Fin n) ℝ) p.2.1 i *
              (z.1 : Matrix (Fin n) (Fin n) ℝ) p.2.2 i) -
            (if p.2.1 = p.2.2 then ((α p.1).card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
        |(∑ i ∈ α p.1, (z.2 : Matrix (Fin n) (Fin n) ℝ) p.2.1 i * (z.2 : Matrix (Fin n) (Fin n) ℝ) p.2.2 i) -
            (if p.2.1 = p.2.2 then ((α p.1).card : ℝ) / n else 0)| ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
        |∑ i ∈ α p.1, (z.1 : Matrix (Fin n) (Fin n) ℝ) p.2.1 i * (z.2 : Matrix (Fin n) (Fin n) ℝ) p.2.2 i| ≤
          (n : ℝ) ^ (-(2 / 5) : ℝ))}
  let I : Finset (ℕ × Fin n × Fin n) := Finset.range K ×ˢ (Finset.univ ×ˢ Finset.univ)
  have hsub : {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      ¬ SpreadOut t (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ)} ⊆ ⋃ p ∈ I, E p := by
    intro z hz
    by_contra hc
    apply hz
    intro k a b
    by_cases hk : k < K
    · by_contra h
      refine hc (Set.mem_biUnion (x := (k, a, b)) ?_ h)
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hk,
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    · have he : (Finset.univ.filter fun i => t i = k) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ h => hk (h ▸ ht i)
      have hδ : (0 : ℝ) ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      simp only [he, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div, ite_self, sub_zero, abs_zero]
      exact ⟨hδ, hδ, hδ⟩
  have hI : (I.card : ℝ) = K * (n * n) := by
    simp only [I, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  calc (μ.prod μ).real {z | ¬ SpreadOut t (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ)}
      ≤ (μ.prod μ).real (⋃ p ∈ I, E p) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ I, (μ.prod μ).real (E p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ I, 3 * (hmo_M / (n : ℝ) ^ 3) :=
        Finset.sum_le_sum fun p _ => hmo_prob_block h2 (α p.1) p.2.1 p.2.2 μ
    _ = (3 * K * hmo_M) / n := by
        rw [Finset.sum_const, nsmul_eq_mul, hI]
        field_simp
    _ ≤ (3 * K * hmo_M + 1) / n := div_le_div_of_nonneg_right (by linarith) hn0.le

end OrthogonalCompletion

end
