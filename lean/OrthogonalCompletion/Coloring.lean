module

public import OrthogonalCompletion.CosineMatrix
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Uniform

/-!
# Coloring the columns of two flat matrices

The columns of two matrices with small entries are colored in such a way that every color sees the same share of
each row, and different rows are almost orthogonal within each color. A random coloring has this property.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- Hoeffding's inequality, two-sided, for a weighted sum of bounded functions of independent random elements. -/
theorem col_hoeffding {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Finite T] (μ : Measure T)
    [IsProbabilityMeasure μ] {q : ℕ} (α : Fin q → ℝ) (φ : T → ℝ) (hφ : ∀ x, |φ x| ≤ 1) {M t : ℝ}
    (hM : 0 ≤ M) (hα : ∀ j, |α j| ≤ M) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin q => μ).real {ω | t ≤ |∑ j, α j * (φ (ω j) - ∫ x, φ x ∂μ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((q : ℝ) * (2 * M) ^ 2))) := by
  have hmean : |∫ x, φ x ∂μ| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := φ) (C := 1) (Eventually.of_forall hφ)
    simpa using h
  have key : ∀ β : Fin q → ℝ, (∀ j, |β j| ≤ M) →
      (Measure.pi fun _ : Fin q => μ).real {ω | t ≤ ∑ j, β j * (φ (ω j) - ∫ x, φ x ∂μ)} ≤
        Real.exp (-t ^ 2 / (2 * ((q : ℝ) * (2 * M) ^ 2))) := by
    intro β hβ
    have hind : iIndepFun (fun (j : Fin q) (ω : Fin q → T) => β j * (φ (ω j) - ∫ x, φ x ∂μ))
        (Measure.pi fun _ : Fin q => μ) :=
      iIndepFun_pi (X := fun j x => β j * (φ x - ∫ x, φ x ∂μ)) fun _ => (measurable_of_finite _).aemeasurable
    have hsub : ∀ j ∈ (Finset.univ : Finset (Fin q)),
        HasSubgaussianMGF (fun ω : Fin q → T => β j * (φ (ω j) - ∫ x, φ x ∂μ))
          ((‖2 * M - -(2 * M)‖₊ / 2) ^ 2) (Measure.pi fun _ : Fin q => μ) := by
      intro j _
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (measurable_of_finite _).aemeasurable
        (Eventually.of_forall fun ω => ?_) ?_
      · have h1 : |φ (ω j) - ∫ x, φ x ∂μ| ≤ 2 := by
          have h2 := abs_sub (φ (ω j)) (∫ x, φ x ∂μ)
          linarith [hφ (ω j)]
        have h3 : |β j * (φ (ω j) - ∫ x, φ x ∂μ)| ≤ 2 * M := by
          rw [abs_mul, mul_comm 2 M]
          exact mul_le_mul (hβ j) h1 (abs_nonneg _) hM
        exact abs_le.1 h3
      · have h := integral_comp_eval (μ := fun _ : Fin q => μ) (i := j)
          (f := fun x => β j * (φ x - ∫ x, φ x ∂μ)) (measurable_of_finite _).aestronglyMeasurable
        rw [h, integral_const_mul, integral_sub Integrable.of_finite (integrable_const _)]
        simp
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub ht
    have hc : ((∑ _j : Fin q, (‖2 * M - -(2 * M)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (q : ℝ) * (2 * M) ^ 2 := by
      have h4 : ‖2 * M - -(2 * M)‖ / 2 = 2 * M := by
        rw [Real.norm_of_nonneg (by linarith)]
        ring
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [h4]
    rw [hc] at h
    exact h
  have hsplit : {ω : Fin q → T | t ≤ |∑ j, α j * (φ (ω j) - ∫ x, φ x ∂μ)|} ⊆
      {ω | t ≤ ∑ j, α j * (φ (ω j) - ∫ x, φ x ∂μ)} ∪ {ω | t ≤ ∑ j, (-α j) * (φ (ω j) - ∫ x, φ x ∂μ)} := by
    intro ω hω
    have h : t ≤ |∑ j, α j * (φ (ω j) - ∫ x, φ x ∂μ)| := hω
    rcases le_abs.1 h with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change t ≤ ∑ j, (-α j) * (φ (ω j) - ∫ x, φ x ∂μ)
      simpa only [neg_mul, Finset.sum_neg_distrib] using h
  refine (measureReal_mono hsplit).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (key α hα) (key (fun j => -α j) fun j => by rw [abs_neg]; exact hα j)

theorem col_abs_mul_le {x y M : ℝ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : |x * y| ≤ M := by
  have h1 := sq_nonneg (x - y)
  have h2 := sq_nonneg (x + y)
  rw [abs_le]
  constructor <;> nlinarith

theorem col_prob (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin K × Bool))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- The mean of a function on colors and signs. -/
theorem col_mean {K : ℕ} [NeZero K] (φ : Fin K × Bool → ℝ) :
    ∫ x, φ x ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin K × Bool))) =
      (∑ c, (φ (c, true) + φ (c, false))) / (2 * K) := by
  have := col_prob K
  have h : ∀ x : Fin K × Bool,
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin K × Bool))).real {x} = (2 * (K : ℝ))⁻¹ := by
    intro x
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  rw [integral_fintype Integrable.of_finite]
  simp only [h, smul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

theorem col_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => C * (((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 10 *
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 512)))) atTop (𝓝 0) := by
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 5) / 512) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp hy).const_mul (C * 512 ^ 10)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  ring

/-- The matrices `u` and `v` have orthonormal columns with a common index set, and `u` is square. The coloring `f` of
the columns with `K` colors is balanced up to `η`: within one color the rows of `u` have inner products close to those
of all of `u`, divided by `K`, the same holds for `v`, and rows of `u` are almost orthogonal to rows of `v`. -/
structure ColoredFrame {n q K : ℕ} (η : ℝ) (u : Matrix (Fin q) (Fin q) ℝ) (v : Matrix (Fin n) (Fin q) ℝ)
    (f : Fin q → Fin K) : Prop where
  u_rows : u * u.transpose = 1
  u_cols : u.transpose * u = 1
  v_cols : v.transpose * v = 1
  size : ∀ c, |((Finset.univ.filter fun j => f j = c).card : ℝ) - n / K| ≤ n * η
  uu : ∀ c a a',
    |(∑ j ∈ Finset.univ.filter (fun j => f j = c), u a j * u a' j) - (if a = a' then 1 / (K : ℝ) else 0)| ≤ η
  vv : ∀ c b b',
    |(∑ j ∈ Finset.univ.filter (fun j => f j = c), v b j * v b' j) - (if b = b' then 1 / (K : ℝ) else 0)| ≤ η
  uv : ∀ c a b, |∑ j ∈ Finset.univ.filter (fun j => f j = c), u a j * v b j| ≤ η

/-- For every number of colors there are such matrices with `n - 2` columns, for all large `n`. -/
theorem exists_coloredFrame (K : ℕ) (hK : 0 < K) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (v : Matrix (Fin n) (Fin (n - 2)) ℝ) (f : Fin (n - 2) → Fin K),
      ColoredFrame ((n : ℝ) ^ (-(2 / 5) : ℝ)) u v f := by
  have : NeZero K := ⟨hK.ne'⟩
  have h35 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  have hsmall := (col_tendsto (16 * K)).eventually_lt_const (u := 1) one_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h35.and (hsmall.and (eventually_ge_atTop 4)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h16, hexp, h4⟩ := hn₀ n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  change ∃ (u : Matrix (Fin q) (Fin q) ℝ) (v : Matrix (Fin (q + 2)) (Fin q) ℝ) (f : Fin q → Fin K),
    ColoredFrame (((q + 2 : ℕ) : ℝ) ^ (-(2 / 5) : ℝ)) u v f
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((q + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hN] at h16 hexp ⊢
  have hN4 : (4 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast h4
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = N ^ (-(2 / 5) : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = N ^ ((1 : ℝ) / 5) := ⟨_, rfl⟩
  rw [← hη]
  rw [← hx] at hexp
  have hη0 : 0 < η := hη ▸ Real.rpow_pos_of_pos hN0 _
  have hηx : η ^ 2 * N = x := by
    rw [hη, hx, ← Real.rpow_natCast (N ^ (-(2 / 5) : ℝ)) 2, ← Real.rpow_mul hN0.le,
      ← Real.rpow_add_one hN0.ne']
    norm_num
  have hx10 : x ^ 10 = N ^ 2 := by
    rw [hx, ← Real.rpow_natCast (N ^ ((1 : ℝ) / 5)) 10, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast N 2]
    norm_num
  have h8 : 8 / N ≤ η / 2 := by
    have h1 : η * N = N ^ ((3 : ℝ) / 5) := by
      rw [hη, ← Real.rpow_add_one hN0.ne']
      norm_num
    rw [div_le_iff₀ hN0]
    linarith
  have hqN : (q : ℝ) = N - 2 := by
    rw [hN]
    push_cast
    ring
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin q) (Fin q) ℝ, u = cosineMatrix q := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ, C = cosineMatrix (q + 2) := ⟨_, rfl⟩
  have husq : ∀ a b, u a b ^ 2 ≤ 4 / N := by
    intro a b
    rw [hu]
    refine (cosineMatrix_sq_le q a b).trans ?_
    have hq0 : (0 : ℝ) < q := by linarith
    rw [div_le_div_iff₀ hq0 hN0]
    linarith
  have hCsq : ∀ a b, C a b ^ 2 ≤ 2 / N := by
    intro a b
    rw [hC, hN]
    exact cosineMatrix_sq_le (q + 2) a b
  have hCsq' : ∀ a b, C a b ^ 2 ≤ 4 / N := fun a b =>
    (hCsq a b).trans (div_le_div_of_nonneg_right (by norm_num) hN0.le)
  have huu : u * u.transpose = 1 := hu ▸ cosineMatrix_mul_transpose q
  have hCC : C * C.transpose = 1 := hC ▸ cosineMatrix_mul_transpose (q + 2)
  have huu' : u.transpose * u = 1 := mul_eq_one_comm.1 huu
  have hCC' : C.transpose * C = 1 := mul_eq_one_comm.1 hCC
  obtain ⟨g, hg⟩ : ∃ g : Fin q → Fin (q + 2), ∀ j, g j = j.castSucc.castSucc := ⟨_, fun _ => rfl⟩
  have hginj : Function.Injective g := by
    intro a b h
    rw [hg, hg] at h
    exact Fin.castSucc_injective _ (Fin.castSucc_injective _ h)
  have hCg : ∀ b b', |(∑ j, C b (g j) * C b' (g j)) - (if b = b' then (1 : ℝ) else 0)| ≤ 8 / N := by
    intro b b'
    have h : ∑ k, C b k * C b' k = (if b = b' then (1 : ℝ) else 0) := by
      have h1 := congrFun (congrFun hCC b) b'
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      exact h1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [hg]
    have h1 := col_abs_mul_le (hCsq' b (Fin.last q).castSucc) (hCsq' b' (Fin.last q).castSucc)
    have h2 := col_abs_mul_le (hCsq' b (Fin.last (q + 1))) (hCsq' b' (Fin.last (q + 1)))
    have h3 : (8 : ℝ) / N = 4 / N + 4 / N := by ring
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨sg, hsg⟩ : ∃ sg : Bool → ℝ, ∀ b, sg b = if b then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hsgsq : ∀ b, sg b * sg b = 1 := by
    intro b
    rw [hsg]
    cases b <;> simp
  have hsgabs : ∀ b, |sg b| ≤ 1 := by
    intro b
    rw [hsg]
    cases b <;> simp
  obtain ⟨ind, hind⟩ : ∃ ind : Fin K → Fin K × Bool → ℝ, ∀ c p, ind c p = if p.1 = c then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hindabs : ∀ c p, |ind c p| ≤ 1 := by
    intro c p
    rw [hind]
    split_ifs <;> simp
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Fin K × Bool), μ = Measure.uniformOfFinset (Finset.univ : Finset (Fin K × Bool)) := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    exact col_prob K
  have hmean1 : ∀ c, ∫ p, ind c p ∂μ = 1 / (K : ℝ) := by
    intro c
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
    rw [hμ, col_mean]
    have h : ∑ c', (ind c (c', true) + ind c (c', false)) = 2 := by
      simp only [hind]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c]
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_num
    rw [h]
    field_simp
  have hmean2 : ∀ c, ∫ p, ind c p * sg p.2 ∂μ = 0 := by
    intro c
    rw [hμ, col_mean]
    have h : ∑ c', (ind c (c', true) * sg (c', true).2 + ind c (c', false) * sg (c', false).2) = 0 := by
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp only [hind, hsg, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [h, zero_div]
  have hnuv : ∀ c p, |ind c p * sg p.2| ≤ 1 := by
    intro c p
    rw [abs_mul]
    exact (mul_le_mul (hindabs c p) (hsgabs p.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨α, hα⟩ : ∃ α : Fin K × (Unit ⊕ (Fin q × Fin q) ⊕ (Fin (q + 2) × Fin (q + 2)) ⊕ (Fin q × Fin (q + 2))) →
      Fin q → ℝ, α = fun i j => Sum.elim (fun _ => 1 / N) (Sum.elim (fun a => u a.1 j * u a.2 j)
        (Sum.elim (fun b => C b.1 (g j) * C b.2 (g j)) (fun a => u a.1 j * C a.2 (g j)))) i.2 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin K × (Unit ⊕ (Fin q × Fin q) ⊕ (Fin (q + 2) × Fin (q + 2)) ⊕ (Fin q × Fin (q + 2))) →
      Fin K × Bool → ℝ, φ = fun i p => Sum.elim (fun _ => ind i.1 p) (Sum.elim (fun _ => ind i.1 p)
        (Sum.elim (fun _ => ind i.1 p) (fun _ => ind i.1 p * sg p.2))) i.2 := ⟨_, rfl⟩
  have hφabs : ∀ i p, |φ i p| ≤ 1 := by
    rintro ⟨c, t | t | t | t⟩ p <;> simp only [hφ, Sum.elim_inl, Sum.elim_inr]
    · exact hindabs c p
    · exact hindabs c p
    · exact hindabs c p
    · exact hnuv c p
  have hαabs : ∀ i j, |α i j| ≤ 4 / N := by
    rintro ⟨c, t | t | t | t⟩ j <;> simp only [hα, Sum.elim_inl, Sum.elim_inr]
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) hN0.le
    · exact col_abs_mul_le (husq _ _) (husq _ _)
    · exact col_abs_mul_le (hCsq' _ _) (hCsq' _ _)
    · exact col_abs_mul_le (husq _ _) (hCsq' _ _)
  obtain ⟨P, hP⟩ : ∃ P : Measure (Fin q → Fin K × Bool), P = Measure.pi fun _ : Fin q => μ := ⟨_, rfl⟩
  have : IsProbabilityMeasure P := by
    rw [hP]
    infer_instance
  obtain ⟨bad, hbad⟩ : ∃ bad : Fin K × (Unit ⊕ (Fin q × Fin q) ⊕ (Fin (q + 2) × Fin (q + 2)) ⊕
      (Fin q × Fin (q + 2))) → Set (Fin q → Fin K × Bool),
      bad = fun i => {ω | η / 2 ≤ |∑ j, α i j * (φ i (ω j) - ∫ p, φ i p ∂μ)|} := ⟨_, rfl⟩
  have hone : ∀ i, P.real (bad i) ≤ 2 * Real.exp (-(x / 512)) := by
    intro i
    have h := col_hoeffding μ (α i) (φ i) (hφabs i) (M := 4 / N) (t := η / 2) (by positivity) (hαabs i)
      (by positivity)
    rw [hbad, hP]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    have hq0 : (0 : ℝ) < q := by linarith
    have hD : 0 < 2 * ((q : ℝ) * (2 * (4 / N)) ^ 2) := by positivity
    rw [div_le_iff₀ hD, ← hηx]
    have h1 : -(η ^ 2 * N / 512) * (2 * ((q : ℝ) * (2 * (4 / N)) ^ 2)) = -(η ^ 2 / 4) * ((q : ℝ) / N) := by
      field_simp
      ring
    have h2 : (q : ℝ) / N ≤ 1 := by
      rw [div_le_one hN0]
      linarith
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ η ^ 2 / 4 by positivity)
    have h4 : (η / 2) ^ 2 = η ^ 2 / 4 := by ring
    linarith
  have hcard : (Fintype.card (Fin K × (Unit ⊕ (Fin q × Fin q) ⊕ (Fin (q + 2) × Fin (q + 2)) ⊕
      (Fin q × Fin (q + 2)))) : ℝ) ≤ 8 * K * N ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    have h1 : (q : ℝ) ≤ N := by linarith
    have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h3 : (q : ℝ) * q ≤ N ^ 2 := by nlinarith
    have h4 : (q : ℝ) * N ≤ N ^ 2 := by nlinarith
    have h5 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    have h6 : (((q + 2 : ℕ)) : ℝ) = N := hN.symm
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h6,
      Nat.cast_one]
    have h7 : 1 + ((q : ℝ) * q + (N * N + q * N)) ≤ 8 * N ^ 2 := by nlinarith
    calc (K : ℝ) * (1 + ((q : ℝ) * q + (N * N + q * N))) ≤ K * (8 * N ^ 2) :=
          mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg K)
      _ = 8 * K * N ^ 2 := by ring
  have hex : ∃ ω, ∀ i, ω ∉ bad i := by
    by_contra h
    have hcover : (Set.univ : Set (Fin q → Fin K × Bool)) ⊆ ⋃ i, bad i := by
      intro ω _
      obtain ⟨i, hi⟩ := not_forall.1 (not_exists.1 h ω)
      exact Set.mem_iUnion.2 ⟨i, not_not.1 hi⟩
    have h1 : (1 : ℝ) ≤ ∑ i, P.real (bad i) := by
      rw [← probReal_univ (μ := P)]
      exact (measureReal_mono hcover).trans (measureReal_iUnion_fintype_le bad)
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hone i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ 2 * Real.exp (-(x / 512)) by positivity)
    have h4 : 8 * (K : ℝ) * N ^ 2 * (2 * Real.exp (-(x / 512))) = 16 * K * (x ^ 10 * Real.exp (-(x / 512))) := by
      rw [hx10]
      ring
    linarith
  obtain ⟨ω, hω⟩ := hex
  have hdev : ∀ i, |∑ j, α i j * (φ i (ω j) - ∫ p, φ i p ∂μ)| ≤ η / 2 := by
    intro i
    have h := hω i
    rw [hbad] at h
    exact (not_le.1 h).le
  obtain ⟨f, hf⟩ : ∃ f : Fin q → Fin K, ∀ j, f j = (ω j).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Matrix (Fin (q + 2)) (Fin q) ℝ, ∀ b j, v b j = sg (ω j).2 * C b (g j) :=
    ⟨Matrix.of fun b j => sg (ω j).2 * C b (g j), fun _ _ => rfl⟩
  have hfilter : ∀ (c : Fin K) (w : Fin q → ℝ),
      ∑ j ∈ Finset.univ.filter (fun j => f j = c), w j = ∑ j, w j * ind c (ω j) := by
    intro c w
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hind, hf, mul_ite, mul_one, mul_zero]
  have hsplit : ∀ (w z : Fin q → ℝ) (m : ℝ),
      ∑ j, w j * z j = (∑ j, w j * (z j - m)) + m * ∑ j, w j := by
    intro w z m
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKi0 : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  have hKi1 : 1 / (K : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hK1
  refine ⟨u, v, f, ⟨huu, huu', ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext a b
    rw [Matrix.mul_apply]
    have h : ∑ k, C k (g a) * C k (g b) = (1 : Matrix (Fin q) (Fin q) ℝ) a b := by
      have h1 := congrFun (congrFun hCC' (g a)) (g b)
      rw [Matrix.mul_apply] at h1
      simp only [Matrix.transpose_apply] at h1
      rw [h1]
      simp only [Matrix.one_apply, hginj.eq_iff]
    have h2 : ∑ k, v.transpose a k * v k b = sg (ω a).2 * sg (ω b).2 * ∑ k, C k (g a) * C k (g b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_apply, hv, hv]
      ring
    rw [h2, h, Matrix.one_apply]
    split_ifs with hab
    · rw [hab, hsgsq, one_mul]
    · rw [mul_zero]
  · intro c
    have h := hdev (c, Sum.inl ())
    simp only [hα, hφ, Sum.elim_inl] at h
    rw [hmean1] at h
    have hcardc : ((Finset.univ.filter fun j => f j = c).card : ℝ) = ∑ j, ind c (ω j) := by
      have h1 := hfilter c fun _ => 1
      simp only [one_mul] at h1
      rw [← h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs : ∑ j, 1 / N * (ind c (ω j) - 1 / (K : ℝ)) =
        1 / N * ((∑ j, ind c (ω j)) - (q : ℝ) * (1 / (K : ℝ))) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hs, ← hcardc] at h
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((Finset.univ.filter fun j => f j = c).card : ℝ) := ⟨_, rfl⟩
    rw [← hm] at h ⊢
    rw [← hN]
    have h1 : |m - (q : ℝ) * (1 / (K : ℝ))| ≤ N * (η / 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N), one_div_mul_eq_div, div_le_iff₀ hN0] at h
      linarith
    have h2 : m - N / K = (m - (q : ℝ) * (1 / (K : ℝ))) - 2 * (1 / (K : ℝ)) := by
      rw [hqN]
      ring
    have h3 : 8 ≤ N * (η / 2) := by
      rw [div_le_iff₀ hN0] at h8
      linarith
    rw [h2]
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · intro c a a'
    have h := hdev (c, Sum.inr (Sum.inl (a, a')))
    simp only [hα, hφ, Sum.elim_inl, Sum.elim_inr] at h
    rw [hmean1] at h
    have hs : ∑ j, u a j * u a' j = (if a = a' then (1 : ℝ) else 0) := by
      have h1 := congrFun (congrFun huu a) a'
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      exact h1
    rw [hfilter, hsplit _ _ (1 / (K : ℝ)), hs]
    have h1 : 1 / (K : ℝ) * (if a = a' then (1 : ℝ) else 0) = (if a = a' then 1 / (K : ℝ) else 0) := by
      rw [mul_ite, mul_one, mul_zero]
    rw [h1, add_sub_cancel_right]
    linarith
  · intro c b b'
    have h := hdev (c, Sum.inr (Sum.inr (Sum.inl (b, b'))))
    simp only [hα, hφ, Sum.elim_inl, Sum.elim_inr] at h
    rw [hmean1] at h
    have hs : ∑ j ∈ Finset.univ.filter (fun j => f j = c), v b j * v b' j =
        ∑ j, C b (g j) * C b' (g j) * ind c (ω j) := by
      rw [hfilter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv, hv]
      linear_combination (C b (g j) * C b' (g j) * ind c (ω j)) * hsgsq (ω j).2
    rw [hs, hsplit _ _ (1 / (K : ℝ))]
    have h1 : (if b = b' then 1 / (K : ℝ) else 0) = 1 / (K : ℝ) * (if b = b' then (1 : ℝ) else 0) := by
      rw [mul_ite, mul_one, mul_zero]
    rw [h1, add_sub_assoc, ← mul_sub]
    have h2 : |1 / (K : ℝ) * ((∑ j, C b (g j) * C b' (g j)) - (if b = b' then (1 : ℝ) else 0))| ≤ η / 2 := by
      rw [abs_mul, abs_of_nonneg hKi0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hKi1).trans ((hCg b b').trans h8)
    exact (abs_add_le _ _).trans (by linarith)
  · intro c a b
    have h := hdev (c, Sum.inr (Sum.inr (Sum.inr (a, b))))
    simp only [hα, hφ, Sum.elim_inr] at h
    rw [hmean2] at h
    simp only [sub_zero] at h
    have hs : ∑ j ∈ Finset.univ.filter (fun j => f j = c), u a j * v b j =
        ∑ j, u a j * C b (g j) * (ind c (ω j) * sg (ω j).2) := by
      rw [hfilter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv]
      ring
    rw [hs]
    linarith

end OrthogonalCompletion

end
