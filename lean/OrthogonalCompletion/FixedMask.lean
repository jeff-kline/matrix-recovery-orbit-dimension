module

public import OrthogonalCompletion.ChartMap
public import OrthogonalCompletion.ChartMeasure
public import OrthogonalCompletion.ExtraRows
public import OrthogonalCompletion.Multiplicity
public import OrthogonalCompletion.NearbyPairs

/-!
# The bound for a fixed set of positions

Fix a set `Ω` of positions and a method `g` without random seed. The pairs `(U, V)` for which the observations see the fast
directions and `g` is within `ε √n` of `U S Vᵀ` have small measure: at most `C ^ (n ^ 2) ε ^ (r - m)`, where `r` is the
number of fast directions and `m` the number of positions.

The pairs are covered by few coordinate charts. In a chart the observations are completed by entries of `U` and `V` to a
map between spaces of equal dimension, which has a large Jacobian and takes no value too often. So the volume of the pairs is
controlled by the volume of the image. The observations lie in a ball, and for given observations the pairs are close to one
matrix, so they lie in few small balls.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory
open scoped ENNReal

/-- The volume of the extra entries that are possible for one value of the observations. -/
theorem fxm_fibre {n l : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {w ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ w)
    (Y : Matrix (Fin n) (Fin n) ℝ) {f : Fin l → PairIndex n} (hf : Function.Injective f) :
    volume {v : Fin l → ℝ | ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ j, v j = pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (f j)) ∧
        ∑ i, ∑ j, (svdMatrix s U V i j - Y i j) ^ 2 ≤ ε ^ 2 * n} ≤
      ENNReal.ofReal (5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) *
        (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l)) := by
  obtain ⟨A, hA, hcov⟩ := exists_ball_cover hn hs hε hεw Y
  have hw : 0 < w := hε.trans_le hεw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 < 12 * ε / w * √(n : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.2 hn0)
  have hball : ∀ c ∈ A, volume {v : Fin l → ℝ | ∑ j, (v j - c (f j)) ^ 2 ≤ (12 * ε / w * √(n : ℝ)) ^ 2} ≤
      ENNReal.ofReal (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l) := by
    intro c _
    have h := volume_ball_le (fun j : Fin l => c (f j)) hρ (N := (n : ℝ) ^ 2) (pow_pos hn0 2)
    rwa [Real.sqrt_sq hn0.le, Fintype.card_fin] at h
  refine (measure_mono (t := ⋃ c ∈ A, {v : Fin l → ℝ | ∑ j, (v j - c (f j)) ^ 2 ≤ (12 * ε / w * √(n : ℝ)) ^ 2})
    ?_).trans ?_
  · rintro v ⟨U, V, hv, hUV⟩
    obtain ⟨c, hc, hd⟩ := hcov U V hUV
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    change ∑ j, (v j - c (f j)) ^ 2 ≤ (12 * ε / w * √(n : ℝ)) ^ 2
    rw [mul_pow, Real.sq_sqrt hn0.le]
    refine le_trans ?_ hd
    calc ∑ j, (v j - c (f j)) ^ 2
        = ∑ k ∈ Finset.univ.map ⟨f, hf⟩,
            (pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) k - c k) ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => congrArg (fun r => (r - c (f j)) ^ 2) (hv j)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
  · refine (measure_biUnion_finset_le A _).trans ((Finset.sum_le_card_nsmul A _ _ hball).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (by positivity))

/-- The squares of the entries of `U S Vᵀ` add up to the sum of the squares of the singular values. -/
theorem fxm_sum_sq {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ i, ∑ j, svdMatrix s U V i j ^ 2 = ∑ k, s k ^ 2 := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
  have hV : (V : Matrix (Fin n) (Fin n) ℝ).transpose * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
  have h1 : (svdMatrix s U V).transpose * svdMatrix s U V =
      (V : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun k => s k ^ 2) *
        (V : Matrix (Fin n) (Fin n) ℝ).transpose := by
    have h2 : Matrix.diagonal (fun k => s k ^ 2) = Matrix.diagonal s * Matrix.diagonal s := by
      rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun k => sq (s k))
    rw [svdMatrix, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, h2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℝ).transpose, hU, Matrix.one_mul]
  have h3 : ((svdMatrix s U V).transpose * svdMatrix s U V).trace = ∑ k, s k ^ 2 := by
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]
  rw [← h3, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem fxm_translate_continuous {n : ℕ} (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) :
    Continuous (pairTranslate z) := by
  have h1 : Continuous fun x : Coord n → ℝ => cayley n fun p => x (Sum.inl p) :=
    (cvl_cayley_continuous n).comp (continuous_pi fun p => continuous_apply (Sum.inl p))
  have h2 : Continuous fun x : Coord n → ℝ => cayley n fun p => x (Sum.inr p) :=
    (cvl_cayley_continuous n).comp (continuous_pi fun p => continuous_apply (Sum.inr p))
  exact (continuous_const.mul h1).prodMk (continuous_const.mul h2)

/-- The part of a chart where the Jacobian is at least `δ` and the method is close to the matrix. -/
def fxmPiece {n l : ℕ} (s : Fin n → ℝ) (ε δ : ℝ) {Ω : Finset (Fin n × Fin n)}
    (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (e : Coord n ≃ Ω ⊕ Fin l)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) (f : Fin l → PairIndex n) :
    Set (Coord n → ℝ) :=
  {x | δ ≤ |(fderiv ℝ (chartMap s z e f) x).det| ∧
    ∑ i, ∑ j, (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 i j -
      g (revealed Ω (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2)) i j) ^ 2 ≤ ε ^ 2 * n}

theorem fxm_measurableSet_close {α : Type*} [MeasurableSpace α] {n : ℕ} (s : Fin n → ℝ) (r : ℝ)
    {Ω : Finset (Fin n × Fin n)} (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j)
    {T : α → Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ} (hT : Measurable T) :
    MeasurableSet {x | ∑ i, ∑ j, (svdMatrix s (T x).1 (T x).2 i j -
      g (revealed Ω (svdMatrix s (T x).1 (T x).2)) i j) ^ 2 ≤ r} := by
  have hX : ∀ i j, Measurable fun x => svdMatrix s (T x).1 (T x).2 i j := fun i j =>
    (measurable_svdMatrix s i j).comp hT
  have hgX : ∀ i j, Measurable fun x => g (revealed Ω (svdMatrix s (T x).1 (T x).2)) i j := fun i j =>
    (hg i j).comp (measurable_revealed Ω hX)
  exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((hX i j).sub (hgX i j)).pow_const 2) measurable_const

theorem fxm_piece_measurable {n l : ℕ} (s : Fin n → ℝ) (ε δ : ℝ) {Ω : Finset (Fin n × Fin n)}
    (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) (e : Coord n ≃ Ω ⊕ Fin l)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) (f : Fin l → PairIndex n) :
    MeasurableSet (fxmPiece s ε δ g e z f) := by
  have hdet : Continuous fun x => (fderiv ℝ (chartMap s z e f) x).det :=
    ContinuousLinearMap.continuous_det.comp ((chartMap_contDiff s z e f).continuous_fderiv one_ne_zero)
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := pack_secondCountable n
  exact (measurableSet_le measurable_const hdet.abs.measurable).inter
    (fxm_measurableSet_close s _ g hg (fxm_translate_continuous z).measurable)

/-- The volume of a piece. -/
theorem fxm_piece_volume {n l : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ i, s i ≤ L) {w ε δ : ℝ} (hε : 0 < ε) (hεw : ε ≤ w) (hδ : 0 < δ) {Ω : Finset (Fin n × Fin n)}
    (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) (e : Coord n ≃ Ω ⊕ Fin l)
    (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) {f : Fin l → PairIndex n}
    (hf : Function.Injective f) :
    volume (fxmPiece s ε δ g e z f) ≤
      ENNReal.ofReal (4 ^ (2 * n ^ 2) * (Real.exp (Real.pi * (n : ℝ) ^ 2) * (L * √(n : ℝ) / n) ^ Ω.card *
        (5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) *
          (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l))) / δ) := by
  have hw : 0 < w := hε.trans_le hεw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : 0 < L * √(n : ℝ) := mul_pos hL0 (Real.sqrt_pos.2 hn0)
  obtain ⟨P, hP⟩ : ∃ P, P = fxmPiece s ε δ g e z f := ⟨_, rfl⟩
  have hPm : MeasurableSet P := by rw [hP]; exact fxm_piece_measurable s ε δ g hg e z f
  have hPd : ∀ x ∈ P, δ ≤ |(fderiv ℝ (chartMap s z e f) x).det| := fun x hx => by rw [hP] at hx; exact hx.1
  have hPc : ∀ x ∈ P, ∑ i, ∑ j, (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 i j -
      g (revealed Ω (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2)) i j) ^ 2 ≤ ε ^ 2 * n := fun x hx => by
    rw [hP] at hx; exact hx.2
  rw [← hP]
  -- the image lies in a set with small fibres over a ball
  obtain ⟨Bo, hBo⟩ : ∃ Bo : Set (Ω → ℝ), Bo = {y | ∑ a, (y a - (fun _ => 0 : Ω → ℝ) a) ^ 2 ≤ (L * √(n : ℝ)) ^ 2} :=
    ⟨_, rfl⟩
  have hBoc : IsClosed Bo := by
    rw [hBo]
    exact isClosed_le (continuous_finsetSum _ fun a _ => ((continuous_apply a).sub continuous_const).pow 2)
      continuous_const
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Coord n → ℝ), Z = {y | (fun a => y (e.symm (Sum.inl a))) ∈ Bo} ∩
      {y | ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ j, y (e.symm (Sum.inr j)) =
          pairEntry (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (f j)) ∧
        ∑ i, ∑ j, (svdMatrix s U V i j - g (fun a => y (e.symm (Sum.inl a))) i j) ^ 2 ≤ ε ^ 2 * n} := ⟨_, rfl⟩
  have hZm : MeasurableSet Z := by
    rw [hZ]
    refine MeasurableSet.inter ?_ (measurableSet_nearby s e f g hg (ε ^ 2 * n))
    have hc : Continuous fun (y : Coord n → ℝ) (a : Ω) => y (e.symm (Sum.inl a)) :=
      continuous_pi fun a => continuous_apply _
    exact hc.measurable hBoc.measurableSet
  have hsub : chartMap s z e f '' P ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩
    have ho : (fun a => chartMap s z e f x (e.symm (Sum.inl a))) =
        revealed Ω (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2) := by
      funext a
      change Sum.elim _ _ (e (e.symm (Sum.inl a))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hZ]
    refine ⟨?_, (pairTranslate z x).1, (pairTranslate z x).2, fun j => ?_, ?_⟩
    · change (fun a => chartMap s z e f x (e.symm (Sum.inl a))) ∈ Bo
      rw [ho, hBo]
      change ∑ a : Ω, (svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 a.1.1 a.1.2 - 0) ^ 2 ≤ _
      simp only [sub_zero]
      calc ∑ a : Ω, svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 a.1.1 a.1.2 ^ 2
          = ∑ a ∈ Ω, svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 a.1 a.2 ^ 2 :=
            Finset.sum_coe_sort Ω fun a => svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 a.1 a.2 ^ 2
        _ ≤ ∑ a : Fin n × Fin n, svdMatrix s (pairTranslate z x).1 (pairTranslate z x).2 a.1 a.2 ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
        _ = ∑ k, s k ^ 2 := by rw [← fxm_sum_sq s (pairTranslate z x).1 (pairTranslate z x).2, Fintype.sum_prod_type]
        _ ≤ ∑ _k : Fin n, L ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (hs k) (hL k) 2
        _ = (L * √(n : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt hn0.le,
              mul_comm]
    · change Sum.elim _ _ (e (e.symm (Sum.inr j))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    · rw [ho]
      exact hPc x hx
  have hfib : ∀ y : Ω → ℝ, volume {v : Fin l → ℝ | (fun d => Sum.elim y v (e d)) ∈ Z} ≤
      ENNReal.ofReal (5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) *
        (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l)) := by
    intro y
    refine (measure_mono fun v hv => ?_).trans (fxm_fibre hn hs hε hεw (g y) hf)
    have hv' : (fun d => Sum.elim y v (e d)) ∈ Z := hv
    rw [hZ] at hv'
    obtain ⟨U, V, h1, h2⟩ := hv'.2
    have hy : (fun a => Sum.elim y v (e (e.symm (Sum.inl a)))) = y := by
      funext a
      rw [Equiv.apply_symm_apply, Sum.elim_inl]
    refine ⟨U, V, fun j => ?_, ?_⟩
    · have h3 := h1 j
      change Sum.elim y v (e (e.symm (Sum.inr j))) = _ at h3
      rwa [Equiv.apply_symm_apply, Sum.elim_inr] at h3
    · rwa [hy] at h2
  have hZv := volume_le_of_fibres e hZm (B := Bo) (fun y hy => by rw [hZ] at hy; exact hy.1) _ hfib
  have hBv : volume Bo ≤
      ENNReal.ofReal (Real.exp (Real.pi * (n : ℝ) ^ 2) * (L * √(n : ℝ) / n) ^ Ω.card) := by
    have h := volume_ball_le (fun _ : Ω => (0 : ℝ)) hρ (N := (n : ℝ) ^ 2) (pow_pos hn0 2)
    rw [Real.sqrt_sq hn0.le, Fintype.card_coe] at h
    rw [hBo]
    exact h
  -- change of variables
  have h1 : ENNReal.ofReal δ * volume P ≤ ∫⁻ x in P, ENNReal.ofReal |(fderiv ℝ (chartMap s z e f) x).det| := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hPm fun x hx => ENNReal.ofReal_le_ofReal (hPd x hx)
  have hcount : ∀ y, {x | x ∈ P ∧ chartMap s z e f x = y ∧ (fderiv ℝ (chartMap s z e f) x).det ≠ 0}.encard ≤
      ((4 ^ (2 * n ^ 2) : ℕ) : ℕ∞) := by
    intro y
    refine le_trans (Set.encard_le_encard ?_) (encard_regular_chart_le s z e f y)
    rintro x ⟨-, hx1, hx2⟩
    exact ⟨hx1, hx2⟩
  have h2 := lintegral_abs_det_fderiv_le volume (chartMap_contDiff s z e f) hPm (4 ^ (2 * n ^ 2)) hcount
  have h4 : ((4 ^ (2 * n ^ 2) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 ^ (2 * n ^ 2)) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h5 : ENNReal.ofReal δ * volume P ≤
      ENNReal.ofReal (4 ^ (2 * n ^ 2) * (Real.exp (Real.pi * (n : ℝ) ^ 2) * (L * √(n : ℝ) / n) ^ Ω.card *
        (5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) *
          (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l)))) := by
    refine (h1.trans h2).trans ?_
    rw [h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl ((measure_mono hsub).trans (hZv.trans (mul_le_mul' hBv le_rfl)))
  rw [ENNReal.ofReal_div_of_pos hδ, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hδ).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h5

/-- If the observations see the fast directions, then some choice of extra entries gives a large Jacobian. -/
theorem fxm_exists_rows {n l : ℕ} (s : Fin n → ℝ) {κ : ℝ} (hκ : 0 < κ) {Ω : Finset (Fin n × Fin n)}
    (e : Coord n ≃ Ω ⊕ Fin l) (z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Coord n → ℝ) (h1 : 2 * ∑ p, x (Sum.inl p) ^ 2 ≤ n) (h2 : 2 * ∑ p, x (Sum.inr p) ^ 2 ≤ n)
    (hsees : Sees κ s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
      ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) Ω) :
    ∃ J : Finset (PairIndex n), J.card = l ∧ ∀ f : Fin l → PairIndex n, Function.Injective f → (∀ j, f j ∈ J) →
      (1 / 2) ^ n ^ 2 * (√κ ^ Ω.card * Real.exp (-(n : ℝ) ^ 2)) ≤ |(fderiv ℝ (chartMap s z e f) x).det| := by
  have hU : ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ).transpose *
      ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (pairTranslate z x).1.2
  have hV : ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ).transpose *
      ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (pairTranslate z x).2.2
  obtain ⟨M, hM⟩ : ∃ M, M = (tangentMatrix s ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ)
    ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)).submatrix (Subtype.val : Ω → Fin n × Fin n) id := ⟨_, rfl⟩
  have h3 : κ ^ Ω.card ≤ (M * M.transpose).det := by
    rw [hM]
    exact hsees
  obtain ⟨J, hJ, hrow⟩ := exists_extra_rows e M _ (frameMatrix_gram hU hV) ((pow_pos hκ _).trans_le h3)
  refine ⟨J, hJ, fun f hf hfJ => ?_⟩
  have h4 := hrow f hf hfJ
  have h5 := abs_det_stackRows_le s z e f x h1 h2
  rw [← hM] at h5
  have hcard : (Fintype.card (PairIndex n) : ℝ) = 2 * (n : ℝ) ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h6 : √κ ^ Ω.card * Real.exp (-(n : ℝ) ^ 2) ≤ |(stackRows e M (frameMatrix
      ((pairTranslate z x).1 : Matrix (Fin n) (Fin n) ℝ) ((pairTranslate z x).2 : Matrix (Fin n) (Fin n) ℝ)) f).det| := by
    refine le_trans (le_abs_self _) (sq_le_sq.1 (le_trans (le_of_eq ?_) (le_trans
      (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) h4)))
    rw [mul_pow, ← pow_mul, mul_comm Ω.card 2, pow_mul, Real.sq_sqrt hκ.le, ← Real.exp_nat_mul, hcard]
    congr 2
    push_cast
    ring
  calc (1 / 2) ^ n ^ 2 * (√κ ^ Ω.card * Real.exp (-(n : ℝ) ^ 2))
      ≤ (1 / 2) ^ n ^ 2 * (2 ^ n ^ 2 * |(fderiv ℝ (chartMap s z e f) x).det|) :=
        mul_le_mul_of_nonneg_left (h6.trans h5) (by positivity)
    _ = |(fderiv ℝ (chartMap s z e f) x).det| := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

/-- The bound for a fixed set of positions, with all constants. -/
theorem fxm_bound {n l : ℕ} (hn : 1 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ i, s i ≤ L) {w ε κ : ℝ} (hε : 0 < ε) (hεw : ε ≤ w) (hκ : 0 < κ) {Ω : Finset (Fin n × Fin n)}
    (hl : Ω.card + l = Fintype.card (Coord n)) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ i j, Measurable fun y => g y i j) :
    (μ.prod μ) {z | Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω ∧
        ∑ i, ∑ j, (svdMatrix s z.1 z.2 i j - g (revealed Ω (svdMatrix s z.1 z.2)) i j) ^ 2 ≤ ε ^ 2 * n} ≤
      ENNReal.ofReal (5 ^ (2 * n ^ 2) * (2 ^ (2 * n ^ 2) * ((2 * √(n : ℝ)) ^ Fintype.card (Coord n) *
        (4 ^ (2 * n ^ 2) * (Real.exp (Real.pi * (n : ℝ) ^ 2) * (L * √(n : ℝ) / n) ^ Ω.card *
          (5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) *
            (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l))) /
          ((1 / 2) ^ n ^ 2 * (√κ ^ Ω.card * Real.exp (-(n : ℝ) ^ 2))))))) := by
  classical
  have hw : 0 < w := hε.trans_le hεw
  have hδ : 0 < (1 / 2 : ℝ) ^ n ^ 2 * (√κ ^ Ω.card * Real.exp (-(n : ℝ) ^ 2)) := by
    have := Real.sqrt_pos.2 hκ
    positivity
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = (1 / 2 : ℝ) ^ n ^ 2 * (√κ ^ Ω.card * Real.exp (-(n : ℝ) ^ 2)) := ⟨_, rfl⟩
  rw [← hδe] at hδ ⊢
  have he : Fintype.card (Coord n) = Fintype.card (Ω ⊕ Fin l) :=
    hl.symm.trans (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin])
  obtain ⟨e, -⟩ : ∃ e : Coord n ≃ Ω ⊕ Fin l, e = e := ⟨Fintype.equivOfCardEq he, rfl⟩
  have hne : Nonempty (PairIndex n) := ⟨Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hf : ∀ J : Finset (PairIndex n), ∃ f : Fin l → PairIndex n, J.card = l →
      Function.Injective f ∧ ∀ j, f j ∈ J := by
    intro J
    by_cases hJ : J.card = l
    · refine ⟨fun j => ((J.equivFinOfCardEq hJ).symm j).1, fun _ => ⟨fun a b hab => ?_, fun j => ?_⟩⟩
      · exact (J.equivFinOfCardEq hJ).symm.injective (Subtype.ext hab)
      · exact ((J.equivFinOfCardEq hJ).symm j).2
    · exact ⟨fun _ => hne.some, fun h => absurd h hJ⟩
  choose f hf using hf
  obtain ⟨A, -, hAc, hA⟩ := exists_orthogonal_net
    (Set.univ : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ))
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 4 ^ (2 * n ^ 2) * (Real.exp (Real.pi * (n : ℝ) ^ 2) *
      (L * √(n : ℝ) / n) ^ Ω.card * (5 ^ (2 * n ^ 2) *
        (4 * w / ε) ^ (Fintype.card (Coord n) - fastCount (blockLabel w s)) *
          (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l))) / δ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    positivity
  rw [← hv]
  have hpiece : ∀ z₀ ∈ A, ∀ J ∈ Finset.powersetCard l (Finset.univ : Finset (PairIndex n)),
      (μ.prod μ) (pairTranslate z₀ '' fxmPiece s ε δ g e z₀ (f J)) ≤
        ENNReal.ofReal ((2 * √(n : ℝ)) ^ Fintype.card (Coord n) * v) := by
    intro z₀ _ J hJ
    refine (haar_prod_image_le μ z₀ (fxm_piece_measurable s ε δ g hg e z₀ (f J))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), hv]
    exact mul_le_mul' le_rfl (fxm_piece_volume hn hs hL0 hL hε hεw hδ g hg e z₀
      (hf J (Finset.mem_powersetCard.1 hJ).2).1)
  have hcover : {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω ∧
        ∑ i, ∑ j, (svdMatrix s z.1 z.2 i j - g (revealed Ω (svdMatrix s z.1 z.2)) i j) ^ 2 ≤ ε ^ 2 * n} ⊆
      ⋃ z₀ ∈ A, ⋃ J ∈ Finset.powersetCard l (Finset.univ : Finset (PairIndex n)),
        pairTranslate z₀ '' fxmPiece s ε δ g e z₀ (f J) := by
    rintro z ⟨hsees, hclose⟩
    obtain ⟨z₀, hz₀, x, rfl, hx1, hx2⟩ := hA z (Set.mem_univ z)
    obtain ⟨J, hJ, hrow⟩ := fxm_exists_rows s hκ e z₀ x hx1.sum_sq_le hx2.sum_sq_le hsees
    refine Set.mem_iUnion₂.2 ⟨z₀, hz₀, Set.mem_iUnion₂.2 ⟨J, ?_, x, ⟨?_, hclose⟩, rfl⟩⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ⟩
    · rw [hδe]
      exact hrow (f J) (hf J hJ).1 (hf J hJ).2
  have hJc : (((Finset.powersetCard l (Finset.univ : Finset (PairIndex n))).card : ℕ) : ℝ) ≤ 2 ^ (2 * n ^ 2) := by
    have h1 : (Finset.powersetCard l (Finset.univ : Finset (PairIndex n))).card ≤ 2 ^ (2 * n ^ 2) := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_finset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      congr 1
      ring
    exact_mod_cast h1
  have hAc' : (A.card : ℝ) ≤ 5 ^ (2 * n ^ 2) := by exact_mod_cast hAc
  have hq : 0 ≤ (2 * √(n : ℝ)) ^ Fintype.card (Coord n) * v := by positivity
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le A _).trans ?_)
  have hinner : ∀ z₀ ∈ A, (μ.prod μ) (⋃ J ∈ Finset.powersetCard l (Finset.univ : Finset (PairIndex n)),
      pairTranslate z₀ '' fxmPiece s ε δ g e z₀ (f J)) ≤
        ENNReal.ofReal (2 ^ (2 * n ^ 2) * ((2 * √(n : ℝ)) ^ Fintype.card (Coord n) * v)) := by
    intro z₀ hz₀
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (hpiece z₀ hz₀)).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJc hq)
  refine (Finset.sum_le_card_nsmul A _ _ hinner).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAc' (by positivity))

/-- Powers of a number with a bounded exponent. -/
theorem fxm_pow_le {x : ℝ} (hx : 0 ≤ x) {j N : ℕ} (hj : j ≤ N) : x ^ j ≤ max x 1 ^ N :=
  (pow_le_pow_left₀ hx (le_max_left x 1) j).trans (pow_le_pow_right₀ (le_max_right x 1) hj)

theorem fxm_algebra (a₁ a₂ a₄ P Q h L k W X t ε : ℝ) (N m p q : ℕ) :
    a₁ ^ (2 * N) * (a₂ ^ (2 * N) * ((a₂ * t) ^ (m + (q + p)) * (a₄ ^ (2 * N) * (P ^ N * (L * t⁻¹) ^ m *
      (a₁ ^ (2 * N) * (W * ε⁻¹) ^ p * (P ^ N * (X * ε * t⁻¹) ^ (q + p)))) / (h ^ N * (k ^ m * Q ^ N))))) =
    (a₁ ^ 2 * a₂ ^ 2 * a₄ ^ 2 * a₁ ^ 2 * P * P * h⁻¹ * Q⁻¹) ^ N *
      (a₂ ^ (m + (q + p)) * L ^ m * W ^ p * X ^ (q + p) * k⁻¹ ^ m) *
      ((t * t⁻¹) ^ (m + (q + p)) * (ε * ε⁻¹) ^ p) * ε ^ q := by
  simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow, pow_add, pow_mul]
  ring

/-- The powers of `n` cancel, and the power of `ε` is the number of fast directions minus the number of positions. -/
theorem fxm_constant {L w κ : ℝ} (hL : 0 < L) (hw : 0 < w) (hκ : 0 < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m l r D : ℕ, 1 ≤ n → m + l = D → r ≤ D → m ≤ r → D ≤ n ^ 2 → ∀ ε : ℝ, 0 < ε →
      5 ^ (2 * n ^ 2) * (2 ^ (2 * n ^ 2) * ((2 * √(n : ℝ)) ^ D *
        (4 ^ (2 * n ^ 2) * (Real.exp (Real.pi * (n : ℝ) ^ 2) * (L * √(n : ℝ) / n) ^ m *
          (5 ^ (2 * n ^ 2) * (4 * w / ε) ^ (D - r) *
            (Real.exp (Real.pi * (n : ℝ) ^ 2) * (12 * ε / w * √(n : ℝ) / n) ^ l))) /
          ((1 / 2) ^ n ^ 2 * (√κ ^ m * Real.exp (-(n : ℝ) ^ 2)))))) ≤ C ^ n ^ 2 * ε ^ (r - m) := by
  have hk := Real.sqrt_pos.2 hκ
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 5 ^ 2 * 2 ^ 2 * 4 ^ 2 * 5 ^ 2 * Real.exp Real.pi * Real.exp Real.pi *
    (1 / 2)⁻¹ * (Real.exp (-1))⁻¹ := ⟨_, rfl⟩
  have hc₀1 : 1 ≤ c₀ := by
    have h1 : 1 ≤ Real.exp Real.pi := Real.one_le_exp Real.pi_pos.le
    have h2 : 1 ≤ (Real.exp (-1))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
      exact Real.one_le_exp zero_le_one
    have h3 : 1 ≤ Real.exp Real.pi * Real.exp Real.pi := one_le_mul_of_one_le_of_one_le h1 h1
    have h4 : 1 ≤ Real.exp Real.pi * Real.exp Real.pi * (Real.exp (-1))⁻¹ := one_le_mul_of_one_le_of_one_le h3 h2
    rw [hc₀]
    calc (1 : ℝ) ≤ 80000 * (Real.exp Real.pi * Real.exp Real.pi * (Real.exp (-1))⁻¹) := by linarith
      _ = _ := by ring
  refine ⟨c₀ * (max 2 1 * max L 1 * max (4 * w) 1 * max (12 / w) 1 * max (√κ)⁻¹ 1), ?_, ?_⟩
  · refine one_le_mul_of_one_le_of_one_le hc₀1 ?_
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_) ?_) ?_ <;> exact le_max_right _ _
  intro n m l r D hn hl hr hm hD ε hε
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain rfl : l = q + p := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hE : Real.exp (Real.pi * (n : ℝ) ^ 2) = Real.exp Real.pi ^ n ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE' : Real.exp (-(n : ℝ) ^ 2) = Real.exp (-1) ^ n ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have htn : √(n : ℝ) / n = (√(n : ℝ))⁻¹ := by
    rw [div_eq_iff hn0.ne', inv_mul_eq_div, eq_div_iff ht.ne', Real.mul_self_sqrt hn0.le]
  have h1 : L * √(n : ℝ) / n = L * (√(n : ℝ))⁻¹ := by rw [mul_div_assoc, htn]
  have h2 : 12 * ε / w * √(n : ℝ) / n = 12 / w * ε * (√(n : ℝ))⁻¹ := by
    rw [mul_div_assoc, htn]
    ring
  have h3 : 4 * w / ε = 4 * w * ε⁻¹ := div_eq_mul_inv _ _
  have h4 : m + q + p - (m + q) = p := by omega
  have h5 : m + q - m = q := by omega
  rw [h4, h5, hE, hE', h1, h2, h3, add_assoc, fxm_algebra, mul_inv_cancel₀ ht.ne', mul_inv_cancel₀ hε.ne', one_pow,
    one_pow, mul_one, mul_one, ← hc₀]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_pow c₀]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hc₀1) _)
  have hR : (max 2 1 * max L 1 * max (4 * w) 1 * max (12 / w) 1 * max (√κ)⁻¹ 1) ^ n ^ 2 =
      max 2 1 ^ n ^ 2 * max L 1 ^ n ^ 2 * max (4 * w) 1 ^ n ^ 2 * max (12 / w) 1 ^ n ^ 2 *
        max (√κ)⁻¹ 1 ^ n ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
  rw [hR]
  have g1 : (2 : ℝ) ^ (m + (q + p)) ≤ max 2 1 ^ n ^ 2 := fxm_pow_le (by norm_num) (by omega)
  have g2 : L ^ m ≤ max L 1 ^ n ^ 2 := fxm_pow_le hL.le (by omega)
  have g3 : (4 * w) ^ p ≤ max (4 * w) 1 ^ n ^ 2 := fxm_pow_le (by positivity) (by omega)
  have g4 : (12 / w) ^ (q + p) ≤ max (12 / w) 1 ^ n ^ 2 := fxm_pow_le (by positivity) (by omega)
  have g5 : (√κ)⁻¹ ^ m ≤ max (√κ)⁻¹ 1 ^ n ^ 2 := fxm_pow_le (by positivity) (by omega)
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul g1 g2 (by positivity) (by positivity)) g3 (by positivity)
    (by positivity)) g4 (by positivity) (by positivity)) g5 (by positivity) (by positivity)

theorem fxm_card_coord (n : ℕ) : Fintype.card (Coord n) ≤ n ^ 2 := by
  have hf : Function.Injective (Sum.elim (fun p : SkewIndex n => p.1) fun p : SkewIndex n => p.1.swap) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h1 : a.1 = b.1.swap := h
      have h2 := a.2
      rw [h1] at h2
      exact absurd h2 (not_lt.2 b.2.le)
    · have h1 : a.1.swap = b.1 := h
      have h2 := b.2
      rw [← h1] at h2
      exact absurd h2 (not_lt.2 a.2.le)
    · exact congrArg Sum.inr (Subtype.ext (Prod.swap_injective h))
  refine (Fintype.card_le_of_injective _ hf).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- **The bound for a fixed set of positions.** The constant `C` depends on the bound `L` for the singular values, on the
width `w` of the blocks and on `κ`. -/
theorem exists_fixed_mask_constant {L w κ : ℝ} (hL : 0 < L) (hw : 0 < w) (hκ : 0 < κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (∀ i, s i ≤ L) →
      ∀ ε : ℝ, 0 < ε → ε ≤ w → ∀ Ω : Finset (Fin n × Fin n), Ω.card ≤ fastCount (blockLabel w s) →
        ∀ (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
          (g : (Ω → ℝ) → Matrix (Fin n) (Fin n) ℝ), (∀ i j, Measurable fun y => g y i j) →
          (μ.prod μ) {z | Sees κ s (z.1 : Matrix (Fin n) (Fin n) ℝ) (z.2 : Matrix (Fin n) (Fin n) ℝ) Ω ∧
              ∑ i, ∑ j, (svdMatrix s z.1 z.2 i j - g (revealed Ω (svdMatrix s z.1 z.2)) i j) ^ 2 ≤ ε ^ 2 * n} ≤
            ENNReal.ofReal (C ^ n ^ 2 * ε ^ (fastCount (blockLabel w s) - Ω.card)) := by
  obtain ⟨C, hC1, hC⟩ := fxm_constant hL hw hκ
  refine ⟨C, hC1, fun n hn s hs hsL ε hε hεw Ω hΩ μ _ _ g hg => ?_⟩
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (hΩ.trans (fastCount_le (blockLabel w s)))
  exact (fxm_bound hn hs hL hsL hε hεw hκ hl.symm μ g hg).trans (ENNReal.ofReal_le_ofReal
    (hC n Ω.card l _ _ hn hl.symm (fastCount_le _) hΩ (fxm_card_coord n) ε hε))

end OrthogonalCompletion

end
