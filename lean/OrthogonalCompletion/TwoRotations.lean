module

public import OrthogonalCompletion.Averaging
public import OrthogonalCompletion.HaarProduct
public import OrthogonalCompletion.Impossibility
public import OrthogonalCompletion.PlaneRotation
public import OrthogonalCompletion.Packing
public import OrthogonalCompletion.TwoAngles
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Rotating two rows and two columns

Let `X = U S Vᵀ`, and let `Y` be a matrix of the same form with the same revealed entries. Rotate two rows and two
columns of `X`. If three corners of the rectangle in these rows and columns are revealed, then the entry of `Y` at the
fourth corner is, up to sign, the entry of `X` there or at the opposite corner.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Filter
open scoped symmDiff

/-- A property of a set `B` of matrices. First, two matrices in `B` with the same revealed entries outside the rows `i`
and `j` agree outside these rows. Second, if three matrices in `B` agree outside these rows, then a linear relation
between their rows `i` holds as soon as it holds at the revealed positions. -/
def RowGood {n : ℕ} (Ω : Finset (Fin n × Fin n)) (i j : Fin n) (B : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  (∀ Y ∈ B, ∀ Y' ∈ B, (∀ a ∈ Ω, a.1 ≠ i → a.1 ≠ j → Y a.1 a.2 = Y' a.1 a.2) →
    ∀ a b, a ≠ i → a ≠ j → Y a b = Y' a b) ∧
  ∀ Y₁ ∈ B, ∀ Y₂ ∈ B, ∀ Y₃ ∈ B, (∀ a b, a ≠ i → a ≠ j → Y₁ a b = Y₂ a b) →
    (∀ a b, a ≠ i → a ≠ j → Y₁ a b = Y₃ a b) → ∀ α β : ℝ,
      (∀ b, (i, b) ∈ Ω → Y₃ i b = α * Y₁ i b + β * Y₂ i b) → ∀ b, Y₃ i b = α * Y₁ i b + β * Y₂ i b

/-- A measurable set of positive area contains the nine points of a grid. -/
theorem exists_grid {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (h0 : (volume : Measure (ℝ × ℝ)) E ≠ 0) :
    ∃ x y : Fin 3 → ℝ, Function.Injective x ∧ Function.Injective y ∧ ∀ p q, (x p, y q) ∈ E := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, volume (E ∩ Metric.ball 0 (n : ℝ)) ≠ 0 := by
    by_contra h
    apply h0
    have hE' : E = ⋃ n : ℕ, E ∩ Metric.ball 0 (n : ℝ) := by
      rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
    rw [hE']
    exact measure_iUnion_null fun n => not_not.1 (not_exists.1 h n)
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℝ), S = E ∩ Metric.ball 0 (n : ℝ) := ⟨_, rfl⟩
  have hSm : MeasurableSet S := hS ▸ hE.inter measurableSet_ball
  have hfin : volume S ≠ ⊤ := by
    rw [hS]
    exact measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ → C(ℝ × ℝ, ℝ × ℝ), ∀ v e z, f v e z = z + e • v :=
    ⟨fun v => (ContinuousMap.mk (fun w : ℝ × (ℝ × ℝ) => w.2 + w.1 • v) (by fun_prop)).curry,
      fun _ _ _ => rfl⟩
  have hfc : ∀ v, Continuous (f v) := by
    intro v
    have h : f v = (ContinuousMap.mk (fun w : ℝ × (ℝ × ℝ) => w.2 + w.1 • v) (by fun_prop)).curry := by
      funext e
      ext1 z
      exact hf v e z
    rw [h]
    exact ContinuousMap.continuous _
  have hpres : ∀ v e, MeasurePreserving (f v e) (volume : Measure (ℝ × ℝ)) volume := by
    intro v e
    have h : ⇑(f v e) = fun z => z + e • v := funext (hf v e)
    rw [h]
    exact measurePreserving_add_right volume (e • v)
  have h00 : ∀ v, f v 0 ⁻¹' S = S := by
    intro v
    ext z
    rw [Set.mem_preimage, hf, zero_smul, add_zero]
  have ht : ∀ v, Tendsto (fun e => volume ((f v e ⁻¹' S) ∆ S)) (𝓝 0) (𝓝 0) := by
    intro v
    have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (ℝ × ℝ))) (l := 𝓝 (0 : ℝ)) (f := f v) (g := f v 0) (s := S)
      ((hfc v).tendsto 0) (Eventually.of_forall (hpres v)) (hpres v 0) hSm.nullMeasurableSet hfin
    simpa only [h00] using h
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 × Fin 3 → ℝ × ℝ, ∀ k, V k = (((k.1 : ℕ) : ℝ), ((k.2 : ℕ) : ℝ)) :=
    ⟨_, fun _ => rfl⟩
  have hsum : Tendsto (fun e => ∑ k, volume ((f (V k) e ⁻¹' S) ∆ S)) (𝓝 0) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3 × Fin 3)) fun k _ => ht (V k)
    simpa only [Finset.sum_const_zero] using h
  have hpos : 0 < volume S := pos_iff_ne_zero.2 (hS ▸ hn)
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∑ k, volume ((f (V k) e ⁻¹' S) ∆ S) < volume S :=
    (hsum.mono_left nhdsWithin_le_nhds).eventually_lt_const hpos
  obtain ⟨e, he, he0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hz : ∃ z ∈ S, ∀ k, z + e • V k ∈ S := by
    by_contra h
    have hsub : S ⊆ ⋃ k, (f (V k) e ⁻¹' S) ∆ S := by
      intro z hzS
      obtain ⟨k, hk⟩ := not_forall.1 fun hk => h ⟨z, hzS, hk⟩
      refine Set.mem_iUnion.2 ⟨k, Set.mem_symmDiff.2 (Or.inr ⟨hzS, ?_⟩)⟩
      rw [Set.mem_preimage, hf]
      exact hk
    exact absurd ((measure_mono hsub).trans (measure_iUnion_fintype_le volume _)) (not_le.2 he)
  obtain ⟨z, -, hz⟩ := hz
  have he' : e ≠ 0 := ne_of_gt he0
  have hinj : ∀ t : ℝ, Function.Injective fun p : Fin 3 => t + e * ((p : ℕ) : ℝ) := by
    intro t p p' h
    have h1 := mul_left_cancel₀ he' (add_left_cancel h)
    exact Fin.ext (Nat.cast_injective h1)
  refine ⟨fun p => z.1 + e * ((p : ℕ) : ℝ), fun q => z.2 + e * ((q : ℕ) : ℝ), hinj _, hinj _, fun p q => ?_⟩
  have h := hz (p, q)
  rw [hV, hS] at h
  exact h.1

/-- The matrix `X` with the rows `i`, `j` rotated by `θ` and the columns `k`, `l` rotated by `φ`. -/
noncomputable def two_rot {n : ℕ} (i j k l : Fin n) (θ φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  rot_act i j (Real.cos θ) (Real.sin θ) (rot_act k l (Real.cos φ) (Real.sin φ) X.transpose).transpose

theorem two_rot_eq {n : ℕ} (i j k l : Fin n) (θ φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    two_rot i j k l θ φ X = rot_act i j (Real.cos θ) (Real.sin θ) 1 * X *
      (rot_act k l (Real.cos φ) (Real.sin φ) 1).transpose := by
  have h : (rot_act k l (Real.cos φ) (Real.sin φ) X.transpose).transpose =
      X * (rot_act k l (Real.cos φ) (Real.sin φ) 1).transpose := by
    rw [← rot_act_eq_mul k l _ _ X.transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [two_rot, h, Matrix.mul_assoc, rot_act_eq_mul i j]

theorem two_rot_transpose {n : ℕ} (i j k l : Fin n) (θ φ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (two_rot i j k l θ φ X).transpose =
      rot_act k l (Real.cos φ) (Real.sin φ) (rot_act i j (Real.cos θ) (Real.sin θ) X).transpose := by
  rw [two_rot_eq, ← rot_act_eq_mul i j _ _ X,
    ← rot_act_eq_mul k l _ _ (rot_act i j (Real.cos θ) (Real.sin θ) 1 * X).transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem two_svd {n : ℕ} (s : Fin n → ℝ) {i j k l : Fin n} (hij : j ≠ i) (hkl : l ≠ k) (θ φ : ℝ)
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    svdMatrix s (rot_R hij θ * U) (rot_R hkl φ * V) = two_rot i j k l θ φ (svdMatrix s U V) := by
  rw [← svdMatrix_mul, two_rot_eq]
  rfl

theorem two_sum_sq {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ a : Fin n × Fin n, svdMatrix s U V a.1 a.2 ^ 2 = ∑ a, s a ^ 2 := by
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
  have hV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
  have h1 : ∑ a : Fin n × Fin n, svdMatrix s U V a.1 a.2 ^ 2 =
      Matrix.trace (svdMatrix s U V * (svdMatrix s U V).transpose) := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h2 : svdMatrix s U V * (svdMatrix s U V).transpose =
      (U : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal s * Matrix.diagonal s *
        (U : Matrix (Fin n) (Fin n) ℝ).transpose) := by
    simp only [svdMatrix, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℝ).transpose, hV, Matrix.one_mul]
  rw [h1, h2, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun a _ => (sq (s a)).symm

/-- The matrices for which some alternative from `K` has an entry at `(i, k)` that is not allowed. -/
def two_bad {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j k l : Fin n)
    (K : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) :=
  {z | ∃ z' ∈ K, (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) ∧
    svdMatrix s z'.1 z'.2 i k ^ 2 ≠ svdMatrix s z.1 z.2 i k ^ 2 ∧
    svdMatrix s z'.1 z'.2 i k ^ 2 ≠ svdMatrix s z.1 z.2 j l ^ 2}

theorem two_bad_measurable {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j k l : Fin n)
    {K : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)} (hK : IsCompact K) :
    MeasurableSet (two_bad s Ω i j k l K) := by
  have := pack_compactSpace n
  have := pack_secondCountable n
  have hc : ∀ a b, Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      svdMatrix s z.1 z.2 a b := by
    intro a b
    have h1 : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        (z.1 : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        (z.2 : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val.comp continuous_snd
    exact ((h1.matrix_mul continuous_const).matrix_mul h2.matrix_transpose).matrix_elem a b
  obtain ⟨g, hg⟩ : ∃ g : (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) ×
      (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) → ℝ,
      g = fun w => (svdMatrix s w.2.1 w.2.2 i k ^ 2 - svdMatrix s w.1.1 w.1.2 i k ^ 2) *
        (svdMatrix s w.2.1 w.2.2 i k ^ 2 - svdMatrix s w.1.1 w.1.2 j l ^ 2) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    exact ((((hc i k).comp continuous_snd).pow 2).sub (((hc i k).comp continuous_fst).pow 2)).mul
      ((((hc i k).comp continuous_snd).pow 2).sub (((hc j l).comp continuous_fst).pow 2))
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Set ((Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) ×
      (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)),
      C = fun r : ℕ => {w | w.2 ∈ K} ∩
        (⋂ a ∈ Ω, {w | svdMatrix s w.2.1 w.2.2 a.1 a.2 = svdMatrix s w.1.1 w.1.2 a.1 a.2}) ∩
        {w | 1 / ((r : ℝ) + 1) ≤ |g w|} := ⟨_, rfl⟩
  have hCc : ∀ r, IsClosed (C r) := by
    intro r
    rw [hC]
    refine ((hK.isClosed.preimage continuous_snd).inter (isClosed_biInter fun a _ => ?_)).inter
      (isClosed_le continuous_const hgc.abs)
    exact isClosed_eq ((hc a.1 a.2).comp continuous_snd) ((hc a.1 a.2).comp continuous_fst)
  have heq : two_bad s Ω i j k l K = ⋃ r, Prod.fst '' C r := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨z', hz', hΩ, h1, h2⟩
      have h0 : 0 < |g (z, z')| := by
        rw [hg]
        exact abs_pos.2 (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2))
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt h0
      refine ⟨r, (z, z'), ?_, rfl⟩
      rw [hC]
      exact ⟨⟨hz', Set.mem_iInter₂.2 hΩ⟩, hr.le⟩
    · rintro ⟨r, w, hw, rfl⟩
      rw [hC] at hw
      obtain ⟨⟨hwK, hwΩ⟩, hwr⟩ := hw
      have h0 : g w ≠ 0 := abs_pos.1 (lt_of_lt_of_le Nat.one_div_pos_of_nat hwr)
      rw [hg] at h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      exact ⟨w.2, hwK, Set.mem_iInter₂.1 hwΩ, sub_ne_zero.1 h1, sub_ne_zero.1 h2⟩
  rw [heq]
  exact MeasurableSet.iUnion fun r => ((hCc r).isCompact.image continuous_fst).isClosed.measurableSet

/-- The argument at the nine points of the grid. -/
theorem two_contra {n : ℕ} (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i) (hkl : l ≠ k)
    (h₁ : (i, l) ∈ Ω) (h₂ : (j, k) ∈ Ω) (h₃ : (j, l) ∈ Ω) (X : Matrix (Fin n) (Fin n) ℝ) (x y : Fin 3 → ℝ)
    (hx : ∀ p q, p ≠ q → Real.sin (x p - x q) ≠ 0) (hy : ∀ p q, p ≠ q → Real.sin (y p - y q) ≠ 0)
    (Y : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℝ) (B : Set (Matrix (Fin n) (Fin n) ℝ))
    (BT : Set (Matrix (Fin n) (Fin n) ℝ)) (hB : RowGood Ω i j B) (hBT : RowGood (Ω.image Prod.swap) k l BT)
    (hYB : ∀ p q, Y p q ∈ B) (hYT : ∀ p q, (Y p q).transpose ∈ BT)
    (hΩ : ∀ p q, ∀ a ∈ Ω, Y p q a.1 a.2 = two_rot i j k l (x p) (y q) X a.1 a.2)
    (hsq : ∀ p q, ∑ a : Fin n × Fin n, Y p q a.1 a.2 ^ 2 =
      ∑ a : Fin n × Fin n, two_rot i j k l (x p) (y q) X a.1 a.2 ^ 2) :
    Y 0 0 i k ^ 2 = two_rot i j k l (x 0) (y 0) X i k ^ 2 ∨
      Y 0 0 i k ^ 2 = two_rot i j k l (x 0) (y 0) X j l ^ 2 := by
  have hrowX : ∀ p p' q a b, a ≠ i → a ≠ j →
      two_rot i j k l (x p) (y q) X a b = two_rot i j k l (x p') (y q) X a b := by
    intro p p' q a b hai haj
    simp only [two_rot, rot_act_other hai haj]
  have hcolX : ∀ p q q' a b, b ≠ k → b ≠ l →
      two_rot i j k l (x p) (y q) X a b = two_rot i j k l (x p) (y q') X a b := by
    intro p q q' a b hbk hbl
    have h : ∀ r, two_rot i j k l (x p) (y r) X a b =
        rot_act i j (Real.cos (x p)) (Real.sin (x p)) X a b := by
      intro r
      have h' := congrFun (congrFun (two_rot_transpose i j k l (x p) (y r) X) b) a
      rw [Matrix.transpose_apply, rot_act_other hbk hbl, Matrix.transpose_apply] at h'
      exact h'
    rw [h q, h q']
  have hrowY : ∀ p p' q a b, a ≠ i → a ≠ j → Y p q a b = Y p' q a b := by
    intro p p' q a b hai haj
    refine hB.1 (Y p q) (hYB p q) (Y p' q) (hYB p' q) (fun c hc h1 h2 => ?_) a b hai haj
    rw [hΩ p q c hc, hΩ p' q c hc]
    exact hrowX p p' q c.1 c.2 h1 h2
  have hcolY : ∀ p q q' a b, b ≠ k → b ≠ l → Y p q a b = Y p q' a b := by
    intro p q q' a b hbk hbl
    refine hBT.1 (Y p q).transpose (hYT p q) (Y p q').transpose (hYT p q') (fun c hc h1 h2 => ?_) b a hbk hbl
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    change Y p q d.1 d.2 = Y p q' d.1 d.2
    rw [hΩ p q d hd, hΩ p q' d hd]
    exact hcolX p q q' d.1 d.2 h1 h2
  have hrel : ∀ α β : ℝ, Real.cos (x 2) = α * Real.cos (x 0) + β * Real.cos (x 1) →
      Real.sin (x 2) = α * Real.sin (x 0) + β * Real.sin (x 1) → ∀ q,
      Y 2 q i k = α * Y 0 q i k + β * Y 1 q i k := by
    intro α β hc hs q
    refine hB.2 (Y 0 q) (hYB 0 q) (Y 1 q) (hYB 1 q) (Y 2 q) (hYB 2 q) (hrowY 0 1 q) (hrowY 0 2 q) α β
      (fun b hb => ?_) k
    have e : ∀ p, Y p q i b = two_rot i j k l (x p) (y q) X i b := fun p => hΩ p q (i, b) hb
    rw [e 0, e 1, e 2]
    simp only [two_rot, rot_act_i]
    rw [hc, hs]
    ring
  have hrel' : ∀ α β : ℝ, Real.cos (y 2) = α * Real.cos (y 0) + β * Real.cos (y 1) →
      Real.sin (y 2) = α * Real.sin (y 0) + β * Real.sin (y 1) → ∀ p,
      Y p 2 i k = α * Y p 0 i k + β * Y p 1 i k := by
    intro α β hc hs p
    refine hBT.2 (Y p 0).transpose (hYT p 0) (Y p 1).transpose (hYT p 1) (Y p 2).transpose (hYT p 2)
      (fun a b h1 h2 => hcolY p 0 1 b a h1 h2) (fun a b h1 h2 => hcolY p 0 2 b a h1 h2) α β
      (fun b hb => ?_) i
    obtain ⟨d, hd, hd'⟩ := Finset.mem_image.1 hb
    have hbk : (b, k) ∈ Ω := by
      have h1 : d.2 = k := congrArg Prod.fst hd'
      have h2 : d.1 = b := congrArg Prod.snd hd'
      rw [← h1, ← h2]
      exact hd
    have e : ∀ q, (Y p q).transpose k b = (two_rot i j k l (x p) (y q) X).transpose k b :=
      fun q => hΩ p q (b, k) hbk
    rw [e 0, e 1, e 2]
    simp only [two_rot_transpose, rot_act_i]
    rw [hc, hs]
    ring
  obtain ⟨F, hF⟩ : ∃ F : Fin 3 → Fin 3 → Fin n × Fin n → ℝ,
      ∀ p q a, F p q a = two_rot i j k l (x p) (y q) X a.1 a.2 ^ 2 - Y p q a.1 a.2 ^ 2 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hF0 : ∀ p q, ∑ a, F p q a = 0 := by
    intro p q
    simp only [hF]
    rw [Finset.sum_sub_distrib, hsq p q, sub_self]
  have hzero : ∀ p q, F p q (i, k) - F p 0 (i, k) - F 0 q (i, k) + F 0 0 (i, k) = 0 := by
    intro p q
    have hsum : ∑ a, (F p q a - F p 0 a - F 0 q a + F 0 0 a) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hF0, hF0, hF0, hF0]
      ring
    rw [Fintype.sum_eq_single (i, k)] at hsum
    · exact hsum
    · rintro ⟨a, b⟩ hab
      by_cases ha : a ≠ i ∧ a ≠ j
      · have e1 : F p q (a, b) = F 0 q (a, b) := by
          simp only [hF]
          rw [hrowX p 0 q a b ha.1 ha.2, hrowY p 0 q a b ha.1 ha.2]
        have e2 : F p 0 (a, b) = F 0 0 (a, b) := by
          simp only [hF]
          rw [hrowX p 0 0 a b ha.1 ha.2, hrowY p 0 0 a b ha.1 ha.2]
        rw [e1, e2]
        ring
      · by_cases hb : b ≠ k ∧ b ≠ l
        · have e1 : F p q (a, b) = F p 0 (a, b) := by
            simp only [hF]
            rw [hcolX p q 0 a b hb.1 hb.2, hcolY p q 0 a b hb.1 hb.2]
          have e2 : F 0 q (a, b) = F 0 0 (a, b) := by
            simp only [hF]
            rw [hcolX 0 q 0 a b hb.1 hb.2, hcolY 0 q 0 a b hb.1 hb.2]
          rw [e1, e2]
          ring
        · have ha' : a = i ∨ a = j := by
            by_cases h : a = i
            · exact Or.inl h
            · exact Or.inr (not_not.1 fun h' => ha ⟨h, h'⟩)
          have hb' : b = k ∨ b = l := by
            by_cases h : b = k
            · exact Or.inl h
            · exact Or.inr (not_not.1 fun h' => hb ⟨h, h'⟩)
          have hmem : (a, b) ∈ Ω := by
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
            · exact absurd rfl hab
            · exact h₁
            · exact h₂
            · exact h₃
          have e : ∀ p q, F p q (a, b) = 0 := by
            intro p q
            rw [hF, hΩ p q (a, b) hmem, sub_self]
          rw [e, e, e, e]
          ring
  have hik : ∀ p q, two_rot i j k l (x p) (y q) X i k =
      two_form (X i k) (-X i l) (-X j k) (X j l) (x p) (y q) := by
    intro p q
    simp only [two_rot, rot_act_i, Matrix.transpose_apply, two_form]
    ring
  have hjl : two_rot i j k l (x 0) (y 0) X j l =
      two_form (X j l) (- -X j k) (- -X i l) (X i k) (x 0) (y 0) := by
    simp only [two_rot, rot_act_j hij, Matrix.transpose_apply, rot_act_j hkl, two_form]
    ring
  rw [hjl, hik]
  refine two_algebra x y hx hy (X i k) (-X i l) (-X j k) (X j l) (fun p q => Y p q i k) hrel hrel'
    (fun p q => ?_) 0 0
  have h := hzero p q
  simp only [hF, hik] at h
  exact h

theorem two_bad_null {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i)
    (hkl : l ≠ k) (h₁ : (i, l) ∈ Ω) (h₂ : (j, k) ∈ Ω) (h₃ : (j, l) ∈ Ω)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {K B : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)} (hK : IsCompact K)
    (hKB : K ⊆ B) (hB : RowGood Ω i j ((fun z => svdMatrix s z.1 z.2) '' B))
    (hBT : RowGood (Ω.image Prod.swap) k l ((fun z => (svdMatrix s z.1 z.2).transpose) '' B)) :
    (μ.prod μ) (two_bad s Ω i j k l K) = 0 := by
  have := pack_compactSpace n
  have := pack_secondCountable n
  have hE := two_bad_measurable s Ω i j k l hK
  have ha : Measurable fun q : (ℝ × ℝ) ×
      (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) =>
      (rot_R hij q.1.1 * q.2.1, rot_R hkl q.1.2 * q.2.2) := by
    have h1 := (rot_continuous_R hij).comp (continuous_fst.comp
      (continuous_fst (X := ℝ × ℝ) (Y := Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)))
    have h2 := (rot_continuous_R hkl).comp (continuous_snd.comp
      (continuous_fst (X := ℝ × ℝ) (Y := Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ)))
    exact ((h1.mul (continuous_fst.comp continuous_snd)).prodMk
      (h2.mul (continuous_snd.comp continuous_snd))).measurable
  refine null_of_local_null (μ.prod μ) (volume : Measure (ℝ × ℝ))
    (fun t z => (rot_R hij t.1 * z.1, rot_R hkl t.2 * z.2)) ha
    (fun t => (measurePreserving_mul_left μ (rot_R hij t.1)).prod (measurePreserving_mul_left μ (rot_R hkl t.2)))
    hE (Eventually.of_forall fun z => ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos, ?_⟩)
  by_contra h
  have hm : MeasurableSet {t : ℝ × ℝ | t ∈ Metric.ball (0 : ℝ × ℝ) 1 ∧
      (rot_R hij t.1 * z.1, rot_R hkl t.2 * z.2) ∈ two_bad s Ω i j k l K} :=
    measurableSet_ball.inter ((ha.comp (measurable_prodMk_right (y := z))) hE)
  obtain ⟨x, y, hx, hy, hg⟩ := exists_grid hm h
  have hsin : ∀ u v : ℝ, |u| < 1 → |v| < 1 → u ≠ v → Real.sin (u - v) ≠ 0 := by
    intro u v hu hv huv h0
    have h1 := abs_lt.1 hu
    have h2 := abs_lt.1 hv
    have h3 := Real.two_le_pi
    exact huv (sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h0))
  have hball : ∀ p q, |x p| < 1 ∧ |y q| < 1 := by
    intro p q
    have h := mem_ball_zero_iff.1 (hg p q).1
    exact ⟨(norm_fst_le (x p, y q)).trans_lt h, (norm_snd_le (x p, y q)).trans_lt h⟩
  have hxs : ∀ p q, p ≠ q → Real.sin (x p - x q) ≠ 0 := fun p q hpq =>
    hsin _ _ (hball p 0).1 (hball q 0).1 (hx.ne hpq)
  have hys : ∀ p q, p ≠ q → Real.sin (y p - y q) ≠ 0 := fun p q hpq =>
    hsin _ _ (hball 0 p).2 (hball 0 q).2 (hy.ne hpq)
  choose w hwK hwΩ hw1 hw2 using fun p q => (hg p q).2
  simp only [two_svd] at hwΩ hw1 hw2
  have hsq : ∀ p q, ∑ a : Fin n × Fin n, svdMatrix s (w p q).1 (w p q).2 a.1 a.2 ^ 2 =
      ∑ a : Fin n × Fin n, two_rot i j k l (x p) (y q) (svdMatrix s z.1 z.2) a.1 a.2 ^ 2 := by
    intro p q
    rw [← two_svd s hij hkl, two_sum_sq, two_sum_sq]
  rcases two_contra Ω hij hkl h₁ h₂ h₃ (svdMatrix s z.1 z.2) x y hxs hys
    (fun p q => svdMatrix s (w p q).1 (w p q).2) _ _ hB hBT
    (fun p q => ⟨w p q, hKB (hwK p q), rfl⟩) (fun p q => ⟨w p q, hKB (hwK p q), rfl⟩) hwΩ hsq with h | h
  · exact hw1 0 0 h
  · exact hw2 0 0 h

/-- Suppose that the entries of `X` at the corners `(i, l)`, `(j, k)` and `(j, l)` are revealed, that every pair `(U, V)`
in `R` has a neighborhood in which the matrices are good for the rows `i`, `j`, and their transposes for the columns
`k`, `l`, and that almost every `X` has alternatives in `R` only. Then for almost every `X` the entry `(i, k)` of every
alternative is, up to sign, the entry of `X` at `(i, k)` or at `(j, l)`. -/
theorem entry_choice {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i) (hkl : l ≠ k)
    (h₁ : (i, l) ∈ Ω) (h₂ : (j, k) ∈ Ω) (h₃ : (j, l) ∈ Ω)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (R : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ))
    (hR : ∀ z₀ ∈ R, ∃ B ∈ 𝓝 z₀, RowGood Ω i j ((fun z => svdMatrix s z.1 z.2) '' B) ∧
      RowGood (Ω.image Prod.swap) k l ((fun z => (svdMatrix s z.1 z.2).transpose) '' B))
    (hae : ∀ᵐ z ∂(μ.prod μ), ∀ z' : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) → z' ∈ R) :
    ∀ᵐ z ∂(μ.prod μ), ∀ z' : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, svdMatrix s z'.1 z'.2 a.1 a.2 = svdMatrix s z.1 z.2 a.1 a.2) →
        svdMatrix s z'.1 z'.2 i k ^ 2 = svdMatrix s z.1 z.2 i k ^ 2 ∨
        svdMatrix s z'.1 z'.2 i k ^ 2 = svdMatrix s z.1 z.2 j l ^ 2 := by
  have := pack_compactSpace n
  have := pack_secondCountable n
  have hK : ∀ z ∈ R, ∃ K : Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ),
      K ∈ 𝓝 z ∧ IsCompact K ∧ ∃ B, K ⊆ B ∧ RowGood Ω i j ((fun z => svdMatrix s z.1 z.2) '' B) ∧
        RowGood (Ω.image Prod.swap) k l ((fun z => (svdMatrix s z.1 z.2).transpose) '' B) := by
    intro z hz
    obtain ⟨B, hB, h1, h2⟩ := hR z hz
    obtain ⟨K, hKz, hKB, hKc⟩ := local_compact_nhds hB
    exact ⟨K, hKz, hKc, B, hKB, h1, h2⟩
  choose! K hKz hKc B hKB hB1 hB2 using hK
  obtain ⟨t, htR, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := K) (s := R)
    fun z hz => mem_nhdsWithin_of_mem_nhds (hKz z hz)
  have hnull : ∀ z ∈ t, (μ.prod μ) (two_bad s Ω i j k l (K z)) = 0 := fun z hz =>
    two_bad_null s Ω hij hkl h₁ h₂ h₃ μ (hKc z (htR hz)) (hKB z (htR hz)) (hB1 z (htR hz)) (hB2 z (htR hz))
  have hbad := (ae_ball_iff htc).2 fun z hz => measure_eq_zero_iff_ae_notMem.1 (hnull z hz)
  filter_upwards [hae, hbad] with z hz hnot z' hz'
  by_contra h
  rw [not_or] at h
  obtain ⟨z₀, hz₀, hz₀'⟩ := Set.mem_iUnion₂.1 (hcover (hz z' hz'))
  exact hnot z₀ hz₀ ⟨z', hz₀', hz', h.1, h.2⟩

end OrthogonalCompletion

end
