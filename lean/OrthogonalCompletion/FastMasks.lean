module

public import OrthogonalCompletion.FastProjection
public import OrthogonalCompletion.SetSample
public import OrthogonalCompletion.FastMasksDet
public import OrthogonalCompletion.CayleyIdentity

/-!
# Most sets of positions see the fast directions

If `U` and `V` are spread out, then the entries of the projection on the fast directions are nearly those of a multiple of
the identity. So Lemma 9 applies: for most sets `Ω` with sufficiently fewer elements than there are fast directions, the
Gram determinant of the observations is at least `κ ^ |Ω|`.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- A double sum is the sum over the pairs above the diagonal, in both orders, plus the diagonal. -/
theorem fma_sum_skew {n : ℕ} (g : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, g i j = (∑ q : SkewIndex n, (g q.1.1 q.1.2 + g q.1.2 q.1.1)) + ∑ i, g i i := by
  have h1 : ∀ g' : Fin n → Fin n → ℝ,
      (∑ i, ∑ j, if i < j then g' i j else 0) = ∑ q : SkewIndex n, g' q.1.1 q.1.2 := fun g' => by
    have h := cvl_sum_ext (n := n) (fun _ => 1) g'
    simp only [dite_eq_ite, ite_mul, one_mul, zero_mul] at h
    exact h
  have h2 : ∀ i j, g i j =
      (if i < j then g i j else 0) + (if j < i then g i j else 0) + (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · subst h
      simp
    · simp [h, h.ne', not_lt_of_gt h]
  have h3 : (∑ i, ∑ j, if j < i then g i j else 0) = ∑ q : SkewIndex n, g q.1.2 q.1.1 := by
    rw [Finset.sum_comm]
    exact h1 fun a b => g b a
  have h4 : (∑ i, ∑ j, if i = j then g i j else 0) = ∑ i, g i i := by simp
  calc ∑ i, ∑ j, g i j = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0) +
        (if i = j then g i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [h1 g, h3, h4]

/-- The weight of an ordered pair of indices in the diagonal of the projection. -/
noncomputable def fma_weight (k l : ℕ) : ℝ :=
  (if Far k l then (1 / 2 : ℝ) else 0) + (if 1 ≤ k + l then (1 / 2 : ℝ) else 0)

theorem fma_count {n : ℕ} (t : Fin n → ℕ) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (n : ℝ) / 2 ∧ ∑ i, ∑ j, fma_weight (t i) (t j) = fastCount t + d := by
  refine ⟨∑ i, fma_weight (t i) (t i), ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ => ?_
    unfold fma_weight
    split_ifs <;> norm_num
  · have h : ∀ i, fma_weight (t i) (t i) ≤ 1 / 2 := fun i => by
      have hf : ¬Far (t i) (t i) := by
        unfold Far
        omega
      unfold fma_weight
      rw [ite_eq_right hf]
      split_ifs <;> norm_num
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [fma_sum_skew fun i j => fma_weight (t i) (t j)]
    congr 1
    have h : ∀ q : SkewIndex n, fma_weight (t q.1.1) (t q.1.2) + fma_weight (t q.1.2) (t q.1.1) =
        (if Far (t q.1.1) (t q.1.2) then (1 : ℝ) else 0) +
          (if 1 ≤ t q.1.1 + t q.1.2 then (1 : ℝ) else 0) := fun q => by
      have hf : Far (t q.1.2) (t q.1.1) ↔ Far (t q.1.1) (t q.1.2) := by
        unfold Far
        omega
      unfold fma_weight
      simp only [hf, Nat.add_comm (t q.1.2)]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    unfold fastCount
    rw [Nat.cast_add]

/-- Group a double sum by the blocks of the two indices. -/
theorem fma_fiber {n K : ℕ} (t : Fin n → ℕ) (hK : ∀ i, t i < K) (f : ℕ → ℕ → ℝ) (x y : Fin n → ℝ) :
    ∑ i, ∑ j, f (t i) (t j) * (x i * y j) =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, f k l *
        ((∑ i ∈ Finset.univ.filter fun i => t i = k, x i) * ∑ j ∈ Finset.univ.filter fun j => t j = l, y j) := by
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), t i ∈ Finset.range K := fun i _ => Finset.mem_range.2 (hK i)
  rw [← Finset.sum_fiberwise_of_maps_to hmem fun i => ∑ j, f (t i) (t j) * (x i * y j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ i ∈ Finset.univ.filter (fun i => t i = k), ∑ j, f (t i) (t j) * (x i * y j) =
      ∑ l ∈ Finset.range K, f k l * (x i * ∑ j ∈ Finset.univ.filter fun j => t j = l, y j) := by
    intro i hi
    rw [(Finset.mem_filter.1 hi).2, ← Finset.sum_fiberwise_of_maps_to hmem fun j => f k (t j) * (x i * y j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]

theorem fma_prod_bound {A B x y δ : ℝ} (hA : |A - x| ≤ δ) (hB : |B - y| ≤ δ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : |A * B - x * y| ≤ 3 * δ := by
  have e : A * B - x * y = x * (B - y) + y * (A - x) + (A - x) * (B - y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hy0]
  have h1 : x * |B - y| ≤ 1 * δ := mul_le_mul hx1 hB (abs_nonneg _) zero_le_one
  have h2 : y * |A - x| ≤ 1 * δ := mul_le_mul hy1 hA (abs_nonneg _) zero_le_one
  have h3 : |A - x| * |B - y| ≤ δ * 1 := mul_le_mul hA (hB.trans hδ1) (abs_nonneg _) hδ0
  linarith

theorem fma_entry {n : ℕ} (t : Fin n → ℕ) (U V : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n × Fin n) :
    fastProjection t U V a b =
      (∑ i, ∑ j, fma_weight (t i) (t j) * ((U a.1 i * U b.1 i) * (V a.2 j * V b.2 j))) +
        ∑ i, ∑ j, ((if Far (t i) (t j) then (1 / 2 : ℝ) else 0) - (if 1 ≤ t i + t j then (1 / 2 : ℝ) else 0)) *
          ((U a.1 i * V b.2 i) * (U b.1 j * V a.2 j)) := by
  unfold fastProjection fma_weight
  rw [Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The entries of the projection on the fast directions of a pair that is spread out. -/
theorem abs_fastProjection_sub_le (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : Fin n → ℕ, (∀ i, t i < K) → ∀ U V : Matrix (Fin n) (Fin n) ℝ,
      SpreadOut t U V → ∀ a b, |fastProjection t U V a b -
        (if a = b then (fastCount t : ℝ) / (Fintype.card (Fin n × Fin n) : ℝ) else 0)| ≤
          C * (Fintype.card (Fin n × Fin n) : ℝ) ^ (-(1 / 5) : ℝ) := by
  refine ⟨4 * (K : ℝ) ^ 2 + 1, by positivity, fun n hn t hK U V h a b => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcard : (Fintype.card (Fin n × Fin n) : ℝ) = (n : ℝ) * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (n : ℝ) ^ (-(2 / 5) : ℝ) := ⟨_, rfl⟩
  have hpow : ((n : ℝ) * n) ^ (-(1 / 5) : ℝ) = δ := by
    rw [hδ, Real.mul_rpow hn0.le hn0.le, ← Real.rpow_add hn0]
    congr 1
    norm_num
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hinv : (n : ℝ)⁻¹ ≤ δ := by
    rw [hδ, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [hcard, hpow]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = if a = b then 1 else 0 := ⟨_, rfl⟩
  have htarget : (if a = b then (fastCount t : ℝ) / ((n : ℝ) * n) else 0) =
      μ * ((fastCount t : ℝ) / ((n : ℝ) * n)) := by
    rw [hμ]
    split_ifs <;> simp
  rw [htarget]
  obtain ⟨size, hsize⟩ : ∃ size : ℕ → ℝ, ∀ k, size k = ((Finset.univ.filter fun i => t i = k).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hsize0 : ∀ k, 0 ≤ size k / n := fun k => by
    rw [hsize]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsize1 : ∀ k, size k / n ≤ 1 := fun k => by
    rw [div_le_one hn0, hsize]
    have := Finset.card_le_univ (Finset.univ.filter fun i => t i = k)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  obtain ⟨main, hmain⟩ : ∃ main : ℝ, main = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
      fma_weight k l * (size k / n * (size l / n) * μ) := ⟨_, rfl⟩
  have h1 : |fastProjection t U V a b - main| ≤ (K : ℝ) ^ 2 * (4 * δ) := by
    rw [fma_entry, hmain,
      fma_fiber t hK fma_weight (fun i => U a.1 i * U b.1 i) (fun j => V a.2 j * V b.2 j),
      fma_fiber t hK (fun k l => (if Far k l then (1 / 2 : ℝ) else 0) - (if 1 ≤ k + l then (1 / 2 : ℝ) else 0))
        (fun i => U a.1 i * V b.2 i) (fun j => U b.1 j * V a.2 j),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∀ k ∈ Finset.range K, |((∑ l ∈ Finset.range K, fma_weight k l *
          ((∑ i ∈ Finset.univ.filter fun i => t i = k, U a.1 i * U b.1 i) *
            ∑ j ∈ Finset.univ.filter fun j => t j = l, V a.2 j * V b.2 j)) +
        ∑ l ∈ Finset.range K, ((if Far k l then (1 / 2 : ℝ) else 0) - (if 1 ≤ k + l then (1 / 2 : ℝ) else 0)) *
          ((∑ i ∈ Finset.univ.filter fun i => t i = k, U a.1 i * V b.2 i) *
            ∑ j ∈ Finset.univ.filter fun j => t j = l, U b.1 j * V a.2 j)) -
        ∑ l ∈ Finset.range K, fma_weight k l * (size k / n * (size l / n) * μ)| ≤ (K : ℝ) * (4 * δ) := by
      intro k _
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 4 * δ) fun l _ => ?_).trans_eq ?_
      · have hA := (h k a.1 b.1).1
        have hB := (h l a.2 b.2).2.1
        have hM := (h k a.1 b.2).2.2
        have hN := (h l b.1 a.2).2.2
        rw [← hδ] at hA hB hM hN
        obtain ⟨x, hx⟩ : ∃ x : ℝ, x = if a.1 = b.1 then size k / n else 0 := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y : ℝ, y = if a.2 = b.2 then size l / n else 0 := ⟨_, rfl⟩
        have hxA : (if a.1 = b.1 then ((Finset.univ.filter fun i => t i = k).card : ℝ) / n else 0) = x := by
          rw [hx, hsize]
        have hyB : (if a.2 = b.2 then ((Finset.univ.filter fun i => t i = l).card : ℝ) / n else 0) = y := by
          rw [hy, hsize]
        rw [hxA] at hA
        rw [hyB] at hB
        have hxy : size k / n * (size l / n) * μ = x * y := by
          rw [hx, hy, hμ]
          by_cases e1 : a.1 = b.1 <;> by_cases e2 : a.2 = b.2 <;> simp [Prod.ext_iff, e1, e2]
        have hx01 : 0 ≤ x ∧ x ≤ 1 := by
          rw [hx]
          split_ifs
          · exact ⟨hsize0 k, hsize1 k⟩
          · exact ⟨le_rfl, zero_le_one⟩
        have hy01 : 0 ≤ y ∧ y ≤ 1 := by
          rw [hy]
          split_ifs
          · exact ⟨hsize0 l, hsize1 l⟩
          · exact ⟨le_rfl, zero_le_one⟩
        have hP := fma_prod_bound hA hB hx01.1 hx01.2 hy01.1 hy01.2 hδ0 hδ1
        rw [← hxy] at hP
        have hα : |fma_weight k l| ≤ 1 := by
          unfold fma_weight
          split_ifs <;> norm_num
        have hβ : |(if Far k l then (1 / 2 : ℝ) else 0) - (if 1 ≤ k + l then (1 / 2 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have hMN := mul_le_mul hM hN (abs_nonneg _) hδ0
        rw [← abs_mul] at hMN
        have hMN' := hMN.trans (mul_le_of_le_one_left hδ0 hδ1)
        have T1 := mul_le_mul hα hP (abs_nonneg _) zero_le_one
        have T2 := mul_le_mul hβ hMN' (abs_nonneg _) zero_le_one
        rw [← abs_mul] at T1 T2
        rw [add_sub_right_comm, ← mul_sub]
        refine (abs_add_le _ _).trans ?_
        linarith
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (Finset.sum_le_sum hrow).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h2 : |main - μ * ((fastCount t : ℝ) / ((n : ℝ) * n))| ≤ δ := by
    obtain ⟨d, hd0, hd1, hd⟩ := fma_count t
    have hsum : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, fma_weight k l * (size k * size l)) =
        fastCount t + d := by
      have hf := fma_fiber t hK fma_weight (fun _ => 1) (fun _ => 1)
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hf
      simp only [hsize]
      rw [← hf]
      exact hd
    have hm : main = μ * (((fastCount t : ℝ) + d) / ((n : ℝ) * n)) := by
      rw [hmain, ← hsum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hμ01 : 0 ≤ μ ∧ μ ≤ 1 := by
      rw [hμ]
      split_ifs <;> norm_num
    have e : main - μ * ((fastCount t : ℝ) / ((n : ℝ) * n)) = μ * (d / ((n : ℝ) * n)) := by
      rw [hm]
      ring
    rw [e, abs_of_nonneg (mul_nonneg hμ01.1 (div_nonneg hd0 (by positivity)))]
    refine (mul_le_of_le_one_left (div_nonneg hd0 (by positivity)) hμ01.2).trans (le_trans ?_ hinv)
    rw [div_le_iff₀ (by positivity), inv_mul_cancel_left₀ hn0.ne']
    linarith
  refine (abs_sub_le _ main _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- A large minor of the projection gives a large Gram determinant. -/
theorem fma_sees {n : ℕ} {w c : ℝ} (hw : 0 < w) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (U V : Matrix (Fin n) (Fin n) ℝ) (Ω : Finset (Fin n × Fin n))
    (hsym : (fastProjection (blockLabel w s) U V).IsSymm)
    (hidem : IsIdempotentElem (fastProjection (blockLabel w s) U V))
    (hdet : c ^ Ω.card ≤ ((fastProjection (blockLabel w s) U V).submatrix
      (Subtype.val : Ω → Fin n × Fin n) Subtype.val).det) :
    Sees (w ^ 2 * c) s U V Ω := by
  have htan := posSemidef_tangent_sub hw hs U V
  obtain ⟨P, hP⟩ : ∃ P, P = fastProjection (blockLabel w s) U V := ⟨_, rfl⟩
  rw [← hP] at hsym hidem hdet htan
  have hPs : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq, hidem.eq] at h
  have hA : (w ^ 2 • P.submatrix (Subtype.val : Ω → Fin n × Fin n) Subtype.val).PosSemidef :=
    (hPs.submatrix _).smul (sq_nonneg w)
  have hGA : (sampleGram s U V Ω -
      w ^ 2 • P.submatrix (Subtype.val : Ω → Fin n × Fin n) Subtype.val).PosSemidef :=
    htan.submatrix (Subtype.val : Ω → Fin n × Fin n)
  have h := fma_det_le hA hGA
  rw [Matrix.det_smul, Fintype.card_coe] at h
  unfold Sees
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hdet (by positivity)).trans h

open scoped Classical in
/-- If `m` is smaller than the number of fast directions by at least `c n ^ 2`, then all but a fraction `B / n` of the sets of
`m` positions see the fast directions. -/
theorem most_masks_see (K : ℕ) (w c : ℝ) (hw : 0 < w) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ), 1 ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (∀ i, blockLabel w s i < K) →
      ∀ U V : Matrix (Fin n) (Fin n) ℝ, U.transpose * U = 1 → V.transpose * V = 1 → SpreadOut (blockLabel w s) U V →
        ∀ m : ℕ, c * (n : ℝ) ^ 2 ≤ (fastCount (blockLabel w s) : ℝ) - m →
          (((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter fun Ω =>
              ¬ Sees (w ^ 2 * (c / 2)) s U V Ω).card : ℝ) ≤
            B / n * ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).card : ℝ) := by
  obtain ⟨C, _, hC⟩ := abs_fastProjection_sub_le K
  obtain ⟨B, hB0, hB⟩ := fma_card_not_det_le C c hc
  refine ⟨B, hB0, fun n hn s hs hK U V hU hV hsp m hm => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (Fintype.card (Fin n × Fin n) : ℝ) = (n : ℝ) * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hsym := fastProjection_isSymm (blockLabel w s) U V
  have hidem := fastProjection_isIdempotentElem (blockLabel w s) hU hV
  have h1 := hB (Fin n × Fin n) (fastCount (blockLabel w s)) m (fastProjection (blockLabel w s) U V) hsym hidem
    (fastProjection_rank (blockLabel w s) hU hV) (hC n hn (blockLabel w s) hK U V hsp)
    (by rw [hcard, ← sq]; exact hm)
  have hsub : ((Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter fun Ω =>
        ¬ Sees (w ^ 2 * (c / 2)) s U V Ω) ⊆
      (Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n))).filter fun Ω =>
        ¬ (c / 2) ^ m ≤ ((fastProjection (blockLabel w s) U V).submatrix
          (Subtype.val : Ω → Fin n × Fin n) Subtype.val).det := by
    intro Ω hΩ
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.1 hΩ
    refine Finset.mem_filter.2 ⟨hmem, fun hdet => hbad ?_⟩
    have hΩm : Ω.card = m := (Finset.mem_powersetCard.1 hmem).2
    rw [← hΩm] at hdet
    exact fma_sees hw hs U V Ω hsym hidem hdet
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (h1.trans ?_)
  rw [Finset.card_powersetCard, Finset.card_univ, hcard]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have hnn : (n : ℝ) ≤ (n : ℝ) * n := le_mul_of_one_le_left (by positivity) hn1
  refine (Real.rpow_le_rpow_of_exponent_le (hn1.trans hnn) (show (-(11 / 5) : ℝ) ≤ -1 by norm_num)).trans ?_
  rw [Real.rpow_neg_one]
  exact inv_anti₀ (by positivity) hnn

end OrthogonalCompletion

end
