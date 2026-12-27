module

public import OrthogonalCompletion.RowSpace
public import OrthogonalCompletion.LocalUniqueness
public import OrthogonalCompletion.Coloring
public import OrthogonalCompletion.SetSample

/-!
# Every row has enough revealed entries

For most sets of positions every row has at least `rowDim s` revealed entries.
-/

@[expose] public section

open Topology

namespace OrthogonalCompletion

/-- At most two elements of a finite set have fewer than two smaller elements in it. -/
theorem cnt_two {n : ℕ} (T : Finset (Fin n)) :
    (T.filter fun k => (T.filter fun l => l < k).card < 2).card ≤ 2 := by
  by_contra h
  rw [not_le] at h
  have hne : (T.filter fun k => (T.filter fun l => l < k).card < 2).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = (T.filter fun k => (T.filter fun l => l < k).card < 2).max' hne := ⟨_, rfl⟩
  have hmem : k ∈ T.filter fun k => (T.filter fun l => l < k).card < 2 := hk ▸ Finset.max'_mem _ hne
  have hsub : (T.filter fun k => (T.filter fun l => l < k).card < 2).erase k ⊆ T.filter fun l => l < k := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hl
    have h3 : l ≤ k := hk ▸ Finset.le_max' _ _ h2
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h2).1, lt_of_le_of_ne h3 h1⟩
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h4
  have h5 := (Finset.mem_filter.1 hmem).2
  omega

/-- The inequality for one positive singular value of multiplicity `m`. -/
theorem cnt_class_pos (n m c : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hcm : c ≤ m) (hc : c ≤ 2) :
    2 * n * c + m * (m - 1) ≤ (2 * n + 2) * m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h := Nat.mul_le_mul_left (2 * n) hcm
    omega
  · have h1 := Nat.mul_le_mul_left (2 * n) hc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = i + 2 + d := ⟨n - (i + 2), by omega⟩
    nlinarith

/-- The inequality for the singular value zero of multiplicity `z`. -/
theorem cnt_class_zero (n z c : ℕ) (hzn : z ≤ n) (hc1 : z = 1 → c ≤ 1) (hc0 : z ≠ 1 → c = 0) :
    2 * n * c + 2 * (z * (z - 1)) ≤ (2 * n + 2) * z := by
  by_cases h : z = 1
  · have h1 := Nat.mul_le_mul_left (2 * n) (hc1 h)
    subst h
    omega
  · rw [hc0 h, Nat.mul_zero, Nat.zero_add]
    have h1 : z - 1 ≤ n + 1 := by omega
    have h2 := Nat.mul_le_mul_left z h1
    nlinarith

/-- `n` times the number of entries that a row needs is not much larger than the exact count. -/
theorem cnt_rowDim {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    n * rowDim s ≤ exactCount s + 2 * n := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = Finset.univ.filter fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
      (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2 := ⟨_, rfl⟩
  have hRD : rowDim s = R.card := by
    rw [hR]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℕ, c = fun v => (R.filter fun k => s k = v).card := ⟨_, rfl⟩
  have hsumc : R.card = ∑ v ∈ Finset.univ.image s, c v := by
    rw [hc]
    exact Finset.card_eq_sum_card_fiberwise fun k _ => Finset.mem_image_of_mem s (Finset.mem_univ k)
  have hsumm : n = ∑ v ∈ Finset.univ.image s, valueCount s v := by
    have h := Finset.card_eq_sum_card_image s (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hmn : ∀ v, valueCount s v ≤ n := fun v => by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => s i = v)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hcm : ∀ v, c v ≤ valueCount s v := fun v => by
    simp only [hc]
    refine Finset.card_le_card fun k hk => ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩
  have hc2 : ∀ v, c v ≤ 2 := fun v => by
    simp only [hc]
    refine le_trans (Finset.card_le_card fun k hk => ?_) (cnt_two (Finset.univ.filter fun i => s i = v))
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    rw [hR] at hk1
    have h := (Finset.mem_filter.1 hk1).2.2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hk2⟩, lt_of_le_of_lt
      (Finset.card_le_card fun l hl => ?_) h⟩
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl2, (Finset.mem_filter.1 hl1).2.trans hk2.symm⟩
  have hc0 : valueCount s 0 ≠ 1 → c 0 = 0 := fun h => by
    simp only [hc]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k hk h0 => ?_)
    rw [hR] at hk
    rcases (Finset.mem_filter.1 hk).2.1 with h1 | h1
    · exact h1 h0
    · exact h h1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℕ, g = fun v => if v = 0 then 2 * (valueCount s v * (valueCount s v - 1))
      else valueCount s v * (valueCount s v - 1) := ⟨_, rfl⟩
  have hclass : ∀ v ∈ Finset.univ.image s, 2 * n * c v + g v ≤ (2 * n + 2) * valueCount s v := by
    intro v hv
    have hm : 1 ≤ valueCount s v := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hv
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    simp only [hg]
    split
    · rename_i h0
      subst h0
      exact cnt_class_zero n _ _ (hmn 0) (fun h => h ▸ hcm 0) hc0
    · exact cnt_class_pos n _ _ hm (hmn v) (hcm v) (hc2 v)
  have htot := Finset.sum_le_sum hclass
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hsumc, ← hsumm, ← hRD] at htot
  have hgsum : ∑ v ∈ Finset.univ.image s, g v =
      2 * (valueCount s 0 * (valueCount s 0 - 1)) +
        ∑ v ∈ (Finset.univ.image s).erase 0, valueCount s v * (valueCount s v - 1) := by
    have h1 : ∑ v ∈ (Finset.univ.image s).erase 0, g v =
        ∑ v ∈ (Finset.univ.image s).erase 0, valueCount s v * (valueCount s v - 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [hg, if_neg (Finset.mem_erase.1 hv).1]
    by_cases h0 : (0 : ℝ) ∈ Finset.univ.image s
    · rw [← Finset.add_sum_erase _ g h0, h1]
      simp only [hg, ↓reduceIte]
    · have hz : valueCount s 0 = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => h0 ?_)
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
      rw [← h1, Finset.erase_eq_of_notMem h0, hz, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
  rw [hgsum] at htot
  have hf := exactCount_formula s hs
  have hnn : 2 * (n * (n - 1)) + 4 * n = (2 * n + 2) * n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rfl
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
  have h2 : 2 * n * rowDim s = 2 * (n * rowDim s) := by ring
  omega

/-- A set of colors whose columns number at most `q`, and not much fewer. -/
theorem cnt_colors {N K : ℕ} (f : Fin N → Fin K) (q : ℕ) (hq : q ≤ N + 2) (x : ℝ) (hx : 0 ≤ x)
    (hsize : ∀ c, ((Finset.univ.filter fun j => f j = c).card : ℝ) ≤ x) :
    ∃ C : Finset (Fin K), (Finset.univ.filter fun j => f j ∈ C).card ≤ q ∧
      (q : ℝ) - 2 - x ≤ (Finset.univ.filter fun j => f j ∈ C).card := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Fin K)),
      F = Finset.univ.filter fun C => (Finset.univ.filter fun j => f j ∈ C).card ≤ q := ⟨_, rfl⟩
  have hne : F.Nonempty := ⟨∅, by
    rw [hF]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image F (fun C => (Finset.univ.filter fun j => f j ∈ C).card) hne
  have hCq : (Finset.univ.filter fun j => f j ∈ C).card ≤ q := by
    rw [hF] at hC
    exact (Finset.mem_filter.1 hC).2
  refine ⟨C, hCq, ?_⟩
  by_cases hall : ∀ c, c ∈ C
  · have h1 : (Finset.univ.filter fun j => f j ∈ C) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hall _
    rw [h1, Finset.card_univ, Fintype.card_fin]
    have h2 : (q : ℝ) ≤ N + 2 := by exact_mod_cast hq
    linarith
  · obtain ⟨c, hc⟩ := not_forall.1 hall
    have hbig : q < (Finset.univ.filter fun j => f j ∈ insert c C).card := by
      by_contra h
      have h1 := hmax (insert c C) (by
        rw [hF]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩)
      have h2 : (Finset.univ.filter fun j => f j ∈ C) ⊂ Finset.univ.filter fun j => f j ∈ insert c C := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun heq => ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_filter.1 hj).2⟩
        · have h3 : (Finset.univ.filter fun j => f j = c) = ∅ := by
            refine Finset.filter_eq_empty_iff.2 fun j _ hj => hc ?_
            have h4 : j ∈ Finset.univ.filter fun j => f j ∈ insert c C :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hj ▸ Finset.mem_insert_self _ _⟩
            rw [← heq] at h4
            exact hj ▸ (Finset.mem_filter.1 h4).2
          have h5 := hmax (insert c C) (by
            rw [hF]
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← heq]
            exact hCq)
          exact h (by rw [← heq]; exact hCq)
      exact absurd (Finset.card_lt_card h2) (not_lt.2 h1)
    have hle : (Finset.univ.filter fun j => f j ∈ insert c C).card ≤
        (Finset.univ.filter fun j => f j = c).card + (Finset.univ.filter fun j => f j ∈ C).card := by
      refine le_trans (Finset.card_le_card fun j hj => ?_) (Finset.card_union_le _ _)
      rcases Finset.mem_insert.1 (Finset.mem_filter.1 hj).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have h6 : (q : ℝ) ≤ (Finset.univ.filter fun j => f j = c).card +
        (Finset.univ.filter fun j => f j ∈ C).card := by
      exact_mod_cast hbig.le.trans hle
    have h7 := hsize c
    linarith

/-- The columns with colors in `C` give a projection close to a multiple of the identity. -/
theorem cnt_proj {n q K : ℕ} {η : ℝ} {u : Matrix (Fin q) (Fin q) ℝ} {v : Matrix (Fin n) (Fin q) ℝ}
    {f : Fin q → Fin K} (hF : ColoredFrame η u v f) (hK : 0 < K) (hn : 0 < n) (hη : 0 ≤ η) (C : Finset (Fin K)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.transpose = P ∧ P * P = P ∧
      P.trace = ((Finset.univ.filter fun j => f j ∈ C).card : ℝ) ∧
      ∀ b b', |P b b' - (if b = b' then ((Finset.univ.filter fun j => f j ∈ C).card : ℝ) / n else 0)| ≤
        2 * K * η := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin q), J = Finset.univ.filter fun j => f j ∈ C := ⟨_, rfl⟩
  rw [← hJ]
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin q) ℝ, W = Matrix.of fun b j => if j ∈ J then v b j else 0 :=
    ⟨_, rfl⟩
  have hWW : W.transpose * W = Matrix.diagonal fun j => if j ∈ J then (1 : ℝ) else 0 := by
    ext j j'
    have h1 : (W.transpose * W) j j' =
        if j ∈ J then (if j' ∈ J then (v.transpose * v) j j' else 0) else 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hW, Matrix.of_apply]
      by_cases hj : j ∈ J <;> by_cases hj' : j' ∈ J <;> simp [hj, hj']
    rw [h1, hF.v_cols]
    by_cases h : j = j'
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split <;> rfl
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      simp
  have hWD : W * (Matrix.diagonal fun j => if j ∈ J then (1 : ℝ) else 0) = W := by
    ext b j
    rw [Matrix.mul_diagonal, hW, Matrix.of_apply]
    split <;> simp
  have happ : ∀ b b', (W * W.transpose) b b' = ∑ j ∈ J, v b j * v b' j := by
    intro b b'
    have h1 : ∑ j ∈ J, v b j * v b' j = ∑ j, if j ∈ J then v b j * v b' j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.transpose_apply, hW, Matrix.of_apply]
    split <;> simp
  have hfib : ∀ h : Fin q → ℝ, ∑ j ∈ J, h j = ∑ c ∈ C, ∑ j ∈ Finset.univ.filter (fun j => f j = c), h j := by
    intro h
    rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := C) (g := f)
      (fun j hj => by rw [hJ] at hj; exact (Finset.mem_filter.1 hj).2) h]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h ▸ hc
  have hCK : (C.card : ℝ) ≤ K := by
    have h := Finset.card_le_univ C
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∀ (h : Fin q → ℝ) (t e : ℝ), 0 ≤ e →
      (∀ c, |(∑ j ∈ Finset.univ.filter (fun j => f j = c), h j) - t| ≤ e) →
      |(∑ j ∈ J, h j) - (C.card : ℝ) * t| ≤ K * e := by
    intro h t e he hc
    have h1 : (∑ j ∈ J, h j) - (C.card : ℝ) * t =
        ∑ c ∈ C, ((∑ j ∈ Finset.univ.filter (fun j => f j = c), h j) - t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hfib]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hc c).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hCK he
  have hcard : |(J.card : ℝ) / n - (C.card : ℝ) / K| ≤ K * η := by
    have h1 := hsum (fun _ => (1 : ℝ)) ((n : ℝ) / K) (n * η) (by positivity) (fun c => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hF.size c)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : (J.card : ℝ) / n - (C.card : ℝ) / K = ((J.card : ℝ) - C.card * ((n : ℝ) / K)) / n := by
      field_simp
    rw [h2, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
    exact h1.trans (le_of_eq (by ring))
  refine ⟨W * W.transpose, ?_, ?_, ?_, fun b b' => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.transpose, hWW, ← Matrix.mul_assoc, hWD]
  · rw [Matrix.trace_mul_comm, hWW, Matrix.trace_diagonal, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [happ]
    have h1 := hsum (fun j => v b j * v b' j) (if b = b' then 1 / (K : ℝ) else 0) η hη (fun c => hF.vv c b b')
    have h2 : |(C.card : ℝ) * (if b = b' then 1 / (K : ℝ) else 0) -
        (if b = b' then (J.card : ℝ) / n else 0)| ≤ K * η := by
      by_cases h : b = b'
      · rw [if_pos_eq h, if_pos_eq h, mul_one_div, abs_sub_comm]
        exact hcard
      · rw [if_neg_eq h, if_neg_eq h, mul_zero, sub_zero, abs_zero]
        positivity
    refine (abs_sub_le _ ((C.card : ℝ) * (if b = b' then 1 / (K : ℝ) else 0)) _).trans
      ((add_le_add h1 h2).trans (le_of_eq (by ring)))

/-- One copy of `P` for every row. -/
noncomputable def cnt_blocks {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun a a' => if a.1 = a'.1 then P a.2 a'.2 else 0

theorem cnt_blocks_symm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.transpose = P) : (cnt_blocks P).IsSymm := by
  refine Matrix.IsSymm.ext fun a a' => ?_
  have h : P a'.2 a.2 = P a.2 a'.2 := by
    conv_lhs => rw [← hP]
    rfl
  simp only [cnt_blocks, Matrix.of_apply, h, eq_comm]

theorem cnt_blocks_idem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P * P = P) :
    IsIdempotentElem (cnt_blocks P) := by
  change cnt_blocks P * cnt_blocks P = cnt_blocks P
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a.1]
  · simp only [cnt_blocks, Matrix.of_apply, ↓reduceIte]
    by_cases h : a.1 = a'.1
    · simp only [if_pos_eq h]
      rw [← Matrix.mul_apply, hP]
    · simp only [if_neg_eq h, mul_zero, Finset.sum_const_zero]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [cnt_blocks, Matrix.of_apply]
    rw [if_neg_eq (Ne.symm hx), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem cnt_blocks_trace {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : (cnt_blocks P).trace = n * P.trace := by
  simp only [Matrix.trace, Matrix.diag, cnt_blocks, Matrix.of_apply, ↓reduceIte]
  rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- If the compression of the blocks to the missing positions is positive definite, then every row has at least
`n - rank P` revealed positions. -/
theorem cnt_posDef {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n × Fin n))
    (h : ((cnt_blocks P).submatrix (Subtype.val : S → Fin n × Fin n) Subtype.val).PosDef) (a : Fin n) :
    n ≤ P.rank + (Finset.univ.filter fun b => (a, b) ∈ Sᶜ).card := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T = Finset.univ.filter fun b => (a, b) ∈ S := ⟨_, rfl⟩
  have hmem : ∀ b : T, (a, b.1) ∈ S := fun b => by
    have h1 := b.2
    simp only [hT, Finset.mem_filter] at h1
    exact h1.2
  obtain ⟨e, he⟩ : ∃ e : T → S, e = fun b => ⟨(a, b.1), hmem b⟩ := ⟨_, rfl⟩
  have hinj : Function.Injective e := fun b b' hbb => by
    rw [he] at hbb
    exact Subtype.ext (congrArg (fun z : S => z.1.2) hbb)
  have h2 := h.submatrix hinj
  have h3 : ((cnt_blocks P).submatrix (Subtype.val : S → Fin n × Fin n) Subtype.val).submatrix e e =
      P.submatrix (Subtype.val : T → Fin n) Subtype.val := by
    ext b b'
    simp only [Matrix.submatrix_apply, he, cnt_blocks, Matrix.of_apply, ↓reduceIte]
  rw [h3] at h2
  have h4 := Matrix.rank_of_isUnit _ h2.isUnit
  have h5 := Matrix.rank_submatrix_le P (Subtype.val : T → Fin n) Subtype.val
  rw [h4, Fintype.card_coe] at h5
  have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun b => (a, b) ∈ S
  rw [← hT, Finset.card_univ, Fintype.card_fin] at h6
  have h7 : (Finset.univ.filter fun b => (a, b) ∈ Sᶜ) = Finset.univ.filter fun b => (a, b) ∉ S := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_compl]
  rw [h7]
  omega

theorem most_masks_rowCount (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → (exactCount s : ℝ) + δ * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ ∀ i, rowDim s ≤ (Finset.univ.filter fun b => (i, b) ∈ Ω).card) ≤ ε := by
  classical
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = max 1 ⌈8 / δ⌉₊ := ⟨_, rfl⟩
  have hK : 0 < K := hKdef ▸ lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKδ : 8 ≤ δ * K := by
    have h1 : 8 / δ ≤ (K : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      rw [hKdef]
      exact_mod_cast le_max_right 1 ⌈8 / δ⌉₊
    rwa [div_le_iff₀ hδ, mul_comm] at h1
  obtain ⟨n₁, h₁⟩ := exists_coloredFrame K hK
  obtain ⟨B, hB0, hB⟩ := card_not_posDef_le (2 * K) (δ / 2) (half_pos hδ)
  have hlim : Filter.Tendsto (fun n : ℕ => B * (n : ℝ) ^ (-(22 / 5) : ℝ)) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 22 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
    rw [mul_zero] at h
    exact h
  obtain ⟨n₂, h₂⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const hε)
  have hη : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 / 5) : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₃, h₃⟩ := Filter.eventually_atTop.1 (hη.eventually_le_const (show (0 : ℝ) < δ / 8 by linarith))
  obtain ⟨n₄, h₄⟩ := exists_nat_ge (16 / δ)
  refine ⟨max 1 (max n₁ (max n₂ (max n₃ n₄))), fun n m hn s hs hm => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn0, hn₁, hn₂, hn₃, hn₄⟩ := hn
  rcases lt_or_ge (n * n) m with hlt | hle
  · unfold maskProbability
    rw [Finset.card_powersetCard, Finset.card_univ, card_positions, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      div_zero]
    exact hε.le
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨u, v, f, hF⟩ := h₁ n hn₁
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (n : ℝ) ^ (-(2 / 5) : ℝ) := ⟨_, rfl⟩
  rw [← hηdef] at hF
  have hη0 : 0 ≤ η := by
    rw [hηdef]
    positivity
  have hηδ : η ≤ δ / 8 := hηdef ▸ h₃ n hn₃
  have hD : rowDim s ≤ n := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
      (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n - rowDim s := ⟨_, rfl⟩
  have hqr : (q : ℝ) = n - rowDim s := by rw [hq, Nat.cast_sub hD]
  obtain ⟨C, hC1, hC2⟩ := cnt_colors f q (by omega) ((n : ℝ) / K + n * η) (by positivity) (fun c => by
    have h := (abs_le.1 (hF.size c)).2
    linarith)
  obtain ⟨P, hPs, hPi, hPt, hPe⟩ := cnt_proj hF hK (by omega) hη0 C
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = (Finset.univ.filter fun j => f j ∈ C).card := ⟨_, rfl⟩
  rw [← hw] at hC1 hC2 hPt hPe
  have hPr : P.rank = w := by
    have h := SuccessivePivots.rank_eq_trace (show IsIdempotentElem P from hPi)
    rw [hPt] at h
    exact_mod_cast h
  have hQr : (cnt_blocks P).rank = n * w := by
    have h := SuccessivePivots.rank_eq_trace (cnt_blocks_idem hPi)
    rw [cnt_blocks_trace, hPt] at h
    exact_mod_cast h
  have hN : Fintype.card (Fin n × Fin n) = n * n := card_positions n n
  have hηN : ((n * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) = η := by
    rw [cast_sq_rpow, hηdef]
    norm_num
  have hQe : ∀ a a' : Fin n × Fin n,
      |cnt_blocks P a a' - (if a = a' then ((n * w : ℕ) : ℝ) / (Fintype.card (Fin n × Fin n) : ℝ) else 0)| ≤
        2 * K * (Fintype.card (Fin n × Fin n) : ℝ) ^ (-(1 / 5) : ℝ) := by
    intro a a'
    have hfrac : ((n * w : ℕ) : ℝ) / ((n * n : ℕ) : ℝ) = (w : ℝ) / n := by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hnr.ne']
    rw [hN, hfrac, hηN]
    simp only [cnt_blocks, Matrix.of_apply]
    by_cases h1 : a.1 = a'.1
    · have h2 : (a = a') = (a.2 = a'.2) := propext ⟨fun h => by rw [h], fun h => Prod.ext h1 h⟩
      simp only [if_pos_eq h1, h2]
      exact hPe a.2 a'.2
    · have h2 : a ≠ a' := fun h => h1 (by rw [h])
      rw [if_neg_eq h1, if_neg_eq h2, sub_zero, abs_zero]
      positivity
  obtain ⟨k, hkdef⟩ : ∃ k, k = n * n - m := ⟨_, rfl⟩
  have hk : (k : ℝ) = (n : ℝ) * n - m := by
    rw [hkdef, Nat.cast_sub hle, Nat.cast_mul]
  have hrk : (δ / 2) * (Fintype.card (Fin n × Fin n) : ℝ) ≤ ((n * w : ℕ) : ℝ) - k := by
    have h1 : (n : ℝ) * rowDim s ≤ exactCount s + 2 * n := by exact_mod_cast cnt_rowDim s hs
    have h2 := mul_le_mul_of_nonneg_left hC2 hnr.le
    rw [hqr] at h2
    have h3 : (n : ℝ) * ((n : ℝ) / K) ≤ δ / 8 * ((n : ℝ) * n) := by
      have h : (n : ℝ) / K ≤ δ / 8 * n := by
        rw [div_le_iff₀ hKr]
        have := mul_le_mul_of_nonneg_right hKδ hnr.le
        linarith
      exact (mul_le_mul_of_nonneg_left h hnr.le).trans (le_of_eq (by ring))
    have h4 : (n : ℝ) * (n * η) ≤ δ / 8 * ((n : ℝ) * n) := by
      have := mul_le_mul_of_nonneg_left hηδ (mul_nonneg hnr.le hnr.le)
      linarith
    have h5 : 4 * (n : ℝ) ≤ δ / 4 * ((n : ℝ) * n) := by
      have h : 16 / δ ≤ (n : ℝ) := h₄.trans (by exact_mod_cast hn₄)
      rw [div_le_iff₀ hδ] at h
      have := mul_le_mul_of_nonneg_right h hnr.le
      linarith
    rw [hN, Nat.cast_mul, Nat.cast_mul, hk]
    rw [sq] at hm
    linarith
  have hcount := hB (Fin n × Fin n) (n * w) k (cnt_blocks P) (cnt_blocks_symm hPs) (cnt_blocks_idem hPi) hQr
    hQe hrk
  have hpow : ((n * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) = (n : ℝ) ^ (-(22 / 5) : ℝ) := by
    rw [cast_sq_rpow]
    norm_num
  rw [hN, hpow, hkdef, Nat.choose_symm hle, ← hkdef] at hcount
  refine le_trans ?_ (h₂ n hn₂)
  refine maskProbability_le hle _ (fun S : Finset (Fin n × Fin n) =>
    ¬ ((cnt_blocks P).submatrix (Subtype.val : S → Fin n × Fin n) Subtype.val).PosDef) (fun Ω hΩ hpd => ?_) ?_
  · refine hΩ fun a => ?_
    have h := cnt_posDef P Ωᶜ hpd a
    simp only [compl_compl] at h
    rw [hPr] at h
    omega
  · rw [← hkdef]
    exact hcount

end OrthogonalCompletion

end
