module

public import OrthogonalCompletion.RowWitness
public import OrthogonalCompletion.GenericRank
public import OrthogonalCompletion.Packing

/-!
# The subspace of a deleted row

Delete two rows of `X = U S Vᵀ`. Both deleted rows lie in the subspace `spc_InW`, which depends only on the remaining
rows. In the coordinates given by `V` it lies in `spc_T`, which has small dimension and on which a set of coordinates
of `V π` is almost surely injective.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory Topology Matrix

/-- The matrix with the rows `i` and `j` replaced by zero. -/
def spc_del {n : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = i ∨ r = j then 0 else X r c

/-- `p` is orthogonal to the eigenvectors of `Aᵀ A` that belong to the repeated numbers in `s`. -/
def spc_InW {n : ℕ} (s : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Prop :=
  ∀ v : ℝ, 2 ≤ valueCount s v → ∀ q : Fin n → ℝ, (A.transpose * A) *ᵥ q = v ^ 2 • q → p ⬝ᵥ q = 0

/-- The Gram determinants of the rows `i` and `j` of `U` on the repeated numbers in `s` are not zero. -/
def spc_gram {n : ℕ} (s : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  ∀ k, 2 ≤ valueCount s (s k) → witQ s (U i) (U i) k * witQ s (U j) (U j) k - witQ s (U i) (U j) k ^ 2 ≠ 0

/-- The subspace that contains `Vᵀ` applied to a deleted row. -/
def spc_T {n : ℕ} (s x y : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {π | ∀ l, 2 ≤ valueCount s (s l) → (s l = 0 → π l = 0) ∧ (s l ≠ 0 → ∑ k, π k * witP s x y k l = 0)}
  zero_mem' := fun l _ => ⟨fun _ => rfl, fun _ => by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]⟩
  add_mem' := by
    intro a b ha hb l hl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Pi.add_apply, (ha l hl).1 h, (hb l hl).1 h, add_zero]
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, (ha l hl).2 h, (hb l hl).2 h, add_zero]
  smul_mem' := by
    intro t a ha l hl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Pi.smul_apply, (ha l hl).1 h, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, (ha l hl).2 h, mul_zero]

theorem spc_orth {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ).transpose * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2

theorem spc_orth' {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ).transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2

theorem spc_del_transpose_mulVec {n : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (hi : y i = 0) (hj : y j = 0) : (spc_del i j X).transpose *ᵥ y = X.transpose *ᵥ y := by
  funext c
  change ∑ r, spc_del i j X r c * y r = ∑ r, X r c * y r
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r = i ∨ r = j
  · have h0 : y r = 0 := by
      rcases h with rfl | rfl
      · exact hi
      · exact hj
    rw [h0, mul_zero, mul_zero]
  · simp only [spc_del, Matrix.of_apply, h, ite_false]

theorem spc_del_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (X : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    spc_del i j X *ᵥ q = X *ᵥ q - Pi.single i ((X *ᵥ q) i) - Pi.single j ((X *ᵥ q) j) := by
  funext r
  change ∑ c, spc_del i j X r c * q c = (X *ᵥ q) r - (Pi.single i ((X *ᵥ q) i) : Fin n → ℝ) r -
    (Pi.single j ((X *ᵥ q) j) : Fin n → ℝ) r
  by_cases h : r = i ∨ r = j
  · have h0 : ∀ c, spc_del i j X r c * q c = 0 := fun c => by
      simp only [spc_del, Matrix.of_apply, h, ite_true, zero_mul]
    rw [Finset.sum_eq_zero fun c _ => h0 c]
    rcases h with rfl | rfl
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_self, sub_zero]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero, sub_self]
  · have h' := not_or.1 h
    rw [Pi.single_eq_of_ne h'.1, Pi.single_eq_of_ne h'.2, sub_zero, sub_zero]
    change _ = ∑ c, X r c * q c
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [spc_del, Matrix.of_apply, h, ite_false]

/-- Both deleted rows are orthogonal to the eigenvectors of the remaining rows that belong to repeated numbers. -/
theorem spc_row_inW {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j)
    (hg : spc_gram s (U : Matrix (Fin n) (Fin n) ℝ) i j) :
    spc_InW s (spc_del i j (svdMatrix s U V)) (svdMatrix s U V i) ∧
      spc_InW s (spc_del i j (svdMatrix s U V)) (svdMatrix s U V j) := by
  have key : ∀ v : ℝ, 2 ≤ valueCount s v → ∀ q : Fin n → ℝ,
      ((spc_del i j (svdMatrix s U V)).transpose * spc_del i j (svdMatrix s U V)) *ᵥ q = v ^ 2 • q →
        (svdMatrix s U V *ᵥ q) i = 0 ∧ (svdMatrix s U V *ᵥ q) j = 0 := by
    intro v hv q hq
    have hU := spc_orth U
    have hV := spc_orth V
    obtain ⟨X, hX⟩ : ∃ X, X = svdMatrix s U V := ⟨_, rfl⟩
    rw [← hX] at hq ⊢
    obtain ⟨a, ha⟩ : ∃ a, a = (X *ᵥ q) i := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (X *ᵥ q) j := ⟨_, rfl⟩
    rw [← ha, ← hb]
    obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = X *ᵥ q - Pi.single i a - Pi.single j b := ⟨_, rfl⟩
    have hAq : spc_del i j X *ᵥ q = y := by rw [hy, ha, hb]; exact spc_del_mulVec hij X q
    have hyi : y i = 0 := by
      rw [hy, Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, ← ha, sub_self, sub_zero]
    have hyj : y j = 0 := by
      rw [hy, Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, ← hb, sub_zero, sub_self]
    have hXy : X.transpose *ᵥ y = v ^ 2 • q := by
      rw [← spc_del_transpose_mulVec i j X y hyi hyj, ← hAq, Matrix.mulVec_mulVec]
      exact hq
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (V : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ q := ⟨_, rfl⟩
    have hUy : (U : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ y = Matrix.diagonal s *ᵥ ζ -
        (fun k => (U : Matrix (Fin n) (Fin n) ℝ) i k * a) - fun k => (U : Matrix (Fin n) (Fin n) ℝ) j k * b := by
      have h1 : (U : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ (X *ᵥ q) = Matrix.diagonal s *ᵥ ζ := by
        rw [hζ, hX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        unfold svdMatrix
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      have h2 : ∀ (r : Fin n) (c : ℝ), (U : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ Pi.single r c =
          fun k => (U : Matrix (Fin n) (Fin n) ℝ) r k * c := by
        intro r c
        funext k
        change (fun m => (U : Matrix (Fin n) (Fin n) ℝ) m k) ⬝ᵥ Pi.single r c = _
        rw [dotProduct_single]
      rw [hy, Matrix.mulVec_sub, Matrix.mulVec_sub, h1, h2, h2]
    have hE : ∀ k, s k * (s k * ζ k - (U : Matrix (Fin n) (Fin n) ℝ) i k * a -
        (U : Matrix (Fin n) (Fin n) ℝ) j k * b) = v ^ 2 * ζ k := by
      intro k
      have h1 : (V : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ (X.transpose *ᵥ y) =
          Matrix.diagonal s *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX]
        unfold svdMatrix
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          ← Matrix.mul_assoc, hV, Matrix.one_mul]
      rw [hXy, Matrix.mulVec_smul, ← hζ, hUy] at h1
      have h2 := congrFun h1 k
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.sub_apply,
        Matrix.mulVec_diagonal] at h2
      exact h2.symm
    have hJ : ∀ k, s k = v →
        (U : Matrix (Fin n) (Fin n) ℝ) i k * a + (U : Matrix (Fin n) (Fin n) ℝ) j k * b = 0 := by
      intro k hk
      by_cases hv0 : v = 0
      · have h0 : (spc_del i j X *ᵥ q) ⬝ᵥ (spc_del i j X *ᵥ q) = 0 := by
          have h1 : q ⬝ᵥ (((spc_del i j X).transpose * spc_del i j X) *ᵥ q) = 0 := by
            rw [hq, hv0, zero_pow two_ne_zero, zero_smul, dotProduct_zero]
          rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
        rw [hAq, dotProduct_self_eq_zero] at h0
        rw [h0, Matrix.mulVec_zero] at hUy
        have h2 := congrFun hUy k
        rw [Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_diagonal, hk, hv0, zero_mul, Pi.zero_apply] at h2
        linear_combination h2
      · have h1 := hE k
        rw [hk] at h1
        have h2 : v * ((U : Matrix (Fin n) (Fin n) ℝ) i k * a + (U : Matrix (Fin n) (Fin n) ℝ) j k * b) = 0 := by
          linear_combination -h1
        exact (mul_eq_zero.1 h2).resolve_left hv0
    obtain ⟨k₀, hk₀⟩ : ∃ k, s k = v := by
      have h : 0 < (Finset.univ.filter fun i => s i = v).card := lt_of_lt_of_le two_pos hv
      obtain ⟨k, hk⟩ := Finset.card_pos.1 h
      exact ⟨k, (Finset.mem_filter.1 hk).2⟩
    have hD := hg k₀ (by rw [hk₀]; exact hv)
    have hsum : ∀ z : Fin n → ℝ, a * witQ s z ((U : Matrix (Fin n) (Fin n) ℝ) i) k₀ +
        b * witQ s z ((U : Matrix (Fin n) (Fin n) ℝ) j) k₀ = 0 := by
      intro z
      unfold witQ
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : s m = s k₀
      · simp only [hm, ite_true]
        linear_combination z m * hJ m (hm.trans hk₀)
      · simp only [hm, ite_false, mul_zero, add_zero]
    have h1 := hsum ((U : Matrix (Fin n) (Fin n) ℝ) i)
    have h2 := hsum ((U : Matrix (Fin n) (Fin n) ℝ) j)
    rw [witQ_comm s ((U : Matrix (Fin n) (Fin n) ℝ) j) ((U : Matrix (Fin n) (Fin n) ℝ) i)] at h2
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right hD
      linear_combination witQ s ((U : Matrix (Fin n) (Fin n) ℝ) j) ((U : Matrix (Fin n) (Fin n) ℝ) j) k₀ * h1 -
        witQ s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j) k₀ * h2
    · refine (mul_eq_zero.1 ?_).resolve_right hD
      linear_combination witQ s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) i) k₀ * h2 -
        witQ s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j) k₀ * h1
  exact ⟨fun v hv q hq => (key v hv q hq).1, fun v hv q hq => (key v hv q hq).2⟩

/-- In the coordinates given by `V`, the vectors of `spc_InW` lie in `spc_T`. -/
theorem spc_mem_T {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) (p : Fin n → ℝ)
    (h : spc_InW s (spc_del i j (svdMatrix s U V)) p) :
    (V : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ p ∈
      spc_T s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j) := by
  intro l hl
  have hU := spc_orth U
  have hV := spc_orth V
  have key : ∀ e : Fin n → ℝ, (∀ k, s k ≠ s l → e k = 0) →
      s l * ((U : Matrix (Fin n) (Fin n) ℝ) i ⬝ᵥ e) = 0 → s l * ((U : Matrix (Fin n) (Fin n) ℝ) j ⬝ᵥ e) = 0 →
      ((V : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ p) ⬝ᵥ e = 0 := by
    intro e he hi hj
    have hD : Matrix.diagonal s *ᵥ e = s l • e := by
      funext k
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hk : s k = s l
      · rw [hk]
      · rw [he k hk, mul_zero, mul_zero]
    have hXw : svdMatrix s U V *ᵥ ((V : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) =
        s l • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) := by
      unfold svdMatrix
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mulVec_mulVec, hD,
        Matrix.mulVec_smul]
    have hXX : (svdMatrix s U V).transpose *ᵥ (s l • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) =
        s l ^ 2 • ((V : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) := by
      unfold svdMatrix
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_smul, smul_smul, ← sq]
    have hzi : (s l • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) i = 0 := hi
    have hzj : (s l • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) j = 0 := hj
    have hAw : spc_del i j (svdMatrix s U V) *ᵥ ((V : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) =
        s l • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) := by
      funext r
      by_cases hr : r = i ∨ r = j
      · have h0 : (s l • ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) r = 0 := by
          rcases hr with rfl | rfl
          · exact hzi
          · exact hzj
        rw [h0]
        change ∑ c, spc_del i j (svdMatrix s U V) r c * _ = 0
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [spc_del, Matrix.of_apply, hr, ite_true, zero_mul]
      · rw [← hXw]
        change ∑ c, spc_del i j (svdMatrix s U V) r c * _ = ∑ c, svdMatrix s U V r c * _
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [spc_del, Matrix.of_apply, hr, ite_false]
    have hq := h (s l) hl ((V : Matrix (Fin n) (Fin n) ℝ) *ᵥ e) (by
      rw [← Matrix.mulVec_mulVec, hAw, spc_del_transpose_mulVec i j _ _ hzi hzj]
      exact hXX)
    rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hq
  refine ⟨fun h0 => ?_, fun _ => ?_⟩
  · have h1 := key (Pi.single l 1) (fun k hk => Pi.single_eq_of_ne (fun hkl => hk (by rw [hkl])) _)
      (by rw [h0, zero_mul]) (by rw [h0, zero_mul])
    rwa [dotProduct_single, mul_one] at h1
  · refine key (fun k => witP s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j) k l)
      (fun k hk => ?_) ?_ ?_
    · simp only [witP, Matrix.of_apply, hk, ite_false]
    · exact mul_eq_zero_of_right _ (witP_left s _ _ l)
    · exact mul_eq_zero_of_right _ (witP_right s _ _ l)

/-- The dimension of `spc_T`. -/
theorem spc_finrank_T {n : ℕ} (s x y : Fin n → ℝ)
    (hg : ∀ k, 2 ≤ valueCount s (s k) → witQ s x x k * witQ s y y k - witQ s x y k ^ 2 ≠ 0) :
    Module.finrank ℝ (spc_T s x y) ≤ (Finset.univ.filter fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
      (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2).card := by
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin n), K = Finset.univ.filter fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
      (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2 := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨res, hres⟩ : ∃ res : (Fin n → ℝ) → Fin n → Fin n → ℝ,
      res = fun z k m => if s m = s k then z m else 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Fin n → ℝ, c = fun k => if valueCount s (s k) = 1 then Pi.single k 1
      else if (Finset.univ.filter fun l => l < k ∧ s l = s k) = ∅ then res x k else res y k := ⟨_, rfl⟩
  have hle : spc_T s x y ≤ Submodule.span ℝ (K.image c : Set (Fin n → ℝ)) := by
    intro π hπ
    have hmem : ∀ k ∈ K, c k ∈ Submodule.span ℝ (K.image c : Set (Fin n → ℝ)) := fun k hk =>
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem c hk))
    have hdec : π = ∑ v ∈ Finset.univ.image s, fun m => if s m = v then π m else 0 := by
      funext m
      rw [Finset.sum_apply, Finset.sum_ite_eq]
      simp only [Finset.mem_image_of_mem s (Finset.mem_univ m), ite_true]
    rw [hdec]
    refine Submodule.sum_mem _ fun v hv => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin n), J = Finset.univ.filter fun i => s i = s k := ⟨_, rfl⟩
    have hJm : ∀ m, m ∈ J ↔ s m = s k := fun m => by
      rw [hJ, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    have hJc : J.card = valueCount s (s k) := by
      rw [hJ]
      rfl
    have hkJ : k ∈ J := (hJm k).2 rfl
    by_cases h1 : valueCount s (s k) = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hJc.trans h1)
      have hka : k = a := Finset.mem_singleton.1 (ha ▸ hkJ)
      have honly : ∀ m, s m = s k → m = k := fun m hm => by
        have h := (hJm m).2 hm
        rw [ha, Finset.mem_singleton] at h
        rw [h, hka]
      have he : (fun m => if s m = s k then π m else 0) = π k • (Pi.single k 1 : Fin n → ℝ) := by
        funext m
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hm : m = k
        · rw [hm, Pi.single_eq_same, mul_one]
          simp only [ite_true]
        · have hm' : s m ≠ s k := fun h => hm (honly m h)
          rw [Pi.single_eq_of_ne hm, mul_zero]
          simp only [hm', ite_false]
      have hck : c k = Pi.single k 1 := by
        rw [hc]
        simp only [h1, ite_true]
      rw [he, ← hck]
      refine Submodule.smul_mem _ _ (hmem k ?_)
      rw [hK, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases h0 : s k = 0
        · exact Or.inr (h0 ▸ h1)
        · exact Or.inl h0
      · have h : (Finset.univ.filter fun l => l < k ∧ s l = s k) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun l _ hl => ?_
          exact absurd (honly l hl.2) (ne_of_lt hl.1)
        rw [h, Finset.card_empty]
        exact two_pos
    have h2 : 2 ≤ valueCount s (s k) := by
      have h : 0 < J.card := Finset.card_pos.2 ⟨k, hkJ⟩
      omega
    have hcnt : ∀ m, s m = s k → 2 ≤ valueCount s (s m) := fun m hm => by rw [hm]; exact h2
    by_cases h0 : s k = 0
    · have he : (fun m => if s m = s k then π m else 0) = 0 := by
        funext m
        by_cases hm : s m = s k
        · simp only [hm, ite_true, Pi.zero_apply]
          exact (hπ m (hcnt m hm)).1 (hm.trans h0)
        · simp only [hm, ite_false, Pi.zero_apply]
      rw [he]
      exact Submodule.zero_mem _
    have hne : J.Nonempty := ⟨k, hkJ⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = J.min' hne := ⟨_, rfl⟩
    have hk₀J : k₀ ∈ J := hk₀ ▸ J.min'_mem hne
    have hk₀min : ∀ m ∈ J, k₀ ≤ m := fun m hm => hk₀ ▸ J.min'_le m hm
    have hne' : (J.erase k₀).Nonempty := by
      refine Finset.card_pos.1 ?_
      rw [Finset.card_erase_of_mem hk₀J, hJc]
      omega
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = (J.erase k₀).min' hne' := ⟨_, rfl⟩
    have hk₁E : k₁ ∈ J.erase k₀ := hk₁ ▸ (J.erase k₀).min'_mem hne'
    have hk₁min : ∀ m ∈ J.erase k₀, k₁ ≤ m := fun m hm => hk₁ ▸ (J.erase k₀).min'_le m hm
    obtain ⟨hk₁0, hk₁J⟩ := Finset.mem_erase.1 hk₁E
    have hs₀ : s k₀ = s k := (hJm _).1 hk₀J
    have hs₁ : s k₁ = s k := (hJm _).1 hk₁J
    have he₀ : (Finset.univ.filter fun l => l < k₀ ∧ s l = s k₀) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun l _ hl => ?_
      exact absurd (hk₀min l ((hJm l).2 (hl.2.trans hs₀))) (not_le.2 hl.1)
    have he₁ : (Finset.univ.filter fun l => l < k₁ ∧ s l = s k₁) = {k₀} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun l hl => ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hs₀.trans hs₁.symm⟩
        exact lt_of_le_of_ne (hk₀min k₁ hk₁J) (Ne.symm hk₁0)
      · obtain ⟨_, hlt, hsl⟩ := Finset.mem_filter.1 hl
        by_contra hl0
        exact absurd (hk₁min l (Finset.mem_erase.2 ⟨hl0, (hJm l).2 (hsl.trans hs₁)⟩)) (not_le.2 hlt)
    have hKmem : ∀ m, s m = s k → (Finset.univ.filter fun l => l < m ∧ s l = s m).card < 2 → m ∈ K := by
      intro m hm hcard
      rw [hK, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (by rw [hm]; exact h0), hcard⟩
    have hc₀ : c k₀ = res x k := by
      have h : valueCount s (s k₀) ≠ 1 := by rw [hs₀]; exact h1
      rw [hc]
      simp only [h, ite_false, he₀, ite_true]
      rw [hres]
      simp only [hs₀]
    have hc₁ : c k₁ = res y k := by
      have h : valueCount s (s k₁) ≠ 1 := by rw [hs₁]; exact h1
      rw [hc]
      simp only [h, ite_false, he₁, Finset.singleton_ne_empty]
      rw [hres]
      simp only [hs₁]
    have hx : res x k ∈ Submodule.span ℝ (K.image c : Set (Fin n → ℝ)) :=
      hc₀ ▸ hmem k₀ (hKmem k₀ hs₀ (by rw [he₀, Finset.card_empty]; exact two_pos))
    have hy : res y k ∈ Submodule.span ℝ (K.image c : Set (Fin n → ℝ)) :=
      hc₁ ▸ hmem k₁ (hKmem k₁ hs₁ (by rw [he₁, Finset.card_singleton]; exact one_lt_two))
    obtain ⟨α, hα⟩ : ∃ α, α = ∑ m, if s m = s k then π m * x m else 0 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = ∑ m, if s m = s k then π m * y m else 0 := ⟨_, rfl⟩
    obtain ⟨qa, hqa⟩ : ∃ q, q = witQ s x x k := ⟨_, rfl⟩
    obtain ⟨qb, hqb⟩ : ∃ q, q = witQ s x y k := ⟨_, rfl⟩
    obtain ⟨qc, hqc⟩ : ∃ q, q = witQ s y y k := ⟨_, rfl⟩
    have hD : qa * qc - qb ^ 2 ≠ 0 := by
      rw [hqa, hqb, hqc]
      exact hg k h2
    have he : (fun m => if s m = s k then π m else 0) =
        ((qa * qc - qb ^ 2)⁻¹ * (qc * α - qb * β)) • res x k +
          ((qa * qc - qb ^ 2)⁻¹ * (qa * β - qb * α)) • res y k := by
      funext m
      rw [hres]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hm : s m = s k
      swap
      · simp only [hm, ite_false, mul_zero, add_zero]
      simp only [hm, ite_true]
      have h3 := (hπ m (hcnt m hm)).2 (by rw [hm]; exact h0)
      have h4 : ∀ a, π a * witP s x y a m = (if a = m then π a * (qa * qc - qb ^ 2) else 0) -
          (qc * x m - qb * y m) * (if s a = s k then π a * x a else 0) -
          (qa * y m - qb * x m) * (if s a = s k then π a * y a else 0) := by
        intro a
        unfold witP
        simp only [Matrix.of_apply]
        rw [witQ_congr s x x hm, witQ_congr s y y hm, witQ_congr s x y hm, ← hqa, ← hqb, ← hqc, hm]
        by_cases ha : s a = s k
        · simp only [ha, ite_true]
          split_ifs <;> ring1
        · have ham : a ≠ m := fun h => ha (by rw [h]; exact hm)
          simp only [ha, ham, ite_false]
          ring1
      rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ m, ← hα, ← hβ] at h3
      simp only [Finset.mem_univ, ite_true] at h3
      refine mul_left_cancel₀ hD ?_
      have h5 : ∀ u w : ℝ, (qa * qc - qb ^ 2) * ((qa * qc - qb ^ 2)⁻¹ * u * x m +
          (qa * qc - qb ^ 2)⁻¹ * w * y m) = u * x m + w * y m := by
        intro u w
        rw [mul_assoc (qa * qc - qb ^ 2)⁻¹, mul_assoc (qa * qc - qb ^ 2)⁻¹, ← mul_add, mul_inv_cancel_left₀ hD]
      rw [h5]
      linear_combination h3
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
  calc Module.finrank ℝ (spc_T s x y) ≤ Module.finrank ℝ (Submodule.span ℝ (K.image c : Set (Fin n → ℝ))) :=
        Submodule.finrank_mono hle
    _ ≤ (K.image c).card := finrank_span_finset_le_card (R := ℝ) (K.image c)
    _ ≤ K.card := Finset.card_image_le

/-- A subspace has a basis that is orthonormal for the dot product. -/
theorem spc_basis {n : ℕ} (T : Submodule ℝ (Fin n → ℝ)) :
    ∃ c : Fin (Module.finrank ℝ T) → Fin n → ℝ, (∀ a b, c a ⬝ᵥ c b = if a = b then 1 else 0) ∧
      ∀ π ∈ T, ∃ t : Fin (Module.finrank ℝ T) → ℝ, π = ∑ a, t a • c a := by
  obtain ⟨E, hE⟩ : ∃ E : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      E = T.map ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨_, rfl⟩
  have hd : Module.finrank ℝ E = Module.finrank ℝ T := by
    rw [hE]
    exact LinearEquiv.finrank_map_eq _ _
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ T)) ℝ E) :=
    ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr hd)⟩
  refine ⟨fun a => WithLp.ofLp (b a : EuclideanSpace ℝ (Fin n)), fun a a' => ?_, fun π hπ => ?_⟩
  · have h := orthonormal_iff_ite.1 b.orthonormal a a'
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  · have hmem : WithLp.toLp 2 π ∈ E := by
      rw [hE]
      exact ⟨π, hπ, rfl⟩
    refine ⟨fun a => b.repr ⟨_, hmem⟩ a, ?_⟩
    have h := congrArg (fun z : E => WithLp.ofLp (z : EuclideanSpace ℝ (Fin n))) (b.sum_repr ⟨_, hmem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul] at h
    exact h.symm

/-- Almost every orthogonal `V` has the property that no nonzero vector `π` of `T` has `V π` equal to zero on a set of
at least `dim T` coordinates. -/
theorem spc_generic_inj {n : ℕ} (T : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n))
    (hI : Module.finrank ℝ T ≤ I.card) (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] :
    ∀ᵐ V : Matrix.orthogonalGroup (Fin n) ℝ ∂μ, ∀ π ∈ T,
      (∀ b ∈ I, ∑ k, (V : Matrix (Fin n) (Fin n) ℝ) b k * π k = 0) → π = 0 := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨c, hc, hspan⟩ := spc_basis T
  obtain ⟨e⟩ : Nonempty (Fin (Module.finrank ℝ T) ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hI)
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (Module.finrank ℝ T) → Fin n, φ = fun a => (e a).1 := ⟨_, rfl⟩
  have hφi : Function.Injective φ := by
    rw [hφ]
    exact fun a b h => e.injective (Subtype.ext h)
  have hφI : ∀ a, φ a ∈ I := fun a => by
    rw [hφ]
    exact (e a).2
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin (Module.finrank ℝ T)) (Fin (Module.finrank ℝ T)) ℝ,
      M = fun Z => Matrix.of fun a b => ∑ k, Z k (φ a) * c b k := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Matrix (Fin n) (Fin n) ℝ → ℝ, f = fun Z => (M Z).det ^ 2 := ⟨_, rfl⟩
  have hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z, f Z = MvPolynomial.eval (fun a => Z a.1 a.2) p := by
    refine ⟨(Matrix.of fun a b => ∑ k, MvPolynomial.X (k, φ a) * MvPolynomial.C (c b k)).det ^ 2, fun Z => ?_⟩
    rw [hf, map_pow, RingHom.map_det]
    refine congrArg (fun A : Matrix (Fin (Module.finrank ℝ T)) (Fin (Module.finrank ℝ T)) ℝ => A.det ^ 2) ?_
    rw [hM]
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
  have hhom : ∀ (t : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), f (t • Z) = t ^ (2 * Module.finrank ℝ T) * f Z := by
    intro t Z
    have h : M (t • Z) = t • M Z := by
      rw [hM]
      ext a b
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hf]
    simp only [h, Matrix.det_smul, Fintype.card_fin]
    ring1
  have hsign : ∀ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) → ∀ Z, f (Z * Matrix.diagonal ε) = f Z := by
    intro ε hε Z
    have h : M (Z * Matrix.diagonal ε) = Matrix.diagonal (fun a => ε (φ a)) * M Z := by
      rw [hM]
      ext a b
      rw [Matrix.diagonal_mul]
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring1
    have h1 : (∏ a, ε (φ a)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun a _ => ?_
      rcases hε (φ a) with h | h
      · rw [h, one_pow]
      · rw [h, neg_one_sq]
    rw [hf]
    simp only [h, Matrix.det_mul, Matrix.det_diagonal, mul_pow, h1, one_mul]
  obtain ⟨W, hW⟩ := wit_exists_orthogonal c (fun a => Pi.single (φ a) 1) hc (fun a b => by
    rw [single_dotProduct, one_mul]
    by_cases h : a = b
    · rw [h, Pi.single_eq_same]
      simp only [ite_true]
    · rw [Pi.single_eq_of_ne (fun h' => h (hφi h'))]
      simp only [h, ite_false])
  have hfW : f (W : Matrix (Fin n) (Fin n) ℝ).transpose ≠ 0 := by
    have h : M (W : Matrix (Fin n) (Fin n) ℝ).transpose = 1 := by
      rw [hM]
      ext a b
      have h1 := congrFun (hW b) (φ a)
      change ∑ k, (W : Matrix (Fin n) (Fin n) ℝ) (φ a) k * c b k = _
      change ∑ k, (W : Matrix (Fin n) (Fin n) ℝ) (φ a) k * c b k = _ at h1
      rw [h1, Matrix.one_apply]
      by_cases hab : a = b
      · rw [hab, Pi.single_eq_same]
        simp only [ite_true]
      · rw [Pi.single_eq_of_ne (fun h' => hab (hφi h'))]
        simp only [hab, ite_false]
    rw [hf]
    simp only [h, Matrix.det_one, one_pow]
    exact one_ne_zero
  have hmemW : (W : Matrix (Fin n) (Fin n) ℝ).transpose ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [← gr_inv_coe]
    exact (W⁻¹).2
  have h0 := haar_zeros_eq_zero f hpoly _ hhom hsign _ hmemW hfW μ
  have hfc : Continuous f := by
    obtain ⟨p, hp⟩ := hpoly
    rw [funext hp]
    exact (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun a => (continuous_apply a.2).comp (continuous_apply a.1))
  have hs : MeasurableSet {X : Matrix.orthogonalGroup (Fin n) ℝ | f (X : Matrix (Fin n) (Fin n) ℝ) = 0} :=
    (isClosed_eq (hfc.comp continuous_subtype_val) continuous_const).measurableSet
  have hae : ∀ᵐ V : Matrix.orthogonalGroup (Fin n) ℝ ∂μ, f (V : Matrix (Fin n) (Fin n) ℝ).transpose ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ← gr_inv_coe]
    exact ((measurePreserving_orthogonal_inv μ).measure_preimage hs.nullMeasurableSet).trans h0
  refine hae.mono fun V hV π hπ hzero => ?_
  obtain ⟨t, ht⟩ := hspan π hπ
  have hdet : (M (V : Matrix (Fin n) (Fin n) ℝ).transpose).det ≠ 0 := by
    intro h
    apply hV
    rw [hf]
    simp only [h, zero_pow two_ne_zero]
  have hmul : M (V : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ t = 0 := by
    funext a
    have h1 := hzero (φ a) (hφI a)
    change (V : Matrix (Fin n) (Fin n) ℝ) (φ a) ⬝ᵥ π = 0 at h1
    rw [ht, dotProduct_sum] at h1
    rw [hM, Pi.zero_apply, ← h1]
    change ∑ b, (∑ k, (V : Matrix (Fin n) (Fin n) ℝ) (φ a) k * c b k) * t b = _
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have ht0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  rw [ht, ht0]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]

theorem spc_witQ_continuous {Z : Type*} [TopologicalSpace Z] {n : ℕ} (s : Fin n → ℝ) {x y : Z → Fin n → ℝ}
    (hx : ∀ k, Continuous fun z => x z k) (hy : ∀ k, Continuous fun z => y z k) (l : Fin n) :
    Continuous fun z => witQ s (x z) (y z) l := by
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases h : s m = s l
  · simp only [h, ite_true]
    exact (hx m).mul (hy m)
  · simp only [h, ite_false]
    exact continuous_const

/-- Almost every `U` has nonzero Gram determinants in two different rows. -/
theorem spc_ae_gram {n : ℕ} (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    ∀ᵐ U ∂μ, spc_gram s (U : Matrix.orthogonalGroup (Fin n) ℝ).1 i j := by
  refine ae_all_iff.2 fun k => ?_
  by_cases hk : 2 ≤ valueCount s (s k)
  swap
  · exact Filter.Eventually.of_forall fun U h => absurd h hk
  obtain ⟨k', hk', hne⟩ : ∃ k', s k' = s k ∧ k' ≠ k := by
    have h : 1 < (Finset.univ.filter fun i => s i = s k).card := hk
    obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne h k
    exact ⟨a, (Finset.mem_filter.1 ha).2, hne⟩
  obtain ⟨f, hf⟩ : ∃ f : Matrix (Fin n) (Fin n) ℝ → ℝ, f = fun Z =>
      witQ s (Z i) (Z i) k * witQ s (Z j) (Z j) k - witQ s (Z i) (Z j) k ^ 2 := ⟨_, rfl⟩
  have hpoly : ∃ p : MvPolynomial (Fin n × Fin n) ℝ, ∀ Z, f Z = MvPolynomial.eval (fun a => Z a.1 a.2) p := by
    obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin n → MvPolynomial (Fin n × Fin n) ℝ, q = fun a b =>
        ∑ m, if s m = s k then MvPolynomial.X (a, m) * MvPolynomial.X (b, m) else 0 := ⟨_, rfl⟩
    have hev : ∀ (a b : Fin n) (Z : Matrix (Fin n) (Fin n) ℝ),
        MvPolynomial.eval (fun c => Z c.1 c.2) (q a b) = witQ s (Z a) (Z b) k := by
      intro a b Z
      rw [hq]
      unfold witQ
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : s m = s k
      · simp only [hm, ite_true, map_mul, MvPolynomial.eval_X]
      · simp only [hm, ite_false, map_zero]
    refine ⟨q i i * q j j - q i j ^ 2, fun Z => ?_⟩
    rw [hf, map_sub, map_mul, map_pow, hev, hev, hev]
  have hhom : ∀ (t : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), f (t • Z) = t ^ 4 * f Z := by
    intro t Z
    have h : ∀ a b : Fin n, witQ s ((t • Z) a) ((t • Z) b) k = t ^ 2 * witQ s (Z a) (Z b) k := by
      intro a b
      unfold witQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : s m = s k
      · simp only [hm, ite_true, Matrix.smul_apply, smul_eq_mul]
        ring1
      · simp only [hm, ite_false, mul_zero]
    rw [hf]
    simp only [h]
    ring1
  have hsign : ∀ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) → ∀ Z, f (Z * Matrix.diagonal ε) = f Z := by
    intro ε hε Z
    have h : ∀ a b : Fin n, witQ s ((Z * Matrix.diagonal ε) a) ((Z * Matrix.diagonal ε) b) k =
        witQ s (Z a) (Z b) k := by
      intro a b
      unfold witQ
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : s m = s k
      · have h1 : ε m * ε m = 1 := by
          rcases hε m with h | h
          · rw [h, one_mul]
          · rw [h, neg_one_mul, neg_neg]
        simp only [hm, ite_true, Matrix.mul_diagonal]
        linear_combination Z a m * Z b m * h1
      · simp only [hm, ite_false]
    rw [hf]
    simp only [h]
  have horth : ∀ a b : Fin n, a ≠ b → ∀ c d : Fin 2,
      (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin n → ℝ) c ⬝ᵥ
        (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin n → ℝ) d = if c = d then 1 else 0 := by
    intro a b hab c d
    fin_cases c <;> fin_cases d <;> simp [hab, hab.symm]
  obtain ⟨W, hW⟩ := wit_exists_orthogonal _ _ (horth i j hij) (horth k k' hne.symm)
  have hmemW : (W : Matrix (Fin n) (Fin n) ℝ).transpose ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [← gr_inv_coe]
    exact (W⁻¹).2
  have hfW : f (W : Matrix (Fin n) (Fin n) ℝ).transpose ≠ 0 := by
    have hrow : ∀ a b : Fin n, (W : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single a 1 = Pi.single b 1 →
        (W : Matrix (Fin n) (Fin n) ℝ).transpose a = Pi.single b 1 := by
      intro a b h
      rw [Matrix.mulVec_single_one] at h
      exact h
    have hi := hrow i k (hW 0)
    have hj := hrow j k' (hW 1)
    have h : ∀ a b : Fin n, s a = s k →
        witQ s (Pi.single a 1) (Pi.single b 1) k = if a = b then 1 else 0 := by
      intro a b ha
      unfold witQ
      rw [Finset.sum_eq_single a]
      · simp only [ha, ite_true, Pi.single_eq_same, one_mul, Pi.single_apply]
      · intro m _ hm
        rw [Pi.single_eq_of_ne hm, zero_mul, ite_self]
      · exact fun h => absurd (Finset.mem_univ a) h
    rw [hf]
    simp only [hi, hj]
    rw [h k k rfl, h k' k' hk', h k k' rfl]
    simp only [ite_true, hne.symm, ite_false]
    norm_num
  have h0 := haar_zeros_eq_zero f hpoly 4 hhom hsign _ hmemW hfW μ
  have h1 : ∀ᵐ U ∂μ, f (U : Matrix.orthogonalGroup (Fin n) ℝ).1 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact h0
  refine h1.mono fun U hU _ => ?_
  rw [hf] at hU
  exact hU

/-- The pairs with nonzero Gram determinants at which the revealed positions of row `i` determine a vector of
`spc_T`. -/
def spc_G {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j : Fin n) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) :=
  {z | spc_gram s z.1.1 i j ∧ ∀ π ∈ spc_T s (z.1.1 i) (z.1.1 j),
    (∀ b, (i, b) ∈ Ω → ∑ k, z.2.1 b k * π k = 0) → π = 0}

theorem spc_isOpen_G {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) (i j : Fin n) :
    IsOpen (spc_G s Ω i j) := by
  have := pack_compactSpace n
  have hentry : ∀ a b : Fin n, Continuous fun U : Matrix.orthogonalGroup (Fin n) ℝ => U.1 a b :=
    fun a b => continuous_subtype_val.matrix_elem a b
  have h1 : IsOpen {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ |
      spc_gram s z.1.1 i j} := by
    have h : {z : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ | spc_gram s z.1.1 i j} =
        ⋂ k, ⋂ _ : 2 ≤ valueCount s (s k), {z | witQ s (z.1.1 i) (z.1.1 i) k * witQ s (z.1.1 j) (z.1.1 j) k -
          witQ s (z.1.1 i) (z.1.1 j) k ^ 2 ≠ 0} := by
      ext z
      simp only [Set.mem_iInter]
      rfl
    rw [h]
    refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => ?_
    have hq : ∀ a b : Fin n, Continuous fun z : Matrix.orthogonalGroup (Fin n) ℝ ×
        Matrix.orthogonalGroup (Fin n) ℝ => witQ s (z.1.1 a) (z.1.1 b) k := fun a b =>
      spc_witQ_continuous s (fun m => (hentry a m).comp continuous_fst) (fun m => (hentry b m).comp continuous_fst) k
    exact isOpen_ne_fun (((hq i i).mul (hq j j)).sub ((hq i j).pow 2)) continuous_const
  obtain ⟨C, hC⟩ : ∃ C : Set ((Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) ×
      (Fin n → ℝ)), C = {w | w.2 ∈ Metric.sphere (0 : Fin n → ℝ) 1 ∧
        w.2 ∈ spc_T s (w.1.1.1 i) (w.1.1.1 j) ∧ ∀ b, (i, b) ∈ Ω → ∑ k, w.1.2.1 b k * w.2 k = 0} := ⟨_, rfl⟩
  have hsnd : ∀ k : Fin n, Continuous fun w : (Matrix.orthogonalGroup (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin n) ℝ) × (Fin n → ℝ) => w.2 k := fun k => (continuous_apply k).comp continuous_snd
  have hx : ∀ a k : Fin n, Continuous fun w : (Matrix.orthogonalGroup (Fin n) ℝ ×
      Matrix.orthogonalGroup (Fin n) ℝ) × (Fin n → ℝ) => w.1.1.1 a k :=
    fun a k => (hentry a k).comp (continuous_fst.comp continuous_fst)
  have hCc : IsClosed C := by
    have h : C = Prod.snd ⁻¹' Metric.sphere (0 : Fin n → ℝ) 1 ∩
        ((⋂ l, ⋂ _ : 2 ≤ valueCount s (s l), ({w | s l = 0 → w.2 l = 0} ∩
          {w | s l ≠ 0 → ∑ k, w.2 k * witP s (w.1.1.1 i) (w.1.1.1 j) k l = 0})) ∩
        ⋂ b, ⋂ _ : (i, b) ∈ Ω, {w | ∑ k, w.1.2.1 b k * w.2 k = 0}) := by
      rw [hC]
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [h]
    refine (Metric.isClosed_sphere.preimage continuous_snd).inter (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun l => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
      · by_cases h0 : s l = 0
        · simp only [h0, forall_const]
          exact isClosed_eq (hsnd l) continuous_const
        · simp only [h0, IsEmpty.forall_iff]
          exact isClosed_univ
      · by_cases h0 : s l = 0
        · simp only [h0, ne_eq, not_true_eq_false, IsEmpty.forall_iff]
          exact isClosed_univ
        · simp only [ne_eq, h0, not_false_eq_true, forall_const]
          have hP := witP_continuous (Z := (Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ) × (Fin n → ℝ)) s (x := fun w => w.1.1.1 i) (y := fun w => w.1.1.1 j)
            (hx i) (hx j)
          exact isClosed_eq (continuous_finsetSum _ fun k _ => (hsnd k).mul (hP.matrix_elem k l)) continuous_const
    · refine isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun k _ =>
        ((hentry b k).comp (continuous_snd.comp continuous_fst)).mul (hsnd k)
  have hCk : IsCompact C := by
    refine (isCompact_univ.prod (isCompact_sphere (0 : Fin n → ℝ) 1)).of_isClosed_subset hCc fun w hw => ?_
    rw [hC] at hw
    exact ⟨Set.mem_univ _, hw.1⟩
  have h2 : spc_G s Ω i j = {z | spc_gram s z.1.1 i j} ∩ (Prod.fst '' C)ᶜ := by
    ext z
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨hg, ?_⟩
      rintro ⟨w, hw, rfl⟩
      rw [hC] at hw
      obtain ⟨hw1, hw2, hw3⟩ := hw
      rw [h w.2 hw2 hw3, mem_sphere_zero_iff_norm, norm_zero] at hw1
      exact zero_ne_one hw1
    · rintro ⟨hg, h⟩
      refine ⟨hg, fun π hπ h0 => ?_⟩
      by_contra hne
      refine h ⟨(z, ‖π‖⁻¹ • π), ?_, rfl⟩
      rw [hC]
      refine ⟨?_, Submodule.smul_mem _ _ hπ, fun b hb => ?_⟩
      · change ‖π‖⁻¹ • π ∈ Metric.sphere (0 : Fin n → ℝ) 1
        rw [mem_sphere_zero_iff_norm]
        exact norm_smul_inv_norm (𝕜 := ℝ) hne
      · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ‖π‖⁻¹, ← Finset.mul_sum, h0 b hb, mul_zero]
  rw [h2]
  exact h1.inter (hCk.image continuous_fst).isClosed.isOpen_compl

/-- `spc_G` has full measure if row `i` has enough revealed entries. -/
theorem spc_ae_G {n : ℕ} (s : Fin n → ℝ) (Ω : Finset (Fin n × Fin n)) {i j : Fin n} (hij : i ≠ j)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hrow : (Finset.univ.filter fun k => (s k ≠ 0 ∨ valueCount s 0 = 1) ∧
      (Finset.univ.filter fun l => l < k ∧ s l = s k).card < 2).card ≤
        (Finset.univ.filter fun b => (i, b) ∈ Ω).card) :
    ∀ᵐ z ∂(μ.prod μ), z ∈ spc_G s Ω i j := by
  have := pack_secondCountable n
  refine (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ) (p := fun z => z ∈ spc_G s Ω i j)
    (spc_isOpen_G s Ω i j).measurableSet).2 ?_
  refine (spc_ae_gram s hij μ).mono fun U hU => ?_
  have h := spc_generic_inj (spc_T s (U.1 i) (U.1 j)) (Finset.univ.filter fun b => (i, b) ∈ Ω)
    ((spc_finrank_T s (U.1 i) (U.1 j) hU).trans hrow) μ
  exact h.mono fun V hV => ⟨hU, fun π hπ h0 => hV π hπ fun b hb => h0 b (Finset.mem_filter.1 hb).2⟩

end OrthogonalCompletion

end
