module

public import OrthogonalCompletion.GenericRank
public import OrthogonalCompletion.LocalUniqueness
public import OrthogonalCompletion.TwoRotations

/-!
# Witnesses for the two properties of the entries

Permutation matrices, and a matrix with one rotated block of size two.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The permutation matrix whose column `c` is the unit vector `σ c`. -/
def ent_P {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = σ c then 1 else 0

theorem ent_P_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) : ent_P σ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, ent_P, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, σ.apply_eq_iff_eq]

/-- The permutation matrix as an element of the orthogonal group. -/
def ent_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨ent_P σ, ent_P_mem σ⟩

theorem ent_svd_perm {n : ℕ} (s : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n)) (r c : Fin n) :
    svdMatrix s (ent_perm σ) (ent_perm τ) r c = if σ.symm r = τ.symm c then s (σ.symm r) else 0 := by
  rw [svdMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  change ∑ m, (if r = σ m then (1 : ℝ) else 0) * s m * (if c = τ m then (1 : ℝ) else 0) = _
  rw [Finset.sum_eq_single (σ.symm r)]
  · simp only [σ.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : σ.symm r = τ.symm c
    · have h' : c = τ (σ.symm r) := by rw [h, τ.apply_symm_apply]
      rw [if_pos_eq h', if_pos_eq h, mul_one]
    · have h' : c ≠ τ (σ.symm r) := fun e => h (by rw [e, τ.symm_apply_apply])
      rw [if_neg_eq h', if_neg_eq h, mul_zero]
  · intro m _ hm
    have h : r ≠ σ m := fun e => hm (by rw [e, σ.symm_apply_apply])
    rw [if_neg_eq h, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ent_exists_perm {n : ℕ} {p q i j : Fin n} (hpq : p ≠ q) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin n), σ p = i ∧ σ q = j := by
  refine ⟨(Equiv.swap p i).trans (Equiv.swap (Equiv.swap p i q) j), ?_, ?_⟩
  · have hx : i ≠ Equiv.swap p i q := fun h => by
      apply hpq
      apply (Equiv.swap p i).injective
      rw [Equiv.swap_apply_left]
      exact h
    rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx hij]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- The sum of the squares of the entries of `Xᵀ X`. -/
def ent_tr4 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ c, ∑ d, (∑ a, X a c * X a d) * (∑ a, X a c * X a d)

/-- The matrix `X` with the signs changed where `H` is true. -/
def ent_flip {n : ℕ} (H : Fin n × Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (if H (a, b) = true then -1 else 1) * X a b

theorem ent_flip_apply {n : ℕ} (H : Fin n × Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    ent_flip H X a b = (if H (a, b) = true then -1 else 1) * X a b := rfl

theorem ent_tr4_eq_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    ent_tr4 X = Matrix.trace (X.transpose * X * (X.transpose * X)) := by
  simp only [ent_tr4, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := X.transpose * X)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem ent_tr4_svd {n : ℕ} (s : Fin n → ℝ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    ent_tr4 (svdMatrix s U V) = Matrix.trace (Matrix.diagonal s * Matrix.diagonal s *
      (Matrix.diagonal s * Matrix.diagonal s)) := by
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2
  have hV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
  have h1 : (svdMatrix s U V).transpose * svdMatrix s U V = (V : Matrix (Fin n) (Fin n) ℝ) *
      (Matrix.diagonal s * Matrix.diagonal s) * (V : Matrix (Fin n) (Fin n) ℝ).transpose := by
    simp only [svdMatrix, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℝ).transpose (U : Matrix (Fin n) (Fin n) ℝ), hU,
      Matrix.one_mul]
  have h2 : ∀ D E : Matrix (Fin n) (Fin n) ℝ,
      (V : Matrix (Fin n) (Fin n) ℝ) * D * (V : Matrix (Fin n) (Fin n) ℝ).transpose *
        ((V : Matrix (Fin n) (Fin n) ℝ) * E * (V : Matrix (Fin n) (Fin n) ℝ).transpose) =
      (V : Matrix (Fin n) (Fin n) ℝ) * (D * E) * (V : Matrix (Fin n) (Fin n) ℝ).transpose := by
    intro D E
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℝ).transpose (V : Matrix (Fin n) (Fin n) ℝ), hV,
      Matrix.one_mul]
  rw [ent_tr4_eq_trace, h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- The difference of the two fourth moments for a matrix with one block of size two in rows `i`, `j` and columns
`k`, `l`. -/
theorem ent_tr4_flip {n : ℕ} (H : Fin n × Fin n → Bool) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : H (i, k) = true) (hil : H (i, l) = false) (hjk : H (j, k) = false) (hjl : H (j, l) = false)
    (X : Matrix (Fin n) (Fin n) ℝ) (h1 : ∀ a b, a = i ∨ a = j → b ≠ k → b ≠ l → X a b = 0)
    (h2 : ∀ a b, a ≠ i → a ≠ j → b = k ∨ b = l → X a b = 0)
    (h3 : ∀ a, a ≠ i → a ≠ j → ∀ b b', b ≠ b' → X a b * X a b' = 0) :
    ent_tr4 (ent_flip H X) - ent_tr4 X = -8 * (X i k * X i l * (X j k * X j l)) := by
  have hsum : ∀ g : Fin n → ℝ, (∀ a, a ≠ i → a ≠ j → g a = 0) → ∑ a, g a = g i + g j := by
    intro g hg
    rw [rot_sum_split hij.symm g, Finset.sum_eq_zero, add_zero]
    intro a ha
    exact hg a (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1 (Finset.mem_erase.1 ha).1
  have hmain : ∀ c d, c = k ∧ d = l ∨ c = l ∧ d = k →
      (∑ a, ent_flip H X a c * ent_flip H X a d) * (∑ a, ent_flip H X a c * ent_flip H X a d) -
        (∑ a, X a c * X a d) * (∑ a, X a c * X a d) = -4 * (X i k * X i l * (X j k * X j l)) := by
    intro c d hcd
    have hc : c = k ∨ c = l := hcd.imp And.left And.left
    have hX : ∑ a, X a c * X a d = X i k * X i l + X j k * X j l := by
      rw [hsum (fun a => X a c * X a d) fun a hai haj => by
        change X a c * X a d = 0
        rw [h2 a c hai haj hc, zero_mul]]
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ring
    have hY : ∑ a, ent_flip H X a c * ent_flip H X a d = -(X i k * X i l) + X j k * X j l := by
      rw [hsum (fun a => ent_flip H X a c * ent_flip H X a d) fun a hai haj => by
        change ent_flip H X a c * ent_flip H X a d = 0
        rw [ent_flip_apply, h2 a c hai haj hc, mul_zero, zero_mul]]
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [ent_flip_apply, hik, hil, hjk, hjl, Bool.false_eq_true, ↓reduceIte]
        ring
      · simp only [ent_flip_apply, hik, hil, hjk, hjl, Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hX, hY]
    ring
  have hrest : ∀ c d, ¬(c = k ∧ d = l) → ¬(c = l ∧ d = k) →
      (∑ a, ent_flip H X a c * ent_flip H X a d) * (∑ a, ent_flip H X a c * ent_flip H X a d) -
        (∑ a, X a c * X a d) * (∑ a, X a c * X a d) = 0 := by
    intro c d hn1 hn2
    have hflip : ∀ a, ent_flip H X a c * ent_flip H X a d =
        ((if H (a, c) = true then -1 else 1) * (if H (a, d) = true then -1 else 1)) * (X a c * X a d) := by
      intro a
      simp only [ent_flip_apply]
      ring
    by_cases hcd : c = d
    · subst hcd
      have h : ∀ a, ent_flip H X a c * ent_flip H X a c = X a c * X a c := by
        intro a
        rw [hflip]
        split_ifs <;> ring
      simp only [h, sub_self]
    · have h0 : ∀ a, X a c * X a d = 0 := by
        intro a
        by_cases ha : a = i ∨ a = j
        · by_cases hc : c = k ∨ c = l
          · have hd : d ≠ k ∧ d ≠ l := by
              rcases hc with rfl | rfl
              · exact ⟨fun e => hcd e.symm, fun e => hn1 ⟨rfl, e⟩⟩
              · exact ⟨fun e => hn2 ⟨rfl, e⟩, fun e => hcd e.symm⟩
            rw [h1 a d ha hd.1 hd.2, mul_zero]
          · rw [not_or] at hc
            rw [h1 a c ha hc.1 hc.2, zero_mul]
        · rw [not_or] at ha
          exact h3 a ha.1 ha.2 c d hcd
      simp only [hflip, h0, mul_zero, Finset.sum_const_zero, sub_self]
  have hterm : ∀ c d, (∑ a, ent_flip H X a c * ent_flip H X a d) * (∑ a, ent_flip H X a c * ent_flip H X a d) -
      (∑ a, X a c * X a d) * (∑ a, X a c * X a d) =
      (if c = k then (if d = l then -4 * (X i k * X i l * (X j k * X j l)) else 0) else 0) +
        (if c = l then (if d = k then -4 * (X i k * X i l * (X j k * X j l)) else 0) else 0) := by
    intro c d
    by_cases ha : c = k ∧ d = l
    · have hn : c ≠ l := fun e => hkl (ha.1.symm.trans e)
      rw [hmain c d (Or.inl ha), if_pos_eq ha.1, if_pos_eq ha.2, if_neg_eq hn, add_zero]
    · by_cases hb : c = l ∧ d = k
      · have hn : c ≠ k := fun e => hkl (e.symm.trans hb.1)
        rw [hmain c d (Or.inr hb), if_neg_eq hn, if_pos_eq hb.1, if_pos_eq hb.2, zero_add]
      · rw [hrest c d ha hb, ← ite_and, ← ite_and, if_neg_eq ha, if_neg_eq hb, add_zero]
  simp only [ent_tr4, ← Finset.sum_sub_distrib]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero,
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Some `t` among `1`, `2`, `3` avoids both equations. -/
theorem ent_exists_t {x y : ℝ} (hx : x ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ x ^ 2 ≠ (t * y) ^ 2 ∧ (t * x) ^ 2 ≠ y ^ 2 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have h1 : ∀ t u : ℝ, t ^ 2 ≠ u ^ 2 → x ^ 2 = (t * y) ^ 2 → x ^ 2 = (u * y) ^ 2 → False := by
    intro t u htu ht hu
    have h : (t ^ 2 - u ^ 2) * y ^ 2 = 0 := by linear_combination hu - ht
    rcases mul_eq_zero.1 h with h | h
    · exact htu (sub_eq_zero.1 h)
    · rw [mul_pow, h, mul_zero] at ht
      exact hx2.ne' ht
  have h2 : ∀ t u : ℝ, t ^ 2 ≠ u ^ 2 → (t * x) ^ 2 = y ^ 2 → (u * x) ^ 2 = y ^ 2 → False := by
    intro t u htu ht hu
    have h : (t ^ 2 - u ^ 2) * x ^ 2 = 0 := by linear_combination ht - hu
    rcases mul_eq_zero.1 h with h | h
    · exact htu (sub_eq_zero.1 h)
    · exact hx2.ne' h
  by_contra h
  have h' : ∀ t : ℝ, t ≠ 0 → x ^ 2 = (t * y) ^ 2 ∨ (t * x) ^ 2 = y ^ 2 := by
    intro t ht
    by_contra hc
    rw [not_or] at hc
    exact h ⟨t, ht, hc.1, hc.2⟩
  rcases h' 1 (by norm_num) with a | a <;> rcases h' 2 (by norm_num) with b | b <;>
    rcases h' 3 (by norm_num) with c | c
  · exact h1 1 2 (by norm_num) a b
  · exact h1 1 2 (by norm_num) a b
  · exact h1 1 3 (by norm_num) a c
  · exact h2 2 3 (by norm_num) b c
  · exact h1 2 3 (by norm_num) b c
  · exact h2 1 3 (by norm_num) a c
  · exact h2 1 2 (by norm_num) a b
  · exact h2 1 2 (by norm_num) a b

/-- There is a matrix `U S Vᵀ` whose two fourth moments differ. -/
theorem ent_exists_witness {n : ℕ} (s : Fin n → ℝ) (hs : s ≠ 0) (H : Fin n × Fin n → Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) (hik : H (i, k) = true) (hil : H (i, l) = false) (hjk : H (j, k) = false)
    (hjl : H (j, l) = false) : ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ,
      ent_tr4 (ent_flip H (svdMatrix s U V)) - ent_tr4 (svdMatrix s U V) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hs
  have hp0 : s p ≠ 0 := hp
  have : Nontrivial (Fin n) := ⟨⟨i, j, hij⟩⟩
  obtain ⟨q, hqp⟩ := exists_ne p
  have hpq : p ≠ q := hqp.symm
  obtain ⟨σ, hσp, hσq⟩ := ent_exists_perm hpq hij
  obtain ⟨τ, hτp, hτq⟩ := ent_exists_perm hpq hkl
  obtain ⟨t, ht0, ht1, ht2⟩ := ent_exists_t (y := s q) hp0
  refine ⟨rot_R hij.symm (Real.pi / 4) * ent_perm σ, rot_R hkl.symm (Real.arctan t) * ent_perm τ, ?_⟩
  rw [two_svd]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = svdMatrix s (ent_perm σ) (ent_perm τ) := ⟨_, rfl⟩
  rw [← hZ]
  have hZe : ∀ a b, Z a b = if σ.symm a = τ.symm b then s (σ.symm a) else 0 := by
    intro a b
    rw [hZ, ent_svd_perm]
  have si : σ.symm i = p := by rw [← hσp, σ.symm_apply_apply]
  have sj : σ.symm j = q := by rw [← hσq, σ.symm_apply_apply]
  have tk : τ.symm k = p := by rw [← hτp, τ.symm_apply_apply]
  have tl : τ.symm l = q := by rw [← hτq, τ.symm_apply_apply]
  have zik : Z i k = s p := by rw [hZe, si, tk, if_pos_eq rfl]
  have zil : Z i l = 0 := by rw [hZe, si, tl, if_neg_eq hpq]
  have zjk : Z j k = 0 := by rw [hZe, sj, tk, if_neg_eq hqp]
  have zjl : Z j l = s q := by rw [hZe, sj, tl, if_pos_eq rfl]
  have zrow : ∀ a b, a = i ∨ a = j → b ≠ k → b ≠ l → Z a b = 0 := by
    intro a b ha hbk hbl
    rw [hZe, if_neg_eq]
    intro e
    rcases ha with rfl | rfl
    · rw [si] at e
      apply hbk
      rw [← hτp, e, τ.apply_symm_apply]
    · rw [sj] at e
      apply hbl
      rw [← hτq, e, τ.apply_symm_apply]
  have zcol : ∀ a b, a ≠ i → a ≠ j → b = k ∨ b = l → Z a b = 0 := by
    intro a b hai haj hb
    rw [hZe, if_neg_eq]
    intro e
    rcases hb with rfl | rfl
    · rw [tk] at e
      apply hai
      rw [← hσp, ← e, σ.apply_symm_apply]
    · rw [tl] at e
      apply haj
      rw [← hσq, ← e, σ.apply_symm_apply]
  have zone : ∀ a b b', b ≠ b' → Z a b * Z a b' = 0 := by
    intro a b b' hbb
    by_cases h : σ.symm a = τ.symm b
    · have h' : σ.symm a ≠ τ.symm b' := fun e => hbb (τ.symm.injective (h.symm.trans e))
      rw [hZe a b', if_neg_eq h', mul_zero]
    · rw [hZe a b, if_neg_eq h, zero_mul]
  obtain ⟨W, hW⟩ : ∃ W, W = (rot_act k l (Real.cos (Real.arctan t)) (Real.sin (Real.arctan t))
      Z.transpose).transpose := ⟨_, rfl⟩
  have hX : two_rot i j k l (Real.pi / 4) (Real.arctan t) Z =
      rot_act i j (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) W := by rw [hW, two_rot]
  rw [hX]
  have wk : ∀ a, W a k = Real.cos (Real.arctan t) * Z a k - Real.sin (Real.arctan t) * Z a l := by
    intro a
    rw [hW, Matrix.transpose_apply, rot_act_i]
    rfl
  have wl : ∀ a, W a l = Real.sin (Real.arctan t) * Z a k + Real.cos (Real.arctan t) * Z a l := by
    intro a
    rw [hW, Matrix.transpose_apply, rot_act_j hkl.symm]
    rfl
  have wo : ∀ a b, b ≠ k → b ≠ l → W a b = Z a b := by
    intro a b hbk hbl
    rw [hW, Matrix.transpose_apply, rot_act_other hbk hbl]
    rfl
  obtain ⟨X, hXdef⟩ : ∃ X, X = rot_act i j (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) W := ⟨_, rfl⟩
  rw [← hXdef]
  have xo : ∀ a b, a ≠ i → a ≠ j → X a b = W a b := by
    intro a b hai haj
    rw [hXdef, rot_act_other hai haj]
  have h1 : ∀ a b, a = i ∨ a = j → b ≠ k → b ≠ l → X a b = 0 := by
    intro a b ha hbk hbl
    have wi : W i b = 0 := by rw [wo i b hbk hbl, zrow i b (Or.inl rfl) hbk hbl]
    have wj : W j b = 0 := by rw [wo j b hbk hbl, zrow j b (Or.inr rfl) hbk hbl]
    rcases ha with rfl | rfl
    · rw [hXdef, rot_act_i, wi, wj, mul_zero, mul_zero, sub_zero]
    · rw [hXdef, rot_act_j hij.symm, wi, wj, mul_zero, mul_zero, add_zero]
  have h2 : ∀ a b, a ≠ i → a ≠ j → b = k ∨ b = l → X a b = 0 := by
    intro a b hai haj hb
    have zk := zcol a k hai haj (Or.inl rfl)
    have zl := zcol a l hai haj (Or.inr rfl)
    rw [xo a b hai haj]
    rcases hb with rfl | rfl
    · rw [wk, zk, zl, mul_zero, mul_zero, sub_zero]
    · rw [wl, zk, zl, mul_zero, mul_zero, add_zero]
  have h3 : ∀ a, a ≠ i → a ≠ j → ∀ b b', b ≠ b' → X a b * X a b' = 0 := by
    intro a hai haj b b' hbb
    by_cases hb : b = k ∨ b = l
    · rw [h2 a b hai haj hb, zero_mul]
    by_cases hb' : b' = k ∨ b' = l
    · rw [h2 a b' hai haj hb', mul_zero]
    rw [not_or] at hb hb'
    rw [xo a b hai haj, xo a b' hai haj, wo a b hb.1 hb.2, wo a b' hb'.1 hb'.2]
    exact zone a b b' hbb
  rw [ent_tr4_flip H hij hkl hik hil hjk hjl X h1 h2 h3]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt 2 / 2 := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by
    rw [hr]
    positivity
  have hc4 : Real.cos (Real.pi / 4) = r := by rw [hr, Real.cos_pi_div_four]
  have hs4 : Real.sin (Real.pi / 4) = r := by rw [hr, Real.sin_pi_div_four]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.cos (Real.arctan t) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (Real.cos_arctan_pos t).ne'
  have hsin : Real.sin (Real.arctan t) = t * c := by
    rw [hc, Real.sin_arctan, Real.cos_arctan]
    ring
  have xik : X i k = r * c * (s p + t * s q) := by
    rw [hXdef, rot_act_i, wk, wk, zik, zil, zjk, zjl, hc4, hs4, hsin, ← hc]
    ring
  have xil : X i l = r * c * (t * s p - s q) := by
    rw [hXdef, rot_act_i, wl, wl, zik, zil, zjk, zjl, hc4, hs4, hsin, ← hc]
    ring
  have xjk : X j k = r * c * (s p - t * s q) := by
    rw [hXdef, rot_act_j hij.symm, wk, wk, zik, zil, zjk, zjl, hc4, hs4, hsin, ← hc]
    ring
  have xjl : X j l = r * c * (t * s p + s q) := by
    rw [hXdef, rot_act_j hij.symm, wl, wl, zik, zil, zjk, zjl, hc4, hs4, hsin, ← hc]
    ring
  have f1 : s p + t * s q ≠ 0 := fun h => ht1 (by
    rw [eq_neg_of_add_eq_zero_left h, neg_sq])
  have f2 : t * s p - s q ≠ 0 := fun h => ht2 (by rw [sub_eq_zero.1 h])
  have f3 : s p - t * s q ≠ 0 := fun h => ht1 (by rw [sub_eq_zero.1 h])
  have f4 : t * s p + s q ≠ 0 := fun h => ht2 (by
    rw [eq_neg_of_add_eq_zero_left h, neg_sq])
  have hrc : r * c ≠ 0 := mul_ne_zero hr0 hc0
  rw [xik, xil, xjk, xjl]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero hrc f1) (mul_ne_zero hrc f2))
    (mul_ne_zero (mul_ne_zero hrc f3) (mul_ne_zero hrc f4)))

end OrthogonalCompletion

end
