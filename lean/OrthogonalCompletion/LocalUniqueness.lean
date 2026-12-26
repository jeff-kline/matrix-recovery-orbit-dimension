module

public import OrthogonalCompletion.SetSample
public import OrthogonalCompletion.Separation

/-!
# Local uniqueness from slightly more than half of the entries

This is the remark at the end of the section "Exact recovery" of the paper, with a rate, and for all orthogonal
matrices whose entries are small enough. The matrix is fixed. Only the revealed positions are random.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem if_pos_eq {q : Prop} [Decidable q] (h : q) {u v : ℝ} : (if q then u else v) = u := by simp [h]

theorem if_neg_eq {q : Prop} [Decidable q] (h : ¬ q) {u v : ℝ} : (if q then u else v) = v := by simp [h]

/-- A matrix with orthonormal rows has at least as many columns as rows. -/
theorem rows_le_cols {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} (hA : A * A.transpose = 1) : p ≤ n := by
  have h1 : (A * A.transpose).rank = p := by rw [hA, Matrix.rank_one, Fintype.card_fin]
  have h2 := (Matrix.rank_mul_le_left A A.transpose).trans A.rank_le_card_width
  rwa [h1, Fintype.card_fin] at h2

theorem cast_sq_rpow (n : ℕ) (y : ℝ) : ((n * n : ℕ) : ℝ) ^ y = (n : ℝ) ^ (2 * y) := by
  rw [Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_two, Nat.cast_mul, sq]

/-- The entries of the normal projection are close to those of a multiple of the identity. -/
theorem normalProj_entry {p n r : ℕ} {A : Matrix (Fin p) (Fin n) ℝ} {C x : ℝ} (hr : 2 * r = p * (p + 1))
    (hx : 1 / (n : ℝ) ≤ x) (hent : ∀ i j, A i j ^ 2 ≤ C * x)
    (hgram : ∀ j l, |(A.transpose * A) j l - (if j = l then (p : ℝ) / n else 0)| ≤ C * x)
    (a b : Fin p × Fin n) :
    |normalProj A a b - (if a = b then (r : ℝ) / ((p * n : ℕ) : ℝ) else 0)| ≤ (C + 1) * x := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  have hp : (0 : ℝ) < p := by exact_mod_cast i.pos
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have hr' : 2 * (r : ℝ) = p * (p + 1) := by exact_mod_cast hr
  have hCx : 0 ≤ C * x := (sq_nonneg _).trans (hent i j)
  have hn1 : 0 < 1 / (n : ℝ) := by positivity
  have hprod : |A i l * A k j| ≤ C * x := by
    have h1 := hent i l
    have h2 := hent k j
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (A i l + A k j)]
    · nlinarith [sq_nonneg (A i l - A k j)]
  have hg := hgram j l
  rw [abs_le] at hprod hg
  have hval : normalProj A (i, j) (k, l) =
      ((if i = k then (A.transpose * A) j l else 0) + A i l * A k j) / 2 := rfl
  rw [hval, abs_le]
  by_cases hik : i = k
  · by_cases hjl : j = l
    · have hrat : (r : ℝ) / ((p * n : ℕ) : ℝ) = ((p : ℝ) / n + 1 / n) / 2 := by
        rw [Nat.cast_mul]
        field_simp
        linarith
      rw [if_pos_eq hjl] at hg
      rw [if_pos_eq hik, if_pos_eq (Prod.ext hik hjl : (i, j) = (k, l)), hrat]
      constructor <;> linarith [hg.1, hg.2, hprod.1, hprod.2]
    · have hne : (i, j) ≠ (k, l) := fun h => hjl (congrArg Prod.snd h)
      rw [if_neg_eq hjl] at hg
      rw [if_pos_eq hik, if_neg_eq hne]
      constructor <;> linarith [hg.1, hg.2, hprod.1, hprod.2]
  · have hne : (i, j) ≠ (k, l) := fun h => hik (congrArg Prod.fst h)
    rw [if_neg_eq hik, if_neg_eq hne]
    constructor <;> linarith [hprod.1, hprod.2]

theorem card_positions (p n : ℕ) : Fintype.card (Fin p × Fin n) = p * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- A bound for a property `F` of the set of missing positions bounds the probability of a property `E` of the set
of revealed positions, if `E Ω` implies `F Ωᶜ`. -/
theorem maskProbability_le {p n m : ℕ} (hle : m ≤ p * n) (E F : Finset (Fin p × Fin n) → Prop) [DecidablePred F]
    (h : ∀ Ω, E Ω → F Ωᶜ) {b : ℝ}
    (hF : (((Finset.powersetCard (p * n - m) (Finset.univ : Finset (Fin p × Fin n))).filter F).card : ℝ) ≤
      b * ((p * n).choose m : ℝ)) :
    maskProbability p n m E ≤ b := by
  classical
  have hcho : (0 : ℝ) < ((p * n).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hle
  unfold maskProbability
  rw [Finset.card_powersetCard, Finset.card_univ, card_positions, div_le_iff₀ hcho]
  refine le_trans (Nat.cast_le.2 ?_) hF
  refine Finset.card_le_card_of_injOn (fun Ω => Ωᶜ) (fun Ω hΩ => ?_) fun _ _ _ _ h => compl_injective h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hΩ)
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, h Ω h2⟩)
  rw [Finset.card_compl, card_positions, (Finset.mem_powersetCard.1 h1).2]

/-- **Local uniqueness for a fixed matrix with orthonormal rows.** Let `A` be a `p × n` matrix with orthonormal
rows, and let `x = (p n) ^ (-1/5)`. Suppose that the squares of its entries are at most `C x` and that the entries
of `Aᵀ * A` differ from those of `(p / n) I` by at most `C x`. Let `m ≥ p n - p (p + 1) / 2 + δ p n`. Except with
probability at most `B (p n) ^ (-11/5)`, the entries of `A` at a uniformly random set of `m` positions determine `A`
locally among the matrices with orthonormal rows. For `p ≤ n` the number `p n - p (p + 1) / 2` is the dimension of
the set of these matrices. -/
theorem frame_locally_determined (C δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p n m : ℕ) (A : Matrix (Fin p) (Fin n) ℝ), A * A.transpose = 1 →
      (∀ i j, A i j ^ 2 ≤ C * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) →
      (∀ j l, |(A.transpose * A) j l - (if j = l then (p : ℝ) / n else 0)| ≤
        C * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ)) →
      (p : ℝ) * n - p * (p + 1) / 2 + δ * (p * n) ≤ m →
      maskProbability p n m (fun Ω => ¬ LocallyDetermined Ω A) ≤ B * ((p * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) := by
  classical
  obtain ⟨B, hB0, hB⟩ := card_not_posDef_le (C + 1) δ hδ
  refine ⟨B, hB0, fun p n m A hA hent hgram hm => ?_⟩
  have hcard := card_positions p n
  have hpow : (0 : ℝ) ≤ ((p * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) := by positivity
  rcases lt_or_ge (p * n) m with hlt | hle
  · unfold maskProbability
    rw [Finset.card_powersetCard, Finset.card_univ, hcard, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, div_zero]
    exact mul_nonneg hB0 hpow
  have hr := normalProj_rank hA
  have hr' : 2 * ((normalProj A).rank : ℝ) = p * (p + 1) := by exact_mod_cast hr
  have hk : δ * ((p * n : ℕ) : ℝ) ≤ ((normalProj A).rank : ℝ) - ((p * n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul]
    linarith
  have hentry : ∀ a b : Fin p × Fin n,
      |normalProj A a b - (if a = b then ((normalProj A).rank : ℝ) / ((p * n : ℕ) : ℝ) else 0)| ≤
        (C + 1) * ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := by
    intro a b
    refine normalProj_entry hr ?_ hent hgram a b
    -- `1 / n ≤ (p n) ^ (-1/5)` because `1 ≤ p ≤ n`
    have hp1 : 1 ≤ p := a.1.pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast a.2.pos
    have hpn : ((p * n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right n (rows_le_cols hA)
    have hpos : (0 : ℝ) < ((p * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1 a.2.pos
    calc 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ (n : ℝ) ^ (2 * (-(1 / 5)) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = ((n * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := (cast_sq_rpow n _).symm
      _ ≤ ((p * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) := Real.rpow_le_rpow_of_nonpos hpos hpn (by norm_num)
  have hmain := hB (Fin p × Fin n) (normalProj A).rank (p * n - m) (normalProj A) (normalProj_isSymm A)
    (normalProj_isIdempotentElem hA) rfl (by rw [hcard]; exact hentry) (by rw [hcard]; exact hk)
  rw [hcard, Nat.choose_symm hle] at hmain
  refine maskProbability_le hle _ _ ?_ hmain
  exact fun Ω hΩ h => hΩ (locallyDetermined_of_posDef hA Ω h)

/-- **Local uniqueness for a fixed orthogonal matrix.** For every `C` and every `δ > 0` there is a constant `B`
with the following property. Let `X` be an orthogonal matrix of order `n` whose entries have squares at most
`C n ^ (-2/5)`, and let `m ≥ (1/2 + δ) n ^ 2`. Reveal the entries of `X` at a uniformly random set of `m`
positions. Except with probability at most `B n ^ (-22/5)`, they determine `X` locally among the orthogonal
matrices. -/
theorem orthogonal_locally_determined (C δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin n) ℝ), X ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      (∀ i j, X i j ^ 2 ≤ C * (n : ℝ) ^ (-(2 / 5) : ℝ)) →
      (1 / 2 + δ) * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ LocallyDetermined Ω X) ≤ B * (n : ℝ) ^ (-(22 / 5) : ℝ) := by
  obtain ⟨B, -, hB⟩ := frame_locally_determined C δ hδ
  refine ⟨B, fun n m X hX hent hm => ?_⟩
  have h1 : X * X.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hX
  have h2 : X.transpose * X = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hX
  have e1 : ((n * n : ℕ) : ℝ) ^ (-(1 / 5) : ℝ) = (n : ℝ) ^ (-(2 / 5) : ℝ) := by
    rw [cast_sq_rpow]
    norm_num
  have e2 : ((n * n : ℕ) : ℝ) ^ (-(11 / 5) : ℝ) = (n : ℝ) ^ (-(22 / 5) : ℝ) := by
    rw [cast_sq_rpow]
    norm_num
  have h := hB n n m X h1 (by rw [e1]; exact hent) ?_ ?_
  · rwa [e2] at h
  · intro j l
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
    rw [h2, Matrix.one_apply, div_self hn, sub_self, abs_zero, e1]
    exact (sq_nonneg _).trans (hent j l)
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- **Local uniqueness for normalized Hadamard matrices.** For every `δ > 0` there is a constant `B` such that,
for every real Hadamard matrix `H` of order `n` and every `m ≥ (1/2 + δ) n ^ 2`, the entries of `H / √n` at a
uniformly random set of `m` positions determine `H / √n` locally among the orthogonal matrices, except with
probability at most `B n ^ (-22/5)`. -/
theorem hadamard_locally_determined (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ (n m : ℕ) (H : Matrix (Fin n) (Fin n) ℝ), H.IsHadamard →
      (1 / 2 + δ) * (n : ℝ) ^ 2 ≤ m →
      maskProbability n n m (fun Ω => ¬ LocallyDetermined Ω ((1 / √(n : ℝ)) • H)) ≤
        B * (n : ℝ) ^ (-(22 / 5) : ℝ) := by
  obtain ⟨B, hB⟩ := orthogonal_locally_determined 1 δ hδ
  refine ⟨B, fun n m H hH hm => hB n m _ ?_ (fun i j => ?_) hm⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact Subsingleton.elim _ _
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      have h1 := hH.mul_conjTranspose
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] at h1
      have h2 : 1 / √(n : ℝ) * (1 / √(n : ℝ)) = 1 / n := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul, h2,
        one_div_mul_cancel hn, one_smul]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    have h1 : H i j * H i j = 1 := by
      have h := Unitary.star_mul_self_of_mem (hH.apply_mem i j)
      rwa [star_trivial] at h
    have h2 : ((1 / √(n : ℝ)) • H) i j ^ 2 = 1 / n := by
      rw [Matrix.smul_apply, smul_eq_mul, mul_pow, sq (H i j), h1, mul_one, div_pow, one_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [h2, one_mul]
    calc 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

end OrthogonalCompletion

end
