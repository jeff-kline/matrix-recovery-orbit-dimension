module

public import OrthogonalCompletion.Coloring
public import OrthogonalCompletion.SetSample

/-!
# Matrices built from colored blocks take any values at most sets of positions

The colors are grouped into blocks. A coefficient matrix is admissible if it links columns of the same block only,
and if it is symmetric on every block, except on one special block, where it is arbitrary. The matrices `u τ vᵀ` with
admissible `τ` form a space with a flat projection, so by Lemma 9 their entries at most sets of positions are
arbitrary, as long as the number of positions is smaller than the dimension by a fixed proportion.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- `g c` is the label of the block that contains the color `c`. Colors with label `0` are not used, and the block with
label `1` is the special one. -/
def Admissible {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (τ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  (∀ j j', τ j j' ≠ 0 → g (f j) = g (f j') ∧ g (f j) ≠ 0) ∧ ∀ j j', g (f j) ≠ 1 → τ j j' = τ j' j

/-- The dimension of the space of admissible matrices: the number of entries that can be chosen freely. -/
def blockDim {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin q × Fin q =>
    g (f p.1) = g (f p.2) ∧ g (f p.1) ≠ 0 ∧ (g (f p.1) = 1 ∨ p.1 ≤ p.2)).card

/-- The entries of `u τ vᵀ` at the positions in `S` can be prescribed, with `τ` admissible. -/
def Prescribable {n q K : ℕ} (u : Matrix (Fin q) (Fin q) ℝ) (v : Matrix (Fin n) (Fin q) ℝ) (f : Fin q → Fin K)
    (g : Fin K → ℕ) (S : Finset (Fin q × Fin n)) : Prop :=
  ∀ y : Fin q × Fin n → ℝ, ∃ τ : Matrix (Fin q) (Fin q) ℝ, Admissible f g τ ∧
    ∀ a ∈ S, (u * τ * v.transpose) a.1 a.2 = y a

theorem blk_if_pos {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} : (if p then a else b) = a := by
  simp [h]

theorem blk_if_neg {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} : (if p then a else b) = b := by
  simp [h]

/-- The projection of a coefficient array onto the admissible ones. -/
noncomputable def blk_proj {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (x : Fin q × Fin q → ℝ) :
    Fin q × Fin q → ℝ := fun j =>
  if g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0 then (if g (f j.1) = 1 then x j else (x j + x j.swap) / 2) else 0

/-- The matrix of `blk_proj`. -/
noncomputable def blk_matrix {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
  Matrix.of fun j k => blk_proj f g (Pi.single k 1) j

theorem blk_mulVec {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (x : Fin q × Fin q → ℝ) :
    (blk_matrix f g).mulVec x = blk_proj f g x := by
  funext j
  have hs : ∀ i : Fin q × Fin q, ∑ k, (Pi.single k (1 : ℝ) : Fin q × Fin q → ℝ) i * x k = x i := fun i => by
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change ∑ k, blk_proj f g (Pi.single k 1) j * x k = blk_proj f g x j
  unfold blk_proj
  by_cases h : g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0
  · simp only [blk_if_pos h]
    by_cases h1 : g (f j.1) = 1
    · simp only [blk_if_pos h1]
      exact hs j
    · simp only [blk_if_neg h1, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib, hs]
  · simp only [blk_if_neg h, zero_mul, Finset.sum_const_zero]

theorem blk_cond_swap {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (j : Fin q × Fin q)
    (h : g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0) :
    (g (f j.swap.1) = g (f j.swap.2) ∧ g (f j.swap.1) ≠ 0) ∧ g (f j.swap.1) = g (f j.1) :=
  ⟨⟨h.1.symm, fun h0 => h.2 (h.1.trans h0)⟩, h.1.symm⟩

theorem blk_proj_idem {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (x : Fin q × Fin q → ℝ) :
    blk_proj f g (blk_proj f g x) = blk_proj f g x := by
  funext j
  by_cases h : g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0
  · obtain ⟨h', e⟩ := blk_cond_swap f g j h
    by_cases h1 : g (f j.1) = 1
    · simp only [blk_proj, blk_if_pos h, blk_if_pos h1]
    · have h2 : ¬ g (f j.swap.1) = 1 := by rwa [e]
      have a : blk_proj f g x j = (x j + x j.swap) / 2 := by
        simp only [blk_proj, blk_if_pos h, blk_if_neg h1]
      have b : blk_proj f g x j.swap = (x j.swap + x j) / 2 := by
        unfold blk_proj
        rw [blk_if_pos h', blk_if_neg h2, Prod.swap_swap]
      have d : blk_proj f g (blk_proj f g x) j = (blk_proj f g x j + blk_proj f g x j.swap) / 2 := by
        generalize blk_proj f g x = y
        simp only [blk_proj, blk_if_pos h, blk_if_neg h1]
      rw [d, a, b]
      ring
  · simp only [blk_proj, blk_if_neg h]

theorem blk_matrix_idem {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) :
    blk_matrix f g * blk_matrix f g = blk_matrix f g := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec]
  simp only [blk_mulVec, blk_proj_idem]

theorem blk_apply {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (j k : Fin q × Fin q) :
    blk_matrix f g j k = if g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0 then
      (if g (f j.1) = 1 then (if j = k then (1 : ℝ) else 0)
        else ((if j = k then 1 else 0) + (if j.swap = k then 1 else 0)) / 2) else 0 := by
  simp only [blk_matrix, Matrix.of_apply, blk_proj, Pi.single_apply]

theorem blk_matrix_symm {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) : (blk_matrix f g).IsSymm := by
  have key : ∀ j k, blk_matrix f g j k ≠ 0 → blk_matrix f g k j = blk_matrix f g j k := by
    intro j k hne
    by_cases h1 : j = k
    · rw [h1]
    by_cases h2 : j.swap = k
    · subst h2
      have h : g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0 := by
        by_contra h
        exact hne (by rw [blk_apply, blk_if_neg h])
      obtain ⟨h', e⟩ := blk_cond_swap f g j h
      rw [blk_apply, blk_apply, blk_if_pos h, blk_if_pos h', e, Prod.swap_swap]
      simp only [eq_comm (a := j.swap) (b := j), ↓reduceIte]
      by_cases h3 : g (f j.1) = 1
      · simp only [blk_if_pos h3]
      · simp only [blk_if_neg h3, add_comm]
    · exact absurd (by simp only [blk_apply, blk_if_neg h1, blk_if_neg h2, add_zero, zero_div, ite_self]) hne
  refine Matrix.IsSymm.ext fun j k => ?_
  by_cases h : blk_matrix f g j k = 0
  · by_cases h' : blk_matrix f g k j = 0
    · rw [h, h']
    · exact (key k j h').symm
  · exact key j k h

theorem blk_trace {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) :
    (blk_matrix f g).trace = (blockDim f g : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin q × Fin q → ℝ, d = fun p => blk_matrix f g p p -
      (if g (f p.1) = g (f p.2) ∧ g (f p.1) ≠ 0 ∧ (g (f p.1) = 1 ∨ p.1 ≤ p.2) then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have hanti : ∀ p, d p.swap = -d p := by
    intro p
    simp only [hd]
    by_cases h : g (f p.1) = g (f p.2) ∧ g (f p.1) ≠ 0
    · obtain ⟨h', e⟩ := blk_cond_swap f g p h
      rw [blk_apply, blk_apply, blk_if_pos h, blk_if_pos h', e]
      simp only [Prod.fst_swap, Prod.snd_swap] at h' e ⊢
      have i1 : (g (f p.2) = g (f p.1) ∧ g (f p.2) ≠ 0 ∧ (g (f p.2) = 1 ∨ p.2 ≤ p.1)) ↔
          (g (f p.1) = 1 ∨ p.2 ≤ p.1) := by
        rw [e]
        exact ⟨fun t => t.2.2, fun t => ⟨h.1.symm ▸ rfl, h.2, t⟩⟩
      have i2 : (g (f p.1) = g (f p.2) ∧ g (f p.1) ≠ 0 ∧ (g (f p.1) = 1 ∨ p.1 ≤ p.2)) ↔
          (g (f p.1) = 1 ∨ p.1 ≤ p.2) := ⟨fun t => t.2.2, fun t => ⟨h.1, h.2, t⟩⟩
      simp only [i1, i2, ↓reduceIte]
      by_cases h1 : g (f p.1) = 1
      · simp only [h1, true_or, ↓reduceIte, sub_self, neg_zero]
      · simp only [blk_if_neg h1, h1, false_or]
        by_cases hpp : p.1 = p.2
        · have hs : p.swap = p := Prod.ext hpp.symm hpp
          simp only [hs, hpp, le_refl, ↓reduceIte]
          norm_num
        · have hs : ¬ p.swap = p := fun t => hpp (congrArg Prod.snd t)
          have hs' : ¬ p = p.swap := fun t => hs t.symm
          rcases lt_or_gt_of_ne hpp with hlt | hlt
          · simp only [blk_if_neg hs, blk_if_neg hs', blk_if_neg (not_le.2 hlt), blk_if_pos hlt.le, ↓reduceIte]
            norm_num
          · simp only [blk_if_neg hs, blk_if_neg hs', blk_if_neg (not_le.2 hlt), blk_if_pos hlt.le, ↓reduceIte]
            norm_num
    · have h' : ¬ (g (f p.swap.1) = g (f p.swap.2) ∧ g (f p.swap.1) ≠ 0) := fun t => by
        have := (blk_cond_swap f g p.swap t).1
        rw [Prod.swap_swap] at this
        exact h this
      rw [blk_apply, blk_apply, blk_if_neg h, blk_if_neg h', blk_if_neg (fun t => h ⟨t.1, t.2.1⟩),
        blk_if_neg (fun t => h' ⟨t.1, t.2.1⟩), sub_self, neg_zero]
  have h0 : ∑ p, d p = 0 := by
    have h1 : ∑ p : Fin q × Fin q, d p.swap = ∑ p, d p := Equiv.sum_comp (Equiv.prodComm (Fin q) (Fin q)) d
    rw [Finset.sum_congr rfl fun p _ => hanti p, Finset.sum_neg_distrib] at h1
    linarith
  simp only [hd, Finset.sum_sub_distrib, Finset.sum_boole] at h0
  unfold blockDim Matrix.trace
  simp only [Matrix.diag_apply]
  linarith

theorem blk_color {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (l : ℕ) (h : Fin q → ℝ) (t η : ℝ)
    (hc : ∀ c, |(∑ j ∈ Finset.univ.filter (fun j => f j = c), h j) - t| ≤ η) :
    |(∑ j ∈ Finset.univ.filter (fun j => g (f j) = l), h j) - (Finset.univ.filter fun c => g c = l).card * t| ≤
      (Finset.univ.filter fun c => g c = l).card * η := by
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => g (f j) = l), h j =
      ∑ c ∈ Finset.univ.filter (fun c => g c = l), ∑ j ∈ Finset.univ.filter (fun j => f j = c), h j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter fun c => g c = l)
      (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩) h]
    refine Finset.sum_congr rfl fun c hc' => Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun t => t.2, fun t => ⟨by rw [t]; exact (Finset.mem_filter.1 hc').2, t⟩⟩
  rw [h1, ← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => hc c)

theorem blk_pairs {q : ℕ} (s : Finset (Fin q)) (P : Fin q → Prop) [DecidablePred P] (hs : ∀ i, i ∈ s ↔ P i)
    (h : Fin q × Fin q → ℝ) :
    (∑ j : Fin q × Fin q, if P j.1 ∧ P j.2 then h j else 0) = ∑ x ∈ s, ∑ y ∈ s, h (x, y) := by
  have e : s = Finset.univ.filter P := by
    ext i
    rw [hs, Finset.mem_filter]
    exact ⟨fun t => ⟨Finset.mem_univ _, t⟩, fun t => t.2⟩
  rw [e, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  by_cases hx : P x
  · simp only [hx, true_and, ↓reduceIte]
  · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem blk_split {q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (y : Fin q × Fin q → ℝ) (j : Fin q × Fin q) :
    blk_proj f g y j = ∑ l ∈ (Finset.univ.image g).erase 0,
      if g (f j.1) = l ∧ g (f j.2) = l then (if l = 1 then y j else (y j + y j.swap) / 2) else 0 := by
  unfold blk_proj
  by_cases h : g (f j.1) = g (f j.2) ∧ g (f j.1) ≠ 0
  · rw [blk_if_pos h, Finset.sum_eq_single (g (f j.1))]
    · rw [blk_if_pos (⟨rfl, h.1.symm⟩ : g (f j.1) = g (f j.1) ∧ g (f j.2) = g (f j.1))]
    · intro l _ hl
      exact blk_if_neg fun t => hl t.1.symm
    · intro hn
      exact absurd (Finset.mem_erase.2 ⟨h.2, Finset.mem_image_of_mem g (Finset.mem_univ _)⟩) hn
  · rw [blk_if_neg h]
    refine (Finset.sum_eq_zero fun l hl => blk_if_neg fun t => h ⟨t.1.trans t.2.symm, ?_⟩).symm
    rw [t.1]
    exact (Finset.mem_erase.1 hl).1

theorem blk_near {n q K : ℕ} {η : ℝ} {u : Matrix (Fin q) (Fin q) ℝ} {v : Matrix (Fin n) (Fin q) ℝ}
    {f : Fin q → Fin K} (hF : ColoredFrame η u v f) (hK : 0 < K) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (g : Fin K → ℕ) :
    ∃ κ : ℝ, ∀ a a' : Fin q × Fin n,
      |(∑ j : Fin q × Fin q, u a.1 j.1 * v a.2 j.2 * blk_proj f g (fun k => u a'.1 k.1 * v a'.2 k.2) j) -
        (if a = a' then κ else 0)| ≤ (K : ℝ) * ((2 * K + (K : ℝ) ^ 2) * η) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun l => (Finset.univ.filter fun c => g c = l).card := ⟨_, rfl⟩
  have hmK : ∀ l, (m l : ℝ) ≤ K := fun l => by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin K)) (fun c => g c = l)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [hm]
    exact_mod_cast this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, κ = fun l => (m l : ℝ) / K := ⟨_, rfl⟩
  have hκ0 : ∀ l, 0 ≤ κ l := fun l => by
    rw [hκ]
    positivity
  have hκ1 : ∀ l, κ l ≤ 1 := fun l => by
    simp only [hκ]
    rw [div_le_one hKr]
    exact hmK l
  refine ⟨∑ l ∈ (Finset.univ.image g).erase 0, if l = 1 then κ l ^ 2 else κ l ^ 2 / 2, fun a a' => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 * K + (K : ℝ) ^ 2) * η := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = if a.1 = a'.1 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' = if a.2 = a'.2 then 1 else 0 := ⟨_, rfl⟩
  have hdd : ∀ w : ℝ, (if a = a' then w else 0) = w * (d * d') := fun w => by
    rw [hd, hd']
    by_cases h1 : a.1 = a'.1 <;> by_cases h2 : a.2 = a'.2 <;> simp [Prod.ext_iff, h1, h2]
  have hdabs : |d| ≤ 1 := by
    rw [hd]
    split <;> simp
  have hdabs' : |d'| ≤ 1 := by
    rw [hd']
    split <;> simp
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun l => ∑ j : Fin q × Fin q, u a.1 j.1 * v a.2 j.2 *
      (if g (f j.1) = l ∧ g (f j.2) = l then (if l = 1 then u a'.1 j.1 * v a'.2 j.2
        else (u a'.1 j.1 * v a'.2 j.2 + u a'.1 j.2 * v a'.2 j.1) / 2) else 0) := ⟨_, rfl⟩
  have hsum : (∑ j : Fin q × Fin q, u a.1 j.1 * v a.2 j.2 * blk_proj f g (fun k => u a'.1 k.1 * v a'.2 k.2) j) =
      ∑ l ∈ (Finset.univ.image g).erase 0, T l := by
    simp only [hT, blk_split, Finset.mul_sum, Prod.fst_swap, Prod.snd_swap]
    exact Finset.sum_comm
  have hterm : ∀ l, |T l - (if l = 1 then κ l ^ 2 else κ l ^ 2 / 2) * (d * d')| ≤ E := by
    intro l
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin q), S = Finset.univ.filter fun j => g (f j) = l := ⟨_, rfl⟩
    have hmem : ∀ i, i ∈ S ↔ g (f i) = l := fun i => by
      rw [hS, Finset.mem_filter]
      exact ⟨fun t => t.2, fun t => ⟨Finset.mem_univ _, t⟩⟩
    have hbound : ∀ (h : Fin q → ℝ) (t : ℝ),
        (∀ c, |(∑ j ∈ Finset.univ.filter (fun j => f j = c), h j) - t| ≤ η) →
        |(∑ j ∈ S, h j) - (m l : ℝ) * t| ≤ K * η := by
      intro h t hc
      have h1 := blk_color f g l h t η hc
      rw [← hS] at h1
      simp only [hm] at hmK ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right (hmK l) hη0)
    have hp : |(∑ j ∈ S, u a.1 j * u a'.1 j) - κ l * d| ≤ K * η := by
      have h1 := hbound (fun j => u a.1 j * u a'.1 j) _ (fun c => hF.uu c a.1 a'.1)
      have h2 : (m l : ℝ) * (if a.1 = a'.1 then 1 / (K : ℝ) else 0) = κ l * d := by
        simp only [hκ, hd]
        split <;> ring
      rwa [h2] at h1
    have hq : |(∑ j ∈ S, v a.2 j * v a'.2 j) - κ l * d'| ≤ K * η := by
      have h1 := hbound (fun j => v a.2 j * v a'.2 j) _ (fun c => hF.vv c a.2 a'.2)
      have h2 : (m l : ℝ) * (if a.2 = a'.2 then 1 / (K : ℝ) else 0) = κ l * d' := by
        simp only [hκ, hd']
        split <;> ring
      rwa [h2] at h1
    have hr : ∀ x y, |∑ j ∈ S, u x j * v y j| ≤ K * η := by
      intro x y
      have h1 := hbound (fun j => u x j * v y j) 0 (fun c => by
        rw [sub_zero]
        exact hF.uv c x y)
      rwa [mul_zero, sub_zero] at h1
    have hKη : 0 ≤ (K : ℝ) * η := by positivity
    have hsq : (K : ℝ) * η * (K * η) ≤ (K : ℝ) ^ 2 * η := by
      have : η * η ≤ η := mul_le_of_le_one_right hη0 hη1
      have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg (K : ℝ))
      linarith
    have hpq : |(∑ j ∈ S, u a.1 j * u a'.1 j) * (∑ j ∈ S, v a.2 j * v a'.2 j) - κ l ^ 2 * (d * d')| ≤ E := by
      obtain ⟨e, he⟩ : ∃ e, e = (∑ j ∈ S, u a.1 j * u a'.1 j) - κ l * d := ⟨_, rfl⟩
      obtain ⟨e', he'⟩ : ∃ e', e' = (∑ j ∈ S, v a.2 j * v a'.2 j) - κ l * d' := ⟨_, rfl⟩
      rw [← he] at hp
      rw [← he'] at hq
      have h1 : (∑ j ∈ S, u a.1 j * u a'.1 j) * (∑ j ∈ S, v a.2 j * v a'.2 j) - κ l ^ 2 * (d * d') =
          κ l * d * e' + e * (κ l * d') + e * e' := by
        rw [he, he']
        ring
      have hk : ∀ z : ℝ, |z| ≤ 1 → |κ l * z| ≤ 1 := fun z hz => by
        rw [abs_mul, abs_of_nonneg (hκ0 l)]
        exact mul_le_one_of (hκ1 l) (abs_nonneg _) hz
      have t1 : |κ l * d * e'| ≤ K * η := by
        rw [abs_mul]
        exact (mul_le_mul (hk d hdabs) hq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have t2 : |e * (κ l * d')| ≤ K * η := by
        rw [abs_mul]
        exact (mul_le_mul hp (hk d' hdabs') (abs_nonneg _) hKη).trans_eq (mul_one _)
      have t3 : |e * e'| ≤ (K : ℝ) ^ 2 * η := by
        rw [abs_mul]
        exact (mul_le_mul hp hq (abs_nonneg _) hKη).trans hsq
      rw [h1, hE]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith
    have hT1 : T l = ∑ x ∈ S, ∑ y ∈ S, u a.1 x * v a.2 y *
        (if l = 1 then u a'.1 x * v a'.2 y else (u a'.1 x * v a'.2 y + u a'.1 y * v a'.2 x) / 2) := by
      rw [hT]
      refine Eq.trans ?_ (blk_pairs S (fun i => g (f i) = l) hmem fun j => u a.1 j.1 * v a.2 j.2 *
        (if l = 1 then u a'.1 j.1 * v a'.2 j.2
          else (u a'.1 j.1 * v a'.2 j.2 + u a'.1 j.2 * v a'.2 j.1) / 2))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_ite, mul_zero]
    have hA : ∑ x ∈ S, ∑ y ∈ S, u a.1 x * v a.2 y * (u a'.1 x * v a'.2 y) =
        (∑ j ∈ S, u a.1 j * u a'.1 j) * (∑ j ∈ S, v a.2 j * v a'.2 j) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    by_cases h1 : l = 1
    · have h2 : T l = (∑ j ∈ S, u a.1 j * u a'.1 j) * (∑ j ∈ S, v a.2 j * v a'.2 j) := by
        rw [hT1, ← hA]
        simp only [blk_if_pos h1]
      rw [h2, blk_if_pos h1]
      exact hpq
    · have hB : ∑ x ∈ S, ∑ y ∈ S, u a.1 x * v a.2 y * (u a'.1 y * v a'.2 x) =
          (∑ j ∈ S, u a.1 j * v a'.2 j) * (∑ j ∈ S, u a'.1 j * v a.2 j) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have h2 : T l = ((∑ j ∈ S, u a.1 j * u a'.1 j) * (∑ j ∈ S, v a.2 j * v a'.2 j) +
          (∑ j ∈ S, u a.1 j * v a'.2 j) * (∑ j ∈ S, u a'.1 j * v a.2 j)) / 2 := by
        rw [hT1, ← hA, ← hB]
        simp only [blk_if_neg h1, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hrr : |(∑ j ∈ S, u a.1 j * v a'.2 j) * (∑ j ∈ S, u a'.1 j * v a.2 j)| ≤ E := by
        rw [abs_mul]
        refine ((mul_le_mul (hr _ _) (hr _ _) (abs_nonneg _) hKη).trans hsq).trans ?_
        rw [hE]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hη0
      rw [h2, blk_if_neg h1]
      rw [abs_le] at hpq hrr ⊢
      constructor <;> linarith [hpq.1, hpq.2, hrr.1, hrr.2]
  rw [hsum, hdd, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hE0
  have h1 : ((Finset.univ.image g).erase 0).card ≤ K := by
    refine (Finset.card_erase_le.trans Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast h1

open scoped Classical in
/-- At all but a small fraction of the sets of `k` positions the entries can be prescribed, if `k` is smaller than the
dimension by a fixed proportion of `n ^ 2`. -/
theorem card_not_prescribable_le (K : ℕ) (hK : 0 < K) (c : ℝ) (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ : ℕ, ∀ n : ℕ,
    n₀ ≤ n → ∀ (u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (v : Matrix (Fin n) (Fin (n - 2)) ℝ)
      (f : Fin (n - 2) → Fin K), ColoredFrame ((n : ℝ) ^ (-(2 / 5) : ℝ)) u v f → ∀ (g : Fin K → ℕ) (k : ℕ),
      (k : ℝ) + c * (n : ℝ) ^ 2 ≤ blockDim f g →
      (((Finset.powersetCard k (Finset.univ : Finset (Fin (n - 2) × Fin n))).filter fun S =>
          ¬ Prescribable u v f g S).card : ℝ) ≤
        B * (n : ℝ) ^ (-(22 / 5) : ℝ) * (((n - 2) * n).choose k : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = (K : ℝ) * (2 * K + (K : ℝ) ^ 2) := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by
    rw [hC0]
    positivity
  obtain ⟨B, hB0, hB⟩ := card_not_posDef_le (2 * C0) c hc
  refine ⟨B * (3 : ℝ) ^ (11 / 5 : ℝ), by positivity, 3, fun n hn u v f hF g k hk => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (n : ℝ) ^ (-(2 / 5) : ℝ) := ⟨_, rfl⟩
  rw [← hη] at hF
  have hη0 : 0 ≤ η := by
    rw [hη]
    positivity
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin (n - 2) × Fin n) (Fin (n - 2) × Fin (n - 2)) ℝ,
      C = Matrix.of fun a j => u a.1 j.1 * v a.2 j.2 := ⟨_, rfl⟩
  have hCC : C.transpose * C = 1 := by
    ext j k
    have h1 : (C.transpose * C) j k = (u.transpose * u) j.1 k.1 * (v.transpose * v) j.2 k.2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hC, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h1, hF.u_cols, hF.v_cols]
    by_cases h2 : j.1 = k.1 <;> by_cases h3 : j.2 = k.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h2, h3]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * blk_matrix f g * C.transpose := ⟨_, rfl⟩
  have hQs : Q.IsSymm := by
    change Q.transpose = Q
    rw [hQ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (blk_matrix_symm f g).eq,
      Matrix.mul_assoc]
  have hQi : IsIdempotentElem Q := by
    change Q * Q = Q
    have h1 : C.transpose * (C * blk_matrix f g * C.transpose) = blk_matrix f g * C.transpose := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
    rw [hQ, Matrix.mul_assoc (C * blk_matrix f g), h1, Matrix.mul_assoc C, ← Matrix.mul_assoc (blk_matrix f g),
      blk_matrix_idem, ← Matrix.mul_assoc]
  have hQt : Q.trace = (blockDim f g : ℝ) := by
    rw [hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hCC, Matrix.one_mul, blk_trace]
  have hQr : Q.rank = blockDim f g := by
    have h := SuccessivePivots.rank_eq_trace hQi
    rw [hQt] at h
    exact_mod_cast h
  obtain ⟨κ, hκ⟩ := blk_near hF hK hη0 hη1 g
  have hQe : ∀ a a', |Q a a' - (if a = a' then κ else 0)| ≤ C0 * η := by
    intro a a'
    have h1 : Q a a' = ∑ j : Fin (n - 2) × Fin (n - 2), u a.1 j.1 * v a.2 j.2 *
        blk_proj f g (fun k => u a'.1 k.1 * v a'.2 k.2) j := by
      have h2 : C a' = fun k => u a'.1 k.1 * v a'.2 k.2 := by
        funext k
        rw [hC, Matrix.of_apply]
      rw [← h2, ← blk_mulVec, hQ, Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : C a j = u a.1 j.1 * v a.2 j.2 := by rw [hC, Matrix.of_apply]
      rw [h3]
      rfl
    rw [h1, hC0, mul_assoc]
    exact hκ a a'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card (Fin (n - 2) × Fin n) := ⟨_, rfl⟩
  have hNm : N = (n - 2) * n := by rw [hN, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hNr : (N : ℝ) = ((n : ℝ) - 2) * n := by
    rw [hNm, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hN0 : (0 : ℝ) < N := by
    rw [hNr]
    exact mul_pos (by linarith) hn0
  have hNle : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hNr, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have hNge : (n : ℝ) ^ 2 / 3 ≤ N := by
    have h1 : 0 ≤ ((n : ℝ) - 3) * n := mul_nonneg (by linarith) hn0.le
    rw [hNr]
    linarith
  have hpow : ∀ z : ℝ, ((n : ℝ) ^ 2) ^ z = (n : ℝ) ^ (2 * z) := fun z => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hηN : η ≤ (N : ℝ) ^ (-(1 / 5) : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hN0 hNle (show (-(1 / 5) : ℝ) ≤ 0 by norm_num)
    rw [hpow] at h1
    have h2 : (2 : ℝ) * (-(1 / 5)) = -(2 / 5) := by norm_num
    rwa [h2, ← hη] at h1
  have hmean : |(blockDim f g : ℝ) / N - κ| ≤ C0 * η := by
    have h1 : |(blockDim f g : ℝ) - N * κ| ≤ N * (C0 * η) := by
      have h2 : (blockDim f g : ℝ) - N * κ = ∑ a, (Q a a - κ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul, ← hQt]
        rfl
      have h3 : (N : ℝ) * (C0 * η) = ∑ _a : Fin (n - 2) × Fin n, C0 * η := by
        rw [Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul]
      rw [h2, h3]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      have h4 := hQe a a
      simpa only [↓reduceIte] using h4
    have h5 : (blockDim f g : ℝ) / N - κ = ((blockDim f g : ℝ) - N * κ) / N := by
      rw [sub_div, mul_div_cancel_left₀ _ hN0.ne']
    rw [h5, abs_div, abs_of_pos hN0, div_le_iff₀ hN0, mul_comm (C0 * η)]
    exact h1
  have hent : ∀ a a', |Q a a' - (if a = a' then (blockDim f g : ℝ) / (Fintype.card (Fin (n - 2) × Fin n) : ℝ)
      else 0)| ≤ 2 * C0 * (Fintype.card (Fin (n - 2) × Fin n) : ℝ) ^ (-(1 / 5) : ℝ) := by
    intro a a'
    rw [← hN]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hηN (by positivity))
    have h1 := hQe a a'
    by_cases h : a = a'
    · rw [blk_if_pos h] at h1 ⊢
      rw [abs_le] at h1 hmean ⊢
      constructor <;> linarith [h1.1, h1.2, hmean.1, hmean.2]
    · rw [blk_if_neg h] at h1 ⊢
      refine h1.trans ?_
      have : 0 ≤ C0 * η := mul_nonneg hC00 hη0
      linarith
  have hgap : c * (Fintype.card (Fin (n - 2) × Fin n) : ℝ) ≤ (blockDim f g : ℝ) - k := by
    rw [← hN]
    have h1 := mul_le_mul_of_nonneg_left hNle hc.le
    linarith
  have hbad := hB (Fin (n - 2) × Fin n) (blockDim f g) k Q hQs hQi hQr hent hgap
  have hgood : ∀ S : Finset (Fin (n - 2) × Fin n),
      (Q.submatrix (Subtype.val : S → Fin (n - 2) × Fin n) Subtype.val).PosDef → Prescribable u v f g S := by
    intro S hS y
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
    obtain ⟨x, hx⟩ : ∃ x : S → ℝ, (Q.submatrix (Subtype.val : S → Fin (n - 2) × Fin n) Subtype.val).mulVec x =
        fun a => y a.1 := by
      refine ⟨(Q.submatrix (Subtype.val : S → Fin (n - 2) × Fin n) Subtype.val)⁻¹.mulVec fun a => y a.1, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    obtain ⟨z, hz⟩ : ∃ z : Fin (n - 2) × Fin n → ℝ, z = fun a => if h : a ∈ S then x ⟨a, h⟩ else 0 := ⟨_, rfl⟩
    have hQz : ∀ a ∈ S, Q.mulVec z a = y a := by
      intro a ha
      have h1 : Q.mulVec z a =
          (Q.submatrix (Subtype.val : S → Fin (n - 2) × Fin n) Subtype.val).mulVec x ⟨a, ha⟩ := by
        change ∑ b, Q a b * z b = ∑ b : S, Q a b.1 * x b
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => by simp only [hz, hb, ↓reduceDIte, mul_zero]),
          ← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun b _ => by simp only [hz, b.2, ↓reduceDIte, Subtype.coe_eta]
      rw [h1, hx]
    obtain ⟨w, hw⟩ : ∃ w, w = C.transpose.mulVec z := ⟨_, rfl⟩
    refine ⟨Matrix.of fun j j' => blk_proj f g w (j, j'), ⟨fun j j' h => ?_, fun j j' h => ?_⟩, fun a ha => ?_⟩
    · rw [Matrix.of_apply] at h
      by_contra h'
      exact h (blk_if_neg h')
    · simp only [Matrix.of_apply, blk_proj]
      by_cases h1 : g (f j) = g (f j') ∧ g (f j) ≠ 0
      · have h2 : g (f j') = g (f j) ∧ g (f j') ≠ 0 := ⟨h1.1.symm, h1.1 ▸ h1.2⟩
        have h3 : ¬ g (f j') = 1 := by rwa [← h1.1]
        rw [blk_if_pos h1, blk_if_pos h2, blk_if_neg h, blk_if_neg h3, Prod.swap_prod_mk, Prod.swap_prod_mk, add_comm]
      · have h2 : ¬ (g (f j') = g (f j) ∧ g (f j') ≠ 0) := fun t => h1 ⟨t.1.symm, t.1 ▸ t.2⟩
        rw [blk_if_neg h1, blk_if_neg h2]
    · have h1 : (u * (Matrix.of fun j j' => blk_proj f g w (j, j')) * v.transpose) a.1 a.2 =
          C.mulVec (blk_proj f g w) a := by
        change _ = ∑ j, C a j * blk_proj f g w j
        rw [Fintype.sum_prod_type]
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul, hC]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [h1, ← blk_mulVec, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hQ]
      exact hQz a ha
  have hsub : (((Finset.powersetCard k (Finset.univ : Finset (Fin (n - 2) × Fin n))).filter fun S =>
          ¬ Prescribable u v f g S).card : ℝ) ≤
      (((Finset.powersetCard k (Finset.univ : Finset (Fin (n - 2) × Fin n))).filter fun S =>
          ¬ (Q.submatrix (Subtype.val : S → Fin (n - 2) × Fin n) Subtype.val).PosDef).card : ℝ) := by
    refine Nat.cast_le.2 (Finset.card_le_card fun S hS => ?_)
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1, fun h => hS.2 (hgood S h)⟩
  refine hsub.trans (hbad.trans ?_)
  rw [← hN, ← hNm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have h1 := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < (n : ℝ) ^ 2 / 3 by positivity) hNge
    (show (-(11 / 5) : ℝ) ≤ 0 by norm_num)
  refine h1.trans_eq ?_
  have h2 : (2 : ℝ) * (-(11 / 5)) = -(22 / 5) := by norm_num
  rw [Real.div_rpow (by positivity) (by norm_num), hpow, h2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    div_inv_eq_mul, mul_comm]

end OrthogonalCompletion

end
