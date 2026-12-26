module

public import OrthogonalCompletion.GoodDet

/-!
# Rotations of two rows

The facts about rotating two rows of an orthogonal matrix that are used to rule out good alternatives.
-/

@[expose] public section

namespace OrthogonalCompletion

open MeasureTheory

/-- The matrix `Z` with rows `i` and `j` replaced by `c Z_i - s Z_j` and `s Z_i + c Z_j`. -/
def rot_act {n : ℕ} (i j : Fin n) (c s : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => if a = i then c * Z i b - s * Z j b else if a = j then s * Z i b + c * Z j b else Z a b

theorem rot_act_i {n : ℕ} (i j : Fin n) (c s : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) :
    rot_act i j c s Z i b = c * Z i b - s * Z j b := by
  simp [rot_act]

theorem rot_act_j {n : ℕ} {i j : Fin n} (hij : j ≠ i) (c s : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) :
    rot_act i j c s Z j b = s * Z i b + c * Z j b := by
  simp [rot_act, hij]

theorem rot_act_other {n : ℕ} {i j a : Fin n} (hai : a ≠ i) (haj : a ≠ j) (c s : ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) : rot_act i j c s Z a b = Z a b := by
  simp [rot_act, hai, haj]

theorem rot_sum_split {n : ℕ} {i j : Fin n} (hij : j ≠ i) (g : Fin n → ℝ) :
    ∑ h, g h = g i + g j + ∑ h ∈ (Finset.univ.erase i).erase j, g h := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) g (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩), add_assoc]

theorem rot_act_mul {n : ℕ} (i j : Fin n) (c s : ℝ) (Z M : Matrix (Fin n) (Fin n) ℝ) :
    rot_act i j c s Z * M = rot_act i j c s (Z * M) := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · subst hai
    simp only [rot_act_i, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  · by_cases haj : a = j
    · subst haj
      simp only [rot_act_j hai, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    · simp only [rot_act_other hai haj, Matrix.mul_apply]

theorem rot_act_eq_mul {n : ℕ} (i j : Fin n) (c s : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    rot_act i j c s 1 * Z = rot_act i j c s Z := by
  rw [rot_act_mul, Matrix.one_mul]

theorem rot_act_gram {n : ℕ} {i j : Fin n} (hij : j ≠ i) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    (rot_act i j c s Z).transpose * rot_act i j c s Z = Z.transpose * Z := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [rot_sum_split hij (fun h => rot_act i j c s Z h a * rot_act i j c s Z h b),
    rot_sum_split hij (fun h => Z h a * Z h b)]
  have hrest : ∑ h ∈ (Finset.univ.erase i).erase j, rot_act i j c s Z h a * rot_act i j c s Z h b =
      ∑ h ∈ (Finset.univ.erase i).erase j, Z h a * Z h b := by
    refine Finset.sum_congr rfl fun h hh => ?_
    have hj : h ≠ j := (Finset.mem_erase.1 hh).1
    have hi : h ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hh).2).1
    rw [rot_act_other hi hj, rot_act_other hi hj]
  rw [hrest, rot_act_i, rot_act_i, rot_act_j hij, rot_act_j hij]
  linear_combination (Z i a * Z i b + Z j a * Z j b) * hcs

theorem rot_act_mem {n : ℕ} {i j : Fin n} (hij : j ≠ i) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot_act i j c s 1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', rot_act_gram hij hcs, Matrix.transpose_one, Matrix.one_mul]

/-- The rotation by the angle `t` in the rows `i` and `j`, as an element of the orthogonal group. -/
noncomputable def rot_R {n : ℕ} {i j : Fin n} (hij : j ≠ i) (t : ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨rot_act i j (Real.cos t) (Real.sin t) 1, rot_act_mem hij (Real.cos_sq_add_sin_sq t)⟩

theorem rot_R_mul {n : ℕ} {i j : Fin n} (hij : j ≠ i) (t : ℝ) (X : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((rot_R hij t * X : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      rot_act i j (Real.cos t) (Real.sin t) (X : Matrix (Fin n) (Fin n) ℝ) :=
  rot_act_eq_mul i j (Real.cos t) (Real.sin t) (X : Matrix (Fin n) (Fin n) ℝ)

theorem rot_continuous_R {n : ℕ} {i j : Fin n} (hij : j ≠ i) : Continuous (rot_R hij) := by
  refine Continuous.subtype_mk (continuous_matrix fun a b => ?_) _
  by_cases hai : a = i
  · subst hai
    simp only [rot_act_i]
    fun_prop
  · by_cases haj : a = j
    · subst haj
      simp only [rot_act_j hai]
      fun_prop
    · simp only [rot_act_other hai haj]
      exact continuous_const

theorem rot_rows_orthonormal {p n : ℕ} (e : Fin p → Fin n) (he : Function.Injective e)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y * Y.transpose = 1) :
    Y.submatrix e id * (Y.submatrix e id).transpose = 1 := by
  ext r s
  have h : (Y * Y.transpose) (e r) (e s) = (1 : Matrix (Fin n) (Fin n) ℝ) (e r) (e s) := by rw [hY]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) (e r) (e s) = (1 : Matrix (Fin p) (Fin p) ℝ) r s := by
    simp only [Matrix.one_apply, he.eq_iff]
  exact h.trans h1

theorem rot_gram_two {n : ℕ} {i j : Fin n} (hij : j ≠ i) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ) {p : ℕ} (e : Fin p ↪ Fin n)
    (he : Finset.map e Finset.univ = (Finset.univ.erase i).erase j) (a b : Fin n) :
    Y i a * Y i b + Y j a * Y j b =
      (1 - (Y.submatrix e id).transpose * Y.submatrix e id : Matrix (Fin n) (Fin n) ℝ) a b := by
  have h : (Y.transpose * Y) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hY]
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [rot_sum_split hij (fun h => Y h a * Y h b), ← he, Finset.sum_map] at h
  rw [Matrix.sub_apply, ← h, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  ring

theorem rot_countable_of_isolated {α : Type*} [MetricSpace α] [TopologicalSpace.SeparableSpace α] (s : Set α)
    (h : ∀ x ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ s, dist y x < ρ → y = x) : s.Countable := by
  have h' : ∀ x : α, ∃ ρ : ℝ, 0 < ρ ∧ (x ∈ s → ∀ y ∈ s, dist y x < ρ → y = x) := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨ρ, hρ, hh⟩ := h x hx
      exact ⟨ρ, hρ, fun _ => hh⟩
    · exact ⟨1, one_pos, fun hx' => absurd hx' hx⟩
  choose ρ hρ hsep using h'
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => Metric.ball x (ρ x / 2)) ?_
    (fun _ _ => Metric.isOpen_ball) (fun x _ => ⟨x, Metric.mem_ball_self (half_pos (hρ x))⟩)
  intro x hx y hy hxy
  change Disjoint (Metric.ball x (ρ x / 2)) (Metric.ball y (ρ y / 2))
  rw [Set.disjoint_left]
  intro z hzx hzy
  apply hxy
  rw [Metric.mem_ball] at hzx hzy
  have htri : dist x y ≤ dist z x + dist z y := dist_triangle_left x y z
  rcases le_total (ρ x) (ρ y) with hle | hle
  · exact hsep y hy x hx (by linarith)
  · have hlt : dist y x < ρ x := by
      rw [dist_comm]
      linarith
    exact (hsep x hx y hy hlt).symm

/-- The matrices with orthonormal rows that agree with given values on the revealed positions and are locally
determined by them form a countable set. -/
theorem rot_countable_locallyDetermined {p n : ℕ} (Ω : Finset (Fin p × Fin n)) (V : Fin p → Fin n → ℝ) :
    {A : Fin p → Fin n → ℝ | Matrix.of A * (Matrix.of A).transpose = 1 ∧ (∀ a ∈ Ω, A a.1 a.2 = V a.1 a.2) ∧
      LocallyDetermined Ω (Matrix.of A)}.Countable := by
  refine rot_countable_of_isolated _ fun A hA => ?_
  obtain ⟨_, hAV, ρ, hρ, hloc⟩ := hA
  refine ⟨ρ, hρ, fun B hB hdist => ?_⟩
  refine hloc (Matrix.of B) hB.1 (fun a ha => (hB.2.1 a ha).trans (hAV a ha).symm) fun r s => ?_
  change |B r s - A r s| < ρ
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt ((dist_le_pi_dist (B r) (A r) s).trans (dist_le_pi_dist B A r)) hdist

theorem rot_countable_sinusoid (w₁ w₂ : ℝ) :
    {t : ℝ | (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧ Real.sin t * w₁ + Real.cos t * w₂ = 0}.Countable := by
  rcases Set.eq_empty_or_nonempty
    {t : ℝ | (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧ Real.sin t * w₁ + Real.cos t * w₂ = 0} with h | ⟨t₀, hw, h₀⟩
  · rw [h]
    exact Set.countable_empty
  · refine (Set.countable_range fun m : ℤ => t₀ + (m : ℝ) * Real.pi).mono fun t ht => ?_
    have h := ht.2
    have hsin : Real.sin (t - t₀) = 0 := by
      have h1 : Real.sin (t - t₀) * w₁ = 0 := by
        rw [Real.sin_sub]
        linear_combination Real.cos t₀ * h - Real.cos t * h₀
      have h2 : Real.sin (t - t₀) * w₂ = 0 := by
        rw [Real.sin_sub]
        linear_combination Real.sin t * h₀ - Real.sin t₀ * h
      rcases hw with hw | hw
      · exact (mul_eq_zero.1 h1).resolve_right hw
      · exact (mul_eq_zero.1 h2).resolve_right hw
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
    refine ⟨m, ?_⟩
    change t₀ + (m : ℝ) * Real.pi = t
    rw [hm]
    ring

theorem rot_solve {y₁ y₂ u₁ u₂ q α β : ℝ} (hq : u₁ ^ 2 + u₂ ^ 2 = q) (hα : y₁ * u₁ + y₂ * u₂ = α)
    (hβ : y₂ * u₁ - y₁ * u₂ = β) : q * y₁ = α * u₁ - β * u₂ ∧ q * y₂ = α * u₂ + β * u₁ := by
  subst hα hβ
  constructor
  · linear_combination (-y₁) * hq
  · linear_combination (-y₂) * hq

/-- The two entries of the alternative in column `l` determine a sinusoid that vanishes at the angle `t`. -/
theorem rot_angle {t c₁ c₂ d₁ d₂ y₁ y₂ z α γ D : ℝ} (hq : 0 < c₁ ^ 2 + c₂ ^ 2)
    (hα : y₁ * (Real.cos t * c₁ - Real.sin t * c₂) + y₂ * (Real.sin t * c₁ + Real.cos t * c₂) = α)
    (hγ : y₁ ^ 2 + y₂ ^ 2 = γ) (hD : D = γ * (c₁ ^ 2 + c₂ ^ 2) - α ^ 2)
    (hy₂ : y₂ = Real.sin t * d₁ + Real.cos t * d₂) (hz : z = Real.cos t * d₁ - Real.sin t * d₂)
    (hne : y₁ ≠ z) :
    ∃ β : ℝ, (β = √D ∨ β = -√D) ∧
      (α * c₁ - β * c₂ - (c₁ ^ 2 + c₂ ^ 2) * d₁ ≠ 0 ∨ α * c₂ + β * c₁ - (c₁ ^ 2 + c₂ ^ 2) * d₂ ≠ 0) ∧
      Real.sin t * (α * c₁ - β * c₂ - (c₁ ^ 2 + c₂ ^ 2) * d₁) +
        Real.cos t * (α * c₂ + β * c₁ - (c₁ ^ 2 + c₂ ^ 2) * d₂) = 0 := by
  have hu : (Real.cos t * c₁ - Real.sin t * c₂) ^ 2 + (Real.sin t * c₁ + Real.cos t * c₂) ^ 2 =
      c₁ ^ 2 + c₂ ^ 2 := by
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * Real.sin_sq_add_cos_sq t
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, y₂ * (Real.cos t * c₁ - Real.sin t * c₂) -
      y₁ * (Real.sin t * c₁ + Real.cos t * c₂) = β := ⟨_, rfl⟩
  have hβD : β ^ 2 = D := by
    rw [hD, ← hβ, ← hα, ← hγ, ← hu]
    ring
  have hD0 : 0 ≤ D := hβD ▸ sq_nonneg β
  obtain ⟨h1, h2⟩ := rot_solve hu hα hβ
  refine ⟨β, ?_, ?_, ?_⟩
  · exact sq_eq_sq_iff_eq_or_eq_neg.1 (hβD.trans (Real.sq_sqrt hD0).symm)
  · by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hw1, hw2⟩ := hcon
    apply hne
    refine mul_left_cancel₀ hq.ne' ?_
    rw [hz]
    linear_combination h1 + Real.cos t * hw1 - Real.sin t * hw2
  · linear_combination (-1 : ℝ) * h2 + (c₁ ^ 2 + c₂ ^ 2) * hy₂

/-- The angles at which the rotated matrix has a good alternative that differs at `(i, l)` form a countable
set. -/
theorem rot_countable_angles {n : ℕ} (Ω : Finset (Fin n × Fin n)) {i j k l : Fin n} (hij : j ≠ i)
    (hjl : (j, l) ∈ Ω) (hik : (i, k) ∈ Ω) (hjk : (j, k) ∈ Ω) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X i k ≠ 0) :
    {t : ℝ | ∃ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ a ∈ Ω, Y a.1 a.2 = rot_act i j (Real.cos t) (Real.sin t) X a.1 a.2) ∧ Good Ω Y ∧
      Y i l ≠ rot_act i j (Real.cos t) (Real.sin t) X i l}.Countable := by
  have hcard : ((Finset.univ.erase i).erase j).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ : ∃ e : Fin (n - 2) ↪o Fin n, e = ((Finset.univ.erase i).erase j).orderEmbOfFin hcard :=
    ⟨_, rfl⟩
  have hmap : Finset.map e.toEmbedding Finset.univ = (Finset.univ.erase i).erase j := by
    rw [he]
    exact Finset.map_orderEmbOfFin_univ _ hcard
  have hmem : ∀ r, e r ≠ i ∧ e r ≠ j := by
    intro r
    have h : e r ∈ (Finset.univ.erase i).erase j := by
      rw [he]
      exact Finset.orderEmbOfFin_mem _ hcard r
    exact ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1, (Finset.mem_erase.1 h).1⟩
  have hq : 0 < X i k ^ 2 + X j k ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hX) (sq_nonneg _)
  have h𝒜 := rot_countable_locallyDetermined (rowMask e Ω) fun r b => X (e r) b
  let M : (Fin (n - 2) → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun A => 1 - (Matrix.of A).transpose * Matrix.of A
  let D : (Fin (n - 2) → Fin n → ℝ) → ℝ := fun A => M A l l * (X i k ^ 2 + X j k ^ 2) - M A k l ^ 2
  let Z : (Fin (n - 2) → Fin n → ℝ) → ℝ → Set ℝ := fun A β =>
    {t : ℝ | (M A k l * X i k - β * X j k - (X i k ^ 2 + X j k ^ 2) * X i l ≠ 0 ∨
        M A k l * X j k + β * X i k - (X i k ^ 2 + X j k ^ 2) * X j l ≠ 0) ∧
      Real.sin t * (M A k l * X i k - β * X j k - (X i k ^ 2 + X j k ^ 2) * X i l) +
        Real.cos t * (M A k l * X j k + β * X i k - (X i k ^ 2 + X j k ^ 2) * X j l) = 0}
  have hZ : ∀ A β, (Z A β).Countable := fun A β => rot_countable_sinusoid _ _
  have hbig := h𝒜.biUnion fun A _ => (hZ A (√(D A))).union (hZ A (-√(D A)))
  refine hbig.mono fun t ht => ?_
  obtain ⟨Y, hY, hΩ, hgood, hne⟩ := ht
  have hYY : Y * Y.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hY
  have hA : Y.submatrix e id * (Y.submatrix e id).transpose = 1 := rot_rows_orthonormal e e.injective hYY
  have hloc : LocallyDetermined (rowMask e Ω) (Y.submatrix e id) :=
    locallyDetermined_of_posDef hA (rowMask e Ω) (hgood.2 e)
  have hagree : ∀ a ∈ rowMask e Ω, Y (e a.1) a.2 = X (e a.1) a.2 := by
    intro a ha
    have h : (e a.1, a.2) ∈ Ω := (Finset.mem_filter.1 ha).2
    rw [hΩ _ h]
    exact rot_act_other (hmem a.1).1 (hmem a.1).2 _ _ _ _
  refine Set.mem_biUnion (x := fun r b => Y (e r) b) ⟨hA, hagree, hloc⟩ ?_
  have hik' := hΩ _ hik
  have hjk' := hΩ _ hjk
  have hjl' := hΩ _ hjl
  simp only [rot_act_i, rot_act_j hij] at hik' hjk' hjl'
  rw [rot_act_i] at hne
  have hkl : Y i k * Y i l + Y j k * Y j l = M (fun r b => Y (e r) b) k l :=
    rot_gram_two hij hY e.toEmbedding hmap k l
  have hll : Y i l * Y i l + Y j l * Y j l = M (fun r b => Y (e r) b) l l :=
    rot_gram_two hij hY e.toEmbedding hmap l l
  rw [hik', hjk'] at hkl
  obtain ⟨β, hβ, hw⟩ := rot_angle (t := t) (c₁ := X i k) (c₂ := X j k) (d₁ := X i l) (d₂ := X j l)
    (y₁ := Y i l) (y₂ := Y j l) (α := M (fun r b => Y (e r) b) k l) (γ := M (fun r b => Y (e r) b) l l)
    (D := D fun r b => Y (e r) b) hq (by rw [← hkl]; ring) (by rw [← hll]; ring) rfl hjl' rfl hne
  rcases hβ with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

end OrthogonalCompletion

end
