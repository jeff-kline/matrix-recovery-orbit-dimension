module

public import OrthogonalCompletion.RowWitness

/-!
# A pair of orthogonal matrices with many normal vectors

The coefficient matrices of an assignment are placed at the positions given by the assignment. There are orthogonal
matrices `U` and `V` for which the normal vectors of `RowWitness.lean` are, up to a nonzero factor, the matrices
`u τ vᵀ`.
-/

@[expose] public section

namespace OrthogonalCompletion

open Matrix

/-- The matrix that moves the columns with used colors to the positions given by `ι`. -/
noncomputable def rigE {n q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (ι : Fin q → Fin n) :
    Matrix (Fin n) (Fin q) ℝ := Matrix.of fun k x => if g (f x) ≠ 0 ∧ k = ι x then 1 else 0

theorem rig_mul_E {n q K m : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (ι : Fin q → Fin n)
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (x : Fin q) :
    (A * rigE f g ι) r x = if g (f x) ≠ 0 then A r (ι x) else 0 := by
  have h : ∀ k, A r k * rigE f g ι k x = if k = ι x then (if g (f x) ≠ 0 then A r k else 0) else 0 := by
    intro k
    change A r k * (if g (f x) ≠ 0 ∧ k = ι x then 1 else 0) = _
    split_ifs <;> first | ring1 | tauto
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq' Finset.univ (ι x)]
  simp only [Finset.mem_univ, ite_true]

theorem rigE_diag {n q K : ℕ} (s : Fin n → ℝ) (f : Fin q → Fin K) (g : Fin K → ℕ) (ι : Fin q → Fin n) :
    Matrix.diagonal s * rigE f g ι = rigE f g ι * Matrix.diagonal fun x => s (ι x) := by
  ext k x
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change s k * (if g (f x) ≠ 0 ∧ k = ι x then 1 else 0) = (if g (f x) ≠ 0 ∧ k = ι x then 1 else 0) * s (ι x)
  split_ifs with h
  · rw [h.2]
    ring1
  · ring1

/-- The matrix `τ`, moved to the positions given by the assignment, satisfies the conditions for normal vectors. -/
theorem rig_symm {n q K : ℕ} {s : Fin n → ℝ} {f : Fin q → Fin K} {g : Fin K → ℕ} {ι : Fin q → Fin n}
    {r₁ r₂ : ℕ → Fin n} (hA : Assignment s f g ι r₁ r₂) {τ : Matrix (Fin q) (Fin q) ℝ} (hτ : Admissible f g τ) :
    (rigE f g ι * τ * (rigE f g ι).transpose * Matrix.diagonal s).transpose =
        rigE f g ι * τ * (rigE f g ι).transpose * Matrix.diagonal s ∧
      (Matrix.diagonal s * (rigE f g ι * τ * (rigE f g ι).transpose)).transpose =
        Matrix.diagonal s * (rigE f g ι * τ * (rigE f g ι).transpose) := by
  have key : ∀ x x', τ x x' = τ x' x ∧ s (ι x) = s (ι x') ∨ τ x x' = 0 ∧ τ x' x = 0 ∨
      s (ι x) = 0 ∧ s (ι x') = 0 := by
    intro x x'
    by_cases hz : τ x x' = 0 ∧ τ x' x = 0
    · exact Or.inr (Or.inl hz)
    have hl : g (f x) = g (f x') ∧ g (f x) ≠ 0 := by
      by_cases h : τ x x' = 0
      · have h' := hτ.1 x' x fun h' => hz ⟨h, h'⟩
        exact ⟨h'.1.symm, h'.1 ▸ h'.2⟩
      · exact hτ.1 x x' h
    have hl' : g (f x') ≠ 0 := hl.1 ▸ hl.2
    by_cases h1 : g (f x) = 1
    · exact Or.inr (Or.inr ⟨hA.special x h1, hA.special x' (hl.1.symm.trans h1)⟩)
    · exact Or.inl ⟨hτ.2 x x' h1, (hA.value x x' hl.2 hl').2 hl.1⟩
  have h1 : (τ * Matrix.diagonal fun x => s (ι x)).transpose = τ * Matrix.diagonal fun x => s (ι x) := by
    ext x x'
    rw [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
    rcases key x x' with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h', zero_mul, zero_mul]
    · rw [h, h', mul_zero, mul_zero]
  have h2 : ((Matrix.diagonal fun x => s (ι x)) * τ).transpose = (Matrix.diagonal fun x => s (ι x)) * τ := by
    ext x x'
    rw [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
    rcases key x x' with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h', mul_zero, mul_zero]
    · rw [h, h', zero_mul, zero_mul]
  have hE := rigE_diag s f g ι
  have hE' : (rigE f g ι).transpose * Matrix.diagonal s =
      (Matrix.diagonal fun x => s (ι x)) * (rigE f g ι).transpose := by
    have h := congrArg Matrix.transpose hE
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.diagonal_transpose] at h
  generalize rigE f g ι = E at hE hE' ⊢
  generalize (Matrix.diagonal fun x => s (ι x)) = Σ' at h1 h2 hE hE'
  have e1 : E * τ * E.transpose * Matrix.diagonal s = E * (τ * Σ') * E.transpose := by
    rw [Matrix.mul_assoc (E * τ), hE']
    simp only [Matrix.mul_assoc]
  have e2 : Matrix.diagonal s * (E * τ * E.transpose) = E * (Σ' * τ) * E.transpose := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [e1, Matrix.transpose_mul, Matrix.transpose_mul, h1, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  · rw [e2, Matrix.transpose_mul, Matrix.transpose_mul, h2, Matrix.transpose_transpose, ← Matrix.mul_assoc]

theorem rig_family {n : ℕ} {β : Type} [DecidableEq β] (c : β → Fin n → ℝ) (x y : Fin n → ℝ)
    (hc : ∀ a b, c a ⬝ᵥ c b = if a = b then 1 else 0) (hcx : ∀ a, c a ⬝ᵥ x = 0) (hcy : ∀ a, c a ⬝ᵥ y = 0)
    (hxx : x ⬝ᵥ x = 1) (hxy : x ⬝ᵥ y = 0) (hyy : y ⬝ᵥ y = 1) (a b : β ⊕ (Unit ⊕ Unit)) :
    Sum.elim c (Sum.elim (fun _ => x) fun _ => y) a ⬝ᵥ Sum.elim c (Sum.elim (fun _ => x) fun _ => y) b =
      if a = b then 1 else 0 := by
  have hxc : ∀ a, x ⬝ᵥ c a = 0 := fun a => (dotProduct_comm _ _).trans (hcx a)
  have hyc : ∀ a, y ⬝ᵥ c a = 0 := fun a => (dotProduct_comm _ _).trans (hcy a)
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  rcases a with a | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases b with b | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    simp [hc, hcx, hcy, hxc, hyc, hxx, hxy, hyx, hyy]

/-- There is an orthogonal matrix with two prescribed rows and prescribed columns, if these fit together. -/
theorem rig_frame {n : ℕ} {β : Type} [Fintype β] [DecidableEq β] (c c' : β → Fin n → ℝ) (x y x' y' : Fin n → ℝ)
    (hc : ∀ a b, c a ⬝ᵥ c b = if a = b then 1 else 0) (hcx : ∀ a, c a ⬝ᵥ x = 0) (hcy : ∀ a, c a ⬝ᵥ y = 0)
    (hxx : x ⬝ᵥ x = 1) (hxy : x ⬝ᵥ y = 0) (hyy : y ⬝ᵥ y = 1)
    (hc' : ∀ a b, c' a ⬝ᵥ c' b = if a = b then 1 else 0) (hcx' : ∀ a, c' a ⬝ᵥ x' = 0) (hcy' : ∀ a, c' a ⬝ᵥ y' = 0)
    (hxx' : x' ⬝ᵥ x' = 1) (hxy' : x' ⬝ᵥ y' = 0) (hyy' : y' ⬝ᵥ y' = 1) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ, (∀ a, (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ c a = c' a) ∧
      (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x' ∧ (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y = y' := by
  obtain ⟨U, hU⟩ := wit_exists_orthogonal _ _ (rig_family c x y hc hcx hcy hxx hxy hyy)
    (rig_family c' x' y' hc' hcx' hcy' hxx' hxy' hyy')
  exact ⟨U, fun a => hU (Sum.inl a), hU (Sum.inr (Sum.inl ())), hU (Sum.inr (Sum.inr ()))⟩

theorem rig_row {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) {i : Fin n} {x : Fin n → ℝ}
    (h : (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = Pi.single i 1) : (U : Matrix (Fin n) (Fin n) ℝ) i = x := by
  have h1 : (U : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_single_one] at h1
  exact h1

/-- The vector with entry `p a` at `e a` and zeros elsewhere. -/
noncomputable def rigLift {n q : ℕ} (e : Fin q → Fin n) (p : Fin q → ℝ) (r : Fin n) : ℝ :=
  ∑ a, if e a = r then p a else 0

theorem rigLift_apply {n q : ℕ} {e : Fin q → Fin n} (he : Function.Injective e) (p : Fin q → ℝ) (a : Fin q) :
    rigLift e p (e a) = p a := by
  unfold rigLift
  rw [Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h]
  · simp only [ite_true]
  · have h : e b ≠ e a := fun h => hb (he h)
    simp only [h, ite_false]

theorem rigLift_zero {n q : ℕ} {e : Fin q → Fin n} (p : Fin q → ℝ) {r : Fin n} (hr : ∀ a, e a ≠ r) :
    rigLift e p r = 0 :=
  Finset.sum_eq_zero fun a _ => by simp only [hr a, ite_false]

theorem rigLift_dot {n q : ℕ} {e : Fin q → Fin n} (he : Function.Injective e) (p p' : Fin q → ℝ) :
    rigLift e p ⬝ᵥ rigLift e p' = p ⬝ᵥ p' := by
  refine (Fintype.sum_of_injective e he (fun a => p a * p' a) (fun r => rigLift e p r * rigLift e p' r)
    (fun r hr => ?_) fun a => ?_).symm
  · change rigLift e p r * rigLift e p' r = 0
    rw [rigLift_zero p fun a h => hr ⟨a, h⟩, zero_mul]
  · change p a * p' a = rigLift e p (e a) * rigLift e p' (e a)
    rw [rigLift_apply he, rigLift_apply he]

/-- The set of the reserved positions. -/
noncomputable def rigR {n q K : ℕ} (f : Fin q → Fin K) (g : Fin K → ℕ) (r : ℕ → Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun x => g (f x) ≠ 0).image fun x => r (g (f x))

theorem mem_rigR {n q K : ℕ} {f : Fin q → Fin K} {g : Fin K → ℕ} {r : ℕ → Fin n} {k : Fin n} :
    k ∈ rigR f g r ↔ ∃ x, g (f x) ≠ 0 ∧ r (g (f x)) = k := by
  unfold rigR
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem rig_Q_self {n q K : ℕ} {s : Fin n → ℝ} {f : Fin q → Fin K} {g : Fin K → ℕ} {ι : Fin q → Fin n}
    {r : ℕ → Fin n} (hr : ∀ x, g (f x) ≠ 0 → s (r (g (f x))) = s (ι x))
    (hv : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → (s (ι x) = s (ι y) ↔ g (f x) = g (f y)))
    {x : Fin q} (hx : g (f x) ≠ 0) :
    witQ s (witVec (rigR f g r)) (witVec (rigR f g r)) (ι x) =
      (√((rigR f g r).card : ℝ))⁻¹ * (√((rigR f g r).card : ℝ))⁻¹ := by
  unfold witQ
  rw [Finset.sum_eq_single (r (g (f x))) (fun m _ hm => ?_) fun h => absurd (Finset.mem_univ _) h]
  · have h : r (g (f x)) ∈ rigR f g r := mem_rigR.2 ⟨x, hx, rfl⟩
    unfold witVec
    simp only [hr x hx, h, ite_true]
  · by_cases h : s m = s (ι x)
    · have hmR : m ∉ rigR f g r := by
        intro hmR
        obtain ⟨y, hy, rfl⟩ := mem_rigR.1 hmR
        rw [hr y hy, hv y x hy hx] at h
        exact hm (congrArg r h)
      rw [witVec_of_notMem hmR, mul_zero, ite_self]
    · simp only [h, ite_false]

/-- There are orthogonal matrices for which the normal vectors with coefficients `τ` are multiples of `u τ vᵀ`. -/
theorem rig_witness {n K : ℕ} (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) {η : ℝ}
    {u : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {v : Matrix (Fin n) (Fin (n - 2)) ℝ} {f : Fin (n - 2) → Fin K}
    (hF : ColoredFrame η u v f) {g : Fin K → ℕ} {ι : Fin (n - 2) → Fin n} {r₁ r₂ : ℕ → Fin n}
    (hA : Assignment s f g ι r₁ r₂) (e : Fin (n - 2) ↪o Fin n) (hi : ∀ a, e a ≠ i) (hj : ∀ a, e a ≠ j)
    (hne : ∃ x, g (f x) ≠ 0) :
    ∃ U V : Matrix.orthogonalGroup (Fin n) ℝ, ∃ γ : ℝ, γ ≠ 0 ∧ ∀ τ, Admissible f g τ → ∀ a b,
      ((U : Matrix (Fin n) (Fin n) ℝ) * witS s i j (rigE f g ι * τ * (rigE f g ι).transpose) U *
        (V : Matrix (Fin n) (Fin n) ℝ).transpose) (e a) b = γ * (u * τ * v.transpose) a b := by
  obtain ⟨x₁, hx₁⟩ := hne
  have hR₁ : (rigR f g r₁).Nonempty := ⟨_, mem_rigR.2 ⟨x₁, hx₁, rfl⟩⟩
  have hR₂ : (rigR f g r₂).Nonempty := ⟨_, mem_rigR.2 ⟨x₁, hx₁, rfl⟩⟩
  have hd : Disjoint (rigR f g r₁) (rigR f g r₂) := by
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    obtain ⟨x, hx, hxk⟩ := mem_rigR.1 h1
    obtain ⟨y, hy, hyk⟩ := mem_rigR.1 h2
    have h : s (ι x) = s (ι y) := by rw [← hA.first x hx, ← hA.second y hy, hxk, hyk]
    have h' := (hA.value x y hx hy).1 h
    exact hA.distinct x hx (hxk.trans (hyk.symm.trans (congrArg r₂ h'.symm)))
  have hι₁ : ∀ x, g (f x) ≠ 0 → witVec (rigR f g r₁) (ι x) = 0 := fun x hx =>
    witVec_of_notMem fun h => by
      obtain ⟨y, hy, hyk⟩ := mem_rigR.1 h
      exact (hA.free y x hy hx).1 hyk
  have hι₂ : ∀ x, g (f x) ≠ 0 → witVec (rigR f g r₂) (ι x) = 0 := fun x hx =>
    witVec_of_notMem fun h => by
      obtain ⟨y, hy, hyk⟩ := mem_rigR.1 h
      exact (hA.free y x hy hx).2 hyk
  let c : {x // g (f x) ≠ 0} → Fin n → ℝ := fun x => Pi.single (ι x) 1
  have hc : ∀ a b, c a ⬝ᵥ c b = if a = b then 1 else 0 := by
    intro a b
    change Pi.single (ι a) 1 ⬝ᵥ Pi.single (ι b) 1 = _
    rw [single_dotProduct, one_mul, Pi.single_apply]
    rcases eq_or_ne a b with rfl | h
    · simp
    · have h' : ι a ≠ ι b := fun h' => h (Subtype.ext (hA.inj a b a.2 b.2 h'))
      simp [h, h']
  have hcv : ∀ (a) (z : Fin n → ℝ), c a ⬝ᵥ z = z (ι a) := by
    intro a z
    change Pi.single (ι a) 1 ⬝ᵥ z = _
    rw [single_dotProduct, one_mul]
  have hxy : witVec (rigR f g r₁) ⬝ᵥ witVec (rigR f g r₂) = 0 :=
    Finset.sum_eq_zero fun k _ => witVec_disjoint hd k
  obtain ⟨U, hUc, hUx, hUy⟩ := rig_frame c (fun x => rigLift e fun a => u a x) (witVec (rigR f g r₁))
    (witVec (rigR f g r₂)) (Pi.single i 1) (Pi.single j 1) hc (fun a => (hcv a _).trans (hι₁ a a.2))
    (fun a => (hcv a _).trans (hι₂ a a.2)) (witVec_self hR₁) hxy (witVec_self hR₂)
    (fun a b => by
      rw [rigLift_dot e.injective]
      have h := congrFun (congrFun hF.u_cols a) b
      rw [Matrix.one_apply] at h
      simp only [Subtype.ext_iff]
      exact h)
    (fun a => by rw [dotProduct_single, mul_one, rigLift_zero _ hi])
    (fun a => by rw [dotProduct_single, mul_one, rigLift_zero _ hj])
    (by rw [dotProduct_single, mul_one, Pi.single_eq_same])
    (by rw [dotProduct_single, mul_one, Pi.single_eq_of_ne hij.symm])
    (by rw [dotProduct_single, mul_one, Pi.single_eq_same])
  obtain ⟨V, hV⟩ := wit_exists_orthogonal c (fun x b => v b x) hc (fun a b => by
    have h := congrFun (congrFun hF.v_cols a) b
    rw [Matrix.one_apply] at h
    simp only [Subtype.ext_iff]
    exact h)
  have hUe : ∀ a x, g (f x) ≠ 0 → (U : Matrix (Fin n) (Fin n) ℝ) (e a) (ι x) = u a x := by
    intro a x hx
    have h := congrFun (hUc ⟨x, hx⟩) (e a)
    rw [rigLift_apply e.injective] at h
    change ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single (ι x) 1) (e a) = u a x at h
    rw [Matrix.mulVec_single_one] at h
    exact h
  have hVe : ∀ b x, g (f x) ≠ 0 → (V : Matrix (Fin n) (Fin n) ℝ) b (ι x) = v b x := by
    intro b x hx
    have h := congrFun (hV ⟨x, hx⟩) b
    change ((V : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single (ι x) 1) b = v b x at h
    rw [Matrix.mulVec_single_one] at h
    exact h
  obtain ⟨c₁, hc₁, hQ₁⟩ : ∃ c₁ : ℝ, c₁ ≠ 0 ∧ ∀ x, g (f x) ≠ 0 →
      witQ s (witVec (rigR f g r₁)) (witVec (rigR f g r₁)) (ι x) = c₁ :=
    ⟨_, mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hR₁.card_pos)))
      (inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hR₁.card_pos))), fun x hx => rig_Q_self hA.first hA.value hx⟩
  obtain ⟨c₂, hc₂, hQ₂⟩ : ∃ c₂ : ℝ, c₂ ≠ 0 ∧ ∀ x, g (f x) ≠ 0 →
      witQ s (witVec (rigR f g r₂)) (witVec (rigR f g r₂)) (ι x) = c₂ :=
    ⟨_, mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hR₂.card_pos)))
      (inv_ne_zero (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hR₂.card_pos))), fun x hx => rig_Q_self hA.second hA.value hx⟩
  have hQ₀ : ∀ k, witQ s (witVec (rigR f g r₁)) (witVec (rigR f g r₂)) k = 0 := fun k =>
    Finset.sum_eq_zero fun m _ => by rw [witVec_disjoint hd, ite_self]
  have hPE : witP s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j) * rigE f g ι =
      (c₁ * c₂) • rigE f g ι := by
    rw [rig_row U hUx, rig_row U hUy]
    ext k x
    rw [rig_mul_E, Matrix.smul_apply, smul_eq_mul]
    change _ = c₁ * c₂ * (if g (f x) ≠ 0 ∧ k = ι x then 1 else 0)
    by_cases hx : g (f x) ≠ 0
    · unfold witP
      simp only [Matrix.of_apply, hQ₁ x hx, hQ₂ x hx, hQ₀, hι₁ x hx, hι₂ x hx]
      rcases eq_or_ne k (ι x) with rfl | hk
      · simp [hx]
      · simp [hk]
    · simp [hx]
  refine ⟨U, V, c₁ * c₂ * (c₁ * c₂), mul_ne_zero (mul_ne_zero hc₁ hc₂) (mul_ne_zero hc₁ hc₂), fun τ hτ a b => ?_⟩
  have hS : witS s i j (rigE f g ι * τ * (rigE f g ι).transpose) U =
      (c₁ * c₂ * (c₁ * c₂)) • (rigE f g ι * τ * (rigE f g ι).transpose) := by
    have hP := witP_transpose s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j)
    unfold witS
    generalize witP s ((U : Matrix (Fin n) (Fin n) ℝ) i) ((U : Matrix (Fin n) (Fin n) ℝ) j) = P at hP hPE ⊢
    have hPE' : (rigE f g ι).transpose * P = (c₁ * c₂) • (rigE f g ι).transpose := by
      have h := congrArg Matrix.transpose hPE
      rwa [Matrix.transpose_mul, hP, Matrix.transpose_smul] at h
    calc P * (rigE f g ι * τ * (rigE f g ι).transpose) * P =
        P * rigE f g ι * τ * ((rigE f g ι).transpose * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPE, hPE', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hN : (U : Matrix (Fin n) (Fin n) ℝ) * (rigE f g ι * τ * (rigE f g ι).transpose) *
      (V : Matrix (Fin n) (Fin n) ℝ).transpose =
      (U : Matrix (Fin n) (Fin n) ℝ) * rigE f g ι * τ * ((V : Matrix (Fin n) (Fin n) ℝ) * rigE f g ι).transpose := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hN]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have h1 : ((U : Matrix (Fin n) (Fin n) ℝ) * rigE f g ι * τ) (e a) x' = (u * τ) a x' := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hz : τ x x' = 0
    · rw [hz, mul_zero, mul_zero]
    · have hx := (hτ.1 x x' hz).2
      rw [rig_mul_E, ← hUe a x hx]
      simp only [hx, ne_eq, not_false_eq_true, ite_true]
  rw [h1, Matrix.transpose_apply, Matrix.transpose_apply, rig_mul_E]
  by_cases hx' : g (f x') ≠ 0
  · rw [← hVe b x' hx']
    simp only [hx', ne_eq, not_false_eq_true, ite_true]
  · have h0 : (u * τ) a x' = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hz : τ x x' = 0 := by
        by_contra hz
        have h := hτ.1 x x' hz
        exact hx' (h.1 ▸ h.2)
      rw [hz, mul_zero]
    rw [h0, zero_mul, zero_mul]

end OrthogonalCompletion

end
