module

public import OrthogonalCompletion.PlaneRotation

/-!
# The trigonometric algebra of two rotations

A function of two angles that is a linear combination of the products of a cosine or sine of the first and a cosine or
sine of the second is determined well enough by its square on a grid of three by three angles.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem two_solve {a b c d : ℝ} (h : a * d - b * c ≠ 0) (z w : ℝ) :
    ∃ x y : ℝ, a * x + b * y = z ∧ c * x + d * y = w := by
  refine ⟨(d * z - b * w) / (a * d - b * c), (a * w - c * z) / (a * d - b * c), ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
    ring

theorem two_kill {a b c d w₁ w₂ : ℝ} (h : a * d - b * c ≠ 0) (h₁ : a * w₁ + b * w₂ = 0)
    (h₂ : c * w₁ + d * w₂ = 0) : w₁ = 0 ∧ w₂ = 0 := by
  constructor
  · refine (mul_eq_zero.1 (?_ : (a * d - b * c) * w₁ = 0)).resolve_left h
    linear_combination d * h₁ - b * h₂
  · refine (mul_eq_zero.1 (?_ : (a * d - b * c) * w₂ = 0)).resolve_left h
    linear_combination a * h₂ - c * h₁

/-- Three angles that differ modulo `π` separate `1`, `cos 2θ` and `sin 2θ`. -/
theorem two_det {x y z : ℝ} (h₁ : Real.sin (y - x) ≠ 0) (h₂ : Real.sin (z - x) ≠ 0) (h₃ : Real.sin (z - y) ≠ 0) :
    (Real.cos (2 * y) - Real.cos (2 * x)) * (Real.sin (2 * z) - Real.sin (2 * x)) -
      (Real.sin (2 * y) - Real.sin (2 * x)) * (Real.cos (2 * z) - Real.cos (2 * x)) ≠ 0 := by
  have hc : ∀ s t : ℝ, Real.cos (2 * s) - Real.cos (2 * t) = -2 * Real.sin (s + t) * Real.sin (s - t) := by
    intro s t
    rw [Real.cos_sub_cos, show (2 * s + 2 * t) / 2 = s + t by ring, show (2 * s - 2 * t) / 2 = s - t by ring]
  have hs : ∀ s t : ℝ, Real.sin (2 * s) - Real.sin (2 * t) = 2 * Real.sin (s - t) * Real.cos (s + t) := by
    intro s t
    rw [Real.sin_sub_sin, show (2 * s + 2 * t) / 2 = s + t by ring, show (2 * s - 2 * t) / 2 = s - t by ring]
  have h : Real.sin (z - y) = Real.sin (z + x) * Real.cos (y + x) - Real.cos (z + x) * Real.sin (y + x) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have e : (Real.cos (2 * y) - Real.cos (2 * x)) * (Real.sin (2 * z) - Real.sin (2 * x)) -
      (Real.sin (2 * y) - Real.sin (2 * x)) * (Real.cos (2 * z) - Real.cos (2 * x)) =
      4 * Real.sin (y - x) * Real.sin (z - x) * Real.sin (z - y) := by
    rw [hc, hc, hs, hs, h]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h₁) h₂) h₃

theorem two_sq (t a b : ℝ) : (Real.cos t * a + Real.sin t * b) ^ 2 =
    (a ^ 2 + b ^ 2) / 2 + Real.cos (2 * t) * ((a ^ 2 - b ^ 2) / 2) + Real.sin (2 * t) * (a * b) := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  linear_combination ((a ^ 2 + b ^ 2) / 2) * Real.sin_sq_add_cos_sq t

theorem two_prod (t a b c d : ℝ) : (Real.cos t * a + Real.sin t * b) * (Real.cos t * c + Real.sin t * d) =
    (a * c + b * d) / 2 + Real.cos (2 * t) * ((a * c - b * d) / 2) + Real.sin (2 * t) * ((a * d + b * c) / 2) := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  linear_combination ((a * c + b * d) / 2) * Real.sin_sq_add_cos_sq t

/-- The linear combination of the four products with coefficients `a`, `b`, `c`, `d`. -/
noncomputable def two_form (a b c d θ φ : ℝ) : ℝ :=
  Real.cos θ * (Real.cos φ * a + Real.sin φ * b) + Real.sin θ * (Real.cos φ * c + Real.sin φ * d)

theorem two_form_sq (a b c d θ φ : ℝ) : two_form a b c d θ φ ^ 2 =
    ((Real.cos φ * a + Real.sin φ * b) ^ 2 + (Real.cos φ * c + Real.sin φ * d) ^ 2) / 2 +
      Real.cos (2 * θ) * (((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 4 +
        Real.cos (2 * φ) * ((a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 4) + Real.sin (2 * φ) * ((a * b - c * d) / 2))) +
      Real.sin (2 * θ) * ((a * c + b * d) / 2 + Real.cos (2 * φ) * ((a * c - b * d) / 2) +
        Real.sin (2 * φ) * ((a * d + b * c) / 2)) := by
  rw [two_form, two_sq θ, two_prod φ a b c d, two_sq φ a b, two_sq φ c d]
  ring

/-- If the mixed second differences of the difference of the squares vanish on a grid of angles, then four
quadratic expressions in the coefficients agree. -/
theorem two_invariants {a b c d a' b' c' d' : ℝ} (θ φ : Fin 3 → ℝ)
    (hθ : ∀ p q, p ≠ q → Real.sin (θ p - θ q) ≠ 0) (hφ : ∀ p q, p ≠ q → Real.sin (φ p - φ q) ≠ 0)
    (h : ∀ p q, two_form a b c d (θ p) (φ q) ^ 2 - two_form a' b' c' d' (θ p) (φ q) ^ 2 -
      (two_form a b c d (θ p) (φ 0) ^ 2 - two_form a' b' c' d' (θ p) (φ 0) ^ 2) -
      (two_form a b c d (θ 0) (φ q) ^ 2 - two_form a' b' c' d' (θ 0) (φ q) ^ 2) +
      (two_form a b c d (θ 0) (φ 0) ^ 2 - two_form a' b' c' d' (θ 0) (φ 0) ^ 2) = 0) :
    a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2 = a' ^ 2 - b' ^ 2 - c' ^ 2 + d' ^ 2 ∧ a * b - c * d = a' * b' - c' * d' ∧
      a * c - b * d = a' * c' - b' * d' ∧ a * d + b * c = a' * d' + b' * c' := by
  have hθd := two_det (hθ 1 0 (by decide)) (hθ 2 0 (by decide)) (hθ 2 1 (by decide))
  have hφd := two_det (hφ 1 0 (by decide)) (hφ 2 0 (by decide)) (hφ 2 1 (by decide))
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ t, G t =
      ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 4 - (a' ^ 2 + b' ^ 2 - c' ^ 2 - d' ^ 2) / 4) +
        Real.cos (2 * t) * ((a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 4 - (a' ^ 2 - b' ^ 2 - c' ^ 2 + d' ^ 2) / 4) +
        Real.sin (2 * t) * ((a * b - c * d) / 2 - (a' * b' - c' * d') / 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ t, H t = ((a * c + b * d) / 2 - (a' * c' + b' * d') / 2) +
      Real.cos (2 * t) * ((a * c - b * d) / 2 - (a' * c' - b' * d') / 2) +
      Real.sin (2 * t) * ((a * d + b * c) / 2 - (a' * d' + b' * c') / 2) := ⟨_, fun _ => rfl⟩
  have key : ∀ p q, (Real.cos (2 * θ p) - Real.cos (2 * θ 0)) * (G (φ q) - G (φ 0)) +
      (Real.sin (2 * θ p) - Real.sin (2 * θ 0)) * (H (φ q) - H (φ 0)) = 0 := by
    intro p q
    have e := h p q
    simp only [two_form_sq] at e
    simp only [hG, hH]
    linear_combination e
  have k1 := two_kill hθd (key 1 1) (key 2 1)
  have k2 := two_kill hθd (key 1 2) (key 2 2)
  have g1 := k1.1
  have g2 := k2.1
  have f1 := k1.2
  have f2 := k2.2
  rw [hG, hG] at g1 g2
  rw [hH, hH] at f1 f2
  have m1 := two_kill hφd
    (w₁ := (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 4 - (a' ^ 2 - b' ^ 2 - c' ^ 2 + d' ^ 2) / 4)
    (w₂ := (a * b - c * d) / 2 - (a' * b' - c' * d') / 2)
    (by linear_combination g1) (by linear_combination g2)
  have m2 := two_kill hφd (w₁ := (a * c - b * d) / 2 - (a' * c' - b' * d') / 2)
    (w₂ := (a * d + b * c) / 2 - (a' * d' + b' * c') / 2)
    (by linear_combination f1) (by linear_combination f2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [m1.1]
  · linarith [m1.2]
  · linarith [m2.1]
  · linarith [m2.2]

/-- A complex number is determined by its square up to sign. -/
theorem two_pm {x y x' y' : ℝ} (h₁ : x' ^ 2 - y' ^ 2 = x ^ 2 - y ^ 2) (h₂ : x' * y' = x * y) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ x' = e * x ∧ y' = e * y := by
  have h3 : (x' ^ 2 + y' ^ 2) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by
    linear_combination (x' ^ 2 - y' ^ 2 + x ^ 2 - y ^ 2) * h₁ + 4 * (x' * y' + x * y) * h₂
  have h4 : x' ^ 2 + y' ^ 2 = x ^ 2 + y ^ 2 :=
    (sq_eq_sq₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))).1 h3
  have hx : x' ^ 2 = x ^ 2 := by linarith
  have hy : y' ^ 2 = y ^ 2 := by linarith
  by_cases h0 : x = 0
  · have hx' : x' = 0 := by
      rw [h0] at hx
      exact pow_eq_zero_iff two_ne_zero |>.1 (hx.trans (zero_pow two_ne_zero))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with h | h
    · exact ⟨1, one_pow 2, by rw [hx', h0, mul_zero], by rw [h, one_mul]⟩
    · exact ⟨-1, neg_one_sq, by rw [hx', h0, mul_zero], by rw [h, neg_one_mul]⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with h | h
    · refine ⟨1, one_pow 2, by rw [h, one_mul], ?_⟩
      rw [one_mul]
      refine mul_left_cancel₀ h0 ?_
      rw [h] at h₂
      exact h₂
    · refine ⟨-1, neg_one_sq, by rw [h, neg_one_mul], ?_⟩
      rw [neg_one_mul]
      refine mul_left_cancel₀ h0 ?_
      rw [h] at h₂
      linear_combination -h₂

/-- A function on the grid that satisfies the linear relations of the three angles in each variable is a
combination of the four products. -/
theorem two_represent (θ φ : Fin 3 → ℝ) (hθ : ∀ p q, p ≠ q → Real.sin (θ p - θ q) ≠ 0)
    (hφ : ∀ p q, p ≠ q → Real.sin (φ p - φ q) ≠ 0) (y : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ α β : ℝ, Real.cos (θ 2) = α * Real.cos (θ 0) + β * Real.cos (θ 1) →
      Real.sin (θ 2) = α * Real.sin (θ 0) + β * Real.sin (θ 1) → ∀ q, y 2 q = α * y 0 q + β * y 1 q)
    (hcol : ∀ α β : ℝ, Real.cos (φ 2) = α * Real.cos (φ 0) + β * Real.cos (φ 1) →
      Real.sin (φ 2) = α * Real.sin (φ 0) + β * Real.sin (φ 1) → ∀ p, y p 2 = α * y p 0 + β * y p 1) :
    ∃ a b c d : ℝ, ∀ p q, y p q = two_form a b c d (θ p) (φ q) := by
  have hdet : ∀ ψ : Fin 3 → ℝ, (∀ p q, p ≠ q → Real.sin (ψ p - ψ q) ≠ 0) →
      Real.cos (ψ 0) * Real.sin (ψ 1) - Real.sin (ψ 0) * Real.cos (ψ 1) ≠ 0 := by
    intro ψ hψ
    have h := hψ 1 0 (by decide)
    rw [Real.sin_sub] at h
    intro h0
    apply h
    linear_combination h0
  have hcomb : ∀ ψ : Fin 3 → ℝ, (∀ p q, p ≠ q → Real.sin (ψ p - ψ q) ≠ 0) → ∃ α β : ℝ,
      Real.cos (ψ 2) = α * Real.cos (ψ 0) + β * Real.cos (ψ 1) ∧
        Real.sin (ψ 2) = α * Real.sin (ψ 0) + β * Real.sin (ψ 1) := by
    intro ψ hψ
    obtain ⟨α, β, h1, h2⟩ := two_solve (a := Real.cos (ψ 0)) (b := Real.cos (ψ 1)) (c := Real.sin (ψ 0))
      (d := Real.sin (ψ 1)) (by
        intro h0
        apply hdet ψ hψ
        linear_combination h0) (Real.cos (ψ 2)) (Real.sin (ψ 2))
    exact ⟨α, β, by linear_combination -h1, by linear_combination -h2⟩
  obtain ⟨z0, z0', e1, e2⟩ := two_solve (hdet θ hθ) (y 0 0) (y 1 0)
  obtain ⟨z1, z1', e3, e4⟩ := two_solve (hdet θ hθ) (y 0 1) (y 1 1)
  obtain ⟨a, b, f1, f2⟩ := two_solve (hdet φ hφ) z0 z1
  obtain ⟨c, d, f3, f4⟩ := two_solve (hdet φ hφ) z0' z1'
  have h00 : y 0 0 = two_form a b c d (θ 0) (φ 0) := by
    rw [two_form, ← e1, ← f1, ← f3]
  have h10 : y 1 0 = two_form a b c d (θ 1) (φ 0) := by
    rw [two_form, ← e2, ← f1, ← f3]
  have h01 : y 0 1 = two_form a b c d (θ 0) (φ 1) := by
    rw [two_form, ← e3, ← f2, ← f4]
  have h11 : y 1 1 = two_form a b c d (θ 1) (φ 1) := by
    rw [two_form, ← e4, ← f2, ← f4]
  obtain ⟨α, β, hc, hs⟩ := hcomb θ hθ
  obtain ⟨γ, δ, hc', hs'⟩ := hcomb φ hφ
  have htwo : ∀ p, p = 0 ∨ p = 1 → ∀ q, y p q = two_form a b c d (θ p) (φ q) := by
    intro p hp q
    have h0 : y p 0 = two_form a b c d (θ p) (φ 0) := by
      rcases hp with rfl | rfl
      exacts [h00, h10]
    have h1 : y p 1 = two_form a b c d (θ p) (φ 1) := by
      rcases hp with rfl | rfl
      exacts [h01, h11]
    fin_cases q
    · exact h0
    · exact h1
    · change y p 2 = two_form a b c d (θ p) (φ 2)
      rw [hcol γ δ hc' hs' p, h0, h1]
      simp only [two_form, hc', hs']
      ring
  refine ⟨a, b, c, d, fun p q => ?_⟩
  fin_cases p
  · exact htwo 0 (Or.inl rfl) q
  · exact htwo 1 (Or.inr rfl) q
  · change y 2 q = two_form a b c d (θ 2) (φ q)
    rw [hrow α β hc hs q, htwo 0 (Or.inl rfl) q, htwo 1 (Or.inr rfl) q]
    simp only [two_form, hc, hs]
    ring

/-- The algebra of the grid. The function `y` satisfies the linear relations of the angles, and the mixed second
differences of `x² - y²` vanish, where `x` is the combination with coefficients `a`, `b`, `c`, `d`. Then each value of
`y` is, up to sign, the value of `x` or of the combination at the opposite corner. -/
theorem two_algebra (θ φ : Fin 3 → ℝ) (hθ : ∀ p q, p ≠ q → Real.sin (θ p - θ q) ≠ 0)
    (hφ : ∀ p q, p ≠ q → Real.sin (φ p - φ q) ≠ 0) (a b c d : ℝ) (y : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ α β : ℝ, Real.cos (θ 2) = α * Real.cos (θ 0) + β * Real.cos (θ 1) →
      Real.sin (θ 2) = α * Real.sin (θ 0) + β * Real.sin (θ 1) → ∀ q, y 2 q = α * y 0 q + β * y 1 q)
    (hcol : ∀ α β : ℝ, Real.cos (φ 2) = α * Real.cos (φ 0) + β * Real.cos (φ 1) →
      Real.sin (φ 2) = α * Real.sin (φ 0) + β * Real.sin (φ 1) → ∀ p, y p 2 = α * y p 0 + β * y p 1)
    (hmix : ∀ p q, two_form a b c d (θ p) (φ q) ^ 2 - y p q ^ 2 -
      (two_form a b c d (θ p) (φ 0) ^ 2 - y p 0 ^ 2) - (two_form a b c d (θ 0) (φ q) ^ 2 - y 0 q ^ 2) +
      (two_form a b c d (θ 0) (φ 0) ^ 2 - y 0 0 ^ 2) = 0) (p q : Fin 3) :
    y p q ^ 2 = two_form a b c d (θ p) (φ q) ^ 2 ∨ y p q ^ 2 = two_form d (-c) (-b) a (θ p) (φ q) ^ 2 := by
  obtain ⟨a', b', c', d', hy⟩ := two_represent θ φ hθ hφ y hrow hcol
  simp only [hy] at hmix ⊢
  obtain ⟨i1, i2, i3, i4⟩ := two_invariants θ φ hθ hφ hmix
  obtain ⟨e, he, e1, e2⟩ := two_pm (x := a - d) (y := b + c) (x' := a' - d') (y' := b' + c')
    (by linear_combination -i1 + 2 * i4) (by linear_combination -i2 - i3)
  obtain ⟨f, hf, f1, f2⟩ := two_pm (x := a + d) (y := c - b) (x' := a' + d') (y' := c' - b')
    (by linear_combination -i1 - 2 * i4) (by linear_combination i2 - i3)
  have ha : a' = (e * (a - d) + f * (a + d)) / 2 := by linarith
  have hb : b' = (e * (b + c) - f * (c - b)) / 2 := by linarith
  have hc : c' = (e * (b + c) + f * (c - b)) / 2 := by linarith
  have hd : d' = (f * (a + d) - e * (a - d)) / 2 := by linarith
  have he' : e = 1 ∨ e = -1 := sq_eq_one_iff.1 he
  have hf' : f = 1 ∨ f = -1 := sq_eq_one_iff.1 hf
  rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
  · left
    congr 1
    simp only [two_form, ha, hb, hc, hd]
    ring
  · right
    rw [← neg_sq (two_form d (-c) (-b) a (θ p) (φ q))]
    congr 1
    simp only [two_form, ha, hb, hc, hd]
    ring
  · right
    congr 1
    simp only [two_form, ha, hb, hc, hd]
    ring
  · left
    rw [← neg_sq (two_form a b c d (θ p) (φ q))]
    congr 1
    simp only [two_form, ha, hb, hc, hd]
    ring

end OrthogonalCompletion

end
