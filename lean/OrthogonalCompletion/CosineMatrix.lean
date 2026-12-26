module

public import OrthogonalCompletion.Defs

/-!
# An orthogonal matrix of every order whose entries are small

The matrix with entries `(cos (2 π j k / n) + sin (2 π j k / n)) / √n` is orthogonal, and the squares of its
entries are at most `2 / n`.
This is the matrix of the discrete Hartley transform.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The matrix with entries `(cos (2 π j k / n) + sin (2 π j k / n)) / √n`. -/
noncomputable def cosineMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => (Real.cos (((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n)) +
    Real.sin (((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n))) / √(n : ℝ)

theorem sum_exp_re_im {n : ℕ} (θ : ℝ) :
    (∑ k : Fin n, Complex.exp (θ * Complex.I) ^ (k : ℕ)).re = ∑ k : Fin n, Real.cos (((k : ℕ) : ℝ) * θ) ∧
      (∑ k : Fin n, Complex.exp (θ * Complex.I) ^ (k : ℕ)).im = ∑ k : Fin n, Real.sin (((k : ℕ) : ℝ) * θ) := by
  have h : ∀ k : ℕ, Complex.exp (θ * Complex.I) ^ k = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  constructor
  · rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h, Complex.exp_ofReal_mul_I_im]

theorem sum_exp_eq_zero {n : ℕ} {z : ℂ} (h1 : z ≠ 1) (hn : z ^ n = 1) : ∑ k : Fin n, z ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k) n, geom_sum_eq h1, hn, sub_self, zero_div]

theorem sum_cos_eq_zero {n : ℕ} {θ : ℝ} (h1 : Complex.exp (θ * Complex.I) ≠ 1)
    (hn : Complex.exp (θ * Complex.I) ^ n = 1) : ∑ k : Fin n, Real.cos (((k : ℕ) : ℝ) * θ) = 0 := by
  rw [← (sum_exp_re_im θ).1, sum_exp_eq_zero h1 hn, Complex.zero_re]

theorem sum_sin_eq_zero {n : ℕ} {θ : ℝ} (hn : Complex.exp (θ * Complex.I) ^ n = 1) :
    ∑ k : Fin n, Real.sin (((k : ℕ) : ℝ) * θ) = 0 := by
  rw [← (sum_exp_re_im θ).2]
  by_cases h1 : Complex.exp (θ * Complex.I) = 1
  · rw [h1, Complex.im_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [one_pow, Complex.one_im]
  · rw [sum_exp_eq_zero h1 hn, Complex.zero_im]

/-- For an integer `c` the number `exp (2 π i c / n)` is a root of unity of order dividing `n`. -/
theorem exp_pow_eq_one {n : ℕ} (hn : 0 < n) (c : ℤ) :
    Complex.exp (((2 * Real.pi * (c : ℝ) / n : ℝ) : ℂ) * Complex.I) ^ n = 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I c]
  congr 1
  push_cast
  field_simp

/-- That number is one only if `n` divides `c`. -/
theorem dvd_of_exp_eq_one {n : ℕ} (hn : 0 < n) (c : ℤ)
    (h : Complex.exp (((2 * Real.pi * (c : ℝ) / n : ℝ) : ℂ) * Complex.I) = 1) : (n : ℤ) ∣ c := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : (((2 * Real.pi * (c : ℝ) / n : ℝ) : ℂ)) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hm.trans ?_)
    push_cast
    ring
  have h2 : 2 * Real.pi * (c : ℝ) / n = (m : ℝ) * (2 * Real.pi) := Complex.ofReal_injective h1
  rw [div_eq_iff hn'] at h2
  have h3 : (c : ℝ) = (n : ℝ) * m := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' (h2.trans ?_)
    ring
  exact ⟨m, by exact_mod_cast h3⟩

/-- The rows of the matrix are orthonormal. -/
theorem cosineMatrix_mul_transpose (n : ℕ) : cosineMatrix n * (cosineMatrix n).transpose = 1 := by
  ext i j
  have hn : 0 < n := i.pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hterm : ∀ k : Fin n, cosineMatrix n i k * (cosineMatrix n).transpose k j =
      (Real.cos (((k : ℕ) : ℝ) * (2 * Real.pi * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) / n)) +
        Real.sin (((k : ℕ) : ℝ) * (2 * Real.pi * (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) : ℤ) / n))) / n := by
    intro k
    have e1 : ((k : ℕ) : ℝ) * (2 * Real.pi * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) / n) =
        ((k : ℕ) : ℝ) * (2 * Real.pi * ((i : ℕ) : ℝ) / n) - ((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n) := by
      push_cast
      ring
    have e2 : ((k : ℕ) : ℝ) * (2 * Real.pi * (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) : ℤ) / n) =
        ((k : ℕ) : ℝ) * (2 * Real.pi * ((i : ℕ) : ℝ) / n) + ((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n) := by
      push_cast
      ring
    rw [e1, e2, Real.cos_sub, Real.sin_add, Matrix.transpose_apply, cosineMatrix, Matrix.of_apply, Matrix.of_apply,
      div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    congr 1
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_sin_eq_zero (exp_pow_eq_one hn _), add_zero]
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ k : Fin n,
        Real.cos (((k : ℕ) : ℝ) * (2 * Real.pi * (((i : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) / n)) = 1 := by
      intro k
      rw [sub_self, Int.cast_zero, mul_zero, zero_div, mul_zero, Real.cos_zero]
    rw [Finset.sum_congr rfl fun k _ => h0 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, div_self hn', Matrix.one_apply_eq]
  · rw [sum_cos_eq_zero _ (exp_pow_eq_one hn _), zero_div, Matrix.one_apply_ne hij]
    intro h
    have h1 := Int.eq_zero_of_abs_lt_dvd (dvd_of_exp_eq_one hn _ h) (by
      have := i.isLt
      have := j.isLt
      rw [abs_lt]
      constructor <;> omega)
    exact hij (Fin.ext (by omega))

/-- The matrix is orthogonal. -/
theorem cosineMatrix_mem (n : ℕ) : cosineMatrix n ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (cosineMatrix_mul_transpose n)

/-- The squares of the entries are at most `2 / n`. -/
theorem cosineMatrix_sq_le (n : ℕ) (j k : Fin n) : cosineMatrix n j k ^ 2 ≤ 2 / n := by
  rw [cosineMatrix, Matrix.of_apply, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have h := Real.sin_sq_add_cos_sq (((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n))
  nlinarith [sq_nonneg (Real.cos (((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n)) -
    Real.sin (((k : ℕ) : ℝ) * (2 * Real.pi * ((j : ℕ) : ℝ) / n)))]

end OrthogonalCompletion

end
