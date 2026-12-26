module

public import SuccessivePivots.Defs

/-!
# Successive pivots: scalar inequalities for the growth of the potential
-/

@[expose] public section

namespace SuccessivePivots

/-- A product of powers is at most the sum of the two powers of the total degree, when that degree is even. -/
theorem growth_young (x y : ℝ) (a b : ℕ) (h : Even (a + b)) : x ^ a * y ^ b ≤ x ^ (a + b) + y ^ (a + b) := by
  have h1 : x ^ a * y ^ b ≤ |x| ^ a * |y| ^ b := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]
    exact le_abs_self _
  have hx : 0 ≤ x ^ (a + b) := h.pow_nonneg x
  have hy : 0 ≤ y ^ (a + b) := h.pow_nonneg y
  rcases le_total |x| |y| with hxy | hxy
  · have h2 : |x| ^ a * |y| ^ b ≤ |y| ^ (a + b) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hxy a) (pow_nonneg (abs_nonneg y) b)
    rw [h.pow_abs] at h2
    linarith
  · have h2 : |x| ^ a * |y| ^ b ≤ |x| ^ (a + b) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hxy b) (pow_nonneg (abs_nonneg x) a)
    rw [h.pow_abs] at h2
    linarith

/-- A term of the binomial expansion with at least two copies of `v`. -/
theorem growth_term (x v : ℝ) (a b k : ℕ) (hk : Even k) (hab : a + b = k) :
    x ^ a * v ^ (b + 2) ≤ x ^ k * v ^ 2 + v ^ (k + 2) := by
  have h1 : x ^ a * v ^ (b + 2) ≤ |x| ^ a * |v| ^ (b + 2) := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]
    exact le_abs_self _
  have hk2 : Even (k + 2) := hk.add even_two
  have hx : 0 ≤ x ^ k * v ^ 2 := mul_nonneg (hk.pow_nonneg x) (sq_nonneg v)
  have hv : 0 ≤ v ^ (k + 2) := hk2.pow_nonneg v
  rcases le_total |v| |x| with h | h
  · have h2 : |x| ^ a * |v| ^ (b + 2) ≤ |x| ^ k * |v| ^ 2 := by
      rw [← hab, pow_add |x| a b, pow_add |v| b 2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg v) h b) (pow_nonneg (abs_nonneg x) a))
        (pow_nonneg (abs_nonneg v) 2)
    rw [hk.pow_abs, sq_abs] at h2
    linarith
  · have h2 : |x| ^ a * |v| ^ (b + 2) ≤ |v| ^ (k + 2) := by
      rw [← hab, add_assoc, pow_add |v| a (b + 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) h a) (pow_nonneg (abs_nonneg v) _)
    rw [hk2.pow_abs] at h2
    linarith

/-- The binomial expansion, with the first two terms kept and the rest bounded. -/
theorem growth_binom (x v : ℝ) (k : ℕ) (hk : Even k) :
    (x + v) ^ (k + 2) ≤
      x ^ (k + 2) + ((k : ℝ) + 2) * x ^ (k + 1) * v + 2 ^ (k + 2) * (x ^ k * v ^ 2 + v ^ (k + 2)) := by
  have hB : 0 ≤ x ^ k * v ^ 2 + v ^ (k + 2) :=
    add_nonneg (mul_nonneg (hk.pow_nonneg x) (sq_nonneg v)) ((hk.add even_two).pow_nonneg v)
  have hsum : ∑ m ∈ Finset.range (k + 1), (((k + 2).choose (m + 2) : ℕ) : ℝ) ≤ 2 ^ (k + 2) := by
    have h : ∑ m ∈ Finset.range (k + 1), (k + 2).choose (m + 2) ≤ 2 ^ (k + 2) := by
      rw [← Nat.sum_range_choose (k + 2), Finset.sum_range_succ' _ (k + 2), Finset.sum_range_succ' _ (k + 1)]
      exact le_add_right (le_add_right le_rfl)
    exact_mod_cast h
  have hrest : ∑ m ∈ Finset.range (k + 1),
        v ^ (m + 1 + 1) * x ^ (k + 2 - (m + 1 + 1)) * (((k + 2).choose (m + 1 + 1) : ℕ) : ℝ)
      ≤ 2 ^ (k + 2) * (x ^ k * v ^ 2 + v ^ (k + 2)) := by
    calc ∑ m ∈ Finset.range (k + 1),
          v ^ (m + 1 + 1) * x ^ (k + 2 - (m + 1 + 1)) * (((k + 2).choose (m + 1 + 1) : ℕ) : ℝ)
        ≤ ∑ m ∈ Finset.range (k + 1),
            (x ^ k * v ^ 2 + v ^ (k + 2)) * (((k + 2).choose (m + 2) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          have he : k + 2 - (m + 1 + 1) = k - m := by omega
          rw [he, mul_comm (v ^ (m + 1 + 1))]
          exact mul_le_mul_of_nonneg_right (growth_term x v (k - m) m k hk (by omega)) (Nat.cast_nonneg _)
      _ = (x ^ k * v ^ 2 + v ^ (k + 2)) * ∑ m ∈ Finset.range (k + 1), (((k + 2).choose (m + 2) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (x ^ k * v ^ 2 + v ^ (k + 2)) * 2 ^ (k + 2) := mul_le_mul_of_nonneg_left hsum hB
      _ = 2 ^ (k + 2) * (x ^ k * v ^ 2 + v ^ (k + 2)) := mul_comm _ _
  have h1 : v ^ (0 + 1) * x ^ (k + 2 - (0 + 1)) * (((k + 2).choose (0 + 1) : ℕ) : ℝ)
      = ((k : ℝ) + 2) * x ^ (k + 1) * v := by
    have he : k + 2 - (0 + 1) = k + 1 := by omega
    rw [he, zero_add, pow_one, Nat.choose_one_right]
    push_cast
    ring
  have h0 : v ^ 0 * x ^ (k + 2 - 0) * (((k + 2).choose 0 : ℕ) : ℝ) = x ^ (k + 2) := by
    simp
  rw [add_comm x v, add_pow, Finset.sum_range_succ' _ (k + 2), Finset.sum_range_succ' _ (k + 1), h1, h0,
    add_comm v x]
  linarith

theorem growth_binom16 (x v : ℝ) :
    (x + v) ^ 16 ≤ x ^ 16 + 16 * x ^ 15 * v + 2 ^ 16 * (x ^ 14 * v ^ 2 + v ^ 16) := by
  have h := growth_binom x v 14 ⟨7, rfl⟩
  have e : ((14 : ℕ) : ℝ) + 2 = 16 := by norm_num
  rw [e] at h
  exact h

theorem growth_binom18 (x v : ℝ) :
    (x + v) ^ 18 ≤ x ^ 18 + 18 * x ^ 17 * v + 2 ^ 18 * (x ^ 16 * v ^ 2 + v ^ 18) := by
  have h := growth_binom x v 16 ⟨8, rfl⟩
  have e : ((16 : ℕ) : ℝ) + 2 = 18 := by norm_num
  rw [e] at h
  exact h

/-- Gathering the constants of the diagonal part. -/
theorem growth_collect_diag (j Y Z t p q r K M : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    j * Y + 16 * (Y + p * Y) + K * ((8 * (Y + t) + q * (Y + Z)) + (M * t + r * Z)) ≤
      j * Y + (16 * (1 + p) + K * (8 + q + M + r)) * (Y + Z) + (16 * (1 + p) + K * (8 + q + M + r)) * t := by
  have h : 0 ≤ 16 * (1 + p) * Z + K * (8 * Z + M * (Y + Z) + r * Y) + 16 * (1 + p) * t + K * (q + r) * t := by
    positivity
  linarith

/-- Gathering the constants of the part off the diagonal. -/
theorem growth_collect_off (j Y Z p q r K : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hK : 0 ≤ K) :
    j * Z + 18 * (Z + p * Y) + K * (q * (3 * Z) + r * (2 * Z)) ≤
      j * Z + (18 * (1 + p) + K * (3 * q + 2 * r)) * (Y + Z) := by
  have h : 0 ≤ 18 * Y + 18 * p * Z + K * (3 * q + 2 * r) * Y := by positivity
  linarith

end SuccessivePivots

end
