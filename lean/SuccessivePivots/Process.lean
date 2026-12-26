module

public import SuccessivePivots.Center
public import SuccessivePivots.OneStep
public import SuccessivePivots.OrderedSample
public import SuccessivePivots.Residual

/-!
# Successive pivots: the probability that a diagonal error becomes large
-/

@[expose] public section

namespace SuccessivePivots

variable {N r t : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ}

theorem process_resid_snoc (P : Matrix (Fin N) (Fin N) ℝ) (e : Fin t → Fin N) (l : Fin N) :
    resid P (t + 1) (Fin.snoc (α := fun _ => Fin N) e l) = elim (resid P t e) l := by
  change elim (resid P t (Fin.snoc (α := fun _ => Fin N) e l ∘ Fin.castSucc))
      (Fin.snoc (α := fun _ => Fin N) e l (Fin.last t)) = _
  rw [Fin.snoc_comp_castSucc, Fin.snoc_last]

theorem process_active_snoc (e : Fin t → Fin N) (l : Fin N) :
    active (Fin.snoc (α := fun _ => Fin N) e l) = (active e).erase l := by
  ext i
  simp only [active, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
  rw [Fin.exists_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [not_or]
  exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩

theorem process_good_snoc (e : Fin t → Fin N) (l : Fin N) :
    Good P r γ (t + 1) (Fin.snoc (α := fun _ => Fin N) e l) ↔
      Good P r γ t e ∧ ∀ i ∈ (active e).erase l, |elim (resid P t e) l i i - center N r (t + 1)| < γ := by
  change (Good P r γ t (Fin.snoc (α := fun _ => Fin N) e l ∘ Fin.castSucc) ∧
      ∀ i ∈ active (Fin.snoc (α := fun _ => Fin N) e l),
        |resid P (t + 1) (Fin.snoc (α := fun _ => Fin N) e l) i i - center N r (t + 1)| < γ) ↔ _
  rw [Fin.snoc_comp_castSucc, process_active_snoc, process_resid_snoc]

theorem process_good_diag {e : Fin t → Fin N} (hg : Good P r γ t e) :
    ∀ i ∈ active e, |resid P t e i i - center N r t| < γ := by
  cases t with
  | zero => exact hg
  | succ t => exact hg.2

theorem process_offErr_nonneg (Q : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ offErr Q := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun h _ => ?_
  split_ifs
  · exact le_rfl
  · exact Even.pow_nonneg (by decide) _

theorem process_diagErr_nonneg (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ) :
    0 ≤ diagErr Q S a :=
  Finset.sum_nonneg fun _ _ => Even.pow_nonneg (by decide) _

theorem process_potential_nonneg (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ) :
    0 ≤ potential Q S a :=
  add_nonneg (process_diagErr_nonneg Q S a) (process_offErr_nonneg Q)

theorem process_le_potential {Q : Matrix (Fin N) (Fin N) ℝ} {S : Finset (Fin N)} {a : ℝ} (hγ : 0 ≤ γ)
    (h : ¬ ∀ i ∈ S, |Q i i - a| < γ) : γ ^ 16 ≤ potential Q S a := by
  push Not at h
  obtain ⟨i, hiS, hi⟩ := h
  have h16 : Even 16 := by decide
  calc γ ^ 16 ≤ |Q i i - a| ^ 16 := pow_le_pow_left₀ hγ hi 16
    _ = (Q i i - a) ^ 16 := h16.pow_abs _
    _ ≤ diagErr Q S a :=
        Finset.single_le_sum (f := fun j => (Q j j - a) ^ 16) (fun _ _ => h16.pow_nonneg _) hiS
    _ ≤ potential Q S a := le_add_of_nonneg_right (process_offErr_nonneg Q)

open scoped Classical in
/-- The potential, replaced by the constant `γ ^ 16` once a diagonal error has reached `γ`. -/
noncomputable def process_phi (P : Matrix (Fin N) (Fin N) ℝ) (r : ℕ) (γ : ℝ) (t : ℕ) (e : Fin t → Fin N) : ℝ :=
  if Good P r γ t e then potential (resid P t e) (active e) (center N r t) else γ ^ 16

theorem process_phi_of_good {e : Fin t → Fin N} (h : Good P r γ t e) :
    process_phi P r γ t e = potential (resid P t e) (active e) (center N r t) := by
  classical
  unfold process_phi
  exact ite_cond_eq_true _ _ (eq_true h)

theorem process_phi_of_not_good {e : Fin t → Fin N} (h : ¬ Good P r γ t e) : process_phi P r γ t e = γ ^ 16 := by
  classical
  unfold process_phi
  exact ite_cond_eq_false _ _ (eq_false h)

theorem process_phi_nonneg (hγ : 0 ≤ γ) (e : Fin t → Fin N) : 0 ≤ process_phi P r γ t e := by
  by_cases h : Good P r γ t e
  · rw [process_phi_of_good h]
    exact process_potential_nonneg _ _ _
  · rw [process_phi_of_not_good h]
    exact pow_nonneg hγ _

/-- The sum over the next deleted coordinate, for any ordered choice of the earlier ones. -/
theorem process_sum_step {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (a : ℝ),
      Q.IsSymm → IsIdempotentElem Q → (∀ i ∉ S, ∀ h, Q i h = 0) → 2 ≤ S.card → 2 * γ ≤ a → a ≤ 1 →
      (∀ i ∈ S, |Q i i - a| < γ) →
      ∑ l ∈ S, potential (elim Q l) (S.erase l) (a - (1 - a) / ((S.card : ℝ) - 1)) ≤
        ((S.card : ℝ) + A) * potential Q S a + A / (S.card : ℝ) ^ 7)
    (hγ : 0 < γ) (hs : P.IsSymm) (hi : IsIdempotentElem P) (hr : r ≤ N) (ht : t + 2 ≤ N)
    (hcen : ∀ s ≤ t, 2 * γ ≤ center N r s) (e : Fin t ↪ Fin N) :
    ∑ l ∈ Finset.univ \ Finset.univ.image e, process_phi P r γ (t + 1) (Fin.snoc (α := fun _ => Fin N) e l) ≤
      (((N : ℝ) - t) + A) * process_phi P r γ t e + A / ((N : ℝ) - t) ^ 7 := by
  have hS : (active (e : Fin t → Fin N)).card = N - t := by
    rw [active, card_compl_image, Fintype.card_fin]
  have hSr : ((active (e : Fin t → Fin N)).card : ℝ) = (N : ℝ) - t := by
    rw [hS, Nat.cast_sub (by omega)]
  change ∑ l ∈ active (e : Fin t → Fin N), process_phi P r γ (t + 1) (Fin.snoc (α := fun _ => Fin N) e l) ≤ _
  have hj : (0 : ℝ) ≤ (N : ℝ) - t := by
    rw [← hSr]
    exact Nat.cast_nonneg _
  by_cases hg : Good P r γ t e
  · obtain ⟨h1, h2, h3⟩ := resid_spec hs hi hγ e.injective (fun s hs' => hcen s hs'.le) hg
    have h := hstep N (resid P t e) (active (e : Fin t → Fin N)) (center N r t) h1 h2 h3 (by omega)
      (hcen t le_rfl) (process_center_le_one hr (by omega)) (process_good_diag hg)
    rw [hSr] at h
    rw [process_phi_of_good hg]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) h
    rw [← process_center_succ (by omega)]
    by_cases hg' : Good P r γ (t + 1) (Fin.snoc (α := fun _ => Fin N) e l)
    · rw [process_phi_of_good hg', process_resid_snoc, process_active_snoc]
    · rw [process_phi_of_not_good hg']
      exact process_le_potential hγ.le fun hall => hg' ((process_good_snoc _ _).2 ⟨hg, hall⟩)
  · have hl : ∀ l ∈ active (e : Fin t → Fin N),
        process_phi P r γ (t + 1) (Fin.snoc (α := fun _ => Fin N) e l) = γ ^ 16 := fun l _ =>
      process_phi_of_not_good fun hg' => hg ((process_good_snoc _ _).1 hg').1
    rw [Finset.sum_congr rfl hl, Finset.sum_const, nsmul_eq_mul, hSr, process_phi_of_not_good hg]
    have h16 : (0 : ℝ) ≤ γ ^ 16 := pow_nonneg hγ.le _
    have h1 : ((N : ℝ) - t) * γ ^ 16 ≤ (((N : ℝ) - t) + A) * γ ^ 16 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) h16
    have h2 : 0 ≤ A / ((N : ℝ) - t) ^ 7 := div_nonneg hA (pow_nonneg hj _)
    linarith

/-- The recursion for the sums over all ordered choices, solved. -/
theorem process_recursion {S n j : ℕ → ℝ} {A x y S0 : ℝ} {k : ℕ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hS0 : 0 ≤ S0) (h0 : S 0 ≤ n 0 * S0) (hn : ∀ t ≤ k, 0 ≤ n t) (hns : ∀ t < k, n (t + 1) = n t * j t)
    (hj : ∀ t < k, 0 < j t) (hAx : ∀ t < k, A / j t ≤ x) (hAy : ∀ t < k, A / j t ^ 8 ≤ y)
    (hstep : ∀ t < k, S (t + 1) ≤ (j t + A) * S t + A / j t ^ 7 * n t) :
    ∀ t ≤ k, S t ≤ n t * ((1 + x) ^ t * (S0 + t * y)) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using h0
  | succ t ih =>
    intro ht
    have htk : t < k := by omega
    have hIH := ih htk.le
    have hjt := hj t htk
    have hnt := hn t htk.le
    have h1x : (1 : ℝ) ≤ 1 + x := by linarith
    have h1x0 : (0 : ℝ) ≤ 1 + x := by linarith
    have hU : 0 ≤ (1 + x) ^ t * (S0 + t * y) :=
      mul_nonneg (pow_nonneg h1x0 _) (add_nonneg hS0 (mul_nonneg (Nat.cast_nonneg _) hy))
    generalize hUd : (1 + x) ^ t * (S0 + t * y) = U at hIH hU
    have hjA : j t + A ≤ j t * (1 + x) := by
      have h := (div_le_iff₀ hjt).1 (hAx t htk)
      linarith
    have hA7 : A / j t ^ 7 ≤ j t * y := by
      have h : A / j t ^ 7 = j t * (A / j t ^ 8) := by
        have hne := hjt.ne'
        field_simp
      rw [h]
      exact mul_le_mul_of_nonneg_left (hAy t htk) hjt.le
    have hnext : (1 + x) * U + y ≤ (1 + x) ^ (t + 1) * (S0 + ((t + 1 : ℕ) : ℝ) * y) := by
      have h : (1 + x) ^ (t + 1) * (S0 + ((t + 1 : ℕ) : ℝ) * y) = (1 + x) * U + (1 + x) ^ (t + 1) * y := by
        rw [← hUd]
        push_cast
        ring
      have h' : y ≤ (1 + x) ^ (t + 1) * y := le_mul_of_one_le_left hy (one_le_pow₀ h1x)
      linarith
    have hjA0 : 0 ≤ j t + A := by linarith
    calc S (t + 1) ≤ (j t + A) * S t + A / j t ^ 7 * n t := hstep t htk
      _ ≤ (j t * (1 + x)) * (n t * U) + (j t * y) * n t :=
          add_le_add ((mul_le_mul_of_nonneg_left hIH hjA0).trans
            (mul_le_mul_of_nonneg_right hjA (mul_nonneg hnt hU))) (mul_le_mul_of_nonneg_right hA7 hnt)
      _ = n (t + 1) * ((1 + x) * U + y) := by
          rw [hns t htk]
          ring
      _ ≤ n (t + 1) * ((1 + x) ^ (t + 1) * (S0 + ((t + 1 : ℕ) : ℝ) * y)) :=
          mul_le_mul_of_nonneg_left hnext (hn (t + 1) ht)

/-- The potential before any deletion. -/
theorem process_start {C : ℝ} (hN : 0 < N) (hs : P.IsSymm) (hi : IsIdempotentElem P)
    (hent : ∀ i j, |P i j - (if i = j then (r : ℝ) / N else 0)| ≤ C * (N : ℝ) ^ (-(1 / 5) : ℝ)) :
    potential P Finset.univ ((r : ℝ) / N) ≤ 2 * C ^ 16 * (N : ℝ) ^ (-(11 / 5) : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h16 : Even 16 := by decide
  have hM : (C * (N : ℝ) ^ (-(1 / 5) : ℝ)) ^ 16 * N = C ^ 16 * (N : ℝ) ^ (-(11 / 5) : ℝ) := by
    have h : ((N : ℝ) ^ (-(1 / 5) : ℝ)) ^ 16 * N = (N : ℝ) ^ (-(11 / 5) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le, ← Real.rpow_add_one hN'.ne']
      norm_num
    rw [mul_pow, mul_assoc, h]
  generalize hMd : C * (N : ℝ) ^ (-(1 / 5) : ℝ) = M at hM hent
  have hM16 : 0 ≤ M ^ 16 := h16.pow_nonneg _
  have hpow : ∀ z : ℝ, |z| ≤ M → z ^ 16 ≤ M ^ 16 := fun z hz => by
    rw [← h16.pow_abs z]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 16
  have hdiag : diagErr P Finset.univ ((r : ℝ) / N) ≤ M ^ 16 * N := by
    have h : diagErr P Finset.univ ((r : ℝ) / N) ≤ ∑ _i : Fin N, M ^ 16 :=
      Finset.sum_le_sum fun i _ => hpow _ (by simpa using hent i i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h
    exact h
  have hoff : offErr P ≤ M ^ 16 * N := by
    have h1 : offErr P ≤ ∑ i, ∑ h, M ^ 16 * P i h ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_
      split_ifs with hih
      · exact mul_nonneg hM16 (sq_nonneg _)
      · have hz : |P i h| ≤ M := by
          have h' := hent i h
          rwa [ite_cond_eq_false _ _ (eq_false hih), sub_zero] at h'
        have h18 : P i h ^ 18 = P i h ^ 16 * P i h ^ 2 := by rw [← pow_add]
        rw [h18]
        exact mul_le_mul_of_nonneg_right (hpow _ hz) (sq_nonneg _)
    have h2 : ∑ i, ∑ h, M ^ 16 * P i h ^ 2 ≤ ∑ _i : Fin N, M ^ 16 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, sum_row_sq hs hi i]
      exact mul_le_of_le_one_right hM16 (diag_le_one hs hi i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  unfold potential
  rw [mul_assoc, ← hM]
  linarith

open scoped Classical in
/-- The ordered choices along which some diagonal error reaches `c / 2` are at most a fraction
`B N ^ (-11/5)` of all, with `B` depending on `C` and `c` only. The rank enters only through `r ≤ N`. -/
theorem card_not_good_le (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, ∀ (N r k : ℕ) (P : Matrix (Fin N) (Fin N) ℝ),
      0 < N → P.IsSymm → IsIdempotentElem P → r ≤ N →
      (∀ i j, |P i j - (if i = j then (r : ℝ) / N else 0)| ≤ C * (N : ℝ) ^ (-(1 / 5) : ℝ)) →
      c * N ≤ (r : ℝ) - k →
      ((Finset.univ.filter fun e : Fin k ↪ Fin N => ¬ Good P r (c / 2) k e).card : ℝ) ≤
        B * (N : ℝ) ^ (-(11 / 5) : ℝ) * (Fintype.card (Fin k ↪ Fin N) : ℝ) := by
  have hγ : 0 < c / 2 := by positivity
  obtain ⟨A, hA, hstep⟩ := one_step hγ
  refine ⟨Real.exp (A / c) * (2 * C ^ 16 + A / c ^ 8) / (c / 2) ^ 16, ?_⟩
  intro N r k P hN hs hi hr hent hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcN : 0 < c * (N : ℝ) := mul_pos hc hN'
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast hr
  have hkN : k < N := by
    have h : (k : ℝ) < N := by linarith
    exact_mod_cast h
  have hcen : ∀ s ≤ k, 2 * (c / 2) ≤ center N r s := fun s hsk => by
    have h := le_center hc hN hr hk hsk
    linarith
  have hsize : ∀ t < k, c * (N : ℝ) ≤ (N : ℝ) - t := fun t ht => by
    have htk : (t : ℝ) ≤ k := by exact_mod_cast ht.le
    linarith
  have hx : 0 ≤ A / (c * N) := div_nonneg hA hcN.le
  have hy : 0 ≤ A / (c * N) ^ 8 := div_nonneg hA (pow_nonneg hcN.le _)
  generalize hS0d : 2 * C ^ 16 * (N : ℝ) ^ (-(11 / 5) : ℝ) = S0
  have hS0 : 0 ≤ S0 := by
    rw [← hS0d]
    have h16 : Even 16 := by decide
    exact mul_nonneg (mul_nonneg zero_le_two (h16.pow_nonneg C)) (Real.rpow_nonneg hN'.le _)
  -- the start
  have h0 : ∑ e : Fin 0 ↪ Fin N, process_phi P r (c / 2) 0 e ≤
      (Fintype.card (Fin 0 ↪ Fin N) : ℝ) * S0 := by
    have h : ∀ e : Fin 0 ↪ Fin N, process_phi P r (c / 2) 0 e ≤ S0 := fun e => by
      have hact : active (e : Fin 0 → Fin N) = Finset.univ := by
        simp [active]
      have hc0 : center N r 0 = (r : ℝ) / N := by
        simp [center]
      have hle : process_phi P r (c / 2) 0 e ≤ potential P Finset.univ ((r : ℝ) / N) := by
        by_cases hg : Good P r (c / 2) 0 e
        · rw [process_phi_of_good hg, hact, hc0]
          exact le_rfl
        · rw [process_phi_of_not_good hg]
          refine process_le_potential hγ.le fun hall => hg ?_
          change ∀ i ∈ active (e : Fin 0 → Fin N), |P i i - center N r 0| < c / 2
          rw [hact, hc0]
          exact hall
      exact hle.trans (hS0d ▸ process_start hN hs hi hent)
    refine (Finset.sum_le_sum fun e _ => h e).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrec := process_recursion (S := fun t => ∑ e : Fin t ↪ Fin N, process_phi P r (c / 2) t e)
    (n := fun t => (Fintype.card (Fin t ↪ Fin N) : ℝ)) (j := fun t => (N : ℝ) - t) (k := k) hA hx hy hS0 h0
    (fun _ _ => Nat.cast_nonneg _)
    (fun t ht => by
      change (Fintype.card (Fin (t + 1) ↪ Fin N) : ℝ) = (Fintype.card (Fin t ↪ Fin N) : ℝ) * ((N : ℝ) - t)
      rw [card_embedding_succ, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub (by omega : t ≤ N)])
    (fun t ht => lt_of_lt_of_le hcN (hsize t ht))
    (fun t ht => div_le_div_of_nonneg_left hA hcN (hsize t ht))
    (fun t ht => div_le_div_of_nonneg_left hA (pow_pos hcN _) (pow_le_pow_left₀ hcN.le (hsize t ht) 8))
    (fun t ht => by
      change ∑ e : Fin (t + 1) ↪ Fin N, process_phi P r (c / 2) (t + 1) e ≤
        (((N : ℝ) - t) + A) * (∑ e : Fin t ↪ Fin N, process_phi P r (c / 2) t e) +
          A / ((N : ℝ) - t) ^ 7 * (Fintype.card (Fin t ↪ Fin N) : ℝ)
      rw [sum_embedding_succ t (fun e => process_phi P r (c / 2) (t + 1) e)]
      refine (Finset.sum_le_sum fun e _ => process_sum_step hA hstep hγ hs hi hr (by omega)
        (fun s hst => hcen s (by omega)) e).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_comm (Fintype.card (Fin t ↪ Fin N) : ℝ)])
    k le_rfl
  -- the end
  have hcount : ((Finset.univ.filter fun e : Fin k ↪ Fin N => ¬ Good P r (c / 2) k e).card : ℝ) * (c / 2) ^ 16 ≤
      ∑ e : Fin k ↪ Fin N, process_phi P r (c / 2) k e := by
    have h : ∑ e ∈ Finset.univ.filter (fun e : Fin k ↪ Fin N => ¬ Good P r (c / 2) k e),
        process_phi P r (c / 2) k e =
          ((Finset.univ.filter fun e : Fin k ↪ Fin N => ¬ Good P r (c / 2) k e).card : ℝ) * (c / 2) ^ 16 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun e he => process_phi_of_not_good (Finset.mem_filter.1 he).2
    rw [← h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e _ _ => process_phi_nonneg hγ.le _
  have hexp : (1 + A / (c * N)) ^ k ≤ Real.exp (A / c) := by
    have h1 : 1 + A / (c * N) ≤ Real.exp (A / (c * N)) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by linarith) h1 k).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h2 : (N : ℝ) * (A / (c * N)) = A / c := by
      have hne := hN'.ne'
      have hne' := hc.ne'
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN.le) hx
  have htail : (k : ℝ) * (A / (c * N) ^ 8) ≤ A / c ^ 8 * (N : ℝ) ^ (-(11 / 5) : ℝ) := by
    have h1 : (N : ℝ) * (A / (c * N) ^ 8) = A / c ^ 8 * (N : ℝ) ^ (-7 : ℝ) := by
      have h7 : (N : ℝ) ^ (-7 : ℝ) = ((N : ℝ) ^ 7)⁻¹ := by
        rw [Real.rpow_neg hN'.le, ← Real.rpow_natCast]
        norm_num
      have hne := hN'.ne'
      have hne' := hc.ne'
      rw [h7]
      field_simp
    have h2 : (N : ℝ) ^ (-7 : ℝ) ≤ (N : ℝ) ^ (-(11 / 5) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hkN.le : (k : ℝ) ≤ N) hy).trans ?_
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (div_nonneg hA (pow_nonneg hc.le _))
  have hU : (1 + A / (c * N)) ^ k * (S0 + k * (A / (c * N) ^ 8)) ≤
      Real.exp (A / c) * ((2 * C ^ 16 + A / c ^ 8) * (N : ℝ) ^ (-(11 / 5) : ℝ)) := by
    refine mul_le_mul hexp ?_ (add_nonneg hS0 (mul_nonneg (Nat.cast_nonneg _) hy)) (Real.exp_pos _).le
    rw [add_mul, hS0d]
    linarith
  have hfinal := hcount.trans (hrec.trans (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)))
  rw [← le_div_iff₀ (pow_pos hγ 16)] at hfinal
  refine hfinal.trans_eq ?_
  ring

end SuccessivePivots

end
