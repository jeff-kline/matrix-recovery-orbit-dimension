module

public import SuccessivePivots.Defs
public import SuccessivePivots.Residual

/-!
# Successive pivots: pivots are ratios of principal minors
-/

@[expose] public section

namespace SuccessivePivots

/-- The remaining matrix is `P` minus a combination of the columns of `P` at the deleted coordinates. -/
theorem minors_exists_coeff {N t : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (e : Fin t → Fin N) :
    ∃ X : Matrix (Fin t) (Fin N) ℝ, ∀ i h, resid P t e i h = P i h - ∑ s, P i (e s) * X s h := by
  induction t with
  | zero => exact ⟨0, fun i h => by simp [resid]⟩
  | succ t ih =>
    obtain ⟨X, hX⟩ := ih (e ∘ Fin.castSucc)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = resid P t (e ∘ Fin.castSucc) := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = e (Fin.last t) := ⟨_, rfl⟩
    obtain ⟨Y, hY1, hY2⟩ : ∃ Y : Matrix (Fin (t + 1)) (Fin N) ℝ,
        (∀ s h, Y (Fin.castSucc s) h = X s h - X s l * Q l h / Q l l) ∧
          ∀ h, Y (Fin.last t) h = Q l h / Q l l :=
      ⟨Matrix.of (Fin.snoc (α := fun _ => Fin N → ℝ) (fun s h => X s h - X s l * Q l h / Q l l)
        (fun h => Q l h / Q l l)), fun s h => by simp, fun h => by simp⟩
    refine ⟨Y, fun i h => ?_⟩
    have hQP : ∀ a b, Q a b = P a b - ∑ s, P a (e (Fin.castSucc s)) * X s b := fun a b => by
      rw [hQ]
      exact hX a b
    have key : ∑ s, P i (e (Fin.castSucc s)) * Y (Fin.castSucc s) h =
        (∑ s, P i (e (Fin.castSucc s)) * X s h) -
          (∑ s, P i (e (Fin.castSucc s)) * X s l) * (Q l h / Q l l) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hY1]
      ring
    have hstep : resid P (t + 1) e i h = Q i h - Q i l * Q l h / Q l l := by
      rw [hQ, hl]
      rfl
    rw [hstep, Fin.sum_univ_castSucc, key, hY2, ← hl, hQP i h, hQP i l]
    ring

/-- The minor grows by the factor equal to the next pivot, when the rows of the remaining matrix at the deleted
coordinates vanish. -/
theorem minors_det_succ {N t : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (e : Fin (t + 1) → Fin N)
    (hzero : ∀ s h, resid P t (e ∘ Fin.castSucc) (e (Fin.castSucc s)) h = 0) :
    (P.submatrix e e).det = (P.submatrix (e ∘ Fin.castSucc) (e ∘ Fin.castSucc)).det *
      resid P t (e ∘ Fin.castSucc) (e (Fin.last t)) (e (Fin.last t)) := by
  obtain ⟨X, hX⟩ := minors_exists_coeff P (e ∘ Fin.castSucc)
  obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin (t + 1) → ℝ,
      (∀ s, c (Fin.castSucc s) = -X s (e (Fin.last t))) ∧ c (Fin.last t) = 1 :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun s => -X s (e (Fin.last t))) 1, fun s => by simp, by simp⟩
  have hcol : ∀ k, (∑ j, c j • (P.submatrix e e) k j) =
      resid P t (e ∘ Fin.castSucc) (e k) (e (Fin.last t)) := by
    intro k
    have h1 : ∑ s, c (Fin.castSucc s) • (P.submatrix e e) k (Fin.castSucc s) =
        -∑ s, P (e k) (e (Fin.castSucc s)) * X s (e (Fin.last t)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hc1, Matrix.submatrix_apply, smul_eq_mul]
      ring
    have h2 := hX (e k) (e (Fin.last t))
    simp only [Function.comp_apply] at h2
    rw [Fin.sum_univ_castSucc, h1, hc2, one_smul, Matrix.submatrix_apply, h2]
    ring
  have hB := Matrix.det_updateCol_sum (P.submatrix e e) (Fin.last t) c
  rw [hc2, one_smul] at hB
  rw [← hB, Matrix.det_succ_column _ (Fin.last t), Finset.sum_eq_single (Fin.last t)]
  · have hsub : ((P.submatrix e e).updateCol (Fin.last t)
          (fun k => ∑ j, c j • (P.submatrix e e) k j)).submatrix Fin.castSucc Fin.castSucc =
        P.submatrix (e ∘ Fin.castSucc) (e ∘ Fin.castSucc) := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne]
      rfl
    rw [Matrix.updateCol_self, hcol, Fin.succAbove_last, hsub, Fin.val_last,
      Even.neg_one_pow ⟨t, rfl⟩, one_mul, mul_comm]
  · intro i _ hi
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Matrix.updateCol_self, hcol, hzero, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Good` passes to every earlier time. -/
theorem minors_good_prefix {N r : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} {k : ℕ} {e : Fin k → Fin N}
    (hg : Good P r γ k e) {t : ℕ} (ht : t ≤ k) : Good P r γ t (e ∘ Fin.castLE ht) := by
  induction k with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact hg
  | succ k ih =>
    rcases ht.eq_or_lt with rfl | h
    · exact hg
    · exact ih hg.1 (by omega)

/-- If all diagonal errors stay below `c / 2` during `k` deletions, the conclusion of Lemma 9 holds. -/
theorem pivotsBounded_of_good {N r k : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : 0 < c) (hs : P.IsSymm)
    (hi : IsIdempotentElem P) (hcen : ∀ t < k, c ≤ center N r t) (e : Fin k ↪ Fin N)
    (hg : Good P r (c / 2) k e) : PivotsBounded P c e := by
  have hγ : 0 < c / 2 := by linarith
  have hcen' : ∀ t < k, 2 * (c / 2) ≤ center N r t := fun t ht => by
    have h := hcen t ht
    linarith
  have step : ∀ (t : ℕ) (ht : t < k), ∃ p : ℝ, c / 2 ≤ p ∧
      minor P e (Nat.succ_le_of_lt ht) = minor P e ht.le * p := by
    intro t ht
    have hinj : Function.Injective (e ∘ Fin.castLE (Nat.succ_le_of_lt ht)) :=
      e.injective.comp (Fin.castLE_injective _)
    have hgt : Good P r (c / 2) t ((e ∘ Fin.castLE (Nat.succ_le_of_lt ht)) ∘ Fin.castSucc) :=
      minors_good_prefix hg ht.le
    have hinj' : Function.Injective ((e ∘ Fin.castLE (Nat.succ_le_of_lt ht)) ∘ Fin.castSucc) :=
      hinj.comp (Fin.castSucc_injective t)
    have hz := (resid_spec hs hi hγ hinj' (fun s hst => hcen' s (hst.trans ht)) hgt).2.2
    refine ⟨_, (lt_pivot hinj (hcen' t ht) hgt).le, minors_det_succ P _ fun s h => hz _ (fun hmem => ?_) h⟩
    exact (Finset.mem_sdiff.1 hmem).2 (Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩)
  have low : ∀ (t : ℕ) (ht : t ≤ k), (c / 2) ^ t ≤ minor P e ht := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [pow_zero]
      exact le_of_eq Matrix.det_fin_zero.symm
    | succ t ih =>
      intro ht
      have htk : t < k := by omega
      obtain ⟨p, hp, heq⟩ := step t htk
      have h1 := ih htk.le
      rw [show minor P e ht = minor P e htk.le * p from heq, pow_succ]
      exact mul_le_mul h1 hp hγ.le ((pow_nonneg hγ.le t).trans h1)
  have pos : ∀ (t : ℕ) (ht : t ≤ k), 0 < minor P e ht := fun t ht => (pow_pos hγ t).trans_le (low t ht)
  refine ⟨fun t ht => ⟨pos t ht.le, ?_⟩, low k le_rfl, ?_⟩
  · obtain ⟨p, hp, heq⟩ := step t ht
    rw [heq, mul_div_cancel_left₀ _ (pos t ht.le).ne']
    exact hp
  · have hP : P.PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self P
      have hH : P.conjTranspose = P := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hs
      rwa [hH, hi.eq] at h
    exact (hP.submatrix e).posDef_iff_det_ne_zero.2 (pos k le_rfl).ne'

end SuccessivePivots

end
