module

public import OrthogonalCompletion.SetSample
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Determinants of positive semidefinite matrices, and Lemma 9 for minors

The determinant is monotone on positive semidefinite matrices. Lemma 9, stated for sets: for most sets the principal
minor is at least `(c / 2) ^ k`.
-/

@[expose] public section

namespace OrthogonalCompletion

theorem fma_one_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n] {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    1 ≤ (1 + D).det := by
  have hH := hD.isHermitian
  have key : 1 + D = Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
      (1 + Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
    rw [map_add, map_one, ← hH.spectral_theorem]
  rw [key, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2, Matrix.det_one, one_mul, ← Matrix.diagonal_one, Matrix.diagonal_add,
    Matrix.det_diagonal]
  refine Finset.one_le_prod₀ fun i _ => ?_
  have := hD.eigenvalues_nonneg i
  simpa using this

theorem fma_factor {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n ℝ} (hE : E.PosSemidef) :
    ∃ B : Matrix n n ℝ, E = B * B.conjTranspose := by
  have hH := hE.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)), ?_⟩
  have hd : Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
      (Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))).conjTranspose =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hE.eigenvalues_nonneg i)]
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, ← hd]
  rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem fma_det_le {n : Type*} [Fintype n] [DecidableEq n] {A G : Matrix n n ℝ} (hA : A.PosSemidef)
    (hGA : (G - A).PosSemidef) : A.det ≤ G.det := by
  have hG : G.PosSemidef := by
    have h := hGA.add hA
    rwa [sub_add_cancel] at h
  by_cases h0 : A.det = 0
  · rw [h0]
    exact hG.det_nonneg
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h0
  obtain ⟨B, hB⟩ := fma_factor hA.inv
  have h1 : G = A * (1 + B * (B.conjTranspose * (G - A))) := by
    rw [← Matrix.mul_assoc B, ← hB, mul_add, mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hu, add_sub_cancel]
  have h2 : 1 ≤ (1 + B.conjTranspose * (G - A) * B).det :=
    fma_one_le_det_one_add (hGA.conjTranspose_mul_mul_same B)
  calc A.det = A.det * 1 := (mul_one _).symm
    _ ≤ A.det * (1 + B.conjTranspose * (G - A) * B).det := mul_le_mul_of_nonneg_left h2 hA.det_nonneg
    _ = G.det := by
        conv_rhs => rw [h1]
        rw [Matrix.det_mul, Matrix.det_one_add_mul_comm B]

/-- The determinant of the compression to the range of an ordered choice. -/
theorem fma_det_range {α : Type} [DecidableEq α] {k : ℕ} (P : Matrix α α ℝ) (e : Fin k ↪ α) :
    (P.submatrix (Subtype.val : ↥(Finset.univ.map e) → α) Subtype.val).det = (P.submatrix e e).det := by
  let g : Fin k → ↥(Finset.univ.map e) := fun i => ⟨e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hg : Function.Bijective g := ⟨fun i j h => e.injective (congrArg Subtype.val h), fun s => by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 s.2
    exact ⟨a, Subtype.ext ha⟩⟩
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg) _).symm

open scoped Classical in
/-- `card_not_posDef_le` with the minor in place of positive definiteness. -/
theorem fma_card_not_det_le (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r k : ℕ) (P : Matrix ι ι ℝ),
      P.IsSymm → IsIdempotentElem P → P.rank = r →
      (∀ i j, |P i j - (if i = j then (r : ℝ) / (Fintype.card ι : ℝ) else 0)| ≤
        C * (Fintype.card ι : ℝ) ^ (-(1 / 5) : ℝ)) →
      c * (Fintype.card ι : ℝ) ≤ (r : ℝ) - k →
      (((Finset.powersetCard k (Finset.univ : Finset ι)).filter fun S : Finset ι =>
          ¬ (c / 2) ^ k ≤ (P.submatrix (Subtype.val : S → ι) Subtype.val).det).card : ℝ) ≤
        B * (Fintype.card ι : ℝ) ^ (-(11 / 5) : ℝ) * ((Fintype.card ι).choose k : ℝ) := by
  obtain ⟨B, hB⟩ := SuccessivePivots.successive_pivots C c hc
  refine ⟨max B 0, le_max_right _ _, fun ι _ _ r k P hs hi hr hent hk => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card ι = N := ⟨_, rfl⟩
  have hrN : r ≤ N := by
    have h := P.rank_le_card_width
    rwa [hr, hN] at h
  rw [hN] at hent hk ⊢
  have hkN : k ≤ N := by
    have h1 : (r : ℝ) ≤ N := by exact_mod_cast hrN
    have h2 : 0 ≤ c * (N : ℝ) := by positivity
    have h3 : (k : ℝ) ≤ N := by linarith
    exact_mod_cast h3
  -- transport to `Fin N`
  obtain ⟨φ, -⟩ : ∃ φ : Fin N ≃ ι, φ = φ := ⟨(Fintype.equivFinOfCardEq hN).symm, rfl⟩
  have hQi : IsIdempotentElem (P.submatrix φ φ) := by
    change P.submatrix φ φ * P.submatrix φ φ = P.submatrix φ φ
    rw [Matrix.submatrix_mul_equiv, hi.eq]
  have hQr : (P.submatrix φ φ).rank = r := by rw [Matrix.rank_submatrix, hr]
  have hQe : ∀ i j, |P.submatrix φ φ i j - (if i = j then (r : ℝ) / N else 0)| ≤
      C * (N : ℝ) ^ (-(1 / 5) : ℝ) := fun i j => by
    have h := hent (φ i) (φ j)
    simp only [φ.injective.eq_iff] at h
    exact h
  have hfail := hB N r k (P.submatrix φ φ) (hs.submatrix φ) hQi hQr hQe hk
  have hemb : (Fintype.card (Fin k ↪ Fin N) : ℝ) = (k.factorial : ℝ) * (N.choose k : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hcho : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  unfold SuccessivePivots.failureProbability at hfail
  rw [div_le_iff₀ (by rw [hemb]; positivity), hemb] at hfail
  -- count ordered choices instead of sets
  have h1 := card_sets_mul_factorial_le (α := ι) k fun S =>
    ¬ (c / 2) ^ k ≤ (P.submatrix (Subtype.val : S → ι) Subtype.val).det
  have h2 : (Finset.univ.filter fun e : Fin k ↪ ι => ¬ (c / 2) ^ k ≤ (P.submatrix
        (Subtype.val : ↥(Finset.univ.map e) → ι) Subtype.val).det).card ≤
      (Finset.univ.filter fun e : Fin k ↪ Fin N =>
        ¬ SuccessivePivots.PivotsBounded (P.submatrix φ φ) c e).card := by
    refine Finset.card_le_card_of_injOn (fun e => e.trans φ.symm.toEmbedding) (fun e he => ?_) fun e _ f _ h => ?_
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hgood => ?_⟩)
      refine (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2 ?_
      have h3 := hgood.2.1
      have h4 : SuccessivePivots.minor (P.submatrix φ φ) (e.trans φ.symm.toEmbedding) le_rfl =
          (P.submatrix e e).det := by
        unfold SuccessivePivots.minor
        congr 1
        ext i j
        change P (φ (φ.symm (e i))) (φ (φ.symm (e j))) = P (e i) (e j)
        simp only [Equiv.apply_symm_apply]
      rw [h4] at h3
      rwa [fma_det_range]
    · exact DFunLike.ext _ _ fun i => φ.symm.injective (DFunLike.congr_fun h i)
  have h5 := (Nat.cast_le (α := ℝ)).2 (h1.trans h2)
  rw [Nat.cast_mul] at h5
  have hx : (0 : ℝ) ≤ (N : ℝ) ^ (-(11 / 5) : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hfac
  calc _ ≤ B * (N : ℝ) ^ (-(11 / 5) : ℝ) * ((k.factorial : ℝ) * (N.choose k : ℝ)) := h5.trans hfail
    _ ≤ max B 0 * (N : ℝ) ^ (-(11 / 5) : ℝ) * ((k.factorial : ℝ) * (N.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) (by positivity)
    _ = _ := by ring

end OrthogonalCompletion

end
