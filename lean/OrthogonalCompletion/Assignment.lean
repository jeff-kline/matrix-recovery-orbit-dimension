module

public import OrthogonalCompletion.FlatBlocks
public import OrthogonalCompletion.ExactCount

/-!
# Colors are assigned to the groups of equal singular values

Every group of equal singular values receives whole colors, except for two positions that are kept free. If there are
many colors, the blocks obtained in this way lose only a small proportion of the dimension.
-/

@[expose] public section

namespace OrthogonalCompletion

/-- The labels `g` and the map `ι` place the columns with used colors at positions of the list `s`: columns of one block
go to equal numbers, different blocks to different numbers, and the special block to zeros. For every used label `l`
there are two further positions `r₁ l` and `r₂ l` with the same number, which are not taken. -/
structure Assignment {n q K : ℕ} (s : Fin n → ℝ) (f : Fin q → Fin K) (g : Fin K → ℕ) (ι : Fin q → Fin n)
    (r₁ r₂ : ℕ → Fin n) : Prop where
  inj : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → ι x = ι y → x = y
  value : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → (s (ι x) = s (ι y) ↔ g (f x) = g (f y))
  special : ∀ x, g (f x) = 1 → s (ι x) = 0
  first : ∀ x, g (f x) ≠ 0 → s (r₁ (g (f x))) = s (ι x)
  second : ∀ x, g (f x) ≠ 0 → s (r₂ (g (f x))) = s (ι x)
  distinct : ∀ x, g (f x) ≠ 0 → r₁ (g (f x)) ≠ r₂ (g (f x))
  free : ∀ x y, g (f x) ≠ 0 → g (f y) ≠ 0 → r₁ (g (f x)) ≠ ι y ∧ r₂ (g (f x)) ≠ ι y

theorem asg_half {α : Type*} [LinearOrder α] (B : Finset α) :
    B.card * B.card ≤ 2 * ((B ×ˢ B).filter fun p : α × α => p.1 ≤ p.2).card := by
  have h : B ×ˢ B ⊆ ((B ×ˢ B).filter fun p : α × α => p.1 ≤ p.2) ∪
      (((B ×ˢ B).filter fun p : α × α => p.1 ≤ p.2).image Prod.swap) := by
    intro p hp
    rw [Finset.mem_union]
    rcases le_total p.1 p.2 with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨hp, h⟩)
    · refine Or.inr (Finset.mem_image.2 ⟨p.swap, Finset.mem_filter.2 ⟨?_, h⟩, Prod.swap_swap p⟩)
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact Finset.mem_product.2 ⟨h2, h1⟩
  have h1 := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Finset.card_product] at h1
  have h2 := Finset.card_image_le (s := (B ×ˢ B).filter fun p : α × α => p.1 ≤ p.2) (f := Prod.swap)
  omega

/-- The columns of one block can be placed at positions of one value, away from two chosen positions. -/
theorem asg_place {n q : ℕ} (P : Finset (Fin n)) (B : Finset (Fin q)) (d : Fin n) (h : B.Nonempty → B.card + 2 ≤ P.card) :
    ∃ (r₁ r₂ : Fin n) (I : Fin q → Fin n), B.Nonempty → r₁ ∈ P ∧ r₂ ∈ P ∧ r₁ ≠ r₂ ∧
      Set.InjOn I B ∧ ∀ j ∈ B, I j ∈ P ∧ r₁ ≠ I j ∧ r₂ ≠ I j := by
  by_cases hB : B.Nonempty
  swap
  · exact ⟨d, d, fun _ => d, fun t => absurd t hB⟩
  have hc := h hB
  obtain ⟨r₁, h1, r₂, h2, h12⟩ := Finset.one_lt_card.1 (show 1 < P.card by omega)
  have h3 : ((P.erase r₁).erase r₂).card = P.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, h2⟩), Finset.card_erase_of_mem h1]
    omega
  obtain ⟨e⟩ : Nonempty (B ↪ ((P.erase r₁).erase r₂ : Finset (Fin n))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_coe, Fintype.card_coe, h3]
    omega
  obtain ⟨I, hI⟩ : ∃ I : Fin q → Fin n, ∀ j (hj : j ∈ B), I j = (e ⟨j, hj⟩).1 := by
    refine ⟨fun j => if hj : j ∈ B then (e ⟨j, hj⟩).1 else d, fun j hj => ?_⟩
    simp only [hj, ↓reduceDIte]
  refine ⟨r₁, r₂, I, fun _ => ⟨h1, h2, h12, fun x hx y hy hxy => ?_, fun j hj => ?_⟩⟩
  · rw [hI x hx, hI y hy] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · rw [hI j hj]
    have h4 := Finset.mem_erase.1 (e ⟨j, hj⟩).2
    have h5 := Finset.mem_erase.1 h4.2
    exact ⟨h5.2, h5.1.symm, h4.1.symm⟩

/-- With enough colors, almost the whole codimension `n ^ 2 - D` is available in blocks. -/
theorem exists_assignment (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ f : Fin (n - 2) → Fin K,
      (∀ c, |((Finset.univ.filter fun j => f j = c).card : ℝ) - n / K| ≤ n * (n : ℝ) ^ (-(2 / 5) : ℝ)) →
      ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → ∃ (g : Fin K → ℕ) (ι : Fin (n - 2) → Fin n) (r₁ r₂ : ℕ → Fin n),
        Assignment s f g ι r₁ r₂ ∧ (n : ℝ) ^ 2 - exactCount s - δ * (n : ℝ) ^ 2 ≤ blockDim f g := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈4 / δ⌉₊ := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKdef]
    exact Nat.ceil_pos.2 (by positivity)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKδ : 4 ≤ δ * K := by
    have h := Nat.le_ceil (4 / δ)
    rw [← hKdef, div_le_iff₀ hδ, mul_comm] at h
    exact h
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (δ / 2 / (7 + 4 * K)) (1 / (2 * K)) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    exact lt_min (by positivity) (by positivity)
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 / 5) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (htend.eventually (ge_mem_nhds hε))
  refine ⟨K, hK, max n₁ 3, fun n hn f hf s hs => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (n : ℝ) ^ (-(2 / 5) : ℝ) := ⟨_, rfl⟩
  have hηε : η ≤ ε := by
    rw [hη]
    exact hn₁ n ((le_max_left _ _).trans hn)
  have hη0 : 0 ≤ η := by
    rw [hη]
    positivity
  have hinv : 1 ≤ (n : ℝ) * η := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith)
      (show (-1 : ℝ) ≤ -(2 / 5) by norm_num)
    rw [Real.rpow_neg_one, ← hη] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    rwa [mul_inv_cancel₀ hn0.ne'] at h2
  have hη1 : (7 + 4 * (K : ℝ)) * η ≤ δ / 2 := by
    have h := hηε.trans (hεdef ▸ min_le_left _ _)
    rw [le_div_iff₀ (by positivity), mul_comm] at h
    exact h
  have hη2 : 2 * (K : ℝ) * η ≤ 1 := by
    have h := hηε.trans (hεdef ▸ min_le_right _ _)
    rw [le_div_iff₀ (by positivity), mul_comm] at h
    exact h
  simp only [← hη] at hf
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = n / K + n * η := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = n / K - n * η := ⟨_, rfl⟩
  have hh0 : 0 < h := by
    have h1 : (0 : ℝ) < n / K := div_pos hn0 hKr
    have h2 : 0 ≤ (n : ℝ) * η := mul_nonneg hn0.le hη0
    rw [hh]
    linarith
  obtain ⟨V, hV⟩ : ∃ V : Finset ℝ, V = Finset.univ.image s := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : V → ℕ, m = fun t => valueCount s t.1 := ⟨_, rfl⟩
  have hmsum : ∑ t : V, m t = n := by
    simp only [hm]
    rw [Finset.sum_coe_sort V (fun v => valueCount s v), hV]
    have h1 := Finset.card_eq_sum_card_image s Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hmsumr : ∑ t : V, (m t : ℝ) = n := by exact_mod_cast hmsum
  have hmn : ∀ t : V, (m t : ℝ) ≤ n := fun t => by
    rw [← hmsumr]
    exact Finset.single_le_sum (f := fun t : V => (m t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ t)
  obtain ⟨c, hc⟩ : ∃ c : V → ℕ, c = fun t => ⌊((m t : ℝ) - 2) / h⌋₊ := ⟨_, rfl⟩
  have hcK : ∑ t : V, c t ≤ K := by
    have h1 : ∀ t : V, (c t : ℝ) ≤ (m t : ℝ) / h := fun t => by
      have h2 : ((m t : ℝ) - 2) / h ≤ (m t : ℝ) / h := div_le_div_of_nonneg_right (by linarith) hh0.le
      simp only [hc]
      exact (Nat.cast_le.2 (Nat.floor_le_floor h2)).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hh0.le))
    have h3 : ∑ t : V, (c t : ℝ) ≤ K := by
      refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
      rw [← Finset.sum_div, hmsumr, div_le_iff₀ hh0, hh, mul_add, mul_div_cancel₀ _ hKr.ne']
      exact le_add_of_nonneg_right (mul_nonneg hKr.le (mul_nonneg hn0.le hη0))
    exact_mod_cast h3
  obtain ⟨e⟩ : Nonempty ((Σ t : V, Fin (c t)) ↪ Fin K) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa only [Fintype.card_fin] using hcK
  obtain ⟨lab, hlab⟩ : ∃ lab : V → ℕ, lab = fun t => if t.1 = 0 then 1 else 2 + (Fintype.equivFin V t).1 := ⟨_, rfl⟩
  have hlabi : Function.Injective lab := by
    intro a b hab
    simp only [hlab] at hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp only [ha, hb, ↓reduceIte] at hab
    · exact Subtype.ext (ha.trans hb.symm)
    · omega
    · omega
    · exact (Fintype.equivFin V).injective (Fin.ext (by omega))
  have hlab0 : ∀ t, lab t ≠ 0 := fun t => by
    simp only [hlab]
    split <;> omega
  have hlab1 : ∀ t, lab t = 1 → t.1 = 0 := fun t ht => by
    by_contra h0
    simp only [hlab, h0, ↓reduceIte] at ht
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin K → ℕ, g = Function.extend e (fun x => lab x.1) 0 := ⟨_, rfl⟩
  have hge : ∀ x, g (e x) = lab x.1 := fun x => by
    rw [hg, e.injective.extend_apply]
  have hgne : ∀ k, g k ≠ 0 → ∃ x, e x = k := fun k hk => by
    by_contra h0
    rw [hg, Function.extend_apply' _ _ _ h0] at hk
    exact hk rfl
  obtain ⟨B, hB⟩ : ∃ B : V → Finset (Fin (n - 2)), B = fun t => Finset.univ.filter fun j => g (f j) = lab t :=
    ⟨_, rfl⟩
  have hBm : ∀ t j, j ∈ B t ↔ g (f j) = lab t := fun t j => by
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
  have hBcard : ∀ t, (B t).card = ∑ i : Fin (c t), (Finset.univ.filter fun j => f j = e ⟨t, i⟩).card := by
    intro t
    have h1 : B t = Finset.univ.biUnion fun i : Fin (c t) => Finset.univ.filter fun j => f j = e ⟨t, i⟩ := by
      ext j
      simp only [hBm, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hj
        obtain ⟨⟨t', i⟩, hx⟩ := hgne (f j) (hj ▸ hlab0 t)
        rw [← hx, hge] at hj
        obtain rfl := hlabi hj
        exact ⟨i, hx.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi, hge]
    rw [h1, Finset.card_biUnion]
    intro a _ b _ hab
    refine Finset.disjoint_left.2 fun j ha hb => hab ?_
    have h2 := e.injective ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
    exact eq_of_heq (Sigma.mk.inj h2).2
  have hup : ∀ t, ((B t).card : ℝ) ≤ c t * h := by
    intro t
    have h1 : ∀ i : Fin (c t), ((Finset.univ.filter fun j => f j = e ⟨t, i⟩).card : ℝ) ≤ h := fun i => by
      have h2 := (abs_le.1 (hf (e ⟨t, i⟩))).2
      rw [hh]
      linarith
    rw [hBcard, Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdown : ∀ t, (c t : ℝ) * lo ≤ (B t).card := by
    intro t
    have h1 : ∀ i : Fin (c t), lo ≤ ((Finset.univ.filter fun j => f j = e ⟨t, i⟩).card : ℝ) := fun i => by
      have h2 := (abs_le.1 (hf (e ⟨t, i⟩))).1
      rw [hlo]
      linarith
    rw [hBcard, Nat.cast_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h1 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨P, hP⟩ : ∃ P : V → Finset (Fin n), P = fun t => Finset.univ.filter fun i => s i = t.1 := ⟨_, rfl⟩
  have hPm : ∀ t i, i ∈ P t ↔ s i = t.1 := fun t i => by
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and]
  have hPc : ∀ t, (P t).card = m t := fun t => by
    simp only [hP, hm, valueCount]
  have hfit : ∀ t, (B t).Nonempty → (B t).card + 2 ≤ (P t).card := by
    intro t ht
    have h1 : 0 < c t := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have h2 := hBcard t
      have : IsEmpty (Fin (c t)) := by
        rw [h0]
        infer_instance
      rw [Fintype.sum_empty] at h2
      exact ht.card_pos.ne' h2
    have h3 : 0 ≤ ((m t : ℝ) - 2) / h := by
      by_contra h4
      have h5 : c t = 0 := by
        simp only [hc]
        exact Nat.floor_of_nonpos (not_le.1 h4).le
      omega
    have h6 : (c t : ℝ) ≤ ((m t : ℝ) - 2) / h := by
      simp only [hc]
      exact Nat.floor_le h3
    rw [le_div_iff₀ hh0] at h6
    have h7 : ((B t).card : ℝ) + 2 ≤ m t := by linarith [hup t]
    rw [hPc]
    exact_mod_cast h7
  have d0 : Fin n := ⟨0, by omega⟩
  choose R₁ R₂ I hI using fun t => asg_place (P t) (B t) d0 (hfit t)
  obtain ⟨ι, hι⟩ : ∃ ι : Fin (n - 2) → Fin n,
      ι = fun j => Function.extend lab (fun t => I t j) (fun _ => d0) (g (f j)) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℕ → Fin n, r = Function.extend lab R₁ fun _ => d0 := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : ℕ → Fin n, r = Function.extend lab R₂ fun _ => d0 := ⟨_, rfl⟩
  have hused : ∀ j, g (f j) ≠ 0 → ∃ t, g (f j) = lab t ∧ j ∈ B t ∧ ι j = I t j ∧ s (ι j) = t.1 ∧
      r₁ (g (f j)) = R₁ t ∧ r₂ (g (f j)) = R₂ t := by
    intro j hj
    obtain ⟨x, hx⟩ := hgne (f j) hj
    have h1 : g (f j) = lab x.1 := by rw [← hx, hge]
    have h2 : j ∈ B x.1 := (hBm _ _).2 h1
    have h3 : ι j = I x.1 j := by
      simp only [hι, h1, hlabi.extend_apply]
    refine ⟨x.1, h1, h2, h3, ?_, ?_, ?_⟩
    · rw [h3]
      exact (hPm _ _).1 ((hI x.1 ⟨j, h2⟩).2.2.2.2 j h2).1
    · rw [h1, hr₁, hlabi.extend_apply]
    · rw [h1, hr₂, hlabi.extend_apply]
  refine ⟨g, ι, r₁, r₂, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨t, _, hxB, hxI, hxs, _, _⟩ := hused x hx
    obtain ⟨t', _, hyB, hyI, hys, _, _⟩ := hused y hy
    obtain rfl : t = t' := Subtype.ext (by rw [← hxs, ← hys, hxy])
    rw [hxI, hyI] at hxy
    exact (hI t ⟨x, hxB⟩).2.2.2.1 (Finset.mem_coe.2 hxB) (Finset.mem_coe.2 hyB) hxy
  · intro x y hx hy
    obtain ⟨t, hxl, _, _, hxs, _, _⟩ := hused x hx
    obtain ⟨t', hyl, _, _, hys, _, _⟩ := hused y hy
    rw [hxs, hys, hxl, hyl, hlabi.eq_iff, Subtype.ext_iff]
  · intro x hx
    obtain ⟨t, hxl, _, _, hxs, _, _⟩ := hused x (by omega)
    rw [hxs]
    exact hlab1 t (hxl.symm.trans hx)
  · intro x hx
    obtain ⟨t, _, hxB, _, hxs, h1, _⟩ := hused x hx
    rw [h1, hxs]
    exact (hPm _ _).1 (hI t ⟨x, hxB⟩).1
  · intro x hx
    obtain ⟨t, _, hxB, _, hxs, _, h2⟩ := hused x hx
    rw [h2, hxs]
    exact (hPm _ _).1 (hI t ⟨x, hxB⟩).2.1
  · intro x hx
    obtain ⟨t, _, hxB, _, _, h1, h2⟩ := hused x hx
    rw [h1, h2]
    exact (hI t ⟨x, hxB⟩).2.2.1
  · intro x y hx hy
    obtain ⟨t, _, hxB, _, _, h1, h2⟩ := hused x hx
    obtain ⟨t', _, hyB, hyI, hys, _, _⟩ := hused y hy
    have key : ∀ r ∈ P t, r = ι y → t = t' := fun r hr hry =>
      Subtype.ext (by rw [← (hPm _ _).1 hr, hry, hys])
    rw [h1, h2]
    constructor
    · intro hry
      obtain rfl := key _ (hI t ⟨x, hxB⟩).1 hry
      exact ((hI t ⟨x, hxB⟩).2.2.2.2 y hyB).2.1 (hry.trans hyI)
    · intro hry
      obtain rfl := key _ (hI t ⟨x, hxB⟩).2.1 hry
      exact ((hI t ⟨x, hxB⟩).2.2.2.2 y hyB).2.2 (hry.trans hyI)
  · obtain ⟨w, hw⟩ : ∃ w : V → ℝ, w = fun t => if t.1 = 0 then 1 else 1 / 2 := ⟨_, rfl⟩
    have hw0 : ∀ t, 0 ≤ w t ∧ w t ≤ 1 := fun t => by
      simp only [hw]
      split <;> norm_num
    obtain ⟨T, hT⟩ : ∃ T : V → Finset (Fin (n - 2) × Fin (n - 2)),
        T = fun t => (B t ×ˢ B t).filter fun p => lab t = 1 ∨ p.1 ≤ p.2 := ⟨_, rfl⟩
    have hTm : ∀ t p, p ∈ T t → g (f p.1) = lab t ∧ g (f p.2) = lab t ∧ (lab t = 1 ∨ p.1 ≤ p.2) := by
      intro t p hp
      simp only [hT, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(hBm _ _).1 hp.1.1, (hBm _ _).1 hp.1.2, hp.2⟩
    have hsum : ∑ t : V, (T t).card ≤ blockDim f g := by
      rw [← Finset.card_biUnion]
      · unfold blockDim
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨h1, h2, h3⟩ := hTm t p ht
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.trans h2.symm, h1 ▸ hlab0 t, ?_⟩
        rw [h1]
        exact h3
      · intro a _ b _ hab
        refine Finset.disjoint_left.2 fun p ha hb => hab (hlabi ?_)
        exact (hTm a p ha).1.symm.trans (hTm b p hb).1
    have hTlow : ∀ t, w t * ((B t).card : ℝ) ^ 2 ≤ (T t).card := by
      intro t
      by_cases h0 : t.1 = 0
      · have h1 : lab t = 1 := by simp only [hlab, h0, ↓reduceIte]
        have h2 : T t = B t ×ˢ B t := by
          simp only [hT]
          exact Finset.filter_true_of_mem fun _ _ => Or.inl h1
        simp only [hw, h0, ↓reduceIte, h2, Finset.card_product, Nat.cast_mul, one_mul, sq, le_refl]
      · have h1 : (B t).card * (B t).card ≤ 2 * (T t).card := by
          refine (asg_half (B t)).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
          rw [Finset.mem_filter] at hp
          simp only [hT, Finset.mem_filter]
          exact ⟨hp.1, Or.inr hp.2⟩
        have h2 : ((B t).card : ℝ) * (B t).card ≤ 2 * (T t).card := by exact_mod_cast h1
        simp only [hw, h0, ↓reduceIte, sq]
        linarith
    have hloss : ∀ t, w t * (m t : ℝ) ^ 2 - 2 * (m t : ℝ) * (2 + h + 2 * K * η * n) ≤
        w t * ((B t).card : ℝ) ^ 2 := by
      intro t
      have hm0 : (0 : ℝ) ≤ m t := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ (B t).card := Nat.cast_nonneg _
      have hKη : 0 ≤ 2 * (K : ℝ) * η := mul_nonneg (by positivity) hη0
      have h1 : (m t : ℝ) - 2 - h ≤ c t * h := by
        have h2 := Nat.lt_floor_add_one (((m t : ℝ) - 2) / h)
        have h3 : ((m t : ℝ) - 2) / h < c t + 1 := by
          simp only [hc]
          exact h2
        rw [div_lt_iff₀ hh0, add_mul, one_mul] at h3
        linarith
      have h4 : h * (1 - 2 * K * η) ≤ lo := by
        have h5 : h * (1 - 2 * K * η) = lo - 2 * K * η * (n * η) := by
          rw [hh, hlo]
          field_simp
          ring
        have h6 : 0 ≤ 2 * K * η * (n * η) := mul_nonneg hKη (mul_nonneg hn0.le hη0)
        linarith
      have h7 : ((m t : ℝ) - 2 - h) * (1 - 2 * K * η) ≤ (B t).card := by
        have h8 : 0 ≤ 1 - 2 * (K : ℝ) * η := by linarith
        refine (mul_le_mul_of_nonneg_right h1 h8).trans ?_
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (hdown t)
      have h9 : (m t : ℝ) - (B t).card ≤ 2 + h + 2 * K * η * n := by
        have h10 : 2 * K * η * ((m t : ℝ) - 2 - h) ≤ 2 * K * η * n :=
          mul_le_mul_of_nonneg_left (by linarith [hmn t]) hKη
        linarith
      have h11 : (m t : ℝ) ^ 2 - ((B t).card : ℝ) ^ 2 ≤ 2 * (m t : ℝ) * (2 + h + 2 * K * η * n) := by
        have h12 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ 2 * m t by positivity)
        have h13 := sq_nonneg ((m t : ℝ) - (B t).card)
        linarith
      have h14 : 0 ≤ 2 * (m t : ℝ) * (2 + h + 2 * K * η * n) :=
        mul_nonneg (by positivity) (add_nonneg (by linarith) (mul_nonneg hKη hn0.le))
      have h15 := mul_le_mul_of_nonneg_left h11 (hw0 t).1
      have h16 := mul_le_of_le_one_left h14 (hw0 t).2
      rw [mul_sub] at h15
      linarith
    have hblock : ∑ t : V, w t * (m t : ℝ) ^ 2 - 2 * n * (2 + h + 2 * K * η * n) ≤ blockDim f g := by
      have h1 : ∑ t : V, (w t * (m t : ℝ) ^ 2 - 2 * (m t : ℝ) * (2 + h + 2 * K * η * n)) ≤
          ∑ t : V, ((T t).card : ℝ) :=
        Finset.sum_le_sum fun t _ => (hloss t).trans (hTlow t)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmsumr] at h1
      exact h1.trans (by exact_mod_cast hsum)
    have hcount : (n : ℝ) ^ 2 - exactCount s ≤ ∑ t : V, w t * (m t : ℝ) ^ 2 + n := by
      have h1 : ∑ t : V, w t * (m t : ℝ) ^ 2 =
          ∑ v ∈ V, (if v = 0 then 1 else 1 / 2) * (valueCount s v : ℝ) ^ 2 := by
        simp only [hw, hm]
        exact Finset.sum_coe_sort V (fun v => (if v = 0 then (1 : ℝ) else 1 / 2) * (valueCount s v : ℝ) ^ 2)
      have h2 : ∑ v ∈ V, (if v = 0 then (1 : ℝ) else 1 / 2) * (valueCount s v : ℝ) ^ 2 =
          (valueCount s 0 : ℝ) ^ 2 + (∑ v ∈ V.erase 0, (valueCount s v : ℝ) ^ 2) / 2 := by
        have h3 : ∑ v ∈ V.erase 0, (if v = 0 then (1 : ℝ) else 1 / 2) * (valueCount s v : ℝ) ^ 2 =
            (∑ v ∈ V.erase 0, (valueCount s v : ℝ) ^ 2) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v hv => ?_
          simp only [(Finset.mem_erase.1 hv).1, ↓reduceIte]
          ring
        by_cases h0 : (0 : ℝ) ∈ V
        · rw [← Finset.add_sum_erase V _ h0, h3]
          simp only [↓reduceIte, one_mul]
        · have hz : valueCount s 0 = 0 := by
            refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => h0 ?_)
            rw [hV]
            exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
          rw [Finset.erase_eq_of_notMem h0] at h3 ⊢
          rw [h3, hz, Nat.cast_zero, zero_pow two_ne_zero, zero_add]
      have h4 := exactCount_formula s hs
      rw [← hV] at h4
      have hsq : ∀ k : ℕ, k * (k - 1) ≤ k ^ 2 := fun k => by
        rw [sq]
        exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have h5 : 2 * (n * (n - 1)) ≤ 2 * exactCount s + 2 * valueCount s 0 ^ 2 +
          ∑ v ∈ V.erase 0, valueCount s v ^ 2 := by
        rw [← h4]
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hsq _)) _)
          (Finset.sum_le_sum fun v _ => hsq _)
      have h6 := (Nat.cast_le (α := ℝ)).2 h5
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h6
      rw [h1, h2]
      linarith
    have h1 : (n : ℝ) ≤ n ^ 2 * η := by
      have h2 := mul_le_mul_of_nonneg_left hinv hn0.le
      rw [mul_one] at h2
      exact h2.trans_eq (by ring)
    have h3 : (n : ℝ) ^ 2 * ((7 + 4 * K) * η) ≤ n ^ 2 * (δ / 2) := mul_le_mul_of_nonneg_left hη1 (sq_nonneg _)
    have h4 : 2 * (n : ℝ) ^ 2 / K ≤ n ^ 2 * (δ / 2) := by
      rw [div_le_iff₀ hKr]
      have h5 := mul_le_mul_of_nonneg_left hKδ (sq_nonneg (n : ℝ))
      linarith
    have h6 : 2 * (n : ℝ) * (2 + h + 2 * K * η * n) =
        4 * n + 2 * n ^ 2 / K + 2 * (n ^ 2 * η) + 4 * K * (n ^ 2 * η) := by
      rw [hh]
      ring
    linarith

end OrthogonalCompletion

end
