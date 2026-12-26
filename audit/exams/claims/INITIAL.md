# INITIAL: what the statements allow a text to claim

Written from `statements.tex` (same text as `statements.pdf`) before opening `text/`.
All numbered statements are taken as given. Nothing here judges a proof.

## Standing conventions that every summary inherits

- **Model.** X = U S Vᵀ, S = diag(s₁,…,sₙ) deterministic with sᵢ ≥ 0, U and V independent Haar on O(n). N = n².
- **Sampling.** Ω is a set of m entries drawn uniformly, independently of X. No other sampling pattern is covered.
- **Error.** |Z|₂ = ‖Z‖_F/√n. For an orthogonal matrix |X|₂ = 1, so "|X̂ − X|₂ → 0" is vanishing *relative* error in an average (Frobenius) sense. It is not entrywise, not operator-norm, and not exact.
- **Limit.** n → ∞ unless another limit is named. No statement gives a rate or a finite-n bound.
- **Cost model.** "Polynomial time" counts real arithmetic operations, with square roots and whole singular value decompositions allowed as operations. It is not a bit-complexity claim.
- **Exact count.** D = number of nonzero speeds = n(n−1) − z(z−1) − ½Σmⱼ(mⱼ−1) = dim O_S. For S = I: D = n(n−1)/2, so D/N → 1/2.
- **Approximate count.** d(ν) = 1 − Σₓ ν({x})², ν the limit law of the 2n *signed* singular values; the limit is n → ∞ first, then t → 0. d depends only on the atoms of ν. d = 1/2 when all singular values equal one positive number; d = 1 when ν has no atoms; d = a(2−a) when a fraction 1−a of singular values is zero and the positive ones carry no atom; d ≥ 1/2 whenever ν has no mass at 0. So "half" is the orthogonal (all-equal) case, not the general one.

---

## Theorem 1 (Approximate recovery)

**Fixed / random.** Fixed: the sequence S (bounded by a fixed L, with ν_n ⇒ ν), the sequence m with m/N → b. Random: U, V (Haar), Ω, the algorithm's own randomness; in (a) also any corruption, which may be adversarial. Probability is over all of these jointly.

**Hypotheses.** 0 ≤ sᵢ ≤ L, L fixed. ν_n ⇒ ν (a limit law must exist). m/N → b. Haar singular vectors. Uniform Ω independent of X.

**Conclusion (a).** If b ≥ d(ν) (equality included): a randomized polynomial-time algorithm that is given only n, Ω and the revealed values — not S, L, b or ν — returns X̂ with |X̂ − X|₂ → 0 in probability. One algorithm for all S, L, b. Still true when revealed values are replaced by Yᵢⱼ with h_n = (1/(m∨1)) Σ_Ω min{1, n(Yᵢⱼ−Xᵢⱼ)²} → 0 in probability; the replacement may depend on X, Ω and the algorithm's random choices.

**Conclusion (b).** If b < d(ν): there is ε > 0 (depending on the sequence) with sup over all estimators of P{|X̂ − X|₂ ≤ ε} → 0. Estimators may know S, Ω, the revealed entries and a seed; no limit on computation.

**Order of limits / mode.** n → ∞ with m/N → b; convergence in probability; no rate.

**Not given.**
- Exact recovery, or any error bound at finite n, or a rate.
- Anything for a fixed (non-random) X, for non-uniform Ω, for unbounded singular values, or for S without a limit law.
- Robustness to noise of fixed relative size: h_n → 0 means the truncated mean-square perturbation is o(1/n) per entry while entries are of size ~1/√n; only a vanishing fraction of entries may be grossly wrong.
- A universal ε in (b); and (b) is not "nothing can be learned", only that error ≤ ε has vanishing probability.

**Careless overstatements.**
1. "X is recovered (exactly) from a fraction d of its entries." Only vanishing normalized error, in probability.
2. "Half the entries suffice for a random matrix." The fraction is d(ν); it is 1/2 only for (multiples of) orthogonal matrices and can be 1.
3. "Robust to noise / to adversarial corruption" without saying the corruption must vanish in the sense of (5).
(Also: "for any matrix" — the theorem is for Haar singular vectors.)

A summary *may* say: the threshold b = d(ν) for approximate recovery is the same for unlimited and for polynomial-time methods, and the algorithm does not need S.

---

## Theorem 2 (Missing information)

**Fixed / random.** As in Theorem 1: S fixed and bounded with ν_n ⇒ ν, m/N → b; U, V, Ω random (and any shared randomness of the code). A failure probability in (0,1) is fixed.

**Hypotheses.** Setting of Theorem 1; revealed values **exact**; decoder knows S, Ω and the revealed entries; success means |X̂ − X|₂ ≤ ε with the allowed failure probability.

**Conclusion.** The least number of bits is [(d(ν) − b)₊ + o(1)] n² log₂(1/ε). Encoder need not know Ω; knowing it does not change the leading term.

**Order of limits.** First n → ∞, then ε → 0. The o(1) is in that iterated sense. Only the leading coefficient is determined.

**Not given.**
- The number of bits at a fixed ε, or lower-order terms.
- That zero bits are needed when b ≥ d(ν): the count is then o(n² log(1/ε)), which can still be large.
- Anything about noisy or rounded data (that is Theorem 11), about efficient encoders or decoders, or about a decoder that does not know S.
- Dependence on the failure probability: the leading term is the same for every fixed value in (0,1).

**Careless overstatements.**
1. "Exactly (d − b)n² log₂(1/ε) bits are missing" — it is a leading-order statement in an iterated limit.
2. "Above the threshold no further information is needed."
3. "Each missing entry costs log₂(1/ε) bits" — the count is of unfixed degrees of freedom (d − b)₊N, not of unrevealed entries (1 − b)N.

---

## Theorem 3 (Exact recovery)

**Fixed / random.** Fixed: for each n any nonnegative diagonal S (no bound, no limit law), and m. Random: U, V Haar, Ω; in (a) the estimator's seed.

**Conclusion (a).** If m < D: every measurable function of S, Ω, the revealed entries and a seed equals X with probability zero. Holds at each n (not asymptotic). It concerns *exact equality only*.

**Conclusion (b).** Fix δ > 0, m ≥ D + δn². With probability → 1, X is the only matrix **with singular values s₁,…,sₙ** that has the revealed entries.

**Order of limits / mode.** (a) exact, every n. (b) probability → 1 as n → ∞ for fixed δ.

**Not given.**
- Any algorithm, let alone an efficient one: (b) is uniqueness only.
- Uniqueness among *all* matrices: (b) is uniqueness inside O_S, so it uses knowledge of the singular values (for S = I: "the only orthogonal matrix").
- The range D ≤ m < D + δn².
- Probability one in (b), or a rate.
- In (a), any statement that X cannot be approximated; m = D − 1 rules out exact equality only.
- (b) is empty when D + δn² > N. For distinct positive singular values D = n(n−1), so (b) says nothing for large n; it has content only when multiplicities are of order n.

**Careless overstatements.**
1. "D (or half) of the entries determine X" — needs the margin δn², holds with probability → 1, and only among matrices with the same singular values.
2. "X can be found/computed from D + δn² entries" — uniqueness, not computation.
3. "With fewer than D entries X cannot be recovered even approximately" — (a) excludes exact recovery only.

For the title's case S = I: D = n(n−1)/2; fewer than n(n−1)/2 entries never give X exactly; (1/2 + δ)n² entries determine X among orthogonal matrices with probability → 1.

---

## Theorem 4 (Exact recovery in polynomial time)

**Fixed / random.** First form: X is a **fixed** matrix; random are Ω and the algorithm's randomness. Second form: X = U S Vᵀ with Haar U, V, then these are random too. Fixed constants L, δ, C and a sequence μ_n = n^{o(1)}.

**Hypotheses.**
- sᵢ ≤ L.
- Any two distinct numbers among 0, s₁,…,sₙ differ by at least δ. (So positive singular values are ≥ δ, and there are at most L/δ + 1 distinct values: the spectrum is a bounded number of exactly repeated values. Near-equal but distinct singular values are excluded.)
- Singular vectors evenly spread with constants C and μ_n (entry bound μ_n/√n and row/column fourth-power sums ≤ C/n for the matrices (6)) — or Haar singular vectors.
- m ≥ D + δn² (the same δ as the gap).
- **Assume [4, Theorem 1.1].** The theorem is conditional on a cited result.

**Conclusion.** A randomized algorithm given only n, Ω, the revealed entries and ε ∈ (0,1) runs in time polynomial in n and log(1/ε); with probability → 1, simultaneously for every ε ∈ (0,1), its output is within ε of X in (unnormalized) Frobenius norm. One algorithm for all X, L, δ, C, μ_n; convergence uniform in X and m for given L, δ, C, μ_n. The algorithm is not told S.

**Order of limits / mode.** Probability → 1 as n → ∞; then for all ε on the same event. "Exact" means to any accuracy at cost log(1/ε), in the real-arithmetic-with-SVD model; not a finite exact output.

**Not given.**
- An unconditional theorem.
- The range D ≤ m < D + δn²; spectra with close distinct values (see Theorem 25, which pays D_* instead of D); unbounded spectra.
- Noise robustness (none stated here).
- For fixed X without the even-spread condition, nothing.

**Careless overstatements.**
1. "A random orthogonal matrix is recovered exactly in polynomial time from about half its entries" stated without "assuming [4, Theorem 1.1]".
2. "…for any singular values / down to the count D" — needs the gap δ and the margin δn².
3. "Exact" read as finite exact output or as bit-model polynomial time.

---

## Theorem 5 (Gaussian measurements)

**Fixed / random.** Fixed: X **deterministic**, singular values in [0, L], ν_n ⇒ ν; m ≤ N, m/N → b. Random: B (m × N, i.i.d. N(0, 1/N)); errors e may depend on X and B. In (b), second form, the singular vectors are averaged over Haar.

**Conclusion (a).** If b ≥ d(ν): one polynomial-time algorithm given only n, B, y returns X̂ with |X̂ − X|₂ → 0 in probability, whenever (1/(m∨1)) Σ min{1, n eᵢ²} → 0 in probability. No condition on the singular vectors.

**Conclusion (b).** If b < d(ν): there is ε > 0 with sup_X̂ inf_{X ∈ O_S} P{|X̂ − X|₂ ≤ ε} → 0, even with e = 0 and S known. Same with the infimum replaced by the Haar average.

**Order of limits / mode.** n → ∞; in probability; (b) is minimax over the orbit (or Bayes for Haar), **not** a statement about each individual X.

**Not given.**
- Exact recovery from Gaussian measurements (no analogue of Theorems 3–4 is stated).
- Uniformity in X in (a) (that is added by Corollary 24 for a class).
- Other measurement ensembles; m > N; non-vanishing noise.
- In (b), failure for every X: a fixed guess succeeds on one X.

**Careless overstatements.**
1. "Exact recovery from d(ν)n² Gaussian measurements."
2. "Below the threshold no matrix with these singular values can be recovered" (it is worst case / average).
3. "Stable under noise" without the vanishing condition.

---

## Corollary 24 (low rank, Gaussian measurements)

**Fixed / random.** Fixed: 0 < a < 1, L, ranks k_n with k_n/n → a, b; the class of deterministic n × n matrices of rank ≤ k_n and operator norm ≤ L. Random: B.

**Conclusion.** b ≥ a(2−a): the algorithm of Theorem 5 (given n, B, y; not the rank) recovers each sequence from the class with vanishing error (|·|₂ → 0), in probability, uniformly over the class. b < a(2−a): no method does — i.e. no method achieves this over the class.

**Not given.**
- Exact recovery. Anything about entry sampling (this is Gaussian only).
- Ranks k = o(n) (a = 0) or a = 1; non-proportional regimes of m.
- A lower bound for each matrix: the converse is for the class. Members with repeated or few singular values have smaller d(ν) and need fewer measurements by Theorem 5(a).
- Noise is not mentioned in the statement.

**Careless overstatements.**
1. "Every rank-an matrix needs a(2−a)n² measurements."
2. "Low-rank matrices are recovered exactly at the dimension count 2nk − k²."
3. Transferring it to matrix completion (revealed entries).

---

## Theorem 25 (Isolated singular values)

**Fixed / random.** Fixed: X (deterministic), L, κ, C, μ_n = n^{o(1)}, a chosen set of "counted" isolated singular values. Random: Ω, algorithm randomness.

**Hypotheses.** sᵢ ≤ L. (31): for **every** interval J the spectral projection Π_J of the dilation D(X) is entrywise within μ_n/√n of (rank Π_J / 2n) I. (32): fourth-power row/column sums ≤ C/n for the matrices (6) of each counted singular value. Counted values are isolated at scale κ (≥ κ from every other distinct singular value, and zero or ≥ κ). m ≥ D_* + κn² with D_* = N − z² − ½Σmⱼ(mⱼ+1) over counted values only. **Assume [4, Theorem 1.1].**

**Conclusion.** The algorithm of Theorem 4 finds X in the sense of Theorem 4 (probability → 1; within ε in Frobenius norm for every ε; time polynomial in n and log(1/ε)). Uniform in X and m for given L, κ, C, μ_n.

**Not given.**
- The threshold D. D_* = D only when every singular value is counted; otherwise D_* > D (uncounted values are charged as if all distinct). No lower bound at D_* is stated, so between D and D_* nothing is claimed either way.
- An unconditional result; noise robustness.
- Content when no counted value has multiplicity of order n (then D_* + κn² > N).

**Careless overstatements.**
1. "Exact polynomial-time recovery at the exact count for arbitrary spectra."
2. Dropping the conditional "[4, Theorem 1.1]".
3. "Only the isolated values need spread-out vectors" — (31) is required for every interval of the whole spectrum; only (32) is restricted to counted values.

---

## Corollary 26 (Unknown rank)

**Fixed / random.** Fixed: 0 < c < L, 0 ≤ a < 1, b > a(2−a) (strict); X fixed with (31) and with (32) for the singular value zero — or X with Haar singular vectors (then random). Random: Ω, algorithm randomness.

**Hypotheses.** Exactly k positive singular values, all in [c, L]; k/n → a; m/N → b. μ_n = n^{o(1)}, constant C. **Assume [4, Theorem 1.1].**

**Conclusion.** The algorithm of Theorem 4 finds X in the sense of that theorem, told neither the rank nor c.

**Not given.**
- b = a(2−a); m = o(n²) (even for a = 0 a positive fraction b of entries is needed); a = 1.
- Positive singular values near zero (the lower bound c is needed; condition number ≤ L/c).
- Unconditional validity; noise.
- Sharpness in general: a(2−a) matches the lower bound D/N of Theorem 3(a) only when the positive singular values are (mostly) distinct; with repeated positive values D/N is smaller.

**Careless overstatements.**
1. "Matrix completion at the information limit for any low-rank matrix" (needs (31), (32), spectrum in {0} ∪ [c, L], proportional sampling, the cited assumption).
2. "Works from O(nk) entries."
3. "Unconditional" / "robust".

---

## Things I will look for in the text

- "determined" used where only Theorem 1 (approximate) or only conditional Theorem 4 supports the sentence, or without "among matrices with the same singular values".
- "half" applied beyond the equal-singular-value case.
- Exact-recovery or polynomial-time claims missing "assuming [4, Theorem 1.1]".
- Lower bounds stated per matrix where the theorem is minimax or average.
- Noise claims missing the vanishing condition (5); cf. Propositions 21 and 22.
- Threshold claims at D where the theorem needs D + δn², or D_*.
- Limits taken in the wrong order in the bit count.
