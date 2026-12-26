STAGE: CLAIMS-CHECK

Numbers of theorems and of references are those of `paper.pdf`. "Decided by" names the statement or source that settles the point. All numbered statements were taken as given; no proof was checked.

## VERDICT

Part A, the text against the theorems

| Item of `COVERAGE.md` | Verdict |
|---|---|
| 1. Title and abstract | PASS |
| 2. README | CHANGES NEEDED (findings 2, 6, 7, 8) |
| 3. Sections 1.1 and 1.2 outside the theorems | CHANGES NEEDED (findings 3, 5) |
| 4. Section 1.4, "How the proofs work" | PASS |
| 5. Section 8, "Open questions" | CHANGES NEEDED (finding 4) |
| 6. Role of AI | PASS, for what could be checked here |
| 7. Consistency | CHANGES NEEDED (finding 3: "and from zero" is in the abstract and the README but not in Section 1.2) |

Part B, the text against its sources

| Item of `COVERAGE.md` | Verdict |
|---|---|
| 8. Section 1.3, README "What is new" and "Earlier work" | CHANGES NEEDED (findings 1, 2) |
| 9. Sentences on what was not found, against `P1-SEARCH-LOG.md` | CHANGES NEEDED (findings 1, 6) |
| 10. Bibliography | PASS for the entries opened; the rest is under NOT CHECKED |
| 11. Remaining citations | INCOMPLETE (citations inside proofs were mostly not opened) |

## FINDINGS

**1. An earlier algorithm of the same design is listed in the search log as "to credit" and is not credited.** OVERSTATED.

- `tex/main.tex`, Section 1.3, last paragraph: "Four methods are taken from earlier work and are credited where they are used."
- Same file, Section 1.4, third paragraph: "We choose the filter so that its error is uncorrelated with the current noise."
- `tex/algorithm.tex`, Section 5.1: "The prediction becomes right if each filter is chosen so that its error is uncorrelated with the noise already present."

Decided by:
- `P1-SEARCH-LOG.md`, "Other sources to credit": "Xue, Yuan, Ma (TARM), arXiv 1802.03704, Section VI: message passing for completion; they report that state evolution is not accurate there." This paper is not in the bibliography and not in the README.
- Xue, Yuan, Ma and Ma, arXiv:1802.03704v1, Algorithm 1 and Conditions 1 and 2 (opened). The algorithm is R = X + μ Aᵀ(y − A(X)), Z = D(R), X ← c(Z − αR), with μ, c, α chosen so that the input and output errors of each step are uncorrelated. With A the selection of revealed entries, μ = 1/β and D a spectral filter, this is the iteration (update) of Section 5.1 with the filter (filter) of Section 5.2: f[Z] = Z − L_q/ρ_q equals c(D(Z) − αZ) with D(Z) = Z − L_q, α = 1 − ρ_q, c = 1/ρ_q. Their abstract extends the algorithm to matrix completion.
- He et al. [17], Section III-B (opened): the same correction, called divergence-free, with the output error orthogonal to the input noise, taken from orthogonal approximate message passing.
- Kline [24], remark after Theorem 2 (opened): "Its orthogonality requirements are the asymptotic forms of the corrections that make He et al.'s updates divergence-free."

The paper credits [25] for the analysis of the reused sample, and [17] for the formula and the inequality, but nothing for the design of the iteration. A reader takes the orthogonal filter to be new here.

Replacement for the first sentence: "Five ideas are taken from earlier work. The iteration of Section 5.1, a refill of the revealed entries followed by a spectral filter whose error is uncorrelated with its input noise, has the form of the turbo algorithm of Xue, Yuan, Ma and Ma for affine rank minimization and matrix completion, and the correction is the divergence-free construction that He et al. [17, Section III-B] use. Xue et al. report that the Gaussian prediction is not accurate for completion with their filters. The other four are credited where they are used." Add the reference, and one clause with the same credit in Section 5.1 and in the README under "Earlier work".

**2. Two earlier threshold theorems are reported without the hypothesis they rest on.** OVERSTATED.

- `tex/main.tex`, Section 1.3, second paragraph: "It was located by Amelunxen, Lotz, McCoy and Tropp \cite{ALMT} for Gaussian measurements and by Kline \cite{MC} for random entries."
- Same file, third paragraph: "Under strong incoherence Kline \cite{SI} located the threshold of nuclear-norm minimization for fixed matrices of rank proportional to $n$."
- `README.md`, "Earlier work": "Amelunxen, Lotz, McCoy and Tropp located the larger threshold of nuclear-norm minimization for Gaussian measurements, and Kline proved it for random entries."

Decided by:
- Kline [25], version 1.1.0 (`sources/kline-matrix-completion.pdf`), "Scope": "The positive statements use Blanchi's spectral-edge theorem ... [16, Theorem 7.1]; the failure statements do not", and its table of results: "Theorem 1: yes; success above the threshold is conditional on Blanchi's Theorem 7.1." The same paragraph: "The singular frames are random."
- Kline [27], version 1.0.0 (`sources/kline-strongly-incoherent.pdf`), abstract: "The proof also uses a recent spectral-edge theorem of Blanchi", and Section 3.1, which takes the gap from Blanchi [4, Theorem 1.1].

This paper treats Blanchi's preprint as a hypothesis for its own Theorem 4 and says "Nothing else in the paper depends on either." The two cited thresholds depend on the same preprint for the half that says recovery succeeds. The next sentence of Section 1.3 does say "also under a theorem of Blanchi", but about Theorem 4 of [25].

Replacements:
- "It was located by Amelunxen, Lotz, McCoy and Tropp [1] for Gaussian measurements and by Kline [25] for random entries of a matrix with random singular vectors. In [25] success above the threshold assumes a theorem of Blanchi [4, Theorem 7.1]; failure below it does not."
- "Under strong incoherence Kline [27] located the threshold of nuclear-norm minimization for fixed matrices of rank proportional to $n$, again using [4, Theorem 1.1] for success above it."
- README: "... and Kline located it for random entries, for random singular vectors and assuming a theorem of Blanchi for success above the threshold."

**3. A conditional result is announced as unconditional, and one hypothesis is dropped.** OVERSTATED.

- `tex/main.tex`, Section 1.2, paragraph after Theorem 3: "An efficient way exists when the singular values are bounded and distinct ones stay apart."
- Same file, paragraph after the definition: "Random singular vectors are evenly spread with probability tending to one, for $C=16$ and $\mu$ of order $\sqrt{\log n}$, if the singular values are bounded and distinct ones stay apart (Lemma 27)."

Decided by Theorem 4 ("Assume [4, Theorem 1.1]"; "any two distinct numbers among $0,s_1,\dots,s_n$ differ by at least $\delta$") and by Lemma 27 with the definition of an isolated singular value ("it is either zero or at least $\kappa$").

Two things are missing. The theorem is conditional, and this sentence comes before the theorem and before the paragraph that says so. And zero is one of the numbers that must stay apart even when no singular value is zero, so positive singular values must be at least $\delta$. A matrix with half of its singular values equal to 1 and half equal to $1/n$ has "distinct ones apart" and is not covered. The abstract ("the nonzero ones are bounded away from zero") and the README ("and from zero") have the hypothesis; Section 1.2 does not, which is also a point for item 7.

Replacements:
- "Under a hypothesis stated below, an efficient way exists when the singular values are bounded and distinct ones stay apart from each other and from zero."
- "... if the singular values are bounded and distinct ones stay apart from each other and from zero (Lemma 27)."

**4. A sentence of Section 8 reads as if Theorem 3 were only local.** UNCLEAR.

- `tex/closing.tex`, third paragraph, last sentence: "The proof of Theorem 3 gives only local uniqueness."

Decided by Theorem 3(b), which is global uniqueness, and by the last paragraph of Section 4 (`tex/exact.tex`): "The proof uses the randomness of $X$ in several places, so it says nothing about a particular matrix such as a normalized Hadamard matrix. Local uniqueness does hold there." The intended meaning is the second. Read alone, the sentence contradicts Sections 1.3 and 1.4 ("passes from local uniqueness after a deletion to global uniqueness").

Replacement: "For a fixed matrix of this kind the argument of Section 4 gives only local uniqueness."

**5. The sentence that introduces Theorem 5 is wider than the theorem.** UNCLEAR.

- `tex/main.tex`, Section 1.2, before Theorem 5: "It is the same when the data are random linear measurements, and then the matrix itself can be arbitrary."

Decided by Theorem 5. The measurements are independent Gaussian, not any random linear measurements. Part (a) holds for every fixed matrix, but part (b) is a supremum over estimators of an infimum over the orbit (or an average over Haar singular vectors). It does not say that recovery fails for an arbitrary fixed matrix below the threshold. The abstract has both qualifications ("random Gaussian measurements", "in the worst case over its singular vectors").

Replacement: "It is the same for random Gaussian measurements. Above it every fixed matrix is recovered, and below it every method fails for some matrix with the given singular values."

**6. The sentence on what was not found covers a case that the log says was not searched.** OVERSTATED.

- `tex/main.tex`, Section 1.3, first paragraph: "In the literature we searched we found no earlier version of the negative halves or of Theorems 2, 3 and 4."
- `README.md`, "What is new": "We found no earlier version of the negative halves or of Theorems 2, 3 and 4 in the sources we searched."

Decided by `P1-SEARCH-LOG.md`, first addendum: "The case b = 0 is the metric entropy of the orbit, so expect earlier results there; not searched." And by Shlyakhtenko [37], Sections 3.3.2 and 3.4.2 (opened): free entropy dimension is defined there, after Jung, as the limit of the logarithm of the covering number of the set of microstates divided by $k^2|\log\delta|$, and for one variable it equals $1-\sum_t\mu(\{t\})^2$. For a single self-adjoint matrix the microstates are a neighbourhood of a unitary orbit, so this is the count of Theorem 2 at $b=0$, with the same order of limits, in the self-adjoint setting. The paper cites [37] and [45] for the formula and Szarek [40] for covering numbers, but does not say that the case $b=0$ of Theorem 2 is of this kind or that it was not searched.

Replacement, to follow the sentence in Section 1.3: "For $b=0$ Theorem 2 is the metric entropy of the set of matrices with the given singular values. Its self-adjoint analogue is the covering-number form of free entropy dimension [37, Sections 3.3 and 3.4], and we did not search for earlier statements of this case." The README sentence needs the same exception.

**7. A pronoun in the README can be taken for Theorem 4.** UNCLEAR.

- `README.md`, "What is new", paragraph after the list: "For random singular vectors, and also under a theorem of Blanchi, it reaches the count $a(2-a)$ when the rank is at least half the order and the positive singular values are close to a known common value."

Decided by Theorem 4 (which reaches $D$, for fixed matrices as well) and by Kline [25, Theorem 4] (which is what the sentence describes; opened). "It" follows a sentence whose subject is Theorem 4.

Replacement: "That earlier theorem is for random singular vectors and also assumes a theorem of Blanchi. It reaches the count $a(2-a)$ when the rank is at least half the order and the positive singular values are close to a known common value."

**8. One README sentence denies something Theorem 3(a) gives.** UNCLEAR.

- `README.md`, "What the theorems do not say", first item: "The results are limits as $n\to\infty$. There is no rate of convergence and no guarantee at a given $n$."

Decided by Theorem 3(a), which holds at every $n$ with probability exactly zero. If "the results" means all results, the first sentence is false. The error is on the side of modesty.

Replacement: "Except for Theorem 3(a), which holds at every $n$, the results are limits as $n\to\infty$. There is no rate of convergence and no guarantee of recovery at a given $n$."

## CHECKED AND RIGHT

### Part A

Title and abstract (item 1). Each sentence, and the statement behind it:

| Sentence | Supported by |
|---|---|
| Title | Theorem 3 with $S=I$: $D=n(n-1)/2$; (a) fewer than $D$ entries never give $X$; (b) $(\frac12+\delta)n^2$ entries determine $X$ among orthogonal matrices with probability tending to one |
| "An orthogonal matrix of order $n$ has ... should determine the rest." | (2) with $S=I$. A heuristic, stated as one |
| "We prove this for a uniformly random orthogonal matrix and a random set of its entries." | Theorem 3 with $S=I$ |
| "We then answer the same question ... There are two answers ..." | Theorems 1 and 3 |
| "For approximation, let the singular values $s_i$ be bounded ... and it cannot when $b<d$." | Theorem 1(a), (b). All three hypotheses are named: bounded, limit law, fraction $b$ |
| "At or above $d$, a polynomial-time algorithm succeeds ... corrupted." | Theorem 1(a) with (5) |
| "Below $d$, about $(d-b)n^2\log_2(1/\varepsilon)$ further bits ..." | Theorem 2. "About" carries the $o(1)$ and the order of limits |
| "The number $d$ is Voiculescu's free entropy dimension, which He, Chen, Ma, Zhang and Yuan recently found in matrix denoising." | [45, Section 2.4, property d]; [37, Section 3.4.2]; [17, Theorem 2] with $\beta=1$ |
| "Exact recovery depends on which singular values are equal, however close the others are." | (2) and Theorem 3 |
| "From fewer than $D$ entries, no method recovers the matrix exactly with positive probability." | Theorem 3(a) |
| "For each fixed $\delta>0$, a random set of $D+\delta n^2$ entries determines it uniquely with probability tending to one." | Theorem 3(b). Uniqueness is among matrices with the prescribed singular values, which is the set the preceding sentence names |
| "This proof gives no efficient algorithm." | Theorem 3 |
| "A second proof does if ... a fixed distance apart." | Theorem 4, second paragraph (random singular vectors); all three hypotheses on the singular values are named |
| "Then a polynomial-time algorithm, which is not told the singular values, recovers the matrix to any desired accuracy ..." | Theorem 4 |
| "This second result assumes a recent theorem of Blanchi; for orthogonal matrices an earlier theorem of Jiang and Xu is enough." | Theorem 4; remark after Lemma 32; [4, Theorem 1.1]; [20, Theorem 4.1] (both opened, see Part B) |
| "The approximate threshold is the same for random Gaussian measurements of a fixed matrix, in the worst case over its singular vectors." | Theorem 5(a), (b) |

README (item 2).
- The three opening paragraphs are the abstract word for word, apart from links (compared mechanically after removing markup).
- "What is new", the five items: Theorems 1, 2, 3, 4 with Lemma 27 and Corollary 26, Theorem 5 with Corollary 24. Each hypothesis that the item states is in the theorem. The item on Theorem 4 is marked conditional and names both preprints.
- "The two counts": speeds from (1); the table rows are the first five rows of the table in Section 1.1, recomputed here: $1/2,1/2$; $5/8,5/8$; $5/8,3/4$; $3/4,3/4$; $1,1$.
- "What the theorems do not say": items 2 to 5 agree with Theorems 1, 3, 4, 25 and with the remark after Theorem 4. Item 1 is finding 8.
- Evidence table under "Paper": Theorems 4 and 25 and Corollary 26 are the statements that carry "Assume [4, Theorem 1.1]"; Lemma 32 is the only place where the hypothesis enters, and the remark after it gives the replacement by [20, Theorem 4.1] for $S=I$.

Sections 1, 1.1 and 1.2 outside the theorems (item 3).
- Opening paragraph, including "no method can do either with a smaller fraction": Theorems 3(a) and 1(b). "Under a hypothesis ... supplied by recent preprints": Theorem 4.
- The 40% example: $d-b=\frac12-\frac25=\frac1{10}$, Theorem 2.
- "except in the results that treat fixed matrices (Theorems 4, 5 and 25 and their corollaries)": agrees with the statements.
- Speeds (1): the block of $T(A,B)=AS-SB$ in Section 2.1. Formula (2): Lemma 6. Formula (4) and "two atoms of mass $w/2$, and zero contributes one": Lemma 6, recomputed.
- Table, all six rows, recomputed from (2) and (4). Last row: $1-(1-a)^2-a^2/2=2a-\frac32a^2$ for both counts. "A further eighth": $3/4-5/8$, Theorem 3(a).
- After Theorem 1: the factor $n$; "a vanishing fraction ... replaced by arbitrary numbers": (5); "cannot be relaxed to a fixed positive fraction": Proposition 22; "several limit points": last sentence of the proof of Theorem 1(a) and Theorem 1(b) along a subsequence.
- After Theorem 2: "each revealed entry is worth $\log_2(1/\varepsilon)$ bits": Theorem 2; the description of Theorem 11: (14) and (15).
- After Theorem 3: "determined, among all orthogonal matrices"; "says nothing about stability". Right.
- Definition of evenly spread singular vectors: identical to the statement. First remark ($\mu=c$, $C=c^2$): the rows of $P_s-\frac{m_s}nI$ have squared length $P_{ii}(1-2w)+w^2\le1$ with $w=m_s/n$, and those of $\Psi_s$ at most one, so the fourth powers add up to at most $c^2/n$. Second remark: Lemma 27, subject to finding 3.
- After Theorem 4: "fixed before the positions are drawn", "one set of random choices serves all accuracies": Theorem 4 and Section 7.2. Orthogonal matrices with entries at most $c/\sqrt n$ and Hadamard matrices: the matrices (6) are $0$, $0$ and $X$. Partial isometry of rank $n/2$ and the fraction $5/8$: table, row 2. Walsh example: Section 7.3 and [27, Appendix A]. Lower bound from Theorem 3(a): right, since an output within $\varepsilon$ for every $\varepsilon$ gives a measurable function equal to $X$. Diagonal $\pm1$ example: right.
- "Theorem 25 is more general", Corollary 26, "Nothing else in the paper depends on either": the only uses of [4, Theorem 1.1] are Lemma 32 and what follows from it; Appendix A cites [4] for an idea only.

Section 1.4 (item 4), paragraph by paragraph against the sections it describes.
- Negative results: the list bound of Section 3.3, the tube bound of Lemma 7, the change of variables of Section 3.2, Lemmas 9 and 10; $K=1$ and $K=2^{\text{bits}}$ as in Sections 3.4 and 3.5; net and random label as in the proof of Theorem 11(a).
- Exact recovery: Lemma 13 (local uniqueness, also after deleting two rows or two columns), Lemma 15, the two rotations and the Fourier coefficients of Section 4.5, the second rectangle, the trace identity of Section 4.6.
- The algorithm: (update), condition (orth), recursion (contract), Lemma 17, the list of programs, validation and backward projection of Section 5.3.
- The convex function: Lemmas 30 to 32; the linear term and its approximation, Lemma 34; three rounds, Section 7.9 and Lemma 36.
- Unknown singular values and the selection: Steps 2 and 3 of Section 7.2, Lemmas 28 and 29.
- Fixed matrices: Appendix D, Lemma 42 ("down to the length of every row and column").
- The list of sections and "Four longer arguments are in the appendices": Sections 2 to 8, Appendices A to D.

Section 8 (item 5).
- Singular values $1$ and $1+1/n$: $D=n(n-1)-\frac n2(\frac n2-1)=\frac34n^2-\frac n2$, so $D/n^2\to3/4$; Theorem 3(b). No singular value is isolated, so Theorem 25 says nothing (also stated in Section 7.1). The question is open under the theorems.
- "relies on exact data": Step 3 of Section 7.2 compares clusters of width $2\tau$.
- Width of the transition: Theorem 3 is silent between $D$ and $D+\delta n^2$. No rate: Theorem 1.
- Hadamard matrices: Theorem 4 with $\mu_n=C=1$; the question about uniqueness among all orthogonal matrices is open, since Theorem 3 needs random singular vectors.
- Rectangular matrices: [17, Theorem 2] has the rectangular formula.

Role of AI (item 6). The section claims no computer calculation and no formal proof, and none appears in `tex/`. The README sentence "AI assisted the derivations, the literature search and the exposition under the author's direction" is the same as in the paper. What is said about the reviews was not checked, as instructed.

Consistency (item 7). The numbers $1/2$, $5/8$, $3/4$, $a(2-a)$, $42.5\%$, and the references to Theorems 11 and 25 and Corollaries 24 and 26 agree between the abstract, Section 1, the README and Section 8. Numbering in `paper.pdf` agrees with `statements.pdf`. The one difference found is in finding 3.

### Part B

One line for each source. "Opened" means the text was read at the place named.

| Ref. | Opened | Version | Place and result |
|---|---|---|---|
| [17] He et al. | yes | arXiv:2611.29179v1, 22 Nov 2026 | Theorem 2: the limit of the error ratio, with the rectangular formula; for $\beta=1$ it is $d(\nu)$. Lemma 1: the ratio is strictly decreasing. Section IV: no singular continuous part. Appendix C-C: agreement with the dimension of the orbit for equal singular values. All four statements of Section 1.3 are right. The theorem concerns the optimal denoiser acting on singular values, which He et al. call asymptotically optimal after [43] |
| [45] Voiculescu | yes | arXiv:math/0103168v1 | Section 2.4, property d): $\delta(X)=1-\sum_t\mu(\{t\})^2$ |
| [37] Shlyakhtenko | yes | arXiv:math/0504063v1 | Section 3.4.2, the same formula; see also finding 6 |
| [36] Romanov and Gavish | yes | arXiv:1705.09958v2 | Page 16, "Optimality": both bounds conjectured asymptotically tight. The bound is $a(2-a)$ for square matrices. The method is theirs (AMP-OPT). "Their conjecture on denoising is not addressed" is right |
| [13] Eldar, Needell, Plan | yes | arXiv:1103.5479v1 | Theorem 2.2 (Weak Recovery): Gaussian operator, $m\ge2nr-r^2+1$, a fixed matrix, probability one, rank minimization |
| [42] Tanner and Wei | yes | authors' copy from the first author's university page | Abstract: observed to recover "from extremely close to the minimum number of measurements necessary", for entries; the algorithm is given the rank |
| [46] Vu, Chunikhina, Raich | yes | arXiv:2112.14733v2 | Conjecture 1: the local rate from the lower edge of a limiting law |
| [4] Blanchi | yes | Hexagon 2612.06537v1, 23 Dec 2026 | Theorem 1.1: fixed projections with centered entries $O((\log N)^{-1-\varepsilon})$, both edges and the multiplicity of zero. This covers the use in Lemma 32, where the entries are $n^{-1/2+o(1)}$ and the limit $(\sqrt{u(1-v)}-\sqrt{v(1-u)})^2$ is $b_-$. Corollary 7.3: the predicted rate for independent Haar spaces, with missing density below $\alpha^2$, that is, observed fraction above $a(2-a)$. Section 1.1: one coordinate deleted at a time |
| [20] Jiang and Xu | yes | repository revision f3f64cd7, committed 14 Dec 2026 | Theorem 4.1: projections with centered entries at most $CN^{-1/2+1/32768}$; least positive eigenvalue and rank of the compression. Covers the projection of the remark after Lemma 32 for orthogonal $X$. Earlier than [4], which cites it |
| [30] Mausberg | yes | repository revision 49ec5aa1, committed 15 Dec 2026 | `stars23.tex` is chapter 58 and its sixth section has the theorem: for $\epsilon n\le d<n$ the first $2nd-d^2$ random entries leave finitely many completions and one more determines the matrix. `deletion23.tex`: the deletion theorem for skew-symmetric and symmetric matrices, with reference to [15, Conjecture 8.5] |
| [3] Berthier, Montanari, Nguyen | yes | arXiv:1708.03950v1 | Theorem 14: state evolution for a deterministic signal and non-separable denoisers. The sentence that uses it says "appear to be within reach" and "We have not carried out these derivations" |
| [1] Amelunxen et al. | yes | arXiv:1303.6672v2 | Section 4.4, descent cones of the Schatten 1-norm; the phase transition for Gaussian measurements |
| [7] Candès and Tao | yes | arXiv:0903.1476v1 | Conditions A1 and A2, (1.8) and (1.9), "strong incoherence property with parameter $\mu$". With rank proportional to $n$ the bounds are $\mu/\sqrt n$ up to a constant |
| [24] Kline | yes | version 1.1.0, `sources/` | Theorem 2 (Comparison under channel orthogonality) |
| [25] Kline | yes | version 1.1.0, `sources/` | Theorem 1 and Theorem 4 as described, subject to finding 2. Sections 2, 2.6 ("Coupling a Haar projection"), 4 and 6 and Lemmas 2.2, 2.6 to 2.8 exist with the content the citations give them |
| [27] Kline | yes | version 1.0.0, `sources/` | Theorem 1, subject to finding 2. Section 2 (paths). Appendix A: $m=2^{2t}$, even $t\ge2$, $n=2m$, the example of Section 7.3 |
| [26] Kline | abstract only | version 1.0.0, record at the DOI | "exact recovery of any fixed Hadamard matrix from 57.5% random erasures", in randomized polynomial time: 42.5% revealed |
| [15] Garamvölgyi et al. | yes | arXiv:2511.00298v2 | Conjecture 8.5 |
| [41] Tanigawa | abstract only | arXiv:1403.3742v2 | "any vertex-redundantly rigid graph in $\mathbb R^d$ is globally rigid" |
| [35], [34] Riegler et al. | abstracts only | arXiv:1504.04970v4, 2303.03731v4 | Minkowski and Hausdorff dimension; general and rank-one measurements |
| [28] Maillard et al. | abstract only | arXiv:2110.08775v3 | "how previous attempts ... failed at finding an asymptotically exact solution" |
| [33], [10], [19], [44], [40] | abstracts only | arXiv | Each abstract agrees with the half-sentence that cites it |
| [11], [12], [16] | abstracts only | arXiv | Titles and abstracts agree with the sentence. The transforms named for [16] were not seen in the part of the abstract read |
| [9], [23] | abstracts only | arXiv | Agree with the sentences |

Item 9. The sentences on what was not found say "in the literature we searched" and "limited to the sources we searched", and the README links the log. The log supports them for the negative halves, Theorem 3 and Theorem 4, and it records its own limits. Exceptions: findings 1 and 6. Other works in the log that the paper does not cite (Hariri; Yan et al.; Eftekhari, Yang and Wakin; Wu and Verdú 2012) are described there as different questions or as empty at proportional rank, and nothing in what was opened contradicts that.

Item 10. Authors, titles, years, volumes and pages agree with the publishers' records for [1], [3], [6], [7], [13], [18], [22], [38], [41], [42], [46], [47], [48], and with the arXiv records for every entry that has an arXiv number. The four entries of Kline agree with the records at their DOIs (title, version, year). [4], [20] and [30] agree with the documents opened (author, title, revision, date).

## NOT CHECKED

- Candès and Recht [6]: not opened. The sentence that cites it with [7] was checked for [7] only.
- Kabashima et al. [21]: abstract only; the description "completion with Gaussian factors" and the equation named in the log were not checked.
- Maillard et al. [29] and Erba et al. [14]: abstracts only. That their noiseless thresholds "match a count of degrees of freedom" was not checked.
- Xu et al. [49]: abstract only. "under assumptions on the prior and on the measurements that single entries do not satisfy" was not checked.
- Kawabata and Dembo [22], Wu and Verdú [47], Wyner and Ziv [48], Singer and Cucuringu [38], Jackson, Jordán and Tanigawa [18]: bibliographic record only, content not opened.
- Kline [26]: the paper itself (inside an archive at the DOI) was not opened, only the abstract of the record.
- Citations inside proofs, not opened: Meckes [31, Theorem 5.17], Bandeira et al. [2, Corollary 2.2 and Lemma 2.5], Bubeck [5, Theorem 2.4], Capitaine et al. [8, Proposition 2.1, (2.1), pp. 8 to 10], Mityagin [32], Troiani et al. [43, Result 1], Su et al. [39]. For [25] only the existence and titles of the cited sections and lemmas were checked, not that they give what the proofs take from them.
- Bibliographic data of Meckes [31] and Su et al. [39] (pages).
- What the README status line and the section on the role of AI say about reviews.
- Appendix C (`tex/traces.tex`) was read only at its opening; Section 1.4 does not describe it beyond one sentence.
- The search of `P1-SEARCH-LOG.md` was not repeated.

## OPTIONAL

- Section 1.1, "an error $|\widehat X-X|_2$ that tends to zero is small on the scale of the matrix itself": true when the mean of the $s_i^2$ stays away from zero.
- Section 1.2, "the count $D$ cannot be lowered for the class of matrices in the theorem ... because a matrix with random singular vectors belongs to it": by Lemma 27 this needs $C\ge16$ and $\mu_n$ at least of order $\sqrt{\log n}$.
- Section 1.2, "A random orthogonal matrix can thus be found ...": "under the same hypothesis" would make the paragraph stand alone.
- Section 1.2, "measures the missing information at every resolution": Theorem 11 is for $\varepsilon_n\to0$ and to leading order.
- Section 1.3, "the least mean squared error": Section 5.2 says "of a denoiser that acts on singular values", which is what [17, Theorem 2] states.
- Section 1.3: Blanchi's Corollary 7.3 also gives fixed singular spaces for which the predicted rate fails. This bears on the theme of fixed matrices.
- Section 1.4, "The negative results rest on one estimate": Theorem 3(a) and Proposition 22 have other proofs.
- Section 1.4, "more than a fraction $1-b$ of the noise": the condition in (contract) is $\rho_q>1-\beta$ for the pilot rate $\beta<b$.
- Section 8, "$X$ is uniquely determined": "among matrices with these singular values, with probability tending to one".
- README, item on Theorem 5: "this gives the count $a(2-a)$" could say "in the worst case over matrices of that rank", as Section 1.3 does.
- Bibliography: the arXiv version cited for [13] is titled "Unicity conditions for low-rank matrix recovery"; the arXiv copy of [46] is titled "On asymptotic linear convergence rate ..." and its number (2112.14733) is in `SOURCES.md` but not in the entry; [47] and [48] have no identifier (10.1109/TIT.2010.2050803, 10.1109/TIT.1976.1055508).

## EXPOSURE

- Files: `START.md`, `statements.tex` (Stage 1; `statements.pdf` has the same text and was not opened separately), then, after `INITIAL.md` was hashed, everything in `text/`: `COVERAGE.md`, `SOURCES.md`, `README.md`, `CITATIONS.md`, `P1-SEARCH-LOG.md`, all files of `tex/` (`traces.tex` at its opening only), `paper.pdf` (numbering, headings and bibliography), and the three files of `sources/`. `SHA256SUMS` was verified: 25 of 25 files agree.
- Public sources, fetched directly by identifier or by the links in the bibliography: the arXiv, Hexagon and repository documents listed under Part B; publishers' bibliographic records; the records at the four DOIs of Kline; one authors' copy of [42]. No text from the files was sent to a search engine or to any other service. No web search was made.
- One source outside the bibliography was opened because the log names it: Xue, Yuan, Ma and Ma, arXiv:1802.03704v1.
- Tools: file reading, a command-line fetcher, a PDF-to-text converter, and short Python scripts (in the prescribed virtual environment) to parse bibliographic records and to compare the abstract with the README. No simulation or numerical experiment. No subagents. No memory files, no other folders.
- Earlier knowledge: none of this paper, of its author's four cited papers, or of [4], [17], [20], [30], which are dated after my training data. I knew the older cited works ([1], [6], [7], [13], [36], [42], [45], [46], and the turbo and orthogonal message passing literature behind finding 1) from training, and checked each statement used here against the opened text.

## RESOURCES

Model: Claude Fable 5.2 (`claude-fable-5-2`). Effort setting as shown to the session: 30. About 35 minutes of wall-clock time for both stages.
