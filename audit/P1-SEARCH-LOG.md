# Prior work and searches

We search for and credit papers and preprints (journals, arXiv, Hexagon, aiXiv), and repositories or archives devoted to a result that the searches we log can find. When we find an earlier result anywhere else, such as a note inside a larger repository, we credit it, say where it appears and how we found it. We do not undertake to search for such results, and our novelty statements do not cover them.

This log was kept while the paper was being written. Its sections are in the order in which the searches were made, and each names the draft that was compared. In the numbering of the paper, the table below concerns Theorem 1 (entries), Theorem 5 (Gaussian measurements) and Lemma 17 (the strict inequality). Its last row is an exact-recovery theorem for matrices of given rank that Theorem 4, Theorem 25 and Corollary 26 have replaced. The later sections concern Theorem 2 (missing information), Theorem 3 (exact identification) and Theorem 4. Two earlier and narrower screens are in [reports/first-literature-screen.md](reports/first-literature-screen.md) and [reports/literature-comparisons.md](reports/literature-comparisons.md).

## First comparison

26 December 2026. Compared against the draft `recovery.tex`, SHA256 2e3dda4d…6717. Statements were read in the sources unless marked otherwise. "Derived" marks a deduction made here; no one has examined those deductions.

### Verdict by claim

| Claim in the draft | Status | Source |
|---|---|---|
| Formula d(ν) = 1 − Σ ν({x})² as small-noise limit of denoising error / noise | Known, rectangular too | He, Chen, Ma, Zhang, Yuan, arXiv 2611.29179v1 (22 Nov 2026), Theorem 2 |
| Lemma `atom`: error / noise < d(ν) at every positive noise level | Known when ν has no singular-continuous part | Same, Lemma 1 (strict decrease) with Theorem 2. Our proof is different and covers every compactly supported law |
| Entries, b ≥ d(ν), spectrum known | Not stated anywhere found. Derived: short consequence of two papers | He et al. with Kline, Hexagon 2612.07240, Theorem 2 |
| Gaussian sensing, b ≥ d(ν), fixed signal, spectrum known | Not stated anywhere found. Derived: short consequence of two papers | Berthier, Montanari, Nguyen, arXiv 1708.03950, Theorem 14, with He et al. |
| Unknown spectrum, vanishing corruption | No earlier statement found | |
| Entries, b < d(ν): every decoder fails | No earlier statement found | |
| Gaussian sensing, b < d(ν): every decoder fails, clean data | No earlier statement found. Nearest: Xu et al., arXiv 2503.14121, Theorem 2.9, exact Bayes error at each fixed positive noise level, for smooth priors with distinct positive singular values | |
| Exact recovery above a(2−a) by a convex program | No earlier statement found (conditional on Blanchi, Theorem 7.1) | |

### The two derivations

**Entries.** Fill each missing cell with independent noise of size K. For large K the entrywise step returns the residual unchanged on filled cells and −((1−b)/b) times it on observed cells. The alternation then becomes the completion iteration Z = F + P_Ω(X − F)/b. The noise dimension is 1 − b, so He et al.'s condition D < 1 reads b > d(ν). The strict inequality at positive noise also handles b = d(ν). Theorem 2 of 2612.07240 carries the prediction to the iterates at each fixed step. Still to write: the limit K → ∞ at a fixed number of steps.

**Gaussian sensing.** Theorem 14 of Berthier et al. allows a deterministic signal, uniformly Lipschitz non-separable denoisers and an i.i.d. Gaussian matrix. With the optimal singular value shrinker (approximated by Lipschitz maps) the recursion is τ² → τ² a(τ²)/b, and a(τ²) < d(ν) ≤ b drives it to zero, equality included. The rectangular case should follow the same way. Matrix sensing is their Vignette 1, and they cite Romanov and Gavish.

### Other sources to credit

- Romanov and Gavish, arXiv 1705.09958, p. 16: the conjecture. Already credited.
- Kabashima et al., arXiv 1402.1298, eq. (28) and Section VI.B: predicted completion threshold for Gaussian factors, 2a in the square case where ours is a(2−a). Maillard et al., arXiv 2110.08775, Section 2: that analysis is an approximation and is not exact.
- Maillard et al., arXiv 2408.03733, eq. (1), and Erba et al., arXiv 2410.18858, Result 5: noiseless recovery thresholds that match a count of degrees of freedom, for related sensing models.
- Riegler, Stotz, Bölcskei, arXiv 1504.04970, and with Koliander, arXiv 2303.03731: dimension-based recovery for other linear measurements, no efficient algorithm.
- Xue, Yuan, Ma (TARM), arXiv 1802.03704, Section VI: message passing for completion; they report that state evolution is not accurate there.
- Wu and Verdú 2010, 2012; Donoho, Javanmard, Montanari 2013: information dimension as the compressed sensing threshold. Bibliographic data checked, papers not read.
- Mausberg, Section 58.6. Already credited.

### Searches, 25–26 December 2026

| Where | What | Result |
|---|---|---|
| Hexagon | all 10,041 records, titles and abstracts, nine topic patterns; control found | no earlier statement |
| Cites He et al. | OpenAlex 1, Semantic Scholar 0 | the one paper is on sample covariance |
| Cites Romanov–Gavish | OpenAlex 14, Semantic Scholar 12, all titles | none proves the conjecture |
| Cites Berthier et al. | OpenAlex 212; titles filtered by topic on page 1, all read on page 2 | none states the threshold |
| Cites Xu et al. | Semantic Scholar 12, all titles | none on clean recovery thresholds |
| Cites Riegler et al. 2015 | OpenAlex 25, all titles | none |
| Local copies of others' work | 51 folders, text files; control matched 3,510 files | Mausberg only, already credited |
| arXiv, OpenAlex, Zenodo, aiXiv, web | topic queries | no earlier statement |
| GitHub repositories | topic queries, and accounts of Mausberg, Jiang, Hariri | no earlier statement |

**Limits.** GitHub code search gave irrelevant hits and is not evidence. The first local search failed silently and was rerun with a control. PDFs without a text copy were not searched locally. Google Scholar and AIRR were not searched. Hexagon was screened on titles and abstracts, not full text. Rescan within seven days before any tag.

## Addendum, 26 December: the Romanov–Gavish count and a proposed extension

**The count.** Romanov and Gavish conjecture (p. 16) that the bound n/(NM) ≥ (r/M)(1 + M/N − r/M) is asymptotically tight. Riegler et al. 2023 (Introduction) report that Eldar, Needell and Plan, Appl. Comput. Harmon. Anal. 33 (2012) 309–314, prove that rank minimization recovers an n×n matrix of rank at most r with probability one from more than (2n − r)r measurements with i.i.d. absolutely continuous entries. So with unlimited computation, sufficiency of the count was known in 2012. What the draft can claim is attaining it in polynomial time, and failure below it for vanishing error. Eldar et al. was read only through Riegler et al.'s description. Read it before any sentence about the conjecture is written.

**Proposed law.** Remaining bits n²(d(ν) − b)₊ log₂(1/ε) to leading order. No earlier statement found on Hexagon (titles and abstracts), arXiv or the web. Neighbours to credit: Wu and Verdú; Rezagah, Jalali, Erkip and Poor, arXiv 1607.06792 (rate-distortion dimension); Jalali and Maleki, arXiv 1212.4210. The case b = 0 is the metric entropy of the orbit, so expect earlier results there; not searched.

**Exact completion of orthogonal matrices.** No earlier threshold result found on Hexagon, arXiv or the web.

## Addendum, 26 December: exact identification and missing information

Compared against `orbit.tex` (SHA256 e34781eb…) and `missing.tex` (f9e6e78c…).

**Exact identification at the orbit dimension.** No earlier statement found for a prescribed singular spectrum, or for orthogonal matrices, on Hexagon (titles and abstracts), arXiv or the web. The step from local determination after deletions to global uniqueness has close relatives that need credit:

- Tanigawa, arXiv 1403.3742: vertex-redundant rigidity implies global rigidity.
- Jackson, Jordán and Tanigawa, J. Combin. Theory Ser. B 121 (2016) 432–462: unique low rank completability.
- Garamvölgyi, Jackson, Jordán and Villányi, arXiv 2511.00298, Conjecture 8.5, and Mausberg's chapter "Vertex deletion and unique matrix completion" (`chapters/deletion23.tex` in the author's public repository): deletion of any vertex leaving a spanning set gives unique completion in symmetric and skew models.
- Király, Theran and Tomioka; Singer and Cucuringu: generic finite and unique completion at bounded rank.
- Cruickshank, Mohammadi, Nixon and Tanigawa, arXiv 2305.18990: identifiability under algebraic constraints. Abstract only; compare the general theorem before release.

These use rank, or distance, as the constraint. The draft uses the full spectrum, and its two-rotation step was not found in the sources opened.

**Missing information.** The draft already credits rate-distortion dimension, binning, He et al. and Szarek. No earlier statement of the conditional law found.

## Update, 26 December 2026 (drafting)

- Eldar, Needell and Plan, arXiv:1103.5479v1: abstract and theorem list read directly. Theorem 2.2: a fixed matrix of rank r is recovered by rank minimization from 2nr − r² + 1 random measurements. No prescribed spectrum and no entries.
- Cruickshank, Mohammadi, Nixon and Tanigawa, arXiv:2305.18990v2, Section 7: global results are for multilinear or polynomial measurements of points, not for a prescribed list of singular values.
- The novelty statements are unchanged.

## Addendum, 26 December: exact recovery in polynomial time without spectral information

Compared against `blind.tex` (SHA256 d4703197…), now Theorems 4 and 25 of the draft. Search and reading only.

**Verdict.** No earlier statement found in the scope below. Nearest earlier work: Kline, Matrix completion at the Gaussian threshold, Theorem 4 (count a(2−a), rank at least half the order, positive singular values near a known common value).

**Credits added to the draft.**
- Tanner and Wei, SIAM J. Sci. Comput. 35 (2013), S104–S125 (preprint pp. 4–5 read): simulations close to the count with entry sampling, rank known.
- Vu, Chunikhina and Raich, IEEE Trans. Signal Process. 70 (2022), 5940–5953, arXiv:2112.14733 (Theorem 2 and Conjecture 1 read): local convergence rate above a(2−a). Blanchi, Corollary 7.3, proves the predicted rate for Haar singular vectors. Both start close to X.
- Eftekhari, Yang and Wakin (abstract read): prior subspace information saves a logarithmic factor. Not cited; a different question.

| Where | What | Result |
|---|---|---|
| Web | 10 queries: proportional rank, orthogonal completion, prescribed singular values, Ky Fan norms, unknown rank with held-out entries, selection by multiplicity, hard thresholding at 2nr−r², sparse perturbation of repeated eigenvalues, convex programs with repeated eigenvalues, efficient versions of Eldar–Needell–Plan | none |
| arXiv API | control abs:"matrix completion" 1290; all 19 titles since 1 October 2026; orthogonal or unitary 34; spectrum 26; prescribed singular values 1; prescribed eigenvalues 1; Ky Fan 22 | none; closest are 2611.40571 and 2612.05894, order-optimal results |
| GitHub | repository queries (single words, created since October 2026), 4 code queries, accounts SamMausberg, LabmemJiang, ehariri | none |
| Zenodo | title "matrix completion" 27, orthogonal and completion 3; abstract of 10.5281/zenodo.24781504 read | none |
| Hexagon | refreshed index, 10,261 records, titles and abstracts, 7 patterns, 27 hits | the author's papers only |
| aiXiv | 3 queries, 25 titles each | none |
| Citations | OpenAlex: Vu et al. 8, Tanner–Wei since 2023 42; Semantic Scholar: Romanov–Gavish 12 | none by title |

**Limits.** Semantic Scholar citations of 2112.14733: NOT PERFORMED (rate-limited), OpenAlex used instead. GitHub code search gave irrelevant hits and is weak evidence. The first GitHub batch and the first two Zenodo queries were malformed and are not counted. Not opened: Zenodo "Balanced Fourier certificates for circulant matrix completion" (23 November 2026); GitHub `GeXi-hub/complex-hadamard-matrix-results`; abstracts of "Near-Optimal Nonconvex Matrix Completion" and "Rank-Optimal Sample Complexity of Riemannian Gauss-Newton" (2026, found as citing titles). Rescan within seven days before any tag.

## Addendum, 26 December: the same recovery for fixed matrices

Compared against `fixed.tex` (SHA256 7c2afc86…). Search and reading only. The theorem: a fixed matrix whose spectral projections have evenly spread entries is recovered exactly, in polynomial time and with no spectral information, from D + δn² random entries, if the counted singular values are separated.

**Verdict.** No earlier statement found in the scope below.

**Nearest earlier work.**
- Kline, The sharp threshold for nuclear-norm completion of strongly incoherent matrices (Zenodo 25633180): fixed strongly incoherent matrices, but the threshold of one method, above a(2−a). Supplies the path comparison.
- Kline, Polynomial-time recovery of Hadamard matrices (Zenodo 25633195): every fixed Hadamard matrix from 42.5% of its entries. It uses that the entries are signs. **So for Hadamard matrices the new theorem, which needs more than one half, is weaker in the number of entries.** What it adds there is that the algorithm is told nothing about the matrix.
- Kline, unpublished working notes of 17 and 21 December 2026: exact recovery in polynomial time of one orthogonal matrix with evenly spread entries, random orthogonal matrices included, above one half of the entries.
- Candès and Tao, arXiv:0903.1476: strong incoherence, the source of the condition. Hariri, arXiv:2611.40571, and Yan et al., arXiv:2612.05894: fixed matrices, order-optimal nuclear norm, empty at proportional rank.

**Credits to add if the theorem enters the paper.** Earlier results in which a deterministic matrix with spread entries behaves like a random one, all for iterations or regressions on vectors: Dudeja, Lu and Sen, arXiv:2204.04281; Dudeja, Sen and Lu, arXiv:2208.02753; Gorini, Jones, Kunisky and Pesenti, arXiv:2604.11729 (Theorem 1.6, delocalized symmetric orthogonal matrices). None masks the entries of a matrix. The two Kline papers above.

| Where | What | Result |
|---|---|---|
| Web | 9 queries (4 extended): fixed matrix with repeated singular values, Hadamard erasures, universality with masks, full-rank completion with few singular values, Gorini et al., masked orthogonal matrices, December 2026 preprints, strong incoherence (2) | the author's repositories, otherwise none |
| arXiv API | 11 queries, all returned titles read; one new completion paper since 15 December (2612.38863, a software method) | none |
| GitHub | 7 repository queries since June 2026, 4 TeX code queries, 4 accounts; opened Episkoposian–Grigoryan (Walsh frames, frame erasures), L-iet (completion of partial Hadamard matrices by rows), GeXi-hub (Fourier phases), Mapika | none; different problems |
| Zenodo | 5 title queries | the author's two papers only |
| Hexagon | 10,276 records (15 new since the morning), titles and abstracts, 5 patterns, 15 hits; 3 further patterns in the morning, 13 hits | the author's papers only |
| aiXiv | 3 queries (25, 2 and 2 titles) | the author's papers only |
| Hexagon bibliographies | all 1,122 records from 2612.0724 on, no failed request, control found: works citing the author's completion, denoising or Hadamard recovery papers, He et al. or Blanchi | three, all the author's (2612.07240, 2612.07928, 2612.07930) |
| Citations | OpenAlex: Gorini et al. 6, Dudeja–Sen–Lu 69, Dudeja–Lu–Sen 108 recorded, listed titles read | none by title |

**Items left open in the previous addendum, now opened.** Circulant matrix completion (Zenodo 24453926): generic rank of circulant patterns, different problem. GeXi-hub: different problem. Near-Optimal Nonconvex Matrix Completion (arXiv:2609.17048) and Rank-Optimal Sample Complexity of Riemannian Gauss-Newton (arXiv:2611.01542): abstracts read, order-optimal low-rank results.

**Limits.** GitHub code search again gave irrelevant hits and is weak evidence. Full texts were not searched. A first check of Hexagon bibliographies failed its control and is not counted; the rerun is in the table. It matches identifiers (Hexagon, Zenodo, arXiv), so a citation by title alone would be missed, and 22 records had no bibliography. Rescan within seven days before any tag.

**Entered in the paper, 26 December.** Theorem 4 now covers fixed matrices. The credits listed above are in Section 1.3, in Appendix D and in the README.

## Addendum, 26 December: after the claims check

The [claims check](exams/claims/REVIEW.md) compared the text with this log and with the sources. Three points of credit followed. The sources named here were opened again before the text was changed.

- **Design of the iteration.** Xue, Yuan, Ma and Ma, arXiv 1802.03704v1, was listed above as a source to credit, and the paper did not cite it. Its Algorithm 1 refills the data and then applies a spectral denoiser, corrected so that the errors before and after each step are uncorrelated (Conditions 1 and 2). Section IV extends it to completion. With the step size equal to the inverse of the sampling rate and the filter of Section 5.2 it is the iteration of the paper. Section III-B of He et al., arXiv 2611.29179v1, makes the same correction. Both are now credited in Sections 1.3, 1.4 and 5.1 and in the README.
- **Theorem 2 with nothing revealed.** The first addendum said that this case was not searched. Two web searches were made: on packing and covering numbers in free entropy dimension, and on the metric entropy of sets of matrices with prescribed singular values. The first led to Jung, arXiv math/0207149v2 (Pacific J. Math. 211 (2003) 265-271), which describes free entropy dimension by packing numbers. With the formula for one variable (Shlyakhtenko, arXiv math/0504063v1, Sections 3.3 and 3.4.2) it gives the corresponding count for self-adjoint matrices. The second found no statement for prescribed singular values. Results were screened by title and summary. The orbital free entropy of Hiai, Miyamoto and Ueda, arXiv math/0702745, appeared among them and was not opened.
- **Thresholds of nuclear-norm minimization.** In both papers of Kline cited for them, success above the threshold uses a theorem of Blanchi. The text now says so.

## Addendum, 26 December: search before the release candidate

This search covers all main theorems, in the wording of the paper. Search and reading only.

**Verdict.** No earlier statement found in the scope below. The novelty statements are unchanged.

| Where | What | Result |
|---|---|---|
| Hexagon | 10,409 records, titles and abstracts, 10 patterns, control found; all 133 titles added since the last search read | nothing new |
| Hexagon bibliographies | the 133 new records, control found: works citing He et al., Romanov and Gavish, Blanchi, Xue et al., or the author's papers on completion, denoising and Hadamard recovery | none |
| arXiv API | control abs:"matrix completion" 1290; 10 queries: completion, recovery and sensing since 1 December 2026, free entropy and extensive rank since autumn 2026, orthogonal matrices determined by entries, Haar matrices, metric entropy of orbits and homogeneous spaces, message passing | none |
| GitHub | 7 repository queries, 6 code queries, accounts SamMausberg, LabmemJiang and ehariri, the collection OpenProblemsInNLA | the author's repositories, otherwise none |
| Zenodo | 5 queries; descriptions of 24781504, 24819168, 25339436 and 25401406 read | none |
| aiXiv | 5 queries, 25 titles each | the author's papers, otherwise none |
| AIRR | archive pages August to December 2026, 294 titles, screened by words in the title | none |
| Citations | Semantic Scholar: He et al. 0, Romanov and Gavish 12, Xue et al. 8, Xu et al. 12, Garamvölgyi et al. 2, Vu et al. 6. OpenAlex: He et al. 1, Blanchi 0, Romanov and Gavish 14, Xue et al. 9 | none by title |
| Web | 8 queries, 3 of them extended: orthogonal matrices determined by half of the entries, free entropy dimension and completion, the conjecture of Romanov and Gavish, known singular values, missing information, state evolution for completion, generic completion in the orthogonal group, Ky Fan norms | none |

**Opened.** Cavaliere, Nagasawa, Yokoi, Obuchi and Yoshino, arXiv 2510.17886v3: predictions by the replica method for factorization and completion when the rank grows much more slowly than the dimension. Banica, with two AI systems, Zenodo 25401406: entries of free quantum rotations, a different object, with free entropy dimension of rectangles of entries. Neither is cited.

**Added to the paper.** Kline, A Hadamard matrix is determined by a vanishing fraction of its entries, version 1.1.0, Theorem 1.1. It is the author's earlier result on the same question for Hadamard matrices, and the comparison after Theorem 4 had left it out.

**Limits.** GitHub code search again gave irrelevant hits and is weak evidence. Google Scholar was not searched. The AIRR pages for June and July 2026 came back empty. Full texts were not searched. A first pass over the Hexagon bibliographies failed for 59 records and one citation query was refused. Both were repeated with success. Kawabata and Dembo, Wu and Verdú, Wyner and Ziv, and Jackson, Jordán and Tanigawa are cited for background and were checked as bibliographic records only. Repeat the search if the tag comes more than seven days after this one.

## Addendum, 26 December: public Lean versions of Lemma 9

Before writing Lean for Lemma 9 (Successive pivots) we searched GitHub for a formal version of the lemma or of its main steps.

**Verdict.** No Lean version of the lemma was found. One of its small steps exists elsewhere.

- **Code search**, restricted to Lean, 16 queries: Schur complements and pivots, principal minors and positive definiteness, sampling without replacement, sums over injections, idempotent matrices with elimination, determinantal sampling, random coordinate projections, restricted invertibility, Schatten norms, and Blanchi by name.
- **Repository search**, 5 queries: random matrices, matrix concentration, determinantal processes, matrix completion, sampling without replacement. A first pass sent each query as one phrase and returned nothing. Only the second pass counts.
- **Opened in part.** `spitters/CatCrypt-core`, file `CatCryptCore/ForMathlib/EmbeddingFinSucc.lean` (MIT licence), proves that a sum over injective sequences splits off the first element. Our proof needs the same identity for the last element and proves it separately. `google-deepmind/formal-papers` has restricted invertibility and principal submatrices, and `Verified-zkEVM/VCVio` has drawing without replacement for programs. None of them states a bound on successive pivots.

**Limits.** GitHub code search returns at most a few files per query and is weak evidence. Hits were screened by file name, and only the files named above were opened.

## Addendum, 27 December: search for version 1.1.0

Version 1.1.0 adds proofs in Lean and makes no new claim of priority. We repeated the search for the days since the last one and looked for formal versions of the theorems proved in Lean. The queries ran on 27 December 2026 between 06:12 and 06:18 UTC.

**Verdict.** Nothing earlier was found for the theorems of the paper, and no Lean version of Theorem 1(b) or Theorem 3.

- **GitHub, Lean code**, 6 queries: matrix completion, orthogonal matrices determined by entries, Haar measure on the orthogonal group (2 queries), free entropy dimension, and recovery with singular values. Hits were screened by file name.
- **GitHub, repositories created since 24 December**, 6 queries: matrix completion, orthogonal matrix, free entropy, matrix recovery, orbit dimension, singular values. Only the author's repositories are on the subject.
- **Opened.** In `openai/math`, the folder `lean/OAI/Analysis/FreeEntropy` proves that two kinds of free entropy can differ. In `google-deepmind/formal-papers`, `HaarMinor.lean` is about the columns of a Haar matrix and `OrthogonalGroup.lean` about averages over subgroups. `MatrixCompletion/Completion.lean` in `AbdullahAlmanei/two-control-lean` completes one unitary matrix of order two, and `P015_MatrixCompletion.lean` in `pmaronow/llm-audit-lean` is about regression. None overlaps with the theorems here, and the Lean files here use none of them.
- **arXiv API**, 6 queries: matrix completion, entries of orthogonal matrices, free entropy, recovery with singular values, Haar measure and entries, Lean and random matrices. Three papers dated 22 December or later came up (2612.38863, 2612.38117, 2612.40048). None is on the subject, judged by title.
- **Hexagon**, listing pages 33 to 37 for December: 596 new titles, 2612.08433 to 2612.09085, screened by words in the title. None is on the subject.
- **aiXiv**, 2 queries. Hariri, Optimal Matrix Completion (2612.00474), is about matrices of low rank recovered by nuclear norm minimization, with Lean proofs. It is a different question.
- **Zenodo**, 1 query for matrix completion since 25 December: only the author's records are on the subject.
- **Citations of He et al.** on Semantic Scholar: one, on sample covariance matrices, not on the subject.

**Not performed.** OpenAlex refused the query twice because of its daily limit. AIRR, Google Scholar and general web search were not repeated.
