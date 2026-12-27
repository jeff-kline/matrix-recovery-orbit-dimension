# Release record

**Current verdict: ADMITTED.** Version 1.1.0, 27 December 2026. Version 1.0.0 was admitted on 26 December 2026. Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority.

## Version 1.1.0

27 December 2026. This version adds proofs in Lean 4 of Theorem 3, Theorem 1(b), Lemma 9 and steps of other proofs. No theorem or proof in the paper changed. The paper has a new section on the formal proofs and a new last sentence in its abstract.

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PASS | The version makes no new claim of priority. [A search on 27 December 2026](audit/P1-SEARCH-LOG.md) found nothing earlier and no Lean version of the theorems. The log names the searches that were not performed. |
| A1 · Claims and evidence | PASS | [A map](audit/lean-fidelity-map.md) connects each of the 117 listed Lean declarations with the paper. AI reviewers compared the main formal statements with the paper ([review record](audit/README.md)). An AI reviewer [compared every sentence about Lean](audit/lean-prose-check.md) with the Lean files, and what it found wrong was corrected. The report lists what it could not check. |
| R1 · Reproduction and archive | PASS | The Lean build passed on GitHub on the tagged commit, with the axiom report on file ([verification record](VERIFICATION.md)). `make verify` and `make paper` were repeated on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one. Tag, archive and DOI: see Publication below. |

The author approved the new wording on 27 December 2026: the last sentence of the abstract, the section on the formal proofs and the release history in the paper, the README section and bullet on Lean, the new text in the README of the Lean folder, and the release notes.

**Publication.**
- GitHub published v1.1.0 on 27 December 2026 at 09:46 UTC. The annotated tag `v1.1.0` (tag object 3a3e9da, tagger the author's GitHub noreply identity) points to commit c7a31d1a15f49541ce5b73b327a0c2ac49a7625b. [Release](https://github.com/jeff-kline/matrix-recovery-orbit-dimension/releases/tag/v1.1.0)
- Zenodo record 25682922: version DOI [10.5281/zenodo.25682922](https://doi.org/10.5281/zenodo.25682922), all versions [10.5281/zenodo.25664658](https://doi.org/10.5281/zenodo.25664658). Title, creator, version v1.1.0, date, license GPL-3.0 and repository link match, and both DOIs resolve.
- The Zenodo file `jeff-kline/matrix-recovery-orbit-dimension-v1.1.0.zip` (1587568 bytes, MD5 df2b90f32cbd85ee9e7f38c8165b0c9a, SHA-256 aad7996dc22300972ee34d34b87617f849b071193cd1d1f019f3855a8ee4ee80) is byte-identical to the GitHub `zipball/v1.1.0` downloaded twice and pinned before the release. As a secondary check, `git archive v1.1.0` gave identical bytes twice; it is not expected to equal the provider zipball.
- Site entry: [jeff-kline.github.io](https://jeff-kline.github.io/#project-matrix-recovery-orbit-dimension), commit a7bf8b5, deployed and read back on 27 December 2026, with the repository link, the version DOI and a sentence on the Lean proofs that the author approved.
- Hexagon deposit: [hexagon:2612.09216v1](https://hexagonmath.org/abs/2612.09216), 27 December 2026, CC BY 4.0, subject math.PR with cross-lists math.IT and math.OC. Hexagon compiled it from the 13 `.tex` files in `paper/` at commit 9c0be90, unchanged. Its source download is byte-identical to the upload, and its text is identical to the living PDF apart from Hexagon's identifier stamp.

## Version 1.0.0

This is the record for version 1.0.0 of *A random orthogonal matrix is determined by about half of its entries*, as admitted on 26 December 2026.

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PASS | [Searches and comparisons](audit/P1-SEARCH-LOG.md) of 25 and 26 December 2026, Section 1.3 of the paper, and the README. The searches found no earlier statement of the five main theorems. One case of Theorem 2, with nothing revealed, has a known relative for self-adjoint matrices, which the paper credits. For known singular values and exact data, the log sketches how the positive halves of Theorems 1 and 5 could follow from earlier papers. Those derivations have not been carried out. The last search, on 26 December 2026, found nothing earlier and added one citation of the author's own work. Limits: Hexagon was screened by title and abstract and AIRR by title, Google Scholar was not searched, and a few works cited for background were checked only as bibliographic records or abstracts. The log names them. The tag was made the same day. |
| A1 · Claims and evidence | PASS | [Reviews, findings and corrections](audit/README.md). Four examinations in separate contexts cover all numbered results, and three informed checks followed, one of them a comparison of Section 7 with its drafts. The review record names the last small changes that no reviewer has read. Theorems 4 and 25 and Corollary 26 are conditional on a theorem of Blanchi, or for orthogonal matrices on a theorem of Jiang and Xu, both in preprints. A review of the title, abstract, introduction, open questions and README against the theorems and the cited sources led to eight corrections, none to a theorem, the title, the abstract or the README introduction. |
| R1 · Reproduction and archive | PASS | [Build and evidence](VERIFICATION.md), [citation](CITATION.cff), [correction policy](CORRECTIONS.md) and [license](LICENSE). [Manifest](MANIFEST.sha256). `make verify` and `make paper` were repeated on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one. Tag, archive and DOI: see Publication below. |

**Obstacle.** Romanov and Gavish ([arXiv:1705.09958v2](https://arxiv.org/abs/1705.09958v2), p. 16) conjectured that the lower bound from counting parameters is asymptotically tight for recovering a matrix of given rank. The polynomial-time methods compared in Section 1.3 of the paper come close to that count in simulations, have a larger proved threshold, or are proved to converge only from a good starting point. **Reach.** The same method covers Gaussian measurements. Corollary 24 attains the conjectured count for square matrices of bounded norm, with vanishing average error.

The author approved the title, the abstract and the README introduction on 26 December 2026.

The primary object is a proof. The release has no numerical experiment, computer certificate or formal proof. No independent human expert has examined the manuscript. The [repository](https://github.com/jeff-kline/matrix-recovery-orbit-dimension) has been public since 26 December 2026 and is maintained by the author. The archive route is the Zenodo GitHub integration.

**Publication.**
- GitHub published v1.0.0 on 26 December 2026 at 18:06 UTC. The annotated tag `v1.0.0` (tag object eb87484, tagger the author's GitHub noreply identity) points to commit 3c6619440e6d790e359c29a05a0bfa3ecda5665e. [Release](https://github.com/jeff-kline/matrix-recovery-orbit-dimension/releases/tag/v1.0.0)
- Zenodo record 25664659: version DOI [10.5281/zenodo.25664659](https://doi.org/10.5281/zenodo.25664659), all versions [10.5281/zenodo.25664658](https://doi.org/10.5281/zenodo.25664658). Title, creator, version v1.0.0, date, license GPL-3.0 and resource type match, and both DOIs resolve.
- The Zenodo file `jeff-kline/matrix-recovery-orbit-dimension-v1.0.0.zip` (1175508 bytes, MD5 fff6166626794308ec82124e3c26cbac, SHA-256 4ac1f46b6b64b7df3b5f46789d6c0fc7be3c39bf114c38eddd0ac96e0e85b887) is byte-identical to the GitHub `zipball/v1.0.0` downloaded twice and pinned before the release. As a secondary check, `git archive v1.0.0` gave identical bytes twice; it is not expected to equal the provider zipball.
- Site entry: [jeff-kline.github.io](https://jeff-kline.github.io/#project-matrix-recovery-orbit-dimension), commit 15ea3ff, deployed and read back on 26 December 2026, with the repository link and the version DOI.
