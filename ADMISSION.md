# Release record

**Current verdict: NOT YET ADMITTED.** Version 1.0.0 release candidate. Prepared 26 December 2026 by Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority.

## A random orthogonal matrix is determined by about half of its entries

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PASS for the candidate | [Searches and comparisons](audit/P1-SEARCH-LOG.md) of 25 and 26 December 2026, Section 1.3 of the paper, and the README. The searches found no earlier statement of the five main theorems. One case of Theorem 2, with nothing revealed, has a known relative for self-adjoint matrices, which the paper credits. For known singular values and exact data, the log sketches how the positive halves of Theorems 1 and 5 could follow from earlier papers. Those derivations have not been carried out. The last search, on 26 December 2026, found nothing earlier and added one citation of the author's own work. Limits: Hexagon was screened by title and abstract and AIRR by title, Google Scholar was not searched, and a few works cited for background were checked only as bibliographic records or abstracts. The log names them. The search must be repeated if the tag comes more than 7 days after it. |
| A1 · Claims and evidence | PASS for the candidate | [Reviews, findings and corrections](audit/README.md). Four examinations in separate contexts cover all numbered results, and three informed checks followed, one of them a comparison of Section 7 with its drafts. The review record names the last small changes that no reviewer has read. Theorems 4 and 25 and Corollary 26 are conditional on a theorem of Blanchi, or for orthogonal matrices on a theorem of Jiang and Xu, both in preprints. A review of the title, abstract, introduction, open questions and README against the theorems and the cited sources led to eight corrections, none to a theorem, the title, the abstract or the README introduction. |
| R1 · Reproduction and archive | PARTIAL | [Build and evidence](VERIFICATION.md), [citation](CITATION.cff), [correction policy](CORRECTIONS.md) and [license](LICENSE). [Manifest](MANIFEST.sha256). There is no tag, archive or DOI. |

**Obstacle.** Romanov and Gavish ([arXiv:1705.09958v2](https://arxiv.org/abs/1705.09958v2), p. 16) conjectured that the lower bound from counting parameters is asymptotically tight for recovering a matrix of given rank. The polynomial-time methods compared in Section 1.3 of the paper come close to that count in simulations, have a larger proved threshold, or are proved to converge only from a good starting point. **Reach.** The same method covers Gaussian measurements. Corollary 24 attains the conjectured count for square matrices of bounded norm, with vanishing average error.

The author approved the title, the abstract and the README introduction on 26 December 2026.

The primary object is a proof. The release has no numerical experiment, computer certificate or formal proof. No independent human expert has examined the manuscript. No repository has been published yet. The release is planned through the Zenodo GitHub integration, with the version DOI recorded after the deposited archive is verified.
