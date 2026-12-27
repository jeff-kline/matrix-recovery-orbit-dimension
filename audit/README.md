# Reviews and their dispositions

Record of 26 December 2026. All reviewers were AI systems. The examiners worked in contexts separate from the ones that wrote the proofs. The three informed checks below were made by the system that wrote the drafts of the proofs in question. None of these reviews is independent expert review, and no independent human expert has examined the proofs. A last review compared the title, abstract, introduction, open questions and README with the theorems and with the cited sources. The searches for prior work are in [P1-SEARCH-LOG.md](P1-SEARCH-LOG.md).

In each examination the reviewer first received the statement alone and saved its attempt to break it. Only then did it read the proof. Together the four examinations cover every numbered result of the paper. Theorems 4 and 25 and Corollary 26 remain conditional on Blanchi's Theorem 1.1, whose preprint states that no human has reviewed its mathematics.

## Reviews of this paper

| Record | Reviewer | Examined | Result |
|---|---|---|---|
| [transfer](exams/transfer/REVIEW.md) ([first report](exams/transfer/INITIAL.md), [statement](exams/transfer/statement.md)) | Claude Fable 5.2 | Lemma 16 and Lemmas 38 to 41, with Appendix C | Verified, given the classical facts that the report lists. Seven corrections |
| [uniqueness](exams/uniqueness/REVIEW.md) ([first report](exams/uniqueness/INITIAL.md), [statement](exams/uniqueness/statement.md)) | Claude Fable 5.2 | Theorem 3 with Section 4, Lemma 9 with Appendix A, formula (2), and the remark on Hadamard matrices that ends Section 4 | Verified. Seven corrections |
| [fixed](exams/fixed/REVIEW.md) ([first report](exams/fixed/INITIAL.md), [statement](exams/fixed/statement.md)) | Claude Fable 5.2 | Theorems 4 and 25, Corollary 26, Lemma 42, with Section 7 and Appendix D | Verified, given Blanchi's Theorem 1.1 and Lemmas 16, 17 and 38, which the other examinations cover. Four corrections to the paper |
| [threshold](exams/threshold/REVIEW.md) ([first report](exams/threshold/INITIAL.md), [statement](exams/threshold/statement.md)) | Claude Fable 5.2 | Theorems 1, 2, 5 and 11, Corollaries 12 and 24, Lemma 17, Propositions 21 and 22, with Sections 2, 3, 5, 6 and Appendix B | Verified, given Lemmas 9 and 16, which the first two examinations cover. Five corrections |
| [Informed check](reports/codex-check.md) | Codex, GPT-6.3-Astra, which wrote the drafts behind Section 7 and Appendix D | Lemma 32, Lemma 42, and every passage corrected after the first two examinations | Lemma 32 and all corrections right. One false inequality in the proof of Lemma 42, since repaired |
| [Second informed check](reports/codex-check-2.md) | Codex, GPT-6.3-Astra, as above | The [13 edits](inputs/codex-check-2/edits.diff) made to the proofs after the first informed check and the last two examinations | All 13 right. Two clarifications of nearby text |
| [Third informed check](reports/codex-check-3.md) | Codex, GPT-6.3-Astra, as above | Section 7 except the proof of Lemma 32, compared line by line with the three [drafts](inputs/codex-check-3) behind it | No failure of the recovery proof. One gap: the algorithm was not defined at order one. Four corrections of the text |
| [claims](exams/claims/REVIEW.md) ([first report](exams/claims/INITIAL.md), [statements](exams/claims/statements.tex)) | Claude Fable 5.2 | The title, abstract, Sections 1 and 8, the README and the bibliography, against the theorems and the cited sources. Not the proofs | Title, abstract and README introduction right. Eight corrections elsewhere, three of them about credit |

The numbers of equations in the first two reports are one lower than in the paper from (6) on. The examiners were told to work on paper. The threshold examiner also evaluated the inequality of Lemma 17 numerically at five points before reading the proof, and says so. Its report gives its effort setting as low to medium, which is a mistake: the last two examinations both ran at high effort, as the session records show and the author, who opened the sessions, confirms.

## Earlier reviews

These reviews concern earlier drafts, or a result that the paper assumes. They helped to form the proofs. The paper was written afresh after them, so we do not count them as reviews of its text. All were made by Codex.

| Record | Examined | Result | Relation to the paper |
|---|---|---|---|
| Recovery ([statement](exams/earlier-recovery/statement.md), [first report](exams/earlier-recovery/initial.md), [audit](exams/earlier-recovery/audit.md)) | The first recovery draft: approximate recovery above the threshold, and exact recovery of a matrix of given rank by a convex program | Verified, the exact part conditional on Blanchi, Theorem 7.1. Two corrections of wording | The first part became Theorem 1(a) for exact data, with Lemmas 16 and 17. Corrupted data came later. The second part is not in the paper |
| Equality ([statement](exams/earlier-recovery/boundary.md), [first report](exams/earlier-recovery/boundary-initial.md), [audit](exams/earlier-recovery/boundary-audit.md)) | Approximate recovery at the threshold itself | Verified, taking the other lemmas as given | Theorem 1(a) at equality, and the strict inequality in Lemma 17 |
| Converse ([statement](exams/earlier-converse/statement.md), [first report](exams/earlier-converse/lower-initial.md), [audit](exams/earlier-converse/lower-audit.md)) | Failure of every decoder below the threshold | Verified, conditional on a theorem about compressed projections | The paper proves Theorem 1(b) in another way, from Theorem 11, without that condition |
| Pivots ([statement](exams/earlier-converse/pivots.md), [first report](exams/earlier-converse/pivot-initial.md), [audit](exams/earlier-converse/pivot-audit.md)) | A determinant bound for sampled projections | Verified | Lemma 9 has a stronger probability bound and was examined again, in the uniqueness review |
| Blanchi, Theorem 1.1 ([audit](exams/blanchi-theorem-1-1/audit.md), [ledger](exams/blanchi-theorem-1-1/ledger.md); first reports on [probability](exams/blanchi-theorem-1-1/mart.initial.md) and [analysis](exams/blanchi-theorem-1-1/analytic.initial.md), then their audits, [probability](exams/blanchi-theorem-1-1/mart.audit.md) and [analysis](exams/blanchi-theorem-1-1/analytic.audit.md)) | The proof of the [theorem](https://hexagonmath.org/abs/2612.06537v1) that Theorems 4 and 25 and Corollary 26 assume, 23 December 2026 | Verified, in two halves that take each other's estimates as given | Made for an [earlier paper](https://doi.org/10.5281/zenodo.25587756), which applies the theorem to other projections. The fixed examination and the informed check found that its hypotheses hold in Section 7. The paper keeps the theorem as an assumption |

The drafts of Theorems 2, 3, 4 and 5 had no separate review before this paper was written.

## Findings and what was done

| Review | Finding | Correction in the paper |
|---|---|---|
| transfer 1 | Section 5.1, example: the squared norm does equal the predicted value at rate 1/2 | Exception stated |
| transfer 2 | Concentration is cited for the components of the orthogonal group, not for the whole group | Clause and citation added in Appendix C.2 |
| transfer 3 | Lemma 38: say that the polynomial is the same for every law, and define "fixed program" | Both added |
| transfer 4 | Lemma 40: unclear antecedent in the argument about marks | Passage rewritten |
| transfer 5 | Proof of Lemma 16: the error is a combination of deterministic edges, not deterministic | Corrected |
| transfer 6 | Lemma 16 does not say that the singular vectors are uniformly random and independent of the pilot set | Added to the statement |
| transfer 7 | Lemma 41: the product must be rotated so that it begins with a letter | Added |
| uniqueness 1 | Lemma 13: rotations must have determinant one, and the theorem cited is one-sided | Corrected, for orders at least 5 |
| uniqueness 2 | Lemma 13, end: divide by the probability of a component | Corrected. There are at most two components, of equal probability |
| uniqueness 3 | Lemma 14: two properties hold for generic matrices only | Corrected in the proof. The statement already said generic |
| uniqueness 4 | Section 4.5: two symbols undefined | Defined |
| uniqueness 5 | Section 4.1: measurable should mean Borel | Added |
| uniqueness 6 | Appendix A uses three letters that have another meaning elsewhere | Sentence added |
| uniqueness 7 | Lemma 13: "open set of generic points" | Reworded |
| informed check | Appendix D, proof of (46): an odd term is not always at most half the sum of its even neighbors when the coefficients are included | Replaced by the inequality for monomials, with larger coefficients. Bound (46) and Lemma 42 are unchanged |
| fixed 1 | Theorems 4 and 25 hold for every accuracy at once only if the random choices do not depend on it | Said in Section 7.2 |
| fixed 2 | The statement given to the examiner did not name Lemmas 16, 17 and 38 as assumptions | Nothing to correct in the paper, which proves them |
| fixed 3 | Corollary 26 does not name the constants of (31) and (32) | Named |
| fixed 4 | Lemma 34: the list of small matrices should include the transposes of the partial isometries | Added |
| fixed 5 | Lemma 27: the mean on each component needs order at least 3 | Added |
| threshold 1 | Section 5.3: a computable order of the programs does not bound the cost of each. Say how they are listed and what valid means | Programs are listed by length of description, with step counts and degrees in unary, as in Section 7.2 |
| threshold 2 | After Lemma 17: the strict inequality fails when all singular values tend to zero in the limit law and the revealed fraction tends to zero | Exception stated. The proof of Theorem 1(a) already treated it separately |
| threshold 3 | Appendix B.1: more exact reference to Capitaine et al. | Corrected after reading the source |
| threshold 4 | Lemma 7, proof of (8): the nets are over pairs of unit vectors | Reworded |
| threshold 5 | Section 6 and Appendix B.1 cite a lemma of an earlier paper for more general matrices than it states | The text now refers to its proof |
| second informed check 1 | Section 7.9: after the clarification in Section 7.6, "not revealed in round t" can include a position whose bit is zero | Now "still missing after round t", in both places |
| second informed check 2 | Proposition 21: its first case uses Lemma 20, which needs a positive fraction of revealed entries | The case of fraction zero is now proved first |
| third informed check 1 | Section 7.2: at order one Step 1 divides by zero, and the sizes should be tested before any set is drawn | Orders below 4 return zero, and the tests come first |
| third informed check 2 | Section 7.3: after passing to a subsequence, "for large n" can depend on the subsequence | Said. The uniform statement is proved in Section 7.10, as before |
| third informed check 3 | Section 7.8, introduction: the map that spreads errors in two steps is the one with squared entries | Reworded. Lemma 34 and its use were right |
| third informed check 4 | Section 7.9: sign of the coefficients in the second round | Corrected. Only their squares are used |
| third informed check 5 | Section 7, opening: the linear term for an orthogonal matrix is exactly half of it only at even orders, and a wrong guess need not give a wrong solution | Both sentences corrected |
| claims 1 | An earlier algorithm of the same design, by Xue, Yuan, Ma and Ma, was in the search log and not in the paper | Credited in Sections 1.3, 1.4 and 5.1 and in the README, with the same correction in He et al. |
| claims 2 | Two earlier thresholds for the nuclear norm were cited without saying that success above them rests on Blanchi, and one without random singular vectors | Said in Section 1.3 and, for the one that it mentions, in the README |
| claims 3 | Section 1.2 announced Theorem 4 without its assumption, and twice left out that nonzero singular values must stay away from zero | Both added |
| claims 4 | Section 8 could be read as saying that Theorem 3 is only local | Reworded: the limitation is for a fixed matrix |
| claims 5 | The sentence before Theorem 5 did not say Gaussian, and could be read as failure for every matrix below the threshold | Replaced by two sentences, one for each half |
| claims 6 | The case of Theorem 2 with nothing revealed was not searched, and has a known relative in free probability | Searched, and Jung credited, in Section 1.3 and in the README |
| claims 7 | README: a pronoun could refer to Theorem 4 instead of the earlier theorem of Kline | Reworded |
| claims 8 | README: Theorem 3(a) is not a limit, it holds at every order | Exception stated |

The point of transfer 2 and uniqueness 1 also occurred in Lemmas 27 and 32, which were written later, and was corrected there. The informed check read these corrections and found them right. The examiners have not read them. The repair of the proof of (46) follows the proposal in the informed check. The fixed examiner was given the text without the repair. Its report states the correct bound and does not mention that the printed step was false. The second informed check read the final wording of that repair and all corrections made after the last two examinations, and found them right. The third informed check read the two places in Section 7.9 that were changed after the second. No reviewer has read the final wording of the other changes made since the second check: the case of fraction zero in Proposition 21 and the condition on traces in Appendix B.1, both of which follow wording proposed in that check, and the corrections made after the third. No theorem or lemma statement changed. Suggestions that a reviewer marked as optional were not adopted: conditions (25) only for earlier steps, an unused clause at the end of Lemma 39, two remarks on Lemma 40, two explicit identities in Sections 4.5 and 4.6, and a slightly sharper bound in Lemma 14. Of the optional suggestions in the last two reports one was adopted, a sentence in Section 7.6 on bits that the design leaves open. The others were a larger constant in Lemma 32, a smaller one in Section 7.1, and remarks on Lemmas 19, 29 and 37 and on Section 3.2. Of those in the third informed check one was adopted, an explicit step before (41). The others were another letter for the numbers in the descriptions, a fuller account of how descriptions are encoded, and two clauses on uniformity.

The claims review changed sentences and references, not theorems or proofs. Of its optional suggestions seven were adopted: the resolution in the remark on Theorem 11, the constants for which random singular vectors are evenly spread, the kind of denoiser in He et al., which negative results rest on one estimate, the fraction of entries used by the iteration, the meaning of unique in Section 8, and identifiers for three references. The others concern phrases that the nearby text already makes precise. The review lists the sources that it did not open. Its author has not read the final wording of these changes. For findings 1, 2 and 6 the sources were opened again before the text was changed. Two references were added then and one later, so the numbers that this report gives to references from [21] to [27] are one lower than in the paper, and from [28] on two lower.

After the claims review one sentence was added to Section 1.2 and one to the README, on recovery of Hadamard matrices without regard to computing time. They cite an earlier [paper](https://doi.org/10.5281/zenodo.25452098) of the author, and were compared with its Theorem 1.1. No reviewer has read them.

The two corrections from the earlier recovery review, and its optional remarks on rounding, were made in the next draft at the time.

## Lean statement of Lemma 9

[lean-statement-check.md](lean-statement-check.md) compares the Lean statement of Lemma 9 with the paper, before any proof was written. An AI reviewer that had not seen the plan for the proof wrote it from the files alone. Verdict: equivalent, no defects. It found two imprecise comments in `Defs.lean`. Both were reworded, and the first two of its three suggestions were adopted as comments. The definitions and the statement are unchanged. The third suggestion, a version for random sets and for other index types, was carried out later: `card_not_posDef_le` in `lean/OrthogonalCompletion/SetSample.lean`.

## Lean statement of local uniqueness for a fixed matrix

[lean-statement-check-2.md](lean-statement-check-2.md) compares the Lean theorems on local uniqueness with the remark on Hadamard matrices that ends Section 4, before the proofs were complete. An AI reviewer that had not seen the proofs made it from the files alone. Verdict: the two theorems imply the remark and add a rate, no defects. It found one comment that did not state its theorem, since rewritten. It also noted that the Lean theorems say that the matrix is isolated, which is weaker than the property of tangent directions in the paper's lemma on local uniqueness.

## Lean statement of Theorem 3(b) for orthogonal matrices

[lean-statement-check-3.md](lean-statement-check-3.md) compares the Lean statement of Theorem 3(b), in the case where all singular values are one, with the paper. The proof in Lean was open at the time. It has since been completed without a change to the statement, which is now in `lean/OrthogonalCompletion/TitleTheorem.lean`. An AI reviewer made the comparison from the files alone. Verdict: equivalent, no defects. Of its two suggestions on comments one was adopted: the header of `RandomOrthogonal.lean` says that the product of the paper's two random matrices is again uniformly random. At the time it added that this step was not formalized. The step has been formalized since, in `lean/OrthogonalCompletion/HaarProduct.lean`, and the header now names the theorem for this product. The other suggestion, a remark that a certain set is always measurable, is recorded in the report.

## Lean statement of Theorem 3(a)

[lean-statement-check-4.md](lean-statement-check-4.md) compares the Lean statement of Theorem 3(a), for every list of singular values, with the paper. It also covers two statements for orthogonal matrices, one of them Theorem 3(b) for $S=I$ with $X=UV^\top$. At the time, some lemmas that the Lean proof imports had no proof yet. It has since been completed without a change to the statements. An AI reviewer that had not seen this work made the comparison from the files alone. Verdict: equivalent, with remarks on comments only. The one required change, an outdated comment, and all five optional ones were made. The definitions and the statements are unchanged.

## Lean statement of Theorem 3(b) for all singular values

[lean-statement-check-5.md](lean-statement-check-5.md) compares the Lean statement of Theorem 3(b), for every list of singular values, with the paper. The proof in Lean was open at the time of the comparison. It has since been completed without a change to the statement. An AI reviewer that had not worked on the text or the Lean files made it from the files alone; its session contained general notes on the status of the project, as the report says. Verdict: equivalent, no required changes. All six optional changes, which concern comments, were made. The definitions and the statement are unchanged.

## Lean statement of Theorem 1(b)

[lean-statement-check-6.md](lean-statement-check-6.md) compares the Lean statement of Theorem 1(b), in `lean/OrthogonalCompletion/Approximate.lean`, with the paper. The proof in Lean was open at the time of the comparison. It has since been completed without a change to the statement. An AI reviewer that had not worked on the text or the Lean files made the comparison from the files alone. Verdict: equivalent, no required changes. Four of its five optional remarks, which concern comments, were adopted. The two facts suggested as lemmas are steps of the proof in `BlockCount.lean`. The definitions and the statement are unchanged.

## Map from the Lean theorems to the paper

[lean-fidelity-map.md](lean-fidelity-map.md) says for each of the 117 declarations in the axiom report which numbered result of the paper it states or helps to prove. The table in the main README is based on it.

## Sentences about Lean in version 1.1.0

[lean-prose-check.md](lean-prose-check.md) compares the sentences about the Lean proofs in the paper, the README and the records with the Lean files. An AI reviewer made it on 27 December 2026 by reading only. It found that the Lean theorems for Theorems 1(b) and 3 and Lemma 9 say what the paper says, and that the sentences in the paper and in `lean/README.md` are true. In the README, the map and the records, seven items had to be corrected and three could mislead. All ten were changed. The report lists what it could not check, among other things the CI runs and the comparison with version 1.0.0. Its last part is a second look at the changed sentences by the same reviewer. It found one more sentence to correct, in this section, and that was done.

## Route of the Lean proof of Theorem 3(b) for orthogonal matrices

[codex-lean-route.md](reports/codex-lean-route.md) is a check by Codex, GPT-6.3-Astra, of the [planned route](inputs/lean-route/route-version-1.md) of this proof, before the work in Lean on its main steps. It is an informed check: Codex had worked on the mathematics of the paper. Verdict: repairable, no fundamental obstruction. It found one gap in the explanation of Step 5, with two repairs, and proposed two simpler arguments: reflections in place of coordinate charts, and a packing argument in place of the inverse function theorem. Both were checked by hand by Claude and are adopted. This concerns the proof in Lean. It is not a new review of the proof in the paper.

## Files

`exams/` holds the statements given to the reviewers and their reports. `inputs/` holds the texts they examined: the excerpts of this paper as they were before the corrections, the two files of the informed check in which it examined a lemma, and the earlier drafts. For the claims review `inputs/claims/` has the four source files that were changed afterwards, the README, and the list of what to check. `SHA256SUMS` there covers all files that the reviewer received, including those not copied. The copy of Section 7 that it read is `inputs/codex-check-3/convex.tex`, and the other source files are unchanged. Statements in the earlier drafts, including those about credit, are superseded by the paper.

The reports are as returned, except in the files below, where local paths and links to unpublished working files were removed. The second column is the SHA-256 of the original, which some reports cite. The original of `mart.audit.md` and `analytic.audit.md` named a temporary copy of the extracted text of Blanchi's preprint.

| File | SHA-256 before the change |
|---|---|
| `exams/uniqueness/REVIEW.md` | `bc4c50a15235ef842a327759afef6be2218906e1562d2baea57e8f7c309e7b65` |
| `exams/earlier-converse/lower-audit.md` | `9e1db37bc42429e530276addaa9fe9a0934da12c3bbe2353f78f4367d1e0d9d3` |
| `exams/earlier-converse/pivot-initial.md` | `3ae41de2c38a77e88cce38402d291a1981c11d74220b15e516288514a7fa419a` |
| `exams/blanchi-theorem-1-1/audit.md` | `3ecb3e9d0b39a14760be34cf99bf79f1661eaa57cf5398ee71d0e31080a767c0` |
| `exams/blanchi-theorem-1-1/ledger.md` | `7de1750a240ec56f4da373750a93a389573569161f92c2e57bfc7134a4585ca7` |
| `exams/blanchi-theorem-1-1/mart.audit.md` | `1e1c769024207a0fa34ae803684640cc1aa8c115dca1d8c4ac75aeb78af5d8f8` |
| `exams/blanchi-theorem-1-1/analytic.audit.md` | `f6be22a199f339ac81e5290de883017a0cc9e66d252764ef7a45f5fa2e07c602` |
| `reports/literature-comparisons.md` | `cec5fa85603d4508a8cbcdda9b3abead09ac68b117191d8c56a679e3ff975449` |
| `reports/first-literature-screen.md` | `4ec1141e8aacf36adbd4db4bc171efb63ee3bb33f5b822fc41be4a91ff43e41f` |
| `reports/codex-check.md` | `2086a0e1e3292a7476f2ee3ecca1d58d40c088b57362bbb27294749c57b2a788` |
| `exams/threshold/INITIAL.md` | `f89964907a602d81877e2a65fbae20462e0a6a89ef89503c50813fc0bd78098d` |
| `reports/codex-check-2.md` | `7a31d84121d28bacd3c55f28ff5f62c3d6d395f25bbc13fa2e1ca07326476e5d` |
