# Check of the prose about the Lean proofs, version 1.1.0 candidate

*Filed copy. The second look was added at the end, and the target of one quoted link was changed so that it works from this folder. Nothing else was changed.*

- **Reviewer:** Claude, model ID `claude-opus-5-6` (AI).
- **Date:** 27 December 2026. **Commit:** 519962f (frozen copy). All 13 hashes in `checked-files.sha256` and all 233 lines of `MANIFEST.sha256` matched.
- **Read:** the texts listed in the task; the statements, the definitions they use and the headers in the Lean files behind every theorem that the texts name; the proof bodies where a text describes the route; both audit files, the axiom report, the workflow, the build script and the Makefile; `paper.txt` and the `.tex` files for the statements and for what each proof cites; the six statement checks and the Codex route report.
- **Not read:** most Lean proof bodies, line by line; the mathematical review reports under `audit/exams/`; the validity of any proof. Nothing was compiled or run.
- **What else I saw:** I opened only this folder. My session also began with the owner's general instructions and an index of project notes, which has status lines on this project. So this is not a blind check. I did not use those notes as evidence. I made a few temporary search lists outside the folder and changed nothing in it.

## Verdict: CHANGES NEEDED

7 MUST FIX, 3 SHOULD FIX, 7 NOTES.

The main claims are right. The Lean theorems for Theorem 1(b), Theorem 3(a), Theorem 3(b) and Lemma 9 say what the paper says, and the abstract, the section in the paper, the last sentence of the README introduction, the "What is new" bullet and `lean/README.md` are true. No must-fix item concerns one of these theorems. Three of the seven are in the map (`audit/lean-fidelity-map.md`), two are outdated sentences in `audit/README.md`, one is a cell in the last row of the README table, and one is a count repeated in four files. Items 5, 6 and 7 are literally false but of small consequence.

## Findings

### 1. MUST FIX. `audit/lean-fidelity-map.md:40`

> "The Lean proof does not go through Lemma 9."

False. It does, in three steps:

- `most_masks_rowRigid` calls `card_not_prescribable_le` (`lean/OrthogonalCompletion/RowRigid.lean:215`).
- `card_not_prescribable_le` calls `card_not_posDef_le` (`FlatBlocks.lean:382`).
- `card_not_posDef_le` calls `successive_pivots` (`SetSample.lean:82`).

The header of `FlatBlocks.lean` (lines 9–12) says so too: "so by Lemma 9 their entries at most sets of positions are arbitrary".

Replacement: "Its proof uses Lemma 9, and its conclusion is proved after two rows are deleted. The Lean proof also uses Lemma 9, but at specially built matrices in place of random ones."

### 2. MUST FIX. `audit/lean-fidelity-map.md:10`

> "`card_not_posDef_le` is Lemma 9 for sets, also used for Theorem 1(b)."

False. The proof of Theorem 1(b) does not use `card_not_posDef_le`. It uses `most_masks_see` (`Approximate.lean:84`), which uses `fma_card_not_det_le` (`FastMasks.lean:297`), which calls `successive_pivots` directly (`FastMasksDet.lean:86`). There `card_not_posDef_le` occurs only in a comment. Its real other uses are in Theorem 3(b), at `FlatBlocks.lean:382` and `RowCounts.lean:359`, and in the separate proof for $S=I$, at `GoodMasks.lean:159`.

Replacement: "`card_not_posDef_le` is Lemma 9 for sets. It is also used in both proofs of Theorem 3(b). Theorem 1(b) uses `successive_pivots` directly."

### 3. MUST FIX. `audit/lean-fidelity-map.md:18`

> "Lemma 14, in the form that the proof uses, and the two properties of the positions stated after it"

Stronger than the Lean theorems. The paper's first property is that every row and every column contains at least $D/n+2$ revealed entries. `most_masks_rowCount` (`RowCounts.lean:345`) gives at least `rowDim s` entries in every row. This number is the paper's $w$, which is at most $D/n+2$. Columns come later, by transposition (`Recovery.lean:219`, `339–406`). The paper's second property is for every position $(i,k)$. `most_masks_linkedTwice` (`TwoLinks.lean:144`, definition at line 18) is for the missing positions only.

Replacement: "Lemma 14, in the form that the proof uses, and weaker forms of the two properties of the positions stated after it, which are enough: every row has at least $w$ revealed entries, and every missing position completes two rectangles."

### 4. MUST FIX. `README.md:82`, middle column

> "| Theorem 2, and all other lemmas, propositions and corollaries | yes, using the cited results | no |"

By the rule for this column the entry is false for nine of the results in this row. Their proofs cite no outside theorem, directly or through a lemma of the paper:

- Lemma 8 uses only Lemma 7, whose own entry is "yes".
- Lemma 18 has no citation. Lemma 19 uses only the bounds of Lemma 18.
- Proposition 22 has no citation.
- Lemmas 28 and 30 have no citation. Lemma 29 uses only Lemma 28, and Lemma 31 only Lemma 30.
- Lemma 34 has no citation.

The error understates the paper. The Lean column ("no") is right for the whole row.

Replacement, which also settles note 11:

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorems 4 and 25, Corollary 26, Lemmas 32 and 36 | yes, assuming a theorem of Blanchi, or for orthogonal matrices one of Jiang and Xu | no |
| Lemmas 8, 18, 19, 28–31 and 34, Proposition 22 | yes | no |
| Theorem 2, and all other lemmas, propositions and corollaries | yes, using the cited results | no |

### 5. MUST FIX (small). The count "117 theorems", in four files

> `audit/lean-fidelity-map.md:3`: "The axiom report lists 117 Lean theorems."
> `audit/README.md:115`: "each of the 117 theorems in the axiom report"
> `VERIFICATION.md:17`: "The report covers 117 theorems"
> `ADMISSION.md:12`: "each of the 117 listed Lean theorems"

The report has 117 entries, but one of them, `SuccessivePivots.elim`, is a definition (`lean/SuccessivePivots/Elimination.lean:19`, `noncomputable def elim`). The other 116 are theorems. `README.md:67` has it right: "117 listed declarations".

Replacement: "117 declarations" in all four places. In the map: "The axiom report lists 117 Lean declarations, 116 theorems and one definition (`elim`)." In `VERIFICATION.md:15` and `:19`, "each listed theorem" should be "each listed declaration".

### 6. MUST FIX (small, outdated). `audit/README.md:91`

> "The third suggestion, versions for random sets and for other index types, is left for later work."

No longer true. `card_not_posDef_le` (`lean/OrthogonalCompletion/SetSample.lean:73`) is Lemma 9 for sets of $k$ coordinates and for any finite index type, with positive definiteness as its conclusion. That is the suggested version.

Replacement: "The third suggestion, a version for random sets and for other index types, was carried out later: `card_not_posDef_le` in `lean/OrthogonalCompletion/SetSample.lean`."

### 7. MUST FIX (small, outdated). `audit/README.md:99`

> "the header of the file now says that the product of the paper's two random matrices is again uniformly random, and that this step is not formalized."

The header no longer says that the step is not formalized. `RandomOrthogonal.lean:11–13` now reads: "Such a product is again a Haar matrix, by invariance. The theorem for this product is `random_orthogonal_product_determined` in `Impossibility.lean`." The change was the one required by the fourth statement check.

Replacement: "Of its two suggestions on comments one was adopted: the header of `RandomOrthogonal.lean` says that the product of the paper's two random matrices is again uniformly random. At the time it added that this step was not formalized. It has been formalized since, in `lean/OrthogonalCompletion/HaarProduct.lean`, and the header now names the theorem."

### 8. SHOULD FIX. `README.md:88`

> "The proof treats one guess at a fixed accuracy $\varepsilon$ while $n$ grows, so it does not give Theorem 2, 5(b) or 11."

The conclusion is true, but the reason is wrong for Theorem 5(b). That theorem also has one guess and a fixed $\varepsilon$, and the paper proves it with the same list bound for a list of one matrix. The Lean theorem does not give it because its data are revealed entries (`ApproximateDefs.lean`, `approximationProbability`, `revealed`), while Theorem 5 is about Gaussian measurements.

Replacement: "The proof treats one guess at a fixed accuracy $\varepsilon$ while $n$ grows, so it does not give Theorem 2 or 11. It is about revealed entries, so it does not give Theorem 5(b), on Gaussian measurements."

### 9. SHOULD FIX. `audit/lean-fidelity-map.md:12`

> "the same case. A separate proof, not needed for the general theorem."

The proof for $S=I$ as a whole is not needed. But three theorems listed in this row are used for the general theorem: `haar_zeros_eq_zero` (`GenericRank.lean:47`, `Entries.lean:34`), `volume_zeros_eq_zero` through it, and `cosineMatrix_sq_le` (`Coloring.lean:181` and `188`). The first two also serve Theorem 3(a), through `exists_generic_rank`. In the same way `exists_generic_rank` and `null_of_local_null`, listed as steps of Theorem 3(a) (line 15 of the map), also serve Theorem 3(b) (`RowRigid.lean`, `RowSpace.lean`, `TwoRotations.lean`).

Replacement: "the same case. This is a separate proof, and the general theorem does not use it. Three of its tools, `volume_zeros_eq_zero`, `haar_zeros_eq_zero` and `cosineMatrix_sq_le`, are used for the general theorem too."

### 10. SHOULD FIX. `VERIFICATION.md:19`

> "An AI reviewer that had not seen the proofs compared the main formal statements with the paper."

Stronger than the reports. There are six reports from separate checks. Only the second says that the reader "had not seen the proofs". The examiner of Theorem 3(a) read all of `Impossibility.lean`, which holds the proof, and refers to it: "The event is measurable, and this is shown inside the proof" (`audit/lean-statement-check-4.md`, clause table). The report on Theorem 3(b) says that its session held general project notes, "so this was not a blind review". `README.md:96` and `ADMISSION.md:12` say only that AI reviewers compared the statements, which is true.

Replacement: "AI reviewers compared the main formal statements with the paper, in six checks. They judged the statements, not the proofs. The [review record](README.md) links the reports, which say what each reviewer had seen."

### 11. NOTE. `README.md:81` and `VERIFICATION.md:7`

"the later lemmas of Section 7 that use it": only one lemma does, Lemma 36. Lemmas 33, 34 and 35 do not use Lemma 32. Naming it makes clear that each of the 42 results is covered once.

### 12. NOTE. `README.md:78`

The cell of Lemma 13 could also name Lemma 9, which its proof uses directly and which is fully proved in Lean. The cell of Lemma 10 does this. The present cell is true.

### 13. NOTE. `README.md:79`, middle column

"yes" for Lemma 14 is borderline. Its proof cites nothing, but the word "generic" in it rests on the introduction of Section 4, which cites an outside source for the fact that the zero set of a nonzero analytic function has volume zero. I would leave it.

### 14. NOTE. Two file headers

`RowRigid.lean:10` says "This is the lemma "Local uniqueness" of the paper". The file treats two deleted rows only, as the rest of its sentence says. `RowSpace.lean:11` says "This is the lemma "Where a deleted row can lie" of the paper", while its listed theorem `ae_locallyRowGood` is a consequence of that lemma and of (21). "This is the case of two deleted rows of the lemma …" and "This is the form of the lemma … that the proof of Theorem 3(b) uses" would be exact. The README and `lean/README.md` do not repeat the loose wording. I found no other header that claims more than its file proves.

### 15. NOTE. `README.md:74` and `:90`

`exists_block_width` (`BlockCount.lean:313`) proves one side of the last claim of Lemma 6 in the form needed for Theorem 1(b): for every $b<d(\nu)$ some fixed width leaves more than $bn^2$ fast directions for all large $n$. The README says that "the limiting law of the speeds" is not formalized, which is true. A clause could be added; none is needed.

### 16. NOTE. `audit/lean-fidelity-map.md:24`

"These bounds take the place of the volume of the group" fits `measure_mul_haar_le`, `haar_cayley_image_le` and `haar_prod_image_le`. The other three theorems of the row are the volume of a ball, an estimate by fibres, and the measurability of a set. "The first three take the place of …" would be exact.

### 17. NOTE. `audit/README.md:103`

"The proof in Lean was open at the time" (Theorem 3(a)). The report does not say this. It says that the five files it read contain no `sorry`, and that it cannot say so of the imported files. The sentence may be right, but its source is not in the folder.

## The README table, row by row

My cell was written from the paper and the Lean files, then compared.

| Row | Middle column, my cell | Lean column, my cell | Reason | README |
|---|---|---|---|---|
| Theorem 1 | yes, using cited results | partial: part (b) | `approximate_recovery_impossible` is (b), with the same hypotheses and order of quantifiers. Nothing on (a). | agrees |
| Theorem 3 | yes, using cited results | yes | (a): `exact_recovery_impossible`, `successProbability_eq_zero`, at every $n$. (b): `random_matrix_determined`, uniform in $S$ and $m$. | agrees |
| Theorems 5 and 11 | yes, using cited results | partial: count of regular solutions and change of variables, behind (16) | The list bound in both proofs uses (16). Neither (16) nor a bit count is in Lean. | agrees |
| Lemma 6 | yes | partial: rank $D$ of the derivative, formula (2) | `finrank_range_tangentMap`, `exactCount_formula`. No manifold, no limiting law (note 15). | agrees |
| Lemma 7 | yes | partial: (13), and a cover with one threshold | `nbp_identity`, `exists_ball_cover`. Bounds (8), (9), (10) and (12) are not there. | agrees |
| Lemma 9 | yes | yes | `successive_pivots`, clause by clause. | agrees |
| Lemma 10 | yes, using cited results | partial: Lemma 9 | `most_masks_see` has one threshold and a bound $\kappa^{\lvert\Omega\rvert}$, so it is not a version of Lemma 10. | agrees |
| Lemma 13 | yes, using cited results | partial: (21) after two rows are deleted; Lemma 9 | `most_masks_rowRigid`. Columns and no deletion occur inside `Recovery.lean`. | agrees (note 12) |
| Lemma 14 | yes | partial: the consequence used in Theorem 3(b) | `ae_locallyRowGood`. | agrees (note 13) |
| Lemma 15 | yes, using cited results | partial: first statement, for the sets needed | `ae_alternatives_regular`, for sets given by a continuous function that is nonzero almost everywhere. | agrees |
| Theorems 4 and 25, Corollary 26, Lemmas 32 and 36 | assuming Blanchi, or Jiang and Xu | no | No Lean theorem states or proves a step of these. | agrees (note 11) |
| Theorem 2, Corollaries 12 and 24, Proposition 21, Lemmas 16, 17, 20, 23, 27, 33, 35, 37–42 | yes, using cited results | no | Theorem 2 relies on Theorem 11, which is not fully proved in Lean. The bound in `not_spreadOut_le` is too weak for a step of Lemma 27. | agrees |
| Lemmas 8, 18, 19, 28–31, 34, Proposition 22 | yes | no | No outside theorem is cited. | middle column wrong: finding 4 |

The rows cover all 42 numbered results, each once: 11 in the first ten rows, 5 in the next, 26 in the last row of the README. Every "see below" leads to a bullet that names the steps.

## Sentences checked

### README.md

| Lines | Subject | Result | Support |
|---|---|---|---|
| 5 | status line | true for the files here | Lean files present; `ADMISSION.md` |
| 11, last sentence | uniqueness and the two impossibility results are proved in Lean | true | `Spectrum.lean:40`, `Impossibility.lean:139, 170`, `Approximate.lean:72` |
| 22 | bullet "Proofs in Lean 4" | true | the same, `SuccessivePivots/Theorems.lean:20` |
| 67 | CI compiles every file; no `sorry`; 117 declarations; three axioms | true, except that I cannot see the CI run | imports of the 2 root and 2 audit files reach exactly the 99 files; `evidence/lean-axioms.txt` |
| 69–81 | table | true | table above |
| 82 | last row | finding 4 (middle column); Lean column true | paper |
| 84 | what Lean checks and what not | true | as above |
| 88 | Theorem 1(b) | true, except the reason for 5(b): finding 8 | `Approximate.lean:72`, `ApproximateDefs.lean` |
| 89 | Theorem 3 | true | `Impossibility.lean:139, 170`, `Spectrum.lean:40`, `TitleTheorem.lean:82` |
| 90 | Lemma 6 | true | `OrbitTangent.lean:171`, `ExactCount.lean:104` |
| 91 | Lemma 7 | true | `NearbyPairs.lean:233, 291` |
| 92 | Theorems 5 and 11: $4^k$ for $2^k$, change of variables | true | `QuadraticPreimages.lean:160`, `Multiplicity.lean:58` |
| 93 | Lemmas 13, 14, 15 | true | `RowRigid.lean:207`, `RowSpace.lean:35`, `OrbitAlternatives.lean:98`, `Recovery.lean:188, 217–245, 368` |
| 94 | remark at the end of Section 4 | true | `LocalUniqueness.lean:145, 173`, `Defs.lean:19` |
| 96 | other routes; AI reviewers compared the main statements | true | six reports |


### Paper

| Place | Result | Support |
|---|---|---|
| `main.tex`, last sentence of the abstract | true | as for README line 11 |
| `closing.tex`, "Formal verification", first paragraph | true | no `sorry`, no added axiom; axiom report |
| the same: Theorem 3(a), coordinates near each pair and an average | true | `RotationPath.lean:47`, `RankLemma.lean`, `Averaging.lean:20` |
| the same: Theorem 3(b), special matrices, packing, nine points | true | `Coloring.lean:135`, `RowRigid.lean:116`, `OrbitAlternatives.lean:24`, `TwoRotations.lean:37` |
| the same: Theorem 1(b), one guess, fixed $\varepsilon$, factor $C^N$, one threshold, Lemmas 8 and 10 not needed | true | `Approximate.lean:29–64, 72`, `FixedMask.lean:463`, `FastDirections.lean:56–63` |
| `closing.tex`, "Release history", on Lean | true for the files here; the comparison with version 1.0.0 was not checked | – |

### lean/README.md

| Lines | Subject | Result | Support |
|---|---|---|---|
| 3 | overview | true | – |
| 5–26 | Theorem 3(b): statement, outline, three differences, files | true | `Spectrum.lean:40`, `Coloring.lean`, `TwoRotations.lean:37`, `OrbitPacking.lean`, `Entries.lean:122, 179` |
| 28–46 | $S=I$: statement, separate proof, reflections, Hartley matrix, packing | true | `TitleTheorem.lean:82`, `Impossibility.lean:209`, `OrthogonalGroupNull.lean`, `CosineMatrix.lean`, `Alternatives.lean` |
| 48–64 | Theorem 3(a) | true | `Impossibility.lean:139, 170`, `ExactCount.lean:104` |
| 66–68 | Theorem 1(b), statement | true | `Approximate.lean:72` |
| 70 | outline, one guess, fixed $\varepsilon$ | true | `Approximate.lean:29–64` |
| 72 | blocks of fixed width | true | `FastDirections.lean:52–63`, `FastProjection.lean:244–287` |
| 73 | averaging over translations of a small cube | true | `HaarAverage.lean:18`, `CayleyVolume.lean:55, 136` |
| 74 | moments from rotations of two columns | true | `HaarMoments.lean:38, 137, 278, 592`. The file rotates two rows and passes to the inverse, which is the same thing. |
| 75 | square system, count by determinants | true | `ExtraRows.lean:211`, `ChartMap.lean:118`, `QuadraticPreimages.lean:95, 160` |
| 76 | Lemmas 8 and 10 not needed, Lemma 9 used | true | `FastMasks.lean:297`, `FastMasksDet.lean:86` |
| 78–88 | files for Theorem 1(b) | true | headers and statements |
| 90–103 | Lemma 9, three changes, files | true | `EntryBound.lean:71`, `Minors.lean:47`, `Process.lean:74`, `Example.lean:76` |
| 105–116 | local uniqueness | true | `LocalUniqueness.lean:145, 173`, `SetSample.lean:73` |
| 118–123 | checks and versions | true | `scripts/build.sh`, `lean-toolchain` |

Every Lean file in the two library folders is named in this README, and every file it names exists.

### audit/lean-fidelity-map.md

| Lines | Result |
|---|---|
| 3 | count: finding 5. All 117 names of the audit files, the axiom report and the map agree, and each is in the file that the map gives. So the claim of full coverage is true for the 117 entries. |
| 7, 8, 9, 11, 13–17, 19–23, 25–27 (other rows) | true |
| 10 | finding 2 |
| 12 | finding 9 |
| 18 | finding 3 |
| 24 | note 16 |
| 33–39, 41, 42 | true |
| 40 | finding 1 |
| 44 | true. Outside these two proofs the paper uses Lemma 9 only in the remark that ends Section 4, which is not a numbered result. |
| 48–52, hypotheses that can hold | true. I found no theorem named in the texts whose hypotheses exclude each other. |
| 56, coverage of the build | true: 99 files, no `sorry`, `admit` or added axiom |

### Other files

| File and lines | Result |
|---|---|
| `VERIFICATION.md:3, 15` | true, apart from "each listed theorem" (finding 5) |
| `VERIFICATION.md:17` | finding 5; run and commit numbers not checked |
| `VERIFICATION.md:19` | finding 10, and finding 5 for "each listed theorem" |
| `ADMISSION.md:7` | true for the files here |
| `ADMISSION.md:12` | finding 5; the rest is true |
| `ADMISSION.md:29`, "no … formal proof" | true, since it is in the record of version 1.0.0 |
| `CORRECTIONS.md:11` | true |
| `Makefile`, target `lean` | does what `VERIFICATION.md` says: same script, both audit files, comparison with the report |
| `audit/README.md:91` | verdict, two comments reworded and two suggestions adopted: true (`SuccessivePivots/Defs.lean`). Third suggestion: finding 6 |
| `audit/README.md:95` | true, compared with the second report |
| `audit/README.md:99` | finding 7; the rest is true |
| `audit/README.md:103` | true (all comment changes are in the files), except note 17 |
| `audit/README.md:107` | true. Suggestions 1 to 5 are in the files; the sixth no longer applies, since the proof is finished |
| `audit/README.md:111` | true. Remarks 1, 2, 3 and 5 are in the comments. The two facts are at `BlockCount.lean:60` and `335` |
| `audit/README.md:115` | finding 5 |
| `audit/README.md:119` | true, compared with the Codex report |
| `audit/P1-SEARCH-LOG.md`, last two addenda | true on the files here: `sum_embedding_succ` splits off the last element, and the Lean files depend on Mathlib only |

## What I could not check

- The CI runs 52066006289 and 52066828909, the commits 5bf85e0 and 9c88937, and that the pinned report came from them. That the build passes is taken from the task.
- The comparison with version 1.0.0: that no theorem or proof changed, and which parts of the PDF differ.
- The searches in the log, and all facts about Zenodo, GitHub releases and the site.
- What a reviewer had seen where the report does not say it: "had not seen the plan for the proof" (`audit/README.md:91`) and "had not worked on the text or the Lean files" (`audit/README.md:111`). The first and the sixth report say nothing on this.
- That the statements were unchanged between each check and this commit. The older versions are not in the folder. I compared the present statements with the paper myself.
- That Claude checked the two suggestions of the Codex report by hand (`audit/README.md:119`). The Lean files do use both.
- The meaning of terms from Mathlib, for which I relied on their standard definitions.

## Second look, commit b8a3bc5

Same reviewer (Claude, `claude-opus-5-6`), 27 December 2026, by reading only. I read every added and removed line of the change set against the Lean files and the paper. A comparison of the two frozen copies shows no change outside it, apart from the first report, which was added to `audit/`.

**Verdict: ONE CHANGE NEEDED.** All ten must-fix and should-fix items of the first report are resolved. The new text has 1 MUST FIX, 0 SHOULD FIX and 5 NOTES. The must-fix item is a sentence about this report, not about a theorem. With the replacement given in finding 18, the text needs no further look.

No true condition was lost in a rewording. The changed cells agree with the bullets below the table and with the second table of the map. The rows of the README table still cover all 42 numbered results, each once (11, 5 and 26). The changes in the two Lean files are inside header comments.

### The 17 items

| Item | Place now | Result |
|---|---|---|
| 1 | `audit/lean-fidelity-map.md:40` | resolved |
| 2 | `audit/lean-fidelity-map.md:10` | resolved. "Both proofs of Theorem 3(b)" is right: `FlatBlocks.lean:382` and `RowCounts.lean:359` for the general theorem, `GoodMasks.lean:159` for $S=I$. |
| 3 | `audit/lean-fidelity-map.md:18` | resolved |
| 4 | `README.md:67`, `71–82` | resolved in another way than I proposed. With the definition in line 67, "yes" is true in every row: the paper has a proof of each of the 26 results in the last row, and of those in the rows above. The cells no longer show which proofs use cited results. The definition says that some do, and `VERIFICATION.md`, "What the proofs rest on", names the preprints among them. The row that rests on Blanchi keeps its condition. |
| 5 | map, lines 3 and 5; `audit/README.md:115`; `VERIFICATION.md:15, 17, 19`; `ADMISSION.md:12` | resolved. No "117 theorems" is left. |
| 6 | `audit/README.md:91` | resolved |
| 7 | `audit/README.md:99` | resolved; see note 21 on my own wording |
| 8 | `README.md:88` | resolved |
| 9 | `audit/lean-fidelity-map.md:12, 15` | resolved; line 15 can be completed, note 20 |
| 10 | `VERIFICATION.md:19` | resolved. There are six reports, and the scope of each fits "the statements, not the proofs". |
| 11 | `README.md:81`, `VERIFICATION.md:7` | resolved. The proof of Lemma 36 assumes the conclusion of Lemma 32, and no other later lemma of Section 7 does. |
| 12 | `README.md:78` | resolved. The paper's proof of Lemma 13 uses Lemma 9 directly. |
| 13 | `README.md:79` | no change was needed. The definition of "yes" now covers this case. |
| 14 | `RowRigid.lean:10`, `RowSpace.lean:11` | resolved. Both headers are exact. |
| 15 | `README.md:74, 90` | no change was needed, none made |
| 16 | `audit/lean-fidelity-map.md:24` | resolved |
| 17 | `audit/README.md:103` | changed. I cannot confirm the new sentence from the folder. It is consistent with the fourth report, which says that the five files it read contain no `sorry` and that it cannot say this of the imported files. |

### New findings

#### 18. MUST FIX (small). `audit/README.md:119`

> "It found the sentences about Theorems 1(b) and 3 and Lemma 9 right, and also those in the paper and in `lean/README.md`."

The first half is stronger than the report. The report found that the four Lean *theorems* say what the paper says. It did not find every sentence about them right. Item 2 is a false sentence about the proof of Theorem 1(b), and item 8 is in the README bullet on Theorem 1(b). Items 3 and 9 are about steps of Theorem 3(b), item 7 is in the record of Theorem 3(b), and item 6 in the record of Lemma 9. The second half is right.

My first report invites this reading. It says "No must-fix item concerns one of these theorems". That sentence was too broad. It is true of the statements of the four theorems, and I meant only these.

Replacement for the whole paragraph:

"[lean-prose-check.md](lean-prose-check.md) compares the sentences about the Lean proofs in the paper, the README and the records with the Lean files. An AI reviewer made it on 27 December 2026 by reading only. It found that the Lean theorems for Theorems 1(b) and 3 and Lemma 9 say what the paper says, and that the sentences in the paper and in `lean/README.md` are true. In the README, the map and the records, seven items had to be corrected and three could mislead. All ten were changed. The report lists what it could not check, among other things the CI runs and the comparison with version 1.0.0. Its last part is a second look at the changed sentences by the same reviewer. It found one more sentence to correct, in this section, and that was done."

#### 19. NOTE. `ADMISSION.md:12`

> "An AI reviewer compared every sentence about Lean with the Lean files, and what it found wrong was corrected."

This is true once finding 18 is corrected, and my report then supports the mark PASS as far as the sentences about Lean are concerned. The column is headed "Evidence and limits", and the limit is missing: some of these sentences cannot be compared with the Lean files, such as those on the CI runs and on version 1.0.0. One could add: "The report lists what it could not check."

#### 20. NOTE. `audit/lean-fidelity-map.md:15`

> "`exists_generic_rank` and `null_of_local_null` are used for Theorem 3(b) too."

True, but not complete, and my first report had the same gap. The two theorems from `HaarProduct.lean` in this row are used elsewhere too:

- `measurePreserving_orthogonal_inv` is used for Theorem 3(b) (`RowPlane.lean:531`, `Entries.lean:44`) and for Theorem 1(b) (`HaarMoments.lean:385`).
- `measurePreserving_mul_inv` gives `measurePreserving_orthogonal_inv` (`HaarProduct.lean:64`) and the product form for $S=I$ (`Impossibility.lean:218`).

Replacement: "Theorem 3(a). All of these except `null_of_rank_lt` and `exists_orbit_path` are used for Theorem 3(b) too, and the two on Haar measure also for Theorem 1(b)."

#### 21. NOTE. `audit/README.md:99`

> "The step has been formalized since, in `lean/OrthogonalCompletion/HaarProduct.lean`, and the header now names the theorem."

The wording is close to mine. It can be read as if the header named the theorem in `HaarProduct.lean`. The header names the theorem for the product, `random_orthogonal_product_determined` in `Impossibility.lean` (`RandomOrthogonal.lean:11–12`). Exact: "… and the header now names the theorem for this product."

#### 22. NOTE. `VERIFICATION.md:17`

The two CI runs named there are on commits 5bf85e0 and 9c88937. The headers of `RowRigid.lean` and `RowSpace.lean` have changed since, in comments only. The sentence is true as a record of those runs. For the release it would be better to name a run on the final Lean files as well.

#### 23. NOTE, outside the prose. `MANIFEST.sha256`

The manifest in this copy is the one of commit 519962f. The seven changed files do not match it, and `audit/lean-prose-check.md` is not listed. Until it is made again, `make verify` fails and `VERIFICATION.md:23` ("The manifest covers every file of the release except itself") is not true.

### What I did not check in the second look

- Whether some imported lemmas had no proof when Theorem 3(a) was compared (item 17).
- Whether the two changed Lean files compile. Nothing was run. No line outside the header comments differs from the first copy.
- The CI runs, the commits, and everything else in the list "What I could not check" above.
- Sentences that did not change, except where a changed sentence depends on them.
