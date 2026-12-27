# Verification

No result depends on a numerical computation. The evidence for the theorems is the proofs in the paper. Since version 1.1.0 parts of them are also proved in Lean 4, and the [table in the README](README.md#formal-verification) says which. AI systems reviewed the proofs in contexts separate from the ones that wrote them, and [audit/README.md](audit/README.md) lists what each review covered, what it found and what was changed. No independent human expert has examined them.

## What the proofs rest on

Theorems 4 and 25, Corollary 26 and Lemma 32 state as a hypothesis Theorem 1.1 of [Blanchi](https://hexagonmath.org/abs/2612.06537v1), whose preprint says that no human has reviewed its mathematics. Lemma 36, which uses Lemma 32, rests on it too. For orthogonal matrices, Theorem 4.1 of [Jiang and Xu](https://github.com/LabmemJiang/sampled-frame-edges/blob/f3f64cd78e1f41d63525010066ccd766641910ac/main.tex), also a preprint, can be used instead. [An AI review of the proof of Blanchi's theorem](audit/exams/blanchi-theorem-1-1/audit.md) is on file. We have not checked the proof of the theorem of Jiang and Xu.

The trace estimates of Appendices B and C and the coupling in Section 6 use or extend lemmas of [Kline](https://doi.org/10.5281/zenodo.25587756), and Appendix D extends path estimates of [Kline](https://doi.org/10.5281/zenodo.25633180). No independent human expert has examined those two papers either. These estimates support the recovery algorithms, that is, the positive halves of Theorems 1 and 5 and Theorems 4 and 25. Theorems 2 and 3 and the negative halves of Theorems 1 and 5 do not use them.

The remaining cited results are published theorems, named where they are used.

## Proofs in Lean

`make lean` builds the files in `lean/` with Lean 4.36.0 and the Mathlib version pinned in `lean/lake-manifest.json`. It uses the same script as the CI build, `lean/scripts/build.sh`, which fails on any warning. It then prints the axioms behind each listed declaration and compares the report with [`evidence/lean-axioms.txt`](evidence/lean-axioms.txt).

The pinned report comes from [CI run 52066006289](https://github.com/jeff-kline/matrix-recovery-orbit-dimension/actions/runs/52066006289) on commit 5bf85e0. The build had no warnings and no `sorry`. The report covers 117 declarations, and each rests on the three standard axioms only. [Run 52066828909](https://github.com/jeff-kline/matrix-recovery-orbit-dimension/actions/runs/52066828909) repeated the build on the branch `lean`, commit 9c88937, and passed. [Run 52089550705](https://github.com/jeff-kline/matrix-recovery-orbit-dimension/actions/runs/52089550705) built the tagged commit of version 1.1.0, c7a31d1, and passed with the same report. We have run the build only on GitHub, not through `make lean`.

AI reviewers compared the main formal statements with the paper, in six checks. They judged the statements, not the proofs. The [review record](audit/README.md) links the reports, and [a map](audit/lean-fidelity-map.md) connects each listed declaration with a result of the paper.

## Files

`make verify` compares every file with `MANIFEST.sha256`, using `sha256sum` or `shasum -a 256`. The manifest covers every file of the release except itself.

## Rebuilding the paper

`make paper` replaces `paper/main.pdf` with a rebuilt copy. It needs `pdflatex`, `glyphtounicode.tex` and the packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `geometry`, `xcolor` and `hyperref`. It runs three passes and fails if the last log reports an undefined reference, an overfull box or a request to run LaTeX again. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts 2021.58693_2). With it, repeated builds give identical files. Other TeX versions can give a PDF with another hash.

| PDF | SHA-256 |
|---|---|
| `paper/main.pdf`, version 1.1.0, living copy with the DOI | `127b9bb7b29db05065aa86988b78a955bfb36b0a2c9d846a17c119028222639a` |
| version 1.1.0, tagged copy | `cb5652f67be637e32adb283ab297e78376942322090ad52146b8ea704441c645` |
| version 1.0.0, living copy with the DOI | `23120254eb0082f31c6ff6e77ace5ea29ff56a892a30331defe0490564c336e8` |
| version 1.0.0, tagged copy | `edcfe42afc679653285a34f665d8cd78005febecb33f2c35b559bff7d6148775` |

Version 1.1.0 differs from version 1.0.0 in the title block, the last sentence of the abstract, the section "Formal verification" and the section "Release history". `make paper` on the Zenodo archive of each version reproduces its tagged copy.
