# Verification

No result depends on a computer calculation, and there is no formal proof. The evidence for the theorems is the proofs in the paper. AI systems reviewed the proofs in contexts separate from the ones that wrote them, and [audit/README.md](audit/README.md) lists what each review covered, what it found and what was changed. No independent human expert has examined them.

## What the proofs rest on

Theorems 4 and 25, Corollary 26 and Lemma 32 state as a hypothesis Theorem 1.1 of [Blanchi](https://hexagonmath.org/abs/2612.06537v1), whose preprint says that no human has reviewed its mathematics. The later lemmas of Section 7 that use Lemma 32 rest on it too. For orthogonal matrices, Theorem 4.1 of [Jiang and Xu](https://github.com/LabmemJiang/sampled-frame-edges/blob/f3f64cd78e1f41d63525010066ccd766641910ac/main.tex), also a preprint, can be used instead. [An AI review of the proof of Blanchi's theorem](audit/exams/blanchi-theorem-1-1/audit.md) is on file. We have not checked the proof of the theorem of Jiang and Xu.

The trace estimates of Appendices B and C and the coupling in Section 6 use or extend lemmas of [Kline](https://doi.org/10.5281/zenodo.25587756), and Appendix D extends path estimates of [Kline](https://doi.org/10.5281/zenodo.25633180). No independent human expert has examined those two papers either. These estimates support the recovery algorithms, that is, the positive halves of Theorems 1 and 5 and Theorems 4 and 25. Theorems 2 and 3 and the negative halves of Theorems 1 and 5 do not use them.

The remaining cited results are published theorems, named where they are used.

## Files

`make verify` compares every file with `MANIFEST.sha256`, using `sha256sum` or `shasum -a 256`. The manifest covers every file of the release except itself.

## Rebuilding the paper

`make paper` replaces `paper/main.pdf` with a rebuilt copy. It needs `pdflatex`, `glyphtounicode.tex` and the packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `geometry`, `xcolor` and `hyperref`. It runs three passes and fails if the last log reports an undefined reference, an overfull box or a request to run LaTeX again. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts 2021.58693_2). With it, repeated builds give identical files. Other TeX versions can give a PDF with another hash.

SHA-256 of `paper/main.pdf`: `23120254eb0082f31c6ff6e77ace5ea29ff56a892a30331defe0490564c336e8`

This living PDF differs from the tagged one only in its title block, which now shows the version, the DOI and the date of first release, and in its section "Release history". The tagged PDF has SHA-256 `edcfe42afc679653285a34f665d8cd78005febecb33f2c35b559bff7d6148775`, and `make paper` on the Zenodo archive reproduces it.
