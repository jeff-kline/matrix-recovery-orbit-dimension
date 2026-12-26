# Literature comparisons for the revised proof

26 December 2026. This is a targeted comparison and source check. A comprehensive priority audit remains open.

## What the cited results supply

- [Kline, version 1.1.0, Theorem 4 and Sections 2, 4, 6](https://hexagonmath.org/pdf/2612.07239v1). The earlier positive theorem has a rank restriction and a near-flat interval depending on sampling slack. Its index estimate accepts general deterministic blocks. The revised Lemma 5 restates and extends the three subsequent string rules. The exact tilt correction and the below-dimension obstruction remain attributable to this source.
- [Blanchi, Theorem 7.1](https://hexagonmath.org/abs/2612.06537v1). Checked the relevant local copy at lines 677–690. For the exact result the compression has limiting relative rank parameter $(1-a)^2$ and sampling fraction strictly below this parameter. The proof needs the absence of zero eigenvalues as well as the lower nontrivial edge. The approximation argument is independent of this result.
- [Capitaine, Donati-Martin, Féral and Février, Section 2](https://arxiv.org/pdf/1006.3684#page=9). Biane's density parametrization identifies the image of the height superlevel set. The positive-part integral and the strict finite-variance comparison are the calculations in Lemma 2.
- [Romanov and Gavish, page 3 and Figure 2](https://arxiv.org/pdf/1705.09958#page=3). Their matrix AMP uses dense random linear measurements and compares observed transitions with dimension bounds. The present observations are selected entries.
- [Maillard et al., Appendix D.3](https://arxiv.org/pdf/2408.03733#page=34). The noiseless prediction concerns learning a quadratic teacher with an extensive hidden layer. It is a relevant dimension calculation for a different observation model.
- [Xu et al., Assumptions 2.6–2.7 and Theorems 2.8–2.9](https://arxiv.org/pdf/2503.14121#page=8). Their rectangular prior and sensing assumptions are material. On a square identity input a single coordinate sees zero except with probability $1/n$. The Gaussian comparison in Assumption 2.7 has variance one on the same input.
- [Troiani et al., Result 1, equation (7)](https://arxiv.org/pdf/2203.07752#page=4). Setting aspect ratio to one and Gaussian variance parameter to $v$ gives $x-2vH(x)$ in the convention of the draft. This is the polynomial limit before the orthogonality correction. Using the uncorrected shrinker in every step would require a separate argument.
- [Voiculescu, Free entropy, page 11, property (d)](https://arxiv.org/pdf/math/0103168#page=11) and [Shlyakhtenko, Section 3.4.2](https://arxiv.org/pdf/math/0504063#page=29). Voiculescu's survey gives the one-variable expression for free entropy dimension. Shlyakhtenko explicitly states it for the modified version. These provide the interpretation of the sampling fraction, independently of the recovery proof.

## Search limits

In addition to checking those papers, searched the web for matrix sensing or matrix completion with free entropy dimension, atoms of the spectral law, perfect recovery, extensive rank, free Fisher information and semicircle convolution. Inspected the titles on [Maillard's publication list](https://anmaillard.github.io/publications/). See the earlier screening record for the initial GitHub controls, preprint checks and rate limits. No complete forward citation search, multilingual search, database-wide journal search, or new exhaustive repository and preprint crawl was performed. No claim of first priority follows from this record.

The reported simulations were not reproduced or used as proof evidence. Neither theorem supplies finite-size or finite-precision stability bounds.
