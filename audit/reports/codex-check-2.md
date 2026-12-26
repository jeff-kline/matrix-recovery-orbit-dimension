# Check of the 13 proof edits

The requested check ran on **gpt-6.3-astra** at **high** reasoning effort. This is an informed follow-up to the first Codex check. Codex wrote the source drafts. I checked the arguments on paper, with no numerical experiments.

**All 13 hunks are CORRECT in context.** The repair of (46) works with the same constant in both inequalities. The revised enumeration gives polynomial time in the stated real-arithmetic model. I recommend two local clarifications outside the edited lines, at algorithm.tex line 142 and convex.tex lines 268 and 291. Both are given below with replacement text.

I followed the diff in order, checked the added text against the paper, and read the surrounding proofs, theorem statements and later uses. The finding numbers refer to the fixed exam and threshold exam. Line numbers are in the revised sources. Fixed finding 2 concerns the separate exam statement. It has no paper hunk in this diff.

### 1. fixed.tex lines 64–72 · CORRECT

**Previous Codex check, Lemma 42, equation (46).** For fixed $0<\beta<1$ the standardized bit $\zeta$ has mean zero, variance one and finite moments of every order. Write $a_j=\binom{2r}{j}\mathbb E\zeta^j$. Thus $a_0=1$ and $a_1=0$. There is no $x^{2r-1}y$ term.

For each odd index present, $3\le j\le 2r-1$, the right side of the displayed monomial inequality minus the left side is
$$
 |x|^{2r-j-1}|y|^{j-1}(|x|-|y|)^2\ge0.
$$
The exponents are nonnegative, including at both ends. This covers zero arguments as a polynomial identity in $|x|,|y|$. For $r=1$ there are no such indices. Multiplying the bound by $|a_j|/2$ charges each adjacent even monomial that amount. The first such power of $y$ is two, so the coefficient of $x^{2r}$ stays exactly one. This resolves the old problem with comparing terms that already carried different weights.

Set $a_{2r+1}=0$. One admissible choice is
$$
 C_{r,\beta}=\max\left\{1,\ \max_{1\le i\le r}
 \left(a_{2i}+\tfrac12(|a_{2i-1}|+|a_{2i+1}|)\right)\right\}.
$$
This proves the first bound. With $C=C_{r,\beta}$ the coefficient in the final binomial expansion is $\binom ri C^i\ge C$ for $i\ge1$, and the constant in $y$ is unchanged. Thus the last inequality uses the very same $C$.

Multilinearization on the two-point support preserves the degree bound. In $F=F_0+\zeta F_1$ the degrees are at most $k,k-1$. Conditioning on the other bits and taking the $r$th root bounds the result by $\|F_0^2+CF_1^2\|_r$. The triangle inequality and induction bound this by
$C^k(\mathbb EF_0^2+\mathbb EF_1^2)=C^k\mathbb EF^2$.
The constant case starts the induction. Raising to power $r$ gives (46).

The bound applies both to entries and to centered squared row and column lengths. Their second-moment estimates give $n^{-2rc+o(1)}$ per event at the stated cutoff. With $rc>2$ the union over $n^2+2n$ events costs $o(1)$. The deterministic comparison numbers $t_n$ are unchanged. This moment constant has no role in the fourth-power constant of (32) or the later pilot budget.

### 2. algorithm.tex line 59 · CORRECT

**Threshold finding 2.** The preceding lemma gives $\rho(v)\ge1-d(\nu)\ge1-b$. Equality throughout requires $\nu=\delta_0$ and $b=0$. For $\nu=\delta_0$ one has $\rho(v)=1$, which is strictly above $1-b$ when $b>0$. The exception also covers the choice of a positive $\beta<b$.

The quantifiers are those of Lemma 20. For each fixed compact interval away from zero, the increasing continuous $\rho_q$ give a finite $q$ with a uniform positive margin over $1-b$ by a finite subcover. Then choose $\beta<b$ close enough to retain that margin over $1-\beta$. This is precisely contraction in (27). Even an unbounded upper endpoint causes no problem since $\rho_1(v)=v/(v+m_2(\nu))\to1$. No single choice down to variance zero is needed. Theorem 1(a) and the Gaussian argument treat the zero-density case separately.

**Downstream clarification, Proposition 21, lines 142–144.** The first case invokes Lemma 20 before imposing $b>0$. The later sentence about $b=0$ has the right conclusion, but a convergent sequence can already have $b=0$, and the fixed-corruption claim needs control of the final radius. I would move the zero case to the beginning of the proof, remove the duplicate case at line 144 and use the following text.

> If $b=0$, all limiting laws equal $\delta_0$, so $\|X\|_F/\sqrt n\to0$. For $m<n$ the algorithm returns zero. Otherwise the clean upper quartile of $\sqrt n\,|X_{ij}|$ on the sample tends to zero in probability, since the expected sample second moment is $\|X\|_F^2/n$. For $h_n\le\delta$, at most a fraction $\sqrt\delta$ of the scaled observations move by more than $\delta^{1/4}$. Taking $\sqrt\delta<1/4$ gives $\hat s\le 2\delta^{1/4}+o_{\mathbb P}(1)$ uniformly over the allowed changes. The final projection proves the claim for sufficiently small $\delta$. Henceforth let $b>0$.

### 3. algorithm.tex line 67 · CORRECT

**Threshold finding 1.** The bound is on the first $n$ strings, including invalid strings and skipped programs. There is no search for $n$ successful programs. For instance, use a fixed alphabet of at least two symbols, lexicographic order within each length, delimited binary integers and rational pairs, and explicit coefficient lists. The longest string examined then has length $O(\log(n+1))$. Checking syntax, denominators, ranges, oddness, nonnegative clipping radii and the unary counts takes polynomial time. This ordinary encoding suffices for the existence claim. The sizes of $A,K_i$ and the rational coefficients do not set loop lengths.

Unary $T$ and degrees give at most $O(n\log(n+1))$ matrix filter steps in total, each with one order-$n$ SVD, polynomial evaluation of logarithmic degree and polynomial matrix work. Splitting, validation, medians and the at most $n+1$ backward and final projections are polynomial too. In particular, multinomial counts and permutations take $O(n^3)$ elementary draws over the list. Each draw has at most $O(n^2)$ possible outcomes. Rounding cumulative probabilities to a binary grid of mesh at most $n^{-8}$ costs $O(\log n)$ bits per draw and $O(n^{-3})$ total coupling error by a union bound. This supports line 81 in the paper's real-arithmetic model. It makes no bit-complexity assertion about exact SVDs.

Every fixed useful program still has a fixed index and only finitely many predecessors. Its strict sampling slack eventually passes the added cutoff. Thus the proof using reverse projections requires control only of a fixed initial segment. Section 6 inherits the enumeration with its own rate constraint, block-size checks and polynomial-size pseudoinverse. Section 7 has its own program definition. There is no conflict between the lists.

### 4. convex.tex line 42 · CORRECT

**Fixed finding 3.** The corollary now fixes one subpolynomial sequence $\mu_n$ for all the intervals in (31) and a fixed $C$ for (32) at zero. Count only zero. Its multiplicity $z=n-k$ is eventually positive since $a<1$, and the gap to any positive level is at least $c$. Then $D_*/N=1-(z/n)^2\to a(2-a)$. Choose $0<\kappa<\min(c,b-a(2-a))$. The hypotheses of Theorem 25 hold eventually, including when $a=0$. Lemma 27 supplies the Haar case with common bounds on a high-probability event. Uniformity permits conditioning on those frames. The choice of counted level and constants is internal to the proof. The algorithm receives neither rank nor gap.

### 5. convex.tex line 52 · CORRECT

**Fixed finding 1.** With test and pilot draws fixed, the skip decisions, objectives, exact minimizers and marked positions in the selection argument are fixed independently of $\varepsilon$. The Ky Fan variational description and the strongly convex objective are unchanged. Lemma 29 works deterministically on the same event for every $\tau=\varepsilon/n^2$ and every approximation within $\tau$. The sparsity and projector estimates there are uniform in the tolerance. Thus one event suffices for Theorems 4 and 25, with no union over a continuum of fresh random runs.

### 6. convex.tex line 79 · CORRECT

**Fixed finding 5.** Within each component and for $n\ge3$, flipping one coordinate and a third coordinate in the same block kills an off-diagonal mean. A flip in one block kills a cross-block mean. Determinant-one signed permutations equalize diagonal means within each block. Each nonzero dilation eigenvector contributes half its mass to each side, and the two zero spaces have equal dimensions. The block traces therefore agree, giving exactly $\operatorname{rank}(\Pi_J)/(2n)$ on each diagonal.

Conjugation of a fixed projection by the block orthogonal matrix gives entry Lipschitz constant at most two in product Frobenius distance. Applying concentration to both signs on each component and taking a union over $O(n^2)$ intervals and $O(n^2)$ entries yields (31) with $\mu_n=O(\sqrt{\log n})$. This also makes the centered diagonal fourth power negligible compared with $1/n$. The asymptotic applications, including the Haar comparison in fixed.tex, require no componentwise assertion for $n<3$.

### 7. convex.tex line 194 · CORRECT

**Fixed exam, coupling in §7.6.** With $p=1-\beta$, the probabilities for pilot, first release in rounds one through three, and never released are
$$
 \beta,\quad p\gamma,\quad p(1-\gamma)\gamma,\quad
 p(1-\gamma)^2\gamma,\quad p(1-\gamma)^3.
$$
The ideal independent construction gives multinomial counts and a uniform assignment conditional on counts. A uniform ordering of the uniform training set, extended by a uniform ordering of its complement, is a uniform ordering of all cells. One can therefore assign the ideal groups in that order and couple to Step 2 whenever the first four groups fit. Their total has a fixed fractional slack, so overflow costs $o(1)$. The product-law estimates are made before conditioning on fit. The pilot count has the required binomial marginal and its positions are uniform in the training set when it fits.

At each cell the category fixes only a prefix of the bits, empty for a pilot cell and ending at the first zero for a released cell. The remaining bits have their original independent Bernoulli law conditional on the category. Drawing them as stated reconstructs the full product law independent of the pilot in the ideal experiment. In particular a later round is fresh even after exposing the entire preceding arrays. Unused training cells can be left in the missing set for the certificate.

**Downstream wording conflict, lines 268 and 291.** Read literally, “not revealed in round $t$” includes a pilot cell or an earlier release. Its newly drawn bit can be zero. Since $\zeta_t=(\chi_t-1+\gamma)/\gamma$, the equality $\zeta_t=1$ holds precisely when $\chi_t=1$. The induction only needs cells still missing after round $t$, which necessarily have that bit equal to one. I would replace the last clause at 268 and the opening sentence after the product definition at 291 by the following, respectively.

> … and they equal one at every position still missing after round $t$.

> At a position still missing after round $t$ we have $E_t=r_{t-1}$, so $r_{t-1}+\Delta_t=r_t$ there.

This preserves the full independent arrays for the random-sum estimates and the induction through $I_*$. Forcing the unused bits to one would spoil the distribution.

### 8. convex.tex line 249 · CORRECT

**Fixed finding 4.** Writing $\Psi_jH^\top\Psi_j=FH^\top G^\top$ requires $F=\Psi_j$ and $G=\Psi_j^\top$. The added transpose closes the class under the operations at lines 255–257. Transposition preserves operator and maximum-entry norms and exchanges the two fourth-power bounds already imposed in (32). Entrywise squares thus still have row and column sums at most one and row and column Euclidean lengths at most $\sqrt{C/n}$. The two-factor estimate $Ca/n$ holds with either orientation, whether the small factors are on the same or opposite sides. There is no extra summand or change to $M,C$ or the later spreading estimate.

### 9. denoising.tex line 11 · CORRECT

**Threshold finding 5.** I checked the proof of Lemma 2.8 in the cited completion paper. Its Gaussian calculation works before any specialization of the deterministic algebra. Gaussian integration by parts contributes $v/n$ and the normalized trace another $1/n$. An opposite-orientation contraction produces two ordinary traces, giving a product of normalized traces with coefficient $v$. A same-orientation contraction gives just one ordinary trace and is $O(1/n)$ for fixed words. The Gaussian variance estimate $O(n^{-2})$ allows factorization in the limit.

The deterministic convergence needed here is for traces of all fixed products occurring in the recursion. In diagonal coordinates they are supplied by bounded singular values and convergence of their symmetrized law, which also determines the absolute-value law. To make the scope explicit one could write “bounded deterministic matrices for which the normalized traces of all fixed products occurring in the recursion converge.” Individual first traces alone would not suffice.

The two diagonal blocks have equal trace in each even power and vanish in odd powers. In the normalized dilation trace the two starting blocks therefore cancel the normalization factor of two. The $j$ opposite cuts of the distinguished Gaussian give exactly $v\sum_{i=0}^{j-1}m_{2i}(p_v)m_{2j-2-2i}(p_v)$ in (44). This agrees with the recursion used in traces.tex and the filter pairings.

### 10. denoising.tex line 15 · CORRECT

**Threshold finding 3, transform.** [Capitaine et al., Proposition 2.1 and (2.1), p. 9](https://arxiv.org/pdf/1006.3684#page=9) give $g_{\mu_\sigma\boxplus\nu}=g_\nu\circ F$ and $F(z)=z-\sigma^2g_{\mu_\sigma\boxplus\nu}(z)$. Substitution with $\sigma^2=v$ and the paper's $1/(z-t)$ convention gives the displayed equation. The revised reference applies to the general law. Equation (2.2) there specializes to an empirical law. In the expansion at infinity, each insertion of $vG_v$ costs at least two inverse powers compared with the leading resolvent. Successive coefficients are therefore determined from earlier ones, with the pure term $m_{2j}(\nu)$ and only lower even moments in the correction. At order two the correction is $v$, as used later.

### 11. denoising.tex line 32 · CORRECT

**Threshold finding 3, boundary formula.** In [Capitaine et al., §2.2 and Theorem 2.1, pp. 8–10](https://arxiv.org/pdf/1006.3684#page=8), the boundary height is the infimum of $h\ge0$ for which $K(s,h)\le1/\sigma^2$. For $h>0$ the kernel integral decreases strictly and continuously to zero. With $\sigma^2=v$ the height is exactly the stated positive root when it exists, and zero otherwise. The boundary map at positive height is
$$
 s+v\int\frac{s-t}{(s-t)^2+y(s)^2}\,d\nu(t)=x_{y(s)}(s),
$$
and the density there is $y(s)/(\pi v)$. The homeomorphism is increasing by its behavior at infinity. The subsequent interval endpoints have height $h>0$, so the length calculation needs no differentiation at zero height. The citation, variables and variance normalization agree.

### 12. gaussian.tex line 21 · CORRECT

**Threshold finding 5, multiple Gaussian matrices.** The same Gaussian calculation in the proof of Lemma 2.8 applies with independent labels. Differentiating a different label gives zero. Simultaneous left and right changes to the singular coordinates of $X$ preserve the joint independent Gaussian law and the compatible normalized pairings. The remaining deterministic words have convergent traces as in hunk 9.

At fixed depth the comparison uses deterministic limiting coefficients. The variance of an entry of $\omega g_i$ is therefore $\omega^2\sum_j c_{ij}^2/n=v_i/n$ by the stated induction. This uses the reference Gaussian matrices and does not assume independence of adaptive iterates. Clipping outside the limiting support changes a fixed polynomial by $o_{\mathbb P}(1)$ in normalized Frobenius norm by weak convergence and a higher moment bound. That is the precision used in the next step. The citation to the proof resolves the scope issue in this second use as well.

### 13. geometry.tex line 66 · CORRECT

**Threshold finding 4.** The joint covariance in product Frobenius space has operator norm at most $c^2/n$ because $w_j\le1$. A bilinear test in unit vectors is represented in one block by a rank-one matrix of Frobenius norm one. Hence each test has variance at most $c^2/n$ without any independence assumption on the matrix entries.

Two $1/4$-nets of size at most $9^n$ each give at most $81^n$ tests per matrix. Approximating both unit vectors costs at most half the operator norm, so a net maximum of $1/2$ suffices. Two tails and two matrices give total failure probability at most $4\cdot81^n\exp(-n/(8c^2))$. Since $\lambda_jw_j\le t$, Markov's inequality at $t\sqrt n/2$ costs at most $4c^2D_0/n^2$. A small fixed $c$ makes the combined failure probability at most $1/2$. The factor two in the Cayley bound then gives the required radius. The density, volume comparison and subsequent orbit covering bound are unchanged. The two sphere nets here are distinct from the later covering of the group.
