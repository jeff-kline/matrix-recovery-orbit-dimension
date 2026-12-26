# Independent audit of the compression theorem used in C

23 December 2026 · private · priority assessment · combined 47-row ledger · shorter lower-edge proof

**Verdict — VERIFIED for the dependency as stated.** I find no proof gap in the route from [Blanchi, Theorem 1.1](https://hexagonmath.org/pdf/2612.06537v1#page=2) through [Theorem 7.1](https://hexagonmath.org/pdf/2612.06537v1#page=14) to the lower edge C uses. I would cite v1 and use it. The general logarithmic result received a proof audit. For the polynomially small entries in C there is also a separate derivation replacing most of §§2–3. It keeps the characteristic and the moving trace argument from the paper. It has not had a separate cold review. These are mathematical checks by AI, without formal verification or independent human review.

## Exact substitution

For rank $k/n\to a$ put $P=I-U_1U_1^\top$, $Q=I-V_1V_1^\top$, both of rank $n-k$. Column vectorization gives $Q\otimes P$, or the permutation-equivalent reverse in row order. Let $R$ restrict to missing cells. With $N=n^2$, the two dimensions meet $\gamma=1/2$, projection density $q=(1-a)^2$, and erasure density $p=1-b$, where $b$ denotes **observed** density. Both Haar spaces must be independent and the uniform mask independent of them. For $0<p<q$,

$$
\lambda_{\min}(R(Q\otimes P)R^\top)
\longrightarrow
(\sqrt{q(1-p)}-\sqrt{p(1-q)})^2>0 .
$$

The word *nontrivial* in Theorem 7.1 matters. Its separate eventual zero multiplicity is $(|S|-(n-k)^2)_+=0$ here. An atom at one or the critical upper endpoint $p+q=1$ causes no problem. When $p=q$ this proof gives no fixed gap. Full observation needs no inversion.

For an initial Bernoulli mask of erasure fraction $p_0<q$ enlarge the missing set along an independent uniform ordering to exactly $\lfloor p'N\rfloor$ with $p_0<p'<q$. The count exception vanishes by concentration. Interlacing makes the minimum for the smaller set at least the larger set's minimum. Thus half the displayed limit at $p'$ is valid in DESIGN, item 3. The same sandwich handles deterministic counts with convergent densities. A later subset of pilot erasures inherits the bound even if chosen adaptively. An arbitrary mask dependent on the spaces has no such guarantee unless a valid containment argument is supplied. The positive certificate and optimizer proofs need this gap. The strict failure direction can use separation without the gap.

## Adjudication of the original proof

The following dispositions group the full ledger. The rows overlap. They count tests of intermediate statements, not independent proofs.

| Ledger checks | Decision | Reason for accepting the step |
|---|---|---|
| P01–P04, A01–A04 | Pass | The branch at infinity fixes both the sign and the endpoint residues. Across a deletion $ng_n=Ng_0(w)$ is constant. Shifting before Schur complementation cancels the scalar drift. Freezing a dying endpoint restores two terms off diagonal and one on diagonal. The diagonal correction cancels the change in $g_n$. Ward bounds apply separately to rows and columns of a normal resolvent. |
| P05–P12 | Pass | The row and column potential keeps half of each deleted entry. The other half pays for clipping only the positive jump. For $x\ge0$, $Z-x\le Z-\min(Z_+,x)\le Z$ and clipping cannot increase the absolute value. The radius changes on live entries before deletion. The mean, variance and upper-jump bounds therefore apply through the crossing step. A two-sided bound on the clipped jumps would be a needless extra assumption. The stored contributions bound actual large products, while live potentials bound their predictable sums. |
| P13–P15, A04–A08 | Pass | A finite net of continuous tests gives simultaneous weak control. This alone could miss a single eigenvalue. The inverse characteristic has positive real derivative in a fixed tube, so the paired divided-difference filter has a positive central lower bound and negligible leakage. Dropping the small spectral subspace costs its square-root mass times $O(k/h)$ per row. The remaining diagonal reciprocals stay regular on the smaller disk. |
| P16–P19, A09–A11 | Pass | In a difference of order $j$ the three analytic factors other than the diagonal error have total order $s$. Their weighted costs sum to at most a constant times $\sum_s {s+2\choose2}2^{-s}=8$. The large-label set is common across nodes and chosen before drawing. For the small products one factor gets at least a third of the differences. The exponent recursion below closes. |
| P20–P24, A12–A15 | Pass | The inverse on the exterior space splits off a line with form value $b_i(y)$. Restricting to the zero coordinate enforces the **positive** correction $uu^*/b_i(y)$ and removes one negative direction when $b_i<0$. This works also at eigenvalues. The translation of the trace cancels its averaged rank-one variation. Killing uses only present and past tests. See the detailed derivation. |
| P25, A16 | Pass | Hausdorff convergence alone would allow spurious eigenvalues close to isolated atoms. For a projection $WW^*$ use $W_S^*W_S+W_{S^c}^*W_{S^c}=I$. Reflection exchanges interior eigenvalues, and rank on the other side fixes the forced endpoint multiplicity off each critical equality. At a critical endpoint the ambient bound and positive band mass suffice for that edge. |
| P26–P29, A17–A18 | Pass | Haar concentration and polarization give a summable good-entry event. Independent sampling across dimensions can first be used to infer summable marginal failures at each tolerance by the second Borel–Cantelli lemma. The first lemma then handles arbitrary couplings. For (13), on $J=A^c$ the block is $-I-u(B_J-uI)^{-1}$, $u=1-z$, including the nullspace. Each fixed deleted position has a uniform complement. A union over positions and derivative bounds on compact sets suffice. |

Two quantitative checks deserve emphasis.

* Put $L=\log N$. The paper's $\epsilon^2\log L\to\infty$ absorbs $\exp(O(1/\epsilon))$ into $L^{o(\epsilon)}$. In §2 the worst ratios in the conditional variance and upper jump estimates reduce, up to those factors, to $\epsilon^{-2}L^{-\epsilon/8}$, $L^{-3\epsilon/4}$ and $L^{-\epsilon/2}$. They vanish. The resulting variance $o(V^2/L)$ and upper jump $o(V/L)$ give a summable upper-tail bound even after the polynomial unions. Choose the radius constant, then the potential threshold, then the entry threshold. The probability report reproduces the one-sided scalar inequality directly.
* In §3 substitute a mass bound $D_0=\exp(O(k))L^{-d}$ into (10). The next exponent is $\min(1+3\epsilon/4,1/2+7\epsilon/16+d/2)$. The uncapped fixed point is $1+7\epsilon/8$. Starting at $1/2+\epsilon/2$ and iterating $\lceil\log_2(16/\epsilon)\rceil$ times passes the cap. The inherited constant is square-rooted each time. Hence the final mass is $o(1/L)$, precisely what the trace proof needs. Its intrusion probability is $O(N^2 e^{-K\rho_{\min}\log N/4})$ for finitely many intervals. A fixed $K>12/\rho_{\min}$ suffices.

## Records and limits

Two fresh contexts in the same model family received a statement-only probe before proof access. Probability probe, revision 1 and analytic probe, revision 1 were sealed before probability review and analytic review. Their initial SHA-256 values were respectively `2056ea3c0457844fe6eb345f26c8b680392b854ff92937ac96c3df9a95798a73` and `8466c4ef31c00a391cf49fe84b9fe075bbadbad4de679ea759bf3bf8559efa30`. The manifest matches the sealed reports, the two proof reports, the PDF, the source and the line-numbered reference extraction. For line numbers use the lines of that file starting at 1. The probes tested forced endpoint dimensions, kernel supports, block obstructions, realizability, and characteristic consistency. Neither refuted the claim. The proof checks and separate derivation support the verdict.

The [live record](https://hexagonmath.org/abs/2612.06537v1) lists no human author claimed. Page 1 says no human reviewed the mathematics. Both PDF and extracted TeX match the API digests. The ZIP returned by the source link is repackaged relative to the archive digest in the metadata. It contains only the matching main.tex. No discrepancy in the audited mathematics was found.

The audited scope ends at the independent Haar theorem and the local implication. The derivative of rank truncation at the target projects to the tangent space, so on erased coordinates its iteration derivative is $I-R(Q\otimes P)R^\top$. This confirms the local implication in [Corollary 7.3](https://hexagonmath.org/pdf/2612.06537v1#page=15). I have not audited the deterministic counterexamples, Appendix A, the paving theorem, the interpretation of Vu et al. at poles, or the entire C manuscript. No conclusion about access to the local basin follows. If citing only the lower edge, none of those extra claims is needed.

