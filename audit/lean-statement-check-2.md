# Lean statement check: local uniqueness of a fixed orthogonal matrix

26 December 2026. A separate AI reader, which had not seen the proofs or taken part in writing the statements, compared the Lean statements in `lean/OrthogonalCompletion/` (commit db866b8) with the last paragraph of the paper's section "Exact recovery". It read the files only and ran no build. It is not an independent expert review.

**Verdict.** `orthogonal_locally_determined` and `hadamard_locally_determined`: each implies the sentence of the paper and adds a rate. No false case and no defect in a public statement.

- **Random set.** The law is uniform on sets of m positions, and the matrix is fixed. The paper takes (1/2 + d)n² positions; the Lean theorem allows every larger number too.
- **Rate.** Failure probability at most B n^(-22/5), where B depends on d, and on C in the general theorem.
- **Meaning of "locally".** The Lean statement says that X is an isolated point among the orthogonal matrices with the same revealed entries. The lemma "Local uniqueness" of the paper is stated for tangent directions. That form implies isolation, but not conversely. Prose about the Lean result should therefore say "isolated" or "locally determined", and should not cite that lemma.
- **Degenerate cases.** n = 0, 1, 2, m = n², m > n², d > 1/2 and C ≤ 0 were checked by hand. For m > n² there is no set of m positions and the statement holds by the convention 0/0 = 0.
- **Auxiliary theorem for p × n matrices.** The count p n - p(p+1)/2 is the dimension of the set of matrices with orthonormal rows for p ≤ n, and the square case follows.

**One change asked for and made.** The comment on the auxiliary theorem did not state its hypotheses. It now does. In the same commit a type annotation was added to an auxiliary statement that did not compile. The two public statements are unchanged.
