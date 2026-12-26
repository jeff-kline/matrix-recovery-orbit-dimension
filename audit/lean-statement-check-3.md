# Lean statement check: a random orthogonal matrix is determined by about half of its entries

26 December 2026. A separate AI reader, which had not taken part in writing the statement, compared `random_orthogonal_determined` in `lean/OrthogonalCompletion/RandomOrthogonal.lean` (commit 7c4929a) with Theorem 3(b) of the paper for S = I. The proof in Lean was open and was not part of the check. The reader read the files and the source of Mathlib only and ran no build. It is not an independent expert review.

**Verdict.** Equivalent to Theorem 3(b) for S = I. No false case, no vacuity and no problem with the structures that Lean infers. No change of the statement needed.

- **Count.** For one singular value of multiplicity n the count D of the paper is n(n-1)/2, and the hypothesis on m is the same.
- **Law of the matrix.** The paper takes X = U V^T with independent Haar matrices. Lean starts from a Haar matrix X. The two laws agree by invariance. That step is not in Lean.
- **Law of the positions.** Uniform on sets of m positions. Independence is built in, since the probability is written as the average over these sets.
- **Competitors.** A real square matrix has all singular values one exactly when it is orthogonal.
- **"With probability tending to one".** The order from which the bound holds depends only on delta and epsilon, so the statement covers every sequence m = m_n that the paper allows. The form with sequences implies the uniform form.
- **Measurability.** The definition allows a set that is not measurable, through outer measure, which is sound for an upper bound. In fact the set in question is always a countable union of compact sets, hence measurable.
- **Haar measure.** The topology, the measurable sets and the group operations on the orthogonal group are the usual ones. Haar measure of total mass one is unique, and for n at least 1 it gives mass 1/2 to each of the two components.
- **Degenerate cases.** n = 0, n = 1, m > n^2, delta > 1/2 and epsilon >= 1 were checked by hand. None is false. For delta > 1/2 and large n the statement has no content, as in the paper.
- **Auxiliary theorem.** The zeros of a nonzero polynomial have measure zero, also when there are no variables.
- **Suggestions on comments.** Say that the set above is measurable, and say that the product of two independent Haar matrices is a Haar matrix and that this is not formalized.

**Not checked.** Compilation, the proof in the paper, and the other Lean files beyond what the statement uses.
