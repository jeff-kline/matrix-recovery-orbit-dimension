# Parts that the check must cover

`paper.pdf` is the whole paper and `tex/` is its source. `README.md` is the README of its repository. `P1-SEARCH-LOG.md` is the record of the search for earlier work. `CITATIONS.md` lists every citing sentence.

## Part A: the text against the theorems

1. The title and the abstract, sentence by sentence. For each sentence name the theorem that supports it.
2. The README. Its introduction repeats the abstract, with links. Check that nothing else differs. Then check "What is new", "The two counts" with its table, "What the theorems do not say", and the evidence table under "Paper". Its links to other files of the repository do not work in this folder. The status line, the citation and the license are not part of the check.
3. Sections 1.1 and 1.2 of the paper outside the theorems: the example with 40% of the entries, the table, the paragraphs before and after each theorem, the definition of evenly spread singular vectors and the two remarks that follow it, and the examples (Hadamard matrices, partial isometries, diagonal matrices).
4. Section 1.4, "How the proofs work", against Sections 2 to 7 and the appendices. The question is whether the description is right, not whether the proofs are.
5. Section 8, "Open questions". Check each fact it states, such as the count for singular values 1 and 1+1/n, and whether each question is really left open by the theorems.
6. The section on the role of AI. The paper has no computer calculation and no formal proof. The review record is not in this folder, so do not check what is said about the reviews.
7. Consistency: hypotheses, numbers and theorem references should be the same in the abstract, the introduction, the README and Section 8.

Points that deserve particular care: which results need random singular vectors and which hold for a fixed matrix; which need bounded singular values; which need separated singular values; what is conditional on another theorem; vanishing average error as opposed to exact recovery; uniqueness among matrices with the same singular values as opposed to uniqueness among all matrices; and what "worst case" means in Theorem 5.

## Part B: the text against its sources

8. Section 1.3 of the paper, and "What is new" and "Earlier work" in the README. For each statement of the form "X proved, observed, predicted, conjectured, introduced or credited Y", open the source and check it, including the theorem or page number where one is given. Start with the statements that bear on what is new here: He et al., Romanov and Gavish, Eldar, Needell and Plan, Tanner and Wei, Vu, Chunikhina and Raich, Blanchi, Jiang and Xu, Mausberg, Berthier, Montanari and Nguyen, Amelunxen et al., Candes and Tao, and the four papers of Kline.
9. The sentences on what was not found earlier. Check that they stay within the scope of `P1-SEARCH-LOG.md`, and that the log does not contain an earlier result that the text fails to credit. You are not asked to repeat the search. If you know of an earlier result that is not credited, report it with its source.
10. The bibliography: authors, title, year, journal data and identifiers, as far as the sources you opened show them.
11. The remaining citations in `CITATIONS.md`, as far as time allows. Citations used inside proofs come last.

`SOURCES.md` lists the bibliography with links and open copies where known.
