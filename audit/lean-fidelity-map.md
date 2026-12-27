# From the Lean theorems to the paper

The [axiom report](../evidence/lean-axioms.txt) lists 117 Lean declarations, 116 theorems and the definition `elim`. This table says for each of them which numbered result of the paper it states or helps to prove. The table in the [README](../README.md#formal-verification) is based on it. Claude wrote it on 27 December 2026 from the Lean files and the paper. The files are in `lean/OrthogonalCompletion/` unless the table says otherwise.

| Part | Files | Declarations | Result in the paper |
|---|---|---|---|
| Lemma 9: the statement | `SuccessivePivots/Theorems.lean` | `successive_pivots` | Lemma 9, as in the paper |
| Lemma 9: steps and one example | other files of `SuccessivePivots/` | `elim`, `elim_isSymm`, `elim_isIdempotentElem`, `elim_row_self`, `elim_col_self`, `elim_row_of_zero`, `sum_row_sq`, `diag_nonneg`, `diag_le_one`, `entry_sq_le_one`, `sum_row_pow_le_one`, `subweighted_pow_le`, `sum_mulVec_sq_le`, `entry_power_bound`, `sum_embedding_succ`, `card_compl_image`, `card_embedding_succ`, `one_step`, `lt_pivot`, `resid_spec`, `pivotsBounded_of_good`, `le_center`, `card_not_good_le`, `successive_pivots_centering`, `growth_diag`, `growth_off`, `minors_det_succ` | Lemma 9. `successive_pivots_centering` is an example that satisfies the hypotheses. |
| Local uniqueness for a fixed matrix | `LocalUniqueness.lean` | `orthogonal_locally_determined`, `hadamard_locally_determined`, `frame_locally_determined` | the remark that ends Section 4, which has no number |
| The same: steps | `SetSample.lean`, `NormalProjection.lean`, `Separation.lean`, `Example.lean` | `card_not_posDef_le`, `normalProj_mulVec`, `normalProj_isSymm`, `normalProj_isIdempotentElem`, `normalProj_rank`, `locallyDetermined_of_posDef`, `exists_isHadamard` | the same remark. `card_not_posDef_le` is Lemma 9 for sets. Both proofs of Theorem 3(b) use it too. Theorem 1(b) uses `successive_pivots` directly. `exists_isHadamard` shows that the hypotheses can hold. |
| Theorem 3(b), orthogonal matrices | `TitleTheorem.lean`, `Impossibility.lean` | `random_orthogonal_determined`, `random_orthogonal_product_determined` | Theorem 3(b) when all singular values are one: for one random orthogonal matrix, and for $X=UV^\top$ |
| The same: steps | `PolynomialNull.lean`, `RandomOrthogonal.lean`, `OrthogonalGroupNull.lean`, `CosineMatrix.lean`, `GoodDet.lean`, `GoodMasks.lean`, `Alternatives.lean`, `Rotation.lean`, `Positions.lean`, `TitleTheorem.lean` | `volume_zeros_eq_zero`, `exists_haar_probability`, `haar_zeros_eq_zero`, `cosineMatrix_mem`, `cosineMatrix_sq_le`, `haar_not_good_eq_zero`, `most_masks_good`, `haar_null_of_expanding`, `regular_local_bound`, `haar_bad_alternative_eq_zero`, `haar_good_alternative_eq_zero`, `most_masks_linked`, `haar_not_determined_eq_zero`, `good_iff_goodDet_ne_zero`, `continuous_goodDet` | the same case. This is a separate proof, and the general theorem does not use it. Three of its tools, `volume_zeros_eq_zero`, `haar_zeros_eq_zero` and `cosineMatrix_sq_le`, are used for the general theorem too. |
| The exact count | `ExactCount.lean`, `OrbitTangent.lean` | `exactCount_formula`, `exactCount_le`, `exactCount_one`, `finrank_range_tangentMap` | Lemma 6: formula (2) for $D$, and the rank of the derivative, which the paper's proof uses for the dimension |
| Theorem 3(a) | `Impossibility.lean` | `exact_recovery_impossible`, `successProbability_eq_zero`, `orthogonal_recovery_impossible`, `exact_recovery_impossible_of_measurable` | Theorem 3(a), for a fixed set of positions, for a random set, and for one random orthogonal matrix |
| The same: steps | `RankLemma.lean`, `HaarProduct.lean`, `GenericRank.lean`, `OrbitPath.lean`, `Averaging.lean` | `null_of_rank_lt`, `measurePreserving_mul_inv`, `measurePreserving_orthogonal_inv`, `exists_generic_rank`, `exists_orbit_path`, `null_of_local_null` | Theorem 3(a). All of these except `null_of_rank_lt` and `exists_orbit_path` are used for Theorem 3(b) too, and the two on Haar measure also for Theorem 1(b). |
| Theorem 3(b) | `Spectrum.lean` | `random_matrix_determined` | Theorem 3(b), for every list of singular values |
| The same: local condition | `Coloring.lean`, `FlatBlocks.lean`, `Assignment.lean`, `RowRigid.lean` | `exists_coloredFrame`, `card_not_prescribable_le`, `exists_assignment`, `exists_rowRigid`, `most_masks_rowRigid` | Lemma 13: `most_masks_rowRigid` is condition (21) after two rows are deleted, at almost every matrix |
| The same: deleted rows | `RowSpace.lean`, `RowCounts.lean`, `TwoLinks.lean` | `ae_locallyRowGood`, `most_masks_rowCount`, `most_masks_linkedTwice` | Lemma 14, in the form that the proof uses, and weaker forms of the two properties of the positions stated after it, which are enough: every row has at least $w$ revealed entries, and every missing position completes two rectangles |
| The same: alternatives | `OrbitChart.lean`, `OrbitLocal.lean`, `OrbitAlternatives.lean` | `exists_orbit_chart`, `bound_of_rank_eq`, `orbit_local_bound`, `orbit_null_of_expanding`, `ae_alternatives_regular` | Lemma 15: `ae_alternatives_regular` is its first statement, that alternatives are generic |
| The same: rotations and signs | `TwoRotations.lean`, `Entries.lean` | `exists_grid`, `entry_choice`, `ae_sq_ne`, `ae_not_signed` | Theorem 3(b), the last steps of its proof |
| Theorem 1(b) | `Approximate.lean` | `approximate_recovery_impossible` | Theorem 1(b), as in the paper |
| The same: fast directions | `FastProjection.lean`, `BlockCount.lean`, `HaarMoments.lean` | `fastProjection_isSymm`, `fastProjection_isIdempotentElem`, `fastProjection_rank`, `posSemidef_tangent_sub`, `exists_block_width`, `not_spreadOut_le` | Theorem 1(b) |
| The same: what a sample sees | `DetBound.lean`, `FastMasks.lean`, `ExtraRows.lean` | `abs_det_le_pow`, `abs_fastProjection_sub_le`, `most_masks_see`, `frameMatrix_gram`, `exists_extra_rows` | Theorem 1(b). `most_masks_see` takes the place of Lemma 10. It has one threshold and a weaker bound, so it does not count as a version of Lemma 10. |
| The same: volume | `HaarAverage.lean`, `CayleyVolume.lean`, `ChartMeasure.lean` | `measure_mul_haar_le`, `haar_cayley_image_le`, `haar_prod_image_le`, `volume_ball_le`, `volume_le_of_fibres`, `measurableSet_nearby` | Theorem 1(b). The first three take the place of the volume of the group in the proof of Lemma 7. |
| The same: change of variables | `QuadraticPreimages.lean`, `Multiplicity.lean`, `ChartMap.lean` | `encard_le_of_midpoint`, `encard_regular_solutions_le`, `hasFDerivAt_of_midpoint`, `lintegral_abs_det_fderiv_le`, `chartMap_contDiff`, `encard_regular_chart_le`, `abs_det_stackRows_le` | Theorems 5(b) and 11: `encard_regular_solutions_le` and `lintegral_abs_det_fderiv_le` are facts behind estimate (16), which their proofs use, the first with $4^k$ in place of $2^k$ |
| The same: covering | `NearbyPairs.lean` | `Contracts.sum_sq_le`, `exists_orthogonal_net`, `fastCount_le`, `exists_ball_cover` | Lemma 7: `exists_ball_cover` is a form of the cover (11) with one threshold. Identity (13) is `nbp_identity` in the same file, which this theorem uses and the report does not list. |
| The same: one set of positions | `FixedMask.lean` | `exists_fixed_mask_constant` | Theorem 1(b) |

## Results of the paper with an entry other than "no"

| Result | Entry | Reason |
|---|---|---|
| Theorem 1 | partial | Part (b) is stated as in the paper. Part (a) is not formalized. |
| Theorem 3 | yes | Both parts are stated for every list of singular values. |
| Theorems 5 and 11 | partial | The proofs of Theorem 5(b) and Theorem 11 use estimate (16). The count of regular solutions and the change of variables behind it are proved. |
| Lemma 6 | partial | The formula and the rank are proved. The manifold and the limiting law are not. |
| Lemma 7 | partial | Its proof uses identity (13), which is proved. The cover is proved for one threshold only. |
| Lemma 9 | yes | The statement is the same. |
| Lemma 10 | partial | Its proof uses Lemma 9. |
| Lemma 13 | partial | Its proof uses Lemma 9, and its conclusion is proved after two rows are deleted. The Lean proof also uses Lemma 9, but at specially built matrices in place of random ones. |
| Lemma 14 | partial | The conclusion is proved in the form that the proof of Theorem 3(b) uses. |
| Lemma 15 | partial | The first statement is proved for the generic sets that the proof needs. |

The proofs of Lemmas 10 and 13 are the only ones in the paper that refer to Lemma 9. Theorem 2 has the entry "no". It is deduced from Theorem 11, which is not formalized.

## The hypotheses can hold

- **Theorem 1(b).** With all $s_i=1$, the limit law has mass $1/2$ at $1$ and at $-1$, so $d(\nu)=1/2$, and $m=\lfloor n^2/4\rfloor$ gives $b=1/4$. See [the statement check](lean-statement-check-6.md).
- **Theorem 3(a).** For $S=I$ the count is $D=n(n-1)/2$, which is positive for $n\ge2$, so smaller sets of positions exist.
- **Theorem 3(b).** For $S=I$ and $\delta\le1/2$ we have $D+\delta n^2\le n^2$, so sets of that size exist. If $m>n^2$, there are none, and the statement is empty.
- **Lemma 9.** `successive_pivots_centering` applies it to $I-J/N$, where $J$ is the matrix of ones.
- **Local uniqueness.** `exists_isHadamard` gives a Hadamard matrix of every order $2^k$.

## Coverage of the build

All 99 Lean files in `lean/` are the two audit files, the two root files, or files that the root files import directly or through others. The build compiles the two libraries and both audit files. A scan of the imports on 27 December 2026 confirmed this. No file contains `sorry`, `admit` or an added axiom.
