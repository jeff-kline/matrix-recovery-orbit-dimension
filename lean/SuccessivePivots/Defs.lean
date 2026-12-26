module

public import Mathlib

/-!
# Successive pivots: definitions

Definitions for Lemma 9 ("Successive pivots") of the paper in this repository. An ordered choice of `k` of the
`N` coordinates is an injection `e : Fin k ↪ Fin N`; the uniform law on these injections is the law of `k`
indices chosen one at a time, uniformly without replacement.

Every file of the library is a module: it starts with `module`, imports with `public import`, and wraps its
declarations in `@[expose] public section` … `end`.
-/

@[expose] public section

namespace SuccessivePivots

/-- The principal minor of `P` along the first `t` of the `k` chosen indices `e 0, e 1, …`.
For `t = 0` it is the determinant of the empty matrix, which is `1`. -/
noncomputable def minor {N k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (e : Fin k ↪ Fin N) {t : ℕ} (ht : t ≤ k) : ℝ :=
  (P.submatrix (fun s : Fin t => e (Fin.castLE ht s)) (fun s : Fin t => e (Fin.castLE ht s))).det

/-- The conclusion of the lemma for one ordered choice `e`: for each `t < k` the minor of order `t` is positive,
and the ratio of the minor of order `t + 1` to it is at least `c / 2`; the final minor is at least
`(c / 2) ^ k`; and the compression of `P` to the chosen coordinates is positive definite. For `c > 0` and
symmetric `P` the bound on the ratios implies the other clauses, so this is the lemma of the paper and not a
stronger one. -/
def PivotsBounded {N k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (e : Fin k ↪ Fin N) : Prop :=
  (∀ (t : ℕ) (ht : t < k), 0 < minor P e ht.le ∧ c / 2 ≤ minor P e (Nat.succ_le_of_lt ht) / minor P e ht.le) ∧
    (c / 2) ^ k ≤ minor P e le_rfl ∧ (P.submatrix e e).PosDef

open scoped Classical in
/-- The probability that `k` indices chosen one at a time, uniformly without replacement, violate
`PivotsBounded`: the number of ordered choices that violate it, divided by the number of all ordered choices.
There is a choice exactly when `k ≤ N`, which the hypotheses of the lemma imply; for `k > N` the value is `0` by
the convention for division by zero. -/
noncomputable def failureProbability {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun e : Fin k ↪ Fin N => ¬ PivotsBounded P c e).card : ℝ) /
    (Fintype.card (Fin k ↪ Fin N) : ℝ)

end SuccessivePivots

end
