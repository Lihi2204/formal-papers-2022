module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cian O'Brien, "Weighted Projections of
   Alternating Sign Matrices: Latin-Like Squares and the ASM Polytope", arXiv:2212.11676v2,
   https://arxiv.org/abs/2212.11676, DOI: https://doi.org/10.37236/11741. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Realization
public import Papers.arxiv_2212_11676.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Characterization of Weighted Projections of Alternating Sign Matrices

This module formalizes the main results and proofs of Section 2 of Cian O'Brien,
*Weighted projections of alternating sign matrices: Latin-like squares and the ASM polytope*
(`arXiv:2212.11676v2`), resolving Brualdi and Dahl's conjecture characterizing the weighted
projections of `n × n` alternating sign matrices:

* **Row-increasing realization from majorization**: if `v` is majorized by the staircase vector
  `z_n = (n, n - 1, ..., 2, 1)`, the Gale–Ryser theorem together with self-conjugacy `z_n^* = z_n`
  and horizontal reflection produces a `(0, 1)`-matrix with row sums `(1, 2, ..., n)` and column
  sums `v`, and hence a row-increasing triangle `T` whose entry-occurrence vector is `v`.
* **Trapezoid-switching algorithm to monotone triangles**: formalization of north-east and
  south-east steps, upward and downward inversions, the path relation `OccursBefore`, order-`2`
  inverted subtriangles, maximal contiguous `InvertedTrapezoid`s of equal height, and the
  trapezoid-switching operation `InvertedTrapezoid.switch`, proving that switching an inverted
  trapezoid preserves strict row-monotonicity and entry multiplicities while strictly reducing the
  path-inversion pair count `inversionPairCount`.
* **Characterization of weighted projections and monotone-triangle entry counts**: a vector `v` of
  positive integers is the weighted projection `v(A) = z_n^T A` of an `n × n` alternating sign
  matrix `A` if and only if `v ⪯ (n, n - 1, ..., 2, 1)`, and `{1, ..., n}` occur `v_1, ..., v_n`
  times in a monotone triangle of order `n` if and only if `v ⪯ (n, n - 1, ..., 2, 1)`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11676.one_le_and_le_of_majorizedBy_staircaseVec`: any vector majorized by
  `z_n = (n, n - 1, ..., 2, 1)` has all entries in `[1, n]`.
* `Papers.arxiv_2212_11676.exists_rowIncreasingTriangle_of_natMajorizedBy`,
  `Papers.arxiv_2212_11676.exists_rowIncreasingTriangle_of_majorizedBy`: existence of a
  row-increasing triangle with prescribed entry counts majorized by `z_n`.
* `Papers.arxiv_2212_11676.OccursBefore`, `Papers.arxiv_2212_11676.IsInversion`,
  `Papers.arxiv_2212_11676.beforeLessCount`, `Papers.arxiv_2212_11676.inversionPairCount`,
  `Papers.arxiv_2212_11676.InvertedTrapezoid`,
  `Papers.arxiv_2212_11676.InvertedTrapezoid.switch`: combinatorial machinery of the
  trapezoid-switching proof.
* `Papers.arxiv_2212_11676.exists_monotoneTriangle_same_entryCount`: every row-increasing
  triangle of order `n` transforms into a monotone triangle of order `n` with the same entry
  multiplicities.
* `Papers.arxiv_2212_11676.exists_asm_weightedProjection_iff`,
  `Papers.arxiv_2212_11676.exists_asm_weightedProjection_nat_iff`: characterization of ASM
  weighted projections by majorization under `z_n`.
* `Papers.arxiv_2212_11676.exists_monotoneTriangle_entryCount_iff`,
  `Papers.arxiv_2212_11676.exists_monotoneTriangle_entryCount_nat_iff`: characterization of
  entry-multiplicity vectors of order-`n` monotone triangles.

## Source correspondence

* Section 2, Conjecture 2.4 (lines 282–284):
  `exists_asm_weightedProjection_of_majorizedBy`.
* Section 2, Lemma 2.5 (lines 319–324):
  `exists_rowIncreasingTriangle_of_majorizedBy`, `exists_rowIncreasingTriangle_of_natMajorizedBy`.
* Section 2, Lemma 2.6 (lines 328–465):
  `exists_monotoneTriangle_same_entryCount`, `InvertedTrapezoid.switch`,
  `inversionPairCount_switch_lt`.
* Section 2, Theorem 2.7 (lines 469–476):
  `exists_asm_weightedProjection_iff`, `exists_asm_weightedProjection_nat_iff`.
* Section 2, worked example (lines 235–274): `exampleASM4`, `exampleASM4_weightedProjection`.
* Section 2, Corollary 2.8 (lines 559–561):
  `exists_monotoneTriangle_entryCount_iff`, `exists_monotoneTriangle_entryCount_nat_iff`.

## Formalization Notes

* In the proof of Lemma 2.6 (Section 2, lines 344 and 460–462), `f(T)`
  (`beforeLessCount`) is defined as the number of entries in `T` occurring before some entry of
  strictly smaller value, and lines 460–462 state that swapping an inversion or switching an
  inverted trapezoid always yields `f(T') < f(T)`. Theorem
  `exists_invertedTrapezoid_switch_not_lt_f` exhibits an order-`5` `RowIncreasingTriangle` where
  switching an inverted trapezoid increases `beforeLessCount` from `1` to at least `2`. Counting
  path-inversion pairs `inversionPairCount` (`|{(p, q) | OccursBefore p q ∧ T q < T p}|`) shares
  the same zero locus (`inversionPairCount = 0 ↔ beforeLessCount = 0`) and strictly decreases
  under every inversion swap and every inverted-trapezoid switch (`inversionPairCount_switch_lt`),
  completing the author's trapezoid-switching proof of Lemma 2.6 without change to
  its statement.
-/

public section

namespace Papers.arxiv_2212_11676

open Finset Matrix

/-! ### 1. Bounds and Gale–Ryser Realization for Vectors Majorized by `z_n` -/

/-- Every real vector `v : Fin n → ℝ` majorized by the staircase vector
`z_n = (n, n - 1, ..., 2, 1)` satisfies `1 ≤ v j ≤ n` at every coordinate `j`. -/
theorem one_le_and_le_of_majorizedBy_staircaseVec {n : ℕ} {v : Fin n → ℝ}
    (hmaj : TauCeti.MajorizedBy v (staircaseVec ℝ n)) (j : Fin n) :
    1 ≤ v j ∧ v j ≤ n := by
  refine ⟨hmaj.weaklySupermajorizedBy.le_of_forall_le (fun i ↦ ?_) j,
    hmaj.weaklySubmajorizedBy.le_of_forall_le (fun i ↦ ?_) j⟩
  · rw [staircaseVec_apply]
    have hpos := staircaseNat_pos i
    rw [staircaseNat_apply] at hpos
    exact_mod_cast (by omega : 1 ≤ n - i.1)
  · rw [staircaseVec_apply]
    have hle := staircaseNat_le n i
    rw [staircaseNat_apply] at hle
    exact_mod_cast hle

/-- Every integer vector `v : Fin n → ℤ` majorized by `z_n = (n, n - 1, ..., 2, 1)` satisfies
`1 ≤ v j ≤ n` at every coordinate `j`. -/
theorem one_le_and_le_of_int_majorizedBy_staircaseVec {n : ℕ} {v : Fin n → ℤ}
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (v i : ℝ)) (staircaseVec ℝ n)) (j : Fin n) :
    1 ≤ v j ∧ v j ≤ n := by
  obtain ⟨h1, h2⟩ := one_le_and_le_of_majorizedBy_staircaseVec hmaj j
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Every natural-number vector `v : Fin n → ℕ` majorized by `z_n = (n, n - 1, ..., 2, 1)`
satisfies `1 ≤ v j ≤ n` at every coordinate `j`. -/
theorem one_le_and_le_of_natMajorizedBy_staircaseNat {n : ℕ} {v : Fin n → ℕ}
    (hmaj : Matrix.NatMajorizedBy v (staircaseNat n)) (j : Fin n) :
    1 ≤ v j ∧ v j ≤ n := by
  have hreal : TauCeti.MajorizedBy (fun i ↦ (v i : ℝ)) (staircaseVec ℝ n) := by
    simpa [staircaseVec_def, staircaseNat_def] using
      (Matrix.natMajorizedBy_iff_real_majorizedBy v (staircaseNat n)).mp hmaj
  obtain ⟨h1, h2⟩ := one_le_and_le_of_majorizedBy_staircaseVec hreal j
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Upper bound `v j ≤ n` for any `v : Fin n → ℕ` majorized by `staircaseNat n`. -/
theorem le_n_of_natMajorizedBy_staircaseNat {n : ℕ} {v : Fin n → ℕ}
    (hmaj : Matrix.NatMajorizedBy v (staircaseNat n)) (j : Fin n) :
    v j ≤ n :=
  (one_le_and_le_of_natMajorizedBy_staircaseNat hmaj j).2

/-- Bridge between real majorization of an integer vector `v : Fin n → ℤ` by `staircaseVec ℝ n`
and `Matrix.NatMajorizedBy` on `fun j ↦ (v j).toNat`. -/
theorem int_majorizedBy_staircaseVec_iff_natMajorizedBy {n : ℕ} (v : Fin n → ℤ) :
    TauCeti.MajorizedBy (fun j ↦ (v j : ℝ)) (staircaseVec ℝ n) ↔
      (∀ j : Fin n, 1 ≤ v j) ∧ Matrix.NatMajorizedBy (fun j ↦ (v j).toNat) (staircaseNat n) := by
  refine ⟨fun hmaj ↦ ?_, fun ⟨hpos, hmaj⟩ ↦ ?_⟩
  · have hbnd : ∀ j : Fin n, 1 ≤ v j :=
      fun j ↦ (one_le_and_le_of_int_majorizedBy_staircaseVec hmaj j).1
    refine ⟨hbnd, (Matrix.natMajorizedBy_iff_real_majorizedBy _ _).mpr ?_⟩
    have hcast : (fun j : Fin n ↦ (((v j).toNat : ℕ) : ℝ)) = fun j : Fin n ↦ (v j : ℝ) := by
      ext j
      exact_mod_cast Int.toNat_of_nonneg (by have := hbnd j; omega)
    rw [hcast]
    simpa [staircaseVec_def, staircaseNat_def] using hmaj
  · have hreal := (Matrix.natMajorizedBy_iff_real_majorizedBy
      (fun j ↦ (v j).toNat) (staircaseNat n)).mp hmaj
    have hcast : (fun j : Fin n ↦ (((v j).toNat : ℕ) : ℝ)) = fun j : Fin n ↦ (v j : ℝ) := by
      ext j
      exact_mod_cast Int.toNat_of_nonneg (by have := hpos j; omega)
    rw [hcast] at hreal
    simpa [staircaseVec_def, staircaseNat_def] using hreal

/-- If `v : Fin n → ℕ` is majorized by `z_n = (n, n - 1, ..., 2, 1)`, then via the Gale–Ryser
theorem, self-conjugacy `z_n^* = z_n`, and horizontal reflection there exists a row-increasing
triangle `T` of order `n` whose entry-occurrence vector is `v`. -/
theorem exists_rowIncreasingTriangle_of_natMajorizedBy {n : ℕ} {v : Fin n → ℕ}
    (hmaj : Matrix.NatMajorizedBy v (staircaseNat n)) :
    ∃ T : RowIncreasingTriangle n, T.entryCount = v := by
  have hconj : Matrix.NatMajorizedBy v (Matrix.conjugateTuple n (staircaseNat n)) := by
    rwa [conjugateTuple_staircaseNat]
  obtain ⟨B, hB01, hBrow, hBcol⟩ :=
    (Matrix.exists_isZeroOneValued_rowSum_colSum_iff v (staircaseNat n)).mpr
      ⟨staircaseNat_le n, hconj⟩
  let M : Matrix (Fin n) (Fin n) ℕ := Bᵀ
  let M' : Matrix (Fin n) (Fin n) ℕ := M.submatrix Fin.revPerm id
  have hM'01 : M'.IsZeroOneValued := by
    rw [Matrix.isZeroOneValued_nat_iff_le_one]
    exact fun i j ↦ (Matrix.isZeroOneValued_nat_iff_le_one B).mp hB01 j (Fin.revPerm i)
  have hM'row : ∀ i : Fin n, M'.rowSum i = i.1 + 1 := fun i ↦ by
    have hr : M'.rowSum i = M.rowSum (Fin.revPerm i) :=
      Matrix.rowSum_submatrix_equiv M Fin.revPerm (Equiv.refl (Fin n)) i
    rw [hr, Matrix.rowSum_transpose, hBcol, Fin.revPerm_apply, staircaseNat_rev]
  have hM'col : M'.colSum = v := by
    ext j
    have hc : M'.colSum j = M.colSum j := Matrix.colSum_submatrix_equiv M Fin.revPerm id j
    rw [hc, Matrix.colSum_transpose, hBrow]
  refine ⟨rowIncreasingOfZeroOne M' hM'01 hM'row, ?_⟩
  ext j; rw [entryCount_rowIncreasingOfZeroOne, hM'col]

/-- For any vector of positive integers `v : Fin n → ℤ` majorized by `(n, n - 1, ..., 2, 1)`,
there exists a row-increasing triangle `T` of order `n` in which `1, ..., n` occur
`v_1, ..., v_n` times, respectively. -/
theorem exists_rowIncreasingTriangle_of_majorizedBy {n : ℕ} (v : Fin n → ℤ)
    (hv : ∀ j : Fin n, 0 < v j)
    (hmaj : TauCeti.MajorizedBy (fun j ↦ (v j : ℝ)) (staircaseVec ℝ n)) :
    ∃ T : RowIncreasingTriangle n, ∀ j : Fin n, (T.entryCount j : ℤ) = v j := by
  have hnat : Matrix.NatMajorizedBy (fun j ↦ (v j).toNat) (staircaseNat n) := by
    rw [Matrix.natMajorizedBy_iff_real_majorizedBy]
    have hcast : (fun j : Fin n ↦ (((v j).toNat : ℕ) : ℝ)) = fun j : Fin n ↦ (v j : ℝ) := by
      ext j
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt (hv j))
    rw [hcast]
    simpa [staircaseVec_def, staircaseNat_def] using hmaj
  obtain ⟨T, hT⟩ := exists_rowIncreasingTriangle_of_natMajorizedBy hnat
  refine ⟨T, fun j ↦ ?_⟩
  rw [congrFun hT j, Int.toNat_of_nonneg (le_of_lt (hv j))]

/-! ### 2. Positions, Inversions, and Path Potentials in Triangles -/

/-- Position `(i, j)` in a triangular array of order `n`, with `0`-indexed row `i : Fin n` and
column `j : Fin (i.1 + 1)`. -/
abbrev TriPos (n : ℕ) : Type := Σ i : Fin n, Fin (i.1 + 1)

private def mkTriPos {n : ℕ} (r c : ℕ) (hr : r < n) (hc : c ≤ r) : TriPos n :=
  ⟨⟨r, hr⟩, ⟨c, Nat.lt_succ_of_le hc⟩⟩

private lemma ne_of_row_ne {n : ℕ} {p q : TriPos n} (h : p.1.1 ≠ q.1.1) : p ≠ q :=
  fun heq ↦ h (congrArg (fun x : TriPos n ↦ x.1.1) heq)

private lemma ne_of_col_ne {n : ℕ} {p q : TriPos n} (h : p.2.1 ≠ q.2.1) : p ≠ q :=
  fun heq ↦ h (congrArg (fun x : TriPos n ↦ x.2.1) heq)

/-- Evaluate a triangular array at position `p : TriPos n`. -/
def triEval {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (p : TriPos n) : ℤ :=
  val p.1 p.2

@[simp]
lemma triEval_apply {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (p : TriPos n) :
    triEval val p = val p.1 p.2 := by rfl

private lemma triangleEntryCount_eq_card_triPos {n : ℕ}
    (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (x : ℤ) :
    triangleEntryCount val x =
      (Finset.univ.filter fun p : TriPos n ↦ triEval val p = x).card := by
  rw [triangleEntryCount_def]
  have huniv : (Finset.univ : Finset (TriPos n)) =
      Finset.univ.sigma (fun i : Fin n ↦ (Finset.univ : Finset (Fin (i.1 + 1)))) := by
    ext ⟨i, j⟩; simp
  rw [huniv, Finset.filter_sigma, Finset.card_sigma]
  rfl

private lemma triangleEntryCount_perm {n : ℕ} (val val' : ∀ i : Fin n, Fin (i.1 + 1) → ℤ)
    (σ : Equiv.Perm (TriPos n)) (hσ : ∀ p : TriPos n, triEval val' p = triEval val (σ p))
    (x : ℤ) :
    triangleEntryCount val' x = triangleEntryCount val x := by
  rw [triangleEntryCount_eq_card_triPos, triangleEntryCount_eq_card_triPos]
  refine Finset.card_bij (fun p _ ↦ σ p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, (hσ p).symm.trans hp.2⟩
  · intro _ _ _ _ h
    exact σ.injective h
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨σ.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply q⟩
    rw [hσ, σ.apply_symm_apply]
    exact hq.2

/-- Position `q` lies one step directly north-east of `p` (`p = (r + 1, c)`, `q = (r, c)`). -/
def DirectNEStep {n : ℕ} (p q : TriPos n) : Prop :=
  p.1.1 = q.1.1 + 1 ∧ p.2.1 = q.2.1

/-- Position `q` lies one step directly south-east of `p` (`p = (r, c)`, `q = (r + 1, c + 1)`). -/
def DirectSEStep {n : ℕ} (p q : TriPos n) : Prop :=
  q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 + 1

/-- Position `q` lies one step directly north-east or south-east of `p`. -/
def DirectStep {n : ℕ} (p q : TriPos n) : Prop :=
  DirectNEStep p q ∨ DirectSEStep p q

@[simp]
theorem directStep_iff {n : ℕ} (p q : TriPos n) :
    DirectStep p q ↔
      (p.1.1 = q.1.1 + 1 ∧ p.2.1 = q.2.1) ∨ (q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 + 1) :=
  Iff.rfl

instance instDecidableRelDirectNEStep {n : ℕ} : DecidableRel (@DirectNEStep n) :=
  fun p q ↦ inferInstanceAs (Decidable (p.1.1 = q.1.1 + 1 ∧ p.2.1 = q.2.1))

instance instDecidableRelDirectSEStep {n : ℕ} : DecidableRel (@DirectSEStep n) :=
  fun p q ↦ inferInstanceAs (Decidable (q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 + 1))

instance instDecidableRelDirectStep {n : ℕ} : DecidableRel (@DirectStep n) :=
  fun p q ↦ inferInstanceAs (Decidable (DirectNEStep p q ∨ DirectSEStep p q))

/-- Centered horizontal coordinate `2 * c - r` of `p = (r, c) : TriPos n`; every north-east or
south-east step increases `horizCoord` by `+1`. -/
def horizCoord {n : ℕ} (p : TriPos n) : ℤ :=
  2 * (p.2.1 : ℤ) - (p.1.1 : ℤ)

lemma horizCoord_of_directStep {n : ℕ} {p q : TriPos n} (h : DirectStep p q) :
    horizCoord q = horizCoord p + 1 := by
  rcases h with ⟨hr, hc⟩ | ⟨hr, hc⟩ <;> simp only [horizCoord] <;> omega

/-- Position `p` **occurs before** `q` in a triangle if `q` is reachable from `p` by a non-empty
sequence of north-east and south-east steps. -/
def OccursBefore {n : ℕ} (p q : TriPos n) : Prop :=
  Relation.TransGen DirectStep p q

lemma horizCoord_lt_of_occursBefore {n : ℕ} {p q : TriPos n} (h : OccursBefore p q) :
    horizCoord p < horizCoord q := by
  induction h with
  | single hs => have := horizCoord_of_directStep hs; omega
  | tail _ hs ih => have := horizCoord_of_directStep hs; omega

theorem occursBefore_irrefl {n : ℕ} (p : TriPos n) : ¬ OccursBefore p p :=
  fun h ↦ lt_irrefl _ (horizCoord_lt_of_occursBefore h)

theorem occursBefore_asymm {n : ℕ} {p q : TriPos n} (h : OccursBefore p q) : ¬ OccursBefore q p :=
  fun h' ↦ lt_asymm (horizCoord_lt_of_occursBefore h) (horizCoord_lt_of_occursBefore h')

theorem occursBefore_trans {n : ℕ} {p q r : TriPos n} (hpq : OccursBefore p q)
    (hqr : OccursBefore q r) : OccursBefore p r := Relation.TransGen.trans hpq hqr

private lemma triPos_eq_of_coords {n : ℕ} {p q : TriPos n}
    (hr : p.1.1 = q.1.1) (hc : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩
  rcases q with ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩
  simp only at hr hc
  subst hr; subst hc; rfl

private lemma reflTransGen_ne_steps {n : ℕ} :
    ∀ u : ℕ, ∀ (r c : ℕ) (hr : r + u < n) (hc : c ≤ r),
      Relation.ReflTransGen DirectStep
        (mkTriPos (r + u) c hr (by omega)) (mkTriPos r c (by omega) hc)
  | 0, r, c, hr, hc => Relation.ReflTransGen.refl
  | u + 1, r, c, hr, hc => by
    refine Relation.ReflTransGen.head (b := mkTriPos (r + u) c (by omega) (by omega)) ?_
      (reflTransGen_ne_steps u r c (by omega) hc)
    exact Or.inl ⟨by dsimp [mkTriPos]; omega, rfl⟩

private lemma reflTransGen_se_steps {n : ℕ} :
    ∀ d : ℕ, ∀ (r c : ℕ) (hr : r + d < n) (hc : c ≤ r),
      Relation.ReflTransGen DirectStep
        (mkTriPos r c (by omega) hc) (mkTriPos (r + d) (c + d) hr (by omega))
  | 0, r, c, hr, hc => Relation.ReflTransGen.refl
  | d + 1, r, c, hr, hc => by
    refine Relation.ReflTransGen.tail (b := mkTriPos (r + d) (c + d) (by omega) (by omega))
      (reflTransGen_se_steps d r c (by omega) hc) ?_
    exact Or.inr ⟨by dsimp [mkTriPos]; omega, by dsimp [mkTriPos]; omega⟩

/-- Coordinate characterization of `OccursBefore`: `q` is reachable from `p` by a non-empty path
of north-east and south-east steps if and only if `p ≠ q`, `p.2 ≤ q.2`, and
`q.1 - q.2 ≤ p.1 - p.2`. -/
theorem occursBefore_iff_coords {n : ℕ} (p q : TriPos n) :
    OccursBefore p q ↔ p ≠ q ∧ p.2.1 ≤ q.2.1 ∧ q.1.1 + p.2.1 ≤ p.1.1 + q.2.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hc, hdiff⟩ ↦ ?_⟩
  · refine ⟨fun heq ↦ occursBefore_irrefl p (heq ▸ h), ?_⟩
    induction h with
    | single hs => rcases hs with ⟨hr, hcol⟩ | ⟨hr, hcol⟩ <;> omega
    | tail _ hs ih => rcases hs with ⟨hr, hcol⟩ | ⟨hr, hcol⟩ <;> omega
  · have hp1 := p.1.2; have hp2 := p.2.2; have hq1 := q.1.2; have hq2 := q.2.2
    let d : ℕ := q.2.1 - p.2.1
    let u : ℕ := (p.1.1 + q.2.1) - (q.1.1 + p.2.1)
    let r₀ : ℕ := q.1.1 - d
    have hr₀_le : p.2.1 ≤ r₀ := by omega
    have hr_u : r₀ + u < n := by omega
    have hr_d : r₀ + d < n := by omega
    have hp_eq : mkTriPos (r₀ + u) p.2.1 hr_u (by omega) = p :=
      triPos_eq_of_coords (by dsimp [mkTriPos]; omega) rfl
    have hq_eq : mkTriPos (r₀ + d) (p.2.1 + d) hr_d (by omega) = q :=
      triPos_eq_of_coords (by dsimp [mkTriPos]; omega) (by dsimp [mkTriPos]; omega)
    have hrt : Relation.ReflTransGen DirectStep
        (mkTriPos (r₀ + u) p.2.1 hr_u (by omega))
        (mkTriPos (r₀ + d) (p.2.1 + d) hr_d (by omega)) :=
      Relation.ReflTransGen.trans
        (reflTransGen_ne_steps u r₀ p.2.1 hr_u hr₀_le)
        (reflTransGen_se_steps d r₀ p.2.1 hr_d hr₀_le)
    rw [hp_eq, hq_eq] at hrt
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left (fun h ↦ hne h.symm)

instance instDecidableRelOccursBefore {n : ℕ} : DecidableRel (@OccursBefore n) :=
  fun p q ↦ decidable_of_iff _ (occursBefore_iff_coords p q).symm

/-- Pair `(p, q)` is an **upward inversion** of `val` if `q` is directly north-east of `p` and
`val q < val p`. -/
def IsUpwardInversion {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (p q : TriPos n) : Prop :=
  DirectNEStep p q ∧ triEval val q < triEval val p

/-- Pair `(p, q)` is a **downward inversion** of `val` if `q` is directly south-east of `p` and
`val q < val p`. -/
def IsDownwardInversion {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (p q : TriPos n) : Prop :=
  DirectSEStep p q ∧ triEval val q < triEval val p

/-- Pair `(p, q)` is an **inversion** of `val` if `q` is one north-east or south-east step from `p`
and `val q < val p`. -/
def IsInversion {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (p q : TriPos n) : Prop :=
  DirectStep p q ∧ triEval val q < triEval val p

@[simp]
theorem isInversion_iff {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (p q : TriPos n) :
    IsInversion val p q ↔ DirectStep p q ∧ triEval val q < triEval val p := Iff.rfl

lemma isInversion_iff_upward_or_downward {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ)
    (p q : TriPos n) :
    IsInversion val p q ↔ IsUpwardInversion val p q ∨ IsDownwardInversion val p q := by
  simp [IsInversion, IsUpwardInversion, IsDownwardInversion, DirectStep, or_and_right]

/-- Number `f(T)` of positions `p` in `val` that occur before at least one position `q` of strictly
smaller value. -/
def beforeLessCount {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) : ℕ :=
  (Finset.univ.filter fun p : TriPos n ↦
    ∃ q : TriPos n, OccursBefore p q ∧ triEval val q < triEval val p).card

/-- Number of pairs `(p, q)` in `val` with `OccursBefore p q` and `val q < val p`. -/
def inversionPairCount {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) : ℕ :=
  (Finset.univ.filter fun pq : TriPos n × TriPos n ↦
    OccursBefore pq.1 pq.2 ∧ triEval val pq.2 < triEval val pq.1).card

/-- Both `beforeLessCount` and `inversionPairCount` vanish on the exact same triangular arrays. -/
theorem beforeLessCount_eq_zero_iff_inversionPairCount_eq_zero {n : ℕ}
    (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) :
    beforeLessCount val = 0 ↔ inversionPairCount val = 0 := by
  simp only [beforeLessCount, inversionPairCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left, Prod.forall, not_exists, not_and]

/-- Every non-increasing failure along a north-east / south-east path contains at least one direct
inversion; hence `0 < beforeLessCount val` if and only if `val` contains an inversion. -/
theorem exists_inversion_iff_beforeLessCount_pos {n : ℕ}
    (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) :
    (∃ p q : TriPos n, IsInversion val p q) ↔ 0 < beforeLessCount val := by
  rw [beforeLessCount, Finset.card_pos]
  refine ⟨fun ⟨p, q, hstep, hlt⟩ ↦ ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, q, Relation.TransGen.single hstep, hlt⟩⟩, fun ⟨p, hp⟩ ↦ ?_⟩
  obtain ⟨_, q, hpq, hlt⟩ := Finset.mem_filter.mp hp
  induction hpq with
  | single hs => exact ⟨p, _, hs, hlt⟩
  | @tail b c _ hs ih =>
    by_cases hbc : triEval val c < triEval val b
    · exact ⟨b, c, hs, hbc⟩
    · exact ih (by omega)

theorem exists_inversion_iff_inversionPairCount_pos {n : ℕ}
    (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) :
    (∃ p q : TriPos n, IsInversion val p q) ↔ 0 < inversionPairCount val := by
  rw [exists_inversion_iff_beforeLessCount_pos]
  have h0 := beforeLessCount_eq_zero_iff_inversionPairCount_eq_zero val
  omega

/-- Every monotone triangle `M` has zero inversions, and hence `beforeLessCount M.val = 0`. -/
theorem beforeLessCount_monotoneTriangle {n : ℕ} (M : MonotoneTriangle n) :
    beforeLessCount M.val = 0 := by
  by_contra hne
  obtain ⟨p, q, hstep, hlt⟩ :=
    (exists_inversion_iff_beforeLessCount_pos M.val).mpr (Nat.pos_of_ne_zero hne)
  rcases hstep with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · have hi : q.1.1 + 1 < n := hr ▸ p.1.2
    have hp_eq : p = ⟨⟨q.1.1 + 1, hi⟩, q.2.castSucc⟩ := triPos_eq_of_coords hr hc
    rw [hp_eq] at hlt
    have hle := M.ne_le q.1 hi q.2
    dsimp [triEval] at hlt; omega
  · have hi : p.1.1 + 1 < n := hr ▸ q.1.2
    have hq_eq : q = ⟨⟨p.1.1 + 1, hi⟩, p.2.succ⟩ := triPos_eq_of_coords hr hc
    rw [hq_eq] at hlt
    have hle := M.se_le p.1 hi p.2
    dsimp [triEval] at hlt; omega

/-- Any row-increasing triangle `T` with zero inversions is a `MonotoneTriangle n` with bottom row
`(1, 2, ..., n)` and entry-occurrence vector `T.entryCount`. -/
def RowIncreasingTriangle.toMonotoneTriangleOfNoInversion {n : ℕ}
    (T : RowIncreasingTriangle n) (hno : ¬ ∃ p q : TriPos n, IsInversion T.val p q) :
    MonotoneTriangle n where
  val := T.val
  row_strict' := T.row_strict
  ne_le' i hi j := by
    by_contra hlt; push Not at hlt
    exact hno ⟨⟨⟨i.1 + 1, hi⟩, j.castSucc⟩, ⟨i, j⟩, Or.inl ⟨rfl, rfl⟩, hlt⟩
  se_le' i hi j := by
    by_contra hlt; push Not at hlt
    exact hno ⟨⟨i, j⟩, ⟨⟨i.1 + 1, hi⟩, j.succ⟩, Or.inr ⟨rfl, rfl⟩, hlt⟩

@[simp]
theorem RowIncreasingTriangle.val_toMonotoneTriangleOfNoInversion {n : ℕ}
    (T : RowIncreasingTriangle n) (hno : ¬ ∃ p q : TriPos n, IsInversion T.val p q) :
    (T.toMonotoneTriangleOfNoInversion hno).val = T.val := by rfl

theorem RowIncreasingTriangle.bottomRow_toMonotoneTriangleOfNoInversion {n : ℕ}
    (T : RowIncreasingTriangle n) (hno : ¬ ∃ p q : TriPos n, IsInversion T.val p q) (j : Fin n) :
    (T.toMonotoneTriangleOfNoInversion hno).bottomRow j = (j : ℤ) + 1 := by
  rw [MonotoneTriangle.bottomRow_def]; exact T.bottomRow_eq_std j

theorem RowIncreasingTriangle.entryCount_toMonotoneTriangleOfNoInversion {n : ℕ}
    (T : RowIncreasingTriangle n) (hno : ¬ ∃ p q : TriPos n, IsInversion T.val p q) :
    monotoneEntryCount (T.toMonotoneTriangleOfNoInversion hno) = T.entryCount := by
  ext c; rw [monotoneEntryCount_def, T.entryCount_def]; rfl

/-! ### 3. Strict Decrease of `inversionPairCount` under Inversion Swaps -/

private def pairCountOnPos {n : ℕ} (F : TriPos n → ℤ) : ℕ :=
  (Finset.univ.filter fun pq : TriPos n × TriPos n ↦
    OccursBefore pq.1 pq.2 ∧ F pq.2 < F pq.1).card

private lemma inversionPairCount_eq_pairCountOnPos {n : ℕ}
    (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) :
    inversionPairCount val = pairCountOnPos (triEval val) := by rfl

private lemma pairCountOnPos_eq_double_sum {n : ℕ} (F : TriPos n → ℤ) :
    pairCountOnPos F =
      ∑ r : TriPos n, ∑ s : TriPos n, if OccursBefore r s ∧ F s < F r then 1 else 0 := by
  rw [pairCountOnPos, Finset.card_filter, Fintype.sum_prod_type]

private lemma sum_two_points_split {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α} (hpq : p ≠ q) (g : α → ℕ) :
    ∑ x : α, g x = g p + g q + ∑ x ∈ (Finset.univ.erase p).erase q, g x := by
  have hp : p ∈ (Finset.univ : Finset α) := Finset.mem_univ p
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq, add_assoc]

private def invTerm {n : ℕ} (H : TriPos n → ℤ) (r s : TriPos n) : ℕ :=
  if OccursBefore r s ∧ H s < H r then 1 else 0

/-- Swapping any direct north-east or south-east inversion `(p, q)` (`DirectStep p q` and
`F q < F p`) strictly reduces the path-inversion pair count `pairCountOnPos`. -/
private theorem pairCountOnPos_comp_swap_lt {n : ℕ} (F : TriPos n → ℤ) {p q : TriPos n}
    (hstep : DirectStep p q) (hlt : F q < F p) :
    pairCountOnPos (F ∘ Equiv.swap p q) < pairCountOnPos F := by
  let F' : TriPos n → ℤ := F ∘ Equiv.swap p q
  have hpq : p ≠ q := fun heq ↦ by
    subst heq; have := horizCoord_of_directStep hstep; omega
  have hFp : F' p = F q := by simp [F', Equiv.swap_apply_left]
  have hFq : F' q = F p := by simp [F', Equiv.swap_apply_right]
  have hFother : ∀ x : TriPos n, x ≠ p → x ≠ q → F' x = F x :=
    fun x hxp hxq ↦ by simp [F', Equiv.swap_apply_of_ne_of_ne hxp hxq]
  rw [pairCountOnPos_eq_double_sum, pairCountOnPos_eq_double_sum]
  change (∑ r : TriPos n, ∑ s : TriPos n, invTerm F' r s) <
    ∑ r : TriPos n, ∑ s : TriPos n, invTerm F r s
  rw [sum_two_points_split hpq (fun r ↦ ∑ s : TriPos n, invTerm F' r s),
      sum_two_points_split hpq (fun r ↦ ∑ s : TriPos n, invTerm F r s)]
  have hrest : ∑ r ∈ (Finset.univ.erase p).erase q, (∑ s : TriPos n, invTerm F' r s) ≤
      ∑ r ∈ (Finset.univ.erase p).erase q, (∑ s : TriPos n, invTerm F r s) := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hFr : F' r = F r := hFother r hrp hrq
    rw [sum_two_points_split hpq (invTerm F' r), sum_two_points_split hpq (invTerm F r)]
    have hs_eq : ∑ s ∈ (Finset.univ.erase p).erase q, invTerm F' r s =
        ∑ s ∈ (Finset.univ.erase p).erase q, invTerm F r s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsq : s ≠ q := (Finset.mem_erase.mp hs).1
      have hsp : s ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      rw [invTerm, invTerm, hFr, hFother s hsp hsq]
    have hpq_le : invTerm F' r p + invTerm F' r q ≤ invTerm F r p + invTerm F r q := by
      rw [invTerm, invTerm, invTerm, invTerm, hFr, hFp, hFq]
      by_cases hob_p : OccursBefore r p
      · have hob_q : OccursBefore r q := Relation.TransGen.tail hob_p hstep
        simp only [hob_p, hob_q, true_and]; split_ifs <;> omega
      · by_cases hob_q : OccursBefore r q <;>
          simp only [hob_p, hob_q, true_and, false_and, ↓reduceIte, zero_add]
        · split_ifs <;> omega
        · omega
    omega
  have hpq_rows : (∑ s : TriPos n, invTerm F' p s) + (∑ s : TriPos n, invTerm F' q s) <
      (∑ s : TriPos n, invTerm F p s) + (∑ s : TriPos n, invTerm F q s) := by
    rw [sum_two_points_split hpq (invTerm F' p), sum_two_points_split hpq (invTerm F' q),
        sum_two_points_split hpq (invTerm F p), sum_two_points_split hpq (invTerm F q)]
    have hs_le : ∑ s ∈ (Finset.univ.erase p).erase q, invTerm F' p s +
        ∑ s ∈ (Finset.univ.erase p).erase q, invTerm F' q s ≤
        ∑ s ∈ (Finset.univ.erase p).erase q, invTerm F p s +
        ∑ s ∈ (Finset.univ.erase p).erase q, invTerm F q s := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsq : s ≠ q := (Finset.mem_erase.mp hs).1
      have hsp : s ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      rw [invTerm, invTerm, invTerm, invTerm, hFp, hFq, hFother s hsp hsq]
      by_cases hob_q : OccursBefore q s
      · have hob_p : OccursBefore p s := Relation.TransGen.head hstep hob_q
        simp only [hob_p, hob_q, true_and]; split_ifs <;> omega
      · by_cases hob_p : OccursBefore p s <;>
          simp only [hob_p, hob_q, true_and, false_and, ↓reduceIte, add_zero]
        · split_ifs <;> omega
        · omega
    have hob_pp : ¬ OccursBefore p p := occursBefore_irrefl p
    have hob_qq : ¬ OccursBefore q q := occursBefore_irrefl q
    have hob_pq : OccursBefore p q := Relation.TransGen.single hstep
    have hob_qp : ¬ OccursBefore q p := occursBefore_asymm hob_pq
    have hnot_lt' : ¬ F' q < F' p := by rw [hFp, hFq]; omega
    have h4' : invTerm F' p p + invTerm F' p q + (invTerm F' q p + invTerm F' q q) = 0 := by
      simp [invTerm, hob_pp, hob_qq, hob_pq, hob_qp, hnot_lt']
    have h4 : invTerm F p p + invTerm F p q + (invTerm F q p + invTerm F q q) = 1 := by
      simp [invTerm, hob_pp, hob_qq, hob_pq, hob_qp, hlt]
    omega
  omega

private def PairsDisjoint {α : Type*} (e₁ e₂ : α × α) : Prop :=
  e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

private def applySwaps {α : Type*} [DecidableEq α] : List (α × α) → Equiv.Perm α
  | [] => Equiv.refl α
  | pq :: tl => (Equiv.swap pq.1 pq.2).trans (applySwaps tl)

private lemma applySwaps_of_not_mem {α : Type*} [DecidableEq α] (L : List (α × α)) (x : α)
    (hx : ∀ pq ∈ L, x ≠ pq.1 ∧ x ≠ pq.2) :
    applySwaps L x = x := by
  induction L with
  | nil => rfl
  | cons pq tl ih =>
    obtain ⟨h1, h2⟩ := hx pq List.mem_cons_self
    simp only [applySwaps, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ih (fun e he ↦ hx e (List.mem_cons_of_mem _ he))

private lemma applySwaps_fst_of_mem {α : Type*} [DecidableEq α] {L : List (α × α)}
    (hpw : L.Pairwise PairsDisjoint) (hne : ∀ e ∈ L, e.1 ≠ e.2)
    {pq : α × α} (hmem : pq ∈ L) :
    applySwaps L pq.1 = pq.2 := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [applySwaps, Equiv.trans_apply, Equiv.swap_apply_left]
      exact applySwaps_of_not_mem tl pq.2 fun e he ↦ ⟨(hpw.1 e he).2.2.1, (hpw.1 e he).2.2.2⟩
    · obtain ⟨h1, _, h3, _⟩ := hpw.1 pq htl
      simp only [applySwaps, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
      exact ih hpw.2 (fun e he ↦ hne e (List.mem_cons_of_mem _ he)) htl

private lemma applySwaps_snd_of_mem {α : Type*} [DecidableEq α] {L : List (α × α)}
    (hpw : L.Pairwise PairsDisjoint) (hne : ∀ e ∈ L, e.1 ≠ e.2)
    {pq : α × α} (hmem : pq ∈ L) :
    applySwaps L pq.2 = pq.1 := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [applySwaps, Equiv.trans_apply, Equiv.swap_apply_right]
      exact applySwaps_of_not_mem tl pq.1 fun e he ↦ ⟨(hpw.1 e he).1, (hpw.1 e he).2.1⟩
    · obtain ⟨_, h2, _, h4⟩ := hpw.1 pq htl
      simp only [applySwaps, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
      exact ih hpw.2 (fun e he ↦ hne e (List.mem_cons_of_mem _ he)) htl

private lemma pairCountOnPos_comp_applySwaps_lt {n : ℕ} (F : TriPos n → ℤ)
    (L : List (TriPos n × TriPos n)) (hLne : L ≠ []) (hpw : L.Pairwise PairsDisjoint)
    (hinv : ∀ pq ∈ L, DirectStep pq.1 pq.2 ∧ F pq.2 < F pq.1) :
    pairCountOnPos (F ∘ applySwaps L) < pairCountOnPos F := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons pq tl ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hstep, hlt⟩ := hinv pq List.mem_cons_self
    have hcomp : F ∘ applySwaps (pq :: tl) = (F ∘ applySwaps tl) ∘ Equiv.swap pq.1 pq.2 := rfl
    rw [hcomp]
    have hp1 : applySwaps tl pq.1 = pq.1 :=
      applySwaps_of_not_mem tl pq.1 fun e he ↦ ⟨(hpw.1 e he).1, (hpw.1 e he).2.1⟩
    have hp2 : applySwaps tl pq.2 = pq.2 :=
      applySwaps_of_not_mem tl pq.2 fun e he ↦ ⟨(hpw.1 e he).2.2.1, (hpw.1 e he).2.2.2⟩
    have hlt_tl : (F ∘ applySwaps tl) pq.2 < (F ∘ applySwaps tl) pq.1 := by
      simpa [hp1, hp2] using hlt
    have hstep_lt := pairCountOnPos_comp_swap_lt (F ∘ applySwaps tl) hstep hlt_tl
    rcases tl with _ | ⟨hd, tl'⟩
    · simpa [applySwaps] using hstep_lt
    · exact lt_trans hstep_lt (ih (List.cons_ne_nil _ _) hpw.2
        (fun e he ↦ hinv e (List.mem_cons_of_mem _ he)))

/-! ### 4. Order-2 Inverted Subtriangles, Inverted Trapezoids, and Lemma `monotone` -/

/-- Top position `(i, j)` of the `j`-th order-`2` subtriangle between rows `i` and `i + 1`. -/
def subtriTopPos {n : ℕ} (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) : TriPos n :=
  ⟨⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩

/-- Bottom-left position `(i + 1, j)` of the `j`-th order-`2` subtriangle between rows `i` and
`i + 1`. -/
def subtriBotLeftPos {n : ℕ} (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) : TriPos n :=
  ⟨⟨i + 1, hi⟩, ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩⟩

/-- Bottom-right position `(i + 1, j + 1)` of the `j`-th order-`2` subtriangle between rows `i` and
`i + 1`. -/
def subtriBotRightPos {n : ℕ} (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) : TriPos n :=
  ⟨⟨i + 1, hi⟩, ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩⟩

/-- Order-`2` subtriangle `(i, j)` of `T` has an **upward** inversion (`T(i, j) < T(i + 1, j)`). -/
def IsUpwardSubtriangle {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) : Prop :=
  triEval T.val (subtriTopPos i hi j hj) < triEval T.val (subtriBotLeftPos i hi j hj)

@[simp]
lemma isUpwardSubtriangle_iff {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) :
    IsUpwardSubtriangle T i hi j hj ↔
      T ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ <
        T ⟨i + 1, hi⟩ ⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hj)⟩ := by rfl

/-- Order-`2` subtriangle `(i, j)` of `T` has a **downward** inversion
(`T(i + 1, j + 1) < T(i, j)`). -/
def IsDownwardSubtriangle {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) : Prop :=
  triEval T.val (subtriBotRightPos i hi j hj) < triEval T.val (subtriTopPos i hi j hj)

@[simp]
lemma isDownwardSubtriangle_iff {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) :
    IsDownwardSubtriangle T i hi j hj ↔
      T ⟨i + 1, hi⟩ ⟨j + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ <
        T ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ := by rfl

/-- Order-`2` subtriangle `(i, j)` of `T` is an **inverted triangle**. -/
def IsInvertedSubtriangle {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) : Prop :=
  IsUpwardSubtriangle T i hi j hj ∨ IsDownwardSubtriangle T i hi j hj

@[simp]
theorem isInvertedSubtriangle_iff {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) :
    IsInvertedSubtriangle T i hi j hj ↔
      IsUpwardSubtriangle T i hi j hj ∨ IsDownwardSubtriangle T i hi j hj := by rfl

instance instDecidableIsUpwardSubtriangle {n : ℕ} (T : RowIncreasingTriangle n)
    (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) : Decidable (IsUpwardSubtriangle T i hi j hj) :=
  inferInstanceAs (Decidable (triEval T.val (subtriTopPos i hi j hj) <
    triEval T.val (subtriBotLeftPos i hi j hj)))

instance instDecidableIsDownwardSubtriangle {n : ℕ} (T : RowIncreasingTriangle n)
    (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) :
    Decidable (IsDownwardSubtriangle T i hi j hj) :=
  inferInstanceAs (Decidable (triEval T.val (subtriBotRightPos i hi j hj) <
    triEval T.val (subtriTopPos i hi j hj)))

instance instDecidableIsInvertedSubtriangle {n : ℕ} (T : RowIncreasingTriangle n)
    (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) :
    Decidable (IsInvertedSubtriangle T i hi j hj) :=
  inferInstanceAs (Decidable (IsUpwardSubtriangle T i hi j hj ∨ IsDownwardSubtriangle T i hi j hj))

private lemma botLeft_lt_botRight {n : ℕ} (T : RowIncreasingTriangle n) (i : ℕ) (hi : i + 1 < n)
    (j : ℕ) (hj : j ≤ i) :
    triEval T.val (subtriBotLeftPos i hi j hj) < triEval T.val (subtriBotRightPos i hi j hj) :=
  T.strictMono_row ⟨i + 1, hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))

/-- In a row-increasing triangle, an order-`2` subtriangle cannot simultaneously have both an
upward and a downward inversion. -/
theorem not_upward_and_downward_subtriangle {n : ℕ} (T : RowIncreasingTriangle n)
    (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj : j ≤ i) :
    ¬ (IsUpwardSubtriangle T i hi j hj ∧ IsDownwardSubtriangle T i hi j hj) := by
  rintro ⟨hU, hD⟩; have hrow := botLeft_lt_botRight T i hi j hj
  rw [IsUpwardSubtriangle] at hU; rw [IsDownwardSubtriangle] at hD; omega

/-- Non-inverted order-`2` subtriangles satisfy `T(i + 1, j) ≤ T(i, j) ≤ T(i + 1, j + 1)`. -/
theorem bounds_of_not_isInvertedSubtriangle {n : ℕ} (T : RowIncreasingTriangle n)
    {i : ℕ} {hi : i + 1 < n} {j : ℕ} {hj : j ≤ i}
    (hnot : ¬ IsInvertedSubtriangle T i hi j hj) :
    triEval T.val (subtriBotLeftPos i hi j hj) ≤ triEval T.val (subtriTopPos i hi j hj) ∧
      triEval T.val (subtriTopPos i hi j hj) ≤ triEval T.val (subtriBotRightPos i hi j hj) := by
  cases T
  rw [IsInvertedSubtriangle, IsUpwardSubtriangle, IsDownwardSubtriangle] at hnot
  push Not at hnot; exact hnot

/-- Two overlapping order-`2` subtriangles at the same height cannot have a downward inversion
immediately to the left of an upward inversion, because row `i` is strictly increasing. -/
theorem not_downward_then_upward {n : ℕ} (T : RowIncreasingTriangle n)
    (i : ℕ) (hi : i + 1 < n) (j : ℕ) (hj1 : j + 1 ≤ i) :
    ¬ (IsDownwardSubtriangle T i hi j (Nat.le_of_succ_le hj1) ∧
       IsUpwardSubtriangle T i hi (j + 1) hj1) := by
  rintro ⟨hD, hU⟩; rw [IsDownwardSubtriangle] at hD; rw [IsUpwardSubtriangle] at hU
  have htop : triEval T.val (subtriTopPos i hi j (Nat.le_of_succ_le hj1)) <
      triEval T.val (subtriTopPos i hi (j + 1) hj1) :=
    T.strictMono_row ⟨i, Nat.lt_of_succ_lt hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
  have hshared : subtriBotRightPos i hi j (Nat.le_of_succ_le hj1) =
      subtriBotLeftPos i hi (j + 1) hj1 := rfl
  rw [hshared] at hD; omega

/-- An **inverted trapezoid** of a row-increasing triangle `T` is a maximal non-empty contiguous
run `[left, right]` (`0 ≤ left ≤ right ≤ row`) of overlapping inverted order-`2` subtriangles at a
common height (`n - 2 - row`). -/
structure InvertedTrapezoid {n : ℕ} (T : RowIncreasingTriangle n) where
  /-- Upper `0`-indexed row `i` of the trapezoid (lower row is `row + 1`). -/
  row : ℕ
  /-- Proof that `row + 1 < n`. -/
  hrow : row + 1 < n
  /-- Leftmost inverted subtriangle index in row `row`. -/
  left : ℕ
  /-- Rightmost inverted subtriangle index in row `row`. -/
  right : ℕ
  /-- Non-emptiness `left ≤ right` of the contiguous run. -/
  hle : left ≤ right
  /-- Upper bound `right ≤ row`. -/
  hright : right ≤ row
  /-- Every subtriangle `j ∈ [left, right]` is inverted. -/
  inverted : ∀ j : ℕ, (hj : left ≤ j ∧ j ≤ right) →
    IsInvertedSubtriangle T row hrow j (hj.2.trans hright)
  /-- Maximality on the left (`left = 0` or `left - 1` is not inverted). -/
  max_left : ∀ ha : 0 < left, ¬ IsInvertedSubtriangle T row hrow (left - 1) (by omega)
  /-- Maximality on the right (`right = row` or `right + 1` is not inverted). -/
  max_right : ∀ hb : right < row, ¬ IsInvertedSubtriangle T row hrow (right + 1) (by omega)

/-- Every row-increasing triangle containing at least one inversion possesses an
`InvertedTrapezoid`. -/
theorem exists_invertedTrapezoid_of_inversion {n : ℕ} (T : RowIncreasingTriangle n)
    (hinv : ∃ p q : TriPos n, IsInversion T.val p q) :
    Nonempty (InvertedTrapezoid T) := by
  classical
  obtain ⟨p, q, hstep, hlt⟩ := hinv
  have hex_sub : ∃ (i : ℕ) (hi : i + 1 < n) (j₀ : ℕ) (hj₀ : j₀ ≤ i),
      IsInvertedSubtriangle T i hi j₀ hj₀ := by
    rcases hstep with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · have hi : q.1.1 + 1 < n := hr ▸ p.1.2
      have hj₀ : q.2.1 ≤ q.1.1 := Nat.lt_succ_iff.mp q.2.2
      have hp_eq : subtriBotLeftPos q.1.1 hi q.2.1 hj₀ = p :=
        triPos_eq_of_coords hr.symm hc.symm
      have hq_eq : subtriTopPos q.1.1 hi q.2.1 hj₀ = q :=
        triPos_eq_of_coords rfl rfl
      refine ⟨q.1.1, hi, q.2.1, hj₀, Or.inl ?_⟩
      rw [IsUpwardSubtriangle, hp_eq, hq_eq]; exact hlt
    · have hi : p.1.1 + 1 < n := hr ▸ q.1.2
      have hj₀ : p.2.1 ≤ p.1.1 := Nat.lt_succ_iff.mp p.2.2
      have hp_eq : subtriTopPos p.1.1 hi p.2.1 hj₀ = p :=
        triPos_eq_of_coords rfl rfl
      have hq_eq : subtriBotRightPos p.1.1 hi p.2.1 hj₀ = q :=
        triPos_eq_of_coords hr.symm hc.symm
      refine ⟨p.1.1, hi, p.2.1, hj₀, Or.inr ?_⟩
      rw [IsDownwardSubtriangle, hp_eq, hq_eq]; exact hlt
  obtain ⟨i, hi, j₀, hj₀, hj₀_inv⟩ := hex_sub
  let P_left : ℕ → Prop := fun a ↦
    a ≤ j₀ ∧ ∀ k : ℕ, (hk : a ≤ k ∧ k ≤ j₀) →
      IsInvertedSubtriangle T i hi k (hk.2.trans hj₀)
  have hex_left : ∃ a, P_left a := ⟨j₀, le_rfl, fun k hk ↦ by
    obtain rfl : k = j₀ := by omega
    exact hj₀_inv⟩
  let a₀ : ℕ := Nat.find hex_left
  have ha₀ : P_left a₀ := Nat.find_spec hex_left
  let P_right : ℕ → Prop := fun d ↦
    d ≤ i - j₀ ∧ ∀ k : ℕ, (hk : j₀ ≤ k ∧ k ≤ i - d) →
      IsInvertedSubtriangle T i hi k (by omega)
  have hex_right : ∃ d, P_right d := ⟨i - j₀, le_rfl, fun k hk ↦ by
    obtain rfl : k = j₀ := by omega
    exact hj₀_inv⟩
  let d₀ : ℕ := Nat.find hex_right
  have hd₀ : P_right d₀ := Nat.find_spec hex_right
  refine ⟨{
    row := i, hrow := hi, left := a₀, right := i - d₀
    hle := by have := ha₀.1; have := hd₀.1; omega
    hright := Nat.sub_le i d₀
    inverted := fun k hk ↦ if hkj : k ≤ j₀ then ha₀.2 k ⟨hk.1, hkj⟩
      else hd₀.2 k ⟨by omega, hk.2⟩
    max_left := fun ha hprev ↦ Nat.find_min hex_left (m := a₀ - 1) (by omega)
      ⟨by omega, fun k hk ↦ by
        by_cases hka : k = a₀ - 1
        · subst hka; exact hprev
        · exact ha₀.2 k ⟨by omega, hk.2⟩⟩
    max_right := fun hb hnext ↦ Nat.find_min hex_right (m := d₀ - 1) (by omega)
      ⟨by omega, fun k hk ↦ by
        by_cases hkb : k = i - d₀ + 1
        · subst hkb; exact hnext
        · exact hd₀.2 k ⟨hk.1, by omega⟩⟩ }⟩

namespace InvertedTrapezoid

/-- The unique inversion pair `(src, dst)` of the `j`-th inverted subtriangle (`j ∈ [left, right]`)
inside an `InvertedTrapezoid`. -/
def invPair {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T)
    (j : ℕ) (hj : j ≤ Z.row) : TriPos n × TriPos n :=
  if IsUpwardSubtriangle T Z.row Z.hrow j hj then
    (subtriBotLeftPos Z.row Z.hrow j hj, subtriTopPos Z.row Z.hrow j hj)
  else
    (subtriTopPos Z.row Z.hrow j hj, subtriBotRightPos Z.row Z.hrow j hj)

private lemma invPair_directStep_and_lt {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : ℕ) (hj : Z.left ≤ j ∧ j ≤ Z.right) :
    let pq := Z.invPair j (hj.2.trans Z.hright)
    DirectStep pq.1 pq.2 ∧ triEval T.val pq.2 < triEval T.val pq.1 := by
  dsimp only [invPair]
  split_ifs with hU
  · exact ⟨Or.inl ⟨rfl, rfl⟩, hU⟩
  · exact ⟨Or.inr ⟨rfl, rfl⟩, (Z.inverted j hj).resolve_left hU⟩

private lemma pairsDisjoint_invPair_of_lt {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) {j₁ j₂ : ℕ}
    (hj₁ : Z.left ≤ j₁ ∧ j₁ ≤ Z.right) (hj₂ : Z.left ≤ j₂ ∧ j₂ ≤ Z.right) (hlt : j₁ < j₂) :
    PairsDisjoint (Z.invPair j₁ (hj₁.2.trans Z.hright))
      (Z.invPair j₂ (hj₂.2.trans Z.hright)) := by
  have hr₁ : j₁ ≤ Z.row := hj₁.2.trans Z.hright
  have hr₂ : j₂ ≤ Z.row := hj₂.2.trans Z.hright
  dsimp only [invPair]
  split_ifs with hU₁ hU₂ hU₂
  · exact ⟨ne_of_col_ne (by dsimp [subtriBotLeftPos]; omega),
      ne_of_row_ne (by dsimp [subtriBotLeftPos, subtriTopPos]; omega),
      ne_of_row_ne (by dsimp [subtriTopPos, subtriBotLeftPos]; omega),
      ne_of_col_ne (by dsimp [subtriTopPos]; omega)⟩
  · exact ⟨ne_of_row_ne (by dsimp [subtriBotLeftPos, subtriTopPos]; omega),
      ne_of_col_ne (by dsimp [subtriBotLeftPos, subtriBotRightPos]; omega),
      ne_of_col_ne (by dsimp [subtriTopPos]; omega),
      ne_of_row_ne (by dsimp [subtriTopPos, subtriBotRightPos]; omega)⟩
  · have hD₁ : IsDownwardSubtriangle T Z.row Z.hrow j₁ hr₁ :=
      (Z.inverted j₁ hj₁).resolve_left hU₁
    refine ⟨ne_of_row_ne (by dsimp [subtriTopPos, subtriBotLeftPos]; omega),
      ne_of_col_ne (by dsimp [subtriTopPos]; omega), ?_,
      ne_of_row_ne (by dsimp [subtriBotRightPos, subtriTopPos]; omega)⟩
    intro heq
    have hc := congrArg (fun p : TriPos n ↦ p.2.1) heq
    dsimp [subtriBotRightPos, subtriBotLeftPos] at hc
    obtain rfl : j₂ = j₁ + 1 := by omega
    exact not_downward_then_upward T Z.row Z.hrow j₁ hr₂ ⟨hD₁, hU₂⟩
  · exact ⟨ne_of_col_ne (by dsimp [subtriTopPos]; omega),
      ne_of_row_ne (by dsimp [subtriTopPos, subtriBotRightPos]; omega),
      ne_of_row_ne (by dsimp [subtriBotRightPos, subtriTopPos]; omega),
      ne_of_col_ne (by dsimp [subtriBotRightPos]; omega)⟩

private lemma pairsDisjoint_symm {α : Type*} {e₁ e₂ : α × α} (h : PairsDisjoint e₁ e₂) :
    PairsDisjoint e₂ e₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- List of all inversion pairs `(src, dst)` belonging to the inverted trapezoid `Z`. -/
def inversionList {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T) :
    List (TriPos n × TriPos n) :=
  (List.range (Z.right + 1 - Z.left)).attach.map fun x ↦
    Z.invPair (Z.left + x.1) (by have := List.mem_range.mp x.2; have := Z.hright; omega)

private lemma inversionList_ne_nil {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) : Z.inversionList ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [inversionList, List.length_map, List.length_attach, List.length_range,
    List.length_nil] at hlen
  have := Z.hle; omega

private lemma pairwise_inversionList {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) : Z.inversionList.Pairwise PairsDisjoint := by
  rw [inversionList, List.pairwise_map]
  refine List.nodup_range.attach.imp_of_mem fun {x y} _ _ hne ↦ ?_
  have hjx := List.mem_range.mp x.2
  have hjy := List.mem_range.mp y.2
  have hval_ne : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact Z.pairsDisjoint_invPair_of_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  · exact pairsDisjoint_symm
      (Z.pairsDisjoint_invPair_of_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))

private lemma inv_of_mem_inversionList {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) {pq : TriPos n × TriPos n} (hmem : pq ∈ Z.inversionList) :
    DirectStep pq.1 pq.2 ∧ triEval T.val pq.2 < triEval T.val pq.1 := by
  rw [inversionList, List.mem_map] at hmem
  rcases hmem with ⟨x, _, rfl⟩
  have hx := List.mem_range.mp x.2
  exact Z.invPair_directStep_and_lt (Z.left + x.1) ⟨by omega, by omega⟩

private lemma ne_of_mem_inversionList {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) : ∀ pq ∈ Z.inversionList, pq.1 ≠ pq.2 := by
  intro pq hmem heq
  have hd := (Z.inv_of_mem_inversionList hmem).1
  rw [heq] at hd
  have := horizCoord_of_directStep hd; omega

/-- Permutation of `TriPos n` performing all disjoint swaps in the inverted trapezoid `Z`. -/
def switchPerm {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T) :
    Equiv.Perm (TriPos n) :=
  applySwaps Z.inversionList

/-- Triangular array resulting from switching all inversions in `Z`. -/
def switchVal {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T)
    (i : Fin n) (j : Fin (i.1 + 1)) : ℤ :=
  triEval T.val (Z.switchPerm ⟨i, j⟩)

private lemma mem_inversionList_of_range {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : ℕ) (hj : Z.left ≤ j ∧ j ≤ Z.right) :
    Z.invPair j (hj.2.trans Z.hright) ∈ Z.inversionList := by
  rw [inversionList, List.mem_map]
  refine ⟨⟨j - Z.left, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, ?_⟩
  have hadd : Z.left + (j - Z.left) = j := by omega
  dsimp only; simp only [hadd]

private lemma switchPerm_other_row {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (p : TriPos n) (hr0 : p.1.1 ≠ Z.row) (hr1 : p.1.1 ≠ Z.row + 1) :
    Z.switchPerm p = p := by
  refine applySwaps_of_not_mem Z.inversionList p fun pq hpq ↦ ?_
  rw [inversionList, List.mem_map] at hpq; rcases hpq with ⟨x, _, rfl⟩
  dsimp only [invPair]; split_ifs
  · exact ⟨ne_of_row_ne hr1, ne_of_row_ne hr0⟩
  · exact ⟨ne_of_row_ne hr0, ne_of_row_ne hr1⟩

private lemma switchVal_upper_outside {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : Fin (Z.row + 1)) (hout : ¬ (Z.left ≤ j.1 ∧ j.1 ≤ Z.right)) :
    Z.switchVal ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j =
      T ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j := by
  let p : TriPos n := ⟨⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩, j⟩
  have hfix : Z.switchPerm p = p := by
    refine applySwaps_of_not_mem Z.inversionList p fun pq hpq ↦ ?_
    rw [inversionList, List.mem_map] at hpq; rcases hpq with ⟨x, _, rfl⟩
    have hx := List.mem_range.mp x.2
    have hjk : j.1 ≠ Z.left + x.1 := fun heq ↦ hout ⟨by omega, by omega⟩
    dsimp only [invPair]; split_ifs
    · exact ⟨ne_of_row_ne (by dsimp [p, subtriBotLeftPos]; omega), ne_of_col_ne hjk⟩
    · exact ⟨ne_of_col_ne hjk, ne_of_row_ne (by dsimp [p, subtriBotRightPos]; omega)⟩
  change triEval T.val (Z.switchPerm p) = triEval T.val p; rw [hfix]

private lemma switchVal_upper_inside {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : Fin (Z.row + 1)) (hin : Z.left ≤ j.1 ∧ j.1 ≤ Z.right) :
    Z.switchVal ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j =
      if IsUpwardSubtriangle T Z.row Z.hrow j.1 (Nat.lt_succ_iff.mp j.2) then
        T ⟨Z.row + 1, Z.hrow⟩
          ⟨j.1, Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.2))⟩
      else T ⟨Z.row + 1, Z.hrow⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
  have hjr : j.1 ≤ Z.row := Nat.lt_succ_iff.mp j.2
  have hmem := Z.mem_inversionList_of_range j.1 hin
  let p : TriPos n := subtriTopPos Z.row Z.hrow j.1 hjr
  have hp_eq : (⟨⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩, j⟩ : TriPos n) = p :=
    triPos_eq_of_coords rfl rfl
  change triEval T.val (Z.switchPerm ⟨⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩, j⟩) = _
  rw [hp_eq]; split_ifs with hU
  · have hpair : Z.invPair j.1 hjr = (subtriBotLeftPos Z.row Z.hrow j.1 hjr, p) := by
      simp only [invPair, p, hU, ↓reduceIte]
    have hsw : Z.switchPerm p = subtriBotLeftPos Z.row Z.hrow j.1 hjr := by
      have := applySwaps_snd_of_mem Z.pairwise_inversionList Z.ne_of_mem_inversionList hmem
      rwa [hpair] at this
    rw [hsw]; rfl
  · have hpair : Z.invPair j.1 hjr = (p, subtriBotRightPos Z.row Z.hrow j.1 hjr) := by
      simp only [invPair, p, hU, ↓reduceIte]
    have hsw : Z.switchPerm p = subtriBotRightPos Z.row Z.hrow j.1 hjr := by
      have := applySwaps_fst_of_mem Z.pairwise_inversionList Z.ne_of_mem_inversionList hmem
      rwa [hpair] at this
    rw [hsw]; rfl

private def IsUpAt {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T) (j : ℕ) :
    Prop :=
  ∃ hj : Z.left ≤ j ∧ j ≤ Z.right, IsUpwardSubtriangle T Z.row Z.hrow j (hj.2.trans Z.hright)

private def IsDownAt {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T) (j : ℕ) :
    Prop :=
  ∃ hj : Z.left ≤ j ∧ j ≤ Z.right, IsDownwardSubtriangle T Z.row Z.hrow j (hj.2.trans Z.hright)

private instance instDecidableIsUpAt {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : ℕ) : Decidable (Z.IsUpAt j) :=
  inferInstanceAs (Decidable (∃ _hj : Z.left ≤ j ∧ j ≤ Z.right, _))

private instance instDecidableIsDownAt {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : ℕ) : Decidable (Z.IsDownAt j) :=
  inferInstanceAs (Decidable (∃ _hj : Z.left ≤ j ∧ j ≤ Z.right, _))

private lemma switchVal_lower {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (k : Fin (Z.row + 2)) :
    Z.switchVal ⟨Z.row + 1, Z.hrow⟩ k =
      if hkU : Z.IsUpAt k.1 then
        T ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨k.1, Nat.lt_succ_of_le (hkU.1.2.trans Z.hright)⟩
      else if hkD : 1 ≤ k.1 ∧ Z.IsDownAt (k.1 - 1) then
        T ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩
          ⟨k.1 - 1, Nat.sub_lt_right_of_lt_add hkD.1 k.2⟩
      else T ⟨Z.row + 1, Z.hrow⟩ k := by
  let q : TriPos n := ⟨⟨Z.row + 1, Z.hrow⟩, k⟩
  change triEval T.val (Z.switchPerm q) = _
  split_ifs with hkU hkD
  · have ⟨hkr_in, hUk⟩ := hkU
    have hkr : k.1 ≤ Z.row := hkr_in.2.trans Z.hright
    have hmem := Z.mem_inversionList_of_range k.1 hkr_in
    have hq_eq : q = subtriBotLeftPos Z.row Z.hrow k.1 hkr := triPos_eq_of_coords rfl rfl
    have hpair : Z.invPair k.1 hkr = (q, subtriTopPos Z.row Z.hrow k.1 hkr) := by
      simp only [invPair, hUk, ↓reduceIte, hq_eq]
    have hsw : Z.switchPerm q = subtriTopPos Z.row Z.hrow k.1 hkr := by
      have := applySwaps_fst_of_mem Z.pairwise_inversionList Z.ne_of_mem_inversionList hmem
      rwa [hpair] at this
    rw [hsw]; rfl
  · have ⟨hk1, hj_range, hDk⟩ := hkD
    have hjr : k.1 - 1 ≤ Z.row := hj_range.2.trans Z.hright
    have hnotU : ¬ IsUpwardSubtriangle T Z.row Z.hrow (k.1 - 1) hjr :=
      fun hU ↦ not_upward_and_downward_subtriangle T Z.row Z.hrow (k.1 - 1) hjr ⟨hU, hDk⟩
    have hmem := Z.mem_inversionList_of_range (k.1 - 1) hj_range
    have hq_eq : q = subtriBotRightPos Z.row Z.hrow (k.1 - 1) hjr :=
      triPos_eq_of_coords rfl (by dsimp [q, subtriBotRightPos]; omega)
    have hpair : Z.invPair (k.1 - 1) hjr = (subtriTopPos Z.row Z.hrow (k.1 - 1) hjr, q) := by
      simp only [invPair, hnotU, ↓reduceIte, hq_eq]
    have hsw : Z.switchPerm q = subtriTopPos Z.row Z.hrow (k.1 - 1) hjr := by
      have := applySwaps_snd_of_mem Z.pairwise_inversionList Z.ne_of_mem_inversionList hmem
      rwa [hpair] at this
    rw [hsw]; rfl
  · have hfix : Z.switchPerm q = q := by
      refine applySwaps_of_not_mem Z.inversionList q fun pq hpq ↦ ?_
      rw [inversionList, List.mem_map] at hpq; rcases hpq with ⟨x, _, rfl⟩
      have hx := List.mem_range.mp x.2
      dsimp only [invPair]; split_ifs with hUj
      · refine ⟨fun h ↦ ?_, ne_of_row_ne (by dsimp [q, subtriTopPos]; omega)⟩
        have hkj : k.1 = Z.left + x.1 := congrArg (fun p : TriPos n ↦ p.2.1) h
        exact hkU ⟨⟨by omega, by omega⟩, by simpa [hkj] using hUj⟩
      · have hDj := (Z.inverted (Z.left + x.1) ⟨by omega, by omega⟩).resolve_left hUj
        refine ⟨ne_of_row_ne (by dsimp [q, subtriTopPos]; omega), fun h ↦ ?_⟩
        have hkj : k.1 = Z.left + x.1 + 1 := congrArg (fun p : TriPos n ↦ p.2.1) h
        have hsub : k.1 - 1 = Z.left + x.1 := by omega
        exact hkD ⟨by omega, ⟨by omega, by omega⟩, by simpa [hsub] using hDj⟩
    rw [hfix]; rfl

private lemma switchVal_upper_row_strict {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (j : Fin Z.row) :
    Z.switchVal ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j.castSucc <
      Z.switchVal ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j.succ := by
  have hj_lt : j.1 < Z.row := j.2
  have hu_strict : ∀ {a b : ℕ} (ha : a < Z.row + 1) (hb : a < b) (hbb : b < Z.row + 1),
      T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨a, ha⟩ <
        T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨b, hbb⟩ :=
    fun ha hab hbb ↦ T.strictMono_row ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ (Fin.mk_lt_mk.mpr hab)
  have hd_strict : ∀ {a b : ℕ} (ha : a < Z.row + 2) (hb : a < b) (hbb : b < Z.row + 2),
      T.val ⟨Z.row + 1, Z.hrow⟩ ⟨a, ha⟩ < T.val ⟨Z.row + 1, Z.hrow⟩ ⟨b, hbb⟩ :=
    fun ha hab hbb ↦ T.strictMono_row ⟨Z.row + 1, Z.hrow⟩ (Fin.mk_lt_mk.mpr hab)
  by_cases hj1_in : Z.left ≤ j.1 ∧ j.1 ≤ Z.right
  · rw [Z.switchVal_upper_inside j.castSucc hj1_in]
    by_cases hj2_in : Z.left ≤ j.1 + 1 ∧ j.1 + 1 ≤ Z.right
    · rw [Z.switchVal_upper_inside j.succ hj2_in]; simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with hU1 hU2 hU2
      · exact hd_strict _ (by omega) _
      · exact hd_strict _ (by omega) _
      · exact absurd ⟨(Z.inverted j.1 hj1_in).resolve_left hU1, hU2⟩
          (not_downward_then_upward T Z.row Z.hrow j.1 hj_lt)
      · exact hd_strict _ (by omega) _
    · rw [Z.switchVal_upper_outside j.succ hj2_in]; simp only [Fin.val_castSucc]
      have hj_eq : j.1 = Z.right := by omega
      have hnot_next : ¬ IsInvertedSubtriangle T Z.row Z.hrow (j.1 + 1) hj_lt := by
        simpa [hj_eq] using Z.max_right (hj_eq ▸ hj_lt)
      obtain ⟨hL, _⟩ := bounds_of_not_isInvertedSubtriangle T hnot_next
      dsimp only [triEval, subtriBotLeftPos, subtriTopPos] at hL
      split_ifs with hU1
      · have hd12 := hd_strict (a := j.1) (b := j.1 + 1)
          (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le (by omega))
        change T.val ⟨Z.row + 1, Z.hrow⟩ ⟨j.1, _⟩ <
          T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨j.1 + 1, _⟩; omega
      · have hD1 := (Z.inverted j.1 hj1_in).resolve_left hU1
        dsimp only [IsDownwardSubtriangle, triEval, subtriBotRightPos, subtriTopPos] at hD1
        have hu12 := hu_strict (a := j.1) (b := j.1 + 1)
          (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le (by omega))
        change T.val ⟨Z.row + 1, Z.hrow⟩ ⟨j.1 + 1, _⟩ <
          T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨j.1 + 1, _⟩; omega
  · rw [Z.switchVal_upper_outside j.castSucc hj1_in]
    by_cases hj2_in : Z.left ≤ j.1 + 1 ∧ j.1 + 1 ≤ Z.right
    · rw [Z.switchVal_upper_inside j.succ hj2_in]; simp only [Fin.val_succ]
      have hnot_prev : ¬ IsInvertedSubtriangle T Z.row Z.hrow j.1 (by omega) := by
        have hsub : Z.left - 1 = j.1 := by omega
        simpa [hsub] using Z.max_left (by omega)
      obtain ⟨_, hR⟩ := bounds_of_not_isInvertedSubtriangle T hnot_prev
      dsimp only [triEval, subtriTopPos, subtriBotRightPos] at hR
      split_ifs with hU2
      · dsimp only [IsUpwardSubtriangle, triEval, subtriTopPos, subtriBotLeftPos] at hU2
        have hu12 := hu_strict (a := j.1) (b := j.1 + 1)
          (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le (by omega))
        change T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨j.1, _⟩ <
          T.val ⟨Z.row + 1, Z.hrow⟩ ⟨j.1 + 1, _⟩; omega
      · have hd12 := hd_strict (a := j.1 + 1) (b := j.1 + 2)
          (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le (by omega))
        change T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨j.1, _⟩ <
          T.val ⟨Z.row + 1, Z.hrow⟩ ⟨j.1 + 2, _⟩; omega
    · rw [Z.switchVal_upper_outside j.succ hj2_in]
      exact T.row_strict ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j

private lemma switchVal_lower_row_strict {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (k : Fin (Z.row + 1)) :
    Z.switchVal ⟨Z.row + 1, Z.hrow⟩ k.castSucc <
      Z.switchVal ⟨Z.row + 1, Z.hrow⟩ k.succ := by
  have hk_le : k.1 ≤ Z.row := Nat.lt_succ_iff.mp k.2
  have hu_strict : ∀ {a b : ℕ} (ha : a < Z.row + 1) (hb : a < b) (hbb : b < Z.row + 1),
      T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨a, ha⟩ <
        T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨b, hbb⟩ :=
    fun ha hab hbb ↦ T.strictMono_row ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ (Fin.mk_lt_mk.mpr hab)
  have hd_strict : ∀ {a b : ℕ} (ha : a < Z.row + 2) (hb : a < b) (hbb : b < Z.row + 2),
      T.val ⟨Z.row + 1, Z.hrow⟩ ⟨a, ha⟩ < T.val ⟨Z.row + 1, Z.hrow⟩ ⟨b, hbb⟩ :=
    fun ha hab hbb ↦ T.strictMono_row ⟨Z.row + 1, Z.hrow⟩ (Fin.mk_lt_mk.mpr hab)
  rw [Z.switchVal_lower k.castSucc, Z.switchVal_lower k.succ]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  split_ifs with hA1 hB1 hB2 hA2 hB1 hB2 hB1 hB2
  · exact hu_strict _ (by omega) _
  · exact absurd ⟨hA1.2, hB2.2.2⟩
      (not_upward_and_downward_subtriangle T Z.row Z.hrow k.1 hk_le)
  · have hU := hA1.2
    dsimp only [IsUpwardSubtriangle, triEval, subtriTopPos, subtriBotLeftPos] at hU
    have hd := hd_strict (a := k.1) (b := k.1 + 1)
      (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le (by omega))
    change T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨k.1, _⟩ <
      T.val ⟨Z.row + 1, Z.hrow⟩ ⟨k.1 + 1, _⟩; omega
  · rcases k with ⟨_ | m, hk⟩
    · exfalso; have := hA2.1; dsimp at this; omega
    · have hm_in : Z.left ≤ m + 1 ∧ m + 1 ≤ Z.right :=
        ⟨by have := hA2.2.1; dsimp at this ⊢; omega, by have := hB1.1; dsimp at this ⊢; omega⟩
      rcases Z.inverted (m + 1) hm_in with hUk | hDk
      · exact absurd ⟨hA2.2.2, hUk⟩
          (not_downward_then_upward T Z.row Z.hrow m (Nat.lt_succ_iff.mp hk))
      · exact absurd ⟨hDk, hB1.2⟩
          (not_downward_then_upward T Z.row Z.hrow (m + 1) (hB1.1.2.trans Z.hright))
  · exact hu_strict _ (by omega) _
  · rcases k with ⟨_ | m, hk⟩
    · exfalso; have := hA2.1; dsimp at this; omega
    · have hm_le : m + 1 ≤ Z.row := Nat.lt_succ_iff.mp hk
      have hk_not_in : ¬ (Z.left ≤ m + 1 ∧ m + 1 ≤ Z.right) := fun hkin ↦ by
        rcases Z.inverted (m + 1) hkin with hUk | hDk
        · exact not_downward_then_upward T Z.row Z.hrow m hm_le ⟨hA2.2.2, hUk⟩
        · exact hB2 ⟨by dsimp; omega, hkin, hDk⟩
      have hk_eq : m + 1 = Z.right + 1 := by have := hA2.2.1; dsimp at this; omega
      have hnot_inv : ¬ IsInvertedSubtriangle T Z.row Z.hrow (m + 1) hm_le := by
        simpa [hk_eq] using Z.max_right (by omega)
      obtain ⟨_, hR⟩ := bounds_of_not_isInvertedSubtriangle T hnot_inv
      dsimp only [triEval, subtriTopPos, subtriBotRightPos] at hR
      have hu := hu_strict (a := m) (b := m + 1)
        (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le hm_le)
      change T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨m, _⟩ <
        T.val ⟨Z.row + 1, Z.hrow⟩ ⟨m + 1 + 1, _⟩; omega
  · have hk_not_in : ¬ (Z.left ≤ k.1 ∧ k.1 ≤ Z.right) := fun hkin ↦ by
      rcases Z.inverted k.1 hkin with hUk | hDk
      · exact hA1 ⟨hkin, hUk⟩
      · exact not_downward_then_upward T Z.row Z.hrow k.1 (hB1.1.2.trans Z.hright) ⟨hDk, hB1.2⟩
    have h1 := hB1.1
    have hnot_inv : ¬ IsInvertedSubtriangle T Z.row Z.hrow k.1 hk_le := by
      have hsub : Z.left - 1 = k.1 := by omega
      simpa [hsub] using Z.max_left (by omega)
    obtain ⟨hL, _⟩ := bounds_of_not_isInvertedSubtriangle T hnot_inv
    dsimp only [triEval, subtriBotLeftPos, subtriTopPos] at hL
    have hu := hu_strict (a := k.1) (b := k.1 + 1)
      (Nat.lt_succ_of_le hk_le) (by omega) (Nat.lt_succ_of_le (h1.2.trans Z.hright))
    change T.val ⟨Z.row + 1, Z.hrow⟩ ⟨k.1, _⟩ <
      T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨k.1 + 1, _⟩; omega
  · have hD := hB2.2.2
    dsimp only [IsDownwardSubtriangle, triEval, subtriBotRightPos, subtriTopPos] at hD
    have hd := hd_strict (a := k.1) (b := k.1 + 1)
      (Nat.lt_succ_of_le (by omega)) (by omega) (Nat.lt_succ_of_le (by omega))
    change T.val ⟨Z.row + 1, Z.hrow⟩ ⟨k.1, _⟩ <
      T.val ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ ⟨k.1, _⟩; omega
  · exact T.row_strict ⟨Z.row + 1, Z.hrow⟩ k

/-- Switching an `InvertedTrapezoid` `Z` of `T` yields another valid `RowIncreasingTriangle n`. -/
def switch {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T) :
    RowIncreasingTriangle n where
  val := Z.switchVal
  entry_bounds' i j := T.entry_bounds (Z.switchPerm ⟨i, j⟩).1 (Z.switchPerm ⟨i, j⟩).2
  row_strict' i j := by
    by_cases hr0 : i.1 = Z.row
    · have hi_eq : i = ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ := Fin.ext hr0
      subst hi_eq; exact Z.switchVal_upper_row_strict j
    · by_cases hr1 : i.1 = Z.row + 1
      · have hi_eq : i = ⟨Z.row + 1, Z.hrow⟩ := Fin.ext hr1
        subst hi_eq; exact Z.switchVal_lower_row_strict j
      · change triEval T.val (Z.switchPerm ⟨i, j.castSucc⟩) <
          triEval T.val (Z.switchPerm ⟨i, j.succ⟩)
        rw [Z.switchPerm_other_row ⟨i, j.castSucc⟩ hr0 hr1,
          Z.switchPerm_other_row ⟨i, j.succ⟩ hr0 hr1]
        exact T.row_strict i j

/-- Switching an inverted trapezoid preserves the multiplicity of every entry. -/
theorem entryCount_switch {n : ℕ} {T : RowIncreasingTriangle n} (Z : InvertedTrapezoid T) :
    Z.switch.entryCount = T.entryCount := by
  ext c; rw [RowIncreasingTriangle.entryCount_def, RowIncreasingTriangle.entryCount_def]
  exact triangleEntryCount_perm T.val Z.switch.val Z.switchPerm (fun _ ↦ rfl) ((c : ℤ) + 1)

/-- Switching an inverted trapezoid strictly decreases `inversionPairCount`. -/
theorem inversionPairCount_switch_lt {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) :
    inversionPairCount Z.switch.val < inversionPairCount T.val := by
  rw [inversionPairCount_eq_pairCountOnPos, inversionPairCount_eq_pairCountOnPos]
  exact pairCountOnPos_comp_applySwaps_lt (triEval T.val) Z.inversionList
    Z.inversionList_ne_nil Z.pairwise_inversionList (fun _ h ↦ Z.inv_of_mem_inversionList h)

/-- When all inversions in `Z` are downward, `Z.switch i j` evaluates explicitly on all rows. -/
theorem switch_apply_of_all_downward {n : ℕ} {T : RowIncreasingTriangle n}
    (Z : InvertedTrapezoid T) (hdown : ∀ j : ℕ, Z.left ≤ j → j ≤ Z.right →
      ∀ hj : j ≤ Z.row, ¬ IsUpwardSubtriangle T Z.row Z.hrow j hj)
    (i : Fin n) (j : Fin (i.1 + 1)) :
    Z.switch i j =
      if hi0 : i.1 = Z.row ∧ Z.left ≤ j.1 ∧ j.1 ≤ Z.right then
        T ⟨Z.row + 1, Z.hrow⟩
          ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (hi0.2.2.trans Z.hright))⟩
      else if hi1 : i.1 = Z.row + 1 ∧ 1 ≤ j.1 ∧ Z.left ≤ j.1 - 1 ∧ j.1 - 1 ≤ Z.right then
        T ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩
          ⟨j.1 - 1, Nat.lt_succ_of_le (hi1.2.2.2.trans Z.hright)⟩
      else T i j := by
  split_ifs with hi0 hi1
  · have hi : i = ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ := Fin.ext hi0.1; subst hi
    change Z.switchVal ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ j = _
    rw [Z.switchVal_upper_inside j hi0.2]; split_ifs with hU
    · exact absurd hU (hdown j.1 hi0.2.1 hi0.2.2 _)
    · rfl
  · have hi : i = ⟨Z.row + 1, Z.hrow⟩ := Fin.ext hi1.1; subst hi
    change Z.switchVal ⟨Z.row + 1, Z.hrow⟩ j = _
    rw [Z.switchVal_lower]; split_ifs with hU hD
    · exact absurd hU.2 (hdown j.1 hU.1.1 hU.1.2 _)
    · rfl
    · exact absurd ⟨hi1.2.1, hi1.2.2, (Z.inverted _ hi1.2.2).resolve_left
        (hdown _ hi1.2.2.1 hi1.2.2.2 _)⟩ hD
  · by_cases hr0 : i.1 = Z.row
    · have hi : i = ⟨Z.row, Nat.lt_of_succ_lt Z.hrow⟩ := Fin.ext hr0; subst hi
      exact Z.switchVal_upper_outside j (fun h ↦ hi0 ⟨rfl, h⟩)
    · by_cases hr1 : i.1 = Z.row + 1
      · have hi : i = ⟨Z.row + 1, Z.hrow⟩ := Fin.ext hr1; subst hi
        change Z.switchVal ⟨Z.row + 1, Z.hrow⟩ j = _
        rw [Z.switchVal_lower]; split_ifs with hU hD
        · exact absurd hU.2 (hdown j.1 hU.1.1 hU.1.2 _)
        · exact absurd ⟨hD.1, hD.2.1⟩ (fun h ↦ hi1 ⟨rfl, h⟩)
        · rfl
      · exact congrArg (triEval T.val) (Z.switchPerm_other_row ⟨i, j⟩ hr0 hr1)

end InvertedTrapezoid

/-- Every row-increasing triangle `T` of order `n` transforms (by repeated inverted-trapezoid
switches) into a monotone triangle `M` of order `n` with standard bottom row `(1, 2, ..., n)` and
identical entry-occurrence counts. -/
theorem exists_monotoneTriangle_same_entryCount {n : ℕ} (T : RowIncreasingTriangle n) :
    ∃ M : MonotoneTriangle n,
      (∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) ∧ monotoneEntryCount M = T.entryCount := by
  suffices h : ∀ k : ℕ, ∀ T' : RowIncreasingTriangle n, inversionPairCount T'.val ≤ k →
      ∃ M : MonotoneTriangle n,
        (∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) ∧ monotoneEntryCount M = T'.entryCount from
    h (inversionPairCount T.val) T le_rfl
  intro k; induction k with
  | zero =>
    intro T' hk
    have hno : ¬ ∃ p q : TriPos n, IsInversion T'.val p q := by
      rw [exists_inversion_iff_inversionPairCount_pos]; omega
    exact ⟨T'.toMonotoneTriangleOfNoInversion hno,
      T'.bottomRow_toMonotoneTriangleOfNoInversion hno,
      T'.entryCount_toMonotoneTriangleOfNoInversion hno⟩
  | succ k ih =>
    intro T' hk
    by_cases hinv : ∃ p q : TriPos n, IsInversion T'.val p q
    · obtain ⟨Z⟩ := exists_invertedTrapezoid_of_inversion T' hinv
      have hlt := Z.inversionPairCount_switch_lt
      obtain ⟨M, hbot, hcnt⟩ := ih Z.switch (by omega)
      exact ⟨M, hbot, hcnt.trans Z.entryCount_switch⟩
    · exact ⟨T'.toMonotoneTriangleOfNoInversion hinv,
        T'.bottomRow_toMonotoneTriangleOfNoInversion hinv,
        T'.entryCount_toMonotoneTriangleOfNoInversion hinv⟩

/-- Formulation of `exists_monotoneTriangle_same_entryCount` using
`MonotoneTriangleHasEntriesInOneToN`. -/
theorem exists_monotoneTriangle_hasEntriesInOneToN_same_entryCount {n : ℕ}
    (T : RowIncreasingTriangle n) :
    ∃ M : MonotoneTriangle n,
      MonotoneTriangleHasEntriesInOneToN M ∧ monotoneEntryCount M = T.entryCount := by
  obtain ⟨M, hbot, hcnt⟩ := exists_monotoneTriangle_same_entryCount T
  exact ⟨M, (monotoneTriangleHasEntriesInOneToN_iff_bottomRow_std M).mpr hbot, hcnt⟩

/-! ### 5. Characterization of ASM Weighted Projections and Monotone Triangle Counts -/

/-- Resolution of Brualdi and Dahl's conjecture: every vector of positive integers
`v : Fin n → ℤ` majorized by `(n, n - 1, ..., 2, 1)` is the weighted projection of an `n × n`
alternating sign matrix. -/
theorem exists_asm_weightedProjection_of_majorizedBy {n : ℕ} (v : Fin n → ℤ)
    (hv : ∀ j : Fin n, 0 < v j)
    (hmaj : TauCeti.MajorizedBy (fun j ↦ (v j : ℝ)) (staircaseVec ℝ n)) :
    ∃ A : AlternatingSignMatrix n, asmWeightedProjection A = v := by
  obtain ⟨T, hT⟩ := exists_rowIncreasingTriangle_of_majorizedBy v hv hmaj
  obtain ⟨M, hbot, hM⟩ := exists_monotoneTriangle_same_entryCount T
  refine ⟨M.toAlternatingSignMatrix hbot, ?_⟩
  ext j; rw [asmWeightedProjection_toAlternatingSignMatrix M hbot j, congrFun hM j, hT j]

/-- A vector of positive integers `v : Fin n → ℤ` is the weighted projection `v(A) = z_n^T A` of
an `n × n` alternating sign matrix `A` if and only if `v ⪯ (n, n - 1, ..., 2, 1)`. -/
theorem exists_asm_weightedProjection_iff {n : ℕ} (v : Fin n → ℤ)
    (hv : ∀ j : Fin n, 0 < v j) :
    (∃ A : AlternatingSignMatrix n, asmWeightedProjection A = v) ↔
      TauCeti.MajorizedBy (fun j ↦ (v j : ℝ)) (staircaseVec ℝ n) := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, exists_asm_weightedProjection_of_majorizedBy v hv⟩
  subst hA
  have hreal := (Matrix.natMajorizedBy_iff_real_majorizedBy _ _).mp
    (asmWeightedProjection_natMajorizedBy A)
  have hcast : (fun j : Fin n ↦ (((asmNatPartialSumMatrix A).colSum j : ℕ) : ℝ)) =
      fun j : Fin n ↦ (asmWeightedProjection A j : ℝ) := by
    ext j; exact_mod_cast colSum_asmNatPartialSumMatrix A j
  rw [hcast] at hreal; simpa [staircaseVec_def, staircaseNat_def] using hreal

/-- Natural-number formulation of the ASM weighted-projection characterization: for any
`v : Fin n → ℕ`, there exists an `n × n` alternating sign matrix `A` with
`asmWeightedProjection A j = v j` for all `j` if and only if
`Matrix.NatMajorizedBy v (staircaseNat n)`. -/
theorem exists_asm_weightedProjection_nat_iff {n : ℕ} (v : Fin n → ℕ) :
    (∃ A : AlternatingSignMatrix n, ∀ j : Fin n, asmWeightedProjection A j = (v j : ℤ)) ↔
      Matrix.NatMajorizedBy v (staircaseNat n) := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun hmaj ↦ ?_⟩
  · have hcol : (asmNatPartialSumMatrix A).colSum = v := by
      ext j; have hc := colSum_asmNatPartialSumMatrix A j; rw [hA j] at hc; exact_mod_cast hc
    simpa [hcol] using asmWeightedProjection_natMajorizedBy A
  · obtain ⟨T, hT⟩ := exists_rowIncreasingTriangle_of_natMajorizedBy hmaj
    obtain ⟨M, hbot, hM⟩ := exists_monotoneTriangle_same_entryCount T
    refine ⟨M.toAlternatingSignMatrix hbot, fun j ↦ ?_⟩
    rw [asmWeightedProjection_toAlternatingSignMatrix M hbot j, congrFun hM j, congrFun hT j]

/-- Unconditional integer formulation: for any `v : Fin n → ℤ`, `v` is the weighted projection of
an `n × n` alternating sign matrix if and only if `v ⪯ (n, n - 1, ..., 2, 1)`. -/
theorem exists_asm_weightedProjection_iff_majorizedBy {n : ℕ} (v : Fin n → ℤ) :
    (∃ A : AlternatingSignMatrix n, asmWeightedProjection A = v) ↔
      TauCeti.MajorizedBy (fun j ↦ (v j : ℝ)) (staircaseVec ℝ n) := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun hmaj ↦ ?_⟩
  · refine (exists_asm_weightedProjection_iff v (fun j ↦ ?_)).mp ⟨A, hA⟩
    rw [← hA]; have := (one_le_and_le_asmWeightedProjection A j).1; omega
  · refine exists_asm_weightedProjection_of_majorizedBy v (fun j ↦ ?_) hmaj
    have := (one_le_and_le_of_int_majorizedBy_staircaseVec hmaj j).1; omega

/-- Natural-number formulation of the monotone-triangle entry-count characterization: there exists
a monotone triangle of order `n` (with entries in `{1, ..., n}`) in which `1, ..., n` occur
`v_1, ..., v_n` times if and only if `Matrix.NatMajorizedBy v (staircaseNat n)`. -/
theorem exists_monotoneTriangle_entryCount_nat_iff {n : ℕ} (v : Fin n → ℕ) :
    (∃ M : MonotoneTriangle n,
      MonotoneTriangleHasEntriesInOneToN M ∧ monotoneEntryCount M = v) ↔
      Matrix.NatMajorizedBy v (staircaseNat n) := by
  rw [← exists_asm_weightedProjection_nat_iff v]
  refine ⟨fun ⟨M, hent, hcnt⟩ ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · have hbot := (monotoneTriangleHasEntriesInOneToN_iff_bottomRow_std M).mp hent
    refine ⟨M.toAlternatingSignMatrix hbot, fun j ↦ ?_⟩
    rw [asmWeightedProjection_toAlternatingSignMatrix M hbot j, congrFun hcnt j]
  · refine ⟨A.toMonotoneTriangle,
      (monotoneTriangleHasEntriesInOneToN_iff_bottomRow_std _).mpr A.bottomRow_toMonotoneTriangle,
      by ext j; have hj := asmWeightedProjection_eq_monotoneEntryCount A j
         rw [hA j] at hj; exact_mod_cast hj.symm⟩

/-- Integer formulation of the monotone-triangle entry-count characterization: there exists a
monotone triangle of order `n` (with entries in `{1, ..., n}`) in which `1, ..., n` occur
`v_1, ..., v_n` times if and only if `(v_1, ..., v_n) ⪯ (n, n - 1, ..., 2, 1)`. -/
theorem exists_monotoneTriangle_entryCount_iff {n : ℕ} (v : Fin n → ℤ) :
    (∃ M : MonotoneTriangle n,
      MonotoneTriangleHasEntriesInOneToN M ∧
        ∀ j : Fin n, (monotoneEntryCount M j : ℤ) = v j) ↔
      TauCeti.MajorizedBy (fun j ↦ (v j : ℝ)) (staircaseVec ℝ n) := by
  rw [← exists_asm_weightedProjection_iff_majorizedBy v]
  refine ⟨fun ⟨M, hent, hcnt⟩ ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · have hbot := (monotoneTriangleHasEntriesInOneToN_iff_bottomRow_std M).mp hent
    refine ⟨M.toAlternatingSignMatrix hbot, ?_⟩
    ext j; rw [asmWeightedProjection_toAlternatingSignMatrix M hbot j, hcnt j]
  · refine ⟨A.toMonotoneTriangle,
      (monotoneTriangleHasEntriesInOneToN_iff_bottomRow_std _).mpr A.bottomRow_toMonotoneTriangle,
      fun j ↦ by rw [← asmWeightedProjection_eq_monotoneEntryCount A j, hA]⟩

/-! ### 6. Concrete Worked Example and Proof-Step Counterexample -/

/-- Explicit `4 × 4` alternating sign matrix with weighted projection `(3, 3, 3, 1)`. -/
def exampleASM4 : AlternatingSignMatrix 4 where
  toMatrix := !![0, 1, 0, 0; 1, -1, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  isAlternatingSign' := by decide

/-- Verification of the weighted projection `v(A) = (3, 3, 3, 1)`, partial sum matrix `p(A)`, and
monotone-triangle entry counts on `exampleASM4`. -/
theorem exampleASM4_weightedProjection :
    asmWeightedProjection exampleASM4 = ![3, 3, 3, 1] ∧
      partialSumMatrix exampleASM4.toMatrix = !![0, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 0; 1, 1, 1, 1] ∧
      monotoneEntryCount exampleASM4.toMonotoneTriangle = ![3, 3, 3, 1] := by
  have hw : asmWeightedProjection exampleASM4 = ![3, 3, 3, 1] := by
    ext j; rw [asmWeightedProjection_apply, Fin.sum_univ_four]; fin_cases j <;> simp [exampleASM4]
  refine ⟨hw, by
    ext i j; rw [partialSumMatrix_apply, Finset.sum_filter, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [exampleASM4], by
    ext j; have hm := asmWeightedProjection_eq_monotoneEntryCount exampleASM4 j
    rw [hw] at hm; fin_cases j <;> simp at hm ⊢ <;> omega⟩

private def counterexampleVal5 (i : Fin 5) (j : Fin (i.1 + 1)) : ℤ :=
  if i.1 = 0 then 1 else if i.1 = 1 then (if j.1 = 0 then 4 else 5)
  else if j.1 = i.1 then 5 else (j.1 : ℤ) + 1

private def counterexampleTriangle5 : RowIncreasingTriangle 5 where
  val := counterexampleVal5
  entry_bounds' i j := by fin_cases i <;> fin_cases j <;> simp [counterexampleVal5]
  row_strict' i j := by fin_cases i <;> fin_cases j <;> simp [counterexampleVal5]

private def counterexampleTrapezoid5 : InvertedTrapezoid counterexampleTriangle5 :=
  ⟨1, by omega, 0, 0, by omega, by omega,
   fun j _ ↦ by
     obtain rfl : j = 0 := by omega
     right; simp [counterexampleTriangle5, counterexampleVal5],
   fun h ↦ absurd h (by omega),
   fun _ ↦ by simp [IsInvertedSubtriangle, counterexampleTriangle5, counterexampleVal5]⟩

/-- Counterexample to the intermediate proof step claiming that switching an inverted trapezoid
always strictly decreases `f(T) = beforeLessCount T`: on an explicit order-`5` row-increasing
triangle `T`, switching an inverted trapezoid `Z` increases `beforeLessCount` from `1` to at least
`2`, whereas `inversionPairCount` strictly decreases. -/
theorem exists_invertedTrapezoid_switch_not_lt_f :
    ∃ (T : RowIncreasingTriangle 5) (Z : InvertedTrapezoid T),
      beforeLessCount T.val = 1 ∧ 2 ≤ beforeLessCount Z.switch.val ∧
      ¬ beforeLessCount Z.switch.val < beforeLessCount T.val ∧
      inversionPairCount Z.switch.val < inversionPairCount T.val := by
  let p₀ : TriPos 5 := mkTriPos 1 0 (by omega) (by omega)
  have hT1 : beforeLessCount counterexampleTriangle5.val = 1 := by
    have hset : (Finset.univ.filter fun p : TriPos 5 ↦ ∃ q : TriPos 5, OccursBefore p q ∧
        triEval counterexampleTriangle5.val q < triEval counterexampleTriangle5.val p) = {p₀} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨q, hob, hlt⟩ ↦ ?_, fun hp ↦ hp ▸ ⟨mkTriPos 0 0 (by omega) (by omega),
        Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩),
        by simp [counterexampleTriangle5, counterexampleVal5, p₀, mkTriPos]⟩⟩
      obtain ⟨hne, hc, hdiff⟩ := (occursBefore_iff_coords p q).mp hob
      have hp1 := p.1.2; have hp2 := p.2.2; have hq1 := q.1.2; have hq2 := q.2.2
      dsimp only [counterexampleTriangle5, triEval, counterexampleVal5] at hlt
      have hp_coords : p.1.1 = 1 ∧ p.2.1 = 0 := by split_ifs at hlt <;> omega
      exact triPos_eq_of_coords hp_coords.1 hp_coords.2
    rw [beforeLessCount, hset, Finset.card_singleton]
  let p₁ : TriPos 5 := mkTriPos 1 0 (by omega) (by omega)
  let p₂ : TriPos 5 := mkTriPos 2 1 (by omega) (by omega)
  have hdown : ∀ j : ℕ, counterexampleTrapezoid5.left ≤ j → j ≤ counterexampleTrapezoid5.right →
      ∀ hj : j ≤ counterexampleTrapezoid5.row, ¬ IsUpwardSubtriangle counterexampleTriangle5
        counterexampleTrapezoid5.row counterexampleTrapezoid5.hrow j hj := fun j _ hj1 _ ↦ by
    have hr : counterexampleTrapezoid5.right = 0 := rfl; obtain rfl : j = 0 := by omega
    simp [counterexampleTriangle5, counterexampleVal5, counterexampleTrapezoid5]
  have hsw := counterexampleTrapezoid5.switch_apply_of_all_downward hdown
  have hsub : ({p₁, p₂} : Finset (TriPos 5)) ⊆ Finset.univ.filter (fun p : TriPos 5 ↦
      ∃ q : TriPos 5, OccursBefore p q ∧ triEval counterexampleTrapezoid5.switch.val q <
        triEval counterexampleTrapezoid5.switch.val p) := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl
    · refine ⟨mkTriPos 0 0 (by omega) (by omega), Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩), ?_⟩
      dsimp only [triEval]; rw [hsw, hsw]
      simp [p₁, mkTriPos, counterexampleTrapezoid5, counterexampleTriangle5, counterexampleVal5]
    · refine ⟨mkTriPos 3 2 (by omega) (by omega), Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩), ?_⟩
      dsimp only [triEval]; rw [hsw, hsw]
      simp [p₂, mkTriPos, counterexampleTrapezoid5, counterexampleTriangle5, counterexampleVal5]
  have hZ2 : 2 ≤ beforeLessCount counterexampleTrapezoid5.switch.val :=
    (Finset.card_pair (ne_of_row_ne (by simp [p₁, p₂, mkTriPos]))).symm.trans_le
      (Finset.card_le_card hsub)
  exact ⟨counterexampleTriangle5, counterexampleTrapezoid5, hT1, hZ2, by omega,
    counterexampleTrapezoid5.inversionPairCount_switch_lt⟩

end Papers.arxiv_2212_11676
