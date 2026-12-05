module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fumio Hazama, "Construction of smooth rhythms
through a monotone invariant measure", arXiv:2209.02868 (v1), https://arxiv.org/abs/2209.02868v1.
Original paper copyright (c) 2022 Fumio Hazama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import Papers.arxiv_2209_02868.MonotoneMeasure
public import Papers.arxiv_2209_02868.Reformation
public import Papers.arxiv_2209_02868.RhythmQuotient

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Monotone Invariant Measure on Marked Rhythms

This module formalizes Section 3 ("Monotone invariant measure $\mu_{m\mathbf{R}}$ on
$m\mathbf{Ref}_N^n$") of Fumio Hazama, *Construction of smooth rhythms through a monotone invariant
measure* (`arXiv:2209.02868v1`):

1. **Automorphism bridge**: the marked translation permutation
   `Papers.arxiv_2209_02868.markedTranslate` is an automorphism of
   `(MarkedRhythm N n, reformationMap hn)`
   (`Papers.arxiv_2209_02868.isAutomorphism_reformationMap`).
2. **Product measures on rhythms and marked rhythms**: the integer- and real-valued product
   measures $\mu_{\mathbf{R}}$ (`Papers.arxiv_2209_02868.rhythmMeasureInt`,
   `Papers.arxiv_2209_02868.rhythmMeasure`) and $\mu_{m\mathbf{R}}$
   (`Papers.arxiv_2209_02868.markedRhythmMeasureInt`,
   `Papers.arxiv_2209_02868.markedRhythmMeasure`), translation invariance under $tr$ and $mtr$,
   and the invariant-measure theorem
   (`Papers.arxiv_2209_02868.isInvariantMeasure_markedRhythmMeasure`).
3. **Descent to difference spaces and quotient bridges**: the integer- and real-valued measures
   $\mu_{\mathbf{D}}$ (`Papers.arxiv_2209_02868.diffMeasureInt`,
   `Papers.arxiv_2209_02868.diffMeasure`) and $\mu_{m\mathbf{D}}$
   (`Papers.arxiv_2209_02868.markedDiffMeasureInt`,
   `Papers.arxiv_2209_02868.markedDiffMeasure`), compatibility diagrams with $d$ and $\Delta$,
   explicit identification with the orbit-quotient system and quotient measure
   (`Papers.arxiv_2209_02868.markedQuotientEquivDiff_quotientSystemMap`,
   `Papers.arxiv_2209_02868.quotientMeasure_markedRhythmMeasure_eq`), and the periodicity
   equivalence (`Papers.arxiv_2209_02868.mem_periodicPts_reformationMap_iff`).
4. **Monotonicity and invariance characterization**: the floor-ceiling product bound
   (`Papers.arxiv_2209_02868.mul_le_floor_half_mul_ceil_half`,
   `Papers.arxiv_2209_02868.mul_eq_floor_half_mul_ceil_half_iff`), monotonicity of
   $\mu_{m\mathbf{D}}$ and $\mu_{m\mathbf{R}}$ under `Papers.arxiv_2209_02868.deformationMap` and
   `Papers.arxiv_2209_02868.reformationMap`, the characterization of
   $(\mu_{m\mathbf{D}}, Def)$-invariant points
   (`Papers.arxiv_2209_02868.markedDiffMeasureInt_deformationMap_eq_iff`,
   `Papers.arxiv_2209_02868.isMeasureInvariantPt_markedDiffMeasure_iff`), and the combined
   monotone invariant measure results
   (`Papers.arxiv_2209_02868.isMonotoneMeasure_markedRhythmMeasure`,
   `Papers.arxiv_2209_02868.monotone_and_invariant_markedRhythmMeasure`,
   `Papers.arxiv_2209_02868.isMonotoneMeasure_markedDiffMeasure`).

## Main declarations

- `Papers.arxiv_2209_02868.isAutomorphism_reformationMap`:
  `Papers.arxiv_2209_02868.markedTranslate` is an automorphism of
  `Papers.arxiv_2209_02868.reformationMap`.
- `Papers.arxiv_2209_02868.rhythmMeasureInt`, `Papers.arxiv_2209_02868.rhythmMeasure`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure`,
  `Papers.arxiv_2209_02868.isInvariantMeasure_markedRhythmMeasure`: $\mu_{\mathbf{R}}$,
  $\mu_{m\mathbf{R}}$, and translation invariance.
- `Papers.arxiv_2209_02868.diffMeasureInt`, `Papers.arxiv_2209_02868.diffMeasure`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt`, `Papers.arxiv_2209_02868.markedDiffMeasure`,
  `Papers.arxiv_2209_02868.markedQuotientEquivDiff_quotientSystemMap`,
  `Papers.arxiv_2209_02868.quotientMeasure_markedRhythmMeasure_eq`,
  `Papers.arxiv_2209_02868.mem_periodicPts_reformationMap_iff`: $\mu_{\mathbf{D}}$,
  $\mu_{m\mathbf{D}}$, quotient bridges, and periodicity equivalence between $Ref$ and $Def$.
- `Papers.arxiv_2209_02868.mul_le_floor_half_mul_ceil_half`,
  `Papers.arxiv_2209_02868.mul_eq_floor_half_mul_ceil_half_iff`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_le_deformationMap`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure_le_reformationMap`,
  `Papers.arxiv_2209_02868.isMeasureInvariantPt_markedDiffMeasure_iff`,
  `Papers.arxiv_2209_02868.monotone_and_invariant_markedRhythmMeasure`,
  `Papers.arxiv_2209_02868.isMonotoneMeasure_markedDiffMeasure`: floor-ceiling inequality,
  equality criterion, and monotonicity of $\mu_{m\mathbf{R}}$ and $\mu_{m\mathbf{D}}$.

## Source correspondence

Formalization of Section 3 ("Monotone invariant measure $\mu_{m\mathbf{R}}$ on
$m\mathbf{Ref}_N^n$", lines 488–596) of
`rhythm_paper_another_smooth_ver2.tex` (`arXiv:2209.02868v1`):

- Automorphism bridge (`line 489`): `Papers.arxiv_2209_02868.isAutomorphism_reformationMap`.
- Definition 3.1 (`lines 493–502`, eqs. (3.1)–(3.2)):
  `Papers.arxiv_2209_02868.rhythmMeasureInt`, `Papers.arxiv_2209_02868.rhythmMeasureInt_def`,
  `Papers.arxiv_2209_02868.rhythmMeasure`, `Papers.arxiv_2209_02868.rhythmMeasure_def`,
  `Papers.arxiv_2209_02868.coe_rhythmMeasureInt`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt_def`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt_mk`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure_def`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure_mk`.
- Translation invariance (`lines 505–518`, eqs. (3.3)–(3.4), Proposition 3.1):
  `Papers.arxiv_2209_02868.rhythmMeasureInt_rhythmTranslate`,
  `Papers.arxiv_2209_02868.rhythmMeasureInt_comp_rhythmTranslate`,
  `Papers.arxiv_2209_02868.rhythmMeasure_rhythmTranslate`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt_markedTranslate`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt_comp_markedTranslate`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure_markedTranslate`,
  `Papers.arxiv_2209_02868.isInvariantMeasure_markedRhythmMeasure`.
- Descended measures, diagrams, and periodicity (`lines 521–553`, diagrams (3.5)–(3.6),
  Proposition 3.2): `Papers.arxiv_2209_02868.diffMeasureInt`,
  `Papers.arxiv_2209_02868.diffMeasureInt_def`, `Papers.arxiv_2209_02868.diffMeasureInt_pos`,
  `Papers.arxiv_2209_02868.diffMeasure`, `Papers.arxiv_2209_02868.diffMeasure_def`,
  `Papers.arxiv_2209_02868.coe_diffMeasureInt`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_def`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_mk`,
  `Papers.arxiv_2209_02868.markedDiffMeasure`,
  `Papers.arxiv_2209_02868.markedDiffMeasure_def`,
  `Papers.arxiv_2209_02868.markedDiffMeasure_mk`,
  `Papers.arxiv_2209_02868.diffMeasureInt_rhythmDiff`,
  `Papers.arxiv_2209_02868.diffMeasureInt_comp_rhythmDiff`,
  `Papers.arxiv_2209_02868.diffMeasure_rhythmDiff`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_markedDiff`,
  `Papers.arxiv_2209_02868.markedDiffMeasure_markedDiff`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_comp_markedDiff`,
  `Papers.arxiv_2209_02868.markedQuotientEquivDiff_quotientSystemMap`,
  `Papers.arxiv_2209_02868.quotientMeasure_markedRhythmMeasure_eq`,
  `Papers.arxiv_2209_02868.mem_periodicPts_reformationMap_iff`.
- Monotonicity and equality criterion (`lines 560–595`, Lemma 3.1, eqs. (3.7)–(3.8),
  Propositions 3.3–3.4): `Papers.arxiv_2209_02868.mul_le_floor_half_mul_ceil_half`,
  `Papers.arxiv_2209_02868.mul_eq_floor_half_mul_ceil_half_iff`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_le_deformationMap`,
  `Papers.arxiv_2209_02868.markedDiffMeasure_le_deformationMap`,
  `Papers.arxiv_2209_02868.markedRhythmMeasureInt_le_reformationMap`,
  `Papers.arxiv_2209_02868.markedRhythmMeasure_le_reformationMap`,
  `Papers.arxiv_2209_02868.markedDiffMeasureInt_deformationMap_eq_iff`,
  `Papers.arxiv_2209_02868.isMeasureInvariantPt_markedDiffMeasure_iff`,
  `Papers.arxiv_2209_02868.isMonotoneMeasure_markedRhythmMeasure`,
  `Papers.arxiv_2209_02868.monotone_and_invariant_markedRhythmMeasure`,
  `Papers.arxiv_2209_02868.isMonotoneMeasure_markedDiffMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02868

section AutomorphismBridge

/-- For `3 ≤ n`, the marked translation permutation `Papers.arxiv_2209_02868.markedTranslate` is
an automorphism of the dynamical system `(MarkedRhythm N n, reformationMap hn)`. -/
theorem isAutomorphism_reformationMap {N n : ℕ} (hn : 3 ≤ n) :
    IsAutomorphism (reformationMap (N := N) hn) markedTranslate :=
  (isAutomorphism_iff _ _).mpr (reformationMap_markedTranslate hn)

end AutomorphismBridge

section RhythmMeasures

/-- Integer-valued product measure $\mu_{\mathbf{R}}(\boldsymbol{a}) =
\prod_{i=0}^{n-1} (a_{i+_n 1} -_N a_i)$ on `Papers.arxiv_2209_02868.Rhythm N n`. -/
@[expose] def rhythmMeasureInt {N n : ℕ} (a : Rhythm N n) : ℤ :=
  ∏ i : Fin n, ((a.onset (addInt i 1) - a.onset i).val : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.rhythmMeasureInt`. -/
lemma rhythmMeasureInt_def {N n : ℕ} (a : Rhythm N n) :
    rhythmMeasureInt a = ∏ i : Fin n, ((a.onset (addInt i 1) - a.onset i).val : ℤ) :=
  rfl

/-- Real-valued product measure $\mu_{\mathbf{R}}$ on `Papers.arxiv_2209_02868.Rhythm N n`. -/
@[expose] def rhythmMeasure {N n : ℕ} (a : Rhythm N n) : ℝ :=
  (rhythmMeasureInt a : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.rhythmMeasure`. -/
lemma rhythmMeasure_def {N n : ℕ} (a : Rhythm N n) :
    rhythmMeasure a = (rhythmMeasureInt a : ℝ) :=
  rfl

/-- Coercing `Papers.arxiv_2209_02868.rhythmMeasureInt` to `ℝ` equals
`Papers.arxiv_2209_02868.rhythmMeasure`. -/
@[simp]
lemma coe_rhythmMeasureInt {N n : ℕ} (a : Rhythm N n) :
    (rhythmMeasureInt a : ℝ) = rhythmMeasure a :=
  rfl

/-- Integer-valued product measure $\mu_{m\mathbf{R}}(k, \boldsymbol{a}) =
\mu_{\mathbf{R}}(\boldsymbol{a})$ on `Papers.arxiv_2209_02868.MarkedRhythm N n`. -/
@[expose] def markedRhythmMeasureInt {N n : ℕ} (A : MarkedRhythm N n) : ℤ :=
  rhythmMeasureInt A.2

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedRhythmMeasureInt`. -/
lemma markedRhythmMeasureInt_def {N n : ℕ} (A : MarkedRhythm N n) :
    markedRhythmMeasureInt A = rhythmMeasureInt A.2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2209_02868.markedRhythmMeasureInt` on a pair `(k, a)`. -/
@[simp, grind =]
lemma markedRhythmMeasureInt_mk {N n : ℕ} (k : Fin n) (a : Rhythm N n) :
    markedRhythmMeasureInt (k, a) = rhythmMeasureInt a :=
  rfl

/-- Real-valued product measure $\mu_{m\mathbf{R}}$ on
`Papers.arxiv_2209_02868.MarkedRhythm N n`. -/
@[expose] def markedRhythmMeasure {N n : ℕ} (A : MarkedRhythm N n) : ℝ :=
  (markedRhythmMeasureInt A : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedRhythmMeasure`. -/
lemma markedRhythmMeasure_def {N n : ℕ} (A : MarkedRhythm N n) :
    markedRhythmMeasure A = (markedRhythmMeasureInt A : ℝ) :=
  rfl

/-- Evaluation of `Papers.arxiv_2209_02868.markedRhythmMeasure` on a pair `(k, a)`. -/
@[simp, grind =]
lemma markedRhythmMeasure_mk {N n : ℕ} (k : Fin n) (a : Rhythm N n) :
    markedRhythmMeasure (k, a) = rhythmMeasure a :=
  rfl

/-- Translation invariance of `Papers.arxiv_2209_02868.rhythmMeasureInt` under
`Papers.arxiv_2209_02868.rhythmTranslate`. -/
@[simp]
theorem rhythmMeasureInt_rhythmTranslate {N n : ℕ} (a : Rhythm N n) :
    rhythmMeasureInt (rhythmTranslate a) = rhythmMeasureInt a := by
  simp only [rhythmMeasureInt_def, rhythmTranslate_onset, addInt_one_sub_addInt_one]

/-- Functional translation invariance $\mu_{\mathbf{R}} \circ tr = \mu_{\mathbf{R}}$. -/
theorem rhythmMeasureInt_comp_rhythmTranslate {N n : ℕ} :
    rhythmMeasureInt (N := N) (n := n) ∘ rhythmTranslate = rhythmMeasureInt :=
  funext rhythmMeasureInt_rhythmTranslate

/-- Translation invariance of `Papers.arxiv_2209_02868.rhythmMeasure` under
`Papers.arxiv_2209_02868.rhythmTranslate`. -/
@[simp, grind =]
theorem rhythmMeasure_rhythmTranslate {N n : ℕ} (a : Rhythm N n) :
    rhythmMeasure (rhythmTranslate a) = rhythmMeasure a := by
  simp only [rhythmMeasure_def, rhythmMeasureInt_rhythmTranslate]

/-- Translation invariance of `Papers.arxiv_2209_02868.markedRhythmMeasureInt` under
`Papers.arxiv_2209_02868.markedTranslate`. -/
@[simp]
theorem markedRhythmMeasureInt_markedTranslate {N n : ℕ} (A : MarkedRhythm N n) :
    markedRhythmMeasureInt (markedTranslate A) = markedRhythmMeasureInt A := by
  simp only [markedRhythmMeasureInt_def, markedTranslate_snd, rhythmMeasureInt_rhythmTranslate]

/-- Functional translation invariance $\mu_{m\mathbf{R}} \circ mtr = \mu_{m\mathbf{R}}$. -/
theorem markedRhythmMeasureInt_comp_markedTranslate {N n : ℕ} :
    markedRhythmMeasureInt (N := N) (n := n) ∘ markedTranslate = markedRhythmMeasureInt :=
  funext markedRhythmMeasureInt_markedTranslate

/-- Translation invariance of `Papers.arxiv_2209_02868.markedRhythmMeasure` under
`Papers.arxiv_2209_02868.markedTranslate`. -/
@[simp, grind =]
theorem markedRhythmMeasure_markedTranslate {N n : ℕ} (A : MarkedRhythm N n) :
    markedRhythmMeasure (markedTranslate A) = markedRhythmMeasure A := by
  simp only [markedRhythmMeasure_def, markedRhythmMeasureInt_markedTranslate]

/-- The measure `Papers.arxiv_2209_02868.markedRhythmMeasure` is an invariant measure with
respect to `Papers.arxiv_2209_02868.markedTranslate`. -/
theorem isInvariantMeasure_markedRhythmMeasure {N n : ℕ} :
    IsInvariantMeasure (markedTranslate (N := N) (n := n)) markedRhythmMeasure :=
  (isInvariantMeasure_iff _ _).mpr markedRhythmMeasure_markedTranslate

end RhythmMeasures

section DescendedMeasures

/-- Integer-valued product measure $\mu_{\mathbf{D}}(\boldsymbol{d}) = \prod_{i=0}^{n-1} d_i$ on
`Papers.arxiv_2209_02868.RhythmDiff N n`. -/
@[expose] def diffMeasureInt {N n : ℕ} (d : RhythmDiff N n) : ℤ :=
  ∏ i : Fin n, ((d.entry i).val : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.diffMeasureInt`. -/
lemma diffMeasureInt_def {N n : ℕ} (d : RhythmDiff N n) :
    diffMeasureInt d = ∏ i : Fin n, ((d.entry i).val : ℤ) :=
  rfl

/-- Every rhythm difference vector has strictly positive integer product measure. -/
lemma diffMeasureInt_pos {N n : ℕ} (d : RhythmDiff N n) : 0 < diffMeasureInt d := by
  rw [diffMeasureInt_def]
  exact Finset.prod_pos fun i _ ↦ Int.natCast_pos.mpr (d.entry_pos i)

/-- Real-valued product measure $\mu_{\mathbf{D}}$ on
`Papers.arxiv_2209_02868.RhythmDiff N n`. -/
@[expose] def diffMeasure {N n : ℕ} (d : RhythmDiff N n) : ℝ :=
  (diffMeasureInt d : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.diffMeasure`. -/
lemma diffMeasure_def {N n : ℕ} (d : RhythmDiff N n) :
    diffMeasure d = (diffMeasureInt d : ℝ) :=
  rfl

/-- Coercing `Papers.arxiv_2209_02868.diffMeasureInt` to `ℝ` equals
`Papers.arxiv_2209_02868.diffMeasure`. -/
@[simp]
lemma coe_diffMeasureInt {N n : ℕ} (d : RhythmDiff N n) :
    (diffMeasureInt d : ℝ) = diffMeasure d :=
  rfl

/-- Integer-valued product measure $\mu_{m\mathbf{D}}(k, \boldsymbol{d}) =
\mu_{\mathbf{D}}(\boldsymbol{d})$ on `Papers.arxiv_2209_02868.MarkedDiff N n`. -/
@[expose] def markedDiffMeasureInt {N n : ℕ} (D : MarkedDiff N n) : ℤ :=
  diffMeasureInt D.2

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedDiffMeasureInt`. -/
lemma markedDiffMeasureInt_def {N n : ℕ} (D : MarkedDiff N n) :
    markedDiffMeasureInt D = diffMeasureInt D.2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2209_02868.markedDiffMeasureInt` on a pair `(k, d)`. -/
@[simp, grind =]
lemma markedDiffMeasureInt_mk {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    markedDiffMeasureInt (k, d) = diffMeasureInt d :=
  rfl

/-- Real-valued product measure $\mu_{m\mathbf{D}}$ on
`Papers.arxiv_2209_02868.MarkedDiff N n`. -/
@[expose] def markedDiffMeasure {N n : ℕ} (D : MarkedDiff N n) : ℝ :=
  (markedDiffMeasureInt D : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedDiffMeasure`. -/
lemma markedDiffMeasure_def {N n : ℕ} (D : MarkedDiff N n) :
    markedDiffMeasure D = (markedDiffMeasureInt D : ℝ) :=
  rfl

/-- Evaluation of `Papers.arxiv_2209_02868.markedDiffMeasure` on a pair `(k, d)`. -/
@[simp, grind =]
lemma markedDiffMeasure_mk {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    markedDiffMeasure (k, d) = diffMeasure d :=
  rfl

/-- Compatibility of `Papers.arxiv_2209_02868.diffMeasureInt` and
`Papers.arxiv_2209_02868.rhythmMeasureInt` along `Papers.arxiv_2209_02868.rhythmDiff`. -/
@[simp, grind =]
theorem diffMeasureInt_rhythmDiff {N n : ℕ} (a : Rhythm N n) :
    diffMeasureInt (rhythmDiff a) = rhythmMeasureInt a := by
  rw [diffMeasureInt_def, rhythmMeasureInt_def]
  refine (Fintype.prod_equiv (addIntEquiv (m := n) 1) _ _ fun i ↦ ?_).symm
  rw [addIntEquiv_apply, rhythmDiff_entry, addInt_add, add_neg_cancel, addInt_zero]

/-- Functional compatibility $\mu_{\mathbf{D}} \circ d = \mu_{\mathbf{R}}$. -/
theorem diffMeasureInt_comp_rhythmDiff {N n : ℕ} :
    diffMeasureInt ∘ (rhythmDiff (N := N) (n := n)) = rhythmMeasureInt :=
  funext diffMeasureInt_rhythmDiff

/-- Compatibility of `Papers.arxiv_2209_02868.diffMeasure` and
`Papers.arxiv_2209_02868.rhythmMeasure` along `Papers.arxiv_2209_02868.rhythmDiff`. -/
@[simp, grind =]
theorem diffMeasure_rhythmDiff {N n : ℕ} (a : Rhythm N n) :
    diffMeasure (rhythmDiff a) = rhythmMeasure a := by
  simp only [diffMeasure_def, diffMeasureInt_rhythmDiff, rhythmMeasure_def]

/-- Compatibility of `Papers.arxiv_2209_02868.markedDiffMeasureInt` and
`Papers.arxiv_2209_02868.markedRhythmMeasureInt` along
`Papers.arxiv_2209_02868.markedDiff`. -/
@[simp, grind =]
theorem markedDiffMeasureInt_markedDiff {N n : ℕ} (A : MarkedRhythm N n) :
    markedDiffMeasureInt (markedDiff A) = markedRhythmMeasureInt A := by
  simp only [markedDiffMeasureInt_def, markedDiff_snd, diffMeasureInt_rhythmDiff,
    markedRhythmMeasureInt_def]

/-- Compatibility of `Papers.arxiv_2209_02868.markedDiffMeasure` and
`Papers.arxiv_2209_02868.markedRhythmMeasure` along `Papers.arxiv_2209_02868.markedDiff`. -/
@[simp]
theorem markedDiffMeasure_markedDiff {N n : ℕ} (A : MarkedRhythm N n) :
    markedDiffMeasure (markedDiff A) = markedRhythmMeasure A := by
  simp only [markedDiffMeasure_def, markedDiffMeasureInt_markedDiff, markedRhythmMeasure_def]

/-- Functional compatibility $\mu_{m\mathbf{D}} \circ \Delta = \mu_{m\mathbf{R}}$. -/
theorem markedDiffMeasureInt_comp_markedDiff {N n : ℕ} :
    markedDiffMeasureInt ∘ (markedDiff (N := N) (n := n)) = markedRhythmMeasureInt :=
  funext markedDiffMeasureInt_markedDiff

/-- Conjugacy between `Papers.arxiv_2209_02868.quotientSystemMap` of
`Papers.arxiv_2209_02868.reformationMap` and `Papers.arxiv_2209_02868.deformationMap` via
`Papers.arxiv_2209_02868.markedQuotientEquivDiff`. -/
theorem markedQuotientEquivDiff_quotientSystemMap {N n : ℕ} (hn : 3 ≤ n)
    (q : (markedTranslate (N := N) (n := n)).OrbitQuotient) :
    markedQuotientEquivDiff hn
        (quotientSystemMap (reformationMap hn) markedTranslate
          (isAutomorphism_reformationMap hn) q) =
      deformationMap hn (markedQuotientEquivDiff hn q) := by
  obtain ⟨A, rfl⟩ := markedTranslate.mkOrbitQuotient_surjective q
  simp

/-- Identification of the quotient measure `Papers.arxiv_2209_02868.quotientMeasure` induced by
`Papers.arxiv_2209_02868.markedRhythmMeasure` with
`Papers.arxiv_2209_02868.markedDiffMeasure` via
`Papers.arxiv_2209_02868.markedQuotientEquivDiff`. -/
theorem quotientMeasure_markedRhythmMeasure_eq {N n : ℕ} (hn : 3 ≤ n)
    (q : (markedTranslate (N := N) (n := n)).OrbitQuotient) :
    quotientMeasure markedTranslate markedRhythmMeasure
        isInvariantMeasure_markedRhythmMeasure q =
      markedDiffMeasure (markedQuotientEquivDiff hn q) := by
  obtain ⟨A, rfl⟩ := markedTranslate.mkOrbitQuotient_surjective q
  simp

/-- A marked rhythm $\boldsymbol{A} \in m\mathbf{R}_N^n$ ($3 \le n$) is periodic under
`Papers.arxiv_2209_02868.reformationMap` if and only if $\Delta(\boldsymbol{A})$ is periodic
under `Papers.arxiv_2209_02868.deformationMap`. -/
theorem mem_periodicPts_reformationMap_iff {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    A ∈ Function.periodicPts (reformationMap hn) ↔
      markedDiff A ∈ Function.periodicPts (deformationMap hn) := by
  rw [mem_periodicPts_iff_mkOrbitQuotient_mem_periodicPts
    (isAutomorphism_reformationMap hn) A]
  let Fbar := quotientSystemMap (reformationMap (N := N) hn)
    (markedTranslate (N := N) (n := n)) (isAutomorphism_reformationMap hn)
  let e := markedQuotientEquivDiff (N := N) hn
  have hiter : ∀ (m : ℕ) (q : (markedTranslate (N := N) (n := n)).OrbitQuotient),
      e (Fbar^[m] q) = (deformationMap hn)^[m] (e q) := by
    intro m q
    induction m generalizing q with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
        markedQuotientEquivDiff_quotientSystemMap]
  let q := markedTranslate.mkOrbitQuotient A
  have hq : e q = markedDiff A := markedQuotientEquivDiff_mkOrbitQuotient hn A
  constructor
  · rintro ⟨m, hm_pos, hm_eq⟩
    refine ⟨m, hm_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hq, ← hiter, hm_eq.eq]
  · rintro ⟨m, hm_pos, hm_eq⟩
    refine ⟨m, hm_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hq, ← hiter] at hm_eq
    exact e.injective hm_eq

end DescendedMeasures

section MonotonicityAndStability

private lemma floor_mul_ceil_div_two_sub_mul_eq {a b : ℤ} :
    4 * (⌊(a + b : ℚ) / 2⌋ * ⌈(a + b : ℚ) / 2⌉ - a * b) =
      (a - b) ^ 2 - (a + b) % 2 := by
  have hfl : ⌊(a + b : ℚ) / 2⌋ = (a + b) / 2 := by
    rw [← Int.cast_add, rat_floor_intCast_div_two]
  have hcl : ⌈(a + b : ℚ) / 2⌉ = (a + b + 1) / 2 := by
    rw [← Int.cast_add, rat_ceil_intCast_div_two]
  rw [hfl, hcl]
  set k : ℤ := (a + b) / 2
  rcases Int.emod_two_eq_zero_or_one (a + b) with hpar | hpar
  · have hk : a = 2 * k - b := by omega
    have hdiv2 : (a + b + 1) / 2 = k := by omega
    rw [hdiv2, hpar, hk]
    ring
  · have hk : a = 2 * k + 1 - b := by omega
    have hdiv2 : (a + b + 1) / 2 = k + 1 := by omega
    rw [hdiv2, hpar, hk]
    ring

/-- For any positive integers $a, b$, $a \cdot b \le \lfloor (a + b) / 2 \rfloor \cdot
\lceil (a + b) / 2 \rceil$. -/
theorem mul_le_floor_half_mul_ceil_half {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    a * b ≤ ⌊(a + b : ℚ) / 2⌋ * ⌈(a + b : ℚ) / 2⌉ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) + 1 := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = (n : ℤ) + 1 := ⟨(b - 1).toNat, by omega⟩
  have h4 := floor_mul_ceil_div_two_sub_mul_eq (a := (m : ℤ) + 1) (b := (n : ℤ) + 1)
  rcases Int.emod_two_eq_zero_or_one ((m : ℤ) + 1 + ((n : ℤ) + 1)) with hpar | hpar
  · have hsq : 0 ≤ (((m : ℤ) + 1) - ((n : ℤ) + 1)) ^ 2 := sq_nonneg _
    omega
  · have hne : (m : ℤ) ≠ n := by omega
    have hsq : 1 ≤ (((m : ℤ) + 1) - ((n : ℤ) + 1)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    omega

/-- For any positive integers $a, b$, equality $a \cdot b = \lfloor (a + b) / 2 \rfloor \cdot
\lceil (a + b) / 2 \rceil$ holds if and only if $|a - b| \le 1$. -/
theorem mul_eq_floor_half_mul_ceil_half_iff {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    a * b = ⌊(a + b : ℚ) / 2⌋ * ⌈(a + b : ℚ) / 2⌉ ↔ |a - b| ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) + 1 := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = (n : ℤ) + 1 := ⟨(b - 1).toNat, by omega⟩
  have h4 := floor_mul_ceil_div_two_sub_mul_eq (a := (m : ℤ) + 1) (b := (n : ℤ) + 1)
  rw [abs_le]
  rcases Int.emod_two_eq_zero_or_one ((m : ℤ) + 1 + ((n : ℤ) + 1)) with hpar | hpar
  · rw [hpar] at h4
    have hne : (-1 ≤ ((m : ℤ) + 1) - ((n : ℤ) + 1) ∧ ((m : ℤ) + 1) - ((n : ℤ) + 1) ≤ 1) ↔
        ((m : ℤ) + 1) - ((n : ℤ) + 1) = 0 := by omega
    rw [hne]
    constructor
    · intro heq
      have hsq : (((m : ℤ) + 1) - ((n : ℤ) + 1)) ^ 2 = 0 := by omega
      exact sq_eq_zero_iff.mp hsq
    · intro hzero
      rw [hzero] at h4
      omega
  · rw [hpar] at h4
    have heq1 : (-1 ≤ ((m : ℤ) + 1) - ((n : ℤ) + 1) ∧ ((m : ℤ) + 1) - ((n : ℤ) + 1) ≤ 1) ↔
        (((m : ℤ) + 1) - ((n : ℤ) + 1)) ^ 2 = 1 := by
      constructor
      · intro habs
        have hnz : (m : ℤ) ≠ n := by omega
        have hpm : ((m : ℤ) + 1) - ((n : ℤ) + 1) = 1 ∨
            ((m : ℤ) + 1) - ((n : ℤ) + 1) = -1 := by omega
        rcases hpm with h | h <;> rw [h] <;> norm_num
      · intro hsq
        constructor <;> nlinarith
    rw [heq1]
    omega

private lemma markedDiffMeasureInt_factor {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    let P : ℤ :=
      ∏ i ∈ (Finset.univ : Finset (Fin n)) \ {D.1, addInt D.1 1}, ((D.2.entry i).val : ℤ)
    0 < P ∧
      markedDiffMeasureInt D =
        P * (((D.2.entry D.1).val : ℤ) * ((D.2.entry (addInt D.1 1)).val : ℤ)) ∧
      markedDiffMeasureInt (deformationMap hn D) =
        P * (⌊((((D.2.entry D.1).val : ℤ) + ((D.2.entry (addInt D.1 1)).val : ℤ) : ℚ) / 2)⌋ *
          ⌈((((D.2.entry D.1).val : ℤ) + ((D.2.entry (addInt D.1 1)).val : ℤ) : ℚ) / 2)⌉) := by
  intro P
  have hk_ne : D.1 ≠ addInt D.1 1 := (addInt_one_ne_self (by omega) D.1).symm
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i _ ↦ Int.natCast_pos.mpr (D.2.entry_pos i)
  have hprod : ∀ g : Fin n → ℤ,
      (∏ i : Fin n, g i) =
        (∏ i ∈ (Finset.univ : Finset (Fin n)) \ {D.1, addInt D.1 1}, g i) *
          (g D.1 * g (addInt D.1 1)) := by
    intro g
    rw [← Finset.prod_pair hk_ne,
      Finset.prod_sdiff (Finset.subset_univ ({D.1, addInt D.1 1} : Finset (Fin n)))]
  refine ⟨hP_pos, ?_, ?_⟩
  · rw [markedDiffMeasureInt_def, diffMeasureInt_def]
    exact hprod fun i ↦ ((D.2.entry i).val : ℤ)
  · rw [markedDiffMeasureInt_def, diffMeasureInt_def,
      hprod fun i ↦ (((deformationMap hn D).2.entry i).val : ℤ),
      coe_deformationMap_snd_entry_self hn D, coe_deformationMap_snd_entry_succ hn D]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hi
    rw [deformationMap_snd_entry_of_ne hn D hi.1 hi.2]

/-- Monotonicity of `Papers.arxiv_2209_02868.markedDiffMeasureInt` under
`Papers.arxiv_2209_02868.deformationMap` for $3 \le n$. -/
theorem markedDiffMeasureInt_le_deformationMap {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    markedDiffMeasureInt D ≤ markedDiffMeasureInt (deformationMap hn D) := by
  obtain ⟨hP_pos, hD, hDef⟩ := markedDiffMeasureInt_factor hn D
  rw [hD, hDef]
  have ha : 0 < ((D.2.entry D.1).val : ℤ) := Int.natCast_pos.mpr (D.2.entry_pos D.1)
  have hb : 0 < ((D.2.entry (addInt D.1 1)).val : ℤ) :=
    Int.natCast_pos.mpr (D.2.entry_pos (addInt D.1 1))
  exact mul_le_mul_of_nonneg_left (mul_le_floor_half_mul_ceil_half ha hb) hP_pos.le

/-- Monotonicity of `Papers.arxiv_2209_02868.markedDiffMeasure` under
`Papers.arxiv_2209_02868.deformationMap` for $3 \le n$:
$\mu_{m\mathbf{D}}(\boldsymbol{D}) \le \mu_{m\mathbf{D}}(Def(\boldsymbol{D}))$. -/
theorem markedDiffMeasure_le_deformationMap {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    markedDiffMeasure D ≤ markedDiffMeasure (deformationMap hn D) := by
  rw [markedDiffMeasure_def, markedDiffMeasure_def]
  exact Int.cast_le.mpr (markedDiffMeasureInt_le_deformationMap hn D)

/-- Monotonicity of `Papers.arxiv_2209_02868.markedRhythmMeasureInt` under
`Papers.arxiv_2209_02868.reformationMap` for $3 \le n$. -/
theorem markedRhythmMeasureInt_le_reformationMap {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    markedRhythmMeasureInt A ≤ markedRhythmMeasureInt (reformationMap hn A) := by
  rw [← markedDiffMeasureInt_markedDiff A, ← markedDiffMeasureInt_markedDiff (reformationMap hn A),
    markedDiff_reformationMap hn A]
  exact markedDiffMeasureInt_le_deformationMap hn (markedDiff A)

/-- Monotonicity of `Papers.arxiv_2209_02868.markedRhythmMeasure` under
`Papers.arxiv_2209_02868.reformationMap` for $3 \le n$:
$\mu_{m\mathbf{R}}(\boldsymbol{A}) \le \mu_{m\mathbf{R}}(Ref(\boldsymbol{A}))$. -/
theorem markedRhythmMeasure_le_reformationMap {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    markedRhythmMeasure A ≤ markedRhythmMeasure (reformationMap hn A) := by
  rw [markedRhythmMeasure_def, markedRhythmMeasure_def]
  exact Int.cast_le.mpr (markedRhythmMeasureInt_le_reformationMap hn A)

/-- For $3 \le n$, equality $\mu_{m\mathbf{D}}(Def(k, \boldsymbol{d})) =
\mu_{m\mathbf{D}}(k, \boldsymbol{d})$ holds if and only if $|d_k - d_{k+_n 1}| \le 1$. -/
theorem markedDiffMeasureInt_deformationMap_eq_iff {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    markedDiffMeasureInt (deformationMap hn D) = markedDiffMeasureInt D ↔
      |((D.2.entry D.1).val : ℤ) - ((D.2.entry (addInt D.1 1)).val : ℤ)| ≤ 1 := by
  obtain ⟨hP_pos, hD, hDef⟩ := markedDiffMeasureInt_factor hn D
  rw [hD, hDef, mul_eq_mul_left_iff, or_iff_left hP_pos.ne', eq_comm]
  have ha : 0 < ((D.2.entry D.1).val : ℤ) := Int.natCast_pos.mpr (D.2.entry_pos D.1)
  have hb : 0 < ((D.2.entry (addInt D.1 1)).val : ℤ) :=
    Int.natCast_pos.mpr (D.2.entry_pos (addInt D.1 1))
  exact mul_eq_floor_half_mul_ceil_half_iff ha hb

/-- For $3 \le n$, a marked difference $\boldsymbol{D} = (k, \boldsymbol{d}) \in m\mathbf{D}_N^n$
is $(\mu_{m\mathbf{D}}, Def)$-invariant if and only if $|d_k - d_{k+_n 1}| \le 1$. -/
theorem isMeasureInvariantPt_markedDiffMeasure_iff {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    IsMeasureInvariantPt markedDiffMeasure (deformationMap hn) D ↔
      |((D.2.entry D.1).val : ℤ) - ((D.2.entry (addInt D.1 1)).val : ℤ)| ≤ 1 := by
  rw [isMeasureInvariantPt_iff, markedDiffMeasure_def, markedDiffMeasure_def, Int.cast_inj]
  exact markedDiffMeasureInt_deformationMap_eq_iff hn D

/-- For $3 \le n$, `Papers.arxiv_2209_02868.markedRhythmMeasure` is a monotone measure for
`Papers.arxiv_2209_02868.reformationMap`. -/
theorem isMonotoneMeasure_markedRhythmMeasure {N n : ℕ} (hn : 3 ≤ n) :
    IsMonotoneMeasure (reformationMap (N := N) hn) markedRhythmMeasure :=
  (isMonotoneMeasure_iff _ _).mpr (markedRhythmMeasure_le_reformationMap hn)

/-- For $3 \le n$, `Papers.arxiv_2209_02868.markedRhythmMeasure` is a monotone invariant measure
on `(MarkedRhythm N n, reformationMap hn)` with respect to
`Papers.arxiv_2209_02868.markedTranslate`. -/
theorem monotone_and_invariant_markedRhythmMeasure {N n : ℕ} (hn : 3 ≤ n) :
    IsMonotoneMeasure (reformationMap (N := N) hn) markedRhythmMeasure ∧
      IsInvariantMeasure (markedTranslate (N := N) (n := n)) markedRhythmMeasure :=
  ⟨isMonotoneMeasure_markedRhythmMeasure hn, isInvariantMeasure_markedRhythmMeasure⟩

/-- For $3 \le n$, `Papers.arxiv_2209_02868.markedDiffMeasure` is a monotone measure for
`Papers.arxiv_2209_02868.deformationMap`. -/
theorem isMonotoneMeasure_markedDiffMeasure {N n : ℕ} (hn : 3 ≤ n) :
    IsMonotoneMeasure (deformationMap (N := N) hn) markedDiffMeasure :=
  (isMonotoneMeasure_iff _ _).mpr (markedDiffMeasure_le_deformationMap hn)

end MonotonicityAndStability

end Papers.arxiv_2209_02868
