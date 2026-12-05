module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaohong Zhang, Mei Wang,
Benjamín Bedregal, Mengyuan Li, and Rong Liang, "Semi-overlap Functions and Novel Fuzzy
Reasoning Algorithms with Applications", arXiv:2203.00437 (v1),
https://arxiv.org/abs/2203.00437. Original paper copyright (c) 2022 Xiaohong Zhang,
Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/
public import Papers.arxiv_2203_00437.SemiOverlap

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Residual Implications Derived from Semi-Overlap Functions

Formalizes Section 3.2 of Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang,
*Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications*
(`arXiv:2203.00437v1`), on `unitInterval` ($[0, 1]$), developing residual implications $I_{SO}$
induced by semi-overlap functions, closed-form evaluations for concrete semi-overlap families, and
Galois-duality characterizations of logical implication postulates.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2203_00437`.

- **Inflationary semi-overlap residuation**:
  `IsInflationarySemiOverlap.pos_of_one`,
  `IsInflationarySemiOverlap.isConjunctor_and_pos_one`,
  `IsInflationarySemiOverlap.isFuzzyImplication_residualImplication`,
  `IsInflationarySemiOverlap.isFuzzyImplication_and_isResidualAdjoint`.
- **Concrete semi-overlap families and residual evaluations**:
  `minPowSemiOverlap`, `isOverlap_minPowSemiOverlap`, `coe_residualImplication_minPowSemiOverlap`,
  `coe_residualImplication_cutoffMinSemiOverlap`, `coe_residualImplication_cutoffProdSemiOverlap`,
  `harmonicSemiOverlap`, `isOverlap_harmonicSemiOverlap`,
  `coe_residualImplication_harmonicSemiOverlap`, `isSemiOverlap_lukasiewicz`,
  `coe_residualImplication_lukasiewicz`, `hamacherZeroSemiOverlap`,
  `isGeneralOverlap_hamacherZeroSemiOverlap`, `coe_residualImplication_hamacherZeroSemiOverlap`,
  `isSemiOverlap_product`, `coe_residualImplication_product`, `arithMeanBinaryOp`,
  `not_isSemiOverlap_arithMeanBinaryOp`, `coe_residualImplication_arithMeanBinaryOp`,
  `isSemiOverlap_godel`, `coe_residualImplication_godel`.
- **Algebraic properties of $I_{SO}$**:
  `IsSemiOverlap.isLeast_residualImplication_ge`,
  `IsSemiOverlap.hasLeftNeutrality_residualImplication_iff`,
  `IsSemiOverlap.hasExchangePrinciple_residualImplication_iff`,
  `IsSemiOverlap.hasIdentityPrinciple_residualImplication_iff`,
  `IsSemiOverlap.hasLeftOrderingProperty_residualImplication_iff`,
  `IsSemiOverlap.hasRightOrderingProperty_residualImplication_iff`,
  `IsSemiOverlap.hasOrderingProperty_residualImplication_iff`,
  `IsSemiOverlap.hasConsequentBoundary_residualImplication_iff`,
  `IsSemiOverlap.hasSubIterativeBooleanLaw_of_hasConsequentBoundary`,
  `hasIterativeBooleanLaw_residualImplication_of_eq_min`,
  `IsSemiOverlap.hasConsequentBoundary_residualImplication_of_isNeutral_one`.

## Source correspondence

Anchors refer to `3-1.tex` (Section 3.2, lines 468–679); all
declarations reside in `namespace Papers.arxiv_2203_00437`:

- Lemma 3.8 (, ll. 476–483):
  `IsInflationarySemiOverlap.pos_of_one`,
  `IsInflationarySemiOverlap.isConjunctor_and_pos_one`.
- Proposition 3.9 (ll. 487–489):
  `IsInflationarySemiOverlap.isFuzzyImplication_residualImplication`,
  `IsInflationarySemiOverlap.isFuzzyImplication_and_isResidualAdjoint`.
- Table 1, Rows (1)–(9) (ll. 493–582):
  - Row (1): `minPowSemiOverlap`, `coe_minPowSemiOverlap_of_pos`, `isOverlap_minPowSemiOverlap`,
    `isSemiOverlap_minPowSemiOverlap`, `coe_residualImplication_minPowSemiOverlap`.
  - Row (2): `coe_residualImplication_cutoffMinSemiOverlap`.
  - Row (3): `coe_residualImplication_cutoffProdSemiOverlap`.
  - Row (4): `harmonicSemiOverlap`, `coe_harmonicSemiOverlap`, `isOverlap_harmonicSemiOverlap`,
    `isSemiOverlap_harmonicSemiOverlap`, `isInflationarySemiOverlap_harmonicSemiOverlap`,
    `table1Row4PrintedResid`, `table1Row4PrintedResid_quarter_threeQuarters`,
    `coe_residualImplication_harmonicSemiOverlap_quarter_threeQuarters`,
    `table1Row4PrintedResid_ne_residualImplication`, `table1Row4PrintedResid_half_threeQuarters`,
    `table1Row4PrintedResid_notMem_Icc`, `harmonicSemiOverlap_resid_denom_pos`,
    `coe_residualImplication_harmonicSemiOverlap`.
  - Row (5): `isSemiOverlap_lukasiewicz`, `coe_residualImplication_lukasiewicz`.
  - Row (6): `hamacherZeroSemiOverlap_denom_pos`, `hamacherZeroSemiOverlap`,
    `coe_hamacherZeroSemiOverlap`, `coe_hamacherZeroSemiOverlap_eq_max`,
    `isGeneralOverlap_hamacherZeroSemiOverlap`, `isSemiOverlap_hamacherZeroSemiOverlap`,
    `isNeutral_one_hamacherZeroSemiOverlap`, `hamacherZeroSemiOverlap_resid_denom_pos`,
    `coe_residualImplication_hamacherZeroSemiOverlap`.
  - Row (7): `isSemiOverlap_product`, `coe_residualImplication_product`.
  - Row (8): `arithMeanBinaryOp`, `coe_arithMeanBinaryOp`, `arithMeanBinaryOp_one_zero`,
    `not_isSemiOverlap_arithMeanBinaryOp`, `not_isConjunctor_arithMeanBinaryOp`,
    `not_isResidualAdjoint_arithMeanBinaryOp`, `table1Row8PrintedResid`,
    `table1Row8PrintedResid_one_quarter`, `table1Row8PrintedResid_notMem_Icc`,
    `coe_residualImplication_arithMeanBinaryOp`.
  - Row (9): `isOverlap_godel`, `isSemiOverlap_godel`, `residualImplication_godel_apply`,
    `coe_residualImplication_godel`.
- Proposition 3.10 (, ll. 584–679), items `(1)`–`(11)`:
  `IsSemiOverlap.isLeast_residualImplication_ge`,
  `IsSemiOverlap.hasLeftNeutrality_residualImplication_iff`,
  `IsSemiOverlap.hasExchangePrinciple_residualImplication_iff`,
  `IsSemiOverlap.hasIdentityPrinciple_residualImplication_iff`,
  `IsSemiOverlap.hasIdentityPrinciple_residualImplication_iff_apply_one_le`,
  `IsSemiOverlap.hasLeftOrderingProperty_residualImplication_iff`,
  `IsSemiOverlap.hasRightOrderingProperty_residualImplication_iff`,
  `IsSemiOverlap.hasOrderingProperty_residualImplication_iff`,
  `IsSemiOverlap.hasConsequentBoundary_residualImplication_iff`,
  `IsSemiOverlap.hasSubIterativeBooleanLaw_of_hasConsequentBoundary`,
  `hasIterativeBooleanLaw_residualImplication_of_eq_min`,
  `IsSemiOverlap.hasConsequentBoundary_residualImplication_of_isNeutral_one`.

## Formalization notes

- **Section 3.2, Table 1, Row (4) (`3-1.tex`, lines 530–540,
  `arXiv:2203.00437v1`) — statement discrepancy in the printed residual formula**:
  For the harmonic overlap function $SO(u, v) = 0$ if $u + v = 0$ and $\frac{2 u v}{u + v}$
  otherwise (`Papers.arxiv_2203_00437.harmonicSemiOverlap`), Table 1 prints $I_{SO}(u, v) = 1$
  if $u = 0$ and $\max\{0, \frac{u v}{2 u - v}\}$ otherwise
  (`Papers.arxiv_2203_00437.table1Row4PrintedResid`). Because
  $I_{SO}(u, v) = \sup\{w \in [0, 1] \mid (2 u - v) w \le u v\}$ is taken over $w \in [0, 1]$, the
  cutoff where $I_{SO}(u, v) = 1$ is $2 u \le (u + 1) v$ rather than $u = 0$: at
  $(u, v) = (1/4, 3/4)$ (where $2 u - v = -1/4 \ne 0$), the printed formula gives $0$ whereas
  $I_{SO}(1/4, 3/4) = 1$
  (`Papers.arxiv_2203_00437.table1Row4PrintedResid_ne_residualImplication`),
  and at $(u, v) = (1/2, 3/4)$ (where $2 u - v = 1/4 > 0$), the printed formula evaluates to
  $3 / 2 \notin [0, 1]$ (`Papers.arxiv_2203_00437.table1Row4PrintedResid_notMem_Icc`). The exact
  evaluation on $[0, 1]^2$ is proved in
  `Papers.arxiv_2203_00437.coe_residualImplication_harmonicSemiOverlap`.
- **Section 3.2, Table 1, Row (8) (`3-1.tex`, lines 563–568,
  `arXiv:2203.00437v1`) — statement discrepancy in listing the arithmetic mean as a semi-overlap
  function and in its unclamped residual formula**:
  The arithmetic mean $A(u, v) = \frac{u + v}{2}$ (`Papers.arxiv_2203_00437.arithMeanBinaryOp`)
  satisfies $1 \cdot 0 = 0$ while $A(1, 0) = 1 / 2 \ne 0$, so it violates `(S2)` and is neither a
  semi-overlap function (`Papers.arxiv_2203_00437.not_isSemiOverlap_arithMeanBinaryOp`), nor a
  fuzzy conjunction (`Papers.arxiv_2203_00437.not_isConjunctor_arithMeanBinaryOp`), nor residuated
  (`Papers.arxiv_2203_00437.not_isResidualAdjoint_arithMeanBinaryOp`). Moreover, the printed
  formula $2 v - u$ for $u > 2 v - 1$ (`Papers.arxiv_2203_00437.table1Row8PrintedResid`)
  evaluates to $-1 / 2 \notin [0, 1]$ at $(u, v) = (1, 1/4)$
  (`Papers.arxiv_2203_00437.table1Row8PrintedResid_notMem_Icc`); in the complete lattice $[0, 1]$,
  $\sup \emptyset = 0$, giving $\max(0, 2 v - u)$ when $u > 2 v - 1$
  (`Papers.arxiv_2203_00437.coe_residualImplication_arithMeanBinaryOp`).
-/

@[expose] public section

namespace Papers.arxiv_2203_00437

open unitInterval

/-! ### Private arithmetic and residuation helpers on `unitInterval` -/

private lemma coe_mul_eq_zero_iff' {u v : I} : (u : ℝ) * v = 0 ↔ u = 0 ∨ v = 0 := by
  rw [mul_eq_zero, Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_zero]

private lemma coe_mul_eq_one_iff' {u v : I} : (u : ℝ) * v = 1 ↔ u = 1 ∧ v = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_one]
  refine ⟨fun h ↦ ⟨by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2],
    by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, mul_one]⟩

private lemma residualImplication_eq_one_of_apply_one_le {A : I → I → I} {u v : I}
    (h1 : A u 1 ≤ v) : residualImplication A u v = 1 :=
  le_antisymm (le_one _) (le_residualImplication_of_le h1)

private lemma residualImplication_eq_of_isSemiOverlap {SO : I → I → I} (hSO : IsSemiOverlap SO)
    {u v r : I} (hr : SO u r ≤ v) (hub : ∀ w : I, SO u w ≤ v → w ≤ r) :
    residualImplication SO u v = r :=
  le_antisymm (hub _ (hSO.isGreatest_residualImplication u v).1) (le_residualImplication_of_le hr)

/-! ### Inflationary semi-overlap functions and induced residual implications -/

section InflationaryResiduation

variable {SO : I → I → I}

/-- Every inflationary semi-overlap function satisfies $SO(1, v) > 0$ for all $v > 0$. -/
theorem IsInflationarySemiOverlap.pos_of_one (hSO : IsInflationarySemiOverlap SO) {v : I}
    (hv : 0 < v) : 0 < SO 1 v :=
  hv.trans_le ((hSO.le_apply_one v).trans_eq (hSO.isSemiOverlap.comm v 1))

/-- Every inflationary semi-overlap function is a fuzzy conjunction satisfying $SO(1, v) > 0$ for
all $v > 0$. -/
theorem IsInflationarySemiOverlap.isConjunctor_and_pos_one (hSO : IsInflationarySemiOverlap SO) :
    IsConjunctor SO ∧ ∀ v : I, 0 < v → 0 < SO 1 v :=
  ⟨hSO.isSemiOverlap.isConjunctor, fun _ hv ↦ hSO.pos_of_one hv⟩

/-- For every inflationary semi-overlap function $SO$, its residual operator $I_{SO}$ is a fuzzy
implication. -/
theorem IsInflationarySemiOverlap.isFuzzyImplication_residualImplication
    (hSO : IsInflationarySemiOverlap SO) : IsFuzzyImplication (residualImplication SO) :=
  (isFuzzyImplication_residualImplication_iff_of_isConjunctor hSO.isSemiOverlap.isConjunctor).mpr
    fun _ hv ↦ hSO.pos_of_one hv

/-- Every inflationary semi-overlap function $SO$ induces a fuzzy implication $I_{SO}$ that forms a
sectionwise Galois residual adjoint pair with $SO$. -/
theorem IsInflationarySemiOverlap.isFuzzyImplication_and_isResidualAdjoint
    (hSO : IsInflationarySemiOverlap SO) :
    IsFuzzyImplication (residualImplication SO) ∧
      IsResidualAdjoint SO (residualImplication SO) :=
  ⟨hSO.isFuzzyImplication_residualImplication,
    hSO.isSemiOverlap.isResidualAdjoint_residualImplication⟩

end InflationaryResiduation

/-! ### Concrete semi-overlap families, closed-form residuals, and boundary counterexamples -/

section ConcreteResidualImplications

/-! #### Row (1): Minimum-power overlap family $SO(u, v) = \min(u^p, v^p)$ -/

/-- Minimum-power overlap family $SO(u, v) = \min(u^p, v^p)$ on $[0, 1]$ for $p > 0$ (defaulting to
$\min(u, v)$ when $p \le 0$). -/
noncomputable def minPowSemiOverlap (p : ℝ) (u v : I) : I :=
  if hp : 0 < p then
    ⟨min ((u : ℝ) ^ p) ((v : ℝ) ^ p),
      le_min (Real.rpow_nonneg (nonneg u) p) (Real.rpow_nonneg (nonneg v) p),
      (min_le_left _ _).trans (Real.rpow_le_one (nonneg u) (le_one u) hp.le)⟩
  else min u v

lemma minPowSemiOverlap_def (p : ℝ) :
    minPowSemiOverlap p = fun u v ↦ if hp : 0 < p then
        ⟨min ((u : ℝ) ^ p) ((v : ℝ) ^ p),
          le_min (Real.rpow_nonneg (nonneg u) p) (Real.rpow_nonneg (nonneg v) p),
          (min_le_left _ _).trans (Real.rpow_le_one (nonneg u) (le_one u) hp.le)⟩
      else min u v := rfl

/-- For $p > 0$, `minPowSemiOverlap p u v` evaluates in $\mathbb{R}$ to $\min(u^p, v^p)$. -/
@[simp, grind =] lemma coe_minPowSemiOverlap_of_pos {p : ℝ} (hp : 0 < p) (u v : I) :
    (minPowSemiOverlap p u v : ℝ) = min ((u : ℝ) ^ p) ((v : ℝ) ^ p) := by
  simp [minPowSemiOverlap, hp]

/-- For every $p > 0$, `minPowSemiOverlap p` is an overlap function on $[0, 1]$. -/
theorem isOverlap_minPowSemiOverlap {p : ℝ} (hp : 0 < p) : IsOverlap (minPowSemiOverlap p) := by
  refine isOverlap_iff.mpr ⟨fun u v ↦ Subtype.ext (by simp [hp, min_comm]), fun u v ↦ ?_,
    fun u v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, ?_⟩
  · rw [Subtype.ext_iff, coe_minPowSemiOverlap_of_pos hp, Set.Icc.coe_zero, coe_mul_eq_zero_iff']
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases min_choice ((u : ℝ) ^ p) ((v : ℝ) ^ p) with hmu | hmv
      · exact Or.inl <| Subtype.ext <|
          (Real.rpow_eq_zero_iff_of_nonneg (nonneg u)).mp (hmu.symm.trans h) |>.1
      · exact Or.inr <| Subtype.ext <|
          (Real.rpow_eq_zero_iff_of_nonneg (nonneg v)).mp (hmv.symm.trans h) |>.1
    · rcases h with rfl | rfl
      · simp [Real.zero_rpow hp.ne', Real.rpow_nonneg (nonneg v) p]
      · simp [Real.zero_rpow hp.ne', Real.rpow_nonneg (nonneg u) p]
  · rw [Subtype.ext_iff, coe_minPowSemiOverlap_of_pos hp, Set.Icc.coe_one, coe_mul_eq_one_iff']
    refine ⟨fun h ↦ ⟨Subtype.ext (le_antisymm (le_one u) ?_),
      Subtype.ext (le_antisymm (le_one v) ?_)⟩,
      fun ⟨hu, hv⟩ ↦ by rw [hu, hv, Set.Icc.coe_one, Real.one_rpow, min_self]⟩
    · by_contra hlt
      exact not_lt_of_ge ((h.symm.trans_le (min_le_left _ _)))
        (Real.rpow_lt_one (nonneg u) (lt_of_not_ge hlt) hp)
    · by_contra hlt
      exact not_lt_of_ge ((h.symm.trans_le (min_le_right _ _)))
        (Real.rpow_lt_one (nonneg v) (lt_of_not_ge hlt) hp)
  · rw [← Subtype.coe_le_coe, coe_minPowSemiOverlap_of_pos hp, coe_minPowSemiOverlap_of_pos hp]
    exact min_le_min (Real.rpow_le_rpow (nonneg u₁) hu hp.le)
      (Real.rpow_le_rpow (nonneg v₁) hv hp.le)
  · have heq : (fun q : I × I ↦ minPowSemiOverlap p q.1 q.2) =
        fun q : I × I ↦ ⟨min ((q.1 : ℝ) ^ p) ((q.2 : ℝ) ^ p),
          (coe_minPowSemiOverlap_of_pos hp q.1 q.2) ▸ (minPowSemiOverlap p q.1 q.2).2⟩ :=
      funext fun q ↦ Subtype.ext (coe_minPowSemiOverlap_of_pos hp q.1 q.2)
    rw [heq]
    exact Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le).min
        ((continuous_subtype_val.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp.le)) _

/-- For every $p > 0$, `minPowSemiOverlap p` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_minPowSemiOverlap {p : ℝ} (hp : 0 < p) :
    IsSemiOverlap (minPowSemiOverlap p) :=
  (isOverlap_minPowSemiOverlap hp).isSemiOverlap

/-- Closed-form evaluation of `residualImplication (minPowSemiOverlap p)` for $p > 0$: equal to $1$
when $u^p \le v$ and $v^{1/p}$ when $u^p > v$. -/
theorem coe_residualImplication_minPowSemiOverlap {p : ℝ} (hp : 0 < p) (u v : I)
    [Decidable ((u : ℝ) ^ p ≤ v)] :
    (residualImplication (minPowSemiOverlap p) u v : ℝ) =
      if (u : ℝ) ^ p ≤ v then 1 else (v : ℝ) ^ (1 / p) := by
  split_ifs with hle
  · have h1 : minPowSemiOverlap p u 1 ≤ v := Subtype.coe_le_coe.mp (by
      rw [coe_minPowSemiOverlap_of_pos hp, Set.Icc.coe_one, Real.one_rpow,
        min_eq_left (Real.rpow_le_one (nonneg u) (le_one u) hp.le)]
      exact hle)
    rw [residualImplication_eq_one_of_apply_one_le h1, Set.Icc.coe_one]
  · push Not at hle
    have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp
    let r : I := ⟨(v : ℝ) ^ (1 / p), Real.rpow_nonneg (nonneg v) _,
      Real.rpow_le_one (nonneg v) (le_one v) hinv_pos.le⟩
    suffices residualImplication (minPowSemiOverlap p) u v = r by rw [this]
    refine residualImplication_eq_of_isSemiOverlap (isSemiOverlap_minPowSemiOverlap hp) ?_ ?_
    · rw [← Subtype.coe_le_coe, coe_minPowSemiOverlap_of_pos hp]
      have hrp : (r : ℝ) ^ p = v := by
        dsimp [r]
        rw [← Real.rpow_mul (nonneg v), one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hrp]; exact min_le_right _ _
    · intro w hw
      rw [← Subtype.coe_le_coe, coe_minPowSemiOverlap_of_pos hp] at hw
      have hwp : (w : ℝ) ^ p ≤ v := (min_le_iff.mp hw).resolve_left hle.not_ge
      rw [← Subtype.coe_le_coe]
      calc (w : ℝ) = ((w : ℝ) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (nonneg w), mul_one_div_cancel hp.ne', Real.rpow_one]
        _ ≤ (v : ℝ) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (nonneg w) p) hwp hinv_pos.le

/-! #### Row (2): Cutoff-minimum semi-overlap $SO_a$ -/

/-- Closed-form evaluation of `residualImplication (cutoffMinSemiOverlap a)` for $a \in [0, 1]$:
equal to $1$ when $u \le v$ and $\max(a - u, v)$ when $u > v$. -/
theorem coe_residualImplication_cutoffMinSemiOverlap (a u v : I) [Decidable (u ≤ v)] :
    (residualImplication (cutoffMinSemiOverlap a) u v : ℝ) =
      if u ≤ v then 1 else max ((a : ℝ) - u) v := by
  classical
  split_ifs with huv
  · have h1 : cutoffMinSemiOverlap a u 1 ≤ v := by
      rw [cutoffMinSemiOverlap_apply]
      split_ifs
      · exact nonneg v
      · exact (min_le_left u 1).trans huv
    rw [residualImplication_eq_one_of_apply_one_le h1, Set.Icc.coe_one]
  · have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge huv)
    let r : I := ⟨max ((a : ℝ) - u) v, (nonneg v).trans (le_max_right _ _),
      max_le (by linarith [le_one a, nonneg u]) (le_one v)⟩
    suffices residualImplication (cutoffMinSemiOverlap a) u v = r by rw [this]
    refine residualImplication_eq_of_isSemiOverlap (isSemiOverlap_cutoffMinSemiOverlap a) ?_ ?_
    · rw [cutoffMinSemiOverlap_apply]
      split_ifs with hsum
      · exact nonneg v
      · have hrv : r = v := Subtype.ext <| max_eq_right <| by
          by_contra hlt
          have hsum' : (u : ℝ) + max ((a : ℝ) - u) v ≤ a := by
            rw [max_eq_left (not_le.mp hlt).le]; linarith
          exact hsum hsum'
        rw [hrv]; exact min_le_right u v
    · intro w hw
      rw [cutoffMinSemiOverlap_apply] at hw
      rw [← Subtype.coe_le_coe]; dsimp [r]
      split_ifs at hw with hsum
      · exact ( (by linarith : (w : ℝ) ≤ (a : ℝ) - u) ).trans (le_max_left _ _)
      · have hwv : w ≤ v := (min_le_iff.mp hw).resolve_left huv
        exact (Subtype.coe_le_coe.mpr hwv).trans (le_max_right _ _)

/-! #### Row (3): Cutoff-product semi-overlap -/

/-- Closed-form evaluation of `residualImplication cutoffProdSemiOverlap`: equal to $1$ when
$u \le v$ and $\max(1 - u, v / u)$ when $u > v$ (where $u > v \ge 0$ guarantees $u > 0$). -/
theorem coe_residualImplication_cutoffProdSemiOverlap (u v : I) [Decidable (u ≤ v)] :
    (residualImplication cutoffProdSemiOverlap u v : ℝ) =
      if u ≤ v then 1 else max (1 - (u : ℝ)) ((v : ℝ) / u) := by
  classical
  split_ifs with huv
  · have h1 : cutoffProdSemiOverlap u 1 ≤ v := by
      rw [cutoffProdSemiOverlap_apply]
      split_ifs
      · exact nonneg v
      · simpa only [mul_one] using huv
    rw [residualImplication_eq_one_of_apply_one_le h1, Set.Icc.coe_one]
  · have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge huv)
    have hu_pos : (0 : ℝ) < u := (nonneg v).trans_lt hvu
    let r : I := ⟨max (1 - (u : ℝ)) ((v : ℝ) / u),
      (sub_nonneg.mpr (le_one u)).trans (le_max_left _ _),
      max_le (by linarith [nonneg u]) (div_le_one_of_le₀ hvu.le hu_pos.le)⟩
    suffices residualImplication cutoffProdSemiOverlap u v = r by rw [this]
    refine residualImplication_eq_of_isSemiOverlap isSemiOverlap_cutoffProdSemiOverlap ?_ ?_
    · rw [cutoffProdSemiOverlap_apply]
      split_ifs with hsum
      · exact nonneg v
      · rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]
        have hrv : (r : ℝ) = (v : ℝ) / u := max_eq_right <| by
          by_contra hlt
          have hsum' : (u : ℝ) + max (1 - (u : ℝ)) ((v : ℝ) / u) ≤ 1 := by
            rw [max_eq_left (not_le.mp hlt).le]; linarith
          exact hsum hsum'
        rw [hrv, mul_div_cancel₀ _ hu_pos.ne']
    · intro w hw
      rw [cutoffProdSemiOverlap_apply] at hw
      rw [← Subtype.coe_le_coe]; dsimp [r]
      split_ifs at hw with hsum
      · exact (by linarith : (w : ℝ) ≤ 1 - u).trans (le_max_left _ _)
      · have hmul : (u : ℝ) * w ≤ v := Subtype.coe_le_coe.mpr hw
        exact ((le_div_iff₀' hu_pos).mpr hmul).trans (le_max_right _ _)

/-! #### Row (4): Harmonic overlap function, discrepancy counterexamples, and exact residual -/

/-- Harmonic overlap function on $[0, 1]$, equal to $0$ when $u + v = 0$ and $\frac{2 u v}{u + v}$
otherwise. -/
noncomputable def harmonicSemiOverlap (u v : I) : I :=
  if h : (u : ℝ) + v = 0 then 0
  else
    have hpos : 0 < (u : ℝ) + v := lt_of_le_of_ne (add_nonneg (nonneg u) (nonneg v)) (Ne.symm h)
    ⟨2 * (u : ℝ) * v / ((u : ℝ) + v),
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (nonneg u)) (nonneg v)) hpos.le,
      div_le_one_of_le₀ (by nlinarith [nonneg u, nonneg v, le_one u, le_one v]) hpos.le⟩

lemma harmonicSemiOverlap_def :
    harmonicSemiOverlap = fun (u v : I) ↦ if h : (u : ℝ) + v = 0 then (0 : I)
      else
        ⟨2 * (u : ℝ) * v / ((u : ℝ) + v),
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two (nonneg u)) (nonneg v))
            (lt_of_le_of_ne (add_nonneg (nonneg u) (nonneg v)) (Ne.symm h)).le,
          div_le_one_of_le₀ (by nlinarith [nonneg u, nonneg v, le_one u, le_one v])
            (lt_of_le_of_ne (add_nonneg (nonneg u) (nonneg v)) (Ne.symm h)).le⟩ := rfl

/-- Real evaluation of `harmonicSemiOverlap u v`: $0$ when $u + v = 0$ and $2 u v / (u + v)$
otherwise. -/
@[simp, grind =] lemma coe_harmonicSemiOverlap (u v : I) [Decidable ((u : ℝ) + v = 0)] :
    (harmonicSemiOverlap u v : ℝ) =
      if (u : ℝ) + v = 0 then 0 else 2 * (u : ℝ) * v / ((u : ℝ) + v) := by
  dsimp only [harmonicSemiOverlap]; split_ifs <;> rfl

/-- `harmonicSemiOverlap` is an overlap function on $[0, 1]$. -/
theorem isOverlap_harmonicSemiOverlap : IsOverlap harmonicSemiOverlap := by
  refine isOverlap_iff.mpr ⟨fun u v ↦ Subtype.ext ?_, fun u v ↦ ?_, fun u v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, ?_⟩
  · simp only [coe_harmonicSemiOverlap, add_comm (u : ℝ) v]
    ring_nf
  · rw [Subtype.ext_iff, coe_harmonicSemiOverlap, Set.Icc.coe_zero]
    split_ifs with hsum
    · have hu0 : (u : ℝ) = 0 := by linarith [nonneg u, nonneg v]
      simp [hu0]
    · have hpos : 0 < (u : ℝ) + v :=
        lt_of_le_of_ne (add_nonneg (nonneg u) (nonneg v)) (Ne.symm hsum)
      rw [div_eq_zero_iff, or_iff_left hpos.ne']
      exact ⟨fun h ↦ by linarith, fun h ↦ by linear_combination 2 * h⟩
  · rw [Subtype.ext_iff, coe_harmonicSemiOverlap, Set.Icc.coe_one]
    split_ifs with hsum
    · have hu0 : (u : ℝ) = 0 := by linarith [nonneg u, nonneg v]
      simp [hu0]
    · have hpos : 0 < (u : ℝ) + v :=
        lt_of_le_of_ne (add_nonneg (nonneg u) (nonneg v)) (Ne.symm hsum)
      rw [div_eq_iff hpos.ne', one_mul]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hu1 : (u : ℝ) = 1 := by
          by_contra hne
          have hlt : (u : ℝ) < 1 := lt_of_le_of_ne (le_one u) hne
          by_cases hv0 : (v : ℝ) = 0
          · rw [hv0] at h hpos; linarith
          · have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne (nonneg v) (Ne.symm hv0)
            have hstrict : 0 < (v : ℝ) * (1 - u) := mul_pos hv_pos (sub_pos.mpr hlt)
            have hnn : 0 ≤ (u : ℝ) * (1 - v) := mul_nonneg (nonneg u) (sub_nonneg.mpr (le_one v))
            linarith
        rw [hu1] at h
        have hv1 : (v : ℝ) = 1 := by linarith
        rw [hu1, hv1, mul_one]
      · rcases coe_mul_eq_one_iff'.mp h with ⟨rfl, rfl⟩; norm_num
  · rw [← Subtype.coe_le_coe, coe_harmonicSemiOverlap, coe_harmonicSemiOverlap]
    have hu' : (u₁ : ℝ) ≤ u₂ := hu
    have hv' : (v₁ : ℝ) ≤ v₂ := hv
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (nonneg u₂)) (nonneg v₂))
        (add_nonneg (nonneg u₂) (nonneg v₂))
    · exact False.elim (h₁ (by linarith [nonneg u₁, nonneg v₁]))
    · have hp₁ : 0 < (u₁ : ℝ) + v₁ :=
        lt_of_le_of_ne (add_nonneg (nonneg u₁) (nonneg v₁)) (Ne.symm h₁)
      have hp₂ : 0 < (u₂ : ℝ) + v₂ := by linarith
      rw [div_le_div_iff₀ hp₁ hp₂]
      have hdiff : 2 * (u₂ : ℝ) * v₂ * ((u₁ : ℝ) + v₁) - 2 * (u₁ : ℝ) * v₁ * ((u₂ : ℝ) + v₂) =
          2 * (u₁ : ℝ) * u₂ * ((v₂ : ℝ) - v₁) + 2 * (v₁ : ℝ) * v₂ * ((u₂ : ℝ) - u₁) := by ring
      have hterm1 : 0 ≤ 2 * (u₁ : ℝ) * u₂ * ((v₂ : ℝ) - v₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (nonneg u₁)) (nonneg u₂))
          (sub_nonneg.mpr hv')
      have hterm2 : 0 ≤ 2 * (v₁ : ℝ) * v₂ * ((u₂ : ℝ) - u₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (nonneg v₁)) (nonneg v₂))
          (sub_nonneg.mpr hu')
      linarith
  · rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    by_cases hp : (p.1 : ℝ) + p.2 = 0
    · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
      have hp1 : (p.1 : ℝ) = 0 := by linarith [nonneg p.1, nonneg p.2]
      have hp2 : (p.2 : ℝ) = 0 := by linarith [nonneg p.1, nonneg p.2]
      have hq1 : (q.1 : ℝ) < ε / 2 := by
        have hd : |(q.1 : ℝ) - p.1| < ε / 2 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hq
        linarith [(abs_lt.mp hd).2]
      have hq2 : (q.2 : ℝ) < ε / 2 := by
        have hd : |(q.2 : ℝ) - p.2| < ε / 2 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_right _ _).trans_lt hq
        linarith [(abs_lt.mp hd).2]
      have hgq_le : (harmonicSemiOverlap q.1 q.2 : ℝ) ≤ (q.1 : ℝ) + q.2 := by
        rw [coe_harmonicSemiOverlap]
        split_ifs with hq0
        · linarith
        · have hqpos : 0 < (q.1 : ℝ) + q.2 :=
            lt_of_le_of_ne (add_nonneg (nonneg q.1) (nonneg q.2)) (Ne.symm hq0)
          exact (div_le_iff₀ hqpos).mpr (by nlinarith [sq_nonneg (q.1 : ℝ), sq_nonneg (q.2 : ℝ)])
      have hgp : (harmonicSemiOverlap p.1 p.2 : ℝ) = 0 := by
        rw [coe_harmonicSemiOverlap, ite_eq_left hp]
      dsimp only [Function.comp_apply]
      rw [Real.dist_eq, hgp, sub_zero, abs_of_nonneg (nonneg _)]
      linarith
    · have hsum_cont : Continuous (fun q : I × I ↦ (q.1 : ℝ) + q.2) :=
        (continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd)
      have hquot : ContinuousAt
          (fun q : I × I ↦ 2 * (q.1 : ℝ) * q.2 / ((q.1 : ℝ) + q.2)) p :=
        (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)).continuousAt).div
          hsum_cont.continuousAt hp
      refine hquot.congr_of_eventuallyEq ?_
      filter_upwards [(hsum_cont.isOpen_preimage {0}ᶜ isOpen_compl_singleton).mem_nhds hp]
        with q hq
      have hq_ne : (q.1 : ℝ) + q.2 ≠ 0 := hq
      dsimp only [Function.comp_apply]
      rw [coe_harmonicSemiOverlap, ite_eq_right hq_ne]

/-- `harmonicSemiOverlap` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_harmonicSemiOverlap : IsSemiOverlap harmonicSemiOverlap :=
  isOverlap_harmonicSemiOverlap.isSemiOverlap

/-- `harmonicSemiOverlap` is an inflationary semi-overlap function on $[0, 1]$. -/
theorem isInflationarySemiOverlap_harmonicSemiOverlap :
    IsInflationarySemiOverlap harmonicSemiOverlap := by
  refine ⟨isSemiOverlap_harmonicSemiOverlap, fun u ↦ Subtype.coe_le_coe.mp ?_⟩
  have hne : (u : ℝ) + (1 : I) ≠ 0 := by rw [Set.Icc.coe_one]; linarith [nonneg u]
  have hpos : 0 < (u : ℝ) + (1 : I) := by rw [Set.Icc.coe_one]; linarith [nonneg u]
  rw [coe_harmonicSemiOverlap, ite_eq_right hne, le_div_iff₀ hpos]
  rw [Set.Icc.coe_one]; nlinarith [nonneg u, le_one u]

/-- Real-valued piecewise expression $\begin{cases} 1, & u = 0, \\ \max(0, \frac{u v}{2 u - v}),
& u \ne 0 \end{cases}$ printed for the harmonic overlap residual. -/
noncomputable def table1Row4PrintedResid (u v : ℝ) : ℝ :=
  if u = 0 then 1 else max 0 (u * v / (2 * u - v))

lemma table1Row4PrintedResid_def :
    table1Row4PrintedResid = fun u v ↦ if u = 0 then 1 else max 0 (u * v / (2 * u - v)) := rfl

@[simp, grind =] lemma table1Row4PrintedResid_apply (u v : ℝ) [Decidable (u = 0)] :
    table1Row4PrintedResid u v = if u = 0 then 1 else max 0 (u * v / (2 * u - v)) := by
  dsimp only [table1Row4PrintedResid]; split_ifs <;> rfl

/-- When $2 u > (u + 1) v$ for $u, v \in [0, 1]$, the denominator $2 u - v$ is strictly positive. -/
theorem harmonicSemiOverlap_resid_denom_pos {u v : I}
    (h : ¬ 2 * (u : ℝ) ≤ ((u : ℝ) + 1) * v) : 0 < 2 * (u : ℝ) - v := by
  nlinarith [nonneg u, nonneg v]

/-- Exact closed-form evaluation of `residualImplication harmonicSemiOverlap`: equal to $1$ when
$2 u \le (u + 1) v$ and $\frac{u v}{2 u - v}$ when $2 u > (u + 1) v$. -/
theorem coe_residualImplication_harmonicSemiOverlap (u v : I)
    [Decidable (2 * (u : ℝ) ≤ ((u : ℝ) + 1) * v)] :
    (residualImplication harmonicSemiOverlap u v : ℝ) =
      if 2 * (u : ℝ) ≤ ((u : ℝ) + 1) * v then 1 else ((u : ℝ) * v) / (2 * (u : ℝ) - v) := by
  split_ifs with hle
  · have h1 : harmonicSemiOverlap u 1 ≤ v := Subtype.coe_le_coe.mp (by
      have hne : (u : ℝ) + (1 : I) ≠ 0 := by rw [Set.Icc.coe_one]; linarith [nonneg u]
      have hpos : 0 < (u : ℝ) + (1 : I) := by rw [Set.Icc.coe_one]; linarith [nonneg u]
      rw [coe_harmonicSemiOverlap, ite_eq_right hne, div_le_iff₀ hpos, Set.Icc.coe_one]
      linarith)
    rw [residualImplication_eq_one_of_apply_one_le h1, Set.Icc.coe_one]
  · have hden : 0 < 2 * (u : ℝ) - v := harmonicSemiOverlap_resid_denom_pos hle
    have hu_pos : 0 < (u : ℝ) := by
      by_contra hu0
      have hu_eq : (u : ℝ) = 0 := le_antisymm (not_lt.mp hu0) (nonneg u)
      exact hle (by rw [hu_eq]; linarith [nonneg v])
    let r : I := ⟨((u : ℝ) * v) / (2 * (u : ℝ) - v),
      div_nonneg (mul_nonneg (nonneg u) (nonneg v)) hden.le,
      div_le_one_of_le₀ (by linarith) hden.le⟩
    have hiff : ∀ w : I, harmonicSemiOverlap u w ≤ v ↔ w ≤ r := fun w ↦ by
      have hsum_pos : 0 < (u : ℝ) + w := add_pos_of_pos_of_nonneg hu_pos (nonneg w)
      rw [← Subtype.coe_le_coe, coe_harmonicSemiOverlap, ite_eq_right hsum_pos.ne',
        div_le_iff₀ hsum_pos, ← Subtype.coe_le_coe]
      dsimp [r]
      rw [le_div_iff₀ hden]
      exact ⟨fun hw ↦ by linarith, fun hw ↦ by linarith⟩
    suffices residualImplication harmonicSemiOverlap u v = r by rw [this]
    exact residualImplication_eq_of_isSemiOverlap isSemiOverlap_harmonicSemiOverlap
      ((hiff r).mpr le_rfl) fun w hw ↦ (hiff w).mp hw

/-- At $(u, v) = (1/4, 3/4)$ (where $2 u - v = -1/4 \ne 0$), `table1Row4PrintedResid` evaluates to
$0$. -/
theorem table1Row4PrintedResid_quarter_threeQuarters :
    table1Row4PrintedResid (quarterUnitInterval : ℝ) (threeQuartersUnitInterval : ℝ) = 0 := by
  rw [table1Row4PrintedResid_apply, coe_quarterUnitInterval, coe_threeQuartersUnitInterval]
  norm_num

/-- At $(u, v) = (1/4, 3/4)$, `residualImplication harmonicSemiOverlap` evaluates to $1$. -/
theorem coe_residualImplication_harmonicSemiOverlap_quarter_threeQuarters :
    (residualImplication harmonicSemiOverlap
      quarterUnitInterval threeQuartersUnitInterval : ℝ) = 1 := by
  rw [coe_residualImplication_harmonicSemiOverlap, coe_quarterUnitInterval,
    coe_threeQuartersUnitInterval]
  norm_num

/-- At $(u, v) = (1/4, 3/4)$ (where $2 u - v = -1/4 \ne 0$), `table1Row4PrintedResid` evaluates to
$0$ whereas `residualImplication harmonicSemiOverlap` evaluates to $1$. -/
theorem table1Row4PrintedResid_ne_residualImplication :
    table1Row4PrintedResid (quarterUnitInterval : ℝ) (threeQuartersUnitInterval : ℝ) ≠
      (residualImplication harmonicSemiOverlap
        quarterUnitInterval threeQuartersUnitInterval : ℝ) := by
  rw [table1Row4PrintedResid_quarter_threeQuarters,
    coe_residualImplication_harmonicSemiOverlap_quarter_threeQuarters]
  norm_num

/-- At $(u, v) = (1/2, 3/4)$ (where $2 u - v = 1/4 > 0$), `table1Row4PrintedResid` evaluates to
$3 / 2$. -/
theorem table1Row4PrintedResid_half_threeQuarters :
    table1Row4PrintedResid (halfUnitInterval : ℝ) (threeQuartersUnitInterval : ℝ) = 3 / 2 := by
  rw [table1Row4PrintedResid_apply, coe_halfUnitInterval, coe_threeQuartersUnitInterval]
  norm_num

/-- At $(u, v) = (1/2, 3/4)$ (where $2 u - v = 1/4 > 0$), `table1Row4PrintedResid` evaluates to
$3 / 2$ and lies outside $[0, 1]$. -/
theorem table1Row4PrintedResid_notMem_Icc :
    table1Row4PrintedResid (halfUnitInterval : ℝ) (threeQuartersUnitInterval : ℝ) ∉
      Set.Icc (0 : ℝ) 1 := by
  rw [table1Row4PrintedResid_half_threeQuarters]
  norm_num

/-! #### Row (5): Łukasiewicz t-norm -/

/-- The Łukasiewicz t-norm is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_lukasiewicz : IsSemiOverlap _root_.TNorm.lukasiewicz :=
  isGeneralOverlap_lukasiewicz.isSemiOverlap

/-- Closed-form evaluation of `residualImplication TNorm.lukasiewicz`: equal to $1$ when $u \le v$
and $v - u + 1$ when $u > v$. -/
theorem coe_residualImplication_lukasiewicz (u v : I) [Decidable (u ≤ v)] :
    (residualImplication _root_.TNorm.lukasiewicz u v : ℝ) =
      if u ≤ v then 1 else (v : ℝ) - u + 1 := by
  rw [← _root_.TNorm.resid_eq_residualImplication, _root_.TNorm.resid_lukasiewicz,
    coe_lukasiewiczImplication]
  split_ifs with huv
  · exact min_eq_left (by linarith [Subtype.coe_le_coe.mpr huv])
  · have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge huv)
    rw [min_eq_right (by linarith)]; ring

/-! #### Row (6): Hamacher parameter-$0$ general overlap -/

/-- Whenever $(u, v) \ne (0, 0)$ in $[0, 1]^2$, the denominator $u + v - u v$ is strictly
positive. -/
theorem hamacherZeroSemiOverlap_denom_pos {u v : I} (h : ¬ (u = 0 ∧ v = 0)) :
    0 < (u : ℝ) + v - (u : ℝ) * v := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := fun hu ↦ h ⟨hu, hv⟩
    have hu_pos : (0 : ℝ) < u := Subtype.coe_lt_coe.mpr (unitInterval.pos_iff_ne_zero.mpr hu)
    rw [hv, Set.Icc.coe_zero]; linarith
  · have hv_pos : (0 : ℝ) < v := Subtype.coe_lt_coe.mpr (unitInterval.pos_iff_ne_zero.mpr hv)
    have hprod : 0 ≤ (u : ℝ) * (1 - v) := mul_nonneg (nonneg u) (sub_nonneg.mpr (le_one v))
    linarith

/-- Hamacher parameter-$0$ general overlap function on $[0, 1]$, equal to $0$ at $(0, 0)$ and
$\max\left(\frac{u + v - 1}{u + v - u v}, 0\right)$ elsewhere. -/
noncomputable def hamacherZeroSemiOverlap (u v : I) : I :=
  if h : u = 0 ∧ v = 0 then 0
  else
    have hden : 0 < (u : ℝ) + v - (u : ℝ) * v := hamacherZeroSemiOverlap_denom_pos h
    ⟨max (((u : ℝ) + v - 1) / ((u : ℝ) + v - (u : ℝ) * v)) 0,
      le_max_right _ _,
      max_le (div_le_one_of_le₀
        (by nlinarith [nonneg u, nonneg v, le_one u, le_one v]) hden.le) zero_le_one⟩

lemma hamacherZeroSemiOverlap_def :
    hamacherZeroSemiOverlap = fun u v ↦ if h : u = 0 ∧ v = 0 then 0
      else
        ⟨max (((u : ℝ) + v - 1) / ((u : ℝ) + v - (u : ℝ) * v)) 0,
          le_max_right _ _,
          max_le (div_le_one_of_le₀
            (by nlinarith [nonneg u, nonneg v, le_one u, le_one v])
            (hamacherZeroSemiOverlap_denom_pos h).le) zero_le_one⟩ := rfl

/-- Real evaluation of `hamacherZeroSemiOverlap u v`: $0$ at $(0, 0)$ and
$\max\left(\frac{u + v - 1}{u + v - u v}, 0\right)$ otherwise. -/
@[simp, grind =] lemma coe_hamacherZeroSemiOverlap (u v : I) [Decidable (u = 0 ∧ v = 0)] :
    (hamacherZeroSemiOverlap u v : ℝ) =
      if u = 0 ∧ v = 0 then 0
      else max (((u : ℝ) + v - 1) / ((u : ℝ) + v - (u : ℝ) * v)) 0 := by
  dsimp only [hamacherZeroSemiOverlap]; split_ifs <;> rfl

/-- Real expression for `hamacherZeroSemiOverlap` away from $(0, 0)$:
$\max\left(\frac{u + v - 1}{u + v - u v}, 0\right)$. -/
theorem coe_hamacherZeroSemiOverlap_eq_max {u v : I} (h : ¬ (u = 0 ∧ v = 0)) :
    (hamacherZeroSemiOverlap u v : ℝ) =
      max (((u : ℝ) + v - 1) / ((u : ℝ) + v - (u : ℝ) * v)) 0 := by
  classical
  rw [coe_hamacherZeroSemiOverlap, ite_eq_right h]

/-- `hamacherZeroSemiOverlap` is a binary general overlap function on $[0, 1]$. -/
theorem isGeneralOverlap_hamacherZeroSemiOverlap : IsGeneralOverlap hamacherZeroSemiOverlap := by
  classical
  refine isGeneralOverlap_iff.mpr ⟨fun u v ↦ Subtype.ext ?_, fun u v h0 ↦ Subtype.ext ?_,
    fun u v h1 ↦ Subtype.ext ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, ?_⟩
  · by_cases h : u = 0 ∧ v = 0
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rw [coe_hamacherZeroSemiOverlap_eq_max h,
        coe_hamacherZeroSemiOverlap_eq_max (fun ⟨hv, hu⟩ ↦ h ⟨hu, hv⟩),
        add_comm (u : ℝ) v, mul_comm (u : ℝ) v]
  · rw [coe_hamacherZeroSemiOverlap, Set.Icc.coe_zero]
    split_ifs with h00
    · rfl
    · have hden : 0 < (u : ℝ) + v - (u : ℝ) * v := hamacherZeroSemiOverlap_denom_pos h00
      refine max_eq_right (div_nonpos_of_nonpos_of_nonneg ?_ hden.le)
      rcases coe_mul_eq_zero_iff'.mp h0 with rfl | rfl
      · rw [Set.Icc.coe_zero]; linarith [le_one v]
      · rw [Set.Icc.coe_zero]; linarith [le_one u]
  · rcases coe_mul_eq_one_iff'.mp h1 with ⟨rfl, rfl⟩
    rw [coe_hamacherZeroSemiOverlap_eq_max (fun ⟨h, _⟩ ↦ one_ne_zero h), Set.Icc.coe_one]
    norm_num
  · rw [← Subtype.coe_le_coe, coe_hamacherZeroSemiOverlap, coe_hamacherZeroSemiOverlap]
    have hu' : (u₁ : ℝ) ≤ u₂ := hu
    have hv' : (v₁ : ℝ) ≤ v₂ := hv
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact le_max_right _ _
    · rcases h₂ with ⟨rfl, rfl⟩
      exact absurd ⟨le_antisymm hu (nonneg _), le_antisymm hv (nonneg _)⟩ h₁
    · refine max_le_max ?_ le_rfl
      have hd₁ : 0 < (u₁ : ℝ) + v₁ - (u₁ : ℝ) * v₁ := hamacherZeroSemiOverlap_denom_pos h₁
      have hd₂ : 0 < (u₂ : ℝ) + v₂ - (u₂ : ℝ) * v₂ := hamacherZeroSemiOverlap_denom_pos h₂
      rw [div_le_div_iff₀ hd₁ hd₂]
      have hident :
          ((u₂ : ℝ) + v₂ - 1) * ((u₁ : ℝ) + v₁ - (u₁ : ℝ) * v₁) -
            ((u₁ : ℝ) + v₁ - 1) * ((u₂ : ℝ) + v₂ - (u₂ : ℝ) * v₂) =
          ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) + (1 - v₁) * (1 - v₂)) +
            ((v₂ : ℝ) - v₁) * ((u₁ : ℝ) + (1 - u₁) * (1 - u₂)) := by ring
      have ht₁ : 0 ≤ ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) + (1 - v₁) * (1 - v₂)) :=
        mul_nonneg (sub_nonneg.mpr hu')
          (add_nonneg (nonneg v₂) (mul_nonneg (sub_nonneg.mpr (le_one v₁))
            (sub_nonneg.mpr (le_one v₂))))
      have ht₂ : 0 ≤ ((v₂ : ℝ) - v₁) * ((u₁ : ℝ) + (1 - u₁) * (1 - u₂)) :=
        mul_nonneg (sub_nonneg.mpr hv')
          (add_nonneg (nonneg u₁) (mul_nonneg (sub_nonneg.mpr (le_one u₁))
            (sub_nonneg.mpr (le_one u₂))))
      linarith
  · rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    by_cases hp : p.1 = 0 ∧ p.2 = 0
    · refine (continuousAt_const (x := p) (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
      have hq_dist : dist q p < 1 / 2 := hq
      have hq1 : (q.1 : ℝ) < 1 / 2 := by
        have hd : |(q.1 : ℝ) - p.1| < 1 / 2 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hq_dist
        have hp1 : (p.1 : ℝ) = 0 := by rw [hp.1, Set.Icc.coe_zero]
        linarith [(abs_lt.mp hd).2]
      have hq2 : (q.2 : ℝ) < 1 / 2 := by
        have hd : |(q.2 : ℝ) - p.2| < 1 / 2 := by
          simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_right _ _).trans_lt hq_dist
        have hp2 : (p.2 : ℝ) = 0 := by rw [hp.2, Set.Icc.coe_zero]
        linarith [(abs_lt.mp hd).2]
      dsimp only [Function.comp_apply]
      rw [coe_hamacherZeroSemiOverlap]
      split_ifs with hq0
      · rfl
      · exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (hamacherZeroSemiOverlap_denom_pos hq0).le)
    · have hnum : Continuous (fun q : I × I ↦ (q.1 : ℝ) + q.2 - 1) :=
        ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd)).sub continuous_const
      have hden : Continuous (fun q : I × I ↦ (q.1 : ℝ) + q.2 - (q.1 : ℝ) * q.2) :=
        ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd)).sub
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd))
      have hcont : ContinuousAt
          (fun q : I × I ↦ max (((q.1 : ℝ) + q.2 - 1) / ((q.1 : ℝ) + q.2 - (q.1 : ℝ) * q.2)) 0)
          p :=
        (hnum.continuousAt.div hden.continuousAt
          (hamacherZeroSemiOverlap_denom_pos hp).ne').max continuousAt_const
      refine hcont.congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : I × I | (q.1 : ℝ) + q.2 - (q.1 : ℝ) * q.2 ≠ 0} :=
        (isOpen_ne (x := (0 : ℝ))).preimage hden
      filter_upwards [hopen.mem_nhds (hamacherZeroSemiOverlap_denom_pos hp).ne'] with q hq
      have hq' : (q.1 : ℝ) + q.2 - (q.1 : ℝ) * q.2 ≠ 0 := hq
      have hq0 : ¬ (q.1 = 0 ∧ q.2 = 0) :=
        fun ⟨hq1, hq2⟩ ↦ hq' (by rw [hq1, hq2, Set.Icc.coe_zero]; norm_num)
      exact coe_hamacherZeroSemiOverlap_eq_max hq0

/-- `hamacherZeroSemiOverlap` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_hamacherZeroSemiOverlap : IsSemiOverlap hamacherZeroSemiOverlap :=
  isGeneralOverlap_hamacherZeroSemiOverlap.isSemiOverlap

/-- $1$ is a two-sided neutral element of `hamacherZeroSemiOverlap`. -/
theorem isNeutral_one_hamacherZeroSemiOverlap : IsNeutral hamacherZeroSemiOverlap 1 := by
  rw [isSemiOverlap_hamacherZeroSemiOverlap.isNeutral_one_iff]
  intro u; apply Subtype.ext
  rw [coe_hamacherZeroSemiOverlap_eq_max (fun ⟨_, h⟩ ↦ one_ne_zero h), Set.Icc.coe_one]
  have h1 : ((u : ℝ) + 1 - 1) / ((u : ℝ) + 1 - (u : ℝ) * 1) = (u : ℝ) := by ring
  rw [h1]; exact max_eq_left (nonneg u)

/-- Whenever $u > v$ in $[0, 1]$, the residual denominator $u v + 1 - v$ is strictly positive. -/
theorem hamacherZeroSemiOverlap_resid_denom_pos {u v : I} (h : ¬ u ≤ v) :
    0 < (u : ℝ) * v + 1 - v := by
  have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge h)
  nlinarith [nonneg u, nonneg v, le_one u]

/-- Closed-form evaluation of `residualImplication hamacherZeroSemiOverlap`: equal to $1$ when
$u \le v$ and $\frac{u v + 1 - u}{u v + 1 - v}$ when $u > v$. -/
theorem coe_residualImplication_hamacherZeroSemiOverlap (u v : I) [Decidable (u ≤ v)] :
    (residualImplication hamacherZeroSemiOverlap u v : ℝ) =
      if u ≤ v then 1 else ((u : ℝ) * v + 1 - u) / ((u : ℝ) * v + 1 - v) := by
  split_ifs with huv
  · have h1 : hamacherZeroSemiOverlap u 1 ≤ v := by
      rwa [isSemiOverlap_hamacherZeroSemiOverlap.isNeutral_one_iff.mp
        isNeutral_one_hamacherZeroSemiOverlap u]
    rw [residualImplication_eq_one_of_apply_one_le h1, Set.Icc.coe_one]
  · have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge huv)
    have hden : 0 < (u : ℝ) * v + 1 - v := hamacherZeroSemiOverlap_resid_denom_pos huv
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, Set.Icc.coe_zero] at hvu; exact not_lt_of_ge (nonneg v) hvu
    let r : I := ⟨((u : ℝ) * v + 1 - u) / ((u : ℝ) * v + 1 - v),
      div_nonneg (by nlinarith [nonneg u, nonneg v, le_one u]) hden.le,
      div_le_one_of_le₀ (by linarith) hden.le⟩
    have hiff : ∀ w : I, hamacherZeroSemiOverlap u w ≤ v ↔ w ≤ r := fun w ↦ by
      have hden_uw : 0 < (u : ℝ) + w - (u : ℝ) * w :=
        hamacherZeroSemiOverlap_denom_pos (not_and_of_not_left _ hu_ne)
      rw [← Subtype.coe_le_coe,
        coe_hamacherZeroSemiOverlap_eq_max (not_and_of_not_left _ hu_ne), max_le_iff,
        and_iff_left (nonneg v), div_le_iff₀ hden_uw, ← Subtype.coe_le_coe]
      dsimp [r]
      rw [le_div_iff₀ hden]
      exact ⟨fun hw ↦ by linarith, fun hw ↦ by linarith⟩
    suffices residualImplication hamacherZeroSemiOverlap u v = r by rw [this]
    exact residualImplication_eq_of_isSemiOverlap isSemiOverlap_hamacherZeroSemiOverlap
      ((hiff r).mpr le_rfl) fun w hw ↦ (hiff w).mp hw

/-! #### Row (7): Product t-norm -/

/-- The product t-norm is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_product : IsSemiOverlap _root_.TNorm.product :=
  isOverlap_product.isSemiOverlap

/-- Closed-form evaluation of `residualImplication TNorm.product`: equal to $1$ when $u \le v$ and
$v / u$ when $u > v$. -/
theorem coe_residualImplication_product (u v : I) [Decidable (u ≤ v)] :
    (residualImplication _root_.TNorm.product u v : ℝ) =
      if u ≤ v then 1 else (v : ℝ) / u := by
  rw [← _root_.TNorm.resid_eq_residualImplication, _root_.TNorm.resid_product]
  split_ifs with huv
  · by_cases hu0 : u = 0
    · rw [hu0, goguenImplication_zero_left, Set.Icc.coe_one]
    · have hu_pos : 0 < u := unitInterval.pos_iff_ne_zero.mpr hu0
      have hu_pos' : (0 : ℝ) < u := hu_pos
      rw [coe_goguenImplication_of_pos hu_pos]
      exact min_eq_right ((one_le_div hu_pos').mpr huv)
  · have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge huv)
    have hu_pos' : (0 : ℝ) < u := (nonneg v).trans_lt hvu
    have hu_pos : 0 < u := Subtype.coe_lt_coe.mp hu_pos'
    rw [coe_goguenImplication_of_pos hu_pos]
    exact min_eq_left (div_le_one_of_le₀ hvu.le hu_pos'.le)

/-! #### Row (8): Binary arithmetic mean, non-semi-overlap counterexamples, and clamped residual -/

/-- Binary arithmetic mean $A(u, v) = \frac{u + v}{2}$ on `unitInterval`. -/
noncomputable def arithMeanBinaryOp (u v : I) : I :=
  ⟨((u : ℝ) + v) / 2, by linarith [nonneg u, nonneg v], by linarith [le_one u, le_one v]⟩

lemma arithMeanBinaryOp_def :
    arithMeanBinaryOp = fun u v ↦
      ⟨((u : ℝ) + v) / 2, by linarith [nonneg u, nonneg v], by linarith [le_one u, le_one v]⟩ :=
  rfl

/-- Real evaluation `(arithMeanBinaryOp u v : ℝ) = (u + v) / 2`. -/
@[simp, grind =] lemma coe_arithMeanBinaryOp (u v : I) :
    (arithMeanBinaryOp u v : ℝ) = ((u : ℝ) + v) / 2 := rfl

/-- At $(1, 0)$, `arithMeanBinaryOp` evaluates to $1 / 2$ (`halfUnitInterval`). -/
@[simp, grind =] theorem arithMeanBinaryOp_one_zero :
    arithMeanBinaryOp 1 0 = halfUnitInterval :=
  Subtype.ext (by norm_num [coe_arithMeanBinaryOp, coe_halfUnitInterval])

/-- The arithmetic mean `arithMeanBinaryOp` is not a semi-overlap function, since $1 \cdot 0 = 0$
whereas `arithMeanBinaryOp 1 0 = 1/2 ≠ 0`. -/
theorem not_isSemiOverlap_arithMeanBinaryOp : ¬ IsSemiOverlap arithMeanBinaryOp :=
  fun hSO ↦ halfUnitInterval_ne_zero (arithMeanBinaryOp_one_zero.symm.trans (hSO.zero_right 1))

/-- The arithmetic mean `arithMeanBinaryOp` is not a fuzzy conjunction (`IsConjunctor`). -/
theorem not_isConjunctor_arithMeanBinaryOp : ¬ IsConjunctor arithMeanBinaryOp :=
  fun hC ↦ halfUnitInterval_ne_zero (arithMeanBinaryOp_one_zero.symm.trans
    (isConjunctor_iff_monotone_and_corners.mp hC).2.2.2.2)

/-- The arithmetic mean `arithMeanBinaryOp` does not form a residual adjoint pair with its residual
operator `residualImplication arithMeanBinaryOp`. -/
theorem not_isResidualAdjoint_arithMeanBinaryOp :
    ¬ IsResidualAdjoint arithMeanBinaryOp (residualImplication arithMeanBinaryOp) :=
  fun hadj ↦ halfUnitInterval_ne_zero (arithMeanBinaryOp_one_zero.symm.trans
    (isRightAnnihilator_iff.mp hadj.isRightAnnihilator_zero 1))

/-- Real-valued piecewise expression $\begin{cases} 1, & u \le 2 v - 1, \\ 2 v - u,
& \text{otherwise} \end{cases}$ printed for the arithmetic-mean residual. -/
noncomputable def table1Row8PrintedResid (u v : ℝ) : ℝ :=
  if u ≤ 2 * v - 1 then 1 else 2 * v - u

lemma table1Row8PrintedResid_def :
    table1Row8PrintedResid = fun u v ↦ if u ≤ 2 * v - 1 then 1 else 2 * v - u := rfl

@[simp, grind =] lemma table1Row8PrintedResid_apply (u v : ℝ) [Decidable (u ≤ 2 * v - 1)] :
    table1Row8PrintedResid u v = if u ≤ 2 * v - 1 then 1 else 2 * v - u := by
  dsimp only [table1Row8PrintedResid]; split_ifs <;> rfl

/-- At $(u, v) = (1, 1/4)$, `table1Row8PrintedResid` evaluates to $-1 / 2$. -/
theorem table1Row8PrintedResid_one_quarter :
    table1Row8PrintedResid 1 (quarterUnitInterval : ℝ) = -1 / 2 := by
  rw [table1Row8PrintedResid_apply, coe_quarterUnitInterval]
  norm_num

/-- At $(u, v) = (1, 1/4)$, `table1Row8PrintedResid` evaluates to $-1 / 2 \notin [0, 1]$. -/
theorem table1Row8PrintedResid_notMem_Icc :
    table1Row8PrintedResid 1 (quarterUnitInterval : ℝ) ∉ Set.Icc (0 : ℝ) 1 := by
  rw [table1Row8PrintedResid_one_quarter]
  norm_num

/-- Exact evaluation of `residualImplication arithMeanBinaryOp` on $[0, 1]$: equal to $1$ when
$u \le 2 v - 1$ and $\max(0, 2 v - u)$ otherwise. -/
theorem coe_residualImplication_arithMeanBinaryOp (u v : I)
    [Decidable ((u : ℝ) ≤ 2 * v - 1)] :
    (residualImplication arithMeanBinaryOp u v : ℝ) =
      if (u : ℝ) ≤ 2 * v - 1 then 1 else max 0 (2 * (v : ℝ) - u) := by
  split_ifs with hle
  · have h1 : arithMeanBinaryOp u 1 ≤ v := Subtype.coe_le_coe.mp (by
      rw [coe_arithMeanBinaryOp, Set.Icc.coe_one]; linarith)
    rw [residualImplication_eq_one_of_apply_one_le h1, Set.Icc.coe_one]
  · push Not at hle
    by_cases hpos : 0 ≤ 2 * (v : ℝ) - u
    · let r : I := ⟨2 * (v : ℝ) - u, hpos, by linarith⟩
      have heq : residualImplication arithMeanBinaryOp u v = r := by
        refine le_antisymm ?_ ?_
        · rw [residualImplication_apply]
          refine sSup_le fun w hw ↦ Subtype.coe_le_coe.mp ?_
          have hw' : ((u : ℝ) + w) / 2 ≤ v := Subtype.coe_le_coe.mpr hw
          dsimp [r]; linarith
        · refine le_residualImplication_of_le (Subtype.coe_le_coe.mp ?_)
          rw [coe_arithMeanBinaryOp]; dsimp [r]; linarith
      rw [heq, max_eq_right hpos]
    · push Not at hpos
      have heq : residualImplication arithMeanBinaryOp u v = 0 := by
        refine le_antisymm ?_ (nonneg _)
        rw [residualImplication_apply]
        refine sSup_le fun w hw ↦ ?_
        have hw' : ((u : ℝ) + w) / 2 ≤ v := Subtype.coe_le_coe.mpr hw
        linarith [nonneg w]
      rw [heq, Set.Icc.coe_zero, max_eq_left hpos.le]

/-! #### Row (9): Gödel (minimum) t-norm -/

/-- The Gödel (minimum) t-norm is an overlap function on $[0, 1]$. -/
theorem isOverlap_godel : IsOverlap _root_.TNorm.godel := by
  refine isOverlap_iff.mpr ⟨_root_.TNorm.godel.comm, fun u v ↦ ?_, fun u v ↦ ?_,
    fun _ _ _ _ hu hv ↦ _root_.TNorm.godel.mono hu hv, _root_.TNorm.continuous_godel⟩
  · rw [_root_.TNorm.godel_apply, unitInterval.min_eq_zero_iff, coe_mul_eq_zero_iff']
  · rw [_root_.TNorm.godel.eq_one_iff, coe_mul_eq_one_iff']

/-- The Gödel (minimum) t-norm is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_godel : IsSemiOverlap _root_.TNorm.godel :=
  isOverlap_godel.isSemiOverlap

/-- Pointwise evaluation of `residualImplication TNorm.godel`: equal to $1$ when $u \le v$ and $v$
when $u > v$. -/
theorem residualImplication_godel_apply (u v : I) [Decidable (u ≤ v)] :
    residualImplication _root_.TNorm.godel u v = if u ≤ v then 1 else v := by
  rw [← _root_.TNorm.resid_eq_residualImplication, _root_.TNorm.resid_godel,
    godelImplication_apply]

/-- Closed-form real evaluation of `residualImplication TNorm.godel`: equal to $1$ when $u \le v$
and $v$ when $u > v$. -/
theorem coe_residualImplication_godel (u v : I) [Decidable (u ≤ v)] :
    (residualImplication _root_.TNorm.godel u v : ℝ) = if u ≤ v then 1 else (v : ℝ) := by
  rw [residualImplication_godel_apply]
  split_ifs <;> simp

end ConcreteResidualImplications

/-! ### Galois-duality characterizations of implication postulates for $I_{SO}$ -/

section ResidualImplicationPostulates

variable {SO : I → I → I}

/-- For every semi-overlap function $SO$ and $u, v \in [0, 1]$, $SO(u, v)$ is the least element of
$\{w \in [0, 1] \mid v \le I_{SO}(u, w)\}$. -/
theorem IsSemiOverlap.isLeast_residualImplication_ge (hSO : IsSemiOverlap SO) (u v : I) :
    IsLeast {w : I | v ≤ residualImplication SO u w} (SO u v) :=
  ⟨le_residualImplication_apply SO u v, fun w hw ↦ (hSO.le_residualImplication_iff u w v).mpr hw⟩

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies left neutrality $\mathbf{(NP)}$ if and
only if $1$ is the neutral element of $SO$. -/
theorem IsSemiOverlap.hasLeftNeutrality_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasLeftNeutrality (residualImplication SO) ↔ IsNeutral SO 1 := by
  refine ⟨fun hnp ↦ hSO.isNeutral_one_iff_left.mpr fun v ↦ le_antisymm ?_ ?_,
    fun h1 ↦ hasLeftNeutrality_residualImplication_of_isLeftNeutral_one (isNeutral_iff.mp h1).1⟩
  · exact (hSO.le_residualImplication_iff 1 v v).mpr (hasLeftNeutrality_iff.mp hnp v).symm.le
  · exact (le_residualImplication_apply SO 1 v).trans_eq
      (hasLeftNeutrality_iff.mp hnp (SO 1 v))

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the exchange principle $\mathbf{(EP)}$ if
and only if $SO$ is associative. -/
theorem IsSemiOverlap.hasExchangePrinciple_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasExchangePrinciple (residualImplication SO) ↔
      ∀ u v w : I, SO u (SO v w) = SO (SO u v) w := by
  rw [hasExchangePrinciple_iff]
  refine ⟨fun hep u v w ↦ ?_, fun hassoc u v w ↦ ?_⟩
  · have hiff : ∀ t : I, SO u (SO v w) ≤ t ↔ SO (SO u v) w ≤ t := fun t ↦ by
      rw [hSO.le_residualImplication_iff u t (SO v w), hSO.comm v w,
        hSO.le_residualImplication_iff w (residualImplication SO u t) v, hep w u t,
        ← hSO.le_residualImplication_iff u (residualImplication SO w t) v,
        ← hSO.le_residualImplication_iff w t (SO u v), hSO.comm w (SO u v)]
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
  · have hiff : ∀ t : I, t ≤ residualImplication SO u (residualImplication SO v w) ↔
        t ≤ residualImplication SO v (residualImplication SO u w) := fun t ↦ by
      rw [← hSO.le_residualImplication_iff u (residualImplication SO v w) t,
        ← hSO.le_residualImplication_iff v w (SO u t), hassoc v u t, hSO.comm v u,
        ← hassoc u v t, hSO.le_residualImplication_iff u w (SO v t),
        hSO.le_residualImplication_iff v (residualImplication SO u w) t]
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the identity principle $\mathbf{(IP)}$ if
and only if $SO(u, 1) \le u$ for all $u \in [0, 1]$. -/
theorem IsSemiOverlap.hasIdentityPrinciple_residualImplication_iff_apply_one_le
    (hSO : IsSemiOverlap SO) :
    HasIdentityPrinciple (residualImplication SO) ↔ ∀ u : I, SO u 1 ≤ u := by
  rw [hasIdentityPrinciple_iff]
  exact forall_congr' fun u ↦
    ⟨fun h ↦ (hSO.le_residualImplication_iff u u 1).mpr h.symm.le,
      fun h ↦ le_antisymm (le_one _) ((hSO.le_residualImplication_iff u u 1).mp h)⟩

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the identity principle $\mathbf{(IP)}$ if
and only if $SO$ is deflationary. -/
theorem IsSemiOverlap.hasIdentityPrinciple_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasIdentityPrinciple (residualImplication SO) ↔ IsDeflationarySemiOverlap SO := by
  rw [hSO.hasIdentityPrinciple_residualImplication_iff_apply_one_le, isDeflationarySemiOverlap_iff,
    and_iff_right hSO]

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the left ordering property $\mathbf{(LOP)}$
if and only if $SO$ is deflationary. -/
theorem IsSemiOverlap.hasLeftOrderingProperty_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasLeftOrderingProperty (residualImplication SO) ↔ IsDeflationarySemiOverlap SO := by
  refine ⟨fun hlop ↦ hSO.hasIdentityPrinciple_residualImplication_iff.mp hlop.hasIdentityPrinciple,
    fun hdef ↦ hasLeftOrderingProperty_iff.mpr fun u v huv ↦
      residualImplication_eq_one_of_apply_one_le ((hdef.apply_one_le u).trans huv)⟩

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the right ordering property
$\mathbf{(ROP)}$ if and only if $SO$ is inflationary. -/
theorem IsSemiOverlap.hasRightOrderingProperty_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasRightOrderingProperty (residualImplication SO) ↔ IsInflationarySemiOverlap SO := by
  rw [hasRightOrderingProperty_iff, isInflationarySemiOverlap_iff, and_iff_right hSO]
  refine ⟨fun hrop u ↦ hrop u (SO u 1)
      (le_antisymm (le_one _) (le_residualImplication_apply SO u 1)),
    fun hinf u v h1 ↦ (hinf u).trans ((hSO.le_residualImplication_iff u v 1).mpr h1.symm.le)⟩

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the ordering property $\mathbf{(OP)}$ if
and only if $1$ is the neutral element of $SO$. -/
theorem IsSemiOverlap.hasOrderingProperty_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasOrderingProperty (residualImplication SO) ↔ IsNeutral SO 1 := by
  rw [hasOrderingProperty_iff_lop_and_rop, hSO.hasLeftOrderingProperty_residualImplication_iff,
    hSO.hasRightOrderingProperty_residualImplication_iff,
    isDeflationary_and_isInflationary_iff_isNeutral_one hSO]

/-- For a semi-overlap function $SO$, $I_{SO}$ satisfies the consequent boundary $\mathbf{(CB)}$ if
and only if $SO(u, v) \le \min(u, v)$ for all $u, v \in [0, 1]$. -/
theorem IsSemiOverlap.hasConsequentBoundary_residualImplication_iff (hSO : IsSemiOverlap SO) :
    HasConsequentBoundary (residualImplication SO) ↔ ∀ u v : I, SO u v ≤ min u v := by
  rw [hasConsequentBoundary_iff]
  refine ⟨fun hcb u v ↦ le_min ?_ ((hSO.le_residualImplication_iff u v v).mpr (hcb u v)),
    fun hle u v ↦ (hSO.le_residualImplication_iff u v v).mp ((hle u v).trans (min_le_right u v))⟩
  rw [hSO.comm u v]
  exact (hSO.le_residualImplication_iff v u u).mpr (hcb v u)

/-- For a semi-overlap function $SO$, if $I_{SO}$ satisfies the consequent boundary $\mathbf{(CB)}$,
then $I_{SO}$ satisfies the sub-iterative Boolean law $\mathbf{(SIB)}$. -/
theorem IsSemiOverlap.hasSubIterativeBooleanLaw_of_hasConsequentBoundary (hSO : IsSemiOverlap SO)
    (hcb : HasConsequentBoundary (residualImplication SO)) :
    HasSubIterativeBooleanLaw (residualImplication SO) :=
  hasSubIterativeBooleanLaw_iff.mpr fun u v ↦
    (hSO.le_residualImplication_iff u (residualImplication SO u v)
      (residualImplication SO u v)).mp
      ((hSO.isGreatest_residualImplication u v).1.trans (hasConsequentBoundary_iff.mp hcb u v))

/-- Whenever $SO(u, v) = \min(u, v)$ for all $u, v \in [0, 1]$, its residual implication $I_{SO}$
satisfies the iterative Boolean law $\mathbf{(IB)}$. -/
theorem hasIterativeBooleanLaw_residualImplication_of_eq_min
    (hmin : ∀ u v : I, SO u v = min u v) : HasIterativeBooleanLaw (residualImplication SO) := by
  have heq : SO = ⇑_root_.TNorm.godel := funext fun u ↦ funext fun v ↦ hmin u v
  rw [heq, ← _root_.TNorm.resid_eq_residualImplication, _root_.TNorm.resid_godel]
  exact hasIterativeBooleanLaw_godelImplication

/-- If $SO$ is a semi-overlap function with neutral element $1$, then $I_{SO}$ satisfies the
consequent boundary $\mathbf{(CB)}$. -/
theorem IsSemiOverlap.hasConsequentBoundary_residualImplication_of_isNeutral_one
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) :
    HasConsequentBoundary (residualImplication SO) := by
  refine hSO.hasConsequentBoundary_residualImplication_iff.mpr fun u v ↦ le_min ?_ ?_
  · exact (hSO.mono le_rfl (le_one v)).trans_eq (hSO.isNeutral_one_iff.mp h1 u)
  · exact (hSO.mono (le_one u) le_rfl).trans_eq (hSO.isNeutral_one_iff_left.mp h1 v)

end ResidualImplicationPostulates

end Papers.arxiv_2203_00437
