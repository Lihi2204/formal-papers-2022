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
public import PaperLib.Logic.ManyValued.ResidualImplication
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Semi-Overlap Functions, Overlap Hierarchies, and Rational Representations
Formalizes Sections 2 and 3.1 of Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and
Rong Liang, *Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications*
(`arXiv:2203.00437v1`), on `unitInterval` ($[0, 1]$), reusing `PaperLib.Logic.ManyValued`.
## Main declarations

All declarations below reside in `namespace Papers.arxiv_2203_00437`.

- **Section 2.1**: `IsPositiveBinaryOp`, `IsOverlap`, `IsNaryGeneralOverlap`, `IsGeneralOverlap`,
  `isNaryGeneralOverlap_fin_two_iff_isGeneralOverlap`, `IsQuasiOverlap`,
  `IsOverlap.isConjunctor`, `IsGeneralOverlap.isConjunctor`, `IsQuasiOverlap.isConjunctor`,
  `IsTNorm.isConjunctor`.
- **Section 2.2**: `isFuzzyImplication_residualImplication_iff_of_isConjunctor`,
  `isLeftContinuousSecond_tfae_of_isConjunctor`, `HasLeftOrderingProperty`,
  `HasRightOrderingProperty`, `hasOrderingProperty_iff_lop_and_rop`, `HasConsequentBoundary`,
  `HasSubIterativeBooleanLaw`, `HasIterativeBooleanLaw`.
- **Section 3.1**: `IsSemiOverlap`, `isSemiOverlap_iff_jointLeftContinuous`,
  `IsSemiOverlap.isResidualAdjoint_residualImplication`, `IsGeneralOverlap.isSemiOverlap`,
  `IsOverlap.isGeneralOverlap`, `TNorm.IsResiduated.isSemiOverlap`, `cutoffMinSemiOverlap`,
  `cutoffProdSemiOverlap`, `minMaxSqSemiOverlap`, `powProdSemiOverlap`,
  `IsDeflationarySemiOverlap`, `IsInflationarySemiOverlap`, `thm36CounterexampleSO`,
  `not_isSemiOverlap_thm36CounterexampleSO`, `exists_div_add_printed_and_not_isSemiOverlap`,
  `IsSemiOverlap.exists_div_add_printed`, `isSemiOverlap_iff_exists_div_add`,
  `isSemiOverlap_iff_exists_div_add_leftContinuous`, `convexCombSemiOverlap`,
  `isSemiOverlap_of_convexComb`.

## Source correspondence

Anchors refer to `3-1.tex` (Sections 2 and 3.1, lines 153–466);
paper declarations reside in `namespace Papers.arxiv_2203_00437`:

- Section 2.1, Defs. 2.1–2.6 (lines 157–231): `IsPositiveBinaryOp`, `isPositiveBinaryOp_product`,
  `not_isPositiveBinaryOp_lukasiewicz`, `PaperLib`'s `IsLeftContinuousSecond`
  (`isLeftContinuousSecond_tfae`), `IsOverlap`, `IsNaryGeneralOverlap`, `IsGeneralOverlap`,
  `isNaryGeneralOverlap_fin_two_iff_isGeneralOverlap`, `IsQuasiOverlap`.
- Section 2.2, Defs. 2.7–2.8, l. 245, Eqs.–, Thms. 2.9–2.10, Def. 2.11 (lines 233–314):
  `IsOverlap.isConjunctor`,
  `IsGeneralOverlap.isConjunctor`, `IsQuasiOverlap.isConjunctor`, `IsTNorm.isConjunctor`,
  `isFuzzyImplication_residualImplication_iff_of_isConjunctor`,
  `isLeftContinuousSecond_tfae_of_isConjunctor`, `HasLeftOrderingProperty`,
  `HasRightOrderingProperty`, `hasOrderingProperty_iff_lop_and_rop`, `HasConsequentBoundary`,
  `HasSubIterativeBooleanLaw`, `HasIterativeBooleanLaw`.
- Section 3.1, Def. 3.1, Fig. 1, Rem. 3.2, Ex. 3.3,
  Def. 3.4, Ex. 3.5, Thm. 3.6, Thm. 3.7 (lines 317–466): `IsSemiOverlap`,
  `isSemiOverlap_iff_jointLeftContinuous`, `IsSemiOverlap.isResidualAdjoint_residualImplication`,
  `IsGeneralOverlap.isSemiOverlap`, `IsOverlap.isGeneralOverlap`, `IsOverlap.isSemiOverlap`,
  `IsOverlap.isQuasiOverlap`, `TNorm.IsResiduated.isSemiOverlap`, `not_isSemiOverlap_drastic`,
  `exists_isSemiOverlap_and_not_isQuasiOverlap`, `exists_isQuasiOverlap_and_not_isSemiOverlap`,
  `cutoffMinSemiOverlap`, `cutoffProdSemiOverlap`, `minMaxSqSemiOverlap`, `powProdSemiOverlap`,
  `IsDeflationarySemiOverlap`, `IsInflationarySemiOverlap`, `thm36CounterexampleF`,
  `thm36CounterexampleG`, `thm36CounterexampleSO`, `not_isSemiOverlap_thm36CounterexampleSO`,
  `exists_div_add_printed_and_not_isSemiOverlap`, `IsSemiOverlap.exists_div_add_printed`,
  `isSemiOverlap_iff_exists_div_add`, `isSemiOverlap_iff_exists_div_add_leftContinuous`,
  `convexCombSemiOverlap`, `isSemiOverlap_of_convexComb`.

## Formalization Notes

- **Section 3.1, Theorem 3.6 (`3-1.tex`, lines 403–452,
  `arXiv:2203.00437v1`) — statement discrepancy in condition `(6)`**:
  Condition `(6)` states that $f$ is left-continuous and $f + g$ is right-continuous, and line 451
  argues that right-continuity of $f + g$ implies left-continuity of $1 / (f + g)$. Since
  $t \mapsto 1 / t$ on $(0, \infty)$ is continuous, right-continuity of $f + g$ yields
  right-continuity of $1 / (f + g)$, not left-continuity. Thus $(\Leftarrow)$ fails:
  `Papers.arxiv_2203_00437.thm36CounterexampleF` and
  `Papers.arxiv_2203_00437.thm36CounterexampleG` satisfy `(1)–(6)` (with $f + g$ jointly and
  second-variable right-continuous), yet `Papers.arxiv_2203_00437.thm36CounterexampleSO` fails
  left-continuity at $(1, 1/2)$
  (`Papers.arxiv_2203_00437.not_isSemiOverlap_thm36CounterexampleSO`,
  `Papers.arxiv_2203_00437.exists_div_add_printed_and_not_isSemiOverlap`). Requiring
  second-variable left-continuity of both $f$ and $f + g$
  (`Papers.arxiv_2203_00437.isSemiOverlap_iff_exists_div_add`) or of both $f$ and $g$
  (`Papers.arxiv_2203_00437.isSemiOverlap_iff_exists_div_add_leftContinuous`) restores the
  equivalence, while $(\Rightarrow)$ holds for printed `(1)–(6)`
  (`Papers.arxiv_2203_00437.IsSemiOverlap.exists_div_add_printed`).
-/

@[expose] public section

namespace Papers.arxiv_2203_00437

open unitInterval

/-! ### Private arithmetic and order-topology helpers on `unitInterval` -/
private lemma coe_mul_eq_zero_iff {u v : I} : (u : ℝ) * v = 0 ↔ u = 0 ∨ v = 0 := by
  rw [mul_eq_zero, Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_zero]
private lemma coe_mul_eq_one_iff {u v : I} : (u : ℝ) * v = 1 ↔ u = 1 ∧ v = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_one]
  refine ⟨fun h ↦ ⟨by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2],
    by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, mul_one]⟩
private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
private lemma sSup_Iio_of_pos {v : I} (_ : 0 < v) : sSup (Set.Iio v) = v := by
  refine le_antisymm (sSup_le fun _ hw ↦ hw.le) ?_
  by_contra hlt; rcases exists_between (lt_of_not_ge hlt) with ⟨m, hsm, hmv⟩
  exact hsm.not_ge (le_sSup hmv)
private lemma isLeftContinuousSecond_of_add_le_cutoff {c : ℝ} {g F : I → I → I}
    (hg : ∀ u : I, Continuous (g u))
    (hF : ∀ u v : I, F u v = by classical exact if (u : ℝ) + v ≤ c then 0 else g u v) :
    IsLeftContinuousSecond F := by
  classical rw [isLeftContinuousSecond_iff]; intro u v
  by_cases huv : (u : ℝ) + v ≤ c
  · have hzero : ∀ w ∈ Set.Iic v, F u w = 0 := fun w hw ↦ by
      have hw' : (w : ℝ) ≤ v := hw; rw [hF u w, ite_eq_left (by linarith)]
    exact continuousWithinAt_const.congr hzero (hzero v le_rfl)
  · push Not at huv
    refine (hg u).continuousWithinAt.congr_of_eventuallyEq
      (nhdsWithin_le_nhds (Metric.eventually_nhds_iff.mpr
        ⟨(u : ℝ) + v - c, by linarith, fun w hw ↦ ?_⟩)) ?_
    · have hw_dist : |(w : ℝ) - v| < (u : ℝ) + v - c := hw
      rw [hF u w, ite_eq_right (by linarith [(abs_lt.mp hw_dist).1])]
    · rw [hF u v, ite_eq_right (by linarith)]

/-! ### Section 2.1 — Positive binary operations, overlap, general overlap, and quasi-overlap -/

section OverlapClasses

variable {A O GO QO T : I → I → I}

/-- A binary operation $A : [0, 1]^2 \to [0, 1]$ is positive if $A(u, v) = 0 \implies u = 0 \lor
v = 0$. -/
def IsPositiveBinaryOp (A : I → I → I) : Prop := ∀ ⦃u v : I⦄, A u v = 0 → u = 0 ∨ v = 0
lemma isPositiveBinaryOp_def (A : I → I → I) :
    IsPositiveBinaryOp A = ∀ ⦃u v : I⦄, A u v = 0 → u = 0 ∨ v = 0 := rfl
@[simp, grind =] lemma isPositiveBinaryOp_iff :
    IsPositiveBinaryOp A ↔ ∀ ⦃u v : I⦄, A u v = 0 → u = 0 ∨ v = 0 := Iff.rfl
lemma IsPositiveBinaryOp.eq_zero_or_eq_zero (hA : IsPositiveBinaryOp A) {u v : I}
    (h : A u v = 0) : u = 0 ∨ v = 0 := hA h
lemma IsPositiveBinaryOp.pos_of_pos (hA : IsPositiveBinaryOp A) {u v : I}
    (hu : 0 < u) (hv : 0 < v) : 0 < A u v :=
  lt_of_le_of_ne (nonneg _) fun h0 ↦ (hA h0.symm).elim (ne_of_gt hu) (ne_of_gt hv)
/-- The product triangular norm $T_{\mathrm{P}}(u, v) = u v$ is positive. -/
theorem isPositiveBinaryOp_product : IsPositiveBinaryOp _root_.TNorm.product := fun u v h ↦
  coe_mul_eq_zero_iff.mp (by
    simpa only [_root_.TNorm.coe_product, Set.Icc.coe_zero] using congrArg Subtype.val h)
/-- The Łukasiewicz t-norm $T_{\mathrm{L}}(u, v) = \max(0, u + v - 1)$ is not positive. -/
theorem not_isPositiveBinaryOp_lukasiewicz : ¬ IsPositiveBinaryOp _root_.TNorm.lukasiewicz := by
  intro h
  have h0 : _root_.TNorm.lukasiewicz halfUnitInterval halfUnitInterval = 0 :=
    Subtype.ext (by norm_num [_root_.TNorm.coe_lukasiewicz, coe_halfUnitInterval])
  exact (h h0).elim halfUnitInterval_ne_zero halfUnitInterval_ne_zero
lemma exists_isPositiveBinaryOp : ∃ T : _root_.TNorm, IsPositiveBinaryOp T :=
  ⟨_root_.TNorm.product, isPositiveBinaryOp_product⟩
lemma exists_not_isPositiveBinaryOp : ∃ T : _root_.TNorm, ¬ IsPositiveBinaryOp T :=
  ⟨_root_.TNorm.lukasiewicz, not_isPositiveBinaryOp_lukasiewicz⟩

/-- An overlap function $O : [0, 1]^2 \to [0, 1]$ is commutative, satisfies $O(u, v) = 0 \iff
u v = 0$ and $O(u, v) = 1 \iff u v = 1$, is non-decreasing, and is jointly continuous. -/
def IsOverlap (O : I → I → I) : Prop :=
  (∀ u v : I, O u v = O v u) ∧ (∀ u v : I, O u v = 0 ↔ (u : ℝ) * v = 0) ∧
  (∀ u v : I, O u v = 1 ↔ (u : ℝ) * v = 1) ∧
  (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → O u₁ v₁ ≤ O u₂ v₂) ∧
  Continuous (fun p : I × I ↦ O p.1 p.2)
lemma isOverlap_def (O : I → I → I) :
    IsOverlap O = ((∀ u v : I, O u v = O v u) ∧ (∀ u v : I, O u v = 0 ↔ (u : ℝ) * v = 0) ∧
      (∀ u v : I, O u v = 1 ↔ (u : ℝ) * v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → O u₁ v₁ ≤ O u₂ v₂) ∧
      Continuous (fun p : I × I ↦ O p.1 p.2)) := rfl
@[simp, grind =] lemma isOverlap_iff :
    IsOverlap O ↔
      (∀ u v : I, O u v = O v u) ∧ (∀ u v : I, O u v = 0 ↔ (u : ℝ) * v = 0) ∧
      (∀ u v : I, O u v = 1 ↔ (u : ℝ) * v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → O u₁ v₁ ≤ O u₂ v₂) ∧
      Continuous (fun p : I × I ↦ O p.1 p.2) := Iff.rfl
lemma IsOverlap.comm (hO : IsOverlap O) (u v : I) : O u v = O v u := hO.1 u v
lemma IsOverlap.eq_zero_iff (hO : IsOverlap O) {u v : I} : O u v = 0 ↔ (u : ℝ) * v = 0 :=
  hO.2.1 u v
lemma IsOverlap.eq_zero_iff_or (hO : IsOverlap O) {u v : I} : O u v = 0 ↔ u = 0 ∨ v = 0 :=
  hO.eq_zero_iff.trans coe_mul_eq_zero_iff
lemma IsOverlap.eq_one_iff (hO : IsOverlap O) {u v : I} : O u v = 1 ↔ (u : ℝ) * v = 1 :=
  hO.2.2.1 u v
lemma IsOverlap.eq_one_iff_and (hO : IsOverlap O) {u v : I} : O u v = 1 ↔ u = 1 ∧ v = 1 :=
  hO.eq_one_iff.trans coe_mul_eq_one_iff
lemma IsOverlap.mono (hO : IsOverlap O) {u₁ u₂ v₁ v₂ : I} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    O u₁ v₁ ≤ O u₂ v₂ := hO.2.2.2.1 hu hv
lemma IsOverlap.mono_left (hO : IsOverlap O) (v : I) : Monotone (fun u ↦ O u v) :=
  fun _ _ hu ↦ hO.mono hu le_rfl
lemma IsOverlap.mono_right (hO : IsOverlap O) (u : I) : Monotone (O u) :=
  fun _ _ hv ↦ hO.mono le_rfl hv
lemma IsOverlap.continuous (hO : IsOverlap O) : Continuous (fun p : I × I ↦ O p.1 p.2) :=
  hO.2.2.2.2
lemma IsOverlap.zero_left (hO : IsOverlap O) (v : I) : O 0 v = 0 :=
  hO.eq_zero_iff_or.mpr (Or.inl rfl)
lemma IsOverlap.zero_right (hO : IsOverlap O) (u : I) : O u 0 = 0 :=
  hO.eq_zero_iff_or.mpr (Or.inr rfl)
lemma IsOverlap.one_one (hO : IsOverlap O) : O 1 1 = 1 := hO.eq_one_iff_and.mpr ⟨rfl, rfl⟩
/-- Every overlap function is a positive binary operation. -/
theorem IsOverlap.isPositiveBinaryOp (hO : IsOverlap O) : IsPositiveBinaryOp O :=
  fun _ _ h ↦ hO.eq_zero_iff_or.mp h
/-- Every overlap function is a binary aggregation function. -/
theorem IsOverlap.isBinaryAggregation (hO : IsOverlap O) : IsBinaryAggregation O :=
  isBinaryAggregation_iff.mpr ⟨hO.zero_left 0, hO.one_one, fun _ _ _ _ hu hv ↦ hO.mono hu hv⟩
/-- Every overlap function is a fuzzy conjunction (`IsConjunctor`). -/
theorem IsOverlap.isConjunctor (hO : IsOverlap O) : IsConjunctor O :=
  isConjunctor_iff.mpr ⟨hO.isBinaryAggregation,
    isAnnihilator_iff.mpr ⟨isLeftAnnihilator_iff.mpr hO.zero_left,
      isRightAnnihilator_iff.mpr hO.zero_right⟩⟩
/-- The product t-norm is an overlap function. -/
theorem isOverlap_product : IsOverlap _root_.TNorm.product :=
  ⟨_root_.TNorm.product.comm, fun _ _ ↦ Subtype.ext_iff, fun _ _ ↦ Subtype.ext_iff,
    fun _ _ _ _ hu hv ↦ _root_.TNorm.product.mono hu hv, _root_.TNorm.continuous_product⟩
/-- The Łukasiewicz t-norm is not an overlap function. -/
theorem not_isOverlap_lukasiewicz : ¬ IsOverlap _root_.TNorm.lukasiewicz :=
  fun h ↦ not_isPositiveBinaryOp_lukasiewicz h.isPositiveBinaryOp

/-- An $n$-ary general overlap function on $[0, 1]^n$ is permutation-invariant, maps zero-product
tuples to $0$ and unit-product tuples to $1$, is monotone, and is continuous. -/
def IsNaryGeneralOverlap {n : ℕ} (GO : (Fin n → I) → I) : Prop :=
  (∀ (π : Equiv.Perm (Fin n)) (u : Fin n → I), GO (u ∘ π) = GO u) ∧
  (∀ u : Fin n → I, (∏ i, (u i : ℝ)) = 0 → GO u = 0) ∧
  (∀ u : Fin n → I, (∏ i, (u i : ℝ)) = 1 → GO u = 1) ∧ Monotone GO ∧ Continuous GO
lemma isNaryGeneralOverlap_def {n : ℕ} (GO : (Fin n → I) → I) :
    IsNaryGeneralOverlap GO =
      ((∀ (π : Equiv.Perm (Fin n)) (u : Fin n → I), GO (u ∘ π) = GO u) ∧
      (∀ u : Fin n → I, (∏ i, (u i : ℝ)) = 0 → GO u = 0) ∧
      (∀ u : Fin n → I, (∏ i, (u i : ℝ)) = 1 → GO u = 1) ∧ Monotone GO ∧ Continuous GO) := rfl
@[simp, grind =] lemma isNaryGeneralOverlap_iff {n : ℕ} {GO : (Fin n → I) → I} :
    IsNaryGeneralOverlap GO ↔
      (∀ (π : Equiv.Perm (Fin n)) (u : Fin n → I), GO (u ∘ π) = GO u) ∧
      (∀ u : Fin n → I, (∏ i, (u i : ℝ)) = 0 → GO u = 0) ∧
      (∀ u : Fin n → I, (∏ i, (u i : ℝ)) = 1 → GO u = 1) ∧ Monotone GO ∧ Continuous GO := Iff.rfl
lemma IsNaryGeneralOverlap.comp_perm {n : ℕ} {GO : (Fin n → I) → I}
    (hGO : IsNaryGeneralOverlap GO) (π : Equiv.Perm (Fin n)) (u : Fin n → I) :
    GO (u ∘ π) = GO u := hGO.1 π u
lemma IsNaryGeneralOverlap.eq_zero_of_prod_eq_zero {n : ℕ} {GO : (Fin n → I) → I}
    (hGO : IsNaryGeneralOverlap GO) {u : Fin n → I} (h : (∏ i, (u i : ℝ)) = 0) :
    GO u = 0 := hGO.2.1 u h
lemma IsNaryGeneralOverlap.eq_one_of_prod_eq_one {n : ℕ} {GO : (Fin n → I) → I}
    (hGO : IsNaryGeneralOverlap GO) {u : Fin n → I} (h : (∏ i, (u i : ℝ)) = 1) :
    GO u = 1 := hGO.2.2.1 u h
lemma IsNaryGeneralOverlap.monotone {n : ℕ} {GO : (Fin n → I) → I}
    (hGO : IsNaryGeneralOverlap GO) : Monotone GO := hGO.2.2.2.1
lemma IsNaryGeneralOverlap.continuous {n : ℕ} {GO : (Fin n → I) → I}
    (hGO : IsNaryGeneralOverlap GO) : Continuous GO := hGO.2.2.2.2
/-- Every non-nullary general overlap function is an indexed aggregation function. -/
theorem IsNaryGeneralOverlap.isAggregation {n : ℕ} [NeZero n] {GO : (Fin n → I) → I}
    (hGO : IsNaryGeneralOverlap GO) : IsAggregation GO :=
  isAggregation_iff.mpr
    ⟨hGO.eq_zero_of_prod_eq_zero (by simp [zero_pow (NeZero.ne n)]),
      hGO.eq_one_of_prod_eq_one (by simp), hGO.monotone⟩

/-- A binary general overlap function is commutative, satisfies $u v = 0 \implies GO(u, v) = 0$
and $u v = 1 \implies GO(u, v) = 1$, is non-decreasing, and is jointly continuous. -/
def IsGeneralOverlap (GO : I → I → I) : Prop :=
  (∀ u v : I, GO u v = GO v u) ∧ (∀ u v : I, (u : ℝ) * v = 0 → GO u v = 0) ∧
  (∀ u v : I, (u : ℝ) * v = 1 → GO u v = 1) ∧
  (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → GO u₁ v₁ ≤ GO u₂ v₂) ∧
  Continuous (fun p : I × I ↦ GO p.1 p.2)
lemma isGeneralOverlap_def (GO : I → I → I) :
    IsGeneralOverlap GO = ((∀ u v : I, GO u v = GO v u) ∧
      (∀ u v : I, (u : ℝ) * v = 0 → GO u v = 0) ∧ (∀ u v : I, (u : ℝ) * v = 1 → GO u v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → GO u₁ v₁ ≤ GO u₂ v₂) ∧
      Continuous (fun p : I × I ↦ GO p.1 p.2)) := rfl
@[simp, grind =] lemma isGeneralOverlap_iff :
    IsGeneralOverlap GO ↔
      (∀ u v : I, GO u v = GO v u) ∧ (∀ u v : I, (u : ℝ) * v = 0 → GO u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → GO u v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → GO u₁ v₁ ≤ GO u₂ v₂) ∧
      Continuous (fun p : I × I ↦ GO p.1 p.2) := Iff.rfl
lemma IsGeneralOverlap.comm (hGO : IsGeneralOverlap GO) (u v : I) : GO u v = GO v u := hGO.1 u v
lemma IsGeneralOverlap.eq_zero_of_mul_eq_zero (hGO : IsGeneralOverlap GO) {u v : I}
    (h : (u : ℝ) * v = 0) : GO u v = 0 := hGO.2.1 u v h
lemma IsGeneralOverlap.eq_one_of_mul_eq_one (hGO : IsGeneralOverlap GO) {u v : I}
    (h : (u : ℝ) * v = 1) : GO u v = 1 := hGO.2.2.1 u v h
lemma IsGeneralOverlap.mono (hGO : IsGeneralOverlap GO) {u₁ u₂ v₁ v₂ : I}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : GO u₁ v₁ ≤ GO u₂ v₂ := hGO.2.2.2.1 hu hv
lemma IsGeneralOverlap.mono_left (hGO : IsGeneralOverlap GO) (v : I) :
    Monotone (fun u ↦ GO u v) := fun _ _ hu ↦ hGO.mono hu le_rfl
lemma IsGeneralOverlap.mono_right (hGO : IsGeneralOverlap GO) (u : I) : Monotone (GO u) :=
  fun _ _ hv ↦ hGO.mono le_rfl hv
lemma IsGeneralOverlap.continuous (hGO : IsGeneralOverlap GO) :
    Continuous (fun p : I × I ↦ GO p.1 p.2) := hGO.2.2.2.2
lemma IsGeneralOverlap.zero_left (hGO : IsGeneralOverlap GO) (v : I) : GO 0 v = 0 :=
  hGO.eq_zero_of_mul_eq_zero (by simp)
lemma IsGeneralOverlap.zero_right (hGO : IsGeneralOverlap GO) (u : I) : GO u 0 = 0 :=
  hGO.eq_zero_of_mul_eq_zero (by simp)
lemma IsGeneralOverlap.one_one (hGO : IsGeneralOverlap GO) : GO 1 1 = 1 :=
  hGO.eq_one_of_mul_eq_one (by simp)
/-- Every binary general overlap function is a binary aggregation function. -/
theorem IsGeneralOverlap.isBinaryAggregation (hGO : IsGeneralOverlap GO) :
    IsBinaryAggregation GO :=
  isBinaryAggregation_iff.mpr ⟨hGO.zero_left 0, hGO.one_one, fun _ _ _ _ hu hv ↦ hGO.mono hu hv⟩
/-- Every binary general overlap function is a fuzzy conjunction (`IsConjunctor`). -/
theorem IsGeneralOverlap.isConjunctor (hGO : IsGeneralOverlap GO) : IsConjunctor GO :=
  isConjunctor_iff.mpr ⟨hGO.isBinaryAggregation,
    isAnnihilator_iff.mpr ⟨isLeftAnnihilator_iff.mpr hGO.zero_left,
      isRightAnnihilator_iff.mpr hGO.zero_right⟩⟩
/-- Equivalence between $2$-ary `IsNaryGeneralOverlap` and curried `IsGeneralOverlap`. -/
theorem isNaryGeneralOverlap_fin_two_iff_isGeneralOverlap :
    IsNaryGeneralOverlap (fun u : Fin 2 → I ↦ GO (u 0) (u 1)) ↔ IsGeneralOverlap GO := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y; let w : Fin 2 → I := fun i ↦ if i = 0 then y else x
    simpa [w] using h.comp_perm (Equiv.swap 0 1) w
  · intro x y hmul; let w : Fin 2 → I := fun i ↦ if i = 0 then x else y
    exact h.eq_zero_of_prod_eq_zero (u := w) (by simpa [Fin.prod_univ_two, w] using hmul)
  · intro x y hmul; let w : Fin 2 → I := fun i ↦ if i = 0 then x else y
    exact h.eq_one_of_prod_eq_one (u := w) (by simpa [Fin.prod_univ_two, w] using hmul)
  · intro x₁ x₂ y₁ y₂ hx hy
    refine h.monotone (show (fun i : Fin 2 ↦ if i = 0 then x₁ else y₁) ≤
      (fun i : Fin 2 ↦ if i = 0 then x₂ else y₂) from fun i ↦ ?_)
    dsimp; split_ifs; exacts [hx, hy]
  · have hpair : Continuous (fun (p : I × I) (i : Fin 2) ↦ if i = 0 then p.1 else p.2) :=
      continuous_pi fun i ↦ by split_ifs; exacts [continuous_fst, continuous_snd]
    exact h.continuous.comp hpair
  · intro π u
    rcases fin_two_eq_zero_or_one (π 0) with h0 | h0 <;>
      rcases fin_two_eq_zero_or_one (π 1) with h1 | h1
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
    · simp [h0, h1]
    · simp [h0, h1, h.comm]
    · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · intro u hprod; exact h.eq_zero_of_mul_eq_zero (by simpa [Fin.prod_univ_two] using hprod)
  · intro u hprod; exact h.eq_one_of_mul_eq_one (by simpa [Fin.prod_univ_two] using hprod)
  · exact fun u₁ u₂ hu ↦ h.mono (hu 0) (hu 1)
  · exact h.continuous.comp
      ((continuous_apply (0 : Fin 2) : Continuous (fun u : Fin 2 → I ↦ u 0)).prodMk
        (continuous_apply (1 : Fin 2)))
/-- The Łukasiewicz t-norm is a binary general overlap function. -/
theorem isGeneralOverlap_lukasiewicz : IsGeneralOverlap _root_.TNorm.lukasiewicz := by
  refine ⟨_root_.TNorm.lukasiewicz.comm, fun u v h0 ↦ ?_, fun u v h1 ↦ ?_,
    fun _ _ _ _ hu hv ↦ _root_.TNorm.lukasiewicz.mono hu hv,
    _root_.TNorm.continuous_lukasiewicz⟩
  · rcases coe_mul_eq_zero_iff.mp h0 with rfl | rfl
    · exact _root_.TNorm.lukasiewicz.zero_left v
    · exact _root_.TNorm.lukasiewicz.zero_right u
  · rcases coe_mul_eq_one_iff.mp h1 with ⟨rfl, rfl⟩
    exact _root_.TNorm.lukasiewicz.one_left 1

/-- A quasi-overlap function satisfies the axioms of an overlap function except continuity. -/
def IsQuasiOverlap (QO : I → I → I) : Prop :=
  (∀ u v : I, QO u v = QO v u) ∧ (∀ u v : I, QO u v = 0 ↔ (u : ℝ) * v = 0) ∧
  (∀ u v : I, QO u v = 1 ↔ (u : ℝ) * v = 1) ∧
  (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → QO u₁ v₁ ≤ QO u₂ v₂)
lemma isQuasiOverlap_def (QO : I → I → I) :
    IsQuasiOverlap QO = ((∀ u v : I, QO u v = QO v u) ∧
      (∀ u v : I, QO u v = 0 ↔ (u : ℝ) * v = 0) ∧ (∀ u v : I, QO u v = 1 ↔ (u : ℝ) * v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → QO u₁ v₁ ≤ QO u₂ v₂)) := rfl
@[simp, grind =] lemma isQuasiOverlap_iff :
    IsQuasiOverlap QO ↔
      (∀ u v : I, QO u v = QO v u) ∧ (∀ u v : I, QO u v = 0 ↔ (u : ℝ) * v = 0) ∧
      (∀ u v : I, QO u v = 1 ↔ (u : ℝ) * v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → QO u₁ v₁ ≤ QO u₂ v₂) := Iff.rfl
lemma IsQuasiOverlap.comm (hQO : IsQuasiOverlap QO) (u v : I) : QO u v = QO v u := hQO.1 u v
lemma IsQuasiOverlap.eq_zero_iff (hQO : IsQuasiOverlap QO) {u v : I} :
    QO u v = 0 ↔ (u : ℝ) * v = 0 := hQO.2.1 u v
lemma IsQuasiOverlap.eq_zero_iff_or (hQO : IsQuasiOverlap QO) {u v : I} :
    QO u v = 0 ↔ u = 0 ∨ v = 0 := hQO.eq_zero_iff.trans coe_mul_eq_zero_iff
lemma IsQuasiOverlap.eq_one_iff (hQO : IsQuasiOverlap QO) {u v : I} :
    QO u v = 1 ↔ (u : ℝ) * v = 1 := hQO.2.2.1 u v
lemma IsQuasiOverlap.eq_one_iff_and (hQO : IsQuasiOverlap QO) {u v : I} :
    QO u v = 1 ↔ u = 1 ∧ v = 1 := hQO.eq_one_iff.trans coe_mul_eq_one_iff
lemma IsQuasiOverlap.mono (hQO : IsQuasiOverlap QO) {u₁ u₂ v₁ v₂ : I}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : QO u₁ v₁ ≤ QO u₂ v₂ := hQO.2.2.2 hu hv
lemma IsQuasiOverlap.mono_left (hQO : IsQuasiOverlap QO) (v : I) :
    Monotone (fun u ↦ QO u v) := fun _ _ hu ↦ hQO.mono hu le_rfl
lemma IsQuasiOverlap.mono_right (hQO : IsQuasiOverlap QO) (u : I) : Monotone (QO u) :=
  fun _ _ hv ↦ hQO.mono le_rfl hv
lemma IsQuasiOverlap.zero_left (hQO : IsQuasiOverlap QO) (v : I) : QO 0 v = 0 :=
  hQO.eq_zero_iff_or.mpr (Or.inl rfl)
lemma IsQuasiOverlap.zero_right (hQO : IsQuasiOverlap QO) (u : I) : QO u 0 = 0 :=
  hQO.eq_zero_iff_or.mpr (Or.inr rfl)
lemma IsQuasiOverlap.one_one (hQO : IsQuasiOverlap QO) : QO 1 1 = 1 :=
  hQO.eq_one_iff_and.mpr ⟨rfl, rfl⟩
/-- Every quasi-overlap function is a positive binary operation. -/
theorem IsQuasiOverlap.isPositiveBinaryOp (hQO : IsQuasiOverlap QO) : IsPositiveBinaryOp QO :=
  fun _ _ h ↦ hQO.eq_zero_iff_or.mp h
/-- Every quasi-overlap function is a binary aggregation function. -/
theorem IsQuasiOverlap.isBinaryAggregation (hQO : IsQuasiOverlap QO) : IsBinaryAggregation QO :=
  isBinaryAggregation_iff.mpr ⟨hQO.zero_left 0, hQO.one_one, fun _ _ _ _ hu hv ↦ hQO.mono hu hv⟩
/-- Every quasi-overlap function is a fuzzy conjunction (`IsConjunctor`). -/
theorem IsQuasiOverlap.isConjunctor (hQO : IsQuasiOverlap QO) : IsConjunctor QO :=
  isConjunctor_iff.mpr ⟨hQO.isBinaryAggregation,
    isAnnihilator_iff.mpr ⟨isLeftAnnihilator_iff.mpr hQO.zero_left,
      isRightAnnihilator_iff.mpr hQO.zero_right⟩⟩
/-- An overlap function is precisely a jointly continuous quasi-overlap function. -/
theorem isOverlap_iff_isQuasiOverlap_and_continuous :
    IsOverlap O ↔ IsQuasiOverlap O ∧ Continuous (fun p : I × I ↦ O p.1 p.2) :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun ⟨h, hc⟩ ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hc⟩⟩
/-- Every unbundled triangular norm (`IsTNorm`) is a fuzzy conjunction. -/
theorem IsTNorm.isConjunctor (hT : _root_.IsTNorm T) : IsConjunctor T :=
  (isTNorm_iff_isSemiCopula.mp hT).1.isConjunctiveAggregation.isConjunctor
/-- Every bundled triangular norm (`TNorm`) is a fuzzy conjunction. -/
theorem TNorm.isConjunctor (T : _root_.TNorm) : IsConjunctor T :=
  T.isConjunctiveAggregation.isConjunctor

end OverlapClasses

/-! ### Section 2.2 — Fuzzy conjunction residuation and implication postulates -/

section ConjunctionResiduationAndAxioms

variable {C J : I → I → I}
/-- Characterization of fuzzy conjunctions by monotonicity and the four Boolean corners. -/
theorem isConjunctor_iff_monotone_and_corners :
    IsConjunctor C ↔
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → C u₁ v₁ ≤ C u₂ v₂) ∧
      C 1 1 = 1 ∧ C 0 0 = 0 ∧ C 0 1 = 0 ∧ C 1 0 = 0 := by
  rw [isConjunctor_iff_eval_corners, isBinaryAggregation_iff]; tauto
/-- For a fuzzy conjunction $C$, $I_C$ is a fuzzy implication iff $C(1, v) > 0$ for all $v > 0$. -/
theorem isFuzzyImplication_residualImplication_iff_of_isConjunctor (hC : IsConjunctor C) :
    IsFuzzyImplication (residualImplication C) ↔ ∀ v : I, 0 < v → 0 < C 1 v := by
  rcases isConjunctor_iff.mp hC with ⟨hbin, hann⟩
  have h0l : ∀ v : I, C 0 v = 0 := isLeftAnnihilator_iff.mp (isAnnihilator_iff.mp hann).1
  rw [isFuzzyImplication_residualImplication_iff hbin]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v _ ↦ h0l v⟩⟩
/-- TFAE characterization of second-variable left-continuity, residuation, and attained maxima
for any fuzzy conjunction $C$. -/
theorem isLeftContinuousSecond_tfae_of_isConjunctor (hC : IsConjunctor C) :
    [IsLeftContinuousSecond C, IsResidualAdjoint C (residualImplication C),
      ∀ u v : I, IsGreatest {w : I | C u w ≤ v} (residualImplication C u v)].TFAE := by
  rcases isConjunctor_iff.mp hC with ⟨hbin, hann⟩
  exact isLeftContinuousSecond_tfae_residualImplication hbin.mono_right
    (isAnnihilator_iff.mp hann).2
/-- For a fuzzy conjunction $C$, $I_C$ is a residuated fuzzy implication iff $C(1, v) > 0$ for all
$v > 0$ and $C$ is left-continuous in its second variable. -/
theorem isFuzzyImplication_and_isResidualAdjoint_iff_of_isConjunctor (hC : IsConjunctor C) :
    IsFuzzyImplication (residualImplication C) ∧ IsResidualAdjoint C (residualImplication C) ↔
      (∀ v : I, 0 < v → 0 < C 1 v) ∧ IsLeftContinuousSecond C := by
  rcases isConjunctor_iff.mp hC with ⟨hbin, hann⟩
  rw [isFuzzyImplication_residualImplication_iff_of_isConjunctor hC,
    ← isLeftContinuousSecond_iff_isResidualAdjoint hbin.mono_right (isAnnihilator_iff.mp hann).2]

/-- Left ordering property $\mathbf{(LOP)}$: $u \le v \implies J(u, v) = 1$. -/
def HasLeftOrderingProperty (J : I → I → I) : Prop := ∀ u v : I, u ≤ v → J u v = 1
lemma hasLeftOrderingProperty_def (J : I → I → I) :
    HasLeftOrderingProperty J = ∀ u v : I, u ≤ v → J u v = 1 := rfl
@[simp, grind =] lemma hasLeftOrderingProperty_iff :
    HasLeftOrderingProperty J ↔ ∀ u v : I, u ≤ v → J u v = 1 := Iff.rfl

/-- Right ordering property $\mathbf{(ROP)}$: $J(u, v) = 1 \implies u \le v$. -/
def HasRightOrderingProperty (J : I → I → I) : Prop := ∀ u v : I, J u v = 1 → u ≤ v
lemma hasRightOrderingProperty_def (J : I → I → I) :
    HasRightOrderingProperty J = ∀ u v : I, J u v = 1 → u ≤ v := rfl
@[simp, grind =] lemma hasRightOrderingProperty_iff :
    HasRightOrderingProperty J ↔ ∀ u v : I, J u v = 1 → u ≤ v := Iff.rfl
/-- Ordering property $\mathbf{(OP)}$ equals the conjunction of $\mathbf{(LOP)}$ and
$\mathbf{(ROP)}$. -/
theorem hasOrderingProperty_iff_lop_and_rop :
    HasOrderingProperty J ↔ HasLeftOrderingProperty J ∧ HasRightOrderingProperty J := by
  simp only [hasOrderingProperty_iff, hasLeftOrderingProperty_iff, hasRightOrderingProperty_iff]
  exact ⟨fun h ↦ ⟨fun u v huv ↦ (h u v).mpr huv, fun u v h1 ↦ (h u v).mp h1⟩,
    fun ⟨hl, hr⟩ u v ↦ ⟨hr u v, hl u v⟩⟩
/-- $\mathbf{(LOP)}$ implies the identity principle. -/
theorem HasLeftOrderingProperty.hasIdentityPrinciple (h : HasLeftOrderingProperty J) :
    HasIdentityPrinciple J := hasIdentityPrinciple_iff.mpr fun u ↦ h u u le_rfl

/-- Consequent boundary $\mathbf{(CB)}$: $v \le J(u, v)$ for all $u, v \in [0, 1]$. -/
def HasConsequentBoundary (J : I → I → I) : Prop := ∀ u v : I, v ≤ J u v
lemma hasConsequentBoundary_def (J : I → I → I) :
    HasConsequentBoundary J = ∀ u v : I, v ≤ J u v := rfl
@[simp, grind =] lemma hasConsequentBoundary_iff :
    HasConsequentBoundary J ↔ ∀ u v : I, v ≤ J u v := Iff.rfl

/-- Sub-iterative Boolean law $\mathbf{(SIB)}$: $J(u, v) \le J(u, J(u, v))$. -/
def HasSubIterativeBooleanLaw (J : I → I → I) : Prop := ∀ u v : I, J u v ≤ J u (J u v)
lemma hasSubIterativeBooleanLaw_def (J : I → I → I) :
    HasSubIterativeBooleanLaw J = ∀ u v : I, J u v ≤ J u (J u v) := rfl
@[simp, grind =] lemma hasSubIterativeBooleanLaw_iff :
    HasSubIterativeBooleanLaw J ↔ ∀ u v : I, J u v ≤ J u (J u v) := Iff.rfl

/-- Iterative Boolean law $\mathbf{(IB)}$: $J(u, v) = J(u, J(u, v))$. -/
def HasIterativeBooleanLaw (J : I → I → I) : Prop := ∀ u v : I, J u v = J u (J u v)
lemma hasIterativeBooleanLaw_def (J : I → I → I) :
    HasIterativeBooleanLaw J = ∀ u v : I, J u v = J u (J u v) := rfl
@[simp, grind =] lemma hasIterativeBooleanLaw_iff :
    HasIterativeBooleanLaw J ↔ ∀ u v : I, J u v = J u (J u v) := Iff.rfl
/-- $\mathbf{(CB)}$ implies $\mathbf{(SIB)}$. -/
theorem HasConsequentBoundary.hasSubIterativeBooleanLaw (h : HasConsequentBoundary J) :
    HasSubIterativeBooleanLaw J := fun u v ↦ h u (J u v)
/-- $\mathbf{(IB)}$ implies $\mathbf{(SIB)}$. -/
theorem HasIterativeBooleanLaw.hasSubIterativeBooleanLaw (h : HasIterativeBooleanLaw J) :
    HasSubIterativeBooleanLaw J := fun u v ↦ (h u v).le
/-- The Gödel implication satisfies $\mathbf{(LOP)}$. -/
theorem hasLeftOrderingProperty_godelImplication : HasLeftOrderingProperty godelImplication :=
  (hasOrderingProperty_iff_lop_and_rop.mp hasOrderingProperty_godelImplication).1
/-- The Gödel implication satisfies $\mathbf{(ROP)}$. -/
theorem hasRightOrderingProperty_godelImplication : HasRightOrderingProperty godelImplication :=
  (hasOrderingProperty_iff_lop_and_rop.mp hasOrderingProperty_godelImplication).2
/-- The Gödel implication satisfies $\mathbf{(CB)}$. -/
theorem hasConsequentBoundary_godelImplication : HasConsequentBoundary godelImplication := by
  classical intro u v; rw [godelImplication_apply]; split_ifs <;> [exact le_one v; exact le_rfl]
/-- The Gödel implication satisfies $\mathbf{(IB)}$. -/
theorem hasIterativeBooleanLaw_godelImplication : HasIterativeBooleanLaw godelImplication := by
  classical intro u v; simp only [godelImplication_apply]
  split_ifs with huv hu1 <;> [rfl; exact absurd (le_one u) hu1; rfl]
/-- The Gödel implication satisfies $\mathbf{(SIB)}$. -/
theorem hasSubIterativeBooleanLaw_godelImplication :
    HasSubIterativeBooleanLaw godelImplication :=
  hasIterativeBooleanLaw_godelImplication.hasSubIterativeBooleanLaw
/-- The Kleene–Dienes implication violates $\mathbf{(LOP)}$. -/
theorem not_hasLeftOrderingProperty_kleeneDienesImplication :
    ¬ HasLeftOrderingProperty kleeneDienesImplication :=
  fun h ↦ not_hasIdentityPrinciple_kleeneDienesImplication h.hasIdentityPrinciple
/-- The top implication violates $\mathbf{(ROP)}$. -/
theorem not_hasRightOrderingProperty_topImp :
    ¬ HasRightOrderingProperty FuzzyImplication.topImp := by
  classical intro h
  have h1 : FuzzyImplication.topImp 1 halfUnitInterval = 1 := by
    rw [FuzzyImplication.topImp_apply,
      ite_eq_right (not_and_of_not_right _ halfUnitInterval_ne_zero)]
  exact not_le_of_gt halfUnitInterval_lt_one (h 1 halfUnitInterval h1)
/-- The bottom implication violates $\mathbf{(CB)}$. -/
theorem not_hasConsequentBoundary_botImp :
    ¬ HasConsequentBoundary FuzzyImplication.botImp := by
  classical intro h
  have hle := h halfUnitInterval halfUnitInterval
  rw [FuzzyImplication.botImp_apply,
    ite_eq_right (not_or.mpr ⟨halfUnitInterval_ne_zero, halfUnitInterval_ne_one⟩)] at hle
  exact not_lt_of_ge hle zero_lt_halfUnitInterval
/-- The Łukasiewicz implication violates $\mathbf{(IB)}$. -/
theorem not_hasIterativeBooleanLaw_lukasiewiczImplication :
    ¬ HasIterativeBooleanLaw lukasiewiczImplication := by
  intro h
  have hval := congrArg Subtype.val (h halfUnitInterval quarterUnitInterval)
  simp only [coe_lukasiewiczImplication, coe_halfUnitInterval, coe_quarterUnitInterval] at hval
  norm_num at hval
/-- Witness of a fuzzy implication failing $\mathbf{(SIB)}$. -/
theorem exists_isFuzzyImplication_and_not_hasSubIterativeBooleanLaw :
    ∃ J : I → I → I, IsFuzzyImplication J ∧ ¬ HasSubIterativeBooleanLaw J := by
  refine ⟨fun u v ↦ max (σ u) (v * v), isFuzzyImplication_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ _ _ hu ↦ max_le_max_right _ (symm_le_symm.mpr hu)
  · exact fun _ _ _ hv ↦ max_le_max_left _ (mul_le_mul hv hv (nonneg _) (nonneg _))
  · simp
  · simp
  · simp
  · intro h
    have hle := Subtype.coe_le_coe.mpr (h 1 halfUnitInterval)
    change max (1 - (1 : ℝ)) ((halfUnitInterval : ℝ) * halfUnitInterval) ≤
      max (1 - (1 : ℝ)) (max (1 - (1 : ℝ)) ((halfUnitInterval : ℝ) * halfUnitInterval) *
        max (1 - (1 : ℝ)) ((halfUnitInterval : ℝ) * halfUnitInterval)) at hle
    rw [coe_halfUnitInterval] at hle; norm_num at hle

end ConjunctionResiduationAndAxioms

/-! ### Section 3.1 — Semi-overlap functions and the aggregation hierarchy -/

section SemiOverlapAndHierarchy

variable {SO F : I → I → I}
/-- A semi-overlap function $SO : [0, 1]^2 \to [0, 1]$ is commutative, satisfies $u v = 0
\implies SO(u, v) = 0$ and $u v = 1 \implies SO(u, v) = 1$, is non-decreasing, and is
left-continuous in its second variable. -/
def IsSemiOverlap (SO : I → I → I) : Prop :=
  (∀ u v : I, SO u v = SO v u) ∧ (∀ u v : I, (u : ℝ) * v = 0 → SO u v = 0) ∧
  (∀ u v : I, (u : ℝ) * v = 1 → SO u v = 1) ∧
  (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → SO u₁ v₁ ≤ SO u₂ v₂) ∧
  IsLeftContinuousSecond SO
lemma isSemiOverlap_def (SO : I → I → I) :
    IsSemiOverlap SO = ((∀ u v : I, SO u v = SO v u) ∧
      (∀ u v : I, (u : ℝ) * v = 0 → SO u v = 0) ∧ (∀ u v : I, (u : ℝ) * v = 1 → SO u v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → SO u₁ v₁ ≤ SO u₂ v₂) ∧
      IsLeftContinuousSecond SO) := rfl
@[simp, grind =] lemma isSemiOverlap_iff :
    IsSemiOverlap SO ↔
      (∀ u v : I, SO u v = SO v u) ∧ (∀ u v : I, (u : ℝ) * v = 0 → SO u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → SO u v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → SO u₁ v₁ ≤ SO u₂ v₂) ∧
      IsLeftContinuousSecond SO := Iff.rfl
lemma IsSemiOverlap.comm (hSO : IsSemiOverlap SO) (u v : I) : SO u v = SO v u := hSO.1 u v
lemma IsSemiOverlap.eq_zero_of_mul_eq_zero (hSO : IsSemiOverlap SO) {u v : I}
    (h : (u : ℝ) * v = 0) : SO u v = 0 := hSO.2.1 u v h
lemma IsSemiOverlap.eq_one_of_mul_eq_one (hSO : IsSemiOverlap SO) {u v : I}
    (h : (u : ℝ) * v = 1) : SO u v = 1 := hSO.2.2.1 u v h
lemma IsSemiOverlap.zero_left (hSO : IsSemiOverlap SO) (v : I) : SO 0 v = 0 :=
  hSO.eq_zero_of_mul_eq_zero (by simp)
lemma IsSemiOverlap.zero_right (hSO : IsSemiOverlap SO) (u : I) : SO u 0 = 0 :=
  hSO.eq_zero_of_mul_eq_zero (by simp)
lemma IsSemiOverlap.one_one (hSO : IsSemiOverlap SO) : SO 1 1 = 1 :=
  hSO.eq_one_of_mul_eq_one (by simp)
lemma IsSemiOverlap.mono (hSO : IsSemiOverlap SO) {u₁ u₂ v₁ v₂ : I}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : SO u₁ v₁ ≤ SO u₂ v₂ := hSO.2.2.2.1 hu hv
lemma IsSemiOverlap.mono_left (hSO : IsSemiOverlap SO) (v : I) :
    Monotone (fun u ↦ SO u v) := fun _ _ hu ↦ hSO.mono hu le_rfl
lemma IsSemiOverlap.mono_right (hSO : IsSemiOverlap SO) (u : I) : Monotone (SO u) :=
  fun _ _ hv ↦ hSO.mono le_rfl hv
lemma IsSemiOverlap.isLeftContinuousSecond (hSO : IsSemiOverlap SO) :
    IsLeftContinuousSecond SO := hSO.2.2.2.2
lemma IsSemiOverlap.isRightAnnihilator_zero (hSO : IsSemiOverlap SO) :
    IsRightAnnihilator SO 0 := isRightAnnihilator_iff.mpr hSO.zero_right
lemma IsSemiOverlap.isAnnihilator_zero (hSO : IsSemiOverlap SO) : IsAnnihilator SO 0 :=
  isAnnihilator_iff.mpr ⟨isLeftAnnihilator_iff.mpr hSO.zero_left, hSO.isRightAnnihilator_zero⟩
/-- Every semi-overlap function is a binary aggregation function. -/
theorem IsSemiOverlap.isBinaryAggregation (hSO : IsSemiOverlap SO) : IsBinaryAggregation SO :=
  isBinaryAggregation_iff.mpr ⟨hSO.zero_left 0, hSO.one_one, fun _ _ _ _ hu hv ↦ hSO.mono hu hv⟩
/-- Every semi-overlap function is a fuzzy conjunction (`IsConjunctor`). -/
theorem IsSemiOverlap.isConjunctor (hSO : IsSemiOverlap SO) : IsConjunctor SO :=
  isConjunctor_iff.mpr ⟨hSO.isBinaryAggregation, hSO.isAnnihilator_zero⟩
/-- For commutative monotone $F$, second-variable left-continuity is equivalent to joint
left-continuity on $[0, 1]^2$. -/
theorem isLeftContinuousSecond_iff_jointLeftContinuous
    (hcomm : ∀ u v : I, F u v = F v u)
    (hmono : ∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → F u₁ v₁ ≤ F u₂ v₂) :
    IsLeftContinuousSecond F ↔
      ∀ p : I × I, ContinuousWithinAt (fun q : I × I ↦ F q.1 q.2) (Set.Iic p) p := by
  rw [isLeftContinuousSecond_iff]
  refine ⟨fun hc ⟨u, v⟩ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_,
    fun hjoint u v ↦ (hjoint (u, v)).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt fun w hw ↦ ⟨le_rfl, hw⟩⟩
  rcases Metric.continuousWithinAt_iff.mp (hc v u) (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, h₁⟩
  let u₀ : I := ⟨max 0 ((u : ℝ) - δ₁ / 2), le_max_left _ _,
    max_le zero_le_one (by linarith [le_one u])⟩
  have hu₀_le : u₀ ≤ u := Subtype.coe_le_coe.mp (max_le (nonneg u) (by linarith))
  have hFu₀ : (F u v : ℝ) - (F u₀ v : ℝ) < ε / 2 := by
    have hd := h₁ hu₀_le (by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |max 0 ((u : ℝ) - δ₁ / 2) - (u : ℝ)| < δ₁
      rw [abs_of_nonpos (sub_nonpos.mpr (max_le (nonneg u) (by linarith))), neg_sub]
      linarith [le_max_right (0 : ℝ) ((u : ℝ) - δ₁ / 2)])
    rw [hcomm v u₀, hcomm v u, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hd
    exact (le_abs_self _).trans_lt hd
  rcases Metric.continuousWithinAt_iff.mp (hc u₀ v) (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, h₂⟩
  let v₀ : I := ⟨max 0 ((v : ℝ) - δ₂ / 2), le_max_left _ _,
    max_le zero_le_one (by linarith [le_one v])⟩
  have hv₀_le : v₀ ≤ v := Subtype.coe_le_coe.mp (max_le (nonneg v) (by linarith))
  have hFv₀ : (F u₀ v : ℝ) - (F u₀ v₀ : ℝ) < ε / 2 := by
    have hd := h₂ hv₀_le (by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |max 0 ((v : ℝ) - δ₂ / 2) - (v : ℝ)| < δ₂
      rw [abs_of_nonpos (sub_nonpos.mpr (max_le (nonneg v) (by linarith))), neg_sub]
      linarith [le_max_right (0 : ℝ) ((v : ℝ) - δ₂ / 2)])
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hd; exact (le_abs_self _).trans_lt hd
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), fun q hq_le hq_dist ↦ ?_⟩
  have hu₀_q₁ : u₀ ≤ q.1 := Subtype.coe_le_coe.mp <| max_le (nonneg q.1) (by
    have hfst : |(q.1 : ℝ) - u| < δ₁ / 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        ((le_max_left _ _).trans_lt hq_dist).trans_le (min_le_left _ _)
    linarith [(abs_lt.mp hfst).1])
  have hv₀_q₂ : v₀ ≤ q.2 := Subtype.coe_le_coe.mp <| max_le (nonneg q.2) (by
    have hsnd : |(q.2 : ℝ) - v| < δ₂ / 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        ((le_max_right _ _).trans_lt hq_dist).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hsnd).1])
  have hlow : (F u₀ v₀ : ℝ) ≤ F q.1 q.2 := Subtype.coe_le_coe.mpr (hmono hu₀_q₁ hv₀_q₂)
  have hhigh : (F q.1 q.2 : ℝ) ≤ F u v := Subtype.coe_le_coe.mpr (hmono hq_le.1 hq_le.2)
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
/-- Equivalence between `IsSemiOverlap` and the joint left-continuity formulation. -/
theorem isSemiOverlap_iff_jointLeftContinuous :
    IsSemiOverlap SO ↔
      (∀ u v : I, SO u v = SO v u) ∧ (∀ u v : I, (u : ℝ) * v = 0 → SO u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → SO u v = 1) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → SO u₁ v₁ ≤ SO u₂ v₂) ∧
      (∀ p : I × I, ContinuousWithinAt (fun q : I × I ↦ SO q.1 q.2) (Set.Iic p) p) := by
  rw [isSemiOverlap_iff]
  exact and_congr_right fun hcomm ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hmono ↦ isLeftContinuousSecond_iff_jointLeftContinuous hcomm hmono
/-- Every semi-overlap function forms a Galois residual adjoint pair with $I_{SO}$. -/
theorem IsSemiOverlap.isResidualAdjoint_residualImplication (hSO : IsSemiOverlap SO) :
    IsResidualAdjoint SO (residualImplication SO) :=
  (isLeftContinuousSecond_iff_isResidualAdjoint hSO.mono_right hSO.isRightAnnihilator_zero).mp
    hSO.isLeftContinuousSecond
/-- For any semi-overlap function $SO$, `residualImplication SO u v` attains the maximum. -/
theorem IsSemiOverlap.isGreatest_residualImplication (hSO : IsSemiOverlap SO) (u v : I) :
    IsGreatest {w : I | SO u w ≤ v} (residualImplication SO u v) :=
  (isLeftContinuousSecond_iff_isGreatest_residualImplication hSO.mono_right
    hSO.isRightAnnihilator_zero).mp hSO.isLeftContinuousSecond u v
/-- Pointwise residuation equivalence $SO(u, w) \le v \iff w \le I_{SO}(u, v)$. -/
theorem IsSemiOverlap.le_residualImplication_iff (hSO : IsSemiOverlap SO) (u v w : I) :
    SO u w ≤ v ↔ w ≤ residualImplication SO u v :=
  hSO.isResidualAdjoint_residualImplication u v w
/-- Every semi-overlap function is recovered from $I_{SO}$ as `adjointConjunct`. -/
theorem IsSemiOverlap.eq_adjointConjunct_residualImplication (hSO : IsSemiOverlap SO) :
    SO = adjointConjunct (residualImplication SO) :=
  hSO.isResidualAdjoint_residualImplication.eq_adjointConjunct
/-- For a semi-overlap function, $1$ is neutral iff $SO(u, 1) = u$ for all $u$. -/
theorem IsSemiOverlap.isNeutral_one_iff (hSO : IsSemiOverlap SO) :
    IsNeutral SO 1 ↔ ∀ u : I, SO u 1 = u := by
  simp only [isNeutral_iff, isLeftNeutral_iff, isRightNeutral_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun v ↦ (hSO.comm 1 v).trans (h v), h⟩⟩
/-- Left-neutrality form of `IsSemiOverlap.isNeutral_one_iff`. -/
theorem IsSemiOverlap.isNeutral_one_iff_left (hSO : IsSemiOverlap SO) :
    IsNeutral SO 1 ↔ ∀ v : I, SO 1 v = v := by
  simp only [isNeutral_iff, isLeftNeutral_iff, isRightNeutral_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u ↦ (hSO.comm u 1).trans (h u)⟩⟩
/-- Every binary general overlap function is a semi-overlap function. -/
theorem IsGeneralOverlap.isSemiOverlap {GO : I → I → I} (hGO : IsGeneralOverlap GO) :
    IsSemiOverlap GO :=
  ⟨hGO.comm, hGO.2.1, hGO.2.2.1, fun _ _ _ _ hu hv ↦ hGO.mono hu hv,
    isLeftContinuousSecond_of_continuous hGO.continuous⟩
/-- Every overlap function is a binary general overlap function. -/
theorem IsOverlap.isGeneralOverlap {O : I → I → I} (hO : IsOverlap O) : IsGeneralOverlap O :=
  ⟨hO.comm, fun _ _ h ↦ hO.eq_zero_iff.mpr h, fun _ _ h ↦ hO.eq_one_iff.mpr h,
    fun _ _ _ _ hu hv ↦ hO.mono hu hv, hO.continuous⟩
/-- Every overlap function is a semi-overlap function. -/
theorem IsOverlap.isSemiOverlap {O : I → I → I} (hO : IsOverlap O) : IsSemiOverlap O :=
  hO.isGeneralOverlap.isSemiOverlap
/-- Every overlap function is a quasi-overlap function. -/
theorem IsOverlap.isQuasiOverlap {O : I → I → I} (hO : IsOverlap O) : IsQuasiOverlap O :=
  (isOverlap_iff_isQuasiOverlap_and_continuous.mp hO).1
/-- Every residuated triangular norm is a semi-overlap function. -/
theorem TNorm.IsResiduated.isSemiOverlap {T : _root_.TNorm} (hT : T.IsResiduated) :
    IsSemiOverlap T := by
  refine ⟨T.comm, fun u v h0 ↦ ?_, fun u v h1 ↦ ?_, fun _ _ _ _ hu hv ↦ T.mono hu hv,
    _root_.TNorm.isResiduated_iff_isLeftContinuousSecond.mp hT⟩
  · rcases coe_mul_eq_zero_iff.mp h0 with rfl | rfl <;> [exact T.zero_left v; exact T.zero_right u]
  · rcases coe_mul_eq_one_iff.mp h1 with ⟨rfl, rfl⟩; exact T.one_left 1
/-- The drastic t-norm is not a semi-overlap function. -/
theorem not_isSemiOverlap_drastic : ¬ IsSemiOverlap _root_.TNorm.drastic :=
  fun h ↦ not_isLeftContinuousSecond_drastic h.isLeftContinuousSecond

/-- Discontinuous quasi-overlap equal to $1$ at $(1, 1)$ and $\frac{1}{2} u v$ elsewhere. -/
noncomputable def jumpProdQuasiOverlap (u v : I) : I := by
  classical exact if u = 1 ∧ v = 1 then 1 else halfUnitInterval * (u * v)
lemma jumpProdQuasiOverlap_def :
    jumpProdQuasiOverlap = fun u v ↦ by
      classical exact if u = 1 ∧ v = 1 then 1 else halfUnitInterval * (u * v) := rfl
@[simp, grind =] lemma jumpProdQuasiOverlap_apply (u v : I) [Decidable (u = 1 ∧ v = 1)] :
    jumpProdQuasiOverlap u v = if u = 1 ∧ v = 1 then 1 else halfUnitInterval * (u * v) := by
  dsimp only [jumpProdQuasiOverlap]; split_ifs <;> rfl
/-- `jumpProdQuasiOverlap` is a quasi-overlap function. -/
theorem isQuasiOverlap_jumpProdQuasiOverlap : IsQuasiOverlap jumpProdQuasiOverlap := by
  classical refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp only [jumpProdQuasiOverlap_apply, and_comm, mul_comm u v]
  · simp only [jumpProdQuasiOverlap_apply]; split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩; simp [one_ne_zero]
    · rw [Subtype.ext_iff, Set.Icc.coe_mul, Set.Icc.coe_mul, coe_halfUnitInterval,
        Set.Icc.coe_zero, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left (by norm_num), Or.inr⟩
  · simp only [jumpProdQuasiOverlap_apply]; split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · refine ⟨fun h ↦ ?_, fun hm ↦ False.elim (h1 (coe_mul_eq_one_iff.mp hm))⟩
      have hv := congrArg Subtype.val h
      simp only [Set.Icc.coe_mul, coe_halfUnitInterval, Set.Icc.coe_one] at hv
      nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]
  · simp only [jumpProdQuasiOverlap_apply]; split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact False.elim (h₂ ⟨le_antisymm (le_one u₂) (h₁.1 ▸ hu),
        le_antisymm (le_one v₂) (h₁.2 ▸ hv)⟩)
    · exact le_one _
    · exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (nonneg _) (nonneg _)) (nonneg _)
/-- `jumpProdQuasiOverlap` fails left-continuity and hence is not a semi-overlap function. -/
theorem not_isSemiOverlap_jumpProdQuasiOverlap : ¬ IsSemiOverlap jumpProdQuasiOverlap := by
  classical intro hSO
  have hsup := hSO.isLeftContinuousSecond.map_sSup hSO.mono_right 1 (S := Set.Iio (1 : I))
    ⟨0, zero_lt_one⟩
  rw [sSup_Iio_of_pos zero_lt_one, jumpProdQuasiOverlap_apply, ite_eq_left ⟨rfl, rfl⟩] at hsup
  have hub : sSup (jumpProdQuasiOverlap 1 '' Set.Iio (1 : I)) ≤ halfUnitInterval := by
    refine sSup_le ?_; rintro _ ⟨w, hw, rfl⟩
    have hnot1 : ¬ ((1 : I) = 1 ∧ w = 1) := not_and_of_not_right _ (ne_of_lt hw)
    rw [jumpProdQuasiOverlap_apply, ite_eq_right hnot1, one_mul]
    exact Subtype.coe_le_coe.mp (by
      simpa only [Set.Icc.coe_mul, coe_halfUnitInterval] using
        mul_le_of_le_one_right (by norm_num) (le_one w))
  exact not_lt_of_ge (hsup.le.trans hub) halfUnitInterval_lt_one
/-- Witness of a semi-overlap function that is not a quasi-overlap function. -/
theorem exists_isSemiOverlap_and_not_isQuasiOverlap :
    ∃ SO : I → I → I, IsSemiOverlap SO ∧ ¬ IsQuasiOverlap SO :=
  ⟨_root_.TNorm.lukasiewicz, isGeneralOverlap_lukasiewicz.isSemiOverlap,
    fun h ↦ not_isPositiveBinaryOp_lukasiewicz h.isPositiveBinaryOp⟩
/-- Witness of a quasi-overlap function that is not a semi-overlap function. -/
theorem exists_isQuasiOverlap_and_not_isSemiOverlap :
    ∃ QO : I → I → I, IsQuasiOverlap QO ∧ ¬ IsSemiOverlap QO :=
  ⟨jumpProdQuasiOverlap, isQuasiOverlap_jumpProdQuasiOverlap,
    not_isSemiOverlap_jumpProdQuasiOverlap⟩

end SemiOverlapAndHierarchy

/-! ### Section 3.1 — Concrete families, deflationary and inflationary semi-overlaps -/

section ConcreteExamplesAndScaling

/-- Cutoff-minimum semi-overlap equal to $0$ for $u + v \le a$ and $\min(u, v)$ otherwise. -/
noncomputable def cutoffMinSemiOverlap (a u v : I) : I := by
  classical exact if (u : ℝ) + v ≤ a then 0 else min u v
lemma cutoffMinSemiOverlap_def (a : I) :
    cutoffMinSemiOverlap a = fun u v ↦ by
      classical exact if (u : ℝ) + v ≤ a then 0 else min u v := rfl
@[simp, grind =] lemma cutoffMinSemiOverlap_apply (a u v : I) [Decidable ((u : ℝ) + v ≤ a)] :
    cutoffMinSemiOverlap a u v = if (u : ℝ) + v ≤ a then 0 else min u v := by
  dsimp only [cutoffMinSemiOverlap]; split_ifs <;> rfl
/-- `cutoffMinSemiOverlap a` is a semi-overlap function for every $a \in [0, 1]$. -/
theorem isSemiOverlap_cutoffMinSemiOverlap (a : I) : IsSemiOverlap (cutoffMinSemiOverlap a) := by
  classical refine ⟨fun u v ↦ ?_, fun u v h0 ↦ ?_, fun u v h1 ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_,
    isLeftContinuousSecond_of_add_le_cutoff
      (fun u ↦ continuous_const.min continuous_id) (fun u v ↦ cutoffMinSemiOverlap_apply a u v)⟩
  · simp only [cutoffMinSemiOverlap_apply, add_comm (u : ℝ) v, min_comm u v]
  · simp only [cutoffMinSemiOverlap_apply]; split_ifs
    · rfl
    · exact unitInterval.min_eq_zero_iff.mpr (coe_mul_eq_zero_iff.mp h0)
  · rcases coe_mul_eq_one_iff.mp h1 with ⟨rfl, rfl⟩
    have hnot : ¬ (((1 : I) : ℝ) + (1 : I) ≤ a) := by
      rw [Set.Icc.coe_one]; linarith [le_one a]
    rw [cutoffMinSemiOverlap_apply, ite_eq_right hnot, min_self]
  · simp only [cutoffMinSemiOverlap_apply]
    have hu' : (u₁ : ℝ) ≤ u₂ := hu; have hv' : (v₁ : ℝ) ≤ v₂ := hv
    split_ifs <;> [exact le_rfl; exact nonneg _; linarith; exact min_le_min hu hv]
/-- For $a > 0$, `cutoffMinSemiOverlap a` is not a quasi-overlap function. -/
theorem not_isQuasiOverlap_cutoffMinSemiOverlap {a : I} (ha : 0 < a) :
    ¬ IsQuasiOverlap (cutoffMinSemiOverlap a) := by
  classical intro hQO; have ha' : (0 : ℝ) < a := ha
  let w : I := ⟨(a : ℝ) / 2, by linarith, by linarith [le_one a]⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ by have hv := congrArg Subtype.val h0; dsimp [w] at hv; linarith
  have hzero : cutoffMinSemiOverlap a w w = 0 := by
    rw [cutoffMinSemiOverlap_apply, ite_eq_left (show (w : ℝ) + w ≤ a by dsimp [w]; linarith)]
  exact (hQO.eq_zero_iff_or.mp hzero).elim hw_ne hw_ne

/-- Cutoff-product semi-overlap equal to $0$ for $u + v \le 1$ and $u v$ otherwise. -/
noncomputable def cutoffProdSemiOverlap (u v : I) : I := by
  classical exact if (u : ℝ) + v ≤ 1 then 0 else u * v
lemma cutoffProdSemiOverlap_def :
    cutoffProdSemiOverlap = fun u v ↦ by
      classical exact if (u : ℝ) + v ≤ 1 then 0 else u * v := rfl
@[simp, grind =] lemma cutoffProdSemiOverlap_apply (u v : I) [Decidable ((u : ℝ) + v ≤ 1)] :
    cutoffProdSemiOverlap u v = if (u : ℝ) + v ≤ 1 then 0 else u * v := by
  dsimp only [cutoffProdSemiOverlap]; split_ifs <;> rfl
/-- `cutoffProdSemiOverlap` is a semi-overlap function. -/
theorem isSemiOverlap_cutoffProdSemiOverlap : IsSemiOverlap cutoffProdSemiOverlap := by
  classical refine ⟨fun u v ↦ ?_, fun u v h0 ↦ ?_, fun u v h1 ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_,
    isLeftContinuousSecond_of_add_le_cutoff
      (fun u ↦ Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)
      (fun u v ↦ cutoffProdSemiOverlap_apply u v)⟩
  · simp only [cutoffProdSemiOverlap_apply, add_comm (u : ℝ) v, mul_comm u v]
  · simp only [cutoffProdSemiOverlap_apply]; split_ifs <;> [rfl; exact Subtype.ext h0]
  · rcases coe_mul_eq_one_iff.mp h1 with ⟨rfl, rfl⟩
    rw [cutoffProdSemiOverlap_apply, ite_eq_right (by norm_num), one_mul]
  · simp only [cutoffProdSemiOverlap_apply]
    have hu' : (u₁ : ℝ) ≤ u₂ := hu; have hv' : (v₁ : ℝ) ≤ v₂ := hv
    split_ifs
    · exact le_rfl
    · exact nonneg _
    · linarith
    · exact mul_le_mul hu hv (nonneg _) (nonneg _)
/-- `cutoffProdSemiOverlap` is not a binary general overlap function. -/
theorem not_isGeneralOverlap_cutoffProdSemiOverlap : ¬ IsGeneralOverlap cutoffProdSemiOverlap := by
  classical intro hGO
  have hslice : Continuous (fun u : I ↦ cutoffProdSemiOverlap u threeQuartersUnitInterval) :=
    hGO.continuous.comp (continuous_id.prodMk continuous_const)
  let target : I := ⟨1 / 8, by norm_num, by norm_num⟩
  have hmem : target ∈ Set.Icc (cutoffProdSemiOverlap 0 threeQuartersUnitInterval)
      (cutoffProdSemiOverlap 1 threeQuartersUnitInterval) := by
    rw [hGO.zero_left, cutoffProdSemiOverlap_apply,
      ite_eq_right (by norm_num [coe_threeQuartersUnitInterval]), one_mul]
    exact ⟨nonneg _, Subtype.coe_le_coe.mp (by norm_num [target, coe_threeQuartersUnitInterval])⟩
  rcases intermediate_value_Icc nonneg' hslice.continuousOn hmem with ⟨u, -, hu⟩
  have hval := congrArg Subtype.val hu; dsimp only at hval; rw [cutoffProdSemiOverlap_apply] at hval
  split_ifs at hval with hsum
  · norm_num [target] at hval
  · have hmul : (u : ℝ) * (3 / 4) = 1 / 8 := by
      simpa only [Set.Icc.coe_mul, coe_threeQuartersUnitInterval] using hval
    have hsum' : (u : ℝ) + 3 / 4 > 1 := by
      have : ¬ ((u : ℝ) + (threeQuartersUnitInterval : ℝ) ≤ 1) := hsum
      rw [coe_threeQuartersUnitInterval] at this; linarith
    linarith
/-- $1$ is a neutral element of `cutoffProdSemiOverlap`. -/
theorem isNeutral_one_cutoffProdSemiOverlap : IsNeutral cutoffProdSemiOverlap 1 := by
  classical rw [isSemiOverlap_cutoffProdSemiOverlap.isNeutral_one_iff]; intro u
  by_cases hu : u = 0
  · subst hu; exact isSemiOverlap_cutoffProdSemiOverlap.zero_left 1
  · have hu_pos : (0 : ℝ) < u := Subtype.coe_lt_coe.mpr (unitInterval.pos_iff_ne_zero.mpr hu)
    rw [cutoffProdSemiOverlap_apply, ite_eq_right (by change ¬ ((u : ℝ) + 1 ≤ 1); linarith),
      mul_one]

/-- Non-associative overlap function $SO(u, v) = \min(u, v) \max(u^2, v^2)$ on $[0, 1]$. -/
def minMaxSqSemiOverlap (u v : I) : I := min u v * max (u ^ 2) (v ^ 2)
lemma minMaxSqSemiOverlap_def :
    minMaxSqSemiOverlap = fun u v ↦ min u v * max (u ^ 2) (v ^ 2) := rfl
@[simp, grind =] lemma minMaxSqSemiOverlap_apply (u v : I) :
    minMaxSqSemiOverlap u v = min u v * max (u ^ 2) (v ^ 2) := rfl
/-- `minMaxSqSemiOverlap` is an overlap function. -/
theorem isOverlap_minMaxSqSemiOverlap : IsOverlap minMaxSqSemiOverlap := by
  refine ⟨fun u v ↦ by simp [min_comm, max_comm], fun u v ↦ ?_, fun u v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, ?_⟩
  · rw [minMaxSqSemiOverlap_apply, Subtype.ext_iff, Set.Icc.coe_mul, Set.Icc.coe_zero,
      mul_eq_zero]
    refine ⟨?_, fun h ↦ Or.inl ?_⟩
    · rintro (hmin | hmax)
      · exact (unitInterval.min_eq_zero_iff.mp (Subtype.ext hmin)).elim
          (fun hu0 ↦ by rw [hu0, Set.Icc.coe_zero, zero_mul])
          (fun hv0 ↦ by rw [hv0, Set.Icc.coe_zero, mul_zero])
      · have hu0 : (u : ℝ) = 0 :=
          sq_eq_zero_iff.mp (le_antisymm
            ((le_max_left ((u : ℝ) ^ 2) ((v : ℝ) ^ 2)).trans_eq hmax) (sq_nonneg _))
        rw [hu0, zero_mul]
    · exact congrArg Subtype.val (unitInterval.min_eq_zero_iff.mpr (coe_mul_eq_zero_iff.mp h))
  · rw [minMaxSqSemiOverlap_apply, Subtype.ext_iff, Set.Icc.coe_mul, Set.Icc.coe_one]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmin1 : min u v = 1 := Subtype.ext <| le_antisymm (le_one _)
        (by nlinarith [nonneg (min u v), le_one (min u v),
          nonneg (max (u ^ 2) (v ^ 2)), le_one (max (u ^ 2) (v ^ 2)),
          Set.Icc.coe_one (R := ℝ)])
      have hu1 : u = 1 := le_antisymm (le_one u) (hmin1 ▸ min_le_left u v)
      have hv1 : v = 1 := le_antisymm (le_one v) (hmin1 ▸ min_le_right u v)
      rw [hu1, hv1, Set.Icc.coe_one, mul_one]
    · rcases coe_mul_eq_one_iff.mp h with ⟨rfl, rfl⟩; simp
  · exact mul_le_mul (min_le_min hu hv)
      (max_le_max (pow_le_pow_left₀ (nonneg _) hu 2) (pow_le_pow_left₀ (nonneg _) hv 2))
      (nonneg _) (nonneg _)
  · exact (continuous_fst.min continuous_snd).mul
      ((continuous_fst.pow 2).max (continuous_snd.pow 2))
/-- `minMaxSqSemiOverlap` is a semi-overlap function. -/
theorem isSemiOverlap_minMaxSqSemiOverlap : IsSemiOverlap minMaxSqSemiOverlap :=
  isOverlap_minMaxSqSemiOverlap.isSemiOverlap
/-- $1$ is a neutral element of `minMaxSqSemiOverlap`. -/
theorem isNeutral_one_minMaxSqSemiOverlap : IsNeutral minMaxSqSemiOverlap 1 := by
  rw [isSemiOverlap_minMaxSqSemiOverlap.isNeutral_one_iff]; intro u
  have hmin : min u (1 : I) = u := min_eq_left (le_one u)
  have hmax : max (u ^ 2) ((1 : I) ^ 2) = 1 := by
    rw [one_pow]; exact max_eq_right (le_one (u ^ 2))
  rw [minMaxSqSemiOverlap_apply, hmin, hmax, mul_one]
/-- `minMaxSqSemiOverlap` is not associative. -/
theorem not_assoc_minMaxSqSemiOverlap :
    ¬ ∀ u v w : I,
      minMaxSqSemiOverlap u (minMaxSqSemiOverlap v w) =
        minMaxSqSemiOverlap (minMaxSqSemiOverlap u v) w := by
  intro h
  have hval := congrArg Subtype.val
    (h halfUnitInterval threeQuartersUnitInterval threeQuartersUnitInterval)
  have h1 : (halfUnitInterval : ℝ) = 1 / 2 := coe_halfUnitInterval
  have h2 : (threeQuartersUnitInterval : ℝ) = 3 / 4 := coe_threeQuartersUnitInterval
  have hm : ∀ a b : I, ((min a b : I) : ℝ) = min (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  have hM : ∀ a b : I, ((max a b : I) : ℝ) = max (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  simp only [minMaxSqSemiOverlap_apply, Set.Icc.coe_mul, hm, hM, Set.Icc.coe_pow] at hval
  rw [h1, h2] at hval; norm_num at hval

/-- Power-product overlap family $SO_p(u, v) = u^p v^p$ on $[0, 1]$ for $p > 0$. -/
noncomputable def powProdSemiOverlap (p : ℝ) (u v : I) : I :=
  if hp : 0 < p then
    ⟨(u : ℝ) ^ p * (v : ℝ) ^ p,
      mul_nonneg (Real.rpow_nonneg (nonneg u) p) (Real.rpow_nonneg (nonneg v) p), by
        rw [← Real.mul_rpow (nonneg u) (nonneg v)]
        exact Real.rpow_le_one (mul_nonneg (nonneg u) (nonneg v))
          ((mul_le_of_le_one_right (nonneg u) (le_one v)).trans (le_one u)) hp.le⟩
  else u * v
lemma powProdSemiOverlap_def (p : ℝ) :
    powProdSemiOverlap p = fun u v ↦ if hp : 0 < p then
        ⟨(u : ℝ) ^ p * (v : ℝ) ^ p,
          mul_nonneg (Real.rpow_nonneg (nonneg u) p) (Real.rpow_nonneg (nonneg v) p), by
            rw [← Real.mul_rpow (nonneg u) (nonneg v)]
            exact Real.rpow_le_one (mul_nonneg (nonneg u) (nonneg v))
              ((mul_le_of_le_one_right (nonneg u) (le_one v)).trans (le_one u)) hp.le⟩
      else u * v := rfl
@[simp, grind =] lemma coe_powProdSemiOverlap_of_pos {p : ℝ} (hp : 0 < p) (u v : I) :
    (powProdSemiOverlap p u v : ℝ) = (u : ℝ) ^ p * (v : ℝ) ^ p := by
  simp [powProdSemiOverlap, hp]
/-- For every $p > 0$, `powProdSemiOverlap p` is an overlap function. -/
theorem isOverlap_powProdSemiOverlap {p : ℝ} (hp : 0 < p) :
    IsOverlap (powProdSemiOverlap p) := by
  have hprod_le : ∀ u v : I, (u : ℝ) * v ≤ 1 := fun u v ↦
    (mul_le_of_le_one_right (nonneg u) (le_one v)).trans (le_one u)
  refine ⟨fun u v ↦ Subtype.ext (by simp [hp, mul_comm]), fun u v ↦ ?_, fun u v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, ?_⟩
  · rw [Subtype.ext_iff, coe_powProdSemiOverlap_of_pos hp, Set.Icc.coe_zero,
      ← Real.mul_rpow (nonneg u) (nonneg v),
      Real.rpow_eq_zero_iff_of_nonneg (mul_nonneg (nonneg u) (nonneg v))]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp.ne'⟩⟩
  · rw [Subtype.ext_iff, coe_powProdSemiOverlap_of_pos hp, Set.Icc.coe_one,
      ← Real.mul_rpow (nonneg u) (nonneg v)]
    refine ⟨fun h ↦ le_antisymm (hprod_le u v) ?_, fun h ↦ by rw [h, Real.one_rpow]⟩
    by_contra hlt
    exact ne_of_lt (Real.rpow_lt_one (mul_nonneg (nonneg u) (nonneg v)) (lt_of_not_ge hlt) hp) h
  · rw [← Subtype.coe_le_coe, coe_powProdSemiOverlap_of_pos hp, coe_powProdSemiOverlap_of_pos hp]
    exact mul_le_mul (Real.rpow_le_rpow (nonneg u₁) hu hp.le)
      (Real.rpow_le_rpow (nonneg v₁) hv hp.le)
      (Real.rpow_nonneg (nonneg v₁) p) (Real.rpow_nonneg (nonneg u₂) p)
  · have heq : (fun q : I × I ↦ powProdSemiOverlap p q.1 q.2) =
        fun q : I × I ↦ ⟨(q.1 : ℝ) ^ p * (q.2 : ℝ) ^ p,
          (coe_powProdSemiOverlap_of_pos hp q.1 q.2) ▸ (powProdSemiOverlap p q.1 q.2).2⟩ :=
      funext fun q ↦ Subtype.ext (coe_powProdSemiOverlap_of_pos hp q.1 q.2)
    rw [heq]
    exact Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le).mul
        ((continuous_subtype_val.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp.le)) _
/-- For every $p > 0$, `powProdSemiOverlap p` is a semi-overlap function. -/
theorem isSemiOverlap_powProdSemiOverlap {p : ℝ} (hp : 0 < p) :
    IsSemiOverlap (powProdSemiOverlap p) :=
  (isOverlap_powProdSemiOverlap hp).isSemiOverlap
/-- For $p > 0$ with $p \ne 1$, `powProdSemiOverlap p` is not associative. -/
theorem not_assoc_powProdSemiOverlap {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    ¬ ∀ u v w : I,
      powProdSemiOverlap p u (powProdSemiOverlap p v w) =
        powProdSemiOverlap p (powProdSemiOverlap p u v) w := by
  intro hassoc
  have hval := congrArg Subtype.val (hassoc halfUnitInterval 1 1)
  simp only [coe_powProdSemiOverlap_of_pos hp, Set.Icc.coe_one, Real.one_rpow, mul_one,
    coe_halfUnitInterval, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hval
  have hlog := congrArg Real.log hval
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
  have hpeq : p = p * p := mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne hlog
  exact hp1 (mul_left_cancel₀ hp.ne' (hpeq.symm.trans (mul_one p).symm))
/-- For $p > 0$ with $p \ne 1$, $1$ is not a neutral element of `powProdSemiOverlap p`. -/
theorem not_isNeutral_one_powProdSemiOverlap {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    ¬ IsNeutral (powProdSemiOverlap p) 1 := by
  intro hneut
  have hval := congrArg Subtype.val
    ((isSemiOverlap_powProdSemiOverlap hp).isNeutral_one_iff.mp hneut halfUnitInterval)
  rw [coe_powProdSemiOverlap_of_pos hp, Set.Icc.coe_one, Real.one_rpow, mul_one,
    coe_halfUnitInterval] at hval
  have hlog := congrArg Real.log hval; rw [Real.log_rpow (by norm_num)] at hlog
  exact hp1 (mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne
    (hlog.trans (one_mul _).symm))

/-- A semi-overlap function $SO$ is deflationary if $SO(u, 1) \le u$ for all $u \in [0, 1]$. -/
def IsDeflationarySemiOverlap (SO : I → I → I) : Prop := IsSemiOverlap SO ∧ ∀ u : I, SO u 1 ≤ u
lemma isDeflationarySemiOverlap_def (SO : I → I → I) :
    IsDeflationarySemiOverlap SO = (IsSemiOverlap SO ∧ ∀ u : I, SO u 1 ≤ u) := rfl
@[simp, grind =] lemma isDeflationarySemiOverlap_iff {SO : I → I → I} :
    IsDeflationarySemiOverlap SO ↔ IsSemiOverlap SO ∧ ∀ u : I, SO u 1 ≤ u := Iff.rfl
lemma IsDeflationarySemiOverlap.isSemiOverlap {SO : I → I → I}
    (h : IsDeflationarySemiOverlap SO) : IsSemiOverlap SO := h.1
lemma IsDeflationarySemiOverlap.apply_one_le {SO : I → I → I}
    (h : IsDeflationarySemiOverlap SO) (u : I) : SO u 1 ≤ u := h.2 u

/-- A semi-overlap function $SO$ is inflationary if $u \le SO(u, 1)$ for all $u \in [0, 1]$. -/
def IsInflationarySemiOverlap (SO : I → I → I) : Prop := IsSemiOverlap SO ∧ ∀ u : I, u ≤ SO u 1
lemma isInflationarySemiOverlap_def (SO : I → I → I) :
    IsInflationarySemiOverlap SO = (IsSemiOverlap SO ∧ ∀ u : I, u ≤ SO u 1) := rfl
@[simp, grind =] lemma isInflationarySemiOverlap_iff {SO : I → I → I} :
    IsInflationarySemiOverlap SO ↔ IsSemiOverlap SO ∧ ∀ u : I, u ≤ SO u 1 := Iff.rfl
lemma IsInflationarySemiOverlap.isSemiOverlap {SO : I → I → I}
    (h : IsInflationarySemiOverlap SO) : IsSemiOverlap SO := h.1
lemma IsInflationarySemiOverlap.le_apply_one {SO : I → I → I}
    (h : IsInflationarySemiOverlap SO) (u : I) : u ≤ SO u 1 := h.2 u
/-- A semi-overlap function is both deflationary and inflationary iff $1$ is neutral. -/
theorem isDeflationary_and_isInflationary_iff_isNeutral_one {SO : I → I → I}
    (hSO : IsSemiOverlap SO) :
    IsDeflationarySemiOverlap SO ∧ IsInflationarySemiOverlap SO ↔ IsNeutral SO 1 := by
  rw [isDeflationarySemiOverlap_iff, isInflationarySemiOverlap_iff, hSO.isNeutral_one_iff]
  exact ⟨fun ⟨⟨_, hd⟩, ⟨_, hi⟩⟩ u ↦ le_antisymm (hd u) (hi u),
    fun h ↦ ⟨⟨hSO, fun u ↦ (h u).le⟩, ⟨hSO, fun u ↦ (h u).ge⟩⟩⟩
/-- For $p > 1$, `powProdSemiOverlap p` is deflationary. -/
theorem isDeflationarySemiOverlap_powProdSemiOverlap {p : ℝ} (hp : 1 < p) :
    IsDeflationarySemiOverlap (powProdSemiOverlap p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨isSemiOverlap_powProdSemiOverlap hp0, fun u ↦ Subtype.coe_le_coe.mp ?_⟩
  rw [coe_powProdSemiOverlap_of_pos hp0, Set.Icc.coe_one, Real.one_rpow, mul_one]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' (nonneg u) (le_one u) zero_le_one hp.le
/-- For $0 < p < 1$, `powProdSemiOverlap p` is inflationary. -/
theorem isInflationarySemiOverlap_powProdSemiOverlap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsInflationarySemiOverlap (powProdSemiOverlap p) := by
  refine ⟨isSemiOverlap_powProdSemiOverlap hp0, fun u ↦ Subtype.coe_le_coe.mp ?_⟩
  rw [coe_powProdSemiOverlap_of_pos hp0, Set.Icc.coe_one, Real.one_rpow, mul_one]
  exact Real.self_le_rpow_of_le_one (nonneg u) (le_one u) hp1.le

end ConcreteExamplesAndScaling

/-! ### Section 3.1 — Rational representation, counterexample, sharp repair, and convexity -/

section RationalRepresentationAndConvexity

/-- Product numerator witness $f(u, v) = u v$ on $[0, 1]^2$ for the rational-quotient
right-continuity counterexample. -/
def thm36CounterexampleF (u v : I) : I := u * v
lemma thm36CounterexampleF_def : thm36CounterexampleF = fun u v ↦ u * v := rfl
@[simp, grind =] lemma thm36CounterexampleF_apply (u v : I) :
    thm36CounterexampleF u v = u * v := rfl

/-- Denominator-complement witness $g(u, v)$ equal to $0$ at $(1, 1)$, $1/2$ when
$\min(u, v) \ge 1/2$ with $(u, v) \ne (1, 1)$, and $1$ when $\min(u, v) < 1/2$. -/
noncomputable def thm36CounterexampleG (u v : I) : I := by
  classical exact if u = 1 ∧ v = 1 then 0 else if halfUnitInterval ≤ min u v then halfUnitInterval
    else 1
lemma thm36CounterexampleG_def :
    thm36CounterexampleG = fun u v ↦ by
      classical exact if u = 1 ∧ v = 1 then 0
        else if halfUnitInterval ≤ min u v then halfUnitInterval else 1 := rfl
@[simp, grind =] lemma thm36CounterexampleG_apply (u v : I) [Decidable (u = 1 ∧ v = 1)]
    [Decidable (halfUnitInterval ≤ min u v)] :
    thm36CounterexampleG u v =
      if u = 1 ∧ v = 1 then 0 else if halfUnitInterval ≤ min u v then halfUnitInterval else 1 := by
  dsimp only [thm36CounterexampleG]; split_ifs <;> rfl
/-- Positivity of `thm36CounterexampleF + thm36CounterexampleG`. -/
theorem thm36Counterexample_add_pos (u v : I) :
    0 < (thm36CounterexampleF u v : ℝ) + thm36CounterexampleG u v := by
  classical rw [thm36CounterexampleF_apply, thm36CounterexampleG_apply]
  split_ifs with h1 hmin
  · rcases h1 with ⟨rfl, rfl⟩; norm_num
  · have hfg : (0 : ℝ) ≤ (u : ℝ) * v := mul_nonneg (nonneg u) (nonneg v)
    simp only [Set.Icc.coe_mul, coe_halfUnitInterval]; linarith
  · have hfg : (0 : ℝ) ≤ (u : ℝ) * v := mul_nonneg (nonneg u) (nonneg v)
    simp only [Set.Icc.coe_mul, Set.Icc.coe_one]; linarith
/-- Non-vanishing of `thm36CounterexampleF + thm36CounterexampleG`. -/
theorem thm36Counterexample_add_ne_zero (u v : I) :
    (thm36CounterexampleF u v : ℝ) + thm36CounterexampleG u v ≠ 0 :=
  (thm36Counterexample_add_pos u v).ne'

/-- Rational quotient `f / (f + g)` built from `thm36CounterexampleF` and `thm36CounterexampleG`. -/
noncomputable def thm36CounterexampleSO (u v : I) : I :=
  ⟨(thm36CounterexampleF u v : ℝ) /
      ((thm36CounterexampleF u v : ℝ) + thm36CounterexampleG u v),
    div_nonneg (nonneg _) (thm36Counterexample_add_pos u v).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right (nonneg _)) (thm36Counterexample_add_pos u v).le⟩
lemma thm36CounterexampleSO_def :
    thm36CounterexampleSO = fun u v ↦
      ⟨(thm36CounterexampleF u v : ℝ) /
          ((thm36CounterexampleF u v : ℝ) + thm36CounterexampleG u v),
        div_nonneg (nonneg _) (thm36Counterexample_add_pos u v).le,
        div_le_one_of_le₀ (le_add_of_nonneg_right (nonneg _))
          (thm36Counterexample_add_pos u v).le⟩ := rfl
@[simp, grind =] lemma coe_thm36CounterexampleSO (u v : I) :
    (thm36CounterexampleSO u v : ℝ) =
      (thm36CounterexampleF u v : ℝ) /
        ((thm36CounterexampleF u v : ℝ) + thm36CounterexampleG u v) := rfl
/-- Commutativity of `thm36CounterexampleF` and `thm36CounterexampleG`. -/
theorem thm36Counterexample_comm :
    (∀ u v : I, thm36CounterexampleF u v = thm36CounterexampleF v u) ∧
      (∀ u v : I, thm36CounterexampleG u v = thm36CounterexampleG v u) := by
  classical refine ⟨fun u v ↦ mul_comm u v, fun u v ↦ ?_⟩
  simp only [thm36CounterexampleG_apply, and_comm, min_comm u v]
/-- Boundary conditions for `thm36CounterexampleF` and `thm36CounterexampleG`. -/
theorem thm36Counterexample_boundary :
    (∀ u v : I, (u : ℝ) * v = 0 → thm36CounterexampleF u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → thm36CounterexampleG u v = 0) := by
  classical refine ⟨fun u v h0 ↦ Subtype.ext h0, fun u v h1 ↦ ?_⟩
  rcases coe_mul_eq_one_iff.mp h1 with ⟨rfl, rfl⟩; simp [thm36CounterexampleG_apply]
/-- Monotonicity of `thm36CounterexampleF` and antitonicity of `thm36CounterexampleG`. -/
theorem thm36Counterexample_monotone_antitone :
    (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
        thm36CounterexampleF u₁ v₁ ≤ thm36CounterexampleF u₂ v₂) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
        thm36CounterexampleG u₂ v₂ ≤ thm36CounterexampleG u₁ v₁) := by
  classical refine ⟨fun _ _ _ _ hu hv ↦ mul_le_mul hu hv (nonneg _) (nonneg _),
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  simp only [thm36CounterexampleG_apply]
  by_cases h₂ : u₂ = 1 ∧ v₂ = 1
  · rw [ite_eq_left h₂]; exact nonneg _
  · by_cases h₁ : u₁ = 1 ∧ v₁ = 1
    · exact False.elim (h₂ ⟨le_antisymm (le_one u₂) (h₁.1 ▸ hu),
        le_antisymm (le_one v₂) (h₁.2 ▸ hv)⟩)
    · rw [ite_eq_right h₂, ite_eq_right h₁]
      split_ifs with hm₂ hm₁ hm₁
      · exact le_rfl
      · exact Subtype.coe_le_coe.mp (by norm_num [coe_halfUnitInterval])
      · exact False.elim (hm₂ (hm₁.trans (min_le_min hu hv)))
      · exact le_rfl
/-- Joint continuity of `thm36CounterexampleF`. -/
theorem continuous_thm36CounterexampleF :
    Continuous (fun p : I × I ↦ thm36CounterexampleF p.1 p.2) :=
  _root_.TNorm.continuous_product
/-- Joint right-continuity of `thm36CounterexampleG` on $[0, 1]^2$. -/
theorem jointRightContinuous_thm36CounterexampleG (p : I × I) :
    ContinuousWithinAt (fun q : I × I ↦ thm36CounterexampleG q.1 q.2) (Set.Ici p) p := by
  classical rcases p with ⟨u, v⟩
  by_cases h1 : u = 1 ∧ v = 1
  · have hconst : ∀ q ∈ Set.Ici (u, v), thm36CounterexampleG q.1 q.2 = 0 := fun q hq ↦ by
      have hq1 : q.1 = 1 ∧ q.2 = 1 :=
        ⟨le_antisymm (le_one q.1) (h1.1 ▸ hq.1), le_antisymm (le_one q.2) (h1.2 ▸ hq.2)⟩
      rw [thm36CounterexampleG_apply, ite_eq_left hq1]
    exact continuousWithinAt_const.congr hconst (hconst (u, v) ⟨le_rfl, le_rfl⟩)
  · by_cases hmin : halfUnitInterval ≤ min u v
    · have hlt : (min u v : ℝ) < 1 := by
        by_contra hge
        have hmv : min u v = 1 := Subtype.ext (le_antisymm (le_one _) (not_lt.mp hge))
        exact h1 ⟨le_antisymm (le_one u) (hmv ▸ min_le_left u v),
          le_antisymm (le_one v) (hmv ▸ min_le_right u v)⟩
      refine (continuousWithinAt_const (x := (u, v)) (s := Set.Ici (u, v))
        (b := halfUnitInterval)).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
          ⟨1 - (min u v : ℝ), sub_pos.mpr hlt, fun q hq_dist hq_ge ↦ ?_⟩)) ?_
      · have hnot1 : ¬ (q.1 = 1 ∧ q.2 = 1) := by
          rintro ⟨hq1, hq2⟩
          have hd : min (u : ℝ) v = u ∨ min (u : ℝ) v = v := by
            simpa [Subtype.ext_iff] using min_choice u v
          rcases hd with hmu | hmv
          · have hq1' : |(1 : ℝ) - u| < 1 - min (u : ℝ) v := by
              simpa [hq1, Subtype.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hq_dist
            linarith [abs_of_nonneg (sub_nonneg.mpr (le_one u))]
          · have hq2' : |(1 : ℝ) - v| < 1 - min (u : ℝ) v := by
              simpa [hq2, Subtype.dist_eq, Real.dist_eq] using (le_max_right _ _).trans_lt hq_dist
            linarith [abs_of_nonneg (sub_nonneg.mpr (le_one v))]
        dsimp only; rw [thm36CounterexampleG_apply, ite_eq_right hnot1,
          ite_eq_left (hmin.trans (min_le_min hq_ge.1 hq_ge.2))]
      · rw [thm36CounterexampleG_apply, ite_eq_right h1, ite_eq_left hmin]
    · have hlt : (min u v : ℝ) < 1 / 2 := by
        have hltI : min u v < halfUnitInterval := lt_of_not_ge hmin
        rw [← coe_halfUnitInterval]; exact Subtype.coe_lt_coe.mpr hltI
      refine (continuousWithinAt_const (x := (u, v)) (s := Set.Ici (u, v))
        (b := (1 : I))).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
          ⟨1 / 2 - (min u v : ℝ), sub_pos.mpr hlt, fun q hq_dist _ ↦ ?_⟩)) ?_
      · have hqmin_lt : ¬ (halfUnitInterval ≤ min q.1 q.2) := by
          rw [not_le, ← Subtype.coe_lt_coe, coe_halfUnitInterval]
          rcases min_choice u v with hmu | hmv
          · have hmu' : (min u v : ℝ) = u := congrArg Subtype.val hmu
            have hd : |(q.1 : ℝ) - u| < 1 / 2 - min (u : ℝ) v := by
              simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hq_dist
            exact (Subtype.coe_le_coe.mpr (min_le_left q.1 q.2)).trans_lt
              (by linarith [(abs_lt.mp hd).2])
          · have hmv' : (min u v : ℝ) = v := congrArg Subtype.val hmv
            have hd : |(q.2 : ℝ) - v| < 1 / 2 - min (u : ℝ) v := by
              simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_right _ _).trans_lt hq_dist
            exact (Subtype.coe_le_coe.mpr (min_le_right q.1 q.2)).trans_lt
              (by linarith [(abs_lt.mp hd).2])
        have hnot1 : ¬ (q.1 = 1 ∧ q.2 = 1) := by
          rintro ⟨hq1, hq2⟩
          exact hqmin_lt ((by rw [hq1, hq2, min_self] : min q.1 q.2 = 1) ▸
            halfUnitInterval_lt_one.le)
        dsimp only; rw [thm36CounterexampleG_apply, ite_eq_right hnot1, ite_eq_right hqmin_lt]
      · rw [thm36CounterexampleG_apply, ite_eq_right h1, ite_eq_right hmin]
/-- Joint right-continuity of `thm36CounterexampleF + thm36CounterexampleG`. -/
theorem jointRightContinuous_thm36Counterexample_add (p : I × I) :
    ContinuousWithinAt
      (fun q : I × I ↦ (thm36CounterexampleF q.1 q.2 : ℝ) + thm36CounterexampleG q.1 q.2)
      (Set.Ici p) p :=
  (continuous_subtype_val.comp continuous_thm36CounterexampleF).continuousWithinAt.add
    (continuous_subtype_val.continuousAt.comp_continuousWithinAt
      (jointRightContinuous_thm36CounterexampleG p))
/-- Second-variable right-continuity of `thm36CounterexampleF + thm36CounterexampleG`. -/
theorem rightContinuousSecond_thm36Counterexample_add (u v : I) :
    ContinuousWithinAt
      (fun w : I ↦ (thm36CounterexampleF u w : ℝ) + thm36CounterexampleG u w)
      (Set.Ici v) v :=
  (jointRightContinuous_thm36Counterexample_add (u, v)).comp
    (continuous_const.prodMk continuous_id).continuousWithinAt fun _ hw ↦ ⟨le_rfl, hw⟩
/-- `thm36CounterexampleSO` is not left-continuous at $(1, 1/2)$ and fails `IsSemiOverlap`. -/
theorem not_isSemiOverlap_thm36CounterexampleSO : ¬ IsSemiOverlap thm36CounterexampleSO := by
  classical intro hSO
  have hsup := hSO.isLeftContinuousSecond.map_sSup hSO.mono_right 1
    (S := Set.Iio halfUnitInterval) ⟨0, zero_lt_halfUnitInterval⟩
  rw [sSup_Iio_of_pos zero_lt_halfUnitInterval] at hsup
  have hlhs : (thm36CounterexampleSO 1 halfUnitInterval : ℝ) = 1 / 2 := by
    have hnot1 : ¬ ((1 : I) = 1 ∧ halfUnitInterval = 1) :=
      not_and_of_not_right _ halfUnitInterval_ne_one
    have hmin : halfUnitInterval ≤ min 1 halfUnitInterval :=
      le_min halfUnitInterval_lt_one.le le_rfl
    rw [coe_thm36CounterexampleSO, thm36CounterexampleF_apply, one_mul,
      thm36CounterexampleG_apply, ite_eq_right hnot1, ite_eq_left hmin, coe_halfUnitInterval]
    norm_num
  have hub : sSup (thm36CounterexampleSO 1 '' Set.Iio halfUnitInterval) ≤
      (⟨1 / 3, by norm_num, by norm_num⟩ : I) := by
    refine sSup_le ?_; rintro _ ⟨w, hw, rfl⟩
    have hw_lt : w < halfUnitInterval := hw
    have hnot1 : ¬ ((1 : I) = 1 ∧ w = 1) :=
      not_and_of_not_right _ (ne_of_lt (hw_lt.trans halfUnitInterval_lt_one))
    have hmin : ¬ (halfUnitInterval ≤ min 1 w) := by
      have hmin1w : min (1 : I) w = w := min_eq_right (le_one w)
      rw [hmin1w]; exact not_le_of_gt hw_lt
    rw [← Subtype.coe_le_coe, coe_thm36CounterexampleSO, thm36CounterexampleF_apply, one_mul,
      thm36CounterexampleG_apply, ite_eq_right hnot1, ite_eq_right hmin, Set.Icc.coe_one]
    have hw_real : (w : ℝ) < 1 / 2 := Subtype.coe_lt_coe.mpr hw_lt
    change (w : ℝ) / ((w : ℝ) + 1) ≤ 1 / 3; rw [div_le_iff₀ (by linarith [nonneg w])]; linarith
  have hle : (thm36CounterexampleSO 1 halfUnitInterval : ℝ) ≤ 1 / 3 :=
    Subtype.coe_le_coe.mpr (hsup.le.trans hub)
  linarith
/-- Bundled rational-quotient counterexample: there exist $SO, f, g : [0, 1]^2 \to [0, 1]$ with
$SO = f / (f + g)$, $f + g \ne 0$, commutative $f$ and $g$, $f(u, v) = 0$ when $u v = 0$,
$g(u, v) = 0$ when $u v = 1$, monotone $f$, antitone $g$, second-variable left-continuous $f$, and
both joint and second-variable right-continuous $f + g$, yet $SO$ is not a semi-overlap function. -/
theorem exists_div_add_printed_and_not_isSemiOverlap :
    ∃ SO f g : I → I → I,
      (∀ u v : I, (SO u v : ℝ) = (f u v : ℝ) / ((f u v : ℝ) + g u v)) ∧
      (∀ u v : I, (f u v : ℝ) + g u v ≠ 0) ∧
      (∀ u v : I, f u v = f v u) ∧ (∀ u v : I, g u v = g v u) ∧
      (∀ u v : I, (u : ℝ) * v = 0 → f u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → g u v = 0) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → f u₁ v₁ ≤ f u₂ v₂) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → g u₂ v₂ ≤ g u₁ v₁) ∧
      IsLeftContinuousSecond f ∧
      (∀ p : I × I,
        ContinuousWithinAt (fun q : I × I ↦ (f q.1 q.2 : ℝ) + g q.1 q.2) (Set.Ici p) p) ∧
      (∀ u v : I, ContinuousWithinAt (fun w : I ↦ (f u w : ℝ) + g u w) (Set.Ici v) v) ∧
      ¬ IsSemiOverlap SO :=
  ⟨thm36CounterexampleSO, thm36CounterexampleF, thm36CounterexampleG,
    coe_thm36CounterexampleSO, thm36Counterexample_add_ne_zero,
    thm36Counterexample_comm.1, thm36Counterexample_comm.2,
    thm36Counterexample_boundary.1, thm36Counterexample_boundary.2,
    thm36Counterexample_monotone_antitone.1, thm36Counterexample_monotone_antitone.2,
    isLeftContinuousSecond_iff.mpr fun _ _ ↦
      (continuous_thm36CounterexampleF.comp
        (continuous_const.prodMk continuous_id)).continuousWithinAt,
    jointRightContinuous_thm36Counterexample_add,
    rightContinuousSecond_thm36Counterexample_add,
    not_isSemiOverlap_thm36CounterexampleSO⟩
private lemma exists_div_add_witness {SO : I → I → I} (hSO : IsSemiOverlap SO) :
    ∃ f g : I → I → I,
      (∀ u v : I, (SO u v : ℝ) = (f u v : ℝ) / ((f u v : ℝ) + g u v)) ∧
      (∀ u v : I, (f u v : ℝ) + g u v ≠ 0) ∧
      (∀ u v : I, f u v = f v u) ∧ (∀ u v : I, g u v = g v u) ∧
      (∀ u v : I, (u : ℝ) * v = 0 → f u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → g u v = 0) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → f u₁ v₁ ≤ f u₂ v₂) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → g u₂ v₂ ≤ g u₁ v₁) ∧
      IsLeftContinuousSecond f ∧ IsLeftContinuousSecond g := by
  refine ⟨SO, fun u v ↦ σ (SO u v), fun u v ↦ by simp [coe_symm_eq],
    fun u v ↦ by simp [coe_symm_eq], hSO.comm, fun u v ↦ congrArg σ (hSO.comm u v),
    fun u v h0 ↦ hSO.eq_zero_of_mul_eq_zero h0,
    fun u v h1 ↦ by dsimp only; rw [hSO.eq_one_of_mul_eq_one h1, symm_one],
    fun _ _ _ _ hu hv ↦ hSO.mono hu hv, fun _ _ _ _ hu hv ↦ symm_le_symm.mpr (hSO.mono hu hv),
    hSO.isLeftContinuousSecond, isLeftContinuousSecond_iff.mpr fun u v ↦
      continuous_symm.continuousAt.comp_continuousWithinAt
        (isLeftContinuousSecond_iff.mp hSO.isLeftContinuousSecond u v)⟩
/-- Every semi-overlap function $SO$ admits a quotient representation $SO = f / (f + g)$ (taking
$f = SO$ and $g = \sigma \circ SO$) with $f + g \ne 0$, commutative $f$ and $g$, $f(u, v) = 0$ when
$u v = 0$, $g(u, v) = 0$ when $u v = 1$, monotone $f$, antitone $g$, second-variable
left-continuous $f$, and second-variable right-continuous $f + g$. -/
theorem IsSemiOverlap.exists_div_add_printed {SO : I → I → I} (hSO : IsSemiOverlap SO) :
    ∃ f g : I → I → I,
      (∀ u v : I, (SO u v : ℝ) = (f u v : ℝ) / ((f u v : ℝ) + g u v)) ∧
      (∀ u v : I, (f u v : ℝ) + g u v ≠ 0) ∧
      (∀ u v : I, f u v = f v u) ∧ (∀ u v : I, g u v = g v u) ∧
      (∀ u v : I, (u : ℝ) * v = 0 → f u v = 0) ∧
      (∀ u v : I, (u : ℝ) * v = 1 → g u v = 0) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → f u₁ v₁ ≤ f u₂ v₂) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → g u₂ v₂ ≤ g u₁ v₁) ∧
      IsLeftContinuousSecond f ∧
      (∀ u v : I, ContinuousWithinAt (fun w : I ↦ (f u w : ℝ) + g u w) (Set.Ici v) v) := by
  refine ⟨SO, fun u v ↦ σ (SO u v), fun u v ↦ by simp [coe_symm_eq],
    fun u v ↦ by simp [coe_symm_eq], hSO.comm, fun u v ↦ congrArg σ (hSO.comm u v),
    fun u v h0 ↦ hSO.eq_zero_of_mul_eq_zero h0,
    fun u v h1 ↦ by dsimp only; rw [hSO.eq_one_of_mul_eq_one h1, symm_one],
    fun _ _ _ _ hu hv ↦ hSO.mono hu hv, fun _ _ _ _ hu hv ↦ symm_le_symm.mpr (hSO.mono hu hv),
    hSO.isLeftContinuousSecond, fun u v ↦ ?_⟩
  have hsum : (fun w : I ↦ (SO u w : ℝ) + (σ (SO u w) : ℝ)) = fun _ ↦ (1 : ℝ) :=
    funext fun w ↦ by simp [coe_symm_eq]
  rw [hsum]; exact continuousWithinAt_const
private lemma isSemiOverlap_of_div_add {SO f g : I → I → I}
    (hdiv : ∀ u v : I, (SO u v : ℝ) = (f u v : ℝ) / ((f u v : ℝ) + g u v))
    (hne : ∀ u v : I, (f u v : ℝ) + g u v ≠ 0)
    (hf_comm : ∀ u v : I, f u v = f v u) (hg_comm : ∀ u v : I, g u v = g v u)
    (hf_zero : ∀ u v : I, (u : ℝ) * v = 0 → f u v = 0)
    (hg_one : ∀ u v : I, (u : ℝ) * v = 1 → g u v = 0)
    (hf_mono : ∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → f u₁ v₁ ≤ f u₂ v₂)
    (hg_anti : ∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → g u₂ v₂ ≤ g u₁ v₁)
    (hf_lc : IsLeftContinuousSecond f)
    (hfg_lc : ∀ u v : I, ContinuousWithinAt (fun w : I ↦ (f u w : ℝ) + g u w) (Set.Iic v) v) :
    IsSemiOverlap SO := by
  have hpos : ∀ u v : I, 0 < (f u v : ℝ) + g u v := fun u v ↦
    lt_of_le_of_ne (add_nonneg (nonneg _) (nonneg _)) (hne u v).symm
  refine ⟨fun u v ↦ Subtype.ext ?_, fun u v h0 ↦ Subtype.ext ?_, fun u v h1 ↦ Subtype.ext ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ Subtype.coe_le_coe.mp ?_, isLeftContinuousSecond_iff.mpr fun u v ↦ ?_⟩
  · rw [hdiv u v, hdiv v u, hf_comm u v, hg_comm u v]
  · rw [hdiv u v, hf_zero u v h0, Set.Icc.coe_zero, zero_div]
  · have hg0 : g u v = 0 := hg_one u v h1
    have hf_ne : (f u v : ℝ) ≠ 0 := by
      have h := hne u v; rw [hg0, Set.Icc.coe_zero, add_zero] at h; exact h
    rw [hdiv u v, hg0, Set.Icc.coe_zero, add_zero, div_self hf_ne, Set.Icc.coe_one]
  · rw [hdiv u₁ v₁, hdiv u₂ v₂, div_le_div_iff₀ (hpos u₁ v₁) (hpos u₂ v₂)]
    have hf12 : (f u₁ v₁ : ℝ) ≤ f u₂ v₂ := Subtype.coe_le_coe.mpr (hf_mono hu hv)
    have hg21 : (g u₂ v₂ : ℝ) ≤ g u₁ v₁ := Subtype.coe_le_coe.mpr (hg_anti hu hv)
    nlinarith [nonneg (f u₁ v₁), nonneg (g u₂ v₂)]
  · rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    have hfun : (Subtype.val ∘ SO u) =
        fun w : I ↦ (f u w : ℝ) / ((f u w : ℝ) + g u w) := funext (hdiv u)
    rw [hfun]
    exact (continuous_subtype_val.continuousAt.comp_continuousWithinAt
      (isLeftContinuousSecond_iff.mp hf_lc u v)).div (hfg_lc u v) (hne u v)
/-- Rational quotient characterization of semi-overlap functions: $SO$ is a semi-overlap function
iff $SO = f / (f + g)$ for commutative $f, g : [0, 1]^2 \to [0, 1]$ with $f + g \ne 0$,
$f(u, v) = 0$ when $u v = 0$, $g(u, v) = 0$ when $u v = 1$, monotone $f$, antitone $g$, and
second-variable left-continuity of both $f$ and $f + g$. -/
theorem isSemiOverlap_iff_exists_div_add {SO : I → I → I} :
    IsSemiOverlap SO ↔
      ∃ f g : I → I → I,
        (∀ u v : I, (SO u v : ℝ) = (f u v : ℝ) / ((f u v : ℝ) + g u v)) ∧
        (∀ u v : I, (f u v : ℝ) + g u v ≠ 0) ∧
        (∀ u v : I, f u v = f v u) ∧ (∀ u v : I, g u v = g v u) ∧
        (∀ u v : I, (u : ℝ) * v = 0 → f u v = 0) ∧
        (∀ u v : I, (u : ℝ) * v = 1 → g u v = 0) ∧
        (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → f u₁ v₁ ≤ f u₂ v₂) ∧
        (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → g u₂ v₂ ≤ g u₁ v₁) ∧
        IsLeftContinuousSecond f ∧
        (∀ u v : I, ContinuousWithinAt (fun w : I ↦ (f u w : ℝ) + g u w) (Set.Iic v) v) := by
  refine ⟨fun hSO ↦ ?_, fun ⟨f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
    isSemiOverlap_of_div_add h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩
  rcases exists_div_add_witness hSO with ⟨f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun u v ↦
    (continuous_subtype_val.continuousAt.comp_continuousWithinAt
      (isLeftContinuousSecond_iff.mp h9 u v)).add
      (continuous_subtype_val.continuousAt.comp_continuousWithinAt
        (isLeftContinuousSecond_iff.mp h10 u v))⟩
/-- Alternative sharp rational characterization requiring left-continuity of both $f$ and $g$. -/
theorem isSemiOverlap_iff_exists_div_add_leftContinuous {SO : I → I → I} :
    IsSemiOverlap SO ↔
      ∃ f g : I → I → I,
        (∀ u v : I, (SO u v : ℝ) = (f u v : ℝ) / ((f u v : ℝ) + g u v)) ∧
        (∀ u v : I, (f u v : ℝ) + g u v ≠ 0) ∧
        (∀ u v : I, f u v = f v u) ∧ (∀ u v : I, g u v = g v u) ∧
        (∀ u v : I, (u : ℝ) * v = 0 → f u v = 0) ∧
        (∀ u v : I, (u : ℝ) * v = 1 → g u v = 0) ∧
        (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → f u₁ v₁ ≤ f u₂ v₂) ∧
        (∀ ⦃u₁ u₂ v₁ v₂ : I⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → g u₂ v₂ ≤ g u₁ v₁) ∧
        IsLeftContinuousSecond f ∧ IsLeftContinuousSecond g := by
  refine ⟨fun hSO ↦ exists_div_add_witness hSO,
    fun ⟨f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      isSemiOverlap_of_div_add h1 h2 h3 h4 h5 h6 h7 h8 h9 fun u v ↦
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt
          (isLeftContinuousSecond_iff.mp h9 u v)).add
          (continuous_subtype_val.continuousAt.comp_continuousWithinAt
            (isLeftContinuousSecond_iff.mp h10 u v))⟩
private lemma continuousWithinAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → I → ℝ}
    {t : Set I} {v : I} (hf : ∀ j ∈ s, ContinuousWithinAt (f j) t v) :
    ContinuousWithinAt (fun w : I ↦ ∑ j ∈ s, f j w) t v := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | @insert j₀ s hj₀ ih =>
    have hcongr : (fun w : I ↦ ∑ j ∈ insert j₀ s, f j w) =
        fun w : I ↦ f j₀ w + ∑ j ∈ s, f j w := funext fun _ ↦ Finset.sum_insert hj₀
    rw [hcongr]
    exact (hf j₀ (Finset.mem_insert_self j₀ s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Convex combinations of finitely many semi-overlap functions are semi-overlap functions. -/
theorem isSemiOverlap_of_convexComb {ι : Type*} [Fintype ι] {SO : ι → I → I → I} {r : ι → ℝ}
    {S : I → I → I} (hSO : ∀ j, IsSemiOverlap (SO j)) (hr_nonneg : ∀ j, 0 ≤ r j)
    (hr_sum : ∑ j, r j = 1) (hS : ∀ u v : I, (S u v : ℝ) = ∑ j, r j * (SO j u v : ℝ)) :
    IsSemiOverlap S := by
  refine ⟨fun u v ↦ Subtype.ext ?_, fun u v h0 ↦ Subtype.ext ?_, fun u v h1 ↦ Subtype.ext ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ Subtype.coe_le_coe.mp ?_, isLeftContinuousSecond_iff.mpr fun u v ↦ ?_⟩
  · rw [hS u v, hS v u]; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hSO j).comm u v]
  · rw [hS u v, Set.Icc.coe_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(hSO j).eq_zero_of_mul_eq_zero h0, Set.Icc.coe_zero, mul_zero]
  · rw [hS u v, Set.Icc.coe_one, ← hr_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(hSO j).eq_one_of_mul_eq_one h1, Set.Icc.coe_one, mul_one]
  · rw [hS u₁ v₁, hS u₂ v₂]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr ((hSO j).mono hu hv)) (hr_nonneg j)
  · rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    have hfun : (Subtype.val ∘ S u) = fun w : I ↦ ∑ j, r j * (SO j u w : ℝ) := funext (hS u)
    rw [hfun]
    exact continuousWithinAt_finset_sum Finset.univ fun j _ ↦
      continuousWithinAt_const.mul
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt
          (isLeftContinuousSecond_iff.mp (hSO j).isLeftContinuousSecond u v))

/-- Explicit convex-combination constructor on $[0, 1]^2$ for a finite family `SO`. -/
def convexCombSemiOverlap {ι : Type*} [Fintype ι] (SO : ι → I → I → I) (r : ι → ℝ)
    (hr_nonneg : ∀ j, 0 ≤ r j) (hr_sum : ∑ j, r j = 1) (u v : I) : I :=
  ⟨∑ j, r j * (SO j u v : ℝ),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr_nonneg j) (nonneg _),
    (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hr_nonneg j) (le_one _)).trans_eq hr_sum⟩
lemma convexCombSemiOverlap_def {ι : Type*} [Fintype ι] (SO : ι → I → I → I) (r : ι → ℝ)
    (hr_nonneg : ∀ j, 0 ≤ r j) (hr_sum : ∑ j, r j = 1) :
    convexCombSemiOverlap SO r hr_nonneg hr_sum = fun u v ↦
      ⟨∑ j, r j * (SO j u v : ℝ),
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr_nonneg j) (nonneg _),
        (Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_right (hr_nonneg j) (le_one _)).trans_eq hr_sum⟩ := rfl
@[simp, grind =] lemma coe_convexCombSemiOverlap {ι : Type*} [Fintype ι]
    (SO : ι → I → I → I) (r : ι → ℝ) (hr_nonneg : ∀ j, 0 ≤ r j) (hr_sum : ∑ j, r j = 1)
    (u v : I) :
    (convexCombSemiOverlap SO r hr_nonneg hr_sum u v : ℝ) = ∑ j, r j * (SO j u v : ℝ) := rfl
/-- Any convex combination `convexCombSemiOverlap` of semi-overlap functions is semi-overlap. -/
theorem isSemiOverlap_convexCombSemiOverlap {ι : Type*} [Fintype ι] {SO : ι → I → I → I}
    {r : ι → ℝ} (hSO : ∀ j, IsSemiOverlap (SO j)) (hr_nonneg : ∀ j, 0 ≤ r j)
    (hr_sum : ∑ j, r j = 1) :
    IsSemiOverlap (convexCombSemiOverlap SO r hr_nonneg hr_sum) :=
  isSemiOverlap_of_convexComb hSO hr_nonneg hr_sum
    (coe_convexCombSemiOverlap SO r hr_nonneg hr_sum)

end RationalRepresentationAndConvexity

end Papers.arxiv_2203_00437
