/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen, "On approximate quasi Pareto solutions in
nonsmooth semi-infinite interval-valued vector optimization problems", arXiv:2201.09000 (v1;
Applicable Analysis, 2022, DOI: 10.1080/00036811.2022.2027385), https://arxiv.org/abs/2201.09000.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
examples, and proofs translated and formalized in Lean 4 with counterexamples and amended
statements; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2201_09000.IntervalOrder

import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Necessary and Sufficient Approximate KKT Optimality Conditions and Examples

Necessary and sufficient Karush–Kuhn–Tucker optimality conditions for approximate quasi Pareto
solutions of nonsmooth semi-infinite interval-valued vector optimization problems, together with
worked examples and counterexamples from Section 3 of Hung–Tuan–Tuyen (`arXiv:2201.09000v1`):

1. **Necessary KKT optimality condition (Theorem 3.4)**:
   `exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto` proves that at any type-2
   $\mathcal{E}$-quasi-weakly Pareto solution $\bar x \in \mathcal{F}$ satisfying `(LCQ)` on a
   closed constraint set $\Omega$ with locally Lipschitz objectives and constraints, there exist
   multipliers $(\lambda^L, \lambda^U, \mu)$ satisfying `IsKKTMultiplierAt`.
2. **Sufficient KKT optimality conditions (Theorem 3.11)**:
   `isType2QuasiWeakPareto_of_isKKTMultiplierAt` and `isType1QuasiPareto_of_isKKTMultiplierAt`
   establish sufficiency under `IsEpsPseudoQuasiGenConvexAt` and
   `IsStrictlyEpsPseudoQuasiGenConvexAt`.
3. **Worked examples and counterexamples**:
   - Example 3.5 (`ex1Obj`, `ex1Constr`, `ex1Eps`): nonconvex two-objective problem on
     `EuclideanSpace ℝ (Fin 2)` where `0` is type-1 $\mathcal{E}$-quasi Pareto, `(LCQ)` and KKT
     hold, and the exact (`ε = 0`) type-2 weakly Pareto solution set is empty.
   - Example 3.10 (`ex2Obj`, `ex2Constr`, `ex2Eps`): piecewise-linear problem on `ℝ` separating
     `IsStrictlyEpsPseudoQuasiGenConvexAt` from `IsGeneralizedConvexAt`, with exact limiting
     subdifferentials `innerLimitingSubdiff ex2FL 0 = {1/2, 2/3}` and
     `innerLimitingSubdiff ex2FU 0 = Set.Icc (1/2) (2/3)` (containing `7/12` since `ex2FU` is
     convex).
   - Sufficiency remarks (Remark 3.12): KKT non-sufficiency without generalized convexity
     (`kkt_not_sufficient_without_genConvex`), a locally Lipschitz counterexample
     (`not_isType1QuasiPareto_of_pos_kkt_and_epsPseudoQuasi`) showing that positive multipliers
     under plain `IsEpsPseudoQuasiGenConvexAt` do not suffice for type-1 $\mathcal{E}$-quasi
     Pareto optimality, and the sharp positive-multiplier theorem
     `isType1QuasiPareto_of_pos_kkt_and_strongEpsPseudoQuasi` under
     `IsStrongEpsPseudoQuasiGenConvexAt`.
   - Semi-infinite piecewise-linear example (Example 3.13): analysis of
     `IsStrictlyEpsPseudoQuasiGenConvexAt` on `Ω = Set.univ` vs. `Ω = Set.Ici 0` at `0` for
     `ε = [2/3, 2/3]`, direct verification of KKT and `0 ∈ ε-S_1^q`, and strict generalized
     convexity on `Ω = Set.univ` with `ε = [3/4, 3/4]`.

## Main declarations

- `Papers.arxiv_2201_09000.exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto`.
- `Papers.arxiv_2201_09000.isType2QuasiWeakPareto_of_isKKTMultiplierAt`,
  `Papers.arxiv_2201_09000.isType1QuasiPareto_of_isKKTMultiplierAt`.
- `Papers.arxiv_2201_09000.ex1Obj`, `Papers.arxiv_2201_09000.ex1Constr`,
  `Papers.arxiv_2201_09000.ex1Eps`, `Papers.arxiv_2201_09000.ex1_zero_isType1QuasiPareto`,
  `Papers.arxiv_2201_09000.ex1_isLimitingCQAt`, `Papers.arxiv_2201_09000.ex1_exists_kkt`,
  `Papers.arxiv_2201_09000.ex1_exact_pareto_empty`.
- `Papers.arxiv_2201_09000.ex2Obj`, `Papers.arxiv_2201_09000.ex2Constr`,
  `Papers.arxiv_2201_09000.ex2Eps`,
  `Papers.arxiv_2201_09000.ex2_isStrictlyEpsPseudoQuasiGenConvexAt`,
  `Papers.arxiv_2201_09000.ex2_not_isGeneralizedConvexAt`,
  `Papers.arxiv_2201_09000.ex2_subdiff_fst`, `Papers.arxiv_2201_09000.ex2_subdiff_snd_eq_Icc`,
  `Papers.arxiv_2201_09000.ex2_subdiff_snd_ne_pair`.
- `Papers.arxiv_2201_09000.kkt_not_sufficient_without_genConvex`,
  `Papers.arxiv_2201_09000.not_isType1QuasiPareto_of_pos_kkt_and_epsPseudoQuasi`,
  `Papers.arxiv_2201_09000.isType1QuasiPareto_of_pos_kkt_and_strongEpsPseudoQuasi`.
- `Papers.arxiv_2201_09000.ex313Obj`, `Papers.arxiv_2201_09000.ex313Eps`,
  `Papers.arxiv_2201_09000.ex313EpsRepaired`,
  `Papers.arxiv_2201_09000.ex313_not_isStrictlyEpsPseudoQuasiGenConvexAt_univ`,
  `Papers.arxiv_2201_09000.ex313_zero_isType1QuasiPareto_and_kkt`,
  `Papers.arxiv_2201_09000.ex313_repaired_Ici`,
  `Papers.arxiv_2201_09000.ex313_repaired_eps`.

## Source correspondence

Anchored to `arXiv:2201.09000v1` (Section 3):

- Theorem 3.4: `exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto`.
- Example 3.5: `ex1Obj`, `ex1Constr`, `ex1Eps`, `ex1_feasibleSet_eq_univ`,
  `ex1_zero_isType1QuasiPareto`, `ex1_isLimitingCQAt`, `ex1_exists_kkt`, `ex1_exact_pareto_empty`.
- Example 3.10: `ex2Obj`, `ex2Constr`, `ex2Eps`, `ex2_isStrictlyEpsPseudoQuasiGenConvexAt`,
  `ex2_not_isGeneralizedConvexAt`, `ex2_subdiff_fst`, `ex2_subdiff_snd_eq_Icc`,
  `ex2_subdiff_snd_ne_pair`.
- Theorem 3.11: `isType2QuasiWeakPareto_of_isKKTMultiplierAt`,
  `isType1QuasiPareto_of_isKKTMultiplierAt`, `isType2QuasiPareto_of_isKKTMultiplierAt`,
  `isType1QuasiWeakPareto_of_isKKTMultiplierAt`.
- Remark 3.12: `kkt_not_sufficient_without_genConvex`,
  `not_isType1QuasiPareto_of_pos_kkt_and_epsPseudoQuasi`,
  `isType1QuasiPareto_of_pos_kkt_and_strongEpsPseudoQuasi`.
- Example 3.13: `ex313Obj`, `ex313Eps`, `ex313EpsRepaired`,
  `ex313_not_isStrictlyEpsPseudoQuasiGenConvexAt_univ`,
  `ex313_zero_isType1QuasiPareto_and_kkt`, `ex313_repaired_Ici`, `ex313_repaired_eps`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2201_09000

/-! ### Local Lipschitz and Subdifferential Helpers -/

private lemma isLocallyLipschitzAt_const {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) (x : E) :
    IsLocallyLipschitzAt (fun _ : E ↦ c) x :=
  ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma isLocallyLipschitzAt_norm_sub {E : Type*} [SeminormedAddCommGroup E] (xBar x : E) :
    IsLocallyLipschitzAt (fun z : E ↦ ‖z - xBar‖) x :=
  ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    rw [one_mul]
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - xBar) (z - xBar)⟩

private lemma isLocallyLipschitzAt_const_mul {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x : E} (c : ℝ) (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLipschitzAt (fun z ↦ c * f z) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, by positivity, U, hU, fun y hy z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)

private lemma isLocallyLipschitzAt_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 1 f x) :
    IsLocallyLipschitzAt f x :=
  locallyLipschitzAt_iff_isLocallyLipschitzAt.1 hf.locallyLipschitzAt

private lemma innerLimitingSubdiff_sub_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (c : ℝ) (xBar : H) :
    innerLimitingSubdiff (fun z ↦ ((f z - c : ℝ) : EReal)) xBar =
      innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar := by
  ext v
  have hfun : (fun z ↦ ((f z - c : ℝ) : EReal)) =
      fun z ↦ (f z : EReal) + ((-c : ℝ) : EReal) := funext fun z ↦ by
    simp [sub_eq_add_neg, EReal.coe_add]
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff, hfun]
  have hd : ContDiffAt ℝ 1 (fun _ : H ↦ -c) xBar := contDiffAt_const
  have h1 := mem_limitingSubdiff_add_coe_iff_of_contDiffAt (φ := fun z ↦ (f z : EReal)) hd
    (ξ := innerSL ℝ v)
  rw [(hasFDerivAt_const (-c) xBar).fderiv, sub_zero] at h1
  exact h1

private lemma closedBall_smul_add {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • Metric.closedBall (0 : H) 1 + b • Metric.closedBall (0 : H) 1 ⊆
      (a + b) • Metric.closedBall (0 : H) 1 := by
  rintro _ ⟨u, ⟨bu, hbu, rfl⟩, v, ⟨bv, hbv, rfl⟩, rfl⟩
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    refine ⟨(a + b)⁻¹ • (a • bu + b • bv), ?_, smul_inv_smul₀ hpos.ne' _⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one]
    have hbu' : ‖bu‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hbu
    have hbv' : ‖bv‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hbv
    calc ‖a • bu + b • bv‖ ≤ ‖a • bu‖ + ‖b • bv‖ := norm_add_le _ _
      _ = a * ‖bu‖ + b * ‖bv‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hbu' ha)
          (mul_le_mul_of_nonneg_left hbv' hb)
      _ = a + b := by ring

private lemma finset_sum_smul_closedBall_subset {H ι : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (s : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i • Metric.closedBall (0 : H) 1) ⊆
      (∑ i ∈ s, c i) • Metric.closedBall (0 : H) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.sum_empty] at hx ⊢
    rw [Set.mem_zero] at hx
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hx]⟩
  | insert i s hi ih =>
    have hci : 0 ≤ c i := hc i (Finset.mem_insert_self i s)
    have hcs : ∀ j ∈ s, 0 ≤ c j := fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)
    have hcs_sum : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg hcs
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Set.add_subset_add_left (ih hcs)).trans (closedBall_smul_add hci hcs_sum)

/-! ### Necessary Approximate KKT Optimality Condition (Theorem 3.4) -/

section NecessaryKKT

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Necessary KKT optimality theorem** for type-2 $\mathcal{E}$-quasi-weakly Pareto solutions:
if `xBar ∈ feasibleSet Ω g` is a type-2 $\mathcal{E}$-quasi-weakly Pareto solution, `Ω` is closed,
all `f_i^L`, `f_i^U` are locally Lipschitz at `xBar`, all constraints `g_t` are continuous (hence
`feasibleSet Ω g` is closed), each `ε_i` has nonnegative endpoints (`0 ≤ (ε i).fst`), and `(LCQ)`
holds at `xBar`, then there exist nonnegative multipliers `(lamL, lamU)` summing to `1` and an
active constraint multiplier `μ ∈ activeMultipliers g xBar` satisfying `IsKKTMultiplierAt`. -/
theorem exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} (hΩ : IsClosed Ω) (hg_cont : ∀ t, Continuous (g t))
    (hfL : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).fst) xBar)
    (hfU : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).snd) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlcq : IsLimitingCQAt g Ω xBar)
    (hopt : IsType2QuasiWeakPareto f g Ω ε xBar) :
    ∃ (lamL lamU : ι → ℝ) (μ : T →₀ ℝ≥0), IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ := by
  classical
  rcases (isType2QuasiWeakPareto_def f g Ω ε xBar).1 hopt with ⟨hxBarF, hno⟩
  have hεU : ∀ i, 0 ≤ (ε i).snd := fun i ↦ (hε i).trans (ε i).fst_le_snd
  let branch : ι × Bool → H → ℝ := fun p x ↦
    if p.2 then (f p.1 x).fst - (f p.1 xBar).fst + (ε p.1).snd * ‖x - xBar‖
    else (f p.1 x).snd - (f p.1 xBar).snd + (ε p.1).fst * ‖x - xBar‖
  let φ : H → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun p ↦ branch p x
  have hbranch_lip : ∀ p : ι × Bool, IsLocallyLipschitzAt (branch p) xBar := fun ⟨i, b⟩ ↦ by
    cases b
    · dsimp [branch]
      exact ((hfU i).add (isLocallyLipschitzAt_const (-(f i xBar).snd) xBar)).add
        (isLocallyLipschitzAt_const_mul (ε i).fst (isLocallyLipschitzAt_norm_sub xBar xBar))
    · dsimp [branch]
      exact ((hfL i).add (isLocallyLipschitzAt_const (-(f i xBar).fst) xBar)).add
        (isLocallyLipschitzAt_const_mul (ε i).snd (isLocallyLipschitzAt_norm_sub xBar xBar))
  have hφ_lip : IsLocallyLipschitzAt φ xBar :=
    isLocallyLipschitzAt_sup' Finset.univ Finset.univ_nonempty fun p _ ↦ hbranch_lip p
  have hφ_xBar : φ xBar = 0 := by
    dsimp [φ]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun ⟨i, b⟩ _ ↦ ?_) ?_
    · cases b <;> simp [branch]
    · let p₀ : ι × Bool := (Classical.arbitrary ι, true)
      exact (Finset.le_sup' (fun p ↦ branch p xBar) (Finset.mem_univ p₀)).trans_eq'
        (by simp [branch, p₀])
  have hφ_nonneg : ∀ x ∈ feasibleSet Ω g, 0 ≤ φ x := fun x hxF ↦ by
    have hnot_strict : ¬ VectorIntervalStrict (fun i ↦ f i x)
        (fun i ↦ f i xBar - intervalSMul ‖x - xBar‖ (ε i)) := fun hst ↦ hno ⟨x, hxF, hst⟩
    rw [vectorIntervalStrict_iff] at hnot_strict
    push Not at hnot_strict
    obtain ⟨i, hi⟩ := hnot_strict
    rw [intervalStrictLt_iff, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      fst_intervalSMul_of_nonneg (norm_nonneg _), snd_intervalSMul_of_nonneg (norm_nonneg _),
      not_and_or, not_lt, not_lt] at hi
    rcases hi with hL | hU
    · refine (show 0 ≤ branch (i, true) x by dsimp [branch]; linarith).trans
        (Finset.le_sup' (fun p ↦ branch p x) (Finset.mem_univ (i, true)))
    · refine (show 0 ≤ branch (i, false) x by dsimp [branch]; linarith).trans
        (Finset.le_sup' (fun p ↦ branch p x) (Finset.mem_univ (i, false)))
  have hmin : IsLocalMinOn φ (feasibleSet Ω g) xBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun x hxF ↦ hφ_xBar.symm ▸ hφ_nonneg x hxF
  have hF_cl : IsClosed (feasibleSet Ω g) := isClosed_feasibleSet hΩ hg_cont
  obtain ⟨vφ, hvφ, vN, hvN, hv_zero⟩ :=
    zero_mem_innerLimitingSubdiff_add_innerLimitingNormalCone_of_isLocalMinOn hxBarF
      ⟨1, zero_lt_one, hF_cl.inter Metric.isClosed_closedBall⟩ hφ_lip hmin
  obtain ⟨w, hw_mem, hvφ_w⟩ := Set.mem_iUnion₂.1
    (innerLimitingSubdiff_sup'_subset hbranch_lip hvφ)
  rcases hw_mem with ⟨hw_nn, hw_sum1, _⟩
  let lamL : ι → ℝ := fun i ↦ w (i, true)
  let lamU : ι → ℝ := fun i ↦ w (i, false)
  have hlamL_nn : ∀ i, 0 ≤ lamL i := fun i ↦ hw_nn (i, true)
  have hlamU_nn : ∀ i, 0 ≤ lamU i := fun i ↦ hw_nn (i, false)
  have hlam_sum : ∑ i : ι, (lamL i + lamU i) = 1 := by
    have hprod : ∑ p : ι × Bool, w p = ∑ i : ι, (w (i, true) + w (i, false)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool]
    linarith
  have hv_sum := innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt Finset.univ
    (fun p _ ↦ isLocallyLipschitzAt_const_mul (w p) (hbranch_lip p)) hvφ_w
  have hbranch_sub : ∀ p : ι × Bool,
      innerLimitingSubdiff (fun z ↦ ((w p * branch p z : ℝ) : EReal)) xBar ⊆
        if p.2 then
          w p • innerLimitingSubdiff (fun z ↦ ((f p.1 z).fst : EReal)) xBar +
            (w p * (ε p.1).snd) • Metric.closedBall (0 : H) 1
        else
          w p • innerLimitingSubdiff (fun z ↦ ((f p.1 z).snd : EReal)) xBar +
            (w p * (ε p.1).fst) • Metric.closedBall (0 : H) 1 := by
    rintro ⟨i, b⟩
    cases b
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      rw [innerLimitingSubdiff_smul_of_nonneg (hw_nn (i, false)) (hbranch_lip (i, false))]
      have hsub1 : innerLimitingSubdiff (fun z ↦ ((branch (i, false) z : ℝ) : EReal)) xBar ⊆
          innerLimitingSubdiff (fun z ↦ (((f i z).snd - (f i xBar).snd : ℝ) : EReal)) xBar +
            innerLimitingSubdiff (fun z ↦ (((ε i).fst * ‖z - xBar‖ : ℝ) : EReal)) xBar := by
        dsimp [branch]
        exact innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
          ((hfU i).add (isLocallyLipschitzAt_const (-(f i xBar).snd) xBar))
          (isLocallyLipschitzAt_const_mul (ε i).fst (isLocallyLipschitzAt_norm_sub xBar xBar))
      rw [innerLimitingSubdiff_sub_const,
        innerLimitingSubdiff_smul_of_nonneg (hε i) (isLocallyLipschitzAt_norm_sub xBar xBar),
        innerLimitingSubdiff_norm_sub_self_eq_closedBall] at hsub1
      rintro _ ⟨u, hu, rfl⟩
      rcases Set.mem_add.1 (hsub1 hu) with ⟨z₁, hz₁, z₂, ⟨b₀, hb₀, rfl⟩, rfl⟩
      exact ⟨w (i, false) • z₁, Set.smul_mem_smul_set hz₁,
        (w (i, false) * (ε i).fst) • b₀, Set.smul_mem_smul_set hb₀,
        by dsimp only; rw [smul_add, smul_smul]⟩
    · dsimp only [↓reduceIte]
      rw [innerLimitingSubdiff_smul_of_nonneg (hw_nn (i, true)) (hbranch_lip (i, true))]
      have hsub1 : innerLimitingSubdiff (fun z ↦ ((branch (i, true) z : ℝ) : EReal)) xBar ⊆
          innerLimitingSubdiff (fun z ↦ (((f i z).fst - (f i xBar).fst : ℝ) : EReal)) xBar +
            innerLimitingSubdiff (fun z ↦ (((ε i).snd * ‖z - xBar‖ : ℝ) : EReal)) xBar := by
        dsimp [branch]
        exact innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
          ((hfL i).add (isLocallyLipschitzAt_const (-(f i xBar).fst) xBar))
          (isLocallyLipschitzAt_const_mul (ε i).snd (isLocallyLipschitzAt_norm_sub xBar xBar))
      rw [innerLimitingSubdiff_sub_const,
        innerLimitingSubdiff_smul_of_nonneg (hεU i) (isLocallyLipschitzAt_norm_sub xBar xBar),
        innerLimitingSubdiff_norm_sub_self_eq_closedBall] at hsub1
      rintro _ ⟨u, hu, rfl⟩
      rcases Set.mem_add.1 (hsub1 hu) with ⟨z₁, hz₁, z₂, ⟨b₀, hb₀, rfl⟩, rfl⟩
      exact ⟨w (i, true) • z₁, Set.smul_mem_smul_set hz₁,
        (w (i, true) * (ε i).snd) • b₀, Set.smul_mem_smul_set hb₀,
        by dsimp only; rw [smul_add, smul_smul]⟩
  have hvφ_decomp : vφ ∈
      (∑ i : ι, (lamL i • innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar +
        lamU i • innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar)) +
      (∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • Metric.closedBall (0 : H) 1 := by
    have hmono : (∑ p : ι × Bool,
        innerLimitingSubdiff (fun z ↦ ((w p * branch p z : ℝ) : EReal)) xBar) ⊆
      ∑ p : ι × Bool,
        (if p.2 then
          w p • innerLimitingSubdiff (fun z ↦ ((f p.1 z).fst : EReal)) xBar +
            (w p * (ε p.1).snd) • Metric.closedBall (0 : H) 1
        else
          w p • innerLimitingSubdiff (fun z ↦ ((f p.1 z).snd : EReal)) xBar +
            (w p * (ε p.1).fst) • Metric.closedBall (0 : H) 1) := by
      have hind : ∀ s : Finset (ι × Bool),
          (∑ p ∈ s, innerLimitingSubdiff (fun z ↦ ((w p * branch p z : ℝ) : EReal)) xBar) ⊆
          ∑ p ∈ s, (if p.2 then
              w p • innerLimitingSubdiff (fun z ↦ ((f p.1 z).fst : EReal)) xBar +
                (w p * (ε p.1).snd) • Metric.closedBall (0 : H) 1
            else
              w p • innerLimitingSubdiff (fun z ↦ ((f p.1 z).snd : EReal)) xBar +
                (w p * (ε p.1).fst) • Metric.closedBall (0 : H) 1) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.sum_insert hp, Finset.sum_insert hp]
          exact Set.add_subset_add (hbranch_sub p) ih
      exact hind Finset.univ
    have hv_in := hmono hv_sum
    rw [Fintype.sum_prod_type] at hv_in
    let A_i : ι → Set H := fun i ↦
      lamL i • innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar +
        lamU i • innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar
    let B_i : ι → Set H := fun i ↦
      (lamL i * (ε i).snd) • Metric.closedBall (0 : H) 1 +
        (lamU i * (ε i).fst) • Metric.closedBall (0 : H) 1
    have hinner_eq : ∀ i : ι,
        (∑ b : Bool,
          if b then
            w (i, b) • innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) xBar +
              (w (i, b) * (ε i).snd) • Metric.closedBall (0 : H) 1
          else
            w (i, b) • innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) xBar +
              (w (i, b) * (ε i).fst) • Metric.closedBall (0 : H) 1) = A_i i + B_i i := fun i ↦ by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, A_i, B_i, lamL, lamU]
      abel
    simp_rw [hinner_eq] at hv_in
    rw [Finset.sum_add_distrib (f := A_i) (g := B_i)] at hv_in
    rcases Set.mem_add.1 hv_in with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    refine Set.add_mem_add hu₁ ?_
    have hball_each : ∀ s : Finset ι,
        (∑ i ∈ s, B_i i) ⊆
        ∑ i ∈ s, (lamL i * (ε i).snd + lamU i * (ε i).fst) • Metric.closedBall (0 : H) 1 :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact Set.add_subset_add
            (closedBall_smul_add (mul_nonneg (hlamL_nn i) (hεU i))
              (mul_nonneg (hlamU_nn i) (hε i))) ih
    exact finset_sum_smul_closedBall_subset Finset.univ
      (fun i _ ↦ add_nonneg (mul_nonneg (hlamL_nn i) (hεU i)) (mul_nonneg (hlamU_nn i) (hε i)))
      (hball_each Finset.univ hu₂)
  have hvN_lcq := (isLimitingCQAt_def g Ω xBar).1 hlcq hvN
  rcases Set.mem_add.1 hvN_lcq with ⟨u_g, hu_g, ωStar, hωStar, rfl⟩
  obtain ⟨μ, hμ_act, hu_g_mem⟩ := Set.mem_iUnion₂.1 hu_g
  refine ⟨lamL, lamU, μ, (isKKTMultiplierAt_def f g Ω ε xBar lamL lamU μ).2
    ⟨hlamL_nn, hlamU_nn, hlam_sum, hμ_act, ?_⟩⟩
  rcases Set.mem_add.1 hvφ_decomp with ⟨v_obj, hv_obj, v_eps, hv_eps, rfl⟩
  refine ⟨v_obj + u_g + v_eps,
    Set.add_mem_add (Set.add_mem_add hv_obj hu_g_mem) hv_eps, ωStar, hωStar, ?_⟩
  calc v_obj + u_g + v_eps + ωStar = (v_obj + v_eps) + (u_g + ωStar) := by abel
    _ = 0 := hv_zero

end NecessaryKKT

/-! ### Sufficient Approximate KKT Optimality Conditions (Theorem 3.11) -/

private lemma false_of_kkt_stationarity_and_obj_lt
    {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar x bStar ωStar ν : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    {zL zU : ι → H} {xStar : T → H}
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlamL : ∀ i, 0 ≤ lamL i)
    (hlamU : ∀ i, 0 ≤ lamU i)
    (hμ_act : μ ∈ activeMultipliers g xBar)
    (hx_le : ∀ t, g t x ≤ 0)
    (hg_imp : ∀ t, g t x ≤ g t xBar → ⟪xStar t, ν⟫_ℝ ≤ 0)
    (hbStar : bStar ∈ Metric.closedBall (0 : H) 1)
    (hball : ∀ b ∈ Metric.closedBall (0 : H) 1, ⟪b, ν⟫_ℝ ≤ ‖x - xBar‖)
    (hωStar : ωStar ∈ innerLimitingNormalCone Ω xBar)
    (hν_pol : ν ∈ Metric.polarCone (innerLimitingNormalCone Ω xBar))
    (hsum0 : (∑ i, (lamL i • zL i + lamU i • zU i)) +
      (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
      (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar = 0)
    (hobj_lt : ∑ i : ι, (lamL i * ⟪zL i, ν⟫_ℝ + lamU i * ⟪zU i, ν⟫_ℝ) <
      -∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - xBar‖) :
    False := by
  have hg_le : ∀ t ∈ μ.support, ⟪xStar t, ν⟫_ℝ ≤ 0 := fun t ht ↦ by
    have hμt : (μ t : ℝ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.1 ht
    have hgxBar : g t xBar = 0 :=
      (mul_eq_zero.1 ((mem_activeMultipliers_iff.1 hμ_act) t)).resolve_left hμt
    exact hg_imp t ((hx_le t).trans_eq hgxBar.symm)
  have hcon_le : ∑ t ∈ μ.support, (μ t : ℝ) * ⟪xStar t, ν⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (μ t).coe_nonneg (hg_le t ht)
  have hcoef_nn : 0 ≤ ∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg
      (mul_nonneg (hlamL i) ((hε i).trans (ε i).fst_le_snd)) (mul_nonneg (hlamU i) (hε i))
  have hb_le : (∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst)) * ⟪bStar, ν⟫_ℝ ≤
      ∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - xBar‖ := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (hball bStar hbStar) hcoef_nn
  have hω_nonpos : ⟪ωStar, ν⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact (Metric.mem_polarCone_iff.1 hν_pol) ωStar hωStar
  have htot_zero : ⟪(∑ i, (lamL i • zL i + lamU i • zU i)) +
      (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
      (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar, ν⟫_ℝ = 0 := by
    rw [hsum0, inner_zero_left]
  simp only [inner_add_left, sum_inner, real_inner_smul_left] at htot_zero
  linarith

section SufficientKKT

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Sufficient KKT optimality theorem (Part i)**: under `IsEpsPseudoQuasiGenConvexAt` at
`xBar ∈ feasibleSet Ω g` and locally Lipschitz constraints `g t`, any KKT point `xBar` is a type-2
$\mathcal{E}$-quasi-weakly Pareto solution (`xBar ∈ ε-S_2^{qw}`). -/
theorem isType2QuasiWeakPareto_of_isKKTMultiplierAt [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hkkt : IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ)
    (hconv : IsEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType2QuasiWeakPareto f g Ω ε xBar := by
  classical
  rw [isType2QuasiWeakPareto_def]
  refine ⟨hxBar, ?_⟩
  rintro ⟨x, hxF, hstrict⟩
  rcases (isKKTMultiplierAt_iff_exists hg).1 hkkt with
    ⟨hlamL, hlamU, hlam_sum, hμ_act, zL, zU, xStar, bStar, ωStar,
      hzL, hzU, hxStar, hbStar, hωStar, hsum0⟩
  obtain ⟨ν, hν_pol, hL_imp, hU_imp, hg_imp, hball⟩ :=
    (isEpsPseudoQuasiGenConvexAt_def f g Ω ε xBar).1 hconv x hxF.1 zL zU xStar hzL hzU hxStar
  have hL_neg : ∀ i, ⟪zL i, ν⟫_ℝ < -(ε i).snd * ‖x - xBar‖ := fun i ↦ by
    have hst := (intervalStrictLt_iff.1 (vectorIntervalStrict_iff.1 hstrict i)).1
    rw [NonemptyInterval.fst_sub, snd_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hst
    by_contra! hge
    linarith [hL_imp i (by linarith)]
  have hU_neg : ∀ i, ⟪zU i, ν⟫_ℝ < -(ε i).fst * ‖x - xBar‖ := fun i ↦ by
    have hst := (intervalStrictLt_iff.1 (vectorIntervalStrict_iff.1 hstrict i)).2
    rw [NonemptyInterval.snd_sub, fst_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hst
    by_contra! hge
    linarith [hU_imp i (by linarith)]
  have hobj_lt : ∑ i : ι, (lamL i * ⟪zL i, ν⟫_ℝ + lamU i * ⟪zU i, ν⟫_ℝ) <
      -∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - xBar‖ := by
    have hex_pos : ∃ k : ι, 0 < lamL k ∨ 0 < lamU k := by
      by_contra! hall0
      have h0 : ∑ i : ι, (lamL i + lamU i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        linarith [hlamL i, (hall0 i).1, hlamU i, (hall0 i).2]
      linarith
    obtain ⟨k, hk_pos⟩ := hex_pos
    have hle_each : ∀ i : ι, lamL i * ⟪zL i, ν⟫_ℝ + lamU i * ⟪zU i, ν⟫_ℝ ≤
        -((lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - xBar‖) := fun i ↦ by
      nlinarith [hlamL i, hlamU i, hL_neg i, hU_neg i]
    have hlt_k : lamL k * ⟪zL k, ν⟫_ℝ + lamU k * ⟪zU k, ν⟫_ℝ <
        -((lamL k * (ε k).snd + lamU k * (ε k).fst) * ‖x - xBar‖) := by
      rcases hk_pos with hkL | hkU
      · nlinarith [hkL, hlamU k, hL_neg k, hU_neg k]
      · nlinarith [hlamL k, hkU, hL_neg k, hU_neg k]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hle_each i) ⟨k, Finset.mem_univ k, hlt_k⟩
  exact false_of_kkt_stationarity_and_obj_lt hε hlamL hlamU hμ_act hxF.2 hg_imp hbStar hball
    hωStar hν_pol hsum0 hobj_lt

/-- **Sufficient KKT optimality theorem (Part ii)**: under `IsStrictlyEpsPseudoQuasiGenConvexAt`
at `xBar ∈ feasibleSet Ω g` and locally Lipschitz constraints `g t`, any KKT point `xBar` is a
type-1 $\mathcal{E}$-quasi Pareto solution (`xBar ∈ ε-S_1^q`). -/
theorem isType1QuasiPareto_of_isKKTMultiplierAt [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hkkt : IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ)
    (hconv : IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType1QuasiPareto f g Ω ε xBar := by
  classical
  rw [isType1QuasiPareto_def]
  refine ⟨hxBar, ?_⟩
  rintro ⟨x, hxF, hle_all, k₀, hk₀⟩
  have hne : x ≠ xBar := fun hxeq ↦ by
    subst hxeq
    simp [sub_self] at hk₀
  rcases (isKKTMultiplierAt_iff_exists hg).1 hkkt with
    ⟨hlamL, hlamU, hlam_sum, hμ_act, zL, zU, xStar, bStar, ωStar,
      hzL, hzU, hxStar, hbStar, hωStar, hsum0⟩
  obtain ⟨ν, hν_pol, hL_imp, hU_imp, hg_imp, hball⟩ :=
    (isStrictlyEpsPseudoQuasiGenConvexAt_def f g Ω ε xBar).1 hconv x ⟨hxF.1, hne⟩ zL zU xStar
      hzL hzU hxStar
  have hL_neg : ∀ i, ⟪zL i, ν⟫_ℝ < -(ε i).snd * ‖x - xBar‖ := fun i ↦ by
    have hle := (intervalLE_iff.1 (hle_all i)).1
    rw [NonemptyInterval.fst_sub, snd_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hle
    by_contra! hge
    linarith [hL_imp i (by linarith)]
  have hU_neg : ∀ i, ⟪zU i, ν⟫_ℝ < -(ε i).fst * ‖x - xBar‖ := fun i ↦ by
    have hle := (intervalLE_iff.1 (hle_all i)).2
    rw [NonemptyInterval.snd_sub, fst_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hle
    by_contra! hge
    linarith [hU_imp i (by linarith)]
  have hex_pos : ∃ k : ι, 0 < lamL k ∨ 0 < lamU k := by
    by_contra! hall0
    have h0 : ∑ i : ι, (lamL i + lamU i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      linarith [hlamL i, (hall0 i).1, hlamU i, (hall0 i).2]
    linarith
  obtain ⟨k, hk_pos⟩ := hex_pos
  have hobj_lt : ∑ i : ι, (lamL i * ⟪zL i, ν⟫_ℝ + lamU i * ⟪zU i, ν⟫_ℝ) <
      -∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - xBar‖ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ by nlinarith [hlamL i, hlamU i, hL_neg i, hU_neg i])
      ⟨k, Finset.mem_univ k, ?_⟩
    rcases hk_pos with hkL | hkU
    · nlinarith [hkL, hlamU k, hL_neg k, hU_neg k]
    · nlinarith [hlamL k, hkU, hL_neg k, hU_neg k]
  exact false_of_kkt_stationarity_and_obj_lt hε hlamL hlamU hμ_act hxF.2 hg_imp hbStar hball
    hωStar hν_pol hsum0 hobj_lt

/-- Corollary of `isType1QuasiPareto_of_isKKTMultiplierAt`: type-2 $\mathcal{E}$-quasi Pareto
optimality under `IsStrictlyEpsPseudoQuasiGenConvexAt`. -/
theorem isType2QuasiPareto_of_isKKTMultiplierAt [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hkkt : IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ)
    (hconv : IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType2QuasiPareto f g Ω ε xBar :=
  (isType1QuasiPareto_of_isKKTMultiplierAt hxBar hg hε hkkt hconv).isType2QuasiPareto

/-- Corollary of `isType1QuasiPareto_of_isKKTMultiplierAt`: type-1 $\mathcal{E}$-quasi-weakly
Pareto optimality under `IsStrictlyEpsPseudoQuasiGenConvexAt` when `ι` is nonempty. -/
theorem isType1QuasiWeakPareto_of_isKKTMultiplierAt [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hkkt : IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ)
    (hconv : IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType1QuasiWeakPareto f g Ω ε xBar :=
  (isType1QuasiPareto_of_isKKTMultiplierAt hxBar hg hε hkkt hconv).isType1QuasiWeakPareto

end SufficientKKT

/-! ### Example 3.5: Approximate vs. Empty Exact Pareto Set -/

section Example1

/-- Nonconvex two-objective interval map
`f_1(x) = f_2(x) = [x_1^2 + (x_1 x_2 - 1)^2, 2 x_1^2 + (x_1 x_2 - 1)^2]` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def ex1Obj : Fin 2 → EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
  fun _ x ↦ ⟨(x 0 ^ 2 + (x 0 * x 1 - 1) ^ 2, 2 * x 0 ^ 2 + (x 0 * x 1 - 1) ^ 2),
    by nlinarith [sq_nonneg (x 0)]⟩

/-- Semi-infinite nonsmooth constraint family `g_t(x) = -t |x_1| - t |x_2|` for
`t ∈ Set.Icc (0 : ℝ) 1` on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def ex1Constr (t : Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(t : ℝ) * |x 0| - (t : ℝ) * |x 1|

/-- Constant tolerance intervals `ε_1 = ε_2 = [1, 2]` indexed over `Fin 2`. -/
@[nolint defsWithUnderscore]
def ex1Eps : Fin 2 → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(1, 2), by norm_num⟩

/-- Every point of `EuclideanSpace ℝ (Fin 2)` satisfies `ex1Constr t x ≤ 0` for all `t ∈ [0, 1]`. -/
theorem ex1_feasibleSet_eq_univ :
    feasibleSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ex1Constr = Set.univ :=
  Set.eq_univ_iff_forall.2 fun x ↦ mem_feasibleSet_iff.2 ⟨Set.mem_univ x, fun t ↦ by
    dsimp [ex1Constr]
    nlinarith [t.2.1, abs_nonneg (x 0), abs_nonneg (x 1)]⟩

/-- For `(ex1Obj, ex1Constr)` with tolerance `ex1Eps`, `0 : EuclideanSpace ℝ (Fin 2)` is a type-1
$\mathcal{E}$-quasi Pareto solution (and hence also type-2 $\mathcal{E}$-quasi-weakly Pareto). -/
theorem ex1_zero_isType1QuasiPareto :
    IsType1QuasiPareto ex1Obj ex1Constr Set.univ ex1Eps 0 := by
  rw [isType1QuasiPareto_def, ex1_feasibleSet_eq_univ]
  refine ⟨Set.mem_univ 0, ?_⟩
  rintro ⟨x, _, hle, k, hk⟩
  have hk_lt := intervalLt_iff.1 hk
  rw [NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    fst_intervalSMul_of_nonneg (norm_nonneg _), snd_intervalSMul_of_nonneg (norm_nonneg _),
    sub_zero] at hk_lt
  simp only [ex1Obj, ex1Eps, PiLp.zero_apply, sq, mul_zero, zero_sub, neg_mul, one_mul,
    neg_neg, zero_add] at hk_lt
  have hnorm_ge : |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using And.intro (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)
  have hprod_le : x 0 * x 1 ≤ ‖x‖ := by
    by_cases h1 : ‖x‖ ≤ 1
    · calc x 0 * x 1 ≤ |x 0| * |x 1| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hnorm_ge.1 hnorm_ge.2 (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖x‖ := mul_one _
    · push Not at h1
      have hsq : x 0 * x 0 + (x 0 * x 1 - 1) * (x 0 * x 1 - 1) ≤ 1 - ‖x‖ * 2 := hk_lt.1
      nlinarith [norm_nonneg x]
  have hx0 : x = 0 := norm_eq_zero.1 <| le_antisymm
    (by
      have h1 : x 0 * x 0 + (x 0 * x 1 - 1) * (x 0 * x 1 - 1) ≤ 1 - ‖x‖ * 2 := hk_lt.1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 * x 1), hprod_le]) (norm_nonneg x)
  subst hx0
  simp at hk_lt

/-- For `ex1Constr` on `Set.univ`, the limiting constraint qualification `(LCQ)` holds at every
point `x ∈ EuclideanSpace ℝ (Fin 2)`. -/
theorem ex1_isLimitingCQAt (x : EuclideanSpace ℝ (Fin 2)) :
    IsLimitingCQAt ex1Constr Set.univ x := by
  rw [isLimitingCQAt_def, ex1_feasibleSet_eq_univ, innerLimitingNormalCone_univ]
  rintro v hv
  rw [Set.mem_singleton_iff] at hv; subst hv
  refine ⟨0, ?_, 0, by simp, add_zero 0⟩
  exact Set.mem_iUnion₂.2 ⟨0, zero_mem_activeMultipliers _ _, by simp [subdiffConicSum_def]⟩

/-- For `(ex1Obj, ex1Constr)` with tolerance `ex1Eps`, the necessary KKT condition holds at
`0 : EuclideanSpace ℝ (Fin 2)`. -/
theorem ex1_exists_kkt :
    ∃ (lamL lamU : Fin 2 → ℝ) (μ : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0),
      IsKKTMultiplierAt ex1Obj ex1Constr Set.univ ex1Eps 0 lamL lamU μ := by
  have hc_coord : ∀ j : Fin 2, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j) :=
    fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).of_le le_top
  have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (ex1Obj 0 x).fst) :=
    ((hc_coord 0).pow 2).add (((hc_coord 0).mul (hc_coord 1)).sub contDiff_const |>.pow 2)
  have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (ex1Obj 0 x).snd) :=
    (contDiff_const.mul ((hc_coord 0).pow 2)).add
      (((hc_coord 0).mul (hc_coord 1)).sub contDiff_const |>.pow 2)
  exact exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto isClosed_univ
    (fun t ↦ (continuous_const.mul (PiLp.continuous_apply 2 _ 0).abs).sub
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1).abs))
    (fun _ ↦ isLocallyLipschitzAt_of_contDiffAt hc0.contDiffAt)
    (fun _ ↦ isLocallyLipschitzAt_of_contDiffAt hc1.contDiffAt)
    (fun _ ↦ by simp [ex1Eps]) (ex1_isLimitingCQAt 0)
    ex1_zero_isType1QuasiPareto.isType2QuasiPareto.isType2QuasiWeakPareto

/-- For `(ex1Obj, ex1Constr)` on `Set.univ`, the exact (`ε = 0`) type-2 weakly Pareto solution set
is empty. -/
theorem ex1_exact_pareto_empty (xStar : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsType2QuasiWeakPareto ex1Obj ex1Constr Set.univ (fun _ ↦ 0) xStar := by
  rw [isType2QuasiWeakPareto_zero_iff, ex1_feasibleSet_eq_univ]
  rintro ⟨_, hno⟩
  have hposL : 0 < (ex1Obj 0 xStar).fst := by
    dsimp [ex1Obj]
    by_cases hx0 : xStar 0 = 0
    · simp [hx0]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (2 / (ex1Obj 0 xStar).fst))
  let k : ℝ := (N : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hk_gt : Real.sqrt (2 / (ex1Obj 0 xStar).fst) < k := hN.trans (by dsimp [k]; linarith)
  have hsq_gt : 2 / (ex1Obj 0 xStar).fst < k ^ 2 := by
    have hnn : 0 ≤ 2 / (ex1Obj 0 xStar).fst := div_nonneg zero_le_two hposL.le
    calc 2 / (ex1Obj 0 xStar).fst = Real.sqrt (2 / (ex1Obj 0 xStar).fst) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ < k ^ 2 := pow_lt_pow_left₀ hk_gt (Real.sqrt_nonneg _) two_ne_zero
  have h2_lt : 2 / k ^ 2 < (ex1Obj 0 xStar).fst := by
    rw [div_lt_iff₀ (pow_pos hk_pos 2)]
    linarith [(div_lt_iff₀ hposL).1 hsq_gt]
  let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / k, k]
  refine hno ⟨xk, Set.mem_univ xk, vectorIntervalStrict_iff.2 fun i ↦ ?_⟩
  rw [intervalStrictLt_iff]
  have hxk0 : xk 0 = 1 / k := rfl
  have hxk1 : xk 1 = k := rfl
  have hprod : xk 0 * xk 1 - 1 = 0 := by rw [hxk0, hxk1, one_div_mul_cancel hk_pos.ne', sub_self]
  have hfL_xk : (ex1Obj i xk).fst = 1 / k ^ 2 := by
    change xk 0 ^ 2 + (xk 0 * xk 1 - 1) ^ 2 = 1 / k ^ 2
    rw [hprod, hxk0, zero_pow two_ne_zero, add_zero, div_pow, one_pow]
  have hfU_xk : (ex1Obj i xk).snd = 2 / k ^ 2 := by
    change 2 * xk 0 ^ 2 + (xk 0 * xk 1 - 1) ^ 2 = 2 / k ^ 2
    rw [hprod, hxk0, zero_pow two_ne_zero, add_zero, div_pow, one_pow, mul_one_div]
  have hfL_eq : (ex1Obj i xStar).fst = (ex1Obj 0 xStar).fst := rfl
  rw [hfL_xk, hfU_xk, hfL_eq]
  exact ⟨(div_lt_div_of_pos_right one_lt_two (pow_pos hk_pos 2)).trans h2_lt,
    h2_lt.trans_le (hfL_eq ▸ (ex1Obj i xStar).fst_le_snd)⟩

end Example1

/-! ### Example 3.10 and Limiting Subdifferential of $\partial f^U(0)$ -/

section Example2

/-- Piecewise-linear lower endpoint `f^L(x) = x/2` (`x ≥ 0`), `2x/3` (`x < 0`), equal to
`min (x / 2) (2 * x / 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def ex2FL (x : ℝ) : ℝ :=
  if 0 ≤ x then x / 2 else 2 * x / 3

/-- Piecewise-linear upper endpoint `f^U(x) = 2x/3` (`x ≥ 0`), `x/2` (`x < 0`), equal to
`max (2 * x / 3) (x / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def ex2FU (x : ℝ) : ℝ :=
  if 0 ≤ x then 2 * x / 3 else x / 2

/-- Piecewise-linear interval objective `[ex2FL x, ex2FU x]` indexed over `Unit` (`m = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def ex2Obj : Unit → ℝ → NonemptyInterval ℝ :=
  fun _ ↦ mkIntervalFun ex2FL ex2FU fun x ↦ by
    dsimp [ex2FL, ex2FU]; split_ifs with hx <;> linarith

/-- Semi-infinite linear constraint family `g_t(x) = -t x` (`t ∈ [0, 1]`) on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def ex2Constr (t : Set.Icc (0 : ℝ) 1) (x : ℝ) : ℝ :=
  -(t : ℝ) * x

/-- Tolerance interval `ε = [2/3, 3/4]` separating strict approximate generalized convexity from
generalized convexity. -/
@[nolint defsWithUnderscore]
noncomputable def ex2Eps : Unit → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(2 / 3, 3 / 4), by norm_num⟩

/-- The pair `(ex2Obj, ex2Constr)` is strictly $\mathcal{E}$-pseudo-quasi generalized convex on `ℝ`
at `0` for `ε = [2/3, 3/4]`. -/
theorem ex2_isStrictlyEpsPseudoQuasiGenConvexAt :
    IsStrictlyEpsPseudoQuasiGenConvexAt ex2Obj ex2Constr Set.univ ex2Eps 0 := by
  rw [isStrictlyEpsPseudoQuasiGenConvexAt_def]
  intro x hx _ _ _ _ _ _
  have hne : x ≠ 0 := hx.2
  have hex0_L : ex2FL 0 = 0 := by simp [ex2FL]
  have hex0_U : ex2FU 0 = 0 := by simp [ex2FU]
  refine ⟨0, Metric.zero_mem_polarCone _, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · simp only [ex2Obj, fst_mkIntervalFun, hex0_L, ex2Eps, sub_zero, Real.norm_eq_abs]
    dsimp only [ex2FL]
    split_ifs with h0
    · have hx_pos : 0 < x := lt_of_le_of_ne h0 hne.symm
      rw [abs_of_pos hx_pos]; linarith
    · have hx_neg : x < 0 := not_le.1 h0
      rw [abs_of_neg hx_neg]; linarith
  · simp only [ex2Obj, snd_mkIntervalFun, hex0_U, ex2Eps, sub_zero, Real.norm_eq_abs]
    dsimp only [ex2FU]
    split_ifs with h0
    · have hx_pos : 0 < x := lt_of_le_of_ne h0 hne.symm
      rw [abs_of_pos hx_pos]; linarith
    · have hx_neg : x < 0 := not_le.1 h0
      rw [abs_of_neg hx_neg]; linarith

private lemma mem_innerFrechetSubdiff_real_iff {φ : ℝ → ℝ} {x v : ℝ} :
    v ∈ innerFrechetSubdiff (fun z : ℝ ↦ (φ z : EReal)) x ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, |y - x| < δ →
        φ x + v * (y - x) - ε * |y - x| ≤ φ y := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, ne_eq, true_and,
    EReal.toReal_coe, EReal.coe_le_coe_iff, Real.norm_eq_abs]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun y _ ↦ ?_
  have hinner : ⟪v, y - x⟫_ℝ = v * (y - x) := mul_comm _ _
  rw [hinner]

private lemma hasStrictFDerivAt_const_mul_real (c u : ℝ) :
    HasStrictFDerivAt (fun z : ℝ ↦ c * z) (innerSL ℝ c) u :=
  (innerSL ℝ c).hasStrictFDerivAt (x := u) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ mul_comm z c)

private lemma innerFrechetSubdiff_eq_singleton_of_eventuallyEq_linear {φ : ℝ → ℝ} {c u : ℝ}
    (hev : φ =ᶠ[𝓝 u] fun z ↦ c * z) :
    innerFrechetSubdiff (fun z : ℝ ↦ (φ z : EReal)) u = {c} := by
  ext v
  rw [mem_innerFrechetSubdiff_iff]
  have hcongr : frechetSubdiff (fun z : ℝ ↦ (φ z : EReal)) u =
      frechetSubdiff (fun z : ℝ ↦ ((c * z : ℝ) : EReal)) u := by
    ext ξ; simp only [mem_frechetSubdiff_coe_iff, hev.eq_of_nhds]
    exact forall₂_congr fun _ _ ↦ eventually_congr (hev.mono fun _ hy ↦ by rw [hy])
  rw [hcongr, (hasStrictFDerivAt_const_mul_real c u).hasFDerivAt.frechetSubdiff_coe_eq_singleton,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simpa using DFunLike.congr_fun h (1 : ℝ), fun h ↦ by subst h; rfl⟩

/-- Exact Mordukhovich limiting subdifferential of `ex2FL` at `0`:
`innerLimitingSubdiff ex2FL 0 = {1/2, 2/3}`. -/
theorem ex2_subdiff_fst :
    innerLimitingSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0 = {(1 / 2 : ℝ), (2 / 3 : ℝ)} := by
  have hfre_pos : ∀ u > (0 : ℝ),
      innerFrechetSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) u = {1 / 2} := fun u hu ↦
    innerFrechetSubdiff_eq_singleton_of_eventuallyEq_linear
      (eventually_of_mem (Ioi_mem_nhds hu) fun z hz ↦ by simp [ex2FL, le_of_lt hz]; ring)
  have hfre_neg : ∀ u < (0 : ℝ),
      innerFrechetSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) u = {2 / 3} := fun u hu ↦
    innerFrechetSubdiff_eq_singleton_of_eventuallyEq_linear
      (eventually_of_mem (Iio_mem_nhds hu) fun z hz ↦ by simp [ex2FL, not_le.2 hz]; ring)
  have hfre_zero : innerFrechetSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    rw [mem_innerFrechetSubdiff_real_iff] at hv
    obtain ⟨δ, hδ, hball⟩ := hv (1 / 24) (by norm_num)
    let t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have hp := hball t (by rw [sub_zero, abs_of_pos ht]; exact half_lt_self hδ)
    have hn := hball (-t) (by rw [sub_zero, abs_neg, abs_of_pos ht]; exact half_lt_self hδ)
    simp only [ex2FL, le_refl, ↓reduceIte, zero_div, zero_add, sub_zero, ht.le, abs_of_pos ht,
      not_le.2 (neg_lt_zero.2 ht), abs_neg] at hp hn
    linarith [show v ≤ 1 / 2 + 1 / 24 by nlinarith, show 2 / 3 - 1 / 24 ≤ v by nlinarith]
  have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hv with ⟨_, _, u, d, hmem, _, _, hd⟩
    have hpair : ∀ n, d n = 1 / 2 ∨ d n = 2 / 3 := fun n ↦ by
      rcases lt_trichotomy (u n) 0 with hlt | h0 | hgt
      · right; exact Set.mem_singleton_iff.1 (hfre_neg (u n) hlt ▸ hmem n)
      · exact False.elim (Set.notMem_empty (d n) (hfre_zero ▸ h0 ▸ hmem n))
      · left; exact Set.mem_singleton_iff.1 (hfre_pos (u n) hgt ▸ hmem n)
    exact (isClosed_singleton.union isClosed_singleton).mem_of_tendsto hd
      (Eventually.of_forall hpair)
  · rintro (rfl | rfl)
    · refine mem_innerLimitingSubdiff_iff_exists_seq.2
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1),
          fun _ ↦ 1 / 2, fun n ↦ ?_, htend0, ?_, tendsto_const_nhds⟩
      · rw [hfre_pos _ (by positivity)]; exact Set.mem_singleton _
      · have heq : (fun n : ℕ ↦ (ex2FL ((1 : ℝ) / ((n : ℝ) + 1)) : EReal).toReal) =
            fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) / 2 := funext fun n ↦ by
          rw [EReal.toReal_coe]; dsimp [ex2FL]; split_ifs with h
          · rfl
          · exfalso; exact h (by positivity)
        have hf0 : (ex2FL 0 : EReal).toReal = 0 := by simp [ex2FL]
        rw [heq, hf0]
        simpa using htend0.div_const (2 : ℝ)
    · refine mem_innerLimitingSubdiff_iff_exists_seq.2
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1)),
          fun _ ↦ 2 / 3, fun n ↦ ?_, by simpa using htend0.neg, ?_, tendsto_const_nhds⟩
      · rw [hfre_neg _ (neg_lt_zero.2 (by positivity))]; exact Set.mem_singleton _
      · have heq : (fun n : ℕ ↦ (ex2FL (-((1 : ℝ) / ((n : ℝ) + 1))) : EReal).toReal) =
            fun n : ℕ ↦ 2 * (-((1 : ℝ) / ((n : ℝ) + 1))) / 3 := funext fun n ↦ by
          rw [EReal.toReal_coe]; dsimp [ex2FL]; split_ifs with h
          · exfalso; linarith [show (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) by positivity]
          · rfl
        have hf0 : (ex2FL 0 : EReal).toReal = 0 := by simp [ex2FL]
        rw [heq, hf0]
        simpa using ((htend0.neg).const_mul (2 : ℝ)).div_const (3 : ℝ)

/-- Exact Mordukhovich limiting subdifferential of `ex2FU` at `0`: since
`ex2FU x = max (2 * x / 3) (x / 2)` is convex on `ℝ`, its limiting subdifferential at `0` is the
entire closed interval `Set.Icc (1 / 2) (2 / 3)` rather than the two-point set `{1 / 2, 2 / 3}`. -/
theorem ex2_subdiff_snd_eq_Icc :
    innerLimitingSubdiff (fun z : ℝ ↦ (ex2FU z : EReal)) 0 = Set.Icc (1 / 2 : ℝ) (2 / 3 : ℝ) := by
  have hex2_max : ∀ x : ℝ, ex2FU x = max (2 * x / 3) (x / 2) := fun x ↦ by
    dsimp [ex2FU]
    split_ifs with hx
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  have hconv : ConvexOn ℝ Set.univ ex2FU := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [hex2_max, smul_eq_mul]
    exact max_le
      ((by ring : 2 * (a * x + b * y) / 3 = a * (2 * x / 3) + b * (2 * y / 3)).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      ((by ring : (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2)).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
  rw [innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hconv]
  ext v
  rw [TauCeti.mem_subdifferential_iff, Set.mem_Icc]
  have hf0 : (ex2FU 0 : EReal) = 0 := by simp [ex2FU]
  rw [hf0]
  constructor
  · rintro ⟨_, _, h⟩
    have h1 := h 1
    have hm1 := h (-1)
    simp only [innerₗ_apply_apply, sub_zero, zero_add, ex2FU, zero_le_one, ↓reduceIte,
      EReal.coe_le_coe_iff] at h1 hm1
    have hn1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    simp only [hn1, ↓reduceIte] at hm1
    have hi1 : ⟪(1 : ℝ), v⟫_ℝ = v := by simp
    have him1 : ⟪(-1 : ℝ), v⟫_ℝ = -v := by simp
    rw [hi1] at h1
    rw [him1] at hm1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv1, hv2⟩
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ ?_⟩
    simp only [innerₗ_apply_apply, sub_zero, zero_add, EReal.coe_le_coe_iff, ex2FU]
    have hi : ⟪y, v⟫_ℝ = y * v := mul_comm v y
    rw [hi]
    split_ifs with hy <;> nlinarith

/-- Witness showing `7 / 12` belongs to `innerLimitingSubdiff ex2FU 0`, so
`innerLimitingSubdiff ex2FU 0 ≠ {1 / 2, 2 / 3}`. -/
theorem ex2_subdiff_snd_ne_pair :
    (7 / 12 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FU z : EReal)) 0 ∧
      innerLimitingSubdiff (fun z : ℝ ↦ (ex2FU z : EReal)) 0 ≠ {(1 / 2 : ℝ), (2 / 3 : ℝ)} := by
  rw [ex2_subdiff_snd_eq_Icc]
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have hmem : (7 / 12 : ℝ) ∈ ({(1 / 2 : ℝ), (2 / 3 : ℝ)} : Set ℝ) :=
    h ▸ (show (7 / 12 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (2 / 3 : ℝ) by norm_num)
  norm_num at hmem

private lemma ex2Constr_subdiff (t : Set.Icc (0 : ℝ) 1) (xBar : ℝ) :
    innerLimitingSubdiff (fun z : ℝ ↦ (ex2Constr t z : EReal)) xBar = {-(t : ℝ)} :=
  innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt
    (hasStrictFDerivAt_const_mul_real (-(t : ℝ)) xBar)

/-- The pair `(ex2Obj, ex2Constr)` is not generalized convex on `ℝ` at `0` (and hence not strictly
generalized convex on `ℝ` at `0`). -/
theorem ex2_not_isGeneralizedConvexAt :
    ¬ IsGeneralizedConvexAt ex2Obj ex2Constr Set.univ 0 := by
  rw [isGeneralizedConvexAt_def]
  intro h
  have hzL : (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((ex2Obj () z).fst : EReal)) 0 := by
    change (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0
    rw [ex2_subdiff_fst]; simp
  have hzU : (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((ex2Obj () z).snd : EReal)) 0 := by
    change (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FU z : EReal)) 0
    rw [ex2_subdiff_snd_eq_Icc]; norm_num
  have hxStar : ∀ t : Set.Icc (0 : ℝ) 1,
      -(t : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2Constr t z : EReal)) 0 := fun t ↦ by
    rw [ex2Constr_subdiff]; exact Set.mem_singleton _
  obtain ⟨ν, _, hL, _, hg, _⟩ := h 1 (Set.mem_univ 1) (fun _ ↦ 2 / 3) (fun _ ↦ 2 / 3)
    (fun t ↦ -(t : ℝ)) (fun _ ↦ hzL) (fun _ ↦ hzU) hxStar
  have h1 := hL ()
  have h2 := hg ⟨1, by norm_num⟩
  simp only [ex2Obj, fst_mkIntervalFun, ex2FL, zero_le_one, le_refl, ↓reduceIte, zero_div,
    sub_zero, ex2Constr, mul_one, mul_zero] at h1 h2
  have hi1 : ⟪(2 / 3 : ℝ), ν⟫_ℝ = (2 / 3) * ν := mul_comm _ _
  have hi2 : ⟪(-1 : ℝ), ν⟫_ℝ = -ν := by simp
  rw [hi1] at h1
  rw [hi2] at h2
  linarith

end Example2

/-! ### Remark 3.12: Non-Sufficiency, Positive-Multiplier Counterexample, and Strengthened Claim -/

section SufficiencyRemarks

/-- KKT stationarity alone (without $\mathcal{E}$-pseudo-quasi generalized convexity) does not imply
type-2 $\mathcal{E}$-quasi-weakly Pareto optimality: for `f(x) = [x^3, x^3]`, `g = 0`, `Ω = ℝ`, and
`ε = [0, 0]`, KKT holds at `xBar = 0`, yet `x = -1` strictly dominates `0`. -/
theorem kkt_not_sufficient_without_genConvex :
    let f : Unit → ℝ → NonemptyInterval ℝ := fun _ x ↦ NonemptyInterval.pure (x ^ 3)
    let g : Unit → ℝ → ℝ := fun _ _ ↦ 0
    let ε : Unit → NonemptyInterval ℝ := fun _ ↦ 0
    IsKKTMultiplierAt f g Set.univ ε 0 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 0 ∧
      ¬ IsType2QuasiWeakPareto f g Set.univ ε 0 := by
  dsimp only
  let f : Unit → ℝ → NonemptyInterval ℝ := fun _ x ↦ NonemptyInterval.pure (x ^ 3)
  let g : Unit → ℝ → ℝ := fun _ _ ↦ 0
  let ε : Unit → NonemptyInterval ℝ := fun _ ↦ 0
  have hcub_sub : innerLimitingSubdiff (fun z : ℝ ↦ ((z ^ 3 : ℝ) : EReal)) 0 = {0} := by
    have hc : ContDiffAt ℝ 1 (fun z : ℝ ↦ z ^ 3) 0 := (contDiff_id.pow 3).contDiffAt
    rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt hc]
    have hd : HasGradientAt (fun z : ℝ ↦ z ^ 3) 0 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * (0 : ℝ) ^ (3 - 1)) 0 := hasDerivAt_pow 3 0
      simpa using h1.hasFDerivAt
    rw [hd.gradient]
  have hg_lip : ∀ t : Unit, IsLocallyLipschitzAt (g t) 0 := fun _ ↦ isLocallyLipschitzAt_const 0 0
  have hg_sub : innerLimitingSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0 = {0} := by
    have hd : HasStrictFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) 0 := by
      simpa using hasStrictFDerivAt_const (0 : ℝ) (0 : ℝ)
    exact innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hd
  refine ⟨(isKKTMultiplierAt_iff_exists (f := f) (g := g) (Ω := Set.univ) (ε := ε)
      (lamL := fun _ ↦ 1 / 2) (lamU := fun _ ↦ 1 / 2) (μ := 0) hg_lip).2 ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      zero_mem_activeMultipliers _ _, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 0, 0,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, Metric.mem_closedBall_self zero_le_one,
      by simp, by simp⟩
    · change (0 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((z ^ 3 : ℝ) : EReal)) 0
      rw [hcub_sub]; rfl
    · change (0 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((z ^ 3 : ℝ) : EReal)) 0
      rw [hcub_sub]; rfl
    · change (0 : ℝ) ∈ innerLimitingSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0
      rw [hg_sub]; rfl
  · rw [isType2QuasiWeakPareto_zero_iff]
    rintro ⟨_, hno⟩
    refine hno ⟨-1, ⟨Set.mem_univ _, fun _ ↦ le_rfl⟩, fun _ ↦ ?_⟩
    rw [intervalStrictLt_iff]
    norm_num [f]

/-- Lower endpoint `φL(x) = max 0 (min |x| (1 - |x|))` of the locally Lipschitz positive-multiplier
counterexample: `φL(0) = φL(1) = 0`, `0 ≤ φL(x) ≤ 1/2` everywhere, and `φL(x) = |x|` near `0`. -/
@[nolint defsWithUnderscore]
def remark312CounterFL (x : ℝ) : ℝ :=
  max 0 (min |x| (1 - |x|))

/-- Upper endpoint `φU(x) = max (1 / 2) (1 - x)` of the locally Lipschitz positive-multiplier
counterexample: `φU(0) = 1`, `φU(1) = 1 / 2 < 1`, and `φL(x) ≤ 1 / 2 ≤ φU(x)` everywhere. -/
@[nolint defsWithUnderscore]
noncomputable def remark312CounterFU (x : ℝ) : ℝ :=
  max (1 / 2) (1 - x)

/-- Interval objective `f(x) = [remark312CounterFL x, remark312CounterFU x]` showing that strictly
positive KKT multipliers under non-strict `IsEpsPseudoQuasiGenConvexAt` need not yield type-1
quasi Pareto optimality. -/
@[nolint defsWithUnderscore]
noncomputable def remark312CounterObj : Unit → ℝ → NonemptyInterval ℝ :=
  fun _ ↦ mkIntervalFun remark312CounterFL remark312CounterFU fun x ↦ by
    dsimp [remark312CounterFL, remark312CounterFU]
    have h1 := min_le_left |x| (1 - |x|)
    have h2 := min_le_right |x| (1 - |x|)
    exact (max_le (by norm_num) (by linarith)).trans (le_max_left _ _)

/-- On `ℝ` (`m = 1`), `remark312CounterObj` has `1`-Lipschitz endpoints, `g = 0` is locally
Lipschitz, `Ω = Set.univ` is nonempty and closed, `(remark312CounterObj, g)` is
$\mathcal{E}$-pseudo-quasi generalized convex on `Ω` at `xBar = 0` for `ε = [0, 0]`, and KKT holds
at `xBar = 0` with strictly positive multipliers `lamL = lamU = 1 / 2 > 0` (`zL = 1 ∈ ∂f^L(0)`,
`zU = -1 ∈ ∂f^U(0)`), yet `0 ∉ ε-S_1^q` because `x = 1` satisfies `f(1) = [0, 1/2] <_{LU} [0, 1]
= f(0)`. -/
theorem not_isType1QuasiPareto_of_pos_kkt_and_epsPseudoQuasi :
    let g : Unit → ℝ → ℝ := fun _ _ ↦ 0
    let ε : Unit → NonemptyInterval ℝ := fun _ ↦ 0
    let lamL : Unit → ℝ := fun _ ↦ 1 / 2
    let lamU : Unit → ℝ := fun _ ↦ 1 / 2
    LipschitzWith 1 remark312CounterFL ∧
    LipschitzWith 1 remark312CounterFU ∧
    (0 : ℝ) ∈ feasibleSet Set.univ g ∧
    (∀ i, 0 < lamL i ∧ 0 < lamU i) ∧
    IsKKTMultiplierAt remark312CounterObj g Set.univ ε 0 lamL lamU 0 ∧
    IsEpsPseudoQuasiGenConvexAt remark312CounterObj g Set.univ ε 0 ∧
    ¬ IsType1QuasiPareto remark312CounterObj g Set.univ ε 0 := by
  dsimp only
  let g : Unit → ℝ → ℝ := fun _ _ ↦ 0
  let ε : Unit → NonemptyInterval ℝ := fun _ ↦ 0
  let lamL : Unit → ℝ := fun _ ↦ 1 / 2
  let lamU : Unit → ℝ := fun _ ↦ 1 / 2
  have hlipL : LipschitzWith 1 remark312CounterFL :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      dsimp [remark312CounterFL]
      have hxy := abs_le.1 (abs_abs_sub_abs_le_abs_sub x y)
      have hmin_sub : |min |x| (1 - |x|) - min |y| (1 - |y|)| ≤ |x - y| := by
        rw [abs_le]
        rcases le_total |x| (1 - |x|) with hx | hx <;>
          rcases le_total |y| (1 - |y|) with hy | hy
        · rw [min_eq_left hx, min_eq_left hy]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_left hx, min_eq_right hy]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right hx, min_eq_left hy]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right hx, min_eq_right hy]; exact ⟨by linarith, by linarith⟩
      rw [abs_le]
      rcases le_total (0 : ℝ) (min |x| (1 - |x|)) with hx0 | hx0 <;>
        rcases le_total (0 : ℝ) (min |y| (1 - |y|)) with hy0 | hy0
      · rw [max_eq_right hx0, max_eq_right hy0]; exact abs_le.1 hmin_sub
      · rw [max_eq_right hx0, max_eq_left hy0]
        exact ⟨by linarith [abs_nonneg (x - y)], by linarith [(abs_le.1 hmin_sub).2]⟩
      · rw [max_eq_left hx0, max_eq_right hy0]
        exact ⟨by linarith [(abs_le.1 hmin_sub).1], by linarith [abs_nonneg (x - y)]⟩
      · rw [max_eq_left hx0, max_eq_left hy0]
        exact ⟨by linarith [abs_nonneg (x - y)], by linarith [abs_nonneg (x - y)]⟩
  have hlipU : LipschitzWith 1 remark312CounterFU :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
      dsimp [remark312CounterFU]
      have hxy := abs_le.1 (le_rfl : |x - y| ≤ |x - y|)
      rcases le_total (1 / 2 : ℝ) (1 - x) with hx | hx <;>
        rcases le_total (1 / 2 : ℝ) (1 - y) with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_right hx, max_eq_left hy]
        exact ⟨by linarith [abs_nonneg (x - y)], by linarith⟩
      · rw [max_eq_left hx, max_eq_right hy]
        exact ⟨by linarith, by linarith [abs_nonneg (x - y)]⟩
      · rw [max_eq_left hx, max_eq_left hy]
        exact ⟨by linarith [abs_nonneg (x - y)], by linarith [abs_nonneg (x - y)]⟩
  have hsubL : innerLimitingSubdiff (fun z : ℝ ↦ (remark312CounterFL z : EReal)) 0 =
      Metric.closedBall (0 : ℝ) 1 := by
    have hev : (fun z : ℝ ↦ (remark312CounterFL z : EReal)) =ᶠ[𝓝 (0 : ℝ)]
        fun z : ℝ ↦ (‖z - (0 : ℝ)‖ : EReal) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1 / 2) (by norm_num)] with z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      simp only [remark312CounterFL, sub_zero, Real.norm_eq_abs, EReal.coe_eq_coe_iff]
      rw [min_eq_left (by linarith), max_eq_right (abs_nonneg z)]
    rw [innerLimitingSubdiff_congr_nhds hev, innerLimitingSubdiff_norm_sub_self_eq_closedBall]
  have hsubU : innerLimitingSubdiff (fun z : ℝ ↦ (remark312CounterFU z : EReal)) 0 = {-1} := by
    have hev : (fun z : ℝ ↦ (remark312CounterFU z : EReal)) =ᶠ[𝓝 (0 : ℝ)]
        fun z : ℝ ↦ ((1 - z : ℝ) : EReal) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1 / 2) (by norm_num)] with z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      simp only [remark312CounterFU, EReal.coe_eq_coe_iff]
      exact max_eq_right (by linarith [(abs_lt.1 hz).2])
    have hd : HasStrictFDerivAt (fun z : ℝ ↦ 1 - z) (innerSL ℝ (-1 : ℝ)) 0 := by
      have h1 := (hasStrictFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : ℝ)).add
        (hasStrictFDerivAt_const_mul_real (-1 : ℝ) 0)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv (zero_add _)
      change (1 : ℝ) + -1 * z = 1 - z
      ring
    rw [innerLimitingSubdiff_congr_nhds hev,
      innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hd]
  have hg_lip : ∀ t : Unit, IsLocallyLipschitzAt (g t) 0 := fun _ ↦ isLocallyLipschitzAt_const 0 0
  have hg_sub : innerLimitingSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0 = {0} :=
    innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt
      (by simpa using hasStrictFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ))
  refine ⟨hlipL, hlipU, ⟨Set.mem_univ 0, fun _ ↦ le_rfl⟩, fun _ ↦ by norm_num [lamL, lamU],
    ?_, ?_, ?_⟩
  · rw [isKKTMultiplierAt_iff_exists hg_lip]
    refine ⟨fun _ ↦ by norm_num [lamL], fun _ ↦ by norm_num [lamU], by norm_num [lamL, lamU],
      zero_mem_activeMultipliers _ _, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 0, 0, 0,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, Metric.mem_closedBall_self zero_le_one,
      by simp, ?_⟩
    · change (1 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (remark312CounterFL z : EReal)) 0
      rw [hsubL, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; norm_num
    · change (-1 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (remark312CounterFU z : EReal)) 0
      rw [hsubU]; rfl
    · change (0 : ℝ) ∈ innerLimitingSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0
      rw [hg_sub]; rfl
    · dsimp only [lamL, lamU]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, smul_eq_mul, Finset.sum_singleton,
        Finsupp.support_zero, Finset.sum_empty, add_zero]
      norm_num
  · rw [isEpsPseudoQuasiGenConvexAt_def]
    intro x _ zL zU xStar _ hzU hxStar
    have hzU0 : zU () = -1 := by
      have h1 := hzU ()
      change zU () ∈ innerLimitingSubdiff (fun z : ℝ ↦ (remark312CounterFU z : EReal)) 0 at h1
      rwa [hsubU, Set.mem_singleton_iff] at h1
    have hxStar0 : xStar () = 0 := by
      have h1 := hxStar ()
      change xStar () ∈ innerLimitingSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0 at h1
      rwa [hg_sub, Set.mem_singleton_iff] at h1
    by_cases hx0 : x ≤ 0
    · refine ⟨0, Metric.zero_mem_polarCone _, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      · have h0_val : (ε ()).snd = 0 := rfl
        have hf0 : remark312CounterFL 0 = 0 := by norm_num [remark312CounterFL]
        rw [h0_val]
        simp only [remark312CounterObj, fst_mkIntervalFun, hf0, zero_mul, sub_zero]
        exact le_max_left _ _
      · have h0_val : (ε ()).fst = 0 := rfl
        have hf0 : remark312CounterFU 0 = 1 := by norm_num [remark312CounterFU]
        rw [h0_val]
        simp only [remark312CounterObj, snd_mkIntervalFun, hf0, zero_mul, sub_zero]
        exact (by linarith : (1 : ℝ) ≤ 1 - x).trans (le_max_right _ _)
    · push Not at hx0
      refine ⟨x, by simp, fun _ _ ↦ ?_, fun _ hU ↦ ?_,
        fun _ _ ↦ ?_, fun bStar hbStar ↦ ?_⟩
      · have h0_val : (ε ()).snd = 0 := rfl
        have hf0 : remark312CounterFL 0 = 0 := by norm_num [remark312CounterFL]
        rw [h0_val]
        simp only [remark312CounterObj, fst_mkIntervalFun, hf0, zero_mul, sub_zero]
        exact le_max_left _ _
      · exfalso
        have h0_val : (ε ()).fst = 0 := rfl
        have hi : ⟪zU (), x⟫_ℝ = zU () * x := mul_comm _ _
        rw [h0_val, zero_mul, add_zero, hi, hzU0] at hU
        linarith
      · rw [hxStar0, inner_zero_left]
      · have hb : |bStar| ≤ 1 := by
          simpa [Metric.mem_closedBall, Real.norm_eq_abs] using hbStar
        have hi : ⟪bStar, x⟫_ℝ = bStar * x := mul_comm _ _
        rw [hi, sub_zero, Real.norm_eq_abs, abs_of_pos hx0]
        nlinarith [(abs_le.1 hb).2]
  · rw [isType1QuasiPareto_zero_iff]
    rintro ⟨_, hno⟩
    refine hno ⟨1, ⟨Set.mem_univ 1, fun _ ↦ le_rfl⟩,
      vectorIntervalPreceq_iff.2 ⟨fun _ ↦ ?_, (), ?_⟩⟩
    · rw [intervalLE_iff]; norm_num [remark312CounterObj, remark312CounterFL, remark312CounterFU]
    · rw [intervalLt_iff]; norm_num [remark312CounterObj, remark312CounterFL, remark312CounterFU]

/-- If `(f, g)` satisfies `IsStrongEpsPseudoQuasiGenConvexAt` at `xBar ∈ feasibleSet Ω g` and KKT
holds with strictly positive weights `lamL i > 0` and `lamU i > 0` for all `i`, then `xBar` is a
type-1 $\mathcal{E}$-quasi Pareto solution (`xBar ∈ ε-S_1^q`). -/
theorem isType1QuasiPareto_of_pos_kkt_and_strongEpsPseudoQuasi
    {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hposL : ∀ i, 0 < lamL i)
    (hposU : ∀ i, 0 < lamU i)
    (hkkt : IsKKTMultiplierAt f g Ω ε xBar lamL lamU μ)
    (hconv : IsStrongEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType1QuasiPareto f g Ω ε xBar := by
  classical
  rw [isType1QuasiPareto_def]
  refine ⟨hxBar, ?_⟩
  rintro ⟨x, hxF, hle_all, k, hk⟩
  rcases (isKKTMultiplierAt_iff_exists hg).1 hkkt with
    ⟨hlamL, hlamU, _, hμ_act, zL, zU, xStar, bStar, ωStar,
      hzL, hzU, hxStar, hbStar, hωStar, hsum0⟩
  obtain ⟨ν, hν_pol, hL_le_imp, hL_lt_imp, hU_le_imp, hU_lt_imp, hg_imp, hball⟩ :=
    (isStrongEpsPseudoQuasiGenConvexAt_def f g Ω ε xBar).1 hconv x hxF.1 zL zU xStar
      hzL hzU hxStar
  have hL_le : ∀ i, ⟪zL i, ν⟫_ℝ + (ε i).snd * ‖x - xBar‖ ≤ 0 := fun i ↦ by
    have hle := (intervalLE_iff.1 (hle_all i)).1
    rw [NonemptyInterval.fst_sub, snd_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hle
    by_contra! hgt; linarith [hL_lt_imp i hgt]
  have hU_le : ∀ i, ⟪zU i, ν⟫_ℝ + (ε i).fst * ‖x - xBar‖ ≤ 0 := fun i ↦ by
    have hle := (intervalLE_iff.1 (hle_all i)).2
    rw [NonemptyInterval.snd_sub, fst_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hle
    by_contra! hgt; linarith [hU_lt_imp i hgt]
  have hk_strict : ⟪zL k, ν⟫_ℝ + (ε k).snd * ‖x - xBar‖ < 0 ∨
      ⟪zU k, ν⟫_ℝ + (ε k).fst * ‖x - xBar‖ < 0 := by
    have hk_cases := (intervalLt_iff.1 hk).2.2
    rw [NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      fst_intervalSMul_of_nonneg (norm_nonneg _), snd_intervalSMul_of_nonneg (norm_nonneg _),
      mul_comm ‖x - xBar‖, mul_comm ‖x - xBar‖] at hk_cases
    rcases hk_cases with hkL | hkU
    · left; by_contra! hge; linarith [hL_le_imp k hge]
    · right; by_contra! hge; linarith [hU_le_imp k hge]
  have hobj_lt : ∑ i : ι, (lamL i * ⟪zL i, ν⟫_ℝ + lamU i * ⟪zU i, ν⟫_ℝ) <
      -∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - xBar‖ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ by nlinarith [hlamL i, hlamU i, hL_le i, hU_le i])
      ⟨k, Finset.mem_univ k, ?_⟩
    rcases hk_strict with hkL | hkU
    · nlinarith [hposL k, hlamU k, hkL, hU_le k]
    · nlinarith [hlamL k, hposU k, hL_le k, hkU]
  exact false_of_kkt_stationarity_and_obj_lt hε hlamL hlamU hμ_act hxF.2 hg_imp hbStar hball
    hωStar hν_pol hsum0 hobj_lt

end SufficiencyRemarks

/-! ### Example 3.13: Strict Approximate Generalized Convexity on `Ω = ℝ` vs. `[0, ∞)` -/

section Example313

/-- Degenerate interval objective `f(x) = [ex2FL x, ex2FL x]` on `ℝ` (`m = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def ex313Obj : Unit → ℝ → NonemptyInterval ℝ :=
  fun _ x ↦ NonemptyInterval.pure (ex2FL x)

/-- Degenerate tolerance interval `ε = [2/3, 2/3]` indexed over `Unit`. -/
@[nolint defsWithUnderscore]
noncomputable def ex313Eps : Unit → NonemptyInterval ℝ :=
  fun _ ↦ NonemptyInterval.pure (2 / 3)

/-- Enlarged tolerance interval `ε' = [3/4, 3/4]` restoring strict approximate generalized
convexity on `Ω = Set.univ`. -/
@[nolint defsWithUnderscore]
noncomputable def ex313EpsRepaired : Unit → NonemptyInterval ℝ :=
  fun _ ↦ NonemptyInterval.pure (3 / 4)

/-- On `Ω = ℝ` (`Set.univ`) with `ε = [2 / 3, 2 / 3]`, `(ex313Obj, ex2Constr)` is not strictly
$\mathcal{E}$-pseudo-quasi generalized convex at `xBar = 0` (witnessed at `x = -1` and
`zL = zU = 2 / 3 ∈ ∂ex2FL(0)`), and is also not generalized convex at `0`. -/
theorem ex313_not_isStrictlyEpsPseudoQuasiGenConvexAt_univ :
    ¬ IsStrictlyEpsPseudoQuasiGenConvexAt ex313Obj ex2Constr Set.univ ex313Eps 0 ∧
      ¬ IsGeneralizedConvexAt ex313Obj ex2Constr Set.univ 0 := by
  have hz : (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((ex313Obj () z).fst : EReal)) 0 := by
    change (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0
    rw [ex2_subdiff_fst]; simp
  have hxStar : ∀ t : Set.Icc (0 : ℝ) 1,
      -(t : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2Constr t z : EReal)) 0 := fun t ↦ by
    rw [ex2Constr_subdiff]; exact Set.mem_singleton _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isStrictlyEpsPseudoQuasiGenConvexAt_def] at h
    obtain ⟨ν, _, hL, _, _, hball⟩ := h (-1) ⟨Set.mem_univ (-1), by norm_num⟩
      (fun _ ↦ 2 / 3) (fun _ ↦ 2 / 3) (fun t ↦ -(t : ℝ)) (fun _ ↦ hz) (fun _ ↦ hz) hxStar
    have hb := hball (-1) (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; norm_num)
    have hi_b : ⟪(-1 : ℝ), ν⟫_ℝ = -ν := by simp
    rw [hi_b, sub_zero, Real.norm_eq_abs, abs_neg, abs_one] at hb
    have hi_z : ⟪(2 / 3 : ℝ), ν⟫_ℝ = (2 / 3) * ν := mul_comm _ _
    have heps : (ex313Eps ()).snd = 2 / 3 := rfl
    have hlt := hL () (by rw [hi_z, heps, sub_zero, Real.norm_eq_abs, abs_neg, abs_one]; linarith)
    have hf0 : (ex313Obj () 0).fst = 0 := by simp [ex313Obj, ex2FL]
    have hfm1 : (ex313Obj () (-1)).fst = -2 / 3 := by dsimp [ex313Obj, ex2FL]; norm_num
    rw [hf0, hfm1, heps, sub_zero, Real.norm_eq_abs, abs_neg, abs_one] at hlt
    linarith
  · rw [isGeneralizedConvexAt_def] at h
    obtain ⟨ν, _, hL, _, hg, _⟩ := h 1 (Set.mem_univ 1)
      (fun _ ↦ 2 / 3) (fun _ ↦ 2 / 3) (fun t ↦ -(t : ℝ)) (fun _ ↦ hz) (fun _ ↦ hz) hxStar
    have h1 := hL (); have h2 := hg ⟨1, by norm_num⟩
    have hi1 : ⟪(2 / 3 : ℝ), ν⟫_ℝ = (2 / 3) * ν := mul_comm _ _
    have hi2 : ⟪(-1 : ℝ), ν⟫_ℝ = -ν := by simp
    have hf0 : (ex313Obj () 0).fst = 0 := by simp [ex313Obj, ex2FL]
    have hf1 : (ex313Obj () 1).fst = 1 / 2 := by dsimp [ex313Obj, ex2FL]; norm_num
    rw [hi1, hf1, hf0] at h1
    simp only [ex2Constr, mul_one, mul_zero] at h2
    rw [hi2] at h2; linarith

private lemma ex313_kkt_on_univ (ε : Unit → NonemptyInterval ℝ) :
    IsKKTMultiplierAt ex313Obj ex2Constr Set.univ ε 0
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (Finsupp.single ⟨1 / 2, by norm_num⟩ 1) := by
  have hg_lip : ∀ t : Set.Icc (0 : ℝ) 1, IsLocallyLipschitzAt (ex2Constr t) 0 := fun t ↦
    ⟨|(t : ℝ)|, abs_nonneg _, Set.univ, univ_mem, fun y _ z _ ↦ by
      simp only [ex2Constr, Real.norm_eq_abs]
      rw [show -(t : ℝ) * y - -(t : ℝ) * z = -(t : ℝ) * (y - z) by ring, abs_mul, abs_neg]⟩
  rw [isKKTMultiplierAt_iff_exists hg_lip]
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
    by intro t; simp [ex2Constr],
    fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun t ↦ -(t : ℝ), 0, 0,
    fun _ ↦ ?_, fun _ ↦ ?_, fun t ↦ ?_, Metric.mem_closedBall_self zero_le_one,
    by simp, ?_⟩
  · change (1 / 2 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0
    rw [ex2_subdiff_fst]; simp
  · change (1 / 2 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0
    rw [ex2_subdiff_fst]; simp
  · rw [ex2Constr_subdiff]; rfl
  · have hsum_mu : ∑ t ∈ (Finsupp.single t₀ (1 : ℝ≥0)).support,
        ((Finsupp.single t₀ (1 : ℝ≥0) t : ℝ≥0) : ℝ) • (-(t : ℝ)) = -(1 / 2 : ℝ) := by
      have hsup : (Finsupp.single t₀ (1 : ℝ≥0)).support = {t₀} := by
        ext s; simp
      rw [hsup, Finset.sum_singleton, Finsupp.single_eq_same]
      simp [t₀]
    change (∑ _ : Unit, ((1 / 2 : ℝ) • (1 / 2 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ))) +
      (∑ t ∈ (Finsupp.single t₀ (1 : ℝ≥0)).support,
        ((Finsupp.single t₀ (1 : ℝ≥0) t : ℝ≥0) : ℝ) • (-(t : ℝ))) +
      (∑ i : Unit, ((1 / 2 : ℝ) * (ε i).snd + (1 / 2 : ℝ) * (ε i).fst)) • (0 : ℝ) + 0 = 0
    rw [hsum_mu]; simp; norm_num

/-- Direct verification for `(ex313Obj, ex2Constr)` with `ex313Eps` that
`feasibleSet Set.univ ex2Constr = Set.Ici 0`, `0` satisfies KKT with `lamL = lamU = 1 / 2` and
`μ = single (1 / 2) 1`, and `0` is a type-1 $\mathcal{E}$-quasi Pareto solution on `Ω = ℝ`. -/
theorem ex313_zero_isType1QuasiPareto_and_kkt :
    feasibleSet (Set.univ : Set ℝ) ex2Constr = Set.Ici 0 ∧
      IsKKTMultiplierAt ex313Obj ex2Constr Set.univ ex313Eps 0
        (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (Finsupp.single ⟨1 / 2, by norm_num⟩ 1) ∧
      IsType1QuasiPareto ex313Obj ex2Constr Set.univ ex313Eps 0 := by
  have hfeas : feasibleSet (Set.univ : Set ℝ) ex2Constr = Set.Ici 0 := by
    ext x; simp only [mem_feasibleSet_iff, Set.mem_univ, true_and, Set.mem_Ici, ex2Constr]
    exact ⟨fun h ↦ by have h1 := h ⟨1, by norm_num⟩; norm_num at h1; linarith,
      fun hx t ↦ by nlinarith [t.2.1]⟩
  refine ⟨hfeas, ex313_kkt_on_univ ex313Eps, ?_⟩
  rw [isType1QuasiPareto_def, hfeas]
  refine ⟨Set.mem_Ici.2 le_rfl, ?_⟩
  rintro ⟨x, hx, hle, _, hk⟩
  have hx_nn : 0 ≤ x := Set.mem_Ici.1 hx
  rw [intervalLt_iff, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    fst_intervalSMul_of_nonneg (norm_nonneg _), snd_intervalSMul_of_nonneg (norm_nonneg _)] at hk
  have hf0L : (ex313Obj () 0).fst = 0 := by simp [ex313Obj, ex2FL]
  have hf0U : (ex313Obj () 0).snd = 0 := by simp [ex313Obj, ex2FL]
  have hfxL : (ex313Obj () x).fst = x / 2 := by simp [ex313Obj, ex2FL, hx_nn]
  have hfxU : (ex313Obj () x).snd = x / 2 := by simp [ex313Obj, ex2FL, hx_nn]
  have hepsL : (ex313Eps ()).fst = 2 / 3 := rfl
  have hepsU : (ex313Eps ()).snd = 2 / 3 := rfl
  rw [hf0L, hf0U, hfxL, hfxU, hepsL, hepsU, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hx_nn] at hk
  rcases hk.2.2 with hlt | hlt <;> linarith

/-- Restricting the set constraint to `Ω = Set.Ici 0` (leaving the feasible set `[0, ∞)`
unchanged) makes `(ex313Obj, ex2Constr)` strictly $\mathcal{E}$-pseudo-quasi generalized convex at
`0` for `ε = [2 / 3, 2 / 3]` while remaining not generalized convex on `Set.Ici 0` at `0`. -/
theorem ex313_repaired_Ici :
    IsStrictlyEpsPseudoQuasiGenConvexAt ex313Obj ex2Constr (Set.Ici 0) ex313Eps 0 ∧
      ¬ IsGeneralizedConvexAt ex313Obj ex2Constr (Set.Ici 0) 0 := by
  refine ⟨?_, ?_⟩
  · rw [isStrictlyEpsPseudoQuasiGenConvexAt_def]
    intro x hx _ _ _ _ _ _
    have hx_pos : 0 < x := lt_of_le_of_ne (Set.mem_Ici.1 hx.1) (Ne.symm hx.2)
    have hf0L : (ex313Obj () 0).fst = 0 := by simp [ex313Obj, ex2FL]
    have hf0U : (ex313Obj () 0).snd = 0 := by simp [ex313Obj, ex2FL]
    have hfxL : (ex313Obj () x).fst = x / 2 := by simp [ex313Obj, ex2FL, hx_pos.le]
    have hfxU : (ex313Obj () x).snd = x / 2 := by simp [ex313Obj, ex2FL, hx_pos.le]
    have hepsL : (ex313Eps ()).fst = 2 / 3 := rfl
    have hepsU : (ex313Eps ()).snd = 2 / 3 := rfl
    refine ⟨0, Metric.zero_mem_polarCone _, fun i _ ↦ ?_, fun i _ ↦ ?_,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · cases i; rw [hf0L, hfxL, hepsU, sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos]; linarith
    · cases i; rw [hf0U, hfxU, hepsL, sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos]; linarith
  · rw [isGeneralizedConvexAt_def]
    intro h
    have hz : (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((ex313Obj () z).fst : EReal)) 0 := by
      change (2 / 3 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2FL z : EReal)) 0
      rw [ex2_subdiff_fst]; simp
    have hxStar : ∀ t : Set.Icc (0 : ℝ) 1,
        -(t : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2Constr t z : EReal)) 0 := fun t ↦ by
      rw [ex2Constr_subdiff]; exact Set.mem_singleton _
    obtain ⟨ν, _, hL, _, hg, _⟩ := h 1 (Set.mem_Ici.2 zero_le_one)
      (fun _ ↦ 2 / 3) (fun _ ↦ 2 / 3) (fun t ↦ -(t : ℝ)) (fun _ ↦ hz) (fun _ ↦ hz) hxStar
    have h1 := hL (); have h2 := hg ⟨1, by norm_num⟩
    have hi1 : ⟪(2 / 3 : ℝ), ν⟫_ℝ = (2 / 3) * ν := mul_comm _ _
    have hi2 : ⟪(-1 : ℝ), ν⟫_ℝ = -ν := by simp
    have hf0 : (ex313Obj () 0).fst = 0 := by simp [ex313Obj, ex2FL]
    have hf1 : (ex313Obj () 1).fst = 1 / 2 := by dsimp [ex313Obj, ex2FL]; norm_num
    rw [hi1, hf1, hf0] at h1
    simp only [ex2Constr, mul_one, mul_zero] at h2
    rw [hi2] at h2; linarith

/-- Keeping `Ω = Set.univ` and enlarging `ε` to `ex313EpsRepaired = [3 / 4, 3 / 4]` makes
`(ex313Obj, ex2Constr)` strictly $\mathcal{E}$-pseudo-quasi generalized convex on `Ω = ℝ` at `0`,
so sufficient KKT optimality yields `IsType1QuasiPareto`. -/
theorem ex313_repaired_eps :
    IsStrictlyEpsPseudoQuasiGenConvexAt ex313Obj ex2Constr Set.univ ex313EpsRepaired 0 ∧
      IsType1QuasiPareto ex313Obj ex2Constr Set.univ ex313EpsRepaired 0 := by
  have hconv :
      IsStrictlyEpsPseudoQuasiGenConvexAt ex313Obj ex2Constr Set.univ ex313EpsRepaired 0 := by
    rw [isStrictlyEpsPseudoQuasiGenConvexAt_def]
    intro x hx _ _ _ _ _ _
    have hne : x ≠ 0 := hx.2
    have hf0L : (ex313Obj () 0).fst = 0 := by simp [ex313Obj, ex2FL]
    have hf0U : (ex313Obj () 0).snd = 0 := by simp [ex313Obj, ex2FL]
    have hepsL : (ex313EpsRepaired ()).fst = 3 / 4 := rfl
    have hepsU : (ex313EpsRepaired ()).snd = 3 / 4 := rfl
    have hbound : 0 - 3 / 4 * |x| < ex2FL x := by
      dsimp only [ex2FL]; split_ifs with h0
      · have hx_pos : 0 < x := lt_of_le_of_ne h0 hne.symm
        rw [abs_of_pos hx_pos]; linarith
      · have hx_neg : x < 0 := not_le.1 h0
        rw [abs_of_neg hx_neg]; linarith
    refine ⟨0, Metric.zero_mem_polarCone _, fun i _ ↦ ?_, fun i _ ↦ ?_,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · cases i; rw [hf0L, hepsU, sub_zero, Real.norm_eq_abs]; exact hbound
    · cases i; rw [hf0U, hepsL, sub_zero, Real.norm_eq_abs]; exact hbound
  have hg_lip : ∀ t : Set.Icc (0 : ℝ) 1, IsLocallyLipschitzAt (ex2Constr t) 0 := fun t ↦
    ⟨|(t : ℝ)|, abs_nonneg _, Set.univ, univ_mem, fun y _ z _ ↦ by
      simp only [ex2Constr, Real.norm_eq_abs]
      rw [show -(t : ℝ) * y - -(t : ℝ) * z = -(t : ℝ) * (y - z) by ring, abs_mul, abs_neg]⟩
  refine ⟨hconv, isType1QuasiPareto_of_isKKTMultiplierAt ?_ hg_lip
    (fun _ ↦ by change (0 : ℝ) ≤ 3 / 4; norm_num) (ex313_kkt_on_univ ex313EpsRepaired) hconv⟩
  rw [ex313_zero_isType1QuasiPareto_and_kkt.1]
  exact Set.mem_Ici.2 le_rfl

end Example313

end Papers.arxiv_2201_09000
