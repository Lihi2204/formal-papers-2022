module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.AOSBQP

/-!
# Aggregate Power-Balance Relaxation and AO2 Objective Variations

Aggregate active/reactive power-balance relaxation (Remark 1), Relaxed AO2 preprocessing module,
and the three AO2 objective variations (`Mixed`, `Relaxed I`, `Relaxed II`) with exact local
one-step binary convergence from Section 4.3 and Section 5.2 of Xu Du, Shijie Zhu, Yifei Wang,
Boyu Han, and Xiaohe He, *Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method*
(`arXiv:2211.06135`, `ifacconf.tex`).

## Main declarations

- **Aggregate power-balance relaxation**:
  - `Papers.«arxiv-2211.06135».ACMicrogrid.IsRelaxedPowerBalance`,
    `Papers.«arxiv-2211.06135».relaxed_active_balance_of_isMBNLPFeasible`,
    `Papers.«arxiv-2211.06135».relaxed_reactive_upper_of_isMBNLPFeasible_of_inductive`,
    `Papers.«arxiv-2211.06135».isRelaxedPowerBalance_of_isMBNLPFeasible_of_reactive_le`,
    `Papers.«arxiv-2211.06135».convex_relaxedAO2Set`,
    `Papers.«arxiv-2211.06135».isCompact_relaxedAO2Set`.
- **Relaxed AO2 and Section 5.2 variations (`Mixed`, `Relaxed I`, `Relaxed II`)**:
  - `Papers.«arxiv-2211.06135».ACMicrogrid.relaxedQuadObj`,
    `Papers.«arxiv-2211.06135».relaxedQuadObj_eq_mbnlpObj_of_isBinaryVec`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsRelaxedAO2Opt`,
    `Papers.«arxiv-2211.06135».exists_isRelaxedAO2Opt_of_nonempty`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsMixedAO2Opt`,
    `Papers.«arxiv-2211.06135».exists_isMixedAO2Opt_of_nonempty`,
    `Papers.«arxiv-2211.06135».eq_binary_of_isMixedAO2Opt_large_penalty`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.relaxedIObj`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsRelaxedIOpt`,
    `Papers.«arxiv-2211.06135».exists_isRelaxedIOpt_of_nonempty`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.relaxedIIObj`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsRelaxedIIOpt`,
    `Papers.«arxiv-2211.06135».exists_isRelaxedIIOpt_of_nonempty`,
    `Papers.«arxiv-2211.06135».eq_binary_of_isRelaxedIIOpt_large_penalty`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 4.3 (`\label{remark 1}`, `\label{eq: relaxed constraints}`, `\label{eq: preprocess}`,
  lines 641–657): aggregate power-balance relaxation (`ACMicrogrid.IsRelaxedPowerBalance`,
  `relaxed_active_balance_of_isMBNLPFeasible`,
  `relaxed_reactive_upper_of_isMBNLPFeasible_of_inductive`, `convex_relaxedAO2Set`,
  `isCompact_relaxedAO2Set`) and Relaxed AO2 (`ACMicrogrid.relaxedQuadObj`,
  `ACMicrogrid.IsRelaxedAO2Opt`, `exists_isRelaxedAO2Opt_of_nonempty`).
- Section 5.2 (lines 691–705): Mixed AO2 (`IsMixedAO2Opt`,
  `eq_binary_of_isMixedAO2Opt_large_penalty`), Relaxed I (`relaxedIObj`, `IsRelaxedIOpt`), and
  Relaxed II (`relaxedIIObj`, `IsRelaxedIIOpt`, `eq_binary_of_isRelaxedIIOpt_large_penalty`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity UnitCommitment

/-! ### 1. Aggregate Power-Balance Relaxation -/

section RelaxedAO2

variable {V : Type*}

/-- Aggregate active and reactive power-balance relaxation:
1. $\sum_{k \in \mathcal{G}} p_k^g - \sum_{k \in \mathcal{D}} y_k p_k^d \ge 0$,
2. $\sum_{k \in \mathcal{G}} \overline{q_k^g} - \sum_{k \in \mathcal{D}} y_k q_k^d \ge 0$,
3. $\sum_{k \in \mathcal{D}} y_k q_k^d - \sum_{k \in \mathcal{G}} \underline{q_k^g} \ge 0$. -/
def ACMicrogrid.IsRelaxedPowerBalance (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  (0 ≤ (∑ k : mg.net.genBuses, u.pGen k) - ∑ k : mg.net.demBuses, y k * mg.pDem k) ∧
    (0 ≤ (∑ k : mg.net.genBuses, mg.uHi.qGen k) - ∑ k : mg.net.demBuses, y k * mg.qDem k) ∧
    (0 ≤ (∑ k : mg.net.demBuses, y k * mg.qDem k) - ∑ k : mg.net.genBuses, mg.uLo.qGen k)

lemma isRelaxedPowerBalance_def (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsRelaxedPowerBalance u y =
      ((0 ≤ (∑ k : mg.net.genBuses, u.pGen k) - ∑ k : mg.net.demBuses, y k * mg.pDem k) ∧
        (0 ≤ (∑ k : mg.net.genBuses, mg.uHi.qGen k) - ∑ k : mg.net.demBuses, y k * mg.qDem k) ∧
        (0 ≤ (∑ k : mg.net.demBuses, y k * mg.qDem k) - ∑ k : mg.net.genBuses, mg.uLo.qGen k)) :=
  rfl

@[simp, grind =]
lemma isRelaxedPowerBalance_iff (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsRelaxedPowerBalance u y ↔
      (0 ≤ (∑ k : mg.net.genBuses, u.pGen k) - ∑ k : mg.net.demBuses, y k * mg.pDem k) ∧
        (0 ≤ (∑ k : mg.net.genBuses, mg.uHi.qGen k) - ∑ k : mg.net.demBuses, y k * mg.qDem k) ∧
        (0 ≤ (∑ k : mg.net.demBuses, y k * mg.qDem k) - ∑ k : mg.net.genBuses, mg.uLo.qGen k) :=
  Iff.rfl

private lemma binary_sq_eq_self {D : Type*} {y : D → ℝ}
    (hbin : UnitCommitment.IsBinaryVec y) (k : D) : y k ^ 2 = y k := by
  rcases (UnitCommitment.isBinaryVec_iff y).mp hbin k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- First aggregate inequality: every MBNLP-feasible solution in a symmetric network with
nonnegative conductances satisfies
$\sum_{k \in \mathcal{G}} p_k^g - \sum_{k \in \mathcal{D}} y_k p_k^d \ge 0$. -/
theorem relaxed_active_balance_of_isMBNLPFeasible [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSymm : mg.net.IsSymmetricNetwork)
    (hCond : ∀ k l, 0 ≤ mg.net.cond k l)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {y : mg.net.demBuses → ℝ}
    (hfeas : mg.IsMBNLPFeasible x u y) :
    0 ≤ (∑ k : mg.net.genBuses, u.pGen k) - ∑ k : mg.net.demBuses, y k * mg.pDem k := by
  have hloss : 0 ≤ ∑ k : V, mg.net.nodalActiveFlow x k :=
    sum_nodalActiveFlow_nonneg hSymm hCond x
  have hbal : ∑ k : V, mg.net.nodalActiveFlow x k = ∑ k : V, mg.netActiveSupply u y k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (hfeas.1 k) 0
    simpa using hk
  rw [hbal, sum_netActiveSupply_eq] at hloss
  have hsq : ∑ k : mg.net.demBuses, y k ^ 2 * mg.pDem k =
      ∑ k : mg.net.demBuses, y k * mg.pDem k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [binary_sq_eq_self hfeas.2.2.2 k]
  linarith

/-- Second aggregate inequality: every MBNLP-feasible solution in a symmetric inductive network
(`∀ k l, mg.net.susc k l ≤ 0`) satisfies
$\sum_{k \in \mathcal{G}} \overline{q_k^g} - \sum_{k \in \mathcal{D}} y_k q_k^d \ge 0$. -/
theorem relaxed_reactive_upper_of_isMBNLPFeasible_of_inductive [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSymm : mg.net.IsSymmetricNetwork)
    (hSusc : ∀ k l, mg.net.susc k l ≤ 0)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {y : mg.net.demBuses → ℝ}
    (hfeas : mg.IsMBNLPFeasible x u y) :
    0 ≤ (∑ k : mg.net.genBuses, mg.uHi.qGen k) - ∑ k : mg.net.demBuses, y k * mg.qDem k := by
  have hloss : 0 ≤ ∑ k : V, mg.net.nodalReactiveFlow x k :=
    sum_nodalReactiveFlow_nonneg_of_inductive hSymm hSusc x
  have hbal : ∑ k : V, mg.net.nodalReactiveFlow x k = ∑ k : V, mg.netReactiveSupply u y k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (hfeas.1 k) 1
    simpa using hk
  rw [hbal, sum_netReactiveSupply_eq] at hloss
  have hsq : ∑ k : mg.net.demBuses, y k ^ 2 * mg.qDem k =
      ∑ k : mg.net.demBuses, y k * mg.qDem k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [binary_sq_eq_self hfeas.2.2.2 k]
  have hq_le : ∑ k : mg.net.genBuses, u.qGen k ≤ ∑ k : mg.net.genBuses, mg.uHi.qGen k :=
    Finset.sum_le_sum fun k _ ↦ hfeas.2.2.1.2.2 k
  linarith

/-- Full aggregate power-balance relaxation (`IsRelaxedPowerBalance u y`) holds at any
MBNLP-feasible point in a symmetric inductive network with nonnegative conductances whenever
total switched reactive demand is at least total reactive generation. -/
theorem isRelaxedPowerBalance_of_isMBNLPFeasible_of_reactive_le [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSymm : mg.net.IsSymmetricNetwork)
    (hCond : ∀ k l, 0 ≤ mg.net.cond k l) (hSusc : ∀ k l, mg.net.susc k l ≤ 0)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {y : mg.net.demBuses → ℝ}
    (hfeas : mg.IsMBNLPFeasible x u y)
    (hq : ∑ k : mg.net.genBuses, u.qGen k ≤ ∑ k : mg.net.demBuses, y k ^ 2 * mg.qDem k) :
    mg.IsRelaxedPowerBalance u y := by
  refine ⟨relaxed_active_balance_of_isMBNLPFeasible hSymm hCond hfeas,
    relaxed_reactive_upper_of_isMBNLPFeasible_of_inductive hSymm hSusc hfeas, ?_⟩
  have hsq : ∑ k : mg.net.demBuses, y k ^ 2 * mg.qDem k =
      ∑ k : mg.net.demBuses, y k * mg.qDem k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [binary_sq_eq_self hfeas.2.2.2 k]
  have hq_ge : ∑ k : mg.net.genBuses, mg.uLo.qGen k ≤ ∑ k : mg.net.genBuses, u.qGen k :=
    Finset.sum_le_sum fun k _ ↦ hfeas.2.2.1.1.2 k
  linarith

/-- The relaxed unit-box feasible set $\{y \in [0, 1]^{\mathcal{D}} \mid
\mathrm{IsRelaxedPowerBalance}\; u\; y\}$ is convex. -/
theorem convex_relaxedAO2Set (mg : ACMicrogrid V) (u : GenInput mg.net.genBuses) :
    Convex ℝ {y : mg.net.demBuses → ℝ |
      mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y} := by
  intro y₁ hy₁ y₂ hy₂ a c ha hc hac
  obtain ⟨h1_rel, h1_box⟩ := hy₁
  obtain ⟨h2_rel, h2_box⟩ := hy₂
  refine ⟨?_, convex_isUnitBoxVec h1_box h2_box ha hc hac⟩
  rw [isRelaxedPowerBalance_iff] at h1_rel h2_rel ⊢
  have hlin (w : mg.net.demBuses → ℝ) :
      ∑ k : mg.net.demBuses, (a • y₁ + c • y₂) k * w k =
        a * (∑ k : mg.net.demBuses, y₁ k * w k) +
          c * (∑ k : mg.net.demBuses, y₂ k * w k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hconst (S : ℝ) : S = a * S + c * S := by
    have hc_eq : c = 1 - a := by linarith
    subst hc_eq; ring
  obtain ⟨h1a, h1b, h1c⟩ := h1_rel
  obtain ⟨h2a, h2b, h2c⟩ := h2_rel
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin mg.pDem, hconst (∑ k : mg.net.genBuses, u.pGen k)]
    nlinarith
  · rw [hlin mg.qDem, hconst (∑ k : mg.net.genBuses, mg.uHi.qGen k)]
    nlinarith
  · rw [hlin mg.qDem, hconst (∑ k : mg.net.genBuses, mg.uLo.qGen k)]
    nlinarith

/-- The relaxed unit-box feasible set $\{y \in [0, 1]^{\mathcal{D}} \mid
\mathrm{IsRelaxedPowerBalance}\; u\; y\}$ is compact in `mg.net.demBuses → ℝ`. -/
theorem isCompact_relaxedAO2Set (mg : ACMicrogrid V) (u : GenInput mg.net.genBuses) :
    IsCompact {y : mg.net.demBuses → ℝ |
      mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y} := by
  let fp : (mg.net.demBuses → ℝ) → ℝ :=
    fun y ↦ (∑ k : mg.net.demBuses, y k * mg.pDem k) - ∑ k : mg.net.genBuses, u.pGen k
  let fqHi : (mg.net.demBuses → ℝ) → ℝ :=
    fun y ↦ (∑ k : mg.net.demBuses, y k * mg.qDem k) - ∑ k : mg.net.genBuses, mg.uHi.qGen k
  let fqLo : (mg.net.demBuses → ℝ) → ℝ :=
    fun y ↦ (∑ k : mg.net.genBuses, mg.uLo.qGen k) - ∑ k : mg.net.demBuses, y k * mg.qDem k
  have hcont (w : mg.net.demBuses → ℝ) :
      Continuous fun y : mg.net.demBuses → ℝ ↦ ∑ k : mg.net.demBuses, y k * w k :=
    continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul continuous_const
  have hsub : {y : mg.net.demBuses → ℝ |
      mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y} =
      (Set.univ.pi fun _ : mg.net.demBuses ↦ Set.Icc (0 : ℝ) 1) ∩
        ((fp ⁻¹' Iic 0) ∩ ((fqHi ⁻¹' Iic 0) ∩ (fqLo ⁻¹' Iic 0))) := by
    ext y
    simp only [fp, fqHi, fqLo, mem_ofPred_eq, mem_inter_iff, mem_pi, mem_univ, mem_Icc,
      true_implies, isUnitBoxVec_iff, isRelaxedPowerBalance_iff,
      mem_preimage, mem_Iic]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hbox⟩
      exact ⟨hbox, by linarith, by linarith, by linarith⟩
    · rintro ⟨hbox, h0, h1, h2⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩, hbox⟩
  rw [hsub]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    ((isClosed_Iic.preimage ((hcont mg.pDem).sub continuous_const)).inter
      ((isClosed_Iic.preimage ((hcont mg.qDem).sub continuous_const)).inter
        (isClosed_Iic.preimage (continuous_const.sub (hcont mg.qDem)))))

/-! ### 2. Relaxed AO2 and Section 5.2 Variations (`Mixed`, `Relaxed I`, `Relaxed II`) -/

/-- Quadratic demand objective $\sum_{k \in \mathcal{D}} y_k^2 r_k p_k^d$ used in Relaxed AO2,
Relaxed I, and Relaxed II. -/
def ACMicrogrid.relaxedQuadObj (mg : ACMicrogrid V) (y : mg.net.demBuses → ℝ) : ℝ :=
  ∑ k : mg.net.demBuses, y k ^ 2 * mg.rank k * mg.pDem k

lemma relaxedQuadObj_def (mg : ACMicrogrid V) (y : mg.net.demBuses → ℝ) :
    mg.relaxedQuadObj y = ∑ k : mg.net.demBuses, y k ^ 2 * mg.rank k * mg.pDem k := rfl

/-- On binary vectors $y \in \{0, 1\}^{\mathcal{D}}$, `mg.relaxedQuadObj y` coincides with
`mg.mbnlpObj y`. -/
theorem relaxedQuadObj_eq_mbnlpObj_of_isBinaryVec (mg : ACMicrogrid V)
    {y : mg.net.demBuses → ℝ} (hbin : UnitCommitment.IsBinaryVec y) :
    mg.relaxedQuadObj y = mg.mbnlpObj y := by
  rw [relaxedQuadObj_def, mbnlpObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binary_sq_eq_self hbin k]

/-- Global optimality predicate for the **Relaxed AO2** preprocessing module: maximize
$\sum_{k \in \mathcal{D}} y_k^2 r_k p_k^d$ subject to the aggregate power-balance relaxation and
$y \in \{0, 1\}^{\mathcal{D}}$. -/
def ACMicrogrid.IsRelaxedAO2Opt (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  (mg.IsRelaxedPowerBalance u y ∧ UnitCommitment.IsBinaryVec y) ∧
    ∀ y', (mg.IsRelaxedPowerBalance u y' ∧ UnitCommitment.IsBinaryVec y') →
      mg.relaxedQuadObj y' ≤ mg.relaxedQuadObj y

/-- Every nonempty binary relaxed-AO2 feasible set admits a global maximizer. -/
theorem exists_isRelaxedAO2Opt_of_nonempty (mg : ACMicrogrid V) (u : GenInput mg.net.genBuses)
    (hfeas : ∃ y₀, mg.IsRelaxedPowerBalance u y₀ ∧ UnitCommitment.IsBinaryVec y₀) :
    ∃ y, mg.IsRelaxedAO2Opt u y := by
  let S : Set (mg.net.demBuses → ℝ) :=
    {y | mg.IsRelaxedPowerBalance u y ∧ UnitCommitment.IsBinaryVec y}
  have hfin : S.Finite :=
    (UnitCommitment.finite_isBinaryVec (m := mg.net.demBuses) (R := ℝ)).subset fun _ hy ↦ hy.2
  obtain ⟨y₀, hy₀⟩ := hfeas
  obtain ⟨y, hy, hmax⟩ := hfin.toFinset.exists_max_image mg.relaxedQuadObj
    ⟨y₀, hfin.mem_toFinset.mpr hy₀⟩
  exact ⟨y, hfin.mem_toFinset.mp hy, fun y' hy' ↦ hmax y' (hfin.mem_toFinset.mpr hy')⟩

private def relaxedAffMat (mg : ACMicrogrid V) : Matrix (Fin 3) mg.net.demBuses ℝ :=
  Matrix.of fun i k ↦
    match i.1 with
    | 0 => -mg.pDem k
    | 1 => -mg.qDem k
    | _ => mg.qDem k

private def relaxedAffRhs (mg : ACMicrogrid V) (u : GenInput mg.net.genBuses) : Fin 3 → ℝ :=
  fun i ↦
    match i.1 with
    | 0 => ∑ k : mg.net.genBuses, u.pGen k
    | 1 => ∑ k : mg.net.genBuses, mg.uHi.qGen k
    | _ => -(∑ k : mg.net.genBuses, mg.uLo.qGen k)

private lemma relaxed_iff_isBQPFeasible_zero (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    (mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y) ↔
      IsBQPFeasible (relaxedAffMat mg) (relaxedAffRhs mg u) 0 y := by
  rw [isRelaxedPowerBalance_iff, isBQPFeasible_iff]
  refine and_congr_left fun _ ↦ ?_
  have hcomm (w : mg.net.demBuses → ℝ) :
      ∑ k : mg.net.demBuses, w k * y k = ∑ k : mg.net.demBuses, y k * w k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · change (∑ k, u.pGen k) + ∑ k, (-mg.pDem k) * (y k - 0) ≥ 0
      simp only [sub_zero, neg_mul, Finset.sum_neg_distrib, hcomm]
      linarith
    · change (∑ k, mg.uHi.qGen k) + ∑ k, (-mg.qDem k) * (y k - 0) ≥ 0
      simp only [sub_zero, neg_mul, Finset.sum_neg_distrib, hcomm]
      linarith
    · change -(∑ k, mg.uLo.qGen k) + ∑ k, mg.qDem k * (y k - 0) ≥ 0
      simp only [sub_zero, hcomm]
      linarith
  · intro haff
    have h0 : 0 ≤ (∑ k, u.pGen k) + ∑ k, (-mg.pDem k) * (y k - 0) := haff 0
    have h1 : 0 ≤ (∑ k, mg.uHi.qGen k) + ∑ k, (-mg.qDem k) * (y k - 0) := haff 1
    have h2 : 0 ≤ -(∑ k, mg.uLo.qGen k) + ∑ k, mg.qDem k * (y k - 0) := haff 2
    simp only [sub_zero, neg_mul, Finset.sum_neg_distrib, hcomm] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Global optimality predicate for **Variation (a) — Mixed AO2**: maximize the BQP subproblem
objective `bqpSubproblemObj Q g yHat ρ y` subject to the aggregate power-balance relaxation and
$y \in [0, 1]^{\mathcal{D}}$. -/
def ACMicrogrid.IsMixedAO2Opt (mg : ACMicrogrid V)
    (Q : Matrix mg.net.demBuses mg.net.demBuses ℝ) (g yHat : mg.net.demBuses → ℝ) (ρ : ℝ)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  (mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y) ∧
    ∀ y', (mg.IsRelaxedPowerBalance u y' ∧ IsUnitBoxVec y') →
      bqpSubproblemObj Q g yHat ρ y' ≤ bqpSubproblemObj Q g yHat ρ y

/-- Every nonempty Mixed-AO2 feasible set admits a global maximizer. -/
theorem exists_isMixedAO2Opt_of_nonempty (mg : ACMicrogrid V)
    (Q : Matrix mg.net.demBuses mg.net.demBuses ℝ) (g yHat : mg.net.demBuses → ℝ) (ρ : ℝ)
    (u : GenInput mg.net.genBuses)
    (hfeas : ∃ y₀, mg.IsRelaxedPowerBalance u y₀ ∧ IsUnitBoxVec y₀) :
    ∃ y, mg.IsMixedAO2Opt Q g yHat ρ u y := by
  obtain ⟨y₀, hy₀⟩ := hfeas
  obtain ⟨y, hy, hmax⟩ := exists_isBQPSubproblemOpt Q g yHat ρ
    (relaxedAffMat mg) (relaxedAffRhs mg u) 0
    ⟨y₀, (relaxed_iff_isBQPFeasible_zero mg u y₀).mp hy₀⟩
  exact ⟨y, (relaxed_iff_isBQPFeasible_zero mg u y).mpr hy,
    fun y' hy' ↦ hmax y' ((relaxed_iff_isBQPFeasible_zero mg u y').mp hy')⟩

/-- **Exact Local 1-Step Binary Convergence for Mixed AO2**: under `(-Q).PosSemidef`, if
`yTilde` lies in the open $\ell_\infty$-basin $\|\tilde{y} - y^*\|_\infty \le \delta <
\frac{1}{2}$ of a binary point `yStar` satisfying the aggregate power-balance relaxation, and
$|g_k + (Q(y^* - \tilde{y}))_k| < \rho (1 - 2\delta)$ for all `k`, then every Mixed-AO2 global
maximizer `y` equals `yStar` with $\phi(y) = 0$. -/
theorem eq_binary_of_isMixedAO2Opt_large_penalty (mg : ACMicrogrid V)
    {Q : Matrix mg.net.demBuses mg.net.demBuses ℝ} (hQ : (-Q).PosSemidef)
    {g yTilde yStar : mg.net.demBuses → ℝ} {ρ δ : ℝ} {u : GenInput mg.net.genBuses}
    (hyStar_bin : UnitCommitment.IsBinaryVec yStar)
    (hyStar_rel : mg.IsRelaxedPowerBalance u yStar)
    (hbasin : ∀ k, |yTilde k - yStar k| ≤ δ) (hδ : δ < 1 / 2)
    (hρ : ∀ k, |g k + (Q *ᵥ (yStar - yTilde)) k| < ρ * (1 - 2 * δ))
    {y : mg.net.demBuses → ℝ} (hopt : mg.IsMixedAO2Opt Q g yTilde ρ u y) :
    y = yStar ∧ complPenalty y = 0 := by
  let A := relaxedAffMat mg
  let b := relaxedAffRhs mg u
  have hb_shift (z : mg.net.demBuses → ℝ) :
      IsBQPFeasible A b 0 z ↔ IsBQPFeasible A (b + A *ᵥ yTilde) yTilde z := by
    rw [isBQPFeasible_iff, isBQPFeasible_iff]
    refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
    have hvec : (b + A *ᵥ yTilde) i + (A *ᵥ (z - yTilde)) i = b i + (A *ᵥ (z - 0)) i := by
      simp only [sub_zero, mulVec_sub, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hvec]
  have hyStar_feas : IsBQPFeasible A (b + A *ᵥ yTilde) yTilde yStar :=
    (hb_shift yStar).mp
      ((relaxed_iff_isBQPFeasible_zero mg u yStar).mp
        ⟨hyStar_rel, isUnitBoxVec_of_isBinaryVec hyStar_bin⟩)
  have hsub_opt : IsBQPSubproblemOpt Q g yTilde ρ A (b + A *ᵥ yTilde) yTilde y :=
    ⟨(hb_shift y).mp ((relaxed_iff_isBQPFeasible_zero mg u y).mp hopt.1),
      fun y' hy' ↦ hopt.2 y' ((relaxed_iff_isBQPFeasible_zero mg u y').mpr ((hb_shift y').mpr hy'))⟩
  obtain ⟨hy_eq, -, hpen⟩ := eq_binary_of_isBQPSubproblemOpt_large_penalty hQ hyStar_bin
    hyStar_feas hbasin hδ hρ hsub_opt
  rw [one_smul, add_sub_cancel] at hpen
  exact ⟨hy_eq, hpen⟩

/-- Objective of **Variation (b) — Relaxed I**:
$\sum_{k \in \mathcal{D}} y_k^2 r_k p_k^d - \rho \phi(y)$. -/
def ACMicrogrid.relaxedIObj (mg : ACMicrogrid V) (ρ : ℝ) (y : mg.net.demBuses → ℝ) : ℝ :=
  mg.relaxedQuadObj y - ρ * complPenalty y

lemma relaxedIObj_def (mg : ACMicrogrid V) (ρ : ℝ) (y : mg.net.demBuses → ℝ) :
    mg.relaxedIObj ρ y = mg.relaxedQuadObj y - ρ * complPenalty y := rfl

/-- Global optimality predicate for **Variation (b) — Relaxed I**. -/
def ACMicrogrid.IsRelaxedIOpt (mg : ACMicrogrid V) (ρ : ℝ)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  (mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y) ∧
    ∀ y', (mg.IsRelaxedPowerBalance u y' ∧ IsUnitBoxVec y') →
      mg.relaxedIObj ρ y' ≤ mg.relaxedIObj ρ y

/-- Every nonempty Relaxed-I feasible set admits a global maximizer. -/
theorem exists_isRelaxedIOpt_of_nonempty (mg : ACMicrogrid V) (ρ : ℝ)
    (u : GenInput mg.net.genBuses)
    (hfeas : ∃ y₀, mg.IsRelaxedPowerBalance u y₀ ∧ IsUnitBoxVec y₀) :
    ∃ y, mg.IsRelaxedIOpt ρ u y := by
  have hcont : Continuous (mg.relaxedIObj ρ) := by
    have hfn : mg.relaxedIObj ρ = fun y ↦
        (∑ k : mg.net.demBuses, y k ^ 2 * mg.rank k * mg.pDem k) -
          ρ * ∑ k : mg.net.demBuses, y k * (1 - y k) :=
      funext fun y ↦ by
        simp only [relaxedIObj_def, relaxedQuadObj_def, complPenalty_def, dotProduct,
          Pi.sub_apply, Pi.one_apply]
    rw [hfn]
    refine (continuous_finsetSum _ fun k _ ↦
      (((continuous_apply k).pow 2).mul continuous_const).mul continuous_const).sub ?_
    exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (continuous_apply k).mul (continuous_const.sub (continuous_apply k)))
  obtain ⟨y, hy, hmax⟩ := (isCompact_relaxedAO2Set mg u).exists_isMaxOn hfeas hcont.continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmax hy'⟩

/-- Objective of **Variation (c) — Relaxed II**:
$\sum_{k \in \mathcal{D}} y_k^2 r_k p_k^d - \rho \nabla\phi(\tilde{y})^\top y$. -/
def ACMicrogrid.relaxedIIObj (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) (ρ : ℝ)
    (y : mg.net.demBuses → ℝ) : ℝ :=
  mg.relaxedQuadObj y - ρ * (complPenaltyGrad yTilde ⬝ᵥ y)

lemma relaxedIIObj_def (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) (ρ : ℝ)
    (y : mg.net.demBuses → ℝ) :
    mg.relaxedIIObj yTilde ρ y = mg.relaxedQuadObj y - ρ * (complPenaltyGrad yTilde ⬝ᵥ y) := rfl

/-- Global optimality predicate for **Variation (c) — Relaxed II**. -/
def ACMicrogrid.IsRelaxedIIOpt (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) (ρ : ℝ)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  (mg.IsRelaxedPowerBalance u y ∧ IsUnitBoxVec y) ∧
    ∀ y', (mg.IsRelaxedPowerBalance u y' ∧ IsUnitBoxVec y') →
      mg.relaxedIIObj yTilde ρ y' ≤ mg.relaxedIIObj yTilde ρ y

/-- Every nonempty Relaxed-II feasible set admits a global maximizer. -/
theorem exists_isRelaxedIIOpt_of_nonempty (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ)
    (ρ : ℝ) (u : GenInput mg.net.genBuses)
    (hfeas : ∃ y₀, mg.IsRelaxedPowerBalance u y₀ ∧ IsUnitBoxVec y₀) :
    ∃ y, mg.IsRelaxedIIOpt yTilde ρ u y := by
  have hcont : Continuous (mg.relaxedIIObj yTilde ρ) := by
    have hfn : mg.relaxedIIObj yTilde ρ = fun y ↦
        (∑ k : mg.net.demBuses, y k ^ 2 * mg.rank k * mg.pDem k) -
          ρ * ∑ k : mg.net.demBuses, complPenaltyGrad yTilde k * y k :=
      funext fun y ↦ by rw [relaxedIIObj_def, relaxedQuadObj_def]; rfl
    rw [hfn]
    refine (continuous_finsetSum _ fun k _ ↦
      (((continuous_apply k).pow 2).mul continuous_const).mul continuous_const).sub ?_
    exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (continuous_apply k))
  obtain ⟨y, hy, hmax⟩ := (isCompact_relaxedAO2Set mg u).exists_isMaxOn hfeas hcont.continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmax hy'⟩

/-- **Exact Local 1-Step Binary Convergence for Relaxed II**: if `yStar` is a binary point
satisfying the aggregate power-balance relaxation, `yTilde` lies in the open $\ell_\infty$-basin
$\|\tilde{y} - y^*\|_\infty \le \delta < \frac{1}{2}$, and
$2 |r_k p_k^d| < \rho (1 - 2\delta)$ for all $k \in \mathcal{D}$, then every global maximizer
`y` of Relaxed II equals `yStar` with $\phi(y) = 0$. -/
theorem eq_binary_of_isRelaxedIIOpt_large_penalty (mg : ACMicrogrid V)
    {yTilde yStar : mg.net.demBuses → ℝ} {ρ δ : ℝ} {u : GenInput mg.net.genBuses}
    (hyStar_bin : UnitCommitment.IsBinaryVec yStar)
    (hyStar_rel : mg.IsRelaxedPowerBalance u yStar)
    (hbasin : ∀ k, |yTilde k - yStar k| ≤ δ) (hδ : δ < 1 / 2)
    (hρ : ∀ k, 2 * |mg.rank k * mg.pDem k| < ρ * (1 - 2 * δ))
    {y : mg.net.demBuses → ℝ} (hopt : mg.IsRelaxedIIOpt yTilde ρ u y) :
    y = yStar ∧ complPenalty y = 0 := by
  have hy_eq : y = yStar := by
    by_contra hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hgap_pos : 0 < 1 - 2 * δ := by linarith
    have hρ_pos : 0 < ρ := by
      have hk₀_lt := lt_of_le_of_lt (mul_nonneg (by norm_num) (abs_nonneg _)) (hρ k₀)
      nlinarith
    have hge0 : 0 ≤ mg.relaxedIIObj yTilde ρ y - mg.relaxedIIObj yTilde ρ yStar :=
      sub_nonneg.mpr (hopt.2 yStar ⟨hyStar_rel, isUnitBoxVec_of_isBinaryVec hyStar_bin⟩)
    have hdiff : mg.relaxedIIObj yTilde ρ y - mg.relaxedIIObj yTilde ρ yStar =
        (∑ k : mg.net.demBuses, (mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2)) -
          ρ * (complPenaltyGrad yTilde ⬝ᵥ (y - yStar)) := by
      rw [relaxedIIObj_def, relaxedIIObj_def, relaxedQuadObj_def, relaxedQuadObj_def,
        dotProduct_sub]
      have hsum : (∑ k : mg.net.demBuses, y k ^ 2 * mg.rank k * mg.pDem k) -
          (∑ k : mg.net.demBuses, yStar k ^ 2 * mg.rank k * mg.pDem k) =
          ∑ k : mg.net.demBuses, (mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [hdiff] at hge0
    have hsep := mul_le_mul_of_nonneg_left
      (complPenaltyGrad_dotProduct_sub_ge hyStar_bin hopt.1.2 hbasin) hρ_pos.le
    have hquad_lt :
        (∑ k : mg.net.demBuses, (mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2)) <
          ρ * ((1 - 2 * δ) * ∑ k : mg.net.demBuses, |y k - yStar k|) := by
      have hrhs : ρ * ((1 - 2 * δ) * ∑ k : mg.net.demBuses, |y k - yStar k|) =
          ∑ k : mg.net.demBuses, (ρ * (1 - 2 * δ)) * |y k - yStar k| := by
        rw [← mul_assoc, Finset.mul_sum]
      rw [hrhs]
      have hterm_le (k : mg.net.demBuses) :
          (mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2) ≤
            (2 * |mg.rank k * mg.pDem k|) * |y k - yStar k| := by
        obtain ⟨hy0, hy1⟩ := (isUnitBoxVec_iff y).mp hopt.1.2 k
        obtain ⟨hs0, hs1⟩ := (isUnitBoxVec_iff yStar).mp (isUnitBoxVec_of_isBinaryVec hyStar_bin) k
        have hsum_abs : |y k + yStar k| ≤ 2 := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hfac : y k ^ 2 - yStar k ^ 2 = (y k + yStar k) * (y k - yStar k) := by ring
        have habs : |(mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2)| =
            |mg.rank k * mg.pDem k| * |y k + yStar k| * |y k - yStar k| := by
          rw [hfac, abs_mul (mg.rank k * mg.pDem k), abs_mul (y k + yStar k), mul_assoc]
        calc (mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2)
            ≤ |(mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2)| := le_abs_self _
          _ = |mg.rank k * mg.pDem k| * |y k + yStar k| * |y k - yStar k| := habs
          _ ≤ |mg.rank k * mg.pDem k| * 2 * |y k - yStar k| := by gcongr
          _ = (2 * |mg.rank k * mg.pDem k|) * |y k - yStar k| := by ring
      calc (∑ k : mg.net.demBuses, (mg.rank k * mg.pDem k) * (y k ^ 2 - yStar k ^ 2))
          ≤ ∑ k : mg.net.demBuses, (2 * |mg.rank k * mg.pDem k|) * |y k - yStar k| :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ < ∑ k : mg.net.demBuses, (ρ * (1 - 2 * δ)) * |y k - yStar k| :=
            Finset.sum_lt_sum
              (fun k _ ↦ mul_le_mul_of_nonneg_right (hρ k).le (abs_nonneg _))
              ⟨k₀, Finset.mem_univ k₀,
                mul_lt_mul_of_pos_right (hρ k₀) (abs_pos.mpr (sub_ne_zero.mpr hk₀))⟩
    linarith
  have hpen0 : complPenalty yStar = 0 :=
    (complPenalty_eq_zero_iff_isBinaryVec (isUnitBoxVec_of_isBinaryVec hyStar_bin)).mpr hyStar_bin
  exact ⟨hy_eq, hy_eq ▸ hpen0⟩

end RelaxedAO2

end Papers.arxiv_2211_06135
