module

/-
Source paper attribution (adapted work):
Title: On the Stability of Krasnosel'skii-Mann Iterations
Authors: Hui Ouyang
Source: arXiv:2203.04527v2 (manuscript date 2022-03-25), https://arxiv.org/abs/2203.04527v2
Copyright: Copyright (c) 2022 Hui Ouyang (retained by the author under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties of any kind (Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied.
-/

public import Papers.arxiv_2203_04527.Auxiliary
public import Papers.arxiv_2203_04527.KrasnoselskiiMann

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexamples and Sharp Repairs for Source Statement Discrepancies

Genuine Hilbert-space counterexamples and corresponding repaired theorems for the two source
discrepancies in Hui Ouyang, *On the Stability of Krasnosel'skiĭ–Mann Iterations*
(`arXiv:2203.04527v2`, manuscript date March 25, 2022):

1. **Proposition 2.18(ii)(a) & Theorem 4.9(ii)(b)(i)** (`\label{proposition:TFMetricSubreg}`,
   `\label{theorem:KMI}`): on `H = ℝ` with `T_k = Metric.nearestPointProj (Set.Icc (-1) 1)`
   (`(1 / 2)`-averaged, `Fix T_k = [-1, 1]`), `xBar = 0`, `δ_k = 1 / 2`, `α_k = 1 / 2`,
   `lam_k = 1`, and `γ_k = 1 / (k + 1)` (resp. `κ = 1 / 2`), the neighborhood `B[0; 1/2]` is
   contained in `Fix T_k`, so the metric subregularity inequality holds vacuously with arbitrarily
   small constants. Consequently, the radicand `1 - lam * (1 - lam * α) / (α * κ ^ 2)` can be
   negative (`-3 < 0`), `γ = limsup γ_k` can vanish, and the strict rate inequality fails.
2. **Theorem 4.11, second sentence** (`\label{proposition:KMI}`): on
   `H = EuclideanSpace ℝ (Fin 2)` with the closed affine line `C = {p | p 1 = 0}`,
   `T_k = Metric.nearestPointProj C`, `lam_k = 1`, `x_0 = 0`, and `e_0 = (1, 0)`, `η_0 = 1`,
   `e_{k+1} = 0`, all hypotheses hold, yet `x_k → (1, 0) ≠ (0, 0) = Metric.nearestPointProj C x_0`;
   instead the limit matches the repaired formula
   `Metric.nearestPointProj C x_0 + ∑' k, η_k • P_V e_k`.

## Main declarations

- `Papers.arxiv_2203_04527.counterexample_proposition_TFMetricSubreg_radicand_neg`: explicit witness
  on `ℝ` satisfying all stated hypotheses of Proposition 2.18(ii) whose radicand is strictly
  negative.
- `Papers.arxiv_2203_04527.counterexample_theorem_KMI_rate_bound`: explicit witness on `ℝ`
  satisfying all stated hypotheses of Theorem 4.9(ii)(b) whose radicand is strictly negative for
  `k ≥ 1`, whose limiting constant `γ` vanishes, and where the strict bound `(1 - ...) ^ (1/2) <
  1 / (1 + ...) ^ (1/2) < 1` fails.
- `Papers.arxiv_2203_04527.counterexample_proposition_KMI_affine_limit`: explicit witness on
  `EuclideanSpace ℝ (Fin 2)` satisfying all stated hypotheses of Theorem 4.11 (with `C` affine)
  whose limit `xHat` differs from `Metric.nearestPointProj C x_0` and equals the repaired formula.
- `Papers.arxiv_2203_04527.witness_theorem_KMI_repaired_linear`: concrete intended-domain
  verification of the repaired Theorem 4.9(ii)(b) (`exactNonstationaryKM_subreg`) on
  `T_k x = (1 / 2) • x`.

## Source correspondence

- `main.tex` (`\label{proposition:TFMetricSubreg}`,
  `\label{theorem:KMI}`, `\label{proposition:KMI}`).
- See `README.md#formalization-notes` for full mathematical context.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_04527

private lemma isAveragedOn_half_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ (Metric.nearestPointProj C) := by
  have hA : MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone C) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hres : MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1 =
      Metric.nearestPointProj C := by
    ext x
    exact MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv
      zero_lt_one x
  rw [← hres]
  exact Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half.mp
    (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr
      (hA.isFirmlyNonexpansive_resolvent zero_lt_one))

private lemma fixedPoints_nearestPointProj_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    Function.fixedPoints (Metric.nearestPointProj C) = C := by
  ext x
  rw [Function.mem_fixedPoints_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Metric.nearestPointProj_of_mem hx⟩
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    trivial
  rw [← hx]
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-! ### Discrepancy 1: Missing Non-Containment Guard in Metric-Subregularity Rate Bounds -/

/-- Counterexample to the unguarded metric-subregularity rate bound for averaged operators: on
`H = ℝ`, taking `T = Metric.nearestPointProj (Set.Icc (-1) 1)`, `α = 1 / 2`, `lam = 1`, `xBar = 0`,
`δ = 1 / 2`, and `κ = 1 / 2` satisfies `IsAveragedOn α univ T`, `(Fix T).Nonempty`,
`lam ∈ Ioo 0 (1 / α)`, `xBar ∈ Fix T`, `0 < κ`, `0 < δ`, and metric subregularity on `B[xBar; δ]`,
yet the radicand `1 - lam * (1 - lam * α) / (α * κ ^ 2)` equals `-3 < 0`. -/
theorem counterexample_proposition_TFMetricSubreg_radicand_neg :
    (let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let T : ℝ → ℝ := Metric.nearestPointProj C
    let α : ℝ := 1 / 2
    let lam : ℝ := 1
    let xBar : ℝ := 0
    let δ : ℝ := 1 / 2
    let κ : ℝ := 1 / 2
    Optimization.IsAveragedOn α Set.univ T ∧
      (Function.fixedPoints T).Nonempty ∧
      lam ∈ Set.Ioo (0 : ℝ) (1 / α) ∧
      xBar ∈ Function.fixedPoints T ∧
      0 < κ ∧ 0 < δ ∧
      (∀ x ∈ Metric.closedBall xBar δ,
        Metric.infDist x (Function.fixedPoints T) ≤ κ * ‖x - T x‖) ∧
      1 - lam * (1 - lam * α) / (α * κ ^ 2) < 0) := by
  let C : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hC_ne : C.Nonempty := ⟨0, by norm_num [C]⟩
  have hC_closed : IsClosed C := isClosed_Icc
  have hC_conv : Convex ℝ C := convex_Icc (-1) 1
  have hfix_eq : Function.fixedPoints (Metric.nearestPointProj C) = C :=
    fixedPoints_nearestPointProj_eq hC_ne hC_closed hC_conv
  have hball_sub : Metric.closedBall (0 : ℝ) (1 / 2) ⊆ C := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  refine ⟨isAveragedOn_half_nearestPointProj hC_ne hC_closed hC_conv,
    hfix_eq.symm ▸ hC_ne, ⟨zero_lt_one, by norm_num⟩,
    hfix_eq.symm ▸ ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun x hx ↦ ?_,
    by norm_num⟩
  have hx_fix : x ∈ Function.fixedPoints (Metric.nearestPointProj C) := hfix_eq.symm ▸ hball_sub hx
  rw [Metric.infDist_zero_of_mem hx_fix]
  exact mul_nonneg (by norm_num) (norm_nonneg _)

/-- Counterexample to the unguarded non-stationary Krasnosel'skiĭ–Mann metric-subregularity rate
bound: on `H = ℝ`, taking `T_k = Metric.nearestPointProj (Set.Icc (-1) 1)`, `α_k = 1 / 2`,
`lam_k = 1`, `xBar = 0`, `δ_k = 1 / 2`, `γ_k = 1 / (k + 1)`, and `x_0 = 0` satisfies all
non-guarded hypotheses, yet:
(1) for every `k ≥ 1`, the radicand `1 - lam_k * (1 - lam_k * α_k) / (α_k * γ_k ^ 2) < 0`;
(2) `γ = limsup γ_k = 0`; and
(3) the strict rate inequality fails (even under Lean's totalized `Real.sqrt` and `/ 0 = 0`,
both bounds evaluate to `1`, refuting `1 < 1`). -/
theorem counterexample_theorem_KMI_rate_bound :
    (let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let T : ℕ → ℝ → ℝ := fun _ ↦ Metric.nearestPointProj C
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let lam : ℕ → ℝ := fun _ ↦ 1
    let xBar : ℝ := 0
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let δSeq : ℕ → ℝ := fun _ ↦ 1 / 2
    let x : ℕ → ℝ := fun _ ↦ 0
    (∀ k, Function.fixedPoints (T k) = C) ∧
      C.Nonempty ∧
      (∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) ∧
      (∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) ∧
      (∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k)) ∧
      xBar ∈ C ∧
      (∀ k, 0 < γ k) ∧ (∀ k, 0 < δSeq k) ∧
      (∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
        Metric.infDist u (SetValuedMap.inv (fun z : ℝ ↦ ({z - T k z} : Set ℝ)) 0) ≤
          γ k * ‖u - T k u‖) ∧
      0 < ⨅ k, δSeq k ∧
      x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k) ∧
      ((0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop) ∧
      0 < Filter.limsup α atTop ∧
      (Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
        ((1 / Filter.limsup α atTop : ℝ) : EReal)) ∧
      Filter.limsup (fun k ↦ (γ k : EReal)) atTop < ⊤ ∧
      (∀ k ≥ 1, 1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2) < 0) ∧
      Filter.limsup γ atTop = 0 ∧
      ¬ (let αLim := Filter.limsup α atTop
         let lamInf := Filter.liminf lam atTop
         let lamSup := Filter.limsup lam atTop
         let γLim := Filter.limsup γ atTop
         Real.sqrt (1 - lamInf * (1 / αLim - lamSup) / γLim ^ 2) <
           1 / Real.sqrt (1 + lamInf * (1 / αLim - lamSup) / γLim ^ 2) ∧
         1 / Real.sqrt (1 + lamInf * (1 / αLim - lamSup) / γLim ^ 2) < 1)) := by
  let C : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hC_ne : C.Nonempty := ⟨0, by norm_num [C]⟩
  have hC_closed : IsClosed C := isClosed_Icc
  have hC_conv : Convex ℝ C := convex_Icc (-1) 1
  have hfix_eq : Function.fixedPoints (Metric.nearestPointProj C) = C :=
    fixedPoints_nearestPointProj_eq hC_ne hC_closed hC_conv
  have hinv_eq :
      SetValuedMap.inv (fun z : ℝ ↦ ({z - Metric.nearestPointProj C z} : Set ℝ)) 0 = C := by
    ext z
    simp only [SetValuedMap.mem_inv_iff, Set.mem_singleton_iff]
    rw [eq_comm, sub_eq_zero, eq_comm, ← Function.mem_fixedPoints_iff, hfix_eq]
  have hball_sub : Metric.closedBall (0 : ℝ) (1 / 2) ⊆ C := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hu
    exact ⟨by linarith, by linarith⟩
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℕ → ℝ := fun _ ↦ 1
  let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let δSeq : ℕ → ℝ := fun _ ↦ 1 / 2
  have hδ_inf : (⨅ k, δSeq k) = (1 / 2 : ℝ) := ciInf_const
  have hγ_tend : Tendsto γ atTop (𝓝 0) := by
    simpa only [γ] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hγ_lim : Filter.limsup γ atTop = 0 := hγ_tend.limsup_eq
  have hγ_lt_top : Filter.limsup (fun k ↦ (γ k : EReal)) atTop < ⊤ := by
    have hev : ∀ᶠ k in atTop, (γ k : EReal) ≤ (1 : EReal) :=
      Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (by
        dsimp only [γ]; rw [div_le_one (by positivity)]; linarith)
    exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_top 1)
  have hα_lim : Filter.limsup α atTop = 1 / 2 := limsup_const (1 / 2 : ℝ)
  have hlam_inf_ereal : Filter.liminf (fun k ↦ (lam k : EReal)) atTop = 1 :=
    liminf_const (1 : EReal)
  have hlam_sup_ereal : Filter.limsup (fun k ↦ (lam k : EReal)) atTop = 1 :=
    limsup_const (1 : EReal)
  have h0C : (0 : ℝ) ∈ C := ⟨by norm_num [C], by norm_num [C]⟩
  have hx0_step : ∀ _k : ℕ,
      (0 : ℝ) = (1 - (1 : ℝ)) • (0 : ℝ) + (1 : ℝ) • Metric.nearestPointProj C 0 := fun _ ↦ by
    rw [Metric.nearestPointProj_of_mem h0C]; norm_num
  refine ⟨fun _ ↦ hfix_eq, hC_ne,
    fun _ ↦ isAveragedOn_half_nearestPointProj hC_ne hC_closed hC_conv,
    fun _ ↦ ⟨zero_lt_one, by norm_num⟩, hx0_step, h0C,
    fun k ↦ by dsimp only [γ]; positivity, fun _ ↦ by norm_num, fun k u hu ↦ ?_,
    by rw [hδ_inf]; norm_num, by rw [hδ_inf]; simp [Metric.mem_closedBall],
    by rw [hlam_inf_ereal]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one, by rw [hα_lim]; norm_num,
    by rw [hlam_sup_ereal, hα_lim]; norm_num; exact EReal.coe_lt_coe_iff.mpr (by norm_num),
    hγ_lt_top, fun k hk ↦ ?_, hγ_lim, ?_⟩
  · rw [hinv_eq, Metric.infDist_zero_of_mem (hball_sub hu)]
    exact mul_nonneg (by dsimp only [γ]; positivity) (norm_nonneg _)
  · have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hcalc : (1 : ℝ) - 1 * (1 - 1 * (1 / 2)) / ((1 / 2) * (1 / ((k : ℝ) + 1)) ^ 2) =
        1 - ((k : ℝ) + 1) ^ 2 := by
      field_simp; ring
    rw [hcalc]
    nlinarith
  · rw [hγ_lim]
    norm_num

/-- Concrete verification of `exactNonstationaryKM_subreg`: on `H = ℝ` with `T_k x = (1 / 2) • x`,
`α_k = 1 / 2`, `lam_k = 1`, `C = {0}`, `δ_k = 1`, `γ_k = 2`, `x_0 = 1 / 2`, the non-containment
condition `¬ (B[0; 1] ⊆ {0})` holds and the contraction and convergence conclusions hold cleanly. -/
theorem witness_theorem_KMI_repaired_linear :
    (let C : Set ℝ := {0}
    let T : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) • x
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let lam : ℕ → ℝ := fun _ ↦ 1
    let xBar : ℝ := 0
    let γ : ℕ → ℝ := fun _ ↦ 2
    let δSeq : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let ρSeq : ℕ → ℝ :=
      fun k ↦ Real.sqrt (1 - lam k * (1 - lam k * α k) / (α k * γ k ^ 2))
    (∀ k, Function.fixedPoints (T k) = C) ∧
      C.Nonempty ∧
      (∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) ∧
      (∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) ∧
      (∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k)) ∧
      xBar ∈ C ∧
      (∀ k, 0 < γ k) ∧ (∀ k, 0 < δSeq k) ∧
      (∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
        Metric.infDist u (SetValuedMap.inv (fun z : ℝ ↦ ({z - T k z} : Set ℝ)) 0) ≤
          γ k * ‖u - T k u‖) ∧
      0 < ⨅ k, δSeq k ∧
      x 0 ∈ Metric.closedBall xBar (⨅ k, δSeq k) ∧
      ¬ (Metric.closedBall xBar (⨅ k, δSeq k) ⊆ C) ∧
      (0 ≤ Filter.limsup ρSeq atTop ∧ Filter.limsup ρSeq atTop < 1) ∧
      (∃ K : ℕ, ∃ μ ∈ Set.Ioo (Filter.limsup ρSeq atTop) 1,
        ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) ∧
      Tendsto x atTop (𝓝 0)) := by
  let C : Set ℝ := {0}
  let T : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) • x
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℕ → ℝ := fun _ ↦ 1
  let γ : ℕ → ℝ := fun _ ↦ 2
  let δSeq : ℕ → ℝ := fun _ ↦ 1
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hFix : ∀ k, Function.fixedPoints (T k) = C := fun _ ↦ by
    ext u; simp only [Function.mem_fixedPoints_iff, T, smul_eq_mul, Set.mem_singleton_iff, C]
    constructor <;> intro h <;> linarith
  have hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k) := fun _ ↦ by
    refine ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ 0, fun _ _ _ _ ↦ by simp, fun u _ ↦ ?_⟩
    dsimp only [T, α]
    norm_num [smul_eq_mul]
  have hx_step : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) := fun k ↦ by
    dsimp only [x, lam, T]; simp [pow_succ]; ring
  have hSub : ∀ k, ∀ u ∈ Metric.closedBall (0 : ℝ) (δSeq k),
      Metric.infDist u (SetValuedMap.inv (fun z : ℝ ↦ ({z - T k z} : Set ℝ)) 0) ≤
        γ k * ‖u - T k u‖ := fun k u _ ↦ by
    have hinv : SetValuedMap.inv (fun z : ℝ ↦ ({z - T k z} : Set ℝ)) 0 = C := by
      ext z
      simp only [SetValuedMap.mem_inv_iff, Set.mem_singleton_iff, C, T, smul_eq_mul]
      constructor <;> intro h <;> linarith
    rw [hinv, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs,
      show u - T k u = (1 / 2 : ℝ) * u by dsimp only [T]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [γ]
    linarith [abs_nonneg u]
  have hNonSub : ¬ (Metric.closedBall (0 : ℝ) (⨅ k, δSeq k) ⊆ C) := by
    intro hsub
    have h1 : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) (⨅ k, δSeq k) := by
      rw [ciInf_const]; simp [Metric.mem_closedBall]
    have hmem := hsub h1
    simp [C] at hmem
  have hres := exactNonstationaryKM_subreg hFix ⟨0, Set.mem_singleton 0⟩ hT
    (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) hx_step (Set.mem_singleton 0) γ δSeq (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) hSub
    (by rw [ciInf_const]; simp [x, Metric.mem_closedBall]; norm_num) hNonSub
    (by rw [liminf_const]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one)
    (by rw [limsup_const]; norm_num)
    (by dsimp only [lam, α]; rw [limsup_const, limsup_const]; norm_num;
        exact EReal.coe_lt_coe_iff.mpr (by norm_num))
    (by dsimp only [γ]; rw [limsup_const]; exact EReal.coe_lt_top 2)
  refine ⟨hFix, ⟨0, Set.mem_singleton 0⟩, hT, fun _ ↦ ⟨zero_lt_one, by norm_num⟩, hx_step,
    Set.mem_singleton 0, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hSub,
    by rw [ciInf_const]; norm_num, by rw [ciInf_const]; simp [Metric.mem_closedBall]; norm_num,
    hNonSub, ⟨hres.1.1, hres.1.2.1.trans_lt (hres.1.2.2.1.trans hres.1.2.2.2)⟩, hres.2.1, ?_⟩
  obtain ⟨xHat, hxHat_mem, _, _, _, hxHat_lim, -⟩ := hres.2.2
  rw [Set.mem_singleton_iff.mp hxHat_mem] at hxHat_lim
  exact hxHat_lim

/-! ### Discrepancy 2: Exact Perturbed Limit for Inexact Affine KM Iterations -/

/-- Counterexample showing that an inexact non-stationary Krasnosel'skiĭ–Mann sequence converging
strongly to `xHat` in a closed affine set `C` need not converge to
`Metric.nearestPointProj C (x 0)`: on `H = EuclideanSpace ℝ (Fin 2)` with `C = {p | p 1 = 0}`,
`T_k = Metric.nearestPointProj C`, `α_k = 1 / 2`, `lam_k = 1`, `xBar = 0`, `δ_k = 2`, `γ_k = 1`,
`τ = 1`, `x_0 = 0`, `η_0 = 1`, `e_0 = (1, 0)`, and `e_{k+1} = 0`, all metric-subregularity
hypotheses hold, yet `x_k → (1, 0) ≠ (0, 0) = Metric.nearestPointProj C x_0`; instead `(1, 0)`
equals the exact shifted limit `Metric.nearestPointProj C x_0 + ∑' k, η_k • P_V e_k`. -/
theorem counterexample_proposition_KMI_affine_limit :
    (let H := EuclideanSpace ℝ (Fin 2)
    let C : Set H := {p : H | p 1 = 0}
    let T : ℕ → H → H := fun _ ↦ Metric.nearestPointProj C
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let lam : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let e₀ : H := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e : ℕ → H := fun k ↦ if k = 0 then e₀ else 0
    let x : ℕ → H := fun k ↦ if k = 0 then 0 else e₀
    let xBar : H := 0
    let γ : ℕ → ℝ := fun _ ↦ 1
    let δSeq : ℕ → ℝ := fun _ ↦ 2
    let τ : ℝ := 1
    ∃ hC_aff : Optimization.IsAffineSet C,
      (∀ k, Function.fixedPoints (T k) = C) ∧
      C.Nonempty ∧
      (∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k)) ∧
      (∀ k, lam k ∈ Set.Ioo (0 : ℝ) (1 / α k)) ∧
      (∀ k, 0 ≤ η k) ∧
      xBar ∈ C ∧
      (∀ k, ∀ u ∈ Metric.closedBall xBar (δSeq k),
        Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
          γ k * ‖u - T k u‖) ∧
      0 < ⨅ k, δSeq k ∧
      Summable (fun k ↦ η k * ‖e k‖) ∧
      ∑' k, η k * ‖e k‖ < ⨅ k, δSeq k ∧
      τ ≤ (⨅ k, δSeq k) - ∑' k, η k * ‖e k‖ ∧
      x 0 ∈ Metric.closedBall xBar τ ∧
      (∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k) ∧
      Tendsto x atTop (𝓝 e₀) ∧
      e₀ ∈ C ∧
      e₀ ≠ Metric.nearestPointProj C (x 0) ∧
      (let _inst : hC_aff.direction.HasOrthogonalProjection :=
         hC_aff.hasOrthogonalProjection_direction
           (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const)
       e₀ = Metric.nearestPointProj C (x 0) +
         ∑' k : ℕ, η k • hC_aff.direction.starProjection (e k))) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let C : Set H := {p : H | p 1 = 0}
  have hC_ne : C.Nonempty := ⟨0, rfl⟩
  have hC_closed : IsClosed C :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hC_aff : Optimization.IsAffineSet C := by
    refine ⟨hC_ne, fun x hx y hy t ↦ ?_⟩
    change (t • x + (1 - t) • y) 1 = 0
    have hadd : (t • x + (1 - t) • y) 1 = t * x 1 + (1 - t) * y 1 := rfl
    rw [hadd, show x 1 = 0 from hx, show y 1 = 0 from hy]
    ring
  have hC_conv : Convex ℝ C := hC_aff.convex
  have hfix_eq : Function.fixedPoints (Metric.nearestPointProj C) = C :=
    fixedPoints_nearestPointProj_eq hC_ne hC_closed hC_conv
  let e₀ : H := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have he₀_C : e₀ ∈ C := by simp [C, e₀]
  have h0_C : (0 : H) ∈ C := rfl
  let T : ℕ → H → H := fun _ ↦ Metric.nearestPointProj C
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam : ℕ → ℝ := fun _ ↦ 1
  let η : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let e : ℕ → H := fun k ↦ if k = 0 then e₀ else 0
  let x : ℕ → H := fun k ↦ if k = 0 then 0 else e₀
  have hSub : ∀ k, ∀ u ∈ Metric.closedBall (0 : H) 2,
      Metric.infDist u (SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0) ≤
        1 * ‖u - T k u‖ := by
    intro k u _
    have hinv : SetValuedMap.inv (fun z : H ↦ ({z - T k z} : Set H)) 0 = C := by
      ext z
      simp only [SetValuedMap.mem_inv_iff, Set.mem_singleton_iff]
      rw [eq_comm, sub_eq_zero, eq_comm, ← Function.mem_fixedPoints_iff, hfix_eq]
    have hunp : u ∈ Metric.unpSet C := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
      trivial
    rw [hinv, one_mul, ← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hunp]
  have he_sum : Summable (fun k ↦ η k * ‖e k‖) :=
    (summable_nat_add_iff 1).mp (by simp [η])
  have htsum_eq : ∑' k, η k * ‖e k‖ = ‖e₀‖ := by
    rw [tsum_eq_single 0]
    · simp [η, e]
    · intro b hb; simp [η, hb]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hnorm_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, e₀]
    have hpos : 0 ≤ ‖e₀‖ := norm_nonneg _
    nlinarith
  have htsum_one : ∑' k, η k * ‖e k‖ = 1 := htsum_eq.trans he₀_norm
  have hstep : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • T k (x k) + η k • e k := by
    intro k
    cases k with
    | zero =>
      simp only [x, lam, T, η, e, Nat.succ_ne_zero, ↓reduceIte, sub_self, zero_smul, one_smul,
        zero_add]
      rw [Metric.nearestPointProj_of_mem h0_C, zero_add]
    | succ k =>
      simp only [x, lam, T, η, e, Nat.succ_ne_zero, ↓reduceIte, sub_self, zero_smul, one_smul,
        zero_add, add_zero]
      exact (Metric.nearestPointProj_of_mem he₀_C).symm
  have htend : Tendsto x atTop (𝓝 e₀) := by
    have hev : ∀ᶠ k in atTop, x k = e₀ :=
      eventually_atTop.mpr ⟨1, fun k hk ↦ by
        have hk0 : k ≠ 0 := by omega
        simp [x, hk0]⟩
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
  have he₀_ne_proj0 : e₀ ≠ Metric.nearestPointProj C (x 0) := by
    have hx0 : x 0 = 0 := rfl
    rw [hx0, Metric.nearestPointProj_of_mem h0_C]
    intro heq
    have h1 := congrArg (fun v : H ↦ v 0) heq
    simp [e₀] at h1
  have haff_formula :=
    inexactNonstationaryKM_strong_converges_affine (fun _ ↦ hfix_eq)
      (fun _ ↦ isAveragedOn_half_nearestPointProj hC_ne hC_closed hC_conv)
      (fun _ ↦ ⟨zero_le_one, by norm_num⟩) (fun k ↦ by dsimp only [η]; split_ifs <;> norm_num)
      he_sum hstep hC_aff he₀_C htend
  refine ⟨hC_aff, fun _ ↦ hfix_eq, hC_ne,
    fun _ ↦ isAveragedOn_half_nearestPointProj hC_ne hC_closed hC_conv,
    fun _ ↦ ⟨zero_lt_one, by norm_num⟩, fun k ↦ by dsimp only [η]; split_ifs <;> norm_num,
    h0_C, hSub, by rw [ciInf_const]; norm_num, he_sum,
    by rw [ciInf_const, htsum_one]; norm_num, by rw [ciInf_const, htsum_one]; norm_num,
    by simp [Metric.mem_closedBall], hstep, htend, he₀_C, he₀_ne_proj0, ?_⟩
  exact haff_formula

end Papers.arxiv_2203_04527
