module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhardwaj, Wilhiam de Carvalho,
   Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin, "Communication-Censored-ADMM for Electric
   Vehicle Charging in Unbalanced Distribution Grids", arXiv:2207.12664,
   https://arxiv.org/abs/2207.12664v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.CensoredConsensusStep
public import Papers.arxiv_2207_12664.PrimalProblem

import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Consensus Dual Formulation (P3) and Local Dual Functions

Formalization of Section IV-B (`eq:EVmodel_Dual`, problem `(P3)`, `dualPhi`, and `dualNodeObj`)
from `arXiv:2207.12664v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `dualPhi`, `le_dualPhi_of_mem`, `dualPhi_le_iff`, `dualPhi_ne_bot`,
  `dualPhi_eq_top_of_neg_coord`, `exists_isMaxOn_dualPhi_of_nonneg`, `isProper_dualPhi`,
  `convex_epigraph_dualPhi`, `lowerSemicontinuous_dualPhi`: per-customer Lagrangian dual
  $\varphi_n$.
- `dualNodeObj`, `dualNodeObj_ne_bot`, `isProper_dualNodeObj`, `convex_epigraph_dualNodeObj`,
  `lowerSemicontinuous_dualNodeObj`: local consensus dual objective $\varphi_n(\lambda) +
  \frac{1}{N} \lambda^\top w$.
- `IsP3Feasible`, `p3Objective`, `IsP3Optimal`, `isP3Feasible_iff_const_of_connected`,
  `isP3Optimal_iff_isConsensusMin`: consensus dual problem `(P3)` and equivalence with
  `Optimization.IsConsensusMin` under Assumption 1 (`G.Connected`).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2207_12664

section DualConsensusP3

/-- Customer `n`'s dual function $\varphi_n(\lambda) = \sup_{u_n} (-f_n(u_n) -
\lambda^\top \Psi_n u_n)$ (`main.tex`:1454). -/
noncomputable def dualPhi {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T) : EReal :=
  ⨆ u : EVAdmmVar F T,
    -(admmLocalObj F T (ev n) Δ price u) - ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal)

theorem dualPhi_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) :
    dualPhi F supplyOf T ev Δ price n = fun lam ↦
      ⨆ u : EVAdmmVar F T,
        -(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem dualPhi_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T) :
    dualPhi F supplyOf T ev Δ price n lam =
      ⨆ u : EVAdmmVar F T,
        -(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal) := by
  rfl

theorem dualPhi_term_of_mem {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T)
    {u : EVAdmmVar F T} (hu : u ∈ admmLocalSet F T (ev n) Δ) :
    -(admmLocalObj F T (ev n) Δ price u) - ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal) =
      ((-evOperationCost T (ev n) Δ price u.1.1 - ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) :
        EReal) := by
  rw [admmLocalObj_of_mem hu, ← EReal.coe_neg, ← EReal.coe_sub]

theorem dualPhi_term_of_notMem {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T)
    {u : EVAdmmVar F T} (hu : u ∉ admmLocalSet F T (ev n) Δ) :
    -(admmLocalObj F T (ev n) Δ price u) - ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal) =
      ⊥ := by
  rw [admmLocalObj_of_notMem hu, EReal.neg_top, EReal.bot_sub]

/-- Lower bound on `dualPhi` at any `u ∈ admmLocalSet`. -/
theorem le_dualPhi_of_mem {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T) {u : EVAdmmVar F T}
    (hu : u ∈ admmLocalSet F T (ev n) Δ) :
    ((-evOperationCost T (ev n) Δ price u.1.1 - ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) :
      EReal) ≤ dualPhi F supplyOf T ev Δ price n lam := by
  rw [dualPhi_apply, ← dualPhi_term_of_mem F supplyOf T ev Δ price n lam hu]
  exact le_iSup (fun v : EVAdmmVar F T ↦
    -(admmLocalObj F T (ev n) Δ price v) - ((⟪lam, psiDualVec F supplyOf T n v⟫_ℝ : ℝ) : EReal)) u

/-- Upper bound criterion for `dualPhi`. -/
theorem dualPhi_le_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T) (a : EReal) :
    dualPhi F supplyOf T ev Δ price n lam ≤ a ↔
      ∀ u ∈ admmLocalSet F T (ev n) Δ,
        ((-evOperationCost T (ev n) Δ price u.1.1 -
          ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal) ≤ a := by
  rw [dualPhi_apply, iSup_le_iff]
  constructor
  · intro h u hu
    simpa only [dualPhi_term_of_mem F supplyOf T ev Δ price n lam hu] using h u
  · intro h u
    by_cases hu : u ∈ admmLocalSet F T (ev n) Δ
    · rw [dualPhi_term_of_mem F supplyOf T ev Δ price n lam hu]; exact h u hu
    · rw [dualPhi_term_of_notMem F supplyOf T ev Δ price n lam hu]; exact bot_le

theorem dualPhi_ne_bot {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) (hne : (evFeasibleSet T (ev n) Δ).Nonempty)
    (lam : DualVec F T) :
    dualPhi F supplyOf T ev Δ price n lam ≠ ⊥ := by
  obtain ⟨u, hu⟩ := (nonempty_admmLocalSet_iff F T (ev n) Δ).2 hne
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    (le_dualPhi_of_mem F supplyOf T ev Δ price n lam hu)

/-- When `(evFeasibleSet T (ev n) Δ).Nonempty`, `dualPhi` takes value `⊤` whenever `lam` has a
strictly negative coordinate. -/
theorem dualPhi_eq_top_of_neg_coord {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (n : Fin N)
    (hne : (evFeasibleSet T (ev n) Δ).Nonempty) {lam : DualVec F T}
    {r₀ : VoltBoundIdx F T} (hr₀ : lam.ofLp r₀ < 0) :
    dualPhi F supplyOf T ev Δ price n lam = ⊤ := by
  obtain ⟨⟨p, q⟩, hpq⟩ := hne
  rw [eq_top_iff]
  by_contra hlt
  have hnot : dualPhi F supplyOf T ev Δ price n lam < ⊤ := lt_of_not_ge hlt
  have hM_ex : ∃ M : ℝ, dualPhi F supplyOf T ev Δ price n lam ≤ (M : EReal) := by
    induction h : dualPhi F supplyOf T ev Δ price n lam using EReal.rec with
    | bot => exact ⟨0, bot_le⟩
    | coe r => exact ⟨r, le_rfl⟩
    | top => exact absurd h hnot.ne
  obtain ⟨M, hM⟩ := hM_ex
  let a : ℝ := -evOperationCost T (ev n) Δ price p -
    ⟪lam, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ p + xiMat F supplyOf T n *ᵥ q)⟫_ℝ
  let step : ℝ := max 0 ((M + 1 - a) / (-lam.ofLp r₀))
  let s : VoltBoundIdx F T → ℝ := Pi.single r₀ step
  let u : EVAdmmVar F T := ((p, q), s)
  have hu : u ∈ admmLocalSet F T (ev n) Δ := (mem_admmLocalSet_iff _ _ _ _).mpr
    ⟨hpq, (mem_slackCone_iff _ _).mpr fun r ↦ by
      dsimp only [u, s]
      by_cases hr : r = r₀
      · subst hr; simp [step]
      · simp [hr]⟩
  have hle := (le_dualPhi_of_mem F supplyOf T ev Δ price n lam hu).trans hM
  have hinner : ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ =
      ⟪lam, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ p + xiMat F supplyOf T n *ᵥ q)⟫_ℝ +
        step * lam.ofLp r₀ := by
    simp only [PiLp.inner_apply, psiDualVec_apply, psiOp_apply, Pi.add_apply, u]
    have hsplit : ∀ r : VoltBoundIdx F T,
        ((gammaMat F supplyOf T n *ᵥ p) r + (xiMat F supplyOf T n *ᵥ q) r + s r) * lam.ofLp r =
        ((gammaMat F supplyOf T n *ᵥ p) r + (xiMat F supplyOf T n *ᵥ q) r) * lam.ofLp r +
          s r * lam.ofLp r := fun r ↦ by ring
    simp only [RCLike.inner_apply, conj_trivial, hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single r₀]
    · simp [s]
    · intro r _ hr; simp [s, hr]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  have hbound : M + 1 ≤ -evOperationCost T (ev n) Δ price p -
      ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ := by
    rw [hinner]
    have hpos : 0 < -lam.ofLp r₀ := neg_pos.mpr hr₀
    have hstep : (M + 1 - a) / (-lam.ofLp r₀) ≤ step := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hstep hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    dsimp only [a] at hmul
    linarith
  rw [EReal.coe_le_coe_iff] at hle
  linarith

/-- Extreme-value attainment of `dualPhi` on compact `evFeasibleSet` whenever `0 ≤ lam`. -/
theorem exists_isMaxOn_dualPhi_of_nonneg {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (n : Fin N)
    (hne : (evFeasibleSet T (ev n) Δ).Nonempty) {lam : DualVec F T}
    (hlam : ∀ r : VoltBoundIdx F T, 0 ≤ lam.ofLp r) :
    ∃ pStar qStar : Fin T → ℝ,
      (pStar, qStar) ∈ evFeasibleSet T (ev n) Δ ∧
      dualPhi F supplyOf T ev Δ price n lam =
        ((-evOperationCost T (ev n) Δ price pStar -
          ⟪lam, psiDualVec F supplyOf T n ((pStar, qStar), 0)⟫_ℝ : ℝ) : EReal) := by
  let g : (Fin T → ℝ) × (Fin T → ℝ) → ℝ := fun pq ↦
    -evOperationCost T (ev n) Δ price pq.1 -
      ⟪lam, psiDualVec F supplyOf T n (pq, 0)⟫_ℝ
  have hcont : Continuous g := by
    have hinner : Continuous fun pq : (Fin T → ℝ) × (Fin T → ℝ) ↦
        ⟪lam, psiDualVec F supplyOf T n (pq, 0)⟫_ℝ := by
      simp only [PiLp.inner_apply, psiDualVec_apply, psiOp_apply, Pi.add_apply, Pi.zero_apply,
        add_zero, RCLike.inner_apply, conj_trivial]
      refine continuous_finsetSum Finset.univ fun r _ ↦ Continuous.mul ?_ continuous_const
      simp only [Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum _ fun t _ ↦
        continuous_const.mul ((continuous_apply t).comp continuous_fst)).add
        (continuous_finsetSum _ fun t _ ↦
          continuous_const.mul ((continuous_apply t).comp continuous_snd))
    exact ((continuous_evOperationCost T (ev n) Δ price).comp continuous_fst).neg.sub hinner
  obtain ⟨⟨pStar, qStar⟩, hpqStar, hmax⟩ :=
    (isCompact_evFeasibleSet T (ev n) Δ).exists_isMaxOn hne hcont.continuousOn
  refine ⟨pStar, qStar, hpqStar, le_antisymm ?_ ?_⟩
  · rw [dualPhi_le_iff]
    rintro ⟨⟨p, q⟩, s⟩ hu_mem
    obtain ⟨hpq, hs'⟩ := (mem_admmLocalSet_iff F T (ev n) Δ).mp hu_mem
    have hs := (mem_slackCone_iff F T).mp hs'
    rw [EReal.coe_le_coe_iff]
    have hs_inner : 0 ≤ ⟪lam, WithLp.toLp 2 s⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hs r) (hlam r)
    have hsplit : ⟪lam, psiDualVec F supplyOf T n ((p, q), s)⟫_ℝ =
        ⟪lam, psiDualVec F supplyOf T n ((p, q), 0)⟫_ℝ + ⟪lam, WithLp.toLp 2 s⟫_ℝ := by
      simp only [PiLp.inner_apply, psiDualVec_apply, psiOp_apply, Pi.add_apply, Pi.zero_apply,
        add_zero, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hle_max : g (p, q) ≤ g (pStar, qStar) := hmax hpq
    change -evOperationCost T (ev n) Δ price p - ⟪lam, psiDualVec F supplyOf T n ((p, q), s)⟫_ℝ ≤
      -evOperationCost T (ev n) Δ price pStar -
        ⟪lam, psiDualVec F supplyOf T n ((pStar, qStar), 0)⟫_ℝ
    dsimp only [g] at hle_max
    linarith
  · exact le_dualPhi_of_mem F supplyOf T ev Δ price n lam (u := ((pStar, qStar), 0))
      ((mem_admmLocalSet_iff _ _ _ _).mpr ⟨hpqStar, (mem_slackCone_iff _ _).mpr fun _ ↦ le_rfl⟩)

theorem isProper_dualPhi {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (n : Fin N) (hne : (evFeasibleSet T (ev n) Δ).Nonempty) :
    TauCeti.IsProper (dualPhi F supplyOf T ev Δ price n) := by
  rw [TauCeti.isProper_iff]
  refine ⟨dualPhi_ne_bot F supplyOf T ev Δ price n hne, 0, ?_⟩
  obtain ⟨_, _, _, heq⟩ :=
    exists_isMaxOn_dualPhi_of_nonneg F supplyOf T ev Δ price n hne (lam := 0) (fun _ ↦ le_rfl)
  rw [heq]; exact EReal.coe_ne_top _

theorem convex_epigraph_dualPhi {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (n : Fin N) :
    Convex ℝ {p : DualVec F T × ℝ | dualPhi F supplyOf T ev Δ price n p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨lam₁, r₁⟩ h₁ ⟨lam₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [dualPhi_le_iff]
  rw [Set.mem_ofPred_eq, dualPhi_le_iff] at h₁ h₂
  intro u hu
  have hle₁ := h₁ u hu
  have hle₂ := h₂ u hu
  rw [EReal.coe_le_coe_iff] at hle₁ hle₂ ⊢
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have hc : a * (-evOperationCost T (ev n) Δ price u.1.1) +
      b * (-evOperationCost T (ev n) Δ price u.1.1) =
      -evOperationCost T (ev n) Δ price u.1.1 := by rw [← add_mul, hab, one_mul]
  nlinarith

theorem lowerSemicontinuous_dualPhi {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (n : Fin N) :
    LowerSemicontinuous (dualPhi F supplyOf T ev Δ price n) := by
  simp only [dualPhi_def]
  refine lowerSemicontinuous_iSup fun u ↦ ?_
  by_cases hu : u ∈ admmLocalSet F T (ev n) Δ
  · have heq : (fun lam : DualVec F T ↦
        -(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal)) =
        fun lam : DualVec F T ↦
          ((-evOperationCost T (ev n) Δ price u.1.1 -
            ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal) :=
      funext fun lam ↦ dualPhi_term_of_mem F supplyOf T ev Δ price n lam hu
    rw [heq]
    exact (continuous_coe_real_ereal.comp (continuous_const.sub
      (continuous_id.inner continuous_const))).lowerSemicontinuous
  · have heq : (fun lam : DualVec F T ↦
        -(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal)) = fun _ ↦ (⊥ : EReal) :=
      funext fun lam ↦ dualPhi_term_of_notMem F supplyOf T ev Δ price n lam hu
    rw [heq]
    exact lowerSemicontinuous_const

/-- Per-customer consensus dual objective $\varphi_n(\lambda) + \frac{1}{N} \lambda^\top w$
in `(P3)` (`eq:p3.1`). -/
noncomputable def dualNodeObj {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T) : EReal :=
  dualPhi F supplyOf T ev Δ price n lam +
    (((1 / (N : ℝ)) * ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ : ℝ) : EReal)

theorem dualNodeObj_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (n : Fin N) :
    dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n = fun lam ↦
      dualPhi F supplyOf T ev Δ price n lam +
        (((1 / (N : ℝ)) * ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem dualNodeObj_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (n : Fin N) (lam : DualVec F T) :
    dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lam =
      dualPhi F supplyOf T ev Δ price n lam +
        (((1 / (N : ℝ)) * ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ : ℝ) : EReal) := by
  rfl

private theorem ereal_iSup_add_coe {ι : Type*} (g : ι → EReal) (c : ℝ) :
    (⨆ i, g i) + (c : EReal) = ⨆ i, (g i + (c : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add (le_iSup g i) le_rfl)
  have h1 : ⨆ i, g i ≤ (⨆ i, (g i + (c : EReal))) + ((-c : ℝ) : EReal) := by
    refine iSup_le fun i ↦ ?_
    have hc : g i + (c : EReal) + ((-c : ℝ) : EReal) = g i := by
      induction g i using EReal.rec with
      | bot | top => simp
      | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    conv_lhs => rw [← hc]
    exact add_le_add (le_iSup (fun j ↦ g j + (c : EReal)) i) le_rfl
  have h2 := add_le_add h1 (le_refl (c : EReal))
  have hc2 : ∀ x : EReal, x + ((-c : ℝ) : EReal) + (c : EReal) = x := fun x ↦ by
    induction x using EReal.rec with
    | bot | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  rwa [hc2] at h2

theorem dualNodeObj_ne_bot {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (n : Fin N) (hne : (evFeasibleSet T (ev n) Δ).Nonempty)
    (lam : DualVec F T) :
    dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lam ≠ ⊥ := by
  rw [dualNodeObj_apply]
  exact EReal.add_ne_bot_iff.mpr
    ⟨dualPhi_ne_bot F supplyOf T ev Δ price n hne lam, EReal.coe_ne_bot _⟩

theorem isProper_dualNodeObj {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (n : Fin N) (hne : (evFeasibleSet T (ev n) Δ).Nonempty) :
    TauCeti.IsProper (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n) := by
  rw [TauCeti.isProper_iff]
  refine ⟨dualNodeObj_ne_bot F supplyOf T ev Δ v0 pBase qBase vMin vMax price n hne, 0, ?_⟩
  obtain ⟨_, _, _, heq⟩ :=
    exists_isMaxOn_dualPhi_of_nonneg F supplyOf T ev Δ price n hne (lam := 0) (fun _ ↦ le_rfl)
  rw [dualNodeObj_apply, heq, ← EReal.coe_add]
  exact EReal.coe_ne_top _

theorem convex_epigraph_dualNodeObj {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (n : Fin N) :
    Convex ℝ {p : DualVec F T × ℝ |
      dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n p.1 ≤ (p.2 : EReal)} := by
  let w : DualVec F T := voltSlackDualVec F T v0 pBase qBase vMin vMax
  let c : DualVec F T → ℝ := fun lam ↦ (1 / (N : ℝ)) * ⟪lam, w⟫_ℝ
  have hlin : ∀ (lam₁ lam₂ : DualVec F T) (a b : ℝ),
      c (a • lam₁ + b • lam₂) = a * c lam₁ + b * c lam₂ := fun lam₁ lam₂ a b ↦ by
    simp only [c, inner_add_left, real_inner_smul_left]; ring
  have hsub : ∀ (x : EReal) (s : ℝ), x + (s : EReal) + ((-s : ℝ) : EReal) = x := fun x s ↦ by
    induction x using EReal.rec with
    | bot | top => simp
    | coe t => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hshift : ∀ (lam : DualVec F T) (r : ℝ),
      dualPhi F supplyOf T ev Δ price n lam + ((c lam : ℝ) : EReal) ≤ (r : EReal) →
      (lam, r - c lam) ∈ {p : DualVec F T × ℝ |
        dualPhi F supplyOf T ev Δ price n p.1 ≤ (p.2 : EReal)} := fun lam r hr ↦ by
    have h := add_le_add hr (le_refl ((-c lam : ℝ) : EReal))
    rw [hsub, ← EReal.coe_add, ← sub_eq_add_neg] at h
    exact h
  rintro ⟨lam₁, r₁⟩ h₁ ⟨lam₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, dualNodeObj_apply] at h₁ h₂
  have hconv : dualPhi F supplyOf T ev Δ price n (a • lam₁ + b • lam₂) ≤
      ((a * (r₁ - c lam₁) + b * (r₂ - c lam₂) : ℝ) : EReal) := by
    have hc := convex_epigraph_dualPhi F supplyOf T ev Δ price n
      (hshift lam₁ r₁ h₁) (hshift lam₂ r₂ h₂) ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] using hc
  simp only [Set.mem_ofPred_eq, dualNodeObj_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  have hadd := add_le_add hconv (le_refl ((c (a • lam₁ + b • lam₂) : ℝ) : EReal))
  rw [← EReal.coe_add] at hadd
  refine hadd.trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [hlin lam₁ lam₂ a b]; linarith

theorem lowerSemicontinuous_dualNodeObj {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (n : Fin N) :
    LowerSemicontinuous (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n) := by
  let w : DualVec F T := voltSlackDualVec F T v0 pBase qBase vMin vMax
  have heq : dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n = fun lam ↦
      ⨆ u : EVAdmmVar F T,
        (-(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal)) +
          (((1 / (N : ℝ)) * ⟪lam, w⟫_ℝ : ℝ) : EReal) := by
    ext lam
    rw [dualNodeObj_apply, dualPhi_apply, ereal_iSup_add_coe]
  rw [heq]
  refine lowerSemicontinuous_iSup fun u ↦ ?_
  by_cases hu : u ∈ admmLocalSet F T (ev n) Δ
  · have hterm : (fun lam : DualVec F T ↦
        (-(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal)) +
          (((1 / (N : ℝ)) * ⟪lam, w⟫_ℝ : ℝ) : EReal)) =
        fun lam : DualVec F T ↦
          ((-evOperationCost T (ev n) Δ price u.1.1 -
            ⟪lam, psiDualVec F supplyOf T n u⟫_ℝ + (1 / (N : ℝ)) * ⟪lam, w⟫_ℝ : ℝ) : EReal) :=
      funext fun lam ↦ by
        rw [dualPhi_term_of_mem F supplyOf T ev Δ price n lam hu, ← EReal.coe_add]
    rw [hterm]
    exact (continuous_coe_real_ereal.comp
      ((continuous_const.sub (continuous_id.inner continuous_const)).add
        (continuous_const.mul (continuous_id.inner continuous_const)))).lowerSemicontinuous
  · have hterm : (fun lam : DualVec F T ↦
        (-(admmLocalObj F T (ev n) Δ price u) -
          ((⟪lam, psiDualVec F supplyOf T n u⟫_ℝ : ℝ) : EReal)) +
          (((1 / (N : ℝ)) * ⟪lam, w⟫_ℝ : ℝ) : EReal)) = fun _ ↦ (⊥ : EReal) :=
      funext fun lam ↦ by
        rw [dualPhi_term_of_notMem F supplyOf T ev Δ price n lam hu, EReal.bot_add]
    rw [hterm]
    exact lowerSemicontinuous_const

/-- Consensus feasibility constraints for dual problem `(P3)` (`eq:p3.2`). -/
def IsP3Feasible {V0 : Type*} {F : RadialFeeder V0} {N T : ℕ}
    (G : SimpleGraph (Fin N)) (lam : Fin N → DualVec F T)
    (beta : Fin N → Fin N → DualVec F T) : Prop :=
  ∀ n m : Fin N, G.Adj n m → lam n = beta n m ∧ lam m = beta n m

theorem isP3Feasible_def {V0 : Type*} {F : RadialFeeder V0}
    {N T : ℕ} (G : SimpleGraph (Fin N)) (lam : Fin N → DualVec F T)
    (beta : Fin N → Fin N → DualVec F T) :
    IsP3Feasible G lam beta ↔ ∀ n m : Fin N, G.Adj n m → lam n = beta n m ∧ lam m = beta n m :=
  Iff.rfl

@[simp]
theorem isP3Feasible_iff {V0 : Type*} {F : RadialFeeder V0}
    {N T : ℕ} (G : SimpleGraph (Fin N)) (lam : Fin N → DualVec F T)
    (beta : Fin N → Fin N → DualVec F T) :
    IsP3Feasible G lam beta ↔ ∀ n m : Fin N, G.Adj n m → lam n = beta n m ∧ lam m = beta n m :=
  Iff.rfl

/-- Total consensus dual objective $\sum_{n=1}^N (\varphi_n(\lambda_n) + \frac{1}{N}
\lambda_n^\top w)$ (`eq:p3.1`). -/
noncomputable def p3Objective {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (lam : Fin N → DualVec F T) : EReal :=
  ∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n (lam n)

theorem p3Objective_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) :
    p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price = fun lam ↦
      ∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n (lam n) := by
  rfl

@[simp, grind =]
theorem p3Objective_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (lam : Fin N → DualVec F T) :
    p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lam =
      ∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n (lam n) := by
  rfl

/-- Global optimality for consensus dual problem `(P3)` (`eq:EVmodel_Dual`). -/
def IsP3Optimal {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) (lamStar : Fin N → DualVec F T)
    (betaStar : Fin N → Fin N → DualVec F T) : Prop :=
  IsP3Feasible G lamStar betaStar ∧
    ∀ (lam : Fin N → DualVec F T) (beta : Fin N → Fin N → DualVec F T),
      IsP3Feasible G lam beta →
        p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lamStar ≤
          p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lam

theorem isP3Optimal_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) (lamStar : Fin N → DualVec F T)
    (betaStar : Fin N → Fin N → DualVec F T) :
    IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G lamStar betaStar ↔
      IsP3Feasible G lamStar betaStar ∧
        ∀ (lam : Fin N → DualVec F T) (beta : Fin N → Fin N → DualVec F T),
          IsP3Feasible G lam beta →
            p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lamStar ≤
              p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lam :=
  Iff.rfl

@[simp]
theorem isP3Optimal_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) (lamStar : Fin N → DualVec F T)
    (betaStar : Fin N → Fin N → DualVec F T) :
    IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G lamStar betaStar ↔
      IsP3Feasible G lamStar betaStar ∧
        ∀ (lam : Fin N → DualVec F T) (beta : Fin N → Fin N → DualVec F T),
          IsP3Feasible G lam beta →
            p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lamStar ≤
              p3Objective F supplyOf T ev Δ v0 pBase qBase vMin vMax price lam :=
  Iff.rfl

/-- Under Assumption 1 (`G.Connected`), `(P3)` feasibility enforces global consensus across all
customers. -/
theorem isP3Feasible_iff_const_of_connected {V0 : Type*}
    {F : RadialFeeder V0} {N T : ℕ} {G : SimpleGraph (Fin N)} (hconn : G.Connected)
    (lam : Fin N → DualVec F T) :
    (∃ beta : Fin N → Fin N → DualVec F T, IsP3Feasible G lam beta) ↔
      ∃ lamBar : DualVec F T, ∀ n : Fin N, lam n = lamBar := by
  constructor
  · rintro ⟨beta, hbeta⟩
    obtain ⟨n₀⟩ := hconn.nonempty
    refine ⟨lam n₀, fun n ↦ ?_⟩
    obtain ⟨w⟩ := hconn n n₀
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨h1, h2⟩ := hbeta _ _ hadj
      exact (h1.trans h2.symm).trans ih
  · rintro ⟨lamBar, hconst⟩
    refine ⟨fun _ _ ↦ lamBar, fun n m _ ↦ ⟨hconst n, hconst m⟩⟩

/-- Under Assumption 1 (`G.Connected`), optimality in `(P3)` is equivalent to consensus
optimality `Optimization.IsConsensusMin` of `dualNodeObj`. -/
theorem isP3Optimal_iff_isConsensusMin {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) (lamStar : Fin N → DualVec F T) :
    (∃ betaStar, IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G lamStar betaStar) ↔
      ∃ lamBar : DualVec F T, (∀ n, lamStar n = lamBar) ∧
        Optimization.IsConsensusMin
          (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamBar := by
  constructor
  · rintro ⟨betaStar, hfeas, hopt⟩
    obtain ⟨lamBar, hconst⟩ :=
      (isP3Feasible_iff_const_of_connected hconn lamStar).mp ⟨betaStar, hfeas⟩
    refine ⟨lamBar, hconst, (Optimization.isConsensusMin_iff _ _).mpr fun z ↦ ?_⟩
    have hle := hopt (fun _ ↦ z) (fun _ _ ↦ z) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    simp only [p3Objective_apply, hconst] at hle
    exact hle
  · rintro ⟨lamBar, hconst, hmin⟩
    refine ⟨fun _ _ ↦ lamBar, fun n m _ ↦ ⟨hconst n, hconst m⟩, fun lam beta hbeta ↦ ?_⟩
    obtain ⟨z, hz⟩ := (isP3Feasible_iff_const_of_connected hconn lam).mp ⟨beta, hbeta⟩
    simp only [p3Objective_apply, hconst, hz]
    exact (Optimization.isConsensusMin_iff _ _).mp hmin z

end DualConsensusP3

end Papers.arxiv_2207_12664
