module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.LogBarrierObjective
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.WeakConvexity

import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Bases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2209_10575.BasicExistence
import Papers.arxiv_2209_10575.LikelihoodDerivatives
import Papers.arxiv_2209_10575.RelaxationExistence

/-!
# Consistency of the Log-Barrier Formulation as $\mu \to 0^+$

Formalization under standard Lean axioms of the repaired Theorem 5 (`\label{thm:mu consistency}`)
from Section 5.2 of Aravkin, Burke, Sholokhov, and Zheng (`arXiv:2209.10575v1`), together with an
explicit counterexample showing that lower semicontinuity of $R$ alone does not suffice.

## Main declarations

- `exists_minOn_logBarrierLme_of_continuousOn`: existence of finite-valued global minimizers for
  `logBarrierLmeObj` when $R$ is 1-coercive, continuous on $\mathcal{C}$, and proper on
  $\mathcal{C}$.
- `mu_consistency`: repaired Theorem 5 (`\label{thm:mu consistency}`) as $\mu_k \to 0^+$.
- `mu_consistency_monotone_of_strictAnti`: monotonicity of $\sum \ln((x^k)_i)$ and
  $\mathcal{L}(x^k) + R(x^k)$ for strictly decreasing $\mu_k$.
- `not_mu_consistency_of_lowerSemicontinuous`: concrete LME counterexample (`m = p = q = 1`)
  showing Theorem 5 fails when $R$ is only lower semicontinuous.
- `exists_consistency_witness`: nontrivial (`m = p = q = 2`) non-vacuity witness.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v1`), Section 5.2
(`\label{ssec:existence and consistency}`): Theorem 5 (`\label{thm:mu consistency}`).

## Formalization notes

- In Theorem 5 (`\label{thm:mu consistency}`) of `arXiv:2209.10575v1`, the proof assumes
  continuity of $\mathcal{L} + R + \delta_{\mathcal{C}}$ on $\mathbb{R}^p \times
  \mathbb{R}_+^q$ while the theorem statement only assumes lower semicontinuity of $R$. Under
  mere lower semicontinuity, minimizers of the $\mu_k$-barrier problems can converge to a
  non-minimizer of the $\mu = 0$ problem (`not_mu_consistency_of_lowerSemicontinuous`); adding
  `ContinuousOn R (nonnegCone p q)` and properness on `nonnegCone p q` repairs the theorem
  (`mu_consistency`).
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology ComplexOrder

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Private Algebraic and Continuity Helpers -/

private lemma sum_le_card_mul_norm_of_nonneg {q : ℕ} {γ : Euc q} (hγ : ∀ i, 0 ≤ γ i) :
    ∑ i, γ i ≤ (q : ℝ) * ‖γ‖ := by
  calc
    ∑ i : Fin q, γ i ≤ ∑ _i : Fin q, ‖γ‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_of_nonneg (hγ i)] using PiLp.norm_apply_le γ i
    _ = (q : ℝ) * ‖γ‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma real_log_barrier_linear_lower_bound {q : ℕ} {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    {γ : Euc q} (hγ : ∀ j, 0 < γ j) :
    (q : ℝ) * (μ * (1 + Real.log a)) - a * ∑ j : Fin q, γ j ≤
      -μ * ∑ j : Fin q, Real.log (γ j / μ) := by
  have hterm : ∀ j : Fin q, μ * (1 + Real.log a) - a * γ j ≤ -(μ * Real.log (γ j / μ)) :=
    fun j ↦ by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha (hγ j)) hμ)
      have hdiv : γ j / μ = (a * γ j / μ) / a := by field_simp [ha.ne']
      have h1 : Real.log (γ j / μ) ≤ a * γ j / μ - 1 - Real.log a := by
        rw [hdiv, Real.log_div (div_pos (mul_pos ha (hγ j)) hμ).ne' ha.ne']; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hμ.le
      have hcancel : μ * (a * γ j / μ - 1 - Real.log a) = a * γ j - μ * (1 + Real.log a) := by
        field_simp [hμ.ne']; ring
      linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  linarith

private lemma exists_minOn_lmeDiag_bound {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    ∃ B : ℝ, ∀ w : Euc p × Euc q, (∀ j, 0 ≤ w.2 j) →
      B ≤ lmeDiagNegLogLik n X Z Y Λ w.1 w.2 := by
  obtain ⟨wMin, -, hwMin⟩ := exists_minOn_lmeNegLogLik n X Z Y Λ hΛ
  refine ⟨lmeNegLogLik n X Z Y Λ wMin.1 wMin.2, fun w hw ↦ ?_⟩
  rw [lmeDiagNegLogLik_def]
  exact @hwMin (w.1, Matrix.diagonal w.2.ofLp) (Matrix.PosSemidef.diagonal hw)

private lemma rcone_props {p q : ℕ} {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_coer : IsOneCoercive R)
    (hR_cont : ContinuousOn R (nonnegCone p q)) :
    let Rcone : Euc p × Euc q → EReal :=
      fun w ↦ R w + VariationalAnalysis.charIndicator (nonnegCone p q) w
    (∀ w, Rcone w ≠ ⊥) ∧ LowerSemicontinuous Rcone ∧ IsOneCoercive Rcone := by
  intro Rcone
  have hbot : ∀ w, Rcone w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.mpr ⟨hR_bot w, VariationalAnalysis.charIndicator_ne_bot _ _⟩
  have hlsc : LowerSemicontinuous Rcone := by
    intro w₀ y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun w ↦ bot_lt_iff_ne_bot.mpr (hbot w)
    | top => exact absurd hy not_top_lt
    | coe c =>
      by_cases hw₀ : w₀ ∈ nonnegCone p q
      · have hy' : (c : EReal) < R w₀ := by
          simpa [Rcone, VariationalAnalysis.charIndicator_of_mem hw₀] using hy
        have hnhds : ∀ᶠ w in 𝓝 w₀, w ∈ nonnegCone p q → (c : EReal) < R w :=
          eventually_nhdsWithin_iff.mp
            ((hR_cont w₀ hw₀).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hy'))
        refine hnhds.mono fun w hw ↦ ?_
        by_cases hwc : w ∈ nonnegCone p q
        · simpa [Rcone, VariationalAnalysis.charIndicator_of_mem hwc] using hw hwc
        · change (c : EReal) < R w + VariationalAnalysis.charIndicator (nonnegCone p q) w
          rw [VariationalAnalysis.charIndicator_of_notMem hwc,
            EReal.add_top_of_ne_bot (hR_bot w)]
          exact EReal.coe_lt_top c
      · refine ((isClosed_nonnegCone p q).isOpen_compl.eventually_mem hw₀).mono fun w hw ↦ ?_
        change (c : EReal) < R w + VariationalAnalysis.charIndicator (nonnegCone p q) w
        rw [VariationalAnalysis.charIndicator_of_notMem hw, EReal.add_top_of_ne_bot (hR_bot w)]
        exact EReal.coe_lt_top c
  have hcoer : IsOneCoercive Rcone := by
    obtain ⟨α, hα, M, hM, htail⟩ := hR_coer
    exact ⟨α, hα, M, hM, fun w hw ↦
      (htail w hw).trans (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ w))⟩
  exact ⟨hbot, hlsc, hcoer⟩

private lemma exists_interior_proper_of_continuousOn {p q : ℕ}
    {R : Euc p × Euc q → EReal} (hR_cont : ContinuousOn R (nonnegCone p q))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) :
    ∃ w₁ ∈ nonnegCone p q, (∀ j, 0 < w₁.2 j) ∧ R w₁ ≠ ⊤ := by
  obtain ⟨w₀, hw₀_cone, hw₀_top⟩ := hR_proper
  let ones : Euc q := WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)
  let u : ℝ → Euc p × Euc q := fun ε ↦ (w₀.1, w₀.2 + ε • ones)
  have hu_cone : ∀ ε ∈ Set.Ioi (0 : ℝ), u ε ∈ nonnegCone p q := fun ε hε j ↦ by
    have hpos : 0 < ε := hε
    simpa [u, ones] using add_nonneg (hw₀_cone j) hpos.le
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hu_tend : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝[nonnegCone p q] w₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin hu_cone⟩
    have hu0 : u 0 = w₀ := by simp [u]
    simpa [hu0] using (hu_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR_tend : Tendsto (fun ε ↦ R (u ε)) (𝓝[>] (0 : ℝ)) (𝓝 (R w₀)) :=
    (hR_cont w₀ hw₀_cone).tendsto.comp hu_tend
  have hlt_top : ∀ᶠ ε in 𝓝[>] (0 : ℝ), R (u ε) < ⊤ :=
    hR_tend.eventually (isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hw₀_top))
  obtain ⟨ε, hε_lt, hε_pos⟩ := (hlt_top.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε_pos
  refine ⟨u ε, hu_cone ε hε, fun j ↦ ?_, hε_lt.ne⟩
  simpa [u, ones] using add_pos_of_nonneg_of_pos (hw₀_cone j) hε

/-! ### Theorem 5: Consistency as `μ → 0⁺` and LSC Counterexample -/

section MuConsistency

/-- Existence of finite-valued global minimizers for `\eqref{eq:log-barrier problem}` for all
`ν ≥ 0` when `R` is continuous and proper on `nonnegCone p q` and `1`-coercive. -/
theorem exists_minOn_logBarrierLme_of_continuousOn {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_coer : IsOneCoercive R)
    (hR_cont : ContinuousOn R (nonnegCone p q))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ xStar ∈ nonnegCone p q, (0 < ν → ∀ j, 0 < xStar.2 j) ∧
      logBarrierLmeObj n X Z Y Λ R ν xStar ≠ ⊤ ∧
      IsMinOn (logBarrierLmeObj n X Z Y Λ R ν) Set.univ xStar := by
  let Rcone : Euc p × Euc q → EReal :=
    fun w ↦ R w + VariationalAnalysis.charIndicator (nonnegCone p q) w
  obtain ⟨hRcone_bot, hRcone_lsc, hRcone_coer⟩ := rcone_props hR_bot hR_coer hR_cont
  obtain ⟨w₁, hw₁_cone, hw₁_pos, hw₁_top⟩ :=
    exists_interior_proper_of_continuousOn hR_cont hR_proper
  have hRcone_int : ∃ w₀ ∈ nonnegCone p q, (0 < ν → ∀ j, 0 < w₀.2 j) ∧ Rcone w₀ ≠ ⊤ :=
    ⟨w₁, hw₁_cone, fun _ ↦ hw₁_pos, by
      simpa [Rcone, VariationalAnalysis.charIndicator_of_mem hw₁_cone] using hw₁_top⟩
  have hobj_eq : logBarrierLmeObj n X Z Y Λ Rcone ν = logBarrierLmeObj n X Z Y Λ R ν := by
    ext x
    by_cases hx : x ∈ nonnegCone p q
    · simp [logBarrierLmeObj_def, regularizedLmeObj_def, Rcone,
        VariationalAnalysis.charIndicator_of_mem hx]
    · rw [logBarrierLmeObj_eq_top_of_notMem n X Z Y Λ hRcone_bot ν hx,
        logBarrierLmeObj_eq_top_of_notMem n X Z Y Λ hR_bot ν hx]
  obtain ⟨xStar, hx_cone, hx_pos, hx_top, hx_min, -⟩ :=
    exists_finite_minOn_logBarrierLme n X Z Y Λ hΛ hν hRcone_bot hRcone_lsc
      ⟨fun _ ↦ hRcone_coer.isLevelCompact hRcone_bot hRcone_lsc, fun _ ↦ hRcone_coer⟩ hRcone_int
  rw [hobj_eq] at hx_top hx_min
  exact ⟨xStar, hx_cone, hx_pos, hx_top, hx_min⟩

/-- **Theorem 5 (Repaired Consistency as $\mu \to 0^+$)**: assuming $R$ is 1-coercive,
continuous on $\mathcal{C}$, and proper on $\mathcal{C}$, any sequence $\{x^k\}$ of global
minimizers of the $\mu_k$-log-barrier problems ($\mu_k > 0$, $\mu_k \to 0$) satisfies
$x^k \in \mathbb{R}^p \times \mathbb{R}_{++}^q$, is bounded, admits a cluster point, and
every cluster point $\bar x$ belongs to $\mathcal{C}$ and minimizes the $\mu = 0$ regularized
LME objective `\eqref{eq:vs_lme}` globally. -/
theorem mu_consistency {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_coer : IsOneCoercive R)
    (hR_cont : ContinuousOn R (nonnegCone p q))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {x : ℕ → Euc p × Euc q}
    (hx_min : ∀ k, IsMinOn (logBarrierLmeObj n X Z Y Λ R (μ k)) Set.univ (x k)) :
    (∀ k, x k ∈ nonnegCone p q ∧ (∀ j, 0 < (x k).2 j) ∧
        logBarrierLmeObj n X Z Y Λ R (μ k) (x k) ≠ ⊤) ∧
      Bornology.IsBounded (Set.range x) ∧
      (∃ xBar, MapClusterPt xBar atTop x) ∧
      ∀ xBar, MapClusterPt xBar atTop x →
        xBar ∈ nonnegCone p q ∧ IsMinOn (regularizedLmeObj n X Z Y Λ R) Set.univ xBar := by
  let Rcone : Euc p × Euc q → EReal :=
    fun w ↦ R w + VariationalAnalysis.charIndicator (nonnegCone p q) w
  obtain ⟨hRcone_bot, hRcone_lsc, hRcone_coer⟩ := rcone_props hR_bot hR_coer hR_cont
  obtain ⟨w₁, hw₁_cone, hw₁_pos, hw₁_top⟩ :=
    exists_interior_proper_of_continuousOn hR_cont hR_proper
  have hbar_tend : ∀ v : Euc p × Euc q, (∀ j, 0 < v.2 j) →
      Tendsto (fun k ↦ -μ k * ∑ j : Fin q, Real.log (v.2 j / μ k)) atTop (𝓝 0) := fun v hv ↦ by
    have hrew : (fun k ↦ -μ k * ∑ j : Fin q, Real.log (v.2 j / μ k)) =
        fun k ↦ ∑ j : Fin q, (μ k * Real.log (μ k) - μ k * Real.log (v.2 j)) := by
      ext k; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.log_div (hv j).ne' (hμ_pos k).ne']; ring
    have hterm : ∀ j : Fin q,
        Tendsto (fun k ↦ μ k * Real.log (μ k) - μ k * Real.log (v.2 j)) atTop (𝓝 0) :=
      fun j ↦ by
        have h1 : Tendsto (fun k ↦ μ k * Real.log (μ k)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mul] using
            Real.continuous_mul_log.continuousAt.tendsto.comp hμ_lim
        have h2 : Tendsto (fun k ↦ μ k * Real.log (v.2 j)) atTop (𝓝 0) := by
          simpa only [zero_mul] using hμ_lim.mul_const (Real.log (v.2 j))
        simpa only [sub_zero] using h1.sub h2
    rw [hrew]
    suffices ∀ s : Finset (Fin q),
        Tendsto (fun k ↦ ∑ j ∈ s, (μ k * Real.log (μ k) - μ k * Real.log (v.2 j)))
          atTop (𝓝 0)
      from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hterm a).add ih
  have hw₁_tend : Tendsto (fun k ↦ lmeDiagNegLogLik n X Z Y Λ w₁.1 w₁.2 +
      (-μ k * ∑ j : Fin q, Real.log (w₁.2 j / μ k)) + (R w₁).toReal) atTop
      (𝓝 (lmeDiagNegLogLik n X Z Y Λ w₁.1 w₁.2 + 0 + (R w₁).toReal)) :=
    (tendsto_const_nhds.add (hbar_tend w₁ hw₁_pos)).add tendsto_const_nhds
  obtain ⟨C₀, hC₀⟩ := hw₁_tend.isBoundedUnder_le
  rw [Filter.eventually_map] at hC₀
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC₀
  let Cmax : ℝ := max C₀
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩ fun k ↦
      lmeDiagNegLogLik n X Z Y Λ w₁.1 w₁.2 + (-μ k * ∑ j : Fin q, Real.log (w₁.2 j / μ k)) +
        (R w₁).toReal)
  have hCmax : ∀ k, (logBarrierLmeObj n X Z Y Λ R (μ k) w₁) ≤ (Cmax : EReal) := fun k ↦ by
    rw [logBarrierLmeObj_eq_coe_of_pos n X Z Y Λ (hμ_pos k) hw₁_pos (hR_bot w₁) hw₁_top,
      EReal.coe_le_coe_iff]
    by_cases hkN : N ≤ k
    · exact (hN k hkN).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun j ↦ lmeDiagNegLogLik n X Z Y Λ w₁.1 w₁.2 +
        (-μ j * ∑ i : Fin q, Real.log (w₁.2 i / μ j)) + (R w₁).toReal)
        (Finset.mem_range.2 (Nat.lt_succ_of_lt (lt_of_not_ge hkN)))).trans (le_max_right _ _)
  have hx_props : ∀ k, x k ∈ nonnegCone p q ∧ (∀ j, 0 < (x k).2 j) ∧
      logBarrierLmeObj n X Z Y Λ R (μ k) (x k) ≠ ⊤ := fun k ↦ by
    have hnt := ne_top_of_le_ne_top (EReal.coe_ne_top Cmax)
      ((hx_min k (Set.mem_univ w₁)).trans (hCmax k))
    have hpos : ∀ j, 0 < (x k).2 j := by
      by_contra hnot
      exact hnt (logBarrierLmeObj_eq_top_of_pos_not_pos n X Z Y Λ hR_bot (hμ_pos k) hnot)
    exact ⟨fun j ↦ (hpos j).le, hpos, hnt⟩
  obtain ⟨B, hB_le⟩ := exists_minOn_lmeDiag_bound n X Z Y Λ hΛ
  obtain ⟨α, hα, b, hR_lin⟩ := hRcone_coer.linear_lower_bound hRcone_bot hRcone_lsc
  let Q : ℝ := (q : ℝ) + 1
  have hQ_pos : 0 < Q := by positivity
  let a : ℝ := α / (2 * Q)
  have ha : 0 < a := div_pos hα (by positivity)
  obtain ⟨μmax, hμmax⟩ := hμ_lim.isBoundedUnder_le
  rw [Filter.eventually_map] at hμmax
  obtain ⟨Nμ, hNμ⟩ := Filter.eventually_atTop.1 hμmax
  let μbd : ℝ := max μmax
    ((Finset.range (Nμ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩ μ)
  have hμbd : ∀ k, μ k ≤ μbd := fun k ↦ by
    by_cases hk : Nμ ≤ k
    · exact (hNμ k hk).trans (le_max_left _ _)
    · exact (Finset.le_sup' μ (Finset.mem_range.2 (Nat.lt_succ_of_lt (lt_of_not_ge hk)))).trans
        (le_max_right _ _)
  let K₀ : ℝ := B - (q : ℝ) * μbd * |1 + Real.log a| + b
  let Rbd : ℝ := max 0 (2 * (Cmax - K₀) / α)
  have hx_bdd_ball : ∀ k, x k ∈ Metric.closedBall (0 : Euc p × Euc q) Rbd := fun k ↦ by
    obtain ⟨hx_cone, hx_pos, hx_top⟩ := hx_props k
    have hRx_top : R (x k) ≠ ⊤ := fun htop ↦ hx_top <| by
      rw [logBarrierLmeObj_def, regularizedLmeObj_def, htop,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _),
        EReal.top_add_of_ne_bot (logBarrier_ne_bot q (μ k) _)]
    have hle := (hx_min k (Set.mem_univ w₁)).trans (hCmax k)
    rw [logBarrierLmeObj_eq_coe_of_pos n X Z Y Λ (hμ_pos k) hx_pos (hR_bot _) hRx_top,
      EReal.coe_le_coe_iff] at hle
    have hRx_lin : α * ‖x k‖ + b ≤ (R (x k)).toReal := by
      have h := hR_lin (x k)
      simp only [VariationalAnalysis.charIndicator_of_mem hx_cone, add_zero] at h
      rwa [← EReal.coe_toReal hRx_top (hR_bot _), EReal.coe_le_coe_iff] at h
    have hsum_le : a * ∑ j : Fin q, (x k).2 j ≤ (α / 2) * ‖x k‖ := by
      have h1 := sum_le_card_mul_norm_of_nonneg fun j ↦ (hx_pos j).le
      have hnorm2 : ‖(x k).2‖ ≤ ‖x k‖ :=
        (le_max_right ‖(x k).1‖ ‖(x k).2‖).trans_eq (Prod.norm_def (x k)).symm
      have h2 : (q : ℝ) * ‖(x k).2‖ ≤ Q * ‖x k‖ :=
        mul_le_mul (by dsimp [Q]; linarith) hnorm2 (norm_nonneg _) hQ_pos.le
      have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) ha.le
      have hcancel : a * (Q * ‖x k‖) = (α / 2) * ‖x k‖ := by
        dsimp [a]; field_simp [hQ_pos.ne']
      rwa [hcancel] at hmul
    have hbar_lb : -(q : ℝ) * μbd * |1 + Real.log a| - (α / 2) * ‖x k‖ ≤
        -μ k * ∑ j : Fin q, Real.log ((x k).2 j / μ k) := by
      have h1 := real_log_barrier_linear_lower_bound (hμ_pos k) ha hx_pos
      have h2 : -(μbd * |1 + Real.log a|) ≤ μ k * (1 + Real.log a) := by
        have h3 : -(μ k * |1 + Real.log a|) ≤ μ k * (1 + Real.log a) := by
          nlinarith [neg_abs_le (1 + Real.log a), (hμ_pos k).le]
        linarith [mul_le_mul_of_nonneg_right (hμbd k) (abs_nonneg (1 + Real.log a))]
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q)]
    have hB := hB_le (x k) hx_cone
    have hnorm : (α / 2) * ‖x k‖ ≤ Cmax - K₀ := by dsimp [K₀]; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((le_div_iff₀ hα).mpr (by linarith)).trans (le_max_right 0 _)
  have hex_clust : ∃ xBar, MapClusterPt xBar atTop x := by
    obtain ⟨xBar, -, hxBar⟩ := (isCompact_closedBall (0 : Euc p × Euc q) Rbd).exists_mapClusterPt
      (f := (atTop : Filter ℕ)) (u := x)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hx_bdd_ball))
    exact ⟨xBar, hxBar⟩
  refine ⟨hx_props, (isCompact_closedBall (0 : Euc p × Euc q) Rbd).isBounded.subset
    (Set.range_subset_iff.mpr hx_bdd_ball), hex_clust, fun xBar hcl ↦ ?_⟩
  obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hcl.tendsto_subseq
  have hxBar_cone : xBar ∈ nonnegCone p q :=
    (isClosed_nonnegCone p q).mem_of_tendsto hψ_tend
      (Filter.Eventually.of_forall fun j ↦ (hx_props (ψ j)).1)
  refine ⟨hxBar_cone, fun u _ ↦ ?_⟩
  change regularizedLmeObj n X Z Y Λ R xBar ≤ regularizedLmeObj n X Z Y Λ R u
  by_cases hu_cone : u ∈ nonnegCone p q
  · by_cases hu_top : R u = ⊤
    · conv_rhs => rw [regularizedLmeObj_def, hu_top,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
      exact le_top
    have hint_le : ∀ v ∈ nonnegCone p q, (∀ i, 0 < v.2 i) → R v ≠ ⊤ →
        regularizedLmeObj n X Z Y Λ R xBar ≤ regularizedLmeObj n X Z Y Λ R v := by
      intro v hv_cone hv_pos hv_top
      let g : (Euc p × Euc q) × ℝ → EReal := fun p ↦
        ((lmeDiagNegLogLik n X Z Y Λ p.1.1 p.1.2 : ℝ) : EReal) + Rcone p.1 +
          negLogPerspective q p.1.2 p.2
      have hg_lsc : LowerSemicontinuousAt g (xBar, 0) := by
        have hcont_L0 : ContinuousAt (fun p : (Euc p × Euc q) × ℝ ↦
            lmeDiagNegLogLik n X Z Y Λ p.1.1 p.1.2) (xBar, (0 : ℝ)) :=
          ContinuousAt.comp (g := fun w : Euc p × Euc q ↦ lmeDiagNegLogLik n X Z Y Λ w.1 w.2)
            ((contDiffOn_lmeDiagNegLogLik (r := 0) n X Z Y Λ).continuousOn.continuousAt
              ((isOpen_lmePosDefDomain n Z Λ).mem_nhds
                (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hxBar_cone)))
            (continuousAt_fst (p := (xBar, (0 : ℝ))))
        have hcont_L : ContinuousAt (fun p : (Euc p × Euc q) × ℝ ↦
            ((lmeDiagNegLogLik n X Z Y Λ p.1.1 p.1.2 : ℝ) : EReal)) (xBar, (0 : ℝ)) :=
          continuous_coe_real_ereal.continuousAt.comp hcont_L0
        have hlsc_R : LowerSemicontinuousAt (fun p : (Euc p × Euc q) × ℝ ↦ Rcone p.1)
            (xBar, (0 : ℝ)) :=
          (hRcone_lsc.comp continuous_fst).lowerSemicontinuousAt (xBar, 0)
        have hlsc_B := (lowerSemicontinuous_negLogPerspective.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).lowerSemicontinuousAt
          (xBar, 0)
        have hRxBar_bot : Rcone xBar ≠ ⊥ := hRcone_bot xBar
        have hlsc_LR := hcont_L.lowerSemicontinuousAt.add' hlsc_R
          (EReal.continuousAt_add (.inr hRxBar_bot) (.inl (EReal.coe_ne_bot _)))
        have hLR_bot : ((lmeDiagNegLogLik n X Z Y Λ xBar.1 xBar.2 : ℝ) : EReal) +
            Rcone xBar ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hRxBar_bot⟩
        exact hlsc_LR.add' hlsc_B
          (EReal.continuousAt_add (.inr (negLogPerspective_ne_bot q xBar.2 0)) (.inl hLR_bot))
      have hg_xBar : g (xBar, 0) = regularizedLmeObj n X Z Y Λ R xBar := by
        dsimp [g, Rcone]
        rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hxBar_cone, add_zero,
          negLogPerspective_zero,
          VariationalAnalysis.charIndicator_of_mem (show xBar.2 ∈ {γ : Euc q | ∀ j, 0 ≤ γ j} from
            hxBar_cone),
          add_zero]
      have hg_seq : ∀ j, g (x (ψ j), μ (ψ j)) ≤
          regularizedLmeObj n X Z Y Λ R v +
            ((-μ (ψ j) * ∑ i : Fin q, Real.log (v.2 i / μ (ψ j)) : ℝ) : EReal) := fun j ↦ by
        have hg_eq : g (x (ψ j), μ (ψ j)) = logBarrierLmeObj n X Z Y Λ R (μ (ψ j)) (x (ψ j)) := by
          dsimp [g, Rcone]
          rw [logBarrierLmeObj_def, regularizedLmeObj_def,
            VariationalAnalysis.charIndicator_of_mem (hx_props (ψ j)).1, logBarrier_def]
          simp only [add_zero]
        have hv_eq : regularizedLmeObj n X Z Y Λ R v +
            ((-μ (ψ j) * ∑ i : Fin q, Real.log (v.2 i / μ (ψ j)) : ℝ) : EReal) =
            logBarrierLmeObj n X Z Y Λ R (μ (ψ j)) v := by
          rw [logBarrierLmeObj_def, logBarrier_of_pos (hμ_pos (ψ j)) hv_pos]
        rw [hg_eq, hv_eq]; exact hx_min (ψ j) (Set.mem_univ v)
      have hv_val : regularizedLmeObj n X Z Y Λ R v =
          ((lmeDiagNegLogLik n X Z Y Λ v.1 v.2 + (R v).toReal : ℝ) : EReal) := by
        rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hv_cone, add_zero,
          EReal.coe_add, EReal.coe_toReal hv_top (hR_bot v)]
      set rv : ℝ := lmeDiagNegLogLik n X Z Y Λ v.1 v.2 + (R v).toReal
      by_contra! hgt
      rw [← hg_xBar, hv_val] at hgt
      obtain ⟨c, hrc, hcg⟩ : ∃ c : ℝ, rv < c ∧ (c : EReal) < g (xBar, 0) := by
        cases hgx : g (xBar, 0) using EReal.rec with
        | bot =>
          exact absurd hgx (EReal.add_ne_bot_iff.mpr
            ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hRcone_bot xBar⟩,
              negLogPerspective_ne_bot q xBar.2 0⟩)
        | top => exact ⟨rv + 1, lt_add_one rv, EReal.coe_lt_top _⟩
        | coe rb =>
          rw [hgx, EReal.coe_lt_coe_iff] at hgt
          exact ⟨(rv + rb) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
      have hev_gt := (hψ_tend.prodMk_nhds (hμ_lim.comp hψ_mono.tendsto_atTop)).eventually
        (hg_lsc (c : EReal) hcg)
      have hrv_tend :
          Tendsto (fun j ↦ rv + (-μ (ψ j) * ∑ i : Fin q, Real.log (v.2 i / μ (ψ j))))
            atTop (𝓝 rv) := by
        simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := rv)).add
          ((hbar_tend v hv_pos).comp hψ_mono.tendsto_atTop)
      have hev_lt : ∀ᶠ j in atTop,
          rv + (-μ (ψ j) * ∑ i : Fin q, Real.log (v.2 i / μ (ψ j))) < c :=
        hrv_tend.eventually (Iio_mem_nhds hrc)
      obtain ⟨j, hj1, hj2⟩ := (hev_gt.and hev_lt).exists
      have hlt : (c : EReal) <
          regularizedLmeObj n X Z Y Λ R v +
            ((-μ (ψ j) * ∑ i : Fin q, Real.log (v.2 i / μ (ψ j)) : ℝ) : EReal) :=
        lt_of_lt_of_le hj1 (hg_seq j)
      exact lt_irrefl _ (lt_trans hlt (by
        rw [hv_val, ← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hj2))
    let ones : Euc q := WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)
    let v : ℕ → Euc p × Euc q := fun k ↦ (u.1, u.2 + (1 / ((k : ℝ) + 1)) • ones)
    have hv_cone : ∀ k, v k ∈ nonnegCone p q := fun k j ↦ by
      have hpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      simpa [v, ones] using add_nonneg (hu_cone j) hpos.le
    have hv_pos : ∀ k j, 0 < (v k).2 j := fun k j ↦ by
      have hpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      simpa [v, ones] using add_pos_of_nonneg_of_pos (hu_cone j) hpos
    have hv_tend : Tendsto v atTop (𝓝 u) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • ones) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ones
        rw [zero_smul] at h
        exact h
      have h2 : Tendsto (fun k : ℕ ↦ u.2 + (1 / ((k : ℝ) + 1)) • ones) atTop (𝓝 u.2) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := u.2)).add h1
      simpa only [v, one_div] using (tendsto_const_nhds (x := u.1)).prodMk_nhds h2
    have hv_nhds : Tendsto v atTop (𝓝[nonnegCone p q] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv_tend, Filter.Eventually.of_forall hv_cone⟩
    have hR_tend := (hR_cont u hu_cone).tendsto.comp hv_nhds
    have hL_tend := EReal.tendsto_coe.2
      ((continuousOn_lmeDiagNegLogLik n X Z Y Λ hΛ u hu_cone).tendsto.comp hv_nhds)
    have hobj_tend : Tendsto (fun k ↦ regularizedLmeObj n X Z Y Λ R (v k)) atTop
        (𝓝 (regularizedLmeObj n X Z Y Λ R u)) := by
      have hrew_v : ∀ k, regularizedLmeObj n X Z Y Λ R (v k) =
          ((lmeDiagNegLogLik n X Z Y Λ (v k).1 (v k).2 : ℝ) : EReal) + R (v k) := fun k ↦ by
        rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem (hv_cone k), add_zero]
      have hrew_u : regularizedLmeObj n X Z Y Λ R u =
          ((lmeDiagNegLogLik n X Z Y Λ u.1 u.2 : ℝ) : EReal) + R u := by
        rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hu_cone, add_zero]
      simp_rw [hrew_v, hrew_u]
      exact (EReal.continuousAt_add (.inr (hR_bot u)) (.inl (EReal.coe_ne_bot _))).tendsto.comp
        (hL_tend.prodMk_nhds hR_tend)
    have hev_le : ∀ᶠ k in atTop,
        regularizedLmeObj n X Z Y Λ R xBar ≤ regularizedLmeObj n X Z Y Λ R (v k) :=
      ((hR_tend.eventually (isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hu_top))).mono fun k hk ↦
        hk.ne).mono fun k hk ↦ hint_le (v k) (hv_cone k) (hv_pos k) hk
    exact ge_of_tendsto hobj_tend hev_le
  · conv_rhs => rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_notMem hu_cone,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot u⟩)]
    exact le_top

/-- Monotonicity corollary for Theorem 5 when `μ` is strictly decreasing: both
$k \mapsto \sum_{i=1}^q \ln((x^k)_i)$ and $k \mapsto (\mathcal{L}(x^k) + R(x^k))$ are
antitone. -/
theorem mu_consistency_monotone_of_strictAnti {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (hR_cont : ContinuousOn R (nonnegCone p q))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_anti : StrictAnti μ)
    {x : ℕ → Euc p × Euc q}
    (hx_min : ∀ k, IsMinOn (logBarrierLmeObj n X Z Y Λ R (μ k)) Set.univ (x k)) :
    Antitone (fun k ↦ ∑ i : Fin q, Real.log ((x k).2 i)) ∧
      Antitone (fun k ↦ (regularizedLmeObj n X Z Y Λ R (x k)).toReal) := by
  obtain ⟨w₁, hw₁_cone, hw₁_pos, hw₁_top⟩ :=
    exists_interior_proper_of_continuousOn hR_cont hR_proper
  have hx_props : ∀ k, x k ∈ nonnegCone p q ∧ (∀ j, 0 < (x k).2 j) ∧ R (x k) ≠ ⊤ := fun k ↦ by
    have hnt := ne_top_of_le_ne_top (EReal.coe_ne_top _) ((hx_min k (Set.mem_univ w₁)).trans_eq
      (logBarrierLmeObj_eq_coe_of_pos n X Z Y Λ (hμ_pos k) hw₁_pos (hR_bot w₁) hw₁_top))
    have hpos : ∀ j, 0 < (x k).2 j := by
      by_contra hnot
      exact hnt (logBarrierLmeObj_eq_top_of_pos_not_pos n X Z Y Λ hR_bot (hμ_pos k) hnot)
    have hRx : R (x k) ≠ ⊤ := fun htop ↦ hnt <| by
      rw [logBarrierLmeObj_def, regularizedLmeObj_def, htop,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _),
        EReal.top_add_of_ne_bot (logBarrier_ne_bot q (μ k) _)]
    exact ⟨fun j ↦ (hpos j).le, hpos, hRx⟩
  let t : ℕ → ℝ := fun k ↦ (regularizedLmeObj n X Z Y Λ R (x k)).toReal
  let s : ℕ → ℝ := fun k ↦ ∑ i : Fin q, Real.log ((x k).2 i)
  have ht_eq : ∀ k, (t k : EReal) = regularizedLmeObj n X Z Y Λ R (x k) := fun k ↦ by
    obtain ⟨hc, -, hRx⟩ := hx_props k
    have hreg : regularizedLmeObj n X Z Y Λ R (x k) =
        ((lmeDiagNegLogLik n X Z Y Λ (x k).1 (x k).2 + (R (x k)).toReal : ℝ) : EReal) := by
      conv_lhs =>
        rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hc, add_zero,
          ← EReal.coe_toReal hRx (hR_bot _), ← EReal.coe_add]
    dsimp [t]; rw [hreg, EReal.toReal_coe]
  have hopt_ineq : ∀ k l, t k - μ k * s k ≤ t l - μ k * s l := fun k l ↦ by
    have h1 : logBarrierLmeObj n X Z Y Λ R (μ k) (x k) ≤
        logBarrierLmeObj n X Z Y Λ R (μ k) (x l) := hx_min k (Set.mem_univ (x l))
    have hlog_eq : ∀ m j, -μ m * ∑ i : Fin q, Real.log ((x j).2 i / μ m) =
        -μ m * s j + (q : ℝ) * μ m * Real.log (μ m) := fun m j ↦ by
      have hsum : ∑ i : Fin q, Real.log ((x j).2 i / μ m) =
          s j - (q : ℝ) * Real.log (μ m) := by
        dsimp [s]
        simp_rw [fun i ↦ Real.log_div ((hx_props j).2.1 i).ne' (hμ_pos m).ne',
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum]; ring
    have hval : ∀ j, logBarrierLmeObj n X Z Y Λ R (μ k) (x j) =
        ((t j + (-μ k * ∑ i : Fin q, Real.log ((x j).2 i / μ k)) : ℝ) : EReal) := fun j ↦ by
      rw [logBarrierLmeObj_def, ← ht_eq j, logBarrier_of_pos (hμ_pos k) (hx_props j).2.1,
        ← EReal.coe_add]
    rw [hval k, hval l, EReal.coe_le_coe_iff, hlog_eq k k, hlog_eq k l] at h1
    linarith
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
    have h1 := hopt_ineq k (k + 1); have h2 := hopt_ineq (k + 1) k
    have hdiff : 0 < μ k - μ (k + 1) := sub_pos.mpr (hμ_anti (Nat.lt_succ_self k))
    exact le_of_mul_le_mul_left (by linarith : (μ k - μ (k + 1)) * s (k + 1) ≤
      (μ k - μ (k + 1)) * s k) hdiff
  have ht_anti : Antitone t := antitone_nat_of_succ_le fun k ↦ by
    have h2 := hopt_ineq (k + 1) k
    have hmul := mul_le_mul_of_nonpos_left (hs_anti (Nat.le_succ k))
      (neg_nonpos.mpr (hμ_pos (k + 1)).le)
    linarith
  exact ⟨hs_anti, ht_anti⟩

/-- Counterexample on genuine LME carriers (`m = 1, p = 1, q = 1, n = [1], X = 0, Z = 0, Y = 0,
Λ = 1`) showing that Theorem 5 (`\label{thm:mu consistency}`) fails when `R` is only
lower semicontinuous (rather than continuous on `nonnegCone p q`): `x k = ((1), (μ k))`
uniquely minimizes `logBarrierLmeObj ... (μ k)` for `μ k = 1 / (k + 1)`, converges to
`((1), (0)) ∈ nonnegCone 1 1`, yet `((1), (0))` fails to minimize `regularizedLmeObj`. -/
theorem not_mu_consistency_of_lowerSemicontinuous :
    ∃ (n : Fin 1 → ℕ) (X : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ)
      (Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (R : Euc 1 × Euc 1 → EReal)
      (μ : ℕ → ℝ) (x : ℕ → Euc 1 × Euc 1) (xBar : Euc 1 × Euc 1),
      (∀ i, 0 < n i) ∧ (∀ i, (Λ i).PosDef) ∧ (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧
      LowerSemicontinuous R ∧ IsOneCoercive R ∧ (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧
      (∀ k, 0 < μ k) ∧ StrictAnti μ ∧ Tendsto μ atTop (𝓝 0) ∧
      (∀ k, IsMinOn (logBarrierLmeObj n X Z Y Λ R (μ k)) Set.univ (x k)) ∧
      (∀ k y, IsMinOn (logBarrierLmeObj n X Z Y Λ R (μ k)) Set.univ y → y = x k) ∧
      Tendsto x atTop (𝓝 xBar) ∧ MapClusterPt xBar atTop x ∧
      xBar ∈ nonnegCone 1 1 ∧ ¬ IsMinOn (regularizedLmeObj n X Z Y Λ R) Set.univ xBar := by
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let X : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 0
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 0
  let Y : ∀ i, Euc (n i) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  let g : Euc 1 × Euc 1 → ℝ := fun w ↦ 1 + |w.1 0 - 1| + |w.2 0|
  let R : Euc 1 × Euc 1 → EReal := fun w ↦ by
    classical exact if w = (0, 0) then 0 else (g w : EReal)
  have hR_zero : R (0, 0) = 0 := by classical simp [R]
  have hR_ne_zero : ∀ {w : Euc 1 × Euc 1}, w ≠ (0, 0) → R w = (g w : EReal) := by
    intro w hw; classical simp [R, hw]
  have hg_ge_one : ∀ w, 1 ≤ g w := fun w ↦ by
    dsimp [g]; linarith [abs_nonneg (w.1 0 - 1), abs_nonneg (w.2 0)]
  have hR_bot : ∀ w, R w ≠ ⊥ := fun w ↦ by
    by_cases hw : w = (0, 0) <;> [rw [hw, hR_zero]; rw [hR_ne_zero hw]] <;> exact EReal.coe_ne_bot _
  have hR_nn : ∀ w, 0 ≤ R w := fun w ↦ by
    by_cases hw : w = (0, 0)
    · rw [hw, hR_zero]
    · rw [hR_ne_zero hw, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [hg_ge_one w]
  have hR_lsc : LowerSemicontinuous R := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      rw [show R ⁻¹' Set.Iic ⊥ = ∅ from Set.eq_empty_of_forall_notMem fun w hw ↦
        hR_bot w (le_bot_iff.mp hw)]
      exact isClosed_empty
    | top => rw [show R ⁻¹' Set.Iic ⊤ = Set.univ from by ext; simp]; exact isClosed_univ
    | coe c =>
      by_cases hc : c < 0
      · rw [show R ⁻¹' Set.Iic (c : EReal) = ∅ from Set.eq_empty_of_forall_notMem fun w hw ↦
          not_le_of_gt ((EReal.coe_lt_coe_iff.2 hc).trans_le (hR_nn w)) hw]
        exact isClosed_empty
      · have hc_nn : 0 ≤ c := le_of_not_gt hc
        have hsplit : R ⁻¹' Set.Iic (c : EReal) = {(0, 0)} ∪ (g ⁻¹' Set.Iic c) := by
          ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · intro hw
            by_cases h0 : w = (0, 0)
            · exact .inl h0
            · rw [hR_ne_zero h0, EReal.coe_le_coe_iff] at hw; exact .inr hw
          · rintro (rfl | hgw)
            · rw [hR_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hc_nn
            · by_cases h0 : w = (0, 0)
              · rw [h0, hR_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hc_nn
              · rw [hR_ne_zero h0, EReal.coe_le_coe_iff]; exact hgw
        have hg_cont : Continuous g := by
          dsimp [g]
          have h1 : Continuous (fun w : Euc 1 × Euc 1 ↦ w.1 0) :=
            ((continuous_apply 0).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).comp continuous_fst
          have h2 : Continuous (fun w : Euc 1 × Euc 1 ↦ w.2 0) :=
            ((continuous_apply 0).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).comp continuous_snd
          exact (continuous_const.add (h1.sub continuous_const).abs).add h2.abs
        rw [hsplit]; exact isClosed_singleton.union (isClosed_Iic.preimage hg_cont)
  have hR_coer : IsOneCoercive R := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun w hw ↦ ?_⟩
    have hw_ne : w ≠ (0, 0) := fun h0 ↦ by simp [h0] at hw; linarith
    rw [hR_ne_zero hw_ne, EReal.coe_le_coe_iff, one_mul]
    have hnorm_1 : ∀ v : Euc 1, ‖v‖ = |v 0| := fun v ↦ by
      have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hsqrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hsqrt
    rw [Prod.norm_def, hnorm_1 w.1, hnorm_1 w.2]
    have h1 : |w.1 0| ≤ 1 + |w.1 0 - 1| := by
      calc |w.1 0| = |(w.1 0 - 1) + 1| := by ring_nf
        _ ≤ |w.1 0 - 1| + |1| := abs_add_le _ _
        _ = 1 + |w.1 0 - 1| := by rw [abs_one, add_comm]
    exact max_le (by dsimp [g]; linarith [abs_nonneg (w.2 0)])
      (by dsimp [g]; linarith [abs_nonneg (w.1 0 - 1)])
  have hL_zero : ∀ β γ : Euc 1, lmeDiagNegLogLik n X Z Y Λ β γ = 0 := fun β γ ↦ by
    rw [lmeDiagNegLogLik_def, lmeNegLogLik_def, Fin.sum_univ_one]
    have hΩ : omegaMat (Z 0) (Λ 0) (Matrix.diagonal γ.ofLp) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [omegaMat_def, Z, Λ, n]
    have hres : (Y 0).ofLp - X 0 *ᵥ β.ofLp = 0 := by ext j; simp [Y, X]
    rw [hΩ, hres, Matrix.det_one, Real.log_one, zero_dotProduct, add_zero, mul_zero]
  let μ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hμ_pos : ∀ k, 0 < μ k := fun k ↦ by dsimp [μ]; positivity
  have hμ_anti : StrictAnti μ := fun a b hab ↦
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1)
  have hμ_lim : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let oneVec : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let x : ℕ → Euc 1 × Euc 1 := fun k ↦ (oneVec, (μ k) • oneVec)
  let xBar : Euc 1 × Euc 1 := (oneVec, 0)
  have hxk_eval : ∀ k, logBarrierLmeObj n X Z Y Λ R (μ k) (x k) = ((1 + μ k : ℝ) : EReal) := by
    intro k
    have hpos : ∀ j : Fin 1, 0 < (x k).2 j := fun j ↦ by simpa [x, oneVec] using hμ_pos k
    have hxk_ne : x k ≠ (0, 0) := fun h0 ↦ by
      have := congrArg (fun p : Euc 1 × Euc 1 ↦ p.1 0) h0; simp [x, oneVec] at this
    rw [logBarrierLmeObj_eq_coe_of_pos n X Z Y Λ (hμ_pos k) hpos (hR_bot _)
      (by rw [hR_ne_zero hxk_ne]; exact EReal.coe_ne_top _), hL_zero, zero_add,
      hR_ne_zero hxk_ne, EReal.toReal_coe]
    have hx2 : (x k).2 0 = μ k := by simp [x, oneVec]
    rw [Fin.sum_univ_one, hx2, div_self (hμ_pos k).ne', Real.log_one, mul_zero, zero_add]
    congr 1; dsimp [g]; simp [x, oneVec, abs_of_pos (hμ_pos k)]
  have hmin_and_uniq : ∀ (k : ℕ) (y : Euc 1 × Euc 1),
      logBarrierLmeObj n X Z Y Λ R (μ k) (x k) ≤ logBarrierLmeObj n X Z Y Λ R (μ k) y ∧
      (logBarrierLmeObj n X Z Y Λ R (μ k) y ≤ logBarrierLmeObj n X Z Y Λ R (μ k) (x k) →
        y = x k) := by
    intro k y
    by_cases hy : ∀ j : Fin 1, 0 < y.2 j
    · have hy_ne : y ≠ (0, 0) := fun h0 ↦ by
        have := hy 0; rw [h0] at this; exact lt_irrefl 0 this
      have hy_val : logBarrierLmeObj n X Z Y Λ R (μ k) y =
          ((g y - μ k * Real.log (y.2 0 / μ k) : ℝ) : EReal) := by
        rw [logBarrierLmeObj_eq_coe_of_pos n X Z Y Λ (hμ_pos k) hy (hR_bot _)
          (by rw [hR_ne_zero hy_ne]; exact EReal.coe_ne_top _), hL_zero, zero_add,
          Fin.sum_univ_one, hR_ne_zero hy_ne, EReal.toReal_coe]
        congr 1; ring
      have hterm_ge : μ k ≤ y.2 0 - μ k * Real.log (y.2 0 / μ k) := by
        have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hy 0) (hμ_pos k))) (hμ_pos k).le
        have hcancel : μ k * (y.2 0 / μ k - 1) = y.2 0 - μ k := by field_simp [(hμ_pos k).ne']
        linarith
      have hgy_ge : 1 + μ k ≤ g y - μ k * Real.log (y.2 0 / μ k) := by
        dsimp [g]; rw [abs_of_pos (hy 0)]; linarith [abs_nonneg (y.1 0 - 1)]
      rw [hxk_eval k, hy_val, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      refine ⟨hgy_ge, fun hle ↦ ?_⟩
      have hy2_eq : y.2 0 = μ k := by
        by_contra hne
        have hdiv_ne : y.2 0 / μ k ≠ 1 := fun h1 ↦ hne (by
          calc y.2 0 = (y.2 0 / μ k) * μ k := by field_simp [(hμ_pos k).ne']
            _ = μ k := by rw [h1, one_mul])
        have hmul := mul_lt_mul_of_pos_left
          (Real.log_lt_sub_one_of_pos (div_pos (hy 0) (hμ_pos k)) hdiv_ne) (hμ_pos k)
        have hcancel : μ k * (y.2 0 / μ k - 1) = y.2 0 - μ k := by field_simp [(hμ_pos k).ne']
        dsimp [g] at hle; rw [abs_of_pos (hy 0)] at hle; linarith [abs_nonneg (y.1 0 - 1)]
      have hy1_eq : y.1 0 = 1 := by
        dsimp [g] at hle
        rw [hy2_eq, abs_of_pos (hμ_pos k), div_self (hμ_pos k).ne', Real.log_one, mul_zero,
          sub_zero] at hle
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
      ext j <;> fin_cases j
      · exact hy1_eq
      · simp [x, oneVec, hy2_eq]
    · rw [logBarrierLmeObj_eq_top_of_pos_not_pos n X Z Y Λ hR_bot (hμ_pos k) hy, hxk_eval k]
      exact ⟨le_top, fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _)⟩
  have hx_tend : Tendsto x atTop (𝓝 xBar) :=
    tendsto_const_nhds.prodMk_nhds (by simpa [xBar] using hμ_lim.smul_const oneVec)
  refine ⟨n, X, Z, Y, Λ, R, μ, x, xBar, fun _ ↦ Nat.one_pos, hΛ, hR_bot, hR_nn, hR_lsc, hR_coer,
    ⟨(0, 0), fun _ ↦ le_rfl, by rw [hR_zero]; exact EReal.coe_ne_top 0⟩,
    hμ_pos, hμ_anti, hμ_lim, fun k y _ ↦ (hmin_and_uniq k y).1,
    fun k y hy ↦ (hmin_and_uniq k y).2 (hy (Set.mem_univ (x k))),
    hx_tend, hx_tend.mapClusterPt, fun _ ↦ le_rfl, fun hmin ↦ ?_⟩
  have hle := hmin (Set.mem_univ (0, 0))
  have hxBar_ne : xBar ≠ (0, 0) := fun h0 ↦ by
    have := congrArg (fun p : Euc 1 × Euc 1 ↦ p.1 0) h0; simp [xBar, oneVec] at this
  have hval_xBar : regularizedLmeObj n X Z Y Λ R xBar = (1 : EReal) := by
    rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem (fun _ ↦ le_rfl),
      add_zero, hL_zero, EReal.coe_zero, zero_add, hR_ne_zero hxBar_ne]
    simp [g, xBar, oneVec]
  have hval_zero : regularizedLmeObj n X Z Y Λ R (0, 0) = 0 := by
    rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem (fun _ ↦ le_rfl),
      add_zero, hL_zero, EReal.coe_zero, zero_add, hR_zero]
  change regularizedLmeObj n X Z Y Λ R xBar ≤ regularizedLmeObj n X Z Y Λ R (0, 0) at hle
  rw [hval_xBar, hval_zero] at hle
  exact absurd hle (by simp)

end MuConsistency

/-! ### Non-Vacuity Witness -/

/-- Nontrivial (`m = 2, p = 2, q = 2`) non-vacuity witness with `R w = (‖w‖ : EReal)` showing
that all hypotheses of `eta_consistency`, `eta_consistency_monotone_sequences`,
`mu_consistency`, and `mu_consistency_monotone_of_strictAnti` are jointly satisfiable together
with global minimizer attainment for `logBarrierLmeObj` and `relaxedJointObj`. -/
theorem exists_consistency_witness :
    ∃ (n : Fin 2 → ℕ)
      (X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ)
      (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (R : Euc 2 × Euc 2 → EReal)
      (η μ : ℕ → ℝ) (z : ℕ → (Euc 2 × Euc 2) × (Euc 2 × Euc 2))
      (x : ℕ → Euc 2 × Euc 2),
      (∀ w, R w ≠ ⊥) ∧ LowerSemicontinuous R ∧ IsOneCoercive R ∧ IsLevelCompact R ∧
      ContinuousOn R (nonnegCone 2 2) ∧
      (∃ w₀ ∈ nonnegCone 2 2, (∀ j, 0 < w₀.2 j) ∧ R w₀ ≠ ⊤) ∧
      StrictMono η ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η 0 ∧
      Tendsto η atTop atTop ∧
      (∀ k, 0 < μ k) ∧ StrictAnti μ ∧ Tendsto μ atTop (𝓝 0) ∧
      (∀ k, IsMinOn (relaxedJointObj n X Z Y Λ R (η k) (μ 0)) Set.univ (z k)) ∧
      (∀ k, IsMinOn (logBarrierLmeObj n X Z Y Λ R (μ k)) Set.univ (x k)) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, Euc (n i) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  let R : Euc 2 × Euc 2 → EReal := fun w ↦ (‖w‖ : EReal)
  have hR_cont_all : Continuous R := continuous_coe_real_ereal.comp continuous_norm
  have hR_bot : ∀ w, R w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot ‖w‖
  have hR_lsc : LowerSemicontinuous R := hR_cont_all.lowerSemicontinuous
  have hR_coer : IsOneCoercive R := ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ by simp [R]⟩
  have hR_lc : IsLevelCompact R := hR_coer.isLevelCompact hR_bot hR_lsc
  let w₀ : Euc 2 × Euc 2 := (0, WithLp.toLp 2 fun _ ↦ 1)
  have hR_int : ∃ w₀ ∈ nonnegCone 2 2, (∀ j, 0 < w₀.2 j) ∧ R w₀ ≠ ⊤ :=
    ⟨w₀, fun _ ↦ zero_le_one, fun _ ↦ zero_lt_one, EReal.coe_ne_top _⟩
  let η₀ : ℝ := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) + 1
  let η : ℕ → ℝ := fun k ↦ η₀ + k
  let μ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη_mono : StrictMono η := fun a b hab ↦ by
    dsimp [η]; linarith [show (a : ℝ) < b from Nat.cast_lt.mpr hab]
  have hη_gt : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η 0 := by
    dsimp [η, η₀]; simp
  have hμ_pos : ∀ k, 0 < μ k := fun k ↦ by dsimp [μ]; positivity
  have hz_ex : ∀ k, ∃ zk, IsMinOn (relaxedJointObj n X Z Y Λ R (η k) (μ 0)) Set.univ zk := by
    intro k
    have hη_k : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η k :=
      hη_gt.trans_le (hη_mono.monotone (Nat.zero_le k))
    obtain ⟨zk, -, -, -, -, hmin⟩ := exists_finite_minOn_relaxedJointObj n X Z Y Λ hΛ hη_k
      (hμ_pos 0).le hR_bot hR_lsc ⟨fun _ ↦ hR_lc, fun _ ↦ hR_coer⟩
      ⟨w₀, fun _ ↦ zero_le_one, EReal.coe_ne_top _⟩
    exact ⟨zk, hmin⟩
  have hx_ex : ∀ k, ∃ xk, IsMinOn (logBarrierLmeObj n X Z Y Λ R (μ k)) Set.univ xk := fun k ↦ by
    obtain ⟨xk, -, -, -, hmin⟩ := exists_minOn_logBarrierLme_of_continuousOn n X Z Y Λ hΛ hR_bot
      hR_coer hR_cont_all.continuousOn ⟨w₀, fun _ ↦ zero_le_one, EReal.coe_ne_top _⟩
      (hμ_pos k).le
    exact ⟨xk, hmin⟩
  choose z hz_min using hz_ex
  choose x hx_min using hx_ex
  exact ⟨n, X, Z, Y, Λ, hΛ, R, η, μ, z, x, hR_bot, hR_lsc, hR_coer, hR_lc,
    hR_cont_all.continuousOn, hR_int, hη_mono, hη_gt,
    Filter.tendsto_atTop_add_const_left atTop η₀ tendsto_natCast_atTop_atTop,
    hμ_pos, fun a b hab ↦ one_div_lt_one_div_of_lt (by positivity)
      (by exact_mod_cast Nat.add_lt_add_right hab 1),
    tendsto_one_div_add_atTop_nhds_zero_nat, hz_min, hx_min⟩

end Papers.arxiv_2209_10575
