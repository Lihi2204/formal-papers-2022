module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Achieving
   Social Optimality for Energy Communities via Dynamic NEM Pricing", arXiv:2211.09360 (v1),
   https://arxiv.org/abs/2211.09360v1, DOI: https://doi.org/10.1109/PESGM52003.2023.10253295.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09360.Formulation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dynamic NEM Pricing Policy and Decentralized Welfare Maximization

Formalization of the Dynamic Net Energy Metering (Dynamic NEM) pricing policy, device-level and
community-level optimal demand schedules, net-zero clearing price, centralized social welfare
maximization, decentralized member surplus maximization, and market efficiency from Ahmed S.
Alahmed and Lang Tong, *Achieving Social Optimality for Energy Communities via Dynamic NEM
Pricing* (`arXiv:2211.09360v1`).

## Main declarations

- **Clamped device demand**: `clampedDemand`, `clampedDemand_mem_Icc`, `antitone_clampedDemand`,
  `clampedDemand_of_le_left`, `clampedDemand_of_le_right`, `clampedDemand_of_eq`,
  `clampedDemand_eq_max_min_inv`, `continuous_clampedDemand`, `isMaxOn_clampedDemand`,
  `eq_clampedDemand_of_isMaxOn`.
- **Member and aggregate community demand**: `memberOptimalDemand`,
  `memberOptimalDemand_mem_memberFeasibleSet`, `isMaxOn_memberOptimalDemand`,
  `eq_memberOptimalDemand_of_isMaxOn`, `totalOptimalDemand`, `antitone_totalOptimalDemand`,
  `continuous_totalOptimalDemand`, `netConsumingThreshold`, `netProducingThreshold`,
  `netConsumingThreshold_le_netProducingThreshold`, `netConsumingMemberDemand`,
  `netProducingMemberDemand`.
- **Net-zero clearing price and Dynamic NEM policy**: `netZeroPrice`, `netZeroPrice_mem_Icc`,
  `totalOptimalDemand_netZeroPrice_eq`, `strictAntiOn_netZeroPrice`, `netZeroMemberDemand`,
  `dynamicNemRate`, `dynamicNemRate_mem_Icc`, `dynamicNemPolicy`, `dynamicNemPolicy_isAdmissible`,
  `dynamicNemPayment`, `optimalConsumption`, `optimalNetConsumption`,
  `aggConsumption_optimalConsumption_eq`, `aggNetConsumption_optimalConsumption_pos_of_lt`,
  `aggNetConsumption_optimalConsumption_eq_zero_of_mem_Icc`,
  `aggNetConsumption_optimalConsumption_neg_of_gt`.
- **Welfare optimality and market efficiency**: `centralized_welfare_maximization`,
  `eq_optimalConsumption_of_isCentralizedWelfareOpt`, `individual_surplus_maximization`,
  `eq_optimalConsumption_of_isIndividualSurplusOpt`, `isProfitNeutral_dynamicNem`,
  `decentralized_welfare_maximization`.

## Source correspondence

Anchored to `Models_v3.tex` (Section III) and
`AppendixProofs_v3.tex` (Appendix B) in `arXiv:2211.09360v1`:
Section III-A (`Policy 1`), Section III-A1, Section III-B, and Appendix B
(`\label{lem:CentralizedSoln}`,
`\label{eq:OptWelfare}`–`\label{eq:OptMemberP}`).

## Formalization Notes

No mathematical discrepancies occur in the compiled statements of Section III (`Models_v3.tex`) or
Lemmas 1–2 and Theorem 1 (`AppendixProofs_v3.tex`) of `arXiv:2211.09360v1` (where Eq. (15),
prints $g_{\mathcal{H}}$ as $g_{\mathcal{H}}^+$ in the net-consumption
difference, and Eqs. (15), (22), (23), and (25) specialize to $\pi^0 = 0$; both $\pi^0 = 0$ and
general $\pi^0 \ge 0$ forms are formalized here). For the two Appendix A/B cost-causation
statement discrepancies, see `Papers/arxiv_2211_09360/Formulation.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_09360

attribute [local instance 10] Classical.propDecidable

/-! ### Clamped Device Demand -/

/-- Optimal clamped device consumption $d_{ik}^*(\mu) = \max\{\underline{d}_{ik},
\min\{f_{ik}(\mu), \overline{d}_{ik}\}\}$ defined via the upper level set of marginal utility
$L_{ik}$ on $[\underline{d}_{ik}, \overline{d}_{ik}]$. -/
def clampedDemand (dLo dHi : ℝ) (L : ℝ → ℝ) (μ : ℝ) : ℝ :=
  if {d ∈ Set.Icc dLo dHi | μ ≤ L d}.Nonempty then
    sSup {d ∈ Set.Icc dLo dHi | μ ≤ L d}
  else dLo

/-- Unfolding lemma for `clampedDemand`. -/
theorem clampedDemand_def (dLo dHi : ℝ) (L : ℝ → ℝ) (μ : ℝ) : clampedDemand dLo dHi L μ =
    if {d ∈ Set.Icc dLo dHi | μ ≤ L d}.Nonempty then sSup {d ∈ Set.Icc dLo dHi | μ ≤ L d}
    else dLo := rfl

/-- Simplification lemma for `clampedDemand`. -/
@[simp, grind =] theorem clampedDemand_apply (dLo dHi : ℝ) (L : ℝ → ℝ) (μ : ℝ) :
    clampedDemand dLo dHi L μ = if {d ∈ Set.Icc dLo dHi | μ ≤ L d}.Nonempty then
      sSup {d ∈ Set.Icc dLo dHi | μ ≤ L d} else dLo := rfl

private lemma bddAbove_upperLevelSet (dLo dHi : ℝ) (L : ℝ → ℝ) (μ : ℝ) :
    BddAbove {d ∈ Set.Icc dLo dHi | μ ≤ L d} :=
  ⟨dHi, fun _ hx => hx.1.2⟩

/-- Clamped device demand always lies in the box interval $[\underline{d}_{ik}, \overline{d}_{ik}]$
whenever $\underline{d}_{ik} \le \overline{d}_{ik}$. -/
theorem clampedDemand_mem_Icc {dLo dHi : ℝ} (hd : dLo ≤ dHi) (L : ℝ → ℝ) (μ : ℝ) :
    clampedDemand dLo dHi L μ ∈ Set.Icc dLo dHi := by
  rw [clampedDemand_def]
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact ⟨hx.1.1.trans (le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hx),
      csSup_le ⟨x, hx⟩ fun _ hy => hy.1.2⟩
  · exact Set.left_mem_Icc.mpr hd

/-- Clamped device demand is antitone (nonincreasing) in the price $\mu$. -/
theorem antitone_clampedDemand (dLo dHi : ℝ) (L : ℝ → ℝ) :
    Antitone (clampedDemand dLo dHi L) := by
  intro μ₁ μ₂ hμ
  rw [clampedDemand_def, clampedDemand_def]
  split_ifs with h₂ h₁ h₁
  · exact csSup_le_csSup (bddAbove_upperLevelSet dLo dHi L μ₁) h₂
      fun _ hx => ⟨hx.1, hμ.trans hx.2⟩
  · obtain ⟨x, hx⟩ := h₂
    exact absurd ⟨x, hx.1, hμ.trans hx.2⟩ h₁
  · obtain ⟨x, hx⟩ := h₁
    exact hx.1.1.trans (le_csSup (bddAbove_upperLevelSet dLo dHi L μ₁) hx)
  · exact le_rfl

/-- When $\mu \ge L(\underline{d}_{ik})$ and $L$ is strictly antitone on
$[\underline{d}_{ik}, \overline{d}_{ik}]$, clamped demand saturates at $\underline{d}_{ik}$. -/
theorem clampedDemand_of_le_left {dLo dHi μ : ℝ} {L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hL : StrictAntiOn L (Set.Icc dLo dHi)) (hμ : L dLo ≤ μ) :
    clampedDemand dLo dHi L μ = dLo := by
  rw [clampedDemand_def]
  split_ifs with hne
  · apply le_antisymm
    · refine csSup_le hne fun x hx => ?_
      by_contra! hlt
      exact not_lt_of_ge (hμ.trans hx.2) (hL (Set.left_mem_Icc.mpr hd) hx.1 hlt)
    · obtain ⟨x, hx⟩ := hne
      exact hx.1.1.trans (le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hx)
  · rfl

/-- When $\mu \le L(\overline{d}_{ik})$, clamped demand saturates at $\overline{d}_{ik}$. -/
theorem clampedDemand_of_le_right {dLo dHi μ : ℝ} {L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hμ : μ ≤ L dHi) : clampedDemand dLo dHi L μ = dHi := by
  have hmem : dHi ∈ {d ∈ Set.Icc dLo dHi | μ ≤ L d} := ⟨Set.right_mem_Icc.mpr hd, hμ⟩
  rw [clampedDemand_def]
  split_ifs with hne
  · exact le_antisymm (csSup_le hne fun _ hx => hx.1.2)
      (le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hmem)
  · exact absurd ⟨dHi, hmem⟩ hne

/-- At a point $d^* \in [\underline{d}_{ik}, \overline{d}_{ik}]$ where $L(d^*) = \mu$ and $L$ is
strictly antitone, clamped demand equals $d^*$. -/
theorem clampedDemand_of_eq {dLo dHi dStar μ : ℝ} {L : ℝ → ℝ}
    (hL : StrictAntiOn L (Set.Icc dLo dHi)) (hdStar : dStar ∈ Set.Icc dLo dHi)
    (hμ : L dStar = μ) : clampedDemand dLo dHi L μ = dStar := by
  have hmem : dStar ∈ {d ∈ Set.Icc dLo dHi | μ ≤ L d} := ⟨hdStar, hμ.ge⟩
  rw [clampedDemand_def]
  split_ifs with hne
  · apply le_antisymm
    · refine csSup_le hne fun x hx => ?_
      by_contra! hlt
      exact not_lt_of_ge (hμ ▸ hx.2) (hL hdStar hx.1 hlt)
    · exact le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hmem
  · exact absurd ⟨dStar, hmem⟩ hne

private lemma strictAntiOn_of_strictConcaveOn_hasDerivAt {s : Set ℝ} {U L : ℝ → ℝ}
    (hU : StrictConcaveOn ℝ s U) (hderiv : ∀ x ∈ s, HasDerivAt U (L x) x) : StrictAntiOn L s :=
  fun x hx y hy hxy => (hU.lt_slope_of_hasDerivAt hx hy hxy (hderiv y hy)).trans
    (hU.slope_lt_of_hasDerivAt hx hy hxy (hderiv x hx))

/-- Given an inverse marginal utility value $f(\mu) \in I$ with $L(f(\mu)) = \mu$, clamped
demand equals $\max\{\underline{d}_{ik}, \min\{f(\mu), \overline{d}_{ik}\}\}$. -/
theorem clampedDemand_eq_max_min_inv {dLo dHi μ : ℝ} {I : Set ℝ} {U L f : ℝ → ℝ}
    (hd : dLo ≤ dHi) (hsub : Set.Icc dLo dHi ⊆ I) (hU : StrictConcaveOn ℝ I U)
    (hderiv : ∀ x ∈ I, HasDerivAt U (L x) x) (hf : f μ ∈ I ∧ L (f μ) = μ) :
    clampedDemand dLo dHi L μ = max dLo (min (f μ) dHi) := by
  have hAntiI := strictAntiOn_of_strictConcaveOn_hasDerivAt hU hderiv
  have hAnti := hAntiI.mono hsub
  rcases le_total (f μ) dLo with hle_lo | hge_lo
  · rw [min_eq_left (hle_lo.trans hd), max_eq_left hle_lo]
    exact clampedDemand_of_le_left hd hAnti
      (hf.2 ▸ hAntiI.antitoneOn hf.1 (hsub (Set.left_mem_Icc.mpr hd)) hle_lo)
  · rcases le_total dHi (f μ) with hge_hi | hle_hi
    · rw [min_eq_right hge_hi, max_eq_right hd]
      exact clampedDemand_of_le_right hd
        (hf.2 ▸ hAntiI.antitoneOn (hsub (Set.right_mem_Icc.mpr hd)) hf.1 hge_hi)
    · rw [min_eq_left hle_hi, max_eq_right hge_lo]
      exact clampedDemand_of_eq hAnti ⟨hge_lo, hle_hi⟩ hf.2

private lemma le_deriv_clampedDemand_of_gt_left {dLo dHi μ : ℝ} {U L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hU : StrictConcaveOn ℝ (Set.Icc dLo dHi) U)
    (hderiv : ∀ x ∈ Set.Icc dLo dHi, HasDerivAt U (L x) x)
    (hgt : dLo < clampedDemand dLo dHi L μ) : μ ≤ L (clampedDemand dLo dHi L μ) := by
  set dStar := clampedDemand dLo dHi L μ
  have hdStar := clampedDemand_mem_Icc hd L μ
  have hAnti := strictAntiOn_of_strictConcaveOn_hasDerivAt hU hderiv
  set S := {d ∈ Set.Icc dLo dHi | μ ≤ L d}
  have hS_ne : S.Nonempty := by
    by_contra hnot
    rw [show dStar = clampedDemand dLo dHi L μ from rfl, clampedDemand_def] at hgt
    split_ifs at hgt with hne
    · exact absurd hne hnot
    · exact lt_irrefl _ hgt
  have hdStar_eq : dStar = sSup S := by
    rw [show dStar = clampedDemand dLo dHi L μ from rfl, clampedDemand_def]
    split_ifs with hne
    · rfl
    · exact absurd hS_ne hne
  by_contra! hL_lt
  obtain ⟨y, hy_mem, hy_gt⟩ :=
    (lt_csSup_iff (bddAbove_upperLevelSet dLo dHi L μ) hS_ne).mp (hdStar_eq ▸ hgt)
  have hy_lt : y < dStar := lt_of_le_of_ne
    (hdStar_eq ▸ le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hy_mem)
    (by rintro rfl; exact not_lt_of_ge hy_mem.2 hL_lt)
  obtain ⟨c, hc_mem, hc_lt, hc_eq⟩ : ∃ c ∈ Set.Icc dLo dHi, c < dStar ∧ L c = μ := by
    rcases eq_or_lt_of_le hy_mem.2 with hLy_eq | hμ_lt_Ly
    · exact ⟨y, hy_mem.1, hy_lt, hLy_eq.symm⟩
    · have hsub : Set.Icc y dStar ⊆ Set.Icc dLo dHi := Set.Icc_subset_Icc hy_mem.1.1 hdStar.2
      obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hy_lt.le
        (fun x hx => (hderiv x (hsub hx)).hasDerivWithinAt) hμ_lt_Ly hL_lt
      exact ⟨c, hsub (Set.Ioo_subset_Icc_self hc_ioo), hc_ioo.2, hc_eq⟩
  have hS_le_z : sSup S ≤ (c + dStar) / 2 := by
    refine csSup_le hS_ne fun w hw => ?_
    by_contra! hz_lt_w
    exact not_lt_of_ge (hc_eq ▸ hw.2) (hAnti hc_mem hw.1 (by linarith))
  exact not_lt_of_ge (hdStar_eq ▸ hS_le_z) (by linarith)

private lemma deriv_clampedDemand_le_of_lt_right {dLo dHi μ : ℝ} {L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hL_cont : ContinuousOn L (Set.Icc dLo dHi))
    (hlt : clampedDemand dLo dHi L μ < dHi) : L (clampedDemand dLo dHi L μ) ≤ μ := by
  by_contra! hμ_lt
  have hdStar := clampedDemand_mem_Icc hd L μ
  have hL_hi : L dHi < μ := by
    by_contra! hle; exact hlt.ne (clampedDemand_of_le_right hd hle)
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hlt.le
    (hL_cont.mono (Set.Icc_subset_Icc hdStar.1 le_rfl)) ⟨hL_hi.le, hμ_lt.le⟩
  have hlt_c : clampedDemand dLo dHi L μ < c :=
    lt_of_le_of_ne hc_mem.1 fun heq => hμ_lt.ne (heq ▸ hc_eq).symm
  have hmem_c : c ∈ {d ∈ Set.Icc dLo dHi | μ ≤ L d} :=
    ⟨⟨hdStar.1.trans hc_mem.1, hc_mem.2⟩, hc_eq.symm.le⟩
  have hc_le : c ≤ clampedDemand dLo dHi L μ := by
    rw [clampedDemand_def]
    split_ifs with hne
    · exact le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hmem_c
    · exact absurd ⟨c, hmem_c⟩ hne
  exact not_lt_of_ge hc_le hlt_c

/-- Clamped device demand is continuous in the price $\mu$ whenever $U$ is strictly concave and
differentiable on $[\underline{d}_{ik}, \overline{d}_{ik}]$ with continuous derivative $L$. -/
theorem continuous_clampedDemand {dLo dHi : ℝ} {U L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hU : StrictConcaveOn ℝ (Set.Icc dLo dHi) U)
    (hderiv : ∀ x ∈ Set.Icc dLo dHi, HasDerivAt U (L x) x)
    (hL_cont : ContinuousOn L (Set.Icc dLo dHi)) :
    Continuous (clampedDemand dLo dHi L) := by
  have hAnti := strictAntiOn_of_strictConcaveOn_hasDerivAt hU hderiv
  rw [Metric.continuous_iff]; intro μ₀ ε hε
  set x₀ := clampedDemand dLo dHi L μ₀; have hx₀ := clampedDemand_mem_Icc hd L μ₀
  have hupper : ∃ δ₂ > 0, ∀ μ, μ₀ - δ₂ < μ → clampedDemand dLo dHi L μ < x₀ + ε := by
    by_cases hx₀_hi : x₀ = dHi
    · exact ⟨1, zero_lt_one, fun μ _ => by linarith [(clampedDemand_mem_Icc hd L μ).2]⟩
    · set x₂ := min dHi (x₀ + ε / 2)
      have hx₀_x₂ : x₀ < x₂ := lt_min (lt_of_le_of_ne hx₀.2 hx₀_hi) (by linarith)
      have hx₂_mem : x₂ ∈ Set.Icc dLo dHi := ⟨hx₀.1.trans hx₀_x₂.le, min_le_left _ _⟩
      have hLx₂ : L x₂ < μ₀ := (hAnti hx₀ hx₂_mem hx₀_x₂).trans_le
        (deriv_clampedDemand_le_of_lt_right hd hL_cont (lt_of_le_of_ne hx₀.2 hx₀_hi))
      refine ⟨μ₀ - L x₂, sub_pos.mpr hLx₂, fun μ hμ => ?_⟩
      have hle_x₂ : clampedDemand dLo dHi L μ ≤ x₂ := by
        rw [clampedDemand_def]; split_ifs with hne
        · refine csSup_le hne fun y hy => ?_
          by_contra! hgt_y
          exact not_lt_of_ge ((by linarith : L x₂ ≤ μ).trans hy.2) (hAnti hx₂_mem hy.1 hgt_y)
        · exact hx₂_mem.1
      linarith [min_le_right dHi (x₀ + ε / 2)]
  have hlower : ∃ δ₁ > 0, ∀ μ, μ < μ₀ + δ₁ → x₀ - ε < clampedDemand dLo dHi L μ := by
    by_cases hx₀_lo : x₀ = dLo
    · exact ⟨1, zero_lt_one, fun μ _ => by linarith [(clampedDemand_mem_Icc hd L μ).1]⟩
    · set x₁ := max dLo (x₀ - ε / 2)
      have hx₁_x₀ : x₁ < x₀ := max_lt (lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_lo)) (by linarith)
      have hx₁_mem : x₁ ∈ Set.Icc dLo dHi := ⟨le_max_left _ _, hx₁_x₀.le.trans hx₀.2⟩
      have hLx₁ : μ₀ < L x₁ := (le_deriv_clampedDemand_of_gt_left hd hU hderiv
        (lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_lo))).trans_lt (hAnti hx₁_mem hx₀ hx₁_x₀)
      refine ⟨L x₁ - μ₀, sub_pos.mpr hLx₁, fun μ hμ => ?_⟩
      have hmem_x₁ : x₁ ∈ {d ∈ Set.Icc dLo dHi | μ ≤ L d} := ⟨hx₁_mem, by linarith⟩
      have hge_x₁ : x₁ ≤ clampedDemand dLo dHi L μ := by
        rw [clampedDemand_def]; split_ifs with hne
        · exact le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hmem_x₁
        · exact absurd ⟨x₁, hmem_x₁⟩ hne
      linarith [le_max_right dLo (x₀ - ε / 2)]
  obtain ⟨δ₂, hδ₂, hup⟩ := hupper; obtain ⟨δ₁, hδ₁, hlo⟩ := hlower
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  exact ⟨by linarith [hlo μ (by linarith [min_le_left δ₁ δ₂])],
    by linarith [hup μ (by linarith [min_le_right δ₁ δ₂])]⟩

private lemma lt_of_ne_clampedDemand {dLo dHi μ d : ℝ} {U L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hU : StrictConcaveOn ℝ (Set.Icc dLo dHi) U)
    (hderiv : ∀ x ∈ Set.Icc dLo dHi, HasDerivAt U (L x) x)
    (hd_mem : d ∈ Set.Icc dLo dHi) (hne : d ≠ clampedDemand dLo dHi L μ) :
    U d - μ * d < U (clampedDemand dLo dHi L μ) - μ * clampedDemand dLo dHi L μ := by
  set dStar := clampedDemand dLo dHi L μ
  have hdStar := clampedDemand_mem_Icc hd L μ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hμ_le := le_deriv_clampedDemand_of_gt_left hd hU hderiv (hd_mem.1.trans_lt hlt)
    have hslope := hU.lt_slope_of_hasDerivAt hd_mem hdStar hlt (hderiv dStar hdStar)
    rw [slope_def_field] at hslope
    have hmul := (lt_div_iff₀ (sub_pos.mpr hlt)).mp (hμ_le.trans_lt hslope)
    linarith
  · by_contra! hle
    have hsub : Set.Icc dStar d ⊆ Set.Icc dLo dHi := Set.Icc_subset_Icc hdStar.1 hd_mem.2
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope U L hgt
      (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hμ_le_Lc : μ ≤ L c := by rw [hc_eq, le_div_iff₀ (sub_pos.mpr hgt)]; linarith
    have hc_mem : c ∈ {x ∈ Set.Icc dLo dHi | μ ≤ L x} :=
      ⟨hsub (Set.Ioo_subset_Icc_self hc_ioo), hμ_le_Lc⟩
    have hc_le : c ≤ dStar := by
      rw [show dStar = clampedDemand dLo dHi L μ from rfl, clampedDemand_def]
      split_ifs with hne'
      · exact le_csSup (bddAbove_upperLevelSet dLo dHi L μ) hc_mem
      · exact absurd ⟨c, hc_mem⟩ hne'
    exact not_lt_of_ge hc_le hc_ioo.1

/-- Clamped device demand maximizes the net device surplus $U_{ik}(d) - \mu d$ over
$[\underline{d}_{ik}, \overline{d}_{ik}]$. -/
theorem isMaxOn_clampedDemand {dLo dHi μ : ℝ} {U L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hU : StrictConcaveOn ℝ (Set.Icc dLo dHi) U)
    (hderiv : ∀ x ∈ Set.Icc dLo dHi, HasDerivAt U (L x) x) :
    IsMaxOn (fun d => U d - μ * d) (Set.Icc dLo dHi) (clampedDemand dLo dHi L μ) := by
  intro d hd_mem
  rcases eq_or_ne d (clampedDemand dLo dHi L μ) with rfl | hne
  · exact le_rfl
  · exact (lt_of_ne_clampedDemand hd hU hderiv hd_mem hne).le

/-- Clamped device demand is the unique maximizer of $U_{ik}(d) - \mu d$ on
$[\underline{d}_{ik}, \overline{d}_{ik}]$. -/
theorem eq_clampedDemand_of_isMaxOn {dLo dHi μ d : ℝ} {U L : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hU : StrictConcaveOn ℝ (Set.Icc dLo dHi) U)
    (hderiv : ∀ x ∈ Set.Icc dLo dHi, HasDerivAt U (L x) x)
    (hmax : IsMaxOn (fun x => U x - μ * x) (Set.Icc dLo dHi) d)
    (hd_mem : d ∈ Set.Icc dLo dHi) : d = clampedDemand dLo dHi L μ := by
  by_contra hne
  exact not_lt_of_ge (hmax (clampedDemand_mem_Icc hd L μ))
    (lt_of_ne_clampedDemand hd hU hderiv hd_mem hne)

/-! ### Member and Aggregate Optimal Demand -/

/-- Optimal device consumption vector $\boldsymbol{d}_i^*(\mu)$ of a community member facing
uniform volumetric price $\mu$. -/
def memberOptimalDemand {K : ℕ} (dLo dHi : Fin K → ℝ) (L : Fin K → ℝ → ℝ) (μ : ℝ)
    (k : Fin K) : ℝ :=
  clampedDemand (dLo k) (dHi k) (L k) μ

/-- Unfolding lemma for `memberOptimalDemand`. -/
theorem memberOptimalDemand_def {K : ℕ} (dLo dHi : Fin K → ℝ) (L : Fin K → ℝ → ℝ) (μ : ℝ)
    (k : Fin K) : memberOptimalDemand dLo dHi L μ k = clampedDemand (dLo k) (dHi k) (L k) μ := rfl

/-- Simplification lemma for `memberOptimalDemand`. -/
@[simp, grind =] theorem memberOptimalDemand_apply {K : ℕ} (dLo dHi : Fin K → ℝ)
    (L : Fin K → ℝ → ℝ) (μ : ℝ) (k : Fin K) :
    memberOptimalDemand dLo dHi L μ k = clampedDemand (dLo k) (dHi k) (L k) μ := rfl

/-- A member's optimal demand vector lies in their box-constrained feasible set $\mathcal{D}_i$. -/
theorem memberOptimalDemand_mem_memberFeasibleSet {K : ℕ} {dLo dHi : Fin K → ℝ}
    (hd : ∀ k, dLo k ≤ dHi k) (L : Fin K → ℝ → ℝ) (μ : ℝ) :
    memberOptimalDemand dLo dHi L μ ∈ memberFeasibleSet dLo dHi := by
  rw [mem_memberFeasibleSet_iff]
  exact fun k => clampedDemand_mem_Icc (hd k) (L k) μ

private lemma member_obj_eq_sum {K : ℕ} (U : Fin K → ℝ → ℝ) (μ : ℝ) (d : Fin K → ℝ) :
    memberUtility U d - μ * memberConsumption d = ∑ k, (U k (d k) - μ * d k) := by
  rw [memberUtility_apply, memberConsumption_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma member_obj_lt_of_ne {K : ℕ} {dLo dHi : Fin K → ℝ} {U L : Fin K → ℝ → ℝ}
    (hd : ∀ k, dLo k ≤ dHi k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo k) (dHi k)) (U k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo k) (dHi k), HasDerivAt (U k) (L k x) x)
    (μ : ℝ) {d : Fin K → ℝ} (hd_mem : d ∈ memberFeasibleSet dLo dHi)
    (hne : d ≠ memberOptimalDemand dLo dHi L μ) :
    memberUtility U d - μ * memberConsumption d <
      memberUtility U (memberOptimalDemand dLo dHi L μ) -
        μ * memberConsumption (memberOptimalDemand dLo dHi L μ) := by
  rw [member_obj_eq_sum, member_obj_eq_sum]
  rw [mem_memberFeasibleSet_iff] at hd_mem
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum
    (fun k _ => isMaxOn_clampedDemand (hd k) (hU k) (hderiv k) (hd_mem k))
    ⟨k₀, Finset.mem_univ k₀, lt_of_ne_clampedDemand (hd k₀) (hU k₀) (hderiv k₀) (hd_mem k₀) hk₀⟩

/-- `memberOptimalDemand` maximizes $U_i(\boldsymbol{d}_i) - \mu \mathbf{1}^\top \boldsymbol{d}_i$
over the member feasible consumption set $\mathcal{D}_i$. -/
theorem isMaxOn_memberOptimalDemand {K : ℕ} {dLo dHi : Fin K → ℝ} {U L : Fin K → ℝ → ℝ}
    (hd : ∀ k, dLo k ≤ dHi k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo k) (dHi k)) (U k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo k) (dHi k), HasDerivAt (U k) (L k x) x) (μ : ℝ) :
    IsMaxOn (fun d => memberUtility U d - μ * memberConsumption d)
      (memberFeasibleSet dLo dHi) (memberOptimalDemand dLo dHi L μ) := by
  intro d hd_mem
  rcases eq_or_ne d (memberOptimalDemand dLo dHi L μ) with rfl | hne
  · exact le_rfl
  · exact (member_obj_lt_of_ne hd hU hderiv μ hd_mem hne).le

/-- `memberOptimalDemand` is the unique maximizer of $U_i(\boldsymbol{d}_i) - \mu \mathbf{1}^\top
\boldsymbol{d}_i$ on $\mathcal{D}_i$. -/
theorem eq_memberOptimalDemand_of_isMaxOn {K : ℕ} {dLo dHi : Fin K → ℝ} {U L : Fin K → ℝ → ℝ}
    (hd : ∀ k, dLo k ≤ dHi k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo k) (dHi k)) (U k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo k) (dHi k), HasDerivAt (U k) (L k x) x) (μ : ℝ)
    {d : Fin K → ℝ} (hmax : IsMaxOn (fun x => memberUtility U x - μ * memberConsumption x)
      (memberFeasibleSet dLo dHi) d)
    (hd_mem : d ∈ memberFeasibleSet dLo dHi) :
    d = memberOptimalDemand dLo dHi L μ := by
  by_contra hne
  exact not_lt_of_ge (hmax (memberOptimalDemand_mem_memberFeasibleSet hd L μ))
    (member_obj_lt_of_ne hd hU hderiv μ hd_mem hne)

/-- Aggregate community optimal consumption $d_{\mathcal{H}}^*(\mu) = \sum_{i=1}^H \sum_{k=1}^K
d_{ik}^*(\mu)$ at uniform volumetric price $\mu$. -/
def totalOptimalDemand {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, ∑ k, memberOptimalDemand (dLo i) (dHi i) (L i) μ k

/-- Unfolding lemma for `totalOptimalDemand`. -/
theorem totalOptimalDemand_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (μ : ℝ) :
    totalOptimalDemand dLo dHi L μ = ∑ i, ∑ k, memberOptimalDemand (dLo i) (dHi i) (L i) μ k := rfl

/-- Simplification lemma for `totalOptimalDemand`. -/
@[simp, grind =] theorem totalOptimalDemand_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (μ : ℝ) :
    totalOptimalDemand dLo dHi L μ = ∑ i, ∑ k, memberOptimalDemand (dLo i) (dHi i) (L i) μ k := rfl

/-- Aggregate community optimal consumption is antitone in the volumetric price $\mu$. -/
theorem antitone_totalOptimalDemand {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) : Antitone (totalOptimalDemand dLo dHi L) := by
  intro μ₁ μ₂ hμ
  simp only [totalOptimalDemand_apply, memberOptimalDemand_apply]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => antitone_clampedDemand (dLo i k) (dHi i k) (L i k) hμ

private lemma continuous_sum_univ {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun μ => ∑ i, f i μ := by
  classical
  have hgen : ∀ s : Finset (Fin n), Continuous fun μ => ∑ i ∈ s, f i μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun μ => ∑ i ∈ insert a s, f i μ) = fun μ => f a μ + ∑ i ∈ s, f i μ := by
        ext μ; exact Finset.sum_insert ha
      rw [heq]; exact (hf a).add ih
  exact hgen Finset.univ

/-- Aggregate community optimal consumption is continuous in the volumetric price $\mu$. -/
theorem continuous_totalOptimalDemand {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    Continuous (totalOptimalDemand dLo dHi L) := by
  have heq : totalOptimalDemand dLo dHi L =
      fun μ => ∑ i, ∑ k, clampedDemand (dLo i k) (dHi i k) (L i k) μ := by
    ext μ; simp only [totalOptimalDemand_apply, memberOptimalDemand_apply]
  rw [heq]
  exact continuous_sum_univ fun i => continuous_sum_univ fun k =>
    continuous_clampedDemand (hd i k) (hU i k) (hderiv i k) (hL_cont i k)

/-- Net-consuming zone threshold $d_{\mathcal{H}}^+ := d_{\mathcal{H}}^*(\pi^+)$. -/
def netConsumingThreshold {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) : ℝ :=
  totalOptimalDemand dLo dHi L π.buyRate

/-- Unfolding lemma for `netConsumingThreshold`. -/
theorem netConsumingThreshold_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) :
    netConsumingThreshold dLo dHi L π = totalOptimalDemand dLo dHi L π.buyRate := rfl

/-- Simplification lemma for `netConsumingThreshold`. -/
@[simp, grind =] theorem netConsumingThreshold_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) :
    netConsumingThreshold dLo dHi L π = totalOptimalDemand dLo dHi L π.buyRate := rfl

/-- Net-producing zone threshold $d_{\mathcal{H}}^- := d_{\mathcal{H}}^*(\pi^-)$. -/
def netProducingThreshold {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) : ℝ :=
  totalOptimalDemand dLo dHi L π.sellRate

/-- Unfolding lemma for `netProducingThreshold`. -/
theorem netProducingThreshold_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) :
    netProducingThreshold dLo dHi L π = totalOptimalDemand dLo dHi L π.sellRate := rfl

/-- Simplification lemma for `netProducingThreshold`. -/
@[simp, grind =] theorem netProducingThreshold_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) :
    netProducingThreshold dLo dHi L π = totalOptimalDemand dLo dHi L π.sellRate := rfl

/-- Whenever $\pi^- \le \pi^+$, the net-consuming threshold satisfies
$d_{\mathcal{H}}^+ \le d_{\mathcal{H}}^-$. -/
theorem netConsumingThreshold_le_netProducingThreshold {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) :
    netConsumingThreshold dLo dHi L π ≤ netProducingThreshold dLo dHi L π :=
  antitone_totalOptimalDemand dLo dHi L hπ

/-- Member optimal consumption vector $\boldsymbol{d}_i^+ = \boldsymbol{d}_i^*(\pi^+)$ in the
net-consuming zone. -/
def netConsumingMemberDemand {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) : Fin K → ℝ :=
  memberOptimalDemand (dLo i) (dHi i) (L i) π.buyRate

/-- Unfolding lemma for `netConsumingMemberDemand`. -/
theorem netConsumingMemberDemand_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) : netConsumingMemberDemand dLo dHi L
      π i = memberOptimalDemand (dLo i) (dHi i) (L i) π.buyRate := rfl

/-- Simplification lemma for `netConsumingMemberDemand`. -/
@[simp, grind =] theorem netConsumingMemberDemand_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) (k : Fin K) :
    netConsumingMemberDemand dLo dHi L π i k =
      memberOptimalDemand (dLo i) (dHi i) (L i) π.buyRate k := rfl

/-- Member optimal consumption vector $\boldsymbol{d}_i^- = \boldsymbol{d}_i^*(\pi^-)$ in the
net-producing zone. -/
def netProducingMemberDemand {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) : Fin K → ℝ :=
  memberOptimalDemand (dLo i) (dHi i) (L i) π.sellRate

/-- Unfolding lemma for `netProducingMemberDemand`. -/
theorem netProducingMemberDemand_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) : netProducingMemberDemand dLo dHi L
      π i = memberOptimalDemand (dLo i) (dHi i) (L i) π.sellRate := rfl

/-- Simplification lemma for `netProducingMemberDemand`. -/
@[simp, grind =] theorem netProducingMemberDemand_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) (k : Fin K) :
    netProducingMemberDemand dLo dHi L π i k =
      memberOptimalDemand (dLo i) (dHi i) (L i) π.sellRate k := rfl

/-! ### Net-Zero Clearing Price and Dynamic NEM Policy -/

/-- Net-zero zone clearing price $\pi^z(g_{\mathcal{H}}) = \mu^*(g_{\mathcal{H}})$ solving
$d_{\mathcal{H}}^*(\mu) = \max\{d_{\mathcal{H}}^+, \min\{g_{\mathcal{H}}, d_{\mathcal{H}}^-\}\}$ on
$[\pi^-, \pi^+]$. -/
def netZeroPrice {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot : ℝ) : ℝ :=
  if {μ ∈ Set.Icc π.sellRate π.buyRate | totalOptimalDemand dLo dHi L μ = max
    (netConsumingThreshold dLo dHi L π) (min gTot (netProducingThreshold dLo dHi L π))}.Nonempty
  then sSup {μ ∈ Set.Icc π.sellRate π.buyRate | totalOptimalDemand dLo dHi L μ = max
    (netConsumingThreshold dLo dHi L π) (min gTot (netProducingThreshold dLo dHi L π))}
  else π.sellRate

/-- Unfolding lemma for `netZeroPrice`. -/
theorem netZeroPrice_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot : ℝ) : netZeroPrice dLo dHi L π gTot = if {μ ∈ Set.Icc π.sellRate
      π.buyRate | totalOptimalDemand dLo dHi L μ = max (netConsumingThreshold dLo dHi L π)
      (min gTot (netProducingThreshold dLo dHi L π))}.Nonempty then sSup {μ ∈ Set.Icc π.sellRate
      π.buyRate | totalOptimalDemand dLo dHi L μ = max (netConsumingThreshold dLo dHi L π)
      (min gTot (netProducingThreshold dLo dHi L π))} else π.sellRate := rfl

/-- Simplification lemma for `netZeroPrice`. -/
@[simp, grind =] theorem netZeroPrice_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) : netZeroPrice dLo dHi L π gTot =
      if {μ ∈ Set.Icc π.sellRate π.buyRate | totalOptimalDemand dLo dHi L μ = max
        (netConsumingThreshold dLo dHi L π) (min gTot (netProducingThreshold dLo dHi L π))}.Nonempty
      then sSup {μ ∈ Set.Icc π.sellRate π.buyRate | totalOptimalDemand dLo dHi L μ = max
        (netConsumingThreshold dLo dHi L π) (min gTot (netProducingThreshold dLo dHi L π))}
      else π.sellRate := rfl

/-- The net-zero zone clearing price always lies in $[\pi^-, \pi^+]$ whenever
$\pi^- \le \pi^+$. -/
theorem netZeroPrice_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (gTot : ℝ) :
    netZeroPrice dLo dHi L π gTot ∈ Set.Icc π.sellRate π.buyRate := by
  rw [netZeroPrice_def]
  split_ifs with hne
  · obtain ⟨μ₀, hμ₀⟩ := hne
    have hbdd : BddAbove {μ ∈ Set.Icc π.sellRate π.buyRate |
        totalOptimalDemand dLo dHi L μ = max (netConsumingThreshold dLo dHi L π)
          (min gTot (netProducingThreshold dLo dHi L π))} :=
      ⟨π.buyRate, fun _ hx => hx.1.2⟩
    exact ⟨hμ₀.1.1.trans (le_csSup hbdd hμ₀), csSup_le ⟨μ₀, hμ₀⟩ fun _ hx => hx.1.2⟩
  · exact Set.left_mem_Icc.mpr hπ

private lemma totalOptimalDemand_netZeroPrice_eq_clamp {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (gTot : ℝ) :
    totalOptimalDemand dLo dHi L (netZeroPrice dLo dHi L π gTot) =
      max (netConsumingThreshold dLo dHi L π) (min gTot (netProducingThreshold dLo dHi L π)) := by
  have hD_cont := continuous_totalOptimalDemand hd hU hderiv hL_cont
  have hthresh := netConsumingThreshold_le_netProducingThreshold dLo dHi L hπ
  set target := max (netConsumingThreshold dLo dHi L π)
    (min gTot (netProducingThreshold dLo dHi L π))
  have htarget_mem : target ∈
      Set.Icc (totalOptimalDemand dLo dHi L π.buyRate) (totalOptimalDemand dLo dHi L π.sellRate) :=
    ⟨le_max_left _ _, max_le hthresh (min_le_right _ _)⟩
  obtain ⟨μ₀, hμ₀_icc, hμ₀_eq⟩ := intermediate_value_Icc' hπ hD_cont.continuousOn htarget_mem
  set T := {μ ∈ Set.Icc π.sellRate π.buyRate | totalOptimalDemand dLo dHi L μ = target}
  have hT_ne : T.Nonempty := ⟨μ₀, hμ₀_icc, hμ₀_eq⟩
  have hT_closed : IsClosed T := isClosed_Icc.inter (isClosed_singleton.preimage hD_cont)
  have hsup_mem : sSup T ∈ T := hT_closed.csSup_mem hT_ne ⟨π.buyRate, fun _ hx => hx.1.2⟩
  rw [netZeroPrice_def]
  split_ifs with hne
  · exact hsup_mem.2
  · exact absurd hT_ne hne

/-- In the net-zero zone $g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$, the clearing
price $\pi^z(g_{\mathcal{H}})$ equates aggregate optimal demand $d_{\mathcal{H}}^*(\mu)$ to
$g_{\mathcal{H}}$. -/
theorem totalOptimalDemand_netZeroPrice_eq {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) {gTot : ℝ}
    (hg : gTot ∈ Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π)) :
    totalOptimalDemand dLo dHi L (netZeroPrice dLo dHi L π gTot) = gTot := by
  rw [totalOptimalDemand_netZeroPrice_eq_clamp hπ hd hU hderiv hL_cont gTot,
    min_eq_left hg.2, max_eq_right hg.1]

/-- The net-zero zone clearing price $\pi^z(g_{\mathcal{H}})$ is strictly decreasing in aggregate
renewable generation $g_{\mathcal{H}}$ on $[d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$. -/
theorem strictAntiOn_netZeroPrice {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    StrictAntiOn (netZeroPrice dLo dHi L π)
      (Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  by_contra! hle
  have hanti := antitone_totalOptimalDemand dLo dHi L hle
  rw [totalOptimalDemand_netZeroPrice_eq hπ hd hU hderiv hL_cont hg₁,
    totalOptimalDemand_netZeroPrice_eq hπ hd hU hderiv hL_cont hg₂] at hanti
  exact not_lt_of_ge hanti hlt

/-- Member optimal consumption vector $\boldsymbol{d}_i^z(g_{\mathcal{H}}) =
\boldsymbol{d}_i^*(\pi^z(g_{\mathcal{H}}))$ in the net-zero zone. -/
def netZeroMemberDemand {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) (i : Fin H) : Fin K → ℝ :=
  memberOptimalDemand (dLo i) (dHi i) (L i) (netZeroPrice dLo dHi L π gTot)

/-- Unfolding lemma for `netZeroMemberDemand`. -/
theorem netZeroMemberDemand_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) (i : Fin H) :
    netZeroMemberDemand dLo dHi L π gTot i =
      memberOptimalDemand (dLo i) (dHi i) (L i) (netZeroPrice dLo dHi L π gTot) := rfl

/-- Simplification lemma for `netZeroMemberDemand`. -/
@[simp, grind =] theorem netZeroMemberDemand_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) (i : Fin H) (k : Fin K) :
    netZeroMemberDemand dLo dHi L π gTot i k =
      memberOptimalDemand (dLo i) (dHi i) (L i) (netZeroPrice dLo dHi L π gTot) k := rfl

/-- Three-zone Dynamic NEM volumetric rate $\lambda(g_{\mathcal{H}})$ announced to community
members as a function of aggregate generation $g_{\mathcal{H}}$. -/
def dynamicNemRate {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot : ℝ) : ℝ :=
  if gTot < netConsumingThreshold dLo dHi L π then π.buyRate
  else if gTot ≤ netProducingThreshold dLo dHi L π then netZeroPrice dLo dHi L π gTot
  else π.sellRate

/-- Unfolding lemma for `dynamicNemRate`. -/
theorem dynamicNemRate_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot : ℝ) : dynamicNemRate dLo dHi L π gTot = if gTot <
      netConsumingThreshold dLo dHi L π then π.buyRate else if gTot ≤
      netProducingThreshold dLo dHi L π then netZeroPrice dLo dHi L π gTot else π.sellRate := rfl

/-- Simplification lemma for `dynamicNemRate`. -/
@[simp, grind =] theorem dynamicNemRate_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) : dynamicNemRate dLo dHi L π gTot =
      if gTot < netConsumingThreshold dLo dHi L π then π.buyRate
      else if gTot ≤ netProducingThreshold dLo dHi L π then netZeroPrice dLo dHi L π gTot
      else π.sellRate := rfl

/-- In the net-consuming zone $g_{\mathcal{H}} < d_{\mathcal{H}}^+$, the Dynamic NEM volumetric
rate equals $\pi^+$. -/
theorem dynamicNemRate_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) {gTot : ℝ} (hg : gTot < netConsumingThreshold dLo dHi L π) :
    dynamicNemRate dLo dHi L π gTot = π.buyRate := by
  rw [dynamicNemRate_def]; split_ifs; rfl

/-- In the net-zero zone $g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$, the
Dynamic NEM volumetric rate equals $\pi^z(g_{\mathcal{H}})$. -/
theorem dynamicNemRate_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) {gTot : ℝ}
    (hg : gTot ∈ Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π)) :
    dynamicNemRate dLo dHi L π gTot = netZeroPrice dLo dHi L π gTot := by
  rw [dynamicNemRate_def]
  split_ifs with hlt hle
  · exact absurd hlt (not_lt.mpr hg.1)
  · rfl
  · exact absurd hg.2 hle

/-- In the net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$, the Dynamic NEM volumetric
rate equals $\pi^-$. -/
theorem dynamicNemRate_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) {gTot : ℝ}
    (hg : netProducingThreshold dLo dHi L π < gTot) :
    dynamicNemRate dLo dHi L π gTot = π.sellRate := by
  rw [dynamicNemRate_def]
  split_ifs with hlt hle
  · exact absurd ((netConsumingThreshold_le_netProducingThreshold dLo dHi L hπ).trans hg.le)
      (not_le.mpr hlt)
  · exact absurd hle (not_le.mpr hg)
  · rfl

/-- The Dynamic NEM volumetric rate always lies in $[\pi^-, \pi^+]$ when $\pi^- \le \pi^+$. -/
theorem dynamicNemRate_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (gTot : ℝ) :
    π.sellRate ≤ dynamicNemRate dLo dHi L π gTot ∧
      dynamicNemRate dLo dHi L π gTot ≤ π.buyRate := by
  rw [dynamicNemRate_def]
  split_ifs with hlt hle
  · exact ⟨hπ, le_rfl⟩
  · exact netZeroPrice_mem_Icc dLo dHi L hπ gTot
  · exact ⟨le_rfl, hπ⟩

/-- Dynamic NEM 4-tuple policy $\pi_c = (\pi^+, \pi^z(g_{\mathcal{H}}), \pi^-, \pi^0 / H)$. -/
def dynamicNemPolicy {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot : ℝ) : DynamicNemPolicy :=
  DynamicNemPolicy.ofRates π H (netZeroPrice dLo dHi L π gTot)

/-- Unfolding lemma for `dynamicNemPolicy`. -/
theorem dynamicNemPolicy_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) : dynamicNemPolicy dLo dHi L π gTot =
      DynamicNemPolicy.ofRates π H (netZeroPrice dLo dHi L π gTot) := rfl

/-- Simplification lemma for `dynamicNemPolicy`. -/
@[simp, grind =] theorem dynamicNemPolicy_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) : dynamicNemPolicy dLo dHi L π gTot =
      DynamicNemPolicy.ofRates π H (netZeroPrice dLo dHi L π gTot) := rfl

/-- The Dynamic NEM 4-tuple policy is admissible whenever the utility NEM X tariff $\pi$ is
admissible. -/
theorem dynamicNemPolicy_isAdmissible {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.IsAdmissible) (gTot : ℝ) :
    (dynamicNemPolicy dLo dHi L π gTot).IsAdmissible := by
  rw [dynamicNemPolicy_def]
  have hmem := netZeroPrice_mem_Icc dLo dHi L hπ.sellRate_le_buyRate gTot
  exact DynamicNemPolicy.isAdmissible_ofRates hπ H hmem.1 hmem.2

/-- Dynamic NEM member payment rule $P_i^{\pi_c}(z_i, g_{\mathcal{H}}) = \lambda(g_{\mathcal{H}})
z_i + \pi^0 / H$. -/
def dynamicNemPayment {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot z_i : ℝ) : ℝ :=
  linearPolicyPayment (π.fixedCharge / H) (dynamicNemRate dLo dHi L π gTot) z_i

/-- Unfolding lemma for `dynamicNemPayment`. -/
theorem dynamicNemPayment_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot z_i : ℝ) : dynamicNemPayment dLo dHi L π
      gTot z_i = linearPolicyPayment (π.fixedCharge / H) (dynamicNemRate dLo dHi L π gTot) z_i :=
  rfl

/-- Simplification lemma for `dynamicNemPayment`. -/
@[simp, grind =] theorem dynamicNemPayment_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot z_i : ℝ) : dynamicNemPayment dLo dHi L π
      gTot z_i = linearPolicyPayment (π.fixedCharge / H) (dynamicNemRate dLo dHi L π gTot) z_i :=
  rfl

/-- Dynamic NEM member payment in the net-consuming zone $g_{\mathcal{H}} < d_{\mathcal{H}}^+$. -/
theorem dynamicNemPayment_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) {gTot : ℝ}
    (hg : gTot < netConsumingThreshold dLo dHi L π) (z_i : ℝ) :
    dynamicNemPayment dLo dHi L π gTot z_i = π.buyRate * z_i + π.fixedCharge / H := by
  rw [dynamicNemPayment_def, linearPolicyPayment_def, dynamicNemRate_of_lt dLo dHi L π hg]

/-- Dynamic NEM member payment in the net-zero zone
$g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$. -/
theorem dynamicNemPayment_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) {gTot : ℝ}
    (hg : gTot ∈ Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π))
    (z_i : ℝ) : dynamicNemPayment dLo dHi L π gTot z_i =
      netZeroPrice dLo dHi L π gTot * z_i + π.fixedCharge / H := by
  rw [dynamicNemPayment_def, linearPolicyPayment_def, dynamicNemRate_of_mem_Icc dLo dHi L π hg]

/-- Dynamic NEM member payment in the net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$. -/
theorem dynamicNemPayment_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) {gTot : ℝ}
    (hg : netProducingThreshold dLo dHi L π < gTot) (z_i : ℝ) :
    dynamicNemPayment dLo dHi L π gTot z_i = π.sellRate * z_i + π.fixedCharge / H := by
  rw [dynamicNemPayment_def, linearPolicyPayment_def, dynamicNemRate_of_gt dLo dHi L hπ hg]

/-! ### Optimal Community Consumption and Net Consumption Schedules -/

/-- Optimal community consumption schedule $\boldsymbol{d}_i^*(g_{\mathcal{H}})$ across all
members $i \in \mathcal{H}$ and devices $k \in \mathcal{K}$. -/
def optimalConsumption {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ)
    (π : NemTariff) (gTot : ℝ) (i : Fin H) (k : Fin K) : ℝ :=
  memberOptimalDemand (dLo i) (dHi i) (L i) (dynamicNemRate dLo dHi L π gTot) k

/-- Unfolding lemma for `optimalConsumption`. -/
theorem optimalConsumption_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) (i : Fin H) (k : Fin K) :
    optimalConsumption dLo dHi L π gTot i k =
      memberOptimalDemand (dLo i) (dHi i) (L i) (dynamicNemRate dLo dHi L π gTot) k := rfl

/-- Simplification lemma for `optimalConsumption`. -/
@[simp, grind =] theorem optimalConsumption_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) (i : Fin H) (k : Fin K) :
    optimalConsumption dLo dHi L π gTot i k =
      memberOptimalDemand (dLo i) (dHi i) (L i) (dynamicNemRate dLo dHi L π gTot) k := rfl

/-- The optimal consumption schedule lies in the joint community feasible set. -/
theorem optimalConsumption_mem_communityFeasibleSet {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    (hd : ∀ i k, dLo i k ≤ dHi i k) (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) :
    optimalConsumption dLo dHi L π gTot ∈ communityFeasibleSet dLo dHi := by
  rw [mem_communityFeasibleSet_iff]
  exact fun i => memberOptimalDemand_mem_memberFeasibleSet (hd i) (L i)
    (dynamicNemRate dLo dHi L π gTot)

/-- In the net-consuming zone $g_{\mathcal{H}} < d_{\mathcal{H}}^+$, optimal member consumption
equals $\boldsymbol{d}_i^+$. -/
theorem optimalConsumption_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) {gTot : ℝ}
    (hg : gTot < netConsumingThreshold dLo dHi L π) (i : Fin H) :
    optimalConsumption dLo dHi L π gTot i = netConsumingMemberDemand dLo dHi L π i := by
  ext k; rw [optimalConsumption_def, dynamicNemRate_of_lt dLo dHi L π hg,
    netConsumingMemberDemand_apply]

/-- In the net-zero zone $g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$, optimal
member consumption equals $\boldsymbol{d}_i^z(g_{\mathcal{H}})$. -/
theorem optimalConsumption_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) {gTot : ℝ} (hg : gTot ∈
      Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π))
    (i : Fin H) :
    optimalConsumption dLo dHi L π gTot i = netZeroMemberDemand dLo dHi L π gTot i := by
  ext k; rw [optimalConsumption_def, dynamicNemRate_of_mem_Icc dLo dHi L π hg,
    netZeroMemberDemand_apply]

/-- In the net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$, optimal member consumption
equals $\boldsymbol{d}_i^-$. -/
theorem optimalConsumption_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) {gTot : ℝ}
    (hg : netProducingThreshold dLo dHi L π < gTot) (i : Fin H) :
    optimalConsumption dLo dHi L π gTot i = netProducingMemberDemand dLo dHi L π i := by
  ext k; rw [optimalConsumption_def, dynamicNemRate_of_gt dLo dHi L hπ hg,
    netProducingMemberDemand_apply]

/-- Optimal member net consumption $z_i^*(g_{\mathcal{H}}) = \mathbf{1}^\top
\boldsymbol{d}_i^*(g_{\mathcal{H}}) - g_i$. -/
def optimalNetConsumption {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) : ℝ :=
  netConsumption (optimalConsumption dLo dHi L π (aggGeneration g) i) (g i)

/-- Unfolding lemma for `optimalNetConsumption`. -/
theorem optimalNetConsumption_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) :
    optimalNetConsumption dLo dHi L π g i =
      netConsumption (optimalConsumption dLo dHi L π (aggGeneration g) i) (g i) := rfl

/-- Simplification lemma for `optimalNetConsumption`. -/
@[simp, grind =] theorem optimalNetConsumption_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) :
    optimalNetConsumption dLo dHi L π g i =
      netConsumption (optimalConsumption dLo dHi L π (aggGeneration g) i) (g i) := rfl

/-- Sum of optimal member net consumptions equals aggregate optimal net consumption. -/
theorem sum_optimalNetConsumption {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) :
    ∑ i, optimalNetConsumption dLo dHi L π g i =
      aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g := by
  rw [aggNetConsumption_def]; rfl

/-- Optimal member net consumption in the net-consuming zone
$g_{\mathcal{H}} < d_{\mathcal{H}}^+$. -/
theorem optimalNetConsumption_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) :
    optimalNetConsumption dLo dHi L π g i =
      (∑ k, netConsumingMemberDemand dLo dHi L π i k) - g i := by
  rw [optimalNetConsumption_def, optimalConsumption_of_lt dLo dHi L π hg i, netConsumption_apply,
    memberConsumption_apply]

/-- Optimal member net consumption in the net-zero zone
$g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$. -/
theorem optimalNetConsumption_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (hg : aggGeneration g ∈
      Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π))
    (i : Fin H) : optimalNetConsumption dLo dHi L π g i =
      (∑ k, netZeroMemberDemand dLo dHi L π (aggGeneration g) i k) - g i := by
  rw [optimalNetConsumption_def, optimalConsumption_of_mem_Icc dLo dHi L π hg i,
    netConsumption_apply, memberConsumption_apply]

/-- Optimal member net consumption in the net-producing zone
$g_{\mathcal{H}} > d_{\mathcal{H}}^-$. -/
theorem optimalNetConsumption_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) :
    optimalNetConsumption dLo dHi L π g i =
      (∑ k, netProducingMemberDemand dLo dHi L π i k) - g i := by
  rw [optimalNetConsumption_def, optimalConsumption_of_gt dLo dHi L hπ hg i, netConsumption_apply,
    memberConsumption_apply]

private lemma aggConsumption_optimalConsumption_eq_total {H K : ℕ}
    (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (gTot : ℝ) :
    aggConsumption (optimalConsumption dLo dHi L π gTot) =
      totalOptimalDemand dLo dHi L (dynamicNemRate dLo dHi L π gTot) := by
  rw [aggConsumption_apply, totalOptimalDemand_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [memberConsumption_apply]; rfl

/-- Aggregate optimal consumption in the net-consuming zone $g_{\mathcal{H}} < d_{\mathcal{H}}^+$
equals $d_{\mathcal{H}}^+$. -/
theorem aggConsumption_optimalConsumption_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) {gTot : ℝ}
    (hg : gTot < netConsumingThreshold dLo dHi L π) : aggConsumption
      (optimalConsumption dLo dHi L π gTot) = netConsumingThreshold dLo dHi L π := by
  rw [aggConsumption_optimalConsumption_eq_total, dynamicNemRate_of_lt dLo dHi L π hg,
    netConsumingThreshold_def]

/-- Aggregate optimal consumption in the net-zero zone
$g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$ equals $g_{\mathcal{H}}$. -/
theorem aggConsumption_optimalConsumption_of_mem_Icc {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) {gTot : ℝ} (hg : gTot ∈
      Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π)) :
    aggConsumption (optimalConsumption dLo dHi L π gTot) = gTot := by
  rw [aggConsumption_optimalConsumption_eq_total, dynamicNemRate_of_mem_Icc dLo dHi L π hg,
    totalOptimalDemand_netZeroPrice_eq hπ hd hU hderiv hL_cont hg]

/-- Aggregate optimal consumption in the net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$
equals $d_{\mathcal{H}}^-$. -/
theorem aggConsumption_optimalConsumption_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) {gTot : ℝ}
    (hg : netProducingThreshold dLo dHi L π < gTot) : aggConsumption
      (optimalConsumption dLo dHi L π gTot) = netProducingThreshold dLo dHi L π := by
  rw [aggConsumption_optimalConsumption_eq_total, dynamicNemRate_of_gt dLo dHi L hπ hg,
    netProducingThreshold_def]

/-- Closed-form aggregate optimal consumption $d_{\mathcal{H}}^*(g_{\mathcal{H}}) =
\max\{d_{\mathcal{H}}^+, \min\{g_{\mathcal{H}}, d_{\mathcal{H}}^-\}\}$ across all three zones. -/
theorem aggConsumption_optimalConsumption_eq {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (gTot : ℝ) :
    aggConsumption (optimalConsumption dLo dHi L π gTot) =
      max (netConsumingThreshold dLo dHi L π) (min gTot (netProducingThreshold dLo dHi L π)) := by
  have hthresh := netConsumingThreshold_le_netProducingThreshold dLo dHi L hπ
  by_cases hlt : gTot < netConsumingThreshold dLo dHi L π
  · rw [aggConsumption_optimalConsumption_of_lt dLo dHi L π hlt,
      min_eq_left (hlt.le.trans hthresh), max_eq_left hlt.le]
  · by_cases hle : gTot ≤ netProducingThreshold dLo dHi L π
    · have hg : gTot ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
          (netProducingThreshold dLo dHi L π) := ⟨not_lt.mp hlt, hle⟩
      rw [aggConsumption_optimalConsumption_of_mem_Icc hπ hd hU hderiv hL_cont hg,
        min_eq_left hg.2, max_eq_right hg.1]
    · have hgt : netProducingThreshold dLo dHi L π < gTot := not_le.mp hle
      rw [aggConsumption_optimalConsumption_of_gt dLo dHi L hπ hgt,
        min_eq_right hgt.le, max_eq_right hthresh]

/-- In the net-consuming zone $g_{\mathcal{H}} < d_{\mathcal{H}}^+$, aggregate optimal net
consumption is strictly positive ($z_{\mathcal{H}}^* > 0$). -/
theorem aggNetConsumption_optimalConsumption_pos_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) :
    0 < aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g := by
  rw [aggNetConsumption_eq_sub, aggConsumption_optimalConsumption_of_lt dLo dHi L π hg]
  exact sub_pos.mpr hg

/-- In the net-zero zone $g_{\mathcal{H}} \in [d_{\mathcal{H}}^+, d_{\mathcal{H}}^-]$, aggregate
optimal net consumption is zero ($z_{\mathcal{H}}^* = 0$). -/
theorem aggNetConsumption_optimalConsumption_eq_zero_of_mem_Icc {H K : ℕ}
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.sellRate ≤ π.buyRate) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) :
    aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g = 0 := by
  rw [aggNetConsumption_eq_sub,
    aggConsumption_optimalConsumption_of_mem_Icc hπ hd hU hderiv hL_cont hg, sub_self]

/-- In the net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$, aggregate optimal net
consumption is strictly negative ($z_{\mathcal{H}}^* < 0$). -/
theorem aggNetConsumption_optimalConsumption_neg_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) :
    aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g < 0 := by
  rw [aggNetConsumption_eq_sub, aggConsumption_optimalConsumption_of_gt dLo dHi L hπ hg]
  exact sub_neg.mpr hg

private lemma dynamicNemRate_mul_aggNetConsumption_eq {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (g : Fin H → ℝ) :
    dynamicNemRate dLo dHi L π (aggGeneration g) *
      aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g =
      nemCharge π (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) := by
  by_cases hlt : aggGeneration g < netConsumingThreshold dLo dHi L π
  · rw [dynamicNemRate_of_lt dLo dHi L π hlt, nemCharge_of_nonneg π
      (aggNetConsumption_optimalConsumption_pos_of_lt dLo dHi L π g hlt).le]
  · by_cases hle : aggGeneration g ≤ netProducingThreshold dLo dHi L π
    · rw [aggNetConsumption_optimalConsumption_eq_zero_of_mem_Icc hπ hd hU hderiv hL_cont g
        ⟨not_lt.mp hlt, hle⟩, mul_zero, nemCharge_zero]
    · have hgt : netProducingThreshold dLo dHi L π < aggGeneration g := not_le.mp hle
      rw [dynamicNemRate_of_gt dLo dHi L hπ hgt, nemCharge_of_nonpos π
        (aggNetConsumption_optimalConsumption_neg_of_gt dLo dHi L hπ g hgt).le]

/-! ### Centralized Welfare Maximization and Individual Surplus Maximization -/

private lemma centralized_obj_lt_of_ne {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k)))
    {d : Fin H → Fin K → ℝ} (hd_mem : d ∈ communityFeasibleSet dLo dHi)
    (hne : d ≠ optimalConsumption dLo dHi L π (aggGeneration g)) :
    (∑ i, memberUtility (U i) (d i)) - communityPayment π (aggNetConsumption d g) <
      (∑ i, memberUtility (U i) (optimalConsumption dLo dHi L π (aggGeneration g) i)) -
        communityPayment π
          (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) := by
  set gTot := aggGeneration g; set lam := dynamicNemRate dLo dHi L π gTot
  set dStar := optimalConsumption dLo dHi L π gTot
  have hlam := dynamicNemRate_mem_Icc dLo dHi L hπ.sellRate_le_buyRate gTot
  have hlag_le : (∑ i, memberUtility (U i) (d i)) - communityPayment π (aggNetConsumption d g) ≤
      (∑ i, (memberUtility (U i) (d i) - lam * memberConsumption (d i))) +
        lam * gTot - π.fixedCharge := by
    have hcharge := mul_le_nemCharge hπ hlam.1 hlam.2 (aggNetConsumption d g)
    rw [aggNetConsumption_eq_sub, aggConsumption_apply, mul_sub, Finset.mul_sum] at hcharge
    rw [communityPayment_apply, aggNetConsumption_eq_sub, aggConsumption_apply,
      Finset.sum_sub_distrib]
    linarith
  rw [mem_communityFeasibleSet_iff] at hd_mem
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsum_lt : (∑ i, (memberUtility (U i) (d i) - lam * memberConsumption (d i))) <
      ∑ i, (memberUtility (U i) (dStar i) - lam * memberConsumption (dStar i)) :=
    Finset.sum_lt_sum
      (fun i _ => isMaxOn_memberOptimalDemand (hd i) (hU i) (hderiv i) lam (hd_mem i))
      ⟨i₀, Finset.mem_univ i₀,
        member_obj_lt_of_ne (hd i₀) (hU i₀) (hderiv i₀) lam (hd_mem i₀) hi₀⟩
  have hstar_eq : (∑ i, (memberUtility (U i) (dStar i) - lam * memberConsumption (dStar i))) +
      lam * gTot - π.fixedCharge =
      (∑ i, memberUtility (U i) (dStar i)) - communityPayment π (aggNetConsumption dStar g) := by
    rw [communityPayment_apply,
      ← dynamicNemRate_mul_aggNetConsumption_eq hπ.sellRate_le_buyRate hd hU hderiv hL_cont g,
      aggNetConsumption_eq_sub, aggConsumption_apply, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring
  linarith

/-- Centralized community social welfare optimality: `optimalConsumption` solves the centralized
community welfare maximization program. -/
theorem centralized_welfare_maximization {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsCentralizedWelfareOpt π U dLo dHi g (optimalConsumption dLo dHi L π (aggGeneration g)) := by
  rw [isCentralizedWelfareOpt_iff]
  refine ⟨optimalConsumption_mem_communityFeasibleSet hd L π (aggGeneration g), ?_⟩
  intro d hd_mem
  rcases eq_or_ne d (optimalConsumption dLo dHi L π (aggGeneration g)) with rfl | hne
  · exact le_rfl
  · exact (centralized_obj_lt_of_ne hπ g hd hU hderiv hL_cont hd_mem hne).le

/-- Uniqueness of the centralized community social welfare maximizer. -/
theorem eq_optimalConsumption_of_isCentralizedWelfareOpt {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k)))
    {d : Fin H → Fin K → ℝ} (hopt : IsCentralizedWelfareOpt π U dLo dHi g d) :
    d = optimalConsumption dLo dHi L π (aggGeneration g) := by
  rw [isCentralizedWelfareOpt_iff] at hopt
  by_contra hne
  exact not_lt_of_ge (hopt.2 (optimalConsumption_mem_communityFeasibleSet hd L π (aggGeneration g)))
    (centralized_obj_lt_of_ne hπ g hd hU hderiv hL_cont hopt.1 hne)

/-- Optimal community payment at the point of common coupling in the net-consuming zone. -/
theorem communityPayment_optimalConsumption_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) : communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) =
      π.buyRate * (netConsumingThreshold dLo dHi L π - aggGeneration g) + π.fixedCharge := by
  rw [communityPayment_apply,
    nemCharge_of_nonneg π (aggNetConsumption_optimalConsumption_pos_of_lt dLo dHi L π g hg).le,
    aggNetConsumption_eq_sub, aggConsumption_optimalConsumption_of_lt dLo dHi L π hg]

/-- Optimal community payment at the point of common coupling in the net-consuming zone when
$\pi^0 = 0$. -/
theorem communityPayment_optimalConsumption_of_lt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) : communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) =
      π.buyRate * (netConsumingThreshold dLo dHi L π - aggGeneration g) := by
  rw [communityPayment_optimalConsumption_of_lt dLo dHi L π g hg, hπ0, add_zero]

/-- Optimal community payment at the point of common coupling in the net-zero zone. -/
theorem communityPayment_optimalConsumption_of_mem_Icc {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) : communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) =
      π.fixedCharge := by
  rw [aggNetConsumption_optimalConsumption_eq_zero_of_mem_Icc hπ hd hU hderiv hL_cont g hg,
    communityPayment_zero]

/-- Optimal community payment at the point of common coupling in the net-zero zone when
$\pi^0 = 0$. -/
theorem communityPayment_optimalConsumption_of_mem_Icc_zero {H K : ℕ}
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.sellRate ≤ π.buyRate) (hπ0 : π.fixedCharge = 0) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) : communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) = 0 := by
  rw [communityPayment_optimalConsumption_of_mem_Icc hπ hd hU hderiv hL_cont g hg, hπ0]

/-- Optimal community payment at the point of common coupling in the net-producing zone. -/
theorem communityPayment_optimalConsumption_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) : communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) =
      π.sellRate * (netProducingThreshold dLo dHi L π - aggGeneration g) + π.fixedCharge := by
  rw [communityPayment_apply,
    nemCharge_of_nonpos π (aggNetConsumption_optimalConsumption_neg_of_gt dLo dHi L hπ g hg).le,
    aggNetConsumption_eq_sub, aggConsumption_optimalConsumption_of_gt dLo dHi L hπ hg]

/-- Optimal community payment at the point of common coupling in the net-producing zone when
$\pi^0 = 0$. -/
theorem communityPayment_optimalConsumption_of_gt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) : communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) =
      π.sellRate * (netProducingThreshold dLo dHi L π - aggGeneration g) := by
  rw [communityPayment_optimalConsumption_of_gt dLo dHi L hπ g hg, hπ0, add_zero]

/-- Optimal centralized community welfare in the net-consuming zone. -/
theorem centralizedWelfare_optimalConsumption_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) : (∑ i, memberUtility (U i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)) - communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) = (∑ i,
      memberUtility (U i) (netConsumingMemberDemand dLo dHi L π i)) -
      π.buyRate * (netConsumingThreshold dLo dHi L π - aggGeneration g) - π.fixedCharge := by
  rw [communityPayment_optimalConsumption_of_lt dLo dHi L π g hg,
    Finset.sum_congr rfl fun i _ => by rw [optimalConsumption_of_lt dLo dHi L π hg i]]; ring

/-- Optimal centralized community welfare in the net-consuming zone when $\pi^0 = 0$. -/
theorem centralizedWelfare_optimalConsumption_of_lt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) : (∑ i, memberUtility (U i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)) - communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) = (∑ i,
      memberUtility (U i) (netConsumingMemberDemand dLo dHi L π i)) -
      π.buyRate * (netConsumingThreshold dLo dHi L π - aggGeneration g) := by
  rw [centralizedWelfare_optimalConsumption_of_lt dLo dHi U L π g hg, hπ0, sub_zero]

/-- Optimal centralized community welfare in the net-zero zone. -/
theorem centralizedWelfare_optimalConsumption_of_mem_Icc {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) : (∑ i, memberUtility (U i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)) - communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) = (∑ i,
      memberUtility (U i) (netZeroMemberDemand dLo dHi L π (aggGeneration g) i)) -
      π.fixedCharge := by
  rw [communityPayment_optimalConsumption_of_mem_Icc hπ hd hU hderiv hL_cont g hg,
    Finset.sum_congr rfl fun i _ => by rw [optimalConsumption_of_mem_Icc dLo dHi L π hg i]]

/-- Optimal centralized community welfare in the net-zero zone when $\pi^0 = 0$. -/
theorem centralizedWelfare_optimalConsumption_of_mem_Icc_zero {H K : ℕ}
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.sellRate ≤ π.buyRate) (hπ0 : π.fixedCharge = 0) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) : (∑ i, memberUtility (U i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)) - communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) =
      ∑ i, memberUtility (U i) (netZeroMemberDemand dLo dHi L π (aggGeneration g) i) := by
  rw [centralizedWelfare_optimalConsumption_of_mem_Icc hπ hd hU hderiv hL_cont g hg, hπ0, sub_zero]

/-- Optimal centralized community welfare in the net-producing zone. -/
theorem centralizedWelfare_optimalConsumption_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) : (∑ i, memberUtility (U i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)) - communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) = (∑ i,
      memberUtility (U i) (netProducingMemberDemand dLo dHi L π i)) -
      π.sellRate * (netProducingThreshold dLo dHi L π - aggGeneration g) - π.fixedCharge := by
  rw [communityPayment_optimalConsumption_of_gt dLo dHi L hπ g hg,
    Finset.sum_congr rfl fun i _ => by rw [optimalConsumption_of_gt dLo dHi L hπ hg i]]; ring

/-- Optimal centralized community welfare in the net-producing zone when $\pi^0 = 0$. -/
theorem centralizedWelfare_optimalConsumption_of_gt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) : (∑ i, memberUtility (U i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)) - communityPayment π
      (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) = (∑ i,
      memberUtility (U i) (netProducingMemberDemand dLo dHi L π i)) -
      π.sellRate * (netProducingThreshold dLo dHi L π - aggGeneration g) := by
  rw [centralizedWelfare_optimalConsumption_of_gt dLo dHi U L hπ g hg, hπ0, sub_zero]

private lemma individual_surplus_eq_shifted_obj {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (i : Fin H) (gTot g_i : ℝ) (d : Fin K → ℝ) :
    memberSurplus (U i) (dynamicNemPayment dLo dHi L π gTot (netConsumption d g_i)) d =
      (memberUtility (U i) d - dynamicNemRate dLo dHi L π gTot * memberConsumption d) +
        (dynamicNemRate dLo dHi L π gTot * g_i - π.fixedCharge / H) := by
  rw [memberSurplus_def, dynamicNemPayment_def, linearPolicyPayment_def, netConsumption_apply]; ring

/-- Individual member surplus maximization under Dynamic NEM: for every member $i \in \mathcal{H}$,
$\boldsymbol{d}_i^*(g_{\mathcal{H}})$ maximizes individual surplus $S_i^{\pi_c}$ over
$\mathcal{D}_i$. -/
theorem individual_surplus_maximization {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} (π : NemTariff) (g : Fin H → ℝ) (i : Fin H)
    (hd : ∀ k, dLo i k ≤ dHi i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) :
    IsIndividualSurplusOpt (U i) (dynamicNemPayment dLo dHi L π (aggGeneration g))
      (dLo i) (dHi i) (g i) (optimalConsumption dLo dHi L π (aggGeneration g) i) := by
  rw [isIndividualSurplusOpt_iff]
  refine ⟨memberOptimalDemand_mem_memberFeasibleSet hd (L i)
    (dynamicNemRate dLo dHi L π (aggGeneration g)), ?_⟩
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  intro d hd_mem
  rw [individual_surplus_eq_shifted_obj dLo dHi U L π i (aggGeneration g) (g i) d,
    individual_surplus_eq_shifted_obj dLo dHi U L π i (aggGeneration g) (g i)
      (optimalConsumption dLo dHi L π (aggGeneration g) i)]
  exact (add_le_add_iff_right _).mpr (isMaxOn_memberOptimalDemand hd hU hderiv
    (dynamicNemRate dLo dHi L π (aggGeneration g)) hd_mem)

/-- Uniqueness of each member's surplus-maximizing consumption bundle under Dynamic NEM. -/
theorem eq_optimalConsumption_of_isIndividualSurplusOpt {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} (π : NemTariff) (g : Fin H → ℝ) (i : Fin H)
    (hd : ∀ k, dLo i k ≤ dHi i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    {d_i : Fin K → ℝ} (hopt : IsIndividualSurplusOpt (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g)) (dLo i) (dHi i) (g i) d_i) :
    d_i = optimalConsumption dLo dHi L π (aggGeneration g) i := by
  rw [isIndividualSurplusOpt_iff] at hopt
  refine eq_memberOptimalDemand_of_isMaxOn hd hU hderiv
    (dynamicNemRate dLo dHi L π (aggGeneration g)) ?_ hopt.1
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal] at hopt ⊢
  intro d hd_mem
  have hle := hopt.2 d hd_mem
  rw [individual_surplus_eq_shifted_obj dLo dHi U L π i (aggGeneration g) (g i) d,
    individual_surplus_eq_shifted_obj dLo dHi U L π i (aggGeneration g) (g i) d_i] at hle
  exact le_of_add_le_add_right hle

/-- Optimal member Dynamic NEM payment in the net-consuming zone. -/
theorem dynamicNemPayment_optimal_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) : dynamicNemPayment dLo
      dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i) =
      π.buyRate * optimalNetConsumption dLo dHi L π g i + π.fixedCharge / H :=
  dynamicNemPayment_of_lt dLo dHi L π hg _

/-- Optimal member Dynamic NEM payment in the net-consuming zone when $\pi^0 = 0$. -/
theorem dynamicNemPayment_optimal_of_lt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) : dynamicNemPayment dLo
      dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i) =
      π.buyRate * optimalNetConsumption dLo dHi L π g i := by
  rw [dynamicNemPayment_optimal_of_lt dLo dHi L π g hg i, hπ0, zero_div, add_zero]

/-- Optimal member Dynamic NEM payment in the net-zero zone. -/
theorem dynamicNemPayment_optimal_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (hg : aggGeneration g ∈
      Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π))
    (i : Fin H) : dynamicNemPayment dLo dHi L π (aggGeneration g)
      (optimalNetConsumption dLo dHi L π g i) = netZeroPrice dLo dHi L π (aggGeneration g) *
      optimalNetConsumption dLo dHi L π g i + π.fixedCharge / H :=
  dynamicNemPayment_of_mem_Icc dLo dHi L π hg _

/-- Optimal member Dynamic NEM payment in the net-zero zone when $\pi^0 = 0$. -/
theorem dynamicNemPayment_optimal_of_mem_Icc_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) (i : Fin H) : dynamicNemPayment dLo dHi L π
      (aggGeneration g) (optimalNetConsumption dLo dHi L π g i) =
      netZeroPrice dLo dHi L π (aggGeneration g) * optimalNetConsumption dLo dHi L π g i := by
  rw [dynamicNemPayment_optimal_of_mem_Icc dLo dHi L π g hg i, hπ0, zero_div, add_zero]

/-- Optimal member Dynamic NEM payment in the net-producing zone. -/
theorem dynamicNemPayment_optimal_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) : dynamicNemPayment dLo
      dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i) =
      π.sellRate * optimalNetConsumption dLo dHi L π g i + π.fixedCharge / H :=
  dynamicNemPayment_of_gt dLo dHi L hπ hg _

/-- Optimal member Dynamic NEM payment in the net-producing zone when $\pi^0 = 0$. -/
theorem dynamicNemPayment_optimal_of_gt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) : dynamicNemPayment dLo
      dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i) =
      π.sellRate * optimalNetConsumption dLo dHi L π g i := by
  rw [dynamicNemPayment_optimal_of_gt dLo dHi L hπ g hg i, hπ0, zero_div, add_zero]

/-- Optimal member surplus under Dynamic NEM in the net-consuming zone. -/
theorem memberSurplus_optimal_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) : memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) = memberUtility (U i)
      (netConsumingMemberDemand dLo dHi L π i) - π.buyRate * optimalNetConsumption dLo dHi L π g i -
      π.fixedCharge / H := by
  rw [memberSurplus_def, dynamicNemPayment_optimal_of_lt dLo dHi L π g hg i,
    optimalConsumption_of_lt dLo dHi L π hg i]; ring

/-- Optimal member surplus under Dynamic NEM in the net-consuming zone when $\pi^0 = 0$. -/
theorem memberSurplus_optimal_of_lt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) : memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) = memberUtility (U i)
      (netConsumingMemberDemand dLo dHi L π i) -
      π.buyRate * optimalNetConsumption dLo dHi L π g i := by
  rw [memberSurplus_optimal_of_lt dLo dHi U L π g hg i, hπ0, zero_div, sub_zero]

/-- Optimal member surplus under Dynamic NEM in the net-zero zone. -/
theorem memberSurplus_optimal_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (hg : aggGeneration g ∈
      Set.Icc (netConsumingThreshold dLo dHi L π) (netProducingThreshold dLo dHi L π))
    (i : Fin H) : memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) =
      memberUtility (U i) (netZeroMemberDemand dLo dHi L π (aggGeneration g) i) -
        netZeroPrice dLo dHi L π (aggGeneration g) * optimalNetConsumption dLo dHi L π g i -
        π.fixedCharge / H := by
  rw [memberSurplus_def, dynamicNemPayment_optimal_of_mem_Icc dLo dHi L π g hg i,
    optimalConsumption_of_mem_Icc dLo dHi L π hg i]; ring

/-- Optimal member surplus under Dynamic NEM in the net-zero zone when $\pi^0 = 0$. -/
theorem memberSurplus_optimal_of_mem_Icc_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) (i : Fin H) : memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) =
      memberUtility (U i) (netZeroMemberDemand dLo dHi L π (aggGeneration g) i) -
        netZeroPrice dLo dHi L π (aggGeneration g) * optimalNetConsumption dLo dHi L π g i := by
  rw [memberSurplus_optimal_of_mem_Icc dLo dHi U L π g hg i, hπ0, zero_div, sub_zero]

/-- Optimal member surplus under Dynamic NEM in the net-producing zone. -/
theorem memberSurplus_optimal_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) : memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) = memberUtility (U i)
      (netProducingMemberDemand dLo dHi L π i) - π.sellRate * optimalNetConsumption dLo dHi L π g i
      - π.fixedCharge / H := by
  rw [memberSurplus_def, dynamicNemPayment_optimal_of_gt dLo dHi L hπ g hg i,
    optimalConsumption_of_gt dLo dHi L hπ hg i]; ring

/-- Optimal member surplus under Dynamic NEM in the net-producing zone when $\pi^0 = 0$. -/
theorem memberSurplus_optimal_of_gt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) : memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) = memberUtility (U i)
      (netProducingMemberDemand dLo dHi L π i) -
      π.sellRate * optimalNetConsumption dLo dHi L π g i := by
  rw [memberSurplus_optimal_of_gt dLo dHi U L hπ g hg i, hπ0, zero_div, sub_zero]

/-! ### Market Efficiency and Decentralized Welfare Maximization -/

/-- Dynamic NEM satisfies profit-neutrality (budget-balance) at optimal community decisions whenever
$H \neq 0$. -/
theorem isProfitNeutral_dynamicNem {H K : ℕ} (hH : H ≠ 0) {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsProfitNeutral π g (optimalConsumption dLo dHi L π (aggGeneration g))
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) := by
  have hsum : ∑ i, dynamicNemPayment dLo dHi L π (aggGeneration g)
      (optimalNetConsumption dLo dHi L π g i) =
      dynamicNemRate dLo dHi L π (aggGeneration g) *
        (∑ i, optimalNetConsumption dLo dHi L π g i) + π.fixedCharge :=
    sum_linearPolicyPayment hH π.fixedCharge (dynamicNemRate dLo dHi L π (aggGeneration g))
      (fun i => optimalNetConsumption dLo dHi L π g i)
  rw [isProfitNeutral_iff, communityPayment_apply, hsum, sum_optimalNetConsumption,
    dynamicNemRate_mul_aggNetConsumption_eq hπ hd hU hderiv hL_cont g]

/-- Decentralized member surplus optimality under Dynamic NEM is equivalent to adopting the
optimal consumption schedule `optimalConsumption`. -/
theorem isIndividualSurplusOpt_iff_eq_optimalConsumption {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} (π : NemTariff) (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (d : Fin H → Fin K → ℝ) :
    (∀ i, IsIndividualSurplusOpt (U i) (dynamicNemPayment dLo dHi L π (aggGeneration g))
      (dLo i) (dHi i) (g i) (d i)) ↔ d = optimalConsumption dLo dHi L π (aggGeneration g) := by
  constructor
  · intro hall; ext i : 1
    exact eq_optimalConsumption_of_isIndividualSurplusOpt π g i (hd i) (hU i) (hderiv i) (hall i)
  · rintro rfl i; exact individual_surplus_maximization π g i (hd i) (hU i) (hderiv i)

/-- Any consumption profile in which every member maximizes individual surplus under Dynamic NEM
achieves centralized community social welfare optimality. -/
theorem isCentralizedWelfareOpt_of_forall_isIndividualSurplusOpt {H K : ℕ}
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k)))
    {d : Fin H → Fin K → ℝ} (hall : ∀ i, IsIndividualSurplusOpt (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g)) (dLo i) (dHi i) (g i) (d i)) :
    IsCentralizedWelfareOpt π U dLo dHi g d := by
  rw [(isIndividualSurplusOpt_iff_eq_optimalConsumption π g hd hU hderiv d).mp hall]
  exact centralized_welfare_maximization hπ g hd hU hderiv hL_cont

/-- Aggregate member surplus under Dynamic NEM equals the centralized community social welfare. -/
theorem sum_optimal_memberSurplus_eq_centralized_welfare {H K : ℕ} (hH : H ≠ 0)
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) : ∑ i, memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) =
      (∑ i, memberUtility (U i) (optimalConsumption dLo dHi L π (aggGeneration g) i)) -
        communityPayment π (aggNetConsumption (optimalConsumption dLo dHi L π
          (aggGeneration g)) g) :=
  communityWelfare_of_isProfitNeutral U (isProfitNeutral_dynamicNem hH hπ g hd hU hderiv hL_cont)

/-- Decentralized welfare maximization (market efficiency): under Dynamic NEM with $H \neq 0$,
joint individual surplus maximization characterizes `optimalConsumption`, achieves centralized
community welfare optimality, and equates aggregate member surplus to centralized social
welfare. -/
theorem decentralized_welfare_maximization {H K : ℕ} (hH : H ≠ 0) {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    (∀ d, (∀ i, IsIndividualSurplusOpt (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g)) (dLo i) (dHi i) (g i) (d i)) ↔
      d = optimalConsumption dLo dHi L π (aggGeneration g)) ∧
    (∀ d, (∀ i, IsIndividualSurplusOpt (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g)) (dLo i) (dHi i) (g i) (d i)) →
      IsCentralizedWelfareOpt π U dLo dHi g d) ∧
    (∑ i, memberSurplus (U i)
      (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
      (optimalConsumption dLo dHi L π (aggGeneration g) i) =
      (∑ i, memberUtility (U i) (optimalConsumption dLo dHi L π (aggGeneration g) i)) -
        communityPayment π (aggNetConsumption (optimalConsumption dLo dHi L π
          (aggGeneration g)) g)) :=
  ⟨fun d => isIndividualSurplusOpt_iff_eq_optimalConsumption π g hd hU hderiv d, fun _ hall =>
    isCentralizedWelfareOpt_of_forall_isIndividualSurplusOpt hπ g hd hU hderiv hL_cont hall,
    sum_optimal_memberSurplus_eq_centralized_welfare hH hπ.sellRate_le_buyRate g hd hU hderiv
      hL_cont⟩

end Papers.arxiv_2211_09360
