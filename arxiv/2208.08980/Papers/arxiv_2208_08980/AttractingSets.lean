module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2208_08980.FirstTrap

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Attracting-Set Endpoint Sequences for Maps with Four Equilibria

This module formalizes the overshoot extrema, outer extremizer points, and recursive
attracting-interval sequences from Section 2.3 (`\label{subsec:trap2}`) and Appendix 6.1 of Elena
Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy
prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms:

1. Two-sided overshoot extrema `gMax` ($g_m$), `gMaxMin` ($g_m^2$), `HasTwoSidedOvershoot`,
   forward invariance of $[g_m^2, g_m]$, and outer extremizer points `lowerKappa`
   ($\underline{\kappa}(\beta)$) and `upperKappa` ($\bar{\kappa}(\beta)$).
2. Recursive attracting-set endpoint sequences `dSeq` ($d_n(\beta)$) and `cSeq` ($c_n(\beta)$),
   stopping set `stopSet` ($\mathcal{S}(\beta)$), stopping index `kZero`
   ($k_0(\beta) \in \mathbb{N}_\infty$), limits `dLim` ($\hat{d}(\beta)$) and `cLim`
   ($\hat{c}(\beta)$), forward invariance of $[d_k(\beta), c_{k-1}(\beta)]$ and
   $[\hat{d}(\beta), \hat{c}(\beta)]$, finite-stopping stabilization vs. minimal-period-$2$ cycle
   dichotomy, and active parameter monotonicity.

## Main declarations

* `Papers.«arxiv-2208.08980».gMax`, `Papers.«arxiv-2208.08980».gMaxMin`,
  `Papers.«arxiv-2208.08980».HasTwoSidedOvershoot`: overshoot extrema $g_m$, $g_m^2$, and the
  two-sided overshoot condition.
* `Papers.«arxiv-2208.08980».lowerKappa`, `Papers.«arxiv-2208.08980».upperKappa`: outer extremizer
  points $\underline{\kappa}(\beta)$ and $\bar{\kappa}(\beta)$.
* `Papers.«arxiv-2208.08980».dcPair`, `Papers.«arxiv-2208.08980».dSeq`,
  `Papers.«arxiv-2208.08980».cSeq`, `Papers.«arxiv-2208.08980».stopSet`,
  `Papers.«arxiv-2208.08980».kZero`, `Papers.«arxiv-2208.08980».dLim`,
  `Papers.«arxiv-2208.08980».cLim`: recursive attracting-interval endpoints, stopping time, and
  limits.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.mapsTo_pbcMap_Icc_dSeq_cSeq_pred`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.mapsTo_pbcMap_Icc_dLim_cLim`: forward invariance
  of $[d_k(\beta), c_{k-1}(\beta)]$ and $[\hat{d}(\beta), \hat{c}(\beta)]$.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.dcSeq_eq_dLim_cLim_of_kZero_eq_coe`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.two_cycle_dLim_cLim_of_kZero_eq_top`:
  stabilization for finite $k_0(\beta)$ and genuine period-$2$ cycle for $k_0(\beta) = \top$.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.dSeq_lt_and_cSeq_gt_of_lt_kZero`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.dLim_le_and_cLim_ge_of_kZero_eq_top_base`:
  strict parameter monotonicity prior to stopping.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{cond:1}`, `\eqref{cond:2}` (lines 325--333): `gMax`, `gMaxMin`,
    `HasTwoSidedOvershoot`, `pbcMap_le_gMax`, `gMaxMin_le_pbcMap`,
    `mapsTo_pbcMap_Icc_gMaxMin_gMax`.
  * `\eqref{def:kappa12mr}` (lines 339--346): `lowerKappa`, `upperKappa`.
  * `\eqref{def:dc4eq}`, `\eqref{def:0k0}`, `\eqref{def:limdc}` (lines 347--389): `dcPair`,
    `dSeq`, `cSeq`, `stopSet`, `kZero`, `dLim`, `cLim`.
  * `\label{lem:propseqcd}` (lines 395--413, 1074--1087): `pbcMap_le_cSeq_pred`,
    `dSeq_le_pbcMap`, `mapsTo_pbcMap_Icc_dSeq_cSeq_pred`, `antitone_dSeq`, `monotone_cSeq`,
    `tendsto_dSeq`, `tendsto_cSeq`, `dLim_mem_Icc`, `cLim_mem_Icc`,
    `mapsTo_pbcMap_Icc_dLim_cLim`, `dcSeq_eq_dLim_cLim_of_kZero_eq_coe`,
    `two_cycle_dLim_cLim_of_kZero_eq_top`, `dSeq_lt_and_cSeq_gt_of_lt_kZero`,
    `dLim_le_and_cLim_ge_of_kZero_eq_top_base`.

## Formalization notes

* **Lemma 2.7 (lines 395--413)**: Under Assumption 1 and
  `\eqref{cond:1}`, the bounds in (i) are non-strict ($\le c_{k-1}(\beta)$ and $\ge d_k(\beta)$)
  when $G(\beta, \cdot)$ has interior plateaus, the enclosures in (iv) include the endpoints
  $[\underline{\kappa}, K_1 - \delta]$ and $[K_3 + \delta, \bar{\kappa}]$ when $d_1(\beta) = d_0$
  or $c_1(\beta) = c_0$, and strict parameter monotonicity in (vi) holds up to stopping
  ($k < k_0(\beta_1)$). The sharp statements are proved here; the explicit counterexample map is
  constructed in the companion deterministic stabilization module.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Overshoot Extrema and Outer Extremizer Points -/

/-- Maximum $g_m = \sup_{x \in [K_0, K_1 - \delta]} g(x)$ of $g$ on $[K_0, K_1 - \delta]$. -/
noncomputable def gMax (g : ℝ → ℝ) (K₀ K₁ δ : ℝ) : ℝ :=
  sSup (g '' Set.Icc K₀ (K₁ - δ))

/-- Definitional unfolding of `gMax`. -/
lemma gMax_def (g : ℝ → ℝ) (K₀ K₁ δ : ℝ) :
    gMax g K₀ K₁ δ = sSup (g '' Set.Icc K₀ (K₁ - δ)) := by rfl

/-- Minimum $g_m^2 = \inf_{x \in [K_3 + \delta, g_m]} g(x)$ of $g$ on $[K_3 + \delta, g_m]$. -/
noncomputable def gMaxMin (g : ℝ → ℝ) (K₀ K₁ K₃ δ : ℝ) : ℝ :=
  sInf (g '' Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ))

/-- Definitional unfolding of `gMaxMin`. -/
lemma gMaxMin_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ : ℝ) :
    gMaxMin g K₀ K₁ K₃ δ = sInf (g '' Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) := by rfl

/-- Two-sided overshoot condition $g_m > K_3 + \delta$ and $g_m^2 < K_1 - \delta$. -/
def HasTwoSidedOvershoot (g : ℝ → ℝ) (K₀ K₁ K₃ δ : ℝ) : Prop :=
  K₃ + δ < gMax g K₀ K₁ δ ∧ gMaxMin g K₀ K₁ K₃ δ < K₁ - δ

/-- Definitional unfolding of `HasTwoSidedOvershoot`. -/
lemma hasTwoSidedOvershoot_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ : ℝ) :
    HasTwoSidedOvershoot g K₀ K₁ K₃ δ =
      (K₃ + δ < gMax g K₀ K₁ δ ∧ gMaxMin g K₀ K₁ K₃ δ < K₁ - δ) := by rfl

@[simp, grind =]
lemma hasTwoSidedOvershoot_iff {g : ℝ → ℝ} {K₀ K₁ K₃ δ : ℝ} :
    HasTwoSidedOvershoot g K₀ K₁ K₃ δ ↔
      K₃ + δ < gMax g K₀ K₁ δ ∧ gMaxMin g K₀ K₁ K₃ δ < K₁ - δ := by rfl

/-- Largest maximizer $\underline{\kappa}(\beta)$ of $G(\beta, \cdot)$ on $[K_0, K_1 - \delta]$. -/
noncomputable def lowerKappa (g : ℝ → ℝ) (K₀ K₁ δ β : ℝ) : ℝ :=
  sSup { y ∈ Set.Icc K₀ (K₁ - δ) |
    pbcMap g β y = sSup (pbcMap g β '' Set.Icc K₀ (K₁ - δ)) }

/-- Definitional unfolding of `lowerKappa`. -/
lemma lowerKappa_def (g : ℝ → ℝ) (K₀ K₁ δ β : ℝ) :
    lowerKappa g K₀ K₁ δ β =
      sSup { y ∈ Set.Icc K₀ (K₁ - δ) |
        pbcMap g β y = sSup (pbcMap g β '' Set.Icc K₀ (K₁ - δ)) } := by rfl

/-- Smallest minimizer $\bar{\kappa}(\beta)$ of $G(\beta, \cdot)$ on $[K_3 + \delta, g_m]$. -/
noncomputable def upperKappa (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) : ℝ :=
  sInf { y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ) |
    pbcMap g β y = sInf (pbcMap g β '' Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) }

/-- Definitional unfolding of `upperKappa`. -/
lemma upperKappa_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    upperKappa g K₀ K₁ K₃ δ β =
      sInf { y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ) |
        pbcMap g β y = sInf (pbcMap g β '' Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) } := by rfl

namespace IsFourEquilibriaMap

section OvershootAndKappa

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Attainment of `gMax` at some point of $[K_0, K_1 - \delta]$. -/
theorem exists_mem_Icc_map_eq_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    ∃ xm ∈ Set.Icc K₀ (K₁ - δ), g xm = gMax g K₀ K₁ δ := by
  have hne : (Set.Icc K₀ (K₁ - δ)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [h.delta_lt_sub_K₁_K₀])
  obtain ⟨xm, hxm, heq⟩ := (isCompact_Icc.image h.continuous).sSup_mem (hne.image g)
  exact ⟨xm, hxm, heq.trans (gMax_def g K₀ K₁ δ).symm⟩

/-- Pointwise upper bound $g(x) \le g_m$ on $[K_0, K_1 - \delta]$. -/
theorem map_le_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Icc K₀ (K₁ - δ)) : g x ≤ gMax g K₀ K₁ δ := by
  rw [gMax_def]
  exact le_csSup (isCompact_Icc.image h.continuous).bddAbove (Set.mem_image_of_mem g hx)

/-- Lower bound $K_1 - \delta \le g_m$. -/
theorem sub_delta_le_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    K₁ - δ ≤ gMax g K₀ K₁ δ := by
  have hx : K₁ - δ ∈ Set.Icc K₀ (K₁ - δ) := ⟨by linarith [h.delta_lt_sub_K₁_K₀], le_rfl⟩
  rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
  · have hK₁ : K₁ ∈ Set.Icc K₀ (K₁ - δ) := ⟨h.lt_K₁.le, by linarith [hδ0]⟩
    linarith [h.map_le_gMax hK₁, h.map_K₁, hδ0]
  · have hpos : 0 < g (K₁ - δ) - (K₁ - δ) :=
      h.sub_pos_Ioo_K₀_K₁ ⟨by linarith [h.delta_lt_sub_K₁_K₀], by linarith⟩
    linarith [h.map_le_gMax hx, hpos]

/-- Upper bound $(g_m : \text{WithTop } \mathbb{R}) < K_4$ from invariance of $[K_0, K_4)$. -/
theorem gMax_coe_lt_K₄ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    (gMax g K₀ K₁ δ : WithTop ℝ) < K₄ := by
  obtain ⟨xm, hxm, heq⟩ := h.exists_mem_Icc_map_eq_gMax
  have hxm_mem : xm ∈ upperIco K₀ K₄ :=
    mem_upperIco.mpr ⟨hxm.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr
      (by linarith [hxm.2, h.delta_nonneg, h.lt_K₂, h.lt_K₃])) h.coe_lt_K₄⟩
  exact heq ▸ (mem_upperIco.mp (h.mapsTo hxm_mem)).2

/-- Attainment of `gMaxMin` when $K_3 + \delta \le g_m$. -/
theorem exists_mem_Icc_map_eq_gMaxMin (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hgm : K₃ + δ ≤ gMax g K₀ K₁ δ) :
    ∃ yn ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ), g yn = gMaxMin g K₀ K₁ K₃ δ := by
  have hne : (Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)).Nonempty := Set.nonempty_Icc.mpr hgm
  obtain ⟨yn, hyn, heq⟩ := (isCompact_Icc.image h.continuous).sInf_mem (hne.image g)
  exact ⟨yn, hyn, heq.trans (gMaxMin_def g K₀ K₁ K₃ δ).symm⟩

/-- Pointwise lower bound $g_m^2 \le g(x)$ on $[K_3 + \delta, g_m]$. -/
theorem gMaxMin_le_map (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {x : ℝ}
    (hx : x ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) : gMaxMin g K₀ K₁ K₃ δ ≤ g x := by
  rw [gMaxMin_def]
  exact csInf_le (isCompact_Icc.image h.continuous).bddBelow (Set.mem_image_of_mem g hx)

/-- Strict lower bound $K_0 < g_m^2$ when $K_3 + \delta \le g_m$. -/
theorem K₀_lt_gMaxMin (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hgm : K₃ + δ ≤ gMax g K₀ K₁ δ) : K₀ < gMaxMin g K₀ K₁ K₃ δ := by
  obtain ⟨yn, hyn, heq⟩ := h.exists_mem_Icc_map_eq_gMaxMin hgm
  have hyn_mem : yn ∈ upperIoo K₀ K₄ :=
    mem_upperIoo.mpr ⟨by linarith [hyn.1, h.delta_nonneg, h.lt_K₁, h.lt_K₂, h.lt_K₃],
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hyn.2) h.gMax_coe_lt_K₄⟩
  exact heq ▸ h.K₀_lt_map hyn_mem

/-- Controlled upper bound $G(\alpha, x) \le g_m$ on $[K_0, K_1 - \delta]$ for
$\alpha \in [0, 1]$. -/
theorem pbcMap_le_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α x : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc K₀ (K₁ - δ)) :
    pbcMap g α x ≤ gMax g K₀ K₁ δ := by
  rw [pbcMap_apply]
  nlinarith [h.map_le_gMax hx, h.sub_delta_le_gMax, hx.2, hα.1, sub_nonneg.mpr hα.2]

/-- Controlled lower bound $g_m^2 \le G(\alpha, x)$ on $[K_3 + \delta, g_m]$ under
`HasTwoSidedOvershoot` for $\alpha \in [0, 1]$. -/
theorem gMaxMin_le_pbcMap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hov : HasTwoSidedOvershoot g K₀ K₁ K₃ δ) {α x : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) :
    gMaxMin g K₀ K₁ K₃ δ ≤ pbcMap g α x := by
  have hov' := hasTwoSidedOvershoot_iff.mp hov
  rw [pbcMap_apply]
  nlinarith [h.gMaxMin_le_map hx, hov'.2, hx.1, h.lt_K₂, h.lt_K₃, h.delta_nonneg,
    hα.1, sub_nonneg.mpr hα.2]

/-- Forward invariance of the closed first trap $[K_1 - \delta, K_3 + \delta]$ for
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem mapsTo_pbcMap_Icc_firstTrap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Set.MapsTo (pbcMap g β) (Set.Icc (K₁ - δ) (K₃ + δ)) (Set.Icc (K₁ - δ) (K₃ + δ)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
    · subst hδ0; rw [sub_zero, add_zero, pbcMap_of_isFixedPt h.isFixedPt_K₁]
      exact ⟨le_rfl, (lt_trans h.lt_K₂ h.lt_K₃).le⟩
    · have hm := h.pbcMap_K₁_sub_delta_mem_Ioo hδ hβ
      exact ⟨hm.1.le, by linarith [hm.2, h.lt_K₃, h.delta_nonneg]⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx3
    · rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
      · subst hδ0; rw [sub_zero, add_zero, pbcMap_of_isFixedPt h.isFixedPt_K₃]
        exact ⟨(lt_trans h.lt_K₂ h.lt_K₃).le, le_rfl⟩
      · have hm := h.pbcMap_K₃_add_delta_mem_Ioo hδ hβ
        exact ⟨by linarith [hm.1, h.lt_K₂, h.delta_nonneg], hm.2.le⟩
    · have hm := h.mapsTo_pbcMap_Ioo_firstTrap hβ ⟨hx1, hx3⟩
      exact ⟨hm.1.le, hm.2.le⟩

/-- Forward invariance of $[g_m^2, g_m]$ under `pbcMap g α` for
$\alpha \in (\underline{\alpha}_0, 1)$ when `HasTwoSidedOvershoot` holds. -/
theorem mapsTo_pbcMap_Icc_gMaxMin_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hov : HasTwoSidedOvershoot g K₀ K₁ K₃ δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ))
      (Set.Icc (gMaxMin g K₀ K₁ K₃ δ) (gMax g K₀ K₁ δ)) := by
  have hov' := hasTwoSidedOvershoot_iff.mp hov
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨(lt_trans h.alphaZero_pos hα.1).le, hα.2.le⟩
  intro x hx
  rcases lt_or_ge x (K₁ - δ) with hx1 | hx1
  · have hK₀ : K₀ < x := lt_of_lt_of_le (h.K₀_lt_gMaxMin hov'.1.le) hx.1
    have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨hK₀, by linarith [hx1, h.delta_nonneg]⟩
    exact ⟨by linarith [hx.1, mul_pos (sub_pos.mpr hα.2) hdisp, pbcMap_sub_self g α x],
      h.pbcMap_le_gMax hα_Icc ⟨hK₀.le, hx1.le⟩⟩
  · rcases le_or_gt x (K₃ + δ) with hx3 | hx3
    · have hm := h.mapsTo_pbcMap_Icc_firstTrap hα ⟨hx1, hx3⟩
      exact ⟨by linarith [hm.1, hov'.2], by linarith [hm.2, hov'.1]⟩
    · have hx_up : x ∈ upperIoo K₃ K₄ :=
        mem_upperIoo.mpr ⟨by linarith [hx3, h.delta_nonneg],
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) h.gMax_coe_lt_K₄⟩
      have hdisp := h.sub_neg_upperIoo_K₃_K₄ hx_up
      exact ⟨h.gMaxMin_le_pbcMap hov hα_Icc ⟨hx3.le, hx.2⟩,
        by linarith [hx.2, mul_neg_of_pos_of_neg (sub_pos.mpr hα.2) hdisp,
          pbcMap_sub_self g α x]⟩

/-- Membership and maximum attainment of `lowerKappa`. -/
theorem lowerKappa_mem_and_eq_sSup (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (β : ℝ) :
    lowerKappa g K₀ K₁ δ β ∈ Set.Icc K₀ (K₁ - δ) ∧
      pbcMap g β (lowerKappa g K₀ K₁ δ β) = sSup (pbcMap g β '' Set.Icc K₀ (K₁ - δ)) := by
  set S : Set ℝ := { y ∈ Set.Icc K₀ (K₁ - δ) |
    pbcMap g β y = sSup (pbcMap g β '' Set.Icc K₀ (K₁ - δ)) }
  have hne_Icc : (Set.Icc K₀ (K₁ - δ)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [h.delta_lt_sub_K₁_K₀])
  obtain ⟨y₀, hy₀, heq₀⟩ :=
    (isCompact_Icc.image (continuous_pbcMap h.continuous β)).sSup_mem (hne_Icc.image _)
  have hS_ne : S.Nonempty := ⟨y₀, hy₀, heq₀⟩
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (continuous_pbcMap h.continuous β) continuous_const)
  have hS_bdd : BddAbove S := bddAbove_Icc.mono (Set.sep_subset _ _)
  have hmem : sSup S ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  simpa only [lowerKappa_def, S, Set.mem_ofPred_eq] using hmem

/-- Lower bound $x_m \le \underline{\kappa}(\beta)$ for any maximizer $g(x_m) = g_m$ on
$[K_0, K_1 - \delta]$ when $\beta \in (0, 1)$. -/
theorem le_lowerKappa_of_map_eq_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {xm β : ℝ}
    (hxm : xm ∈ Set.Icc K₀ (K₁ - δ)) (heq : g xm = gMax g K₀ K₁ δ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : xm ≤ lowerKappa g K₀ K₁ δ β := by
  obtain ⟨hκ_mem, hκ_eq⟩ := h.lowerKappa_mem_and_eq_sSup β
  by_contra hlt; push Not at hlt
  have hle_sup : pbcMap g β xm ≤ pbcMap g β (lowerKappa g K₀ K₁ δ β) := by
    rw [hκ_eq]
    exact le_csSup (isCompact_Icc.image (continuous_pbcMap h.continuous β)).bddAbove
      (Set.mem_image_of_mem _ hxm)
  have hg_le : g (lowerKappa g K₀ K₁ δ β) ≤ g xm := heq ▸ h.map_le_gMax hκ_mem
  rw [pbcMap_apply, pbcMap_apply] at hle_sup
  nlinarith [hβ.1, sub_pos.mpr hβ.2]

/-- Membership and minimum attainment of `upperKappa` when $K_3 + \delta \le g_m$. -/
theorem upperKappa_mem_and_eq_sInf (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hgm : K₃ + δ ≤ gMax g K₀ K₁ δ) (β : ℝ) :
    upperKappa g K₀ K₁ K₃ δ β ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ) ∧
      pbcMap g β (upperKappa g K₀ K₁ K₃ δ β) =
        sInf (pbcMap g β '' Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) := by
  set S : Set ℝ := { y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ) |
    pbcMap g β y = sInf (pbcMap g β '' Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)) }
  have hne_Icc : (Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ)).Nonempty := Set.nonempty_Icc.mpr hgm
  obtain ⟨y₀, hy₀, heq₀⟩ :=
    (isCompact_Icc.image (continuous_pbcMap h.continuous β)).sInf_mem (hne_Icc.image _)
  have hS_ne : S.Nonempty := ⟨y₀, hy₀, heq₀⟩
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq (continuous_pbcMap h.continuous β) continuous_const)
  have hS_bdd : BddBelow S := bddBelow_Icc.mono (Set.sep_subset _ _)
  have hmem : sInf S ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  simpa only [upperKappa_def, S, Set.mem_ofPred_eq] using hmem

end OvershootAndKappa

end IsFourEquilibriaMap

/-! ### 2. Attracting-Set Sequences, Stopping Time, and Limits -/

private def dStepSet (g : ℝ → ℝ) (K₀ β d c : ℝ) : Set ℝ :=
  { x ∈ Set.Ioo K₀ d | ∀ y ∈ Set.Icc x d, pbcMap g β y ≤ c }

private def cStepSet (g : ℝ → ℝ) (gm β d' c : ℝ) : Set ℝ :=
  { x ∈ Set.Ioo c gm | ∀ y ∈ Set.Icc c x, d' ≤ pbcMap g β y }

private noncomputable def nextD (g : ℝ → ℝ) (K₀ β d c : ℝ) : ℝ :=
  @ite ℝ ((∀ y ∈ Set.Icc K₀ d, pbcMap g β y ≤ c) ∨ dStepSet g K₀ β d c = ∅)
    (Classical.propDecidable _) d (sInf (dStepSet g K₀ β d c))

private noncomputable def nextC (g : ℝ → ℝ) (gm β d' c : ℝ) : ℝ :=
  @ite ℝ ((∀ y ∈ Set.Ico c gm, d' ≤ pbcMap g β y) ∨ cStepSet g gm β d' c = ∅)
    (Classical.propDecidable _) c (sSup (cStepSet g gm β d' c))

/-- Recursive pair $(d_k(\beta), c_k(\beta))$ of attracting-interval endpoints. -/
noncomputable def dcPair (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (K₁ - δ, K₃ + δ)
  | k + 1 =>
    let p := dcPair g K₀ K₁ K₃ δ β k
    let d' := nextD g K₀ β p.1 p.2
    (d', nextC g (gMax g K₀ K₁ δ) β d' p.2)

/-- Left endpoint sequence $d_k(\beta)$ of the attracting-set construction. -/
noncomputable def dSeq (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) (k : ℕ) : ℝ :=
  (dcPair g K₀ K₁ K₃ δ β k).1

/-- Right endpoint sequence $c_k(\beta)$ of the attracting-set construction. -/
noncomputable def cSeq (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) (k : ℕ) : ℝ :=
  (dcPair g K₀ K₁ K₃ δ β k).2

/-- Unapplied definitional unfolding of `dSeq`. -/
lemma dSeq_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    dSeq g K₀ K₁ K₃ δ β = fun k ↦ (dcPair g K₀ K₁ K₃ δ β k).1 := by rfl

/-- Unapplied definitional unfolding of `cSeq`. -/
lemma cSeq_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    cSeq g K₀ K₁ K₃ δ β = fun k ↦ (dcPair g K₀ K₁ K₃ δ β k).2 := by rfl

@[simp, grind =]
lemma dcPair_zero (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    dcPair g K₀ K₁ K₃ δ β 0 = (K₁ - δ, K₃ + δ) := by rfl

@[simp, grind =]
lemma dSeq_zero (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    dSeq g K₀ K₁ K₃ δ β 0 = K₁ - δ := by rfl

@[simp, grind =]
lemma cSeq_zero (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    cSeq g K₀ K₁ K₃ δ β 0 = K₃ + δ := by rfl

private lemma dSeq_succ_eq_nextD (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) (k : ℕ) :
    dSeq g K₀ K₁ K₃ δ β (k + 1) =
      nextD g K₀ β (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k) := rfl

private lemma cSeq_succ_eq_nextC (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) (k : ℕ) :
    cSeq g K₀ K₁ K₃ δ β (k + 1) =
      nextC g (gMax g K₀ K₁ δ) β (dSeq g K₀ K₁ K₃ δ β (k + 1))
        (cSeq g K₀ K₁ K₃ δ β k) := rfl

/-- Set $\mathcal{S}(\beta)$ of positive integers where $d_k(\beta) = d_{k+1}(\beta)$ or
$c_k(\beta) = c_{k+1}(\beta)$. -/
def stopSet (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) : Set ℕ :=
  { k : ℕ | 1 ≤ k ∧
    (dSeq g K₀ K₁ K₃ δ β k = dSeq g K₀ K₁ K₃ δ β (k + 1) ∨
      cSeq g K₀ K₁ K₃ δ β k = cSeq g K₀ K₁ K₃ δ β (k + 1)) }

/-- Definitional unfolding of `stopSet`. -/
lemma stopSet_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    stopSet g K₀ K₁ K₃ δ β =
      { k : ℕ | 1 ≤ k ∧
        (dSeq g K₀ K₁ K₃ δ β k = dSeq g K₀ K₁ K₃ δ β (k + 1) ∨
          cSeq g K₀ K₁ K₃ δ β k = cSeq g K₀ K₁ K₃ δ β (k + 1)) } := by rfl

@[simp, grind =]
lemma mem_stopSet_iff {g : ℝ → ℝ} {K₀ K₁ K₃ δ β : ℝ} {k : ℕ} :
    k ∈ stopSet g K₀ K₁ K₃ δ β ↔
      1 ≤ k ∧
        (dSeq g K₀ K₁ K₃ δ β k = dSeq g K₀ K₁ K₃ δ β (k + 1) ∨
          cSeq g K₀ K₁ K₃ δ β k = cSeq g K₀ K₁ K₃ δ β (k + 1)) := by rfl

/-- Stopping index $k_0(\beta) = \inf \mathcal{S}(\beta) \in \mathbb{N}_\infty$ ($\top$ when
$\mathcal{S}(\beta) = \emptyset$). -/
noncomputable def kZero (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' stopSet g K₀ K₁ K₃ δ β)

/-- Definitional unfolding of `kZero`. -/
lemma kZero_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    kZero g K₀ K₁ K₃ δ β = sInf ((Nat.cast : ℕ → ℕ∞) '' stopSet g K₀ K₁ K₃ δ β) := by rfl

/-- Limit $\hat{d}(\beta) = \inf_{k \in \mathbb{N}} d_k(\beta)$ of the left endpoints. -/
noncomputable def dLim (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) : ℝ :=
  ⨅ k : ℕ, dSeq g K₀ K₁ K₃ δ β k

/-- Definitional unfolding of `dLim`. -/
lemma dLim_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    dLim g K₀ K₁ K₃ δ β = ⨅ k : ℕ, dSeq g K₀ K₁ K₃ δ β k := by rfl

/-- Limit $\hat{c}(\beta) = \sup_{k \in \mathbb{N}} c_k(\beta)$ of the right endpoints. -/
noncomputable def cLim (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) : ℝ :=
  ⨆ k : ℕ, cSeq g K₀ K₁ K₃ δ β k

/-- Definitional unfolding of `cLim`. -/
lemma cLim_def (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) :
    cLim g K₀ K₁ K₃ δ β = ⨆ k : ℕ, cSeq g K₀ K₁ K₃ δ β k := by rfl

/-! ### 3. Step Mechanics and Properties of $(d_k(\beta))$ and $(c_k(\beta))$ -/

private lemma nextD_mem_and_le {g : ℝ → ℝ} {K₀ β d c : ℝ} (hg : Continuous g)
    (hfix₀ : Function.IsFixedPt g K₀) (hK₀d : K₀ < d) (hK₀c : K₀ ≤ c)
    (hdc : pbcMap g β d ≤ c) :
    K₀ < nextD g K₀ β d c ∧ nextD g K₀ β d c ≤ d ∧
      (∀ y ∈ Set.Icc (nextD g K₀ β d c) d, pbcMap g β y ≤ c) ∧
      (nextD g K₀ β d c < d → pbcMap g β (nextD g K₀ β d c) = c) := by
  classical
  dsimp only [nextD]
  split_ifs with hcond
  · refine ⟨hK₀d, le_rfl, fun y hy ↦ ?_, fun hlt ↦ False.elim (hlt.ne rfl)⟩
    have hyd : y = d := le_antisymm hy.2 hy.1
    exact hyd ▸ hdc
  · push Not at hcond
    obtain ⟨⟨ystar, hystar_mem, hystar_gt⟩, hne⟩ := hcond
    have hK₀_lt_ystar : K₀ < ystar := by
      rcases eq_or_lt_of_le hystar_mem.1 with rfl | hlt
      · rw [pbcMap_of_isFixedPt hfix₀] at hystar_gt; exact False.elim (not_lt_of_ge hK₀c hystar_gt)
      · exact hlt
    have hbdd_below : ∀ x ∈ dStepSet g K₀ β d c, ystar ≤ x := by
      intro x hx; by_contra hlt; push Not at hlt
      exact not_le_of_gt hystar_gt (hx.2 ystar ⟨hlt.le, hystar_mem.2⟩)
    have hbdd : BddBelow (dStepSet g K₀ β d c) := ⟨ystar, hbdd_below⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have hinf_lt : sInf (dStepSet g K₀ β d c) < d := lt_of_le_of_lt (csInf_le hbdd hx₀) hx₀.1.2
    have hK₀_lt : K₀ < sInf (dStepSet g K₀ β d c) :=
      lt_of_lt_of_le hK₀_lt_ystar (le_csInf ⟨x₀, hx₀⟩ hbdd_below)
    have hval_le : ∀ y ∈ Set.Icc (sInf (dStepSet g K₀ β d c)) d, pbcMap g β y ≤ c := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with heq | hgt
      · have hcl : IsClosed { z : ℝ | pbcMap g β z ≤ c } :=
          isClosed_le (continuous_pbcMap hg β) continuous_const
        have hsub : Set.Ioc (sInf (dStepSet g K₀ β d c)) d ⊆ { z : ℝ | pbcMap g β z ≤ c } := by
          intro z hz
          obtain ⟨x₁, hx₁_mem, hx₁_lt⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hz.1
          exact hx₁_mem.2 z ⟨hx₁_lt.le, hz.2⟩
        have hcl_sub := hcl.closure_subset_iff.mpr hsub
        rw [closure_Ioc hinf_lt.ne] at hcl_sub
        exact hcl_sub ⟨heq.le, hy.2⟩
      · obtain ⟨x₁, hx₁_mem, hx₁_lt⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hgt
        exact hx₁_mem.2 y ⟨hx₁_lt.le, hy.2⟩
    refine ⟨hK₀_lt, hinf_lt.le, hval_le, fun _ ↦ ?_⟩
    have hle_c := hval_le _ ⟨le_rfl, hinf_lt.le⟩
    rcases eq_or_lt_of_le hle_c with heq | hlt_c
    · exact heq
    · have hmem_nhds : { z : ℝ | pbcMap g β z < c } ∈ nhds (sInf (dStepSet g K₀ β d c)) :=
        (isOpen_lt (continuous_pbcMap hg β) continuous_const).mem_nhds hlt_c
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
      let x' : ℝ := max ((K₀ + sInf (dStepSet g K₀ β d c)) / 2)
        (sInf (dStepSet g K₀ β d c) - r / 2)
      have hx'_lt : x' < sInf (dStepSet g K₀ β d c) := max_lt (by linarith) (by linarith)
      have hx'_mem : x' ∈ dStepSet g K₀ β d c := by
        refine ⟨⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), lt_trans hx'_lt hinf_lt⟩,
          fun y hy ↦ ?_⟩
        rcases le_or_gt (sInf (dStepSet g K₀ β d c)) y with hge | hlt_y
        · exact hval_le y ⟨hge, hy.2⟩
        · have hdist : dist y (sInf (dStepSet g K₀ β d c)) < r := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_y)]
            linarith [le_trans (le_max_right _ _) hy.1]
          exact (hr_sub hdist).le
      exact False.elim (not_lt_of_ge (csInf_le hbdd hx'_mem) hx'_lt)

private lemma dStepSet_nonempty_of_lt {g : ℝ → ℝ} {K₀ β d c : ℝ} (hg : Continuous g)
    (hK₀d : K₀ < d) (hlt : pbcMap g β d < c) : (dStepSet g K₀ β d c).Nonempty := by
  have hmem_nhds : { z : ℝ | pbcMap g β z < c } ∈ nhds d :=
    (isOpen_lt (continuous_pbcMap hg β) continuous_const).mem_nhds hlt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let x' : ℝ := max ((K₀ + d) / 2) (d - r / 2)
  have hx'_lt : x' < d := max_lt (by linarith) (by linarith)
  refine ⟨x', ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hx'_lt⟩, fun y hy ↦ ?_⟩
  have hdist : dist y d < r := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [le_trans (le_max_right _ _) hy.1]
  exact (hr_sub hdist).le

private lemma nextD_eq_self_iff_of_lt {g : ℝ → ℝ} {K₀ β d c : ℝ} (hg : Continuous g)
    (hK₀d : K₀ < d) (hlt : pbcMap g β d < c) :
    nextD g K₀ β d c = d ↔ ∀ y ∈ Set.Icc K₀ d, pbcMap g β y ≤ c := by
  classical
  have hne := dStepSet_nonempty_of_lt hg hK₀d hlt
  dsimp only [nextD]
  split_ifs with hcond
  · exact ⟨fun _ ↦ hcond.resolve_right hne.ne_empty, fun _ ↦ rfl⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    have hbdd : BddBelow (dStepSet g K₀ β d c) := ⟨K₀, fun x hx ↦ hx.1.1.le⟩
    have hinf_lt : sInf (dStepSet g K₀ β d c) < d := lt_of_le_of_lt (csInf_le hbdd hx₀) hx₀.1.2
    exact ⟨fun heq ↦ False.elim (hinf_lt.ne heq), fun hall ↦ False.elim (hcond (Or.inl hall))⟩

private lemma nextC_mem_and_ge {g : ℝ → ℝ} {gm β d' c : ℝ} (hg : Continuous g)
    (hcd : d' ≤ pbcMap g β c) :
    c ≤ nextC g gm β d' c ∧
      (∀ y ∈ Set.Icc c (nextC g gm β d' c), d' ≤ pbcMap g β y) ∧
      (c < nextC g gm β d' c →
        nextC g gm β d' c < gm ∧ pbcMap g β (nextC g gm β d' c) = d') := by
  classical
  dsimp only [nextC]
  split_ifs with hcond
  · refine ⟨le_rfl, fun y hy ↦ ?_, fun hlt ↦ False.elim (hlt.ne rfl)⟩
    have hyc : y = c := le_antisymm hy.2 hy.1
    exact hyc ▸ hcd
  · push Not at hcond
    obtain ⟨⟨ystar, hystar_mem, hystar_lt⟩, hne⟩ := hcond
    have hc_lt_ystar : c < ystar := by
      rcases eq_or_lt_of_le hystar_mem.1 with rfl | hlt
      · exact False.elim (not_lt_of_ge hcd hystar_lt)
      · exact hlt
    have hbdd_above : ∀ x ∈ cStepSet g gm β d' c, x ≤ ystar := by
      intro x hx; by_contra hgt; push Not at hgt
      exact not_le_of_gt hystar_lt (hx.2 ystar ⟨hystar_mem.1, hgt.le⟩)
    have hbdd : BddAbove (cStepSet g gm β d' c) := ⟨ystar, hbdd_above⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have hc_lt : c < sSup (cStepSet g gm β d' c) := lt_of_lt_of_le hx₀.1.1 (le_csSup hbdd hx₀)
    have hsup_lt_gm : sSup (cStepSet g gm β d' c) < gm :=
      lt_of_le_of_lt (csSup_le ⟨x₀, hx₀⟩ hbdd_above) hystar_mem.2
    have hval_ge : ∀ y ∈ Set.Icc c (sSup (cStepSet g gm β d' c)), d' ≤ pbcMap g β y := by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with heq | hlt_y
      · have hcl : IsClosed { z : ℝ | d' ≤ pbcMap g β z } :=
          isClosed_le continuous_const (continuous_pbcMap hg β)
        have hsub : Set.Ico c (sSup (cStepSet g gm β d' c)) ⊆ { z : ℝ | d' ≤ pbcMap g β z } := by
          intro z hz
          obtain ⟨x₁, hx₁_mem, hx₁_gt⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hz.2
          exact hx₁_mem.2 z ⟨hz.1, hx₁_gt.le⟩
        have hcl_sub := hcl.closure_subset_iff.mpr hsub
        rw [closure_Ico hc_lt.ne] at hcl_sub
        exact hcl_sub ⟨hy.1, heq.le⟩
      · obtain ⟨x₁, hx₁_mem, hx₁_gt⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hlt_y
        exact hx₁_mem.2 y ⟨hy.1, hx₁_gt.le⟩
    refine ⟨hc_lt.le, hval_ge, fun _ ↦ ⟨hsup_lt_gm, ?_⟩⟩
    have hge_d := hval_ge _ ⟨hc_lt.le, le_rfl⟩
    rcases eq_or_lt_of_le hge_d with heq | hgt_d
    · exact heq.symm
    · have hmem_nhds : { z : ℝ | d' < pbcMap g β z } ∈ nhds (sSup (cStepSet g gm β d' c)) :=
        (isOpen_lt continuous_const (continuous_pbcMap hg β)).mem_nhds hgt_d
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
      let x' : ℝ := min ((sSup (cStepSet g gm β d' c) + gm) / 2)
        (sSup (cStepSet g gm β d' c) + r / 2)
      have hx'_gt : sSup (cStepSet g gm β d' c) < x' := lt_min (by linarith) (by linarith)
      have hx'_mem : x' ∈ cStepSet g gm β d' c := by
        refine ⟨⟨lt_trans hc_lt hx'_gt, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩,
          fun y hy ↦ ?_⟩
        rcases le_or_gt y (sSup (cStepSet g gm β d' c)) with hle_y | hgt_y
        · exact hval_ge y ⟨hy.1, hle_y⟩
        · have hdist : dist y (sSup (cStepSet g gm β d' c)) < r := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt_y)]
            linarith [le_trans hy.2 (min_le_right _ _)]
          exact (hr_sub hdist).le
      exact False.elim (not_lt_of_ge (le_csSup hbdd hx'_mem) hx'_gt)

private lemma cStepSet_nonempty_of_gt {g : ℝ → ℝ} {gm β d' c : ℝ} (hg : Continuous g)
    (hcgm : c < gm) (hgt : d' < pbcMap g β c) : (cStepSet g gm β d' c).Nonempty := by
  have hmem_nhds : { z : ℝ | d' < pbcMap g β z } ∈ nhds c :=
    (isOpen_lt continuous_const (continuous_pbcMap hg β)).mem_nhds hgt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let x' : ℝ := min ((c + gm) / 2) (c + r / 2)
  have hx'_gt : c < x' := lt_min (by linarith) (by linarith)
  refine ⟨x', ⟨hx'_gt, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, fun y hy ↦ ?_⟩
  have hdist : dist y c < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [le_trans hy.2 (min_le_right _ _)]
  exact (hr_sub hdist).le

private lemma nextC_eq_self_iff_of_gt {g : ℝ → ℝ} {gm β d' c : ℝ} (hg : Continuous g)
    (hgt : d' < pbcMap g β c) :
    nextC g gm β d' c = c ↔ ∀ y ∈ Set.Ico c gm, d' ≤ pbcMap g β y := by
  classical
  dsimp only [nextC]
  split_ifs with hcond
  · refine ⟨fun _ y hy ↦ ?_, fun _ ↦ rfl⟩
    have hcgm : c < gm := lt_of_le_of_lt hy.1 hy.2
    exact (hcond.resolve_right (cStepSet_nonempty_of_gt hg hcgm hgt).ne_empty) y hy
  · push Not at hcond
    obtain ⟨x₀, hx₀⟩ := hcond.2
    have hbdd : BddAbove (cStepSet g gm β d' c) := ⟨gm, fun x hx ↦ hx.1.2.le⟩
    have hc_lt : c < sSup (cStepSet g gm β d' c) := lt_of_lt_of_le hx₀.1.1 (le_csSup hbdd hx₀)
    exact ⟨fun heq ↦ False.elim (hc_lt.ne' heq),
      fun hall ↦ False.elim (by obtain ⟨y, hy, hlt⟩ := hcond.1; exact not_lt_of_ge (hall y hy) hlt)⟩

namespace IsFourEquilibriaMap

section AttractingSeqProps

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Endpoint base inequalities $G(\beta, K_1 - \delta) < K_3 + \delta$ and
$K_1 - \delta < G(\beta, K_3 + \delta)$ for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem pbcMap_endpoints_lt_of_mem_Ioo_alphaZero (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    pbcMap g β (K₁ - δ) < K₃ + δ ∧ K₁ - δ < pbcMap g β (K₃ + δ) := by
  rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
  · subst hδ0
    rw [sub_zero, add_zero, pbcMap_of_isFixedPt h.isFixedPt_K₁, pbcMap_of_isFixedPt h.isFixedPt_K₃]
    exact ⟨lt_trans h.lt_K₂ h.lt_K₃, lt_trans h.lt_K₂ h.lt_K₃⟩
  · have hm₁ := h.pbcMap_K₁_sub_delta_mem_Ioo hδ hβ
    have hm₃ := h.pbcMap_K₃_add_delta_mem_Ioo hδ hβ
    exact ⟨by linarith [hm₁.2, h.lt_K₃, h.delta_nonneg],
      by linarith [hm₃.1, h.lt_K₂, h.delta_nonneg]⟩

private lemma dcSeq_core (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ)) (k : ℕ) :
    (K₀ < dSeq g K₀ K₁ K₃ δ β k ∧ dSeq g K₀ K₁ K₃ δ β k ≤ K₁ - δ) ∧
      K₃ + δ ≤ cSeq g K₀ K₁ K₃ δ β k ∧
      (pbcMap g β (dSeq g K₀ K₁ K₃ δ β k) ≤ cSeq g K₀ K₁ K₃ δ β k ∧
        dSeq g K₀ K₁ K₃ δ β k ≤ pbcMap g β (cSeq g K₀ K₁ K₃ δ β k)) ∧
      (dSeq g K₀ K₁ K₃ δ β (k + 1) ≤ dSeq g K₀ K₁ K₃ δ β k ∧
        cSeq g K₀ K₁ K₃ δ β k ≤ cSeq g K₀ K₁ K₃ δ β (k + 1)) ∧
      (∀ y ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ β (k + 1)) (dSeq g K₀ K₁ K₃ δ β k),
        pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β k) ∧
      (∀ y ∈ Set.Icc (cSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β (k + 1)),
        dSeq g K₀ K₁ K₃ δ β (k + 1) ≤ pbcMap g β y) ∧
      (dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k →
        pbcMap g β (dSeq g K₀ K₁ K₃ δ β (k + 1)) = cSeq g K₀ K₁ K₃ δ β k) ∧
      (cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1) →
        cSeq g K₀ K₁ K₃ δ β (k + 1) < gMax g K₀ K₁ δ ∧
          pbcMap g β (cSeq g K₀ K₁ K₃ δ β (k + 1)) = dSeq g K₀ K₁ K₃ δ β (k + 1)) := by
  have hstep : ∀ d c : ℝ, K₀ < d → d ≤ K₁ - δ → K₃ + δ ≤ c →
      pbcMap g β d ≤ c → d ≤ pbcMap g β c →
      let d' := nextD g K₀ β d c
      let c' := nextC g (gMax g K₀ K₁ δ) β d' c
      (K₀ < d' ∧ d' ≤ d) ∧ c ≤ c' ∧ (pbcMap g β d' ≤ c' ∧ d' ≤ pbcMap g β c') ∧
        (∀ y ∈ Set.Icc d' d, pbcMap g β y ≤ c) ∧
        (∀ y ∈ Set.Icc c c', d' ≤ pbcMap g β y) ∧
        (d' < d → pbcMap g β d' = c) ∧
        (c < c' → c' < gMax g K₀ K₁ δ ∧ pbcMap g β c' = d') := by
    intro d c hK₀d _ hK₃c hdc hcd
    have hK₀c : K₀ ≤ c := by linarith [h.lt_K₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg]
    obtain ⟨hK₀d', hd'd, hval_d, heq_d⟩ :=
      nextD_mem_and_le h.continuous h.isFixedPt_K₀ hK₀d hK₀c hdc
    obtain ⟨hcc', hval_c, heq_c⟩ := nextC_mem_and_ge h.continuous (le_trans hd'd hcd)
    exact ⟨⟨hK₀d', hd'd⟩, hcc',
      ⟨le_trans (hval_d _ ⟨le_rfl, hd'd⟩) hcc', hval_c _ ⟨hcc', le_rfl⟩⟩,
      hval_d, hval_c, heq_d, heq_c⟩
  induction k with
  | zero =>
    have hK₀d₀ : K₀ < K₁ - δ := by linarith [h.delta_lt_sub_K₁_K₀]
    obtain ⟨⟨_, hd1⟩, hc1, _, hvd, hvc, hed, hec⟩ :=
      hstep (K₁ - δ) (K₃ + δ) hK₀d₀ le_rfl le_rfl hd0 hc0
    simp only [dSeq_zero, cSeq_zero, dSeq_succ_eq_nextD, cSeq_succ_eq_nextC] at *
    exact ⟨⟨hK₀d₀, le_rfl⟩, le_rfl, ⟨hd0, hc0⟩, ⟨hd1, hc1⟩, hvd, hvc, hed, hec⟩
  | succ k ih =>
    obtain ⟨⟨hK₀d, hd_top⟩, hc_bot, ⟨_, _⟩, ⟨hd_le, hc_le⟩, hvd, hvc, _, _⟩ := ih
    have hd_next_K₀ : K₀ < dSeq g K₀ K₁ K₃ δ β (k + 1) := by
      rw [dSeq_succ_eq_nextD]
      exact (nextD_mem_and_le h.continuous h.isFixedPt_K₀ hK₀d
        (by linarith [h.lt_K₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hc_bot])
        (hvd _ ⟨hd_le, le_rfl⟩)).1
    have hd_next_top : dSeq g K₀ K₁ K₃ δ β (k + 1) ≤ K₁ - δ := le_trans hd_le hd_top
    have hc_next_bot : K₃ + δ ≤ cSeq g K₀ K₁ K₃ δ β (k + 1) := le_trans hc_bot hc_le
    have hdc_next : pbcMap g β (dSeq g K₀ K₁ K₃ δ β (k + 1)) ≤ cSeq g K₀ K₁ K₃ δ β (k + 1) :=
      le_trans (hvd _ ⟨le_rfl, hd_le⟩) hc_le
    have hcd_next : dSeq g K₀ K₁ K₃ δ β (k + 1) ≤ pbcMap g β (cSeq g K₀ K₁ K₃ δ β (k + 1)) :=
      hvc _ ⟨hc_le, le_rfl⟩
    obtain ⟨⟨_, hd2⟩, hc2, _, hvd2, hvc2, hed2, hec2⟩ :=
      hstep _ _ hd_next_K₀ hd_next_top hc_next_bot hdc_next hcd_next
    simp only [dSeq_succ_eq_nextD, cSeq_succ_eq_nextC] at *
    exact ⟨⟨hd_next_K₀, hd_next_top⟩, hc_next_bot, ⟨hdc_next, hcd_next⟩, ⟨hd2, hc2⟩,
      hvd2, hvc2, hed2, hec2⟩

/-- Membership $d_k(\beta) \in (K_0, K_1 - \delta]$ for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem dSeq_mem_Ioc (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    dSeq g K₀ K₁ K₃ δ β k ∈ Set.Ioc K₀ (K₁ - δ) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact (h.dcSeq_core hd0.le hc0.le k).1

/-- Lower bound $K_3 + \delta \le c_k(\beta)$ for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem add_delta_le_cSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    K₃ + δ ≤ cSeq g K₀ K₁ K₃ δ β k := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact (h.dcSeq_core hd0.le hc0.le k).2.1

/-- Upper bound $c_k(\beta) \le g_m$ when $K_3 + \delta \le g_m$ and
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem cSeq_le_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hgm : K₃ + δ ≤ gMax g K₀ K₁ δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    cSeq g K₀ K₁ K₃ δ β k ≤ gMax g K₀ K₁ δ := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  induction k with
  | zero => simpa using hgm
  | succ k ih =>
    have hcore := h.dcSeq_core hd0.le hc0.le k
    rcases eq_or_lt_of_le hcore.2.2.2.1.2 with heq | hlt
    · exact heq ▸ ih
    · exact (hcore.2.2.2.2.2.2.2 hlt).1.le

/-- `dSeq` is antitone for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem antitone_dSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Antitone (dSeq g K₀ K₁ K₃ δ β) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact antitone_nat_of_succ_le fun k ↦ (h.dcSeq_core hd0.le hc0.le k).2.2.2.1.1

/-- `cSeq` is monotone for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem monotone_cSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Monotone (cSeq g K₀ K₁ K₃ δ β) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact monotone_nat_of_le_succ fun k ↦ (h.dcSeq_core hd0.le hc0.le k).2.2.2.1.2

private lemma pbcMap_le_cSeq_pred_core (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ)) :
    ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (K₁ - δ),
      pbcMap g β x ≤ cSeq g K₀ K₁ K₃ δ β (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro x hx; simp only [Nat.add_sub_cancel]
    have hcore := h.dcSeq_core hd0 hc0 k
    rcases le_or_gt x (dSeq g K₀ K₁ K₃ δ β k) with hxk | hxk
    · exact hcore.2.2.2.2.1 x ⟨hx.1, hxk⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [dSeq_zero] at hxk; exact False.elim (not_lt_of_ge hx.2 hxk)
      · have hprev := (h.dcSeq_core hd0 hc0 (k - 1)).2.2.2.1.2
        rw [Nat.sub_add_cancel hk_pos] at hprev
        exact le_trans (ih hk_pos x ⟨hxk.le, hx.2⟩) hprev

private lemma dSeq_le_pbcMap_core (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ)) :
    ∀ k : ℕ, ∀ x ∈ Set.Icc (K₃ + δ) (cSeq g K₀ K₁ K₃ δ β k),
      dSeq g K₀ K₁ K₃ δ β k ≤ pbcMap g β x := by
  intro k
  induction k with
  | zero =>
    intro x hx; simp only [dSeq_zero, cSeq_zero] at hx ⊢
    have hx_eq : x = K₃ + δ := le_antisymm hx.2 hx.1
    exact hx_eq ▸ hc0
  | succ k ih =>
    intro x hx
    have hcore := h.dcSeq_core hd0 hc0 k
    rcases le_or_gt x (cSeq g K₀ K₁ K₃ δ β k) with hxk | hxk
    · exact le_trans hcore.2.2.2.1.1 (ih x ⟨hx.1, hxk⟩)
    · exact hcore.2.2.2.2.2.1 x ⟨hxk.le, hx.2⟩

/-- Sharp non-strict upper bound $G(\beta, x) \le c_{k-1}(\beta)$ on $[d_k(\beta), K_1 - \delta]$
for $1 \le k$ and $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem pbcMap_le_cSeq_pred (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (K₁ - δ)) :
    pbcMap g β x ≤ cSeq g K₀ K₁ K₃ δ β (k - 1) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact h.pbcMap_le_cSeq_pred_core hd0.le hc0.le k hk x hx

/-- Sharp non-strict lower bound $d_k(\beta) \le G(\beta, x)$ on $[K_3 + \delta, c_k(\beta)]$ for
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem dSeq_le_pbcMap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (K₃ + δ) (cSeq g K₀ K₁ K₃ δ β k)) :
    dSeq g K₀ K₁ K₃ δ β k ≤ pbcMap g β x := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact h.dSeq_le_pbcMap_core hd0.le hc0.le k x hx

/-- Boundary identity $G(\beta, d_{k+1}(\beta)) = c_k(\beta)$ whenever
$d_{k+1}(\beta) < d_k(\beta)$. -/
theorem pbcMap_dSeq_succ_eq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k : ℕ}
    (hlt : dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k) :
    pbcMap g β (dSeq g K₀ K₁ K₃ δ β (k + 1)) = cSeq g K₀ K₁ K₃ δ β k := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact (h.dcSeq_core hd0.le hc0.le k).2.2.2.2.2.2.1 hlt

/-- Boundary identity $G(\beta, c_{k+1}(\beta)) = d_{k+1}(\beta)$ and $c_{k+1}(\beta) < g_m$
whenever $c_k(\beta) < c_{k+1}(\beta)$. -/
theorem pbcMap_cSeq_succ_eq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k : ℕ}
    (hlt : cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1)) :
    cSeq g K₀ K₁ K₃ δ β (k + 1) < gMax g K₀ K₁ δ ∧
      pbcMap g β (cSeq g K₀ K₁ K₃ δ β (k + 1)) = dSeq g K₀ K₁ K₃ δ β (k + 1) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact (h.dcSeq_core hd0.le hc0.le k).2.2.2.2.2.2.2 hlt

private lemma cSeq_le_max_gMax (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ)) (k : ℕ) :
    cSeq g K₀ K₁ K₃ δ β k ≤ max (K₃ + δ) (gMax g K₀ K₁ δ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcore := h.dcSeq_core hd0 hc0 k
    rcases eq_or_lt_of_le hcore.2.2.2.1.2 with heq | hlt
    · exact heq ▸ ih
    · exact le_trans (hcore.2.2.2.2.2.2.2 hlt).1.le (le_max_right _ _)

private lemma cSeq_coe_lt_K₄ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    (cSeq g K₀ K₁ K₃ δ β k : WithTop ℝ) < K₄ := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (h.cSeq_le_max_gMax hd0.le hc0.le k))
    (max_lt_iff.mpr ⟨h.add_delta_coe_lt_K₄, h.gMax_coe_lt_K₄⟩)

/-- Forward invariance of $[d_k(\beta), c_{k-1}(\beta)]$ under `pbcMap g β` for $1 \le k$ and
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem mapsTo_pbcMap_Icc_dSeq_cSeq_pred (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k : ℕ} (hk : 1 ≤ k) :
    Set.MapsTo (pbcMap g β) (Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β (k - 1)))
      (Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β (k - 1))) := by
  intro x hx
  have hdk := h.dSeq_mem_Ioc hβ k
  have hck := h.add_delta_le_cSeq hβ (k - 1)
  rcases lt_or_ge x (K₁ - δ) with hx1 | hx1
  · have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨lt_of_lt_of_le hdk.1 hx.1, by linarith [hx1, h.delta_nonneg]⟩
    exact ⟨by linarith [hx.1, mul_pos (sub_pos.mpr hβ.2) hdisp, pbcMap_sub_self g β x],
      h.pbcMap_le_cSeq_pred hβ hk ⟨hx.1, hx1.le⟩⟩
  · rcases le_or_gt x (K₃ + δ) with hx3 | hx3
    · have hm := h.mapsTo_pbcMap_Icc_firstTrap hβ ⟨hx1, hx3⟩
      exact ⟨le_trans hdk.2 hm.1, le_trans hm.2 hck⟩
    · have hx_up : x ∈ upperIoo K₃ K₄ :=
        mem_upperIoo.mpr ⟨by linarith [hx3, h.delta_nonneg],
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) (h.cSeq_coe_lt_K₄ hβ (k - 1))⟩
      have hdisp := h.sub_neg_upperIoo_K₃_K₄ hx_up
      have hle_dk : dSeq g K₀ K₁ K₃ δ β k ≤ dSeq g K₀ K₁ K₃ δ β (k - 1) :=
        h.antitone_dSeq hβ (Nat.sub_le k 1)
      exact ⟨le_trans hle_dk (h.dSeq_le_pbcMap hβ (k - 1) ⟨hx3.le, hx.2⟩),
        by linarith [hx.2, mul_neg_of_pos_of_neg (sub_pos.mpr hβ.2) hdisp,
          pbcMap_sub_self g β x]⟩

/-- Forward invariance of $[d_k(\beta), c_k(\beta)]$ under `pbcMap g β` for all $k$ and
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem mapsTo_pbcMap_Icc_dSeq_cSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    Set.MapsTo (pbcMap g β) (Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k))
      (Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h.mapsTo_pbcMap_Icc_firstTrap hβ
  · intro x hx
    rcases le_or_gt x (cSeq g K₀ K₁ K₃ δ β (k - 1)) with hxc | hxc
    · have hm := h.mapsTo_pbcMap_Icc_dSeq_cSeq_pred hβ hk ⟨hx.1, hxc⟩
      exact ⟨hm.1, le_trans hm.2 (h.monotone_cSeq hβ (Nat.sub_le k 1))⟩
    · have hck := h.add_delta_le_cSeq hβ (k - 1)
      have hx_up : x ∈ upperIoo K₃ K₄ :=
        mem_upperIoo.mpr ⟨by linarith [hck, hxc, h.delta_nonneg],
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) (h.cSeq_coe_lt_K₄ hβ k)⟩
      have hdisp := h.sub_neg_upperIoo_K₃_K₄ hx_up
      exact ⟨h.dSeq_le_pbcMap hβ k ⟨by linarith [hck, hxc], hx.2⟩,
        by linarith [hx.2, mul_neg_of_pos_of_neg (sub_pos.mpr hβ.2) hdisp,
          pbcMap_sub_self g β x]⟩

/-- Convergence of `dSeq` down to `dLim` for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem tendsto_dSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Filter.Tendsto (dSeq g K₀ K₁ K₃ δ β) Filter.atTop (nhds (dLim g K₀ K₁ K₃ δ β)) := by
  rw [dLim_def]
  exact tendsto_atTop_ciInf (h.antitone_dSeq hβ)
    ⟨K₀, by rintro _ ⟨k, rfl⟩; exact (h.dSeq_mem_Ioc hβ k).1.le⟩

/-- Convergence of `cSeq` up to `cLim` for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem tendsto_cSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Filter.Tendsto (cSeq g K₀ K₁ K₃ δ β) Filter.atTop (nhds (cLim g K₀ K₁ K₃ δ β)) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  rw [cLim_def]
  exact tendsto_atTop_ciSup (h.monotone_cSeq hβ)
    ⟨max (K₃ + δ) (gMax g K₀ K₁ δ),
      by rintro _ ⟨k, rfl⟩; exact h.cSeq_le_max_gMax hd0.le hc0.le k⟩

/-- Pointwise bound $\hat{d}(\beta) \le d_k(\beta)$ for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem dLim_le_dSeq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    dLim g K₀ K₁ K₃ δ β ≤ dSeq g K₀ K₁ K₃ δ β k := by
  rw [dLim_def]
  exact ciInf_le ⟨K₀, by rintro _ ⟨n, rfl⟩; exact (h.dSeq_mem_Ioc hβ n).1.le⟩ k

/-- Pointwise bound $c_k(\beta) \le \hat{c}(\beta)$ for $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem cSeq_le_cLim (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (k : ℕ) :
    cSeq g K₀ K₁ K₃ δ β k ≤ cLim g K₀ K₁ K₃ δ β := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  rw [cLim_def]
  exact le_ciSup
    ⟨max (K₃ + δ) (gMax g K₀ K₁ δ),
      by rintro _ ⟨n, rfl⟩; exact h.cSeq_le_max_gMax hd0.le hc0.le n⟩ k

/-- Sufficient condition for $d_{k+1}(\beta) = d_k(\beta)$. -/
theorem dSeq_succ_eq_self_of_forall_le (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) {k : ℕ}
    (hall : ∀ y ∈ Set.Icc K₀ (dSeq g K₀ K₁ K₃ δ β k),
      pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β k) :
    dSeq g K₀ K₁ K₃ δ β (k + 1) = dSeq g K₀ K₁ K₃ δ β k := by
  rw [dSeq_succ_eq_nextD]; dsimp only [nextD]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond (Or.inl hall))

/-- Sufficient condition for $c_{k+1}(\beta) = c_k(\beta)$. -/
theorem cSeq_succ_eq_self_of_forall_ge (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) {k : ℕ}
    (hall : ∀ y ∈ Set.Ico (cSeq g K₀ K₁ K₃ δ β k) (gMax g K₀ K₁ δ),
      dSeq g K₀ K₁ K₃ δ β (k + 1) ≤ pbcMap g β y) :
    cSeq g K₀ K₁ K₃ δ β (k + 1) = cSeq g K₀ K₁ K₃ δ β k := by
  rw [cSeq_succ_eq_nextC]; dsimp only [nextC]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond (Or.inl hall))

/-- Necessary and sufficient condition for $d_{k+1}(\beta) = d_k(\beta)$ when
$K_0 < d_k(\beta)$ and $G(\beta, d_k(\beta)) < c_k(\beta)$. -/
theorem dSeq_succ_eq_self_iff_of_lt (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    {k : ℕ} (hd : K₀ < dSeq g K₀ K₁ K₃ δ β k)
    (hlt : pbcMap g β (dSeq g K₀ K₁ K₃ δ β k) < cSeq g K₀ K₁ K₃ δ β k) :
    dSeq g K₀ K₁ K₃ δ β (k + 1) = dSeq g K₀ K₁ K₃ δ β k ↔
      ∀ y ∈ Set.Icc K₀ (dSeq g K₀ K₁ K₃ δ β k),
        pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β k := by
  rw [dSeq_succ_eq_nextD]; exact nextD_eq_self_iff_of_lt h.continuous hd hlt

/-- Necessary and sufficient condition for $c_{k+1}(\beta) = c_k(\beta)$ when
$d_{k+1}(\beta) < G(\beta, c_k(\beta))$. -/
theorem cSeq_succ_eq_self_iff_of_gt (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    {k : ℕ} (hgt : dSeq g K₀ K₁ K₃ δ β (k + 1) < pbcMap g β (cSeq g K₀ K₁ K₃ δ β k)) :
    cSeq g K₀ K₁ K₃ δ β (k + 1) = cSeq g K₀ K₁ K₃ δ β k ↔
      ∀ y ∈ Set.Ico (cSeq g K₀ K₁ K₃ δ β k) (gMax g K₀ K₁ δ),
        dSeq g K₀ K₁ K₃ δ β (k + 1) ≤ pbcMap g β y := by
  rw [cSeq_succ_eq_nextC]; exact nextC_eq_self_iff_of_gt h.continuous hgt

/-- Exact characterization of $d_{k+1}(\beta) = d'$ when $G(\beta, \cdot) \le c_k(\beta)$ on
$[d', d_k(\beta)]$ and exceeds $c_k(\beta)$ arbitrarily close to $d'$ from the left. -/
theorem dSeq_succ_eq_of_forall_le_and_exists_gt (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) {k : ℕ} {d' : ℝ}
    (hd' : d' ∈ Set.Ioo K₀ (dSeq g K₀ K₁ K₃ δ β k))
    (hle : ∀ y ∈ Set.Icc d' (dSeq g K₀ K₁ K₃ δ β k),
      pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β k)
    (hgt : ∀ x ∈ Set.Ioo K₀ d', ∃ y ∈ Set.Icc x d',
      cSeq g K₀ K₁ K₃ δ β k < pbcMap g β y) :
    dSeq g K₀ K₁ K₃ δ β (k + 1) = d' := by
  have hd'_mem : d' ∈ dStepSet g K₀ β (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k) :=
    ⟨hd', hle⟩
  obtain ⟨y₀, hy₀, hy₀_gt⟩ := hgt ((K₀ + d') / 2) ⟨by linarith [hd'.1], by linarith [hd'.1]⟩
  rw [dSeq_succ_eq_nextD]; dsimp only [nextD]
  split_ifs with hcond
  · rcases hcond with hall | hemp
    · exact False.elim (not_lt_of_ge
        (hall y₀ ⟨by linarith [hd'.1, hy₀.1], le_trans hy₀.2 hd'.2.le⟩) hy₀_gt)
    · exact False.elim (Set.nonempty_iff_ne_empty.mp ⟨d', hd'_mem⟩ hemp)
  · refine le_antisymm (csInf_le ⟨K₀, fun x hx ↦ hx.1.1.le⟩ hd'_mem) ?_
    refine le_csInf ⟨d', hd'_mem⟩ fun x hx ↦ ?_
    by_contra hlt; push Not at hlt
    obtain ⟨y, hy, hy_gt⟩ := hgt x ⟨hx.1.1, hlt⟩
    exact not_lt_of_ge (hx.2 y ⟨hy.1, le_trans hy.2 hd'.2.le⟩) hy_gt

/-- Enclosure $\hat{d}(\beta) \in [\underline{\kappa}(\beta), K_1 - \delta]$ for
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem dLim_mem_Icc (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    dLim g K₀ K₁ K₃ δ β ∈ Set.Icc (lowerKappa g K₀ K₁ δ β) (K₁ - δ) := by
  obtain ⟨hκ_mem, hκ_eq⟩ := h.lowerKappa_mem_and_eq_sSup β
  have hle_seq : ∀ k : ℕ, lowerKappa g K₀ K₁ δ β ≤ dSeq g K₀ K₁ K₃ δ β k := fun k ↦ by
    induction k with
    | zero => simpa using hκ_mem.2
    | succ k ih =>
      rw [dSeq_succ_eq_nextD]; dsimp only [nextD]
      split_ifs with hcond
      · exact ih
      · push Not at hcond
        obtain ⟨⟨y₀, hy₀, hy₀_gt⟩, hne⟩ := hcond
        have hy₀_Icc : y₀ ∈ Set.Icc K₀ (K₁ - δ) :=
          ⟨hy₀.1, le_trans hy₀.2 (h.dSeq_mem_Ioc hβ k).2⟩
        have hκ_gt : cSeq g K₀ K₁ K₃ δ β k < pbcMap g β (lowerKappa g K₀ K₁ δ β) :=
          lt_of_lt_of_le hy₀_gt (hκ_eq.symm ▸ le_csSup
            (isCompact_Icc.image (continuous_pbcMap h.continuous β)).bddAbove
            (Set.mem_image_of_mem _ hy₀_Icc))
        refine le_csInf hne fun x hx ↦ ?_
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (hx.2 _ ⟨hlt.le, ih⟩) hκ_gt
  exact ⟨by rw [dLim_def]; exact le_ciInf hle_seq,
    le_trans (h.dLim_le_dSeq hβ 0) (by simp)⟩

/-- Enclosure $\hat{c}(\beta) \in [K_3 + \delta, \bar{\kappa}(\beta)]$ when
$K_3 + \delta \le g_m$ and $\beta \in (\underline{\alpha}_0, 1)$. -/
theorem cLim_mem_Icc (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hgm : K₃ + δ ≤ gMax g K₀ K₁ δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    cLim g K₀ K₁ K₃ δ β ∈ Set.Icc (K₃ + δ) (upperKappa g K₀ K₁ K₃ δ β) := by
  obtain ⟨hκ_mem, hκ_eq⟩ := h.upperKappa_mem_and_eq_sInf hgm β
  have hle_seq : ∀ k : ℕ, cSeq g K₀ K₁ K₃ δ β k ≤ upperKappa g K₀ K₁ K₃ δ β := fun k ↦ by
    induction k with
    | zero => simpa using hκ_mem.1
    | succ k ih =>
      rw [cSeq_succ_eq_nextC]; dsimp only [nextC]
      split_ifs with hcond
      · exact ih
      · push Not at hcond
        obtain ⟨⟨y₀, hy₀, hy₀_lt⟩, hne⟩ := hcond
        have hy₀_Icc : y₀ ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ) :=
          ⟨le_trans (h.add_delta_le_cSeq hβ k) hy₀.1, hy₀.2.le⟩
        have hκ_lt : pbcMap g β (upperKappa g K₀ K₁ K₃ δ β) < dSeq g K₀ K₁ K₃ δ β (k + 1) :=
          lt_of_le_of_lt (hκ_eq.symm ▸ csInf_le
            (isCompact_Icc.image (continuous_pbcMap h.continuous β)).bddBelow
            (Set.mem_image_of_mem _ hy₀_Icc)) hy₀_lt
        refine csSup_le hne fun x hx ↦ ?_
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (hx.2 _ ⟨ih, hgt.le⟩) hκ_lt
  exact ⟨le_trans (by simp) (h.cSeq_le_cLim hβ 0),
    by rw [cLim_def]; exact ciSup_le hle_seq⟩

/-- Forward invariance of $[\hat{d}(\beta), \hat{c}(\beta)]$ under `pbcMap g β` for
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem mapsTo_pbcMap_Icc_dLim_cLim (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Set.MapsTo (pbcMap g β) (Set.Icc (dLim g K₀ K₁ K₃ δ β) (cLim g K₀ K₁ K₃ δ β))
      (Set.Icc (dLim g K₀ K₁ K₃ δ β) (cLim g K₀ K₁ K₃ δ β)) := by
  have hcl : IsClosed { x : ℝ |
      pbcMap g β x ∈ Set.Icc (dLim g K₀ K₁ K₃ δ β) (cLim g K₀ K₁ K₃ δ β) } :=
    (isClosed_le continuous_const (continuous_pbcMap h.continuous β)).inter
      (isClosed_le (continuous_pbcMap h.continuous β) continuous_const)
  have hlt : dLim g K₀ K₁ K₃ δ β < cLim g K₀ K₁ K₃ δ β := by
    linarith [h.dLim_le_dSeq hβ 0, h.cSeq_le_cLim hβ 0, dSeq_zero g K₀ K₁ K₃ δ β,
      cSeq_zero g K₀ K₁ K₃ δ β, h.lt_K₂, h.lt_K₃, h.delta_nonneg]
  have hsub : Set.Ioo (dLim g K₀ K₁ K₃ δ β) (cLim g K₀ K₁ K₃ δ β) ⊆
      { x : ℝ | pbcMap g β x ∈ Set.Icc (dLim g K₀ K₁ K₃ δ β) (cLim g K₀ K₁ K₃ δ β) } := by
    intro x hx
    obtain ⟨k₁, hk₁⟩ := exists_lt_of_ciInf_lt (by rw [← dLim_def]; exact hx.1)
    obtain ⟨k₂, hk₂⟩ := exists_lt_of_lt_ciSup (by rw [← cLim_def]; exact hx.2)
    let k := max k₁ k₂
    have hxk : x ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k) :=
      ⟨le_trans (h.antitone_dSeq hβ (le_max_left k₁ k₂)) hk₁.le,
        le_trans hk₂.le (h.monotone_cSeq hβ (le_max_right k₁ k₂))⟩
    have hm := h.mapsTo_pbcMap_Icc_dSeq_cSeq hβ k hxk
    exact ⟨le_trans (h.dLim_le_dSeq hβ k) hm.1, le_trans hm.2 (h.cSeq_le_cLim hβ k)⟩
  have hcl_sub := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioo hlt.ne] at hcl_sub
  exact hcl_sub

/-! #### Stopping Propagation, Period-2 Cycle Dichotomy, and Parameter Monotonicity -/

private lemma dSeq_succ_succ_eq_of_cSeq_succ_eq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ))
    {k : ℕ} (heq : cSeq g K₀ K₁ K₃ δ β (k + 1) = cSeq g K₀ K₁ K₃ δ β k) :
    dSeq g K₀ K₁ K₃ δ β (k + 2) = dSeq g K₀ K₁ K₃ δ β (k + 1) := by
  have hcore := h.dcSeq_core hd0 hc0 k
  rcases eq_or_lt_of_le hcore.2.2.2.1.1 with hd_eq | hd_lt
  · rw [dSeq_succ_eq_nextD _ _ _ _ _ _ (k + 1), hd_eq, heq, ← dSeq_succ_eq_nextD]
    exact hd_eq
  · have hd_def : dSeq g K₀ K₁ K₃ δ β (k + 1) =
        sInf (dStepSet g K₀ β (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k)) := by
      rw [dSeq_succ_eq_nextD] at hd_lt ⊢; dsimp only [nextD] at hd_lt ⊢
      split_ifs at hd_lt ⊢ with hcond
      · exact False.elim (hd_lt.ne rfl)
      · rfl
    have hbdd : BddBelow (dStepSet g K₀ β (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k)) :=
      ⟨K₀, fun x hx ↦ hx.1.1.le⟩
    have hemp : dStepSet g K₀ β (dSeq g K₀ K₁ K₃ δ β (k + 1))
        (cSeq g K₀ K₁ K₃ δ β (k + 1)) = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx_prev : x ∈ dStepSet g K₀ β (dSeq g K₀ K₁ K₃ δ β k) (cSeq g K₀ K₁ K₃ δ β k) := by
        refine ⟨⟨hx.1.1, lt_trans hx.1.2 hd_lt⟩, fun y hy ↦ ?_⟩
        rcases le_or_gt y (dSeq g K₀ K₁ K₃ δ β (k + 1)) with hle | hgt
        · exact heq ▸ hx.2 y ⟨hy.1, hle⟩
        · exact hcore.2.2.2.2.1 y ⟨hgt.le, hy.2⟩
      exact not_lt_of_ge (hd_def ▸ csInf_le hbdd hx_prev) hx.1.2
    rw [dSeq_succ_eq_nextD _ _ _ _ _ _ (k + 1)]; dsimp only [nextD]
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond (Or.inr hemp))

private lemma cSeq_succ_succ_eq_of_dSeq_succ_succ_eq
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ))
    {k : ℕ} (heq : dSeq g K₀ K₁ K₃ δ β (k + 2) = dSeq g K₀ K₁ K₃ δ β (k + 1)) :
    cSeq g K₀ K₁ K₃ δ β (k + 2) = cSeq g K₀ K₁ K₃ δ β (k + 1) := by
  have hcore := h.dcSeq_core hd0 hc0 k
  rcases eq_or_lt_of_le hcore.2.2.2.1.2 with hc_eq | hc_lt
  · rw [cSeq_succ_eq_nextC _ _ _ _ _ _ (k + 1), heq, ← hc_eq, ← cSeq_succ_eq_nextC]
    exact hc_eq.symm
  · have hc_def : cSeq g K₀ K₁ K₃ δ β (k + 1) =
        sSup (cStepSet g (gMax g K₀ K₁ δ) β (dSeq g K₀ K₁ K₃ δ β (k + 1))
          (cSeq g K₀ K₁ K₃ δ β k)) := by
      rw [cSeq_succ_eq_nextC] at hc_lt ⊢; dsimp only [nextC] at hc_lt ⊢
      split_ifs at hc_lt ⊢ with hcond
      · exact False.elim (hc_lt.ne rfl)
      · rfl
    have hbdd : BddAbove (cStepSet g (gMax g K₀ K₁ δ) β (dSeq g K₀ K₁ K₃ δ β (k + 1))
        (cSeq g K₀ K₁ K₃ δ β k)) := ⟨gMax g K₀ K₁ δ, fun x hx ↦ hx.1.2.le⟩
    have hemp : cStepSet g (gMax g K₀ K₁ δ) β (dSeq g K₀ K₁ K₃ δ β (k + 2))
        (cSeq g K₀ K₁ K₃ δ β (k + 1)) = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx_prev : x ∈ cStepSet g (gMax g K₀ K₁ δ) β (dSeq g K₀ K₁ K₃ δ β (k + 1))
          (cSeq g K₀ K₁ K₃ δ β k) := by
        refine ⟨⟨lt_trans hc_lt hx.1.1, hx.1.2⟩, fun y hy ↦ ?_⟩
        rcases le_or_gt (cSeq g K₀ K₁ K₃ δ β (k + 1)) y with hge | hlt
        · exact heq ▸ hx.2 y ⟨hge, hy.2⟩
        · exact hcore.2.2.2.2.2.1 y ⟨hy.1, hlt.le⟩
      exact not_lt_of_ge (hc_def ▸ le_csSup hbdd hx_prev) hx.1.1
    rw [cSeq_succ_eq_nextC _ _ _ _ _ _ (k + 1)]; dsimp only [nextC]
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond (Or.inr hemp))

private lemma dSeq_two_eq_of_dSeq_one_eq (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) < K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ))
    (heq : dSeq g K₀ K₁ K₃ δ β 1 = dSeq g K₀ K₁ K₃ δ β 0) :
    dSeq g K₀ K₁ K₃ δ β 2 = dSeq g K₀ K₁ K₃ δ β 1 := by
  have hall₀ : ∀ y ∈ Set.Icc K₀ (K₁ - δ), pbcMap g β y ≤ K₃ + δ := by
    rw [dSeq_succ_eq_nextD, dSeq_zero, cSeq_zero] at heq
    exact (nextD_eq_self_iff_of_lt h.continuous (by linarith [h.delta_lt_sub_K₁_K₀]) hd0).mp heq
  have hc01 : K₃ + δ ≤ cSeq g K₀ K₁ K₃ δ β 1 := (h.dcSeq_core hd0.le hc0 0).2.2.2.1.2
  have hall₁ : ∀ y ∈ Set.Icc K₀ (dSeq g K₀ K₁ K₃ δ β 1),
      pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β 1 := fun y hy ↦ by
    rw [heq, dSeq_zero] at hy; exact le_trans (hall₀ y hy) hc01
  rw [dSeq_succ_eq_nextD _ _ _ _ _ _ 1]; dsimp only [nextD]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond (Or.inl hall₁))

private lemma dcSeq_const_of_dSeq_succ_eq_core (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ))
    {j : ℕ} (hd : dSeq g K₀ K₁ K₃ δ β (j + 2) = dSeq g K₀ K₁ K₃ δ β (j + 1)) (t : ℕ) :
    dSeq g K₀ K₁ K₃ δ β (j + 1 + t) = dSeq g K₀ K₁ K₃ δ β (j + 1) ∧
      cSeq g K₀ K₁ K₃ δ β (j + 1 + t) = cSeq g K₀ K₁ K₃ δ β (j + 1) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have hc : cSeq g K₀ K₁ K₃ δ β (j + 2) = cSeq g K₀ K₁ K₃ δ β (j + 1) :=
      h.cSeq_succ_succ_eq_of_dSeq_succ_succ_eq hd0 hc0 hd
    have hd' : dSeq g K₀ K₁ K₃ δ β ((j + 1) + 2) = dSeq g K₀ K₁ K₃ δ β ((j + 1) + 1) :=
      h.dSeq_succ_succ_eq_of_cSeq_succ_eq hd0 hc0 hc
    obtain ⟨ihd, ihc⟩ := ih (j := j + 1) hd'
    rw [show j + 1 + (t + 1) = (j + 1) + 1 + t by omega, ihd, ihc]
    exact ⟨hd, hc⟩

/-- Once $k \in \mathcal{S}(\beta)$, both sequences stabilize at step $k$ (when
$d_k(\beta) = d_{k+1}(\beta)$) or step $k + 1$ (when $c_k(\beta) = c_{k+1}(\beta)$). -/
theorem dcSeq_eq_of_mem_stopSet (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k : ℕ}
    (hk : k ∈ stopSet g K₀ K₁ K₃ δ β) :
    (∀ n ≥ k + 1, dSeq g K₀ K₁ K₃ δ β n = dSeq g K₀ K₁ K₃ δ β (k + 1) ∧
      cSeq g K₀ K₁ K₃ δ β n = cSeq g K₀ K₁ K₃ δ β (k + 1)) ∧
    (dSeq g K₀ K₁ K₃ δ β k = dSeq g K₀ K₁ K₃ δ β (k + 1) →
      ∀ n ≥ k, dSeq g K₀ K₁ K₃ δ β n = dSeq g K₀ K₁ K₃ δ β k ∧
        cSeq g K₀ K₁ K₃ δ β n = cSeq g K₀ K₁ K₃ δ β k) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  obtain ⟨hk1, hstop⟩ := mem_stopSet_iff.mp hk
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hcase_d : dSeq g K₀ K₁ K₃ δ β (j + 1) = dSeq g K₀ K₁ K₃ δ β (j + 2) →
      ∀ n ≥ j + 1, dSeq g K₀ K₁ K₃ δ β n = dSeq g K₀ K₁ K₃ δ β (j + 1) ∧
        cSeq g K₀ K₁ K₃ δ β n = cSeq g K₀ K₁ K₃ δ β (j + 1) := by
    intro hd n hn
    simpa [Nat.add_sub_of_le hn] using
      h.dcSeq_const_of_dSeq_succ_eq_core hd0.le hc0.le hd.symm (n - (j + 1))
  refine ⟨?_, hcase_d⟩
  rcases hstop with hd | hc
  · intro n hn
    obtain ⟨hdn, hcn⟩ := hcase_d hd n (le_trans (Nat.le_succ _) hn)
    obtain ⟨hd1, hc1⟩ := hcase_d hd (j + 1 + 1) (Nat.le_succ _)
    exact ⟨hdn.trans hd1.symm, hcn.trans hc1.symm⟩
  · have hd2 : dSeq g K₀ K₁ K₃ δ β ((j + 1) + 2) = dSeq g K₀ K₁ K₃ δ β ((j + 1) + 1) :=
      h.dSeq_succ_succ_eq_of_cSeq_succ_eq hd0.le hc0.le hc.symm
    intro n hn
    simpa [Nat.add_sub_of_le hn] using
      h.dcSeq_const_of_dSeq_succ_eq_core hd0.le hc0.le hd2 (n - (j + 1 + 1))

private lemma strict_step_of_lt_kZero_core (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hd0 : pbcMap g β (K₁ - δ) < K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ))
    {k : ℕ} (hk : ((k + 1 : ℕ) : ℕ∞) < kZero g K₀ K₁ K₃ δ β) :
    dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k ∧
      cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1) := by
  have hnot_stop : ∀ m : ℕ, 1 ≤ m → ((m : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) →
      m ∉ stopSet g K₀ K₁ K₃ δ β := by
    intro m _ hmk hm_mem
    have hle : kZero g K₀ K₁ K₃ δ β ≤ (m : ℕ∞) := by
      rw [kZero_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hm_mem)
    exact not_lt_of_ge (le_trans hle hmk) hk
  have hcore := h.dcSeq_core hd0.le hc0 k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h1_not := hnot_stop 1 le_rfl le_rfl
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hcore.2.2.2.1.1 with hd_eq | hd_lt
      · have hd2 := h.dSeq_two_eq_of_dSeq_one_eq hd0 hc0 hd_eq
        exact False.elim (h1_not (mem_stopSet_iff.mpr ⟨le_rfl, Or.inl hd2.symm⟩))
      · exact hd_lt
    · rcases eq_or_lt_of_le hcore.2.2.2.1.2 with hc_eq | hc_lt
      · have hd2 := h.dSeq_succ_succ_eq_of_cSeq_succ_eq hd0.le hc0 hc_eq.symm
        exact False.elim (h1_not (mem_stopSet_iff.mpr ⟨le_rfl, Or.inl hd2.symm⟩))
      · exact hc_lt
  · have hk_not := hnot_stop k hk_pos (Nat.cast_le.mpr (Nat.le_succ k))
    rw [mem_stopSet_iff] at hk_not; push Not at hk_not
    obtain ⟨hd_ne, hc_ne⟩ := hk_not hk_pos
    exact ⟨lt_of_le_of_ne hcore.2.2.2.1.1 (Ne.symm hd_ne),
      lt_of_le_of_ne hcore.2.2.2.1.2 hc_ne⟩

/-- Strict monotonicity of both sequences up to $k_0(\beta)$ for
$\beta \in (\underline{\alpha}_0, 1)$. -/
theorem dSeq_lt_and_cSeq_lt_of_lt_kZero (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℕ∞) < kZero g K₀ K₁ K₃ δ β) :
    dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k ∧
      cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  exact h.strict_step_of_lt_kZero_core hd0 hc0.le hk

/-- Finite-stopping stabilization: when $k_0(\beta) = k_0 < \top$, $k_0 \in \mathcal{S}(\beta)$
and $(d_n(\beta), c_n(\beta)) = (\hat{d}(\beta), \hat{c}(\beta))$ for all $n \ge k_0 + 1$. -/
theorem dcSeq_eq_dLim_cLim_of_kZero_eq_coe (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {k₀ : ℕ}
    (hk₀ : kZero g K₀ K₁ K₃ δ β = (k₀ : ℕ∞)) :
    k₀ ∈ stopSet g K₀ K₁ K₃ δ β ∧
      ∀ n ≥ k₀ + 1, dSeq g K₀ K₁ K₃ δ β n = dLim g K₀ K₁ K₃ δ β ∧
        cSeq g K₀ K₁ K₃ δ β n = cLim g K₀ K₁ K₃ δ β := by
  have hne : ((Nat.cast : ℕ → ℕ∞) '' stopSet g K₀ K₁ K₃ δ β).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [kZero_def, hemp, sInf_empty] at hk₀; exact ENat.natCast_ne_top k₀ hk₀.symm
  obtain ⟨m, hm, hm_eq⟩ := (hk₀ ▸ kZero_def g K₀ K₁ K₃ δ β ▸ csInf_mem hne :
    (k₀ : ℕ∞) ∈ (Nat.cast : ℕ → ℕ∞) '' stopSet g K₀ K₁ K₃ δ β)
  have hm_k₀ : m = k₀ := Nat.cast_injective hm_eq; subst hm_k₀
  obtain ⟨hstab, _⟩ := h.dcSeq_eq_of_mem_stopSet hβ hm
  have hd_eq : dSeq g K₀ K₁ K₃ δ β (m + 1) = dLim g K₀ K₁ K₃ δ β :=
    le_antisymm (by
      rw [dLim_def]; refine le_ciInf fun n ↦ ?_
      rcases le_or_gt (m + 1) n with hn | hn
      · exact (hstab n hn).1.ge
      · exact h.antitone_dSeq hβ hn.le) (h.dLim_le_dSeq hβ (m + 1))
  have hc_eq : cSeq g K₀ K₁ K₃ δ β (m + 1) = cLim g K₀ K₁ K₃ δ β :=
    le_antisymm (h.cSeq_le_cLim hβ (m + 1)) (by
      rw [cLim_def]; refine ciSup_le fun n ↦ ?_
      rcases le_or_gt (m + 1) n with hn | hn
      · exact (hstab n hn).2.le
      · exact h.monotone_cSeq hβ hn.le)
  exact ⟨hm, fun n hn ↦ ⟨(hstab n hn).1.trans hd_eq, (hstab n hn).2.trans hc_eq⟩⟩

private lemma two_cycle_of_kZero_eq_top_core (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hd0 : pbcMap g β (K₁ - δ) < K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ))
    (htop : kZero g K₀ K₁ K₃ δ β = ⊤) :
    (∀ k : ℕ, dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k ∧
      cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1)) ∧
    pbcMap g β (⨅ k, dSeq g K₀ K₁ K₃ δ β k) = ⨆ k, cSeq g K₀ K₁ K₃ δ β k ∧
    pbcMap g β (⨆ k, cSeq g K₀ K₁ K₃ δ β k) = ⨅ k, dSeq g K₀ K₁ K₃ δ β k := by
  have hstrict : ∀ k : ℕ, dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k ∧
      cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1) := fun k ↦
    h.strict_step_of_lt_kZero_core hd0 hc0 (htop ▸ ENat.natCast_lt_top (k + 1))
  have hd_lim := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hstrict k).1.le)
    ⟨K₀, by rintro _ ⟨k, rfl⟩; exact (h.dcSeq_core hd0.le hc0 k).1.1.le⟩
  have hc_lim := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (hstrict k).2.le)
    ⟨max (K₃ + δ) (gMax g K₀ K₁ δ), by rintro _ ⟨k, rfl⟩; exact h.cSeq_le_max_gMax hd0.le hc0 k⟩
  have hd_shift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hd_lim
  have hc_shift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hc_lim
  have hGd : ∀ k : ℕ, pbcMap g β (dSeq g K₀ K₁ K₃ δ β (k + 1)) = cSeq g K₀ K₁ K₃ δ β k :=
    fun k ↦ (h.dcSeq_core hd0.le hc0 k).2.2.2.2.2.2.1 (hstrict k).1
  have hGc : ∀ k : ℕ, pbcMap g β (cSeq g K₀ K₁ K₃ δ β (k + 1)) = dSeq g K₀ K₁ K₃ δ β (k + 1) :=
    fun k ↦ ((h.dcSeq_core hd0.le hc0 k).2.2.2.2.2.2.2 (hstrict k).2).2
  have hcont := continuous_pbcMap h.continuous β
  exact ⟨hstrict,
    tendsto_nhds_unique ((hcont.tendsto _).comp hd_shift)
      (by simpa only [Function.comp_def, hGd] using hc_lim),
    tendsto_nhds_unique ((hcont.tendsto _).comp hc_shift)
      (by simpa only [Function.comp_def, hGc] using hd_shift)⟩

/-- When $k_0(\beta) = \top$, $\{\hat{d}(\beta), \hat{c}(\beta)\}$ is a genuine $2$-cycle of
`pbcMap g β` with minimal period $2$. -/
theorem two_cycle_dLim_cLim_of_kZero_eq_top (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1)
    (htop : kZero g K₀ K₁ K₃ δ β = ⊤) :
    pbcMap g β (dLim g K₀ K₁ K₃ δ β) = cLim g K₀ K₁ K₃ δ β ∧
      pbcMap g β (cLim g K₀ K₁ K₃ δ β) = dLim g K₀ K₁ K₃ δ β ∧
      dLim g K₀ K₁ K₃ δ β < cLim g K₀ K₁ K₃ δ β ∧
      Function.IsPeriodicPt (pbcMap g β) 2 (dLim g K₀ K₁ K₃ δ β) ∧
      Function.minimalPeriod (pbcMap g β) (dLim g K₀ K₁ K₃ δ β) = 2 := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  obtain ⟨_, hGd, hGc⟩ := h.two_cycle_of_kZero_eq_top_core hd0 hc0.le htop
  rw [← dLim_def, ← cLim_def] at hGd hGc
  have hlt : dLim g K₀ K₁ K₃ δ β < cLim g K₀ K₁ K₃ δ β := by
    linarith [h.dLim_le_dSeq hβ 0, h.cSeq_le_cLim hβ 0, dSeq_zero g K₀ K₁ K₃ δ β,
      cSeq_zero g K₀ K₁ K₃ δ β, h.lt_K₂, h.lt_K₃, h.delta_nonneg]
  have hper2 : Function.IsPeriodicPt (pbcMap g β) 2 (dLim g K₀ K₁ K₃ δ β) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, hGd, hGc]
  have hnot_fix : ¬ Function.IsFixedPt (pbcMap g β) (dLim g K₀ K₁ K₃ δ β) :=
    fun hfix ↦ hlt.ne' (hGd.symm.trans hfix.eq)
  have hmin : Function.minimalPeriod (pbcMap g β) (dLim g K₀ K₁ K₃ δ β) = 2 := by
    have hdvd := hper2.minimalPeriod_dvd
    have hpos := hper2.minimalPeriod_pos (by omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    rcases (show Function.minimalPeriod (pbcMap g β) (dLim g K₀ K₁ K₃ δ β) = 1 ∨
        Function.minimalPeriod (pbcMap g β) (dLim g K₀ K₁ K₃ δ β) = 2 by omega) with h1 | h2
    · have hp1 : Function.IsPeriodicPt (pbcMap g β) 1 (dLim g K₀ K₁ K₃ δ β) :=
        h1 ▸ Function.isPeriodicPt_minimalPeriod (pbcMap g β) (dLim g K₀ K₁ K₃ δ β)
      rw [Function.IsPeriodicPt, Function.iterate_one] at hp1
      exact False.elim (hnot_fix hp1)
    · exact h2
  exact ⟨hGd, hGc, hlt, hper2, hmin⟩

/-- Active parameter monotonicity on base-compatible controls $\beta_2 < \beta_1$: at every step
before $\beta_1$ stops, $d_{k+1}(\beta_1) < d_{k+1}(\beta_2)$ and
$c_{k+1}(\beta_2) < c_{k+1}(\beta_1)$. -/
theorem dSeq_lt_and_cSeq_gt_of_active_base (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β₁ β₂ : ℝ} (hlt_β : β₂ < β₁)
    (hd0₁ : pbcMap g β₁ (K₁ - δ) ≤ K₃ + δ) (hc0₁ : K₁ - δ ≤ pbcMap g β₁ (K₃ + δ))
    (hd0₂ : pbcMap g β₂ (K₁ - δ) ≤ K₃ + δ) (hc0₂ : K₁ - δ ≤ pbcMap g β₂ (K₃ + δ)) :
    ∀ k : ℕ,
      (∀ j ≤ k, dSeq g K₀ K₁ K₃ δ β₁ (j + 1) < dSeq g K₀ K₁ K₃ δ β₁ j) →
      (∀ j < k, cSeq g K₀ K₁ K₃ δ β₁ j < cSeq g K₀ K₁ K₃ δ β₁ (j + 1)) →
      dSeq g K₀ K₁ K₃ δ β₁ (k + 1) < dSeq g K₀ K₁ K₃ δ β₂ (k + 1) ∧
        (cSeq g K₀ K₁ K₃ δ β₁ k < cSeq g K₀ K₁ K₃ δ β₁ (k + 1) →
          cSeq g K₀ K₁ K₃ δ β₂ (k + 1) < cSeq g K₀ K₁ K₃ δ β₁ (k + 1)) := by
  have hind : ∀ n : ℕ, dSeq g K₀ K₁ K₃ δ β₁ n ≤ dSeq g K₀ K₁ K₃ δ β₂ n →
      cSeq g K₀ K₁ K₃ δ β₂ n ≤ cSeq g K₀ K₁ K₃ δ β₁ n →
      dSeq g K₀ K₁ K₃ δ β₁ (n + 1) < dSeq g K₀ K₁ K₃ δ β₁ n →
      dSeq g K₀ K₁ K₃ δ β₁ (n + 1) < dSeq g K₀ K₁ K₃ δ β₂ (n + 1) ∧
        (cSeq g K₀ K₁ K₃ δ β₁ n < cSeq g K₀ K₁ K₃ δ β₁ (n + 1) →
          cSeq g K₀ K₁ K₃ δ β₂ (n + 1) < cSeq g K₀ K₁ K₃ δ β₁ (n + 1)) := by
    intro n hd12 hc21 hd1_lt
    have hc1 := h.dcSeq_core hd0₁ hc0₁ n
    obtain ⟨⟨_, hd2_top⟩, _, _, ⟨hd2_le, hc2_le⟩, hvd2, hvc2, _, _⟩ := h.dcSeq_core hd0₂ hc0₂ n
    have h1 : dSeq g K₀ K₁ K₃ δ β₁ (n + 1) < dSeq g K₀ K₁ K₃ δ β₂ (n + 1) := by
      rcases eq_or_lt_of_le hd2_le with hd2_eq | _
      · linarith
      · by_contra hge; push Not at hge
        set y : ℝ := dSeq g K₀ K₁ K₃ δ β₁ (n + 1)
        have hy_Ioo : y ∈ Set.Ioo K₀ K₁ :=
          ⟨(h.dcSeq_core hd0₁ hc0₁ (n + 1)).1.1,
            by linarith [hd1_lt, hd12, hd2_top, h.delta_nonneg]⟩
        have hdiff : pbcMap g β₂ y - pbcMap g β₁ y = (β₁ - β₂) * (g y - y) := by
          rw [pbcMap_apply, pbcMap_apply]; ring
        linarith [mul_pos (sub_pos.mpr hlt_β) (h.sub_pos_Ioo_K₀_K₁ hy_Ioo), hdiff,
          hc1.2.2.2.2.2.2.1 hd1_lt, hvd2 y ⟨hge, le_trans hd1_lt.le hd12⟩]
    refine ⟨h1, fun hc1_lt ↦ ?_⟩
    obtain ⟨hc1_gm, hec1⟩ := hc1.2.2.2.2.2.2.2 hc1_lt
    rcases eq_or_lt_of_le hc2_le with hc2_eq | _
    · linarith
    · by_contra hle; push Not at hle
      set y : ℝ := cSeq g K₀ K₁ K₃ δ β₁ (n + 1)
      have hy_up : y ∈ upperIoo K₃ K₄ :=
        mem_upperIoo.mpr ⟨by linarith [hc1.2.1, hc1_lt, h.delta_nonneg],
          lt_trans (WithTop.coe_lt_coe.mpr hc1_gm) h.gMax_coe_lt_K₄⟩
      have hdiff : pbcMap g β₁ y - pbcMap g β₂ y = (β₁ - β₂) * (y - g y) := by
        rw [pbcMap_apply, pbcMap_apply]; ring
      linarith [mul_pos (sub_pos.mpr hlt_β) (sub_pos.mpr (sub_neg.mp
        (h.sub_neg_upperIoo_K₃_K₄ hy_up))), hdiff, hec1, hvc2 y ⟨le_trans hc21 hc1_lt.le, hle⟩]
  intro k
  induction k with
  | zero => exact fun hd_act _ ↦ hind 0 (by simp) (by simp) (hd_act 0 le_rfl)
  | succ k ih =>
    intro hd_act hc_act
    obtain ⟨hd_ih, hc_ih⟩ := ih (fun j hj ↦ hd_act j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hc_act j (Nat.lt_succ_of_lt hj))
    exact hind (k + 1) hd_ih.le (hc_ih (hc_act k (Nat.lt_succ_self k))).le (hd_act (k + 1) le_rfl)

/-- Step monotonicity and boundary properties for any control $\beta$ (including $\beta = 0$)
satisfying the endpoint inequalities $G(\beta, K_1 - \delta) \le K_3 + \delta$ and
$K_1 - \delta \le G(\beta, K_3 + \delta)$. -/
theorem dcSeq_base_props (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hd0 : pbcMap g β (K₁ - δ) ≤ K₃ + δ) (hc0 : K₁ - δ ≤ pbcMap g β (K₃ + δ)) :
    Antitone (dSeq g K₀ K₁ K₃ δ β) ∧ Monotone (cSeq g K₀ K₁ K₃ δ β) ∧
      (∀ k : ℕ, dSeq g K₀ K₁ K₃ δ β k ∈ Set.Ioc K₀ (K₁ - δ) ∧
        dLim g K₀ K₁ K₃ δ β ≤ dSeq g K₀ K₁ K₃ δ β k ∧
        cSeq g K₀ K₁ K₃ δ β k ≤ cLim g K₀ K₁ K₃ δ β) ∧
      (∀ k : ℕ, dSeq g K₀ K₁ K₃ δ β (k + 1) < dSeq g K₀ K₁ K₃ δ β k →
        pbcMap g β (dSeq g K₀ K₁ K₃ δ β (k + 1)) = cSeq g K₀ K₁ K₃ δ β k) ∧
      (∀ k : ℕ, cSeq g K₀ K₁ K₃ δ β k < cSeq g K₀ K₁ K₃ δ β (k + 1) →
        cSeq g K₀ K₁ K₃ δ β (k + 1) < gMax g K₀ K₁ δ ∧
          pbcMap g β (cSeq g K₀ K₁ K₃ δ β (k + 1)) = dSeq g K₀ K₁ K₃ δ β (k + 1)) := by
  have hbdd_d : BddBelow (Set.range (dSeq g K₀ K₁ K₃ δ β)) :=
    ⟨K₀, by rintro _ ⟨k, rfl⟩; exact (h.dcSeq_core hd0 hc0 k).1.1.le⟩
  have hbdd_c : BddAbove (Set.range (cSeq g K₀ K₁ K₃ δ β)) :=
    ⟨max (K₃ + δ) (gMax g K₀ K₁ δ), by rintro _ ⟨k, rfl⟩; exact h.cSeq_le_max_gMax hd0 hc0 k⟩
  exact ⟨antitone_nat_of_succ_le fun k ↦ (h.dcSeq_core hd0 hc0 k).2.2.2.1.1,
    monotone_nat_of_le_succ fun k ↦ (h.dcSeq_core hd0 hc0 k).2.2.2.1.2,
    fun k ↦ ⟨(h.dcSeq_core hd0 hc0 k).1, by rw [dLim_def]; exact ciInf_le hbdd_d k,
      by rw [cLim_def]; exact le_ciSup hbdd_c k⟩,
    fun k ↦ (h.dcSeq_core hd0 hc0 k).2.2.2.2.2.2.1,
    fun k ↦ (h.dcSeq_core hd0 hc0 k).2.2.2.2.2.2.2⟩

/-- Strict parameter monotonicity up to $k_0(\beta_1)$ for
$\underline{\alpha}_0 < \beta_2 < \beta_1 < 1$. -/
theorem dSeq_lt_and_cSeq_gt_of_lt_kZero (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β₁ β₂ : ℝ} (hβ₂ : β₂ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1)
    (hβ₁ : β₁ ∈ Set.Ioo β₂ 1) {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℕ∞) < kZero g K₀ K₁ K₃ δ β₁) :
    dSeq g K₀ K₁ K₃ δ β₁ (k + 1) < dSeq g K₀ K₁ K₃ δ β₂ (k + 1) ∧
      cSeq g K₀ K₁ K₃ δ β₂ (k + 1) < cSeq g K₀ K₁ K₃ δ β₁ (k + 1) := by
  have hβ₁_Ioo : β₁ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 := ⟨lt_trans hβ₂.1 hβ₁.1, hβ₁.2⟩
  obtain ⟨hd0₁, hc0₁⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ₁_Ioo
  obtain ⟨hd0₂, hc0₂⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ₂
  have hact : ∀ j ≤ k, dSeq g K₀ K₁ K₃ δ β₁ (j + 1) < dSeq g K₀ K₁ K₃ δ β₁ j ∧
      cSeq g K₀ K₁ K₃ δ β₁ j < cSeq g K₀ K₁ K₃ δ β₁ (j + 1) := fun j hj ↦
    h.dSeq_lt_and_cSeq_lt_of_lt_kZero hβ₁_Ioo
      (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.add_le_add_right hj 1)) hk)
  obtain ⟨hd, hc⟩ := h.dSeq_lt_and_cSeq_gt_of_active_base hβ₁.1 hd0₁.le hc0₁.le hd0₂.le hc0₂.le k
    (fun j hj ↦ (hact j hj).1) (fun j hj ↦ (hact j hj.le).2)
  exact ⟨hd, hc (hact k le_rfl).2⟩

/-- When $k_0(\beta_1) = \top$, strict parameter monotonicity holds at all positive steps and
$\hat{d}(\beta_1) \le \hat{d}(\beta_2)$, $\hat{c}(\beta_2) \le \hat{c}(\beta_1)$ for any
base-compatible $\beta_2 < \beta_1$. -/
theorem dLim_le_and_cLim_ge_of_kZero_eq_top_base (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β₁ β₂ : ℝ} (hβ₁ : β₁ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hlt_β : β₂ < β₁)
    (hd0₂ : pbcMap g β₂ (K₁ - δ) ≤ K₃ + δ) (hc0₂ : K₁ - δ ≤ pbcMap g β₂ (K₃ + δ))
    (htop : kZero g K₀ K₁ K₃ δ β₁ = ⊤) :
    (∀ k : ℕ, dSeq g K₀ K₁ K₃ δ β₁ (k + 1) < dSeq g K₀ K₁ K₃ δ β₂ (k + 1) ∧
      cSeq g K₀ K₁ K₃ δ β₂ (k + 1) < cSeq g K₀ K₁ K₃ δ β₁ (k + 1)) ∧
    (⨅ k, dSeq g K₀ K₁ K₃ δ β₁ k) ≤ (⨅ k, dSeq g K₀ K₁ K₃ δ β₂ k) ∧
    (⨆ k, cSeq g K₀ K₁ K₃ δ β₂ k) ≤ (⨆ k, cSeq g K₀ K₁ K₃ δ β₁ k) := by
  obtain ⟨hd0₁, hc0₁⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ₁
  have hact : ∀ j : ℕ, dSeq g K₀ K₁ K₃ δ β₁ (j + 1) < dSeq g K₀ K₁ K₃ δ β₁ j ∧
      cSeq g K₀ K₁ K₃ δ β₁ j < cSeq g K₀ K₁ K₃ δ β₁ (j + 1) := fun j ↦
    h.dSeq_lt_and_cSeq_lt_of_lt_kZero hβ₁ (htop ▸ ENat.natCast_lt_top (j + 1))
  have hall : ∀ k : ℕ, dSeq g K₀ K₁ K₃ δ β₁ (k + 1) < dSeq g K₀ K₁ K₃ δ β₂ (k + 1) ∧
      cSeq g K₀ K₁ K₃ δ β₂ (k + 1) < cSeq g K₀ K₁ K₃ δ β₁ (k + 1) := fun k ↦ by
    obtain ⟨hd, hc⟩ := h.dSeq_lt_and_cSeq_gt_of_active_base hlt_β hd0₁.le hc0₁.le hd0₂ hc0₂ k
      (fun j _ ↦ (hact j).1) (fun j _ ↦ (hact j).2)
    exact ⟨hd, hc (hact k).2⟩
  refine ⟨hall, le_ciInf fun k ↦ le_trans (dLim_def g K₀ K₁ K₃ δ β₁ ▸ h.dLim_le_dSeq hβ₁ k) ?_,
    ciSup_le fun k ↦ le_trans ?_ (cLim_def g K₀ K₁ K₃ δ β₁ ▸ h.cSeq_le_cLim hβ₁ k)⟩
  · cases k <;> [simp; exact (hall _).1.le]
  · cases k <;> [simp; exact (hall _).2.le]

end AttractingSeqProps

end IsFourEquilibriaMap

end Papers.arxiv_2208_08980
