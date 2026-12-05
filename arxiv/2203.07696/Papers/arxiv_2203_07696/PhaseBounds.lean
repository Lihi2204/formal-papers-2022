/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_07696.Defs

import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Phase
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Phase Calculus, Bessel Zero Bounds, and Weyl Moments (`arXiv:2203.07696v4`)

Analytic phase bounds, weighted Bessel zero-counting comparisons, and moment/inverse properties of
the lattice phase function $G_\lambda$ from Sections 3–4 of N. Filonov, M. Levitin, I. Polterovich,
and D. A. Sher, *Pólya's conjecture for Euclidean balls* (`arXiv:2203.07696v4`):

1. **Bessel and Bessel-derivative zero-counting bounds (Section 3)**:
   `ncard_paperBesselZero_le_floor` and `floor_le_ncard_paperBesselDerivZero` establishing the
   two-sided floor enclosures between 1-indexed zeros $j_{\nu, k}$, $j'_{\nu, k}$ and
   `dirichletPhaseBound` / `neumannPhaseBound`; boundary vanishing for $\lambda \le \nu$ together
   with the $(\nu, \lambda) = (0, 0)$ Neumann boundary witness; Hethcote's order-$0$ lower bound;
   Olver's comparison sequence `altComparisonZero`; and the weighted sum inequalities comparing
   radial Bessel-zero counts against `dirichletLatticeCount` and `neumannLatticeCount2D`.
2. **Differential, convexity, Lipschitz, and inverse theory of $G_\lambda$ (Section 4)**:
   `C^1` regularity, explicit first and second derivatives, strict antitonicity, convexity, and
   global $\frac{1}{2}$-Lipschitz continuity of `latticePhase`, together with its inverse
   `latticePhaseInv` on $[0, \lambda / \pi]$ and the continuity, strict antitonicity, and convexity
   of `latticePhaseInv`.
3. **Weighted Beta-Gamma moments and $G_\lambda^{-1}(1 / 4)$ enclosures (Section 4)**:
   exact moment formula `integral_rpow_mul_latticePhase`, unweighted integral
   `integral_latticePhase`, Weyl leading-term identity
   `two_div_factorial_mul_integral_pow_mul_latticePhase`, and the upper and lower enclosures
   `latticePhaseInv_quarter_lt_sub_one` and `mul_cos_le_latticePhaseInv_quarter` via `r1Threshold`.

## Main declarations

* `Papers.«arxiv-2203.07696».ncard_paperBesselZero_le_floor`,
  `Papers.«arxiv-2203.07696».ncard_paperBesselDerivZero_zero_eq`,
  `Papers.«arxiv-2203.07696».ncard_paperBesselDerivZero_pos_eq`,
  `Papers.«arxiv-2203.07696».floor_le_ncard_paperBesselDerivZero`.
* `Papers.«arxiv-2203.07696».ncard_paperBesselZero_eq_zero_of_le`,
  `Papers.«arxiv-2203.07696».floor_dirichletPhaseBound_eq_zero_of_le`,
  `Papers.«arxiv-2203.07696».ncard_paperBesselDerivZero_eq_zero_of_le_of_pos`,
  `Papers.«arxiv-2203.07696».floor_neumannPhaseBound_eq_zero_of_le`,
  `Papers.«arxiv-2203.07696».ncard_paperBesselDerivZero_zero_zero`,
  `Papers.«arxiv-2203.07696».ncard_paperBesselDerivZero_zero_zero_ne_floor`.
* `Papers.«arxiv-2203.07696».pi_mul_sub_quarter_lt_paperBesselZero_zero`,
  `Papers.«arxiv-2203.07696».pi_mul_sub_quarter_le_paperBesselZero_zero`,
  `Papers.«arxiv-2203.07696».altComparisonZero`,
  `Papers.«arxiv-2203.07696».sin_pi_mul_dirichletPhaseBound_altComparisonZero`,
  `Papers.«arxiv-2203.07696».ncard_altComparisonZero_eq_floor`,
  `Papers.«arxiv-2203.07696».altComparisonZero_lt_paperBesselZero`,
  `Papers.«arxiv-2203.07696».altComparisonZero_le_paperBesselZero`.
* `Papers.«arxiv-2203.07696».sum_sphericalMultiplicity_mul_ncard_paperBesselZero_le`,
  `Papers.«arxiv-2203.07696».finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_eq`,
  `Papers.«arxiv-2203.07696».finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_le`,
  `Papers.«arxiv-2203.07696».neumannLatticeCount2D_le_ncard_add_two_mul_sum`.
* `Papers.«arxiv-2203.07696».continuousOn_latticePhase`,
  `Papers.«arxiv-2203.07696».continuousOn_Ici_latticePhase`,
  `Papers.«arxiv-2203.07696».hasDerivWithinAt_latticePhase`,
  `Papers.«arxiv-2203.07696».contDiffOn_latticePhase`,
  `Papers.«arxiv-2203.07696».contDiffOn_Ici_latticePhase`,
  `Papers.«arxiv-2203.07696».strictAntiOn_latticePhase`,
  `Papers.«arxiv-2203.07696».antitoneOn_latticePhase`,
  `Papers.«arxiv-2203.07696».hasDerivAt_deriv_latticePhase`,
  `Papers.«arxiv-2203.07696».convexOn_latticePhase`,
  `Papers.«arxiv-2203.07696».convexOn_Ici_latticePhase`,
  `Papers.«arxiv-2203.07696».abs_latticePhase_sub_le`.
* `Papers.«arxiv-2203.07696».latticePhaseInv`, `Papers.«arxiv-2203.07696».latticePhaseInv_mem_Icc`,
  `Papers.«arxiv-2203.07696».latticePhase_latticePhaseInv`,
  `Papers.«arxiv-2203.07696».latticePhaseInv_latticePhase`,
  `Papers.«arxiv-2203.07696».continuousOn_latticePhaseInv`,
  `Papers.«arxiv-2203.07696».strictAntiOn_latticePhaseInv`,
  `Papers.«arxiv-2203.07696».convexOn_latticePhaseInv`.
* `Papers.«arxiv-2203.07696».integral_rpow_mul_latticePhase`,
  `Papers.«arxiv-2203.07696».integral_latticePhase`,
  `Papers.«arxiv-2203.07696».two_div_factorial_mul_integral_pow_mul_latticePhase`.
* `Papers.«arxiv-2203.07696».latticePhase_sub_one_lt_quarter`,
  `Papers.«arxiv-2203.07696».latticePhaseInv_quarter_lt_sub_one`,
  `Papers.«arxiv-2203.07696».r1Threshold`,
  `Papers.«arxiv-2203.07696».mul_cos_le_latticePhaseInv_quarter`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* `\label{prop:mainbound}`, `\label{eq:nucountD}`, `\label{eq:nucountN}`:
  `ncard_paperBesselZero_le_floor`, `floor_le_ncard_paperBesselDerivZero`.
* Lines 585–595 (Remarks 3.2 and 3.3) and `\label{lem:altproof}`:
  `ncard_paperBesselZero_eq_zero_of_le`, `floor_dirichletPhaseBound_eq_zero_of_le`,
  `ncard_paperBesselDerivZero_eq_zero_of_le_of_pos`, `floor_neumannPhaseBound_eq_zero_of_le`,
  `ncard_paperBesselDerivZero_zero_zero`, `ncard_paperBesselDerivZero_zero_zero_ne_floor`,
  `pi_mul_sub_quarter_lt_paperBesselZero_zero`, `altComparisonZero`,
  `sin_pi_mul_dirichletPhaseBound_altComparisonZero`, `ncard_altComparisonZero_eq_floor`,
  `altComparisonZero_lt_paperBesselZero`.
* `\label{thm:sher}` (algebraic reduction via `\eqref{eq:NDballfinite}`, `\eqref{eq:NNdisk}`):
  `sum_sphericalMultiplicity_mul_ncard_paperBesselZero_le`,
  `finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_eq`,
  `finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_le`,
  `neumannLatticeCount2D_le_ncard_add_two_mul_sum`.
* `\label{lem:Gdiff}`: `contDiffOn_latticePhase`, `contDiffOn_Ici_latticePhase`,
  `hasDerivWithinAt_latticePhase`, `hasDerivAt_deriv_latticePhase`, `strictAntiOn_latticePhase`,
  `convexOn_latticePhase`, `abs_latticePhase_sub_le`, `latticePhaseInv`,
  `continuousOn_latticePhaseInv`, `strictAntiOn_latticePhaseInv`, `convexOn_latticePhaseInv`.
* `\label{lem:Gint}`, `\label{cor:GintW}`: `integral_rpow_mul_latticePhase`,
  `integral_latticePhase`, `two_div_factorial_mul_integral_pow_mul_latticePhase`.
* `\label{lem:Ginv}`: `latticePhase_sub_one_lt_quarter`, `latticePhaseInv_quarter_lt_sub_one`,
  `r1Threshold`, `mul_cos_le_latticePhaseInv_quarter`.

## Formalization notes

* **Remark 3.2 (`polya_balls_journal_arXiv_v4.tex`, line 585)**: the remark asserts that for all
  $\lambda \in [0, \nu]$ both `\eqref{eq:nucountD}` and `\eqref{eq:nucountN}` reduce to the
  identities $0 = \lfloor s^\aleph \rfloor = 0$. While `\eqref{eq:nucountD}` reduces to $0 = 0$ for
  all $\nu \ge 0$ and $\lambda \in [0, \nu]$, and `\eqref{eq:nucountN}` reduces to $0 = 0$ whenever
  $\nu > 0$ and $\lambda \in [0, \nu]$ (`ncard_paperBesselDerivZero_eq_zero_of_le_of_pos`), at the
  degenerate point $\nu = 0$, $\lambda = 0 \in [0, 0]$ the paper's convention $j'_{0, 1} = 0$
  gives $\#\{k \in \mathbb{N} : j'_{0, k} \le 0\} = 1 \ne 0 = \lfloor A^{\mathrm{N}}_0(0) \rfloor$
  (`ncard_paperBesselDerivZero_zero_zero`, `ncard_paperBesselDerivZero_zero_zero_ne_floor`); note
  that the inequality $1 \ge 0$ in `\eqref{eq:nucountN}` remains valid there.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology

/-! ### 1. Bessel Zero-Counting Bounds, Remark 3.2 Erratum, and Comparison Zeros -/

section BesselZeroCounting

/-- **Dirichlet Bessel zero-counting upper bound**: for every order $\nu \ge 0$ and spectral
parameter $\lambda \in \mathbb{R}$,
$$\#\{k \in \mathbb{N} : j_{\nu, k} \le \lambda\} \le
  \lfloor A^{\mathrm{D}}_\nu(\lambda) \rfloor.$$ -/
theorem ncard_paperBesselZero_le_floor {nu lam : ℝ} (hnu : 0 ≤ nu) :
    ({k : ℕ | 1 ≤ k ∧ paperBesselZero nu k ≤ lam}).ncard ≤
      ⌊dirichletPhaseBound nu lam⌋₊ := by
  simp_rw [paperBesselZero_def]
  rw [dirichletPhaseBound_eq]
  exact Real.ncard_besselJOrderZero_le_floor hnu

private lemma finite_besselJDerivPosZero_le_local {nu : ℝ} (hnu : 0 ≤ nu) (lam : ℝ) :
    ({k : ℕ | Real.besselJDerivPosZero nu k ≤ lam}).Finite := by
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop_atTop.mp (Real.tendsto_besselJDerivPosZero_atTop hnu)) (lam + 1)
  refine (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  rw [Set.mem_ofPred_eq] at hk
  by_contra! hge
  linarith [hk, hN k hge]

/-- Order-$0$ Neumann zero-count decomposition for $\lambda \ge 0$: the 1-indexed count of
$j'_{0, k} \le \lambda$ equals $1$ (for $j'_{0, 1} = 0$) plus the count of positive critical points
`Real.besselJDerivPosZero 0 k ≤ lam`. -/
theorem ncard_paperBesselDerivZero_zero_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ lam}).ncard =
      1 + ({k : ℕ | Real.besselJDerivPosZero 0 k ≤ lam}).ncard := by
  let S₀ : Set ℕ := {k : ℕ | Real.besselJDerivPosZero 0 k ≤ lam}
  let T : Set ℕ := (fun j : ℕ ↦ j + 2) '' S₀
  have hset : {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ lam} = insert 1 T := by
    ext k
    simp only [T, S₀, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hk1, hkle⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact Or.inl rfl
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        rw [paperBesselDerivZero_zero_add_two] at hkle
        exact Or.inr ⟨j, hkle, rfl⟩
    · rcases h with rfl | ⟨j, hj, rfl⟩
      · exact ⟨le_rfl, by rwa [paperBesselDerivZero_zero_one]⟩
      · exact ⟨by omega, by rwa [paperBesselDerivZero_zero_add_two]⟩
  have hT_fin : T.Finite := (finite_besselJDerivPosZero_le_local le_rfl lam).image _
  have h1_notMem : 1 ∉ T := by
    rintro ⟨j, _, hj⟩
    change j + 2 = 1 at hj
    omega
  rw [hset, Set.ncard_insert_of_notMem h1_notMem hT_fin,
    Set.ncard_image_of_injective S₀ (fun a b (h : a + 2 = b + 2) ↦ by omega), add_comm]

/-- Positive-order Neumann zero-count index-shift identity: for $\nu > 0$, the 1-indexed count of
$j'_{\nu, k} \le \lambda$ coincides with `{k | Real.besselJDerivPosZero nu k ≤ lam}.ncard`. -/
theorem ncard_paperBesselDerivZero_pos_eq {nu : ℝ} (hnu : 0 < nu) (lam : ℝ) :
    ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero nu k ≤ lam}).ncard =
      ({k : ℕ | Real.besselJDerivPosZero nu k ≤ lam}).ncard := by
  let S₀ : Set ℕ := {k : ℕ | Real.besselJDerivPosZero nu k ≤ lam}
  have hset : {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero nu k ≤ lam} = (fun j : ℕ ↦ j + 1) '' S₀ := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hk1, hkle⟩ ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [paperBesselDerivZero_of_pos hnu (Nat.le_add_left 1 j), Nat.add_sub_cancel] at hkle
      exact ⟨j, hkle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Set.mem_ofPred_eq] at hj
      refine ⟨Nat.le_add_left 1 j, ?_⟩
      rwa [paperBesselDerivZero_of_pos hnu (Nat.le_add_left 1 j), Nat.add_sub_cancel]
  rw [hset, Set.ncard_image_of_injective S₀ (fun a b (h : a + 1 = b + 1) ↦ by omega)]

/-- **Neumann Bessel-derivative zero-counting lower bound**: for every order $\nu \ge 0$ and
spectral parameter $\lambda \in \mathbb{R}$,
$$\lfloor A^{\mathrm{N}}_\nu(\lambda) \rfloor \le
  \#\{k \in \mathbb{N} : j'_{\nu, k} \le \lambda\}.$$ -/
theorem floor_le_ncard_paperBesselDerivZero {nu lam : ℝ} (hnu : 0 ≤ nu) :
    ⌊neumannPhaseBound nu lam⌋₊ ≤
      ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero nu k ≤ lam}).ncard := by
  rw [neumannPhaseBound_eq]
  rcases hnu.eq_or_lt with rfl | hnu_pos
  · by_cases hpi4 : Real.pi / 4 ≤ lam
    · have hlam0 : 0 ≤ lam := le_trans (by positivity) hpi4
      rw [Real.realBesselPhase_zero_of_nonneg hlam0, ncard_paperBesselDerivZero_zero_eq hlam0]
      have hsub_nn : 0 ≤ lam / Real.pi - 1 / 4 := by
        have hdiv : (1 : ℝ) / 4 ≤ lam / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
          linarith
        linarith
      rw [show lam / Real.pi + 3 / 4 = (lam / Real.pi - 1 / 4) + 1 by ring,
        Nat.floor_add_one hsub_nn, add_comm]
      exact Nat.add_le_add_left (Real.le_ncard_besselJDerivPosZero_zero hpi4) 1
    · have hlt : Real.realBesselPhase 0 lam / Real.pi + 3 / 4 < 1 := by
        rw [Real.realBesselPhase_zero_left]
        have hm : max lam 0 < Real.pi / 4 := max_lt (not_le.mp hpi4) (by positivity)
        have hdiv : max lam 0 / Real.pi < 1 / 4 := by
          rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
          linarith
        linarith
      rw [Nat.floor_eq_zero.mpr hlt]
      exact Nat.zero_le _
  · rw [ncard_paperBesselDerivZero_pos_eq hnu_pos]
    exact Real.le_ncard_besselJDerivPosZero hnu_pos

/-- Vanishing of the Dirichlet zero count on the turning-point shadow $\lambda \le \nu$
($\nu \ge 0$). -/
theorem ncard_paperBesselZero_eq_zero_of_le {nu lam : ℝ} (hnu : 0 ≤ nu) (hlam : lam ≤ nu) :
    ({k : ℕ | 1 ≤ k ∧ paperBesselZero nu k ≤ lam}).ncard = 0 := by
  have hemp : {k : ℕ | 1 ≤ k ∧ paperBesselZero nu k ≤ lam} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hk1
    exact not_le.mpr (hlam.trans_lt (lt_paperBesselZero hnu hk1))
  rw [hemp, Set.ncard_empty]

/-- Vanishing of $\lfloor A^{\mathrm{D}}_\nu(\lambda) \rfloor$ for $\lambda \le \nu$. -/
theorem floor_dirichletPhaseBound_eq_zero_of_le {nu lam : ℝ} (hlam : lam ≤ nu) :
    ⌊dirichletPhaseBound nu lam⌋₊ = 0 := by
  rw [dirichletPhaseBound_eq, Real.realBesselPhase_of_le hlam, zero_div, zero_add]
  exact Nat.floor_eq_zero.mpr (by norm_num)

/-- Repaired Neumann shadow-region vanishing: for strictly positive order $\nu > 0$ and
$\lambda \le \nu$, $\#\{k \in \mathbb{N} : j'_{\nu, k} \le \lambda\} = 0$. -/
theorem ncard_paperBesselDerivZero_eq_zero_of_le_of_pos {nu lam : ℝ} (hnu : 0 < nu)
    (hlam : lam ≤ nu) :
    ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero nu k ≤ lam}).ncard = 0 := by
  have hemp : {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero nu k ≤ lam} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hk1
    exact not_le.mpr (hlam.trans_lt (lt_paperBesselDerivZero_of_pos hnu hk1))
  rw [hemp, Set.ncard_empty]

/-- Vanishing of $\lfloor A^{\mathrm{N}}_\nu(\lambda) \rfloor$ for $\lambda \le \nu$. -/
theorem floor_neumannPhaseBound_eq_zero_of_le {nu lam : ℝ} (hlam : lam ≤ nu) :
    ⌊neumannPhaseBound nu lam⌋₊ = 0 := by
  rw [neumannPhaseBound_eq, Real.realBesselPhase_of_le hlam, zero_div, zero_add]
  exact Nat.floor_eq_zero.mpr (by norm_num)

/-- Boundary evaluation at $(\nu, \lambda) = (0, 0)$: because $j'_{0, 1} = 0$ and $j'_{0, k} > 0$
for $k \ge 2$, $\#\{k \in \mathbb{N} : j'_{0, k} \le 0\} = 1$. -/
theorem ncard_paperBesselDerivZero_zero_zero :
    ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ 0}).ncard = 1 := by
  rw [ncard_paperBesselDerivZero_zero_eq le_rfl]
  have hemp : {k : ℕ | Real.besselJDerivPosZero 0 k ≤ 0} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr (Real.besselJDerivPosZero_pos le_rfl k)
  rw [hemp, Set.ncard_empty, add_zero]

/-- Discrepancy at the $(\nu, \lambda) = (0, 0)$ boundary point:
$\#\{k \in \mathbb{N} : 1 \le k \wedge j'_{0, k} \le 0\} = 1 \ne 0 =
\lfloor A^{\mathrm{N}}_0(0) \rfloor_+$. -/
theorem ncard_paperBesselDerivZero_zero_zero_ne_floor :
    ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ 0}).ncard ≠
      ⌊neumannPhaseBound 0 0⌋₊ := by
  rw [ncard_paperBesselDerivZero_zero_zero, floor_neumannPhaseBound_eq_zero_of_le le_rfl]
  exact one_ne_zero

/-- Hethcote's strict order-$0$ lower bound $\pi (k - 1 / 4) < j_{0, k}$ for $k \ge 1$. -/
theorem pi_mul_sub_quarter_lt_paperBesselZero_zero {k : ℕ} (hk : 1 ≤ k) :
    Real.pi * ((k : ℝ) - 1 / 4) < paperBesselZero 0 k := by
  rw [mul_comm, paperBesselZero_def]
  exact Real.lt_besselJOrderZero_zero hk

/-- Weak form $\pi (k - 1 / 4) \le j_{0, k}$ for $k \ge 1$. -/
theorem pi_mul_sub_quarter_le_paperBesselZero_zero {k : ℕ} (hk : 1 ≤ k) :
    Real.pi * ((k : ℝ) - 1 / 4) ≤ paperBesselZero 0 k :=
  (pi_mul_sub_quarter_lt_paperBesselZero_zero hk).le

/-- Olver's Dirichlet phase-inversion comparison sequence $a_{\nu, k}$ solving
$A^{\mathrm{D}}_\nu(a_{\nu, k}) = k$ on $[\nu, \infty)$ for $\nu \ge 0$ and $k \ge 1$. -/
def altComparisonZero (nu : ℝ) (k : ℕ) : ℝ :=
  Real.olverDirichletZero nu k

/-- Unfolding formula for `altComparisonZero`. -/
theorem altComparisonZero_def (nu : ℝ) (k : ℕ) :
    altComparisonZero nu k = Real.olverDirichletZero nu k :=
  rfl

@[simp, grind =]
theorem altComparisonZero_zero (nu : ℝ) : altComparisonZero nu 0 = 0 :=
  Real.olverDirichletZero_zero nu

/-- Turning-point lower bound $\nu \le a_{\nu, k}$ for $\nu \ge 0$ and $k \ge 1$. -/
theorem le_altComparisonZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    nu ≤ altComparisonZero nu k := by
  rw [altComparisonZero_def]
  exact Real.le_olverDirichletZero hnu hk

/-- Strict monotonicity of $k \mapsto a_{\nu, k}$ on $\mathbb{N}$ for $\nu \ge 0$. -/
theorem strictMono_altComparisonZero {nu : ℝ} (hnu : 0 ≤ nu) :
    StrictMono (altComparisonZero nu) := by
  rw [show altComparisonZero nu = Real.olverDirichletZero nu from
    funext (altComparisonZero_def nu)]
  exact Real.strictMono_olverDirichletZero hnu

/-- Exact integer phase evaluation $A^{\mathrm{D}}_\nu(a_{\nu, k}) = k$ for $\nu \ge 0$ and
$k \ge 1$. -/
theorem dirichletPhaseBound_altComparisonZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    dirichletPhaseBound nu (altComparisonZero nu k) = k := by
  rw [dirichletPhaseBound_eq, altComparisonZero_def, Real.realBesselPhase_olverDirichletZero hnu hk]
  field_simp [Real.pi_pos.ne']
  ring

/-- Every $a_{\nu, k}$ ($\nu \ge 0$, $k \ge 1$) is a zero of
$\lambda \mapsto \sin(\pi A^{\mathrm{D}}_\nu(\lambda))$. -/
theorem sin_pi_mul_dirichletPhaseBound_altComparisonZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.sin (Real.pi * dirichletPhaseBound nu (altComparisonZero nu k)) = 0 := by
  rw [dirichletPhaseBound_altComparisonZero hnu hk, mul_comm]
  exact Real.sin_nat_mul_pi k

/-- Exact counting identity
$\#\{k \in \mathbb{N} : a_{\nu, k} \le \lambda\} = \lfloor A^{\mathrm{D}}_\nu(\lambda) \rfloor$
for $\nu \ge 0$. -/
theorem ncard_altComparisonZero_eq_floor {nu lam : ℝ} (hnu : 0 ≤ nu) :
    ({k : ℕ | 1 ≤ k ∧ altComparisonZero nu k ≤ lam}).ncard =
      ⌊dirichletPhaseBound nu lam⌋₊ := by
  simp_rw [altComparisonZero_def]
  rw [dirichletPhaseBound_eq]
  exact Real.ncard_olverDirichletZero_eq_floor hnu

/-- Strict Sturm–Olver comparison $a_{\nu, k} < j_{\nu, k}$ for $\nu \ge 0$ and $k \ge 1$. -/
theorem altComparisonZero_lt_paperBesselZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    altComparisonZero nu k < paperBesselZero nu k := by
  rw [altComparisonZero_def, paperBesselZero_def]
  exact Real.olverDirichletZero_lt_besselJOrderZero hnu hk

/-- Weak Sturm–Olver comparison $a_{\nu, k} \le j_{\nu, k}$ for $\nu \ge 0$ and $k \ge 1$. -/
theorem altComparisonZero_le_paperBesselZero {nu : ℝ} (hnu : 0 ≤ nu) {k : ℕ} (hk : 1 ≤ k) :
    altComparisonZero nu k ≤ paperBesselZero nu k :=
  (altComparisonZero_lt_paperBesselZero hnu hk).le

/-! ### 2. Algebraic Weighted Bessel-Zero Sum Inequalities -/

/-- Weighted Dirichlet Bessel-zero sum upper bound: for $d \ge 2$ and $\lambda \in \mathbb{R}$,
the weighted radial zero count up to angular degree $\lfloor \lambda - d / 2 + 1 \rfloor$ is
bounded above by $P^{\mathrm{D}}_d(\lambda)$. -/
theorem sum_sphericalMultiplicity_mul_ncard_paperBesselZero_le {d : ℕ} (hd : 2 ≤ d) (lam : ℝ) :
    ∑ m ∈ (if lam < (d : ℝ) / 2 - 1 then ∅ else Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊),
      sphericalMultiplicity d m *
        ({k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}).ncard ≤
      dirichletLatticeCount d lam := by
  rw [dirichletLatticeCount_eq_sum_phaseBound hd lam]
  split_ifs with hlt
  · simp
  · refine Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_left _ ?_
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact ncard_paperBesselZero_le_floor (by linarith)

/-- Exact truncation of the infinite angular sum of Dirichlet Bessel zero counts for $d \ge 2$. -/
theorem finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_eq {d : ℕ} (hd : 2 ≤ d)
    (lam : ℝ) :
    (∑ᶠ m : ℕ, sphericalMultiplicity d m *
        ({k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}).ncard) =
      ∑ m ∈ (if lam < (d : ℝ) / 2 - 1 then ∅ else Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊),
        sphericalMultiplicity d m *
          ({k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}).ncard := by
  let f : ℕ → ℕ := fun m ↦ sphericalMultiplicity d m *
    ({k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}).ncard
  let S : Finset ℕ :=
    if lam < (d : ℝ) / 2 - 1 then ∅ else Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsupp : Function.support f ⊆ (S : Set ℕ) := fun m hm ↦ by
    rw [Function.mem_support] at hm
    have hnu : 0 ≤ (m : ℝ) + (d : ℝ) / 2 - 1 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hlam_gt : (m : ℝ) + (d : ℝ) / 2 - 1 < lam := by
      by_contra! hle
      exact hm (by simp [f, ncard_paperBesselZero_eq_zero_of_le hnu hle])
    have hnlt : ¬(lam < (d : ℝ) / 2 - 1) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    simp only [S, hnlt, ↓reduceIte, Finset.mem_coe, Finset.mem_Icc, zero_le, true_and]
    exact Nat.le_floor (by linarith)
  exact finsum_eq_sum_of_support_subset f hsupp

/-- Full angular `finsum` Dirichlet bound against $P^{\mathrm{D}}_d(\lambda)$ for $d \ge 2$. -/
theorem finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_le {d : ℕ} (hd : 2 ≤ d)
    (lam : ℝ) :
    (∑ᶠ m : ℕ, sphericalMultiplicity d m *
        ({k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) + (d : ℝ) / 2 - 1) k ≤ lam}).ncard) ≤
      dirichletLatticeCount d lam := by
  rw [finsum_sphericalMultiplicity_mul_ncard_paperBesselZero_eq hd lam]
  exact sum_sphericalMultiplicity_mul_ncard_paperBesselZero_le hd lam

/-- Weighted planar Neumann Bessel-derivative zero-sum lower bound: for $\lambda \ge 0$,
$$P^{\mathrm{N}}_2(\lambda) \le \#\{k \in \mathbb{N} : j'_{0, k} \le \lambda\} +
  2 \sum_{m = 1}^{\lfloor \lambda \rfloor} \#\{k \in \mathbb{N} : j'_{m, k} \le \lambda\}.$$ -/
theorem neumannLatticeCount2D_le_ncard_add_two_mul_sum {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannLatticeCount2D lam ≤
      ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ lam}).ncard +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
          ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ lam}).ncard := by
  rw [neumannLatticeCount2D_eq_sum_phaseBound hlam]
  have hsplit : Finset.Icc 0 ⌊lam⌋₊ = insert 0 (Finset.Icc 1 ⌊lam⌋₊) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), sphericalMultiplicity_zero, one_mul, Nat.cast_zero]
  refine Nat.add_le_add (floor_le_ncard_paperBesselDerivZero le_rfl) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [sphericalMultiplicity_two_pos (Finset.mem_Icc.mp hm).1]
  exact Nat.mul_le_mul_left 2 (floor_le_ncard_paperBesselDerivZero (Nat.cast_nonneg m))

end BesselZeroCounting

/-! ### 3. Differential, Convexity, Lipschitz, and Inverse Properties of `latticePhase` -/

section LatticePhaseCalculus

/-- Strict positivity $0 < G_\lambda(z)$ for $0 \le z < \lambda$. -/
theorem latticePhase_pos {lam z : ℝ} (hz0 : 0 ≤ z) (hzlam : z < lam) :
    0 < latticePhase lam z := by
  rw [latticePhase_eq_realBesselPhase_div_pi]
  exact div_pos (Real.realBesselPhase_pos hz0 hzlam) Real.pi_pos

/-- Auxiliary global $C^1$ extension of $G_\lambda$ on $(-\lambda, \infty)$ for $\lambda > 0$. -/
private def latticePhaseExt (lam z : ℝ) : ℝ :=
  if z ≤ lam then (Real.sqrt (lam ^ 2 - z ^ 2) - z * Real.arccos (z / lam)) / Real.pi else 0

/-- Candidate derivative of `latticePhaseExt lam`. -/
private def latticePhaseExtDeriv (lam z : ℝ) : ℝ :=
  if z ≤ lam then -Real.arccos (z / lam) / Real.pi else 0

private lemma latticePhase_eq_ext_of_nonneg {lam z : ℝ} (hlam : 0 < lam) (hz : 0 ≤ z) :
    latticePhase lam z = latticePhaseExt lam z := by
  by_cases hzlam : z ≤ lam
  · rw [latticePhase_of_mem_Icc hlam ⟨hz, hzlam⟩]
    simp [latticePhaseExt, hzlam]
  · rw [latticePhase_of_gt (not_le.mp hzlam)]
    simp [latticePhaseExt, hzlam]

private lemma continuous_latticePhaseExt {lam : ℝ} (hlam : 0 < lam) :
    Continuous (latticePhaseExt lam) := by
  have h1 : ContinuousOn (latticePhaseExt lam) (Set.Iic lam) := by
    have hf : Continuous fun z : ℝ ↦
        (Real.sqrt (lam ^ 2 - z ^ 2) - z * Real.arccos (z / lam)) / Real.pi :=
      ((Real.continuous_sqrt.comp
        ((continuous_const (y := lam ^ 2)).sub (continuous_pow 2))).sub
        (continuous_id.mul (Real.continuous_arccos.comp (continuous_id.div_const lam)))).div_const
        Real.pi
    exact hf.continuousOn.congr fun z (hz : z ≤ lam) ↦ by simp [latticePhaseExt, hz]
  have h2 : ContinuousOn (latticePhaseExt lam) (Set.Ici lam) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun z (hz : lam ≤ z) ↦ ?_
    dsimp only [latticePhaseExt]
    split_ifs with h
    · have heq : z = lam := le_antisymm h hz
      subst heq
      rw [sub_self, Real.sqrt_zero, div_self hlam.ne', Real.arccos_one, mul_zero, sub_zero,
        zero_div]
    · rfl
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := lam)]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

private lemma continuous_latticePhaseExtDeriv {lam : ℝ} (hlam : 0 < lam) :
    Continuous (latticePhaseExtDeriv lam) := by
  have h1 : ContinuousOn (latticePhaseExtDeriv lam) (Set.Iic lam) := by
    have hf : Continuous fun z : ℝ ↦ -Real.arccos (z / lam) / Real.pi :=
      ((Real.continuous_arccos.comp (continuous_id.div_const lam)).neg).div_const Real.pi
    exact hf.continuousOn.congr fun z (hz : z ≤ lam) ↦ by simp [latticePhaseExtDeriv, hz]
  have h2 : ContinuousOn (latticePhaseExtDeriv lam) (Set.Ici lam) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun z (hz : lam ≤ z) ↦ ?_
    dsimp only [latticePhaseExtDeriv]
    split_ifs with h
    · have heq : z = lam := le_antisymm h hz
      subst heq
      rw [div_self hlam.ne', Real.arccos_one, neg_zero, zero_div]
    · rfl
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := lam)]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

private lemma hasDerivAt_latticePhaseExt {lam z : ℝ} (hlam : 0 < lam) (hz : -lam < z) :
    HasDerivAt (latticePhaseExt lam) (latticePhaseExtDeriv lam z) z := by
  rcases lt_trichotomy z lam with hlt | heq | hgt
  · have hs_pos : 0 < lam ^ 2 - z ^ 2 := by nlinarith
    have hp_pos : 0 < Real.sqrt (lam ^ 2 - z ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hdiv_lt : z / lam < 1 := (div_lt_one hlam).mpr hlt
    have hdiv_gt : -1 < z / lam := by
      rw [lt_div_iff₀ hlam]
      linarith
    have h1m : Real.sqrt (1 - (z / lam) ^ 2) = Real.sqrt (lam ^ 2 - z ^ 2) / lam := by
      rw [show 1 - (z / lam) ^ 2 = (lam ^ 2 - z ^ 2) / lam ^ 2 by field_simp [hlam.ne'],
        Real.sqrt_div hs_pos.le, Real.sqrt_sq hlam.le]
    have hev : latticePhaseExt lam =ᶠ[𝓝 z]
        fun t : ℝ ↦ (Real.sqrt (lam ^ 2 - t ^ 2) - t * Real.arccos (t / lam)) / Real.pi := by
      filter_upwards [eventually_lt_nhds hlt] with t ht using by simp [latticePhaseExt, ht.le]
    have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (lam ^ 2 - t ^ 2))
        (-(z / Real.sqrt (lam ^ 2 - z ^ 2))) z := by
      have hsq : HasDerivAt (fun t : ℝ ↦ lam ^ 2 - t ^ 2) (-(2 * z)) z := by
        simpa using (hasDerivAt_pow 2 z).const_sub (lam ^ 2)
      refine ((Real.hasDerivAt_sqrt hs_pos.ne').comp z hsq).congr_deriv ?_
      field_simp [hp_pos.ne']
    have harc : HasDerivAt (fun t : ℝ ↦ Real.arccos (t / lam))
        (-(1 / Real.sqrt (lam ^ 2 - z ^ 2))) z := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / lam) (1 / lam) z := by
        simpa using (hasDerivAt_id' z).div_const lam
      refine ((Real.hasDerivAt_arccos hdiv_gt.ne' hdiv_lt.ne).comp z hlin).congr_deriv ?_
      rw [h1m]
      field_simp [hlam.ne', hp_pos.ne']
    have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.arccos (t / lam))
        (Real.arccos (z / lam) - z / Real.sqrt (lam ^ 2 - z ^ 2)) z := by
      refine ((hasDerivAt_id' z).fun_mul harc).congr_deriv ?_
      ring
    refine (((hrt.fun_sub hprod).div_const Real.pi).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [latticePhaseExtDeriv, hlt.le, ↓reduceIte]
    ring
  · subst z
    have hval : latticePhaseExtDeriv lam lam = 0 := by
      simp [latticePhaseExtDeriv, div_self hlam.ne']
    have hg0 : latticePhaseExt lam lam = 0 := by
      simp [latticePhaseExt, div_self hlam.ne']
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * latticePhaseExt lam (lam + t)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun t : ℝ ↦ Real.arccos ((lam + t) / lam) / Real.pi) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hlam) zero_lt_one),
          self_mem_nhdsWithin] with t ht (htne : t ≠ 0)
        rcases lt_or_gt_of_ne htne with ht_neg | ht_pos
        · have hlt_t : lam + t < lam := by linarith
          have hgt_t : -lam < lam + t := by linarith [ht.1]
          have hrec : ∀ u ∈ Set.Ioo (lam + t) lam,
              HasDerivAt (latticePhaseExt lam) (-Real.arccos (u / lam) / Real.pi) u := by
            intro u hu
            have hs_u : 0 < lam ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2, hgt_t]
            have hp_u : 0 < Real.sqrt (lam ^ 2 - u ^ 2) := Real.sqrt_pos.mpr hs_u
            have hd_lt : u / lam < 1 := (div_lt_one hlam).mpr hu.2
            have hd_gt : -1 < u / lam := by rw [lt_div_iff₀ hlam]; linarith [hu.1, hgt_t]
            have h1m_u : Real.sqrt (1 - (u / lam) ^ 2) = Real.sqrt (lam ^ 2 - u ^ 2) / lam := by
              rw [show 1 - (u / lam) ^ 2 = (lam ^ 2 - u ^ 2) / lam ^ 2 by field_simp [hlam.ne'],
                Real.sqrt_div hs_u.le, Real.sqrt_sq hlam.le]
            have hev_u : latticePhaseExt lam =ᶠ[𝓝 u] fun s : ℝ ↦
                (Real.sqrt (lam ^ 2 - s ^ 2) - s * Real.arccos (s / lam)) / Real.pi := by
              filter_upwards [eventually_lt_nhds hu.2] with s hs using by
                simp [latticePhaseExt, hs.le]
            have hrt_u : HasDerivAt (fun s : ℝ ↦ Real.sqrt (lam ^ 2 - s ^ 2))
                (-(u / Real.sqrt (lam ^ 2 - u ^ 2))) u := by
              have hsq : HasDerivAt (fun s : ℝ ↦ lam ^ 2 - s ^ 2) (-(2 * u)) u := by
                simpa using (hasDerivAt_pow 2 u).const_sub (lam ^ 2)
              refine ((Real.hasDerivAt_sqrt hs_u.ne').comp u hsq).congr_deriv ?_
              field_simp [hp_u.ne']
            have harc_u : HasDerivAt (fun s : ℝ ↦ Real.arccos (s / lam))
                (-(1 / Real.sqrt (lam ^ 2 - u ^ 2))) u := by
              have hlin : HasDerivAt (fun s : ℝ ↦ s / lam) (1 / lam) u := by
                simpa using (hasDerivAt_id' u).div_const lam
              refine ((Real.hasDerivAt_arccos hd_gt.ne' hd_lt.ne).comp u hlin).congr_deriv ?_
              rw [h1m_u]; field_simp [hlam.ne', hp_u.ne']
            have hpr_u : HasDerivAt (fun s : ℝ ↦ s * Real.arccos (s / lam))
                (Real.arccos (u / lam) - u / Real.sqrt (lam ^ 2 - u ^ 2)) u :=
              ((hasDerivAt_id' u).fun_mul harc_u).congr_deriv (by ring)
            exact (((hrt_u.fun_sub hpr_u).div_const Real.pi).congr_of_eventuallyEq
              hev_u).congr_deriv (by ring)
          obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (latticePhaseExt lam) hlt_t
            (continuous_latticePhaseExt hlam).continuousOn
            (fun u hu ↦ (hrec u hu).differentiableAt.differentiableWithinAt)
          rw [(hrec c hc).deriv, hg0, zero_sub, show lam - (lam + t) = -t by ring,
            neg_div_neg_eq] at hce
          have hslope : t⁻¹ * latticePhaseExt lam (lam + t) =
              -Real.arccos (c / lam) / Real.pi := by
            rw [← div_eq_inv_mul]
            linarith
          rw [hslope, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.arccos_nonneg _),
            abs_of_pos Real.pi_pos]
          exact div_le_div_of_nonneg_right
            (Real.arccos_le_arccos (by rw [div_le_div_iff_of_pos_right hlam]; linarith [hc.1]))
            Real.pi_pos.le
        · have hz_gt : lam < lam + t := by linarith
          have hzero : latticePhaseExt lam (lam + t) = 0 := by
            simp [latticePhaseExt, not_le.mpr hz_gt]
          rw [hzero, mul_zero, norm_zero]
          exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
      · have hc : ContinuousAt (fun t : ℝ ↦ Real.arccos ((lam + t) / lam) / Real.pi) 0 :=
          ((Real.continuous_arccos.continuousAt.comp (by fun_prop)).div_const Real.pi)
        have h0 : Real.arccos ((lam + 0) / lam) / Real.pi = 0 := by
          rw [add_zero, div_self hlam.ne', Real.arccos_one, zero_div]
        have h1 : Tendsto (fun t : ℝ ↦ Real.arccos ((lam + t) / lam) / Real.pi)
            (𝓝[≠] 0) (𝓝 (Real.arccos ((lam + 0) / lam) / Real.pi)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rwa [h0] at h1
    simpa [hg0, smul_eq_mul] using hlim
  · have hev : latticePhaseExt lam =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht using by
        simp [latticePhaseExt, not_le.mpr ht]
    simpa [latticePhaseExtDeriv, not_le.mpr hgt] using
      (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev

/-- Continuity of `z ↦ latticePhase lam z` on $[0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem continuousOn_Ici_latticePhase (lam : ℝ) :
    ContinuousOn (latticePhase lam) (Set.Ici 0) := by
  by_cases hlam : 0 < lam
  · exact (continuous_latticePhaseExt hlam).continuousOn.congr fun z hz ↦
      latticePhase_eq_ext_of_nonneg hlam hz
  · exact continuousOn_const.congr fun z _ ↦ latticePhase_of_nonpos_left (not_lt.mp hlam) z

/-- Continuity of `z ↦ latticePhase lam z` on $[0, \lambda]$ for all $\lambda \in \mathbb{R}$. -/
theorem continuousOn_latticePhase (lam : ℝ) :
    ContinuousOn (latticePhase lam) (Set.Icc 0 lam) :=
  (continuousOn_Ici_latticePhase lam).mono Set.Icc_subset_Ici_self

/-- Interior derivative `G_λ'(z) = -arccos(z / λ) / π` on $(0, \lambda)$ for $\lambda > 0$. -/
theorem hasDerivAt_latticePhase_of_mem_Ioo {lam z : ℝ} (hlam : 0 < lam)
    (hz : z ∈ Set.Ioo 0 lam) :
    HasDerivAt (latticePhase lam) (-Real.arccos (z / lam) / Real.pi) z := by
  have hev : latticePhase lam =ᶠ[𝓝 z] latticePhaseExt lam := by
    filter_upwards [eventually_gt_nhds hz.1] with u hu using
      latticePhase_eq_ext_of_nonneg hlam hu.le
  refine ((hasDerivAt_latticePhaseExt hlam (by linarith [hz.1])).congr_of_eventuallyEq
    hev).congr_deriv ?_
  simp [latticePhaseExtDeriv, hz.2.le]

/-- Within-domain derivative of `latticePhase lam` on $[0, \infty)$ for $\lambda > 0$. -/
theorem hasDerivWithinAt_latticePhase_Ici {lam z : ℝ} (hlam : 0 < lam) (hz : 0 ≤ z) :
    HasDerivWithinAt (latticePhase lam)
      (if z ≤ lam then -Real.arccos (z / lam) / Real.pi else 0) (Set.Ici 0) z := by
  have hd := (hasDerivAt_latticePhaseExt hlam (by linarith)).hasDerivWithinAt (s := Set.Ici 0)
  exact (hd.congr (fun u hu ↦ latticePhase_eq_ext_of_nonneg hlam hu)
    (latticePhase_eq_ext_of_nonneg hlam hz)).congr_deriv (by rfl)

/-- Within-domain derivative `G_λ'(z) = -arccos(z / λ) / π` on $[0, \lambda]$ for $\lambda > 0$. -/
theorem hasDerivWithinAt_latticePhase {lam z : ℝ} (hlam : 0 < lam) (hz : z ∈ Set.Icc 0 lam) :
    HasDerivWithinAt (latticePhase lam) (-Real.arccos (z / lam) / Real.pi) (Set.Icc 0 lam) z := by
  refine ((hasDerivWithinAt_latticePhase_Ici hlam hz.1).mono Set.Icc_subset_Ici_self).congr_deriv ?_
  simp [hz.2]

/-- Left-endpoint derivative $G_\lambda'(0) = -1 / 2$ for $\lambda > 0$. -/
theorem derivWithin_latticePhase_zero {lam : ℝ} (hlam : 0 < lam) :
    derivWithin (latticePhase lam) (Set.Icc 0 lam) 0 = -1 / 2 := by
  rw [(hasDerivWithinAt_latticePhase hlam ⟨le_rfl, hlam.le⟩).derivWithin
    (uniqueDiffOn_Icc hlam 0 ⟨le_rfl, hlam.le⟩)]
  rw [zero_div, Real.arccos_zero]
  field_simp [Real.pi_pos.ne']

/-- Right-endpoint derivative $G_\lambda'(\lambda) = 0$ for $\lambda > 0$. -/
theorem derivWithin_latticePhase_self {lam : ℝ} (hlam : 0 < lam) :
    derivWithin (latticePhase lam) (Set.Icc 0 lam) lam = 0 := by
  rw [(hasDerivWithinAt_latticePhase hlam ⟨hlam.le, le_rfl⟩).derivWithin
    (uniqueDiffOn_Icc hlam lam ⟨hlam.le, le_rfl⟩)]
  rw [div_self hlam.ne', Real.arccos_one, neg_zero, zero_div]

/-- $C^1$ regularity of `latticePhase lam` on $[0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem contDiffOn_Ici_latticePhase (lam : ℝ) :
    ContDiffOn ℝ 1 (latticePhase lam) (Set.Ici 0) := by
  by_cases hlam : 0 < lam
  · rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun z hz ↦ (hasDerivWithinAt_latticePhase_Ici hlam hz).differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    refine (continuous_latticePhaseExtDeriv hlam).continuousOn.congr fun z hz ↦ ?_
    exact (hasDerivWithinAt_latticePhase_Ici hlam hz).derivWithin
      (uniqueDiffOn_Ici 0 z hz)
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun z _ ↦
      latticePhase_of_nonpos_left (not_lt.mp hlam) z

/-- $C^1$ regularity of `latticePhase lam` on $[0, \lambda]$ for all $\lambda \in \mathbb{R}$. -/
theorem contDiffOn_latticePhase (lam : ℝ) :
    ContDiffOn ℝ 1 (latticePhase lam) (Set.Icc 0 lam) :=
  (contDiffOn_Ici_latticePhase lam).mono Set.Icc_subset_Ici_self

/-- Strict antitonicity of `z ↦ latticePhase lam z` on $[0, \lambda]$ for $\lambda > 0$. -/
theorem strictAntiOn_latticePhase {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (latticePhase lam) (Set.Icc 0 lam) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 lam) (continuousOn_latticePhase lam) fun z hz ↦ ?_
  rw [interior_Icc] at hz
  rw [(hasDerivAt_latticePhase_of_mem_Ioo hlam hz).deriv]
  have harc_pos : 0 < Real.arccos (z / lam) :=
    Real.arccos_pos.mpr ((div_lt_one hlam).mpr hz.2)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr harc_pos) Real.pi_pos

/-- Antitonicity of `z ↦ latticePhase lam z` on $[0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem antitoneOn_latticePhase (lam : ℝ) :
    AntitoneOn (latticePhase lam) (Set.Ici 0) := by
  intro a ha b hb hab
  by_cases hlam : 0 < lam
  · by_cases hbl : b ≤ lam
    · exact (strictAntiOn_latticePhase hlam).antitoneOn ⟨ha, hab.trans hbl⟩ ⟨hb, hbl⟩ hab
    · rw [latticePhase_of_gt (not_le.mp hbl)]
      exact latticePhase_nonneg lam a
  · rw [latticePhase_of_nonpos_left (not_lt.mp hlam),
      latticePhase_of_nonpos_left (not_lt.mp hlam)]

/-- Second derivative $G_\lambda''(z) = 1 / (\pi \sqrt{\lambda^2 - z^2})$ on $(0, \lambda)$ for
$\lambda > 0$. -/
theorem hasDerivAt_deriv_latticePhase {lam z : ℝ} (hlam : 0 < lam) (hz : z ∈ Set.Ioo 0 lam) :
    HasDerivAt (deriv (latticePhase lam))
      (1 / (Real.pi * Real.sqrt (lam ^ 2 - z ^ 2))) z := by
  have hev : deriv (latticePhase lam) =ᶠ[𝓝 z]
      fun y : ℝ ↦ -Real.arccos (y / lam) / Real.pi := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using
      (hasDerivAt_latticePhase_of_mem_Ioo hlam hy).deriv
  have hs_pos : 0 < lam ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hp_pos : 0 < Real.sqrt (lam ^ 2 - z ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hdiv_lt : z / lam < 1 := (div_lt_one hlam).mpr hz.2
  have hdiv_gt : -1 < z / lam := by rw [lt_div_iff₀ hlam]; linarith [hz.1]
  have h1m : Real.sqrt (1 - (z / lam) ^ 2) = Real.sqrt (lam ^ 2 - z ^ 2) / lam := by
    rw [show 1 - (z / lam) ^ 2 = (lam ^ 2 - z ^ 2) / lam ^ 2 by field_simp [hlam.ne'],
      Real.sqrt_div hs_pos.le, Real.sqrt_sq hlam.le]
  have hlin : HasDerivAt (fun y : ℝ ↦ y / lam) (1 / lam) z := by
    simpa using (hasDerivAt_id' z).div_const lam
  refine (((((Real.hasDerivAt_arccos hdiv_gt.ne' hdiv_lt.ne).comp z hlin).neg).div_const
    Real.pi).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [h1m]
  field_simp [hlam.ne', hp_pos.ne', Real.pi_pos.ne']

/-- Convexity of `z ↦ latticePhase lam z` on $[0, \infty)$ for all $\lambda \in \mathbb{R}$. -/
theorem convexOn_Ici_latticePhase (lam : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (latticePhase lam) := by
  by_cases hlam : 0 < lam
  · have hderiv_eq : ∀ z ∈ Set.Ioi (0 : ℝ),
        deriv (latticePhase lam) z = latticePhaseExtDeriv lam z := fun z (hz : 0 < z) ↦ by
      have hev : latticePhase lam =ᶠ[𝓝 z] latticePhaseExt lam := by
        filter_upwards [eventually_gt_nhds hz] with u hu using
          latticePhase_eq_ext_of_nonneg hlam hu.le
      exact ((hasDerivAt_latticePhaseExt hlam (by linarith)).congr_of_eventuallyEq hev).deriv
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (continuousOn_Ici_latticePhase lam)
      (fun z hz ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · rw [interior_Ici] at hz
      have hz_pos : 0 < z := hz
      have hev : latticePhase lam =ᶠ[𝓝 z] latticePhaseExt lam := by
        filter_upwards [eventually_gt_nhds hz_pos] with u hu using
          latticePhase_eq_ext_of_nonneg hlam hu.le
      exact ((hasDerivAt_latticePhaseExt hlam (by linarith)).congr_of_eventuallyEq
        hev).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ha hb
      rw [hderiv_eq a ha, hderiv_eq b hb]
      dsimp only [latticePhaseExtDeriv]
      split_ifs with hal hbl hbl
      · exact div_le_div_of_nonneg_right
          (neg_le_neg (Real.arccos_le_arccos ((div_le_div_iff_of_pos_right hlam).mpr hab)))
          Real.pi_pos.le
      · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.arccos_nonneg _)) Real.pi_pos.le
      · linarith
      · exact le_rfl
  · refine (convexOn_const (0 : ℝ) (convex_Ici 0)).congr fun z _ ↦ ?_
    exact (latticePhase_of_nonpos_left (not_lt.mp hlam) z).symm

/-- Convexity of `z ↦ latticePhase lam z` on $[0, \lambda]$ for all $\lambda \in \mathbb{R}$. -/
theorem convexOn_latticePhase (lam : ℝ) :
    ConvexOn ℝ (Set.Icc 0 lam) (latticePhase lam) :=
  (convexOn_Ici_latticePhase lam).subset Set.Icc_subset_Ici_self (convex_Icc 0 lam)

/-- Uniform $\frac{1}{2}$-Lipschitz bound
$|G_\lambda(z) - G_\lambda(w)| \le \frac{1}{2} |z - w|$ for all $z, w \ge 0$ and
$\lambda \in \mathbb{R}$. -/
theorem abs_latticePhase_sub_le {lam z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    |latticePhase lam z - latticePhase lam w| ≤ (1 / 2) * |z - w| := by
  by_cases hlam : 0 < lam
  · have hbound : ∀ u ∈ Set.Ici (0 : ℝ),
        ‖if u ≤ lam then -Real.arccos (u / lam) / Real.pi else 0‖ ≤ (1 / 2 : ℝ) := by
      intro u (hu : 0 ≤ u)
      split_ifs with hul
      · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.arccos_nonneg _),
          abs_of_pos Real.pi_pos]
        have harc_le : Real.arccos (u / lam) ≤ Real.pi / 2 := by
          rw [← Real.arccos_zero]
          exact Real.arccos_le_arccos (div_nonneg hu hlam.le)
        rw [div_le_iff₀ Real.pi_pos]
        linarith
      · norm_num
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ hasDerivWithinAt_latticePhase_Ici hlam hu) hbound hw hz
  · rw [latticePhase_of_nonpos_left (not_lt.mp hlam),
      latticePhase_of_nonpos_left (not_lt.mp hlam), sub_self, abs_zero]
    positivity

/-- Inverse function $G_\lambda^{-1} : [0, \lambda / \pi] \to [0, \lambda]$ of `latticePhase lam`
for $\lambda > 0$ (extended by `0` outside its domain). -/
def latticePhaseInv (lam y : ℝ) : ℝ :=
  if 0 < lam ∧ y ∈ Set.Icc 0 (lam / Real.pi) then
    sInf {z : ℝ | z ∈ Set.Icc 0 lam ∧ latticePhase lam z ≤ y}
  else 0

/-- Unfolding formula for `latticePhaseInv`. -/
theorem latticePhaseInv_def (lam y : ℝ) :
    latticePhaseInv lam y =
      if 0 < lam ∧ y ∈ Set.Icc 0 (lam / Real.pi) then
        sInf {z : ℝ | z ∈ Set.Icc 0 lam ∧ latticePhase lam z ≤ y}
      else 0 :=
  rfl

private lemma latticePhaseInv_spec {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 (lam / Real.pi)) :
    latticePhaseInv lam y ∈ Set.Icc 0 lam ∧
      latticePhase lam (latticePhaseInv lam y) = y := by
  have hy_range : y ∈ Set.Icc (latticePhase lam lam) (latticePhase lam 0) := by
    rwa [latticePhase_self, latticePhase_zero hlam.le]
  obtain ⟨c, hc, hfc⟩ :=
    intermediate_value_Icc' hlam.le (continuousOn_latticePhase lam) hy_range
  let S : Set ℝ := {z : ℝ | z ∈ Set.Icc 0 lam ∧ latticePhase lam z ≤ y}
  have hcS : c ∈ S := ⟨hc, hfc.le⟩
  have hle : sInf S ≤ c := csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ hcS
  have hge : c ≤ sInf S := le_csInf ⟨c, hcS⟩ fun z hz ↦ by
    by_contra! hlt
    exact (hz.2.trans_lt (hfc ▸ strictAntiOn_latticePhase hlam hz.1 hc hlt)).false
  have heq : latticePhaseInv lam y = c := by
    simp only [latticePhaseInv_def, hlam, hy, and_self, ↓reduceIte]
    exact le_antisymm hle hge
  exact ⟨heq ▸ hc, heq ▸ hfc⟩

/-- Range enclosure $G_\lambda^{-1}(y) \in [0, \lambda]$ for $\lambda > 0$ and
$y \in [0, \lambda / \pi]$. -/
theorem latticePhaseInv_mem_Icc {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 (lam / Real.pi)) :
    latticePhaseInv lam y ∈ Set.Icc 0 lam :=
  (latticePhaseInv_spec hlam hy).1

/-- Right-inverse identity $G_\lambda(G_\lambda^{-1}(y)) = y$ for $\lambda > 0$ and
$y \in [0, \lambda / \pi]$. -/
@[simp, grind =]
theorem latticePhase_latticePhaseInv {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 (lam / Real.pi)) :
    latticePhase lam (latticePhaseInv lam y) = y :=
  (latticePhaseInv_spec hlam hy).2

/-- Left-inverse identity $G_\lambda^{-1}(G_\lambda(z)) = z$ for $\lambda > 0$ and
$z \in [0, \lambda]$. -/
@[simp, grind =]
theorem latticePhaseInv_latticePhase {lam z : ℝ} (hlam : 0 < lam) (hz : z ∈ Set.Icc 0 lam) :
    latticePhaseInv lam (latticePhase lam z) = z := by
  have hy : latticePhase lam z ∈ Set.Icc 0 (lam / Real.pi) :=
    ⟨latticePhase_nonneg lam z, latticePhase_le_div_pi hlam.le z⟩
  exact (strictAntiOn_latticePhase hlam).injOn
    (latticePhaseInv_mem_Icc hlam hy) hz (latticePhase_latticePhaseInv hlam hy)

/-- Left-endpoint inverse evaluation $G_\lambda^{-1}(0) = \lambda$ for $\lambda > 0$. -/
theorem latticePhaseInv_zero {lam : ℝ} (hlam : 0 < lam) :
    latticePhaseInv lam 0 = lam := by
  have h := latticePhaseInv_latticePhase hlam ⟨hlam.le, le_rfl⟩
  rwa [latticePhase_self] at h

/-- Right-endpoint inverse evaluation $G_\lambda^{-1}(\lambda / \pi) = 0$ for $\lambda > 0$. -/
theorem latticePhaseInv_div_pi {lam : ℝ} (hlam : 0 < lam) :
    latticePhaseInv lam (lam / Real.pi) = 0 := by
  have h := latticePhaseInv_latticePhase hlam ⟨le_rfl, hlam.le⟩
  rwa [latticePhase_zero hlam.le] at h

/-- Antitone Galois-equivalence $G_\lambda^{-1}(y) \le z \iff G_\lambda(z) \le y$ on
$[0, \lambda / \pi] \times [0, \lambda]$. -/
theorem latticePhaseInv_le_iff {lam y z : ℝ} (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 (lam / Real.pi)) (hz : z ∈ Set.Icc 0 lam) :
    latticePhaseInv lam y ≤ z ↔ latticePhase lam z ≤ y := by
  rw [← (strictAntiOn_latticePhase hlam).le_iff_ge hz (latticePhaseInv_mem_Icc hlam hy),
    latticePhase_latticePhaseInv hlam hy]

/-- Antitone Galois-equivalence $z \le G_\lambda^{-1}(y) \iff y \le G_\lambda(z)$ on
$[0, \lambda / \pi] \times [0, \lambda]$. -/
theorem le_latticePhaseInv_iff {lam y z : ℝ} (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 (lam / Real.pi)) (hz : z ∈ Set.Icc 0 lam) :
    z ≤ latticePhaseInv lam y ↔ y ≤ latticePhase lam z := by
  rw [← (strictAntiOn_latticePhase hlam).le_iff_ge (latticePhaseInv_mem_Icc hlam hy) hz,
    latticePhase_latticePhaseInv hlam hy]

/-- Strict antitonicity of `latticePhaseInv lam` on $[0, \lambda / \pi]$ for $\lambda > 0$. -/
theorem strictAntiOn_latticePhaseInv {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (latticePhaseInv lam) (Set.Icc 0 (lam / Real.pi)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  have hge := (strictAntiOn_latticePhase hlam).antitoneOn
    (latticePhaseInv_mem_Icc hlam hy₁) (latticePhaseInv_mem_Icc hlam hy₂) hle
  rw [latticePhase_latticePhaseInv hlam hy₁, latticePhase_latticePhaseInv hlam hy₂] at hge
  exact hlt.not_ge hge

/-- Continuity of `latticePhaseInv lam` on $[0, \lambda / \pi]$ for $\lambda > 0$. -/
theorem continuousOn_latticePhaseInv {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (latticePhaseInv lam) (Set.Icc 0 (lam / Real.pi)) := by
  let e : Set.Icc 0 (lam / Real.pi) ≃o Set.Icc 0 lam :=
    { toFun := fun y ↦
        ⟨lam - latticePhaseInv lam y.1,
          ⟨sub_nonneg.mpr (latticePhaseInv_mem_Icc hlam y.2).2,
            sub_le_self lam (latticePhaseInv_mem_Icc hlam y.2).1⟩⟩
      invFun := fun z ↦
        ⟨latticePhase lam (lam - z.1),
          ⟨latticePhase_nonneg lam _, latticePhase_le_div_pi hlam.le _⟩⟩
      left_inv := fun y ↦ Subtype.ext (by
        simp [sub_sub_cancel, latticePhase_latticePhaseInv hlam y.2])
      right_inv := fun z ↦ Subtype.ext (by
        have hmem : lam - z.1 ∈ Set.Icc 0 lam :=
          ⟨sub_nonneg.mpr z.2.2, sub_le_self lam z.2.1⟩
        simp [latticePhaseInv_latticePhase hlam hmem])
      map_rel_iff' := by
        intro y₁ y₂
        change lam - latticePhaseInv lam y₁.1 ≤ lam - latticePhaseInv lam y₂.1 ↔ y₁ ≤ y₂
        rw [sub_le_sub_iff_left,
          (strictAntiOn_latticePhaseInv hlam).le_iff_ge y₂.2 y₁.2]
        rfl }
  rw [continuousOn_iff_continuous_domRestrict]
  have hcomp : Continuous fun y : Set.Icc 0 (lam / Real.pi) ↦ lam - (e y).1 :=
    continuous_const.sub (continuous_subtype_val.comp e.continuous)
  refine hcomp.congr fun y ↦ ?_
  rw [Set.domRestrict_apply]
  change lam - (lam - latticePhaseInv lam y.1) = latticePhaseInv lam y.1
  ring

/-- Convexity of `latticePhaseInv lam` on $[0, \lambda / \pi]$ for $\lambda > 0$. -/
theorem convexOn_latticePhaseInv {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ (Set.Icc 0 (lam / Real.pi)) (latticePhaseInv lam) := by
  refine ⟨convex_Icc 0 (lam / Real.pi), fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hz₁ := latticePhaseInv_mem_Icc hlam hy₁
  have hz₂ := latticePhaseInv_mem_Icc hlam hy₂
  have hy_comb : a • y₁ + b • y₂ ∈ Set.Icc 0 (lam / Real.pi) :=
    convex_Icc 0 (lam / Real.pi) hy₁ hy₂ ha hb hab
  have hz_comb : a • latticePhaseInv lam y₁ + b • latticePhaseInv lam y₂ ∈ Set.Icc 0 lam :=
    convex_Icc 0 lam hz₁ hz₂ ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hy_comb hz_comb
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [latticePhaseInv_le_iff hlam hy_comb hz_comb]
  have hconv := (convexOn_latticePhase lam).2 hz₁ hz₂ ha hb hab
  rwa [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    latticePhase_latticePhaseInv hlam hy₁, latticePhase_latticePhaseInv hlam hy₂] at hconv

end LatticePhaseCalculus

/-! ### 4. Weighted Beta–Gamma Moments and Leading Weyl Integral -/

section LatticePhaseMoments

private lemma integral_cos_rpow_mul_sin_sub_cos {beta : ℝ} (hbeta : 0 ≤ beta) :
    ∫ τ in (0 : ℝ)..(Real.pi / 2),
        Real.cos τ ^ beta * (Real.sin τ - τ * Real.cos τ) * Real.sin τ =
      (∫ τ in (0 : ℝ)..(Real.pi / 2), Real.cos τ ^ (beta + 2)) /
        ((beta + 1) * (beta + 2)) := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  let H : ℝ → ℝ := fun τ ↦
    -Real.sin τ * Real.cos τ ^ (beta + 1) / (beta + 1) +
      τ * Real.cos τ ^ (beta + 2) / (beta + 2)
  have hb1 : 0 < beta + 1 := by linarith
  have hb2 : 0 < beta + 2 := by linarith
  have hH_cont : ContinuousOn H (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.add ?_ ?_
    · exact ((Real.continuous_sin.neg.continuousOn.mul
        (Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr hb1.le)).div_const
        (beta + 1))
    · exact ((continuousOn_id.mul
        (Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr hb2.le)).div_const
        (beta + 2))
  have hH_deriv : ∀ τ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt H
        (Real.cos τ ^ beta * (Real.sin τ - τ * Real.cos τ) * Real.sin τ -
          Real.cos τ ^ (beta + 2) / ((beta + 1) * (beta + 2))) τ := by
    intro τ hτ
    have hcos_pos : 0 < Real.cos τ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩
    have hd_cos1 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (beta + 1))
        ((beta + 1) * Real.cos τ ^ beta * (-Real.sin τ)) τ := by
      refine ((Real.hasDerivAt_cos τ).rpow_const (p := beta + 1)
        (Or.inl hcos_pos.ne')).congr_deriv ?_
      rw [show beta + 1 - 1 = beta by ring]
      ring
    have hd_cos2 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (beta + 2))
        ((beta + 2) * Real.cos τ ^ (beta + 1) * (-Real.sin τ)) τ := by
      refine ((Real.hasDerivAt_cos τ).rpow_const (p := beta + 2)
        (Or.inl hcos_pos.ne')).congr_deriv ?_
      rw [show beta + 2 - 1 = beta + 1 by ring]
      ring
    have h1 := ((Real.hasDerivAt_sin τ).fun_neg.fun_mul hd_cos1).div_const (beta + 1)
    have h2 := ((hasDerivAt_id' τ).fun_mul hd_cos2).div_const (beta + 2)
    refine (h1.fun_add h2).congr_deriv ?_
    have hc1 : Real.cos τ ^ (beta + 1) = Real.cos τ ^ beta * Real.cos τ :=
      Real.rpow_add_one hcos_pos.ne' beta
    have hc2 : Real.cos τ ^ (beta + 2) = Real.cos τ ^ beta * Real.cos τ * Real.cos τ := by
      rw [show beta + 2 = (beta + 1) + 1 by ring, Real.rpow_add_one hcos_pos.ne', hc1]
    rw [hc1, hc2]
    field_simp [hb1.ne', hb2.ne']
    ring
  have hg1_cont : ContinuousOn
      (fun τ : ℝ ↦ Real.cos τ ^ beta * (Real.sin τ - τ * Real.cos τ) * Real.sin τ)
      (Set.Icc 0 (Real.pi / 2)) :=
    ((Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr hbeta).mul
      (Real.continuous_sin.continuousOn.sub
        (continuousOn_id.mul Real.continuous_cos.continuousOn))).mul
      Real.continuous_sin.continuousOn
  have hg2_cont : ContinuousOn
      (fun τ : ℝ ↦ Real.cos τ ^ (beta + 2) / ((beta + 1) * (beta + 2)))
      (Set.Icc 0 (Real.pi / 2)) :=
    (Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr hb2.le).div_const _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi2_pos.le hH_cont hH_deriv
    ((hg1_cont.sub hg2_cont).intervalIntegrable_of_Icc hpi2_pos.le)
  have hH_ends : H (Real.pi / 2) - H 0 = 0 := by
    simp [H, Real.zero_rpow hb1.ne', Real.zero_rpow hb2.ne']
  rw [hH_ends, intervalIntegral.integral_sub
    (hg1_cont.intervalIntegrable_of_Icc hpi2_pos.le)
    (hg2_cont.intervalIntegrable_of_Icc hpi2_pos.le),
    intervalIntegral.integral_div] at hftc
  exact sub_eq_zero.mp hftc

private lemma integral_cos_rpow_add_two {beta : ℝ} (hbeta : 0 ≤ beta) :
    ∫ τ in (0 : ℝ)..(Real.pi / 2), Real.cos τ ^ (beta + 2) =
      (beta + 1) * Real.Gamma ((beta + 1) / 2) * Real.sqrt Real.pi /
        (4 * Real.Gamma ((beta + 4) / 2)) := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  let ψ : ℝ → ℝ := fun τ ↦ Real.sin τ ^ 2
  let ψ' : ℝ → ℝ := fun τ ↦ 2 * Real.sin τ * Real.cos τ
  have hψ_deriv : ∀ τ, HasDerivAt ψ (ψ' τ) τ := fun τ ↦ by
    refine ((Real.hasDerivAt_sin τ).pow 2).congr_deriv ?_
    dsimp only [ψ']
    ring
  have hbeta_sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2)
    (g := fun t : ℝ ↦ (1 - t) ^ ((beta + 1) / 2) * t ^ ((1 : ℝ) / 2 - 1))
    (by fun_prop : Continuous ψ).continuousOn
    (fun τ _ ↦ hψ_deriv τ)
    (fun τ hτ ↦ by
      rw [min_eq_left hpi2_pos.le, max_eq_right hpi2_pos.le] at hτ
      have hsin : 0 < Real.sin τ :=
        Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, Real.pi_pos])
      have hcos : 0 < Real.cos τ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩
      dsimp only [ψ']
      positivity)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ (Real.pi / 2) = 1 := by simp [ψ]
  rw [hψ0, hψ1] at hbeta_sub
  have hcos_int :
      (∫ x in (0 : ℝ)..(Real.pi / 2),
          ((fun t : ℝ ↦ (1 - t) ^ ((beta + 1) / 2) * t ^ ((1 : ℝ) / 2 - 1)) ∘ ψ) x * ψ' x) =
        2 * ∫ τ in (0 : ℝ)..(Real.pi / 2), Real.cos τ ^ (beta + 2) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hpi2_pos.le,
      intervalIntegral.integral_of_le hpi2_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hsin_pos : 0 < Real.sin τ :=
      Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos τ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1.le, Real.pi_pos], hτ.2⟩
    dsimp only [Function.comp_apply, ψ, ψ']
    have h1m : 1 - Real.sin τ ^ 2 = Real.cos τ ^ 2 := by
      linear_combination -Real.sin_sq_add_cos_sq τ
    have hc_pow : (Real.cos τ ^ 2) ^ ((beta + 1) / 2) = Real.cos τ ^ (beta + 1) := by
      rw [← Real.rpow_natCast (Real.cos τ) 2, ← Real.rpow_mul hcos_nn]
      congr 1; push_cast; ring
    have hs_pow : (Real.sin τ ^ 2) ^ ((1 : ℝ) / 2 - 1) = (Real.sin τ)⁻¹ := by
      rw [← Real.rpow_natCast (Real.sin τ) 2, ← Real.rpow_mul hsin_pos.le,
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 1) = -1 by push_cast; ring, Real.rpow_neg_one]
    have hc_step : Real.cos τ ^ (beta + 2) = Real.cos τ ^ (beta + 1) * Real.cos τ := by
      rw [show beta + 2 = (beta + 1) + 1 by ring]
      exact Real.rpow_add_one' hcos_nn (by linarith)
    rw [h1m, hc_pow, hs_pow, hc_step]
    field_simp [hsin_pos.ne']
  have hB := TauCeti.PDE.integral_rpow_sub_mul_rpow_eq_gamma zero_le_one
    (show 0 < (beta + 1) / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.one_rpow, mul_one,
    show (beta + 1) / 2 + 1 / 2 + 1 = (beta + 4) / 2 by ring,
    Real.Gamma_add_one (by positivity : (beta + 1) / 2 ≠ 0),
    Real.Gamma_one_half_eq] at hB
  have h2eq : 2 * ∫ τ in (0 : ℝ)..(Real.pi / 2), Real.cos τ ^ (beta + 2) =
      (beta + 1) / 2 * Real.Gamma ((beta + 1) / 2) * Real.sqrt Real.pi /
        Real.Gamma ((beta + 4) / 2) := by
    rw [← hcos_int, hbeta_sub, hB]
  have hG4 : Real.Gamma ((beta + 4) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [eq_div_iff (by positivity)]
  have h2eq' := (eq_div_iff hG4).mp h2eq
  linarith

/-- Exact Beta–Gamma moment formula for $\lambda > 0$ and $\beta \ge 0$:
$$\int_0^\lambda z^\beta G_\lambda(z)\,dz =
  \frac{\Gamma((\beta + 1) / 2) \lambda^{\beta + 2}}
    {4 \sqrt{\pi} (\beta + 2) \Gamma((\beta + 4) / 2)}.$$ -/
theorem integral_rpow_mul_latticePhase {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 ≤ beta) :
    ∫ z in (0 : ℝ)..lam, z ^ beta * latticePhase lam z =
      Real.Gamma ((beta + 1) / 2) * lam ^ (beta + 2) /
        (4 * Real.sqrt Real.pi * (beta + 2) * Real.Gamma ((beta + 4) / 2)) := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  let φ : ℝ → ℝ := fun τ ↦ lam * Real.cos τ
  let φ' : ℝ → ℝ := fun τ ↦ -(lam * Real.sin τ)
  have hφ_deriv : ∀ τ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    simpa [φ, φ'] using (Real.hasDerivAt_cos τ).const_mul lam
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := Real.pi / 2) (b := 0) (g := fun z ↦ z ^ beta * latticePhase lam z)
    (by fun_prop : Continuous φ).continuousOn
    (fun τ _ ↦ hφ_deriv τ)
    (fun τ hτ ↦ by
      rw [min_eq_right hpi2_pos.le, max_eq_left hpi2_pos.le] at hτ
      have hsin : 0 < Real.sin τ :=
        Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, Real.pi_pos])
      dsimp only [φ']
      nlinarith)
  have hφ_a : φ (Real.pi / 2) = 0 := by simp [φ]
  have hφ_b : φ 0 = lam := by simp [φ]
  rw [hφ_a, hφ_b] at hsub
  rw [← hsub, intervalIntegral.integral_symm]
  have htrig_eq :
      -∫ x in (0 : ℝ)..(Real.pi / 2),
          ((fun z ↦ z ^ beta * latticePhase lam z) ∘ φ) x * φ' x =
        (lam ^ (beta + 2) / Real.pi) *
          ∫ τ in (0 : ℝ)..(Real.pi / 2),
            Real.cos τ ^ beta * (Real.sin τ - τ * Real.cos τ) * Real.sin τ := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hpi2_pos.le] at hτ
    have hcos_nn : 0 ≤ Real.cos τ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩
    have hsin_nn : 0 ≤ Real.sin τ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 (by linarith [hτ.2, Real.pi_pos])
    have hcos_le1 : Real.cos τ ≤ 1 := Real.cos_le_one τ
    have hz_mem : lam * Real.cos τ ∈ Set.Icc 0 lam :=
      ⟨mul_nonneg hlam.le hcos_nn, mul_le_of_le_one_right hlam.le hcos_le1⟩
    dsimp only [Function.comp_apply, φ, φ']
    rw [latticePhase_of_mem_Icc hlam hz_mem,
      Real.mul_rpow hlam.le hcos_nn,
      show lam ^ 2 - (lam * Real.cos τ) ^ 2 = (lam * Real.sin τ) ^ 2 by
        linear_combination -(lam ^ 2) * Real.sin_sq_add_cos_sq τ,
      Real.sqrt_sq (mul_nonneg hlam.le hsin_nn),
      mul_div_cancel_left₀ _ hlam.ne',
      Real.arccos_cos hτ.1 (by linarith [hτ.2, Real.pi_pos])]
    have hpow : lam ^ (beta + 2) = lam ^ beta * lam * lam := by
      rw [show beta + 2 = (beta + 1) + 1 by ring, Real.rpow_add_one hlam.ne',
        Real.rpow_add_one hlam.ne']
    rw [hpow]
    ring
  rw [htrig_eq, integral_cos_rpow_mul_sin_sub_cos hbeta, integral_cos_rpow_add_two hbeta]
  have hb1 : 0 < beta + 1 := by linarith
  have hb2 : 0 < beta + 2 := by linarith
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG4_ne : Real.Gamma ((beta + 4) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp [hpi_ne, hsqrt_ne, hb1.ne', hb2.ne', hG4_ne]
  rw [hsq_pi]

/-- Unweighted integral identity $\int_0^\lambda G_\lambda(z)\,dz = \lambda^2 / 8$ for
$\lambda \ge 0$. -/
theorem integral_latticePhase {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ z in (0 : ℝ)..lam, latticePhase lam z = lam ^ 2 / 8 := by
  simp_rw [latticePhase_eq_realBesselPhase_div_pi]
  rw [intervalIntegral.integral_div, Real.besselPhase_integral hlam]
  field_simp [Real.pi_pos.ne']

/-- Exact Weyl leading-term representation for $d \ge 2$ and $\lambda \ge 0$:
$$\frac{2}{(d - 2)!} \int_0^\lambda z^{d - 2} G_\lambda(z)\,dz = W_d(\lambda).$$ -/
theorem two_div_factorial_mul_integral_pow_mul_latticePhase {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (2 / (Nat.factorial (d - 2) : ℝ)) *
        (∫ z in (0 : ℝ)..lam, z ^ (d - 2) * latticePhase lam z) =
      unitBallWeylTerm d lam := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [intervalIntegral.integral_same, mul_zero, unitBallWeylTerm_def,
      zero_pow (by omega), mul_zero]
  · set m : ℕ := d - 2
    have hd_eq : d = m + 2 := by omega
    have hint_cast :
        (∫ z in (0 : ℝ)..lam, z ^ m * latticePhase lam z) =
          ∫ z in (0 : ℝ)..lam, z ^ (m : ℝ) * latticePhase lam z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hlam_pos.le] at hz
      rw [Real.rpow_natCast]
    rw [hint_cast, integral_rpow_mul_latticePhase hlam_pos (Nat.cast_nonneg m),
      unitBallWeylTerm_def, unitBallWeylCoeff_def]
    have hpow_lam : lam ^ ((m : ℝ) + 2) = lam ^ d := by
      rw [hd_eq, ← Real.rpow_natCast lam (m + 2)]
      push_cast; rfl
    rw [hpow_lam]
    -- Use Legendre duplication Gamma((m + 1)/2) * Gamma(m/2 + 1) = m! * 2^(1 - (m + 1)) * √π.
    have hdup := Real.Gamma_mul_Gamma_add_half (((m : ℝ) + 1) / 2)
    rw [show 2 * (((m : ℝ) + 1) / 2) = (m : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial m,
      show ((m : ℝ) + 1) / 2 + 1 / 2 = (d : ℝ) / 2 by rw [hd_eq]; push_cast; ring,
      show (1 : ℝ) - ((m : ℝ) + 1) = -((d : ℝ) - 2) by rw [hd_eq]; push_cast; ring] at hdup
    have hG4 : Real.Gamma (((m : ℝ) + 4) / 2) = Real.Gamma ((d : ℝ) / 2 + 1) := by
      congr 1; rw [hd_eq]; push_cast; ring
    have hGd1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
      Real.Gamma_add_one (by positivity)
    have h2pow : (2 : ℝ) ^ (-((d : ℝ) - 2)) * (2 : ℝ) ^ d = 4 := by
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add two_pos]
      norm_num
    have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hm2_eq : (m : ℝ) + 2 = (d : ℝ) := by rw [hd_eq]; push_cast; ring
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hGd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGd1_ne : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
    have hGd_step : Real.Gamma (((d : ℝ) + 2) / 2) =
        ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
      rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    rw [hG4, hm2_eq]
    field_simp [hfac_ne, hsqrt_ne, hd_ne, hGd1_ne, h2d_ne]
    calc 2 * Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) * 2 ^ d
        = (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma ((d : ℝ) / 2)) *
            2 ^ d * (d : ℝ) := by rw [hGd_step]; ring
      _ = ((m.factorial : ℝ) * 2 ^ (-((d : ℝ) - 2)) * Real.sqrt Real.pi) *
            2 ^ d * (d : ℝ) := by rw [hdup]
      _ = (m.factorial : ℝ) *
            (2 ^ (-((d : ℝ) - 2)) * 2 ^ d) * Real.sqrt Real.pi * (d : ℝ) := by ring
      _ = (m.factorial : ℝ) * 4 * Real.sqrt Real.pi * (d : ℝ) := by rw [h2pow]

end LatticePhaseMoments

/-! ### 5. Enclosures for $G_\lambda^{-1}(1 / 4)$ and the Threshold $r_1(\sigma)$ -/

section InverseQuarterBounds

private lemma one_sub_sq_div_two_le_cos_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  let g : ℝ → ℝ := fun x ↦ Real.cos x - (1 - x ^ 2 / 2)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun x _ ↦ (by fun_prop : DifferentiableAt ℝ g x).differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt g (-Real.sin x + x) x := by
      refine ((Real.hasDerivAt_cos x).fun_sub
        (((hasDerivAt_pow 2 x).div_const 2).const_sub 1)).congr_deriv ?_
      ring
    rw [hd.deriv]
    linarith [Real.sin_le hx.le]
  have hge := hg_mono le_rfl hu hu
  simp only [g, Real.cos_zero] at hge
  linarith

/-- Strict quarter-phase upper bound $G_\lambda(\lambda - 1) < 1 / 4$ for all $\lambda \ge 2$. -/
theorem latticePhase_sub_one_lt_quarter {lam : ℝ} (hlam : 2 ≤ lam) :
    latticePhase lam (lam - 1) < 1 / 4 := by
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (2 * t - 1) - (t - 1) * Real.arccos (1 - 1 / t)
  have hφ_eq : ∀ t : ℝ, 2 ≤ t → latticePhase t (t - 1) = φ t / Real.pi := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    rw [latticePhase_of_mem_Icc ht_pos ⟨by linarith, by linarith⟩]
    congr 1
    rw [show t ^ 2 - (t - 1) ^ 2 = 2 * t - 1 by ring,
      show (t - 1) / t = 1 - 1 / t by field_simp [ht_pos.ne']]
  have hφ_deriv : ∀ t : ℝ, 1 < t →
      HasDerivAt φ (Real.sqrt (2 * t - 1) / t - Real.arccos (1 - 1 / t)) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have hs_pos : 0 < 2 * t - 1 := by linarith
    have hp_pos : 0 < Real.sqrt (2 * t - 1) := Real.sqrt_pos.mpr hs_pos
    have harg_lt : 1 - 1 / t < 1 := sub_lt_self 1 (div_pos one_pos ht_pos)
    have harg_gt : -1 < 1 - 1 / t := by
      have hdiv_lt : 1 / t < 1 := (div_lt_one ht_pos).mpr ht
      linarith
    have h1m : Real.sqrt (1 - (1 - 1 / t) ^ 2) = Real.sqrt (2 * t - 1) / t := by
      rw [show 1 - (1 - 1 / t) ^ 2 = (2 * t - 1) / t ^ 2 by field_simp [ht_pos.ne']; ring,
        Real.sqrt_div hs_pos.le, Real.sqrt_sq ht_pos.le]
    have hrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x - 1))
        (1 / Real.sqrt (2 * t - 1)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
        simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
      refine ((Real.hasDerivAt_sqrt hs_pos.ne').comp t hlin).congr_deriv ?_
      field_simp [hp_pos.ne']
    have harg_d : HasDerivAt (fun x : ℝ ↦ 1 - 1 / x) (1 / t ^ 2) t := by
      have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / t ^ 2)) t := by
        refine (((hasDerivAt_id' t).inv ht_pos.ne').congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ one_div x)).congr_deriv ?_
        ring
      exact (hinv.const_sub 1).congr_deriv (by ring)
    have harc_d : HasDerivAt (fun x : ℝ ↦ Real.arccos (1 - 1 / x))
        (-(1 / (t * Real.sqrt (2 * t - 1)))) t := by
      refine ((Real.hasDerivAt_arccos harg_gt.ne' harg_lt.ne).comp t harg_d).congr_deriv ?_
      rw [h1m]
      field_simp [ht_pos.ne', hp_pos.ne']
    have hprod_d : HasDerivAt (fun x : ℝ ↦ (x - 1) * Real.arccos (1 - 1 / x))
        (Real.arccos (1 - 1 / t) - (t - 1) / (t * Real.sqrt (2 * t - 1))) t := by
      refine (((hasDerivAt_id' t).sub_const 1).fun_mul harc_d).congr_deriv ?_
      ring
    refine (hrt.fun_sub hprod_d).congr_deriv ?_
    have hsq : Real.sqrt (2 * t - 1) ^ 2 = 2 * t - 1 := Real.sq_sqrt hs_pos.le
    field_simp [ht_pos.ne', hp_pos.ne']
    linear_combination -hsq
  have hφ_anti : AntitoneOn φ (Set.Ici 2) := by
    have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Ici 2)) := fun t ht ↦
      (hφ_deriv t (by linarith [Set.mem_Ici.mp (interior_subset ht)])).differentiableAt
        |>.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (fun t ht ↦ (hφ_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      hφ_diff fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht2 : 2 < t := ht
    have ht1 : 1 < t := by linarith
    have ht_pos : 0 < t := by linarith
    rw [(hφ_deriv t ht1).deriv]
    set u : ℝ := Real.sqrt (2 * t - 1) / t
    have hu_nn : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) ht_pos.le
    have hu_lt1 : u < 1 := by
      rw [div_lt_one ht_pos]
      calc Real.sqrt (2 * t - 1) < Real.sqrt (t ^ 2) :=
            Real.sqrt_lt_sqrt (by linarith) (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)])
        _ = t := Real.sqrt_sq ht_pos.le
    have hu_sq : u ^ 2 = (2 * t - 1) / t ^ 2 := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt (by linarith)]
    have hcos_gt : 1 - 1 / t < Real.cos u := by
      have hle := one_sub_sq_div_two_le_cos_nonneg hu_nn
      have hgt : 1 - 1 / t < 1 - u ^ 2 / 2 := by
        rw [hu_sq]
        have hpos : 0 < 1 / (2 * t ^ 2) := by positivity
        have hid : 1 - (2 * t - 1) / t ^ 2 / 2 = 1 - 1 / t + 1 / (2 * t ^ 2) := by
          field_simp [ht_pos.ne']; ring
        linarith
      exact hgt.trans_le hle
    have harc_gt : u < Real.arccos (1 - 1 / t) := by
      have harg_mem : 1 - 1 / t ∈ Set.Icc (-1) 1 :=
        ⟨by linarith [(div_lt_one ht_pos).mpr ht1], sub_le_self 1 (by positivity)⟩
      have hu_Icc : u ∈ Set.Icc 0 Real.pi := ⟨hu_nn, by linarith [Real.pi_gt_three]⟩
      have harc_Icc : Real.arccos (1 - 1 / t) ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      by_contra! hle
      have hcos_le := Real.strictAntiOn_cos.antitoneOn harc_Icc hu_Icc hle
      rw [Real.cos_arccos harg_mem.1 harg_mem.2] at hcos_le
      linarith
    linarith
  have hle2 : φ lam ≤ φ 2 := hφ_anti (le_rfl : (2 : ℝ) ≤ 2) hlam hlam
  have hφ2 : φ 2 < Real.pi / 4 := by
    have harc_half : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hval : φ 2 = Real.sqrt 3 - Real.pi / 3 := by
      dsimp only [φ]
      rw [show (2 : ℝ) * 2 - 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, one_mul,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, harc_half]
    rw [hval]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt_sq : (12 * Real.sqrt 3) ^ 2 < (7 * Real.pi) ^ 2 := by nlinarith
    have hlt_lin : 12 * Real.sqrt 3 < 7 * Real.pi := by nlinarith
    linarith
  rw [hφ_eq lam hlam, div_lt_iff₀ Real.pi_pos]
  linarith

/-- Strict upper enclosure $G_\lambda^{-1}(1 / 4) < \lambda - 1$ for all $\lambda \ge 2$. -/
theorem latticePhaseInv_quarter_lt_sub_one {lam : ℝ} (hlam : 2 ≤ lam) :
    latticePhaseInv lam (1 / 4) < lam - 1 := by
  have hlam_pos : 0 < lam := by linarith
  have hq_mem : (1 / 4 : ℝ) ∈ Set.Icc 0 (lam / Real.pi) := by
    refine ⟨by norm_num, ?_⟩
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hz_mem : lam - 1 ∈ Set.Icc 0 lam := ⟨by linarith, by linarith⟩
  by_contra! hge
  have hle := (le_latticePhaseInv_iff hlam_pos hq_mem hz_mem).mp hge
  exact (latticePhase_sub_one_lt_quarter hlam).not_ge hle

/-- Threshold function $r_1(\sigma) = \pi / (4 (\sin \sigma - \sigma \cos \sigma))$ governing the
cosine lower enclosure for $G_\lambda^{-1}(1 / 4)$. -/
def r1Threshold (sigma : ℝ) : ℝ :=
  Real.pi / (4 * (Real.sin sigma - sigma * Real.cos sigma))

/-- Unfolding formula for `r1Threshold`. -/
theorem r1Threshold_def (sigma : ℝ) :
    r1Threshold sigma = Real.pi / (4 * (Real.sin sigma - sigma * Real.cos sigma)) :=
  rfl

private lemma sin_sub_mul_cos_pos_and_le_one {sigma : ℝ}
    (hsigma : sigma ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < Real.sin sigma - sigma * Real.cos sigma ∧
      Real.sin sigma - sigma * Real.cos sigma ≤ 1 := by
  let q : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (t * Real.sin t) t := fun t ↦ by
    refine ((Real.hasDerivAt_sin t).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv ?_
    ring
  have hq_strict : StrictMonoOn q (Set.Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (by fun_prop : Continuous q).continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hq_deriv t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hs_mem : sigma ∈ Set.Icc 0 (Real.pi / 2) := ⟨hsigma.1.le, hsigma.2⟩
  have hp_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have hpos : 0 < q sigma := by
    have h := hq_strict h0_mem hs_mem hsigma.1
    simpa [q] using h
  have hle1 : q sigma ≤ 1 := by
    have h := hq_strict.monotoneOn hs_mem hp_mem hsigma.2
    simpa [q] using h
  exact ⟨hpos, hle1⟩

/-- Lower bound $\pi / 4 \le r_1(\sigma)$ for $\sigma \in (0, \pi / 2]$. -/
theorem pi_div_four_le_r1Threshold {sigma : ℝ} (hsigma : sigma ∈ Set.Ioc 0 (Real.pi / 2)) :
    Real.pi / 4 ≤ r1Threshold sigma := by
  obtain ⟨hq_pos, hq_le1⟩ := sin_sub_mul_cos_pos_and_le_one hsigma
  rw [r1Threshold_def]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

/-- Strict positivity $0 < r_1(\sigma)$ for $\sigma \in (0, \pi / 2]$. -/
theorem r1Threshold_pos {sigma : ℝ} (hsigma : sigma ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < r1Threshold sigma :=
  lt_of_lt_of_le (by positivity) (pi_div_four_le_r1Threshold hsigma)

/-- Cosine lower enclosure $\lambda \cos \sigma \le G_\lambda^{-1}(1 / 4)$ for every
$\sigma \in (0, \pi / 2]$ and $\lambda \ge r_1(\sigma)$. -/
theorem mul_cos_le_latticePhaseInv_quarter {sigma lam : ℝ}
    (hsigma : sigma ∈ Set.Ioc 0 (Real.pi / 2)) (hlam : r1Threshold sigma ≤ lam) :
    lam * Real.cos sigma ≤ latticePhaseInv lam (1 / 4) := by
  obtain ⟨hq_pos, _⟩ := sin_sub_mul_cos_pos_and_le_one hsigma
  have hpi4_le : Real.pi / 4 ≤ lam := (pi_div_four_le_r1Threshold hsigma).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hpi4_le
  have hq_mem : (1 / 4 : ℝ) ∈ Set.Icc 0 (lam / Real.pi) := by
    refine ⟨by norm_num, ?_⟩
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  have hcos_nn : 0 ≤ Real.cos sigma :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hsigma.1, Real.pi_pos], hsigma.2⟩
  have hsin_nn : 0 ≤ Real.sin sigma :=
    Real.sin_nonneg_of_nonneg_of_le_pi hsigma.1.le (by linarith [hsigma.2, Real.pi_pos])
  have hz_mem : lam * Real.cos sigma ∈ Set.Icc 0 lam :=
    ⟨mul_nonneg hlam_pos.le hcos_nn, mul_le_of_le_one_right hlam_pos.le (Real.cos_le_one sigma)⟩
  rw [le_latticePhaseInv_iff hlam_pos hq_mem hz_mem, latticePhase_of_mem_Icc hlam_pos hz_mem]
  rw [show lam ^ 2 - (lam * Real.cos sigma) ^ 2 = (lam * Real.sin sigma) ^ 2 by
      linear_combination -(lam ^ 2) * Real.sin_sq_add_cos_sq sigma,
    Real.sqrt_sq (mul_nonneg hlam_pos.le hsin_nn),
    mul_div_cancel_left₀ _ hlam_pos.ne',
    Real.arccos_cos hsigma.1.le (by linarith [hsigma.2, Real.pi_pos])]
  rw [r1Threshold_def, div_le_iff₀ (by positivity)] at hlam
  rw [le_div_iff₀ Real.pi_pos]
  linarith

end InverseQuarterBounds

end Papers.arxiv_2203_07696

end
