module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v1), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_06444.GasLipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gas Pipe Big-$M$ Bounds, Subsonic Pipe Witnesses, and Asymmetric Flow Counterexample

This module formalizes under standard Lean axioms the gas-pipe Big-$M$ master MILP constants from
Section 5.3 of `arXiv:2208.06444v1`, proves validity of the paper's Big-$M$ constant under
symmetric or one-sided mass-flow bounds and unconditional validity of the sharp variant across
arbitrary bidirectional flow bounds, establishes concrete subsonic bidirectional pipe witnesses on
`examplePhysicalPipe`, and provides a compiling counterexample in the asymmetric bidirectional
flow regime $0 < \overline{q} < |\underline{q}|$.

## Main declarations

- `Papers.arxiv_2208_06444.gasPipeBigM`,
  `Papers.arxiv_2208_06444.gasPipeBigM_coord_and_lower_bounds`,
  `Papers.arxiv_2208_06444.gasPipeBigM_valid_bounds`:
  Section 5.3 gas-pipe Big-$M$ constant, unconditional coordinate and lower-RHS bounds, and full
  inactive-box validity when $|\underline{q}| \le \overline{q}$ or $\overline{q} \le 0$.
- `Papers.arxiv_2208_06444.gasPipeBigMSharp`,
  `Papers.arxiv_2208_06444.gasPipeBigM_le_gasPipeBigMSharp`,
  `Papers.arxiv_2208_06444.gasPipeBigMSharp_eq_gasPipeBigM`,
  `Papers.arxiv_2208_06444.gasPipeBigMSharp_valid_bounds`:
  unconditionally valid sharp gas-pipe Big-$M$ constant across all mass-flow intervals.
- `Papers.arxiv_2208_06444.exampleBidirectionalPipeBounds`,
  `Papers.arxiv_2208_06444.hasSubsonicOutlet_examplePhysicalPipe_Icc`,
  `Papers.arxiv_2208_06444.satisfiesGasPipeBounds_exampleBidirectionalPipeBounds`,
  `Papers.arxiv_2208_06444.pipeOutletPressure_five_oneEighth_mem_Icc`:
  concrete bidirectional subsonic pipe witness on `examplePhysicalPipe`.
- `Papers.arxiv_2208_06444.asymmetricFlowPipe`,
  `Papers.arxiv_2208_06444.asymmetricFlowPipeBounds`,
  `Papers.arxiv_2208_06444.erratum4_counterexample_gasPipeBigM`:
  concrete counterexample in the asymmetric bidirectional regime $0 < \overline{q} <
  |\underline{q}|$.

## Source correspondence

- `case-study-gas.tex` (Section 5.3, lines 492–496):
  gas-pipe Big-$M$ formula for the master MILP constraints.

## Formalization Notes

- In `case-study-gas.tex` (Section 5.3, lines 492–496,
  `arXiv:2208.06444v1`), the fourth term $\overline{p}_v - \frac{\max\{\overline{q},
  |\underline{q}|\}}{A} \sqrt{R_{\mathrm{s}} T}$ of the pipe Big-$M$ formula (`gasPipeBigM`) is
  valid whenever $|\underline{q}| \le \overline{q}$ or $\overline{q} \le 0$
  (`gasPipeBigM_valid_bounds`), but can underestimate $p_v - p_v(m_p, m_q / A)$ and cut off exact
  pipe-feasible solutions on inactive sub-boxes in the asymmetric bidirectional regime
  $0 < \overline{q} < |\underline{q}|$ (`erratum4_counterexample_gasPipeBigM`). Replacing
  $\max\{\overline{q}, |\underline{q}|\}$ by `if 0 < B.qUb then B.qUb else |B.qLb|`
  (`gasPipeBigMSharp`) restores unconditional Big-$M$ validity (`gasPipeBigMSharp_valid_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

section PipeBigM

variable {P : PipeParams} {B : PipeVarBounds}
  {puMinus puPlus qMinus qPlus : ℝ}

/-- Gas-pipe Big-$M$ constant
$M := \max\{\overline{p}_u - \underline{p}_u,\ \overline{q} - \underline{q},\
1 / |\alpha| - \underline{p}_v,\ \overline{p}_v - \frac{\max\{\overline{q}, |\underline{q}|\}}{A}
\sqrt{R_{\mathrm{s}} T}\}$ for the Big-$M$ master MILP constraints of a pipe. -/
noncomputable def gasPipeBigM (P : PipeParams) (B : PipeVarBounds) : ℝ :=
  max (max (B.puUb - B.puLb) (B.qUb - B.qLb))
    (max (1 / |P.agaAlpha| - B.pvLb)
      (B.pvUb - max B.qUb |B.qLb| / P.crossArea * Real.sqrt P.rsT))

theorem gasPipeBigM_def (P : PipeParams) (B : PipeVarBounds) :
    gasPipeBigM P B =
      max (max (B.puUb - B.puLb) (B.qUb - B.qLb))
        (max (1 / |P.agaAlpha| - B.pvLb)
          (B.pvUb - max B.qUb |B.qLb| / P.crossArea * Real.sqrt P.rsT)) := rfl

theorem gasPipeBigM_nonneg (hB : SatisfiesGasPipeBounds P B) :
    0 ≤ gasPipeBigM P B :=
  (sub_nonneg.mpr hB.puLb_le_puUb).trans
    ((le_max_left _ _).trans (le_max_left _ _))

private theorem div_crossArea_mem_fluxIcc (hP : IsPhysicalPipe P)
    {q : ℝ} (hq : q ∈ Set.Icc B.qLb B.qUb) :
    q / P.crossArea ∈ Set.Icc (B.fluxLb P) (B.fluxUb P) :=
  ⟨div_le_div_of_nonneg_right hq.1 hP.crossArea_pos.le,
    div_le_div_of_nonneg_right hq.2 hP.crossArea_pos.le⟩

/-- Unconditional coordinate and lower-RHS Big-$M$ bounds for `gasPipeBigM` on any sub-box and
bounded candidate state $(p_u, q, p_v) \in [\underline{p}_u, \overline{p}_u] \times
[\underline{q}, \overline{q}] \times [\underline{p}_v, \overline{p}_v]$. -/
theorem gasPipeBigM_coord_and_lower_bounds (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubQ : Set.Icc qMinus qPlus ⊆ Set.Icc B.qLb B.qUb)
    {m_p m_q p_u q p_v : ℝ}
    (hm_p : m_p ∈ Set.Icc puMinus puPlus) (hm_q : m_q ∈ Set.Icc qMinus qPlus)
    (hpu_mem : p_u ∈ Set.Icc B.puLb B.puUb) (hq_mem : q ∈ Set.Icc B.qLb B.qUb)
    (hpv_mem : p_v ∈ Set.Icc B.pvLb B.pvUb) :
    puMinus - gasPipeBigM P B ≤ p_u ∧ p_u ≤ puPlus + gasPipeBigM P B ∧
      qMinus - gasPipeBigM P B ≤ q ∧ q ≤ qPlus + gasPipeBigM P B ∧
      pipeOutletPressure P m_p (m_q / P.crossArea) - p_v < gasPipeBigM P B := by
  have hm_flux_B := div_crossArea_mem_fluxIcc hP (hSubQ hm_q)
  have hpuMinus_B := hSubPu ⟨le_rfl, hm_p.1.trans hm_p.2⟩
  have hpuPlus_B := hSubPu ⟨hm_p.1.trans hm_p.2, le_rfl⟩
  have hqMinus_B := hSubQ ⟨le_rfl, hm_q.1.trans hm_q.2⟩
  have hqPlus_B := hSubQ ⟨hm_q.1.trans hm_q.2, le_rfl⟩
  have hM_pu : B.puUb - B.puLb ≤ gasPipeBigM P B :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hM_q : B.qUb - B.qLb ≤ gasPipeBigM P B :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hM_ub : 1 / |P.agaAlpha| - B.pvLb ≤ gasPipeBigM P B :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hOutUb := (hB.outlet_mem_subsonicInterval hP (hSubPu hm_p) hm_flux_B).2
  refine ⟨by linarith [hpuMinus_B.2, hpu_mem.1], by linarith [hpuPlus_B.1, hpu_mem.2],
    by linarith [hqMinus_B.2, hq_mem.1], by linarith [hqPlus_B.1, hq_mem.2], ?_⟩
  linarith [hpv_mem.1]

/-- Complete inactive-box Big-$M$ validity for `gasPipeBigM` under standard symmetric or one-sided
pipe flow bounds ($|\underline{q}| \le \overline{q}$ or $\overline{q} \le 0$): bounds all
coordinate differences and both signs of $p_v - p_v(m_p, m_q / A)$ in the Big-$M$ master MILP
constraints. -/
theorem gasPipeBigM_valid_bounds (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B)
    (hFlowSym : |B.qLb| ≤ B.qUb ∨ B.qUb ≤ 0)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubQ : Set.Icc qMinus qPlus ⊆ Set.Icc B.qLb B.qUb)
    {m_p m_q p_u q p_v : ℝ}
    (hm_p : m_p ∈ Set.Icc puMinus puPlus) (hm_q : m_q ∈ Set.Icc qMinus qPlus)
    (hpu_mem : p_u ∈ Set.Icc B.puLb B.puUb) (hq_mem : q ∈ Set.Icc B.qLb B.qUb)
    (hpv_mem : p_v ∈ Set.Icc B.pvLb B.pvUb) :
    puMinus - gasPipeBigM P B ≤ p_u ∧ p_u ≤ puPlus + gasPipeBigM P B ∧
      qMinus - gasPipeBigM P B ≤ q ∧ q ≤ qPlus + gasPipeBigM P B ∧
      pipeOutletPressure P m_p (m_q / P.crossArea) - p_v < gasPipeBigM P B ∧
      p_v - pipeOutletPressure P m_p (m_q / P.crossArea) < gasPipeBigM P B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gasPipeBigM_coord_and_lower_bounds hP hB hSubPu hSubQ hm_p hm_q
    hpu_mem hq_mem hpv_mem
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have hm_pu_B := hSubPu hm_p
  have hm_flux_B := div_crossArea_mem_fluxIcc hP (hSubQ hm_q)
  have hM_lb : B.pvUb - max B.qUb |B.qLb| / P.crossArea * Real.sqrt P.rsT ≤ gasPipeBigM P B :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hOutletGt : max B.qUb |B.qLb| / P.crossArea * Real.sqrt P.rsT <
      pipeOutletPressure P m_p (m_q / P.crossArea) := by
    rcases hFlowSym with hSym | hNonpos
    · have hMaxEq : max B.qUb |B.qLb| = B.qUb := max_eq_left hSym
      have hqUb_nonneg : 0 ≤ B.qUb := (abs_nonneg B.qLb).trans hSym
      have hFluxUb_nonneg : 0 ≤ B.fluxUb P := div_nonneg hqUb_nonneg hP.crossArea_pos.le
      have hCorner := (hB.outlet_mem_subsonicInterval hP ⟨le_rfl, hB.puLb_le_puUb⟩
        ⟨hB.fluxLb_le_fluxUb hP, le_rfl⟩).1
      rw [abs_of_nonneg hFluxUb_nonneg] at hCorner
      obtain ⟨hLo, _⟩ := pipeOutletPressure_mem_Icc_of_mem_subbox hP hB hB.puLb_le_puUb
        (hB.fluxLb_le_fluxUb hP) Set.Subset.rfl Set.Subset.rfl ⟨hm_pu_B, hm_flux_B⟩
      rw [hMaxEq, ← PipeVarBounds.fluxUb_def]
      exact hCorner.trans_le hLo
    · have hMaxEq : max B.qUb |B.qLb| = |B.qLb| :=
        max_eq_right (hNonpos.trans (abs_nonneg B.qLb))
      have hm_flux_nonpos : m_q / P.crossArea ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg ((hSubQ hm_q).2.trans hNonpos) hP.crossArea_pos.le
      have hpu_le_out : m_p ≤ pipeOutletPressure P m_p (m_q / P.crossArea) := by
        have hOut := hB.hasSubsonicOutlet hm_pu_B hm_flux_B
        rcases eq_or_lt_of_le hm_flux_nonpos with hZero | hNeg
        · have hOut0 : m_p ∈ subsonicInterval P 0 := hZero ▸ hOut.1
          rw [pipeOutletPressure_def, hZero, pipePressure_zero_flux hP P.length hOut0]
        · exact (pu_lt_pipePressure_of_flux_neg hP hP.length_pos hNeg hOut).le
      have hInletLb := (hB.pu_mem_subsonicInterval ⟨le_rfl, hB.puLb_le_puUb⟩
        ⟨le_rfl, hB.fluxLb_le_fluxUb hP⟩).1
      have hAbsFluxLb : |B.fluxLb P| = |B.qLb| / P.crossArea := by
        rw [PipeVarBounds.fluxLb_def, abs_div, abs_of_pos hP.crossArea_pos]
      rw [hMaxEq, ← hAbsFluxLb]
      exact (hInletLb.trans_le hm_pu_B.1).trans_le hpu_le_out
  linarith [hpv_mem.2]

/-- Unconditional gas-pipe Big-$M$ constant valid for arbitrary (including asymmetric) pipe flow
bounds $[\underline{q}, \overline{q}]$, coinciding with `gasPipeBigM P B` whenever
$|\underline{q}| \le \overline{q}$ or $\overline{q} \le 0$. -/
noncomputable def gasPipeBigMSharp (P : PipeParams) (B : PipeVarBounds) : ℝ :=
  max (max (B.puUb - B.puLb) (B.qUb - B.qLb))
    (max (1 / |P.agaAlpha| - B.pvLb)
      (B.pvUb - (if 0 < B.qUb then B.qUb else |B.qLb|) / P.crossArea * Real.sqrt P.rsT))

theorem gasPipeBigMSharp_def (P : PipeParams) (B : PipeVarBounds) :
    gasPipeBigMSharp P B =
      max (max (B.puUb - B.puLb) (B.qUb - B.qLb))
        (max (1 / |P.agaAlpha| - B.pvLb)
          (B.pvUb - (if 0 < B.qUb then B.qUb else |B.qLb|) / P.crossArea * Real.sqrt P.rsT)) :=
  rfl

theorem gasPipeBigM_le_gasPipeBigMSharp (hP : IsPhysicalPipe P) (B : PipeVarBounds) :
    gasPipeBigM P B ≤ gasPipeBigMSharp P B := by
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  have hLe : (if 0 < B.qUb then B.qUb else |B.qLb|) ≤ max B.qUb |B.qLb| := by
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hMul : (if 0 < B.qUb then B.qUb else |B.qLb|) / P.crossArea * Real.sqrt P.rsT ≤
      max B.qUb |B.qLb| / P.crossArea * Real.sqrt P.rsT :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLe hP.crossArea_pos.le)
      (Real.sqrt_nonneg _)
  linarith

theorem gasPipeBigMSharp_eq_gasPipeBigM (P : PipeParams) (B : PipeVarBounds)
    (hFlowSym : |B.qLb| ≤ B.qUb ∨ B.qUb ≤ 0) :
    gasPipeBigMSharp P B = gasPipeBigM P B := by
  have hIfEq : (if 0 < B.qUb then B.qUb else |B.qLb|) = max B.qUb |B.qLb| := by
    rcases hFlowSym with hSym | hNonpos
    · by_cases hPos : 0 < B.qUb
      · rw [ite_eq_left hPos, max_eq_left hSym]
      · have hZero : B.qUb = 0 := le_antisymm (not_lt.mp hPos) ((abs_nonneg _).trans hSym)
        have hAbsZero : |B.qLb| = 0 := le_antisymm (hSym.trans_eq hZero) (abs_nonneg _)
        rw [ite_eq_right hPos, hZero, hAbsZero, max_self]
    · rw [ite_eq_right (not_lt.mpr hNonpos), max_eq_right (hNonpos.trans (abs_nonneg _))]
  rw [gasPipeBigMSharp_def, gasPipeBigM_def, hIfEq]

/-- Unconditional inactive-box Big-$M$ validity for `gasPipeBigMSharp` across all pipe bounds
$[\underline{q}, \overline{q}]$. -/
theorem gasPipeBigMSharp_valid_bounds (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubQ : Set.Icc qMinus qPlus ⊆ Set.Icc B.qLb B.qUb)
    {m_p m_q p_u q p_v : ℝ}
    (hm_p : m_p ∈ Set.Icc puMinus puPlus) (hm_q : m_q ∈ Set.Icc qMinus qPlus)
    (hpu_mem : p_u ∈ Set.Icc B.puLb B.puUb) (hq_mem : q ∈ Set.Icc B.qLb B.qUb)
    (hpv_mem : p_v ∈ Set.Icc B.pvLb B.pvUb) :
    puMinus - gasPipeBigMSharp P B ≤ p_u ∧ p_u ≤ puPlus + gasPipeBigMSharp P B ∧
      qMinus - gasPipeBigMSharp P B ≤ q ∧ q ≤ qPlus + gasPipeBigMSharp P B ∧
      pipeOutletPressure P m_p (m_q / P.crossArea) - p_v < gasPipeBigMSharp P B ∧
      p_v - pipeOutletPressure P m_p (m_q / P.crossArea) < gasPipeBigMSharp P B := by
  have hLeM := gasPipeBigM_le_gasPipeBigMSharp hP B
  obtain ⟨h1, h2, h3, h4, h5⟩ := gasPipeBigM_coord_and_lower_bounds hP hB hSubPu hSubQ hm_p hm_q
    hpu_mem hq_mem hpv_mem
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hm_pu_B := hSubPu hm_p
  have hm_flux_B := div_crossArea_mem_fluxIcc hP (hSubQ hm_q)
  have hM_lb : B.pvUb - (if 0 < B.qUb then B.qUb else |B.qLb|) / P.crossArea * Real.sqrt P.rsT ≤
      gasPipeBigMSharp P B := (le_max_right _ _).trans (le_max_right _ _)
  have hOutletGt : (if 0 < B.qUb then B.qUb else |B.qLb|) / P.crossArea * Real.sqrt P.rsT <
      pipeOutletPressure P m_p (m_q / P.crossArea) := by
    by_cases hPos : 0 < B.qUb
    · rw [ite_eq_left hPos]
      have hFluxUb_pos : 0 < B.fluxUb P := div_pos hPos hP.crossArea_pos
      have hCorner := (hB.outlet_mem_subsonicInterval hP ⟨le_rfl, hB.puLb_le_puUb⟩
        ⟨hB.fluxLb_le_fluxUb hP, le_rfl⟩).1
      rw [abs_of_pos hFluxUb_pos] at hCorner
      obtain ⟨hLo, _⟩ := pipeOutletPressure_mem_Icc_of_mem_subbox hP hB hB.puLb_le_puUb
        (hB.fluxLb_le_fluxUb hP) Set.Subset.rfl Set.Subset.rfl ⟨hm_pu_B, hm_flux_B⟩
      rw [← PipeVarBounds.fluxUb_def]
      exact hCorner.trans_le hLo
    · rw [ite_eq_right hPos]
      have hNonpos : B.qUb ≤ 0 := not_lt.mp hPos
      have hm_flux_nonpos : m_q / P.crossArea ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg ((hSubQ hm_q).2.trans hNonpos) hP.crossArea_pos.le
      have hpu_le_out : m_p ≤ pipeOutletPressure P m_p (m_q / P.crossArea) := by
        have hOut := hB.hasSubsonicOutlet hm_pu_B hm_flux_B
        rcases eq_or_lt_of_le hm_flux_nonpos with hZero | hNeg
        · have hOut0 : m_p ∈ subsonicInterval P 0 := hZero ▸ hOut.1
          rw [pipeOutletPressure_def, hZero, pipePressure_zero_flux hP P.length hOut0]
        · exact (pu_lt_pipePressure_of_flux_neg hP hP.length_pos hNeg hOut).le
      have hInletLb := (hB.pu_mem_subsonicInterval ⟨le_rfl, hB.puLb_le_puUb⟩
        ⟨le_rfl, hB.fluxLb_le_fluxUb hP⟩).1
      have hAbsFluxLb : |B.fluxLb P| = |B.qLb| / P.crossArea := by
        rw [PipeVarBounds.fluxLb_def, abs_div, abs_of_pos hP.crossArea_pos]
      rw [← hAbsFluxLb]
      exact (hInletLb.trans_le hm_pu_B.1).trans_le hpu_le_out
  linarith [hpv_mem.2]

end PipeBigM

/-! ### Concrete bidirectional subsonic pipe witness on `examplePhysicalPipe` -/

/-- Bidirectional variable bounds on `examplePhysicalPipe`: $p_u \in [4, 6]$,
$q \in [-A / 4, A / 4]$ ($\chi \in [-1 / 4, 1 / 4]$), and $p_v \in [3, 7]$. -/
noncomputable def exampleBidirectionalPipeBounds : PipeVarBounds where
  puLb := 4
  puUb := 6
  qLb := -examplePhysicalPipe.crossArea / 4
  qUb := examplePhysicalPipe.crossArea / 4
  pvLb := 3
  pvUb := 7

theorem one_div_abs_agaAlpha_examplePhysicalPipe :
    1 / |examplePhysicalPipe.agaAlpha| = 10 := by
  have hα : examplePhysicalPipe.agaAlpha = -1 / 10 := rfl
  rw [hα]; norm_num

private theorem examplePhysicalPipe_subsonic_core
    {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc (4 : ℝ) 6) (hχ : χ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    HasSubsonicOutlet examplePhysicalPipe examplePhysicalPipe.length p_u χ ∧
      pipeOutletPressure examplePhysicalPipe p_u χ ∈ Set.Icc (3 : ℝ) 7 ∧
      Set.Icc (3 : ℝ) 7 ⊆ subsonicInterval examplePhysicalPipe χ ∧
      MonotoneOn (fun q ↦ pipeAuxF examplePhysicalPipe χ q - q) (Set.Icc 3 7) := by
  let P := examplePhysicalPipe
  have hP : IsPhysicalPipe P := isPhysicalPipe_examplePhysicalPipe
  have hrsT : P.rsT = 2 := by change (1 : ℝ) * 2 = 2; norm_num
  have hα : P.agaAlpha = -1 / 10 := rfl
  have hsf : P.scaledFriction = 1 := by change (1 : ℝ) / 1 = 1; norm_num
  have hLen : P.length = 1 := rfl
  have hSqrt : Real.sqrt P.rsT < 2 := by
    rw [hrsT]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hAbsχ : |χ| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hχ.1], hχ.2⟩
  have hLbSub : |χ| * Real.sqrt P.rsT < 3 := by
    have h1 : |χ| * Real.sqrt P.rsT ≤ (1 / 4) * 2 :=
      mul_le_mul hAbsχ hSqrt.le (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hUbAlpha : 1 / |P.agaAlpha| = 10 := one_div_abs_agaAlpha_examplePhysicalPipe
  have hSubIcc : Set.Icc (3 : ℝ) 7 ⊆ subsonicInterval P χ := fun q hq ↦
    ⟨lt_of_lt_of_le hLbSub hq.1, by rw [hUbAlpha]; linarith [hq.2]⟩
  have hpu_in_37 : p_u ∈ Set.Icc (3 : ℝ) 7 := ⟨by linarith [hpu.1], by linarith [hpu.2]⟩
  have hpu_sub : p_u ∈ subsonicInterval P χ := hSubIcc hpu_in_37
  have hDerivGe1 : ∀ q ∈ Set.Icc (3 : ℝ) 7, 1 ≤ pipeAuxFDeriv P χ q := by
    intro q hq
    rw [pipeAuxFDeriv_def]
    have hDenPos : 0 < q * (1 + P.agaAlpha * q) := by rw [hα]; nlinarith [hq.1, hq.2]
    rw [le_div_iff₀ hDenPos, hrsT, hα]
    have hχ2 : χ ^ 2 ≤ 1 / 16 := by nlinarith [hχ.1, hχ.2]
    nlinarith [hq.1, hq.2, hχ2]
  have hMonoDiff : MonotoneOn (fun q ↦ pipeAuxF P χ q - q) (Set.Icc 3 7) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 3 7) ?_ ?_ ?_
    · intro q hq
      exact ((hasDerivAt_pipeAuxF hP (hSubIcc hq)).sub
        (hasDerivAt_id q)).continuousAt.continuousWithinAt
    · intro q hq; rw [interior_Icc] at hq
      exact ((hasDerivAt_pipeAuxF hP (hSubIcc ⟨hq.1.le, hq.2.le⟩)).sub
        (hasDerivAt_id q)).differentiableAt.differentiableWithinAt
    · intro q hq; rw [interior_Icc] at hq
      have hqIcc : q ∈ Set.Icc (3 : ℝ) 7 := ⟨hq.1.le, hq.2.le⟩
      have hd : HasDerivAt (fun r ↦ pipeAuxF P χ r - r) (pipeAuxFDeriv P χ q - 1) q :=
        (hasDerivAt_pipeAuxF hP (hSubIcc hqIcc)).sub (hasDerivAt_id q)
      rw [hd.deriv]; linarith [hDerivGe1 q hqIcc]
  have hF3 : pipeAuxF P χ 3 - 3 ≤ pipeAuxF P χ p_u - p_u :=
    hMonoDiff ⟨le_rfl, by norm_num⟩ hpu_in_37 hpu_in_37.1
  have hF7 : pipeAuxF P χ p_u - p_u ≤ pipeAuxF P χ 7 - 7 :=
    hMonoDiff hpu_in_37 ⟨by norm_num, le_rfl⟩ hpu_in_37.2
  have hDropEq : (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * P.length = χ * |χ| := by
    rw [hrsT, hsf, hLen]; ring
  have hDropAbs : |(χ * |χ|)| ≤ 1 / 16 := by
    rw [abs_mul, abs_abs]; nlinarith [hAbsχ, abs_nonneg χ]
  have hDropBnd := abs_le.mp hDropAbs
  set target := pipeAuxF P χ p_u - (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * P.length
  have hTargetMem : target ∈ Set.Icc (pipeAuxF P χ 3) (pipeAuxF P χ 7) := by
    refine ⟨?_, ?_⟩ <;> dsimp [target] <;> rw [hDropEq]
    · linarith [hF3, hpu.1, hDropBnd.2]
    · linarith [hF7, hpu.2, hDropBnd.1]
  have hContF : ContinuousOn (pipeAuxF P χ) (Set.Icc 3 7) := fun q hq ↦
    (hasDerivAt_pipeAuxF hP (hSubIcc hq)).continuousAt.continuousWithinAt
  obtain ⟨pSol, hpSol_37, hpSol_eq⟩ :=
    intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 7) hContF hTargetMem
  have hOut : HasSubsonicOutlet P P.length p_u χ :=
    ⟨hpu_sub, pSol, hSubIcc hpSol_37, hpSol_eq⟩
  have hpEq : pipeOutletPressure P p_u χ = pSol := by
    rw [pipeOutletPressure_def, pipePressure_eq_iff hP hOut (hSubIcc hpSol_37)]
    exact hpSol_eq
  exact ⟨hOut, hpEq ▸ hpSol_37, hSubIcc, hMonoDiff⟩

/-- Subsonic solvability of `examplePhysicalPipe` across $p_u \in [4, 6]$,
$\chi \in [-1 / 4, 1 / 4]$. -/
theorem hasSubsonicOutlet_examplePhysicalPipe_Icc
    {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc (4 : ℝ) 6) (hχ : χ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    HasSubsonicOutlet examplePhysicalPipe examplePhysicalPipe.length p_u χ :=
  (examplePhysicalPipe_subsonic_core hpu hχ).1

/-- Full subsonic solvability and outlet pressure enclosure `[3, 7]` for `examplePhysicalPipe`
across the bidirectional domain $p_u \in [4, 6]$, $\chi \in [-1 / 4, 1 / 4]$. -/
theorem satisfiesGasPipeBounds_exampleBidirectionalPipeBounds :
    SatisfiesGasPipeBounds examplePhysicalPipe exampleBidirectionalPipeBounds ∧
      ∀ p_u ∈ Set.Icc (4 : ℝ) 6, ∀ χ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
        pipeOutletPressure examplePhysicalPipe p_u χ ∈ Set.Icc (3 : ℝ) 7 := by
  let P := examplePhysicalPipe
  let B := exampleBidirectionalPipeBounds
  have hP : IsPhysicalPipe P := isPhysicalPipe_examplePhysicalPipe
  have hAne : examplePhysicalPipe.crossArea ≠ 0 := hP.crossArea_pos.ne'
  have hFluxLb : B.fluxLb P = -1 / 4 := by
    dsimp only [P, B, exampleBidirectionalPipeBounds, PipeVarBounds.fluxLb_def]
    field_simp [hAne]
  have hFluxUb : B.fluxUb P = 1 / 4 := by
    dsimp only [P, B, exampleBidirectionalPipeBounds, PipeVarBounds.fluxUb_def]
    field_simp [hAne]
  refine ⟨⟨by norm_num [B, exampleBidirectionalPipeBounds], ?_,
    by norm_num [B, exampleBidirectionalPipeBounds], fun p_u hpu χ hχ ↦ ?_⟩,
    fun p_u hpu χ hχ ↦ (examplePhysicalPipe_subsonic_core hpu hχ).2.1⟩
  · simp only [exampleBidirectionalPipeBounds]; linarith [hP.crossArea_pos]
  · rw [hFluxLb, hFluxUb] at hχ
    exact (examplePhysicalPipe_subsonic_core hpu hχ).1

/-- Tight enclosure $p_v(5, 1 / 8) \in [49 / 10, 5]$ on `examplePhysicalPipe`. -/
theorem pipeOutletPressure_five_oneEighth_mem_Icc :
    (49 / 10 : ℝ) ≤ pipeOutletPressure examplePhysicalPipe 5 (1 / 8) ∧
      pipeOutletPressure examplePhysicalPipe 5 (1 / 8) ≤ 5 := by
  let P := examplePhysicalPipe
  let pStar := pipeOutletPressure P 5 (1 / 8)
  have hP : IsPhysicalPipe P := isPhysicalPipe_examplePhysicalPipe
  obtain ⟨hOut, hpMem37, hSub37, hMonoDiff⟩ :=
    examplePhysicalPipe_subsonic_core (p_u := 5) (χ := 1 / 8)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hpLe5 : pStar ≤ 5 :=
    (pipePressure_lt_pu_of_flux_pos hP hP.length_pos (by norm_num) hOut).le
  have hF49 : pipeAuxF P (1 / 8) (49 / 10) - 49 / 10 ≤ pipeAuxF P (1 / 8) 5 - 5 :=
    hMonoDiff ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hrsT : P.rsT = 2 := by change (1 : ℝ) * 2 = 2; norm_num
  have hsf : P.scaledFriction = 1 := by change (1 : ℝ) / 1 = 1; norm_num
  have hLen : P.length = 1 := rfl
  have hFpStar : pipeAuxF P (1 / 8) pStar = pipeAuxF P (1 / 8) 5 - 1 / 64 := by
    have hSpec := pipeAuxF_pipePressure hP hOut
    have hRhs : (1 / 2 : ℝ) * P.rsT * ((1 / 8) * |(1 / 8 : ℝ)|) * P.scaledFriction * P.length =
        1 / 64 := by
      rw [abs_of_pos (by norm_num), hrsT, hsf, hLen]; norm_num
    change pipeAuxF P (1 / 8) (pipePressure P P.length 5 (1 / 8)) = _
    linarith [hSpec, hRhs]
  have h49Le : (49 / 10 : ℝ) ≤ pStar := by
    by_contra hLt
    push Not at hLt
    have hLeF := (strictMonoOn_pipeAuxF hP (1 / 8)).monotoneOn (hSub37 hpMem37)
      (hSub37 ⟨by norm_num, by norm_num⟩) hLt.le
    linarith [hF49, hFpStar]
  exact ⟨h49Le, hpLe5⟩

/-! ### Asymmetric bidirectional mass-flow Big-$M$ counterexample -/

/-- Physical pipe instance $(R_{\mathrm{s}}, T, \alpha, \lambda, D, L) =
(1, 1, -1 / 100, 12, 1, 1)$ used to illustrate the asymmetric bidirectional flow regime
$0 < \overline{q} < |\underline{q}|$ for `gasPipeBigM`. -/
noncomputable def asymmetricFlowPipe : PipeParams := ⟨1, 1, -1 / 100, 12, 1, 1⟩

/-- Asymmetric bidirectional pipe bounds on `asymmetricFlowPipe`: $p_u \in [5, 99]$,
$q \in [-4 A, A]$ ($\chi \in [-4, 1]$), and $p_v \in [5, 99]$. -/
noncomputable def asymmetricFlowPipeBounds : PipeVarBounds where
  puLb := 5
  puUb := 99
  qLb := -4 * asymmetricFlowPipe.crossArea
  qUb := asymmetricFlowPipe.crossArea
  pvLb := 5
  pvUb := 99

/-- Counterexample showing that in the asymmetric bidirectional flow regime
$0 < \overline{q} < |\underline{q}|$, `gasPipeBigM` satisfies `IsPhysicalPipe`,
`SatisfiesGasPipeBounds`, subsonic outlet bounds, and exact pipe feasibility at $(99, 0, 99)$, yet
violates both $p_v - p_v(m_p, m_q / A) \le \mathrm{gasPipeBigM}$ and the inactive-box master MILP
upper Big-$M$ inequality on a full-dimensional sub-box. -/
theorem erratum4_counterexample_gasPipeBigM :
    let P := asymmetricFlowPipe
    let B := asymmetricFlowPipeBounds
    let N0 := pipeBoxSeminorm P B.puLb B.puUb B.qLb B.qUb
    IsPhysicalPipe P ∧
      SatisfiesGasPipeBounds P B ∧
      (∀ χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P), Set.Icc B.pvLb B.pvUb ⊆ subsonicInterval P χ) ∧
      0 < B.qUb ∧ B.qUb < |B.qLb| ∧
      ((99 : ℝ) ∈ Set.Icc B.puLb B.puUb ∧ (0 : ℝ) ∈ Set.Icc B.qLb B.qUb ∧
        (99 : ℝ) ∈ Set.Icc B.pvLb B.pvUb ∧ pipeOutletPressure P 99 (0 / P.crossArea) = 99) ∧
      gasPipeBigM P B < 99 - pipeOutletPressure P 5 (B.qUb / P.crossArea) ∧
      ∃ puMinus puPlus qMinus qPlus,
        puMinus < puPlus ∧ qMinus < qPlus ∧
          Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb ∧
          Set.Icc qMinus qPlus ⊆ Set.Icc B.qLb B.qUb ∧
          ((99 : ℝ), (0 : ℝ)) ∉ Set.Icc puMinus puPlus ×ˢ Set.Icc qMinus qPlus ∧
          pipeOutletPressure P ((puMinus + puPlus) / 2) (((qMinus + qPlus) / 2) / P.crossArea) +
              (1 / 2 : ℝ) * N0 ![puPlus - puMinus, qPlus - qMinus] + gasPipeBigM P B < 99 := by
  intro P B N0
  have hP : IsPhysicalPipe P := by
    rw [isPhysicalPipe_iff]; simp only [P, asymmetricFlowPipe]; norm_num
  have hrsT : P.rsT = 1 := by change (1 : ℝ) * 1 = 1; norm_num
  have hSqrt : Real.sqrt P.rsT = 1 := by rw [hrsT, Real.sqrt_one]
  have hα : P.agaAlpha = -1 / 100 := rfl
  have hUbAlpha : 1 / |P.agaAlpha| = 100 := by rw [hα]; norm_num
  have hsf : P.scaledFriction = 12 := by change (12 : ℝ) / 1 = 12; norm_num
  have hLen : P.length = 1 := rfl
  have hApos : 0 < P.crossArea := hP.crossArea_pos
  have hAne : asymmetricFlowPipe.crossArea ≠ 0 := hApos.ne'
  have hAlt1 : P.crossArea < 1 := by
    have hAeq : P.crossArea = Real.pi * 1 ^ 2 / 4 := rfl
    linarith [Real.pi_lt_four]
  have hFluxLb : B.fluxLb P = -4 := by
    dsimp only [P, B, asymmetricFlowPipeBounds, PipeVarBounds.fluxLb_def]
    field_simp [hAne]
  have hFluxUb : B.fluxUb P = 1 := by
    dsimp only [P, B, asymmetricFlowPipeBounds, PipeVarBounds.fluxUb_def]
    field_simp [hAne]
  have hPvSub : ∀ χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P),
      Set.Icc B.pvLb B.pvUb ⊆ subsonicInterval P χ := by
    intro χ hχ q hq; rw [hFluxLb, hFluxUb] at hχ
    have hAbs : |χ| ≤ 4 := abs_le.mpr ⟨by linarith [hχ.1], by linarith [hχ.2]⟩
    exact ⟨by rw [hSqrt]; dsimp [B, asymmetricFlowPipeBounds] at hq; linarith [hq.1],
      by rw [hUbAlpha]; dsimp [B, asymmetricFlowPipeBounds] at hq; linarith [hq.2]⟩
  have hB : SatisfiesGasPipeBounds P B := by
    refine ⟨by norm_num [B, asymmetricFlowPipeBounds], ?_,
      by norm_num [B, asymmetricFlowPipeBounds], fun p_u hpu χ hχ ↦ ?_⟩
    · simp only [B, asymmetricFlowPipeBounds]; linarith
    · rcases le_or_gt χ 0 with hχ0 | hχPos
      · exact hasSubsonicOutlet_of_flux_nonpos hP hχ0 hP.length_pos.le (hPvSub χ hχ hpu)
      · rw [hFluxLb, hFluxUb] at hχ
        have hSub3 : Set.Icc (3 : ℝ) 99 ⊆ subsonicInterval P χ := fun q hq ↦
          ⟨by rw [abs_of_pos hχPos, hSqrt]; linarith [hχ.2, hq.1],
            by rw [hUbAlpha]; linarith [hq.2]⟩
        have hMonoLo :
            MonotoneOn (fun q ↦ pipeAuxF P χ q - (4 / 9 : ℝ) * q ^ 2) (Set.Icc 3 99) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 3 99) ?_ ?_ ?_
          · intro q hq
            exact ((hasDerivAt_pipeAuxF hP (hSub3 hq)).sub
              ((hasDerivAt_pow 2 q).const_mul (4 / 9))).continuousAt.continuousWithinAt
          · intro q hq; rw [interior_Icc] at hq
            exact ((hasDerivAt_pipeAuxF hP (hSub3 ⟨hq.1.le, hq.2.le⟩)).sub
              ((hasDerivAt_pow 2 q).const_mul
                (4 / 9))).differentiableAt.differentiableWithinAt
          · intro q hq; rw [interior_Icc] at hq
            have hqIcc : q ∈ Set.Icc (3 : ℝ) 99 := ⟨hq.1.le, hq.2.le⟩
            have hdQuad : HasDerivAt (fun r : ℝ ↦ (4 / 9 : ℝ) * r ^ 2) ((8 / 9 : ℝ) * q) q :=
              ((hasDerivAt_pow 2 q).const_mul (4 / 9 : ℝ)).congr_deriv (by ring)
            have hd : HasDerivAt (fun r : ℝ ↦ pipeAuxF P χ r - (4 / 9 : ℝ) * r ^ 2)
                (pipeAuxFDeriv P χ q - (8 / 9 : ℝ) * q) q :=
              (hasDerivAt_pipeAuxF hP (hSub3 hqIcc)).sub hdQuad
            rw [hd.deriv, sub_nonneg, pipeAuxFDeriv_def]
            have hDen : 0 < q * (1 + P.agaAlpha * q) := by rw [hα]; nlinarith [hqIcc.1, hqIcc.2]
            rw [le_div_iff₀ hDen, hrsT, hα]
            have hχ2 : χ ^ 2 ≤ 1 := by nlinarith [hχPos, hχ.2]
            have hq0 : 0 ≤ q := by linarith [hqIcc.1]
            have hq3 : 0 ≤ q ^ 3 := by positivity
            nlinarith [hqIcc.1, hχ2, hq3]
        dsimp [B, asymmetricFlowPipeBounds] at hpu
        have hpu3 : p_u ∈ Set.Icc (3 : ℝ) 99 := ⟨by linarith [hpu.1], hpu.2⟩
        have hF3 : pipeAuxF P χ 3 - (4 / 9 : ℝ) * 3 ^ 2 ≤
            pipeAuxF P χ p_u - (4 / 9 : ℝ) * p_u ^ 2 :=
          hMonoLo ⟨le_rfl, by norm_num⟩ hpu3 hpu3.1
        have hp2 : 25 ≤ p_u ^ 2 := by nlinarith [hpu.1]
        have hDrop : 0 ≤ (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * P.length ∧
            (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * P.length ≤ 6 := by
          rw [abs_of_pos hχPos, hrsT, hsf, hLen]; constructor <;> nlinarith [hχPos, hχ.2]
        have hContF : ContinuousOn (pipeAuxF P χ) (Set.Icc 3 99) := fun q hq ↦
          (hasDerivAt_pipeAuxF hP (hSub3 hq)).continuousAt.continuousWithinAt
        set target := pipeAuxF P χ p_u -
          (1 / 2 : ℝ) * P.rsT * (χ * |χ|) * P.scaledFriction * P.length
        have hFpuLe99 : pipeAuxF P χ p_u ≤ pipeAuxF P χ 99 :=
          (strictMonoOn_pipeAuxF hP χ).monotoneOn (hSub3 hpu3)
            (hSub3 ⟨by norm_num, le_rfl⟩) hpu.2
        have hTargetMem : target ∈ Set.Icc (pipeAuxF P χ 3) (pipeAuxF P χ 99) :=
          ⟨by dsimp [target]; linarith [hF3, hp2, hDrop.2],
            by dsimp [target]; linarith [hDrop.1, hFpuLe99]⟩
        obtain ⟨pSol, hpSol, hpEq⟩ :=
          intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 99) hContF hTargetMem
        exact ⟨hSub3 hpu3, pSol, hSub3 hpSol, hpEq⟩
  have hPv51Lt4 : pipeOutletPressure P 5 1 < 4 := by
    have hSub45 : Set.Icc (4 : ℝ) 5 ⊆ subsonicInterval P 1 := fun q hq ↦
      ⟨by rw [abs_of_pos zero_lt_one, hSqrt]; linarith [hq.1], by rw [hUbAlpha]; linarith [hq.2]⟩
    have hMonoHi : MonotoneOn (fun q ↦ (11 / 2 : ℝ) * q - pipeAuxF P 1 q) (Set.Icc 4 5) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 4 5) ?_ ?_ ?_
      · intro q hq
        exact (((hasDerivAt_id q).const_mul (11 / 2)).sub
          (hasDerivAt_pipeAuxF hP (hSub45 hq))).continuousAt.continuousWithinAt
      · intro q hq; rw [interior_Icc] at hq
        exact (((hasDerivAt_id q).const_mul (11 / 2)).sub
          (hasDerivAt_pipeAuxF hP
            (hSub45 ⟨hq.1.le, hq.2.le⟩))).differentiableAt.differentiableWithinAt
      · intro q hq; rw [interior_Icc] at hq
        have hqIcc : q ∈ Set.Icc (4 : ℝ) 5 := ⟨hq.1.le, hq.2.le⟩
        have hdLin : HasDerivAt (fun r : ℝ ↦ (11 / 2 : ℝ) * r) (11 / 2 : ℝ) q :=
          ((hasDerivAt_id q).const_mul (11 / 2 : ℝ)).congr_deriv (mul_one _)
        have hd : HasDerivAt (fun r : ℝ ↦ (11 / 2 : ℝ) * r - pipeAuxF P 1 r)
            ((11 / 2 : ℝ) - pipeAuxFDeriv P 1 q) q :=
          hdLin.sub (hasDerivAt_pipeAuxF hP (hSub45 hqIcc))
        rw [hd.deriv, sub_nonneg, pipeAuxFDeriv_def]
        have hDen : 0 < q * (1 + P.agaAlpha * q) := by rw [hα]; nlinarith [hqIcc.1, hqIcc.2]
        rw [div_le_iff₀ hDen, hrsT, hα]; nlinarith [hqIcc.1, hqIcc.2]
    have hF45 : (11 / 2 : ℝ) * 4 - pipeAuxF P 1 4 ≤ (11 / 2 : ℝ) * 5 - pipeAuxF P 1 5 :=
      hMonoHi ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hOut51 : HasSubsonicOutlet P P.length 5 1 :=
      hB.hasSubsonicOutlet (p_u := 5) (χ := 1)
        ⟨by norm_num [B, asymmetricFlowPipeBounds], by norm_num [B, asymmetricFlowPipeBounds]⟩
        ⟨by rw [hFluxLb]; norm_num, by rw [hFluxUb]⟩
    have hSpec51 := pipeAuxF_pipePressure hP hOut51
    have hDrop51 : (1 / 2 : ℝ) * P.rsT * (1 * |(1 : ℝ)|) * P.scaledFriction * P.length = 6 := by
      rw [abs_of_pos zero_lt_one, hrsT, hsf, hLen]; norm_num
    by_contra hGe4; push Not at hGe4
    have hFGe := (strictMonoOn_pipeAuxF hP 1).monotoneOn (hSub45 ⟨le_rfl, by norm_num⟩)
      (pipePressure_mem_subsonicInterval hP hOut51) hGe4
    linarith [hF45, hSpec51, hDrop51, hFGe]
  have hBigMEq : gasPipeBigM P B = 95 := by
    rw [gasPipeBigM_def, hUbAlpha, hSqrt]
    have hAbsQ : |B.qLb| = 4 * P.crossArea := by
      change |(-4 : ℝ) * P.crossArea| = 4 * P.crossArea
      rw [abs_mul, abs_of_pos hApos]; norm_num
    have hMaxQ : max B.qUb |B.qLb| = 4 * P.crossArea := by
      rw [hAbsQ]; change max P.crossArea (4 * P.crossArea) = 4 * P.crossArea
      exact max_eq_right (by linarith)
    rw [hMaxQ, show 4 * P.crossArea / P.crossArea = 4 by field_simp [hApos.ne']]
    change max (max (99 - 5 : ℝ) (P.crossArea - -4 * P.crossArea))
        (max (100 - 5 : ℝ) (99 - 4 * 1)) = 95
    have hMax1 : max (99 - 5 : ℝ) (P.crossArea - -4 * P.crossArea) = 99 - 5 :=
      max_eq_left (by linarith [hAlt1])
    rw [hMax1]; norm_num
  have hQDiv : B.qUb / P.crossArea = 1 := hFluxUb
  have hExact99 : pipeOutletPressure P 99 (0 / P.crossArea) = 99 := by
    rw [zero_div, pipeOutletPressure_def, pipePressure_zero_flux hP P.length]
    exact ⟨by rw [abs_zero, zero_mul]; norm_num, by rw [hUbAlpha]; norm_num⟩
  refine ⟨hP, hB, hPvSub, hApos, ?_, ⟨⟨by norm_num [B, asymmetricFlowPipeBounds], le_rfl⟩,
    ⟨by dsimp [P, B, asymmetricFlowPipeBounds]; linarith, hApos.le⟩,
    ⟨by norm_num [B, asymmetricFlowPipeBounds], le_rfl⟩, hExact99⟩,
    by rw [hBigMEq, hQDiv]; linarith [hPv51Lt4], ?_⟩
  · change P.crossArea < |(-4 : ℝ) * P.crossArea|
    rw [abs_mul, abs_of_pos hApos, show |(-4 : ℝ)| = 4 by norm_num]; linarith
  · let W := N0 ![1, P.crossArea] + 1
    have hWPos : 0 < W := by have := apply_nonneg N0 ![1, P.crossArea]; positivity
    let δ := min (1 / 2 : ℝ) ((4 - pipeOutletPressure P 5 1) / (2 * W))
    have hδPos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδLeHalf : δ ≤ 1 / 2 := min_le_left _ _
    have hδW : δ * W ≤ (4 - pipeOutletPressure P 5 1) / 2 := by
      have hMin : δ ≤ (4 - pipeOutletPressure P 5 1) / (2 * W) := min_le_right _ _
      have h := mul_le_mul_of_nonneg_right hMin hWPos.le
      have hR : (4 - pipeOutletPressure P 5 1) / (2 * W) * W =
          (4 - pipeOutletPressure P 5 1) / 2 := by
        field_simp [hWPos.ne']
      linarith
    refine ⟨5, 5 + δ, (1 - δ) * P.crossArea, P.crossArea, by linarith, by nlinarith,
      fun u hu ↦ ⟨by dsimp [B, asymmetricFlowPipeBounds]; linarith [hu.1],
        by dsimp [B, asymmetricFlowPipeBounds]; linarith [hu.2]⟩,
      fun q hq ↦ ⟨by dsimp [P, B, asymmetricFlowPipeBounds]; nlinarith [hq.1], hq.2⟩,
      fun hMem ↦ by linarith [hMem.1.2], ?_⟩
    have hLip := isLipschitzOnBox_pipeOutletPressure_flow hP hB
      (by norm_num [B, asymmetricFlowPipeBounds])
      (by dsimp [P, B, asymmetricFlowPipeBounds]; linarith)
      Set.Subset.rfl Set.Subset.rfl
    let m : Fin 2 → ℝ := ![(5 + (5 + δ)) / 2, ((1 - δ) * P.crossArea + P.crossArea) / 2]
    let c0 : Fin 2 → ℝ := ![5, P.crossArea]
    have hmMem : m ∈ Set.Icc ![B.puLb, B.qLb] ![B.puUb, B.qUb] :=
      ⟨fun i ↦ by fin_cases i <;> simp [m, P, B, asymmetricFlowPipeBounds] <;> nlinarith,
       fun i ↦ by fin_cases i <;> simp [m, P, B, asymmetricFlowPipeBounds] <;> nlinarith⟩
    have hc0Mem : c0 ∈ Set.Icc ![B.puLb, B.qLb] ![B.puUb, B.qUb] :=
      ⟨fun i ↦ by fin_cases i <;> simp [c0, P, B, asymmetricFlowPipeBounds]; linarith,
       fun i ↦ by fin_cases i <;> simp [c0, P, B, asymmetricFlowPipeBounds]; norm_num⟩
    have hDiffLip := hLip.2 m hmMem c0 hc0Mem
    have hc0Eval : pipeOutletPressure P (c0 0) (c0 1 / P.crossArea) = pipeOutletPressure P 5 1 := by
      simp [c0, div_self hApos.ne']
    have hNormMC : N0 (m - c0) ≤ (δ / 2) * N0 ![1, P.crossArea] := by
      have hMono := isMonotoneSeminorm_pipeBoxSeminorm P B.puLb B.puUb B.qLb B.qUb
        (m - c0) ((δ / 2) • ![1, P.crossArea]) fun i ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, mul_one, m, c0]
            rw [show (5 + (5 + δ)) / 2 - 5 = δ / 2 by ring]
          · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, m, c0]
            rw [show ((1 - δ) * P.crossArea + P.crossArea) / 2 - P.crossArea =
              -(δ / 2 * P.crossArea) by ring, abs_neg]
      rwa [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at hMono
    have hNormBox : (1 / 2 : ℝ) * N0 ![(5 + δ) - 5, P.crossArea - (1 - δ) * P.crossArea] =
        (δ / 2) * N0 ![1, P.crossArea] := by
      have hVec : ![(5 + δ) - 5, P.crossArea - (1 - δ) * P.crossArea] = δ • ![1, P.crossArea] := by
        ext i; fin_cases i <;> simp; ring
      rw [hVec, map_smul_eq_mul, Real.norm_of_nonneg hδPos.le]; ring
    have hAbsDiff := (abs_le.mp hDiffLip).2
    dsimp only at hAbsDiff
    rw [one_mul, hc0Eval] at hAbsDiff
    have hN0LeW : N0 ![1, P.crossArea] ≤ W := by dsimp [W]; linarith
    have hProdLe : δ * N0 ![1, P.crossArea] ≤ δ * W :=
      mul_le_mul_of_nonneg_left hN0LeW hδPos.le
    rw [hNormBox, hBigMEq]
    dsimp [m] at hAbsDiff
    linarith

end Papers.arxiv_2208_06444
