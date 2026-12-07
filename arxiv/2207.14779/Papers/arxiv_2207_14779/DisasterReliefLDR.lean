module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14779.DisasterReliefReduced
public import Papers.arxiv_2207_14779.HurricaneGrid
public import Papers.arxiv_2207_14779.SDDPBounding
public import Papers.arxiv_2207_14779.TwoStageLDRBenders
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Demand-Basis Two-Stage LDRs for `(HDR)` and Intended-Domain Non-Vacuity (`Section 4.3`)

This module formalizes Section 4.3 of Castro, Bodur, and Song (`arXiv:2207.14779v2`) under standard
Lean axioms, completing the Hurricane Disaster Relief (`HDR`) case study:

1. **Random-vector packing and demand-basis LDRs** (`HDRProgram.hdrDemandData`,
   `HDRProgram.hdrFullRandomData`, `HDRProgram.hdrDemandCurrBasis`,
   `HDRProgram.hdrDemandHistBasis`): connects the paper's full realization $\xi_{t,n} = (d_n,
   q_n, f_n)$ and demand-only basis projections $\Psi(\xi^t_n) = d_n$ and $\Psi(\xi^t_n) =
   (d_{\mathsf{r}}, \dots, d_n)$ directly to `evalBasisLDR` in `TwoStageLDR`.
2. **Repaired inventory `2SLDR` variants and equivalences** (`HDRDemandTHParam`,
   `HDRProgram.evalHDRDemandTH`, `HDRDemandTParam`, `HDRProgram.evalHDRDemandT`,
   `HDRDemandMParam`, `HDRProgram.evalHDRDemandM`, `HDRProgram.repairedHDRAggVal_le_hdrLDRVal`,
   `HDRProgram.hdrLDRTH_le_hdrLDRT`, `HDRProgram.hdrLDRM_le_hdrLDRT`): exact linear equivalences
   with `LDR-TH`/`LDR-T`/`LDR-M` and primal upper-bound hierarchy over `(HDR^A)`.
3. **Printed `LDR-TH` index collapse erratum** (`HDRProgram.evalPrintedHDRDemandTH`,
   `HDRProgram.printedHDRDemandTH_ldrRootVal_eq_ldrT`, `exists_repairedHDRDemandTH_lt_printed`):
   proves that printing $d_{ni}$ instead of $d_{n'i}$ in `LDR-TH` collapses `LDR-TH` identically
   onto `LDR-T`, and gives a nonnegative 3-stage separation witness ($0 < 5$).
4. **Loss of relatively complete recourse** (`exists_negative_ldr_coeff_causes_negative_inv`,
   `HDRProgram.hdr_ldrNodeVal_eq_top_of_excess_inv_growth`,
   `HDRProgram.hdr_ldrNode_feasible_inv_growth_le`,
   `exists_hdr_ldr_loss_of_relatively_complete_recourse`): shows both negative-`μ` infeasibility and
   nonnegative-`μ` second-stage recourse failure with an explicit Farkas feasibility cut even when
   the underlying `(HDR)` has relatively complete recourse.
5. **Multi-stage `hurricaneMarkovTree` joint non-vacuity** (`hurricaneHDRProgram`,
   `hurricaneHDRProgram_joint_nonvacuity`): verifies all standing assumptions, `IsMarkovStageData`,
   strict positive landfall shelter demand, and finite ordered values across `(HDR)`, `(HDR^A)`,
   `2SLDR`, and `SDDP` master bounds on a genuine 3-stage `hurricaneMarkovTree` instance.

## Main declarations

* `Papers.arxiv_2207_14779.HDRProgram.hdrDemandData`,
  `Papers.arxiv_2207_14779.HDRProgram.hdrFullRandomData`,
  `Papers.arxiv_2207_14779.HDRProgram.evalHDRDemandTH`,
  `Papers.arxiv_2207_14779.HDRProgram.evalHDRDemandT`,
  `Papers.arxiv_2207_14779.HDRProgram.evalHDRDemandM`.
* `Papers.arxiv_2207_14779.HDRProgram.hdrLDRTH_le_hdrLDRT`,
  `Papers.arxiv_2207_14779.HDRProgram.hdrLDRM_le_hdrLDRT`.
* `Papers.arxiv_2207_14779.HDRProgram.printedHDRDemandTH_ldrRootVal_eq_ldrT`,
  `Papers.arxiv_2207_14779.exists_repairedHDRDemandTH_lt_printed`.
* `Papers.arxiv_2207_14779.HDRProgram.hdr_ldrNodeVal_eq_top_of_excess_inv_growth`,
  `Papers.arxiv_2207_14779.exists_hdr_ldr_loss_of_relatively_complete_recourse`.
* `Papers.arxiv_2207_14779.hurricaneHDRProgram`,
  `Papers.arxiv_2207_14779.hurricaneHDRProgram_joint_nonvacuity`.

## Source correspondence

* `\label{sec:application}`, Section 4.3 (`sec-application.tex`, lines 94–108 of
  `arXiv:2207.14779v2`).
* Appendix B.1–B.4 (`sec-appendix.tex` of `arXiv:2207.14779v2`).

## Formalization Notes

* `sec-application.tex` lines 101–102 (`arXiv:2207.14779v2`): `LDR-TH` displays $d_{ni}$ instead
  of $d_{n'i}$ inside $\sum_{n' \in \mathcal{P}(n)}$, collapsing `LDR-TH` onto `LDR-T`
  (`HDRProgram.printedHDRDemandTH_ldrRootVal_eq_ldrT`, `exists_repairedHDRDemandTH_lt_printed`), and
  `LDR-T` displays unbound $d_{n'i}$ instead of $d_{ni}$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. HDR Random Data and Basis-Function Projections (`Section 4.3`) -/

private def hdrRandEquiv (nI nJ : ℕ) :
    (Fin nI ⊕ Fin nJ) ⊕ (Fin nI × Fin nJ) ≃ Fin (nI + nJ + nI * nJ) :=
  (finSumFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

namespace HDRProgram

section RandomData

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Demand-only stage random realization `StageRandomData T (fun _ ↦ nI)` extracted from
`H.demand` (`sec-application.tex` line 98). -/
def hdrDemandData (H : HDRProgram N T nI nJ nL) : StageRandomData T (fun _ ↦ nI) :=
  ⟨H.demand⟩

/-- Definitional unfolding of `hdrDemandData`. -/
theorem hdrDemandData_def (H : HDRProgram N T nI nJ nL) :
    H.hdrDemandData = ⟨H.demand⟩ := by rfl

@[simp]
theorem hdrDemandData_xi (H : HDRProgram N T nI nJ nL) (n : N) :
    H.hdrDemandData.ξ n = H.demand n := by rfl

/-- When `H.demand` depends solely on `M.mcState` within each stage, `H.hdrDemandData.ξ`
satisfies Markov state invariance at non-root nodes. -/
theorem hdrDemandData_mc_invariant {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL)
    (hDem : ∀ n₁ n₂, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
      M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
      H.demand n₁ = H.demand n₂)
    {n₁ n₂ : N} (hn₁ : n₁ ≠ M.tree.root) (hn₂ : n₂ ≠ M.tree.root)
    (hst : M.tree.stage n₁ = M.tree.stage n₂) (hmc : M.mcState n₁ = M.mcState n₂) :
    H.hdrDemandData.ξ n₁ = H.hdrDemandData.ξ n₂ :=
  hDem n₁ n₂ hn₁ hn₂ hst hmc

/-- Full HDR stage realization vector $\xi_{t,n} = (d_n, q_n, f_n)$ (`sec-application.tex` line
98) packed into `StageRandomData T (fun _ ↦ nI + nJ + nI * nJ)`. -/
def hdrFullRandomData (H : HDRProgram N T nI nJ nL) :
    StageRandomData T (fun _ ↦ nI + nJ + nI * nJ) where
  ξ n := Sum.elim (Sum.elim (H.demand n) (H.prodCost n)) (fun p ↦ H.transCost n p.1 p.2) ∘
    (hdrRandEquiv nI nJ).symm

/-- Current-stage demand basis function $\Psi(\xi^t_n) = d_n$ extracting shelter demand from the
full HDR history vector (`sec-application.tex` line 98). -/
def hdrDemandCurrBasis (T : ScenarioTree N) (nI nJ : ℕ) (t : Fin T.horizon)
    (ξHist : HistIdx (fun _ ↦ nI + nJ + nI * nJ) t → ℝ) (i : Fin nI) : ℝ :=
  ξHist ⟨⟨t, le_rfl⟩, hdrRandEquiv nI nJ (Sum.inl (Sum.inl i))⟩

/-- Full-history demand basis function $\Psi(\xi^t_n) = (d_{\mathsf{r}}, \dots, d_{a(n)}, d_n)$
projecting every historical stage realization onto shelter demands (`sec-application.tex` line 98).
-/
def hdrDemandHistBasis (T : ScenarioTree N) (nI nJ : ℕ) (t : Fin T.horizon)
    (ξHist : HistIdx (fun _ ↦ nI + nJ + nI * nJ) t → ℝ)
    (idx : HistIdx (fun _ ↦ nI) t) : ℝ :=
  ξHist ⟨idx.1, hdrRandEquiv nI nJ (Sum.inl (Sum.inl idx.2))⟩

/-- Evaluating `evalBasisLDR` on `H.hdrFullRandomData` with current-demand projection
`hdrDemandCurrBasis` equals `evalLDRT H.hdrDemandData`. -/
theorem evalBasisLDR_hdrFullRandomData_curr (H : HDRProgram N T nI nJ nL)
    (μ : LDRTParam T (fun _ ↦ nI) nJ) :
    evalBasisLDR H.hdrFullRandomData (hdrDemandCurrBasis T nI nJ) μ =
      evalLDRT H.hdrDemandData μ := by
  ext n j
  simp only [evalBasisLDR_apply, evalLDRT_apply, hdrDemandData_xi]
  congr 1
  ext i
  dsimp only [hdrDemandCurrBasis]
  rw [StageRandomData.xiHistory_curr]
  simp [hdrFullRandomData]

/-- Evaluating `evalBasisLDR` on `H.hdrFullRandomData` with history-demand projection
`hdrDemandHistBasis` equals `evalLDRTH H.hdrDemandData`. -/
theorem evalBasisLDR_hdrFullRandomData_hist (H : HDRProgram N T nI nJ nL)
    (μ : LDRTHParam T (fun _ ↦ nI) nJ) :
    evalBasisLDR H.hdrFullRandomData (hdrDemandHistBasis T nI nJ) μ =
      evalLDRTH H.hdrDemandData μ := by
  ext n j
  simp only [evalBasisLDR_apply, evalLDRTH_apply]
  congr 1
  ext ⟨⟨τ, hτ⟩, i⟩
  dsimp only [hdrDemandHistBasis]
  rw [StageRandomData.xiHistory_apply, StageRandomData.xiHistory_apply]
  simp [hdrFullRandomData]

end RandomData

end HDRProgram

/-! ### 2. Repaired Inventory `2SLDR` Variants and Table 2 Equivalences (`Section 4.3`) -/

/-- Repaired `LDR-TH` parameter space for HDR inventory rules:
$\mu_{t' t} \in \mathbb{R}^{|\mathcal{C}| \times |\mathcal{S}|}$ for `t' ≤ t`
(`sec-application.tex` lines 101, 105). -/
abbrev HDRDemandTHParam {N : Type*} [Fintype N] [DecidableEq N]
    (T : ScenarioTree N) (nI nJ : ℕ) : Type :=
  ∀ t : Fin T.horizon, ∀ _t' : {t' : Fin T.horizon // t'.val ≤ t.val},
    Matrix (Fin nJ) (Fin nI) ℝ

/-- Repaired `LDR-T` parameter space for HDR inventory rules:
$\mu_t \in \mathbb{R}^{|\mathcal{C}| \times |\mathcal{S}|}$ (`sec-application.tex` lines 102, 105).
-/
abbrev HDRDemandTParam (horizon nI nJ : ℕ) : Type :=
  Fin horizon → Matrix (Fin nJ) (Fin nI) ℝ

/-- Repaired `LDR-M` parameter space for HDR inventory rules:
$\mu_{t m} \in \mathbb{R}^{|\mathcal{C}| \times |\mathcal{S}|}$ for $(t, m)$
(`sec-application.tex` lines 103, 105). -/
abbrev HDRDemandMParam {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ}
    (M : MarkovScenarioTree N s) (nI nJ : ℕ) : Type :=
  M.maAgg.VarIdx → Matrix (Fin nJ) (Fin nI) ℝ

namespace HDRProgram

section InventoryLDR

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Repaired `LDR-TH` inventory rule (`sec-application.tex` line 101, using $d_{n'i}$ along
$n' \in \mathcal{P}(n)$): $x^I_{nj}(\mu) = \sum_{n' \in \mathcal{P}(n)} \sum_{i \in \mathcal{S}}
\mu_{t(n'), t(n), j, i} d_{n' i}$. -/
def evalHDRDemandTH (H : HDRProgram N T nI nJ nL) (μ : HDRDemandTHParam T nI nJ)
    (n : N) (j : Fin nJ) : ℝ :=
  ∑ n' ∈ T.pathNodes n,
    if h : (T.stage n').val ≤ (T.stage n).val then
      ∑ i : Fin nI, μ (T.stage n) ⟨T.stage n', h⟩ j i * H.demand n' i
    else 0

/-- Definitional unfolding of `evalHDRDemandTH`. -/
theorem evalHDRDemandTH_def (H : HDRProgram N T nI nJ nL) (μ : HDRDemandTHParam T nI nJ)
    (n : N) (j : Fin nJ) :
    H.evalHDRDemandTH μ n j =
      ∑ n' ∈ T.pathNodes n,
        if h : (T.stage n').val ≤ (T.stage n).val then
          ∑ i : Fin nI, μ (T.stage n) ⟨T.stage n', h⟩ j i * H.demand n' i
        else 0 := by rfl

/-- Repaired `LDR-T` inventory rule (`sec-application.tex` line 102, using $d_{ni}$ instead of
unbound $d_{n'i}$): $x^I_{nj}(\mu) = \sum_{i \in \mathcal{S}} \mu_{t(n), j, i} d_{n i}$. -/
def evalHDRDemandT (H : HDRProgram N T nI nJ nL) (μ : HDRDemandTParam T.horizon nI nJ)
    (n : N) (j : Fin nJ) : ℝ :=
  ∑ i : Fin nI, μ (T.stage n) j i * H.demand n i

/-- Definitional unfolding of `evalHDRDemandT`. -/
theorem evalHDRDemandT_def (H : HDRProgram N T nI nJ nL) (μ : HDRDemandTParam T.horizon nI nJ)
    (n : N) (j : Fin nJ) :
    H.evalHDRDemandT μ n j = ∑ i : Fin nI, μ (T.stage n) j i * H.demand n i := by rfl

/-- Domain `LDR-M` inventory rule (`sec-application.tex` line 103):
$x^I_{nj}(\mu) = \sum_{i \in \mathcal{S}} \mu_{t(n), m_t(n), j, i} d_{n i}$. -/
noncomputable def evalHDRDemandM {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL) (μ : HDRDemandMParam M nI nJ)
    (n : N) (j : Fin nJ) : ℝ :=
  ∑ i : Fin nI, μ (M.maAgg.phi n) j i * H.demand n i

/-- Definitional unfolding of `evalHDRDemandM`. -/
theorem evalHDRDemandM_def {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL) (μ : HDRDemandMParam M nI nJ)
    (n : N) (j : Fin nJ) :
    evalHDRDemandM M H μ n j = ∑ i : Fin nI, μ (M.maAgg.phi n) j i * H.demand n i := by rfl

/-- Linear equivalence between `HDRDemandTHParam T nI nJ` and
`LDRTHParam T (fun _ ↦ nI) nJ`. -/
def hdrDemandTHEquiv (T : ScenarioTree N) (nI nJ : ℕ) :
    HDRDemandTHParam T nI nJ ≃ₗ[ℝ] LDRTHParam T (fun _ ↦ nI) nJ where
  toFun μ t := Matrix.of fun idx j ↦ μ t idx.1 j idx.2
  invFun μL t t' := Matrix.of fun j i ↦ μL t ⟨t', i⟩ j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext t ⟨τ, i⟩ j; rfl
  map_smul' _ _ := by ext t ⟨τ, i⟩ j; rfl

/-- Linear equivalence between `HDRDemandTParam T.horizon nI nJ` and
`LDRTParam T (fun _ ↦ nI) nJ`. -/
def hdrDemandTEquiv (T : ScenarioTree N) (nI nJ : ℕ) :
    HDRDemandTParam T.horizon nI nJ ≃ₗ[ℝ] LDRTParam T (fun _ ↦ nI) nJ where
  toFun μ t := (μ t)ᵀ
  invFun μL t := (μL t)ᵀ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext t i j; rfl
  map_smul' _ _ := by ext t i j; rfl

/-- Linear equivalence between `HDRDemandMParam M nI nJ` and
`LDRMParam M (fun _ ↦ nI) nJ`. -/
def hdrDemandMEquiv {s : ℕ} (M : MarkovScenarioTree N s) (nI nJ : ℕ) :
    HDRDemandMParam M nI nJ ≃ₗ[ℝ] LDRMParam M (fun _ ↦ nI) nJ where
  toFun μ idx := (μ idx)ᵀ
  invFun μL idx := (μL idx)ᵀ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext idx i j; rfl
  map_smul' _ _ := by ext idx i j; rfl

/-- `H.evalHDRDemandTH μ` equals `evalLDRTH H.hdrDemandData (hdrDemandTHEquiv T nI nJ μ)`. -/
theorem evalHDRDemandTH_eq_evalLDRTH (H : HDRProgram N T nI nJ nL)
    (μ : HDRDemandTHParam T nI nJ) :
    H.evalHDRDemandTH μ = evalLDRTH H.hdrDemandData (hdrDemandTHEquiv T nI nJ μ) := by
  ext n j
  simp only [evalHDRDemandTH_def, evalLDRTH_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fintype.sum_sigma]
  refine (Finset.sum_bij (fun τ _ ↦ T.ancAt n τ.1.val)
    (fun τ _ ↦ T.mem_pathNodes.mpr ⟨by rw [T.stage_ancAt τ.2]; exact τ.2,
      by rw [T.stage_ancAt τ.2]⟩)
    (fun τ₁ _ τ₂ _ hEq ↦ Subtype.ext (Fin.ext (by
      have hst := congrArg (fun m ↦ (T.stage m).val) hEq
      rwa [T.stage_ancAt τ₁.2, T.stage_ancAt τ₂.2] at hst)))
    (fun n' hn' ↦ ⟨⟨T.stage n', (T.mem_pathNodes.mp hn').1⟩, Finset.mem_univ _,
      (T.mem_pathNodes.mp hn').2⟩)
    fun τ _ ↦ ?_).symm
  have hle : (T.stage (T.ancAt n τ.1.val)).val ≤ (T.stage n).val := by
    rw [T.stage_ancAt τ.2]; exact τ.2
  have hst : T.stage (T.ancAt n τ.1.val) = τ.1 := Fin.ext (T.stage_ancAt τ.2)
  have hsub : (⟨T.stage (T.ancAt n τ.1.val), hle⟩ :
      {t' : Fin T.horizon // t'.val ≤ (T.stage n).val}) = τ := Subtype.ext hst
  simp only [hle, ↓reduceDIte, hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : (hdrDemandTHEquiv T nI nJ μ (T.stage n)) ⟨τ, i⟩ j = μ (T.stage n) τ j i := by
    rfl
  rw [hcoeff, StageRandomData.xiHistory_def, hdrDemandData_xi]

/-- `H.evalHDRDemandT μ` equals `evalLDRT H.hdrDemandData (hdrDemandTEquiv T nI nJ μ)`. -/
theorem evalHDRDemandT_eq_evalLDRT (H : HDRProgram N T nI nJ nL)
    (μ : HDRDemandTParam T.horizon nI nJ) :
    H.evalHDRDemandT μ = evalLDRT H.hdrDemandData (hdrDemandTEquiv T nI nJ μ) := by
  ext n j
  simp only [evalHDRDemandT_def, evalLDRT_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, hdrDemandData_xi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : (hdrDemandTEquiv T nI nJ μ (T.stage n)) i j = μ (T.stage n) j i := by rfl
  rw [hcoeff]

/-- `evalHDRDemandM M H μ` equals `evalLDRM M H.hdrDemandData (hdrDemandMEquiv M nI nJ μ)`. -/
theorem evalHDRDemandM_eq_evalLDRM {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL) (μ : HDRDemandMParam M nI nJ) :
    evalHDRDemandM M H μ = evalLDRM M H.hdrDemandData (hdrDemandMEquiv M nI nJ μ) := by
  ext n j
  simp only [evalHDRDemandM_def, evalLDRM_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, hdrDemandData_xi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : (hdrDemandMEquiv M nI nJ μ (M.maAgg.phi n)) i j =
      μ (M.maAgg.phi n) j i := by rfl
  rw [hcoeff]

/-- Domain `2SLDR` optimal root value for `(HDR^A)` under linear inventory rule `xInvOfμ`. -/
noncomputable def hdrLDRVal (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ) : EReal :=
  (H.toReducedAggMSILP agg).ldrRootVal (unitStageAgg T) xInvOfμ

/-- Definitional unfolding of `hdrLDRVal`. -/
theorem hdrLDRVal_def (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ) :
    H.hdrLDRVal agg xInvOfμ =
      (H.toReducedAggMSILP agg).ldrRootVal (unitStageAgg T) xInvOfμ := by rfl

/-- Every `2SLDR` optimal value upper-bounds the repaired `(HDR^A)` optimal value
`H.repairedHDRAggVal agg`. -/
theorem repairedHDRAggVal_le_hdrLDRVal (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ) :
    H.repairedHDRAggVal agg ≤ H.hdrLDRVal agg xInvOfμ := by
  rw [H.hdrLDRVal_def, ← H.toReducedAggMSILP_aggRootVal_eq_repairedHDRAggVal agg]
  exact (H.toReducedAggMSILP agg).aggRootVal_le_ldrRootVal (unitStageAgg T) xInvOfμ

/-- Optimal value equality between domain `HDRDemandTH` and canonical `LDR-TH`. -/
theorem hdrLDRVal_th_eq_ldrTH (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    H.hdrLDRVal agg (H.evalHDRDemandTH) =
      H.hdrLDRVal agg (evalLDRTH H.hdrDemandData) := by
  refine le_antisymm ?_ ?_
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg T) _ _ fun μL ↦
      ⟨(hdrDemandTHEquiv T nI nJ).symm μL, by
        rw [H.evalHDRDemandTH_eq_evalLDRTH, LinearEquiv.apply_symm_apply]⟩
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg T) _ _ fun μH ↦
      ⟨hdrDemandTHEquiv T nI nJ μH, (H.evalHDRDemandTH_eq_evalLDRTH μH).symm⟩

/-- Optimal value equality between domain `HDRDemandT` and canonical `LDR-T`. -/
theorem hdrLDRVal_t_eq_ldrT (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    H.hdrLDRVal agg (H.evalHDRDemandT) =
      H.hdrLDRVal agg (evalLDRT H.hdrDemandData) := by
  refine le_antisymm ?_ ?_
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg T) _ _ fun μL ↦
      ⟨(hdrDemandTEquiv T nI nJ).symm μL, by
        rw [H.evalHDRDemandT_eq_evalLDRT, LinearEquiv.apply_symm_apply]⟩
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg T) _ _ fun μT ↦
      ⟨hdrDemandTEquiv T nI nJ μT, (H.evalHDRDemandT_eq_evalLDRT μT).symm⟩

/-- Optimal value equality between domain `HDRDemandM` and canonical `LDR-M`. -/
theorem hdrLDRVal_m_eq_ldrM {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL) (agg : StageAggregation M.tree) :
    H.hdrLDRVal agg (evalHDRDemandM M H) =
      H.hdrLDRVal agg (evalLDRM M H.hdrDemandData) := by
  refine le_antisymm ?_ ?_
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg M.tree) _ _ fun μL ↦
      ⟨(hdrDemandMEquiv M nI nJ).symm μL, by
        rw [H.evalHDRDemandM_eq_evalLDRM, LinearEquiv.apply_symm_apply]⟩
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg M.tree) _ _ fun μM ↦
      ⟨hdrDemandMEquiv M nI nJ μM, (H.evalHDRDemandM_eq_evalLDRM M μM).symm⟩

/-- Domain Table 2 dominance: `HDRDemandTH` is at least as good as `HDRDemandT`. -/
theorem hdrLDRTH_le_hdrLDRT (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    H.hdrLDRVal agg (H.evalHDRDemandTH) ≤ H.hdrLDRVal agg (H.evalHDRDemandT) := by
  rw [H.hdrLDRVal_th_eq_ldrTH, H.hdrLDRVal_t_eq_ldrT]
  exact (H.toReducedAggMSILP agg).ldrTH_le_ldrT (unitStageAgg T) H.hdrDemandData

/-- Domain Table 2 dominance: `HDRDemandM` is at least as good as `HDRDemandT`. -/
theorem hdrLDRM_le_hdrLDRT {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL) (agg : StageAggregation M.tree) :
    H.hdrLDRVal agg (evalHDRDemandM M H) ≤ H.hdrLDRVal agg (H.evalHDRDemandT) := by
  rw [H.hdrLDRVal_m_eq_ldrM M, H.hdrLDRVal_t_eq_ldrT]
  exact (H.toReducedAggMSILP agg).ldrM_le_ldrT M (unitStageAgg M.tree) H.hdrDemandData

end InventoryLDR

/-! ### 3. Printed `LDR-TH` Collapse Erratum (`sec-application.tex`, lines 101–102) -/

section PrintedCollapse

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Printed `LDR-TH` inventory formula (`sec-application.tex` line 101), summing $\mu_{t(n') t j i}
d_{ni}$ with $d_{ni}$ instead of $d_{n'i}$. -/
def evalPrintedHDRDemandTH (H : HDRProgram N T nI nJ nL) (μ : HDRDemandTHParam T nI nJ)
    (n : N) (j : Fin nJ) : ℝ :=
  ∑ n' ∈ T.pathNodes n,
    if h : (T.stage n').val ≤ (T.stage n).val then
      ∑ i : Fin nI, μ (T.stage n) ⟨T.stage n', h⟩ j i * H.demand n i
    else 0

/-- Definitional unfolding of `evalPrintedHDRDemandTH`. -/
theorem evalPrintedHDRDemandTH_def (H : HDRProgram N T nI nJ nL)
    (μ : HDRDemandTHParam T nI nJ) (n : N) (j : Fin nJ) :
    H.evalPrintedHDRDemandTH μ n j =
      ∑ n' ∈ T.pathNodes n,
        if h : (T.stage n').val ≤ (T.stage n).val then
          ∑ i : Fin nI, μ (T.stage n) ⟨T.stage n', h⟩ j i * H.demand n i
        else 0 := by rfl

/-- Collapsing `HDRDemandTHParam` by summing over historical indices `t' ≤ t` turns
`evalPrintedHDRDemandTH` into `evalHDRDemandT`. -/
theorem evalPrintedHDRDemandTH_eq_evalHDRDemandT (H : HDRProgram N T nI nJ nL)
    (μ : HDRDemandTHParam T nI nJ) :
    H.evalPrintedHDRDemandTH μ =
      H.evalHDRDemandT (fun t ↦ Matrix.of fun j i ↦
        ∑ τ : {τ : Fin T.horizon // τ.val ≤ t.val}, μ t τ j i) := by
  ext n j
  simp only [evalPrintedHDRDemandTH_def, evalHDRDemandT_def, Matrix.of_apply]
  have hpath : ∑ n' ∈ T.pathNodes n,
        (if h : (T.stage n').val ≤ (T.stage n).val then
          ∑ i : Fin nI, μ (T.stage n) ⟨T.stage n', h⟩ j i * H.demand n i
        else 0) =
      ∑ τ : {τ : Fin T.horizon // τ.val ≤ (T.stage n).val},
        ∑ i : Fin nI, μ (T.stage n) τ j i * H.demand n i := by
    refine (Finset.sum_bij (fun τ _ ↦ T.ancAt n τ.1.val)
      (fun τ _ ↦ T.mem_pathNodes.mpr ⟨by rw [T.stage_ancAt τ.2]; exact τ.2,
        by rw [T.stage_ancAt τ.2]⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Subtype.ext (Fin.ext (by
        have hst := congrArg (fun m ↦ (T.stage m).val) hEq
        rwa [T.stage_ancAt τ₁.2, T.stage_ancAt τ₂.2] at hst)))
      (fun n' hn' ↦ ⟨⟨T.stage n', (T.mem_pathNodes.mp hn').1⟩, Finset.mem_univ _,
        (T.mem_pathNodes.mp hn').2⟩)
      fun τ _ ↦ ?_).symm
    have hle : (T.stage (T.ancAt n τ.1.val)).val ≤ (T.stage n).val := by
      rw [T.stage_ancAt τ.2]; exact τ.2
    have hst : T.stage (T.ancAt n τ.1.val) = τ.1 := Fin.ext (T.stage_ancAt τ.2)
    have hsub : (⟨T.stage (T.ancAt n τ.1.val), hle⟩ :
        {t' : Fin T.horizon // t'.val ≤ (T.stage n).val}) = τ := Subtype.ext hst
    simp only [hle, ↓reduceDIte, hsub]
  rw [hpath, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact collapse theorem for Erratum 8: replacing $d_{n'i}$ by $d_{ni}$ in `LDR-TH`
forces the optimal `2SLDR` value `H.hdrLDRVal agg H.evalPrintedHDRDemandTH` to equal
`H.hdrLDRVal agg H.evalHDRDemandT` for every HDR instance `H` and aggregation `agg`. -/
theorem printedHDRDemandTH_ldrRootVal_eq_ldrT (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) :
    H.hdrLDRVal agg (H.evalPrintedHDRDemandTH) = H.hdrLDRVal agg (H.evalHDRDemandT) := by
  refine le_antisymm ?_ ?_
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg T) _ _ fun μT ↦
      ⟨fun t t' ↦ if t'.1 = t then μT t else 0, by
        ext n j
        rw [H.evalPrintedHDRDemandTH_eq_evalHDRDemandT, evalHDRDemandT_def, evalHDRDemandT_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨T.stage n, le_rfl⟩]
        · simp
        · intro τ _ hne
          have hval : τ.1 ≠ T.stage n := fun h ↦ hne (Subtype.ext h)
          simp [hval]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
  · exact (H.toReducedAggMSILP agg).ldrRootVal_mono_map (unitStageAgg T) _ _ fun μTH ↦
      ⟨fun t ↦ Matrix.of fun j i ↦
          ∑ τ : {τ : Fin T.horizon // τ.val ≤ t.val}, μTH t τ j i,
        (H.evalPrintedHDRDemandTH_eq_evalHDRDemandT μTH).symm⟩

end PrintedCollapse

end HDRProgram

private lemma liftAggZToUnit_const {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N}
    {nL : ℕ} (agg : StageAggregation T) (zA : agg.VarIdx → Fin nL → ℤ)
    (idx₁ idx₂ : (unitStageAgg T).VarIdx) :
    HDRProgram.liftAggZToUnit agg zA idx₁ = HDRProgram.liftAggZToUnit agg zA idx₂ := by
  rw [← HDRProgram.packAggZ_unpackAggZ agg (HDRProgram.liftAggZToUnit agg zA idx₁),
    ← HDRProgram.packAggZ_unpackAggZ agg (HDRProgram.liftAggZToUnit agg zA idx₂),
    HDRProgram.unpackAggZ_liftAggZToUnit, HDRProgram.unpackAggZ_liftAggZToUnit]

private noncomputable def hdrDiamondTree : ScenarioTree (Fin 5) where
  horizon := 3
  horizon_pos := by decide
  root := 0
  stage n := if n = 0 then ⟨0, by decide⟩
    else if n = 1 ∨ n = 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  parent n := if n = 3 then 1 else if n = 4 then 2 else 0
  prob n := if n = 0 then 1 else (1 / 2 : ℝ)
  stage_root := rfl
  eq_root_of_stage_zero := fun n hn ↦ by fin_cases n <;> simp_all
  parent_root := rfl
  stage_parent := fun n hn ↦ by fin_cases n <;> simp_all
  prob_pos := fun n ↦ by fin_cases n <;> norm_num
  prob_root := by norm_num
  prob_eq_sum_children := fun n hlt ↦ by
    (fin_cases n <;> simp [Finset.sum_filter, Fin.sum_univ_five] at hlt ⊢); norm_num

private noncomputable def hdrDiamondMarkovTree : MarkovScenarioTree (Fin 5) 1 where
  tree := hdrDiamondTree
  mcState n _ := if n = 2 then 1 else 0
  history_inj := fun n n' hst hhist ↦ by
    have hcur := congrFun (hhist (hdrDiamondTree.stage n).val le_rfl) 0
    rw [hdrDiamondTree.ancAt_stage_eq_self, congrArg Fin.val hst,
      hdrDiamondTree.ancAt_stage_eq_self] at hcur
    by_cases h2 : (hdrDiamondTree.stage n).val = 2
    · have hp := congrFun (hhist 1 (by omega)) 0
      fin_cases n <;> fin_cases n' <;> simp_all [hdrDiamondTree, ScenarioTree.ancAt_def]
    · fin_cases n <;> fin_cases n' <;> simp_all [hdrDiamondTree]
  markov_children_state := fun n₁ n₂ n₁' hst hmc hn₁' ↦ by
    have hlt := hdrDiamondTree.stage_lt_horizon_of_mem_children hn₁'
    have hmc0 := congrFun hmc 0
    have heq : n₁ = n₂ := by fin_cases n₁ <;> fin_cases n₂ <;> simp_all [hdrDiamondTree]
    subst heq; exact ⟨n₁', hn₁', rfl⟩
  markov_transProb := fun n₁ n₂ n₁' n₂' hst hmc hn₁' hn₂' _ ↦ by
    have hlt₁ := hdrDiamondTree.stage_lt_horizon_of_mem_children hn₁'
    have hmc0 := congrFun hmc 0
    have heq : n₁ = n₂ := by fin_cases n₁ <;> fin_cases n₂ <;> simp_all [hdrDiamondTree]
    subst heq
    obtain ⟨hne₁, _⟩ := hdrDiamondTree.mem_children.mp hn₁'
    obtain ⟨hne₂, _⟩ := hdrDiamondTree.mem_children.mp hn₂'
    rw [ScenarioTree.transProb_apply, ScenarioTree.transProb_apply]
    dsimp [hdrDiamondTree] at hne₁ hne₂ ⊢; simp [hne₁, hne₂]

/-- Strict separation witness for Erratum 8 (`sec-application.tex` lines 101–102): on a nonnegative
3-stage `MarkovScenarioTree` HDR instance with demand `(1, 0, 2, 1, 1)`, repaired `LDR-TH` achieves
`0` cost by carrying inventory through node `1` using root demand $d_0 = 1$, whereas printed
`LDR-TH` collapses to `LDR-T`, forces $x^I_1(\mu) = \mu_1 d_1 = 0$, and incurs cost at least `5`. -/
theorem exists_repairedHDRDemandTH_lt_printed :
    ∃ (M : MarkovScenarioTree (Fin 5) 1) (H : HDRProgram (Fin 5) M.tree 1 1 1),
      0 ≤ H.initCap ∧ 0 ≤ H.initInv ∧ (∀ j ℓ, 0 ≤ H.capInc j ℓ) ∧
      (∀ n i, 0 ≤ H.demand n i) ∧ 0 ≤ H.invCost ∧ 0 ≤ H.modCost ∧ 0 ≤ H.shortageCost ∧
      (∀ n, 0 ≤ H.prodCost n) ∧ (∀ n i j, 0 ≤ H.transCost n i j) ∧
      H.hdrLDRVal M.fhAgg (H.evalHDRDemandTH) <
        H.hdrLDRVal M.fhAgg (H.evalPrintedHDRDemandTH) := by
  let M := hdrDiamondMarkovTree
  let dem : Fin 5 → Fin 1 → ℝ := fun n _ ↦
    if n = 0 then 1 else if n = 1 then 0 else if n = 2 then 2 else 1
  let H : HDRProgram (Fin 5) M.tree 1 1 1 :=
    { initCap := 0, initInv := 4, invCost := 0, modCost := 0, shortageCost := fun _ ↦ 10
      capInc := 0, demand := dem, prodCost := 0, transCost := 0 }
  refine ⟨M, H, fun _ ↦ le_rfl, fun _ ↦ by norm_num [H], fun _ _ ↦ le_rfl,
    fun n _ ↦ by fin_cases n <;> norm_num [H, dem], fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ by norm_num [H], fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
  let μTH : HDRDemandTHParam M.tree 1 1 := fun t τ ↦
    Matrix.of fun _ _ ↦
      if t.val = 0 then 3
      else if t.val = 1 then (if τ.1.val = 0 then 3 else -1)
      else (if τ.1.val = 0 then 2 else if τ.1.val = 1 then -1 else 0)
  have hth_eq : H.evalHDRDemandTH μTH = fun n _ ↦
      if n = 0 then 3 else if n = 1 then 3 else if n = 2 then 1 else if n = 3 then 2 else 0 := by
    have hp0 : M.tree.pathNodes 0 = {0} := by
      ext u; rw [ScenarioTree.mem_pathNodes]
      fin_cases u <;> simp [ScenarioTree.ancAt_def, M, hdrDiamondMarkovTree, hdrDiamondTree]
    have hp1 : M.tree.pathNodes 1 = {0, 1} := by
      ext u; rw [ScenarioTree.mem_pathNodes]
      fin_cases u <;> simp [ScenarioTree.ancAt_def, M, hdrDiamondMarkovTree, hdrDiamondTree]
    have hp2 : M.tree.pathNodes 2 = {0, 2} := by
      ext u; rw [ScenarioTree.mem_pathNodes]
      fin_cases u <;> simp [ScenarioTree.ancAt_def, M, hdrDiamondMarkovTree, hdrDiamondTree]
    have hp3 : M.tree.pathNodes 3 = {0, 1, 3} := by
      ext u; rw [ScenarioTree.mem_pathNodes]
      fin_cases u <;> simp [ScenarioTree.ancAt_def, M, hdrDiamondMarkovTree, hdrDiamondTree]
    have hp4 : M.tree.pathNodes 4 = {0, 2, 4} := by
      ext u; rw [ScenarioTree.mem_pathNodes]
      fin_cases u <;> simp [ScenarioTree.ancAt_def, M, hdrDiamondMarkovTree, hdrDiamondTree]
    ext n j
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    fin_cases n <;> dsimp only
    · change H.evalHDRDemandTH μTH 0 0 = _
      rw [H.evalHDRDemandTH_def, hp0, Finset.sum_singleton]
      simp [μTH, M, hdrDiamondMarkovTree, hdrDiamondTree, H, dem]
    · change H.evalHDRDemandTH μTH 1 0 = _
      rw [H.evalHDRDemandTH_def, hp1, Finset.sum_pair (by decide)]
      simp [μTH, M, hdrDiamondMarkovTree, hdrDiamondTree, H, dem]
    · change H.evalHDRDemandTH μTH 2 0 = _
      rw [H.evalHDRDemandTH_def, hp2, Finset.sum_pair (by decide)]
      simp [μTH, M, hdrDiamondMarkovTree, hdrDiamondTree, H, dem]; norm_num
    · change H.evalHDRDemandTH μTH 3 0 = _
      rw [H.evalHDRDemandTH_def, hp3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [μTH, M, hdrDiamondMarkovTree, hdrDiamondTree, H, dem]
    · change H.evalHDRDemandTH μTH 4 0 = _
      rw [H.evalHDRDemandTH_def, hp4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [μTH, M, hdrDiamondMarkovTree, hdrDiamondTree, H, dem]
  have hTH_le : H.hdrLDRVal M.fhAgg (H.evalHDRDemandTH) ≤ (0 : EReal) := by
    rw [H.hdrLDRVal_def, (H.toReducedAggMSILP M.fhAgg).ldrRootVal_eq_ldrExtensiveVal,
      MSILP.ldrExtensiveVal_def]
    let y : Fin 5 → Fin (1 + 1 * 1 + 1) → ℝ := fun n ↦
      let yv : ℝ := if n = 0 then 1 else if n = 1 then 0 else if n = 2 then 2 else 1
      packHDRLocal 0 (Matrix.of fun _ _ ↦ yv) 0
    refine sInf_le ⟨μTH, y, HDRProgram.liftAggZToUnit M.fhAgg 0, ?_, ?_⟩
    · rw [MSILP.isLDRExtensiveFeasible_def,
        H.toReducedAggMSILP_isLDRFirstStageFeasible_iff M.fhAgg,
        H.isRepairedHDRAggFirstStageFeasible_def]
      refine ⟨⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun _ ↦ by simp [y, H], fun j ↦ ?_,
          fun _ ↦ by simp [y], fun _ ↦ by norm_num [y],
          fun _ _ ↦ by simp [y]; split_ifs <;> norm_num,
          fun _ ↦ by simp, fun _ _ _ ↦ by simp,
          fun _ ↦ isBinaryVec_intVecToReal_iff.mpr fun _ ↦ by simp⟩,
          fun _ ↦ liftAggZToUnit_const _ 0 _ _, fun n _ j ↦ ?_⟩, fun n hn ↦ ?_⟩
      · fin_cases i; norm_num [y, H, dem, M, hdrDiamondMarkovTree, hdrDiamondTree]
      · fin_cases j; rw [hth_eq]; simp [y, H, M, hdrDiamondMarkovTree, hdrDiamondTree]; norm_num
      · fin_cases j; rw [hth_eq]; norm_num [M, hdrDiamondMarkovTree, hdrDiamondTree]
      · fin_cases j; rw [hth_eq]; fin_cases n <;> norm_num
      · rw [H.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff M.fhAgg _ hn]
        refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ by norm_num [y],
          fun _ ↦ by norm_num [y], fun _ _ ↦ ?_⟩
        · fin_cases i; fin_cases n <;> norm_num [y, H, dem]
        · fin_cases j; rw [hth_eq]; fin_cases n
          · exact absurd rfl hn
          all_goals simp [y, M, hdrDiamondMarkovTree, hdrDiamondTree]
          all_goals norm_num
        · fin_cases j; simp [y, H]
        · fin_cases n <;> norm_num [y]
    · rw [MSILP.aggExtensiveObj_def]
      have h0 : ∀ n : Fin 5, (H.toReducedAggMSILP M.fhAgg).nodeStageCost n
          (H.evalHDRDemandTH μTH n) (y n)
          (HDRProgram.liftAggZToUnit M.fhAgg 0 ((unitStageAgg M.tree).phi n)) = 0 := fun n ↦ by
        rw [MSILP.nodeStageCost_def, H.toReducedAggMSILP_nodeContCost_eq M.fhAgg]
        have hc0 : (H.toReducedAggMSILP M.fhAgg).c n ⬝ᵥ
            intVecToReal (HDRProgram.liftAggZToUnit M.fhAgg 0 ((unitStageAgg M.tree).phi n)) =
            0 := by
          by_cases hr : n = M.tree.root
          · rw [hr, H.toReducedAggMSILP_rootModCost_eq]; simp [H]
          · rw [H.toReducedAggMSILP_c_of_ne_root _ hr, zero_dotProduct]
        rw [hc0, H.hdrNodeContCost_def]
        simp [H, y]
      simp [h0]
  have hPr_ge : (5 : EReal) ≤ H.hdrLDRVal M.fhAgg (H.evalPrintedHDRDemandTH) := by
    rw [H.printedHDRDemandTH_ldrRootVal_eq_ldrT, H.hdrLDRVal_def,
      (H.toReducedAggMSILP M.fhAgg).ldrRootVal_eq_ldrExtensiveVal, MSILP.ldrExtensiveVal_def]
    refine le_sInf ?_; rintro _ ⟨μT, y, zA, hfeas, rfl⟩
    rw [MSILP.isLDRExtensiveFeasible_def, H.toReducedAggMSILP_isLDRFirstStageFeasible_iff,
      H.isRepairedHDRAggFirstStageFeasible_def] at hfeas
    obtain ⟨⟨hfs, _, hx_nn⟩, hnodes⟩ := hfeas
    have hx1 : H.evalHDRDemandT μT 1 0 = 0 := by
      simp [H.evalHDRDemandT_def, H, dem]
    have hnode3 := (H.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff M.fhAgg
      (H.evalHDRDemandT) (by decide : (3 : Fin 5) ≠ M.tree.root) μT _ (y 3)).mp
      (hnodes 3 (by decide))
    obtain ⟨hd3, hi3, hp3, hv3_nn, hw3_nn, hy3_nn⟩ := hnode3
    have hv3_le : unpackHDRProd (y 3) 0 ≤ 0 := by
      have := hp3 0
      simpa [H, Matrix.mulVec, dotProduct] using this
    have hv3_zero : unpackHDRProd (y 3) 0 = 0 := le_antisymm hv3_le (hv3_nn 0)
    have hinv3 : H.evalHDRDemandT μT 3 0 = 0 - unpackHDRTrans (y 3) 0 0 + 0 := by
      have := hi3 0
      rw [show M.tree.parent 3 = 1 from rfl, hx1, hv3_zero, Fin.sum_univ_one] at this
      exact this
    have hx3_nn : 0 ≤ H.evalHDRDemandT μT 3 0 := hx_nn 3 (by decide) 0
    have hy3_nonneg : 0 ≤ unpackHDRTrans (y 3) 0 0 := hy3_nn 0 0
    have hy3_zero : unpackHDRTrans (y 3) 0 0 = 0 := by linarith
    have hw3_ge : 1 ≤ unpackHDRShort (y 3) 0 := by
      have := hd3 0
      simpa [H, dem, hy3_zero] using this
    have hw_nn : ∀ n : Fin 5, 0 ≤ unpackHDRShort (y n) 0 := fun n ↦ by
      by_cases hn : n = M.tree.root
      · subst hn; exact hfs.2.2.2.2.2.1 0
      · exact ((H.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff M.fhAgg
          (H.evalHDRDemandT) hn μT _ (y n)).mp (hnodes n hn)).2.2.2.2.1 0
    have hobj : (5 : ℝ) ≤ (H.toReducedAggMSILP M.fhAgg).aggExtensiveObj (unitStageAgg M.tree)
        ⟨H.evalHDRDemandT μT, y, zA⟩ := by
      rw [MSILP.aggExtensiveObj_def, Fin.sum_univ_five]
      have hterm : ∀ n : Fin 5, (H.toReducedAggMSILP M.fhAgg).nodeStageCost n
          (H.evalHDRDemandT μT n) (y n) (zA ((unitStageAgg M.tree).phi n)) =
          10 * unpackHDRShort (y n) 0 := fun n ↦ by
        rw [MSILP.nodeStageCost_def, H.toReducedAggMSILP_nodeContCost_eq M.fhAgg,
          H.hdrNodeContCost_def]
        have hc : (H.toReducedAggMSILP M.fhAgg).c n ⬝ᵥ
            intVecToReal (zA ((unitStageAgg M.tree).phi n)) = 0 := by
          by_cases hr : n = M.tree.root
          · rw [hr, H.toReducedAggMSILP_rootModCost_eq]; simp [H]
          · rw [H.toReducedAggMSILP_c_of_ne_root _ hr, zero_dotProduct]
        rw [hc]
        simp [H]
      simp only [hterm]
      have hp0 : M.tree.prob 0 = 1 := rfl
      have hp1 : M.tree.prob 1 = 1 / 2 := rfl
      have hp2 : M.tree.prob 2 = 1 / 2 := rfl
      have hp3 : M.tree.prob 3 = 1 / 2 := rfl
      have hp4 : M.tree.prob 4 = 1 / 2 := rfl
      rw [hp0, hp1, hp2, hp3, hp4]
      linarith [hw_nn 0, hw_nn 1, hw_nn 2, hw_nn 4]
    exact EReal.coe_le_coe_iff.mpr hobj
  exact lt_of_le_of_lt hTH_le (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hPr_ge)

/-! ### 4. Loss of Relatively Complete Recourse and Farkas Cuts (`Section 4.3`) -/

namespace HDRProgram

section LossOfRelativelyCompleteRecourse

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Whenever an LDR coefficient `μ` yields a negative inventory state $x^I_n(\mu)_j < 0$ at
some non-root node `n` (e.g., from a negative entry $\mu < 0$ under positive demand, as noted in
`sec-application.tex` line 107), `(μ, yR, zU)` is infeasible in first-stage `(P^L)`. -/
theorem not_isLDRFirstStageFeasible_of_neg_inv (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    {yR : Fin (nJ + nI * nJ + nI) → ℝ} {μ : Param}
    {zU : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ}
    {n : N} (hn : n ≠ T.root) {j : Fin nJ} (hneg : xInvOfμ μ n j < 0) :
    ¬ (H.toReducedAggMSILP agg).IsLDRFirstStageFeasible (unitStageAgg T) xInvOfμ yR μ zU := by
  intro hfs
  have hnn := ((H.toReducedAggMSILP_isLDRFirstStageFeasible_iff agg xInvOfμ yR μ zU).mp
    hfs).2.2 n hn j
  linarith

/-- Any single-entry negative `LDR-T` coefficient $\mu_t < 0$ on a positive-demand shelter `i`
produces a negative inventory value (`sec-application.tex` line 107) violating first-stage `(P^L)`
feasibility. -/
theorem exists_negative_ldr_coeff_causes_negative_inv (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {n : N} (hn : n ≠ T.root) {i : Fin nI}
    (hDemPos : 0 < H.demand n i) (j : Fin nJ)
    (yR : Fin (nJ + nI * nJ + nI) → ℝ)
    (zU : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ) :
    let μ : HDRDemandTParam T.horizon nI nJ := fun t ↦
      Matrix.of fun j' i' ↦ if t = T.stage n ∧ j' = j ∧ i' = i then (-1 : ℝ) else 0
    H.evalHDRDemandT μ n j < 0 ∧
      ¬ (H.toReducedAggMSILP agg).IsLDRFirstStageFeasible (unitStageAgg T)
        (H.evalHDRDemandT) yR μ zU := by
  intro μ
  have hneg : H.evalHDRDemandT μ n j = -H.demand n i := by
    rw [H.evalHDRDemandT_def, Finset.sum_eq_single i]
    · simp [μ]
    · intro i' _ hne; simp [μ, hne]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hlt : H.evalHDRDemandT μ n j < 0 := by linarith
  exact ⟨hlt, H.not_isLDRFirstStageFeasible_of_neg_inv agg (H.evalHDRDemandT) hn hlt⟩

/-- Closed-form excess-inventory-growth infeasibility criterion ("for this and other cases",
`sec-application.tex` line 107): whenever prescribed inventory growth
$x^I_n(\mu)_j - x^I_{a(n)}(\mu)_j$ exceeds available capacity $C_j + \sum_{n' \in \mathcal{P}(n)
\setminus \{n\}} (K z^A_{n'})_j$, the node-`n` `2SLDR` subproblem is infeasible (`ldrNodeVal = ⊤`).
-/
theorem hdr_ldrNodeVal_eq_top_of_excess_inv_growth (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    {n : N} (hn : n ≠ T.root) (μ : Param)
    (zUReal : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℝ) {j : Fin nJ}
    (hExcess : H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ unpackAggZ agg (zUReal ((unitStageAgg T).phi n)) (agg.phi n')) j <
      xInvOfμ μ n j - xInvOfμ μ (T.parent n) j) :
    (H.toReducedAggMSILP agg).ldrNodeVal (unitStageAgg T) xInvOfμ n μ zUReal = ⊤ := by
  rw [H.toReducedAggMSILP_ldrNodeVal_eq agg xInvOfμ hn μ zUReal]
  have hemp : { val : ℝ | ∃ (vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ),
      (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
      (∀ j, xInvOfμ μ n j = xInvOfμ μ (T.parent n) j - (∑ i, yN i j) + vN j) ∧
      (∀ j, vN j ≤ H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ unpackAggZ agg (zUReal ((unitStageAgg T).phi n)) (agg.phi n')) j) ∧
      (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) ∧
      val = H.prodCost n ⬝ᵥ vN + (∑ i, ∑ j, H.transCost n i j * yN i j) +
        H.shortageCost ⬝ᵥ wN } = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro val ⟨vN, yN, wN, _, hi, hp, _, _, hy, _⟩
    have hy_nn : 0 ≤ ∑ i : Fin nI, yN i j := Finset.sum_nonneg fun i _ ↦ hy i j
    linarith [hi j, hp j]
  rw [hemp, Set.image_empty, sInf_empty]

/-- Necessary linear feasibility cut at node `n` for `(H.toReducedAggMSILP agg)` under `2SLDR`:
if the node-`n` subproblem is feasible, then every DC `j` satisfies
$x^I_n(\mu)_j - x^I_{a(n)}(\mu)_j \le C_j + \sum_{n' \in \mathcal{P}(n) \setminus \{n\}}
(K z^A_{n'})_j$. -/
theorem hdr_ldrNode_feasible_inv_growth_le (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    {n : N} (hn : n ≠ T.root) {μ : Param}
    {zUReal : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℝ}
    (hFeas : (H.toReducedAggMSILP agg).ldrNodeVal (unitStageAgg T) xInvOfμ n μ zUReal ≠ ⊤)
    (j : Fin nJ) :
    xInvOfμ μ n j - xInvOfμ μ (T.parent n) j ≤
      H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ unpackAggZ agg (zUReal ((unitStageAgg T).phi n)) (agg.phi n')) j := by
  by_contra hlt; push Not at hlt
  exact hFeas (H.hdr_ldrNodeVal_eq_top_of_excess_inv_growth agg xInvOfμ hn μ zUReal hlt)

end LossOfRelativelyCompleteRecourse

end HDRProgram

/-- Loss of relatively complete recourse under `2SLDR` (`sec-application.tex` line 107): an
explicit nonnegative `(HDR)` instance whose multi-stage problem has relatively complete recourse
(`exists_nodeContinuation` and `exists_hdrPolicy_of_modality` hold, and `hdrNestedRootVal` /
`repairedHDRAggVal` are finite), yet admits a nonnegative first-stage-feasible `2SLDR` tuple
`(yR, μ, zU)` whose child subproblem is infeasible (`ldrNodeVal = ⊤`) and produces a valid Farkas
dual ray violating `ldrNodeRHS ⬝ᵥ w ≤ 0`. -/
theorem exists_hdr_ldr_loss_of_relatively_complete_recourse :
    ∃ (M : MarkovScenarioTree (Fin 3) 1) (H : HDRProgram (Fin 3) M.tree 1 1 1)
      (yR : Fin (1 + 1 * 1 + 1) → ℝ) (μ : HDRDemandTParam M.tree.horizon 1 1)
      (zU : (unitStageAgg M.tree).VarIdx → Fin (1 * M.fhAgg.totalGroups) → ℤ),
      (0 ≤ H.initCap ∧ 0 ≤ H.initInv ∧ (∀ j ℓ, 0 ≤ H.capInc j ℓ) ∧
        (∀ n i, 0 ≤ H.demand n i) ∧ 0 ≤ H.invCost ∧ 0 ≤ H.modCost ∧ 0 ≤ H.shortageCost ∧
        (∀ n, 0 ≤ H.prodCost n) ∧ (∀ n i j, 0 ≤ H.transCost n i j)) ∧
      H.hdrNestedRootVal ≠ ⊤ ∧
      H.repairedHDRAggVal M.fhAgg ≠ ⊤ ∧
      (∀ (n : Fin 3) (xIP xCP : Fin 1 → ℝ) (zP : Fin 1 → ℤ),
        0 ≤ xIP → 0 ≤ xCP → Optimization.IsBinaryVec (intVecToReal zP) →
        ∑ ℓ, (zP ℓ : ℝ) ≤ 1 →
        ∃ xIN xCN vN yN wN zN, H.IsHDRNodeFeasible n xIP xCP zP xIN xCN vN yN wN zN) ∧
      (∀ i t j, 0 ≤ μ t j i) ∧
      (H.toReducedAggMSILP M.fhAgg).IsLDRFirstStageFeasible (unitStageAgg M.tree)
        (H.evalHDRDemandT) yR μ zU ∧
      (H.toReducedAggMSILP M.fhAgg).ldrNodeVal (unitStageAgg M.tree)
        (H.evalHDRDemandT) 1 μ (fun idx ↦ intVecToReal (zU idx)) = ⊤ ∧
      ∃ w : Fin ((H.toReducedAggMSILP M.fhAgg).mAll 1) → ℝ,
        0 ≤ w ∧ ((H.toReducedAggMSILP M.fhAgg).E 1)ᵀ *ᵥ w = 0 ∧
        0 < (H.toReducedAggMSILP M.fhAgg).ldrNodeRHS (unitStageAgg M.tree)
          (H.evalHDRDemandT) 1 μ (fun idx ↦ intVecToReal (zU idx)) ⬝ᵥ w := by
  let M := twoStageMarkovTree
  let H : HDRProgram (Fin 3) M.tree 1 1 1 :=
    { initCap := 0, initInv := 0, invCost := 0, modCost := 0, shortageCost := fun _ ↦ 1
      capInc := 0, demand := fun _ _ ↦ 1, prodCost := 0, transCost := 0 }
  let yR : Fin (1 + 1 * 1 + 1) → ℝ := packHDRLocal 0 0 (fun _ ↦ 1)
  let μ : HDRDemandTParam M.tree.horizon 1 1 := fun t ↦
    if t.val = 0 then 0 else Matrix.of fun _ _ ↦ 1
  have hμ_nn : ∀ i t j, 0 ≤ μ t j i := fun i t j ↦ by
    dsimp only [μ]; split_ifs <;> simp
  let z0 : (unitStageAgg M.tree).VarIdx → Fin (1 * M.fhAgg.totalGroups) → ℤ :=
    HDRProgram.liftAggZToUnit M.fhAgg 0
  have hfs : (H.toReducedAggMSILP M.fhAgg).IsLDRFirstStageFeasible (unitStageAgg M.tree)
      (H.evalHDRDemandT) yR μ z0 := by
    rw [H.toReducedAggMSILP_isLDRFirstStageFeasible_iff M.fhAgg,
      H.isRepairedHDRAggFirstStageFeasible_def]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun _ ↦ by simp [yR, H],
        fun _ ↦ by simp [H.evalHDRDemandT_def, μ], fun _ ↦ by simp [yR],
        fun _ ↦ by norm_num [yR], fun _ _ ↦ by norm_num [yR],
        fun _ ↦ by simp [z0], fun _ _ _ ↦ by simp [z0],
        fun _ ↦ isBinaryVec_intVecToReal_iff.mpr fun _ ↦ by simp [z0]⟩,
        fun _ ↦ liftAggZToUnit_const _ 0 _ _, fun n hn j ↦ ?_⟩
    · fin_cases i; norm_num [yR, H]
    · fin_cases j; simp [H.evalHDRDemandT_def, μ, yR, H]
    · fin_cases j
      simp only [H.evalHDRDemandT_def, Fin.sum_univ_one]
      have hne0 : (M.tree.stage n).val ≠ 0 := fun h0 ↦
        hn (M.tree.stage_val_eq_zero_iff.mp h0)
      simp [μ, hne0, H]
  have htop : (H.toReducedAggMSILP M.fhAgg).ldrNodeVal (unitStageAgg M.tree)
      (H.evalHDRDemandT) 1 μ (fun idx ↦ intVecToReal (z0 idx)) = ⊤ := by
    refine H.hdr_ldrNodeVal_eq_top_of_excess_inv_growth M.fhAgg (H.evalHDRDemandT)
      (by decide : (1 : Fin 3) ≠ M.tree.root) μ _ (j := 0) ?_
    have hp1 : M.tree.parent 1 = 0 := rfl
    have h0 : H.evalHDRDemandT μ 0 0 = 0 := by
      have hst0 : (M.tree.stage 0).val = 0 := rfl
      simp [H.evalHDRDemandT_def, μ, hst0]
    have h1 : H.evalHDRDemandT μ 1 0 = 1 := by
      have hst : (M.tree.stage 1).val = 1 := rfl
      simp [H.evalHDRDemandT_def, μ, hst, H]
    simp [H, hp1, h0, h1]
  have hRay := ((H.toReducedAggMSILP M.fhAgg).ldrNodeVal_eq_top_iff_exists_farkas_ray
    (unitStageAgg M.tree) (H.evalHDRDemandT) 1 μ
    (fun idx ↦ intVecToReal (z0 idx))).mp htop
  refine ⟨M, H, yR, μ, z0,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num [H],
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ by norm_num [H], fun _ _ ↦ le_rfl,
      fun _ _ _ ↦ le_rfl⟩,
    H.hdrNestedRootVal_ne_top (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ by norm_num [H]),
    (by
      rw [H.repairedHDRAggVal_eq_aggRootVal]
      exact H.aggRootVal_ne_top (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        (fun _ _ ↦ by norm_num [H]) M.fhAgg),
    fun n xIP xCP zP hxI hxC hzB hzS ↦ H.exists_nodeContinuation n (fun _ ↦ by norm_num [H])
      (fun _ _ ↦ le_rfl) hxI hxC hzB hzS,
    hμ_nn, hfs, htop, hRay⟩

/-! ### 5. Multi-Stage `hurricaneMarkovTree` Intended-Domain Joint Non-Vacuity -/

/-- Horizontal transition probability matrix on a width-`2` hurricane grid with movement weights
`(1, 2, 1)`. -/
noncomputable def studyXMovePx : Matrix (Fin 2) (Fin 2) ℝ :=
  hurricaneXMoveMatrix 2 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1)

theorem studyXMovePx_def :
    studyXMovePx = hurricaneXMoveMatrix 2 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) := by rfl

/-- `studyXMovePx` is row-stochastic. -/
theorem studyXMovePx_mem_rowStochastic :
    studyXMovePx ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  hurricaneXMoveMatrix_mem_rowStochastic 2 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Canonical 3-stage $2 \times 3$ hurricane Markov scenario tree (`s = 3`, horizon `3`) starting
at sea cell `(0, 0)` with intensity level `2` and moving upward to landfall at `y = 2`. -/
noncomputable def hurricaneStudyMarkovTree :
    MarkovScenarioTree (HurricaneNode 3 (by decide) studyXMovePx 0 ⟨2, by decide⟩) 3 :=
  hurricaneMarkovTree 3 (by decide) studyXMovePx studyXMovePx_mem_rowStochastic 0 ⟨2, by decide⟩

theorem hurricaneStudyMarkovTree_def :
    hurricaneStudyMarkovTree =
      hurricaneMarkovTree 3 (by decide) studyXMovePx studyXMovePx_mem_rowStochastic 0
        ⟨2, by decide⟩ := by rfl

/-- Genuine multi-stage `HDRProgram` instantiated directly on `hurricaneStudyMarkovTree` using
`hurricaneShelterDemand` ($\delta^{\max} = 150$, $d^{\max} = 1000$), `initialCellCapacity` ($20\%$
of $d^{\max}$), and `modalityCapIncrement` for `ModalityTier.type1` across all $8$
`ContingencyModality 2` options. -/
noncomputable def hurricaneHDRProgram :
    HDRProgram (HurricaneNode 3 (by decide) studyXMovePx 0 ⟨2, by decide⟩)
      hurricaneStudyMarkovTree.tree 2 2 (4 * 2) where
  initCap _ := initialCellCapacity 1000 (2 / 10 : ℝ)
  initInv _ := 0
  invCost _ := 1
  modCost _ := 50
  shortageCost _ := 100
  capInc := Matrix.of fun j ℓ ↦
    modalityCapIncrement .type1 (id : Fin 2 → Fin 2)
      (fun _ ↦ initialCellCapacity 1000 (2 / 10 : ℝ)) j
      ((contingencyModalityEquivFin (width := 2) (by decide)).symm ℓ)
  demand n i :=
    hurricaneShelterDemand 150 1000
      (hurricaneCellCenter 3 ((hurricaneCurPhase n).1, (hurricaneCurPhase n).2.1))
      (hurricaneCellCenter 3 (i, ⟨2, by decide⟩))
      (hurricaneCurPhase n).2.2
  prodCost _ _ := 2
  transCost _ i j :=
    1 + dist (hurricaneCellCenter 3 (j, ⟨2, by decide⟩))
      (hurricaneCellCenter 3 (i, ⟨2, by decide⟩))

private theorem toReducedAggMSILP_aggCostToGo_nonneg {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} {nI nJ nL : ℕ} (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) (hInvC : 0 ≤ H.invCost) (hShortC : 0 ≤ H.shortageCost)
    (hProdC : ∀ n, 0 ≤ H.prodCost n) (hTransC : ∀ n i j, 0 ≤ H.transCost n i j)
    {n : N} (hn : n ≠ T.root) (xPar : Fin nJ → ℝ)
    (zUReal : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℝ) :
    (0 : EReal) ≤ (H.toReducedAggMSILP agg).aggCostToGo (unitStageAgg T) n xPar zUReal := by
  suffices ∀ d : ℕ, ∀ m : N, m ≠ T.root → T.horizon - 1 - (T.stage m).val = d →
      ∀ xP : Fin nJ → ℝ,
        (0 : EReal) ≤ (H.toReducedAggMSILP agg).aggCostToGo (unitStageAgg T) m xP zUReal from
    this _ n hn rfl xPar
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm hd xP
    rw [MSILP.aggCostToGo_def]
    refine le_sInf ?_
    rintro _ ⟨xN, yN, hf, rfl⟩
    have hf' := (H.toReducedAggMSILP_isNodeContFeasible_iff agg hm xP xN _ _ yN).mp hf
    rw [H.isRepairedHDRAggNodeFeasible_def] at hf'
    obtain ⟨_, _, _, hxI, hv, hw, hy⟩ := hf'
    have hcont : 0 ≤ (H.toReducedAggMSILP agg).nodeContCost m xN yN := by
      rw [H.toReducedAggMSILP_nodeContCost_eq agg m, H.hdrNodeContCost_def]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg
        (add_nonneg (mul_nonneg (hInvC j) (hxI j)) (mul_nonneg (hProdC m j) (hv j)))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hTransC m i j) (hy i j)))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hShortC i) (hw i))
    have hch : (0 : EReal) ≤ upperSum (T.children m) (fun n' ↦
        (T.transProb m n' : EReal) *
          (H.toReducedAggMSILP agg).aggCostToGo (unitStageAgg T) n' xN zUReal) := by
      have h0 : (0 : EReal) = upperSum (T.children m) (fun _ ↦ ((0 : ℝ) : EReal)) := by
        rw [upperSum_coe]; simp
      rw [h0]
      refine upperSum_mono fun n' hn' ↦
        mul_nonneg (EReal.coe_nonneg.mpr (T.transProb_pos m n').le) ?_
      have hlt : T.horizon - 1 - (T.stage n').val < d := by
        have h1 := T.stage_of_mem_children hn'
        have h2 := T.stage_lt_horizon_of_mem_children hn'
        omega
      exact ih _ hlt n' (T.mem_children.mp hn').1 rfl xN
    calc ((0 : ℝ) : EReal) = upperAdd ((0 : ℝ) : EReal) 0 := (upperAdd_zero_right _).symm
      _ ≤ upperAdd ((H.toReducedAggMSILP agg).nodeContCost m xN yN : EReal) _ :=
        upperAdd_mono (EReal.coe_nonneg.mpr hcont) hch

/-- Intended-domain joint non-vacuity theorem on `hurricaneStudyMarkovTree` (`horizon = 3`):
all standing `(HDR)` nonnegativity hypotheses, `IsMarkovStageData`, MC-invariance of demand,
positive landfall demand ($160 > 0$), finite non-trivial optimal values across `(HDR)`, `(HDR^A)`
(`FH ≤ MM ≤ PM(1) ≤ MA ≤ HN`), `2SLDR` (`LDR-TH`/`LDR-T`/`LDR-M`), and `SDDP` lower bounds all
hold simultaneously under standard Lean axioms. -/
theorem hurricaneHDRProgram_joint_nonvacuity :
    let M := hurricaneStudyMarkovTree
    let H := hurricaneHDRProgram
    M.tree.horizon = 3 ∧
      (0 ≤ H.initCap ∧ 0 ≤ H.initInv ∧ (∀ j ℓ, 0 ≤ H.capInc j ℓ) ∧
        (∀ n i, 0 ≤ H.demand n i) ∧ 0 ≤ H.invCost ∧ 0 ≤ H.modCost ∧ 0 ≤ H.shortageCost ∧
        (∀ n, 0 ≤ H.prodCost n) ∧ (∀ n i j, 0 ≤ H.transCost n i j)) ∧
      (∀ n i, H.demand n i ≤ 1000) ∧
      (∃ nLand, (M.tree.stage nLand).val + 1 = M.tree.horizon ∧ 0 < H.demand nLand 0) ∧
      IsMarkovStageData M H.toMSILP ∧
      (∀ n₁ n₂, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
        M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
        H.hdrDemandData.ξ n₁ = H.hdrDemandData.ξ n₂) ∧
      H.hdrNestedRootVal = H.repairedHDRAggVal M.fhAgg ∧
      (0 : EReal) ≤ H.repairedHDRAggVal M.fhAgg ∧
      H.repairedHDRAggVal M.fhAgg ≤ H.repairedHDRAggVal M.mmAgg ∧
      H.repairedHDRAggVal M.mmAgg ≤ H.repairedHDRAggVal (M.pmAgg 1 (by decide)) ∧
      H.repairedHDRAggVal (M.pmAgg 1 (by decide)) ≤ H.repairedHDRAggVal M.maAgg ∧
      H.repairedHDRAggVal M.maAgg ≤ H.repairedHDRAggVal M.hnAgg ∧
      H.repairedHDRAggVal (M.pmAgg 1 (by decide)) ≤
        H.hdrLDRVal (M.pmAgg 1 (by decide)) (H.evalHDRDemandTH) ∧
      H.hdrLDRVal (M.pmAgg 1 (by decide)) (H.evalHDRDemandTH) ≤
        H.hdrLDRVal (M.pmAgg 1 (by decide)) (H.evalHDRDemandT) ∧
      H.hdrLDRVal (M.pmAgg 1 (by decide)) (HDRProgram.evalHDRDemandM M H) ≤
        H.hdrLDRVal (M.pmAgg 1 (by decide)) (H.evalHDRDemandT) ∧
      H.hdrLDRVal (M.pmAgg 1 (by decide)) (H.evalHDRDemandT) < ⊤ ∧
      (0 : EReal) ≤ (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).sddpMasterVal
        (unitStageAgg M.tree) (MasterCutIdx := fun _ ↦ Unit) (fun _ _ ↦ ⟨0, 0, 0, 0⟩) ∧
      (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).sddpMasterVal (unitStageAgg M.tree)
        (MasterCutIdx := fun _ ↦ Unit) (fun _ _ ↦ ⟨0, 0, 0, 0⟩) ≤
        H.repairedHDRAggVal (M.pmAgg 1 (by decide)) := by
  intro M H
  have hCap : 0 ≤ H.initCap := fun _ ↦ by norm_num [H, hurricaneHDRProgram]
  have hInv : 0 ≤ H.initInv := fun _ ↦ le_rfl
  have hInc : ∀ j ℓ, 0 ≤ H.capInc j ℓ := fun j ↦ fun ℓ ↦ by
    dsimp [H, hurricaneHDRProgram]
    split_ifs
    · exact mul_nonneg (by norm_num) (ModalityTier.rate_pos _ _).le
    · exact le_rfl
  have hDem : ∀ n i, 0 ≤ H.demand n i := fun n i ↦
    hurricaneShelterDemand_nonneg (by norm_num) (by norm_num) _ _ _
  have hDemLe : ∀ n i, H.demand n i ≤ 1000 := fun n i ↦
    hurricaneShelterDemand_le_dMax (by norm_num) (by norm_num) _ _ _
  have hInvC : 0 ≤ H.invCost := fun _ ↦ by norm_num [H, hurricaneHDRProgram]
  have hModC : 0 ≤ H.modCost := fun _ ↦ by norm_num [H, hurricaneHDRProgram]
  have hShortC : 0 ≤ H.shortageCost := fun _ ↦ by norm_num [H, hurricaneHDRProgram]
  have hProdC : ∀ n, 0 ≤ H.prodCost n := fun _ _ ↦ by norm_num [H, hurricaneHDRProgram]
  have hTransC : ∀ n i j, 0 ≤ H.transCost n i j := fun _ _ _ ↦ by
    dsimp [H, hurricaneHDRProgram]
    exact add_nonneg (by norm_num) dist_nonneg
  have hDemMC : ∀ n₁ n₂, n₁ ≠ M.tree.root → n₂ ≠ M.tree.root →
      M.tree.stage n₁ = M.tree.stage n₂ → M.mcState n₁ = M.mcState n₂ →
      H.demand n₁ = H.demand n₂ := fun n₁ n₂ _ _ _ hmc ↦ by
    have hmc' : hurricaneEmbed (hurricaneCurPhase n₁) =
        hurricaneEmbed (hurricaneCurPhase n₂) := by
      simpa [M, hurricaneStudyMarkovTree_def] using hmc
    have hph := hurricaneEmbed_injective hmc'
    ext i; simp [H, hurricaneHDRProgram, hph]
  have hMS : IsMarkovStageData M H.toMSILP :=
    H.isMarkovStageData M hDemMC (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
  have hLand : ∃ nLand, (M.tree.stage nLand).val + 1 = M.tree.horizon ∧ 0 < H.demand nLand 0 := by
    let p0 : HurricanePhase 2 3 := (0, ⟨0, by decide⟩, ⟨2, by decide⟩)
    let p1 : HurricanePhase 2 3 := (0, ⟨1, by decide⟩, ⟨2, by decide⟩)
    let p2 : HurricanePhase 2 3 := (0, ⟨2, by decide⟩, ⟨2, by decide⟩)
    let rootN : HurricaneNode 3 (by decide) studyXMovePx 0 ⟨2, by decide⟩ := M.tree.root
    have hroot_st : rootN.1.1.val = 0 := by
      have h := M.tree.stage_root_val
      dsimp only [M, hurricaneStudyMarkovTree, rootN] at h ⊢
      rw [hurricaneMarkovTree_stage_val] at h
      exact h
    have hroot_p0 : rootN.1.2 ⟨rootN.1.1.val, Nat.lt_succ_self _⟩ = p0 := by
      have h0 := ((isAdmissibleTraj_def _ _ _ _).mp (mem_admissibleTrajFinset.mp rootN.2)).1
      have hidx : (⟨rootN.1.1.val, Nat.lt_succ_self _⟩ : Fin (rootN.1.1.val + 1)) =
          ⟨0, Nat.succ_pos _⟩ := Fin.ext hroot_st
      rw [hidx]
      exact h0
    have hx : 0 < studyXMovePx 0 0 := by
      rw [studyXMovePx_def, hurricaneXMoveMatrix_apply]
      refine div_pos ?_ (hurricaneXRowSum_pos (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) 0)
      simp [hurricaneXWeight_def]
    have hi : 0 < hurricaneIntensityMatrix ⟨2, by decide⟩ ⟨2, by decide⟩ := by
      rw [hurricaneIntensityMatrix_def]; norm_num
    have hstep01 : 0 < hurricaneTransitionMatrix 3 studyXMovePx
        (rootN.1.2 ⟨rootN.1.1.val, Nat.lt_succ_self _⟩) p1 := by
      rw [hroot_p0, hurricaneTransitionMatrix_apply]
      have hy : p1.2.1 = nextY p0.2.1 := by ext; simp [p0, p1, nextY_val]
      rw [hy]
      simp only [p0, p1, ↓reduceIte, mul_one]
      exact mul_pos hx hi
    let n1 := extendTraj rootN (by omega) p1 hstep01
    have hn1_st : n1.1.1.val = 1 := by change rootN.1.1.val + 1 = 1; omega
    have hn1_p1 : n1.1.2 ⟨n1.1.1.val, Nat.lt_succ_self _⟩ = p1 := by
      change (if hj : rootN.1.1.val + 1 ≤ rootN.1.1.val then
          rootN.1.2 ⟨rootN.1.1.val + 1, Nat.lt_succ_of_le hj⟩ else p1) = p1
      rw [dite_eq_right (by omega)]
    have hstep12 : 0 < hurricaneTransitionMatrix 3 studyXMovePx
        (n1.1.2 ⟨n1.1.1.val, Nat.lt_succ_self _⟩) p2 := by
      rw [hn1_p1, hurricaneTransitionMatrix_apply]
      have hy : p2.2.1 = nextY p1.2.1 := by ext; simp [p1, p2, nextY_val]
      rw [hy]
      simp only [p1, p2, ↓reduceIte, mul_one]
      exact mul_pos hx hi
    let nLand := extendTraj n1 (by omega) p2 hstep12
    have hnLand_st : nLand.1.1.val = 2 := by change n1.1.1.val + 1 = 2; omega
    refine ⟨nLand, ?_, ?_⟩
    · dsimp only [M, hurricaneStudyMarkovTree]
      rw [hurricaneMarkovTree_stage_val, hnLand_st, hurricaneMarkovTree_horizon]
    · have hph : hurricaneCurPhase nLand = p2 := by
        rw [hurricaneCurPhase_def]
        change (if hj : n1.1.1.val + 1 ≤ n1.1.1.val then
            n1.1.2 ⟨n1.1.1.val + 1, Nat.lt_succ_of_le hj⟩ else p2) = p2
        rw [dite_eq_right (by omega)]
      change 0 < hurricaneShelterDemand 150 1000
        (hurricaneCellCenter 3 ((hurricaneCurPhase nLand).1, (hurricaneCurPhase nLand).2.1))
        (hurricaneCellCenter 3 (0, ⟨2, by decide⟩)) (hurricaneCurPhase nLand).2.2
      rw [hph, hurricaneShelterDemand_of_lt (by rw [dist_self]; norm_num)]
      rw [dist_self]; norm_num
  have hChain := H.repairedHDRAggVal_chain M (by decide : 1 ≤ 3)
  have hFhNN : (0 : EReal) ≤ H.repairedHDRAggVal M.fhAgg := by
    rw [← hChain.1]
    exact H.hdrNestedRootVal_nonneg hInvC hModC hShortC hProdC hTransC
  have hT_lt_top : H.hdrLDRVal (M.pmAgg 1 (by decide)) (H.evalHDRDemandT) < ⊤ := by
    rw [lt_top_iff_ne_top, H.hdrLDRVal_def,
      (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).ldrRootVal_eq_ldrExtensiveVal,
      MSILP.ldrExtensiveVal_def]
    let y : _ → Fin (2 + 2 * 2 + 2) → ℝ := fun n ↦ packHDRLocal 0 0 (H.demand n)
    refine ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (sInf_le ⟨0, y, HDRProgram.liftAggZToUnit (M.pmAgg 1 (by decide)) 0, ?_, rfl⟩)
    rw [MSILP.isLDRExtensiveFeasible_def,
      H.toReducedAggMSILP_isLDRFirstStageFeasible_iff (M.pmAgg 1 (by decide)),
      H.isRepairedHDRAggFirstStageFeasible_def]
    refine ⟨⟨⟨fun i ↦ by simp [y],
        fun j ↦ by rw [H.evalHDRDemandT_def]; simp [y, H, hurricaneHDRProgram],
        fun j ↦ by simpa [y] using hCap j, fun _ ↦ by simp [H.evalHDRDemandT_def],
        fun _ ↦ by simp [y], fun i ↦ by simpa [y] using hDem M.tree.root i,
        fun _ _ ↦ by simp [y], fun _ ↦ by simp, fun _ _ _ ↦ by simp,
        fun _ ↦ isBinaryVec_intVecToReal_iff.mpr fun _ ↦ by simp⟩,
        fun _ ↦ liftAggZToUnit_const _ 0 _ _, fun _ _ _ ↦ by simp [H.evalHDRDemandT_def]⟩,
      fun n hn ↦ ?_⟩
    rw [H.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff (M.pmAgg 1 (by decide)) _ hn]
    refine ⟨fun i ↦ by simp [y], fun j ↦ by simp [H.evalHDRDemandT_def, y],
      fun j ↦ ?_, fun _ ↦ by simp [y], fun i ↦ by simpa [y] using hDem n i,
      fun _ _ ↦ by simp [y]⟩
    have hZ0 : ∀ idx n',
        HDRProgram.unpackAggZ (M.pmAgg 1 (by decide))
          (intVecToReal (HDRProgram.liftAggZToUnit (M.pmAgg 1 (by decide)) 0 idx)) n' = 0 :=
      fun idx n' ↦ by
        rw [← HDRProgram.packAggZ_unpackAggZ (nL := 4 * 2) (M.pmAgg 1 (by decide))
            (HDRProgram.liftAggZToUnit (nL := 4 * 2) (M.pmAgg 1 (by decide)) 0 idx),
          HDRProgram.unpackAggZ_liftAggZToUnit, HDRProgram.intVecToReal_packAggZ,
          HDRProgram.unpackAggZ_packAggZ]
        ext _; simp
    simpa [y, hZ0] using hCap j
  have hSDDP_nn : (0 : EReal) ≤ (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).sddpMasterVal
      (unitStageAgg M.tree) (MasterCutIdx := fun _ ↦ Unit) (fun _ _ ↦ ⟨0, 0, 0, 0⟩) := by
    rw [MSILP.sddpMasterVal_def]
    refine le_sInf ?_; rintro _ ⟨_, ⟨xR, yR, zU, θ, hfe, rfl⟩, rfl⟩
    obtain ⟨hfs, hcuts⟩ := (MSILP.sddpMasterFeasible_iff _ _ _ _ _ _ _).mp hfe
    obtain ⟨hfsH, _⟩ := (H.toReducedAggMSILP_isAggFirstStageFeasible_iff
      (M.pmAgg 1 (by decide)) xR yR zU).mp hfs
    rw [H.isRepairedHDRAggFirstStageFeasible_def] at hfsH
    obtain ⟨_, _, _, hxI, hv, hw, hy, _, _, hzBin⟩ := hfsH
    rw [EReal.coe_nonneg, MSILP.sddpMasterObj_def, MSILP.sddpFirstStageCost_apply,
      H.toReducedAggMSILP_nodeContCost_eq (M.pmAgg 1 (by decide))]
    have hC_nn : 0 ≤ ∑ n : _, M.tree.prob n *
        ((H.toReducedAggMSILP (M.pmAgg 1 (by decide))).c n ⬝ᵥ
          intVecToReal (zU ((unitStageAgg M.tree).phi n))) := by
      rw [Finset.sum_eq_single M.tree.root]
      · rw [M.tree.prob_root, one_mul,
          H.toReducedAggMSILP_rootModCost_eq (M.pmAgg 1 (by decide))]
        exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (M.tree.prob_pos n).le
          (Finset.sum_nonneg fun ℓ _ ↦
            mul_nonneg ((isBinaryVec_intVecToReal_iff.mp (hzBin n) ℓ).1) (hModC ℓ))
      · intro n _ hn
        rw [H.toReducedAggMSILP_c_of_ne_root _ hn, zero_dotProduct, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hD_nn :
        0 ≤ (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).nodeContCost M.tree.root xR yR := by
      rw [H.toReducedAggMSILP_nodeContCost_eq (M.pmAgg 1 (by decide)), H.hdrNodeContCost_def]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg
        (add_nonneg (mul_nonneg (hInvC j) (hxI j)) (mul_nonneg (hProdC M.tree.root j) (hv j)))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hTransC M.tree.root i j) (hy i j)))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hShortC i) (hw i))
    have hTh_nn : 0 ≤ ∑ n' : ↥(M.tree.children M.tree.root),
        M.tree.transProb M.tree.root n'.1 * θ n' := by
      refine Finset.sum_nonneg fun n' _ ↦ mul_nonneg (M.tree.transProb_pos _ _).le ?_
      have hc := hcuts n' ()
      simpa [SDDPCut.eval_apply] using hc
    rw [H.toReducedAggMSILP_nodeContCost_eq (M.pmAgg 1 (by decide))] at hD_nn
    linarith
  have hSDDP_lb : (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).sddpMasterVal
        (unitStageAgg M.tree) (MasterCutIdx := fun _ ↦ Unit) (fun _ _ ↦ ⟨0, 0, 0, 0⟩) ≤
      H.repairedHDRAggVal (M.pmAgg 1 (by decide)) := by
    rw [← H.toReducedAggMSILP_aggRootVal_eq_repairedHDRAggVal (M.pmAgg 1 (by decide))]
    refine (H.toReducedAggMSILP (M.pmAgg 1 (by decide))).sddpMasterVal_le_aggRootVal
      (unitStageAgg M.tree) _ fun n' _ xR zA ↦ ?_
    simpa [SDDPCut.eval_apply] using toReducedAggMSILP_aggCostToGo_nonneg H
      (M.pmAgg 1 (by decide)) hInvC hShortC hProdC hTransC (M.tree.mem_children.mp n'.2).1 xR
      (fun idx ↦ intVecToReal (zA idx))
  exact ⟨by simp [M, hurricaneStudyMarkovTree_def],
    ⟨hCap, hInv, hInc, hDem, hInvC, hModC, hShortC, hProdC, hTransC⟩, hDemLe, hLand,
    hMS, (fun n₁ n₂ hn₁ hn₂ hst hmc ↦ hDemMC n₁ n₂ hn₁ hn₂ hst hmc),
    hChain.1, hFhNN, hChain.2.1, hChain.2.2.1, hChain.2.2.2.1, hChain.2.2.2.2,
    H.repairedHDRAggVal_le_hdrLDRVal _ _, H.hdrLDRTH_le_hdrLDRT _, H.hdrLDRM_le_hdrLDRT M _,
    hT_lt_top, hSDDP_nn, hSDDP_lb⟩

end Papers.arxiv_2207_14779
