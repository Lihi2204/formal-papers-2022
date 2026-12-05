module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2206_01561.CCRModel

/-!
# Two-Stage Series Production Process and Decomposition (Models 2–4, Eqs. 9–12)

This module formalizes the two-stage series production structure (`Fig. 1`, `\label{fig: Fig. 1.}`),
the independent Stage 1 and Stage 2 CCR models (`Model 2` `\label{itm:Model2}`, `Model 3`
`\label{itm:Model 3}`, `Model 4` `\label{itm:Model4}`), and the multiplicative efficiency
decomposition (`Eqs. (9)--(12)`, `\label{Eq: Eq:9}`--`\label{Eq: Eq. (12)}`) from Section 2 of
`arXiv:2206.01561`.

## Main declarations

- `Papers.«arxiv-2206.01561».TwoStageNetwork`: two-stage production network with `n` DMUs, `m`
  inputs, `p` intermediate products, and `s` outputs (`Fig. 1`).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.stage1Efficiency`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.stage1LinearEfficiency`: independent Stage 1 CCR
  efficiency (`Model 2`).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.stage2Efficiency`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.stage2LinearEfficiency`: independent Stage 2 CCR
  efficiency (`Model 3` and `Model 4` with shared intermediate weights `w`).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.overallCcrEfficiency`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.overallCcrLinearEfficiency`: conventional black-box
  CCR efficiency $E_k^{\mathrm{CCR}}$.
- `Papers.«arxiv-2206.01561».TwoStageNetwork.overallRatio`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.stage1Ratio`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.stage2Ratio`: multiplier-evaluated ratios
  (`Eqs. (9)--(11)`).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.overallRatio_eq_stage1Ratio_mul_stage2Ratio`: exact
  multiplicative decomposition $E_k = E_k^1 \times E_k^2$ (`Eq. (12)`).

## Source correspondence

- Section 2 (`Network_DEA_Crisp.tex:132-188`):
  - Fig. 1 (`\label{fig: Fig. 1.}`, lines 134--139): `TwoStageNetwork`.
  - Model 2 (`\label{itm:Model2}`, lines 142--148): `TwoStageNetwork.stage1Efficiency`.
  - Model 3 & Model 4 (`\label{itm:Model 3}`, `\label{itm:Model4}`, lines 152--172):
    `TwoStageNetwork.stage2Efficiency`.
  - Eqs. (9)--(12) (`\label{Eq: Eq:9}`--`\label{Eq: Eq. (12)}`, lines 179--188):
    `TwoStageNetwork.overallRatio`, `TwoStageNetwork.stage1Ratio`,
    `TwoStageNetwork.stage2Ratio`,
    `TwoStageNetwork.overallRatio_eq_stage1Ratio_mul_stage2Ratio`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

/-- Two-stage series production network across `n` DMUs with `m` inputs, `p` intermediate
products, and `s` outputs (`Fig. 1`). -/
@[ext]
structure TwoStageNetwork (n m p s : ℕ) where
  /-- Inputs `x_{j, i}` consumed in Stage 1 by DMU `j`. -/
  inputs : Fin n → Fin m → ℝ
  /-- Intermediate products `z_{j, d}` produced by Stage 1 and consumed by Stage 2 for DMU `j`. -/
  intermediates : Fin n → Fin p → ℝ
  /-- Final outputs `y_{j, r}` produced in Stage 2 by DMU `j`. -/
  outputs : Fin n → Fin s → ℝ

namespace TwoStageNetwork

/-- Independent Stage 1 fractional CCR efficiency $E_k^1$ (`Model 2`). -/
noncomputable def stage1Efficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : ℝ :=
  ccrEfficiency P.inputs P.intermediates k ε

lemma stage1Efficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (ε : ℝ) :
    P.stage1Efficiency k ε = ccrEfficiency P.inputs P.intermediates k ε := rfl

/-- Independent Stage 1 linearized CCR efficiency (`Model 2`). -/
noncomputable def stage1LinearEfficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : ℝ :=
  ccrLinearEfficiency P.inputs P.intermediates k ε

lemma stage1LinearEfficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : P.stage1LinearEfficiency k ε = ccrLinearEfficiency P.inputs P.intermediates k ε :=
  rfl

/-- Independent Stage 2 fractional CCR efficiency $E_k^2$ (`Model 3` and `Model 4`, since
renaming $w'_{dk}$ to $w_{dk}$ leaves the maximization domain and objective unchanged). -/
noncomputable def stage2Efficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : ℝ :=
  ccrEfficiency P.intermediates P.outputs k ε

lemma stage2Efficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (ε : ℝ) :
    P.stage2Efficiency k ε = ccrEfficiency P.intermediates P.outputs k ε := rfl

/-- Independent Stage 2 linearized CCR efficiency (`Model 3` and `Model 4`). -/
noncomputable def stage2LinearEfficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : ℝ :=
  ccrLinearEfficiency P.intermediates P.outputs k ε

lemma stage2LinearEfficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : P.stage2LinearEfficiency k ε = ccrLinearEfficiency P.intermediates P.outputs k ε :=
  rfl

/-- Conventional black-box CCR fractional efficiency $E_k^{\mathrm{CCR}}$ (`Model 1`). -/
noncomputable def overallCcrEfficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : ℝ :=
  ccrEfficiency P.inputs P.outputs k ε

lemma overallCcrEfficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (ε : ℝ) :
    P.overallCcrEfficiency k ε = ccrEfficiency P.inputs P.outputs k ε := rfl

/-- Conventional black-box CCR linearized efficiency (`Model 1`). -/
noncomputable def overallCcrLinearEfficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (ε : ℝ) : ℝ :=
  ccrLinearEfficiency P.inputs P.outputs k ε

lemma overallCcrLinearEfficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (ε : ℝ) : P.overallCcrLinearEfficiency k ε = ccrLinearEfficiency P.inputs P.outputs k ε := rfl

/-- Overall efficiency ratio $E_k$ at multipliers `(u, v)` (`Eq. (9)`). -/
noncomputable def overallRatio {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (u : Fin m → ℝ) (v : Fin s → ℝ) : ℝ :=
  ccrFractionalObj P.inputs P.outputs k u v

lemma overallRatio_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (u : Fin m → ℝ)
    (v : Fin s → ℝ) :
    P.overallRatio k u v = (P.outputs k ⬝ᵥ v) / (P.inputs k ⬝ᵥ u) := rfl

/-- Stage 1 efficiency ratio $E_k^1$ at multipliers `(u, w)` (`Eq. (10)`). -/
noncomputable def stage1Ratio {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (u : Fin m → ℝ) (w : Fin p → ℝ) : ℝ :=
  ccrFractionalObj P.inputs P.intermediates k u w

lemma stage1Ratio_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (u : Fin m → ℝ)
    (w : Fin p → ℝ) :
    P.stage1Ratio k u w = (P.intermediates k ⬝ᵥ w) / (P.inputs k ⬝ᵥ u) := rfl

/-- Stage 2 efficiency ratio $E_k^2$ at multipliers `(w, v)` (`Eq. (11)`). -/
noncomputable def stage2Ratio {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (w : Fin p → ℝ) (v : Fin s → ℝ) : ℝ :=
  ccrFractionalObj P.intermediates P.outputs k w v

lemma stage2Ratio_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (w : Fin p → ℝ)
    (v : Fin s → ℝ) :
    P.stage2Ratio k w v = (P.outputs k ⬝ᵥ v) / (P.intermediates k ⬝ᵥ w) := rfl

/-- Multiplicative decomposition $E_k = E_k^1 \times E_k^2$ (`Eq. (12)`) for shared intermediate
product multipliers `w` whenever `P.intermediates k ⬝ᵥ w ≠ 0`. -/
theorem overallRatio_eq_stage1Ratio_mul_stage2Ratio {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (u : Fin m → ℝ) (v : Fin s → ℝ) {w : Fin p → ℝ}
    (hw : P.intermediates k ⬝ᵥ w ≠ 0) :
    P.overallRatio k u v = P.stage1Ratio k u w * P.stage2Ratio k w v := by
  simp only [overallRatio_def, stage1Ratio_def, stage2Ratio_def]
  rw [div_mul_div_cancel₀' hw]

/-- When Stage 1 and Stage 2 ratios lie in `[0, 1]`, the overall ratio is bounded above by both
`stage1Ratio` and `stage2Ratio`. -/
theorem overallRatio_le_stage1Ratio {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (u : Fin m → ℝ) (v : Fin s → ℝ) {w : Fin p → ℝ}
    (hw : P.intermediates k ⬝ᵥ w ≠ 0)
    (h1_nonneg : 0 ≤ P.stage1Ratio k u w) (h2_le : P.stage2Ratio k w v ≤ 1) :
    P.overallRatio k u v ≤ P.stage1Ratio k u w := by
  rw [P.overallRatio_eq_stage1Ratio_mul_stage2Ratio k u v hw]
  exact mul_le_of_le_one_right h1_nonneg h2_le

/-- When Stage 1 and Stage 2 ratios lie in `[0, 1]`, the overall ratio is bounded above by
`stage2Ratio`. -/
theorem overallRatio_le_stage2Ratio {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n)
    (u : Fin m → ℝ) (v : Fin s → ℝ) {w : Fin p → ℝ}
    (hw : P.intermediates k ⬝ᵥ w ≠ 0)
    (h1_le : P.stage1Ratio k u w ≤ 1) (h2_nonneg : 0 ≤ P.stage2Ratio k w v) :
    P.overallRatio k u v ≤ P.stage2Ratio k w v := by
  rw [P.overallRatio_eq_stage1Ratio_mul_stage2Ratio k u v hw]
  exact mul_le_of_le_one_left h2_nonneg h1_le

/-- Independent Stage 1 efficiency lies in `(0, 1]` under positivity and feasibility. -/
theorem stage1Efficiency_mem_Ioc {n m p s : ℕ} [Nonempty (Fin p)] (P : TwoStageNetwork n m p s)
    {k : Fin n} {ε : ℝ} (hz : ∀ d, 0 < P.intermediates k d) (hε : 0 < ε)
    (hfeas : ∃ u w, IsCcrFractionalFeasible P.inputs P.intermediates ε u w) :
    P.stage1Efficiency k ε ∈ Set.Ioc 0 1 :=
  ccrEfficiency_mem_Ioc hz hε hfeas

/-- Independent Stage 2 efficiency lies in `(0, 1]` under positivity and feasibility. -/
theorem stage2Efficiency_mem_Ioc {n m p s : ℕ} [Nonempty (Fin s)] (P : TwoStageNetwork n m p s)
    {k : Fin n} {ε : ℝ} (hy : ∀ r, 0 < P.outputs k r) (hε : 0 < ε)
    (hfeas : ∃ w v, IsCcrFractionalFeasible P.intermediates P.outputs ε w v) :
    P.stage2Efficiency k ε ∈ Set.Ioc 0 1 :=
  ccrEfficiency_mem_Ioc hy hε hfeas

end TwoStageNetwork

end Papers.arxiv_2206_01561
