module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.SinrRateModel

/-!
# Area Packet Throughput, Power Saturation, and Spectrum Partition Optimization

This module formalizes the Area Packet Throughput (APT) expressions of Section III-D, the joint
cache, spectrum-partition, and transmit-power optimization Problem `P` / epigraph `P1` and
Proposition 3 / Remark 4 of Section IV-A, and the closed-form spectrum-partition solver for
Sub-problem `P2` of Section IV-B of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and
Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».singleTierApt`, `Papers.«arxiv-2201.01037».sbsTierApt`,
  `Papers.«arxiv-2201.01037».mbsTierApt`, `Papers.«arxiv-2201.01037».hetNetApt`,
  `Papers.«arxiv-2201.01037».hetNetApt_eq_min_branches`: single-tier, SBS-tier, MBS-tier, and
  two-tier network APT expressions and their two-branch piecewise-linear representation.
* `Papers.«arxiv-2201.01037».FeasibleJointDecision`, `Papers.«arxiv-2201.01037».FeasibleEpigraphP1`,
  `Papers.«arxiv-2201.01037».feasibleEpigraphP1_iff_le_hetNetApt`,
  `Papers.«arxiv-2201.01037».proposition3_exists_fullBudget`,
  `Papers.«arxiv-2201.01037».proposition3_strict_fullBudget_of_isMaxOn`,
  `Papers.«arxiv-2201.01037».reducedHetNetApt`,
  `Papers.«arxiv-2201.01037».remark4_reducedHetNetApt_lt_of_accessLimited`: joint feasible set,
  epigraph equivalence, full-budget power saturation (existence and strict necessity for global
  maximizers), reduced objective, and cache-power coupling non-monotonicity.
* `Papers.«arxiv-2201.01037».optimalSpectrumEta`, `Papers.«arxiv-2201.01037».optimalSpectrumValue`,
  `Papers.«arxiv-2201.01037».spectrumSubproblem_le_optimal`,
  `Papers.«arxiv-2201.01037».optimalSpectrumEta_unique`,
  `Papers.«arxiv-2201.01037».solveSpectrumEta`, `Papers.«arxiv-2201.01037».optimalSpectrumApt`:
  closed-form solution and uniqueness of the spectrum-partition linear sub-problem.

## Source correspondence

* Section III-D (`Alter_APT1211revise.tex:764-810`, `\label{corolAPTSBS}`, `\label{APTSBS}`,
  `\label{APTHetNets}`): single-tier, SBS-tier, MBS-tier, and mABHetNet APT (`singleTierApt`,
  `sbsTierApt`, `mbsTierApt`, `hetNetApt`, `hetNetApt_eq_min_branches`).
* Section IV-A (`Alter_APT1211revise.tex:864-913`, `\label{Pa}`–`\label{Pe}`,
  `\label{P1a}`–`\label{P1c}`, `\label{proposition3}`): Problem `P`, Problem `P1`, Proposition 3,
  and Remark 4 (`FeasibleJointDecision`, `FeasibleEpigraphP1`, `proposition3_exists_fullBudget`,
  `proposition3_strict_fullBudget_of_isMaxOn`, `remark4_reducedHetNetApt_lt_of_accessLimited`).
* Section IV-B (`Alter_APT1211revise.tex:921-963`, `\label{P2}`–`\label{P2b}`): Sub-problem `P2`
  (`optimalSpectrumEta`, `optimalSpectrumValue`, `spectrumSubproblem_le_optimal`,
  `optimalSpectrumEta_unique`, `solveSpectrumEta`, `optimalSpectrumApt`).

-/

public section

namespace Papers.arxiv_2201_01037

open Real Set

/-! ### Section III-D: Area Packet Throughput and Linear Branch Decomposition -/

/-- Single-tier Area Packet Throughput `lam_k * W * log_2(1 + γ_0) * p_cov`. -/
noncomputable def singleTierApt (lam_k W γ_0 p_cov : ℝ) : ℝ :=
  lam_k * W * Real.logb 2 (1 + γ_0) * p_cov

@[simp]
theorem singleTierApt_apply (lam_k W γ_0 p_cov : ℝ) :
    singleTierApt lam_k W γ_0 p_cov = lam_k * W * Real.logb 2 (1 + γ_0) * p_cov := by rfl

/-- SBS-tier Area Packet Throughput for an arbitrary cache hit-ratio function `p_h : ℕ → ℝ`. -/
noncomputable def sbsTierAptWithHitRatio (p_h : ℕ → ℝ) (lam_s lam_m W γ_0 P_cov_bh : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) : ℝ :=
  min ((1 - p_h C) * lam_s * η * W * Real.logb 2 (1 + γ_0) * P_cov_s P_s_tr)
      ((1 - p_h C) * lam_m * W * (1 - η) * Real.logb 2 (1 + γ_0) * P_cov_bh) +
    p_h C * lam_s * η * W * Real.logb 2 (1 + γ_0) * P_cov_s P_s_tr

/-- SBS-tier Area Packet Throughput under Zipf popularity-first caching `cacheHitRatio F γ_p`. -/
noncomputable def sbsTierApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh : ℝ) (P_cov_s : ℝ → ℝ)
    (η : ℝ) (C : ℕ) (P_s_tr : ℝ) : ℝ :=
  sbsTierAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr

/-- MBS-tier Area Packet Throughput `lam_m * η * W * log_2(1 + γ_0) * P_cov_m`. -/
noncomputable def mbsTierApt (lam_m W γ_0 P_cov_m η : ℝ) : ℝ :=
  lam_m * η * W * Real.logb 2 (1 + γ_0) * P_cov_m

@[simp]
theorem mbsTierApt_apply (lam_m W γ_0 P_cov_m η : ℝ) :
    mbsTierApt lam_m W γ_0 P_cov_m η = lam_m * η * W * Real.logb 2 (1 + γ_0) * P_cov_m := by rfl

/-- Total two-tier mABHetNet Area Packet Throughput for a cache hit-ratio function `p_h`. -/
noncomputable def hetNetAptWithHitRatio (p_h : ℕ → ℝ) (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) : ℝ :=
  sbsTierAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr +
    mbsTierApt lam_m W γ_0 P_cov_m η

/-- Total two-tier mABHetNet Area Packet Throughput under Zipf caching `cacheHitRatio F γ_p`. -/
noncomputable def hetNetApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) : ℝ :=
  sbsTierApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr + mbsTierApt lam_m W γ_0 P_cov_m η

/-- Expression of `sbsTierApt` and `mbsTierApt` via `dsaAccessRate` and `dsaBackhaulRate`. -/
theorem tierApt_eq_dsaRates (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    sbsTierApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr =
        min ((1 - cacheHitRatio F γ_p C) * lam_s * dsaAccessRate η W γ_0 * P_cov_s P_s_tr)
            ((1 - cacheHitRatio F γ_p C) * lam_m * dsaBackhaulRate η W γ_0 * P_cov_bh) +
          cacheHitRatio F γ_p C * lam_s * dsaAccessRate η W γ_0 * P_cov_s P_s_tr ∧
      mbsTierApt lam_m W γ_0 P_cov_m η = lam_m * dsaAccessRate η W γ_0 * P_cov_m := by
  simp only [sbsTierApt, sbsTierAptWithHitRatio, mbsTierApt_apply, dsaAccessRate_apply,
    dsaBackhaulRate_apply]
  exact ⟨by congr 2 <;> ring, by ring⟩

/-- Wireless backhaul rate coefficient `A_1 = lam_m * W * log_2(1 + γ_0)`. -/
noncomputable def aptCoeffA1 (lam_m W γ_0 : ℝ) : ℝ := lam_m * W * Real.logb 2 (1 + γ_0)

@[simp]
theorem aptCoeffA1_apply (lam_m W γ_0 : ℝ) :
    aptCoeffA1 lam_m W γ_0 = lam_m * W * Real.logb 2 (1 + γ_0) := by rfl

/-- SBS wireless access rate coefficient `A_2 = lam_s * W * log_2(1 + γ_0)`. -/
noncomputable def aptCoeffA2 (lam_s W γ_0 : ℝ) : ℝ := lam_s * W * Real.logb 2 (1 + γ_0)

@[simp]
theorem aptCoeffA2_apply (lam_s W γ_0 : ℝ) :
    aptCoeffA2 lam_s W γ_0 = lam_s * W * Real.logb 2 (1 + γ_0) := by rfl

/-- MBS wireless access rate coefficient `A_3 = lam_m * W * log_2(1 + γ_0)`. -/
noncomputable def aptCoeffA3 (lam_m W γ_0 : ℝ) : ℝ := lam_m * W * Real.logb 2 (1 + γ_0)

@[simp]
theorem aptCoeffA3_apply (lam_m W γ_0 : ℝ) :
    aptCoeffA3 lam_m W γ_0 = lam_m * W * Real.logb 2 (1 + γ_0) := by rfl

/-- Backhaul-limited affine branch of network APT for a general cache hit-ratio function `p_h`. -/
noncomputable def aptBackhaulBranchWithHitRatio (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) : ℝ :=
  aptCoeffA1 lam_m W γ_0 * (1 - p_h C) * (1 - η) * P_cov_bh +
    aptCoeffA2 lam_s W γ_0 * p_h C * η * P_cov_s P_s_tr + aptCoeffA3 lam_m W γ_0 * η * P_cov_m

/-- Backhaul-limited affine branch of network APT under Zipf caching `cacheHitRatio F γ_p`. -/
noncomputable def aptBackhaulBranch (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) : ℝ :=
  aptBackhaulBranchWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    η C P_s_tr

/-- Access-limited linear branch `A_2 * η * P_cov_s(P_s_tr) + A_3 * η * P_cov_m` of network APT. -/
noncomputable def aptAccessBranch (lam_s lam_m W γ_0 P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (η P_s_tr : ℝ) : ℝ :=
  aptCoeffA2 lam_s W γ_0 * η * P_cov_s P_s_tr + aptCoeffA3 lam_m W γ_0 * η * P_cov_m

/-- Exact decomposition of `hetNetAptWithHitRatio` as the minimum of its two linear branches. -/
theorem hetNetAptWithHitRatio_eq_min_branches (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    hetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr =
      min (aptBackhaulBranchWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr)
        (aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η P_s_tr) := by
  simp only [hetNetAptWithHitRatio, sbsTierAptWithHitRatio, mbsTierApt_apply,
    aptBackhaulBranchWithHitRatio, aptAccessBranch, aptCoeffA1_apply, aptCoeffA2_apply,
    aptCoeffA3_apply]
  rw [add_assoc, ← min_add_add_right, min_comm]
  congr 1 <;> ring

/-- Exact decomposition of `hetNetApt` as the minimum of `aptBackhaulBranch` and
`aptAccessBranch`. -/
theorem hetNetApt_eq_min_branches (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr =
      min (aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr)
        (aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η P_s_tr) :=
  hetNetAptWithHitRatio_eq_min_branches (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
    P_cov_s η C P_s_tr

/-! ### Section IV-A: Joint Feasibility, Epigraph Equivalence, Power Saturation, and Coupling -/

/-- Joint feasibility predicate for `x = (C, η, P_s_tr)` under SBS total power budget `P_s_max`,
nonnegative transmit power, discrete cache bound `C ≤ C_max`, and `η ∈ [0, 1]`. -/
def FeasibleJointDecision (ρ_s P_s_fc ω_ca s P_s_max : ℝ) (C_max : ℕ) (x : ℕ × ℝ × ℝ) : Prop :=
  bsTotalPower ρ_s x.2.2 P_s_fc ω_ca s x.1 ≤ P_s_max ∧
    0 ≤ x.2.2 ∧ x.1 ≤ C_max ∧ x.2.1 ∈ Icc (0 : ℝ) 1

@[simp]
theorem feasibleJointDecision_iff (ρ_s P_s_fc ω_ca s P_s_max : ℝ) (C_max C : ℕ) (η P_s_tr : ℝ) :
    FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max (C, η, P_s_tr) ↔
      bsTotalPower ρ_s P_s_tr P_s_fc ω_ca s C ≤ P_s_max ∧
        0 ≤ P_s_tr ∧ C ≤ C_max ∧ η ∈ Icc (0 : ℝ) 1 := by rfl

/-- Epigraph feasibility predicate for `(x, Y)` with `x = (C, η, P_s_tr)` requiring both linear-in-
`η` throughput branches to dominate `Y` alongside `FeasibleJointDecision`. -/
def FeasibleEpigraphP1 (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (ρ_s P_s_fc ω_ca s P_s_max : ℝ) (C_max : ℕ) (x : ℕ × ℝ × ℝ) (Y : ℝ) : Prop :=
  Y ≤ aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s x.2.1 x.1 x.2.2 ∧
    Y ≤ (1 - cacheHitRatio F γ_p x.1) * lam_s * x.2.1 * W * Real.logb 2 (1 + γ_0) *
          P_cov_s x.2.2 +
        cacheHitRatio F γ_p x.1 * lam_s * x.2.1 * W * Real.logb 2 (1 + γ_0) * P_cov_s x.2.2 +
        lam_m * x.2.1 * W * Real.logb 2 (1 + γ_0) * P_cov_m ∧
    FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max x

/-- Exact equivalence between the epigraph constraints on `(x, Y)` and `Y ≤ hetNetApt ...`. -/
theorem feasibleEpigraphP1_iff_le_hetNetApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (ρ_s P_s_fc ω_ca s P_s_max : ℝ) (C_max : ℕ) (x : ℕ × ℝ × ℝ) (Y : ℝ) :
    FeasibleEpigraphP1 F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        ρ_s P_s_fc ω_ca s P_s_max C_max x Y ↔
      FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max x ∧
        Y ≤ hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s x.2.1 x.1 x.2.2 := by
  have hacc :
      (1 - cacheHitRatio F γ_p x.1) * lam_s * x.2.1 * W * Real.logb 2 (1 + γ_0) * P_cov_s x.2.2 +
          cacheHitRatio F γ_p x.1 * lam_s * x.2.1 * W * Real.logb 2 (1 + γ_0) * P_cov_s x.2.2 +
          lam_m * x.2.1 * W * Real.logb 2 (1 + γ_0) * P_cov_m =
        aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s x.2.1 x.2.2 := by
    simp only [aptAccessBranch, aptCoeffA2_apply, aptCoeffA3_apply]; ring
  rw [FeasibleEpigraphP1, hacc, hetNetApt_eq_min_branches, le_min_iff]; tauto

/-- Power-saturation domination: for any feasible `(C, η, P_s_tr)`, raising SBS transmit power to
`fullBudgetTransmitPower` preserves feasibility, saturates `P_s_max`, satisfies the affine coupling
identity `P'_s - ω'^s_ca * C`, and never decreases `hetNetApt`. -/
theorem proposition3_exists_fullBudget {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {ρ_s P_s_fc ω_ca s P_s_max : ℝ} {C_max C : ℕ} {η P_s_tr : ℝ}
    (hρ : 0 < ρ_s) (hW : 0 ≤ W) (hγ0 : 0 ≤ γ_0) (hlam_s : 0 ≤ lam_s)
    (hPs : MonotoneOn P_cov_s (Ici 0))
    (hx : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max (C, η, P_s_tr)) :
    let P_tr' := fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C
    FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max (C, η, P_tr') ∧
      bsTotalPower ρ_s P_tr' P_s_fc ω_ca s C = P_s_max ∧
      P_tr' = effectiveMaxTransmitPower P_s_max P_s_fc ρ_s -
        effectiveCachePowerSlope ω_ca s ρ_s * (C : ℝ) ∧
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr ≤
        hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_tr' := by
  intro P_tr'
  rcases hx with ⟨hpow, hPtr0, hC, hη⟩
  dsimp only at hpow hPtr0 hC hη
  have hle : P_s_tr ≤ P_tr' := by
    change P_s_tr ≤ fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C
    rw [fullBudgetTransmitPower_def, le_div_iff₀ hρ]; rw [bsTotalPower_apply] at hpow; linarith
  have hPtr'0 : 0 ≤ P_tr' := hPtr0.trans hle
  have hsat : bsTotalPower ρ_s P_tr' P_s_fc ω_ca s C = P_s_max :=
    bsTotalPower_fullBudgetTransmitPower hρ.ne' P_s_max P_s_fc ω_ca s C
  refine ⟨⟨hsat.le, hPtr'0, hC, hη⟩, hsat,
    fullBudgetTransmitPower_eq_sub P_s_max P_s_fc ω_ca s ρ_s C, ?_⟩
  have hcov : P_cov_s P_s_tr ≤ P_cov_s P_tr' := hPs hPtr0 hPtr'0 hle
  have hlog : 0 ≤ Real.logb 2 (1 + γ_0) := Real.logb_nonneg one_lt_two (by linarith)
  have hA2 : 0 ≤ aptCoeffA2 lam_s W γ_0 := by rw [aptCoeffA2_apply]; positivity
  have hph : 0 ≤ cacheHitRatio F γ_p C := cacheHitRatio_nonneg F γ_p C
  have hη0 : 0 ≤ η := hη.1
  rw [hetNetApt_eq_min_branches, hetNetApt_eq_min_branches]
  refine min_le_min ?_ ?_
  · simp only [aptBackhaulBranch, aptBackhaulBranchWithHitRatio]
    have hmul : 0 ≤ aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p C * η := by positivity
    nlinarith
  · simp only [aptAccessBranch]
    have hmul : 0 ≤ aptCoeffA2 lam_s W γ_0 * η := by positivity
    nlinarith

/-- Strict power-saturation necessity: in the positive physical regime with strictly increasing SBS
coverage on `[0, ∞)` and positive transmit-power headroom at `C = 1`, every global maximizer of
`hetNetApt` on `FeasibleJointDecision` saturates `bsTotalPower = P_s_max`. -/
theorem proposition3_strict_fullBudget_of_isMaxOn {F : ℕ}
    {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ} {P_cov_s : ℝ → ℝ}
    {ρ_s P_s_fc ω_ca s P_s_max : ℝ} {C_max : ℕ} {x : ℕ × ℝ × ℝ}
    (hρ : 0 < ρ_s) (hW : 0 < W) (hγ0 : 0 < γ_0) (hlam_s : 0 < lam_s) (hlam_m : 0 < lam_m)
    (hCmax1 : 1 ≤ C_max) (hCF : C_max ≤ F) (hbud1 : P_s_fc + ω_ca * s < P_s_max)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m) (hPs0 : 0 ≤ P_cov_s 0)
    (hPs : StrictMonoOn P_cov_s (Ici 0))
    (hx : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max x)
    (hmax : IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
        hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s z.2.1 z.1 z.2.2)
      {z | FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max z} x) :
    bsTotalPower ρ_s x.2.2 P_s_fc ω_ca s x.1 = P_s_max ∧
      x.2.2 = fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s x.1 := by
  rcases x with ⟨C, η, P_s_tr⟩
  rcases hx with ⟨hpow, hPtr0, hC, hη⟩
  dsimp only at hpow hPtr0 hC hη
  let P_tr' := fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C
  have hle : P_s_tr ≤ P_tr' := by
    change P_s_tr ≤ fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C
    rw [fullBudgetTransmitPower_def, le_div_iff₀ hρ]; rw [bsTotalPower_apply] at hpow; linarith
  suffices hEq : P_s_tr = P_tr' by
    exact ⟨by rw [hEq]; exact bsTotalPower_fullBudgetTransmitPower hρ.ne' P_s_max P_s_fc ω_ca s C,
      hEq⟩
  by_contra hne
  have hlt : P_s_tr < P_tr' := lt_of_le_of_ne hle hne
  have hF1 : 1 ≤ F := hCmax1.trans hCF
  have hF0 : 0 < F := Nat.lt_of_lt_of_le zero_lt_one hF1
  have hlog : 0 < Real.logb 2 (1 + γ_0) := Real.logb_pos one_lt_two (by linarith)
  have hA1 : 0 < aptCoeffA1 lam_m W γ_0 := by rw [aptCoeffA1_apply]; positivity
  have hA2 : 0 < aptCoeffA2 lam_s W γ_0 := by rw [aptCoeffA2_apply]; positivity
  have hA3 : 0 < aptCoeffA3 lam_m W γ_0 := by rw [aptCoeffA3_apply]; positivity
  let P_tr1 := fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s 1
  have hPtr1_pos : 0 < P_tr1 := by
    change 0 < fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s 1
    rw [fullBudgetTransmitPower_def, Nat.cast_one, mul_one]; exact div_pos (by linarith) hρ
  have hz1_feas : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max (1, 1, P_tr1) :=
    ⟨(bsTotalPower_fullBudgetTransmitPower hρ.ne' P_s_max P_s_fc ω_ca s 1).le,
      hPtr1_pos.le, hCmax1, ⟨zero_le_one, le_rfl⟩⟩
  have hph1_pos : 0 < cacheHitRatio F γ_p 1 := by
    simpa [cacheHitRatio_zero] using cacheHitRatio_strictMonoOn γ_p zero_lt_one hF1
  have hph1_le : cacheHitRatio F γ_p 1 ≤ 1 := cacheHitRatio_le_one hF0 γ_p 1
  have hPs1_pos : 0 < P_cov_s P_tr1 :=
    lt_of_le_of_lt hPs0 (hPs (le_rfl : (0 : ℝ) ∈ Ici 0) hPtr1_pos.le hPtr1_pos)
  have hz1_gt : aptCoeffA3 lam_m W γ_0 * P_cov_m <
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s 1 1 P_tr1 := by
    rw [hetNetApt_eq_min_branches]
    simp only [aptBackhaulBranch, aptBackhaulBranchWithHitRatio, aptAccessBranch, sub_self,
      mul_zero, zero_mul, zero_add, mul_one]
    have hp : 0 < aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p 1 * P_cov_s P_tr1 := by positivity
    have hp2 : aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p 1 * P_cov_s P_tr1 ≤
        aptCoeffA2 lam_s W γ_0 * P_cov_s P_tr1 := by nlinarith
    exact lt_min (by linarith) (by linarith)
  have hz1_le : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s 1 1 P_tr1 ≤
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr := hmax hz1_feas
  rcases Nat.eq_zero_or_pos C with rfl | hCpos
  · set a := aptCoeffA1 lam_m W γ_0 * P_cov_bh
    set c := aptCoeffA3 lam_m W γ_0 * P_cov_m
    set u := aptCoeffA2 lam_s W γ_0 * P_cov_s P_s_tr
    set u' := aptCoeffA2 lam_s W γ_0 * P_cov_s P_tr'
    have ha_pos : 0 < a := mul_pos hA1 hbh
    have hc_nonneg : 0 ≤ c := mul_nonneg hA3.le hm
    have hPs_tr0 : 0 ≤ P_cov_s P_s_tr := hPs0.trans (hPs.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0)
      hPtr0 hPtr0)
    have hu_nonneg : 0 ≤ u := mul_nonneg hA2.le hPs_tr0
    have hu_lt : u < u' := mul_lt_mul_of_pos_left (hPs hPtr0 (hPtr0.trans hlt.le) hlt) hA2
    have hcur_eq : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η 0 P_s_tr =
        min (a * (1 - η) + c * η) ((u + c) * η) := by
      rw [hetNetApt_eq_min_branches]
      simp only [aptBackhaulBranch, aptBackhaulBranchWithHitRatio, aptAccessBranch,
        cacheHitRatio_zero, sub_zero, mul_zero, zero_mul, add_zero]
      congr 1 <;> ring
    rcases le_or_gt a c with hac | hca
    · have hcur_le : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η 0 P_s_tr ≤ c :=
        hcur_eq ▸ (min_le_left _ _).trans (by nlinarith [hη.1, hη.2])
      linarith
    · have hau' : 0 < a + u' := by linarith
      let η' := a / (a + u')
      have hz0_feas : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max (0, η', P_tr') :=
        ⟨(bsTotalPower_fullBudgetTransmitPower hρ.ne' P_s_max P_s_fc ω_ca s 0).le,
          hPtr0.trans hlt.le, Nat.zero_le C_max,
          ⟨div_nonneg ha_pos.le hau'.le, (div_le_one hau').mpr (by linarith)⟩⟩
      have hz0_val : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η' 0 P_tr' =
          a * (u' + c) / (a + u') := by
        rw [hetNetApt_eq_min_branches]
        simp only [aptBackhaulBranch, aptBackhaulBranchWithHitRatio, aptAccessBranch,
          cacheHitRatio_zero, sub_zero, mul_zero, zero_mul, add_zero]
        have hb1 : aptCoeffA1 lam_m W γ_0 * 1 * (1 - η') * P_cov_bh +
            aptCoeffA3 lam_m W γ_0 * η' * P_cov_m = a * (u' + c) / (a + u') := by
          have ha_eq : aptCoeffA1 lam_m W γ_0 * 1 * (1 - η') * P_cov_bh +
              aptCoeffA3 lam_m W γ_0 * η' * P_cov_m = a * (1 - η') + c * η' := by
            dsimp only [a, c]; ring
          rw [ha_eq]; dsimp only [η']; field_simp [hau'.ne']; ring
        have hb2 : aptCoeffA2 lam_s W γ_0 * η' * P_cov_s P_tr' +
            aptCoeffA3 lam_m W γ_0 * η' * P_cov_m = a * (u' + c) / (a + u') := by
          have hu_eq : aptCoeffA2 lam_s W γ_0 * η' * P_cov_s P_tr' +
              aptCoeffA3 lam_m W γ_0 * η' * P_cov_m = u' * η' + c * η' := by
            dsimp only [u', c]; ring
          rw [hu_eq]; dsimp only [η']; field_simp [hau'.ne']
        rw [hb1, hb2, min_self]
      have hau : 0 < a + u := by linarith
      have hcur_ub : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η 0 P_s_tr ≤
          a * (u + c) / (a + u) := by
        rw [hcur_eq, le_div_iff₀ hau]
        have hM1 := min_le_left (a * (1 - η) + c * η) ((u + c) * η)
        have hM2 := min_le_right (a * (1 - η) + c * η) ((u + c) * η)
        have hid : (u + c) * (a * (1 - η) + c * η) + (a - c) * ((u + c) * η) = a * (u + c) := by
          ring
        nlinarith
      have hstrict : a * (u + c) / (a + u) < a * (u' + c) / (a + u') := by
        rw [div_lt_div_iff₀ hau hau', ← sub_pos]
        have hid : a * (u' + c) * (a + u) - a * (u + c) * (a + u') = a * (a - c) * (u' - u) := by
          ring
        rw [hid]
        have hac_pos : 0 < a - c := sub_pos.mpr hca
        have hu_pos : 0 < u' - u := sub_pos.mpr hu_lt
        positivity
      have hz0_le : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η' 0 P_tr' ≤
          hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η 0 P_s_tr := hmax hz0_feas
      linarith
  · have hη_pos : 0 < η := by
      rcases eq_or_lt_of_le hη.1 with rfl | hpos
      · have h0_le : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s 0 C P_s_tr ≤ 0 := by
          rw [hetNetApt_eq_min_branches]; refine (min_le_right _ _).trans ?_; simp [aptAccessBranch]
        linarith [mul_nonneg hA3.le hm]
      · exact hpos
    have hphC_pos : 0 < cacheHitRatio F γ_p C :=
      lt_of_lt_of_le hph1_pos (cacheHitRatio_mono F γ_p hCpos)
    have hcov_lt : P_cov_s P_s_tr < P_cov_s P_tr' := hPs hPtr0 (hPtr0.trans hlt.le) hlt
    have hx'_feas : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max (C, η, P_tr') :=
      ⟨(bsTotalPower_fullBudgetTransmitPower hρ.ne' P_s_max P_s_fc ω_ca s C).le,
        hPtr0.trans hlt.le, hC, hη⟩
    have hx'_gt : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr <
        hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_tr' := by
      rw [hetNetApt_eq_min_branches, hetNetApt_eq_min_branches]
      have hb1 : aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr <
          aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_tr' := by
        simp only [aptBackhaulBranch, aptBackhaulBranchWithHitRatio]
        have hmul : 0 < aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p C * η := by positivity
        have hlt_mid : aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p C * η * P_cov_s P_s_tr <
            aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p C * η * P_cov_s P_tr' :=
          mul_lt_mul_of_pos_left hcov_lt hmul
        linarith
      have hb2 : aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η P_s_tr <
          aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η P_tr' := by
        simp only [aptAccessBranch]
        have hmul : 0 < aptCoeffA2 lam_s W γ_0 * η := by positivity
        have hlt_mid : aptCoeffA2 lam_s W γ_0 * η * P_cov_s P_s_tr <
            aptCoeffA2 lam_s W γ_0 * η * P_cov_s P_tr' :=
          mul_lt_mul_of_pos_left hcov_lt hmul
        linarith
      exact lt_min ((min_le_left _ _).trans_lt hb1) ((min_le_right _ _).trans_lt hb2)
    have hx'_le : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_tr' ≤
        hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr := hmax hx'_feas
    linarith

/-- Reduced backhaul-limited branch `f_1(C)` evaluated at full-budget SBS transmit power. -/
noncomputable def reducedBackhaulBranch (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) : ℝ :=
  aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
    (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)

/-- Reduced access-limited branch `f_2(C)` evaluated at full-budget SBS transmit power. -/
noncomputable def reducedAccessBranch (lam_s lam_m W γ_0 P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) : ℝ :=
  aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η
    (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)

/-- Reduced two-tier network APT for a cache hit-ratio function `p_h` under full-budget power. -/
noncomputable def reducedHetNetAptWithHitRatio (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) : ℝ :=
  hetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
    (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)

/-- Reduced two-tier network APT `R(η, C)` under Zipf caching and SBS full-budget power. -/
noncomputable def reducedHetNetApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) : ℝ :=
  hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
    (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)

theorem reducedHetNetApt_eq_min_branches (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) :
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
        η C =
      min (reducedBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
            P_s_max P_s_fc ω_ca s ρ_s η C)
        (reducedAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s η C) :=
  hetNetApt_eq_min_branches F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
    (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)

/-- Cache-power coupling non-monotonicity: when `C₁ < C₂` remains power-feasible and `(η, C₁)` is
access-limited, increasing cache capacity from `C₁` to `C₂` strictly decreases
`reducedHetNetApt`. -/
theorem remark4_reducedHetNetApt_lt_of_accessLimited {F : ℕ}
    {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ} {P_cov_s : ℝ → ℝ}
    {P_s_max P_s_fc ω_ca s ρ_s η : ℝ} {C₁ C₂ : ℕ}
    (hρ : 0 < ρ_s) (hω : 0 < ω_ca) (hs : 0 < s) (hlam_s : 0 < lam_s) (hW : 0 < W)
    (hγ0 : 0 < γ_0) (hη : 0 < η) (hPs : StrictMonoOn P_cov_s (Ici 0)) (hC : C₁ < C₂)
    (hfeas₂ : 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂)
    (hlim : reducedAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s η C₁ ≤
      reducedBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C₁) :
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C₂ <
      reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C₁ := by
  have hCast : (C₁ : ℝ) < (C₂ : ℝ) := Nat.cast_lt.mpr hC
  have hωs : 0 < ω_ca * s := mul_pos hω hs
  have hPtr_lt : fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂ <
      fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₁ := by
    simp only [fullBudgetTransmitPower_def]; exact div_lt_div_of_pos_right (by nlinarith) hρ
  have hcov_lt : P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂) <
      P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₁) :=
    hPs hfeas₂ (hfeas₂.trans hPtr_lt.le) hPtr_lt
  have hlog : 0 < Real.logb 2 (1 + γ_0) := Real.logb_pos one_lt_two (by linarith)
  have hA2η : 0 < aptCoeffA2 lam_s W γ_0 * η := by rw [aptCoeffA2_apply]; positivity
  have hacc_lt : reducedAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s η C₂ <
    reducedAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s η C₁ := by
    simp only [reducedAccessBranch, aptAccessBranch]; nlinarith
  rw [reducedHetNetApt_eq_min_branches, reducedHetNetApt_eq_min_branches, min_eq_right hlim]
  exact (min_le_right _ _).trans_lt hacc_lt

/-! ### Section IV-B: Closed-Form Spectrum Partition Solver and Uniqueness -/

/-- Abstract two-branch spectrum-partition objective on `η ∈ [0, 1]`. -/
def spectrumBranchObjective (a u c p η : ℝ) : ℝ :=
  min (a * (1 - p) * (1 - η) + (p * u + c) * η) ((u + c) * η)

/-- Closed-form optimal spectrum partition ratio `η*`: equals `1` when `a * (1 - p) ≤ p * u + c`
and `a / (a + u)` otherwise. -/
noncomputable def optimalSpectrumEta (a u c p : ℝ) : ℝ :=
  if a * (1 - p) ≤ p * u + c then 1 else a / (a + u)

/-- Closed-form optimal value `max (a * (u + c) / (a + u)) (p * u + c)` on `η ∈ [0, 1]`. -/
noncomputable def optimalSpectrumValue (a u c p : ℝ) : ℝ :=
  max (a * (u + c) / (a + u)) (p * u + c)

/-- Feasibility `optimalSpectrumEta a u c p ∈ [0, 1]` whenever `0 ≤ a`, `0 ≤ u`, and `0 < a + u`. -/
theorem optimalSpectrumEta_mem_Icc {a u : ℝ} (c p : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hau : 0 < a + u) :
    optimalSpectrumEta a u c p ∈ Icc (0 : ℝ) 1 := by
  simp only [optimalSpectrumEta]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg ha hau.le, (div_le_one hau).mpr (by linarith)⟩

/-- Exact attainment of `optimalSpectrumValue` at `optimalSpectrumEta`. -/
theorem spectrumSubproblem_eval_optimal {a u c p : ℝ}
    (hu : 0 ≤ u) (hau : 0 < a + u) (hp : p ∈ Icc (0 : ℝ) 1) :
    spectrumBranchObjective a u c p (optimalSpectrumEta a u c p) =
      optimalSpectrumValue a u c p := by
  have hdiff : p * u + c - a * (u + c) / (a + u) = u * (p * u + c - a * (1 - p)) / (a + u) := by
    field_simp [hau.ne']; ring
  simp only [spectrumBranchObjective, optimalSpectrumEta, optimalSpectrumValue]
  split_ifs with hcond
  · have hnonneg : 0 ≤ u * (p * u + c - a * (1 - p)) / (a + u) :=
      div_nonneg (mul_nonneg hu (sub_nonneg.mpr hcond)) hau.le
    rw [max_eq_right (by linarith)]
    simp only [sub_self, mul_zero, zero_add, mul_one]; exact min_eq_left (by nlinarith [hp.2])
  · push Not at hcond
    have hnonpos : u * (p * u + c - a * (1 - p)) / (a + u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu (by linarith)) hau.le
    rw [max_eq_left (by linarith)]
    have hb1 : a * (1 - p) * (1 - a / (a + u)) + (p * u + c) * (a / (a + u)) =
        a * (u + c) / (a + u) := by field_simp [hau.ne']; ring
    have hb2 : (u + c) * (a / (a + u)) = a * (u + c) / (a + u) := by ring
    rw [hb1, hb2, min_self]

/-- Global upper bound `spectrumBranchObjective a u c p η ≤ optimalSpectrumValue a u c p` for all
`η ∈ [0, 1]`. -/
theorem spectrumSubproblem_le_optimal {a u c p η : ℝ}
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hau : 0 < a + u) (hη : η ∈ Icc (0 : ℝ) 1) :
    spectrumBranchObjective a u c p η ≤ optimalSpectrumValue a u c p := by
  simp only [spectrumBranchObjective, optimalSpectrumValue]
  by_cases hcond : a * (1 - p) ≤ p * u + c
  · refine (min_le_left _ _).trans ((?_ : _ ≤ p * u + c).trans (le_max_right _ _))
    nlinarith [hη.1, hη.2]
  · push Not at hcond
    refine le_trans ?_ (le_max_left _ _)
    rcases le_or_gt η (a / (a + u)) with hle | hgt
    · refine (min_le_right _ _).trans ?_
      calc (u + c) * η ≤ (u + c) * (a / (a + u)) := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = a * (u + c) / (a + u) := by ring
    · refine (min_le_left _ _).trans ?_
      have hb0 : a * (1 - p) * (1 - a / (a + u)) + (p * u + c) * (a / (a + u)) =
          a * (u + c) / (a + u) := by field_simp [hau.ne']; ring
      have hsl : (a * (1 - p) * (1 - η) + (p * u + c) * η) -
          (a * (1 - p) * (1 - a / (a + u)) + (p * u + c) * (a / (a + u))) =
        (p * u + c - a * (1 - p)) * (η - a / (a + u)) := by ring
      nlinarith

/-- Strict uniqueness of the optimal spectrum partition ratio on `[0, 1]` when `0 < a`, `0 < u`,
`0 ≤ c`, `p ∈ [0, 1]`, and `p * u + c ≠ a * (1 - p)`. -/
theorem optimalSpectrumEta_unique {a u c p : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : 0 ≤ c) (hp : p ∈ Icc (0 : ℝ) 1)
    (hne_flat : p * u + c ≠ a * (1 - p)) :
    spectrumBranchObjective a u c p (optimalSpectrumEta a u c p) = optimalSpectrumValue a u c p ∧
      ∀ η ∈ Icc (0 : ℝ) 1, η ≠ optimalSpectrumEta a u c p →
        spectrumBranchObjective a u c p η < optimalSpectrumValue a u c p := by
  have hau : 0 < a + u := by linarith
  refine ⟨spectrumSubproblem_eval_optimal hu.le hau hp, fun η hη hne ↦ ?_⟩
  by_cases hcond : a * (1 - p) ≤ p * u + c
  · have hstrict_slope : a * (1 - p) < p * u + c := lt_of_le_of_ne hcond hne_flat.symm
    have hη_lt1 : η < 1 := lt_of_le_of_ne hη.2 (by simpa [optimalSpectrumEta, hcond] using hne)
    exact ((min_le_left _ _).trans_lt (by nlinarith [hη.1])).trans_le (le_max_right _ _)
  · push Not at hcond
    have hne0 : η ≠ a / (a + u) := by simpa [optimalSpectrumEta, not_le.mpr hcond] using hne
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · refine ((min_le_right _ _).trans_lt ?_).trans_le (le_max_left _ _)
      calc (u + c) * η < (u + c) * (a / (a + u)) := mul_lt_mul_of_pos_left hlt (by linarith)
        _ = a * (u + c) / (a + u) := by ring
    · have hb0 : a * (1 - p) * (1 - a / (a + u)) + (p * u + c) * (a / (a + u)) =
          a * (u + c) / (a + u) := by field_simp [hau.ne']; ring
      have hsl : (a * (1 - p) * (1 - η) + (p * u + c) * η) -
          (a * (1 - p) * (1 - a / (a + u)) + (p * u + c) * (a / (a + u))) =
        (p * u + c - a * (1 - p)) * (η - a / (a + u)) := by ring
      exact ((min_le_left _ _).trans_lt (by nlinarith)).trans_le (le_max_left _ _)

/-- Monotonicity of `optimalSpectrumValue` in the cache hit ratio `p` when `0 ≤ u`. -/
theorem optimalSpectrumValue_mono_hitRatio {a u c p₁ p₂ : ℝ} (hu : 0 ≤ u) (hp : p₁ ≤ p₂) :
    optimalSpectrumValue a u c p₁ ≤ optimalSpectrumValue a u c p₂ := by
  simp only [optimalSpectrumValue]; exact max_le_max le_rfl (by nlinarith)

/-- Closed-form optimal spectrum partition ratio `η*(C)` for `reducedHetNetAptWithHitRatio`. -/
noncomputable def solveSpectrumEtaWithHitRatio (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) : ℝ :=
  optimalSpectrumEta (aptCoeffA1 lam_m W γ_0 * P_cov_bh)
    (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C))
    (aptCoeffA3 lam_m W γ_0 * P_cov_m) (p_h C)

/-- Closed-form optimal spectrum partition ratio `η*(C)` for `reducedHetNetApt`. -/
noncomputable def solveSpectrumEta (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) : ℝ :=
  solveSpectrumEtaWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C

/-- Closed-form profile value `max_{η ∈ [0, 1]} reducedHetNetAptWithHitRatio ... η C`. -/
noncomputable def optimalSpectrumAptWithHitRatio (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) : ℝ :=
  optimalSpectrumValue (aptCoeffA1 lam_m W γ_0 * P_cov_bh)
    (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C))
    (aptCoeffA3 lam_m W γ_0 * P_cov_m) (p_h C)

/-- Closed-form profile value `max_{η ∈ [0, 1]} reducedHetNetApt ... η C` under Zipf caching. -/
noncomputable def optimalSpectrumApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) : ℝ :=
  optimalSpectrumAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C

private theorem reducedHetNetAptWithHitRatio_eq_spectrumBranchObjective (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) :
    reducedHetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C =
      spectrumBranchObjective (aptCoeffA1 lam_m W γ_0 * P_cov_bh)
        (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C))
        (aptCoeffA3 lam_m W γ_0 * P_cov_m) (p_h C) η := by
  rw [reducedHetNetAptWithHitRatio, hetNetAptWithHitRatio_eq_min_branches, spectrumBranchObjective]
  simp only [aptBackhaulBranchWithHitRatio, aptAccessBranch]; congr 1 <;> ring

/-- Exact optimality of `solveSpectrumEtaWithHitRatio` and `optimalSpectrumAptWithHitRatio` on
`η ∈ [0, 1]` for fixed cache capacity `C`. -/
theorem solveSpectrumEtaWithHitRatio_spec {p_h : ℕ → ℝ} {lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C : ℕ}
    (hph : p_h C ∈ Icc (0 : ℝ) 1) (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m)
    (hW : 0 < W) (hγ0 : 0 < γ_0) (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m)
    (hPsC : 0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)) :
    solveSpectrumEtaWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C ∈ Icc (0 : ℝ) 1 ∧
      reducedHetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s
        (solveSpectrumEtaWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s C) C =
        optimalSpectrumAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s C ∧
      ∀ η ∈ Icc (0 : ℝ) 1,
        reducedHetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
            P_s_max P_s_fc ω_ca s ρ_s η C ≤
          optimalSpectrumAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
            P_s_max P_s_fc ω_ca s ρ_s C := by
  have hlog : 0 < Real.logb 2 (1 + γ_0) := Real.logb_pos one_lt_two (by linarith)
  have ha : 0 < aptCoeffA1 lam_m W γ_0 * P_cov_bh := by rw [aptCoeffA1_apply]; positivity
  have hu : 0 ≤ aptCoeffA2 lam_s W γ_0 *
      P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by
    rw [aptCoeffA2_apply]; positivity
  have hc : 0 ≤ aptCoeffA3 lam_m W γ_0 * P_cov_m := by rw [aptCoeffA3_apply]; positivity
  have hau : 0 < aptCoeffA1 lam_m W γ_0 * P_cov_bh +
      aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by
    linarith
  refine ⟨optimalSpectrumEta_mem_Icc _ _ ha.le hu hau, ?_, fun η hη ↦ ?_⟩
  · rw [reducedHetNetAptWithHitRatio_eq_spectrumBranchObjective, solveSpectrumEtaWithHitRatio,
      optimalSpectrumAptWithHitRatio]
    exact spectrumSubproblem_eval_optimal hu hau hph
  · rw [reducedHetNetAptWithHitRatio_eq_spectrumBranchObjective, optimalSpectrumAptWithHitRatio]
    exact spectrumSubproblem_le_optimal hu hc hau hη

/-! ### Definitional Equation API -/

theorem sbsTierAptWithHitRatio_def (p_h : ℕ → ℝ) (lam_s lam_m W γ_0 P_cov_bh : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    sbsTierAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr =
      min ((1 - p_h C) * lam_s * η * W * Real.logb 2 (1 + γ_0) * P_cov_s P_s_tr)
          ((1 - p_h C) * lam_m * W * (1 - η) * Real.logb 2 (1 + γ_0) * P_cov_bh) +
        p_h C * lam_s * η * W * Real.logb 2 (1 + γ_0) * P_cov_s P_s_tr := by rfl

theorem sbsTierApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh : ℝ) (P_cov_s : ℝ → ℝ)
    (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    sbsTierApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr =
      sbsTierAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_s η C
        P_s_tr := by rfl

theorem hetNetAptWithHitRatio_def (p_h : ℕ → ℝ) (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    hetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr =
      sbsTierAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr +
        mbsTierApt lam_m W γ_0 P_cov_m η := by rfl

theorem hetNetApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr =
      sbsTierApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_s η C P_s_tr +
        mbsTierApt lam_m W γ_0 P_cov_m η := by rfl

theorem aptBackhaulBranchWithHitRatio_def (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    aptBackhaulBranchWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr =
      aptCoeffA1 lam_m W γ_0 * (1 - p_h C) * (1 - η) * P_cov_bh +
        aptCoeffA2 lam_s W γ_0 * p_h C * η * P_cov_s P_s_tr +
        aptCoeffA3 lam_m W γ_0 * η * P_cov_m := by rfl

theorem aptBackhaulBranch_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (η : ℝ) (C : ℕ) (P_s_tr : ℝ) :
    aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr =
      aptBackhaulBranchWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s η C P_s_tr := by rfl

theorem aptAccessBranch_def (lam_s lam_m W γ_0 P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (η P_s_tr : ℝ) :
    aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η P_s_tr =
      aptCoeffA2 lam_s W γ_0 * η * P_cov_s P_s_tr + aptCoeffA3 lam_m W γ_0 * η * P_cov_m := by rfl

theorem reducedBackhaulBranch_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) :
    reducedBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C =
      aptBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
        (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by rfl

theorem reducedAccessBranch_def (lam_s lam_m W γ_0 P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) :
    reducedAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s η C =
      aptAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s η
        (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by rfl

theorem reducedHetNetAptWithHitRatio_def (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) :
    reducedHetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C =
      hetNetAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
        (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by rfl

theorem reducedHetNetApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (η : ℝ) (C : ℕ) :
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C =
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C
        (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by rfl

theorem spectrumBranchObjective_def (a u c p η : ℝ) :
    spectrumBranchObjective a u c p η =
      min (a * (1 - p) * (1 - η) + (p * u + c) * η) ((u + c) * η) := by rfl

theorem optimalSpectrumEta_def (a u c p : ℝ) :
    optimalSpectrumEta a u c p =
      if a * (1 - p) ≤ p * u + c then 1 else a / (a + u) := by rfl

theorem optimalSpectrumValue_def (a u c p : ℝ) :
    optimalSpectrumValue a u c p = max (a * (u + c) / (a + u)) (p * u + c) := by rfl

theorem solveSpectrumEtaWithHitRatio_def (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) :
    solveSpectrumEtaWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C =
      optimalSpectrumEta (aptCoeffA1 lam_m W γ_0 * P_cov_bh)
        (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C))
        (aptCoeffA3 lam_m W γ_0 * P_cov_m) (p_h C) := by rfl

theorem solveSpectrumEta_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) :
    solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C =
      solveSpectrumEtaWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C := by rfl

theorem optimalSpectrumAptWithHitRatio_def (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) :
    optimalSpectrumAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C =
      optimalSpectrumValue (aptCoeffA1 lam_m W γ_0 * P_cov_bh)
        (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C))
        (aptCoeffA3 lam_m W γ_0 * P_cov_m) (p_h C) := by rfl

theorem optimalSpectrumApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C : ℕ) :
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C =
      optimalSpectrumAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s C := by rfl

end Papers.arxiv_2201_01037

