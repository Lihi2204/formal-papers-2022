module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_01437.FlowFormulation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Rolling-Horizon Policy and Synthetic Historical Demand Quantification

This module formalizes the adaptive rolling-horizon path-recommendation rollout policy and the
synthetic historical demand and sample covariance uncertainty-set quantification from Baichuan Mo,
Haris N. Koutsopoulos, Max Zuo-Jun Shen, and Jinhua Zhao, *Robust Path Recommendations During
Public Transit Disruptions Under Demand Uncertainty* (`arXiv:2201.01437`).

## Main declarations

- **Rolling-horizon rollout policy** (`Papers.arxiv_2201_01437`): `TailHorizon`,
  `tailHorizon_nonempty`, `rollingHorizonPolicy`, `rollingHorizonPolicy_def`,
  `rollingHorizonPolicy_apply`, `validPathShares_rollingHorizonPolicy`,
  `rollingHorizonPolicy_congr_current`, `rollingHorizonPolicy_eq_of_le`.
- **Synthetic historical demand and sample covariance quantification**
  (`Papers.arxiv_2201_01437`): `syntheticDemandSample`, `syntheticDemandSample_mem_Icc`,
  `seven_tenths_mul_le_syntheticDemandSample`, `syntheticDemandSample_le_nine_tenths_mul`,
  `sampleMeanDemand`, `sum_sub_sampleMeanDemand_eq_zero`, `sampleDeviationFactor`,
  `sampleCovMatrix`, `sampleCovMatrix_apply`, `posSemidef_sampleCovMatrix`, `sampleLowerBound`,
  `sampleUpperBound`, `sampleLowerBound_le_sample`, `sample_le_sampleUpperBound`,
  `sampleLowerBound_le_sampleMeanDemand`, `sampleMeanDemand_le_sampleUpperBound`,
  `sampleLowerBound_lt_sampleMeanDemand_and_lt_of_ne`, `samplePeriodLowerBound`,
  `samplePeriodUpperBound`, `samplePeriodLowerBound_le_sum_sample`,
  `sum_sample_le_samplePeriodUpperBound`, `samplePeriodLowerBound_le_sum_sampleMeanDemand`,
  `sum_sampleMeanDemand_le_samplePeriodUpperBound`,
  `samplePeriodLowerBound_lt_sum_sampleMeanDemand_and_lt_of_ne`, `samplePolyhedralSet`,
  `sampleMeanDemand_strict_polyhedral_slack`, `mem_interior_samplePolyhedralSet_zero`,
  `twoDaySyntheticSamples`, `mem_interior_samplePolyhedralSet_twoDaySyntheticSamples`.

## Source correspondence

- `main.tex`, Section 4.1 (Solving the model with rolling horizon,
  lines 656–660): `TailHorizon`, `tailHorizon_nonempty`, `rollingHorizonPolicy`,
  `validPathShares_rollingHorizonPolicy`, `rollingHorizonPolicy_congr_current`,
  `rollingHorizonPolicy_eq_of_le`.
- `main.tex`, Sections 5.1–5.2 (Parameter setting and quantification
  of uncertainty sets, lines 693–712): `syntheticDemandSample`, `syntheticDemandSample_mem_Icc`,
  `seven_tenths_mul_le_syntheticDemandSample`, `syntheticDemandSample_le_nine_tenths_mul`,
  `sampleMeanDemand`, `sum_sub_sampleMeanDemand_eq_zero`, `sampleDeviationFactor`,
  `sampleCovMatrix`, `sampleCovMatrix_apply`, `posSemidef_sampleCovMatrix`, `sampleLowerBound`,
  `sampleUpperBound`, `sampleLowerBound_le_sampleMeanDemand`,
  `sampleMeanDemand_le_sampleUpperBound`, `sampleLowerBound_lt_sampleMeanDemand_and_lt_of_ne`,
  `samplePeriodLowerBound`, `samplePeriodUpperBound`,
  `samplePeriodLowerBound_le_sum_sampleMeanDemand`,
  `sum_sampleMeanDemand_le_samplePeriodUpperBound`,
  `samplePeriodLowerBound_lt_sum_sampleMeanDemand_and_lt_of_ne`, `samplePolyhedralSet`,
  `sampleMeanDemand_strict_polyhedral_slack`, `mem_interior_samplePolyhedralSet_zero`,
  `twoDaySyntheticSamples`, `mem_interior_samplePolyhedralSet_twoDaySyntheticSamples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. Rolling-horizon rollout policy -/

section RollingHorizon

/-- Tail time-period subtype `{h : Fin (H + 1) // hTilde ≤ h}` representing the remaining horizon
`[hTilde, H]` solved at rollout step `hTilde`. -/
abbrev TailHorizon {H : ℕ} (hTilde : Fin (H + 1)) : Type :=
  {h : Fin (H + 1) // hTilde ≤ h}

/-- Every tail horizon `TailHorizon hTilde` contains at least the current period `hTilde`. -/
theorem tailHorizon_nonempty {H : ℕ} (hTilde : Fin (H + 1)) : Nonempty (TailHorizon hTilde) :=
  ⟨⟨hTilde, le_rfl⟩⟩

local instance instNonemptyTailHorizon {H : ℕ} (hTilde : Fin (H + 1)) :
    Nonempty (TailHorizon hTilde) :=
  tailHorizon_nonempty hTilde

variable {H : ℕ} {K_idx : Type*} {R : K_idx → Type*}

/-- Rolling-horizon path-share policy assembling the current-step recommendation
`solveTail h ⟨(⟨h, le_rfl⟩, k), r⟩` solved at each rollout step `h : Fin (H + 1)` while discarding
unimplemented future-period shares `h' > h`. -/
def rollingHorizonPolicy
    (solveTail : ∀ hTilde : Fin (H + 1), PathIndex (TailHorizon hTilde) K_idx R → ℝ) :
    PathIndex (Fin (H + 1)) K_idx R → ℝ :=
  fun ⟨(h, k), r⟩ ↦ solveTail h ⟨(⟨h, le_rfl⟩, k), r⟩

theorem rollingHorizonPolicy_def
    (solveTail : ∀ hTilde : Fin (H + 1), PathIndex (TailHorizon hTilde) K_idx R → ℝ) :
    rollingHorizonPolicy solveTail =
      fun ⟨(h, k), r⟩ ↦ solveTail h ⟨(⟨h, le_rfl⟩, k), r⟩ := by rfl

@[simp, grind =] theorem rollingHorizonPolicy_apply
    (solveTail : ∀ hTilde : Fin (H + 1), PathIndex (TailHorizon hTilde) K_idx R → ℝ)
    (h : Fin (H + 1)) (k : K_idx) (r : R k) :
    rollingHorizonPolicy solveTail ⟨(h, k), r⟩ = solveTail h ⟨(⟨h, le_rfl⟩, k), r⟩ := by rfl

/-- If each tail-horizon solution `solveTail hTilde` is a valid path-share profile on
`TailHorizon hTilde`, then `rollingHorizonPolicy solveTail` is a valid path-share profile on
`Fin (H + 1)`. -/
theorem validPathShares_rollingHorizonPolicy [∀ k, Fintype (R k)]
    {solveTail : ∀ hTilde : Fin (H + 1), PathIndex (TailHorizon hTilde) K_idx R → ℝ}
    (hval : ∀ hTilde : Fin (H + 1), ValidPathShares R (solveTail hTilde)) :
    ValidPathShares R (rollingHorizonPolicy solveTail) := by
  rw [validPathShares_iff]
  exact ⟨fun h k ↦ (hval h).sum_eq_one ⟨h, le_rfl⟩ k,
    fun ⟨(h, k), r⟩ ↦ ⟨(hval h).nonneg ⟨(⟨h, le_rfl⟩, k), r⟩,
      (hval h).le_one ⟨(⟨h, le_rfl⟩, k), r⟩⟩⟩

/-- Non-utilization of strict future shares (`h' > hTilde`): modifying `solveTail hTilde` strictly
on future periods `h' > hTilde` leaves `rollingHorizonPolicy` unchanged. -/
theorem rollingHorizonPolicy_congr_current
    {solveTail₁ solveTail₂ : ∀ hTilde : Fin (H + 1), PathIndex (TailHorizon hTilde) K_idx R → ℝ}
    (hcurr : ∀ (hTilde : Fin (H + 1)) (k : K_idx) (r : R k),
      solveTail₁ hTilde ⟨(⟨hTilde, le_rfl⟩, k), r⟩ =
        solveTail₂ hTilde ⟨(⟨hTilde, le_rfl⟩, k), r⟩) :
    rollingHorizonPolicy solveTail₁ = rollingHorizonPolicy solveTail₂ := by
  ext ⟨⟨h, k⟩, r⟩; exact hcurr h k r

/-- Prefix causality of `rollingHorizonPolicy`: if two adaptive tail solvers agree at all rollout
times `s ≤ h₀`, then their assembled policies agree at every period `h ≤ h₀`. -/
theorem rollingHorizonPolicy_eq_of_le
    {solveTail₁ solveTail₂ : ∀ hTilde : Fin (H + 1), PathIndex (TailHorizon hTilde) K_idx R → ℝ}
    {h₀ h : Fin (H + 1)} (hh : h ≤ h₀)
    (hprefix : ∀ s : Fin (H + 1), s ≤ h₀ → solveTail₁ s = solveTail₂ s)
    (k : K_idx) (r : R k) :
    rollingHorizonPolicy solveTail₁ ⟨(h, k), r⟩ =
      rollingHorizonPolicy solveTail₂ ⟨(h, k), r⟩ := by
  simp [hprefix h hh]

end RollingHorizon

/-! ### 2. Synthetic historical demand and sample covariance quantification -/

section DemandUncertaintyQuantification

open scoped Matrix

/-- Synthetic incident-day historical demand `(1 - leaveProp i) * normalDemand i` after removing a
leaving-passenger proportion `leaveProp i` from normal-workday demand `normalDemand i`. -/
def syntheticDemandSample {ι : Type*} (normalDemand leaveProp : ι → ℝ) (i : ι) : ℝ :=
  (1 - leaveProp i) * normalDemand i

theorem syntheticDemandSample_def {ι : Type*} (normalDemand leaveProp : ι → ℝ) :
    syntheticDemandSample normalDemand leaveProp =
      fun i ↦ (1 - leaveProp i) * normalDemand i := by rfl

@[simp, grind =] theorem syntheticDemandSample_apply {ι : Type*}
    (normalDemand leaveProp : ι → ℝ) (i : ι) :
    syntheticDemandSample normalDemand leaveProp i = (1 - leaveProp i) * normalDemand i := by rfl

/-- When `0 ≤ normalDemand i` and `leaveProp i ∈ [1 / 10, 3 / 10]` (`10%–30%`), the synthetic
demand lies in `[(7 / 10) * normalDemand i, (9 / 10) * normalDemand i]`. -/
theorem syntheticDemandSample_mem_Icc {ι : Type*} {normalDemand leaveProp : ι → ℝ} {i : ι}
    (hd : 0 ≤ normalDemand i) (hp : leaveProp i ∈ Set.Icc (1 / 10 : ℝ) (3 / 10)) :
    syntheticDemandSample normalDemand leaveProp i ∈
      Set.Icc ((7 / 10) * normalDemand i) ((9 / 10) * normalDemand i) := by
  rcases hp with ⟨hp_lo, hp_hi⟩
  rw [Set.mem_Icc, syntheticDemandSample_apply]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hd,
    mul_le_mul_of_nonneg_right (by linarith) hd⟩

/-- Lower bound `(7 / 10) * normalDemand i ≤ syntheticDemandSample normalDemand leaveProp i` when
`0 ≤ normalDemand i` and `leaveProp i ∈ [1 / 10, 3 / 10]`. -/
theorem seven_tenths_mul_le_syntheticDemandSample {ι : Type*} {normalDemand leaveProp : ι → ℝ}
    {i : ι} (hd : 0 ≤ normalDemand i) (hp : leaveProp i ∈ Set.Icc (1 / 10 : ℝ) (3 / 10)) :
    (7 / 10) * normalDemand i ≤ syntheticDemandSample normalDemand leaveProp i :=
  (syntheticDemandSample_mem_Icc hd hp).1

/-- Upper bound `syntheticDemandSample normalDemand leaveProp i ≤ (9 / 10) * normalDemand i` when
`0 ≤ normalDemand i` and `leaveProp i ∈ [1 / 10, 3 / 10]`. -/
theorem syntheticDemandSample_le_nine_tenths_mul {ι : Type*} {normalDemand leaveProp : ι → ℝ}
    {i : ι} (hd : 0 ≤ normalDemand i) (hp : leaveProp i ∈ Set.Icc (1 / 10 : ℝ) (3 / 10)) :
    syntheticDemandSample normalDemand leaveProp i ≤ (9 / 10) * normalDemand i :=
  (syntheticDemandSample_mem_Icc hd hp).2

private lemma inf'_lt_avg_and_lt_sup'_of_ne {M : ℕ} {x : Fin (M + 1) → ℝ}
    {m₁ m₂ : Fin (M + 1)} (hne : x m₁ ≠ x m₂) :
    Finset.univ.inf' Finset.univ_nonempty x < (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1), x m ∧
      (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1), x m <
        Finset.univ.sup' Finset.univ_nonempty x := by
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlo : ∀ m : Fin (M + 1), Finset.univ.inf' Finset.univ_nonempty x ≤ x m := fun m ↦
    Finset.inf'_le x (Finset.mem_univ m)
  have hhi : ∀ m : Fin (M + 1), x m ≤ Finset.univ.sup' Finset.univ_nonempty x := fun m ↦
    Finset.le_sup' x (Finset.mem_univ m)
  have hex_lo : ∃ m ∈ (Finset.univ : Finset (Fin (M + 1))),
      Finset.univ.inf' Finset.univ_nonempty x < x m := by
    obtain hlt | hlt := lt_or_gt_of_ne hne
    · exact ⟨m₂, Finset.mem_univ m₂, (hlo m₁).trans_lt hlt⟩
    · exact ⟨m₁, Finset.mem_univ m₁, (hlo m₂).trans_lt hlt⟩
  have hex_hi : ∃ m ∈ (Finset.univ : Finset (Fin (M + 1))),
      x m < Finset.univ.sup' Finset.univ_nonempty x := by
    obtain hlt | hlt := lt_or_gt_of_ne hne
    · exact ⟨m₁, Finset.mem_univ m₁, hlt.trans_le (hhi m₂)⟩
    · exact ⟨m₂, Finset.mem_univ m₂, hlt.trans_le (hhi m₁)⟩
  constructor
  · rw [one_div, lt_inv_mul_iff₀ hpos]
    calc ((M : ℝ) + 1) * Finset.univ.inf' Finset.univ_nonempty x
        = ∑ _m : Fin (M + 1), Finset.univ.inf' Finset.univ_nonempty x := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ m : Fin (M + 1), x m := Finset.sum_lt_sum (fun m _ ↦ hlo m) hex_lo
  · rw [one_div, inv_mul_lt_iff₀ hpos]
    calc ∑ m : Fin (M + 1), x m
        < ∑ _m : Fin (M + 1), Finset.univ.sup' Finset.univ_nonempty x :=
          Finset.sum_lt_sum (fun m _ ↦ hhi m) hex_hi
      _ = ((M : ℝ) + 1) * Finset.univ.sup' Finset.univ_nonempty x := by
          simp [Finset.sum_const, nsmul_eq_mul]

section SampleStatistics

variable {H_idx K_idx : Type*} {M : ℕ}

/-- Empirical mean (nominal demand) `d̄_{hk} = (1 / (M + 1)) * ∑ m, samples m hk` across `M + 1`
synthetic historical workday samples. -/
noncomputable def sampleMeanDemand (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) : ℝ :=
  (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1), samples m hk

theorem sampleMeanDemand_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) :
    sampleMeanDemand samples =
      fun hk ↦ (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1), samples m hk := by rfl

@[simp, grind =] theorem sampleMeanDemand_apply (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) :
    sampleMeanDemand samples hk = (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1), samples m hk := by rfl

/-- Centered deviations `samples m hk - sampleMeanDemand samples hk` sum to zero over `m`. -/
theorem sum_sub_sampleMeanDemand_eq_zero (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) :
    ∑ m : Fin (M + 1), (samples m hk - sampleMeanDemand samples hk) = 0 := by
  have hpos : ((M : ℝ) + 1) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, sampleMeanDemand_apply, one_div, mul_inv_cancel_left₀ hpos,
    sub_self]

/-- Scaled sample-deviation factor matrix `D ∈ ℝ^{(H × K) × (M + 1)}` with entry
`(1 / √(M + 1)) * (samples m hk - sampleMeanDemand samples hk)` satisfying `Σ = D * Dᵀ`. -/
noncomputable def sampleDeviationFactor (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) :
    Matrix (H_idx × K_idx) (Fin (M + 1)) ℝ :=
  Matrix.of fun hk m ↦
    (1 / Real.sqrt ((M : ℝ) + 1)) * (samples m hk - sampleMeanDemand samples hk)

theorem sampleDeviationFactor_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) :
    sampleDeviationFactor samples = Matrix.of fun hk m ↦
      (1 / Real.sqrt ((M : ℝ) + 1)) * (samples m hk - sampleMeanDemand samples hk) := by rfl

@[simp, grind =] theorem sampleDeviationFactor_apply (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) (m : Fin (M + 1)) :
    sampleDeviationFactor samples hk m =
      (1 / Real.sqrt ((M : ℝ) + 1)) * (samples m hk - sampleMeanDemand samples hk) := by rfl

/-- Empirical sample covariance matrix `Σ = D * Dᵀ` over `(H_idx × K_idx)`. -/
noncomputable def sampleCovMatrix (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) :
    Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ :=
  sampleDeviationFactor samples * (sampleDeviationFactor samples)ᵀ

theorem sampleCovMatrix_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) :
    sampleCovMatrix samples = sampleDeviationFactor samples * (sampleDeviationFactor samples)ᵀ := by
  rfl

/-- Exact entrywise sample covariance formula: `sampleCovMatrix samples hk₁ hk₂ =
(1 / (M + 1)) * ∑ m, (samples m hk₁ - d̄ hk₁) * (samples m hk₂ - d̄ hk₂)`. -/
@[simp, grind =] theorem sampleCovMatrix_apply (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk₁ hk₂ : H_idx × K_idx) :
    sampleCovMatrix samples hk₁ hk₂ =
      (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1),
        (samples m hk₁ - sampleMeanDemand samples hk₁) *
          (samples m hk₂ - sampleMeanDemand samples hk₂) := by
  rw [sampleCovMatrix_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [sampleDeviationFactor_apply, Matrix.transpose_apply]
  have hsq : (1 / Real.sqrt ((M : ℝ) + 1)) * (1 / Real.sqrt ((M : ℝ) + 1)) =
      1 / ((M : ℝ) + 1) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  calc (1 / Real.sqrt ((M : ℝ) + 1)) * (samples m hk₁ - sampleMeanDemand samples hk₁) *
          ((1 / Real.sqrt ((M : ℝ) + 1)) * (samples m hk₂ - sampleMeanDemand samples hk₂))
      = ((1 / Real.sqrt ((M : ℝ) + 1)) * (1 / Real.sqrt ((M : ℝ) + 1))) *
          ((samples m hk₁ - sampleMeanDemand samples hk₁) *
            (samples m hk₂ - sampleMeanDemand samples hk₂)) := by ring
    _ = 1 / ((M : ℝ) + 1) * ((samples m hk₁ - sampleMeanDemand samples hk₁) *
          (samples m hk₂ - sampleMeanDemand samples hk₂)) := by rw [hsq]

/-- Positive semidefiniteness of the empirical covariance matrix `sampleCovMatrix samples`. -/
theorem posSemidef_sampleCovMatrix [Finite H_idx] [Finite K_idx]
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) :
    (sampleCovMatrix samples).PosSemidef := by
  rw [sampleCovMatrix_def]
  have hct : (sampleDeviationFactor samples)ᵀ = (sampleDeviationFactor samples)ᴴ := by ext; simp
  rw [hct]
  exact Matrix.posSemidef_self_mul_conjTranspose (sampleDeviationFactor samples)

/-- Sample minimum bound `d^L_{hk} = min_m samples m hk`. -/
def sampleLowerBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (hk : H_idx × K_idx) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun m ↦ samples m hk

theorem sampleLowerBound_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) :
    sampleLowerBound samples hk =
      Finset.univ.inf' Finset.univ_nonempty fun m ↦ samples m hk := by rfl

/-- Sample maximum bound `d^U_{hk} = max_m samples m hk`. -/
def sampleUpperBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (hk : H_idx × K_idx) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m ↦ samples m hk

theorem sampleUpperBound_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) :
    sampleUpperBound samples hk =
      Finset.univ.sup' Finset.univ_nonempty fun m ↦ samples m hk := by rfl

/-- Every sample `samples m` satisfies `sampleLowerBound samples hk ≤ samples m hk`. -/
theorem sampleLowerBound_le_sample (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (m : Fin (M + 1)) (hk : H_idx × K_idx) :
    sampleLowerBound samples hk ≤ samples m hk :=
  Finset.inf'_le (fun m ↦ samples m hk) (Finset.mem_univ m)

/-- Every sample `samples m` satisfies `samples m hk ≤ sampleUpperBound samples hk`. -/
theorem sample_le_sampleUpperBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (m : Fin (M + 1)) (hk : H_idx × K_idx) :
    samples m hk ≤ sampleUpperBound samples hk :=
  Finset.le_sup' (fun m ↦ samples m hk) (Finset.mem_univ m)

/-- The nominal demand `sampleMeanDemand samples` satisfies the individual lower bound
`sampleLowerBound samples hk ≤ sampleMeanDemand samples hk`. -/
theorem sampleLowerBound_le_sampleMeanDemand (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) :
    sampleLowerBound samples hk ≤ sampleMeanDemand samples hk := by
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [sampleMeanDemand_apply, one_div, le_inv_mul_iff₀ hpos]
  calc ((M : ℝ) + 1) * sampleLowerBound samples hk
      = ∑ _m : Fin (M + 1), sampleLowerBound samples hk := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m : Fin (M + 1), samples m hk :=
        Finset.sum_le_sum fun m _ ↦ sampleLowerBound_le_sample samples m hk

/-- The nominal demand `sampleMeanDemand samples` satisfies the individual upper bound
`sampleMeanDemand samples hk ≤ sampleUpperBound samples hk`. -/
theorem sampleMeanDemand_le_sampleUpperBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (hk : H_idx × K_idx) :
    sampleMeanDemand samples hk ≤ sampleUpperBound samples hk := by
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [sampleMeanDemand_apply, one_div, inv_mul_le_iff₀ hpos]
  calc ∑ m : Fin (M + 1), samples m hk
      ≤ ∑ _m : Fin (M + 1), sampleUpperBound samples hk :=
        Finset.sum_le_sum fun m _ ↦ sample_le_sampleUpperBound samples m hk
    _ = ((M : ℝ) + 1) * sampleUpperBound samples hk := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Whenever at least two historical samples take distinct values at `hk`, the nominal mean lies
strictly inside `(sampleLowerBound samples hk, sampleUpperBound samples hk)`. -/
theorem sampleLowerBound_lt_sampleMeanDemand_and_lt_of_ne
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) {hk : H_idx × K_idx}
    {m₁ m₂ : Fin (M + 1)} (hne : samples m₁ hk ≠ samples m₂ hk) :
    sampleLowerBound samples hk < sampleMeanDemand samples hk ∧
      sampleMeanDemand samples hk < sampleUpperBound samples hk :=
  inf'_lt_avg_and_lt_sup'_of_ne hne

section PeriodAndPolyhedralBounds

variable [Fintype K_idx]

/-- Sample minimum period-total demand bound `d^L_h = min_m ∑ k, samples m (h, k)`. -/
def samplePeriodLowerBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (h : H_idx) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun m ↦ ∑ k : K_idx, samples m (h, k)

theorem samplePeriodLowerBound_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (h : H_idx) :
    samplePeriodLowerBound samples h =
      Finset.univ.inf' Finset.univ_nonempty fun m ↦ ∑ k : K_idx, samples m (h, k) := by rfl

/-- Sample maximum period-total demand bound `d^U_h = max_m ∑ k, samples m (h, k)`. -/
def samplePeriodUpperBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (h : H_idx) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m ↦ ∑ k : K_idx, samples m (h, k)

theorem samplePeriodUpperBound_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (h : H_idx) :
    samplePeriodUpperBound samples h =
      Finset.univ.sup' Finset.univ_nonempty fun m ↦ ∑ k : K_idx, samples m (h, k) := by rfl

/-- Every sample `samples m` satisfies
`samplePeriodLowerBound samples h ≤ ∑ k, samples m (h, k)`. -/
theorem samplePeriodLowerBound_le_sum_sample (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (m : Fin (M + 1)) (h : H_idx) :
    samplePeriodLowerBound samples h ≤ ∑ k : K_idx, samples m (h, k) :=
  Finset.inf'_le (fun m ↦ ∑ k : K_idx, samples m (h, k)) (Finset.mem_univ m)

/-- Every sample `samples m` satisfies
`∑ k, samples m (h, k) ≤ samplePeriodUpperBound samples h`. -/
theorem sum_sample_le_samplePeriodUpperBound (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (m : Fin (M + 1)) (h : H_idx) :
    ∑ k : K_idx, samples m (h, k) ≤ samplePeriodUpperBound samples h :=
  Finset.le_sup' (fun m ↦ ∑ k : K_idx, samples m (h, k)) (Finset.mem_univ m)

private lemma sum_sampleMeanDemand_period (samples : Fin (M + 1) → (H_idx × K_idx → ℝ))
    (h : H_idx) :
    ∑ k : K_idx, sampleMeanDemand samples (h, k) =
      (1 / ((M : ℝ) + 1)) * ∑ m : Fin (M + 1), ∑ k : K_idx, samples m (h, k) := by
  simp_rw [sampleMeanDemand_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- The nominal demand `sampleMeanDemand samples` satisfies
`samplePeriodLowerBound samples h ≤ ∑ k, sampleMeanDemand samples (h, k)`. -/
theorem samplePeriodLowerBound_le_sum_sampleMeanDemand
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (h : H_idx) :
    samplePeriodLowerBound samples h ≤ ∑ k : K_idx, sampleMeanDemand samples (h, k) := by
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [sum_sampleMeanDemand_period, one_div, le_inv_mul_iff₀ hpos]
  calc ((M : ℝ) + 1) * samplePeriodLowerBound samples h
      = ∑ _m : Fin (M + 1), samplePeriodLowerBound samples h := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m : Fin (M + 1), ∑ k : K_idx, samples m (h, k) :=
        Finset.sum_le_sum fun m _ ↦ samplePeriodLowerBound_le_sum_sample samples m h

/-- The nominal demand `sampleMeanDemand samples` satisfies
`∑ k, sampleMeanDemand samples (h, k) ≤ samplePeriodUpperBound samples h`. -/
theorem sum_sampleMeanDemand_le_samplePeriodUpperBound
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (h : H_idx) :
    ∑ k : K_idx, sampleMeanDemand samples (h, k) ≤ samplePeriodUpperBound samples h := by
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [sum_sampleMeanDemand_period, one_div, inv_mul_le_iff₀ hpos]
  calc ∑ m : Fin (M + 1), ∑ k : K_idx, samples m (h, k)
      ≤ ∑ _m : Fin (M + 1), samplePeriodUpperBound samples h :=
        Finset.sum_le_sum fun m _ ↦ sum_sample_le_samplePeriodUpperBound samples m h
    _ = ((M : ℝ) + 1) * samplePeriodUpperBound samples h := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Whenever at least two historical samples have distinct period-`h` total demands, the nominal
period-`h` total lies strictly inside `(samplePeriodLowerBound samples h,
samplePeriodUpperBound samples h)`. -/
theorem samplePeriodLowerBound_lt_sum_sampleMeanDemand_and_lt_of_ne
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) {h : H_idx} {m₁ m₂ : Fin (M + 1)}
    (hne : (∑ k : K_idx, samples m₁ (h, k)) ≠ ∑ k : K_idx, samples m₂ (h, k)) :
    samplePeriodLowerBound samples h < ∑ k : K_idx, sampleMeanDemand samples (h, k) ∧
      ∑ k : K_idx, sampleMeanDemand samples (h, k) < samplePeriodUpperBound samples h := by
  rw [sum_sampleMeanDemand_period]
  exact inf'_lt_avg_and_lt_sup'_of_ne hne

section PolyhedralInterior

variable [Fintype H_idx]

/-- Joint polyhedral perturbation set `Z_{P1} ∩ Z_{P2} ∩ Z_{P3}` in `ℝ^{M + 1}` induced by
`sampleDeviationFactor samples`, individual and period-total sample bounds, and budget `Γ`. -/
def samplePolyhedralSet (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (Γ : ℝ) :
    Set (Fin (M + 1) → ℝ) :=
  {z |
    (∀ hk : H_idx × K_idx,
      sampleLowerBound samples hk ≤
          sampleMeanDemand samples hk + (sampleDeviationFactor samples *ᵥ z) hk ∧
        sampleMeanDemand samples hk + (sampleDeviationFactor samples *ᵥ z) hk ≤
          sampleUpperBound samples hk) ∧
    (∀ h : H_idx,
      samplePeriodLowerBound samples h ≤
          ∑ k : K_idx, (sampleMeanDemand samples (h, k) +
            (sampleDeviationFactor samples *ᵥ z) (h, k)) ∧
        ∑ k : K_idx, (sampleMeanDemand samples (h, k) +
            (sampleDeviationFactor samples *ᵥ z) (h, k)) ≤
          samplePeriodUpperBound samples h) ∧
    ∑ hk : H_idx × K_idx, (sampleMeanDemand samples hk +
        (sampleDeviationFactor samples *ᵥ z) hk) ≤
      Γ * ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk}

theorem samplePolyhedralSet_def (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) (Γ : ℝ) :
    samplePolyhedralSet samples Γ =
      {z |
        (∀ hk : H_idx × K_idx,
          sampleLowerBound samples hk ≤
              sampleMeanDemand samples hk + (sampleDeviationFactor samples *ᵥ z) hk ∧
            sampleMeanDemand samples hk + (sampleDeviationFactor samples *ᵥ z) hk ≤
              sampleUpperBound samples hk) ∧
        (∀ h : H_idx,
          samplePeriodLowerBound samples h ≤
              ∑ k : K_idx, (sampleMeanDemand samples (h, k) +
                (sampleDeviationFactor samples *ᵥ z) (h, k)) ∧
            ∑ k : K_idx, (sampleMeanDemand samples (h, k) +
                (sampleDeviationFactor samples *ᵥ z) (h, k)) ≤
              samplePeriodUpperBound samples h) ∧
        ∑ hk : H_idx × K_idx, (sampleMeanDemand samples hk +
            (sampleDeviationFactor samples *ᵥ z) hk) ≤
          Γ * ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk} := by rfl

/-- Strict slack at the nominal perturbation `z = 0` across all three polyhedral bound sets
`Z_{P1}`, `Z_{P2}`, and `Z_{P3}` when `1 < Γ` (such as `Γ = 11 / 10`), total nominal demand is
positive, and `sampleMeanDemand samples` lies strictly between the sample min and max bounds. -/
theorem sampleMeanDemand_strict_polyhedral_slack
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) {Γ : ℝ} (hΓ : 1 < Γ)
    (htot : 0 < ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk)
    (hind : ∀ hk : H_idx × K_idx,
      sampleLowerBound samples hk < sampleMeanDemand samples hk ∧
        sampleMeanDemand samples hk < sampleUpperBound samples hk)
    (hper : ∀ h : H_idx,
      samplePeriodLowerBound samples h < ∑ k : K_idx, sampleMeanDemand samples (h, k) ∧
        ∑ k : K_idx, sampleMeanDemand samples (h, k) < samplePeriodUpperBound samples h) :
    (∀ hk : H_idx × K_idx,
      sampleLowerBound samples hk - sampleMeanDemand samples hk <
          (sampleDeviationFactor samples *ᵥ (0 : Fin (M + 1) → ℝ)) hk ∧
        (sampleDeviationFactor samples *ᵥ (0 : Fin (M + 1) → ℝ)) hk <
          sampleUpperBound samples hk - sampleMeanDemand samples hk) ∧
    (∀ h : H_idx,
      samplePeriodLowerBound samples h - ∑ k : K_idx, sampleMeanDemand samples (h, k) <
          ∑ k : K_idx, (sampleDeviationFactor samples *ᵥ (0 : Fin (M + 1) → ℝ)) (h, k) ∧
        ∑ k : K_idx, (sampleDeviationFactor samples *ᵥ (0 : Fin (M + 1) → ℝ)) (h, k) <
          samplePeriodUpperBound samples h - ∑ k : K_idx, sampleMeanDemand samples (h, k)) ∧
    ∑ hk : H_idx × K_idx, (sampleMeanDemand samples hk +
        (sampleDeviationFactor samples *ᵥ (0 : Fin (M + 1) → ℝ)) hk) <
      Γ * ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk := by
  simp only [Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  exact ⟨fun hk ↦ ⟨sub_neg.mpr (hind hk).1, sub_pos.mpr (hind hk).2⟩,
    fun h ↦ ⟨sub_neg.mpr (hper h).1, sub_pos.mpr (hper h).2⟩, by nlinarith⟩

/-- Under the strict-slack conditions of `sampleMeanDemand_strict_polyhedral_slack`, the zero
perturbation `0 : Fin (M + 1) → ℝ` lies in the topological interior of
`samplePolyhedralSet samples Γ`. -/
theorem mem_interior_samplePolyhedralSet_zero
    (samples : Fin (M + 1) → (H_idx × K_idx → ℝ)) {Γ : ℝ} (hΓ : 1 < Γ)
    (htot : 0 < ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk)
    (hind : ∀ hk : H_idx × K_idx,
      sampleLowerBound samples hk < sampleMeanDemand samples hk ∧
        sampleMeanDemand samples hk < sampleUpperBound samples hk)
    (hper : ∀ h : H_idx,
      samplePeriodLowerBound samples h < ∑ k : K_idx, sampleMeanDemand samples (h, k) ∧
        ∑ k : K_idx, sampleMeanDemand samples (h, k) < samplePeriodUpperBound samples h) :
    (0 : Fin (M + 1) → ℝ) ∈ interior (samplePolyhedralSet samples Γ) := by
  let dVec (z : Fin (M + 1) → ℝ) (hk : H_idx × K_idx) : ℝ :=
    sampleMeanDemand samples hk + (sampleDeviationFactor samples *ᵥ z) hk
  have hd_cont : ∀ hk : H_idx × K_idx, Continuous (fun z ↦ dVec z hk) := fun hk ↦ by
    simp only [dVec, Matrix.mulVec, dotProduct]; fun_prop
  let U : Set (Fin (M + 1) → ℝ) :=
    (⋂ hk : H_idx × K_idx,
      {z | sampleLowerBound samples hk < dVec z hk} ∩
        {z | dVec z hk < sampleUpperBound samples hk}) ∩
    (⋂ h : H_idx,
      {z | samplePeriodLowerBound samples h < ∑ k : K_idx, dVec z (h, k)} ∩
        {z | ∑ k : K_idx, dVec z (h, k) < samplePeriodUpperBound samples h}) ∩
    {z | ∑ hk : H_idx × K_idx, dVec z hk < Γ * ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk}
  have hU_open : IsOpen U := by
    refine ((isOpen_iInter_of_finite fun hk ↦ ?_).inter
      (isOpen_iInter_of_finite fun h ↦ ?_)).inter ?_
    · exact (isOpen_lt continuous_const (hd_cont hk)).inter
        (isOpen_lt (hd_cont hk) continuous_const)
    · have hsum_cont : Continuous (fun z ↦ ∑ k : K_idx, dVec z (h, k)) :=
        continuous_finsetSum Finset.univ fun k _ ↦ hd_cont (h, k)
      exact (isOpen_lt continuous_const hsum_cont).inter (isOpen_lt hsum_cont continuous_const)
    · exact isOpen_lt (continuous_finsetSum Finset.univ fun hk _ ↦ hd_cont hk) continuous_const
  have hU_sub : U ⊆ samplePolyhedralSet samples Γ := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2 h3
    exact ⟨fun hk ↦ ⟨(h1 hk).1.le, (h1 hk).2.le⟩,
      fun h ↦ ⟨(h2 h).1.le, (h2 h).2.le⟩, h3.le⟩
  have h0_mem : (0 : Fin (M + 1) → ℝ) ∈ U := by
    have htot_lt : ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk <
        Γ * ∑ hk : H_idx × K_idx, sampleMeanDemand samples hk := by nlinarith
    simp only [U, dVec, Matrix.mulVec_zero, Pi.zero_apply, add_zero, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨⟨hind, hper⟩, htot_lt⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0_mem⟩

end PolyhedralInterior

end PeriodAndPolyhedralBounds

end SampleStatistics

/-- Concrete two-workday (`M = 1`) synthetic demand profile on `Fin 2 × Fin 2` demonstrating joint
inhabitation of all strict-slack polyhedral hypotheses at the case-study budget `Γ = 11 / 10`. -/
def twoDaySyntheticSamples (m : Fin 2) (hk : Fin 2 × Fin 2) : ℝ :=
  match m, hk.1, hk.2 with
  | 0, 0, 0 => 80 | 0, 0, 1 => 120 | 0, 1, 0 => 90 | 0, 1, 1 => 110
  | 1, 0, 0 => 90 | 1, 0, 1 => 140 | 1, 1, 0 => 70 | 1, 1, 1 => 120

/-- Non-vacuity witness: `0 : Fin 2 → ℝ` belongs to the interior of
`samplePolyhedralSet twoDaySyntheticSamples (11 / 10)`. -/
theorem mem_interior_samplePolyhedralSet_twoDaySyntheticSamples :
    (0 : Fin 2 → ℝ) ∈ interior (samplePolyhedralSet twoDaySyntheticSamples (11 / 10)) := by
  refine mem_interior_samplePolyhedralSet_zero twoDaySyntheticSamples (by norm_num) ?_ ?_ ?_
  · simp only [Fintype.sum_prod_type, sampleMeanDemand_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [twoDaySyntheticSamples]
  · rintro ⟨h, k⟩
    refine sampleLowerBound_lt_sampleMeanDemand_and_lt_of_ne twoDaySyntheticSamples
      (m₁ := 0) (m₂ := 1) ?_
    fin_cases h <;> fin_cases k <;> norm_num [twoDaySyntheticSamples]
  · intro h
    refine samplePeriodLowerBound_lt_sum_sampleMeanDemand_and_lt_of_ne twoDaySyntheticSamples
      (m₁ := 0) (m₂ := 1) ?_
    fin_cases h <;> norm_num [Fin.sum_univ_two, twoDaySyntheticSamples]

end DemandUncertaintyQuantification

end Papers.arxiv_2201_01437
