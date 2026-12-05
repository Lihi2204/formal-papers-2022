module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.OutageProbability

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# CLT Gaussian-Surrogate Probability Space, Table I Bridge, and Characteristic Functions

This module formalizes the Table I asymptotic Gaussian parameters, exact moment-matching identities
with the physical Rayleigh-fading space `channelMeasure`, canonical product-Gaussian surrogate
probability space `surrogateMeasure`, and exact repaired noncentral/central chi-squared
characteristic-function factorizations for the two-user hybrid reconfigurable intelligent surface
(RIS) over-the-air uplink NOMA system of Arslan et al. (`arXiv:2208.03582v1`) under standard Lean
axioms.

## Main declarations

* `tableIMeanA`, `tableIVarA`, `tableIVarB`, `tableIVarC`, `tableIMeanD`, `tableIVarD`,
  `integral_rvA_eq_tableIMeanA`, `variance_rvA_eq_tableIVarA`,
  `variance_re_rvB_eq_tableIVarB_div_two`, `variance_im_rvB_eq_tableIVarB_div_two`,
  `variance_re_rvC_eq_tableIVarC_div_two`, `variance_im_rvC_eq_tableIVarC_div_two`,
  `integral_rvD_eq_tableIMeanD`, `variance_rvD_eq_tableIVarD`: Table I mean and variance parameters
  and exact moment-matching identities with `channelMeasure`.
* `SurrogateIndex`, `SurrogateOmega`, `surrogateMean`, `surrogateVar`, `surrogateMeasure`,
  `surrA`, `surrB`, `surrC`, `surrD`, `surrE`, `surrSINROne`, `surrSINRTwo`, `surrG1`, `surrG2`,
  `surrogateOutageProbOne`, `surrogateOutageProbTwo`: canonical product-Gaussian surrogate space and
  surrogate SINR/outage probability definitions.
* `charFun_surrSignalOne`, `charFun_surrSignalTwo`, `charFun_surrAmpNoise`, `surrG1CF`, `surrG2CF`,
  `charFun_surrG1`, `charFun_surrG2`: exact repaired noncentral/central chi-squared characteristic
  functions and multiplicative factorizations on `surrogateMeasure`.

## Source correspondence

Corresponds to `main.tex`, Section III ("Theoretical Outage
Probability Analysis"):
* Table I: `tableIMeanA`, `tableIVarA`, `tableIVarB`, `tableIVarC`,
  `tableIMeanD`, `tableIVarD`, and moment-bridge theorems to `ChannelMoments`.
* Eq.: `surrSINROne_lt_iff_surrG1_lt`, `surrSINRTwo_lt_iff_surrG2_lt`,
  `surrogateOutageProbOne_eq_measureReal_surrG1_lt`,
  `surrogateOutageProbTwo_eq_measureReal_surrG2_lt`.
* Eq.: `charFun_surrAmpNoise`.
* Eq. (, repaired): `charFun_surrSignalOne`, `charFun_surrSignalTwo`.
* Eq.: `surrG1CF`, `surrG2CF`, `charFun_surrG1`, `charFun_surrG2`.

## Formalization Notes

* Uses the repaired square-root exponent `-(1 / 2)` from `noncentralCentralSumCF` in place of the
  literal denominator of Eq., and evaluates Eq. on the canonical
  CLT independent-Gaussian surrogate measure `surrogateMeasure` (whereas finite-`M`
  non-factorization on the physical fading space is proved in `OutageProbability`).
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Table I Asymptotic Gaussian Parameters and Moment Bridge -/

/-- Asymptotic surrogate mean `sqrt(alpha) * M * π * sqrt(sigmaSqH1) * sqrt(sigmaSqHBS) / 4` of `A`.
-/
def tableIMeanA (sys : HybridRISSystem) (v : ChannelVariances) : ℝ :=
  Real.sqrt sys.alpha * sys.M * Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4

/-- Definitional unfolding lemma for `tableIMeanA`. -/
theorem tableIMeanA_def (sys : HybridRISSystem) (v : ChannelVariances) :
    tableIMeanA sys v =
      Real.sqrt sys.alpha * sys.M * Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4 :=
  rfl

/-- Asymptotic surrogate variance `alpha * M * sigmaSqH1 * sigmaSqHBS * (1 - π^2 / 16)` of `A`. -/
def tableIVarA (sys : HybridRISSystem) (v : ChannelVariances) : ℝ :=
  sys.alpha * sys.M * v.sigmaSqH1 * v.sigmaSqHBS * (1 - Real.pi ^ 2 / 16)

/-- Definitional unfolding lemma for `tableIVarA`. -/
theorem tableIVarA_def (sys : HybridRISSystem) (v : ChannelVariances) :
    tableIVarA sys v = sys.alpha * sys.M * v.sigmaSqH1 * v.sigmaSqHBS * (1 - Real.pi ^ 2 / 16) :=
  rfl

/-- Asymptotic surrogate complex variance `N * sigmaSqG1 * sigmaSqGBS` of `B`. -/
def tableIVarB (sys : HybridRISSystem) (v : ChannelVariances) : ℝ :=
  sys.N * v.sigmaSqG1 * v.sigmaSqGBS

/-- Definitional unfolding lemma for `tableIVarB`. -/
theorem tableIVarB_def (sys : HybridRISSystem) (v : ChannelVariances) :
    tableIVarB sys v = sys.N * v.sigmaSqG1 * v.sigmaSqGBS :=
  rfl

/-- Asymptotic surrogate complex variance `alpha * M * sigmaSqH2 * sigmaSqHBS` of `C`. -/
def tableIVarC (sys : HybridRISSystem) (v : ChannelVariances) : ℝ :=
  sys.alpha * sys.M * v.sigmaSqH2 * v.sigmaSqHBS

/-- Definitional unfolding lemma for `tableIVarC`. -/
theorem tableIVarC_def (sys : HybridRISSystem) (v : ChannelVariances) :
    tableIVarC sys v = sys.alpha * sys.M * v.sigmaSqH2 * v.sigmaSqHBS :=
  rfl

/-- Asymptotic surrogate mean `N * π * sqrt(sigmaSqG2) * sqrt(sigmaSqGBS) / 4` of `D`. -/
def tableIMeanD (sys : HybridRISSystem) (v : ChannelVariances) : ℝ :=
  sys.N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4

/-- Definitional unfolding lemma for `tableIMeanD`. -/
theorem tableIMeanD_def (sys : HybridRISSystem) (v : ChannelVariances) :
    tableIMeanD sys v = sys.N * Real.pi * Real.sqrt v.sigmaSqG2 * Real.sqrt v.sigmaSqGBS / 4 :=
  rfl

/-- Asymptotic surrogate variance `N * sigmaSqG2 * sigmaSqGBS * (1 - π^2 / 16)` of `D`. -/
def tableIVarD (sys : HybridRISSystem) (v : ChannelVariances) : ℝ :=
  sys.N * v.sigmaSqG2 * v.sigmaSqGBS * (1 - Real.pi ^ 2 / 16)

/-- Definitional unfolding lemma for `tableIVarD`. -/
theorem tableIVarD_def (sys : HybridRISSystem) (v : ChannelVariances) :
    tableIVarD sys v = sys.N * v.sigmaSqG2 * v.sigmaSqGBS * (1 - Real.pi ^ 2 / 16) :=
  rfl

private lemma one_sub_pi_sq_div_sixteen_pos : 0 < 1 - Real.pi ^ 2 / 16 := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Non-negativity of `tableIVarA`. -/
theorem tableIVarA_nonneg (sys : HybridRISSystem) (v : ChannelVariances) :
    0 ≤ tableIVarA sys v := by
  rw [tableIVarA_def]
  have h1 : 0 ≤ sys.alpha * sys.M * v.sigmaSqH1 * v.sigmaSqHBS := by
    have := sys.hAlpha; have := v.hH1; have := v.hHBS; positivity
  exact mul_nonneg h1 one_sub_pi_sq_div_sixteen_pos.le

/-- Positivity of `tableIVarA` when `0 < sys.M`, `0 < sys.alpha`, `0 < v.sigmaSqH1`, and
`0 < v.sigmaSqHBS`. -/
theorem tableIVarA_pos (sys : HybridRISSystem) (v : ChannelVariances)
    (hM : 0 < sys.M) (hAlpha : 0 < sys.alpha) (hH1 : 0 < v.sigmaSqH1) (hHBS : 0 < v.sigmaSqHBS) :
    0 < tableIVarA sys v := by
  rw [tableIVarA_def]
  exact mul_pos (by positivity) one_sub_pi_sq_div_sixteen_pos

/-- Non-negativity of `tableIVarB`. -/
theorem tableIVarB_nonneg (sys : HybridRISSystem) (v : ChannelVariances) :
    0 ≤ tableIVarB sys v := by
  rw [tableIVarB_def]
  have := v.hG1; have := v.hGBS; positivity

/-- Positivity of `tableIVarB` when `0 < sys.N`, `0 < v.sigmaSqG1`, and `0 < v.sigmaSqGBS`. -/
theorem tableIVarB_pos (sys : HybridRISSystem) (v : ChannelVariances)
    (hN : 0 < sys.N) (hG1 : 0 < v.sigmaSqG1) (hGBS : 0 < v.sigmaSqGBS) :
    0 < tableIVarB sys v := by
  rw [tableIVarB_def]; positivity

/-- Non-negativity of `tableIVarC`. -/
theorem tableIVarC_nonneg (sys : HybridRISSystem) (v : ChannelVariances) :
    0 ≤ tableIVarC sys v := by
  rw [tableIVarC_def]
  have := sys.hAlpha; have := v.hH2; have := v.hHBS; positivity

/-- Positivity of `tableIVarC` when `0 < sys.M`, `0 < sys.alpha`, `0 < v.sigmaSqH2`, and
`0 < v.sigmaSqHBS`. -/
theorem tableIVarC_pos (sys : HybridRISSystem) (v : ChannelVariances)
    (hM : 0 < sys.M) (hAlpha : 0 < sys.alpha) (hH2 : 0 < v.sigmaSqH2) (hHBS : 0 < v.sigmaSqHBS) :
    0 < tableIVarC sys v := by
  rw [tableIVarC_def]; positivity

/-- Non-negativity of `tableIVarD`. -/
theorem tableIVarD_nonneg (sys : HybridRISSystem) (v : ChannelVariances) :
    0 ≤ tableIVarD sys v := by
  rw [tableIVarD_def]
  have h1 : 0 ≤ (sys.N : ℝ) * v.sigmaSqG2 * v.sigmaSqGBS := by
    have := v.hG2; have := v.hGBS; positivity
  exact mul_nonneg h1 one_sub_pi_sq_div_sixteen_pos.le

/-- Positivity of `tableIVarD` when `0 < sys.N`, `0 < v.sigmaSqG2`, and `0 < v.sigmaSqGBS`. -/
theorem tableIVarD_pos (sys : HybridRISSystem) (v : ChannelVariances)
    (hN : 0 < sys.N) (hG2 : 0 < v.sigmaSqG2) (hGBS : 0 < v.sigmaSqGBS) :
    0 < tableIVarD sys v := by
  rw [tableIVarD_def]
  exact mul_pos (by positivity) one_sub_pi_sq_div_sixteen_pos

/-- Exact moment bridge: `tableIMeanA` equals the exact mean of `rvA` on `channelMeasure`. -/
theorem integral_rvA_eq_tableIMeanA (sys : HybridRISSystem) (v : ChannelVariances) :
    ∫ ω, rvA sys.alpha (toChannelRealization ω) ∂channelMeasure sys.M sys.N v =
      tableIMeanA sys v :=
  integral_rvA sys.M sys.N v sys.alpha

/-- Exact moment bridge: `tableIVarA` equals the exact variance of `rvA` on `channelMeasure`. -/
theorem variance_rvA_eq_tableIVarA (sys : HybridRISSystem) (v : ChannelVariances) :
    variance (fun ω ↦ rvA sys.alpha (toChannelRealization ω)) (channelMeasure sys.M sys.N v) =
      tableIVarA sys v :=
  variance_rvA sys.M sys.N v sys.hAlpha

/-- Exact moment bridge: `tableIVarB / 2` equals the variance of `(rvB ...).re` on `channelMeasure`.
-/
theorem variance_re_rvB_eq_tableIVarB_div_two (sys : HybridRISSystem) (v : ChannelVariances) :
    variance (fun ω ↦ (rvB (toChannelRealization ω)).re) (channelMeasure sys.M sys.N v) =
      tableIVarB sys v / 2 :=
  variance_re_rvB sys.M sys.N v

/-- Exact moment bridge: `tableIVarB / 2` equals the variance of `(rvB ...).im` on `channelMeasure`.
-/
theorem variance_im_rvB_eq_tableIVarB_div_two (sys : HybridRISSystem) (v : ChannelVariances) :
    variance (fun ω ↦ (rvB (toChannelRealization ω)).im) (channelMeasure sys.M sys.N v) =
      tableIVarB sys v / 2 :=
  variance_im_rvB sys.M sys.N v

/-- Exact moment bridge: `tableIVarC / 2` equals the variance of `(rvC ...).re` on `channelMeasure`.
-/
theorem variance_re_rvC_eq_tableIVarC_div_two (sys : HybridRISSystem) (v : ChannelVariances) :
    variance (fun ω ↦ (rvC sys.alpha (toChannelRealization ω)).re) (channelMeasure sys.M sys.N v) =
      tableIVarC sys v / 2 :=
  variance_re_rvC sys.M sys.N v sys.hAlpha

/-- Exact moment bridge: `tableIVarC / 2` equals the variance of `(rvC ...).im` on `channelMeasure`.
-/
theorem variance_im_rvC_eq_tableIVarC_div_two (sys : HybridRISSystem) (v : ChannelVariances) :
    variance (fun ω ↦ (rvC sys.alpha (toChannelRealization ω)).im) (channelMeasure sys.M sys.N v) =
      tableIVarC sys v / 2 :=
  variance_im_rvC sys.M sys.N v sys.hAlpha

/-- Exact moment bridge: `tableIMeanD` equals the exact mean of `rvD` on `channelMeasure`. -/
theorem integral_rvD_eq_tableIMeanD (sys : HybridRISSystem) (v : ChannelVariances) :
    ∫ ω, rvD (toChannelRealization ω) ∂channelMeasure sys.M sys.N v = tableIMeanD sys v :=
  integral_rvD sys.M sys.N v

/-- Exact moment bridge: `tableIVarD` equals the exact variance of `rvD` on `channelMeasure`. -/
theorem variance_rvD_eq_tableIVarD (sys : HybridRISSystem) (v : ChannelVariances) :
    variance (fun ω ↦ rvD (toChannelRealization ω)) (channelMeasure sys.M sys.N v) =
      tableIVarD sys v :=
  variance_rvD sys.M sys.N v

/-! ### Canonical CLT Gaussian-Surrogate Probability Space -/

/-- Real coordinate index type for the CLT Gaussian-surrogate probability space with `M` active
elements. -/
inductive SurrogateIndex (M : ℕ) where
  /-- Real Gaussian coordinate for `A`. -/
  | reA
  /-- Real part coordinate of complex Gaussian `B`. -/
  | reB
  /-- Imaginary part coordinate of complex Gaussian `B`. -/
  | imB
  /-- Real part coordinate of complex Gaussian `C`. -/
  | reC
  /-- Imaginary part coordinate of complex Gaussian `C`. -/
  | imC
  /-- Real Gaussian coordinate for `D`. -/
  | reD
  /-- Real part coordinate of `E_m` at active element `m`. -/
  | reE (m : Fin M)
  /-- Imaginary part coordinate of `E_m` at active element `m`. -/
  | imE (m : Fin M)
  deriving DecidableEq, Fintype

/-- Canonical product sample space `SurrogateIndex M → ℝ` for the CLT Gaussian-surrogate model. -/
abbrev SurrogateOmega (M : ℕ) := SurrogateIndex M → ℝ

/-- Asymptotic Gaussian mean assigned to coordinate `idx : SurrogateIndex sys.M`. -/
def surrogateMean (sys : HybridRISSystem) (v : ChannelVariances) : SurrogateIndex sys.M → ℝ
  | .reA => tableIMeanA sys v
  | .reD => tableIMeanD sys v
  | _ => 0

@[simp] theorem surrogateMean_reA (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMean sys v .reA = tableIMeanA sys v := rfl
@[simp] theorem surrogateMean_reB (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMean sys v .reB = 0 := rfl
@[simp] theorem surrogateMean_imB (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMean sys v .imB = 0 := rfl
@[simp] theorem surrogateMean_reC (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMean sys v .reC = 0 := rfl
@[simp] theorem surrogateMean_imC (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMean sys v .imC = 0 := rfl
@[simp] theorem surrogateMean_reD (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMean sys v .reD = tableIMeanD sys v := rfl
@[simp] theorem surrogateMean_reE (sys : HybridRISSystem) (v : ChannelVariances) (m : Fin sys.M) :
    surrogateMean sys v (.reE m) = 0 := rfl
@[simp] theorem surrogateMean_imE (sys : HybridRISSystem) (v : ChannelVariances) (m : Fin sys.M) :
    surrogateMean sys v (.imE m) = 0 := rfl

/-- Asymptotic Gaussian variance assigned to coordinate `idx : SurrogateIndex sys.M`. -/
def surrogateVar (sys : HybridRISSystem) (v : ChannelVariances) : SurrogateIndex sys.M → ℝ
  | .reA => tableIVarA sys v
  | .reB => tableIVarB sys v / 2
  | .imB => tableIVarB sys v / 2
  | .reC => tableIVarC sys v / 2
  | .imC => tableIVarC sys v / 2
  | .reD => tableIVarD sys v
  | .reE _ => v.sigmaSqHBS / 2
  | .imE _ => v.sigmaSqHBS / 2

@[simp] theorem surrogateVar_reA (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateVar sys v .reA = tableIVarA sys v := rfl
@[simp] theorem surrogateVar_reB (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateVar sys v .reB = tableIVarB sys v / 2 := rfl
@[simp] theorem surrogateVar_imB (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateVar sys v .imB = tableIVarB sys v / 2 := rfl
@[simp] theorem surrogateVar_reC (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateVar sys v .reC = tableIVarC sys v / 2 := rfl
@[simp] theorem surrogateVar_imC (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateVar sys v .imC = tableIVarC sys v / 2 := rfl
@[simp] theorem surrogateVar_reD (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateVar sys v .reD = tableIVarD sys v := rfl
@[simp] theorem surrogateVar_reE (sys : HybridRISSystem) (v : ChannelVariances) (m : Fin sys.M) :
    surrogateVar sys v (.reE m) = v.sigmaSqHBS / 2 := rfl
@[simp] theorem surrogateVar_imE (sys : HybridRISSystem) (v : ChannelVariances) (m : Fin sys.M) :
    surrogateVar sys v (.imE m) = v.sigmaSqHBS / 2 := rfl

/-- Non-negativity of `surrogateVar sys v idx`. -/
theorem surrogateVar_nonneg (sys : HybridRISSystem) (v : ChannelVariances)
    (idx : SurrogateIndex sys.M) : 0 ≤ surrogateVar sys v idx := by
  cases idx with
  | reA => exact tableIVarA_nonneg sys v
  | reB => exact div_nonneg (tableIVarB_nonneg sys v) zero_le_two
  | imB => exact div_nonneg (tableIVarB_nonneg sys v) zero_le_two
  | reC => exact div_nonneg (tableIVarC_nonneg sys v) zero_le_two
  | imC => exact div_nonneg (tableIVarC_nonneg sys v) zero_le_two
  | reD => exact tableIVarD_nonneg sys v
  | reE _ => exact div_nonneg v.hHBS zero_le_two
  | imE _ => exact div_nonneg v.hHBS zero_le_two

/-- Product Gaussian probability measure on `SurrogateOmega sys.M` with coordinate means
`surrogateMean` and variances `surrogateVar` under mutual independence. -/
def surrogateMeasure (sys : HybridRISSystem) (v : ChannelVariances) :
    Measure (SurrogateOmega sys.M) :=
  Measure.pi fun idx ↦ gaussianReal (surrogateMean sys v idx) (surrogateVar sys v idx).toNNReal

/-- Definitional unfolding lemma for `surrogateMeasure`. -/
theorem surrogateMeasure_def (sys : HybridRISSystem) (v : ChannelVariances) :
    surrogateMeasure sys v =
      Measure.pi fun idx ↦
        gaussianReal (surrogateMean sys v idx) (surrogateVar sys v idx).toNNReal :=
  rfl

/-- `surrogateMeasure sys v` is a probability measure. -/
instance isProbabilityMeasure_surrogateMeasure (sys : HybridRISSystem) (v : ChannelVariances) :
    IsProbabilityMeasure (surrogateMeasure sys v) := by
  rw [surrogateMeasure_def]; infer_instance

/-- Mutual independence of all coordinate projections under `surrogateMeasure sys v`. -/
theorem iIndepFun_surrogateMeasure (sys : HybridRISSystem) (v : ChannelVariances) :
    iIndepFun (fun (idx : SurrogateIndex sys.M) (ω : SurrogateOmega sys.M) ↦ ω idx)
      (surrogateMeasure sys v) :=
  iIndepFun_pi (X := fun _ : SurrogateIndex sys.M ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Marginal Gaussian law of each coordinate under `surrogateMeasure sys v`. -/
theorem hasLaw_coord_surrogateMeasure (sys : HybridRISSystem) (v : ChannelVariances)
    (idx : SurrogateIndex sys.M) :
    HasLaw (fun ω : SurrogateOmega sys.M ↦ ω idx)
      (gaussianReal (surrogateMean sys v idx) (surrogateVar sys v idx).toNNReal)
      (surrogateMeasure sys v) where
  aemeasurable := (measurable_pi_apply idx).aemeasurable
  map_eq := (measurePreserving_eval _ idx).map_eq

/-- Pairwise independence of distinct coordinates under `surrogateMeasure sys v`. -/
theorem indepFun_coord_surrogateMeasure (sys : HybridRISSystem) (v : ChannelVariances)
    {idx₁ idx₂ : SurrogateIndex sys.M} (h : idx₁ ≠ idx₂) :
    IndepFun (fun ω : SurrogateOmega sys.M ↦ ω idx₁) (fun ω : SurrogateOmega sys.M ↦ ω idx₂)
      (surrogateMeasure sys v) :=
  (iIndepFun_surrogateMeasure sys v).indepFun h

/-- Disjoint-support block independence on `surrogateMeasure sys v`. -/
theorem indepFun_surrogate_of_support {sys : HybridRISSystem} {v : ChannelVariances}
    (S T : Set (SurrogateIndex sys.M)) (hST : Disjoint S T)
    {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {f : SurrogateOmega sys.M → γ} {g : SurrogateOmega sys.M → δ}
    (hf : Measurable f) (hg : Measurable g)
    (hfS : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hgT : ∀ ω₁ ω₂, (∀ i ∈ T, ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    IndepFun f g (surrogateMeasure sys v) := by
  classical
  let extendS : (S → ℝ) → SurrogateOmega sys.M := fun u i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0
  let extendT : (T → ℝ) → SurrogateOmega sys.M := fun u i ↦ if hi : i ∈ T then u ⟨i, hi⟩ else 0
  have hextS : Measurable extendS := measurable_pi_iff.mpr fun i ↦ by
    dsimp only [extendS]; split_ifs with hi
    · exact measurable_pi_apply (⟨i, hi⟩ : S)
    · exact measurable_const
  have hextT : Measurable extendT := measurable_pi_iff.mpr fun i ↦ by
    dsimp only [extendT]; split_ifs with hi
    · exact measurable_pi_apply (⟨i, hi⟩ : T)
    · exact measurable_const
  have hblk : IndepFun (fun ω : SurrogateOmega sys.M ↦ f (extendS fun i : S ↦ ω i))
      (fun ω : SurrogateOmega sys.M ↦ g (extendT fun i : T ↦ ω i)) (surrogateMeasure sys v) :=
    ((iIndepFun_surrogateMeasure sys v).indepFun_set S T hST measurable_pi_apply).comp
      (hf.comp hextS) (hg.comp hextT)
  refine hblk.congr (Eventually.of_forall fun ω ↦ hfS _ _ fun i hi ↦ ?_)
    (Eventually.of_forall fun ω ↦ hgT _ _ fun i hi ↦ ?_)
  · simp [extendS, hi]
  · simp [extendT, hi]

/-- Surrogate real random variable `A`. -/
def surrA {M : ℕ} (ω : SurrogateOmega M) : ℝ := ω .reA

/-- Surrogate complex random variable `B = ⟨Re B, Im B⟩`. -/
def surrB {M : ℕ} (ω : SurrogateOmega M) : ℂ := ⟨ω .reB, ω .imB⟩

/-- Surrogate complex random variable `C = ⟨Re C, Im C⟩`. -/
def surrC {M : ℕ} (ω : SurrogateOmega M) : ℂ := ⟨ω .reC, ω .imC⟩

/-- Surrogate real random variable `D`. -/
def surrD {M : ℕ} (ω : SurrogateOmega M) : ℝ := ω .reD

/-- Surrogate complex random variable `E_m` at active element `m`. -/
def surrE {M : ℕ} (ω : SurrogateOmega M) (m : Fin M) : ℂ := ⟨ω (.reE m), ω (.imE m)⟩

/-- Definitional unfolding lemma for `surrE`. -/
theorem surrE_def {M : ℕ} (ω : SurrogateOmega M) (m : Fin M) :
    surrE ω m = ⟨ω (.reE m), ω (.imE m)⟩ :=
  rfl

/-- Real-and-imaginary decomposition `‖surrE ω m‖^2 = ω (.reE m)^2 + ω (.imE m)^2`. -/
theorem norm_sq_surrE {M : ℕ} (ω : SurrogateOmega M) (m : Fin M) :
    ‖surrE ω m‖ ^ 2 = ω (.reE m) ^ 2 + ω (.imE m) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [surrE]; ring

/-- Real-and-imaginary decomposition
`‖(surrA ω : ℂ) + surrB ω‖^2 = (ω .reA + ω .reB)^2 + (ω .imB)^2`. -/
theorem norm_sq_surrA_add_surrB {M : ℕ} (ω : SurrogateOmega M) :
    ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 = (ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [surrA, surrB, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    zero_add]; ring

/-- Real-and-imaginary decomposition
`‖surrC ω + (surrD ω : ℂ)‖^2 = (ω .reC + ω .reD)^2 + (ω .imC)^2`. -/
theorem norm_sq_surrC_add_surrD {M : ℕ} (ω : SurrogateOmega M) :
    ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 = (ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [surrC, surrD, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    add_zero]; ring

/-- Surrogate SINR of user 1. -/
def surrSINROne (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) : ℝ :=
  sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 /
    (sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 +
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) + sys.W0)

/-- Definitional unfolding lemma for `surrSINROne`. -/
theorem surrSINROne_def (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) :
    surrSINROne sys ω =
      sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 /
        (sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 +
          sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) + sys.W0) :=
  rfl

/-- Surrogate SINR of user 2 under perfect SIC. -/
def surrSINRTwo (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) : ℝ :=
  sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 /
    (sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) + sys.W0)

/-- Definitional unfolding lemma for `surrSINRTwo`. -/
theorem surrSINRTwo_def (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) :
    surrSINRTwo sys ω =
      sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 /
        (sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) + sys.W0) :=
  rfl

/-- Surrogate difference-of-squares random variable `G_1` for user 1 at threshold `thresh`. -/
def surrG1 (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) (thresh : ℝ) : ℝ :=
  sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 -
    sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 * thresh -
    sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh

/-- Definitional unfolding lemma for `surrG1`. -/
theorem surrG1_def (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) (thresh : ℝ) :
    surrG1 sys ω thresh =
      sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 -
        sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 * thresh -
        sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh :=
  rfl

/-- Surrogate difference-of-squares random variable `G_2` for user 2 at threshold `thresh`. -/
def surrG2 (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) (thresh : ℝ) : ℝ :=
  sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 -
    sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh

/-- Definitional unfolding lemma for `surrG2`. -/
theorem surrG2_def (sys : HybridRISSystem) (ω : SurrogateOmega sys.M) (thresh : ℝ) :
    surrG2 sys ω thresh =
      sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 -
        sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh :=
  rfl

/-- Pointwise surrogate SINR threshold equivalence for user 1 (`0 < sys.W0`). -/
theorem surrSINROne_lt_iff_surrG1_lt (sys : HybridRISSystem) (ω : SurrogateOmega sys.M)
    (hW0 : 0 < sys.W0) (thresh : ℝ) :
    surrSINROne sys ω < thresh ↔ surrG1 sys ω thresh < sys.W0 * thresh := by
  rw [surrSINROne_def, surrG1_def]
  have hden : 0 < sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 +
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) + sys.W0 := by
    have h1 : 0 ≤ sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 := mul_nonneg sys.hPt (sq_nonneg _)
    have h2 : 0 ≤ sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2 :=
      mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Pointwise surrogate SINR threshold equivalence for user 2 (`0 < sys.W0`). -/
theorem surrSINRTwo_lt_iff_surrG2_lt (sys : HybridRISSystem) (ω : SurrogateOmega sys.M)
    (hW0 : 0 < sys.W0) (thresh : ℝ) :
    surrSINRTwo sys ω < thresh ↔ surrG2 sys ω thresh < sys.W0 * thresh := by
  rw [surrSINRTwo_def, surrG2_def]
  have hden : 0 < sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) + sys.W0 := by
    have h2 : 0 ≤ sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2 :=
      mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- CLT Gaussian-surrogate outage probability of user 1 at target rate `r1`. -/
def surrogateOutageProbOne (sys : HybridRISSystem) (v : ChannelVariances) (r1 : ℝ) : ℝ :=
  (surrogateMeasure sys v).real {ω | surrSINROne sys ω < rateThresholdToSINR r1}

/-- Definitional unfolding lemma for `surrogateOutageProbOne`. -/
theorem surrogateOutageProbOne_def (sys : HybridRISSystem) (v : ChannelVariances) (r1 : ℝ) :
    surrogateOutageProbOne sys v r1 =
      (surrogateMeasure sys v).real {ω | surrSINROne sys ω < rateThresholdToSINR r1} :=
  rfl

/-- CLT Gaussian-surrogate outage probability of user 2 under perfect SIC at target rate `r2`. -/
def surrogateOutageProbTwo (sys : HybridRISSystem) (v : ChannelVariances) (r2 : ℝ) : ℝ :=
  (surrogateMeasure sys v).real {ω | surrSINRTwo sys ω < rateThresholdToSINR r2}

/-- Definitional unfolding lemma for `surrogateOutageProbTwo`. -/
theorem surrogateOutageProbTwo_def (sys : HybridRISSystem) (v : ChannelVariances) (r2 : ℝ) :
    surrogateOutageProbTwo sys v r2 =
      (surrogateMeasure sys v).real {ω | surrSINRTwo sys ω < rateThresholdToSINR r2} :=
  rfl

/-- `surrogateOutageProbOne` equals `P(surrG1 < W0 * (2^r1 - 1))` (`0 < sys.W0`). -/
theorem surrogateOutageProbOne_eq_measureReal_surrG1_lt (sys : HybridRISSystem)
    (v : ChannelVariances) (hW0 : 0 < sys.W0) (r1 : ℝ) :
    surrogateOutageProbOne sys v r1 =
      (surrogateMeasure sys v).real
        {ω | surrG1 sys ω (rateThresholdToSINR r1) < sys.W0 * rateThresholdToSINR r1} := by
  rw [surrogateOutageProbOne_def]; congr 1; ext ω
  exact surrSINROne_lt_iff_surrG1_lt sys ω hW0 (rateThresholdToSINR r1)

/-- `surrogateOutageProbTwo` equals `P(surrG2 < W0 * (2^r2 - 1))` (`0 < sys.W0`). -/
theorem surrogateOutageProbTwo_eq_measureReal_surrG2_lt (sys : HybridRISSystem)
    (v : ChannelVariances) (hW0 : 0 < sys.W0) (r2 : ℝ) :
    surrogateOutageProbTwo sys v r2 =
      (surrogateMeasure sys v).real
        {ω | surrG2 sys ω (rateThresholdToSINR r2) < sys.W0 * rateThresholdToSINR r2} := by
  rw [surrogateOutageProbTwo_def]; congr 1; ext ω
  exact surrSINRTwo_lt_iff_surrG2_lt sys ω hW0 (rateThresholdToSINR r2)

/-! ### Characteristic Functions on `surrogateMeasure` (Eqs. (7)–(9)) -/

/-- Gaussian law of `ω .reA + ω .reB` on `surrogateMeasure sys v`. -/
theorem hasLaw_reA_add_reB (sys : HybridRISSystem) (v : ChannelVariances) :
    HasLaw (fun ω : SurrogateOmega sys.M ↦ ω .reA + ω .reB)
      (gaussianReal (tableIMeanA sys v) (tableIVarA sys v + tableIVarB sys v / 2).toNNReal)
      (surrogateMeasure sys v) where
  aemeasurable := by fun_prop
  map_eq := by
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (indepFun_coord_surrogateMeasure sys v (by intro h; cases h))
      (hasLaw_coord_surrogateMeasure sys v .reA)
      (hasLaw_coord_surrogateMeasure sys v .reB)
    simp only [surrogateMean_reA, surrogateMean_reB, add_zero, surrogateVar_reA,
      surrogateVar_reB, ← Real.toNNReal_add (tableIVarA_nonneg sys v)
        (div_nonneg (tableIVarB_nonneg sys v) zero_le_two)] at h ⊢
    exact h

/-- Gaussian law of `ω .reC + ω .reD` on `surrogateMeasure sys v`. -/
theorem hasLaw_reC_add_reD (sys : HybridRISSystem) (v : ChannelVariances) :
    HasLaw (fun ω : SurrogateOmega sys.M ↦ ω .reC + ω .reD)
      (gaussianReal (tableIMeanD sys v) (tableIVarC sys v / 2 + tableIVarD sys v).toNNReal)
      (surrogateMeasure sys v) where
  aemeasurable := by fun_prop
  map_eq := by
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (indepFun_coord_surrogateMeasure sys v (by intro h; cases h))
      (hasLaw_coord_surrogateMeasure sys v .reC)
      (hasLaw_coord_surrogateMeasure sys v .reD)
    simp only [surrogateMean_reC, surrogateMean_reD, zero_add, surrogateVar_reC,
      surrogateVar_reD, ← Real.toNNReal_add (div_nonneg (tableIVarC_nonneg sys v) zero_le_two)
        (tableIVarD_nonneg sys v)] at h ⊢
    exact h

/-- Characteristic function of `c * ‖(surrA ω : ℂ) + surrB ω‖^2` on `surrogateMeasure sys v`
when `0 < tableIVarB sys v`. -/
theorem charFun_surrSignalOne (sys : HybridRISSystem) (v : ChannelVariances)
    (hB : 0 < tableIVarB sys v) (c w : ℝ) :
    charFun ((surrogateMeasure sys v).map (fun ω ↦ c * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2)) w =
      noncentralCentralSumCF (tableIMeanA sys v)
        (tableIVarA sys v + tableIVarB sys v / 2) (tableIVarB sys v / 2) 1 (c * w) := by
  let s1 : ℝ := tableIVarA sys v + tableIVarB sys v / 2
  let s2 : ℝ := tableIVarB sys v / 2
  have hs1 : 0 < s1 := add_pos_of_nonneg_of_pos (tableIVarA_nonneg sys v) (half_pos hB)
  have hs2 : 0 < s2 := half_pos hB
  have hsum_eq : (fun ω : SurrogateOmega sys.M ↦ ‖(surrA ω : ℂ) + surrB ω‖ ^ 2) =
      fun ω ↦ (ω .reA + ω .reB) ^ 2 + ∑ _ : Fin 1, (ω .imB) ^ 2 := by
    ext ω; rw [norm_sq_surrA_add_surrB, Fin.sum_univ_one]
  have hm : AEMeasurable (fun ω : SurrogateOmega sys.M ↦ ‖(surrA ω : ℂ) + surrB ω‖ ^ 2)
      (surrogateMeasure sys v) :=
    (by rw [hsum_eq]; fun_prop :
      Measurable fun ω : SurrogateOmega sys.M ↦ ‖(surrA ω : ℂ) + surrB ω‖ ^ 2).aemeasurable
  rw [charFun_map_mul_comp hm c w, hsum_eq]
  have hX1 : HasLaw (fun ω : SurrogateOmega sys.M ↦ ω .reA + ω .reB)
      (gaussianReal (tableIMeanA sys v) ((Real.sqrt s1) ^ 2).toNNReal)
      (surrogateMeasure sys v) := by
    rw [Real.sq_sqrt hs1.le]; exact hasLaw_reA_add_reB sys v
  have hY : ∀ _ : Fin 1, HasLaw (fun ω : SurrogateOmega sys.M ↦ ω .imB)
      (gaussianReal 0 ((Real.sqrt s2) ^ 2).toNNReal) (surrogateMeasure sys v) := fun _ ↦ by
    rw [Real.sq_sqrt hs2.le]; exact hasLaw_coord_surrogateMeasure sys v .imB
  have hindXY : IndepFun (fun ω : SurrogateOmega sys.M ↦ ω .reA + ω .reB)
      (fun ω : SurrogateOmega sys.M ↦ ∑ _ : Fin 1, (ω .imB) ^ 2) (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reA, .reB} {.imB}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl) h <;> simp at h)
      (by fun_prop) (by fun_prop)
      (fun _ _ h ↦ by rw [h .reA (by simp), h .reB (by simp)])
      (fun _ _ h ↦ by simp only [Fin.sum_univ_one]; rw [h .imB (by simp)])
  have hcf := charFun_sq_add_sum_sq_gaussianReal (Real.sqrt_pos.mpr hs1) (Real.sqrt_pos.mpr hs2)
    hX1 hY hindXY iIndepFun.of_subsingleton (c * w)
  rwa [Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le] at hcf

/-- Characteristic function of `c * ‖surrC ω + (surrD ω : ℂ)‖^2` on `surrogateMeasure sys v`
when `0 < tableIVarC sys v`. -/
theorem charFun_surrSignalTwo (sys : HybridRISSystem) (v : ChannelVariances)
    (hC : 0 < tableIVarC sys v) (c w : ℝ) :
    charFun ((surrogateMeasure sys v).map (fun ω ↦ c * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2)) w =
      noncentralCentralSumCF (tableIMeanD sys v)
        (tableIVarC sys v / 2 + tableIVarD sys v) (tableIVarC sys v / 2) 1 (c * w) := by
  let s1 : ℝ := tableIVarC sys v / 2 + tableIVarD sys v
  let s2 : ℝ := tableIVarC sys v / 2
  have hs1 : 0 < s1 := add_pos_of_pos_of_nonneg (half_pos hC) (tableIVarD_nonneg sys v)
  have hs2 : 0 < s2 := half_pos hC
  have hsum_eq : (fun ω : SurrogateOmega sys.M ↦ ‖surrC ω + (surrD ω : ℂ)‖ ^ 2) =
      fun ω ↦ (ω .reC + ω .reD) ^ 2 + ∑ _ : Fin 1, (ω .imC) ^ 2 := by
    ext ω; rw [norm_sq_surrC_add_surrD, Fin.sum_univ_one]
  have hm : AEMeasurable (fun ω : SurrogateOmega sys.M ↦ ‖surrC ω + (surrD ω : ℂ)‖ ^ 2)
      (surrogateMeasure sys v) :=
    (by rw [hsum_eq]; fun_prop :
      Measurable fun ω : SurrogateOmega sys.M ↦ ‖surrC ω + (surrD ω : ℂ)‖ ^ 2).aemeasurable
  rw [charFun_map_mul_comp hm c w, hsum_eq]
  have hX1 : HasLaw (fun ω : SurrogateOmega sys.M ↦ ω .reC + ω .reD)
      (gaussianReal (tableIMeanD sys v) ((Real.sqrt s1) ^ 2).toNNReal)
      (surrogateMeasure sys v) := by
    rw [Real.sq_sqrt hs1.le]; exact hasLaw_reC_add_reD sys v
  have hY : ∀ _ : Fin 1, HasLaw (fun ω : SurrogateOmega sys.M ↦ ω .imC)
      (gaussianReal 0 ((Real.sqrt s2) ^ 2).toNNReal) (surrogateMeasure sys v) := fun _ ↦ by
    rw [Real.sq_sqrt hs2.le]; exact hasLaw_coord_surrogateMeasure sys v .imC
  have hindXY : IndepFun (fun ω : SurrogateOmega sys.M ↦ ω .reC + ω .reD)
      (fun ω : SurrogateOmega sys.M ↦ ∑ _ : Fin 1, (ω .imC) ^ 2) (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reC, .reD} {.imC}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl) h <;> simp at h)
      (by fun_prop) (by fun_prop)
      (fun _ _ h ↦ by rw [h .reC (by simp), h .reD (by simp)])
      (fun _ _ h ↦ by simp only [Fin.sum_univ_one]; rw [h .imC (by simp)])
  have hcf := charFun_sq_add_sum_sq_gaussianReal (Real.sqrt_pos.mpr hs1) (Real.sqrt_pos.mpr hs2)
    hX1 hY hindXY iIndepFun.of_subsingleton (c * w)
  rwa [Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le] at hcf

/-- Central chi-squared characteristic function of `c * ∑ m, ‖surrE ω m‖^2` on
`surrogateMeasure sys v` when `0 < v.sigmaSqHBS`. -/
theorem charFun_surrAmpNoise (sys : HybridRISSystem) (v : ChannelVariances)
    (hHBS : 0 < v.sigmaSqHBS) (c w : ℝ) :
    charFun ((surrogateMeasure sys v).map (fun ω ↦ c * ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2)) w =
      (1 - Complex.I * ((c * w : ℝ) : ℂ) * (v.sigmaSqHBS : ℂ)) ^ (-(sys.M : ℂ)) := by
  let idxE : (_ : Fin sys.M) × Bool → SurrogateIndex sys.M :=
    fun p ↦ if p.2 then .reE p.1 else .imE p.1
  have hinj : Function.Injective idxE := by
    rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ h
    cases b₁ <;> cases b₂
    · dsimp only [idxE] at h; injection h with h'; exact Sigma.ext h' HEq.rfl
    · dsimp only [idxE] at h; cases h
    · dsimp only [idxE] at h; cases h
    · dsimp only [idxE] at h; injection h with h'; exact Sigma.ext h' HEq.rfl
  let σ : ℝ := Real.sqrt (v.sigmaSqHBS / 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (half_pos hHBS)
  have hσSq : σ ^ 2 = v.sigmaSqHBS / 2 := Real.sq_sqrt (half_pos hHBS).le
  have hsum_eq : (fun ω : SurrogateOmega sys.M ↦ ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) =
      fun ω ↦ ∑ p : (_ : Fin sys.M) × Bool, ω (idxE p) ^ 2 := by
    ext ω; rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_bool, norm_sq_surrE]
    simp [idxE]
  have hm : AEMeasurable (fun ω : SurrogateOmega sys.M ↦ ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2)
      (surrogateMeasure sys v) :=
    (by rw [hsum_eq]; fun_prop :
      Measurable fun ω : SurrogateOmega sys.M ↦ ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2).aemeasurable
  rw [charFun_map_mul_comp hm c w, hsum_eq]
  have hind : iIndepFun (fun (p : (_ : Fin sys.M) × Bool) (ω : SurrogateOmega sys.M) ↦ ω (idxE p))
      (surrogateMeasure sys v) :=
    (iIndepFun_surrogateMeasure sys v).precomp hinj
  have hlaw : ∀ p : (_ : Fin sys.M) × Bool,
      HasLaw (fun ω : SurrogateOmega sys.M ↦ ω (idxE p))
        (gaussianReal 0 (σ ^ 2).toNNReal) (surrogateMeasure sys v) := by
    rintro ⟨m, b⟩; rw [hσSq]; cases b
    · exact hasLaw_coord_surrogateMeasure sys v (.imE m)
    · exact hasLaw_coord_surrogateMeasure sys v (.reE m)
  have hcf := charFun_sum_sq_gaussianReal (μ := fun _ : (_ : Fin sys.M) × Bool ↦ (0 : ℝ))
    hσ hind hlaw (c * w)
  rw [hcf]
  have hcard : -(Fintype.card ((_ : Fin sys.M) × Bool) : ℂ) / 2 = -(sys.M : ℂ) := by
    simp only [Fintype.card_sigma, Fintype.card_bool, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hbase : 1 - 2 * Complex.I * ((c * w : ℝ) : ℂ) * (σ : ℂ) ^ 2 =
      1 - Complex.I * ((c * w : ℝ) : ℂ) * (v.sigmaSqHBS : ℂ) := by
    rw [← Complex.ofReal_pow, hσSq]; push_cast; ring
  rw [hcard, hbase]; simp

/-- Closed-form product characteristic function of `surrG1 sys · thresh` on `surrogateMeasure`. -/
def surrG1CF (sys : HybridRISSystem) (v : ChannelVariances) (thresh w : ℝ) : ℂ :=
  noncentralCentralSumCF (tableIMeanA sys v)
      (tableIVarA sys v + tableIVarB sys v / 2) (tableIVarB sys v / 2) 1 (sys.Pt * w) *
    noncentralCentralSumCF (tableIMeanD sys v)
      (tableIVarC sys v / 2 + tableIVarD sys v) (tableIVarC sys v / 2) 1
      (-(sys.Pt * thresh * w)) *
    (1 + Complex.I * (w : ℂ) *
      ((sys.sigmaZSq * sys.alpha * thresh * v.sigmaSqHBS : ℝ) : ℂ)) ^ (-(sys.M : ℂ))

/-- Definitional unfolding lemma for `surrG1CF`. -/
theorem surrG1CF_def (sys : HybridRISSystem) (v : ChannelVariances) (thresh w : ℝ) :
    surrG1CF sys v thresh w =
      noncentralCentralSumCF (tableIMeanA sys v)
          (tableIVarA sys v + tableIVarB sys v / 2) (tableIVarB sys v / 2) 1 (sys.Pt * w) *
        noncentralCentralSumCF (tableIMeanD sys v)
          (tableIVarC sys v / 2 + tableIVarD sys v) (tableIVarC sys v / 2) 1
          (-(sys.Pt * thresh * w)) *
        (1 + Complex.I * (w : ℂ) *
          ((sys.sigmaZSq * sys.alpha * thresh * v.sigmaSqHBS : ℝ) : ℂ)) ^ (-(sys.M : ℂ)) :=
  rfl

/-- Closed-form product characteristic function of `surrG2 sys · thresh` on `surrogateMeasure`. -/
def surrG2CF (sys : HybridRISSystem) (v : ChannelVariances) (thresh w : ℝ) : ℂ :=
  noncentralCentralSumCF (tableIMeanD sys v)
      (tableIVarC sys v / 2 + tableIVarD sys v) (tableIVarC sys v / 2) 1 (sys.Pt * w) *
    (1 + Complex.I * (w : ℂ) *
      ((sys.sigmaZSq * sys.alpha * thresh * v.sigmaSqHBS : ℝ) : ℂ)) ^ (-(sys.M : ℂ))

/-- Definitional unfolding lemma for `surrG2CF`. -/
theorem surrG2CF_def (sys : HybridRISSystem) (v : ChannelVariances) (thresh w : ℝ) :
    surrG2CF sys v thresh w =
      noncentralCentralSumCF (tableIMeanD sys v)
          (tableIVarC sys v / 2 + tableIVarD sys v) (tableIVarC sys v / 2) 1 (sys.Pt * w) *
        (1 + Complex.I * (w : ℂ) *
          ((sys.sigmaZSq * sys.alpha * thresh * v.sigmaSqHBS : ℝ) : ℂ)) ^ (-(sys.M : ℂ)) :=
  rfl

/-- Characteristic-function factorization identity for `surrG1` on `surrogateMeasure sys v`. -/
theorem charFun_surrG1 (sys : HybridRISSystem) (v : ChannelVariances)
    (hB : 0 < tableIVarB sys v) (hC : 0 < tableIVarC sys v) (hHBS : 0 < v.sigmaSqHBS)
    (thresh w : ℝ) :
    charFun ((surrogateMeasure sys v).map (fun ω ↦ surrG1 sys ω thresh)) w =
      surrG1CF sys v thresh w := by
  let T1 : SurrogateOmega sys.M → ℝ := fun ω ↦ sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2
  let T2 : SurrogateOmega sys.M → ℝ :=
    fun ω ↦ (sys.Pt * thresh) * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2
  let T3 : SurrogateOmega sys.M → ℝ :=
    fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) * ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2
  have hG : (fun ω ↦ surrG1 sys ω thresh) = fun ω ↦ T1 ω - T2 ω - T3 ω := by
    ext ω; dsimp only [surrG1, T1, T2, T3]; ring
  have h1_meas : Measurable T1 := by
    have hpt : T1 = fun ω ↦ sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2) := by
      ext ω; dsimp only [T1]; rw [norm_sq_surrA_add_surrB]
    rw [hpt]; fun_prop
  have h2_meas : Measurable T2 := by
    have hpt : T2 = fun ω ↦ (sys.Pt * thresh) * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) := by
      ext ω; dsimp only [T2]; rw [norm_sq_surrC_add_surrD]
    rw [hpt]; fun_prop
  have h3_meas : Measurable T3 := by
    have hpt : T3 = fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) := by
      ext ω; dsimp only [T3]
      have hE : (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) =
          ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [surrE]; ring
      rw [hE]
    rw [hpt]; fun_prop
  let S12 : Set (SurrogateIndex sys.M) := {.reA, .reB, .imB, .reC, .imC, .reD}
  let S3 : Set (SurrogateIndex sys.M) := {idx | ∃ m, idx = .reE m ∨ idx = .imE m}
  have h12 : IndepFun T1 T2 (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reA, .reB, .imB} {.reC, .imC, .reD}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl | rfl) h <;> simp at h)
      h1_meas h2_meas
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T1]; rw [norm_sq_surrA_add_surrB, norm_sq_surrA_add_surrB,
          h .reA (by simp), h .reB (by simp), h .imB (by simp)])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T2]; rw [norm_sq_surrC_add_surrD, norm_sq_surrC_add_surrD,
          h .reC (by simp), h .imC (by simp), h .reD (by simp)])
  have h123 : IndepFun (fun ω ↦ T1 ω - T2 ω) T3 (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support S12 S3
      (by rw [Set.disjoint_left]; rintro x hx ⟨m, rfl | rfl⟩ <;> simp [S12] at hx)
      (h1_meas.sub h2_meas) h3_meas
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T1, T2]
        rw [norm_sq_surrA_add_surrB, norm_sq_surrA_add_surrB, norm_sq_surrC_add_surrD,
          norm_sq_surrC_add_surrD, h .reA (by simp [S12]), h .reB (by simp [S12]),
          h .imB (by simp [S12]), h .reC (by simp [S12]), h .imC (by simp [S12]),
          h .reD (by simp [S12])])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T3]
        have hE : (∑ m : Fin sys.M, ‖surrE ω₁ m‖ ^ 2) = ∑ m : Fin sys.M, ‖surrE ω₂ m‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by
            simp only [surrE, h (.reE m) ⟨m, Or.inl rfl⟩, h (.imE m) ⟨m, Or.inr rfl⟩]
        rw [hE])
  rw [hG, charFun_sub_sub_of_indepFun h12 h123 h1_meas.aemeasurable h2_meas.aemeasurable
    h3_meas.aemeasurable w, charFun_surrSignalOne sys v hB sys.Pt w,
    charFun_surrSignalTwo sys v hC (sys.Pt * thresh) (-w),
    charFun_surrAmpNoise sys v hHBS (sys.sigmaZSq * sys.alpha * thresh) (-w), surrG1CF_def]
  have harg2 : sys.Pt * thresh * -w = -(sys.Pt * thresh * w) := by ring
  have harg3 : 1 - Complex.I * (((sys.sigmaZSq * sys.alpha * thresh * -w : ℝ) : ℂ)) *
      (v.sigmaSqHBS : ℂ) =
      1 + Complex.I * (w : ℂ) *
        ((sys.sigmaZSq * sys.alpha * thresh * v.sigmaSqHBS : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg2, harg3]

/-- Characteristic-function factorization identity for `surrG2` on `surrogateMeasure sys v`. -/
theorem charFun_surrG2 (sys : HybridRISSystem) (v : ChannelVariances)
    (hC : 0 < tableIVarC sys v) (hHBS : 0 < v.sigmaSqHBS) (thresh w : ℝ) :
    charFun ((surrogateMeasure sys v).map (fun ω ↦ surrG2 sys ω thresh)) w =
      surrG2CF sys v thresh w := by
  let T1 : SurrogateOmega sys.M → ℝ := fun ω ↦ sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2
  let T3 : SurrogateOmega sys.M → ℝ :=
    fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) * ∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2
  have hG : (fun ω ↦ surrG2 sys ω thresh) = fun ω ↦ T1 ω - T3 ω := by
    ext ω; dsimp only [surrG2, T1, T3]; ring
  have h1_meas : Measurable T1 := by
    have hpt : T1 = fun ω ↦ sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) := by
      ext ω; dsimp only [T1]; rw [norm_sq_surrC_add_surrD]
    rw [hpt]; fun_prop
  have h3_meas : Measurable T3 := by
    have hpt : T3 = fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) := by
      ext ω; dsimp only [T3]
      have hE : (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) =
          ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [surrE]; ring
      rw [hE]
    rw [hpt]; fun_prop
  have h13 : IndepFun T1 T3 (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reC, .imC, .reD} {idx | ∃ m, idx = .reE m ∨ idx = .imE m}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl | rfl) ⟨m, h | h⟩ <;> cases h)
      h1_meas h3_meas
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T1]; rw [norm_sq_surrC_add_surrD, norm_sq_surrC_add_surrD,
          h .reC (by simp), h .imC (by simp), h .reD (by simp)])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T3]
        have hE : (∑ m : Fin sys.M, ‖surrE ω₁ m‖ ^ 2) = ∑ m : Fin sys.M, ‖surrE ω₂ m‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by
            simp only [surrE, h (.reE m) ⟨m, Or.inl rfl⟩, h (.imE m) ⟨m, Or.inr rfl⟩]
        rw [hE])
  rw [hG, charFun_sub_indepFun h13 h1_meas.aemeasurable h3_meas.aemeasurable w,
    charFun_surrSignalTwo sys v hC sys.Pt w,
    charFun_surrAmpNoise sys v hHBS (sys.sigmaZSq * sys.alpha * thresh) (-w), surrG2CF_def]
  have harg3 : 1 - Complex.I * (((sys.sigmaZSq * sys.alpha * thresh * -w : ℝ) : ℂ)) *
      (v.sigmaSqHBS : ℂ) =
      1 + Complex.I * (w : ℂ) *
        ((sys.sigmaZSq * sys.alpha * thresh * v.sigmaSqHBS : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg3]

end

end

end Papers.arxiv_2208_03582
