module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Biased Gradient Oracles and Conditional Expectation Bridges

Formalizes deterministic `δ`-inexact gradient oracles and stochastic `(δ, σ²)`-biased gradient
oracles together with Hilbert `L²` conditional-expectation Pythagorean identities and
independence/Fubini bridges in Lean with standard axioms for Kuruzov–Alkousa–Stonyakin–Gasnikov
(`arXiv:2210.03810v2`).

## Main declarations

* **Deterministic and stochastic biased gradient oracles**:
  `Papers.«arxiv-2210.03810».IsDetBiasedOracle`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle`,
  `Papers.«arxiv-2210.03810».IsDetBiasedOracle.isBiasedGradOracle`,
  `Papers.«arxiv-2210.03810».oracleMean`.
* **Hilbert `L²` conditional expectation identities**:
  `Papers.«arxiv-2210.03810».condExp_sub_self_ae_eq_zero`,
  `Papers.«arxiv-2210.03810».integral_norm_condExp_sub_sq_add_noise_sq`,
  `Papers.«arxiv-2210.03810».integral_norm_condExp_le_of_condExp_sub_zero`.
* **Independence and Fubini bridges for random oracle draws**:
  `Papers.«arxiv-2210.03810».stronglyMeasurable_oracleMean`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle.memLp_oracleMean_comp`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle.memLp_comp`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle.integral_noise_sq_le`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle.integral_norm_sub_sq_eq`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle.condExp_sub_oracleMean_eq_zero`,
  `Papers.«arxiv-2210.03810».IsBiasedGradOracle.condExp_linear_sub_oracleMean_eq_zero`.

## Source correspondence

Read against `main.tex` (Section 2.1, `arXiv:2210.03810v2`):

* Definition 2.4 (`\label{BGO_def}`, biased gradient oracle): `IsDetBiasedOracle`,
  `IsBiasedGradOracle`, `IsDetBiasedOracle.isBiasedGradOracle`, `oracleMean`.
* Conditional expectation and Fubini decompositions used in the stochastic decentralized gradient
  and saddle-point analyses (Sections 2.1, 3, and 4): `HilbertCondExp` and `OracleBridge`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Deterministic and Stochastic Biased Gradient Oracles -/

section BiasedOracles
section OracleDefs

/-- Deterministic `δ`-inexact gradient oracle: `0 ≤ δ` and `‖gTil x - g x‖ ≤ δ` everywhere. -/
def IsDetBiasedOracle {α F : Type*} [SeminormedAddCommGroup F] (δ : ℝ) (g gTil : α → F) : Prop :=
  0 ≤ δ ∧ ∀ x : α, ‖gTil x - g x‖ ≤ δ

/-- Defining condition for `IsDetBiasedOracle`. -/
theorem isDetBiasedOracle_def {α F : Type*} [SeminormedAddCommGroup F] (δ : ℝ) (g gTil : α → F) :
    IsDetBiasedOracle δ g gTil = (0 ≤ δ ∧ ∀ x : α, ‖gTil x - g x‖ ≤ δ) := rfl

/-- Characterization of `IsDetBiasedOracle`. -/
@[simp, grind =] theorem isDetBiasedOracle_iff {α F : Type*} [SeminormedAddCommGroup F] {δ : ℝ}
    {g gTil : α → F} : IsDetBiasedOracle δ g gTil ↔ 0 ≤ δ ∧ ∀ x : α, ‖gTil x - g x‖ ≤ δ := Iff.rfl

/-- Stochastic `(δ, σ²)`-biased gradient oracle: `0 ≤ δ`, `0 ≤ σ`, `gTil x ∈ L²(D)`,
`‖E_ξ[gTil x ξ] - g x‖ ≤ δ`, and `E_ξ[‖gTil x ξ - E_ξ[gTil x ξ]‖²] ≤ σ²` for all `x`. -/
def IsBiasedGradOracle {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (δ σ : ℝ) (g : α → F) (D : MeasureTheory.Measure Ξ) (gTil : α → Ξ → F) :
    Prop := 0 ≤ δ ∧ 0 ≤ σ ∧ (∀ x : α, MeasureTheory.MemLp (gTil x) 2 D) ∧
    (∀ x : α, ‖∫ z, gTil x z ∂D - g x‖ ≤ δ) ∧
    (∀ x : α, ∫ z, ‖gTil x z - ∫ z', gTil x z' ∂D‖ ^ 2 ∂D ≤ σ ^ 2)

/-- Defining condition for `IsBiasedGradOracle`. -/
theorem isBiasedGradOracle_def {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (δ σ : ℝ) (g : α → F) (D : MeasureTheory.Measure Ξ) (gTil : α → Ξ → F) :
    IsBiasedGradOracle δ σ g D gTil = (0 ≤ δ ∧ 0 ≤ σ ∧
      (∀ x : α, MeasureTheory.MemLp (gTil x) 2 D) ∧ (∀ x : α, ‖∫ z, gTil x z ∂D - g x‖ ≤ δ) ∧
      (∀ x : α, ∫ z, ‖gTil x z - ∫ z', gTil x z' ∂D‖ ^ 2 ∂D ≤ σ ^ 2)) := rfl

/-- Characterization of `IsBiasedGradOracle`. -/
@[simp, grind =] theorem isBiasedGradOracle_iff {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {δ σ : ℝ} {g : α → F} {D : MeasureTheory.Measure Ξ}
    {gTil : α → Ξ → F} : IsBiasedGradOracle δ σ g D gTil ↔ 0 ≤ δ ∧ 0 ≤ σ ∧
      (∀ x : α, MeasureTheory.MemLp (gTil x) 2 D) ∧ (∀ x : α, ‖∫ z, gTil x z ∂D - g x‖ ≤ δ) ∧
      (∀ x : α, ∫ z, ‖gTil x z - ∫ z', gTil x z' ∂D‖ ^ 2 ∂D ≤ σ ^ 2) := Iff.rfl

/-- Lift a deterministic `δ`-biased oracle to a `(δ, 0)`-biased stochastic oracle on any
probability space `(Ξ, D)`. -/
theorem IsDetBiasedOracle.isBiasedGradOracle {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure D]
    {δ : ℝ} {g gTil : α → F} (h : IsDetBiasedOracle δ g gTil) :
    IsBiasedGradOracle δ 0 g D (fun x _ ↦ gTil x) :=
  ⟨h.1, le_rfl, fun x ↦ memLp_const (gTil x),
    fun x ↦ by simpa [integral_const] using h.2 x, fun _ ↦ by simp [integral_const]⟩

/-- Oracle expectation `oracleMean D gTil x := ∫ z, gTil x z ∂D`. -/
noncomputable def oracleMean {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : MeasureTheory.Measure Ξ) (gTil : α → Ξ → F) (x : α) : F :=
  ∫ z, gTil x z ∂D

/-- Defining formula for `oracleMean`. -/
theorem oracleMean_def {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : MeasureTheory.Measure Ξ) (gTil : α → Ξ → F) (x : α) :
    oracleMean D gTil x = ∫ z, gTil x z ∂D := rfl

/-- Evaluation lemma for `oracleMean`. -/
@[simp, grind =] theorem oracleMean_apply {α Ξ F : Type*} {_mΞ : MeasurableSpace Ξ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : MeasureTheory.Measure Ξ) (gTil : α → Ξ → F)
    (x : α) : oracleMean D gTil x = ∫ z, gTil x z ∂D := rfl

end OracleDefs

/-! ### 2. Hilbert `L²` Conditional Expectation Identities -/

section HilbertCondExp
variable {Ω F : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Conditional expectation of the residual `G - P[G | m]` vanishes almost surely. -/
theorem condExp_sub_self_ae_eq_zero (hm : m ≤ mΩ) {G : Ω → F} (hG : Integrable G P) :
    P[(fun ω ↦ G ω - (P[G | m]) ω) | m] =ᵐ[P] 0 := by
  have h1 : P[(fun ω ↦ G ω - (P[G | m]) ω) | m] =ᵐ[P] P[G | m] - P[P[G | m] | m] :=
    condExp_sub hG integrable_condExp m
  have h2 : P[P[G | m] | m] =ᵐ[P] P[G | m] := Eventually.of_forall <| congrFun
    (condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp)
  filter_upwards [h1, h2] with ω hω1 hω2; simp [hω1, hω2]

/-- Hilbert `L²` conditional bias–variance Pythagorean identity: for `G ∈ L²(P)` and any
`m`-strongly measurable `H ∈ L²(P)`,
`∫ ‖P[G | m] - H‖² dP + ∫ ‖G - P[G | m]‖² dP = ∫ ‖G - H‖² dP`. -/
theorem integral_norm_condExp_sub_sq_add_noise_sq (hm : m ≤ mΩ)
    {G H : Ω → F} (hG : MemLp G 2 P) (hHm : StronglyMeasurable[m] H) (hH : MemLp H 2 P) :
    ∫ ω, ‖(P[G | m]) ω - H ω‖ ^ 2 ∂P + ∫ ω, ‖G ω - (P[G | m]) ω‖ ^ 2 ∂P =
      ∫ ω, ‖G ω - H ω‖ ^ 2 ∂P := by
  have hCE2 : MemLp (P[G | m]) 2 P := hG.condExp one_le_two
  have hG_int : Integrable G P := hG.integrable one_le_two
  have hCE_H : MemLp (fun ω ↦ (P[G | m]) ω - H ω) 2 P := hCE2.sub hH
  have hG_CE : MemLp (fun ω ↦ G ω - (P[G | m]) ω) 2 P := hG.sub hCE2
  have hinner_int : Integrable (fun ω ↦ ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫) P := by
    refine (hCE_H.norm.integrable_mul hG_CE.norm).mono
      (hCE_H.aestronglyMeasurable.inner hG_CE.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 ≤ ‖(P[G | m]) ω - H ω‖ * ‖G ω - (P[G | m]) ω‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    change |⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫| ≤
      ‖‖(P[G | m]) ω - H ω‖ * ‖G ω - (P[G | m]) ω‖‖
    rw [Real.norm_of_nonneg hpos]; exact abs_real_inner_le_norm _ _
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (stronglyMeasurable_condExp.sub hHm) hinner_int (hG_int.sub integrable_condExp)
  have hzero_pull : P[fun ω ↦ ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫ | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, condExp_sub_self_ae_eq_zero hm hG_int] with ω h1 h2
    change (P[fun ω' ↦ ((innerSL ℝ) ((P[G | m] - H) ω')) (G ω' - (P[G | m]) ω') | m]) ω = 0
    have h1' : (P[fun ω' ↦ ((innerSL ℝ) ((P[G | m] - H) ω')) (G ω' - (P[G | m]) ω') | m]) ω =
        ((innerSL ℝ) ((P[G | m] - H) ω)) ((P[fun ω' ↦ G ω' - (P[G | m]) ω' | m]) ω) := h1
    have h2' : (P[fun ω' ↦ G ω' - (P[G | m]) ω' | m]) ω = 0 := h2
    rw [h1', h2', map_zero]
  have hinner_zero : ∫ ω, ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫ ∂P = 0 := by
    calc ∫ ω, ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫ ∂P
        = ∫ ω, (P[fun ω' ↦ ⟪(P[G | m]) ω' - H ω', G ω' - (P[G | m]) ω'⟫ | m]) ω ∂P :=
          (integral_condExp hm).symm
      _ = 0 := by rw [integral_congr_ae hzero_pull]; exact integral_zero _ _
  have hI1 : Integrable (fun ω ↦ ‖(P[G | m]) ω - H ω‖ ^ 2) P :=
    hCE_H.integrable_norm_pow (by decide)
  have hI2 : Integrable (fun ω ↦ 2 * ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫) P :=
    hinner_int.const_mul 2
  have hI3 : Integrable (fun ω ↦ ‖G ω - (P[G | m]) ω‖ ^ 2) P :=
    hG_CE.integrable_norm_pow (by decide)
  have hI23 : Integrable (fun ω ↦
      2 * ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫ + ‖G ω - (P[G | m]) ω‖ ^ 2) P := hI2.add hI3
  have hsq_eq : ∀ ω : Ω, ‖G ω - H ω‖ ^ 2 = ‖(P[G | m]) ω - H ω‖ ^ 2 +
      2 * ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫ + ‖G ω - (P[G | m]) ω‖ ^ 2 := fun ω ↦ by
    have hadd : G ω - H ω = ((P[G | m]) ω - H ω) + (G ω - (P[G | m]) ω) := by abel
    rw [hadd, norm_add_sq_real]
  calc ∫ ω, ‖(P[G | m]) ω - H ω‖ ^ 2 ∂P + ∫ ω, ‖G ω - (P[G | m]) ω‖ ^ 2 ∂P
      = ∫ ω, (‖(P[G | m]) ω - H ω‖ ^ 2 +
          (2 * ⟪(P[G | m]) ω - H ω, G ω - (P[G | m]) ω⟫ + ‖G ω - (P[G | m]) ω‖ ^ 2)) ∂P := by
        rw [integral_add hI1 hI23, integral_add hI2 hI3, integral_const_mul, hinner_zero,
          mul_zero, zero_add]
    _ = ∫ ω, ‖G ω - H ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by linarith [hsq_eq ω])

/-- Conditional expectation projection contraction when `P[G - M | m] =ᵐ[P] 0`:
`P[G | m] =ᵐ[P] P[M | m]` and `∫ ‖P[G | m] - H‖² dP ≤ ∫ ‖M - H‖² dP`. -/
theorem integral_norm_condExp_le_of_condExp_sub_zero (hm : m ≤ mΩ)
    {G M H : Ω → F} (hG : MemLp G 2 P) (hM : MemLp M 2 P) (hHm : StronglyMeasurable[m] H)
    (hH : MemLp H 2 P) (hsub : P[(fun ω ↦ G ω - M ω) | m] =ᵐ[P] 0) :
    P[G | m] =ᵐ[P] P[M | m] ∧
      ∫ ω, ‖(P[G | m]) ω - H ω‖ ^ 2 ∂P ≤ ∫ ω, ‖M ω - H ω‖ ^ 2 ∂P := by
  have hlin : P[(fun ω ↦ G ω - M ω) | m] =ᵐ[P] P[G | m] - P[M | m] :=
    condExp_sub (hG.integrable one_le_two) (hM.integrable one_le_two) m
  have hae : P[G | m] =ᵐ[P] P[M | m] := by
    filter_upwards [hlin, hsub] with ω h1 h2
    exact sub_eq_zero.1 ((h1 : (P[(fun ω' ↦ G ω' - M ω') | m]) ω = _).symm.trans h2)
  have hpyth := integral_norm_condExp_sub_sq_add_noise_sq hm hM hHm hH
  have hnoise_nonneg : 0 ≤ ∫ ω, ‖M ω - (P[M | m]) ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : ∫ ω, ‖(P[G | m]) ω - H ω‖ ^ 2 ∂P = ∫ ω, ‖(P[M | m]) ω - H ω‖ ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])
  exact ⟨hae, by linarith⟩

end HilbertCondExp

/-! ### 3. Independence and Fubini Bridges for Random Oracle Draws -/

section OracleBridge
variable {α Ξ Ω F : Type*} [mα : MeasurableSpace α] [MeasurableSpace Ξ]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {D : MeasureTheory.Measure Ξ}
  [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Strong measurability of `oracleMean D gTil` when `Function.uncurry gTil` is strongly
measurable. -/
theorem stronglyMeasurable_oracleMean {gTil : α → Ξ → F}
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) :
    StronglyMeasurable (oracleMean D gTil) := hgTil.integral_prod_right'

omit [CompleteSpace F] in
/-- `oracleMean D gTil ∘ X` lies in `L²(P)` and has `δ`-bounded bias at every `ω` whenever
`g ∘ X ∈ L²(P)`. -/
theorem IsBiasedGradOracle.memLp_oracleMean_comp {δ σ : ℝ} {g : α → F} {gTil : α → Ξ → F}
    (horacle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    {X : Ω → α} (hXm : Measurable X) (hgX : MemLp (g ∘ X) 2 P) :
    MemLp (fun ω ↦ oracleMean D gTil (X ω)) 2 P ∧
      ∀ ω : Ω, ‖oracleMean D gTil (X ω) - g (X ω)‖ ≤ δ := by
  have hm : AEStronglyMeasurable (fun ω ↦ oracleMean D gTil (X ω)) P :=
    ((stronglyMeasurable_oracleMean (D := D) hgTil).comp_measurable hXm).aestronglyMeasurable
  have hbias : ∀ ω : Ω, ‖oracleMean D gTil (X ω) - g (X ω)‖ ≤ δ := fun ω ↦ horacle.2.2.2.1 (X ω)
  refine ⟨((memLp_const δ).add hgX.norm).mono' hm (Eventually.of_forall fun ω ↦ ?_), hbias⟩
  have htri := norm_le_norm_sub_add (oracleMean D gTil (X ω)) (g (X ω))
  have hb := hbias ω; change ‖oracleMean D gTil (X ω)‖ ≤ δ + ‖g (X ω)‖; linarith

omit mα [CompleteSpace F] in
private lemma IsBiasedGradOracle.integral_norm_sq_le {δ σ : ℝ} {g : α → F} {gTil : α → Ξ → F}
    (horacle : IsBiasedGradOracle δ σ g D gTil) (x : α) :
    ∫ z, ‖gTil x z‖ ^ 2 ∂D ≤ 3 * σ ^ 2 + 3 * δ ^ 2 + 3 * ‖g x‖ ^ 2 := by
  have hmem_z : MemLp (gTil x) 2 D := horacle.2.2.1 x
  have hvar : Integrable (fun z ↦ ‖gTil x z - oracleMean D gTil x‖ ^ 2) D :=
    (hmem_z.sub (memLp_const _)).integrable_norm_pow (by decide)
  have hpt : ∀ z : Ξ, ‖gTil x z‖ ^ 2 ≤ 3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 +
      3 * ‖oracleMean D gTil x - g x‖ ^ 2 + 3 * ‖g x‖ ^ 2 := fun z ↦ by
    have hid : gTil x z = (gTil x z - oracleMean D gTil x) + (oracleMean D gTil x - g x) + g x :=
      by abel
    have htri : ‖gTil x z‖ ≤
        ‖gTil x z - oracleMean D gTil x‖ + ‖oracleMean D gTil x - g x‖ + ‖g x‖ := by
      calc ‖gTil x z‖ = ‖(gTil x z - oracleMean D gTil x) + (oracleMean D gTil x - g x) + g x‖ :=
            by rw [← hid]
        _ ≤ ‖(gTil x z - oracleMean D gTil x) + (oracleMean D gTil x - g x)‖ + ‖g x‖ :=
            norm_add_le _ _
        _ ≤ _ := by
            linarith [norm_add_le (gTil x z - oracleMean D gTil x) (oracleMean D gTil x - g x)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖gTil x z - oracleMean D gTil x‖ - ‖oracleMean D gTil x - g x‖),
      sq_nonneg (‖gTil x z - oracleMean D gTil x‖ - ‖g x‖),
      sq_nonneg (‖oracleMean D gTil x - g x‖ - ‖g x‖)]
  have hdom_int : Integrable (fun z ↦ 3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 +
      3 * ‖oracleMean D gTil x - g x‖ ^ 2 + 3 * ‖g x‖ ^ 2) D :=
    ((hvar.const_mul 3).add (integrable_const _)).add (integrable_const _)
  have hadd1 : ∫ z, ((3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 +
      3 * ‖oracleMean D gTil x - g x‖ ^ 2) + 3 * ‖g x‖ ^ 2) ∂D =
      ∫ z, (3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 + 3 * ‖oracleMean D gTil x - g x‖ ^ 2) ∂D +
        ∫ _z, 3 * ‖g x‖ ^ 2 ∂D :=
    integral_add ((hvar.const_mul 3).add (integrable_const _)) (integrable_const _)
  have hadd2 : ∫ z, (3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 +
      3 * ‖oracleMean D gTil x - g x‖ ^ 2) ∂D =
      ∫ z, 3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 ∂D +
        ∫ _z, 3 * ‖oracleMean D gTil x - g x‖ ^ 2 ∂D :=
    integral_add (hvar.const_mul 3) (integrable_const _)
  calc ∫ z, ‖gTil x z‖ ^ 2 ∂D
      ≤ ∫ z, (3 * ‖gTil x z - oracleMean D gTil x‖ ^ 2 + 3 * ‖oracleMean D gTil x - g x‖ ^ 2 +
          3 * ‖g x‖ ^ 2) ∂D := integral_mono (hmem_z.integrable_norm_pow (by decide)) hdom_int hpt
    _ = 3 * ∫ z, ‖gTil x z - oracleMean D gTil x‖ ^ 2 ∂D +
          3 * ‖oracleMean D gTil x - g x‖ ^ 2 + 3 * ‖g x‖ ^ 2 := by
        rw [hadd1, hadd2, integral_const_mul, integral_const, integral_const]; simp
    _ ≤ 3 * σ ^ 2 + 3 * δ ^ 2 + 3 * ‖g x‖ ^ 2 := by
        have hv : ∫ z, ‖gTil x z - oracleMean D gTil x‖ ^ 2 ∂D ≤ σ ^ 2 := horacle.2.2.2.2 x
        have hb0 : ‖oracleMean D gTil x - g x‖ ≤ δ := horacle.2.2.2.1 x
        have hb := pow_le_pow_left₀ (norm_nonneg _) hb0 2
        linarith

omit [CompleteSpace F] in
/-- When `X` and `ξ` are independent, `ξ` has law `D`, and `g ∘ X ∈ L²(P)`, the stochastic
oracle output `ω ↦ gTil (X ω) (ξ ω)` belongs to `L²(P)`. -/
theorem IsBiasedGradOracle.memLp_comp {δ σ : ℝ} {g : α → F} {gTil : α → Ξ → F}
    (horacle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hg : StronglyMeasurable g)
    {X : Ω → α} {ξ : Ω → Ξ} (hXm : Measurable X) (hξm : Measurable ξ)
    (hξ_law : Measure.map ξ P = D) (hindep : ProbabilityTheory.IndepFun X ξ P)
    (hgX : MemLp (g ∘ X) 2 P) : MemLp (fun ω ↦ gTil (X ω) (ξ ω)) 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ gTil (X ω) (ξ ω)) P :=
    (hgTil.comp_measurable (hXm.prodMk hξm)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hmap_prod : Measure.map (fun ω ↦ (X ω, ξ ω)) P = (Measure.map X P).prod D := by
    rw [hindep.map_prod_eq_prod_map_map hXm.aemeasurable hξm.aemeasurable, hξ_law]
  have hf_meas : StronglyMeasurable (fun p : α × Ξ ↦ ‖gTil p.1 p.2‖ ^ 2) := hgTil.norm.pow 2
  have hf_prod_int : Integrable (fun p : α × Ξ ↦ ‖gTil p.1 p.2‖ ^ 2)
      ((Measure.map X P).prod D) := by
    refine (integrable_prod_iff hf_meas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x ↦
      (horacle.2.2.1 x).integrable_norm_pow (by decide), ?_⟩
    have hg_sq_map : Integrable (fun x : α ↦ ‖g x‖ ^ 2) (Measure.map X P) :=
      (integrable_map_measure (hg.norm.pow 2).aestronglyMeasurable hXm.aemeasurable).2
        (hgX.integrable_norm_pow (by decide))
    have : IsProbabilityMeasure (Measure.map X P) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
    refine ((integrable_const (3 * σ ^ 2 + 3 * δ ^ 2)).add (hg_sq_map.const_mul 3)).mono
      hf_meas.norm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have heq_norm : (∫ z, ‖‖gTil x z‖ ^ 2‖ ∂D) = ∫ z, ‖gTil x z‖ ^ 2 ∂D :=
      integral_congr_ae (Eventually.of_forall fun z ↦ Real.norm_of_nonneg (sq_nonneg _))
    change ‖∫ z, ‖‖gTil x z‖ ^ 2‖ ∂D‖ ≤ ‖(3 * σ ^ 2 + 3 * δ ^ 2) + 3 * ‖g x‖ ^ 2‖
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (by positivity), heq_norm]; exact horacle.integral_norm_sq_le x
  rw [← hmap_prod] at hf_prod_int; exact (integrable_map_measure hf_meas.aestronglyMeasurable
    (hXm.prodMk hξm).aemeasurable).1 hf_prod_int

omit [CompleteSpace F] in
/-- Second-moment noise bound for the random oracle draw:
`∫ ω, ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖² ∂P ≤ σ²`. -/
theorem IsBiasedGradOracle.integral_noise_sq_le {δ σ : ℝ} {g : α → F} {gTil : α → Ξ → F}
    (horacle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil))
    {X : Ω → α} {ξ : Ω → Ξ} (hXm : Measurable X) (hξm : Measurable ξ)
    (hξ_law : Measure.map ξ P = D) (hindep : ProbabilityTheory.IndepFun X ξ P) :
    ∫ ω, ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have hmap_prod : Measure.map (fun ω ↦ (X ω, ξ ω)) P = (Measure.map X P).prod D := by
    rw [hindep.map_prod_eq_prod_map_map hXm.aemeasurable hξm.aemeasurable, hξ_law]
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  let φ : α × Ξ → ℝ := fun p ↦ ‖gTil p.1 p.2 - oracleMean D gTil p.1‖ ^ 2
  have hφ_m : StronglyMeasurable φ :=
    (hgTil.sub ((stronglyMeasurable_oracleMean (D := D) hgTil).comp_measurable
      measurable_fst)).norm.pow 2
  have hφ_int : Integrable φ ((Measure.map X P).prod D) := by
    refine (integrable_prod_iff hφ_m.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · change Integrable (fun z ↦ ‖gTil x z - oracleMean D gTil x‖ ^ 2) D
      exact ((horacle.2.2.1 x).sub (memLp_const _)).integrable_norm_pow (by decide)
    · refine (integrable_const (σ ^ 2)).mono hφ_m.norm.integral_prod_right'.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      have heq_norm : (∫ z, ‖φ (x, z)‖ ∂D) = ∫ z, φ (x, z) ∂D :=
        integral_congr_ae (Eventually.of_forall fun z ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [heq_norm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.norm_of_nonneg (sq_nonneg σ)]; exact horacle.2.2.2.2 x
  have h_eq : ∫ ω, ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2 ∂P =
      ∫ p, φ p ∂((Measure.map X P).prod D) := by
    rw [← hmap_prod]
    exact (integral_map (hXm.prodMk hξm).aemeasurable hφ_m.aestronglyMeasurable).symm
  rw [h_eq, integral_prod φ hφ_int]
  calc ∫ x, ∫ z, φ (x, z) ∂D ∂(Measure.map X P)
      ≤ ∫ _x : α, σ ^ 2 ∂(Measure.map X P) :=
        integral_mono hφ_int.integral_prod_left (integrable_const (σ ^ 2))
          fun x ↦ horacle.2.2.2.2 x
    _ = σ ^ 2 := by simp

/-- Fubini bias–variance Pythagorean decomposition for any measurable function `U = u ∘ X`:
`∫ ‖gTil (X ω) (ξ ω) - u (X ω)‖² ∂P =`
`∫ ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖² ∂P + ∫ ‖oracleMean D gTil (X ω) - u (X ω)‖² ∂P`. -/
theorem IsBiasedGradOracle.integral_norm_sub_sq_eq {δ σ : ℝ} {g : α → F} {gTil : α → Ξ → F}
    (horacle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hg : StronglyMeasurable g)
    {X : Ω → α} {ξ : Ω → Ξ} (hXm : Measurable X) (hξm : Measurable ξ)
    (hξ_law : Measure.map ξ P = D) (hindep : ProbabilityTheory.IndepFun X ξ P)
    (hgX : MemLp (g ∘ X) 2 P) {u : α → F} (hum : StronglyMeasurable u) (huX : MemLp (u ∘ X) 2 P) :
    ∫ ω, ‖gTil (X ω) (ξ ω) - u (X ω)‖ ^ 2 ∂P =
      ∫ ω, ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2 ∂P +
        ∫ ω, ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2 ∂P := by
  have hgTil_L2 := horacle.memLp_comp hgTil hg hXm hξm hξ_law hindep hgX
  have hmean_L2 := (horacle.memLp_oracleMean_comp hgTil hXm hgX).1
  have h1_int : Integrable (fun ω ↦ ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2) P :=
    (hgTil_L2.sub hmean_L2).integrable_norm_pow (by decide)
  have h2_int : Integrable (fun ω ↦ ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2) P :=
    (hmean_L2.sub huX).integrable_norm_pow (by decide)
  have hcross_int : Integrable (fun ω ↦
      ⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω), oracleMean D gTil (X ω) - u (X ω)⟫) P := by
    refine ((hgTil_L2.sub hmean_L2).norm.integrable_mul (hmean_L2.sub huX).norm).mono
      ((hgTil_L2.sub hmean_L2).aestronglyMeasurable.inner (hmean_L2.sub huX).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 ≤ ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ *
        ‖oracleMean D gTil (X ω) - u (X ω)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    change |⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω), oracleMean D gTil (X ω) - u (X ω)⟫| ≤
      ‖‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ * ‖oracleMean D gTil (X ω) - u (X ω)‖‖
    rw [Real.norm_of_nonneg hpos]; exact abs_real_inner_le_norm _ _
  have hmap_prod : Measure.map (fun ω ↦ (X ω, ξ ω)) P = (Measure.map X P).prod D := by
    rw [hindep.map_prod_eq_prod_map_map hXm.aemeasurable hξm.aemeasurable, hξ_law]
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  let ψ : α × Ξ → ℝ := fun p ↦ ⟪gTil p.1 p.2 - oracleMean D gTil p.1, oracleMean D gTil p.1 - u p.1⟫
  have hmean_m := stronglyMeasurable_oracleMean (D := D) hgTil
  have hψ_m : StronglyMeasurable ψ := (hgTil.sub (hmean_m.comp_measurable measurable_fst)).inner
    ((hmean_m.comp_measurable measurable_fst).sub (hum.comp_measurable measurable_fst))
  have hmeas_prod := hXm.prodMk hξm
  have hψ_prod_int : Integrable ψ ((Measure.map X P).prod D) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hψ_m.aestronglyMeasurable hmeas_prod.aemeasurable).2 hcross_int
  have hcross_zero : ∫ ω,
      ⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω), oracleMean D gTil (X ω) - u (X ω)⟫ ∂P = 0 := by
    have h_eq : ∫ ω, ⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω),
        oracleMean D gTil (X ω) - u (X ω)⟫ ∂P = ∫ p, ψ p ∂((Measure.map X P).prod D) := by
      rw [← hmap_prod]; exact (integral_map hmeas_prod.aemeasurable hψ_m.aestronglyMeasurable).symm
    rw [h_eq, integral_prod ψ hψ_prod_int]
    have hinner_zero : ∀ x : α, ∫ z, ψ (x, z) ∂D = 0 := fun x ↦ by
      let T : F →L[ℝ] ℝ := innerSL ℝ (oracleMean D gTil x - u x)
      have hint : Integrable (fun z ↦ gTil x z - oracleMean D gTil x) D :=
        ((horacle.2.2.1 x).integrable one_le_two).sub (integrable_const (oracleMean D gTil x))
      have hψ_eq : (fun z ↦ ψ (x, z)) = fun z ↦ T (gTil x z - oracleMean D gTil x) := by
        ext z; exact real_inner_comm _ _
      have hcomm := T.integral_comp_comm hint
      rw [hψ_eq, hcomm, integral_sub ((horacle.2.2.1 x).integrable one_le_two) (integrable_const _),
        integral_const]; simp
    simp [hinner_zero]
  have h23_int : Integrable (fun ω ↦
      2 * ⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω), oracleMean D gTil (X ω) - u (X ω)⟫ +
        ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2) P := (hcross_int.const_mul 2).add h2_int
  have hsq_eq : ∀ ω : Ω, ‖gTil (X ω) (ξ ω) - u (X ω)‖ ^ 2 =
      ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2 +
        2 * ⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω), oracleMean D gTil (X ω) - u (X ω)⟫ +
        ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2 := fun ω ↦ by
    have hadd : gTil (X ω) (ξ ω) - u (X ω) =
        (gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)) + (oracleMean D gTil (X ω) - u (X ω)) := by
      abel
    rw [hadd, norm_add_sq_real]
  calc ∫ ω, ‖gTil (X ω) (ξ ω) - u (X ω)‖ ^ 2 ∂P
      = ∫ ω, (‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2 +
          (2 * ⟪gTil (X ω) (ξ ω) - oracleMean D gTil (X ω), oracleMean D gTil (X ω) - u (X ω)⟫ +
            ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2)) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by linarith [hsq_eq ω])
    _ = ∫ ω, ‖gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)‖ ^ 2 ∂P +
          ∫ ω, ‖oracleMean D gTil (X ω) - u (X ω)‖ ^ 2 ∂P := by
        rw [integral_add h1_int h23_int, integral_add (hcross_int.const_mul 2) h2_int,
          integral_const_mul, hcross_zero, mul_zero, zero_add]

/-- Conditional expectation of the oracle noise `gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)` given
any sub-σ-algebra `m ≤ comap X` vanishes almost surely. -/
theorem IsBiasedGradOracle.condExp_sub_oracleMean_eq_zero {δ σ : ℝ} {g : α → F}
    {gTil : α → Ξ → F} (horacle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hg : StronglyMeasurable g)
    {X : Ω → α} {ξ : Ω → Ξ} (hXm : Measurable X) (hξm : Measurable ξ)
    (hξ_law : Measure.map ξ P = D) (hindep : ProbabilityTheory.IndepFun X ξ P)
    (hgX : MemLp (g ∘ X) 2 P) (hmX : m ≤ MeasurableSpace.comap X mα) :
    P[(fun ω ↦ gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)) | m] =ᵐ[P] 0 := by
  have hm : m ≤ mΩ := hmX.trans hXm.comap_le
  have hdiff_int : Integrable (fun ω ↦ gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)) P :=
    ((horacle.memLp_comp hgTil hg hXm hξm hξ_law hindep hgX).sub
      (horacle.memLp_oracleMean_comp hgTil hXm hgX).1).integrable one_le_two
  have hmap_prod : Measure.map (fun ω ↦ (X ω, ξ ω)) P = (Measure.map X P).prod D := by
    rw [hindep.map_prod_eq_prod_map_map hXm.aemeasurable hξm.aemeasurable, hξ_law]
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hmeas_prod := hXm.prodMk hξm
  have hset_eq : ∀ s : Set Ω, MeasurableSet[m] s → P s < ⊤ →
      ∫ _ω in s, (0 : F) ∂P = ∫ ω in s, gTil (X ω) (ξ ω) - oracleMean D gTil (X ω) ∂P := by
    intro s hs _; obtain ⟨B, hB, hs_eq⟩ := hmX s hs
    let φ_s : Ω → F := fun ω ↦ gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)
    have hsub_zero : (∫ ω in s, φ_s ω ∂P) = 0 := by
      rw [← integral_indicator (hm s hs)]; simp_rw [← hs_eq]
      let ψ : α × Ξ → F := fun p ↦ B.indicator (fun x ↦ gTil x p.2 - oracleMean D gTil x) p.1
      have hψ_eq : (fun ω ↦ (X ⁻¹' B).indicator φ_s ω) = fun ω ↦ ψ (X ω, ξ ω) := by
        ext ω; by_cases hω : X ω ∈ B <;> simp [ψ, φ_s, hω]
      have hψ_m : StronglyMeasurable ψ :=
        (hgTil.sub ((stronglyMeasurable_oracleMean (D := D) hgTil).comp_measurable
          measurable_fst)).indicator (hB.preimage measurable_fst)
      have hψ_prod_int : Integrable ψ ((Measure.map X P).prod D) := by
        rw [← hmap_prod]
        exact (integrable_map_measure hψ_m.aestronglyMeasurable hmeas_prod.aemeasurable).2
          (show Integrable (fun ω ↦ ψ (X ω, ξ ω)) P by
            rw [← hψ_eq]; exact hdiff_int.indicator (hXm hB))
      have hint_map : ∫ ω, ψ (X ω, ξ ω) ∂P = ∫ p, ψ p ∂((Measure.map X P).prod D) := by
        rw [← hmap_prod]
        exact (integral_map hmeas_prod.aemeasurable hψ_m.aestronglyMeasurable).symm
      rw [hψ_eq, hint_map, integral_prod ψ hψ_prod_int]
      have hinner : ∀ x : α, ∫ z, ψ (x, z) ∂D = 0 := fun x ↦ by
        by_cases hx : x ∈ B
        · have hsub : (fun z ↦ ψ (x, z)) = fun z ↦ gTil x z - oracleMean D gTil x := by
            ext z; simp [ψ, hx]
          rw [hsub, integral_sub ((horacle.2.2.1 x).integrable one_le_two) (integrable_const _),
            integral_const]; simp
        · simp [show (fun z ↦ ψ (x, z)) = 0 from by ext z; simp [ψ, hx]]
      simp [hinner]
    change (∫ _ω in s, (0 : F) ∂P) = ∫ ω in s, φ_s ω ∂P
    rw [hsub_zero]; simp
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hdiff_int
    (fun s _ _ ↦ integrableOn_zero) hset_eq aestronglyMeasurable_zero).symm

/-- Conditional expectation of the linearly transformed oracle noise
`L (gTil (X ω) (ξ ω)) - L (oracleMean D gTil (X ω))` given `m ≤ comap X` vanishes a.s. -/
theorem IsBiasedGradOracle.condExp_linear_sub_oracleMean_eq_zero {F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
    (L : F →L[ℝ] F') {δ σ : ℝ} {g : α → F} {gTil : α → Ξ → F}
    (horacle : IsBiasedGradOracle δ σ g D gTil)
    (hgTil : StronglyMeasurable (Function.uncurry gTil)) (hg : StronglyMeasurable g)
    {X : Ω → α} {ξ : Ω → Ξ} (hXm : Measurable X) (hξm : Measurable ξ)
    (hξ_law : Measure.map ξ P = D) (hindep : ProbabilityTheory.IndepFun X ξ P)
    (hgX : MemLp (g ∘ X) 2 P) (hmX : m ≤ MeasurableSpace.comap X mα) :
    P[(fun ω ↦ L (gTil (X ω) (ξ ω)) - L (oracleMean D gTil (X ω))) | m] =ᵐ[P] 0 := by
  have hdiff_int : Integrable (fun ω ↦ gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)) P :=
    ((horacle.memLp_comp hgTil hg hXm hξm hξ_law hindep hgX).sub
      (horacle.memLp_oracleMean_comp hgTil hXm hgX).1).integrable one_le_two
  have hcomm := L.comp_condExp_comm (m := m) hdiff_int
  have hzero := horacle.condExp_sub_oracleMean_eq_zero hgTil hg hXm hξm hξ_law hindep hgX hmX
  have hL_eq : (fun ω ↦ L (gTil (X ω) (ξ ω)) - L (oracleMean D gTil (X ω))) =
      L ∘ (fun ω ↦ gTil (X ω) (ξ ω) - oracleMean D gTil (X ω)) := by ext ω; simp [map_sub]
  rw [hL_eq]
  filter_upwards [hcomm, hzero] with ω h1 h2
  have h1' : (P[L ∘ (fun ω' ↦ gTil (X ω') (ξ ω') - oracleMean D gTil (X ω')) | m]) ω =
      L ((P[(fun ω' ↦ gTil (X ω') (ξ ω') - oracleMean D gTil (X ω')) | m]) ω) := h1.symm
  have h2' : (P[(fun ω' ↦ gTil (X ω') (ξ ω') - oracleMean D gTil (X ω')) | m]) ω = 0 := h2
  change (P[L ∘ (fun ω' ↦ gTil (X ω') (ξ ω') - oracleMean D gTil (X ω')) | m]) ω = 0
  rw [h1', h2', map_zero]

end OracleBridge
end BiasedOracles

end Papers.arxiv_2210_03810
