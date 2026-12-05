module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Efficient-Adam: Definitions, Quantization Operators, and Algorithm Dynamics (`arXiv:2205.14473v1`)

Foundational definitions, quantization and compression operators, two-way error-feedback
distributed Adam dynamics, virtual iterates, smoothness descent estimates, and complexity constants
for Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo,
*"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`).

## Main declarations

- **Euclidean vector helpers & smoothness**: `vecOfFn`, `norm_sq_eq_sum_sq`, `inner_eq_sum_mul`,
  `weightedSqNorm`, `smooth_quadratic_descent`.
- **Quantization & compression mappings**: `IsQuantizationMapOn`, `IsQuantizationMap`,
  `IsCompressorMap`, `IsCompressorMap.norm_le`, `IsCompressorMap.isQuantizationMap`,
  `IsQuantizationMap.delta_le_one`, `identityQuantizer`, `scaleQuantizer`, `deadzoneQuantizer`,
  `example1Quantizer`, `example2Quantizer`, `logFloorQuantizer`, `LogFloorCode`,
  `decodeLogFloorCode`, and box quantization bounds for `logFloorQuantizer`.
- **Efficient-Adam dynamics & virtual iterates**: `EfficientAdamState`, `EfficientAdamState.init`,
  `efficientAdamStep`, `efficientAdamRun`, `adamThetaStep`, `adamAlphaStep`, `adamGamma`,
  `adamDelta`, `adamDeltaBar`, `adamWorkerDelta`, `adamServerAvg`, `adamServerBroadcast`,
  `adamAvgWorkerError`, `adamVirtualTilde`, `adamVirtualHat`, `adamVirtualTilde_succ`,
  `adamVirtualHat_succ`, and filtration measurability `measurable_efficientAdamState`.
- **Complexity constants**: `adamC1`, `adamC2`, `adamC3`, `adamC4`, `adamC2_half_eq_adamC4`,
  `adam_constants_nonneg`.

## Source correspondence

- `texfiles/preliminary.tex`: Problem `\eqref{problem}`, Assumption `\ref{assumption-f-grad}`,
  Definitions `\ref{stationary-point-def}`, `\ref{quantization-mapping-def}`,
  `\ref{compressor-def}`, Examples `\ref{quantization-mapping1}`, `\ref{quantization-mapping2}`,
  and Remark `\ref{quantization-compressor}`.
- `texfiles/efficient_Adam.tex`: Algorithms `\ref{alg1}` and `\ref{alg2}`, Assumption
  `\ref{hyper-parameters}`, and constants $C_1, C_2, C_3, C_4$ in Theorem
  `\ref{complexity-quantization}` and Corollary `\ref{bit-complexity-quantization}`.
- `texfiles/supplementary_proof.tex`: Notation `\ref{notation-thm1}` and virtual-iterate
  identities (Eqs. (2)--(3)).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2205_14473/Errata.lean` regarding
Example `\ref{quantization-mapping2}`, Corollary `\ref{bit-complexity-quantization}`, and
Lemma `\ref{Mtmulbit}`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

/-! ### Euclidean Coordinate Helpers and $L$-Smoothness Descent -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin d)` from a coordinate function `Fin d → ℝ`. -/
def vecOfFn {d : ℕ} (v : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 v

/-- Definitional unfolding of `vecOfFn`. -/
theorem vecOfFn_apply {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    vecOfFn v j = v j := rfl

@[simp, grind =]
theorem vecOfFn_apply_simp {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    (vecOfFn v).ofLp j = v j := rfl

/-- Measurability of `vecOfFn` from a measurable coordinate family. -/
theorem measurable_vecOfFn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {v : Ω → Fin d → ℝ} (hv : ∀ j, Measurable fun ω ↦ v ω j) :
    Measurable fun ω ↦ vecOfFn (v ω) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ?_
  exact measurable_pi_iff.mpr hv

/-- Squared Euclidean norm expressed as the finite sum of squared coordinates. -/
theorem norm_sq_eq_sum_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

/-- Euclidean inner product expressed as the finite sum of coordinate products. -/
theorem inner_eq_sum_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ j : Fin d, x j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Weighted squared Euclidean norm `‖x‖_η^2 = ∑ j, η j * (x j)^2`. -/
def weightedSqNorm {d : ℕ} (η : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, η j * (x j) ^ 2

/-- Definitional unfolding of `weightedSqNorm`. -/
theorem weightedSqNorm_def {d : ℕ} (η : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedSqNorm η x = ∑ j : Fin d, η j * (x j) ^ 2 := rfl

/-- Standard quadratic descent inequality for an everywhere-differentiable function `F` on a
real Hilbert space whose gradient is `L`-Lipschitz continuous. -/
theorem smooth_quadratic_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {L : ℝ} (hF_diff : Differentiable ℝ F) (hL : 0 ≤ L)
    (hF_lip : ∀ x y : E, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖) (x y : E) :
    F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let h := y - x
  let φ : ℝ → ℝ := fun t ↦ F (x + t • h)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ⟪gradient F (x + t • h), h⟫_ℝ t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hg : HasFDerivAt F ((InnerProductSpace.toDual ℝ E) (gradient F (x + t • h)))
        (x + t • h) :=
      hasGradientAt_iff_hasFDerivAt.mp (hF_diff (x + t • h)).hasGradientAt
    have hcomp := hg.comp_hasDerivAt t hlin
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hcont_grad : Continuous (gradient F) := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff]
    simp_rw [dist_eq_norm]
    intro ε hε
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
      have h0 := hF_lip w z
      simp only [zero_mul] at h0
      exact lt_of_le_of_lt h0 hε
    · refine ⟨ε / L, div_pos hε hL_pos, fun w hw ↦ ?_⟩
      calc ‖gradient F w - gradient F z‖ ≤ L * ‖w - z‖ := hF_lip w z
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hw hL_pos
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hcont_deriv : Continuous (fun t : ℝ ↦ ⟪gradient F (x + t • h), h⟫_ℝ) := by
    refine Continuous.inner ?_ continuous_const
    exact hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • h), h⟫_ℝ = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_deriv.intervalIntegrable 0 1)
  have hphi0 : φ 0 = F x := by simp [φ]
  have hphi1 : φ 1 = F y := by simp [φ, h]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradient F (x + t • h), h⟫_ℝ ≤ ⟪gradient F x, h⟫_ℝ + L * ‖h‖ ^ 2 * t := by
    intro t ht
    have hdiff_eq : ⟪gradient F (x + t • h), h⟫_ℝ =
        ⟪gradient F x, h⟫_ℝ + ⟪gradient F (x + t • h) - gradient F x, h⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hdiff_eq]
    have hcs : ⟪gradient F (x + t • h) - gradient F x, h⟫_ℝ ≤
        ‖gradient F (x + t • h) - gradient F x‖ * ‖h‖ := real_inner_le_norm _ _
    have hlip_t : ‖gradient F (x + t • h) - gradient F x‖ ≤ L * (t * ‖h‖) := by
      have hsub : x + t • h - x = t • h := by abel
      calc ‖gradient F (x + t • h) - gradient F x‖
          ≤ L * ‖x + t • h - x‖ := hF_lip (x + t • h) x
        _ = L * ‖t • h‖ := by rw [hsub]
        _ = L * (‖t‖ * ‖h‖) := by rw [norm_smul]
        _ = L * (t * ‖h‖) := by rw [Real.norm_of_nonneg ht.1]
    have hmul : ‖gradient F (x + t • h) - gradient F x‖ * ‖h‖ ≤ L * ‖h‖ ^ 2 * t := by
      calc ‖gradient F (x + t • h) - gradient F x‖ * ‖h‖
          ≤ (L * (t * ‖h‖)) * ‖h‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg h)
        _ = L * ‖h‖ ^ 2 * t := by ring
    linarith
  have hint_le : ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • h), h⟫_ℝ ≤
      ∫ t in (0 : ℝ)..1, (⟪gradient F x, h⟫_ℝ + L * ‖h‖ ^ 2 * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont_deriv.intervalIntegrable 0 1)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
      hbound
  have hrhs_int : ∫ t in (0 : ℝ)..1, (⟪gradient F x, h⟫_ℝ + L * ‖h‖ ^ 2 * t) =
      ⟪gradient F x, h⟫_ℝ + (L / 2) * ‖h‖ ^ 2 := by
    let ψ : ℝ → ℝ := fun t ↦ ⟪gradient F x, h⟫_ℝ * t + (L / 2) * ‖h‖ ^ 2 * t ^ 2
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (⟪gradient F x, h⟫_ℝ + L * ‖h‖ ^ 2 * t) t := by
      intro t
      have d1 : HasDerivAt (fun s : ℝ ↦ ⟪gradient F x, h⟫_ℝ * s) (⟪gradient F x, h⟫_ℝ * 1) t :=
        (hasDerivAt_id t).const_mul _
      have d2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖h‖ ^ 2 * s ^ 2)
          ((L / 2) * ‖h‖ ^ 2 * (1 * t + t * 1)) t := by
        simpa only [sq, Pi.mul_def, id_eq] using
          ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul _
      convert d1.add d2 using 1
      ring
    have hψ_int : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient F x, h⟫_ℝ + L * ‖h‖ ^ 2 * t)
        volume 0 1 :=
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t) hψ_int]
    simp [ψ]
  linarith

/-! ### Quantization and Compressor Mappings (Definitions 2 and 3, Examples 1 and 2) -/

/-- Restricted `(δ, δ')`-quantization condition on a subset `S ⊆ X`:
`‖x - Q x‖ ≤ (1 - δ) * ‖x‖ + δ'` and `‖Q x‖ ≤ (2 - δ) * ‖x‖` for all `x ∈ S`. -/
def IsQuantizationMapOn {X : Type*} [NormedAddCommGroup X] (S : Set X) (Q : X → X)
    (δ δ' : ℝ) : Prop :=
  0 < δ ∧ 0 ≤ δ' ∧
    (∀ x ∈ S, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ + δ') ∧
    (∀ x ∈ S, ‖Q x‖ ≤ (2 - δ) * ‖x‖)

/-- Global `(δ, δ')`-quantization mapping:
`0 < δ`, `0 ≤ δ'`, `‖x - Q x‖ ≤ (1 - δ) * ‖x‖ + δ'`, and `‖Q x‖ ≤ (2 - δ) * ‖x‖`
for all `x : X`. -/
def IsQuantizationMap {X : Type*} [NormedAddCommGroup X] (Q : X → X) (δ δ' : ℝ) : Prop :=
  IsQuantizationMapOn Set.univ Q δ δ'

@[simp, grind =]
theorem isQuantizationMapOn_iff {X : Type*} [NormedAddCommGroup X] (S : Set X) (Q : X → X)
    (δ δ' : ℝ) :
    IsQuantizationMapOn S Q δ δ' ↔
      0 < δ ∧ 0 ≤ δ' ∧
        (∀ x ∈ S, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ + δ') ∧
        (∀ x ∈ S, ‖Q x‖ ≤ (2 - δ) * ‖x‖) :=
  Iff.rfl

@[simp, grind =]
theorem isQuantizationMap_iff {X : Type*} [NormedAddCommGroup X] (Q : X → X) (δ δ' : ℝ) :
    IsQuantizationMap Q δ δ' ↔
      0 < δ ∧ 0 ≤ δ' ∧
        (∀ x : X, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ + δ') ∧
        (∀ x : X, ‖Q x‖ ≤ (2 - δ) * ‖x‖) := by
  simp [IsQuantizationMap]

theorem IsQuantizationMap.toOn {X : Type*} [NormedAddCommGroup X] {Q : X → X} {δ δ' : ℝ}
    (hQ : IsQuantizationMap Q δ δ') (S : Set X) : IsQuantizationMapOn S Q δ δ' :=
  ⟨hQ.1, hQ.2.1, fun x _ ↦ hQ.2.2.1 x (Set.mem_univ x), fun x _ ↦ hQ.2.2.2 x (Set.mem_univ x)⟩

/-- Automatic upper bound `δ ≤ 1` for any global quantization mapping on a nontrivial normed
space (in particular `EuclideanSpace ℝ (Fin d)` with `d ≥ 1`). -/
theorem IsQuantizationMap.delta_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {Q : X → X} {δ δ' : ℝ} (hQ : IsQuantizationMap Q δ δ') : δ ≤ 1 := by
  obtain ⟨_, hδ', happrox_all, hnorm_all⟩ := hQ
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_contra! hgt
  have h1m : δ - 1 > 0 := sub_pos.mpr hgt
  set t : ℝ := (δ' + 1) / (2 * (δ - 1) * ‖u‖)
  have ht_pos : 0 < t := by positivity
  have happrox := happrox_all (t • u) (Set.mem_univ _)
  have hnorm := hnorm_all (t • u) (Set.mem_univ _)
  have htri : ‖t • u‖ - ‖t • u - Q (t • u)‖ ≤ ‖Q (t • u)‖ := by
    simpa [sub_sub_cancel] using norm_sub_norm_le (t • u) (t • u - Q (t • u))
  have htu : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  rw [htu] at happrox hnorm htri
  have hineq : 2 * (δ - 1) * (t * ‖u‖) ≤ δ' := by nlinarith
  have hcalc : 2 * (δ - 1) * (t * ‖u‖) = δ' + 1 := by
    dsimp [t]
    field_simp [h1m.ne', hu_pos.ne']
  linarith

/-- Automatic upper bound `δ ≤ 1` on `EuclideanSpace ℝ (Fin d)` when `[NeZero d]`. -/
theorem IsQuantizationMap.delta_le_one_euclidean {d : ℕ} [NeZero d]
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δ δ' : ℝ}
    (hQ : IsQuantizationMap Q δ δ') : δ ≤ 1 :=
  hQ.delta_le_one

/-- `δ`-Compressor mapping: `0 < δ` and `‖x - Q x‖ ≤ (1 - δ) * ‖x‖` for all `x : X`. -/
def IsCompressorMap {X : Type*} [NormedAddCommGroup X] (Q : X → X) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x : X, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖

@[simp, grind =]
theorem isCompressorMap_iff {X : Type*} [NormedAddCommGroup X] (Q : X → X) (δ : ℝ) :
    IsCompressorMap Q δ ↔ 0 < δ ∧ ∀ x : X, ‖x - Q x‖ ≤ (1 - δ) * ‖x‖ :=
  Iff.rfl

/-- Every `δ`-compressor mapping satisfies `‖Q x‖ ≤ (2 - δ) * ‖x‖`. -/
theorem IsCompressorMap.norm_le {X : Type*} [NormedAddCommGroup X] {Q : X → X} {δ : ℝ}
    (hQ : IsCompressorMap Q δ) (x : X) : ‖Q x‖ ≤ (2 - δ) * ‖x‖ := by
  have h1 : ‖Q x‖ = ‖x - (x - Q x)‖ := by simp
  have h2 : ‖x - (x - Q x)‖ ≤ ‖x‖ + ‖x - Q x‖ := norm_sub_le x (x - Q x)
  have h3 := hQ.2 x
  linarith

/-- Every `δ`-compressor mapping is a `(δ, 0)`-quantization mapping. -/
theorem IsCompressorMap.isQuantizationMap {X : Type*} [NormedAddCommGroup X] {Q : X → X} {δ : ℝ}
    (hQ : IsCompressorMap Q δ) : IsQuantizationMap Q δ 0 := by
  refine ⟨hQ.1, le_rfl, fun x _ ↦ ?_, fun x _ ↦ hQ.norm_le x⟩
  simpa using hQ.2 x

/-- Identity compressor (`δ = 1`, `δ' = 0`). -/
def identityQuantizer (X : Type*) : X → X := id

theorem identityQuantizer_def (X : Type*) (x : X) :
    identityQuantizer X x = x := rfl

theorem measurable_identityQuantizer (X : Type*) [MeasurableSpace X] :
    Measurable (identityQuantizer X) :=
  measurable_id

theorem identityQuantizer_isCompressorMap (X : Type*) [NormedAddCommGroup X] :
    IsCompressorMap (identityQuantizer X) 1 := by
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  simp [identityQuantizer]

theorem identityQuantizer_isQuantizationMap (X : Type*) [NormedAddCommGroup X] :
    IsQuantizationMap (identityQuantizer X) 1 0 :=
  (identityQuantizer_isCompressorMap X).isQuantizationMap

/-- Linear contraction compressor `x ↦ (1 - c) • x` (`δ = 1 - c` when `0 ≤ c < 1`). -/
def scaleQuantizer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) (x : X) : X :=
  (1 - c) • x

theorem scaleQuantizer_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) (x : X) :
    scaleQuantizer c x = (1 - c) • x := rfl

theorem measurable_scaleQuantizer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (c : ℝ) :
    Measurable (scaleQuantizer (X := X) c) :=
  (continuous_const.smul continuous_id).measurable

theorem scaleQuantizer_isCompressorMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsCompressorMap (scaleQuantizer (X := X) c) (1 - c) := by
  refine ⟨sub_pos.mpr hc1, fun x ↦ ?_⟩
  have hsub : x - scaleQuantizer c x = c • x := by
    dsimp [scaleQuantizer]
    rw [sub_smul, one_smul]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hc0]
  ring_nf
  exact le_rfl

/-- Concrete deadzone halving quantizer (`δ = 1 / 2`, `δ' = τ` for `0 ≤ τ`), globally satisfying
`IsQuantizationMap` with nonzero additive offset `τ`. -/
noncomputable def deadzoneQuantizer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℝ) (x : X) : X :=
  if ‖x‖ ≤ 2 * τ then 0 else (1 / 2 : ℝ) • x

theorem deadzoneQuantizer_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : ℝ) (x : X) :
    deadzoneQuantizer τ x = if ‖x‖ ≤ 2 * τ then 0 else (1 / 2 : ℝ) • x := rfl

theorem measurable_deadzoneQuantizer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (τ : ℝ) :
    Measurable (deadzoneQuantizer (X := X) τ) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const (continuous_const.smul continuous_id).measurable

theorem deadzoneQuantizer_isQuantizationMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsQuantizationMap (deadzoneQuantizer (X := X) τ) (1 / 2) τ := by
  refine ⟨by norm_num, hτ, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · dsimp [deadzoneQuantizer]
    split_ifs with hx
    · simp only [sub_zero]
      linarith
    · have hhalf : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by module
      rw [hhalf, norm_smul]
      norm_num
      linarith
  · dsimp [deadzoneQuantizer]
    split_ifs with hx
    · simp only [norm_zero]
      have hnx : 0 ≤ ‖x‖ := norm_nonneg x
      linarith
    · rw [norm_smul]
      norm_num
      linarith [norm_nonneg x]

/-- No mapping with finite range on a nontrivial real normed space (such as
`EuclideanSpace ℝ (Fin d)` with `d ≥ 1`) satisfies `IsCompressorMap`. -/
theorem no_finite_range_compressor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (Q : X → X) (hfin : (Set.range Q).Finite) (δ : ℝ) :
    ¬ IsCompressorMap Q δ := by
  classical
  intro hQ
  have hδ_pos : 0 < δ := hQ.1
  have hδ_le1 : δ ≤ 1 := hQ.isQuantizationMap.delta_le_one
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let S : Finset X := hfin.toFinset.erase 0
  by_cases hS : S.Nonempty
  · let r₀ : ℝ := (S.image norm).min' (hS.image norm)
    have hr₀_pos : 0 < r₀ := by
      obtain ⟨y, hyS, hy_norm⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image norm))
      have hy_ne : y ≠ 0 := (Finset.mem_erase.mp hyS).1
      dsimp only [r₀]
      rw [← hy_norm]
      exact norm_pos_iff.mpr hy_ne
    let t : ℝ := r₀ / (4 * ‖u‖)
    have ht_pos : 0 < t := by positivity
    let x : X := t • u
    have hx_norm : ‖x‖ = r₀ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      field_simp [hu_pos.ne']
    by_cases hqx : Q x = 0
    · have happrox := hQ.2 x
      rw [hqx, sub_zero, hx_norm] at happrox
      nlinarith
    · have hqx_mem : Q x ∈ S := Finset.mem_erase.mpr ⟨hqx, hfin.mem_toFinset.mpr ⟨x, rfl⟩⟩
      have hr₀_le : r₀ ≤ ‖Q x‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem norm hqx_mem)
      have hnorm := hQ.norm_le x
      rw [hx_norm] at hnorm
      nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hqu : Q u = 0 := by
      by_contra hne
      have hmem : Q u ∈ S := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨u, rfl⟩⟩
      rw [hS] at hmem
      exact Finset.notMem_empty _ hmem
    have happrox := hQ.2 u
    rw [hqu, sub_zero] at happrox
    nlinarith

/-- Symmetric dyadic fractional grid `M₂ = {i / (2^k - 1) | i ∈ [-2^k + 1, 2^k - 1]}`. -/
noncomputable def example1Grid (k : ℕ) : Finset ℝ :=
  (Finset.Icc (-(2 ^ k : ℤ) + 1) ((2 ^ k : ℤ) - 1)).image
    (fun i : ℤ ↦ (i : ℝ) / ((2 : ℝ) ^ k - 1))

/-- Nearest-point projection onto a nonempty finite set of reals (tie-breaking by `min`). -/
noncomputable def nearestInFinset (S : Finset ℝ) (hS : S.Nonempty) (r : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  have hmin : (S.filter fun y ↦ ∀ z ∈ S, |r - y| ≤ |r - z|).Nonempty := by
    obtain ⟨y₀, hy₀, hle⟩ := S.exists_min_image (fun y ↦ |r - y|) hS
    exact ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hle⟩⟩
  (S.filter fun y ↦ ∀ z ∈ S, |r - y| ≤ |r - z|).min' hmin

theorem nearestInFinset_mem_and_min (S : Finset ℝ) (hS : S.Nonempty) (r : ℝ) :
    nearestInFinset S hS r ∈ S ∧
      ∀ z ∈ S, |r - nearestInFinset S hS r| ≤ |r - z| := by
  let _ := Classical.propDecidable
  have hmem := Finset.min'_mem (S.filter fun y ↦ ∀ z ∈ S, |r - y| ≤ |r - z|)
    (by
      obtain ⟨y₀, hy₀, hle⟩ := S.exists_min_image (fun y ↦ |r - y|) hS
      exact ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hle⟩⟩)
  exact Finset.mem_filter.mp hmem

theorem example1Grid_def (k : ℕ) :
    example1Grid k =
      (Finset.Icc (-(2 ^ k : ℤ) + 1) ((2 ^ k : ℤ) - 1)).image
        (fun i : ℤ ↦ (i : ℝ) / ((2 : ℝ) ^ k - 1)) := rfl

/-- Nearest-point projection onto `M^d` for a nonempty finite set `M ⊂ ℝ`, computed
coordinatewise since `‖x - y‖₂^2 = ∑ j, (x_j - y_j)^2`. -/
noncomputable def nearestInBoxFinset {d : ℕ} (M : Finset ℝ) (hM : M.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  vecOfFn fun j ↦ nearestInFinset M hM (x j)

theorem nearestInBoxFinset_apply {d : ℕ} (M : Finset ℝ) (hM : M.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    nearestInBoxFinset M hM x j = nearestInFinset M hM (x j) := rfl

/-- Nonemptiness of `example1Grid k`. -/
theorem example1Grid_nonempty (k : ℕ) : (example1Grid k).Nonempty := by
  refine ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ?_, by simp⟩⟩
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  omega

/-- Floating-point normalized grid quantizer: given a scalar quantizer `Q₁` and positive integer
`k`, quantizes `x` via `Q₁(‖x‖_∞) • Q₂(x / Q₁(‖x‖_∞))` onto `example1Grid k`. -/
noncomputable def example1Quantizer {d : ℕ} (Q₁ : ℝ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let s := Q₁ (⨆ j : Fin d, |x j|)
  if 0 < s then
    s • nearestInBoxFinset (example1Grid k) (example1Grid_nonempty k) ((1 / s) • x)
  else
    0

theorem example1Quantizer_def {d : ℕ} (Q₁ : ℝ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    example1Quantizer Q₁ k x =
      let s := Q₁ (⨆ j : Fin d, |x j|)
      if 0 < s then
        s • nearestInBoxFinset (example1Grid k) (example1Grid_nonempty k) ((1 / s) • x)
      else 0 := rfl

/-- Positive exponential grid `M = {2^k, 2^(k+1), ..., 2^K}`. -/
noncomputable def example2Grid (k K : ℤ) : Finset ℝ :=
  (Finset.Icc k K).image (fun m : ℤ ↦ (2 : ℝ) ^ m)

theorem example2Grid_nonempty {k K : ℤ} (hkK : k ≤ K) : (example2Grid k K).Nonempty :=
  ⟨(2 : ℝ) ^ k, Finset.mem_image.mpr ⟨k, Finset.left_mem_Icc.mpr hkK, rfl⟩⟩

theorem example2Grid_mem_iff {k K : ℤ} {y : ℝ} :
    y ∈ example2Grid k K ↔ ∃ m : ℤ, k ≤ m ∧ m ≤ K ∧ (2 : ℝ) ^ m = y := by
  simp [example2Grid, Finset.mem_image, Finset.mem_Icc, and_assoc]

/-- Real sign function `sign(r) ∈ {-1, 0, 1}`. -/
noncomputable def realSign (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

@[simp]
theorem realSign_of_pos {r : ℝ} (hr : 0 < r) : realSign r = 1 := by
  simp [realSign, hr]

@[simp]
theorem realSign_of_neg {r : ℝ} (hr : r < 0) : realSign r = -1 := by
  simp [realSign, hr, not_lt.mpr hr.le]

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

theorem realSign_mul_abs (r : ℝ) : realSign r * |r| = r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [realSign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [realSign_of_pos hgt, abs_of_pos hgt]; ring

theorem abs_realSign_le (r : ℝ) : |realSign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · simp [realSign_of_neg hlt]
  · simp
  · simp [realSign_of_pos hgt]

theorem measurable_realSign : Measurable realSign := by
  unfold realSign
  refine Measurable.ite measurableSet_Ioi measurable_const ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Nearest-point log-scale quantizer `Q(x) = sign(x) * argmin_{y ∈ M^d} ‖|x| - y‖` on the
strictly positive grid `M = {2^k, 2^(k+1), ..., 2^K}` (without `0`). -/
noncomputable def example2Quantizer {d : ℕ} (k K : ℤ) (hkK : k < K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let hM := example2Grid_nonempty (le_of_lt hkK)
  vecOfFn fun j ↦ realSign (x j) * nearestInFinset (example2Grid k K) hM |x j|

theorem example2Quantizer_apply {d : ℕ} (k K : ℤ) (hkK : k < K)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    example2Quantizer k K hkK x j =
      realSign (x j) *
        nearestInFinset (example2Grid k K) (example2Grid_nonempty (le_of_lt hkK)) |x j| :=
  rfl

/-! ### Zero-Augmented Flooring Log-Quantizer (Remark 1 & Repaired Corollary 1) -/

/-- Scalar zero-augmented flooring log-quantizer on `{0} ∪ {2^k, 2^(k+1), ..., 2^K}`:
maps `|r| < 2^k` to `0`, and `|r| ≥ 2^k` to `sign(r) * 2^(min K ⌊log₂ |r|⌋)`. -/
noncomputable def logFloorScalar (k K : ℤ) (r : ℝ) : ℝ :=
  if |r| < (2 : ℝ) ^ k then 0
  else realSign r * (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋)

theorem logFloorScalar_def (k K : ℤ) (r : ℝ) :
    logFloorScalar k K r =
      if |r| < (2 : ℝ) ^ k then 0
      else realSign r * (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋) :=
  rfl

/-- Vector zero-augmented flooring log-quantizer on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def logFloorQuantizer {d : ℕ} (k K : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  vecOfFn fun j ↦ logFloorScalar k K (x j)

theorem logFloorQuantizer_apply {d : ℕ} (k K : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    logFloorQuantizer k K x j = logFloorScalar k K (x j) :=
  rfl

theorem measurable_logFloorScalar (k K : ℤ) : Measurable (logFloorScalar k K) := by
  unfold logFloorScalar
  simp_rw [Real.logb]
  refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const ?_
  refine measurable_realSign.mul ?_
  have hlog : Measurable (fun r : ℝ ↦ Real.log |r| / Real.log 2) :=
    (Real.measurable_log.comp continuous_abs.measurable).div_const (Real.log 2)
  have hexp : Measurable (fun r : ℝ ↦ min K ⌊Real.log |r| / Real.log 2⌋) :=
    measurable_const.min (Int.measurable_floor.comp hlog)
  exact measurable_from_top.comp hexp

theorem measurable_logFloorQuantizer {d : ℕ} (k K : ℤ) :
    Measurable (logFloorQuantizer (d := d) k K) :=
  measurable_vecOfFn fun j ↦
    (measurable_logFloorScalar k K).comp (PiLp.continuous_apply 2 _ j).measurable

/-- Finite code alphabet for a single coordinate of `logFloorQuantizer k K`:
either `0` (`none`) or a signed exponent `(sign, m)` with `0 ≤ m ≤ (K - k).toNat`. -/
abbrev LogFloorCode (k K : ℤ) := Option (Bool × Fin ((K - k).toNat + 1))

/-- Exact alphabet cardinality per coordinate: `2 * ((K - k).toNat + 1) + 1`. -/
theorem card_logFloorCode (k K : ℤ) :
    Fintype.card (LogFloorCode k K) = 2 * ((K - k).toNat + 1) + 1 := by
  simp [LogFloorCode]

/-- Decode a `LogFloorCode k K` back to its real value in `{0} ∪ {±2^m : k ≤ m ≤ K}`. -/
noncomputable def decodeLogFloorCode (k K : ℤ) : LogFloorCode k K → ℝ
  | none => 0
  | some (pos, idx) => (if pos then 1 else -1) * (2 : ℝ) ^ (k + (idx.val : ℤ))

@[simp]
theorem decodeLogFloorCode_none (k K : ℤ) : decodeLogFloorCode k K none = 0 := rfl

@[simp]
theorem decodeLogFloorCode_some (k K : ℤ) (pos : Bool) (idx : Fin ((K - k).toNat + 1)) :
    decodeLogFloorCode k K (some (pos, idx)) =
      (if pos then 1 else -1) * (2 : ℝ) ^ (k + (idx.val : ℤ)) := rfl

/-- Every scalar output `logFloorScalar k K r` (for `k ≤ K`) is decoded from an element of
`LogFloorCode k K`, proving `logFloorQuantizer k K` transmits at most
`Fintype.card (LogFloorCode k K)` distinct symbols per coordinate. -/
theorem exists_logFloorCode_eq {k K : ℤ} (hkK : k ≤ K) (r : ℝ) :
    ∃ c : LogFloorCode k K, decodeLogFloorCode k K c = logFloorScalar k K r := by
  dsimp [logFloorScalar]
  split_ifs with hlt
  · exact ⟨none, rfl⟩
  · have hr_ge : (2 : ℝ) ^ k ≤ |r| := not_lt.mp hlt
    have hr_pos : 0 < |r| := lt_of_lt_of_le (zpow_pos zero_lt_two k) hr_ge
    have hlog_ge : k ≤ ⌊Real.logb 2 |r|⌋ := by
      rw [Int.le_floor]
      calc (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
            rw [← Real.rpow_intCast, Real.logb_rpow zero_lt_two (by norm_num)]
        _ ≤ Real.logb 2 |r| :=
            Real.logb_le_logb_of_le one_lt_two (zpow_pos zero_lt_two k) hr_ge
    set m : ℤ := min K ⌊Real.logb 2 |r|⌋
    have hm_ge : k ≤ m := le_min hkK hlog_ge
    have hm_le : m ≤ K := min_le_left K _
    have hnat_lt : (m - k).toNat < (K - k).toNat + 1 := by omega
    have hm_eq : k + ((⟨(m - k).toNat, hnat_lt⟩ : Fin ((K - k).toNat + 1)).val : ℤ) = m := by
      dsimp; omega
    have hr_ne : r ≠ 0 := abs_pos.mp hr_pos
    rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos'
    · refine ⟨some (false, ⟨(m - k).toNat, hnat_lt⟩), ?_⟩
      simp only [decodeLogFloorCode, Bool.false_eq_true, ↓reduceIte, realSign_of_neg hr_neg]
      rw [hm_eq]
    · refine ⟨some (true, ⟨(m - k).toNat, hnat_lt⟩), ?_⟩
      simp only [decodeLogFloorCode, ↓reduceIte, realSign_of_pos hr_pos']
      rw [hm_eq]

/-- Pointwise magnitude contraction of `logFloorScalar`: `|logFloorScalar k K r| ≤ |r|` for all
`r : ℝ`. -/
theorem abs_logFloorScalar_le (k K : ℤ) (r : ℝ) : |logFloorScalar k K r| ≤ |r| := by
  dsimp [logFloorScalar]
  split_ifs with hlt
  · simp [abs_nonneg]
  · have hr_ge : (2 : ℝ) ^ k ≤ |r| := not_lt.mp hlt
    have hr_pos : 0 < |r| := lt_of_lt_of_le (zpow_pos zero_lt_two k) hr_ge
    have hsgn : |realSign r| ≤ 1 := abs_realSign_le r
    have hpow : (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋) ≤ |r| := by
      calc (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋)
          ≤ (2 : ℝ) ^ (⌊Real.logb 2 |r|⌋) := by
            rw [← Real.rpow_intCast, ← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr (min_le_right _ _))
        _ ≤ (2 : ℝ) ^ (Real.logb 2 |r|) := by
            rw [← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
        _ = |r| := Real.rpow_logb zero_lt_two (by norm_num) hr_pos
    have hzpos : (0 : ℝ) < (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋) := zpow_pos zero_lt_two _
    rw [abs_mul, abs_of_pos hzpos]
    calc |realSign r| * (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋)
        ≤ 1 * |r| := mul_le_mul hsgn hpow hzpos.le zero_le_one
      _ = |r| := one_mul _

/-- Pointwise upper bound `|logFloorScalar k K r| ≤ 2 ^ K` when `k ≤ K`. -/
theorem abs_logFloorScalar_le_two_pow {k K : ℤ} (_hkK : k ≤ K) (r : ℝ) :
    |logFloorScalar k K r| ≤ (2 : ℝ) ^ K := by
  dsimp [logFloorScalar]
  split_ifs
  · simp only [abs_zero]
    exact (zpow_pos zero_lt_two K).le
  · have hsgn : |realSign r| ≤ 1 := abs_realSign_le r
    have hpow : (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋) ≤ (2 : ℝ) ^ K := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr (min_le_left _ _))
    have hzpos : (0 : ℝ) < (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋) := zpow_pos zero_lt_two _
    rw [abs_mul, abs_of_pos hzpos]
    calc |realSign r| * (2 : ℝ) ^ (min K ⌊Real.logb 2 |r|⌋)
        ≤ 1 * (2 : ℝ) ^ K := mul_le_mul hsgn hpow hzpos.le zero_le_one
      _ = (2 : ℝ) ^ K := one_mul _

/-- Global norm bound for `logFloorQuantizer`: `‖logFloorQuantizer k K x‖ ≤ (3 / 2) * ‖x‖`
for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem logFloorQuantizer_norm_le {d : ℕ} (k K : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖logFloorQuantizer k K x‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
  have hsq : ‖logFloorQuantizer k K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [logFloorQuantizer, vecOfFn_apply_simp]
    have h1 := abs_logFloorScalar_le k K (x j)
    nlinarith [abs_nonneg (logFloorScalar k K (x j)), abs_nonneg (x j),
      sq_abs (logFloorScalar k K (x j)), sq_abs (x j)]
  have hle : ‖logFloorQuantizer k K x‖ ≤ ‖x‖ :=
    le_of_sq_le_sq hsq (norm_nonneg x)
  linarith [norm_nonneg x]

/-- Scalar error bound on `|r| ≤ 2^K + 2^(K-1)` (`k < K`):
both `|r - logFloorScalar k K r| ≤ (1 / 2) * |r| + 2^k` and
`|r - logFloorScalar k K r| ≤ 2^(K-1)`. -/
theorem abs_sub_logFloorScalar_bounds {k K : ℤ} (hkK : k < K) {r : ℝ}
    (hr : |r| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1)) :
    |r - logFloorScalar k K r| ≤ (1 / 2 : ℝ) * |r| + (2 : ℝ) ^ k ∧
      |r - logFloorScalar k K r| ≤ (2 : ℝ) ^ (K - 1) := by
  have hk_le_pred : k ≤ K - 1 := Int.le_sub_one_of_lt hkK
  have hk_le_K_pred : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (K - 1) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr hk_le_pred)
  have hk_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k := (zpow_pos zero_lt_two k).le
  dsimp [logFloorScalar]
  split_ifs with hlt
  · rw [sub_zero]
    refine ⟨by linarith [abs_nonneg r], le_trans hlt.le hk_le_K_pred⟩
  · have hr_ge : (2 : ℝ) ^ k ≤ |r| := not_lt.mp hlt
    have hr_pos : 0 < |r| := lt_of_lt_of_le (zpow_pos zero_lt_two k) hr_ge
    have hr_ne : r ≠ 0 := abs_pos.mp hr_pos
    generalize hm_def : min K ⌊Real.logb 2 |r|⌋ = m
    have hsgn_abs : r = realSign r * |r| := (realSign_mul_abs r).symm
    have hsgn_norm : |realSign r| = 1 := by
      rcases lt_or_gt_of_ne hr_ne with hneg | hpos
      · simp [realSign_of_neg hneg]
      · simp [realSign_of_pos hpos]
    have hpow_le : (2 : ℝ) ^ m ≤ |r| := by
      calc (2 : ℝ) ^ m
          ≤ (2 : ℝ) ^ ⌊Real.logb 2 |r|⌋ := by
            rw [← Real.rpow_intCast, ← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two
              (Int.cast_le.mpr (hm_def ▸ min_le_right _ _))
        _ ≤ (2 : ℝ) ^ Real.logb 2 |r| := by
            rw [← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
        _ = |r| := Real.rpow_logb zero_lt_two (by norm_num) hr_pos
    have hdiff_eq : |r - realSign r * (2 : ℝ) ^ m| = |r| - (2 : ℝ) ^ m := by
      conv_lhs =>
        arg 1
        arg 1
        rw [hsgn_abs]
      rw [← mul_sub, abs_mul, hsgn_norm, one_mul, abs_of_nonneg (sub_nonneg.mpr hpow_le)]
    rw [hdiff_eq]
    by_cases hfloor : K ≤ ⌊Real.logb 2 |r|⌋
    · have hm_eq : m = K := hm_def ▸ min_eq_left hfloor
      rw [hm_eq]
      have hK_eq : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        have hsub : K = (K - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
      have hsub1 : |r| - (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K - 1) := by linarith
      have hsub2 : |r| - (2 : ℝ) ^ K ≤ (1 / 2 : ℝ) * |r| := by linarith
      exact ⟨by linarith, hsub1⟩
    · have hfloor_lt : ⌊Real.logb 2 |r|⌋ < K := not_le.mp hfloor
      have hm_eq : m = ⌊Real.logb 2 |r|⌋ := hm_def ▸ min_eq_right hfloor_lt.le
      have hm_le_pred : m ≤ K - 1 := Int.le_sub_one_of_lt (hm_eq ▸ hfloor_lt)
      have hr_lt_succ : |r| < (2 : ℝ) ^ (m + 1) := by
        have hlt_log : Real.logb 2 |r| < (m + 1 : ℤ) := by
          rw [hm_eq, Int.cast_add, Int.cast_one]
          exact Int.lt_floor_add_one _
        calc |r| = (2 : ℝ) ^ Real.logb 2 |r| :=
              (Real.rpow_logb zero_lt_two (by norm_num) hr_pos).symm
          _ < (2 : ℝ) ^ ((m + 1 : ℤ) : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_log
          _ = (2 : ℝ) ^ (m + 1) := Real.rpow_intCast 2 (m + 1)
      have hsucc_eq : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
        rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
      have hpow_pred : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (K - 1) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr hm_le_pred)
      have hsub1 : |r| - (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (K - 1) := by linarith
      have hsub2 : |r| - (2 : ℝ) ^ m ≤ (1 / 2 : ℝ) * |r| := by linarith
      exact ⟨by linarith, hsub1⟩

/-- Box quantization property for `logFloorQuantizer k K` (`k < K`): on the box
`{x | ∀ j, |x j| ≤ 2^K + 2^(K-1)}`, `logFloorQuantizer k K` is a `(1 / 2, 2^k * √d)`-quantizer. -/
theorem logFloorQuantizer_isQuantizationMapOn_box {d : ℕ} {k K : ℤ} (hkK : k < K) :
    IsQuantizationMapOn
      {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |x j| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1)}
      (logFloorQuantizer k K) (1 / 2) ((2 : ℝ) ^ k * Real.sqrt d) := by
  refine ⟨by norm_num, by positivity, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · let u : EuclideanSpace ℝ (Fin d) := vecOfFn fun j ↦ (1 / 2 : ℝ) * |x j|
    let v : EuclideanSpace ℝ (Fin d) := vecOfFn fun _ ↦ (2 : ℝ) ^ k
    have hcomp : ‖x - logFloorQuantizer k K x‖ ≤ ‖u + v‖ := by
      have hsq : ‖x - logFloorQuantizer k K x‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hb := (abs_sub_logFloorScalar_bounds hkK (hx j)).1
        have hdiff : (x - logFloorQuantizer k K x) j = x j - logFloorScalar k K (x j) := rfl
        have huv : (u + v) j = (1 / 2 : ℝ) * |x j| + (2 : ℝ) ^ k := rfl
        rw [hdiff, huv, ← sq_abs (x j - logFloorScalar k K (x j)),
          ← sq_abs ((1 / 2 : ℝ) * |x j| + (2 : ℝ) ^ k)]
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * |x j| + (2 : ℝ) ^ k := by positivity
        rw [abs_of_nonneg hnonneg]
        exact sq_le_sq' (by linarith [abs_nonneg (x j - logFloorScalar k K (x j))]) hb
      exact le_of_sq_le_sq hsq (norm_nonneg (u + v))
    have hu_norm : ‖u‖ = (1 / 2 : ℝ) * ‖x‖ := by
      have hsq : ‖u‖ ^ 2 = ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
        rw [norm_sq_eq_sum_sq u, mul_pow, norm_sq_eq_sum_sq x]
        simp only [u, vecOfFn_apply, mul_pow, sq_abs, ← Finset.mul_sum]
      exact (sq_eq_sq₀ (norm_nonneg u) (by positivity)).mp hsq
    have hv_norm : ‖v‖ = (2 : ℝ) ^ k * Real.sqrt d := by
      have hsq : ‖v‖ ^ 2 = ((2 : ℝ) ^ k * Real.sqrt d) ^ 2 := by
        rw [norm_sq_eq_sum_sq v]
        simp [v, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
      exact (sq_eq_sq₀ (norm_nonneg v) (by positivity)).mp hsq
    calc ‖x - logFloorQuantizer k K x‖
        ≤ ‖u + v‖ := hcomp
      _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ = (1 - (1 / 2 : ℝ)) * ‖x‖ + (2 : ℝ) ^ k * Real.sqrt d := by
          rw [hu_norm, hv_norm]; ring
  · have h32 : (2 - (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    rw [h32]
    exact logFloorQuantizer_norm_le k K x

/-! ### Efficient-Adam State, Iteration Scheme, and Virtual Iterates (Algorithms 1 & 2) -/

/-- Step-size schedule `α_t = α / √T`. -/
noncomputable def adamAlphaStep (α : ℝ) (T : ℕ) : ℝ :=
  α / Real.sqrt T

/-- Second-moment exponential decay schedule `θ_t = 1 - θ / T`. -/
noncomputable def adamThetaStep (θ : ℝ) (T : ℕ) : ℝ :=
  1 - θ / (T : ℝ)

/-- Effective momentum-decay ratio `γ = β / (1 - θ / T)`. -/
noncomputable def adamGamma (β θ : ℝ) (T : ℕ) : ℝ :=
  β / adamThetaStep θ T

@[simp, grind =]
theorem adamAlphaStep_def (α : ℝ) (T : ℕ) : adamAlphaStep α T = α / Real.sqrt T := rfl

@[simp, grind =]
theorem adamThetaStep_def (θ : ℝ) (T : ℕ) : adamThetaStep θ T = 1 - θ / (T : ℝ) := rfl

@[simp, grind =]
theorem adamGamma_def (β θ : ℝ) (T : ℕ) : adamGamma β θ T = β / (1 - θ / (T : ℝ)) := rfl

/-- Basic parameter inequalities under the constant-ratio schedule:
`0 < θ_t < 1`, `0 < 1 - θ_t = θ / T`, and `0 ≤ γ < 1`. -/
theorem adam_schedule_bounds {β θ : ℝ} {T : ℕ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hθ0 : 0 < θ) (_hθ1 : θ < 1) (hγ : β < 1 - θ / (T : ℝ)) :
    0 < adamThetaStep θ T ∧
      adamThetaStep θ T < 1 ∧
      0 < 1 - adamThetaStep θ T ∧
      1 - adamThetaStep θ T = θ / (T : ℝ) ∧
      0 ≤ adamGamma β θ T ∧
      adamGamma β θ T < 1 ∧
      1 - θ ≤ adamThetaStep θ T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hθ_step_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def]; linarith
  have hθ_step_lt1 : adamThetaStep θ T < 1 := by
    rw [adamThetaStep_def]
    have hdiv_pos : 0 < θ / (T : ℝ) := div_pos hθ0 hT_pos
    linarith
  have h1m_eq : 1 - adamThetaStep θ T = θ / (T : ℝ) := by
    rw [adamThetaStep_def]; ring
  have h1m_pos : 0 < 1 - adamThetaStep θ T := by
    rw [h1m_eq]; exact div_pos hθ0 hT_pos
  have hγ_nonneg : 0 ≤ adamGamma β θ T := by
    rw [adamGamma_def]; exact div_nonneg hβ0 hθ_step_pos.le
  have hγ_lt1 : adamGamma β θ T < 1 := by
    unfold adamGamma
    rw [div_lt_one hθ_step_pos]
    exact hγ
  have h1mθ : 1 - θ ≤ adamThetaStep θ T := by
    rw [adamThetaStep_def]
    have hdiv_le : θ / (T : ℝ) ≤ θ := div_le_self hθ0.le hT_ge1
    linarith
  exact ⟨hθ_step_pos, hθ_step_lt1, h1m_pos, h1m_eq, hγ_nonneg, hγ_lt1, h1mθ⟩

/-- Combined state of the parameter server and `N` workers in `Efficient-Adam`
over `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure EfficientAdamState (d N : ℕ) where
  /-- Current shared iterate `x_t` on server and workers. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Server error-feedback accumulator `e_t`. -/
  eServer : EuclideanSpace ℝ (Fin d)
  /-- Per-worker error-feedback accumulators `e_t^(i)`. -/
  eWorker : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Per-worker first-moment accumulators `m_t^(i)` (coordinatewise). -/
  m : Fin N → Fin d → ℝ
  /-- Per-worker second-moment accumulators `v_t^(i)` (coordinatewise). -/
  v : Fin N → Fin d → ℝ

/-- Initial state of `Efficient-Adam`:
`x₁`, `e₁ = 0`, `e₁^(i) = 0`, `m₀^(i) = 0`, and `v₀^(i) = ε · 1`. -/
def EfficientAdamState.init {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    EfficientAdamState d N where
  x := x₁
  eServer := 0
  eWorker := fun _ ↦ 0
  m := fun _ _ ↦ 0
  v := fun _ _ ↦ eps

@[simp, grind =]
theorem EfficientAdamState.init_x {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    (EfficientAdamState.init (N := N) x₁ eps).x = x₁ := rfl

@[simp, grind =]
theorem EfficientAdamState.init_eServer {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    (EfficientAdamState.init (N := N) x₁ eps).eServer = 0 := rfl

@[simp, grind =]
theorem EfficientAdamState.init_eWorker {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (i : Fin N) :
    (EfficientAdamState.init (N := N) x₁ eps).eWorker i = 0 := rfl

@[simp, grind =]
theorem EfficientAdamState.init_m {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (i : Fin N) (j : Fin d) :
    (EfficientAdamState.init (N := N) x₁ eps).m i j = 0 := rfl

@[simp, grind =]
theorem EfficientAdamState.init_v {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (eps : ℝ)
    (i : Fin N) (j : Fin d) :
    (EfficientAdamState.init (N := N) x₁ eps).v i j = eps := rfl

/-- Single synchronous round of `Efficient-Adam` given step size `α_t`, momentum `β`,
second-moment decay `θ_t`, server quantizer `Q_s`, worker quantizer `Q_w`, and worker stochastic
gradients `g : Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def efficientAdamStep {d N : ℕ} (α_t β θ_t : ℝ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : EfficientAdamState d N) (g : Fin N → EuclideanSpace ℝ (Fin d)) :
    EfficientAdamState d N :=
  let v' : Fin N → Fin d → ℝ := fun i j ↦ θ_t * st.v i j + (1 - θ_t) * (g i j) ^ 2
  let m' : Fin N → Fin d → ℝ := fun i j ↦ β * st.m i j + (1 - β) * g i j
  let stepVec : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ vecOfFn fun j ↦ α_t * m' i j / Real.sqrt (v' i j)
  let δWorker : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ Q_w (stepVec i + st.eWorker i)
  let eWorker' : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ stepVec i + st.eWorker i - δWorker i
  let δHat : EuclideanSpace ℝ (Fin d) :=
    ((N : ℝ)⁻¹) • ∑ i : Fin N, δWorker i
  let δTilde : EuclideanSpace ℝ (Fin d) :=
    Q_s (δHat + st.eServer)
  let eServer' : EuclideanSpace ℝ (Fin d) :=
    δHat + st.eServer - δTilde
  { x := st.x - δTilde
    eServer := eServer'
    eWorker := eWorker'
    m := m'
    v := v' }

/-- Full deterministic trajectory of `Efficient-Adam` for a given sample path of worker
stochastic gradients `g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def efficientAdamRun {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) : ℕ → EfficientAdamState d N
  | 0 => EfficientAdamState.init x₁ eps
  | t + 1 =>
    efficientAdamStep (adamAlphaStep α T) β (adamThetaStep θ T) Q_s Q_w
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t) (g t)

section TrajectoryAPI

variable {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
  (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem efficientAdamRun_zero :
    efficientAdamRun x₁ α β θ eps T Q_s Q_w g 0 = EfficientAdamState.init x₁ eps := rfl

@[simp, grind =]
theorem efficientAdamRun_succ (t : ℕ) :
    efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1) =
      efficientAdamStep (adamAlphaStep α T) β (adamThetaStep θ T) Q_s Q_w
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t) (g t) := rfl

/-- Negative unquantized worker update `Δ_t^(i) = - α_t * m_t^(i) / √v_t^(i)` at step `t`. -/
noncomputable def adamDelta (t : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  let st' := efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)
  vecOfFn fun j ↦ - adamAlphaStep α T * st'.m i j / Real.sqrt (st'.v i j)

/-- Average worker update `Δ_t = (1 / N) ∑ i, Δ_t^(i)`. -/
noncomputable def adamDeltaBar (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, adamDelta x₁ α β θ eps T Q_s Q_w g t i

/-- Worker quantized update `δ_t^(i) = Q_w(-Δ_t^(i) + e_t^(i))`. -/
noncomputable def adamWorkerDelta (t : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g t
  Q_w (- adamDelta x₁ α β θ eps T Q_s Q_w g t i + st.eWorker i)

/-- Server averaged worker update `δ̂_t = (1 / N) ∑ i, δ_t^(i)`. -/
noncomputable def adamServerAvg (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, adamWorkerDelta x₁ α β θ eps T Q_s Q_w g t i

/-- Server broadcast update `δ̃_t = Q_s(δ̂_t + e_t)`. -/
noncomputable def adamServerBroadcast (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g t
  Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g t + st.eServer)

/-- Average worker error feedback `E_t = (1 / N) ∑ i, e_t^(i)`. -/
noncomputable def adamAvgWorkerError (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g t
  ((N : ℝ)⁻¹) • ∑ i : Fin N, st.eWorker i

/-- Server virtual iterate `x̃_t = x_t - e_t`. -/
noncomputable def adamVirtualTilde (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g t
  st.x - st.eServer

/-- Combined virtual iterate `x̂_t = x̃_t - E_t = x_t - e_t - E_t`. -/
noncomputable def adamVirtualHat (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
    adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t

theorem adamDelta_def (t : ℕ) (i : Fin N) :
    adamDelta x₁ α β θ eps T Q_s Q_w g t i =
      vecOfFn fun j ↦
        - adamAlphaStep α T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).m i j /
          Real.sqrt ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j) := rfl

theorem adamDelta_apply (t : ℕ) (i : Fin N) (j : Fin d) :
    adamDelta x₁ α β θ eps T Q_s Q_w g t i j =
      - adamAlphaStep α T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).m i j /
        Real.sqrt ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j) := rfl

theorem adamDeltaBar_def (t : ℕ) :
    adamDeltaBar x₁ α β θ eps T Q_s Q_w g t =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, adamDelta x₁ α β θ eps T Q_s Q_w g t i := rfl

theorem adamWorkerDelta_def (t : ℕ) (i : Fin N) :
    adamWorkerDelta x₁ α β θ eps T Q_s Q_w g t i =
      Q_w (- adamDelta x₁ α β θ eps T Q_s Q_w g t i +
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i) := rfl

theorem adamServerAvg_def (t : ℕ) :
    adamServerAvg x₁ α β θ eps T Q_s Q_w g t =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, adamWorkerDelta x₁ α β θ eps T Q_s Q_w g t i := rfl

theorem adamServerBroadcast_def (t : ℕ) :
    adamServerBroadcast x₁ α β θ eps T Q_s Q_w g t =
      Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer) := rfl

theorem adamAvgWorkerError_def (t : ℕ) :
    adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t =
      ((N : ℝ)⁻¹) • ∑ i : Fin N, (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i := rfl

theorem adamVirtualTilde_def (t : ℕ) :
    adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t =
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x -
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer := rfl

theorem adamVirtualHat_def (t : ℕ) :
    adamVirtualHat x₁ α β θ eps T Q_s Q_w g t =
      adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
        adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t := rfl

@[simp]
theorem efficientAdamRun_x_zero :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g 0).x = x₁ := rfl

@[simp]
theorem efficientAdamRun_eServer_zero :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g 0).eServer = 0 := rfl

@[simp]
theorem efficientAdamRun_eWorker_zero (i : Fin N) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g 0).eWorker i = 0 := rfl

@[simp]
theorem efficientAdamRun_m_zero (i : Fin N) (j : Fin d) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g 0).m i j = 0 := rfl

@[simp]
theorem efficientAdamRun_v_zero (i : Fin N) (j : Fin d) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g 0).v i j = eps := rfl

theorem adamDelta_neg_eq (t : ℕ) (i : Fin N) :
    - adamDelta x₁ α β θ eps T Q_s Q_w g t i =
      vecOfFn fun j ↦
        adamAlphaStep α T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).m i j /
          Real.sqrt ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j) := by
  ext j
  simp [adamDelta, neg_div]

theorem efficientAdamRun_v_succ (t : ℕ) (i : Fin N) (j : Fin d) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j =
      adamThetaStep θ T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j +
        (1 - adamThetaStep θ T) * (g t i j) ^ 2 := rfl

theorem efficientAdamRun_m_succ (t : ℕ) (i : Fin N) (j : Fin d) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).m i j =
      β * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).m i j + (1 - β) * g t i j := rfl

private lemma stepVec_eq_neg_adamDelta (t : ℕ) (i : Fin N) :
    (vecOfFn fun j ↦
      (α / Real.sqrt T) *
        (β * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).m i j + (1 - β) * g t i j) /
        Real.sqrt
          ((1 - θ / (T : ℝ)) * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j +
            (1 - (1 - θ / (T : ℝ))) * (g t i j) ^ 2)) =
      - adamDelta x₁ α β θ eps T Q_s Q_w g t i := by
  rw [adamDelta_neg_eq]
  rfl

theorem efficientAdamRun_eWorker_succ (t : ℕ) (i : Fin N) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).eWorker i =
      (- adamDelta x₁ α β θ eps T Q_s Q_w g t i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i) -
        adamWorkerDelta x₁ α β θ eps T Q_s Q_w g t i := by
  dsimp [efficientAdamRun, efficientAdamStep, adamWorkerDelta]
  rw [stepVec_eq_neg_adamDelta]

theorem efficientAdamRun_eServer_succ (t : ℕ) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).eServer =
      (adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer) -
        adamServerBroadcast x₁ α β θ eps T Q_s Q_w g t := by
  dsimp [efficientAdamRun, efficientAdamStep, adamServerBroadcast, adamServerAvg, adamWorkerDelta]
  simp_rw [stepVec_eq_neg_adamDelta]

theorem efficientAdamRun_x_succ (t : ℕ) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).x =
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).x -
        adamServerBroadcast x₁ α β θ eps T Q_s Q_w g t := by
  dsimp [efficientAdamRun, efficientAdamStep, adamServerBroadcast, adamServerAvg, adamWorkerDelta]
  simp_rw [stepVec_eq_neg_adamDelta]

@[simp]
theorem adamVirtualTilde_zero :
    adamVirtualTilde x₁ α β θ eps T Q_s Q_w g 0 = x₁ := by
  simp [adamVirtualTilde]

@[simp]
theorem adamAvgWorkerError_zero :
    adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g 0 = 0 := by
  simp [adamAvgWorkerError]

@[simp]
theorem adamVirtualHat_zero :
    adamVirtualHat x₁ α β θ eps T Q_s Q_w g 0 = x₁ := by
  simp [adamVirtualHat]

/-- Server virtual-iterate recursion: `x̃_{t+1} = x̃_t - δ̂_t`. -/
theorem adamVirtualTilde_succ (t : ℕ) :
    adamVirtualTilde x₁ α β θ eps T Q_s Q_w g (t + 1) =
      adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
        adamServerAvg x₁ α β θ eps T Q_s Q_w g t := by
  unfold adamVirtualTilde
  dsimp only
  rw [efficientAdamRun_x_succ, efficientAdamRun_eServer_succ]
  abel

/-- Combined virtual-iterate recursion: `x̂_{t+1} = x̂_t + Δ_t`. -/
theorem adamVirtualHat_succ (t : ℕ) :
    adamVirtualHat x₁ α β θ eps T Q_s Q_w g (t + 1) =
      adamVirtualHat x₁ α β θ eps T Q_s Q_w g t +
        adamDeltaBar x₁ α β θ eps T Q_s Q_w g t := by
  unfold adamVirtualHat
  rw [adamVirtualTilde_succ]
  have hsum : adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
      adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g (t + 1) =
      - adamDeltaBar x₁ α β θ eps T Q_s Q_w g t +
        adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t := by
    unfold adamServerAvg adamAvgWorkerError adamDeltaBar
    simp_rw [efficientAdamRun_eWorker_succ]
    rw [← smul_add, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin N,
        adamWorkerDelta x₁ α β θ eps T Q_s Q_w g t i +
          ((- adamDelta x₁ α β θ eps T Q_s Q_w g t i +
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i) -
            adamWorkerDelta x₁ α β θ eps T Q_s Q_w g t i) =
          - adamDelta x₁ α β θ eps T Q_s Q_w g t i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i := fun i ↦ by abel
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib, smul_add, smul_neg]
  calc (adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
          adamServerAvg x₁ α β θ eps T Q_s Q_w g t) -
        adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g (t + 1)
      = adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
          (adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
            adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g (t + 1)) := by abel
    _ = adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
          (- adamDeltaBar x₁ α β θ eps T Q_s Q_w g t +
            adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t) := by rw [hsum]
    _ = (adamVirtualTilde x₁ α β θ eps T Q_s Q_w g t -
          adamAvgWorkerError x₁ α β θ eps T Q_s Q_w g t) +
        adamDeltaBar x₁ α β θ eps T Q_s Q_w g t := by abel

/-- Positivity and exponential lower bound for second-moment accumulators `v_t^(i)`. -/
theorem efficientAdamRun_v_pos {heps : 0 < eps} {hθ_pos : 0 < adamThetaStep θ T}
    {hθ_lt1 : adamThetaStep θ T < 1} (t : ℕ) (i : Fin N) (j : Fin d) :
    0 < (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j := by
  induction t with
  | zero => simpa using heps
  | succ t ih =>
    rw [efficientAdamRun_v_succ]
    have h1 : 0 < adamThetaStep θ T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j :=
      mul_pos hθ_pos ih
    have h2 : 0 ≤ (1 - adamThetaStep θ T) * (g t i j) ^ 2 :=
      mul_nonneg (sub_pos.mpr hθ_lt1).le (sq_nonneg _)
    linarith

/-- One-step monotonicity `θ_t * v_t^(i) ≤ v_{t+1}^(i)`. -/
theorem theta_mul_v_le_v_succ {hθ_lt1 : adamThetaStep θ T < 1} (t : ℕ) (i : Fin N) (j : Fin d) :
    adamThetaStep θ T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j ≤
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)).v i j := by
  rw [efficientAdamRun_v_succ]
  have h2 : 0 ≤ (1 - adamThetaStep θ T) * (g t i j) ^ 2 :=
    mul_nonneg (sub_pos.mpr hθ_lt1).le (sq_nonneg _)
  linarith

/-- Multi-step geometric lower bound `θ_t^(t - k) * v_k^(i) ≤ v_t^(i)` for `k ≤ t`. -/
theorem theta_pow_mul_v_le_v {hθ_pos : 0 < adamThetaStep θ T}
    {hθ_lt1 : adamThetaStep θ T < 1} {k t : ℕ} (hkt : k ≤ t) (i : Fin N) (j : Fin d) :
    adamThetaStep θ T ^ (t - k) * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).v i j ≤
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkt
  clear hkt
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    calc adamThetaStep θ T *
          (adamThetaStep θ T ^ m * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).v i j)
        ≤ adamThetaStep θ T * (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (k + m)).v i j :=
          mul_le_mul_of_nonneg_left ih hθ_pos.le
      _ ≤ (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (k + m + 1)).v i j :=
          theta_mul_v_le_v_succ x₁ α β θ eps T Q_s Q_w g (hθ_lt1 := hθ_lt1) (k + m) i j

/-- Closed-form geometric-series representation of `m_t^(i)`. -/
theorem efficientAdamRun_m_eq_sum (t : ℕ) (i : Fin N) (j : Fin d) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).m i j =
      ∑ k ∈ Finset.range t, β ^ (t - 1 - k) * (1 - β) * g k i j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [efficientAdamRun_m_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < t := Finset.mem_range.mp hk
    have hexp : t - k = (t - 1 - k) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- Coordinatewise closed-form decomposition of `v_t^(i)`. -/
theorem efficientAdamRun_v_eq_add_sum (t : ℕ) (i : Fin N) (j : Fin d) :
    (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j =
      adamThetaStep θ T ^ t * eps +
        ∑ k ∈ Finset.range t,
          adamThetaStep θ T ^ (t - 1 - k) * (1 - adamThetaStep θ T) * (g k i j) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [efficientAdamRun_v_succ, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    have hsum : (∑ k ∈ Finset.range t,
          adamThetaStep θ T *
            (adamThetaStep θ T ^ (t - 1 - k) * (1 - adamThetaStep θ T) * (g k i j) ^ 2)) =
        ∑ k ∈ Finset.range t,
          adamThetaStep θ T ^ (t - k) * (1 - adamThetaStep θ T) * (g k i j) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < t := Finset.mem_range.mp hk
      have hexp : t - k = (t - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsum]
    ring

/-- Sum of squared-gradient terms is bounded above by `v_t^(i)` when `0 ≤ θ_t` and `0 ≤ ε`. -/
theorem sum_theta_pow_mul_sq_le_v {hθ_nonneg : 0 ≤ adamThetaStep θ T} {heps : 0 ≤ eps}
    (t : ℕ) (i : Fin N) (j : Fin d) :
    ∑ k ∈ Finset.range t,
        adamThetaStep θ T ^ (t - 1 - k) * (1 - adamThetaStep θ T) * (g k i j) ^ 2 ≤
      (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j := by
  rw [efficientAdamRun_v_eq_add_sum]
  have h0 : 0 ≤ adamThetaStep θ T ^ t * eps := mul_nonneg (pow_nonneg hθ_nonneg t) heps
  linarith

end TrajectoryAPI

/-! ### Filtration Measurability of Efficient-Adam Trajectories -/

section Measurability

/-- Filtration measurability: if `Q_s` and `Q_w` are measurable and each stochastic gradient
`g t i` is `ℱ (t + 1)`-measurable, then the state at step `t` (`x_t`, `eServer_t`, `eWorker_t`,
`m_t`, `v_t`) is `ℱ t`-measurable. -/
theorem measurable_efficientAdamState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ_s : Measurable Q_s) (hQ_w : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hg : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (g t i)) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).x) ∧
      Measurable[ℱ t]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).eServer) ∧
      (∀ i, Measurable[ℱ t]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).eWorker i)) ∧
      (∀ i j, Measurable[ℱ t]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).m i j)) ∧
      (∀ i j, Measurable[ℱ t]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).v i j)) := by
  induction t with
  | zero =>
    refine ⟨measurable_const, measurable_const, fun _ ↦ measurable_const,
      fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const⟩
  | succ t ih =>
    have hm_x : Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).x) :=
      ih.1.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_eS : Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).eServer) :=
      ih.2.1.mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_eW : ∀ i, Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).eWorker i) :=
      fun i ↦ (ih.2.2.1 i).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_m : ∀ i j, Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).m i j) :=
      fun i j ↦ (ih.2.2.2.1 i j).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_v : ∀ i j, Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t).v i j) :=
      fun i j ↦ (ih.2.2.2.2 i j).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hm_g : ∀ i j, Measurable[ℱ (t + 1)] (fun ω ↦ g t i ω j) :=
      fun i j ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
        (hg t i).measurable
    have hm_v' : ∀ i j, Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) (t + 1)).v i j) :=
      fun i j ↦ (measurable_const.mul (hm_v i j)).add
        (measurable_const.mul ((hm_g i j).pow_const 2))
    have hm_m' : ∀ i j, Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) (t + 1)).m i j) :=
      fun i j ↦ (measurable_const.mul (hm_m i j)).add (measurable_const.mul (hm_g i j))
    have hm_step : ∀ i, Measurable[ℱ (t + 1)]
        (fun ω ↦ - adamDelta x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t i) := by
      intro i
      simp_rw [adamDelta_neg_eq]
      refine @measurable_vecOfFn Ω (ℱ (t + 1)) d _ fun j ↦ ?_
      exact (measurable_const.mul (hm_m' i j)).div ((hm_v' i j).sqrt)
    have hm_dW : ∀ i, Measurable[ℱ (t + 1)]
        (fun ω ↦ adamWorkerDelta x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t i) :=
      fun i ↦ hQ_w.comp ((hm_step i).add (hm_eW i))
    have hm_eW' : ∀ i, Measurable[ℱ (t + 1)]
        (fun ω ↦
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) (t + 1)).eWorker i) := by
      intro i
      simp_rw [efficientAdamRun_eWorker_succ]
      exact ((hm_step i).add (hm_eW i)).sub (hm_dW i)
    have hm_dHat : Measurable[ℱ (t + 1)]
        (fun ω ↦ adamServerAvg x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t) := by
      dsimp [adamServerAvg]
      exact Measurable.const_smul
        (Finset.measurable_sum Finset.univ fun i _ ↦ hm_dW i) (N : ℝ)⁻¹
    have hm_dTilde : Measurable[ℱ (t + 1)]
        (fun ω ↦ adamServerBroadcast x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) t) :=
      hQ_s.comp (hm_dHat.add hm_eS)
    have hm_eS' : Measurable[ℱ (t + 1)]
        (fun ω ↦
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) (t + 1)).eServer) := by
      simp_rw [efficientAdamRun_eServer_succ]
      exact (hm_dHat.add hm_eS).sub hm_dTilde
    have hm_x' : Measurable[ℱ (t + 1)]
        (fun ω ↦ (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i ↦ g k i ω) (t + 1)).x) := by
      simp_rw [efficientAdamRun_x_succ]
      exact hm_x.sub hm_dTilde
    exact ⟨hm_x', hm_eS', hm_eW', hm_m', hm_v'⟩

end Measurability

/-! ### Complexity Constants (`Theorem 1` and `Corollary 1`) -/

/-- Constant `C₁ = ((β / (1 - β)) / √((1 - γ) * θ₁) + 1)^2`. -/
noncomputable def adamC1 (β θ : ℝ) (T : ℕ) : ℝ :=
  ((β / (1 - β)) / Real.sqrt ((1 - adamGamma β θ T) * adamThetaStep θ T) + 1) ^ 2

/-- Constant `C₂` governing the non-quantization overhead in the iteration complexity bound. -/
noncomputable def adamC2 (d : ℕ) (α β θ eps L G δ_s δ_w : ℝ) (T : ℕ) : ℝ :=
  let γ := adamGamma β θ T
  let c1 := adamC1 β θ T
  ((d : ℝ) / (1 - Real.sqrt γ)) *
    (((2 - δ_w) * (2 - δ_s) * α ^ 2 * L) / (θ * (1 - Real.sqrt γ) ^ 2 * δ_w * δ_s) +
      (2 * c1 * G * α) / Real.sqrt θ) *
    (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))

/-- Constant `C₃ = √((d / (θ * (1 - √γ)^4)) * (log(1 + G^2 / (ε d)) + θ / (1 - θ)))`. -/
noncomputable def adamC3 (d : ℕ) (β θ eps G : ℝ) (T : ℕ) : ℝ :=
  let γ := adamGamma β θ T
  Real.sqrt (((d : ℝ) / (θ * (1 - Real.sqrt γ) ^ 4)) *
    (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)))

/-- Constant `C₄` specializing `C₂` to `δ_s = δ_w = 1/2`
(where `(2 - δ_w)(2 - δ_s)/(δ_w δ_s) = 9`). -/
noncomputable def adamC4 (d : ℕ) (α β θ eps L G : ℝ) (T : ℕ) : ℝ :=
  let γ := adamGamma β θ T
  let c1 := adamC1 β θ T
  ((d : ℝ) / (1 - Real.sqrt γ)) *
    ((9 * α ^ 2 * L) / (θ * (1 - Real.sqrt γ) ^ 2) + (2 * c1 * G * α) / Real.sqrt θ) *
    (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))

theorem adamC1_def (β θ : ℝ) (T : ℕ) :
    adamC1 β θ T =
      ((β / (1 - β)) / Real.sqrt ((1 - adamGamma β θ T) * adamThetaStep θ T) + 1) ^ 2 := rfl

theorem adamC2_def (d : ℕ) (α β θ eps L G δ_s δ_w : ℝ) (T : ℕ) :
    adamC2 d α β θ eps L G δ_s δ_w T =
      ((d : ℝ) / (1 - Real.sqrt (adamGamma β θ T))) *
        (((2 - δ_w) * (2 - δ_s) * α ^ 2 * L) /
            (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2 * δ_w * δ_s) +
          (2 * adamC1 β θ T * G * α) / Real.sqrt θ) *
        (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) := rfl

theorem adamC3_def (d : ℕ) (β θ eps G : ℝ) (T : ℕ) :
    adamC3 d β θ eps G T =
      Real.sqrt (((d : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 4)) *
        (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ))) := rfl

theorem adamC4_def (d : ℕ) (α β θ eps L G : ℝ) (T : ℕ) :
    adamC4 d α β θ eps L G T =
      ((d : ℝ) / (1 - Real.sqrt (adamGamma β θ T))) *
        ((9 * α ^ 2 * L) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 2) +
          (2 * adamC1 β θ T * G * α) / Real.sqrt θ) *
        (Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ)) := rfl

/-- When `δ_s = 1 / 2` and `δ_w = 1 / 2`, `adamC2` equals `adamC4`. -/
theorem adamC2_half_eq_adamC4 (d : ℕ) (α β θ eps L G : ℝ) (T : ℕ) :
    adamC2 d α β θ eps L G (1 / 2) (1 / 2) T = adamC4 d α β θ eps L G T := by
  rw [adamC2_def, adamC4_def]
  set s := (1 - Real.sqrt (adamGamma β θ T)) ^ 2
  have hcoeff : ((2 - (1 / 2 : ℝ)) * (2 - (1 / 2 : ℝ)) * α ^ 2 * L) /
      (θ * s * (1 / 2 : ℝ) * (1 / 2 : ℝ)) =
      (9 * α ^ 2 * L) / (θ * s) := by
    have hmul : θ * s * (1 / 2 : ℝ) * (1 / 2 : ℝ) = (θ * s) * (1 / 4 : ℝ) := by ring
    have hnum : (2 - (1 / 2 : ℝ)) * (2 - (1 / 2 : ℝ)) * α ^ 2 * L =
        (9 * α ^ 2 * L) * (1 / 4 : ℝ) := by ring
    rw [hmul, hnum, mul_div_mul_right _ _ (by norm_num)]
  rw [hcoeff]

/-- Nonnegativity of `adamC1`, `adamC2`, `adamC3`, `adamC4` under standard hyperparameters. -/
theorem adam_constants_nonneg {d : ℕ} {α β θ eps L G δ_s δ_w : ℝ} {T : ℕ}
    (hT : 0 < T) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (heps : 0 < eps) (hγ : β < 1 - θ / (T : ℝ)) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hδs : 0 < δ_s) (hδs1 : δ_s ≤ 2) (hδw : 0 < δ_w) (hδw1 : δ_w ≤ 2) :
    0 ≤ adamC1 β θ T ∧
      0 ≤ adamC2 d α β θ eps L G δ_s δ_w T ∧
      0 ≤ adamC3 d β θ eps G T ∧
      0 ≤ adamC4 d α β θ eps L G T := by
  obtain ⟨_, _, _, _, hγ_nonneg, hγ_lt1, _⟩ :=
    adam_schedule_bounds hT hβ0 hθ0 hθ1 hγ
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have h1msq : 0 < 1 - Real.sqrt (adamGamma β θ T) := by
    have hsq_lt : Real.sqrt (adamGamma β θ T) < 1 := by
      calc Real.sqrt (adamGamma β θ T) < Real.sqrt 1 := Real.sqrt_lt_sqrt hγ_nonneg hγ_lt1
        _ = 1 := Real.sqrt_one
    linarith
  have hlog_nonneg : 0 ≤ Real.log (1 + G ^ 2 / (eps * (d : ℝ))) := by
    apply Real.log_nonneg
    have : 0 ≤ G ^ 2 / (eps * (d : ℝ)) := by positivity
    linarith
  have hbr_nonneg : 0 ≤ Real.log (1 + G ^ 2 / (eps * (d : ℝ))) + θ / (1 - θ) := by
    have hθ_div : 0 ≤ θ / (1 - θ) := div_nonneg hθ0.le (sub_pos.mpr hθ1).le
    linarith
  have hc1 : 0 ≤ adamC1 β θ T := sq_nonneg _
  have hc3 : 0 ≤ adamC3 d β θ eps G T := Real.sqrt_nonneg _
  have h2s : 0 ≤ 2 - δ_s := sub_nonneg.mpr hδs1
  have h2w : 0 ≤ 2 - δ_w := sub_nonneg.mpr hδw1
  have hc2 : 0 ≤ adamC2 d α β θ eps L G δ_s δ_w T := by
    rw [adamC2_def]
    positivity
  have hc4 : 0 ≤ adamC4 d α β θ eps L G T := by
    rw [← adamC2_half_eq_adamC4]
    rw [adamC2_def]
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hhalf_le : (1 / 2 : ℝ) ≤ 2 := by norm_num
    positivity
  exact ⟨hc1, hc2, hc3, hc4⟩

end Papers.arxiv_2205_14473
