module

public import Papers.arxiv_2205_12200.HkAlphaInterpolation
public import Papers.arxiv_2205_12200.ObservabilityDecay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Decay on `H^k_α(I)` and Pointwise `L² → H²_α` Smoothing for the Kawahara Semigroup

Exponential decay of the linear Kawahara contraction semigroup `{S(t)}_{t ≥ 0}` on every
boundary-adapted Sobolev space `H^k_α(I)` (`k = 0, 1, 2, 3, 4, 5`) via `D(A) = H⁵_α(I)` graph-norm
equivalence and real `K`-method interpolation, together with the instantaneous `L²(I) → H²_α(I)`
dispersive smoothing operator `S_{H²}(t)` (`t > 0`), its joint continuity on `(0, ∞) × L²(I)`, and
its combined exponential-smoothing kernel bound, following Roberto de A. Capistrano-Filho and
Isadora Maria de Jesus, *Massera's theorems for a higher order dispersive system*
(`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5 (2023)), proved under standard Lean
axioms.

## Main declarations

* `kawaharaSemigroupH5`, `valueHkL_kawaharaSemigroupH5`, `norm_kawaharaSemigroupH5_le`:
  restriction of `{S(t)}` to `D(A) = H⁵_α(I)` with exponential decay rate `kawaharaDecayRate`.
* `kawaharaSemigroupHkAlpha`, `valueHkL_kawaharaSemigroupHkAlpha`, `kawaharaSemigroupHkAlpha_zero`,
  `kawaharaSemigroupHkAlpha_add`, `norm_kawaharaSemigroupHkAlpha_le`: interpolated semigroup
  operators on `H^k_α(I)` for every `k ≤ 5`.
* `theorem_1_1_semigroup_decay`: uniform-rate exponential decay on `H^k_α(I)` (`k = 0, …, 5`).
* `kawaharaSemigroupH2Alpha`, `kawaharaSemigroupH2`, `valueHkL_kawaharaSemigroupH2`,
  `kawaharaSemigroupH2_mem_hkAlphaSubmodule`, `kawaharaSemigroupH2Alpha_add_left`,
  `kawaharaSemigroupH2Alpha_add_right`, `continuousOn_kawaharaSemigroupH2AlphaFun`,
  `continuousOn_kawaharaSemigroupH2Fun`: instantaneous `L²(I) → H²_α(I)` smoothing operator for
  `t > 0`, semigroup compatibility, and joint continuity on `(0, ∞) × L²(I)`.
* `proposition_2_4_h2_smoothing`, `norm_kawaharaSemigroupH2_le`,
  `norm_kawaharaSemigroupH2_le_exp_kernel`: `L²(I) → H²(I)` smoothing estimate and combined
  exponential-smoothing Duhamel bound.

## Source correspondence

* Section 1.4 & Section 2.2, Theorem 1.1 (`main.tex` L196–201,
  L348–368): `kawaharaSemigroupH5`, `kawaharaSemigroupHkAlpha`,
  `norm_kawaharaSemigroupHkAlpha_le`, `theorem_1_1_semigroup_decay`.
* Section 2.1, Proposition 2.4 (`main.tex` L327–346): `kawaharaSemigroupH2Alpha`,
  `kawaharaSemigroupH2`, `norm_kawaharaSemigroupH2_le`, `proposition_2_4_h2_smoothing`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2205_12200

/-! ### 1. Semigroup restriction to `H⁵_α(I)` and interpolation to `H^k_α(I)` (`0 ≤ k ≤ 5`) -/

private def kawaharaH5NormM1 : ℝ :=
  kawaharaDomain_norm_equiv.choose

private def kawaharaH5NormM2 : ℝ :=
  kawaharaDomain_norm_equiv.choose_spec.choose

private lemma kawaharaH5NormM1_pos : 0 < kawaharaH5NormM1 :=
  kawaharaDomain_norm_equiv.choose_spec.choose_spec.1

private lemma kawaharaH5NormM2_pos : 0 < kawaharaH5NormM2 :=
  kawaharaDomain_norm_equiv.choose_spec.choose_spec.2.1

private lemma kawaharaH5Norm_bounds (u : HkSpace 5) :
    kawaharaH5NormM1 * ‖u‖ ≤ ‖valueHkL 5 u‖ + ‖kawaharaDiffL u‖ ∧
      ‖valueHkL 5 u‖ + ‖kawaharaDiffL u‖ ≤ kawaharaH5NormM2 * ‖u‖ :=
  kawaharaDomain_norm_equiv.choose_spec.choose_spec.2.2 u

/-- Continuous linear restriction of the Kawahara semigroup `S(t)` to `D(A) = H⁵_α(I)`. -/
def kawaharaSemigroupH5 (α : ℝ) (hα : |α| < 1) (t : ℝ) :
    HkAlphaSpace α 5 →L[ℝ] HkAlphaSpace α 5 :=
  ((kawaharaResolventOne α hα).comp
    (((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t).comp
      ((valueHkL 5 - kawaharaDiffL).comp (hkAlphaSubmodule α 5).subtypeL))).codRestrict
    (hkAlphaSubmodule α 5) fun _ ↦ kawaharaResolventOne_mem_hkAlphaSubmodule hα _

/-- Underlying `H⁵(I)` value of `kawaharaSemigroupH5` equals `classicalOrbit`. -/
theorem kawaharaSemigroupH5_coe (α : ℝ) (hα : |α| < 1) (t : ℝ) (u : HkAlphaSpace α 5) :
    (kawaharaSemigroupH5 α hα t u : HkSpace 5) = classicalOrbit α hα u.1 t := by
  change kawaharaResolventOne α hα
    ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
      (valueHkL 5 u.1 - kawaharaDiffL u.1)) = classicalOrbit α hα u.1 t
  rw [map_sub, ← valueHkL_classicalOrbit hα u.2 t, ← kawaharaDiffL_classicalOrbit hα u.2 t]
  exact kawaharaResolventOne_left_inv hα (classicalOrbit_mem_hkAlphaSubmodule hα u.1 t)

/-- `L²(I)` value compatibility of `kawaharaSemigroupH5` with `S(t)`. -/
theorem valueHkL_kawaharaSemigroupH5 {α : ℝ} (hα : |α| < 1) (t : ℝ) (u : HkAlphaSpace α 5) :
    valueHkL 5 (kawaharaSemigroupH5 α hα t u : HkSpace 5) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
        (valueHkL 5 (u : HkSpace 5)) := by
  rw [kawaharaSemigroupH5_coe]
  exact valueHkL_classicalOrbit hα u.2 t

/-- Canonical exponential decay prefactor for `S(t)` on `H⁵_α(I)`. -/
def kawaharaH5DecayConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  (kawaharaH5NormM2 / kawaharaH5NormM1) * kawaharaL2DecayConst α hα

/-- Positivity of `kawaharaH5DecayConst`. -/
theorem kawaharaH5DecayConst_pos {α : ℝ} (hα : |α| < 1) : 0 < kawaharaH5DecayConst α hα := by
  have h1 := kawaharaH5NormM1_pos
  have h2 := kawaharaH5NormM2_pos
  have hC := kawaharaL2DecayConst_pos hα
  dsimp [kawaharaH5DecayConst]
  positivity

/-- Exponential decay of `kawaharaSemigroupH5` with rate `kawaharaDecayRate α hα`. -/
theorem norm_kawaharaSemigroupH5_le {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 ≤ t)
    (u : HkAlphaSpace α 5) :
    ‖kawaharaSemigroupH5 α hα t u‖ ≤
      kawaharaH5DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) * ‖u‖ := by
  have hM1 := kawaharaH5NormM1_pos
  have hlow := (kawaharaH5Norm_bounds (classicalOrbit α hα u.1 t)).1
  have hhigh := (kawaharaH5Norm_bounds u.1).2
  have hv := norm_kawaharaSemigroup_le_exp hα (valueHkL 5 u.1) ht
  have hd := norm_kawaharaSemigroup_le_exp hα (kawaharaDiffL u.1) ht
  rw [← valueHkL_classicalOrbit hα u.2 t] at hv
  rw [← kawaharaDiffL_classicalOrbit hα u.2 t] at hd
  have hsum : kawaharaH5NormM1 * ‖classicalOrbit α hα u.1 t‖ ≤
      kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) *
        (kawaharaH5NormM2 * ‖u.1‖) := by
    have hCE : 0 ≤ kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) :=
      mul_nonneg (kawaharaL2DecayConst_pos hα).le (Real.exp_pos _).le
    calc kawaharaH5NormM1 * ‖classicalOrbit α hα u.1 t‖
        ≤ ‖valueHkL 5 (classicalOrbit α hα u.1 t)‖ +
            ‖kawaharaDiffL (classicalOrbit α hα u.1 t)‖ := hlow
      _ ≤ kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) *
              ‖valueHkL 5 u.1‖ +
            kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) *
              ‖kawaharaDiffL u.1‖ := add_le_add hv hd
      _ = kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) *
            (‖valueHkL 5 u.1‖ + ‖kawaharaDiffL u.1‖) := by ring
      _ ≤ kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) *
            (kawaharaH5NormM2 * ‖u.1‖) := mul_le_mul_of_nonneg_left hhigh hCE
  have hnorm_lhs : ‖kawaharaSemigroupH5 α hα t u‖ = ‖classicalOrbit α hα u.1 t‖ := by
    change ‖(kawaharaSemigroupH5 α hα t u : HkSpace 5)‖ = _
    rw [kawaharaSemigroupH5_coe]
  have hnorm_u : (‖u‖ : ℝ) = ‖u.1‖ := rfl
  rw [hnorm_lhs, hnorm_u, kawaharaH5DecayConst]
  have hrew : kawaharaH5NormM2 / kawaharaH5NormM1 * kawaharaL2DecayConst α hα *
      Real.exp (-kawaharaDecayRate α hα * t) * ‖u.1‖ =
      (kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) *
        (kawaharaH5NormM2 * ‖u.1‖)) / kawaharaH5NormM1 := by
    field_simp [hM1.ne']
  rw [hrew, le_div_iff₀ hM1, mul_comm]
  exact hsum

private def kawaharaSemigroupH0 (α : ℝ) (hα : |α| < 1) (t : ℝ) :
    HkAlphaSpace α 0 →L[ℝ] HkAlphaSpace α 0 :=
  (((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t).comp
    ((valueHkL 0).comp (hkAlphaSubmodule α 0).subtypeL)).codRestrict
    (hkAlphaSubmodule α 0) fun _ ↦ mem_hkAlphaSubmodule_zero α _

private lemma valueHkL_kawaharaSemigroupH0 {α : ℝ} (hα : |α| < 1) (t : ℝ)
    (u : HkAlphaSpace α 0) :
    valueHkL 0 (kawaharaSemigroupH0 α hα t u : HkSpace 0) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
        (valueHkL 0 (u : HkSpace 0)) := by
  change valueHkL 0
    ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t (valueHkL 0 u.1)) = _
  rw [valueHkL_apply, TauCeti.Wkp.value_zero]

private lemma norm_kawaharaSemigroupH0_le {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 ≤ t)
    (u : HkAlphaSpace α 0) :
    ‖kawaharaSemigroupH0 α hα t u‖ ≤
      kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * t) * ‖u‖ := by
  change ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
      (valueHkL 0 u.1)‖ ≤ _
  have hv : ‖valueHkL 0 u.1‖ = ‖u‖ := by
    change ‖valueHkL 0 u.1‖ = ‖u.1‖
    rw [valueHkL_apply, TauCeti.Wkp.value_zero]
  rw [← hv]
  exact norm_kawaharaSemigroup_le_exp hα (valueHkL 0 u.1) ht

/-- Linear Kawahara semigroup `S(t)` acting on `H^k_α(I)` for every `0 ≤ k ≤ 5`, defined directly
for `k = 0, 5` and via Peetre `K`-method real interpolation for `1 ≤ k ≤ 4`. -/
def kawaharaSemigroupHkAlpha (α : ℝ) (hα : |α| < 1) (k : ℕ) (hk : k ≤ 5) (t : ℝ) :
    HkAlphaSpace α k →L[ℝ] HkAlphaSpace α k :=
  if h0 : k = 0 then
    h0 ▸ kawaharaSemigroupH0 α hα t
  else if h5 : k = 5 then
    h5 ▸ kawaharaSemigroupH5 α hα t
  else
    hkAlphaInterpolatedOp α k (by omega) (by omega)
      ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t)
      (kawaharaSemigroupH5 α hα t) (valueHkL_kawaharaSemigroupH5 hα t)

/-- `L²(I)` value compatibility: `valueHkL k (S_{H^k_α}(t) u) = S(t) (valueHkL k u)` for all
`k ≤ 5`, `t : ℝ`, and `u : HkAlphaSpace α k`. -/
theorem valueHkL_kawaharaSemigroupHkAlpha {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : k ≤ 5) (t : ℝ)
    (u : HkAlphaSpace α k) :
    valueHkL k (kawaharaSemigroupHkAlpha α hα k hk t u : HkSpace k) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
        (valueHkL k (u : HkSpace k)) := by
  dsimp only [kawaharaSemigroupHkAlpha]
  split_ifs with h0 h5
  · subst h0; exact valueHkL_kawaharaSemigroupH0 hα t u
  · subst h5; exact valueHkL_kawaharaSemigroupH5 hα t u
  · exact valueHkL_hkAlphaInterpolatedOp α k (by omega) (by omega) _ _
      (valueHkL_kawaharaSemigroupH5 hα t) u

/-- Identity property `kawaharaSemigroupHkAlpha α hα k hk 0 u = u`. -/
theorem kawaharaSemigroupHkAlpha_zero {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : k ≤ 5)
    (u : HkAlphaSpace α k) :
    kawaharaSemigroupHkAlpha α hα k hk 0 u = u := by
  apply Subtype.ext
  apply valueHkL_injective k
  rw [valueHkL_kawaharaSemigroupHkAlpha hα hk 0 u,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_zero]
  rfl

/-- Semigroup composition law on `H^k_α(I)` for `s, t ≥ 0`. -/
theorem kawaharaSemigroupHkAlpha_add {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : k ≤ 5)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : HkAlphaSpace α k) :
    kawaharaSemigroupHkAlpha α hα k hk (s + t) u =
      kawaharaSemigroupHkAlpha α hα k hk s (kawaharaSemigroupHkAlpha α hα k hk t u) := by
  apply Subtype.ext
  apply valueHkL_injective k
  rw [valueHkL_kawaharaSemigroupHkAlpha hα hk (s + t) u,
    valueHkL_kawaharaSemigroupHkAlpha hα hk s _,
    valueHkL_kawaharaSemigroupHkAlpha hα hk t u,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_add_apply s t hs ht]

/-- Canonical positive exponential decay prefactor `C_k > 0` for `S(t)` on `H^k_α(I)` (`k ≤ 5`). -/
def kawaharaHkAlphaDecayConst (α : ℝ) (hα : |α| < 1) (k : ℕ) (hk : k ≤ 5) : ℝ :=
  if _h0 : k = 0 then
    kawaharaL2DecayConst α hα
  else if _h5 : k = 5 then
    kawaharaH5DecayConst α hα
  else
    hkAlphaInterpConst α k (by omega) (by omega) *
      (kawaharaL2DecayConst α hα) ^ (1 - (k : ℝ) / 5) *
      (kawaharaH5DecayConst α hα) ^ ((k : ℝ) / 5)

/-- Positivity of `kawaharaHkAlphaDecayConst`. -/
theorem kawaharaHkAlphaDecayConst_pos {α : ℝ} (hα : |α| < 1) (k : ℕ) (hk : k ≤ 5) :
    0 < kawaharaHkAlphaDecayConst α hα k hk := by
  dsimp only [kawaharaHkAlphaDecayConst]
  split_ifs with h0 h5
  · exact kawaharaL2DecayConst_pos hα
  · exact kawaharaH5DecayConst_pos hα
  · have hI := hkAlphaInterpConst_pos α k (by omega) (by omega)
    have hC0 := kawaharaL2DecayConst_pos hα
    have hC5 := kawaharaH5DecayConst_pos hα
    positivity

/-- Uniform-rate exponential decay bound for `kawaharaSemigroupHkAlpha` for all `k ≤ 5` and
`t ≥ 0`. -/
theorem norm_kawaharaSemigroupHkAlpha_le {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : k ≤ 5)
    {t : ℝ} (ht : 0 ≤ t) (u : HkAlphaSpace α k) :
    ‖kawaharaSemigroupHkAlpha α hα k hk t u‖ ≤
      kawaharaHkAlphaDecayConst α hα k hk * Real.exp (-kawaharaDecayRate α hα * t) * ‖u‖ := by
  dsimp only [kawaharaSemigroupHkAlpha, kawaharaHkAlphaDecayConst]
  split_ifs with h0 h5
  · subst h0; exact norm_kawaharaSemigroupH0_le hα ht u
  · subst h5; exact norm_kawaharaSemigroupH5_le hα ht u
  · let C₀ := kawaharaL2DecayConst α hα
    let C₅ := kawaharaH5DecayConst α hα
    let E := Real.exp (-kawaharaDecayRate α hα * t)
    have hC₀ : 0 < C₀ := kawaharaL2DecayConst_pos hα
    have hC₅ : 0 < C₅ := kawaharaH5DecayConst_pos hα
    have hE : 0 < E := Real.exp_pos _
    have hbd := norm_hkAlphaInterpolatedOp_le α k (by omega) (by omega)
      ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t)
      (kawaharaSemigroupH5 α hα t) (valueHkL_kawaharaSemigroupH5 hα t)
      (M₀ := C₀ * E) (M₅ := C₅ * E) (mul_pos hC₀ hE) (mul_pos hC₅ hE)
      (fun x ↦ norm_kawaharaSemigroup_le_exp hα x ht)
      (fun x ↦ norm_kawaharaSemigroupH5_le hα ht x) u
    have hrpow : (C₀ * E) ^ (1 - (k : ℝ) / 5) * (C₅ * E) ^ ((k : ℝ) / 5) =
        C₀ ^ (1 - (k : ℝ) / 5) * C₅ ^ ((k : ℝ) / 5) * E := by
      rw [Real.mul_rpow hC₀.le hE.le, Real.mul_rpow hC₅.le hE.le]
      calc C₀ ^ (1 - (k : ℝ) / 5) * E ^ (1 - (k : ℝ) / 5) *
            (C₅ ^ ((k : ℝ) / 5) * E ^ ((k : ℝ) / 5))
          = C₀ ^ (1 - (k : ℝ) / 5) * C₅ ^ ((k : ℝ) / 5) *
              (E ^ (1 - (k : ℝ) / 5) * E ^ ((k : ℝ) / 5)) := by ring
        _ = C₀ ^ (1 - (k : ℝ) / 5) * C₅ ^ ((k : ℝ) / 5) * E := by
            rw [← Real.rpow_add hE, sub_add_cancel, Real.rpow_one]
    calc ‖hkAlphaInterpolatedOp α k (by omega) (by omega) _ _ _ u‖
        ≤ hkAlphaInterpConst α k (by omega) (by omega) *
            (C₀ * E) ^ (1 - (k : ℝ) / 5) * (C₅ * E) ^ ((k : ℝ) / 5) * ‖u‖ := hbd
      _ = hkAlphaInterpConst α k (by omega) (by omega) *
            ((C₀ * E) ^ (1 - (k : ℝ) / 5) * (C₅ * E) ^ ((k : ℝ) / 5)) * ‖u‖ := by ring
      _ = hkAlphaInterpConst α k (by omega) (by omega) *
            (C₀ ^ (1 - (k : ℝ) / 5) * C₅ ^ ((k : ℝ) / 5) * E) * ‖u‖ := by rw [hrpow]
      _ = hkAlphaInterpConst α k (by omega) (by omega) *
            C₀ ^ (1 - (k : ℝ) / 5) * C₅ ^ ((k : ℝ) / 5) * E * ‖u‖ := by ring

/-- Theorem 1.1 (`main1`): there exists `ω > 0` such that for every `k ∈ {0, 1, 2, 3, 4, 5}`,
there is `C_k > 0` with `‖S(t) u₀‖_{H^k_α(I)} ≤ C_k e^{-ω t} ‖u₀‖_{H^k_α(I)}` for all `t > 0`
and `u₀ ∈ H^k_α(I)`. -/
theorem theorem_1_1_semigroup_decay {α : ℝ} (hα : |α| < 1) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (k : ℕ) (hk : k ≤ 5),
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ u₀ : HkAlphaSpace α k,
        ‖kawaharaSemigroupHkAlpha α hα k hk t u₀‖ ≤ C * Real.exp (-ω * t) * ‖u₀‖ :=
  ⟨kawaharaDecayRate α hα, kawaharaDecayRate_pos hα, fun k hk ↦
    ⟨kawaharaHkAlphaDecayConst α hα k hk, kawaharaHkAlphaDecayConst_pos hα k hk,
      fun _ ht u₀ ↦ norm_kawaharaSemigroupHkAlpha_le hα hk ht.le u₀⟩⟩

/-! ### 2. Instantaneous `L²(I) → H²_α(I)` smoothing (`Proposition 2.4`) -/

private def domainEmbedH5 (α : ℝ) : HkAlphaSpace α 5 →ₗ[ℝ] L2Space :=
  (valueHkL 5).toLinearMap.comp (hkAlphaSubmodule α 5).subtype

private lemma denseRange_domainEmbedH5 (α : ℝ) : DenseRange (domainEmbedH5 α) := by
  have hrange : Set.range (domainEmbedH5 α) = ((kawaharaOp α).domain : Set L2Space) := by
    ext f
    simp only [Set.mem_range, domainEmbedH5, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, SetLike.mem_coe, kawaharaOp_domain, mem_kawaharaDomain_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, hu⟩, fun ⟨u, hu, hf⟩ ↦ ⟨⟨u, hu⟩, hf⟩⟩
  rw [DenseRange, hrange]
  exact kawaharaOp_dense_domain α

private lemma hk5ToHk2L_mem_hkAlpha2 {α : ℝ} {u : HkSpace 5} (hu : u ∈ hkAlphaSubmodule α 5) :
    hk5ToHk2L u ∈ hkAlphaSubmodule α 2 := by
  obtain ⟨h00, h01, h10, h11, _⟩ :=
    (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hu
  have hrep : ∀ j (hj : j < 2),
      iteratedRepL j 2 hj (hk5ToHk2L u) = iteratedRepL j 5 (hj.trans (by decide)) u :=
    fun j hj ↦ by
      rw [iteratedRepL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, value_iteratedH1L,
        iteratedDerivLpL_hk5ToHk2L j hj.le u]
      exact iteratedDerivLpL_ae_eq_iteratedRepL j 5 (hj.trans (by decide)) u
  have htr0 : ∀ j (hj : j < 2),
      traceZeroL j 2 hj (hk5ToHk2L u) = traceZeroL j 5 (hj.trans (by decide)) u := fun j hj ↦ by
    rw [traceZeroL_apply, hrep j hj, ← traceZeroL_apply]
  have htr1 : ∀ j (hj : j < 2),
      traceOneL j 2 hj (hk5ToHk2L u) = traceOneL j 5 (hj.trans (by decide)) u := fun j hj ↦ by
    rw [traceOneL_apply, hrep j hj, ← traceOneL_apply]
  exact mem_hkAlphaSubmodule_two_iff.mpr
    ⟨(htr0 0 (by decide)).trans h00, (htr1 0 (by decide)).trans h01,
      (htr0 1 (by decide)).trans h10, (htr1 1 (by decide)).trans h11⟩

private def rawSemigroupH2ₗ (α : ℝ) (hα : |α| < 1) (t : ℝ) :
    HkAlphaSpace α 5 →ₗ[ℝ] HkSpace 2 :=
  hk5ToHk2L.toLinearMap.comp
    ((hkAlphaSubmodule α 5).subtype.comp (kawaharaSemigroupH5 α hα t).toLinearMap)

private lemma rawSemigroupH2ₗ_apply (α : ℝ) (hα : |α| < 1) (t : ℝ) (w : HkAlphaSpace α 5) :
    rawSemigroupH2ₗ α hα t w = classicalOrbitH2 α hα w.1 t := by
  change hk5ToHk2L (kawaharaSemigroupH5 α hα t w : HkSpace 5) = classicalOrbitH2 α hα w.1 t
  rw [kawaharaSemigroupH5_coe, classicalOrbitH2_apply]

private lemma rawSemigroupH2ₗ_mem_hkAlpha2 (α : ℝ) (hα : |α| < 1) (t : ℝ)
    (w : HkAlphaSpace α 5) :
    rawSemigroupH2ₗ α hα t w ∈ hkAlphaSubmodule α 2 :=
  hk5ToHk2L_mem_hkAlpha2 (kawaharaSemigroupH5 α hα t w).2

/-- Canonical positive constant in the `L²(I) → H²(I)` smoothing bound of Proposition 2.4. -/
def kawaharaH2SmoothingConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  kawaharaHkAlphaDecayConst α hα 2 (by decide) * (2 * Real.sqrt 3 / 3)

/-- Positivity of `kawaharaH2SmoothingConst`. -/
theorem kawaharaH2SmoothingConst_pos {α : ℝ} (hα : |α| < 1) :
    0 < kawaharaH2SmoothingConst α hα := by
  have hC2 := kawaharaHkAlphaDecayConst_pos hα 2 (by decide)
  dsimp [kawaharaH2SmoothingConst]
  positivity

private lemma norm_rawSemigroupH2ₗ_le {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t)
    (w : HkAlphaSpace α 5) :
    ‖rawSemigroupH2ₗ α hα t w‖ ≤
      kawaharaH2SmoothingConst α hα * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1) *
        ‖domainEmbedH5 α w‖ := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  let f : ℝ → ℝ := fun s ↦ ‖classicalOrbitH2 α hα w.1 s‖ ^ 2
  have hf_cont : Continuous f := by
    have hcont : Continuous (fun s ↦ ‖hk5ToHk2L (classicalOrbit α hα w.1 s)‖ ^ 2) :=
      ((hk5ToHk2L.continuous.comp (continuous_classicalOrbit hα w.1)).norm).pow 2
    exact hcont.congr fun s ↦ by dsimp only [f]; rw [classicalOrbitH2_apply]
  let g : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, f r
  have hg_cont : ContinuousOn g (Set.Icc 0 (t / 2)) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ hf_cont.intervalIntegrable a b) 0).continuousOn
  have hg_deriv : ∀ s ∈ Set.Ioo 0 (t / 2), HasDerivAt g (f s) s := fun s _ ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hf_cont.continuousAt
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_hasDerivAt_eq_slope g f (half_pos ht) hg_cont hg_deriv
  have hτ_int : f τ * (t / 2) = ∫ s in Set.Ioo 0 (t / 2), f s := by
    have hg0 : g 0 = 0 := intervalIntegral.integral_same
    have hg_eq : g (t / 2) = ∫ s in Set.Ioo 0 (t / 2), f s := by
      dsimp only [g]
      rw [intervalIntegral.integral_of_le (half_pos ht).le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hg0, sub_zero, sub_zero, hg_eq, eq_div_iff (half_pos ht).ne'] at hτ_eq
    exact hτ_eq
  have hkat := proposition_2_2_h2_integrability_of_domain hα (half_pos ht) w.2
  have hfτ_sq : ‖classicalOrbitH2 α hα w.1 τ‖ ^ 2 ≤
      (4 / 3 : ℝ) * ((1 / (1 - α ^ 2)) * (1 / t) + 1) * ‖valueHkL 5 w.1‖ ^ 2 := by
    have hmul : ‖classicalOrbitH2 α hα w.1 τ‖ ^ 2 * (t / 2) ≤
        (1 / 3 : ℝ) * (1 / (1 - α ^ 2) + 4 * (t / 2)) * ‖valueHkL 5 w.1‖ ^ 2 := by
      change f τ * (t / 2) ≤ _
      rw [hτ_int]
      exact hkat
    have hdiv : ‖classicalOrbitH2 α hα w.1 τ‖ ^ 2 ≤
        ((1 / 3 : ℝ) * (1 / (1 - α ^ 2) + 4 * (t / 2)) * ‖valueHkL 5 w.1‖ ^ 2) / (t / 2) :=
      (le_div_iff₀ (half_pos ht)).mpr hmul
    have hrew : ((1 / 3 : ℝ) * (1 / (1 - α ^ 2) + 4 * (t / 2)) * ‖valueHkL 5 w.1‖ ^ 2) / (t / 2) =
        (4 / 3 : ℝ) * ((1 / (1 - α ^ 2)) * (1 / (2 * t)) + 1) * ‖valueHkL 5 w.1‖ ^ 2 := by
      field_simp [ht.ne', h1α.ne']; ring
    rw [hrew] at hdiv
    have hinv_le : 1 / (2 * t) ≤ 1 / t :=
      one_div_le_one_div_of_le ht (by linarith)
    have hhalf_le : (1 / (1 - α ^ 2)) * (1 / (2 * t)) + 1 ≤
        (1 / (1 - α ^ 2)) * (1 / t) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hinv_le (div_nonneg zero_le_one h1α.le)) le_rfl
    have hstep : (4 / 3 : ℝ) * ((1 / (1 - α ^ 2)) * (1 / (2 * t)) + 1) * ‖valueHkL 5 w.1‖ ^ 2 ≤
        (4 / 3 : ℝ) * ((1 / (1 - α ^ 2)) * (1 / t) + 1) * ‖valueHkL 5 w.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf_le (by norm_num)) (sq_nonneg _)
    exact hdiv.trans hstep
  have hfτ_norm : ‖classicalOrbitH2 α hα w.1 τ‖ ≤
      (2 * Real.sqrt 3 / 3) * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1) *
        ‖valueHkL 5 w.1‖ := by
    have hrad_nn : 0 ≤ (1 / (1 - α ^ 2)) * (1 / t) + 1 :=
      add_nonneg (mul_nonneg (div_nonneg zero_le_one h1α.le) (div_nonneg zero_le_one ht.le))
        zero_le_one
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
    have hcoeff : (2 * Real.sqrt 3 / 3) ^ 2 = 4 / 3 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hcoeff]
    exact hfτ_sq
  let y_t : HkAlphaSpace α 2 := ⟨rawSemigroupH2ₗ α hα t w, rawSemigroupH2ₗ_mem_hkAlpha2 α hα t w⟩
  let y_τ : HkAlphaSpace α 2 := ⟨rawSemigroupH2ₗ α hα τ w, rawSemigroupH2ₗ_mem_hkAlpha2 α hα τ w⟩
  have hflow : y_t = kawaharaSemigroupHkAlpha α hα 2 (by decide) (t - τ) y_τ := by
    apply Subtype.ext
    apply valueHkL_injective 2
    rw [valueHkL_kawaharaSemigroupHkAlpha hα (by decide) (t - τ)]
    dsimp only [y_t, y_τ]
    rw [rawSemigroupH2ₗ_apply, rawSemigroupH2ₗ_apply, classicalOrbitH2_apply,
      classicalOrbitH2_apply, ← iteratedDerivLpL_zero 2,
      iteratedDerivLpL_hk5ToHk2L 0 (Nat.zero_le 2), iteratedDerivLpL_zero,
      ← iteratedDerivLpL_zero 2, iteratedDerivLpL_hk5ToHk2L 0 (Nat.zero_le 2),
      iteratedDerivLpL_zero, valueHkL_classicalOrbit hα w.2 t, valueHkL_classicalOrbit hα w.2 τ,
      ← (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_add_apply
        (t - τ) τ (by linarith [hτ_mem.2]) hτ_mem.1.le,
      sub_add_cancel]
  have hdec := norm_kawaharaSemigroupHkAlpha_le hα (k := 2) (by decide)
    (t := t - τ) (by linarith [hτ_mem.2]) y_τ
  have hexp_le_one : Real.exp (-kawaharaDecayRate α hα * (t - τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (kawaharaDecayRate_pos hα).le)
        (by linarith [hτ_mem.2])
  have hC2_nn : 0 ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) :=
    (kawaharaHkAlphaDecayConst_pos hα 2 (by decide)).le
  have hy_τ_norm : ‖y_τ‖ = ‖classicalOrbitH2 α hα w.1 τ‖ := by
    change ‖rawSemigroupH2ₗ α hα τ w‖ = _
    exact congrArg norm (rawSemigroupH2ₗ_apply α hα τ w)
  have hstep1 : ‖rawSemigroupH2ₗ α hα t w‖ ≤
      kawaharaHkAlphaDecayConst α hα 2 (by decide) * ‖classicalOrbitH2 α hα w.1 τ‖ := by
    have h1 : ‖y_t‖ ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) *
        Real.exp (-kawaharaDecayRate α hα * (t - τ)) * ‖y_τ‖ := by
      rw [hflow]; exact hdec
    have h2 : kawaharaHkAlphaDecayConst α hα 2 (by decide) *
        Real.exp (-kawaharaDecayRate α hα * (t - τ)) * ‖y_τ‖ ≤
        kawaharaHkAlphaDecayConst α hα 2 (by decide) * 1 * ‖y_τ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le_one hC2_nn) (norm_nonneg _)
    change ‖y_t‖ ≤ _
    calc ‖y_t‖ ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) * 1 * ‖y_τ‖ := h1.trans h2
      _ = kawaharaHkAlphaDecayConst α hα 2 (by decide) * ‖classicalOrbitH2 α hα w.1 τ‖ := by
        rw [mul_one, hy_τ_norm]
  have hdom : domainEmbedH5 α w = valueHkL 5 w.1 := rfl
  rw [hdom]
  calc ‖rawSemigroupH2ₗ α hα t w‖
      ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) * ‖classicalOrbitH2 α hα w.1 τ‖ := hstep1
    _ ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) *
          ((2 * Real.sqrt 3 / 3) * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1) *
            ‖valueHkL 5 w.1‖) := mul_le_mul_of_nonneg_left hfτ_norm hC2_nn
    _ = kawaharaH2SmoothingConst α hα * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1) *
          ‖valueHkL 5 w.1‖ := by dsimp [kawaharaH2SmoothingConst]; ring

/-- Instantaneous `L²(I) → H²(I)` smoothing operator `S_{H²}(t)` for `t > 0`, obtained by
continuous extension of `rawSemigroupH2ₗ α hα t` from the dense domain `H⁵_α(I)`. -/
def kawaharaSemigroupH2 (α : ℝ) (hα : |α| < 1) (t : ℝ) (_ht : 0 < t) :
    L2Space →L[ℝ] HkSpace 2 :=
  (rawSemigroupH2ₗ α hα t).extendOfNorm (domainEmbedH5 α)

/-- On classical data `w₀ ∈ H⁵_α(I)`, `kawaharaSemigroupH2` agrees with `classicalOrbitH2`. -/
theorem kawaharaSemigroupH2_of_domain {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t)
    {w₀ : HkSpace 5} (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) :
    kawaharaSemigroupH2 α hα t ht (valueHkL 5 w₀) = classicalOrbitH2 α hα w₀ t := by
  have h := LinearMap.extendOfNorm_eq (denseRange_domainEmbedH5 α)
    (f := rawSemigroupH2ₗ α hα t)
    ⟨kawaharaH2SmoothingConst α hα * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1),
      norm_rawSemigroupH2ₗ_le hα ht⟩ ⟨w₀, hw₀⟩
  exact h.trans (rawSemigroupH2ₗ_apply α hα t ⟨w₀, hw₀⟩)

/-- Every value of `kawaharaSemigroupH2 α hα t ht` lies in `H²_α(I)`. -/
theorem kawaharaSemigroupH2_mem_hkAlphaSubmodule {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t)
    (u₀ : L2Space) :
    kawaharaSemigroupH2 α hα t ht u₀ ∈ hkAlphaSubmodule α 2 := by
  have hclosed : IsClosed
      { u : L2Space | kawaharaSemigroupH2 α hα t ht u ∈ hkAlphaSubmodule α 2 } :=
    (isClosed_hkAlphaSubmodule α 2).preimage (kawaharaSemigroupH2 α hα t ht).continuous
  refine (denseRange_domainEmbedH5 α).induction_on u₀ hclosed fun w ↦ ?_
  change kawaharaSemigroupH2 α hα t ht (valueHkL 5 w.1) ∈ hkAlphaSubmodule α 2
  rw [kawaharaSemigroupH2_of_domain hα ht w.2, ← rawSemigroupH2ₗ_apply α hα t w]
  exact rawSemigroupH2ₗ_mem_hkAlpha2 α hα t w

/-- Instantaneous `L²(I) → H²_α(I)` smoothing operator `S_{H²_α}(t)` for `t > 0`. -/
def kawaharaSemigroupH2Alpha (α : ℝ) (hα : |α| < 1) (t : ℝ) (ht : 0 < t) :
    L2Space →L[ℝ] HkAlphaSpace α 2 :=
  (kawaharaSemigroupH2 α hα t ht).codRestrict (hkAlphaSubmodule α 2)
    (kawaharaSemigroupH2_mem_hkAlphaSubmodule hα ht)

/-- Pointwise coercion of `kawaharaSemigroupH2Alpha` equals `kawaharaSemigroupH2`. -/
theorem kawaharaSemigroupH2Alpha_coe {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t) (u₀ : L2Space) :
    (kawaharaSemigroupH2Alpha α hα t ht u₀ : HkSpace 2) = kawaharaSemigroupH2 α hα t ht u₀ := by
  rfl

/-- `L²(I)` value compatibility: `valueHkL 2 (kawaharaSemigroupH2 α hα t ht u₀) = S(t) u₀` for
every `u₀ ∈ L²(I)` and `t > 0`. -/
theorem valueHkL_kawaharaSemigroupH2 {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t) (u₀ : L2Space) :
    valueHkL 2 (kawaharaSemigroupH2 α hα t ht u₀) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀ := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have hclosed : IsClosed { u : L2Space |
      valueHkL 2 (kawaharaSemigroupH2 α hα t ht u) = S.realOperator t u } :=
    isClosed_eq ((valueHkL 2).continuous.comp (kawaharaSemigroupH2 α hα t ht).continuous)
      (S.realOperator t).continuous
  refine (denseRange_domainEmbedH5 α).induction_on u₀ hclosed fun w ↦ ?_
  change valueHkL 2 (kawaharaSemigroupH2 α hα t ht (valueHkL 5 w.1)) =
    S.realOperator t (valueHkL 5 w.1)
  rw [kawaharaSemigroupH2_of_domain hα ht w.2, classicalOrbitH2_apply, ← iteratedDerivLpL_zero 2,
    iteratedDerivLpL_hk5ToHk2L 0 (Nat.zero_le 2), iteratedDerivLpL_zero]
  exact valueHkL_classicalOrbit hα w.2 t

/-- Agreement of `kawaharaSemigroupH2Alpha` with `kawaharaSemigroupHkAlpha` on `H²_α(I)`. -/
theorem kawaharaSemigroupH2Alpha_of_hkAlpha {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t)
    (u : HkAlphaSpace α 2) :
    kawaharaSemigroupH2Alpha α hα t ht (valueHkL 2 (u : HkSpace 2)) =
      kawaharaSemigroupHkAlpha α hα 2 (by decide) t u := by
  apply Subtype.ext
  apply valueHkL_injective 2
  rw [kawaharaSemigroupH2Alpha_coe, valueHkL_kawaharaSemigroupH2 hα ht,
    valueHkL_kawaharaSemigroupHkAlpha hα (by decide) t u]

/-- Left semigroup composition: `S_{H²_α}(s + t) u₀ = S_{H²_α}(s) (S_{H²_α}(t) u₀)` for `s ≥ 0`
and `t > 0`. -/
theorem kawaharaSemigroupH2Alpha_add_left {α : ℝ} (hα : |α| < 1) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) (u₀ : L2Space) :
    kawaharaSemigroupH2Alpha α hα (s + t) (by linarith) u₀ =
      kawaharaSemigroupHkAlpha α hα 2 (by decide) s (kawaharaSemigroupH2Alpha α hα t ht u₀) := by
  apply Subtype.ext
  apply valueHkL_injective 2
  rw [kawaharaSemigroupH2Alpha_coe, valueHkL_kawaharaSemigroupH2 hα (by linarith),
    valueHkL_kawaharaSemigroupHkAlpha hα (by decide) s, kawaharaSemigroupH2Alpha_coe,
    valueHkL_kawaharaSemigroupH2 hα ht,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_add_apply s t hs ht.le]

/-- Right semigroup composition: `S_{H²_α}(t + s) u₀ = S_{H²_α}(t) (S(s) u₀)` for `t > 0` and
`s ≥ 0`. -/
theorem kawaharaSemigroupH2Alpha_add_right {α : ℝ} (hα : |α| < 1) {t s : ℝ} (ht : 0 < t)
    (hs : 0 ≤ s) (u₀ : L2Space) :
    kawaharaSemigroupH2Alpha α hα (t + s) (by linarith) u₀ =
      kawaharaSemigroupH2Alpha α hα t ht
        ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator s u₀) := by
  apply Subtype.ext
  apply valueHkL_injective 2
  rw [kawaharaSemigroupH2Alpha_coe, valueHkL_kawaharaSemigroupH2 hα (by linarith),
    kawaharaSemigroupH2Alpha_coe, valueHkL_kawaharaSemigroupH2 hα ht,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_add_apply t s ht.le hs]

/-- Explicit `L²(I) → H²(I)` smoothing bound of Proposition 2.4. -/
theorem norm_kawaharaSemigroupH2_le {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t) (u₀ : L2Space) :
    ‖kawaharaSemigroupH2 α hα t ht u₀‖ ≤
      kawaharaH2SmoothingConst α hα * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1) * ‖u₀‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_domainEmbedH5 α) _
    (norm_rawSemigroupH2ₗ_le hα ht) u₀

/-- Proposition 2.4 (`prop6`): there exists `C > 0` such that for every `t > 0` and `u₀ ∈ L²(I)`,
`‖S(t) u₀‖_{H²(I)} ≤ C √((1 / (1 - α²)) (1 / t) + 1) ‖u₀‖_{L²(I)}`. -/
theorem proposition_2_4_h2_smoothing {α : ℝ} (hα : |α| < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t) (u₀ : L2Space),
      ‖kawaharaSemigroupH2 α hα t ht u₀‖ ≤
        C * Real.sqrt ((1 / (1 - α ^ 2)) * (1 / t) + 1) * ‖u₀‖ :=
  ⟨kawaharaH2SmoothingConst α hα, kawaharaH2SmoothingConst_pos hα,
    fun _ ht u₀ ↦ norm_kawaharaSemigroupH2_le hα ht u₀⟩

/-- Canonical prefactor for the combined exponential-smoothing Duhamel bound. -/
def kawaharaDuhamelSmoothingConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  kawaharaHkAlphaDecayConst α hα 2 (by decide) * kawaharaH2SmoothingConst α hα

/-- Positivity of `kawaharaDuhamelSmoothingConst`. -/
theorem kawaharaDuhamelSmoothingConst_pos {α : ℝ} (hα : |α| < 1) :
    0 < kawaharaDuhamelSmoothingConst α hα :=
  mul_pos (kawaharaHkAlphaDecayConst_pos hα 2 (by decide)) (kawaharaH2SmoothingConst_pos hα)

/-- Combined exponential-smoothing bound for `S_{H²}(t)` (`t > 0`), obtained by splitting
`S(t) = S(t / 2) S(t / 2)` and combining Theorem 1.1 (`k = 2`) with Proposition 2.4. -/
theorem norm_kawaharaSemigroupH2_le_exp_kernel {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t)
    (u₀ : L2Space) :
    ‖kawaharaSemigroupH2 α hα t ht u₀‖ ≤
      kawaharaDuhamelSmoothingConst α hα *
        (Real.exp (-(kawaharaDecayRate α hα / 2) * t) *
          Real.sqrt ((1 / (1 - α ^ 2)) * (2 / t) + 1)) * ‖u₀‖ := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hsplit : kawaharaSemigroupH2Alpha α hα t ht u₀ =
      kawaharaSemigroupHkAlpha α hα 2 (by decide) (t / 2)
        (kawaharaSemigroupH2Alpha α hα (t / 2) hhalf u₀) := by
    have h := kawaharaSemigroupH2Alpha_add_left hα hhalf.le hhalf u₀
    have hadd : t / 2 + t / 2 = t := add_halves t
    simpa [hadd] using h
  have h1 := norm_kawaharaSemigroupHkAlpha_le hα (k := 2) (by decide) hhalf.le
    (kawaharaSemigroupH2Alpha α hα (t / 2) hhalf u₀)
  have h2 := norm_kawaharaSemigroupH2_le hα hhalf u₀
  have hCE : 0 ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) *
      Real.exp (-kawaharaDecayRate α hα * (t / 2)) :=
    mul_nonneg (kawaharaHkAlphaDecayConst_pos hα 2 (by decide)).le (Real.exp_pos _).le
  have hinv : 1 / (t / 2) = 2 / t := by field_simp [ht.ne']
  have hexp : -kawaharaDecayRate α hα * (t / 2) = -(kawaharaDecayRate α hα / 2) * t := by ring
  calc ‖kawaharaSemigroupH2 α hα t ht u₀‖
      = ‖kawaharaSemigroupH2Alpha α hα t ht u₀‖ := rfl
    _ = ‖kawaharaSemigroupHkAlpha α hα 2 (by decide) (t / 2)
          (kawaharaSemigroupH2Alpha α hα (t / 2) hhalf u₀)‖ := by rw [hsplit]
    _ ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) *
          Real.exp (-kawaharaDecayRate α hα * (t / 2)) *
          ‖kawaharaSemigroupH2 α hα (t / 2) hhalf u₀‖ := h1
    _ ≤ kawaharaHkAlphaDecayConst α hα 2 (by decide) *
          Real.exp (-kawaharaDecayRate α hα * (t / 2)) *
          (kawaharaH2SmoothingConst α hα *
            Real.sqrt ((1 / (1 - α ^ 2)) * (1 / (t / 2)) + 1) * ‖u₀‖) :=
        mul_le_mul_of_nonneg_left h2 hCE
    _ = kawaharaDuhamelSmoothingConst α hα *
          (Real.exp (-(kawaharaDecayRate α hα / 2) * t) *
            Real.sqrt ((1 / (1 - α ^ 2)) * (2 / t) + 1)) * ‖u₀‖ := by
        rw [hinv, hexp, kawaharaDuhamelSmoothingConst]; ring

/-! ### 3. Joint continuity of `(t, u₀) ↦ S_{H²}(t) u₀` on `(0, ∞) × L²(I)` -/

/-- Totalized wrapper for `kawaharaSemigroupH2Alpha` on `ℝ × L²(I)`, returning `0` for `t ≤ 0`. -/
def kawaharaSemigroupH2AlphaFun (α : ℝ) (hα : |α| < 1) (t : ℝ) (u₀ : L2Space) :
    HkAlphaSpace α 2 :=
  if ht : 0 < t then kawaharaSemigroupH2Alpha α hα t ht u₀ else 0

/-- Evaluation of `kawaharaSemigroupH2AlphaFun` at positive times `t > 0`. -/
@[simp]
theorem kawaharaSemigroupH2AlphaFun_of_pos {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t)
    (u₀ : L2Space) :
    kawaharaSemigroupH2AlphaFun α hα t u₀ = kawaharaSemigroupH2Alpha α hα t ht u₀ := by
  simp [kawaharaSemigroupH2AlphaFun, ht]

/-- Totalized wrapper for `kawaharaSemigroupH2` on `ℝ × L²(I)`, returning `0` for `t ≤ 0`. -/
def kawaharaSemigroupH2Fun (α : ℝ) (hα : |α| < 1) (t : ℝ) (u₀ : L2Space) : HkSpace 2 :=
  (kawaharaSemigroupH2AlphaFun α hα t u₀ : HkSpace 2)

/-- Evaluation of `kawaharaSemigroupH2Fun` at positive times `t > 0`. -/
@[simp]
theorem kawaharaSemigroupH2Fun_of_pos {α : ℝ} (hα : |α| < 1) {t : ℝ} (ht : 0 < t) (u₀ : L2Space) :
    kawaharaSemigroupH2Fun α hα t u₀ = kawaharaSemigroupH2 α hα t ht u₀ := by
  rw [kawaharaSemigroupH2Fun, kawaharaSemigroupH2AlphaFun_of_pos hα ht,
    kawaharaSemigroupH2Alpha_coe]

private lemma continuousOn_semigroup_pair {α : ℝ} (hα : |α| < 1) :
    ContinuousOn (fun p : ℝ × L2Space ↦
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator p.1 p.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  rw [Metric.continuousOn_iff]
  intro p₀ _hp₀ ε hε
  have hcont_t : ContinuousAt (fun t : ℝ ↦ S.realOperator t p₀.2) p₀.1 :=
    (S.continuous_realOperator_apply p₀.2).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun p hp_mem hp ↦ ?_⟩
  have hp1 : dist p.1 p₀.1 < δ₁ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hp2 : dist p.2 p₀.2 < ε / 2 := (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hp2 ⊢
  have hdiff : S.realOperator p.1 p.2 - S.realOperator p₀.1 p₀.2 =
      S.realOperator p.1 (p.2 - p₀.2) + (S.realOperator p.1 p₀.2 - S.realOperator p₀.1 p₀.2) := by
    rw [map_sub]; abel
  have hcontr : ‖S.realOperator p.1 (p.2 - p₀.2)‖ ≤ ‖p.2 - p₀.2‖ :=
    proposition_2_2_contraction hα hp_mem.1 (p.2 - p₀.2)
  have h1 : ‖S.realOperator p.1 p₀.2 - S.realOperator p₀.1 p₀.2‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁ hp1
  calc ‖S.realOperator p.1 p.2 - S.realOperator p₀.1 p₀.2‖
      = ‖S.realOperator p.1 (p.2 - p₀.2) +
          (S.realOperator p.1 p₀.2 - S.realOperator p₀.1 p₀.2)‖ := by rw [hdiff]
    _ ≤ ‖S.realOperator p.1 (p.2 - p₀.2)‖ +
          ‖S.realOperator p.1 p₀.2 - S.realOperator p₀.1 p₀.2‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hcontr.trans_lt hp2) h1
    _ = ε := add_halves ε

/-- Joint continuity of `(t, u₀) ↦ kawaharaSemigroupH2AlphaFun α hα t u₀` on
`(0, ∞) × L²(I)`. -/
theorem continuousOn_kawaharaSemigroupH2AlphaFun {α : ℝ} (hα : |α| < 1) :
    ContinuousOn (fun p : ℝ × L2Space ↦ kawaharaSemigroupH2AlphaFun α hα p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p₀ hp₀
  have ht₀ : 0 < p₀.1 := hp₀.1
  let δ : ℝ := p₀.1 / 2
  have hδ : 0 < δ := half_pos ht₀
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let F : ℝ × L2Space → HkAlphaSpace α 2 :=
    fun p ↦ kawaharaSemigroupH2Alpha α hα δ hδ (S.realOperator (p.1 - δ) p.2)
  have hopen : IsOpen (Set.Ioi δ ×ˢ (Set.univ : Set L2Space)) := isOpen_Ioi.prod isOpen_univ
  have hmem : p₀ ∈ Set.Ioi δ ×ˢ (Set.univ : Set L2Space) :=
    ⟨show δ < p₀.1 by dsimp [δ]; linarith, trivial⟩
  have hF_contOn : ContinuousOn F (Set.Ioi δ ×ˢ (Set.univ : Set L2Space)) :=
    (kawaharaSemigroupH2Alpha α hα δ hδ).continuous.comp_continuousOn <|
      (continuousOn_semigroup_pair hα).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨sub_nonneg.mpr hp.1.le, trivial⟩
  have hF_at : ContinuousAt F p₀ := hF_contOn.continuousAt (hopen.mem_nhds hmem)
  have heq : ∀ p ∈ Set.Ioi δ ×ˢ (Set.univ : Set L2Space),
      kawaharaSemigroupH2AlphaFun α hα p.1 p.2 = F p := fun p hp ↦ by
    have hp_pos : 0 < p.1 := hδ.trans hp.1
    rw [kawaharaSemigroupH2AlphaFun_of_pos hα hp_pos]
    have hadd := kawaharaSemigroupH2Alpha_add_right hα hδ (sub_nonneg.mpr hp.1.le) p.2
    have hsum : δ + (p.1 - δ) = p.1 := add_sub_cancel δ p.1
    simpa [F, hsum] using hadd
  refine (hF_at.continuousWithinAt).congr_of_eventuallyEq ?_ (heq p₀ hmem)
  exact nhdsWithin_le_nhds (Filter.eventually_of_mem (hopen.mem_nhds hmem) heq)

/-- Joint continuity of `(t, u₀) ↦ kawaharaSemigroupH2Fun α hα t u₀` on `(0, ∞) × L²(I)`. -/
theorem continuousOn_kawaharaSemigroupH2Fun {α : ℝ} (hα : |α| < 1) :
    ContinuousOn (fun p : ℝ × L2Space ↦ kawaharaSemigroupH2Fun α hα p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) :=
  (hkAlphaSubmodule α 2).subtypeL.continuous.comp_continuousOn
    (continuousOn_kawaharaSemigroupH2AlphaFun hα)

end Papers.arxiv_2205_12200
