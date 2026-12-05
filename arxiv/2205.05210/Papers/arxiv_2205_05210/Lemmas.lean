module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2205_05210.OperatorDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 2 Lemmas: Beta Weights, Carleson Moment Decay, and Schur Domination

Formalization of Section 2 (Lemmas 2.1, 2.2, and 2.3) of Jianjun Jin, Shuan Tang, and Xiaogao
Feng, *Hilbert-type operators acting between weighted Fock spaces* (`arXiv:2205.05210v1`,
*Complex Anal. Oper. Theory* **16**, 103 (2022)), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».realBeta` and Beta integral/Gamma identities
* `Papers.«arxiv-2205.05210».schurWeightOne`, `Papers.«arxiv-2205.05210».schurWeightTwo`,
  `Papers.«arxiv-2205.05210».summable_schurWeightOne`,
  `Papers.«arxiv-2205.05210».summable_schurWeightTwo`,
  `Papers.«arxiv-2205.05210».schurWeightOne_le_of_one_le`,
  `Papers.«arxiv-2205.05210».schurWeightOne_le`,
  `Papers.«arxiv-2205.05210».schurWeightTwo_le_of_one_le`,
  `Papers.«arxiv-2205.05210».schurWeightTwo_le`,
  `Papers.«arxiv-2205.05210».not_schurWeightOne_le_realBeta_tenth` (Lemma 2.1)
* `Papers.«arxiv-2205.05210».carlesonMoment_eq_mul_integral_tail`,
  `Papers.«arxiv-2205.05210».exists_carlesonMoment_le`,
  `Papers.«arxiv-2205.05210».carlesonMoment_isLittleO` (Lemma 2.2)
* `Papers.«arxiv-2205.05210».mkWeightedFockMatrixCLM_of_le_checkHilbertKernel`,
  `Papers.«arxiv-2205.05210».isBoundedWeightedFockMatrixOp_of_le_checkHilbertKernel`,
  `Papers.«arxiv-2205.05210».tsum_tail_fockMatrixOpCoeff_le_of_tail_le_checkHilbertKernel`,
  `Papers.«arxiv-2205.05210».isBoundedCheckHilbertOp`, `Papers.«arxiv-2205.05210».checkHilbertCLM`
  (Lemma 2.3)

## Source correspondence

From `main.tex` Section 2 (pp. 4--6): Beta identities (L229--235),
Lemma 2.1 (`\label{lem-0}`, `\label{w-1}`, `\label{w-2}`), Lemma 2.2 (`\label{lem-1}`,
`\label{mun-1}`, `\label{mun-2}`), and Lemma 2.3 (`\label{lem-2}`).

## Formalization notes

Lemma 2.1 (`\label{lem-0}`) drops the `k = 0` term `(2 * θ)^(-(1 + (β - α)/2)) * ...` when
bounding `w^{[1]}_{\alpha,\beta}(n)` and `w^{[2]}_{\alpha,\beta}(k)` by the integral over `(0, ∞)`.
The printed inequality holds for `1 ≤ θ` (`schurWeightOne_le_of_one_le`), fails for `0 < θ < 1`
(counterexample `not_schurWeightOne_le_realBeta_tenth` at `θ = 1 / 10, α = 0, β = 0, n = 0`), and
holds universally for all `0 < θ` with constant `realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹`
(`schurWeightOne_le`, `schurWeightTwo_le`).
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace Asymptotics
open scoped ENNReal NNReal Real

/-! ### 1. Beta Function and Identities -/

/-- The Beta function $B(u, v) = \int_0^\infty \frac{t^{u - 1}}{(1 + t)^{u + v}}\,\mathrm{d}t$. -/
def realBeta (u v : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (u - 1) / (1 + t) ^ (u + v)

theorem realBeta_def (u v : ℝ) :
    realBeta u v = ∫ t in Set.Ioi (0 : ℝ), t ^ (u - 1) / (1 + t) ^ (u + v) := by rfl

private lemma realBeta_eq_probabilityBeta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    realBeta u v = ProbabilityTheory.beta u v := by
  rw [realBeta_def, ← TauCeti.integral_rpow_mul_one_add_rpow hu hv]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [div_eq_mul_inv, Real.rpow_neg (by linarith [mem_Ioi.mp ht])]

theorem realBeta_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < realBeta u v := by
  rw [realBeta_eq_probabilityBeta hu hv]; exact ProbabilityTheory.beta_pos hu hv

theorem realBeta_eq_intervalIntegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    realBeta u v = ∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) := by
  rw [realBeta_eq_probabilityBeta hu hv, TauCeti.integral_rpow_mul_one_sub_rpow hu hv]

theorem realBeta_eq_gamma_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    realBeta u v = Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  rw [realBeta_eq_probabilityBeta hu hv, ProbabilityTheory.beta]

theorem realBeta_symm {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : realBeta u v = realBeta v u := by
  rw [realBeta_eq_probabilityBeta hu hv, realBeta_eq_probabilityBeta hv hu,
    ProbabilityTheory.beta_comm]

theorem realBeta_half_half : realBeta (1 / 2) (1 / 2) = π := by
  rw [realBeta_eq_gamma_div (by norm_num) (by norm_num), Real.Gamma_one_half_eq]
  norm_num [Real.Gamma_one, Real.mul_self_sqrt Real.pi_pos.le]

/-! ### 2. Lemma 2.1: Schur Weights and Integral Bounds -/

/-- Schur row weight $w^{[1]}_{\alpha, \beta}(n)$ in Lemma 2.1. -/
def schurWeightOne (θ α β : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
    (((n : ℝ) + θ) ^ ((1 - β) / 2) / ((k : ℝ) + θ) ^ ((1 + α) / 2))

theorem schurWeightOne_def (θ α β : ℝ) (n : ℕ) :
    schurWeightOne θ α β n = ∑' k : ℕ, (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
      (((n : ℝ) + θ) ^ ((1 - β) / 2) / ((k : ℝ) + θ) ^ ((1 + α) / 2)) := by rfl

/-- Schur column weight $w^{[2]}_{\alpha, \beta}(k)$ in Lemma 2.1. -/
def schurWeightTwo (θ α β : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
    (((k : ℝ) + θ) ^ ((1 + α) / 2) / ((n : ℝ) + θ) ^ ((1 - β) / 2))

theorem schurWeightTwo_def (θ α β : ℝ) (k : ℕ) :
    schurWeightTwo θ α β k = ∑' n : ℕ, (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
      (((k : ℝ) + θ) ^ ((1 + α) / 2) / ((n : ℝ) + θ) ^ ((1 - β) / 2)) := by rfl

theorem schurWeightTwo_eq_schurWeightOne (θ α β : ℝ) (k : ℕ) :
    schurWeightTwo θ α β k = schurWeightOne θ (-β) (-α) k := by
  rw [schurWeightTwo_def, schurWeightOne_def]
  refine tsum_congr fun n ↦ ?_
  rw [show 1 + (-α - -β) / 2 = 1 + (β - α) / 2 by ring,
    show (1 - -α) / 2 = (1 + α) / 2 by ring,
    show (1 + -β) / 2 = (1 - β) / 2 by ring, add_comm (n : ℝ) (k : ℝ)]

private def schurIntegrand (θ α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((x + (n : ℝ) + θ) ^ (1 + (β - α) / 2))⁻¹ *
    (((n : ℝ) + θ) ^ ((1 - β) / 2) / x ^ ((1 + α) / 2))

private lemma schurIntegrand_eq_scaled {θ α β : ℝ} (hθ : 0 < θ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    schurIntegrand θ α β n x = ((n : ℝ) + θ) ^ (-β) * (((n : ℝ) + θ)⁻¹ *
      ((x * ((n : ℝ) + θ)⁻¹) ^ ((1 - α) / 2 - 1) *
        (1 + x * ((n : ℝ) + θ)⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2)))) := by
  set c : ℝ := (n : ℝ) + θ
  have hc : 0 < c := by positivity
  have h1xc : 0 < 1 + x * c⁻¹ := by positivity
  have hsum : x + (n : ℝ) + θ = c * (1 + x * c⁻¹) := by dsimp [c]; field_simp [hc.ne']; ring
  have hc_pow : c ^ (-β) * c⁻¹ * c ^ ((1 + α) / 2) =
      c ^ (-(1 + (β - α) / 2)) * c ^ ((1 - β) / 2) := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1; ring
  have hxc : (x * c⁻¹) ^ ((1 - α) / 2 - 1) = x ^ (-(1 + α) / 2) * c ^ ((1 + α) / 2) := by
    rw [show (1 - α) / 2 - 1 = -(1 + α) / 2 by ring,
      Real.mul_rpow hx.le (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
      show -(-(1 + α) / 2) = (1 + α) / 2 by ring]
  have hden : ((x + (n : ℝ) + θ) ^ (1 + (β - α) / 2))⁻¹ =
      c ^ (-(1 + (β - α) / 2)) * (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2)) := by
    rw [hsum, Real.mul_rpow hc.le h1xc.le, mul_inv, ← Real.rpow_neg hc.le,
      ← Real.rpow_neg h1xc.le, show -(1 + (β - α) / 2) = -((1 - α) / 2 + (1 + β) / 2) by ring]
  have hxdiv : ((n : ℝ) + θ) ^ ((1 - β) / 2) / x ^ ((1 + α) / 2) =
      c ^ ((1 - β) / 2) * x ^ (-(1 + α) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, show -((1 + α) / 2) = -(1 + α) / 2 by ring]
  dsimp only [schurIntegrand]
  rw [hden, hxc, hxdiv]
  change (c ^ (-(1 + (β - α) / 2)) * (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))) *
      (c ^ ((1 - β) / 2) * x ^ (-(1 + α) / 2)) =
    c ^ (-β) * (c⁻¹ * (x ^ (-(1 + α) / 2) * c ^ ((1 + α) / 2) *
      (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))))
  calc (c ^ (-(1 + (β - α) / 2)) * (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))) *
        (c ^ ((1 - β) / 2) * x ^ (-(1 + α) / 2))
      = (c ^ (-(1 + (β - α) / 2)) * c ^ ((1 - β) / 2)) *
          (x ^ (-(1 + α) / 2) * (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))) := by ring
    _ = (c ^ (-β) * c⁻¹ * c ^ ((1 + α) / 2)) *
          (x ^ (-(1 + α) / 2) * (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))) := by rw [hc_pow]
    _ = c ^ (-β) * (c⁻¹ * (x ^ (-(1 + α) / 2) * c ^ ((1 + α) / 2) *
          (1 + x * c⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2)))) := by ring

private lemma integrableOn_schurIntegrand {θ α β : ℝ} (hθ : 0 < θ)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (n : ℕ) :
    IntegrableOn (schurIntegrand θ α β n) (Set.Ioi 0) := by
  have hu : 0 < (1 - α) / 2 := by linarith
  have hv : 0 < (1 + β) / 2 := by linarith
  have hc : 0 < (n : ℝ) + θ := by positivity
  have hbase : IntegrableOn
      (fun u : ℝ ↦ u ^ ((1 - α) / 2 - 1) * (1 + u) ^ (-((1 - α) / 2 + (1 + β) / 2)))
      (Set.Ioi 0) := TauCeti.integrableOn_rpow_mul_one_add_rpow hu hv
  have hcomp : IntegrableOn
      (fun x : ℝ ↦ ((x * ((n : ℝ) + θ)⁻¹) ^ ((1 - α) / 2 - 1) *
        (1 + x * ((n : ℝ) + θ)⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2)))) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_right_iff
      (fun u : ℝ ↦ u ^ ((1 - α) / 2 - 1) * (1 + u) ^ (-((1 - α) / 2 + (1 + β) / 2)))
      0 (inv_pos.mpr hc)).mpr (by simpa only [zero_mul] using hbase)
  have hscaled : IntegrableOn
      (fun x : ℝ ↦ ((n : ℝ) + θ) ^ (-β) * (((n : ℝ) + θ)⁻¹ *
        ((x * ((n : ℝ) + θ)⁻¹) ^ ((1 - α) / 2 - 1) *
          (1 + x * ((n : ℝ) + θ)⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))))) (Set.Ioi 0) :=
    (hcomp.const_mul _).const_mul _
  refine hscaled.congr_fun (fun x hx ↦ (schurIntegrand_eq_scaled hθ n hx).symm) measurableSet_Ioi

theorem integral_schurIntegrand {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), ((x + (n : ℝ) + θ) ^ (1 + (β - α) / 2))⁻¹ *
        (((n : ℝ) + θ) ^ ((1 - β) / 2) / x ^ ((1 + α) / 2)) =
      realBeta ((1 + β) / 2) ((1 - α) / 2) * ((n : ℝ) + θ) ^ (-β) := by
  have hu : 0 < (1 - α) / 2 := by linarith
  have hv : 0 < (1 + β) / 2 := by linarith
  have hc : 0 < (n : ℝ) + θ := by positivity
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), schurIntegrand θ α β n x =
      ((n : ℝ) + θ) ^ (-β) * (((n : ℝ) + θ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
        ((x * ((n : ℝ) + θ)⁻¹) ^ ((1 - α) / 2 - 1) *
          (1 + x * ((n : ℝ) + θ)⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2)))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ schurIntegrand_eq_scaled hθ n hx
  have hsub : ∫ x in Set.Ioi (0 : ℝ),
      ((x * ((n : ℝ) + θ)⁻¹) ^ ((1 - α) / 2 - 1) *
        (1 + x * ((n : ℝ) + θ)⁻¹) ^ (-((1 - α) / 2 + (1 + β) / 2))) =
      ((n : ℝ) + θ) * realBeta ((1 + β) / 2) ((1 - α) / 2) := by
    rw [MeasureTheory.integral_comp_mul_right_Ioi
      (fun u : ℝ ↦ u ^ ((1 - α) / 2 - 1) * (1 + u) ^ (-((1 - α) / 2 + (1 + β) / 2)))
      0 (inv_pos.mpr hc), zero_mul, inv_inv, smul_eq_mul,
      TauCeti.integral_rpow_mul_one_add_rpow hu hv, ← realBeta_eq_probabilityBeta hu hv,
      realBeta_symm hu hv]
  change ∫ x in Set.Ioi (0 : ℝ), schurIntegrand θ α β n x = _
  rw [hcongr, hsub, ← mul_assoc ((n : ℝ) + θ)⁻¹, inv_mul_cancel₀ hc.ne', one_mul, mul_comm]

private lemma schurIntegrand_antitone {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (n : ℕ) :
    AntitoneOn (schurIntegrand θ α β n) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hy0 : 0 < y := mem_Ioi.mp hy
  have he1 : 0 ≤ 1 + (β - α) / 2 := by linarith
  have he2 : 0 ≤ (1 + α) / 2 := by linarith
  have hnum : 0 ≤ ((n : ℝ) + θ) ^ ((1 - β) / 2) := by positivity
  dsimp only [schurIntegrand]
  gcongr

private lemma schurWeightOne_term_eq_schurIntegrand (θ α β : ℝ) (n k : ℕ) :
    (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
        (((n : ℝ) + θ) ^ ((1 - β) / 2) / ((k : ℝ) + θ) ^ ((1 + α) / 2)) =
      schurIntegrand θ α β n ((k : ℝ) + θ) := by
  dsimp only [schurIntegrand]
  rw [show ((k : ℝ) + θ) + (n : ℝ) + θ = (k : ℝ) + (n : ℝ) + 2 * θ by ring]

theorem summable_schurWeightOne {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (n : ℕ) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
      (((n : ℝ) + θ) ^ ((1 - β) / 2) / ((k : ℝ) + θ) ^ ((1 + α) / 2))) := by
  have hp : 1 < (3 + β) / 2 := by linarith
  have hsum : Summable (fun k : ℕ ↦ ((n : ℝ) + θ) ^ ((1 - β) / 2) *
      (((k + 1 : ℕ) : ℝ) ^ ((3 + β) / 2))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective).mul_left _
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hkt : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + θ := by positivity
  have h1 : ((((k + 1 : ℕ) : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ ≤
      (((k + 1 : ℕ) : ℝ) + θ) ^ (-(1 + (β - α) / 2)) := by
    rw [← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hkt (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith)
  have h2 : (((k + 1 : ℕ) : ℝ) + θ) ^ (-(1 + (β - α) / 2)) *
      (((n : ℝ) + θ) ^ ((1 - β) / 2) / (((k + 1 : ℕ) : ℝ) + θ) ^ ((1 + α) / 2)) =
      ((n : ℝ) + θ) ^ ((1 - β) / 2) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-((3 + β) / 2)) := by
    rw [div_eq_mul_inv (((n : ℝ) + θ) ^ _), ← Real.rpow_neg hkt.le, ← mul_assoc,
      mul_comm _ (((n : ℝ) + θ) ^ _), mul_assoc, ← Real.rpow_add hkt]
    congr 2; ring
  have h3 : (((k + 1 : ℕ) : ℝ) + θ) ^ (-((3 + β) / 2)) ≤
      (((k + 1 : ℕ) : ℝ) ^ ((3 + β) / 2))⁻¹ := by
    rw [← Real.rpow_neg hk1.le]
    exact Real.rpow_le_rpow_of_nonpos hk1 (by linarith) (by linarith)
  calc ((((k + 1 : ℕ) : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
        (((n : ℝ) + θ) ^ ((1 - β) / 2) / (((k + 1 : ℕ) : ℝ) + θ) ^ ((1 + α) / 2))
      ≤ (((k + 1 : ℕ) : ℝ) + θ) ^ (-(1 + (β - α) / 2)) *
          (((n : ℝ) + θ) ^ ((1 - β) / 2) / (((k + 1 : ℕ) : ℝ) + θ) ^ ((1 + α) / 2)) := by
        gcongr
    _ = ((n : ℝ) + θ) ^ ((1 - β) / 2) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-((3 + β) / 2)) := h2
    _ ≤ ((n : ℝ) + θ) ^ ((1 - β) / 2) * (((k + 1 : ℕ) : ℝ) ^ ((3 + β) / 2))⁻¹ := by gcongr

theorem summable_schurWeightTwo {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (k : ℕ) :
    Summable (fun n : ℕ ↦ (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
      (((k : ℝ) + θ) ^ ((1 + α) / 2) / ((n : ℝ) + θ) ^ ((1 - β) / 2))) := by
  simpa only [show 1 + (-α - -β) / 2 = 1 + (β - α) / 2 by ring,
    show (1 - -α) / 2 = (1 + α) / 2 by ring, show (1 + -β) / 2 = (1 - β) / 2 by ring,
    add_comm ((_ : ℕ) : ℝ) (k : ℝ)] using
    summable_schurWeightOne hθ (by linarith : -β < 1) (by linarith : -1 < -α) k

private lemma tsum_succ_schurIntegrand_le {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (n : ℕ) :
    (∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ)) ≤
      ∫ x in Set.Ioi θ, schurIntegrand θ α β n x := by
  let g : ℝ → ℝ := fun x ↦ schurIntegrand θ α β n (x + θ)
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    schurIntegrand_antitone hθ hα₁ hα₂ hβ₁ n (mem_Ioi.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ioi.mpr (by linarith [mem_Ici.mp hy])) (by linarith)
  have hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦ by
    dsimp only [g, schurIntegrand]; have : 0 < t := mem_Ioi.mp ht; positivity
  have hmp : MeasurePreserving (fun x : ℝ ↦ x + θ) volume volume :=
    measurePreserving_add_right volume θ
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ x + θ) :=
    (Homeomorph.addRight θ).measurableEmbedding
  have hpre : (fun x : ℝ ↦ x + θ) ⁻¹' Set.Ioi θ = Set.Ioi 0 := by ext x; simp
  have hint_Ioiθ : IntegrableOn (schurIntegrand θ α β n) (Set.Ioi θ) :=
    (integrableOn_schurIntegrand hθ hα₂ hβ₁ n).mono_set (Set.Ioi_subset_Ioi hθ.le)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage hemb).mpr hint_Ioiθ
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x in Set.Ioi θ, schurIntegrand θ α β n x := by
    rw [← hpre]; exact hmp.setIntegral_preimage_emb hemb (schurIntegrand θ α β n) (Set.Ioi θ)
  simpa only [g, ← hint_eq] using hg_anti.tsum_add_one_le_integral hg_int hg_nn

/-- Lemma 2.1 (`\label{lem-0}`), row bound when `1 ≤ θ`: the printed bound holds exactly. -/
theorem schurWeightOne_le_of_one_le {θ α β : ℝ} (hθ : 1 ≤ θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (n : ℕ) :
    schurWeightOne θ α β n ≤ realBeta ((1 + β) / 2) ((1 - α) / 2) * ((n : ℝ) + θ) ^ (-β) := by
  have hθ0 : 0 < θ := by linarith
  have hsum := summable_schurWeightOne hθ0 hα₂ hβ₁ n
  have hsplit : schurWeightOne θ α β n = schurIntegrand θ α β n θ +
      ∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ) := by
    rw [schurWeightOne_def, hsum.tsum_eq_zero_add]
    simp_rw [schurWeightOne_term_eq_schurIntegrand]
    rw [Nat.cast_zero, zero_add]
  have hint_Ioc : IntegrableOn (schurIntegrand θ α β n) (Set.Ioc 0 θ) :=
    (integrableOn_schurIntegrand hθ0 hα₂ hβ₁ n).mono_set (fun x hx ↦ hx.1)
  have hint_sub : IntegrableOn (schurIntegrand θ α β n) (Set.Ioc (θ - 1) θ) :=
    hint_Ioc.mono_set (Set.Ioc_subset_Ioc (by linarith) le_rfl)
  have hk0 : schurIntegrand θ α β n θ ≤ ∫ x in Set.Ioc 0 θ, schurIntegrand θ α β n x := by
    have hconst : schurIntegrand θ α β n θ =
        ∫ _ in Set.Ioc (θ - 1) θ, schurIntegrand θ α β n θ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
    have hmono1 : (∫ _ in Set.Ioc (θ - 1) θ, schurIntegrand θ α β n θ) ≤
        ∫ x in Set.Ioc (θ - 1) θ, schurIntegrand θ α β n x := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_sub measurableSet_Ioc
        fun x hx ↦ ?_
      exact schurIntegrand_antitone hθ0 hα₁ hα₂ hβ₁ n
        (mem_Ioi.mpr (by linarith [hx.1])) (mem_Ioi.mpr hθ0) hx.2
    have hmono2 : (∫ x in Set.Ioc (θ - 1) θ, schurIntegrand θ α β n x) ≤
        ∫ x in Set.Ioc 0 θ, schurIntegrand θ α β n x := by
      refine setIntegral_mono_set hint_Ioc ?_
        (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc (by linarith) le_rfl hx)
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        have := hx.1; dsimp only [schurIntegrand]; positivity
    linarith
  have hunion : (∫ x in Set.Ioc 0 θ, schurIntegrand θ α β n x) +
      (∫ x in Set.Ioi θ, schurIntegrand θ α β n x) =
      ∫ x in Set.Ioi 0, schurIntegrand θ α β n x := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc
      ((integrableOn_schurIntegrand hθ0 hα₂ hβ₁ n).mono_set (Set.Ioi_subset_Ioi hθ0.le)),
      Set.Ioc_union_Ioi_eq_Ioi hθ0.le]
  calc schurWeightOne θ α β n
      = schurIntegrand θ α β n θ +
          ∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ) := hsplit
    _ ≤ (∫ x in Set.Ioc 0 θ, schurIntegrand θ α β n x) +
          (∫ x in Set.Ioi θ, schurIntegrand θ α β n x) :=
        add_le_add hk0 (tsum_succ_schurIntegrand_le hθ0 hα₁ hα₂ hβ₁ n)
    _ = ∫ x in Set.Ioi 0, schurIntegrand θ α β n x := hunion
    _ = realBeta ((1 + β) / 2) ((1 - α) / 2) * ((n : ℝ) + θ) ^ (-β) :=
        integral_schurIntegrand hθ0 hα₂ hβ₁ n

/-- Lemma 2.1 (`\label{lem-0}`), universal row bound for all `0 < θ`, accounting for `k = 0`. -/
theorem schurWeightOne_le {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (n : ℕ) :
    schurWeightOne θ α β n ≤
      (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹) * ((n : ℝ) + θ) ^ (-β) := by
  have hsum := summable_schurWeightOne hθ hα₂ hβ₁ n
  have hsplit : schurWeightOne θ α β n = schurIntegrand θ α β n θ +
      ∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ) := by
    rw [schurWeightOne_def, hsum.tsum_eq_zero_add]
    simp_rw [schurWeightOne_term_eq_schurIntegrand]
    rw [Nat.cast_zero, zero_add]
  have hc : 0 < (n : ℝ) + θ := by positivity
  have hk0 : schurIntegrand θ α β n θ ≤ θ⁻¹ * ((n : ℝ) + θ) ^ (-β) := by
    have hden : ((θ + (n : ℝ) + θ) ^ (1 + (β - α) / 2))⁻¹ ≤
        ((n : ℝ) + θ) ^ (-(1 + (β - α) / 2)) := by
      rw [← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
    have hsplit_c : ((n : ℝ) + θ) ^ (-(1 + (β - α) / 2)) * ((n : ℝ) + θ) ^ ((1 - β) / 2) =
        ((n : ℝ) + θ) ^ (-β) * ((n : ℝ) + θ) ^ (-((1 - α) / 2)) := by
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 1; ring
    have hct : ((n : ℝ) + θ) ^ (-((1 - α) / 2)) ≤ θ ^ (-((1 - α) / 2)) :=
      Real.rpow_le_rpow_of_nonpos hθ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have htheta : θ ^ (-((1 - α) / 2)) / θ ^ ((1 + α) / 2) = θ⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hθ.le, ← Real.rpow_add hθ,
        show -((1 - α) / 2) + -((1 + α) / 2) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    calc schurIntegrand θ α β n θ
        = ((θ + (n : ℝ) + θ) ^ (1 + (β - α) / 2))⁻¹ *
            (((n : ℝ) + θ) ^ ((1 - β) / 2) / θ ^ ((1 + α) / 2)) := by rfl
      _ ≤ ((n : ℝ) + θ) ^ (-(1 + (β - α) / 2)) *
            (((n : ℝ) + θ) ^ ((1 - β) / 2) / θ ^ ((1 + α) / 2)) := by gcongr
      _ = ((n : ℝ) + θ) ^ (-β) * (((n : ℝ) + θ) ^ (-((1 - α) / 2)) / θ ^ ((1 + α) / 2)) := by
          rw [mul_div_assoc', hsplit_c]; ring
      _ ≤ ((n : ℝ) + θ) ^ (-β) * (θ ^ (-((1 - α) / 2)) / θ ^ ((1 + α) / 2)) := by gcongr
      _ = θ⁻¹ * ((n : ℝ) + θ) ^ (-β) := by rw [htheta, mul_comm]
  have htail : (∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ)) ≤
      realBeta ((1 + β) / 2) ((1 - α) / 2) * ((n : ℝ) + θ) ^ (-β) := by
    calc (∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ))
        ≤ ∫ x in Set.Ioi θ, schurIntegrand θ α β n x :=
          tsum_succ_schurIntegrand_le hθ hα₁ hα₂ hβ₁ n
      _ ≤ ∫ x in Set.Ioi 0, schurIntegrand θ α β n x := by
          refine setIntegral_mono_set (integrableOn_schurIntegrand hθ hα₂ hβ₁ n) ?_
            (Eventually.of_forall fun _ hx ↦ Set.Ioi_subset_Ioi hθ.le hx)
          exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
            have := mem_Ioi.mp hx; dsimp only [schurIntegrand]; positivity
      _ = realBeta ((1 + β) / 2) ((1 - α) / 2) * ((n : ℝ) + θ) ^ (-β) :=
          integral_schurIntegrand hθ hα₂ hβ₁ n
  calc schurWeightOne θ α β n
      = schurIntegrand θ α β n θ +
          ∑' k : ℕ, schurIntegrand θ α β n (((k + 1 : ℕ) : ℝ) + θ) := hsplit
    _ ≤ θ⁻¹ * ((n : ℝ) + θ) ^ (-β) +
          realBeta ((1 + β) / 2) ((1 - α) / 2) * ((n : ℝ) + θ) ^ (-β) := add_le_add hk0 htail
    _ = (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹) * ((n : ℝ) + θ) ^ (-β) := by ring

/-- Lemma 2.1 (`\label{lem-0}`), column bound when `1 ≤ θ`: the printed bound holds exactly. -/
theorem schurWeightTwo_le_of_one_le {θ α β : ℝ} (hθ : 1 ≤ θ) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (hβ₂ : β < 1) (k : ℕ) :
    schurWeightTwo θ α β k ≤ realBeta ((1 + β) / 2) ((1 - α) / 2) * ((k : ℝ) + θ) ^ α := by
  have hu : 0 < (1 - α) / 2 := by linarith
  have hv : 0 < (1 + β) / 2 := by linarith
  rw [schurWeightTwo_eq_schurWeightOne]
  have hle := schurWeightOne_le_of_one_le hθ (by linarith : -1 < -β) (by linarith : -β < 1)
    (by linarith : -1 < -α) k
  rw [show (1 + -α) / 2 = (1 - α) / 2 by ring, show (1 - -β) / 2 = (1 + β) / 2 by ring,
    neg_neg, realBeta_symm hu hv] at hle
  exact hle

/-- Lemma 2.1 (`\label{lem-0}`), universal column bound for all `0 < θ`, accounting for `n = 0`. -/
theorem schurWeightTwo_le {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (hβ₂ : β < 1) (k : ℕ) :
    schurWeightTwo θ α β k ≤
      (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹) * ((k : ℝ) + θ) ^ α := by
  have hu : 0 < (1 - α) / 2 := by linarith
  have hv : 0 < (1 + β) / 2 := by linarith
  rw [schurWeightTwo_eq_schurWeightOne]
  have hle := schurWeightOne_le hθ (by linarith : -1 < -β) (by linarith : -β < 1)
    (by linarith : -1 < -α) k
  rw [show (1 + -α) / 2 = (1 - α) / 2 by ring, show (1 - -β) / 2 = (1 + β) / 2 by ring,
    neg_neg, realBeta_symm hu hv] at hle
  exact hle

/-- Counterexample showing the printed Lemma 2.1 (`\label{lem-0}`) bound without the `θ⁻¹`
correction fails for `0 < θ < 1` (at `θ = 1 / 10, α = 0, β = 0, n = 0`). -/
theorem not_schurWeightOne_le_realBeta_tenth :
    ¬ (schurWeightOne (1 / 10) 0 0 0 ≤
      realBeta ((1 + 0) / 2) ((1 - 0) / 2) * ((0 : ℝ) + 1 / 10) ^ (-(0 : ℝ))) := by
  intro hle
  have hsum := summable_schurWeightOne (θ := 1 / 10) (α := 0) (β := 0) (by norm_num)
    (by norm_num) (by norm_num) 0
  have h0 : (5 : ℝ) ≤ schurWeightOne (1 / 10) 0 0 0 := by
    rw [schurWeightOne_def]
    calc (5 : ℝ) = ((((0 : ℕ) : ℝ) + (0 : ℕ) + 2 * (1 / 10 : ℝ)) ^
            (1 + ((0 : ℝ) - 0) / 2))⁻¹ * ((((0 : ℕ) : ℝ) + 1 / 10) ^ ((1 - (0 : ℝ)) / 2) /
              (((0 : ℕ) : ℝ) + 1 / 10) ^ ((1 + (0 : ℝ)) / 2)) := by norm_num
      _ ≤ _ := hsum.le_tsum 0 fun k _ ↦ by positivity
  have hrhs : realBeta ((1 + 0) / 2) ((1 - 0) / 2) * ((0 : ℝ) + 1 / 10) ^ (-(0 : ℝ)) = π := by
    rw [zero_add, add_zero, sub_zero, neg_zero, Real.rpow_zero, mul_one, realBeta_half_half]
  linarith [Real.pi_lt_four]

/-- Symmetric counterexample for `schurWeightTwo` at `θ = 1 / 10, α = 0, β = 0, k = 0`. -/
theorem not_schurWeightTwo_le_realBeta_tenth :
    ¬ (schurWeightTwo (1 / 10) 0 0 0 ≤
      realBeta ((1 + 0) / 2) ((1 - 0) / 2) * ((0 : ℝ) + 1 / 10) ^ (0 : ℝ)) := by
  simpa [schurWeightTwo_eq_schurWeightOne] using not_schurWeightOne_le_realBeta_tenth

/-! ### 3. Lemma 2.2: Carleson Measure Moment Decay -/

/-- Integration-by-parts / Tonelli formula for moments of a finite Borel measure on `[0, 1)`:
`μ[n] = n * ∫_{0}^{1} t^{n - 1} μ([t, 1)) dt` for `n ≥ 1`. -/
theorem carlesonMoment_eq_mul_integral_tail (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) :
    carlesonMoment μ n =
      (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * μ.real (unitHalfOpenTail t) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  let F : Set.Ico (0 : ℝ) 1 → ℝ → ℝ≥0∞ := fun x t ↦
    if t ≤ (x : ℝ) then ENNReal.ofReal ((n : ℝ) * t ^ (n - 1)) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst)
  have hlhs : ∫⁻ x, ∫⁻ t in Set.Ico (0 : ℝ) 1, F x t ∂volume ∂μ =
      ENNReal.ofReal (carlesonMoment μ n) := by
    have hinner : ∀ x : Set.Ico (0 : ℝ) 1,
        (∫⁻ t in Set.Ico (0 : ℝ) 1, F x t ∂volume) = ENNReal.ofReal ((x : ℝ) ^ n) := by
      intro x
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) < 1 := x.2.2
      have hset : Set.Iic (x : ℝ) ∩ Set.Ico (0 : ℝ) 1 = Set.Icc (0 : ℝ) (x : ℝ) := by
        ext t; exact ⟨fun ⟨htx, ht⟩ ↦ ⟨ht.1, htx⟩, fun ⟨ht0, htx⟩ ↦ ⟨htx, ⟨ht0, htx.trans_lt hx1⟩⟩⟩
      have hind : (∫⁻ t in Set.Ico (0 : ℝ) 1, F x t ∂volume) =
          ∫⁻ t in Set.Ioc (0 : ℝ) (x : ℝ), ENNReal.ofReal ((n : ℝ) * t ^ (n - 1)) ∂volume := by
        have h1 : (fun t ↦ F x t) = (Set.Iic (x : ℝ)).indicator
            (fun t ↦ ENNReal.ofReal ((n : ℝ) * t ^ (n - 1))) := by
          ext t; dsimp only [F]; simp [Set.indicator_apply]
        rw [h1, setLIntegral_indicator measurableSet_Iic, hset,
          setLIntegral_congr Ioc_ae_eq_Icc.symm]
      have hint_x : IntegrableOn (fun t : ℝ ↦ (n : ℝ) * t ^ (n - 1)) (Set.Ioc 0 (x : ℝ)) :=
        ((continuous_const.mul (continuous_pow (n - 1))).continuousOn).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      rw [hind, ← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by have := ht.1; positivity),
        ← intervalIntegral.integral_of_le hx0, intervalIntegral.integral_const_mul, integral_pow,
        Nat.sub_add_cancel hn, zero_pow (by omega), sub_zero, Nat.cast_sub hn, Nat.cast_one,
        sub_add_cancel, mul_div_cancel₀ _ (by positivity)]
    simp_rw [hinner]
    have hint_mu : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ (x : ℝ) ^ n) μ :=
      Integrable.of_bound (continuous_subtype_val.pow n).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg x.2.1 n)]; exact pow_le_one₀ x.2.1 x.2.2.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_mu
      (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 n), carlesonMoment_def]
  let g : ℝ → ℝ := fun t ↦ (n : ℝ) * t ^ (n - 1) * μ.real (unitHalfOpenTail t)
  have hg_meas : Measurable g := by
    have hanti : Antitone (fun t : ℝ ↦ μ.real (unitHalfOpenTail t)) := fun _ _ hst ↦
      measureReal_mono (unitHalfOpenTail_antitone hst)
    exact (measurable_const.mul (measurable_id.pow_const (n - 1))).mul hanti.measurable
  have hg_int : IntegrableOn g (Set.Ioc 0 1) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable ((n : ℝ) * μ.real Set.univ) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have hnn : 0 ≤ g t := by dsimp only [g]; have := ht.1; positivity
    rw [Real.norm_of_nonneg hnn]
    have hpow : t ^ (n - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hmu : μ.real (unitHalfOpenTail t) ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
    calc (n : ℝ) * t ^ (n - 1) * μ.real (unitHalfOpenTail t)
        ≤ (n : ℝ) * 1 * μ.real Set.univ := by gcongr
      _ = (n : ℝ) * μ.real Set.univ := by ring
  have hrhs : ∫⁻ x, ∫⁻ t in Set.Ico (0 : ℝ) 1, F x t ∂volume ∂μ =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hinner : ∀ t : ℝ, (∫⁻ x : Set.Ico (0 : ℝ) 1, F x t ∂μ) = ENNReal.ofReal (g t) := by
      intro t
      have h1 : (fun x : Set.Ico (0 : ℝ) 1 ↦ F x t) = (unitHalfOpenTail t).indicator
          (fun _ ↦ ENNReal.ofReal ((n : ℝ) * t ^ (n - 1))) := by
        ext x; dsimp only [F]
        split_ifs with h
        · rw [Set.indicator_of_mem (mem_unitHalfOpenTail_iff.mpr h)]
        · rw [Set.indicator_of_notMem (by rwa [mem_unitHalfOpenTail_iff])]
      rw [h1, lintegral_indicator_const (measurableSet_unitHalfOpenTail t),
        ← ofReal_measureReal (measure_ne_top μ _), ← ENNReal.ofReal_mul' measureReal_nonneg]
    simp_rw [hinner]
    rw [setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        dsimp only [g]; have := ht.1; positivity),
      ← intervalIntegral.integral_of_le zero_le_one]
  have hnonneg_lhs : 0 ≤ carlesonMoment μ n := carlesonMoment_nonneg μ n
  have hnonneg_rhs : 0 ≤ ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
      dsimp only [g]; have := ht.1; positivity
  have heq : ENNReal.ofReal (carlesonMoment μ n) = ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) :=
    hlhs.symm.trans hrhs
  have hreal : carlesonMoment μ n = ∫ t in (0 : ℝ)..1, g t := by
    have := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal hnonneg_lhs, ENNReal.toReal_ofReal hnonneg_rhs] at this
  rw [hreal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [g]; ring

private lemma exists_nat_mul_integral_pow_mul_one_sub_le {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    ∃ B > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s ≤ B * ((n : ℝ) + 2 * θ) ^ (-s) := by
  have hshift : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s =
        Real.Gamma (s + 1) * ((n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 + s)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs1 : 0 < s + 1 := by linarith
    have hint_eq : ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s =
        ∫ t in (0 : ℝ)..1, t ^ ((n : ℝ) - 1) * (1 - t) ^ ((s + 1) - 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one, add_sub_cancel_right]
    rw [hint_eq, ← realBeta_eq_intervalIntegral hn0 hs1, realBeta_eq_gamma_div hn0 hs1]
    have hfac : (n : ℝ) * Real.Gamma n = (n.factorial : ℝ) := by
      rw [← Real.Gamma_add_one hn0.ne', Real.Gamma_nat_eq_factorial]
    rw [show (n : ℝ) + (s + 1) = (n : ℝ) + 1 + s by ring]
    calc (n : ℝ) * (Real.Gamma n * Real.Gamma (s + 1) / Real.Gamma ((n : ℝ) + 1 + s))
        = Real.Gamma (s + 1) * (((n : ℝ) * Real.Gamma n) / Real.Gamma ((n : ℝ) + 1 + s)) := by ring
      _ = Real.Gamma (s + 1) * ((n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 + s)) := by rw [hfac]
  have hΓ := Real.isEquivalent_Gamma_natCast_add_one_add s
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖Real.Gamma ((n : ℝ) + 1 + s) - (n : ℝ) ^ s * (n.factorial : ℝ)‖ ≤
        (1 / 2 : ℝ) * ‖(n : ℝ) ^ s * (n.factorial : ℝ)‖ :=
    hΓ.bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [eventually_atTop] at hbd
  obtain ⟨N₀, hN₀⟩ := hbd
  let N := max N₀ 1
  have htail : ∀ n : ℕ, N ≤ n →
      (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s ≤
        2 * Real.Gamma (s + 1) * (1 + 2 * θ) ^ s * ((n : ℝ) + 2 * θ) ^ (-s) := by
    intro n hn
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hprod_pos : 0 < (n : ℝ) ^ s * (n.factorial : ℝ) := by positivity
    have hdiff := hN₀ n ((le_max_left N₀ 1).trans hn)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hprod_pos.le] at hdiff
    have hlow : (1 / 2 : ℝ) * ((n : ℝ) ^ s * (n.factorial : ℝ)) ≤
        Real.Gamma ((n : ℝ) + 1 + s) := by linarith [(abs_le.mp hdiff).1]
    have hdiv : (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 + s) ≤ 2 * (n : ℝ) ^ (-s) := by
      calc (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 + s)
          ≤ (n.factorial : ℝ) / ((1 / 2 : ℝ) * ((n : ℝ) ^ s * (n.factorial : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
        _ = 2 * ((n : ℝ) ^ s)⁻¹ := by field_simp
        _ = 2 * (n : ℝ) ^ (-s) := by rw [Real.rpow_neg hn_pos.le]
    have hpow : (n : ℝ) ^ (-s) ≤ (1 + 2 * θ) ^ s * ((n : ℝ) + 2 * θ) ^ (-s) := by
      have h1 : ((n : ℝ) + 2 * θ) ^ (-s) ≥ ((1 + 2 * θ) * (n : ℝ)) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]) (by linarith)
      rw [Real.mul_rpow (by positivity) hn_pos.le] at h1
      calc (n : ℝ) ^ (-s) = (1 + 2 * θ) ^ s * ((1 + 2 * θ) ^ (-s) * (n : ℝ) ^ (-s)) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
              one_mul]
        _ ≤ (1 + 2 * θ) ^ s * ((n : ℝ) + 2 * θ) ^ (-s) := by gcongr
    rw [hshift n hn1]
    have hΓs : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
    calc Real.Gamma (s + 1) * ((n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 + s))
        ≤ Real.Gamma (s + 1) * (2 * (n : ℝ) ^ (-s)) := by gcongr
      _ ≤ Real.Gamma (s + 1) * (2 * ((1 + 2 * θ) ^ s * ((n : ℝ) + 2 * θ) ^ (-s))) := by gcongr
      _ = 2 * Real.Gamma (s + 1) * (1 + 2 * θ) ^ s * ((n : ℝ) + 2 * θ) ^ (-s) := by ring
  let f : ℕ → ℝ := fun n ↦
    ((n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s) / ((n : ℝ) + 2 * θ) ^ (-s)
  let B₀ := 2 * Real.Gamma (s + 1) * (1 + 2 * θ) ^ s
  let B := max B₀ (Finset.sup' (Finset.range N) ⟨0, Finset.mem_range.mpr (by omega)⟩ f)
  have hB0 : 0 < B₀ := by
    have : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine ⟨B, lt_of_lt_of_le hB0 (le_max_left _ _), fun n hn1 ↦ ?_⟩
  by_cases hnN : N ≤ n
  · exact (htail n hnN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_le hnN)
    have hle_sup : f n ≤ B := (Finset.le_sup' f hn_mem).trans (le_max_right _ _)
    have hpos : 0 < ((n : ℝ) + 2 * θ) ^ (-s) := Real.rpow_pos_of_pos (by positivity) (-s)
    exact (div_le_iff₀ hpos).mp hle_sup

/-- Lemma 2.2 (`\label{mun-1}`): moments of an `s`-Carleson measure decay like `(n + 2θ)^(-s)`. -/
theorem exists_carlesonMoment_le {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (hμ : IsUnitIntervalCarleson s μ) :
    ∃ C > 0, ∀ n : ℕ, carlesonMoment μ n ≤ C * ((n : ℝ) + 2 * θ) ^ (-s) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := (isUnitIntervalCarleson_iff_measureReal μ).mp hμ
  obtain ⟨B, hB_pos, hB⟩ := exists_nat_mul_integral_pow_mul_one_sub_le hs hθ
  let C := max (C₁ * B) (carlesonMoment μ 0 / (2 * θ) ^ (-s))
  refine ⟨C, lt_of_lt_of_le (mul_pos hC₁_pos hB_pos) (le_max_left _ _), fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have hpos : 0 < ((0 : ℕ) + 2 * θ) ^ (-s) := by
      simpa only [Nat.cast_zero, zero_add] using Real.rpow_pos_of_pos (by positivity) (-s)
    rw [Nat.cast_zero, zero_add] at hpos ⊢
    exact (div_le_iff₀ hpos).mp (le_max_right _ _)
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * μ.real (unitHalfOpenTail t))
        volume 0 1 := by
      have hanti : Antitone (fun t : ℝ ↦ μ.real (unitHalfOpenTail t)) := fun _ _ hst ↦
        measureReal_mono (unitHalfOpenTail_antitone hst)
      have hm : Measurable (fun t : ℝ ↦ t ^ (n - 1) * μ.real (unitHalfOpenTail t)) :=
        (measurable_id.pow_const _).mul hanti.measurable
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (Integrable.of_bound hm.aestronglyMeasurable (μ.real Set.univ) ?_)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) measureReal_nonneg)]
      calc t ^ (n - 1) * μ.real (unitHalfOpenTail t)
          ≤ 1 * μ.real Set.univ := by
            refine mul_le_mul (pow_le_one₀ ht.1.le ht.2)
              (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _))
              measureReal_nonneg zero_le_one
        _ = μ.real Set.univ := one_mul _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ C₁ * (t ^ (n - 1) * (1 - t) ^ s)) volume 0 1 :=
      ((continuous_const.mul ((continuous_pow (n - 1)).mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦
          Or.inr hs.le)))).intervalIntegrable 0 1
    have hmono : ∫ t in (0 : ℝ)..1, t ^ (n - 1) * μ.real (unitHalfOpenTail t) ≤
        ∫ t in (0 : ℝ)..1, C₁ * (t ^ (n - 1) * (1 - t) ^ s) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have htail1 : unitHalfOpenTail 1 = ∅ := by
          ext x; simp only [mem_unitHalfOpenTail_iff, Set.mem_empty_iff_false, iff_false, not_le]
          exact x.2.2
        simp [htail1, Real.zero_rpow hs.ne']
      · have hle := hC₁ t ⟨ht.1, ht1⟩
        calc t ^ (n - 1) * μ.real (unitHalfOpenTail t)
            ≤ t ^ (n - 1) * (C₁ * (1 - t) ^ s) :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg ht.1 _)
          _ = C₁ * (t ^ (n - 1) * (1 - t) ^ s) := by ring
    rw [carlesonMoment_eq_mul_integral_tail μ hn1]
    calc (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * μ.real (unitHalfOpenTail t)
        ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1, C₁ * (t ^ (n - 1) * (1 - t) ^ s) :=
          mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)
      _ = C₁ * ((n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ C₁ * (B * ((n : ℝ) + 2 * θ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hB n hn1) hC₁_pos.le
      _ ≤ C * ((n : ℝ) + 2 * θ) ^ (-s) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Lemma 2.2 (`\label{mun-2}`): moments of a vanishing `s`-Carleson measure satisfy
`μ[n] = o((n + 2θ)^(-s))` as `n → ∞`. -/
theorem carlesonMoment_isLittleO {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (hμ : IsVanishingUnitIntervalCarleson s μ) :
    carlesonMoment μ =o[atTop] (fun n : ℕ ↦ ((n : ℝ) + 2 * θ) ^ (-s)) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hlim : Tendsto (fun t : ℝ ↦ μ.real (unitHalfOpenTail t) / (1 - t) ^ s)
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    ((isVanishingUnitIntervalCarleson_iff s μ).mp hμ).2
  obtain ⟨B, hB_pos, hB⟩ := exists_nat_mul_integral_pow_mul_one_sub_le hs hθ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := c / (2 * B)
  have hδ : 0 < δ := by positivity
  have hev := hlim.eventually (gt_mem_nhds hδ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set a : ℝ := max (1 / 2 : ℝ) (1 - r / 2)
  set t₀ : ℝ := (a + 1) / 2
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  have ht₀_gt_half : 1 / 2 < t₀ := by
    dsimp only [t₀, a]; linarith [le_max_left (1 / 2 : ℝ) (1 - r / 2)]
  have ht₀_pos : 0 < t₀ := by linarith
  have ht₀_lt : t₀ < 1 := by dsimp only [t₀]; linarith
  have ht₀_Ico : ∀ t ∈ Set.Ico t₀ 1, μ.real (unitHalfOpenTail t) ≤ δ * (1 - t) ^ s := by
    intro t ht
    have hdist : dist t 1 < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      have : 1 - r / 2 ≤ a := le_max_right _ _
      dsimp only [t₀] at ht; linarith [ht.1]
    have hdiv_lt : μ.real (unitHalfOpenTail t) / (1 - t) ^ s < δ := hr hdist ht.2
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) s)).mp hdiv_lt |>.le
  have hlog_pos : 0 < -Real.log t₀ := neg_pos.mpr (Real.log_neg ht₀_pos ht₀_lt)
  have hexp_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2 * θ) ^ s * t₀ ^ n) atTop (𝓝 0) := by
    have hlo : (fun x : ℝ ↦ x ^ s) =o[atTop] (fun x : ℝ ↦ Real.exp ((-Real.log t₀) * x)) :=
      isLittleO_rpow_exp_pos_mul_atTop s hlog_pos
    have hcomp := hlo.comp_tendsto
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
        Tendsto (fun n : ℕ ↦ (n : ℝ) + 2 * θ) atTop atTop)
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2 * θ) ^ s /
        Real.exp ((-Real.log t₀) * ((n : ℝ) + 2 * θ))) atTop (𝓝 0) := hcomp.tendsto_div_nhds_zero
    have hmul := htend.mul_const (Real.exp ((-Real.log t₀) * (2 * θ)))
    rw [zero_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    have hexp1 : Real.exp ((-Real.log t₀) * ((n : ℝ) + 2 * θ)) =
        (t₀ ^ n)⁻¹ * Real.exp ((-Real.log t₀) * (2 * θ)) := by
      rw [mul_add, Real.exp_add, Real.exp_mul, Real.exp_neg, Real.exp_log ht₀_pos,
        Real.rpow_natCast, inv_pow]
    rw [hexp1, div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.exp_pos _).ne', div_inv_eq_mul]
  have hev_head : ∀ᶠ n : ℕ in atTop,
      μ.real Set.univ * t₀ ^ n ≤ (c / 2) * ((n : ℝ) + 2 * θ) ^ (-s) := by
    by_cases hmu0 : μ.real Set.univ = 0
    · refine Eventually.of_forall fun n ↦ ?_
      rw [hmu0, zero_mul]; positivity
    · have hmu_pos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hmu0)
      filter_upwards
        [hexp_lim.eventually (gt_mem_nhds (by positivity : 0 < c / (2 * μ.real Set.univ)))]
        with n hn
      have hpos : 0 < ((n : ℝ) + 2 * θ) ^ s := Real.rpow_pos_of_pos (by positivity) s
      rw [Real.rpow_neg (by positivity)]
      calc μ.real Set.univ * t₀ ^ n
          = μ.real Set.univ * (((n : ℝ) + 2 * θ) ^ s * t₀ ^ n) * (((n : ℝ) + 2 * θ) ^ s)⁻¹ := by
            field_simp [hpos.ne']
        _ ≤ μ.real Set.univ * (c / (2 * μ.real Set.univ)) * (((n : ℝ) + 2 * θ) ^ s)⁻¹ := by
            gcongr
        _ = (c / 2) * (((n : ℝ) + 2 * θ) ^ s)⁻¹ := by field_simp [hmu_pos.ne']
  filter_upwards [hev_head, eventually_ge_atTop 1] with n hhead hn1
  rw [Real.norm_of_nonneg (carlesonMoment_nonneg μ n),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) (-s)),
    carlesonMoment_eq_mul_integral_tail μ hn1]
  have hint01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * μ.real (unitHalfOpenTail t))
      volume 0 1 := by
    have hanti : Antitone (fun t : ℝ ↦ μ.real (unitHalfOpenTail t)) := fun _ _ hst ↦
      measureReal_mono (unitHalfOpenTail_antitone hst)
    have hm : Measurable (fun t : ℝ ↦ t ^ (n - 1) * μ.real (unitHalfOpenTail t)) :=
      (measurable_id.pow_const _).mul hanti.measurable
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Integrable.of_bound hm.aestronglyMeasurable (μ.real Set.univ) ?_)
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) measureReal_nonneg)]
    calc t ^ (n - 1) * μ.real (unitHalfOpenTail t)
        ≤ 1 * μ.real Set.univ := by
          refine mul_le_mul (pow_le_one₀ ht.1.le ht.2)
            (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _))
            measureReal_nonneg zero_le_one
      _ = μ.real Set.univ := one_mul _
  have hint0t : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * μ.real (unitHalfOpenTail t))
      volume 0 t₀ :=
    hint01.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht₀_pos.le, ht₀_lt.le⟩)))
  have hintt1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * μ.real (unitHalfOpenTail t))
      volume t₀ 1 :=
    hint01.mono_set
      (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht₀_pos.le, ht₀_lt.le⟩)))
  have hpiece1 : (n : ℝ) * ∫ t in (0 : ℝ)..t₀, t ^ (n - 1) * μ.real (unitHalfOpenTail t) ≤
      μ.real Set.univ * t₀ ^ n := by
    have hmono : ∫ t in (0 : ℝ)..t₀, t ^ (n - 1) * μ.real (unitHalfOpenTail t) ≤
        ∫ t in (0 : ℝ)..t₀, μ.real Set.univ * t ^ (n - 1) := by
      refine intervalIntegral.integral_mono_on ht₀_pos.le hint0t
        ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable 0 t₀) fun t ht ↦ ?_
      rw [mul_comm (μ.real Set.univ)]
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)) (pow_nonneg ht.1 _)
    calc (n : ℝ) * ∫ t in (0 : ℝ)..t₀, t ^ (n - 1) * μ.real (unitHalfOpenTail t)
        ≤ (n : ℝ) * ∫ t in (0 : ℝ)..t₀, μ.real Set.univ * t ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)
      _ = μ.real Set.univ * ((n : ℝ) * ∫ t in (0 : ℝ)..t₀, t ^ (n - 1)) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ = μ.real Set.univ * t₀ ^ n := by
          rw [integral_pow, Nat.sub_add_cancel hn1, zero_pow (by omega), sub_zero,
            Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel, mul_div_cancel₀ _ (by positivity)]
  have hint_beta01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) volume 0 1 :=
    ((continuous_pow (n - 1)).mul ((continuous_const.sub continuous_id).rpow_const fun _ ↦
      Or.inr hs.le)).intervalIntegrable 0 1
  have hint_beta0t : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) volume 0 t₀ :=
    hint_beta01.mono_set
      (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht₀_pos.le, ht₀_lt.le⟩)))
  have hint_betat1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) volume t₀ 1 :=
    hint_beta01.mono_set
      (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht₀_pos.le, ht₀_lt.le⟩)))
  have hpiece2 : (n : ℝ) * ∫ t in t₀..1, t ^ (n - 1) * μ.real (unitHalfOpenTail t) ≤
      (c / 2) * ((n : ℝ) + 2 * θ) ^ (-s) := by
    have hmono : ∫ t in t₀..1, t ^ (n - 1) * μ.real (unitHalfOpenTail t) ≤
        ∫ t in t₀..1, δ * (t ^ (n - 1) * (1 - t) ^ s) := by
      refine intervalIntegral.integral_mono_on ht₀_lt.le hintt1 (hint_betat1.const_mul δ)
        fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have htail1 : unitHalfOpenTail 1 = ∅ := by
          ext x; simp only [mem_unitHalfOpenTail_iff, Set.mem_empty_iff_false, iff_false, not_le]
          exact x.2.2
        simp [htail1, Real.zero_rpow hs.ne']
      · calc t ^ (n - 1) * μ.real (unitHalfOpenTail t)
            ≤ t ^ (n - 1) * (δ * (1 - t) ^ s) :=
              mul_le_mul_of_nonneg_left (ht₀_Ico t ⟨ht.1, ht1⟩)
                (pow_nonneg (ht₀_pos.le.trans ht.1) _)
          _ = δ * (t ^ (n - 1) * (1 - t) ^ s) := by ring
    have hsplit_beta : ∫ t in t₀..1, t ^ (n - 1) * (1 - t) ^ s ≤
        ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s := by
      have h0t_nn : 0 ≤ ∫ t in (0 : ℝ)..t₀, t ^ (n - 1) * (1 - t) ^ s :=
        intervalIntegral.integral_nonneg ht₀_pos.le fun t ht ↦
          mul_nonneg (pow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2, ht₀_lt]) s)
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_beta0t hint_betat1]
    calc (n : ℝ) * ∫ t in t₀..1, t ^ (n - 1) * μ.real (unitHalfOpenTail t)
        ≤ (n : ℝ) * ∫ t in t₀..1, δ * (t ^ (n - 1) * (1 - t) ^ s) :=
          mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)
      _ = δ * ((n : ℝ) * ∫ t in t₀..1, t ^ (n - 1) * (1 - t) ^ s) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ δ * ((n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ s) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsplit_beta (Nat.cast_nonneg n)) hδ.le
      _ ≤ δ * (B * ((n : ℝ) + 2 * θ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hB n hn1) hδ.le
      _ = (c / 2) * ((n : ℝ) + 2 * θ) ^ (-s) := by
          dsimp only [δ]; field_simp [hB_pos.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0t hintt1, mul_add]
  linarith [hpiece1, hpiece2, hhead]

/-! ### 4. Lemma 2.3 and Schur Domination on Weighted Fock Spaces -/

theorem checkHilbertKernel_pos {θ : ℝ} (hθ : 0 < θ) (α β : ℝ) (n k : ℕ) :
    0 < checkHilbertKernel θ α β n k := by
  rw [checkHilbertKernel_apply]; positivity

private lemma summable_and_tail_bound_of_le_checkHilbertKernel {K : ℕ → ℕ → ℝ} {θ α β δ : ℝ}
    (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (P : ℕ → Prop) [DecidablePred P]
    (hK : ∀ n, P n → ∀ k, |K n k| ≤ δ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) :
    (∀ n, P n → Summable (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) ∧
    Summable (fun n : ℕ ↦ if P n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
      (n.factorial : ℝ) else 0) ∧
    (∑' n : ℕ, if P n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
      (n.factorial : ℝ) else 0) ≤
      (δ * (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹)) ^ 2 * ‖f‖ ^ 2 := by
  set B := realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹
  have hB_pos : 0 < B := add_pos (realBeta_pos (by linarith) (by linarith)) (inv_pos.mpr hθ)
  let a : ℕ → ℂ := entireTaylorCoeff f
  let u : ℕ → ℕ → ℝ := fun n k ↦
    Real.sqrt (checkHilbertKernel θ α β n k) *
      (((k : ℝ) + θ) ^ ((1 + α) / 4) / ((n : ℝ) + θ) ^ ((1 - β) / 4)) *
      (‖a k‖ * Real.sqrt (k.factorial : ℝ))
  let v : ℕ → ℕ → ℝ := fun n k ↦
    Real.sqrt (checkHilbertKernel θ α β n k) *
      (((n : ℝ) + θ) ^ ((1 - β) / 4) / ((k : ℝ) + θ) ^ ((1 + α) / 4))
  have hu_nn : ∀ n k, 0 ≤ u n k := fun n k ↦ by dsimp only [u]; positivity
  have hv_nn : ∀ n k, 0 ≤ v n k := fun n k ↦ by dsimp only [v]; positivity
  have hu_sq : ∀ n k, (u n k) ^ 2 = checkHilbertKernel θ α β n k *
      (((k : ℝ) + θ) ^ ((1 + α) / 2) / ((n : ℝ) + θ) ^ ((1 - β) / 2)) *
      ‖a k‖ ^ 2 * (k.factorial : ℝ) := fun n k ↦ by
    have hk : 0 < (k : ℝ) + θ := by positivity
    have hn : 0 < (n : ℝ) + θ := by positivity
    have hkr : (((k : ℝ) + θ) ^ ((1 + α) / 4)) ^ 2 = ((k : ℝ) + θ) ^ ((1 + α) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; congr 1; ring
    have hnr : (((n : ℝ) + θ) ^ ((1 - β) / 4)) ^ 2 = ((n : ℝ) + θ) ^ ((1 - β) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring
    dsimp only [u]
    rw [mul_pow, mul_pow, div_pow, mul_pow, hkr, hnr,
      Real.sq_sqrt (checkHilbertKernel_pos hθ α β n k).le,
      Real.sq_sqrt (Nat.cast_nonneg k.factorial)]
    ring
  have hv_sq : ∀ n k, (v n k) ^ 2 =
      (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
        (((n : ℝ) + θ) ^ ((1 - β) / 2) / ((k : ℝ) + θ) ^ ((1 + α) / 2)) := fun n k ↦ by
    have hk : 0 < (k : ℝ) + θ := by positivity
    have hn : 0 < (n : ℝ) + θ := by positivity
    have hkr : (((k : ℝ) + θ) ^ ((1 + α) / 4)) ^ 2 = ((k : ℝ) + θ) ^ ((1 + α) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; congr 1; ring
    have hnr : (((n : ℝ) + θ) ^ ((1 - β) / 4)) ^ 2 = ((n : ℝ) + θ) ^ ((1 - β) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring
    dsimp only [v]
    rw [mul_pow, div_pow, hkr, hnr, Real.sq_sqrt (checkHilbertKernel_pos hθ α β n k).le,
      checkHilbertKernel_apply]
  have huv : ∀ n k, u n k * v n k =
      checkHilbertKernel θ α β n k * ‖a k‖ * Real.sqrt (k.factorial : ℝ) := fun n k ↦ by
    have hk : 0 < ((k : ℝ) + θ) ^ ((1 + α) / 4) := by positivity
    have hn : 0 < ((n : ℝ) + θ) ^ ((1 - β) / 4) := by positivity
    dsimp only [u, v]
    have hsq := Real.mul_self_sqrt (checkHilbertKernel_pos hθ α β n k).le
    calc Real.sqrt (checkHilbertKernel θ α β n k) *
          (((k : ℝ) + θ) ^ ((1 + α) / 4) / ((n : ℝ) + θ) ^ ((1 - β) / 4)) *
          (‖a k‖ * Real.sqrt (k.factorial : ℝ)) *
          (Real.sqrt (checkHilbertKernel θ α β n k) *
            (((n : ℝ) + θ) ^ ((1 - β) / 4) / ((k : ℝ) + θ) ^ ((1 + α) / 4)))
        = (Real.sqrt (checkHilbertKernel θ α β n k) *
            Real.sqrt (checkHilbertKernel θ α β n k)) *
          ((((k : ℝ) + θ) ^ ((1 + α) / 4) / ((n : ℝ) + θ) ^ ((1 - β) / 4)) *
            (((n : ℝ) + θ) ^ ((1 - β) / 4) / ((k : ℝ) + θ) ^ ((1 + α) / 4))) *
          ‖a k‖ * Real.sqrt (k.factorial : ℝ) := by ring
      _ = checkHilbertKernel θ α β n k * 1 * ‖a k‖ * Real.sqrt (k.factorial : ℝ) := by
          rw [hsq]; field_simp [hk.ne', hn.ne']
      _ = checkHilbertKernel θ α β n k * ‖a k‖ * Real.sqrt (k.factorial : ℝ) := by ring
  have hu_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ (u n k) ^ 2) := fun n ↦ by
    have hle : ∀ k : ℕ, (u n k) ^ 2 ≤
        (((n : ℝ) + θ) ^ (-((1 - β) / 2)) * θ ^ (-((1 + β) / 2))) *
          (((k : ℝ) + θ) ^ α * ‖a k‖ ^ 2 * (k.factorial : ℝ)) := fun k ↦ by
      have hk : 0 < (k : ℝ) + θ := by positivity
      have hn : 0 < (n : ℝ) + θ := by positivity
      have hker : checkHilbertKernel θ α β n k ≤ ((k : ℝ) + θ) ^ (-(1 + (β - α) / 2)) := by
        rw [checkHilbertKernel_apply, ← Real.rpow_neg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hk (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith)
      have hkt : ((k : ℝ) + θ) ^ (-((1 + β) / 2)) ≤ θ ^ (-((1 + β) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hθ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
      have hpow_eq : ((k : ℝ) + θ) ^ (-(1 + (β - α) / 2)) * ((k : ℝ) + θ) ^ ((1 + α) / 2) =
          ((k : ℝ) + θ) ^ α * ((k : ℝ) + θ) ^ (-((1 + β) / 2)) := by
        rw [← Real.rpow_add hk, ← Real.rpow_add hk]; congr 1; ring
      rw [hu_sq, div_eq_mul_inv, ← Real.rpow_neg hn.le]
      calc checkHilbertKernel θ α β n k *
            (((k : ℝ) + θ) ^ ((1 + α) / 2) * ((n : ℝ) + θ) ^ (-((1 - β) / 2))) *
            ‖a k‖ ^ 2 * (k.factorial : ℝ)
          ≤ ((k : ℝ) + θ) ^ (-(1 + (β - α) / 2)) *
              (((k : ℝ) + θ) ^ ((1 + α) / 2) * ((n : ℝ) + θ) ^ (-((1 - β) / 2))) *
              ‖a k‖ ^ 2 * (k.factorial : ℝ) := by gcongr
        _ = ((n : ℝ) + θ) ^ (-((1 - β) / 2)) *
              (((k : ℝ) + θ) ^ (-(1 + (β - α) / 2)) * ((k : ℝ) + θ) ^ ((1 + α) / 2)) *
              ‖a k‖ ^ 2 * (k.factorial : ℝ) := by ring
        _ = ((n : ℝ) + θ) ^ (-((1 - β) / 2)) *
              (((k : ℝ) + θ) ^ α * ((k : ℝ) + θ) ^ (-((1 + β) / 2))) *
              ‖a k‖ ^ 2 * (k.factorial : ℝ) := by rw [hpow_eq]
        _ ≤ ((n : ℝ) + θ) ^ (-((1 - β) / 2)) *
              (((k : ℝ) + θ) ^ α * θ ^ (-((1 + β) / 2))) *
              ‖a k‖ ^ 2 * (k.factorial : ℝ) := by gcongr
        _ = (((n : ℝ) + θ) ^ (-((1 - β) / 2)) * θ ^ (-((1 + β) / 2))) *
              (((k : ℝ) + θ) ^ α * ‖a k‖ ^ 2 * (k.factorial : ℝ)) := by ring
    exact Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) hle
      ((f.summable_norm_sq hθ).mul_left _)
  have hv_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ (v n k) ^ 2) := fun n ↦ by
    simpa only [hv_sq] using summable_schurWeightOne hθ hα₂ hβ₁ n
  have huv_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ u n k * v n k) := fun n ↦
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu_nn n k) (hv_nn n k))
      (fun k ↦ by nlinarith [sq_nonneg (u n k - v n k)])
      (((hu_sum n).add (hv_sum n)).mul_left (1 / 2 : ℝ))
  have hrow : ∀ n, P n → Summable (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (K n k : ℂ) * a k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := fun n hn ↦ by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((huv_sum n).mul_left ((Real.sqrt (n.factorial : ℝ))⁻¹ * δ))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
      (Real.sqrt_nonneg _)), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    rw [huv, show (Real.sqrt (n.factorial : ℝ))⁻¹ * δ *
        (checkHilbertKernel θ α β n k * ‖a k‖ * Real.sqrt (k.factorial : ℝ)) =
        (Real.sqrt (n.factorial : ℝ))⁻¹ * (δ * checkHilbertKernel θ α β n k) * ‖a k‖ *
          Real.sqrt (k.factorial : ℝ) by ring]
    have hK_le := hK n hn k
    gcongr
  have hrow_sq : ∀ n, P n →
      ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ) ≤
        δ ^ 2 * B * ∑' k : ℕ, (u n k) ^ 2 := fun n hn ↦ by
    have hnorm : ‖fockMatrixOpCoeff K f n‖ ≤
        (Real.sqrt (n.factorial : ℝ))⁻¹ * δ * ∑' k : ℕ, u n k * v n k := by
      have h1 : ‖fockMatrixOpCoeff K f n‖ ≤ ∑' k : ℕ, ‖(((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) :
          ℂ) * (K n k : ℂ) * a k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)‖ := by
        rw [fockMatrixOpCoeff_def]
        exact norm_tsum_le_tsum_norm (hrow n hn).norm
      have h2 : ∑' k : ℕ, ‖(((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          (K n k : ℂ) * a k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)‖ ≤
          ∑' k : ℕ, ((Real.sqrt (n.factorial : ℝ))⁻¹ * δ) * (u n k * v n k) := by
        refine (hrow n hn).norm.tsum_le_tsum (fun k ↦ ?_) ((huv_sum n).mul_left _)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
          (Real.sqrt_nonneg _)), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
        rw [huv, show (Real.sqrt (n.factorial : ℝ))⁻¹ * δ *
            (checkHilbertKernel θ α β n k * ‖a k‖ * Real.sqrt (k.factorial : ℝ)) =
            (Real.sqrt (n.factorial : ℝ))⁻¹ * (δ * checkHilbertKernel θ α β n k) * ‖a k‖ *
              Real.sqrt (k.factorial : ℝ) by ring]
        have := hK n hn k; gcongr
      exact h1.trans (h2.trans_eq tsum_mul_left)
    have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (hu_nn n) (hv_nn n) (by simpa only [Real.rpow_two] using hu_sum n)
      (by simpa only [Real.rpow_two] using hv_sum n)
    simp only [Real.rpow_two, one_div] at hcs
    have hcs_sq : (∑' k : ℕ, u n k * v n k) ^ 2 ≤
        (∑' k : ℕ, (u n k) ^ 2) * (∑' k : ℕ, (v n k) ^ 2) := by
      calc (∑' k : ℕ, u n k * v n k) ^ 2
          ≤ ((∑' k : ℕ, (u n k) ^ 2) ^ (2 : ℝ)⁻¹ * (∑' k : ℕ, (v n k) ^ 2) ^ (2 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (tsum_nonneg fun k ↦ mul_nonneg (hu_nn n k) (hv_nn n k)) hcs 2
        _ = (∑' k : ℕ, (u n k) ^ 2) * (∑' k : ℕ, (v n k) ^ 2) := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
              ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
    have hv_bd : ∑' k : ℕ, (v n k) ^ 2 ≤ B * ((n : ℝ) + θ) ^ (-β) := by
      have hvw : ∑' k : ℕ, (v n k) ^ 2 = schurWeightOne θ α β n := by
        rw [schurWeightOne_def]; exact tsum_congr (hv_sq n)
      rw [hvw]; exact schurWeightOne_le hθ hα₁ hα₂ hβ₁ n
    have hfac : ((Real.sqrt (n.factorial : ℝ))⁻¹) ^ 2 * (n.factorial : ℝ) = 1 := by
      have hnfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
      rw [inv_pow, Real.sq_sqrt hnfac.le, inv_mul_cancel₀ hnfac.ne']
    have hn_pow : ((n : ℝ) + θ) ^ β * ((n : ℝ) + θ) ^ (-β) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ)
        ≤ ((n : ℝ) + θ) ^ β * ((Real.sqrt (n.factorial : ℝ))⁻¹ * δ *
            ∑' k : ℕ, u n k * v n k) ^ 2 * (n.factorial : ℝ) := by
          gcongr
      _ = ((n : ℝ) + θ) ^ β * δ ^ 2 * (((Real.sqrt (n.factorial : ℝ))⁻¹) ^ 2 *
            (n.factorial : ℝ)) * (∑' k : ℕ, u n k * v n k) ^ 2 := by ring
      _ = ((n : ℝ) + θ) ^ β * δ ^ 2 * (∑' k : ℕ, u n k * v n k) ^ 2 := by rw [hfac, mul_one]
      _ ≤ ((n : ℝ) + θ) ^ β * δ ^ 2 * ((∑' k : ℕ, (u n k) ^ 2) * (∑' k : ℕ, (v n k) ^ 2)) := by
          gcongr
      _ ≤ ((n : ℝ) + θ) ^ β * δ ^ 2 * ((∑' k : ℕ, (u n k) ^ 2) * (B * ((n : ℝ) + θ) ^ (-β))) := by
          gcongr
      _ = δ ^ 2 * B * (∑' k : ℕ, (u n k) ^ 2) * (((n : ℝ) + θ) ^ β * ((n : ℝ) + θ) ^ (-β)) := by
          ring
      _ = δ ^ 2 * B * ∑' k : ℕ, (u n k) ^ 2 := by rw [hn_pow, mul_one]
  have hfin : ∀ s : Finset ℕ,
      (∑ n ∈ s, if P n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
        (n.factorial : ℝ) else 0) ≤ (δ * B) ^ 2 * ‖f‖ ^ 2 := fun s ↦ by
    have h1 : (∑ n ∈ s, if P n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
        (n.factorial : ℝ) else 0) ≤ ∑ n ∈ s, δ ^ 2 * B * ∑' k : ℕ, (u n k) ^ 2 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs with hn
      · exact hrow_sq n hn
      · exact mul_nonneg (mul_nonneg (sq_nonneg δ) hB_pos.le) (tsum_nonneg fun _ ↦ sq_nonneg _)
    have h2 : ∑ n ∈ s, (∑' k : ℕ, (u n k) ^ 2) = ∑' k : ℕ, ∑ n ∈ s, (u n k) ^ 2 :=
      (Summable.tsum_finsetSum fun n _ ↦ hu_sum n).symm
    have h3 : ∑' k : ℕ, ∑ n ∈ s, (u n k) ^ 2 ≤
        ∑' k : ℕ, B * (((k : ℝ) + θ) ^ α * ‖a k‖ ^ 2 * (k.factorial : ℝ)) := by
      refine (summable_sum fun n _ ↦ hu_sum n).tsum_le_tsum (fun k ↦ ?_)
        ((f.summable_norm_sq hθ).mul_left B)
      have hterm : ∑ n ∈ s, (u n k) ^ 2 = (∑ n ∈ s,
          (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
            (((k : ℝ) + θ) ^ ((1 + α) / 2) / ((n : ℝ) + θ) ^ ((1 - β) / 2))) *
          (‖a k‖ ^ 2 * (k.factorial : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hu_sq, checkHilbertKernel_apply]; ring
      have hle_w2 : (∑ n ∈ s, (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ *
          (((k : ℝ) + θ) ^ ((1 + α) / 2) / ((n : ℝ) + θ) ^ ((1 - β) / 2))) ≤
          schurWeightTwo θ α β k := by
        rw [schurWeightTwo_def]
        exact (summable_schurWeightTwo hθ hα₂ hβ₁ k).sum_le_tsum s fun n _ ↦ by positivity
      calc ∑ n ∈ s, (u n k) ^ 2
          ≤ schurWeightTwo θ α β k * (‖a k‖ ^ 2 * (k.factorial : ℝ)) := by rw [hterm]; gcongr
        _ ≤ (B * ((k : ℝ) + θ) ^ α) * (‖a k‖ ^ 2 * (k.factorial : ℝ)) := by
            gcongr; exact schurWeightTwo_le hθ hα₂ hβ₁ hβ₂ k
        _ = B * (((k : ℝ) + θ) ^ α * ‖a k‖ ^ 2 * (k.factorial : ℝ)) := by ring
    calc (∑ n ∈ s, if P n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
          (n.factorial : ℝ) else 0)
        ≤ ∑ n ∈ s, δ ^ 2 * B * ∑' k : ℕ, (u n k) ^ 2 := h1
      _ = δ ^ 2 * B * ∑ n ∈ s, ∑' k : ℕ, (u n k) ^ 2 := by rw [Finset.mul_sum]
      _ = δ ^ 2 * B * ∑' k : ℕ, ∑ n ∈ s, (u n k) ^ 2 := by rw [h2]
      _ ≤ δ ^ 2 * B * ∑' k : ℕ, B * (((k : ℝ) + θ) ^ α * ‖a k‖ ^ 2 * (k.factorial : ℝ)) := by
          gcongr
      _ = (δ * B) ^ 2 * ‖f‖ ^ 2 := by
          rw [tsum_mul_left, ← f.norm_sq_eq_tsum hθ]; ring
  have hcol_nn : 0 ≤ fun n : ℕ ↦ if P n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
      (n.factorial : ℝ) else 0 := fun n ↦ by dsimp only; split_ifs <;> positivity
  exact ⟨hrow, summable_of_sum_le hcol_nn hfin, Real.tsum_le_of_sum_le hcol_nn hfin⟩

theorem summable_fockMatrixOpCoeff_row_of_le_checkHilbertKernel {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ}
    (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) (n : ℕ) :
    Summable (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) :=
  (summable_and_tail_bound_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
    (fun _ ↦ True) (fun n _ k ↦ hK n k) f).1 n trivial

theorem summable_fockMatrixOpCoeff_col_of_le_checkHilbertKernel {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ}
    (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
      (n.factorial : ℝ)) := by
  simpa only [ite_true] using
    (summable_and_tail_bound_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
      (fun _ ↦ True) (fun n _ k ↦ hK n k) f).2.1

theorem tsum_fockMatrixOpCoeff_le_of_le_checkHilbertKernel {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ}
    (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) :
    (∑' n : ℕ, ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ)) ≤
      (C₀ * (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹)) ^ 2 * ‖f‖ ^ 2 := by
  simpa only [ite_true] using
    (summable_and_tail_bound_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
      (fun _ ↦ True) (fun n _ k ↦ hK n k) f).2.2

/-- Construct the bounded linear operator `WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β`
associated with any kernel dominated by `C₀ * checkHilbertKernel θ α β`. -/
def mkWeightedFockMatrixCLM_of_le_checkHilbertKernel {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ}
    (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k) :
    WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β :=
  mkWeightedFockMatrixCLM hθ
    (summable_fockMatrixOpCoeff_row_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK)
    (summable_fockMatrixOpCoeff_col_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK)
    (by
      have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg (K 0 0)).trans (hK 0 0))
        (checkHilbertKernel_pos hθ α β 0 0)
      have hB : 0 ≤ realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹ :=
        (add_pos (realBeta_pos (by linarith) (by linarith)) (inv_pos.mpr hθ)).le
      exact mul_nonneg hC₀ hB)
    (tsum_fockMatrixOpCoeff_le_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK)

@[simp] theorem entireTaylorCoeff_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel
    {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) (n : ℕ) :
    entireTaylorCoeff
      (mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK f) n =
      fockMatrixOpCoeff K f n := by
  dsimp only [mkWeightedFockMatrixCLM_of_le_checkHilbertKernel]
  rw [mkWeightedFockMatrixCLM_apply, WeightedFockSpace.entireTaylorCoeff_ofCoeff]

theorem hasSum_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel
    {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
      entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (entireTaylorCoeff
        (mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK f) n) :=
  hasSum_mkWeightedFockMatrixCLM _ _ _ _ _ f n

theorem mkWeightedFockMatrixCLM_of_le_checkHilbertKernel_opNorm_le
    {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k) :
    ‖mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK‖ ≤
      C₀ * (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹) := by
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg (K 0 0)).trans (hK 0 0))
    (checkHilbertKernel_pos hθ α β 0 0)
  have hB : 0 ≤ realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹ :=
    (add_pos (realBeta_pos (by linarith) (by linarith)) (inv_pos.mpr hθ)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₀ hB) fun f ↦ ?_
  have hsq : ‖mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK f‖ ^ 2 ≤
      (C₀ * (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹) * ‖f‖) ^ 2 := by
    rw [mkWeightedFockMatrixCLM_of_le_checkHilbertKernel, mkWeightedFockMatrixCLM_apply,
      WeightedFockSpace.norm_ofCoeff_sq hθ, mul_pow]
    exact tsum_fockMatrixOpCoeff_le_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK f
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (mul_nonneg hC₀ hB) (norm_nonneg f))]
  exact Real.sqrt_le_sqrt hsq

theorem isBoundedWeightedFockMatrixOp_of_le_checkHilbertKernel
    {K : ℕ → ℕ → ℝ} {θ α β C₀ : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) (hK : ∀ n k, |K n k| ≤ C₀ * checkHilbertKernel θ α β n k) :
    IsBoundedWeightedFockMatrixOp K θ α β := by
  rw [isBoundedWeightedFockMatrixOp_iff]
  exact ⟨mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK,
    hasSum_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ hK⟩

/-- Tail weighted `ℓ²` bound for Fock matrix operators whose rows `n > N₀` are dominated by
`δ * checkHilbertKernel θ α β`. -/
theorem tsum_tail_fockMatrixOpCoeff_le_of_tail_le_checkHilbertKernel
    {K : ℕ → ℕ → ℝ} {θ α β δ : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) {N₀ : ℕ}
    (hK : ∀ n, N₀ < n → ∀ k, |K n k| ≤ δ * checkHilbertKernel θ α β n k)
    (f : WeightedFockSpace θ α) :
    (∑' n : ℕ, if N₀ < n then ((n : ℝ) + θ) ^ β * ‖fockMatrixOpCoeff K f n‖ ^ 2 *
      (n.factorial : ℝ) else 0) ≤
      (δ * (realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹)) ^ 2 * ‖f‖ ^ 2 :=
  (summable_and_tail_bound_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
    (fun n ↦ N₀ < n) hK f).2.2

/-- The shifted model operator $\check{\mathbf{H}}_\theta : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ as a continuous linear map (Lemma 2.3). -/
def checkHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (hβ₂ : β < 1) : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β :=
  mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ fun n k ↦ by
    rw [one_mul, abs_of_pos (checkHilbertKernel_pos hθ α β n k)]

@[simp] theorem entireTaylorCoeff_checkHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) (f : WeightedFockSpace θ α) (n : ℕ) :
    entireTaylorCoeff (checkHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ f) n =
      fockMatrixOpCoeff (checkHilbertKernel θ α β) f n :=
  entireTaylorCoeff_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ _ f n

theorem hasSum_checkHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) (f : WeightedFockSpace θ α) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (checkHilbertKernel θ α β n k : ℂ) * entireTaylorCoeff f k *
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (entireTaylorCoeff (checkHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ f) n) :=
  hasSum_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ _ f n

theorem checkHilbertCLM_opNorm_le {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) :
    ‖checkHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂‖ ≤ realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹ := by
  dsimp only [checkHilbertCLM]
  exact (mkWeightedFockMatrixCLM_of_le_checkHilbertKernel_opNorm_le hθ hα₁ hα₂ hβ₁ hβ₂
    fun n k ↦ by rw [one_mul, abs_of_pos (checkHilbertKernel_pos hθ α β n k)]).trans_eq
    (one_mul _)

/-- Lemma 2.3 (`\label{lem-2}`): for `θ > 0` and `-1 < α, β < 1`, $\check{\mathbf{H}}_\theta$
is bounded from $\mathcal{F}^2_{\theta, \alpha}$ to $\mathcal{F}^2_{\theta, \beta}$. -/
theorem isBoundedCheckHilbertOp {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) : IsBoundedCheckHilbertOp θ α β := by
  rw [isBoundedCheckHilbertOp_iff, isBoundedWeightedFockMatrixOp_iff]
  exact ⟨checkHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂, hasSum_checkHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂⟩

end Papers.arxiv_2205_05210
