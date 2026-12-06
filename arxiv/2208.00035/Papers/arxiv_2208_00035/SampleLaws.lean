module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2208_00035.Construction
public import Papers.arxiv_2208_00035.NormalNumbers
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Sample Probability Laws, Moments, and Discrete Two-Atom Builders

This module constructs concrete probability laws on `TreeSampleSpace m` satisfying
`IsStatSelfAffine`, evaluates their exact vertical ratio moments $\mathbb{E}[a_i]$ and logarithmic
moments $\mathbb{E}[\log a_i]$, establishes the Lyapunov-sum signs and box-dimension root
brackets/closed forms, and provides a general two-atom discrete law builder on $(0, 1)^{m-1}$ with
positive finite-cylinder probabilities:
* clamping map `clampUnit : ℝ → Icc (0 : ℝ) 1` and single-vector vertical ratio evaluators
  `vecExtCoord`, `vecSignedRatio`, and `vecRatio`;
* the symmetric $\mathrm{Beta}(2, 1)$ model on $0 < 2/5 < 3/5 < 1$ (`betaExamplePartition`,
  `ProbabilityTheory.betaMeasure 2 1`, `betaSymSingleLaw`, `betaSymMeasure`, `betaSymCoord`), its
  `IsStatSelfAffine` instance, moments $(2/3, 1/2, 2/3)$, log-moments $(-1/2, -1, -1/2)$, positive
  Lyapunov sum $\varphi \in (0.454, 0.456)$, and root bracket $s \in (1.560, 1.562)$;
* the uniform partition $b_i = i / m$ with i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ heights built
  from `TauCeti.Probability.uniformMeasure 0 1` (`unitLebesgue_eq_uniformMeasure`, `unitUniformLaw`,
  `iidUniformSingleLaw`, `iidUniformMeasure`, `iidUniformCoord`), its `IsStatSelfAffine` proof for
  $m \ge 2$, moments $(1/2, 1/3, \dots, 1/3, 1/2)$, sum $(m + 1) / 3$, closed-form root
  $1 + \frac{\log(m + 1) - \log 3}{\log m}$, log-moments $(-1, -3/2, \dots, -1)$, Lyapunov sum
  $\varphi_m = \frac{2m \log m - 3m + 2}{2m}$, and sign dichotomy ($\varphi_m < 0$ for
  $m \in \{2, 3\}$, $\varphi_m > 0$ for $m \ge 4$);
* the discrete two-atom law `twoAtomSingleLaw p v₁ v₂` on $(0, 1)^{m-1}$, its probability and
  `IsStatSelfAffine` constructors, exact ratio expectation, and positive finite-cylinder measure.

## Main declarations

* `Papers.«arxiv-2208.00035».clampUnit`, `vecExtCoord`, `vecSignedRatio`, `vecRatio`.
* `Papers.«arxiv-2208.00035».betaExamplePartition`,
  `betaMeasure_two_one_eq_unitLebesgue_withDensity`, `betaSymVec`, `betaSymSingleLaw`,
  `betaSymMeasure`, `betaSymCoord`, `instIsStatSelfAffineBetaSym`,
  `integral_baseRatio_betaSym_zero`, `integral_baseRatio_betaSym_one`,
  `integral_baseRatio_betaSym_two`, `integral_log_baseRatio_betaSym_zero`,
  `integral_log_baseRatio_betaSym_one`, `integral_log_baseRatio_betaSym_two`,
  `sum_len_mul_log_betaSym_pos`, `mem_Ioo_of_sum_integral_baseRatio_betaSym_eq_one`.
* `Papers.«arxiv-2208.00035».unitLebesgue_eq_uniformMeasure`, `unitUniformLaw`,
  `map_coe_unitUniformLaw`, `iidUniformSingleLaw`, `iidUniformMeasure`, `iidUniformCoord`,
  `isStatSelfAffine_iidUniform`, `integral_baseRatio_iidUniform_zero`,
  `integral_baseRatio_iidUniform_last`, `integral_baseRatio_iidUniform_interior`,
  `sum_integral_baseRatio_iidUniform`, `integral_log_baseRatio_iidUniform_zero`,
  `integral_log_baseRatio_iidUniform_last`, `integral_log_baseRatio_iidUniform_interior`,
  `sum_len_mul_log_iidUniform`, `sum_len_mul_log_iidUniform_neg`, `sum_len_mul_log_iidUniform_pos`.
* `Papers.«arxiv-2208.00035».twoAtomSingleLaw`, `isStatSelfAffine_twoAtom`,
  `integral_baseRatio_twoAtom`, `treeMeasure_twoAtom_cyl_pos`, `exists_of_ae_and_finset_twoAtom`.

## Source correspondence

* `random-self-affine-functions.tex`:
  - Section 2, lines 385--400 (symmetric $\mathrm{Beta}(2, 1)$ example on $b = (0, 2/5, 3/5, 1)$):
    `betaExamplePartition`, `betaSymMeasure`, `instIsStatSelfAffineBetaSym`,
    `integral_baseRatio_betaSym_zero`, `integral_baseRatio_betaSym_one`,
    `integral_baseRatio_betaSym_two`, `integral_log_baseRatio_betaSym_zero`,
    `integral_log_baseRatio_betaSym_one`, `integral_log_baseRatio_betaSym_two`,
    `sum_len_mul_log_betaSym_pos`, `mem_Ioo_of_sum_integral_baseRatio_betaSym_eq_one`.
  - Section 2, lines 404--418 and `\label{eq:evenly-spaced-box-dimension}` (uniform partition with
    i.i.d. $\mathrm{Uniform}([0, 1])$ heights): `unitUniformLaw`, `iidUniformSingleLaw`,
    `iidUniformMeasure`, `isStatSelfAffine_iidUniform`, `integral_baseRatio_iidUniform_zero`,
    `integral_baseRatio_iidUniform_last`, `integral_baseRatio_iidUniform_interior`,
    `sum_integral_baseRatio_iidUniform`, `sum_integral_baseRatio_mul_len_rpow_iidUniform_eq_one`,
    `integral_log_baseRatio_iidUniform_zero`, `integral_log_baseRatio_iidUniform_last`,
    `integral_log_baseRatio_iidUniform_interior`, `sum_len_mul_log_iidUniform`,
    `sum_len_mul_log_iidUniform_neg`, `sum_len_mul_log_iidUniform_pos`.
  - `\label{counting of boxes}` counterexample laws: `twoAtomSingleLaw`,
    `isStatSelfAffine_twoAtom`, `integral_baseRatio_twoAtom`, `treeMeasure_twoAtom_cyl_pos`,
    `exists_of_ae_and_finset_twoAtom`.

## Formalization notes

* On line 415 of `random-self-affine-functions.tex` (Example 2.6),
  $\varphi = \sum_{i=0}^{m-1} l_i (\mathbb{E}\log a_i - \log l_i)$ for $l_i = 1 / m$ is stated as
  $\frac{2 \log m - 3m + 2}{2m} < 0$ for all $m \in \mathbb{N}$, omitting a factor of $m$ on
  $\log m$. Since $\sum_{i=0}^{m-1} \frac{1}{m}(-\log(1/m)) = \log m$, the true formula is
  $\frac{2m \log m - 3m + 2}{2m}$ (`sum_len_mul_log_iidUniform`), which is negative only for
  $m \in \{2, 3\}$ (`sum_len_mul_log_iidUniform_neg`) and strictly positive for all $m \ge 4$
  (`sum_len_mul_log_iidUniform_pos`); see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Unit-interval clamping, single-vector ratios, and calculus helpers -/

/-- Clamping map $x \mapsto \max(0, \min(1, x))$ projecting $\mathbb{R}$ onto $[0, 1]$. -/
def clampUnit (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampUnit_def (x : ℝ) : (clampUnit x : ℝ) = max 0 (min 1 x) := rfl

@[simp, grind =] theorem coe_clampUnit_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (clampUnit x : ℝ) = x := by rw [clampUnit_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Continuity of `clampUnit`. -/
@[fun_prop] theorem continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Measurability of `clampUnit`. -/
@[fun_prop] theorem measurable_clampUnit : Measurable clampUnit := continuous_clampUnit.measurable

/-- Extended vertex coordinate $y_j \in \mathbb{R}$ ($0 \le j \le m$) of $v : \mathrm{Fin}\, (m - 1)
\to [0, 1]$, equal to $0$ at $j = 0$, $(v(j - 1) : \mathbb{R})$ for $1 \le j < m$, and $1$ at $m$.
-/
def vecExtCoord (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (j : Fin (m + 1)) : ℝ :=
  extCoord (fun _ (u : Fin (m - 1) → Icc (0 : ℝ) 1) k ↦ (u k : ℝ)) [] v j

theorem vecExtCoord_def (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (j : Fin (m + 1)) :
    vecExtCoord m v j =
      extCoord (fun _ (u : Fin (m - 1) → Icc (0 : ℝ) 1) k ↦ (u k : ℝ)) [] v j := rfl

/-- Signed vertical ratio $y_{i+1} - y_i$ of a vertex-height vector $v : \mathrm{Fin}\, (m - 1) \to
[0, 1]$. -/
def vecSignedRatio (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin m) : ℝ :=
  stepSignedRatio (fun _ (u : Fin (m - 1) → Icc (0 : ℝ) 1) k ↦ (u k : ℝ)) [] i v

theorem vecSignedRatio_def (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin m) :
    vecSignedRatio m v i = vecExtCoord m v i.succ - vecExtCoord m v i.castSucc := rfl

/-- Unsigned vertical ratio $|y_{i+1} - y_i|$ of $v : \mathrm{Fin}\, (m - 1) \to [0, 1]$. -/
def vecRatio (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin m) : ℝ :=
  stepRatio (fun _ (u : Fin (m - 1) → Icc (0 : ℝ) 1) k ↦ (u k : ℝ)) [] i v

theorem vecRatio_def (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin m) :
    vecRatio m v i = |vecSignedRatio m v i| := rfl

@[simp, grind =] theorem vecExtCoord_zero (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) :
    vecExtCoord m v 0 = 0 := extCoord_zero _ [] v

@[simp, grind =] theorem vecExtCoord_last (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (hm : 0 < m) :
    vecExtCoord m v (Fin.last m) = 1 := extCoord_last _ [] v hm

theorem vecExtCoord_succ_of_lt (m : ℕ) (v : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin (m - 1)) :
    vecExtCoord m v ⟨i.1 + 1, by omega⟩ = (v i : ℝ) := extCoord_succ_of_lt _ [] v i

@[simp, grind =] theorem stepSignedRatio_treeCoord {m : ℕ} (w : List (Fin m)) (i : Fin m)
    (θ : TreeSampleSpace m) : stepSignedRatio (treeCoord m) w i θ = vecSignedRatio m (θ w) i := by
  simp only [vecSignedRatio_def, vecExtCoord_def, stepSignedRatio_def, extCoord_def, treeCoord_def]

@[simp, grind =] theorem stepRatio_treeCoord {m : ℕ} (w : List (Fin m)) (i : Fin m)
    (θ : TreeSampleSpace m) : stepRatio (treeCoord m) w i θ = vecRatio m (θ w) i := by
  rw [stepRatio_def, vecRatio_def, stepSignedRatio_treeCoord]

@[simp, grind =] theorem baseSignedRatio_treeCoord {m : ℕ} (i : Fin m) (θ : TreeSampleSpace m) :
    baseSignedRatio (treeCoord m) i θ = vecSignedRatio m (θ []) i :=
  stepSignedRatio_treeCoord [] i θ

@[simp, grind =] theorem baseRatio_treeCoord {m : ℕ} (i : Fin m) (θ : TreeSampleSpace m) :
    baseRatio (treeCoord m) i θ = vecRatio m (θ []) i := stepRatio_treeCoord [] i θ

/-- Measurability of `vecSignedRatio m · i`. -/
@[fun_prop] theorem measurable_vecSignedRatio (m : ℕ) (i : Fin m) :
    Measurable fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ vecSignedRatio m v i :=
  measurable_stepSignedRatio [] i
    (Measurable.of_eval fun j ↦ measurable_subtype_coe.comp (measurable_pi_apply j))

/-- Measurability of `vecRatio m · i`. -/
@[fun_prop] theorem measurable_vecRatio (m : ℕ) (i : Fin m) :
    Measurable fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ vecRatio m v i :=
  continuous_abs.measurable.comp (measurable_vecSignedRatio m i)

/-- Formula for `vecSignedRatio m v ⟨0, _⟩` when $m \ge 2$. -/
theorem vecSignedRatio_zero {m : ℕ} (hm : 2 ≤ m) (v : Fin (m - 1) → Icc (0 : ℝ) 1) :
    vecSignedRatio m v ⟨0, by omega⟩ = (v ⟨0, by omega⟩ : ℝ) := by
  have hcast : (⟨0, by omega⟩ : Fin m).castSucc = 0 := by ext; rfl
  have hsucc : (⟨0, by omega⟩ : Fin m).succ = ⟨1, by omega⟩ := by ext; rfl
  rw [vecSignedRatio_def, hcast, vecExtCoord_zero, sub_zero, hsucc]
  exact vecExtCoord_succ_of_lt m v ⟨0, by omega⟩

/-- Formula for `vecSignedRatio m v ⟨m - 1, _⟩` when $m \ge 2$. -/
theorem vecSignedRatio_last {m : ℕ} (hm : 2 ≤ m) (v : Fin (m - 1) → Icc (0 : ℝ) 1) :
    vecSignedRatio m v ⟨m - 1, by omega⟩ = 1 - (v ⟨m - 2, by omega⟩ : ℝ) := by
  have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
  have hcast : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨(m - 2) + 1, by omega⟩ := by
    ext; simp; omega
  rw [vecSignedRatio_def, hsucc, vecExtCoord_last m v (by omega), hcast,
    vecExtCoord_succ_of_lt m v ⟨m - 2, by omega⟩]

/-- Formula for `vecSignedRatio m v i` at an interior index $0 < i < m - 1$. -/
theorem vecSignedRatio_interior {m : ℕ} {i : Fin m} (hi0 : 0 < i.1) (hil : i.1 + 1 < m)
    (v : Fin (m - 1) → Icc (0 : ℝ) 1) :
    vecSignedRatio m v i = (v ⟨i.1, by omega⟩ : ℝ) - (v ⟨i.1 - 1, by omega⟩ : ℝ) := by
  have hsucc : i.succ = ⟨i.1 + 1, by omega⟩ := by ext; rfl
  have hcast : i.castSucc = ⟨(i.1 - 1) + 1, by omega⟩ := by ext; simp; omega
  rw [vecSignedRatio_def, hsucc, vecExtCoord_succ_of_lt m v ⟨i.1, by omega⟩, hcast,
    vecExtCoord_succ_of_lt m v ⟨i.1 - 1, by omega⟩]

private lemma integral_unitLebesgue_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂unitLebesgue = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitLebesgue_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integrable_unitLebesgue_iff {f : ℝ → ℝ} :
    Integrable f unitLebesgue ↔ IntervalIntegrable f volume 0 1 := by
  rw [unitLebesgue_def, ← IntegrableOn, intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]

private lemma unitLebesgue_subset_pair_eq_zero {s : Set ℝ} {a b : ℝ}
    (hs : s ∩ Icc (0 : ℝ) 1 ⊆ {a, b}) : unitLebesgue s = 0 := by
  rw [unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null hs ?_
  change volume ({a} ∪ {b}) = 0
  exact measure_union_null (measure_singleton a) (measure_singleton b)

private lemma unitLebesgue_subset_singleton_eq_zero {s : Set ℝ} {a : ℝ}
    (hs : s ∩ Icc (0 : ℝ) 1 ⊆ {a}) : unitLebesgue s = 0 :=
  unitLebesgue_subset_pair_eq_zero (hs.trans (subset_insert a {b | b = a}))

private lemma integral_zero_one_mul_log : ∫ x in (0 : ℝ)..1, x * Real.log x = -1 / 4 := by
  let F : ℝ → ℝ := fun x ↦ (1 / 2) * (x * (x * Real.log x)) - x ^ 2 / 4
  have hcont : Continuous F :=
    (continuous_const.mul (continuous_id'.mul Real.continuous_mul_log)).sub
      ((continuous_pow 2).div_const 4)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x * Real.log x) x := fun x hx ↦
    (((hasDerivAt_id' x).mul (Real.hasDerivAt_mul_log hx.1.ne')).const_mul (1 / 2 : ℝ) |>.sub
      ((hasDerivAt_pow 2 x).div_const 4)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hderiv
    (Real.continuous_mul_log.intervalIntegrable 0 1)]
  simp only [F, Real.log_one, Real.log_zero]; norm_num

private lemma intervalIntegrable_log_two_mul_sub_one :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (2 * x - 1)) volume 0 1 := by
  have h1 := (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).comp_sub_right 1
  norm_num at h1; simpa using h1.comp_mul_left (c := 2)

private lemma integral_zero_one_two_mul_log_abs_one_sub_two_mul :
    ∫ x in (0 : ℝ)..1, 2 * x * Real.log |1 - 2 * x| = -1 := by
  let f₁ : ℝ → ℝ := fun x ↦ (2 * x - 1) * Real.log (2 * x - 1)
  let f₂ : ℝ → ℝ := fun x ↦ Real.log (2 * x - 1)
  have hcongr : ∀ x : ℝ, 2 * x * Real.log |1 - 2 * x| = f₁ x + f₂ x := fun x ↦ by
    rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]; simp only [f₁, f₂]; ring
  have hf₁_int : IntervalIntegrable f₁ volume 0 1 :=
    (Real.continuous_mul_log.comp (by fun_prop)).intervalIntegrable 0 1
  have h_odd : ∫ x in (0 : ℝ)..1, f₁ x = 0 := by
    have hsymm : ∀ x : ℝ, f₁ (1 - x) = -f₁ x := fun x ↦ by
      simp only [f₁]; rw [show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, Real.log_neg_eq_log]; ring
    have hcomp : ∫ x in (0 : ℝ)..1, f₁ (1 - x) = ∫ x in (0 : ℝ)..1, f₁ x := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left f₁ (1 : ℝ) (a := 0) (b := 1)
    have hneg : ∫ x in (0 : ℝ)..1, f₁ (1 - x) = -∫ x in (0 : ℝ)..1, f₁ x := by
      simp_rw [hsymm, intervalIntegral.integral_neg]
    linarith
  have h_log : ∫ x in (0 : ℝ)..1, f₂ x = -1 := by
    have h2 := intervalIntegral.mul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (f := Real.log) 2 1
    rw [integral_log, show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      Real.log_neg_eq_log, Real.log_one] at h2
    simp only [f₂]; linarith
  simp_rw [hcongr]
  rw [intervalIntegral.integral_add hf₁_int intervalIntegrable_log_two_mul_sub_one,
    h_odd, h_log, zero_add]

/-! ### Symmetric $\mathrm{Beta}(2, 1)$ model on $0 < 2/5 < 3/5 < 1$ -/

/-- The 3-piece non-uniform partition of $[0, 1]$ with endpoints $0, 2/5, 3/5, 1$. -/
noncomputable def betaExamplePartition : UnitPartition 3 where
  pts := ![(0 : ℝ), 2 / 5, 3 / 5, 1]
  two_le := by omega
  pts_zero := rfl
  pts_last := rfl
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

theorem betaExamplePartition_def :
    betaExamplePartition.pts = ![(0 : ℝ), 2 / 5, 3 / 5, 1] := rfl

@[simp, grind =] theorem betaExamplePartition_pts_one : betaExamplePartition.pts 1 = 2 / 5 := rfl

@[simp, grind =] theorem betaExamplePartition_pts_two : betaExamplePartition.pts 2 = 3 / 5 := rfl

@[simp, grind =] theorem betaExamplePartition_len_zero : betaExamplePartition.len 0 = 2 / 5 := by
  rw [UnitPartition.len_def]; norm_num [betaExamplePartition_def]

@[simp, grind =] theorem betaExamplePartition_len_one : betaExamplePartition.len 1 = 1 / 5 := by
  rw [UnitPartition.len_def]; norm_num [betaExamplePartition_def]

@[simp, grind =] theorem betaExamplePartition_len_two : betaExamplePartition.len 2 = 2 / 5 := by
  rw [UnitPartition.len_def]; norm_num [betaExamplePartition_def]

@[simp, grind =] theorem betaExamplePartition_minLen : betaExamplePartition.minLen = 1 / 5 := by
  refine le_antisymm ((betaExamplePartition.minLen_le_len 1).trans_eq betaExamplePartition_len_one)
    (UnitPartition.le_minLen_iff _ |>.mpr fun i ↦ ?_)
  fin_cases i <;>
    norm_num [betaExamplePartition_len_zero, betaExamplePartition_len_one,
      betaExamplePartition_len_two]

@[simp, grind =] theorem betaExamplePartition_maxLen : betaExamplePartition.maxLen = 2 / 5 := by
  refine le_antisymm (UnitPartition.maxLen_le_iff _ |>.mpr fun i ↦ ?_)
    (betaExamplePartition_len_zero.symm.trans_le (betaExamplePartition.len_le_maxLen 0))
  fin_cases i <;>
    norm_num [betaExamplePartition_len_zero, betaExamplePartition_len_one,
      betaExamplePartition_len_two]

private lemma beta_two_one : ProbabilityTheory.beta 2 1 = 1 / 2 := by
  have h2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have h3 : Real.Gamma (2 + 1) = 2 := by
    rw [Real.Gamma_add_one (s := 2) two_ne_zero, h2, mul_one]
  rw [ProbabilityTheory.beta, h2, Real.Gamma_one, h3]
  norm_num

/-- Mathlib's canonical `ProbabilityTheory.betaMeasure 2 1` coincides with the density
$2x\, d\lambda$ on $[0, 1]$ (`unitLebesgue.withDensity fun x ↦ ENNReal.ofReal (2 * x)`). -/
theorem betaMeasure_two_one_eq_unitLebesgue_withDensity :
    ProbabilityTheory.betaMeasure 2 1 =
      unitLebesgue.withDensity fun x ↦ ENNReal.ofReal (2 * x) := by
  rw [ProbabilityTheory.betaMeasure, unitLebesgue_def,
    ← withDensity_indicator measurableSet_Icc]
  refine withDensity_congr_ae ?_
  have h_ne_one : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [h_ne_one] with x hx1
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ProbabilityTheory.betaPDF_eq_zero_of_nonpos hx0]
    rcases lt_or_eq_of_le hx0 with hlt | rfl
    · rw [indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun h ↦ hlt.not_ge h.1)]
    · simp
  · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
    · rw [ProbabilityTheory.betaPDF_of_pos_lt_one hx0 hlt1, beta_two_one,
        indicator_of_mem (s := Icc (0 : ℝ) 1) ⟨hx0.le, hlt1.le⟩]
      congr 1
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]
      ring
    · rw [ProbabilityTheory.betaPDF_eq_zero_of_one_le hgt1.le,
        indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun h ↦ hgt1.not_ge h.2)]

private lemma measurable_betaDensity : Measurable fun x : ℝ ↦ ENNReal.ofReal (2 * x) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

private lemma betaDensity_lt_top : ∀ᵐ x ∂unitLebesgue, ENNReal.ofReal (2 * x) < ∞ :=
  Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- Map $x \mapsto (\mathrm{clamp}(x), \mathrm{clamp}(1 - x))$ into $[0, 1]^2$. -/
def betaSymVec (x : ℝ) : Fin 2 → Icc (0 : ℝ) 1 := ![clampUnit x, clampUnit (1 - x)]

theorem betaSymVec_def (x : ℝ) : betaSymVec x = ![clampUnit x, clampUnit (1 - x)] := rfl

@[simp, grind =] theorem betaSymVec_zero (x : ℝ) : betaSymVec x 0 = clampUnit x := rfl

@[simp, grind =] theorem betaSymVec_one (x : ℝ) : betaSymVec x 1 = clampUnit (1 - x) := rfl

/-- Measurability of `betaSymVec`. -/
@[fun_prop] theorem measurable_betaSymVec : Measurable betaSymVec := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact measurable_clampUnit
  · exact measurable_clampUnit.comp (by fun_prop)

/-- Single-step joint law on $[0, 1]^2$ where $y_1 \sim \mathrm{Beta}(2, 1)$
(`ProbabilityTheory.betaMeasure 2 1`) and $y_2 = 1 - y_1$. -/
noncomputable def betaSymSingleLaw : Measure (Fin 2 → Icc (0 : ℝ) 1) :=
  (ProbabilityTheory.betaMeasure 2 1).map betaSymVec

theorem betaSymSingleLaw_def :
    betaSymSingleLaw = (ProbabilityTheory.betaMeasure 2 1).map betaSymVec := rfl

/-- `betaSymSingleLaw` is a probability measure. -/
instance instIsProbabilityMeasureBetaSymSingleLaw : IsProbabilityMeasure betaSymSingleLaw := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 1) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_two zero_lt_one
  rw [betaSymSingleLaw_def]
  infer_instance

/-- Product probability measure on `TreeSampleSpace 3` for the symmetric $\mathrm{Beta}(2, 1)$
model. -/
noncomputable def betaSymMeasure : Measure (TreeSampleSpace 3) := treeMeasure betaSymSingleLaw

theorem betaSymMeasure_def : betaSymMeasure = treeMeasure (m := 3) betaSymSingleLaw := rfl

/-- `betaSymMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBetaSymMeasure : IsProbabilityMeasure betaSymMeasure :=
  @instIsProbabilityMeasureTreeMeasure 3 betaSymSingleLaw instIsProbabilityMeasureBetaSymSingleLaw

/-- Canonical coordinate family $Y_w(\theta, j)$ on `TreeSampleSpace 3` for the symmetric
$\mathrm{Beta}(2, 1)$ model. -/
def betaSymCoord : List (Fin 3) → TreeSampleSpace 3 → Fin 2 → ℝ := treeCoord 3

theorem betaSymCoord_def : betaSymCoord = treeCoord 3 := rfl

private lemma identDistrib_eval_nil_betaSym :
    IdentDistrib (fun θ : TreeSampleSpace 3 ↦ θ []) betaSymVec
      betaSymMeasure (ProbabilityTheory.betaMeasure 2 1) where
  aemeasurable_fst :=
    (measurable_pi_apply (X := fun _ : List (Fin 3) ↦ Fin 2 → Icc (0 : ℝ) 1) []).aemeasurable
  aemeasurable_snd := measurable_betaSymVec.aemeasurable
  map_eq := by
    have hid := @identDistrib_eval_nil_treeMeasure 3 betaSymSingleLaw
      instIsProbabilityMeasureBetaSymSingleLaw
    exact (betaSymMeasure_def ▸ hid.map_eq).trans (by rw [Measure.map_id, betaSymSingleLaw_def])

private lemma vecSignedRatio_betaSymVec_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    vecSignedRatio 3 (betaSymVec x) 0 = x ∧
      vecSignedRatio 3 (betaSymVec x) 1 = 1 - 2 * x ∧
      vecSignedRatio 3 (betaSymVec x) 2 = x := by
  have hx1 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  refine ⟨by simpa [hx] using vecSignedRatio_zero (m := 3) (by omega) (betaSymVec x), ?_, ?_⟩
  · have h := vecSignedRatio_interior (m := 3) (i := 1) (by decide) (by decide) (betaSymVec x)
    simp only [Fin.val_one, Nat.sub_self, Fin.zero_eta, Fin.mk_one, betaSymVec_zero,
      betaSymVec_one, coe_clampUnit_of_mem hx, coe_clampUnit_of_mem hx1] at h; linarith
  · have h := vecSignedRatio_last (m := 3) (by omega) (betaSymVec x)
    simp only [Nat.reduceSub, Fin.mk_one, betaSymVec_one, coe_clampUnit_of_mem hx1] at h
    exact h.trans (sub_sub_cancel 1 x)

private lemma vecRatio_betaSymVec_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    vecRatio 3 (betaSymVec x) 0 = x ∧
      vecRatio 3 (betaSymVec x) 1 = |1 - 2 * x| ∧
      vecRatio 3 (betaSymVec x) 2 = x := by
  obtain ⟨h0, h1, h2⟩ := vecSignedRatio_betaSymVec_of_mem hx
  exact ⟨by rw [vecRatio_def, h0, abs_of_nonneg hx.1], by rw [vecRatio_def, h1],
    by rw [vecRatio_def, h2, abs_of_nonneg hx.1]⟩

private lemma betaSymSingleLaw_vecSignedRatio_eq (i : Fin 3) (c : ℝ) :
    betaSymSingleLaw {v | vecSignedRatio 3 v i = c} = 0 := by
  have hmset : MeasurableSet {v : Fin 2 → Icc (0 : ℝ) 1 | vecSignedRatio 3 v i = c} :=
    measurable_vecSignedRatio 3 i (measurableSet_singleton c)
  rw [betaSymSingleLaw_def, betaMeasure_two_one_eq_unitLebesgue_withDensity,
    Measure.map_apply measurable_betaSymVec hmset]
  refine withDensity_absolutelyContinuous unitLebesgue _
    (unitLebesgue_subset_pair_eq_zero (a := c) (b := (1 - c) / 2) fun x ⟨hx_pre, hx_mem⟩ ↦ ?_)
  obtain ⟨h0, h1, h2⟩ := vecSignedRatio_betaSymVec_of_mem hx_mem
  fin_cases i
  · simp only [mem_preimage, mem_ofPred_eq, Fin.zero_eta, h0] at hx_pre; exact Or.inl hx_pre
  · simp only [mem_preimage, mem_ofPred_eq, Fin.mk_one, h1] at hx_pre
    exact Or.inr (mem_singleton_iff.mpr (by linarith))
  · simp only [mem_preimage, mem_ofPred_eq, Fin.reduceFinMk, h2] at hx_pre; exact Or.inl hx_pre

/-- The symmetric $\mathrm{Beta}(2, 1)$ model on `betaExamplePartition` satisfies
`IsStatSelfAffine`. -/
instance instIsStatSelfAffineBetaSym :
    IsStatSelfAffine betaExamplePartition betaSymMeasure betaSymCoord := by
  rw [betaSymMeasure_def, betaSymCoord_def]
  refine @isStatSelfAffine_treeMeasure 3 betaExamplePartition betaSymSingleLaw
    instIsProbabilityMeasureBetaSymSingleLaw ?_ fun i _ ↦ ?_
  · intro j
    have hmset : MeasurableSet {v : Fin 2 → Icc (0 : ℝ) 1 | (v j : ℝ) = 0 ∨ (v j : ℝ) = 1} :=
      ((measurable_subtype_coe.comp (measurable_pi_apply j)) (measurableSet_singleton 0)).union
        ((measurable_subtype_coe.comp (measurable_pi_apply j)) (measurableSet_singleton 1))
    rw [betaSymSingleLaw_def, betaMeasure_two_one_eq_unitLebesgue_withDensity,
      Measure.map_apply measurable_betaSymVec hmset]
    refine withDensity_absolutelyContinuous unitLebesgue _
      (unitLebesgue_subset_pair_eq_zero (a := 0) (b := 1) fun x ⟨hx_pre, hx_mem⟩ ↦ ?_)
    have hx1 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx_mem.2, sub_le_self 1 hx_mem.1⟩
    fin_cases j
    · simp only [mem_preimage, mem_ofPred_eq, Fin.zero_eta, betaSymVec_zero,
        coe_clampUnit_of_mem hx_mem] at hx_pre
      exact hx_pre.elim Or.inl fun h1 ↦ Or.inr (mem_singleton_iff.mpr h1)
    · simp only [mem_preimage, mem_ofPred_eq, Fin.mk_one, betaSymVec_one,
        coe_clampUnit_of_mem hx1] at hx_pre
      exact hx_pre.elim (fun h0 ↦ Or.inr (mem_singleton_iff.mpr (by linarith)))
        fun h1 ↦ Or.inl (by linarith)
  · change betaSymSingleLaw {v | vecSignedRatio 3 v i = betaExamplePartition.len i} < 1
    rw [betaSymSingleLaw_vecSignedRatio_eq]; exact zero_lt_one

private lemma ae_mem_Icc_betaTwoOne :
    ∀ᵐ x ∂ProbabilityTheory.betaMeasure 2 1, x ∈ Icc (0 : ℝ) 1 := by
  rw [betaMeasure_two_one_eq_unitLebesgue_withDensity]
  exact withDensity_absolutelyContinuous unitLebesgue _ (ae_restrict_mem measurableSet_Icc)

private lemma integral_betaSym_baseRatio_comp {g : ℝ → ℝ} (hg : Measurable g) (i : Fin 3) :
    ∫ θ, g (baseRatio betaSymCoord i θ) ∂betaSymMeasure =
      ∫ x, g (vecRatio 3 (betaSymVec x) i) ∂ProbabilityTheory.betaMeasure 2 1 := by
  rw [betaSymCoord_def]; simp_rw [baseRatio_treeCoord]
  exact (identDistrib_eval_nil_betaSym.comp (hg.comp (measurable_vecRatio 3 i))).integral_eq

private lemma integral_betaTwoOne_eq_intervalIntegral {f : ℝ → ℝ} :
    ∫ x, f x ∂ProbabilityTheory.betaMeasure 2 1 = ∫ x in (0 : ℝ)..1, 2 * x * f x := by
  rw [betaMeasure_two_one_eq_unitLebesgue_withDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_betaDensity betaDensity_lt_top]
  have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (2 * x)).toReal • f x) =ᵐ[unitLebesgue]
      fun x : ℝ ↦ 2 * x * f x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hx.1), smul_eq_mul]
  rw [integral_congr_ae hcongr, integral_unitLebesgue_eq_intervalIntegral]

/-- Under `betaSymMeasure`, every base vertical ratio $a_i$ ($i \in \mathrm{Fin}\, 3$) is almost
surely strictly positive. -/
theorem ae_pos_baseRatio_betaSym (i : Fin 3) :
    ∀ᵐ θ ∂betaSymMeasure, 0 < baseRatio betaSymCoord i θ := by
  have hmset : MeasurableSet {v : Fin 2 → Icc (0 : ℝ) 1 | vecSignedRatio 3 v i = 0} :=
    measurable_vecSignedRatio 3 i (measurableSet_singleton 0)
  rw [ae_iff]
  have hpre : {θ : TreeSampleSpace 3 | ¬ 0 < baseRatio betaSymCoord i θ} =
      (fun θ : TreeSampleSpace 3 ↦ θ []) ⁻¹' {v | vecSignedRatio 3 v i = 0} := by
    ext θ; simp [betaSymCoord_def, vecRatio_def]
  have hid := @identDistrib_eval_nil_treeMeasure 3 betaSymSingleLaw
    instIsProbabilityMeasureBetaSymSingleLaw
  rw [hpre, betaSymMeasure_def, hid.measure_mem_eq hmset, preimage_id,
    betaSymSingleLaw_vecSignedRatio_eq]

/-- Under `betaSymMeasure`, $\log a_i$ is integrable for every $i \in \mathrm{Fin}\, 3$. -/
theorem integrable_log_baseRatio_betaSym (i : Fin 3) :
    Integrable (fun θ ↦ Real.log (baseRatio betaSymCoord i θ)) betaSymMeasure := by
  have hiff : Integrable (fun θ ↦ Real.log (baseRatio betaSymCoord i θ)) betaSymMeasure ↔
      Integrable (fun x ↦ Real.log (vecRatio 3 (betaSymVec x) i))
        (ProbabilityTheory.betaMeasure 2 1) := by
    rw [betaSymCoord_def]; simp_rw [baseRatio_treeCoord]
    exact (identDistrib_eval_nil_betaSym.comp
      (Real.measurable_log.comp (measurable_vecRatio 3 i))).integrable_iff
  rw [hiff, betaMeasure_two_one_eq_unitLebesgue_withDensity,
    integrable_withDensity_iff measurable_betaDensity betaDensity_lt_top]
  have h0_int : Integrable (fun x : ℝ ↦ 2 * (x * Real.log x)) unitLebesgue :=
    integrable_unitLebesgue_iff.mpr
      ((continuous_const.mul Real.continuous_mul_log).intervalIntegrable 0 1)
  have h1_int : Integrable
      (fun x : ℝ ↦ (2 * x - 1) * Real.log (2 * x - 1) + Real.log (2 * x - 1)) unitLebesgue :=
    integrable_unitLebesgue_iff.mpr
      (((Real.continuous_mul_log.comp
        (by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 1)).intervalIntegrable 0 1).add
        intervalIntegrable_log_two_mul_sub_one)
  fin_cases i
  · refine h0_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Fin.zero_eta, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hx.1),
      (vecRatio_betaSymVec_of_mem hx).1]; ring
  · refine h1_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Fin.mk_one, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hx.1),
      (vecRatio_betaSymVec_of_mem hx).2.1]
    rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]; ring
  · refine h0_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Fin.reduceFinMk, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hx.1),
      (vecRatio_betaSymVec_of_mem hx).2.2]; ring

/-- Exact first moment $\mathbb{E}[a_0] = 2 / 3$ in the symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem integral_baseRatio_betaSym_zero :
    ∫ θ, baseRatio betaSymCoord 0 θ ∂betaSymMeasure = 2 / 3 := by
  have h := integral_betaSym_baseRatio_comp measurable_id 0; simp only [id_eq] at h
  have hcongr : (fun x : ℝ ↦ vecRatio 3 (betaSymVec x) 0) =ᵐ[ProbabilityTheory.betaMeasure 2 1]
      fun x ↦ x := by
    filter_upwards [ae_mem_Icc_betaTwoOne] with x hx using (vecRatio_betaSymVec_of_mem hx).1
  rw [h, integral_congr_ae hcongr, integral_betaTwoOne_eq_intervalIntegral]
  have hsq : (fun x : ℝ ↦ 2 * x * x) = fun x : ℝ ↦ 2 * x ^ 2 := by ext x; ring
  rw [hsq, intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- Exact first moment $\mathbb{E}[a_1] = 1 / 2$ in the symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem integral_baseRatio_betaSym_one :
    ∫ θ, baseRatio betaSymCoord 1 θ ∂betaSymMeasure = 1 / 2 := by
  have h := integral_betaSym_baseRatio_comp measurable_id 1; simp only [id_eq] at h
  have hcongr : (fun x : ℝ ↦ vecRatio 3 (betaSymVec x) 1) =ᵐ[ProbabilityTheory.betaMeasure 2 1]
      fun x : ℝ ↦ |1 - 2 * x| := by
    filter_upwards [ae_mem_Icc_betaTwoOne] with x hx using (vecRatio_betaSymVec_of_mem hx).2.1
  rw [h, integral_congr_ae hcongr, integral_betaTwoOne_eq_intervalIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))
      (Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1)]
  have hc1 : EqOn (fun x : ℝ ↦ 2 * x * |1 - 2 * x|) (fun x : ℝ ↦ 2 * x - 4 * x ^ 2)
      (uIcc 0 (1 / 2)) := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    dsimp only; rw [abs_of_nonneg (by linarith [hx.2])]; ring
  have hc2 : EqOn (fun x : ℝ ↦ 2 * x * |1 - 2 * x|) (fun x : ℝ ↦ 4 * x ^ 2 - 2 * x)
      (uIcc (1 / 2) 1) := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    dsimp only; rw [abs_of_nonpos (by linarith [hx.1])]; ring
  rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 - (4 / 3) * x ^ 3)
      (fun x _ ↦ (((hasDerivAt_pow 2 x).sub
        ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ))).congr_deriv (by ring)))
      (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (4 / 3) * x ^ 3 - x ^ 2)
      (fun x _ ↦ ((((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)).sub
        (hasDerivAt_pow 2 x)).congr_deriv (by ring)))
      (Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1)]
  norm_num

/-- Exact first moment $\mathbb{E}[a_2] = 2 / 3$ in the symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem integral_baseRatio_betaSym_two :
    ∫ θ, baseRatio betaSymCoord 2 θ ∂betaSymMeasure = 2 / 3 := by
  have h2 := integral_betaSym_baseRatio_comp measurable_id 2
  have h0 := integral_betaSym_baseRatio_comp measurable_id 0
  simp only [id_eq] at h2 h0
  have hcongr : (fun x : ℝ ↦ vecRatio 3 (betaSymVec x) 2) =ᵐ[ProbabilityTheory.betaMeasure 2 1]
      fun x : ℝ ↦ vecRatio 3 (betaSymVec x) 0 := by
    filter_upwards [ae_mem_Icc_betaTwoOne] with x hx
    rw [(vecRatio_betaSymVec_of_mem hx).2.2, (vecRatio_betaSymVec_of_mem hx).1]
  rw [h2, integral_congr_ae hcongr, ← h0, integral_baseRatio_betaSym_zero]

/-- Exact logarithmic moment $\mathbb{E}[\log a_0] = -1 / 2$ in the symmetric $\mathrm{Beta}(2, 1)$
model. -/
theorem integral_log_baseRatio_betaSym_zero :
    ∫ θ, Real.log (baseRatio betaSymCoord 0 θ) ∂betaSymMeasure = -1 / 2 := by
  rw [integral_betaSym_baseRatio_comp Real.measurable_log 0]
  have hcongr :
      (fun x : ℝ ↦ Real.log (vecRatio 3 (betaSymVec x) 0)) =ᵐ[ProbabilityTheory.betaMeasure 2 1]
        Real.log := by
    filter_upwards [ae_mem_Icc_betaTwoOne] with x hx using
      congrArg Real.log (vecRatio_betaSymVec_of_mem hx).1
  rw [integral_congr_ae hcongr, integral_betaTwoOne_eq_intervalIntegral]
  have hmul : (fun x : ℝ ↦ 2 * x * Real.log x) = fun x : ℝ ↦ 2 * (x * Real.log x) := by ext x; ring
  rw [hmul, intervalIntegral.integral_const_mul, integral_zero_one_mul_log]; norm_num

/-- Exact logarithmic moment $\mathbb{E}[\log a_1] = -1$ in the symmetric $\mathrm{Beta}(2, 1)$
model. -/
theorem integral_log_baseRatio_betaSym_one :
    ∫ θ, Real.log (baseRatio betaSymCoord 1 θ) ∂betaSymMeasure = -1 := by
  rw [integral_betaSym_baseRatio_comp Real.measurable_log 1]
  have hcongr :
      (fun x : ℝ ↦ Real.log (vecRatio 3 (betaSymVec x) 1)) =ᵐ[ProbabilityTheory.betaMeasure 2 1]
        fun x : ℝ ↦ Real.log |1 - 2 * x| := by
    filter_upwards [ae_mem_Icc_betaTwoOne] with x hx using
      congrArg Real.log (vecRatio_betaSymVec_of_mem hx).2.1
  rw [integral_congr_ae hcongr, integral_betaTwoOne_eq_intervalIntegral,
    integral_zero_one_two_mul_log_abs_one_sub_two_mul]

/-- Exact logarithmic moment $\mathbb{E}[\log a_2] = -1 / 2$ in the symmetric $\mathrm{Beta}(2, 1)$
model. -/
theorem integral_log_baseRatio_betaSym_two :
    ∫ θ, Real.log (baseRatio betaSymCoord 2 θ) ∂betaSymMeasure = -1 / 2 := by
  rw [integral_betaSym_baseRatio_comp Real.measurable_log 2]
  have hcongr :
      (fun x : ℝ ↦ Real.log (vecRatio 3 (betaSymVec x) 2)) =ᵐ[ProbabilityTheory.betaMeasure 2 1]
        fun x : ℝ ↦ Real.log (vecRatio 3 (betaSymVec x) 0) := by
    filter_upwards [ae_mem_Icc_betaTwoOne] with x hx
    rw [(vecRatio_betaSymVec_of_mem hx).2.2, (vecRatio_betaSymVec_of_mem hx).1]
  rw [integral_congr_ae hcongr, ← integral_betaSym_baseRatio_comp Real.measurable_log 0,
    integral_log_baseRatio_betaSym_zero]

/-- Exact closed form $\varphi = -3/5 + \log 5 - \frac{4}{5}\log 2$ of the Lyapunov sum in the
symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem sum_len_mul_log_betaSym_eq :
    (∑ i : Fin 3,
      betaExamplePartition.len i *
        ((∫ θ, Real.log (baseRatio betaSymCoord i θ) ∂betaSymMeasure) -
          Real.log (betaExamplePartition.len i))) =
      -3 / 5 + Real.log 5 - (4 / 5) * Real.log 2 := by
  rw [Fin.sum_univ_three]
  simp only [betaExamplePartition_len_zero, betaExamplePartition_len_one,
    betaExamplePartition_len_two, integral_log_baseRatio_betaSym_zero,
    integral_log_baseRatio_betaSym_one, integral_log_baseRatio_betaSym_two]
  rw [Real.log_div (by norm_num) (by norm_num), one_div, Real.log_inv]; ring

/-- Tight numerical bracket $0.454 < \varphi < 0.456$ for the Lyapunov sum in the symmetric
$\mathrm{Beta}(2, 1)$ model. -/
theorem sum_len_mul_log_betaSym_mem_Ioo :
    (∑ i : Fin 3,
      betaExamplePartition.len i *
        ((∫ θ, Real.log (baseRatio betaSymCoord i θ) ∂betaSymMeasure) -
          Real.log (betaExamplePartition.len i))) ∈ Ioo (0.454 : ℝ) 0.456 := by
  rw [sum_len_mul_log_betaSym_eq, mem_Ioo]
  constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- Positivity $\varphi > 0$ of the Lyapunov sum in the symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem sum_len_mul_log_betaSym_pos :
    0 < ∑ i : Fin 3,
      betaExamplePartition.len i *
        ((∫ θ, Real.log (baseRatio betaSymCoord i θ) ∂betaSymMeasure) -
          Real.log (betaExamplePartition.len i)) :=
  lt_trans (by norm_num) sum_len_mul_log_betaSym_mem_Ioo.1

/-- Evaluation of $\sum_{i=0}^2 \mathbb{E}[a_i]\, l_i^{s-1} = \frac{4}{3}(2/5)^{s-1} +
\frac{1}{2}(1/5)^{s-1}$ in the symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem sum_integral_baseRatio_mul_len_rpow_betaSym (s : ℝ) :
    (∑ i : Fin 3,
      (∫ θ, baseRatio betaSymCoord i θ ∂betaSymMeasure) *
        betaExamplePartition.len i ^ (s - 1)) =
      (4 / 3 : ℝ) * (2 / 5 : ℝ) ^ (s - 1) + (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (s - 1) := by
  rw [Fin.sum_univ_three]
  simp only [betaExamplePartition_len_zero, betaExamplePartition_len_one,
    betaExamplePartition_len_two, integral_baseRatio_betaSym_zero,
    integral_baseRatio_betaSym_one, integral_baseRatio_betaSym_two]
  ring

private lemma exp_gt_taylor7 {q x : ℝ} (hq : |q| ≤ 1) (hqx : q < x) :
    (∑ m ∈ Finset.range 7, q ^ m / (m.factorial : ℝ)) -
        |q| ^ 7 * (((7 : ℕ).succ : ℝ) / ((Nat.factorial 7 : ℝ) * (7 : ℕ))) < Real.exp x := by
  have hb := (abs_sub_le_iff.mp (Real.exp_bound hq (n := 7) (by omega))).2
  exact lt_of_le_of_lt (by linarith) (Real.exp_lt_exp.mpr hqx)

private lemma exp_lt_taylor7 {x q : ℝ} (hq : |q| ≤ 1) (hxq : x < q) :
    Real.exp x < (∑ m ∈ Finset.range 7, q ^ m / (m.factorial : ℝ)) +
        |q| ^ 7 * (((7 : ℕ).succ : ℝ) / ((Nat.factorial 7 : ℝ) * (7 : ℕ))) := by
  have hb := (abs_sub_le_iff.mp (Real.exp_bound hq (n := 7) (by omega))).1
  exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hxq) (by linarith)

private lemma betaSym_rpow_eq_exp (r : ℝ) :
    (2 / 5 : ℝ) ^ r = Real.exp (r * (Real.log 2 - Real.log 5)) ∧
      (1 / 5 : ℝ) ^ r = Real.exp (-r * Real.log 5) :=
  ⟨by rw [Real.rpow_def_of_pos (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring_nf,
    by rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; ring_nf⟩

/-- For $s \le 1.560$, the box-dimension sum in the symmetric $\mathrm{Beta}(2, 1)$ model strictly
exceeds $1$. -/
theorem one_lt_betaSym_dim_lhs_of_le {s : ℝ} (hs : s ≤ 1.560) :
    1 < (4 / 3 : ℝ) * (2 / 5 : ℝ) ^ (s - 1) + (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (s - 1) := by
  have hmono1 := Real.rpow_le_rpow_of_exponent_ge (x := 2 / 5) (by norm_num) (by norm_num)
    (show s - 1 ≤ (1.560 : ℝ) - 1 by linarith)
  have hmono2 := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 5) (by norm_num) (by norm_num)
    (show s - 1 ≤ (1.560 : ℝ) - 1 by linarith)
  obtain ⟨hr1, hr2⟩ := betaSym_rpow_eq_exp ((1.560 : ℝ) - 1)
  have hb1 : (0.5985 : ℝ) < Real.exp (((1.560 : ℝ) - 1) * (Real.log 2 - Real.log 5)) :=
    lt_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (exp_gt_taylor7 (q := -0.5132) (by norm_num)
        (by linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]))
  have hb2 : (0.4059 : ℝ) < Real.exp (-((1.560 : ℝ) - 1) * Real.log 5) :=
    lt_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (exp_gt_taylor7 (q := -0.9013) (by norm_num) (by linarith [Real.log_five_lt_d9]))
  linarith

/-- For $s \ge 1.562$, the box-dimension sum in the symmetric $\mathrm{Beta}(2, 1)$ model is
strictly less than $1$. -/
theorem betaSym_dim_lhs_lt_one_of_ge {s : ℝ} (hs : 1.562 ≤ s) :
    (4 / 3 : ℝ) * (2 / 5 : ℝ) ^ (s - 1) + (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (s - 1) < 1 := by
  have hmono1 := Real.rpow_le_rpow_of_exponent_ge (x := 2 / 5) (by norm_num) (by norm_num)
    (show (1.562 : ℝ) - 1 ≤ s - 1 by linarith)
  have hmono2 := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 5) (by norm_num) (by norm_num)
    (show (1.562 : ℝ) - 1 ≤ s - 1 by linarith)
  obtain ⟨hr1, hr2⟩ := betaSym_rpow_eq_exp ((1.562 : ℝ) - 1)
  have hb1 : Real.exp (((1.562 : ℝ) - 1) * (Real.log 2 - Real.log 5)) < (0.5976 : ℝ) :=
    lt_trans (exp_lt_taylor7 (q := -0.5149) (by norm_num)
      (by linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hb2 : Real.exp (-((1.562 : ℝ) - 1) * Real.log 5) < (0.4050 : ℝ) :=
    lt_trans (exp_lt_taylor7 (q := -0.9045) (by norm_num) (by linarith [Real.log_five_gt_d9]))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  linarith

/-- Any root $s \in \mathbb{R}$ of $\sum_{i=0}^2 \mathbb{E}[a_i]\, l_i^{s-1} = 1$ in the symmetric
$\mathrm{Beta}(2, 1)$ model satisfies $1.560 < s < 1.562$. -/
theorem mem_Ioo_of_sum_integral_baseRatio_betaSym_eq_one {s : ℝ}
    (hs : ∑ i : Fin 3,
      (∫ θ, baseRatio betaSymCoord i θ ∂betaSymMeasure) *
        betaExamplePartition.len i ^ (s - 1) = 1) :
    s ∈ Ioo (1.560 : ℝ) 1.562 := by
  rw [sum_integral_baseRatio_mul_len_rpow_betaSym] at hs
  exact ⟨by by_contra! hle; exact (one_lt_betaSym_dim_lhs_of_le hle).ne' hs,
    by by_contra! hge; exact (betaSym_dim_lhs_lt_one_of_ge hge).ne hs⟩

/-! ### Uniform partition and i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ model -/

/-- `unitLebesgue` coincides with the canonical `Uniform(0, 1)` measure
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem unitLebesgue_eq_uniformMeasure :
    unitLebesgue = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    restrict_Ioc_eq_restrict_Icc, unitLebesgue_def]

/-- Uniform probability measure on $Icc (0 : \mathbb{R})\, 1$, realized as the pushforward of
`TauCeti.Probability.uniformMeasure 0 1` along `clampUnit`. -/
noncomputable def unitUniformLaw : Measure (Icc (0 : ℝ) 1) :=
  (TauCeti.Probability.uniformMeasure 0 1).map clampUnit

theorem unitUniformLaw_def :
    unitUniformLaw = (TauCeti.Probability.uniformMeasure 0 1).map clampUnit := rfl

/-- `unitUniformLaw` is a probability measure. -/
instance instIsProbabilityMeasureUnitUniformLaw : IsProbabilityMeasure unitUniformLaw := by
  rw [unitUniformLaw_def]; infer_instance

/-- Pushing `unitUniformLaw` forward to $\mathbb{R}$ via `Subtype.val` recovers
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_coe_unitUniformLaw :
    unitUniformLaw.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [unitUniformLaw_def, ← unitLebesgue_eq_uniformMeasure,
    Measure.map_map measurable_subtype_coe measurable_clampUnit]
  have hae : (Subtype.val ∘ clampUnit : ℝ → ℝ) =ᵐ[unitLebesgue] id := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using coe_clampUnit_of_mem hx
  rw [Measure.map_congr hae, Measure.map_id]

/-- Product law $\mathrm{Uniform}([0, 1])^{\otimes (m - 1)}$ on $\mathrm{Fin}\, (m - 1) \to
[0, 1]$. -/
noncomputable def iidUniformSingleLaw (m : ℕ) : Measure (Fin (m - 1) → Icc (0 : ℝ) 1) :=
  Measure.pi fun _ : Fin (m - 1) ↦ unitUniformLaw

theorem iidUniformSingleLaw_def (m : ℕ) :
    iidUniformSingleLaw m = Measure.pi fun _ : Fin (m - 1) ↦ unitUniformLaw := rfl

/-- `iidUniformSingleLaw m` is a probability measure. -/
instance instIsProbabilityMeasureIidUniformSingleLaw (m : ℕ) :
    IsProbabilityMeasure (iidUniformSingleLaw m) := by rw [iidUniformSingleLaw_def]; infer_instance

/-- Infinite-tree product measure on `TreeSampleSpace m` with i.i.d.
$\mathrm{Uniform}([0, 1])^{m-1}$ vertex-height vectors. -/
noncomputable def iidUniformMeasure (m : ℕ) : Measure (TreeSampleSpace m) :=
  treeMeasure (iidUniformSingleLaw m)

theorem iidUniformMeasure_def (m : ℕ) :
    iidUniformMeasure m = treeMeasure (iidUniformSingleLaw m) := rfl

/-- `iidUniformMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureIidUniformMeasure (m : ℕ) :
    IsProbabilityMeasure (iidUniformMeasure m) := by rw [iidUniformMeasure_def]; infer_instance

/-- Canonical coordinate family $Y_w(\theta, j)$ on `TreeSampleSpace m` for the i.i.d. uniform
model. -/
def iidUniformCoord (m : ℕ) : List (Fin m) → TreeSampleSpace m → Fin (m - 1) → ℝ := treeCoord m

theorem iidUniformCoord_def (m : ℕ) : iidUniformCoord m = treeCoord m := rfl

private lemma map_eval_iidUniformSingleLaw {m : ℕ} (j : Fin (m - 1)) :
    (iidUniformSingleLaw m).map (fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ (v j : ℝ)) =
      unitLebesgue := by
  have hcomp : (fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ (v j : ℝ)) =
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ Function.eval j := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply j),
    iidUniformSingleLaw_def, Measure.pi_map_eval]
  simp [map_coe_unitUniformLaw, unitLebesgue_eq_uniformMeasure]

private lemma map_pair_iidUniformSingleLaw {m : ℕ} {j k : Fin (m - 1)} (hjk : j ≠ k) :
    (iidUniformSingleLaw m).map
        (fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ ((v j : ℝ), (v k : ℝ))) =
      unitLebesgue.prod unitLebesgue := by
  have hind : iIndepFun (fun (l : Fin (m - 1)) (v : Fin (m - 1) → Icc (0 : ℝ) 1) ↦ (v l : ℝ))
      (iidUniformSingleLaw m) := by
    rw [iidUniformSingleLaw_def]; exact iIndepFun_pi fun _ ↦ measurable_subtype_coe.aemeasurable
  have hpair := (hind.indepFun hjk).map_prod_eq_prod_map_map
    (measurable_subtype_coe.comp (measurable_pi_apply j)).aemeasurable
    (measurable_subtype_coe.comp (measurable_pi_apply k)).aemeasurable
  change (iidUniformSingleLaw m).map (fun v ↦ ((v j : ℝ), (v k : ℝ))) =
    ((iidUniformSingleLaw m).map fun v ↦ (v j : ℝ)).prod
      ((iidUniformSingleLaw m).map fun v ↦ (v k : ℝ)) at hpair
  rw [map_eval_iidUniformSingleLaw j, map_eval_iidUniformSingleLaw k] at hpair; exact hpair

private lemma identDistrib_coord_iidUniform {m : ℕ} (j : Fin (m - 1)) :
    IdentDistrib (fun θ : TreeSampleSpace m ↦ (θ [] j : ℝ)) id
      (iidUniformMeasure m) unitLebesgue where
  aemeasurable_fst :=
    (show Measurable fun θ : TreeSampleSpace m ↦ (θ [] j : ℝ) from
      (measurable_pi_apply j).comp (measurable_treeCoord m [])).aemeasurable
  aemeasurable_snd := aemeasurable_id
  map_eq := by
    rw [iidUniformMeasure_def, Measure.map_id]
    exact ((identDistrib_eval_nil_treeMeasure (iidUniformSingleLaw m)).comp
      (measurable_subtype_coe.comp (measurable_pi_apply j))).map_eq.trans
      (map_eval_iidUniformSingleLaw j)

private lemma identDistrib_pair_iidUniform {m : ℕ} {j k : Fin (m - 1)} (hjk : j ≠ k) :
    IdentDistrib (fun θ : TreeSampleSpace m ↦ ((θ [] j : ℝ), (θ [] k : ℝ))) id
      (iidUniformMeasure m) (unitLebesgue.prod unitLebesgue) where
  aemeasurable_fst :=
    (show Measurable fun θ : TreeSampleSpace m ↦ ((θ [] j : ℝ), (θ [] k : ℝ)) from
      ((measurable_pi_apply j).comp (measurable_treeCoord m [])).prodMk
        ((measurable_pi_apply k).comp (measurable_treeCoord m []))).aemeasurable
  aemeasurable_snd := aemeasurable_id
  map_eq := by
    rw [iidUniformMeasure_def, Measure.map_id]
    exact ((identDistrib_eval_nil_treeMeasure (iidUniformSingleLaw m)).comp
      ((measurable_subtype_coe.comp (measurable_pi_apply j)).prodMk
        (measurable_subtype_coe.comp (measurable_pi_apply k)))).map_eq.trans
      (map_pair_iidUniformSingleLaw hjk)

private lemma integral_coord_iidUniform {m : ℕ} (j : Fin (m - 1)) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ θ, g (θ [] j : ℝ) ∂iidUniformMeasure m = ∫ x in (0 : ℝ)..1, g x :=
  ((identDistrib_coord_iidUniform j).comp hg).integral_eq.trans
    (integral_unitLebesgue_eq_intervalIntegral g)

private lemma integral_pair_iidUniform {m : ℕ} {j k : Fin (m - 1)} (hjk : j ≠ k) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) :
    ∫ θ, g ((θ [] j : ℝ), (θ [] k : ℝ)) ∂iidUniformMeasure m =
      ∫ p, g p ∂unitLebesgue.prod unitLebesgue :=
  ((identDistrib_pair_iidUniform hjk).comp hg).integral_eq

private lemma integrable_coord_iidUniform_iff {m : ℕ} (j : Fin (m - 1)) {g : ℝ → ℝ}
    (hg : Measurable g) :
    Integrable (fun θ ↦ g (θ [] j : ℝ)) (iidUniformMeasure m) ↔
      IntervalIntegrable g volume 0 1 :=
  ((identDistrib_coord_iidUniform j).comp hg).integrable_iff.trans integrable_unitLebesgue_iff

private lemma integrable_pair_iidUniform_iff {m : ℕ} {j k : Fin (m - 1)} (hjk : j ≠ k)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun θ ↦ g ((θ [] j : ℝ), (θ [] k : ℝ))) (iidUniformMeasure m) ↔
      Integrable g (unitLebesgue.prod unitLebesgue) :=
  ((identDistrib_pair_iidUniform hjk).comp hg).integrable_iff

private lemma unitLebesgue_prod_sub_eq_zero (c : ℝ) :
    (unitLebesgue.prod unitLebesgue) {p : ℝ × ℝ | p.2 - p.1 = c} = 0 := by
  have hmset : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = c} :=
    (measurable_snd.sub measurable_fst) (measurableSet_singleton c)
  rw [Measure.prod_apply hmset, lintegral_eq_zero_iff (measurable_measure_prodMk_left hmset)]
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only [Pi.zero_apply]
  have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = c} = {x + c} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, unitLebesgue_singleton_eq_zero]

private lemma iidUniformSingleLaw_vecSignedRatio_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (c : ℝ) :
    iidUniformSingleLaw m {v | vecSignedRatio m v i = c} = 0 := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi_eq]
    let f : (Fin (m - 1) → Icc (0 : ℝ) 1) → ℝ := fun v ↦ (v ⟨0, by omega⟩ : ℝ)
    have hf : Measurable f := measurable_subtype_coe.comp (measurable_pi_apply _)
    have hpre : {v : Fin (m - 1) → Icc (0 : ℝ) 1 | vecSignedRatio m v ⟨0, by omega⟩ = c} =
        f ⁻¹' {c} := by ext v; simp [vecSignedRatio_zero hm v, f]
    rw [hpre, ← Measure.map_apply hf (measurableSet_singleton c), map_eval_iidUniformSingleLaw,
      unitLebesgue_singleton_eq_zero]
  · rcases eq_or_ne i.1 (m - 1) with hil | hil
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hil; rw [hi_eq]
      let f : (Fin (m - 1) → Icc (0 : ℝ) 1) → ℝ := fun v ↦ (v ⟨m - 2, by omega⟩ : ℝ)
      have hf : Measurable f := measurable_subtype_coe.comp (measurable_pi_apply _)
      have hpre : {v : Fin (m - 1) → Icc (0 : ℝ) 1 | vecSignedRatio m v ⟨m - 1, by omega⟩ = c} =
          f ⁻¹' {x : ℝ | 1 - x = c} := by ext v; simp [vecSignedRatio_last hm v, f]
      have hmset : MeasurableSet {x : ℝ | 1 - x = c} :=
        (by fun_prop : Measurable fun x : ℝ ↦ 1 - x) (measurableSet_singleton c)
      rw [hpre, ← Measure.map_apply hf hmset, map_eval_iidUniformSingleLaw]
      exact unitLebesgue_subset_singleton_eq_zero (a := 1 - c)
        fun x ⟨hx, _⟩ ↦ mem_singleton_iff.mpr (by simp only [mem_ofPred_eq] at hx; linarith)
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi_lt : i.1 + 1 < m := by omega
      let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
      let k : Fin (m - 1) := ⟨i.1, by omega⟩
      have hjk : j ≠ k := by intro h; have hv := congrArg Fin.val h; dsimp [j, k] at hv; omega
      let g : (Fin (m - 1) → Icc (0 : ℝ) 1) → ℝ × ℝ := fun v ↦ ((v j : ℝ), (v k : ℝ))
      have hg : Measurable g := (measurable_subtype_coe.comp (measurable_pi_apply j)).prodMk
        (measurable_subtype_coe.comp (measurable_pi_apply k))
      have hpre : {v : Fin (m - 1) → Icc (0 : ℝ) 1 | vecSignedRatio m v i = c} =
          g ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = c} := by
        ext v; simp [vecSignedRatio_interior hi_pos hi_lt v, g, j, k]
      have hmset : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = c} :=
        (measurable_snd.sub measurable_fst) (measurableSet_singleton c)
      rw [hpre, ← Measure.map_apply hg hmset, map_pair_iidUniformSingleLaw hjk,
        unitLebesgue_prod_sub_eq_zero]

/-- For $m \ge 2$, the i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ model on `uniformPartition m hm`
satisfies `IsStatSelfAffine`. -/
theorem isStatSelfAffine_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    IsStatSelfAffine (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) := by
  rw [iidUniformMeasure_def, iidUniformCoord_def]
  refine isStatSelfAffine_treeMeasure (uniformPartition m hm) (iidUniformSingleLaw m) ?_
    fun i _ ↦ ?_
  · intro j
    let f : (Fin (m - 1) → Icc (0 : ℝ) 1) → ℝ := fun v ↦ (v j : ℝ)
    have hf : Measurable f := measurable_subtype_coe.comp (measurable_pi_apply j)
    have hmset : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
      (measurableSet_singleton 0).union (measurableSet_singleton 1)
    change (iidUniformSingleLaw m) (f ⁻¹' {x | x = 0 ∨ x = 1}) = 0
    rw [← Measure.map_apply hf hmset, map_eval_iidUniformSingleLaw j]
    exact unitLebesgue_subset_pair_eq_zero (a := 0) (b := 1) fun x ⟨hx, _⟩ ↦
      hx.elim Or.inl fun h1 ↦ Or.inr (mem_singleton_iff.mpr h1)
  · change (iidUniformSingleLaw m)
      {v | vecSignedRatio m v i = (uniformPartition m hm).len i} < 1
    rw [iidUniformSingleLaw_vecSignedRatio_eq hm]; exact zero_lt_one

/-- Under `iidUniformMeasure m` ($m \ge 2$), every base vertical ratio $a_i$ is almost surely
strictly positive. -/
theorem ae_pos_baseRatio_iidUniform {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ∀ᵐ θ ∂iidUniformMeasure m, 0 < baseRatio (iidUniformCoord m) i θ := by
  have hmset : MeasurableSet {v : Fin (m - 1) → Icc (0 : ℝ) 1 | vecSignedRatio m v i = 0} :=
    measurable_vecSignedRatio m i (measurableSet_singleton 0)
  rw [ae_iff]
  have hpre : {θ : TreeSampleSpace m | ¬ 0 < baseRatio (iidUniformCoord m) i θ} =
      (fun θ : TreeSampleSpace m ↦ θ []) ⁻¹' {v | vecSignedRatio m v i = 0} := by
    ext θ; simp [iidUniformCoord_def, vecRatio_def]
  rw [hpre, iidUniformMeasure_def,
    (identDistrib_eval_nil_treeMeasure (iidUniformSingleLaw m)).measure_mem_eq hmset,
    preimage_id, iidUniformSingleLaw_vecSignedRatio_eq hm]

private lemma integral_log_abs_sub_unitLebesgue (x : ℝ) :
    ∫ y, Real.log |y - x| ∂unitLebesgue =
      (1 - x) * Real.log (1 - x) + x * Real.log x - 1 := by
  rw [integral_unitLebesgue_eq_intervalIntegral]; simp_rw [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_right Real.log x, integral_log, zero_sub,
    Real.log_neg_eq_log]; ring

private lemma integrable_log_abs_sub_prod_unitLebesgue :
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.2 - p.1|) (unitLebesgue.prod unitLebesgue) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ Real.log |p.2 - p.1| := by fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · rw [integrable_unitLebesgue_iff]
    simpa [Real.log_abs] using
      (intervalIntegral.intervalIntegrable_log' (a := -x) (b := 1 - x)).comp_sub_right x
  · have hnorm_eq : (fun x : ℝ ↦ ∫ y, ‖Real.log |y - x|‖ ∂unitLebesgue) =ᵐ[unitLebesgue]
        fun x : ℝ ↦ 1 - (1 - x) * Real.log (1 - x) - x * Real.log x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hy_congr : (fun y : ℝ ↦ ‖Real.log |y - x|‖) =ᵐ[unitLebesgue]
          fun y : ℝ ↦ -Real.log |y - x| := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        have habs_le : |y - x| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
        have hlog_nonpos : Real.log |y - x| ≤ 0 := by
          rcases eq_or_lt_of_le (abs_nonneg (y - x)) with h0 | hpos
          · rw [← h0, Real.log_zero]
          · exact Real.log_nonpos hpos.le habs_le
        rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
      rw [integral_congr_ae hy_congr, integral_neg, integral_log_abs_sub_unitLebesgue]; ring
    refine Integrable.congr ?_ hnorm_eq.symm
    exact integrable_unitLebesgue_iff.mpr
      (((continuous_const.sub (Real.continuous_mul_log.comp
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - x))).sub
        Real.continuous_mul_log).intervalIntegrable 0 1)

/-- Under `iidUniformMeasure m` ($m \ge 2$), $\log a_i$ is integrable for every $i \in
\mathrm{Fin}\, m$. -/
theorem integrable_log_baseRatio_iidUniform {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    Integrable (fun θ ↦ Real.log (baseRatio (iidUniformCoord m) i θ)) (iidUniformMeasure m) := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, iidUniformCoord_def]
    simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_zero hm]
    exact (integrable_coord_iidUniform_iff (m := m) ⟨0, by omega⟩
      (g := fun x ↦ Real.log |x|) (by fun_prop)).mpr
      (by simpa only [Real.log_abs] using
        (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)))
  · rcases eq_or_ne i.1 (m - 1) with hil | hil
    · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hil
      rw [hi_eq, iidUniformCoord_def]
      simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_last hm]
      exact (integrable_coord_iidUniform_iff (m := m) ⟨m - 2, by omega⟩
        (g := fun x ↦ Real.log |1 - x|) (by fun_prop)).mpr
        (by simpa only [Real.log_abs, sub_self, sub_zero] using
          ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm)
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi_lt : i.1 + 1 < m := by omega
      let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
      let k : Fin (m - 1) := ⟨i.1, by omega⟩
      have hjk : j ≠ k := by intro h; have hv := congrArg Fin.val h; dsimp [j, k] at hv; omega
      rw [iidUniformCoord_def]
      simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_interior hi_pos hi_lt]
      exact (integrable_pair_iidUniform_iff hjk
        (g := fun p ↦ Real.log |p.2 - p.1|) (by fun_prop)).mpr
        integrable_log_abs_sub_prod_unitLebesgue

/-- First boundary moment $\mathbb{E}[a_0] = 1 / 2$ in the i.i.d. uniform model ($m \ge 2$). -/
theorem integral_baseRatio_iidUniform_zero {m : ℕ} (hm : 2 ≤ m) :
    ∫ θ, baseRatio (iidUniformCoord m) ⟨0, by omega⟩ θ ∂iidUniformMeasure m = 1 / 2 := by
  rw [iidUniformCoord_def]; simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_zero hm]
  rw [integral_coord_iidUniform ⟨0, by omega⟩ (g := abs) (by fun_prop)]
  have hc : EqOn (abs : ℝ → ℝ) (fun x ↦ x) (uIcc 0 1) := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; exact abs_of_nonneg hx.1
  rw [intervalIntegral.integral_congr hc, integral_id]; norm_num

/-- Last boundary moment $\mathbb{E}[a_{m-1}] = 1 / 2$ in the i.i.d. uniform model ($m \ge 2$). -/
theorem integral_baseRatio_iidUniform_last {m : ℕ} (hm : 2 ≤ m) :
    ∫ θ, baseRatio (iidUniformCoord m) ⟨m - 1, by omega⟩ θ ∂iidUniformMeasure m = 1 / 2 := by
  rw [iidUniformCoord_def]; simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_last hm]
  rw [integral_coord_iidUniform ⟨m - 2, by omega⟩ (g := fun x ↦ |1 - x|) (by fun_prop)]
  have hc : EqOn (fun x : ℝ ↦ |1 - x|) (fun x : ℝ ↦ 1 - x) (uIcc 0 1) := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; exact abs_of_nonneg (sub_nonneg.mpr hx.2)
  rw [intervalIntegral.integral_congr hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x - x ^ 2 / 2)
      (fun x _ ↦ ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

/-- Interior moment $\mathbb{E}[a_i] = \int_0^1 \int_0^1 |x - y|\, dx\, dy = 1 / 3$ for
$0 < i < m - 1$ in the i.i.d. uniform model. -/
theorem integral_baseRatio_iidUniform_interior {m : ℕ} {i : Fin m}
    (hi0 : 0 < i.1) (hil : i.1 + 1 < m) :
    ∫ θ, baseRatio (iidUniformCoord m) i θ ∂iidUniformMeasure m = 1 / 3 := by
  let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
  let k : Fin (m - 1) := ⟨i.1, by omega⟩
  have hjk : j ≠ k := by intro h; have hv := congrArg Fin.val h; dsimp [j, k] at hv; omega
  have hint_id : Integrable (id : ℝ → ℝ) unitLebesgue :=
    integrable_unitLebesgue_iff.mpr (continuous_id.intervalIntegrable 0 1)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.2 - p.1|) (unitLebesgue.prod unitLebesgue) :=
    ((hint_id.comp_snd unitLebesgue).sub (hint_id.comp_fst unitLebesgue)).norm
  rw [iidUniformCoord_def]
  simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_interior hi0 hil]
  rw [integral_pair_iidUniform hjk (g := fun p ↦ |p.2 - p.1|) (by fun_prop),
    integral_prod _ hint_prod]
  have hinner : (fun x : ℝ ↦ ∫ y, |y - x| ∂unitLebesgue) =ᵐ[unitLebesgue]
      fun x : ℝ ↦ x ^ 2 - x + 1 / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [integral_unitLebesgue_eq_intervalIntegral,
      ← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) 0 x)
        (Continuous.intervalIntegrable (by fun_prop) x 1)]
    have hc1 : EqOn (fun y : ℝ ↦ |y - x|) (fun y : ℝ ↦ x - y) (uIcc 0 x) := fun y hy ↦ by
      rw [uIcc_of_le hx.1] at hy; exact (abs_of_nonpos (sub_nonpos.mpr hy.2)).trans (neg_sub y x)
    have hc2 : EqOn (fun y : ℝ ↦ |y - x|) (fun y : ℝ ↦ y - x) (uIcc x 1) := fun y hy ↦ by
      rw [uIcc_of_le hx.2] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.1)
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ x * y - y ^ 2 / 2)
        (fun y _ ↦ (((hasDerivAt_id' y).const_mul x).sub
          ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 x),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ y ^ 2 / 2 - x * y)
        (fun y _ ↦ (((hasDerivAt_pow 2 y).div_const 2).sub
          ((hasDerivAt_id' y).const_mul x)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) x 1)]; ring
  rw [integral_congr_ae hinner, integral_unitLebesgue_eq_intervalIntegral,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 3 / 3 - x ^ 2 / 2 + x / 2)
      (fun x _ ↦ ((((hasDerivAt_pow 3 x).div_const 3).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_id' x).div_const 2)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

private lemma sum_fin_split_ends {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℝ) {c : ℝ}
    (h_int : ∀ i : Fin m, 0 < i.1 → i.1 + 1 < m → f i = c) :
    ∑ i : Fin m, f i = f ⟨0, by omega⟩ + f ⟨m - 1, by omega⟩ + ((m : ℝ) - 2) * c := by
  let i0 : Fin m := ⟨0, by omega⟩
  let il : Fin m := ⟨m - 1, by omega⟩
  have hne : i0 ≠ il := by intro h; have hv := congrArg Fin.val h; dsimp [i0, il] at hv; omega
  have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin m)).erase il :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i0⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il), ← Finset.add_sum_erase _ _ hi0_mem]
  have hconst : ∀ i ∈ ((Finset.univ : Finset (Fin m)).erase il).erase i0, f i = c := fun i hi ↦ by
    have h1 := (Finset.mem_erase.mp hi).1
    have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    exact h_int i (Nat.pos_of_ne_zero fun hz ↦ h1 (Fin.ext hz))
      (by have : i.1 ≠ m - 1 := fun hl ↦ h2 (Fin.ext hl); omega)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_erase_of_mem hi0_mem, Finset.card_erase_of_mem (Finset.mem_univ il),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm, Nat.cast_ofNat]; ring

/-- Sum of base-ratio expectations $\sum_{i=0}^{m-1} \mathbb{E}[a_i] = (m + 1) / 3$ in the i.i.d.
uniform model ($m \ge 2$). -/
theorem sum_integral_baseRatio_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    (∑ i : Fin m, ∫ θ, baseRatio (iidUniformCoord m) i θ ∂iidUniformMeasure m) =
      ((m : ℝ) + 1) / 3 := by
  rw [sum_fin_split_ends hm (fun i ↦ ∫ θ, baseRatio (iidUniformCoord m) i θ ∂iidUniformMeasure m)
      (fun _ hi0 hil ↦ integral_baseRatio_iidUniform_interior hi0 hil),
    integral_baseRatio_iidUniform_zero hm, integral_baseRatio_iidUniform_last hm]; ring

/-- Evaluation of $\sum_{i=0}^{m-1} \mathbb{E}[a_i]\, l_i^{s-1} = m^{1-s} \frac{m + 1}{3}$ for the
uniform partition and i.i.d. uniform model ($m \ge 2$). -/
theorem sum_integral_baseRatio_mul_len_rpow_iidUniform {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    (∑ i : Fin m,
      (∫ θ, baseRatio (iidUniformCoord m) i θ ∂iidUniformMeasure m) *
        (uniformPartition m hm).len i ^ (s - 1)) =
      (m : ℝ) ^ (1 - s) * (((m : ℝ) + 1) / 3) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hrpow : ∀ i : Fin m, (uniformPartition m hm).len i ^ (s - 1) = (m : ℝ) ^ (1 - s) :=
    fun i ↦ by
      rw [uniformPartition_len, one_div, Real.inv_rpow hm_nonneg, ← Real.rpow_neg hm_nonneg,
        neg_sub]
  simp_rw [hrpow, ← Finset.sum_mul, sum_integral_baseRatio_iidUniform hm, mul_comm]

/-- Closed-form root verification: $s = 1 + \frac{\log(m + 1) - \log 3}{\log m}$ satisfies
$\sum_{i=0}^{m-1} \mathbb{E}[a_i]\, l_i^{s-1} = 1$ in the i.i.d. uniform model ($m \ge 2$). -/
theorem sum_integral_baseRatio_mul_len_rpow_iidUniform_eq_one {m : ℕ} (hm : 2 ≤ m) :
    (∑ i : Fin m,
      (∫ θ, baseRatio (iidUniformCoord m) i θ ∂iidUniformMeasure m) *
        (uniformPartition m hm).len i ^
          ((1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) - 1)) = 1 := by
  rw [sum_integral_baseRatio_mul_len_rpow_iidUniform]
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hm_gt1
  have hlog_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_gt1).ne'
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hexp_arg : Real.log (m : ℝ) *
      (1 - (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ))) =
      Real.log (3 / ((m : ℝ) + 1)) := by
    rw [Real.log_div (by norm_num) hm1_pos.ne']; field_simp [hlog_ne]; ring
  rw [Real.rpow_def_of_pos hm_pos, hexp_arg, Real.exp_log (div_pos (by norm_num) hm1_pos)]
  field_simp [hm1_pos.ne']

/-- First boundary logarithmic moment $\mathbb{E}[\log a_0] = -1$ in the i.i.d. uniform model
($m \ge 2$). -/
theorem integral_log_baseRatio_iidUniform_zero {m : ℕ} (hm : 2 ≤ m) :
    ∫ θ, Real.log (baseRatio (iidUniformCoord m) ⟨0, by omega⟩ θ) ∂iidUniformMeasure m = -1 := by
  rw [iidUniformCoord_def]; simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_zero hm]
  rw [integral_coord_iidUniform ⟨0, by omega⟩ (g := fun x ↦ Real.log |x|) (by fun_prop)]
  simp_rw [Real.log_abs]; rw [integral_log]; simp

/-- Last boundary logarithmic moment $\mathbb{E}[\log a_{m-1}] = -1$ in the i.i.d. uniform model
($m \ge 2$). -/
theorem integral_log_baseRatio_iidUniform_last {m : ℕ} (hm : 2 ≤ m) :
    ∫ θ, Real.log (baseRatio (iidUniformCoord m) ⟨m - 1, by omega⟩ θ) ∂iidUniformMeasure m =
      -1 := by
  rw [iidUniformCoord_def]; simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_last hm]
  rw [integral_coord_iidUniform ⟨m - 2, by omega⟩ (g := fun x ↦ Real.log |1 - x|) (by fun_prop)]
  simp_rw [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_left Real.log 1, sub_self, sub_zero, integral_log]; simp

/-- Interior logarithmic moment $\mathbb{E}[\log a_i] = \int_0^1 \int_0^1 \log |x - y|\, dx\, dy =
-3 / 2$ for $0 < i < m - 1$ in the i.i.d. uniform model. -/
theorem integral_log_baseRatio_iidUniform_interior {m : ℕ} {i : Fin m}
    (hi0 : 0 < i.1) (hil : i.1 + 1 < m) :
    ∫ θ, Real.log (baseRatio (iidUniformCoord m) i θ) ∂iidUniformMeasure m = -3 / 2 := by
  let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
  let k : Fin (m - 1) := ⟨i.1, by omega⟩
  have hjk : j ≠ k := by intro h; have hv := congrArg Fin.val h; dsimp [j, k] at hv; omega
  rw [iidUniformCoord_def]
  simp_rw [baseRatio_treeCoord, vecRatio_def, vecSignedRatio_interior hi0 hil]
  rw [integral_pair_iidUniform hjk (g := fun p ↦ Real.log |p.2 - p.1|) (by fun_prop),
    integral_prod _ integrable_log_abs_sub_prod_unitLebesgue]
  simp_rw [integral_log_abs_sub_unitLebesgue, integral_unitLebesgue_eq_intervalIntegral]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) volume 0 1 :=
    (Real.continuous_mul_log.comp (by fun_prop)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x * Real.log x) volume 0 1 :=
    Real.continuous_mul_log.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (h1.add h2) intervalIntegrable_const,
    intervalIntegral.integral_add h1 h2]
  have h1_eq : ∫ x in (0 : ℝ)..1, (1 - x) * Real.log (1 - x) = -1 / 4 := by
    simpa only [sub_self, sub_zero, integral_zero_one_mul_log] using
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u * Real.log u) (1 : ℝ) (a := 0) (b := 1)
  rw [h1_eq, integral_zero_one_mul_log, intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Exact Lyapunov sum $\varphi_m = \frac{2m \log m - 3m + 2}{2m}$ for the uniform partition and
i.i.d. uniform model ($m \ge 2$). -/
theorem sum_len_mul_log_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    (∑ i : Fin m,
      (uniformPartition m hm).len i *
        ((∫ θ, Real.log (baseRatio (iidUniformCoord m) i θ) ∂iidUniformMeasure m) -
          Real.log ((uniformPartition m hm).len i))) =
      (2 * (m : ℝ) * Real.log (m : ℝ) - 3 * (m : ℝ) + 2) / (2 * (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_fin_split_ends hm
      (fun i ↦ (uniformPartition m hm).len i *
        ((∫ θ, Real.log (baseRatio (iidUniformCoord m) i θ) ∂iidUniformMeasure m) -
          Real.log ((uniformPartition m hm).len i)))
      (c := (1 / (m : ℝ)) * (-3 / 2 - Real.log (1 / (m : ℝ))))
      (fun i hi0 hil ↦ by
        rw [uniformPartition_len, integral_log_baseRatio_iidUniform_interior hi0 hil])]
  simp only [uniformPartition_len, integral_log_baseRatio_iidUniform_zero hm,
    integral_log_baseRatio_iidUniform_last hm, one_div, Real.log_inv]
  field_simp [hm_ne]; ring

/-- For $m \in \{2, 3\}$, the Lyapunov sum $\varphi_m$ of the i.i.d. uniform model is strictly
negative. -/
theorem sum_len_mul_log_iidUniform_neg {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    (∑ i : Fin m,
      (uniformPartition m hm2).len i *
        ((∫ θ, Real.log (baseRatio (iidUniformCoord m) i θ) ∂iidUniformMeasure m) -
          Real.log ((uniformPartition m hm2).len i))) < 0 := by
  rw [sum_len_mul_log_iidUniform hm2]
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  refine div_neg_of_neg_of_pos ?_ hm_pos
  interval_cases m
  · norm_num; linarith [Real.log_two_lt_d9]
  · norm_num; linarith [Real.log_three_lt_d9]

/-- For every $m \ge 4$, the Lyapunov sum $\varphi_m$ of the i.i.d. uniform model is strictly
positive. -/
theorem sum_len_mul_log_iidUniform_pos {m : ℕ} (hm4 : 4 ≤ m) :
    0 < ∑ i : Fin m,
      (uniformPartition m (by omega)).len i *
        ((∫ θ, Real.log (baseRatio (iidUniformCoord m) i θ) ∂iidUniformMeasure m) -
          Real.log ((uniformPartition m (by omega)).len i)) := by
  rw [sum_len_mul_log_iidUniform (by omega)]
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  refine div_pos ?_ hm_pos
  rcases eq_or_lt_of_le hm4 with rfl | hm5
  · norm_num [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  · have hm5r : (5 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm5
    have hlog_ge : Real.log 5 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm5r
    nlinarith [Real.log_five_gt_d9]

/-! ### General two-atom discrete law builder -/

/-- Discrete two-atom measure $p\, \delta_{v_1} + (1 - p)\, \delta_{v_2}$ on
$\mathrm{Fin}\, (m - 1) \to [0, 1]$. -/
noncomputable def twoAtomSingleLaw {m : ℕ} (p : ℝ) (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) :
    Measure (Fin (m - 1) → Icc (0 : ℝ) 1) :=
  ENNReal.ofReal p • Measure.dirac v₁ + ENNReal.ofReal (1 - p) • Measure.dirac v₂

theorem twoAtomSingleLaw_def {m : ℕ} (p : ℝ) (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) :
    twoAtomSingleLaw p v₁ v₂ =
      ENNReal.ofReal p • Measure.dirac v₁ + ENNReal.ofReal (1 - p) • Measure.dirac v₂ := rfl

/-- Evaluation of `twoAtomSingleLaw p v₁ v₂` on a measurable set $s$. -/
theorem twoAtomSingleLaw_apply {m : ℕ} (p : ℝ) (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1)
    {s : Set (Fin (m - 1) → Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    twoAtomSingleLaw p v₁ v₂ s =
      ENNReal.ofReal p * s.indicator (fun _ ↦ 1) v₁ +
        ENNReal.ofReal (1 - p) * s.indicator (fun _ ↦ 1) v₂ := by
  simp only [twoAtomSingleLaw_def, add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  rfl

/-- For $0 \le p \le 1$, `twoAtomSingleLaw p v₁ v₂` is a probability measure. -/
theorem isProbabilityMeasure_twoAtomSingleLaw {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoAtomSingleLaw p v₁ v₂) where
  measure_univ := by
    rw [twoAtomSingleLaw_apply p v₁ v₂ MeasurableSet.univ, indicator_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Lower bound `(twoAtomSingleLaw p v₁ v₂) {v₁} ≥ ENNReal.ofReal p`. -/
theorem le_twoAtomSingleLaw_singleton_left {m : ℕ} (p : ℝ)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) :
    ENNReal.ofReal p ≤ twoAtomSingleLaw p v₁ v₂ {v₁} := by
  rw [twoAtomSingleLaw_apply p v₁ v₂ (measurableSet_singleton v₁),
    indicator_of_mem (mem_singleton v₁), mul_one]; exact le_self_add

/-- Lower bound `(twoAtomSingleLaw p v₁ v₂) {v₂} ≥ ENNReal.ofReal (1 - p)`. -/
theorem le_twoAtomSingleLaw_singleton_right {m : ℕ} (p : ℝ)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - p) ≤ twoAtomSingleLaw p v₁ v₂ {v₂} := by
  rw [twoAtomSingleLaw_apply p v₁ v₂ (measurableSet_singleton v₂),
    indicator_of_mem (mem_singleton v₂), mul_one]; exact le_add_self

/-- When $0 \le p \le 1$ and both atoms $v_1, v_2$ have all coordinates strictly inside $(0, 1)$,
`treeMeasure (twoAtomSingleLaw p v₁ v₂)` satisfies `IsStatSelfAffineProcess`. -/
theorem isStatSelfAffineProcess_twoAtom {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1}
    (hv : ∀ j : Fin (m - 1), (v₁ j : ℝ) ∈ Ioo 0 1 ∧ (v₂ j : ℝ) ∈ Ioo 0 1) :
    IsStatSelfAffineProcess (treeMeasure (twoAtomSingleLaw p v₁ v₂)) (treeCoord m) := by
  have hprob : IsProbabilityMeasure (twoAtomSingleLaw p v₁ v₂) :=
    isProbabilityMeasure_twoAtomSingleLaw hp0 hp1 v₁ v₂
  refine isStatSelfAffineProcess_treeMeasure (twoAtomSingleLaw p v₁ v₂) fun j ↦ ?_
  have hmset : MeasurableSet {v : Fin (m - 1) → Icc (0 : ℝ) 1 | (v j : ℝ) = 0 ∨ (v j : ℝ) = 1} :=
    ((measurable_subtype_coe.comp (measurable_pi_apply j)) (measurableSet_singleton 0)).union
      ((measurable_subtype_coe.comp (measurable_pi_apply j)) (measurableSet_singleton 1))
  have hv1 : v₁ ∉ {v : Fin (m - 1) → Icc (0 : ℝ) 1 | (v j : ℝ) = 0 ∨ (v j : ℝ) = 1} :=
    fun h ↦ h.elim (hv j).1.1.ne' (hv j).1.2.ne
  have hv2 : v₂ ∉ {v : Fin (m - 1) → Icc (0 : ℝ) 1 | (v j : ℝ) = 0 ∨ (v j : ℝ) = 1} :=
    fun h ↦ h.elim (hv j).2.1.ne' (hv j).2.2.ne
  rw [twoAtomSingleLaw_apply p v₁ v₂ hmset, indicator_of_notMem hv1, indicator_of_notMem hv2,
    mul_zero, mul_zero, add_zero]

private lemma ofReal_mul_indicator_lt_one {α : Type*} {q : ℝ} (hq : q < 1) (S : Set α) (v : α) :
    ENNReal.ofReal q * S.indicator (fun _ ↦ 1) v < 1 := by
  have hle : S.indicator (fun _ ↦ (1 : ℝ≥0∞)) v ≤ 1 := by by_cases hmem : v ∈ S <;> simp [hmem]
  calc ENNReal.ofReal q * S.indicator (fun _ ↦ 1) v
      ≤ ENNReal.ofReal q * 1 := mul_le_mul_right hle _
    _ = ENNReal.ofReal q := mul_one _
    _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq
    _ = 1 := ENNReal.ofReal_one

/-- Full `IsStatSelfAffine` constructor for `treeMeasure (twoAtomSingleLaw p v₁ v₂)` when
$0 < p < 1$, both atoms lie in $(0, 1)^{m-1}$, and for each $i \ge 1$ at least one atom avoids the
diagonal slope $l_i$. -/
theorem isStatSelfAffine_twoAtom {m : ℕ} (P : UnitPartition m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1}
    (hv : ∀ j : Fin (m - 1), (v₁ j : ℝ) ∈ Ioo 0 1 ∧ (v₂ j : ℝ) ∈ Ioo 0 1)
    (hneq : ∀ i : Fin m, i.1 ≠ 0 →
      vecSignedRatio m v₁ i ≠ P.len i ∨ vecSignedRatio m v₂ i ≠ P.len i) :
    IsStatSelfAffine P (treeMeasure (twoAtomSingleLaw p v₁ v₂)) (treeCoord m) := by
  have hprob : IsProbabilityMeasure (twoAtomSingleLaw p v₁ v₂) :=
    isProbabilityMeasure_twoAtomSingleLaw hp0.le hp1.le v₁ v₂
  refine { toIsStatSelfAffineProcess := isStatSelfAffineProcess_twoAtom hp0.le hp1.le hv
           prob_signedRatio_eq_len_lt_one := fun i hi0 ↦ ?_ }
  let S : Set (Fin (m - 1) → Icc (0 : ℝ) 1) := {v | vecSignedRatio m v i = P.len i}
  have hmS : MeasurableSet S := measurable_vecSignedRatio m i (measurableSet_singleton _)
  have hpre : {θ : TreeSampleSpace m | baseSignedRatio (treeCoord m) i θ = P.len i} =
      (fun θ : TreeSampleSpace m ↦ θ []) ⁻¹' S := by ext θ; simp [S]
  rw [hpre, (identDistrib_eval_nil_treeMeasure (twoAtomSingleLaw p v₁ v₂)).measure_mem_eq hmS,
    preimage_id, twoAtomSingleLaw_apply p v₁ v₂ hmS]
  rcases hneq i hi0 with h1 | h2
  · have hv1 : v₁ ∉ S := h1
    rw [indicator_of_notMem hv1, mul_zero, zero_add]
    exact ofReal_mul_indicator_lt_one (by linarith) S v₂
  · have hv2 : v₂ ∉ S := h2
    rw [indicator_of_notMem hv2, mul_zero, add_zero]
    exact ofReal_mul_indicator_lt_one hp1 S v₁

/-- Exact expectation of any measurable function of `baseRatio` under the two-atom law:
$\mathbb{E}[g(a_i)] = p\, g(\mathrm{vecRatio}(v_1, i)) + (1 - p)\, g(\mathrm{vecRatio}(v_2, i))$. -/
theorem integral_comp_baseRatio_twoAtom {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin m) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ θ, g (baseRatio (treeCoord m) i θ) ∂treeMeasure (twoAtomSingleLaw p v₁ v₂) =
      p * g (vecRatio m v₁ i) + (1 - p) * g (vecRatio m v₂ i) := by
  have hprob : IsProbabilityMeasure (twoAtomSingleLaw p v₁ v₂) :=
    isProbabilityMeasure_twoAtomSingleLaw hp0 hp1 v₁ v₂
  let h : (Fin (m - 1) → Icc (0 : ℝ) 1) → ℝ := fun v ↦ g (vecRatio m v i)
  have hh : Measurable h := hg.comp (measurable_vecRatio m i)
  have heq : (fun θ ↦ g (baseRatio (treeCoord m) i θ)) =
      h ∘ (fun θ : TreeSampleSpace m ↦ θ []) := by ext θ; simp [h]
  have hint1 : Integrable h (ENNReal.ofReal p • Measure.dirac v₁) :=
    (integrable_dirac (a := v₁) (f := h) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable h (ENNReal.ofReal (1 - p) • Measure.dirac v₂) :=
    (integrable_dirac (a := v₂) (f := h) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [heq, (identDistrib_eval_nil_treeMeasure (twoAtomSingleLaw p v₁ v₂)).comp hh |>.integral_eq]
  simp only [Function.comp_id, twoAtomSingleLaw_def, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul, h]

/-- Exact base-ratio expectation $\mathbb{E}[a_i] = p\, \mathrm{vecRatio}(v_1, i) +
(1 - p)\, \mathrm{vecRatio}(v_2, i)$ under `treeMeasure (twoAtomSingleLaw p v₁ v₂)`. -/
theorem integral_baseRatio_twoAtom {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) (i : Fin m) :
    ∫ θ, baseRatio (treeCoord m) i θ ∂treeMeasure (twoAtomSingleLaw p v₁ v₂) =
      p * vecRatio m v₁ i + (1 - p) * vecRatio m v₂ i :=
  integral_comp_baseRatio_twoAtom hp0 hp1 v₁ v₂ i measurable_id

/-- Exact finite-cylinder product formula on `treeMeasure ν`: for any finite set of words $S$ and
measurable events $E_w$, $\mathbb{P}(\forall w \in S,\, \theta(w) \in E_w) =
\prod_{w \in S} \nu(E_w)$. -/
theorem treeMeasure_finset_cyl_eq_prod {m : ℕ} (ν : Measure (Fin (m - 1) → Icc (0 : ℝ) 1))
    [IsProbabilityMeasure ν] (S : Finset (List (Fin m)))
    (E : List (Fin m) → Set (Fin (m - 1) → Icc (0 : ℝ) 1))
    (hE : ∀ w ∈ S, MeasurableSet (E w)) :
    treeMeasure ν {θ | ∀ w ∈ S, θ w ∈ E w} = ∏ w ∈ S, ν (E w) := by
  have hind : iIndepFun (fun (w : List (Fin m)) (θ : TreeSampleSpace m) ↦ θ w) (treeMeasure ν) :=
    iIndepFun_infinitePi (P := fun _ : List (Fin m) ↦ ν)
      (X := fun _ (v : Fin (m - 1) → Icc (0 : ℝ) 1) ↦ v) fun _ ↦ measurable_id
  have hset : {θ : TreeSampleSpace m | ∀ w ∈ S, θ w ∈ E w} =
      ⋂ w ∈ S, (fun θ : TreeSampleSpace m ↦ θ w) ⁻¹' E w := by ext θ; simp
  rw [hset, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind S hE]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  have hid : IdentDistrib (fun θ : TreeSampleSpace m ↦ θ w) id (treeMeasure ν) ν :=
    { aemeasurable_fst :=
        (measurable_pi_apply (X := fun _ : List (Fin m) ↦
          Fin (m - 1) → Icc (0 : ℝ) 1) w).aemeasurable
      aemeasurable_snd := aemeasurable_id
      map_eq := by
        change Measure.map (fun θ : List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1 ↦ θ w)
          (Measure.infinitePi fun _ : List (Fin m) ↦ ν) = Measure.map id ν
        rw [Measure.infinitePi_map_eval, Measure.map_id] }
  simpa using hid.measure_mem_eq (hE w hw)

/-- Under `treeMeasure (twoAtomSingleLaw p v₁ v₂)` with $0 < p < 1$, every finite cylinder event
prescribing $v_1$ or $v_2$ on a finite set of words $S$ has strictly positive probability. -/
theorem treeMeasure_twoAtom_cyl_pos {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) (S : Finset (List (Fin m)))
    (b : List (Fin m) → Bool) :
    0 < treeMeasure (twoAtomSingleLaw p v₁ v₂)
      {θ | ∀ w ∈ S, θ w = if b w then v₁ else v₂} := by
  have hprob : IsProbabilityMeasure (twoAtomSingleLaw p v₁ v₂) :=
    isProbabilityMeasure_twoAtomSingleLaw hp0.le hp1.le v₁ v₂
  have heq : {θ : TreeSampleSpace m | ∀ w ∈ S, θ w = if b w then v₁ else v₂} =
      {θ : TreeSampleSpace m | ∀ w ∈ S, θ w ∈ ({if b w then v₁ else v₂} : Set _)} := by
    ext θ; simp
  rw [heq, treeMeasure_finset_cyl_eq_prod _ S _ fun w _ ↦ measurableSet_singleton _,
    pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ pos_iff_ne_zero.mp ?_
  cases b w
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1))
      (le_twoAtomSingleLaw_singleton_right p v₁ v₂)
  · simp only [↓reduceIte]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp0)
      (le_twoAtomSingleLaw_singleton_left p v₁ v₂)

/-- Any almost-sure property on `treeMeasure (twoAtomSingleLaw p v₁ v₂)` ($0 < p < 1$) can be
simultaneously realized with an arbitrary finite-cylinder prescription on $S$. -/
theorem exists_of_ae_and_finset_twoAtom {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v₁ v₂ : Fin (m - 1) → Icc (0 : ℝ) 1) {Q : TreeSampleSpace m → Prop}
    (hQ : ∀ᵐ θ ∂treeMeasure (twoAtomSingleLaw p v₁ v₂), Q θ)
    (S : Finset (List (Fin m))) (b : List (Fin m) → Bool) :
    ∃ θ : TreeSampleSpace m, Q θ ∧ ∀ w ∈ S, θ w = if b w then v₁ else v₂ := by
  by_contra hnot
  have hsub : {θ : TreeSampleSpace m | ∀ w ∈ S, θ w = if b w then v₁ else v₂} ⊆
      {θ | ¬ Q θ} := fun θ hθ hQθ ↦ hnot ⟨θ, hQθ, hθ⟩
  exact (treeMeasure_twoAtom_cyl_pos hp0 hp1 v₁ v₂ S b).ne' (measure_mono_null hsub (ae_iff.mp hQ))

end Papers.arxiv_2208_00035
