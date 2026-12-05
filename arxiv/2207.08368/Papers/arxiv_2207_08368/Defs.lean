/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Definitions for Derivative-Hilbert Operators on Dirichlet Spaces

This module defines the Dirichlet spaces $\mathcal{D}_\alpha$, moments and Hankel matrix entries
of positive Borel measures on $[0, 1)$, Carleson and vanishing Carleson measures on $[0, 1)$,
the formal Hankel and Derivative-Hilbert operators $\mathcal{H}_\mu$ and $\mathcal{DH}_\mu$,
and the isometric diagonal operators $V_\alpha$ and $T_\beta$.

## Main declarations

* `Papers.arxiv_2207_08368.dirichletWeight`, `Papers.arxiv_2207_08368.DirichletSpace`,
  `Papers.arxiv_2207_08368.HardySpaceTwo`,
  `Papers.arxiv_2207_08368.dirichletOneEquivHardy`: Dirichlet space $\mathcal{D}_\alpha$
  realized on the canonical carrier `Complex.WeightedHardySpace` (the Bergman-space bridge at
  $\alpha = 2$ lives in `BergmanDefs`).
* `Papers.arxiv_2207_08368.moment`, `Papers.arxiv_2207_08368.hankelEntry`: moments
  $\mu_n = \int_{[0, 1)} t^n d\mu(t)$ and Hankel entries $\mu_{n,k} = \mu_{n+k}$ (the layer-cake
  moment identity lives in `LayerCake`).
* `Papers.arxiv_2207_08368.IsCarlesonMeasure`,
  `Papers.arxiv_2207_08368.IsVanishingCarlesonMeasure`: $s$-Carleson and vanishing $s$-Carleson
  measures on $[0, 1)$.
* `Papers.arxiv_2207_08368.SatisfiesMomentDecay`,
  `Papers.arxiv_2207_08368.derivHilbertCoeff`, `Papers.arxiv_2207_08368.hankelOpFun`,
  `Papers.arxiv_2207_08368.derivHilbertOpFun`,
  `Papers.arxiv_2207_08368.IsWellDefinedDerivHilbert`,
  `Papers.arxiv_2207_08368.IsBoundedDerivHilbert`,
  `Papers.arxiv_2207_08368.IsCompactDerivHilbert`: formal operators and boundedness /
  compactness predicates (the Bergman-space predicate lives in `BergmanDefs`).
* `Papers.arxiv_2207_08368.vOp`, `Papers.arxiv_2207_08368.tOp`: isometric diagonal equivalences
  $V_\alpha : \mathcal{D}_\alpha \simeq_{\ell^2} H^2$ and
  $T_\beta : H^2 \simeq_{\ell^2} \mathcal{D}_\beta$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 1 (`main.tex:50-96`): Dirichlet space $\mathcal{D}_\alpha$, Hankel matrix
  $\mathcal{H}_\mu$, Derivative-Hilbert operator $\mathcal{DH}_\mu$, $s$-Carleson and vanishing
  $s$-Carleson measures on $[0, 1)$.
- Section 2 (`main.tex:167-184`): diagonal operators $V_\alpha$, $T_\beta$ (the layer-cake
  moment formula lives in `LayerCake`).

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

/-! ### Section 1: Dirichlet Spaces $\mathcal{D}_\alpha$ on `Complex.WeightedHardySpace` -/

/-- The Taylor-coefficient weight $(n + 1)^{1 - \alpha}$ defining the Dirichlet space
$\mathcal{D}_\alpha$. -/
def dirichletWeight (α : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 - α)

theorem dirichletWeight_def (α : ℝ) (n : ℕ) :
    dirichletWeight α n = ((n : ℝ) + 1) ^ (1 - α) := by rfl

@[simp] theorem dirichletWeight_apply (α : ℝ) (n : ℕ) :
    dirichletWeight α n = ((n : ℝ) + 1) ^ (1 - α) := by rfl

theorem dirichletWeight_pos (α : ℝ) (n : ℕ) : 0 < dirichletWeight α n := by
  rw [dirichletWeight_apply]
  positivity

theorem dirichletWeight_nonneg (α : ℝ) (n : ℕ) : 0 ≤ dirichletWeight α n :=
  (dirichletWeight_pos α n).le

/-- The Dirichlet weight $n \mapsto (n + 1)^{1 - \alpha}$ is a valid disc weight for every
$\alpha \in \mathbb{R}$. -/
instance instIsDiscWeightDirichletWeight (α : ℝ) :
    Complex.IsDiscWeight (dirichletWeight α) := by
  have hpoly : Complex.HasPolynomialDecay (dirichletWeight α) := by
    rw [Complex.hasPolynomialDecay_iff]
    by_cases hα : 1 - α ≥ 0
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
      rw [dirichletWeight_apply, one_mul]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one]
        exact inv_le_one_of_one_le₀ hn1
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - α) :=
        Real.one_le_rpow (by linarith) hα
      exact h1.trans h2
    · push Not at hα
      have hpos : 0 < α - 1 := by linarith
      refine ⟨(2 : ℝ) ^ (-(α - 1)), by positivity, α - 1, hpos, fun n hn ↦ ?_⟩
      rw [dirichletWeight_apply]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have hexp : 1 - α = -(α - 1) := by ring
      rw [hexp, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle hpos.le)
  exact hpoly.isDiscWeight (dirichletWeight_pos α)

/-- The Dirichlet space $\mathcal{D}_\alpha$ ($\alpha \in \mathbb{R}$), realized as the canonical
weighted Hardy Hilbert space with weight $(n + 1)^{1 - \alpha}$. -/
abbrev DirichletSpace (α : ℝ) := Complex.WeightedHardySpace (dirichletWeight α)

/-- The Hardy space $H^2 = \mathcal{D}_1$ realized as the canonical weighted Hardy Hilbert space
with constant weight $1$. -/
abbrev HardySpaceTwo := Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))

theorem dirichletWeight_one (n : ℕ) : dirichletWeight 1 n = 1 := by
  simp [dirichletWeight_apply]

theorem dirichletWeight_two (n : ℕ) : dirichletWeight 2 n = ((n : ℝ) + 1)⁻¹ := by
  rw [dirichletWeight_apply, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]

/-- Canonical linear isometric equivalence $\mathcal{D}_1 \simeq H^2$. -/
def dirichletOneEquivHardy : DirichletSpace 1 ≃ₗᵢ[ℂ] HardySpaceTwo where
  toFun f := Complex.WeightedHardySpace.ofCoeff f.coeff (by
    refine f.summable_norm_sq_mul.congr fun n ↦ ?_
    rw [dirichletWeight_one])
  map_add' f g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp
  map_smul' c f := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp
  invFun g := Complex.WeightedHardySpace.ofCoeff g.coeff (by
    refine g.summable_norm_sq_mul.congr fun n ↦ ?_
    rw [dirichletWeight_one])
  left_inv f := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp
  right_inv g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp
  norm_map' f := by
    rw [Complex.WeightedHardySpace.norm_eq_sqrt_tsum, Complex.WeightedHardySpace.norm_eq_sqrt_tsum]
    congr 1
    exact tsum_congr fun n ↦ by rw [dirichletWeight_one]; rfl

@[simp] theorem coeff_dirichletOneEquivHardy (f : DirichletSpace 1) (n : ℕ) :
    (dirichletOneEquivHardy f).coeff n = f.coeff n := by rfl

@[simp] theorem coeff_dirichletOneEquivHardy_symm (g : HardySpaceTwo) (n : ℕ) :
    (dirichletOneEquivHardy.symm g).coeff n = g.coeff n := by rfl

@[simp] theorem dirichletOneEquivHardy_apply_fun (f : DirichletSpace 1) (z : ℂ) :
    dirichletOneEquivHardy f z = f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [Complex.WeightedHardySpace.apply_of_mem _ hz,
      Complex.WeightedHardySpace.apply_of_mem _ hz]
    rfl
  · rw [Complex.WeightedHardySpace.eq_zero_of_notMem _ hz,
      Complex.WeightedHardySpace.eq_zero_of_notMem _ hz]

/-! ### Section 2: Isometric Diagonal Operators $V_\alpha$ and $T_\beta$ -/

private lemma rpow_half_sq (x : ℝ) (hx : 0 ≤ x) (r : ℝ) : (x ^ (r / 2)) ^ 2 = x ^ r := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]
  congr 1
  ring

/-- The isometric diagonal operator $V_\alpha : \mathcal{D}_\alpha \simeq_{\ell^2} H^2$,
mapping Taylor coefficients $a_n \mapsto (n + 1)^{(1 - \alpha)/2} a_n$. -/
def vOp (α : ℝ) : DirichletSpace α ≃ₗᵢ[ℂ] HardySpaceTwo where
  toFun f := Complex.WeightedHardySpace.ofCoeff
    (fun n ↦ ((((n : ℝ) + 1) ^ ((1 - α) / 2) : ℝ) : ℂ) * f.coeff n) (by
      refine f.summable_norm_sq_mul.congr fun n ↦ ?_
      rw [dirichletWeight_apply, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow, rpow_half_sq _ (by positivity), mul_comm])
  map_add' f g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp [mul_add]
  map_smul' c f := Complex.WeightedHardySpace.ext_coeff fun n ↦ by simp; ring
  invFun g := Complex.WeightedHardySpace.ofCoeff
    (fun n ↦ ((((n : ℝ) + 1) ^ ((α - 1) / 2) : ℝ) : ℂ) * g.coeff n) (by
      refine g.summable_norm_sq_mul.congr fun n ↦ ?_
      rw [dirichletWeight_apply, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow, rpow_half_sq _ (by positivity),
        mul_right_comm, ← Real.rpow_add (by positivity)]
      have hexp : (α - 1) + (1 - α) = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul])
  left_inv f := Complex.WeightedHardySpace.ext_coeff fun n ↦ by
    simp only [Complex.WeightedHardySpace.coeff_ofCoeff, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hexp : (α - 1) / 2 + (1 - α) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]
  right_inv g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by
    simp only [Complex.WeightedHardySpace.coeff_ofCoeff, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hexp : (1 - α) / 2 + (α - 1) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]
  norm_map' f := by
    rw [Complex.WeightedHardySpace.norm_eq_sqrt_tsum, Complex.WeightedHardySpace.norm_eq_sqrt_tsum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    change ‖((((n : ℝ) + 1) ^ ((1 - α) / 2) : ℝ) : ℂ) * f.coeff n‖ ^ 2 * 1 =
      ‖f.coeff n‖ ^ 2 * dirichletWeight α n
    rw [dirichletWeight_apply, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, rpow_half_sq _ (by positivity), mul_comm]

@[simp] theorem coeff_vOp (α : ℝ) (f : DirichletSpace α) (n : ℕ) :
    (vOp α f).coeff n = ((((n : ℝ) + 1) ^ ((1 - α) / 2) : ℝ) : ℂ) * f.coeff n := by rfl

@[simp] theorem coeff_vOp_symm (α : ℝ) (g : HardySpaceTwo) (n : ℕ) :
    ((vOp α).symm g).coeff n = ((((n : ℝ) + 1) ^ ((α - 1) / 2) : ℝ) : ℂ) * g.coeff n := by rfl

/-- The isometric diagonal operator $T_\beta : H^2 \simeq_{\ell^2} \mathcal{D}_\beta$,
mapping Taylor coefficients $b_n \mapsto (n + 1)^{(\beta - 1)/2} b_n$. -/
def tOp (β : ℝ) : HardySpaceTwo ≃ₗᵢ[ℂ] DirichletSpace β := (vOp β).symm

theorem tOp_def (β : ℝ) : tOp β = (vOp β).symm := by rfl

@[simp] theorem coeff_tOp (β : ℝ) (g : HardySpaceTwo) (n : ℕ) :
    (tOp β g).coeff n = ((((n : ℝ) + 1) ^ ((β - 1) / 2) : ℝ) : ℂ) * g.coeff n := by rfl

@[simp] theorem coeff_tOp_symm (β : ℝ) (f : DirichletSpace β) (n : ℕ) :
    ((tOp β).symm f).coeff n = ((((n : ℝ) + 1) ^ ((1 - β) / 2) : ℝ) : ℂ) * f.coeff n := by rfl

/-! ### Section 3: Positive Borel Measures on $[0, 1)$, Moments, and Carleson Conditions -/

/-- The $n$-th moment $\mu_n = \int_{[0, 1)} t^n\,d\mu(t)$ of a positive Borel measure $\mu$ on
$[0, 1)$. -/
def moment (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ t in Set.Ico (0 : ℝ) 1, t ^ n ∂μ

theorem moment_def (μ : Measure ℝ) (n : ℕ) :
    moment μ n = ∫ t in Set.Ico (0 : ℝ) 1, t ^ n ∂μ := by rfl

/-- The $(n, k)$-entry $\mu_{n,k} = \mu_{n+k}$ of the Hankel matrix $\mathcal{H}_\mu$. -/
def hankelEntry (μ : Measure ℝ) (n k : ℕ) : ℝ := moment μ (n + k)

theorem hankelEntry_def (μ : Measure ℝ) (n k : ℕ) :
    hankelEntry μ n k = moment μ (n + k) := by rfl

@[simp] theorem hankelEntry_apply (μ : Measure ℝ) (n k : ℕ) :
    hankelEntry μ n k = moment μ (n + k) := by rfl

theorem integrableOn_pow_Ico (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n) (Set.Ico (0 : ℝ) 1) μ := by
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _))
    (continuous_pow n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [Real.norm_of_nonneg (pow_nonneg ht.1 n)]
  exact pow_le_one₀ ht.1 ht.2.le

theorem moment_nonneg (μ : Measure ℝ) (n : ℕ) : 0 ≤ moment μ n := by
  rw [moment_def]
  exact setIntegral_nonneg measurableSet_Ico fun t ht ↦ pow_nonneg ht.1 n

/-- For a finite positive Borel measure $\mu$ on $[0, 1)$, the Lebesgue integral of $t^n$ over
$[0, 1)$ equals `ENNReal.ofReal (moment μ n)`. -/
theorem lintegral_pow_Ico_eq_ofReal_moment (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ = ENNReal.ofReal (moment μ n) := by
  rw [moment_def, ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_Ico μ n)
    (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ pow_nonneg ht.1 n)]

/-- For a finite positive Borel measure $\mu$ on $[0, 1)$, the zeroth moment satisfies
$\mu_0 = \mu([0, 1))$ in `ℝ≥0∞`. -/
theorem moment_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ENNReal.ofReal (moment μ 0) = μ (Set.Ico (0 : ℝ) 1) := by
  rw [moment_def]
  simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact ENNReal.ofReal_toReal (measure_ne_top μ _)

theorem moment_le_measure_real (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    moment μ n ≤ μ.real (Set.Ico (0 : ℝ) 1) := by
  rw [moment_def]
  have h1 : ∫ _ in Set.Ico (0 : ℝ) 1, (1 : ℝ) ∂μ = μ.real (Set.Ico (0 : ℝ) 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_pow_Ico μ n)
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)) measurableSet_Ico fun t ht ↦ ?_
  exact pow_le_one₀ ht.1 ht.2.le

theorem moment_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] : Antitone (moment μ) := by
  intro m n hmn
  rw [moment_def, moment_def]
  refine setIntegral_mono_on (integrableOn_pow_Ico μ n) (integrableOn_pow_Ico μ m)
    measurableSet_Ico fun t ht ↦ ?_
  exact pow_le_pow_of_le_one ht.1 ht.2.le hmn

theorem moment_ge_pow_mul_tail (μ : Measure ℝ) [IsFiniteMeasure μ]
    {t : ℝ} (ht₀ : 0 ≤ t) (n : ℕ) :
    t ^ n * μ.real (Set.Ico t 1) ≤ moment μ n := by
  rw [moment_def]
  have hsub : Set.Ico t 1 ⊆ Set.Ico (0 : ℝ) 1 := Set.Ico_subset_Ico_left ht₀
  have h1 : ∫ _ in Set.Ico t 1, t ^ n ∂μ = t ^ n * μ.real (Set.Ico t 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  have h2 : ∫ _ in Set.Ico t 1, t ^ n ∂μ ≤ ∫ x in Set.Ico t 1, x ^ n ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (C := t ^ n) (hs := measure_ne_top μ _))
      ((integrableOn_pow_Ico μ n).mono_set hsub) measurableSet_Ico fun x hx ↦ ?_
    exact pow_le_pow_left₀ ht₀ hx.1 n
  have h3 : ∫ x in Set.Ico t 1, x ^ n ∂μ ≤ ∫ x in Set.Ico (0 : ℝ) 1, x ^ n ∂μ :=
    setIntegral_mono_set (integrableOn_pow_Ico μ n)
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ pow_nonneg hx.1 n)
      (Eventually.of_forall hsub)
  exact h2.trans h3

/-- A positive Borel measure $\mu$ on $[0, 1)$ is an $s$-Carleson measure if there exists
$C > 0$ such that $\mu([t, 1)) \le C (1 - t)^s$ for all $t \in [0, 1)$. -/
def IsCarlesonMeasure (μ : Measure ℝ) (s : ℝ) : Prop :=
  ∃ C > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal (C * (1 - t) ^ s)

theorem isCarlesonMeasure_def (μ : Measure ℝ) (s : ℝ) :
    IsCarlesonMeasure μ s =
      (∃ C > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1,
        μ (Set.Ico t 1) ≤ ENNReal.ofReal (C * (1 - t) ^ s)) := by rfl

theorem IsCarlesonMeasure.measure_lt_top {μ : Measure ℝ} {s : ℝ}
    (hμ : IsCarlesonMeasure μ s) : μ (Set.Ico (0 : ℝ) 1) < ⊤ := by
  obtain ⟨C, _, hC⟩ := hμ
  exact lt_of_le_of_lt (hC 0 ⟨le_rfl, zero_lt_one⟩) ENNReal.ofReal_lt_top

@[simp] theorem isCarlesonMeasure_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ} :
    IsCarlesonMeasure μ s ↔
      ∃ C > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1, μ.real (Set.Ico t 1) ≤ C * (1 - t) ^ s := by
  rw [isCarlesonMeasure_def]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ forall₂_congr fun t ht ↦ ?_
  have hnonneg : 0 ≤ C * (1 - t) ^ s :=
    mul_nonneg hC.le (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s)
  rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff hnonneg,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- A positive Borel measure $\mu$ on $[0, 1)$ is a vanishing $s$-Carleson measure if
$\lim_{t \to 1^-} \mu([t, 1)) / (1 - t)^s = 0$. -/
def IsVanishingCarlesonMeasure (μ : Measure ℝ) (s : ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
    Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] (1 : ℝ)) (𝓝 0)

theorem isVanishingCarlesonMeasure_def (μ : Measure ℝ) (s : ℝ) :
    IsVanishingCarlesonMeasure μ s =
      (μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
        Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] (1 : ℝ)) (𝓝 0)) := by
  rfl

@[simp] theorem isVanishingCarlesonMeasure_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ} :
    IsVanishingCarlesonMeasure μ s ↔
      Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [isVanishingCarlesonMeasure_def]
  exact and_iff_right (measure_lt_top μ _)

/-- Every vanishing $s$-Carleson finite positive Borel measure on $[0, 1)$ with $s > 0$ is an
$s$-Carleson measure. -/
theorem IsVanishingCarlesonMeasure.isCarlesonMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) (hμ : IsVanishingCarlesonMeasure μ s) :
    IsCarlesonMeasure μ s := by
  rw [isVanishingCarlesonMeasure_iff, Metric.tendsto_nhds] at hμ
  rw [isCarlesonMeasure_iff]
  have hev : {t : ℝ | dist (μ.real (Set.Ico t 1) / (1 - t) ^ s) 0 < 1} ∈ 𝓝[<] (1 : ℝ) :=
    hμ 1 zero_lt_one
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨max 1 (μ.real (Set.Ico (0 : ℝ) 1) / δ' ^ s), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun t ht ↦ ?_⟩
  by_cases hclose : 1 - δ' < t
  · have hmem : t ∈ Metric.ball (1 : ℝ) δ ∩ Set.Iio (1 : ℝ) := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2]
    have hlt : dist (μ.real (Set.Ico t 1) / (1 - t) ^ s) 0 < 1 := hball hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg measureReal_nonneg
      (Real.rpow_nonneg (by linarith [ht.2]) s))] at hlt
    have h1 : μ.real (Set.Ico t 1) ≤ (1 - t) ^ s :=
      (div_le_one (Real.rpow_pos_of_pos (by linarith [ht.2]) s)).mp hlt.le
    simpa only [one_mul] using h1.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ)
        (μ.real (Set.Ico (0 : ℝ) 1) / δ' ^ s)) (Real.rpow_nonneg (by linarith [ht.2]) s))
  · push Not at hclose
    have h1t : δ' ≤ 1 - t := by linarith
    have hpow : δ' ^ s ≤ (1 - t) ^ s := Real.rpow_le_rpow hδ'pos.le h1t hs.le
    have hmono : μ.real (Set.Ico t 1) ≤ μ.real (Set.Ico (0 : ℝ) 1) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ico_subset_Ico_left ht.1))
    calc μ.real (Set.Ico t 1)
        ≤ μ.real (Set.Ico (0 : ℝ) 1) := hmono
      _ = (μ.real (Set.Ico (0 : ℝ) 1) / δ' ^ s) * δ' ^ s :=
          (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ'pos s).ne').symm
      _ ≤ max 1 (μ.real (Set.Ico (0 : ℝ) 1) / δ' ^ s) * (1 - t) ^ s := by
          refine mul_le_mul (le_max_right _ _) hpow (Real.rpow_nonneg hδ'pos.le s) ?_
          exact le_trans zero_le_one (le_max_left _ _)

/-! ### Section 4: The Formal Operators $\mathcal{H}_\mu$ and $\mathcal{DH}_\mu$ -/

/-- The standing moment-decay condition $\mu_n = O(n^{-(\alpha/2 + \varepsilon)})$ for some
$\varepsilon > 0$. -/
def SatisfiesMomentDecay (μ : Measure ℝ) (α : ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
    ∃ ε > 0, (fun n : ℕ ↦ moment μ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(α / 2 + ε)))

theorem satisfiesMomentDecay_def (μ : Measure ℝ) (α : ℝ) :
    SatisfiesMomentDecay μ α =
      (μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ ε > 0, (fun n : ℕ ↦ moment μ n) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(α / 2 + ε)))) := by
  rfl

@[simp] theorem satisfiesMomentDecay_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ} :
    SatisfiesMomentDecay μ α ↔
      ∃ ε > 0, (fun n : ℕ ↦ moment μ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(α / 2 + ε))) := by
  rw [satisfiesMomentDecay_def]
  exact and_iff_right (measure_lt_top μ _)

/-- The $n$-th formal Taylor coefficient of $\mathcal{H}_\mu(f)$ for a coefficient sequence `a`. -/
def hankelCoeff (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ, (hankelEntry μ n k : ℂ) * a k

theorem hankelCoeff_def (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) :
    hankelCoeff μ a n = ∑' k : ℕ, (hankelEntry μ n k : ℂ) * a k := by rfl

@[simp] theorem hankelCoeff_apply (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) :
    hankelCoeff μ a n = ∑' k : ℕ, (hankelEntry μ n k : ℂ) * a k := by rfl

/-- The $n$-th formal Taylor coefficient $(n + 1) \sum_{k=0}^\infty \mu_{n,k} a_k$ of
$\mathcal{DH}_\mu(f)$. -/
def derivHilbertCoeff (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) * hankelCoeff μ a n

theorem derivHilbertCoeff_def (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) :
    derivHilbertCoeff μ a n = ((n : ℂ) + 1) * hankelCoeff μ a n := by rfl

@[simp] theorem derivHilbertCoeff_apply (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) :
    derivHilbertCoeff μ a n = ((n : ℂ) + 1) * hankelCoeff μ a n := by rfl

/-- The formal generalized Hilbert operator
$\mathcal{H}_\mu(f)(z) = \sum_{n=0}^\infty (\sum_{k=0}^\infty \mu_{n,k} a_k) z^n$. -/
def hankelOpFun (μ : Measure ℝ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, hankelCoeff μ a n * z ^ n

theorem hankelOpFun_def (μ : Measure ℝ) (a : ℕ → ℂ) (z : ℂ) :
    hankelOpFun μ a z = ∑' n : ℕ, hankelCoeff μ a n * z ^ n := by rfl

/-- The formal Derivative-Hilbert operator
$\mathcal{DH}_\mu(f)(z) = \sum_{n=0}^\infty (\sum_{k=0}^\infty \mu_{n,k} a_k)(n + 1) z^n$. -/
def derivHilbertOpFun (μ : Measure ℝ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, derivHilbertCoeff μ a n * z ^ n

theorem derivHilbertOpFun_def (μ : Measure ℝ) (a : ℕ → ℂ) (z : ℂ) :
    derivHilbertOpFun μ a z = ∑' n : ℕ, derivHilbertCoeff μ a n * z ^ n := by rfl

/-- Well-definedness of $\mathcal{DH}_\mu$ on $\mathcal{D}_\alpha$: for every
$f \in \mathcal{D}_\alpha$, every inner Hankel coefficient series converges absolutely, the outer
power series converges on the open unit disc $\mathbb{D}$, and the resulting function is
holomorphic on $\mathbb{D}$. -/
def IsWellDefinedDerivHilbert (μ : Measure ℝ) (α : ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
    ∀ f : DirichletSpace α,
      (∀ n : ℕ, Summable (fun k : ℕ ↦ ‖(hankelEntry μ n k : ℂ) * f.coeff k‖)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Summable (fun n : ℕ ↦ derivHilbertCoeff μ f.coeff n * z ^ n)) ∧
      DifferentiableOn ℂ (derivHilbertOpFun μ f.coeff) (Metric.ball (0 : ℂ) 1)

theorem isWellDefinedDerivHilbert_def (μ : Measure ℝ) (α : ℝ) :
    IsWellDefinedDerivHilbert μ α =
      (μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
        ∀ f : DirichletSpace α,
          (∀ n : ℕ, Summable (fun k : ℕ ↦ ‖(hankelEntry μ n k : ℂ) * f.coeff k‖)) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            Summable (fun n : ℕ ↦ derivHilbertCoeff μ f.coeff n * z ^ n)) ∧
          DifferentiableOn ℂ (derivHilbertOpFun μ f.coeff) (Metric.ball (0 : ℂ) 1)) := by
  rfl

theorem isWellDefinedDerivHilbert_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ} :
    IsWellDefinedDerivHilbert μ α ↔
      ∀ f : DirichletSpace α,
        (∀ n : ℕ, Summable (fun k : ℕ ↦ ‖(hankelEntry μ n k : ℂ) * f.coeff k‖)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          Summable (fun n : ℕ ↦ derivHilbertCoeff μ f.coeff n * z ^ n)) ∧
        DifferentiableOn ℂ (derivHilbertOpFun μ f.coeff) (Metric.ball (0 : ℂ) 1) := by
  rw [isWellDefinedDerivHilbert_def]
  exact and_iff_right (measure_lt_top μ _)

/-- Boundedness of $\mathcal{DH}_\mu$ from $\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$. -/
def IsBoundedDerivHilbert (μ : Measure ℝ) (α β : ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
    ∃ T : DirichletSpace α →L[ℂ] DirichletSpace β,
      ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        T f z = derivHilbertOpFun μ f.coeff z

theorem isBoundedDerivHilbert_def (μ : Measure ℝ) (α β : ℝ) :
    IsBoundedDerivHilbert μ α β =
      (μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ T : DirichletSpace α →L[ℂ] DirichletSpace β,
          ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
            T f z = derivHilbertOpFun μ f.coeff z) := by
  rfl

theorem isBoundedDerivHilbert_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} :
    IsBoundedDerivHilbert μ α β ↔
      ∃ T : DirichletSpace α →L[ℂ] DirichletSpace β,
        ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          T f z = derivHilbertOpFun μ f.coeff z := by
  rw [isBoundedDerivHilbert_def]
  exact and_iff_right (measure_lt_top μ _)

/-- Compactness of $\mathcal{DH}_\mu$ from $\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$. -/
def IsCompactDerivHilbert (μ : Measure ℝ) (α β : ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
    ∃ T : DirichletSpace α →L[ℂ] DirichletSpace β,
      IsCompactOperator T ∧
        ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          T f z = derivHilbertOpFun μ f.coeff z

theorem isCompactDerivHilbert_def (μ : Measure ℝ) (α β : ℝ) :
    IsCompactDerivHilbert μ α β =
      (μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ T : DirichletSpace α →L[ℂ] DirichletSpace β,
          IsCompactOperator T ∧
            ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
              T f z = derivHilbertOpFun μ f.coeff z) := by
  rfl

theorem isCompactDerivHilbert_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} :
    IsCompactDerivHilbert μ α β ↔
      ∃ T : DirichletSpace α →L[ℂ] DirichletSpace β,
        IsCompactOperator T ∧
          ∀ f : DirichletSpace α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
            T f z = derivHilbertOpFun μ f.coeff z := by
  rw [isCompactDerivHilbert_def]
  exact and_iff_right (measure_lt_top μ _)

end Papers.arxiv_2207_08368
