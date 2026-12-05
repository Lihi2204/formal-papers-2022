/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2204_10748.HarmonicOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Piecewise-Constant Discretization (`Q_K` and `P_K`)

This module formalizes the piecewise-constant embedding $Q_K$, projection $P_K$, isometry lemma,
and strong approximation lemma for $Q_K P_K$ from Chazottes–Collet–Méléard (arXiv:2204.10748),
re-exporting the harmonic oscillator spectral theory from
`Papers.«arxiv-2204.10748».HarmonicOperator`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.cellInterval`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.basisFunE`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.embedQ`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.projP`:
  piecewise-constant discretization cells $I_n^{(K)}$, orthonormal basis $e_n^{(K)}$,
  linear isometry $Q_K : \ell^2(\mathbb{Z}_{>0}) \to L^2(\mathbb{R})$, and adjoint projection
  $P_K : L^2(\mathbb{R}) \to \ell^2(\mathbb{Z}_{>0})$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_sub_embedQ_projP`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_norm_projP`:
  approximation $\|f - Q_K P_K f\|_{L^2} \to 0$ and norm convergence $\|P_K f\|_{\ell^2} \to
  \|f\|_{L^2}$ for $C^1$ functions with exponential decay.

## Source correspondence

* `\label{PP}`, `\label{isometry}`: `BirthDeathRates.cellInterval`, `BirthDeathRates.basisFunE`,
  `BirthDeathRates.orthonormal_basisFunE`, `BirthDeathRates.embedQ`, `BirthDeathRates.projP`.
* `\label{isomQP}`: `BirthDeathRates.tendsto_sub_embedQ_projP`,
  `BirthDeathRates.tendsto_norm_projP`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2204_10748

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 0. Elementary Scaling Helpers -/

private lemma rpow_quarter_mul_self (K : ℕ+) :
    (K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt K := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr K.pos), Real.sqrt_eq_rpow]; norm_num

private lemma rpow_quarter_pos (K : ℕ+) : 0 < (K : ℝ) ^ (1 / 4 : ℝ) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr K.pos) _

private lemma sqrt_pnat_pos (K : ℕ+) : 0 < Real.sqrt K :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)

private lemma one_le_sqrt_pnat (K : ℕ+) : (1 : ℝ) ≤ Real.sqrt K :=
  Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast K.pos)

private lemma tendsto_pnatCast_atTop_atTop : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨⟨Nat.ceil (max M 1), Nat.ceil_pos.mpr (by positivity)⟩, fun K hK ↦ ?_⟩
  have h3 : (Nat.ceil (max M 1) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  linarith [le_max_left M 1, Nat.le_ceil (max M 1)]

/-! ### 1. Piecewise-Constant Discretization `Q_K` and `P_K` -/

section Discretization

/-- Discretization cell $I_n^{(K)} = \left[\frac{n - 1/2}{\sqrt{K}} - x_* \sqrt{K},\,
\frac{n + 1/2}{\sqrt{K}} - x_* \sqrt{K}\right)$. -/
def cellInterval (K n : ℕ+) : Set ℝ :=
  Set.Ico (((n : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K)
    (((n : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K)

lemma cellInterval_def (K n : ℕ+) :
    R.cellInterval K n =
      Set.Ico (((n : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K)
        (((n : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K) := by rfl

lemma cellInterval_mem_iff (K n : ℕ+) (x : ℝ) :
    x ∈ R.cellInterval K n ↔
      ((n : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K ≤ x ∧
        x < ((n : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K := by
  rw [R.cellInterval_def, Set.mem_Ico]

lemma cellInterval_abs_sub_center {K n : ℕ+} {x : ℝ} (hx : x ∈ R.cellInterval K n) :
    |x - ((n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K)| ≤ (Real.sqrt K)⁻¹ / 2 := by
  rw [R.cellInterval_mem_iff] at hx; rw [abs_le]; constructor
  · linarith [show ((n : ℝ) - 1 / 2) / Real.sqrt K =
      (n : ℝ) * (Real.sqrt K)⁻¹ - (Real.sqrt K)⁻¹ / 2 by ring]
  · linarith [show ((n : ℝ) + 1 / 2) / Real.sqrt K =
      (n : ℝ) * (Real.sqrt K)⁻¹ + (Real.sqrt K)⁻¹ / 2 by ring]

lemma measurableSet_cellInterval (K n : ℕ+) : MeasurableSet (R.cellInterval K n) := by
  rw [R.cellInterval_def]; exact measurableSet_Ico

lemma cellInterval_pairwiseDisjoint (K : ℕ+) :
    Pairwise (Disjoint on fun n : ℕ+ ↦ R.cellInterval K n) := by
  intro m n hmn
  change Disjoint (R.cellInterval K m) (R.cellInterval K n)
  have step : ∀ {a b : ℕ+}, a < b → Disjoint (R.cellInterval K a) (R.cellInterval K b) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x ha hb ↦ ?_
    rw [R.cellInterval_mem_iff] at ha hb
    have hreal : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (hab : (a : ℕ) + 1 ≤ (b : ℕ))
    have hd := div_le_div_of_nonneg_right (by linarith : (a : ℝ) + 1 / 2 ≤ (b : ℝ) - 1 / 2)
      (sqrt_pnat_pos K).le
    linarith
  rcases lt_or_gt_of_ne hmn with h | h
  · exact step h
  · exact (step h).symm

@[simp, grind =]
lemma volume_cellInterval (K n : ℕ+) :
    volume (R.cellInterval K n) = ENNReal.ofReal (Real.sqrt K)⁻¹ := by
  rw [R.cellInterval_def, Real.volume_Ico]; congr 1; field_simp [(sqrt_pnat_pos K).ne']; ring

@[simp, grind =]
lemma volume_real_cellInterval (K n : ℕ+) :
    volume.real (R.cellInterval K n) = (Real.sqrt K)⁻¹ := by
  rw [Measure.real, R.volume_cellInterval,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sqrt_pnat_pos K).le)]

lemma iUnion_cellInterval (K : ℕ+) :
    (⋃ n : ℕ+, R.cellInterval K n) =
      Set.Ici ((1 / 2 : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K) := by
  ext x; simp only [Set.mem_iUnion, R.cellInterval_mem_iff, Set.mem_Ici]
  have hs := sqrt_pnat_pos K
  constructor
  · rintro ⟨n, hlo, _⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hd := div_le_div_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (n : ℝ) - 1 / 2) hs.le
    linarith
  · intro hx
    let y : ℝ := (x + R.xStar * Real.sqrt K) * Real.sqrt K + 1 / 2
    have hy1 : 1 ≤ y := by
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) / Real.sqrt K ≤
        x + R.xStar * Real.sqrt K) hs.le
      rw [div_mul_cancel₀ _ hs.ne'] at h2; dsimp only [y]; linarith
    refine ⟨⟨⌊y⌋₊, Nat.floor_pos.mpr hy1⟩, ?_, ?_⟩
    · have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hd := (div_le_iff₀ hs).mpr (by dsimp only [y] at hfl; linarith :
        (⌊y⌋₊ : ℝ) - 1 / 2 ≤ (x + R.xStar * Real.sqrt K) * Real.sqrt K)
      change ((⌊y⌋₊ : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K ≤ x; linarith
    · have hfl : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hd := (lt_div_iff₀ hs).mpr (by dsimp only [y] at hfl; linarith :
        (x + R.xStar * Real.sqrt K) * Real.sqrt K < (⌊y⌋₊ : ℝ) + 1 / 2)
      change x < ((⌊y⌋₊ : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K; linarith

/-- Orthonormal basis function $e_n^{(K)}(x) = K^{1/4} \mathbf{1}_{I_n^{(K)}}(x)$ in
$L^2(\mathbb{R}; \mathbb{C})$. -/
def basisFunE (K n : ℕ+) : l2Fun :=
  ((memLp_indicator_const 2 (R.measurableSet_cellInterval K n).nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [R.volume_cellInterval]; exact ENNReal.ofReal_ne_top))).const_smul
    ((K : ℝ) ^ (1 / 4 : ℝ))).toLp _

lemma basisFunE_def (K n : ℕ+) :
    R.basisFunE K n =
      ((memLp_indicator_const 2 (R.measurableSet_cellInterval K n).nullMeasurableSet (1 : ℂ)
        (Or.inr (by rw [R.volume_cellInterval]; exact ENNReal.ofReal_ne_top))).const_smul
        ((K : ℝ) ^ (1 / 4 : ℝ))).toLp _ := by rfl

lemma coeFn_basisFunE_ae (K n : ℕ+) :
    (R.basisFunE K n : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) *
        (R.cellInterval K n).indicator (fun _ ↦ (1 : ℂ)) x := by
  have hmem := (memLp_indicator_const 2 (R.measurableSet_cellInterval K n).nullMeasurableSet
    (1 : ℂ) (Or.inr (by rw [R.volume_cellInterval]; exact ENNReal.ofReal_ne_top))).const_smul
    ((K : ℝ) ^ (1 / 4 : ℝ))
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [R.basisFunE_def, hx, Pi.smul_apply, Complex.real_smul]

/-- Inner product of basis functions: $\langle e_m^{(K)}, e_n^{(K)} \rangle = \delta_{m,n}$. -/
@[simp, grind =]
theorem inner_basisFunE (K m n : ℕ+) :
    ⟪R.basisFunE K m, R.basisFunE K n⟫_ℂ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x : ℝ ↦ ⟪(R.basisFunE K m : ℝ → ℂ) x, (R.basisFunE K n : ℝ → ℂ) x⟫_ℂ)
      =ᵐ[volume] fun x : ℝ ↦ (Real.sqrt K : ℂ) *
        (R.cellInterval K m ∩ R.cellInterval K n).indicator (fun _ ↦ (1 : ℂ)) x := by
    filter_upwards [R.coeFn_basisFunE_ae K m, R.coeFn_basisFunE_ae K n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    by_cases hxm : x ∈ R.cellInterval K m <;> by_cases hxn : x ∈ R.cellInterval K n
    · simp only [Set.indicator_of_mem hxm, Set.indicator_of_mem hxn,
        Set.indicator_of_mem (Set.mem_inter hxm hxn), map_one, mul_one]
      rw [← Complex.ofReal_mul, rpow_quarter_mul_self]
    · simp [hxm, hxn]
    · simp [hxm, hxn]
    · simp [hxm, hxn]
  rw [integral_congr_ae hcongr, integral_const_mul]
  split_ifs with hEq
  · subst hEq
    rw [Set.inter_self, integral_indicator_const (1 : ℂ) (R.measurableSet_cellInterval K m),
      Complex.real_smul, mul_one, R.volume_real_cellInterval, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (sqrt_pnat_pos K).ne', Complex.ofReal_one]
  · rw [(R.cellInterval_pairwiseDisjoint K hEq).inter_eq, Set.indicator_empty, integral_zero,
      mul_zero]

/-- The family $(e_n^{(K)})_{n \ge 1}$ is orthonormal in $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem orthonormal_basisFunE (K : ℕ+) : Orthonormal ℂ (R.basisFunE K) :=
  orthonormal_iff_ite.mpr fun m n ↦ R.inner_basisFunE K m n

@[simp, grind =]
lemma norm_basisFunE (K n : ℕ+) : ‖R.basisFunE K n‖ = 1 :=
  (R.orthonormal_basisFunE K).1 n

/-- Pointwise representative of the piecewise-constant embedding $Q_K u$ on $\mathbb{R}$. -/
def embedQFun (K : ℕ+) (u : l2Seq) (x : ℝ) : ℂ :=
  ∑' n : ℕ+, Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u n *
    (R.cellInterval K n).indicator (fun _ ↦ (1 : ℂ)) x

lemma embedQFun_def (K : ℕ+) (u : l2Seq) (x : ℝ) :
    R.embedQFun K u x =
      ∑' n : ℕ+, Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u n *
        (R.cellInterval K n).indicator (fun _ ↦ (1 : ℂ)) x := by rfl

lemma embedQFun_of_mem (K : ℕ+) (u : l2Seq) {n : ℕ+} {x : ℝ}
    (hx : x ∈ R.cellInterval K n) :
    R.embedQFun K u x = Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u n := by
  rw [R.embedQFun_def, tsum_eq_single n]
  · simp [Set.indicator_of_mem hx]
  · intro m hmn
    simp [Set.indicator_of_notMem
      (Set.disjoint_right.mp (R.cellInterval_pairwiseDisjoint K hmn) hx)]

lemma embedQFun_of_notMem (K : ℕ+) (u : l2Seq) {x : ℝ}
    (hx : ∀ n : ℕ+, x ∉ R.cellInterval K n) : R.embedQFun K u x = 0 := by
  rw [R.embedQFun_def]; simp [Set.indicator_of_notMem (hx _)]

lemma aestronglyMeasurable_embedQFun (K : ℕ+) (u : l2Seq) :
    AEStronglyMeasurable (R.embedQFun K u) (volume : Measure ℝ) := by
  let p : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  let S : ℕ → ℝ → ℂ := fun N x ↦
    ∑ k ∈ Finset.range N, Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u (p k) *
      (R.cellInterval K (p k)).indicator (fun _ ↦ (1 : ℂ)) x
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := S) (fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (aestronglyMeasurable_const.indicator
      (R.measurableSet_cellInterval K (p k))).const_mul _)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : ∃ n : ℕ+, x ∈ R.cellInterval K n
  · obtain ⟨n, hxn⟩ := hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n : ℕ)] with N hN
    have hn0 : 0 < (n : ℕ) := n.pos
    dsimp only [S]; rw [R.embedQFun_of_mem K u hxn, Finset.sum_eq_single ((n : ℕ) - 1)]
    · have hEq : p ((n : ℕ) - 1) = n := Subtype.ext (Nat.sub_add_cancel hn0)
      rw [hEq, Set.indicator_of_mem hxn, mul_one]
    · intro k _ hkne
      have hne : p k ≠ n := fun h ↦ hkne (by
        have hv : k + 1 = (n : ℕ) := congrArg PNat.val h; omega)
      rw [Set.indicator_of_notMem
        (Set.disjoint_right.mp (R.cellInterval_pairwiseDisjoint K hne) hxn), mul_zero]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · push Not at hx; rw [R.embedQFun_of_notMem K u hx]
    exact tendsto_const_nhds.congr fun N ↦ (Finset.sum_eq_zero fun k _ ↦ by
      rw [Set.indicator_of_notMem (hx (p k)), mul_zero]).symm

private lemma eLpNorm_embedQFun (K : ℕ+) (u : l2Seq) :
    eLpNorm (R.embedQFun K u) 2 (volume : Measure ℝ) = ENNReal.ofReal ‖u‖ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (R.aestronglyMeasurable_embedQFun K u)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hpt : ∀ x : ℝ, ‖R.embedQFun K u x‖ₑ ^ (2 : ℝ) =
      ∑' n : ℕ+, (R.cellInterval K n).indicator
        (fun _ ↦ ‖Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u n‖ₑ ^ (2 : ℝ)) x := fun x ↦ by
    by_cases hx : ∃ n : ℕ+, x ∈ R.cellInterval K n
    · obtain ⟨n, hxn⟩ := hx
      rw [R.embedQFun_of_mem K u hxn, tsum_eq_single n]
      · rw [Set.indicator_of_mem hxn]
      · intro m hmn
        rw [Set.indicator_of_notMem
          (Set.disjoint_right.mp (R.cellInterval_pairwiseDisjoint K hmn) hxn)]
    · push Not at hx
      rw [R.embedQFun_of_notMem K u hx, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two]
      simp [Set.indicator_of_notMem (hx _)]
  simp_rw [hpt]
  rw [lintegral_tsum fun n ↦
    (measurable_const.indicator (R.measurableSet_cellInterval K n)).aemeasurable]
  have hterm : ∀ n : ℕ+,
      ∫⁻ x, (R.cellInterval K n).indicator
        (fun _ ↦ ‖Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u n‖ₑ ^ (2 : ℝ)) x =
      ENNReal.ofReal (‖u n‖ ^ (2 : ℝ)) := fun n ↦ by
    rw [lintegral_indicator_const (R.measurableSet_cellInterval K n), R.volume_cellInterval,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rpow_quarter_pos K),
      Real.mul_rpow (rpow_quarter_pos K).le (norm_nonneg _),
      show ((K : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) = Real.sqrt K by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]; norm_num,
      mul_right_comm, mul_inv_cancel₀ (sqrt_pnat_pos K).ne', one_mul]
  simp_rw [hterm]
  have hsum : Summable fun n : ℕ+ ↦ ‖u n‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using u.2.summable (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by positivity)]
  congr 1
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, one_div]

lemma memLp_embedQFun (K : ℕ+) (u : l2Seq) :
    MemLp (R.embedQFun K u) 2 (volume : Measure ℝ) := by
  rw [memLp_iff, R.eLpNorm_embedQFun K u]; exact ENNReal.ofReal_lt_top

/-- The piecewise-constant embedding $Q_K : \ell^2(\mathbb{Z}_{>0}) \to L^2(\mathbb{R}; \mathbb{C})$
sending $u \mapsto \sum_{n \ge 1} u(n) e_n^{(K)}$ is a linear isometry. -/
def embedQ (K : ℕ+) : l2Seq →ₗᵢ[ℂ] l2Fun where
  toFun u := (R.memLp_embedQFun K u).toLp (R.embedQFun K u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(R.memLp_embedQFun K (u + v)).coeFn_toLp,
      Lp.coeFn_add ((R.memLp_embedQFun K u).toLp _) ((R.memLp_embedQFun K v).toLp _),
      (R.memLp_embedQFun K u).coeFn_toLp, (R.memLp_embedQFun K v).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : ∃ n : ℕ+, x ∈ R.cellInterval K n
    · obtain ⟨n, hxn⟩ := hx
      rw [R.embedQFun_of_mem K (u + v) hxn, R.embedQFun_of_mem K u hxn,
        R.embedQFun_of_mem K v hxn, lp.coeFn_add, Pi.add_apply, mul_add]
    · push Not at hx
      rw [R.embedQFun_of_notMem K (u + v) hx, R.embedQFun_of_notMem K u hx,
        R.embedQFun_of_notMem K v hx, add_zero]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(R.memLp_embedQFun K (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((R.memLp_embedQFun K u).toLp _),
      (R.memLp_embedQFun K u).coeFn_toLp] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    by_cases hx : ∃ n : ℕ+, x ∈ R.cellInterval K n
    · obtain ⟨n, hxn⟩ := hx
      rw [R.embedQFun_of_mem K (c • u) hxn, R.embedQFun_of_mem K u hxn,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    · push Not at hx
      rw [R.embedQFun_of_notMem K (c • u) hx, R.embedQFun_of_notMem K u hx, mul_zero]
  norm_map' u := by
    change ‖(R.memLp_embedQFun K u).toLp (R.embedQFun K u)‖ = ‖u‖
    rw [Lp.norm_toLp, R.eLpNorm_embedQFun K u, ENNReal.toReal_ofReal (norm_nonneg u)]

lemma coeFn_embedQ_ae (K : ℕ+) (u : l2Seq) :
    (R.embedQ K u : ℝ → ℂ) =ᵐ[volume] R.embedQFun K u :=
  (R.memLp_embedQFun K u).coeFn_toLp

lemma embedQ_apply_ae_mem (K : ℕ+) (u : l2Seq) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ+, x ∈ R.cellInterval K n →
      (R.embedQ K u : ℝ → ℂ) x = Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * u n := by
  filter_upwards [R.coeFn_embedQ_ae K u] with x hx n hxn
  exact hx.trans (R.embedQFun_of_mem K u hxn)

lemma embedQ_apply_ae_notMem (K : ℕ+) (u : l2Seq) :
    ∀ᵐ x ∂(volume : Measure ℝ), (∀ n : ℕ+, x ∉ R.cellInterval K n) →
      (R.embedQ K u : ℝ → ℂ) x = 0 := by
  filter_upwards [R.coeFn_embedQ_ae K u] with x hx hnot
  exact hx.trans (R.embedQFun_of_notMem K u hnot)

lemma embedQ_apply_ae (K : ℕ+) (u : l2Seq) :
    (R.embedQ K u : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∑' n : ℕ+, u n * (R.basisFunE K n : ℝ → ℂ) x := by
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ+,
      (R.basisFunE K n : ℝ → ℂ) x =
        Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) *
          (R.cellInterval K n).indicator (fun _ ↦ (1 : ℂ)) x :=
    ae_all_iff.mpr fun n ↦ R.coeFn_basisFunE_ae K n
  filter_upwards [R.coeFn_embedQ_ae K u, hall] with x hx hbasis
  rw [hx, R.embedQFun_def]
  exact tsum_congr fun n ↦ by rw [hbasis n]; ring

@[simp, grind =]
lemma embedQ_single (K n : ℕ+) :
    R.embedQ K (lp.single 2 n (1 : ℂ)) = R.basisFunE K n := by
  apply Lp.ext
  filter_upwards [R.coeFn_embedQ_ae K (lp.single 2 n (1 : ℂ)),
    R.coeFn_basisFunE_ae K n] with x h1 h2
  rw [h1, h2, R.embedQFun_def, tsum_eq_single n]
  · simp
  · intro m hmn; simp [lp.single_apply, hmn]

lemma embedQ_hasSum (K : ℕ+) (u : l2Seq) :
    HasSum (fun n : ℕ+ ↦ u n • R.basisFunE K n) (R.embedQ K u) := by
  have hs := (lp.hasSum_single ENNReal.ofNat_ne_top u).map (R.embedQ K).toLinearMap
    (R.embedQ K).continuous
  refine hs.congr_fun fun n ↦ ?_
  have hsm : lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n (u n) = u n • lp.single 2 n (1 : ℂ) := by
    ext m; simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  symm
  change R.embedQ K (lp.single 2 n (u n)) = u n • R.basisFunE K n
  rw [hsm, map_smul, R.embedQ_single]

lemma embedQ_eq_tsum (K : ℕ+) (u : l2Seq) :
    R.embedQ K u = ∑' n : ℕ+, u n • R.basisFunE K n :=
  (R.embedQ_hasSum K u).tsum_eq.symm

/-- Projection operator $P_K : L^2(\mathbb{R}; \mathbb{C}) \to \ell^2(\mathbb{Z}_{>0}; \mathbb{C})$
defined as the Hilbert-space adjoint of $Q_K$, with coordinates
$(P_K f)(n) = \int f(x) e_n^{(K)}(x)\,\mathrm{d}x$. -/
def projP (K : ℕ+) : l2Fun →L[ℂ] l2Seq :=
  (R.embedQ K).toContinuousLinearMap.adjoint

lemma projP_def (K : ℕ+) :
    R.projP K = (R.embedQ K).toContinuousLinearMap.adjoint := by rfl

/-- Adjoint relation $\langle Q_K u, f \rangle_{L^2} = \langle u, P_K f \rangle_{\ell^2}$. -/
theorem inner_embedQ_eq_inner_projP (K : ℕ+) (u : l2Seq) (f : l2Fun) :
    ⟪R.embedQ K u, f⟫_ℂ = ⟪u, R.projP K f⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (R.embedQ K).toContinuousLinearMap u f).symm

@[simp, grind =]
lemma projP_apply (K : ℕ+) (f : l2Fun) (n : ℕ+) :
    (R.projP K f) n = ⟪R.basisFunE K n, f⟫_ℂ := by
  have h := R.inner_embedQ_eq_inner_projP K (lp.single 2 n (1 : ℂ)) f
  rw [R.embedQ_single, lp.inner_single_left] at h
  simpa only [RCLike.inner_apply, map_one, mul_one] using h.symm

/-- Integral formula for `projP`:
$(P_K f)(n) = \int_{\mathbb{R}} e_n^{(K)}(x) f(x)\,\mathrm{d}x$. -/
theorem projP_apply_eq_integral (K : ℕ+) (f : l2Fun) (n : ℕ+) :
    (R.projP K f) n = ∫ x : ℝ, (R.basisFunE K n : ℝ → ℂ) x * (f : ℝ → ℂ) x := by
  rw [R.projP_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [R.coeFn_basisFunE_ae K n] with x hx
  rw [RCLike.inner_apply, hx, map_mul, Complex.conj_ofReal]
  by_cases hxn : x ∈ R.cellInterval K n
  · simp [Set.indicator_of_mem hxn, mul_comm]
  · simp [Set.indicator_of_notMem hxn]

/-- Cell-average formula for `projP`:
$(P_K f)(n) = K^{1/4} \int_{I_n^{(K)}} f(x)\,\mathrm{d}x$. -/
theorem projP_apply_eq_setIntegral (K : ℕ+) (f : l2Fun) (n : ℕ+) :
    (R.projP K f) n =
      Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * ∫ x in R.cellInterval K n, (f : ℝ → ℂ) x := by
  rw [R.projP_apply_eq_integral, ← integral_const_mul,
    ← integral_indicator (R.measurableSet_cellInterval K n)]
  refine integral_congr_ae ?_
  filter_upwards [R.coeFn_basisFunE_ae K n] with x hx
  rw [hx]; by_cases hxn : x ∈ R.cellInterval K n <;> simp [hxn]

lemma projP_toLp_apply_eq_setIntegral (K : ℕ+) {f : ℝ → ℂ} (hfLp : MemLp f 2 (volume : Measure ℝ))
    (n : ℕ+) :
    (R.projP K (hfLp.toLp f)) n =
      Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * ∫ x in R.cellInterval K n, f x := by
  rw [R.projP_apply_eq_setIntegral]; congr 1
  exact setIntegral_congr_ae (R.measurableSet_cellInterval K n)
    (hfLp.coeFn_toLp.mono fun _ hx _ ↦ hx)

/-- Left-inverse identity $P_K Q_K u = u$. -/
@[simp, grind =]
theorem projP_comp_embedQ (K : ℕ+) (u : l2Seq) :
    R.projP K (R.embedQ K u) = u := by
  apply ext_inner_left ℂ; intro v
  rw [← R.inner_embedQ_eq_inner_projP, (R.embedQ K).inner_map_map]

/-- Contraction bound $\|P_K f\|_{\ell^2} \le \|f\|_{L^2}$. -/
theorem norm_projP_le (K : ℕ+) (f : l2Fun) : ‖R.projP K f‖ ≤ ‖f‖ := by
  have hle : ‖R.projP K‖ ≤ 1 := by
    rw [R.projP_def, ContinuousLinearMap.adjoint.norm_map]
    exact (R.embedQ K).norm_toContinuousLinearMap_le
  exact (ContinuousLinearMap.le_opNorm (R.projP K) f).trans
    ((mul_le_mul_of_nonneg_right hle (norm_nonneg f)).trans_eq (one_mul _))

end Discretization

/-! ### 2. Strong Approximation by $Q_K P_K$ -/

section ApproximationQP

/-- For $f \in C^1(\mathbb{R}; \mathbb{C})$ with $\|f(x)\| + \|f'(x)\| \le A e^{-a|x|}$,
we have $\|f - Q_K P_K f\|_{L^2} \to 0$ as $K \to \infty$. -/
theorem tendsto_sub_embedQ_projP {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hbound : ∀ x : ℝ, ‖f x‖ + ‖deriv f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) :
    Tendsto (fun K : ℕ+ ↦ ‖hfLp.toLp f - R.embedQ K (R.projP K (hfLp.toLp f))‖) atTop (𝓝 0) := by
  have hcell_err : ∀ (K n : ℕ+) {x : ℝ}, x ∈ R.cellInterval K n →
      ‖R.embedQFun K (R.projP K (hfLp.toLp f)) x - f x‖ ≤
        (Real.sqrt K)⁻¹ * (A * Real.exp a) * Real.exp (-a * |x|) := by
    intro K n x hxn
    have hs := sqrt_pnat_pos K
    have hinv_le : (Real.sqrt K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt_pnat K)
    rw [R.embedQFun_of_mem K _ hxn, R.projP_toLp_apply_eq_setIntegral K hfLp n, ← mul_assoc,
      ← Complex.ofReal_mul, rpow_quarter_mul_self]
    have hconst : f x = (Real.sqrt K : ℂ) * ∫ _ in R.cellInterval K n, f x := by
      rw [setIntegral_const, Complex.real_smul, R.volume_real_cellInterval, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
    have hint_f : IntegrableOn f (R.cellInterval K n) (volume : Measure ℝ) :=
      hf.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hint_c : IntegrableOn (fun _ : ℝ ↦ f x) (R.cellInterval K n) (volume : Measure ℝ) :=
      integrableOn_const (hs := by rw [R.volume_cellInterval]; exact ENNReal.ofReal_ne_top)
    rw [hconst, ← mul_sub, ← integral_sub hint_f hint_c, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    have hpt : ∀ y ∈ R.cellInterval K n,
        ‖f y - f x‖ ≤ (Real.sqrt K)⁻¹ * (A * Real.exp a * Real.exp (-a * |x|)) := by
      intro y hyn
      have hyx_le : |y - x| ≤ (Real.sqrt K)⁻¹ := by
        rw [R.cellInterval_mem_iff] at hxn hyn
        have hwidth : (((n : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K) -
            (((n : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K) = (Real.sqrt K)⁻¹ := by
          field_simp [hs.ne']; ring
        rw [abs_le]; constructor <;> linarith
      have hderiv : ∀ z ∈ Set.uIcc x y, ‖deriv f z‖ ≤ A * Real.exp a * Real.exp (-a * |x|) := by
        intro z hz
        have hzx : |z - x| ≤ 1 := by
          have hz1 : |z - x| ≤ |y - x| := by
            rw [Set.mem_uIcc] at hz
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
          exact hz1.trans (hyx_le.trans hinv_le)
        have habs : |x| - 1 ≤ |z| := by
          have := abs_sub_abs_le_abs_sub x z; rw [abs_sub_comm x z] at this; linarith
        have h1 : ‖deriv f z‖ ≤ A * Real.exp (-a * |z|) := by linarith [hbound z, norm_nonneg (f z)]
        have hexp : Real.exp (-a * |z|) ≤ Real.exp a * Real.exp (-a * |x|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact h1.trans ((mul_le_mul_of_nonneg_left hexp hA.le).trans_eq (by ring))
      have hmv := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hf.differentiable one_ne_zero z) hderiv Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans ((mul_le_mul_of_nonneg_left hyx_le (by positivity)).trans_eq (by ring))
    have hint_le := norm_setIntegral_le_of_norm_le_const
      (by rw [R.volume_cellInterval]; exact ENNReal.ofReal_lt_top) hpt
    rw [R.volume_real_cellInterval] at hint_le
    calc Real.sqrt K * ‖∫ y in R.cellInterval K n, (f y - f x)‖
        ≤ Real.sqrt K * ((Real.sqrt K)⁻¹ * ((Real.sqrt K)⁻¹ *
            (A * Real.exp a * Real.exp (-a * |x|)))) :=
          mul_le_mul_of_nonneg_left (hint_le.trans_eq (by ring)) hs.le
      _ = (Real.sqrt K)⁻¹ * (A * Real.exp a) * Real.exp (-a * |x|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]; ring
  have hlim : Tendsto (fun K : ℕ+ ↦ eLpNorm (R.embedQFun K (R.projP K (hfLp.toLp f)) - f) 2
      (volume : Measure ℝ)) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
      (Eventually.of_forall fun K ↦ R.aestronglyMeasurable_embedQFun K _)
      ((memLp_exp_neg_mul_abs ha).const_mul (A * Real.exp a)) (C := 1) ?_ ?_
    · refine Eventually.of_forall fun K ↦ Eventually.of_forall fun x ↦ ?_
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      by_cases hx : ∃ n : ℕ+, x ∈ R.cellInterval K n
      · obtain ⟨n, hxn⟩ := hx
        have hinv : (Real.sqrt K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt_pnat K)
        exact (hcell_err K n hxn).trans
          (by nlinarith [mul_pos (mul_pos hA (Real.exp_pos a)) (Real.exp_pos (-a * |x|))])
      · push Not at hx
        rw [R.embedQFun_of_notMem K _ hx, zero_sub, norm_neg]
        have hf1 : ‖f x‖ ≤ A * Real.exp (-a * |x|) := by
          linarith [hbound x, norm_nonneg (deriv f x)]
        have he1 : (1 : ℝ) ≤ Real.exp a := Real.one_le_exp ha.le
        nlinarith [mul_pos hA (Real.exp_pos (-a * |x|))]
    · refine Eventually.of_forall fun x ↦ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub_tend : Tendsto (fun K : ℕ+ ↦
          (Real.sqrt K)⁻¹ * (A * Real.exp a) * Real.exp (-a * |x|)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun K : ℕ+ ↦ (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_pnatCast_atTop_atTop)
        simpa only [zero_mul] using
          (hinv.mul_const (A * Real.exp a)).mul_const (Real.exp (-a * |x|))
      refine squeeze_zero_norm' ?_ hsub_tend
      have ht : Tendsto (fun K : ℕ+ ↦ R.xStar * Real.sqrt K) atTop atTop :=
        Tendsto.const_mul_atTop R.xStar_pos
          (Real.tendsto_sqrt_atTop.comp tendsto_pnatCast_atTop_atTop)
      filter_upwards [ht.eventually_ge_atTop (1 - x)] with K hK
      have hhalf : (1 / 2 : ℝ) / Real.sqrt K ≤ 1 := by
        rw [div_le_one (sqrt_pnat_pos K)]; linarith [one_le_sqrt_pnat K]
      have hx_mem : x ∈ ⋃ n : ℕ+, R.cellInterval K n := by
        rw [R.iUnion_cellInterval K, Set.mem_Ici]; linarith
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_mem
      rw [Real.norm_eq_abs, abs_norm]; exact hcell_err K n hxn
  have hnorm_eq : ∀ K : ℕ+,
      ‖hfLp.toLp f - R.embedQ K (R.projP K (hfLp.toLp f))‖ =
        (eLpNorm (R.embedQFun K (R.projP K (hfLp.toLp f)) - f) 2 (volume : Measure ℝ)).toReal := by
    intro K; rw [norm_sub_rev, Lp.norm_def]; congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (R.embedQ K (R.projP K (hfLp.toLp f))) (hfLp.toLp f),
      R.coeFn_embedQ_ae K (R.projP K (hfLp.toLp f)), hfLp.coeFn_toLp] with x h1 h2 h3
    change ((R.embedQ K (R.projP K (hfLp.toLp f)) - hfLp.toLp f : l2Fun) : ℝ → ℂ) x = _
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  simp_rw [hnorm_eq]
  have hcont := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  simpa only [Function.comp_def, ENNReal.toReal_zero] using hcont

/-- For $f \in C^1(\mathbb{R}; \mathbb{C})$ with $\|f(x)\| + \|f'(x)\| \le A e^{-a|x|}$,
we have $\|P_K f\|_{\ell^2} \to \|f\|_{L^2}$ as $K \to \infty$. -/
theorem tendsto_norm_projP {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hbound : ∀ x : ℝ, ‖f x‖ + ‖deriv f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) :
    Tendsto (fun K : ℕ+ ↦ ‖R.projP K (hfLp.toLp f)‖) atTop (𝓝 ‖hfLp.toLp f‖) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
    (R.tendsto_sub_embedQ_projP hf ha hA hbound hfLp)
  rw [Real.norm_eq_abs, ← (R.embedQ K).norm_map (R.projP K (hfLp.toLp f)), abs_sub_comm]
  exact abs_norm_sub_norm_le (hfLp.toLp f) (R.embedQ K (R.projP K (hfLp.toLp f)))

end ApproximationQP

private lemma pnat_sub_one_cast {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℝ) = (n : ℝ) - 1 := by
  have h1 : 1 < (n : ℕ) := hn
  have hsub : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by simp [PNat.sub_coe, hn]
  rw [hsub, Nat.cast_sub (by omega : 1 ≤ (n : ℕ)), Nat.cast_one]

section DiscreteOpTailBounds

/-- Pointwise action of the symmetrized discrete generator $\tilde{L}^{(K)}$ on a sequence
$u : \mathbb{Z}_{>0} \to \mathbb{C}$ (`\label{LKL}`). -/
def discreteOpApply (K : ℕ+) (u : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * u (n + 1) +
    (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * u (n - 1) else 0) -
    ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * u n

lemma discreteOpApply_def (K : ℕ+) (u : ℕ+ → ℂ) (n : ℕ+) :
    R.discreteOpApply K u n =
      (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * u (n + 1) +
        (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * u (n - 1)
          else 0) -
        ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * u n := by rfl

theorem exp_decay_derivs_of_sum {f : ℝ → ℂ} {a A : ℝ}
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|)) :
    (∀ x : ℝ, ‖f x‖ ≤ A * Real.exp (-a * |x|)) ∧
      (∀ x : ℝ, ‖deriv f x‖ ≤ A * Real.exp (-a * |x|)) ∧
      (∀ x : ℝ, ‖deriv (deriv f) x‖ ≤ A * Real.exp (-a * |x|)) ∧
      (∀ x : ℝ, ‖iteratedDeriv 3 f x‖ ≤ A * Real.exp (-a * |x|)) := by
  have hj : ∀ j ∈ Finset.range 4, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|) :=
    fun j hj x ↦ (Finset.single_le_sum (f := fun i ↦ ‖iteratedDeriv i f x‖)
      (fun _ _ ↦ norm_nonneg _) hj).trans (hbound x)
  refine ⟨fun x ↦ by simpa only [iteratedDeriv_zero] using hj 0 (by decide) x,
    fun x ↦ by simpa only [iteratedDeriv_one] using hj 1 (by decide) x,
    fun x ↦ by
      have h2 := hj 2 (by decide) x
      rwa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2,
    fun x ↦ hj 3 (by decide) x⟩

theorem diffHO_exp_decay {f : ℝ → ℂ} {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|)) :
    ∃ B > 0, ∀ x : ℝ, ‖R.diffHO f x‖ ≤ B * Real.exp (-(a / 2) * |x|) := by
  obtain ⟨h0, _, h2, _⟩ := exp_decay_derivs_of_sum hbound
  let B : ℝ := R.b R.xStar * A + (R.rate1 ^ 2 / (4 * R.b R.xStar)) * (4 / a) ^ 2 * A +
    (R.rate1 / 2) * A
  have hb0 := R.b_pos R.xStar_pos; have hr0 := R.rate1_pos
  refine ⟨B, by positivity, fun x ↦ ?_⟩
  have hx2 : x ^ 2 * Real.exp (-(a / 2) * |x|) ≤ (4 / a) ^ 2 := by
    have hlin : (a / 4) * |x| ≤ Real.exp ((a / 4) * |x|) := by
      linarith [Real.add_one_le_exp ((a / 4) * |x|)]
    have hsq : ((a / 4) * |x|) ^ 2 ≤ Real.exp ((a / 2) * |x|) :=
      (pow_le_pow_left₀ (by positivity) hlin 2).trans_eq
        (by rw [sq, ← Real.exp_add]; congr 1; ring)
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos ((a / 2) * |x|))
    rw [mul_assoc, ← Real.exp_add, show -(a / 2) * |x| + (a / 2) * |x| = 0 by ring, Real.exp_zero,
      mul_one, show x ^ 2 = (4 / a) ^ 2 * ((a / 4) * |x|) ^ 2 by
        rw [mul_pow, sq_abs]; field_simp [ha.ne']]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hexp_le : Real.exp (-a * |x|) ≤ Real.exp (-(a / 2) * |x|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])
  have hsplit : Real.exp (-a * |x|) = Real.exp (-(a / 2) * |x|) * Real.exp (-(a / 2) * |x|) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [R.diffHO_def]
  have h1 : ‖(R.b R.xStar : ℂ) * deriv (deriv f) x‖ ≤
      R.b R.xStar * A * Real.exp (-(a / 2) * |x|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
    exact (mul_le_mul_of_nonneg_left ((h2 x).trans (mul_le_mul_of_nonneg_left hexp_le hA.le))
      hb0.le).trans_eq (by ring)
  have h2' : ‖((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) * f x‖ ≤
      (R.rate1 ^ 2 / (4 * R.b R.xStar)) * (4 / a) ^ 2 * A * Real.exp (-(a / 2) * |x|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 * ‖f x‖
        ≤ R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 * (A * Real.exp (-a * |x|)) :=
          mul_le_mul_of_nonneg_left (h0 x) (by positivity)
      _ = R.rate1 ^ 2 / (4 * R.b R.xStar) * (x ^ 2 * Real.exp (-(a / 2) * |x|)) * A *
            Real.exp (-(a / 2) * |x|) := by rw [hsplit]; ring
      _ ≤ _ := by gcongr
  have h3 : ‖((R.rate1 / 2 : ℝ) : ℂ) * f x‖ ≤ (R.rate1 / 2) * A * Real.exp (-(a / 2) * |x|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
    exact (mul_le_mul_of_nonneg_left ((h0 x).trans (mul_le_mul_of_nonneg_left hexp_le hA.le))
      (half_pos hr0).le).trans_eq (by ring)
  have htri : ‖(R.b R.xStar : ℂ) * deriv (deriv f) x -
        ((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) * f x +
        ((R.rate1 / 2 : ℝ) : ℂ) * f x‖ ≤
      ‖(R.b R.xStar : ℂ) * deriv (deriv f) x‖ +
        ‖((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) * f x‖ +
        ‖((R.rate1 / 2 : ℝ) : ℂ) * f x‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  dsimp only [B]; linarith

/-- Square-integrability of `R.diffHO f` for $f \in C^3(\mathbb{R}; \mathbb{C})$ with exponentially
decaying derivatives up to order $3$. -/
theorem memLp_diffHO_of_exp_decay {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|)) :
    MemLp (R.diffHO f) 2 (volume : Measure ℝ) := by
  obtain ⟨B, _, hdec⟩ := R.diffHO_exp_decay ha hA hbound
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (hf.deriv' (n := 2)).deriv' (n := 1)
  have hcont : Continuous (R.diffHO f) := by
    rw [show R.diffHO f = fun x : ℝ ↦ (R.b R.xStar : ℂ) * deriv (deriv f) x -
        ((R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2 : ℝ) : ℂ) * f x +
        ((R.rate1 / 2 : ℝ) : ℂ) * f x from funext (R.diffHO_def f)]
    exact ((continuous_const.mul hf2.continuous).sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))).mul
        hf.continuous)).add (continuous_const.mul hf.continuous)
  exact ((memLp_exp_neg_mul_abs (half_pos ha)).const_mul B).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hdec)

private lemma projP_cell_bound {f : ℝ → ℂ} {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) (K n : ℕ+) :
    ‖(R.projP K (hfLp.toLp f)) n‖ ≤
      ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (A * Real.exp a) *
        Real.exp (-a * |(n : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K|) := by
  obtain ⟨h0, _, _, _⟩ := exp_decay_derivs_of_sum hbound
  have hs := sqrt_pnat_pos K; have hq := rpow_quarter_pos K
  rw [R.projP_toLp_apply_eq_setIntegral K hfLp n, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq]
  let xn : ℝ := (n : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K
  have hpt : ∀ y ∈ R.cellInterval K n, ‖f y‖ ≤ A * Real.exp a * Real.exp (-a * |xn|) := by
    intro y hyn; rw [R.cellInterval_mem_iff] at hyn
    have hyx : |y - xn| ≤ 1 := by
      have hhalf : (1 / 2 : ℝ) / Real.sqrt K ≤ 1 := by
        rw [div_le_one hs]; linarith [one_le_sqrt_pnat K]
      dsimp only [xn]; rw [abs_le]; constructor <;> [
        linarith [show ((n : ℝ) - 1 / 2) / Real.sqrt K =
          (n : ℝ) / Real.sqrt K - (1 / 2) / Real.sqrt K by ring];
        linarith [show ((n : ℝ) + 1 / 2) / Real.sqrt K =
          (n : ℝ) / Real.sqrt K + (1 / 2) / Real.sqrt K by ring]]
    have habs : |xn| - 1 ≤ |y| := by
      have := abs_sub_abs_le_abs_sub xn y; rw [abs_sub_comm y xn] at hyx; linarith
    have hexp : Real.exp (-a * |y|) ≤ Real.exp a * Real.exp (-a * |xn|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact (h0 y).trans ((mul_le_mul_of_nonneg_left hexp hA.le).trans_eq (by ring))
  have hint := norm_setIntegral_le_of_norm_le_const
    (by rw [R.volume_cellInterval]; exact ENNReal.ofReal_lt_top) hpt
  rw [R.volume_real_cellInterval] at hint
  have hpow : (K : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt K)⁻¹ = ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← rpow_quarter_mul_self K, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  exact (mul_le_mul_of_nonneg_left hint hq.le).trans_eq (by rw [← hpow]; ring)

theorem discreteOpApply_tail_bound {f : ℝ → ℂ} {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) :
    ∃ M > 0, ∀ (K n : ℕ+),
      ‖R.discreteOpApply K (R.projP K (hfLp.toLp f)) n‖ ≤
        M * (K : ℝ) ^ (3 / 4 : ℝ) *
          Real.exp (-(3 * a / 4) * |(n : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K|) := by
  obtain ⟨C₀, hC₀, hgrow⟩ := R.exists_add_le_mul_exp (ε := a / 4) (by positivity)
  let M : ℝ := 3 * C₀ * Real.exp ((a / 4) * (R.xStar + 1)) * (A * Real.exp (2 * a))
  refine ⟨M, by positivity, fun K n ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hs := sqrt_pnat_pos K; have hs1 : (1 : ℝ) ≤ Real.sqrt K := one_le_sqrt_pnat K
  let xn : ℝ := (n : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K
  have harg : ((n + 1 : ℕ+) : ℝ) / K ≤ |xn| + R.xStar + 1 := by
    have hn1 : ((n + 1 : ℕ+) : ℝ) / K = xn / Real.sqrt K + R.xStar + (K : ℝ)⁻¹ := by
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; dsimp only [xn]
      have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
      field_simp [hs.ne', hKpos.ne']; nlinarith
    have h1 : xn / Real.sqrt K ≤ |xn| := (div_le_div_of_nonneg_right (le_abs_self _) hs.le).trans <|
      (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs1).trans_eq (div_one _)
    have h2 : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast K.pos)
    linarith
  let B_rate : ℝ := (K : ℝ) * (C₀ * Real.exp ((a / 4) * (R.xStar + 1))) * Real.exp ((a / 4) * |xn|)
  have hB_pos : 0 < B_rate := by positivity
  have hrate_max : R.lambdaRate K n + R.muRate K (n + 1) ≤ B_rate := by
    have hmono : R.b ((n : ℝ) / K) ≤ R.b (((n + 1 : ℕ+) : ℝ) / K) :=
      R.b_mono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
        (div_le_div_of_nonneg_right (by
          simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith) hKpos.le)
    have hexp : Real.exp ((a / 4) * (((n + 1 : ℕ+) : ℝ) / K)) ≤
        Real.exp ((a / 4) * (R.xStar + 1)) * Real.exp ((a / 4) * |xn|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    rw [R.lambdaRate_def, R.muRate_def, ← mul_add]; dsimp only [B_rate]
    calc (K : ℝ) * (R.b ((n : ℝ) / K) + R.d (((n + 1 : ℕ+) : ℝ) / K))
        ≤ (K : ℝ) * (R.b (((n + 1 : ℕ+) : ℝ) / K) + R.d (((n + 1 : ℕ+) : ℝ) / K)) := by gcongr
      _ ≤ (K : ℝ) * (C₀ * Real.exp ((a / 4) * (((n + 1 : ℕ+) : ℝ) / K))) :=
          mul_le_mul_of_nonneg_left (hgrow _ (by positivity)) hKpos.le
      _ ≤ (K : ℝ) * (C₀ * (Real.exp ((a / 4) * (R.xStar + 1)) * Real.exp ((a / 4) * |xn|))) := by
          gcongr
      _ = _ := by ring
  have hlam_le : R.lambdaRate K n ≤ B_rate := by linarith [R.muRate_pos K (n + 1)]
  have hmu1_le : R.muRate K (n + 1) ≤ B_rate := by linarith [R.lambdaRate_pos K n]
  have hmu_le : R.muRate K n ≤ R.muRate K (n + 1) :=
    R.muRate_mono K (by change (n : ℕ) ≤ (n : ℕ) + 1; omega)
  let U_bd : ℝ := ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (A * Real.exp (2 * a)) * Real.exp (-a * |xn|)
  have hu_shift : ∀ m : ℕ+, |((m : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K) - xn| ≤ 1 →
      ‖(R.projP K (hfLp.toLp f)) m‖ ≤ U_bd := by
    intro m hm
    have habs : |xn| - 1 ≤ |(m : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K| := by
      have := abs_sub_abs_le_abs_sub xn ((m : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K)
      rw [abs_sub_comm ((m : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K) xn] at hm; linarith
    have hexp : Real.exp (-a * |(m : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K|) ≤
        Real.exp a * Real.exp (-a * |xn|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact ((R.projP_cell_bound ha hA hbound hfLp K m).trans
      (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by
        dsimp only [U_bd]
        rw [show Real.exp (2 * a) = Real.exp a * Real.exp a by rw [← Real.exp_add]; ring_nf]; ring)
  have hinv_le : (Real.sqrt K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have ht1 : ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) *
      (R.projP K (hfLp.toLp f)) (n + 1)‖ ≤ B_rate * U_bd := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul ((Real.sqrt_le_sqrt (mul_le_mul hlam_le hmu1_le (R.muRate_pos _ _).le
      hB_pos.le)).trans_eq (Real.sqrt_mul_self hB_pos.le)) (hu_shift (n + 1) ?_) (norm_nonneg _)
      hB_pos.le
    rw [show (((n + 1 : ℕ+) : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K) - xn = (Real.sqrt K)⁻¹ by
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
      dsimp only [xn]; field_simp [hs.ne']; ring, abs_of_pos (inv_pos.mpr hs)]; exact hinv_le
  have ht2 : ‖if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) *
      (R.projP K (hfLp.toLp f)) (n - 1) else 0‖ ≤ B_rate * U_bd := by
    split_ifs with hn
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hlam_p : R.lambdaRate K (n - 1) ≤ R.lambdaRate K n :=
        R.lambdaRate_mono K (by
          have h1 : 1 < (n : ℕ) := hn
          change ((n - 1 : ℕ+) : ℕ) ≤ (n : ℕ); simp [PNat.sub_coe, hn])
      refine mul_le_mul ((Real.sqrt_le_sqrt (mul_le_mul (hlam_p.trans hlam_le)
        (hmu_le.trans hmu1_le) (R.muRate_pos _ _).le hB_pos.le)).trans_eq
        (Real.sqrt_mul_self hB_pos.le)) (hu_shift (n - 1) ?_) (norm_nonneg _) hB_pos.le
      rw [show (((n - 1 : ℕ+) : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K) - xn = -(Real.sqrt K)⁻¹ by
        rw [pnat_sub_one_cast hn]; dsimp only [xn]; field_simp [hs.ne']; ring,
        abs_neg, abs_of_pos (inv_pos.mpr hs)]; exact hinv_le
    · rw [norm_zero]; positivity
  have ht3 : ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) *
      (R.projP K (hfLp.toLp f)) n‖ ≤ B_rate * U_bd := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (add_pos (R.lambdaRate_pos K n) (R.muRate_pos K n))]
    exact mul_le_mul (by linarith) (hu_shift n (by simp [xn])) (norm_nonneg _) hB_pos.le
  have hK34 : (K : ℝ) * ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ = (K : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_neg hKpos.le, ← Real.rpow_one_add' hKpos.le (by norm_num)]; norm_num
  have hprod : 3 * (B_rate * U_bd) =
      M * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 * a / 4) * |xn|) := by
    dsimp only [B_rate, U_bd, M]
    calc 3 * ((K : ℝ) * (C₀ * Real.exp ((a / 4) * (R.xStar + 1))) * Real.exp ((a / 4) * |xn|) *
          (((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (A * Real.exp (2 * a)) * Real.exp (-a * |xn|)))
        = 3 * C₀ * Real.exp ((a / 4) * (R.xStar + 1)) * (A * Real.exp (2 * a)) *
            ((K : ℝ) * ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹) *
            (Real.exp ((a / 4) * |xn|) * Real.exp (-a * |xn|)) := by ring
      _ = _ := by rw [hK34, ← Real.exp_add]; congr 2; ring
  change ‖R.discreteOpApply K (R.projP K (hfLp.toLp f)) n‖ ≤
    M * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 * a / 4) * |xn|)
  rw [R.discreteOpApply_def]
  have htri : ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) *
          (R.projP K (hfLp.toLp f)) (n + 1) +
        (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) *
            (R.projP K (hfLp.toLp f)) (n - 1) else 0) -
        ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * (R.projP K (hfLp.toLp f)) n‖ ≤
      ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) *
          (R.projP K (hfLp.toLp f)) (n + 1)‖ +
        ‖if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) *
            (R.projP K (hfLp.toLp f)) (n - 1) else 0‖ +
        ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * (R.projP K (hfLp.toLp f)) n‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- For $f \in L^2(\mathbb{R}; \mathbb{C})$ with exponentially decaying derivatives up to order $3$,
$\tilde{L}^{(K)} P_K f$ belongs to $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ for every $K \ge 1$. -/
theorem memℓp_discreteOpApply_projP {f : ℝ → ℂ} {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) (K : ℕ+) :
    Memℓp (R.discreteOpApply K (R.projP K (hfLp.toLp f))) 2 := by
  obtain ⟨M, _, htail⟩ := R.discreteOpApply_tail_bound ha hA hbound hfLp
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]; simp only [ENNReal.toReal_ofNat]
  let e : ℕ ≃ ℕ+ := ⟨fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, fun n ↦ (n : ℕ) - 1,
    fun _ ↦ by simp, fun ⟨_, hm⟩ ↦ Subtype.ext (by simp; omega)⟩
  rw [← e.summable_iff]
  have hr_pos : 0 < 3 * a / (2 * Real.sqrt K) := div_pos (by positivity) (by positivity)
  have hgeom : Summable fun k : ℕ ↦ (Real.exp (-(3 * a / (2 * Real.sqrt K)))) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  let C_K : ℝ := (M * (K : ℝ) ^ (3 / 4 : ℝ)) ^ 2 *
    Real.exp ((3 * a / 2) * R.xStar * Real.sqrt K)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun k ↦ ?_)
    (hgeom.mul_left C_K)
  dsimp only [Function.comp_apply]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have habs : ((k : ℝ) + 1) / Real.sqrt K - R.xStar * Real.sqrt K ≤
      |(e k : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K| := by
    change ((k : ℝ) + 1) / Real.sqrt K - R.xStar * Real.sqrt K ≤
      |((k + 1 : ℕ) : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K|
    push_cast; exact le_abs_self _
  calc ‖R.discreteOpApply K (R.projP K (hfLp.toLp f)) (e k)‖ ^ 2
      ≤ (M * (K : ℝ) ^ (3 / 4 : ℝ) *
          Real.exp (-(3 * a / 4) * |(e k : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (htail K (e k)) 2
    _ = (M * (K : ℝ) ^ (3 / 4 : ℝ)) ^ 2 *
          Real.exp (-(3 * a / 2) * |(e k : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K|) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    _ ≤ (M * (K : ℝ) ^ (3 / 4 : ℝ)) ^ 2 *
          Real.exp (-(3 * a / 2) * (((k : ℝ) + 1) / Real.sqrt K - R.xStar * Real.sqrt K)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left habs (by linarith))) (sq_nonneg _)
    _ ≤ C_K * (Real.exp (-(3 * a / (2 * Real.sqrt K)))) ^ k := by
        rw [← Real.exp_nat_mul]; dsimp only [C_K]; rw [mul_assoc, ← Real.exp_add]; gcongr
        have hs := (sqrt_pnat_pos K).ne'
        have hpos_step : 0 ≤ (3 * a / 2) / Real.sqrt K := by positivity
        have hdiff : -(3 * a / 2) * (((k : ℝ) + 1) / Real.sqrt K - R.xStar * Real.sqrt K) =
            (3 * a / 2) * R.xStar * Real.sqrt K + (k : ℝ) * -(3 * a / (2 * Real.sqrt K)) -
              (3 * a / 2) / Real.sqrt K := by field_simp [hs]; ring
        linarith

end DiscreteOpTailBounds

end BirthDeathRates

end Papers.arxiv_2204_10748

end
