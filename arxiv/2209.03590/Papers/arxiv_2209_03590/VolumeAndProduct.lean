/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Karlsson, Massimiliano Pallich,
   "Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
   $\mathbb{Z}/n\mathbb{Z}$", arXiv:2209.03590, https://arxiv.org/abs/2209.03590. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2209_03590.Defs
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.SpecialFunctions.BetaProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Sphere Volumes and the Product Formula for $\zeta_{\mathbb{Z}}(s)$

Formalization of Theorems 1 and 2 and the Catalan number product specialization from
Karlsson and Pallich, *Volumes of spheres and special values of zeta functions of $\mathbb{Z}$
and $\mathbb{Z}/n\mathbb{Z}$* (`arXiv:2209.03590`), Sections 1 and 2, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2209_03590.roundSphereVolume_zero`,
  `roundSphereVolume_div_pred`, `roundSphereVolume_eq_two_mul_prod_completedZetaZ`,
  `euclideanHausdorffMeasure_unitSphere_eq_ofReal_prod_completedZetaZ`:
  Theorem 1 expressing the $n$-dimensional volume of the unit sphere
  $S^n \subset \mathbb{R}^{n+1}$ as $\mathrm{vol}(S^n) = 2 \prod_{k=0}^{n-1} Z(-k)$, together with
  the low-dimensional values $Z(0) = \pi$, $Z(-1) = 2$, $Z(-2) = \pi/2$, and $\mathrm{vol}(S^n)$
  for $n = 0, 1, 2, 3$.
* `Papers.arxiv_2209_03590.hasProd_zetaZ`, `zetaZ_eq_tprod`, `hasProd_zetaZ_inv`,
  `hasProd_zetaZ_punctured`:
  Theorem 2 giving the infinite product $\zeta_{\mathbb{Z}}(s) = \prod_{k=1}^\infty
  (k - s)^2 / (k (k - 2s))$, its reciprocal form covering positive half-integers, and the
  punctured product at positive integers.
* `Papers.arxiv_2209_03590.zetaZ_natCast_succ`,
  `tendsto_norm_zetaZ_nhdsNE_pos_half_int`:
  zeros of $\zeta_{\mathbb{Z}}(s)$ at positive integers and poles at positive half-integers.
* `Papers.arxiv_2209_03590.catalan_eq_div_zetaZ_neg_nat`,
  `hasProd_catalan_mul_succ`, `catalan_eq_tprod_zetaZ`, `catalan_eq_prod_Icc`:
  specialization at $s = -m$ recovering the infinite and finite product expressions for the
  Catalan numbers $C_m = \prod_{k=2}^m (m + k) / k$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.03590`), Sections 1 and 2:
* Lines 140–146, 214–231: `roundSphereVolume_zero`, `roundSphereVolume_div_pred`,
  `roundSphereVolume_eq_two_mul_prod_completedZetaZ`,
  `euclideanHausdorffMeasure_unitSphere_eq_ofReal_prod_completedZetaZ`.
* Lines 158–159, 219: `completedZetaZ_zero`, `completedZetaZ_neg_one`, `completedZetaZ_neg_two`,
  `roundSphereVolume_one`, `roundSphereVolume_two`, `roundSphereVolume_three`.
* Lines 172–182, 233–248: `hasProd_zetaZ`, `zetaZ_eq_tprod`, `hasProd_zetaZ_inv`,
  `hasProd_zetaZ_punctured`, `zetaZ_natCast_succ`, `tendsto_norm_zetaZ_nhdsNE_pos_half_int`.
* Lines 160–168, 182–186, 250–261: `catalan_eq_div_zetaZ_neg_nat`, `hasProd_catalan_mul_succ`,
  `catalan_eq_tprod_zetaZ`, `catalan_eq_prod_Icc`.

## Formalization Notes

None.
-/

public section

open scoped Real BigOperators Topology
open Complex Filter MeasureTheory

namespace Papers.arxiv_2209_03590

/-! ### 1. Sphere Volume Ratio and Theorem 1 -/

/-- The $0$-dimensional volume of the unit sphere $S^0 \subset \mathbb{R}^1$ is $2$. -/
theorem roundSphereVolume_zero : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp [hpi]

/-- Ratio of consecutive unit sphere volumes in terms of the completed spectral zeta function:
for $n \ge 1$, $\mathrm{vol}(S^n) / \mathrm{vol}(S^{n-1}) = Z(-n + 1)$. -/
theorem roundSphereVolume_div_pred {n : ℕ} (hn : 1 ≤ n) :
    ((TauCeti.roundSphereVolume n / TauCeti.roundSphereVolume (n - 1) : ℝ) : ℂ) =
      completedZetaZ (-(n : ℂ) + 1) := by
  have hn_cast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  have hratio_real :
      TauCeti.roundSphereVolume n / TauCeti.roundSphereVolume (n - 1) =
        Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma n,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1), hn_cast]
    have hpi_pow :
        Real.pi ^ (((n : ℝ) + 1) / 2) = Real.sqrt Real.pi * Real.pi ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1
      ring
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    have hGn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hGn1_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have hGn_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hGn_pos)
    have hGn1_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hGn1_pos)
    rw [hpi_pow]
    field_simp [hpi_ne, hGn_ne, hGn1_ne]
  have harg : (-(n : ℂ) + 1) = ((-(n : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hratio_real, harg, completedZetaZ_ofReal]
  congr 1
  have h1 : (1 - (-(n : ℝ) + 1)) / 2 = (n : ℝ) / 2 := by ring
  have h2 : 1 - (-(n : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 := by ring
  rw [h1, h2]

/-- **Theorem 1** (volume of the unit sphere $S^n$): for $n \ge 1$,
$$\mathrm{vol}(S^n) = 2 \prod_{k=0}^{n-1} Z(-k).$$ -/
theorem roundSphereVolume_eq_two_mul_prod_completedZetaZ {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.roundSphereVolume n : ℂ) =
      2 * ∏ k ∈ Finset.range n, completedZetaZ (-(k : ℂ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hratio := roundSphereVolume_div_pred (n := 1) le_rfl
    have hvol0 : (TauCeti.roundSphereVolume 0 : ℂ) = 2 := by
      exact_mod_cast roundSphereVolume_zero
    simp only [Nat.sub_self, Nat.cast_one, neg_add_cancel, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, neg_zero] at hratio ⊢
    rw [Complex.ofReal_div, hvol0] at hratio
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    rw [← hratio, mul_div_cancel₀ _ h2]
  | succ k hk ih =>
    have hratio := roundSphereVolume_div_pred (n := k + 1) (by omega)
    have hk_ne : (TauCeti.roundSphereVolume k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (TauCeti.roundSphereVolume_pos k))
    have harg : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by
      push_cast
      ring
    simp only [Nat.add_sub_cancel] at hratio
    rw [Complex.ofReal_div, harg] at hratio
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← hratio, mul_div_cancel₀ _ hk_ne]

/-- Normalized $n$-dimensional Euclidean Hausdorff measure of the unit sphere in any
$(n + 1)$-dimensional real inner product space expressed via the completed spectral zeta
product. -/
theorem euclideanHausdorffMeasure_unitSphere_eq_ofReal_prod_completedZetaZ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 1 ≤ n) (hE : Module.finrank ℝ E = n + 1) :
    MeasureTheory.Measure.euclideanHausdorffMeasure n (Metric.sphere (0 : E) 1) =
      ENNReal.ofReal ((2 * ∏ k ∈ Finset.range n, completedZetaZ (-(k : ℂ))).re) := by
  rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hE]
  congr 1
  have h := congrArg Complex.re (roundSphereVolume_eq_two_mul_prod_completedZetaZ hn)
  simpa using h

/-- Special value $Z(0) = \pi$. -/
theorem completedZetaZ_zero : completedZetaZ 0 = Real.pi := by
  have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by norm_num
  rw [h0, completedZetaZ_ofReal]
  norm_num [Real.Gamma_one_half_eq]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt Real.pi_pos)]

/-- Special value $Z(-1) = 2$. -/
theorem completedZetaZ_neg_one : completedZetaZ (-1) = 2 := by
  have hm1 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  rw [hm1, completedZetaZ_ofReal]
  norm_num
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  push_cast
  field_simp [hpi]

/-- Special value $Z(-2) = \pi / 2$. -/
theorem completedZetaZ_neg_two : completedZetaZ (-2) = Real.pi / 2 := by
  have hm2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  rw [hm2, completedZetaZ_ofReal]
  norm_num
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)
  rw [← Complex.ofReal_mul]
  calc
    ((Real.sqrt Real.pi * (1 / 2 * Real.sqrt Real.pi) : ℝ) : ℂ)
        = (((1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.sqrt Real.pi) : ℝ) : ℂ) := by
          congr 1; ring
    _ = (Real.pi : ℂ) / 2 := by rw [hsq]; push_cast; ring

/-- The $1$-dimensional volume of the unit circle $S^1$ is $2\pi$. -/
theorem roundSphereVolume_one : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  have h := roundSphereVolume_eq_two_mul_prod_completedZetaZ (n := 1) le_rfl
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, neg_zero,
    completedZetaZ_zero] at h
  exact_mod_cast h

/-- The $2$-dimensional surface area of the unit sphere $S^2$ is $4\pi$. -/
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  have h := roundSphereVolume_eq_two_mul_prod_completedZetaZ (n := 2) (by norm_num)
  rw [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton] at h
  simp only [Nat.cast_zero, neg_zero, Nat.cast_one, completedZetaZ_zero,
    completedZetaZ_neg_one] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul] at hre
  linarith

/-- The $3$-dimensional volume of the unit sphere $S^3$ is $2\pi^2$. -/
theorem roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  have h := roundSphereVolume_eq_two_mul_prod_completedZetaZ (n := 3) (by norm_num)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_one,
    Finset.prod_singleton] at h
  simp only [Nat.cast_zero, neg_zero, Nat.cast_one, Nat.cast_ofNat, completedZetaZ_zero,
    completedZetaZ_neg_one, completedZetaZ_neg_two] at h
  have h' : (TauCeti.roundSphereVolume 3 : ℂ) = ((2 * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact Complex.ofReal_injective h'

/-! ### 2. Theorem 2: Product Formula, Zeros, and Poles of $\zeta_{\mathbb{Z}}(s)$ -/

/-- **Theorem 2** (infinite product formula for $\zeta_{\mathbb{Z}}(s)$):
whenever $2s \notin \mathbb{N}_+$,
$$\zeta_{\mathbb{Z}}(s) = \prod_{k=1}^\infty \frac{(k - s)^2}{k (k - 2s)}.$$ -/
theorem hasProd_zetaZ {s : ℂ} (hs : ∀ k : ℕ+, 2 * s ≠ (k : ℂ)) :
    HasProd (fun k : ℕ+ ↦ ((k : ℂ) - s) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * s))) (zetaZ s) := by
  rw [zetaZ_def]
  exact Complex.hasProd_Gamma_one_sub_two_mul_div_Gamma_sq hs

/-- Infinite product representation of $\zeta_{\mathbb{Z}}(s)$ via `tprod`. -/
theorem zetaZ_eq_tprod {s : ℂ} (hs : ∀ k : ℕ+, 2 * s ≠ (k : ℂ)) :
    zetaZ s = ∏' k : ℕ+, ((k : ℂ) - s) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * s)) :=
  (hasProd_zetaZ hs).tprod_eq.symm

/-- Reciprocal infinite product formula for $\zeta_{\mathbb{Z}}(s)^{-1}$, valid for all
$s \notin \mathbb{N}_+$ (in particular at every positive half-integer $s = m + 1/2$). -/
theorem hasProd_zetaZ_inv {s : ℂ} (hs : ∀ k : ℕ+, s ≠ (k : ℂ)) :
    HasProd (fun k : ℕ+ ↦ (k : ℂ) * ((k : ℂ) - 2 * s) / ((k : ℂ) - s) ^ 2) ((zetaZ s)⁻¹) := by
  rw [zetaZ_def]
  exact Complex.hasProd_Gamma_sq_mul_inv_Gamma_one_sub_two_mul hs

/-- Punctured infinite product interpretation at every positive integer $s = m \ge 1$, omitting
the double zero at $k = m$ and the simple pole at $k = 2m$:
$$\prod_{\substack{k \ge 1 \\ k \neq m,\, 2m}} \frac{(k - m)^2}{k (k - 2m)}
  = \frac{4}{\binom{2m}{m}}.$$ -/
theorem hasProd_zetaZ_punctured {m : ℕ} (hm : 1 ≤ m) :
    HasProd
      (fun k : {k : ℕ+ // (k : ℕ) ≠ m ∧ (k : ℕ) ≠ 2 * m} ↦
        ((k : ℂ) - m) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * m)))
      (4 / ((2 * m).choose m : ℂ)) :=
  Complex.hasProd_Gamma_one_sub_two_mul_div_Gamma_sq_punctured hm

/-- Zeros of $\zeta_{\mathbb{Z}}(s)$ at positive integers: $\zeta_{\mathbb{Z}}(m + 1) = 0$
for every $m \in \mathbb{N}$. -/
theorem zetaZ_natCast_succ (m : ℕ) : zetaZ ((m + 1 : ℕ) : ℂ) = 0 := by
  rw [zetaZ_def]
  have harg : (1 : ℂ) - ((m + 1 : ℕ) : ℂ) = -(m : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]

/-- Residue of `Complex.Gamma` at a non-positive integer $-m$:
$(z + m) \Gamma(z) \to (-1)^m / m!$ as $z \to -m$ with $z \neq -m$. -/
private lemma tendsto_add_nat_mul_Gamma_nhdsNE (m : ℕ) :
    Tendsto (fun z : ℂ ↦ (z + (m : ℂ)) * Complex.Gamma z)
      (𝓝[≠] (-(m : ℂ))) (𝓝 ((-1 : ℂ) ^ m / (m.factorial : ℂ))) := by
  induction m with
  | zero =>
    simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ m ih =>
    have hshift :
        Tendsto (fun z : ℂ ↦ z + 1) (𝓝[≠] (-((m + 1 : ℕ) : ℂ))) (𝓝[≠] (-(m : ℂ))) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ z + 1) (-((m + 1 : ℕ) : ℂ)) :=
        (continuous_id.add continuous_const).continuousAt
      have heq : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
      rw [tendsto_nhdsWithin_iff]
      refine ⟨heq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro h0
      exact hz (by linear_combination h0 - heq)
    have hcomp := ih.comp hshift
    have hinv :
        Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[≠] (-((m + 1 : ℕ) : ℂ)))
          (𝓝 ((-((m + 1 : ℕ) : ℂ))⁻¹)) := by
      have hne : -((m + 1 : ℕ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      exact (continuousAt_inv₀ hne).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hinv.mul hcomp
    have hlim :
        (-((m + 1 : ℕ) : ℂ))⁻¹ * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) =
          (-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ) := by
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hm1, hfac]
    rw [hlim] at hprod
    refine hprod.congr' ?_
    have hmem : {z : ℂ | z ≠ 0} ∈ 𝓝 (-((m + 1 : ℕ) : ℂ)) :=
      isOpen_ne.mem_nhds (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
    filter_upwards [nhdsWithin_le_nhds hmem] with z hz
    dsimp only [Function.comp_apply]
    have hadd : z + 1 + (m : ℂ) = z + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one z hz]
    field_simp [hz]

/-- Poles of $\zeta_{\mathbb{Z}}(s)$ at positive half-integers: for every $m \in \mathbb{N}$,
$\|\zeta_{\mathbb{Z}}(s)\| \to \infty$ as $s \to m + 1/2$ with $s \neq m + 1/2$. -/
theorem tendsto_norm_zetaZ_nhdsNE_pos_half_int (m : ℕ) :
    Tendsto (fun s : ℂ ↦ ‖zetaZ s‖) (𝓝[≠] ((m : ℂ) + 1 / 2)) atTop := by
  set s₀ : ℂ := (m : ℂ) + 1 / 2
  have hshift : Tendsto (fun s : ℂ ↦ 1 / 2 - s) (𝓝[≠] s₀) (𝓝[≠] (-(m : ℂ))) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ 1 / 2 - s) s₀ :=
      (continuous_const.sub continuous_id).continuousAt
    have heq : (1 / 2 : ℂ) - s₀ = -(m : ℂ) := by simp only [s₀]; ring
    rw [tendsto_nhdsWithin_iff]
    refine ⟨heq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
    intro h0
    exact hs (by linear_combination -h0 + heq)
  have hGres :
      Tendsto (fun s : ℂ ↦ (s₀ - s) * Complex.Gamma (1 / 2 - s))
        (𝓝[≠] s₀) (𝓝 ((-1 : ℂ) ^ m / (m.factorial : ℂ))) := by
    have h := (tendsto_add_nat_mul_Gamma_nhdsNE m).comp hshift
    refine h.congr fun s ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    simp only [s₀]
    ring
  have h1s0 : ∀ k : ℕ, (1 : ℂ) - s₀ ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [s₀, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.natCast_re,
      Complex.div_ofNat_re, Complex.neg_re] at hre
    have h2 : (2 * (k : ℝ) + 1 : ℝ) = 2 * (m : ℝ) := by linarith
    have hnat : 2 * k + 1 = 2 * m := by exact_mod_cast h2
    omega
  have hGden_ne : Complex.Gamma (1 - s₀) ≠ 0 := Complex.Gamma_ne_zero h1s0
  have hpref_cont : ContinuousAt
      (fun s : ℂ ↦ (4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        (Complex.Gamma (1 - s))⁻¹) s₀ := by
    refine ContinuousAt.mul ?_ ?_
    · refine ContinuousAt.mul ?_ continuousAt_const
      have h4fun : (fun s : ℂ ↦ (4 : ℂ) ^ (-s)) = fun s ↦ Complex.exp (Complex.log 4 * -s) := by
        ext s
        exact Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (-s)
      rw [h4fun]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul continuous_neg)).continuousAt
    · refine ContinuousAt.inv₀ ?_ hGden_ne
      exact (Complex.continuousAt_Gamma (1 - s₀) h1s0).comp
        (continuous_const.sub continuous_id).continuousAt
  set c : ℂ :=
    (4 : ℂ) ^ (-s₀) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (Complex.Gamma (1 - s₀))⁻¹ *
      ((-1 : ℂ) ^ m / (m.factorial : ℂ))
  have hc_ne : c ≠ 0 := by
    have h4 : (4 : ℂ) ^ (-s₀) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
      exact Complex.exp_ne_zero _
    have hpi : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      exact Complex.exp_ne_zero _
    have hres : (-1 : ℂ) ^ m / (m.factorial : ℂ) ≠ 0 :=
      div_ne_zero (pow_ne_zero m (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hpi) (inv_ne_zero hGden_ne)) hres
  have hmul_lim : Tendsto (fun s : ℂ ↦ (s₀ - s) * zetaZ s) (𝓝[≠] s₀) (𝓝 c) := by
    have h := (hpref_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hGres
    refine h.congr fun s ↦ ?_
    rw [zetaZ_def]
    ring
  have hinv_norm : Tendsto (fun s : ℂ ↦ ‖s₀ - s‖⁻¹) (𝓝[≠] s₀) atTop := by
    have hsub_zero : Tendsto (fun s : ℂ ↦ ‖s₀ - s‖) (𝓝[≠] s₀) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℂ ↦ ‖s₀ - s‖) s₀ :=
          continuous_norm.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_Ioi, norm_pos_iff, sub_ne_zero]
        exact Ne.symm hs
    exact tendsto_inv_nhdsGT_zero.comp hsub_zero
  have hprod_atTop :
      Tendsto (fun s : ℂ ↦ ‖(s₀ - s) * zetaZ s‖ * ‖s₀ - s‖⁻¹) (𝓝[≠] s₀) atTop :=
    Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hc_ne) (hmul_lim.norm) hinv_norm
  refine hprod_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : ‖s₀ - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hs))
  rw [norm_mul, mul_comm ‖s₀ - s‖ ‖zetaZ s‖, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-! ### 3. Catalan Number Specialization -/

/-- Relation between the Catalan number $C_m$ and $\zeta_{\mathbb{Z}}(-m)$:
$$C_m = \frac{1}{m + 1} \zeta_{\mathbb{Z}}(-m).$$ -/
theorem catalan_eq_div_zetaZ_neg_nat (m : ℕ) :
    (catalan m : ℂ) = ((m : ℂ) + 1)⁻¹ * zetaZ (-(m : ℂ)) := by
  rw [zetaZ_eq_Gamma_div_Gamma_sq]
  have h1 : (1 : ℂ) - 2 * (-(m : ℂ)) = ((2 * m : ℕ) : ℂ) + 1 := by push_cast; ring
  have h2 : (1 : ℂ) - (-(m : ℂ)) = (m : ℂ) + 1 := by ring
  rw [h1, h2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega] at hchoose
  have hsucc : (m + 1) * catalan m = (2 * m).choose m := by
    simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom m
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : ((2 * m).factorial : ℂ) = ((2 * m).choose m : ℂ) * (m.factorial : ℂ) ^ 2 := by
    have hnat : (2 * m).factorial = (2 * m).choose m * m.factorial ^ 2 := by linarith [hchoose]
    exact_mod_cast hnat
  have hm3 : ((m : ℂ) + 1) * (catalan m : ℂ) = ((2 * m).choose m : ℂ) := by
    exact_mod_cast hsucc
  rw [hm2, ← hm3]
  field_simp [hfac, hm1]

/-- Complex infinite product formula for $(m + 1) C_m$ obtained by specializing Theorem 2 at
$s = -m$. -/
theorem hasProd_catalan_mul_succ (m : ℕ) :
    HasProd (fun k : ℕ+ ↦ ((k : ℂ) + (m : ℂ)) ^ 2 / ((k : ℂ) * ((k : ℂ) + 2 * (m : ℂ))))
      (((m : ℂ) + 1) * (catalan m : ℂ)) := by
  have hs : ∀ k : ℕ+, 2 * (-(m : ℂ)) ≠ (k : ℂ) := by
    intro k h
    have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.neg_re, Complex.natCast_re,
      Complex.im_ofNat, Complex.neg_im, Complex.natCast_im] at hre
    linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast k.pos, Nat.cast_nonneg (α := ℝ) m]
  have hp := hasProd_zetaZ hs
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hval : zetaZ (-(m : ℂ)) = ((m : ℂ) + 1) * (catalan m : ℂ) := by
    rw [catalan_eq_div_zetaZ_neg_nat m, mul_inv_cancel_left₀ hm1]
  rw [hval] at hp
  refine hp.congr_fun fun k ↦ ?_
  simp only [mul_neg, sub_neg_eq_add]

/-- Catalan numbers as an infinite product via `zetaZ` at $s = -m$:
$$C_m = \frac{1}{m + 1} \prod_{k=1}^\infty \frac{(k + m)^2}{k (k + 2m)}.$$ -/
theorem catalan_eq_tprod_zetaZ (m : ℕ) :
    (catalan m : ℂ) =
      ((m : ℂ) + 1)⁻¹ *
        ∏' k : ℕ+, ((k : ℂ) + (m : ℂ)) ^ 2 / ((k : ℂ) * ((k : ℂ) + 2 * (m : ℂ))) := by
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [(hasProd_catalan_mul_succ m).tprod_eq, inv_mul_cancel_left₀ hm1]

/-- Finite product expression for the Catalan numbers recovered from the infinite product:
$$C_m = \prod_{k=2}^m \frac{m + k}{k}.$$ -/
theorem catalan_eq_prod_Icc (m : ℕ) :
    (catalan m : ℂ) = ∏ k ∈ Finset.Icc 2 m, (((m + k : ℕ) : ℂ) / (k : ℂ)) :=
  Nat.catalan_cast_eq_prod_Icc m

end Papers.arxiv_2209_03590
