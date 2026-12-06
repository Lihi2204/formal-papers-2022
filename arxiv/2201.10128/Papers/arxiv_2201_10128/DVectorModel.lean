module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Madrid, Barry Simon, Daniel R. Wells,
   "Comparison of Ising Models Under Change of Apriori Measure", arXiv:2201.10128 (v1),
   https://arxiv.org/abs/2201.10128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2201_10128.TransitionBounds

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Totally Anisotropic D-Vector Model

This module formalizes Section 5 of José Madrid, Barry Simon, and Daniel R. Wells,
*Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`),
proving that the single-component marginal measure $d\mu_D$ of the rotation-invariant unit vector
distribution on $\mathbb{S}^{D-1}$ has a canonical Wells lower bound $T_-(\mu_D)^2 = 1/D$ for all
$D \ge 2$, and deducing the transition-temperature bound $T_c(\mu_D) \ge \frac{1}{D} T_c(b_1)$.

## Main declarations

- `dVectorDensity`, `dVectorComponentMeasure`: single-component marginal density and measure
  $d\mu_D$ from `(5.1)`.
- `integral_dVectorComponentMeasure_eq_betaMeasure`,
  `isProbabilityMeasure_dVectorComponentMeasure`, `isEvenMeasure_dVectorComponentMeasure`,
  `dVectorComponentMeasure_support_subset`, `dVectorComponentMeasure_ne_dirac_zero`:
  change-of-variables connection to `ProbabilityTheory.betaMeasure (1 / 2) ((D - 1) / 2)` and
  structural properties of $d\mu_D$.
- `integral_sq_dVectorComponentMeasure`: exact second moment $\langle x^2 \rangle_D = 1/D$ `(5.2)`.
- `integral_le_iff_measure_Ici_le`: Lemma 5.2 characterizing stochastic dominance on $[0, R]$ via
  tail measures $\mu([C, \infty)) \le \nu([C, \infty))$.
- `integral_odd_mul_skewed_nonneg`: Lemma 5.3 on non-negativity of $\int_{-b}^a f(x) g(x)\,dx$
  for odd monotone continuous $f$ on $(-b, a)$ and right-skewed $g$.
- `isCanonicalLowerBound_dVectorComponentMeasure`, `criticalTemp_dVectorComponentMeasure_ge`:
  Theorem 5.1 (`T_-(μ_D)^2 = 1/D`) and the resulting ferromagnetic critical-temperature bound.

## Source correspondence

- `main.tex`, Section 5 (eqs. `(5.1)`–`(5.15)`):
  - `(5.1)`: `dVectorDensity`, `dVectorComponentMeasure`.
  - `(5.2)`: `integral_sq_dVectorComponentMeasure`.
  - Lemma 5.2 (`(5.3)`–`(5.6)`): `integral_le_iff_measure_Ici_le`.
  - Lemma 5.3 (`(5.7)`–`(5.12)`): `integral_odd_mul_skewed_nonneg`.
  - Theorem 5.1 (`(5.13)`–`(5.15)`):
    `isCanonicalLowerBound_dVectorComponentMeasure`, `criticalTemp_dVectorComponentMeasure_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_10128

open MeasureTheory Finset Filter Topology ProbabilityTheory
open scoped BigOperators ENNReal Interval

/-! ### Single-component D-vector measure and Beta distribution bridge -/

section DVectorMeasure

/-- Normalizing constant in the single-component marginal density of the isotropic $D$-vector
model. -/
def dVectorNormConst (D : ℕ) : ℝ :=
  Real.Gamma ((D : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((D : ℝ) - 1) / 2))

/-- Definitional unfolding of `dVectorNormConst`. -/
theorem dVectorNormConst_def (D : ℕ) :
    dVectorNormConst D =
      Real.Gamma ((D : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((D : ℝ) - 1) / 2)) := by
  rfl

/-- Single-component marginal probability density of the rotation-invariant unit vector
distribution on $\mathbb{S}^{D-1}$. -/
def dVectorDensity (D : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (-1 : ℝ) 1 then
    dVectorNormConst D * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)
  else 0

/-- Definitional unfolding of `dVectorDensity`. -/
theorem dVectorDensity_def (D : ℕ) (x : ℝ) :
    dVectorDensity D x =
      if x ∈ Set.Ioo (-1 : ℝ) 1 then
        dVectorNormConst D * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)
      else 0 := by
  rfl

/-- Value of `dVectorDensity D x` inside `(-1, 1)`. -/
@[simp]
theorem dVectorDensity_of_mem {D : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    dVectorDensity D x = dVectorNormConst D * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx)

/-- Value of `dVectorDensity D x` outside `(-1, 1)`. -/
@[simp]
theorem dVectorDensity_of_notMem {D : ℕ} {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    dVectorDensity D x = 0 :=
  ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx hmem)

/-- Single-component marginal measure $d\mu_D$ on $\mathbb{R}$ for the $D$-vector model. -/
def dVectorComponentMeasure (D : ℕ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (dVectorDensity D x))

/-- Definitional unfolding of `dVectorComponentMeasure`. -/
theorem dVectorComponentMeasure_def (D : ℕ) :
    dVectorComponentMeasure D =
      volume.withDensity (fun x ↦ ENNReal.ofReal (dVectorDensity D x)) := by
  rfl

private lemma dVectorNormConst_pos {D : ℕ} (hD : 2 ≤ D) : 0 < dVectorNormConst D := by
  have hD_pos : (0 : ℝ) < (D : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  have hDm1_pos : (0 : ℝ) < ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  dsimp [dVectorNormConst]
  exact div_pos (Real.Gamma_pos_of_pos hD_pos)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hDm1_pos))

/-- `dVectorDensity D x` is everywhere non-negative. -/
theorem dVectorDensity_nonneg (D : ℕ) (x : ℝ) : 0 ≤ dVectorDensity D x := by
  dsimp [dVectorDensity]
  split_ifs with hx
  · cases D with
    | zero => simp [dVectorNormConst]
    | succ n =>
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hD_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by positivity
      have hDm1_nonneg : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
      have hc : 0 ≤ dVectorNormConst (n + 1) :=
        div_nonneg (Real.Gamma_nonneg_of_nonneg hD_nonneg)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_nonneg_of_nonneg hDm1_nonneg))
      exact mul_nonneg hc (Real.rpow_nonneg (le_of_lt h1x) _)
  · exact le_rfl

/-- `dVectorDensity D` is an even function on `ℝ`. -/
@[simp]
theorem dVectorDensity_neg (D : ℕ) (x : ℝ) : dVectorDensity D (-x) = dVectorDensity D x := by
  have hmem : (-x ∈ Set.Ioo (-1 : ℝ) 1) ↔ (x ∈ Set.Ioo (-1 : ℝ) 1) := by
    simp only [Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  dsimp [dVectorDensity]
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hmem.mpr hx)),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hx), neg_sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx (hmem.mp h)),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]

/-- `dVectorDensity D` is Borel measurable. -/
theorem measurable_dVectorDensity (D : ℕ) : Measurable (dVectorDensity D) := by
  unfold dVectorDensity
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (u : ℝ) :
    0 ≤ ProbabilityTheory.betaPDFReal α β u := by
  by_cases hu : 0 < u ∧ u < 1
  · exact le_of_lt (ProbabilityTheory.betaPDFReal_pos hu.1 hu.2 hα hβ)
  · rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]

private lemma dVectorNormConst_eq_inv_beta (D : ℕ) :
    dVectorNormConst D = 1 / ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2) := by
  dsimp [dVectorNormConst, ProbabilityTheory.beta]
  have hhalf : (1 / 2 : ℝ) + ((D : ℝ) - 1) / 2 = (D : ℝ) / 2 := by ring
  rw [hhalf, Real.Gamma_one_half_eq, one_div_div]

private lemma dVectorDensity_eq_betaPDFReal_sq {D : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    dVectorDensity D x =
      x * ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) (x ^ 2) := by
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_lt : x ^ 2 < 1 := by nlinarith
  rw [dVectorDensity_of_mem hx_mem, ProbabilityTheory.betaPDFReal,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hx2_pos, hx2_lt⟩),
    dVectorNormConst_eq_inv_beta]
  have hpow1 : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) = x⁻¹ := by
    have h1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg (le_of_lt hx2_pos), ← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hx0)]
  have hpow2 : ((D : ℝ) - 1) / 2 - 1 = ((D : ℝ) - 3) / 2 := by ring
  rw [hpow1, hpow2]
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  calc (1 / ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2)) *
        (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)
      = (x * x⁻¹) * ((1 / ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2)) *
          (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)) := by rw [mul_inv_cancel₀ hx_ne, one_mul]
    _ = x * ((1 / ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2)) * x⁻¹ *
          (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)) := by ring

private lemma image_sq_Ioo_zero_one :
    (fun x : ℝ ↦ x ^ 2) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hx0, by nlinarith⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt (le_of_lt hu0)⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hu0) hu1

private lemma injOn_sq_Ioo_zero_one : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  nlinarith [hx.1, hy.1]

private lemma hasDerivWithinAt_sq_Ioo_zero_one (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Set.Ioo 0 1) x := by
  simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt

private lemma Ioo_ae_eq_union_zero {u v : ℝ} (hu : u < 0) (hv : 0 < v) :
    Set.Ioo u v =ᵐ[volume] (Set.Ioo u 0 ∪ Set.Ioo 0 v : Set ℝ) := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ))
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt,
      Set.mem_singleton_iff] at hx ⊢
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rcases hx.2.1 with h1 | h2 <;> linarith [hx.1.1]
    · rfl
    · rcases hx.2.2 with h1 | h2 <;> linarith [hx.1.2]
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_empty_iff_false] at hx ⊢
    rcases hx.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hx.2 ⟨h1, lt_trans h2 hv⟩
    · exact hx.2 ⟨lt_trans hu h1, h2⟩

private lemma setIntegral_Ioo_zero_one_dVectorDensity_mul (D : ℕ) (g : ℝ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, dVectorDensity D x * g x =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * g (Real.sqrt u)) / 2 := by
  let h : ℝ → ℝ := fun u ↦
    (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * g (Real.sqrt u)) / 2
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo (a := 0) (b := 1))
    (fun x _ ↦ hasDerivWithinAt_sq_Ioo_zero_one x)
    injOn_sq_Ioo_zero_one h
  rw [image_sq_Ioo_zero_one] at hchange
  rw [hchange]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have habs : |2 * x| = 2 * x := abs_of_pos (by linarith [hx.1])
  rw [dVectorDensity_eq_betaPDFReal_sq hx.1 hx.2]
  dsimp [h]
  rw [habs, Real.sqrt_sq (le_of_lt hx.1)]
  ring

private lemma setIntegral_Ioo_neg_one_zero_dVectorDensity_mul (D : ℕ) (f : ℝ → ℝ) :
    ∫ x in Set.Ioo (-1 : ℝ) 0, dVectorDensity D x * f x =
      ∫ x in Set.Ioo (0 : ℝ) 1, dVectorDensity D x * f (-x) := by
  have himg : (Neg.neg : ℝ → ℝ) '' Set.Ioo 0 1 = Set.Ioo (-1 : ℝ) 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨hx1, hx0⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo (a := 0) (b := 1))
    (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
    neg_injective.injOn
    (fun x ↦ dVectorDensity D x * f x)
  rw [himg] at hchange
  rw [hchange]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  simp [smul_eq_mul, dVectorDensity_neg]

private lemma integrable_dVectorDensity_mul_iff (D : ℕ) (f : ℝ → ℝ) :
    Integrable f (dVectorComponentMeasure D) ↔
      Integrable (fun x ↦ dVectorDensity D x * f x) volume := by
  rw [dVectorComponentMeasure, integrable_withDensity_iff_integrable_smul'
    ((measurable_dVectorDensity D).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (dVectorDensity_nonneg D x), smul_eq_mul]

private lemma integrable_dVectorDensity {D : ℕ} (hD : 2 ≤ D) :
    Integrable (dVectorDensity D) volume := by
  have hD2 : (0 : ℝ) < ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ dVectorDensity D x := dVectorDensity_nonneg D
  have hbeta_nonneg : ∀ u, 0 ≤ ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u :=
    betaPDFReal_nonneg (by norm_num) hD2
  have hbeta_int :
      Integrable (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2)) volume := by
    refine ⟨(ProbabilityTheory.measurable_betaPDFReal _ _).aestronglyMeasurable, ?_⟩
    have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one (α := 1 / 2) (by norm_num) hD2
    rw [HasFiniteIntegral, lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (hbeta_nonneg u)]
    change ∫⁻ u, ProbabilityTheory.betaPDF (1 / 2) (((D : ℝ) - 1) / 2) u < ∞
    rw [h1]
    exact ENNReal.one_lt_top
  have hd_intOn : IntegrableOn (fun x ↦ dVectorDensity D x * 1) (Set.Ioo 0 1) := by
    have hBeta_integrable : IntegrableOn
        (fun u ↦ (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * 1) / 2)
        (Set.Ioo 0 1) :=
      ((hbeta_int.mul_const 1).div_const 2).integrableOn
    have hch := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioo (a := 0) (b := 1))
      (fun x _ ↦ hasDerivWithinAt_sq_Ioo_zero_one x)
      injOn_sq_Ioo_zero_one
      (fun u ↦ (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * 1) / 2)).mp
      (by rwa [image_sq_Ioo_zero_one])
    refine hch.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have habs : |2 * x| = 2 * x := abs_of_pos (by linarith [hx.1])
    dsimp only
    rw [dVectorDensity_eq_betaPDFReal_sq hx.1 hx.2, smul_eq_mul, habs]
    ring
  have h2intOn : IntegrableOn (fun x ↦ dVectorDensity D x + dVectorDensity D x) (Set.Ioo 0 1) := by
    have hsum : (fun x ↦ dVectorDensity D x + dVectorDensity D x) =
        fun x ↦ dVectorDensity D x * 1 + dVectorDensity D x * 1 := by ext x; ring
    rw [hsum]
    exact hd_intOn.add hd_intOn
  have hlint : ∫⁻ x, ‖dVectorDensity D x‖ₑ ≤
      ∫⁻ u, ProbabilityTheory.betaPDF (1 / 2) (((D : ℝ) - 1) / 2) u := by
    have hset : ∫⁻ x, ‖dVectorDensity D x‖ₑ =
        ∫⁻ x in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (dVectorDensity D x) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal (hnonneg x)]
      · simp only [Set.indicator_of_notMem hx, dVectorDensity_of_notMem hx, eNorm_zero]
    have hneg_piece : ∫⁻ x in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal (dVectorDensity D x) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (dVectorDensity D x) := by
      have hmap_neg : Measure.map (Neg.neg : ℝ → ℝ) volume = volume :=
        (Measure.measurePreserving_neg volume).map_eq
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0 = Set.Ioo (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      calc ∫⁻ x in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal (dVectorDensity D x)
          = ∫⁻ x in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal (dVectorDensity D x)
              ∂(Measure.map (Neg.neg : ℝ → ℝ) volume) := by rw [hmap_neg]
        _ = ∫⁻ x in (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0,
              ENNReal.ofReal (dVectorDensity D (-x)) := by
            rw [setLIntegral_map measurableSet_Ioo
              (measurable_dVectorDensity D).ennreal_ofReal measurable_neg]
        _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (dVectorDensity D x) := by
            rw [hpre]; refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
            rw [dVectorDensity_neg]
    rw [hset, setLIntegral_congr (Ioo_ae_eq_union_zero (by norm_num) zero_lt_one),
      lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]),
      hneg_piece, ← lintegral_add_left (measurable_dVectorDensity D).ennreal_ofReal]
    have hadd_ofReal : (fun x ↦ ENNReal.ofReal (dVectorDensity D x) +
        ENNReal.ofReal (dVectorDensity D x)) =
        fun x ↦ ENNReal.ofReal (dVectorDensity D x + dVectorDensity D x) := by
      ext x; rw [ENNReal.ofReal_add (hnonneg x) (hnonneg x)]
    rw [hadd_ofReal, ← ofReal_integral_eq_lintegral_ofReal h2intOn
      (Filter.Eventually.of_forall fun x ↦ add_nonneg (hnonneg x) (hnonneg x))]
    have heq_two : ∫ x in Set.Ioo (0 : ℝ) 1, (dVectorDensity D x + dVectorDensity D x) =
        2 * ∫ x in Set.Ioo (0 : ℝ) 1, dVectorDensity D x * 1 := by
      have : (fun x ↦ dVectorDensity D x + dVectorDensity D x) =
          fun x ↦ 2 * (dVectorDensity D x * 1) := by ext x; ring
      rw [this, integral_const_mul]
    rw [heq_two, setIntegral_Ioo_zero_one_dVectorDensity_mul]
    have hhalf_simp : ∫ u in Set.Ioo (0 : ℝ) 1,
        (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * 1) / 2 =
        (∫ u in Set.Ioo (0 : ℝ) 1,
          ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u) / 2 := by
      simp_rw [mul_one, integral_div]
    rw [hhalf_simp, mul_div_cancel₀ _ two_ne_zero,
      ofReal_integral_eq_lintegral_ofReal hbeta_int.integrableOn
        (Filter.Eventually.of_forall hbeta_nonneg)]
    exact setLIntegral_le_lintegral _ _
  refine ⟨(measurable_dVectorDensity D).aestronglyMeasurable, lt_of_le_of_lt hlint ?_⟩
  rw [ProbabilityTheory.lintegral_betaPDF_eq_one (α := 1 / 2) (by norm_num) hD2]
  exact ENNReal.one_lt_top

/-- Change-of-variables formula expressing expectations under `dVectorComponentMeasure D` via
`ProbabilityTheory.betaMeasure (1 / 2) ((D - 1) / 2)`. -/
theorem integral_dVectorComponentMeasure_eq_betaMeasure {D : ℕ} (hD : 2 ≤ D)
    {f : ℝ → ℝ} (hf : Integrable f (dVectorComponentMeasure D)) :
    ∫ x, f x ∂(dVectorComponentMeasure D) =
      ∫ u, ((f (Real.sqrt u) + f (-Real.sqrt u)) / 2)
        ∂(ProbabilityTheory.betaMeasure (1 / 2) (((D : ℝ) - 1) / 2)) := by
  have hint_vol : Integrable (fun x ↦ dVectorDensity D x * f x) volume :=
    (integrable_dVectorDensity_mul_iff D f).mp hf
  have hLHS : ∫ x, f x ∂(dVectorComponentMeasure D) =
      ∫ x, dVectorDensity D x * f x := by
    rw [dVectorComponentMeasure, integral_withDensity_eq_integral_toReal_smul
      ((measurable_dVectorDensity D).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (dVectorDensity_nonneg D x), smul_eq_mul]
  have hsupp : ∫ x, dVectorDensity D x * f x =
      ∫ x in Set.Ioo (-1 : ℝ) 1, dVectorDensity D x * f x := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, dVectorDensity_of_notMem hx, zero_mul]
  have hsplit : ∫ x in Set.Ioo (-1 : ℝ) 1, dVectorDensity D x * f x =
      (∫ x in Set.Ioo (-1 : ℝ) 0, dVectorDensity D x * f x) +
        (∫ x in Set.Ioo (0 : ℝ) 1, dVectorDensity D x * f x) := by
    rw [setIntegral_congr_set (Ioo_ae_eq_union_zero (by norm_num) zero_lt_one),
      setIntegral_union
        (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo hint_vol.integrableOn hint_vol.integrableOn]
  have hbeta_RHS :
      ∫ u, ((f (Real.sqrt u) + f (-Real.sqrt u)) / 2)
        ∂(ProbabilityTheory.betaMeasure (1 / 2) (((D : ℝ) - 1) / 2)) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u *
          (f (Real.sqrt u) + f (-Real.sqrt u))) / 2 := by
    have hD2 : (0 : ℝ) < ((D : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
      linarith
    have hnonneg : ∀ u, 0 ≤ ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u :=
      betaPDFReal_nonneg (by norm_num) hD2
    have hpdf : ProbabilityTheory.betaPDF (1 / 2) (((D : ℝ) - 1) / 2) =
        fun u ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u) :=
      rfl
    rw [ProbabilityTheory.betaMeasure, hpdf,
      integral_withDensity_eq_integral_toReal_smul
        ((ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [ENNReal.toReal_ofReal (hnonneg u), smul_eq_mul, Set.indicator_of_mem hu]
      ring
    · have hzero : ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u = 0 := by
        dsimp [ProbabilityTheory.betaPDFReal]
        exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hu hmem)
      simp only [hzero, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul,
        Set.indicator_of_notMem hu]
  have hint_neg : IntegrableOn (fun x ↦ dVectorDensity D x * f (-x)) (Set.Ioo 0 1) := by
    refine hint_vol.comp_neg.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp only [dVectorDensity_neg]
  rw [hLHS, hsupp, hsplit, setIntegral_Ioo_neg_one_zero_dVectorDensity_mul,
    add_comm, ← integral_add hint_vol.integrableOn hint_neg]
  have hsum : (fun x ↦ dVectorDensity D x * f x + dVectorDensity D x * f (-x)) =
      fun x ↦ dVectorDensity D x * (f x + f (-x)) := by
    ext x; ring
  rw [hsum, setIntegral_Ioo_zero_one_dVectorDensity_mul, hbeta_RHS]

/-- `dVectorComponentMeasure D` is a probability measure for every `2 ≤ D`. -/
theorem isProbabilityMeasure_dVectorComponentMeasure {D : ℕ} (hD : 2 ≤ D) :
    IsProbabilityMeasure (dVectorComponentMeasure D) := by
  have hD2 : (0 : ℝ) < ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  have _ : IsProbabilityMeasure
      (ProbabilityTheory.betaMeasure (1 / 2) (((D : ℝ) - 1) / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by norm_num) hD2
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (dVectorComponentMeasure D) := by
    rw [integrable_dVectorDensity_mul_iff]
    simpa only [mul_one] using integrable_dVectorDensity hD
  refine ⟨?_⟩
  have h1 := integral_dVectorComponentMeasure_eq_betaMeasure hD h1_int
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  norm_num at h1
  have hfin : dVectorComponentMeasure D Set.univ ≠ ∞ := by
    intro htop
    simp [Measure.real, htop] at h1
  rw [← ENNReal.ofReal_toReal hfin]
  change ENNReal.ofReal ((dVectorComponentMeasure D).real Set.univ) = 1
  rw [h1, ENNReal.ofReal_one]

/-- `dVectorComponentMeasure D` is an even measure on `ℝ`. -/
theorem isEvenMeasure_dVectorComponentMeasure (D : ℕ) :
    IsEvenMeasure (dVectorComponentMeasure D) := by
  rw [isEvenMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, dVectorComponentMeasure,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmap_neg : Measure.map (Neg.neg : ℝ → ℝ) volume = volume :=
    (Measure.measurePreserving_neg volume).map_eq
  calc ∫⁻ x in Neg.neg ⁻¹' s, ENNReal.ofReal (dVectorDensity D x) ∂volume
      = ∫⁻ x in Neg.neg ⁻¹' s, ENNReal.ofReal (dVectorDensity D (-x)) ∂volume := by
        refine setLIntegral_congr_fun (measurable_neg hs) fun x _ ↦ ?_
        rw [dVectorDensity_neg]
    _ = ∫⁻ x in s, ENNReal.ofReal (dVectorDensity D x)
          ∂(Measure.map (Neg.neg : ℝ → ℝ) volume) := by
        rw [setLIntegral_map hs (measurable_dVectorDensity D).ennreal_ofReal measurable_neg]
    _ = ∫⁻ x in s, ENNReal.ofReal (dVectorDensity D x) ∂volume := by rw [hmap_neg]

/-- `dVectorComponentMeasure D` is supported on `[-1, 1]`. -/
theorem dVectorComponentMeasure_support_subset (D : ℕ) :
    dVectorComponentMeasure D (Set.Icc (-1) 1)ᶜ = 0 := by
  rw [dVectorComponentMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
  have hnot : x ∉ Set.Ioo (-1 : ℝ) 1 := fun hmem ↦ hx ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
  rw [dVectorDensity_of_notMem hnot, ENNReal.ofReal_zero, Pi.zero_apply]

/-- `dVectorComponentMeasure D` is not the point mass at `0`. -/
theorem dVectorComponentMeasure_ne_dirac_zero {D : ℕ} (hD : 2 ≤ D) :
    dVectorComponentMeasure D ≠ Measure.dirac 0 := by
  have := isProbabilityMeasure_dVectorComponentMeasure hD
  intro hdirac
  have h0 : dVectorComponentMeasure D {0} = 0 := by
    rw [dVectorComponentMeasure, withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ (by simp)
  rw [hdirac, Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at h0
  exact one_ne_zero h0

end DVectorMeasure

/-! ### Exact second moment `(5.2)` -/

section SecondMoment

/-- Exact second moment $\langle x^2 \rangle_D = 1 / D$ for every $D \ge 2$. -/
theorem integral_sq_dVectorComponentMeasure {D : ℕ} (hD : 2 ≤ D) :
    ∫ x, x ^ 2 ∂(dVectorComponentMeasure D) = 1 / (D : ℝ) := by
  have := isProbabilityMeasure_dVectorComponentMeasure hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  have hD2 : (0 : ℝ) < ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (dVectorComponentMeasure D) := by
    refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_id.pow 2) ?_
    filter_upwards [ae_iff.mpr (dVectorComponentMeasure_support_subset D)] with x hx
    rcases Set.mem_Icc.mp hx with ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_pow]
    have habs : |x| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
    nlinarith [abs_nonneg x]
  rw [integral_dVectorComponentMeasure_eq_betaMeasure hD hsq_int]
  have hbeta_eq :
      ∫ u, ((Real.sqrt u ^ 2 + (-Real.sqrt u) ^ 2) / 2)
        ∂(ProbabilityTheory.betaMeasure (1 / 2) (((D : ℝ) - 1) / 2)) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * u := by
    have hnonneg : ∀ u, 0 ≤ ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u :=
      betaPDFReal_nonneg (by norm_num) hD2
    have hpdf : ProbabilityTheory.betaPDF (1 / 2) (((D : ℝ) - 1) / 2) =
        fun u ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u) :=
      rfl
    rw [ProbabilityTheory.betaMeasure, hpdf,
      integral_withDensity_eq_integral_toReal_smul
        ((ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [ENNReal.toReal_ofReal (hnonneg u), smul_eq_mul, Set.indicator_of_mem hu,
        neg_sq, Real.sq_sqrt (le_of_lt hu.1)]
      ring
    · have hzero : ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u = 0 := by
        dsimp [ProbabilityTheory.betaPDFReal]
        exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hu hmem)
      simp only [hzero, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul,
        Set.indicator_of_notMem hu]
  have hbeta_ratio :
      ProbabilityTheory.beta (3 / 2) (((D : ℝ) - 1) / 2) /
        ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2) = 1 / (D : ℝ) := by
    dsimp [ProbabilityTheory.beta]
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    have hD32 : (1 / 2 + 1 : ℝ) + ((D : ℝ) - 1) / 2 = (D : ℝ) / 2 + 1 := by ring
    have hD12 : (1 / 2 : ℝ) + ((D : ℝ) - 1) / 2 = (D : ℝ) / 2 := by ring
    rw [h32, hD32, hD12, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (ne_of_gt (by positivity : (0 : ℝ) < (D : ℝ) / 2))]
    have hg1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
    have hg2 : Real.Gamma (((D : ℝ) - 1) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hD2)
    have hg3 : Real.Gamma ((D : ℝ) / 2) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    field_simp
  have hshift : ∫ u in Set.Ioo (0 : ℝ) 1,
      ProbabilityTheory.betaPDFReal (1 / 2) (((D : ℝ) - 1) / 2) u * u =
      (1 / (D : ℝ)) * ∫ u in Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.betaPDFReal (3 / 2) (((D : ℝ) - 1) / 2) u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [ProbabilityTheory.betaPDFReal,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hu.1, hu.2⟩),
      ProbabilityTheory.betaPDFReal,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hu.1, hu.2⟩),
      ← hbeta_ratio]
    have hpow : u ^ ((1 / 2 : ℝ) - 1) * u = u ^ ((3 / 2 : ℝ) - 1) := by
      have he1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      have he2 : (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) := by norm_num
      rw [he1, he2, ← Real.rpow_add_one (ne_of_gt hu.1)]
      congr 1; ring
    have hb1 : ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2) ≠ 0 :=
      ne_of_gt (ProbabilityTheory.beta_pos (by norm_num) hD2)
    have hb2 : ProbabilityTheory.beta (3 / 2) (((D : ℝ) - 1) / 2) ≠ 0 :=
      ne_of_gt (ProbabilityTheory.beta_pos (by norm_num) hD2)
    calc (1 / ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2)) *
          u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ (((D : ℝ) - 1) / 2 - 1) * u
        = (1 / ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2)) *
            (u ^ ((1 / 2 : ℝ) - 1) * u) * (1 - u) ^ (((D : ℝ) - 1) / 2 - 1) := by ring
      _ = (ProbabilityTheory.beta (3 / 2) (((D : ℝ) - 1) / 2) /
            ProbabilityTheory.beta (1 / 2) (((D : ℝ) - 1) / 2)) *
            ((1 / ProbabilityTheory.beta (3 / 2) (((D : ℝ) - 1) / 2)) *
              u ^ ((3 / 2 : ℝ) - 1) * (1 - u) ^ (((D : ℝ) - 1) / 2 - 1)) := by
          rw [hpow]; field_simp
  have hbeta32_int : ∫ u in Set.Ioo (0 : ℝ) 1,
      ProbabilityTheory.betaPDFReal (3 / 2) (((D : ℝ) - 1) / 2) u = 1 := by
    have hnonneg : ∀ u, 0 ≤ ProbabilityTheory.betaPDFReal (3 / 2) (((D : ℝ) - 1) / 2) u :=
      betaPDFReal_nonneg (by norm_num) hD2
    have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one (α := 3 / 2) (by norm_num) hD2
    have hset : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (ProbabilityTheory.betaPDFReal (3 / 2) (((D : ℝ) - 1) / 2) u) = 1 := by
      rw [← h1, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · simp only [ProbabilityTheory.betaPDF, Set.indicator_of_mem hu]
      · have hzero : ProbabilityTheory.betaPDFReal (3 / 2) (((D : ℝ) - 1) / 2) u = 0 := by
          dsimp [ProbabilityTheory.betaPDFReal]
          exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hu hmem)
        simp only [ProbabilityTheory.betaPDF, Set.indicator_of_notMem hu, hzero,
          ENNReal.ofReal_zero]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
      (ProbabilityTheory.measurable_betaPDFReal _ _).aestronglyMeasurable, hset, ENNReal.toReal_one]
  rw [hbeta_eq, hshift, hbeta32_int, mul_one]

end SecondMoment

/-! ### Stochastic dominance on `[0, R]` and skewed odd-function integral (Lemmas 5.2 & 5.3) -/

section SkewedIntegral

private lemma measure_levelSet_le_of_measure_Ici_le {μ ν : Measure ℝ}
    (hC : ∀ C : ℝ, 0 < C → μ (Set.Ici C) ≤ ν (Set.Ici C))
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg0 : g 0 = 0) {t : ℝ} (ht : 0 < t) :
    μ {x : ℝ | t ≤ g x} ≤ ν {x : ℝ | t ≤ g x} := by
  let S : Set ℝ := {x : ℝ | t ≤ g x}
  change μ S ≤ ν S
  have hS_pos : ∀ x ∈ S, 0 < x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hgx : g x ≤ 0 := hg0 ▸ hg_mono hle
    linarith [show t ≤ g x from hx]
  by_cases hne : S.Nonempty
  · have hbdd : BddBelow S := ⟨0, fun x hx ↦ le_of_lt (hS_pos x hx)⟩
    let C := sInf S
    by_cases hC_mem : C ∈ S
    · have hS_eq : S = Set.Ici C := by
        ext x; simp only [Set.mem_Ici]
        exact ⟨fun hx ↦ csInf_le hbdd hx, fun hCx ↦ le_trans hC_mem (hg_mono hCx)⟩
      rw [hS_eq]
      exact hC C (hS_pos C hC_mem)
    · have hS_eq : S = Set.Ioi C := by
        ext x; simp only [Set.mem_Ioi]
        constructor
        · intro hx
          have hle : C ≤ x := csInf_le hbdd hx
          exact lt_of_le_of_ne hle fun heq ↦ hC_mem (heq ▸ hx)
        · intro hCx
          obtain ⟨y, hyS, hyx⟩ := exists_lt_of_csInf_lt hne hCx
          exact le_trans hyS (hg_mono (le_of_lt hyx))
      have hiUnion : Set.Ioi C = ⋃ n : ℕ, Set.Ici (C + 1 / ((n : ℝ) + 1)) := by
        ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
        constructor
        · intro hCx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hCx)
          exact ⟨n, by linarith⟩
        · rintro ⟨n, hnx⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have hmono_seq : Monotone (fun n : ℕ ↦ Set.Ici (C + 1 / ((n : ℝ) + 1))) := by
        intro m n hmn x hx
        simp only [Set.mem_Ici] at hx ⊢
        have hstep : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
        linarith
      rw [hS_eq, hiUnion, hmono_seq.measure_iUnion, hmono_seq.measure_iUnion]
      refine iSup_mono fun n ↦ hC _ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [le_csInf hne fun x hx ↦ le_of_lt (hS_pos x hx)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty, measure_empty]

/-- Stochastic dominance on $[0, R]$: for finite measures $\mu, \nu$ supported on $[0, R]$,
$\int f\,d\mu \le \int f\,d\nu$ holds for all monotone functions on $[0, \infty)$ with $f(0) = 0$
if and only if $\mu([C, \infty)) \le \nu([C, \infty))$ for all $C > 0$. -/
theorem integral_le_iff_measure_Ici_le {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (hμR : μ (Set.Icc 0 R)ᶜ = 0) (hνR : ν (Set.Icc 0 R)ᶜ = 0) :
    (∀ f : ℝ → ℝ, MonotoneOn f (Set.Ici 0) → f 0 = 0 → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) ↔
      (∀ C : ℝ, 0 < C → μ (Set.Ici C) ≤ ν (Set.Ici C)) := by
  constructor
  · intro hall C hC
    let f : ℝ → ℝ := Set.indicator (Set.Ici C) (1 : ℝ → ℝ)
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      intro x _ y _ hxy
      dsimp [f]
      by_cases hx : x ∈ Set.Ici C
      · have hy : y ∈ Set.Ici C := le_trans hx hxy
        simp [hx, hy]
      · simp only [hx, not_false_eq_true, Set.indicator_of_notMem]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    have hf0 : f 0 = 0 := by
      have h0 : (0 : ℝ) ∉ Set.Ici C := by simp [hC]
      simp [f, h0]
    have hle := hall f hf_mono hf0
    dsimp [f] at hle
    rw [integral_indicator_one measurableSet_Ici, integral_indicator_one measurableSet_Ici] at hle
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp hle
  · intro hC f hf_mono hf0
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else 0
    have hg_mono : Monotone g := by
      intro x y hxy
      dsimp [g]
      split_ifs with hx hy hy
      · exact hf_mono hx hy hxy
      · linarith
      · exact hf0 ▸ hf_mono (Set.mem_Ici.mpr le_rfl) hy hy
      · exact le_rfl
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
      dsimp [g]; split_ifs with hx
      · exact hf0 ▸ hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
      · exact le_rfl
    have hg_int : ∀ ρ : Measure ℝ, [IsFiniteMeasure ρ] → ρ (Set.Icc 0 R)ᶜ = 0 →
        Integrable g ρ := by
      intro ρ _ hρR
      refine (integrable_const (max (f R) 0)).mono' hg_mono.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hρR] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
      have hgx : g x = f x := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx.1)
      rw [hgx]
      exact (hf_mono hx.1 (Set.mem_Ici.mpr hR) hx.2).trans (le_max_left _ _)
    have hμ_eq : ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hμR] with x hx
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx.1)).symm
    have hν_eq : ∫ x, f x ∂ν = ∫ x, g x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hνR] with x hx
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx.1)).symm
    rw [hμ_eq, hν_eq,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
        hg_mono.measurable.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
        hg_mono.measurable.aestronglyMeasurable,
      MeasureTheory.lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hg_nonneg)
        hg_mono.measurable.aemeasurable,
      MeasureTheory.lintegral_eq_lintegral_meas_le ν (Filter.Eventually.of_forall hg_nonneg)
        hg_mono.measurable.aemeasurable]
    have hlint_le : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x : ℝ | t ≤ g x} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {x : ℝ | t ≤ g x} := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      exact measure_levelSet_le_of_measure_Ici_le hC hg_mono hg0 ht
    have hν_top : ∫⁻ t in Set.Ioi (0 : ℝ), ν {x : ℝ | t ≤ g x} ≠ ∞ := by
      rw [← MeasureTheory.lintegral_eq_lintegral_meas_le ν (Filter.Eventually.of_forall hg_nonneg)
        hg_mono.measurable.aemeasurable]
      have hfin := (hg_int ν hνR).2
      simpa [Real.eNorm_eq_ofReal (hg_nonneg _)] using ne_of_lt hfin
    exact ENNReal.toReal_mono hν_top hlint_le

/-- Non-negativity of the integral of an odd monotone continuous function against a balanced
right-skewed density: if $a, b > 0$, $g \ge 0$ on $(-b, a)$ satisfies
$\int_{-b}^0 g(x)\,dx = \int_0^a g(x)\,dx$ and $g(-y) \ge g(y)$ for $0 \le y < b$, and $f$ is an
odd, monotone increasing, continuous function on $(-b, a)$ with $f g$ interval-integrable on
$[-b, a]$, then $\int_{-b}^a f(x) g(x)\,dx \ge 0$. -/
theorem integral_odd_mul_skewed_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume (-b) a)
    (hg_nonneg : ∀ x ∈ Set.Ioo (-b) a, 0 ≤ g x)
    (hg_bal : ∫ x in (-b)..0, g x = ∫ x in 0..a, g x)
    (hg_skew : ∀ y : ℝ, 0 ≤ y → y < b → g y ≤ g (-y))
    {f : ℝ → ℝ}
    (hf_odd : ∀ x : ℝ, x ∈ Set.Ioo (-b) a → -x ∈ Set.Ioo (-b) a → f (-x) = -f x)
    (hf_mono : MonotoneOn f (Set.Ioo (-b) a))
    (hf_cont : ContinuousOn f (Set.Ioo (-b) a))
    (hfg_int : IntervalIntegrable (fun x ↦ f x * g x) volume (-b) a) :
    0 ≤ ∫ x in (-b)..a, f x * g x := by
  have hf0 : f 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-b) a := ⟨by linarith, ha⟩
    have h := hf_odd 0 h0_mem (by simpa using h0_mem)
    simp only [neg_zero] at h
    linarith
  have hsub_l : (0 : ℝ) ∈ Set.uIcc (-b) a := by
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, ha.le⟩
  have hg_left_int : IntervalIntegrable g volume (-b) 0 :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_left hsub_l)
  have hg_right_int : IntervalIntegrable g volume 0 a :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_right hsub_l)
  have hfg_left_int : IntervalIntegrable (fun x ↦ f x * g x) volume (-b) 0 :=
    hfg_int.mono_set (Set.uIcc_subset_uIcc_left hsub_l)
  have hfg_right_int : IntervalIntegrable (fun x ↦ f x * g x) volume 0 a :=
    hfg_int.mono_set (Set.uIcc_subset_uIcc_right hsub_l)
  have hsplit : ∫ x in (-b)..a, f x * g x =
      (∫ x in (-b)..0, f x * g x) + (∫ x in 0..a, f x * g x) :=
    (intervalIntegral.integral_add_adjacent_intervals hfg_left_int hfg_right_int).symm
  let b' : ℝ := min a b
  have hb' : 0 < b' := lt_min ha hb
  have hb'_le_a : b' ≤ a := min_le_left a b
  have hb'_le_b : b' ≤ b := min_le_right a b
  have hsub_b' : (-b' : ℝ) ∈ Set.uIcc (-b) 0 := by
    rw [Set.uIcc_of_le (by linarith : -b ≤ 0)]; exact ⟨by linarith, by linarith⟩
  have hg_b'_int : IntervalIntegrable g volume (-b') 0 :=
    hg_left_int.mono_set (Set.uIcc_subset_uIcc_right hsub_b')
  have hfg_b'_int : IntervalIntegrable (fun x ↦ f x * g x) volume (-b') 0 :=
    hfg_left_int.mono_set (Set.uIcc_subset_uIcc_right hsub_b')
  have hg_b'_bal_and_fg :
      (∫ x in (-b')..0, g x = ∫ x in 0..a, g x) ∧
        (∫ x in (-b)..0, f x * g x = ∫ x in (-b')..0, f x * g x) := by
    rcases le_or_gt b a with hba | hab
    · rw [show b' = b from min_eq_right hba]; exact ⟨hg_bal, rfl⟩
    · rw [show b' = a from min_eq_left hab.le]
      have hna : (-a : ℝ) ∈ Set.uIcc (-b) 0 := by
        rw [Set.uIcc_of_le (by linarith : -b ≤ 0)]; exact ⟨by linarith, by linarith⟩
      have hg_neg_a_int : IntervalIntegrable g volume (-b) (-a) :=
        hg_left_int.mono_set (Set.uIcc_subset_uIcc_left hna)
      have hg_a_0_int : IntervalIntegrable g volume (-a) 0 :=
        hg_left_int.mono_set (Set.uIcc_subset_uIcc_right hna)
      have hg_neg_int : IntervalIntegrable (fun y ↦ g (-y)) volume 0 a := by
        simpa only [zero_sub, neg_zero, neg_neg] using (hg_a_0_int.comp_sub_left 0).symm
      have hg_le_neg : ∫ y in 0..a, g y ≤ ∫ y in 0..a, g (-y) :=
        intervalIntegral.integral_mono_on ha.le hg_right_int hg_neg_int
          fun y hy ↦ hg_skew y hy.1 (lt_of_le_of_lt hy.2 hab)
      have hg_comp_eq : ∫ y in 0..a, g (-y) = ∫ x in (-a)..0, g x := by simp
      have hg_split :=
        (intervalIntegral.integral_add_adjacent_intervals hg_neg_a_int hg_a_0_int).symm
      have hg_tail_nonpos : ∫ x in (-b)..(-a), g x ≤ 0 := by linarith
      have hg_tail_zero : ∫ x in (-b)..(-a), g x = 0 := by
        refine le_antisymm hg_tail_nonpos ?_
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦
          hg_nonneg x ⟨hx.1, lt_trans hx.2 (by linarith)⟩
      have hg_bal' : ∫ x in (-a)..0, g x = ∫ x in 0..a, g x := by linarith
      have hg_ae_zero : g =ᵐ[volume.restrict (Set.Ioc (-b) (-a))] 0 := by
        have hg_nn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (-b) (-a))] g :=
          ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            hg_nonneg x ⟨hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
        rw [intervalIntegral.integral_of_le (by linarith)] at hg_tail_zero
        exact (integral_eq_zero_iff_of_nonneg_ae hg_nn_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
            hg_neg_a_int)).mp hg_tail_zero
      have hfg_tail_zero : ∫ x in (-b)..(-a), f x * g x = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hg_ae_zero] with x hx
        simp [hx]
      have hfg_split := (intervalIntegral.integral_add_adjacent_intervals
        (hfg_left_int.mono_set (Set.uIcc_subset_uIcc_left hna))
        (hfg_left_int.mono_set (Set.uIcc_subset_uIcc_right hna))).symm
      rw [hfg_tail_zero, zero_add] at hfg_split
      exact ⟨hg_bal', hfg_split⟩
  have hneg_part : ∫ x in (-b')..0, f x * g x = - ∫ y in 0..b', f y * g (-y) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -b') (b := 0) (fun y ↦ f y * g (-y))
    simp only [neg_neg, neg_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le (by linarith : -b' ≤ 0),
      intervalIntegral.integral_of_le (by linarith : -b' ≤ 0),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx_mem : x ∈ Set.Ioo (-b) a :=
      ⟨lt_of_le_of_lt (neg_le_neg hb'_le_b) hx.1, lt_trans hx.2 ha⟩
    have hnx_mem : -x ∈ Set.Ioo (-b) a :=
      ⟨by linarith [hx.2, hb], lt_of_lt_of_le (by linarith [hx.1]) hb'_le_a⟩
    have hodd := hf_odd (-x) hnx_mem (by simpa using hx_mem)
    simp only [neg_neg] at hodd
    simp [hodd]
  rw [hsplit, hg_b'_bal_and_fg.2, hneg_part]
  suffices hgoal : ∫ y in 0..b', f y * g (-y) ≤ ∫ x in 0..a, f x * g x by linarith
  let μ : Measure ℝ :=
    (volume.restrict (Set.Ioo 0 b')).withDensity (fun x ↦ ENNReal.ofReal (g (-x)))
  let ν : Measure ℝ :=
    (volume.restrict (Set.Ioo 0 a)).withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hg_right_nn : ∀ x ∈ Set.Ioo (0 : ℝ) a, 0 ≤ g x := fun x hx ↦
    hg_nonneg x ⟨by linarith [hx.1], hx.2⟩
  have hg_left_nn : ∀ x ∈ Set.Ioo (0 : ℝ) b', 0 ≤ g (-x) := fun x hx ↦
    hg_nonneg (-x) ⟨by linarith [hx.2, hb'_le_b], by linarith [hx.1]⟩
  have hg_right_intOn : IntegrableOn g (Set.Ioo 0 a) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hg_right_int
  have hg_left_intOn : IntegrableOn (fun x ↦ g (-x)) (Set.Ioo 0 b') := by
    have hcomp : IntegrableOn g (Set.Ioo (-b') 0) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -b' ≤ 0)).mp hg_b'_int
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-b') 0 = Set.Ioo 0 b' := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [IntegrableOn, ← hpre]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hcomp
  have hμ_univ : μ Set.univ = ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) b', g (-x)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_left_intOn
        (ae_restrict_of_forall_mem measurableSet_Ioo hg_left_nn)]
  have hν_univ : ν Set.univ = ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) a, g x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_right_intOn
        (ae_restrict_of_forall_mem measurableSet_Ioo hg_right_nn)]
  have huniv_eq : μ Set.univ = ν Set.univ := by
    rw [hμ_univ, hν_univ]
    congr 1
    have h1 : ∫ x in Set.Ioo (0 : ℝ) a, g x = ∫ x in 0..a, g x := by
      rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    have h2 : ∫ x in Set.Ioo (0 : ℝ) b', g (-x) = ∫ x in (-b')..0, g x := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -b') (b := 0) (fun y ↦ g (-y))
      simp only [neg_neg, neg_zero] at hcomp
      rw [hcomp, intervalIntegral.integral_of_le hb'.le, integral_Ioc_eq_integral_Ioo]
    rw [h1, h2, hg_b'_bal_and_fg.1]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμR : μ (Set.Icc 0 a)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl,
      show (Set.Icc (0 : ℝ) a)ᶜ ∩ Set.Ioo 0 b' = ∅ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hnot hx0 hxb; exact hnot hx0.le (hxb.le.trans hb'_le_a), measure_empty]
  have hνR : ν (Set.Icc 0 a)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl,
      show (Set.Icc (0 : ℝ) a)ᶜ ∩ Set.Ioo 0 a = ∅ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hnot hx0 hxa; exact hnot hx0.le hxa.le, measure_empty]
  have htail : ∀ C : ℝ, 0 < C → μ (Set.Ici C) ≤ ν (Set.Ici C) := by
    intro C hC
    have hpart_μ : μ (Set.Iio C) + μ (Set.Ici C) = μ Set.univ := by
      rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h2 h1)
        measurableSet_Ici, Set.Iio_union_Ici]
    have hpart_ν : ν (Set.Iio C) + ν (Set.Ici C) = ν Set.univ := by
      rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h2 h1)
        measurableSet_Ici, Set.Iio_union_Ici]
    suffices hIio : ν (Set.Iio C) ≤ μ (Set.Iio C) by
      have hν_nt : ν (Set.Iio C) ≠ ∞ := measure_ne_top ν _
      rw [← ENNReal.add_le_add_iff_left hν_nt]
      have hsum_le : ν (Set.Iio C) + μ (Set.Ici C) ≤ μ (Set.Iio C) + μ (Set.Ici C) :=
        add_le_add_left hIio _
      rw [hpart_μ, huniv_eq, ← hpart_ν] at hsum_le
      exact hsum_le
    by_cases hCb : C ≤ b'
    · rw [withDensity_apply _ measurableSet_Iio, withDensity_apply _ measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      calc ∫⁻ x in Set.Iio C ∩ Set.Ioo 0 a, ENNReal.ofReal (g x)
          ≤ ∫⁻ x in Set.Iio C ∩ Set.Ioo 0 b', ENNReal.ofReal (g x) :=
            lintegral_mono_set fun x ⟨hxC, hx0, _⟩ ↦ ⟨hxC, hx0, lt_of_lt_of_le hxC hCb⟩
        _ ≤ ∫⁻ x in Set.Iio C ∩ Set.Ioo 0 b', ENNReal.ofReal (g (-x)) :=
            setLIntegral_mono' (measurableSet_Iio.inter measurableSet_Ioo) fun x hx ↦
              ENNReal.ofReal_le_ofReal (hg_skew x hx.2.1.le (lt_of_lt_of_le hx.2.2 hb'_le_b))
    · push Not at hCb
      have hμ_full : μ (Set.Iio C) = μ Set.univ := by
        refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
        rw [withDensity_apply _ measurableSet_Iio, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iio]
        exact lintegral_mono_set fun x hx ↦ ⟨lt_trans hx.2 hCb, hx⟩
      rw [hμ_full, huniv_eq]
      exact measure_mono (Set.subset_univ _)
  let fn : ℕ → ℝ → ℝ := fun n x ↦
    if x < 0 then 0 else if x < a then min (f x) (n : ℝ) else (n : ℝ)
  have hfn_mono : ∀ n : ℕ, MonotoneOn (fn n) (Set.Ici 0) := by
    intro n x hx y hy hxy
    dsimp [fn]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]
    split_ifs with hxa hya hya
    · exact min_le_min (hf_mono ⟨by linarith [Set.mem_Ici.mp hx], hxa⟩
        ⟨by linarith [Set.mem_Ici.mp hy], hya⟩ hxy) le_rfl
    · exact min_le_right _ _
    · linarith
    · exact le_rfl
  have hfn_0 : ∀ n : ℕ, fn n 0 = 0 := fun n ↦ by
    dsimp [fn]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      ite_eq_left_iff.mpr fun h ↦ absurd ha h, hf0, min_eq_left (Nat.cast_nonneg n)]
  have hle_trunc : ∀ n : ℕ,
      ∫ y in Set.Ioo (0 : ℝ) b', min (f y) (n : ℝ) * g (-y) ≤
        ∫ x in Set.Ioo (0 : ℝ) a, min (f x) (n : ℝ) * g x := by
    intro n
    have hle_int := (integral_le_iff_measure_Ici_le ha.le hμR hνR).mpr htail (fn n)
      (hfn_mono n) (hfn_0 n)
    have hμ_int : ∫ x, fn n x ∂μ = ∫ y in Set.Ioo (0 : ℝ) b', min (f y) (n : ℝ) * g (-y) := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg_left_intOn.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hfn_eq : fn n y = min (f y) (n : ℝ) := by
        dsimp [fn]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.1.le),
          ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hy.2 hb'_le_a) h]
      rw [hfn_eq, ENNReal.toReal_ofReal (hg_left_nn y hy), smul_eq_mul, mul_comm]
    have hν_int : ∫ x, fn n x ∂ν = ∫ x in Set.Ioo (0 : ℝ) a, min (f x) (n : ℝ) * g x := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg_right_intOn.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hfn_eq : fn n x = min (f x) (n : ℝ) := by
        dsimp [fn]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
      rw [hfn_eq, ENNReal.toReal_ofReal (hg_right_nn x hx), smul_eq_mul, mul_comm]
    rwa [hμ_int, hν_int] at hle_int
  have hfg_right_intOn : IntegrableOn (fun x ↦ f x * g x) (Set.Ioo 0 a) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hfg_right_int
  have hfg_left_intOn : IntegrableOn (fun y ↦ f y * g (-y)) (Set.Ioo 0 b') := by
    have hcomp : IntegrableOn (fun x ↦ f x * g x) (Set.Ioo (-b') 0) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -b' ≤ 0)).mp hfg_b'_int
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-b') 0 = Set.Ioo 0 b' := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hneg_int : IntegrableOn (fun y ↦ f (-y) * g (-y)) (Set.Ioo 0 b') := by
      rw [IntegrableOn, ← hpre]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hcomp
    refine hneg_int.neg.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hy_mem : y ∈ Set.Ioo (-b) a := ⟨by linarith [hy.1, hb], lt_of_lt_of_le hy.2 hb'_le_a⟩
    have hny_mem : -y ∈ Set.Ioo (-b) a :=
      ⟨by linarith [hy.2, hb'_le_b], by linarith [hy.1, ha]⟩
    simp only [Pi.neg_apply, hf_odd y hy_mem hny_mem]; ring
  have h_sub_a : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (-b) a := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have h_sub_b' : Set.Ioo (0 : ℝ) b' ⊆ Set.Ioo (-b) a := fun y hy ↦
    ⟨by linarith [hy.1], lt_of_lt_of_le hy.2 hb'_le_a⟩
  have hf_nn_a : ∀ x ∈ Set.Ioo (0 : ℝ) a, 0 ≤ f x := fun x hx ↦
    hf0 ▸ hf_mono ⟨by linarith, ha⟩ (h_sub_a hx) hx.1.le
  have htend_left : Tendsto (fun n : ℕ ↦ ∫ y in Set.Ioo (0 : ℝ) b', min (f y) (n : ℝ) * g (-y))
      atTop (nhds (∫ y in Set.Ioo (0 : ℝ) b', f y * g (-y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ f y * g (-y)) (fun n ↦
      (((hf_cont.mono h_sub_b').inf continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).mul hg_left_intOn.aestronglyMeasurable) hfg_left_intOn (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hmin_nn := le_min (hf_nn_a y ⟨hy.1, lt_of_lt_of_le hy.2 hb'_le_a⟩) (Nat.cast_nonneg n)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmin_nn (hg_left_nn y hy))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hg_left_nn y hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      obtain ⟨N, hN⟩ := exists_nat_ge (f y)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  have htend_right : Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioo (0 : ℝ) a, min (f x) (n : ℝ) * g x)
      atTop (nhds (∫ x in Set.Ioo (0 : ℝ) a, f x * g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ f x * g x) (fun n ↦
      (((hf_cont.mono h_sub_a).inf continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).mul hg_right_intOn.aestronglyMeasurable) hfg_right_intOn (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hmin_nn := le_min (hf_nn_a x hx) (Nat.cast_nonneg n)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmin_nn (hg_right_nn x hx))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hg_right_nn x hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      obtain ⟨N, hN⟩ := exists_nat_ge (f x)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  rw [intervalIntegral.integral_of_le hb'.le, intervalIntegral.integral_of_le ha.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact le_of_tendsto_of_tendsto' htend_left htend_right hle_trunc

end SkewedIntegral

/-! ### Canonical Wells lower bound for the D-vector model (Theorem 5.1) -/

section CanonicalDVector

private def shiftedBetaIntegrand (D m : ℕ) (y : ℝ) : ℝ :=
  y ^ (2 * m + 1) * (1 - 1 / (D : ℝ) - y) ^ (((D : ℝ) - 3) / 2) /
    (y + 1 / (D : ℝ)) ^ (1 / 2 : ℝ)

private lemma image_shift_sq_Ioo {D : ℕ} (hD : 2 ≤ D) :
    (fun x : ℝ ↦ x ^ 2 - 1 / (D : ℝ)) '' Set.Ioo 0 1 =
      Set.Ioo (-(1 / (D : ℝ))) (1 - 1 / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hx2_lt : x ^ 2 < 1 := by nlinarith
    constructor <;> linarith
  · rintro ⟨hy0, hy1⟩
    have hub_pos : 0 < y + 1 / (D : ℝ) := by linarith
    have hub_lt : y + 1 / (D : ℝ) < 1 := by linarith
    refine ⟨Real.sqrt (y + 1 / (D : ℝ)), ⟨Real.sqrt_pos.mpr hub_pos, ?_⟩, ?_⟩
    · calc Real.sqrt (y + 1 / (D : ℝ)) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt (le_of_lt hub_pos) hub_lt
        _ = 1 := Real.sqrt_one
    · rw [Real.sq_sqrt (le_of_lt hub_pos)]
      ring

private lemma hasDerivWithinAt_shift_sq (b x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 - b) (2 * x) (Set.Ioo 0 1) x := by
  simpa using ((hasDerivAt_pow 2 x).sub_const b).hasDerivWithinAt

private lemma odd_moment_dVector_eq_shifted {D : ℕ} (hD : 2 ≤ D) (m : ℕ) :
    ∫ x, (x ^ 2 - 1 / (D : ℝ)) ^ (2 * m + 1) ∂(dVectorComponentMeasure D) =
      dVectorNormConst D *
        ∫ y in Set.Ioo (-(1 / (D : ℝ))) (1 - 1 / (D : ℝ)), shiftedBetaIntegrand D m y := by
  have := isProbabilityMeasure_dVectorComponentMeasure hD
  let b : ℝ := 1 / (D : ℝ)
  have hf_int : Integrable (fun x : ℝ ↦ (x ^ 2 - b) ^ (2 * m + 1)) (dVectorComponentMeasure D) := by
    refine (integrable_const ((1 + |b|) ^ (2 * m + 1))).mono'
      (((aestronglyMeasurable_id.pow 2).sub aestronglyMeasurable_const).pow _) ?_
    filter_upwards [ae_iff.mpr (dVectorComponentMeasure_support_subset D)] with x hx
    rcases Set.mem_Icc.mp hx with ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_pow]
    have hx2 : |x ^ 2| ≤ 1 := by
      rw [abs_pow]
      have habs : |x| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
      nlinarith [abs_nonneg x]
    have hsub : |x ^ 2 - b| ≤ 1 + |b| := by
      calc |x ^ 2 - b| ≤ |x ^ 2| + |b| := abs_sub _ _
        _ ≤ 1 + |b| := add_le_add_left hx2 _
    exact pow_le_pow_left₀ (abs_nonneg _) hsub _
  have hint_vol : Integrable (fun x ↦ dVectorDensity D x * (x ^ 2 - b) ^ (2 * m + 1)) volume :=
    (integrable_dVectorDensity_mul_iff D _).mp hf_int
  have hLHS : ∫ x, (x ^ 2 - b) ^ (2 * m + 1) ∂(dVectorComponentMeasure D) =
      2 * ∫ x in Set.Ioo (0 : ℝ) 1, dVectorDensity D x * (x ^ 2 - b) ^ (2 * m + 1) := by
    rw [dVectorComponentMeasure, integral_withDensity_eq_integral_toReal_smul
      ((measurable_dVectorDensity D).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h0 : ∫ x, (ENNReal.ofReal (dVectorDensity D x)).toReal • (x ^ 2 - b) ^ (2 * m + 1) =
        ∫ x in Set.Ioo (-1 : ℝ) 1, dVectorDensity D x * (x ^ 2 - b) ^ (2 * m + 1) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, ENNReal.toReal_ofReal (dVectorDensity_nonneg D x),
          smul_eq_mul]
      · simp only [Set.indicator_of_notMem hx, dVectorDensity_of_notMem hx, ENNReal.ofReal_zero,
          ENNReal.toReal_zero, zero_smul]
    rw [h0, setIntegral_congr_set (Ioo_ae_eq_union_zero (by norm_num) zero_lt_one),
      setIntegral_union
        (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo hint_vol.integrableOn hint_vol.integrableOn,
      setIntegral_Ioo_neg_one_zero_dVectorDensity_mul]
    have heven_f : (fun x : ℝ ↦ dVectorDensity D x * ((-x) ^ 2 - b) ^ (2 * m + 1)) =
        fun x ↦ dVectorDensity D x * (x ^ 2 - b) ^ (2 * m + 1) := by
      ext x; rw [neg_sq]
    rw [heven_f, ← two_mul]
  let g_shift : ℝ → ℝ := shiftedBetaIntegrand D m
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo (a := 0) (b := 1))
    (fun x _ ↦ hasDerivWithinAt_shift_sq b x)
    (fun x hx y hy hxy ↦ by dsimp at hxy; nlinarith [hx.1, hy.1])
    g_shift
  rw [image_shift_sq_Ioo hD] at hchange
  rw [hLHS, hchange]
  refine Eq.symm ?_
  calc dVectorNormConst D * ∫ x in Set.Ioo (0 : ℝ) 1, |2 * x| • g_shift (x ^ 2 - b)
      = dVectorNormConst D • ∫ x in Set.Ioo (0 : ℝ) 1, |2 * x| • g_shift (x ^ 2 - b) := by
          rw [smul_eq_mul]
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, dVectorNormConst D • (|2 * x| • g_shift (x ^ 2 - b)) :=
          (integral_smul (dVectorNormConst D) _).symm
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, dVectorNormConst D * (|2 * x| * g_shift (x ^ 2 - b)) := by
          simp only [smul_eq_mul]
    _ = 2 * ∫ x in Set.Ioo (0 : ℝ) 1, dVectorDensity D x * (x ^ 2 - b) ^ (2 * m + 1) := by
          rw [← smul_eq_mul, ← integral_smul]
          refine setIntegral_congr_fun (measurableSet_Ioo (a := 0) (b := 1)) fun (x : ℝ) hx ↦ ?_
          have habs : |2 * x| = 2 * x := abs_of_pos (by linarith [hx.1])
          have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
          have hxb_eq : x ^ 2 - b + b = x ^ 2 := by ring
          have h1xb_eq : 1 - b - (x ^ 2 - b) = 1 - x ^ 2 := by ring
          have hden : (x ^ 2 - b + b) ^ (1 / 2 : ℝ) = x := by
            rw [hxb_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hx.1)]
          dsimp [g_shift, shiftedBetaIntegrand, b]
          rw [habs, hden, h1xb_eq, dVectorDensity_of_mem hx_mem]
          have hx_ne : x ≠ 0 := ne_of_gt hx.1
          field_simp

/-- Canonical Wells lower bound for the isotropic $D$-vector model: for every $D \ge 2$, the
single-component marginal measure $d\mu_D$ satisfies $T_-(\mu_D)^2 = 1/D$. -/
theorem isCanonicalLowerBound_dVectorComponentMeasure {D : ℕ} (hD : 2 ≤ D) :
    IsCanonicalLowerBound (dVectorComponentMeasure D) := by
  have := isProbabilityMeasure_dVectorComponentMeasure hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    linarith
  have hm2 : ∫ x, x ^ 2 ∂(dVectorComponentMeasure D) = 1 / (D : ℝ) :=
    integral_sq_dVectorComponentMeasure hD
  refine isCanonicalLowerBound_of_forall_odd_moment_nonneg
    (isEvenMeasure_dVectorComponentMeasure D)
    (dVectorComponentMeasure_support_subset D)
    (dVectorComponentMeasure_ne_dirac_zero hD)
    (by rw [hm2]; positivity) ?_
  rw [hm2]
  let a : ℝ := 1 - 1 / (D : ℝ)
  let b : ℝ := 1 / (D : ℝ)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ha_pos : 0 < a := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    have hb_le : b ≤ 1 / 2 := by
      dsimp [b]; rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith
    dsimp [a]; linarith
  have hab : b ≤ a := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
    have hb_le : b ≤ 1 / 2 := by
      dsimp [b]; rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith
    dsimp [a]; linarith
  have hc_pos : 0 < dVectorNormConst D := dVectorNormConst_pos hD
  have hm0_zero : ∫ y in Set.Ioo (-b) a, shiftedBetaIntegrand D 0 y = 0 := by
    have h0 := odd_moment_dVector_eq_shifted hD 0
    simp only [mul_zero, zero_add, pow_one] at h0
    have hint0 : ∫ x, (x ^ 2 - b) ∂(dVectorComponentMeasure D) = 0 := by
      have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2) (dVectorComponentMeasure D) := by
        refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_id.pow 2) ?_
        filter_upwards [ae_iff.mpr (dVectorComponentMeasure_support_subset D)] with x hx
        rcases Set.mem_Icc.mp hx with ⟨hlo, hhi⟩
        rw [Real.norm_eq_abs, abs_pow]
        have habs : |x| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
        nlinarith [abs_nonneg x]
      rw [integral_sub hx2_int (integrable_const b), integral_const, probReal_univ, one_smul, hm2]
      dsimp [b]; ring
    rw [hint0] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (ne_of_gt hc_pos)
  have hm0_intOn : IntegrableOn (shiftedBetaIntegrand D 0) (Set.Ioo (-b) a) := by
    have habs_intOn : IntegrableOn (fun y : ℝ ↦ |shiftedBetaIntegrand D 0 y|) (Set.Ioo (-b) a) := by
      have hdom : IntegrableOn (fun x : ℝ ↦ (2 * (1 + |b|) / dVectorNormConst D) *
          dVectorDensity D x) (Set.Ioo 0 1) :=
        ((integrable_dVectorDensity hD).const_mul _).integrableOn
      have hint_lhs : IntegrableOn
          (fun x : ℝ ↦ |2 * x| • |shiftedBetaIntegrand D 0 (x ^ 2 - b)|)
          (Set.Ioo 0 1) := by
        refine hdom.mono' (Measurable.aestronglyMeasurable (by
          unfold shiftedBetaIntegrand; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have habs : |2 * x| = 2 * x := abs_of_pos (by linarith [hx.1])
        have hden : (x ^ 2 - b + 1 / (D : ℝ)) ^ (1 / 2 : ℝ) = x := by
          have : x ^ 2 - b + 1 / (D : ℝ) = x ^ 2 := by dsimp [b]; ring
          rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hx.1)]
        have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
        dsimp [shiftedBetaIntegrand]
        rw [habs, hden, pow_one,
          show 1 - 1 / (D : ℝ) - (x ^ 2 - b) = 1 - x ^ 2 by dsimp [b]; ring,
          dVectorDensity_of_mem hx_mem]
        have hx_ne : x ≠ 0 := ne_of_gt hx.1
        have h1x_nn : 0 ≤ (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2) :=
          Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _
        have hpos_x : 0 ≤ 2 * x := by linarith [hx.1]
        rw [abs_of_nonneg (mul_nonneg hpos_x (abs_nonneg _)), abs_div, abs_mul,
          abs_of_nonneg h1x_nn, abs_of_pos hx.1]
        have hsimp : 2 * x * (|x ^ 2 - b| * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2) / x) =
            2 * |x ^ 2 - b| * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2) := by field_simp
        rw [hsimp]
        have hx2_le : |x ^ 2 - b| ≤ 1 + |b| := by
          calc |x ^ 2 - b| ≤ |x ^ 2| + |b| := abs_sub _ _
            _ ≤ 1 + |b| := by
              rw [abs_of_pos (sq_pos_of_pos hx.1)]
              have hx2_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
              linarith
        have hc_ne : dVectorNormConst D ≠ 0 := ne_of_gt hc_pos
        calc 2 * |x ^ 2 - b| * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)
            ≤ 2 * (1 + |b|) * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2) := by gcongr
          _ = 2 * (1 + |b|) / dVectorNormConst D *
                (dVectorNormConst D * (1 - x ^ 2) ^ (((D : ℝ) - 3) / 2)) := by field_simp
      rw [← image_shift_sq_Ioo hD]
      exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        (measurableSet_Ioo (a := 0) (b := 1))
        (fun x _ ↦ hasDerivWithinAt_shift_sq b x)
        (fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1])
        (fun y : ℝ ↦ |shiftedBetaIntegrand D 0 y|)).mpr hint_lhs
    exact habs_intOn.mono' (Measurable.aestronglyMeasurable (by
      unfold shiftedBetaIntegrand; fun_prop))
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs])
  intro m
  rw [odd_moment_dVector_eq_shifted hD m]
  refine mul_nonneg (le_of_lt hc_pos) ?_
  by_cases hD2_eq : D = 2
  · subst hD2_eq
    have hodd_int : ∀ y ∈ Set.Ioo (-(1 / (2 : ℝ))) (1 / 2),
        shiftedBetaIntegrand 2 m (-y) = -shiftedBetaIntegrand 2 m y := by
      intro y hy
      have hy_lo : 0 < 1 / (2 : ℝ) + y := by linarith [hy.1]
      have hy_hi : 0 < 1 / (2 : ℝ) - y := by linarith [hy.2]
      dsimp [shiftedBetaIntegrand]
      have hnum_exp : ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) := by norm_num
      have h1 : (1 - 1 / (2 : ℝ) - -y) = 1 / (2 : ℝ) + y := by ring
      have h2 : (1 - 1 / (2 : ℝ) - y) = 1 / (2 : ℝ) - y := by ring
      have h3 : (-y + 1 / (2 : ℝ)) = 1 / (2 : ℝ) - y := by ring
      have h4 : (y + 1 / (2 : ℝ)) = 1 / (2 : ℝ) + y := by ring
      rw [hnum_exp, h1, h2, h3, h4, Odd.neg_pow ⟨m, rfl⟩ y,
        Real.rpow_neg (le_of_lt hy_lo), Real.rpow_neg (le_of_lt hy_hi)]
      field_simp
    have himg : (Neg.neg : ℝ → ℝ) '' Set.Ioo (-(1 / (2 : ℝ))) (1 / 2) =
        Set.Ioo (-(1 / (2 : ℝ))) (1 / 2) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨hy1, hy2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioo (a := -(1 / (2 : ℝ))) (b := 1 / 2))
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
      neg_injective.injOn
      (shiftedBetaIntegrand 2 m)
    rw [himg] at hch
    have hneg_eq : ∫ y in Set.Ioo (-(1 / (2 : ℝ))) (1 / 2), shiftedBetaIntegrand 2 m y =
        - ∫ y in Set.Ioo (-(1 / (2 : ℝ))) (1 / 2), shiftedBetaIntegrand 2 m y := by
      conv_lhs => rw [hch]
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp [smul_eq_mul, hodd_int y hy]
    have hzero : ∫ y in Set.Ioo (-(1 / (2 : ℝ))) (1 / 2), shiftedBetaIntegrand 2 m y = 0 := by
      linarith
    have h12 : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h12]
    exact le_of_eq hzero.symm
  · have hD3 : 3 ≤ D := by omega
    cases m with
    | zero =>
      simpa [a, b] using le_of_eq hm0_zero.symm
    | succ k =>
      let m' := k + 1
      let g : ℝ → ℝ := fun y ↦
        |y| * (a - y) ^ (((D : ℝ) - 3) / 2) / (y + b) ^ (1 / 2 : ℝ)
      let f : ℝ → ℝ := fun y ↦ if 0 ≤ y then y ^ (2 * m') else -(y ^ (2 * m'))
      have hg_abs_on : ∀ y ∈ Set.Ioo (-b) a, g y = |shiftedBetaIntegrand D 0 y| := by
        intro y hy
        dsimp [g, shiftedBetaIntegrand, a, b] at hy ⊢
        rw [abs_div, abs_mul, pow_one]
        have h1 : |(1 - 1 / (D : ℝ) - y) ^ (((D : ℝ) - 3) / 2)| =
            (1 - 1 / (D : ℝ) - y) ^ (((D : ℝ) - 3) / 2) :=
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hy.2]) _)
        have h2 : |(y + 1 / (D : ℝ)) ^ (1 / 2 : ℝ)| = (y + 1 / (D : ℝ)) ^ (1 / 2 : ℝ) :=
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
        rw [h1, h2]
      have hg_intOn : IntegrableOn g (Set.Ioo (-b) a) :=
        IntegrableOn.congr_fun hm0_intOn.norm
          (fun y hy ↦ by simp [Real.norm_eq_abs, hg_abs_on y hy]) measurableSet_Ioo
      have hg_int : IntervalIntegrable g volume (-b) a := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith),
          integrableOn_Ioc_iff_integrableOn_Ioo]
        exact hg_intOn
      have hg_nn : ∀ y ∈ Set.Ioo (-b) a, 0 ≤ g y := fun y hy ↦ by
        rw [hg_abs_on y hy]; exact abs_nonneg _
      have hg_bal : ∫ y in (-b)..0, g y = ∫ y in 0..a, g y := by
        have h1 : ∫ y in (-b)..0, g y = - ∫ y in Set.Ioo (-b) 0, shiftedBetaIntegrand D 0 y := by
          rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
            ← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          dsimp [g, shiftedBetaIntegrand, a, b]
          rw [abs_of_neg hy.2, pow_one]; ring
        have h2 : ∫ y in 0..a, g y = ∫ y in Set.Ioo 0 a, shiftedBetaIntegrand D 0 y := by
          rw [intervalIntegral.integral_of_le (le_of_lt ha_pos), integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          dsimp [g, shiftedBetaIntegrand, a, b]
          rw [abs_of_pos hy.1, pow_one]
        have hsplit0 : (∫ y in Set.Ioo (-b) 0, shiftedBetaIntegrand D 0 y) +
            (∫ y in Set.Ioo 0 a, shiftedBetaIntegrand D 0 y) = 0 := by
          rw [← setIntegral_union
            (Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.2, h2.1])
            measurableSet_Ioo
            (hm0_intOn.mono_set (Set.Ioo_subset_Ioo le_rfl (le_of_lt ha_pos)))
            (hm0_intOn.mono_set (Set.Ioo_subset_Ioo (by linarith) le_rfl)),
            ← setIntegral_congr_set (Ioo_ae_eq_union_zero (neg_lt_zero.mpr hb_pos) ha_pos)]
          exact hm0_zero
        rw [h1, h2]; linarith
      have hg_skew : ∀ y : ℝ, 0 ≤ y → y < b → g y ≤ g (-y) := by
        intro y hy0 hyb
        rcases eq_or_lt_of_le hy0 with rfl | hy_pos
        · simp [g]
        · dsimp [g]
          rw [abs_neg, abs_of_pos hy_pos, mul_div_assoc, mul_div_assoc]
          have hexp_nn : (0 : ℝ) ≤ ((D : ℝ) - 3) / 2 := by
            have : (3 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD3
            linarith
          have hnum : (a - y) ^ (((D : ℝ) - 3) / 2) ≤ (a - -y) ^ (((D : ℝ) - 3) / 2) :=
            Real.rpow_le_rpow (by linarith) (by linarith) hexp_nn
          have hden : (-y + b) ^ (1 / 2 : ℝ) ≤ (y + b) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          have hden_pos : 0 < (-y + b) ^ (1 / 2 : ℝ) :=
            Real.rpow_pos_of_pos (by linarith) _
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hy_pos)
          exact div_le_div₀ (Real.rpow_nonneg (by linarith) _) hnum hden_pos hden
      have hf_odd : ∀ y : ℝ, f (-y) = -f y := fun y ↦ by
        dsimp [f]
        rcases lt_trichotomy y 0 with hlt | rfl | hgt
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith)),
            ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hlt h),
            Even.neg_pow ⟨m', two_mul m'⟩ y, neg_neg]
        · simp [m']
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h (le_of_lt hgt)),
            Even.neg_pow ⟨m', two_mul m'⟩ y]
      have hf_mono : Monotone f := by
        intro y₁ y₂ hy
        dsimp [f]
        split_ifs with h1 h2 h2
        · exact pow_le_pow_left₀ h1 hy (2 * m')
        · linarith
        · have hp1 : 0 ≤ y₁ ^ (2 * m') := Even.pow_nonneg ⟨m', two_mul m'⟩ y₁
          have hp2 : 0 ≤ y₂ ^ (2 * m') := Even.pow_nonneg ⟨m', two_mul m'⟩ y₂
          linarith
        · push Not at h1 h2
          have hneg : 0 < -y₂ ∧ -y₂ ≤ -y₁ := ⟨by linarith, by linarith⟩
          have hp : (-y₂) ^ (2 * m') ≤ (-y₁) ^ (2 * m') :=
            pow_le_pow_left₀ (le_of_lt hneg.1) hneg.2 (2 * m')
          rw [Even.neg_pow ⟨m', two_mul m'⟩ y₂, Even.neg_pow ⟨m', two_mul m'⟩ y₁] at hp
          linarith
      have hf_cont : Continuous f := by
        refine Continuous.if (fun y hy ↦ ?_) (continuous_pow (2 * m')) (continuous_pow (2 * m')).neg
        change y ∈ frontier (Set.Ici (0 : ℝ)) at hy
        rw [frontier_Ici] at hy
        have hy0 : y = 0 := Set.mem_singleton_iff.mp hy
        simp [hy0, m']
      have hL43 := integral_odd_mul_skewed_nonneg ha_pos hb_pos hg_int hg_nn hg_bal hg_skew
        (fun x _ _ ↦ hf_odd x) (hf_mono.monotoneOn _) hf_cont.continuousOn
        (by simpa [mul_comm] using hg_int.continuousOn_mul hf_cont.continuousOn)
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at hL43
      have hfg_eq : ∀ y : ℝ, f y * g y = shiftedBetaIntegrand D m' y := by
        intro y
        dsimp [f, g, shiftedBetaIntegrand, a, b]
        rcases lt_trichotomy y 0 with hlt | rfl | hgt
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hlt h), abs_of_neg hlt,
            pow_succ]
          ring
        · simp [m']
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (le_of_lt hgt)), abs_of_pos hgt,
            pow_succ]
          ring
      have hint_eq : ∫ y in Set.Ioo (-b) a, f y * g y =
          ∫ y in Set.Ioo (-b) a, shiftedBetaIntegrand D m' y :=
        setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ hfg_eq y
      rw [hint_eq] at hL43
      simpa [a, b, m'] using hL43

/-- Critical-temperature lower bound for the isotropic $D$-vector model: for every $D \ge 2$ and
every ferromagnetic pair interaction $J \ge 0$, $T_c(\mu_D) \ge \frac{1}{D} T_c(b_1)$. -/
theorem criticalTemp_dVectorComponentMeasure_ge {d : ℕ}
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    {D : ℕ} (hD : 2 ≤ D)
    (hdecay : (highTempDecaySet J (dVectorComponentMeasure D)).Nonempty) :
    (1 / (D : ℝ)) * criticalTemp J (bernoulliMeasure 1) ≤
      criticalTemp J (dVectorComponentMeasure D) := by
  have := isProbabilityMeasure_dVectorComponentMeasure hD
  have h := criticalTemp_ge_second_moment_mul hJ
    (isEvenMeasure_dVectorComponentMeasure D)
    (dVectorComponentMeasure_support_subset D)
    (dVectorComponentMeasure_ne_dirac_zero hD)
    (isCanonicalLowerBound_dVectorComponentMeasure hD)
    hdecay
  rwa [integral_sq_dVectorComponentMeasure hD] at h

end CanonicalDVector

end Papers.arxiv_2201_10128
