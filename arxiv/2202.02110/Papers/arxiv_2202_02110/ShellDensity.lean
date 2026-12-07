module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.AwgnConverse
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Power-Shell Input Distribution and Spherical Output Density Integral Identities

This module defines the uniform probability measure `shellSphereMeasure n P` supported on the
power shell $\mathcal{S}^{(n)}(\mathsf{P}) = \{x^n : \|x^n\|^2 = n\mathsf{P}\}$, defines its
AWGN output density `shellOutputDensity` and the Molavian-Jazi–Laneman shell output envelope
`pOutShell` (`main.tex:676–678`), and derives exact spherical integral representations of
`shellOutputDensity` in dimension $n = 1$ and $n \ge 2$.

## Main declarations

- `shellSphereMeasure`, `shellSphereMeasure_def`, `isProbabilityMeasure_shellSphereMeasure`,
  `shellSphereMeasure_compl_shellSet`, `shellSphereMeasure_real_compl_shellSet`.
- `shellOutputDensity`, `shellOutputDensity_def`, `shellOutputDensity_nonneg`,
  `measurable_shellOutputDensity`.
- `shellOutConstant`, `shellOutConstant_def`, `pOutShellWithConst`, `pOutShellWithConst_def`,
  `pOutShell`, `pOutShell_def`, `pOutShellWithConst_eq_factor`.
- `shellOutputDensity_one_eq`, `shellOutputDensity_ge_two_eq_integral_Ioo`,
  `integral_Ioo_one_sub_sq_rpow`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Appendix C.1 (`\eqref{eq:shell_distribution_firstpart}`): `shellSphereMeasure`.
- Appendix C.2 (`main.tex:676–678`): `pOutShell`, `shellOutConstant`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Uniform power-shell measure and AWGN output density -/

/-- Uniform probability distribution on the Euclidean power shell
$\mathcal{S}^{(n)}(\mathsf{P}) = \{x^n : \|x^n\|^2 = n \mathsf{P}\}$, obtained by scaling the
normalized surface measure `uniformSphereMeasure` on the unit sphere by $\sqrt{n \mathsf{P}}$. -/
@[expose] def shellSphereMeasure (n : ℕ) (P : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n)))

/-- Defining formula for `shellSphereMeasure`. -/
theorem shellSphereMeasure_def (n : ℕ) (P : ℝ) :
    shellSphereMeasure n P =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) := rfl

/-- For every `n ≠ 0`, `shellSphereMeasure n P` is a probability measure. -/
instance instIsProbabilityMeasureShellSphereMeasure (n : ℕ) [NeZero n] (P : ℝ) :
    IsProbabilityMeasure (shellSphereMeasure n P) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact ⟨⟨WithLp.toLp 2 fun _ ↦ 1, 0, fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
      simp at h0⟩⟩
  rw [shellSphereMeasure_def]
  infer_instance

/-- For every `0 < n`, `shellSphereMeasure n P` is a probability measure. -/
theorem isProbabilityMeasure_shellSphereMeasure {n : ℕ} (hn : 0 < n) (P : ℝ) :
    IsProbabilityMeasure (shellSphereMeasure n P) :=
  @instIsProbabilityMeasureShellSphereMeasure n ⟨hn.ne'⟩ P

/-- When `0 ≤ P`, `shellSphereMeasure n P` assigns zero measure to `(shellSet n P)ᶜ`
(zero cost-violation probability). -/
theorem shellSphereMeasure_compl_shellSet (n : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    shellSphereMeasure n P (shellSet n P)ᶜ = 0 := by
  have hmeas_shell : MeasurableSet (shellSet n P) := by
    have hset : shellSet n P =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ⁻¹' {(n : ℝ) * P} := by
      ext x; simp [mem_shellSet_iff]
    rw [hset]
    exact (measurableSet_singleton _).preimage (by fun_prop)
  rw [shellSphereMeasure_def, Measure.map_apply (by fun_prop) hmeas_shell.compl]
  have hpre : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) ⁻¹' (shellSet n P)ᶜ = ∅ := by
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_shellSet_iff, mem_empty_iff_false, iff_false,
      not_not]
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)]
  rw [hpre, measure_empty]

/-- Real-valued counterpart of `shellSphereMeasure_compl_shellSet`. -/
theorem shellSphereMeasure_real_compl_shellSet (n : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (shellSphereMeasure n P).real (shellSet n P)ᶜ = 0 := by
  rw [measureReal_def, shellSphereMeasure_compl_shellSet n hP, ENNReal.toReal_zero]

/-- Output density induced by `shellSphereMeasure n P` over an `n`-block real AWGN channel of gain
`g`, with respect to `blockVolume n`. -/
@[expose] def shellOutputDensity (n : ℕ) (g P : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, blockAwgnDensity n g x y ∂shellSphereMeasure n P

/-- Defining formula for `shellOutputDensity`. -/
theorem shellOutputDensity_def (n : ℕ) (g P : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    shellOutputDensity n g P y = ∫ x, blockAwgnDensity n g x y ∂shellSphereMeasure n P := rfl

/-- Nonnegativity of `shellOutputDensity`. -/
theorem shellOutputDensity_nonneg (n : ℕ) (g P : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ shellOutputDensity n g P y := by
  rw [shellOutputDensity_def]
  exact integral_nonneg fun x ↦ by
    rw [blockAwgnDensity_def]
    exact Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _

/-- Measurability of `shellOutputDensity n g P`. -/
theorem measurable_shellOutputDensity (n : ℕ) (g P : ℝ) :
    Measurable (shellOutputDensity n g P) := by
  have hfun_eq : shellOutputDensity n g P =
      fun y ↦ ∫ x, blockAwgnDensity n g x y ∂shellSphereMeasure n P :=
    funext (shellOutputDensity_def n g P)
  rw [hfun_eq]
  have hmeas_gauss : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 1 p.2) =
        fun p ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / 2) := by
      ext p; simp [gaussianPDFReal_def]
    rw [hfun]; fun_prop
  have hmeas_unc : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      blockAwgnDensity n g p.1 p.2) := by
    simp_rw [blockAwgnDensity_def, awgnDensity_def]
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt g * p.1 i) :=
      measurable_const.mul ((measurable_pi_apply i).comp
        ((WithLp.measurable_ofLp 2 _).comp measurable_fst))
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.2 i) :=
      (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)
    exact hmeas_gauss.comp (hm1.prodMk hm2)
  have hfin : IsFiniteMeasure (shellSphereMeasure n P) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hz : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 :=
        Subsingleton.elim _ _
      rw [shellSphereMeasure_def, hz, Measure.map_zero]
      infer_instance
    · have : NeZero n := ⟨hn⟩
      infer_instance
  exact ((hmeas_unc.stronglyMeasurable).integral_prod_left'
    (μ := shellSphereMeasure n P)).measurable

/-- Molavian-Jazi–Laneman shell output upper-bound constant $c = 27\sqrt{\pi/8}$ (`main.tex:678`).
-/
@[expose] def shellOutConstant : ℝ := 27 * Real.sqrt (Real.pi / 8)

/-- Defining formula for `shellOutConstant`. -/
theorem shellOutConstant_def : shellOutConstant = 27 * Real.sqrt (Real.pi / 8) := rfl

/-- Parameterized shell output upper bound $P_{\mathrm{out,shell}}^{(C)}(n, Q, t)$ (`main.tex:677`
with leading constant `C`), where $Q = g \mathsf{P}$ and $t = \|y^n\|^2 / n$. -/
@[expose] def pOutShellWithConst (C : ℝ) (n : ℕ) (Q t : ℝ) : ℝ :=
  let r := Real.sqrt (1 + 4 * Q * t)
  (C / 2) * ((1 + r) / Real.sqrt r) * Real.pi ^ (-(n : ℝ) / 2) *
    Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) * (1 + r) ^ (-(n : ℝ) / 2)

/-- Defining formula for `pOutShellWithConst`. -/
theorem pOutShellWithConst_def (C : ℝ) (n : ℕ) (Q t : ℝ) :
    pOutShellWithConst C n Q t =
      let r := Real.sqrt (1 + 4 * Q * t)
      (C / 2) * ((1 + r) / Real.sqrt r) * Real.pi ^ (-(n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) * (1 + r) ^ (-(n : ℝ) / 2) := rfl

/-- Molavian-Jazi–Laneman shell output upper bound $P_{\mathrm{out,shell}}(n, Q, t)$
(`main.tex:677`) with $c = 27\sqrt{\pi/8}$. -/
@[expose] def pOutShell (n : ℕ) (Q t : ℝ) : ℝ := pOutShellWithConst shellOutConstant n Q t

/-- Defining formula for `pOutShell`. -/
theorem pOutShell_def (n : ℕ) (Q t : ℝ) :
    pOutShell n Q t = pOutShellWithConst shellOutConstant n Q t := rfl

/-- Factored representation of `pOutShellWithConst` matching the $(2\pi)^{-n/2} e^{-n(t+Q)/2}$
radial prefactor of `shellOutputDensity`. -/
theorem pOutShellWithConst_eq_factor (C : ℝ) (n : ℕ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0 ≤ t) :
    pOutShellWithConst C n Q t =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) * (t + Q) / 2) *
        (C * ((1 + Real.sqrt (1 + 4 * Q * t)) / (2 * Real.sqrt (Real.sqrt (1 + 4 * Q * t)))) *
          ((1 + Real.sqrt (1 + 4 * Q * t)) / 2) ^ (-(n : ℝ) / 2) *
          Real.exp ((n : ℝ) * (Real.sqrt (1 + 4 * Q * t) - 1) / 2)) := by
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h1r_pos : 0 < 1 + r := by linarith
  have hpi : (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((1 + r) / 2) ^ (-(n : ℝ) / 2) =
      Real.pi ^ (-(n : ℝ) / 2) * (1 + r) ^ (-(n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hmul : 2 * Real.pi * ((1 + r) / 2) = Real.pi * (1 + r) := by ring
    rw [hmul, Real.mul_rpow Real.pi_pos.le h1r_pos.le]
  have hexp : Real.exp (-(n : ℝ) * (t + Q) / 2) * Real.exp ((n : ℝ) * (r - 1) / 2) =
      Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [pOutShellWithConst_def]
  calc (C / 2) * ((1 + r) / Real.sqrt r) * Real.pi ^ (-(n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) * (1 + r) ^ (-(n : ℝ) / 2)
      = (C * ((1 + r) / (2 * Real.sqrt r))) *
          (Real.pi ^ (-(n : ℝ) / 2) * (1 + r) ^ (-(n : ℝ) / 2)) *
          Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) := by ring
    _ = (C * ((1 + r) / (2 * Real.sqrt r))) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((1 + r) / 2) ^ (-(n : ℝ) / 2)) *
          (Real.exp (-(n : ℝ) * (t + Q) / 2) * Real.exp ((n : ℝ) * (r - 1) / 2)) := by
        rw [hpi, hexp]
    _ = _ := by ring

/-! ### Exact spherical integral representations of `shellOutputDensity` -/

/-- Exact exponential quadratic formula for `blockAwgnDensity n g x y`. -/
theorem blockAwgnDensity_eq_rpow_exp (n : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (x y : EuclideanSpace ℝ (Fin n)) :
    blockAwgnDensity n g x y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-(‖y‖ ^ 2 + g * ‖x‖ ^ 2 - 2 * Real.sqrt g * ⟪y, x⟫_ℝ) / 2) := by
  rw [blockAwgnDensity_def]
  simp_rw [awgnDensity_def, gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hpi : ((Real.sqrt (2 * Real.pi))⁻¹) ^ n = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) n,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hsum : (∑ i : Fin n, -(y i - Real.sqrt g * x i) ^ 2 / 2) =
      -(‖y‖ ^ 2 + g * ‖x‖ ^ 2 - 2 * Real.sqrt g * ⟪y, x⟫_ℝ) / 2 := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    have hexpand : ∑ i : Fin n, (y i - Real.sqrt g * x i) ^ 2 =
        (∑ i : Fin n, y i ^ 2) + g * (∑ i : Fin n, x i ^ 2) -
          2 * Real.sqrt g * (∑ i : Fin n, y i * x i) := by
      have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg
      have hterm : ∀ i : Fin n, (y i - Real.sqrt g * x i) ^ 2 =
          y i ^ 2 + g * x i ^ 2 - 2 * Real.sqrt g * (y i * x i) := fun i ↦ by
        calc (y i - Real.sqrt g * x i) ^ 2
            = y i ^ 2 + Real.sqrt g ^ 2 * x i ^ 2 - 2 * Real.sqrt g * (y i * x i) := by ring
          _ = y i ^ 2 + g * x i ^ 2 - 2 * Real.sqrt g * (y i * x i) := by rw [hsq]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)
  rw [hpi, hsum]

private lemma shellOutputDensity_eq_integral_uniformSphere {n : ℕ}
    {g P : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P) (y : EuclideanSpace ℝ (Fin n)) :
    shellOutputDensity n g P y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 + (n : ℝ) * (g * P)) / 2) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (Real.sqrt ((n : ℝ) * (g * P)) * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ blockAwgnDensity n g x y) := by
    simp_rw [blockAwgnDensity_eq_rpow_exp n hg _ y]
    fun_prop
  have hmap :
      (∫ x, blockAwgnDensity n g x y
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))))) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        blockAwgnDensity n g (Real.sqrt ((n : ℝ) * P) • (u : EuclideanSpace ℝ (Fin n))) y
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    integral_map (by fun_prop) hcont.aestronglyMeasurable
  rw [shellOutputDensity_def, shellSphereMeasure_def, hmap, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
  rw [blockAwgnDensity_eq_rpow_exp n hg _ y, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP), real_inner_smul_right]
  have hsqrt : Real.sqrt g * Real.sqrt ((n : ℝ) * P) = Real.sqrt ((n : ℝ) * (g * P)) := by
    rw [← Real.sqrt_mul hg, show g * ((n : ℝ) * P) = (n : ℝ) * (g * P) by ring]
  rw [mul_assoc ((2 * Real.pi) ^ (-(n : ℝ) / 2)), ← Real.exp_add]
  congr 2
  calc -(‖y‖ ^ 2 + g * ((n : ℝ) * P) -
          2 * Real.sqrt g * (Real.sqrt ((n : ℝ) * P) * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ)) / 2
      = -(‖y‖ ^ 2 + (n : ℝ) * (g * P)) / 2 +
          (Real.sqrt g * Real.sqrt ((n : ℝ) * P)) * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
        ring
    _ = -(‖y‖ ^ 2 + (n : ℝ) * (g * P)) / 2 +
          Real.sqrt ((n : ℝ) * (g * P)) * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
        rw [hsqrt]

/-- Exact hyperbolic-cosine formula for `shellOutputDensity` in dimension `n = 1`. -/
theorem shellOutputDensity_one_eq {g P : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P)
    (y : EuclideanSpace ℝ (Fin 1)) :
    shellOutputDensity 1 g P y =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 + 1 * (g * P)) / 2) *
        Real.cosh (Real.sqrt (1 * (g * P)) * ‖y‖) := by
  rw [shellOutputDensity_eq_integral_uniformSphere hg hP y]
  simp only [Nat.cast_one]
  congr 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨WithLp.toLp 2 (fun _ ↦ 1), mem_sphere_zero_iff_norm.mpr (by
      rw [EuclideanSpace.norm_eq]; simp)⟩
  let η : EuclideanSpace ℝ (Fin 1) := Real.sqrt (1 * (g * P)) • y
  have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      Real.exp (Real.sqrt (1 * (g * P)) * ⟪y, (u : EuclideanSpace ℝ (Fin 1))⟫_ℝ)) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        Real.exp ⟪η, (u : EuclideanSpace ℝ (Fin 1))⟫_ℝ := by
    ext u; simp [η, real_inner_smul_left]
  rw [heq, TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_of_finrank_eq_one hdim η e]
  have hy_abs : |y 0| = ‖y‖ := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hinner : |⟪η, (e : EuclideanSpace ℝ (Fin 1))⟫_ℝ| =
      Real.sqrt (1 * (g * P)) * ‖y‖ := by
    rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, e, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), hy_abs]
    simp
  rw [← Real.cosh_abs ⟪η, (e : EuclideanSpace ℝ (Fin 1))⟫_ℝ, hinner]

/-- Exact 1-dimensional Beta-weighted integral representation of `shellOutputDensity` for all
dimensions `n ≥ 2`. -/
theorem shellOutputDensity_ge_two_eq_integral_Ioo {n : ℕ} (hn : 2 ≤ n)
    {g P : ℝ} (hg : 0 ≤ g) (hP : 0 ≤ P) (y : EuclideanSpace ℝ (Fin n)) :
    let Q := g * P
    let t := ‖y‖ ^ 2 / (n : ℝ)
    let α := Real.sqrt (Q * t)
    shellOutputDensity n g P y =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) * (t + Q) / 2) *
        (Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))) *
          ∫ s in Ioo (-1 : ℝ) 1,
            (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2_le_dim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have hα_mul : Real.sqrt ((n : ℝ) * (g * P)) * ‖y‖ =
      (n : ℝ) * Real.sqrt (g * P * (‖y‖ ^ 2 / (n : ℝ))) := by
    nth_rewrite 1 [← Real.sqrt_sq (norm_nonneg y)]
    rw [← Real.sqrt_mul (mul_nonneg hn_pos.le (mul_nonneg hg hP)),
      show (n : ℝ) * (g * P) * ‖y‖ ^ 2 = (n : ℝ) ^ 2 * (g * P * (‖y‖ ^ 2 / (n : ℝ))) by
        field_simp [hn_pos.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  have hnorm_eq : ‖y‖ ^ 2 + (n : ℝ) * (g * P) = (n : ℝ) * (‖y‖ ^ 2 / (n : ℝ) + g * P) := by
    field_simp [hn_pos.ne']
  rw [shellOutputDensity_eq_integral_uniformSphere hg hP y, hnorm_eq]
  set α : ℝ := Real.sqrt (g * P * (‖y‖ ^ 2 / (n : ℝ)))
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha_pos : 0 < a := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [a]; linarith
  have : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha_pos ha_pos
  have hdim_eq : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1) / 2 = a := by
    simp [a]
  have hsphere_to_beta :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (Real.sqrt ((n : ℝ) * (g * P)) * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ x : ℝ, Real.exp ((n : ℝ) * α * (-1 + 2 * x)) ∂betaMeasure a a := by
    have h1 :
        (∫ r : ℝ, Real.exp (Real.sqrt ((n : ℝ) * (g * P)) * r)
          ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
            (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ))) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.exp (Real.sqrt ((n : ℝ) * (g * P)) * ⟪y, (u : EuclideanSpace ℝ (Fin n))⟫_ℝ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      integral_map (by fun_prop) (by fun_prop)
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure h2_le_dim y, hdim_eq] at h1
    have h2 :
        (∫ r : ℝ, Real.exp (Real.sqrt ((n : ℝ) * (g * P)) * r)
          ∂((betaMeasure a a).map (fun x : ℝ ↦ ‖y‖ * (-1 + 2 * x)))) =
        ∫ x : ℝ, Real.exp (Real.sqrt ((n : ℝ) * (g * P)) * (‖y‖ * (-1 + 2 * x)))
          ∂betaMeasure a a :=
      integral_map (by fun_prop) (by fun_prop)
    rw [← h1, h2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, hα_mul]
  rw [hsphere_to_beta, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha_pos ha_pos,
    smul_eq_mul]
  simp only [smul_eq_mul]
  have hcongr_Ioo :
      (∫ x in Ioo (0 : ℝ) 1,
        (x ^ (a - 1) * (1 - x) ^ (a - 1)) * Real.exp ((n : ℝ) * α * (-1 + 2 * x))) =
      (2 : ℝ) ^ (-(2 * a - 1)) *
        ∫ s in Ioo (-1 : ℝ) 1,
          (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) := by
    have hexp_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
        (x ^ (a - 1) * (1 - x) ^ (a - 1)) * Real.exp ((n : ℝ) * α * (-1 + 2 * x)) =
        (2 : ℝ) ^ (-(2 * a - 2)) *
          ((1 - (2 * x - 1) ^ 2) ^ (((n : ℝ) - 3) / 2) *
            Real.exp ((n : ℝ) * α * (2 * x - 1))) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      have hpow_base : 1 - (2 * x - 1) ^ 2 = 4 * (x * (1 - x)) := by ring
      have hpow_exp : ((n : ℝ) - 3) / 2 = a - 1 := by dsimp only [a]; ring
      rw [hpow_base, hpow_exp, Real.mul_rpow (by norm_num) (mul_pos hx0 hx1).le,
        Real.mul_rpow hx0.le hx1.le]
      have h4pow : (4 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (2 * a - 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [h4pow, show -1 + 2 * x = 2 * x - 1 by ring]
      have hcancel : (2 : ℝ) ^ (-(2 * a - 2)) * (2 : ℝ) ^ (2 * a - 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
      calc x ^ (a - 1) * (1 - x) ^ (a - 1) * Real.exp ((n : ℝ) * α * (2 * x - 1))
          = ((2 : ℝ) ^ (-(2 * a - 2)) * (2 : ℝ) ^ (2 * a - 2)) *
              (x ^ (a - 1) * (1 - x) ^ (a - 1) * Real.exp ((n : ℝ) * α * (2 * x - 1))) := by
            rw [hcancel, one_mul]
        _ = _ := by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hexp_eq, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (c := 2)
      (fun s ↦ (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s))
      two_ne_zero (-1)
    simp only [mul_zero, zero_add, mul_one, show (2 : ℝ) + (-1) = 1 by ring] at hcomp
    have hsub_eq : ∀ x : ℝ, 2 * x + -1 = 2 * x - 1 := fun x ↦ by ring
    simp_rw [hsub_eq] at hcomp
    rw [hcomp, smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two]
    congr 2; ring
  have hgamma_const : (1 / beta a a) * (2 : ℝ) ^ (-(2 * a - 1)) =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) := by
    have hdup := Real.Gamma_mul_Gamma_add_half a
    have ha_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2exp : (2 : ℝ) ^ (-(2 * a - 1)) = (2 : ℝ) ^ (1 - 2 * a) := by congr 1; ring
    have hbeta_eq : beta a a = Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a) := by
      rw [beta]; congr 2; ring
    have ha_half : a + 1 / 2 = (n : ℝ) / 2 := by dsimp only [a]; ring
    rw [hbeta_eq, h2exp, one_div_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero ha_ne ha_ne) (mul_ne_zero hpi_ne ha_ne)]
    calc Real.Gamma (2 * a) * 2 ^ (1 - 2 * a) * (Real.sqrt Real.pi * Real.Gamma a)
        = (Real.Gamma (2 * a) * 2 ^ (1 - 2 * a) * Real.sqrt Real.pi) * Real.Gamma a := by ring
      _ = (Real.Gamma a * Real.Gamma (a + 1 / 2)) * Real.Gamma a := by rw [← hdup]
      _ = Real.Gamma ((n : ℝ) / 2) * (Real.Gamma a * Real.Gamma a) := by rw [ha_half]; ring
  rw [hcongr_Ioo, ← mul_assoc _ ((2 : ℝ) ^ (-(2 * a - 1))), hgamma_const,
    ← mul_assoc ((2 * Real.pi) ^ (-(n : ℝ) / 2) * _)]
  dsimp only [a]
  rw [show -((n : ℝ) * (‖y‖ ^ 2 / (n : ℝ) + g * P)) / 2 =
    -(n : ℝ) * (‖y‖ ^ 2 / (n : ℝ) + g * P) / 2 by ring]

/-- Normalization and integrability of the symmetric Beta kernel `(1 - s ^ 2) ^ ((n - 3) / 2)`
on `Ioo (-1) 1` for every `n ≥ 2`. -/
theorem integral_Ioo_one_sub_sq_rpow {n : ℕ} (hn : 2 ≤ n) :
    (Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))) *
      (∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2)) = 1 ∧
      IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) := by
  have h := shellOutputDensity_ge_two_eq_integral_Ioo hn le_rfl le_rfl
    (0 : EuclideanSpace ℝ (Fin n))
  simp only [zero_mul, Real.sqrt_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, mul_zero, Real.exp_zero, mul_one] at h
  have hprob : IsProbabilityMeasure (shellSphereMeasure n 0) :=
    isProbabilityMeasure_shellSphereMeasure (by omega) 0
  have hlhs : shellOutputDensity n 0 0 (0 : EuclideanSpace ℝ (Fin n)) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [shellOutputDensity_def]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ blockAwgnDensity n 0 x 0) =
        fun _ ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
      ext x
      rw [blockAwgnDensity_eq_rpow_exp n le_rfl x 0]
      simp
    rw [heq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hlhs] at h
  have hpi_ne : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≠ 0 := by positivity
  have heq1 : (Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))) *
      (∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2)) = 1 := by
    have hmul : (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ((Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))) *
          ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2)) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
      rw [← mul_assoc]; exact h.symm
    exact mul_left_cancel₀ hpi_ne (by simpa [mul_one] using hmul)
  refine ⟨heq1, ?_⟩
  by_contra hnot
  have hint0 : ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) = 0 :=
    integral_undef hnot
  rw [hint0, mul_zero] at heq1
  exact zero_ne_one heq1

end Papers.arxiv_2202_02110
