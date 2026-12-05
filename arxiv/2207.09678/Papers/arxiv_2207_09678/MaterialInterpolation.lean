module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_09678.Defs

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Material Interpolation Schemes

Formalizes the solid–void cubic Bézier and shifted-Bézier interpolation curves and the
two-material power-law interpolations for Andrew Akerson, *Optimal Structures for Failure
Resistance Under Impact* (`arXiv:2207.09678v1`), formalized
under standard Lean axioms.

## Main declarations

- Solid–void density and Bézier parametrization:
  `interpDensity`, `bezierCoeff`, `bezierEta`, `bezierElasticVal`,
  `bezierElasticVal_sub_mul_bezierEta`, `bezierEtaDerivV`, `strictMono_bezierEta`,
  `existsUnique_bezierEta_eq`.
- Parameter inversion, endpoint slopes, and strict convexity of $B_e(\eta)$:
  `bezierParam`, `bezierElastic`, `bezierSlope`, `hasDerivWithinAt_bezierElastic_zero`,
  `hasDerivWithinAt_bezierElastic_one`, `hasDerivAt_bezierElastic`, `strictMonoOn_bezierElastic`,
  `strictConvexOn_bezierElastic`.
- Shifted Bézier curves $B_p, B_a$, statement discrepancy notes, and repaired void criteria:
  `shiftedBezier`, `bezierPlastic`, `bezierDamage`, `deltaP_lt_bezierElastic_of_eq_k1_mul`,
  `not_bezierElastic_lt_deltaP_fig4`, `not_bezierElastic_lt_deltaP_early`,
  `not_bezierElastic_lt_deltaP_late`, `sec4_strongVoids_repaired`, `sec4_toughVoids_repaired`,
  `sec4_bcPreservation_repaired`, `sec4_intermediate_repaired`, and explicit numerical bounds on
  `fig4Interpolation`.
- Two-material power-law interpolations:
  `powerInterpUp`, `powerInterpDown`, `strictConvexOn_powerInterpUp_Ici`,
  `strictConvexOn_powerInterpDown_Iic`, `table2MultiMat_strictConvexOn`,
  `table2MultiMatLate_strictConvexOn`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`), Section 4
  (`\label{sec:interp}`, Eqs. (48)–(60), Figure 4 `\label{fig:interpo}`) and Section 5.2
  (Eqs. (65)–(66)).

## Formalization notes

- In Section 4.1 (`main.tex`), the text states $B_e(\eta_{\min}) < \delta_p \ll 1$ and
  $B_e(\eta_{\min}) \ll \delta_p < \delta_a \ll 1$, and subsequently chooses
  $\delta_p = k_1 \eta_{\min}$ and $\delta_a = 9 k_1 \eta_{\min}$. Because $B_e$ is strictly
  convex on $[0, 1]$ with slope $k_1$ at $\eta = 0$, the exact algebraic identity
  $B_e(v) - k_1 \eta(v) = (1 - k_1) v^3 > 0$ implies $k_1 \eta_{\min} < B_e(\eta_{\min})$, so
  $B_e(\eta_{\min}) < \delta_p$ fails whenever $\delta_p = k_1 \eta_{\min}$ and
  $0 < \eta_{\min} < 1$, including for the Figure 4, early continuation, and late continuation
  parameter sets. The intended design inequalities
  $1 < B_p(\eta_{\min}) / B_e(\eta_{\min}) < B_a(\eta_{\min}) / B_e(\eta_{\min})$ and
  $B_a(\eta_{\min}) < B_a(1)$ remain valid without assuming $B_e(\eta_{\min}) < \delta_p$.
-/

public section

namespace Papers.arxiv_2207_09678

open Filter Set
open scoped Topology

/-! ### 1. Solid–Void Density and Cubic Bézier Parametrization -/

/-- Linear solid–void density interpolation $\rho(\eta) = \eta \rho_0$. -/
def interpDensity (rho0 eta : ℝ) : ℝ := eta * rho0

theorem interpDensity_def (rho0 eta : ℝ) : interpDensity rho0 eta = eta * rho0 := by rfl

@[simp, grind =]
theorem interpDensity_zero (rho0 : ℝ) : interpDensity rho0 0 = 0 := by
  rw [interpDensity_def, zero_mul]

@[simp, grind =]
theorem interpDensity_one (rho0 : ℝ) : interpDensity rho0 1 = rho0 := by
  rw [interpDensity_def, one_mul]

theorem interpDensity_pos {rho0 eta : ℝ} (hrho : 0 < rho0) (heta : 0 < eta) :
    0 < interpDensity rho0 eta := by
  rw [interpDensity_def]
  exact mul_pos heta hrho

theorem interpDensity_nonneg {rho0 eta : ℝ} (hrho : 0 ≤ rho0) (heta : 0 ≤ eta) :
    0 ≤ interpDensity rho0 eta := by
  rw [interpDensity_def]
  exact mul_nonneg heta hrho

/-- Bézier control-point weight $c = (1 - k_2) / (k_1 - k_2)$. -/
noncomputable def bezierCoeff (k1 k2 : ℝ) : ℝ := (1 - k2) / (k1 - k2)

theorem bezierCoeff_def (k1 k2 : ℝ) : bezierCoeff k1 k2 = (1 - k2) / (k1 - k2) := by rfl

theorem one_sub_bezierCoeff {k1 k2 : ℝ} (hne : k1 ≠ k2) :
    1 - bezierCoeff k1 k2 = (k1 - 1) / (k1 - k2) := by
  rw [bezierCoeff_def]
  have hdiff : k1 - k2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hdiff]
  ring

theorem one_sub_mul_bezierCoeff {k1 k2 : ℝ} (hne : k1 ≠ k2) :
    1 - k1 * bezierCoeff k1 k2 = k2 * (1 - bezierCoeff k1 k2) := by
  rw [one_sub_bezierCoeff hne, bezierCoeff_def]
  have hdiff : k1 - k2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hdiff]
  ring

theorem bezierCoeff_pos {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    0 < bezierCoeff k1 k2 := by
  rw [bezierCoeff_def]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

theorem bezierCoeff_lt_one {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierCoeff k1 k2 < 1 := by
  have hc : 0 < 1 - bezierCoeff k1 k2 := by
    rw [one_sub_bezierCoeff (by linarith)]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith

theorem bezierCoeff_mem_Ioo {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierCoeff k1 k2 ∈ Ioo 0 1 :=
  ⟨bezierCoeff_pos hk1 hk2, bezierCoeff_lt_one hk1 hk2⟩

/-- Parametric cubic Bézier pseudo-density $\eta(v) = c(3v - 3v^2) + v^3$. -/
noncomputable def bezierEta (k1 k2 v : ℝ) : ℝ :=
  bezierCoeff k1 k2 * (3 * v - 3 * v ^ 2) + v ^ 3

theorem bezierEta_def (k1 k2 v : ℝ) :
    bezierEta k1 k2 v = bezierCoeff k1 k2 * (3 * v - 3 * v ^ 2) + v ^ 3 := by rfl

@[simp, grind =]
theorem bezierEta_zero (k1 k2 : ℝ) : bezierEta k1 k2 0 = 0 := by
  rw [bezierEta_def]
  ring

@[simp, grind =]
theorem bezierEta_one (k1 k2 : ℝ) : bezierEta k1 k2 1 = 1 := by
  rw [bezierEta_def]
  ring

/-- Parametric cubic Bézier elastic energy factor $B_e(v) = k_1 c(3v - 3v^2) + v^3$. -/
noncomputable def bezierElasticVal (k1 k2 v : ℝ) : ℝ :=
  k1 * bezierCoeff k1 k2 * (3 * v - 3 * v ^ 2) + v ^ 3

theorem bezierElasticVal_def (k1 k2 v : ℝ) :
    bezierElasticVal k1 k2 v = k1 * bezierCoeff k1 k2 * (3 * v - 3 * v ^ 2) + v ^ 3 := by rfl

@[simp, grind =]
theorem bezierElasticVal_zero (k1 k2 : ℝ) : bezierElasticVal k1 k2 0 = 0 := by
  rw [bezierElasticVal_def]
  ring

@[simp, grind =]
theorem bezierElasticVal_one (k1 k2 : ℝ) : bezierElasticVal k1 k2 1 = 1 := by
  rw [bezierElasticVal_def]
  ring

/-- Key algebraic cancellation identity $B_e(v) - k_1 \eta(v) = (1 - k_1) v^3$. -/
theorem bezierElasticVal_sub_mul_bezierEta (k1 k2 v : ℝ) :
    bezierElasticVal k1 k2 v - k1 * bezierEta k1 k2 v = (1 - k1) * v ^ 3 := by
  rw [bezierElasticVal_def, bezierEta_def]
  ring

/-- Companion upper-slope identity $k_2 \eta(v) - B_e(v) = (k_2 - 1)(1 - (1 - v)^3)$. -/
theorem mul_bezierEta_sub_bezierElasticVal {k1 k2 : ℝ} (hne : k1 ≠ k2) (v : ℝ) :
    k2 * bezierEta k1 k2 v - bezierElasticVal k1 k2 v = (k2 - 1) * (1 - (1 - v) ^ 3) := by
  rw [bezierEta_def, bezierElasticVal_def, bezierCoeff_def]
  have hdiff : k1 - k2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hdiff]
  ring

/-- Derivative $\mathrm{d}\eta/\mathrm{d}v = 3(c(1 - 2v) + v^2)$ of `bezierEta`. -/
noncomputable def bezierEtaDerivV (k1 k2 v : ℝ) : ℝ :=
  3 * (bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2)

theorem bezierEtaDerivV_def (k1 k2 v : ℝ) :
    bezierEtaDerivV k1 k2 v = 3 * (bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) := by rfl

/-- Convex combination factorization $c(1 - 2v) + v^2 = c(1 - v)^2 + (1 - c)v^2$. -/
theorem bezierEtaDerivV_factor (k1 k2 v : ℝ) :
    bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2 =
      bezierCoeff k1 k2 * (1 - v) ^ 2 + (1 - bezierCoeff k1 k2) * v ^ 2 := by
  ring

/-- Completing the square $c(1 - 2v) + v^2 = (v - c)^2 + c(1 - c)$. -/
theorem bezierEtaDerivV_sq (k1 k2 v : ℝ) :
    bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2 =
      (v - bezierCoeff k1 k2) ^ 2 + bezierCoeff k1 k2 * (1 - bezierCoeff k1 k2) := by
  ring

theorem bezierEtaDerivV_pos {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (v : ℝ) :
    0 < bezierEtaDerivV k1 k2 v := by
  rw [bezierEtaDerivV_def, bezierEtaDerivV_sq]
  obtain ⟨hc0, hc1⟩ := bezierCoeff_mem_Ioo hk1 hk2
  have hmin : 0 < bezierCoeff k1 k2 * (1 - bezierCoeff k1 k2) := mul_pos hc0 (sub_pos.mpr hc1)
  have hsq : 0 ≤ (v - bezierCoeff k1 k2) ^ 2 := sq_nonneg _
  linarith

/-- Derivative $\mathrm{d}B_e/\mathrm{d}v = 3(k_1 c(1 - 2v) + v^2)$ of `bezierElasticVal`. -/
noncomputable def bezierElasticValDerivV (k1 k2 v : ℝ) : ℝ :=
  3 * (k1 * bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2)

theorem bezierElasticValDerivV_def (k1 k2 v : ℝ) :
    bezierElasticValDerivV k1 k2 v =
      3 * (k1 * bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) := by rfl

private theorem hasDerivAt_cubicBezierPoly (a v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * (3 * t - 3 * t ^ 2) + t ^ 3)
      (3 * (a * (1 - 2 * v) + v ^ 2)) v := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t) (3 * 1) v := (hasDerivAt_id v).const_mul 3
  have hsq : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * v ^ 1)) v :=
    (hasDerivAt_pow 2 v).const_mul 3
  have hcub : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * v ^ 2) v := by
    simpa using hasDerivAt_pow 3 v
  convert ((hlin.sub hsq).const_mul a).add hcub using 1
  ring

theorem hasDerivAt_bezierEta (k1 k2 v : ℝ) :
    HasDerivAt (bezierEta k1 k2) (bezierEtaDerivV k1 k2 v) v := by
  have heq : (fun t : ℝ ↦ bezierCoeff k1 k2 * (3 * t - 3 * t ^ 2) + t ^ 3) = bezierEta k1 k2 := by
    funext t
    rw [bezierEta_def]
  rw [← heq, bezierEtaDerivV_def]
  exact hasDerivAt_cubicBezierPoly (bezierCoeff k1 k2) v

theorem hasDerivAt_bezierElasticVal (k1 k2 v : ℝ) :
    HasDerivAt (bezierElasticVal k1 k2) (bezierElasticValDerivV k1 k2 v) v := by
  have heq :
      (fun t : ℝ ↦ k1 * bezierCoeff k1 k2 * (3 * t - 3 * t ^ 2) + t ^ 3) =
        bezierElasticVal k1 k2 := by
    funext t
    rw [bezierElasticVal_def]
  rw [← heq, bezierElasticValDerivV_def]
  exact hasDerivAt_cubicBezierPoly (k1 * bezierCoeff k1 k2) v

theorem continuous_bezierEta (k1 k2 : ℝ) : Continuous (bezierEta k1 k2) :=
  continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_bezierEta k1 k2 v).continuousAt

theorem continuous_bezierElasticVal (k1 k2 : ℝ) : Continuous (bezierElasticVal k1 k2) :=
  continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_bezierElasticVal k1 k2 v).continuousAt

theorem strictMono_bezierEta {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    StrictMono (bezierEta k1 k2) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_bezierEta k1 k2) (bezierEtaDerivV_pos hk1 hk2)

theorem strictMono_bezierElasticVal {k1 k2 : ℝ} (hk1pos : 0 < k1) (hk1 : k1 < 1) (hk2 : 1 < k2) :
    StrictMono (bezierElasticVal k1 k2) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_bezierElasticVal k1 k2) fun v ↦ ?_
  rw [bezierElasticValDerivV_def]
  obtain ⟨hc0, hc1⟩ := bezierCoeff_mem_Ioo hk1 hk2
  have hkc0 : 0 < k1 * bezierCoeff k1 k2 := mul_pos hk1pos hc0
  have hkc1 : k1 * bezierCoeff k1 k2 < 1 := by nlinarith
  have hid : k1 * bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2 =
      (v - k1 * bezierCoeff k1 k2) ^ 2 +
        k1 * bezierCoeff k1 k2 * (1 - k1 * bezierCoeff k1 k2) := by
    ring
  rw [hid]
  have hmin : 0 < k1 * bezierCoeff k1 k2 * (1 - k1 * bezierCoeff k1 k2) :=
    mul_pos hkc0 (sub_pos.mpr hkc1)
  have hsq : 0 ≤ (v - k1 * bezierCoeff k1 k2) ^ 2 := sq_nonneg _
  linarith

/-- For $k_1 < 1 < k_2$, every $\eta \in [0, 1]$ has a unique preimage $v \in [0, 1]$ under
`bezierEta`. -/
theorem existsUnique_bezierEta_eq {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Icc 0 1) : ∃! v, v ∈ Icc 0 1 ∧ bezierEta k1 k2 v = eta := by
  have hivt : Icc (bezierEta k1 k2 0) (bezierEta k1 k2 1) ⊆ bezierEta k1 k2 '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one (continuous_bezierEta k1 k2).continuousOn
  rw [bezierEta_zero, bezierEta_one] at hivt
  obtain ⟨v, hvIcc, hvEq⟩ := hivt heta
  refine ⟨v, ⟨hvIcc, hvEq⟩, fun w hw ↦ ?_⟩
  exact (strictMono_bezierEta hk1 hk2).injective (hw.2.trans hvEq.symm)

/-! ### 2. Parameter Inversion, Slopes, and Strict Convexity of $B_e(\eta)$ -/

/-- Inverse Bézier parameter $v(\eta) \in [0, 1]$ solving $\eta(v) = \eta$ for $\eta \in [0, 1]$
(bounded `sInf` on $[0, 1]$, defaulting to $0$ outside the domain). -/
noncomputable def bezierParam (k1 k2 eta : ℝ) : ℝ :=
  sInf {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ eta ≤ bezierEta k1 k2 v}

theorem bezierParam_def (k1 k2 eta : ℝ) :
    bezierParam k1 k2 eta =
      sInf {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ eta ≤ bezierEta k1 k2 v} := by rfl

private theorem bezierParam_eq_of_eq {k1 k2 eta v : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (hv : v ∈ Icc 0 1) (heq : bezierEta k1 k2 v = eta) :
    bezierParam k1 k2 eta = v := by
  have hset : {w : ℝ | w ∈ Icc (0 : ℝ) 1 ∧ eta ≤ bezierEta k1 k2 w} = Icc v 1 := by
    ext w
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨_, hw1⟩, hle⟩
      refine ⟨?_, hw1⟩
      rw [← heq] at hle
      exact (strictMono_bezierEta hk1 hk2).le_iff_le.mp hle
    · rintro ⟨hvw, hw1⟩
      refine ⟨⟨hv.1.trans hvw, hw1⟩, ?_⟩
      rw [← heq]
      exact (strictMono_bezierEta hk1 hk2).monotone hvw
  rw [bezierParam_def, hset, csInf_Icc hv.2]

theorem bezierParam_mem_Icc {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Icc 0 1) : bezierParam k1 k2 eta ∈ Icc 0 1 := by
  obtain ⟨v, hv, -⟩ := existsUnique_bezierEta_eq hk1 hk2 heta
  rw [bezierParam_eq_of_eq hk1 hk2 hv.1 hv.2]
  exact hv.1

theorem bezierEta_bezierParam {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Icc 0 1) : bezierEta k1 k2 (bezierParam k1 k2 eta) = eta := by
  obtain ⟨v, hv, -⟩ := existsUnique_bezierEta_eq hk1 hk2 heta
  rw [bezierParam_eq_of_eq hk1 hk2 hv.1 hv.2, hv.2]

theorem bezierParam_bezierEta {k1 k2 v : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (hv : v ∈ Icc 0 1) : bezierParam k1 k2 (bezierEta k1 k2 v) = v :=
  bezierParam_eq_of_eq hk1 hk2 hv rfl

theorem bezierParam_zero {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierParam k1 k2 0 = 0 := by
  simpa using bezierParam_bezierEta hk1 hk2 (left_mem_Icc.mpr zero_le_one)

theorem bezierParam_one {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierParam k1 k2 1 = 1 := by
  simpa using bezierParam_bezierEta hk1 hk2 (right_mem_Icc.mpr zero_le_one)

theorem bezierParam_pos_of_pos {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) : 0 < bezierParam k1 k2 eta := by
  have hmem := bezierParam_mem_Icc hk1 hk2 ⟨heta0.le, heta1⟩
  refine lt_of_le_of_ne hmem.1 (fun hzero ↦ ?_)
  have heq := bezierEta_bezierParam hk1 hk2 ⟨heta0.le, heta1⟩
  rw [← hzero, bezierEta_zero] at heq
  linarith

theorem bezierParam_lt_one_of_lt {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) : bezierParam k1 k2 eta < 1 := by
  have hmem := bezierParam_mem_Icc hk1 hk2 ⟨heta0, heta1.le⟩
  refine lt_of_le_of_ne hmem.2 (fun hone ↦ ?_)
  have heq := bezierEta_bezierParam hk1 hk2 ⟨heta0, heta1.le⟩
  rw [hone, bezierEta_one] at heq
  linarith

theorem strictMonoOn_bezierParam {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    StrictMonoOn (bezierParam k1 k2) (Icc 0 1) := by
  intro eta1 heta1 eta2 heta2 hlt
  by_contra hle
  push Not at hle
  have hm := (strictMono_bezierEta hk1 hk2).monotone hle
  rw [bezierEta_bezierParam hk1 hk2 heta1, bezierEta_bezierParam hk1 hk2 heta2] at hm
  linarith

private noncomputable def bezierOrderIso {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1 where
  toFun v := ⟨bezierEta k1 k2 v.1, by
    have hm := (strictMono_bezierEta hk1 hk2).monotone
    exact ⟨by simpa using hm v.2.1, by simpa using hm v.2.2⟩⟩
  invFun eta := ⟨bezierParam k1 k2 eta.1, bezierParam_mem_Icc hk1 hk2 eta.2⟩
  left_inv v := Subtype.ext (bezierParam_bezierEta hk1 hk2 v.2)
  right_inv eta := Subtype.ext (bezierEta_bezierParam hk1 hk2 eta.2)
  map_rel_iff' := by
    intro a b
    exact (strictMono_bezierEta hk1 hk2).le_iff_le

theorem continuousOn_bezierParam {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    ContinuousOn (bezierParam k1 k2) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (bezierOrderIso hk1 hk2).symm.continuous

/-- Elastic energy interpolation $B_e(\eta) = B_e(v(\eta))$. -/
noncomputable def bezierElastic (k1 k2 eta : ℝ) : ℝ :=
  bezierElasticVal k1 k2 (bezierParam k1 k2 eta)

theorem bezierElastic_def (k1 k2 eta : ℝ) :
    bezierElastic k1 k2 eta = bezierElasticVal k1 k2 (bezierParam k1 k2 eta) := by rfl

theorem bezierElastic_zero {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierElastic k1 k2 0 = 0 := by
  rw [bezierElastic_def, bezierParam_zero hk1 hk2, bezierElasticVal_zero]

theorem bezierElastic_one {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierElastic k1 k2 1 = 1 := by
  rw [bezierElastic_def, bezierParam_one hk1 hk2, bezierElasticVal_one]

theorem continuousOn_bezierElastic {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    ContinuousOn (bezierElastic k1 k2) (Icc 0 1) := by
  have heq : bezierElastic k1 k2 = bezierElasticVal k1 k2 ∘ bezierParam k1 k2 := by rfl
  rw [heq]
  exact (continuous_bezierElasticVal k1 k2).comp_continuousOn (continuousOn_bezierParam hk1 hk2)

/-- Parametric slope $\frac{\mathrm{d}B_e}{\mathrm{d}\eta}(v) =
\frac{k_1 c(1 - 2v) + v^2}{c(1 - 2v) + v^2}$. -/
noncomputable def bezierSlope (k1 k2 v : ℝ) : ℝ :=
  (k1 * bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) / (bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2)

theorem bezierSlope_def (k1 k2 v : ℝ) :
    bezierSlope k1 k2 v =
      (k1 * bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) /
        (bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) := by rfl

theorem bezierSlope_zero {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierSlope k1 k2 0 = k1 := by
  have hc : bezierCoeff k1 k2 ≠ 0 := (bezierCoeff_pos hk1 hk2).ne'
  rw [bezierSlope_def]
  field_simp [hc]
  ring

theorem bezierSlope_one {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    bezierSlope k1 k2 1 = k2 := by
  have h1c : 1 - bezierCoeff k1 k2 ≠ 0 := sub_ne_zero.mpr (bezierCoeff_lt_one hk1 hk2).ne'
  have hne : k1 ≠ k2 := by linarith
  rw [bezierSlope_def]
  have hden : bezierCoeff k1 k2 * (1 - 2 * (1 : ℝ)) + (1 : ℝ) ^ 2 =
      1 - bezierCoeff k1 k2 := by ring
  have hnum : k1 * bezierCoeff k1 k2 * (1 - 2 * (1 : ℝ)) + (1 : ℝ) ^ 2 =
      1 - k1 * bezierCoeff k1 k2 := by ring
  rw [hden, hnum, one_sub_mul_bezierCoeff hne]
  field_simp [h1c]

private theorem bezierSlope_den_pos {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (v : ℝ) :
    0 < bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2 := by
  have h := bezierEtaDerivV_pos hk1 hk2 v
  rw [bezierEtaDerivV_def] at h
  linarith

theorem bezierSlope_sub_k1 {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (v : ℝ) :
    bezierSlope k1 k2 v - k1 =
      (1 - k1) * v ^ 2 / (bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) := by
  have hden : bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2 ≠ 0 :=
    (bezierSlope_den_pos hk1 hk2 v).ne'
  rw [bezierSlope_def]
  field_simp [hden]
  ring

theorem k2_sub_bezierSlope {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (v : ℝ) :
    k2 - bezierSlope k1 k2 v =
      (k2 - 1) * (1 - v) ^ 2 / (bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2) := by
  have hden : bezierCoeff k1 k2 * (1 - 2 * v) + v ^ 2 ≠ 0 :=
    (bezierSlope_den_pos hk1 hk2 v).ne'
  have hdiff : k1 - k2 ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hk : (k2 - k1) * bezierCoeff k1 k2 = k2 - 1 := by
    rw [bezierCoeff_def]
    field_simp [hdiff]
    ring
  rw [bezierSlope_def]
  field_simp [hden]
  linear_combination (1 - 2 * v) * hk

theorem bezierSlope_gt_k1 {k1 k2 v : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (hv : 0 < v) :
    k1 < bezierSlope k1 k2 v := by
  rw [← sub_pos, bezierSlope_sub_k1 hk1 hk2 v]
  exact div_pos (mul_pos (sub_pos.mpr hk1) (sq_pos_of_pos hv)) (bezierSlope_den_pos hk1 hk2 v)

theorem bezierSlope_lt_k2 {k1 k2 v : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (hv : v < 1) :
    bezierSlope k1 k2 v < k2 := by
  rw [← sub_pos, k2_sub_bezierSlope hk1 hk2 v]
  have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv.ne'
  exact div_pos (mul_pos (sub_pos.mpr hk2) (sq_pos_of_ne_zero h1v))
    (bezierSlope_den_pos hk1 hk2 v)

theorem bezierSlope_mem_Ioo {k1 k2 v : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) (hv : v ∈ Ioo 0 1) :
    bezierSlope k1 k2 v ∈ Ioo k1 k2 :=
  ⟨bezierSlope_gt_k1 hk1 hk2 hv.1, bezierSlope_lt_k2 hk1 hk2 hv.2⟩

theorem strictMonoOn_bezierSlope {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    StrictMonoOn (bezierSlope k1 k2) (Icc 0 1) := by
  intro v1 hv1 v2 hv2 hlt
  have hd1 := bezierSlope_den_pos hk1 hk2 v1
  have hd2 := bezierSlope_den_pos hk1 hk2 v2
  have hc := bezierCoeff_pos hk1 hk2
  have hdiff_id : bezierSlope k1 k2 v2 - bezierSlope k1 k2 v1 =
      (1 - k1) * bezierCoeff k1 k2 * (v2 - v1) * (v1 * (1 - v2) + v2 * (1 - v1)) /
        ((bezierCoeff k1 k2 * (1 - 2 * v2) + v2 ^ 2) *
          (bezierCoeff k1 k2 * (1 - 2 * v1) + v1 ^ 2)) := by
    rw [bezierSlope_def, bezierSlope_def]
    have hd1' : bezierCoeff k1 k2 * (1 - 2 * v1) + v1 ^ 2 ≠ 0 := hd1.ne'
    have hd2' : bezierCoeff k1 k2 * (1 - 2 * v2) + v2 ^ 2 ≠ 0 := hd2.ne'
    field_simp [hd1', hd2']
    ring
  rw [← sub_pos, hdiff_id]
  have h1v1 : 0 < 1 - v1 := by linarith [hv2.2]
  have hv2pos : 0 < v2 := lt_of_le_of_lt hv1.1 hlt
  have hterm : 0 < v1 * (1 - v2) + v2 * (1 - v1) := by
    have ha : 0 ≤ v1 * (1 - v2) := mul_nonneg hv1.1 (sub_nonneg.mpr hv2.2)
    have hb : 0 < v2 * (1 - v1) := mul_pos hv2pos h1v1
    linarith
  have hnum : 0 < (1 - k1) * bezierCoeff k1 k2 * (v2 - v1) *
      (v1 * (1 - v2) + v2 * (1 - v1)) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hk1) hc) (sub_pos.mpr hlt)) hterm
  exact div_pos hnum (mul_pos hd2 hd1)

theorem hasDerivWithinAt_bezierParam {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Icc 0 1) :
    HasDerivWithinAt (bezierParam k1 k2)
      (bezierEtaDerivV k1 k2 (bezierParam k1 k2 eta))⁻¹ (Icc 0 1) eta := by
  have hderiv := hasDerivAt_bezierEta k1 k2 (bezierParam k1 k2 eta)
  have hpos := bezierEtaDerivV_pos hk1 hk2 (bezierParam k1 k2 eta)
  have hcont : ContinuousWithinAt (bezierParam k1 k2) (Icc 0 1) eta :=
    (continuousOn_bezierParam hk1 hk2).continuousWithinAt heta
  have hinv_mem : bezierEta k1 k2 ∘ bezierParam k1 k2 =ᶠ[𝓝[Icc (0 : ℝ) 1] eta] id :=
    eventually_mem_nhdsWithin.mono fun x hx ↦ bezierEta_bezierParam hk1 hk2 hx
  have htend : Tendsto (bezierParam k1 k2) (𝓝[Icc (0 : ℝ) 1] eta)
      (𝓝[univ] (bezierParam k1 k2 eta)) := by
    rw [nhdsWithin_univ]
    exact hcont
  have hres := HasFDerivWithinAt.of_comp_of_leftInverse htend
    hderiv.hasFDerivAt.hasFDerivWithinAt (hasFDerivWithinAt_id eta (Icc (0 : ℝ) 1)) hinv_mem
    (f'symm := .toSpanSingleton ℝ (bezierEtaDerivV k1 k2 (bezierParam k1 k2 eta))⁻¹)
    (fun _ ↦ by simp [hpos.ne']) heta
  simpa using hres.hasDerivWithinAt

theorem hasDerivWithinAt_bezierElastic {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Icc 0 1) :
    HasDerivWithinAt (bezierElastic k1 k2)
      (bezierSlope k1 k2 (bezierParam k1 k2 eta)) (Icc 0 1) eta := by
  have hg := hasDerivWithinAt_bezierParam hk1 hk2 heta
  have hf := hasDerivAt_bezierElasticVal k1 k2 (bezierParam k1 k2 eta)
  have hcomp : HasDerivWithinAt (bezierElasticVal k1 k2 ∘ bezierParam k1 k2)
      (bezierElasticValDerivV k1 k2 (bezierParam k1 k2 eta) *
        (bezierEtaDerivV k1 k2 (bezierParam k1 k2 eta))⁻¹) (Icc 0 1) eta :=
    hf.comp_hasDerivWithinAt eta hg
  have heq : bezierElastic k1 k2 = bezierElasticVal k1 k2 ∘ bezierParam k1 k2 := by rfl
  rw [heq]
  convert hcomp using 1
  rw [bezierSlope_def, bezierElasticValDerivV_def, bezierEtaDerivV_def]
  have hden : bezierCoeff k1 k2 * (1 - 2 * bezierParam k1 k2 eta) +
      (bezierParam k1 k2 eta) ^ 2 ≠ 0 :=
    (bezierSlope_den_pos hk1 hk2 _).ne'
  field_simp [hden]

/-- At $\eta = 0$, the right-hand derivative of $B_e$ equals $k_1$. -/
theorem hasDerivWithinAt_bezierElastic_zero {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    HasDerivWithinAt (bezierElastic k1 k2) k1 (Icc 0 1) 0 := by
  have h := hasDerivWithinAt_bezierElastic hk1 hk2 (left_mem_Icc.mpr zero_le_one)
  rwa [bezierParam_zero hk1 hk2, bezierSlope_zero hk1 hk2] at h

/-- At $\eta = 1$, the left-hand derivative of $B_e$ equals $k_2$. -/
theorem hasDerivWithinAt_bezierElastic_one {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    HasDerivWithinAt (bezierElastic k1 k2) k2 (Icc 0 1) 1 := by
  have h := hasDerivWithinAt_bezierElastic hk1 hk2 (right_mem_Icc.mpr zero_le_one)
  rwa [bezierParam_one hk1 hk2, bezierSlope_one hk1 hk2] at h

/-- On the open interval $(0, 1)$, $B_e$ is differentiable with derivative
`bezierSlope k1 k2 (bezierParam k1 k2 eta)`. -/
theorem hasDerivAt_bezierElastic {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ioo 0 1) :
    HasDerivAt (bezierElastic k1 k2) (bezierSlope k1 k2 (bezierParam k1 k2 eta)) eta :=
  (hasDerivWithinAt_bezierElastic hk1 hk2 (Ioo_subset_Icc_self heta)).hasDerivAt
    (Icc_mem_nhds heta.1 heta.2)

theorem deriv_bezierElastic_mem_Ioo {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ioo 0 1) : deriv (bezierElastic k1 k2) eta ∈ Ioo k1 k2 := by
  rw [(hasDerivAt_bezierElastic hk1 hk2 heta).deriv]
  refine bezierSlope_mem_Ioo hk1 hk2 ⟨?_, ?_⟩
  · exact bezierParam_pos_of_pos hk1 hk2 heta.1 heta.2.le
  · exact bezierParam_lt_one_of_lt hk1 hk2 heta.1.le heta.2

/-- Strict convexity of $B_e(\eta)$ on $[0, 1]$ whenever $k_1 < 1 < k_2$. -/
theorem strictConvexOn_bezierElastic {k1 k2 : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2) :
    StrictConvexOn ℝ (Icc 0 1) (bezierElastic k1 k2) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
    (continuousOn_bezierElastic hk1 hk2) ?_
  rw [interior_Icc]
  intro eta1 heta1 eta2 heta2 hlt
  rw [(hasDerivAt_bezierElastic hk1 hk2 heta1).deriv,
    (hasDerivAt_bezierElastic hk1 hk2 heta2).deriv]
  exact strictMonoOn_bezierSlope hk1 hk2
    (bezierParam_mem_Icc hk1 hk2 (Ioo_subset_Icc_self heta1))
    (bezierParam_mem_Icc hk1 hk2 (Ioo_subset_Icc_self heta2))
    (strictMonoOn_bezierParam hk1 hk2 (Ioo_subset_Icc_self heta1)
      (Ioo_subset_Icc_self heta2) hlt)

/-- Strict monotonicity of $B_e(\eta)$ on $[0, 1]$ for $0 \le k_1 < 1 < k_2$. -/
theorem strictMonoOn_bezierElastic {k1 k2 : ℝ} (hk1pos : 0 ≤ k1) (hk1 : k1 < 1) (hk2 : 1 < k2) :
    StrictMonoOn (bezierElastic k1 k2) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_bezierElastic hk1 hk2) ?_
  rw [interior_Icc]
  intro eta heta
  have hmem := deriv_bezierElastic_mem_Ioo hk1 hk2 heta
  linarith [hmem.1]

/-- Strict tangent lower bound $k_1 \eta < B_e(\eta)$ for $\eta \in (0, 1]$. -/
theorem mul_lt_bezierElastic {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ioc 0 1) : k1 * eta < bezierElastic k1 k2 eta := by
  have hetaIcc : eta ∈ Icc 0 1 := ⟨heta.1.le, heta.2⟩
  have hsub := bezierElasticVal_sub_mul_bezierEta k1 k2 (bezierParam k1 k2 eta)
  rw [bezierEta_bezierParam hk1 hk2 hetaIcc, ← bezierElastic_def] at hsub
  have hvpos : 0 < bezierParam k1 k2 eta := bezierParam_pos_of_pos hk1 hk2 heta.1 heta.2
  have hpos : 0 < (1 - k1) * bezierParam k1 k2 eta ^ 3 :=
    mul_pos (sub_pos.mpr hk1) (pow_pos hvpos 3)
  linarith

/-- Strict tangent upper bound $B_e(\eta) < k_2 \eta$ for $\eta \in (0, 1]$. -/
theorem bezierElastic_lt_mul {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ioc 0 1) : bezierElastic k1 k2 eta < k2 * eta := by
  have hetaIcc : eta ∈ Icc 0 1 := ⟨heta.1.le, heta.2⟩
  have hsub := mul_bezierEta_sub_bezierElasticVal (by linarith : k1 ≠ k2) (bezierParam k1 k2 eta)
  rw [bezierEta_bezierParam hk1 hk2 hetaIcc, ← bezierElastic_def] at hsub
  have hvpos : 0 < bezierParam k1 k2 eta := bezierParam_pos_of_pos hk1 hk2 heta.1 heta.2
  have hvle : bezierParam k1 k2 eta ≤ 1 := (bezierParam_mem_Icc hk1 hk2 hetaIcc).2
  have h1vlt : (1 - bezierParam k1 k2 eta) ^ 3 < 1 := by
    have hnonneg : 0 ≤ 1 - bezierParam k1 k2 eta := sub_nonneg.mpr hvle
    have hlt1 : 1 - bezierParam k1 k2 eta < 1 := by linarith
    exact pow_lt_one₀ hnonneg hlt1 (by norm_num)
  have hpos : 0 < (k2 - 1) * (1 - (1 - bezierParam k1 k2 eta) ^ 3) :=
    mul_pos (sub_pos.mpr hk2) (sub_pos.mpr h1vlt)
  linarith

theorem bezierElastic_pos {k1 k2 eta : ℝ} (hk1pos : 0 ≤ k1) (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ioc 0 1) : 0 < bezierElastic k1 k2 eta := by
  have h1 : k1 * eta < bezierElastic k1 k2 eta := mul_lt_bezierElastic hk1 hk2 heta
  have h2 : 0 ≤ k1 * eta := mul_nonneg hk1pos heta.1.le
  linarith

theorem bezierElastic_lt_one {k1 k2 eta : ℝ} (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ico 0 1) : bezierElastic k1 k2 eta < 1 := by
  have hetaIcc : eta ∈ Icc 0 1 := ⟨heta.1, heta.2.le⟩
  have hv := bezierParam_mem_Icc hk1 hk2 hetaIcc
  have hvlt : bezierParam k1 k2 eta < 1 := bezierParam_lt_one_of_lt hk1 hk2 heta.1 heta.2
  have hc0 : 0 < bezierCoeff k1 k2 := bezierCoeff_pos hk1 hk2
  have hc1 : bezierCoeff k1 k2 < 1 := bezierCoeff_lt_one hk1 hk2
  have hkc : k1 * bezierCoeff k1 k2 < 1 := by nlinarith
  have hpoly : 0 ≤ 3 * bezierParam k1 k2 eta - 3 * bezierParam k1 k2 eta ^ 2 := by
    nlinarith [hv.1, hv.2]
  have hbound : bezierElastic k1 k2 eta ≤
      3 * bezierParam k1 k2 eta - 3 * bezierParam k1 k2 eta ^ 2 + bezierParam k1 k2 eta ^ 3 := by
    rw [bezierElastic_def, bezierElasticVal_def]
    nlinarith
  have hcub : 3 * bezierParam k1 k2 eta - 3 * bezierParam k1 k2 eta ^ 2 +
      bezierParam k1 k2 eta ^ 3 = 1 - (1 - bezierParam k1 k2 eta) ^ 3 := by ring
  have hpos : 0 < (1 - bezierParam k1 k2 eta) ^ 3 := pow_pos (sub_pos.mpr hvlt) 3
  linarith

theorem bezierElastic_mem_Ioo {k1 k2 eta : ℝ} (hk1pos : 0 ≤ k1) (hk1 : k1 < 1) (hk2 : 1 < k2)
    (heta : eta ∈ Ioo 0 1) : bezierElastic k1 k2 eta ∈ Ioo 0 1 :=
  ⟨bezierElastic_pos hk1pos hk1 hk2 (Ioo_subset_Ioc_self heta),
    bezierElastic_lt_one hk1 hk2 (Ioo_subset_Ico_self heta)⟩

/-! ### 3. Shifted Bézier Interpolations $B_p, B_a$, Discrepancy Notes, and Repaired Criteria -/

/-- Shifted Bézier curve $(b + \delta) / (1 + \delta)$. -/
noncomputable def shiftedBezier (b delta : ℝ) : ℝ := (b + delta) / (1 + delta)

theorem shiftedBezier_def (b delta : ℝ) : shiftedBezier b delta = (b + delta) / (1 + delta) :=
  by rfl

theorem shiftedBezier_one {delta : ℝ} (hdelta : 1 + delta ≠ 0) : shiftedBezier 1 delta = 1 := by
  rw [shiftedBezier_def, div_self hdelta]

theorem shiftedBezier_zero (delta : ℝ) : shiftedBezier 0 delta = delta / (1 + delta) := by
  rw [shiftedBezier_def, zero_add]

theorem shiftedBezier_sub_self (b delta : ℝ) (hdelta : 1 + delta ≠ 0) :
    shiftedBezier b delta - b = delta * (1 - b) / (1 + delta) := by
  rw [shiftedBezier_def]
  field_simp [hdelta]
  ring

theorem shiftedBezier_gt_self {b delta : ℝ} (hb : b < 1) (hdelta : 0 < delta) :
    b < shiftedBezier b delta := by
  have h1d : 0 < 1 + delta := by linarith
  rw [← sub_pos, shiftedBezier_sub_self b delta h1d.ne']
  exact div_pos (mul_pos hdelta (sub_pos.mpr hb)) h1d

theorem shiftedBezier_lt_one {b delta : ℝ} (hb : b < 1) (hdelta : 0 ≤ delta) :
    shiftedBezier b delta < 1 := by
  have h1d : 0 < 1 + delta := by linarith
  rw [shiftedBezier_def, div_lt_one h1d]
  linarith

theorem shiftedBezier_pos {b delta : ℝ} (hb : 0 ≤ b) (hdelta : 0 < delta) :
    0 < shiftedBezier b delta := by
  have h1d : 0 < 1 + delta := by linarith
  rw [shiftedBezier_def]
  exact div_pos (by linarith) h1d

theorem shiftedBezier_lt_shiftedBezier {b delta1 delta2 : ℝ} (hb : b < 1) (hd1 : -1 < delta1)
    (hd : delta1 < delta2) : shiftedBezier b delta1 < shiftedBezier b delta2 := by
  have h1d1 : 0 < 1 + delta1 := by linarith
  have h1d2 : 0 < 1 + delta2 := by linarith
  rw [← sub_pos, shiftedBezier_def, shiftedBezier_def]
  have hid : (b + delta2) / (1 + delta2) - (b + delta1) / (1 + delta1) =
      (delta2 - delta1) * (1 - b) / ((1 + delta2) * (1 + delta1)) := by
    field_simp [h1d1.ne', h1d2.ne']
    ring
  rw [hid]
  exact div_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hb)) (mul_pos h1d2 h1d1)

theorem shiftedBezier_div_strictAntiOn {delta : ℝ} (hdelta : 0 < delta) :
    StrictAntiOn (fun b ↦ shiftedBezier b delta / b) (Ioi 0) := by
  intro b1 hb1 b2 hb2 hlt
  have h1d : 0 < 1 + delta := by linarith
  have hdiff : shiftedBezier b1 delta / b1 - shiftedBezier b2 delta / b2 =
      delta * (b2 - b1) / ((1 + delta) * b1 * b2) := by
    rw [shiftedBezier_def, shiftedBezier_def]
    field_simp [h1d.ne', hb1.ne', hb2.ne']
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos hdelta (sub_pos.mpr hlt)) (mul_pos (mul_pos h1d hb1) hb2)

/-- Plastic potential interpolation $B_p(\eta) = (B_e(\eta) + \delta_p) / (1 + \delta_p)$. -/
noncomputable def bezierPlastic (p : SolidVoidInterpolation) (eta : ℝ) : ℝ :=
  shiftedBezier (bezierElastic p.k1 p.k2 eta) p.deltaP

theorem bezierPlastic_def (p : SolidVoidInterpolation) (eta : ℝ) :
    bezierPlastic p eta = shiftedBezier (bezierElastic p.k1 p.k2 eta) p.deltaP := by rfl

/-- Damage toughness interpolation $B_a(\eta) = (B_e(\eta) + \delta_a) / (1 + \delta_a)$. -/
noncomputable def bezierDamage (p : SolidVoidInterpolation) (eta : ℝ) : ℝ :=
  shiftedBezier (bezierElastic p.k1 p.k2 eta) p.deltaA

theorem bezierDamage_def (p : SolidVoidInterpolation) (eta : ℝ) :
    bezierDamage p eta = shiftedBezier (bezierElastic p.k1 p.k2 eta) p.deltaA := by rfl

theorem bezierPlastic_zero {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierPlastic p 0 = p.deltaP / (1 + p.deltaP) := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rw [bezierPlastic_def, bezierElastic_zero hp.2.1 hp.2.2.1, shiftedBezier_zero]

theorem bezierDamage_zero {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierDamage p 0 = p.deltaA / (1 + p.deltaA) := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rw [bezierDamage_def, bezierElastic_zero hp.2.1 hp.2.2.1, shiftedBezier_zero]

theorem bezierPlastic_one {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierPlastic p 1 = 1 := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rw [bezierPlastic_def, bezierElastic_one hp.2.1 hp.2.2.1,
    shiftedBezier_one (by linarith [hp.2.2.2.2.2.2.2.1])]

theorem bezierDamage_one {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierDamage p 1 = 1 := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rw [bezierDamage_def, bezierElastic_one hp.2.1 hp.2.2.1,
    shiftedBezier_one (by linarith [hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1])]

theorem bezierPlastic_div_bezierElastic_one {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierPlastic p 1 / bezierElastic p.k1 p.k2 1 = 1 := by
  have hp1 := bezierPlastic_one hp
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rw [hp1, bezierElastic_one hp.2.1 hp.2.2.1, div_one]

theorem bezierDamage_div_bezierElastic_one {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierDamage p 1 / bezierElastic p.k1 p.k2 1 = 1 := by
  have hd1 := bezierDamage_one hp
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rw [hd1, bezierElastic_one hp.2.1 hp.2.2.1, div_one]

theorem bezierPlastic_div_strictAntiOn {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    StrictAntiOn (fun eta ↦ bezierPlastic p eta / bezierElastic p.k1 p.k2 eta) (Ioc 0 1) := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨hk1pos, hk1, hk2, _, _, _, _, hdp, _⟩
  intro eta1 heta1 eta2 heta2 hlt
  have hb1 : 0 < bezierElastic p.k1 p.k2 eta1 := bezierElastic_pos hk1pos.le hk1 hk2 heta1
  have hb2 : 0 < bezierElastic p.k1 p.k2 eta2 := bezierElastic_pos hk1pos.le hk1 hk2 heta2
  have hbe : bezierElastic p.k1 p.k2 eta1 < bezierElastic p.k1 p.k2 eta2 :=
    strictMonoOn_bezierElastic hk1pos.le hk1 hk2 ⟨heta1.1.le, heta1.2⟩ ⟨heta2.1.le, heta2.2⟩ hlt
  simpa [bezierPlastic_def] using shiftedBezier_div_strictAntiOn hdp hb1 hb2 hbe

theorem bezierDamage_div_strictAntiOn {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    StrictAntiOn (fun eta ↦ bezierDamage p eta / bezierElastic p.k1 p.k2 eta) (Ioc 0 1) := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨hk1pos, hk1, hk2, _, _, _, _, hdp, hdpda, _⟩
  intro eta1 heta1 eta2 heta2 hlt
  have hb1 : 0 < bezierElastic p.k1 p.k2 eta1 := bezierElastic_pos hk1pos.le hk1 hk2 heta1
  have hb2 : 0 < bezierElastic p.k1 p.k2 eta2 := bezierElastic_pos hk1pos.le hk1 hk2 heta2
  have hbe : bezierElastic p.k1 p.k2 eta1 < bezierElastic p.k1 p.k2 eta2 :=
    strictMonoOn_bezierElastic hk1pos.le hk1 hk2 ⟨heta1.1.le, heta1.2⟩ ⟨heta2.1.le, heta2.2⟩ hlt
  simpa [bezierDamage_def] using shiftedBezier_div_strictAntiOn (hdp.trans hdpda) hb1 hb2 hbe

/-- Exact discrepancy: for any admissible `SolidVoidInterpolation` with
$\delta_p = k_1 \eta_{\min}$, strict convexity gives $\delta_p < B_e(\eta_{\min})$, contradicting
the source inequality $B_e(\eta_{\min}) < \delta_p$. -/
theorem deltaP_lt_bezierElastic_of_eq_k1_mul {p : SolidVoidInterpolation} (hp : p.IsAdmissible)
    (hdp : p.deltaP = p.k1 * p.etaMin) :
    p.deltaP < bezierElastic p.k1 p.k2 p.etaMin := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨_, hk1, hk2, heta0, heta1, heta2, heta2lt, _⟩
  have hetaMem : p.etaMin ∈ Ioc 0 1 := ⟨heta0, by linarith⟩
  rw [hdp]
  exact mul_lt_bezierElastic hk1 hk2 hetaMem

theorem not_bezierElastic_lt_deltaP_of_eq_k1_mul {p : SolidVoidInterpolation}
    (hp : p.IsAdmissible) (hdp : p.deltaP = p.k1 * p.etaMin) :
    ¬ bezierElastic p.k1 p.k2 p.etaMin < p.deltaP :=
  not_lt.mpr (deltaP_lt_bezierElastic_of_eq_k1_mul hp hdp).le

/-- Counterexample on `fig4Interpolation` ($k_1 = 0.2, k_2 = 5.0, \eta_{\min} = 0.01,
\delta_p = 0.002$) showing $B_e(\eta_{\min}) < \delta_p$ fails. -/
theorem not_bezierElastic_lt_deltaP_fig4 :
    ¬ bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin <
      fig4Interpolation.deltaP :=
  not_bezierElastic_lt_deltaP_of_eq_k1_mul fig4Interpolation_isAdmissible (by simp; norm_num)

/-- Counterexample on `earlySolidVoidInterpolation` ($k_1 = 0.5, k_2 = 2.0, \eta_{\min} = 0.01,
\delta_p = 0.005$) showing $B_e(\eta_{\min}) < \delta_p$ fails. -/
theorem not_bezierElastic_lt_deltaP_early :
    ¬ bezierElastic earlySolidVoidInterpolation.k1 earlySolidVoidInterpolation.k2
      earlySolidVoidInterpolation.etaMin < earlySolidVoidInterpolation.deltaP :=
  not_bezierElastic_lt_deltaP_of_eq_k1_mul earlySolidVoidInterpolation_isAdmissible
    (by simp; norm_num)

/-- Counterexample on `lateSolidVoidInterpolation` ($k_1 = 0.125, k_2 = 8.0, \eta_{\min} = 0.01,
\delta_p = 0.00125$) showing $B_e(\eta_{\min}) < \delta_p$ fails. -/
theorem not_bezierElastic_lt_deltaP_late :
    ¬ bezierElastic lateSolidVoidInterpolation.k1 lateSolidVoidInterpolation.k2
      lateSolidVoidInterpolation.etaMin < lateSolidVoidInterpolation.deltaP :=
  not_bezierElastic_lt_deltaP_of_eq_k1_mul lateSolidVoidInterpolation_isAdmissible
    (by simp; norm_num)

private theorem bezierElastic_etaMin_mem_Ioo {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierElastic p.k1 p.k2 p.etaMin ∈ Ioo 0 1 := by
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨hk1pos, hk1, hk2, heta0, heta1, heta2, heta2lt, _⟩
  exact bezierElastic_mem_Ioo hk1pos.le hk1 hk2 ⟨heta0, by linarith⟩

/-- Repaired strong-voids criterion: $1 < B_p(\eta_{\min}) /
B_e(\eta_{\min})$ holds for all admissible parameters without assuming
$B_e(\eta_{\min}) < \delta_p$. -/
theorem sec4_strongVoids_repaired {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    1 < bezierPlastic p p.etaMin / bezierElastic p.k1 p.k2 p.etaMin := by
  have hbe := bezierElastic_etaMin_mem_Ioo hp
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, hdp, _⟩
  rw [bezierPlastic_def, lt_div_iff₀ hbe.1, one_mul]
  exact shiftedBezier_gt_self hbe.2 hdp

/-- Repaired boundary-condition preservation:
$B_a(\eta_{\min}) < B_a(1) = 1$ holds for all admissible parameters. -/
theorem sec4_bcPreservation_repaired {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    bezierDamage p p.etaMin < bezierDamage p 1 := by
  have hbe := bezierElastic_etaMin_mem_Ioo hp
  rw [bezierDamage_one hp]
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, hdp, hdpda, _⟩
  rw [bezierDamage_def]
  exact shiftedBezier_lt_one hbe.2 (hdp.trans hdpda).le

/-- Repaired tough-voids criterion:
$1 < B_p(\eta_{\min}) / B_e(\eta_{\min}) < B_a(\eta_{\min}) / B_e(\eta_{\min})$ holds for all
admissible parameters without assuming $B_e(\eta_{\min}) < \delta_p$. -/
theorem sec4_toughVoids_repaired {p : SolidVoidInterpolation} (hp : p.IsAdmissible) :
    1 < bezierPlastic p p.etaMin / bezierElastic p.k1 p.k2 p.etaMin ∧
      bezierPlastic p p.etaMin / bezierElastic p.k1 p.k2 p.etaMin <
        bezierDamage p p.etaMin / bezierElastic p.k1 p.k2 p.etaMin := by
  refine ⟨sec4_strongVoids_repaired hp, ?_⟩
  have hbe := bezierElastic_etaMin_mem_Ioo hp
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, hdp, hdpda, _⟩
  rw [bezierPlastic_def, bezierDamage_def]
  exact div_lt_div_of_pos_right
    (shiftedBezier_lt_shiftedBezier hbe.2 (by linarith) hdpda) hbe.1

/-- Repaired intermediate-density criterion: by monotonicity of
$B_p / B_e$ and $B_a / B_e$, bounds at $\eta_1$ propagate to all $\eta \in [\eta_1, \eta_2]$. -/
theorem sec4_intermediate_repaired {p : SolidVoidInterpolation} (hp : p.IsAdmissible)
    (hp_tauP : bezierPlastic p p.eta1 / bezierElastic p.k1 p.k2 p.eta1 < p.tauP)
    (hp_tauA : bezierDamage p p.eta1 / bezierElastic p.k1 p.k2 p.eta1 < p.tauA) :
    ∀ eta ∈ Icc p.eta1 p.eta2,
      bezierPlastic p eta / bezierElastic p.k1 p.k2 eta < p.tauP ∧
        bezierDamage p eta / bezierElastic p.k1 p.k2 eta < p.tauA := by
  have hp_orig := hp
  rw [SolidVoidInterpolation.isAdmissible_iff] at hp
  rcases hp with ⟨_, _, _, hetaMin, heta1, heta12, heta2, _⟩
  intro eta heta
  have heta1_mem : p.eta1 ∈ Ioc 0 1 := ⟨hetaMin.trans heta1, (heta12.trans heta2).le⟩
  have heta_mem : eta ∈ Ioc 0 1 :=
    ⟨(hetaMin.trans heta1).trans_le heta.1, heta.2.trans heta2.le⟩
  rcases eq_or_lt_of_le heta.1 with rfl | hlt
  · exact ⟨hp_tauP, hp_tauA⟩
  · exact ⟨(bezierPlastic_div_strictAntiOn hp_orig heta1_mem heta_mem hlt).trans hp_tauP,
      (bezierDamage_div_strictAntiOn hp_orig heta1_mem heta_mem hlt).trans hp_tauA⟩

/-- Explicit numerical bounds for `fig4Interpolation` at $\eta_{\min} = 0.01$:
$0.002 < B_e(0.01) < 0.00203$. -/
theorem fig4_bezierElastic_etaMin_bounds :
    (1 / 500 : ℝ) <
        bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin ∧
      bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin <
        203 / 100000 := by
  have hlo : (1 / 500 : ℝ) <
      bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin := by
    have h := deltaP_lt_bezierElastic_of_eq_k1_mul fig4Interpolation_isAdmissible
      (by simp; norm_num)
    simpa using h
  refine ⟨hlo, ?_⟩
  have hk1pos : (0 : ℝ) < 1 / 5 := by norm_num
  have hk1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hk2 : (1 : ℝ) < 5 := by norm_num
  let vHi : ℝ := 81 / 20000
  have hetaHi : (1 / 100 : ℝ) < bezierEta (1 / 5) 5 vHi := by
    rw [bezierEta_def, bezierCoeff_def]
    dsimp [vHi]
    norm_num
  have hvlt : bezierParam (1 / 5) 5 (1 / 100) < vHi := by
    have heq := bezierEta_bezierParam hk1 hk2 (by norm_num : (1 / 100 : ℝ) ∈ Icc 0 1)
    by_contra hle
    push Not at hle
    have hm := (strictMono_bezierEta hk1 hk2).monotone hle
    linarith
  have hbeHi : bezierElasticVal (1 / 5) 5 vHi < 203 / 100000 := by
    rw [bezierElasticVal_def, bezierCoeff_def]
    dsimp [vHi]
    norm_num
  have hbe_lt : bezierElastic (1 / 5) 5 (1 / 100) < bezierElasticVal (1 / 5) 5 vHi := by
    rw [bezierElastic_def]
    exact strictMono_bezierElasticVal hk1pos hk1 hk2 hvlt
  simpa using hbe_lt.trans hbeHi

/-- Explicit relative yield-strength bound on `fig4Interpolation`:
$1.98 < B_p(0.01) / B_e(0.01)$. -/
theorem fig4_plasticRatio_etaMin_gt :
    (198 / 100 : ℝ) <
      bezierPlastic fig4Interpolation fig4Interpolation.etaMin /
        bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin := by
  obtain ⟨hlo, hhi⟩ := fig4_bezierElastic_etaMin_bounds
  have hbe_pos : 0 < bezierElastic fig4Interpolation.k1 fig4Interpolation.k2
      fig4Interpolation.etaMin := by
    linarith
  have hdp : 0 < fig4Interpolation.deltaP := by
    simp only [fig4Interpolation_deltaP]
    norm_num
  have h1 : shiftedBezier (203 / 100000) fig4Interpolation.deltaP / (203 / 100000) <
      bezierPlastic fig4Interpolation fig4Interpolation.etaMin /
        bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin := by
    rw [bezierPlastic_def]
    exact shiftedBezier_div_strictAntiOn hdp hbe_pos (by norm_num) hhi
  have h2 : (198 / 100 : ℝ) <
      shiftedBezier (203 / 100000) fig4Interpolation.deltaP / (203 / 100000) := by
    rw [shiftedBezier_def, fig4Interpolation_deltaP]
    norm_num
  exact h2.trans h1

/-- Explicit relative toughness bounds on `fig4Interpolation`:
$9.6 < B_a(0.01) / B_e(0.01) < 10$. -/
theorem fig4_damageRatio_etaMin_bounds :
    (96 / 10 : ℝ) <
        bezierDamage fig4Interpolation fig4Interpolation.etaMin /
          bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin ∧
      bezierDamage fig4Interpolation fig4Interpolation.etaMin /
          bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin <
        10 := by
  obtain ⟨hlo, hhi⟩ := fig4_bezierElastic_etaMin_bounds
  have hbe_pos : 0 < bezierElastic fig4Interpolation.k1 fig4Interpolation.k2
      fig4Interpolation.etaMin := by
    linarith
  have hda : 0 < fig4Interpolation.deltaA := by
    simp only [fig4Interpolation_deltaA]
    norm_num
  refine ⟨?_, ?_⟩
  · have h1 : shiftedBezier (203 / 100000) fig4Interpolation.deltaA / (203 / 100000) <
        bezierDamage fig4Interpolation fig4Interpolation.etaMin /
          bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin := by
      rw [bezierDamage_def]
      exact shiftedBezier_div_strictAntiOn hda hbe_pos (by norm_num) hhi
    have h2 : (96 / 10 : ℝ) <
        shiftedBezier (203 / 100000) fig4Interpolation.deltaA / (203 / 100000) := by
      rw [shiftedBezier_def, fig4Interpolation_deltaA]
      norm_num
    exact h2.trans h1
  · have h1 : bezierDamage fig4Interpolation fig4Interpolation.etaMin /
        bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.etaMin <
        shiftedBezier (1 / 500) fig4Interpolation.deltaA / (1 / 500) := by
      rw [bezierDamage_def]
      exact shiftedBezier_div_strictAntiOn hda (by norm_num) hbe_pos hlo
    have h2 : shiftedBezier (1 / 500) fig4Interpolation.deltaA / (1 / 500) < 10 := by
      rw [shiftedBezier_def, fig4Interpolation_deltaA]
      norm_num
    exact h1.trans h2

/-- Explicit intermediate-density bounds on `fig4Interpolation`: for all $\eta \in [0.2, 0.8]$,
$B_p(\eta)/B_e(\eta) < \tau_p = 2$ and $B_a(\eta)/B_e(\eta) < \tau_a = 10$. -/
theorem fig4_intermediate_bounds :
    ∀ eta ∈ Icc fig4Interpolation.eta1 fig4Interpolation.eta2,
      bezierPlastic fig4Interpolation eta /
          bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 eta < fig4Interpolation.tauP ∧
        bezierDamage fig4Interpolation eta /
          bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 eta < fig4Interpolation.tauA := by
  have hbe_eta1 : (1 / 25 : ℝ) <
      bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.eta1 := by
    have hk1 : fig4Interpolation.k1 < 1 := by simp only [fig4Interpolation_k1]; norm_num
    have hk2 : 1 < fig4Interpolation.k2 := by simp only [fig4Interpolation_k2]; norm_num
    have heta1 : fig4Interpolation.eta1 ∈ Ioc 0 1 := by
      simp only [fig4Interpolation_eta1, mem_Ioc]; constructor <;> norm_num
    have hm := mul_lt_bezierElastic hk1 hk2 heta1
    rw [fig4Interpolation_k1, fig4Interpolation_eta1] at hm ⊢
    linarith
  have hbe_eta1_pos : 0 <
      bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.eta1 := by
    linarith
  have hdp : 0 < fig4Interpolation.deltaP := by
    simp only [fig4Interpolation_deltaP]
    norm_num
  have hda : 0 < fig4Interpolation.deltaA := by
    simp only [fig4Interpolation_deltaA]
    norm_num
  have hp_tauP : bezierPlastic fig4Interpolation fig4Interpolation.eta1 /
      bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.eta1 <
      fig4Interpolation.tauP := by
    have h1 : bezierPlastic fig4Interpolation fig4Interpolation.eta1 /
        bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.eta1 <
        shiftedBezier (1 / 25) fig4Interpolation.deltaP / (1 / 25) := by
      rw [bezierPlastic_def]
      exact shiftedBezier_div_strictAntiOn hdp (by norm_num) hbe_eta1_pos hbe_eta1
    have h2 : shiftedBezier (1 / 25) fig4Interpolation.deltaP / (1 / 25) <
        fig4Interpolation.tauP := by
      rw [shiftedBezier_def, fig4Interpolation_deltaP, fig4Interpolation_tauP]
      norm_num
    exact h1.trans h2
  have hp_tauA : bezierDamage fig4Interpolation fig4Interpolation.eta1 /
      bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.eta1 <
      fig4Interpolation.tauA := by
    have h1 : bezierDamage fig4Interpolation fig4Interpolation.eta1 /
        bezierElastic fig4Interpolation.k1 fig4Interpolation.k2 fig4Interpolation.eta1 <
        shiftedBezier (1 / 25) fig4Interpolation.deltaA / (1 / 25) := by
      rw [bezierDamage_def]
      exact shiftedBezier_div_strictAntiOn hda (by norm_num) hbe_eta1_pos hbe_eta1
    have h2 : shiftedBezier (1 / 25) fig4Interpolation.deltaA / (1 / 25) <
        fig4Interpolation.tauA := by
      rw [shiftedBezier_def, fig4Interpolation_deltaA, fig4Interpolation_tauA]
      norm_num
    exact h1.trans h2
  exact sec4_intermediate_repaired fig4Interpolation_isAdmissible hp_tauP hp_tauA

/-! ### 4. Two-Material Power-Law Interpolation (`main.tex` Sec. 4.2 & Sec. 5.2 Eq. (66)) -/

/-- Increasing power-law interpolation $v_0 + \eta^p (v_1 - v_0)$ between $\eta = 0$ and
$\eta = 1$. -/
noncomputable def powerInterpUp (v0 v1 p eta : ℝ) : ℝ := v0 + eta ^ p * (v1 - v0)

theorem powerInterpUp_def (v0 v1 p eta : ℝ) :
    powerInterpUp v0 v1 p eta = v0 + eta ^ p * (v1 - v0) := by rfl

theorem powerInterpUp_zero {v0 v1 p : ℝ} (hp : p ≠ 0) : powerInterpUp v0 v1 p 0 = v0 := by
  rw [powerInterpUp_def, Real.zero_rpow hp, zero_mul, add_zero]

@[simp, grind =]
theorem powerInterpUp_one (v0 v1 p : ℝ) : powerInterpUp v0 v1 p 1 = v1 := by
  rw [powerInterpUp_def, Real.one_rpow, one_mul]
  ring

/-- Decreasing power-law interpolation $v_1 + (1 - \eta)^p (v_0 - v_1)$ between $\eta = 0$ and
$\eta = 1$. -/
noncomputable def powerInterpDown (v1 v0 p eta : ℝ) : ℝ := v1 + (1 - eta) ^ p * (v0 - v1)

theorem powerInterpDown_def (v1 v0 p eta : ℝ) :
    powerInterpDown v1 v0 p eta = v1 + (1 - eta) ^ p * (v0 - v1) := by rfl

theorem powerInterpDown_eq_powerInterpUp (v1 v0 p eta : ℝ) :
    powerInterpDown v1 v0 p eta = powerInterpUp v1 v0 p (1 - eta) := by rfl

@[simp, grind =]
theorem powerInterpDown_zero (v1 v0 p : ℝ) : powerInterpDown v1 v0 p 0 = v0 := by
  rw [powerInterpDown_eq_powerInterpUp, sub_zero, powerInterpUp_one]

theorem powerInterpDown_one {v1 v0 p : ℝ} (hp : p ≠ 0) : powerInterpDown v1 v0 p 1 = v1 := by
  rw [powerInterpDown_eq_powerInterpUp, sub_self, powerInterpUp_zero hp]

theorem strictMonoOn_powerInterpUp {v0 v1 p : ℝ} (hv : v0 < v1) (hp : 0 < p) :
    StrictMonoOn (powerInterpUp v0 v1 p) (Ici 0) := by
  intro x hx y _ hlt
  rw [powerInterpUp_def, powerInterpUp_def]
  have hpow : x ^ p < y ^ p := Real.rpow_lt_rpow hx hlt hp
  have hdiff : 0 < v1 - v0 := sub_pos.mpr hv
  nlinarith

theorem strictAntiOn_powerInterpDown {v1 v0 p : ℝ} (hv : v1 < v0) (hp : 0 < p) :
    StrictAntiOn (powerInterpDown v1 v0 p) (Iic 1) := by
  intro x hx y hy hlt
  rw [powerInterpDown_eq_powerInterpUp]
  exact strictMonoOn_powerInterpUp hv hp (sub_nonneg.mpr hy) (sub_nonneg.mpr hx) (by linarith)

private theorem convexOn_const_add_mul {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {c : ℝ} (hc : 0 ≤ c) (a : ℝ) : ConvexOn ℝ s (fun x ↦ a + f x * c) := by
  refine ⟨hf.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hu hv huv
  calc
    a + f (u • x + v • y) * c ≤ a + (u • f x + v • f y) * c := by
      gcongr
    _ = u • (a + f x * c) + v • (a + f y * c) := by
      simp only [smul_eq_mul]
      linear_combination -a * huv

private theorem strictConvexOn_const_add_mul {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    StrictConvexOn ℝ s (fun x ↦ a + f x * c) := by
  refine ⟨hf.1, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hxy hu hv huv
  calc
    a + f (u • x + v • y) * c < a + (u • f x + v • f y) * c := by
      gcongr
    _ = u • (a + f x * c) + v • (a + f y * c) := by
      simp only [smul_eq_mul]
      linear_combination -a * huv

private theorem convexOn_comp_one_sub {s : Set ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s)
    (hf : ConvexOn ℝ ((fun x ↦ 1 - x) '' s) f) : ConvexOn ℝ s (fun x ↦ f (1 - x)) := by
  refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
  dsimp only
  have h1 : 1 - (u • x + v • y) = u • (1 - x) + v • (1 - y) := by
    simp only [smul_eq_mul]
    linear_combination -huv
  rw [h1]
  exact hf.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hu hv huv

private theorem strictConvexOn_comp_one_sub {s : Set ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s)
    (hf : StrictConvexOn ℝ ((fun x ↦ 1 - x) '' s) f) :
    StrictConvexOn ℝ s (fun x ↦ f (1 - x)) := by
  refine ⟨hs, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  dsimp only
  have h1 : 1 - (u • x + v • y) = u • (1 - x) + v • (1 - y) := by
    simp only [smul_eq_mul]
    linear_combination -huv
  rw [h1]
  exact hf.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (by intro h; apply hxy; linarith)
    hu hv huv

private theorem image_one_sub_Iic_one : (fun x : ℝ ↦ 1 - x) '' Iic 1 = Ici 0 := by
  ext y
  simp only [mem_image, mem_Iic, mem_Ici]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by linarith, fun hy ↦ ⟨1 - y, by linarith, by ring⟩⟩

theorem convexOn_powerInterpUp_Ici {v0 v1 p : ℝ} (hv : v0 ≤ v1) (hp : 1 ≤ p) :
    ConvexOn ℝ (Ici 0) (powerInterpUp v0 v1 p) := by
  have heq : powerInterpUp v0 v1 p = fun eta ↦ v0 + eta ^ p * (v1 - v0) := by rfl
  rw [heq]
  exact convexOn_const_add_mul (convexOn_rpow hp) (sub_nonneg.mpr hv) v0

theorem strictConvexOn_powerInterpUp_Ici {v0 v1 p : ℝ} (hv : v0 < v1) (hp : 1 < p) :
    StrictConvexOn ℝ (Ici 0) (powerInterpUp v0 v1 p) := by
  have heq : powerInterpUp v0 v1 p = fun eta ↦ v0 + eta ^ p * (v1 - v0) := by rfl
  rw [heq]
  exact strictConvexOn_const_add_mul (strictConvexOn_rpow hp) (sub_pos.mpr hv) v0

theorem strictConvexOn_powerInterpUp_Icc {v0 v1 p : ℝ} (hv : v0 < v1) (hp : 1 < p) :
    StrictConvexOn ℝ (Icc 0 1) (powerInterpUp v0 v1 p) :=
  (strictConvexOn_powerInterpUp_Ici hv hp).subset Icc_subset_Ici_self (convex_Icc 0 1)

theorem convexOn_powerInterpDown_Iic {v1 v0 p : ℝ} (hv : v1 ≤ v0) (hp : 1 ≤ p) :
    ConvexOn ℝ (Iic 1) (powerInterpDown v1 v0 p) := by
  have heq : powerInterpDown v1 v0 p = fun eta ↦ powerInterpUp v1 v0 p (1 - eta) := by rfl
  rw [heq]
  refine convexOn_comp_one_sub (convex_Iic 1) ?_
  rw [image_one_sub_Iic_one]
  exact convexOn_powerInterpUp_Ici hv hp

theorem strictConvexOn_powerInterpDown_Iic {v1 v0 p : ℝ} (hv : v1 < v0) (hp : 1 < p) :
    StrictConvexOn ℝ (Iic 1) (powerInterpDown v1 v0 p) := by
  have heq : powerInterpDown v1 v0 p = fun eta ↦ powerInterpUp v1 v0 p (1 - eta) := by rfl
  rw [heq]
  refine strictConvexOn_comp_one_sub (convex_Iic 1) ?_
  rw [image_one_sub_Iic_one]
  exact strictConvexOn_powerInterpUp_Ici hv hp

theorem strictConvexOn_powerInterpDown_Icc {v1 v0 p : ℝ} (hv : v1 < v0) (hp : 1 < p) :
    StrictConvexOn ℝ (Icc 0 1) (powerInterpDown v1 v0 p) :=
  (strictConvexOn_powerInterpDown_Iic hv hp).subset Icc_subset_Iic_self (convex_Icc 0 1)

/-- Linearity of 3D isotropic bulk modulus under Young's modulus power-law interpolation. -/
theorem isotropicBulk3D_powerInterpUp (E1 E2 nu p eta : ℝ) :
    isotropicBulk3D (powerInterpUp E1 E2 p eta) nu =
      powerInterpUp (isotropicBulk3D E1 nu) (isotropicBulk3D E2 nu) p eta := by
  rw [isotropicBulk3D_def, isotropicBulk3D_def, isotropicBulk3D_def,
    powerInterpUp_def, powerInterpUp_def]
  ring

/-- Linearity of isotropic shear modulus under Young's modulus power-law interpolation. -/
theorem isotropicShear_powerInterpUp (E1 E2 nu p eta : ℝ) :
    isotropicShear (powerInterpUp E1 E2 p eta) nu =
      powerInterpUp (isotropicShear E1 nu) (isotropicShear E2 nu) p eta := by
  rw [isotropicShear_def, isotropicShear_def, isotropicShear_def,
    powerInterpUp_def, powerInterpUp_def]
  ring

/-- For any admissible `TwoMaterialComposite` with $1 < p$, bulk modulus, shear modulus, yield
stress, and fracture toughness interpolations are all strictly convex on $[0, 1]$. -/
theorem twoMaterial_interp_strictConvexOn {m : TwoMaterialComposite} (hm : m.IsAdmissible)
    (hp : 1 < m.powerExp) :
    StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp m.tough.bulkModulus m.strong.bulkModulus m.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp m.tough.shearModulus m.strong.shearModulus m.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp m.tough.yieldStress m.strong.yieldStress m.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpDown m.strong.toughness m.tough.toughness m.powerExp) := by
  rw [TwoMaterialComposite.isAdmissible_iff] at hm
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, hK, hmu, hsy, hgc⟩
  exact ⟨strictConvexOn_powerInterpUp_Icc hK hp, strictConvexOn_powerInterpUp_Icc hmu hp,
    strictConvexOn_powerInterpUp_Icc hsy hp, strictConvexOn_powerInterpDown_Icc hgc hp⟩

/-- Concrete strict convexity instantiation on `table2Composite` ($p = 2$). -/
theorem table2MultiMat_strictConvexOn :
    StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp table2Composite.tough.bulkModulus
          table2Composite.strong.bulkModulus table2Composite.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp table2Composite.tough.shearModulus
          table2Composite.strong.shearModulus table2Composite.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp table2Composite.tough.yieldStress
          table2Composite.strong.yieldStress table2Composite.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpDown table2Composite.strong.toughness
          table2Composite.tough.toughness table2Composite.powerExp) :=
  twoMaterial_interp_strictConvexOn table2Composite_isAdmissible (by simp)

/-- Concrete strict convexity instantiation on `table2LateComposite` ($p = 8$). -/
theorem table2MultiMatLate_strictConvexOn :
    StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp table2LateComposite.tough.bulkModulus
          table2LateComposite.strong.bulkModulus table2LateComposite.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp table2LateComposite.tough.shearModulus
          table2LateComposite.strong.shearModulus table2LateComposite.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpUp table2LateComposite.tough.yieldStress
          table2LateComposite.strong.yieldStress table2LateComposite.powerExp) ∧
      StrictConvexOn ℝ (Icc 0 1)
        (powerInterpDown table2LateComposite.strong.toughness
          table2LateComposite.tough.toughness table2LateComposite.powerExp) :=
  twoMaterial_interp_strictConvexOn table2LateComposite_isAdmissible (by simp)

end Papers.arxiv_2207_09678
