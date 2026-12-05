module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A Local Macroscopic
   Conservative (LoMaC) low rank tensor method for the Vlasov dynamics", arXiv:2207.00518,
   https://arxiv.org/abs/2207.00518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00518.ContinuousVlasov
public import Papers.arxiv_2207_00518.HT2D2V

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytical Forced Vlasov–Poisson Solution, Counterexamples, and Benchmark Initial States

Formalizes the analytical Vlasov–Poisson solutions, statement-discrepancy counterexamples, and
1D1V/2D2V benchmark initial distributions from Sections 2 and 5 of Wei Guo and Jing-Mei Qiu,
*"A Local Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics"*
(`arXiv:2207.00518v1`):

1. **Section 2 accelerating Gaussian solution (`accelGaussianDist`)**: smooth strictly positive 1D1V
   exact solution $f(x, v, t) = \exp(-(v - t)^2 / 2)$, $\phi(x, t) = -x$, $E(x, t) = 1$,
   $\rho_0 = \sqrt{2\pi}$ that jointly satisfies `IsClassicalVlasovMomentPoint` and
   `IsPoissonElectrostatic` while exhibiting $\partial_t e(0, 1) + \nabla_{\mathbf{x}} \cdot
   \mathbf{Q}(0, 1) = \sqrt{2\pi} \neq 0$ (`accelGaussian_local_energy_balance_ne_zero`),
   confirming that `\label{eq:ener}` (`algorithm.tex:44`) requires the Ampère orthogonality
   condition $\langle \mathbf{E}, \partial_t \mathbf{E} + \mathbf{J} \rangle = 0$.
2. **Example 5.1 forced 1D1V Vlasov–Poisson benchmark (`\label{ex:forced}`,
   `numerical_energy.tex:10-36`)**:
   - Sign-discrepancy witness `forcedVP_printed_field_not_poisson` showing that the printed
     $E_{\mathrm{printed}}(x, t) = +\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$
     (`numerical_energy.tex:24`) gives $\partial_x E_{\mathrm{printed}}(0, 0) =
     \frac{\sqrt{\pi}}{2} \neq -\frac{\sqrt{\pi}}{2} = \rho(0, 0) - \sqrt{\pi}$.
   - Repaired exact electric field `forcedVPField` ($E(x, t) = -\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi
     t)$), exact Lebesgue velocity moments $(\rho, J, \sigma, \kappa, Q)$ (`forcedVP_moments_eq`),
     exact satisfaction of both $E_x = \rho - \sqrt{\pi}$ and $\partial_t f + v f_x + E f_v = \psi$
     (`forcedVP_exact_solution`), verbatim satisfaction of all three forced macroscopic PDEs in
     `numerical_energy.tex:29-34` (`forcedVP_macroscopic_system`), time-invariance of periodic
     total mass, total momentum, and total energy on $[-\pi, \pi]$ (`forcedVP_periodic_invariants`),
     and proof that any separable rank-$1$ kinetic distribution has discrete LoMaC rank $\le 4$ for
     all $\varepsilon$ (`lomacTruncate1D_rank_le_four_of_vecMulVec`,
     `forcedVP_lomacTruncate_rank_le_four`, explaining `numerical_energy.tex:35`).
3. **Examples 5.2–5.6 benchmark initial distributions (`numerical_energy.tex:64-191`)**:
   - 1D1V weak and strong Landau damping (`landau1DInit`),
   - 1D1V bump-on-tail instability (`bumpOnTail1DInit`, with weight
     `bumpOnTailWeight`),
   - 2D2V weak Landau damping (`landau2DInit`) and 2D2V two-stream instability
     (`twoStream2DInit`), together with strict positivity, exact initial
     moments, and rank-$1$ / rank-$(1, 1, 1, 1)$ `HTTensor2D2V` representations.

## Main declarations

* `Papers.arxiv_2207_00518.accelGaussianDist`,
  `Papers.arxiv_2207_00518.accelGaussian_isClassicalVlasovMomentPoint`,
  `Papers.arxiv_2207_00518.accelGaussian_isPoissonElectrostatic`,
  `Papers.arxiv_2207_00518.accelGaussian_local_energy_balance_ne_zero`
* `Papers.arxiv_2207_00518.forcedVPDist`, `Papers.arxiv_2207_00518.forcedVPSource`,
  `Papers.arxiv_2207_00518.forcedVPFieldPrinted`, `Papers.arxiv_2207_00518.forcedVPField`
* `Papers.arxiv_2207_00518.forcedVP_printed_field_not_poisson`,
  `Papers.arxiv_2207_00518.forcedVP_moments_eq`,
  `Papers.arxiv_2207_00518.forcedVP_exact_solution`,
  `Papers.arxiv_2207_00518.forcedVP_macroscopic_system`,
  `Papers.arxiv_2207_00518.forcedVP_periodic_invariants`
* `Papers.arxiv_2207_00518.lomacTruncate1D_rank_le_four_of_vecMulVec`,
  `Papers.arxiv_2207_00518.forcedVP_lomacTruncate_rank_le_four`
* `Papers.arxiv_2207_00518.landau1DInit`, `Papers.arxiv_2207_00518.bumpOnTail1DInit`,
  `Papers.arxiv_2207_00518.landau2DInit`, `Papers.arxiv_2207_00518.twoStream2DInit`,
  `Papers.arxiv_2207_00518.landau2DInit_htTensor_eval`,
  `Papers.arxiv_2207_00518.twoStream2DInit_htTensor_eval`

## Source correspondence

* `algorithm.tex` (`arXiv:2207.00518v1`, Section 2, line 44):
  `\label{eq:ener}`.
* `numerical_energy.tex` (`arXiv:2207.00518v1`, Section 5,
  lines 10–191): `\label{ex:forced}`, `\label{eq:two2d}`.

## Formalization Notes

* In `numerical_energy.tex:24`, the exact electric field is printed as
  $E(x, t) = +\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$, which gives $E_x = +\frac{\sqrt{\pi}}{2}
  \cos(2x - 2\pi t) = -(\rho - \sqrt{\pi})$ (`forcedVP_printed_field_not_poisson`). Restoring the
  minus sign $E(x, t) = -\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$ (`forcedVPField`) satisfies
  $E_x = \rho - \sqrt{\pi}$, $\partial_t f + v f_x + E f_v = \psi$, and all three forced macroscopic
  balance equations printed on lines 29–34 (`forcedVP_exact_solution`,
  `forcedVP_macroscopic_system`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_00518

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Shifted 1D Gaussian moment infrastructure -/

section GaussianMoments

private def equivEd1 : Ed(1) ≃ₗᵢ[ℝ] ℝ where
  toFun v := v.ofLp 0
  invFun s := WithLp.toLp 2 fun _ ↦ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  norm_map' v := by
    change ‖v.ofLp 0‖ = ‖v‖
    simp [Real.norm_eq_abs, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

private theorem integral_ed1_eq (g : ℝ → ℝ) :
    (∫ v : Ed(1), g (v.ofLp 0)) = ∫ s : ℝ, g s :=
  equivEd1.measurePreserving.integral_comp equivEd1.toMeasurableEquiv.measurableEmbedding g

private theorem integrable_ed1_iff (g : ℝ → ℝ) :
    Integrable (fun v : Ed(1) ↦ g (v.ofLp 0)) volume ↔ Integrable g volume :=
  equivEd1.measurePreserving.integrable_comp_emb equivEd1.toMeasurableEquiv.measurableEmbedding

private theorem integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun s : ℝ ↦ s ^ k * Real.exp (-b * s ^ 2)) volume := by
  have hev : Integrable (fun s : ℝ ↦ s ^ (2 * k) * Real.exp (-b * s ^ 2)) volume := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2k : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    have hr := integrable_rpow_mul_exp_neg_mul_sq hb h2k
    refine hr.congr (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Real.rpow_natCast]
  refine ((integrable_exp_neg_mul_sq hb).add hev).mono' ?_ ?_
  · exact ((measurable_id.pow_const k).mul
      (((measurable_id.pow_const 2).const_mul (-b)).exp)).aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbound : |s ^ k| ≤ 1 + s ^ (2 * k) := by
      rw [abs_pow]
      have hsq : (|s| ^ k) ^ 2 = s ^ (2 * k) := by
        calc (|s| ^ k) ^ 2 = |s| ^ (k * 2) := (pow_mul |s| k 2).symm
          _ = (|s| ^ 2) ^ k := by rw [mul_comm k 2, pow_mul]
          _ = (s ^ 2) ^ k := by rw [sq_abs]
          _ = s ^ (2 * k) := (pow_mul s 2 k).symm
      nlinarith [sq_nonneg (|s| ^ k - 1)]
    calc |s ^ k| * Real.exp (-b * s ^ 2)
        ≤ (1 + s ^ (2 * k)) * Real.exp (-b * s ^ 2) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = Real.exp (-b * s ^ 2) + s ^ (2 * k) * Real.exp (-b * s ^ 2) := by ring

private theorem integral_centered_gaussian_1 (b : ℝ) :
    (∫ s : ℝ, s * Real.exp (-b * s ^ 2)) = 0 := by
  have hneg := integral_neg_eq_self (fun s : ℝ ↦ s * Real.exp (-b * s ^ 2)) volume
  have hcongr : (fun s : ℝ ↦ (-s) * Real.exp (-b * (-s) ^ 2)) =
      fun s ↦ -(s * Real.exp (-b * s ^ 2)) := by
    ext s; ring_nf
  rw [hcongr, integral_neg] at hneg
  linarith

private theorem integral_centered_gaussian_3 (b : ℝ) :
    (∫ s : ℝ, s ^ 3 * Real.exp (-b * s ^ 2)) = 0 := by
  have hneg := integral_neg_eq_self (fun s : ℝ ↦ s ^ 3 * Real.exp (-b * s ^ 2)) volume
  have hcongr : (fun s : ℝ ↦ (-s) ^ 3 * Real.exp (-b * (-s) ^ 2)) =
      fun s ↦ -(s ^ 3 * Real.exp (-b * s ^ 2)) := by
    ext s; ring_nf
  rw [hcongr, integral_neg] at hneg
  linarith

private theorem tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun s : ℝ ↦ s * Real.exp (-b * s ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  have ht := ho.tendsto_zero_of_tendsto hexp
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s _
  rw [Real.rpow_one]

private theorem integral_centered_gaussian_2 {b : ℝ} (hb : 0 < b) :
    (∫ s : ℝ, s ^ 2 * Real.exp (-b * s ^ 2)) =
      (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hb_ne : b ≠ 0 := hb.ne'
  let v : ℝ → ℝ := fun s ↦ -(1 / (2 * b)) * Real.exp (-b * s ^ 2)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (s * Real.exp (-b * s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ ↦ -b * y ^ 2) (-2 * b * s) s :=
      (((hasDerivAt_id' s).pow 2).const_mul (-b)).congr_deriv (by ring)
    exact (h1.exp.const_mul (-(1 / (2 * b)))).congr_deriv (by field_simp [hb_ne])
  have htop : Tendsto (fun s : ℝ ↦ s * v s) atTop (𝓝 0) := by
    have heq : (fun s : ℝ ↦ s * v s) =
        fun s ↦ -(1 / (2 * b)) * (s * Real.exp (-b * s ^ 2)) := by
      ext s; dsimp [v]; ring
    rw [heq, show (0 : ℝ) = -(1 / (2 * b)) * 0 by ring]
    exact (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul _
  have hbot : Tendsto (fun s : ℝ ↦ s * v s) atBot (𝓝 0) := by
    have hcomp := htop.neg.comp tendsto_neg_atBot_atTop
    rw [neg_zero] at hcomp
    refine hcomp.congr fun s ↦ ?_
    dsimp [Function.comp_def, v]
    ring_nf
  have hibp := integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ ↦ s) (v := v)
    (u' := fun _ ↦ (1 : ℝ)) (v' := fun s ↦ s * Real.exp (-b * s ^ 2))
    (fun s _ ↦ hasDerivAt_id' s) (fun s _ ↦ hv_deriv s)
    (by
      have heq : ((fun s : ℝ ↦ s) * fun s ↦ s * Real.exp (-b * s ^ 2)) =
          fun s ↦ s ^ 2 * Real.exp (-b * s ^ 2) := by
        ext s; simp only [Pi.mul_apply]; ring
      rw [heq]
      exact integrable_pow_mul_exp_neg_mul_sq hb 2)
    (by
      have heq : ((fun _ : ℝ ↦ (1 : ℝ)) * v) = v := by
        ext s; simp only [Pi.mul_apply, one_mul]
      rw [heq]
      exact (integrable_exp_neg_mul_sq hb).const_mul _)
    hbot htop
  have hlhs : (fun s : ℝ ↦ s * (s * Real.exp (-b * s ^ 2))) =
      fun s ↦ s ^ 2 * Real.exp (-b * s ^ 2) := by ext s; ring
  have hrhs : (∫ s : ℝ, (1 : ℝ) * v s) = -(1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
    have heq : (fun s : ℝ ↦ (1 : ℝ) * v s) =
        fun s ↦ -(1 / (2 * b)) * Real.exp (-b * s ^ 2) := by ext s; dsimp [v]; ring
    rw [heq, integral_const_mul, integral_gaussian b]
  rw [hlhs, hrhs] at hibp
  linarith

private theorem integrable_shifted_gaussian_pow {b : ℝ} (hb : 0 < b) (u : ℝ) (k : ℕ) :
    Integrable (fun s : ℝ ↦ s ^ k * Real.exp (-b * (s - u) ^ 2)) volume := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hdom : Integrable
      (fun s : ℝ ↦ Real.exp (b * u ^ 2) * (s ^ k * Real.exp (-(b / 2) * s ^ 2))) volume :=
    (integrable_pow_mul_exp_neg_mul_sq hb2 k).const_mul _
  refine hdom.mono ?_ ?_
  · exact ((measurable_id.pow_const k).mul
      ((((measurable_id.sub_const u).pow_const 2).const_mul (-b)).exp)).aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-b * (s - u) ^ 2) ≤
        Real.exp (b * u ^ 2) * Real.exp (-(b / 2) * s ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - 2 * u)])
    calc |s ^ k| * Real.exp (-b * (s - u) ^ 2)
        ≤ |s ^ k| * (Real.exp (b * u ^ 2) * Real.exp (-(b / 2) * s ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
      _ = Real.exp (b * u ^ 2) * (|s ^ k| * Real.exp (-(b / 2) * s ^ 2)) := by ring
      _ ≤ ‖Real.exp (b * u ^ 2) * (s ^ k * Real.exp (-(b / 2) * s ^ 2))‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]

private theorem shifted_gaussian_moments {b : ℝ} (hb : 0 < b) (u : ℝ) :
    let S := Real.sqrt (Real.pi / b)
    (∫ s : ℝ, Real.exp (-b * (s - u) ^ 2)) = S ∧
      (∫ s : ℝ, s * Real.exp (-b * (s - u) ^ 2)) = u * S ∧
      (∫ s : ℝ, s ^ 2 * Real.exp (-b * (s - u) ^ 2)) = (1 / (2 * b) + u ^ 2) * S ∧
      (∫ s : ℝ, s ^ 3 * Real.exp (-b * (s - u) ^ 2)) =
        (3 * u / (2 * b) + u ^ 3) * S := by
  intro S
  have int_add : ∀ {f g : ℝ → ℝ}, Integrable f volume → Integrable g volume →
      (∫ s : ℝ, (f s + g s)) = (∫ s : ℝ, f s) + ∫ s : ℝ, g s :=
    fun hf hg ↦ integral_add hf hg
  have h0 : (∫ s : ℝ, Real.exp (-b * (s - u) ^ 2)) = S := by
    rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) u,
      integral_gaussian b]
  have h1_c : (∫ s : ℝ, (s - u) * Real.exp (-b * (s - u) ^ 2)) = 0 := by
    rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ y * Real.exp (-b * y ^ 2)) u,
      integral_centered_gaussian_1 b]
  have h2_c : (∫ s : ℝ, (s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2)) = (1 / (2 * b)) * S := by
    rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ y ^ 2 * Real.exp (-b * y ^ 2)) u,
      integral_centered_gaussian_2 hb]
  have h3_c : (∫ s : ℝ, (s - u) ^ 3 * Real.exp (-b * (s - u) ^ 2)) = 0 := by
    rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ y ^ 3 * Real.exp (-b * y ^ 2)) u,
      integral_centered_gaussian_3 b]
  have hi0' : Integrable (fun s : ℝ ↦ Real.exp (-b * (s - u) ^ 2)) volume := by
    simpa using integrable_shifted_gaussian_pow hb u 0
  have hi1' : Integrable (fun s : ℝ ↦ s * Real.exp (-b * (s - u) ^ 2)) volume := by
    simpa using integrable_shifted_gaussian_pow hb u 1
  have hi2' : Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-b * (s - u) ^ 2)) volume := by
    simpa using integrable_shifted_gaussian_pow hb u 2
  have hi_sub1 : Integrable (fun s : ℝ ↦ (s - u) * Real.exp (-b * (s - u) ^ 2)) volume := by
    have heq : (fun s : ℝ ↦ (s - u) * Real.exp (-b * (s - u) ^ 2)) =
        fun s ↦ s * Real.exp (-b * (s - u) ^ 2) - u * Real.exp (-b * (s - u) ^ 2) := by
      ext s; ring
    rw [heq]
    exact hi1'.sub (hi0'.const_mul u)
  have hi_sub2 : Integrable (fun s : ℝ ↦ (s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2)) volume := by
    have heq : (fun s : ℝ ↦ (s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2)) =
        fun s ↦ s ^ 2 * Real.exp (-b * (s - u) ^ 2) -
          (2 * u) * (s * Real.exp (-b * (s - u) ^ 2)) +
          u ^ 2 * Real.exp (-b * (s - u) ^ 2) := by
      ext s; ring
    rw [heq]
    exact (hi2'.sub (hi1'.const_mul _)).add (hi0'.const_mul _)
  have hi_sub3 : Integrable (fun s : ℝ ↦ (s - u) ^ 3 * Real.exp (-b * (s - u) ^ 2)) volume := by
    have hi3' : Integrable (fun s : ℝ ↦ s ^ 3 * Real.exp (-b * (s - u) ^ 2)) volume := by
      simpa using integrable_shifted_gaussian_pow hb u 3
    have heq : (fun s : ℝ ↦ (s - u) ^ 3 * Real.exp (-b * (s - u) ^ 2)) =
        fun s ↦ s ^ 3 * Real.exp (-b * (s - u) ^ 2) -
          (3 * u) * (s ^ 2 * Real.exp (-b * (s - u) ^ 2)) +
          (3 * u ^ 2) * (s * Real.exp (-b * (s - u) ^ 2)) -
          u ^ 3 * Real.exp (-b * (s - u) ^ 2) := by
      ext s; ring
    rw [heq]
    exact ((hi3'.sub (hi2'.const_mul _)).add (hi1'.const_mul _)).sub (hi0'.const_mul _)
  have h1 : (∫ s : ℝ, s * Real.exp (-b * (s - u) ^ 2)) = u * S := by
    have heq : (fun s : ℝ ↦ s * Real.exp (-b * (s - u) ^ 2)) =
        fun s ↦ (s - u) * Real.exp (-b * (s - u) ^ 2) + u * Real.exp (-b * (s - u) ^ 2) := by
      ext s; ring
    rw [heq, int_add hi_sub1 (hi0'.const_mul u), h1_c, integral_const_mul, h0, zero_add]
  have h2 : (∫ s : ℝ, s ^ 2 * Real.exp (-b * (s - u) ^ 2)) = (1 / (2 * b) + u ^ 2) * S := by
    have heq : (fun s : ℝ ↦ s ^ 2 * Real.exp (-b * (s - u) ^ 2)) =
        fun s ↦ ((s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2) +
          (2 * u) * ((s - u) * Real.exp (-b * (s - u) ^ 2))) +
          u ^ 2 * Real.exp (-b * (s - u) ^ 2) := by
      ext s; ring
    have h12 : Integrable (fun s : ℝ ↦ (s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2) +
        (2 * u) * ((s - u) * Real.exp (-b * (s - u) ^ 2))) volume :=
      hi_sub2.add (hi_sub1.const_mul _)
    rw [heq, int_add h12 (hi0'.const_mul _), int_add hi_sub2 (hi_sub1.const_mul _),
      h2_c, integral_const_mul, h1_c, integral_const_mul, h0]
    ring
  have h3 : (∫ s : ℝ, s ^ 3 * Real.exp (-b * (s - u) ^ 2)) =
      (3 * u / (2 * b) + u ^ 3) * S := by
    have heq : (fun s : ℝ ↦ s ^ 3 * Real.exp (-b * (s - u) ^ 2)) =
        fun s ↦ (((s - u) ^ 3 * Real.exp (-b * (s - u) ^ 2) +
          (3 * u) * ((s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2))) +
          (3 * u ^ 2) * ((s - u) * Real.exp (-b * (s - u) ^ 2))) +
          u ^ 3 * Real.exp (-b * (s - u) ^ 2) := by
      ext s; ring
    have ha1 : Integrable (fun s : ℝ ↦ (s - u) ^ 3 * Real.exp (-b * (s - u) ^ 2) +
        (3 * u) * ((s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2))) volume :=
      hi_sub3.add (hi_sub2.const_mul _)
    have ha2 : Integrable (fun s : ℝ ↦ ((s - u) ^ 3 * Real.exp (-b * (s - u) ^ 2) +
        (3 * u) * ((s - u) ^ 2 * Real.exp (-b * (s - u) ^ 2))) +
        (3 * u ^ 2) * ((s - u) * Real.exp (-b * (s - u) ^ 2))) volume :=
      ha1.add (hi_sub1.const_mul _)
    rw [heq, int_add ha2 (hi0'.const_mul _), int_add ha1 (hi_sub1.const_mul _),
      int_add hi_sub3 (hi_sub2.const_mul _),
      h3_c, integral_const_mul, h2_c, integral_const_mul, h1_c, integral_const_mul, h0]
    ring
  exact ⟨h0, h1, h2, h3⟩

end GaussianMoments

/-! ### 2. Accelerating 1D Gaussian Vlasov–Poisson solution and `\label{eq:ener}` counterexample -/

section AcceleratingGaussianCounterexample

/-- Spatially homogeneous accelerating 1D1V Gaussian distribution
$f(x, v, t) = \exp(-(v - t)^2 / 2) > 0$. -/
def accelGaussianDist (_x v : Ed(1)) (t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2)

/-- Linear electrostatic potential $\phi(x, t) = -x_0$ generating constant unit field $E = 1$. -/
def accelGaussianPotential (x : Ed(1)) (_t : ℝ) : ℝ :=
  -x.ofLp 0

/-- Constant unit 1D electric field $E(x, t) = 1$. -/
def accelGaussianField (_x : Ed(1)) (_t : ℝ) : Ed(1) :=
  EuclideanSpace.single 0 1

private theorem hasDerivAt_accelGaussian_t (x v : Ed(1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ accelGaussianDist x v s)
      ((v.ofLp 0 - t) * accelGaussianDist x v t) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ v.ofLp 0 - s) (-1) t :=
    ((hasDerivAt_const t (v.ofLp 0)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (v.ofLp 0 - s) ^ 2) (v.ofLp 0 - t) t :=
    ((hsub.pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by dsimp [accelGaussianDist]; ring)

private theorem hasFDerivAt_accelGaussian_v (x v : Ed(1)) (t : ℝ) :
    HasFDerivAt (fun u : Ed(1) ↦ accelGaussianDist x u t)
      (accelGaussianDist x v t • (-(v.ofLp 0 - t) • (EuclideanSpace.proj 0 : StrongDual ℝ Ed(1))))
      v := by
  let proj0 : StrongDual ℝ Ed(1) := EuclideanSpace.proj 0
  have hv1 : HasFDerivAt (fun u : Ed(1) ↦ -(1 / 2 : ℝ) * (proj0 u - t) ^ 2)
      (-(v.ofLp 0 - t) • proj0) v := by
    have hp := (((proj0.hasFDerivAt (x := v)).sub_const t).pow 2).const_mul (-(1 / 2 : ℝ))
    refine hp.congr_fderiv ?_
    ext w
    simp [proj0]
    ring
  exact hv1.exp

/-- Pointwise satisfaction of the continuous Vlasov equation `\label{vlasov1}` by
`accelGaussianDist` and `accelGaussianField`. -/
theorem accelGaussian_vlasov_eq (x v : Ed(1)) (t : ℝ) :
    vlasovResidual 1 accelGaussianDist accelGaussianField x v t = 0 := by
  rw [vlasovResidual_def, (hasDerivAt_accelGaussian_t x v t).deriv,
    (hasFDerivAt_accelGaussian_v x v t).fderiv]
  have hx : fderiv ℝ (fun y : Ed(1) ↦ accelGaussianDist y v t) x = 0 := by
    simp [accelGaussianDist]
  rw [hx]
  simp [accelGaussianField]
  ring

/-- Exact macroscopic moments $(\rho, J, \kappa, Q)$ of `accelGaussianDist`. -/
theorem accelGaussian_moments_eq (x : Ed(1)) (t : ℝ) :
    massDensity 1 accelGaussianDist x t = Real.sqrt (2 * Real.pi) ∧
      currentDensity 1 accelGaussianDist x t =
        (t * Real.sqrt (2 * Real.pi)) • EuclideanSpace.single 0 1 ∧
      kineticEnergyDensity 1 accelGaussianDist x t =
        (1 / 2 : ℝ) * (1 + t ^ 2) * Real.sqrt (2 * Real.pi) ∧
      energyFluxDensity 1 accelGaussianDist x t =
        ((1 / 2 : ℝ) * (3 * t + t ^ 3) * Real.sqrt (2 * Real.pi)) • EuclideanSpace.single 0 1 := by
  have hm := shifted_gaussian_moments (by positivity : (0 : ℝ) < 1 / 2) t
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  have hv_norm : ∀ v : Ed(1), ‖v‖ ^ 2 = v.ofLp 0 ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [massDensity_apply]
    change (∫ v : Ed(1), Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2)) = _
    rw [integral_ed1_eq (fun s ↦ Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)), hm.1, hpi]
  · rw [currentDensity_apply]
    have hcongr : (fun v : Ed(1) ↦ accelGaussianDist x v t • v) =
        fun v ↦ (v.ofLp 0 * Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2)) •
          EuclideanSpace.single 0 (1 : ℝ) := by
      ext v i
      fin_cases i
      change accelGaussianDist x v t * v.ofLp 0 =
        (v.ofLp 0 * Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2)) *
          Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 1 0
      rw [Pi.single_eq_same, mul_one]
      dsimp [accelGaussianDist]
      ring
    rw [hcongr, integral_smul_const,
      integral_ed1_eq (fun s ↦ s * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)), hm.2.1, hpi]
  · rw [kineticEnergyDensity_apply]
    have hcongr : (fun v : Ed(1) ↦ ‖v‖ ^ 2 * accelGaussianDist x v t) =
        fun v ↦ v.ofLp 0 ^ 2 * Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2) := by
      ext v
      rw [hv_norm v]
      rfl
    rw [hcongr, integral_ed1_eq (fun s ↦ s ^ 2 * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)),
      hm.2.2.1, hpi]
    ring
  · rw [energyFluxDensity_apply]
    have hcongr : (fun v : Ed(1) ↦ (‖v‖ ^ 2 * accelGaussianDist x v t) • v) =
        fun v ↦ (v.ofLp 0 ^ 3 * Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2)) •
          EuclideanSpace.single 0 (1 : ℝ) := by
      ext v i
      fin_cases i
      change (‖v‖ ^ 2 * accelGaussianDist x v t) * v.ofLp 0 =
        (v.ofLp 0 ^ 3 * Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t) ^ 2)) *
          Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 1 0
      rw [hv_norm v, Pi.single_eq_same, mul_one]
      dsimp [accelGaussianDist]
      ring
    rw [hcongr, integral_smul_const,
      integral_ed1_eq (fun s ↦ s ^ 3 * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)), hm.2.2.2, hpi,
      smul_smul]
    congr 1
    ring

/-- `accelGaussianDist` with background neutralizing charge $\rho_0 = \sqrt{2\pi}$ satisfies
`IsPoissonElectrostatic`. -/
theorem accelGaussian_isPoissonElectrostatic :
    IsPoissonElectrostatic 1 (Real.sqrt (2 * Real.pi)) (massDensity 1 accelGaussianDist)
      accelGaussianPotential accelGaussianField := by
  let proj0 : StrongDual ℝ Ed(1) := EuclideanSpace.proj 0
  have hgrad : ∀ x t, spatialGrad 1 (fun y ↦ accelGaussianPotential y t) x =
      -EuclideanSpace.single 0 1 := by
    intro x t
    ext i
    fin_cases i
    have hf : HasFDerivAt (fun y : Ed(1) ↦ accelGaussianPotential y t) (-proj0) x :=
      (proj0.hasFDerivAt (x := x)).neg
    simp [spatialGrad_def, hf.fderiv, proj0]
  rw [isPoissonElectrostatic_iff]
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
  · rw [hgrad x t, neg_neg, accelGaussianField]
  · have hgrad_fn : spatialGrad 1 (fun y ↦ accelGaussianPotential y t) =
        fun _ ↦ -EuclideanSpace.single 0 1 := funext fun y ↦ hgrad y t
    rw [spatialLaplacian_def, hgrad_fn, (accelGaussian_moments_eq x t).1, sub_self]
    simp [spatialDiv_def]

private def accelDom1D (t₀ s : ℝ) : ℝ :=
  let M := |t₀| + 1
  ((1 + M) * Real.exp (M ^ 2 / 2)) * (1 + s ^ 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2)

private theorem accelDom1D_bounds (t₀ s t : ℝ) (ht : |t| ≤ |t₀| + 1) :
    0 ≤ accelDom1D t₀ s ∧
      Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) ≤ accelDom1D t₀ s ∧
      |s - t| * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) ≤ accelDom1D t₀ s := by
  let M := |t₀| + 1
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have ht_sq : t ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) ≤
      Real.exp (M ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - 2 * t)])
  have h1_le : (1 : ℝ) ≤ (1 + M) * (1 + s ^ 2) := by
    nlinarith [sq_nonneg s, mul_nonneg hM_nn (sq_nonneg s)]
  have hlin_le : |s - t| ≤ (1 + M) * (1 + s ^ 2) := by
    have hsub : |s - t| ≤ |s| + |t| := abs_sub _ _
    have hs1 : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (|s| - 1), sq_abs s]
    linarith [mul_nonneg hM_nn (sq_nonneg s)]
  refine ⟨by dsimp [accelDom1D]; positivity, ?_, ?_⟩
  · calc Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)
        ≤ 1 * (Real.exp (M ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) := by simpa using hexp_le
      _ ≤ ((1 + M) * (1 + s ^ 2)) *
            (Real.exp (M ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = accelDom1D t₀ s := by dsimp [accelDom1D, M]; ring
  · calc |s - t| * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)
        ≤ ((1 + M) * (1 + s ^ 2)) *
            (Real.exp (M ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) :=
          mul_le_mul hlin_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = accelDom1D t₀ s := by dsimp [accelDom1D, M]; ring

private theorem accelDom1D_integrable (t₀ : ℝ) :
    Integrable (fun v : Ed(1) ↦ (1 + ‖v‖ ^ 3) * accelDom1D t₀ (v.ofLp 0)) volume := by
  let M : ℝ := |t₀| + 1
  let C0 : ℝ := (1 + M) * Real.exp (M ^ 2 / 2)
  let proj0 : Ed(1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hnorm3 : ∀ v : Ed(1), 1 + ‖v‖ ^ 3 ≤ 2 + v.ofLp 0 ^ 6 := by
    intro v
    have hn : ‖v‖ = |v.ofLp 0| := by simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]
    rw [hn]
    have hsq : |v.ofLp 0| ^ 6 = v.ofLp 0 ^ 6 := by
      calc |v.ofLp 0| ^ 6 = (|v.ofLp 0| ^ 2) ^ 3 := by ring
        _ = (v.ofLp 0 ^ 2) ^ 3 := by rw [sq_abs]
        _ = v.ofLp 0 ^ 6 := by ring
    nlinarith [sq_nonneg (|v.ofLp 0| ^ 3 - 1), pow_nonneg (abs_nonneg (v.ofLp 0)) 3]
  have hb_poly_int : Integrable (fun s : ℝ ↦ (2 + s ^ 6) * accelDom1D t₀ s) volume := by
    have hb4 : (0 : ℝ) < 1 / 4 := by norm_num
    have heq : (fun s : ℝ ↦ (2 + s ^ 6) * accelDom1D t₀ s) = fun s ↦
        (2 * C0) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) +
        (2 * C0) * (s ^ 2 * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) +
        C0 * (s ^ 6 * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) +
        C0 * (s ^ 8 * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) := by
      ext s; dsimp [accelDom1D, C0, M]; ring
    rw [heq]
    exact ((((integrable_exp_neg_mul_sq hb4).const_mul _).add
      ((integrable_pow_mul_exp_neg_mul_sq hb4 2).const_mul _)).add
      ((integrable_pow_mul_exp_neg_mul_sq hb4 6).const_mul _)).add
      ((integrable_pow_mul_exp_neg_mul_sq hb4 8).const_mul _)
  have hdom : Integrable (fun v : Ed(1) ↦ (2 + v.ofLp 0 ^ 6) * accelDom1D t₀ (v.ofLp 0)) volume :=
    (integrable_ed1_iff (fun s ↦ (2 + s ^ 6) * accelDom1D t₀ s)).mpr hb_poly_int
  have hB_nn : ∀ v : Ed(1), 0 ≤ accelDom1D t₀ (v.ofLp 0) := fun v ↦ by
    dsimp [accelDom1D]; positivity
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun v : Ed(1) ↦ (1 + ‖v‖ ^ 3) * accelDom1D t₀ (v.ofLp 0)) :=
      (continuous_const.add (continuous_norm.pow 3)).mul
        ((continuous_const.mul (continuous_const.add (proj0.continuous.pow 2))).mul
          (Real.continuous_exp.comp (continuous_const.mul (proj0.continuous.pow 2))))
    exact hcont.aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hB_nn v))]
    exact mul_le_mul_of_nonneg_right (hnorm3 v) (hB_nn v)

/-- Joint non-vacuity witness: `accelGaussianDist` satisfies `IsClassicalVlasovMomentPoint` at
every space-time point $(x_0, t_0)$. -/
theorem accelGaussian_isClassicalVlasovMomentPoint (x₀ : Ed(1)) (t₀ : ℝ) :
    IsClassicalVlasovMomentPoint 1 accelGaussianDist accelGaussianField x₀ t₀ := by
  let B : Ed(1) → ℝ := fun v ↦ accelDom1D t₀ (v.ofLp 0)
  let proj0 : Ed(1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcont_f : ∀ t : ℝ, Continuous (fun v : Ed(1) ↦ accelGaussianDist x₀ v t) := fun t ↦
    Real.continuous_exp.comp
      (continuous_const.mul ((proj0.continuous.sub continuous_const).pow 2))
  have ht0_le : |t₀| ≤ |t₀| + 1 := by linarith
  have hB_nn : ∀ v : Ed(1), 0 ≤ B v := fun v ↦ (accelDom1D_bounds t₀ (v.ofLp 0) t₀ ht0_le).1
  have hB_int : Integrable (fun v : Ed(1) ↦ (1 + ‖v‖ ^ 3) * B v) volume := accelDom1D_integrable t₀
  have hc_vel : ContDiff ℝ 1 (fun v : Ed(1) ↦ accelGaussianDist x₀ v t₀) :=
    Real.contDiff_exp.comp (contDiff_const.mul ((proj0.contDiff.sub contDiff_const).pow 2))
  refine
    { vlasov_eq := fun v ↦ accelGaussian_vlasov_eq x₀ v t₀
      radius_pos := ⟨1, zero_lt_one, B, hB_nn, hB_int, ?_, ?_, ?_, ?_, ?_, ?_⟩
      contDiff_vel := hc_vel
      integrable_vel_moments := ?_
      integrable_vel_grad := ?_ }
  · exact fun t _ ↦ (hcont_f t).aestronglyMeasurable
  · exact fun _ _ ↦ (hcont_f t₀).aestronglyMeasurable
  · have hderiv_eq : (fun v : Ed(1) ↦ deriv (fun s ↦ accelGaussianDist x₀ v s) t₀) =
        fun v ↦ (v.ofLp 0 - t₀) * accelGaussianDist x₀ v t₀ :=
      funext fun v ↦ (hasDerivAt_accelGaussian_t x₀ v t₀).deriv
    rw [hderiv_eq]
    exact ((proj0.continuous.sub continuous_const).mul (hcont_f t₀)).aestronglyMeasurable
  · intro m
    have hzero : (fun v : Ed(1) ↦ fderiv ℝ (fun y ↦ accelGaussianDist y v t₀) x₀
        (EuclideanSpace.single m 1)) = fun _ ↦ 0 := by ext v; simp [accelGaussianDist]
    rw [hzero]
    exact aestronglyMeasurable_const
  · intro v t ht
    have hdt := hasDerivAt_accelGaussian_t x₀ v t
    rw [hdt.deriv]
    refine ⟨hdt, ?_⟩
    have ht_ball : |t - t₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp ht
    have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [abs_mul]
    dsimp only [accelGaussianDist]
    rw [abs_of_pos (Real.exp_pos _)]
    exact (accelDom1D_bounds t₀ (v.ofLp 0) t ht_abs).2.2
  · intro v y _
    refine ⟨differentiableAt_const _, ?_⟩
    have hf0 : fderiv ℝ (fun z ↦ accelGaussianDist z v t₀) y = 0 := by simp [accelGaussianDist]
    rw [hf0, norm_zero]
    exact hB_nn v
  · refine hB_int.mono' (((continuous_const.add (continuous_norm.pow 3)).mul
        (hcont_f t₀).abs).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [accelGaussianDist]
    rw [abs_of_pos (Real.exp_pos _)]
    exact (accelDom1D_bounds t₀ (v.ofLp 0) t₀ ht0_le).2.1
  · intro m
    have hm0 : m = 0 := Subsingleton.elim m 0
    subst hm0
    have hv_eq : ∀ v : Ed(1),
        fderiv ℝ (fun u ↦ accelGaussianDist x₀ u t₀) v (EuclideanSpace.single 0 1) =
          -(v.ofLp 0 - t₀) * accelGaussianDist x₀ v t₀ := fun v ↦ by
      rw [(hasFDerivAt_accelGaussian_v x₀ v t₀).fderiv]
      simp [mul_comm]
    refine (hB_int.const_mul 2).mono' ?_ ?_
    · simp_rw [hv_eq]
      exact ((continuous_const.add (continuous_norm.pow 2)).mul
        (((proj0.continuous.sub continuous_const).neg.mul (hcont_f t₀)).abs)).aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_of_nonneg (by positivity), hv_eq v, abs_mul, abs_neg]
      dsimp only [accelGaussianDist]
      rw [abs_of_pos (Real.exp_pos _)]
      have h12 : 1 + ‖v‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 3) := by
        rcases le_or_gt ‖v‖ 1 with h1 | h1
        · nlinarith [pow_nonneg (norm_nonneg v) 3, sq_nonneg (‖v‖ - 1)]
        · nlinarith [pow_nonneg (norm_nonneg v) 2]
      calc (1 + ‖v‖ ^ 2) * (|v.ofLp 0 - t₀| * Real.exp (-(1 / 2 : ℝ) * (v.ofLp 0 - t₀) ^ 2))
          ≤ (2 * (1 + ‖v‖ ^ 3)) * B v :=
            mul_le_mul h12 (accelDom1D_bounds t₀ (v.ofLp 0) t₀ ht0_le).2.2
              (by positivity) (by positivity)
        _ = 2 * ((1 + ‖v‖ ^ 3) * B v) := by ring

/-- Counterexample to the literal printed form $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q}
= 0$ in `algorithm.tex:44`: on the smooth exact Vlasov–Poisson solution
`accelGaussianDist` (where $\partial_t \mathbf{E} + \mathbf{J} \neq \mathbf{0}$),
$\partial_t e(0, 1) + \nabla_{\mathbf{x}} \cdot \mathbf{Q}(0, 1) = \sqrt{2\pi} \neq 0$. -/
theorem accelGaussian_local_energy_balance_ne_zero :
    deriv (fun t ↦ totalEnergyDensity 1 accelGaussianDist accelGaussianField 0 t) 1 +
        spatialDiv 1 (fun x ↦ energyFluxDensity 1 accelGaussianDist x 1) 0 =
        Real.sqrt (2 * Real.pi) ∧
      deriv (fun t ↦ totalEnergyDensity 1 accelGaussianDist accelGaussianField 0 t) 1 +
        spatialDiv 1 (fun x ↦ energyFluxDensity 1 accelGaussianDist x 1) 0 ≠ 0 := by
  have hbal := total_energy_balance_law
    (accelGaussian_isClassicalVlasovMomentPoint 0 1)
    (hasDerivAt_const 1 (EuclideanSpace.single 0 1))
  rw [hbal, zero_add, (accelGaussian_moments_eq 0 1).2.1]
  have hinner : ⟪accelGaussianField 0 1,
      (1 * Real.sqrt (2 * Real.pi)) • EuclideanSpace.single 0 (1 : ℝ)⟫ =
      Real.sqrt (2 * Real.pi) := by
    simp [accelGaussianField, inner_smul_right]
  rw [hinner]
  exact ⟨rfl, (Real.sqrt_pos.mpr (by positivity)).ne'⟩

end AcceleratingGaussianCounterexample

/-! ### 3. Forced 1D1V Vlasov–Poisson exact solution and sign-discrepancy witness -/

section ForcedVPBenchmark

/-- Analytical forced 1D1V Vlasov–Poisson distribution
$f(x, v, t) = (2 - \cos(2x - 2\pi t))\exp(-(4v - 1)^2 / 4)$ (`\label{ex:forced}`,
`numerical_energy.tex:23`). -/
def forcedVPDist (x v t : ℝ) : ℝ :=
  (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-(4 * v - 1) ^ 2 / 4)

/-- Analytical forcing source $\psi(x, v, t)$ (`numerical_energy.tex:17-18`). -/
def forcedVPSource (x v t : ℝ) : ℝ :=
  (((4 * Real.sqrt Real.pi + 2) * v - (2 * Real.pi + Real.sqrt Real.pi)) *
      Real.sin (2 * x - 2 * Real.pi * t) +
    Real.sqrt Real.pi * (1 / 4 - v) * Real.sin (4 * x - 4 * Real.pi * t)) *
    Real.exp (-(4 * v - 1) ^ 2 / 4)

/-- Electric field printed with a plus sign in `numerical_energy.tex:24`:
$E_{\mathrm{printed}}(x, t) = +\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$. -/
def forcedVPFieldPrinted (x t : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)

/-- Repaired exact electric field $E(x, t) = -\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$ satisfying
$E_x = \rho - \sqrt{\pi}$ (`numerical_energy.tex:13, 24`). -/
def forcedVPField (x t : ℝ) : ℝ :=
  -(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)

/-- Closed-form mass density $\rho(x, t) = \frac{\sqrt{\pi}}{2}(2 - \cos(2x - 2\pi t))$ of
`forcedVPDist`. -/
def forcedVPRho (x t : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 2) * (2 - Real.cos (2 * x - 2 * Real.pi * t))

/-- Closed-form current density $J(x, t) = \frac{\sqrt{\pi}}{8}(2 - \cos(2x - 2\pi t))$ of
`forcedVPDist`. -/
def forcedVPJ (x t : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 8) * (2 - Real.cos (2 * x - 2 * Real.pi * t))

/-- Closed-form momentum flux $\sigma(x, t) = \frac{3\sqrt{\pi}}{32}(2 - \cos(2x - 2\pi t))$ of
`forcedVPDist`. -/
def forcedVPSigma (x t : ℝ) : ℝ :=
  (3 * Real.sqrt Real.pi / 32) * (2 - Real.cos (2 * x - 2 * Real.pi * t))

/-- Closed-form kinetic energy density $\kappa(x, t) = \frac{3\sqrt{\pi}}{64}(2 - \cos(2x -
2\pi t))$ of `forcedVPDist`. -/
def forcedVPKappa (x t : ℝ) : ℝ :=
  (3 * Real.sqrt Real.pi / 64) * (2 - Real.cos (2 * x - 2 * Real.pi * t))

/-- Closed-form kinetic energy flux $Q(x, t) = \frac{7\sqrt{\pi}}{256}(2 - \cos(2x - 2\pi t))$ of
`forcedVPDist`. -/
def forcedVPQ (x t : ℝ) : ℝ :=
  (7 * Real.sqrt Real.pi / 256) * (2 - Real.cos (2 * x - 2 * Real.pi * t))

/-- Closed-form total energy density $e(x, t) = \kappa(x, t) + \frac{1}{2} E(x, t)^2$ of
`forcedVPDist` and `forcedVPField`. -/
def forcedVPTotalEnergy (x t : ℝ) : ℝ :=
  forcedVPKappa x t + (1 / 2 : ℝ) * forcedVPField x t ^ 2

/-- Exact Lebesgue velocity moment formulas for `forcedVPDist`. -/
theorem forcedVP_moments_eq (x t : ℝ) :
    (∫ v : ℝ, forcedVPDist x v t) = forcedVPRho x t ∧
      (∫ v : ℝ, v * forcedVPDist x v t) = forcedVPJ x t ∧
      (∫ v : ℝ, v ^ 2 * forcedVPDist x v t) = forcedVPSigma x t ∧
      (∫ v : ℝ, (1 / 2 : ℝ) * v ^ 2 * forcedVPDist x v t) = forcedVPKappa x t ∧
      (∫ v : ℝ, (1 / 2 : ℝ) * v ^ 3 * forcedVPDist x v t) = forcedVPQ x t := by
  have hm := shifted_gaussian_moments (by norm_num : (0 : ℝ) < 4) (1 / 4 : ℝ)
  have hexp_eq : ∀ v : ℝ, -(4 * v - 1) ^ 2 / 4 = -(4 : ℝ) * (v - 1 / 4) ^ 2 := fun v ↦ by ring
  have hsqrt4 : Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  set A := 2 - Real.cos (2 * x - 2 * Real.pi * t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : (fun v : ℝ ↦ forcedVPDist x v t) =
        fun v ↦ A * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2) := by
      ext v; simp [forcedVPDist, A, hexp_eq v]
    rw [hc, integral_const_mul, hm.1, hsqrt4, forcedVPRho]
    ring
  · have hc : (fun v : ℝ ↦ v * forcedVPDist x v t) =
        fun v ↦ A * (v * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) := by
      ext v; simp [forcedVPDist, A, hexp_eq v]; ring
    rw [hc, integral_const_mul, hm.2.1, hsqrt4, forcedVPJ]
    ring
  · have hc : (fun v : ℝ ↦ v ^ 2 * forcedVPDist x v t) =
        fun v ↦ A * (v ^ 2 * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) := by
      ext v; simp [forcedVPDist, A, hexp_eq v]; ring
    rw [hc, integral_const_mul, hm.2.2.1, hsqrt4, forcedVPSigma]
    ring
  · have hc : (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 * forcedVPDist x v t) =
        fun v ↦ ((1 / 2 : ℝ) * A) * (v ^ 2 * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) := by
      ext v; simp [forcedVPDist, A, hexp_eq v]; ring
    rw [hc, integral_const_mul, hm.2.2.1, hsqrt4, forcedVPKappa]
    ring
  · have hc : (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 3 * forcedVPDist x v t) =
        fun v ↦ ((1 / 2 : ℝ) * A) * (v ^ 3 * Real.exp (-(4 : ℝ) * (v - 1 / 4) ^ 2)) := by
      ext v; simp [forcedVPDist, A, hexp_eq v]; ring
    rw [hc, integral_const_mul, hm.2.2.2, hsqrt4, forcedVPQ]
    ring

private theorem hasDerivAt_phase_x (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y - 2 * Real.pi * t) 2 x :=
  (((hasDerivAt_id' x).const_mul 2).sub_const (2 * Real.pi * t)).congr_deriv (by ring)

private theorem hasDerivAt_phase_t (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * x - 2 * Real.pi * s) (-2 * Real.pi) t :=
  ((hasDerivAt_const t (2 * x)).sub
    ((hasDerivAt_id' t).const_mul (2 * Real.pi))).congr_deriv (by ring)

/-- Sign-discrepancy witness for `numerical_energy.tex:24`: at $(x, t) = (0, 0)$, the printed field
$E_{\mathrm{printed}}(x, t) = +\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$ has spatial derivative
$+\frac{\sqrt{\pi}}{2}$, whereas $\rho(0, 0) - \sqrt{\pi} = -\frac{\sqrt{\pi}}{2}$. -/
theorem forcedVP_printed_field_not_poisson :
    deriv (fun x ↦ forcedVPFieldPrinted x 0) 0 ≠
      (∫ v : ℝ, forcedVPDist 0 v 0) - Real.sqrt Real.pi := by
  have hd : HasDerivAt (fun x ↦ forcedVPFieldPrinted x 0) (Real.sqrt Real.pi / 2) 0 :=
    (((hasDerivAt_phase_x 0 0).sin).const_mul (Real.sqrt Real.pi / 4)).congr_deriv
      (by simp; ring)
  rw [hd.deriv, (forcedVP_moments_eq 0 0).1, forcedVPRho]
  simp only [mul_zero, sub_zero, Real.cos_zero]
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  linarith

/-- **Repaired Exact Forced Vlasov–Poisson Solution**: `forcedVPDist` and `forcedVPField` satisfy
both $E_x(x, t) = \rho(x, t) - \sqrt{\pi}$ and $\partial_t f + v f_x + E f_v = \psi(x, v, t)$
identically for all $(x, v, t) \in \mathbb{R}^3$. -/
theorem forcedVP_exact_solution :
    (∀ x t, deriv (fun y ↦ forcedVPField y t) x =
      (∫ v : ℝ, forcedVPDist x v t) - Real.sqrt Real.pi) ∧
    (∀ x v t, deriv (fun s ↦ forcedVPDist x v s) t +
      v * deriv (fun y ↦ forcedVPDist y v t) x +
      forcedVPField x t * deriv (fun u ↦ forcedVPDist x u t) v =
      forcedVPSource x v t) := by
  refine ⟨fun x t ↦ ?_, fun x v t ↦ ?_⟩
  · have hE : HasDerivAt (fun y ↦ forcedVPField y t)
        (-(Real.sqrt Real.pi / 2) * Real.cos (2 * x - 2 * Real.pi * t)) x :=
      (((hasDerivAt_phase_x x t).sin).const_mul (-(Real.sqrt Real.pi / 4))).congr_deriv (by ring)
    rw [hE.deriv, (forcedVP_moments_eq x t).1, forcedVPRho]
    ring
  · set θ := 2 * x - 2 * Real.pi * t
    set g := Real.exp (-(4 * v - 1) ^ 2 / 4)
    have hft : HasDerivAt (fun s ↦ forcedVPDist x v s)
        (-2 * Real.pi * Real.sin θ * g) t :=
      (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_phase_t x t).cos).mul_const g).congr_deriv
        (by dsimp [θ, g]; ring)
    have hfx : HasDerivAt (fun y ↦ forcedVPDist y v t) (2 * Real.sin θ * g) x :=
      (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_phase_x x t).cos).mul_const g).congr_deriv
        (by dsimp [θ, g]; ring)
    have hfv : HasDerivAt (fun u ↦ forcedVPDist x u t)
        ((2 - Real.cos θ) * (-2 * (4 * v - 1) * g)) v := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 4 * u - 1) 4 v :=
        (((hasDerivAt_id' v).const_mul 4).sub_const 1).congr_deriv (by ring)
      have h1 : HasDerivAt (fun u : ℝ ↦ -(4 * u - 1) ^ 2 / 4) (-2 * (4 * v - 1)) v :=
        ((hlin.pow 2).neg.div_const 4).congr_deriv (by ring)
      exact ((h1.exp).const_mul (2 - Real.cos θ)).congr_deriv (by dsimp [g]; ring)
    rw [hft.deriv, hfx.deriv, hfv.deriv]
    have h2θ : 4 * x - 4 * Real.pi * t = 2 * θ := by dsimp [θ]; ring
    simp only [forcedVPSource, forcedVPField, h2θ, Real.sin_two_mul]
    change -2 * Real.pi * Real.sin θ * g + v * (2 * Real.sin θ * g) +
      -(Real.sqrt Real.pi / 4) * Real.sin θ * ((2 - Real.cos θ) * (-2 * (4 * v - 1) * g)) =
      (((4 * Real.sqrt Real.pi + 2) * v - (2 * Real.pi + Real.sqrt Real.pi)) * Real.sin θ +
        Real.sqrt Real.pi * (1 / 4 - v) * (2 * Real.sin θ * Real.cos θ)) * g
    ring

/-- **Exact Forced Macroscopic System (`numerical_energy.tex:29-34`)**: with `forcedVPField`, the
exact moments $(\rho, J, \sigma, e, Q)$ satisfy all three forced macroscopic conservation/balance
laws printed in `numerical_energy.tex:29-34` identically. -/
theorem forcedVP_macroscopic_system (x t : ℝ) :
    let θ := 2 * x - 2 * Real.pi * t
    deriv (fun s ↦ forcedVPRho x s) t + deriv (fun y ↦ forcedVPJ y t) x =
        (Real.sqrt Real.pi / 4) * (1 - 4 * Real.pi) * Real.sin θ ∧
      deriv (fun s ↦ forcedVPJ x s) t + deriv (fun y ↦ forcedVPSigma y t) x =
        forcedVPRho x t * forcedVPField x t +
          (Real.sqrt Real.pi / 16) * (3 + 4 * Real.sqrt Real.pi - 4 * Real.pi) * Real.sin θ -
          (Real.pi / 16) * Real.sin (4 * x - 4 * Real.pi * t) ∧
      deriv (fun s ↦ forcedVPTotalEnergy x s) t + deriv (fun y ↦ forcedVPQ y t) x =
        (Real.sqrt Real.pi / 128) * (7 + 8 * Real.sqrt Real.pi - 12 * Real.pi) * Real.sin θ -
          (Real.pi / 64) * Real.sin (4 * x - 4 * Real.pi * t) +
          (Real.sqrt Real.pi / 8) * (2 - (1 - 4 * Real.pi) * Real.cos θ) * forcedVPField x t := by
  intro θ
  have hAt : ∀ c : ℝ, HasDerivAt (fun s ↦ c * (2 - Real.cos (2 * x - 2 * Real.pi * s)))
      (c * (-2 * Real.pi * Real.sin θ)) t := fun c ↦
    (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_phase_t x t).cos).const_mul c).congr_deriv
      (by dsimp [θ]; ring)
  have hAx : ∀ c : ℝ, HasDerivAt (fun y ↦ c * (2 - Real.cos (2 * y - 2 * Real.pi * t)))
      (c * (2 * Real.sin θ)) x := fun c ↦
    (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_phase_x x t).cos).const_mul c).congr_deriv
      (by dsimp [θ]; ring)
  have hpi_eq : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have h2θ : 4 * x - 4 * Real.pi * t = 2 * θ := by dsimp [θ]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [forcedVPRho, forcedVPJ]
    rw [(hAt (Real.sqrt Real.pi / 2)).deriv, (hAx (Real.sqrt Real.pi / 8)).deriv]
    ring
  · simp only [forcedVPJ, forcedVPSigma]
    rw [(hAt (Real.sqrt Real.pi / 8)).deriv, (hAx (3 * Real.sqrt Real.pi / 32)).deriv,
      forcedVPRho, forcedVPField, h2θ, Real.sin_two_mul]
    change (Real.sqrt Real.pi / 8) * (-2 * Real.pi * Real.sin θ) +
        (3 * Real.sqrt Real.pi / 32) * (2 * Real.sin θ) =
      ((Real.sqrt Real.pi / 2) * (2 - Real.cos θ)) * (-(Real.sqrt Real.pi / 4) * Real.sin θ) +
        (Real.sqrt Real.pi / 16) * (3 + 4 * Real.sqrt Real.pi - 4 * Real.pi) * Real.sin θ -
        (Real.pi / 16) * (2 * Real.sin θ * Real.cos θ)
    generalize Real.sin θ = S, Real.cos θ = C
    generalize hP : Real.sqrt Real.pi = P
    have hpi_P : Real.pi = P ^ 2 := by rw [← hP]; exact hpi_eq
    rw [hpi_P]
    ring
  · have hEt : HasDerivAt (fun s ↦ forcedVPField x s)
        ((Real.pi * Real.sqrt Real.pi / 2) * Real.cos θ) t :=
      (((hasDerivAt_phase_t x t).sin).const_mul (-(Real.sqrt Real.pi / 4))).congr_deriv
        (by dsimp [θ]; ring)
    have he_t : HasDerivAt (fun s ↦ forcedVPTotalEnergy x s)
        ((3 * Real.sqrt Real.pi / 64) * (-2 * Real.pi * Real.sin θ) +
          forcedVPField x t * ((Real.pi * Real.sqrt Real.pi / 2) * Real.cos θ)) t := by
      have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * forcedVPField x s ^ 2)
          (forcedVPField x t * ((Real.pi * Real.sqrt Real.pi / 2) * Real.cos θ)) t :=
        ((hEt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact (hAt (3 * Real.sqrt Real.pi / 64)).add hsq
    simp only [forcedVPQ]
    rw [he_t.deriv, (hAx (7 * Real.sqrt Real.pi / 256)).deriv, h2θ, Real.sin_two_mul,
      forcedVPField]
    change (3 * Real.sqrt Real.pi / 64) * (-2 * Real.pi * Real.sin θ) +
        (-(Real.sqrt Real.pi / 4) * Real.sin θ) * ((Real.pi * Real.sqrt Real.pi / 2) * Real.cos θ) +
        (7 * Real.sqrt Real.pi / 256) * (2 * Real.sin θ) =
      (Real.sqrt Real.pi / 128) * (7 + 8 * Real.sqrt Real.pi - 12 * Real.pi) * Real.sin θ -
        (Real.pi / 64) * (2 * Real.sin θ * Real.cos θ) +
        (Real.sqrt Real.pi / 8) * (2 - (1 - 4 * Real.pi) * Real.cos θ) *
          (-(Real.sqrt Real.pi / 4) * Real.sin θ)
    generalize Real.sin θ = S, Real.cos θ = C
    generalize hP : Real.sqrt Real.pi = P
    have hpi_P : Real.pi = P ^ 2 := by rw [← hP]; exact hpi_eq
    rw [hpi_P]
    ring

private theorem integral_cos_periodic_even {k : ℕ} (hk : k ≠ 0) (φ : ℝ) :
    (∫ x in (-Real.pi)..Real.pi, Real.cos ((2 * (k : ℝ)) * x + φ)) = 0 := by
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hk)
  let F : ℝ → ℝ := fun x ↦ Real.sin ((2 * (k : ℝ)) * x + φ) / (2 * (k : ℝ))
  have hF : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Real.cos ((2 * (k : ℝ)) * x + φ)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ (2 * (k : ℝ)) * y + φ) (2 * (k : ℝ)) x :=
      (((hasDerivAt_id' x).const_mul (2 * (k : ℝ))).add_const φ).congr_deriv (by ring)
    exact ((hlin.sin).div_const (2 * (k : ℝ))).congr_deriv (by field_simp [hk_ne])
  have hint : IntervalIntegrable (fun x ↦ Real.cos ((2 * (k : ℝ)) * x + φ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hper : Real.sin ((2 * (k : ℝ)) * Real.pi + φ) =
      Real.sin ((2 * (k : ℝ)) * (-Real.pi) + φ) := by
    have hshift : (2 * (k : ℝ)) * Real.pi + φ =
        ((2 * (k : ℝ)) * (-Real.pi) + φ) + ((2 * k : ℕ) : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hshift, Real.sin_add_int_mul_two_pi]
  dsimp [F]
  rw [hper, sub_self]

/-- **Periodic Conservation of Total Mass, Total Momentum, and Total Energy** for the analytical
forced Vlasov–Poisson solution on $x \in [-\pi, \pi]$ (`numerical_energy.tex:35`): all three
spatial integrals are strictly independent of time $t$. -/
theorem forcedVP_periodic_invariants (t : ℝ) :
    (∫ x in (-Real.pi)..Real.pi, forcedVPRho x t) = 2 * Real.pi * Real.sqrt Real.pi ∧
      (∫ x in (-Real.pi)..Real.pi, forcedVPJ x t) = (Real.pi * Real.sqrt Real.pi) / 2 ∧
      (∫ x in (-Real.pi)..Real.pi, forcedVPTotalEnergy x t) =
        (3 * Real.pi * Real.sqrt Real.pi) / 16 + Real.pi ^ 2 / 32 := by
  have hcos1 : (∫ x in (-Real.pi)..Real.pi, Real.cos (2 * x - 2 * Real.pi * t)) = 0 := by
    simpa [sub_eq_add_neg] using integral_cos_periodic_even (k := 1) one_ne_zero (-2 * Real.pi * t)
  have hA_int : (∫ x in (-Real.pi)..Real.pi, (2 - Real.cos (2 * x - 2 * Real.pi * t))) =
      4 * Real.pi := by
    have hi : IntervalIntegrable (fun x ↦ Real.cos (2 * x - 2 * Real.pi * t))
        volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi, hcos1,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [forcedVPRho, intervalIntegral.integral_const_mul, hA_int]
    ring
  · simp only [forcedVPJ, intervalIntegral.integral_const_mul, hA_int]
    ring
  · have hE2 : ∀ x : ℝ, (1 / 2 : ℝ) * forcedVPField x t ^ 2 =
        (Real.pi / 64) * (1 - Real.cos ((2 * (2 : ℝ)) * x + (-4 * Real.pi * t))) := by
      intro x
      have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      have hsin2 : Real.sin (2 * x - 2 * Real.pi * t) ^ 2 =
          (1 - Real.cos (2 * (2 * x - 2 * Real.pi * t))) / 2 := by
        rw [Real.cos_two_mul, Real.sin_sq]
        ring
      have harg : 2 * (2 * x - 2 * Real.pi * t) = (2 * (2 : ℝ)) * x + (-4 * Real.pi * t) := by
        ring
      dsimp [forcedVPField]
      calc (1 / 2 : ℝ) * (-(Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)) ^ 2
          = (Real.sqrt Real.pi ^ 2 / 32) * Real.sin (2 * x - 2 * Real.pi * t) ^ 2 := by ring
        _ = (Real.pi / 64) * (1 - Real.cos ((2 * (2 : ℝ)) * x + (-4 * Real.pi * t))) := by
            rw [hsp, hsin2, harg]
            ring
    have hk_int : IntervalIntegrable (fun x ↦ forcedVPKappa x t) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const)))).intervalIntegrable _ _
    have he_int : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * forcedVPField x t ^ 2)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).pow 2)).intervalIntegrable _ _
    change (∫ x in (-Real.pi)..Real.pi,
      (forcedVPKappa x t + (1 / 2 : ℝ) * forcedVPField x t ^ 2)) = _
    rw [intervalIntegral.integral_add hk_int he_int]
    have hkap_val : (∫ x in (-Real.pi)..Real.pi, forcedVPKappa x t) =
        (3 * Real.pi * Real.sqrt Real.pi) / 16 := by
      simp only [forcedVPKappa, intervalIntegral.integral_const_mul, hA_int]
      ring
    have hcos2_int : IntervalIntegrable
        (fun x ↦ Real.cos ((2 * (2 : ℝ)) * x + (-4 * Real.pi * t)))
        volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id').add continuous_const)).intervalIntegrable _ _
    have hcos2 :
        (∫ x in (-Real.pi)..Real.pi, Real.cos ((2 * (2 : ℝ)) * x + (-4 * Real.pi * t))) = 0 := by
      simpa using integral_cos_periodic_even (k := 2) two_ne_zero (-4 * Real.pi * t)
    have he2_val : (∫ x in (-Real.pi)..Real.pi, (1 / 2 : ℝ) * forcedVPField x t ^ 2) =
        Real.pi ^ 2 / 32 := by
      simp_rw [hE2]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const hcos2_int, hcos2,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hkap_val, he2_val]

private theorem svdTruncate_rank_le_self {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (ε : ℝ) (M : Matrix ιx (Fin Nv) ℝ) :
    (svdTruncate ε M).rank ≤ M.rank := by
  let A := Matrix.toEuclideanLin M
  let b := A.rightSingularBasis
  have htoLin : ∀ (K : Matrix ιx (Fin Nv) ℝ) (z : Fin Nv → ℝ),
      (Matrix.toEuclideanLin K (WithLp.toLp 2 z)).ofLp = K *ᵥ z := fun _ _ ↦ rfl
  have hle : LinearMap.range (svdTruncate ε M).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨z, rfl⟩
    let y : Ed(Nv) := ∑ k : Fin (Module.finrank ℝ Ed(Nv)),
      if ε < A.singularValues k then ⟪b k, WithLp.toLp 2 z⟫ • b k else 0
    refine ⟨y.ofLp, ?_⟩
    have h1 : svdTruncateLin ε A (WithLp.toLp 2 z) = A y := by
      rw [svdTruncateLin_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [b]
    have h2 : (Matrix.toEuclideanLin (svdTruncate ε M) (WithLp.toLp 2 z)).ofLp =
        (A y).ofLp := by
      rw [svdTruncate_def, LinearEquiv.apply_symm_apply, h1]
    change M *ᵥ y.ofLp = svdTruncate ε M *ᵥ z
    rw [← htoLin (svdTruncate ε M) z, h2]
    rfl
  exact Submodule.finrank_mono hle

private theorem vecMulVec_rank_le_one {ιx : Type*} {Nv : ℕ}
    (a : ιx → ℝ) (g : Fin Nv → ℝ) :
    (Matrix.vecMulVec a g).rank ≤ 1 := by
  have hle : LinearMap.range (Matrix.vecMulVec a g).mulVecLin ≤ Submodule.span ℝ {a} := by
    rintro _ ⟨x, rfl⟩
    have hmv : (Matrix.vecMulVec a g).mulVecLin x = (dotProduct g x) • a := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card ({a} : Set (ιx → ℝ)))

/-- **Rank-Four LoMaC Bound on Separable Distributions**: for ANY rank-$1$ outer-product kinetic
distribution $\mathbf{F} = \mathbf{a} \otimes \mathbf{g}$, its remainder $\mathbf{F} -
\mathbf{f}_1(\mathbf{F})$ is also rank $\le 1$, so `lomacTruncate1D` has matrix rank $\le 4$ for
all thresholds $\varepsilon \in \mathbb{R}$ and all macroscopic target densities
$(\boldsymbol{\rho}^M, \mathbf{J}^M, \boldsymbol{\kappa}^M)$ (explaining the rank-$4$ invariant
observed in `numerical_energy.tex:35`). -/
theorem lomacTruncate1D_rank_le_four_of_vecMulVec {ιx : Type*} [Fintype ιx]
    {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ)
    (ρM JM κM a : ιx → ℝ) (g : Fin Nv → ℝ) :
    (lomacTruncate1D hv w v ε ρM JM κM (Matrix.vecMulVec a g)).rank ≤ 4 := by
  set F := Matrix.vecMulVec a g
  set f1 := f1RankThree1D hv w v (discreteRho1D hv F) (discreteJ1D hv v F) (discreteKappa1D hv v F)
  set M2 : Matrix ιx (Fin Nv) ℝ := Matrix.of fun i j ↦ (F - f1) i j / Real.sqrt (w j)
  let r0 : ℝ := velInner hv g 1
  let j0 : ℝ := velInner hv g v
  let k0 : ℝ := velInner hv g (fun j ↦ (1 / 2 : ℝ) * v j ^ 2)
  let c := orthogConst1D hv w v
  let n1 := velWeightedNormSq hv w 1
  let n2 := velWeightedNormSq hv w v
  let n3 := velWeightedNormSq hv w (fun j ↦ v j ^ 2 - c)
  let g1 : Fin Nv → ℝ := fun j ↦
    w j * ((r0 / n1) + (j0 / n2) * v j + (2 * (k0 - (c / 2) * r0) / n3) * (v j ^ 2 - c))
  have hF_mom : ∀ i : ιx,
      discreteRho1D hv F i = a i * r0 ∧
      discreteJ1D hv v F i = a i * j0 ∧
      discreteKappa1D hv v F i = a i * k0 := fun i ↦ by
    have hrow : F i = a i • g := by ext j; simp [F, Matrix.vecMulVec_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [discreteRho1D_def, hrow, velInner_smul_left]
    · rw [discreteJ1D_def, hrow, velInner_smul_left]
    · rw [discreteKappa1D_def, hrow, velInner_smul_left]
  have hM2_eq : M2 = Matrix.vecMulVec a (fun j ↦ (g j - g1 j) / Real.sqrt (w j)) := by
    ext i j
    obtain ⟨hr, hj, hk⟩ := hF_mom i
    have hf1_ij : f1 i j = a i * g1 j := by
      dsimp only [f1]
      rw [f1RankThree1D_def]
      simp only [Matrix.of_apply, hr, hj, hk, g1, c, n1, n2, n3]
      ring
    simp only [M2, Matrix.of_apply, Matrix.sub_apply, hf1_ij, F, Matrix.vecMulVec_apply]
    ring
  have hdiag : weightedSVDTruncate1D w ε (F - f1) =
      svdTruncate ε M2 * Matrix.diagonal (fun j ↦ Real.sqrt (w j)) := by
    ext i j
    simp [weightedSVDTruncate1D_def, M2, Matrix.mul_diagonal, mul_comm]
  have hadd_rank : (lomacTruncate1D hv w v ε ρM JM κM F).rank ≤
      (f1RankThree1D hv w v ρM JM κM).rank + (weightedSVDTruncate1D w ε (F - f1)).rank := by
    have hle : LinearMap.range (lomacTruncate1D hv w v ε ρM JM κM F).mulVecLin ≤
        LinearMap.range (f1RankThree1D hv w v ρM JM κM).mulVecLin +
          LinearMap.range (weightedSVDTruncate1D w ε (F - f1)).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [lomacTruncate1D_def]
      change (f1RankThree1D hv w v ρM JM κM + weightedSVDTruncate1D w ε (F - f1)) *ᵥ x ∈ _
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  calc (lomacTruncate1D hv w v ε ρM JM κM F).rank
      ≤ 3 + (svdTruncate ε M2).rank := by
        refine hadd_rank.trans (Nat.add_le_add (f1RankThree1D_rank_le_three hv w v ρM JM κM) ?_)
        rw [hdiag]
        exact Matrix.rank_mul_le_left _ _
    _ ≤ 3 + M2.rank := Nat.add_le_add_left (svdTruncate_rank_le_self ε M2) 3
    _ ≤ 3 + 1 := by
        rw [hM2_eq]
        exact Nat.add_le_add_left (vecMulVec_rank_le_one a _) 3
    _ = 4 := rfl

/-- Any spatial-velocity grid sampling of `forcedVPDist` at time $t$ has matrix rank $\le 1$, and
its LoMaC conservative truncation has matrix rank $\le 4$ for every threshold $\varepsilon$. -/
theorem forcedVP_lomacTruncate_rank_le_four {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ) (ρM JM κM xGrid : ιx → ℝ) (t : ℝ) :
    let F : Matrix ιx (Fin Nv) ℝ := Matrix.of fun i j ↦ forcedVPDist (xGrid i) (v j) t
    F.rank ≤ 1 ∧ (lomacTruncate1D hv w v ε ρM JM κM F).rank ≤ 4 := by
  intro F
  have hF : F = Matrix.vecMulVec (fun i ↦ 2 - Real.cos (2 * xGrid i - 2 * Real.pi * t))
      (fun j ↦ Real.exp (-(4 * v j - 1) ^ 2 / 4)) := by
    ext i j
    rfl
  rw [hF]
  exact ⟨vecMulVec_rank_le_one _ _,
    lomacTruncate1D_rank_le_four_of_vecMulVec hv w v ε ρM JM κM _ _⟩

end ForcedVPBenchmark

/-! ### 4. 1D1V and 2D2V benchmark initial distributions -/

section BenchmarkInitialDistributions

/-- 1D1V Landau damping initial distribution (`\label{eq:landau1d}`, `numerical_energy.tex:68, 87`):
$f_0(x, v) = \frac{1}{\sqrt{2\pi}}(1 + \alpha \cos(kx))\exp(-v^2 / 2)$ (covering weak Landau
damping $\alpha = 0.01, k = 0.5$ and strong Landau damping $\alpha = 0.5, k = 0.5$). -/
def landau1DInit (α k x v : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * (1 + α * Real.cos (k * x)) * Real.exp (-v ^ 2 / 2)

/-- Strict positivity, exact initial mass density $1 + \alpha \cos(kx)$, and zero initial momentum
density of `landau1DInit` when $|\alpha| < 1$. -/
theorem landau1DInit_properties {α : ℝ} (hα : |α| < 1) (k x : ℝ) :
    (∀ v : ℝ, 0 < landau1DInit α k x v) ∧
      (∫ v : ℝ, landau1DInit α k x v) = 1 + α * Real.cos (k * x) ∧
      (∫ v : ℝ, v * landau1DInit α k x v) = 0 := by
  have h1pos : 0 < 1 + α * Real.cos (k * x) := by
    have habs : |α * Real.cos (k * x)| ≤ |α| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg α) (Real.abs_cos_le_one _)
    linarith [neg_abs_le (α * Real.cos (k * x))]
  have hsp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg0 : (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · exact mul_pos (mul_pos (by positivity) h1pos) (Real.exp_pos _)
  · have hc : (fun v : ℝ ↦ landau1DInit α k x v) =
        fun v ↦ ((1 / Real.sqrt (2 * Real.pi)) * (1 + α * Real.cos (k * x))) *
          Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
      ext v
      simp only [landau1DInit, show -v ^ 2 / 2 = -(1 / 2 : ℝ) * v ^ 2 by ring]
    rw [hc, integral_const_mul, hg0]
    field_simp [hsp_ne]
  · have hc : (fun v : ℝ ↦ v * landau1DInit α k x v) =
        fun v ↦ ((1 / Real.sqrt (2 * Real.pi)) * (1 + α * Real.cos (k * x))) *
          (v * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := by
      ext v
      simp only [landau1DInit, show -v ^ 2 / 2 = -(1 / 2 : ℝ) * v ^ 2 by ring]
      ring
    rw [hc, integral_const_mul, integral_centered_gaussian_1, mul_zero]

/-- 1D1V bump-on-tail initial distribution (`\label{eq:bump1d}`, `numerical_energy.tex:108`):
$f_0(x, v) = (1 + \alpha \cos(kx))\left(n_p \exp(-v^2 / 2) +
n_b \exp(-(v - u)^2 / (2 v_t))\right)$. -/
def bumpOnTail1DInit (α k np nb u vt x v : ℝ) : ℝ :=
  (1 + α * Real.cos (k * x)) *
    (np * Real.exp (-v ^ 2 / 2) + nb * Real.exp (-(v - u) ^ 2 / (2 * vt)))

/-- Non-Maxwellian symmetric Gaussian velocity weight $w(v) = \exp(-v^2 / 3)$ used for the
bump-on-tail benchmark (`numerical_energy.tex:110`). -/
def bumpOnTailWeight (v : ℝ) : ℝ :=
  Real.exp (-v ^ 2 / 3)

/-- Strict positivity and exact initial mass and drift-momentum densities of `bumpOnTail1DInit`. -/
theorem bumpOnTail1DInit_moments {α np nb vt : ℝ}
    (hα : |α| < 1) (hnp : 0 < np) (hnb : 0 < nb) (hvt : 0 < vt) (u k x : ℝ) :
    (∀ v : ℝ, 0 < bumpOnTail1DInit α k np nb u vt x v) ∧
      (∫ v : ℝ, bumpOnTail1DInit α k np nb u vt x v) =
        (1 + α * Real.cos (k * x)) *
          (np * Real.sqrt (2 * Real.pi) + nb * Real.sqrt (2 * Real.pi * vt)) ∧
      (∫ v : ℝ, v * bumpOnTail1DInit α k np nb u vt x v) =
        (1 + α * Real.cos (k * x)) * (nb * u * Real.sqrt (2 * Real.pi * vt)) := by
  have h1pos : 0 < 1 + α * Real.cos (k * x) := by
    have habs : |α * Real.cos (k * x)| ≤ |α| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg α) (Real.abs_cos_le_one _)
    linarith [neg_abs_le (α * Real.cos (k * x))]
  have hb_vt : 0 < 1 / (2 * vt) := by positivity
  have hm_vt := shifted_gaussian_moments hb_vt u
  have hpi_vt : Real.pi / (1 / (2 * vt)) = 2 * Real.pi * vt := by
    have hvt_ne : vt ≠ 0 := hvt.ne'
    field_simp [hvt_ne]
  have hm0_p : (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hi0_p : Integrable (fun v : ℝ ↦ np * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul np
  have hi0_b : Integrable (fun v : ℝ ↦ nb * Real.exp (-(1 / (2 * vt)) * (v - u) ^ 2)) volume := by
    simpa using (integrable_shifted_gaussian_pow hb_vt u 0).const_mul nb
  have hi1_p : Integrable (fun v : ℝ ↦ np * (v * Real.exp (-(1 / 2 : ℝ) * v ^ 2))) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) 1).congr
      (Filter.Eventually.of_forall fun v ↦ by simp only [pow_one])).const_mul np
  have hi1_b : Integrable
      (fun v : ℝ ↦ nb * (v * Real.exp (-(1 / (2 * vt)) * (v - u) ^ 2))) volume := by
    simpa using (integrable_shifted_gaussian_pow hb_vt u 1).const_mul nb
  have hexp1 : ∀ v : ℝ, -v ^ 2 / 2 = -(1 / 2 : ℝ) * v ^ 2 := fun v ↦ by ring
  have hexp2 : ∀ v : ℝ, -(v - u) ^ 2 / (2 * vt) = -(1 / (2 * vt)) * (v - u) ^ 2 := fun v ↦ by ring
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · exact mul_pos h1pos (add_pos (mul_pos hnp (Real.exp_pos _)) (mul_pos hnb (Real.exp_pos _)))
  · have hc : (fun v : ℝ ↦ bumpOnTail1DInit α k np nb u vt x v) =
        fun v ↦ (1 + α * Real.cos (k * x)) *
          (np * Real.exp (-(1 / 2 : ℝ) * v ^ 2) +
            nb * Real.exp (-(1 / (2 * vt)) * (v - u) ^ 2)) := by
      ext v; simp only [bumpOnTail1DInit, hexp1 v, hexp2 v]
    rw [hc, integral_const_mul,
      show (∫ v : ℝ, (np * Real.exp (-(1 / 2 : ℝ) * v ^ 2) +
        nb * Real.exp (-(1 / (2 * vt)) * (v - u) ^ 2))) = _ from integral_add hi0_p hi0_b,
      integral_const_mul, integral_const_mul, hm0_p, hm_vt.1, hpi_vt]
  · have hc : (fun v : ℝ ↦ v * bumpOnTail1DInit α k np nb u vt x v) =
        fun v ↦ (1 + α * Real.cos (k * x)) *
          (np * (v * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) +
            nb * (v * Real.exp (-(1 / (2 * vt)) * (v - u) ^ 2))) := by
      ext v; simp only [bumpOnTail1DInit, hexp1 v, hexp2 v]; ring
    rw [hc, integral_const_mul,
      show (∫ v : ℝ, (np * (v * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) +
        nb * (v * Real.exp (-(1 / (2 * vt)) * (v - u) ^ 2)))) = _ from integral_add hi1_p hi1_b,
      integral_const_mul, integral_const_mul, integral_centered_gaussian_1, hm_vt.2.1, hpi_vt]
    ring

/-- 2D2V weak Landau damping initial distribution (`\label{eq:weak}`, `numerical_energy.tex:145`):
$f_0(x_1, x_2, v_1, v_2) = \frac{1}{2\pi}(1 + \alpha(\cos(kx_1) + \cos(kx_2)))
\exp(-(v_1^2 + v_2^2)/2)$. -/
def landau2DInit (α k x1 x2 v1 v2 : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + α * (Real.cos (k * x1) + Real.cos (k * x2))) *
    Real.exp (-(v1 ^ 2 + v2 ^ 2) / 2)

/-- Rank-$(1, 1, 1, 1)$ `HTTensor2D2V` representation of `landau2DInit` on any 2D spatial and 1D
velocity grids. -/
def landau2DInitHT {ιx : Type*} {Nv1 Nv2 : ℕ} (α k : ℝ)
    (x1Grid x2Grid : ιx → ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) :
    HTTensor2D2V ιx Nv1 Nv2 1 1 1 1 where
  frame12 _ ix := (1 / (2 * Real.pi)) *
    (1 + α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)))
  frame3 _ j1 := Real.exp (-v1 j1 ^ 2 / 2)
  frame4 _ j2 := Real.exp (-v2 j2 ^ 2 / 2)
  transfer34 _ _ _ := 1
  transferRoot _ _ := 1

/-- `landau2DInitHT` evaluates identically to `landau2DInit` at every grid point and satisfies
strict positivity for $2|\alpha| < 1$. -/
theorem landau2DInit_htTensor_eval {ιx : Type*} {Nv1 Nv2 : ℕ} {α : ℝ} (hα : 2 * |α| < 1)
    (k : ℝ) (x1Grid x2Grid : ιx → ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (ix : ιx) (j1 : Fin Nv1) (j2 : Fin Nv2) :
    (landau2DInitHT α k x1Grid x2Grid v1 v2).eval ix j1 j2 =
        landau2DInit α k (x1Grid ix) (x2Grid ix) (v1 j1) (v2 j2) ∧
      0 < landau2DInit α k (x1Grid ix) (x2Grid ix) (v1 j1) (v2 j2) := by
  refine ⟨?_, ?_⟩
  · simp only [HTTensor2D2V.eval_apply, HTTensor2D2V.velFrame34_apply, landau2DInitHT,
      landau2DInit, Fin.sum_univ_one, one_mul, ← Real.exp_add]
    congr 2
    ring
  · have hsum_abs : |α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix))| ≤ 2 * |α| := by
      rw [abs_mul]
      calc |α| * |Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)|
          ≤ |α| * (|Real.cos (k * x1Grid ix)| + |Real.cos (k * x2Grid ix)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg α)
        _ ≤ |α| * (1 + 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)) (abs_nonneg α)
        _ = 2 * |α| := by ring
    have hpos : 0 < 1 + α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)) := by
      linarith [neg_abs_le (α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)))]
    exact mul_pos (mul_pos (by positivity) hpos) (Real.exp_pos _)

/-- 2D2V two-stream instability initial distribution (`\label{eq:two2d}`,
`numerical_energy.tex:171`):
$f_0(x_1, x_2, v_1, v_2) = \frac{1}{8\pi}(1 + \alpha(\cos(kx_1) + \cos(kx_2)))
\prod_{m=1}^2 (\exp(-(v_m - v_0)^2/2) + \exp(-(v_m + v_0)^2/2))$. -/
def twoStream2DInit (α k v0 x1 x2 v1 v2 : ℝ) : ℝ :=
  (1 / (8 * Real.pi)) * (1 + α * (Real.cos (k * x1) + Real.cos (k * x2))) *
    (Real.exp (-(v1 - v0) ^ 2 / 2) + Real.exp (-(v1 + v0) ^ 2 / 2)) *
    (Real.exp (-(v2 - v0) ^ 2 / 2) + Real.exp (-(v2 + v0) ^ 2 / 2))

/-- Rank-$(1, 1, 1, 1)$ `HTTensor2D2V` representation of `twoStream2DInit`. -/
def twoStream2DInitHT {ιx : Type*} {Nv1 Nv2 : ℕ} (α k v0 : ℝ)
    (x1Grid x2Grid : ιx → ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) :
    HTTensor2D2V ιx Nv1 Nv2 1 1 1 1 where
  frame12 _ ix := (1 / (8 * Real.pi)) *
    (1 + α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)))
  frame3 _ j1 := Real.exp (-(v1 j1 - v0) ^ 2 / 2) + Real.exp (-(v1 j1 + v0) ^ 2 / 2)
  frame4 _ j2 := Real.exp (-(v2 j2 - v0) ^ 2 / 2) + Real.exp (-(v2 j2 + v0) ^ 2 / 2)
  transfer34 _ _ _ := 1
  transferRoot _ _ := 1

/-- `twoStream2DInitHT` evaluates identically to `twoStream2DInit`, is strictly positive for
$2|\alpha| < 1$, and is even in both velocity arguments $(v_1, v_2)$. -/
theorem twoStream2DInit_htTensor_eval {ιx : Type*} {Nv1 Nv2 : ℕ} {α : ℝ} (hα : 2 * |α| < 1)
    (k v0 : ℝ) (x1Grid x2Grid : ιx → ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (ix : ιx) (j1 : Fin Nv1) (j2 : Fin Nv2) :
    (twoStream2DInitHT α k v0 x1Grid x2Grid v1 v2).eval ix j1 j2 =
        twoStream2DInit α k v0 (x1Grid ix) (x2Grid ix) (v1 j1) (v2 j2) ∧
      0 < twoStream2DInit α k v0 (x1Grid ix) (x2Grid ix) (v1 j1) (v2 j2) ∧
      twoStream2DInit α k v0 (x1Grid ix) (x2Grid ix) (-v1 j1) (-v2 j2) =
        twoStream2DInit α k v0 (x1Grid ix) (x2Grid ix) (v1 j1) (v2 j2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [HTTensor2D2V.eval_apply, HTTensor2D2V.velFrame34_apply, twoStream2DInitHT,
      twoStream2DInit, Fin.sum_univ_one]
    ring
  · have hsum_abs : |α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix))| ≤ 2 * |α| := by
      rw [abs_mul]
      calc |α| * |Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)|
          ≤ |α| * (|Real.cos (k * x1Grid ix)| + |Real.cos (k * x2Grid ix)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg α)
        _ ≤ |α| * (1 + 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)) (abs_nonneg α)
        _ = 2 * |α| := by ring
    have hpos : 0 < 1 + α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)) := by
      linarith [neg_abs_le (α * (Real.cos (k * x1Grid ix) + Real.cos (k * x2Grid ix)))]
    exact mul_pos (mul_pos (mul_pos (by positivity) hpos)
      (add_pos (Real.exp_pos _) (Real.exp_pos _)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  · dsimp [twoStream2DInit]
    have he1 : (-v1 j1 - v0) ^ 2 = (v1 j1 + v0) ^ 2 := by ring
    have he2 : (-v1 j1 + v0) ^ 2 = (v1 j1 - v0) ^ 2 := by ring
    have he3 : (-v2 j2 - v0) ^ 2 = (v2 j2 + v0) ^ 2 := by ring
    have he4 : (-v2 j2 + v0) ^ 2 = (v2 j2 - v0) ^ 2 := by ring
    rw [he1, he2, he3, he4]
    ring

end BenchmarkInitialDistributions

end Papers.arxiv_2207_00518

end
