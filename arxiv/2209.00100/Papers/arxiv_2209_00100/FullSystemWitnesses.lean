module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemMassBounds
public import Papers.arxiv_2209_00100.HopfColeBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_00100.ClassicalExistence
import Papers.arxiv_2209_00100.ClassicalUniqueness
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Witnesses and Case-1 Counterexamples for the Full Reaction-Diffusion System

Concrete non-degenerate intended-domain witnesses and Case-1 counterexamples for Section 3
(`arXiv:2209.00100`, lines 269--453) of Jabin and Perthame, *"Collective motion driven by
nutrient consumption"*:

- `exists_fullInitAssump_not_isBranchC2Assump`: Case-1 counterexample refuting
  `\eqref{assumption1} \Rightarrow \eqref{assumptionweps}` (`.tex:291`), showing that
  $C^2$ initial data $v_0(x) = \exp(x / \sqrt{1 + x^2})$ crossing $\mu = 1$ at $x = 0$
  satisfies `IsFullInitAssump` while its left conjugate branch $w_{-,\varepsilon}^0$ has a
  corner at $x = 0$ and fails `IsBranchC2Assump`.
- `exists_assumption4_witness`: non-degenerate joint witness with non-constant initial data
  inhabiting `IsFullInitAssump`, `IsBranchC2Assump`, `IsAssumption4`, and `IsClassicalFullSol`.
- `exists_eps_integral_u_space_witness`: non-degenerate joint witness with non-constant initial
  data inhabiting `IsFullInitAssump`, $\max(v_0 - \mu, 0) \in L^1(\mathbb{R})$ with integral
  $\le C_0$, and `IsClassicalFullSol` (`IsClassicalFullSol.eps_integral_u_space_le`).
- `exists_counterexample_lemma3_positive_w`: Case-1 counterexample refuting the printed sign
  $0 < C \le w_\varepsilon(t, x)$ in Lemma 3 (`\label{lm:wbd}`, `.tex:341`) when $v_0 < 1$.
- `exists_counterexample_global_eps_integral_u_unbounded`: Case-1 counterexample refuting literal
  global-in-$\mathbb{R}$ `\eqref{bd:epsu}` (`NutrientConsume_dim1_29_8.tex:398`) under
  `IsFullInitAssump` alone (without excess-nutrient integrability).
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ENNReal Interval NNReal Topology

noncomputable section

private lemma contDiff_two_of_deriv_w {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hf'' : Continuous (deriv (deriv f))) :
    ContDiff ℝ 2 f :=
  (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hf, by simp,
    (contDiff_succ_iff_deriv (n := 0)).mpr ⟨hf', by simp, contDiff_zero.mpr hf''⟩⟩

private lemma contDiff_two_deriv_one_w {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2

private lemma contDiff_two_deriv2_cont_w {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  contDiff_zero.mp
    (contDiff_succ_iff_deriv.mp (contDiff_two_deriv_one_w hf : ContDiff ℝ (0 + 1) _)).2.2

private lemma contDiff_sqrt_one_add_sq_w : ContDiff ℝ 2 fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity

private lemma hasDerivAt_sqrt_one_add_sq_w (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

private lemma isFullInitAssump_of_log_v0_bounds {ε μ C₀ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hC₀ : 0 < C₀) {u₀ v₀ : ℝ → ℝ} (hu₀_cd : ContDiff ℝ 2 u₀)
    (hu₀_bd : ∀ x, 0 < u₀ x ∧ ε * u₀ x ≤ C₀) (hu₀_int : Integrable u₀)
    (hu₀_int_le : ∫ x, u₀ x ≤ C₀)
    (hφ₀_d2 : ∀ x, ε * deriv (deriv (fun y ↦ ε * Real.log (u₀ y))) x ≤ C₀)
    (hφ₀_d1 : ∀ x, |deriv (fun y ↦ ε * Real.log (u₀ y)) x| ≤ C₀)
    (hφ₀_lo : ∀ x, -C₀ * (1 + |x|) ≤ ε * Real.log (u₀ x))
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hw₀_d2 : ∀ x, ε * |deriv (deriv (fun y ↦ Real.log (v₀ y))) x| ≤ C₀)
    (hw₀_d1 : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀) :
    IsFullInitAssump ε μ C₀ u₀ v₀ :=
  ⟨hε, hμ, hC₀, hu₀_cd, hv₀_cd, hu₀_bd, hu₀_int, hu₀_int_le, hv₀_pos,
    hφ₀_d2, hφ₀_d1, hφ₀_lo, hw₀_d2, hw₀_d1⟩

private lemma isFullInitAssump_witnessU0_one_of_le {μ C₀ : ℝ} (hμ : 0 < μ) (hC₀ : 8 ≤ C₀)
    {v₀ : ℝ → ℝ} (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hw₀_d2 : ∀ x, |deriv (deriv (fun y ↦ Real.log (v₀ y))) x| ≤ C₀)
    (hw₀_d1 : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀) :
    IsFullInitAssump 1 μ C₀ (witnessU0 1) v₀ := by
  have hlog_u0 : (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y)) =
      fun y ↦ -Real.sqrt (1 + y ^ 2) := by
    ext y
    rw [one_mul, witnessU0_def, div_one, Real.log_exp]
  have hd1_u0 : ∀ x, deriv (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y)) x =
      -(x / Real.sqrt (1 + x ^ 2)) := fun x ↦ by
    rw [hlog_u0]
    exact (hasDerivAt_sqrt_one_add_sq_w x).neg.deriv
  have hd2_u0 : ∀ x, deriv (deriv (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y))) x =
      -(1 / Real.sqrt (1 + x ^ 2) ^ 3) := fun x ↦ by
    have heq : deriv (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y)) =
        fun y ↦ -(y / Real.sqrt (1 + y ^ 2)) := funext hd1_u0
    rw [heq]
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdiv := ((hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq_w x) hq_pos.ne').neg
    change deriv (-(id / fun y ↦ Real.sqrt (1 + y ^ 2))) x = _
    rw [hdiv.deriv]
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id_eq]
    field_simp [hq_pos.ne']
    nlinarith [hsq]
  have hint_u0_le : ∫ x, witnessU0 1 x ≤ 8 := by
    have hpt : ∀ x, witnessU0 1 x ≤ 2 * (1 + x ^ 2)⁻¹ := fun x ↦ by
      set y : ℝ := Real.sqrt (1 + x ^ 2)
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have hexp_sum := Real.sum_le_exp_of_nonneg hy0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hexp_sum
      have hsq : 1 + x ^ 2 = y ^ 2 := (Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)).symm
      have hlow : 1 + x ^ 2 ≤ 2 * Real.exp y := by linarith
      rw [witnessU0_def, div_one, Real.exp_neg]
      calc (Real.exp y)⁻¹ ≤ (1 + x ^ 2)⁻¹ * 2 := by
            rw [inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
            have hpos : 0 < 1 + x ^ 2 := by positivity
            rw [mul_assoc, inv_mul_eq_div, one_le_div hpos]
            linarith
        _ = 2 * (1 + x ^ 2)⁻¹ := by ring
    calc ∫ x, witnessU0 1 x
        ≤ ∫ x, 2 * (1 + x ^ 2)⁻¹ :=
          integral_mono (integrable_witnessU0 zero_lt_one)
            (integrable_inv_one_add_sq.const_mul 2) hpt
      _ = 2 * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
      _ ≤ 2 * 4 := by linarith [Real.pi_le_four]
      _ = 8 := by norm_num
  refine isFullInitAssump_of_log_v0_bounds zero_lt_one hμ (by linarith) (contDiff_witnessU0 1)
    (fun x ↦ ⟨witnessU0_pos 1 x, by linarith [witnessU0_le_one zero_lt_one x]⟩)
    (integrable_witnessU0 zero_lt_one) (hint_u0_le.trans hC₀)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    hv₀_cd hv₀_pos (fun x ↦ by simpa using hw₀_d2 x) hw₀_d1
  · rw [hd2_u0 x, one_mul]
    have hnonpos : -(1 / Real.sqrt (1 + x ^ 2) ^ 3) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith
  · rw [hd1_u0 x, abs_neg]
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hx_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiv1 : |x| / Real.sqrt (1 + x ^ 2) ≤ 1 := (div_le_one hq_pos).mpr hx_le
    rw [abs_div, abs_of_pos hq_pos]
    linarith
  · rw [congrFun hlog_u0 x]
    have hq_le : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
      calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + |x|) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            nlinarith [abs_nonneg x]
        _ = 1 + |x| := Real.sqrt_sq (by positivity)
    have hmul : 1 + |x| ≤ C₀ * (1 + |x|) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith

private lemma isFullInitAssump_witnessU0_one {μ : ℝ} (hμ : 0 < μ) {v₀ : ℝ → ℝ}
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_pos : ∀ x, 0 < v₀ x)
    (hw₀_d2 : ∀ x, |deriv (deriv (fun y ↦ Real.log (v₀ y))) x| ≤ 8)
    (hw₀_d1 : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ 8) :
    IsFullInitAssump 1 μ 8 (witnessU0 1) v₀ :=
  isFullInitAssump_witnessU0_one_of_le hμ le_rfl hv₀_cd hv₀_pos hw₀_d2 hw₀_d1

/-! ### 1. Counterexample: `\eqref{assumption1}` does not imply `\eqref{assumptionweps}` -/

/-- Case-1 counterexample refuting `.tex:291`
(`\eqref{assumption1} \Rightarrow \eqref{assumptionweps}`):
for $\varepsilon = \mu = 1$, $C_0 = 8$, $u_0(x) = e^{-\sqrt{1+x^2}}$, and
$v_0(x) = \exp(x / \sqrt{1 + x^2})$, $(u_0, v_0)$ satisfies `IsFullInitAssump 1 1 8 u₀ v₀`, while
$w_{-}^0(x) = \mathrm{branchNegOf}\,1\,(x / \sqrt{1 + x^2})$ has left derivative $1$ and right
derivative $\le 0$ at $x = 0$, so `¬ IsBranchC2Assump 1 1 8 v₀`. -/
theorem exists_fullInitAssump_not_isBranchC2Assump :
    ∃ (ε μ C₀ : ℝ) (u₀ v₀ : ℝ → ℝ),
      IsFullInitAssump ε μ C₀ u₀ v₀ ∧ ¬ IsBranchC2Assump ε μ C₀ v₀ := by
  let g : ℝ → ℝ := fun x ↦ x / Real.sqrt (1 + x ^ 2)
  let v₀ : ℝ → ℝ := fun x ↦ Real.exp (g x)
  have hg_cd : ContDiff ℝ 2 g :=
    contDiff_id.div contDiff_sqrt_one_add_sq_w fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hv₀_cd : ContDiff ℝ 2 v₀ := hg_cd.exp
  have hv₀_pos : ∀ x, 0 < v₀ x := fun x ↦ Real.exp_pos (g x)
  have hlog_v₀ : (fun y ↦ Real.log (v₀ y)) = g := funext fun y ↦ Real.log_exp (g y)
  have hg_deriv : ∀ x, HasDerivAt g (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := fun x ↦ by
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdiv := (hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq_w x) hq_pos.ne'
    refine hdiv.congr_deriv ?_
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id_eq]
    field_simp [hq_pos.ne']
    nlinarith [hsq]
  have hg_abs_le : ∀ x, |g x| ≤ 1 := fun x ↦ by
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdg_abs_le : ∀ x, |deriv g x| ≤ 1 := fun x ↦ by
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hq1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
    rw [(hg_deriv x).deriv, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (one_le_pow₀ hq1) (by positivity)
  have hd2g_abs_le : ∀ x, |deriv (deriv g) x| ≤ 3 := fun x ↦ by
    have heq : deriv g = fun y ↦ 1 / Real.sqrt (1 + y ^ 2) ^ 3 :=
      funext fun y ↦ (hg_deriv y).deriv
    rw [heq]
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hq1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
    have hq3 : HasDerivAt (fun y ↦ Real.sqrt (1 + y ^ 2) ^ 3)
        (3 * Real.sqrt (1 + x ^ 2) ^ 2 * (x / Real.sqrt (1 + x ^ 2))) x :=
      (hasDerivAt_sqrt_one_add_sq_w x).pow 3
    have hinv : HasDerivAt (fun y ↦ 1 / Real.sqrt (1 + y ^ 2) ^ 3)
        (-(3 * Real.sqrt (1 + x ^ 2) ^ 2 * (x / Real.sqrt (1 + x ^ 2))) /
          (Real.sqrt (1 + x ^ 2) ^ 3) ^ 2) x := by
      exact ((hasDerivAt_const x (1 : ℝ)).div hq3 (pow_pos hq_pos 3).ne').congr_deriv (by ring)
    rw [hinv.deriv, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (pow_pos hq_pos 3))]
    have hx_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hnum : |3 * Real.sqrt (1 + x ^ 2) ^ 2 * (x / Real.sqrt (1 + x ^ 2))| ≤
        3 * Real.sqrt (1 + x ^ 2) ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * Real.sqrt (1 + x ^ 2) ^ 2),
        abs_div, abs_of_pos hq_pos]
      have hdiv1 : |x| / Real.sqrt (1 + x ^ 2) ≤ 1 := (div_le_one hq_pos).mpr hx_le
      nlinarith [sq_nonneg (Real.sqrt (1 + x ^ 2))]
    have hden : Real.sqrt (1 + x ^ 2) ^ 2 ≤ (Real.sqrt (1 + x ^ 2) ^ 3) ^ 2 := by
      have h1 : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 4 := one_le_pow₀ hq1
      nlinarith [sq_nonneg (Real.sqrt (1 + x ^ 2))]
    rw [div_le_iff₀ (sq_pos_of_pos (pow_pos hq_pos 3))]
    linarith
  have hInit : IsFullInitAssump 1 1 8 (witnessU0 1) v₀ :=
    isFullInitAssump_witnessU0_one zero_lt_one hv₀_cd hv₀_pos
      (fun x ↦ by rw [hlog_v₀]; exact (hd2g_abs_le x).trans (by norm_num))
      (fun x ↦ by rw [hlog_v₀, congr_fun hlog_v₀ x]; linarith [hdg_abs_le x, hg_abs_le x])
  refine ⟨1, 1, 8, witnessU0 1, v₀, hInit, fun hBr ↦ ?_⟩
  rw [isBranchC2Assump_iff] at hBr
  let wn : ℝ → ℝ := fun x ↦ branchNegOf 1 (Real.log (v₀ x))
  have hwn_diff : DifferentiableAt ℝ wn 0 := (hBr.1.differentiable (by norm_num)) 0
  have hwn_0 : wn 0 = 0 := by
    dsimp only [wn]
    rw [congr_fun hlog_v₀ 0]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0]
    simpa using branchNegOf_eq_self zero_lt_one (by simp)
  have hwn_neg : ∀ x < 0, wn x = g x := fun x hx ↦ by
    dsimp only [wn]
    rw [congr_fun hlog_v₀ x]
    have hgx : g x ≤ Real.log 1 := by
      rw [Real.log_one]
      exact div_nonpos_of_nonpos_of_nonneg hx.le (Real.sqrt_nonneg _)
    exact branchNegOf_eq_self zero_lt_one hgx
  have hwn_le_0 : ∀ x, wn x ≤ 0 := fun x ↦ by
    simpa using branchNegOf_le_log 1 (Real.log (v₀ x))
  have hderiv_ge : 1 ≤ deriv wn 0 := by
    have hlim_g : Tendsto (fun t : ℝ ↦ (g (0 + t) - g 0) / t) (𝓝[<] 0) (𝓝 1) := by
      have hg0_d : HasDerivAt g 1 0 := by simpa [g] using hg_deriv 0
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hg0_d).mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
      refine hsl.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [slope_def_field, zero_add, sub_zero]
    have hlim_wn : Tendsto (fun t : ℝ ↦ (wn (0 + t) - wn 0) / t) (𝓝[<] 0) (𝓝 (deriv wn 0)) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hwn_diff.hasDerivAt).mono_left
        (nhdsLT_le_nhdsNE (0 : ℝ))
      refine hsl.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [slope_def_field, zero_add, sub_zero]
    have heq_lt : (fun t : ℝ ↦ (wn (0 + t) - wn 0) / t) =ᶠ[𝓝[<] 0]
        fun t : ℝ ↦ (g (0 + t) - g 0) / t :=
      eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 0) ↦ by
        dsimp only
        rw [zero_add, hwn_neg t ht, hwn_0, show g 0 = 0 by simp [g] ]
    rw [tendsto_congr' heq_lt] at hlim_wn
    exact le_of_eq (tendsto_nhds_unique hlim_wn hlim_g).symm
  have hderiv_le : deriv wn 0 ≤ 0 := by
    have hlim_wn : Tendsto (fun t : ℝ ↦ (wn (0 + t) - wn 0) / t) (𝓝[>] 0) (𝓝 (deriv wn 0)) := by
      have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hwn_diff.hasDerivAt).2
      refine hsl.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [slope_def_field, zero_add, sub_zero]
    refine le_of_tendsto hlim_wn (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    rw [zero_add, hwn_0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hwn_le_0 t) ht.le
  linarith

/-! ### 2. Non-degenerate joint witness for `IsAssumption4` -/

private def witnessA4V0 (x : ℝ) : ℝ := 2 + (1 + x ^ 2)⁻¹

private lemma witnessA4V0_def (x : ℝ) : witnessA4V0 x = 2 + (1 + x ^ 2)⁻¹ := rfl

private lemma witnessA4V0_gt_two (x : ℝ) : 2 < witnessA4V0 x := by
  rw [witnessA4V0_def]
  linarith [inv_pos.mpr (by positivity : 0 < 1 + x ^ 2)]

private lemma witnessA4V0_le_three (x : ℝ) : witnessA4V0 x ≤ 3 := by
  rw [witnessA4V0_def]
  have h1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  linarith

private lemma contDiff_witnessA4V0 : ContDiff ℝ 2 witnessA4V0 :=
  contDiff_const.add ((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity)

private lemma hasDerivAt_witnessA4V0 (x : ℝ) :
    HasDerivAt witnessA4V0 (-2 * x / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := (hasDerivAt_const x 2).add (h1.inv (by positivity))
  refine h2.congr_deriv ?_
  ring

private lemma deriv_log_witnessA4V0 (x : ℝ) :
    deriv (fun y ↦ Real.log (witnessA4V0 y)) x =
      -2 * x / ((1 + x ^ 2) ^ 2 * witnessA4V0 x) := by
  have hv_pos : 0 < witnessA4V0 x := by linarith [witnessA4V0_gt_two x]
  rw [((hasDerivAt_witnessA4V0 x).log hv_pos.ne').deriv]
  field_simp

private lemma abs_deriv_log_witnessA4V0_le (x : ℝ) :
    |deriv (fun y ↦ Real.log (witnessA4V0 y)) x| ≤ 1 := by
  rw [deriv_log_witnessA4V0]
  have hv2 : 2 ≤ witnessA4V0 x := (witnessA4V0_gt_two x).le
  have h1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hden : 0 < (1 + x ^ 2) ^ 2 * witnessA4V0 x := by positivity
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden,
    div_le_one hden]
  have hx_le : 2 * |x| ≤ 2 * (1 + x ^ 2) ^ 2 := by
    have hxa : |x| ≤ 1 + x ^ 2 := by
      have : (|x| - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs x]
    have hsq : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
    linarith
  nlinarith

private lemma abs_deriv2_log_witnessA4V0_le (x : ℝ) :
    |deriv (deriv (fun y ↦ Real.log (witnessA4V0 y))) x| ≤ 6 := by
  have heq : deriv (fun y ↦ Real.log (witnessA4V0 y)) =
      fun y ↦ -2 * y / ((1 + y ^ 2) ^ 2 * witnessA4V0 y) :=
    funext deriv_log_witnessA4V0
  rw [heq]
  set p : ℝ := 1 + x ^ 2
  set v : ℝ := witnessA4V0 x
  have hp1 : 1 ≤ p := by dsimp only [p]; linarith [sq_nonneg x]
  have hv2 : 2 ≤ v := (witnessA4V0_gt_two x).le
  have hp_pos : 0 < p := by positivity
  have hv_pos : 0 < v := by positivity
  have hnum : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
  have hp2 : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2) (4 * x * p) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    exact (h1.pow 2).congr_deriv (by dsimp only [p]; ring)
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2 * witnessA4V0 y)
      (4 * x * p * v - 2 * x) x := by
    refine (hp2.mul (hasDerivAt_witnessA4V0 x)).congr_deriv ?_
    dsimp only [p, v]
    field_simp [hp_pos.ne']
    ring
  have hdiv : HasDerivAt (fun y ↦ -2 * y / ((1 + y ^ 2) ^ 2 * witnessA4V0 y))
      ((-2 * (p ^ 2 * v) - -2 * x * (4 * x * p * v - 2 * x)) / (p ^ 2 * v) ^ 2) x :=
    hnum.div hden (mul_pos (sq_pos_of_pos hp_pos) hv_pos).ne'
  rw [hdiv.deriv]
  have hden2_pos : 0 < (p ^ 2 * v) ^ 2 := by positivity
  have hnum_eq : -2 * (p ^ 2 * v) - -2 * x * (4 * x * p * v - 2 * x) =
      2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2 := by
    have hp_eq : p = 1 + x ^ 2 := rfl
    calc -2 * (p ^ 2 * v) - -2 * x * (4 * x * p * v - 2 * x)
        = (-2 * (1 + x ^ 2) + 8 * x ^ 2) * p * v - 4 * x ^ 2 := by
          rw [show p ^ 2 = (1 + x ^ 2) * p by rw [hp_eq, sq] ]
          ring
      _ = 2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2 := by ring
  rw [hnum_eq, abs_div, abs_of_pos hden2_pos, div_le_iff₀ hden2_pos]
  have h3x : |3 * x ^ 2 - 1| ≤ 3 * p := abs_le.mpr ⟨by dsimp only [p]; linarith [sq_nonneg x],
    by dsimp only [p]; linarith⟩
  have htri : |2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2| ≤
      2 * (3 * p) * p * v + 4 * p := by
    calc |2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2|
        ≤ |2 * (3 * x ^ 2 - 1) * p * v| + |4 * x ^ 2| := abs_sub _ _
      _ = 2 * |3 * x ^ 2 - 1| * p * v + 4 * x ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hp_pos, abs_of_pos hv_pos, abs_of_nonneg (by positivity : 0 ≤ 4 * x ^ 2)]
      _ ≤ 2 * (3 * p) * p * v + 4 * p := by
          have h4 : 4 * x ^ 2 ≤ 4 * p := by dsimp only [p]; linarith
          nlinarith [mul_pos hp_pos hv_pos]
  have hp2v_ge2 : 2 ≤ p ^ 2 * v := by nlinarith
  have h6 : 6 * (p ^ 2 * v) ≤ 3 * (p ^ 2 * v) ^ 2 := by nlinarith
  have h4p : 4 * p ≤ (p ^ 2 * v) ^ 2 := by
    have h1 : p ≤ p ^ 4 := calc p = p * 1 := (mul_one p).symm
      _ ≤ p * p ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hp1) hp_pos.le
      _ = p ^ 4 := by ring
    have h2 : 4 ≤ v ^ 2 := by nlinarith
    have h3 : 4 * p ≤ p ^ 4 * v ^ 2 := by nlinarith
    linarith [show (p ^ 2 * v) ^ 2 = p ^ 4 * v ^ 2 by ring]
  calc |2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2|
      ≤ 6 * (p ^ 2 * v) + 4 * p := by linarith
    _ ≤ 3 * (p ^ 2 * v) ^ 2 + (p ^ 2 * v) ^ 2 := add_le_add h6 h4p
    _ ≤ 6 * (p ^ 2 * v) ^ 2 := by linarith [sq_nonneg (p ^ 2 * v)]

private lemma branchNeg_witnessA4V0_c2 :
    let wn : ℝ → ℝ := fun x ↦ branchNegOf 1 (Real.log (witnessA4V0 x))
    ContDiff ℝ 2 wn ∧
    (∀ x, wn x < 0 ∧ Real.exp (-2) ≤ Real.exp (wn x)) ∧
    (∀ x, |deriv wn x| ≤ 8) ∧
    (∀ x, |deriv (deriv wn) x| ≤ 68) := by
  intro wn
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (witnessA4V0 x)
  have hw₀_pos : ∀ x, 0 < w₀ x := fun x ↦ Real.log_pos (by linarith [witnessA4V0_gt_two x])
  have hwn_neg : ∀ x, wn x < 0 := fun x ↦ by
    dsimp only [wn]
    have hlt := branchNegOf_lt_log_of_ne zero_lt_one (by rw [Real.log_one]; exact (hw₀_pos x).ne')
    rwa [Real.log_one] at hlt
  have hQ_eq : ∀ x, entropyQTilde 1 (wn x) = entropyQTilde 1 (w₀ x) :=
    fun x ↦ entropyQTilde_branchNegOf zero_lt_one (w₀ x)
  have hwn_cont : Continuous wn := (continuous_branchNegOf 1).comp
    (contDiff_witnessA4V0.continuous.log fun x ↦
      (by linarith [witnessA4V0_gt_two x] : witnessA4V0 x ≠ 0))
  have hw₀_cd : ContDiff ℝ 2 w₀ :=
    contDiff_witnessA4V0.log fun x ↦ (by linarith [witnessA4V0_gt_two x] : witnessA4V0 x ≠ 0)
  have hwn_hasDeriv : ∀ x, HasDerivAt wn
      ((Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv w₀ x) x := fun x ↦ by
    classical
    have hden_ne : Real.exp (wn x) - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (hwn_neg x)).ne
    let g : ℝ → ℝ := Function.update
      (fun z ↦ (entropyQTilde 1 z - entropyQTilde 1 (wn x)) / (z - wn x))
      (wn x) (Real.exp (wn x) - 1)
    have hg_cont : ContinuousAt (fun y ↦ g (wn y)) x :=
      ((hasDerivAt_entropyQTilde 1 (wn x)).continuousAt_div).comp hwn_cont.continuousAt
    have hg_self : g (wn x) = Real.exp (wn x) - 1 := by
      dsimp only [g]
      exact Function.update_self _ _ _
    have hg_ne : ∀ᶠ y in 𝓝 x, g (wn y) ≠ 0 := by
      refine hg_cont.eventually_ne ?_
      rw [hg_self]
      exact hden_ne
    have hQ_eq_g : ∀ y, entropyQTilde 1 (wn y) - entropyQTilde 1 (wn x) =
        g (wn y) * (wn y - wn x) := fun y ↦ by
      by_cases hy : wn y = wn x
      · simp [hy]
      · dsimp only [g]
        rw [Function.update_of_ne hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    have hcomp : HasDerivAt (fun y ↦ entropyQTilde 1 (wn y))
        ((Real.exp (w₀ x) - 1) * deriv w₀ x) x := by
      have h0 : HasDerivAt (fun y ↦ entropyQTilde 1 (w₀ y))
          ((Real.exp (w₀ x) - 1) * deriv w₀ x) x :=
        (hasDerivAt_entropyQTilde 1 (w₀ x)).comp x
          ((hw₀_cd.differentiable (by norm_num) x).hasDerivAt)
      exact h0.congr_of_eventuallyEq (Eventually.of_forall hQ_eq)
    have hlim_num : Tendsto (slope (fun y ↦ entropyQTilde 1 (wn y)) x) (𝓝[≠] x)
        (𝓝 ((Real.exp (w₀ x) - 1) * deriv w₀ x)) :=
      hasDerivAt_iff_tendsto_slope.mp hcomp
    have hlim_den : Tendsto (fun y ↦ g (wn y)) (𝓝[≠] x) (𝓝 (Real.exp (wn x) - 1)) := by
      have ht : Tendsto (fun y ↦ g (wn y)) (𝓝 x) (𝓝 (Real.exp (wn x) - 1)) := by
        rw [← hg_self]
        exact hg_cont.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    have hlim_div : Tendsto
        (fun y ↦ slope (fun z ↦ entropyQTilde 1 (wn z)) x y / g (wn y)) (𝓝[≠] x)
        (𝓝 ((Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv w₀ x)) := by
      rw [show (Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv w₀ x =
          ((Real.exp (w₀ x) - 1) * deriv w₀ x) / (Real.exp (wn x) - 1) by
        rw [mul_div_right_comm] ]
      exact hlim_num.div hlim_den hden_ne
    have hg_ne' : ∀ᶠ y in 𝓝[≠] x, g (wn y) ≠ 0 := hg_ne.filter_mono nhdsWithin_le_nhds
    have heq_slope : (fun y ↦ slope (fun z ↦ entropyQTilde 1 (wn z)) x y / g (wn y)) =ᶠ[𝓝[≠] x]
        slope wn x := by
      filter_upwards [hg_ne'] with y hy
      simp only [slope_def_field, hQ_eq_g y]
      rw [div_right_comm, mul_div_cancel_left₀ _ hy]
    exact hasDerivAt_iff_tendsto_slope.mpr (hlim_div.congr' heq_slope)
  have hwn_lo : ∀ x, -2 < wn x := fun x ↦ by
    by_contra hle
    push Not at hle
    have hQ_le : entropyQTilde 1 (-2) ≤ entropyQTilde 1 (w₀ x) := by
      rw [← hQ_eq x]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact ((strictAntiOn_entropyQTilde zero_lt_one)
          (by simp only [mem_Iic, Real.log_one]; exact (hwn_neg x).le)
          (by simp : (-2 : ℝ) ≤ Real.log 1) hlt).le
    have hv_pos : 0 < witnessA4V0 x := by linarith [witnessA4V0_gt_two x]
    have hw₀_le : w₀ x ≤ Real.log 3 := Real.log_le_log hv_pos (witnessA4V0_le_three x)
    have hQw0_le : entropyQTilde 1 (w₀ x) ≤ 3 - Real.log 3 := by
      have hmono := (strictMonoOn_entropyQTilde zero_lt_one).monotoneOn
        (by simp only [mem_Ici, Real.log_one]; exact (hw₀_pos x).le)
        (by simp only [mem_Ici, Real.log_one]; exact Real.log_nonneg (by norm_num)) hw₀_le
      have hQ3 : entropyQTilde 1 (Real.log 3) = 3 - Real.log 3 := by
        rw [entropyQTilde_def, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_mul]
      exact hmono.trans_eq hQ3
    have hlog3_gt1 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hQm2 : entropyQTilde 1 (-2) = Real.exp (-2) + 2 := by simp [entropyQTilde_def]
    linarith [Real.exp_pos (-2)]
  have hwn_deriv_eq : deriv wn = fun x ↦
      (Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv w₀ x :=
    funext fun x ↦ (hwn_hasDeriv x).deriv
  have hnum_bd : ∀ x, 1 ≤ Real.exp (w₀ x) - 1 ∧ Real.exp (w₀ x) - 1 ≤ 2 := fun x ↦ by
    have hv_pos : 0 < witnessA4V0 x := by linarith [witnessA4V0_gt_two x]
    have hexp_eq : Real.exp (w₀ x) = witnessA4V0 x := Real.exp_log hv_pos
    rw [hexp_eq]
    exact ⟨by linarith [witnessA4V0_gt_two x], by linarith [witnessA4V0_le_three x]⟩
  have hden_bd : ∀ x, 1 / 2 ≤ 1 - Real.exp (wn x) ∧ 1 - Real.exp (wn x) ≤ 1 := fun x ↦ by
    have hexp_lt : Real.exp (wn x) < 1 := Real.exp_lt_one_iff.mpr (hwn_neg x)
    have hexp_pos : 0 < Real.exp (wn x) := Real.exp_pos (wn x)
    have hle_half : Real.exp (wn x) ≤ 1 / 2 := by
      have hlog2_lt : Real.log 2 < 3 / 4 := by
        have hexp3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp3
        norm_num at hexp3
        have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by linarith
        have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4) h16
        rw [Real.log_pow, Real.log_exp] at hlog_lt
        norm_num at hlog_lt
        linarith
      have hwn_le : wn x ≤ Real.log (1 / 2) := by
        by_contra hlt
        push Not at hlt
        have hQ_lt : entropyQTilde 1 (wn x) < entropyQTilde 1 (Real.log (1 / 2)) :=
          (strictAntiOn_entropyQTilde zero_lt_one)
            (by
              simp only [mem_Iic, Real.log_one]
              exact (Real.log_neg (by norm_num) (by norm_num)).le)
            (by simp only [mem_Iic, Real.log_one]; exact (hwn_neg x).le) hlt
        have hlog2_lt_w0 : Real.log 2 < w₀ x :=
          Real.log_lt_log (by norm_num) (witnessA4V0_gt_two x)
        have hQw0_gt : 2 - Real.log 2 < entropyQTilde 1 (w₀ x) := by
          have hltQ := (strictMonoOn_entropyQTilde zero_lt_one)
            (by simp only [mem_Ici, Real.log_one]; exact Real.log_nonneg (by norm_num))
            (by simp only [mem_Ici, Real.log_one]; exact (hw₀_pos x).le) hlog2_lt_w0
          have hQ2 : entropyQTilde 1 (Real.log 2) = 2 - Real.log 2 := by
            rw [entropyQTilde_def, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_mul]
          linarith
        have hQ_half : entropyQTilde 1 (Real.log (1 / 2)) = 1 / 2 + Real.log 2 := by
          rw [entropyQTilde_def, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), one_mul,
            one_div, Real.log_inv, sub_neg_eq_add]
        linarith [hQ_eq x]
      calc Real.exp (wn x) ≤ Real.exp (Real.log (1 / 2)) := Real.exp_le_exp.mpr hwn_le
        _ = 1 / 2 := Real.exp_log (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hwn_diff : Differentiable ℝ wn := fun x ↦ (hwn_hasDeriv x).differentiableAt
  have hwn_d2 : ∀ x, HasDerivAt (deriv wn)
      (((Real.exp (w₀ x) * deriv w₀ x) * (Real.exp (wn x) - 1) -
          (Real.exp (w₀ x) - 1) * (Real.exp (wn x) * deriv wn x)) /
        (Real.exp (wn x) - 1) ^ 2 * deriv w₀ x +
        (Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv (deriv w₀) x) x := fun x ↦ by
    have hden_ne : Real.exp (wn x) - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (hwn_neg x)).ne
    have hw0_da : DifferentiableAt ℝ w₀ x := (hw₀_cd.differentiable (by norm_num)) x
    have hdw0_da : DifferentiableAt ℝ (deriv w₀) x :=
      ((contDiff_two_deriv_one_w hw₀_cd).differentiable one_ne_zero) x
    have hnum_d : HasDerivAt (fun y ↦ Real.exp (w₀ y) - 1) (Real.exp (w₀ x) * deriv w₀ x) x :=
      (hw0_da.hasDerivAt.exp).sub_const 1
    have hden_d : HasDerivAt (fun y ↦ Real.exp (wn y) - 1) (Real.exp (wn x) * deriv wn x) x :=
      ((hwn_diff x).hasDerivAt.exp).sub_const 1
    have hq_d := (hnum_d.div hden_d hden_ne).mul hdw0_da.hasDerivAt
    exact hq_d.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hwn_hasDeriv y).deriv)
  have hwn_cd2 : ContDiff ℝ 2 wn := by
    refine contDiff_two_of_deriv_w hwn_diff (fun x ↦ (hwn_d2 x).differentiableAt) ?_
    have heq2 : deriv (deriv wn) = fun x ↦
        ((Real.exp (w₀ x) * deriv w₀ x) * (Real.exp (wn x) - 1) -
          (Real.exp (w₀ x) - 1) * (Real.exp (wn x) * deriv wn x)) /
          (Real.exp (wn x) - 1) ^ 2 * deriv w₀ x +
        (Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv (deriv w₀) x :=
      funext fun x ↦ (hwn_d2 x).deriv
    rw [heq2]
    have hc_w0 : Continuous w₀ := hw₀_cd.continuous
    have hc_dw0 : Continuous (deriv w₀) := (contDiff_two_deriv_one_w hw₀_cd).continuous
    have hc_d2w0 : Continuous (deriv (deriv w₀)) := contDiff_two_deriv2_cont_w hw₀_cd
    have hne1 : ∀ x, Real.exp (wn x) - 1 ≠ 0 :=
      fun x ↦ sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (hwn_neg x)).ne
    have hne2 : ∀ x, (Real.exp (wn x) - 1) ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (hne1 x)
    have hc_ew0 : Continuous (fun x ↦ Real.exp (w₀ x) - 1) :=
      (Real.continuous_exp.comp hc_w0).sub continuous_const
    have hc_ewn : Continuous (fun x ↦ Real.exp (wn x) - 1) :=
      (Real.continuous_exp.comp hwn_cont).sub continuous_const
    have hc_dwn : Continuous (deriv wn) := by
      rw [hwn_deriv_eq]
      exact (hc_ew0.div hc_ewn hne1).mul hc_dw0
    exact (((((Real.continuous_exp.comp hc_w0).mul hc_dw0).mul hc_ewn).sub
      (hc_ew0.mul ((Real.continuous_exp.comp hwn_cont).mul hc_dwn))).div
        (hc_ewn.pow 2) hne2 |>.mul hc_dw0).add
      ((hc_ew0.div hc_ewn hne1).mul hc_d2w0)
  have hdw0_bd : ∀ x, |deriv w₀ x| ≤ 1 := abs_deriv_log_witnessA4V0_le
  have hd2w0_bd : ∀ x, |deriv (deriv w₀) x| ≤ 6 := abs_deriv2_log_witnessA4V0_le
  have hdwn_bd : ∀ x, |deriv wn x| ≤ 4 := fun x ↦ by
    rw [congrFun hwn_deriv_eq x]
    have hden_pos : 0 < 1 - Real.exp (wn x) := by linarith [(hden_bd x).1]
    have hnum_le : |Real.exp (w₀ x) - 1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hnum_bd x).1], (hnum_bd x).2⟩
    have hden_ge : 1 / 2 ≤ |Real.exp (wn x) - 1| := by
      rw [abs_sub_comm, abs_of_pos hden_pos]
      exact (hden_bd x).1
    rw [abs_mul, abs_div]
    have hdiv_le : |Real.exp (w₀ x) - 1| / |Real.exp (wn x) - 1| ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc |Real.exp (w₀ x) - 1| / |Real.exp (wn x) - 1| * |deriv w₀ x|
        ≤ 4 * 1 := mul_le_mul hdiv_le (hdw0_bd x) (abs_nonneg _) (by norm_num)
      _ = 4 := mul_one 4
  have hd2wn_bd : ∀ x, |deriv (deriv wn) x| ≤ 68 := fun x ↦ by
    rw [(hwn_d2 x).deriv]
    have hv_pos : 0 < witnessA4V0 x := by linarith [witnessA4V0_gt_two x]
    have hexpw0 : Real.exp (w₀ x) = witnessA4V0 x := Real.exp_log hv_pos
    have hexpwn_lt : Real.exp (wn x) < 1 := Real.exp_lt_one_iff.mpr (hwn_neg x)
    have hexpwn_pos : 0 < Real.exp (wn x) := Real.exp_pos (wn x)
    have hden_ge : 1 / 2 ≤ |Real.exp (wn x) - 1| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      exact (hden_bd x).1
    have hden2_ge : 1 / 4 ≤ (Real.exp (wn x) - 1) ^ 2 := by
      have h1 : 1 / 2 ≤ 1 - Real.exp (wn x) := (hden_bd x).1
      nlinarith
    have hden_abs_le : |Real.exp (wn x) - 1| ≤ 1 := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      exact (hden_bd x).2
    have hnum_abs_le : |Real.exp (w₀ x) - 1| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hnum_bd x).1], (hnum_bd x).2⟩
    have ht1 : |Real.exp (w₀ x) * deriv w₀ x * (Real.exp (wn x) - 1)| ≤ 3 := by
      rw [abs_mul, abs_mul, hexpw0, abs_of_pos hv_pos]
      have h1 : witnessA4V0 x * |deriv w₀ x| ≤ 3 * 1 :=
        mul_le_mul (witnessA4V0_le_three x) (hdw0_bd x) (abs_nonneg _) (by norm_num)
      calc witnessA4V0 x * |deriv w₀ x| * |Real.exp (wn x) - 1|
          ≤ 3 * 1 * 1 := mul_le_mul h1 hden_abs_le (abs_nonneg _) (by norm_num)
        _ = 3 := by norm_num
    have ht2 : |(Real.exp (w₀ x) - 1) * (Real.exp (wn x) * deriv wn x)| ≤ 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hexpwn_pos]
      have h1 : Real.exp (wn x) * |deriv wn x| ≤ 1 * 4 :=
        mul_le_mul hexpwn_lt.le (hdwn_bd x) (abs_nonneg _) zero_le_one
      calc |Real.exp (w₀ x) - 1| * (Real.exp (wn x) * |deriv wn x|)
          ≤ 2 * (1 * 4) := mul_le_mul hnum_abs_le h1 (by positivity) (by norm_num)
        _ = 8 := by norm_num
    have hnum_tot : |Real.exp (w₀ x) * deriv w₀ x * (Real.exp (wn x) - 1) -
        (Real.exp (w₀ x) - 1) * (Real.exp (wn x) * deriv wn x)| ≤ 11 := by
      exact (abs_sub _ _).trans (by linarith)
    have hq1 : |Real.exp (w₀ x) * deriv w₀ x * (Real.exp (wn x) - 1) -
        (Real.exp (w₀ x) - 1) * (Real.exp (wn x) * deriv wn x)| /
        (Real.exp (wn x) - 1) ^ 2 ≤ 44 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hterm1 : |((Real.exp (w₀ x) * deriv w₀ x) * (Real.exp (wn x) - 1) -
        (Real.exp (w₀ x) - 1) * (Real.exp (wn x) * deriv wn x)) /
        (Real.exp (wn x) - 1) ^ 2 * deriv w₀ x| ≤ 44 := by
      rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < (Real.exp (wn x) - 1) ^ 2)]
      calc _ ≤ 44 * 1 := mul_le_mul hq1 (hdw0_bd x) (abs_nonneg _) (by norm_num)
        _ = 44 := mul_one 44
    have hterm2 : |(Real.exp (w₀ x) - 1) / (Real.exp (wn x) - 1) * deriv (deriv w₀) x| ≤ 24 := by
      rw [abs_mul, abs_div]
      have hq2 : |Real.exp (w₀ x) - 1| / |Real.exp (wn x) - 1| ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc _ ≤ 4 * 6 := mul_le_mul hq2 (hd2w0_bd x) (abs_nonneg _) (by norm_num)
        _ = 24 := by norm_num
    exact (abs_add_le _ _).trans (by linarith)
  have hwn_exp : ∀ x, Real.exp (-2) ≤ Real.exp (wn x) :=
    fun x ↦ Real.exp_le_exp.mpr (hwn_lo x).le
  refine ⟨hwn_cd2, fun x ↦ ⟨hwn_neg x, hwn_exp x⟩, fun x ↦ (hdwn_bd x).trans (by norm_num),
    fun x ↦ ?_⟩
  exact hd2wn_bd x

/-- Non-degenerate joint witness for `IsFullInitAssump`, `IsBranchC2Assump`, `IsAssumption4`, and
`IsClassicalFullSol` (`\eqref{assumption4}`, `.tex:293`). -/
theorem exists_assumption4_witness :
    ∃ (ε μ C₀ C₄ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      0 < C₄ ∧
      v₀ 0 ≠ v₀ 1 ∧
      IsFullInitAssump ε μ C₀ u₀ v₀ ∧
      IsBranchC2Assump ε μ C₀ v₀ ∧
      IsAssumption4 ε μ C₄ u₀ v₀ ∧
      IsClassicalFullSol ε μ u₀ v₀ u v := by
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (witnessA4V0 x)
  let wn : ℝ → ℝ := fun x ↦ branchNegOf 1 (w₀ x)
  have hv₀_pos : ∀ x, 0 < witnessA4V0 x := fun x ↦ by linarith [witnessA4V0_gt_two x]
  have hw₀_pos : ∀ x, 0 < w₀ x := fun x ↦ Real.log_pos (by linarith [witnessA4V0_gt_two x])
  have hw₀_le2 : ∀ x, w₀ x ≤ 2 := fun x ↦
    (Real.log_le_sub_one_of_pos (hv₀_pos x)).trans (by linarith [witnessA4V0_le_three x])
  have hw₀_cd : ContDiff ℝ 2 w₀ :=
    contDiff_witnessA4V0.log fun x ↦ (hv₀_pos x).ne'
  have hInit : IsFullInitAssump 1 1 70 (witnessU0 1) witnessA4V0 := by
    refine isFullInitAssump_witnessU0_one_of_le zero_lt_one (by norm_num)
      contDiff_witnessA4V0 hv₀_pos
      (fun x ↦ (abs_deriv2_log_witnessA4V0_le x).trans (by norm_num))
      (fun x ↦ ?_)
    have hlog_abs : |Real.log (witnessA4V0 x)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hw₀_pos x], hw₀_le2 x⟩
    linarith [abs_deriv_log_witnessA4V0_le x]
  obtain ⟨hwn_cd, hwn_rng, hdwn_bd, hd2wn_bd⟩ := branchNeg_witnessA4V0_c2
  have hBr : IsBranchC2Assump 1 1 70 witnessA4V0 := by
    rw [isBranchC2Assump_iff]
    dsimp only
    have hwp_pt : ∀ x, branchPosOf 1 (Real.log (witnessA4V0 x)) = w₀ x := fun x ↦
      branchPosOf_eq_self zero_lt_one (by rw [Real.log_one]; exact (hw₀_pos x).le)
    simp_rw [hwp_pt]
    refine ⟨hwn_cd, hw₀_cd, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ⟨?_, ?_⟩⟩
    · have hwn_ge : -2 ≤ wn x := (Real.exp_le_exp).mp (hwn_rng x).2
      exact (abs_le.mpr ⟨hwn_ge, (hwn_rng x).1.le.trans (by norm_num)⟩).trans (by norm_num)
    · exact (abs_le.mpr ⟨by linarith [hw₀_pos x], hw₀_le2 x⟩).trans (by norm_num)
    · exact (hdwn_bd x).trans (by norm_num)
    · exact (abs_deriv_log_witnessA4V0_le x).trans (by norm_num)
    · rw [one_mul]
      exact (hd2wn_bd x).trans (by norm_num)
    · rw [one_mul]
      exact (abs_deriv2_log_witnessA4V0_le x).trans (by norm_num)
  have hA4 : IsAssumption4 1 1 75 (witnessU0 1) witnessA4V0 := fun x ↦ by
    have hfn : deriv (fun y ↦ w₀ y - wn y) = fun y ↦ deriv w₀ y - deriv wn y :=
      funext fun y ↦
        (((hw₀_cd.differentiable (by norm_num) y).hasDerivAt).sub
          ((hwn_cd.differentiable (by norm_num) y).hasDerivAt)).deriv
    have hd2_eq : deriv (deriv (fun y ↦ w₀ y - wn y)) x =
        deriv (deriv w₀) x - deriv (deriv wn) x := by
      rw [hfn]
      exact (((contDiff_two_deriv_one_w hw₀_cd).differentiable one_ne_zero x).hasDerivAt.sub
        ((contDiff_two_deriv_one_w hwn_cd).differentiable one_ne_zero x).hasDerivAt).deriv
    change (1 : ℝ) * deriv (deriv (fun y ↦ w₀ y - wn y)) x + witnessU0 1 x ≤ 75
    rw [one_mul, hd2_eq]
    have hd2w0 := (abs_le.mp (abs_deriv2_log_witnessA4V0_le x)).2
    have hd2wn := (abs_le.mp (hd2wn_bd x)).1
    linarith [witnessU0_le_one zero_lt_one x]
  obtain ⟨u, v, hSol⟩ := exists_isClassicalFullSol hInit
  refine ⟨1, 1, 70, 75, witnessU0 1, witnessA4V0, u, v, by norm_num, ?_, hInit, hBr, hA4, hSol⟩
  norm_num [witnessA4V0_def]

/-! ### 3. Non-degenerate joint witness for `IsClassicalFullSol.eps_integral_u_space_le` -/

private def witnessMassV0 (x : ℝ) : ℝ := 1 / 2 + (1 + x ^ 2)⁻¹

private lemma witnessMassV0_def (x : ℝ) : witnessMassV0 x = 1 / 2 + (1 + x ^ 2)⁻¹ := rfl

private lemma witnessMassV0_bounds (x : ℝ) :
    1 / 2 < witnessMassV0 x ∧ witnessMassV0 x ≤ 3 / 2 := by
  rw [witnessMassV0_def]
  have hp : 0 < (1 + x ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hle : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  exact ⟨by linarith, by linarith⟩

private lemma contDiff_witnessMassV0 : ContDiff ℝ 2 witnessMassV0 :=
  contDiff_const.add ((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity)

private lemma hasDerivAt_witnessMassV0 (x : ℝ) :
    HasDerivAt witnessMassV0 (-2 * x / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := (hasDerivAt_const x (1 / 2)).add (h1.inv (by positivity))
  refine h2.congr_deriv ?_
  ring

private lemma deriv_log_witnessMassV0 (x : ℝ) :
    deriv (fun y ↦ Real.log (witnessMassV0 y)) x =
      -2 * x / ((1 + x ^ 2) ^ 2 * witnessMassV0 x) := by
  have hv_pos : 0 < witnessMassV0 x := by linarith [(witnessMassV0_bounds x).1]
  rw [((hasDerivAt_witnessMassV0 x).log hv_pos.ne').deriv]
  field_simp

private lemma abs_deriv_log_witnessMassV0_le (x : ℝ) :
    |deriv (fun y ↦ Real.log (witnessMassV0 y)) x| ≤ 4 := by
  rw [deriv_log_witnessMassV0]
  have hv_pos : 0 < witnessMassV0 x := by linarith [(witnessMassV0_bounds x).1]
  have hp1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hden : 0 < (1 + x ^ 2) ^ 2 * witnessMassV0 x := by positivity
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden,
    div_le_iff₀ hden]
  have hx_le : |x| ≤ 1 + x ^ 2 := by
    have : (|x| - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs x]
  have hsq : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
  have hv_ge : 1 / 2 ≤ witnessMassV0 x := (witnessMassV0_bounds x).1.le
  nlinarith

private lemma abs_deriv2_log_witnessMassV0_le (x : ℝ) :
    |deriv (deriv (fun y ↦ Real.log (witnessMassV0 y))) x| ≤ 8 := by
  have heq' : deriv (fun y ↦ Real.log (witnessMassV0 y)) =
      fun y ↦ -2 * y / ((1 + y ^ 2) ^ 2 * witnessMassV0 y) :=
    funext deriv_log_witnessMassV0
  rw [heq']
  set p : ℝ := 1 + x ^ 2
  set v : ℝ := witnessMassV0 x
  have hp1 : 1 ≤ p := by dsimp only [p]; linarith [sq_nonneg x]
  have hp_pos : 0 < p := by positivity
  have hv_pos : 0 < v := by linarith [(witnessMassV0_bounds x).1]
  have hnum : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
  have hp2 : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2) (4 * x * p) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    exact (h1.pow 2).congr_deriv (by dsimp only [p]; ring)
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2 * witnessMassV0 y)
      (4 * x * p * v - 2 * x) x := by
    refine (hp2.mul (hasDerivAt_witnessMassV0 x)).congr_deriv ?_
    dsimp only [p, v]
    field_simp [hp_pos.ne']
    ring
  have hdiv : HasDerivAt (fun y ↦ -2 * y / ((1 + y ^ 2) ^ 2 * witnessMassV0 y))
      ((-2 * (p ^ 2 * v) - -2 * x * (4 * x * p * v - 2 * x)) / (p ^ 2 * v) ^ 2) x :=
    hnum.div hden (mul_pos (sq_pos_of_pos hp_pos) hv_pos).ne'
  rw [hdiv.deriv]
  have hden2_pos : 0 < (p ^ 2 * v) ^ 2 := by positivity
  have hnum_eq : -2 * (p ^ 2 * v) - -2 * x * (4 * x * p * v - 2 * x) =
      2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2 := by
    have hp_eq : p = 1 + x ^ 2 := rfl
    calc -2 * (p ^ 2 * v) - -2 * x * (4 * x * p * v - 2 * x)
        = (-2 * (1 + x ^ 2) + 8 * x ^ 2) * p * v - 4 * x ^ 2 := by
          rw [show p ^ 2 = (1 + x ^ 2) * p by rw [hp_eq, sq] ]
          ring
      _ = 2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2 := by ring
  rw [hnum_eq, abs_div, abs_of_pos hden2_pos, div_le_iff₀ hden2_pos]
  have h3x : |3 * x ^ 2 - 1| ≤ 3 * p := abs_le.mpr ⟨by dsimp only [p]; linarith [sq_nonneg x],
    by dsimp only [p]; linarith⟩
  have htri : |2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2| ≤
      2 * (3 * p) * p * v + 4 * p := by
    calc |2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2|
        ≤ |2 * (3 * x ^ 2 - 1) * p * v| + |4 * x ^ 2| := abs_sub _ _
      _ = 2 * |3 * x ^ 2 - 1| * p * v + 4 * x ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hp_pos, abs_of_pos hv_pos, abs_of_nonneg (by positivity : 0 ≤ 4 * x ^ 2)]
      _ ≤ 2 * (3 * p) * p * v + 4 * p := by
          have h4 : 4 * x ^ 2 ≤ 4 * p := by dsimp only [p]; linarith
          nlinarith [mul_pos hp_pos hv_pos]
  have hpv : p * v = p / 2 + 1 := by
    dsimp only [p, v, witnessMassV0]
    field_simp [hp_pos.ne']
  have hpv_ge : 3 / 2 ≤ p * v := by linarith
  have hp2v_ge_p : (3 / 2 : ℝ) * p ≤ p ^ 2 * v := by
    have h1 : (3 / 2 : ℝ) * p ≤ (p * v) * p := mul_le_mul_of_nonneg_right hpv_ge hp_pos.le
    linarith [show (p * v) * p = p ^ 2 * v by ring]
  have hp2v_ge : 3 / 2 ≤ p ^ 2 * v := by linarith
  have h6 : 6 * (p ^ 2 * v) ≤ 4 * (p ^ 2 * v) ^ 2 := by nlinarith
  have h4p : 4 * p ≤ 4 * (p ^ 2 * v) ^ 2 := by
    have hp_le : p ≤ p ^ 2 * v := by linarith
    have hsq : p ^ 2 * v ≤ (p ^ 2 * v) ^ 2 := by nlinarith
    linarith
  calc |2 * (3 * x ^ 2 - 1) * p * v - 4 * x ^ 2|
      ≤ 2 * (3 * p) * p * v + 4 * p := htri
    _ = 6 * (p ^ 2 * v) + 4 * p := by ring
    _ ≤ 4 * (p ^ 2 * v) ^ 2 + 4 * (p ^ 2 * v) ^ 2 := add_le_add h6 h4p
    _ = 8 * (p ^ 2 * v) ^ 2 := by ring

/-- Non-degenerate joint witness for `IsClassicalFullSol.eps_integral_u_space_le`
(`\eqref{bd:epsu}`, `.tex:398`): for $\varepsilon = \mu = 1$, $C_0 = 8$,
$u_0(x) = e^{-\sqrt{1+x^2}}$, and $v_0(x) = \frac{1}{2} + \frac{1}{1 + x^2}$, $(u_0, v_0)$ satisfies
`IsFullInitAssump 1 1 8 u₀ v₀`, $\max(v_0 - 1, 0)$ is integrable with
$\int_{\mathbb{R}} \max(v_0(x) - 1, 0)\,dx \le 8$, and there exists a global classical solution
`IsClassicalFullSol 1 1 u₀ v₀ u v`. -/
theorem exists_eps_integral_u_space_witness :
    ∃ (ε μ C₀ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      ε ≤ 1 ∧ v₀ 0 ≠ v₀ 1 ∧
      IsFullInitAssump ε μ C₀ u₀ v₀ ∧
      Integrable (fun x ↦ max (v₀ x - μ) 0) ∧
      (∫ x, max (v₀ x - μ) 0) ≤ C₀ ∧
      IsClassicalFullSol ε μ u₀ v₀ u v := by
  have hInit : IsFullInitAssump 1 1 8 (witnessU0 1) witnessMassV0 := by
    refine isFullInitAssump_witnessU0_one zero_lt_one contDiff_witnessMassV0
      (fun x ↦ by linarith [(witnessMassV0_bounds x).1]) abs_deriv2_log_witnessMassV0_le
      fun x ↦ ?_
    have hbd := witnessMassV0_bounds x
    have hlog_bd : |Real.log (witnessMassV0 x)| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : Real.log (1 / 2) ≤ Real.log (witnessMassV0 x) :=
          Real.log_le_log (by norm_num) hbd.1.le
        have h2 : -1 ≤ Real.log (1 / 2) := by
          rw [one_div, Real.log_inv, neg_le_neg_iff]
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      · exact (Real.log_le_sub_one_of_pos (by linarith [hbd.1])).trans (by linarith [hbd.2])
    linarith [abs_deriv_log_witnessMassV0_le x]
  have hv₀_cont : Continuous (fun x ↦ max (witnessMassV0 x - 1) 0) :=
    (contDiff_witnessMassV0.continuous.sub continuous_const).sup continuous_const
  have hv₀_le : ∀ x, ‖max (witnessMassV0 x - 1) 0‖ ≤ (1 + x ^ 2)⁻¹ := fun x ↦ by
    have hnn : 0 ≤ max (witnessMassV0 x - 1) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact max_le (by rw [witnessMassV0_def]; linarith) (inv_nonneg.mpr (by positivity))
  have hv₀_int : Integrable (fun x ↦ max (witnessMassV0 x - 1) 0) :=
    integrable_inv_one_add_sq.mono' hv₀_cont.aestronglyMeasurable (ae_of_all _ hv₀_le)
  have hv₀_int_le : (∫ x, max (witnessMassV0 x - 1) 0) ≤ 8 := by
    calc (∫ x, max (witnessMassV0 x - 1) 0)
        ≤ ∫ x, (1 + x ^ 2)⁻¹ :=
          integral_mono hv₀_int integrable_inv_one_add_sq fun x ↦ by
            have hx := hv₀_le x
            rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hx
      _ = Real.pi := integral_univ_inv_one_add_sq
      _ ≤ 8 := by linarith [Real.pi_le_four]
  obtain ⟨u, v, hSol⟩ := exists_isClassicalFullSol hInit
  refine ⟨1, 1, 8, witnessU0 1, witnessMassV0, u, v, le_rfl, ?_, hInit, hv₀_int, hv₀_int_le, hSol⟩
  norm_num [witnessMassV0_def]

/-! ### 4. Counterexample: sign of the lower bound on $w_\varepsilon$ in Lemma 3 -/

/-- Case-1 counterexample refuting the printed sign $0 < C \le w_\varepsilon(t, x)$ in Lemma 3
(`\label{lm:wbd}`, `.tex:341`): for $\varepsilon = \mu = 1$, $C_0 = 8$,
$u_0(x) = e^{-\sqrt{1+x^2}}$, and $v_0(x) = 1 / 2 < 1$, $(u_0, v_0)$ satisfies
`IsFullInitAssump`, `IsBranchC2Assump`, and admits a global classical solution `(u, v)` with
$w_1(0, 0) = \ln(1/2) < 0$. -/
theorem exists_counterexample_lemma3_positive_w :
    ∃ (ε μ C₀ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      ε ≤ 1 ∧ IsClassicalFullSol ε μ u₀ v₀ u v ∧
      IsFullInitAssump ε μ C₀ u₀ v₀ ∧ IsBranchC2Assump ε μ C₀ v₀ ∧
      ∀ C : ℝ, 0 < C → ¬ (∀ t ≥ 0, ∀ x, C ≤ fullLogV v t x) := by
  let v₀ : ℝ → ℝ := fun _ ↦ 1 / 2
  have hlog_half_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_half_ge : -1 ≤ Real.log (1 / 2 : ℝ) := by
    rw [one_div, Real.log_inv, neg_le_neg_iff]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hInit : IsFullInitAssump 1 1 8 (witnessU0 1) v₀ := by
    refine isFullInitAssump_witnessU0_one zero_lt_one contDiff_const (fun _ ↦ by norm_num)
      (fun x ↦ by
        have hc : (fun y ↦ Real.log (v₀ y)) = fun _ ↦ Real.log (1 / 2) := rfl
        rw [hc]
        simp)
      (fun x ↦ by
        have hc : (fun y ↦ Real.log (v₀ y)) = fun _ ↦ Real.log (1 / 2) := rfl
        rw [hc, deriv_const', abs_zero, zero_add, abs_of_neg hlog_half_neg]
        linarith)
  have hBr : IsBranchC2Assump 1 1 8 v₀ := by
    rw [isBranchC2Assump_iff]
    let wn0 : ℝ := branchNegOf 1 (Real.log (1 / 2))
    let wp0 : ℝ := branchPosOf 1 (Real.log (1 / 2))
    have hwn_eq : wn0 = Real.log (1 / 2) :=
      branchNegOf_eq_self zero_lt_one (by simpa using hlog_half_neg.le)
    have hwp_ge : 0 ≤ wp0 := by
      simpa only [Real.log_one] using log_le_branchPosOf 1 (Real.log (1 / 2))
    have hwp_lt1 : wp0 < 1 := by
      by_contra hle
      push Not at hle
      have hQ_wp : entropyQTilde 1 wp0 = entropyQTilde 1 (Real.log (1 / 2)) :=
        entropyQTilde_branchPosOf zero_lt_one _
      have hQ_le : entropyQTilde 1 1 ≤ entropyQTilde 1 (Real.log (1 / 2)) := by
        rw [← hQ_wp]
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact ((strictMonoOn_entropyQTilde zero_lt_one)
            (by simp : Real.log 1 ≤ (1 : ℝ))
            (by simp only [mem_Ici, Real.log_one]; exact hwp_ge) hlt).le
      have hQ_val : entropyQTilde 1 (Real.log (1 / 2)) = 1 / 2 - Real.log (1 / 2) := by
        rw [entropyQTilde_def, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), one_mul]
      have hQ_1 : entropyQTilde 1 1 = Real.exp 1 - 1 := by simp [entropyQTilde_def]
      linarith [Real.exp_one_gt_d9]
    have hwn_abs : |wn0| ≤ 8 := by rw [hwn_eq, abs_of_neg hlog_half_neg]; linarith
    have hwp_abs : |wp0| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    change ContDiff ℝ 2 (fun _ : ℝ ↦ wn0) ∧ ContDiff ℝ 2 (fun _ : ℝ ↦ wp0) ∧
      (∀ _ : ℝ, |wn0| ≤ 8 ∧ |wp0| ≤ 8) ∧
      (∀ x : ℝ, |deriv (fun _ : ℝ ↦ wn0) x| ≤ 8 ∧ |deriv (fun _ : ℝ ↦ wp0) x| ≤ 8) ∧
      (∀ x : ℝ, 1 * |deriv (deriv (fun _ : ℝ ↦ wn0)) x| ≤ 8 ∧
        1 * |deriv (deriv (fun _ : ℝ ↦ wp0)) x| ≤ 8)
    refine ⟨contDiff_const, contDiff_const, fun _ ↦ ⟨hwn_abs, hwp_abs⟩,
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  obtain ⟨u, v, hSol⟩ := exists_isClassicalFullSol hInit
  refine ⟨1, 1, 8, witnessU0 1, v₀, u, v, le_rfl, hSol, hInit, hBr, fun C hC hpos ↦ ?_⟩
  have h00 := hpos 0 le_rfl 0
  rw [fullLogV_def, hSol.1.v_zero 0] at h00
  linarith

/-! ### 5. Counterexample: literal global `\eqref{bd:epsu}` without excess-nutrient integrability -/

private def scaledInitialU0 (δ x : ℝ) : ℝ := δ * Real.exp (-Real.sqrt (1 + (δ * x) ^ 2))

private lemma scaledInitialU0_def (δ x : ℝ) :
    scaledInitialU0 δ x = δ * Real.exp (-Real.sqrt (1 + (δ * x) ^ 2)) := rfl

private lemma scaledInitialU0_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < scaledInitialU0 δ x :=
  mul_pos hδ (Real.exp_pos _)

private lemma scaledInitialU0_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : scaledInitialU0 δ x ≤ δ := by
  rw [scaledInitialU0_def]
  exact mul_le_of_le_one_right hδ.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)))

private lemma contDiff_scaledInitialU0 (δ : ℝ) : ContDiff ℝ 2 (scaledInitialU0 δ) := by
  have hfn : scaledInitialU0 δ = fun x ↦ δ * Real.exp (-Real.sqrt (1 + (δ * x) ^ 2)) := rfl
  rw [hfn]
  exact contDiff_const.mul
    (((contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).sqrt
      fun x ↦ by positivity).neg.exp)

private lemma hasDerivAt_sqrt_scaled_w (δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + (δ * y) ^ 2))
      (δ ^ 2 * x / Real.sqrt (1 + (δ * x) ^ 2)) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ δ * y) δ x := by
    simpa using (hasDerivAt_id x).const_mul δ
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + (δ * y) ^ 2) (2 * δ ^ 2 * x) x :=
    ((hmul.pow 2).const_add 1).congr_deriv (by ring)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have hpos : (0 : ℝ) < Real.sqrt (1 + (δ * x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

private lemma hasDerivAt_scaledQuot_w (δ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ δ ^ 2 * y / Real.sqrt (1 + (δ * y) ^ 2))
      (δ ^ 2 / Real.sqrt (1 + (δ * x) ^ 2) ^ 3) x := by
  set q : ℝ := Real.sqrt (1 + (δ * x) ^ 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_sq : q ^ 2 = 1 + (δ * x) ^ 2 := Real.sq_sqrt (by positivity)
  have hnum : HasDerivAt (fun y : ℝ ↦ δ ^ 2 * y) (δ ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (δ ^ 2)
  refine (hnum.div (hasDerivAt_sqrt_scaled_w δ x) hq_pos.ne').congr_deriv ?_
  have hq_diff : q ^ 2 - δ ^ 2 * x ^ 2 = 1 := by
    linarith only [hq_sq, show (δ * x) ^ 2 = δ ^ 2 * x ^ 2 by ring]
  calc (δ ^ 2 * q - δ ^ 2 * x * (δ ^ 2 * x / q)) / q ^ 2
      = δ ^ 2 * (q ^ 2 - δ ^ 2 * x ^ 2) / q ^ 3 := by field_simp [hq_pos.ne']
    _ = δ ^ 2 / q ^ 3 := by rw [hq_diff, mul_one]

private lemma hasDerivAt_scaledInitialU0 (δ x : ℝ) :
    HasDerivAt (scaledInitialU0 δ)
      (-(δ ^ 2 * x / Real.sqrt (1 + (δ * x) ^ 2)) * scaledInitialU0 δ x) x := by
  refine (((hasDerivAt_sqrt_scaled_w δ x).neg.exp).const_mul δ).congr_deriv ?_
  dsimp only [scaledInitialU0, Pi.neg_apply]
  ring

private lemma deriv2_scaledInitialU0_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) :
    -scaledInitialU0 δ x ≤ deriv (deriv (scaledInitialU0 δ)) x ∧
      deriv (deriv (scaledInitialU0 δ)) x ≤ scaledInitialU0 δ x := by
  have heq : deriv (scaledInitialU0 δ) =
      fun y ↦ -(δ ^ 2 * y / Real.sqrt (1 + (δ * y) ^ 2)) * scaledInitialU0 δ y :=
    funext fun y ↦ (hasDerivAt_scaledInitialU0 δ y).deriv
  have hd2 : HasDerivAt (deriv (scaledInitialU0 δ))
      (-(δ ^ 2 / Real.sqrt (1 + (δ * x) ^ 2) ^ 3) * scaledInitialU0 δ x +
        -(δ ^ 2 * x / Real.sqrt (1 + (δ * x) ^ 2)) *
          (-(δ ^ 2 * x / Real.sqrt (1 + (δ * x) ^ 2)) * scaledInitialU0 δ x)) x :=
    ((hasDerivAt_scaledQuot_w δ x).neg.mul (hasDerivAt_scaledInitialU0 δ x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrFun heq y)
  rw [hd2.deriv]
  set q : ℝ := Real.sqrt (1 + (δ * x) ^ 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_sq : q ^ 2 = 1 + (δ * x) ^ 2 := Real.sq_sqrt (by positivity)
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (by linarith only [sq_nonneg (δ * x)])
  have hval : -(δ ^ 2 / q ^ 3) * scaledInitialU0 δ x +
      -(δ ^ 2 * x / q) * (-(δ ^ 2 * x / q) * scaledInitialU0 δ x) =
      (δ ^ 4 * x ^ 2 / q ^ 2 - δ ^ 2 / q ^ 3) * scaledInitialU0 δ x := by ring
  rw [hval]
  have hu_pos : 0 < scaledInitialU0 δ x := scaledInitialU0_pos hδ x
  have hδ2_le : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have ht1_nn : 0 ≤ δ ^ 4 * x ^ 2 / q ^ 2 := by positivity
  have ht1_le : δ ^ 4 * x ^ 2 / q ^ 2 ≤ δ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hq_pos), hq_sq, show δ ^ 4 * x ^ 2 = δ ^ 2 * (δ * x) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg δ)
  have ht2_nn : 0 ≤ δ ^ 2 / q ^ 3 := by positivity
  have ht2_le : δ ^ 2 / q ^ 3 ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (one_le_pow₀ hq1)
  have hlo : -1 ≤ δ ^ 4 * x ^ 2 / q ^ 2 - δ ^ 2 / q ^ 3 := by linarith only [ht1_nn, ht2_le, hδ2_le]
  have hhi : δ ^ 4 * x ^ 2 / q ^ 2 - δ ^ 2 / q ^ 3 ≤ 1 := by linarith only [ht1_le, ht2_nn, hδ2_le]
  exact ⟨by simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hlo hu_pos.le,
    by simpa only [one_mul] using mul_le_mul_of_nonneg_right hhi hu_pos.le⟩

private lemma isFullInitAssump_scaledInitial {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let δ : ℝ := (1 / 4 : ℝ) * Real.exp (-(1 / ε))
    IsFullInitAssump ε 1 8 (scaledInitialU0 δ) (fun _ ↦ 2) := by
  intro δ
  have hexp_le1 : Real.exp (-(1 / ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg zero_le_one hε.le))
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.exp_pos _)
  have hδ_le_quarter : δ ≤ 1 / 4 := by dsimp only [δ]; linarith only [hexp_le1]
  have hδ_le1 : δ ≤ 1 := hδ_le_quarter.trans (by norm_num)
  have hpt : ∀ x, scaledInitialU0 δ x ≤ 2 * δ * (1 + (δ * x) ^ 2)⁻¹ := fun x ↦ by
    set y : ℝ := Real.sqrt (1 + (δ * x) ^ 2)
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hexp_sum := Real.sum_le_exp_of_nonneg hy0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hexp_sum
    have hsq : 1 + (δ * x) ^ 2 = y ^ 2 :=
      (Real.sq_sqrt (by positivity : 0 ≤ 1 + (δ * x) ^ 2)).symm
    have hlow : 1 + (δ * x) ^ 2 ≤ 2 * Real.exp y := by linarith only [hexp_sum, hsq, hy0]
    rw [scaledInitialU0_def, Real.exp_neg]
    have hinv : (Real.exp y)⁻¹ ≤ (1 + (δ * x) ^ 2)⁻¹ * 2 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos y), mul_assoc, inv_mul_eq_div,
        one_le_div (by positivity)]
      linarith only [hlow]
    calc δ * (Real.exp y)⁻¹ ≤ δ * ((1 + (δ * x) ^ 2)⁻¹ * 2) :=
          mul_le_mul_of_nonneg_left hinv hδ_pos.le
      _ = 2 * δ * (1 + (δ * x) ^ 2)⁻¹ := by ring
  have hg_int : Integrable (fun x : ℝ ↦ 2 * δ * (1 + (δ * x) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' hδ_pos.ne').const_mul (2 * δ)
  have hu0_int : Integrable (scaledInitialU0 δ) := by
    refine hg_int.mono' (contDiff_scaledInitialU0 δ).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (scaledInitialU0_pos hδ_pos x)]
    exact hpt x
  have hu0_int_le : ∫ x, scaledInitialU0 δ x ≤ 8 := by
    calc ∫ x, scaledInitialU0 δ x
        ≤ ∫ x, 2 * δ * (1 + (δ * x) ^ 2)⁻¹ := integral_mono hu0_int hg_int hpt
      _ = 2 * δ * ∫ x : ℝ, (1 + (δ * x) ^ 2)⁻¹ := integral_const_mul _ _
      _ = 2 * Real.pi := by
          rw [MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) δ,
            smul_eq_mul, abs_of_pos (inv_pos.mpr hδ_pos), integral_univ_inv_one_add_sq]
          field_simp [hδ_pos.ne']
      _ ≤ 8 := by linarith only [Real.pi_le_four]
  have hlog_eq : (fun y ↦ ε * Real.log (scaledInitialU0 δ y)) =
      fun y ↦ ε * Real.log δ - ε * Real.sqrt (1 + (δ * y) ^ 2) := by
    ext y
    rw [scaledInitialU0_def, Real.log_mul hδ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hd1_eq : ∀ x, deriv (fun y ↦ ε * Real.log (scaledInitialU0 δ y)) x =
      -(ε * (δ ^ 2 * x / Real.sqrt (1 + (δ * x) ^ 2))) := fun x ↦ by
    rw [hlog_eq]
    exact (((hasDerivAt_const x (ε * Real.log δ)).sub
      ((hasDerivAt_sqrt_scaled_w δ x).const_mul ε)).congr_deriv (by ring)).deriv
  have hd2_eq : ∀ x, deriv (deriv (fun y ↦ ε * Real.log (scaledInitialU0 δ y))) x =
      -(ε * (δ ^ 2 / Real.sqrt (1 + (δ * x) ^ 2) ^ 3)) := fun x ↦ by
    have hfn : deriv (fun y ↦ ε * Real.log (scaledInitialU0 δ y)) =
        fun y ↦ -(ε * (δ ^ 2 * y / Real.sqrt (1 + (δ * y) ^ 2))) := funext hd1_eq
    rw [hfn]
    exact ((hasDerivAt_scaledQuot_w δ x).const_mul ε).neg.deriv
  refine isFullInitAssump_of_log_v0_bounds hε zero_lt_one (by norm_num) (contDiff_scaledInitialU0 δ)
    (fun x ↦ ⟨scaledInitialU0_pos hδ_pos x, by
      have h1 : scaledInitialU0 δ x ≤ 1 / 4 := (scaledInitialU0_le hδ_pos x).trans hδ_le_quarter
      exact (mul_le_mul hε_half h1 (scaledInitialU0_pos hδ_pos x).le (by norm_num)).trans
        (by norm_num)⟩)
    hu0_int hu0_int_le (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    contDiff_const (fun _ ↦ by norm_num)
    (fun _ ↦ by
      rw [show (fun y : ℝ ↦ Real.log ((fun _ : ℝ ↦ (2 : ℝ)) y)) = fun _ ↦ Real.log 2 from rfl,
        deriv_const', deriv_const']
      simp)
    (fun _ ↦ by
      have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [deriv_const', abs_zero, zero_add, abs_of_nonneg hlog2_nn]
      linarith only [hlog2_le])
  · rw [hd2_eq x]
    have hnonpos : -(ε * (δ ^ 2 / Real.sqrt (1 + (δ * x) ^ 2) ^ 3)) ≤ 0 :=
      neg_nonpos.mpr (by positivity)
    exact (mul_nonpos_of_nonneg_of_nonpos hε.le hnonpos).trans (by norm_num)
  · rw [hd1_eq x, abs_neg, abs_mul, abs_of_pos hε]
    have hq_pos : 0 < Real.sqrt (1 + (δ * x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdx_le : |δ * x| ≤ Real.sqrt (1 + (δ * x) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
    have hquot_le : |δ * x| / Real.sqrt (1 + (δ * x) ^ 2) ≤ 1 := (div_le_one hq_pos).mpr hdx_le
    have heq_abs : |δ ^ 2 * x / Real.sqrt (1 + (δ * x) ^ 2)| =
        δ * (|δ * x| / Real.sqrt (1 + (δ * x) ^ 2)) := by
      rw [abs_div, abs_of_pos hq_pos, show δ ^ 2 * x = δ * (δ * x) by ring, abs_mul,
        abs_of_pos hδ_pos, mul_div_assoc]
    rw [heq_abs]
    have h1 : δ * (|δ * x| / Real.sqrt (1 + (δ * x) ^ 2)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hquot_le hδ_pos.le).trans (by linarith only [hδ_le1])
    exact (mul_le_mul hε_half h1 (by positivity) (by norm_num)).trans (by norm_num)
  · rw [congrFun hlog_eq x]
    have hlog4_le : Real.log (4 : ℝ) ≤ 3 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog4_pos : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have hlog_δ : Real.log δ = -Real.log 4 - 1 / ε := by
      dsimp only [δ]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      ring
    have heps_log_δ : ε * Real.log δ = -ε * Real.log 4 - 1 := by
      rw [hlog_δ]; field_simp [hε.ne']
    have heps_log4 : ε * Real.log 4 ≤ 3 / 2 :=
      (mul_le_mul hε_half hlog4_le hlog4_pos (by norm_num)).trans (by norm_num)
    have hq_le : Real.sqrt (1 + (δ * x) ^ 2) ≤ 1 + |x| := by
      calc Real.sqrt (1 + (δ * x) ^ 2)
          ≤ Real.sqrt ((1 + |x|) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have hx2 : (δ * x) ^ 2 ≤ |x| ^ 2 := by
              rw [mul_pow, sq_abs]
              exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ hδ_pos.le hδ_le1)
            calc 1 + (δ * x) ^ 2 ≤ 1 + |x| ^ 2 := by linarith only [hx2]
              _ ≤ 1 + 2 * |x| + |x| ^ 2 := by linarith only [abs_nonneg x]
              _ = (1 + |x|) ^ 2 := by ring
        _ = 1 + |x| := Real.sqrt_sq (by positivity)
    have hεq_le : ε * Real.sqrt (1 + (δ * x) ^ 2) ≤ (1 / 2 : ℝ) * (1 + |x|) :=
      mul_le_mul hε_half hq_le (Real.sqrt_nonneg _) (by norm_num)
    rw [heps_log_δ]
    linarith only [heps_log4, hεq_le, abs_nonneg x]

private lemma scaledInitial_v_bounds {ε : ℝ} (hε : 0 < ε) {u v : ℝ → ℝ → ℝ}
    (hSol : IsClassicalFullSol ε 1 (scaledInitialU0 ((1 / 4 : ℝ) * Real.exp (-(1 / ε))))
      (fun _ ↦ 2) u v) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (3 / 2 : ℝ) ≤ v t x ∧ v t x ≤ 2 := by
  set δ : ℝ := (1 / 4 : ℝ) * Real.exp (-(1 / ε))
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.exp_pos _)
  have hu_le_exp := hSol.1.u_le_mul_exp hε (fun y ↦ (scaledInitialU0_pos hδ_pos y).le)
    (scaledInitialU0_le hδ_pos) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  have hu_le_quarter : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, u s x ≤ 1 / 4 := fun s hs x ↦ by
    have h1 := hu_le_exp s hs.1 x
    rw [show max ((2 : ℝ) - 1) 0 = 1 by norm_num, one_mul] at h1
    calc u s x ≤ δ * Real.exp (s / ε) := h1
      _ ≤ δ * Real.exp (1 / ε) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs.2 hε.le))
            hδ_pos.le
      _ = 1 / 4 := by
          dsimp only [δ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  intro t ht x
  refine ⟨?_, hSol.1.v_le_v_zero hε (fun y ↦ (scaledInitialU0_pos hδ_pos y).le)
    (fun _ ↦ by norm_num) t ht.1 x⟩
  have huc : ContinuousOn (fun s ↦ u s x) (Icc 0 t) :=
    hSol.1.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs.1, mem_univ x⟩
  have hint_le : (∫ s in (0 : ℝ)..t, u s x) ≤ 1 / 4 := by
    have hm := intervalIntegral.integral_mono_on ht.1 (huc.intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const (μ := volume))
      fun s hs ↦ hu_le_quarter s ⟨hs.1, hs.2.trans ht.2⟩ x
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    calc (∫ s in (0 : ℝ)..t, u s x) ≤ t * (1 / 4) := hm
      _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right ht.2 (by norm_num)
      _ = 1 / 4 := one_mul _
  have hexp_ge : 3 / 4 ≤ Real.exp (-∫ s in (0 : ℝ)..t, u s x) := by
    have h1 := Real.add_one_le_exp (-1 / 4 : ℝ)
    have h2 : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (-∫ s in (0 : ℝ)..t, u s x) :=
      Real.exp_le_exp.mpr (by linarith only [hint_le])
    linarith only [h1, h2]
  rw [hSol.1.v_eq_mul_exp_neg_integral ht.1 x]
  linarith only [hexp_ge]

private lemma exp_mul_scaledInitialU0_hasDerivAt_t (δ α t x : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (α * s) * scaledInitialU0 δ x)
      (α * (Real.exp (α * t) * scaledInitialU0 δ x)) t := by
  refine ((((hasDerivAt_id t).const_mul α).exp).mul_const _).congr_deriv ?_
  simp only [id_eq]
  ring

private lemma exp_mul_scaledInitialU0_deriv2_x (δ α t x : ℝ) :
    deriv (deriv (fun y ↦ Real.exp (α * t) * scaledInitialU0 δ y)) x =
      Real.exp (α * t) * deriv (deriv (scaledInitialU0 δ)) x := by
  have hu₀_cd := contDiff_scaledInitialU0 δ
  have hfn : deriv (fun y ↦ Real.exp (α * t) * scaledInitialU0 δ y) =
      fun y ↦ Real.exp (α * t) * deriv (scaledInitialU0 δ) y := funext fun y ↦
    (((hu₀_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul _).deriv
  rw [hfn]
  exact (((contDiff_two_deriv_one_w hu₀_cd).differentiable
    one_ne_zero).differentiableAt.hasDerivAt.const_mul _).deriv

private lemma scaledInitial_lower_barrier {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {u v : ℝ → ℝ → ℝ} (hSol : IsClassicalFullSol ε 1 (scaledInitialU0 δ) (fun _ ↦ 2) u v)
    (hv_ge : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (3 / 2 : ℝ) ≤ v t x) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Real.exp ((1 / (2 * ε) - ε) * t) * scaledInitialU0 δ x ≤ u t x := by
  let u₀ := scaledInitialU0 δ
  let α : ℝ := 1 / (2 * ε) - ε
  let L : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (α * t) * u₀ x
  have hL_cont : ContinuousOn (Function.uncurry L) (Icc 0 1 ×ˢ univ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((contDiff_scaledInitialU0 δ).continuous.comp continuous_snd)).continuousOn
  have hbdd : BddAbove (Function.uncurry (L - u) '' Icc 0 1 ×ˢ univ) := by
    refine ⟨Real.exp (max α 0) * δ, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    have hu_nn := hSol.1.nonneg_u hε (fun y ↦ (scaledInitialU0_pos hδ y).le) t ht.1 x
    have harg : α * t ≤ max α 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left α 0) ht.1).trans
        ((mul_le_mul_of_nonneg_left ht.2 (le_max_right α 0)).trans (mul_one _).le)
    have hL_le := mul_le_mul (Real.exp_le_exp.mpr harg) (scaledInitialU0_le hδ x)
      (scaledInitialU0_pos hδ x).le (Real.exp_pos _).le
    linarith only [hu_nn, hL_le]
  refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ 1 / (2 * ε))
    (u := L) (v := u) (T := 1) (Lam := ε) (β := 0) (γ := 1 / (2 * ε))
    (fun _ _ _ ↦ hε.le) (fun _ _ x ↦ le_mul_of_one_le_right hε.le (by linarith only [sq_nonneg x]))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    hL_cont (hSol.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hbdd
    (fun t _ x ↦ (contDiff_const.mul (contDiff_scaledInitialU0 δ)).contDiffAt)
    (fun t ht x ↦ hSol.1.contDiffAt_u_x ht.1 x)
    (fun t _ x ↦ (exp_mul_scaledInitialU0_hasDerivAt_t δ α t x).differentiableAt)
    (fun t ht x ↦ hSol.1.differentiableAt_u_t ht.1 x)
    (fun t ht x ↦ ?_)
    (fun x ↦ by simp only [L, mul_zero, Real.exp_zero, one_mul, hSol.1.u_zero x]; exact le_rfl)
  dsimp only [L, u₀]
  rw [(exp_mul_scaledInitialU0_hasDerivAt_t δ α t x).deriv,
    exp_mul_scaledInitialU0_deriv2_x δ α t x]
  simp only [zero_mul, add_zero]
  have hd2_lo := (deriv2_scaledInitialU0_bounds hδ hδ1 x).1
  have hP_L : α * (Real.exp (α * t) * scaledInitialU0 δ x) -
      (ε * (Real.exp (α * t) * deriv (deriv (scaledInitialU0 δ)) x) +
        1 / (2 * ε) * (Real.exp (α * t) * scaledInitialU0 δ x)) ≤ 0 := by
    rw [show α * (Real.exp (α * t) * scaledInitialU0 δ x) -
        (ε * (Real.exp (α * t) * deriv (deriv (scaledInitialU0 δ)) x) +
          1 / (2 * ε) * (Real.exp (α * t) * scaledInitialU0 δ x)) =
        -ε * Real.exp (α * t) * (scaledInitialU0 δ x + deriv (deriv (scaledInitialU0 δ)) x) by
      dsimp only [α]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hε])
      (Real.exp_pos _).le) (by linarith only [hd2_lo])
  have hP_u : 0 ≤ deriv (fun s ↦ u s x) t - (ε * deriv (deriv (u t)) x + 1 / (2 * ε) * u t x) := by
    have hpde := hSol.1.u_pde ht.1 x
    have hu_nn := hSol.1.nonneg_u hε (fun y ↦ (scaledInitialU0_pos hδ y).le) t ht.1.le x
    have hv_t := hv_ge t (Ioo_subset_Icc_self ht) x
    have hsub : ε⁻¹ * u t x * (v t x - 1) - 1 / (2 * ε) * u t x =
        ε⁻¹ * u t x * (v t x - 3 / 2) := by field_simp [hε.ne']; ring
    rw [(show deriv (fun s ↦ u s x) t - (ε * deriv (deriv (u t)) x + 1 / (2 * ε) * u t x) =
        ε⁻¹ * u t x * (v t x - 3 / 2) by linarith only [hpde, hsub])]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) hu_nn) (by linarith only [hv_t])
  linarith only [hP_L, hP_u]

private lemma scaledInitial_upper_barrier {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {u v : ℝ → ℝ → ℝ} (hSol : IsClassicalFullSol ε 1 (scaledInitialU0 δ) (fun _ ↦ 2) u v)
    (hv_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, v t x ≤ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      u t x ≤ Real.exp ((1 / ε + ε) * t) * scaledInitialU0 δ x := by
  let u₀ := scaledInitialU0 δ
  let α : ℝ := 1 / ε + ε
  let U : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (α * t) * u₀ x
  have hU_cont : ContinuousOn (Function.uncurry U) (Icc 0 1 ×ˢ univ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((contDiff_scaledInitialU0 δ).continuous.comp continuous_snd)).continuousOn
  obtain ⟨M, hM⟩ := hSol.1.exists_bound zero_lt_one
  have hbdd : BddAbove (Function.uncurry (u - U) '' Icc 0 1 ×ˢ univ) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    have hU_nn : 0 ≤ U t x := mul_nonneg (Real.exp_pos _).le (scaledInitialU0_pos hδ x).le
    linarith only [hU_nn, (abs_le.mp (hM t ht x).1).2]
  refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ 1 / ε)
    (u := u) (v := U) (T := 1) (Lam := ε) (β := 0) (γ := 1 / ε)
    (fun _ _ _ ↦ hε.le) (fun _ _ x ↦ le_mul_of_one_le_right hε.le (by linarith only [sq_nonneg x]))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    (hSol.1.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hU_cont hbdd
    (fun t ht x ↦ hSol.1.contDiffAt_u_x ht.1 x)
    (fun t _ x ↦ (contDiff_const.mul (contDiff_scaledInitialU0 δ)).contDiffAt)
    (fun t ht x ↦ hSol.1.differentiableAt_u_t ht.1 x)
    (fun t _ x ↦ (exp_mul_scaledInitialU0_hasDerivAt_t δ α t x).differentiableAt)
    (fun t ht x ↦ ?_)
    (fun x ↦ by simp only [U, mul_zero, Real.exp_zero, one_mul, hSol.1.u_zero x]; exact le_rfl)
  dsimp only [U, u₀]
  rw [(exp_mul_scaledInitialU0_hasDerivAt_t δ α t x).deriv,
    exp_mul_scaledInitialU0_deriv2_x δ α t x]
  simp only [zero_mul, add_zero]
  have hd2_hi := (deriv2_scaledInitialU0_bounds hδ hδ1 x).2
  have hP_u : deriv (fun s ↦ u s x) t - (ε * deriv (deriv (u t)) x + 1 / ε * u t x) ≤ 0 := by
    have hpde := hSol.1.u_pde ht.1 x
    have hu_nn := hSol.1.nonneg_u hε (fun y ↦ (scaledInitialU0_pos hδ y).le) t ht.1.le x
    have hv_t := hv_le t (Ioo_subset_Icc_self ht) x
    have hsub : ε⁻¹ * u t x * (v t x - 1) - 1 / ε * u t x = ε⁻¹ * u t x * (v t x - 2) := by
      field_simp [hε.ne']; ring
    rw [(show deriv (fun s ↦ u s x) t - (ε * deriv (deriv (u t)) x + 1 / ε * u t x) =
        ε⁻¹ * u t x * (v t x - 2) by linarith only [hpde, hsub])]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (inv_nonneg.mpr hε.le) hu_nn)
      (by linarith only [hv_t])
  have hP_U : 0 ≤ α * (Real.exp (α * t) * scaledInitialU0 δ x) -
      (ε * (Real.exp (α * t) * deriv (deriv (scaledInitialU0 δ)) x) +
        1 / ε * (Real.exp (α * t) * scaledInitialU0 δ x)) := by
    rw [show α * (Real.exp (α * t) * scaledInitialU0 δ x) -
        (ε * (Real.exp (α * t) * deriv (deriv (scaledInitialU0 δ)) x) +
          1 / ε * (Real.exp (α * t) * scaledInitialU0 δ x)) =
        ε * Real.exp (α * t) * (scaledInitialU0 δ x - deriv (deriv (scaledInitialU0 δ)) x) by
      dsimp only [α]; ring]
    exact mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (by linarith only [hd2_hi])
  linarith only [hP_u, hP_U]

/-- Case-1 counterexample refuting literal global-in-$\mathbb{R}$ `\eqref{bd:epsu}`
(`NutrientConsume_dim1_29_8.tex:398`) under `IsFullInitAssump` alone (without excess-nutrient
integrability): taking $\mu = 1$, $C_0 = 8$, $v_0 \equiv 2$, and for large $n \in \mathbb{N}$
setting $\varepsilon = (n + 2)^{-1}$, $\delta = \frac{1}{4} e^{-1/\varepsilon}$,
$R = \delta^{-1}$, and $u_0(x) = \delta e^{-\sqrt{1 + (\delta x)^2}}$ produces solutions with
`Integrable (u 1)` and arbitrarily large $\varepsilon \int_{-R}^R u(1, x)\,dx \le
\varepsilon \int_{\mathbb{R}} u(1, x)\,dx$. -/
theorem exists_counterexample_global_eps_integral_u_unbounded :
    ∃ (μ C₀ : ℝ) (v₀ : ℝ → ℝ),
      0 < μ ∧ 0 < C₀ ∧
      ∀ C : ℝ, ∃ (ε : ℝ) (u₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (R : ℝ),
        0 < ε ∧ ε ≤ 1 ∧ 0 < R ∧
        IsFullInitAssump ε μ C₀ u₀ v₀ ∧
        IsClassicalFullSol ε μ u₀ v₀ u v ∧
        Integrable (u 1) ∧
        C < ε * ∫ x in (-R)..R, u 1 x ∧
        C < ε * ∫ x, u 1 x := by
  let v₀ : ℝ → ℝ := fun _ ↦ 2
  refine ⟨1, 8, v₀, zero_lt_one, by norm_num, fun C ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * C * Real.exp 2)
  let ε : ℝ := 1 / (n + 2 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  let δ : ℝ := (1 / 4 : ℝ) * Real.exp (-(1 / ε))
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (Real.exp_pos _)
  have hδ1 : δ ≤ 1 := by
    have hexp_le : Real.exp (-(1 / ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg zero_le_one hε_pos.le))
    dsimp only [δ]; linarith only [hexp_le]
  let R : ℝ := 1 / δ
  have hR_pos : 0 < R := div_pos zero_lt_one hδ_pos
  let u₀ : ℝ → ℝ := scaledInitialU0 δ
  have hInit : IsFullInitAssump ε 1 8 u₀ v₀ := isFullInitAssump_scaledInitial hε_pos hε_half
  obtain ⟨u, v, hSol⟩ := exists_isClassicalFullSol hInit
  have hv_bd := scaledInitial_v_bounds hε_pos hSol
  have hlo := scaledInitial_lower_barrier hε_pos hδ_pos hδ1 hSol (fun t ht x ↦ (hv_bd t ht x).1)
  have hhi := scaledInitial_upper_barrier hε_pos hδ_pos hδ1 hSol (fun t ht x ↦ (hv_bd t ht x).2)
  have hu1_nn : ∀ x, 0 ≤ u 1 x :=
    hSol.1.nonneg_u hε_pos (fun y ↦ (scaledInitialU0_pos hδ_pos y).le) 1 zero_le_one
  have hu1_int : Integrable (u 1) := by
    have ⟨_, _, _, _, _, _, hu0_int, _⟩ := hInit
    refine (hu0_int.const_mul (Real.exp (1 / ε + ε))).mono'
      (hSol.2.1 1 zero_le_one).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hu1_nn x)]
    have h := hhi 1 ⟨zero_le_one, le_rfl⟩ x
    rw [mul_one] at h; exact h
  have hu1_interval_ge :
      2 * Real.exp (-2) * Real.exp (1 / (2 * ε) - ε) ≤ ∫ x in (-R)..R, u 1 x := by
    have hpt_on : ∀ x ∈ Icc (-R) R,
        Real.exp (1 / (2 * ε) - ε) * δ * Real.exp (-2) ≤ u 1 x := fun x hx ↦ by
      have hdx_abs : |δ * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        calc δ * |x| ≤ δ * R := mul_le_mul_of_nonneg_left (abs_le.mpr hx) hδ_pos.le
          _ = 1 := by dsimp only [R]; exact mul_one_div_cancel hδ_pos.ne'
      have hdx_sq : (δ * x) ^ 2 ≤ 1 := by
        rw [← sq_abs (δ * x)]; exact pow_le_one₀ (abs_nonneg (δ * x)) hdx_abs
      have hsqrt_le : Real.sqrt (1 + (δ * x) ^ 2) ≤ 2 :=
        (Real.sqrt_le_sqrt (by linarith only [hdx_sq] : 1 + (δ * x) ^ 2 ≤ 2 ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
      have hu0_ge : δ * Real.exp (-2) ≤ u₀ x := by
        dsimp only [u₀]; rw [scaledInitialU0_def]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsqrt_le]))
          hδ_pos.le
      have hL1 := hlo 1 ⟨zero_le_one, le_rfl⟩ x
      rw [mul_one] at hL1
      calc Real.exp (1 / (2 * ε) - ε) * δ * Real.exp (-2)
          = Real.exp (1 / (2 * ε) - ε) * (δ * Real.exp (-2)) := by ring
        _ ≤ Real.exp (1 / (2 * ε) - ε) * scaledInitialU0 δ x :=
            mul_le_mul_of_nonneg_left hu0_ge (Real.exp_pos _).le
        _ ≤ u 1 x := hL1
    have hm := intervalIntegral.integral_mono_on (by linarith only [hR_pos] : -R ≤ R)
      (intervalIntegrable_const (μ := volume))
      ((hSol.2.1 1 zero_le_one).continuous.intervalIntegrable _ _)
      hpt_on
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hcalc : (R - -R) * (Real.exp (1 / (2 * ε) - ε) * δ * Real.exp (-2)) =
        2 * Real.exp (-2) * Real.exp (1 / (2 * ε) - ε) := by
      dsimp only [R]; field_simp [hδ_pos.ne']; ring
    linarith only [hm, hcalc]
  have heps_interval_gt : C < ε * ∫ x in (-R)..R, u 1 x := by
    let y : ℝ := 1 / (2 * ε) - ε
    have hy_ge : (n + 1 : ℝ) / 2 ≤ y := by
      have h1 : 1 / (2 * ε) = (n + 2 : ℝ) / 2 := by dsimp only [ε]; field_simp
      dsimp only [y]; linarith only [h1, hε_half]
    have hexp_sum := Real.sum_le_exp_of_nonneg (le_trans (by positivity) hy_ge) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hexp_sum
    have hexp_y : (n + 1 : ℝ) ^ 2 / 8 ≤ Real.exp y := by
      have hsq : ((n + 1 : ℝ) / 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy_ge 2
      linarith only [hexp_sum, hsq, le_trans (by positivity) hy_ge]
    have h2eps_ge : 1 / (n + 1 : ℝ) ≤ 2 * ε := by
      dsimp only [ε]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hprod_ge : (n + 1 : ℝ) / 8 ≤ 2 * ε * Real.exp y := by
      have h1 := mul_le_mul h2eps_ge hexp_y (by positivity) (by positivity)
      have h2 : (1 / (n + 1 : ℝ)) * ((n + 1 : ℝ) ^ 2 / 8) = (n + 1 : ℝ) / 8 := by
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      linarith only [h1, h2]
    have hC_lt : C < Real.exp (-2) * (n + 1 : ℝ) / 8 := by
      have h2 := mul_lt_mul_of_pos_right (by linarith only [hn] : 8 * C * Real.exp 2 < n + 1)
        (Real.exp_pos (-2 : ℝ))
      have hid : 8 * C * Real.exp 2 * Real.exp (-2) = 8 * C := by
        rw [mul_assoc, ← Real.exp_add]; simp
      linarith only [h2, hid]
    have heps_prod : Real.exp (-2) * (n + 1 : ℝ) / 8 ≤ ε * (2 * Real.exp (-2) * Real.exp y) := by
      linarith only [mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos (-2 : ℝ)).le]
    have hmul_int := mul_le_mul_of_nonneg_left hu1_interval_ge hε_pos.le
    linarith only [hC_lt, heps_prod, hmul_int]
  have heps_space_gt : C < ε * ∫ x, u 1 x := by
    have hle : (∫ x in (-R)..R, u 1 x) ≤ ∫ x, u 1 x := by
      rw [intervalIntegral.integral_of_le (by linarith only [hR_pos] : -R ≤ R)]
      exact setIntegral_le_integral hu1_int (ae_of_all _ fun x ↦ hu1_nn x)
    exact lt_of_lt_of_le heps_interval_gt (mul_le_mul_of_nonneg_left hle hε_pos.le)
  exact ⟨ε, u₀, u, v, R, hε_pos, hε_half.trans (by norm_num), hR_pos, hInit, hSol, hu1_int,
    heps_interval_gt, heps_space_gt⟩

end

end Papers.arxiv_2209_00100
