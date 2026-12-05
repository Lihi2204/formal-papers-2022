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

public import Papers.arxiv_2209_00100.BranchMollify
public import Papers.arxiv_2209_00100.FullSystemMassBounds
public import Papers.arxiv_2209_00100.HopfColeBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit-Constant Entropy Dissipation Bound (`\eqref{boundweps1}`)

Quantitative version of the local entropy dissipation estimate `\eqref{boundweps1}` (Lemma 3)
from Jabin and Perthame (`arXiv:2209.00100`, Section 3, lines 336--380),
recording the explicit $\varepsilon$-independent constant $C_R$ needed when passing to the
singular limit $\varepsilon_n \to 0$ along a sequence of solutions.

## Main declarations

- `entropyNegExplicitBound`: explicit $\varepsilon$- and $t$-independent constant
  $C_R(\mu, C_0, R)$ in `\eqref{boundweps1}`.
- `IsClassicalFullSol.integral_entropyQTilde_neg_explicit`: explicit-constant $O(\varepsilon)$
  bound on $\int_{-R}^R |\widetilde{Q}_\mu(w_\varepsilon(t, x)) -
  \widetilde{Q}_\mu(w_\varepsilon^0(x))|
  \mathbf{1}_{\{w_\varepsilon \le w_{-,\varepsilon}^0\}}\,dx$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 336--380).

- `\label{lm:wbd}`, `\eqref{boundweps1}` — `IsClassicalFullSol.integral_entropyQTilde_neg_explicit`.

## Formalization notes

None.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-- Explicit $\varepsilon$- and $t$-independent constant $C_R(\mu, C_0, R)$ for
`\eqref{boundweps1}` (`IsClassicalFullSol.integral_entropyQTilde_neg_explicit`). -/
@[expose]
def entropyNegExplicitBound (μ C₀ R : ℝ) : ℝ :=
  let B_wn : ℝ := max C₀ ((Real.exp C₀ + μ * C₀) / μ)
  let L_wn : ℝ := branchNegLip μ C₀
  let L : ℝ := Real.exp C₀ + μ
  let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  2 * (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
    60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) + 1

/-- Definitional unfolding of `Papers.arxiv_2209_00100.entropyNegExplicitBound`. -/
lemma entropyNegExplicitBound_def (μ C₀ R : ℝ) :
    entropyNegExplicitBound μ C₀ R =
      let B_wn : ℝ := max C₀ ((Real.exp C₀ + μ * C₀) / μ)
      let L_wn : ℝ := branchNegLip μ C₀
      let L : ℝ := Real.exp C₀ + μ
      let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
      let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
      2 * (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) + 1 := rfl

/-- Strict positivity of `entropyNegExplicitBound μ C₀ R` for positive parameters. -/
lemma entropyNegExplicitBound_pos {μ C₀ R : ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀) (hR : 0 < R) :
    0 < entropyNegExplicitBound μ C₀ R := by
  rw [entropyNegExplicitBound_def]
  dsimp only
  have hL_wn : 0 < branchNegLip μ C₀ := branchNegLip_pos μ C₀
  positivity

private lemma contDiff_two_deriv1_exp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ (1 + 1) f)).2.2

private lemma contDiff_two_deriv2_cont_exp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  contDiff_zero.mp (contDiff_succ_iff_deriv.mp (contDiff_two_deriv1_exp hf : ContDiff ℝ (0 +
    1) _)).2.2

/-- Smooth polynomial cutoff $\psi_R(x) = ((2R)^2 - x^2)^3 / (27 R^6)$ supported to order $2$
at $\pm 2R$ and satisfying $\psi_R \ge 1$ on $[-R, R]$. -/
private def polyCutoffExp (R x : ℝ) : ℝ := ((2 * R) ^ 2 - x ^ 2) ^ 3 / (27 * R ^ 6)

private lemma contDiff_polyCutoffExp (R : ℝ) : ContDiff ℝ 2 (polyCutoffExp R) := by
  unfold polyCutoffExp
  exact (((contDiff_const.sub (contDiff_id.pow 2)).pow 3).div_const _)

private lemma deriv_polyCutoffExp (R x : ℝ) :
    deriv (polyCutoffExp R) x = (-6 * x * ((2 * R) ^ 2 - x ^ 2) ^ 2) / (27 * R ^ 6) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 * R) ^ 2 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub ((2 * R) ^ 2)).congr_deriv (by ring)
  exact (((h1.fun_pow 3).div_const (27 * R ^ 6)).congr_deriv (by ring)).deriv

private lemma deriv2_polyCutoffExp (R x : ℝ) :
    deriv (deriv (polyCutoffExp R)) x =
      (6 * ((2 * R) ^ 2 - x ^ 2) * (5 * x ^ 2 - (2 * R) ^ 2)) / (27 * R ^ 6) := by
  have hfn : deriv (polyCutoffExp R) =
      fun y ↦ (-6 * y * ((2 * R) ^ 2 - y ^ 2) ^ 2) / (27 * R ^ 6) :=
    funext (deriv_polyCutoffExp R)
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ -6 * y) (-6) x :=
    ((hasDerivAt_id x).const_mul (-6 : ℝ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 * R) ^ 2 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub ((2 * R) ^ 2)).congr_deriv (by ring)
  exact (((hlin.fun_mul (h1.fun_pow 2)).div_const (27 * R ^ 6)).congr_deriv (by ring)).deriv

private lemma polyCutoffExp_properties {R : ℝ} (hR : 0 < R) :
    polyCutoffExp R (-2 * R) = 0 ∧ polyCutoffExp R (2 * R) = 0 ∧
    deriv (polyCutoffExp R) (-2 * R) = 0 ∧ deriv (polyCutoffExp R) (2 * R) = 0 ∧
    (∀ x ∈ Icc (-R) R, 1 ≤ polyCutoffExp R x) ∧
    (∀ x ∈ Icc (-2 * R) (2 * R),
      0 ≤ polyCutoffExp R x ∧ polyCutoffExp R x ≤ 3 ∧
        |deriv (deriv (polyCutoffExp R)) x| ≤ 15 / R ^ 2) := by
  have hR6 : 0 < 27 * R ^ 6 := by positivity
  refine ⟨by simp [polyCutoffExp], by simp [polyCutoffExp],
    by rw [deriv_polyCutoffExp]; ring, by rw [deriv_polyCutoffExp]; ring, ?_, ?_⟩
  · intro x hx
    have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    have hpow : (3 * R ^ 2) ^ 3 ≤ ((2 * R) ^ 2 - x ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [polyCutoffExp, one_le_div hR6]
    linarith [show (3 * R ^ 2) ^ 3 = 27 * R ^ 6 by ring]
  · intro x hx
    have hx2_le : x ^ 2 ≤ 4 * R ^ 2 := by nlinarith [hx.1, hx.2]
    have hbase_nn : 0 ≤ (2 * R) ^ 2 - x ^ 2 := by linarith [sq_nonneg x]
    have hbase_le : (2 * R) ^ 2 - x ^ 2 ≤ 4 * R ^ 2 := by linarith [sq_nonneg x]
    refine ⟨div_nonneg (pow_nonneg hbase_nn 3) hR6.le, ?_, ?_⟩
    · rw [polyCutoffExp, div_le_iff₀ hR6]
      have hpow : ((2 * R) ^ 2 - x ^ 2) ^ 3 ≤ (4 * R ^ 2) ^ 3 :=
        pow_le_pow_left₀ hbase_nn hbase_le 3
      linarith [show (4 * R ^ 2) ^ 3 = 64 * R ^ 6 by ring, show 0 < R ^ 6 by positivity]
    · rw [deriv2_polyCutoffExp, abs_div, abs_of_pos hR6, div_le_iff₀ hR6]
      have hmid : |5 * x ^ 2 - (2 * R) ^ 2| ≤ 16 * R ^ 2 :=
        abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩
      have habs : |6 * ((2 * R) ^ 2 - x ^ 2) * (5 * x ^ 2 - (2 * R) ^ 2)| ≤
          6 * (4 * R ^ 2) * (16 * R ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hbase_nn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hbase_le (by norm_num)) hmid
          (abs_nonneg _) (by positivity)
      have hR2 : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hcalc : (15 / R ^ 2) * (27 * R ^ 6) = 405 * R ^ 4 := by field_simp [hR2]; ring
      linarith [show 6 * (4 * R ^ 2) * (16 * R ^ 2) = 384 * R ^ 4 by ring,
        show 0 < R ^ 4 by positivity]

private lemma integral_deriv2_mul_eq_integral_mul_deriv2_exp {F ψ : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hψ : ContDiff ℝ 2 ψ) {a b : ℝ} (hab : a ≤ b)
    (hψa : ψ a = 0) (hψb : ψ b = 0) (hdψa : deriv ψ a = 0) (hdψb : deriv ψ b = 0) :
    (∫ x in a..b, deriv (deriv F) x * ψ x) = ∫ x in a..b, F x * deriv (deriv ψ) x := by
  let G : ℝ → ℝ := fun x ↦ deriv F x * ψ x - F x * deriv ψ x
  have hG_deriv : ∀ x, HasDerivAt G (deriv (deriv F) x * ψ x - F x * deriv (deriv ψ) x) x :=
    fun x ↦ by
      have hdF := (hF.differentiable (by norm_num) x).hasDerivAt
      have hd2F := ((contDiff_two_deriv1_exp hF).differentiable one_ne_zero x).hasDerivAt
      have hdψ := (hψ.differentiable (by norm_num) x).hasDerivAt
      have hd2ψ := ((contDiff_two_deriv1_exp hψ).differentiable one_ne_zero x).hasDerivAt
      exact ((hd2F.mul hdψ).sub (hdF.mul hd2ψ)).congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun x ↦ deriv (deriv F) x * ψ x) volume a b :=
    ((contDiff_two_deriv2_cont_exp hF).mul hψ.continuous).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x ↦ F x * deriv (deriv ψ) x) volume a b :=
    (hF.continuous.mul (contDiff_two_deriv2_cont_exp hψ)).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x _ ↦ (hG_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hG_deriv x) (hi1.sub hi2)
  have hG0 : G b - G a = 0 := by simp [G, hψa, hψb, hdψa, hdψb]
  rw [hG0, intervalIntegral.integral_sub hi1 hi2, sub_eq_zero] at hftc
  exact hftc

private def negMollExp (ε z : ℝ) : ℝ := (Real.sqrt (z ^ 2 + ε ^ 2) - z) / 2

private lemma contDiff_negMollExp {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (negMollExp ε) := by
  unfold negMollExp
  exact (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun z ↦ (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos hε)).ne')).sub
    contDiff_id |>.div_const 2

private lemma hasDerivAt_negMollExp {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (negMollExp ε) ((z / Real.sqrt (z ^ 2 + ε ^ 2) - 1) / 2) z := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * z) z :=
    ((hasDerivAt_pow 2 z).add_const (ε ^ 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε ^ 2))
      (z / Real.sqrt (z ^ 2 + ε ^ 2)) z :=
    (h1.sqrt (by positivity : z ^ 2 + ε ^ 2 ≠ 0)).congr_deriv (by field_simp)
  exact (h2.fun_sub (hasDerivAt_id z)).div_const 2

private lemma negMollExp_properties {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ negMollExp ε z ∧ negMollExp ε z ≤ |z| + ε ∧
    0 ≤ deriv (deriv (negMollExp ε)) z ∧
    (z ≤ 0 → 1 / 2 ≤ -deriv (negMollExp ε) z) ∧
    (0 < z → -deriv (negMollExp ε) z * z ≤ ε / 4) := by
  have hp : 0 < Real.sqrt (z ^ 2 + ε ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos hε))
  have hsq_eq : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have habs_le : |z| ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs z]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hsqrt_le : Real.sqrt (z ^ 2 + ε ^ 2) ≤ |z| + ε := by nlinarith [abs_nonneg z, sq_abs z]
  have hd2_eq : deriv (deriv (negMollExp ε)) z = ε ^ 2 / (2 * Real.sqrt (z ^ 2 + ε ^ 2) ^ 3) := by
    have hfn : deriv (negMollExp ε) = fun t ↦ (t / Real.sqrt (t ^ 2 + ε ^ 2) - 1) / 2 :=
      funext fun t ↦ (hasDerivAt_negMollExp hε t).deriv
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * z) z :=
      ((hasDerivAt_pow 2 z).add_const (ε ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2))
        (z / Real.sqrt (z ^ 2 + ε ^ 2)) z :=
      (h1.sqrt (by positivity : z ^ 2 + ε ^ 2 ≠ 0)).congr_deriv (by field_simp [hp.ne'])
    refine (((((hasDerivAt_id' z).div h2 hp.ne').sub_const 1).div_const 2).deriv).trans ?_
    field_simp [hp.ne']; nlinarith
  refine ⟨by dsimp [negMollExp]; linarith [le_abs_self z],
    by dsimp [negMollExp]; linarith [neg_abs_le z], by rw [hd2_eq]; positivity, ?_, ?_⟩
  · intro hz; rw [(hasDerivAt_negMollExp hε z).deriv]
    linarith [div_nonpos_of_nonpos_of_nonneg hz hp.le]
  · intro hz; rw [(hasDerivAt_negMollExp hε z).deriv]
    have hne : Real.sqrt (z ^ 2 + ε ^ 2) + z ≠ 0 := by linarith
    have h1 : (1 - z / Real.sqrt (z ^ 2 + ε ^ 2)) * z =
        ε ^ 2 * z / (Real.sqrt (z ^ 2 + ε ^ 2) * (Real.sqrt (z ^ 2 + ε ^ 2) + z)) := by
      field_simp [hp.ne', hne]; nlinarith
    have h2 : ε ^ 2 * z / (Real.sqrt (z ^ 2 + ε ^ 2) * (Real.sqrt (z ^ 2 + ε ^ 2) + z)) ≤
        ε / 2 := by
      have hden_ge : 2 * ε * z ≤ Real.sqrt (z ^ 2 + ε ^ 2) * (Real.sqrt (z ^ 2 + ε ^ 2) + z) := by
        nlinarith [sq_nonneg (z - ε), mul_nonneg hp.le hz.le]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith

private lemma entropyQTilde_lipschitz_exp {μ M w₁ w₂ : ℝ} (hμ : 0 < μ) (hw₁ : w₁ ≤ M)
    (hw₂ : w₂ ≤ M) :
    |entropyQTilde μ w₁ - entropyQTilde μ w₂| ≤ (Real.exp M + μ) * |w₁ - w₂| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp M + μ)
    (fun z _ ↦ (hasDerivAt_entropyQTilde μ z).differentiableAt)
    (fun z (hz : z ≤ M) ↦ by
      rw [Real.norm_eq_abs, (hasDerivAt_entropyQTilde μ z).deriv, abs_le]
      exact ⟨by linarith [Real.exp_pos z, Real.exp_pos M],
        by linarith [Real.exp_le_exp.mpr hz]⟩)
    (convex_Iic M) hw₁ hw₂
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt

private lemma branchNegMollExp_properties {ε μ C₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hμ : 0 < μ) (hC₀ : 0 < C₀) {v₀ : ℝ → ℝ} (hv₀_pos : ∀ x, 0 < v₀ x)
    (hv₀_c2 : ContDiff ℝ 2 v₀)
    (hw₀_bd : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀) :
    let B_wn : ℝ := max C₀ ((Real.exp C₀ + μ * C₀) / μ)
    let L_wn : ℝ := branchNegLip μ C₀
    let wn : ℝ → ℝ := fun x ↦ branchNegOf μ (Real.log (v₀ x))
    let wn_minus : ℝ → ℝ := fun x ↦ branchMoll ε wn x - L_wn * ε
    ContDiff ℝ 2 wn_minus ∧
      (∀ x, |wn x| ≤ B_wn) ∧
      (∀ x, |wn_minus x| ≤ B_wn + 2 * L_wn) ∧
      (∀ x, wn x - 2 * L_wn * ε ≤ wn_minus x ∧ wn_minus x ≤ wn x) ∧
      (∀ x, ε * |deriv (deriv wn_minus) x| ≤ (105 / 2) * L_wn) := by
  intro B_wn L_wn wn wn_minus
  have hL_wn_pos : 0 < L_wn := branchNegLip_pos μ C₀
  have hwn_bd : ∀ x, |wn x| ≤ B_wn := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := branchNegOf_log_bound hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd x
    exact abs_le.mpr ⟨by linarith [le_max_right C₀ ((Real.exp C₀ + μ * C₀) / μ)],
      hhi.trans (le_max_left _ _)⟩
  have hwn_lip : ∀ x y, |wn x - wn y| ≤ L_wn * |x - y| :=
    branchNegOf_log_lipschitz hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd
  have hm_c2 : ContDiff ℝ 2 (branchMoll ε wn) := contDiff_branchMoll hε hL_wn_pos.le hwn_lip
  refine ⟨hm_c2.sub contDiff_const, hwn_bd, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hm := abs_branchMoll_le_of_bdd hε hL_wn_pos.le hwn_lip hwn_bd x
    have h2 : |L_wn * ε| ≤ L_wn := by
      rw [abs_of_pos (mul_pos hL_wn_pos hε)]
      calc L_wn * ε ≤ L_wn * 1 := mul_le_mul_of_nonneg_left hε1 hL_wn_pos.le
        _ = L_wn := mul_one L_wn
    dsimp only [wn_minus]; linarith [abs_sub (branchMoll ε wn x) (L_wn * ε), hL_wn_pos]
  · have ha := abs_le.mp (abs_branchMoll_sub_le hε hL_wn_pos.le hwn_lip x)
    dsimp only [wn_minus]; constructor <;> linarith
  · have hfn : deriv wn_minus = deriv (branchMoll ε wn) := funext fun y ↦
      ((hm_c2.differentiable (by norm_num) y).hasDerivAt.sub_const (L_wn * ε)).deriv
    rw [hfn]
    exact abs_deriv2_branchMoll_le hε hL_wn_pos.le hwn_lip x

private lemma integral_moll_test_le_exp {ε μ C₀ R B_wn L_wn M₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : 0 < μ) (hC₀ : 0 < C₀) (hR : 0 < R)
    (hL_wn : 0 ≤ L_wn) (hC₀_M₁ : C₀ ≤ M₁)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    (hM₁_lo : ∀ s ≥ 0, ∀ x, -M₁ ≤ fullLogV v s x)
    {wn_minus : ℝ → ℝ} (hwnm_c2 : ContDiff ℝ 2 wn_minus)
    (hwnm_bd : ∀ x, |wn_minus x| ≤ B_wn + 2 * L_wn)
    (hwnm_le : ∀ x, wn_minus x ≤ branchNegOf μ (Real.log (v₀ x)))
    (hd2wnm_bd : ∀ x, ε * |deriv (deriv wn_minus) x| ≤ (105 / 2) * L_wn)
    {t : ℝ} (ht_pos : 0 < t) :
    (∫ x in (-2 * R)..(2 * R),
      (-deriv (negMollExp ε) (fullLogV v t x - wn_minus x)) *
        (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) *
        polyCutoffExp R x) ≤
      (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1)) * ε := by
  have ht : 0 ≤ t := ht_pos.le
  obtain ⟨_, _, _, _, hv₀_c2, hu₀_bd, hu₀_int, hu₀_int_le,
    hv₀_pos, _, _, _, hdw₀_bd, hw₀_bd⟩ := id hAssump
  let ψ : ℝ → ℝ := polyCutoffExp R
  obtain ⟨hψ_neg, hψ_pos, hdψ_neg, hdψ_pos, _, hψ_bd⟩ := polyCutoffExp_properties hR
  let z : ℝ → ℝ := fun x ↦ fullLogV v t x - wn_minus x
  have hw_c2 : ContDiff ℝ 2 (fullLogV v t) := h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht
  have hz_c2 : ContDiff ℝ 2 z := hw_c2.sub hwnm_c2
  have hw₀_le_all : ∀ x, Real.log (v₀ x) ≤ C₀ := fun x ↦
    (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
  have hz_bd : ∀ x, |z x| ≤ M₁ + B_wn + 2 * L_wn := fun x ↦ by
    have hlo := hM₁_lo t ht x
    have hhi := (h.1.fullLogV_le_branchPosOf hε hμ (fun y ↦ (hu₀_bd y).1.le) hv₀_pos ht x).1
    have hwnm := abs_le.mp (hwnm_bd x)
    dsimp only [z]; rw [abs_le]
    exact ⟨by linarith [hwnm.2], by linarith [hwnm.1, hw₀_le_all x]⟩
  have hd2z_eq : ∀ x, deriv (deriv z) x =
      deriv (deriv (fullLogV v t)) x - deriv (deriv wn_minus) x := fun x ↦ by
    have hfn : deriv z = fun y ↦ deriv (fullLogV v t) y - deriv wn_minus y := funext fun y ↦
      ((hw_c2.differentiable (by norm_num) y).hasDerivAt.fun_sub
        (hwnm_c2.differentiable (by norm_num) y).hasDerivAt).deriv
    rw [hfn]
    exact (((contDiff_two_deriv1_exp hw_c2).differentiable one_ne_zero x).hasDerivAt.fun_sub
      ((contDiff_two_deriv1_exp hwnm_c2).differentiable one_ne_zero x).hasDerivAt).deriv
  have hpde_ineq : ∀ x, ε ^ 2 * deriv (deriv z) x +
      (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) ≤
      ε * u₀ x + (C₀ + (105 / 2) * L_wn) * ε := fun x ↦ by
    have hpde := h.fullLogV_fisherKPP_pde hε.ne' hv₀_pos hv₀_c2 ht_pos x
    have hQ_eq : entropyQTilde μ (branchNegOf μ (Real.log (v₀ x))) =
        entropyQTilde μ (Real.log (v₀ x)) := entropyQTilde_branchNegOf hμ _
    have hQ_mono : entropyQTilde μ (branchNegOf μ (Real.log (v₀ x))) ≤
        entropyQTilde μ (wn_minus x) :=
      (strictAntiOn_entropyQTilde hμ).antitoneOn
        ((hwnm_le x).trans (branchNegOf_le_log μ _)) (branchNegOf_le_log μ _) (hwnm_le x)
    have hdt_le : ε * deriv (fun s ↦ fullLogV v s x) t ≤ 0 := by
      rw [(h.1.hasDerivAt_fullLogV_t hv₀_pos ht_pos x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hε.le
        (neg_nonpos.mpr (h.1.nonneg_u hε (fun y ↦ (hu₀_bd y).1.le) t ht x))
    have hd2_w₀ : ε ^ 2 * deriv (deriv (fun y ↦ Real.log (v₀ y))) x ≤ C₀ * ε := by
      calc ε ^ 2 * deriv (deriv (fun y ↦ Real.log (v₀ y))) x
          ≤ ε ^ 2 * |deriv (deriv (fun y ↦ Real.log (v₀ y))) x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg ε)
        _ = (ε * |deriv (deriv (fun y ↦ Real.log (v₀ y))) x|) * ε := by ring
        _ ≤ C₀ * ε := mul_le_mul_of_nonneg_right (hdw₀_bd x) hε.le
    have hd2_wnm : -(ε ^ 2 * deriv (deriv wn_minus) x) ≤ (105 / 2) * L_wn * ε := by
      calc -(ε ^ 2 * deriv (deriv wn_minus) x)
          = ε ^ 2 * (-deriv (deriv wn_minus) x) := by ring
        _ ≤ ε ^ 2 * |deriv (deriv wn_minus) x| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg ε)
        _ = (ε * |deriv (deriv wn_minus) x|) * ε := by ring
        _ ≤ (105 / 2) * L_wn * ε := mul_le_mul_of_nonneg_right (hd2wnm_bd x) hε.le
    have hsplit : ε ^ 2 * (deriv (deriv (fullLogV v t)) x - deriv (deriv wn_minus) x) =
        ε ^ 2 * deriv (deriv (fullLogV v t)) x - ε ^ 2 * deriv (deriv wn_minus) x := by ring
    rw [hd2z_eq x, hsplit]; linarith
  let F : ℝ → ℝ := fun x ↦ negMollExp ε (z x)
  have hF_c2 : ContDiff ℝ 2 F := (contDiff_negMollExp hε).comp hz_c2
  have hd2F_ge : ∀ x, (-deriv (negMollExp ε) (z x)) * deriv (deriv z) x ≥
      -deriv (deriv F) x := fun x ↦ by
    have hfn : deriv F = fun y ↦ deriv (negMollExp ε) (z y) * deriv z y := funext fun y ↦
      (((contDiff_negMollExp hε).differentiable (by norm_num) (z y)).hasDerivAt.comp y
        (hz_c2.differentiable (by norm_num) y).hasDerivAt).deriv
    have hd2 : deriv (deriv F) x =
        deriv (deriv (negMollExp ε)) (z x) * deriv z x * deriv z x +
          deriv (negMollExp ε) (z x) * deriv (deriv z) x := by
      rw [hfn]
      have h1 : HasDerivAt (fun y ↦ deriv (negMollExp ε) (z y))
          (deriv (deriv (negMollExp ε)) (z x) * deriv z x) x :=
        ((contDiff_two_deriv1_exp (contDiff_negMollExp hε)).differentiable
          one_ne_zero (z x)).hasDerivAt.comp x (hz_c2.differentiable (by norm_num) x).hasDerivAt
      have h2 := ((contDiff_two_deriv1_exp hz_c2).differentiable one_ne_zero x).hasDerivAt
      exact (h1.mul h2).deriv
    have h2nn : 0 ≤ deriv (deriv (negMollExp ε)) (z x) * deriv z x * deriv z x := by
      rw [show deriv (deriv (negMollExp ε)) (z x) * deriv z x * deriv z x =
        deriv (deriv (negMollExp ε)) (z x) * (deriv z x) ^ 2 by ring]
      exact mul_nonneg (negMollExp_properties hε (z x)).2.2.1 (sq_nonneg _)
    linarith
  let wneg : ℝ → ℝ := fun x ↦ -deriv (negMollExp ε) (z x)
  have hwneg_bd : ∀ x, 0 ≤ wneg x ∧ wneg x ≤ 1 := fun x ↦ by
    dsimp only [wneg]; rw [(hasDerivAt_negMollExp hε (z x)).deriv]
    have hp : 0 < Real.sqrt (z x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have habs : |z x| ≤ Real.sqrt (z x ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (z x)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hd1 : -1 ≤ z x / Real.sqrt (z x ^ 2 + ε ^ 2) := by
      rw [le_div_iff₀ hp]; linarith [neg_abs_le (z x)]
    have hd2 : z x / Real.sqrt (z x ^ 2 + ε ^ 2) ≤ 1 := by
      rw [div_le_one hp]; linarith [le_abs_self (z x)]
    constructor <;> linarith
  let g : ℝ → ℝ := fun x ↦
    wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x
  have hptwise : ∀ x ∈ Icc (-2 * R) (2 * R),
      g x ≤ 3 * ε * u₀ x + 3 * (C₀ + (105 / 2) * L_wn) * ε +
        ε ^ 2 * (deriv (deriv F) x * ψ x) := fun x hx ↦ by
    obtain ⟨hψ0, hψ3, _⟩ := hψ_bd x hx
    obtain ⟨hw0, hw1⟩ := hwneg_bd x
    have hwp : wneg x * ψ x ≤ 3 := (mul_le_mul hw1 hψ3 hψ0 zero_le_one).trans_eq (one_mul 3)
    have hmul := mul_le_mul_of_nonneg_left (hpde_ineq x) (mul_nonneg hw0 hψ0)
    have hF_term : -ε ^ 2 * deriv (deriv F) x * ψ x ≤
        wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd2F_ge x) (sq_nonneg ε)) hψ0
      linarith [show wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x) =
        ε ^ 2 * (wneg x * deriv (deriv z) x) * ψ x by ring]
    have hrhs1 : wneg x * ψ x * (ε * u₀ x) ≤ 3 * ε * u₀ x :=
      (mul_le_mul_of_nonneg_right hwp (mul_nonneg hε.le (hu₀_bd x).1.le)).trans_eq (by ring)
    have hrhs2 : wneg x * ψ x * ((C₀ + (105 / 2) * L_wn) * ε) ≤
        3 * (C₀ + (105 / 2) * L_wn) * ε :=
      (mul_le_mul_of_nonneg_right hwp (by positivity)).trans_eq (by ring)
    dsimp only [g]
    linarith [show wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x +
        (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x))) =
      wneg x * ψ x * (ε ^ 2 * deriv (deriv z) x) +
        wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x by ring,
      show wneg x * ψ x * (ε * u₀ x + (C₀ + (105 / 2) * L_wn) * ε) =
        wneg x * ψ x * (ε * u₀ x) + wneg x * ψ x * ((C₀ + (105 / 2) * L_wn) * ε) by ring]
  have hab : -2 * R ≤ 2 * R := by linarith
  have hwneg_cont : Continuous wneg := by
    have hfn : wneg = fun x ↦ -((z x / Real.sqrt (z x ^ 2 + ε ^ 2) - 1) / 2) :=
      funext fun x ↦ by dsimp only [wneg]; rw [(hasDerivAt_negMollExp hε (z x)).deriv]
    rw [hfn]
    have hz_cont := hz_c2.continuous
    have hne : ∀ x, Real.sqrt (z x ^ 2 + ε ^ 2) ≠ 0 := fun x ↦
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne'
    exact ((hz_cont.div ((hz_cont.pow 2).add continuous_const).sqrt hne).sub
      continuous_const |>.div_const 2).neg
  have hg_cont : Continuous g :=
    (hwneg_cont.mul ((continuous_entropyQTilde μ).comp hw_c2.continuous |>.sub
      ((continuous_entropyQTilde μ).comp hwnm_c2.continuous))).mul
      (contDiff_polyCutoffExp R).continuous
  have hFψ_cont : Continuous (fun x ↦ deriv (deriv F) x * ψ x) :=
    (contDiff_two_deriv2_cont_exp hF_c2).mul (contDiff_polyCutoffExp R).continuous
  have hu₀_int_2R : IntervalIntegrable u₀ volume (-2 * R) (2 * R) := hu₀_int.intervalIntegrable
  have hrhs_int : IntervalIntegrable
      (fun x ↦ 3 * ε * u₀ x + 3 * (C₀ + (105 / 2) * L_wn) * ε +
        ε ^ 2 * (deriv (deriv F) x * ψ x)) volume (-2 * R) (2 * R) :=
    ((hu₀_int_2R.const_mul (3 * ε)).add intervalIntegrable_const).add
      ((hFψ_cont.intervalIntegrable (-2 * R) (2 * R)).const_mul (ε ^ 2))
  have hmono := intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
    hrhs_int hptwise
  rw [intervalIntegral.integral_add
      ((hu₀_int_2R.const_mul (3 * ε)).add intervalIntegrable_const)
      ((hFψ_cont.intervalIntegrable (-2 * R) (2 * R)).const_mul (ε ^ 2)),
    intervalIntegral.integral_add (hu₀_int_2R.const_mul (3 * ε)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  have hu₀_2R_le : (∫ x in (-2 * R)..(2 * R), u₀ x) ≤ C₀ := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_le_integral hu₀_int
      (ae_of_all _ fun y ↦ (hu₀_bd y).1.le)).trans hu₀_int_le
  have hibp := integral_deriv2_mul_eq_integral_mul_deriv2_exp hF_c2 (contDiff_polyCutoffExp R) hab
    hψ_neg hψ_pos hdψ_neg hdψ_pos
  have hF_bd_int : (∫ x in (-2 * R)..(2 * R), F x * deriv (deriv ψ) x) ≤
      60 / R * (M₁ + B_wn + 2 * L_wn + 1) := by
    have h1 : ∀ x ∈ Icc (-2 * R) (2 * R),
        F x * deriv (deriv ψ) x ≤ (M₁ + B_wn + 2 * L_wn + 1) * (15 / R ^ 2) := fun x hx ↦ by
      obtain ⟨hF0, hF_le, _⟩ := negMollExp_properties hε (z x)
      have hF_m : F x ≤ M₁ + B_wn + 2 * L_wn + 1 := by dsimp only [F]; linarith [hz_bd x]
      have hd2ψ : deriv (deriv ψ) x ≤ 15 / R ^ 2 := (abs_le.mp (hψ_bd x hx).2.2).2
      exact (mul_le_mul_of_nonneg_left hd2ψ hF0).trans
        (mul_le_mul_of_nonneg_right hF_m (by positivity))
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hab
      ((hF_c2.continuous.mul
        (contDiff_two_deriv2_cont_exp (contDiff_polyCutoffExp R))).intervalIntegrable _ _)
      intervalIntegrable_const h1
    simp only [Pi.mul_apply] at h2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hcalc : (2 * R - -2 * R) * ((M₁ + B_wn + 2 * L_wn + 1) * (15 / R ^ 2)) =
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) := by field_simp [hR.ne']; ring
    linarith
  have hM_tot_nn : 0 ≤ M₁ + B_wn + 2 * L_wn + 1 := by
    have := (negMollExp_properties hε (z 0)).1
    have := (negMollExp_properties hε (z 0)).2.1
    dsimp only [F] at *; linarith [hz_bd 0]
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  have hF_eps : ε ^ 2 * (∫ x in (-2 * R)..(2 * R), deriv (deriv F) x * ψ x) ≤
      60 / R * (M₁ + B_wn + 2 * L_wn + 1) * ε := by
    rw [hibp]
    exact (mul_le_mul_of_nonneg_left hF_bd_int (sq_nonneg ε)).trans
      ((mul_le_mul_of_nonneg_right hε_sq (by positivity)).trans_eq (by ring))
  have hu₀_term : 3 * ε * (∫ x in (-2 * R)..(2 * R), u₀ x) ≤ 3 * C₀ * ε :=
    (mul_le_mul_of_nonneg_left hu₀_2R_le (by positivity)).trans_eq (by ring)
  have hconst_term : 3 * (C₀ + (105 / 2) * L_wn) * ((2 * R - -2 * R) • ε) =
      12 * R * (C₀ + (105 / 2) * L_wn) * ε := by rw [smul_eq_mul]; ring
  exact hmono.trans (by linarith)

/-- Explicit-constant local entropy dissipation estimate (`\label{lm:wbd}`, `\eqref{boundweps1}`):
for every $0 < \varepsilon \le 1$, $R > 0$, and $t \ge 0$,
$\int_{-R}^R |\widetilde{Q}_\mu(w_\varepsilon(t, x)) - \widetilde{Q}_\mu(w_\varepsilon^0(x))|
\mathbf{1}_{\{w_\varepsilon \le w_{-,\varepsilon}^0\}}\,dx \le C_R \varepsilon$,
with $C_R = \mathrm{entropyNegExplicitBound}(\mu, C_0, R)$ explicit and independent of
$\varepsilon$ and $t$. -/
theorem IsClassicalFullSol.integral_entropyQTilde_neg_explicit {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsClassicalFullSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in (-R)..R,
      |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
          (fullLogV v t x)) ≤ entropyNegExplicitBound μ C₀ R * ε := by
  obtain ⟨hε, hμ, hC₀, _, hv₀_c2, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : ∀ x,
        |entropyQTilde μ (fullLogV v 0 x) - entropyQTilde μ (Real.log (v₀ x))| *
          Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
            (fullLogV v 0 x) = 0 := fun x ↦ by simp [fullLogV_def, h.1.v_zero x]
    simp only [hzero, intervalIntegral.integral_zero]
    exact mul_nonneg (entropyNegExplicitBound_pos hμ hC₀ hR).le hε.le
  rw [entropyNegExplicitBound_def]; dsimp only
  set B_wn : ℝ := max C₀ ((Real.exp C₀ + μ * C₀) / μ)
  set L_wn : ℝ := branchNegLip μ C₀
  set L : ℝ := Real.exp C₀ + μ
  set B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  set M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  have hL_wn_pos : 0 < L_wn := branchNegLip_pos μ C₀
  have hL_pos : 0 < L := by positivity
  have hC₀_M₁ : C₀ ≤ M₁ := le_max_left _ _
  obtain ⟨hwnm_c2, _, hwnm_bd, hwnm_range, hd2wnm_bd⟩ :=
    branchNegMollExp_properties hε hε1 hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd
  let wn : ℝ → ℝ := fun x ↦ branchNegOf μ (Real.log (v₀ x))
  let wn_minus : ℝ → ℝ := fun x ↦ branchMoll ε wn x - L_wn * ε
  have hM₁_lo : ∀ s ≥ 0, ∀ x, -M₁ ≤ fullLogV v s x := fun s hs x ↦
    (h.fullLogV_lower_bound hε1 hAssump s hs x).1
  let ψ : ℝ → ℝ := polyCutoffExp R
  obtain ⟨_, _, _, _, hψ_ge1, hψ_bd⟩ := polyCutoffExp_properties hR
  let z : ℝ → ℝ := fun x ↦ fullLogV v t x - wn_minus x
  let wneg : ℝ → ℝ := fun x ↦ -deriv (negMollExp ε) (z x)
  let g : ℝ → ℝ := fun x ↦
    wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x
  have hg_int_le : (∫ x in (-2 * R)..(2 * R), g x) ≤
      (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1)) * ε :=
    integral_moll_test_le_exp hε hε1 hμ hC₀ hR hL_wn_pos.le hC₀_M₁ h hAssump hM₁_lo
      hwnm_c2 hwnm_bd (fun x ↦ (hwnm_range x).2) hd2wnm_bd ht_pos
  have hw_c2 : ContDiff ℝ 2 (fullLogV v t) := h.contDiff_fullLogV_x hv₀_pos hv₀_c2 ht
  have hz_c2 : ContDiff ℝ 2 z := hw_c2.sub hwnm_c2
  have hw₀_le_all : ∀ x, Real.log (v₀ x) ≤ C₀ := fun x ↦
    (abs_le.mp (by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] :
        |Real.log (v₀ x)| ≤ C₀)).2
  have hwn_le_C₀ : ∀ x, wn x ≤ C₀ := fun x ↦
    (branchNegOf_log_bound hμ hC₀ hv₀_pos hv₀_c2 hw₀_bd x).2
  have hwnm_le_log : ∀ x, wn_minus x ≤ Real.log μ := fun x ↦
    (hwnm_range x).2.trans (branchNegOf_le_log μ _)
  have hwnm_le_C₀ : ∀ x, wn_minus x ≤ C₀ := fun x ↦ (hwnm_range x).2.trans (hwn_le_C₀ x)
  have hwneg_cont : Continuous wneg := by
    have hfn : wneg = fun x ↦ -((z x / Real.sqrt (z x ^ 2 + ε ^ 2) - 1) / 2) :=
      funext fun x ↦ by dsimp only [wneg]; rw [(hasDerivAt_negMollExp hε (z x)).deriv]
    rw [hfn]
    have hz_cont := hz_c2.continuous
    have hne : ∀ x, Real.sqrt (z x ^ 2 + ε ^ 2) ≠ 0 := fun x ↦
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne'
    exact ((hz_cont.div ((hz_cont.pow 2).add continuous_const).sqrt hne).sub
      continuous_const |>.div_const 2).neg
  have hwneg_bd : ∀ x, 0 ≤ wneg x ∧ wneg x ≤ 1 := fun x ↦ by
    dsimp only [wneg]; rw [(hasDerivAt_negMollExp hε (z x)).deriv]
    have hp : 0 < Real.sqrt (z x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have habs : |z x| ≤ Real.sqrt (z x ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs (z x)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hd1 : -1 ≤ z x / Real.sqrt (z x ^ 2 + ε ^ 2) := by
      rw [le_div_iff₀ hp]; linarith [neg_abs_le (z x)]
    have hd2 : z x / Real.sqrt (z x ^ 2 + ε ^ 2) ≤ 1 := by
      rw [div_le_one hp]; linarith [le_abs_self (z x)]
    constructor <;> linarith
  have hg_cont : Continuous g :=
    (hwneg_cont.mul ((continuous_entropyQTilde μ).comp hw_c2.continuous |>.sub
      ((continuous_entropyQTilde μ).comp hwnm_c2.continuous))).mul
      (contDiff_polyCutoffExp R).continuous
  let gpos : ℝ → ℝ := fun x ↦ g x + (3 / 4) * L * ε
  have hgpos_nn : ∀ x ∈ Icc (-2 * R) (2 * R), 0 ≤ gpos x := fun x hx ↦ by
    obtain ⟨hψ0, hψ3, _⟩ := hψ_bd x hx
    obtain ⟨hw0, _⟩ := hwneg_bd x
    dsimp only [gpos, g]
    rcases le_or_gt (z x) 0 with hz_le | hz_gt
    · have hw_le_wnm : fullLogV v t x ≤ wn_minus x := sub_nonpos.mp hz_le
      have hQ_ge : 0 ≤ entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x) :=
        sub_nonneg.mpr ((strictAntiOn_entropyQTilde hμ).antitoneOn
          (hw_le_wnm.trans (hwnm_le_log x)) (hwnm_le_log x) hw_le_wnm)
      have hg_nn : 0 ≤
          wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x :=
        mul_nonneg (mul_nonneg hw0 hQ_ge) hψ0
      positivity
    · have hw_hi : fullLogV v t x ≤ C₀ :=
        (h.1.fullLogV_le_branchPosOf hε hμ (fun y ↦ (hu₀_bd y).1.le) hv₀_pos ht x).1.trans
          (hw₀_le_all x)
      have hlip : |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)| ≤ L * z x := by
        have h1 := entropyQTilde_lipschitz_exp hμ hw_hi (hwnm_le_C₀ x)
        dsimp only [z] at hz_gt ⊢; rwa [abs_of_pos hz_gt] at h1
      have hwz : wneg x * z x ≤ ε / 4 := (negMollExp_properties hε (z x)).2.2.2.2 hz_gt
      have habs_g :
          |wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x| ≤
            (3 / 4) * L * ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hψ0]
        calc wneg x * |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)| * ψ x
            ≤ wneg x * (L * z x) * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlip hw0) hψ3 hψ0 (by positivity)
          _ = 3 * L * (wneg x * z x) := by ring
          _ ≤ 3 * L * (ε / 4) := mul_le_mul_of_nonneg_left hwz (by positivity)
          _ = (3 / 4) * L * ε := by ring
      linarith [(abs_le.mp habs_g).1]
  have hdom_R : ∀ x ∈ Icc (-R) R,
      (1 / 2) * (|entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (wn x)) (fun _ ↦ (1 : ℝ)) (fullLogV v t x)) ≤
        gpos x + L * L_wn * ε := fun x hx ↦ by
    have hx2 : x ∈ Icc (-2 * R) (2 * R) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hψ1 : 1 ≤ ψ x := hψ_ge1 x hx
    have hQ_eq : entropyQTilde μ (wn x) = entropyQTilde μ (Real.log (v₀ x)) :=
      entropyQTilde_branchNegOf hμ _
    have hQ_diff : |entropyQTilde μ (wn_minus x) - entropyQTilde μ (wn x)| ≤ 2 * L * L_wn * ε := by
      have habs : |wn_minus x - wn x| ≤ 2 * L_wn * ε := abs_le.mpr
        ⟨by linarith [(hwnm_range x).1, (hwnm_range x).2, mul_nonneg hL_wn_pos.le hε.le],
         by linarith [(hwnm_range x).1, (hwnm_range x).2, mul_nonneg hL_wn_pos.le hε.le]⟩
      exact (entropyQTilde_lipschitz_exp hμ (hwnm_le_C₀ x) (hwn_le_C₀ x)).trans
        ((mul_le_mul_of_nonneg_left habs hL_pos.le).trans_eq (by ring))
    by_cases hw_mem : fullLogV v t x ∈ Iic (wn x)
    · rw [Set.indicator_of_mem hw_mem, mul_one]
      have hQ_ge_wn : 0 ≤ entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x) :=
        sub_nonneg.mpr ((strictAntiOn_entropyQTilde hμ).antitoneOn
          (hw_mem.trans (branchNegOf_le_log μ _)) (branchNegOf_le_log μ _) hw_mem)
      have habs_eq : |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| =
          entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x) := by
        rw [← hQ_eq, abs_of_nonneg hQ_ge_wn]
      rw [habs_eq]
      rcases le_or_gt (fullLogV v t x) (wn_minus x) with hw_le_m | hm_lt_w
      · have hw_half : 1 / 2 ≤ wneg x :=
          (negMollExp_properties hε (z x)).2.2.2.1 (sub_nonpos.mpr hw_le_m)
        have hQ_ge_m : 0 ≤ entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x) :=
          sub_nonneg.mpr ((strictAntiOn_entropyQTilde hμ).antitoneOn
            (hw_le_m.trans (hwnm_le_log x)) (hwnm_le_log x) hw_le_m)
        dsimp only [gpos, g]
        have h1 : (1 / 2) * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) ≤
            wneg x * (entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn_minus x)) * ψ x :=
          (mul_le_mul_of_nonneg_right hw_half hQ_ge_m).trans
            ((mul_one _).symm.le.trans
              (mul_le_mul_of_nonneg_left hψ1 (mul_nonneg (hwneg_bd x).1 hQ_ge_m)))
        linarith [(abs_le.mp hQ_diff).2, show 0 ≤ (3 / 4) * L * ε by positivity]
      · have hlip : |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (wn x)| ≤
            2 * L * L_wn * ε := by
          have habs : |fullLogV v t x - wn x| ≤ 2 * L_wn * ε := abs_le.mpr
            ⟨by linarith [(hwnm_range x).1, mem_Iic.mp hw_mem, mul_nonneg hL_wn_pos.le hε.le],
             by linarith [(hwnm_range x).1, mem_Iic.mp hw_mem, mul_nonneg hL_wn_pos.le hε.le]⟩
          exact (entropyQTilde_lipschitz_exp hμ (hw_mem.trans (hwn_le_C₀ x))
            (hwn_le_C₀ x)).trans ((mul_le_mul_of_nonneg_left habs hL_pos.le).trans_eq (by ring))
        linarith [(abs_le.mp hlip).2, hgpos_nn x hx2]
    · rw [Set.indicator_of_notMem hw_mem, mul_zero, mul_zero]
      linarith [hgpos_nn x hx2, show 0 ≤ L * L_wn * ε by positivity]
  have hint_R : IntervalIntegrable
      (fun x ↦ (1 / 2) * (|entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (wn x)) (fun _ ↦ (1 : ℝ)) (fullLogV v t x)))
      volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hbase_int : IntegrableOn
        (fun x ↦ |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))|)
        (Ioc (-R) R) volume :=
      ((((continuous_entropyQTilde μ).comp hw_c2.continuous).sub
        ((continuous_entropyQTilde μ).comp
          (hv₀_c2.continuous.log fun y ↦ (hv₀_pos y).ne'))).abs).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    let indFn : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) *
      Set.indicator (Iic (wn x)) (fun _ ↦ (1 : ℝ)) (fullLogV v t x)
    have hind_meas : AEStronglyMeasurable indFn (volume.restrict (Ioc (-R) R)) := by
      have hm : Measurable indFn := by
        have heq : indFn = fun x ↦ (1 / 2 : ℝ) * if fullLogV v t x ≤ wn x then 1 else 0 := by
          funext x; simp [indFn, Set.indicator_apply]
        rw [heq]
        have hwn_meas : Measurable wn :=
          (continuous_branchNegOf μ |>.comp
            (hv₀_c2.continuous.log fun y ↦ (hv₀_pos y).ne')).measurable
        exact measurable_const.mul (Measurable.ite
          (measurableSet_le hw_c2.continuous.measurable hwn_meas)
          measurable_const measurable_const)
      exact hm.aestronglyMeasurable
    have hbdd := hbase_int.bdd_mul (c := (1 / 2 : ℝ)) hind_meas (ae_of_all _ fun x ↦ by
      dsimp only [indFn]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      by_cases hm : fullLogV v t x ∈ Iic (wn x)
      · rw [Set.indicator_of_mem hm]; norm_num
      · rw [Set.indicator_of_notMem hm]; norm_num)
    exact hbdd.congr (ae_of_all _ fun x ↦ by dsimp only [indFn]; ring)
  have hgpos_cont : Continuous gpos := hg_cont.add continuous_const
  let gpos1 : ℝ → ℝ := fun x ↦ gpos x + L * L_wn * ε
  have hgpos1_cont : Continuous gpos1 := hgpos_cont.add continuous_const
  have hstep1 := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) hint_R
    (hgpos1_cont.intervalIntegrable (-R) R) hdom_R
  have hstep1_add : (∫ x in (-R)..R, gpos1 x) =
      (∫ x in (-R)..R, gpos x) + 2 * R * L * L_wn * ε := by
    dsimp only [gpos1]
    rw [intervalIntegral.integral_add (hgpos_cont.intervalIntegrable (-R) R)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hstep2 : (∫ x in (-R)..R, gpos x) ≤ ∫ x in (-2 * R)..(2 * R), gpos x := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R)]
    exact setIntegral_mono_set (hgpos_cont.integrableOn_Ioc (μ := volume))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hgpos_nn x ⟨hx.1.le, hx.2⟩)
      (Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hgpos_int : (∫ x in (-2 * R)..(2 * R), gpos x) =
      (∫ x in (-2 * R)..(2 * R), g x) + 3 * R * L * ε := by
    dsimp only [gpos]
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_const_mul] at hstep1
  have hdouble : (∫ x in (-R)..R,
      |entropyQTilde μ (fullLogV v t x) - entropyQTilde μ (Real.log (v₀ x))| *
        Set.indicator (Iic (branchNegOf μ (Real.log (v₀ x)))) (fun _ ↦ (1 : ℝ))
          (fullLogV v t x)) ≤
      2 * (3 * C₀ + 12 * R * (C₀ + (105 / 2) * L_wn) +
        60 / R * (M₁ + B_wn + 2 * L_wn + 1) + 3 * R * L + 2 * R * L * L_wn) * ε := by
    dsimp only [wn] at hstep1
    linarith
  linarith [hε.le]

end

end Papers.arxiv_2209_00100
