module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.NovikovParametric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Scaling Similarity Solution of Novikov's Equation and Exact Asymptotics

This module formalizes Example 3.10 (`\label{vnsimexa}`, lines 2207–2308) of L. E. Barnes,
A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of peakon equations:
integrable cubic equations* (`arXiv:2205.14767v1`), under standard Lean axioms:
1. The simplest algebraic solution $P_0(Z) = (Z / 3)^{1/4}$ of the negative Kaup–Kupershmidt
   Painlevé III ODE at $a = 0$ ($\alpha = 1 / 2$), together with the induced solutions $R_0(Z)$
   and $Q_0(Z)$.
2. The parametric scaling similarity curve $(U(\eta), z(\eta))$ in the
   Painlevé III independent variable $\eta = 4 (Z / 3)^{3/4} > 1 / 2$, with strictly positive
   hodograph derivative $z'(\eta) = \frac{2\eta}{2\eta - 1}$ matching $Q_0(Z)^{-1}\,\mathrm{d}Z$.
3. The Bäcklund-shifted algebraic solution $P_3$, the reduced Kaup–Kupershmidt fields $V_0$ and
   $V_3$, the tau functions $\tau_0$ and $\tau_3$, and the tau-ratio coordinate formula
   $\tfrac{1}{2}(\log \tau_3 - \log \tau_0) = z(\eta)$.
4. Global smooth coordinate inversion $z : (1 / 2, \infty) \xrightarrow{\sim} \mathbb{R}$ and the
   global $C^\infty$ similarity profile $U_{\mathrm{alg}} : \mathbb{R} \to \mathbb{R}$ solving the
   third-order Novikov similarity ODE on all of $\mathbb{R}$ and Novikov's spacetime PDE on
   $\mathbb{R} \times (0, \infty)$.
5. Exact leading-order exponential asymptotics as $\eta \to (1 / 2)^+$ / $z \to -\infty$,
leading-order square-root asymptotics, coordinate reversion, and refined
   $o(z^{-1})$ asymptotics as $\eta \to +\infty$ / $z \to +\infty$.

## Main declarations
* `Papers.arxiv_2205_14767.novikovSimAlgP0`, `Papers.arxiv_2205_14767.novikovSimAlgR0`,
  `Papers.arxiv_2205_14767.novikovSimAlgQ0`, `Papers.arxiv_2205_14767.novikovSimAlgU`,
  `Papers.arxiv_2205_14767.novikovSimAlgZ`, `Papers.arxiv_2205_14767.novikovSimAlgP3`,
  `Papers.arxiv_2205_14767.novikovSimAlgV0Eta`, `Papers.arxiv_2205_14767.novikovSimAlgV3Eta`,
  `Papers.arxiv_2205_14767.novikovSimAlgTau0`, `Papers.arxiv_2205_14767.novikovSimAlgTau3`,
  `Papers.arxiv_2205_14767.novikovSimCoordZFromTau_algTau`.
* `Papers.arxiv_2205_14767.novikovSimAlgEtaInv`, `Papers.arxiv_2205_14767.novikovSimAlgProfile`,
  `Papers.arxiv_2205_14767.contDiff_novikovSimAlgProfile`,
  `Papers.arxiv_2205_14767.novikovSimAlgProfile_solves_thirdOrderODE`,
  `Papers.arxiv_2205_14767.novikovSimAlgProfile_solves_novikovPDE`.
* `Papers.arxiv_2205_14767.tendsto_novikovSimAlgProfile_div_exp_atBot`,
  `Papers.arxiv_2205_14767.tendsto_novikovSimAlgZ_reversion_atTop`,
  `Papers.arxiv_2205_14767.tendsto_novikovSimAlgU_refined_atTop`,
  `Papers.arxiv_2205_14767.tendsto_novikovSimAlgProfile_refined_atTop`.

## Source correspondence
* Example 3.10 (`\label{vnsimexa}`, $P_0, R_0, Q_0$) $\leftrightarrow$ `novikovSimAlgP0`,
  `novikovSimAlgP0_solves_kkPainleveIIIODE`, `novikovSimRFromKKP_algP0`,
  `novikovSimAlgR0_solves_secondOrderRODE`, `novikovSimQFromR_algR0`, `novikovSimAlgQ0_pos_iff`.
* Example 3.10 (`\label{Uzparamvn}`, parametric curve, $P_3, V_0, V_3, \tau_0, \tau_3$)
  $\leftrightarrow$ `novikovSimProfileU_algR0_zFromEta`, `hasDerivAt_novikovSimAlgZ_etaCoord`,
  `novikovSimBacklundShift3_algP0`, `novikovSimAlgP3_solves_kkPainleveIIIODE`,
  `novikovSimKKFieldA_algP0_zFromEta`, `novikovSimKKFieldA_algP3_zFromEta`,
  `isNovikovKKTau_algTau0`, `isNovikovKKTau_algTau3`, `novikovSimCoordZFromTau_algTau`,
  `novikovSimAlgProfile_solves_thirdOrderODE`, `novikovSimAlgProfile_solves_novikovPDE`.
* Example 3.10 (`\label{vnexpasy}` and `\label{Ubetter}`, exact asymptotics) $\leftrightarrow$
  `tendsto_novikovSimAlgU_div_exp_nhdsGT_half`, `tendsto_novikovSimAlgProfile_div_exp_atBot`,
  `tendsto_novikovSimAlgU_div_sqrt_z_atTop`, `tendsto_novikovSimAlgZ_reversion_atTop`,
  `tendsto_novikovSimAlgU_refined_atTop`, `tendsto_novikovSimAlgProfile_refined_atTop`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Set
open scoped Topology Real ContDiff
namespace Papers.arxiv_2205_14767
private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hne
private theorem hasDerivAt_scomp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun y ↦ g (f y)) (g' * f') x := hg.comp x hf
private theorem diffAt_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : DifferentiableAt ℝ f x :=
  (hf.of_le hn).differentiableAt one_ne_zero
private theorem diffAt_deriv_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.of_le hn).derivWithin
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
private theorem diffAt_deriv2_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 3 ≤ n) : DifferentiableAt ℝ (deriv (deriv f)) x :=
  (((hf.of_le hn).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).derivWithin
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
private theorem quarter_powers_aux {Z : ℝ} (hZ : 0 < Z) :
    let q := (Z / 3) ^ (1 / 4 : ℝ)
    0 < q ∧ Z = 3 * q ^ 4 ∧ novikovSimEtaCoord Z = 4 * q ^ 3 ∧
      (Z / 3) ^ (1 / 2 : ℝ) = q ^ 2 ∧ (Z / 3) ^ (3 / 4 : ℝ) = q ^ 3 ∧
      (Z / 3) ^ (-1 / 4 : ℝ) = q⁻¹ ∧ (Z / 3) ^ (-1 / 2 : ℝ) = (q ^ 2)⁻¹ ∧
      (Z / 3) ^ (-3 / 4 : ℝ) = (q ^ 3)⁻¹ ∧
      (2 : ℝ) ^ (1 / 3 : ℝ) * novikovSimEtaCoord Z ^ (-8 / 3 : ℝ) = 1 / (32 * q ^ 8) := by
  dsimp only
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, hZ_eq, hη_eq, hqm1, hqm3⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hZ3 : 0 ≤ Z / 3 := by positivity
  have hq2 : (Z / 3) ^ (1 / 2 : ℝ) = q ^ 2 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ3, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
  have hq3 : (Z / 3) ^ (3 / 4 : ℝ) = q ^ 3 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ3, show (1 / 4 : ℝ) * (3 : ℕ) = 3 / 4 by norm_num]
  have hqm2 : (Z / 3) ^ (-1 / 2 : ℝ) = (q ^ 2)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hZ3, hq2]
  have hpow8 :
      (2 : ℝ) ^ (1 / 3 : ℝ) * novikovSimEtaCoord Z ^ (-8 / 3 : ℝ) = 1 / (32 * q ^ 8) := by
    have h4pow : (4 : ℝ) ^ (-8 / 3 : ℝ) = (2 : ℝ) ^ (-16 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (-8 / 3 : ℝ) = -16 / 3 by norm_num]
    have hq8 : (q ^ 3) ^ (-8 / 3 : ℝ) = (q ^ 8)⁻¹ := by
      rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hq_pos.le,
        show ((3 : ℕ) : ℝ) * (-8 / 3 : ℝ) = -((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hq_pos.le, Real.rpow_natCast]
    have h2pow : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-16 / 3 : ℝ) = 1 / 32 := by
      rw [← Real.rpow_add (by norm_num), show (1 / 3 + -16 / 3 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    rw [hη_eq, Real.mul_rpow (by norm_num) (by positivity), h4pow, hq8, ← mul_assoc, h2pow]
    field_simp [hq_pos.ne']
  exact ⟨hq_pos, hZ_eq, hη_eq, hq2, hq3, hqm1, hqm2, hqm3, hpow8⟩
/-! ### 1. Algebraic Seed $P_0, R_0, Q_0$ at $a = 0, \alpha = 1 / 2$ -/
/-- At parameter $a = 0$, the scaling parameter $\alpha(a) = \tfrac{1}{3} a + \tfrac{1}{2}$ equals
$1 / 2$. -/
@[grind =] theorem novikovSimAlphaFromA_zero : novikovSimAlphaFromA 0 = 1 / 2 := by
  rw [novikovSimAlphaFromA_def]; ring
/-- Simplest algebraic solution $P_0(Z) = (Z / 3)^{1/4}$ of the negative Kaup–Kupershmidt
Painlevé III ODE at $a = 0$. -/
def novikovSimAlgP0 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 4 : ℝ)
theorem novikovSimAlgP0_def : novikovSimAlgP0 = fun Z ↦ (Z / 3) ^ (1 / 4 : ℝ) := by rfl
@[simp, grind =] theorem novikovSimAlgP0_apply (Z : ℝ) :
    novikovSimAlgP0 Z = (Z / 3) ^ (1 / 4 : ℝ) := by rfl
/-- Positivity of $P_0(Z) = (Z / 3)^{1/4}$ for $Z > 0$. -/
theorem novikovSimAlgP0_pos {Z : ℝ} (hZ : 0 < Z) : 0 < novikovSimAlgP0 Z := by
  rw [novikovSimAlgP0_apply]; exact Real.rpow_pos_of_pos (by positivity) _
/-- $P_0(Z)$ corresponds to the constant Painlevé III solution $\hat{w} \equiv 1$ via
`novikovSimPFromHatW`. -/
theorem novikovSimAlgP0_eq_pFromHatW_one (Z : ℝ) :
    novikovSimAlgP0 Z = novikovSimPFromHatW (fun _ ↦ 1) Z := by
  rw [novikovSimAlgP0_apply, novikovSimPFromHatW_def, mul_one]
/-- Smoothness of `novikovSimAlgP0` on $(0, \infty)$. -/
theorem contDiffAt_novikovSimAlgP0 {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ ∞ novikovSimAlgP0 Z := by
  rw [novikovSimAlgP0_def]
  exact (contDiffAt_id.div_const 3).rpow_const_of_ne (by positivity : 0 < Z / 3).ne'
/-- First derivative $P_0'(Z) = \tfrac{1}{12} (Z / 3)^{-3/4}$ for $Z > 0$. -/
theorem hasDerivAt_novikovSimAlgP0 {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt novikovSimAlgP0 (1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ)) Z := by
  rw [novikovSimAlgP0_def]
  exact (((hasDerivAt_id' Z).div_const 3).rpow_const (p := (1 / 4 : ℝ))
    (Or.inl (by positivity))).congr_deriv (by rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by ring]; ring)
/-- For all $Z > 0$, $P_0(Z) = (Z / 3)^{1/4}$ solves `novikovSimKKPainleveIIIODE 0`. -/
theorem novikovSimAlgP0_solves_kkPainleveIIIODE {Z : ℝ} (hZ : 0 < Z) :
    novikovSimKKPainleveIIIODE 0 novikovSimAlgP0 Z := by
  have hd1_ev : deriv novikovSimAlgP0 =ᶠ[𝓝 Z] fun Y ↦ 1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ) := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY using (hasDerivAt_novikovSimAlgP0 hY).deriv
  have hd2 : deriv (deriv novikovSimAlgP0) Z = -1 / 48 * (Z / 3) ^ (-7 / 4 : ℝ) := by
    rw [hd1_ev.deriv_eq]
    exact (((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (-3 / 4 : ℝ))
      (Or.inl (by positivity))).const_mul (1 / 12 : ℝ)).congr_deriv
      (by rw [show (-3 / 4 - 1 : ℝ) = -7 / 4 by ring]; ring)).deriv
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, _, _, _, _, _, hqm3, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hqm7 : (Z / 3) ^ (-7 / 4 : ℝ) = (q ^ 7)⁻¹ := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (7 : ℕ) = 7 / 4 by norm_num,
      show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by ring, Real.rpow_neg (by positivity)]
  rw [novikovSimKKPainleveIIIODE_iff, hd2, (hasDerivAt_novikovSimAlgP0 hZ).deriv, hqm3, hqm7,
    novikovSimAlgP0_apply, show (Z / 3) ^ (1 / 4 : ℝ) = q from rfl, hZ_eq]
  field_simp [hq_pos.ne']; ring
/-- Algebraic solution $R_0(Z) = (Z / 3)^{-1/4}\big((Z / 3)^{3/4} - \tfrac{1}{4}\big)$ of the
second-order $R(Z)$ ODE at $\alpha = 1 / 2$. -/
def novikovSimAlgR0 (Z : ℝ) : ℝ :=
  (Z / 3) ^ (-1 / 4 : ℝ) * ((Z / 3) ^ (3 / 4 : ℝ) - 1 / 4)
theorem novikovSimAlgR0_def :
    novikovSimAlgR0 = fun Z ↦ (Z / 3) ^ (-1 / 4 : ℝ) * ((Z / 3) ^ (3 / 4 : ℝ) - 1 / 4) := by rfl
@[simp, grind =] theorem novikovSimAlgR0_apply (Z : ℝ) :
    novikovSimAlgR0 Z = (Z / 3) ^ (-1 / 4 : ℝ) * ((Z / 3) ^ (3 / 4 : ℝ) - 1 / 4) := by rfl
/-- Expanded power-law form $R_0(Z) = (Z / 3)^{1/2} - \tfrac{1}{4}(Z / 3)^{-1/4}$ for $Z > 0$. -/
theorem novikovSimAlgR0_eq_sub {Z : ℝ} (hZ : 0 < Z) :
    novikovSimAlgR0 Z = (Z / 3) ^ (1 / 2 : ℝ) - 1 / 4 * (Z / 3) ^ (-1 / 4 : ℝ) := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, _, _, hq2, hq3, hqm1, _, _, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  rw [novikovSimAlgR0_apply, hqm1, hq3, hq2]; field_simp [hq_pos.ne']
/-- Smoothness of `novikovSimAlgR0` on $(0, \infty)$. -/
theorem contDiffAt_novikovSimAlgR0 {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ ∞ novikovSimAlgR0 Z := by
  rw [novikovSimAlgR0_def]
  have hZ3 : Z / 3 ≠ 0 := (by positivity : 0 < Z / 3).ne'
  exact ((contDiffAt_id.div_const 3).rpow_const_of_ne hZ3).mul
    (((contDiffAt_id.div_const 3).rpow_const_of_ne hZ3).sub contDiffAt_const)
/-- Applying `novikovSimRFromKKP 0` to $P_0$ yields $R_0(Z)$ for all $Z > 0$. -/
theorem novikovSimRFromKKP_algP0 {Z : ℝ} (hZ : 0 < Z) :
    novikovSimRFromKKP 0 novikovSimAlgP0 Z = novikovSimAlgR0 Z := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, _, _, hq3, hqm1, _, hqm3, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hP0 : novikovSimAlgP0 Z = q := novikovSimAlgP0_apply Z
  have hR0 : novikovSimAlgR0 Z = q⁻¹ * (q ^ 3 - 1 / 4) := by
    rw [novikovSimAlgR0_apply, hqm1, hq3]
  rw [novikovSimRFromKKP_def, (hasDerivAt_novikovSimAlgP0 hZ).deriv, hqm3, hP0, hR0, hZ_eq]
  field_simp [hq_pos.ne']; ring
/-- Factorization $3 R_0(Z)^2 - Z = -\tfrac{3}{16}(Z / 3)^{-1/2}(2\eta(Z) - 1)$ for $Z > 0$. -/
theorem novikovSimAlgR0_three_sq_sub_eq {Z : ℝ} (hZ : 0 < Z) :
    3 * novikovSimAlgR0 Z ^ 2 - Z =
      -3 / 16 * (Z / 3) ^ (-1 / 2 : ℝ) * (2 * novikovSimEtaCoord Z - 1) := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, hη_eq, _, hq3, hqm1, hqm2, _, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hR0 : novikovSimAlgR0 Z = q⁻¹ * (q ^ 3 - 1 / 4) := by
    rw [novikovSimAlgR0_apply, hqm1, hq3]
  rw [hR0, hqm2, hη_eq, hZ_eq]; field_simp [hq_pos.ne']; ring
/-- For $Z > 0$, the denominator $3 R_0(Z)^2 - Z$ is nonzero iff $\eta(Z) \neq 1 / 2$. -/
theorem novikovSimAlgR0_three_sq_sub_ne_zero_iff {Z : ℝ} (hZ : 0 < Z) :
    3 * novikovSimAlgR0 Z ^ 2 - Z ≠ 0 ↔ novikovSimEtaCoord Z ≠ 1 / 2 := by
  rw [novikovSimAlgR0_three_sq_sub_eq hZ]
  have hfac : -3 / 16 * (Z / 3) ^ (-1 / 2 : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [mul_ne_zero_iff, and_iff_right hfac]
  constructor <;> intro h h0 <;> apply h <;> linarith
/-- For $Z > 0$ with $\eta(Z) \neq 1 / 2$, $R_0$ solves `novikovSimSecondOrderRODE (1 / 2)` at
$Z$. -/
theorem novikovSimAlgR0_solves_secondOrderRODE {Z : ℝ} (hZ : 0 < Z)
    (hη : novikovSimEtaCoord Z ≠ 1 / 2) :
    novikovSimSecondOrderRODE (1 / 2) novikovSimAlgR0 Z := by
  have hR_eq : novikovSimRFromKKP 0 novikovSimAlgP0 =ᶠ[𝓝 Z] novikovSimAlgR0 := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY using novikovSimRFromKKP_algP0 hY
  have hRZ : 3 * novikovSimRFromKKP 0 novikovSimAlgP0 Z ^ 2 - Z ≠ 0 := by
    rw [hR_eq.self_of_nhds]; exact (novikovSimAlgR0_three_sq_sub_ne_zero_iff hZ).mpr hη
  have hP_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ novikovSimAlgP0 Y ∧
      DifferentiableAt ℝ (deriv novikovSimAlgP0) Y ∧
      novikovSimKKPainleveIIIODE 0 novikovSimAlgP0 Y := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY
    have hsm := contDiffAt_novikovSimAlgP0 hY
    exact ⟨diffAt_of_contDiffAt hsm (by simp), diffAt_deriv_of_contDiffAt hsm (by simp),
      novikovSimAlgP0_solves_kkPainleveIIIODE hY⟩
  have hode := novikovSimRFromKKP_solves_secondOrderRODE 0 (1 / 2) novikovSimAlgP0
    (Or.inl (by norm_num)) hZ.ne' (novikovSimAlgP0_pos hZ).ne' hRZ
    (hP_ev.mono fun _ h ↦ h.1) (hP_ev.mono fun _ h ↦ h.2.1) (hP_ev.mono fun _ h ↦ h.2.2)
  rw [novikovSimSecondOrderRODE_iff, novikovSimSecondOrderRRHS_def,
    ← hR_eq.deriv.deriv_eq, ← hR_eq.deriv_eq, ← hR_eq.self_of_nhds,
    ← novikovSimSecondOrderRRHS_def, ← novikovSimSecondOrderRODE_iff]
  exact hode
/-- Algebraic expression $Q_0(Z) = (Z / 3)^{-1/2}\big((Z / 3)^{3/4} - \tfrac{1}{8}\big)$ obtained
from $R_0(Z)$ at $\alpha = 1 / 2$. -/
def novikovSimAlgQ0 (Z : ℝ) : ℝ :=
  (Z / 3) ^ (-1 / 2 : ℝ) * ((Z / 3) ^ (3 / 4 : ℝ) - 1 / 8)
theorem novikovSimAlgQ0_def :
    novikovSimAlgQ0 = fun Z ↦ (Z / 3) ^ (-1 / 2 : ℝ) * ((Z / 3) ^ (3 / 4 : ℝ) - 1 / 8) := by rfl
@[simp, grind =] theorem novikovSimAlgQ0_apply (Z : ℝ) :
    novikovSimAlgQ0 Z = (Z / 3) ^ (-1 / 2 : ℝ) * ((Z / 3) ^ (3 / 4 : ℝ) - 1 / 8) := by rfl
/-- Applying `novikovSimQFromR (1 / 2)` to $R_0$ produces $Q_0(Z)$ for all $Z > 0$. -/
theorem novikovSimQFromR_algR0 {Z : ℝ} (hZ : 0 < Z) :
    novikovSimQFromR (1 / 2) novikovSimAlgR0 Z = novikovSimAlgQ0 Z := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, _, _, hq3, hqm1, hqm2, _, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hR0 : novikovSimAlgR0 Z = q⁻¹ * (q ^ 3 - 1 / 4) := by
    rw [novikovSimAlgR0_apply, hqm1, hq3]
  have hQ0 : novikovSimAlgQ0 Z = (q ^ 2)⁻¹ * (q ^ 3 - 1 / 8) := by
    rw [novikovSimAlgQ0_apply, hqm2, hq3]
  rw [novikovSimQFromR_def, hR0, hQ0, hZ_eq]; field_simp [hq_pos.ne']; ring
/-- Representation $Q_0(Z) = \tfrac{1}{8}(Z / 3)^{-1/2}(2\eta(Z) - 1)$. -/
theorem novikovSimAlgQ0_eq_etaCoord (Z : ℝ) :
    novikovSimAlgQ0 Z = 1 / 8 * (Z / 3) ^ (-1 / 2 : ℝ) * (2 * novikovSimEtaCoord Z - 1) := by
  rw [novikovSimAlgQ0_apply, novikovSimEtaCoord_def]; ring
/-- For $Z > 0$, $Q_0(Z) > 0$ holds iff $\eta(Z) > 1 / 2$. -/
theorem novikovSimAlgQ0_pos_iff {Z : ℝ} (hZ : 0 < Z) :
    0 < novikovSimAlgQ0 Z ↔ 1 / 2 < novikovSimEtaCoord Z := by
  rw [novikovSimAlgQ0_eq_etaCoord Z]
  have hfac : 0 < 1 / 8 * (Z / 3) ^ (-1 / 2 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  rw [mul_pos_iff_of_pos_left hfac]
  constructor <;> intro h <;> linarith
/-! ### 2. Parametric Solution $(U(\eta), z(\eta))$ in Painlevé III Variable $\eta > 1 / 2$ -/
/-- Parametric velocity profile $U(\eta) = \frac{1}{\sqrt{2}}\frac{\eta - 1}{\sqrt{2\eta - 1}}$
in the Painlevé III variable $\eta > 1 / 2$. -/
def novikovSimAlgU (η : ℝ) : ℝ :=
  1 / Real.sqrt 2 * ((η - 1) / Real.sqrt (2 * η - 1))
theorem novikovSimAlgU_def :
    novikovSimAlgU = fun η ↦ 1 / Real.sqrt 2 * ((η - 1) / Real.sqrt (2 * η - 1)) := by rfl
@[simp, grind =] theorem novikovSimAlgU_apply (η : ℝ) :
    novikovSimAlgU η = 1 / Real.sqrt 2 * ((η - 1) / Real.sqrt (2 * η - 1)) := by rfl
/-- Parametric similarity coordinate $z(\eta) = \eta + \tfrac{1}{2}\log(2\eta - 1)$ in the
Painlevé III variable $\eta > 1 / 2$. -/
def novikovSimAlgZ (η : ℝ) : ℝ := η + 1 / 2 * Real.log (2 * η - 1)
theorem novikovSimAlgZ_def :
    novikovSimAlgZ = fun η ↦ η + 1 / 2 * Real.log (2 * η - 1) := by rfl
@[simp, grind =] theorem novikovSimAlgZ_apply (η : ℝ) :
    novikovSimAlgZ η = η + 1 / 2 * Real.log (2 * η - 1) := by rfl
/-- Positivity of `novikovSimZFromEta η` for $\eta > 0$. -/
theorem novikovSimZFromEta_pos {η : ℝ} (hη : 0 < η) : 0 < novikovSimZFromEta η := by
  rw [novikovSimZFromEta_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
private theorem eta_third_powers {η : ℝ} (hη : 0 < η) :
    let r := (η / 4) ^ (1 / 3 : ℝ)
    0 < r ∧ η = 4 * r ^ 3 ∧ novikovSimZFromEta η = 3 * r ^ 4 ∧
      (novikovSimZFromEta η / 3) ^ (1 / 4 : ℝ) = r ∧
      (2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) = 1 / (32 * r ^ 8) := by
  dsimp only; set r := (η / 4) ^ (1 / 3 : ℝ)
  have hη4 : 0 < η / 4 := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hη4 _
  have hr3 : r ^ 3 = η / 4 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη4.le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
      Real.rpow_one]
  have hη_eq : η = 4 * r ^ 3 := by linarith
  have hr4 : (η / 4) ^ (4 / 3 : ℝ) = r ^ 4 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη4.le,
      show (1 / 3 : ℝ) * (4 : ℕ) = 4 / 3 by norm_num]
  have hZ_eq : novikovSimZFromEta η = 3 * r ^ 4 := by rw [novikovSimZFromEta_def, hr4]
  have hZ_q : (novikovSimZFromEta η / 3) ^ (1 / 4 : ℝ) = r := by
    rw [hZ_eq, show 3 * r ^ 4 / 3 = r ^ 4 by ring, ← Real.rpow_natCast r 4,
      ← Real.rpow_mul hr_pos.le, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hpow8 : (2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) = 1 / (32 * r ^ 8) := by
    rcases quarter_powers_aux (novikovSimZFromEta_pos hη) with ⟨_, _, _, _, _, _, _, _, hp⟩
    rwa [novikovSimEtaCoord_zFromEta hη.le, hZ_q] at hp
  exact ⟨hr_pos, hη_eq, hZ_eq, hZ_q, hpow8⟩
/-- Evaluating `novikovSimProfileU (1 / 2) 1 novikovSimAlgR0` at $Z = 3(\eta / 4)^{4/3}$ for
$\eta > 1 / 2$ yields `novikovSimAlgU η`. -/
theorem novikovSimProfileU_algR0_zFromEta {η : ℝ} (hη : 1 / 2 < η) :
    novikovSimProfileU (1 / 2) 1 novikovSimAlgR0 (novikovSimZFromEta η) = novikovSimAlgU η := by
  have hη_pos : 0 < η := by linarith
  have hZ_pos : 0 < novikovSimZFromEta η := novikovSimZFromEta_pos hη_pos
  rcases eta_third_powers hη_pos with ⟨hr_pos, hη_eq, _, hZ_q, _⟩
  rcases quarter_powers_aux hZ_pos with ⟨_, _, _, _, hq3, hqm1, hqm2, _, _⟩
  set Z := novikovSimZFromEta η; set r := (η / 4) ^ (1 / 3 : ℝ)
  have h2η : 0 < 2 * η - 1 := by linarith
  have hR_val : novikovSimAlgR0 Z = (η - 1) / (4 * r) := by
    rw [novikovSimAlgR0_apply, hqm1, hq3, hZ_q, hη_eq]; field_simp [hr_pos.ne']
  have hQ_val : novikovSimQFromR (1 / 2) novikovSimAlgR0 Z = (2 * η - 1) / (8 * r ^ 2) := by
    rw [novikovSimQFromR_algR0 hZ_pos, novikovSimAlgQ0_apply, hqm2, hq3, hZ_q, hη_eq]
    field_simp [hr_pos.ne']; ring
  have hsqrt8 : Real.sqrt (8 * r ^ 2) = 2 * Real.sqrt 2 * r := by
    rw [show 8 * r ^ 2 = 2 * (2 * r) ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]; ring
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_eta : Real.sqrt (2 * η - 1) ≠ 0 := (Real.sqrt_pos.mpr h2η).ne'
  have hinv_s2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_iff hs2, div_mul_eq_mul_div,
      Real.mul_self_sqrt (by norm_num), div_self two_ne_zero]
  rw [novikovSimProfileU_def, hR_val, hQ_val, Real.sqrt_div h2η.le, hsqrt8, novikovSimAlgU_apply,
    hinv_s2, div_div_eq_mul_div]
  generalize hs : Real.sqrt (2 * η - 1) = s at hs_eta ⊢
  field_simp [hr_pos.ne', hs_eta]; ring
/-- Expressing `novikovSimProfileU (1 / 2) 1 novikovSimAlgR0 Z` directly via
`novikovSimEtaCoord Z` for $Z > 0$ with $\eta(Z) > 1 / 2$. -/
theorem novikovSimProfileU_algR0_eq_algU_etaCoord {Z : ℝ} (hZ : 0 < Z)
    (hη : 1 / 2 < novikovSimEtaCoord Z) :
    novikovSimProfileU (1 / 2) 1 novikovSimAlgR0 Z = novikovSimAlgU (novikovSimEtaCoord Z) := by
  rw [← novikovSimProfileU_algR0_zFromEta hη, novikovSimZFromEta_etaCoord hZ.le]
/-- Derivative $z'(\eta) = \frac{2\eta}{2\eta - 1}$ of `novikovSimAlgZ` for $\eta > 1 / 2$. -/
theorem hasDerivAt_novikovSimAlgZ {η : ℝ} (hη : 1 / 2 < η) :
    HasDerivAt novikovSimAlgZ (2 * η / (2 * η - 1)) η := by
  have h2η : 2 * η - 1 ≠ 0 := by linarith
  rw [novikovSimAlgZ_def]
  refine (hasDerivAt_fun_add (hasDerivAt_id' η)
    (((((hasDerivAt_id' η).const_mul 2).sub_const 1).log h2η).const_mul
      (1 / 2 : ℝ))).congr_deriv ?_
  change 1 + 1 / 2 * (2 * 1 / (2 * η - 1)) = _; field_simp [h2η]; ring
/-- Strict positivity $z'(\eta) > 0$ on $(1 / 2, \infty)$. -/
theorem deriv_novikovSimAlgZ_pos {η : ℝ} (hη : 1 / 2 < η) :
    0 < deriv novikovSimAlgZ η := by
  rw [(hasDerivAt_novikovSimAlgZ hη).deriv]; exact div_pos (by linarith) (by linarith)
/-- Derivative $U'(\eta) = \frac{\eta}{\sqrt{2}(2\eta - 1)\sqrt{2\eta - 1}}$ of `novikovSimAlgU`
for $\eta > 1 / 2$. -/
theorem hasDerivAt_novikovSimAlgU {η : ℝ} (hη : 1 / 2 < η) :
    HasDerivAt novikovSimAlgU (η / (Real.sqrt 2 * (2 * η - 1) * Real.sqrt (2 * η - 1))) η := by
  have h2η_pos : 0 < 2 * η - 1 := by linarith
  have hs_pos : 0 < Real.sqrt (2 * η - 1) := Real.sqrt_pos.mpr h2η_pos
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 η := by
    simpa using ((hasDerivAt_id' η).const_mul 2).sub_const 1
  have hd_quot := hasDerivAt_fun_div ((hasDerivAt_id' η).sub_const 1)
    (hd_lin.sqrt h2η_pos.ne') hs_pos.ne'
  rw [novikovSimAlgU_def]
  refine (hd_quot.const_mul (1 / Real.sqrt 2)).congr_deriv ?_
  have hsq : Real.sqrt (2 * η - 1) ^ 2 = 2 * η - 1 := Real.sq_sqrt h2η_pos.le
  change 1 / Real.sqrt 2 * ((1 * Real.sqrt (2 * η - 1) -
      (η - 1) * (2 / (2 * Real.sqrt (2 * η - 1)))) / Real.sqrt (2 * η - 1) ^ 2) = _
  field_simp [hs_pos.ne', hs2_ne, h2η_pos.ne']; rw [hsq]; ring
/-- Composing `novikovSimAlgZ` with `novikovSimEtaCoord` satisfies the hodograph differential
$\frac{\mathrm{d}z}{\mathrm{d}Z} = Q_0(Z)^{-1}$ for $Z > 0$ with $\eta(Z) > 1 / 2$. -/
theorem hasDerivAt_novikovSimAlgZ_etaCoord {Z : ℝ} (hZ : 0 < Z)
    (hη : 1 / 2 < novikovSimEtaCoord Z) :
    HasDerivAt (fun Y ↦ novikovSimAlgZ (novikovSimEtaCoord Y)) (novikovSimAlgQ0 Z)⁻¹ Z := by
  refine (hasDerivAt_scomp (hasDerivAt_novikovSimEtaCoord hZ)
    (hasDerivAt_novikovSimAlgZ hη)).congr_deriv ?_
  rcases quarter_powers_aux hZ with ⟨hq_pos, _, hη_eq, _, hq3, hqm1, hqm2, _, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have h2η : 2 * novikovSimEtaCoord Z - 1 ≠ 0 := by linarith
  have h8q : 8 * q ^ 3 - 1 ≠ 0 := fun h0 ↦ h2η (by rw [hη_eq]; linarith)
  rw [novikovSimAlgQ0_apply, hqm2, hq3, hqm1, hη_eq]
  have hq_inv : ((q ^ 2)⁻¹ * (q ^ 3 - 1 / 8))⁻¹ = 8 * q ^ 2 / (8 * q ^ 3 - 1) := by
    rw [show (q ^ 2)⁻¹ * (q ^ 3 - 1 / 8) = (8 * q ^ 3 - 1) / (8 * q ^ 2) by
      field_simp [hq_pos.ne'], inv_div]
  rw [hq_inv, show 2 * (4 * q ^ 3) - 1 = 8 * q ^ 3 - 1 by ring]
  generalize hd1 : 8 * q ^ 3 - 1 = d1 at h8q ⊢
  field_simp [hq_pos.ne', h8q]; ring
/-! ### 3. Bäcklund Shift $P_3$, Reduced KK Fields $V_0, V_3$, Tau Functions $\tau_0, \tau_3$ -/
/-- Algebraic solution $P_0$ written in the $\eta$ coordinate as $(\eta / 4)^{1/3}$. -/
def novikovSimAlgP0Eta (η : ℝ) : ℝ := (η / 4) ^ (1 / 3 : ℝ)
theorem novikovSimAlgP0Eta_def : novikovSimAlgP0Eta = fun η ↦ (η / 4) ^ (1 / 3 : ℝ) := by rfl
@[simp, grind =] theorem novikovSimAlgP0Eta_apply (η : ℝ) :
    novikovSimAlgP0Eta η = (η / 4) ^ (1 / 3 : ℝ) := by rfl
/-- Shifted algebraic solution $P_3(\eta) = (\eta / 4)^{1/3}\frac{2\eta - 3}{2\eta - 1}$ in the
$\eta$ coordinate. -/
def novikovSimAlgP3Eta (η : ℝ) : ℝ :=
  (η / 4) ^ (1 / 3 : ℝ) * ((2 * η - 3) / (2 * η - 1))
theorem novikovSimAlgP3Eta_def :
    novikovSimAlgP3Eta = fun η ↦ (η / 4) ^ (1 / 3 : ℝ) * ((2 * η - 3) / (2 * η - 1)) := by rfl
@[simp, grind =] theorem novikovSimAlgP3Eta_apply (η : ℝ) :
    novikovSimAlgP3Eta η = (η / 4) ^ (1 / 3 : ℝ) * ((2 * η - 3) / (2 * η - 1)) := by rfl
/-- Shifted algebraic solution $P_3(Z) = P_3(\eta(Z))$ as a function of $Z$. -/
def novikovSimAlgP3 (Z : ℝ) : ℝ := novikovSimAlgP3Eta (novikovSimEtaCoord Z)
theorem novikovSimAlgP3_def :
    novikovSimAlgP3 = fun Z ↦ novikovSimAlgP3Eta (novikovSimEtaCoord Z) := by rfl
@[simp, grind =] theorem novikovSimAlgP3_apply (Z : ℝ) :
    novikovSimAlgP3 Z = novikovSimAlgP3Eta (novikovSimEtaCoord Z) := by rfl
/-- Consistency $P_0(Z(\eta)) = (\eta / 4)^{1/3}$ for $\eta > 0$. -/
theorem novikovSimAlgP0_zFromEta {η : ℝ} (hη : 0 < η) :
    novikovSimAlgP0 (novikovSimZFromEta η) = novikovSimAlgP0Eta η := by
  rcases eta_third_powers hη with ⟨_, _, _, hZ_q, _⟩
  rw [novikovSimAlgP0_apply, novikovSimAlgP0Eta_apply, hZ_q]
/-- Consistency $P_0(\eta(Z)) = P_0(Z)$ for $Z > 0$. -/
theorem novikovSimAlgP0Eta_etaCoord {Z : ℝ} (hZ : 0 < Z) :
    novikovSimAlgP0Eta (novikovSimEtaCoord Z) = novikovSimAlgP0 Z := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, _, hη_eq, _, _, _, _, _, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  rw [novikovSimAlgP0Eta_apply, novikovSimAlgP0_apply, hη_eq,
    show 4 * q ^ 3 / 4 = q ^ 3 by ring, ← Real.rpow_natCast q 3,
    ← Real.rpow_mul hq_pos.le, show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
/-- Consistency $P_3(Z(\eta)) = P_3(\eta)$ for $\eta > 0$. -/
theorem novikovSimAlgP3_zFromEta {η : ℝ} (hη : 0 < η) :
    novikovSimAlgP3 (novikovSimZFromEta η) = novikovSimAlgP3Eta η := by
  rw [novikovSimAlgP3_apply, novikovSimEtaCoord_zFromEta hη.le]
/-- Applying the Bäcklund shift `novikovSimBacklundShift3 0` to $P_0$ produces $P_3(Z)$ for all
$Z > 0$ with $\eta(Z) \neq 1 / 2$. -/
theorem novikovSimBacklundShift3_algP0 {Z : ℝ} (hZ : 0 < Z)
    (hη : novikovSimEtaCoord Z ≠ 1 / 2) :
    novikovSimBacklundShift3 0 novikovSimAlgP0 Z = novikovSimAlgP3 Z := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, hη_eq, _, hq3, hqm1, _, _, _⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have h2η : 2 * novikovSimEtaCoord Z - 1 ≠ 0 := fun h0 ↦ hη (by linarith)
  have h8q : 8 * q ^ 3 - 1 ≠ 0 := fun h0 ↦ h2η (by rw [hη_eq]; linarith)
  have hP0 : novikovSimAlgP0 Z = q := novikovSimAlgP0_apply Z
  have hR0 : novikovSimAlgR0 Z = q⁻¹ * (q ^ 3 - 1 / 4) := by
    rw [novikovSimAlgR0_apply, hqm1, hq3]
  have hP3 : novikovSimAlgP3 Z = q * ((8 * q ^ 3 - 3) / (8 * q ^ 3 - 1)) := by
    rw [novikovSimAlgP3_apply, novikovSimAlgP3Eta_apply, ← novikovSimAlgP0Eta_apply,
      novikovSimAlgP0Eta_etaCoord hZ, hP0, hη_eq]; ring
  have hden_eq : 3 * (q⁻¹ * (q ^ 3 - 1 / 4)) ^ 2 - 3 * q ^ 4 =
      -3 * (8 * q ^ 3 - 1) / (16 * q ^ 2) := by
    rw [eq_div_iff (by positivity)]; field_simp [hq_pos.ne']; ring
  rw [novikovSimBacklundShift3_def, novikovSimRFromKKP_algP0 hZ, hP0, hR0, hP3, hZ_eq, hden_eq]
  generalize hd1 : 8 * q ^ 3 - 1 = d1 at h8q ⊢
  field_simp [hq_pos.ne', h8q]; subst hd1; ring
/-- For $Z > 0$ with $\eta(Z) \neq 1 / 2$ and $\eta(Z) \neq 3 / 2$, $P_3$ solves
`novikovSimKKPainleveIIIODE 3` at $Z$. -/
theorem novikovSimAlgP3_solves_kkPainleveIIIODE {Z : ℝ} (hZ : 0 < Z)
    (hη1 : novikovSimEtaCoord Z ≠ 1 / 2) (hη3 : novikovSimEtaCoord Z ≠ 3 / 2) :
    novikovSimKKPainleveIIIODE 3 novikovSimAlgP3 Z := by
  have hcont_eta : ContinuousAt novikovSimEtaCoord Z :=
    (hasDerivAt_novikovSimEtaCoord hZ).continuousAt
  have hev_shift : novikovSimBacklundShift3 0 novikovSimAlgP0 =ᶠ[𝓝 Z] novikovSimAlgP3 := by
    filter_upwards [eventually_gt_nhds hZ, hcont_eta.eventually_ne hη1] with Y hY hYη
      using novikovSimBacklundShift3_algP0 hY hYη
  have hR_ne : 3 * novikovSimRFromKKP 0 novikovSimAlgP0 Z ^ 2 - Z ≠ 0 := by
    rw [novikovSimRFromKKP_algP0 hZ]
    exact (novikovSimAlgR0_three_sq_sub_ne_zero_iff hZ).mpr hη1
  have hP3_ne : novikovSimBacklundShift3 0 novikovSimAlgP0 Z ≠ 0 := by
    rw [hev_shift.self_of_nhds, novikovSimAlgP3_apply, novikovSimAlgP3Eta_apply]
    have hη_pos : 0 < novikovSimEtaCoord Z := by
      rw [novikovSimEtaCoord_def]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    exact mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
      (div_ne_zero (fun h0 ↦ hη3 (by linarith)) (fun h0 ↦ hη1 (by linarith)))
  have hP_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ novikovSimAlgP0 Y ∧
      DifferentiableAt ℝ (deriv novikovSimAlgP0) Y ∧
      novikovSimKKPainleveIIIODE 0 novikovSimAlgP0 Y := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY
    have hsm := contDiffAt_novikovSimAlgP0 hY
    exact ⟨diffAt_of_contDiffAt hsm (by simp), diffAt_deriv_of_contDiffAt hsm (by simp),
      novikovSimAlgP0_solves_kkPainleveIIIODE hY⟩
  have hode := novikovSimBacklundShift3_solves_kkPainleveIIIODE 0 novikovSimAlgP0 hZ.ne'
    (novikovSimAlgP0_pos hZ).ne' hR_ne hP3_ne
    (hP_ev.mono fun _ h ↦ h.1) (hP_ev.mono fun _ h ↦ h.2.1) (hP_ev.mono fun _ h ↦ h.2.2)
  rw [zero_add] at hode
  rw [novikovSimKKPainleveIIIODE_iff, ← hev_shift.deriv.deriv_eq, ← hev_shift.deriv_eq,
    ← hev_shift.self_of_nhds, ← novikovSimKKPainleveIIIODE_iff]
  exact hode
/-- Reduced Kaup–Kupershmidt field $V_0(\eta) = 2^{1/3}\eta^{-8/3}\big(\tfrac{7}{18} -
\tfrac{1}{2}\eta^2\big)$ at $a = 0$. -/
def novikovSimAlgV0Eta (η : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) * (7 / 18 - 1 / 2 * η ^ 2)
theorem novikovSimAlgV0Eta_def :
    novikovSimAlgV0Eta =
      fun η ↦ (2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) * (7 / 18 - 1 / 2 * η ^ 2) := by rfl
@[simp, grind =] theorem novikovSimAlgV0Eta_apply (η : ℝ) :
    novikovSimAlgV0Eta η =
      (2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) * (7 / 18 - 1 / 2 * η ^ 2) := by rfl
/-- Reduced Kaup–Kupershmidt field $V_3(\eta) = -2^{1/3}\eta^{-8/3}
\frac{2\eta^4 + 2\eta^3 + \tfrac{53}{18}\eta^2 + \tfrac{14}{9}\eta - \tfrac{7}{18}}
{(2\eta - 1)^2}$ at $a = 3$. -/
def novikovSimAlgV3Eta (η : ℝ) : ℝ :=
  -(2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) *
    ((2 * η ^ 4 + 2 * η ^ 3 + 53 / 18 * η ^ 2 + 14 / 9 * η - 7 / 18) / (2 * η - 1) ^ 2)
theorem novikovSimAlgV3Eta_def :
    novikovSimAlgV3Eta = fun η ↦ -(2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) *
      ((2 * η ^ 4 + 2 * η ^ 3 + 53 / 18 * η ^ 2 + 14 / 9 * η - 7 / 18) /
        (2 * η - 1) ^ 2) := by rfl
@[simp, grind =] theorem novikovSimAlgV3Eta_apply (η : ℝ) :
    novikovSimAlgV3Eta η = -(2 : ℝ) ^ (1 / 3 : ℝ) * η ^ (-8 / 3 : ℝ) *
      ((2 * η ^ 4 + 2 * η ^ 3 + 53 / 18 * η ^ 2 + 14 / 9 * η - 7 / 18) /
        (2 * η - 1) ^ 2) := by rfl
/-- Direct $Z$-coordinate form
`novikovSimKKFieldA 0 novikovSimAlgP0 Z = novikovSimAlgV0Eta (η(Z))` for $Z > 0$. -/
theorem novikovSimKKFieldA_algP0_eq_algV0Eta {Z : ℝ} (hZ : 0 < Z) :
    novikovSimKKFieldA 0 novikovSimAlgP0 Z = novikovSimAlgV0Eta (novikovSimEtaCoord Z) := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, hη_eq, _, _, _, _, hqm3, hpow8⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hP0 : novikovSimAlgP0 Z = q := novikovSimAlgP0_apply Z
  have hV0 : novikovSimAlgV0Eta (novikovSimEtaCoord Z) =
      1 / (32 * q ^ 8) * (7 / 18 - 1 / 2 * (4 * q ^ 3) ^ 2) := by
    rw [novikovSimAlgV0Eta_apply, hpow8, hη_eq]
  rw [novikovSimKKFieldA_def, (hasDerivAt_novikovSimAlgP0 hZ).deriv, hqm3, hP0, hV0, hZ_eq]
  field_simp [hq_pos.ne']; ring
/-- Evaluating `novikovSimKKFieldA 0 novikovSimAlgP0` at $Z(\eta)$ yields `novikovSimAlgV0Eta η`
for all $\eta > 0$. -/
theorem novikovSimKKFieldA_algP0_zFromEta {η : ℝ} (hη : 0 < η) :
    novikovSimKKFieldA 0 novikovSimAlgP0 (novikovSimZFromEta η) = novikovSimAlgV0Eta η := by
  rw [novikovSimKKFieldA_algP0_eq_algV0Eta (novikovSimZFromEta_pos hη),
    novikovSimEtaCoord_zFromEta hη.le]
private theorem hasDerivAt_novikovSimAlgP3 {Z : ℝ} (hZ : 0 < Z)
    (hη1 : novikovSimEtaCoord Z ≠ 1 / 2) :
    HasDerivAt novikovSimAlgP3
      (1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ) *
        ((2 * novikovSimEtaCoord Z - 3) / (2 * novikovSimEtaCoord Z - 1)) +
        4 / (2 * novikovSimEtaCoord Z - 1) ^ 2) Z := by
  have h2η : 2 * novikovSimEtaCoord Z - 1 ≠ 0 := fun h0 ↦ hη1 (by linarith)
  have hev : novikovSimAlgP3 =ᶠ[𝓝 Z] fun Y ↦
      novikovSimAlgP0 Y * ((2 * novikovSimEtaCoord Y - 3) / (2 * novikovSimEtaCoord Y - 1)) := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY
    rw [novikovSimAlgP3_apply, novikovSimAlgP3Eta_apply, ← novikovSimAlgP0Eta_apply,
      novikovSimAlgP0Eta_etaCoord hY]
  have hd_eta := hasDerivAt_novikovSimEtaCoord hZ
  have hd_rat : HasDerivAt
      (fun Y ↦ (2 * novikovSimEtaCoord Y - 3) / (2 * novikovSimEtaCoord Y - 1))
      (4 / (2 * novikovSimEtaCoord Z - 1) ^ 2 * (Z / 3) ^ (-1 / 4 : ℝ)) Z := by
    refine (hasDerivAt_fun_div ((hd_eta.const_mul 2).sub_const 3)
      ((hd_eta.const_mul 2).sub_const 1) h2η).congr_deriv ?_
    change (2 * (Z / 3) ^ (-1 / 4 : ℝ) * (2 * novikovSimEtaCoord Z - 1) -
      (2 * novikovSimEtaCoord Z - 3) * (2 * (Z / 3) ^ (-1 / 4 : ℝ))) /
      (2 * novikovSimEtaCoord Z - 1) ^ 2 = _
    field_simp [h2η]; ring
  have hmul : (Z / 3) ^ (1 / 4 : ℝ) * (Z / 3) ^ (-1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity), show (1 / 4 + -1 / 4 : ℝ) = 0 by ring, Real.rpow_zero]
  refine ((hasDerivAt_fun_mul (hasDerivAt_novikovSimAlgP0 hZ) hd_rat).congr_deriv ?_
    |>.congr_of_eventuallyEq hev)
  rw [novikovSimAlgP0_apply]
  linear_combination 4 / (2 * novikovSimEtaCoord Z - 1) ^ 2 * hmul
/-- Direct $Z$-coordinate form
`novikovSimKKFieldA 3 novikovSimAlgP3 Z = novikovSimAlgV3Eta (η(Z))` for $Z > 0$ with
$\eta(Z) \neq 1 / 2, 3 / 2$. -/
theorem novikovSimKKFieldA_algP3_eq_algV3Eta {Z : ℝ} (hZ : 0 < Z)
    (hη1 : novikovSimEtaCoord Z ≠ 1 / 2) (hη3 : novikovSimEtaCoord Z ≠ 3 / 2) :
    novikovSimKKFieldA 3 novikovSimAlgP3 Z = novikovSimAlgV3Eta (novikovSimEtaCoord Z) := by
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, hη_eq, _, _, _, _, hqm3, hpow8⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have h2η : 2 * novikovSimEtaCoord Z - 1 ≠ 0 := fun h0 ↦ hη1 (by linarith)
  have h2η3 : 2 * novikovSimEtaCoord Z - 3 ≠ 0 := fun h0 ↦ hη3 (by linarith)
  have h8q1 : 8 * q ^ 3 - 1 ≠ 0 := fun h0 ↦ h2η (by rw [hη_eq]; linarith)
  have h8q3 : 8 * q ^ 3 - 3 ≠ 0 := fun h0 ↦ h2η3 (by rw [hη_eq]; linarith)
  have hP3 : novikovSimAlgP3 Z = q * (8 * q ^ 3 - 3) / (8 * q ^ 3 - 1) := by
    rw [novikovSimAlgP3_apply, novikovSimAlgP3Eta_apply, ← novikovSimAlgP0Eta_apply,
      novikovSimAlgP0Eta_etaCoord hZ, novikovSimAlgP0_apply, hη_eq]; ring
  have hdP3 : deriv novikovSimAlgP3 Z =
      ((8 * q ^ 3 - 3) * (8 * q ^ 3 - 1) + 48 * q ^ 3) / (12 * q ^ 3 * (8 * q ^ 3 - 1) ^ 2) := by
    rw [(hasDerivAt_novikovSimAlgP3 hZ hη1).deriv, hqm3, hη_eq,
      show 2 * (4 * q ^ 3) - 1 = 8 * q ^ 3 - 1 by ring,
      show 2 * (4 * q ^ 3) - 3 = 8 * q ^ 3 - 3 by ring]
    generalize hd1 : 8 * q ^ 3 - 1 = d1 at h8q1 ⊢
    field_simp [hq_pos.ne', h8q1]; ring
  have hV3 : novikovSimAlgV3Eta (novikovSimEtaCoord Z) =
      -(1 / (32 * q ^ 8)) *
        ((2 * (4 * q ^ 3) ^ 4 + 2 * (4 * q ^ 3) ^ 3 + 53 / 18 * (4 * q ^ 3) ^ 2 +
          14 / 9 * (4 * q ^ 3) - 7 / 18) / (8 * q ^ 3 - 1) ^ 2) := by
    rw [novikovSimAlgV3Eta_apply,
      show -(2 : ℝ) ^ (1 / 3 : ℝ) * novikovSimEtaCoord Z ^ (-8 / 3 : ℝ) =
        -((2 : ℝ) ^ (1 / 3 : ℝ) * novikovSimEtaCoord Z ^ (-8 / 3 : ℝ)) by ring,
      hpow8, hη_eq, show 2 * (4 * q ^ 3) - 1 = 8 * q ^ 3 - 1 by ring]
  rw [novikovSimKKFieldA_def, hdP3, hP3, hV3, hZ_eq]
  generalize hd1 : 8 * q ^ 3 - 1 = d1 at h8q1 ⊢
  generalize hd3 : 8 * q ^ 3 - 3 = d3 at h8q3 ⊢
  field_simp [hq_pos.ne', h8q1, h8q3]; subst hd1 hd3; ring
/-- Evaluating `novikovSimKKFieldA 3 novikovSimAlgP3` at $Z(\eta)$ yields `novikovSimAlgV3Eta η`
for $\eta > 0$ with $\eta \neq 1 / 2$ and $\eta \neq 3 / 2$. -/
theorem novikovSimKKFieldA_algP3_zFromEta {η : ℝ} (hη : 0 < η) (hη1 : η ≠ 1 / 2)
    (hη3 : η ≠ 3 / 2) :
    novikovSimKKFieldA 3 novikovSimAlgP3 (novikovSimZFromEta η) = novikovSimAlgV3Eta η := by
  have hη_Z : novikovSimEtaCoord (novikovSimZFromEta η) = η := novikovSimEtaCoord_zFromEta hη.le
  have h1 : novikovSimEtaCoord (novikovSimZFromEta η) ≠ 1 / 2 := by rwa [hη_Z]
  have h3 : novikovSimEtaCoord (novikovSimZFromEta η) ≠ 3 / 2 := by rwa [hη_Z]
  rw [novikovSimKKFieldA_algP3_eq_algV3Eta (novikovSimZFromEta_pos hη) h1 h3, hη_Z]
/-- Reduced Kaup–Kupershmidt tau function $\tau_0(\eta) = \eta^{-7/36}
\exp\big(-\tfrac{1}{4}\eta^2\big)$ in the $\eta$ coordinate. -/
def novikovSimAlgTau0Eta (η : ℝ) : ℝ :=
  η ^ (-7 / 36 : ℝ) * Real.exp (-1 / 4 * η ^ 2)
theorem novikovSimAlgTau0Eta_def :
    novikovSimAlgTau0Eta = fun η ↦ η ^ (-7 / 36 : ℝ) * Real.exp (-1 / 4 * η ^ 2) := by rfl
@[simp, grind =] theorem novikovSimAlgTau0Eta_apply (η : ℝ) :
    novikovSimAlgTau0Eta η = η ^ (-7 / 36 : ℝ) * Real.exp (-1 / 4 * η ^ 2) := by rfl
/-- Reduced Kaup–Kupershmidt tau function $\tau_0(Z) = \tau_0(\eta(Z))$ as a function of $Z$. -/
def novikovSimAlgTau0 (Z : ℝ) : ℝ := novikovSimAlgTau0Eta (novikovSimEtaCoord Z)
theorem novikovSimAlgTau0_def :
    novikovSimAlgTau0 = fun Z ↦ novikovSimAlgTau0Eta (novikovSimEtaCoord Z) := by rfl
@[simp, grind =] theorem novikovSimAlgTau0_apply (Z : ℝ) :
    novikovSimAlgTau0 Z = novikovSimAlgTau0Eta (novikovSimEtaCoord Z) := by rfl
/-- Shifted reduced Kaup–Kupershmidt tau function
$\tau_3(\eta) = \eta^{-7/36}(2\eta - 1)\exp\big(-\tfrac{1}{4}\eta^2 + 2\eta\big)$ in the $\eta$
coordinate. -/
def novikovSimAlgTau3Eta (η : ℝ) : ℝ :=
  η ^ (-7 / 36 : ℝ) * (2 * η - 1) * Real.exp (-1 / 4 * η ^ 2 + 2 * η)
theorem novikovSimAlgTau3Eta_def :
    novikovSimAlgTau3Eta =
      fun η ↦ η ^ (-7 / 36 : ℝ) * (2 * η - 1) * Real.exp (-1 / 4 * η ^ 2 + 2 * η) := by rfl
@[simp, grind =] theorem novikovSimAlgTau3Eta_apply (η : ℝ) :
    novikovSimAlgTau3Eta η =
      η ^ (-7 / 36 : ℝ) * (2 * η - 1) * Real.exp (-1 / 4 * η ^ 2 + 2 * η) := by rfl
/-- Shifted reduced Kaup–Kupershmidt tau function $\tau_3(Z) = \tau_3(\eta(Z))$ as a function of
$Z$. -/
def novikovSimAlgTau3 (Z : ℝ) : ℝ := novikovSimAlgTau3Eta (novikovSimEtaCoord Z)
theorem novikovSimAlgTau3_def :
    novikovSimAlgTau3 = fun Z ↦ novikovSimAlgTau3Eta (novikovSimEtaCoord Z) := by rfl
@[simp, grind =] theorem novikovSimAlgTau3_apply (Z : ℝ) :
    novikovSimAlgTau3 Z = novikovSimAlgTau3Eta (novikovSimEtaCoord Z) := by rfl
private theorem log_novikovSimAlgTau0_eq {Z : ℝ} (hZ : 0 < Z) :
    Real.log (novikovSimAlgTau0 Z) =
      -7 / 36 * Real.log 4 - 7 / 48 * Real.log (Z / 3) - 4 * (Z / 3) ^ (3 / 2 : ℝ) := by
  have hZ3 : 0 < Z / 3 := by positivity
  have hη_pos : 0 < novikovSimEtaCoord Z := by
    rw [novikovSimEtaCoord_def]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hZ3 _)
  have hlog_eta : Real.log (novikovSimEtaCoord Z) = Real.log 4 + 3 / 4 * Real.log (Z / 3) := by
    rw [novikovSimEtaCoord_def, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hZ3 _).ne',
      Real.log_rpow hZ3]
  have heta_sq : novikovSimEtaCoord Z ^ 2 = 16 * (Z / 3) ^ (3 / 2 : ℝ) := by
    rw [novikovSimEtaCoord_def, mul_pow, ← Real.rpow_natCast ((Z / 3) ^ (3 / 4 : ℝ)) 2,
      ← Real.rpow_mul hZ3.le, show (3 / 4 : ℝ) * (2 : ℕ) = 3 / 2 by norm_num]; ring
  rw [novikovSimAlgTau0_apply, novikovSimAlgTau0Eta_apply,
    Real.log_mul (Real.rpow_pos_of_pos hη_pos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hη_pos, Real.log_exp, hlog_eta, heta_sq]; ring
/-- Second logarithmic derivative identity $\tfrac{3}{4}(\log \tau_0)''(Z) = V_0(\eta(Z))$ for all
$Z > 0$. -/
theorem novikovSimAlgTau0_log_deriv2 {Z : ℝ} (hZ : 0 < Z) :
    3 / 4 * deriv (deriv (fun Y ↦ Real.log (novikovSimAlgTau0 Y))) Z =
      novikovSimAlgV0Eta (novikovSimEtaCoord Z) := by
  have hd1_fn : ∀ {Y : ℝ}, 0 < Y →
      HasDerivAt (fun W ↦ Real.log (novikovSimAlgTau0 W))
        (-7 / 48 * Y⁻¹ - 2 * (Y / 3) ^ (1 / 2 : ℝ)) Y := by
    intro Y hY
    have hev : (fun W ↦ Real.log (novikovSimAlgTau0 W)) =ᶠ[𝓝 Y]
        fun W ↦ -7 / 36 * Real.log 4 - 7 / 48 * Real.log (W / 3) -
          4 * (W / 3) ^ (3 / 2 : ℝ) := by
      filter_upwards [eventually_gt_nhds hY] with W hW using log_novikovSimAlgTau0_eq hW
    have hd_log : HasDerivAt (fun W : ℝ ↦ Real.log (W / 3)) Y⁻¹ Y :=
      (((hasDerivAt_id' Y).div_const 3).log (by positivity)).congr_deriv (by field_simp [hY.ne'])
    have hd_pow : HasDerivAt (fun W : ℝ ↦ (W / 3) ^ (3 / 2 : ℝ))
        (1 / 2 * (Y / 3) ^ (1 / 2 : ℝ)) Y :=
      (((hasDerivAt_id' Y).div_const 3).rpow_const (p := (3 / 2 : ℝ))
        (Or.inl (by positivity))).congr_deriv (by rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by ring]; ring)
    exact (((((hasDerivAt_const Y (-7 / 36 * Real.log 4)).sub
      (hd_log.const_mul (7 / 48 : ℝ))).sub (hd_pow.const_mul 4)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev)
  have hd1_ev : deriv (fun W ↦ Real.log (novikovSimAlgTau0 W)) =ᶠ[𝓝 Z]
      fun Y ↦ -7 / 48 * Y⁻¹ - 2 * (Y / 3) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY using (hd1_fn hY).deriv
  have hd2 : deriv (deriv (fun W ↦ Real.log (novikovSimAlgTau0 W))) Z =
      7 / 48 * (Z ^ 2)⁻¹ - 1 / 3 * (Z / 3) ^ (-1 / 2 : ℝ) := by
    rw [hd1_ev.deriv_eq]
    have hd_inv : HasDerivAt (fun Y : ℝ ↦ -7 / 48 * Y⁻¹) (7 / 48 * (Z ^ 2)⁻¹) Z :=
      ((hasDerivAt_inv hZ.ne').const_mul (-7 / 48 : ℝ)).congr_deriv (by ring)
    have hd_pow : HasDerivAt (fun Y : ℝ ↦ 2 * (Y / 3) ^ (1 / 2 : ℝ))
        (1 / 3 * (Z / 3) ^ (-1 / 2 : ℝ)) Z :=
      ((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (1 / 2 : ℝ))
        (Or.inl (by positivity))).const_mul 2).congr_deriv
        (by rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by ring]; ring)
    exact (hasDerivAt_fun_sub hd_inv hd_pow).deriv
  rcases quarter_powers_aux hZ with ⟨hq_pos, hZ_eq, hη_eq, _, _, _, hqm2, _, hpow8⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hV0 : novikovSimAlgV0Eta (novikovSimEtaCoord Z) =
      1 / (32 * q ^ 8) * (7 / 18 - 1 / 2 * (4 * q ^ 3) ^ 2) := by
    rw [novikovSimAlgV0Eta_apply, hpow8, hη_eq]
  rw [hd2, hqm2, hV0, hZ_eq]; field_simp [hq_pos.ne']; ring
/-- For all $Z > 0$, `novikovSimAlgTau0` is a reduced Kaup–Kupershmidt tau function for $V_0$. -/
theorem isNovikovKKTau_algTau0 {Z : ℝ} (hZ : 0 < Z) :
    IsNovikovKKTau (novikovSimKKFieldA 0 novikovSimAlgP0) novikovSimAlgTau0 Z := by
  rw [isNovikovKKTau_iff, novikovSimKKFieldA_algP0_eq_algV0Eta hZ,
    novikovSimAlgTau0_log_deriv2 hZ]
/-- Exact tau-ratio formula $\tfrac{1}{2}(\log \tau_3(Z) - \log \tau_0(Z)) = z(\eta(Z))$ when
$\eta(Z) > 1 / 2$. -/
theorem novikovSimAlgTau_log_diff {Z : ℝ} (hη : 1 / 2 < novikovSimEtaCoord Z) :
    1 / 2 * (Real.log (novikovSimAlgTau3 Z) - Real.log (novikovSimAlgTau0 Z)) =
      novikovSimAlgZ (novikovSimEtaCoord Z) := by
  set η := novikovSimEtaCoord Z
  have hη_pos : 0 < η := by linarith
  have h2η_pos : 0 < 2 * η - 1 := by linarith
  have hpow_ne : η ^ (-7 / 36 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
  rw [novikovSimAlgTau3_apply, novikovSimAlgTau3Eta_apply,
    novikovSimAlgTau0_apply, novikovSimAlgTau0Eta_apply,
    show novikovSimEtaCoord Z = η from rfl,
    Real.log_mul (mul_ne_zero hpow_ne h2η_pos.ne') (Real.exp_pos _).ne',
    Real.log_mul hpow_ne h2η_pos.ne',
    Real.log_mul hpow_ne (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, novikovSimAlgZ_apply]; ring
/-- Consistency between `novikovSimCoordZFromTau novikovSimAlgTau0 novikovSimAlgTau3 0` and
`novikovSimAlgZ (novikovSimEtaCoord Z)` when $\eta(Z) > 1 / 2$. -/
theorem novikovSimCoordZFromTau_algTau {Z : ℝ} (hη : 1 / 2 < novikovSimEtaCoord Z) :
    novikovSimCoordZFromTau novikovSimAlgTau0 novikovSimAlgTau3 0 Z =
      novikovSimAlgZ (novikovSimEtaCoord Z) := by
  rw [novikovSimCoordZFromTau_def, add_zero, ← mul_sub, novikovSimAlgTau_log_diff hη]
/-- Second logarithmic derivative identity $\tfrac{3}{4}(\log \tau_3)''(Z) = V_3(\eta(Z))$ for
$Z > 0$ with $\eta(Z) > 1 / 2$. -/
theorem novikovSimAlgTau3_log_deriv2 {Z : ℝ} (hZ : 0 < Z)
    (hη : 1 / 2 < novikovSimEtaCoord Z) :
    3 / 4 * deriv (deriv (fun Y ↦ Real.log (novikovSimAlgTau3 Y))) Z =
      novikovSimAlgV3Eta (novikovSimEtaCoord Z) := by
  have hcont_eta : ContinuousAt novikovSimEtaCoord Z :=
    (hasDerivAt_novikovSimEtaCoord hZ).continuousAt
  have hlog3_ev : (fun Y ↦ Real.log (novikovSimAlgTau3 Y)) =ᶠ[𝓝 Z]
      fun Y ↦ Real.log (novikovSimAlgTau0 Y) + 2 * novikovSimAlgZ (novikovSimEtaCoord Y) := by
    filter_upwards [hcont_eta.eventually (lt_mem_nhds hη)] with Y hYη
    linarith [novikovSimAlgTau_log_diff hYη]
  have hd_tau0_diff : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (novikovSimAlgTau0 Y))) Z := by
    have hsm_tau0 : ContDiffAt ℝ ∞ (fun Y ↦ Real.log (novikovSimAlgTau0 Y)) Z := by
      have hev : (fun W ↦ Real.log (novikovSimAlgTau0 W)) =ᶠ[𝓝 Z]
          fun W ↦ -7 / 36 * Real.log 4 - 7 / 48 * Real.log (W / 3) -
            4 * (W / 3) ^ (3 / 2 : ℝ) := by
        filter_upwards [eventually_gt_nhds hZ] with W hW using log_novikovSimAlgTau0_eq hW
      have hZ3_ne : Z / 3 ≠ 0 := (by positivity : 0 < Z / 3).ne'
      exact (((contDiffAt_const.sub (contDiffAt_const.mul
        ((contDiffAt_id.div_const 3).log hZ3_ne))).sub
        (contDiffAt_const.mul ((contDiffAt_id.div_const 3).rpow_const_of_ne
          hZ3_ne))).congr_of_eventuallyEq hev)
    exact diffAt_deriv_of_contDiffAt hsm_tau0 (by simp)
  have hd_z_ev : deriv (fun Y ↦ novikovSimAlgZ (novikovSimEtaCoord Y)) =ᶠ[𝓝 Z]
      fun Y ↦ (novikovSimAlgQ0 Y)⁻¹ := by
    filter_upwards [eventually_gt_nhds hZ, hcont_eta.eventually (lt_mem_nhds hη)] with Y hY hYη
      using (hasDerivAt_novikovSimAlgZ_etaCoord hY hYη).deriv
  have hQ0_pos : 0 < novikovSimAlgQ0 Z := (novikovSimAlgQ0_pos_iff hZ).mpr hη
  have hd_Q0 : HasDerivAt novikovSimAlgQ0
      (1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ) + 1 / 48 * (Z / 3) ^ (-3 / 2 : ℝ)) Z := by
    have hev_Q0 : novikovSimAlgQ0 =ᶠ[𝓝 Z]
        fun Y ↦ (Y / 3) ^ (1 / 4 : ℝ) - 1 / 8 * (Y / 3) ^ (-1 / 2 : ℝ) := by
      filter_upwards [eventually_gt_nhds hZ] with Y hY
      rcases quarter_powers_aux hY with ⟨hq_pos, _, _, _, hq3, _, hqm2, _, _⟩
      set q := (Y / 3) ^ (1 / 4 : ℝ)
      rw [novikovSimAlgQ0_apply, hqm2, hq3]; field_simp [hq_pos.ne']
    have hZ3 : Z / 3 ≠ 0 := (by positivity : 0 < Z / 3).ne'
    have hd_a : HasDerivAt (fun Y : ℝ ↦ (Y / 3) ^ (1 / 4 : ℝ))
        (1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ)) Z :=
      (((hasDerivAt_id' Z).div_const 3).rpow_const (p := (1 / 4 : ℝ))
        (Or.inl hZ3)).congr_deriv (by rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by ring]; ring)
    have hd_b : HasDerivAt (fun Y : ℝ ↦ 1 / 8 * (Y / 3) ^ (-1 / 2 : ℝ))
        (-1 / 48 * (Z / 3) ^ (-3 / 2 : ℝ)) Z :=
      ((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (-1 / 2 : ℝ))
        (Or.inl hZ3)).const_mul (1 / 8 : ℝ)).congr_deriv
        (by rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by ring]; ring)
    exact ((hasDerivAt_fun_sub hd_a hd_b).congr_deriv (by ring)).congr_of_eventuallyEq hev_Q0
  have hd2_z : HasDerivAt (deriv (fun Y ↦ novikovSimAlgZ (novikovSimEtaCoord Y)))
      (-(1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ) + 1 / 48 * (Z / 3) ^ (-3 / 2 : ℝ)) /
        novikovSimAlgQ0 Z ^ 2) Z :=
    (hd_Q0.inv hQ0_pos.ne').congr_of_eventuallyEq hd_z_ev
  have hd1_sum : deriv (fun Y ↦ Real.log (novikovSimAlgTau3 Y)) =ᶠ[𝓝 Z]
      fun Y ↦ deriv (fun W ↦ Real.log (novikovSimAlgTau0 W)) Y +
        2 * deriv (fun W ↦ novikovSimAlgZ (novikovSimEtaCoord W)) Y := by
    filter_upwards [hlog3_ev.eventually_nhds, eventually_gt_nhds hZ,
      hcont_eta.eventually (lt_mem_nhds hη)] with Y hYev hY hYη
    have hd0 : DifferentiableAt ℝ (fun W ↦ Real.log (novikovSimAlgTau0 W)) Y := by
      have hev0 : (fun W ↦ Real.log (novikovSimAlgTau0 W)) =ᶠ[𝓝 Y]
          fun W ↦ -7 / 36 * Real.log 4 - 7 / 48 * Real.log (W / 3) -
            4 * (W / 3) ^ (3 / 2 : ℝ) := by
        filter_upwards [eventually_gt_nhds hY] with W hW using log_novikovSimAlgTau0_eq hW
      have hY3_ne : Y / 3 ≠ 0 := (by positivity : 0 < Y / 3).ne'
      exact ((((differentiableAt_const _).sub ((differentiableAt_const _).mul
        ((differentiableAt_id.div_const 3).log hY3_ne))).sub
        ((differentiableAt_const _).mul ((differentiableAt_id.div_const 3).rpow_const
          (Or.inl hY3_ne)))).congr_of_eventuallyEq hev0)
    have hdz := (hasDerivAt_novikovSimAlgZ_etaCoord hY hYη).differentiableAt
    rw [EventuallyEq.deriv_eq hYev]
    exact (hasDerivAt_fun_add hd0.hasDerivAt (hdz.hasDerivAt.const_mul 2)).deriv
  have hd2_sum : deriv (deriv (fun Y ↦ Real.log (novikovSimAlgTau3 Y))) Z =
      deriv (deriv (fun W ↦ Real.log (novikovSimAlgTau0 W))) Z +
        2 * (-(1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ) + 1 / 48 * (Z / 3) ^ (-3 / 2 : ℝ)) /
          novikovSimAlgQ0 Z ^ 2) := by
    rw [hd1_sum.deriv_eq]
    exact (hasDerivAt_fun_add hd_tau0_diff.hasDerivAt (hd2_z.const_mul 2)).deriv
  rcases quarter_powers_aux hZ with ⟨hq_pos, _, hη_eq, _, hq3, _, hqm2, hqm3, hpow8⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hqm6 : (Z / 3) ^ (-3 / 2 : ℝ) = (q ^ 6)⁻¹ := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (6 : ℕ) = 3 / 2 by norm_num,
      show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
  have hQ0 : novikovSimAlgQ0 Z = (8 * q ^ 3 - 1) / (8 * q ^ 2) := by
    rw [novikovSimAlgQ0_apply, hqm2, hq3]; field_simp [hq_pos.ne']
  have hV0 : novikovSimAlgV0Eta (novikovSimEtaCoord Z) =
      1 / (32 * q ^ 8) * (7 / 18 - 1 / 2 * (4 * q ^ 3) ^ 2) := by
    rw [novikovSimAlgV0Eta_apply, hpow8, hη_eq]
  have hV3 : novikovSimAlgV3Eta (novikovSimEtaCoord Z) =
      -(1 / (32 * q ^ 8)) *
        ((2 * (4 * q ^ 3) ^ 4 + 2 * (4 * q ^ 3) ^ 3 + 53 / 18 * (4 * q ^ 3) ^ 2 +
          14 / 9 * (4 * q ^ 3) - 7 / 18) / (8 * q ^ 3 - 1) ^ 2) := by
    rw [novikovSimAlgV3Eta_apply,
      show -(2 : ℝ) ^ (1 / 3 : ℝ) * novikovSimEtaCoord Z ^ (-8 / 3 : ℝ) =
        -((2 : ℝ) ^ (1 / 3 : ℝ) * novikovSimEtaCoord Z ^ (-8 / 3 : ℝ)) by ring,
      hpow8, hη_eq, show 2 * (4 * q ^ 3) - 1 = 8 * q ^ 3 - 1 by ring]
  have htau0 := novikovSimAlgTau0_log_deriv2 hZ
  have hd2_34 : 3 / 4 * deriv (deriv (fun Y ↦ Real.log (novikovSimAlgTau3 Y))) Z =
      novikovSimAlgV0Eta (novikovSimEtaCoord Z) +
        3 / 2 * (-(1 / 12 * (Z / 3) ^ (-3 / 4 : ℝ) + 1 / 48 * (Z / 3) ^ (-3 / 2 : ℝ)) /
          novikovSimAlgQ0 Z ^ 2) := by rw [hd2_sum]; linarith
  have h2η : 2 * novikovSimEtaCoord Z - 1 ≠ 0 := by linarith
  have h8q1 : 8 * q ^ 3 - 1 ≠ 0 := fun h0 ↦ h2η (by rw [hη_eq]; linarith)
  rw [hd2_34, hV0, hV3, hQ0, hqm3, hqm6]
  generalize hd1 : 8 * q ^ 3 - 1 = d1 at h8q1 ⊢
  field_simp [hq_pos.ne', h8q1]; subst hd1; ring
/-- For $Z > 0$ with $\eta(Z) > 1 / 2$, `novikovSimAlgTau3` satisfies `IsNovikovKKTau` for the
algebraic field $V_3(\eta(Z))$. -/
theorem isNovikovKKTau_algV3Eta_algTau3 {Z : ℝ} (hZ : 0 < Z)
    (hη : 1 / 2 < novikovSimEtaCoord Z) :
    IsNovikovKKTau (fun Y ↦ novikovSimAlgV3Eta (novikovSimEtaCoord Y)) novikovSimAlgTau3 Z := by
  rw [isNovikovKKTau_iff, novikovSimAlgTau3_log_deriv2 hZ hη]
/-- Away from the movable zero $\eta(Z) = 3 / 2$ of $P_3$, `novikovSimAlgTau3` is a reduced
Kaup–Kupershmidt tau function for `novikovSimKKFieldA 3 novikovSimAlgP3`. -/
theorem isNovikovKKTau_algTau3 {Z : ℝ} (hZ : 0 < Z) (hη1 : 1 / 2 < novikovSimEtaCoord Z)
    (hη3 : novikovSimEtaCoord Z ≠ 3 / 2) :
    IsNovikovKKTau (novikovSimKKFieldA 3 novikovSimAlgP3) novikovSimAlgTau3 Z := by
  rw [isNovikovKKTau_iff, novikovSimKKFieldA_algP3_eq_algV3Eta hZ (by linarith) hη3,
    novikovSimAlgTau3_log_deriv2 hZ hη1]
/-! ### 4. Global Smooth Spacetime Solution $U_{\mathrm{alg}} : \mathbb{R} \to \mathbb{R}$ -/
private theorem contDiffAt_novikovSimAlgZ {η : ℝ} (hη : 1 / 2 < η) :
    ContDiffAt ℝ ∞ novikovSimAlgZ η := by
  have h2η : 2 * η - 1 ≠ 0 := by linarith
  rw [novikovSimAlgZ_def]
  exact contDiffAt_id.add (contDiffAt_const.mul
    (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).log h2η))
private theorem contDiffAt_novikovSimAlgU {η : ℝ} (hη : 1 / 2 < η) :
    ContDiffAt ℝ ∞ novikovSimAlgU η := by
  have h2η : 0 < 2 * η - 1 := by linarith
  rw [novikovSimAlgU_def]
  exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).div
    (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).sqrt h2η.ne')
    (Real.sqrt_pos.mpr h2η).ne')
/-- Strict monotonicity of $z(\eta) = \eta + \tfrac{1}{2}\log(2\eta - 1)$ on $(1 / 2, \infty)$. -/
theorem strictMonoOn_novikovSimAlgZ : StrictMonoOn novikovSimAlgZ (Set.Ioi (1 / 2)) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  have hlog : Real.log (2 * x - 1) < Real.log (2 * y - 1) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [novikovSimAlgZ_apply, novikovSimAlgZ_apply]; linarith
/-- As $\eta \to (1 / 2)^+$, the similarity coordinate $z(\eta)$ tends to $-\infty$. -/
theorem tendsto_novikovSimAlgZ_nhdsGT_half :
    Tendsto novikovSimAlgZ (𝓝[>] (1 / 2)) atBot := by
  have hlin : Tendsto (fun η : ℝ ↦ 2 * η - 1) (𝓝[>] (1 / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun η : ℝ ↦ 2 * η - 1 :=
        (continuous_const.mul continuous_id).sub continuous_const
      rw [show (0 : ℝ) = 2 * (1 / 2) - 1 by ring]
      exact (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with η hη
      simp only [mem_Ioi] at hη ⊢; linarith
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hlin
  rw [tendsto_atBot] at hlog ⊢; intro B
  filter_upwards [hlog (2 * (B - 1)), Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with η h1 h2
  simp only [Function.comp_apply] at h1
  rw [novikovSimAlgZ_apply]; linarith [h2.2]
/-- As $\eta \to +\infty$, the similarity coordinate $z(\eta)$ tends to $+\infty$. -/
theorem tendsto_novikovSimAlgZ_atTop : Tendsto novikovSimAlgZ atTop atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [eventually_ge_atTop (max B 1)] with η hη
  have h1 : 1 ≤ η := le_trans (le_max_right B 1) hη
  have hlog : 0 ≤ Real.log (2 * η - 1) := Real.log_nonneg (by linarith)
  rw [novikovSimAlgZ_apply]; linarith [le_trans (le_max_left B 1) hη]
/-- Global surjectivity of $z(\eta)$ from $(1 / 2, \infty)$ onto $\mathbb{R}$. -/
theorem surjOn_novikovSimAlgZ : Set.SurjOn novikovSimAlgZ (Set.Ioi (1 / 2)) Set.univ := by
  have hcont : ContinuousOn novikovSimAlgZ (Set.Ioi (1 / 2)) :=
    fun η hη ↦ (contDiffAt_novikovSimAlgZ hη).continuousAt.continuousWithinAt
  exact isPreconnected_Ioi.intermediate_value_Iii (le_principal_iff.mpr self_mem_nhdsWithin)
    (le_principal_iff.mpr (eventually_gt_atTop (1 / 2))) hcont
    tendsto_novikovSimAlgZ_nhdsGT_half tendsto_novikovSimAlgZ_atTop
private theorem existsUnique_novikovSimAlgZ (z : ℝ) :
    ∃! η : ℝ, 1 / 2 < η ∧ novikovSimAlgZ η = z := by
  rcases surjOn_novikovSimAlgZ (mem_univ z) with ⟨η, hη_mem, hη_eq⟩
  exact ⟨η, ⟨hη_mem, hη_eq⟩, fun η' ⟨hη'_mem, hη'_eq⟩ ↦
    strictMonoOn_novikovSimAlgZ.injOn hη'_mem hη_mem (hη'_eq.trans hη_eq.symm)⟩
/-- Global inverse coordinate $\eta_{\mathrm{inv}} : \mathbb{R} \to (1 / 2, \infty)$ mapping each
$z \in \mathbb{R}$ to the unique $\eta > 1 / 2$ with $z(\eta) = z$. -/
def novikovSimAlgEtaInv (z : ℝ) : ℝ :=
  Classical.choose (existsUnique_novikovSimAlgZ z).exists
/-- Every value of `novikovSimAlgEtaInv z` lies strictly above $1 / 2$. -/
theorem novikovSimAlgEtaInv_gt_half (z : ℝ) : 1 / 2 < novikovSimAlgEtaInv z :=
  (Classical.choose_spec (existsUnique_novikovSimAlgZ z).exists).1
/-- Right-inverse identity `novikovSimAlgZ (novikovSimAlgEtaInv z) = z` for all
$z \in \mathbb{R}$. -/
@[grind =] theorem novikovSimAlgZ_etaInv (z : ℝ) :
    novikovSimAlgZ (novikovSimAlgEtaInv z) = z :=
  (Classical.choose_spec (existsUnique_novikovSimAlgZ z).exists).2
/-- Left-inverse identity `novikovSimAlgEtaInv (novikovSimAlgZ η) = η` for all $\eta > 1 / 2$. -/
@[grind =] theorem novikovSimAlgEtaInv_algZ {η : ℝ} (hη : 1 / 2 < η) :
    novikovSimAlgEtaInv (novikovSimAlgZ η) = η :=
  strictMonoOn_novikovSimAlgZ.injOn (novikovSimAlgEtaInv_gt_half _) hη
    (novikovSimAlgZ_etaInv (novikovSimAlgZ η))
/-- Characterization of `novikovSimAlgEtaInv z = η`. -/
theorem novikovSimAlgEtaInv_eq_iff {z η : ℝ} :
    novikovSimAlgEtaInv z = η ↔ 1 / 2 < η ∧ novikovSimAlgZ η = z := by
  constructor
  · rintro rfl; exact ⟨novikovSimAlgEtaInv_gt_half z, novikovSimAlgZ_etaInv z⟩
  · rintro ⟨hη, rfl⟩; exact novikovSimAlgEtaInv_algZ hη
/-- Global strict monotonicity of `novikovSimAlgEtaInv` on $\mathbb{R}$. -/
theorem strictMono_novikovSimAlgEtaInv : StrictMono novikovSimAlgEtaInv := by
  intro z₁ z₂ hz
  by_contra! hle
  have hmono := strictMonoOn_novikovSimAlgZ.monotoneOn
    (novikovSimAlgEtaInv_gt_half z₂) (novikovSimAlgEtaInv_gt_half z₁) hle
  rw [novikovSimAlgZ_etaInv, novikovSimAlgZ_etaInv] at hmono; linarith
/-- Global $C^\infty$ smoothness of `novikovSimAlgEtaInv : ℝ → ℝ`. -/
theorem contDiff_novikovSimAlgEtaInv : ContDiff ℝ ∞ novikovSimAlgEtaInv := by
  rw [contDiff_iff_contDiffAt]; intro z₀
  set η₀ := novikovSimAlgEtaInv z₀
  have hη₀ : 1 / 2 < η₀ := novikovSimAlgEtaInv_gt_half z₀
  have hz₀_eq : novikovSimAlgZ η₀ = z₀ := novikovSimAlgZ_etaInv z₀
  have hz_sm : ContDiffAt ℝ ∞ novikovSimAlgZ η₀ := contDiffAt_novikovSimAlgZ hη₀
  have hd_pos : 0 < 2 * η₀ / (2 * η₀ - 1) := div_pos (by linarith) (by linarith)
  set f' : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * η₀ / (2 * η₀ - 1)) hd_pos.ne')
  have hf' : HasFDerivAt novikovSimAlgZ (f' : ℝ →L[ℝ] ℝ) η₀ := by
    refine (hasDerivAt_novikovSimAlgZ hη₀).hasFDerivAt.congr_fderiv ?_
    ext; simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hz_sm.localInverse hf' hn0
  have hg_sm : ContDiffAt ℝ ∞ g (novikovSimAlgZ η₀) := hz_sm.to_localInverse hf' hn0
  have hg_at : g (novikovSimAlgZ η₀) = η₀ := hz_sm.localInverse_apply_image hf' hn0
  have hg_gt0 : 1 / 2 < g (novikovSimAlgZ η₀) := by rwa [hg_at]
  have hstrict := hz_sm.hasStrictFDerivAt hf' hn0
  have hg_gt : ∀ᶠ z in 𝓝 (novikovSimAlgZ η₀), 1 / 2 < g z :=
    hg_sm.continuousAt.eventually (lt_mem_nhds hg_gt0)
  have hev : g =ᶠ[𝓝 (novikovSimAlgZ η₀)] novikovSimAlgEtaInv := by
    filter_upwards [hg_gt, hstrict.eventually_right_inverse] with z hz_gt hz_inv
    exact (novikovSimAlgEtaInv_eq_iff.mpr ⟨hz_gt, hz_inv⟩).symm
  rw [← hz₀_eq]; exact hg_sm.congr_of_eventuallyEq hev.symm
/-- Global smooth similarity velocity profile
$U_{\mathrm{alg}}(z) = U(\eta_{\mathrm{inv}}(z))$ defined for all $z \in \mathbb{R}$. -/
def novikovSimAlgProfile (z : ℝ) : ℝ := novikovSimAlgU (novikovSimAlgEtaInv z)
theorem novikovSimAlgProfile_def :
    novikovSimAlgProfile = fun z ↦ novikovSimAlgU (novikovSimAlgEtaInv z) := by rfl
@[simp, grind =] theorem novikovSimAlgProfile_apply (z : ℝ) :
    novikovSimAlgProfile z = novikovSimAlgU (novikovSimAlgEtaInv z) := by rfl
/-- Parametric evaluation identity `novikovSimAlgProfile (novikovSimAlgZ η) = novikovSimAlgU η`
for all $\eta > 1 / 2$. -/
@[grind =] theorem novikovSimAlgProfile_algZ {η : ℝ} (hη : 1 / 2 < η) :
    novikovSimAlgProfile (novikovSimAlgZ η) = novikovSimAlgU η := by
  rw [novikovSimAlgProfile_apply, novikovSimAlgEtaInv_algZ hη]
/-- Global $C^\infty$ smoothness of `novikovSimAlgProfile : ℝ → ℝ`. -/
theorem contDiff_novikovSimAlgProfile : ContDiff ℝ ∞ novikovSimAlgProfile := by
  rw [contDiff_iff_contDiffAt]; intro z; rw [novikovSimAlgProfile_def]
  exact (contDiffAt_novikovSimAlgU (novikovSimAlgEtaInv_gt_half z)).comp z
    contDiff_novikovSimAlgEtaInv.contDiffAt
/-- Strict monotonicity of the algebraic profile `novikovSimAlgProfile : ℝ → ℝ`. -/
theorem strictMono_novikovSimAlgProfile : StrictMono novikovSimAlgProfile := by
  have hU_mono : StrictMonoOn novikovSimAlgU (Set.Ioi (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun η hη ↦ (contDiffAt_novikovSimAlgU hη).continuousAt.continuousWithinAt)
      (fun η hη ↦ by
        rw [interior_Ioi, mem_Ioi] at hη
        rw [(hasDerivAt_novikovSimAlgU hη).deriv]
        exact div_pos (by linarith)
          (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith))
            (Real.sqrt_pos.mpr (by linarith))))
  intro z₁ z₂ hz
  exact hU_mono (novikovSimAlgEtaInv_gt_half z₁) (novikovSimAlgEtaInv_gt_half z₂)
    (strictMono_novikovSimAlgEtaInv hz)
/-- Global solution of the third-order Novikov similarity ODE: for every $z \in \mathbb{R}$,
`novikovSimAlgProfile` satisfies `novikovSimThirdOrderODE (1 / 2) novikovSimAlgProfile z`. -/
theorem novikovSimAlgProfile_solves_thirdOrderODE (z : ℝ) :
    novikovSimThirdOrderODE (1 / 2) novikovSimAlgProfile z := by
  set η₀ := novikovSimAlgEtaInv z
  have hη₀ : 1 / 2 < η₀ := novikovSimAlgEtaInv_gt_half z
  set Z₀ := novikovSimZFromEta η₀
  have hZ₀_pos : 0 < Z₀ := novikovSimZFromEta_pos (by linarith)
  have hη_Z₀ : novikovSimEtaCoord Z₀ = η₀ := novikovSimEtaCoord_zFromEta (by linarith)
  have hη_Z₀_gt : 1 / 2 < novikovSimEtaCoord Z₀ := by rwa [hη_Z₀]
  have hQpos : 0 < novikovSimQFromR (1 / 2) novikovSimAlgR0 Z₀ := by
    rw [novikovSimQFromR_algR0 hZ₀_pos, novikovSimAlgQ0_pos_iff hZ₀_pos]; exact hη_Z₀_gt
  set z_param : ℝ → ℝ := fun Y ↦ novikovSimAlgZ (novikovSimEtaCoord Y)
  have hz_at : z_param Z₀ = z := by dsimp only [z_param]; rw [hη_Z₀, novikovSimAlgZ_etaInv]
  have hcont_eta : ContinuousAt novikovSimEtaCoord Z₀ :=
    (hasDerivAt_novikovSimEtaCoord hZ₀_pos).continuousAt
  have hnhds_Z₀ : ∀ᶠ Y in 𝓝 Z₀, 0 < Y ∧ 1 / 2 < novikovSimEtaCoord Y :=
    (eventually_gt_nhds hZ₀_pos).and (hcont_eta.eventually (lt_mem_nhds hη_Z₀_gt))
  have hR_ev : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ novikovSimAlgR0 Y ∧
      DifferentiableAt ℝ (deriv novikovSimAlgR0) Y := by
    filter_upwards [eventually_gt_nhds hZ₀_pos] with Y hY
    have hsm := contDiffAt_novikovSimAlgR0 hY
    exact ⟨diffAt_of_contDiffAt hsm (by simp), diffAt_deriv_of_contDiffAt hsm (by simp)⟩
  have hode_ev : ∀ᶠ Y in 𝓝 Z₀, novikovSimSecondOrderRODE (1 / 2) novikovSimAlgR0 Y := by
    filter_upwards [hnhds_Z₀] with Y ⟨hY, hYη⟩
      using novikovSimAlgR0_solves_secondOrderRODE hY (by linarith)
  have hz_ev : ∀ᶠ Y in 𝓝 Z₀,
      HasDerivAt z_param (novikovSimQFromR (1 / 2) novikovSimAlgR0 Y)⁻¹ Y := by
    filter_upwards [hnhds_Z₀] with Y ⟨hY, hYη⟩
    rw [novikovSimQFromR_algR0 hY]; exact hasDerivAt_novikovSimAlgZ_etaCoord hY hYη
  have hparam_ev : ∀ᶠ Y in 𝓝 Z₀,
      novikovSimAlgProfile (z_param Y) = novikovSimProfileU (1 / 2) 1 novikovSimAlgR0 Y := by
    filter_upwards [hnhds_Z₀] with Y ⟨hY, hYη⟩
    dsimp only [z_param]
    rw [novikovSimAlgProfile_algZ hYη, novikovSimProfileU_algR0_eq_algU_etaCoord hY hYη]
  have hU_sm := contDiff_novikovSimAlgProfile
  rw [← hz_at]
  exact novikovSimParametric_solves_thirdOrderODE (α := (1 / 2 : ℝ)) (ε := 1)
    (by norm_num) (by norm_num) novikovSimAlgR0 novikovSimAlgProfile z_param hZ₀_pos.ne' hQpos
    (hR_ev.mono fun _ h ↦ h.1) (hR_ev.mono fun _ h ↦ h.2) hode_ev hz_ev
    (Eventually.of_forall fun _ ↦ diffAt_of_contDiffAt hU_sm.contDiffAt (by simp))
    (Eventually.of_forall fun _ ↦ diffAt_deriv_of_contDiffAt hU_sm.contDiffAt (by simp))
    (diffAt_deriv2_of_contDiffAt hU_sm.contDiffAt (by simp)) hparam_ev
/-- Global spacetime PDE theorem: for all $x \in \mathbb{R}$ and $t > 0$,
$u(x, t) = t^{-1/2} U_{\mathrm{alg}}(x + \tfrac{1}{2}\log t)$ solves Novikov's equation in both
momentum and expanded forms. -/
theorem novikovSimAlgProfile_solves_novikovPDE (x : ℝ) {t : ℝ} (ht : 0 < t) :
    novikovMomentumResidual (novikovSimAnsatz (1 / 2) novikovSimAlgProfile) x t = 0 ∧
      novikovExpandedResidual (novikovSimAnsatz (1 / 2) novikovSimAlgProfile) x t = 0 := by
  have hU_sm := contDiff_novikovSimAlgProfile
  exact novikovSimAnsatz_solves_novikovPDE (1 / 2) novikovSimAlgProfile x ht
    (Eventually.of_forall fun _ ↦ diffAt_of_contDiffAt hU_sm.contDiffAt (by simp))
    (Eventually.of_forall fun _ ↦ diffAt_deriv_of_contDiffAt hU_sm.contDiffAt (by simp))
    (diffAt_deriv2_of_contDiffAt hU_sm.contDiffAt (by simp))
    (novikovSimAlgProfile_solves_thirdOrderODE _)
/-! ### 5. Exact Asymptotic Regimes as $\eta \to (1 / 2)^+$ ($z \to -\infty$) and
$\eta \to +\infty$ ($z \to +\infty$) -/
/-- As $\eta \to (1 / 2)^+$, the parametric velocity profile $U(\eta)$ tends to $-\infty$. -/
theorem tendsto_novikovSimAlgU_nhdsGT_half :
    Tendsto novikovSimAlgU (𝓝[>] (1 / 2)) atBot := by
  have hsqrt : Tendsto (fun η : ℝ ↦ Real.sqrt (2 * η - 1)) (𝓝[>] (1 / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun η : ℝ ↦ Real.sqrt (2 * η - 1) :=
        ((continuous_const.mul continuous_id).sub continuous_const).sqrt
      rw [show (0 : ℝ) = Real.sqrt (2 * (1 / 2 : ℝ) - 1) by
        rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, Real.sqrt_zero]]
      exact (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with η hη
      simp only [mem_Ioi] at hη ⊢; exact Real.sqrt_pos.mpr (by linarith)
  have hinv := tendsto_inv_nhdsGT_zero.comp hsqrt
  rw [tendsto_atTop] at hinv; rw [tendsto_atBot]; intro B
  set M := max (-B) 0
  filter_upwards [hinv (4 * Real.sqrt 2 * M),
    Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with η h1 h2
  simp only [Function.comp_apply] at h1
  have hs_pos : 0 < Real.sqrt (2 * η - 1) := Real.sqrt_pos.mpr (by linarith [h2.1])
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < (Real.sqrt (2 * η - 1))⁻¹ := inv_pos.mpr hs_pos
  have hnum : (η - 1) / Real.sqrt 2 ≤ -(1 / (4 * Real.sqrt 2)) := by
    rw [← neg_div, div_le_div_iff₀ hs2_pos (by positivity)]; nlinarith [h2.2, hs2_pos]
  have hprod : novikovSimAlgU η ≤ -(1 / (4 * Real.sqrt 2)) * (4 * Real.sqrt 2 * M) := by
    have heq : novikovSimAlgU η = ((η - 1) / Real.sqrt 2) * (Real.sqrt (2 * η - 1))⁻¹ := by
      rw [novikovSimAlgU_apply]; ring
    rw [heq]
    exact le_trans (mul_le_mul_of_nonneg_right hnum hinv_pos.le)
      (mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr (by positivity)))
  have hsimp : -(1 / (4 * Real.sqrt 2)) * (4 * Real.sqrt 2 * M) = -M := by
    field_simp [hs2_pos.ne']
  rw [hsimp] at hprod; linarith [le_max_left (-B) 0]
/-- Leading-order asymptotic ratio
$U(\eta) \big/ \big(-\frac{1}{2\sqrt{2}}\frac{1}{\sqrt{2\eta - 1}}\big) \to 1$ as
$\eta \to (1 / 2)^+$. -/
theorem tendsto_novikovSimAlgU_div_nhdsGT_half :
    Tendsto (fun η ↦ novikovSimAlgU η / (-1 / (2 * Real.sqrt 2) * (1 / Real.sqrt (2 * η - 1))))
      (𝓝[>] (1 / 2)) (𝓝 1) := by
  have hev : (fun η ↦ novikovSimAlgU η / (-1 / (2 * Real.sqrt 2) * (1 / Real.sqrt (2 * η - 1))))
      =ᶠ[𝓝[>] (1 / 2)] fun η ↦ 2 - 2 * η := by
    filter_upwards [eventually_mem_nhdsWithin] with η hη
    simp only [mem_Ioi] at hη
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs_eta : Real.sqrt (2 * η - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    rw [novikovSimAlgU_apply]
    generalize hs : Real.sqrt (2 * η - 1) = s at hs_eta ⊢
    field_simp [hs2, hs_eta]; ring
  have hc : Continuous fun η : ℝ ↦ 2 - 2 * η :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hlim : Tendsto (fun η : ℝ ↦ 2 - 2 * η) (𝓝[>] (1 / 2)) (𝓝 1) := by
    have h1 : (2 : ℝ) - 2 * (1 / 2) = 1 := by ring
    simpa only [h1] using
      (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm
/-- Leading-order coordinate expansion $z(\eta) - \big(\tfrac{1}{2}\log(2\eta - 1) +
\tfrac{1}{2}\big) \to 0$ as $\eta \to (1 / 2)^+$. -/
theorem tendsto_novikovSimAlgZ_sub_nhdsGT_half :
    Tendsto (fun η ↦ novikovSimAlgZ η - (1 / 2 * Real.log (2 * η - 1) + 1 / 2))
      (𝓝[>] (1 / 2)) (𝓝 0) := by
  have hfun : (fun η ↦ novikovSimAlgZ η - (1 / 2 * Real.log (2 * η - 1) + 1 / 2)) =
      fun η ↦ η - 1 / 2 := by ext η; rw [novikovSimAlgZ_apply]; ring
  rw [hfun]
  have hc : Continuous fun η : ℝ ↦ η - 1 / 2 := continuous_id.sub continuous_const
  have h0 : (1 / 2 : ℝ) - 1 / 2 = 0 := by ring
  simpa only [h0] using (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
/-- Exponential asymptotic law
$U(\eta) \big/ \big(-\frac{1}{2\sqrt{2}}\exp(-(z(\eta) - 1 / 2))\big) \to 1$ as
$\eta \to (1 / 2)^+$. -/
theorem tendsto_novikovSimAlgU_div_exp_nhdsGT_half :
    Tendsto
      (fun η ↦
        novikovSimAlgU η / (-1 / (2 * Real.sqrt 2) * Real.exp (-(novikovSimAlgZ η - 1 / 2))))
      (𝓝[>] (1 / 2)) (𝓝 1) := by
  have hev : (fun η ↦ novikovSimAlgU η /
        (-1 / (2 * Real.sqrt 2) * Real.exp (-(novikovSimAlgZ η - 1 / 2))))
      =ᶠ[𝓝[>] (1 / 2)] fun η ↦ (2 - 2 * η) * Real.exp (η - 1 / 2) := by
    filter_upwards [eventually_mem_nhdsWithin] with η hη
    simp only [mem_Ioi] at hη
    have h2η : 0 < 2 * η - 1 := by linarith
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs_eta : Real.sqrt (2 * η - 1) ≠ 0 := (Real.sqrt_pos.mpr h2η).ne'
    have hexp : Real.exp (-(novikovSimAlgZ η - 1 / 2)) =
        (Real.exp (η - 1 / 2))⁻¹ * (Real.sqrt (2 * η - 1))⁻¹ := by
      rw [novikovSimAlgZ_apply,
        show -(η + 1 / 2 * Real.log (2 * η - 1) - 1 / 2) =
          -(η - 1 / 2) + -(1 / 2 * Real.log (2 * η - 1)) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_neg,
        show 1 / 2 * Real.log (2 * η - 1) = Real.log (Real.sqrt (2 * η - 1)) by
          rw [Real.sqrt_eq_rpow, Real.log_rpow h2η],
        Real.exp_log (Real.sqrt_pos.mpr h2η)]
    rw [novikovSimAlgU_apply, hexp]
    generalize hs : Real.sqrt (2 * η - 1) = s at hs_eta ⊢
    field_simp [hs2, hs_eta, (Real.exp_pos (η - 1 / 2)).ne']; ring
  have hc : Continuous fun η : ℝ ↦ (2 - 2 * η) * Real.exp (η - 1 / 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const))
  have hlim : Tendsto (fun η : ℝ ↦ (2 - 2 * η) * Real.exp (η - 1 / 2))
      (𝓝[>] (1 / 2)) (𝓝 1) := by
    have h1 : (2 - 2 * (1 / 2 : ℝ)) * Real.exp ((1 / 2 : ℝ) - 1 / 2) = 1 := by
      rw [sub_self, Real.exp_zero]; norm_num
    simpa only [h1] using
      (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm
/-- As $z \to -\infty$, the inverse coordinate `novikovSimAlgEtaInv z` approaches $(1 / 2)^+$. -/
theorem tendsto_novikovSimAlgEtaInv_atBot :
    Tendsto novikovSimAlgEtaInv atBot (𝓝[>] (1 / 2)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall novikovSimAlgEtaInv_gt_half⟩
  rw [tendsto_order]
  refine ⟨fun b hb ↦ Eventually.of_forall fun z ↦ hb.trans (novikovSimAlgEtaInv_gt_half z),
    fun b hb ↦ ?_⟩
  filter_upwards [eventually_lt_atBot (novikovSimAlgZ b)] with z hz
  have hlt := strictMono_novikovSimAlgEtaInv hz
  rwa [novikovSimAlgEtaInv_algZ hb] at hlt
/-- As $z \to -\infty$, the global profile `novikovSimAlgProfile z` tends to $-\infty$. -/
theorem tendsto_novikovSimAlgProfile_atBot :
    Tendsto novikovSimAlgProfile atBot atBot :=
  tendsto_novikovSimAlgU_nhdsGT_half.comp tendsto_novikovSimAlgEtaInv_atBot
/-- Exponential asymptotic law
$U_{\mathrm{alg}}(z) \big/ \big(-\frac{1}{2\sqrt{2}}\exp(-(z - 1 / 2))\big) \to 1$ as
$z \to -\infty$. -/
theorem tendsto_novikovSimAlgProfile_div_exp_atBot :
    Tendsto (fun z ↦ novikovSimAlgProfile z / (-1 / (2 * Real.sqrt 2) * Real.exp (-(z - 1 / 2))))
      atBot (𝓝 1) := by
  have hcomp := tendsto_novikovSimAlgU_div_exp_nhdsGT_half.comp tendsto_novikovSimAlgEtaInv_atBot
  refine hcomp.congr fun z ↦ ?_
  simp only [Function.comp_apply, novikovSimAlgProfile_apply, novikovSimAlgZ_etaInv]
/-- Leading-order square-root asymptotic ratio
$U(\eta) \big/ \big(\tfrac{1}{2}\sqrt{\eta}\big) \to 1$ as $\eta \to +\infty$. -/
theorem tendsto_novikovSimAlgU_div_sqrt_eta_atTop :
    Tendsto (fun η ↦ novikovSimAlgU η / (1 / 2 * Real.sqrt η)) atTop (𝓝 1) := by
  have hev : (fun η ↦ novikovSimAlgU η / (1 / 2 * Real.sqrt η)) =ᶠ[atTop]
      fun η ↦ (1 - η⁻¹) / Real.sqrt (1 - 1 / 2 * η⁻¹) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη_pos : 0 < η := by linarith
    have h2η_pos : 0 < 2 * η - 1 := by linarith
    have h1_pos : 0 < 1 - 1 / 2 * η⁻¹ := by
      have : 1 / 2 * η⁻¹ < 1 / 2 * 1 := mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ hη)
        (by norm_num)
      linarith
    have hprod_sqrt : Real.sqrt 2 * Real.sqrt (2 * η - 1) * (1 / 2 * Real.sqrt η) =
        η * Real.sqrt (1 - 1 / 2 * η⁻¹) := by
      calc Real.sqrt 2 * Real.sqrt (2 * η - 1) * (1 / 2 * Real.sqrt η)
          = 1 / 2 * (Real.sqrt 2 * Real.sqrt (2 * η - 1) * Real.sqrt η) := by ring
        _ = 1 / 2 * Real.sqrt (2 * (2 * η - 1) * η) := by
            rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
        _ = 1 / 2 * Real.sqrt ((2 * η) ^ 2 * (1 - 1 / 2 * η⁻¹)) := by
            congr 2; field_simp [hη_pos.ne']
        _ = 1 / 2 * (2 * η * Real.sqrt (1 - 1 / 2 * η⁻¹)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = η * Real.sqrt (1 - 1 / 2 * η⁻¹) := by ring
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs_eta : Real.sqrt (2 * η - 1) ≠ 0 := (Real.sqrt_pos.mpr h2η_pos).ne'
    have hs_h : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
    have hs_sub : Real.sqrt (1 - 1 / 2 * η⁻¹) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
    have h1 : novikovSimAlgU η / (1 / 2 * Real.sqrt η) =
        (η - 1) / (Real.sqrt 2 * Real.sqrt (2 * η - 1) * (1 / 2 * Real.sqrt η)) := by
      rw [novikovSimAlgU_apply]
      generalize hs : Real.sqrt (2 * η - 1) = s at hs_eta ⊢
      field_simp [hs2, hs_eta, hs_h]
    rw [h1, hprod_sqrt]
    generalize hs' : Real.sqrt (1 - 1 / 2 * η⁻¹) = s' at hs_sub ⊢
    field_simp [hη_pos.ne', hs_sub]
  have hinv : Tendsto (fun η : ℝ ↦ η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun η : ℝ ↦ 1 - η⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
  have hden : Tendsto (fun η : ℝ ↦ Real.sqrt (1 - 1 / 2 * η⁻¹)) atTop
      (𝓝 (Real.sqrt (1 - 1 / 2 * 0))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  have hlim := hnum.div hden (by norm_num)
  rw [show (1 - 0) / Real.sqrt (1 - 1 / 2 * (0 : ℝ)) = 1 by simp] at hlim
  exact hlim.congr' hev.symm
/-- As $\eta \to +\infty$, the parametric velocity profile $U(\eta)$ tends to $+\infty$. -/
theorem tendsto_novikovSimAlgU_atTop : Tendsto novikovSimAlgU atTop atTop := by
  rw [tendsto_atTop]; intro B; set M := max B 0
  filter_upwards [eventually_ge_atTop (max 2 (16 * M ^ 2))] with η hη
  have hη2 : 2 ≤ η := le_trans (le_max_left _ _) hη
  have hηM : 16 * M ^ 2 ≤ η := le_trans (le_max_right _ _) hη
  have hsqrt_le : Real.sqrt (2 * η - 1) ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (2 * η - 1) := Real.sqrt_pos.mpr (by linarith)
  have hU_ge : 1 / 4 * Real.sqrt η ≤ novikovSimAlgU η := by
    have hden_le : Real.sqrt 2 * Real.sqrt (2 * η - 1) ≤ 2 * Real.sqrt η := by
      calc Real.sqrt 2 * Real.sqrt (2 * η - 1)
          ≤ Real.sqrt 2 * Real.sqrt (2 * η) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg 2)
        _ = 2 * Real.sqrt η := by
            rw [Real.sqrt_mul (by norm_num), ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    have hd1 : 0 < Real.sqrt 2 * Real.sqrt (2 * η - 1) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) hsqrt_pos
    have hd2 : 0 < 2 * Real.sqrt η := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    have h1 : (1 / 2 * η) / (2 * Real.sqrt η) ≤
        (η - 1) / (Real.sqrt 2 * Real.sqrt (2 * η - 1)) := by
      rw [div_le_div_iff₀ hd2 hd1]
      exact le_trans (mul_le_mul_of_nonneg_left hden_le (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) hd2.le)
    have h2 : (1 / 2 * η) / (2 * Real.sqrt η) = 1 / 4 * Real.sqrt η := by
      have hs : Real.sqrt η ^ 2 = η := Real.sq_sqrt (by linarith)
      have hs_ne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hs_ne]; linarith
    have h3 : novikovSimAlgU η = (η - 1) / (Real.sqrt 2 * Real.sqrt (2 * η - 1)) := by
      rw [novikovSimAlgU_apply]; ring
    linarith
  have hM_le : M ≤ 1 / 4 * Real.sqrt η := by
    have hsq : Real.sqrt ((4 * M) ^ 2) ≤ Real.sqrt η := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (by positivity : 0 ≤ 4 * M)] at hsq; linarith
  linarith [le_max_left B 0]
private theorem tendsto_two_eta_sub_one_atTop :
    Tendsto (fun η : ℝ ↦ 2 * η - 1) atTop atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [eventually_ge_atTop ((B + 1) / 2)] with η hη; linarith
/-- Leading-order coordinate ratio $z(\eta) / \eta \to 1$ as $\eta \to +\infty$. -/
theorem tendsto_novikovSimAlgZ_div_eta_atTop :
    Tendsto (fun η ↦ novikovSimAlgZ η / η) atTop (𝓝 1) := by
  have hlog_lim : Tendsto (fun η : ℝ ↦ Real.log (2 * η - 1) / (2 * η)) atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp
      tendsto_two_eta_sub_one_atTop
    refine hbase.congr fun η ↦ ?_
    simp only [Function.comp_apply, pow_one]; congr 1; ring
  have hev : (fun η ↦ novikovSimAlgZ η / η) =ᶠ[atTop]
      fun η ↦ 1 + Real.log (2 * η - 1) / (2 * η) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    rw [novikovSimAlgZ_apply]; field_simp [hη.ne']
  have hlim : Tendsto (fun η : ℝ ↦ 1 + Real.log (2 * η - 1) / (2 * η)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hlog_lim
  rw [add_zero] at hlim; exact hlim.congr' hev.symm
/-- Leading-order parametric velocity asymptotics
$U(\eta) \big/ \big(\tfrac{1}{2}\sqrt{z(\eta)}\big) \to 1$ as $\eta \to +\infty$. -/
theorem tendsto_novikovSimAlgU_div_sqrt_z_atTop :
    Tendsto (fun η ↦ novikovSimAlgU η / (1 / 2 * Real.sqrt (novikovSimAlgZ η))) atTop (𝓝 1) := by
  have hev : (fun η ↦ novikovSimAlgU η / (1 / 2 * Real.sqrt (novikovSimAlgZ η))) =ᶠ[atTop]
      fun η ↦ (novikovSimAlgU η / (1 / 2 * Real.sqrt η)) /
        Real.sqrt (novikovSimAlgZ η / η) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη_pos : 0 < η := by linarith
    have hz_pos : 0 < novikovSimAlgZ η := by
      have hlog : 0 ≤ Real.log (2 * η - 1) := Real.log_nonneg (by linarith)
      rw [novikovSimAlgZ_apply]; linarith
    rw [Real.sqrt_div hz_pos.le]
    have hs_eta : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
    have hs_z : Real.sqrt (novikovSimAlgZ η) ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
    field_simp [hs_eta, hs_z]
  have hsqrt_z : Tendsto (fun η ↦ Real.sqrt (novikovSimAlgZ η / η)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp tendsto_novikovSimAlgZ_div_eta_atTop
  rw [Real.sqrt_one] at hsqrt_z
  have hlim := tendsto_novikovSimAlgU_div_sqrt_eta_atTop.div hsqrt_z one_ne_zero
  rw [div_one] at hlim; exact hlim.congr' hev.symm
/-- As $z \to +\infty$, the inverse coordinate `novikovSimAlgEtaInv z` tends to $+\infty$. -/
theorem tendsto_novikovSimAlgEtaInv_atTop : Tendsto novikovSimAlgEtaInv atTop atTop := by
  rw [tendsto_atTop]; intro B; set B' := max B 1
  have hB' : 1 / 2 < B' := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
  filter_upwards [eventually_ge_atTop (novikovSimAlgZ B')] with z hz
  have hmono := strictMono_novikovSimAlgEtaInv.monotone hz
  rw [novikovSimAlgEtaInv_algZ hB'] at hmono
  exact le_trans (le_max_left B 1) hmono
/-- As $z \to +\infty$, the global profile `novikovSimAlgProfile z` tends to $+\infty$. -/
theorem tendsto_novikovSimAlgProfile_atTop :
    Tendsto novikovSimAlgProfile atTop atTop :=
  tendsto_novikovSimAlgU_atTop.comp tendsto_novikovSimAlgEtaInv_atTop
/-- Leading-order profile asymptotics
$U_{\mathrm{alg}}(z) \big/ \big(\tfrac{1}{2}\sqrt{z}\big) \to 1$ as $z \to +\infty$. -/
theorem tendsto_novikovSimAlgProfile_div_sqrt_atTop :
    Tendsto (fun z ↦ novikovSimAlgProfile z / (1 / 2 * Real.sqrt z)) atTop (𝓝 1) := by
  have hcomp := tendsto_novikovSimAlgU_div_sqrt_z_atTop.comp tendsto_novikovSimAlgEtaInv_atTop
  refine hcomp.congr fun z ↦ ?_
  simp only [Function.comp_apply, novikovSimAlgProfile_apply, novikovSimAlgZ_etaInv]
/-- Coordinate reversion expansion
$\eta - \big(z(\eta) - \tfrac{1}{2}\log z(\eta) - \tfrac{1}{2}\log 2\big) \to 0$ as
$\eta \to +\infty$. -/
theorem tendsto_novikovSimAlgZ_reversion_atTop :
    Tendsto
      (fun η ↦ η - (novikovSimAlgZ η - 1 / 2 * Real.log (novikovSimAlgZ η) - 1 / 2 * Real.log 2))
      atTop (𝓝 0) := by
  have hev : (fun η ↦ η -
        (novikovSimAlgZ η - 1 / 2 * Real.log (novikovSimAlgZ η) - 1 / 2 * Real.log 2))
      =ᶠ[atTop] fun η ↦ 1 / 2 * Real.log ((novikovSimAlgZ η / η) / (1 - 1 / 2 * η⁻¹)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη_pos : 0 < η := by linarith
    have h2η_pos : 0 < 2 * η - 1 := by linarith
    have hz_pos : 0 < novikovSimAlgZ η := by
      have hlog : 0 ≤ Real.log (2 * η - 1) := Real.log_nonneg (by linarith)
      rw [novikovSimAlgZ_apply]; linarith
    have hsub : 1 - 1 / 2 * η⁻¹ = (2 * η - 1) / (2 * η) := by field_simp [hη_pos.ne']
    have hquot : (novikovSimAlgZ η / η) / (1 - 1 / 2 * η⁻¹) =
        2 * novikovSimAlgZ η / (2 * η - 1) := by
      rw [hsub]
      generalize hd : 2 * η - 1 = d at h2η_pos ⊢
      field_simp [hη_pos.ne', h2η_pos.ne']
    rw [hquot, Real.log_div (by positivity) h2η_pos.ne',
      Real.log_mul two_ne_zero hz_pos.ne', novikovSimAlgZ_apply]; ring
  have hrat : Tendsto (fun η ↦ (novikovSimAlgZ η / η) / (1 - 1 / 2 * η⁻¹)) atTop
      (𝓝 (1 / (1 - 1 / 2 * (0 : ℝ)))) :=
    tendsto_novikovSimAlgZ_div_eta_atTop.div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by norm_num)
  rw [show (1 : ℝ) / (1 - 1 / 2 * 0) = 1 by ring] at hrat
  have hlim : Tendsto (fun η ↦ 1 / 2 * Real.log ((novikovSimAlgZ η / η) / (1 - 1 / 2 * η⁻¹)))
      atTop (𝓝 (1 / 2 * Real.log 1)) :=
    tendsto_const_nhds.mul (hrat.log one_ne_zero)
  rw [Real.log_one, mul_zero] at hlim; exact hlim.congr' hev.symm
/-- Direct $z \to +\infty$ coordinate reversion
$\eta_{\mathrm{inv}}(z) - \big(z - \tfrac{1}{2}\log z - \tfrac{1}{2}\log 2\big) \to 0$. -/
theorem tendsto_novikovSimAlgEtaInv_reversion_atTop :
    Tendsto (fun z ↦ novikovSimAlgEtaInv z - (z - 1 / 2 * Real.log z - 1 / 2 * Real.log 2))
      atTop (𝓝 0) := by
  have hcomp := tendsto_novikovSimAlgZ_reversion_atTop.comp tendsto_novikovSimAlgEtaInv_atTop
  refine hcomp.congr fun z ↦ ?_
  simp only [Function.comp_apply, novikovSimAlgZ_etaInv]
/-- Refined $o(z^{-1})$ asymptotic expansion of $U(\eta)$ as $\eta \to +\infty$:
$z(\eta)\Big(\frac{U(\eta)}{\frac{1}{2}\sqrt{z(\eta)}} -
\big(1 - \tfrac{1}{4} z(\eta)^{-1}\log z(\eta) -
\tfrac{1}{4}(3 + \log 2) z(\eta)^{-1}\big)\Big) \to 0$. -/
theorem tendsto_novikovSimAlgU_refined_atTop :
    Tendsto (fun η ↦ novikovSimAlgZ η *
        (novikovSimAlgU η / (1 / 2 * Real.sqrt (novikovSimAlgZ η)) -
          (1 - 1 / 4 * (novikovSimAlgZ η)⁻¹ * Real.log (novikovSimAlgZ η) -
            1 / 4 * (3 + Real.log 2) * (novikovSimAlgZ η)⁻¹)))
      atTop (𝓝 0) := by
  set A : ℝ → ℝ := fun η ↦ novikovSimAlgU η / (1 / 2 * Real.sqrt (novikovSimAlgZ η))
  set B : ℝ → ℝ := fun η ↦ 1 - 1 / 4 * (novikovSimAlgZ η)⁻¹ * Real.log (novikovSimAlgZ η) -
    1 / 4 * (3 + Real.log 2) * (novikovSimAlgZ η)⁻¹
  have hinv_z : Tendsto (fun z : ℝ ↦ z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlog_div_z : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog2_div_z : Tendsto (fun z : ℝ ↦ Real.log z ^ 2 / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hB_lim : Tendsto B atTop (𝓝 1) := by
    have h1 := hlog_div_z.comp tendsto_novikovSimAlgZ_atTop
    have h2 := hinv_z.comp tendsto_novikovSimAlgZ_atTop
    have hfun : B = fun η ↦ 1 - 1 / 4 * (Real.log (novikovSimAlgZ η) / novikovSimAlgZ η) -
        1 / 4 * (3 + Real.log 2) * (novikovSimAlgZ η)⁻¹ := by ext η; dsimp only [B]; ring
    rw [hfun]
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)).sub
      (tendsto_const_nhds.mul h2)
  have hAB_lim : Tendsto (fun η ↦ A η + B η) atTop (𝓝 2) := by
    simpa only [show (1 : ℝ) + 1 = 2 by ring] using tendsto_novikovSimAlgU_div_sqrt_z_atTop.add
      hB_lim
  have hsq_diff_ev : (fun η ↦ novikovSimAlgZ η * (A η ^ 2 - B η ^ 2)) =ᶠ[atTop]
      fun η ↦ (η - (novikovSimAlgZ η - 1 / 2 * Real.log (novikovSimAlgZ η) -
          1 / 2 * Real.log 2)) +
        1 / (2 * (2 * η - 1)) -
        (Real.log (novikovSimAlgZ η) + (3 + Real.log 2)) ^ 2 / (16 * novikovSimAlgZ η) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have h2η_pos : 0 < 2 * η - 1 := by linarith
    have hz_pos : 0 < novikovSimAlgZ η := by
      have hlog : 0 ≤ Real.log (2 * η - 1) := Real.log_nonneg (by linarith)
      rw [novikovSimAlgZ_apply]; linarith
    have hA_sq : novikovSimAlgZ η * (A η ^ 2 - 1) =
        2 * (η - 1) ^ 2 / (2 * η - 1) - novikovSimAlgZ η := by
      dsimp only [A]
      rw [novikovSimAlgU_apply, div_pow, mul_pow, div_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt h2η_pos.le, Real.sq_sqrt hz_pos.le]
      have h2η_ne : 2 * η - 1 ≠ 0 := h2η_pos.ne'
      have hz_ne : novikovSimAlgZ η ≠ 0 := hz_pos.ne'
      generalize hd : 2 * η - 1 = d at h2η_ne ⊢
      generalize hz : novikovSimAlgZ η = z at hz_ne ⊢
      field_simp [h2η_ne, hz_ne]
    have hpoly : 2 * (η - 1) ^ 2 / (2 * η - 1) = η - 3 / 2 + 1 / (2 * (2 * η - 1)) := by
      have h2η_ne : 2 * η - 1 ≠ 0 := h2η_pos.ne'
      generalize hd : 2 * η - 1 = d at h2η_ne ⊢
      field_simp [h2η_ne]; subst hd; ring
    have hB_sq : novikovSimAlgZ η * (B η ^ 2 - 1) =
        -(3 + Real.log 2 + Real.log (novikovSimAlgZ η)) / 2 +
          (Real.log (novikovSimAlgZ η) + (3 + Real.log 2)) ^ 2 / (16 * novikovSimAlgZ η) := by
      dsimp only [B]
      have hz_ne : novikovSimAlgZ η ≠ 0 := hz_pos.ne'
      generalize hz : novikovSimAlgZ η = z at hz_ne ⊢
      field_simp [hz_ne]; ring
    have hdiff : novikovSimAlgZ η * (A η ^ 2 - B η ^ 2) =
        novikovSimAlgZ η * (A η ^ 2 - 1) - novikovSimAlgZ η * (B η ^ 2 - 1) := by ring
    rw [hdiff, hA_sq, hpoly, hB_sq]; ring
  have hrem_z : Tendsto
      (fun z : ℝ ↦ (Real.log z + (3 + Real.log 2)) ^ 2 / (16 * z)) atTop (𝓝 0) := by
    set c := 3 + Real.log 2
    have hev_z : (fun z : ℝ ↦ (Real.log z + c) ^ 2 / (16 * z)) =ᶠ[atTop]
        fun z ↦ 1 / 16 * (Real.log z ^ 2 / z + 2 * c * (Real.log z / z) + c ^ 2 * z⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      field_simp [hz.ne']; ring
    have hsum := (hlog2_div_z.add (tendsto_const_nhds (x := 2 * c).mul hlog_div_z)).add
      (tendsto_const_nhds (x := c ^ 2).mul hinv_z)
    simpa using (tendsto_const_nhds (x := (1 / 16 : ℝ)).mul hsum).congr' hev_z.symm
  have hterm2 : Tendsto (fun η : ℝ ↦ 1 / (2 * (2 * η - 1))) atTop (𝓝 0) := by
    have h1 := hinv_z.comp tendsto_two_eta_sub_one_atTop
    have h2 := tendsto_const_nhds (x := (1 / 2 : ℝ)).mul h1
    rw [mul_zero] at h2
    refine h2.congr fun η ↦ ?_
    simp only [Function.comp_apply]
    rw [one_div, one_div, mul_inv_rev, mul_comm]
  have hsq_lim : Tendsto (fun η ↦ novikovSimAlgZ η * (A η ^ 2 - B η ^ 2)) atTop (𝓝 0) := by
    have h3 := (tendsto_novikovSimAlgZ_reversion_atTop.add hterm2).sub
      (hrem_z.comp tendsto_novikovSimAlgZ_atTop)
    simpa using h3.congr' hsq_diff_ev.symm
  have hrat_ev : (fun η ↦ novikovSimAlgZ η * (A η - B η)) =ᶠ[atTop]
      fun η ↦ (novikovSimAlgZ η * (A η ^ 2 - B η ^ 2)) / (A η + B η) := by
    filter_upwards [hAB_lim.eventually_ne two_ne_zero] with η hne
    generalize hs : A η + B η = s at hne ⊢
    have hA_eq : A η = s - B η := by linarith
    rw [hA_eq]; field_simp [hne]; ring
  have hfinal := hsq_lim.div hAB_lim two_ne_zero
  rw [zero_div] at hfinal; exact hfinal.congr' hrat_ev.symm
/-- Refined $o(z^{-1})$ asymptotic expansion of the global profile $U_{\mathrm{alg}}(z)$ as
$z \to +\infty$:
$z\Big(\frac{U_{\mathrm{alg}}(z)}{\frac{1}{2}\sqrt{z}} -
\big(1 - \tfrac{1}{4} z^{-1}\log z - \tfrac{1}{4}(3 + \log 2) z^{-1}\big)\Big) \to 0$. -/
theorem tendsto_novikovSimAlgProfile_refined_atTop :
    Tendsto (fun z ↦ z *
        (novikovSimAlgProfile z / (1 / 2 * Real.sqrt z) -
          (1 - 1 / 4 * z⁻¹ * Real.log z - 1 / 4 * (3 + Real.log 2) * z⁻¹)))
      atTop (𝓝 0) := by
  have hcomp := tendsto_novikovSimAlgU_refined_atTop.comp tendsto_novikovSimAlgEtaInv_atTop
  refine hcomp.congr fun z ↦ ?_
  simp only [Function.comp_apply, novikovSimAlgProfile_apply, novikovSimAlgZ_etaInv]

end Papers.arxiv_2205_14767
end
