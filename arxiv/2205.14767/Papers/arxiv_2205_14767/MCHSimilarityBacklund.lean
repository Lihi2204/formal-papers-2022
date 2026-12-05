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

public import Papers.arxiv_2205_14767.MCHSimilarity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Bäcklund Transformations, Reduced KdV Field, and Movable Singularities for mCH Similarity

This module formalizes the Bäcklund transformations $P_\pm$, Miura and Darboux–Miura relations,
movable simple-zero and double-pole Laurent expansions (Remark 2.5), and the tau-function criterion
`IsMCHKdVTau` from Section 2.3 of Barnes, Hone, Senthilvelan, and Stalin (`arXiv:2205.14767v1`),
under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2205_14767.mchSimBacklundMinus`, `Papers.arxiv_2205_14767.mchSimBacklundPlus`,
  `Papers.arxiv_2205_14767.mchSimReducedKdVField`,
  `Papers.arxiv_2205_14767.mchSimPainleveIIIODE_movableZero_taylor`,
  `Papers.arxiv_2205_14767.mchSimReducedKdVField_tendsto_at_movableZero_painleveIII`,
  `Papers.arxiv_2205_14767.mchSimReducedKdVField_tendsto_at_movablePole_general`,
  `Papers.arxiv_2205_14767.IsMCHKdVTau`,
  `Papers.arxiv_2205_14767.isMCHKdVTau_movableSimpleZero_laurent`.

## Source correspondence
* Section 2.3, (2.65)–(2.67), Remark 2.5: `mchSimBacklundMinus`, `mchSimBacklundPlus`,
  `mchSimReducedKdVField`, `mchSimPainleveIIIODE_movableZero_taylor`,
  `mchSimReducedKdVField_tendsto_at_movableZero_of_factor`,
  `mchSimReducedKdVField_tendsto_at_movableZero_painleveIII`,
  `mchSimReducedKdVField_tendsto_at_movablePole_general`, `IsMCHKdVTau`,
  `isMCHKdVTau_exp_linear_mul`, `isMCHKdVTau_movableSimpleZero_laurent`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2205_14767
open Filter Topology
open scoped ContDiff

private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by convert hf.pow 2 using 1; ring
private theorem hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_neg' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ -f y) (-f') x := hf.neg
private theorem hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hx
private theorem hasDerivAt_comp' (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x := hf.comp x hg
private theorem eq_of_hasDerivAt_eventuallyEq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : f =ᶠ[𝓝 x] g) : f' = g' :=
  hf.unique (hg.congr_of_eventuallyEq h)
private theorem diffAt_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : DifferentiableAt ℝ f x :=
  (hf.of_le hn).differentiableAt one_ne_zero
private theorem diffAt_deriv_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.of_le hn).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero
private theorem diffAt_deriv2_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 3 ≤ n) : DifferentiableAt ℝ (deriv (deriv f)) x :=
  (((hf.of_le hn).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).derivWithin
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
private theorem contDiffAt_three_diffs {U : ℝ → ℝ} {z : ℝ} (h : ContDiffAt ℝ ∞ U z) :
    DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
      DifferentiableAt ℝ (deriv (deriv U)) z := by
  have h3 : ContDiffAt ℝ 3 U z := h.of_le (by simp)
  exact ⟨diffAt_of_contDiffAt h3 (by norm_num), diffAt_deriv_of_contDiffAt h3 (by norm_num),
    diffAt_deriv2_of_contDiffAt h3 le_rfl⟩
private theorem contDiffAt_eventually_three_diffs {U : ℝ → ℝ} {z₀ : ℝ}
    (h : ContDiffAt ℝ ∞ U z₀) :
    ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
      DifferentiableAt ℝ (deriv (deriv U)) z :=
  ((h.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hz ↦
    ⟨diffAt_of_contDiffAt hz (by norm_num), diffAt_deriv_of_contDiffAt hz (by norm_num),
      diffAt_deriv2_of_contDiffAt hz le_rfl⟩
private theorem contDiffAt_taylor_tendsto_zero {f : ℝ → ℝ} {Z₀ : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f Z₀) :
    Tendsto (fun Z ↦ (f Z - taylorWithinEval f n Set.univ Z₀ Z) / (Z - Z₀) ^ n)
      (𝓝[≠] Z₀) (𝓝 0) := by
  obtain ⟨r, hr₀, hr⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hf.eventually (by simp))
  have ht := Real.taylor_tendsto (convex_ball Z₀ r) (Metric.mem_ball_self hr₀)
    (fun y hy ↦ (hr hy).contDiffWithinAt)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds Z₀ hr₀)] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall fun Z ↦ ?_)
  have hteq :
      taylorWithinEval f n (Metric.ball Z₀ r) Z₀ Z = taylorWithinEval f n Set.univ Z₀ Z := by
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hf.of_le (mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk)))
      (Metric.mem_ball_self hr₀)]
  rw [hteq]
private theorem taylorWithinEval_univ_one (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 1 Set.univ x y = f x + deriv f x * (y - x) := by
  simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one, mul_comm]
private theorem taylorWithinEval_univ_three (f : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval f 3 Set.univ x y =
      f x + deriv f x * (y - x) + 1 / 2 * deriv (deriv f) x * (y - x) ^ 2 +
        1 / 6 * deriv (deriv (deriv f)) x * (y - x) ^ 3 := by
  rw [taylorWithinEval_succ, TauCeti.taylorWithinEval_univ_two, iteratedDerivWithin_univ,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Nat.reduceAdd, Nat.factorial_succ, Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-! ### 3. Bäcklund Transformations, Reduced KdV Field, Remark 2.5, and Theorem 2.6 -/

/-- Bäcklund transformation $P_-(Z) = \frac{Z(-P'(Z) + 1)}{2P(Z)^2} + \frac{1 - a}{2P(Z)}$
shifting $a \mapsto a - 2$. -/
@[expose, simp, grind =] noncomputable def mchSimBacklundMinus (a : ℝ) (P : ℝ → ℝ)
    (Z : ℝ) : ℝ :=
  Z * (-deriv P Z + 1) / (2 * P Z ^ 2) + (1 - a) / (2 * P Z)
/-- Definitional formula for `mchSimBacklundMinus`. -/
@[simp, grind =] theorem mchSimBacklundMinus_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    mchSimBacklundMinus a P Z =
      Z * (-deriv P Z + 1) / (2 * P Z ^ 2) + (1 - a) / (2 * P Z) := rfl
/-- Bäcklund transformation $P_+(Z) = \frac{Z(P'(Z) + 1)}{2P(Z)^2} + \frac{-1 - a}{2P(Z)}$
shifting $a \mapsto a + 2$. -/
@[expose, simp, grind =] noncomputable def mchSimBacklundPlus (a : ℝ) (P : ℝ → ℝ)
    (Z : ℝ) : ℝ :=
  Z * (deriv P Z + 1) / (2 * P Z ^ 2) + (-1 - a) / (2 * P Z)
/-- Relation $P_-(Z) P(Z) = \mathrm{mchSimFFromP}((a - 1)/2, P, Z)$ for $P(Z) \neq 0$. -/
theorem mchSimBacklundMinus_mul_eq_mchSimFFromP (a : ℝ) (P : ℝ → ℝ) {Z : ℝ} (hPZ : P Z ≠ 0) :
    mchSimBacklundMinus a P Z * P Z = mchSimFFromP ((a - 1) / 2) P Z := by
  simp only [mchSimBacklundMinus, mchSimFFromP_def]; field_simp [hPZ]; ring
/-- First derivative relation $(P_-'(Z) + 1) P(Z) = -P_-(Z) (P'(Z) - 1)$ for a solution $P$ of
`mchSimPainleveIIIODE a P Z`. -/
theorem deriv_mchSimBacklundMinus_of_painleveIIIODE (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hPm : DifferentiableAt ℝ (mchSimBacklundMinus a P) Z) (hODE : ∀ᶠ W in 𝓝 Z, P W ≠ 0)
    (hPODE : mchSimPainleveIIIODE a P Z) :
    (deriv (mchSimBacklundMinus a P) Z + 1) * P Z =
      -mchSimBacklundMinus a P Z * (deriv P Z - 1) := by
  set α := (a - 1) / 2
  have h_eq : deriv (mchSimBacklundMinus a P) Z * P Z + mchSimBacklundMinus a P Z * deriv P Z =
      deriv (mchSimFFromP α P) Z := by
    rw [← (hasDerivAt_mul' hPm.hasDerivAt hP.hasDerivAt).deriv,
      Filter.EventuallyEq.deriv_eq (hODE.mono fun W hPW ↦
        mchSimBacklundMinus_mul_eq_mchSimFFromP a P hPW)]
  rw [deriv_mchSimFFromP_of_painleveIIIODE α a P Z hZ hPZ hP hP1 hPODE,
    ← mchSimBacklundMinus_mul_eq_mchSimFFromP a P hPZ, mul_div_cancel_right₀ _ hPZ,
    show 2 * α + 1 - a = 0 by dsimp [α]; ring, zero_div, add_zero] at h_eq; linarith
/-- Bäcklund inversion: applying `mchSimBacklundPlus (a - 2)` to `mchSimBacklundMinus a P`
recovers $P(Z)$ for any solution $P$ of `mchSimPainleveIIIODE a P Z`. -/
theorem mchSimBacklundPlus_mchSimBacklundMinus (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hPmZ : mchSimBacklundMinus a P Z ≠ 0) (hP : DifferentiableAt ℝ P Z)
    (hP1 : DifferentiableAt ℝ (deriv P) Z) (hPm : DifferentiableAt ℝ (mchSimBacklundMinus a P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, P W ≠ 0) (hPODE : mchSimPainleveIIIODE a P Z) :
    mchSimBacklundPlus (a - 2) (mchSimBacklundMinus a P) Z = P Z := by
  have h1 := deriv_mchSimBacklundMinus_of_painleveIIIODE a P Z hZ hPZ hP hP1 hPm hODE hPODE
  have h2 : Z * (-deriv P Z + 1) = 2 * P Z ^ 2 * mchSimBacklundMinus a P Z - (1 - a) * P Z := by
    dsimp [mchSimBacklundMinus]; field_simp [hPZ]; ring
  rw [mchSimBacklundPlus]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hPmZ)) hPZ)
  rw [show 2 * mchSimBacklundMinus a P Z ^ 2 * P Z *
      (Z * (deriv (mchSimBacklundMinus a P) Z + 1) / (2 * mchSimBacklundMinus a P Z ^ 2) +
        (-1 - (a - 2)) / (2 * mchSimBacklundMinus a P Z)) =
      Z * ((deriv (mchSimBacklundMinus a P) Z + 1) * P Z) +
        (1 - a) * mchSimBacklundMinus a P Z * P Z by field_simp [hPmZ]; ring, h1]
  linear_combination mchSimBacklundMinus a P Z * h2
/-- The Bäcklund transform $P_- = \mathrm{mchSimBacklundMinus}(a, P)$ solves
`mchSimPainleveIIIODE (a - 2) P_- Z`. -/
theorem mchSimBacklundMinus_solves_painleveIIIODE (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hPmZ : mchSimBacklundMinus a P Z ≠ 0) (hP : DifferentiableAt ℝ P Z)
    (hPm : DifferentiableAt ℝ (mchSimBacklundMinus a P) Z)
    (hPm1 : DifferentiableAt ℝ (deriv (mchSimBacklundMinus a P)) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ DifferentiableAt ℝ (mchSimBacklundMinus a P) W ∧
      mchSimPainleveIIIODE a P W) :
    mchSimPainleveIIIODE (a - 2) (mchSimBacklundMinus a P) Z := by
  set Pm := mchSimBacklundMinus a P
  have h_rel_ev : ∀ᶠ W in 𝓝 Z, W * (deriv Pm W + 1) = 2 * Pm W ^ 2 * P W + (a - 1) * Pm W := by
    filter_upwards [hODE, hODE.eventually_nhds] with W ⟨hW, hPW, hPd, hP1d, hPmd, hPODE⟩ hW_ev
    have h1 := deriv_mchSimBacklundMinus_of_painleveIIIODE a P W hW hPW hPd hP1d hPmd
      (hW_ev.mono fun Y hY ↦ hY.2.1) hPODE
    have h2 : W * (-deriv P W + 1) = 2 * P W ^ 2 * Pm W - (1 - a) * P W := by
      dsimp [Pm, mchSimBacklundMinus]; field_simp [hPW]; ring
    exact mul_left_cancel₀ hPW (by linear_combination W * h1 + Pm W * h2)
  have h_deriv_eq := eq_of_hasDerivAt_eventuallyEq
    (hasDerivAt_mul' (hasDerivAt_id' Z) (hPm1.hasDerivAt.add_const 1))
    (hasDerivAt_add' (hasDerivAt_mul' ((hasDerivAt_sq hPm.hasDerivAt).const_mul 2) hP.hasDerivAt)
      (hPm.hasDerivAt.const_mul (a - 1))) h_rel_ev
  have hZ_self := hODE.self_of_nhds
  have h1 := deriv_mchSimBacklundMinus_of_painleveIIIODE a P Z hZ hPZ hP hZ_self.2.2.2.1 hPm
    (hODE.mono fun Y hY ↦ hY.2.1) hZ_self.2.2.2.2.2
  have h2 : Z * (deriv Pm Z + 1) = 2 * Pm Z ^ 2 * P Z + (a - 1) * Pm Z := h_rel_ev.self_of_nhds
  rw [mchSimPainleveIIIODE_def]; apply mul_left_cancel₀ (mul_ne_zero hZ hPmZ)
  rw [show Z * Pm Z * ((deriv Pm Z) ^ 2 / Pm Z - deriv Pm Z / Z + (2 * Pm Z ^ 2 + (a - 2)) / Z -
    1 / Pm Z) = Z * deriv Pm Z ^ 2 - Pm Z * deriv Pm Z + 2 * Pm Z ^ 3 + (a - 2) * Pm Z - Z by
    field_simp [hZ, hPmZ]; ring]
  linear_combination Pm Z * h_deriv_eq + 2 * Pm Z ^ 2 * h1 - (deriv Pm Z - 1) * h2
/-- Derivative relation $(P_+'(Z) - 1) P(Z) = -P_+(Z) (P'(Z) + 1)$ for `mchSimBacklundPlus`. -/
theorem deriv_mchSimBacklundPlus_of_painleveIIIODE (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hPp : DifferentiableAt ℝ (mchSimBacklundPlus a P) Z) (hODE : ∀ᶠ W in 𝓝 Z, P W ≠ 0)
    (hPODE : mchSimPainleveIIIODE a P Z) :
    (deriv (mchSimBacklundPlus a P) Z - 1) * P Z =
      -mchSimBacklundPlus a P Z * (deriv P Z + 1) := by
  have h_prod : ∀ᶠ W in 𝓝 Z, mchSimBacklundPlus a P W * P W =
      (W * (deriv P W + 1)) / (2 * P W) - (a + 1) / 2 :=
    hODE.mono fun W hPW ↦ by dsimp [mchSimBacklundPlus]; field_simp [hPW]; ring
  have h_eq := eq_of_hasDerivAt_eventuallyEq (hasDerivAt_mul' hPp.hasDerivAt hP.hasDerivAt)
    ((hasDerivAt_div' (hasDerivAt_mul' (hasDerivAt_id' Z) (hP1.hasDerivAt.add_const 1))
      (hP.hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hPZ)).sub_const ((a + 1) / 2)) h_prod
  rw [mchSimPainleveIIIODE_def] at hPODE; rw [hPODE] at h_eq
  have h_simp : ((1 * (deriv P Z + 1) +
      Z * (deriv P Z ^ 2 / P Z - deriv P Z / Z + (2 * P Z ^ 2 + a) / Z - 1 / P Z)) * (2 * P Z) -
      Z * (deriv P Z + 1) * (2 * deriv P Z)) / (2 * P Z) ^ 2 =
      -mchSimBacklundPlus a P Z + P Z := by
    dsimp [mchSimBacklundPlus]; field_simp [hZ, hPZ]; ring
  linarith [h_eq, h_simp]
/-- The Bäcklund transform $P_+ = \mathrm{mchSimBacklundPlus}(a, P)$ solves
`mchSimPainleveIIIODE (a + 2) P_+ Z`. -/
theorem mchSimBacklundPlus_solves_painleveIIIODE (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hPpZ : mchSimBacklundPlus a P Z ≠ 0) (hP : DifferentiableAt ℝ P Z)
    (hPp : DifferentiableAt ℝ (mchSimBacklundPlus a P) Z)
    (hPp1 : DifferentiableAt ℝ (deriv (mchSimBacklundPlus a P)) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ DifferentiableAt ℝ (mchSimBacklundPlus a P) W ∧
      mchSimPainleveIIIODE a P W) :
    mchSimPainleveIIIODE (a + 2) (mchSimBacklundPlus a P) Z := by
  set Pp := mchSimBacklundPlus a P
  have h_rel_ev : ∀ᶠ W in 𝓝 Z, W * (deriv Pp W - 1) = -2 * Pp W ^ 2 * P W - (a + 1) * Pp W := by
    filter_upwards [hODE, hODE.eventually_nhds] with W ⟨hW, hPW, hPd, hP1d, hPpd, hPODE⟩ hW_ev
    have h1 := deriv_mchSimBacklundPlus_of_painleveIIIODE a P W hW hPW hPd hP1d hPpd
      (hW_ev.mono fun Y hY ↦ hY.2.1) hPODE
    have h2 : W * (deriv P W + 1) = 2 * P W ^ 2 * Pp W + (a + 1) * P W := by
      dsimp [Pp, mchSimBacklundPlus]; field_simp [hPW]; ring
    exact mul_left_cancel₀ hPW (by linear_combination W * h1 - Pp W * h2)
  have h_deriv_eq := eq_of_hasDerivAt_eventuallyEq
    (hasDerivAt_mul' (hasDerivAt_id' Z) (hPp1.hasDerivAt.sub_const 1))
    (hasDerivAt_sub' (hasDerivAt_mul' ((hasDerivAt_sq hPp.hasDerivAt).const_mul (-2))
      hP.hasDerivAt) (hPp.hasDerivAt.const_mul (a + 1))) h_rel_ev
  have hZ_self := hODE.self_of_nhds
  have h1 := deriv_mchSimBacklundPlus_of_painleveIIIODE a P Z hZ hPZ hP hZ_self.2.2.2.1 hPp
    (hODE.mono fun Y hY ↦ hY.2.1) hZ_self.2.2.2.2.2
  have h2 : Z * (deriv Pp Z - 1) = -2 * Pp Z ^ 2 * P Z - (a + 1) * Pp Z := h_rel_ev.self_of_nhds
  rw [mchSimPainleveIIIODE_def]; apply mul_left_cancel₀ (mul_ne_zero hZ hPpZ)
  rw [show Z * Pp Z * ((deriv Pp Z) ^ 2 / Pp Z - deriv Pp Z / Z + (2 * Pp Z ^ 2 + (a + 2)) / Z -
    1 / Pp Z) = Z * deriv Pp Z ^ 2 - Pp Z * deriv Pp Z + 2 * Pp Z ^ 3 + (a + 2) * Pp Z - Z by
    field_simp [hZ, hPpZ]; ring]
  linear_combination Pp Z * h_deriv_eq - 2 * Pp Z ^ 2 * h1 - (deriv Pp Z + 1) * h2
/-- Scaled reduced KdV field $\bar{V}(Z)$ associated with a Painlevé III transcendent $P(Z)$. -/
@[expose, simp, grind =] noncomputable def mchSimReducedKdVField (a : ℝ) (P : ℝ → ℝ)
    (Z : ℝ) : ℝ :=
  -1 / (4 * P Z ^ 2) * (deriv P Z ^ 2 - 1) + 1 / (2 * Z * P Z) * (deriv P Z - 2 * P Z ^ 2 - a)
/-- Definitional formula for `mchSimReducedKdVField`. -/
@[simp, grind =] theorem mchSimReducedKdVField_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    mchSimReducedKdVField a P Z =
      -1 / (4 * P Z ^ 2) * (deriv P Z ^ 2 - 1) +
        1 / (2 * Z * P Z) * (deriv P Z - 2 * P Z ^ 2 - a) := rfl
/-- Miura relation $\bar{V}(Z) = \tfrac{1}{2}\tilde{v}'(Z) - \tfrac{1}{4}\tilde{v}(Z)^2$. -/
theorem mchSimReducedKdVField_eq_miura (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0) (hPZ : P Z ≠ 0)
    (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : mchSimPainleveIIIODE a P Z) :
    mchSimReducedKdVField a P Z =
      1 / 2 * deriv (mchSimVtildeFromP P) Z - 1 / 4 * mchSimVtildeFromP P Z ^ 2 := by
  have hv := hasDerivAt_div' (hasDerivAt_neg' (hP1.hasDerivAt.sub_const 1)) hP.hasDerivAt hPZ
  rw [mchSimPainleveIIIODE_def] at hODE
  rw [show mchSimVtildeFromP P = fun W ↦ -(deriv P W - 1) / P W from rfl, hv.deriv, hODE,
    mchSimReducedKdVField]; field_simp [hZ, hPZ]; ring
/-- Reduced Darboux–Miura relation $\bar{V}_-(Z) = -\tfrac{1}{2}\tilde{v}'(Z) -
\tfrac{1}{4}\tilde{v}(Z)^2$ for $P_-$. -/
theorem mchSimReducedKdVField_backlundMinus_eq_miura (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hPmZ : mchSimBacklundMinus a P Z ≠ 0) (hP : DifferentiableAt ℝ P Z)
    (hP1 : DifferentiableAt ℝ (deriv P) Z) (hPm : DifferentiableAt ℝ (mchSimBacklundMinus a P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, P W ≠ 0) (hPODE : mchSimPainleveIIIODE a P Z) :
    mchSimReducedKdVField (a - 2) (mchSimBacklundMinus a P) Z =
      -1 / 2 * deriv (mchSimVtildeFromP P) Z - 1 / 4 * mchSimVtildeFromP P Z ^ 2 := by
  have hv := hasDerivAt_div' (hasDerivAt_neg' (hP1.hasDerivAt.sub_const 1)) hP.hasDerivAt hPZ
  have hPm' := deriv_mchSimBacklundMinus_of_painleveIIIODE a P Z hZ hPZ hP hP1 hPm hODE hPODE
  have hPm'_eq : deriv (mchSimBacklundMinus a P) Z =
      -mchSimBacklundMinus a P Z * (deriv P Z - 1) / P Z - 1 :=
    mul_right_cancel₀ hPZ (by field_simp [hPZ]; linarith [hPm'])
  rw [mchSimPainleveIIIODE_def] at hPODE
  rw [show mchSimVtildeFromP P = fun W ↦ -(deriv P W - 1) / P W from rfl, hv.deriv, hPODE,
    mchSimReducedKdVField, hPm'_eq]
  field_simp [hZ, hPZ, hPmZ]; dsimp [mchSimBacklundMinus]; field_simp [hZ, hPZ]; ring
/-- Difference of Miura-related reduced KdV fields yields $\tilde{v}' = \bar{V} - \bar{V}_-$. -/
theorem deriv_mchSimVtildeFromP_eq_sub_reducedKdVField (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hPmZ : mchSimBacklundMinus a P Z ≠ 0) (hP : DifferentiableAt ℝ P Z)
    (hP1 : DifferentiableAt ℝ (deriv P) Z) (hPm : DifferentiableAt ℝ (mchSimBacklundMinus a P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, P W ≠ 0) (hPODE : mchSimPainleveIIIODE a P Z) :
    deriv (mchSimVtildeFromP P) Z =
      mchSimReducedKdVField a P Z -
        mchSimReducedKdVField (a - 2) (mchSimBacklundMinus a P) Z := by
  rw [mchSimReducedKdVField_eq_miura a P Z hZ hPZ hP hP1 hPODE,
    mchSimReducedKdVField_backlundMinus_eq_miura a P Z hZ hPZ hPmZ hP hP1 hPm hODE hPODE]; ring
/-- At a movable simple zero $Z_0 \neq 0$ of a $C^3$ solution $P$ of `mchSimPainleveIIIODE a P`,
the Painlevé III equation forces $P'(Z_0)^2 = 1$ and $P''(Z_0) = (P'(Z_0) - a) / Z_0$
(Remark 2.5). -/
theorem mchSimPainleveIIIODE_movableZero_taylor (a : ℝ) (P : ℝ → ℝ) {Z₀ : ℝ}
    (hZ₀ : Z₀ ≠ 0) (hP : ContDiffAt ℝ 3 P Z₀) (hP₀ : P Z₀ = 0)
    (hP_ne : ∀ᶠ Z in 𝓝[≠] Z₀, P Z ≠ 0)
    (hODE : ∀ᶠ Z in 𝓝[≠] Z₀, mchSimPainleveIIIODE a P Z) :
    deriv P Z₀ ^ 2 = 1 ∧ deriv (deriv P) Z₀ = (deriv P Z₀ - a) / Z₀ := by
  have hP1_cd : ContDiffAt ℝ 2 (deriv P) Z₀ :=
    hP.derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hP2_cd : ContDiffAt ℝ 1 (deriv (deriv P)) Z₀ :=
    hP1_cd.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  set res : ℝ → ℝ := fun Z ↦ Z * P Z * deriv (deriv P) Z - Z * deriv P Z ^ 2 +
    P Z * deriv P Z - 2 * P Z ^ 3 - a * P Z + Z
  have hres_zero : res =ᶠ[𝓝[≠] Z₀] 0 := by
    filter_upwards [(eventually_ne_nhds hZ₀).filter_mono nhdsWithin_le_nhds,
      hP_ne, hODE] with Z hZ hPZ hOZ
    dsimp [res]; rw [mchSimPainleveIIIODE_def] at hOZ; field_simp [hZ, hPZ] at hOZ; linarith
  have hres_cont : ContinuousAt res Z₀ := by
    dsimp [res]
    exact ((((((continuousAt_id.mul hP.continuousAt).mul hP2_cd.continuousAt).sub
      (continuousAt_id.mul (hP1_cd.continuousAt.pow 2))).add
      (hP.continuousAt.mul hP1_cd.continuousAt)).sub
      ((hP.continuousAt.pow 3).const_mul 2)).sub
      (hP.continuousAt.const_mul a)).add continuousAt_id
  have hres_at : res Z₀ = Z₀ * (1 - deriv P Z₀ ^ 2) := by dsimp [res]; rw [hP₀]; ring
  have h1 : Z₀ * (1 - deriv P Z₀ ^ 2) = 0 :=
    tendsto_nhds_unique ((hres_at ▸ hres_cont.tendsto).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hres_zero.symm)
  have hP'sq : deriv P Z₀ ^ 2 = 1 := by
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact absurd h0 hZ₀
    · linarith
  set q : ℝ → ℝ := fun Z ↦ Z * slope P Z₀ Z * deriv (deriv P) Z -
    Z * slope (fun W ↦ deriv P W ^ 2) Z₀ Z + slope P Z₀ Z * deriv P Z -
    (2 * P Z ^ 2 + a) * slope P Z₀ Z
  have hq_zero : q =ᶠ[𝓝[≠] Z₀] 0 := by
    filter_upwards [self_mem_nhdsWithin, hres_zero] with Z hZZ₀ hZres
    have hsub : Z - Z₀ ≠ 0 := sub_ne_zero.mpr hZZ₀
    have hq_mul : (Z - Z₀) * q Z = res Z := by
      dsimp [q, res]; rw [slope_def_field, slope_def_field, hP₀, hP'sq, sub_zero]
      field_simp [hsub]; ring
    exact (mul_eq_zero.mp (hq_mul.trans hZres)).resolve_left hsub
  have hs1 : Tendsto (slope P Z₀) (𝓝[≠] Z₀) (𝓝 (deriv P Z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp (diffAt_of_contDiffAt hP (by norm_num)).hasDerivAt
  have hs2 : Tendsto (slope (fun W ↦ deriv P W ^ 2) Z₀) (𝓝[≠] Z₀)
      (𝓝 (2 * deriv P Z₀ * deriv (deriv P) Z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_sq (diffAt_deriv_of_contDiffAt hP (by norm_num)).hasDerivAt)
  have hq_lim : Tendsto q (𝓝[≠] Z₀)
      (𝓝 (Z₀ * deriv P Z₀ * deriv (deriv P) Z₀ - Z₀ * (2 * deriv P Z₀ * deriv (deriv P) Z₀) +
        deriv P Z₀ * deriv P Z₀ - (2 * P Z₀ ^ 2 + a) * deriv P Z₀)) := by
    have hid : Tendsto (fun Z : ℝ ↦ Z) (𝓝[≠] Z₀) (𝓝 Z₀) :=
      continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := {Z₀}ᶜ))
    exact ((((hid.mul hs1).mul (hP2_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
      (hid.mul hs2)).add
      (hs1.mul (hP1_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).sub
      (((((hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pow 2).const_mul 2).add
        tendsto_const_nhds).mul hs1)
  have h2 := tendsto_nhds_unique hq_lim (tendsto_const_nhds.congr' hq_zero.symm)
  change _ = (0 : ℝ) at h2
  rw [hP₀] at h2
  have h3 : deriv P Z₀ * (-Z₀ * deriv (deriv P) Z₀ + deriv P Z₀ - a) = 0 := by
    linear_combination h2
  have h4 : -Z₀ * deriv (deriv P) Z₀ + deriv P Z₀ - a = 0 := by
    linear_combination deriv P Z₀ * h3 + (Z₀ * deriv (deriv P) Z₀ - deriv P Z₀ + a) * hP'sq
  exact ⟨hP'sq, by rw [eq_div_iff hZ₀]; linarith⟩
private theorem tendsto_sub_nhdsNE (Z₀ : ℝ) :
    Tendsto (fun Z : ℝ ↦ Z - Z₀) (𝓝[≠] Z₀) (𝓝 0) :=
  sub_self Z₀ ▸ ((continuous_sub_right Z₀).tendsto Z₀).mono_left
    (nhdsWithin_le_nhds (s := {Z₀}ᶜ))
private theorem reducedKdVField_cubic_alg (a ε Z₀ g₁ A B Q P_Z dP_Z Z : ℝ)
    (hZ : Z ≠ 0) (hQZ : Q ≠ 0) (hsub : Z - Z₀ ≠ 0) (hε : ε ^ 2 = 1)
    (ha : a = ε - 2 * Z₀ * g₁) (hP : P_Z = (Z - Z₀) * Q)
    (hdP : dP_Z = ε + 2 * g₁ * (Z - Z₀) + B * (Z - Z₀) ^ 2)
    (hQ : Q = ε + g₁ * (Z - Z₀) + A * (Z - Z₀) ^ 2) :
    -1 / (4 * P_Z ^ 2) * (dP_Z ^ 2 - 1) + 1 / (2 * Z * P_Z) * (dP_Z - 2 * P_Z ^ 2 - a) =
      (-2 * Z₀ * ε * B + (Z - Z₀) * (2 * Q * (B - 2 * Q ^ 2) +
        4 * g₁ * A * Z - 2 * ε * B - Z * (4 * g₁ * B + B ^ 2 * (Z - Z₀)))) / (4 * Z * Q ^ 2) := by
  have h1 :
      -1 / (4 * P_Z ^ 2) * (dP_Z ^ 2 - 1) + 1 / (2 * Z * P_Z) * (dP_Z - 2 * P_Z ^ 2 - a) =
        (-Z * (dP_Z ^ 2 - 1) + 2 * P_Z * (dP_Z - 2 * P_Z ^ 2 - a)) /
          ((Z - Z₀) ^ 2 * (4 * Z * Q ^ 2)) := by
    rw [hP]; field_simp [hZ, hQZ, hsub]; ring
  rw [h1]
  have h2 :
      -Z * (dP_Z ^ 2 - 1) + 2 * P_Z * (dP_Z - 2 * P_Z ^ 2 - a) =
        (Z - Z₀) ^ 2 * (-2 * Z₀ * ε * B + (Z - Z₀) * (2 * Q * (B - 2 * Q ^ 2) +
          4 * g₁ * A * Z - 2 * ε * B - Z * (4 * g₁ * B + B ^ 2 * (Z - Z₀)))) := by
    rw [hP, hdP, hQ, ha, ← hε]; ring
  rw [h2, mul_div_mul_left _ _ (pow_ne_zero 2 hsub)]
private theorem reducedKdVField_tendsto_of_cubic_approx (a ε Z₀ c₃ : ℝ) (P : ℝ → ℝ)
    (hZ₀ : Z₀ ≠ 0) (hε : ε ^ 2 = 1)
    (hr₃ : Tendsto (fun Z ↦
      (P Z - (ε * (Z - Z₀) + (ε - a) / (2 * Z₀) * (Z - Z₀) ^ 2 + c₃ * (Z - Z₀) ^ 3)) /
        (Z - Z₀) ^ 3) (𝓝[≠] Z₀) (𝓝 0))
    (hs₂ : Tendsto (fun Z ↦
      (deriv P Z - (ε + (ε - a) / Z₀ * (Z - Z₀) + 3 * c₃ * (Z - Z₀) ^ 2)) /
        (Z - Z₀) ^ 2) (𝓝[≠] Z₀) (𝓝 0)) :
    Tendsto (fun Z ↦ mchSimReducedKdVField a P Z) (𝓝[≠] Z₀) (𝓝 (-3 / 2 * ε * c₃)) := by
  set g₁ := (ε - a) / (2 * Z₀)
  set r₃ : ℝ → ℝ := fun Z ↦
    (P Z - (ε * (Z - Z₀) + g₁ * (Z - Z₀) ^ 2 + c₃ * (Z - Z₀) ^ 3)) / (Z - Z₀) ^ 3
  set s₂ : ℝ → ℝ := fun Z ↦
    (deriv P Z - (ε + (ε - a) / Z₀ * (Z - Z₀) + 3 * c₃ * (Z - Z₀) ^ 2)) / (Z - Z₀) ^ 2
  set A : ℝ → ℝ := fun Z ↦ c₃ + r₃ Z
  set B : ℝ → ℝ := fun Z ↦ 3 * c₃ + s₂ Z
  set Q : ℝ → ℝ := fun Z ↦ ε + g₁ * (Z - Z₀) + A Z * (Z - Z₀) ^ 2
  set numR : ℝ → ℝ := fun Z ↦ -2 * Z₀ * ε * B Z + (Z - Z₀) * (2 * Q Z * (B Z - 2 * Q Z ^ 2) +
    4 * g₁ * A Z * Z - 2 * ε * B Z - Z * (4 * g₁ * B Z + B Z ^ 2 * (Z - Z₀)))
  set denR : ℝ → ℝ := fun Z ↦ 4 * Z * Q Z ^ 2
  have hsub_lim := tendsto_sub_nhdsNE Z₀
  have hA_lim : Tendsto A (𝓝[≠] Z₀) (𝓝 c₃) := by simpa [A] using tendsto_const_nhds.add hr₃
  have hB_lim : Tendsto B (𝓝[≠] Z₀) (𝓝 (3 * c₃)) := by simpa [B] using tendsto_const_nhds.add hs₂
  have hQ_lim : Tendsto Q (𝓝[≠] Z₀) (𝓝 ε) := by
    simpa [Q] using (tendsto_const_nhds.add (hsub_lim.const_mul g₁)).add
      (hA_lim.mul (hsub_lim.pow 2))
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
  have h_eq : (fun Z ↦ mchSimReducedKdVField a P Z) =ᶠ[𝓝[≠] Z₀] fun Z ↦ numR Z / denR Z := by
    filter_upwards [self_mem_nhdsWithin, hQ_lim.eventually_ne hε_ne,
      (eventually_ne_nhds hZ₀).filter_mono nhdsWithin_le_nhds] with Z hZZ₀ hQZ hZ
    have hsub : Z - Z₀ ≠ 0 := sub_ne_zero.mpr hZZ₀
    have hP_eq : P Z = (Z - Z₀) * Q Z := by
      have hr : r₃ Z * (Z - Z₀) ^ 3 =
          P Z - (ε * (Z - Z₀) + g₁ * (Z - Z₀) ^ 2 + c₃ * (Z - Z₀) ^ 3) :=
        div_mul_cancel₀ _ (pow_ne_zero 3 hsub)
      dsimp [Q, A]; linear_combination -hr
    have hP'_eq : deriv P Z = ε + 2 * g₁ * (Z - Z₀) + B Z * (Z - Z₀) ^ 2 := by
      have hs : s₂ Z * (Z - Z₀) ^ 2 =
          deriv P Z - (ε + (ε - a) / Z₀ * (Z - Z₀) + 3 * c₃ * (Z - Z₀) ^ 2) :=
        div_mul_cancel₀ _ (pow_ne_zero 2 hsub)
      have hg₁ : 2 * g₁ = (ε - a) / Z₀ := by dsimp [g₁]; field_simp [hZ₀]
      dsimp [B]; linear_combination -hs - (Z - Z₀) * hg₁
    have ha : a = ε - 2 * Z₀ * g₁ := by dsimp [g₁]; field_simp [hZ₀]; ring
    rw [mchSimReducedKdVField]
    exact reducedKdVField_cubic_alg a ε Z₀ g₁ (A Z) (B Z) (Q Z) (P Z) (deriv P Z) Z
      hZ hQZ hsub hε ha hP_eq hP'_eq rfl
  have hid : Tendsto (fun Z : ℝ ↦ Z) (𝓝[≠] Z₀) (𝓝 Z₀) :=
    continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := {Z₀}ᶜ))
  have hnum_lim : Tendsto numR (𝓝[≠] Z₀) (𝓝 (-6 * Z₀ * ε * c₃)) := by
    have h := (hB_lim.const_mul (-2 * Z₀ * ε)).add
      (hsub_lim.mul (((((hQ_lim.const_mul 2).mul (hB_lim.sub ((hQ_lim.pow 2).const_mul 2))).add
        ((hA_lim.const_mul (4 * g₁)).mul hid)).sub (hB_lim.const_mul (2 * ε))).sub
        (hid.mul ((hB_lim.const_mul (4 * g₁)).add ((hB_lim.pow 2).mul hsub_lim)))))
    convert h using 2; ring
  have hden_lim : Tendsto denR (𝓝[≠] Z₀) (𝓝 (4 * Z₀)) := by
    have h := (hid.const_mul 4).mul (hQ_lim.pow 2)
    convert h using 2; rw [hε]; ring
  refine ((hnum_lim.div hden_lim (mul_ne_zero (by norm_num) hZ₀)).congr' h_eq.symm).trans_eq ?_
  rw [show -6 * Z₀ * ε * c₃ = (-3 / 2 * ε * c₃) * (4 * Z₀) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hZ₀)]
/-- For any $P(Z) = (Z - Z_0) g(Z)$ near $Z_0 \neq 0$ with $g$ $C^2$ at $Z_0$,
$g(Z_0) = \varepsilon$ ($\varepsilon^2 = 1$), $g'(Z_0) = (\varepsilon - a)/(2 Z_0)$, and
$g''(Z_0) = 2 c_3$, $\bar{V}(Z) \to -\tfrac{3}{2}\varepsilon c_3$ as $Z \to Z_0$ (Remark 2.5). -/
theorem mchSimReducedKdVField_tendsto_at_movableZero_of_factor (a ε Z₀ c₃ : ℝ)
    (P g : ℝ → ℝ) (hε : ε ^ 2 = 1) (hZ₀ : Z₀ ≠ 0)
    (hfac : ∀ᶠ Z in 𝓝 Z₀, P Z = (Z - Z₀) * g Z)
    (hg : ContDiffAt ℝ 2 g Z₀) (hg₀ : g Z₀ = ε)
    (hg₁ : deriv g Z₀ = (ε - a) / (2 * Z₀)) (hg₂ : deriv (deriv g) Z₀ = 2 * c₃) :
    Tendsto (fun Z ↦ mchSimReducedKdVField a P Z) (𝓝[≠] Z₀) (𝓝 (-3 / 2 * ε * c₃)) := by
  have hg_tay : Tendsto (fun Z ↦
      (g Z - (ε + (ε - a) / (2 * Z₀) * (Z - Z₀) + c₃ * (Z - Z₀) ^ 2)) / (Z - Z₀) ^ 2)
      (𝓝[≠] Z₀) (𝓝 0) := by
    refine (contDiffAt_taylor_tendsto_zero hg).congr' (Eventually.of_forall fun Z ↦ ?_)
    rw [TauCeti.taylorWithinEval_univ_two, hg₀, hg₁, hg₂]; ring_nf
  have hg1_cd : ContDiffAt ℝ 1 (deriv g) Z₀ :=
    hg.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hg'_tay : Tendsto (fun Z ↦
      (deriv g Z - ((ε - a) / (2 * Z₀) + 2 * c₃ * (Z - Z₀))) / (Z - Z₀))
      (𝓝[≠] Z₀) (𝓝 0) := by
    refine (contDiffAt_taylor_tendsto_zero hg1_cd).congr' (Eventually.of_forall fun Z ↦ ?_)
    rw [taylorWithinEval_univ_one, hg₁, hg₂, pow_one]
  have hg_ev : ∀ᶠ Z in 𝓝 Z₀, DifferentiableAt ℝ g Z := by
    filter_upwards [hg.eventually (by simp)] with Z hZ using diffAt_of_contDiffAt hZ (by norm_num)
  have hP'_ev : ∀ᶠ Z in 𝓝 Z₀, deriv P Z = g Z + (Z - Z₀) * deriv g Z := by
    filter_upwards [hfac.eventually_nhds, hg_ev.eventually_nhds] with Z hZf hZg
    rw [Filter.EventuallyEq.deriv_eq hZf]
    exact ((hasDerivAt_mul' ((hasDerivAt_id' Z).sub_const Z₀)
      hZg.self_of_nhds.hasDerivAt).congr_deriv (by ring)).deriv
  refine reducedKdVField_tendsto_of_cubic_approx a ε Z₀ c₃ P hZ₀ hε ?_ ?_
  · refine hg_tay.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hfac.filter_mono nhdsWithin_le_nhds] with Z hZZ₀ hZf
    rw [hZf]; field_simp [sub_ne_zero.mpr hZZ₀]
  · refine (zero_add (0 : ℝ) ▸ hg_tay.add hg'_tay).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hP'_ev.filter_mono nhdsWithin_le_nhds] with Z hZZ₀ hZP'
    rw [hZP']; field_simp [sub_ne_zero.mpr hZZ₀, hZ₀]; ring
/-- At any movable simple zero $Z_0 \neq 0$ of a $C^3$ solution $P$ of `mchSimPainleveIIIODE a P`,
the singular poles in $\bar{V}(Z)$ cancel and
$\bar{V}(Z) \to -\tfrac{3}{2} P'(Z_0) (P'''(Z_0)/6)$ as $Z \to Z_0$ (Remark 2.5). -/
theorem mchSimReducedKdVField_tendsto_at_movableZero_painleveIII (a : ℝ) (P : ℝ → ℝ) {Z₀ : ℝ}
    (hZ₀ : Z₀ ≠ 0) (hP : ContDiffAt ℝ 3 P Z₀) (hP₀ : P Z₀ = 0)
    (hP_ne : ∀ᶠ Z in 𝓝[≠] Z₀, P Z ≠ 0)
    (hODE : ∀ᶠ Z in 𝓝[≠] Z₀, mchSimPainleveIIIODE a P Z) :
    Tendsto (fun Z ↦ mchSimReducedKdVField a P Z) (𝓝[≠] Z₀)
      (𝓝 (-3 / 2 * deriv P Z₀ * (deriv (deriv (deriv P)) Z₀ / 6))) := by
  obtain ⟨hε, hP₂⟩ := mchSimPainleveIIIODE_movableZero_taylor a P hZ₀ hP hP₀ hP_ne hODE
  have hP1_cd : ContDiffAt ℝ 2 (deriv P) Z₀ :=
    hP.derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  refine reducedKdVField_tendsto_of_cubic_approx a (deriv P Z₀) Z₀
    (deriv (deriv (deriv P)) Z₀ / 6) P hZ₀ hε ?_ ?_
  · refine (contDiffAt_taylor_tendsto_zero hP).congr' (Eventually.of_forall fun Z ↦ ?_)
    rw [taylorWithinEval_univ_three, hP₀, hP₂]; ring_nf
  · refine (contDiffAt_taylor_tendsto_zero hP1_cd).congr' (Eventually.of_forall fun Z ↦ ?_)
    rw [TauCeti.taylorWithinEval_univ_two, hP₂]; field_simp [hZ₀]; ring
private theorem reducedKdVField_pole_alg (a Z₀ A B Q R P_Z dP_Z Z : ℝ)
    (hZ : Z ≠ 0) (hQZ : Q ≠ 0) (hsub : Z - Z₀ ≠ 0)
    (hP : P_Z = Q / (Z - Z₀) ^ 2) (hdP : dP_Z = R / (Z - Z₀) ^ 3)
    (hQ : Q = Z₀ + (Z - Z₀) ^ 2 * A) (hR : R = -2 * Z₀ + (Z - Z₀) ^ 3 * B) :
    -1 / (4 * P_Z ^ 2) * (dP_Z ^ 2 - 1) + 1 / (2 * Z * P_Z) * (dP_Z - 2 * P_Z ^ 2 - a) +
        2 / (Z - Z₀) ^ 2 =
      (4 * Z₀ ^ 2 * A + 12 * Z₀ * (Z - Z₀) * A +
        (Z - Z₀) * Z * (4 * Z₀ * B - (Z - Z₀) ^ 3 * (B ^ 2 - 1)) +
        (Z - Z₀) ^ 2 * (8 * Z * A ^ 2 + 2 * Q * (B - a) - 12 * Z₀ * A ^ 2 -
          4 * (Z - Z₀) ^ 2 * A ^ 3)) / (4 * Z * Q ^ 2) := by
  rw [hP, hdP]
  have h1 :
      -1 / (4 * (Q / (Z - Z₀) ^ 2) ^ 2) * ((R / (Z - Z₀) ^ 3) ^ 2 - 1) +
          1 / (2 * Z * (Q / (Z - Z₀) ^ 2)) * (R / (Z - Z₀) ^ 3 - 2 * (Q / (Z - Z₀) ^ 2) ^ 2 - a) +
          2 / (Z - Z₀) ^ 2 =
        (-Z * (R ^ 2 - (Z - Z₀) ^ 6) +
          2 * Q * ((Z - Z₀) * R - 2 * Q ^ 2 - a * (Z - Z₀) ^ 4) + 8 * Z * Q ^ 2) /
          ((Z - Z₀) ^ 2 * (4 * Z * Q ^ 2)) := by
    field_simp [hZ, hQZ, hsub]; ring
  rw [h1]
  have h2 :
      -Z * (R ^ 2 - (Z - Z₀) ^ 6) + 2 * Q * ((Z - Z₀) * R - 2 * Q ^ 2 - a * (Z - Z₀) ^ 4) +
          8 * Z * Q ^ 2 =
        (Z - Z₀) ^ 2 * (4 * Z₀ ^ 2 * A + 12 * Z₀ * (Z - Z₀) * A +
          (Z - Z₀) * Z * (4 * Z₀ * B - (Z - Z₀) ^ 3 * (B ^ 2 - 1)) +
          (Z - Z₀) ^ 2 * (8 * Z * A ^ 2 + 2 * Q * (B - a) - 12 * Z₀ * A ^ 2 -
            4 * (Z - Z₀) ^ 2 * A ^ 3)) := by
    rw [hQ, hR]; ring
  rw [h2, mul_div_mul_left _ _ (pow_ne_zero 2 hsub)]
/-- At a movable double pole $Z_0 \neq 0$ where $P(Z) = q(Z) / (Z - Z_0)^2$ on a punctured
neighborhood of $Z_0$ with $q$ $C^3$ at $Z_0$, $q(Z_0) = Z_0$, $q'(Z_0) = 0$, $q''(Z_0) = 2 c_0$,
and $q'''(Z_0) = -6 c_0 / Z_0$, the reduced KdV field satisfies
$\bar{V}(Z) + 2(Z - Z_0)^{-2} \to c_0 / Z_0$ as $Z \to Z_0$ (Remark 2.5). -/
theorem mchSimReducedKdVField_tendsto_at_movablePole_general (a Z₀ c₀ : ℝ)
    (P q : ℝ → ℝ) (hZ₀ : Z₀ ≠ 0)
    (hfac : ∀ᶠ Z in 𝓝[≠] Z₀, P Z = q Z / (Z - Z₀) ^ 2)
    (hq : ContDiffAt ℝ 3 q Z₀) (hq₀ : q Z₀ = Z₀)
    (hq₁ : deriv q Z₀ = 0) (hq₂ : deriv (deriv q) Z₀ = 2 * c₀)
    (hq₃ : deriv (deriv (deriv q)) Z₀ = -6 * c₀ / Z₀) :
    Tendsto (fun Z ↦ mchSimReducedKdVField a P Z + 2 / (Z - Z₀) ^ 2)
      (𝓝[≠] Z₀) (𝓝 (c₀ / Z₀)) := by
  have hq_tay : Tendsto (fun Z ↦
      (q Z - (Z₀ + c₀ * (Z - Z₀) ^ 2 - c₀ / Z₀ * (Z - Z₀) ^ 3)) / (Z - Z₀) ^ 3)
      (𝓝[≠] Z₀) (𝓝 0) := by
    refine (contDiffAt_taylor_tendsto_zero hq).congr' (Eventually.of_forall fun Z ↦ ?_)
    rw [taylorWithinEval_univ_three, hq₀, hq₁, hq₂, hq₃]; ring_nf
  have hq1_cd : ContDiffAt ℝ 2 (deriv q) Z₀ :=
    hq.derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hq'_tay : Tendsto (fun Z ↦
      (deriv q Z - (2 * c₀ * (Z - Z₀) - 3 * c₀ / Z₀ * (Z - Z₀) ^ 2)) / (Z - Z₀) ^ 2)
      (𝓝[≠] Z₀) (𝓝 0) := by
    refine (contDiffAt_taylor_tendsto_zero hq1_cd).congr' (Eventually.of_forall fun Z ↦ ?_)
    rw [TauCeti.taylorWithinEval_univ_two, hq₁, hq₂, hq₃]; ring_nf
  set r₃ : ℝ → ℝ := fun Z ↦
    (q Z - (Z₀ + c₀ * (Z - Z₀) ^ 2 - c₀ / Z₀ * (Z - Z₀) ^ 3)) / (Z - Z₀) ^ 3
  set s₂ : ℝ → ℝ := fun Z ↦
    (deriv q Z - (2 * c₀ * (Z - Z₀) - 3 * c₀ / Z₀ * (Z - Z₀) ^ 2)) / (Z - Z₀) ^ 2
  set A : ℝ → ℝ := fun Z ↦ c₀ - c₀ / Z₀ * (Z - Z₀) + (Z - Z₀) * r₃ Z
  set B : ℝ → ℝ := fun Z ↦ -c₀ / Z₀ + s₂ Z - 2 * r₃ Z
  set Q : ℝ → ℝ := fun Z ↦ Z₀ + (Z - Z₀) ^ 2 * A Z
  set R : ℝ → ℝ := fun Z ↦ -2 * Z₀ + (Z - Z₀) ^ 3 * B Z
  set numP : ℝ → ℝ := fun Z ↦ 4 * Z₀ ^ 2 * A Z + 12 * Z₀ * (Z - Z₀) * A Z +
    (Z - Z₀) * Z * (4 * Z₀ * B Z - (Z - Z₀) ^ 3 * (B Z ^ 2 - 1)) +
    (Z - Z₀) ^ 2 * (8 * Z * A Z ^ 2 + 2 * Q Z * (B Z - a) - 12 * Z₀ * A Z ^ 2 -
      4 * (Z - Z₀) ^ 2 * A Z ^ 3)
  set denP : ℝ → ℝ := fun Z ↦ 4 * Z * Q Z ^ 2
  have hsub_lim := tendsto_sub_nhdsNE Z₀
  have hA_lim : Tendsto A (𝓝[≠] Z₀) (𝓝 c₀) := by
    simpa [A] using (tendsto_const_nhds.sub (hsub_lim.const_mul (c₀ / Z₀))).add
      (hsub_lim.mul hq_tay)
  have hB_lim : Tendsto B (𝓝[≠] Z₀) (𝓝 (-c₀ / Z₀)) := by
    simpa [B] using (tendsto_const_nhds.add hq'_tay).sub (hq_tay.const_mul 2)
  have hQ_lim : Tendsto Q (𝓝[≠] Z₀) (𝓝 Z₀) := by
    simpa [Q] using tendsto_const_nhds.add ((hsub_lim.pow 2).mul hA_lim)
  have hq_ev : ∀ᶠ Z in 𝓝 Z₀, DifferentiableAt ℝ q Z := by
    filter_upwards [hq.eventually (by simp)] with Z hZ using diffAt_of_contDiffAt hZ (by norm_num)
  have hfac_ev : ∀ᶠ Z in 𝓝 Z₀, Z ≠ Z₀ → P Z = q Z / (Z - Z₀) ^ 2 :=
    eventually_nhdsWithin_iff.mp hfac
  have h_eq : (fun Z ↦ mchSimReducedKdVField a P Z + 2 / (Z - Z₀) ^ 2) =ᶠ[𝓝[≠] Z₀]
      fun Z ↦ numP Z / denP Z := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hfac_ev.eventually_nhds, hq_ev.eventually_nhds,
      eventually_nhdsWithin_iff.mp (hQ_lim.eventually_ne hZ₀),
      eventually_ne_nhds hZ₀] with Z hZfac hZq hZQ hZ hZZ₀
    have hsub : Z - Z₀ ≠ 0 := sub_ne_zero.mpr hZZ₀
    have hQZ : Q Z ≠ 0 := hZQ hZZ₀
    have hP_nhds : P =ᶠ[𝓝 Z] fun W ↦ q W / (W - Z₀) ^ 2 := by
      filter_upwards [eventually_ne_nhds hZZ₀, hZfac] with W hWW₀ hWf using hWf hWW₀
    have hr : r₃ Z * (Z - Z₀) ^ 3 = q Z - (Z₀ + c₀ * (Z - Z₀) ^ 2 - c₀ / Z₀ * (Z - Z₀) ^ 3) :=
      div_mul_cancel₀ _ (pow_ne_zero 3 hsub)
    have hs : s₂ Z * (Z - Z₀) ^ 2 =
        deriv q Z - (2 * c₀ * (Z - Z₀) - 3 * c₀ / Z₀ * (Z - Z₀) ^ 2) :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hsub)
    have hP_eq : P Z = Q Z / (Z - Z₀) ^ 2 := by
      rw [hZfac.self_of_nhds hZZ₀]; congr 1; dsimp [Q, A]; linear_combination -hr
    have hP'_eq : deriv P Z = R Z / (Z - Z₀) ^ 3 := by
      have hd := hasDerivAt_div' hZq.self_of_nhds.hasDerivAt
        (hasDerivAt_sq ((hasDerivAt_id' Z).sub_const Z₀)) (pow_ne_zero 2 hsub)
      rw [hP_nhds.deriv_eq, hd.deriv]
      have hnum : deriv q Z * (Z - Z₀) ^ 2 - q Z * (2 * (Z - Z₀) * 1) = R Z * (Z - Z₀) := by
        dsimp [R, B]; linear_combination -(Z - Z₀) ^ 2 * hs + 2 * (Z - Z₀) * hr
      rw [hnum, show ((Z - Z₀) ^ 2) ^ 2 = (Z - Z₀) ^ 3 * (Z - Z₀) by ring,
        mul_div_mul_right _ _ hsub]
    rw [mchSimReducedKdVField]
    exact reducedKdVField_pole_alg a Z₀ (A Z) (B Z) (Q Z) (R Z) (P Z) (deriv P Z) Z
      hZ hQZ hsub hP_eq hP'_eq rfl rfl
  have hid : Tendsto (fun Z : ℝ ↦ Z) (𝓝[≠] Z₀) (𝓝 Z₀) :=
    continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := {Z₀}ᶜ))
  have hnum_lim : Tendsto numP (𝓝[≠] Z₀) (𝓝 (4 * Z₀ ^ 2 * c₀)) := by
    have h := (((hA_lim.const_mul (4 * Z₀ ^ 2)).add
      ((hsub_lim.const_mul (12 * Z₀)).mul hA_lim)).add
      ((hsub_lim.mul hid).mul ((hB_lim.const_mul (4 * Z₀)).sub
        ((hsub_lim.pow 3).mul ((hB_lim.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))))))).add
      ((hsub_lim.pow 2).mul (((((hid.const_mul 8).mul (hA_lim.pow 2)).add
        ((hQ_lim.const_mul 2).mul (hB_lim.sub (tendsto_const_nhds (x := a))))).sub
        ((hA_lim.pow 2).const_mul (12 * Z₀))).sub
        (((hsub_lim.pow 2).const_mul 4).mul (hA_lim.pow 3))))
    convert h using 2; ring
  have hden_lim : Tendsto denP (𝓝[≠] Z₀) (𝓝 (4 * Z₀ ^ 3)) := by
    have h := (hid.const_mul 4).mul (hQ_lim.pow 2)
    convert h using 2; ring
  have hdiv := hnum_lim.div hden_lim (mul_ne_zero (by norm_num) (pow_ne_zero 3 hZ₀))
  refine (hdiv.congr' h_eq.symm).trans_eq ?_
  field_simp [hZ₀]
/-- Reduced KdV tau-function relation
$\bar{V}(Z) = 2\frac{\mathrm{d}^2}{\mathrm{d}Z^2}\log\sigma(Z)$. -/
@[expose] def IsMCHKdVTau (Vbar σ : ℝ → ℝ) (Z : ℝ) : Prop :=
  Vbar Z = 2 * deriv (deriv (fun Y ↦ Real.log (σ Y))) Z
/-- Pointwise characterization of `IsMCHKdVTau`. -/
@[simp, grind =] theorem isMCHKdVTau_iff (Vbar σ : ℝ → ℝ) (Z : ℝ) :
    IsMCHKdVTau Vbar σ Z ↔ Vbar Z = 2 * deriv (deriv (fun Y ↦ Real.log (σ Y))) Z := Iff.rfl
private theorem log_deriv2_exp_linear_mul (A B : ℝ) (σ : ℝ → ℝ) {Z : ℝ}
    (hσZ : σ Z ≠ 0) (hσ : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ σ Y) :
    deriv (deriv (fun Y ↦ Real.log (Real.exp (A * Y + B) * σ Y))) Z =
      deriv (deriv (fun Y ↦ Real.log (σ Y))) Z := by
  have hσ_ev := hσ.self_of_nhds.continuousAt.eventually_ne hσZ
  have hd1 : deriv (fun Y ↦ Real.log (Real.exp (A * Y + B) * σ Y)) =ᶠ[𝓝 Z]
      fun Y ↦ deriv (fun W ↦ Real.log (σ W)) Y + A := by
    filter_upwards [hσ_ev.eventually_nhds, hσ] with Y hYne hYdiff
    have hlog : (fun W ↦ Real.log (Real.exp (A * W + B) * σ W)) =ᶠ[𝓝 Y]
        fun W ↦ (A * W + B) + Real.log (σ W) := by
      filter_upwards [hYne] with W hW; rw [Real.log_mul (Real.exp_pos _).ne' hW, Real.log_exp]
    rw [hlog.deriv_eq]
    have hdA : HasDerivAt (fun W ↦ A * W + B) A Y := by
      convert ((hasDerivAt_id' Y).const_mul A).add_const B using 1; ring
    have hdσ := hYdiff.hasDerivAt.log hYne.self_of_nhds
    rw [(hasDerivAt_add' hdA (hdσ.congr_deriv hdσ.deriv.symm)).deriv]; ring
  rw [hd1.deriv_eq, deriv_add_const]
/-- Gauge invariance of `IsMCHKdVTau` under $\sigma(Y) \mapsto \exp(A Y + B)\sigma(Y)$. -/
theorem isMCHKdVTau_exp_linear_mul (Vbar σ : ℝ → ℝ) (A B : ℝ) {Z : ℝ}
    (hσZ : σ Z ≠ 0) (hσ : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ σ Y) :
    IsMCHKdVTau Vbar (fun Y ↦ Real.exp (A * Y + B) * σ Y) Z ↔ IsMCHKdVTau Vbar σ Z := by
  rw [isMCHKdVTau_iff, isMCHKdVTau_iff, log_deriv2_exp_linear_mul A B σ hσZ hσ]
/-- Movable simple zero / double pole Laurent cancellation for `IsMCHKdVTau`: if
$\sigma(Z) = (Z - Z_0) g(Z)$ near $Z_0$ with $g(Z_0) \neq 0$ and $g$ $C^2$ at $Z_0$, then
$\bar{V}(Z) + 2(Z - Z_0)^{-2}$ equals $2(\log g)''(Z)$ on a punctured neighborhood of $Z_0$ and
has a finite limit as $Z \to Z_0$ (Remark 2.5). -/
theorem isMCHKdVTau_movableSimpleZero_laurent (Vbar σ g : ℝ → ℝ) {Z₀ : ℝ}
    (hfac : ∀ᶠ Z in 𝓝 Z₀, σ Z = (Z - Z₀) * g Z) (hg₀ : g Z₀ ≠ 0) (hg : ContDiffAt ℝ 2 g Z₀)
    (hσ : ∀ᶠ Z in 𝓝[≠] Z₀, IsMCHKdVTau Vbar σ Z) :
    (∀ᶠ Z in 𝓝[≠] Z₀,
      Vbar Z + 2 / (Z - Z₀) ^ 2 = 2 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z) ∧
      Tendsto (fun Z ↦ Vbar Z + 2 / (Z - Z₀) ^ 2) (𝓝[≠] Z₀)
        (𝓝 (2 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z₀)) := by
  have hg1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ g Y := by
    filter_upwards [hg.eventually (by simp)] with Y hY using diffAt_of_contDiffAt hY one_le_two
  have hg_ne : ∀ᶠ Y in 𝓝 Z₀, g Y ≠ 0 := hg.continuousAt.eventually_ne hg₀
  have hd2_cont : ContinuousAt (deriv (deriv (fun Y ↦ Real.log (g Y)))) Z₀ :=
    (((hg.log hg₀).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).derivWithin
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
  have heq : ∀ᶠ Z in 𝓝[≠] Z₀,
      Vbar Z + 2 / (Z - Z₀) ^ 2 = 2 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp hσ, hfac.eventually_nhds, hg_ne.eventually_nhds,
      hg1.eventually_nhds, hg.eventually (by simp)] with Z hZσ hZfac hZne hZdiff hZg hZZ₀
    have hd1_ev : deriv (fun Y ↦ Real.log (σ Y)) =ᶠ[𝓝 Z]
        fun W ↦ (W - Z₀)⁻¹ + deriv (fun Y ↦ Real.log (g Y)) W := by
      filter_upwards [eventually_ne_nhds hZZ₀, hZfac.eventually_nhds, hZne.eventually_nhds,
        hZdiff] with W hWW₀ hWfac hWne hWdiff
      have hlog_ev : (fun Y ↦ Real.log (σ Y)) =ᶠ[𝓝 W]
          fun Y ↦ Real.log (Y - Z₀) + Real.log (g Y) := by
        filter_upwards [eventually_ne_nhds hWW₀, hWfac, hWne] with Y hYY₀ hYf hYg
        rw [hYf, Real.log_mul (sub_ne_zero.mpr hYY₀) hYg]
      rw [hlog_ev.deriv_eq]
      have hd_sub : HasDerivAt (fun Y ↦ Real.log (Y - Z₀)) (W - Z₀)⁻¹ W := by
        convert ((hasDerivAt_id' W).sub_const Z₀).log (sub_ne_zero.mpr hWW₀) using 1; ring
      have hd_g := hWdiff.hasDerivAt.log hWne.self_of_nhds
      exact (hasDerivAt_add' hd_sub (hd_g.congr_deriv hd_g.deriv.symm)).deriv
    have hd2_g := diffAt_deriv_of_contDiffAt (hZg.log hZne.self_of_nhds) le_rfl
    have hd_inv : HasDerivAt (fun W ↦ (W - Z₀)⁻¹) (-1 / (Z - Z₀) ^ 2) Z := by
      convert ((hasDerivAt_id' Z).sub_const Z₀).inv (sub_ne_zero.mpr hZZ₀) using 1
    have hV := hZσ hZZ₀
    rw [isMCHKdVTau_iff] at hV
    rw [hV, hd1_ev.deriv_eq, (hasDerivAt_add' hd_inv hd2_g.hasDerivAt).deriv]; ring
  exact ⟨heq, (((hd2_cont.const_mul (2 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds).congr'
    (heq.mono fun _ h ↦ h.symm)⟩

end Papers.arxiv_2205_14767
