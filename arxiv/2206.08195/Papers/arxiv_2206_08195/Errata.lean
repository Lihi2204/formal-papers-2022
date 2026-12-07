module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "On a High-Precision Method for Studying Attractors of
Dynamical Systems and Systems of Explosive Type", arXiv:2206.08195 (v3),
https://arxiv.org/abs/2206.08195, https://doi.org/10.3390/math10081207.
Original paper copyright (c) 2022 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2206_08195.Explosive

import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Section 4 Discrepancies in `arXiv:2206.08195v3`

Formal counterexamples on genuine `QuadraticODE` and `ContDiff ℝ ⊤` carriers satisfying every
standing and local assumption of the compiled Section 4 statements in `arXiv:2206.08195v3`:

1. **Theorem 1 and Comparison Problem (`\label{c1}`–`\label{c2}`, lines
   386–409, 428–433, 512)**: `errataModifeqODE` (`x₀' = x₀² + x₁²`, `x₁' = -x₁`) at
   `X₀ = vec2 (-1) (1 / 10)` satisfies `c₀ = 0`, positive-definite principal minor `Q̃₀ = 1`,
   `υ = 1 > 0`, `X₀ 0 ≠ 0`, and `X₀ 1 ≠ 0`, yet admits a unique global forward solution bounded in
   `[-1, 0) × (0, 1 / 10]` on `[0, ∞)` with no vertical asymptote
   Also symmetrically in `D⁻`: `errataModifeqODE.reflect` (`x₀' = -x₀² - x₁²`, `x₁' = -x₁`) at
   `X₀ = vec2 1 (-1 / 10)` satisfies `c₀ = 0`, negative-definite `Q̃₀ = -1`, `υ = -1 < 0`,
   `X₀ 0 ≠ 0`, and `X₀ 1 ≠ 0`, yet stays bounded in `(0, 1] × [-1 / 10, 0)` on `[0, ∞)`
   (`errataModifeqODE_neg_counterexample`).
   Likewise, `y' = λq (y - a_qq)²` with `y₀ < a_qq` exists globally in `[y₀, a_qq)`
   (`errataComparisonCauchy_counterexample`).
2. **Gotthans–Petržela Corollary (`\label{newsys}`, line 556)**: `gotthansPetrzelaODE 1 1 1` at
   `X₀ = vec3 1 (1 / 2) (-√((7 e² - 41) / 8))` satisfies `α = 1 > 0`, `X₀ 0 ≠ 0`, and `X₀ 2 ≠ 0`,
   yet preserves the invariants `x₁ - x₀² / 2 = 0` and
   `exp (-2 x₀) (x₂² + x₀⁴ / 4 + x₀³ / 2 + 7 x₀² / 4 + 7 x₀ / 4 + 7 / 8) = 7 / 8`, trapping the
   unique global forward solution in `closedBall 0 √(2 + (7 / 8) e²)` on `[0, ∞)` with no
   vertical asymptote (`gotthansPetrzelaODE_neg_init_counterexample`).
3. **General-system Remark (line 560)**: the `C^∞` system
   `x₀' = 1 + x₀² + x₁²`, `x₁' = (64000 / 3) x₁⁴` at `X₀ = vec2 1 (1 / 10)` satisfies
   `\label{modifeq}` in coordinate `0` (`c₀ = 1 > 0`, `Q̃₀ = 1`, `υ = 1 > 0`, nonzero initial
   coordinates), yet blows up in coordinate `1` at `Tmax = 1 / 64` while `x₀(t) ∈ [1, 2)`
   throughout `[0, 1 / 64)` (`errataRemarkField_counterexample`).

## Main declarations

- `Papers.arxiv_2206_08195.vec2`: 2D Euclidean coordinate constructor.
- `Papers.arxiv_2206_08195.errataModifeqODE`,
  `Papers.arxiv_2206_08195.errataModifeq_satisfies_hypotheses`,
  `Papers.arxiv_2206_08195.errataModifeqODE_counterexample`,
  `Papers.arxiv_2206_08195.errataModifeq_neg_satisfies_hypotheses`,
  `Papers.arxiv_2206_08195.errataModifeqODE_neg_counterexample`,
  `Papers.arxiv_2206_08195.errataComparisonCauchy_counterexample`: counterexamples for
  `\label{modifeq}` (`D⁺` and `D⁻`) and `\label{c1}`–`\label{c2}`.
- `Papers.arxiv_2206_08195.gotthansPetrzelaODE_neg_init_hypotheses`,
  `Papers.arxiv_2206_08195.gotthansPetrzelaODE_neg_init_counterexample`: counterexample for
  `\label{newsys}`.
- `Papers.arxiv_2206_08195.errataRemarkField`,
  `Papers.arxiv_2206_08195.errataRemarkField_contDiff`,
  `Papers.arxiv_2206_08195.errataRemarkField_satisfies_coord0`,
  `Papers.arxiv_2206_08195.errataRemarkField_counterexample`: counterexample for the line-560
  Remark.

## Source correspondence

- Section 4 (`\label{modifeq}`, `\label{c1}`–`\label{c2}`, lines 386–409, 428–433, 512):
  `errataModifeqODE`, `errataModifeqODE_counterexample`, `errataModifeqODE_neg_counterexample`,
  `errataComparisonCauchy_counterexample`.
- Section 4 (`\label{newsys}`, line 556): `gotthansPetrzelaODE_neg_init_counterexample`.
- Section 4 (Remark, line 560): `errataRemarkField`, `errataRemarkField_counterexample`.

## Formalization Notes

Each item is documented collegially in `Papers/arxiv_2206_08195/README.md` under
`## Formalization Notes` and proved formally below.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Real Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2206_08195

/-! ### 1. Shared Planar Helpers -/

section Helpers

/-- Helper constructing a vector in `EuclideanSpace ℝ (Fin 2)` from two coordinates. -/
def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]

/-- Defining formula for `vec2`. -/
theorem vec2_def : vec2 = fun x₁ x₂ : ℝ ↦ WithLp.toLp 2 ![x₁, x₂] := rfl

/-- Coordinate `0` of `vec2`. -/
@[simp]
theorem vec2_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := rfl

/-- Coordinate `1` of `vec2`. -/
@[simp]
theorem vec2_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := rfl

/-- Squared Euclidean norm of `vec2 x₁ x₂`. -/
@[simp]
theorem norm_sq_vec2 (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]

private lemma intervalConst_of_hasDerivAt_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  have hint : f t - f 0 = ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv
      intervalIntegrable_const).symm
  simp only [intervalIntegral.integral_zero] at hint
  linarith

private lemma not_hasVerticalAsymptoteAt_of_bounded {f : ℝ → ℝ} {T A B : ℝ}
    (hbound : ∀ t ∈ Ico 0 T, A ≤ f t ∧ f t ≤ B) :
    ¬ HasVerticalAsymptoteAt f T := by
  intro hva
  rcases (hasVerticalAsymptoteAt_iff _ _).mp hva with ⟨hT_pos, -, htop | hbot⟩
  · obtain ⟨t, ht_Ioo, ht_gt⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (htop.eventually (eventually_gt_atTop B))).exists
    linarith [(hbound t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).2]
  · obtain ⟨t, ht_Ioo, ht_lt⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hbot.eventually (eventually_lt_atBot A))).exists
    linarith [(hbound t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).1]

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun z hz ↦ ?_⟩
  have hz0 : z 0 ≠ 0 := by
    intro h0
    apply hz
    ext i
    fin_cases i
    exact h0
  simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
  exact mul_self_pos.mpr hz0

private lemma hasDerivWithinAt_Ico_of_sol {n : ℕ} {S : QuadraticODE n}
    {δ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hδ : IsQuadraticODESolOn S δ (Ico 0 T)) :
    ∀ s ∈ Ico 0 T, HasDerivWithinAt δ (S.eval (δ s)) (Ici 0) s := fun s hs ↦
  ((isQuadraticODESolOn_iff _ _ _).mp hδ s hs).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hs.2)) fun _ hr ↦ ⟨hr.1, hr.2⟩)

end Helpers

/-! ### 2. Counterexample 1: Theorem 1 and `\label{c1}`–`\label{c2}` -/

section Erratum1Modifeq

/-- Planar quadratic ODE `x₀' = x₀² + x₁²`, `x₁' = -x₁` with `c₀ = 0`, `a₀₀ = 0`, and `x₀(0) < 0`
witnessing global boundedness without an initial-value sign constraint. -/
def errataModifeqODE : QuadraticODE 2 where
  b0 := 0
  b1 := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 1, 1 => -1
    | _, _ => 0
  q p :=
    match p with
    | 0 => 1
    | 1 => 0

/-- Constant forcing term of `errataModifeqODE` is zero. -/
@[simp]
theorem errataModifeqODE_b0 : errataModifeqODE.b0 = 0 := rfl

/-- Coordinate `0` of `errataModifeqODE.eval x`: `(x 0)² + (x 1)²`. -/
@[simp]
theorem errataModifeqODE_eval_zero (x : EuclideanSpace ℝ (Fin 2)) :
    errataModifeqODE.eval x 0 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [QuadraticODE.eval_coord_sum]
  simp [errataModifeqODE, Fin.sum_univ_two, sq]

/-- Coordinate `1` of `errataModifeqODE.eval x`: `-(x 1)`. -/
@[simp]
theorem errataModifeqODE_eval_one (x : EuclideanSpace ℝ (Fin 2)) :
    errataModifeqODE.eval x 1 = -(x 1) := by
  rw [QuadraticODE.eval_coord_sum]
  simp [errataModifeqODE, Fin.sum_univ_two]

/-- `errataModifeqODE` with `q = 0`, `k = 1`, `c₀ = 0`, `Q̃₀ = 1` (row/col `1` deleted from `Q₀`),
`A₀ = 0`, `υ = 1`, and `X₀ = vec2 (-1) (1 / 10)` satisfies `Q̃₀.PosDef`, the quadratic
decomposition with `c₀ = 0`, and `X₀ 0 ≠ 0`, `X₀ 1 ≠ 0`. -/
theorem errataModifeq_satisfies_hypotheses :
    let Qtilde : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X₀ := vec2 (-1) (1 / 10)
    (1 : Fin 2) ≠ 0 ∧
      Qtilde = Matrix.submatrix (errataModifeqODE.q 0) (Fin.succAbove 1) (Fin.succAbove 1) ∧
      Qtilde.PosDef ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        errataModifeqODE.eval x 0 =
          0 + ⟪Qtilde.toEuclideanLin (dropCoord 1 x - 0), dropCoord 1 x - 0⟫_ℝ +
            1 * (x 1) ^ 2) ∧
      X₀ 0 ≠ 0 ∧ X₀ 1 ≠ 0 := by
  refine ⟨by decide, ?_, posDef_one_fin1, fun x ↦ ?_, by simp, by simp⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [errataModifeqODE]
  · rw [errataModifeqODE_eval_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_one,
      ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one,
      RCLike.inner_apply', conj_trivial, dropCoord_apply, Matrix.one_apply_eq, one_mul,
      show (1 : Fin 2).succAbove 0 = 0 by decide]
    ring

private lemma errataModifeqODE_bounds_on_Ico {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < T) (hγ0 : γ 0 = vec2 (-1) (1 / 10))
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (errataModifeqODE.eval (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T,
      γ t 1 = (1 / 10) * Real.exp (-t) ∧ -1 ≤ γ t 0 ∧ γ t 0 ≤ -(1 / 2) * Real.exp (-t) := by
  have hcont_γ : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    (hγ t ht).continuousWithinAt.mono Ico_subset_Ici_self
  have hderiv_Ioo : ∀ s ∈ Ioo 0 T, HasDerivAt γ (errataModifeqODE.eval (γ s)) s := fun s hs ↦
    (hγ s (Ioo_subset_Ico_self hs)).hasDerivAt (Ici_mem_nhds hs.1)
  have hx1_eq : ∀ t ∈ Ico 0 T, γ t 1 = (1 / 10) * Real.exp (-t) := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ Real.exp s * γ s 1
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hf_cont : ContinuousOn f (Icc 0 t) :=
      Real.continuous_exp.continuousOn.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn (hcont_γ.mono hsub))
    have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := fun s hs ↦ by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hd1 := hasDerivAt_coord (hderiv_Ioo s hsT) 1
      rw [errataModifeqODE_eval_one] at hd1
      exact ((Real.hasDerivAt_exp s).mul hd1).congr_deriv (by ring)
    have hconst := intervalConst_of_hasDerivAt_zero ht.1 hf_cont hf_deriv
    have hf0 : f 0 = 1 / 10 := by
      dsimp only [f]
      rw [Real.exp_zero, one_mul, hγ0, vec2_one]
    have hft : Real.exp t * γ t 1 = 1 / 10 := hconst.trans hf0
    calc
      γ t 1 = Real.exp (-t) * (Real.exp t * γ t 1) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = (1 / 10) * Real.exp (-t) := by rw [hft, mul_comm]
  have hmono0 : MonotoneOn (fun s ↦ γ s 0) (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn hcont_γ)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        exact (hasDerivAt_coord (hderiv_Ioo s hs) 0).hasDerivWithinAt)
      (fun s _ ↦ by
        rw [errataModifeqODE_eval_zero]
        positivity)
  have hlo0 : ∀ t ∈ Ico 0 T, -1 ≤ γ t 0 := fun t ht ↦ by
    have h0 : γ 0 0 = -1 := by rw [hγ0, vec2_zero]
    rw [← h0]
    exact hmono0 ⟨le_rfl, hT⟩ ht ht.1
  have hhi0 : ∀ t ∈ Ico 0 T, γ t 0 ≤ -(1 / 2) * Real.exp (-t) := fun t ht ↦ by
    let y : ℝ → ℝ := fun s ↦ γ s 0 + (1 / 2) * Real.exp (-s)
    by_contra hnot
    push Not at hnot
    have hyt_pos : 0 ≤ y t := by dsimp only [y]; linarith
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn (hcont_γ.mono hsub)).add
        (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
    let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ y s}
    have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hyt_pos⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let sStar : ℝ := sInf S
    have hs_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hy0 : y 0 = -(1 / 2) := by
      dsimp only [y]
      rw [hγ0, vec2_zero, neg_zero, Real.exp_zero]
      ring
    have hs_pos : 0 < sStar := lt_of_le_of_ne hs_mem.1.1 fun hEq ↦ by
      have : y sStar = -(1 / 2) := hEq ▸ hy0
      linarith [hs_mem.2]
    have hs_lt_T : sStar < T := hs_mem.1.2.trans_lt ht.2
    have hbefore : ∀ u ∈ Ico 0 sStar, y u < 0 := fun u hu ↦ by
      by_contra hge
      push Not at hge
      exact (not_le_of_gt hu.2) (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs_mem.1.2⟩, hge⟩)
    have hys_le : y sStar ≤ 0 := by
      have htend : Tendsto y (𝓝[<] sStar) (𝓝 (y sStar)) :=
        (hy_cont sStar hs_mem.1).mono_left (nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT hs_pos) fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hs_mem.1.2⟩))
      exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
        fun u hu ↦ (hbefore u ⟨hu.1.le, hu.2⟩).le)
    have hys_eq : y sStar = 0 := le_antisymm hys_le hs_mem.2
    let y' : ℝ := (γ sStar 0) ^ 2 + (γ sStar 1) ^ 2 - (1 / 2) * Real.exp (-sStar)
    have hyd : HasDerivAt y y' sStar := by
      have hd0 := hasDerivAt_coord (hderiv_Ioo sStar ⟨hs_pos, hs_lt_T⟩) 0
      rw [errataModifeqODE_eval_zero] at hd0
      have hd_exp : HasDerivAt (fun s : ℝ ↦ (1 / 2) * Real.exp (-s))
          (-(1 / 2) * Real.exp (-sStar)) sStar :=
        (((hasDerivAt_neg sStar).exp).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact (hd0.add hd_exp).congr_deriv (by dsimp only [y']; ring)
    have hyd_nn : 0 ≤ y' := by
      have hslope : Tendsto (slope y sStar) (𝓝[<] sStar) (𝓝 y') :=
        (hasDerivAt_iff_tendsto_slope.mp hyd).mono_left
          (nhdsWithin_mono sStar fun _ (hr : _ < sStar) ↦ ne_of_lt hr)
      refine ge_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsLT hs_pos) fun u hu ↦ ?_)
      change 0 ≤ slope y sStar u
      rw [slope_def_field]
      have hyu : y u < 0 := hbefore u ⟨hu.1.le, hu.2⟩
      exact div_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hu.2.le)
    have hx0s : γ sStar 0 = -(1 / 2) * Real.exp (-sStar) := by dsimp only [y] at hys_eq; linarith
    have hx1s : γ sStar 1 = (1 / 10) * Real.exp (-sStar) :=
      hx1_eq sStar ⟨hs_pos.le, hs_lt_T⟩
    have hexp_pos : 0 < Real.exp (-sStar) := Real.exp_pos _
    have hexp_le : Real.exp (-sStar) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hyd_neg : y' < 0 := by
      have hsq : y' = Real.exp (-sStar) * ((26 / 100) * Real.exp (-sStar) - 1 / 2) := by
        dsimp only [y']
        rw [hx0s, hx1s]
        ring
      rw [hsq]
      exact mul_neg_of_pos_of_neg hexp_pos (by linarith)
    linarith
  exact fun t ht ↦ ⟨hx1_eq t ht, hlo0 t ht, hhi0 t ht⟩

/-- Counterexample when `c₀ = 0` and `x₀(0) < a₀₀`: `errataModifeqODE` starting at
`X₀ = vec2 (-1) (1 / 10)` admits a global forward solution `γ` on `[0, ∞)` staying bounded in
`[-1, 0) × (0, 1 / 10]` (so `¬ HasFiniteBlowUpTime (fun t ↦ γ t 0)`), and no local forward
solution from `X₀` has a vertical asymptote in coordinate `0`. -/
theorem errataModifeqODE_counterexample :
    let X₀ := vec2 (-1) (1 / 10)
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = X₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt γ (errataModifeqODE.eval (γ t)) t ∧
        γ t 1 = (1 / 10) * Real.exp (-t) ∧
        -1 ≤ γ t 0 ∧ γ t 0 ≤ -(1 / 2) * Real.exp (-t) ∧ γ t 0 < 0) ∧
      ¬ HasFiniteBlowUpTime (fun t ↦ γ t 0)) ∧
      ¬ ∃ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T ∧ δ 0 = X₀ ∧
        IsQuadraticODESolOn errataModifeqODE δ (Ico 0 T) ∧
        HasVerticalAsymptoteAt (fun t ↦ δ t 0) T := by
  let X₀ := vec2 (-1) (1 / 10)
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = X₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        HasDerivWithinAt γ (errataModifeqODE.eval (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro T γ hT hγ0 hγ t ht
    obtain ⟨hx1, hlo0, hhi0⟩ :=
      errataModifeqODE_bounds_on_Ico hT hγ0 (fun s hs ↦ (hγ s hs).2) t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hx0_neg : γ t 0 < 0 := by linarith
    have hx1_pos : 0 < γ t 1 := by rw [hx1]; positivity
    have hx1_le : γ t 1 ≤ 1 / 10 := by rw [hx1]; linarith
    have hnorm_sq : ‖γ t‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [mem_closedBall_zero_iff]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hnorm_sq
  obtain ⟨γ, hγ0, hγ, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ errataModifeqODE.contDiffOn_eval_univ (mem_univ X₀)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) (subset_univ _) htrap
  have hγ_bounds : ∀ t ∈ Ici (0 : ℝ),
      γ t 1 = (1 / 10) * Real.exp (-t) ∧
      -1 ≤ γ t 0 ∧ γ t 0 ≤ -(1 / 2) * Real.exp (-t) ∧ γ t 0 < 0 := fun t ht ↦ by
    obtain ⟨hx1, hlo0, hhi0⟩ := errataModifeqODE_bounds_on_Ico (T := t + 1)
      (by linarith [mem_Ici.mp ht]) hγ0
      (fun s hs ↦ (hγ s hs.1).2.2.hasDerivWithinAt) t ⟨ht, by linarith⟩
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    exact ⟨hx1, hlo0, hhi0, by linarith⟩
  have hno_blow : ¬ HasFiniteBlowUpTime (fun t ↦ γ t 0) := by
    rintro ⟨Tmax, hTmax⟩
    exact not_hasVerticalAsymptoteAt_of_bounded
      (fun t ht ↦ ⟨(hγ_bounds t ht.1).2.1, (hγ_bounds t ht.1).2.2.2.le⟩) hTmax
  refine ⟨⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).2.2, hγ_bounds t ht⟩, hno_blow⟩, ?_⟩
  rintro ⟨T, δ, hT_pos, hδ0, hδ_sol, hva⟩
  have hδ_b := errataModifeqODE_bounds_on_Ico hT_pos hδ0 (hasDerivWithinAt_Ico_of_sol hδ_sol)
  exact not_hasVerticalAsymptoteAt_of_bounded (fun t ht ↦ by
    obtain ⟨-, hlo, hhi⟩ := hδ_b t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    exact ⟨hlo, by linarith⟩) hva

/-- Reflected system `errataModifeqODE.reflect` with `q = 0`, `k = 1`, `c₀ = 0`, `Q̃₀ = -1`
(row/col `1` deleted from `Q₀`), `A₀ = 0`, `υ = -1`, and `X₀ = vec2 1 (-1 / 10)` satisfies
`(-Q̃₀).PosDef`, the quadratic decomposition with `c₀ = 0`, and `X₀ 0 ≠ 0`, `X₀ 1 ≠ 0`. -/
theorem errataModifeq_neg_satisfies_hypotheses :
    let Qtilde : Matrix (Fin 1) (Fin 1) ℝ := -1
    let X₀ := vec2 1 (-1 / 10)
    (1 : Fin 2) ≠ 0 ∧
      Qtilde =
        Matrix.submatrix (errataModifeqODE.reflect.q 0) (Fin.succAbove 1) (Fin.succAbove 1) ∧
      (-Qtilde).PosDef ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        errataModifeqODE.reflect.eval x 0 =
          0 + ⟪Qtilde.toEuclideanLin (dropCoord 1 x - 0), dropCoord 1 x - 0⟫_ℝ +
            (-1) * (x 1) ^ 2) ∧
      X₀ 0 ≠ 0 ∧ X₀ 1 ≠ 0 := by
  refine ⟨by decide, ?_, ?_, fun x ↦ ?_, by simp, by simp⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [errataModifeqODE]
  · simpa only [neg_neg] using posDef_one_fin1
  · have hrefl : errataModifeqODE.reflect.eval x = -(errataModifeqODE.eval (-x)) := by
      simpa [neg_neg] using errataModifeqODE.eval_reflect_neg (-x)
    rw [hrefl, PiLp.neg_apply, errataModifeqODE_eval_zero]
    have hinner :
        ⟪((-1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (dropCoord 1 x - 0),
          dropCoord 1 x - 0⟫_ℝ = -(x 0) ^ 2 := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_one,
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_one, RCLike.inner_apply', conj_trivial, dropCoord_apply,
        Matrix.neg_apply, Matrix.one_apply_eq, show (1 : Fin 2).succAbove 0 = 0 by decide]
      ring
    rw [hinner]
    simp only [PiLp.neg_apply, neg_sq]
    ring

/-- Counterexample in `D⁻` when `c₀ = 0` and `a₀₀ < x₀(0)`: `errataModifeqODE.reflect` starting
at `X₀ = vec2 1 (-1 / 10)` admits a global forward solution `γ` on `[0, ∞)` staying bounded in
`(0, 1] × [-1 / 10, 0)` (so `¬ HasFiniteBlowUpTime (fun t ↦ γ t 0)`), and no local forward
solution from `X₀` has a vertical asymptote in coordinate `0`. -/
theorem errataModifeqODE_neg_counterexample :
    let X₀ := vec2 1 (-1 / 10)
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = X₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt γ (errataModifeqODE.reflect.eval (γ t)) t ∧
        γ t 1 = -(1 / 10) * Real.exp (-t) ∧
        (1 / 2) * Real.exp (-t) ≤ γ t 0 ∧ γ t 0 ≤ 1 ∧ 0 < γ t 0) ∧
      ¬ HasFiniteBlowUpTime (fun t ↦ γ t 0)) ∧
      ¬ ∃ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T ∧ δ 0 = X₀ ∧
        IsQuadraticODESolOn errataModifeqODE.reflect δ (Ico 0 T) ∧
        HasVerticalAsymptoteAt (fun t ↦ δ t 0) T := by
  obtain ⟨⟨γp, hγp0, hγp, hno_blow_p⟩, hno_loc_p⟩ := errataModifeqODE_counterexample
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(γp t)
  have hX0_neg : -(vec2 (-1 : ℝ) (1 / 10)) = vec2 1 (-1 / 10) := by
    ext i
    fin_cases i <;> simp
    norm_num
  have hγ0 : γ 0 = vec2 1 (-1 / 10) := by
    dsimp only [γ]
    rw [hγp0, hX0_neg]
  have hγ_props : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt γ (errataModifeqODE.reflect.eval (γ t)) t ∧
      γ t 1 = -(1 / 10) * Real.exp (-t) ∧
      (1 / 2) * Real.exp (-t) ≤ γ t 0 ∧ γ t 0 ≤ 1 ∧ 0 < γ t 0 := by
    intro t ht
    obtain ⟨hd, hx1, hlo, hhi, hneg⟩ := hγp t ht
    have hd_neg : HasDerivAt γ (errataModifeqODE.reflect.eval (γ t)) t := by
      have h := hd.neg
      refine h.congr_deriv ?_
      have hrefl : errataModifeqODE.reflect.eval (γ t) = -(errataModifeqODE.eval (γp t)) := by
        simp [γ]
      rw [hrefl]
    refine ⟨hd_neg, ?_, ?_, ?_, ?_⟩
    · simp only [γ, PiLp.neg_apply, hx1]; ring
    · simp only [γ, PiLp.neg_apply]; linarith
    · simp only [γ, PiLp.neg_apply]; linarith
    · simp only [γ, PiLp.neg_apply]; linarith
  have hno_blow : ¬ HasFiniteBlowUpTime (fun t ↦ γ t 0) := by
    rintro ⟨T, hT⟩
    apply hno_blow_p
    refine ⟨T, ?_⟩
    rcases (hasVerticalAsymptoteAt_iff _ _).mp hT with ⟨hT_pos, hcont, htop | hbot⟩
    · exact (hasVerticalAsymptoteAt_iff _ _).mpr ⟨hT_pos, hcont.neg.congr fun t _ ↦ by
        simp [γ], Or.inr ((tendsto_neg_atTop_atBot.comp htop).congr fun t ↦ by simp [γ])⟩
    · exact (hasVerticalAsymptoteAt_iff _ _).mpr ⟨hT_pos, hcont.neg.congr fun t _ ↦ by
        simp [γ], Or.inl ((tendsto_neg_atBot_atTop.comp hbot).congr fun t ↦ by simp [γ])⟩
  refine ⟨⟨γ, hγ0, hγ_props, hno_blow⟩, ?_⟩
  rintro ⟨T, δ, hT_pos, hδ0, hδ_sol, hva⟩
  apply hno_loc_p
  refine ⟨T, fun t ↦ -(δ t), hT_pos, ?_, ?_, ?_⟩
  · dsimp only
    rw [hδ0, ← hX0_neg, neg_neg]
  · rw [isQuadraticODESolOn_iff]
    intro t ht
    have hd := ((isQuadraticODESolOn_iff _ _ _).mp hδ_sol t ht).neg
    refine hd.congr_deriv ?_
    have hrefl : errataModifeqODE.eval (-(δ t)) = -(errataModifeqODE.reflect.eval (δ t)) := by
      have h := errataModifeqODE.eval_reflect_neg (-(δ t))
      simpa [neg_neg] using neg_eq_iff_eq_neg.mp h.symm
    rw [hrefl]
  · rcases (hasVerticalAsymptoteAt_iff _ _).mp hva with ⟨hT', hcont, htop | hbot⟩
    · exact (hasVerticalAsymptoteAt_iff _ _).mpr ⟨hT', hcont.neg.congr fun t _ ↦ by simp,
        Or.inr ((tendsto_neg_atTop_atBot.comp htop).congr fun t ↦ by simp)⟩
    · exact (hasVerticalAsymptoteAt_iff _ _).mpr ⟨hT', hcont.neg.congr fun t _ ↦ by simp,
        Or.inl ((tendsto_neg_atBot_atTop.comp hbot).congr fun t ↦ by simp)⟩

/-- Comparison-ODE counterexample when `0 < lamq` and `y₀ < a_qq`: the scalar Cauchy problem
`y' = lamq * (y - a_qq)²` with `y(0) = y₀` has the global forward solution
`y(t) = a_qq - (a_qq - y₀) / (1 + lamq * (a_qq - y₀) * t)` bounded in `[y₀, a_qq)` for all
`t ≥ 0` and has no vertical asymptote (`¬ HasFiniteBlowUpTime y`). -/
theorem errataComparisonCauchy_counterexample {lamq a_qq y₀ : ℝ} (hlam : 0 < lamq)
    (hy₀ : y₀ < a_qq) :
    let y : ℝ → ℝ := fun t ↦ a_qq - (a_qq - y₀) / (1 + lamq * (a_qq - y₀) * t)
    y 0 = y₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt y (lamq * (y t - a_qq) ^ 2) t ∧ y₀ ≤ y t ∧ y t < a_qq) ∧
      ¬ HasFiniteBlowUpTime y := by
  intro y
  have hd_pos : 0 < a_qq - y₀ := sub_pos.mpr hy₀
  have hsol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt y (lamq * (y t - a_qq) ^ 2) t ∧ y₀ ≤ y t ∧ y t < a_qq := by
    intro t ht
    have hden : 1 ≤ 1 + lamq * (a_qq - y₀) * t := by
      have hprod : 0 ≤ lamq * (a_qq - y₀) * t :=
        mul_nonneg (mul_nonneg hlam.le hd_pos.le) (mem_Ici.mp ht)
      linarith
    have hden_pos : 0 < 1 + lamq * (a_qq - y₀) * t := by linarith
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + lamq * (a_qq - y₀) * s) (lamq * (a_qq - y₀)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ lamq * (a_qq - y₀) * s) (lamq * (a_qq - y₀)) t := by
        simpa using (hasDerivAt_id' t).const_mul (lamq * (a_qq - y₀))
      exact h1.const_add 1
    have hdiv := (hasDerivAt_const t (a_qq - y₀)).div hlin hden_pos.ne'
    have hderiv := (hasDerivAt_const t a_qq).sub hdiv
    have hval : 0 - (0 * (1 + lamq * (a_qq - y₀) * t) - (a_qq - y₀) * (lamq * (a_qq - y₀))) /
          (1 + lamq * (a_qq - y₀) * t) ^ 2 =
        lamq * (a_qq - (a_qq - y₀) / (1 + lamq * (a_qq - y₀) * t) - a_qq) ^ 2 := by
      field_simp [hden_pos.ne']
      ring
    rw [hval] at hderiv
    refine ⟨hderiv, ?_, ?_⟩
    · dsimp only [y]
      have hdiv_le : (a_qq - y₀) / (1 + lamq * (a_qq - y₀) * t) ≤ a_qq - y₀ := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      linarith
    · dsimp only [y]
      have hdiv_pos : 0 < (a_qq - y₀) / (1 + lamq * (a_qq - y₀) * t) := div_pos hd_pos hden_pos
      linarith
  refine ⟨by simp [y], hsol, fun ⟨Tmax, hva⟩ ↦ ?_⟩
  exact not_hasVerticalAsymptoteAt_of_bounded
    (fun t ht ↦ ⟨(hsol t ht.1).2.1, (hsol t ht.1).2.2.le⟩) hva

end Erratum1Modifeq

/-! ### 3. Counterexample 2: Gotthans–Petržela Corollary (`\label{newsys}`, line 556) -/

section Erratum2GotthansPetrzela

private def gpInitVal : ℝ := -Real.sqrt ((7 * Real.exp 2 - 41) / 8)

private def gpInitVec : EuclideanSpace ℝ (Fin 3) := vec3 1 (1 / 2) gpInitVal

private def gpPoly (u : ℝ) : ℝ :=
  u ^ 4 / 4 + u ^ 3 / 2 + 7 * u ^ 2 / 4 + 7 * u / 4 + 7 / 8

private lemma gpInitRad_pos : 0 < (7 * Real.exp 2 - 41) / 8 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h7 : (41 : ℝ) < 7 * Real.exp 2 := by
    rw [he2]
    nlinarith
  linarith

private lemma gpExp_sub_gpPoly_pos {u : ℝ} (hu : 0 < u) :
    0 < (7 / 8) * Real.exp (2 * u) - gpPoly u := by
  have hsum : ∑ i ∈ Finset.range 5, (2 * u) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp (2 * u) :=
    Real.sum_le_exp_of_nonneg (by positivity) 5
  have hpoly : ∑ i ∈ Finset.range 5, (2 * u) ^ i / (Nat.factorial i : ℝ) =
      1 + 2 * u + 2 * u ^ 2 + (4 / 3) * u ^ 3 + (2 / 3) * u ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    norm_num
    ring
  rw [hpoly] at hsum
  have hdiff :
      (7 / 8) * (1 + 2 * u + 2 * u ^ 2 + (4 / 3) * u ^ 3 + (2 / 3) * u ^ 4) - gpPoly u =
        (2 / 3) * u ^ 3 + (1 / 3) * u ^ 4 := by
    dsimp only [gpPoly]
    ring
  have hpos_diff : 0 < (2 / 3) * u ^ 3 + (1 / 3) * u ^ 4 := by positivity
  nlinarith

/-- `gotthansPetrzelaODE 1 1 1` at `X₀ = vec3 1 (1 / 2) (-√((7 e² - 41) / 8))` satisfies `0 < 1`,
positive-definite principal minor `Qtilde`, `X₀ 0 ≠ 0`, `X₀ 2 ≠ 0`, and `X₀ 2 < 0`. -/
theorem gotthansPetrzelaODE_neg_init_hypotheses :
    let X₀ := vec3 1 (1 / 2) (-Real.sqrt ((7 * Real.exp 2 - 41) / 8))
    let Qtilde : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.submatrix ((gotthansPetrzelaODE 1 1 1).q 2) (Fin.succAbove 0) (Fin.succAbove 0)
    (0 : ℝ) < 1 ∧ Qtilde.PosDef ∧ X₀ 0 ≠ 0 ∧ X₀ 2 ≠ 0 ∧ X₀ 2 < 0 := by
  refine ⟨zero_lt_one, ?_, by simp, ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun z hz ↦ ?_⟩
    have hq : star z ⬝ᵥ
        (Matrix.submatrix ((gotthansPetrzelaODE 1 1 1).q 2) (Fin.succAbove 0)
          (Fin.succAbove 0)).mulVec z = (z 0) ^ 2 + (z 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sq]
    rw [hq]
    have hnz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hboth
      apply hz
      ext i
      fin_cases i
      · simp [not_ne_iff.mp (not_or.mp hboth).1]
      · simp [not_ne_iff.mp (not_or.mp hboth).2]
    rcases hnz with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · simp only [vec3_two, neg_ne_zero]
    exact (Real.sqrt_pos.mpr gpInitRad_pos).ne'
  · simp only [vec3_two, Left.neg_neg_iff]
    exact Real.sqrt_pos.mpr gpInitRad_pos

private lemma gotthansPetrzelaODE_bounds_on_Ico {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 < T) (hγ0 : γ 0 = gpInitVec)
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ ((gotthansPetrzelaODE 1 1 1).eval (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T,
      γ t 1 = (γ t 0) ^ 2 / 2 ∧
      (γ t 2) ^ 2 = (7 / 8) * Real.exp (2 * γ t 0) - gpPoly (γ t 0) ∧
      0 < γ t 0 ∧ γ t 0 ≤ 1 ∧ γ t 2 < 0 := by
  have hcont_γ : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    (hγ t ht).continuousWithinAt.mono Ico_subset_Ici_self
  have hderiv_Ioo : ∀ s ∈ Ioo 0 T,
      HasDerivAt γ ((gotthansPetrzelaODE 1 1 1).eval (γ s)) s := fun s hs ↦
    (hγ s (Ioo_subset_Ico_self hs)).hasDerivAt (Ici_mem_nhds hs.1)
  have hI1 : ∀ t ∈ Ico 0 T, γ t 1 = (γ t 0) ^ 2 / 2 := fun t ht ↦ by
    let I₁ : ℝ → ℝ := fun s ↦ γ s 1 - (γ s 0) ^ 2 / 2
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hc0 : ContinuousOn (fun s ↦ γ s 0) (Icc 0 t) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn (hcont_γ.mono hsub)
    have hc1 : ContinuousOn (fun s ↦ γ s 1) (Icc 0 t) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn (hcont_γ.mono hsub)
    have hI1_cont : ContinuousOn I₁ (Icc 0 t) := hc1.sub ((hc0.pow 2).div_const 2)
    have hI1_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt I₁ 0 s := fun s hs ↦ by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hd0 := hasDerivAt_coord (hderiv_Ioo s hsT) 0
      have hd1 := hasDerivAt_coord (hderiv_Ioo s hsT) 1
      rw [gotthansPetrzelaODE_eval_zero, one_mul] at hd0
      rw [gotthansPetrzelaODE_eval_one, one_mul] at hd1
      have hpow : HasDerivAt (fun r ↦ (γ r 0) ^ 2 / 2) (γ s 0 * γ s 2) s := by
        have hp := (hd0.pow 2).div_const 2
        refine hp.congr_deriv ?_
        ring
      exact (hd1.sub hpow).congr_deriv (by ring)
    have hconst := intervalConst_of_hasDerivAt_zero ht.1 hI1_cont hI1_deriv
    have hI1_0 : I₁ 0 = 0 := by
      dsimp only [I₁]
      rw [hγ0]
      simp [gpInitVec]
    have hI1_t : I₁ t = 0 := hconst.trans hI1_0
    dsimp only [I₁] at hI1_t
    linarith
  have hI2 : ∀ t ∈ Ico 0 T,
      (γ t 2) ^ 2 = (7 / 8) * Real.exp (2 * γ t 0) - gpPoly (γ t 0) := fun t ht ↦ by
    let I₂ : ℝ → ℝ := fun s ↦ Real.exp (-2 * γ s 0) * ((γ s 2) ^ 2 + gpPoly (γ s 0))
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hc0 : ContinuousOn (fun s ↦ γ s 0) (Icc 0 t) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn (hcont_γ.mono hsub)
    have hc2 : ContinuousOn (fun s ↦ γ s 2) (Icc 0 t) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp_continuousOn (hcont_γ.mono hsub)
    have hgp_cont : Continuous gpPoly := by
      change Continuous (fun u : ℝ ↦
        u ^ 4 / 4 + u ^ 3 / 2 + 7 * u ^ 2 / 4 + 7 * u / 4 + 7 / 8)
      fun_prop
    have hI2_cont : ContinuousOn I₂ (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp hc0
        (mapsTo_univ _ _) |>.mul
          ((hc2.pow 2).add (hgp_cont.continuousOn.comp hc0 (mapsTo_univ _ _)))
    have hI2_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt I₂ 0 s := fun s hs ↦ by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hd0 := hasDerivAt_coord (hderiv_Ioo s hsT) 0
      have hd2 := hasDerivAt_coord (hderiv_Ioo s hsT) 2
      rw [gotthansPetrzelaODE_eval_zero, one_mul] at hd0
      rw [gotthansPetrzelaODE_eval_two, one_mul, hI1 s (Ioo_subset_Ico_self hsT)] at hd2
      have hE : HasDerivAt (fun r ↦ Real.exp (-2 * γ r 0))
          (Real.exp (-2 * γ s 0) * (-2 * γ s 2)) s := by
        simpa [Function.comp_def, mul_assoc] using (hd0.const_mul (-2 : ℝ)).exp
      have hgp_d : HasDerivAt gpPoly
          ((γ s 0) ^ 3 + (3 / 2) * (γ s 0) ^ 2 + (7 / 2) * (γ s 0) + 7 / 4) (γ s 0) := by
        dsimp only [gpPoly]
        have hd4 := (hasDerivAt_pow 4 (γ s 0)).div_const 4
        have hd3 := (hasDerivAt_pow 3 (γ s 0)).div_const 2
        have hd2' := ((hasDerivAt_pow 2 (γ s 0)).const_mul 7).div_const 4
        have hd1' := ((hasDerivAt_id' (γ s 0)).const_mul 7).div_const 4
        have htot := (((hd4.add hd3).add hd2').add hd1').add (hasDerivAt_const (γ s 0) (7 / 8))
        exact htot.congr_deriv (by ring)
      have hgp_comp : HasDerivAt (fun r ↦ gpPoly (γ r 0))
          (((γ s 0) ^ 3 + (3 / 2) * (γ s 0) ^ 2 + (7 / 2) * (γ s 0) + 7 / 4) * γ s 2) s := by
        simpa only [Function.comp_def] using hgp_d.comp s hd0
      have hP : HasDerivAt (fun r ↦ (γ r 2) ^ 2 + gpPoly (γ r 0))
          (2 * γ s 2 * ((γ s 0) ^ 2 + ((γ s 0) ^ 2 / 2) ^ 2 + (γ s 2) ^ 2) +
            ((γ s 0) ^ 3 + (3 / 2) * (γ s 0) ^ 2 + (7 / 2) * (γ s 0) + 7 / 4) * γ s 2) s :=
        ((hd2.pow 2).add hgp_comp).congr_deriv (by norm_num)
      refine (hE.mul hP).congr_deriv ?_
      dsimp only [gpPoly]
      ring
    have hconst := intervalConst_of_hasDerivAt_zero ht.1 hI2_cont hI2_deriv
    have hI2_0 : I₂ 0 = 7 / 8 := by
      dsimp only [I₂, gpPoly]
      rw [hγ0]
      simp only [gpInitVec, vec3_zero, vec3_two, gpInitVal, neg_sq]
      rw [Real.sq_sqrt gpInitRad_pos.le]
      have hcancel : Real.exp (-2 * 1) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]
        norm_num
      calc
        Real.exp (-2 * 1) * ((7 * Real.exp 2 - 41) / 8 +
            (1 ^ 4 / 4 + 1 ^ 3 / 2 + 7 * 1 ^ 2 / 4 + 7 * 1 / 4 + 7 / 8))
            = (7 / 8) * (Real.exp (-2 * 1) * Real.exp 2) := by ring
        _ = 7 / 8 := by rw [hcancel, mul_one]
    have hI2_t : I₂ t = 7 / 8 := hconst.trans hI2_0
    have hexp_mul : Real.exp (2 * γ t 0) * I₂ t = (γ t 2) ^ 2 + gpPoly (γ t 0) := by
      dsimp only [I₂]
      rw [← mul_assoc, ← Real.exp_add, show 2 * γ t 0 + -2 * γ t 0 = 0 by ring, Real.exp_zero,
        one_mul]
    rw [hI2_t] at hexp_mul
    linarith
  have hx0_pos : ∀ t ∈ Ico 0 T, 0 < γ t 0 := fun t ht ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    let S : Set ℝ := {s ∈ Icc 0 t | γ s 0 ≤ 0}
    have hS_closed : IsClosed S :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn
        (hcont_γ.mono hsub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let sStar : ℝ := sInf S
    have hs_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs_pos : 0 < sStar := lt_of_le_of_ne hs_mem.1.1 fun hEq ↦ by
      have h0 : γ sStar 0 = 1 := by rw [← hEq, hγ0]; simp [gpInitVec]
      linarith [hs_mem.2]
    have hbefore : ∀ u ∈ Ico 0 sStar, 0 < γ u 0 := fun u hu ↦ by
      by_contra hle
      push Not at hle
      exact (not_le_of_gt hu.2) (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs_mem.1.2⟩, hle⟩)
    have hs0_ge : 0 ≤ γ sStar 0 := by
      have htend : Tendsto (fun u ↦ γ u 0) (𝓝[<] sStar) (𝓝 (γ sStar 0)) :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn (hcont_γ.mono hsub)
          sStar hs_mem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
            fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hs_mem.1.2⟩))
      exact ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
        fun u hu ↦ (hbefore u ⟨hu.1.le, hu.2⟩).le)
    have hs0_eq : γ sStar 0 = 0 := le_antisymm hs_mem.2 hs0_ge
    have hs_Ico : sStar ∈ Ico 0 T := ⟨hs_pos.le, hs_mem.1.2.trans_lt ht.2⟩
    have hs1_eq : γ sStar 1 = 0 := by rw [hI1 sStar hs_Ico, hs0_eq]; ring
    have hs2_eq : γ sStar 2 = 0 := by
      have hsq := hI2 sStar hs_Ico
      rw [hs0_eq, mul_zero, Real.exp_zero, mul_one] at hsq
      have hgp0 : gpPoly 0 = 7 / 8 := by dsimp only [gpPoly]; ring
      rw [hgp0, sub_self] at hsq
      exact sq_eq_zero_iff.mp hsq
    have hs_vec : γ sStar = 0 := by
      ext i
      fin_cases i
      · exact hs0_eq
      · exact hs1_eq
      · exact hs2_eq
    have heq : EqOn γ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) (Icc 0 sStar) := by
      refine ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (right_mem_Icc.mpr hs_pos.le)
        hs_vec
        (hcont_γ.mono (Icc_subset_Ico_right hs_Ico.2))
        continuousOn_const
        (fun s hs ↦ ((hγ s (Icc_subset_Ico_right hs_Ico.2 hs)).mono
          (Icc_subset_Ico_right hs_Ico.2 |>.trans Ico_subset_Ici_self)))
        (fun s _ ↦ by
          have heval0 : (gotthansPetrzelaODE 1 1 1).eval 0 = 0 :=
            (gotthansPetrzelaODE_eval_eq_zero_iff one_ne_zero 1 1 0).mpr rfl
          rw [heval0]
          exact hasDerivWithinAt_const s (Icc 0 sStar) 0)
        (fun s _ ↦ (gotthansPetrzelaODE 1 1 1).analyticAt_eval _)
    have h0_eq : γ 0 = 0 := heq (left_mem_Icc.mpr hs_pos.le)
    have hc : γ 0 0 = 0 := congrArg (fun v ↦ v 0) h0_eq
    rw [hγ0] at hc
    simp [gpInitVec] at hc
  have hx2_ne : ∀ t ∈ Ico 0 T, γ t 2 ≠ 0 := fun t ht h0 ↦ by
    have hsq := hI2 t ht
    rw [h0, sq, zero_mul] at hsq
    have hpos := gpExp_sub_gpPoly_pos (hx0_pos t ht)
    linarith
  have hx2_neg : ∀ t ∈ Ico 0 T, γ t 2 < 0 := fun t ht ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ γ s 2}
    have hS_closed : IsClosed S :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp_continuousOn
        (hcont_γ.mono hsub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let sStar : ℝ := sInf S
    have hs_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs_pos : 0 < sStar := lt_of_le_of_ne hs_mem.1.1 fun hEq ↦ by
      have h0 : γ sStar 2 = gpInitVal := by rw [← hEq, hγ0]; simp [gpInitVec]
      have hneg : gpInitVal < 0 := neg_neg_iff_pos.mpr (Real.sqrt_pos.mpr gpInitRad_pos)
      linarith [hs_mem.2]
    have hbefore : ∀ u ∈ Ico 0 sStar, γ u 2 < 0 := fun u hu ↦ by
      by_contra hle
      push Not at hle
      exact (not_le_of_gt hu.2) (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs_mem.1.2⟩, hle⟩)
    have hs2_le : γ sStar 2 ≤ 0 := by
      have htend : Tendsto (fun u ↦ γ u 2) (𝓝[<] sStar) (𝓝 (γ sStar 2)) :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp_continuousOn (hcont_γ.mono hsub)
          sStar hs_mem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
            fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hs_mem.1.2⟩))
      exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs_pos)
        fun u hu ↦ (hbefore u ⟨hu.1.le, hu.2⟩).le)
    exact hx2_ne sStar ⟨hs_pos.le, hs_mem.1.2.trans_lt ht.2⟩ (le_antisymm hs2_le hs_mem.2)
  have hx0_anti : AntitoneOn (fun s ↦ γ s 0) (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn hcont_γ)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        exact (hasDerivAt_coord (hderiv_Ioo s hs) 0).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        rw [gotthansPetrzelaODE_eval_zero, one_mul]
        exact (hx2_neg s (Ioo_subset_Ico_self hs)).le)
  refine fun t ht ↦ ⟨hI1 t ht, hI2 t ht, hx0_pos t ht, ?_, hx2_neg t ht⟩
  have h1 : γ 0 0 = 1 := by rw [hγ0]; simp [gpInitVec]
  rw [← h1]
  exact hx0_anti ⟨le_rfl, hT⟩ ht ht.1

/-- Counterexample for negative initial `x₃`: `gotthansPetrzelaODE 1 1 1` starting at
`X₀ = vec3 1 (1 / 2) (-√((7 e² - 41) / 8))` admits a global forward solution `γ` bounded in
`closedBall 0 √(2 + (7 / 8) e²)` on `[0, ∞)` (`¬ HasFiniteBlowUpTime (fun t ↦ γ t 2)`), and no
local forward solution from `X₀` has a vertical asymptote in coordinate `2`. -/
theorem gotthansPetrzelaODE_neg_init_counterexample :
    let X₀ := vec3 1 (1 / 2) (-Real.sqrt ((7 * Real.exp 2 - 41) / 8))
    let R := Real.sqrt (2 + (7 / 8) * Real.exp 2)
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = X₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt γ ((gotthansPetrzelaODE 1 1 1).eval (γ t)) t ∧
        ‖γ t‖ ≤ R ∧ 0 < γ t 0 ∧ γ t 0 ≤ 1 ∧ γ t 2 < 0) ∧
      ¬ HasFiniteBlowUpTime (fun t ↦ γ t 2)) ∧
      ¬ ∃ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T ∧ δ 0 = X₀ ∧
        IsQuadraticODESolOn (gotthansPetrzelaODE 1 1 1) δ (Ico 0 T) ∧
        HasVerticalAsymptoteAt (fun t ↦ δ t 2) T := by
  let X₀ := vec3 1 (1 / 2) (-Real.sqrt ((7 * Real.exp 2 - 41) / 8))
  let R := Real.sqrt (2 + (7 / 8) * Real.exp 2)
  have hR_sq : R ^ 2 = 2 + (7 / 8) * Real.exp 2 := Real.sq_sqrt (by positivity)
  have hbound_norm : ∀ x : EuclideanSpace ℝ (Fin 3),
      0 < x 0 → x 0 ≤ 1 → x 1 = (x 0) ^ 2 / 2 →
      (x 2) ^ 2 = (7 / 8) * Real.exp (2 * x 0) - gpPoly (x 0) →
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := fun x hx0_pos hx0_le hx1 hx2_sq ↦ by
    have hgp_nn : 0 ≤ gpPoly (x 0) := by dsimp only [gpPoly]; positivity
    have hexp_le : Real.exp (2 * x 0) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have hx2_bound : (x 2) ^ 2 ≤ (7 / 8) * Real.exp 2 := by nlinarith
    have hx0_sq : (x 0) ^ 2 ≤ 1 := by nlinarith
    have hx1_sq : (x 1) ^ 2 ≤ 1 / 4 := by
      rw [hx1]
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (hR_sq ▸ hnorm_sq)
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → γ 0 = X₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
        HasDerivWithinAt γ ((gotthansPetrzelaODE 1 1 1).eval (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    intro T γ hT hγ0 hγ t ht
    obtain ⟨hx1, hx2_sq, hx0_pos, hx0_le, -⟩ :=
      gotthansPetrzelaODE_bounds_on_Ico hT hγ0 (fun s hs ↦ (hγ s hs).2) t ht
    exact hbound_norm (γ t) hx0_pos hx0_le hx1 hx2_sq
  obtain ⟨γ, hγ0, hγ, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (gotthansPetrzelaODE 1 1 1).contDiffOn_eval_univ (mem_univ X₀)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) (subset_univ _) htrap
  have hγ_props : ∀ t ∈ Ici (0 : ℝ),
      ‖γ t‖ ≤ R ∧ 0 < γ t 0 ∧ γ t 0 ≤ 1 ∧ γ t 2 < 0 := fun t ht ↦ by
    obtain ⟨hx1, hx2_sq, hx0_pos, hx0_le, hx2_neg⟩ :=
      gotthansPetrzelaODE_bounds_on_Ico (T := t + 1) (by linarith [mem_Ici.mp ht]) hγ0
        (fun s hs ↦ (hγ s hs.1).2.2.hasDerivWithinAt) t ⟨ht, by linarith⟩
    have hmem := mem_closedBall_zero_iff.mp (hbound_norm (γ t) hx0_pos hx0_le hx1 hx2_sq)
    exact ⟨hmem, hx0_pos, hx0_le, hx2_neg⟩
  have hγ2_bound : ∀ t : ℝ, 0 ≤ t → -R ≤ γ t 2 ∧ γ t 2 ≤ 0 := fun t ht ↦ by
    obtain ⟨hnorm, -, -, hx2_neg⟩ := hγ_props t ht
    have hle : |γ t 2| ≤ ‖γ t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t) 2
    have habs : |γ t 2| ≤ R := hle.trans hnorm
    exact ⟨(abs_le.mp habs).1, hx2_neg.le⟩
  refine ⟨⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).2.2, hγ_props t ht⟩, fun ⟨Tmax, hva⟩ ↦ ?_⟩, ?_⟩
  · exact not_hasVerticalAsymptoteAt_of_bounded (fun t ht ↦ hγ2_bound t ht.1) hva
  · rintro ⟨T, δ, hT_pos, hδ0, hδ_sol, hva⟩
    have hδ_b := gotthansPetrzelaODE_bounds_on_Ico hT_pos hδ0 (hasDerivWithinAt_Ico_of_sol hδ_sol)
    refine not_hasVerticalAsymptoteAt_of_bounded (A := -R) (B := 0) (fun t ht ↦ ?_) hva
    obtain ⟨hx1, hx2_sq, hx0_pos, hx0_le, hx2_neg⟩ := hδ_b t ht
    have hmem := mem_closedBall_zero_iff.mp (hbound_norm (δ t) hx0_pos hx0_le hx1 hx2_sq)
    have hle : |δ t 2| ≤ ‖δ t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (δ t) 2
    exact ⟨(abs_le.mp (hle.trans hmem)).1, hx2_neg.le⟩

end Erratum2GotthansPetrzela

/-! ### 4. Counterexample 3: General-System Remark (Section 4, line 560) -/

section Erratum3Remark

/-- Planar `C^∞` vector field `x₀' = 1 + x₀² + x₁²`, `x₁' = (64000 / 3) x₁⁴` witnessing
earlier finite-time blow-up in coordinate `1` when no growth bound holds on remaining
coordinates. -/
def errataRemarkField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (1 + (x 0) ^ 2 + (x 1) ^ 2) ((64000 / 3) * (x 1) ^ 4)

/-- Defining formula for `errataRemarkField`. -/
theorem errataRemarkField_def :
    errataRemarkField =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        vec2 (1 + (x 0) ^ 2 + (x 1) ^ 2) ((64000 / 3) * (x 1) ^ 4) :=
  rfl

/-- Evaluation formula for `errataRemarkField`. -/
@[simp]
theorem errataRemarkField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    errataRemarkField x = vec2 (1 + (x 0) ^ 2 + (x 1) ^ 2) ((64000 / 3) * (x 1) ^ 4) :=
  rfl

/-- `errataRemarkField` is `C^∞` (`ContDiff ℝ ⊤`) on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem errataRemarkField_contDiff : ContDiff ℝ (⊤ : ℕ∞) errataRemarkField := by
  let toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).contDiff
  have hf0 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (x 0) ^ 2 + (x 1) ^ 2) :=
    (contDiff_const.add (hc0.pow 2)).add (hc1.pow 2)
  have hf1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (64000 / 3 : ℝ) * (x 1) ^ 4) :=
    contDiff_const.mul (hc1.pow 4)
  have hpi : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ![1 + (x 0) ^ 2 + (x 1) ^ 2, (64000 / 3 : ℝ) * (x 1) ^ 4]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        toLpCLM ![1 + (x 0) ^ 2 + (x 1) ^ 2, (64000 / 3 : ℝ) * (x 1) ^ 4]) =
        errataRemarkField := by
    ext x i
    rfl
  rw [← heq]
  exact toLpCLM.contDiff.comp hpi

/-- Coordinate `0` of `errataRemarkField` satisfies the quadratic coercivity decomposition with
`c₀ = 1 > 0`, `Q̃₀ = 1` positive definite, `A₀ = 0`, `υ = 1 > 0`, and `X₀ = vec2 1 (1 / 10)` has
nonzero coordinates. -/
theorem errataRemarkField_satisfies_coord0 :
    let Qtilde : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X₀ := vec2 1 (1 / 10)
    (1 : Fin 2) ≠ 0 ∧ Qtilde.PosDef ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        errataRemarkField x 0 =
          1 + ⟪Qtilde.toEuclideanLin (dropCoord 1 x - 0), dropCoord 1 x - 0⟫_ℝ +
            1 * (x 1) ^ 2) ∧
      X₀ 0 ≠ 0 ∧ X₀ 1 ≠ 0 := by
  refine ⟨by decide, posDef_one_fin1, fun x ↦ ?_, by simp, by simp⟩
  rw [errataRemarkField_apply, vec2_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_one,
    ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one,
    RCLike.inner_apply', conj_trivial, dropCoord_apply, Matrix.one_apply_eq, one_mul,
    show (1 : Fin 2).succAbove 0 = 0 by decide]
  ring

private def errataRemarkSol1 (t : ℝ) : ℝ := (1 / 10) * (1 - 64 * t) ^ (-(1 : ℝ) / 3)

private lemma hasDerivAt_errataRemarkSol1 {t : ℝ} (ht : t < 1 / 64) :
    HasDerivAt errataRemarkSol1 ((64000 / 3) * (errataRemarkSol1 t) ^ 4) t := by
  have hu_pos : 0 < 1 - 64 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 64 * s) (-64) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (64 : ℝ) * s) 64 t := by
      simpa using (hasDerivAt_id' t).const_mul (64 : ℝ)
    exact h1.const_sub 1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - 64 * s) ^ (-(1 : ℝ) / 3))
      (-(1 : ℝ) / 3 * (1 - 64 * t) ^ (-(1 : ℝ) / 3 - 1) * (-64)) t :=
    (hlin.rpow_const (Or.inl hu_pos.ne')).congr_deriv (by ring)
  have hmul := hrpow.const_mul (1 / 10 : ℝ)
  have hpow4 : ((1 - 64 * t) ^ (-(1 : ℝ) / 3)) ^ 4 = (1 - 64 * t) ^ (-(1 : ℝ) / 3 - 1) := by
    rw [← Real.rpow_natCast ((1 - 64 * t) ^ (-(1 : ℝ) / 3)) 4, ← Real.rpow_mul hu_pos.le]
    congr 1
    norm_num
  have hderiv_eq : (1 / 10 : ℝ) * (-(1 : ℝ) / 3 * (1 - 64 * t) ^ (-(1 : ℝ) / 3 - 1) * (-64)) =
      (64000 / 3) * ((1 / 10 : ℝ) * (1 - 64 * t) ^ (-(1 : ℝ) / 3)) ^ 4 := by
    rw [mul_pow, hpow4]
    ring
  rw [hderiv_eq] at hmul
  exact hmul

private lemma tendsto_errataRemarkSol1_atTop :
    Tendsto errataRemarkSol1 (𝓝[<] (1 / 64)) atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ 1 - 64 * t) (𝓝[<] (1 / 64)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ (1 : ℝ) - 64 * t) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      convert
        (hc.continuousAt (x := 1 / 64)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 / 64)))
      norm_num
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / 64)
      change 0 < 1 - 64 * t
      linarith
  have hcube : Tendsto (fun t : ℝ ↦ (1 - 64 * t) ^ ((1 : ℝ) / 3)) (𝓝[<] (1 / 64)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
        simpa only [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
          (Real.continuous_rpow_const (q := (1 : ℝ) / 3)).continuousAt (x := (0 : ℝ)).tendsto
      exact hcont.comp (hlin.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / 64)
      exact Real.rpow_pos_of_pos (by linarith) _
  have hinv := (tendsto_const_nhds (x := (1 / 10 : ℝ))).pos_mul_atTop (by norm_num)
    (tendsto_inv_nhdsGT_zero.comp hcube)
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / 64)
  have ht_nn : 0 ≤ 1 - 64 * t := by
    change t < 1 / 64 at ht
    linarith
  rw [Function.comp_apply, ← Real.rpow_neg_one, ← Real.rpow_mul ht_nn]
  simp [errataRemarkSol1, neg_div]

private lemma errataRemarkSol1_le_of_le {s T : ℝ} (hsT : s ≤ T) (hT : T < 1 / 64) :
    0 ≤ errataRemarkSol1 s ∧ errataRemarkSol1 s ≤ errataRemarkSol1 T := by
  have h1s : 0 < 1 - 64 * s := by linarith
  have h1T : 0 < 1 - 64 * T := by linarith
  have hleT : 1 - 64 * T ≤ 1 - 64 * s := by linarith
  have hpT : (1 - 64 * T) ^ ((1 : ℝ) / 3) ≤ (1 - 64 * s) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow h1T.le hleT (by norm_num)
  have hp_pos_s : 0 < (1 - 64 * s) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h1s _
  have hp_pos_T : 0 < (1 - 64 * T) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h1T _
  have hinv : ((1 - 64 * s) ^ ((1 : ℝ) / 3))⁻¹ ≤ ((1 - 64 * T) ^ ((1 : ℝ) / 3))⁻¹ :=
    inv_anti₀ hp_pos_T hpT
  have heq_s : (1 - 64 * s) ^ (-(1 : ℝ) / 3) = ((1 - 64 * s) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_neg h1s.le]
    congr 1
    ring
  have heq_T : (1 - 64 * T) ^ (-(1 : ℝ) / 3) = ((1 - 64 * T) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_neg h1T.le]
    congr 1
    ring
  dsimp only [errataRemarkSol1]
  rw [heq_s, heq_T]
  exact ⟨mul_nonneg (by norm_num) (inv_nonneg.mpr hp_pos_s.le),
    mul_le_mul_of_nonneg_left hinv (by norm_num)⟩

private lemma integral_errataRemarkSol1_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 64) :
    ∫ u in (0 : ℝ)..s, (errataRemarkSol1 u) ^ 2 ≤ 3 / 6400 := by
  let F : ℝ → ℝ := fun u ↦ -(3 / 6400) * (1 - 64 * u) ^ ((1 : ℝ) / 3)
  have hF_deriv : ∀ u ∈ uIcc 0 s, HasDerivAt F ((errataRemarkSol1 u) ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hs0] at hu
    have hu_pos : 0 < 1 - 64 * u := by linarith [hu.2]
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 - 64 * r) (-64) u := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (64 : ℝ) * r) 64 u := by
        simpa using (hasDerivAt_id' u).const_mul (64 : ℝ)
      exact h1.const_sub 1
    have hrpow : HasDerivAt (fun r : ℝ ↦ (1 - 64 * r) ^ ((1 : ℝ) / 3))
        ((1 : ℝ) / 3 * (1 - 64 * u) ^ ((1 : ℝ) / 3 - 1) * (-64)) u :=
      (hlin.rpow_const (Or.inl hu_pos.ne')).congr_deriv (by ring)
    have hmul := hrpow.const_mul (-(3 / 6400 : ℝ))
    have hpow2 :
        ((1 - 64 * u) ^ (-(1 : ℝ) / 3)) ^ 2 = (1 - 64 * u) ^ ((1 : ℝ) / 3 - 1) := by
      rw [← Real.rpow_natCast ((1 - 64 * u) ^ (-(1 : ℝ) / 3)) 2, ← Real.rpow_mul hu_pos.le]
      congr 1
      norm_num
    have hderiv_eq :
        -(3 / 6400 : ℝ) * ((1 : ℝ) / 3 * (1 - 64 * u) ^ ((1 : ℝ) / 3 - 1) * (-64)) =
          (errataRemarkSol1 u) ^ 2 := by
      dsimp only [errataRemarkSol1]
      rw [mul_pow, hpow2]
      ring
    rw [hderiv_eq] at hmul
    exact hmul
  have hcont_sq : ContinuousOn (fun u ↦ (errataRemarkSol1 u) ^ 2) (uIcc 0 s) := by
    intro u hu
    rw [uIcc_of_le hs0] at hu
    exact ((hasDerivAt_errataRemarkSol1 (hu.2.trans_lt hs)).continuousAt.pow 2).continuousWithinAt
  have hftc : ∫ u in (0 : ℝ)..s, (errataRemarkSol1 u) ^ 2 = F s - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_sq.intervalIntegrable
  have hF0 : F 0 = -(3 / 6400) := by
    dsimp only [F]
    norm_num
  have hFs_nonpos : F s ≤ 0 := by
    dsimp only [F]
    have hs_pos : 0 < 1 - 64 * s := by linarith
    have hr_nn : 0 ≤ (1 - 64 * s) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs_pos.le _
    nlinarith
  calc
    ∫ u in (0 : ℝ)..s, (errataRemarkSol1 u) ^ 2 = F s - F 0 := hftc
    _ ≤ 0 - (-(3 / 6400)) := sub_le_sub hFs_nonpos hF0.ge
    _ = 3 / 6400 := by norm_num

private lemma errataRemarkField_bounds_on_Ico {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < T) (hT_le : T ≤ 1 / 64) (hγ0 : γ 0 = vec2 1 (1 / 10))
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (errataRemarkField (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T,
      γ t 1 = errataRemarkSol1 t ∧ 1 ≤ γ t 0 ∧ γ t 0 < 2 := by
  have hcont_γ : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    (hγ t ht).continuousWithinAt.mono Ico_subset_Ici_self
  have hderiv_Ioo : ∀ s ∈ Ioo 0 T, HasDerivAt γ (errataRemarkField (γ s)) s := fun s hs ↦
    (hγ s (Ioo_subset_Ico_self hs)).hasDerivAt (Ici_mem_nhds hs.1)
  have hx1_eq : ∀ t ∈ Ico 0 T, γ t 1 = errataRemarkSol1 t := fun t ht ↦ by
    let v₁ : ℝ → ℝ := fun y ↦ (64000 / 3) * y ^ 4
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have heq : EqOn (fun s ↦ γ s 1) errataRemarkSol1 (Icc 0 t) := by
      refine ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (P := v₁)
        (left_mem_Icc.mpr ht.1) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hγ0, vec2_one]
        dsimp only [errataRemarkSol1]
        norm_num
      · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn (hcont_γ.mono hsub)
      · intro s hs
        exact (hasDerivAt_errataRemarkSol1
          (hs.2.trans_lt (ht.2.trans_le hT_le))).continuousAt.continuousWithinAt
      · intro s hs
        have hd := hasDerivWithinAt_coord (hγ s (hsub hs)) 1
        rw [errataRemarkField_apply, vec2_one] at hd
        exact hd.mono Icc_subset_Ici_self
      · intro s hs
        exact (hasDerivAt_errataRemarkSol1 (hs.2.trans_lt (ht.2.trans_le hT_le))).hasDerivWithinAt
      · intro s _
        exact analyticAt_const.mul (analyticAt_id.pow 4)
    exact heq (right_mem_Icc.mpr ht.1)
  have hmono0 : MonotoneOn (fun s ↦ γ s 0) (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T)
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn hcont_γ)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        exact (hasDerivAt_coord (hderiv_Ioo s hs) 0).hasDerivWithinAt)
      (fun s _ ↦ by
        rw [errataRemarkField_apply, vec2_zero]
        positivity)
  have hlo0 : ∀ t ∈ Ico 0 T, 1 ≤ γ t 0 := fun t ht ↦ by
    have h0 : γ 0 0 = 1 := by rw [hγ0, vec2_zero]
    rw [← h0]
    exact hmono0 ⟨le_rfl, hT⟩ ht ht.1
  have hhi0 : ∀ t ∈ Ico 0 T, γ t 0 < 2 := fun t ht ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hc0 : ContinuousOn (fun s ↦ γ s 0) (Icc 0 t) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn (hcont_γ.mono hsub)
    let S : Set ℝ := {s ∈ Icc 0 t | 2 ≤ γ s 0}
    have hS_closed : IsClosed S := hc0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun hEq ↦ by
      have h0 : γ s₀ 0 = 1 := by rw [← hEq, hγ0, vec2_zero]
      linarith [hs₀_mem.2]
    have hs₀_lt : s₀ < 1 / 64 := hs₀_mem.1.2.trans_lt (ht.2.trans_le hT_le)
    have hbefore : ∀ u ∈ Ico 0 s₀, γ u 0 < 2 := fun u hu ↦ by
      by_contra hge
      push Not at hge
      exact (not_le_of_gt hu.2) (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs₀_mem.1.2⟩, hge⟩)
    have hbound0 : ∀ u ∈ Icc 0 s₀, 0 ≤ γ u 0 ∧ γ u 0 ≤ 2 := fun u hu ↦ by
      have huT : u ∈ Ico 0 T := ⟨hu.1, hu.2.trans_lt (hs₀_mem.1.2.trans_lt ht.2)⟩
      refine ⟨by linarith [hlo0 u huT], ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hult
      · have htend : Tendsto (fun r ↦ γ r 0) (𝓝[<] s₀) (𝓝 (γ s₀ 0)) :=
          (hc0 s₀ hs₀_mem.1).mono_left (nhdsWithin_le_of_mem
            (mem_of_superset (Ioo_mem_nhdsLT hs₀_pos)
              fun r hr ↦ ⟨hr.1.le, hr.2.le.trans hs₀_mem.1.2⟩))
        exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hs₀_pos)
          fun r hr ↦ (hbefore r ⟨hr.1.le, hr.2⟩).le)
      · exact (hbefore u ⟨hu.1, hult⟩).le
    have hsub_s₀ : Icc 0 s₀ ⊆ Ico 0 T :=
      fun u hu ↦ ⟨hu.1, hu.2.trans_lt (hs₀_mem.1.2.trans_lt ht.2)⟩
    have hc0_s₀ : ContinuousOn (fun u ↦ γ u 0) (Icc 0 s₀) :=
      hc0.mono (Icc_subset_Icc_right hs₀_mem.1.2)
    have hc1_s₀ : ContinuousOn (fun u ↦ γ u 1) (Icc 0 s₀) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn (hcont_γ.mono hsub_s₀)
    have hrhs_cont : ContinuousOn (fun u ↦ 1 + (γ u 0) ^ 2 + (γ u 1) ^ 2) (uIcc 0 s₀) := by
      rw [uIcc_of_le hs₀_pos.le]
      exact (continuousOn_const.add (hc0_s₀.pow 2)).add (hc1_s₀.pow 2)
    have hftc :
        γ s₀ 0 - γ 0 0 = ∫ u in (0 : ℝ)..s₀, (1 + (γ u 0) ^ 2 + (γ u 1) ^ 2) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀_pos.le hc0_s₀
        (fun u hu ↦ ?_) hrhs_cont.intervalIntegrable).symm
      have huT : u ∈ Ioo 0 T := ⟨hu.1, lt_trans hu.2 (hs₀_mem.1.2.trans_lt ht.2)⟩
      have hd := hasDerivAt_coord (hderiv_Ioo u huT) 0
      rwa [errataRemarkField_apply, vec2_zero] at hd
    have hcongr :
        ∫ u in (0 : ℝ)..s₀, (1 + (γ u 0) ^ 2 + (γ u 1) ^ 2) =
          ∫ u in (0 : ℝ)..s₀, (1 + (γ u 0) ^ 2 + (errataRemarkSol1 u) ^ 2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs₀_pos.le] at hu
      rw [hx1_eq u (hsub_s₀ hu)]
    have hsol1_cont : ContinuousOn (fun u ↦ (errataRemarkSol1 u) ^ 2) (uIcc 0 s₀) := by
      intro u hu
      rw [uIcc_of_le hs₀_pos.le] at hu
      exact ((hasDerivAt_errataRemarkSol1
        (hu.2.trans_lt hs₀_lt)).continuousAt.pow 2).continuousWithinAt
    have hrhs_cont' :
        ContinuousOn (fun u ↦ 1 + (γ u 0) ^ 2 + (errataRemarkSol1 u) ^ 2) (uIcc 0 s₀) := by
      rw [uIcc_of_le hs₀_pos.le]
      refine (continuousOn_const.add (hc0_s₀.pow 2)).add ?_
      simpa only [uIcc_of_le hs₀_pos.le] using hsol1_cont
    have hmono_int :
        ∫ u in (0 : ℝ)..s₀, (1 + (γ u 0) ^ 2 + (errataRemarkSol1 u) ^ 2) ≤
          ∫ u in (0 : ℝ)..s₀, (5 + (errataRemarkSol1 u) ^ 2) := by
      refine intervalIntegral.integral_mono_on hs₀_pos.le hrhs_cont'.intervalIntegrable
        (continuousOn_const.add hsol1_cont).intervalIntegrable fun u hu ↦ ?_
      obtain ⟨hu0, hu2⟩ := hbound0 u hu
      nlinarith
    have hsplit :
        ∫ u in (0 : ℝ)..s₀, (5 + (errataRemarkSol1 u) ^ 2) =
          5 * s₀ + ∫ u in (0 : ℝ)..s₀, (errataRemarkSol1 u) ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hsol1_cont.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hint_sq := integral_errataRemarkSol1_sq_le hs₀_pos.le hs₀_lt
    have hγ0_val : γ 0 0 = 1 := by rw [hγ0, vec2_zero]
    linarith [hs₀_mem.2]
  exact fun t ht ↦ ⟨hx1_eq t ht, hlo0 t ht, hhi0 t ht⟩

/-- Counterexample without global quadratic growth: `errataRemarkField` starting at
`X₀ = vec2 1 (1 / 10)` admits a trajectory `γ` on `[0, 1 / 64)` blowing up in coordinate `1` at
`Tmax = 1 / 64` while coordinate `0` stays in `[1, 2)`
(`¬ HasVerticalAsymptoteAt (fun t ↦ γ t 0) (1 / 64)` and `¬ HasFiniteBlowUpTime (fun t ↦ γ t 0)`),
and every forward solution from `X₀` satisfies `T ≤ 1 / 64` without a vertical asymptote in
coordinate `0`. -/
theorem errataRemarkField_counterexample :
    let X₀ := vec2 1 (1 / 10)
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = X₀ ∧
      (∀ t ∈ Ico 0 (1 / 64),
        HasDerivAt γ (errataRemarkField (γ t)) t ∧
        γ t 1 = (1 / 10) * (1 - 64 * t) ^ (-(1 : ℝ) / 3) ∧
        1 ≤ γ t 0 ∧ γ t 0 < 2) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t 1) (1 / 64) ∧
      ¬ HasVerticalAsymptoteAt (fun t ↦ γ t 0) (1 / 64) ∧
      ¬ HasFiniteBlowUpTime (fun t ↦ γ t 0) ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → δ 0 = X₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (errataRemarkField (δ t)) (Ici 0) t) →
        T ≤ 1 / 64 ∧ EqOn δ γ (Ico 0 T) ∧ ¬ HasVerticalAsymptoteAt (fun t ↦ δ t 0) T)) ∧
      ¬ ∃ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T ∧ δ 0 = X₀ ∧
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (errataRemarkField (δ t)) (Ici 0) t) ∧
        HasVerticalAsymptoteAt (fun t ↦ δ t 0) T := by
  let X₀ := vec2 1 (1 / 10)
  obtain ⟨J, γmax, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, huniq_Ico, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (errataRemarkField_contDiff.of_le (by simp)).contDiffOn (mem_univ X₀)
  have hT_le_of_Ico : ∀ {T : ℝ} {δ : ℝ → EuclideanSpace ℝ (Fin 2)}, 0 < T → δ 0 = X₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (errataRemarkField (δ t)) (Ici 0) t) →
      T ≤ 1 / 64 := by
    intro T δ hT hδ0 hδ
    have hcont_δ : ContinuousOn δ (Ico 0 T) := fun t ht ↦
      (hδ t ht).continuousWithinAt.mono Ico_subset_Ici_self
    have hderiv_Ioo : ∀ t ∈ Ioo 0 T, HasDerivAt δ (errataRemarkField (δ t)) t := fun t ht ↦
      (hδ t (Ioo_subset_Ico_self ht)).hasDerivAt (Ici_mem_nhds ht.1)
    have hc1_cont : ContinuousOn (fun t ↦ δ t 1) (Ico 0 T) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn hcont_δ
    have hbound := ODE.positive_power_lifespan_le (a := 64000 / 3) (p := 4) (T := T)
      (z := fun t ↦ δ t 1) (z' := fun t ↦ (64000 / 3) * (δ t 1) ^ 4)
      (by norm_num) (by norm_num) hc1_cont
      (fun t ht ↦ by
        have hd := hasDerivAt_coord (hderiv_Ioo t ht) 1
        rwa [errataRemarkField_apply, vec2_one] at hd)
      (fun t _ ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      (by rw [hδ0, vec2_one]; norm_num)
    have hrhs : (δ 0 1) ^ (1 - (4 : ℝ)) / ((64000 / 3) * ((4 : ℝ) - 1)) = 1 / 64 := by
      rw [hδ0, vec2_one]
      have hexp : (1 / 10 : ℝ) ^ (1 - (4 : ℝ)) = 1000 := by
        rw [show (1 - (4 : ℝ)) = (-3 : ℤ) by norm_num, Real.rpow_intCast]
        norm_num
      rw [hexp]
      norm_num
    linarith
  have hbdd : BddAbove J := by
    refine ⟨1 / 64, fun t ht ↦ ?_⟩
    rcases le_or_gt t 0 with ht0 | ht_pos
    · linarith
    · exact hT_le_of_Ico ht_pos hγ0 fun s hs ↦
        (hγ_sol s (hJ_ord.out h0J ht ⟨hs.1, hs.2.le⟩)).2.hasDerivWithinAt
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  have hhalf : ε / 2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hTmax_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
  have hTmax_le : sSup J ≤ 1 / 64 := by
    refine csSup_le ⟨0, h0J⟩ fun t ht ↦ ?_
    rcases le_or_gt t 0 with ht0 | ht_pos
    · linarith
    · exact hT_le_of_Ico ht_pos hγ0 fun s hs ↦
        (hγ_sol s (hJ_ord.out h0J ht ⟨hs.1, hs.2.le⟩)).2.hasDerivWithinAt
  have hTmax_eq : sSup J = 1 / 64 := by
    refine le_antisymm hTmax_le ?_
    by_contra hlt
    push Not at hlt
    have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    have hbounds := errataRemarkField_bounds_on_Ico hTmax_pos hTmax_le hγ0 fun t ht ↦
      (hγ_sol t (hIco_sub ht)).2.hasDerivWithinAt
    let R : ℝ := 2 + errataRemarkSol1 (sSup J)
    have htrap : ∀ t ∈ Ico 0 (sSup J),
        γmax t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun t ht ↦ by
      obtain ⟨hx1, hlo0, hhi0⟩ := hbounds t ht
      obtain ⟨hsol1_nn, hsol1_le⟩ := errataRemarkSol1_le_of_le ht.2.le hlt
      have hx0_abs : |γmax t 0| ≤ 2 := abs_le.mpr ⟨by linarith, hhi0.le⟩
      have hx1_abs : |γmax t 1| ≤ errataRemarkSol1 (sSup J) := by
        rw [hx1]
        exact abs_le.mpr ⟨by linarith, hsol1_le⟩
      have hnorm_sq : ‖γmax t‖ ^ 2 ≤ R ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        dsimp only [R]
        nlinarith [sq_nonneg (errataRemarkSol1 (sSup J))]
      have hR_nn : 0 ≤ R := by dsimp only [R]; linarith
      rw [mem_closedBall_zero_iff]
      exact le_of_pow_le_pow_left₀ two_ne_zero hR_nn hnorm_sq
    obtain ⟨t, ht_Ioo, ht_notK⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hTmax_pos)
        (hescape hbdd (closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _))).exists
    exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  have hIco_sub : Ico 0 (1 / 64) ⊆ J := fun t ht ↦ by
    rw [← hTmax_eq] at ht
    obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
    exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
  have hbounds := errataRemarkField_bounds_on_Ico (by norm_num) le_rfl hγ0 fun t ht ↦
    (hγ_sol t (hIco_sub ht)).2.hasDerivWithinAt
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t < 1 / 64 then γmax t else 0
  have hγ_eqOn : EqOn γ γmax (Ico 0 (1 / 64)) := fun t ht ↦ ite_eq_left ht.2
  have hγ_0 : γ 0 = X₀ := by
    change (if (0 : ℝ) < 1 / 64 then γmax 0 else 0) = X₀
    rw [ite_eq_left (by norm_num), hγ0]
  have hγ_props : ∀ t ∈ Ico (0 : ℝ) (1 / 64),
      HasDerivAt γ (errataRemarkField (γ t)) t ∧
      γ t 1 = (1 / 10) * (1 - 64 * t) ^ (-(1 : ℝ) / 3) ∧
      1 ≤ γ t 0 ∧ γ t 0 < 2 := fun t ht ↦ by
    have heq_nhds : γ =ᶠ[𝓝 t] γmax :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio (1 / 64), Iio_mem_nhds ht.2, fun s (hs : s < 1 / 64) ↦ ite_eq_left hs⟩
    have hd_max := (hγ_sol t (hIco_sub ht)).2
    have hd : HasDerivAt γ (errataRemarkField (γ t)) t := by
      rw [hγ_eqOn ht]
      exact hd_max.congr_of_eventuallyEq heq_nhds
    obtain ⟨hx1, hlo0, hhi0⟩ := hbounds t ht
    have hx1' : γ t 1 = (1 / 10) * (1 - 64 * t) ^ (-(1 : ℝ) / 3) := by
      rw [hγ_eqOn ht]
      exact hx1
    have hlo0' : 1 ≤ γ t 0 := by
      rw [hγ_eqOn ht]
      exact hlo0
    have hhi0' : γ t 0 < 2 := by
      rw [hγ_eqOn ht]
      exact hhi0
    exact ⟨hd, hx1', hlo0', hhi0'⟩
  have hva1 : HasVerticalAsymptoteAt (fun t ↦ γ t 1) (1 / 64) := by
    rw [hasVerticalAsymptoteAt_iff]
    have hcont1 : ContinuousOn (fun t ↦ γ t 1) (Ico 0 (1 / 64)) := by
      refine ContinuousOn.congr (fun t ht ↦ ?_) (fun t ht ↦ (hγ_props t ht).2.1)
      exact (hasDerivAt_errataRemarkSol1 ht.2).continuousAt.continuousWithinAt
    have htop1 : Tendsto (fun t ↦ γ t 1) (𝓝[<] (1 / 64)) atTop := by
      refine tendsto_errataRemarkSol1_atTop.congr' ?_
      filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 64)] with t ht
      exact (hγ_props t ht).2.1.symm
    exact ⟨by norm_num, hcont1, Or.inl htop1⟩
  have hnot_va0 : ¬ HasVerticalAsymptoteAt (fun t ↦ γ t 0) (1 / 64) :=
    not_hasVerticalAsymptoteAt_of_bounded
      (fun t ht ↦ ⟨(hγ_props t ht).2.2.1, (hγ_props t ht).2.2.2.le⟩)
  have hnot_blow0 : ¬ HasFiniteBlowUpTime (fun t ↦ γ t 0) := by
    rintro ⟨T, hva⟩
    refine not_hasVerticalAsymptoteAt_of_bounded (A := 0) (B := 2) (fun t ht ↦ ?_) hva
    by_cases hlt : t < 1 / 64
    · obtain ⟨-, -, hlo, hhi⟩ := hγ_props t ⟨ht.1, hlt⟩
      exact ⟨by linarith, hhi.le⟩
    · have h0 : γ t = 0 := ite_eq_right hlt
      rw [h0]
      norm_num
  have huniq_all :
      ∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → δ 0 = X₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (errataRemarkField (δ t)) (Ici 0) t) →
        T ≤ 1 / 64 ∧ EqOn δ γ (Ico 0 T) ∧ ¬ HasVerticalAsymptoteAt (fun t ↦ δ t 0) T := by
    intro T δ hT hδ0 hδ
    have hTle := hT_le_of_Ico hT hδ0 hδ
    obtain ⟨-, heq_max⟩ := huniq_Ico T δ hT hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩
    have heq_γ : EqOn δ γ (Ico 0 T) := fun t ht ↦
      (heq_max ht).trans (hγ_eqOn ⟨ht.1, ht.2.trans_le hTle⟩).symm
    have hnot : ¬ HasVerticalAsymptoteAt (fun t ↦ δ t 0) T := by
      refine not_hasVerticalAsymptoteAt_of_bounded (A := 1) (B := 2) (fun t ht ↦ ?_)
      have hmem : t ∈ Ico 0 (1 / 64) := ⟨ht.1, ht.2.trans_le hTle⟩
      rw [heq_γ ht]
      exact ⟨(hγ_props t hmem).2.2.1, (hγ_props t hmem).2.2.2.le⟩
    exact ⟨hTle, heq_γ, hnot⟩
  refine ⟨⟨γ, hγ_0, hγ_props, hva1, hnot_va0, hnot_blow0, huniq_all⟩, ?_⟩
  rintro ⟨T, δ, hT, hδ0, hδ, hva⟩
  exact (huniq_all T δ hT hδ0 hδ).2.2 hva

end Erratum3Remark

end Papers.arxiv_2206_08195

end
