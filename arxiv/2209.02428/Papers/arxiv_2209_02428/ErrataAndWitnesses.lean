module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benshun Yin, Zhiyong Chen, Meixia Tao,
   "Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning",
   arXiv:2209.02428 (v1), https://arxiv.org/abs/2209.02428. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2209_02428.ConvergenceTheorem
public import Papers.arxiv_2209_02428.PredictiveGanMoo
public import Papers.arxiv_2209_02428.SystemModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Errata Counterexamples and Non-Vacuity Witnesses (`arXiv:2209.02428v1`)

Provides machine-checked counterexamples for every formalization discrepancy documented in
`README.md#formalization-notes`, together with non-degenerate joint witnesses on
`EuclideanSpace ℝ (Fin 2)` and a 2-worker HFSL network showing consistency and strict Pareto
dominance of hybrid splitting over non-splitting FL:

- **Erratum 1 (`erratum1_heterogeneous_steps_counterexample`)**: Heterogeneous local step counts
  `N = ![1, 2]` violate Theorem 1 even on smooth strongly convex quadratics (`L = μ = 1`).
- **Erratum 2 (`erratum2_strongConvex_incompatible_with_global_grad_bound`)**: On any nontrivial
  real inner product space `[Nontrivial E]`, global `μ`-strong convexity (`μ > 0`) together with a
  minimizer precludes any uniform bound `𝔼‖∇F_k(w)‖² ≤ G²` over all `w : E`.
- **Erratum 3 (`erratum3_oneSided_smoothness_not_gradLipschitz`)**: One-sided `L`-smoothness of
  individual worker losses (Assumption 1) combined with global `μ`-strong convexity does not imply
  `TauCeti.HasLipschitzGrad L (F k) (gradF k)`.
- **Erratum 4 (`erratum4_boundary_rho_zero`,
  `erratum4_roundComplexity_infeasible_below_alphaInf`)**:
  Boundary failure of `ρ ∈ (0, 1)` at `μ = L, η = 1 / L` and failure of Section 3.3's target
  `ε ≤ α̂_∞` for large `τ`.
- **Joint non-vacuity (`theorem1_nonvacuity_witness_euclid2`,
  `hfsl_feasible_and_hypervolume_witness`)**: Non-degenerate multi-worker hybrid FL+SL witnesses on
  `EuclideanSpace ℝ (Fin 2)` and a 4-layer neural network.
-/

@[expose] public section

namespace Papers.arxiv_2209_02428

open Finset MeasureTheory Real
open scoped RealInnerProductSpace

/-! ### Shared quadratic smoothness and strong-convexity helpers -/

section Helpers

private theorem hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun w : E ↦ ‖w - c‖ ^ 2 / 2) (fun w : E ↦ w - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasFDerivAt (fun w : E ↦ w - c) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const c
    have hnorm : HasFDerivAt (fun w : E ↦ ‖w - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
      have hc := (hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x hsub
      refine hc.congr_fderiv ?_
      ext v
      simp [two_smul]
    have hscaled : HasFDerivAt (fun w : E ↦ (2 : ℝ)⁻¹ • ‖w - c‖ ^ 2)
        ((2 : ℝ)⁻¹ • ((2 : ℝ) • innerSL ℝ (x - c))) x :=
      hnorm.const_smul (2 : ℝ)⁻¹
    have hfn : (fun w : E ↦ (2 : ℝ)⁻¹ • ‖w - c‖ ^ 2) = fun w : E ↦ ‖w - c‖ ^ 2 / 2 := by
      ext w; simp [smul_eq_mul, div_eq_inv_mul]
    have hlin : (2 : ℝ)⁻¹ • ((2 : ℝ) • innerSL ℝ (x - c)) = innerSL ℝ (x - c) := by
      ext v; simp
    rwa [hfn, hlin] at hscaled
  · rw [one_mul, sub_sub_sub_cancel_right]

private theorem strongConvexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn Set.univ (1 : ℝ) (fun w : E ↦ ‖w - c‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hid : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hid]
  have h1 : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
      a ^ 2 * ‖x - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫ + b ^ 2 * ‖y - c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ‖(x - c) - (y - c)‖ ^ 2 =
      ‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫ + ‖y - c‖ ^ 2 := norm_sub_sq_real (x - c) (y - c)
  have hsub : (x - c) - (y - c) = x - y := by abel
  rw [hsub] at h2
  have hsq_eq : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
      a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have ha_b : a ^ 2 + a * b = a := by nlinarith
    have hb_a : b ^ 2 + a * b = b := by nlinarith
    nlinarith
  simp only [smul_eq_mul]
  linarith

private theorem hasFDerivAt_real_quad (a b : ℝ) (x : ℝ) :
    HasFDerivAt (fun w : ℝ ↦ a * w ^ 2 + b * w) (innerSL ℝ (2 * a * x + b)) x := by
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun w : ℝ ↦ a * w ^ 2 + b * w) (a * (2 * x) + b * 1) x :=
    (hpow.const_mul a).add ((hasDerivAt_id x).const_mul b)
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  simp [RCLike.inner_apply, conj_trivial]
  ring

end Helpers

/-! ### Erratum 1: Heterogeneous local step counts invalidate Theorem 1 -/

section ErratumOne

/-- Counterexample demonstrating Erratum 1 (`fed_split.tex`, Section 3.2 & Appendix B):
with `E = ℝ`, `K = 2`, `D = ![1, 1]`, `I = ![1, 1]`, `L = μ = 1`, `η = 1 / 20`, `G = 2`,
`W₀ = -19 / 59`, and heterogeneous local steps `N = ![1, 2]` (`Nmax = 2`), every hypothesis of
Lemma 1 and Theorem 1 (except homogeneous `N_k`) holds, yet the Theorem 1 bound fails after
`τ = 1` round since `361 / 6962 > 665529 / 13924000`. -/
theorem erratum1_heterogeneous_steps_counterexample :
    let D : Fin 2 → ℝ := ![1, 1]
    let I : Fin 2 → ℝ := ![1, 1]
    let F : Fin 2 → ℝ → ℝ := fun k w ↦ if k = 0 then (w - 1) ^ 2 / 2 else (w + 1) ^ 2 / 2
    let gradF : Fin 2 → ℝ → ℝ := fun k w ↦ if k = 0 then w - 1 else w + 1
    let N : Fin 2 → ℕ := ![1, 2]
    let η : ℝ := 1 / 20
    let W₀ : Unit → ℝ := fun _ ↦ -19 / 59
    let ℙ : Measure Unit := Measure.dirac ()
    let ms : MeasureSpace Unit := MeasureSpace.mk ℙ
    (0 < totalData D ∧ (∀ k, 0 ≤ D k) ∧ (∀ k, 0 ≤ I k) ∧ (∀ k, I k ≤ 1) ∧
      (∀ k, TauCeti.HasLipschitzGrad 1 (F k) (gradF k)) ∧
      StrongConvexOn Set.univ 1 (globalLoss D F) ∧
      globalGrad D gradF 0 = 0 ∧
      @RoundIterGradSqBound (Fin 2) ℝ _ _ _ Unit ms ℙ D gradF I N η W₀ 0 2 2 ∧
      1 - 1 * η ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) 1) - globalLoss D F 0) ∂ℙ =
      361 / 6962 ∧
    (1 - 1 * η) ^ (2 * 1) * ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F 0) ∂ℙ +
        alphaAccum D I 1 η 2 1 2 1 = 665529 / 13924000 ∧
    (1 - 1 * η) ^ (2 * 1) * ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F 0) ∂ℙ +
        alphaAccum D I 1 η 2 1 2 1 <
      ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) 1) - globalLoss D F 0) ∂ℙ) := by
  intro D I F gradF N η W₀ ℙ ms
  have hDpos : 0 < totalData D := by
    rw [totalData_def, Fin.sum_univ_two]
    norm_num [D]
  have hDnn : ∀ k : Fin 2, 0 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hw0 : workerWeight D 0 = 1 / 2 := by
    rw [workerWeight_def, totalData_def, Fin.sum_univ_two]; norm_num [D]
  have hw1 : workerWeight D 1 = 1 / 2 := by
    rw [workerWeight_def, totalData_def, Fin.sum_univ_two]; norm_num [D]
  have hI0 : ∀ k : Fin 2, 0 ≤ I k := fun k ↦ by fin_cases k <;> norm_num [I]
  have hI1 : ∀ k : Fin 2, I k ≤ 1 := fun k ↦ by fin_cases k <;> norm_num [I]
  have hLip : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 1 (F k) (gradF k) := by
    intro k
    fin_cases k
    · simpa [F, gradF] using hasLipschitzGrad_half_norm_sub_sq (1 : ℝ)
    · simpa [F, gradF, sub_eq_add_neg] using hasLipschitzGrad_half_norm_sub_sq (-1 : ℝ)
  have hconv0 : StrongConvexOn Set.univ (1 : ℝ) (F 0) := by
    simpa [F] using strongConvexOn_half_norm_sub_sq (1 : ℝ)
  have hconv1 : StrongConvexOn Set.univ (1 : ℝ) (F 1) := by
    simpa [F, sub_eq_add_neg] using strongConvexOn_half_norm_sub_sq (-1 : ℝ)
  have hconv : StrongConvexOn Set.univ 1 (globalLoss D F) :=
    strongConvexOn_globalLoss_of_local hDnn hDpos fun k ↦ by
      fin_cases k
      · exact hconv0
      · exact hconv1
  have hgradStar : globalGrad D gradF 0 = 0 := by
    rw [globalGrad_def, Fin.sum_univ_two, hw0, hw1]
    simp [gradF]
  have hstep0_0 : nonSplitLocalStep (gradF 0) η (-19 / 59) 0 = -19 / 59 := rfl
  have hstep0_1 : nonSplitLocalStep (gradF 0) η (-19 / 59) 1 = -151 / 590 := by
    rw [nonSplitLocalStep_succ, nonSplitLocalStep_zero]
    simp [gradF, η, smul_eq_mul]; norm_num
  have hstep1_0 : nonSplitLocalStep (gradF 1) η (-19 / 59) 0 = -19 / 59 := rfl
  have hstep1_1 : nonSplitLocalStep (gradF 1) η (-19 / 59) 1 = -21 / 59 := by
    rw [nonSplitLocalStep_succ, nonSplitLocalStep_zero]
    simp [gradF, η, smul_eq_mul]; norm_num
  have hstep1_2 : nonSplitLocalStep (gradF 1) η (-19 / 59) 2 = -229 / 590 := by
    rw [nonSplitLocalStep_succ, hstep1_1]
    simp [gradF, η, smul_eq_mul]; norm_num
  have hG : @RoundIterGradSqBound (Fin 2) ℝ _ _ _ Unit ms ℙ D gradF I N η W₀ 0 2 2 := by
    intro m hm j
    have hint1 : Integrable (fun ω : Unit ↦ ‖gradF j (nonSplitLocalStep (gradF j) η
        (globalRoundSeq D gradF I N η (W₀ ω) 0) (min m (N j)))‖ ^ 2) ℙ := .of_finite
    have hint2 : Integrable (fun ω : Unit ↦ ‖gradF j (delayedPrev (gradF j) η
        (globalRoundSeq D gradF I N η (W₀ ω) 0) (min m (N j)))‖ ^ 2) ℙ := .of_finite
    refine ⟨hint1, hint2, ?_, ?_⟩
    · rw [integral_dirac]
      simp only [globalRoundSeq_zero, W₀]
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl <;> fin_cases j
      · norm_num [N, hstep0_0, gradF]
      · norm_num [N, hstep1_0, gradF]
      · norm_num [N, hstep0_1, gradF]
      · norm_num [N, hstep1_1, gradF]
    · rw [integral_dirac]
      simp only [globalRoundSeq_zero, W₀]
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl <;> fin_cases j
      · norm_num [N, delayedPrev_zero, gradF]
      · norm_num [N, delayedPrev_zero, gradF]
      · norm_num [N, delayedPrev_succ, delayedLocalStep_zero, gradF]
      · norm_num [N, delayedPrev_succ, delayedLocalStep_zero, gradF]
  have hρ : 1 - 1 * η ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [η]
  have hW1 : globalRoundSeq D gradF I N η (-19 / 59) 1 = -19 / 59 := by
    rw [globalRoundSeq_succ, globalRoundSeq_zero, Fin.sum_univ_two, hw0, hw1]
    simp only [I, N, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [hstep0_1, hstep1_2]
    norm_num
  have hloss_val : globalLoss D F (-19 / 59) - globalLoss D F 0 = 361 / 6962 := by
    rw [globalLoss_def, globalLoss_def, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
    simp [F]; norm_num
  have hlhs : ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) 1) -
      globalLoss D F 0) ∂ℙ = 361 / 6962 := by
    rw [integral_dirac]
    simp only [W₀, hW1, hloss_val]
  have hinit : ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F 0) ∂ℙ = 361 / 6962 := by
    rw [integral_dirac]
    simp only [W₀, hloss_val]
  have halpha : alphaAccum D I 1 η 2 1 2 1 = 1 / 1000 := by
    rw [alphaAccum_def, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [alphaStep_def, alphaStep_def, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
    simp [I, η]; norm_num
  have hrhs : (1 - 1 * η) ^ (2 * 1) * ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F 0) ∂ℙ +
      alphaAccum D I 1 η 2 1 2 1 = 665529 / 13924000 := by
    rw [hinit, halpha]
    norm_num [η]
  refine ⟨⟨hDpos, hDnn, hI0, hI1, hLip, hconv, hgradStar, hG, hρ⟩, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end ErratumOne

/-! ### Erratum 2: Global bounded gradients vs global strong convexity -/

section ErratumTwo

/-- Counterexample proving Erratum 2 (`fed_split.tex`, Section 3.1, Assumptions 2–4):
on any nontrivial real inner product space `E`, global `μ`-strong convexity (`μ > 0`) with a
global minimizer `wStar` is incompatible with a uniform second-moment bound `𝔼‖∇f(w)‖² ≤ G²`
over all `w : E`. -/
theorem erratum2_strongConvex_incompatible_with_global_grad_bound
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [MeasureSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : E → ℝ} {g : E → E} {μ : ℝ} (hμ : 0 < μ)
    (hconv : StrongConvexOn Set.univ μ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (wStar : E) (hmin : IsMinOn f Set.univ wStar) (G : ℝ) :
    ¬ ∀ w : E, ∫ _ω : Ω, ‖g w‖ ^ 2 ∂ℙ ≤ G ^ 2 := by
  intro hbd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (|G| + 1) / (μ * ‖v‖)
  let w : E := wStar + t • v
  have hw_bd : ∫ _ω : Ω, ‖g w‖ ^ 2 ∂ℙ ≤ G ^ 2 := hbd w
  rw [integral_const, probReal_univ, one_smul] at hw_bd
  have hpl := two_mul_strongConvex_sub_le_norm_grad_sq hconv hμ hd w wStar
  have hgrow := hconv.half_mul_norm_sub_sq_le_of_isMin hmin w
  have hnorm_w : ‖w - wStar‖ = (|G| + 1) / μ := by
    have ht_nn : 0 ≤ t := by positivity
    rw [show w - wStar = t • v by simp [w], norm_smul, Real.norm_of_nonneg ht_nn]
    dsimp only [t]
    field_simp [hμ.ne', hv_pos.ne']
  have hsq_grow : μ ^ 2 * ‖w - wStar‖ ^ 2 ≤ ‖g w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrow (by positivity : 0 ≤ 2 * μ)
    nlinarith
  rw [hnorm_w, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hμ.ne')] at hsq_grow
  have hgt : G ^ 2 < (|G| + 1) ^ 2 := by
    have habs : G ^ 2 = |G| ^ 2 := (sq_abs G).symm
    nlinarith [abs_nonneg G]
  linarith

end ErratumTwo

/-! ### Erratum 3: One-sided L-smoothness does not imply L-Lipschitz gradients -/

section ErratumThree

/-- Counterexample demonstrating Erratum 3 (`fed_split.tex`, Assumption 1 and Appendix B step (b)):
the one-sided quadratic upper bound `F_k(w₂) - F_k(w₁) ≤ ⟨∇F_k(w₁), w₂ - w₁⟩ + (L/2)‖w₂ - w₁‖²`
together with global `μ`-strong convexity of `F` does not imply `‖∇F_k(x) - ∇F_k(y)‖ ≤ L‖x - y‖`.
Here `K = 10`, `D_k = 1`, `L = 2`, `μ = 1`, `F₀(w) = -4 w²`, `F_k(w) = w²` (`k ≥ 1`), so
`F(w) = w² / 2`
is `1`-strongly convex and every `F_k` satisfies Assumption 1 with `L = 2`, yet
`¬ TauCeti.HasLipschitzGrad 2 (F 0) (gradF 0)`. -/
theorem erratum3_oneSided_smoothness_not_gradLipschitz :
    let D : Fin 10 → ℝ := fun _ ↦ 1
    let F : Fin 10 → ℝ → ℝ := fun k w ↦ if k = 0 then -4 * w ^ 2 else w ^ 2
    let gradF : Fin 10 → ℝ → ℝ := fun k w ↦ if k = 0 then -8 * w else 2 * w
    (0 < totalData D ∧ (∀ k, 0 ≤ D k)) ∧
    (∀ k : Fin 10, ∀ x : ℝ, HasFDerivAt (F k) (innerSL ℝ (gradF k x)) x) ∧
    (∀ k : Fin 10, ∀ w₁ w₂ : ℝ,
      F k w₂ - F k w₁ ≤ ⟪gradF k w₁, w₂ - w₁⟫ + (2 : ℝ) / 2 * ‖w₂ - w₁‖ ^ 2) ∧
    StrongConvexOn Set.univ 1 (globalLoss D F) ∧
    globalGrad D gradF 0 = 0 ∧
    ¬ TauCeti.HasLipschitzGrad 2 (F 0) (gradF 0) := by
  intro D F gradF
  have hDpos : 0 < totalData D := by
    rw [totalData_def, Finset.sum_const, Finset.card_fin]
    norm_num [D]
  have hDnn : ∀ k : Fin 10, 0 ≤ D k := fun _ ↦ zero_le_one
  have hwk : ∀ k : Fin 10, workerWeight D k = 1 / 10 := fun k ↦ by
    rw [workerWeight_def, totalData_def, Finset.sum_const, Finset.card_fin]
    norm_num [D]
  have hfd : ∀ k : Fin 10, ∀ x : ℝ, HasFDerivAt (F k) (innerSL ℝ (gradF k x)) x := by
    intro k x
    by_cases hk : k = 0
    · simp only [F, gradF, hk, ↓reduceIte]
      have h := hasFDerivAt_real_quad (-4) 0 x
      simp only [zero_mul, add_zero] at h
      rw [show (2 * (-4 : ℝ) * x : ℝ) = -8 * x by ring] at h
      exact h
    · simp only [F, gradF, hk, ↓reduceIte]
      simpa using hasFDerivAt_real_quad 1 0 x
  have h1sided : ∀ k : Fin 10, ∀ w₁ w₂ : ℝ,
      F k w₂ - F k w₁ ≤ ⟪gradF k w₁, w₂ - w₁⟫ + (2 : ℝ) / 2 * ‖w₂ - w₁‖ ^ 2 := by
    intro k w₁ w₂
    by_cases hk : k = 0
    · simp only [F, gradF, hk, ↓reduceIte, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (w₂ - w₁)]
    · simp only [F, gradF, hk, ↓reduceIte, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (w₂ - w₁)]
  have hloss_eq : globalLoss D F = fun w : ℝ ↦ ‖w‖ ^ 2 / 2 := by
    ext w
    rw [globalLoss_def]
    simp_rw [hwk]
    rw [Fin.sum_univ_succ]
    simp only [F, Fin.isValue, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hconv : StrongConvexOn Set.univ 1 (globalLoss D F) := by
    rw [hloss_eq]
    simpa only [sub_zero] using strongConvexOn_half_norm_sub_sq (0 : ℝ)
  have hgrad0 : globalGrad D gradF 0 = 0 := by
    rw [globalGrad_def]
    simp [gradF, smul_eq_mul]
  have hnot : ¬ TauCeti.HasLipschitzGrad 2 (F 0) (gradF 0) := by
    intro h
    have hlip := h.lipschitz 1 0
    simp only [gradF, ↓reduceIte, mul_one, mul_zero, sub_zero, Real.norm_eq_abs] at hlip
    norm_num at hlip
  exact ⟨⟨hDpos, hDnn⟩, hfd, h1sided, hconv, hgrad0, hnot⟩

end ErratumThree

/-! ### Erratum 4: Boundary contraction rate ρ = 0 and Section 3.3 round complexity -/

section ErratumFour

/-- Counterexample showing Erratum 4(1) (`fed_split.tex`, Theorem 1):
when `μ = L = 1` and `η = 1 / L = 1`, all Theorem 1 hypotheses hold yet `ρ = 1 - μ * η = 0`, which
does not lie in `(0, 1)`.
-/
theorem erratum4_boundary_rho_zero :
    let μ : ℝ := 1
    let L : ℝ := 1
    let η : ℝ := 1 / L
    0 < μ ∧ 0 < L ∧ 0 < η ∧ η ≤ 1 / L ∧ (1 - μ * η) ∉ Set.Ioo (0 : ℝ) 1 := by
  norm_num

/-- Counterexample showing Erratum 4(2) (`fed_split.tex`, Section 3.3, eqs. `(28)`–`(29)`):
for `K = 1, N₀ = 2, μ = 1/2, L = 1, η = 1/2, G = 1`, we have `α̂_∞ = 4 / 7`. For target accuracy
`ε = 1 / 2 < α̂_∞`, the Theorem 1 upper bound remains strictly above `ε` for every `τ ≥ 4` and every
initial expected suboptimality `Δ₀ ≥ 0`. -/
theorem erratum4_roundComplexity_infeasible_below_alphaInf :
    let D : Fin 1 → ℝ := ![1]
    let I : Fin 1 → ℝ := ![1]
    let μ : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    let G : ℝ := 1
    let L : ℝ := 1
    let Nmax : ℕ := 2
    let ε : ℝ := 1 / 2
    alphaInfiniteHorizon D I μ η G L Nmax = 4 / 7 ∧
    ε < alphaInfiniteHorizon D I μ η G L Nmax ∧
    ∀ (Δ₀ : ℝ) (_hΔ₀ : 0 ≤ Δ₀) (τ : ℕ), 4 ≤ τ →
      ε < (1 - μ * η) ^ (Nmax * τ) * Δ₀ + alphaAccum D I μ η G L Nmax τ := by
  intro D I μ η G L Nmax ε
  have hw0 : workerWeight D 0 = 1 := by
    rw [workerWeight_def, totalData_def, Fin.sum_univ_one]; norm_num [D]
  have hβ : ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStep D I η G L (Nmax - n) = 1 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [alphaStep_def, alphaStep_def, Fin.sum_univ_one, Fin.sum_univ_one, hw0]
    simp [I, η, G, L, μ, Nmax]; norm_num
  have hαInf : alphaInfiniteHorizon D I μ η G L Nmax = 4 / 7 := by
    rw [alphaInfiniteHorizon_def, hβ]
    norm_num [μ, η, Nmax]
  refine ⟨hαInf, by rw [hαInf]; norm_num [ε], ?_⟩
  intro Δ₀ hΔ₀ τ hτ
  have hgeom_sum : ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) =
      (16 / 7 : ℝ) * (1 - (9 / 16 : ℝ) ^ τ) := by
    have hpow : ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) =
        ∑ t ∈ Finset.range τ, (9 / 16 : ℝ) ^ t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_mul]
      norm_num [μ, η, Nmax]
    rw [hpow, geom_sum_eq (by norm_num) τ]
    ring
  have hαAcc : alphaAccum D I μ η G L Nmax τ = (4 / 7 : ℝ) * (1 - (9 / 16 : ℝ) ^ τ) := by
    rw [alphaAccum_def, ← Finset.sum_mul, hβ, hgeom_sum]
    ring
  have hpow_le : (9 / 16 : ℝ) ^ τ ≤ (9 / 16 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hτ
  have hpow_lt : (9 / 16 : ℝ) ^ 4 < 1 / 8 := by norm_num
  have hterm_nn : 0 ≤ (1 - μ * η) ^ (Nmax * τ) * Δ₀ :=
    mul_nonneg (pow_nonneg (by norm_num [μ, η]) _) hΔ₀
  have hpow_lt8 : (9 / 16 : ℝ) ^ τ < 1 / 8 := lt_of_le_of_lt hpow_le hpow_lt
  have h1 : (1 / 2 : ℝ) < alphaAccum D I μ η G L Nmax τ := by
    rw [hαAcc]
    calc (1 / 2 : ℝ) = (4 / 7 : ℝ) * (1 - 1 / 8) := by norm_num
      _ < (4 / 7 : ℝ) * (1 - (9 / 16 : ℝ) ^ τ) :=
        mul_lt_mul_of_pos_left (sub_lt_sub_left hpow_lt8 1) (by norm_num)
  dsimp only [ε]
  calc (1 / 2 : ℝ) = 0 + 1 / 2 := (zero_add _).symm
    _ < (1 - μ * η) ^ (Nmax * τ) * Δ₀ + alphaAccum D I μ η G L Nmax τ :=
      add_lt_add_of_le_of_lt hterm_nn h1

end ErratumFour

/-! ### Non-degenerate joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate joint witness for `theorem1_convergence_bound` on `E = EuclideanSpace ℝ (Fin 2)`
with stochastic initialization (`ℙ = 1/2 dirac true + 1/2 dirac false`, `W₀ true ≠ W₀ false`) and
a true hybrid split policy `I = ![1, 0]` (worker `0` non-splitting, worker `1` splitting). -/
theorem theorem1_nonvacuity_witness_euclid2 :
    let D : Fin 2 → ℝ := ![1, 3]
    let I : Fin 2 → ℝ := ![1, 0]
    let c₀ : EuclideanSpace ℝ (Fin 2) := toEuclidean2 ![3, 0]
    let c₁ : EuclideanSpace ℝ (Fin 2) := toEuclidean2 ![-1, 0]
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k w ↦ ‖w - (if k = 0 then c₀ else c₁)‖ ^ 2 / 2
    let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun k w ↦ w - (if k = 0 then c₀ else c₁)
    let N : Fin 2 → ℕ := ![2, 2]
    let η : ℝ := 1 / 4
    let W₀ : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun b ↦ if b then toEuclidean2 ![1, 1] else toEuclidean2 ![-1, -1]
    let ℙ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false
    let ms : MeasureSpace Bool := MeasureSpace.mk ℙ
    IsProbabilityMeasure ℙ ∧
    W₀ true ≠ W₀ false ∧
    I 0 = 1 ∧ I 1 = 0 ∧
    (0 < totalData D ∧ (∀ k, 0 ≤ D k) ∧ (∀ k, 0 ≤ I k) ∧ (∀ k, I k ≤ 1) ∧
      (∀ k, TauCeti.HasLipschitzGrad 1 (F k) (gradF k)) ∧
      StrongConvexOn Set.univ 1 (globalLoss D F) ∧
      globalGrad D gradF 0 = 0 ∧
      @RoundIterGradSqBound (Fin 2) (EuclideanSpace ℝ (Fin 2)) _ _ _ Bool ms ℙ
        D gradF I N η W₀ 0 2 5) ∧
    ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) 1) - globalLoss D F 0) ∂ℙ ≤
      (1 - 1 * η) ^ (2 * 1) * ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F 0) ∂ℙ +
        alphaAccum D I 1 η 5 1 2 1 := by
  intro D I c₀ c₁ F gradF N η W₀ ℙ ms
  have hProb : IsProbabilityMeasure ℙ := ⟨by
    simp only [ℙ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  have hW_ne : W₀ true ≠ W₀ false := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [W₀] at h0
    norm_num at h0
  have hDpos : 0 < totalData D := by
    rw [totalData_def, Fin.sum_univ_two]; norm_num [D]
  have hDnn : ∀ k : Fin 2, 0 ≤ D k := fun k ↦ by fin_cases k <;> norm_num [D]
  have hw0 : workerWeight D 0 = 1 / 4 := by
    rw [workerWeight_def, totalData_def, Fin.sum_univ_two]; norm_num [D]
  have hw1 : workerWeight D 1 = 3 / 4 := by
    rw [workerWeight_def, totalData_def, Fin.sum_univ_two]; norm_num [D]
  have hI0 : ∀ k : Fin 2, 0 ≤ I k := fun k ↦ by fin_cases k <;> norm_num [I]
  have hI1 : ∀ k : Fin 2, I k ≤ 1 := fun k ↦ by fin_cases k <;> norm_num [I]
  have hLip : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 1 (F k) (gradF k) := by
    intro k
    fin_cases k
    · simpa [F, gradF] using hasLipschitzGrad_half_norm_sub_sq c₀
    · simpa [F, gradF] using hasLipschitzGrad_half_norm_sub_sq c₁
  have hconv : StrongConvexOn Set.univ 1 (globalLoss D F) :=
    strongConvexOn_globalLoss_of_local hDnn hDpos fun k ↦ by
      fin_cases k
      · simpa [F] using strongConvexOn_half_norm_sub_sq c₀
      · simpa [F] using strongConvexOn_half_norm_sub_sq c₁
  have hgradStar : globalGrad D gradF 0 = 0 := by
    rw [globalGrad_def, Fin.sum_univ_two, hw0, hw1]
    ext i
    fin_cases i
    · simp [gradF, c₀, c₁]; norm_num
    · simp [gradF, c₀, c₁]
  have hW_norm : ∀ b : Bool, ‖W₀ b‖ ≤ 2 := by
    intro b
    have hsq : ‖W₀ b‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      cases b <;> simp [W₀] <;> norm_num
    nlinarith [norm_nonneg (W₀ b)]
  have hc0_norm : ‖c₀‖ = 3 := by
    have hsq : ‖c₀‖ ^ 2 = 9 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [c₀]; norm_num
    nlinarith [norm_nonneg c₀]
  have hc1_norm : ‖c₁‖ = 1 := by
    have hsq : ‖c₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [c₁]
    nlinarith [norm_nonneg c₁]
  have hcenter_norm : ∀ k : Fin 2, ‖if k = 0 then c₀ else c₁‖ ≤ 3 := by
    intro k; fin_cases k <;> simp [hc0_norm, hc1_norm]
  have hgrad_bd_init : ∀ (b : Bool) (k : Fin 2), ‖gradF k (W₀ b)‖ ≤ 5 := fun b k ↦ by
    dsimp only [gradF]
    linarith [norm_sub_le (W₀ b) (if k = 0 then c₀ else c₁), hW_norm b, hcenter_norm k]
  have hstep1_eq : ∀ (k : Fin 2) (w₀ : EuclideanSpace ℝ (Fin 2)),
      nonSplitLocalStep (gradF k) η w₀ 1 - (if k = 0 then c₀ else c₁) =
        (3 / 4 : ℝ) • (w₀ - (if k = 0 then c₀ else c₁)) := by
    intro k w₀
    rw [nonSplitLocalStep_succ, nonSplitLocalStep_zero]
    dsimp only [gradF, η]
    rw [sub_right_comm]
    nth_rw 1 [← one_smul ℝ (w₀ - (if k = 0 then c₀ else c₁))]
    rw [← sub_smul]
    norm_num
  have hG : @RoundIterGradSqBound (Fin 2) (EuclideanSpace ℝ (Fin 2)) _ _ _ Bool ms ℙ
      D gradF I N η W₀ 0 2 5 := by
    intro m hm j
    have hint1 : Integrable (fun ω : Bool ↦ ‖gradF j (nonSplitLocalStep (gradF j) η
        (globalRoundSeq D gradF I N η (W₀ ω) 0) (min m (N j)))‖ ^ 2) ℙ := .of_finite
    have hint2 : Integrable (fun ω : Bool ↦ ‖gradF j (delayedPrev (gradF j) η
        (globalRoundSeq D gradF I N η (W₀ ω) 0) (min m (N j)))‖ ^ 2) ℙ := .of_finite
    refine ⟨hint1, hint2, ?_, ?_⟩
    · have hpt : ∀ ω : Bool, ‖gradF j (nonSplitLocalStep (gradF j) η (W₀ ω) (min m (N j)))‖ ^ 2 ≤
          (5 : ℝ) ^ 2 := by
        intro ω
        have hm2 : m = 0 ∨ m = 1 := by omega
        rcases hm2 with rfl | rfl
        · rw [Nat.zero_min, nonSplitLocalStep_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd_init ω j) 2
        · have hmin1 : min 1 (N j) = 1 := by fin_cases j <;> simp [N]
          rw [hmin1]
          have hnorm1 : ‖gradF j (nonSplitLocalStep (gradF j) η (W₀ ω) 1)‖ ≤ 5 := by
            dsimp only [gradF]
            rw [hstep1_eq j (W₀ ω), norm_smul, Real.norm_of_nonneg (by norm_num)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
              (by simpa [gradF] using hgrad_bd_init ω j)
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      have hconst : ∫ _ω : Bool, (5 : ℝ) ^ 2 ∂ℙ = (5 : ℝ) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]
      calc ∫ ω : Bool, ‖gradF j (nonSplitLocalStep (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) 0) (min m (N j)))‖ ^ 2 ∂ℙ
          ≤ ∫ _ω : Bool, (5 : ℝ) ^ 2 ∂ℙ :=
              integral_mono hint1 (integrable_const _) fun ω ↦ by
                simpa only [globalRoundSeq_zero] using hpt ω
        _ = 5 ^ 2 := hconst
    · have hpt : ∀ ω : Bool, ‖gradF j (delayedPrev (gradF j) η (W₀ ω) (min m (N j)))‖ ^ 2 ≤
          (5 : ℝ) ^ 2 := by
        intro ω
        have hm2 : m = 0 ∨ m = 1 := by omega
        rcases hm2 with rfl | rfl
        · rw [Nat.zero_min, delayedPrev_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd_init ω j) 2
        · have hmin1 : min 1 (N j) = 1 := by fin_cases j <;> simp [N]
          rw [hmin1, delayedPrev_succ, delayedLocalStep_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd_init ω j) 2
      have hconst : ∫ _ω : Bool, (5 : ℝ) ^ 2 ∂ℙ = (5 : ℝ) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]
      calc ∫ ω : Bool, ‖gradF j (delayedPrev (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) 0) (min m (N j)))‖ ^ 2 ∂ℙ
          ≤ ∫ _ω : Bool, (5 : ℝ) ^ 2 ∂ℙ :=
              integral_mono hint2 (integrable_const _) fun ω ↦ by
                simpa only [globalRoundSeq_zero] using hpt ω
        _ = 5 ^ 2 := hconst
  have hthm := @theorem1_convergence_bound (Fin 2) (EuclideanSpace ℝ (Fin 2)) _ _ _ Bool ms ℙ
    hProb _ _ _ D I hDnn hDpos hI0 hI1 F gradF 1 1 hLip zero_lt_one hconv zero_lt_one
    N 2 (fun k ↦ by fin_cases k <;> rfl) η (by norm_num [η]) (by norm_num [η])
    W₀ Measurable.of_discrete (.of_finite) 0 hgradStar 1 5 fun t ht ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; exact hG
  refine ⟨hProb, hW_ne, rfl, rfl, ⟨hDpos, hDnn, hI0, hI1, hLip, hconv, hgradStar, hG⟩, hthm⟩

/-- Non-degenerate joint witness for Section 2 feasibility (`IsFeasiblePolicy`), Pareto dominance,
and strict hypervolume improvement (`hfslHypervolume_lt_singleton_of_dominates`) on a 2-worker,
4-layer HFSL network where every layer cost is positive and worker `1` offloads layer `2`. -/
theorem hfsl_feasible_and_hypervolume_witness :
    let layers : LayerCost :=
      { numLayers := 4
        forwardFlops := fun l ↦ if l = 2 then 10 else 1
        backwardFlops := fun l ↦ if l = 2 then 10 else 1
        forwardOutBits := fun _ ↦ 1
        backwardGradBits := fun _ ↦ 1
        paramBits := fun _ ↦ 1
        forwardFlops_nonneg := fun l ↦ by split_ifs <;> norm_num
        backwardFlops_nonneg := fun l ↦ by split_ifs <;> norm_num
        forwardOutBits_nonneg := fun _ ↦ zero_le_one
        backwardGradBits_nonneg := fun _ ↦ zero_le_one
        paramBits_nonneg := fun _ ↦ zero_le_one }
    let w : Fin 2 → WorkerCapabilities := fun k ↦
      { datasetSize := 2
        localEpochs := 1
        batchSize := 1
        flopsPerCycle := 1
        maxFreq := if k = 0 then 10 else 1
        capacitance := if k = 0 then 1 / 10000 else 1
        transmitPower := 1
        datasetSize_pos := by norm_num
        localEpochs_pos := by norm_num
        batchSize_pos := by norm_num
        flopsPerCycle_pos := zero_lt_one
        maxFreq_pos := by split_ifs <;> norm_num
        capacitance_nonneg := by split_ifs <;> norm_num
        transmitPower_pos := zero_lt_one }
    let ch : NetworkChannel (Fin 2) :=
      { maxEdgeFreq := 100
        edgeFlopsPerCycle := 1
        maxBandwidth := 2
        serverPower := 1
        noiseDensity := 1
        channelGain := fun _ _ ↦ 1
        maxEdgeFreq_pos := by norm_num
        edgeFlopsPerCycle_pos := zero_lt_one
        maxBandwidth_pos := by norm_num
        serverPower_pos := zero_lt_one
        noiseDensity_pos := zero_lt_one
        channelGain_pos := fun _ _ ↦ zero_lt_one }
    let φFL : SplitPolicy (Fin 2) :=
      { splitStart := ![2, 2], splitEnd := ![2, 2], edgeFreq := ![0, 0], bandwidth := ![1, 1] }
    let φHFSL : SplitPolicy (Fin 2) :=
      { splitStart := ![2, 1], splitEnd := ![2, 2], edgeFreq := ![0, 100], bandwidth := ![1, 1] }
    let hne : φFL ∉ ({φHFSL} : Finset (SplitPolicy (Fin 2))) := by
      simp only [Finset.mem_singleton]
      intro h
      have h1 := congrArg (fun φ ↦ φ.splitStart 1) h
      simp [φFL, φHFSL] at h1
    let P : Finset (SplitPolicy (Fin 2)) := Finset.cons φFL {φHFSL} hne
    let ref : Fin 2 → ℝ := ![70, 70]
    IsFeasiblePolicy layers ch φFL ∧
    IsFeasiblePolicy layers ch φHFSL ∧
    paretoDominates (hfslObjectives layers w ch 1) φHFSL φFL ∧
    hfslObjectives layers w ch 1 φHFSL ≤ ref ∧
    hfslObjectives layers w ch 1 φFL ≤ ref ∧
    hfslHypervolume {φFL} layers w ch 1 ref < hfslHypervolume P layers w ch 1 ref := by
  intro layers w ch φFL φHFSL hne P ref
  have hfeas_FL : IsFeasiblePolicy layers ch φFL := by
    rw [isFeasiblePolicy_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num [φFL, ch]
    · rw [Fin.sum_univ_two]; norm_num [φFL, ch]
    · intro k; fin_cases k <;> norm_num [φFL, layers]
    · intro k; fin_cases k <;> norm_num [φFL]
    · intro k hk
      rw [splitIndicator_eq_zero_iff] at hk
      fin_cases k <;> simp [φFL] at hk
    · intro k; fin_cases k <;> norm_num [φFL]
  have hfeas_HFSL : IsFeasiblePolicy layers ch φHFSL := by
    rw [isFeasiblePolicy_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      have h0 : splitIndicator φHFSL 0 = 1 := (splitIndicator_eq_one_iff _ _).mpr rfl
      have h1 : splitIndicator φHFSL 1 = 0 := (splitIndicator_eq_zero_iff _ _).mpr (by decide)
      rw [h0, h1]
      norm_num [φHFSL, ch]
    · rw [Fin.sum_univ_two]; norm_num [φHFSL, ch]
    · intro k; fin_cases k <;> norm_num [φHFSL, layers]
    · intro k; fin_cases k <;> norm_num [φHFSL]
    · intro k hk
      rw [splitIndicator_eq_zero_iff] at hk
      fin_cases k
      · simp [φHFSL] at hk
      · norm_num [φHFSL]
    · intro k; fin_cases k <;> norm_num [φHFSL]
  have hlog_gt : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog_gt
  have hinv_lo : (1000 / 694 : ℝ) < (Real.log 2)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hlog_pos]; linarith
  have hinv_hi : (Real.log 2)⁻¹ < 1000 / 693 := by
    rw [← one_div, div_lt_iff₀ hlog_pos]; linarith
  have hflops_all : layerSum (fun l ↦ layers.forwardFlops l + layers.backwardFlops l) 1 4 = 26 := by
    rw [layerSum_def]
    have h4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [h4]
    norm_num [layers]
  have hnsp0 : nonSplitMaxComputeTime layers (w 0) = 26 / 5 := by
    rw [nonSplitMaxComputeTime_def]; simp only [w, layers]; rw [hflops_all]; norm_num
  have hnsp1 : nonSplitMaxComputeTime layers (w 1) = 52 := by
    rw [nonSplitMaxComputeTime_def]; simp only [w, layers]; rw [hflops_all]; norm_num
  have hparD_FL : ∀ k : Fin 2, paramDownloadTime layers ch φFL 0 k = 4 / Real.log 2 := by
    intro k
    rw [paramDownloadTime_def, localParamBits_def, layerSum_def, layerSum_def, shannonRate_def]
    have hs1 : Finset.Icc 1 (φFL.splitStart k) = {1, 2} := by fin_cases k <;> decide
    have hs2 : Finset.Icc (φFL.splitEnd k + 1) layers.numLayers = {3, 4} := by
      fin_cases k <;> decide
    rw [hs1, hs2]
    fin_cases k <;> norm_num [layers, ch, φFL]
  have hparU_FL : ∀ k : Fin 2, paramUploadTime layers (w k) ch φFL 0 k = 4 / Real.log 2 := by
    intro k
    rw [paramUploadTime_def, localParamBits_def, layerSum_def, layerSum_def, shannonRate_def]
    have hs1 : Finset.Icc 1 (φFL.splitStart k) = {1, 2} := by fin_cases k <;> decide
    have hs2 : Finset.Icc (φFL.splitEnd k + 1) layers.numLayers = {3, 4} := by
      fin_cases k <;> decide
    rw [hs1, hs2]
    fin_cases k <;> norm_num [layers, w, ch, φFL]
  have hmax_FL : roundMaxTime layers w ch φFL 0 = 52 + 8 / Real.log 2 := by
    rw [roundMaxTime_def]
    have hI : ∀ k : Fin 2, splitIndicator φFL k = 1 := fun k ↦
      (splitIndicator_eq_one_iff _ _).mpr (by fin_cases k <;> rfl)
    have hval0 : (1 - splitIndicator φFL 0) * splitRoundTime layers (w 0) ch φFL 0 0 +
        splitIndicator φFL 0 * (nonSplitMaxComputeTime layers (w 0) +
          paramDownloadTime layers ch φFL 0 0 + paramUploadTime layers (w 0) ch φFL 0 0) =
        26 / 5 + 8 / Real.log 2 := by
      rw [hI 0, hnsp0, hparD_FL 0, hparU_FL 0]; ring
    have hval1 : (1 - splitIndicator φFL 1) * splitRoundTime layers (w 1) ch φFL 0 1 +
        splitIndicator φFL 1 * (nonSplitMaxComputeTime layers (w 1) +
          paramDownloadTime layers ch φFL 0 1 + paramUploadTime layers (w 1) ch φFL 0 1) =
        52 + 8 / Real.log 2 := by
      rw [hI 1, hnsp1, hparD_FL 1, hparU_FL 1]; ring
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      rcases hk with rfl | rfl
      · rw [hval0]; linarith
      · rw [hval1]
    · rw [← hval1]
      exact Finset.le_sup' (f := fun k : Fin 2 ↦
        (1 - splitIndicator φFL k) * splitRoundTime layers (w k) ch φFL 0 k +
          splitIndicator φFL k * (nonSplitMaxComputeTime layers (w k) +
            paramDownloadTime layers ch φFL 0 k + paramUploadTime layers (w k) ch φFL 0 k))
        (Finset.mem_univ (1 : Fin 2))
  have hFL_V1 : 63 < hfslObjectives layers w ch 1 φFL 0 ∧
      hfslObjectives layers w ch 1 φFL 0 ≤ 64 := by
    rw [hfslObjectives_zero, Finset.range_one, Finset.sum_singleton, hmax_FL, div_eq_mul_inv]
    constructor <;> linarith
  have hFL_V2 : 63 < hfslObjectives layers w ch 1 φFL 1 ∧
      hfslObjectives layers w ch 1 φFL 1 ≤ 64 := by
    rw [hfslObjectives_one, Finset.range_one, Finset.sum_singleton, roundTotalEnergy_def,
      Fin.sum_univ_two]
    have hI0 : splitIndicator φFL 0 = 1 := (splitIndicator_eq_one_iff _ _).mpr rfl
    have hI1 : splitIndicator φFL 1 = 1 := (splitIndicator_eq_one_iff _ _).mpr rfl
    simp only [hI0, hI1, sub_self, zero_mul, zero_add, one_mul]
    rw [nonSplitRoundEnergy_def, nonSplitRoundEnergy_def, nonSplitFreq_def, nonSplitFreq_def]
    rw [hmax_FL, hparD_FL 0, hparU_FL 0, hparD_FL 1, hparU_FL 1, hflops_all]
    simp only [w]
    have hdiff_eq : 52 + 8 / Real.log 2 - 4 / Real.log 2 - 4 / Real.log 2 = 52 := by ring
    rw [hdiff_eq]
    norm_num [div_eq_mul_inv]
    constructor <;> linarith
  have hparD_H0 : paramDownloadTime layers ch φHFSL 0 0 = 4 / Real.log 2 := by
    rw [paramDownloadTime_def, localParamBits_def, layerSum_def, layerSum_def, shannonRate_def]
    have hs1 : Finset.Icc 1 (φHFSL.splitStart 0) = {1, 2} := by decide
    have hs2 : Finset.Icc (φHFSL.splitEnd 0 + 1) layers.numLayers = {3, 4} := by decide
    rw [hs1, hs2]
    norm_num [layers, ch, φHFSL]
  have hparU_H0 : paramUploadTime layers (w 0) ch φHFSL 0 0 = 4 / Real.log 2 := by
    rw [paramUploadTime_def, localParamBits_def, layerSum_def, layerSum_def, shannonRate_def]
    have hs1 : Finset.Icc 1 (φHFSL.splitStart 0) = {1, 2} := by decide
    have hs2 : Finset.Icc (φHFSL.splitEnd 0 + 1) layers.numLayers = {3, 4} := by decide
    rw [hs1, hs2]
    norm_num [layers, w, ch, φHFSL]
  have hparD_H1 : paramDownloadTime layers ch φHFSL 0 1 = 3 / Real.log 2 := by
    rw [paramDownloadTime_def, localParamBits_def, layerSum_def, layerSum_def, shannonRate_def]
    have hs1 : Finset.Icc 1 (φHFSL.splitStart 1) = {1} := by decide
    have hs2 : Finset.Icc (φHFSL.splitEnd 1 + 1) layers.numLayers = {3, 4} := by decide
    rw [hs1, hs2]
    norm_num [layers, ch, φHFSL]
  have hparU_H1 : paramUploadTime layers (w 1) ch φHFSL 0 1 = 3 / Real.log 2 := by
    rw [paramUploadTime_def, localParamBits_def, layerSum_def, layerSum_def, shannonRate_def]
    have hs1 : Finset.Icc 1 (φHFSL.splitStart 1) = {1} := by decide
    have hs2 : Finset.Icc (φHFSL.splitEnd 1 + 1) layers.numLayers = {3, 4} := by decide
    rw [hs1, hs2]
    norm_num [layers, w, ch, φHFSL]
  have huf1 : uploadForwardTime layers (w 1) ch φHFSL 0 1 = 1 / Real.log 2 := by
    rw [uploadForwardTime_def, shannonRate_def]; norm_num [layers, w, ch, φHFSL]
  have hdf1 : downloadForwardTime layers (w 1) ch φHFSL 0 1 = 1 / Real.log 2 := by
    rw [downloadForwardTime_def, shannonRate_def]; norm_num [layers, w, ch, φHFSL]
  have hub1 : uploadBackwardTime layers (w 1) ch φHFSL 0 1 = 1 / Real.log 2 := by
    rw [uploadBackwardTime_def, shannonRate_def]; norm_num [layers, w, ch, φHFSL]
  have hdb1 : downloadBackwardTime layers (w 1) ch φHFSL 0 1 = 1 / Real.log 2 := by
    rw [downloadBackwardTime_def, shannonRate_def]; norm_num [layers, w, ch, φHFSL]
  have hef1 : edgeForwardTime layers (w 1) ch φHFSL 1 = 1 / 10 := by
    rw [edgeForwardTime_def, layerSum_def]
    have hs : Finset.Icc (φHFSL.splitStart 1 + 1) (φHFSL.splitEnd 1) = {2} := by decide
    rw [hs]; norm_num [w, layers, ch, φHFSL]
  have heb1 : edgeBackwardTime layers (w 1) ch φHFSL 1 = 1 / 10 := by
    rw [edgeBackwardTime_def, layerSum_def]
    have hs : Finset.Icc (φHFSL.splitStart 1 + 1) (φHFSL.splitEnd 1) = {2} := by decide
    rw [hs]; norm_num [w, layers, ch, φHFSL]
  have hfl_01 : stageLocalFlops layers (w 1) φHFSL 1 0 = 4 ∧
      stageLocalFlops layers (w 1) φHFSL 1 1 = 4 ∧
      stageLocalFlops layers (w 1) φHFSL 1 2 = 2 ∧
      stageLocalFlops layers (w 1) φHFSL 1 3 = 2 := by
    have hc : Finset.Icc (φHFSL.splitEnd 1 + 1) layers.numLayers = {3, 4} := by decide
    have ha : Finset.Icc 1 (φHFSL.splitStart 1) = {1} := by decide
    simp only [stageLocalFlops_def, layerSum_def, hc, ha, w, layers]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hec : ∀ s : Fin 4,
      stageEdgeCommTime layers (w 1) ch φHFSL 0 1 s = 2 / Real.log 2 + 1 / 10 := by
    intro s
    rw [stageEdgeCommTime_def, huf1, hdf1, hub1, hdb1, hef1, heb1]
    fin_cases s <;> norm_num <;> ring
  have hdur0 : stageDuration layers (w 1) ch φHFSL 0 1 0 = 4 := by
    rw [stageDuration_def, hec 0, hfl_01.1]
    simp only [w]; norm_num [div_eq_mul_inv]
    linarith
  have hdur1 : stageDuration layers (w 1) ch φHFSL 0 1 1 = 4 := by
    rw [stageDuration_def, hec 1, hfl_01.2.1]
    simp only [w]; norm_num [div_eq_mul_inv]
    linarith
  have hdur2 : stageDuration layers (w 1) ch φHFSL 0 1 2 = 2 / Real.log 2 + 1 / 10 := by
    rw [stageDuration_def, hec 2, hfl_01.2.2.1]
    simp only [w]; norm_num [div_eq_mul_inv]
    linarith
  have hdur3 : stageDuration layers (w 1) ch φHFSL 0 1 3 = 2 / Real.log 2 + 1 / 10 := by
    rw [stageDuration_def, hec 3, hfl_01.2.2.2]
    simp only [w]; norm_num [div_eq_mul_inv]
    linarith
  have hiter1 : localIterCount (w 1) = 2 := by
    rw [localIterCount_def]; norm_num [w]
  have hspT1 : splitRoundTime layers (w 1) ch φHFSL 0 1 = 82 / 10 + 10 / Real.log 2 := by
    rw [splitRoundTime_def, hiter1, Fin.sum_univ_four, hdur0, hdur1, hdur2, hdur3,
      hparD_H1, hparU_H1]
    ring
  have hmax_HFSL : roundMaxTime layers w ch φHFSL 0 = 82 / 10 + 10 / Real.log 2 := by
    rw [roundMaxTime_def]
    have hI0 : splitIndicator φHFSL 0 = 1 := (splitIndicator_eq_one_iff _ _).mpr rfl
    have hI1 : splitIndicator φHFSL 1 = 0 := (splitIndicator_eq_zero_iff _ _).mpr (by decide)
    have hval0 : (1 - splitIndicator φHFSL 0) * splitRoundTime layers (w 0) ch φHFSL 0 0 +
        splitIndicator φHFSL 0 * (nonSplitMaxComputeTime layers (w 0) +
          paramDownloadTime layers ch φHFSL 0 0 + paramUploadTime layers (w 0) ch φHFSL 0 0) =
        26 / 5 + 8 / Real.log 2 := by
      rw [hI0, hnsp0, hparD_H0, hparU_H0]; ring
    have hval1 : (1 - splitIndicator φHFSL 1) * splitRoundTime layers (w 1) ch φHFSL 0 1 +
        splitIndicator φHFSL 1 * (nonSplitMaxComputeTime layers (w 1) +
          paramDownloadTime layers ch φHFSL 0 1 + paramUploadTime layers (w 1) ch φHFSL 0 1) =
        82 / 10 + 10 / Real.log 2 := by
      rw [hI1, hspT1]; ring
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      rcases hk with rfl | rfl
      · rw [hval0]; simp_rw [div_eq_mul_inv]; linarith
      · rw [hval1]
    · rw [← hval1]
      exact Finset.le_sup' (f := fun k : Fin 2 ↦
        (1 - splitIndicator φHFSL k) * splitRoundTime layers (w k) ch φHFSL 0 k +
          splitIndicator φHFSL k * (nonSplitMaxComputeTime layers (w k) +
            paramDownloadTime layers ch φHFSL 0 k + paramUploadTime layers (w k) ch φHFSL 0 k))
        (Finset.mem_univ (1 : Fin 2))
  have hHFSL_V1 : hfslObjectives layers w ch 1 φHFSL 0 < 25 := by
    rw [hfslObjectives_zero, Finset.range_one, Finset.sum_singleton, hmax_HFSL]
    simp_rw [div_eq_mul_inv]
    linarith
  have hHFSL_V2 : hfslObjectives layers w ch 1 φHFSL 1 < 35 := by
    rw [hfslObjectives_one, Finset.range_one, Finset.sum_singleton, roundTotalEnergy_def,
      Fin.sum_univ_two]
    have hI0 : splitIndicator φHFSL 0 = 1 := (splitIndicator_eq_one_iff _ _).mpr rfl
    have hI1 : splitIndicator φHFSL 1 = 0 := (splitIndicator_eq_zero_iff _ _).mpr (by decide)
    simp only [hI0, hI1, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
    have hnspE0 : nonSplitRoundEnergy layers w ch φHFSL 0 0 < 7 := by
      rw [nonSplitRoundEnergy_def, nonSplitFreq_def, hmax_HFSL, hparD_H0, hparU_H0, hflops_all]
      simp only [w]
      have hwin_eq : 82 / 10 + 10 / Real.log 2 - 4 / Real.log 2 - 4 / Real.log 2 =
          82 / 10 + 2 / Real.log 2 := by ring
      rw [hwin_eq]
      have hwin_lo : (11 : ℝ) ≤ 82 / 10 + 2 / Real.log 2 := by
        simp_rw [div_eq_mul_inv]; linarith
      have hwin_hi : 82 / 10 + 2 / Real.log 2 ≤ 12 := by
        simp_rw [div_eq_mul_inv]; linarith
      have hfreq_le : ((52 : ℝ) / (82 / 10 + 2 / Real.log 2)) ^ 3 ≤ 125 := by
        have hpos_win : 0 < 82 / 10 + 2 / Real.log 2 := by linarith
        have hf_le : (52 : ℝ) / (82 / 10 + 2 / Real.log 2) ≤ 5 :=
          (div_le_iff₀ hpos_win).mpr (by linarith)
        have hf_nn : 0 ≤ (52 : ℝ) / (82 / 10 + 2 / Real.log 2) := by positivity
        exact (pow_le_pow_left₀ hf_nn hf_le 3).trans (by norm_num)
      have hcomp_bd : (1 / 10000 : ℝ) * ((52 : ℝ) / (82 / 10 + 2 / Real.log 2)) ^ 3 *
          (82 / 10 + 2 / Real.log 2) ≤ 1 := by
        nlinarith
      have hcomm_bd : (1 : ℝ) * (4 / Real.log 2) < 6 := by
        rw [one_mul]; simp_rw [div_eq_mul_inv]; linarith
      have hnum : (((1 * 2 : ℕ) : ℝ) * 26 / ((82 / 10 + 2 / Real.log 2) * 1)) =
          (52 : ℝ) / (82 / 10 + 2 / Real.log 2) := by norm_num
      simp only [↓reduceIte]
      rw [hnum]
      linarith
    have hspE1 : splitRoundEnergy layers (w 1) ch φHFSL 0 1 < 25 := by
      have hiter_real : ((localIterCount (w 1) : ℝ) / 2) = 1 := by rw [hiter1]; norm_num
      have htp : (w 1).transmitPower = 1 := by simp [w]
      rw [splitRoundEnergy_def, hiter_real, one_mul, Fin.sum_univ_four, hdur0, hdur1, hdur2, hdur3,
        huf1, hub1, hparU_H1, htp]
      have hf_bd : ∀ s : Fin 4,
          (w 1).capacitance * (stageFreq layers (w 1) ch φHFSL 0 1 s) ^ 3 ≤ 1 := by
        intro s
        have hle := (stageFreq_le_maxFreq layers (w 1) ch φHFSL 0 1 s).2
        have hnn := (stageFreq_le_maxFreq layers (w 1) ch φHFSL 0 1 s).1
        have hmx : (w 1).maxFreq = 1 := by simp [w]
        have hcp : (w 1).capacitance = 1 := by simp [w]
        rw [hmx] at hle
        rw [hcp, one_mul]
        exact pow_le_one₀ hnn hle
      have ht0 := mul_le_mul_of_nonneg_right (hf_bd 0) (by norm_num : (0 : ℝ) ≤ 4)
      have ht1 := mul_le_mul_of_nonneg_right (hf_bd 1) (by norm_num : (0 : ℝ) ≤ 4)
      have hdur_nn : 0 ≤ 2 / Real.log 2 + 1 / 10 := by positivity
      have ht2 := mul_le_mul_of_nonneg_right (hf_bd 2) hdur_nn
      have ht3 := mul_le_mul_of_nonneg_right (hf_bd 3) hdur_nn
      simp_rw [div_eq_mul_inv] at ht2 ht3 ⊢
      linarith [hinv_hi, ht0, ht1, ht2, ht3]
    linarith
  have hdom : paretoDominates (hfslObjectives layers w ch 1) φHFSL φFL := by
    rw [paretoDominates_def]
    exact ⟨⟨by linarith [hHFSL_V1, hFL_V1.1], by linarith [hHFSL_V2, hFL_V2.1]⟩,
      Or.inl (by linarith [hHFSL_V1, hFL_V1.1])⟩
  have href_HFSL : hfslObjectives layers w ch 1 φHFSL ≤ ref := by
    intro i; fin_cases i
    · change hfslObjectives layers w ch 1 φHFSL 0 ≤ 70; linarith [hHFSL_V1]
    · change hfslObjectives layers w ch 1 φHFSL 1 ≤ 70; linarith [hHFSL_V2]
  have href_FL : hfslObjectives layers w ch 1 φFL ≤ ref := by
    intro i; fin_cases i
    · change hfslObjectives layers w ch 1 φFL 0 ≤ 70; linarith [hFL_V1.2]
    · change hfslObjectives layers w ch 1 φFL 1 ≤ 70; linarith [hFL_V2.2]
  have href_lt : ∀ i : Fin 2, hfslObjectives layers w ch 1 φHFSL i < ref i := by
    intro i; fin_cases i
    · change hfslObjectives layers w ch 1 φHFSL 0 < 70; linarith [hHFSL_V1]
    · change hfslObjectives layers w ch 1 φHFSL 1 < 70; linarith [hHFSL_V2]
  have hhv := hfslHypervolume_lt_singleton_of_dominates (P := P)
    layers w ch 1 (by simp [P]) hdom href_lt href_FL
  exact ⟨hfeas_FL, hfeas_HFSL, hdom, href_HFSL, href_FL, hhv⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_02428
