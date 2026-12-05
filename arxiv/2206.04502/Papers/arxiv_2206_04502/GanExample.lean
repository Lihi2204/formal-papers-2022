module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianSecondMoment
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2206_04502.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Prod

/-!
# GAN Training Example and Over-Parametrized Linear Discriminator Capacity

Formalizes the GAN minimax example (`Metric.tex:46-64`, `\label{example:gan}`) and the
over-parametrized linear-discriminator empirical capacity lower bound
(`Comparison_GDA_GDMax.tex:98-117`, `\label{capacity_gan}`; `Appendix.tex:522-527`) from
Ozdaglar, Pattathil, Zhang, and Zhang, *What is a Good Metric to Study Generalization of Minimax
Learners?* (`arXiv:2206.04502v1`), under standard Lean axioms.

## Main declarations

* `ganObj`: GAN minimax objective `φ(D θ x) + φ(1 - D θ (G w y))`.
* `popRisk_ganObj_at_generator_le`, `popRisk_ganObj_at_generator_le_univ`,
  `ganPopRisk_at_generator`: at a matching generator `P_{G_{w^*}} = P_r`, concavity of `φ` bounds
  the population risk by `2 * φ(1 / 2)` with equality when a constant `1 / 2` discriminator lies
  in `Θ`.
* `ganEmpRisk_ge_half`, `ganEmpRisk_of_separated`, `bumpDiscr`, `ganEmpRisk_of_bumpDiscr`:
  empirical minimax lower bounds, piecewise-linear separating bump discriminator, and separation
  lower bound `2 * φ(1)`.
* `gan_separation_prob_of_pairwise`, `example_gan_min_gap_ge`: pairwise-to-uniform separation
  union bound over `closedBall wStar 0.5` and primal-min gap lower bound
  `E_S[inf_W r_S - inf_W r] ≥ (1 - δ) * (2 * φ(1) - 2 * φ(1 / 2))`.
* `linearDiscr`, `linearDiscrEmpBox`, `gan_pop_opt_linear_discr`,
  `gan_pop_opt_linear_discr_of_mem_Icc`: linear discriminator `⟪v, Φ x⟫ + b₀` and population
  optimality of `(0, 1 / 2)` (`‖(0, 1 / 2)‖ = 1 / 2`).
* `featureMatrix`, `appendFeatures`, `gan_linear_norm_sq_rhs`,
  `exists_linear_discr_mem_of_fullColumnRank`: feature matrix `Q_S`, interpolation norm lower bound
  `‖Q_S^T v‖_2 ≥ √(n / 2) ≥ √n / 2`, and full-rank solvability / empirical-maximizer interpolation.
* `lemma_capacity_gan`, `capacity_gan_empMaxSet_norm_ge`: high-probability `Ω(√n)` discriminator
  norm lower bound `‖v‖ ≥ √n / (48 * K)` with probability `≥ 1 - 2 * exp(-m)`.
* `not_fullColumnRank_of_lt_two_mul`, `exists_n_m_gt_not_fullColumnRank`: impossibility of full
  column rank `2n` when `m < 2n`, including `m > n` (`n = 2, m = 3`).

## Source correspondence

* `Metric.tex:46-64` (`\label{example:gan}`): `ganObj`, `ganPopRisk_at_generator`,
  `ganEmpRisk_ge_half`, `ganEmpRisk_of_separated`, `bumpDiscr`, `gan_separation_prob_of_pairwise`,
  `example_gan_min_gap_ge`.
* `Comparison_GDA_GDMax.tex:98-117` (`\label{capacity_gan}`): `linearDiscr`,
  `gan_pop_opt_linear_discr`, `lemma_capacity_gan`, `capacity_gan_empMaxSet_norm_ge`.
* `Appendix.tex:522-527`: `featureMatrix`, `gan_linear_norm_sq_rhs`,
  `exists_linear_discr_mem_of_fullColumnRank`, `lemma_capacity_gan`.

## Formalization notes

* `Metric.tex:54` specifies `φ(u) = -∞` for `u ≤ 0` while `Metric.tex:61` evaluates `φ(1)` and
  `φ(1 - 0)` and `Comparison_GDA_GDMax.tex:108` assumes `|φ'(λ)| ≤ L_φ` on `[0, 1]`; we formalize
  real-valued `φ : ℝ → ℝ` concave (and monotone on `[0, 1]`).
* `Metric.tex:62` writes `δ` without an explicit prior symbol after `1 - O(n^2 / e^d)` in
  `Metric.tex:59`; `example_gan_min_gap_ge` parameterizes directly by the separation-event
  failure probability `δ`, paired with `gan_separation_prob_of_pairwise`.
* `Comparison_GDA_GDMax.tex:113-114` (`\label{capacity_gan}`) writes `m > n` for full column rank
  of the `m × (2n)` matrix `Q_S` (and `G_w(y_i)` instead of `G_{w^*}(y_i)`); full column rank
  `2n` requires `m ≥ 2n` and fails for every `m < 2n`, including `n = 2, m = 3` where `m > n`
  (`not_fullColumnRank_of_lt_two_mul`, `exists_n_m_gt_not_fullColumnRank`).
* `Appendix.tex:525` writes covariance `I_m / √m` instead of `I_m / m` (cf.
  `Comparison_GDA_GDMax.tex:105`) and has a minus sign before `√n`; `lemma_capacity_gan` derives
  the `Ω(√n)` bound directly from directional `ψ_2`-norm `≤ K / √m` and `m ≥ 2n`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2206_04502

section GeneralGANExample

variable {Hw Hθ X Y : Type*}

/-- GAN minimax objective `f(w, θ; (x, y)) = φ(D θ x) + φ(1 - D θ (G w y))`. -/
def ganObj (D : Hθ → X → ℝ) (G : Hw → Y → X) (φ : ℝ → ℝ) (w : Hw) (θ : Hθ) (z : X × Y) : ℝ :=
  φ (D θ z.1) + φ (1 - D θ (G w z.2))

theorem ganObj_def (D : Hθ → X → ℝ) (G : Hw → Y → X) (φ : ℝ → ℝ) (w : Hw) (θ : Hθ)
    (z : X × Y) : ganObj D G φ w θ z = φ (D θ z.1) + φ (1 - D θ (G w z.2)) := by rfl

@[simp]
theorem ganObj_apply (D : Hθ → X → ℝ) (G : Hw → Y → X) (φ : ℝ → ℝ) (w : Hw) (θ : Hθ)
    (z : X × Y) : ganObj D G φ w θ z = φ (D θ z.1) + φ (1 - D θ (G w z.2)) := by rfl

private lemma concave_add_one_sub_le {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ)
    {t : ℝ} (ht : t ∈ s) (ht' : 1 - t ∈ s) :
    φ t + φ (1 - t) ≤ 2 * φ (1 / 2) := by
  have h := hφ.2 ht ht' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (1 - t) = 1 / 2 := by
    simp [smul_eq_mul]; ring
  rw [hmid, smul_eq_mul, smul_eq_mul] at h
  linarith

private lemma popRisk_ganObj_eq_of_map_eq [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ} {wStar : Hw} {θ : Hθ}
    (hpush : Measure.map (G wStar) P₀ = Pr) (hG : AEMeasurable (G wStar) P₀)
    (hInt₁ : Integrable (fun x ↦ φ (D θ x)) Pr)
    (hInt₂ : Integrable (fun x ↦ φ (1 - D θ x)) Pr) :
    popRisk (ganObj D G φ) (Pr.prod P₀) wStar θ =
      ∫ x, (φ (D θ x) + φ (1 - D θ x)) ∂Pr := by
  have hInt₂_map : Integrable (fun x ↦ φ (1 - D θ x)) (Measure.map (G wStar) P₀) :=
    hpush.symm ▸ hInt₂
  have hInt₂_P₀ : Integrable (fun y ↦ φ (1 - D θ (G wStar y))) P₀ :=
    hInt₂_map.comp_aemeasurable hG
  have h1_prod : Integrable (fun z : X × Y ↦ φ (D θ z.1)) (Pr.prod P₀) := hInt₁.comp_fst P₀
  have h2_prod : Integrable (fun z : X × Y ↦ φ (1 - D θ (G wStar z.2))) (Pr.prod P₀) :=
    hInt₂_P₀.comp_snd Pr
  rw [popRisk_def]
  simp_rw [ganObj_apply]
  rw [integral_add h1_prod h2_prod]
  have hf1 : ∫ z : X × Y, φ (D θ z.1) ∂(Pr.prod P₀) = ∫ x, φ (D θ x) ∂Pr := by
    rw [integral_prod _ h1_prod]
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hf2 : ∫ z : X × Y, φ (1 - D θ (G wStar z.2)) ∂(Pr.prod P₀) =
      ∫ x, φ (1 - D θ x) ∂Pr := by
    rw [integral_prod_symm _ h2_prod]
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [← integral_map hG hInt₂_map.aestronglyMeasurable, hpush]
  rw [hf1, hf2, ← integral_add hInt₁ hInt₂]

/-- When `G wStar` pushes `P₀` forward to `Pr`, `φ` is concave on `[0, 1]`, and `D θ` takes
values in `[0, 1]`, the population risk at `wStar` is at most `2 * φ (1 / 2)`. -/
theorem popRisk_ganObj_at_generator_le [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ} {wStar : Hw} {θ : Hθ}
    (hpush : Measure.map (G wStar) P₀ = Pr) (hG : AEMeasurable (G wStar) P₀)
    (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ) (hD : ∀ x, D θ x ∈ Set.Icc (0 : ℝ) 1)
    (hInt₁ : Integrable (fun x ↦ φ (D θ x)) Pr)
    (hInt₂ : Integrable (fun x ↦ φ (1 - D θ x)) Pr) :
    popRisk (ganObj D G φ) (Pr.prod P₀) wStar θ ≤ 2 * φ (1 / 2) := by
  rw [popRisk_ganObj_eq_of_map_eq hpush hG hInt₁ hInt₂]
  calc ∫ x, (φ (D θ x) + φ (1 - D θ x)) ∂Pr
      ≤ ∫ _ : X, (2 * φ (1 / 2)) ∂Pr := by
        refine integral_mono (hInt₁.add hInt₂) (integrable_const _) fun x ↦ ?_
        have hx := hD x
        have hx' : 1 - D θ x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact concave_add_one_sub_le hφ hx hx'
    _ = 2 * φ (1 / 2) := by simp [integral_const, probReal_univ]

/-- When `G wStar` pushes `P₀` forward to `Pr` and `φ` is concave on all of `ℝ`, the population
risk at `wStar` is at most `2 * φ (1 / 2)` for any discriminator `D θ`. -/
theorem popRisk_ganObj_at_generator_le_univ [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ} {wStar : Hw} {θ : Hθ}
    (hpush : Measure.map (G wStar) P₀ = Pr) (hG : AEMeasurable (G wStar) P₀)
    (hφ : ConcaveOn ℝ Set.univ φ)
    (hInt₁ : Integrable (fun x ↦ φ (D θ x)) Pr)
    (hInt₂ : Integrable (fun x ↦ φ (1 - D θ x)) Pr) :
    popRisk (ganObj D G φ) (Pr.prod P₀) wStar θ ≤ 2 * φ (1 / 2) := by
  rw [popRisk_ganObj_eq_of_map_eq hpush hG hInt₁ hInt₂]
  calc ∫ x, (φ (D θ x) + φ (1 - D θ x)) ∂Pr
      ≤ ∫ _ : X, (2 * φ (1 / 2)) ∂Pr :=
        integral_mono (hInt₁.add hInt₂) (integrable_const _) fun x ↦
          concave_add_one_sub_le hφ (mem_univ _) (mem_univ _)
    _ = 2 * φ (1 / 2) := by simp [integral_const, probReal_univ]

/-- A constant `1 / 2` discriminator achieves `popRisk = 2 * φ (1 / 2)` for every generator
`w`. -/
theorem popRisk_ganObj_const_half [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    (D : Hθ → X → ℝ) (G : Hw → Y → X) (φ : ℝ → ℝ) (w : Hw) {θ₀ : Hθ}
    (hθ₀ : ∀ x, D θ₀ x = 1 / 2) :
    popRisk (ganObj D G φ) (Pr.prod P₀) w θ₀ = 2 * φ (1 / 2) := by
  rw [popRisk_def]
  have hconst : (fun z : X × Y ↦ ganObj D G φ w θ₀ z) = fun _ ↦ 2 * φ (1 / 2) := by
    ext z; simp only [ganObj_apply, hθ₀]; ring
  rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Boundedness above of population `ganObj` risks over `[0, 1]`-valued discriminators when `φ`
is monotone on `[0, 1]`. -/
theorem bddAbove_popRisk_ganObj_of_monotoneOn [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ} {Θ : Set Hθ}
    (hφ : MonotoneOn φ (Set.Icc 0 1)) (hD : ∀ θ ∈ Θ, ∀ x, D θ x ∈ Set.Icc (0 : ℝ) 1)
    (w : Hw) :
    BddAbove ((fun θ ↦ popRisk (ganObj D G φ) (Pr.prod P₀) w θ) '' Θ) := by
  refine ⟨max (2 * φ 1) 0, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  dsimp only
  by_cases hint : Integrable (ganObj D G φ w θ) (Pr.prod P₀)
  · have hle : popRisk (ganObj D G φ) (Pr.prod P₀) w θ ≤ 2 * φ 1 := by
      rw [popRisk_def]
      calc ∫ z, ganObj D G φ w θ z ∂(Pr.prod P₀)
          ≤ ∫ _ : X × Y, (2 * φ 1) ∂(Pr.prod P₀) := by
            refine integral_mono hint (integrable_const _) fun z ↦ ?_
            have h1 := hD θ hθ z.1
            have h2 := hD θ hθ (G w z.2)
            have h2' : 1 - D θ (G w z.2) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by linarith [h2.2], by linarith [h2.1]⟩
            have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
            have ha := hφ h1 hone h1.2
            have hb := hφ h2' hone h2'.2
            simp only [ganObj_apply]; linarith
        _ = 2 * φ 1 := by simp [integral_const, probReal_univ]
    exact hle.trans (le_max_left _ _)
  · rw [popRisk_def, integral_undef hint]
    exact le_max_right _ _

/-- Boundedness below of `primalPopRisk` over `W` whenever `1 / 2 ∈ Θ` and every `w ∈ W` has
bounded-above population risks. -/
theorem bddBelow_primalPopRisk_ganObj_of_const_half [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    (D : Hθ → X → ℝ) (G : Hw → Y → X) (φ : ℝ → ℝ) {W : Set Hw} {Θ : Set Hθ} {θ₀ : Hθ}
    (hθ₀ : θ₀ ∈ Θ) (hval : ∀ x, D θ₀ x = 1 / 2)
    (hbdd : ∀ w ∈ W, BddAbove ((fun θ ↦ popRisk (ganObj D G φ) (Pr.prod P₀) w θ) '' Θ)) :
    BddBelow (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W) := by
  refine ⟨2 * φ (1 / 2), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [primalPopRisk_def, ← popRisk_ganObj_const_half (Pr := Pr) (P₀ := P₀) D G φ w hval]
  exact le_csSup (hbdd w hw) ⟨θ₀, hθ₀, rfl⟩

/-- At a matching generator `wStar` (`Measure.map (G wStar) P₀ = Pr`), every `θ ∈ Θ` satisfies
`popRisk ≤ 2 * φ (1 / 2)`, a constant `1 / 2` discriminator `θ₀ ∈ Θ` belongs to `popMaxSet` and
attains `primalPopRisk = 2 * φ (1 / 2)`, and hence `inf_W r ≤ 2 * φ (1 / 2)`. -/
theorem ganPopRisk_at_generator [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ} {W : Set Hw} {Θ : Set Hθ} {wStar : Hw}
    (hwStar : wStar ∈ W) (hpush : Measure.map (G wStar) P₀ = Pr)
    (hG : AEMeasurable (G wStar) P₀) (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ)
    (hD : ∀ θ ∈ Θ, ∀ x, D θ x ∈ Set.Icc (0 : ℝ) 1)
    (hInt : ∀ θ ∈ Θ, Integrable (fun x ↦ φ (D θ x)) Pr ∧ Integrable (fun x ↦ φ (1 - D θ x)) Pr)
    (hθ₀ : ∃ θ₀ ∈ Θ, ∀ x, D θ₀ x = 1 / 2)
    (hbdd : BddBelow (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W)) :
    (∀ θ ∈ Θ, popRisk (ganObj D G φ) (Pr.prod P₀) wStar θ ≤ 2 * φ (1 / 2)) ∧
      primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ wStar = 2 * φ (1 / 2) ∧
      (∃ θ₀ ∈ Θ, (∀ x, D θ₀ x = 1 / 2) ∧
        θ₀ ∈ popMaxSet (ganObj D G φ) (Pr.prod P₀) Θ wStar) ∧
      sInf (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W) ≤ 2 * φ (1 / 2) := by
  have hle : ∀ θ ∈ Θ, popRisk (ganObj D G φ) (Pr.prod P₀) wStar θ ≤ 2 * φ (1 / 2) :=
    fun θ hθ ↦ popRisk_ganObj_at_generator_le hpush hG hφ (hD θ hθ) (hInt θ hθ).1 (hInt θ hθ).2
  rcases hθ₀ with ⟨θ₀, hθ₀mem, hθ₀eq⟩
  have hval : popRisk (ganObj D G φ) (Pr.prod P₀) wStar θ₀ = 2 * φ (1 / 2) :=
    popRisk_ganObj_const_half D G φ wStar hθ₀eq
  have hmax : θ₀ ∈ popMaxSet (ganObj D G φ) (Pr.prod P₀) Θ wStar :=
    ⟨hθ₀mem, fun θ hθ ↦ (hle θ hθ).trans_eq hval.symm⟩
  have hprimal : primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ wStar = 2 * φ (1 / 2) :=
    (primalPopRisk_eq_of_mem_popMaxSet hmax).trans hval
  have hinf : sInf (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W) ≤ 2 * φ (1 / 2) :=
    (csInf_le hbdd ⟨wStar, hwStar, rfl⟩).trans_eq hprimal
  exact ⟨hle, hprimal, ⟨θ₀, hθ₀mem, hθ₀eq, hmax⟩, hinf⟩

/-- Empirical risk of a constant `1 / 2` discriminator equals `2 * φ (1 / 2)` whenever `1 ≤ n`. -/
theorem empRisk_ganObj_const_half (D : Hθ → X → ℝ) (G : Hw → Y → X) (φ : ℝ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (S : Fin n → X × Y) (w : Hw) {θ₀ : Hθ}
    (hθ₀ : ∀ x, D θ₀ x = 1 / 2) :
    empRisk (ganObj D G φ) S w θ₀ = 2 * φ (1 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empRisk_def]
  simp only [ganObj_apply, hθ₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']
  ring

/-- Boundedness above of empirical `ganObj` risks over `[0, 1]`-valued discriminators when `φ` is
monotone on `[0, 1]`. -/
theorem bddAbove_empRisk_ganObj_of_monotoneOn {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ}
    {Θ : Set Hθ} (hφ : MonotoneOn φ (Set.Icc 0 1))
    (hD : ∀ θ ∈ Θ, ∀ x, D θ x ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (S : Fin n → X × Y) (w : Hw) :
    BddAbove ((fun θ ↦ empRisk (ganObj D G φ) S w θ) '' Θ) := by
  refine ⟨max (2 * φ 1) 0, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [empRisk_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hle : empRisk (ganObj D G φ) S w θ ≤ 2 * φ 1 := by
      rw [empRisk_def]
      have hterm : ∀ i : Fin n, ganObj D G φ w θ (S i) ≤ 2 * φ 1 := fun i ↦ by
        have h1 := hD θ hθ (S i).1
        have h2 := hD θ hθ (G w (S i).2)
        have h2' : 1 - D θ (G w (S i).2) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [h2.2], by linarith [h2.1]⟩
        have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        have ha := hφ h1 hone h1.2
        have hb := hφ h2' hone h2'.2
        simp only [ganObj_apply]; linarith
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ganObj D G φ w θ (S i)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * φ 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
              (inv_nonneg.mpr hn_pos.le)
        _ = 2 * φ 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    exact hle.trans (le_max_left _ _)

/-- Whenever a constant `1 / 2` discriminator lies in `Θ` and `1 ≤ n`, `2 * φ (1 / 2)` bounds
`primalEmpRisk (ganObj D G φ) Θ S w` from below for every sample `S` and generator `w`. -/
theorem ganEmpRisk_ge_half {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ}
    {Θ : Set Hθ} {n : ℕ} (hn : 1 ≤ n) (hθ₀ : ∃ θ₀ ∈ Θ, ∀ x, D θ₀ x = 1 / 2)
    (S : Fin n → X × Y) (w : Hw)
    (hbdd : BddAbove ((fun θ ↦ empRisk (ganObj D G φ) S w θ) '' Θ)) :
    2 * φ (1 / 2) ≤ primalEmpRisk (ganObj D G φ) Θ S w := by
  rcases hθ₀ with ⟨θ₀, hθ₀mem, hθ₀eq⟩
  rw [primalEmpRisk_def, ← empRisk_ganObj_const_half D G φ hn S w hθ₀eq]
  exact le_csSup hbdd ⟨θ₀, hθ₀mem, rfl⟩

/-- If for each `w ∈ W` some discriminator `θ ∈ Θ` outputs `1` on all real samples `(S i).1` and
`0` on all generated samples `G w (S i).2`, then `primalEmpRisk ... w ≥ 2 * φ 1` for every
`w ∈ W`, and hence `inf_{w ∈ W} r_S(w) ≥ 2 * φ 1`. -/
theorem ganEmpRisk_of_separated {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {n : ℕ} (hn : 1 ≤ n) (hW : W.Nonempty) (S : Fin n → X × Y)
    (hsep : ∀ w ∈ W, ∃ θ ∈ Θ,
      (∀ i : Fin n, D θ (S i).1 = 1) ∧ (∀ i : Fin n, D θ (G w (S i).2) = 0))
    (hbdd : ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk (ganObj D G φ) S w θ) '' Θ)) :
    (∀ w ∈ W, 2 * φ 1 ≤ primalEmpRisk (ganObj D G φ) Θ S w) ∧
      2 * φ 1 ≤ sInf (primalEmpRisk (ganObj D G φ) Θ S '' W) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpoint : ∀ w ∈ W, 2 * φ 1 ≤ primalEmpRisk (ganObj D G φ) Θ S w := fun w hw ↦ by
    obtain ⟨θ, hθmem, h1, h0⟩ := hsep w hw
    have heval : empRisk (ganObj D G φ) S w θ = 2 * φ 1 := by
      rw [empRisk_def]
      simp only [ganObj_apply, h1, h0, sub_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
      ring
    rw [primalEmpRisk_def, ← heval]
    exact le_csSup (hbdd w hw) ⟨θ, hθmem, rfl⟩
  refine ⟨hpoint, le_csInf (Set.Nonempty.image _ hW) ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hpoint w hw

/-- Piecewise-linear bump discriminator `max 0 (min 1 (1 - infDist(x, range S₁) / r))`. -/
def bumpDiscr [PseudoMetricSpace X] {n : ℕ} (S₁ : Fin n → X) (r : ℝ) (x : X) : ℝ :=
  max 0 (min 1 (1 - Metric.infDist x (Set.range S₁) / r))

theorem bumpDiscr_def [PseudoMetricSpace X] {n : ℕ} (S₁ : Fin n → X) (r : ℝ) (x : X) :
    bumpDiscr S₁ r x = max 0 (min 1 (1 - Metric.infDist x (Set.range S₁) / r)) := by rfl

theorem bumpDiscr_mem_Icc [PseudoMetricSpace X] {n : ℕ} (S₁ : Fin n → X) (r : ℝ) (x : X) :
    bumpDiscr S₁ r x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bumpDiscr_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem bumpDiscr_apply_sample [PseudoMetricSpace X] {n : ℕ} (S₁ : Fin n → X) (r : ℝ)
    (i : Fin n) : bumpDiscr S₁ r (S₁ i) = 1 := by
  rw [bumpDiscr_def, Metric.infDist_zero_of_mem (Set.mem_range_self i)]
  norm_num

theorem bumpDiscr_apply_far [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n) (S₁ : Fin n → X)
    {r : ℝ} (hr : 0 < r) {x : X} (hfar : ∀ i : Fin n, r ≤ dist x (S₁ i)) :
    bumpDiscr S₁ r x = 0 := by
  have hne : (Set.range S₁).Nonempty := ⟨S₁ ⟨0, hn⟩, Set.mem_range_self _⟩
  have hinf : r ≤ Metric.infDist x (Set.range S₁) := by
    rw [Metric.le_infDist hne]
    rintro _ ⟨i, rfl⟩
    exact hfar i
  have hdiv : 1 ≤ Metric.infDist x (Set.range S₁) / r := (one_le_div hr).mpr hinf
  rw [bumpDiscr_def, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_max_zero_min_one_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hmin : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero, abs_nonneg]
    · rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (by linarith)]; linarith
    · exact le_rfl
  have hmax : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := fun u v ↦ by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv, sub_self, abs_zero, abs_nonneg]
    · exact le_rfl
    · rw [sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
  exact (hmax _ _).trans hmin

theorem lipschitzWith_bumpDiscr [PseudoMetricSpace X] {n : ℕ} (S₁ : Fin n → X) {r : ℝ}
    (hr : 0 < r) :
    LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ (bumpDiscr S₁ r) := by
  intro x y
  have hinf := Metric.lipschitz_infDist_pt (Set.range S₁) x y
  have hclamp : |bumpDiscr S₁ r x - bumpDiscr S₁ r y| ≤
      |Metric.infDist x (Set.range S₁) - Metric.infDist y (Set.range S₁)| / r := by
    rw [bumpDiscr_def, bumpDiscr_def]
    calc |max 0 (min 1 (1 - Metric.infDist x (Set.range S₁) / r)) -
            max 0 (min 1 (1 - Metric.infDist y (Set.range S₁) / r))|
        ≤ |(1 - Metric.infDist x (Set.range S₁) / r) -
            (1 - Metric.infDist y (Set.range S₁) / r)| := abs_max_zero_min_one_sub_le _ _
      _ = |Metric.infDist x (Set.range S₁) - Metric.infDist y (Set.range S₁)| / r := by
          rw [show (1 - Metric.infDist x (Set.range S₁) / r) -
              (1 - Metric.infDist y (Set.range S₁) / r) =
              -(Metric.infDist x (Set.range S₁) - Metric.infDist y (Set.range S₁)) / r by ring,
            abs_div, abs_neg, abs_of_pos hr]
  let c : ℝ≥0 := ⟨r⁻¹, inv_nonneg.mpr hr.le⟩
  change edist (bumpDiscr S₁ r x) (bumpDiscr S₁ r y) ≤ (c : ℝ≥0∞) * edist x y
  rw [edist_dist, Real.dist_eq]
  calc ENNReal.ofReal |bumpDiscr S₁ r x - bumpDiscr S₁ r y|
      ≤ ENNReal.ofReal
          (|Metric.infDist x (Set.range S₁) - Metric.infDist y (Set.range S₁)| / r) :=
        ENNReal.ofReal_le_ofReal hclamp
    _ = ENNReal.ofReal (c : ℝ) *
          edist (Metric.infDist x (Set.range S₁)) (Metric.infDist y (Set.range S₁)) := by
        rw [div_eq_inv_mul, mul_comm, ENNReal.ofReal_mul (abs_nonneg _),
          ← Real.dist_eq, ← edist_dist, mul_comm]
        rfl
    _ ≤ ENNReal.ofReal (c : ℝ) * ((1 : ℝ≥0) * edist x y) := by gcongr
    _ = (c : ℝ≥0∞) * edist x y := by
        rw [ENNReal.coe_one, one_mul, ENNReal.ofReal_coe_nnreal]

/-- Explicit realization of `ganEmpRisk_of_separated` using the continuous `[0, 1]`-valued
discriminator class and `bumpDiscr` at radius `0.6`. -/
theorem ganEmpRisk_of_bumpDiscr [PseudoMetricSpace X] {G : Hw → Y → X} {φ : ℝ → ℝ}
    {W : Set Hw} {n : ℕ} (hn : 1 ≤ n) (hW : W.Nonempty) (S : Fin n → X × Y)
    (hsep : ∀ w ∈ W, ∀ i j : Fin n, (0.6 : ℝ) < dist (S i).1 (G w (S j).2))
    (hφ : MonotoneOn φ (Set.Icc 0 1)) :
    2 * φ 1 ≤ sInf (primalEmpRisk (ganObj (fun f x ↦ f x) G φ)
      {f : X → ℝ | (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Continuous f} S '' W) := by
  let Θcont : Set (X → ℝ) := {f : X → ℝ | (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Continuous f}
  have hbdd : ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk (ganObj (fun f x ↦ f x) G φ) S w θ) '' Θcont) :=
    fun w _ ↦ bddAbove_empRisk_ganObj_of_monotoneOn hφ
      (fun (f : X → ℝ) (hf : f ∈ Θcont) x ↦ hf.1 x) S w
  refine (ganEmpRisk_of_separated hn hW S ?_ hbdd).2
  intro w hw
  let θ : X → ℝ := bumpDiscr (fun i ↦ (S i).1) (0.6 : ℝ)
  refine ⟨θ, ⟨bumpDiscr_mem_Icc _ _,
      (lipschitzWith_bumpDiscr _ (by norm_num)).continuous⟩, ?_, ?_⟩
  · exact fun i ↦ bumpDiscr_apply_sample _ _ i
  · intro j
    refine bumpDiscr_apply_far hn _ (by norm_num) fun i ↦ ?_
    rw [dist_comm]
    exact (hsep w hw i j).le

/-- Pairwise separation bound (`1 - n^2 q`) implying uniform separation over the generator ball
`closedBall wStar 0.5` when `G · y` is `1`-Lipschitz in `w`. -/
theorem gan_separation_prob_of_pairwise [PseudoMetricSpace Hw] [SeminormedAddCommGroup X]
    [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {μ : Measure (Fin n → X × Y)} [IsProbabilityMeasure μ]
    {G : Hw → Y → X} {wStar : Hw}
    (hLip : ∀ y : Y, LipschitzOnWith 1 (fun w ↦ G w y) (Metric.closedBall wStar (0.5 : ℝ)))
    {q : ℝ}
    (hq : ∀ i j : Fin n, μ.real {S : Fin n → X × Y | ‖(S i).1 - G wStar (S j).2‖ ≤ 1.6} ≤ q) :
    1 - (n : ℝ) ^ 2 * q ≤
      μ.real {S : Fin n → X × Y | ∀ w ∈ Metric.closedBall wStar (0.5 : ℝ),
        ∀ i j : Fin n, (0.6 : ℝ) < ‖(S i).1 - G w (S j).2‖} := by
  let GoodStar : Set (Fin n → X × Y) :=
    {S | ∀ i j : Fin n, (1.6 : ℝ) < ‖(S i).1 - G wStar (S j).2‖}
  let Good : Set (Fin n → X × Y) :=
    {S | ∀ w ∈ Metric.closedBall wStar (0.5 : ℝ),
      ∀ i j : Fin n, (0.6 : ℝ) < ‖(S i).1 - G w (S j).2‖}
  have hsub : GoodStar ⊆ Good := by
    intro S hS w hw i j
    have hw_dist : dist w wStar ≤ (0.5 : ℝ) := mem_closedBall.mp hw
    have hwStar_mem : wStar ∈ Metric.closedBall wStar (0.5 : ℝ) :=
      mem_closedBall_self (by norm_num)
    have hgw : ‖G w (S j).2 - G wStar (S j).2‖ ≤ (0.5 : ℝ) := by
      rw [← dist_eq_norm]
      exact ((hLip (S j).2).dist_le_mul w hw wStar hwStar_mem).trans (by
        simp only [NNReal.coe_one, one_mul]; exact hw_dist)
    have htri : ‖(S i).1 - G wStar (S j).2‖ ≤
        ‖(S i).1 - G w (S j).2‖ + ‖G w (S j).2 - G wStar (S j).2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [hS i j]
  have hcompl : GoodStarᶜ = ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      {S : Fin n → X × Y | ‖(S p.1).1 - G wStar (S p.2).2‖ ≤ 1.6} := by
    ext S
    simp only [GoodStar, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, Finset.mem_univ,
      mem_iUnion, exists_const, Prod.exists]
  have hbad : μ.real GoodStarᶜ ≤ (n : ℝ) ^ 2 * q := by
    rw [hcompl]
    calc μ.real (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          {S : Fin n → X × Y | ‖(S p.1).1 - G wStar (S p.2).2‖ ≤ 1.6})
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
            μ.real {S : Fin n → X × Y | ‖(S p.1).1 - G wStar (S p.2).2‖ ≤ 1.6} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)), q :=
          Finset.sum_le_sum fun p _ ↦ hq p.1 p.2
      _ = (n : ℝ) ^ 2 * q := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  have hunion : (1 : ℝ) ≤ μ.real GoodStar + μ.real GoodStarᶜ := by
    have h := measureReal_union_le (μ := μ) GoodStar GoodStarᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  have hgoodStar : 1 - (n : ℝ) ^ 2 * q ≤ μ.real GoodStar := by linarith
  exact hgoodStar.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Expected primal-min gap lower bound `E_S[inf_W r_S - inf_W r] ≥ (1 - δ) * (2 φ(1) - 2 φ(1/2))`
when separation holds on a null-measurable event `E` of probability at least `1 - δ`. -/
theorem example_gan_min_gap_ge [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {n : ℕ} (hn : 1 ≤ n) {μS : Measure (Fin n → X × Y)} [IsProbabilityMeasure μS]
    {D : Hθ → X → ℝ} {G : Hw → Y → X} {φ : ℝ → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {wStar : Hw}
    (hwStar : wStar ∈ W) (hpush : Measure.map (G wStar) P₀ = Pr)
    (hG : AEMeasurable (G wStar) P₀) (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ)
    (hφ_le : φ (1 / 2) ≤ φ 1)
    (hD : ∀ θ ∈ Θ, ∀ x, D θ x ∈ Set.Icc (0 : ℝ) 1)
    (hInt : ∀ θ ∈ Θ, Integrable (fun x ↦ φ (D θ x)) Pr ∧ Integrable (fun x ↦ φ (1 - D θ x)) Pr)
    (hθ₀ : ∃ θ₀ ∈ Θ, ∀ x, D θ₀ x = 1 / 2)
    (hbdd_pop : BddBelow (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W))
    (hbdd_emp : ∀ (S : Fin n → X × Y) (w : Hw), w ∈ W →
      BddAbove ((fun θ ↦ empRisk (ganObj D G φ) S w θ) '' Θ))
    (hInt_gap : Integrable
      (fun S ↦ sInf (primalEmpRisk (ganObj D G φ) Θ S '' W) -
        sInf (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W)) μS)
    {E : Set (Fin n → X × Y)} (hE : NullMeasurableSet E μS) {δ : ℝ} (hprob : 1 - δ ≤ μS.real E)
    (hsep : ∀ S ∈ E, ∀ w ∈ W, ∃ θ ∈ Θ,
      (∀ i : Fin n, D θ (S i).1 = 1) ∧ (∀ i : Fin n, D θ (G w (S i).2) = 0)) :
    (1 - δ) * (2 * φ 1 - 2 * φ (1 / 2)) ≤
      ∫ S, (sInf (primalEmpRisk (ganObj D G φ) Θ S '' W) -
        sInf (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W)) ∂μS := by
  have hpop : sInf (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W) ≤ 2 * φ (1 / 2) :=
    (ganPopRisk_at_generator hwStar hpush hG hφ hD hInt hθ₀ hbdd_pop).2.2.2
  have hW : W.Nonempty := ⟨wStar, hwStar⟩
  let g : (Fin n → X × Y) → ℝ := fun S ↦
    sInf (primalEmpRisk (ganObj D G φ) Θ S '' W) -
      sInf (primalPopRisk (ganObj D G φ) (Pr.prod P₀) Θ '' W)
  have hg_nn : ∀ S, 0 ≤ g S := fun S ↦ by
    have hemp : 2 * φ (1 / 2) ≤ sInf (primalEmpRisk (ganObj D G φ) Θ S '' W) := by
      refine le_csInf (Set.Nonempty.image _ hW) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ganEmpRisk_ge_half hn hθ₀ S w (hbdd_emp S w hw)
    dsimp only [g]; linarith
  have hg_sep : ∀ S ∈ E, 2 * φ 1 - 2 * φ (1 / 2) ≤ g S := fun S hS ↦ by
    have hemp := (ganEmpRisk_of_separated hn hW S (hsep S hS) (hbdd_emp S)).2
    dsimp only [g]; linarith
  have hc_nn : 0 ≤ 2 * φ 1 - 2 * φ (1 / 2) := by linarith
  calc (1 - δ) * (2 * φ 1 - 2 * φ (1 / 2))
      ≤ μS.real E * (2 * φ 1 - 2 * φ (1 / 2)) := mul_le_mul_of_nonneg_right hprob hc_nn
    _ = ∫ _ in E, (2 * φ 1 - 2 * φ (1 / 2)) ∂μS := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ S in E, g S ∂μS :=
        setIntegral_mono_ae_restrict (integrable_const _).integrableOn hInt_gap.integrableOn
          ((ae_restrict_iff'₀ hE).mpr (ae_of_all _ hg_sep))
    _ ≤ ∫ S, g S ∂μS := setIntegral_le_integral hInt_gap (ae_of_all _ hg_nn)

end GeneralGANExample

section LinearDiscriminatorCapacity

variable {X : Type*}

/-- Over-parametrized linear discriminator `D(x) = ⟪θ.1, Φ x⟫ + θ.2` from Section 4.3. -/
def linearDiscr {m : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin m) × ℝ) (x : X) : ℝ :=
  ⟪θ.1, Φ x⟫_ℝ + θ.2

theorem linearDiscr_def {m : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin m) × ℝ) (x : X) :
    linearDiscr Φ θ x = ⟪θ.1, Φ x⟫_ℝ + θ.2 := by rfl

@[simp]
theorem linearDiscr_apply {m : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin m) × ℝ) (x : X) :
    linearDiscr Φ θ x = ⟪θ.1, Φ x⟫_ℝ + θ.2 := by rfl

/-- Sample `[0, 1]`-box constraint on linear discriminators at generator `wStar`. -/
def linearDiscrEmpBox {Hw Y : Type*} {m n : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
    (G : Hw → Y → X) (wStar : Hw) (S : Fin n → X × Y) :
    Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  {θ | ∀ i : Fin n,
    linearDiscr Φ θ (S i).1 ∈ Set.Icc 0 1 ∧
      linearDiscr Φ θ (G wStar (S i).2) ∈ Set.Icc 0 1}

theorem mem_linearDiscrEmpBox_iff {Hw Y : Type*} {m n : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
    (G : Hw → Y → X) (wStar : Hw) (S : Fin n → X × Y)
    (θ : EuclideanSpace ℝ (Fin m) × ℝ) :
    θ ∈ linearDiscrEmpBox Φ G wStar S ↔
      ∀ i : Fin n, linearDiscr Φ θ (S i).1 ∈ Set.Icc 0 1 ∧
        linearDiscr Φ θ (G wStar (S i).2) ∈ Set.Icc 0 1 := Iff.rfl

/-- At `wStar` (`P_{G_{w^*}} = P_r`), the constant linear discriminator `θ^* = (0, 1 / 2)` has
norm `1 / 2` and maximizes `popRisk` whenever `φ` is concave on `ℝ`. -/
theorem gan_pop_opt_linear_discr {Hw Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {m : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m)) (G : Hw → Y → X) (φ : ℝ → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin m) × ℝ)} {wStar : Hw}
    (hpush : Measure.map (G wStar) P₀ = Pr) (hG : AEMeasurable (G wStar) P₀)
    (hφ : ConcaveOn ℝ Set.univ φ)
    (hmem : ((0 : EuclideanSpace ℝ (Fin m)), (1 / 2 : ℝ)) ∈ Θ)
    (hInt : ∀ θ ∈ Θ,
      Integrable (fun x ↦ φ (linearDiscr Φ θ x)) Pr ∧
        Integrable (fun x ↦ φ (1 - linearDiscr Φ θ x)) Pr) :
    let θ₀ : EuclideanSpace ℝ (Fin m) × ℝ := (0, 1 / 2)
    (∀ x, linearDiscr Φ θ₀ x = 1 / 2) ∧
      ‖θ₀‖ = 1 / 2 ∧
      Real.sqrt (‖θ₀.1‖ ^ 2 + θ₀.2 ^ 2) = 1 / 2 ∧
      θ₀ ∈ popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar ∧
      primalPopRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar = 2 * φ (1 / 2) ∧
      Metric.infDist 0 (popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar) ≤ 1 / 2 := by
  intro θ₀
  have hθ₀_eq : ∀ x, linearDiscr Φ θ₀ x = 1 / 2 := fun x ↦ by simp [θ₀]
  have hnorm_prod : ‖θ₀‖ = 1 / 2 := by simp [θ₀, Prod.norm_def]
  have hnorm_l2 : Real.sqrt (‖θ₀.1‖ ^ 2 + θ₀.2 ^ 2) = 1 / 2 := by simp [θ₀]
  have hle : ∀ θ ∈ Θ, popRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) wStar θ ≤ 2 * φ (1 / 2) :=
    fun θ hθ ↦ popRisk_ganObj_at_generator_le_univ hpush hG hφ (hInt θ hθ).1 (hInt θ hθ).2
  have hval : popRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) wStar θ₀ = 2 * φ (1 / 2) :=
    popRisk_ganObj_const_half (linearDiscr Φ) G φ wStar hθ₀_eq
  have hmax : θ₀ ∈ popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar :=
    ⟨hmem, fun θ hθ ↦ (hle θ hθ).trans_eq hval.symm⟩
  have hprimal : primalPopRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar = 2 * φ (1 / 2) :=
    (primalPopRisk_eq_of_mem_popMaxSet hmax).trans hval
  have hinf : Metric.infDist 0 (popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar) ≤
      1 / 2 := by
    calc Metric.infDist 0 (popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar)
        ≤ dist 0 θ₀ := Metric.infDist_le_dist_of_mem hmax
      _ = 1 / 2 := by rw [dist_zero_left, hnorm_prod]
  exact ⟨hθ₀_eq, hnorm_prod, hnorm_l2, hmax, hprimal, hinf⟩

/-- `[0, 1]`-range version of `gan_pop_opt_linear_discr` when `φ` is concave on `[0, 1]` and
`linearDiscr Φ θ x ∈ [0, 1]` for all `θ ∈ Θ`. -/
theorem gan_pop_opt_linear_discr_of_mem_Icc {Hw Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Pr : Measure X} [IsProbabilityMeasure Pr] {P₀ : Measure Y} [IsProbabilityMeasure P₀]
    {m : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m)) (G : Hw → Y → X) (φ : ℝ → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin m) × ℝ)} {wStar : Hw}
    (hpush : Measure.map (G wStar) P₀ = Pr) (hG : AEMeasurable (G wStar) P₀)
    (hφ : ConcaveOn ℝ (Set.Icc 0 1) φ)
    (hmem : ((0 : EuclideanSpace ℝ (Fin m)), (1 / 2 : ℝ)) ∈ Θ)
    (hD : ∀ θ ∈ Θ, ∀ x, linearDiscr Φ θ x ∈ Set.Icc (0 : ℝ) 1)
    (hInt : ∀ θ ∈ Θ,
      Integrable (fun x ↦ φ (linearDiscr Φ θ x)) Pr ∧
        Integrable (fun x ↦ φ (1 - linearDiscr Φ θ x)) Pr) :
    let θ₀ : EuclideanSpace ℝ (Fin m) × ℝ := (0, 1 / 2)
    θ₀ ∈ popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar ∧
      primalPopRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar = 2 * φ (1 / 2) ∧
      Metric.infDist 0 (popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar) ≤ 1 / 2 := by
  intro θ₀
  have hθ₀_eq : ∀ x, linearDiscr Φ θ₀ x = 1 / 2 := fun x ↦ by simp [θ₀]
  have hle : ∀ θ ∈ Θ, popRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) wStar θ ≤ 2 * φ (1 / 2) :=
    fun θ hθ ↦ popRisk_ganObj_at_generator_le hpush hG hφ (hD θ hθ) (hInt θ hθ).1 (hInt θ hθ).2
  have hval : popRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) wStar θ₀ = 2 * φ (1 / 2) :=
    popRisk_ganObj_const_half (linearDiscr Φ) G φ wStar hθ₀_eq
  have hmax : θ₀ ∈ popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar :=
    ⟨hmem, fun θ hθ ↦ (hle θ hθ).trans_eq hval.symm⟩
  have hprimal : primalPopRisk (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar = 2 * φ (1 / 2) :=
    (primalPopRisk_eq_of_mem_popMaxSet hmax).trans hval
  have hinf : Metric.infDist 0 (popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar) ≤
      1 / 2 := by
    calc Metric.infDist 0 (popMaxSet (ganObj (linearDiscr Φ) G φ) (Pr.prod P₀) Θ wStar)
        ≤ dist 0 θ₀ := Metric.infDist_le_dist_of_mem hmax
      _ = 1 / 2 := by simp [θ₀, dist_zero_left, Prod.norm_def]
  exact ⟨hmax, hprimal, hinf⟩

/-- The `m × (2n)` feature matrix `Q_S` whose `2n` columns are `X 0, ..., X (2n - 1)`. -/
def featureMatrix {m n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin (2 * n)) ℝ :=
  Matrix.of fun r c ↦ X c r

theorem featureMatrix_apply {m n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m) (c : Fin (2 * n)) :
    featureMatrix X r c = X c r := by rfl

/-- Concatenates `n` real-sample and `n` generated-sample feature vectors into `Fin (2 * n)`. -/
def appendFeatures {m n : ℕ} (Φ₁ Φ₂ : Fin n → EuclideanSpace ℝ (Fin m)) :
    Fin (2 * n) → EuclideanSpace ℝ (Fin m) :=
  fun k ↦ if hk : (k : ℕ) < n then Φ₁ ⟨k, hk⟩ else Φ₂ ⟨k - n, by omega⟩

@[simp]
theorem appendFeatures_first {m n : ℕ} (Φ₁ Φ₂ : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    appendFeatures Φ₁ Φ₂ ⟨i, by omega⟩ = Φ₁ i := by
  simp [appendFeatures, i.isLt]

@[simp]
theorem appendFeatures_second {m n : ℕ} (Φ₁ Φ₂ : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    appendFeatures Φ₁ Φ₂ ⟨n + i, by omega⟩ = Φ₂ i := by
  simp [appendFeatures]

private lemma featureMatrix_transpose_mulVec {m n : ℕ}
    (X : Fin (2 * n) → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m))
    (c : Fin (2 * n)) :
    ((featureMatrix X)ᵀ *ᵥ v.ofLp) c = ⟪v, X c⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, featureMatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin (2 * n) → α) :
    ∑ k : Fin (2 * n), f k =
      ∑ i : Fin n, f ⟨i, by omega⟩ + ∑ i : Fin n, f ⟨n + i, by omega⟩ := by
  have h := Fintype.sum_equiv (finCongr (two_mul n))
    (fun k : Fin (2 * n) ↦ f k)
    (fun k : Fin (n + n) ↦ f (k.cast (two_mul n).symm)) (fun _ ↦ rfl)
  rw [h, Fin.sum_univ_add]
  congr 1

/-- Algebraic RHS norm bound (`Appendix.tex:523`): any `(v, b₀)` interpolating `1` on the first
`n` samples and `0` on the last `n` samples satisfies
`∑ k, ⟪v, X k⟫^2 = n * ((1 - b₀)^2 + b₀^2) ≥ n / 2` and hence
`√n / 2 ≤ √(n / 2) ≤ ‖Q_S^T v‖_2`. -/
theorem gan_linear_norm_sq_rhs {m n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (b₀ : ℝ)
    (h1 : ∀ i : Fin n, ⟪v, X ⟨i, by omega⟩⟫_ℝ + b₀ = 1)
    (h0 : ∀ i : Fin n, ⟪v, X ⟨n + i, by omega⟩⟫_ℝ + b₀ = 0) :
    ∑ k : Fin (2 * n), ⟪v, X k⟫_ℝ ^ 2 = (n : ℝ) * ((1 - b₀) ^ 2 + b₀ ^ 2) ∧
      (n : ℝ) / 2 ≤ ∑ k : Fin (2 * n), ⟪v, X k⟫_ℝ ^ 2 ∧
      (n : ℝ) / 2 ≤ ‖WithLp.toLp 2 ((featureMatrix X)ᵀ *ᵥ v.ofLp)‖ ^ 2 ∧
      Real.sqrt n / 2 ≤ Real.sqrt ((n : ℝ) / 2) ∧
      Real.sqrt ((n : ℝ) / 2) ≤ ‖WithLp.toLp 2 ((featureMatrix X)ᵀ *ᵥ v.ofLp)‖ := by
  have hsum : ∑ k : Fin (2 * n), ⟪v, X k⟫_ℝ ^ 2 = (n : ℝ) * ((1 - b₀) ^ 2 + b₀ ^ 2) := by
    rw [sum_fin_two_mul]
    have hs1 : ∑ i : Fin n, ⟪v, X ⟨i, by omega⟩⟫_ℝ ^ 2 = (n : ℝ) * (1 - b₀) ^ 2 := by
      have hpt : ∀ i : Fin n, ⟪v, X ⟨i, by omega⟩⟫_ℝ ^ 2 = (1 - b₀) ^ 2 := fun i ↦ by
        rw [show ⟪v, X ⟨i, by omega⟩⟫_ℝ = 1 - b₀ by linarith [h1 i]]
      simp [Finset.sum_congr rfl fun i _ ↦ hpt i]
    have hs0 : ∑ i : Fin n, ⟪v, X ⟨n + i, by omega⟩⟫_ℝ ^ 2 = (n : ℝ) * b₀ ^ 2 := by
      have hpt : ∀ i : Fin n, ⟪v, X ⟨n + i, by omega⟩⟫_ℝ ^ 2 = b₀ ^ 2 := fun i ↦ by
        rw [show ⟪v, X ⟨n + i, by omega⟩⟫_ℝ = -b₀ by linarith [h0 i], neg_sq]
      simp [Finset.sum_congr rfl fun i _ ↦ hpt i]
    rw [hs1, hs0]; ring
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) * ((1 - b₀) ^ 2 + b₀ ^ 2) := by
    have hq : 1 / 2 ≤ (1 - b₀) ^ 2 + b₀ ^ 2 := by nlinarith [sq_nonneg (b₀ - 1 / 2)]
    calc (n : ℝ) / 2 = (n : ℝ) * (1 / 2) := by ring
      _ ≤ (n : ℝ) * ((1 - b₀) ^ 2 + b₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)
  have hnorm_sq : ‖WithLp.toLp 2 ((featureMatrix X)ᵀ *ᵥ v.ofLp)‖ ^ 2 =
      ∑ k : Fin (2 * n), ⟪v, X k⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, featureMatrix_transpose_mulVec]
  have hle_sum : (n : ℝ) / 2 ≤ ∑ k : Fin (2 * n), ⟪v, X k⟫_ℝ ^ 2 := hsum ▸ hhalf
  have hle_norm_sq : (n : ℝ) / 2 ≤ ‖WithLp.toLp 2 ((featureMatrix X)ᵀ *ᵥ v.ofLp)‖ ^ 2 :=
    hnorm_sq ▸ hle_sum
  have hsqrt_div : Real.sqrt n / 2 ≤ Real.sqrt ((n : ℝ) / 2) := by
    rw [← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg n) (by norm_num))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsqrt_norm : Real.sqrt ((n : ℝ) / 2) ≤
      ‖WithLp.toLp 2 ((featureMatrix X)ᵀ *ᵥ v.ofLp)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hle_norm_sq
  exact ⟨hsum, hle_sum, hle_norm_sq, hsqrt_div, hsqrt_norm⟩

/-- Full column rank (`LinearIndependent ℝ cols`) gives an exact interpolating linear
discriminator `(v, 1 / 2)` (`Appendix.tex:523`), and when `φ` attains a strict maximum on
`[0, 1]` at `1`, every constrained `[0, 1]`-box empirical maximizer satisfies the same
interpolation equations. -/
theorem exists_linear_discr_mem_of_fullColumnRank {Hw Y : Type*} {m n : ℕ} (hn : 1 ≤ n)
    (Φ : X → EuclideanSpace ℝ (Fin m)) (G : Hw → Y → X) (φ : ℝ → ℝ)
    (wStar : Hw) (S : Fin n → X × Y)
    (hli : LinearIndependent ℝ (appendFeatures (fun i ↦ Φ (S i).1)
      (fun i ↦ Φ (G wStar (S i).2)))) :
    (∃ v : EuclideanSpace ℝ (Fin m),
      (∀ i : Fin n, linearDiscr Φ (v, 1 / 2) (S i).1 = 1) ∧
      (∀ i : Fin n, linearDiscr Φ (v, 1 / 2) (G wStar (S i).2) = 0) ∧
      (v, (1 / 2 : ℝ)) ∈ linearDiscrEmpBox Φ G wStar S) ∧
    ((∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ 1 → φ u < φ 1) →
      ∀ (Θ : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
        (∀ θ ∈ Θ, ∀ i : Fin n,
          linearDiscr Φ θ (S i).1 ∈ Set.Icc (0 : ℝ) 1 ∧
            linearDiscr Φ θ (G wStar (S i).2) ∈ Set.Icc (0 : ℝ) 1) →
        (∃ θs ∈ Θ,
          (∀ i : Fin n, linearDiscr Φ θs (S i).1 = 1) ∧
          (∀ i : Fin n, linearDiscr Φ θs (G wStar (S i).2) = 0)) →
        ∀ θ ∈ empMaxSet (ganObj (linearDiscr Φ) G φ) Θ S wStar,
          (∀ i : Fin n, ⟪θ.1, Φ (S i).1⟫_ℝ + θ.2 = 1) ∧
          (∀ i : Fin n, ⟪θ.1, Φ (G wStar (S i).2)⟫_ℝ + θ.2 = 0)) := by
  let cols := appendFeatures (fun i ↦ Φ (S i).1) (fun i ↦ Φ (G wStar (S i).2))
  have hli_row : LinearIndependent ℝ (featureMatrix cols)ᵀ.row := by
    have heq : (featureMatrix cols)ᵀ.row =
        fun c ↦ (EuclideanSpace.equiv (Fin m) ℝ) (cols c) := by
      ext c r; rfl
    rw [heq]
    exact (((EuclideanSpace.equiv (Fin m) ℝ).toLinearMap).linearIndependent_iff
      (EuclideanSpace.equiv (Fin m) ℝ).ker).mpr hli
  have hsurj := hli_row.mulVec_surjective
  obtain ⟨v₀, hv₀⟩ := hsurj (fun c : Fin (2 * n) ↦
    if (c : ℕ) < n then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v₀
  have hv1 : ∀ i : Fin n, linearDiscr Φ (v, 1 / 2) (S i).1 = 1 := fun i ↦ by
    have hc := congrFun hv₀ ⟨i, by omega⟩
    rw [featureMatrix_transpose_mulVec] at hc
    simp only [cols, appendFeatures_first, i.isLt, ↓reduceIte] at hc
    simp only [linearDiscr_apply]
    linarith
  have hv0 : ∀ i : Fin n, linearDiscr Φ (v, 1 / 2) (G wStar (S i).2) = 0 := fun i ↦ by
    have hc := congrFun hv₀ ⟨n + i, by omega⟩
    rw [featureMatrix_transpose_mulVec] at hc
    simp only [cols, appendFeatures_second,
      show ¬ (n + (i : ℕ) < n) by omega, ↓reduceIte] at hc
    simp only [linearDiscr_apply]
    linarith
  have hvbox : (v, (1 / 2 : ℝ)) ∈ linearDiscrEmpBox Φ G wStar S := fun i ↦ by
    rw [hv1 i, hv0 i]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨⟨v, hv1, hv0, hvbox⟩, fun hstrict Θ hΘ_sub ⟨θs, hθs_mem, hθs1, hθs0⟩ θ hθ_max ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hθs_eval : empRisk (ganObj (linearDiscr Φ) G φ) S wStar θs = 2 * φ 1 := by
    rw [empRisk_def]
    simp only [ganObj_apply, hθs1, hθs0, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  have hge : 2 * φ 1 ≤ empRisk (ganObj (linearDiscr Φ) G φ) S wStar θ :=
    hθs_eval ▸ hθ_max.2 hθs_mem
  have hbox := hΘ_sub θ hθ_max.1
  have hle_φ : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u ≤ φ 1 := fun u hu ↦ by
    by_cases hu1 : u = 1
    · rw [hu1]
    · exact (hstrict u hu hu1).le
  have hterm_nonneg : ∀ i : Fin n,
      0 ≤ (φ 1 - φ (linearDiscr Φ θ (S i).1)) +
        (φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2))) := fun i ↦ by
    have h2 := (hbox i).2
    have ha := hle_φ (linearDiscr Φ θ (S i).1) (hbox i).1
    have hb := hle_φ (1 - linearDiscr Φ θ (G wStar (S i).2))
      ⟨by linarith [h2.2], by linarith [h2.1]⟩
    linarith
  have hsum_nonpos :
      ∑ i : Fin n, ((φ 1 - φ (linearDiscr Φ θ (S i).1)) +
        (φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2)))) ≤ 0 := by
    have hmul : 2 * (n : ℝ) * φ 1 ≤ ∑ i : Fin n,
        (φ (linearDiscr Φ θ (S i).1) + φ (1 - linearDiscr Φ θ (G wStar (S i).2))) := by
      rw [empRisk_def] at hge
      have hmul' := mul_le_mul_of_nonneg_left hge hn_pos.le
      have hleft : (n : ℝ) * (2 * φ 1) = 2 * (n : ℝ) * φ 1 := by ring
      have hright : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ganObj (linearDiscr Φ) G φ wStar θ (S i)) =
          ∑ i : Fin n, (φ (linearDiscr Φ θ (S i).1) +
            φ (1 - linearDiscr Φ θ (G wStar (S i).2))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        simp only [ganObj_apply]
      linarith
    have hsum_split :
        ∑ i : Fin n, ((φ 1 - φ (linearDiscr Φ θ (S i).1)) +
          (φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2)))) =
        2 * (n : ℝ) * φ 1 - ∑ i : Fin n,
          (φ (linearDiscr Φ θ (S i).1) + φ (1 - linearDiscr Φ θ (G wStar (S i).2))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hsum_zero :
      ∑ i : Fin n, ((φ 1 - φ (linearDiscr Φ θ (S i).1)) +
        (φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2)))) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i] at hsum_zero
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := hsum_zero i (Finset.mem_univ i)
    have h2 := (hbox i).2
    have ha_nn : 0 ≤ φ 1 - φ (linearDiscr Φ θ (S i).1) :=
      sub_nonneg.mpr (hle_φ _ (hbox i).1)
    have hb_nn : 0 ≤ φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2)) :=
      sub_nonneg.mpr (hle_φ _ ⟨by linarith [h2.2], by linarith [h2.1]⟩)
    have ha0 : φ 1 - φ (linearDiscr Φ θ (S i).1) = 0 :=
      (add_eq_zero_iff_of_nonneg ha_nn hb_nn).mp hi |>.1
    by_contra hne
    have hlt := hstrict _ (hbox i).1 hne
    linarith
  · have hi := hsum_zero i (Finset.mem_univ i)
    have h2 := (hbox i).2
    have ha_nn : 0 ≤ φ 1 - φ (linearDiscr Φ θ (S i).1) :=
      sub_nonneg.mpr (hle_φ _ (hbox i).1)
    have hb_nn : 0 ≤ φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2)) :=
      sub_nonneg.mpr (hle_φ _ ⟨by linarith [h2.2], by linarith [h2.1]⟩)
    have hb0 : φ 1 - φ (1 - linearDiscr Φ θ (G wStar (S i).2)) = 0 :=
      (add_eq_zero_iff_of_nonneg ha_nn hb_nn).mp hi |>.2
    have h1eq : 1 - linearDiscr Φ θ (G wStar (S i).2) = 1 := by
      by_contra hne
      have hlt := hstrict _ ⟨by linarith [h2.2], by linarith [h2.1]⟩ hne
      linarith
    simp only [linearDiscr_apply] at h1eq
    linarith

/-- **`Lemma \ref{capacity_gan}` (`Comparison_GDA_GDMax.tex:112-115`, `Appendix.tex:522-527`)**:
for `1 ≤ n`, `2 * n ≤ m`, and independent `ℝ^m`-valued feature vectors `X : Fin (2 * n) → Ω → ℝ^m`
with directional `ψ_2`-Orlicz norm at most `K / √m` (`0 < K`), with probability at least
`1 - 2 * exp(-m)`, every `(v, b₀)` solving `⟪v, X_i⟫ + b₀ = 1` (`i < n`) and
`⟪v, X_{n+i}⟫ + b₀ = 0` (`i < n`) satisfies `‖v‖ ≥ √n / (48 * K)`. -/
theorem lemma_capacity_gan {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) {K : ℝ} (hK : 0 < K)
    {X : Fin (2 * n) → Ω → EuclideanSpace ℝ (Fin m)} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hdir : ∀ i (u : EuclideanSpace ℝ (Fin m)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ∧
        psiOrliczNorm 2 (fun ω ↦ ⟪u, X i ω⟫_ℝ) μ ≤ K / Real.sqrt m) :
    1 - 2 * Real.exp (-(m : ℝ)) ≤
      μ.real {ω | ∀ (v : EuclideanSpace ℝ (Fin m)) (b₀ : ℝ),
        (∀ i : Fin n, ⟪v, X ⟨i, by omega⟩ ω⟫_ℝ + b₀ = 1) →
        (∀ i : Fin n, ⟪v, X ⟨n + i, by omega⟩ ω⟫_ℝ + b₀ = 0) →
        Real.sqrt n / (48 * K) ≤ ‖v‖} := by
  have hn2 : 1 ≤ 2 * n := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn2_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr hn2
  have htail := subgaussian_sampleSecondMoment_spectralNorm_tail hn2 hm1
    (by positivity : 0 ≤ K / Real.sqrt m) h_indep hX hdir
  let Shat : Ω → Matrix (Fin m) (Fin m) ℝ := fun ω ↦
    ((2 * n : ℕ) : ℝ)⁻¹ • ∑ k : Fin (2 * n), Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp
  let B : ℝ := 288 * (K / Real.sqrt m) ^ 2 *
    (1 + Real.sqrt ((m : ℝ) / ((2 * n : ℕ) : ℝ)) + (m : ℝ) / ((2 * n : ℕ) : ℝ))
  let G : Set Ω := {ω | Matrix.spectralNorm (Shat ω) ≤ B}
  have hGc : Gᶜ = {ω | B < Matrix.spectralNorm (Shat ω)} := by ext ω; simp [G]
  have hGc_le : μ.real Gᶜ ≤ 2 * Real.exp (-(m : ℝ)) := by
    rw [hGc]; exact htail
  have hunion : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    have h := measureReal_union_le (μ := μ) G Gᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  have hG_prob : 1 - 2 * Real.exp (-(m : ℝ)) ≤ μ.real G := by linarith
  refine hG_prob.trans (measureReal_mono ?_ (measure_ne_top μ _))
  intro ω (hω : Matrix.spectralNorm (Shat ω) ≤ B) v b₀ h1 h0
  have hrhs := (gan_linear_norm_sq_rhs (fun k ↦ X k ω) v b₀ h1 h0).2.1
  have hspec := sum_inner_sq_le_spectralNorm_sampleSecondMoment X ω v
  have hquad : ((2 * n : ℕ) : ℝ)⁻¹ * ∑ k : Fin (2 * n), ⟪v, X k ω⟫_ℝ ^ 2 ≤ B * ‖v‖ ^ 2 :=
    hspec.trans (mul_le_mul_of_nonneg_right hω (sq_nonneg ‖v‖))
  have hmul_quad : ∑ k : Fin (2 * n), ⟪v, X k ω⟫_ℝ ^ 2 ≤
      (((2 * n : ℕ) : ℝ) * B) * ‖v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hquad hn2_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn2_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by ring)
  have hB_bound : ((2 * n : ℕ) : ℝ) * B ≤ 864 * K ^ 2 := by
    set r : ℝ := ((2 * n : ℕ) : ℝ) / (m : ℝ)
    have hr_pos : 0 < r := div_pos hn2_pos hm_pos
    have hr_le : r ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm)
    have hsqrt_r_le : Real.sqrt r ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr_le
    have hr_inv : (m : ℝ) / ((2 * n : ℕ) : ℝ) = r⁻¹ := by
      dsimp only [r]; rw [inv_div]
    have hr_sqrt_inv : r * Real.sqrt r⁻¹ = Real.sqrt r := by
      rw [Real.sqrt_inv, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr hr_pos)]
      exact (Real.mul_self_sqrt hr_pos.le).symm
    have hK_fac : ((2 * n : ℕ) : ℝ) * (K / Real.sqrt m) ^ 2 = r * K ^ 2 := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]
      dsimp only [r]; ring
    have hB_eq : ((2 * n : ℕ) : ℝ) * B =
        288 * K ^ 2 * (r + Real.sqrt r + 1) := by
      calc ((2 * n : ℕ) : ℝ) * B
          = 288 * (((2 * n : ℕ) : ℝ) * (K / Real.sqrt m) ^ 2) *
              (1 + Real.sqrt r⁻¹ + r⁻¹) := by
            dsimp only [B]; rw [← hr_inv]; ring
        _ = 288 * K ^ 2 * (r * (1 + Real.sqrt r⁻¹ + r⁻¹)) := by
            rw [hK_fac]; ring
        _ = 288 * K ^ 2 * (r + r * Real.sqrt r⁻¹ + r * r⁻¹) := by ring
        _ = 288 * K ^ 2 * (r + Real.sqrt r + 1) := by
            rw [hr_sqrt_inv, mul_inv_cancel₀ hr_pos.ne']
    rw [hB_eq]
    nlinarith [sq_nonneg K]
  have hn_bound : (n : ℝ) / 2 ≤ 864 * K ^ 2 * ‖v‖ ^ 2 :=
    hrhs.trans (hmul_quad.trans (mul_le_mul_of_nonneg_right hB_bound (sq_nonneg ‖v‖)))
  have hsq_bound : (n : ℝ) ≤ (48 * K * ‖v‖) ^ 2 := by
    have h1728 : (n : ℝ) ≤ 1728 * K ^ 2 * ‖v‖ ^ 2 := by linarith
    have hle2304 : 1728 * K ^ 2 * ‖v‖ ^ 2 ≤ 2304 * K ^ 2 * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg K, sq_nonneg ‖v‖]
    exact (h1728.trans hle2304).trans_eq (by ring)
  have hsqrt_le : Real.sqrt n ≤ 48 * K * ‖v‖ := by
    calc Real.sqrt n ≤ Real.sqrt ((48 * K * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = 48 * K * ‖v‖ := Real.sqrt_sq (by positivity)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 48 * K)).mpr (by linarith)

/-- Combining `exists_linear_discr_mem_of_fullColumnRank` and `lemma_capacity_gan`: when the
`m × (2n)` feature matrix is a.s. full column rank (`m ≥ 2n`) and `φ` attains a strict maximum
on `[0, 1]` at `1`, with probability at least `1 - 2 * exp(-m)` the constrained empirical
best-response set `Θ_S(w^*)` is nonempty and every maximizer has norm at least `√n / (48 * K)`,
so `dist(0, Θ_S(w^*)) ≥ √n / (48 * K)`. -/
theorem capacity_gan_empMaxSet_norm_ge {Ω Hw Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) {K : ℝ} (hK : 0 < K)
    (Φ : X → EuclideanSpace ℝ (Fin m)) (G : Hw → Y → X) (φ : ℝ → ℝ) (wStar : Hw)
    (S : Ω → Fin n → X × Y)
    (hstrict : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ 1 → φ u < φ 1)
    (h_indep : iIndepFun
      (fun k ω ↦ appendFeatures (fun i ↦ Φ (S ω i).1) (fun i ↦ Φ (G wStar (S ω i).2)) k) μ)
    (hX : ∀ k, AEStronglyMeasurable
      (fun ω ↦ appendFeatures (fun i ↦ Φ (S ω i).1) (fun i ↦ Φ (G wStar (S ω i).2)) k) μ)
    (hdir : ∀ k (u : EuclideanSpace ℝ (Fin m)), ‖u‖ = 1 →
      MemOrliczPsi 2 (fun ω ↦ ⟪u, appendFeatures (fun i ↦ Φ (S ω i).1)
        (fun i ↦ Φ (G wStar (S ω i).2)) k⟫_ℝ) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ⟪u, appendFeatures (fun i ↦ Φ (S ω i).1)
        (fun i ↦ Φ (G wStar (S ω i).2)) k⟫_ℝ) μ ≤ K / Real.sqrt m)
    (hfull : ∀ᵐ ω ∂μ, LinearIndependent ℝ
      (appendFeatures (fun i ↦ Φ (S ω i).1) (fun i ↦ Φ (G wStar (S ω i).2)))) :
    1 - 2 * Real.exp (-(m : ℝ)) ≤
      μ.real {ω |
        (empMaxSet (ganObj (linearDiscr Φ) G φ)
          (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar).Nonempty ∧
        (∀ θ ∈ empMaxSet (ganObj (linearDiscr Φ) G φ)
          (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar,
            Real.sqrt n / (48 * K) ≤ ‖θ.1‖ ∧ Real.sqrt n / (48 * K) ≤ ‖θ‖) ∧
        Real.sqrt n / (48 * K) ≤
          Metric.infDist 0 (empMaxSet (ganObj (linearDiscr Φ) G φ)
            (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar)} := by
  let Xfeat : Fin (2 * n) → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦
    appendFeatures (fun i ↦ Φ (S ω i).1) (fun i ↦ Φ (G wStar (S ω i).2)) k
  let A : Set Ω := {ω | ∀ (v : EuclideanSpace ℝ (Fin m)) (b₀ : ℝ),
    (∀ i : Fin n, ⟪v, Xfeat ⟨i, by omega⟩ ω⟫_ℝ + b₀ = 1) →
    (∀ i : Fin n, ⟪v, Xfeat ⟨n + i, by omega⟩ ω⟫_ℝ + b₀ = 0) →
    Real.sqrt n / (48 * K) ≤ ‖v‖}
  let B : Set Ω := {ω | LinearIndependent ℝ
    (appendFeatures (fun i ↦ Φ (S ω i).1) (fun i ↦ Φ (G wStar (S ω i).2)))}
  have hA : 1 - 2 * Real.exp (-(m : ℝ)) ≤ μ.real A :=
    lemma_capacity_gan hn hm hK h_indep hX hdir
  have hB_compl : μ Bᶜ = 0 := ae_iff.mp hfull
  have hAB : μ.real A ≤ μ.real (A ∩ B) := by
    have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦ by
      by_cases hωB : ω ∈ B
      · exact Or.inl ⟨hω, hωB⟩
      · exact Or.inr hωB
    have hle : μ.real A ≤ μ.real ((A ∩ B) ∪ Bᶜ) := measureReal_mono hsub (measure_ne_top μ _)
    have hun : μ.real ((A ∩ B) ∪ Bᶜ) ≤ μ.real (A ∩ B) + μ.real Bᶜ :=
      measureReal_union_le _ _
    have hBc_real : μ.real Bᶜ = 0 := by rw [measureReal_def, hB_compl, ENNReal.toReal_zero]
    linarith
  refine (hA.trans hAB).trans (measureReal_mono ?_ (measure_ne_top μ _))
  rintro ω ⟨hωA, hωB⟩
  obtain ⟨⟨v, hv1, hv0, hvbox⟩, hchar⟩ :=
    exists_linear_discr_mem_of_fullColumnRank hn Φ G φ wStar (S ω) hωB
  have hv_max : (v, (1 / 2 : ℝ)) ∈ empMaxSet (ganObj (linearDiscr Φ) G φ)
      (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar := by
    refine ⟨hvbox, fun θ hθ ↦ ?_⟩
    change empRisk (ganObj (linearDiscr Φ) G φ) (S ω) wStar θ ≤
      empRisk (ganObj (linearDiscr Φ) G φ) (S ω) wStar (v, 1 / 2)
    rw [empRisk_def, empRisk_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
    simp only [ganObj_apply, hv1 i, hv0 i, sub_zero]
    have hle_φ : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u ≤ φ 1 := fun u hu ↦
      if hu1 : u = 1 then hu1 ▸ le_rfl else (hstrict u hu hu1).le
    have h2 := (hθ i).2
    have ha := hle_φ (linearDiscr Φ θ (S ω i).1) (hθ i).1
    have hb := hle_φ (1 - linearDiscr Φ θ (G wStar (S ω i).2))
      ⟨by linarith [h2.2], by linarith [h2.1]⟩
    linarith
  have hne : (empMaxSet (ganObj (linearDiscr Φ) G φ)
      (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar).Nonempty := ⟨_, hv_max⟩
  have hnorm_all : ∀ θ ∈ empMaxSet (ganObj (linearDiscr Φ) G φ)
      (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar,
      Real.sqrt n / (48 * K) ≤ ‖θ.1‖ ∧ Real.sqrt n / (48 * K) ≤ ‖θ‖ := by
    intro θ hθ
    obtain ⟨h1eq, h0eq⟩ := hchar hstrict (linearDiscrEmpBox Φ G wStar (S ω))
      (fun θ' hθ' ↦ hθ') ⟨(v, 1 / 2), hvbox, hv1, hv0⟩ θ hθ
    have h1x : ∀ i : Fin n, ⟪θ.1, Xfeat ⟨i, by omega⟩ ω⟫_ℝ + θ.2 = 1 := fun i ↦ by
      simpa [Xfeat] using h1eq i
    have h0x : ∀ i : Fin n, ⟪θ.1, Xfeat ⟨n + i, by omega⟩ ω⟫_ℝ + θ.2 = 0 := fun i ↦ by
      simpa [Xfeat] using h0eq i
    have hv1_lb := hωA θ.1 θ.2 h1x h0x
    have hprod_lb : ‖θ.1‖ ≤ ‖θ‖ := by simp [Prod.norm_def]
    exact ⟨hv1_lb, hv1_lb.trans hprod_lb⟩
  have hinf_lb : Real.sqrt n / (48 * K) ≤
      Metric.infDist 0 (empMaxSet (ganObj (linearDiscr Φ) G φ)
        (linearDiscrEmpBox Φ G wStar (S ω)) (S ω) wStar) := by
    refine (Metric.le_infDist hne).mpr fun θ hθ ↦ ?_
    rw [dist_zero_left]
    exact (hnorm_all θ hθ).2
  exact ⟨hne, hnorm_all, hinf_lb⟩

/-- **Errata witness for `m > n` vs `m ≥ 2n` (`Comparison_GDA_GDMax.tex:114`)**: an `m × (2n)`
matrix with `m < 2n` cannot have linearly independent columns. -/
theorem not_fullColumnRank_of_lt_two_mul {m n : ℕ} (hmn : m < 2 * n)
    (cols : Fin (2 * n) → EuclideanSpace ℝ (Fin m)) :
    ¬ LinearIndependent ℝ cols := by
  intro hli
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

/-- Concrete dimension counterexample (`n = 2, m = 3`): `m > n` holds, yet no `3 × 4` feature
matrix `Q_S` has full column rank `2n = 4`. -/
theorem exists_n_m_gt_not_fullColumnRank :
    ∃ n m : ℕ, 1 ≤ n ∧ n < m ∧
      ∀ cols : Fin (2 * n) → EuclideanSpace ℝ (Fin m), ¬ LinearIndependent ℝ cols :=
  ⟨2, 3, by norm_num, by norm_num, not_fullColumnRank_of_lt_two_mul (by norm_num)⟩

end LinearDiscriminatorCapacity

end Papers.arxiv_2206_04502

end
