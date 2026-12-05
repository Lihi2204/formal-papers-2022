module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Gerald Ozoigbo, Kafayat Elebute, "A sensitivity analysis of a gonorrhoea dynamics and
   control model", arXiv:2209.15419 (v1), https://arxiv.org/abs/2209.15419. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15419.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sensitivity Analysis of the Gonorrhoea Reproduction Numbers

Closed-form normalized forward sensitivity indices, strict monotonicity sign classifications,
exact rational evaluations on baseline epidemiological parameters, formal counterexamples to
published numerical and formula discrepancies, and the vanishing direct contact rate limit for the
gonorrhoea transmission and control model (`arXiv:2209.15419v1`).

## Main declarations

* `Papers.arxiv_2209_15419.sensitivityIndex_re_θ`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_β`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_α`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_η`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_γ`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_k₁`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_k₂`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_μ`,
  `Papers.arxiv_2209_15419.sensitivityIndex_re_δ`: exact closed-form normalized forward
  sensitivity indices of `effectiveReproductionNumber p S` at fixed susceptible count `S > 0`.
* `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_θ` through
  `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_δ` and
  `Papers.arxiv_2209_15419.sensitivity_monotone_classification`: exact closed-form sensitivity
  indices and strict sign classification of `effectiveReproductionNumberDFE p` across all twelve
  model parameters appearing in the disease-free threshold.
* `Papers.arxiv_2209_15419.table1_sens_θ` through `Papers.arxiv_2209_15419.table1_sens_k₂`,
  `Papers.arxiv_2209_15419.table1_sens_μ_ne_paper`,
  `Papers.arxiv_2209_15419.table1_sens_k₂_ne_paper`, and
  `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_δ_ne_one`: exact rational evaluations on
  `table1Params` and counterexamples refuting the published sensitivity values for `δ`, `μ`, and
  `k₂`.
* `Papers.arxiv_2209_15419.tendsto_basicReproductionNumber_nhds_zero`,
  `Papers.arxiv_2209_15419.tendsto_effectiveReproductionNumber_nhds_zero`,
  `Papers.arxiv_2209_15419.tendsto_basicReproductionNumberDFE_nhds_zero`,
  `Papers.arxiv_2209_15419.tendsto_effectiveReproductionNumberDFE_nhds_zero`: limits of the basic
  and effective reproduction numbers as the direct transmission rate `θ` tends to `0`.

## Source correspondence

* Section 3 (normalized forward sensitivity index of the effective reproduction number, parameter
  sensitivity table at baseline values, and vanishing direct contact rate limit): all declarations
  in this module.

## Formalization Notes

* For the recovered-to-susceptible waning rate `δ`, `effectiveReproductionNumberDFE p` does not
  depend on `δ`, so its sensitivity index is identically `0` (`sensitivityIndex_reDFE_δ`),
  refuting the paper's claim that `γ_{R_e}(δ) = +1` (`sensitivityIndex_reDFE_δ_ne_one`).
* At `table1Params`, the exact sensitivity index with respect to natural mortality `μ` is
  `-(4132 / 1881) ≈ -2.196703881` (`table1_sens_μ`), rather than `-2.176703880`
  (`table1_sens_μ_ne_paper`).
* At `table1Params`, the exact sensitivity index with respect to the infectious control parameter
  `k₂` is `-(16 / 57) ≈ -0.2807017544` (`table1_sens_k₂`), rather than `-0.4280701754`
  (`table1_sens_k₂_ne_paper`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2209_15419

/-! ### Private Helpers for Biological Positivity and Rational Derivatives -/

section Helpers

private theorem bio_σ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.σ := hp.1

private theorem bio_υ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.υ := hp.2.1

private theorem bio_μ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.μ := hp.2.2.1

private theorem bio_θ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.θ := hp.2.2.2.1

private theorem bio_η {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.η := hp.2.2.2.2.1

private theorem bio_γ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.γ :=
  hp.2.2.2.2.2.1

private theorem bio_α {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.α :=
  hp.2.2.2.2.2.2.1

private theorem bio_β {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.β :=
  hp.2.2.2.2.2.2.2.1

private theorem bio_f_le_one {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : p.f ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₁_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.k₁ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₂_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.k₂ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_latentOut_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.β + p.μ + p.η * (1 + p.k₁) := by
  have hβ := bio_β hp
  have hμ := bio_μ hp
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  positivity

private theorem bio_infOut_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.μ + p.γ + p.α * (1 + p.k₂) := by
  have hμ := bio_μ hp
  have hγ := bio_γ hp
  have hα := bio_α hp
  have hk₂ := bio_k₂_nonneg hp
  positivity

private theorem bio_dfeNum_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.μ + p.υ - p.μ * p.f := by
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hf := bio_f_le_one hp
  nlinarith

private theorem bio_reDFE_den₀_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.μ * (p.μ + p.α * (1 + p.k₂) + p.γ) * (p.μ + p.β + p.η * (1 + p.k₁)) := by
  have hμ := bio_μ hp
  have hA : 0 < p.μ + p.β + p.η * (1 + p.k₁) := by linarith [bio_latentOut_pos hp]
  have hB : 0 < p.μ + p.α * (1 + p.k₂) + p.γ := by linarith [bio_infOut_pos hp]
  positivity

private theorem bio_reDFE_den_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.μ * (p.μ + p.α * (1 + p.k₂) + p.γ) *
      (p.μ + p.β + p.η * (1 + p.k₁)) * (p.μ + p.υ) :=
  mul_pos (bio_reDFE_den₀_pos hp) (add_pos (bio_μ hp) (bio_υ hp))

private theorem sensitivityIndex_const_mul_div {n d : ℝ → ℝ} {n' d' q c : ℝ}
    (hn : HasDerivAt n n' q) (hd : HasDerivAt d d' q) (hc : c ≠ 0)
    (hnq : n q ≠ 0) (hdq : d q ≠ 0) :
    sensitivityIndex (fun x ↦ c * n x / d x) q =
      q * (n' * d q - n q * d') / (n q * d q) := by
  have hdiv : HasDerivAt (fun x ↦ c * n x / d x)
      (((c * n') * d q - (c * n q) * d') / (d q) ^ 2) q :=
    (hn.const_mul c).div hd hdq
  rw [sensitivityIndex_eq_of_hasDerivAt hdiv, div_div_eq_mul_div, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hdq) (mul_ne_zero hc hnq)) (mul_ne_zero hnq hdq)]
  ring

end Helpers

/-! ### 1. Sensitivity Indices of `effectiveReproductionNumber` at Fixed `S > 0` -/

section FixedSusceptibleSensitivity

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the direct transmission rate `θ`: `γ_{R_e}(θ) = 1`. -/
theorem sensitivityIndex_re_θ {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with θ := x } S) p.θ = 1 := by
  have hfun : (fun x ↦ effectiveReproductionNumber { p with θ := x } S) =
      (fun x ↦ (p.β * S) * x /
        ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)))) := by
    ext x
    rw [effectiveReproductionNumber_def]
    ring
  have hθ := bio_θ hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  have hc : p.β * S ≠ 0 := (mul_pos (bio_β hp) hS).ne'
  have hd : (p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) ≠ 0 :=
    (mul_pos hA hB).ne'
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_id' p.θ) (hasDerivAt_const p.θ _) hc
    hθ.ne' hd, div_eq_one_iff_eq (by positivity)]
  ring

/-- Strict positivity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `θ`. -/
theorem sensitivityIndex_re_θ_pos {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    0 < sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with θ := x } S) p.θ := by
  rw [sensitivityIndex_re_θ hp hS]
  exact zero_lt_one

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the latent-to-infectious progression rate `β`. -/
theorem sensitivityIndex_re_β {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with β := x } S) p.β =
      (p.μ + p.η * (1 + p.k₁)) / (p.β + p.μ + p.η * (1 + p.k₁)) := by
  let b : ℝ := p.μ + p.η * (1 + p.k₁)
  let B : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)
  have hfun : (fun x ↦ effectiveReproductionNumber { p with β := x } S) =
      (fun x ↦ (p.θ * S) * x / ((x + b) * B)) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [b, B]
    ring
  have hd : HasDerivAt (fun x ↦ (x + b) * B) ((1 + 0) * B) p.β :=
    ((hasDerivAt_id' p.β).fun_add (hasDerivAt_const p.β b)).mul_const B
  have hc : p.θ * S ≠ 0 := (mul_pos (bio_θ hp) hS).ne'
  have hB : B ≠ 0 := (bio_infOut_pos hp).ne'
  have hA : p.β + b ≠ 0 := by
    dsimp [b]
    linarith [bio_latentOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_id' p.β) hd hc (bio_β hp).ne'
    (mul_ne_zero hA hB)]
  dsimp [b, B]
  have hβ := bio_β hp
  have hμ := bio_μ hp
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  have hB' := bio_infOut_pos hp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The sensitivity index of `effectiveReproductionNumber p S` with respect to `β` lies strictly
in `(0, 1)`. -/
theorem sensitivityIndex_re_β_pos_lt_one {p : GonorrhoeaParams} {S : ℝ}
    (hp : IsBiologicalParams p) (hS : 0 < S) :
    0 < sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with β := x } S) p.β ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with β := x } S) p.β < 1 := by
  rw [sensitivityIndex_re_β hp hS]
  have hβ := bio_β hp
  have hμ := bio_μ hp
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  have hnum : 0 < p.μ + p.η * (1 + p.k₁) := by positivity
  have hden : 0 < p.β + p.μ + p.η * (1 + p.k₁) := bio_latentOut_pos hp
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the infectious treatment rate `α`. -/
theorem sensitivityIndex_re_α {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with α := x } S) p.α =
      -(p.α * (1 + p.k₂) / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  let A : ℝ := p.β + p.μ + p.η * (1 + p.k₁)
  let c₂ : ℝ := p.μ + p.γ
  let m₂ : ℝ := 1 + p.k₂
  have hfun : (fun x ↦ effectiveReproductionNumber { p with α := x } S) =
      (fun x ↦ (p.β * p.θ * S) * (1 : ℝ) / (A * (c₂ + x * m₂))) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [A, c₂, m₂]
    ring
  have hd : HasDerivAt (fun x ↦ A * (c₂ + x * m₂)) (A * (0 + 1 * m₂)) p.α :=
    ((hasDerivAt_const p.α c₂).fun_add ((hasDerivAt_id' p.α).mul_const m₂)).const_mul A
  have hc : p.β * p.θ * S ≠ 0 := (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) hS).ne'
  have hA : A ≠ 0 := (bio_latentOut_pos hp).ne'
  have hB : c₂ + p.α * m₂ ≠ 0 := by
    dsimp [c₂, m₂]
    linarith [bio_infOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_const p.α (1 : ℝ)) hd hc one_ne_zero
    (mul_ne_zero hA hB)]
  dsimp [A, c₂, m₂]
  have hA' := bio_latentOut_pos hp
  have hB' := bio_infOut_pos hp
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `α`. -/
theorem sensitivityIndex_re_α_neg {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with α := x } S) p.α < 0 := by
  rw [sensitivityIndex_re_α hp hS]
  have hα := bio_α hp
  have hk₂ := bio_k₂_nonneg hp
  have hB := bio_infOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the latent treatment rate `η`. -/
theorem sensitivityIndex_re_η {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with η := x } S) p.η =
      -(p.η * (1 + p.k₁) / (p.β + p.μ + p.η * (1 + p.k₁))) := by
  let B : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)
  let c₁ : ℝ := p.β + p.μ
  let m₁ : ℝ := 1 + p.k₁
  have hfun : (fun x ↦ effectiveReproductionNumber { p with η := x } S) =
      (fun x ↦ (p.β * p.θ * S) * (1 : ℝ) / ((c₁ + x * m₁) * B)) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [B, c₁, m₁]
    ring
  have hd : HasDerivAt (fun x ↦ (c₁ + x * m₁) * B) ((0 + 1 * m₁) * B) p.η :=
    ((hasDerivAt_const p.η c₁).fun_add ((hasDerivAt_id' p.η).mul_const m₁)).mul_const B
  have hc : p.β * p.θ * S ≠ 0 := (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) hS).ne'
  have hB : B ≠ 0 := (bio_infOut_pos hp).ne'
  have hA : c₁ + p.η * m₁ ≠ 0 := by
    dsimp [c₁, m₁]
    linarith [bio_latentOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_const p.η (1 : ℝ)) hd hc one_ne_zero
    (mul_ne_zero hA hB)]
  dsimp [B, c₁, m₁]
  have hA' := bio_latentOut_pos hp
  have hB' := bio_infOut_pos hp
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `η`. -/
theorem sensitivityIndex_re_η_neg {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with η := x } S) p.η < 0 := by
  rw [sensitivityIndex_re_η hp hS]
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  have hA := bio_latentOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the disease-induced mortality rate `γ`. -/
theorem sensitivityIndex_re_γ {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with γ := x } S) p.γ =
      -(p.γ / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  let A : ℝ := p.β + p.μ + p.η * (1 + p.k₁)
  let c₂ : ℝ := p.μ + p.α * (1 + p.k₂)
  have hfun : (fun x ↦ effectiveReproductionNumber { p with γ := x } S) =
      (fun x ↦ (p.β * p.θ * S) * (1 : ℝ) / (A * (x + c₂))) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [A, c₂]
    ring
  have hd : HasDerivAt (fun x ↦ A * (x + c₂)) (A * (1 + 0)) p.γ :=
    ((hasDerivAt_id' p.γ).fun_add (hasDerivAt_const p.γ c₂)).const_mul A
  have hc : p.β * p.θ * S ≠ 0 := (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) hS).ne'
  have hA : A ≠ 0 := (bio_latentOut_pos hp).ne'
  have hB : p.γ + c₂ ≠ 0 := by
    dsimp [c₂]
    linarith [bio_infOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_const p.γ (1 : ℝ)) hd hc one_ne_zero
    (mul_ne_zero hA hB)]
  dsimp [A, c₂]
  have hA' := bio_latentOut_pos hp
  have hB' := bio_infOut_pos hp
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `γ`. -/
theorem sensitivityIndex_re_γ_neg {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with γ := x } S) p.γ < 0 := by
  rw [sensitivityIndex_re_γ hp hS]
  have hγ := bio_γ hp
  have hB := bio_infOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the latent control parameter `k₁`. -/
theorem sensitivityIndex_re_k₁ {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with k₁ := x } S) p.k₁ =
      -(p.η * p.k₁ / (p.β + p.μ + p.η * (1 + p.k₁))) := by
  let B : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)
  let c₁ : ℝ := p.β + p.μ + p.η
  have hfun : (fun x ↦ effectiveReproductionNumber { p with k₁ := x } S) =
      (fun x ↦ (p.β * p.θ * S) * (1 : ℝ) / ((c₁ + p.η * x) * B)) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [B, c₁]
    ring
  have hd : HasDerivAt (fun x ↦ (c₁ + p.η * x) * B) ((0 + p.η * 1) * B) p.k₁ :=
    ((hasDerivAt_const p.k₁ c₁).fun_add ((hasDerivAt_id' p.k₁).const_mul p.η)).mul_const B
  have hc : p.β * p.θ * S ≠ 0 := (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) hS).ne'
  have hB : B ≠ 0 := (bio_infOut_pos hp).ne'
  have hA : c₁ + p.η * p.k₁ ≠ 0 := by
    dsimp [c₁]
    linarith [bio_latentOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_const p.k₁ (1 : ℝ)) hd hc one_ne_zero
    (mul_ne_zero hA hB)]
  dsimp [B, c₁]
  have hA' := bio_latentOut_pos hp
  have hB' := bio_infOut_pos hp
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `k₁` when `0 < p.k₁`. -/
theorem sensitivityIndex_re_k₁_neg {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) (hk₁ : 0 < p.k₁) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with k₁ := x } S) p.k₁ < 0 := by
  rw [sensitivityIndex_re_k₁ hp hS]
  have hη := bio_η hp
  have hA := bio_latentOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the infectious control parameter `k₂`. -/
theorem sensitivityIndex_re_k₂ {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with k₂ := x } S) p.k₂ =
      -(p.α * p.k₂ / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  let A : ℝ := p.β + p.μ + p.η * (1 + p.k₁)
  let c₂ : ℝ := p.μ + p.γ + p.α
  have hfun : (fun x ↦ effectiveReproductionNumber { p with k₂ := x } S) =
      (fun x ↦ (p.β * p.θ * S) * (1 : ℝ) / (A * (c₂ + p.α * x))) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [A, c₂]
    ring
  have hd : HasDerivAt (fun x ↦ A * (c₂ + p.α * x)) (A * (0 + p.α * 1)) p.k₂ :=
    ((hasDerivAt_const p.k₂ c₂).fun_add ((hasDerivAt_id' p.k₂).const_mul p.α)).const_mul A
  have hc : p.β * p.θ * S ≠ 0 := (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) hS).ne'
  have hA : A ≠ 0 := (bio_latentOut_pos hp).ne'
  have hB : c₂ + p.α * p.k₂ ≠ 0 := by
    dsimp [c₂]
    linarith [bio_infOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_const p.k₂ (1 : ℝ)) hd hc one_ne_zero
    (mul_ne_zero hA hB)]
  dsimp [A, c₂]
  have hA' := bio_latentOut_pos hp
  have hB' := bio_infOut_pos hp
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `k₂` when `0 < p.k₂`. -/
theorem sensitivityIndex_re_k₂_neg {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) (hk₂ : 0 < p.k₂) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with k₂ := x } S) p.k₂ < 0 := by
  rw [sensitivityIndex_re_k₂ hp hS]
  have hα := bio_α hp
  have hB := bio_infOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the natural mortality rate `μ`. -/
theorem sensitivityIndex_re_μ {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with μ := x } S) p.μ =
      -(p.μ / (p.β + p.μ + p.η * (1 + p.k₁)) +
          p.μ / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  let a₁ : ℝ := p.β + p.η * (1 + p.k₁)
  let a₂ : ℝ := p.γ + p.α * (1 + p.k₂)
  have hfun : (fun x ↦ effectiveReproductionNumber { p with μ := x } S) =
      (fun x ↦ (p.β * p.θ * S) * (1 : ℝ) / ((x + a₁) * (x + a₂))) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [a₁, a₂]
    ring
  have hd₁ : HasDerivAt (fun x ↦ x + a₁) (1 + 0) p.μ :=
    (hasDerivAt_id' p.μ).fun_add (hasDerivAt_const p.μ a₁)
  have hd₂ : HasDerivAt (fun x ↦ x + a₂) (1 + 0) p.μ :=
    (hasDerivAt_id' p.μ).fun_add (hasDerivAt_const p.μ a₂)
  have hd : HasDerivAt (fun x ↦ (x + a₁) * (x + a₂))
      ((1 + 0) * (p.μ + a₂) + (p.μ + a₁) * (1 + 0)) p.μ :=
    hd₁.fun_mul hd₂
  have hc : p.β * p.θ * S ≠ 0 := (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) hS).ne'
  have hA : p.μ + a₁ ≠ 0 := by
    dsimp [a₁]
    linarith [bio_latentOut_pos hp]
  have hB : p.μ + a₂ ≠ 0 := by
    dsimp [a₂]
    linarith [bio_infOut_pos hp]
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_const p.μ (1 : ℝ)) hd hc one_ne_zero
    (mul_ne_zero hA hB)]
  dsimp [a₁, a₂]
  have hA' := bio_latentOut_pos hp
  have hB' := bio_infOut_pos hp
  rw [div_add_div _ _ hA'.ne' hB'.ne', ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumber p S` with respect
to `μ`. -/
theorem sensitivityIndex_re_μ_neg {p : GonorrhoeaParams} {S : ℝ} (hp : IsBiologicalParams p)
    (hS : 0 < S) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with μ := x } S) p.μ < 0 := by
  rw [sensitivityIndex_re_μ hp hS]
  have hμ := bio_μ hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumber p S` with respect to
the recovered immunity waning rate `δ`: `γ_{R_e}(δ) = 0`. -/
theorem sensitivityIndex_re_δ (p : GonorrhoeaParams) (S : ℝ) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumber { p with δ := x } S) p.δ = 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumber { p with δ := x } S) =
      (fun _ ↦ effectiveReproductionNumber p S) := by
    ext x
    rw [effectiveReproductionNumber_def, effectiveReproductionNumber_def]
  rw [hfun, sensitivityIndex_eq_of_hasDerivAt (hasDerivAt_const p.δ _), zero_mul]

end FixedSusceptibleSensitivity

/-! ### 2. Sensitivity Indices of `effectiveReproductionNumberDFE` Across All Parameters -/

section DiseaseFreeSensitivity

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `θ`: `γ_{R_e}(θ) = 1`. -/
theorem sensitivityIndex_reDFE_θ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with θ := x }) p.θ = 1 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with θ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with θ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_θ hp (dfeSusceptible_pos hp)

/-- Strict positivity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `θ`. -/
theorem sensitivityIndex_reDFE_θ_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with θ := x }) p.θ := by
  rw [sensitivityIndex_reDFE_θ hp]
  exact zero_lt_one

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to the population recruitment rate `σ`: `γ_{R_e}(σ) = 1`. -/
theorem sensitivityIndex_reDFE_σ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with σ := x }) p.σ = 1 := by
  let num : ℝ := p.β * p.θ * (p.μ + p.υ - p.μ * p.f)
  let den : ℝ := p.μ * (p.μ + p.α * (1 + p.k₂) + p.γ) *
    (p.μ + p.β + p.η * (1 + p.k₁)) * (p.μ + p.υ)
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with σ := x }) =
      (fun x ↦ num * x / den) := by
    ext x
    rw [effectiveReproductionNumberDFE_eq]
    dsimp [num, den]
    ring
  have hnum : num ≠ 0 :=
    (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) (bio_dfeNum_pos hp)).ne'
  have hσ := bio_σ hp
  have hden : den ≠ 0 := (bio_reDFE_den_pos hp).ne'
  rw [hfun, sensitivityIndex_const_mul_div (hasDerivAt_id' p.σ) (hasDerivAt_const p.σ den) hnum
    hσ.ne' hden]
  dsimp [num, den]
  have hden' := bio_reDFE_den_pos hp
  have hnum' := bio_dfeNum_pos hp
  rw [div_eq_one_iff_eq (by positivity)]
  ring

/-- Strict positivity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `σ`. -/
theorem sensitivityIndex_reDFE_σ_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with σ := x }) p.σ := by
  rw [sensitivityIndex_reDFE_σ hp]
  exact zero_lt_one

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `β`. -/
theorem sensitivityIndex_reDFE_β {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with β := x }) p.β =
      (p.μ + p.η * (1 + p.k₁)) / (p.β + p.μ + p.η * (1 + p.k₁)) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with β := x }) =
      (fun x ↦ effectiveReproductionNumber { p with β := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_β hp (dfeSusceptible_pos hp)

/-- The sensitivity index of `effectiveReproductionNumberDFE p` with respect to `β` lies strictly
in `(0, 1)`. -/
theorem sensitivityIndex_reDFE_β_pos_lt_one {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with β := x }) p.β ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with β := x }) p.β < 1 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with β := x }) =
      (fun x ↦ effectiveReproductionNumber { p with β := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_β_pos_lt_one hp (dfeSusceptible_pos hp)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to the passive immunity waning rate `υ`. -/
theorem sensitivityIndex_reDFE_υ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with υ := x }) p.υ =
      p.μ * p.υ * p.f / ((p.μ + p.υ) * (p.μ + p.υ - p.μ * p.f)) := by
  let c : ℝ := p.σ * p.β * p.θ
  let den₀ : ℝ := p.μ * (p.μ + p.α * (1 + p.k₂) + p.γ) * (p.μ + p.β + p.η * (1 + p.k₁))
  let a : ℝ := p.μ - p.μ * p.f
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with υ := x }) =
      (fun x ↦ c * (x + a) / (den₀ * (x + p.μ))) := by
    ext x
    rw [effectiveReproductionNumberDFE_eq]
    dsimp [c, den₀, a]
    ring
  have hn : HasDerivAt (fun x ↦ x + a) (1 + 0) p.υ :=
    (hasDerivAt_id' p.υ).fun_add (hasDerivAt_const p.υ a)
  have hd : HasDerivAt (fun x ↦ den₀ * (x + p.μ)) (den₀ * (1 + 0)) p.υ :=
    ((hasDerivAt_id' p.υ).fun_add (hasDerivAt_const p.υ p.μ)).const_mul den₀
  have hc : c ≠ 0 := (mul_pos (mul_pos (bio_σ hp) (bio_β hp)) (bio_θ hp)).ne'
  have hnq : p.υ + a ≠ 0 := by
    dsimp [a]
    linarith [bio_dfeNum_pos hp]
  have hden₀ : den₀ ≠ 0 := (bio_reDFE_den₀_pos hp).ne'
  have hμυ : p.υ + p.μ ≠ 0 := by linarith [bio_μ hp, bio_υ hp]
  rw [hfun, sensitivityIndex_const_mul_div hn hd hc hnq (mul_ne_zero hden₀ hμυ)]
  dsimp [c, den₀, a]
  have hden' := bio_reDFE_den₀_pos hp
  have hμυ' := add_pos (bio_μ hp) (bio_υ hp)
  have hnum' := bio_dfeNum_pos hp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict positivity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `υ` when `0 < p.f`. -/
theorem sensitivityIndex_reDFE_υ_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p)
    (hf : 0 < p.f) :
    0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with υ := x }) p.υ := by
  rw [sensitivityIndex_reDFE_υ hp]
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hnum := bio_dfeNum_pos hp
  positivity

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `γ`. -/
theorem sensitivityIndex_reDFE_γ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with γ := x }) p.γ =
      -(p.γ / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with γ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with γ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_γ hp (dfeSusceptible_pos hp)

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `γ`. -/
theorem sensitivityIndex_reDFE_γ_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with γ := x }) p.γ < 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with γ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with γ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_γ_neg hp (dfeSusceptible_pos hp)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `k₁`. -/
theorem sensitivityIndex_reDFE_k₁ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with k₁ := x }) p.k₁ =
      -(p.η * p.k₁ / (p.β + p.μ + p.η * (1 + p.k₁))) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with k₁ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with k₁ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_k₁ hp (dfeSusceptible_pos hp)

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `k₁` when `0 < p.k₁`. -/
theorem sensitivityIndex_reDFE_k₁_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p)
    (hk₁ : 0 < p.k₁) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with k₁ := x }) p.k₁ < 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with k₁ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with k₁ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_k₁_neg hp (dfeSusceptible_pos hp) hk₁

private theorem sensitivity_mu_algebra {c μ υ f a₁ a₂ : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (ha₁ : 0 < μ + a₁) (ha₂ : 0 < μ + a₂) (hμυ : 0 < μ + υ) (hnum : 0 < μ + υ - μ * f) :
    sensitivityIndex (fun x ↦ c * (x + υ - x * f) / (x * (x + a₁) * (x + a₂) * (x + υ))) μ =
      -(υ / (μ + υ - μ * f) + μ / (μ + a₂) + μ / (μ + a₁) + μ / (μ + υ)) := by
  have hn : HasDerivAt (fun x ↦ x + υ - x * f) ((1 + 0) - 1 * f) μ :=
    ((hasDerivAt_id' μ).fun_add (hasDerivAt_const μ υ)).fun_sub
      ((hasDerivAt_id' μ).mul_const f)
  have hd₀ : HasDerivAt (fun x ↦ x) 1 μ := hasDerivAt_id' μ
  have hd₁ : HasDerivAt (fun x ↦ x + a₁) (1 + 0) μ :=
    (hasDerivAt_id' μ).fun_add (hasDerivAt_const μ a₁)
  have hd₂ : HasDerivAt (fun x ↦ x + a₂) (1 + 0) μ :=
    (hasDerivAt_id' μ).fun_add (hasDerivAt_const μ a₂)
  have hd₃ : HasDerivAt (fun x ↦ x + υ) (1 + 0) μ :=
    (hasDerivAt_id' μ).fun_add (hasDerivAt_const μ υ)
  have hd : HasDerivAt (fun x ↦ x * (x + a₁) * (x + a₂) * (x + υ))
      (((1 * (μ + a₁) + μ * (1 + 0)) * (μ + a₂) + μ * (μ + a₁) * (1 + 0)) *
        (μ + υ) + μ * (μ + a₁) * (μ + a₂) * (1 + 0)) μ :=
    ((hd₀.fun_mul hd₁).fun_mul hd₂).fun_mul hd₃
  have hdq : μ * (μ + a₁) * (μ + a₂) * (μ + υ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hμ.ne' ha₁.ne') ha₂.ne') hμυ.ne'
  rw [sensitivityIndex_const_mul_div hn hd hc.ne' hnum.ne' hdq,
    div_add_div _ _ hnum.ne' ha₂.ne',
    div_add_div _ _ (mul_ne_zero hnum.ne' ha₂.ne') ha₁.ne',
    div_add_div _ _ (mul_ne_zero (mul_ne_zero hnum.ne' ha₂.ne') ha₁.ne') hμυ.ne',
    ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to the natural mortality rate `μ`. -/
theorem sensitivityIndex_reDFE_μ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with μ := x }) p.μ =
      -(p.υ / (p.μ + p.υ - p.μ * p.f) +
          p.μ / (p.μ + p.γ + p.α * (1 + p.k₂)) +
          p.μ / (p.β + p.μ + p.η * (1 + p.k₁)) +
          p.μ / (p.μ + p.υ)) := by
  let c : ℝ := p.σ * p.β * p.θ
  let a₁ : ℝ := p.α * (1 + p.k₂) + p.γ
  let a₂ : ℝ := p.β + p.η * (1 + p.k₁)
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with μ := x }) =
      (fun x ↦ c * (x + p.υ - x * p.f) / (x * (x + a₁) * (x + a₂) * (x + p.υ))) := by
    ext x
    rw [effectiveReproductionNumberDFE_eq]
    dsimp [c, a₁, a₂]
    ring
  have hc : 0 < c := mul_pos (mul_pos (bio_σ hp) (bio_β hp)) (bio_θ hp)
  have hnq : 0 < p.μ + p.υ - p.μ * p.f := bio_dfeNum_pos hp
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have ha₁ : 0 < p.μ + a₁ := by
    dsimp [a₁]
    linarith [bio_infOut_pos hp]
  have ha₂ : 0 < p.μ + a₂ := by
    dsimp [a₂]
    linarith [bio_latentOut_pos hp]
  have hμυ : 0 < p.μ + p.υ := add_pos hμ hυ
  rw [hfun, sensitivity_mu_algebra hc hμ ha₁ ha₂ hμυ hnq]
  dsimp [a₁, a₂]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `μ`. -/
theorem sensitivityIndex_reDFE_μ_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with μ := x }) p.μ < 0 := by
  rw [sensitivityIndex_reDFE_μ hp]
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hnum := bio_dfeNum_pos hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `η`. -/
theorem sensitivityIndex_reDFE_η {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with η := x }) p.η =
      -(p.η * (1 + p.k₁) / (p.β + p.μ + p.η * (1 + p.k₁))) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with η := x }) =
      (fun x ↦ effectiveReproductionNumber { p with η := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_η hp (dfeSusceptible_pos hp)

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `η`. -/
theorem sensitivityIndex_reDFE_η_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with η := x }) p.η < 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with η := x }) =
      (fun x ↦ effectiveReproductionNumber { p with η := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_η_neg hp (dfeSusceptible_pos hp)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `α`. -/
theorem sensitivityIndex_reDFE_α {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with α := x }) p.α =
      -(p.α * (1 + p.k₂) / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with α := x }) =
      (fun x ↦ effectiveReproductionNumber { p with α := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_α hp (dfeSusceptible_pos hp)

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `α`. -/
theorem sensitivityIndex_reDFE_α_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with α := x }) p.α < 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with α := x }) =
      (fun x ↦ effectiveReproductionNumber { p with α := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_α_neg hp (dfeSusceptible_pos hp)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to the passive immunity recruitment fraction `f`. -/
theorem sensitivityIndex_reDFE_f {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with f := x }) p.f =
      -(p.μ * p.f / (p.μ + p.υ - p.μ * p.f)) := by
  let c : ℝ := p.σ * p.β * p.θ
  let den : ℝ := p.μ * (p.μ + p.α * (1 + p.k₂) + p.γ) *
    (p.μ + p.β + p.η * (1 + p.k₁)) * (p.μ + p.υ)
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with f := x }) =
      (fun x ↦ c * (p.μ + p.υ - p.μ * x) / den) := by
    ext x
    rw [effectiveReproductionNumberDFE_eq]
  have hn : HasDerivAt (fun x ↦ p.μ + p.υ - p.μ * x) (0 - p.μ * 1) p.f :=
    (hasDerivAt_const p.f (p.μ + p.υ)).fun_sub ((hasDerivAt_id' p.f).const_mul p.μ)
  have hc : c ≠ 0 := (mul_pos (mul_pos (bio_σ hp) (bio_β hp)) (bio_θ hp)).ne'
  have hnq : p.μ + p.υ - p.μ * p.f ≠ 0 := (bio_dfeNum_pos hp).ne'
  have hden : den ≠ 0 := (bio_reDFE_den_pos hp).ne'
  rw [hfun, sensitivityIndex_const_mul_div hn (hasDerivAt_const p.f den) hc hnq hden]
  dsimp [c, den]
  have hden' := bio_reDFE_den_pos hp
  have hnum' := bio_dfeNum_pos hp
  rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `f` when `0 < p.f`. -/
theorem sensitivityIndex_reDFE_f_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p)
    (hf : 0 < p.f) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with f := x }) p.f < 0 := by
  rw [sensitivityIndex_reDFE_f hp]
  have hμ := bio_μ hp
  have hnum := bio_dfeNum_pos hp
  exact neg_lt_zero.mpr (by positivity)

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `k₂`. -/
theorem sensitivityIndex_reDFE_k₂ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with k₂ := x }) p.k₂ =
      -(p.α * p.k₂ / (p.μ + p.γ + p.α * (1 + p.k₂))) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with k₂ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with k₂ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_k₂ hp (dfeSusceptible_pos hp)

/-- Strict negativity of the sensitivity index of `effectiveReproductionNumberDFE p` with respect
to `k₂` when `0 < p.k₂`. -/
theorem sensitivityIndex_reDFE_k₂_neg {p : GonorrhoeaParams} (hp : IsBiologicalParams p)
    (hk₂ : 0 < p.k₂) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with k₂ := x }) p.k₂ < 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with k₂ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with k₂ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_k₂_neg hp (dfeSusceptible_pos hp) hk₂

/-- Exact normalized forward sensitivity index of `effectiveReproductionNumberDFE p` with respect
to the recovered immunity waning rate `δ`: `γ_{R_e}(δ) = 0`. -/
theorem sensitivityIndex_reDFE_δ (p : GonorrhoeaParams) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with δ := x }) p.δ = 0 := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with δ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with δ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact sensitivityIndex_re_δ p (dfeSusceptible p)

/-- Counterexample refuting the paper's claim that `γ_{R_e}(δ) = +1`: for every parameter
configuration `p`, the sensitivity index of `effectiveReproductionNumberDFE` with respect to `δ`
is not `1`. -/
theorem sensitivityIndex_reDFE_δ_ne_one (p : GonorrhoeaParams) :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with δ := x }) p.δ ≠ 1 := by
  rw [sensitivityIndex_reDFE_δ]
  exact zero_ne_one

/-- Monotonicity classification of the normalized forward sensitivity indices of
`effectiveReproductionNumberDFE` under strictly positive biological parameters:
* strictly positive for `θ`, `σ`, `β`, and `υ`;
* strictly negative for `γ`, `k₁`, `μ`, `η`, `α`, `f`, and `k₂`;
* identically zero for `δ`. -/
theorem sensitivity_monotone_classification {p : GonorrhoeaParams} (hp : IsPositiveParams p) :
    (0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with θ := x }) p.θ ∧
      0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with σ := x }) p.σ ∧
      0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with β := x }) p.β ∧
      0 < sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with υ := x }) p.υ) ∧
    (sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with γ := x }) p.γ < 0 ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with k₁ := x }) p.k₁ < 0 ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with μ := x }) p.μ < 0 ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with η := x }) p.η < 0 ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with α := x }) p.α < 0 ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with f := x }) p.f < 0 ∧
      sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with k₂ := x }) p.k₂ < 0) ∧
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { p with δ := x }) p.δ = 0 := by
  have hbio := hp.biological
  have hf := hp.2.1
  have hk₁ := hp.2.2.1
  have hk₂ := hp.2.2.2
  refine ⟨⟨sensitivityIndex_reDFE_θ_pos hbio, sensitivityIndex_reDFE_σ_pos hbio,
      (sensitivityIndex_reDFE_β_pos_lt_one hbio).1, sensitivityIndex_reDFE_υ_pos hbio hf⟩,
    ⟨sensitivityIndex_reDFE_γ_neg hbio, sensitivityIndex_reDFE_k₁_neg hbio hk₁,
      sensitivityIndex_reDFE_μ_neg hbio, sensitivityIndex_reDFE_η_neg hbio,
      sensitivityIndex_reDFE_α_neg hbio, sensitivityIndex_reDFE_f_neg hbio hf,
      sensitivityIndex_reDFE_k₂_neg hbio hk₂⟩,
    sensitivityIndex_reDFE_δ p⟩

end DiseaseFreeSensitivity

/-! ### 3. Exact Baseline Rational Evaluations and Erratum Counterexamples -/

section BaselineEvaluations

private theorem table1_σ : table1Params.σ = 2 / 5 := rfl
private theorem table1_υ : table1Params.υ = 2 / 5 := rfl
private theorem table1_μ : table1Params.μ = 1 / 5 := rfl
private theorem table1_θ : table1Params.θ = 1 / 2 := rfl
private theorem table1_η : table1Params.η = 1 / 10 := rfl
private theorem table1_γ : table1Params.γ = 1 / 100 := rfl
private theorem table1_α : table1Params.α = 1 / 5 := rfl
private theorem table1_β : table1Params.β = 1 / 100 := rfl
private theorem table1_ω : table1Params.ω = 7 / 10 := rfl
private theorem table1_δ : table1Params.δ = 4 / 5 := rfl
private theorem table1_f : table1Params.f = 91 / 100 := rfl
private theorem table1_k₁ : table1Params.k₁ = 1 / 2 := rfl
private theorem table1_k₂ : table1Params.k₂ = 4 / 5 := rfl

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `θ` at
`table1Params`. -/
theorem table1_sens_θ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with θ := x })
      table1Params.θ = 1 :=
  sensitivityIndex_reDFE_θ table1Params_isBiological

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `σ` at
`table1Params`. -/
theorem table1_sens_σ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with σ := x })
      table1Params.σ = 1 :=
  sensitivityIndex_reDFE_σ table1Params_isBiological

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `β` at
`table1Params`. -/
theorem table1_sens_β :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with β := x })
      table1Params.β = 35 / 36 := by
  rw [sensitivityIndex_reDFE_β table1Params_isBiological, table1_μ, table1_η, table1_k₁,
    table1_β]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `υ` at
`table1Params`. -/
theorem table1_sens_υ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with υ := x })
      table1Params.υ = 182 / 627 := by
  rw [sensitivityIndex_reDFE_υ table1Params_isBiological, table1_μ, table1_υ, table1_f]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `γ` at
`table1Params`. -/
theorem table1_sens_γ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with γ := x })
      table1Params.γ = -(1 / 57) := by
  rw [sensitivityIndex_reDFE_γ table1Params_isBiological, table1_γ, table1_μ, table1_α,
    table1_k₂]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `k₁` at
`table1Params`. -/
theorem table1_sens_k₁ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with k₁ := x })
      table1Params.k₁ = -(5 / 36) := by
  rw [sensitivityIndex_reDFE_k₁ table1Params_isBiological, table1_η, table1_k₁, table1_β,
    table1_μ]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `μ` at
`table1Params`. -/
theorem table1_sens_μ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with μ := x })
      table1Params.μ = -(4132 / 1881) := by
  rw [sensitivityIndex_reDFE_μ table1Params_isBiological, table1_υ, table1_μ, table1_f,
    table1_γ, table1_α, table1_k₂, table1_β, table1_η, table1_k₁]
  norm_num

/-- Counterexample refuting the published sensitivity value `-2.176703880` for `μ` at
`table1Params`. -/
theorem table1_sens_μ_ne_paper :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with μ := x })
      table1Params.μ ≠ -2176703880 / 10 ^ 9 := by
  rw [table1_sens_μ]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `η` at
`table1Params`. -/
theorem table1_sens_η :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with η := x })
      table1Params.η = -(5 / 12) := by
  rw [sensitivityIndex_reDFE_η table1Params_isBiological, table1_η, table1_k₁, table1_β,
    table1_μ]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `α` at
`table1Params`. -/
theorem table1_sens_α :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with α := x })
      table1Params.α = -(12 / 19) := by
  rw [sensitivityIndex_reDFE_α table1Params_isBiological, table1_α, table1_k₂, table1_μ,
    table1_γ]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `f` at
`table1Params`. -/
theorem table1_sens_f :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with f := x })
      table1Params.f = -(91 / 209) := by
  rw [sensitivityIndex_reDFE_f table1Params_isBiological, table1_μ, table1_f, table1_υ]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `k₂` at
`table1Params`. -/
theorem table1_sens_k₂ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with k₂ := x })
      table1Params.k₂ = -(16 / 57) := by
  rw [sensitivityIndex_reDFE_k₂ table1Params_isBiological, table1_α, table1_k₂, table1_μ,
    table1_γ]
  norm_num

/-- Counterexample refuting the published sensitivity value `-0.4280701754` for `k₂` at
`table1Params`. -/
theorem table1_sens_k₂_ne_paper :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with k₂ := x })
      table1Params.k₂ ≠ -4280701754 / 10 ^ 10 := by
  rw [table1_sens_k₂]
  norm_num

/-- Exact sensitivity index of `effectiveReproductionNumberDFE` with respect to `δ` at
`table1Params`. -/
theorem table1_sens_δ :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { table1Params with δ := x })
      table1Params.δ = 0 :=
  sensitivityIndex_reDFE_δ table1Params

/-- Parameter configuration matching the paper's `δ` sensitivity evaluation (`δ = 0.4` with all
other parameters equal to `table1Params`). -/
noncomputable def paperDeltaWitness : GonorrhoeaParams :=
  { table1Params with δ := 2 / 5 }

/-- Defining equality for `paperDeltaWitness`. -/
theorem paperDeltaWitness_def :
    paperDeltaWitness = { table1Params with δ := 2 / 5 } := rfl

/-- `paperDeltaWitness` satisfies `IsBiologicalParams`. -/
theorem paperDeltaWitness_isBiological : IsBiologicalParams paperDeltaWitness := by
  rw [paperDeltaWitness_def, isBiologicalParams_iff]
  rw [table1_σ, table1_υ, table1_μ, table1_θ, table1_η, table1_γ, table1_α, table1_β,
    table1_ω, table1_f, table1_k₁, table1_k₂]
  norm_num

/-- At `paperDeltaWitness`, the sensitivity index of `effectiveReproductionNumberDFE` with respect
to `δ` equals `0` and is not `1`. -/
theorem paperDeltaWitness_sens_δ_ne_one :
    sensitivityIndex (fun x ↦ effectiveReproductionNumberDFE { paperDeltaWitness with δ := x })
      paperDeltaWitness.δ ≠ 1 :=
  sensitivityIndex_reDFE_δ_ne_one paperDeltaWitness

end BaselineEvaluations

/-! ### 4. Vanishing Direct Contact Rate Limit -/

section VanishingContactLimit

/-- As the direct infectious contact rate `θ` tends to `0`, `effectiveReproductionNumber` tends to
`0`. -/
theorem tendsto_effectiveReproductionNumber_nhds_zero (p : GonorrhoeaParams) (S : ℝ) :
    Filter.Tendsto (fun x ↦ effectiveReproductionNumber { p with θ := x } S) (𝓝 0) (𝓝 0) := by
  let c : ℝ := p.β * S / ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)))
  have hfun : (fun x ↦ effectiveReproductionNumber { p with θ := x } S) = (fun x ↦ c * x) := by
    ext x
    rw [effectiveReproductionNumber_def]
    dsimp [c]
    ring
  rw [hfun]
  simpa using (tendsto_const_nhds (x := c)).mul
    (tendsto_id : Filter.Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0))

/-- As the direct infectious contact rate `θ` tends to `0`, `basicReproductionNumber` tends to
`0`. -/
theorem tendsto_basicReproductionNumber_nhds_zero (p : GonorrhoeaParams) (S : ℝ) :
    Filter.Tendsto (fun x ↦ basicReproductionNumber { p with θ := x } S) (𝓝 0) (𝓝 0) := by
  have hfun : (fun x ↦ basicReproductionNumber { p with θ := x } S) =
      (fun x ↦ effectiveReproductionNumber { withoutControl p with θ := x } S) := by
    ext x
    rw [basicReproductionNumber_eq_withoutControl]
    rfl
  rw [hfun]
  exact tendsto_effectiveReproductionNumber_nhds_zero (withoutControl p) S

/-- As the direct infectious contact rate `θ` tends to `0`, `effectiveReproductionNumberDFE` tends
to `0`. -/
theorem tendsto_effectiveReproductionNumberDFE_nhds_zero (p : GonorrhoeaParams) :
    Filter.Tendsto (fun x ↦ effectiveReproductionNumberDFE { p with θ := x }) (𝓝 0) (𝓝 0) := by
  have hfun : (fun x ↦ effectiveReproductionNumberDFE { p with θ := x }) =
      (fun x ↦ effectiveReproductionNumber { p with θ := x } (dfeSusceptible p)) := by
    ext x
    rw [effectiveReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact tendsto_effectiveReproductionNumber_nhds_zero p (dfeSusceptible p)

/-- As the direct infectious contact rate `θ` tends to `0`, `basicReproductionNumberDFE` tends to
`0`. -/
theorem tendsto_basicReproductionNumberDFE_nhds_zero (p : GonorrhoeaParams) :
    Filter.Tendsto (fun x ↦ basicReproductionNumberDFE { p with θ := x }) (𝓝 0) (𝓝 0) := by
  have hfun : (fun x ↦ basicReproductionNumberDFE { p with θ := x }) =
      (fun x ↦ basicReproductionNumber { p with θ := x } (dfeSusceptible p)) := by
    ext x
    rw [basicReproductionNumberDFE_def, dfeSusceptible_def, dfeSusceptible_def]
  rw [hfun]
  exact tendsto_basicReproductionNumber_nhds_zero p (dfeSusceptible p)

end VanishingContactLimit

end Papers.arxiv_2209_15419
end
