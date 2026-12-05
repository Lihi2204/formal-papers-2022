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
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Equilibria Classification and Next-Generation Matrix Analysis

Exact classification of disease-free and positive endemic equilibria, next-generation matrix
inversion and characteristic polynomial analysis, comparison between effective and basic
reproduction numbers, and baseline Table 1 rational evaluations and errata counterexamples for the
gonorrhoea dynamics and control model (`arXiv:2209.15419v1`).

## Main declarations

* `Papers.arxiv_2209_15419.eq_diseaseFreeEquilibrium_of_infected_zero`: when the latent and
  infectious coordinates vanish at an equilibrium of `controlledField`, `p.k₂ = 1` and the state
  coincides with `diseaseFreeEquilibrium p`.
* `Papers.arxiv_2209_15419.totalPop_endemicEquilibrium_lt`,
  `Papers.arxiv_2209_15419.endemicEquilibrium_mem_feasibleRegion`: every positive endemic
  equilibrium lies in `feasibleRegion p` with total population strictly below `p.σ / p.μ`.
* `Papers.arxiv_2209_15419.not_exists_endemicEquilibrium_of_k2_eq_one_of_re_le_one`,
  `Papers.arxiv_2209_15419.existsUnique_endemicEquilibrium_of_k2_eq_one`,
  `Papers.arxiv_2209_15419.existsUnique_endemicEquilibrium_of_k2_lt_one`,
  `Papers.arxiv_2209_15419.table1Params_existsUnique_endemicEquilibrium`: complete threshold and
  sub-threshold existence and uniqueness classification of positive endemic equilibria.
* `Papers.arxiv_2209_15419.paperEndemicCandidate`,
  `Papers.arxiv_2209_15419.table1_paperEndemicCandidate_controlled_ne_zero`,
  `Papers.arxiv_2209_15419.table1_paperEndemicCandidate_uncontrolled_ne_zero`: formalization of
  the published endemic candidate and counterexamples showing it fails to be an equilibrium at
  `table1Params`.
* `Papers.arxiv_2209_15419.ngmTransitionInv`,
  `Papers.arxiv_2209_15419.ngmTransition_mul_inv`,
  `Papers.arxiv_2209_15419.ngmTransitionInv_mul`,
  `Papers.arxiv_2209_15419.ngmTransition_inv_eq`: explicit lower-triangular inverse of
  `ngmTransition p`.
* `Papers.arxiv_2209_15419.charpoly_ngm_controlled`,
  `Papers.arxiv_2209_15419.aeval_charpoly_ngm_controlled_iff`,
  `Papers.arxiv_2209_15419.eval_charpoly_ngm_controlled_iff`,
  `Papers.arxiv_2209_15419.charpoly_ngm_uncontrolled`,
  `Papers.arxiv_2209_15419.aeval_charpoly_ngm_uncontrolled_iff`,
  `Papers.arxiv_2209_15419.eval_charpoly_ngm_uncontrolled_iff`: characteristic polynomials and
  eigenvalue characterizations of the controlled and uncontrolled next-generation matrices.
* `Papers.arxiv_2209_15419.effectiveReproductionNumber_le_basicReproductionNumber`,
  `Papers.arxiv_2209_15419.effectiveReproductionNumber_lt_basicReproductionNumber`,
  `Papers.arxiv_2209_15419.effectiveReproductionNumberDFE_le_basicReproductionNumberDFE`,
  `Papers.arxiv_2209_15419.effectiveReproductionNumberDFE_lt_basicReproductionNumberDFE`:
  comparison inequalities between `R_e` and `R_0`.
* `Papers.arxiv_2209_15419.table1_basicReproductionNumberDFE_eq`,
  `Papers.arxiv_2209_15419.table1_effectiveReproductionNumberDFE_eq`,
  `Papers.arxiv_2209_15419.table1_basicReproductionNumberDFE_ne_paper`,
  `Papers.arxiv_2209_15419.table1_effectiveReproductionNumberDFE_ne_paper`,
  `Papers.arxiv_2209_15419.table1_paper31_unparenthesized_ne`,
  `Papers.arxiv_2209_15419.table1_paperVInv_not_right_inv`: exact Table 1 rational evaluations
  and counterexamples to published formula and numerical errata.

## Source correspondence

* Section 3 (Results and discussions, Lemma 3.3, Theorem 3.4, `(3.1)`–`(3.2)`, and Table 1): all
  declarations in this module.

## Formalization Notes

* For the endemic equilibrium, when `k₂ = 1` a positive endemic equilibrium exists (and is unique)
  if and only if `R_e(E₀) > 1`, whereas when `k₂ < 1` a unique positive endemic equilibrium exists
  for all biological parameter values with `f > 0` via the positive root of a quadratic equation;
  moreover, the closed-form candidate printed in Section 3 is not an equilibrium of either the
  controlled or uncontrolled system at `table1Params`.
* In the uncontrolled transition inverse `V⁻¹`, the `(2, 0)` entry omits `(β + μ + η)` from the
  denominator (`table1_paperVInv_not_right_inv`).
* In `(3.1)`, omitting the opening parenthesis in `(μ + υ) - μ * f` yields a negative value at
  `table1Params` (`table1_paper31_unparenthesized_ne`), and the reported Table 1 numerical values
  `R₀ = 0.1566070960` and `R_e = 0.09700176367` differ from the exact values `209 / 3813` and
  `209 / 6156`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2209_15419

/-! ### Private Helpers for Biological Positivity and Equilibrium Reduction -/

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

private theorem bio_ω {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.ω :=
  hp.2.2.2.2.2.2.2.2.1

private theorem bio_δ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.δ :=
  hp.2.2.2.2.2.2.2.2.2.1

private theorem bio_f_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.f :=
  hp.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_f_le_one {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : p.f ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₁_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.k₁ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₂_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.k₂ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₂_le_one {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : p.k₂ ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private def latentRate (p : GonorrhoeaParams) : ℝ :=
  p.β + p.μ + p.η * (1 + p.k₁)

private def infRate (p : GonorrhoeaParams) : ℝ :=
  p.μ + p.γ + p.α * (1 + p.k₂)

private def treatRate (p : GonorrhoeaParams) : ℝ :=
  p.μ + p.ω

private def recRate (p : GonorrhoeaParams) : ℝ :=
  p.μ + p.δ

private def immRate (p : GonorrhoeaParams) : ℝ :=
  p.υ + p.μ

private theorem latentRate_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < latentRate p := by
  have hβ := bio_β hp
  have hμ := bio_μ hp
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  dsimp only [latentRate]
  positivity

private theorem infRate_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < infRate p := by
  have hμ := bio_μ hp
  have hγ := bio_γ hp
  have hα := bio_α hp
  have hk₂ := bio_k₂_nonneg hp
  dsimp only [infRate]
  positivity

private theorem treatRate_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < treatRate p := by
  have hμ := bio_μ hp
  have hω := bio_ω hp
  dsimp only [treatRate]
  positivity

private theorem recRate_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < recRate p := by
  have hμ := bio_μ hp
  have hδ := bio_δ hp
  dsimp only [recRate]
  positivity

private theorem immRate_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < immRate p := by
  have hυ := bio_υ hp
  have hμ := bio_μ hp
  dsimp only [immRate]
  positivity

private noncomputable def weightL (p : GonorrhoeaParams) : ℝ :=
  1 + p.η * (1 + p.k₁) * (recRate p + p.ω) / (treatRate p * recRate p)

private noncomputable def weightI (p : GonorrhoeaParams) : ℝ :=
  1 + p.γ / p.μ + p.α * (1 + p.k₂) * (recRate p + p.ω) / (treatRate p * recRate p)

private theorem weightL_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < weightL p := by
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  have hω := bio_ω hp
  have ht := treatRate_pos hp
  have hr := recRate_pos hp
  dsimp only [weightL]
  positivity

private theorem weightI_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < weightI p := by
  have hγ := bio_γ hp
  have hμ := bio_μ hp
  have hα := bio_α hp
  have hk₂ := bio_k₂_nonneg hp
  have hω := bio_ω hp
  have ht := treatRate_pos hp
  have hr := recRate_pos hp
  dsimp only [weightI]
  positivity

private noncomputable def quadC₂ (p : GonorrhoeaParams) : ℝ :=
  p.θ * (weightL p * infRate p + p.β * weightI p)

private noncomputable def quadC₁ (p : GonorrhoeaParams) : ℝ :=
  latentRate p * infRate p + p.θ * latentRate p * (1 - p.k₂) * weightI p -
    p.θ * p.β * dfeSusceptible p

private noncomputable def quadC₀ (p : GonorrhoeaParams) : ℝ :=
  p.θ * latentRate p * (1 - p.k₂) * dfeSusceptible p

private theorem quadC₂_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < quadC₂ p := by
  have hθ := bio_θ hp
  have hwL := weightL_pos hp
  have hinf := infRate_pos hp
  have hβ := bio_β hp
  have hwI := weightI_pos hp
  dsimp only [quadC₂]
  positivity

private theorem quadC₀_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) (hk₂ : p.k₂ < 1) :
    0 < quadC₀ p := by
  have hθ := bio_θ hp
  have hlat := latentRate_pos hp
  have hq : 0 < 1 - p.k₂ := sub_pos.mpr hk₂
  have hS := dfeSusceptible_pos hp
  dsimp only [quadC₀]
  positivity

private theorem controlledField_eq_zero_iff_coords (p : GonorrhoeaParams)
    (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x = 0 ↔
      controlledField p x 0 = 0 ∧ totalPop (controlledField p x) = 0 ∧
      controlledField p x 2 = 0 ∧ controlledField p x 3 = 0 ∧
      controlledField p x 4 = 0 ∧ controlledField p x 5 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) h
    · rw [h, totalPop_eq_add]
      simp
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 2) h
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 3) h
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 4) h
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 5) h
  · rintro ⟨h0, htot, h2, h3, h4, h5⟩
    have h1 : controlledField p x 1 = 0 := by
      rw [totalPop_eq_add, h0, h2, h3, h4, h5] at htot
      linarith
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

private theorem totalPop_balance_identity {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (S L I : ℝ) :
    p.σ - p.μ * (p.f * p.σ / immRate p + S + L + I +
      p.ω * ((p.η * (1 + p.k₁) * L + p.α * (1 + p.k₂) * I) / treatRate p) / recRate p +
      (p.η * (1 + p.k₁) * L + p.α * (1 + p.k₂) * I) / treatRate p) - p.γ * I =
      p.μ * (dfeSusceptible p - (S + weightL p * L + weightI p * I)) := by
  have hμ : p.μ ≠ 0 := (bio_μ hp).ne'
  have hυμ : p.υ + p.μ ≠ 0 := (immRate_pos hp).ne'
  have hμυ : p.μ + p.υ ≠ 0 := (add_pos (bio_μ hp) (bio_υ hp)).ne'
  have hμω : p.μ + p.ω ≠ 0 := (treatRate_pos hp).ne'
  have hμδ : p.μ + p.δ ≠ 0 := (recRate_pos hp).ne'
  rw [dfeSusceptible_def]
  dsimp only [immRate, treatRate, recRate, weightL, weightI]
  field_simp
  ring

private lemma endemic_coord3_id (A₁ A₂ θ β q₂ I : ℝ)
    (hA₁ : A₁ ≠ 0) (hθ : θ ≠ 0) (hden : β * I + A₁ * q₂ ≠ 0) :
    β * (θ * (A₁ * A₂ * I / (θ * (β * I + A₁ * q₂))) * I / A₁) +
      θ * (A₁ * A₂ * I / (θ * (β * I + A₁ * q₂))) * q₂ - A₂ * I = 0 := by
  field_simp
  ring

private lemma endemic_solve_S (A₁ A₂ θ β q₂ S I : ℝ)
    (hA₁ : A₁ ≠ 0) (hθ : θ ≠ 0) (hden : β * I + A₁ * q₂ ≠ 0)
    (h : β * (θ * S * I / A₁) + θ * S * q₂ - A₂ * I = 0) :
    S = A₁ * A₂ * I / (θ * (β * I + A₁ * q₂)) := by
  have hmul : θ * (β * I + A₁ * q₂) ≠ 0 := mul_ne_zero hθ hden
  rw [eq_div_iff hmul]
  field_simp at h
  linear_combination h

private lemma endemic_quad_rational_id (A₁ A₂ θ β q₂ S₀ wL wI I : ℝ)
    (hA₁ : A₁ ≠ 0) (hθ : θ ≠ 0) (hden : β * I + A₁ * q₂ ≠ 0) :
    S₀ - (A₁ * A₂ * I / (θ * (β * I + A₁ * q₂)) +
      wL * (θ * (A₁ * A₂ * I / (θ * (β * I + A₁ * q₂))) * I / A₁) + wI * I) =
      -((θ * (wL * A₂ + β * wI)) * I ^ 2 +
        (A₁ * A₂ + θ * A₁ * q₂ * wI - θ * β * S₀) * I -
        (θ * A₁ * q₂ * S₀)) / (θ * (β * I + A₁ * q₂)) := by
  obtain ⟨S, hS_def⟩ : ∃ S, S = A₁ * A₂ * I / (θ * (β * I + A₁ * q₂)) := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L, L = θ * S * I / A₁ := ⟨_, rfl⟩
  have hS : θ * (β * I + A₁ * q₂) * S = A₁ * A₂ * I := by
    rw [hS_def]
    exact mul_div_cancel₀ _ (mul_ne_zero hθ hden)
  have hL : A₁ * L = θ * S * I := by
    rw [hL_def]
    exact mul_div_cancel₀ _ hA₁
  have hL' : (β * I + A₁ * q₂) * L = A₂ * I ^ 2 :=
    mul_left_cancel₀ hA₁ (by linear_combination (β * I + A₁ * q₂) * hL + I * hS)
  rw [← hS_def, ← hL_def, eq_div_iff (mul_ne_zero hθ hden)]
  linear_combination -hS - θ * wL * hL'

private lemma quadratic_pos_root_pos (C₂ C₁ C₀ : ℝ) (hC₂ : 0 < C₂) (hC₀ : 0 < C₀) :
    0 < (-C₁ + Real.sqrt (C₁ ^ 2 + 4 * C₂ * C₀)) / (2 * C₂) := by
  set D := C₁ ^ 2 + 4 * C₂ * C₀
  set s := Real.sqrt D
  have hD : 0 ≤ D := by positivity
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg D
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD
  have hprod : (s - C₁) * (s + C₁) = 4 * C₂ * C₀ := by
    linear_combination hs_sq
  have hpos_prod : 0 < (s - C₁) * (s + C₁) := by
    rw [hprod]
    positivity
  have hs_gt : 0 < s - C₁ := by
    by_contra hle
    push Not at hle
    have hlt : s - C₁ < 0 := lt_of_le_of_ne hle (fun h0 ↦ by
      rw [h0, zero_mul] at hpos_prod
      exact lt_irrefl 0 hpos_prod)
    have hlt2 : s + C₁ < 0 := by nlinarith
    linarith
  have hnum : 0 < -C₁ + s := by linarith
  positivity

private lemma quadratic_pos_root_iff (C₂ C₁ C₀ I : ℝ)
    (hC₂ : 0 < C₂) (hC₀ : 0 < C₀) (hI : 0 < I) :
    C₂ * I ^ 2 + C₁ * I - C₀ = 0 ↔
      I = (-C₁ + Real.sqrt (C₁ ^ 2 + 4 * C₂ * C₀)) / (2 * C₂) := by
  set D := C₁ ^ 2 + 4 * C₂ * C₀
  set s := Real.sqrt D
  have hD : 0 ≤ D := by positivity
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg D
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD
  have hprod : (s - C₁) * (s + C₁) = 4 * C₂ * C₀ := by
    linear_combination hs_sq
  have hpos_prod : 0 < (s - C₁) * (s + C₁) := by
    rw [hprod]
    positivity
  have hs_add : 0 < s + C₁ := by
    by_contra hle
    push Not at hle
    have hlt : s + C₁ < 0 := lt_of_le_of_ne hle (fun h0 ↦ by
      rw [h0, mul_zero] at hpos_prod
      exact lt_irrefl 0 hpos_prod)
    have hlt2 : s - C₁ < 0 := by nlinarith
    linarith
  have hfac : 4 * C₂ * (C₂ * I ^ 2 + C₁ * I - C₀) =
      (2 * C₂ * I + C₁ - s) * (2 * C₂ * I + C₁ + s) := by
    linear_combination hs_sq
  constructor
  · intro hq
    have hzero : (2 * C₂ * I + C₁ - s) * (2 * C₂ * I + C₁ + s) = 0 := by
      rw [← hfac, hq, mul_zero]
    have hpos_sum : 0 < 2 * C₂ * I + C₁ + s := by
      have : 0 < 2 * C₂ * I := by positivity
      linarith
    rcases mul_eq_zero.mp hzero with hminus | hplus
    · rw [eq_div_iff (by positivity)]
      linarith
    · exact absurd hplus hpos_sum.ne'
  · intro hIeq
    have hminus : 2 * C₂ * I + C₁ - s = 0 := by
      rw [hIeq]
      field_simp
      ring
    have hzero : 4 * C₂ * (C₂ * I ^ 2 + C₁ * I - C₀) = 0 := by
      rw [hfac, hminus, zero_mul]
    rcases mul_eq_zero.mp hzero with h4 | hq
    · exfalso
      linarith
    · exact hq

private theorem equilibrium_coords_reduction {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x = 0 ↔
      x 0 = p.f * p.σ / immRate p ∧
      x 2 = p.θ * x 1 * x 3 / latentRate p ∧
      p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - infRate p * x 3 = 0 ∧
      x 4 = p.ω * x 5 / recRate p ∧
      x 5 = (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3) / treatRate p ∧
      x 1 + weightL p * x 2 + weightI p * x 3 = dfeSusceptible p := by
  have himm : p.υ + p.μ ≠ 0 := (immRate_pos hp).ne'
  have hlat : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0 := (latentRate_pos hp).ne'
  have htreat : p.μ + p.ω ≠ 0 := (treatRate_pos hp).ne'
  have hrec : p.μ + p.δ ≠ 0 := (recRate_pos hp).ne'
  have hμ : p.μ ≠ 0 := (bio_μ hp).ne'
  rw [controlledField_eq_zero_iff_coords]
  constructor
  · rintro ⟨h0, htot, h2, h3, h4, h5⟩
    rw [controlledField_zero] at h0
    rw [controlledField_two] at h2
    rw [controlledField_three] at h3
    rw [controlledField_four] at h4
    rw [controlledField_five] at h5
    have hx0 : x 0 = p.f * p.σ / immRate p := by
      dsimp only [immRate]
      rw [eq_div_iff himm]
      linarith
    have hx2 : x 2 = p.θ * x 1 * x 3 / latentRate p := by
      dsimp only [latentRate]
      rw [eq_div_iff hlat]
      linarith
    have hx3 : p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - infRate p * x 3 = 0 := by
      dsimp only [infRate]
      linarith
    have hx5 : x 5 = (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3) / treatRate p := by
      dsimp only [treatRate]
      rw [eq_div_iff htreat]
      linarith
    have hx4 : x 4 = p.ω * x 5 / recRate p := by
      dsimp only [recRate]
      rw [eq_div_iff hrec]
      linarith
    have hbal : x 1 + weightL p * x 2 + weightI p * x 3 = dfeSusceptible p := by
      rw [totalPop_controlledField, totalPop_eq_add] at htot
      have hid := totalPop_balance_identity hp (x 1) (x 2) (x 3)
      have hsub : p.μ * (dfeSusceptible p - (x 1 + weightL p * x 2 + weightI p * x 3)) = 0 := by
        rw [← hid, ← hx0, ← hx5, ← hx4]
        linarith
      rcases mul_eq_zero.mp hsub with hμ0 | hzero
      · exact absurd hμ0 hμ
      · linarith
    exact ⟨hx0, hx2, hx3, hx4, hx5, hbal⟩
  · rintro ⟨hx0, hx2, hx3, hx4, hx5, hbal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [controlledField_zero, hx0]
      dsimp only [immRate]
      field_simp
      ring
    · rw [totalPop_controlledField, totalPop_eq_add, hx0, hx4, hx5]
      have hid := totalPop_balance_identity hp (x 1) (x 2) (x 3)
      have hsub : dfeSusceptible p - (x 1 + weightL p * x 2 + weightI p * x 3) = 0 := by
        linarith
      have hid' : p.σ - p.μ * (p.f * p.σ / immRate p + x 1 + x 2 + x 3 +
          p.ω * ((p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3) / treatRate p) / recRate p +
          (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3) / treatRate p) -
          p.γ * x 3 = 0 := by
        rw [hid, hsub, mul_zero]
      linarith
    · rw [controlledField_two, hx2]
      dsimp only [latentRate]
      field_simp
      ring
    · rw [controlledField_three]
      dsimp only [infRate] at hx3
      linarith
    · rw [controlledField_four, hx4]
      dsimp only [recRate]
      field_simp
      ring
    · rw [controlledField_five, hx5]
      dsimp only [treatRate]
      field_simp
      ring

end Helpers

/-! ### 1. Classification of Disease-Free and Endemic Equilibria -/

section EquilibriaClassification

/-- If the latent and infectious compartments vanish at an equilibrium of `controlledField p`
under biological parameters, then `p.k₂ = 1` and the state coincides with
`diseaseFreeEquilibrium p`. -/
theorem eq_diseaseFreeEquilibrium_of_infected_zero {p : GonorrhoeaParams}
    {x : EuclideanSpace ℝ (Fin 6)} (hp : IsBiologicalParams p)
    (hx : controlledField p x = 0) (hx2 : x 2 = 0) (hx3 : x 3 = 0) :
    p.k₂ = 1 ∧ x = diseaseFreeEquilibrium p := by
  rcases (equilibrium_coords_reduction hp x).mp hx with ⟨hx0, _, hx3eq, hx4, hx5, hbal⟩
  rw [hx2, hx3, mul_zero, mul_zero, add_zero, add_zero] at hbal
  have hx1 : x 1 = dfeSusceptible p := hbal
  have hx5' : x 5 = 0 := by
    rw [hx2, hx3] at hx5
    simpa using hx5
  have hx4' : x 4 = 0 := by
    rw [hx5'] at hx4
    simpa using hx4
  have hx0' : x 0 = dfeImmune p := by
    rw [hx0, dfeImmune_def]
    dsimp only [immRate]
    ring_nf
  have hk₂ : p.k₂ = 1 := by
    rw [hx2, hx3] at hx3eq
    simp only [mul_zero] at hx3eq
    rw [zero_add, sub_zero] at hx3eq
    have hθ : 0 < p.θ := bio_θ hp
    have hS : 0 < dfeSusceptible p := dfeSusceptible_pos hp
    rw [hx1] at hx3eq
    rcases mul_eq_zero.mp hx3eq with hθS | hq
    · exact absurd hθS (mul_pos hθ hS).ne'
    · linarith
  refine ⟨hk₂, ?_⟩
  ext i
  fin_cases i
  · exact hx0'
  · exact hx1
  · exact hx2
  · exact hx3
  · exact hx4'
  · exact hx5'

/-- Under biological parameters and `p.k₂ = 1`, there exists a unique equilibrium of
`controlledField p` with vanishing latent and infectious compartments, namely
`diseaseFreeEquilibrium p`. -/
theorem existsUnique_diseaseFreeEquilibrium_of_k2_eq_one {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1) :
    ∃! x : EuclideanSpace ℝ (Fin 6), controlledField p x = 0 ∧ x 2 = 0 ∧ x 3 = 0 :=
  ⟨diseaseFreeEquilibrium p,
    ⟨(controlledField_diseaseFreeEquilibrium_eq_zero_iff hp).mpr hk₂, rfl, rfl⟩,
    fun _ hx ↦ (eq_diseaseFreeEquilibrium_of_infected_zero hp hx.1 hx.2.1 hx.2.2).2⟩

/-- Every positive endemic equilibrium of `controlledField p` under biological parameters has
strictly smaller total population than the carrying capacity `p.σ / p.μ`. -/
theorem totalPop_endemicEquilibrium_lt {p : GonorrhoeaParams}
    {E_star : EuclideanSpace ℝ (Fin 6)} (hp : IsBiologicalParams p)
    (hE : IsEndemicEquilibrium p E_star) :
    totalPop E_star < p.σ / p.μ := by
  rw [isEndemicEquilibrium_iff] at hE
  have hμ : 0 < p.μ := bio_μ hp
  have hγ : 0 < p.γ := bio_γ hp
  have hI : 0 < E_star 3 := hE.2 3
  have htot0 : totalPop (controlledField p E_star) = 0 := by
    rw [hE.1, totalPop_eq_add]
    simp
  rw [totalPop_controlledField] at htot0
  have hmul : totalPop E_star * p.μ < p.σ := by nlinarith
  exact (lt_div_iff₀ hμ).mpr hmul

/-- Every positive endemic equilibrium of `controlledField p` under biological parameters belongs
to the feasible invariant region `feasibleRegion p`. -/
theorem endemicEquilibrium_mem_feasibleRegion {p : GonorrhoeaParams}
    {E_star : EuclideanSpace ℝ (Fin 6)} (hp : IsBiologicalParams p)
    (hE : IsEndemicEquilibrium p E_star) :
    E_star ∈ feasibleRegion p := by
  have hlt : totalPop E_star < p.σ / p.μ := totalPop_endemicEquilibrium_lt hp hE
  rw [isEndemicEquilibrium_iff] at hE
  exact mem_feasibleRegion_iff.mpr ⟨fun i ↦ (hE.2 i).le, hlt.le⟩

/-- When `p.k₂ = 1` and `effectiveReproductionNumberDFE p ≤ 1`, no positive endemic equilibrium
exists under biological parameters. -/
theorem not_exists_endemicEquilibrium_of_k2_eq_one_of_re_le_one {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1)
    (hre : effectiveReproductionNumberDFE p ≤ 1) :
    ¬ ∃ E_star : EuclideanSpace ℝ (Fin 6), IsEndemicEquilibrium p E_star := by
  rintro ⟨x, hx⟩
  rw [isEndemicEquilibrium_iff] at hx
  rcases (equilibrium_coords_reduction hp x).mp hx.1 with ⟨_, hx2, hx3, _, _, hbal⟩
  have hI : 0 < x 3 := hx.2 3
  have hβ : 0 < p.β := bio_β hp
  have hθ : 0 < p.θ := bio_θ hp
  have hlat : 0 < latentRate p := latentRate_pos hp
  have hinf : 0 < infRate p := infRate_pos hp
  have hwL : 0 < weightL p := weightL_pos hp
  have hwI : 0 < weightI p := weightI_pos hp
  have hx1 : x 1 = latentRate p * infRate p / (p.β * p.θ) := by
    rw [hk₂, sub_self, mul_zero, add_zero, hx2] at hx3
    have hmul : (p.β * p.θ * x 1 - latentRate p * infRate p) * x 3 = 0 := by
      have : p.β * (p.θ * x 1 * x 3 / latentRate p) - infRate p * x 3 =
          (p.β * p.θ * x 1 - latentRate p * infRate p) * x 3 / latentRate p := by
        field_simp [hlat.ne']
      rw [this, div_eq_zero_iff] at hx3
      rcases hx3 with hnum | hden
      · exact hnum
      · exact absurd hden hlat.ne'
    rcases mul_eq_zero.mp hmul with h1 | hI0
    · rw [eq_div_iff (mul_pos hβ hθ).ne']
      linarith
    · exact absurd hI0 hI.ne'
  have hx2' : x 2 = infRate p / p.β * x 3 := by
    rw [hx2, hx1]
    field_simp [hlat.ne', hβ.ne', hθ.ne']
  have hre_eq : effectiveReproductionNumberDFE p =
      p.β * p.θ * dfeSusceptible p / (latentRate p * infRate p) := by
    rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def]
    rfl
  have hS_le : dfeSusceptible p ≤ latentRate p * infRate p / (p.β * p.θ) := by
    rw [hre_eq, div_le_one (mul_pos hlat hinf)] at hre
    rw [le_div_iff₀ (mul_pos hβ hθ)]
    linarith
  rw [hx1, hx2'] at hbal
  have hlhs : latentRate p * infRate p / (p.β * p.θ) <
      latentRate p * infRate p / (p.β * p.θ) +
        weightL p * (infRate p / p.β * x 3) + weightI p * x 3 := by
    have t1 : 0 < weightL p * (infRate p / p.β * x 3) := by positivity
    have t2 : 0 < weightI p * x 3 := by positivity
    linarith
  linarith

/-- When `p.k₂ = 1`, `0 < p.f`, and `1 < effectiveReproductionNumberDFE p`, there exists a unique
positive endemic equilibrium of `controlledField p`. -/
theorem existsUnique_endemicEquilibrium_of_k2_eq_one {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hf : 0 < p.f) (hk₂ : p.k₂ = 1)
    (hre : 1 < effectiveReproductionNumberDFE p) :
    ∃! E_star : EuclideanSpace ℝ (Fin 6), IsEndemicEquilibrium p E_star := by
  have hσ := bio_σ hp; have hθ := bio_θ hp; have hη := bio_η hp
  have hα := bio_α hp; have hβ := bio_β hp; have hω := bio_ω hp
  have hk₁ := bio_k₁_nonneg hp; have hk₂0 := bio_k₂_nonneg hp
  have himm := immRate_pos hp; have hlat := latentRate_pos hp; have hinf := infRate_pos hp
  have htreat := treatRate_pos hp; have hrec := recRate_pos hp
  have hwL := weightL_pos hp; have hwI := weightI_pos hp
  set S_star := latentRate p * infRate p / (p.β * p.θ)
  set denom := weightL p * (infRate p / p.β) + weightI p
  have hdenom : 0 < denom := by positivity
  have hre_eq : effectiveReproductionNumberDFE p =
      p.β * p.θ * dfeSusceptible p / (latentRate p * infRate p) := by
    rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def]
    rfl
  have hS_lt : S_star < dfeSusceptible p := by
    rw [hre_eq, one_lt_div (mul_pos hlat hinf)] at hre
    dsimp only [S_star]
    rw [div_lt_iff₀ (mul_pos hβ hθ)]
    linarith
  set I_star := (dfeSusceptible p - S_star) / denom
  have hI_pos : 0 < I_star := div_pos (sub_pos.mpr hS_lt) hdenom
  set L_star := infRate p / p.β * I_star
  set Q_star := p.f * p.σ / immRate p
  set T_star := (p.η * (1 + p.k₁) * L_star + p.α * (1 + p.k₂) * I_star) / treatRate p
  set R_star := p.ω * T_star / recRate p
  set E_star := mkState Q_star S_star L_star I_star R_star T_star
  have hE1 : E_star 1 = S_star := rfl
  have hE2 : E_star 2 = L_star := rfl
  have hE3 : E_star 3 = I_star := rfl
  have hE_eq : controlledField p E_star = 0 := by
    rw [equilibrium_coords_reduction hp]
    refine ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
    · rw [hE2, hE1, hE3]
      dsimp only [L_star, S_star]
      field_simp [hβ.ne', hθ.ne', hlat.ne']
    · rw [hE2, hE1, hE3, hk₂, sub_self, mul_zero, add_zero]
      dsimp only [L_star]
      field_simp [hβ.ne']
      ring
    · rw [hE1, hE2, hE3]
      dsimp only [L_star, I_star, denom]
      field_simp [hdenom.ne']
      ring
  have hE_pos : ∀ i : Fin 6, 0 < E_star i := by
    intro i
    fin_cases i
    · change 0 < Q_star; positivity
    · change 0 < S_star; positivity
    · change 0 < L_star; positivity
    · exact hI_pos
    · change 0 < R_star; positivity
    · change 0 < T_star; positivity
  refine ⟨E_star, (isEndemicEquilibrium_iff p E_star).mpr ⟨hE_eq, hE_pos⟩, ?_⟩
  intro x hx
  rw [isEndemicEquilibrium_iff] at hx
  rcases (equilibrium_coords_reduction hp x).mp hx.1 with ⟨hx0, hx2, hx3, hx4, hx5, hbal⟩
  have hxI : 0 < x 3 := hx.2 3
  have hx1 : x 1 = S_star := by
    rw [hk₂, sub_self, mul_zero, add_zero, hx2] at hx3
    have hmul : (p.β * p.θ * x 1 - latentRate p * infRate p) * x 3 = 0 := by
      have : p.β * (p.θ * x 1 * x 3 / latentRate p) - infRate p * x 3 =
          (p.β * p.θ * x 1 - latentRate p * infRate p) * x 3 / latentRate p := by
        field_simp [hlat.ne']
      rw [this, div_eq_zero_iff] at hx3
      rcases hx3 with hnum | hden
      · exact hnum
      · exact absurd hden hlat.ne'
    rcases mul_eq_zero.mp hmul with h1 | hI0
    · dsimp only [S_star]
      rw [eq_div_iff (mul_pos hβ hθ).ne']
      linarith
    · exact absurd hI0 hxI.ne'
  have hx2' : x 2 = infRate p / p.β * x 3 := by
    rw [hx2, hx1]
    dsimp only [S_star]
    field_simp [hlat.ne', hβ.ne', hθ.ne']
  have hx3' : x 3 = I_star := by
    rw [hx1, hx2'] at hbal
    dsimp only [I_star, denom]
    rw [eq_div_iff hdenom.ne']
    linarith
  have hx2'' : x 2 = L_star := by rw [hx2', hx3']
  have hx5' : x 5 = T_star := by rw [hx5, hx2'', hx3']
  have hx4' : x 4 = R_star := by rw [hx4, hx5']
  ext i
  fin_cases i <;> assumption

/-- When `p.k₂ < 1` and `0 < p.f`, there exists a unique positive endemic equilibrium of
`controlledField p`, obtained from the unique positive root of the endemic quadratic equation. -/
theorem existsUnique_endemicEquilibrium_of_k2_lt_one {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hf : 0 < p.f) (hk₂ : p.k₂ < 1) :
    ∃! E_star : EuclideanSpace ℝ (Fin 6), IsEndemicEquilibrium p E_star := by
  have hσ := bio_σ hp; have hθ := bio_θ hp; have hη := bio_η hp
  have hα := bio_α hp; have hβ := bio_β hp; have hω := bio_ω hp
  have hk₁ := bio_k₁_nonneg hp; have hk₂0 := bio_k₂_nonneg hp
  have himm := immRate_pos hp; have hlat := latentRate_pos hp; have hinf := infRate_pos hp
  have htreat := treatRate_pos hp; have hrec := recRate_pos hp
  have hwL := weightL_pos hp; have hwI := weightI_pos hp
  have hq₂ : 0 < 1 - p.k₂ := sub_pos.mpr hk₂
  have hC₂ : 0 < quadC₂ p := quadC₂_pos hp
  have hC₀ : 0 < quadC₀ p := quadC₀_pos hp hk₂
  set I_star := (-quadC₁ p + Real.sqrt (quadC₁ p ^ 2 + 4 * quadC₂ p * quadC₀ p)) /
    (2 * quadC₂ p)
  have hI_pos : 0 < I_star := quadratic_pos_root_pos (quadC₂ p) (quadC₁ p) (quadC₀ p) hC₂ hC₀
  have hI_quad : quadC₂ p * I_star ^ 2 + quadC₁ p * I_star - quadC₀ p = 0 :=
    (quadratic_pos_root_iff (quadC₂ p) (quadC₁ p) (quadC₀ p) I_star hC₂ hC₀ hI_pos).mpr rfl
  have hden_pos : 0 < p.β * I_star + latentRate p * (1 - p.k₂) := by positivity
  set S_star := latentRate p * infRate p * I_star /
    (p.θ * (p.β * I_star + latentRate p * (1 - p.k₂)))
  set L_star := p.θ * S_star * I_star / latentRate p
  set Q_star := p.f * p.σ / immRate p
  set T_star := (p.η * (1 + p.k₁) * L_star + p.α * (1 + p.k₂) * I_star) / treatRate p
  set R_star := p.ω * T_star / recRate p
  set E_star := mkState Q_star S_star L_star I_star R_star T_star
  have hE1 : E_star 1 = S_star := rfl
  have hE2 : E_star 2 = L_star := rfl
  have hE3 : E_star 3 = I_star := rfl
  have hE_eq : controlledField p E_star = 0 := by
    rw [equilibrium_coords_reduction hp]
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
    · rw [hE2, hE1, hE3]
      exact endemic_coord3_id (latentRate p) (infRate p) p.θ p.β (1 - p.k₂) I_star
        hlat.ne' hθ.ne' hden_pos.ne'
    · have hid := endemic_quad_rational_id (latentRate p) (infRate p) p.θ p.β (1 - p.k₂)
        (dfeSusceptible p) (weightL p) (weightI p) I_star hlat.ne' hθ.ne' hden_pos.ne'
      have hsub : dfeSusceptible p - (S_star + weightL p * L_star + weightI p * I_star) = 0 := by
        rw [hid]
        change -(quadC₂ p * I_star ^ 2 + quadC₁ p * I_star - quadC₀ p) /
          (p.θ * (p.β * I_star + latentRate p * (1 - p.k₂))) = 0
        rw [hI_quad, neg_zero, zero_div]
      rw [hE1, hE2, hE3]
      linarith
  have hE_pos : ∀ i : Fin 6, 0 < E_star i := by
    intro i
    fin_cases i
    · change 0 < Q_star; positivity
    · change 0 < S_star; positivity
    · change 0 < L_star; positivity
    · exact hI_pos
    · change 0 < R_star; positivity
    · change 0 < T_star; positivity
  refine ⟨E_star, (isEndemicEquilibrium_iff p E_star).mpr ⟨hE_eq, hE_pos⟩, ?_⟩
  intro x hx
  rw [isEndemicEquilibrium_iff] at hx
  rcases (equilibrium_coords_reduction hp x).mp hx.1 with ⟨hx0, hx2, hx3, hx4, hx5, hbal⟩
  have hxI : 0 < x 3 := hx.2 3
  have hxden : 0 < p.β * x 3 + latentRate p * (1 - p.k₂) := by positivity
  have hx1_eq : x 1 = latentRate p * infRate p * x 3 /
      (p.θ * (p.β * x 3 + latentRate p * (1 - p.k₂))) := by
    apply endemic_solve_S (latentRate p) (infRate p) p.θ p.β (1 - p.k₂) (x 1) (x 3)
      hlat.ne' hθ.ne' hxden.ne'
    rw [← hx2]
    exact hx3
  have hxquad : quadC₂ p * x 3 ^ 2 + quadC₁ p * x 3 - quadC₀ p = 0 := by
    have hid := endemic_quad_rational_id (latentRate p) (infRate p) p.θ p.β (1 - p.k₂)
      (dfeSusceptible p) (weightL p) (weightI p) (x 3) hlat.ne' hθ.ne' hxden.ne'
    have hsub : dfeSusceptible p - (x 1 + weightL p * x 2 + weightI p * x 3) = 0 := by linarith
    rw [hx2, hx1_eq] at hsub
    rw [hid] at hsub
    change -(quadC₂ p * x 3 ^ 2 + quadC₁ p * x 3 - quadC₀ p) /
      (p.θ * (p.β * x 3 + latentRate p * (1 - p.k₂))) = 0 at hsub
    rcases div_eq_zero_iff.mp hsub with hnum | hden0
    · linarith
    · exact absurd hden0 (mul_pos hθ hxden).ne'
  have hx3' : x 3 = I_star :=
    (quadratic_pos_root_iff (quadC₂ p) (quadC₁ p) (quadC₀ p) (x 3) hC₂ hC₀ hxI).mp hxquad
  have hx1' : x 1 = S_star := by rw [hx1_eq, hx3']
  have hx2' : x 2 = L_star := by rw [hx2, hx1', hx3']
  have hx5' : x 5 = T_star := by rw [hx5, hx2', hx3']
  have hx4' : x 4 = R_star := by rw [hx4, hx5']
  ext i
  fin_cases i <;> assumption

/-- At the baseline parameter configuration `table1Params`, there exists a unique positive
endemic equilibrium, and it belongs to `feasibleRegion table1Params`. -/
theorem table1Params_existsUnique_endemicEquilibrium :
    ∃! E_star : EuclideanSpace ℝ (Fin 6),
      IsEndemicEquilibrium table1Params E_star ∧ E_star ∈ feasibleRegion table1Params := by
  have hf : 0 < table1Params.f := by
    change (0 : ℝ) < 91 / 100
    norm_num
  have hk₂ : table1Params.k₂ < 1 := by
    change (4 / 5 : ℝ) < 1
    norm_num
  rcases existsUnique_endemicEquilibrium_of_k2_lt_one table1Params_isBiological hf hk₂ with
    ⟨E_star, hE, huniq⟩
  exact ⟨E_star, ⟨hE, endemicEquilibrium_mem_feasibleRegion table1Params_isBiological hE⟩,
    fun y hy ↦ huniq y hy.1⟩

/-- Published endemic equilibrium candidate from Section 3 of the paper, substituting
`λ = p.θ * I*` into the expressions for `L*` and `I*` and solving the resulting linear equation
for `I*`. -/
noncomputable def paperEndemicCandidate (p : GonorrhoeaParams) : EuclideanSpace ℝ (Fin 6) :=
  let A := (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
    (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f)
  let B := (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η)
  let D := (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω)
  let I_star := (A + B * (p.μ + p.β + p.η) * p.θ) / (D - B * p.β * p.θ)
  let L_star := ((p.θ * I_star) * (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
    (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) + B) /
    ((p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
  let S_star := (A + B) / ((p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
  mkState
    (p.f * p.σ / (p.μ + p.υ))
    S_star
    L_star
    I_star
    (p.ω * (p.α + p.η) / ((p.μ + p.δ) * (p.μ + p.ω)))
    ((p.α + p.η) / (p.μ + p.ω))

/-- Defining equality for `paperEndemicCandidate`. -/
theorem paperEndemicCandidate_def (p : GonorrhoeaParams) :
    paperEndemicCandidate p =
      let A := (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f)
      let B := (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η)
      let D := (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω)
      let I_star := (A + B * (p.μ + p.β + p.η) * p.θ) / (D - B * p.β * p.θ)
      let L_star := ((p.θ * I_star) * (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) + B) /
        ((p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
      let S_star := (A + B) / ((p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
      mkState (p.f * p.σ / (p.μ + p.υ)) S_star L_star I_star
        (p.ω * (p.α + p.η) / ((p.μ + p.δ) * (p.μ + p.ω)))
        ((p.α + p.η) / (p.μ + p.ω)) := rfl

/-- Coordinatewise evaluation of `paperEndemicCandidate`. -/
@[simp]
theorem paperEndemicCandidate_apply (p : GonorrhoeaParams) (i : Fin 6) :
    paperEndemicCandidate p i =
      (let A := (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f)
      let B := (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η)
      let D := (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω)
      let I_star := (A + B * (p.μ + p.β + p.η) * p.θ) / (D - B * p.β * p.θ)
      let L_star := ((p.θ * I_star) * (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) + B) /
        ((p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
      let S_star := (A + B) / ((p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
      ![p.f * p.σ / (p.μ + p.υ), S_star, L_star, I_star,
        p.ω * (p.α + p.η) / ((p.μ + p.δ) * (p.μ + p.ω)),
        (p.α + p.η) / (p.μ + p.ω)]) i := rfl

private lemma linear_fixed_point_eq (A B D β θ μ η : ℝ) (hD : D ≠ 0)
    (hsub : D - B * β * θ ≠ 0) :
    (A + B * (μ + β + η) * θ) / (D - B * β * θ) =
      (A + B * (β * (θ * ((A + B * (μ + β + η) * θ) / (D - B * β * θ))) +
        (μ + β + η) * θ)) / D := by
  set I_star := (A + B * (μ + β + η) * θ) / (D - B * β * θ)
  have hI : (D - B * β * θ) * I_star = A + B * (μ + β + η) * θ :=
    mul_div_cancel₀ _ hsub
  rw [eq_div_iff hD]
  linear_combination hI

/-- The `I*` coordinate of `paperEndemicCandidate p` satisfies the paper's self-consistent
equation for `I*` with `λ = p.θ * I*` whenever the denominators are nonzero. -/
theorem paperEndemicCandidate_three_eq (p : GonorrhoeaParams)
    (hD : (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) ≠ 0)
    (hsub : (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) -
      (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η) * p.β * p.θ ≠ 0) :
    let I_star := paperEndemicCandidate p 3
    I_star = ((p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
      (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) +
      (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η) *
        (p.β * (p.θ * I_star) + (p.μ + p.β + p.η) * p.θ)) /
      ((p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω)) := by
  dsimp only
  rw [paperEndemicCandidate_apply]
  simp only [Matrix.cons_val_three, Fin.isValue]
  exact linear_fixed_point_eq _ _ _ p.β p.θ p.μ p.η hD hsub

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

private theorem paperEndemicCandidate_two (p : GonorrhoeaParams) :
    paperEndemicCandidate p 2 =
      ((p.θ * paperEndemicCandidate p 3) * (p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) +
        (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η)) /
        ((p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω)) := rfl

private theorem paperEndemicCandidate_three (p : GonorrhoeaParams) :
    paperEndemicCandidate p 3 =
      ((p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) +
        (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η) * (p.μ + p.β + p.η) * p.θ) /
        ((p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) -
          (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η) * p.β * p.θ) := rfl

private theorem paperEndemicCandidate_five (p : GonorrhoeaParams) :
    paperEndemicCandidate p 5 = (p.α + p.η) / (p.μ + p.ω) := rfl

/-- Counterexample refuting the paper's published endemic formula for the controlled model: at
`table1Params`, `controlledField table1Params (paperEndemicCandidate table1Params) ≠ 0`. -/
theorem table1_paperEndemicCandidate_controlled_ne_zero :
    controlledField table1Params (paperEndemicCandidate table1Params) ≠ 0 := by
  intro h
  have h5 : controlledField table1Params (paperEndemicCandidate table1Params) 5 = 0 := by
    rw [h]
    rfl
  rw [controlledField_five, paperEndemicCandidate_two, paperEndemicCandidate_three,
    paperEndemicCandidate_five, table1_η, table1_k₁, table1_θ, table1_μ, table1_δ, table1_ω,
    table1_f, table1_σ, table1_υ, table1_α, table1_γ, table1_β, table1_k₂] at h5
  norm_num at h5

/-- Counterexample refuting the paper's published endemic formula for the uncontrolled model: at
`table1Params`, `uncontrolledField table1Params (paperEndemicCandidate table1Params) ≠ 0`. -/
theorem table1_paperEndemicCandidate_uncontrolled_ne_zero :
    uncontrolledField table1Params (paperEndemicCandidate table1Params) ≠ 0 := by
  rw [uncontrolledField_eq_controlledField]
  intro h
  have h5 : controlledField (withoutControl table1Params)
      (paperEndemicCandidate table1Params) 5 = 0 := by
    rw [h]
    rfl
  rw [controlledField_five, paperEndemicCandidate_two, paperEndemicCandidate_three,
    paperEndemicCandidate_five] at h5
  simp only [withoutControl_η, withoutControl_k₁, withoutControl_α, withoutControl_k₂,
    withoutControl_μ, withoutControl_ω] at h5
  rw [table1_η, table1_θ, table1_μ, table1_δ, table1_ω, table1_f, table1_σ, table1_υ,
    table1_α, table1_γ, table1_β] at h5
  norm_num at h5

end EquilibriaClassification

/-! ### 2. Next-Generation Matrix Inverse, Characteristic Polynomial, and `R_e ≤ R_0` -/

section NextGenerationMatrix

/-- Explicit lower-triangular inverse of the controlled next-generation transition matrix
`ngmTransition p`. -/
noncomputable def ngmTransitionInv (p : GonorrhoeaParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / (p.β + p.μ + p.η * (1 + p.k₁))
    | 1, 0 => p.β / ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)))
    | 1, 1 => 1 / (p.μ + p.γ + p.α * (1 + p.k₂))
    | 2, 0 =>
        (p.α * (1 + p.k₂) * p.β + p.η * (1 + p.k₁) * (p.μ + p.γ + p.α * (1 + p.k₂))) /
          ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω))
    | 2, 1 => p.α * (1 + p.k₂) / ((p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω))
    | 2, 2 => 1 / (p.μ + p.ω)
    | _, _ => 0

/-- Defining equality for `ngmTransitionInv`. -/
theorem ngmTransitionInv_def (p : GonorrhoeaParams) :
    ngmTransitionInv p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 / (p.β + p.μ + p.η * (1 + p.k₁))
        | 1, 0 => p.β / ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)))
        | 1, 1 => 1 / (p.μ + p.γ + p.α * (1 + p.k₂))
        | 2, 0 =>
            (p.α * (1 + p.k₂) * p.β + p.η * (1 + p.k₁) * (p.μ + p.γ + p.α * (1 + p.k₂))) /
              ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω))
        | 2, 1 => p.α * (1 + p.k₂) / ((p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω))
        | 2, 2 => 1 / (p.μ + p.ω)
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `ngmTransitionInv`. -/
@[simp, grind =]
theorem ngmTransitionInv_apply (p : GonorrhoeaParams) (i j : Fin 3) :
    ngmTransitionInv p i j =
      match i, j with
      | 0, 0 => 1 / (p.β + p.μ + p.η * (1 + p.k₁))
      | 1, 0 => p.β / ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)))
      | 1, 1 => 1 / (p.μ + p.γ + p.α * (1 + p.k₂))
      | 2, 0 =>
          (p.α * (1 + p.k₂) * p.β + p.η * (1 + p.k₁) * (p.μ + p.γ + p.α * (1 + p.k₂))) /
            ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω))
      | 2, 1 => p.α * (1 + p.k₂) / ((p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω))
      | 2, 2 => 1 / (p.μ + p.ω)
      | _, _ => 0 := rfl

/-- Right-inverse identity `ngmTransition p * ngmTransitionInv p = 1` whenever the three diagonal
transition rates are nonzero. -/
theorem ngmTransition_mul_inv {p : GonorrhoeaParams}
    (h₁ : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0)
    (h₂ : p.μ + p.γ + p.α * (1 + p.k₂) ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) :
    ngmTransition p * ngmTransitionInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ngmTransition_apply, ngmTransitionInv_apply,
      Fin.isValue, Fin.reduceFinMk]
  · rw [Matrix.one_apply_eq]; field_simp; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · rw [Matrix.one_apply_eq]; field_simp; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · rw [Matrix.one_apply_eq]; field_simp; ring

/-- Left-inverse identity `ngmTransitionInv p * ngmTransition p = 1` whenever the three diagonal
transition rates are nonzero. -/
theorem ngmTransitionInv_mul {p : GonorrhoeaParams}
    (h₁ : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0)
    (h₂ : p.μ + p.γ + p.α * (1 + p.k₂) ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) :
    ngmTransitionInv p * ngmTransition p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ngmTransition_apply, ngmTransitionInv_apply,
      Fin.isValue, Fin.reduceFinMk]
  · rw [Matrix.one_apply_eq]; field_simp; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · rw [Matrix.one_apply_eq]; field_simp; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · rw [Matrix.one_apply_ne (by decide)]; field_simp; ring
  · rw [Matrix.one_apply_eq]; field_simp; ring

/-- Matrix inverse equality `(ngmTransition p)⁻¹ = ngmTransitionInv p` whenever the three diagonal
transition rates are nonzero. -/
theorem ngmTransition_inv_eq {p : GonorrhoeaParams}
    (h₁ : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0)
    (h₂ : p.μ + p.γ + p.α * (1 + p.k₂) ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) :
    (ngmTransition p)⁻¹ = ngmTransitionInv p :=
  Matrix.inv_eq_right_inv (ngmTransition_mul_inv h₁ h₂ h₃)

/-- Under biological parameters, `ngmTransition p * ngmTransitionInv p = 1`. -/
theorem IsBiologicalParams.ngmTransition_mul_inv {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    ngmTransition p * ngmTransitionInv p = 1 :=
  Papers.arxiv_2209_15419.ngmTransition_mul_inv
    (latentRate_pos hp).ne' (infRate_pos hp).ne' (treatRate_pos hp).ne'

/-- Under biological parameters, `ngmTransitionInv p * ngmTransition p = 1`. -/
theorem IsBiologicalParams.ngmTransitionInv_mul {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    ngmTransitionInv p * ngmTransition p = 1 :=
  Papers.arxiv_2209_15419.ngmTransitionInv_mul
    (latentRate_pos hp).ne' (infRate_pos hp).ne' (treatRate_pos hp).ne'

/-- Under biological parameters, `(ngmTransition p)⁻¹ = ngmTransitionInv p`. -/
theorem IsBiologicalParams.ngmTransition_inv_eq {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    (ngmTransition p)⁻¹ = ngmTransitionInv p :=
  Papers.arxiv_2209_15419.ngmTransition_inv_eq
    (latentRate_pos hp).ne' (infRate_pos hp).ne' (treatRate_pos hp).ne'

/-- Characteristic polynomial of the controlled next-generation matrix
`ngmNewInfections p S * ngmTransitionInv p`. -/
theorem charpoly_ngm_controlled {p : GonorrhoeaParams} (S : ℝ)
    (h₁ : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0)
    (h₂ : p.μ + p.γ + p.α * (1 + p.k₂) ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) :
    (ngmNewInfections p S * ngmTransitionInv p).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (effectiveReproductionNumber p S)) := by
  have hMV : (ngmNewInfections p S * ngmTransitionInv p) * ngmTransition p =
      ngmNewInfections p S := by
    rw [Matrix.mul_assoc, ngmTransitionInv_mul h₁ h₂ h₃, Matrix.mul_one]
  have hcharm : (ngmNewInfections p S * ngmTransitionInv p).charmatrix *
      (ngmTransition p).map Polynomial.C =
      Matrix.scalar (Fin 3) Polynomial.X * (ngmTransition p).map Polynomial.C -
        (ngmNewInfections p S).map Polynomial.C := by
    simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.sub_mul, ← Matrix.map_mul, hMV]
  have hdet := congrArg Matrix.det hcharm
  rw [Matrix.det_mul, ← Matrix.charpoly, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have hVdet : (ngmTransition p).det =
      (p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) * (p.μ + p.ω) := by
    rw [Matrix.det_fin_three]
    simp only [ngmTransition_apply, Fin.isValue]
    ring
  have hVdet_ne : (ngmTransition p).det ≠ 0 := by
    rw [hVdet]
    exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  have hKdet : (Matrix.scalar (Fin 3) Polynomial.X *
      RingHom.mapMatrix Polynomial.C (ngmTransition p) -
      (ngmNewInfections p S).map Polynomial.C).det =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (effectiveReproductionNumber p S)) *
        Polynomial.C (ngmTransition p).det := by
    rw [Matrix.det_fin_three, hVdet]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ngmTransition_apply,
      ngmNewInfections_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add,
      map_neg, map_zero]
    have hre : Polynomial.C p.θ * Polynomial.C S * Polynomial.C p.β =
        Polynomial.C (p.β + p.μ + p.η * (1 + p.k₁)) *
          Polynomial.C (p.μ + p.γ + p.α * (1 + p.k₂)) *
          Polynomial.C (effectiveReproductionNumber p S) := by
      simp only [← Polynomial.C_mul]
      rw [effectiveReproductionNumber_def, mul_div_cancel₀ _ (mul_ne_zero h₁ h₂)]
      ring_nf
    simp only [Polynomial.C_mul]
    linear_combination -Polynomial.X ^ 2 * Polynomial.C (p.μ + p.ω) * hre
  rw [hKdet] at hdet
  exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hVdet_ne) hdet

/-- Complex eigenvalue characterization of `ngmNewInfections p S * ngmTransitionInv p`. -/
theorem aeval_charpoly_ngm_controlled_iff {p : GonorrhoeaParams} (S : ℝ)
    (h₁ : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0)
    (h₂ : p.μ + p.γ + p.α * (1 + p.k₂) ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) (z : ℂ) :
    Polynomial.aeval z (ngmNewInfections p S * ngmTransitionInv p).charpoly = 0 ↔
      z = 0 ∨ z = (effectiveReproductionNumber p S : ℂ) := by
  rw [charpoly_ngm_controlled S h₁ h₂ h₃]
  simp [mul_eq_zero, sub_eq_zero]

/-- Real root characterization of the characteristic polynomial of
`ngmNewInfections p S * ngmTransitionInv p`. -/
theorem eval_charpoly_ngm_controlled_iff {p : GonorrhoeaParams} (S : ℝ)
    (h₁ : p.β + p.μ + p.η * (1 + p.k₁) ≠ 0)
    (h₂ : p.μ + p.γ + p.α * (1 + p.k₂) ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) (r : ℝ) :
    Polynomial.eval r (ngmNewInfections p S * ngmTransitionInv p).charpoly = 0 ↔
      r = 0 ∨ r = effectiveReproductionNumber p S := by
  rw [charpoly_ngm_controlled S h₁ h₂ h₃]
  simp [mul_eq_zero, sub_eq_zero]

/-- Characteristic polynomial of the uncontrolled next-generation matrix
`ngmNewInfections (withoutControl p) S * ngmTransitionInv (withoutControl p)`. -/
theorem charpoly_ngm_uncontrolled {p : GonorrhoeaParams} (S : ℝ)
    (h₁ : p.β + p.μ + p.η ≠ 0)
    (h₂ : p.μ + p.γ + p.α ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) :
    (ngmNewInfections (withoutControl p) S * ngmTransitionInv (withoutControl p)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (basicReproductionNumber p S)) := by
  have h₁' : (withoutControl p).β + (withoutControl p).μ +
      (withoutControl p).η * (1 + (withoutControl p).k₁) ≠ 0 := by
    simpa using h₁
  have h₂' : (withoutControl p).μ + (withoutControl p).γ +
      (withoutControl p).α * (1 + (withoutControl p).k₂) ≠ 0 := by
    simpa using h₂
  have h₃' : (withoutControl p).μ + (withoutControl p).ω ≠ 0 := by
    simpa using h₃
  rw [charpoly_ngm_controlled S h₁' h₂' h₃', basicReproductionNumber_eq_withoutControl]

/-- Complex eigenvalue characterization of the uncontrolled next-generation matrix. -/
theorem aeval_charpoly_ngm_uncontrolled_iff {p : GonorrhoeaParams} (S : ℝ)
    (h₁ : p.β + p.μ + p.η ≠ 0)
    (h₂ : p.μ + p.γ + p.α ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) (z : ℂ) :
    Polynomial.aeval z
      (ngmNewInfections (withoutControl p) S * ngmTransitionInv (withoutControl p)).charpoly = 0 ↔
      z = 0 ∨ z = (basicReproductionNumber p S : ℂ) := by
  rw [charpoly_ngm_uncontrolled S h₁ h₂ h₃]
  simp [mul_eq_zero, sub_eq_zero]

/-- Real root characterization of the characteristic polynomial of the uncontrolled
next-generation matrix. -/
theorem eval_charpoly_ngm_uncontrolled_iff {p : GonorrhoeaParams} (S : ℝ)
    (h₁ : p.β + p.μ + p.η ≠ 0)
    (h₂ : p.μ + p.γ + p.α ≠ 0)
    (h₃ : p.μ + p.ω ≠ 0) (r : ℝ) :
    Polynomial.eval r
      (ngmNewInfections (withoutControl p) S * ngmTransitionInv (withoutControl p)).charpoly = 0 ↔
      r = 0 ∨ r = basicReproductionNumber p S := by
  rw [charpoly_ngm_uncontrolled S h₁ h₂ h₃]
  simp [mul_eq_zero, sub_eq_zero]

/-- Under biological parameters and `0 < S`, `effectiveReproductionNumber p S` never exceeds
`basicReproductionNumber p S`. -/
theorem effectiveReproductionNumber_le_basicReproductionNumber {p : GonorrhoeaParams} {S : ℝ}
    (hp : IsBiologicalParams p) (hS : 0 < S) :
    effectiveReproductionNumber p S ≤ basicReproductionNumber p S := by
  have hβ := bio_β hp; have hθ := bio_θ hp; have hμ := bio_μ hp
  have hη := bio_η hp; have hγ := bio_γ hp; have hα := bio_α hp
  have hk₁ := bio_k₁_nonneg hp; have hk₂ := bio_k₂_nonneg hp
  rw [effectiveReproductionNumber_def, basicReproductionNumber_def]
  have hnum : 0 ≤ p.β * p.θ * S := by positivity
  have hA₀ : 0 < p.β + p.μ + p.η := by positivity
  have hB₀ : 0 < p.μ + p.γ + p.α := by positivity
  have hA_le : p.β + p.μ + p.η ≤ p.β + p.μ + p.η * (1 + p.k₁) := by nlinarith
  have hB_le : p.μ + p.γ + p.α ≤ p.μ + p.γ + p.α * (1 + p.k₂) := by nlinarith
  have hden₀ : 0 < (p.β + p.μ + p.η) * (p.μ + p.γ + p.α) := mul_pos hA₀ hB₀
  have hden_le : (p.β + p.μ + p.η) * (p.μ + p.γ + p.α) ≤
      (p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) :=
    mul_le_mul hA_le hB_le hB₀.le (by positivity)
  exact div_le_div_of_nonneg_left hnum hden₀ hden_le

/-- Under biological parameters and `0 < S`, if at least one control parameter `k₁` or `k₂` is
strictly positive, then `effectiveReproductionNumber p S < basicReproductionNumber p S`. -/
theorem effectiveReproductionNumber_lt_basicReproductionNumber {p : GonorrhoeaParams} {S : ℝ}
    (hp : IsBiologicalParams p) (hS : 0 < S) (hk : 0 < p.k₁ ∨ 0 < p.k₂) :
    effectiveReproductionNumber p S < basicReproductionNumber p S := by
  have hβ := bio_β hp; have hθ := bio_θ hp; have hμ := bio_μ hp
  have hη := bio_η hp; have hγ := bio_γ hp; have hα := bio_α hp
  have hk₁ := bio_k₁_nonneg hp; have hk₂ := bio_k₂_nonneg hp
  rw [effectiveReproductionNumber_def, basicReproductionNumber_def]
  have hnum : 0 < p.β * p.θ * S := by positivity
  have hA₀ : 0 < p.β + p.μ + p.η := by positivity
  have hB₀ : 0 < p.μ + p.γ + p.α := by positivity
  have hA_le : p.β + p.μ + p.η ≤ p.β + p.μ + p.η * (1 + p.k₁) := by nlinarith
  have hB_le : p.μ + p.γ + p.α ≤ p.μ + p.γ + p.α * (1 + p.k₂) := by nlinarith
  have hden₀ : 0 < (p.β + p.μ + p.η) * (p.μ + p.γ + p.α) := mul_pos hA₀ hB₀
  have hden_lt : (p.β + p.μ + p.η) * (p.μ + p.γ + p.α) <
      (p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) := by
    rcases hk with hk₁' | hk₂'
    · have hA_lt : p.β + p.μ + p.η < p.β + p.μ + p.η * (1 + p.k₁) := by nlinarith
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hA_lt hB_le hA₀.le (by positivity)
    · have hB_lt : p.μ + p.γ + p.α < p.μ + p.γ + p.α * (1 + p.k₂) := by nlinarith
      exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hA_le hB_lt hA₀ (by positivity)
  exact div_lt_div_of_pos_left hnum hden₀ hden_lt

/-- At the disease-free equilibrium under biological parameters,
`effectiveReproductionNumberDFE p ≤ basicReproductionNumberDFE p`. -/
theorem effectiveReproductionNumberDFE_le_basicReproductionNumberDFE {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    effectiveReproductionNumberDFE p ≤ basicReproductionNumberDFE p :=
  effectiveReproductionNumber_le_basicReproductionNumber hp (dfeSusceptible_pos hp)

/-- At the disease-free equilibrium under biological parameters, if `0 < p.k₁ ∨ 0 < p.k₂`, then
`effectiveReproductionNumberDFE p < basicReproductionNumberDFE p`. -/
theorem effectiveReproductionNumberDFE_lt_basicReproductionNumberDFE {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk : 0 < p.k₁ ∨ 0 < p.k₂) :
    effectiveReproductionNumberDFE p < basicReproductionNumberDFE p :=
  effectiveReproductionNumber_lt_basicReproductionNumber hp (dfeSusceptible_pos hp) hk

/-- Under biological parameters, `0 < effectiveReproductionNumberDFE p`. -/
theorem effectiveReproductionNumberDFE_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < effectiveReproductionNumberDFE p := by
  rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def]
  exact div_pos (mul_pos (mul_pos (bio_β hp) (bio_θ hp)) (dfeSusceptible_pos hp))
    (mul_pos (latentRate_pos hp) (infRate_pos hp))

/-- Under biological parameters, `0 < basicReproductionNumberDFE p`. -/
theorem basicReproductionNumberDFE_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < basicReproductionNumberDFE p := by
  rw [basicReproductionNumberDFE_def, basicReproductionNumber_eq_withoutControl]
  exact effectiveReproductionNumberDFE_pos (withoutControl_isBiologicalParams hp)

end NextGenerationMatrix

/-! ### 3. Baseline Table 1 Rational Evaluations and Errata Counterexamples -/

section Table1Evaluations

/-- Exact rational value of `basicReproductionNumberDFE` at `table1Params`:
`R₀(E₀) = 209 / 3813`. -/
theorem table1_basicReproductionNumberDFE_eq :
    basicReproductionNumberDFE table1Params = 209 / 3813 := by
  rw [basicReproductionNumberDFE_eq, table1_σ, table1_β, table1_θ, table1_μ, table1_υ,
    table1_f, table1_α, table1_γ, table1_η]
  norm_num

/-- At `table1Params`, `0 < basicReproductionNumberDFE table1Params < 1`. -/
theorem table1_basicReproductionNumberDFE_lt_one :
    basicReproductionNumberDFE table1Params < 1 := by
  rw [table1_basicReproductionNumberDFE_eq]; norm_num

/-- Counterexample refuting the paper's reported decimal value `0.1566070960` for `R₀` at
`table1Params`. -/
theorem table1_basicReproductionNumberDFE_ne_paper :
    basicReproductionNumberDFE table1Params ≠ 1566070960 / 10 ^ 10 := by
  rw [table1_basicReproductionNumberDFE_eq]; norm_num

/-- Exact rational value of `effectiveReproductionNumberDFE` at `table1Params`:
`R_e(E₀) = 209 / 6156`. -/
theorem table1_effectiveReproductionNumberDFE_eq :
    effectiveReproductionNumberDFE table1Params = 209 / 6156 := by
  rw [effectiveReproductionNumberDFE_eq, table1_σ, table1_β, table1_θ, table1_μ, table1_υ,
    table1_f, table1_α, table1_k₂, table1_γ, table1_η, table1_k₁]
  norm_num

/-- At `table1Params`, `effectiveReproductionNumberDFE table1Params <
basicReproductionNumberDFE table1Params`. -/
theorem table1_effectiveReproductionNumberDFE_lt_basic :
    effectiveReproductionNumberDFE table1Params < basicReproductionNumberDFE table1Params := by
  rw [table1_effectiveReproductionNumberDFE_eq, table1_basicReproductionNumberDFE_eq]; norm_num

/-- Enhanced control configuration from Figure 4 (`k₁ = 0.7`, `k₂ = 0.9`). -/
noncomputable def fig4ControlParams : GonorrhoeaParams :=
  { table1Params with k₁ := 7 / 10, k₂ := 9 / 10 }

/-- Under the Figure 4 control parameters (`k₁ = 0.7`, `k₂ = 0.9`), the effective reproduction
number satisfies `0 < R_e(fig4ControlParams) < R_e(table1Params) < R₀(table1Params) < 1`. -/
theorem fig4ControlParams_re_lt :
    0 < effectiveReproductionNumberDFE fig4ControlParams ∧
      effectiveReproductionNumberDFE fig4ControlParams <
        effectiveReproductionNumberDFE table1Params := by
  rw [effectiveReproductionNumberDFE_eq, table1_effectiveReproductionNumberDFE_eq]
  dsimp [fig4ControlParams]
  rw [table1_σ, table1_β, table1_θ, table1_μ, table1_υ, table1_f, table1_α, table1_γ, table1_η]
  constructor <;> norm_num

/-- Counterexample refuting the paper's reported decimal value `0.09700176367` for `R_e` at
`table1Params`. -/
theorem table1_effectiveReproductionNumberDFE_ne_paper :
    effectiveReproductionNumberDFE table1Params ≠ 9700176367 / 10 ^ 11 := by
  rw [table1_effectiveReproductionNumberDFE_eq]; norm_num

/-- Counterexample refuting the unparenthesized numerator `(σ * β * θ * (μ + υ) - μ * f)` in
`(3.1)` at `table1Params` (where it evaluates to `-45200 / 3813 < 0` rather than
`209 / 3813`). -/
theorem table1_paper31_unparenthesized_ne :
    (table1Params.σ * table1Params.β * table1Params.θ *
        (table1Params.μ + table1Params.υ) - table1Params.μ * table1Params.f) /
      (table1Params.μ * (table1Params.μ + table1Params.α + table1Params.γ) *
        (table1Params.μ + table1Params.β + table1Params.η) *
        (table1Params.μ + table1Params.υ)) ≠
      basicReproductionNumberDFE table1Params := by
  rw [table1_basicReproductionNumberDFE_eq, table1_σ, table1_β, table1_θ, table1_μ, table1_υ,
    table1_f, table1_α, table1_γ, table1_η]
  norm_num

/-- Published uncontrolled transition inverse candidate `V⁻¹` from Section 3 of the paper, whose
`(2, 0)` entry omits `(β + μ + η)` from the denominator. -/
noncomputable def paperVInv (p : GonorrhoeaParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / (p.β + p.μ + p.η)
    | 1, 0 => p.β / ((p.β + p.μ + p.η) * (p.μ + p.α + p.γ))
    | 1, 1 => 1 / (p.μ + p.γ + p.α)
    | 2, 0 => (p.α * p.β + p.η * (p.μ + p.α + p.γ)) / ((p.μ + p.α + p.γ) * (p.μ + p.ω))
    | 2, 1 => p.α / ((p.μ + p.γ + p.α) * (p.μ + p.ω))
    | 2, 2 => 1 / (p.μ + p.ω)
    | _, _ => 0

/-- Defining equality for `paperVInv`. -/
theorem paperVInv_def (p : GonorrhoeaParams) :
    paperVInv p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 / (p.β + p.μ + p.η)
        | 1, 0 => p.β / ((p.β + p.μ + p.η) * (p.μ + p.α + p.γ))
        | 1, 1 => 1 / (p.μ + p.γ + p.α)
        | 2, 0 => (p.α * p.β + p.η * (p.μ + p.α + p.γ)) / ((p.μ + p.α + p.γ) * (p.μ + p.ω))
        | 2, 1 => p.α / ((p.μ + p.γ + p.α) * (p.μ + p.ω))
        | 2, 2 => 1 / (p.μ + p.ω)
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `paperVInv`. -/
@[simp, grind =]
theorem paperVInv_apply (p : GonorrhoeaParams) (i j : Fin 3) :
    paperVInv p i j =
      match i, j with
      | 0, 0 => 1 / (p.β + p.μ + p.η)
      | 1, 0 => p.β / ((p.β + p.μ + p.η) * (p.μ + p.α + p.γ))
      | 1, 1 => 1 / (p.μ + p.γ + p.α)
      | 2, 0 => (p.α * p.β + p.η * (p.μ + p.α + p.γ)) / ((p.μ + p.α + p.γ) * (p.μ + p.ω))
      | 2, 1 => p.α / ((p.μ + p.γ + p.α) * (p.μ + p.ω))
      | 2, 2 => 1 / (p.μ + p.ω)
      | _, _ => 0 := rfl

/-- Counterexample refuting the paper's published `V⁻¹` matrix at `withoutControl table1Params`:
the `(2, 0)` entry of the right-inverse product is nonzero. -/
theorem table1_paperVInv_not_right_inv :
    ngmTransition (withoutControl table1Params) * paperVInv (withoutControl table1Params) ≠ 1 := by
  intro h
  have h20 : (ngmTransition (withoutControl table1Params) *
      paperVInv (withoutControl table1Params)) 2 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0 := by
    rw [h]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, ngmTransition_apply, paperVInv_apply,
    withoutControl_η, withoutControl_k₁, withoutControl_α, withoutControl_k₂,
    withoutControl_μ, withoutControl_ω, withoutControl_β, withoutControl_γ,
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] at h20
  rw [table1_η, table1_β, table1_μ, table1_α, table1_γ, table1_ω] at h20
  norm_num at h20

end Table1Evaluations

end Papers.arxiv_2209_15419
end
