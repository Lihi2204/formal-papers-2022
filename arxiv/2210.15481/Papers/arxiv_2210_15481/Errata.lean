module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, Jorge Arroyo-Esquivel, and
   Juan Gabriel Calvo, "A mathematical model with nonlinear relapse: conditions for a
   forward-backward bifurcation", arXiv:2210.15481 (2022-10-17),
   https://arxiv.org/abs/2210.15481. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_15481.AddictionFree
public import Papers.arxiv_2210_15481.BifurcationRegions
public import Papers.arxiv_2210_15481.QuadraticCase

import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Compiled-Source Statement Discrepancies and Formal Counterexamples

This module collects compiling Lean 4 counterexamples on genuine canonical carriers satisfying all
standing parameter assumptions of *A mathematical model with nonlinear relapse: conditions for a
forward-backward bifurcation* (`arXiv:2210.15481`, `JBD.tex`),
including `RelapseParams.IsNonneg` and `R₀ < R_φ`:

1. **Section 3.2.1 (`JBD.tex`, line 244, `ν = 0`)**:
   `Papers.arxiv_2210_15481.erratum_sec321_nu_zero_counterexample` shows that `R_c < R₀ < 1` and
   `1 < R_φ` do not guarantee two positive equilibria without `1 < R_φ * (1 - R_μ)`; repaired in
   `Papers.arxiv_2210_15481.two_pos_equilibria_nu_zero_iff`.
2. **Theorem `\ref{prop3}` (`JBD.tex`, lines 332–337, `ν > 0`)**:
   `Papers.arxiv_2210_15481.erratum_prop3_R0_eq_one_and_fold_counterexample` exhibits two distinct
   positive endemic equilibria in `ODE.massSimplex (Fin 3) 1` both at `R₀ = 1`
   (`paperFig2Params (19 / 60)`) and at the upper saddle-node fold `1 < R₀ = R₀^* < R_φ`;
   repaired in `Papers.arxiv_2210_15481.two_pos_roots_iff_thresholds`.
3. **Positive-fold existence and proof of Theorem `\ref{prop5}` (`JBD.tex`, lines 298, 354–359)**:
   `Papers.arxiv_2210_15481.erratum_prop5_no_pos_folds_and_three_real_roots` proves that (a)
   `ν > 0` and `1 < R_φ` do not imply the existence of positive double-root thresholds `R_c < R₀^*`
   (`wronskianPoly < 0` everywhere on `[0, ∞)` for `⟨4, 1, 1, 21 / 10, 1 / 2, 4 / 5⟩`), and (b)
   for `ν = 1 / 20` on the Figure 2 rates with `1 < R₀ = 22 / 19 < R_φ`, there is no positive
   local maximum `R₀^*` yet `cubicPoly` has three distinct real roots (two negative, one positive),
   refuting the single-real-root step of the proof (`JBD.tex`, line 358); repaired in
   `Papers.arxiv_2210_15481.unique_pos_root_of_forall_wronskian_lt`.
4. **Theorem 3.1 (`JBD.tex`, lines 168–170, 200)**:
   `Papers.arxiv_2210_15481.erratum_thm31_R0_eq_one_simplex_stable` proves that at `R₀ = 1` with
   `β = 2, μ = γ = 1, φ = 11 / 5, κ = 1, ν = 4 / 5` (`R₀ < R_φ`), the addiction-free equilibrium
   `afe` is both Lyapunov stable and locally asymptotically attractive along `relapseFlow` on
   `ODE.massSimplex (Fin 3) 1`, refuting the nonlinear `"only if"` direction at `R₀ = 1`; the
   exact equivalence holds for Hurwitz spectral stability
   (`Papers.arxiv_2210_15481.isHurwitzStable_jacobianAFE_iff`).

## Main declarations

- `Papers.arxiv_2210_15481.erratum_sec321_nu_zero_counterexample`
- `Papers.arxiv_2210_15481.erratum_prop3_R0_eq_one_and_fold_counterexample`
- `Papers.arxiv_2210_15481.erratum_prop5_no_pos_folds_and_three_real_roots`
- `Papers.arxiv_2210_15481.erratum_thm31_R0_eq_one_simplex_stable`

## Source correspondence

- `JBD.tex`:
  - Section 3.2.1 (line 244): `Papers.arxiv_2210_15481.erratum_sec321_nu_zero_counterexample`.
  - Section 3.2.2, Theorem  (lines 332–337):
    `Papers.arxiv_2210_15481.erratum_prop3_R0_eq_one_and_fold_counterexample`.
  - Section 3.2.2, line 298 and Theorem  (lines 354–359):
    `Papers.arxiv_2210_15481.erratum_prop5_no_pos_folds_and_three_real_roots`.
  - Section 3.1, Theorem 3.1 (lines 168–170, 200):
    `Papers.arxiv_2210_15481.erratum_thm31_R0_eq_one_simplex_stable`.

## Formalization Notes

See `README.md#formalization-notes` for full details on each verified discrepancy.
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. Section 3.2.1 (`ν = 0`, line 244) -/

/-- Counterexample to the unqualified `R_c < R₀ < 1 →` two positive endemic equilibria claim
under every standing hypothesis (`IsNonneg`, `ν = 0`, `1 < R_φ`, `R₀ < R_φ`):
`p = ⟨1, 1/2, 1/2, 9/8, 19/20, 0⟩` satisfies `RcQuad p < R₀ p < 1` yet has zero positive
endemic equilibria. -/
theorem erratum_sec321_nu_zero_counterexample :
    let p : RelapseParams := ⟨1, 1 / 2, 1 / 2, 9 / 8, 19 / 20, 0⟩
    p.IsNonneg ∧ p.ν = 0 ∧ 1 < Rphi p ∧ R0 p < Rphi p ∧
      RcQuad p < R0 p ∧ R0 p < 1 ∧
      (∀ a : ℝ, 0 < a → quadPoly p a ≠ 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        x ∈ ODE.massSimplex (Fin 3) 1 → 0 < x 1 → rescaledRHS p x ≠ 0 := by
  dsimp only
  obtain ⟨hp, hν, h1Rφ, hRφ, hRc, hR0, hq, hres⟩ := counterexample_line244_no_pos_equilibria
  exact ⟨hp, hν, h1Rφ, hRφ, hRc, hR0, hq, fun x _ hx1 ↦ hres x hx1⟩

/-! ### 2. Theorem `\ref{prop3}` (`ν > 0`, lines 332–337) -/

private lemma R0Curve_eq_of_same_ratios {p₁ p₂ : RelapseParams}
    (hRμ : Rmu p₁ = Rmu p₂) (hRφ : Rphi p₁ = Rphi p₂) (hν : p₁.ν = p₂.ν) (a : ℝ) :
    R0Curve p₁ a = R0Curve p₂ a := by
  rw [R0Curve_def, R0Curve_def, aPoly_eval, aPoly_eval, qPoly_eval, qPoly_eval,
    bPoly_eval, bPoly_eval, hRμ, hRφ, hν]

private lemma wronskianPoly_eval_eq_of_same_ratios {p₁ p₂ : RelapseParams}
    (hRμ : Rmu p₁ = Rmu p₂) (hRφ : Rphi p₁ = Rphi p₂) (hν : p₁.ν = p₂.ν) (a : ℝ) :
    (wronskianPoly p₁).eval a = (wronskianPoly p₂).eval a := by
  rw [wronskianPoly_eval, wronskianPoly_eval, aPoly_eval, aPoly_eval, bPoly_eval, bPoly_eval,
    qPoly_eval, qPoly_eval, hRμ, hRφ, hν]

/-- Counterexample showing that strict `R₀ < 1` is not necessary for two positive endemic
equilibria when `0 < ν`, satisfying all standing hypotheses (`IsNonneg`, `0 < ν`, `R₀ < R_φ`,
`1 < R_φ`):
1. At the threshold `R₀ = 1` (`paperFig2Params (19 / 60)`), there exist two distinct positive
   endemic equilibria in `ODE.massSimplex (Fin 3) 1`.
2. At the upper positive saddle-node fold `1 < R₀ = R₀^* < R_φ` (on the `paperFig2Params` ray),
   there likewise exist two distinct positive endemic equilibria in `ODE.massSimplex (Fin 3) 1`. -/
theorem erratum_prop3_R0_eq_one_and_fold_counterexample :
    (let p := paperFig2Params (19 / 60)
    p.IsNonneg ∧ 0 < p.ν ∧ R0 p < Rphi p ∧ 1 < Rphi p ∧ R0 p = 1 ∧
      ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3), x₁ ≠ x₂ ∧
        x₁ ∈ ODE.massSimplex (Fin 3) 1 ∧ x₂ ∈ ODE.massSimplex (Fin 3) 1 ∧
        0 < x₁ 1 ∧ 0 < x₂ 1 ∧ rescaledRHS p x₁ = 0 ∧ rescaledRHS p x₂ = 0) ∧
    (∃ p : RelapseParams,
      p.IsNonneg ∧ 0 < p.ν ∧ R0 p < Rphi p ∧ 1 < Rphi p ∧ 1 < R0 p ∧
        ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3), x₁ ≠ x₂ ∧
          x₁ ∈ ODE.massSimplex (Fin 3) 1 ∧ x₂ ∈ ODE.massSimplex (Fin 3) 1 ∧
          0 < x₁ 1 ∧ 0 < x₂ 1 ∧ rescaledRHS p x₁ = 0 ∧ rescaledRHS p x₂ = 0) := by
  constructor
  · dsimp only
    set p := paperFig2Params (19 / 60)
    have hspec := paperFig2Params_spec (κ := 19 / 60) ⟨by norm_num, by norm_num⟩
    obtain ⟨hR0, hRφ, r₁, r₂, hr₁, hr₁₂, hiff⟩ := paperFig2_boundary_R0_one_witness
    have hm₁ := (endemicPointNuPos_mem_massSimplex hspec.1.2.1 hspec.1.2.2.1 hspec.1.2.2.2.1
      hspec.1.1 hspec.1.2.2.2.2.1.1 hspec.1.2.2.2.2.2.1 hr₁
      ((hiff r₁).mpr (Or.inl rfl)).2).2
    have hm₂ := (endemicPointNuPos_mem_massSimplex hspec.1.2.1 hspec.1.2.2.1 hspec.1.2.2.2.1
      hspec.1.1 hspec.1.2.2.2.2.1.1 hspec.1.2.2.2.2.2.1 (lt_trans hr₁ hr₁₂)
      ((hiff r₂).mpr (Or.inr rfl)).2).2
    have he₁ : rescaledRHS p (endemicPointNuPos p r₁) = 0 :=
      (endemic_nu_pos_iff hspec.1.2.1 hspec.1.2.2.1 hspec.1.2.2.2.1 hspec.1.1
        hspec.1.2.2.2.2.1.1 hspec.1.2.2.2.2.2.1 (by simpa using hr₁)).mpr
        ⟨rfl, ((hiff r₁).mpr (Or.inl rfl)).2⟩
    have he₂ : rescaledRHS p (endemicPointNuPos p r₂) = 0 :=
      (endemic_nu_pos_iff hspec.1.2.1 hspec.1.2.2.1 hspec.1.2.2.2.1 hspec.1.1
        hspec.1.2.2.2.2.1.1 hspec.1.2.2.2.2.2.1 (by simpa using lt_trans hr₁ hr₁₂)).mpr
        ⟨rfl, ((hiff r₂).mpr (Or.inr rfl)).2⟩
    have hne : endemicPointNuPos p r₁ ≠ endemicPointNuPos p r₂ := fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      simp at hc
      linarith
    have hR0_lt_Rφ : R0 p < Rphi p := by rw [hR0, hspec.2.2]; norm_num
    refine ⟨hspec.1, by norm_num [p, paperFig2Params_def], hR0_lt_Rφ, hRφ, hR0,
      endemicPointNuPos p r₁, endemicPointNuPos p r₂, hne, hm₁, hm₂,
      by simpa using hr₁, by simpa using lt_trans hr₁ hr₁₂, he₁, he₂⟩
  · obtain ⟨a₁, _, a₂, _, hfb1, _, _, _, h963, hStar_lt⟩ := paperFig2_thresholds 1
    let rStar : ℝ := R0Curve (paperFig2Params 1) a₁
    have hrStar_lo : 963 / 950 < rStar := h963
    have hrStar_hi : rStar < 20 / 19 := hStar_lt
    let κStar : ℝ := (19 / 60) * rStar
    have hκStar_mem : κStar ∈ Icc 0 1 := ⟨by dsimp [κStar]; linarith, by dsimp [κStar]; linarith⟩
    set p := paperFig2Params κStar
    have hspec := paperFig2Params_spec hκStar_mem
    have hspec1 := paperFig2Params_spec (κ := 1) ⟨zero_le_one, le_rfl⟩
    have hR0_eq : R0 p = rStar := by
      rw [R0_def]
      simp only [p, paperFig2Params_def, κStar]
      ring
    have hRμ_eq : Rmu (paperFig2Params 1) = Rmu p := hspec1.2.1.trans hspec.2.1.symm
    have hRφ_eq : Rphi (paperFig2Params 1) = Rphi p := hspec1.2.2.trans hspec.2.2.symm
    have hν_eq : (paperFig2Params 1).ν = p.ν := by
      simp only [p, paperFig2Params_def]
    have haMax_eq : aMax (paperFig2Params 1) = aMax p := by
      rw [aMax_def, aMax_def, hRμ_eq, hRφ_eq]
    have hfb : IsForwardBackwardThresholds p a₁ a₂ := by
      rw [isForwardBackwardThresholds_iff, ← haMax_eq,
        ← wronskianPoly_eval_eq_of_same_ratios hRμ_eq hRφ_eq hν_eq a₁,
        ← wronskianPoly_eval_eq_of_same_ratios hRμ_eq hRφ_eq hν_eq a₂]
      exact hfb1
    have hR0_eq_curve : R0 p = R0Curve p a₁ := by
      rw [hR0_eq, ← R0Curve_eq_of_same_ratios hRμ_eq hRφ_eq hν_eq a₁]
    have h1_lt_R0 : 1 < R0 p := by rw [hR0_eq]; linarith
    have hRφ_gt : 1 < Rphi p := by rw [hspec.2.2]; norm_num
    have hμ : 0 < p.μ := hspec.1.2.1
    have hγ : 0 < p.γ := by simp only [p, paperFig2Params_def]; norm_num
    have hφ : 0 < p.φ := by simp only [p, paperFig2Params_def]; norm_num
    have hβ : 0 ≤ p.β := hspec.1.1
    have hκ : 0 ≤ p.κ := hκStar_mem.1
    have hν : 0 < p.ν := by simp only [p, paperFig2Params_def]; norm_num
    obtain ⟨r₁, r₂, hr₁, hr₁₂, hiff⟩ := (two_pos_roots_iff_thresholds hμ hγ hφ hβ hκ hν hfb).mpr
      ⟨hRφ_gt, Or.inr (Or.inr ⟨h1_lt_R0, Or.inr hR0_eq_curve⟩)⟩
    have hm₁ := (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le hr₁
      ((hiff r₁).mpr (Or.inl rfl)).2).2
    have hm₂ := (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le
      (lt_trans hr₁ hr₁₂) ((hiff r₂).mpr (Or.inr rfl)).2).2
    have he₁ : rescaledRHS p (endemicPointNuPos p r₁) = 0 :=
      (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using hr₁)).mpr
        ⟨rfl, ((hiff r₁).mpr (Or.inl rfl)).2⟩
    have he₂ : rescaledRHS p (endemicPointNuPos p r₂) = 0 :=
      (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le
        (by simpa using lt_trans hr₁ hr₁₂)).mpr ⟨rfl, ((hiff r₂).mpr (Or.inr rfl)).2⟩
    have hne : endemicPointNuPos p r₁ ≠ endemicPointNuPos p r₂ := fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      simp at hc
      linarith
    have hR0_lt_Rφ : R0 p < Rphi p := by rw [hR0_eq, hspec.2.2]; linarith
    exact ⟨p, hspec.1, hν, hR0_lt_Rφ, hRφ_gt, h1_lt_R0,
      endemicPointNuPos p r₁, endemicPointNuPos p r₂, hne, hm₁, hm₂,
      by simpa using hr₁, by simpa using lt_trans hr₁ hr₁₂, he₁, he₂⟩

/-! ### 3. Threshold Existence and Theorem `\ref{prop5}` Proof (`JBD.tex`, lines 298, 354–359) -/

/-- Counterexamples under all standing assumptions (`IsNonneg`, `0 < ν`, `1 < R_φ`, `R₀ < R_φ`):
1. With `p₁ = ⟨4, 1, 1, 21 / 10, 1 / 2, 4 / 5⟩`, `0 < ν` and `1 < R_φ = 21 / 20`, yet
   `wronskianPoly p₁` is strictly negative on all of `[0, ∞)` (so `R0Curve p₁` has no positive
   critical points or double-root thresholds `R_c, R₀^*` at all).
2. With `p₂ = ⟨9/1000, 15/100000, 27/10000, 44/10000, 11/30, 1/20⟩`, `0 < ν`, `1 < R_φ`, and
   `1 < R₀ = 22 / 19 < R_φ`, no 2-fold thresholds `(R_c, R₀^*)` exist
   (`0 < (wronskianPoly p₂).eval 0`) yet `cubicPoly p₂` has three distinct real roots (two negative
   and one positive). -/
theorem erratum_prop5_no_pos_folds_and_three_real_roots :
    (let p₁ : RelapseParams := ⟨4, 1, 1, 21 / 10, 1 / 2, 4 / 5⟩
    p₁.IsNonneg ∧ 0 < p₁.ν ∧ 1 < Rphi p₁ ∧ R0 p₁ < Rphi p₁ ∧
      (∀ a : ℝ, 0 ≤ a → (wronskianPoly p₁).eval a < 0) ∧
      ¬ ∃ a₁ a₂, IsForwardBackwardThresholds p₁ a₁ a₂) ∧
    (let p₂ : RelapseParams := ⟨9 / 1000, 15 / 100000, 27 / 10000, 44 / 10000, 11 / 30, 1 / 20⟩
    p₂.IsNonneg ∧ 0 < p₂.ν ∧ 1 < Rphi p₂ ∧ 1 < R0 p₂ ∧ R0 p₂ < Rphi p₂ ∧
      (¬ ∃ a₁ a₂, IsForwardBackwardThresholds p₂ a₁ a₂) ∧
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧ 0 < r₃ ∧
        cubicPoly p₂ r₁ = 0 ∧ cubicPoly p₂ r₂ = 0 ∧ cubicPoly p₂ r₃ = 0) := by
  constructor
  · dsimp only
    set p₁ : RelapseParams := ⟨4, 1, 1, 21 / 10, 1 / 2, 4 / 5⟩
    have hp₁ : p₁.IsNonneg := by
      rw [RelapseParams.isNonneg_iff]
      refine ⟨by norm_num [p₁], by norm_num [p₁], by norm_num [p₁], by norm_num [p₁],
        ⟨by norm_num [p₁], by norm_num [p₁]⟩, ⟨by norm_num [p₁], by norm_num [p₁]⟩⟩
    have hRμ : Rmu p₁ = 1 / 2 := by rw [Rmu_def]; simp only [p₁]; norm_num
    have hRφ : Rphi p₁ = 21 / 20 := by rw [Rphi_def]; simp only [p₁]; norm_num
    have hR0 : R0 p₁ = 1 := by rw [R0_def]; simp only [p₁]; norm_num
    have hW_eval : ∀ a : ℝ, (wronskianPoly p₁).eval a =
        -(268569 / 320000 : ℝ) * a ^ 4 - (34839 / 16000) * a ^ 3 -
          (54789 / 32000) * a ^ 2 - (987 / 1600) * a - 7 / 64 := fun a ↦ by
      rw [wronskianPoly_eval, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ]
      have hν : p₁.ν = 4 / 5 := rfl
      rw [hν]
      ring
    have hW_neg : ∀ a : ℝ, 0 ≤ a → (wronskianPoly p₁).eval a < 0 := fun a ha ↦ by
      rw [hW_eval a]
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha 3
      have ha4 : 0 ≤ a ^ 4 := pow_nonneg ha 4
      linarith
    refine ⟨hp₁, by norm_num [p₁], by rw [hRφ]; norm_num, by rw [hR0, hRφ]; norm_num, hW_neg, ?_⟩
    rintro ⟨a₁, a₂, hfb⟩
    exact (hW_neg a₁ hfb.1.le).ne hfb.2.2.2.1
  · dsimp only
    set p₂ : RelapseParams := ⟨9 / 1000, 15 / 100000, 27 / 10000, 44 / 10000, 11 / 30, 1 / 20⟩
    have hp₂ : p₂.IsNonneg := by
      rw [RelapseParams.isNonneg_iff]
      refine ⟨by norm_num [p₂], by norm_num [p₂], by norm_num [p₂], by norm_num [p₂],
        ⟨by norm_num [p₂], by norm_num [p₂]⟩, ⟨by norm_num [p₂], by norm_num [p₂]⟩⟩
    have hRμ : Rmu p₂ = 1 / 19 := by rw [Rmu_def]; simp only [p₂]; norm_num
    have hRφ : Rphi p₂ = 88 / 57 := by rw [Rphi_def]; simp only [p₂]; norm_num
    have hR0 : R0 p₂ = 22 / 19 := by rw [R0_def]; simp only [p₂]; norm_num
    have hν : p₂.ν = 1 / 20 := rfl
    have hW0_pos : 0 < (wronskianPoly p₂).eval 0 := by
      rw [wronskianPoly_eval, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]
      norm_num
    have hno_fb : ¬ ∃ a₁ a₂, IsForwardBackwardThresholds p₂ a₁ a₂ := by
      rintro ⟨a₁, a₂, hfb⟩
      have hneg := (wronskianPoly_signs_of_thresholds (by rw [hRφ]; norm_num)
        (by rw [hRμ]; constructor <;> norm_num) (by rw [hν]; norm_num) hfb).1
      exact absurd (hneg 0 ⟨le_rfl, hfb.1⟩) (not_lt.mpr hW0_pos.le)
    have hcont : ContinuousOn (cubicPoly p₂) univ := by
      have h : cubicPoly p₂ = fun a ↦ (cubicPolynomial p₂).eval a :=
        funext fun a ↦ (cubicPolynomial_eval p₂ a).symm
      rw [h]
      exact (cubicPolynomial p₂).continuousOn
    have hm1 : cubicPoly p₂ (-1) < 0 := by
      rw [cubicPoly_def, cubicCoeff3_def, cubicCoeff2_def, cubicCoeff1_def, cubicCoeff0_def,
        hRμ, hRφ, hR0, hν]
      norm_num
    have hm02 : 0 < cubicPoly p₂ (-1 / 50) := by
      rw [cubicPoly_def, cubicCoeff3_def, cubicCoeff2_def, cubicCoeff1_def, cubicCoeff0_def,
        hRμ, hRφ, hR0, hν]
      norm_num
    have h0 : cubicPoly p₂ 0 < 0 := by
      rw [cubicPoly_eval_zero, hRμ, hR0]
      norm_num
    have h1 : 0 < cubicPoly p₂ 1 := by
      rw [cubicPoly_def, cubicCoeff3_def, cubicCoeff2_def, cubicCoeff1_def, cubicCoeff0_def,
        hRμ, hRφ, hR0, hν]
      norm_num
    obtain ⟨r₁, hr₁, hrr₁⟩ :=
      intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 50) (hcont.mono (subset_univ _))
        ⟨hm1, hm02⟩
    obtain ⟨r₂, hr₂, hrr₂⟩ :=
      intermediate_value_Ioo' (by norm_num : (-1 / 50 : ℝ) ≤ 0) (hcont.mono (subset_univ _))
        ⟨h0, hm02⟩
    obtain ⟨r₃, hr₃, hrr₃⟩ :=
      intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) (hcont.mono (subset_univ _)) ⟨h0, h1⟩
    exact ⟨hp₂, by norm_num, by rw [hRφ]; norm_num, by rw [hR0]; norm_num,
      by rw [hR0, hRφ]; norm_num, hno_fb,
      r₁, r₂, r₃, lt_trans hr₁.2 hr₂.1, hr₂.2, hr₃.1, hrr₁, hrr₂, hrr₃⟩

/-! ### 4. Theorem 3.1 (`R₀ = 1` forward-regime simplex stability, `JBD.tex`, lines 168–170) -/

private lemma thm31_counterexample_a_deriv_bound {u : EuclideanSpace ℝ (Fin 3)}
    (hu_mem : u ∈ ODE.massSimplex (Fin 3) 1) (hu2 : u 2 ≤ 1 / 2) :
    let p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
    rescaledRHS p u 1 ≤ -(10 / 7 : ℝ) * (u 1) ^ 2 := by
  dsimp only
  set p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
  have hu_nn : ∀ i, 0 ≤ u i := hu_mem.1
  have hu_sum : u 0 + u 1 + u 2 = 1 := by
    have hs := hu_mem.2
    rw [Fin.sum_univ_three] at hs
    exact hs
  have hs_eq : u 0 = 1 - u 1 - u 2 := by linarith
  have hden_ge : 1 ≤ 1 + (4 / 5 : ℝ) * u 2 := by linarith [hu_nn 2]
  have hden_pos : 0 < 1 + (4 / 5 : ℝ) * u 2 := by linarith
  have hden_le : 1 + (4 / 5 : ℝ) * u 2 ≤ 7 / 5 := by linarith
  have hrhs : rescaledRHS p u 1 =
      u 1 * ((-2 * u 1 - (7 / 5) * u 2 + (44 / 25) * u 2 ^ 2) / (1 + (4 / 5) * u 2)) := by
    rw [rescaledRHS_apply_one, rescaledReducingFactor_def]
    have hpβ : p.β = 2 := rfl
    have hpκ : p.κ = 1 := rfl
    have hpν : p.ν = 4 / 5 := rfl
    have hpφ : p.φ = 11 / 5 := rfl
    have hpμ : p.μ = 1 := rfl
    have hpγ : p.γ = 1 := rfl
    rw [hpβ, hpκ, hpν, hpφ, hpμ, hpγ, hs_eq]
    have hden5 : (5 : ℝ) + 4 * u 2 ≠ 0 := by linarith
    field_simp [hden_pos.ne', hden5]
    ring
  have hquad : -(7 / 5 : ℝ) * u 2 + (44 / 25) * u 2 ^ 2 ≤ 0 := by
    have hfac : -(7 / 5 : ℝ) * u 2 + (44 / 25) * u 2 ^ 2 = u 2 * (44 / 25 * u 2 - 7 / 5) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (hu_nn 2) (by linarith)
  have hnum : -2 * u 1 ^ 2 / (1 + (4 / 5 : ℝ) * u 2) ≤ -(10 / 7) * u 1 ^ 2 := by
    have hinv : (5 / 7 : ℝ) ≤ 1 / (1 + (4 / 5 : ℝ) * u 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hmul : 2 * u 1 ^ 2 * (5 / 7) ≤ 2 * u 1 ^ 2 * (1 / (1 + (4 / 5 : ℝ) * u 2)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith [show -2 * u 1 ^ 2 / (1 + (4 / 5 : ℝ) * u 2) =
        -(2 * u 1 ^ 2 * (1 / (1 + (4 / 5 : ℝ) * u 2))) by ring,
      show -(10 / 7 : ℝ) * u 1 ^ 2 = -(2 * u 1 ^ 2 * (5 / 7)) by ring]
  have hsplit : u 1 * ((-2 * u 1 - (7 / 5) * u 2 + (44 / 25) * u 2 ^ 2) / (1 + (4 / 5) * u 2)) =
      -2 * u 1 ^ 2 / (1 + (4 / 5 : ℝ) * u 2) +
        u 1 * (-(7 / 5) * u 2 + (44 / 25) * u 2 ^ 2) / (1 + (4 / 5) * u 2) := by
    ring
  have hrest : u 1 * (-(7 / 5) * u 2 + (44 / 25) * u 2 ^ 2) / (1 + (4 / 5) * u 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hu_nn 1) hquad) hden_pos.le
  rw [hrhs, hsplit]
  linarith

private lemma first_hit_contradiction {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 < B)
    (hderiv : ∀ t > 0, (∀ s ∈ Icc 0 t, f s ≤ B) → f t = B → ∃ d < 0, HasDerivAt f d t) :
    ∀ t ≥ (0 : ℝ), f t < B := by
  intro t ht
  by_contra hge
  push Not at hge
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ B ≤ f s}
  have hS_ne : S.Nonempty := ⟨t, ht, hge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  have hS_closed : IsClosed S := by
    rw [show S = Ici (0 : ℝ) ∩ f ⁻¹' Ici B by ext s; simp [S]]
    exact hf_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  set t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ by
    have : B ≤ f 0 := h0 ▸ ht₁_mem.2
    linarith
  have hf_t₁ : f t₁ = B := by
    by_contra hne
    have hgt : B < f t₁ := lt_of_le_of_ne ht₁_mem.2 (Ne.symm hne)
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo ht₁_pos.le
      (hf_cont.mono Icc_subset_Ici_self) ⟨hf0, hgt⟩
    have hs_pos : 0 ≤ s := hs.1.le
    have hs_mem : s ∈ S := ⟨hs_pos, hfs.ge⟩
    have hle : t₁ ≤ s := csInf_le hS_bdd hs_mem
    linarith [hs.2]
  have ht₁_le : ∀ s ∈ Icc 0 t₁, f s ≤ B := fun s hs ↦ by
    by_contra hgt
    push Not at hgt
    have hsS : s ∈ S := ⟨hs.1, hgt.le⟩
    have hlt : s < t₁ := lt_of_le_of_ne hs.2 fun hEq ↦ by
      have : B < f t₁ := hEq ▸ hgt
      linarith [hf_t₁]
    have hle : t₁ ≤ s := csInf_le hS_bdd hsS
    linarith
  obtain ⟨d, hd_neg, hdt₁⟩ := hderiv t₁ ht₁_pos ht₁_le hf_t₁
  have hslope_left := (hasDerivAt_iff_tendsto_slope.mp hdt₁).mono_left
    (nhdsWithin_mono t₁ (fun x (hx : x ∈ Iio t₁) ↦ hx.ne))
  have hev : ∀ᶠ x in 𝓝[<] t₁, (x - t₁)⁻¹ * (f x - f t₁) < 0 :=
    hslope_left (Iio_mem_nhds hd_neg)
  obtain ⟨x, hx_slope, hx_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT ht₁_pos)).exists
  have hsub_neg : x - t₁ < 0 := sub_neg.mpr hx_Ioo.2
  have hfx_gt : f t₁ < f x := by
    have hmul := mul_pos_of_neg_of_neg hsub_neg hx_slope
    rwa [mul_inv_cancel_left₀ hsub_neg.ne, sub_pos] at hmul
  have hxS : x ∈ S := ⟨hx_Ioo.1.le, by linarith⟩
  have ht₁_le_x : t₁ ≤ x := csInf_le hS_bdd hxS
  linarith

private lemma thm31_counterexample_simplex_lyap {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    (hx₀_ball : ‖x₀ - afe‖ < min (ε / 8) (1 / 16)) :
    let p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
    let hν : 0 ≤ p.ν := by norm_num [p]
    let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ relapseFlow hν t x₀
    (∀ t ≥ (0 : ℝ), u t 2 < ε / 4) ∧
      (∀ t ≥ (0 : ℝ), u t 1 < ε / 8) ∧
      (∀ t ≥ (0 : ℝ), ‖u t - afe‖ < ε) ∧
      (∀ t ≥ (0 : ℝ), ‖u t - afe‖ ^ 2 ≤ 2 * (u t 1 + u t 2) ^ 2) := by
  dsimp only
  set p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
  have hμ : p.μ = 1 := rfl
  have hγ : p.γ = 1 := rfl
  have hφ : p.φ = 11 / 5 := rfl
  have hν : 0 ≤ p.ν := by norm_num [p]
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ relapseFlow hν t x₀
  have hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ ODE.massSimplex (Fin 3) 1 := fun t ht ↦
    relapseFlow_mem_massSimplex (by norm_num [p]) (by norm_num [p]) hν hx₀ ht
  have hu_cont : ContinuousOn u (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_relapseFlow (by norm_num [p]) (by norm_num [p]) hν hx₀ ht).continuousWithinAt
  have hu_deriv : ∀ t > (0 : ℝ), HasDerivAt u (rescaledRHS p (u t)) t := fun t ht ↦
    hasDerivAt_relapseFlow (by norm_num [p]) (by norm_num [p]) hν hx₀ ht
  have ha_cont : ContinuousOn (fun t ↦ u t 1) (Ici 0) :=
    (EuclideanSpace.proj 1).continuous.comp_continuousOn hu_cont
  have hsT_cont : ContinuousOn (fun t ↦ u t 2) (Ici 0) :=
    (EuclideanSpace.proj 2).continuous.comp_continuousOn hu_cont
  have ha_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ u s 1) (rescaledRHS p (u t) 1) t :=
    fun t ht ↦ by
      change HasDerivAt ((EuclideanSpace.proj 1) ∘ u)
        ((EuclideanSpace.proj 1) (rescaledRHS p (u t))) t
      exact (EuclideanSpace.proj 1).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)
  have hsT_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ u s 2) (rescaledRHS p (u t) 2) t :=
    fun t ht ↦ by
      change HasDerivAt ((EuclideanSpace.proj 2) ∘ u)
        ((EuclideanSpace.proj 2) (rescaledRHS p (u t))) t
      exact (EuclideanSpace.proj 2).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)
  have hu0 : u 0 = x₀ := by simp only [u, Flow.map_zero_apply]
  have ha0 : u 0 1 < ε / 8 := by
    have h1 : |u 0 1| ≤ ‖x₀ - afe‖ := by
      simpa [hu0, PiLp.sub_apply, Real.norm_eq_abs, afe_apply_one] using
        PiLp.norm_apply_le (x₀ - afe) 1
    exact lt_of_le_of_lt ((le_abs_self _).trans h1) (lt_of_lt_of_le hx₀_ball (min_le_left _ _))
  have hsT0 : u 0 2 < ε / 4 := by
    have h2 : |u 0 2| ≤ ‖x₀ - afe‖ := by
      simpa [hu0, PiLp.sub_apply, Real.norm_eq_abs, afe_apply_two] using
        PiLp.norm_apply_le (x₀ - afe) 2
    have hle : u 0 2 < min (ε / 8) (1 / 16) :=
      lt_of_le_of_lt ((le_abs_self _).trans h2) hx₀_ball
    exact lt_of_lt_of_le hle (le_trans (min_le_left _ _) (by linarith [hε.1]))
  have hsT_lt : ∀ t ≥ (0 : ℝ), u t 2 < ε / 4 := by
    refine first_hit_contradiction hsT_cont hsT0 fun t ht hle hteq ↦ ?_
    have ha_anti : AntitoneOn (fun s ↦ u s 1) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (ha_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ by rw [interior_Icc] at hs; exact (ha_deriv s hs.1).hasDerivWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs2_le : u s 2 ≤ 1 / 2 := le_trans (hle s ⟨hs.1.le, hs.2.le⟩) (by linarith [hε.2])
      have hbd := thm31_counterexample_a_deriv_bound (hu_mem s hs.1.le) hs2_le
      have hsq : 0 ≤ (u s 1) ^ 2 := sq_nonneg _
      linarith
    have hat_lt : u t 1 < ε / 8 :=
      lt_of_le_of_lt (ha_anti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le) ha0
    have hsT_d : rescaledRHS p (u t) 2 < 0 := by
      rw [rescaledRHS_apply_two, hγ, hφ, hμ]
      have hnn := (hu_mem t ht.le).1
      have hφ_nn : 0 ≤ (11 / 5 : ℝ) * u t 2 * u t 1 :=
        mul_nonneg (mul_nonneg (by norm_num) (hnn 2)) (hnn 1)
      linarith [hε.1]
    exact ⟨rescaledRHS p (u t) 2, hsT_d, hsT_deriv t ht⟩
  have ha_le : ∀ t ≥ (0 : ℝ), u t 1 < ε / 8 := fun t ht ↦ by
    have ha_anti : AntitoneOn (fun s ↦ u s 1) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (ha_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ by rw [interior_Icc] at hs; exact (ha_deriv s hs.1).hasDerivWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs2_le : u s 2 ≤ 1 / 2 :=
        le_trans (hsT_lt s hs.1.le).le (by linarith [hε.2])
      have hbd := thm31_counterexample_a_deriv_bound (hu_mem s hs.1.le) hs2_le
      have hsq : 0 ≤ (u s 1) ^ 2 := sq_nonneg _
      linarith
    exact lt_of_le_of_lt (ha_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) ha0
  have hnorm_bound : ∀ t ≥ (0 : ℝ), ‖u t - afe‖ ^ 2 ≤ 2 * (u t 1 + u t 2) ^ 2 := fun t ht ↦ by
    have hmem := hu_mem t ht
    have hsum : u t 0 + u t 1 + u t 2 = 1 := by
      have hs := hmem.2
      rw [Fin.sum_univ_three] at hs
      exact hs
    have hs0 : u t 0 - 1 = -(u t 1 + u t 2) := by linarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, afe_apply_zero, afe_apply_one, afe_apply_two, hs0, sub_zero,
      neg_sq]
    have hprod : 0 ≤ u t 1 * u t 2 := mul_nonneg (hmem.1 1) (hmem.1 2)
    nlinarith
  have hlyap : ∀ t ≥ (0 : ℝ), ‖u t - afe‖ < ε := fun t ht ↦ by
    have hsq : ‖u t - afe‖ ^ 2 < ε ^ 2 := by
      have hsum_lt : u t 1 + u t 2 < 3 * ε / 8 := by linarith [ha_le t ht, hsT_lt t ht]
      have hsum_nn : 0 ≤ u t 1 + u t 2 := add_nonneg ((hu_mem t ht).1 1) ((hu_mem t ht).1 2)
      have h1 : 2 * (u t 1 + u t 2) ^ 2 < 2 * (3 * ε / 8) ^ 2 := by
        nlinarith [sq_nonneg (u t 1 + u t 2)]
      have h2 : 2 * (3 * ε / 8) ^ 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε.1]
      exact lt_of_le_of_lt (hnorm_bound t ht) (lt_trans h1 h2)
    exact lt_of_pow_lt_pow_left₀ 2 hε.1.le hsq
  exact ⟨hsT_lt, ha_le, hlyap, hnorm_bound⟩

private lemma thm31_counterexample_a_decay {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    (hx₀_ball : ‖x₀ - afe‖ < min (ε / 8) (1 / 16)) :
    let p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
    let hν : 0 ≤ p.ν := by norm_num [p]
    ∀ t ≥ (0 : ℝ), (relapseFlow hν t x₀) 1 < 1 / (1 + t) := by
  dsimp only
  set p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
  have hν : 0 ≤ p.ν := by norm_num [p]
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ relapseFlow hν t x₀
  obtain ⟨hsT_lt, ha_le, _, _⟩ := thm31_counterexample_simplex_lyap hx₀ hε hx₀_ball
  have hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ ODE.massSimplex (Fin 3) 1 := fun t ht ↦
    relapseFlow_mem_massSimplex (by norm_num [p]) (by norm_num [p]) hν hx₀ ht
  have hu_cont : ContinuousOn u (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_relapseFlow (by norm_num [p]) (by norm_num [p]) hν hx₀ ht).continuousWithinAt
  have ha_cont : ContinuousOn (fun t ↦ u t 1) (Ici 0) :=
    (EuclideanSpace.proj 1).continuous.comp_continuousOn hu_cont
  have ha_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ u s 1) (rescaledRHS p (u t) 1) t :=
    fun t ht ↦ by
      change HasDerivAt ((EuclideanSpace.proj 1) ∘ u)
        ((EuclideanSpace.proj 1) (rescaledRHS p (u t))) t
      exact (EuclideanSpace.proj 1).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_relapseFlow (by norm_num [p]) (by norm_num [p]) hν hx₀ ht)
  have hdiff_cont : ContinuousOn (fun t : ℝ ↦ u t 1 - 1 / (1 + t)) (Ici 0) := by
    refine ha_cont.sub (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_)
    intro t (ht : 0 ≤ t)
    linarith
  have hdiff0 : u 0 1 - 1 / (1 + 0) < 0 := by
    have h0 : u 0 1 < ε / 8 := ha_le 0 le_rfl
    linarith [hε.2]
  have hhit : ∀ t ≥ (0 : ℝ), u t 1 - 1 / (1 + t) < 0 := by
    refine first_hit_contradiction hdiff_cont hdiff0 fun t ht _ hteq ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hbd_inv : HasDerivAt (fun s ↦ 1 / (1 + s)) (-1 / (1 + t) ^ 2) t := by
      have hdiv := (hasDerivAt_const t (1 : ℝ)).div h1 (by linarith : (1 : ℝ) + t ≠ 0)
      refine hdiv.congr_deriv ?_
      ring
    have hd : HasDerivAt (fun s ↦ u s 1 - 1 / (1 + s))
        (rescaledRHS p (u t) 1 - (-1 / (1 + t) ^ 2)) t :=
      (ha_deriv t ht).sub hbd_inv
    have hs2_le : u t 2 ≤ 1 / 2 := le_trans (hsT_lt t ht.le).le (by linarith [hε.2])
    have hbd : rescaledRHS p (u t) 1 ≤ -(10 / 7 : ℝ) * (u t 1) ^ 2 :=
      thm31_counterexample_a_deriv_bound (hu_mem t ht.le) hs2_le
    have hut : u t 1 = 1 / (1 + t) := sub_eq_zero.mp hteq
    have hpos_t : 0 < 1 + t := by linarith
    have hd_neg : rescaledRHS p (u t) 1 - (-1 / (1 + t) ^ 2) < 0 := by
      rw [hut, div_pow, one_pow] at hbd
      have h37 : -(10 / 7 : ℝ) * (1 / (1 + t) ^ 2) - (-1 / (1 + t) ^ 2) =
          -(3 / 7) / (1 + t) ^ 2 := by ring
      have hdiv : -(3 / 7 : ℝ) / (1 + t) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith
    exact ⟨rescaledRHS p (u t) 1 - (-1 / (1 + t) ^ 2), hd_neg, hd⟩
  intro t ht
  linarith [hhit t ht]

private lemma thm31_counterexample_tendsto_afe {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 3) 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    (hx₀_ball : ‖x₀ - afe‖ < min (ε / 8) (1 / 16)) :
    let p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
    let hν : 0 ≤ p.ν := by norm_num [p]
    Tendsto (fun t ↦ relapseFlow hν t x₀) atTop (𝓝 afe) := by
  dsimp only
  set p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
  have hμ : p.μ = 1 := rfl
  have hγ : p.γ = 1 := rfl
  have hφ : p.φ = 11 / 5 := rfl
  have hν : 0 ≤ p.ν := by norm_num [p]
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ relapseFlow hν t x₀
  obtain ⟨_, _, _, hnorm_bound⟩ := thm31_counterexample_simplex_lyap hx₀ hε hx₀_ball
  have ha_decay := thm31_counterexample_a_decay hx₀ hε hx₀_ball
  have hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ ODE.massSimplex (Fin 3) 1 := fun t ht ↦
    relapseFlow_mem_massSimplex (by norm_num [p]) (by norm_num [p]) hν hx₀ ht
  have hu_cont : ContinuousOn u (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_relapseFlow (by norm_num [p]) (by norm_num [p]) hν hx₀ ht).continuousWithinAt
  have hsT_cont : ContinuousOn (fun t ↦ u t 2) (Ici 0) :=
    (EuclideanSpace.proj 2).continuous.comp_continuousOn hu_cont
  have hsT_deriv : ∀ t > (0 : ℝ), HasDerivAt (fun s ↦ u s 2) (rescaledRHS p (u t) 2) t :=
    fun t ht ↦ by
      change HasDerivAt ((EuclideanSpace.proj 2) ∘ u)
        ((EuclideanSpace.proj 2) (rescaledRHS p (u t))) t
      exact (EuclideanSpace.proj 2).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_relapseFlow (by norm_num [p]) (by norm_num [p]) hν hx₀ ht)
  rw [Metric.tendsto_atTop]
  intro η hη
  let η₀ : ℝ := min η (1 / 2)
  have hη₀ : 0 < η₀ := lt_min hη (by norm_num)
  let T₀ : ℝ := 6 / η₀
  have hT₀_pos : 0 < T₀ := by positivity
  have hR_t : ∀ t ≥ T₀, u t 2 - η₀ / 3 ≤ Real.exp (-(t - T₀)) := fun t ht ↦ by
    let h : ℝ → ℝ := fun s ↦ u s 2 - η₀ / 3
    have h_sub : Icc T₀ t ⊆ Ici (0 : ℝ) := fun _ hmem ↦ le_trans hT₀_pos.le hmem.1
    have h_cont : ContinuousOn h (Icc T₀ t) :=
      (hsT_cont.mono h_sub).sub continuousOn_const
    have h_deriv : ∀ s ∈ Ioo T₀ t, HasDerivAt h (rescaledRHS p (u s) 2) s := fun s hs ↦
      (hsT_deriv s (lt_trans hT₀_pos hs.1)).sub_const (η₀ / 3)
    have h_ineq : ∀ s ∈ Ioo T₀ t, rescaledRHS p (u s) 2 ≤ (-1 : ℝ) * h s := fun s hs ↦ by
      have hs_pos : 0 ≤ s := le_trans hT₀_pos.le hs.1.le
      have hnn := (hu_mem s hs_pos).1
      have hφ_nn : 0 ≤ (11 / 5 : ℝ) * u s 2 * u s 1 :=
        mul_nonneg (mul_nonneg (by norm_num) (hnn 2)) (hnn 1)
      have hs_lt : u s 1 < η₀ / 6 := by
        have h1 := ha_decay s hs_pos
        have h2 : (1 : ℝ) / (1 + s) ≤ η₀ / 6 := by
          rw [div_le_iff₀ (by linarith)]
          have hmul : 6 ≤ η₀ * s := (div_le_iff₀' hη₀).mp hs.1.le
          nlinarith [hη₀]
        exact lt_of_lt_of_le h1 h2
      rw [rescaledRHS_apply_two, hγ, hφ, hμ]
      dsimp [h]
      linarith
    have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht h_cont continuousOn_const
      intervalIntegrable_const h_deriv h_ineq
    rw [intervalIntegral.integral_const, smul_eq_mul] at hcomp
    have hT₀_le : h T₀ ≤ 1 := by
      have huT_le : u T₀ 2 ≤ 1 := ODE.coord_le_of_mem_massSimplex (hu_mem T₀ hT₀_pos.le) 2
      dsimp [h]
      linarith
    have hexp_pos : 0 < Real.exp (-(t - T₀)) := Real.exp_pos _
    have hmul_le : h T₀ * Real.exp (-(t - T₀)) ≤ 1 * Real.exp (-(t - T₀)) :=
      mul_le_mul_of_nonneg_right hT₀_le hexp_pos.le
    have hexp_eq : (t - T₀) * (-1 : ℝ) = -(t - T₀) := by ring
    rw [hexp_eq] at hcomp
    dsimp [h] at hcomp hmul_le
    linarith
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(t - T₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(t - T₀)) atTop atBot := by
      simpa [neg_sub, sub_eq_add_neg, add_comm] using
        tendsto_atBot_add_const_right _ T₀ tendsto_neg_atTop_atBot
    exact Real.tendsto_exp_atBot.comp hlin
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (hexp_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η₀ / 6)))
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 ≤ t := le_trans hT₀_pos.le ht_T₀
  have ha_t : u t 1 < η₀ / 6 := by
    have h1 := ha_decay t ht_pos
    have h2 : (1 : ℝ) / (1 + t) ≤ η₀ / 6 := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : 6 ≤ η₀ * t := (div_le_iff₀' hη₀).mp ht_T₀
      nlinarith [hη₀]
    exact lt_of_lt_of_le h1 h2
  have hexp_lt : Real.exp (-(t - T₀)) < η₀ / 6 := hT₁ t (le_trans (le_max_right _ _) ht)
  have hsT_t : u t 2 < η₀ / 2 := by linarith [hR_t t ht_T₀]
  have hsum_lt : u t 1 + u t 2 < 2 * η₀ / 3 := by linarith
  have hsum_nn : 0 ≤ u t 1 + u t 2 := add_nonneg ((hu_mem t ht_pos).1 1) ((hu_mem t ht_pos).1 2)
  have hsq : ‖u t - afe‖ ^ 2 < η₀ ^ 2 := by
    have h1 : 2 * (u t 1 + u t 2) ^ 2 < 2 * (2 * η₀ / 3) ^ 2 := by
      nlinarith [sq_nonneg (u t 1 + u t 2)]
    have h2 : 2 * (2 * η₀ / 3) ^ 2 < η₀ ^ 2 := by nlinarith [sq_pos_of_pos hη₀]
    exact lt_of_le_of_lt (hnorm_bound t ht_pos) (lt_trans h1 h2)
  have hnorm_lt : ‖u t - afe‖ < η₀ := lt_of_pow_lt_pow_left₀ 2 hη₀.le hsq
  rw [dist_eq_norm]
  exact lt_of_lt_of_le hnorm_lt (min_le_left _ _)

/-- Counterexample showing that at `R₀ = 1` the addiction-free equilibrium `afe` can remain
Lyapunov stable and locally asymptotically attractive along `relapseFlow` on
`ODE.massSimplex (Fin 3) 1`, under all standing hypotheses (`IsNonneg`, `0 < ν`, `R₀ < R_φ`):
for `p = ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩`, `R₀ p = 1` (so `¬ (R₀ p < 1)`), yet `afe` attracts a
relative simplex neighborhood. -/
theorem erratum_thm31_R0_eq_one_simplex_stable :
    let p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
    let hν : 0 ≤ p.ν := by norm_num [p]
    p.IsNonneg ∧ 0 < p.ν ∧ R0 p = 1 ∧ R0 p < Rphi p ∧
      ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ δ > (0 : ℝ),
        ∀ x₀ ∈ ODE.massSimplex (Fin 3) 1, ‖x₀ - afe‖ < δ →
          (∀ t ≥ (0 : ℝ), ‖relapseFlow hν t x₀ - afe‖ < ε) ∧
          Tendsto (fun t ↦ relapseFlow hν t x₀) atTop (𝓝 afe) := by
  dsimp only
  set p : RelapseParams := ⟨2, 1, 1, 11 / 5, 1, 4 / 5⟩
  have hp : p.IsNonneg := by
    rw [RelapseParams.isNonneg_iff]
    refine ⟨by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p],
      ⟨by norm_num [p], by norm_num [p]⟩, ⟨by norm_num [p], by norm_num [p]⟩⟩
  have hR0 : R0 p = 1 := by rw [R0_def]; simp only [p]; norm_num
  have hRφ : Rphi p = 11 / 10 := by rw [Rphi_def]; simp only [p]; norm_num
  refine ⟨hp, by norm_num [p], hR0, by rw [hR0, hRφ]; norm_num, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 8) (1 / 16)
  have hδ : 0 < δ := lt_min (by linarith [hε.1]) (by norm_num)
  refine ⟨δ, hδ, fun x₀ hx₀ hx₀_ball ↦ ?_⟩
  exact ⟨(thm31_counterexample_simplex_lyap hx₀ hε hx₀_ball).2.2.1,
    thm31_counterexample_tendsto_afe hx₀ hε hx₀_ball⟩

end Papers.arxiv_2210_15481

end
