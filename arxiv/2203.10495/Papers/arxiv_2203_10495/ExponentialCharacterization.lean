module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, Alex Roitershtein, "On a
   characterization of exponential and double exponential distributions", arXiv:2203.10495,
   https://arxiv.org/abs/2203.10495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2203_10495.Defs

import PaperLib.Probability.CharacteristicFunction.CharacteristicMoments.Basic
import PaperLib.Probability.CharacteristicFunction.CharacteristicMoments.CircleLift
import Papers.arxiv_2203_10495.DerivativeRecurrence
import Papers.arxiv_2203_10495.WeightMoments
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Characterization of Exponential Distributions (Theorem 1.1) and the `n = 2` Symmetric Case

This module formalizes **Theorem 1.1** (, lines 242–265 and Section 2, lines 341–352)
of `arXiv:2203.10495`, together with the Section 1 analysis of the symmetric `n = 2` case
(`\eqref{phisa}`, lines 300–310):

* **Theorem 1.1 (`exponential_characterization` and `exponential_characterization_of_iid`)**:
  For `n ≥ 2` and distinct nonzero real numbers `μ_0, …, μ_{n-1}` satisfying
  `NonDegenerateWeights μ`, if `X` is a measurable real random variable whose characteristic
  function `φ(t) = E(e^{itX})` is `C^∞` at `0` and solves
  `∏_k φ(μ_k t) = ∑_k expWeight μ k * φ(μ_k t)` for all `t ∈ ℝ`, then either `X =ᵐ[P] 0` or
  `E(X) ≠ 0` and `X * Real.sign (E(X)) ~ expMeasure (1 / |E(X)|)` (equivalently
  `1 / E(X * Real.sign (E(X)))`).
* **Section 1 `n = 2` functional equation (`\eqref{phisa}`, lines 300–310)**:
  * `symm_charFun_eq_iff_odd_phase`: a continuous Hermitian map `φ` with `φ 0 = 1` solves
    `φ t * φ (-t) = (φ t + φ (-t)) / 2` if and only if `φ t = (1 + exp (I * ρ t)) / 2` for a
    continuous odd phase `ρ : ℝ → ℝ` with `ρ 0 = 0`.
  * `exp_and_neg_exp_phase_formula`: `ρ t = ± 2 * Real.arctan (t / lam)` yields the characteristic
    functions `lam / (lam ∓ I * t)` of `X ~ expMeasure lam` and `-X ~ expMeasure lam`.
  * `bernoulli_half_satisfies_symm_eq` and `not_dropNonDegenerateWeights_at_two`: a fair Bernoulli
    variable `P(X = 0) = P(X = a) = 1/2` (`a > 0`) satisfies `\eqref{phisa}` and `\eqref{nusa}` for
    `μ_0 = 1, μ_1 = -1` while being neither `0` a.s. nor exponential/anti-exponential, refuting
    `DropNonDegenerateWeightsConjecture` when `n = 2`.

## Main declarations

* `Papers.arxiv_2203_10495.exponential_characterization`.
* `Papers.arxiv_2203_10495.exponential_characterization_of_iid`.
* `Papers.arxiv_2203_10495.symm_charFun_eq_iff_odd_phase`.
* `Papers.arxiv_2203_10495.exp_and_neg_exp_phase_formula`.
* `Papers.arxiv_2203_10495.bernoulli_half_satisfies_symm_eq`.
* `Papers.arxiv_2203_10495.not_dropNonDegenerateWeights_at_two`.

## Source correspondence

* `main.tex`:
  * Section 1 (`Theorem \ref{yate}`, lines 242–265) & Section 2 (lines 341–352):
    `exponential_characterization`, `exponential_characterization_of_iid`.
  * Section 1 (`\eqref{phisa}`, lines 300–310): `symm_charFun_eq_iff_odd_phase`,
    `exp_and_neg_exp_phase_formula`, `bernoulli_half_satisfies_symm_eq`,
    `not_dropNonDegenerateWeights_at_two`.

## Formalization Notes

* In `Theorem \ref{yate}` (line 264 of `main.tex`), the rate parameter is written
  `\lambda = 1/E(X)`. When `E(X) < 0`, `X \cdot \sign(E(X)) = -X` has positive expectation
  `-E(X) = |E(X)| > 0`, so its exponential rate parameter is
  `\lambda = 1 / |E(X)| = 1 / E(X \cdot \sign(E(X))) > 0` (matching line 352, which reduces
  `E(X) < 0` to `E(-X) > 0` by replacing `X` with `-X`).
* In Section 1 (line 309 of `main.tex`), the linear-fractional formulas
  `\frac{\lambda - ti}{\lambda + ti}` and `\frac{\lambda + ti}{\lambda - ti}` are written for
  `\rho(t)` rather than `e^{i\rho(t)}`; the actual real phase is
  `\rho(t) = \pm 2 \arctan(t / \lambda)`.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open PaperLib.MeasureTheory PaperLib.ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2203_10495

private lemma expWeight_one_neg_one :
    expWeight (![1, -1] : Fin 2 → ℝ) 0 = 1 / 2 ∧
      expWeight (![1, -1] : Fin 2 → ℝ) 1 = 1 / 2 := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  constructor
  · rw [expWeight_def, h0, Finset.prod_singleton]
    norm_num
  · rw [expWeight_def, h1, Finset.prod_singleton]
    norm_num

private lemma exponential_characterization_of_expectation_nonneg {n : ℕ} (hn : 2 ≤ n)
    {μ : Fin n → ℝ} (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0)
    (hnd : NonDegenerateWeights μ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X)) 0)
    (heq : ∀ t : ℝ, ∏ k : Fin n, charFun (P.map X) (μ k * t) =
      ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (P.map X) (μ k * t))
    (hexp_nonneg : 0 ≤ ∫ ω, X ω ∂P) :
    X =ᵐ[P] 0 ∨
      (0 < ∫ ω, X ω ∂P ∧
        HasLaw X (expMeasure (∫ ω, X ω ∂P)⁻¹) P) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let φ : ℝ → ℂ := charFun (P.map X)
  have hφ0 : φ 0 = 1 := by simp [φ, charFun_zero]
  have h1_formula := iteratedDeriv_charFun_zero_of_contDiffAt_top hsmooth 1
  simp only [pow_one] at h1_formula
  rw [integral_map hX.aemeasurable (by fun_prop)] at h1_formula
  rcases eq_or_lt_of_le hexp_nonneg with hexp0 | hexp_pos
  · left
    let ψ : ℝ → ℂ := charFun (Measure.dirac (0 : ℝ))
    have hψ_smooth : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := by
      have hψ_eq : ψ = fun _ : ℝ ↦ (1 : ℂ) := by
        ext t
        simp [ψ, charFun_dirac]
      rw [hψ_eq]
      exact contDiffAt_const
    have hψ0 : ψ 0 = 1 := by simp [ψ, charFun_zero]
    have hψ_eq : ∀ t : ℝ, ∏ k : Fin n, ψ (μ k * t) =
        ∑ k : Fin n, (expWeight μ k : ℂ) * ψ (μ k * t) := by
      intro t
      have h1 : ∀ s : ℝ, ψ s = 1 := fun s ↦ by simp [ψ, charFun_dirac]
      simp_rw [h1, Finset.prod_const_one, mul_one]
      have hw := sum_expWeight_eq_one hinj hμ
      have hc : (((∑ k : Fin n, expWeight μ k : ℝ)) : ℂ) = 1 := by
        rw [hw]
        simp
      push_cast at hc
      exact hc.symm
    have h1_eq : iteratedDeriv 1 φ 0 = iteratedDeriv 1 ψ 0 := by
      rw [h1_formula, ← hexp0]
      have hψ_eq1 : ψ = fun _ : ℝ ↦ (1 : ℂ) := by ext t; simp [ψ, charFun_dirac]
      simp [hψ_eq1]
    have hall := forall_iteratedDeriv_eq_of_first_deriv_eq μ (expWeight μ) hsmooth hψ_smooth
      hφ0 hψ0 h1_eq heq hψ_eq (fun m hm ↦ lemma_2_1 hinj hμ hnd hm)
    have h2 : iteratedDeriv 2 φ 0 = 0 := by
      rw [hall 2]
      have hψ_eq1 : ψ = fun _ : ℝ ↦ (1 : ℂ) := by ext t; simp [ψ, charFun_dirac]
      have hd : (deriv fun _ : ℝ ↦ (1 : ℂ)) = 0 := funext fun _ ↦ deriv_const _ _
      rw [hψ_eq1, iteratedDeriv_succ', hd]
      simp
    exact ae_eq_zero_of_iteratedDeriv_two_charFun_zero hX
      (hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)) h2
  · right
    refine ⟨hexp_pos, ?_⟩
    let lam : ℝ := (∫ ω, X ω ∂P)⁻¹
    have hlam : 0 < lam := inv_pos.mpr hexp_pos
    have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    let ψ : ℝ → ℂ := charFun (expMeasure lam)
    have hψ_int : (0 : ℝ) ∈ interior (integrableExpSet id (expMeasure lam)) := by
      rw [TauCeti.Probability.integrableExpSet_id_expMeasure hlam, isOpen_Iio.interior_eq]
      exact hlam
    have hψ_memLp : ∀ k : ℕ, MemLp id k (expMeasure lam) := fun k ↦ by
      rcases k with _ | k
      · simp only [Nat.cast_zero]
        exact memLp_zero_iff_aestronglyMeasurable.mpr (measurable_id (α := ℝ)).aestronglyMeasurable
      · have hpow : Integrable (fun x : ℝ ↦ x ^ (2 * (k + 1))) (expMeasure lam) :=
          TauCeti.Probability.integrable_pow_expMeasure hlam (2 * (k + 1))
        have hne0 : (((2 * (k + 1) : ℕ) : ℝ≥0∞)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero k))
        have h2k : MemLp id ((2 * (k + 1) : ℕ) : ℝ≥0∞) (expMeasure lam) := by
          refine (integrable_norm_rpow_iff (measurable_id (α := ℝ)).aestronglyMeasurable
            hne0 ENNReal.coe_ne_top).1 ?_
          refine hpow.congr (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs,
            even_two.mul_right (k + 1) |>.pow_abs]
        exact h2k.mono_exponent (by exact_mod_cast Nat.le_mul_of_pos_left (k + 1) two_pos)
    have hψ_smooth : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 :=
      (contDiff_charFun' (n := (⊤ : ℕ∞)) hψ_memLp).contDiffAt
    have h1_eq : iteratedDeriv 1 φ 0 = iteratedDeriv 1 ψ 0 := by
      rw [h1_formula, iteratedDeriv_charFun_zero (hψ_memLp 1)]
      simp only [pow_one]
      rw [TauCeti.Probability.integral_id_expMeasure hlam]
      dsimp [lam]
      rw [inv_inv]
    have hψ0 : ψ 0 = 1 := by simp [ψ, charFun_zero]
    have hall := forall_iteratedDeriv_eq_of_first_deriv_eq μ (expWeight μ) hsmooth hψ_smooth
      hφ0 hψ0 h1_eq heq (charFun_expMeasure_prod_eq_sum hlam hinj hμ)
      (fun m hm ↦ lemma_2_1 hinj hμ hnd hm)
    have hmap_eq : P.map X = expMeasure lam :=
      measure_eq_of_forall_iteratedDeriv_charFun_zero_eq hsmooth hψ_int hall
    exact ⟨hX.aemeasurable, hmap_eq⟩

/-- **Theorem 1.1** of `arXiv:2203.10495`: let `n ≥ 2` and `μ_0, …, μ_{n-1}` be
distinct nonzero real numbers satisfying `NonDegenerateWeights μ`. If `X` is a measurable real
random variable whose characteristic function `φ(t) = E(e^{itX})` is `C^∞` at `0` and solves
`∏_{k=0}^{n-1} φ(μ_k t) = ∑_{k=0}^{n-1} expWeight μ k * φ(μ_k t)` for all `t ∈ ℝ`, then either
`X =ᵐ[P] 0` or `E(X) ≠ 0` and `X * Real.sign (E(X)) ~ expMeasure (1 / |E(X)|)`. -/
theorem exponential_characterization {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (hnd : NonDegenerateWeights μ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X)
    (hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X)) 0)
    (heq : ∀ t : ℝ, ∏ k : Fin n, charFun (P.map X) (μ k * t) =
      ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (P.map X) (μ k * t)) :
    X =ᵐ[P] 0 ∨
      (∫ ω, X ω ∂P ≠ 0 ∧
        HasLaw (fun ω ↦ X ω * Real.sign (∫ ω', X ω' ∂P))
          (expMeasure |∫ ω, X ω ∂P|⁻¹) P) := by
  rcases le_total 0 (∫ ω, X ω ∂P) with hnonneg | hnonpos
  · rcases exponential_characterization_of_expectation_nonneg hn hinj hμ hnd hX hsmooth heq
      hnonneg with h0 | ⟨hpos, hlaw⟩
    · exact Or.inl h0
    · right
      refine ⟨hpos.ne', ?_⟩
      have hsign : Real.sign (∫ ω', X ω' ∂P) = 1 := Real.sign_of_pos hpos
      have habs : |∫ ω, X ω ∂P| = ∫ ω, X ω ∂P := abs_of_pos hpos
      have hfun : (fun ω ↦ X ω * Real.sign (∫ ω', X ω' ∂P)) = X := by
        ext ω
        rw [hsign, mul_one]
      rw [hfun, habs]
      exact hlaw
  · rcases eq_or_lt_of_le hnonpos with hexp0 | hneg
    · exact Or.inl ((exponential_characterization_of_expectation_nonneg hn hinj hμ hnd hX hsmooth
        heq (by linarith)).resolve_right fun h ↦ h.1.ne' hexp0)
    · right
      refine ⟨hneg.ne, ?_⟩
      let Y : Ω → ℝ := fun ω ↦ -X ω
      have hY : Measurable Y := hX.neg
      have hmapY : P.map Y = (P.map X).map Neg.neg := (Measure.map_map measurable_neg hX).symm
      have hcfY : ∀ t : ℝ, charFun (P.map Y) t = charFun (P.map X) (-t) := by
        intro t
        rw [hmapY, charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop),
          charFun_apply_real]
        congr 1
        ext x
        push_cast
        ring_nf
      have hsmoothY : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map Y)) 0 := by
        have hcomp : charFun (P.map Y) = charFun (P.map X) ∘ Neg.neg := funext hcfY
        have hneg0 : (-(0 : ℝ)) = 0 := neg_zero
        have hsmooth0 : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X)) (-(0 : ℝ)) := by rwa [hneg0]
        rw [hcomp]
        exact hsmooth0.comp (0 : ℝ) contDiffAt_id.neg
      have heqY : ∀ t : ℝ, ∏ k : Fin n, charFun (P.map Y) (μ k * t) =
          ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (P.map Y) (μ k * t) := by
        intro t
        have hneg_arg : ∀ k : Fin n, -(μ k * t) = μ k * (-t) := fun k ↦ by ring
        simp_rw [hcfY, hneg_arg]
        exact heq (-t)
      have hEY : ∫ ω, Y ω ∂P = -(∫ ω, X ω ∂P) := integral_neg X
      have hEY_pos : 0 < ∫ ω, Y ω ∂P := by linarith
      have hlawY := (exponential_characterization_of_expectation_nonneg hn hinj hμ hnd hY
        hsmoothY heqY hEY_pos.le).resolve_left fun hY0 ↦ by
          have hint0 : ∫ ω, Y ω ∂P = 0 := integral_eq_zero_of_ae hY0
          linarith
      have hsign : Real.sign (∫ ω', X ω' ∂P) = -1 := Real.sign_of_neg hneg
      have habs : |∫ ω, X ω ∂P| = ∫ ω, Y ω ∂P := by
        rw [abs_of_neg hneg, hEY]
      have hfun : (fun ω ↦ X ω * Real.sign (∫ ω', X ω' ∂P)) = Y := by
        ext ω
        rw [hsign]
        dsimp [Y]
        ring
      rw [hfun, habs]
      exact hlawY.2

/-- **Theorem 1.1** stated directly for `n` independent copies `X_0, …, X_{n-1}`
of `X₀` whose weighted sum `S = ∑_{k=0}^{n-1} μ_k X_k` has characteristic function
`E(e^{itS}) = ∑_{k=0}^{n-1} expWeight μ k * E(e^{it μ_k X₀})`. -/
theorem exponential_characterization_of_iid {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (hnd : NonDegenerateWeights μ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hindep : iIndepFun X P) (hident : ∀ k : Fin n, IdentDistrib (X k) X₀ P P)
    (hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X₀)) 0)
    (heq_sum : ∀ t : ℝ, charFun (P.map (fun ω ↦ ∑ k : Fin n, μ k * X k ω)) t =
      ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (P.map X₀) (μ k * t)) :
    X₀ =ᵐ[P] 0 ∨
      (∫ ω, X₀ ω ∂P ≠ 0 ∧
        HasLaw (fun ω ↦ X₀ ω * Real.sign (∫ ω', X₀ ω' ∂P))
          (expMeasure |∫ ω, X₀ ω ∂P|⁻¹) P) := by
  refine exponential_characterization hn hinj hμ hnd hX₀ hsmooth fun t ↦ ?_
  rw [← charFun_weightedSum_eq_prod hindep hident μ t]
  exact heq_sum t

/-- Section 1 functional equation `(7)` (`\eqref{phisa}`, line 308): a continuous Hermitian map
`φ : ℝ → ℂ` with `φ 0 = 1` satisfies `φ t * φ (-t) = (φ t + φ (-t)) / 2` for all `t ∈ ℝ` if and
only if `φ t = (1 + exp (I * ρ t)) / 2` for a continuous odd function `ρ : ℝ → ℝ` with `ρ 0 = 0`. -/
theorem symm_charFun_eq_iff_odd_phase {φ : ℝ → ℂ} (hcont : Continuous φ) (hφ0 : φ 0 = 1)
    (hsym : ∀ t : ℝ, φ (-t) = star (φ t)) :
    (∀ t : ℝ, φ t * φ (-t) = (φ t + φ (-t)) / 2) ↔
      ∃ ρ : ℝ → ℝ, Continuous ρ ∧ ρ 0 = 0 ∧ (∀ t : ℝ, ρ (-t) = -ρ t) ∧
        ∀ t : ℝ, φ t = (1 + Complex.exp (Complex.I * ρ t)) / 2 :=
  PaperLib.Complex.hermitian_mul_neg_eq_mean_iff hcont hφ0 hsym

/-- Section 1 phase representation (line 309): for `lam > 0`, the odd phase
`ρ t = 2 * Real.arctan (t / lam)` gives the characteristic function `lam / (lam - I * t)` of
`expMeasure lam`, while `-ρ t` gives `lam / (lam + I * t)` (the characteristic function of `-X`
for `X ~ expMeasure lam`). -/
theorem exp_and_neg_exp_phase_formula {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (1 + Complex.exp (Complex.I * ((2 * Real.arctan (t / lam) : ℝ) : ℂ))) / 2 =
        charFun (expMeasure lam) t ∧
      (1 + Complex.exp (Complex.I * ((-(2 * Real.arctan (t / lam)) : ℝ) : ℂ))) / 2 =
        charFun (expMeasure lam) (-t) := by
  refine ⟨?_, ?_⟩
  · rw [PaperLib.Complex.half_one_add_exp_I_mul_two_arctan hlam t,
      TauCeti.Probability.charFun_expMeasure hlam t]
  · have hneg : (-(2 * Real.arctan (t / lam)) : ℝ) = 2 * Real.arctan ((-t) / lam) := by
      rw [neg_div, Real.arctan_neg]
      ring
    rw [hneg, PaperLib.Complex.half_one_add_exp_I_mul_two_arctan hlam (-t),
      TauCeti.Probability.charFun_expMeasure hlam (-t)]

/-- Section 1 Bernoulli counterexample (lines 307–308): for any `a ≠ 0`, the symmetric Bernoulli
measure `(1/2) δ_0 + (1/2) δ_a` has characteristic function `φ t = (1 + exp (I * a * t)) / 2`,
solves `φ t * φ (-t) = (φ t + φ (-t)) / 2` (and hence `\eqref{nusa}` for `n = 2`, `μ = ![1, -1]`),
yet is neither `δ_0` nor `expMeasure lam` nor `(expMeasure lam).map Neg.neg`. -/
theorem bernoulli_half_satisfies_symm_eq {a : ℝ} (ha : a ≠ 0) :
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac a
    (∀ t : ℝ, charFun ν t = (1 + Complex.exp (Complex.I * (a : ℂ) * t)) / 2) ∧
      (∀ t : ℝ, charFun ν t * charFun ν (-t) = (charFun ν t + charFun ν (-t)) / 2) ∧
      ν ≠ Measure.dirac (0 : ℝ) ∧
      (∀ lam : ℝ, 0 < lam → ν ≠ expMeasure lam) ∧
      (∀ lam : ℝ, 0 < lam → ν ≠ (expMeasure lam).map Neg.neg) := by
  intro ν
  have hcf : ∀ t : ℝ, charFun ν t = (1 + Complex.exp (Complex.I * (a : ℂ) * t)) / 2 := by
    intro t
    dsimp [ν]
    rw [charFun_apply_real, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        Complex.real_smul, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
      have harg : (t : ℂ) * (a : ℂ) * Complex.I = Complex.I * (a : ℂ) * (t : ℂ) := by ring
      rw [harg]
      push_cast
      ring
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by simp)
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by simp)
  refine ⟨hcf, ?_, ?_, ?_, ?_⟩
  · intro t
    simp_rw [hcf]
    have hexp : Complex.exp (Complex.I * (a : ℂ) * t) *
        Complex.exp (Complex.I * (a : ℂ) * (-t : ℝ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (a : ℂ) * t + Complex.I * (a : ℂ) * (-t : ℝ) = 0 := by
        push_cast
        ring
      rw [h0, Complex.exp_zero]
    linear_combination (1 / 4 : ℂ) * hexp
  · intro hdir
    have h1 := congrArg (fun m : Measure ℝ ↦ m {a}) hdir
    simp [ν, Ne.symm ha] at h1
  · intro lam hlam hexp
    have h1 := congrArg (fun m : Measure ℝ ↦ m {0}) hexp
    have hatom : expMeasure lam {0} = 0 := by
      rw [TauCeti.Probability.expMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton 0)]
      exact setLIntegral_measure_zero _ _ (by simp)
    simp [ν, hatom] at h1
  · intro lam hlam hexp
    have h1 := congrArg (fun m : Measure ℝ ↦ m {0}) hexp
    have hatom : ((expMeasure lam).map Neg.neg) {0} = 0 := by
      rw [Measure.map_apply measurable_neg (measurableSet_singleton 0)]
      have hpre : Neg.neg ⁻¹' ({(0 : ℝ)} : Set ℝ) = {0} := by
        ext x; simp
      rw [hpre, TauCeti.Probability.expMeasure_eq_withDensity,
        withDensity_apply _ (measurableSet_singleton 0)]
      exact setLIntegral_measure_zero _ _ (by simp)
    simp [ν, hatom] at h1

/-- Refutation at `n = 2` (Section 1, lines 300–308): when `n = 2` and `μ = ![1, -1]`,
`NonDegenerateWeights μ` fails at odd `m = 3` and the Bernoulli measure `(1/2) δ_0 + (1/2) δ_1`
satisfies `\eqref{nusa}` without being `δ_0` or an exponential/anti-exponential distribution. -/
theorem not_dropNonDegenerateWeights_at_two :
    let μ : Fin 2 → ℝ := ![1, -1]
    Function.Injective μ ∧ (∀ k : Fin 2, μ k ≠ 0) ∧ ¬ NonDegenerateWeights μ ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        (∀ t : ℝ, ∏ k : Fin 2, charFun ν (μ k * t) =
          ∑ k : Fin 2, (expWeight μ k : ℂ) * charFun ν (μ k * t)) ∧
        ν ≠ Measure.dirac (0 : ℝ) ∧
        (∀ lam : ℝ, 0 < lam → ν ≠ expMeasure lam) ∧
        (∀ lam : ℝ, 0 < lam → ν ≠ (expMeasure lam).map Neg.neg) := by
  intro μ
  have hinj : Function.Injective μ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [μ] at hab ⊢ <;> norm_num at hab
  have hμ : ∀ k : Fin 2, μ k ≠ 0 := by
    intro k
    fin_cases k <;> simp [μ]
  obtain ⟨hw0, hw1⟩ := expWeight_one_neg_one
  have hnot_nd : ¬ NonDegenerateWeights μ := by
    intro hnd
    have h3 := (nonDegenerateWeights_iff μ).mp hnd 3 (by norm_num)
    apply h3
    have hsum_rhs : ∑ j : Fin 2, μ j ^ 3 = 0 := by
      simp [Fin.sum_univ_two, μ]
      norm_num
    have hsum_lhs : ∑ k ∈ indexSimplex 2 3, ∏ j : Fin 2, μ j ^ (k j) = 0 := by
      have h1 := sum_expWeight_mul_pow_eq_sum_simplex hinj hμ 3
      rw [← h1, Fin.sum_univ_two, hw0, hw1]
      simp [μ]
      norm_num
    rw [hsum_lhs, hsum_rhs]
  let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν]
    simpa using ENNReal.add_halves 1
  obtain ⟨hcf, hsym, hndir, hnexp, hnneg⟩ := bernoulli_half_satisfies_symm_eq one_ne_zero
  refine ⟨hinj, hμ, hnot_nd, ν, hprob, fun t ↦ ?_, hndir, hnexp, hnneg⟩
  rw [Fin.prod_univ_two, Fin.sum_univ_two, hw0, hw1]
  simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
  have hs := hsym t
  push_cast
  linear_combination hs

end Papers.arxiv_2203_10495
