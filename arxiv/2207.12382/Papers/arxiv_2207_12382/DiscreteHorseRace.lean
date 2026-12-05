module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12382.CoinBettingPotential
public import Papers.arxiv_2207_12382.LogLowerBound
public import Papers.arxiv_2207_12382.TwoHorseBlueprint

import Papers.arxiv_2207_12382.AchievableWealth
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Universal Discrete Two-Horse Gambling and Krichevsky–Trofimov Confidence Sequences

This module formalizes universal gambling for asymmetric two-horse races on `{0, 1}`-valued
processes (together with its `[0, 1]`-valued Jensen extension), the time-uniform
Krichevsky–Trofimov (KT) confidence sequence and open confidence interval, and counterexamples
refuting both the `[0, 1]` / `(0, 1]` endpoint inclusion and the universal two-distinct-roots
claim, proved under standard Lean axioms:

1. **Universal asymmetric two-horse gambling**: the `Beta(1 / 2, 1 / 2)` constant-bettor mixture
   identity, mixture achievability via `exists_measurable_causalStrategy_wealth_ge_mixture`, and
   the odds-independent measurable causal simplex strategy `ktDiscreteCausalStrategy` achieving
   `asymmetricKTPotential` with exact equality across all positive odds `(o₁, o₂)`.
2. **Continuous KT causal strategy and maximal inequalities**: `ktContCausalStrategy` and Ville
   maximal inequalities for both `[0, 1]`-valued and `{0, 1}`-valued processes.
3. **Log-convexity, open-interval confidence set, and coverage**: log-convexity of
   `m ↦ asymmetricKTPotential t x (1 / m) (1 / (1 - m))` on `(0, 1)`, pathwise equivalence with
   `blueprintConfidenceSet`, open-interval representation
   `hrConfidenceSet t y δ = Set.Ioo (hrLower t y δ) (hrUpper t y δ)`, time-uniform `1 - δ`
   interval coverage, continuous-extension boundary disproof at `t = 1`, and the unique-root
   disproof inside `(0, 1)`.

## Main declarations

* `Papers.arxiv_2207_12382.ktDiscreteCausalStrategy`,
  `Papers.arxiv_2207_12382.measurable_ktDiscreteCausalStrategy`,
  `Papers.arxiv_2207_12382.gamblingWealth_ktDiscreteCausalStrategy_eq`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_wealth_eq_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.integral_constBettorWealth_betaMeasure_eq_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.exists_mixture_causalStrategy_wealth_ge_asymmetricKTPotential`
* `Papers.arxiv_2207_12382.ktContCausalStrategy`,
  `Papers.arxiv_2207_12382.measurable_ktContCausalStrategy`,
  `Papers.arxiv_2207_12382.hr_potential_iSup_ge_le`,
  `Papers.arxiv_2207_12382.hr_potential_exists_ge_le`,
  `Papers.arxiv_2207_12382.hr_potential_iSup_ge_le_of_mem_Icc`,
  `Papers.arxiv_2207_12382.hr_potential_exists_ge_le_of_mem_Icc`
* `Papers.arxiv_2207_12382.isLogConvexOn_asymmetricKTPotential_inv`,
  `Papers.arxiv_2207_12382.hrConfidenceSet`,
  `Papers.arxiv_2207_12382.hrConfidenceSet_eq_blueprintConfidenceSet`,
  `Papers.arxiv_2207_12382.hrLower`,
  `Papers.arxiv_2207_12382.hrUpper`,
  `Papers.arxiv_2207_12382.hrConfidenceSet_eq_Ioo`,
  `Papers.arxiv_2207_12382.hr_interval_coverage`,
  `Papers.arxiv_2207_12382.hr_interval_coverage_of_mem_Icc`,
  `Papers.arxiv_2207_12382.not_exists_Ioo_eq_hrConfidenceSet_Icc_at_one`,
  `Papers.arxiv_2207_12382.not_two_distinct_roots_asymmetricKTPotential_at_one`,
  `Papers.arxiv_2207_12382.not_gamblingWealth_ktShiftedDenom_eq_asymmetricKTPotential`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex`):

* `\label{thm:wealth_lower_bound_asymmetric_coin_betting}` (`main_text.tex:417–465`):
  `Papers.arxiv_2207_12382.ktDiscreteCausalStrategy`,
  `Papers.arxiv_2207_12382.gamblingWealth_ktDiscreteCausalStrategy_eq`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_wealth_eq_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.integral_constBettorWealth_betaMeasure_eq_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.exists_mixture_causalStrategy_wealth_ge_asymmetricKTPotential`,
  `Papers.arxiv_2207_12382.not_gamblingWealth_ktShiftedDenom_eq_asymmetricKTPotential`.
* `\label{thm:hr_interval}`, `\eqref{eq:hr_interval}`, and `[0, 1]` extension
  (`main_text.tex:475–513, 588`):
  `Papers.arxiv_2207_12382.hr_potential_iSup_ge_le`,
  `Papers.arxiv_2207_12382.hr_potential_exists_ge_le`,
  `Papers.arxiv_2207_12382.hr_potential_iSup_ge_le_of_mem_Icc`,
  `Papers.arxiv_2207_12382.isLogConvexOn_asymmetricKTPotential_inv`,
  `Papers.arxiv_2207_12382.hrConfidenceSet_eq_blueprintConfidenceSet`,
  `Papers.arxiv_2207_12382.hrConfidenceSet_eq_Ioo`,
  `Papers.arxiv_2207_12382.hr_interval_coverage`,
  `Papers.arxiv_2207_12382.hr_interval_coverage_of_mem_Icc`.

## Formalization Notes

* In `arXiv:2207.12382` (`main_text.tex:462`), writing `b_t(c^{t-1}) = (∑_{i=1}^{t-1} c_i + 1/2) /
  (t + 1)` for `1`-indexed `t ≥ 1` instead of `(∑_{i=1}^{t-1} c_i + 1/2) / t` (`appendix.tex:297`)
  yields wealth `1 / 2 ≠ 1` at `t = 1, o₁ = o₂ = 2, w₀ = 1, c = ![1]`
  (`Papers.arxiv_2207_12382.not_gamblingWealth_ktShiftedDenom_eq_asymmetricKTPotential`).
* In `arXiv:2207.12382` (`main_text.tex:487`, `\label{thm:hr_interval}`(b)), writing `m ∈ [0, 1]`
  (or `m ∈ (0, 1]`) instead of `m ∈ (0, 1)` in `C_t^π(y^t)` includes boundary points via
  continuous extension: at `t = 1`, `y = ![1]`, `δ = 1 / 4`, the formula simplifies on `(0, 1)`
  to `1 / (2 * m)` with left-hand limit `1 / 2 < 4` as `m → 1⁻`, yielding `(1 / 8, 1]`, which
  equals no `Set.Ioo a b`
  (`Papers.arxiv_2207_12382.not_exists_Ioo_eq_hrConfidenceSet_Icc_at_one`); stated over
  `Set.Ioo 0 1` in `Papers.arxiv_2207_12382.hrConfidenceSet_eq_Ioo`. Moreover, `main_text.tex:512`
  asserts that `asymmetricKTPotential t x (1 / m) (1 / (1 - m)) = 1 / δ` always has two distinct
  real roots for every `δ ∈ (0, 1)`, whereas at `t = 1, x = 1, δ = 1 / 2` the unique root on
  `(0, 1)` is `m = 1 / 4`; see
  `Papers.arxiv_2207_12382.not_two_distinct_roots_asymmetricKTPotential_at_one`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function Set Topology MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Universal asymmetric two-horse gambling -/

private lemma mem_Icc_of_eq_zero_or_one {u : ℝ} (hu : u = 0 ∨ u = 1) :
    u ∈ Set.Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp

private lemma sum_mem_Icc_natCast {t : ℕ} {y : Fin t → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin t, y i) ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
  ⟨Finset.sum_nonneg fun i _ ↦ (hy i).1,
    (Finset.sum_le_sum fun i _ ↦ (hy i).2).trans_eq (by simp)⟩

private noncomputable def twoHorseSimplex (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![p, 1 - p]
  nonneg j := by fin_cases j <;> simp [hp.1, sub_nonneg.mpr hp.2]
  total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [Fin.sum_univ_two]

private lemma sum_ite_pos_mem_Icc (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    (∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) (s : ℝ) :=
  sum_mem_Icc_natCast fun _ ↦ by split_ifs <;> simp

/-- Explicit odds-independent causal Krichevsky–Trofimov simplex strategy for discrete two-horse
races: at round `s` with past odds history `x : Fin s → Fin 2 → ℝ`, it counts positive first-horse
payouts `k = ∑ r, if 0 < x r 0 then 1 else 0` and stakes `ktContBetFrac s k` on coordinate `0`. -/
noncomputable def ktDiscreteCausalStrategy (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    StdSimplex ℝ (Fin 2) :=
  twoHorseSimplex (ktContBetFrac s (∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0))
    (ktContBetFrac_mem_Icc (sum_ite_pos_mem_Icc s x))

/-- Definitional characterization of the simplex weights of `ktDiscreteCausalStrategy`. -/
theorem ktDiscreteCausalStrategy_def (s : ℕ) (x : Fin s → Fin 2 → ℝ) (j : Fin 2) :
    (ktDiscreteCausalStrategy s x).weights j =
      ![ktContBetFrac s (∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0),
        1 - ktContBetFrac s (∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0)] j := by
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm _) j

@[simp, grind =]
theorem ktDiscreteCausalStrategy_weights_zero (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    (ktDiscreteCausalStrategy s x).weights 0 =
      ktContBetFrac s (∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0) := by
  rw [ktDiscreteCausalStrategy_def]; rfl

@[simp, grind =]
theorem ktDiscreteCausalStrategy_weights_one (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    (ktDiscreteCausalStrategy s x).weights 1 =
      1 - ktContBetFrac s (∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0) := by
  rw [ktDiscreteCausalStrategy_def]; rfl

private lemma measurable_ktContBetFrac (s : ℕ) : Measurable (ktContBetFrac s) := by
  rw [show ktContBetFrac s = fun u : ℝ ↦ (u + 1 / 2) / (s + 1 : ℝ) from
    funext (ktContBetFrac_def s)]
  exact (measurable_id.add measurable_const).div_const (s + 1 : ℝ)

private lemma measurable_of_weights_fin_two {α : Type*} [MeasurableSpace α]
    {g : α → StdSimplex ℝ (Fin 2)} {f : α → ℝ} (hf : Measurable f)
    (h0 : ∀ x, (g x).weights 0 = f x) (h1 : ∀ x, (g x).weights 1 = 1 - f x) :
    Measurable g := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  refine Measurable.of_eval fun j ↦ ?_
  fin_cases j
  · rw [show (fun x ↦ (g x).weights ⟨0, by omega⟩) = f from funext h0]; exact hf
  · rw [show (fun x ↦ (g x).weights ⟨1, by omega⟩) = fun x ↦ 1 - f x from funext h1]
    exact measurable_const.sub hf

/-- Each step `ktDiscreteCausalStrategy s` is Borel measurable on `Fin s → Fin 2 → ℝ`. -/
theorem measurable_ktDiscreteCausalStrategy (s : ℕ) :
    Measurable (ktDiscreteCausalStrategy s) := by
  have hsum : Measurable fun x : Fin s → Fin 2 → ℝ ↦
      ∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0 :=
    Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.ite
      (measurableSet_lt measurable_const
        ((measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply r)))
      measurable_const measurable_const
  exact measurable_of_weights_fin_two ((measurable_ktContBetFrac s).comp hsum)
    (ktDiscreteCausalStrategy_weights_zero s) (ktDiscreteCausalStrategy_weights_one s)

/-- **Explicit universal discrete two-horse KT wealth identity**: `ktDiscreteCausalStrategy`
achieves cumulative wealth `w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂` for all `o₁, o₂ > 0`,
`w₀ : ℝ`, `t : ℕ`, and `c : Fin t → ℝ` with `∀ i, c i = 0 ∨ c i = 1`. -/
theorem gamblingWealth_ktDiscreteCausalStrategy_eq {o₁ o₂ : ℝ} (ho₁ : 0 < o₁) (ho₂ : 0 < o₂)
    (w₀ : ℝ) {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    gamblingWealth ktDiscreteCausalStrategy w₀ t (fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]) =
      w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ := by
  have hite : ∀ u : ℝ, u = 0 ∨ u = 1 → (if 0 < o₁ * u then (1 : ℝ) else 0) = u := by
    rintro u (rfl | rfl) <;> simp [ho₁]
  have heq : gamblingWealth ktDiscreteCausalStrategy w₀ t
      (fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]) =
        twoHorseSequentialWealth w₀ o₁ o₂ ktContBetFrac t c := by
    rw [gamblingWealth_def, twoHorseSequentialWealth_def]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsum : (∑ r : Fin i.val,
        if 0 < (![o₁ * c ⟨r.val, r.isLt.trans i.isLt⟩,
            o₂ * (1 - c ⟨r.val, r.isLt.trans i.isLt⟩)] : Fin 2 → ℝ) 0
          then (1 : ℝ) else 0) = ∑ r : Fin i.val, c ⟨r.val, r.isLt.trans i.isLt⟩ :=
      Finset.sum_congr rfl fun r _ ↦ hite _ (hc ⟨r.val, r.isLt.trans i.isLt⟩)
    rw [Fin.sum_univ_two, ktDiscreteCausalStrategy_weights_zero,
      ktDiscreteCausalStrategy_weights_one, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq, twoHorseSequentialWealth_ktContBetFrac_eq_of_eq_zero_or_one ho₁ ho₂ w₀ hc]

/-- **Universal asymmetric two-horse gambling theorem**: there exists a single measurable causal
betting strategy `b` (independent of `o₁` and `o₂`) whose cumulative wealth on
`i ↦ ![o₁ * c i, o₂ * (1 - c i)]` equals `w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂` for all
`o₁ > 0`, `o₂ > 0`, `w₀ : ℝ`, `t : ℕ`, and `{0, 1}`-valued sequences `c : Fin t → ℝ`. -/
theorem exists_causalStrategy_wealth_eq_asymmetricKTPotential :
    ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      (∀ s, Measurable (b s)) ∧
        ∀ {o₁ o₂ : ℝ}, 0 < o₁ → 0 < o₂ → ∀ (w₀ : ℝ) (t : ℕ) {c : Fin t → ℝ},
          (∀ i, c i = 0 ∨ c i = 1) →
            gamblingWealth b w₀ t (fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]) =
              w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ :=
  ⟨ktDiscreteCausalStrategy, measurable_ktDiscreteCausalStrategy,
    fun {_ _} ho₁ ho₂ w₀ _ {_} hc ↦ gamblingWealth_ktDiscreteCausalStrategy_eq ho₁ ho₂ w₀ hc⟩

/-- **`Beta(1 / 2, 1 / 2)` mixture identity for discrete two-horse constant bettors**: for any
`w₀ : ℝ`, `0 ≤ o₁`, `0 ≤ o₂`, and `∀ i, c i = 0 ∨ c i = 1`, integrating
`constBettorWealth w₀ θ o₁ o₂ c` against `betaMeasure (1 / 2) (1 / 2)` yields
`w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂`. -/
theorem integral_constBettorWealth_betaMeasure_eq_asymmetricKTPotential (w₀ : ℝ) {o₁ o₂ : ℝ}
    (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂) {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    ∫ θ, constBettorWealth w₀ θ o₁ o₂ c ∂betaMeasure (1 / 2) (1 / 2) =
      w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ := by
  have hS : (∑ i, c i) ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
    sum_mem_Icc_natCast fun i ↦ mem_Icc_of_eq_zero_or_one (hc i)
  rw [← integral_rpow_mul_rpow_betaMeasure_eq_asymmetricKTPotential hS ho₁ ho₂,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with θ hθ
  rw [constBettorWealth_eq_rpow ho₁ ho₂ hθ hc, mul_assoc]

/-- **`Beta(1 / 2, 1 / 2)` mixture-achievability realization**: for fixed `o₁ > 0`, `o₂ > 0`, and
`0 ≤ w₀`, applying `exists_measurable_causalStrategy_wealth_ge_mixture` over
`betaMeasure (1 / 2) (1 / 2)` to constant-bettor simplex strategies produces a measurable causal
strategy guaranteeing at least `w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂` on every
`{0, 1}`-valued sequence `c`. -/
theorem exists_mixture_causalStrategy_wealth_ge_asymmetricKTPotential {o₁ o₂ : ℝ}
    (ho₁ : 0 < o₁) (ho₂ : 0 < o₂) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      (∀ s, Measurable (b s)) ∧
        ∀ (t : ℕ) {c : Fin t → ℝ}, (∀ i, c i = 0 ∨ c i = 1) →
          w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ ≤
            gamblingWealth b w₀ t (fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]) := by
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  let clampSimplex : ℝ → StdSimplex ℝ (Fin 2) := fun θ ↦
    twoHorseSimplex (max 0 (min 1 θ)) ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 θ)⟩
  have hcs_meas : Measurable clampSimplex :=
    measurable_of_weights_fin_two (measurable_const.max (measurable_const.min measurable_id))
      (fun θ ↦ congrFun (Finsupp.coe_equivFunOnFinite_symm _) 0)
      (fun θ ↦ congrFun (Finsupp.coe_equivFunOnFinite_symm _) 1)
  let bConst : ℝ → (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2) :=
    fun θ _ _ ↦ clampSimplex θ
  have hb_meas : ∀ s, Measurable (Function.uncurry fun θ y ↦ bConst θ s y) := fun _ ↦
    hcs_meas.comp measurable_fst
  let M : Set (Fin 2 → ℝ) := {v | ∀ j, 0 ≤ v j}
  have ho_pos : ∀ j : Fin 2, 0 < (![o₁, o₂] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> simp [ho₁, ho₂]
  have ho_mem : ∀ j : Fin 2, basisOddsVec ![o₁, o₂] j ∈ M := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [ho₁.le, ho₂.le]
  obtain ⟨b_mix, hb_mix_meas, hb_mix_ge⟩ := exists_measurable_causalStrategy_wealth_ge_mixture
    (π := betaMeasure (1 / 2) (1 / 2)) (M := M) (by omega : 1 ≤ 2) (fun _ hv j ↦ hv j) ho_pos
    ho_mem hb_meas (Ψ := fun θ t x ↦ gamblingWealth (bConst θ) 1 t x) hw₀
    (fun θ t x _ ↦ (gamblingWealth_eq_mul_one _ w₀ t x).symm.le)
  refine ⟨b_mix, hb_mix_meas, fun t {c} hc ↦ ?_⟩
  let x : Fin t → Fin 2 → ℝ := fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]
  have hx_mem : ∀ i, x i ∈ M := fun i j ↦ by
    have hci := mem_Icc_of_eq_zero_or_one (hc i)
    fin_cases j <;> simp [x, mul_nonneg ho₁.le hci.1, mul_nonneg ho₂.le (sub_nonneg.mpr hci.2)]
  have hint : ∫ θ, gamblingWealth (bConst θ) 1 t x ∂betaMeasure (1 / 2) (1 / 2) =
      asymmetricKTPotential t (∑ i, c i) o₁ o₂ := by
    rw [← one_mul (asymmetricKTPotential t (∑ i, c i) o₁ o₂),
      ← integral_constBettorWealth_betaMeasure_eq_asymmetricKTPotential 1 ho₁.le ho₂.le hc]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)] with θ hθ
    have hclamp : max (0 : ℝ) (min 1 θ) = θ := by rw [min_eq_right hθ.2, max_eq_right hθ.1]
    have hw0 : (clampSimplex θ).weights 0 = θ :=
      (congrFun (Finsupp.coe_equivFunOnFinite_symm _) 0).trans hclamp
    have hw1 : (clampSimplex θ).weights 1 = 1 - θ :=
      (congrFun (Finsupp.coe_equivFunOnFinite_symm _) 1).trans (by simp [hclamp])
    rw [gamblingWealth_def, constBettorWealth_def]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; dsimp only [bConst, x]
    rw [hw0, hw1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simpa only [hint] using hb_mix_ge t x hx_mem

/-! ### Continuous KT causal strategy and maximal inequalities -/

private lemma clamp_sum_mem_Icc (m : ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    max (0 : ℝ) (min (s : ℝ) (∑ r : Fin s, m * x r 0)) ∈ Set.Icc (0 : ℝ) (s : ℝ) :=
  ⟨le_max_left 0 _, max_le (Nat.cast_nonneg s) (min_le_left (s : ℝ) _)⟩

/-- Causal Krichevsky–Trofimov simplex strategy for the continuous two-horse race at candidate
parameter `m`, staking `ktContBetFrac s (max 0 (min s (∑ r, m * x r 0)))` on coordinate `0`. -/
noncomputable def ktContCausalStrategy (m : ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    StdSimplex ℝ (Fin 2) :=
  twoHorseSimplex (ktContBetFrac s (max 0 (min (s : ℝ) (∑ r : Fin s, m * x r 0))))
    (ktContBetFrac_mem_Icc (clamp_sum_mem_Icc m s x))

/-- Definitional characterization of the simplex weights of `ktContCausalStrategy`. -/
theorem ktContCausalStrategy_def (m : ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) (j : Fin 2) :
    (ktContCausalStrategy m s x).weights j =
      ![ktContBetFrac s (max 0 (min (s : ℝ) (∑ r : Fin s, m * x r 0))),
        1 - ktContBetFrac s (max 0 (min (s : ℝ) (∑ r : Fin s, m * x r 0)))] j := by
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm _) j

@[simp, grind =]
theorem ktContCausalStrategy_weights_zero (m : ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    (ktContCausalStrategy m s x).weights 0 =
      ktContBetFrac s (max 0 (min (s : ℝ) (∑ r : Fin s, m * x r 0))) := by
  rw [ktContCausalStrategy_def]; rfl

@[simp, grind =]
theorem ktContCausalStrategy_weights_one (m : ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    (ktContCausalStrategy m s x).weights 1 =
      1 - ktContBetFrac s (max 0 (min (s : ℝ) (∑ r : Fin s, m * x r 0))) := by
  rw [ktContCausalStrategy_def]; rfl

/-- Measurability of `ktContCausalStrategy m s` for every `m : ℝ` and `s : ℕ`. -/
theorem measurable_ktContCausalStrategy (m : ℝ) (s : ℕ) :
    Measurable (ktContCausalStrategy m s) := by
  have hsum : Measurable fun x : Fin s → Fin 2 → ℝ ↦ ∑ r : Fin s, m * x r 0 :=
    Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.mul ((measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply r))
  have hclamp : Measurable fun x : Fin s → Fin 2 → ℝ ↦
      max (0 : ℝ) (min (s : ℝ) (∑ r : Fin s, m * x r 0)) :=
    measurable_const.max (measurable_const.min hsum)
  exact measurable_of_weights_fin_two ((measurable_ktContBetFrac s).comp hclamp)
    (ktContCausalStrategy_weights_zero m s) (ktContCausalStrategy_weights_one m s)

private lemma asymmetricKTPotential_le_twoHorseWealthProcess_ktContCausalStrategy
    {Ω : Type*} {Y : ℕ → Ω → ℝ} (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (t : ℕ) (ω : Ω) :
    asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / m) (1 / (1 - m)) ≤
      twoHorseWealthProcess (ktContCausalStrategy m) 1 Y m t ω := by
  have hm0 : 0 < 1 / m := one_div_pos.mpr hm.1
  have hm1 : 0 < 1 / (1 - m) := one_div_pos.mpr (sub_pos.mpr hm.2)
  have hge := kt_continuous_two_horse_wealth_ge hm0 hm1 zero_le_one
    (fun i : Fin t ↦ Y i.val ω) (fun i ↦ hY_mem i.val ω)
  rw [one_mul] at hge
  refine hge.trans_eq ?_
  rw [twoHorseSequentialWealth_def, twoHorseWealthProcess_def, gamblingWealthProcess_def,
    gamblingWealth_def]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hrec : (∑ r : Fin i.val, m * twoHorseOddsVec (Y r.val ω) m 0) =
      ∑ r : Fin i.val, Y r.val ω :=
    Finset.sum_congr rfl fun r _ ↦ by rw [twoHorseOddsVec_zero, mul_div_cancel₀ _ hm.1.ne']
  have hS_mem : (∑ r : Fin i.val, Y r.val ω) ∈ Set.Icc (0 : ℝ) (i.val : ℝ) :=
    sum_mem_Icc_natCast fun r ↦ hY_mem r.val ω
  have hclamp : max (0 : ℝ) (min (i.val : ℝ) (∑ r : Fin i.val, Y r.val ω)) =
      ∑ r : Fin i.val, Y r.val ω := by rw [min_eq_right hS_mem.2, max_eq_right hS_mem.1]
  rw [Fin.sum_univ_two, ktContCausalStrategy_weights_zero, ktContCausalStrategy_weights_one,
    twoHorseOddsVec_zero, twoHorseOddsVec_one]
  dsimp only at hrec ⊢; rw [hrec, hclamp]; ring

private lemma twoHorseWealthProcess_ktDiscreteCausalStrategy_eq
    {Ω : Type*} {Y : ℕ → Ω → ℝ} (hY_bin : ∀ t ω, Y t ω = 0 ∨ Y t ω = 1)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (t : ℕ) (ω : Ω) :
    twoHorseWealthProcess ktDiscreteCausalStrategy 1 Y m t ω =
      asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / m) (1 / (1 - m)) := by
  have hm0 : 0 < 1 / m := one_div_pos.mpr hm.1
  have hm1 : 0 < 1 / (1 - m) := one_div_pos.mpr (sub_pos.mpr hm.2)
  rw [twoHorseWealthProcess_def, gamblingWealthProcess_def]
  have hvec : (fun i : Fin t ↦ twoHorseOddsVec (Y i.val ω) m) =
      fun i : Fin t ↦ ![(1 / m) * Y i.val ω, (1 / (1 - m)) * (1 - Y i.val ω)] := by
    ext i j; fin_cases j <;> simp [div_eq_inv_mul]
  rw [hvec, gamblingWealth_ktDiscreteCausalStrategy_eq hm0 hm1 1 (fun i ↦ hY_bin i.val ω),
    one_mul]

section MaximalInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ}

/-- **Continuous `[0, 1]`-valued maximal inequality (`ℝ≥0∞`-supremum form)**: for `[0, 1]`-valued
`Y` with conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`, the probability that
`⨆ t ≥ 1, asymmetricKTPotential t (∑ i : Fin t, Y i ω) (1 / μ) (1 / (1 - μ))` reaches `1 / δ` is
at most `δ`. -/
theorem hr_potential_iSup_ge_le_of_mem_Icc (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ t : {t : ℕ // 1 ≤ t},
      ENNReal.ofReal
        (asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / μ) (1 / (1 - μ)))} ≤ δ := by
  have hmart := martingale_twoHorseWealthProcess_of_eq hY_meas hY_mem hμ hY_mean
    (measurable_ktContCausalStrategy μ) 1
  have hville := ville_iSup_div_ge hmart.supermartingale
    (twoHorseWealthProcess_nonneg (ktContCausalStrategy μ) zero_le_one hY_mem hμ)
    (fun _ ↦ by simp) hδ.1
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans hville
  intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans hω (iSup_mono fun t ↦ ?_); rw [twoHorseWealthProcess_zero, div_one]
  exact ENNReal.ofReal_le_ofReal
    (asymmetricKTPotential_le_twoHorseWealthProcess_ktContCausalStrategy hY_mem hμ t.val ω)

/-- **Continuous `[0, 1]`-valued maximal inequality (existential crossing form)**: for
`[0, 1]`-valued `Y` with conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ≥ 1, 1 / δ ≤ asymmetricKTPotential t (∑ i, Y i ω) (1 / μ) (1 / (1 - μ))} ≤ δ`. -/
theorem hr_potential_exists_ge_le_of_mem_Icc (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1,
      1 / δ ≤ asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / μ) (1 / (1 - μ))} ≤ δ := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (hr_potential_iSup_ge_le_of_mem_Icc hY_meas hY_mem hμ hY_mean hδ)
  rintro ω ⟨t, ht, hle⟩
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_iSup (fun s : {s : ℕ // 1 ≤ s} ↦ ENNReal.ofReal
      (asymmetricKTPotential s (∑ i : Fin s, Y i.val ω) (1 / μ) (1 / (1 - μ)))) ⟨t, ht⟩)

/-- **Discrete two-horse KT maximal inequality (`ℝ≥0∞`-supremum form)**: for `{0, 1}`-valued `Y`
with conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ t ≥ 1, ENNReal.ofReal (ϕ̃_t(S_t; 1 / μ, 1 / (1 - μ)))} ≤ δ`.
-/
theorem hr_potential_iSup_ge_le (hY_meas : ∀ t, Measurable (Y t))
    (hY_bin : ∀ t ω, Y t ω = 0 ∨ Y t ω = 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ t : {t : ℕ // 1 ≤ t},
      ENNReal.ofReal
        (asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / μ) (1 / (1 - μ)))} ≤ δ := by
  have hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1 := fun t ω ↦ mem_Icc_of_eq_zero_or_one (hY_bin t ω)
  have hmart := martingale_twoHorseWealthProcess_of_eq hY_meas hY_mem hμ hY_mean
    measurable_ktDiscreteCausalStrategy 1
  have hville := ville_iSup_div_ge hmart.supermartingale
    (twoHorseWealthProcess_nonneg ktDiscreteCausalStrategy zero_le_one hY_mem hμ)
    (fun _ ↦ by simp) hδ.1
  have hsup (ω : Ω) : (⨆ t : {t : ℕ // 1 ≤ t}, ENNReal.ofReal
      (asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / μ) (1 / (1 - μ)))) =
      ⨆ t : {t : ℕ // 1 ≤ t}, ENNReal.ofReal
        (twoHorseWealthProcess ktDiscreteCausalStrategy 1 Y μ t ω /
          twoHorseWealthProcess ktDiscreteCausalStrategy 1 Y μ 0 ω) :=
    iSup_congr fun t ↦ by rw [twoHorseWealthProcess_zero, div_one,
      twoHorseWealthProcess_ktDiscreteCausalStrategy_eq hY_bin hμ]
  simp_rw [hsup]; exact hville

/-- **Discrete two-horse KT maximal inequality (existential crossing form)**: for `{0, 1}`-valued
`Y` with conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ≥ 1, 1 / δ ≤ asymmetricKTPotential t (∑ i, Y i ω) (1 / μ) (1 / (1 - μ))} ≤ δ`. -/
theorem hr_potential_exists_ge_le (hY_meas : ∀ t, Measurable (Y t))
    (hY_bin : ∀ t ω, Y t ω = 0 ∨ Y t ω = 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1,
      1 / δ ≤ asymmetricKTPotential t (∑ i : Fin t, Y i.val ω) (1 / μ) (1 / (1 - μ))} ≤ δ :=
  hr_potential_exists_ge_le_of_mem_Icc hY_meas
    (fun t ω ↦ mem_Icc_of_eq_zero_or_one (hY_bin t ω)) hμ hY_mean hδ

end MaximalInequalities

/-! ### Log-convexity, open-interval confidence set, coverage, and boundary counterexample -/

/-- For any `t : ℕ` and `x ∈ Set.Icc 0 (t : ℝ)`, the candidate-mean potential
`m ↦ asymmetricKTPotential t x (1 / m) (1 / (1 - m))` is log-convex on `Set.Ioo 0 1`. -/
theorem isLogConvexOn_asymmetricKTPotential_inv {t : ℕ} {x : ℝ} (hx : x ∈ Set.Icc 0 (t : ℝ)) :
    IsLogConvexOn (Set.Ioo (0 : ℝ) 1)
      (fun m ↦ asymmetricKTPotential t x (1 / m) (1 / (1 - m))) := by
  refine ((isLogConvexOn_rpow_neg_mul_one_sub_rpow_neg hx).const_mul (ktBetaRatio_pos hx)).congr
    fun m hm ↦ ?_
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  rw [asymmetricKTPotential_def, one_div, one_div, Real.inv_rpow hm.1.le,
    ← Real.rpow_neg hm.1.le, Real.inv_rpow hm1.le, ← Real.rpow_neg hm1.le, mul_comm]

private lemma continuousAt_asymmetricKTPotential_inv (t : ℕ) (x : ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun u ↦ asymmetricKTPotential t x (1 / u) (1 / (1 - u))) m := by
  rw [show (fun u ↦ asymmetricKTPotential t x (1 / u) (1 / (1 - u))) =
      fun u ↦ (1 / u) ^ x * (1 / (1 - u)) ^ ((t : ℝ) - x) * ktBetaRatio t x from
    funext fun u ↦ asymmetricKTPotential_def t x (1 / u) (1 / (1 - u))]
  have hm1 : 1 - m ≠ 0 := (sub_pos.mpr hm.2).ne'
  have hc1 : ContinuousAt (fun u : ℝ ↦ (1 / u) ^ x) m :=
    (continuousAt_const.div continuousAt_id hm.1.ne').rpow continuousAt_const
      (Or.inl (one_div_ne_zero hm.1.ne'))
  have hc2 : ContinuousAt (fun u : ℝ ↦ (1 / (1 - u)) ^ ((t : ℝ) - x)) m :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hm1).rpow continuousAt_const
      (Or.inl (one_div_ne_zero hm1))
  exact (hc1.mul hc2).mul continuousAt_const

private lemma isOpen_sublevel_asymmetricKTPotential_inv (t : ℕ) (x c : ℝ) :
    IsOpen {m ∈ Set.Ioo (0 : ℝ) 1 | asymmetricKTPotential t x (1 / m) (1 / (1 - m)) < c} := by
  rw [isOpen_iff_mem_nhds]; rintro m ⟨hm_mem, hm_lt⟩
  exact Filter.inter_mem (isOpen_Ioo.mem_nhds hm_mem)
    ((continuousAt_asymmetricKTPotential_inv t x hm_mem).preimage_mem_nhds
      (isOpen_Iio.mem_nhds hm_lt))

/-- Sequentially intersected two-horse KT confidence set on `(0, 1)`:
`{m ∈ (0, 1) | ∀ i ∈ [1, t], ϕ̃_i(∑_{j < i} y_j; 1 / m, 1 / (1 - m)) < 1 / δ}`. -/
def hrConfidenceSet (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) : Set ℝ :=
  {m ∈ Set.Ioo 0 1 | ∀ (i : ℕ), 1 ≤ i → ∀ (hit : i ≤ t),
    asymmetricKTPotential i (∑ j : Fin i, y ⟨j.val, j.isLt.trans_le hit⟩)
      (1 / m) (1 / (1 - m)) < 1 / δ}

/-- Definitional formula for `hrConfidenceSet`. -/
theorem hrConfidenceSet_def (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    hrConfidenceSet t y δ = {m ∈ Set.Ioo 0 1 | ∀ (i : ℕ), 1 ≤ i → ∀ (hit : i ≤ t),
      asymmetricKTPotential i (∑ j : Fin i, y ⟨j.val, j.isLt.trans_le hit⟩)
        (1 / m) (1 / (1 - m)) < 1 / δ} := by rfl

@[simp, grind =]
theorem mem_hrConfidenceSet_iff {t : ℕ} {y : Fin t → ℝ} {δ m : ℝ} :
    m ∈ hrConfidenceSet t y δ ↔ m ∈ Set.Ioo 0 1 ∧ ∀ (i : ℕ), 1 ≤ i → ∀ (hit : i ≤ t),
      asymmetricKTPotential i (∑ j : Fin i, y ⟨j.val, j.isLt.trans_le hit⟩)
        (1 / m) (1 / (1 - m)) < 1 / δ := by rfl

@[simp, grind =]
theorem hrConfidenceSet_zero (y : Fin 0 → ℝ) (δ : ℝ) : hrConfidenceSet 0 y δ = Set.Ioo 0 1 := by
  ext m; simp only [mem_hrConfidenceSet_iff, and_iff_left_iff_imp]; omega

/-- Pathwise coincidence between `hrConfidenceSet` and `blueprintConfidenceSet` for `{0, 1}`-valued
processes under `ktDiscreteCausalStrategy`. -/
theorem hrConfidenceSet_eq_blueprintConfidenceSet {Ω : Type*} {Y : ℕ → Ω → ℝ}
    (hY_bin : ∀ t ω, Y t ω = 0 ∨ Y t ω = 1) (t : ℕ) (ω : Ω) (δ : ℝ) :
    hrConfidenceSet t (fun i : Fin t ↦ Y i.val ω) δ =
      blueprintConfidenceSet (fun _ ↦ ktDiscreteCausalStrategy) 1 Y t ω δ := by
  ext m; simp only [mem_hrConfidenceSet_iff, mem_blueprintConfidenceSet_iff, Set.mem_Icc, div_one]
  refine and_congr_right fun hm ↦ ⟨fun h i ⟨hi1, hit⟩ ↦ ?_, fun h i hi1 hit ↦ ?_⟩
  · rw [twoHorseWealthProcess_ktDiscreteCausalStrategy_eq hY_bin hm]
    exact h i hi1 hit
  · have hi := h i ⟨hi1, hit⟩
    rwa [twoHorseWealthProcess_ktDiscreteCausalStrategy_eq hY_bin hm] at hi

/-- Lower confidence endpoint `μ_t^low(y^t; δ)`, equal to `sInf (hrConfidenceSet t y δ)` when
`hrConfidenceSet t y δ` is nonempty and `0` otherwise. -/
noncomputable def hrLower (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) : ℝ :=
  @ite ℝ (hrConfidenceSet t y δ).Nonempty (Classical.propDecidable _)
    (sInf (hrConfidenceSet t y δ)) 0

/-- Definitional formula for `hrLower`. -/
theorem hrLower_def (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    hrLower t y δ = @ite ℝ (hrConfidenceSet t y δ).Nonempty (Classical.propDecidable _)
      (sInf (hrConfidenceSet t y δ)) 0 := by rfl

/-- Upper confidence endpoint `μ_t^up(y^t; δ)`, equal to `sSup (hrConfidenceSet t y δ)` when
`hrConfidenceSet t y δ` is nonempty and `0` otherwise. -/
noncomputable def hrUpper (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) : ℝ :=
  @ite ℝ (hrConfidenceSet t y δ).Nonempty (Classical.propDecidable _)
    (sSup (hrConfidenceSet t y δ)) 0

/-- Definitional formula for `hrUpper`. -/
theorem hrUpper_def (t : ℕ) (y : Fin t → ℝ) (δ : ℝ) :
    hrUpper t y δ = @ite ℝ (hrConfidenceSet t y δ).Nonempty (Classical.propDecidable _)
      (sSup (hrConfidenceSet t y δ)) 0 := by rfl

@[grind =]
theorem hrLower_of_nonempty {t : ℕ} {y : Fin t → ℝ} {δ : ℝ}
    (h : (hrConfidenceSet t y δ).Nonempty) :
    hrLower t y δ = sInf (hrConfidenceSet t y δ) := by simp [hrLower_def, h]

@[grind =]
theorem hrUpper_of_nonempty {t : ℕ} {y : Fin t → ℝ} {δ : ℝ}
    (h : (hrConfidenceSet t y δ).Nonempty) :
    hrUpper t y δ = sSup (hrConfidenceSet t y δ) := by simp [hrUpper_def, h]

private lemma nonempty_open_convex_subset_Ioo_eq_Ioo {U : Set ℝ} (hne : U.Nonempty)
    (hU_sub : U ⊆ Set.Ioo 0 1) (hU_open : IsOpen U) (hU_conv : Convex ℝ U) :
    0 ≤ sInf U ∧ sInf U ≤ sSup U ∧ sSup U ≤ 1 ∧ U = Set.Ioo (sInf U) (sSup U) := by
  have hbdd_below : BddBelow U := ⟨0, fun m hm ↦ (hU_sub hm).1.le⟩
  have hbdd_above : BddAbove U := ⟨1, fun m hm ↦ (hU_sub hm).2.le⟩
  have hlo_le_hi : sInf U ≤ sSup U := by
    obtain ⟨u₀, hu₀⟩ := hne
    exact (csInf_le hbdd_below hu₀).trans (le_csSup hbdd_above hu₀)
  have hconn : IsConnected U := ⟨hne, Real.convex_iff_isPreconnected.mp hU_conv⟩
  have hsub_Ioo : U ⊆ Set.Ioo (sInf U) (sSup U) := fun m hm ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open m hm
    have hleft : m - ε / 2 ∈ U := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, show m - ε / 2 - m = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith
    have hright : m + ε / 2 ∈ U := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, show m + ε / 2 - m = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith
    exact ⟨(csInf_le hbdd_below hleft).trans_lt (by linarith),
      (by linarith : m < m + ε / 2).trans_le (le_csSup hbdd_above hright)⟩
  exact ⟨le_csInf hne fun m hm ↦ (hU_sub hm).1.le, hlo_le_hi,
    csSup_le hne fun m hm ↦ (hU_sub hm).2.le,
    Set.Subset.antisymm hsub_Ioo (hconn.Ioo_csInf_csSup_subset hbdd_below hbdd_above)⟩

/-- **Open-interval representation of `hrConfidenceSet`**: for any `t : ℕ`, `y : Fin t → ℝ` with
`∀ i, y i ∈ Set.Icc 0 1`, and `δ : ℝ`, `hrConfidenceSet t y δ` equals
`Set.Ioo (hrLower t y δ) (hrUpper t y δ)` with `0 ≤ hrLower t y δ ≤ hrUpper t y δ ≤ 1`. -/
theorem hrConfidenceSet_eq_Ioo {t : ℕ} {y : Fin t → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) (δ : ℝ) :
    0 ≤ hrLower t y δ ∧ hrLower t y δ ≤ hrUpper t y δ ∧ hrUpper t y δ ≤ 1 ∧
      hrConfidenceSet t y δ = Set.Ioo (hrLower t y δ) (hrUpper t y δ) := by
  have hfin_eq : hrConfidenceSet t y δ = Set.Ioo (0 : ℝ) 1 ∩
      ⋂ k : Fin t, {m ∈ Set.Ioo (0 : ℝ) 1 |
        asymmetricKTPotential (k.val + 1)
          (∑ j : Fin (k.val + 1), y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩)
          (1 / m) (1 / (1 - m)) < 1 / δ} := by
    ext m; simp only [mem_hrConfidenceSet_iff, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨hm, hall⟩ ↦ ⟨hm, fun k ↦ ⟨hm, hall (k.val + 1) (Nat.succ_pos k.val)
      (Nat.succ_le_of_lt k.isLt)⟩⟩, fun ⟨hm, hall⟩ ↦ ⟨hm, fun i hi hit ↦ ?_⟩⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨k₀, rfl⟩
    exact (hall ⟨k₀, by omega⟩).2
  have hopen : IsOpen (hrConfidenceSet t y δ) := hfin_eq ▸
    isOpen_Ioo.inter (isOpen_iInter_of_finite fun k ↦
      isOpen_sublevel_asymmetricKTPotential_inv (k.val + 1) _ (1 / δ))
  have hconv : Convex ℝ (hrConfidenceSet t y δ) := by
    rw [hfin_eq]; refine (convex_Ioo 0 1).inter (convex_iInter fun k ↦ ?_)
    exact (isLogConvexOn_asymmetricKTPotential_inv
      (sum_mem_Icc_natCast fun j ↦
        hy ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩)).convex_lt (1 / δ)
  by_cases hne : (hrConfidenceSet t y δ).Nonempty
  · rw [hrLower_of_nonempty hne, hrUpper_of_nonempty hne]
    exact nonempty_open_convex_subset_Ioo_eq_Ioo hne (fun _ hm ↦ hm.1) hopen hconv
  · simp [hrLower_def, hrUpper_def, Set.not_nonempty_iff_eq_empty.mp hne]

section IntervalCoverage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ}

/-- **Continuous `[0, 1]`-valued KT confidence-interval coverage**: for `[0, 1]`-valued `Y` with
conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (hrLower t (Y^t ω) δ) (hrUpper t (Y^t ω) δ)} ≤ δ`. -/
theorem hr_interval_coverage_of_mem_Icc (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (hrLower t (fun i : Fin t ↦ Y i.val ω) δ)
      (hrUpper t (fun i : Fin t ↦ Y i.val ω) δ)} ≤ δ := by
  have hevent : {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (hrLower t (fun i : Fin t ↦ Y i.val ω) δ)
      (hrUpper t (fun i : Fin t ↦ Y i.val ω) δ)} =
      {ω | ∃ i ≥ 1,
        1 / δ ≤ asymmetricKTPotential i (∑ j : Fin i, Y j.val ω) (1 / μ) (1 / (1 - μ))} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨t, _, hnot⟩
      rw [← (hrConfidenceSet_eq_Ioo (fun i : Fin t ↦ hY_mem i.val ω) δ).2.2.2,
        mem_hrConfidenceSet_iff] at hnot
      push Not at hnot; obtain ⟨i, hi, _, hge⟩ := hnot hμ; exact ⟨i, hi, hge⟩
    · rintro ⟨i, hi, hge⟩; refine ⟨i, hi, ?_⟩
      rw [← (hrConfidenceSet_eq_Ioo (fun j : Fin i ↦ hY_mem j.val ω) δ).2.2.2,
        mem_hrConfidenceSet_iff]
      exact fun hmem ↦ not_lt_of_ge hge (hmem.2 i hi le_rfl)
  rw [hevent]; exact hr_potential_exists_ge_le_of_mem_Icc hY_meas hY_mem hμ hY_mean hδ

/-- **Discrete two-horse KT confidence-interval coverage**: for `{0, 1}`-valued `Y` with
conditional mean `μ ∈ (0, 1)` and `δ ∈ (0, 1]`,
`P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (hrLower t (Y^t ω) δ) (hrUpper t (Y^t ω) δ)} ≤ δ`. -/
theorem hr_interval_coverage (hY_meas : ∀ t, Measurable (Y t))
    (hY_bin : ∀ t ω, Y t ω = 0 ∨ Y t ω = 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1, μ ∉ Set.Ioo (hrLower t (fun i : Fin t ↦ Y i.val ω) δ)
      (hrUpper t (fun i : Fin t ↦ Y i.val ω) δ)} ≤ δ :=
  hr_interval_coverage_of_mem_Icc hY_meas
    (fun t ω ↦ mem_Icc_of_eq_zero_or_one (hY_bin t ω)) hμ hY_mean hδ

end IntervalCoverage

/-- **Shifted-denominator KT counterexample**: staking `(k + 1 / 2) / (t + 1)` at `1`-indexed round
`t ≥ 1` (`(k + 1 / 2) / (s + 2)` after `s = t - 1` prior rounds) defines a valid causal simplex
strategy whose cumulative wealth equals `1 / 2` instead of `1 * asymmetricKTPotential 1 1 2 2 = 1`
at `t = 1, o₁ = o₂ = 2, w₀ = 1, c = ![1]`. -/
theorem not_gamblingWealth_ktShiftedDenom_eq_asymmetricKTPotential :
    (∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      ∀ s x, (b s x).weights 0 =
        ((∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0) + 1 / 2) / ((s : ℝ) + 2)) ∧
      ∀ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
        (∀ s x, (b s x).weights 0 =
          ((∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0) + 1 / 2) / ((s : ℝ) + 2)) →
        gamblingWealth b 1 1 (fun i : Fin 1 ↦
            ![2 * (![1] : Fin 1 → ℝ) i, 2 * (1 - (![1] : Fin 1 → ℝ) i)]) = 1 / 2 ∧
          gamblingWealth b 1 1 (fun i : Fin 1 ↦
              ![2 * (![1] : Fin 1 → ℝ) i, 2 * (1 - (![1] : Fin 1 → ℝ) i)]) ≠
            1 * asymmetricKTPotential 1 (∑ i : Fin 1, (![1] : Fin 1 → ℝ) i) 2 2 := by
  refine ⟨⟨fun s x ↦
    let hk := sum_ite_pos_mem_Icc s x
    twoHorseSimplex (((∑ r : Fin s, if 0 < x r 0 then (1 : ℝ) else 0) + 1 / 2) / ((s : ℝ) + 2))
      ⟨div_nonneg (by linarith [hk.1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [hk.2])⟩,
    fun s x ↦ congrFun (Finsupp.coe_equivFunOnFinite_symm _) 0⟩, fun b hb ↦ ?_⟩
  have hkt11 : ktBetaRatio 1 1 = 1 / 2 := by
    have hs := ktBetaRatio_succ_succ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (0 : ℕ) by simp)
    rw [zero_add, ktBetaRatio_zero] at hs; norm_num at hs; exact hs
  have hgw : gamblingWealth b 1 1 (fun i : Fin 1 ↦
      ![2 * (![1] : Fin 1 → ℝ) i, 2 * (1 - (![1] : Fin 1 → ℝ) i)]) = 1 / 2 := by
    rw [gamblingWealth_def, Fin.prod_univ_one, Fin.sum_univ_two, hb]
    simp only [Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hpot : 1 * asymmetricKTPotential 1 (∑ i : Fin 1, (![1] : Fin 1 → ℝ) i) 2 2 = 1 := by
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, asymmetricKTPotential_def, hkt11]; norm_num
  exact ⟨hgw, by linarith⟩

private lemma asymmetricKTPotential_one_one_eq_inv_two_mul {m : ℝ} (hm0 : m ≠ 0) :
    asymmetricKTPotential 1 1 (1 / m) (1 / (1 - m)) = 1 / (2 * m) := by
  have hkt11 : ktBetaRatio 1 1 = 1 / 2 := by
    have hs := ktBetaRatio_succ_succ (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (0 : ℕ) by simp)
    rw [zero_add, ktBetaRatio_zero] at hs; norm_num at hs; exact hs
  rw [asymmetricKTPotential_def, Nat.cast_one, sub_self, Real.rpow_zero, mul_one, Real.rpow_one,
    hkt11]
  field_simp [hm0]

/-- **Continuous-limit boundary endpoint counterexample (`main_text.tex:487`)**: on `Set.Ioo 0 1`,
`m ↦ asymmetricKTPotential 1 (∑ j, ![1] j) (1 / m) (1 / (1 - m))` equals `1 / (2 * m)`, whose
left-hand limit at `m = 1` is `1 / 2`. Extending this function continuously to `Set.Icc 0 1` at
`m = 1` produces a sublevel set at `δ = 1 / 4` (`(1 / 8, 1]`) that contains `1` and equals no
open interval `Set.Ioo a b`. -/
theorem not_exists_Ioo_eq_hrConfidenceSet_Icc_at_one :
    let f_ext : ℝ → ℝ := fun m ↦
      if m = 1 then 1 / 2 else asymmetricKTPotential 1 (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j)
        (1 / m) (1 / (1 - m))
    (∀ m ∈ Set.Ioo (0 : ℝ) 1, f_ext m =
        asymmetricKTPotential 1 (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j) (1 / m) (1 / (1 - m))) ∧
      Tendsto (fun m : ℝ ↦ asymmetricKTPotential 1 (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j)
          (1 / m) (1 / (1 - m))) (𝓝[<] 1) (𝓝 (f_ext 1)) ∧
      (1 : ℝ) ∈ {m ∈ Set.Icc (0 : ℝ) 1 | f_ext m < 1 / (1 / 4 : ℝ)} ∧
      (1 : ℝ) ∈ {m ∈ Set.Ioc (0 : ℝ) 1 | f_ext m < 4} ∧
      (¬ ∃ a b : ℝ, {m ∈ Set.Ioc (0 : ℝ) 1 | f_ext m < 4} = Set.Ioo a b) ∧
      (¬ ∃ a b : ℝ, {m ∈ Set.Icc (0 : ℝ) 1 | f_ext m < 1 / (1 / 4 : ℝ)} = Set.Ioo a b) := by
  intro f_ext
  have hsum1 : (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j) = 1 := by simp
  have h_eq : ∀ m ∈ Set.Ioo (0 : ℝ) 1,
      asymmetricKTPotential 1 (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j) (1 / m) (1 / (1 - m)) =
        1 / (2 * m) := fun m hm ↦ by
    rw [hsum1, asymmetricKTPotential_one_one_eq_inv_two_mul hm.1.ne']
  have hlim_aux : Tendsto (fun m : ℝ ↦ 1 / (2 * m)) (𝓝[<] 1) (𝓝 (1 / (2 * (1 : ℝ)))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.mul tendsto_id) (by norm_num)).mono_left
      nhdsWithin_le_nhds
  have h_ev : (fun m : ℝ ↦ asymmetricKTPotential 1 (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j)
      (1 / m) (1 / (1 - m))) =ᶠ[𝓝[<] 1] fun m : ℝ ↦ 1 / (2 * m) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with m hm using h_eq m hm
  have hlim : Tendsto (fun m : ℝ ↦ asymmetricKTPotential 1 (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j)
      (1 / m) (1 / (1 - m))) (𝓝[<] 1) (𝓝 (f_ext 1)) := by
    rw [show f_ext 1 = 1 / (2 * (1 : ℝ)) by simp [f_ext]]
    exact hlim_aux.congr' h_ev.symm
  have h1_Icc : (1 : ℝ) ∈ {m ∈ Set.Icc (0 : ℝ) 1 | f_ext m < 1 / (1 / 4 : ℝ)} := by
    refine ⟨by simp, ?_⟩
    simp [f_ext]; norm_num
  have h1_Ioc : (1 : ℝ) ∈ {m ∈ Set.Ioc (0 : ℝ) 1 | f_ext m < 4} := by
    refine ⟨by simp, ?_⟩
    simp [f_ext]; norm_num
  have hno_max : ∀ {T : Set ℝ}, (1 : ℝ) ∈ T → (∀ m ∈ T, m ≤ 1) →
      ¬ ∃ a b : ℝ, T = Set.Ioo a b := fun h1T hle ⟨a, b, hab⟩ ↦ by
    have h1ab : (1 : ℝ) ∈ Set.Ioo a b := hab ▸ h1T
    linarith [hle _ (hab.symm ▸ (show (1 + b) / 2 ∈ Set.Ioo a b from
      ⟨by linarith [h1ab.1, h1ab.2], by linarith [h1ab.2]⟩)), h1ab.2]
  exact ⟨fun m hm ↦ by simp [f_ext, hm.2.ne], hlim, h1_Icc, h1_Ioc,
    hno_max h1_Ioc (fun _ hm ↦ hm.1.2), hno_max h1_Icc (fun _ hm ↦ hm.1.2)⟩

/-- **Unique-root counterexample (`main_text.tex:512`)**: at `t = 1`, `x = 1`, and
`δ = 1 / 2 ∈ Set.Ioo 0 1`, the equation
`asymmetricKTPotential 1 1 (1 / m) (1 / (1 - m)) = 1 / (1 / 2)` has the unique root `m = 1 / 4`
on `Set.Ioo 0 1` (and indeed for all `m ≠ 0`), refuting `main_text.tex:512`'s claim that two
distinct roots always exist for every `δ ∈ (0, 1)`. -/
theorem not_two_distinct_roots_asymmetricKTPotential_at_one :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ m ∈ Set.Ioo (0 : ℝ) 1,
        asymmetricKTPotential 1 1 (1 / m) (1 / (1 - m)) = 1 / (1 / 2 : ℝ) ↔ m = 1 / 4) ∧
      ¬ ∃ m₁ m₂ : ℝ, m₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ m₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ m₁ ≠ m₂ ∧
        asymmetricKTPotential 1 1 (1 / m₁) (1 / (1 - m₁)) = 1 / (1 / 2 : ℝ) ∧
        asymmetricKTPotential 1 1 (1 / m₂) (1 / (1 - m₂)) = 1 / (1 / 2 : ℝ) := by
  have hiff : ∀ m ∈ Set.Ioo (0 : ℝ) 1,
      asymmetricKTPotential 1 1 (1 / m) (1 / (1 - m)) = 1 / (1 / 2 : ℝ) ↔ m = 1 / 4 := by
    intro m hm
    rw [asymmetricKTPotential_one_one_eq_inv_two_mul hm.1.ne']
    constructor
    · intro h
      have hmul : 1 = 2 * (2 * m) :=
        (div_eq_iff (mul_ne_zero two_ne_zero hm.1.ne')).mp (by linarith)
      linarith
    · rintro rfl; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hiff, ?_⟩
  rintro ⟨m₁, m₂, hm₁, hm₂, hne, h1, h2⟩
  exact hne (((hiff m₁ hm₁).mp h1).trans ((hiff m₂ hm₂).mp h2).symm)

end Papers.arxiv_2207_12382
