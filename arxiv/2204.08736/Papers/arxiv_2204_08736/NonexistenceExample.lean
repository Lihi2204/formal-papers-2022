module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08736.PlanningDefs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Section 4 Counterexample: Reachability Without Classical Planning Solutions

This module formalizes Section 4 of `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`): a 3-state,
unit-horizon (`T = 1`), compact-action (`U = [0, 1]`) continuous-time finite-state mean field game
satisfying `(C1)–(C4)` whose classical planning solution set `𝐂` is empty.

It also formalizes the two Section 4 source discrepancies documented in
`README.md#formalization-notes`:
1. The literal terminal distribution `(1 - exp(-1/3), exp(-1/3), 0)` is unreachable from
   `(1, 0, 0)` (`not_isReachable_exampleMTLiteral`), whereas `exampleMTRepaired` is reachable via
   the bang-bang strategy `exampleControlEta` (`isReachable_exampleMTRepaired`).
2. `classicalSolutionSet = ∅` holds both for `g₁ = -u²` (`classicalSolutionSet_exampleGame_empty`)
   and for the rescaled `g₁ = -u² / 2` matching the paper's Bellman equation
   (`classicalSolutionSet_exampleGameHalf_empty`).

## Main declarations

- `exampleU`, `exampleRho`, `exampleQ`, `exampleG`, `exampleGHalf`, `exampleGame`, `exampleGameHalf`
- `exampleM0`, `exampleMTLiteral`, `exampleMTRepaired`, `not_isReachable_exampleMTLiteral`,
  `not_isReachable_exampleGameHalf_literal`
- `exampleControlEta`, `exampleM`, `isReachable_exampleMTRepaired`, `isReachable_exampleGameHalf`
- `classicalSolutionSet_exampleGame_empty`, `classicalSolutionSet_exampleGameHalf_empty`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

/-! ### 1. Concrete Problem Parameters (`§4`) -/

/-- Compact action space `U = [0, 1]`. -/
@[nolint defsWithUnderscore]
abbrev exampleU : Type := Set.Icc (0 : ℝ) 1

/-- Auxiliary switching rate `ρ(t)` vanishing on `[2/3, 1]`. -/
@[nolint defsWithUnderscore]
def exampleRho (t : ℝ) : ℝ :=
  if t < 1 / 3 then 1 else if t < 2 / 3 then -3 * t + 2 else 0

theorem exampleRho_def (t : ℝ) :
    exampleRho t = if t < 1 / 3 then 1 else if t < 2 / 3 then -3 * t + 2 else 0 := by
  rw [exampleRho]

theorem exampleRho_nonneg (t : ℝ) : 0 ≤ exampleRho t := by
  rw [exampleRho_def]; split_ifs <;> linarith

theorem exampleRho_pos {t : ℝ} (ht : t < 2 / 3) : 0 < exampleRho t := by
  rw [exampleRho_def]; split_ifs <;> linarith

@[simp]
theorem exampleRho_eq_zero {t : ℝ} (ht : 2 / 3 ≤ t) : exampleRho t = 0 := by
  rw [exampleRho_def]; split_ifs <;> linarith

theorem exampleRho_eq_max_min (t : ℝ) :
    exampleRho t = max 0 (min 1 (-3 * t + 2)) := by
  rw [exampleRho_def]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem continuous_exampleRho : Continuous exampleRho := by
  rw [show exampleRho = fun t ↦ max 0 (min 1 (-3 * t + 2)) from funext exampleRho_eq_max_min]
  exact continuous_const.max (continuous_const.min (by fun_prop))

/-- Transition rate matrix `Q(t, m, u)` for the 3-state counterexample. -/
@[nolint defsWithUnderscore]
def exampleQ (t : ℝ) (_m : Convexity.StdSimplex ℝ (Fin 3)) (u : exampleU) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-u.1, u.1, 0; 0, -exampleRho t, exampleRho t; 0, 0, 0]

theorem exampleQ_def (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 3)) (u : exampleU) :
    exampleQ t m u = !![-u.1, u.1, 0; 0, -exampleRho t, exampleRho t; 0, 0, 0] := by
  rw [exampleQ]

private theorem isKolmogorov_exampleQ_transpose (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 3))
    (u : exampleU) : (exampleQ t m u)ᵀ.IsKolmogorov := by
  rw [Matrix.isKolmogorov_iff]
  refine ⟨Matrix.isMetzler_iff.2 fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [Matrix.transpose_apply, exampleQ_def, Matrix.of_apply] <;>
      first | exact absurd rfl hij | exact le_rfl | exact u.2.1 | exact exampleRho_nonneg t
  · fin_cases j <;> simp [Fin.sum_univ_three, exampleQ_def]

private theorem continuous_exampleQ :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 3) × exampleU ↦
      exampleQ p.1.1 p.2.1 p.2.2) := by
  have ht : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 3) × exampleU ↦
      exampleRho p.1.1) := continuous_exampleRho.comp (continuous_subtype_val.comp continuous_fst)
  have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 3) × exampleU ↦
      p.2.2.1) := continuous_subtype_val.comp continuous_snd.snd
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [exampleQ_def, Matrix.of_apply] <;>
    first | exact continuous_const | exact hu | exact hu.neg | exact ht | exact ht.neg

/-- Literal running payoff `g(t, m, u) = (-u^2, 0, 0)` from Section 4. -/
@[nolint defsWithUnderscore]
def exampleG (_t : ℝ) (_m : Convexity.StdSimplex ℝ (Fin 3)) (u : exampleU) : Fin 3 → ℝ :=
  ![-(u.1 ^ 2), 0, 0]

theorem exampleG_def (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 3)) (u : exampleU) :
    exampleG t m u = ![-(u.1 ^ 2), 0, 0] := by
  rw [exampleG]

/-- Rescaled running payoff `g(t, m, u) = (-u^2 / 2, 0, 0)` matching the Bellman equation in
Section 4. -/
@[nolint defsWithUnderscore]
def exampleGHalf (_t : ℝ) (_m : Convexity.StdSimplex ℝ (Fin 3)) (u : exampleU) : Fin 3 → ℝ :=
  ![-(u.1 ^ 2) / 2, 0, 0]

theorem exampleGHalf_def (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 3)) (u : exampleU) :
    exampleGHalf t m u = ![-(u.1 ^ 2) / 2, 0, 0] := by
  rw [exampleGHalf]

/-- Literal 3-state game `(Q, g)` from Section 4 of `arXiv:2204.08736v1`. -/
@[nolint defsWithUnderscore]
def exampleGame : FiniteStateMFG 1 exampleU 3 where
  Q := exampleQ
  g := exampleG
  kolmogorov t _ m u := isKolmogorov_exampleQ_transpose t m u
  continuous_Q := continuous_exampleQ
  continuous_g := by
    have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 3) × exampleU ↦
        p.2.2.1) := continuous_subtype_val.comp continuous_snd.snd
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [exampleG_def] <;>
      first | exact continuous_const | exact (hu.pow 2).neg
  lipschitz_Q := ⟨0, fun t _ u m₁ m₂ i j ↦ by simp [exampleQ_def]⟩

@[simp] theorem exampleGame_Q : exampleGame.Q = exampleQ := by rw [exampleGame]
@[simp] theorem exampleGame_g : exampleGame.g = exampleG := by rw [exampleGame]

/-- Rescaled 3-state game `(Q, gHalf)` matching the Section 4 Bellman equation. -/
@[nolint defsWithUnderscore]
def exampleGameHalf : FiniteStateMFG 1 exampleU 3 where
  Q := exampleQ
  g := exampleGHalf
  kolmogorov t _ m u := isKolmogorov_exampleQ_transpose t m u
  continuous_Q := continuous_exampleQ
  continuous_g := by
    have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 3) × exampleU ↦
        p.2.2.1) := continuous_subtype_val.comp continuous_snd.snd
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [exampleGHalf_def] <;>
      first | exact continuous_const | exact ((hu.pow 2).neg).div_const 2
  lipschitz_Q := ⟨0, fun t _ u m₁ m₂ i j ↦ by simp [exampleQ_def]⟩

@[simp] theorem exampleGameHalf_Q : exampleGameHalf.Q = exampleQ := by rw [exampleGameHalf]
@[simp] theorem exampleGameHalf_g : exampleGameHalf.g = exampleGHalf := by rw [exampleGameHalf]

private theorem exp_neg_one_third_lt_one : Real.exp (-1 / 3) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)

private theorem one_half_lt_exp_neg_one_third : (1 / 2 : ℝ) < Real.exp (-1 / 3) := by
  have hpow : (Real.exp (1 / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_three.trans (by norm_num)
  have hexp : Real.exp (1 / 3) < 2 :=
    (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 3 ≠ 0)).mp hpow
  simpa [one_div, ← Real.exp_neg, neg_div] using
    (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp

/-- Initial distribution `m₀ = (1, 0, 0)`. -/
@[nolint defsWithUnderscore]
def exampleM0 : Convexity.StdSimplex ℝ (Fin 3) :=
  simplexOfVec ![1, 0, 0] (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three])

@[simp]
theorem exampleM0_weights (i : Fin 3) : exampleM0.weights i = (![1, 0, 0] : Fin 3 → ℝ) i := by
  rw [exampleM0]; simp

/-- Literal terminal distribution `m_T = (1 - exp(-1/3), exp(-1/3), 0)` in
`arXiv:2204.08736v1` §4. -/
@[nolint defsWithUnderscore]
def exampleMTLiteral : Convexity.StdSimplex ℝ (Fin 3) :=
  simplexOfVec ![1 - Real.exp (-1 / 3), Real.exp (-1 / 3), 0]
    (fun i ↦ by
      fin_cases i
      · exact sub_nonneg.mpr exp_neg_one_third_lt_one.le
      · exact (Real.exp_pos _).le
      · exact le_rfl)
    (by simp [Fin.sum_univ_three])

@[simp]
theorem exampleMTLiteral_weights (i : Fin 3) :
    exampleMTLiteral.weights i =
      (![1 - Real.exp (-1 / 3), Real.exp (-1 / 3), 0] : Fin 3 → ℝ) i := by
  rw [exampleMTLiteral]; simp

/-- Repaired terminal distribution `m_T = (exp(-1/3), 1 - exp(-1/3), 0)`. -/
@[nolint defsWithUnderscore]
def exampleMTRepaired : Convexity.StdSimplex ℝ (Fin 3) :=
  simplexOfVec ![Real.exp (-1 / 3), 1 - Real.exp (-1 / 3), 0]
    (fun i ↦ by
      fin_cases i
      · exact (Real.exp_pos _).le
      · exact sub_nonneg.mpr exp_neg_one_third_lt_one.le
      · exact le_rfl)
    (by simp [Fin.sum_univ_three])

@[simp]
theorem exampleMTRepaired_weights (i : Fin 3) :
    exampleMTRepaired.weights i =
      (![Real.exp (-1 / 3), 1 - Real.exp (-1 / 3), 0] : Fin 3 → ℝ) i := by
  rw [exampleMTRepaired]; simp

/-! ### 2. Analysis of Kolmogorov Trajectories for `exampleQ` -/

section KolmogorovAnalysis

private def uEff (ν : ℝ → Fin 3 → ProbabilityMeasure exampleU) (t : ℝ) : ℝ :=
  ∫ u : exampleU, u.1 ∂(ν t 0 : Measure exampleU)

private theorem uEff_le_one (ν : ℝ → Fin 3 → ProbabilityMeasure exampleU) (t : ℝ) :
    uEff ν t ≤ 1 := by
  have hint : Integrable (fun u : exampleU ↦ u.1) (ν t 0 : Measure exampleU) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc uEff ν t
      ≤ ∫ _ : exampleU, (1 : ℝ) ∂(ν t 0 : Measure exampleU) :=
        integral_mono hint (integrable_const _) fun u ↦ u.2.2
    _ = 1 := by simp [measureReal_def]

private theorem vecMul_relaxedQ_of_eq {T : ℝ} {G : FiniteStateMFG T exampleU 3}
    (hQ : G.Q = exampleQ) (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 3))
    (ν : Fin 3 → ProbabilityMeasure exampleU) (i : Fin 3) :
    ((⇑m.weights) ᵥ* G.relaxedQ t m ν) i =
      ![-(m.weights 0 * ∫ u : exampleU, u.1 ∂(ν 0 : Measure exampleU)),
        m.weights 0 * ∫ u : exampleU, u.1 ∂(ν 0 : Measure exampleU) -
          exampleRho t * m.weights 1,
        exampleRho t * m.weights 1] i := by
  simp only [Matrix.vecMul, dotProduct, FiniteStateMFG.relaxedQ_apply, hQ, exampleQ_def,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hconst (j : Fin 3) (c : ℝ) : ∫ _ : exampleU, c ∂(ν j : Measure exampleU) = c := by
    simp [measureReal_def]
  fin_cases i
  · simp [integral_neg, hconst]
  · simp [hconst]; ring
  · simp [hconst]; ring

private theorem kolmogorov_coord_ac {T : ℝ} {G : FiniteStateMFG T exampleU 3}
    {m₀ : Convexity.StdSimplex ℝ (Fin 3)} {ν : ℝ → Fin 3 → ProbabilityMeasure exampleU}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin 3)} (hm : G.IsKolmogorovSolution m₀ ν m) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t ↦ (m t).weights i) 0 T := by
  rw [FiniteStateMFG.isKolmogorovSolution_iff] at hm
  exact (ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ ↦ ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hm.1

private theorem kolmogorov_coord_hasDerivAt {T : ℝ} {G : FiniteStateMFG T exampleU 3}
    {m₀ : Convexity.StdSimplex ℝ (Fin 3)} {ν : ℝ → Fin 3 → ProbabilityMeasure exampleU}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin 3)} (hm : G.IsKolmogorovSolution m₀ ν m) (i : Fin 3) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      HasDerivAt (fun s ↦ (m s).weights i)
        (((⇑(m t).weights) ᵥ* G.relaxedQ t (m t) (ν t)) i) t := by
  rw [FiniteStateMFG.isKolmogorovSolution_iff] at hm
  filter_upwards [hm.2.2] with t ht
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t ht

private theorem eq_const_at_of_ae_on_Ioo {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) {a b x₀ c₀ : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), w t = c₀) : w x₀ = c₀ := by
  by_contra hne
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hw x₀
    ⟨ha.trans hx₀.1, hx₀.2.trans hb⟩ |w x₀ - c₀| (abs_sub_pos.mpr hne)
  let l := max a (x₀ - δ); let r := min b (x₀ + δ)
  have hlr : l < r := by
    have hx₁ : a ≤ x₀ := hx₀.1
    have hx₂ : x₀ ≤ b := hx₀.2
    simp only [l, r, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Ioo l r ⊆ Set.Ioo a b := fun t ht ↦
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hzero : volume (Set.Ioo l r) = 0 := by
    have hf : ∀ᵐ t ∂(volume.restrict (Set.Ioo l r)), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono hsub le_rfl) hae] with t ht hwt
      have hdt : dist t x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (x₀ - δ), ht.1],
               by linarith [min_le_right b (x₀ + δ), ht.2]⟩
      have h := hdist t ⟨ha.trans (hsub ht).1.le, (hsub ht).2.le.trans hb⟩ hdt
      rw [hwt, Real.dist_eq, abs_sub_comm] at h
      exact lt_irrefl _ h
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hf
    simpa using hf
  exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr) :
    0 < volume (Set.Ioo l r)).ne' hzero

private theorem kolmogorov_m_properties {G : FiniteStateMFG 1 exampleU 3}
    (hQ : G.Q = exampleQ) {ν : ℝ → Fin 3 → ProbabilityMeasure exampleU}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin 3)}
    (hm : G.IsKolmogorovSolution exampleM0 ν m) (hmT2 : (m 1).weights 2 = 0) :
    (∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, Real.exp (2 / 3 - t) ≤ (m t).weights 0) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 / 3))), uEff ν t = 0) ∧
      ((m 1).weights 0 = Real.exp (-1 / 3) →
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (2 / 3 : ℝ) 1)), uEff ν t = 1) := by
  have hm_eq0 : m 0 = exampleM0 := by
    have hm' := hm; rw [FiniteStateMFG.isKolmogorovSolution_iff] at hm'; exact hm'.2.1
  have hm0_ac := kolmogorov_coord_ac hm 0
  have hm1_ac := kolmogorov_coord_ac hm 1
  have hm2_ac := kolmogorov_coord_ac hm 2
  have hm2_deriv : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ (m s).weights 2) (exampleRho t * (m t).weights 1) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    filter_upwards [kolmogorov_coord_hasDerivAt hm 2] with t ht
    simpa [vecMul_relaxedQ_of_eq hQ] using ht
  have hint_zero : ∫ t in (0 : ℝ)..1, exampleRho t * (m t).weights 1 = 0 := by
    have hsub := hm2_ac.integral_eq_sub_of_ae_hasDerivAt hm2_deriv
    have hm0_2 : (m 0).weights 2 = 0 := by rw [hm_eq0]; simp
    rwa [hmT2, hm0_2, sub_zero] at hsub
  have hm1_cont : ContinuousOn (fun t ↦ (m t).weights 1) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using hm1_ac.continuousOn
  have hprod_cont : ContinuousOn (fun t ↦ exampleRho t * (m t).weights 1) (Set.Icc 0 1) :=
    continuous_exampleRho.continuousOn.mul hm1_cont
  have hprod_nonneg : ∀ t, 0 ≤ exampleRho t * (m t).weights 1 := fun t ↦
    mul_nonneg (exampleRho_nonneg t) ((m t).nonneg 1)
  have hprod_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, exampleRho t * (m t).weights 1 = 0 := by
    intro t ht; by_contra hne
    have := intervalIntegral.integral_pos zero_lt_one hprod_cont
      (fun x _ ↦ hprod_nonneg x) ⟨t, ht, lt_of_le_of_ne (hprod_nonneg t) (Ne.symm hne)⟩
    linarith
  have hm1_zero_Ico : ∀ t ∈ Set.Ico (0 : ℝ) (2 / 3), (m t).weights 1 = 0 := fun t ht ↦
    (mul_eq_zero.mp (hprod_zero t ⟨ht.1, ht.2.le.trans (by norm_num)⟩)).resolve_left
      (exampleRho_pos ht.2).ne'
  have hm1_zero_two_thirds : (m (2 / 3)).weights 1 = 0 := by
    refine eq_const_at_of_ae_on_Ioo hm1_cont le_rfl (by norm_num) (by norm_num)
      ⟨by norm_num, le_rfl⟩ ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ hm1_zero_Ico t ⟨ht.1.le, ht.2⟩
  have hm1_zero_Icc : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), (m t).weights 1 = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hm1_zero_two_thirds
    · exact hm1_zero_Ico t ⟨ht.1, hlt⟩
  have hm2_zero_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (m t).weights 2 = 0 := by
    intro t ht
    have hsub_uIcc : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have hm2_deriv_t : ∀ᵐ s, s ∈ Set.uIoc (0 : ℝ) t → HasDerivAt (fun r ↦ (m r).weights 2) 0 s := by
      rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ht.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
          (kolmogorov_coord_hasDerivAt hm 2)] with s hs hder
      rw [vecMul_relaxedQ_of_eq hQ] at hder
      simpa [hprod_zero s ⟨hs.1.le, hs.2.trans ht.2⟩] using hder
    have hftc := (hm2_ac.mono hsub_uIcc).integral_eq_sub_of_ae_hasDerivAt hm2_deriv_t
    have hm0_2 : (m 0).weights 2 = 0 := by rw [hm_eq0]; simp
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hm0_one_Icc : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), (m t).weights 0 = 1 := by
    intro t ht
    have hsum : (m t).weights 0 + (m t).weights 1 + (m t).weights 2 = 1 := by
      have h := Convexity.StdSimplex.total_of_fintype (m t)
      rwa [Fin.sum_univ_three] at h
    rw [hm1_zero_Icc t ht, hm2_zero_Icc t ⟨ht.1, ht.2.trans (by norm_num)⟩] at hsum
    linarith
  have hm0_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      HasDerivAt (fun s ↦ (m s).weights 0) (-((m t).weights 0 * uEff ν t)) t := by
    filter_upwards [kolmogorov_coord_hasDerivAt hm 0] with t ht
    simpa [vecMul_relaxedQ_of_eq hQ, uEff] using ht
  have huEff_zero : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 / 3))), uEff ν t = 0 := by
    have hsub : Set.Ioo (0 : ℝ) (2 / 3) ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
      ⟨ht.1, ht.2.le.trans (by norm_num)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub le_rfl) hm0_deriv] with t ht hder
    have hconst_nhds : (fun s ↦ (m s).weights 0) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hm0_one_Icc s ⟨hs.1.le, hs.2.le⟩
    have heq := hder.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst_nhds)
    rw [hm0_one_Icc t ⟨ht.1.le, ht.2.le⟩, one_mul, neg_eq_zero] at heq
    exact heq
  let F : ℝ → ℝ := fun t ↦ (m t).weights 0 * Real.exp t
  have hsub23 : Set.uIcc (2 / 3 : ℝ) 1 ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left (by norm_num)
  have hF_ac : AbsolutelyContinuousOnInterval F (2 / 3) 1 :=
    (hm0_ac.mono hsub23).mul Real.contDiff_exp.contDiffOn.absolutelyContinuousOnInterval
  have hF_deriv_uIoc : ∀ᵐ t, t ∈ Set.uIoc (2 / 3 : ℝ) 1 →
      HasDerivAt F ((m t).weights 0 * (1 - uEff ν t) * Real.exp t) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by norm_num)]
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (by norm_num)) le_rfl)
      hm0_deriv] with t ht
    convert ht.mul (Real.hasDerivAt_exp t) using 1; ring
  have hF_23 : F (2 / 3) = Real.exp (2 / 3) := by
    simp [F, hm0_one_Icc (2 / 3) ⟨by norm_num, le_rfl⟩]
  have hV_nonneg : ∀ t, 0 ≤ (m t).weights 0 * (1 - uEff ν t) * Real.exp t := fun t ↦
    mul_nonneg (mul_nonneg ((m t).nonneg 0) (sub_nonneg.mpr (uEff_le_one ν t)))
      (Real.exp_pos _).le
  have hm0_lower : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, Real.exp (2 / 3 - t) ≤ (m t).weights 0 := by
    intro t ht
    have hsub_uIcc : Set.uIcc (2 / 3 : ℝ) t ⊆ Set.uIcc (2 / 3 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right ht.2
    have hF_deriv_sub : ∀ᵐ s, s ∈ Set.uIoc (2 / 3 : ℝ) t →
        HasDerivAt F ((m s).weights 0 * (1 - uEff ν s) * Real.exp s) s := by
      filter_upwards [hF_deriv_uIoc] with s hs hmem
      exact hs ((Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub_uIcc) hmem)
    have hftc := (hF_ac.mono hsub_uIcc).integral_eq_sub_of_ae_hasDerivAt hF_deriv_sub
    have hint_nn : 0 ≤ ∫ s in (2 / 3 : ℝ)..t, (m s).weights 0 * (1 - uEff ν s) * Real.exp s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hV_nonneg s
    have hle : Real.exp (2 / 3) ≤ (m t).weights 0 * Real.exp t := by
      have : F (2 / 3) ≤ F t := by linarith
      simpa [F, hF_23] using this
    calc Real.exp (2 / 3 - t) = Real.exp (2 / 3) * (Real.exp t)⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      _ ≤ ((m t).weights 0 * Real.exp t) * (Real.exp t)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (m t).weights 0 := by field_simp
  refine ⟨hm0_lower, huEff_zero, fun hmT0 ↦ ?_⟩
  have hint_zero_F :
      ∫ t in (2 / 3 : ℝ)..1, (m t).weights 0 * (1 - uEff ν t) * Real.exp t = 0 := by
    rw [hF_ac.integral_eq_sub_of_ae_hasDerivAt hF_deriv_uIoc, hF_23]
    simp only [F, hmT0, ← Real.exp_add]; norm_num
  have hae_zero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hV_nonneg)
    (hF_ac.intervalIntegrable_of_ae_hasDerivAt hF_deriv_uIoc)).mp hint_zero_F
  have hsub_Ioo : Set.Ioo (2 / 3 : ℝ) 1 ⊆ Set.Ioc (2 / 3 : ℝ) 1 ∪ Set.Ioc 1 (2 / 3 : ℝ) :=
    Set.Ioo_subset_Ioc_self.trans Set.subset_union_left
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono hsub_Ioo le_rfl) hae_zero] with t ht hzero
  have hm0_pos : 0 < (m t).weights 0 := (Real.exp_pos _).trans_le (hm0_lower t ⟨ht.1.le, ht.2.le⟩)
  have h1 := ((mul_eq_zero.mp hzero).resolve_right (Real.exp_pos t).ne')
  linarith [(mul_eq_zero.mp h1).resolve_left hm0_pos.ne']

end KolmogorovAnalysis

/-! ### 3. Unreachability of the Literal Terminal Distribution `exampleMTLiteral` -/

private theorem not_isReachable_literal_of_Q {G : FiniteStateMFG 1 exampleU 3}
    (hQ : G.Q = exampleQ) : ¬ G.IsReachable zero_lt_one exampleM0 exampleMTLiteral := by
  rw [FiniteStateMFG.isReachable_iff]
  rintro ⟨η, m, hm, hmT⟩
  have hmT2 : (m 1).weights 2 = 0 := by simp [hmT]
  have hlower : Real.exp (-1 / 3) ≤ (m 1).weights 0 := by
    simpa [show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num] using
      (kolmogorov_m_properties hQ hm hmT2).1 1 ⟨by norm_num, le_rfl⟩
  have hmT0 : (m 1).weights 0 = 1 - Real.exp (-1 / 3) := by simp [hmT]
  rw [hmT0] at hlower
  linarith [one_half_lt_exp_neg_one_third]

/-- The literal terminal distribution `exampleMTLiteral` from Section 4 is unreachable from
`exampleM0` under `exampleGame`. -/
theorem not_isReachable_exampleMTLiteral :
    ¬ exampleGame.IsReachable zero_lt_one exampleM0 exampleMTLiteral :=
  not_isReachable_literal_of_Q exampleGame_Q

/-- The literal terminal distribution `exampleMTLiteral` is also unreachable under
`exampleGameHalf`. -/
theorem not_isReachable_exampleGameHalf_literal :
    ¬ exampleGameHalf.IsReachable zero_lt_one exampleM0 exampleMTLiteral :=
  not_isReachable_literal_of_Q exampleGameHalf_Q

/-! ### 4. Reachability of `exampleMTRepaired` (`(C4)`) -/

private def uTilde (t : ℝ) : exampleU :=
  ⟨if t < 2 / 3 then 0 else 1, by split_ifs <;> exact ⟨by norm_num, by norm_num⟩⟩

private def uTildeOnIcc : Set.Icc (0 : ℝ) 1 → exampleU := fun t ↦ uTilde t.1

private theorem measurable_uTildeOnIcc : Measurable uTildeOnIcc :=
  (Measurable.subtype_mk
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)).comp
    measurable_subtype_coe

/-- Bang-bang feedback strategy `ũ(t) = 0` on `[0, 2/3)`, `ũ(t) = 1` on `[2/3, 1]` represented
as a `YoungStrategy`. -/
@[nolint defsWithUnderscore]
def exampleControlEta : YoungStrategy 1 zero_lt_one exampleU 3 where
  measure _ := (timeProb 1 zero_lt_one).map (fun t ↦ (t, uTildeOnIcc t))
  fst_eq _ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, toMeasure_timeProb]
    have hg : Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ (t, uTildeOnIcc t)) :=
      measurable_id.prodMk measurable_uTildeOnIcc
    have hcomp : Prod.fst ∘ (fun t : Set.Icc (0 : ℝ) 1 ↦ (t, uTildeOnIcc t)) = id := rfl
    rw [Measure.map_map measurable_fst hg, hcomp, Measure.map_id]

private theorem ae_timeMeasure_to_ae_Ioc {P : ℝ → Prop}
    (h : ∀ᵐ t : Set.Icc (0 : ℝ) 1 ∂(timeMeasure 1), P t.1) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), P t := by
  rw [ae_iff] at h ⊢
  have hem : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h1 : timeMeasure 1 {t : Set.Icc (0 : ℝ) 1 | ¬P t.1} = 0 := h
  rw [timeMeasure_def, hem.comap_apply, TauCeti.Probability.uniformMeasure_apply] at h1
  norm_num at h1
  have himg : (Subtype.val '' {t : Set.Icc (0 : ℝ) 1 | ¬P t.1}) ∩ Set.Ioc (0 : ℝ) 1 =
      {x : ℝ | ¬P x} ∩ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨⟨y, _, hy, h⟩, hx⟩ ↦ ⟨h ▸ hy, hx⟩,
      fun ⟨hxP, hx⟩ ↦ ⟨⟨x, Set.Ioc_subset_Icc_self hx, hxP, rfl⟩, hx⟩⟩
  rwa [himg, ← Measure.restrict_apply' measurableSet_Ioc] at h1

private theorem exampleControlEta_kernel_ae (i : Fin 3) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (exampleControlEta.kernel t i : Measure exampleU) = Measure.dirac (uTilde t) := by
  have : IsProbabilityMeasure (timeMeasure 1) := isProbabilityMeasure_timeMeasure zero_lt_one
  let ρ : Measure (Set.Icc (0 : ℝ) 1 × exampleU) :=
    (exampleControlEta.measure i : Measure (Set.Icc (0 : ℝ) 1 × exampleU))
  have hρ_fst : ρ.fst = timeMeasure 1 := by
    have hfst := congrArg ProbabilityMeasure.toMeasure (exampleControlEta.fst_eq i)
    simp only [ProbabilityMeasure.toMeasure_map, toMeasure_timeProb] at hfst
    exact hfst
  have hρ_eq : ρ = ρ.fst ⊗ₘ Kernel.deterministic uTildeOnIcc measurable_uTildeOnIcc := by
    rw [hρ_fst, Measure.compProd_deterministic measurable_uTildeOnIcc]
    dsimp only [ρ, exampleControlEta]; simp
  have hcond := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (Kernel.deterministic uTildeOnIcc measurable_uTildeOnIcc) hρ_eq
  rw [hρ_fst] at hcond
  refine ae_timeMeasure_to_ae_Ioc ?_
  filter_upwards [hcond] with t ht
  rw [YoungStrategy.kernel_apply_of_mem _ t.2 i, ← ht,
    Kernel.deterministic_apply measurable_uTildeOnIcc t]
  rfl

private def exampleMCoord0 (t : ℝ) : ℝ := min 1 (Real.exp (2 / 3 - t))

/-- Explicit Kolmogorov trajectory `m(t)` steered from `exampleM0` to `exampleMTRepaired` by
`exampleControlEta`. -/
@[nolint defsWithUnderscore]
def exampleM (t : ℝ) : Convexity.StdSimplex ℝ (Fin 3) :=
  simplexOfVec ![exampleMCoord0 t, 1 - exampleMCoord0 t, 0]
    (fun i ↦ by
      fin_cases i
      · exact le_min zero_le_one (Real.exp_pos _).le
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact le_rfl)
    (by simp [Fin.sum_univ_three])

@[simp]
theorem exampleM_weights (t : ℝ) (i : Fin 3) :
    (exampleM t).weights i =
      (![min 1 (Real.exp (2 / 3 - t)), 1 - min 1 (Real.exp (2 / 3 - t)), 0] : Fin 3 → ℝ) i := by
  rw [exampleM]; simp [exampleMCoord0]

theorem exampleM_zero : exampleM 0 = exampleM0 := by
  ext i
  have h0 : min 1 (Real.exp (2 / 3 : ℝ)) = 1 := by
    rw [min_eq_left]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  fin_cases i <;> simp [h0]

theorem exampleM_one : exampleM 1 = exampleMTRepaired := by
  ext i
  have h1 : min 1 (Real.exp ((2 / 3 : ℝ) - 1)) = Real.exp (-1 / 3) := by
    rw [show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num, min_eq_right exp_neg_one_third_lt_one.le]
  fin_cases i <;> simp [h1]

private theorem isKolmogorovSolution_exampleM_of_Q {G : FiniteStateMFG 1 exampleU 3}
    (hQ : G.Q = exampleQ) :
    G.IsKolmogorovSolution exampleM0 exampleControlEta.kernel exampleM := by
  rw [FiniteStateMFG.isKolmogorovSolution_iff]
  have hac_exp : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (2 / 3 - t)) 0 1 :=
    (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (2 / 3 - t))).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hmin_lip : LipschitzWith 1 (fun x : ℝ ↦ min (1 : ℝ) x) :=
    ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id).weaken (by norm_num)
  have hac0 : AbsolutelyContinuousOnInterval exampleMCoord0 0 1 :=
    hmin_lip.comp_absolutelyContinuousOnInterval hac_exp
  have hac1 : AbsolutelyContinuousOnInterval (fun t ↦ 1 - exampleMCoord0 t) 0 1 :=
    ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).sub hac0
  have hac_vec :
      AbsolutelyContinuousOnInterval (fun t ↦ (⇑(exampleM t).weights : Fin 3 → ℝ)) 0 1 := by
    have h0' := (ContinuousLinearMap.toSpanSingleton ℝ
      (![1, 0, 0] : Fin 3 → ℝ)).lipschitzWith.comp_absolutelyContinuousOnInterval hac0
    have h1' := (ContinuousLinearMap.toSpanSingleton ℝ
      (![0, 1, 0] : Fin 3 → ℝ)).lipschitzWith.comp_absolutelyContinuousOnInterval hac1
    refine (h0'.add h1').congr fun t _ ↦ ?_
    ext i; fin_cases i <;> simp [exampleMCoord0]
  refine ⟨hac_vec, exampleM_zero, ?_⟩
  have hne23 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ≠ 2 / 3 := by
    rw [ae_iff, show {t : ℝ | ¬t ≠ 2 / 3} = {2 / 3} from by ext t; simp]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq Real.volume_singleton)
  filter_upwards [hne23, exampleControlEta_kernel_ae 0] with t hne hk0
  let d0 : ℝ := if t < 2 / 3 then 0 else -Real.exp (2 / 3 - t)
  have hder0 : HasDerivAt exampleMCoord0 d0 t := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : exampleMCoord0 =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 2 / 3)
        rw [exampleMCoord0, min_eq_left
          (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))]
      simpa [d0, hlt] using (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
    · have heq : exampleMCoord0 =ᶠ[𝓝 t] fun s ↦ Real.exp (2 / 3 - s) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 2 / 3 < s)
        rw [exampleMCoord0, min_eq_right
          (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))]
      have hde : HasDerivAt (fun s ↦ Real.exp (2 / 3 - s)) (-Real.exp (2 / 3 - t)) t := by
        simpa using ((hasDerivAt_const t (2 / 3 : ℝ)).sub (hasDerivAt_id t)).exp
      simpa [d0, not_lt.mpr hgt.le] using hde.congr_of_eventuallyEq heq
  have hder_vec : HasDerivAt (fun s ↦ (⇑(exampleM s).weights : Fin 3 → ℝ)) ![d0, -d0, 0] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [exampleM_weights] using hder0.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [exampleMCoord0])
    · simpa [exampleM_weights] using ((hasDerivAt_const t (1 : ℝ)).sub hder0).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [exampleMCoord0])
    · simpa [exampleM_weights] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
  have hvec_eq :
      ((⇑(exampleM t).weights) ᵥ* G.relaxedQ t (exampleM t) (exampleControlEta.kernel t)) =
        ![d0, -d0, 0] := by
    ext i
    rw [vecMul_relaxedQ_of_eq hQ, hk0,
      integral_dirac' _ _ (continuous_subtype_val.stronglyMeasurable)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval : min 1 (Real.exp (2 / 3 - t)) = 1 :=
        min_eq_left (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
      fin_cases i <;> simp [d0, uTilde, hlt, hval]
    · have hval : min 1 (Real.exp (2 / 3 - t)) = Real.exp (2 / 3 - t) :=
        min_eq_right (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
      fin_cases i <;> simp [d0, uTilde, not_lt.mpr hgt.le, hval, exampleRho_eq_zero hgt.le]
  exact hvec_eq ▸ hder_vec

/-- Condition `(C4)` holds for `exampleGame` with repaired terminal distribution
`exampleMTRepaired`. -/
theorem isReachable_exampleMTRepaired :
    exampleGame.IsReachable zero_lt_one exampleM0 exampleMTRepaired := by
  rw [FiniteStateMFG.isReachable_iff]
  exact ⟨exampleControlEta, exampleM, isKolmogorovSolution_exampleM_of_Q exampleGame_Q,
    exampleM_one⟩

/-- Condition `(C4)` holds for `exampleGameHalf` with repaired terminal distribution
`exampleMTRepaired`. -/
theorem isReachable_exampleGameHalf :
    exampleGameHalf.IsReachable zero_lt_one exampleM0 exampleMTRepaired := by
  rw [FiniteStateMFG.isReachable_iff]
  exact ⟨exampleControlEta, exampleM, isKolmogorovSolution_exampleM_of_Q exampleGameHalf_Q,
    exampleM_one⟩

/-! ### 5. Unique Optimal Quadratic Maximizer and Nonexistence of Classical Solutions -/

section Nonexistence

private def quadPayoff (c δ x : ℝ) : ℝ := x * δ - c * x ^ 2

private def uStar (c δ : ℝ) : ℝ := min 1 (max 0 (δ / (2 * c)))

private theorem continuous_uStar (c : ℝ) : Continuous (uStar c) :=
  continuous_const.min (continuous_const.max (continuous_id.div_const (2 * c)))

private theorem uStar_mem_Icc (c δ : ℝ) : uStar c δ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem quadPayoff_gap_nonneg {c : ℝ} (hc : 0 < c) (δ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    c * (x - uStar c δ) ^ 2 ≤ quadPayoff c δ (uStar c δ) - quadPayoff c δ x := by
  have hc2 : 0 < 2 * c := by linarith
  by_cases h1 : δ ≤ 0
  · have hu : uStar c δ = 0 := by
      rw [uStar, max_eq_left (div_nonpos_of_nonpos_of_nonneg h1 hc2.le), min_eq_right zero_le_one]
    rw [hu, quadPayoff, quadPayoff]
    linarith [mul_nonpos_of_nonneg_of_nonpos hx.1 h1]
  · push Not at h1
    by_cases h2 : δ ≤ 2 * c
    · have hu : uStar c δ = δ / (2 * c) := by
        rw [uStar, max_eq_right (div_nonneg h1.le hc2.le), min_eq_right ((div_le_one hc2).mpr h2)]
      rw [hu, quadPayoff, quadPayoff]
      have hid : (δ / (2 * c)) * δ - c * (δ / (2 * c)) ^ 2 - (x * δ - c * x ^ 2) =
          c * (x - δ / (2 * c)) ^ 2 := by field_simp; ring
      linarith
    · push Not at h2
      have hge : 1 ≤ δ / (2 * c) := (one_le_div hc2).mpr h2.le
      have hu : uStar c δ = 1 := by
        rw [uStar, max_eq_right (zero_le_one.trans hge), min_eq_left hge]
      rw [hu, quadPayoff, quadPayoff]
      have hid : 1 * δ - c * 1 ^ 2 - (x * δ - c * x ^ 2) =
          (1 - x) * (δ - 2 * c) + c * (x - 1) ^ 2 := by ring
      linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h2.le)]

private theorem quadPayoff_le_uStar {c : ℝ} (hc : 0 < c) (δ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : quadPayoff c δ x ≤ quadPayoff c δ (uStar c δ) := by
  linarith [quadPayoff_gap_nonneg hc δ hx, mul_nonneg hc.le (sq_nonneg (x - uStar c δ))]

private theorem eq_uStar_of_quadPayoff_eq {c : ℝ} (hc : 0 < c) (δ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (heq : quadPayoff c δ x = quadPayoff c δ (uStar c δ)) : x = uStar c δ := by
  have hzero : c * (x - uStar c δ) ^ 2 = 0 := by
    linarith [quadPayoff_gap_nonneg hc δ hx, mul_nonneg hc.le (sq_nonneg (x - uStar c δ))]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hc.ne'))

private theorem classicalSolutionSet_empty_of_Q_g {G : FiniteStateMFG 1 exampleU 3}
    (hQ : G.Q = exampleQ) {c : ℝ} (hc : 0 < c)
    (hg0 : ∀ t m (u : exampleU), G.g t m u 0 = -c * (u.1 ^ 2)) :
    G.classicalSolutionSet zero_lt_one exampleM0 exampleMTRepaired = ∅ := by
  ext η
  simp only [FiniteStateMFG.mem_classicalSolutionSet_iff,
    FiniteStateMFG.isClassicalSolution_iff_exists_with,
    FiniteStateMFG.isClassicalSolutionWith_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨m, φ, hm, hmT, hφ, hopt⟩
  rw [FiniteStateMFG.isBellmanSolution_iff] at hφ
  have hmT2 : (m 1).weights 2 = 0 := by simp [hmT]
  have hmT0 : (m 1).weights 0 = Real.exp (-1 / 3) := by simp [hmT]
  have hprops := kolmogorov_m_properties hQ hm hmT2
  have huEff_0 := hprops.2.1
  have huEff_1 := hprops.2.2 hmT0
  have huEff_uStar : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      uEff η.kernel t = uStar c (φ t 1 - φ t 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hopt] with t ht hopt_t
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hae := ((G.isOptimalControl_iff_ae ht_Icc (m t) (φ t) (η.kernel t)).mp hopt_t) 0
    have hpay (u : exampleU) :
        (∑ j : Fin 3, G.Q t (m t) u 0 j * φ t j) + G.g t (m t) u 0 =
          quadPayoff c (φ t 1 - φ t 0) u.1 := by
      simp only [hQ, exampleQ_def, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hg0, quadPayoff]; ring
    have hham : G.hamiltonian t (m t) (φ t) 0 =
        quadPayoff c (φ t 1 - φ t 0) (uStar c (φ t 1 - φ t 0)) := by
      refine le_antisymm ?_ ?_
      · rw [FiniteStateMFG.hamiltonian_apply]
        exact ciSup_le fun u ↦ by rw [hpay u]; exact quadPayoff_le_uStar hc (φ t 1 - φ t 0) u.2
      · let u₀ : exampleU := ⟨uStar c (φ t 1 - φ t 0), uStar_mem_Icc c _⟩
        have hle := G.purePayoff_le_hamiltonian ht_Icc (m t) (φ t) 0 u₀
        rwa [hpay u₀] at hle
    have hae_u : ∀ᵐ u ∂(η.kernel t 0 : Measure exampleU), u.1 = uStar c (φ t 1 - φ t 0) := by
      filter_upwards [hae] with u hu
      rw [hpay u, hham] at hu
      exact eq_uStar_of_quadPayoff_eq hc (φ t 1 - φ t 0) u.2 hu
    rw [uEff, integral_congr_ae hae_u, integral_const]; simp [measureReal_def]
  let w : ℝ → ℝ := fun t ↦ uStar c (φ t 1 - φ t 0)
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using hφ.1.continuousOn
    exact (continuous_uStar c).comp_continuousOn
      (((continuous_apply 1).comp_continuousOn hφ_cont).sub
        ((continuous_apply 0).comp_continuousOn hφ_cont))
  have hw_0 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 / 3))), w t = 0 := by
    have hsub : Set.Ioo (0 : ℝ) (2 / 3) ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
      ⟨ht.1, ht.2.le.trans (by norm_num)⟩
    filter_upwards [huEff_0, ae_mono (Measure.restrict_mono hsub le_rfl) huEff_uStar] with
      t ht0 htw
    exact htw.symm.trans ht0
  have hw_1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (2 / 3 : ℝ) 1)), w t = 1 := by
    have hsub : Set.Ioo (2 / 3 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
      ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans ht.1, ht.2.le⟩
    filter_upwards [huEff_1, ae_mono (Measure.restrict_mono hsub le_rfl) huEff_uStar] with
      t ht1 htw
    exact htw.symm.trans ht1
  have h0_at : w (2 / 3) = 0 :=
    eq_const_at_of_ae_on_Ioo hw_cont le_rfl (by norm_num) (by norm_num) ⟨by norm_num, le_rfl⟩ hw_0
  have h1_at : w (2 / 3) = 1 :=
    eq_const_at_of_ae_on_Ioo hw_cont (by norm_num) le_rfl (by norm_num) ⟨le_rfl, by norm_num⟩ hw_1
  linarith

/-- Nonexistence of classical planning solutions for `exampleGame` (Section 4):
`𝐂 = ∅` despite `(C1)–(C4)` holding. -/
theorem classicalSolutionSet_exampleGame_empty :
    exampleGame.classicalSolutionSet zero_lt_one exampleM0 exampleMTRepaired = ∅ :=
  classicalSolutionSet_empty_of_Q_g exampleGame_Q one_pos fun t m u ↦ by simp [exampleG_def]

/-- Nonexistence of classical planning solutions for `exampleGameHalf` (`g₁ = -u² / 2` matching the
Section 4 Bellman equation): `𝐂 = ∅` despite `(C1)–(C4)` holding. -/
theorem classicalSolutionSet_exampleGameHalf_empty :
    exampleGameHalf.classicalSolutionSet zero_lt_one exampleM0 exampleMTRepaired = ∅ :=
  classicalSolutionSet_empty_of_Q_g exampleGameHalf_Q (c := (1 / 2 : ℝ)) (by norm_num) fun t m u ↦
    by simp [exampleGHalf_def, neg_div]; ring

end Nonexistence

end

end Papers.arxiv_2204_08736
