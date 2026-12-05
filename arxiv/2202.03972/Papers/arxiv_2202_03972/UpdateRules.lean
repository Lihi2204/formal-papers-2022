module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Bara, Paolo Turrini, Giulia
   Andrighetto, "Enabling Imitation-Based Cooperation in Dynamic Social Networks",
   arXiv:2202.03972 (v1), https://arxiv.org/abs/2202.03972. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2202_03972.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# CANDY Partner-Update and Strategy-Update Rules

Formalization of Sections 3 ("Partner-Update Rules") and 4 ("Strategy-Update Rules") of
*Enabling Imitation-Based Cooperation in Dynamic Social Networks* (`arXiv:2202.03972v1`).

## Main declarations

* `extremePopFormRate`, `extremePopBreakRate`, `extremePopField`: Graph-theoretic Model 1
  (Extreme Popularity) transition rates and vector field, with `extremePopField_eq_rateField`.
* `activeLinkingFormRate`, `activeLinkingBreakRate`, `activeLinkingField`: Graph-theoretic
  Model 2 (Active Linking) transition rates and vector field, with
  `activeLinkingField_eq_rateField`.
* `imitatePayoffSwitch`, `condCoopThresholdSwitch`, `condCoopNeighborFrac`,
  `condCoopProbField`: Behavioural Models 1 and 2, with `condCoopProbField_eq_rateField`
  and exact first/second derivatives of `σ_i` with respect to an edge weight.
* `fermiProb`, `pairwiseCompFormRate`, `pairwiseCompBreakRate`, `pairwiseCompField`:
  Behavioural Model 3 (Pairwise Comparison), with `pairwiseCompField_eq_rateField` and the
  exact payoff-difference formula `payoffVec_sub_payoffVec_eq`.
* `errata_condCoop_taylor_second_term_counterexample`, `errata_pairwise_payoff_diff_counterexample`:
  Counterexamples documenting the Section 4 second-order Taylor term and payoff-difference
  discrepancies.

## Source correspondence

* `extremePopFormRate`, `extremePopBreakRate`, `extremePopField_eq_rateField`:
  `main.tex` (`eq:f_g-01`, `eq:f_g-10`,
  `eq:f_g-extreme-popularity`).
* `activeLinkingFormRate`, `activeLinkingBreakRate`, `activeLinkingField_eq_rateField`:
  `main.tex` (`eq:f_g-active-linking`).
* `condCoopProbField`, `condCoopProbField_eq_rateField`:
  `main.tex` (`eq:f_s-ImF`).
* `fermiProb`, `pairwiseCompField_eq_rateField`, `payoffVec_sub_payoffVec_eq`:
  `main.tex` (`eq:pairwise_comparison`, `eq:f_s-I3`).

## Formalization Notes

1. In Section 4 (Conditional Cooperation Taylor expansion, `main.tex:290`), the second-order
   term in `∂²σ_i / ∂a_{ij}²` has `- \tilde{a}_{ij}` in place of `- \tilde{s}_j`.
2. In Section 4 (Pairwise Comparison Rule, `main.tex:306, 310`), substituting
   `π_i = -(L' s)_i` into `π_j - π_i` omits the strategy factors `s_j, s_i` on the cost term
   `c (k_j s_j - k_i s_i)`, yielding `∑_k (b s_k - c)(a_{jk} - a_{ik})` instead of
   `b ∑_k s_k (a_{jk} - a_{ik}) - c (k_j s_j - k_i s_i)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_03972

open Finset

/-! ## Section 3: Partner-Update Rules -/

section ExtremePopularity

/-- Edge formation rate $g_{ij}(0,1) = \frac{1}{2\tau_g}[s_i(1 + s_j) + (1 - s_i)s_j]$
in Graph-theoretic Model 1 (Extreme Popularity). -/
def extremePopFormRate (τg si sj : ℝ) : ℝ :=
  (1 / τg) * ((si * (1 + sj) + (1 - si) * sj) / 2)

theorem extremePopFormRate_def (τg si sj : ℝ) :
    extremePopFormRate τg si sj = (1 / τg) * ((si * (1 + sj) + (1 - si) * sj) / 2) :=
  rfl

/-- Simplified edge formation rate $g_{ij}(0,1) = \frac{s_i + s_j}{2\tau_g}$. -/
@[simp]
theorem extremePopFormRate_eq (τg si sj : ℝ) :
    extremePopFormRate τg si sj = (si + sj) / (2 * τg) := by
  rw [extremePopFormRate_def]
  ring

/-- Edge breaking rate
$g_{ij}(1,0) = \frac{1}{2\tau_g}[s_i(1 - s_j) + (1 - s_i)(2(1 - s_j) + s_j)]$
in Graph-theoretic Model 1 (Extreme Popularity). -/
def extremePopBreakRate (τg si sj : ℝ) : ℝ :=
  (1 / τg) * ((si * (1 - sj) + (1 - si) * (2 * (1 - sj) + sj)) / 2)

theorem extremePopBreakRate_def (τg si sj : ℝ) :
    extremePopBreakRate τg si sj =
      (1 / τg) * ((si * (1 - sj) + (1 - si) * (2 * (1 - sj) + sj)) / 2) :=
  rfl

/-- Simplified edge breaking rate $g_{ij}(1,0) = \frac{1}{\tau_g}(1 - \frac{s_i + s_j}{2})$. -/
@[simp]
theorem extremePopBreakRate_eq (τg si sj : ℝ) :
    extremePopBreakRate τg si sj = (1 - (si + sj) / 2) / τg := by
  rw [extremePopBreakRate_def]
  ring

/-- Extreme Popularity transition rates are nonnegative when $\tau_g > 0$ and
$s_i, s_j \in [0, 1]$. -/
theorem extremePopRates_nonneg {τg si sj : ℝ} (hτ : 0 < τg)
    (hsi : si ∈ Set.Icc (0 : ℝ) 1) (hsj : sj ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ extremePopFormRate τg si sj ∧ 0 ≤ extremePopBreakRate τg si sj := by
  rw [extremePopFormRate_eq, extremePopBreakRate_eq]
  refine ⟨div_nonneg (by linarith [hsi.1, hsj.1]) (by linarith),
    div_nonneg (by linarith [hsi.2, hsj.2]) hτ.le⟩

/-- Extreme Popularity vector field $f^g_{ij} = \frac{1}{\tau_g}(\frac{s_i + s_j}{2} - a)$
(Eq. `eq:f_g-extreme-popularity`). -/
def extremePopField (τg si sj a : ℝ) : ℝ :=
  ((si + sj) / 2 - a) / τg

theorem extremePopField_def (τg si sj a : ℝ) :
    extremePopField τg si sj a = ((si + sj) / 2 - a) / τg :=
  rfl

/-- Substituting `extremePopFormRate` and `extremePopBreakRate` into `rateField` yields
`extremePopField`. -/
theorem extremePopField_eq_rateField (τg si sj a : ℝ) :
    rateField (extremePopFormRate τg si sj) (extremePopBreakRate τg si sj) a =
      extremePopField τg si sj a := by
  rw [rateField_def, extremePopFormRate_eq, extremePopBreakRate_eq, extremePopField_def]
  ring

/-- Fixed-point characterization for Extreme Popularity: $f^g_{ij} = 0 \iff a = (s_i + s_j)/2$. -/
theorem extremePopField_eq_zero_iff {τg : ℝ} (hτ : τg ≠ 0) (si sj a : ℝ) :
    extremePopField τg si sj a = 0 ↔ a = (si + sj) / 2 := by
  rw [extremePopField_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hτ
  · intro ha
    left
    linarith

@[simp]
theorem extremePopField_cc_one (τg : ℝ) : extremePopField τg 1 1 1 = 0 := by
  simp [extremePopField_def]

@[simp]
theorem extremePopField_dd_zero (τg : ℝ) : extremePopField τg 0 0 0 = 0 := by
  simp [extremePopField_def]

end ExtremePopularity

section ActiveLinking

/-- Active Linking edge formation rate $g_{ij}(0, 1)$ (Section 3, GM2). -/
def activeLinkingFormRate (αC αD si sj : ℝ) : ℝ :=
  si * sj * αC ^ 2 + (1 - si) * (1 - sj) * αD ^ 2 + (si + sj - 2 * si * sj) * (αC * αD)

theorem activeLinkingFormRate_def (αC αD si sj : ℝ) :
    activeLinkingFormRate αC αD si sj =
      si * sj * αC ^ 2 + (1 - si) * (1 - sj) * αD ^ 2 + (si + sj - 2 * si * sj) * (αC * αD) :=
  rfl

/-- Active Linking edge breaking rate $g_{ij}(1, 0)$ (Section 3, GM2). -/
def activeLinkingBreakRate (βCC βCD βDD si sj : ℝ) : ℝ :=
  si * sj * βCC + (1 - si) * (1 - sj) * βDD + (si + sj - 2 * si * sj) * βCD

theorem activeLinkingBreakRate_def (βCC βCD βDD si sj : ℝ) :
    activeLinkingBreakRate βCC βCD βDD si sj =
      si * sj * βCC + (1 - si) * (1 - sj) * βDD + (si + sj - 2 * si * sj) * βCD :=
  rfl

/-- Active Linking vector field decomposed into CC, CD, and DD edge terms
(Eq. `eq:f_g-active-linking`). -/
def activeLinkingField (αC αD βCC βCD βDD si sj a : ℝ) : ℝ :=
  si * sj * (αC ^ 2 * (1 - a) - βCC * a) +
    (si + sj - 2 * si * sj) * (αC * αD * (1 - a) - βCD * a) +
    (1 - si) * (1 - sj) * (αD ^ 2 * (1 - a) - βDD * a)

theorem activeLinkingField_def (αC αD βCC βCD βDD si sj a : ℝ) :
    activeLinkingField αC αD βCC βCD βDD si sj a =
      si * sj * (αC ^ 2 * (1 - a) - βCC * a) +
        (si + sj - 2 * si * sj) * (αC * αD * (1 - a) - βCD * a) +
        (1 - si) * (1 - sj) * (αD ^ 2 * (1 - a) - βDD * a) :=
  rfl

/-- Substituting `activeLinkingFormRate` and `activeLinkingBreakRate` into `rateField` yields
`activeLinkingField` (Eq. `eq:f_g-active-linking`). -/
theorem activeLinkingField_eq_rateField (αC αD βCC βCD βDD si sj a : ℝ) :
    rateField (activeLinkingFormRate αC αD si sj)
        (activeLinkingBreakRate βCC βCD βDD si sj) a =
      activeLinkingField αC αD βCC βCD βDD si sj a := by
  rw [rateField_def, activeLinkingFormRate_def, activeLinkingBreakRate_def,
    activeLinkingField_def]
  ring

/-- Nonnegativity of Active Linking transition rates when rates are nonnegative and
$s_i, s_j \in [0, 1]$. -/
theorem activeLinkingRates_nonneg {αC αD βCC βCD βDD si sj : ℝ}
    (hαC : 0 ≤ αC) (hαD : 0 ≤ αD) (hCC : 0 ≤ βCC) (hCD : 0 ≤ βCD) (hDD : 0 ≤ βDD)
    (hsi : si ∈ Set.Icc (0 : ℝ) 1) (hsj : sj ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ activeLinkingFormRate αC αD si sj ∧ 0 ≤ activeLinkingBreakRate βCC βCD βDD si sj := by
  have h1 : 0 ≤ si * sj := mul_nonneg hsi.1 hsj.1
  have h2 : 0 ≤ (1 - si) * (1 - sj) :=
    mul_nonneg (sub_nonneg.mpr hsi.2) (sub_nonneg.mpr hsj.2)
  have h3 : 0 ≤ si + sj - 2 * si * sj := by
    have hmul : si * (1 - sj) + sj * (1 - si) = si + sj - 2 * si * sj := by ring
    rw [← hmul]
    exact add_nonneg (mul_nonneg hsi.1 (sub_nonneg.mpr hsj.2))
      (mul_nonneg hsj.1 (sub_nonneg.mpr hsi.2))
  refine ⟨?_, ?_⟩
  · rw [activeLinkingFormRate_def]
    exact add_nonneg (add_nonneg (mul_nonneg h1 (sq_nonneg αC)) (mul_nonneg h2 (sq_nonneg αD)))
      (mul_nonneg h3 (mul_nonneg hαC hαD))
  · rw [activeLinkingBreakRate_def]
    exact add_nonneg (add_nonneg (mul_nonneg h1 hCC) (mul_nonneg h2 hDD)) (mul_nonneg h3 hCD)

/-- Orthogonality of the CC, CD, and DD binary indicator polynomials when $s_i, s_j \in \{0, 1\}$.
-/
theorem activeLinking_indicators_of_binary {si sj : ℝ}
    (hsi : si = 0 ∨ si = 1) (hsj : sj = 0 ∨ sj = 1) :
    (si * sj) * (si * sj) = si * sj ∧
      (si + sj - 2 * si * sj) * (si + sj - 2 * si * sj) = si + sj - 2 * si * sj ∧
      ((1 - si) * (1 - sj)) * ((1 - si) * (1 - sj)) = (1 - si) * (1 - sj) ∧
      (si * sj) * (si + sj - 2 * si * sj) = 0 ∧
      (si * sj) * ((1 - si) * (1 - sj)) = 0 ∧
      (si + sj - 2 * si * sj) * ((1 - si) * (1 - sj)) = 0 := by
  rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> norm_num

end ActiveLinking

/-! ## Section 4: Strategy-Update Rules -/

section BehaviouralModels

variable {V : Type*} [Fintype V]

/-- Behavioural Model 1 (Imitate-Payoff): when ego `i` compares against partner `j`, ego `i`
adopts `s j` iff `payoffVec G b c s j > payoffVec G b c s i`. -/
def imitatePayoffUpdate [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b c : ℝ) (s : V → ℝ) (i j : V) : ℝ :=
  if payoffVec G b c s j > payoffVec G b c s i then s j else s i

theorem imitatePayoffUpdate_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b c : ℝ) (s : V → ℝ) (i j : V) :
    imitatePayoffUpdate G b c s i j =
      if payoffVec G b c s j > payoffVec G b c s i then s j else s i :=
  rfl

/-- Fraction of cooperating neighbors of node `i`, $\sigma_i(A, s) =
\frac{\sum_j a_{ij} s_j}{\sum_j a_{ij}}$. -/
def condCoopNeighborFrac (A : Matrix V V ℝ) (s : V → ℝ) (i : V) : ℝ :=
  (∑ j : V, A i j * s j) / meanDegree A i

theorem condCoopNeighborFrac_def (A : Matrix V V ℝ) (s : V → ℝ) (i : V) :
    condCoopNeighborFrac A s i = (∑ j : V, A i j * s j) / meanDegree A i :=
  rfl

/-- Behavioural Model 2 (Deterministic Conditional Cooperation): node `i` with binary strategy
switches when the disagreeing neighbor fraction strictly exceeds threshold `vcd` (for cooperators)
or `vdc` (for defectors). -/
def condCoopThresholdSwitch (A : Matrix V V ℝ) (s : V → ℝ) (vcd vdc : ℝ) (i : V) : Prop :=
  if s i = 1 then 1 - condCoopNeighborFrac A s i > vcd
  else condCoopNeighborFrac A s i > vdc

theorem condCoopThresholdSwitch_def (A : Matrix V V ℝ) (s : V → ℝ) (vcd vdc : ℝ) (i : V) :
    condCoopThresholdSwitch A s vcd vdc i ↔
      if s i = 1 then 1 - condCoopNeighborFrac A s i > vcd
      else condCoopNeighborFrac A s i > vdc :=
  Iff.rfl

/-- Probabilistic Conditional Cooperation rate $h_i(0,1) = \frac{1}{\tau_s} \sigma_i(A, s)$. -/
def condCoopProbFormRate (τs : ℝ) (A : Matrix V V ℝ) (s : V → ℝ) (i : V) : ℝ :=
  condCoopNeighborFrac A s i / τs

theorem condCoopProbFormRate_def (τs : ℝ) (A : Matrix V V ℝ) (s : V → ℝ) (i : V) :
    condCoopProbFormRate τs A s i = condCoopNeighborFrac A s i / τs :=
  rfl

/-- Probabilistic Conditional Cooperation rate $h_i(1,0) = \frac{1}{\tau_s}(1 - \sigma_i(A, s))$.
-/
def condCoopProbBreakRate (τs : ℝ) (A : Matrix V V ℝ) (s : V → ℝ) (i : V) : ℝ :=
  (1 - condCoopNeighborFrac A s i) / τs

theorem condCoopProbBreakRate_def (τs : ℝ) (A : Matrix V V ℝ) (s : V → ℝ) (i : V) :
    condCoopProbBreakRate τs A s i = (1 - condCoopNeighborFrac A s i) / τs :=
  rfl

/-- Probabilistic Conditional Cooperation vector field
$f^s_i = \frac{1}{\tau_s}(\sigma_i(A, s) - \tilde{s}_i)$ (Eq. `eq:f_s-ImF`). -/
def condCoopProbField (τs : ℝ) (A : Matrix V V ℝ) (s sTilde : V → ℝ) (i : V) : ℝ :=
  (condCoopNeighborFrac A s i - sTilde i) / τs

theorem condCoopProbField_def (τs : ℝ) (A : Matrix V V ℝ) (s sTilde : V → ℝ) (i : V) :
    condCoopProbField τs A s sTilde i = (condCoopNeighborFrac A s i - sTilde i) / τs :=
  rfl

/-- Substituting `condCoopProbFormRate` and `condCoopProbBreakRate` into `rateField` gives
Eq. `eq:f_s-ImF`. -/
theorem condCoopProbField_eq_rateField (τs : ℝ) (A : Matrix V V ℝ) (s sTilde : V → ℝ) (i : V) :
    rateField (condCoopProbFormRate τs A s i) (condCoopProbBreakRate τs A s i) (sTilde i) =
      condCoopProbField τs A s sTilde i := by
  rw [rateField_def, condCoopProbFormRate_def, condCoopProbBreakRate_def, condCoopProbField_def]
  ring

/-- Exact first and second partial derivatives of $\sigma_i(A, s)$ with respect to a single edge
weight $x = a_{ij}$ while holding all other entries fixed (`denRest + x ≠ 0`). -/
theorem hasDerivAt_condCoopSlice {numRest denRest sj x : ℝ} (hden : denRest + x ≠ 0) :
    let σ := fun u : ℝ ↦ (numRest + u * sj) / (denRest + u)
    let σ' := fun u : ℝ ↦ (sj - σ u) / (denRest + u)
    HasDerivAt σ (σ' x) x ∧
      HasDerivAt σ' (2 * (σ x - sj) / (denRest + x) ^ 2) x := by
  intro σ σ'
  have hnum : ∀ u : ℝ, HasDerivAt (fun t ↦ numRest + t * sj) sj u := fun u ↦ by
    simpa using (hasDerivAt_const u numRest).fun_add ((hasDerivAt_id u).mul_const sj)
  have hdenD : ∀ u : ℝ, HasDerivAt (fun t ↦ denRest + t) 1 u := fun u ↦ by
    simpa using (hasDerivAt_const u denRest).fun_add (hasDerivAt_id u)
  have hσ_at : ∀ u : ℝ, denRest + u ≠ 0 → HasDerivAt σ (σ' u) u := fun u hu ↦ by
    have hq := (hnum u).fun_div (hdenD u) hu
    convert hq using 1
    simp only [σ', σ]
    field_simp [hu]
  refine ⟨hσ_at x hden, ?_⟩
  have hnum2 : HasDerivAt (fun u ↦ sj - σ u) (-σ' x) x := by
    simpa using (hasDerivAt_const x sj).fun_sub (hσ_at x hden)
  have hq2 := hnum2.fun_div (hdenD x) hden
  convert hq2 using 1
  simp only [σ']
  field_simp [hden]
  ring

/-- Discrepancy counterexample for the second-order Taylor term in `main.tex:290`:
with $V = \mathrm{Fin}\;2$, $\tilde{a}_{00} = 0$, $\tilde{a}_{01} = 1/2$, and $\tilde{s} = ![0, 1]$,
the exact second-order term $\frac{\tilde{a}_{01}(1-\tilde{a}_{01})}{D^2}(\sigma_0 - \tilde{s}_1)$
vanishes while replacing $\tilde{s}_1$ with $\tilde{a}_{01}$ gives $1/2 \neq 0$. -/
theorem errata_condCoop_taylor_second_term_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]
    let s : Fin 2 → ℝ := ![0, 1]
    let σ₀ := condCoopNeighborFrac A s 0
    let exactTerm :=
      (A 0 1 * (1 - A 0 1)) / (meanDegree A 0) ^ 2 * (σ₀ - s 1)
    let paperTerm :=
      (A 0 1 * (1 - A 0 1)) / (meanDegree A 0) ^ 2 * (σ₀ - A 0 1)
    exactTerm = 0 ∧ paperTerm = 1 / 2 ∧ exactTerm ≠ paperTerm := by
  intro A s σ₀ exactTerm paperTerm
  have hmean : meanDegree A 0 = 1 / 2 := by
    rw [meanDegree_def, Fin.sum_univ_two]
    norm_num [A]
  have hσ : σ₀ = 1 := by
    simp only [σ₀, condCoopNeighborFrac_def, hmean, Fin.sum_univ_two]
    norm_num [A, s]
  have hEx : exactTerm = 0 := by
    simp only [exactTerm, hmean, hσ]
    norm_num [A, s]
  have hPap : paperTerm = 1 / 2 := by
    simp only [paperTerm, hmean, hσ]
    norm_num [A, s]
  exact ⟨hEx, hPap, by rw [hEx, hPap]; norm_num⟩

/-- Fermi pairwise comparison imitation probability
$p_{ij} = (1 + \exp[-\beta(\pi_j - \pi_i)])^{-1}$ (Eq. `eq:pairwise_comparison`). -/
def fermiProb (β πi πj : ℝ) : ℝ :=
  (1 + Real.exp (-β * (πj - πi)))⁻¹

theorem fermiProb_def (β πi πj : ℝ) :
    fermiProb β πi πj = (1 + Real.exp (-β * (πj - πi)))⁻¹ :=
  rfl

theorem fermiProb_pos (β πi πj : ℝ) : 0 < fermiProb β πi πj := by
  rw [fermiProb_def]
  positivity

theorem fermiProb_lt_one (β πi πj : ℝ) : fermiProb β πi πj < 1 := by
  rw [fermiProb_def]
  have hexp : 0 < Real.exp (-β * (πj - πi)) := Real.exp_pos _
  rw [inv_lt_one_iff₀]
  right
  linarith

@[simp]
theorem fermiProb_self (β πi : ℝ) : fermiProb β πi πi = 1 / 2 := by
  norm_num [fermiProb_def]

/-- Pairwise Comparison transition rate $h_i(0,1)$ (Section 4, BM3). -/
def pairwiseCompFormRate (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) : ℝ :=
  (1 / τs) * ∑ j : V, (fermiProb β (π i) (π j) / meanDegree A i) * sTilde j * A i j

theorem pairwiseCompFormRate_def (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) :
    pairwiseCompFormRate τs β A π sTilde i =
      (1 / τs) * ∑ j : V, (fermiProb β (π i) (π j) / meanDegree A i) * sTilde j * A i j :=
  rfl

/-- Pairwise Comparison transition rate $h_i(1,0)$ (Section 4, BM3). -/
def pairwiseCompBreakRate (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) : ℝ :=
  (1 / τs) * ∑ j : V, (fermiProb β (π i) (π j) / meanDegree A i) * (1 - sTilde j) * A i j

theorem pairwiseCompBreakRate_def (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) :
    pairwiseCompBreakRate τs β A π sTilde i =
      (1 / τs) * ∑ j : V, (fermiProb β (π i) (π j) / meanDegree A i) * (1 - sTilde j) * A i j :=
  rfl

/-- Pairwise Comparison vector field
$f^s_i = \frac{1}{\tau_s k_i} \sum_{j \in V} p_{ij} a_{ij} (\tilde{s}_j - \tilde{s}_i)$
(Eq. `eq:f_s-I3`, lines 1–2). -/
def pairwiseCompField (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) : ℝ :=
  (1 / (τs * meanDegree A i)) * ∑ j : V, fermiProb β (π i) (π j) * A i j * (sTilde j - sTilde i)

theorem pairwiseCompField_def (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) :
    pairwiseCompField τs β A π sTilde i =
      (1 / (τs * meanDegree A i)) *
        ∑ j : V, fermiProb β (π i) (π j) * A i j * (sTilde j - sTilde i) :=
  rfl

/-- Substituting `pairwiseCompFormRate` and `pairwiseCompBreakRate` into `rateField` yields
`pairwiseCompField` (Eq. `eq:f_s-I3`, lines 1–2). -/
theorem pairwiseCompField_eq_rateField (τs β : ℝ) (A : Matrix V V ℝ) (π sTilde : V → ℝ) (i : V) :
    rateField (pairwiseCompFormRate τs β A π sTilde i)
        (pairwiseCompBreakRate τs β A π sTilde i) (sTilde i) =
      pairwiseCompField τs β A π sTilde i := by
  rw [rateField_def, pairwiseCompFormRate_def, pairwiseCompBreakRate_def, pairwiseCompField_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Repaired exact payoff difference identity from `eq:payoff_vector`:
$\pi_j - \pi_i = b \sum_{k \in V} s_k (a_{jk} - a_{ik}) - c (k_j s_j - k_i s_i)$. -/
theorem payoffVec_sub_payoffVec_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b c : ℝ) (s : V → ℝ) (i j : V) :
    payoffVec G b c s j - payoffVec G b c s i =
      b * ∑ k : V, s k * (G.adjMatrix ℝ j k - G.adjMatrix ℝ i k) -
        c * ((G.degree j : ℝ) * s j - (G.degree i : ℝ) * s i) := by
  rw [payoffVec_apply, payoffVec_apply]
  have hsum :
      ∑ k : V, s k * (G.adjMatrix ℝ j k - G.adjMatrix ℝ i k) =
        ∑ k : V, G.adjMatrix ℝ j k * s k - ∑ k : V, G.adjMatrix ℝ i k * s k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Corrected graph-level Pairwise Comparison vector field substituting the repaired payoff
difference into `fermiProb`. -/
theorem pairwiseCompField_graph_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τs β b c : ℝ) (s sTilde : V → ℝ) (i : V) :
    pairwiseCompField τs β (G.adjMatrix ℝ) (payoffVec G b c s) sTilde i =
      (1 / (τs * (G.degree i : ℝ))) *
        ∑ j : V, G.adjMatrix ℝ i j * (sTilde j - sTilde i) /
          (1 + Real.exp (-β * (b * ∑ k : V, s k * (G.adjMatrix ℝ j k - G.adjMatrix ℝ i k) -
            c * ((G.degree j : ℝ) * s j - (G.degree i : ℝ) * s i)))) := by
  rw [pairwiseCompField_def, meanDegree_adjMatrix]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fermiProb_def, payoffVec_sub_payoffVec_eq]
  ring

/-- Counterexample showing that `main.tex:306, 310` (`eq:f_s-I3`) differs from the true
payoff difference whenever a defector and cooperator are compared under $c \neq 0$:
on the complete graph $K_2$ with $(b, c) = (100, 50)$ and $s = ![0, 1]$,
$\pi_1 - \pi_0 = -50 - 100 = -150$, whereas $\sum_k (b s_k - c)(a_{1k} - a_{0k}) = -100$. -/
theorem errata_pairwise_payoff_diff_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let s : Fin 2 → ℝ := ![0, 1]
    let actualDiff := payoffVec G 100 50 s 1 - payoffVec G 100 50 s 0
    let paperDiff :=
      ∑ k : Fin 2, (100 * s k - 50) * (G.adjMatrix ℝ 1 k - G.adjMatrix ℝ 0 k)
    actualDiff = -150 ∧ paperDiff = -100 ∧ actualDiff ≠ paperDiff := by
  intro G s actualDiff paperDiff
  have hdeg0 : G.degree 0 = 1 :=
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 2)).degree_eq 0
  have hdeg1 : G.degree 1 = 1 :=
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 2)).degree_eq 1
  have hA : actualDiff = -150 := by
    simp only [actualDiff, payoffVec_apply, Fin.sum_univ_two, hdeg0, hdeg1]
    simp [G, SimpleGraph.adjMatrix_apply, s]
    norm_num
  have hP : paperDiff = -100 := by
    simp only [paperDiff, Fin.sum_univ_two]
    simp [G, SimpleGraph.adjMatrix_apply, s]
    norm_num
  exact ⟨hA, hP, by rw [hA, hP]; norm_num⟩

end BehaviouralModels

end Papers.arxiv_2202_03972
