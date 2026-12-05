module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Optimal AdaBoost
   Converges", arXiv:2210.07808 (v1), https://arxiv.org/abs/2210.07808. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07808.AsymptoticDynamics
public import Papers.arxiv_2210_07808.SupportVectors

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Sharpness and Literal Paper Errata

Explicit Optimal AdaBoost orbits and real-analytic sequences demonstrating sharpness of the
repaired hypotheses and refuting the literal un-repaired statements in `arXiv:2210.07808v1`:

1. `tieOscillationOrbit`: $3$-example orbit with $A_t \to \infty$ where tie-breaking
   alternation leaves the literal support-vector set $V = \emptyset$ (refuting literal
   Proposition 6 and Theorem 1 $|V| > 1$) and drives unnormalized $\beta^+_{t,0} \to +\infty$
   (refuting unnormalized Proposition 5), while the asymptotic support-vector set has
   $I(V_\infty) = \{0, 2\}$ ($|I(V_\infty)| = 2 > 1$).
2. `finiteNormConstOrbit`: $8$-example orbit with injective features where $A_t < 1$ for all
   $t \in \mathbb{N}$ (`BddAbove`), leaving a singleton support vector
   $I(V) = I(V_\infty) = \{3\}$ ($|I(V_\infty)| = 1$, proving sharpness of $A_t \to \infty$ in
   Theorem 1) and falsifying Lemma 1 and Proposition 3 without $A_t \to \infty$.
3. `sinLogLagVanishingCounterexample`: bounded sequence $f(t) = \sin(\log(t + 1))$ satisfying
   $\lim_{t \to \infty}(f(t) - f(t + l)) = 0$ for every fixed $l \in \mathbb{N}$ yet diverging,
   refuting the real-analytic inference used in Lemma 2 and Proposition 4.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v1`):
- Inline edge $\argmin$ formula (`main.tex:99`) vs. Algorithm 1 (`main.tex:132`):
  `tieOscillationOrbit_argmin_edge_zero`.
- Lemma 1 (`main.tex:254–265`) and Proposition 3 (`main.tex:275–288`): `finiteNormConstOrbit`.
- Lemma 2 (`main.tex:299–300`) and Proposition 4 (`main.tex:375–376`):
  `sinLogLagVanishingCounterexample`.
- Proposition 5 (`main.tex:340–345, 380`): `tieOscillationOrbit_tendsto_posCoeffSum`.
- Proposition 6 (`main.tex:386–390`) and Theorem 1 (`main.tex:391–410`):
  `tieOscillationOrbit_supportVectorIndices_empty`, `finiteNormConstOrbit_supportVectorIndices`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2210_07808

/-! ### 1. Tie-breaking oscillation orbit (`n = 3`) -/

/-- Even-iteration hypothesis in `tieOscillationOrbit`. -/
def tieHypEven : Fin 3 → Bool := ![true, true, false]

/-- Odd-iteration hypothesis in `tieOscillationOrbit`. -/
def tieHypOdd : Fin 3 → Bool := ![false, true, true]

/-- Selected hypothesis at iteration `t` of `tieOscillationOrbit`. -/
def tieSel (t : ℕ) : Fin 3 → Bool :=
  if Even t then tieHypEven else tieHypOdd

/-- Closed-form sample weights at iteration `t` of `tieOscillationOrbit`. -/
noncomputable def tieWeight : ℕ → Fin 3 → ℝ
  | 0, _ => 1 / 3
  | t + 1, i =>
      let u : ℝ := (t : ℝ) + 1
      if Even (t + 1) then
        match i with
        | 0 => 1 / 2
        | 1 => 1 / (2 * (u + 1))
        | 2 => u / (2 * (u + 1))
      else
        match i with
        | 0 => u / (2 * (u + 1))
        | 1 => 1 / (2 * (u + 1))
        | 2 => 1 / 2

private lemma mistakeSign_tieHypEven (i : Fin 3) :
    mistakeSign (fun _ ↦ true) tieHypEven id i =
      match i with
      | 0 | 1 => 1
      | 2 => -1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 => rfl

private lemma mistakeSign_tieHypOdd (i : Fin 3) :
    mistakeSign (fun _ ↦ true) tieHypOdd id i =
      match i with
      | 0 => -1
      | 1 | 2 => 1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 => rfl

private lemma tieWeight_sum (t : ℕ) : ∑ i : Fin 3, tieWeight t i = 1 := by
  rw [Fin.sum_univ_three]
  rcases t with _ | t
  · norm_num [tieWeight]
  · dsimp [tieWeight]
    have hden : (2 : ℝ) * ((t : ℝ) + 1 + 1) ≠ 0 := by positivity
    split_ifs <;> · field_simp [hden]; ring

private lemma tieWeight_edge_even (t : ℕ) :
    (∑ i : Fin 3, tieWeight t i * mistakeSign (fun _ ↦ true) tieHypEven id i) =
      if t = 0 then (1 / 3 : ℝ)
      else if Even t then 1 / ((t : ℝ) + 1) else 0 := by
  rw [Fin.sum_univ_three]
  simp_rw [mistakeSign_tieHypEven]
  rcases t with _ | t
  · norm_num [tieWeight]
  · dsimp [tieWeight]
    have hden : (4 : ℝ) + (t : ℝ) * 2 ≠ 0 := by positivity
    split_ifs with hev
    · field_simp [hden]
      push_cast
      ring
    · field_simp [hden]
      ring

private lemma tieWeight_edge_odd (t : ℕ) :
    (∑ i : Fin 3, tieWeight t i * mistakeSign (fun _ ↦ true) tieHypOdd id i) =
      if t = 0 then (1 / 3 : ℝ)
      else if Even t then 0 else 1 / ((t : ℝ) + 1) := by
  rw [Fin.sum_univ_three]
  simp_rw [mistakeSign_tieHypOdd]
  rcases t with _ | t
  · norm_num [tieWeight]
  · dsimp [tieWeight]
    have hden : (4 : ℝ) + (t : ℝ) * 2 ≠ 0 := by positivity
    split_ifs with hev
    · field_simp [hden]
      ring
    · field_simp [hden]
      push_cast
      ring

private lemma tieWeight_edge_sel (t : ℕ) :
    (∑ i : Fin 3, tieWeight t i * mistakeSign (fun _ ↦ true) (tieSel t) id i) =
      if t = 0 then (1 / 3 : ℝ) else 1 / ((t : ℝ) + 1) := by
  rcases t with _ | t
  · have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp [tieSel, hev0, tieWeight_edge_even]
  · dsimp [tieSel]
    split_ifs with hev
    · simp [tieWeight_edge_even, hev]
    · simp [tieWeight_edge_odd, hev]

private lemma tieWeight_step (t : ℕ) (i : Fin 3) :
    tieWeight (t + 1) i =
      tieWeight t i / (1 + mistakeSign (fun _ ↦ true) (tieSel t) id i *
        ∑ j : Fin 3, tieWeight t j * mistakeSign (fun _ ↦ true) (tieSel t) id j) := by
  rw [tieWeight_edge_sel t]
  rcases t with _ | t
  · have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
    have not_hev1 : ¬ Even (1 : ℕ) := by decide
    simp only [tieSel, hev0, ↓reduceIte, mistakeSign_tieHypEven]
    fin_cases i <;> norm_num [tieWeight, not_hev1]
  · have hpar : Even (t + 2) ↔ ¬ Even (t + 1) := by
      rw [Nat.even_add_one]
    dsimp [tieSel]
    split_ifs with hev
    · have not_hev2 : ¬ Even (t + 2) := fun h ↦ (hpar.mp h) hev
      have hden1 : (2 : ℝ) * (((t : ℝ) + 1) + 1) ≠ 0 := by positivity
      have hden2 : (2 : ℝ) * ((((t + 1 : ℕ) : ℝ) + 1) + 1) ≠ 0 := by positivity
      have hden3 : (1 : ℝ) + 1 / (((t + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hden4 : (1 : ℝ) + (-1 : ℝ) * (1 / (((t + 1 : ℕ) : ℝ) + 1)) ≠ 0 := by
        intro h
        have h1 : (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1) = 1 := by linarith
        rw [div_eq_one_iff_eq (by positivity)] at h1
        push_cast at h1
        linarith
      rw [mistakeSign_tieHypEven]
      fin_cases i <;> dsimp [tieWeight] <;> simp only [not_hev2, hev, ↓reduceIte]
      · push_cast; field_simp [hden1, hden2, hden3]
      · push_cast; field_simp [hden1, hden2, hden3]
      · push_cast; field_simp [hden1, hden2, hden4]; ring
    · have hev2 : Even (t + 2) := hpar.mpr hev
      have hden1 : (2 : ℝ) * (((t : ℝ) + 1) + 1) ≠ 0 := by positivity
      have hden2 : (2 : ℝ) * ((((t + 1 : ℕ) : ℝ) + 1) + 1) ≠ 0 := by positivity
      have hden3 : (1 : ℝ) + 1 / (((t + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hden4 : (1 : ℝ) + (-1 : ℝ) * (1 / (((t + 1 : ℕ) : ℝ) + 1)) ≠ 0 := by
        intro h
        have h1 : (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1) = 1 := by linarith
        rw [div_eq_one_iff_eq (by positivity)] at h1
        push_cast at h1
        linarith
      rw [mistakeSign_tieHypOdd]
      fin_cases i <;> dsimp [tieWeight] <;> simp only [hev2, hev, ↓reduceIte]
      · push_cast; field_simp [hden1, hden2, hden4]; ring
      · push_cast; field_simp [hden1, hden2, hden3]
      · push_cast; field_simp [hden1, hden2, hden3]

/-- Three-example Optimal AdaBoost orbit where tie-breaking alternation between two hypotheses
leaves the eventual support-vector set $V$ empty even though $A_t \to \infty$ (`main.tex:199,
386, 392`) and drives unnormalized $\beta^+_{t,0} \to +\infty$ (`main.tex:380`). -/
noncomputable def tieOscillationOrbit : OptimalAdaBoostOrbit (Fin 3) :=
  OptimalAdaBoostOrbit.ofRationalUpdate 3 (by decide) id (fun _ ↦ true)
    {tieHypEven, tieHypOdd} tieSel tieWeight
    (fun i ↦ by fin_cases i <;> norm_num [tieWeight])
    (fun t ↦ by exact tieWeight_sum t)
    (fun t ↦ by
      dsimp [tieSel]
      split_ifs <;> simp)
    (fun t h hh ↦ by
      rw [tieWeight_edge_sel t]
      rcases hh with rfl | rfl
      · rw [tieWeight_edge_even t]
        split_ifs <;> first | exact le_rfl | positivity
      · rw [tieWeight_edge_odd t]
        split_ifs <;> first | exact le_rfl | positivity)
    (fun t ↦ by
      rw [tieWeight_edge_sel t]
      split_ifs <;> positivity)
    (fun t ↦ by
      rw [tieWeight_edge_sel t]
      split_ifs with ht0
      · norm_num
      · rw [div_lt_one (by positivity)]
        have hpos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
        linarith)
    (fun t i ↦ by exact tieWeight_step t i)

private lemma tieOscillationOrbit_weight (t : ℕ) (i : Fin 3) :
    tieOscillationOrbit.weight t i = tieWeight t i :=
  OptimalAdaBoostOrbit.weight_ofRationalUpdate t i

private lemma fin_tie_cases (i : Fin tieOscillationOrbit.numExamples) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have hlt : i.1 < 3 := i.isLt
  rcases i with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma tieOscillationOrbit_edge (t : ℕ) :
    tieOscillationOrbit.edge t = if t = 0 then (1 / 3 : ℝ) else 1 / ((t : ℝ) + 1) := by
  rw [tieOscillationOrbit, OptimalAdaBoostOrbit.edge_ofRationalUpdate t]
  exact tieWeight_edge_sel t

lemma tieOscillationOrbit_selectedHyp_eq (t : ℕ) :
    tieOscillationOrbit.selectedHyp t =
      if Even t then ![true, true, false] else ![false, true, true] := by
  rw [tieOscillationOrbit, OptimalAdaBoostOrbit.selectedHyp_ofRationalUpdate]
  rfl

lemma tieOscillationOrbit_hypotheses_eq :
    tieOscillationOrbit.hypotheses =
      {(![true, true, false] : Fin 3 → Bool), ![false, true, true]} := by
  rw [tieOscillationOrbit, OptimalAdaBoostOrbit.hypotheses_ofRationalUpdate]
  rfl

lemma tieOscillationOrbit_mistakeSign_eq (t : ℕ) (i : Fin 3) :
    tieOscillationOrbit.mistakeSign t i =
      if Even t then mistakeSign (fun _ ↦ true) ![true, true, false] id i
      else mistakeSign (fun _ ↦ true) ![false, true, true] id i := by
  change mistakeSign (fun _ ↦ true) (tieSel t) id i = _
  dsimp [tieSel]
  split_ifs <;> rfl

/-- On `tieOscillationOrbit` at $t = 1$, minimizing $\vec{w}_1 \cdot \eta$ gives $0$ rather
than a positive edge (`main.tex:99` vs. Algorithm 1 `main.tex:132`). -/
theorem tieOscillationOrbit_argmin_edge_zero :
    ∃ h ∈ tieOscillationOrbit.hypotheses,
      (∑ i : Fin tieOscillationOrbit.numExamples,
        tieOscillationOrbit.weight 1 i *
          mistakeSign tieOscillationOrbit.labels h tieOscillationOrbit.features i) = 0 := by
  refine ⟨![true, true, false], ?_, ?_⟩
  · rw [tieOscillationOrbit_hypotheses_eq]
    simp
  · have hsum : (∑ i : Fin 3, tieOscillationOrbit.weight 1 i *
        mistakeSign (fun _ ↦ true) ![true, true, false] id i) = 0 := by
      simp_rw [tieOscillationOrbit_weight 1]
      simpa [tieHypEven] using tieWeight_edge_even 1
    exact hsum

lemma tieOscillationOrbit_weight_zero (i : Fin 3) :
    tieOscillationOrbit.weight 0 i = (3 : ℝ)⁻¹ :=
  tieOscillationOrbit.weight_zero i

lemma tieOscillationOrbit_sum_weight_eq_one (t : ℕ) :
    ∑ i : Fin 3, tieOscillationOrbit.weight t i = 1 :=
  tieOscillationOrbit.sum_weight_eq_one t

lemma tieOscillationOrbit_weight_succ_eq_div (t : ℕ) (i : Fin 3) :
    tieOscillationOrbit.weight (t + 1) i =
      tieOscillationOrbit.weight t i /
        (1 + tieOscillationOrbit.mistakeSign t i * tieOscillationOrbit.edge t) :=
  tieOscillationOrbit.weight_succ_eq_div t i

lemma tieOscillationOrbit_edge_eq_fin3 (t : ℕ) :
    tieOscillationOrbit.edge t =
      ∑ i : Fin 3, tieOscillationOrbit.weight t i * tieOscillationOrbit.mistakeSign t i :=
  tieOscillationOrbit.edge_def t

lemma tieOscillationOrbit_edge_optimal_fin3 (t : ℕ) {h : Fin 3 → Bool}
    (hh : h = ![true, true, false] ∨ h = ![false, true, true]) :
    (∑ i : Fin 3, tieOscillationOrbit.weight t i * mistakeSign (fun _ ↦ true) h id i) ≤
      tieOscillationOrbit.edge t := by
  have hmem : h ∈ tieOscillationOrbit.hypotheses := by
    rw [tieOscillationOrbit_hypotheses_eq]
    simpa using hh
  exact tieOscillationOrbit.edge_optimal t hmem

lemma tieOscillationOrbit_learningCoeff (t : ℕ) :
    tieOscillationOrbit.learningCoeff t =
      if t = 0 then (1 / 2 : ℝ) * Real.log 2
      else (1 / 2 : ℝ) * Real.log (((t : ℝ) + 2) / (t : ℝ)) := by
  rw [OptimalAdaBoostOrbit.learningCoeff_def, tieOscillationOrbit_edge t]
  rcases t with _ | t
  · norm_num
  · have ht_pos : (0 : ℝ) < (t + 1 : ℕ) := by positivity
    have hne : t + 1 ≠ 0 := Nat.add_one_ne_zero t
    have heq : (1 + 1 / ((t : ℝ) + 1 + 1)) /
          (1 - 1 / ((t : ℝ) + 1 + 1)) =
        ((t : ℝ) + 1 + 2) / ((t : ℝ) + 1) := by
      field_simp
      ring
    simp only [hne, ↓reduceIte]
    push_cast
    rw [heq]

lemma tieOscillationOrbit_normConst (t : ℕ) :
    tieOscillationOrbit.normConst t =
      (1 / 2 : ℝ) * Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  induction t with
  | zero =>
    rw [OptimalAdaBoostOrbit.normConst_zero, tieOscillationOrbit_learningCoeff 0]
    norm_num
  | succ t ih =>
    rw [OptimalAdaBoostOrbit.normConst_succ, ih, tieOscillationOrbit_learningCoeff (t + 1)]
    have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
    simp only [hne, ↓reduceIte]
    have h1 : (0 : ℝ) < ((t : ℝ) + 1) * ((t : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) < (((t + 1 : ℕ) : ℝ) + 2) / ((t + 1 : ℕ) : ℝ) := by positivity
    rw [← mul_add, ← Real.log_mul h1.ne' h2.ne']
    congr 2
    push_cast
    field_simp
    ring

/-- The cumulative learning coefficient $A_t$ diverges to $+\infty$ on `tieOscillationOrbit`. -/
theorem tieOscillationOrbit_tendsto_normConst :
    Tendsto tieOscillationOrbit.normConst atTop atTop := by
  change Tendsto (fun t ↦ tieOscillationOrbit.normConst t) atTop atTop
  simp_rw [tieOscillationOrbit_normConst]
  have hprod : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * ((t : ℝ) + 2)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0), fun t ht ↦ ?_⟩
    have hb : b ≤ (t : ℝ) := le_trans (le_max_left b 0) (Nat.le_of_ceil_le ht)
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  exact Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hprod)

private lemma tieOscillationOrbit_minMargin_even {t : ℕ} (ht : 2 ≤ t) (hev : Even t) :
    tieOscillationOrbit.normMargin t 2 < tieOscillationOrbit.normMargin t 0 ∧
      tieOscillationOrbit.normMargin t 2 < tieOscillationOrbit.normMargin t 1 := by
  have not_hev1 : ¬ Even (t + 1) := fun h ↦ Nat.even_add_one.mp h hev
  rw [tieOscillationOrbit.normMargin_lt_normMargin_iff_weight_lt t 2 0,
    tieOscillationOrbit.normMargin_lt_normMargin_iff_weight_lt t 2 1]
  erw [tieOscillationOrbit_weight (t + 1) 2, tieOscillationOrbit_weight (t + 1) 0,
    tieOscillationOrbit_weight (t + 1) 1]
  simp only [tieWeight, not_hev1, ↓reduceIte]
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < 2 * (((t : ℝ) + 1) + 1) := by positivity
  constructor <;> rw [div_lt_div_iff₀ hden (by norm_num)] <;> linarith

private lemma tieOscillationOrbit_minMargin_odd {t : ℕ} (ht : 3 ≤ t) (hodd : ¬ Even t) :
    tieOscillationOrbit.normMargin t 0 < tieOscillationOrbit.normMargin t 2 ∧
      tieOscillationOrbit.normMargin t 0 < tieOscillationOrbit.normMargin t 1 := by
  have hev1 : Even (t + 1) := Nat.even_add_one.mpr hodd
  rw [tieOscillationOrbit.normMargin_lt_normMargin_iff_weight_lt t 0 2,
    tieOscillationOrbit.normMargin_lt_normMargin_iff_weight_lt t 0 1]
  erw [tieOscillationOrbit_weight (t + 1) 0, tieOscillationOrbit_weight (t + 1) 2,
    tieOscillationOrbit_weight (t + 1) 1]
  simp only [tieWeight, hev1, ↓reduceIte]
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : (0 : ℝ) < 2 * (((t : ℝ) + 1) + 1) := by positivity
  constructor <;> rw [div_lt_div_iff₀ hden (by norm_num)] <;> linarith

/-- Counterexample to literal Proposition 6 (`main.tex:386`) and literal Theorem 1 (`|V| > 1`,
`main.tex:392`): `tieOscillationOrbit` has $A_t \to \infty$ yet zero eventual support vectors
($I(V) = \emptyset$ and $V = \emptyset$). -/
theorem tieOscillationOrbit_supportVectorIndices_empty :
    tieOscillationOrbit.supportVectorIndices = ∅ ∧
      tieOscillationOrbit.supportVectors = ∅ := by
  have hnot :
      ∀ i : Fin tieOscillationOrbit.numExamples, ¬ tieOscillationOrbit.IsSupportVector i := by
    intro i ⟨t₀, ht₀⟩
    rcases fin_tie_cases i with rfl | rfl | rfl
    · have hlt := (tieOscillationOrbit_minMargin_even (t := 2 * (t₀ + 1)) (by omega)
        ⟨t₀ + 1, by ring⟩).1
      have hmin := ht₀ (2 * (t₀ + 1)) (by omega)
      linarith [tieOscillationOrbit.minNormMargin_le (2 * (t₀ + 1)) 2]
    · have hlt := (tieOscillationOrbit_minMargin_even (t := 2 * (t₀ + 1)) (by omega)
        ⟨t₀ + 1, by ring⟩).2
      have hmin := ht₀ (2 * (t₀ + 1)) (by omega)
      linarith [tieOscillationOrbit.minNormMargin_le (2 * (t₀ + 1)) 2]
    · have hlt := (tieOscillationOrbit_minMargin_odd (t := 2 * (t₀ + 1) + 1) (by omega)
        (by rw [Nat.even_add_one]; exact not_not.mpr ⟨t₀ + 1, by ring⟩)).1
      have hmin := ht₀ (2 * (t₀ + 1) + 1) (by omega)
      linarith [tieOscillationOrbit.minNormMargin_le (2 * (t₀ + 1) + 1) 0]
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
    hnot i ((tieOscillationOrbit.mem_supportVectorIndices_iff i).mp hi), ?_⟩
  ext x
  simp only [OptimalAdaBoostOrbit.mem_supportVectors_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro i hi _
  exact hnot i hi

/-- Confirmation of Repaired Proposition 6 and Repaired Theorem 1 on `tieOscillationOrbit`:
indices $0$ and $2$ are asymptotic support vectors, so $1 < |I(V_\infty)|$. -/
theorem tieOscillationOrbit_asymptoticSupportVectors :
    tieOscillationOrbit.IsAsymptoticSupportVector 0 ∧
      tieOscillationOrbit.IsAsymptoticSupportVector 2 ∧
      1 < tieOscillationOrbit.asymptoticSupportVectorIndices.card := by
  have h0 : tieOscillationOrbit.IsAsymptoticSupportVector 0 := by
    refine tieOscillationOrbit.isAsymptoticSupportVector_of_frequently_eq_zero ?_
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * (N + 1) + 1, by omega, ?_⟩
    have hlt := tieOscillationOrbit_minMargin_odd (t := 2 * (N + 1) + 1) (by omega)
      (by rw [Nat.even_add_one]; exact not_not.mpr ⟨N + 1, by ring⟩)
    have hmin : tieOscillationOrbit.normMargin (2 * (N + 1) + 1) 0 =
        tieOscillationOrbit.minNormMargin (2 * (N + 1) + 1) := by
      rw [tieOscillationOrbit.normMargin_eq_minNormMargin_iff]
      intro j
      rcases fin_tie_cases j with rfl | rfl | rfl <;> linarith
    rw [OptimalAdaBoostOrbit.marginGap_def, hmin, sub_self]
  have h2 : tieOscillationOrbit.IsAsymptoticSupportVector 2 := by
    refine tieOscillationOrbit.isAsymptoticSupportVector_of_frequently_eq_zero ?_
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * (N + 1), by omega, ?_⟩
    have hlt := tieOscillationOrbit_minMargin_even (t := 2 * (N + 1)) (by omega) ⟨N + 1, by ring⟩
    have hmin : tieOscillationOrbit.normMargin (2 * (N + 1)) 2 =
        tieOscillationOrbit.minNormMargin (2 * (N + 1)) := by
      rw [tieOscillationOrbit.normMargin_eq_minNormMargin_iff]
      intro j
      rcases fin_tie_cases j with rfl | rfl | rfl <;> linarith
    rw [OptimalAdaBoostOrbit.marginGap_def, hmin, sub_self]
  have hsub : ({0, 2} : Finset (Fin tieOscillationOrbit.numExamples)) ⊆
      tieOscillationOrbit.asymptoticSupportVectorIndices := by
    intro i hi
    rw [tieOscillationOrbit.mem_asymptoticSupportVectorIndices_iff]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h0
    · rw [Finset.mem_singleton.mp hi]
      exact h2
  have hcard : ({0, 2} : Finset (Fin tieOscillationOrbit.numExamples)).card ≤
      tieOscillationOrbit.asymptoticSupportVectorIndices.card := Finset.card_le_card hsub
  have hne02 : (0 : Fin tieOscillationOrbit.numExamples) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 2 at hv
    omega
  have h2card : ({0, 2} : Finset (Fin tieOscillationOrbit.numExamples)).card = 2 :=
    Finset.card_pair hne02
  exact ⟨h0, h2, by omega⟩

private lemma tieOscillationOrbit_margin_zero_add_two (t : ℕ) :
    tieOscillationOrbit.margin t 0 + tieOscillationOrbit.margin t 2 = 0 := by
  rw [tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff,
    tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  erw [tieOscillationOrbit_mistakeSign_eq k 0, tieOscillationOrbit_mistakeSign_eq k 2]
  split_ifs <;> norm_num [mistakeSign_def]

lemma tieOscillationOrbit_normMargin_one (t : ℕ) :
    tieOscillationOrbit.normMargin t 1 = 1 := by
  have hmar : tieOscillationOrbit.margin t 1 = tieOscillationOrbit.normConst t := by
    rw [tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff,
      OptimalAdaBoostOrbit.normConst_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    erw [tieOscillationOrbit_mistakeSign_eq k 1]
    have h1 : (if Even k then mistakeSign (fun _ ↦ true) ![true, true, false] id 1
        else mistakeSign (fun _ ↦ true) ![false, true, true] id 1) = 1 := by
      split_ifs <;> norm_num [mistakeSign_def]
    rw [h1, one_mul]
  rw [OptimalAdaBoostOrbit.normMargin_def, hmar,
    div_self (tieOscillationOrbit.normConst_pos t).ne']

/-- Exact asymptotic support-vector index set $I(V_\infty) = \{0, 2\}$ for
`tieOscillationOrbit`. -/
theorem tieOscillationOrbit_asymptoticSupportVectorIndices_eq :
    tieOscillationOrbit.asymptoticSupportVectorIndices = {0, 2} := by
  have hnot1 : ¬ tieOscillationOrbit.IsAsymptoticSupportVector 1 := by
    rw [tieOscillationOrbit.isAsymptoticSupportVector_iff_frequently_lt]
    push Not
    refine ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun t ↦ ?_⟩
    have hmin_le : tieOscillationOrbit.minNormMargin t ≤ 0 := by
      have h02 : tieOscillationOrbit.normMargin t 0 + tieOscillationOrbit.normMargin t 2 = 0 := by
        rw [OptimalAdaBoostOrbit.normMargin_def, OptimalAdaBoostOrbit.normMargin_def, ← add_div,
          tieOscillationOrbit_margin_zero_add_two t, zero_div]
      have hle : tieOscillationOrbit.normMargin t 0 ≤ 0 ∨
          tieOscillationOrbit.normMargin t 2 ≤ 0 := by
        by_contra! hpos
        linarith [hpos.1, hpos.2]
      rcases hle with h | h
      · exact (tieOscillationOrbit.minNormMargin_le t 0).trans h
      · exact (tieOscillationOrbit.minNormMargin_le t 2).trans h
    rw [OptimalAdaBoostOrbit.marginGap_def, tieOscillationOrbit_normMargin_one t]
    linarith
  ext i
  rw [tieOscillationOrbit.mem_asymptoticSupportVectorIndices_iff,
    Finset.mem_insert, Finset.mem_singleton]
  rcases fin_tie_cases i with rfl | rfl | rfl
  · simp [tieOscillationOrbit_asymptoticSupportVectors.1]
  · have h10 : (1 : Fin tieOscillationOrbit.numExamples) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; change (1 : ℕ) = 0 at hv; omega
    have h12 : (1 : Fin tieOscillationOrbit.numExamples) ≠ 2 := by
      intro h; have hv := congrArg Fin.val h; change (1 : ℕ) = 2 at hv; omega
    simp [hnot1, h10, h12]
  · simp [tieOscillationOrbit_asymptoticSupportVectors.2.1]

private lemma tieOscillationOrbit_posCoeffSum_even (m : ℕ) :
    tieOscillationOrbit.posCoeffSum (2 * m) 0 =
      (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero =>
    rw [mul_zero, OptimalAdaBoostOrbit.posCoeffSum_def, Finset.sum_range_one]
    have hms : tieOscillationOrbit.mistakeSign 0 0 = 1 := by
      erw [tieOscillationOrbit_mistakeSign_eq 0 0]
      norm_num [mistakeSign_def]
    rw [hms]
    simp only [↓reduceIte, tieOscillationOrbit_learningCoeff 0]
    norm_num
  | succ m ih =>
    have heq : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [heq, OptimalAdaBoostOrbit.posCoeffSum_def, Finset.sum_range_succ, Finset.sum_range_succ,
      ← OptimalAdaBoostOrbit.posCoeffSum_def, ih]
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr ⟨m, by ring⟩
    have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    have hms1 : tieOscillationOrbit.mistakeSign (2 * m + 1) 0 = -1 := by
      erw [tieOscillationOrbit_mistakeSign_eq (2 * m + 1) 0]
      simp [hodd, mistakeSign_def]
    have hms2 : tieOscillationOrbit.mistakeSign (2 * m + 2) 0 = 1 := by
      erw [tieOscillationOrbit_mistakeSign_eq (2 * m + 2) 0]
      simp [hev, mistakeSign_def]
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rw [hms1, hms2]
    simp only [hne1, ↓reduceIte, add_zero, tieOscillationOrbit_learningCoeff (2 * m + 2)]
    have hne0 : 2 * m + 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    have h1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) < (((2 * m + 2 : ℕ) : ℝ) + 2) / ((2 * m + 2 : ℕ) : ℝ) := by positivity
    rw [← mul_add, ← Real.log_mul h1.ne' h2.ne']
    congr 2
    push_cast
    field_simp

/-- Counterexample to unnormalized Proposition 5 (`main.tex:380`): $\beta^+_{t,0}$ diverges to
$+\infty$ on `tieOscillationOrbit`. -/
theorem tieOscillationOrbit_tendsto_posCoeffSum :
    Tendsto (fun t ↦ tieOscillationOrbit.posCoeffSum t 0) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * Real.log (2 * ((m : ℝ) + 1))) atTop atTop := by
    refine Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp ?_)
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases tendsto_atTop_atTop.mp hlim b with ⟨M, hM⟩
  refine ⟨2 * M, fun t ht ↦ ?_⟩
  have hle_even : tieOscillationOrbit.posCoeffSum (2 * M) 0 ≤
      tieOscillationOrbit.posCoeffSum t 0 := by
    rw [OptimalAdaBoostOrbit.posCoeffSum_def, OptimalAdaBoostOrbit.posCoeffSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ ↦ ?_
    split_ifs <;> [exact tieOscillationOrbit.learningCoeff_nonneg k; exact le_rfl]
  rw [tieOscillationOrbit_posCoeffSum_even M] at hle_even
  exact le_trans (hM M le_rfl) hle_even

/-! ### 2. Bounded-$A_t$ singleton-support-vector orbit (`n = 8`) -/

/-- First hypothesis in `finiteNormConstOrbit`. -/
def finHyp₀ : Fin 8 → Bool :=
  ![true, true, true, false, true, true, false, false]

/-- Second hypothesis in `finiteNormConstOrbit`. -/
def finHyp₁ : Fin 8 → Bool :=
  ![true, true, true, false, false, false, true, true]

/-- Selected hypothesis at iteration `t` of `finiteNormConstOrbit`. -/
def finSel : ℕ → Fin 8 → Bool
  | 0 => finHyp₀
  | m + 1 => if Even m then finHyp₁ else finHyp₀

/-- Auxiliary parameter sequence `(r_m, s_m)` for `finiteNormConstOrbit`. -/
noncomputable def finRS : ℕ → ℝ × ℝ
  | 0 => (4 / 15, 1 / 15)
  | m + 1 =>
      let r := (finRS m).1
      let s := (finRS m).2
      (r * s / (1 - r ^ 2), s / (1 - r ^ 2))

private lemma finRS_props (m : ℕ) :
    0 < (finRS m).1 ∧ 0 < (finRS m).2 ∧
      (finRS m).1 ≤ (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ m ∧
      (finRS m).2 + (finRS m).1 / 2 ≤ 1 / 5 := by
  induction m with
  | zero =>
    norm_num [finRS]
  | succ m ih =>
    rcases ih with ⟨hr, hs, hrm, hrs⟩
    have hr_lt : (finRS m).1 < 2 / 5 := by linarith
    have hden : 0 < 1 - (finRS m).1 ^ 2 := by nlinarith
    have hden_gt : (21 / 25 : ℝ) < 1 - (finRS m).1 ^ 2 := by nlinarith
    dsimp [finRS]
    refine ⟨div_pos (mul_pos hr hs) hden, div_pos hs hden, ?_, ?_⟩
    · have hs_le : (finRS m).2 / (1 - (finRS m).1 ^ 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ hden]
        nlinarith
      calc
        (finRS m).1 * (finRS m).2 / (1 - (finRS m).1 ^ 2)
            = (finRS m).1 * ((finRS m).2 / (1 - (finRS m).1 ^ 2)) := by ring
        _ ≤ ((4 / 15 : ℝ) * (1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) :=
            mul_le_mul hrm hs_le (div_nonneg hs.le hden.le) (by positivity)
        _ = (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) := by
            rw [pow_succ]
            ring
    · have hnum : (finRS m).2 + (finRS m).1 * (finRS m).2 / 2 ≤
          (1 / 5 : ℝ) * (1 - (finRS m).1 ^ 2) := by
        nlinarith
      calc
        (finRS m).2 / (1 - (finRS m).1 ^ 2) +
            (finRS m).1 * (finRS m).2 / (1 - (finRS m).1 ^ 2) / 2
            = ((finRS m).2 + (finRS m).1 * (finRS m).2 / 2) / (1 - (finRS m).1 ^ 2) := by ring
        _ ≤ ((1 / 5 : ℝ) * (1 - (finRS m).1 ^ 2)) / (1 - (finRS m).1 ^ 2) :=
            div_le_div_of_nonneg_right hnum hden.le
        _ = 1 / 5 := by field_simp [hden.ne']

/-- Closed-form sample weights at iteration `t` of `finiteNormConstOrbit`. -/
noncomputable def finWeight : ℕ → Fin 8 → ℝ
  | 0, _ => 1 / 8
  | m + 1, i =>
      let r := (finRS m).1
      let s := (finRS m).2
      let σ : ℝ := if Even m then 1 else -1
      match i with
      | 0 | 1 | 2 => (1 - s + r) / 12
      | 3 => (1 - s - r) / 4
      | 4 | 5 => (1 + s - σ * r) / 8
      | 6 | 7 => (1 + s + σ * r) / 8

private lemma mistakeSign_finHyp₀ (i : Fin 8) :
    mistakeSign (fun _ ↦ true) finHyp₀ id i =
      match i with
      | 0 | 1 | 2 | 4 | 5 => 1
      | 3 | 6 | 7 => -1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private lemma mistakeSign_finHyp₁ (i : Fin 8) :
    mistakeSign (fun _ ↦ true) finHyp₁ id i =
      match i with
      | 0 | 1 | 2 | 6 | 7 => 1
      | 3 | 4 | 5 => -1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private lemma finWeight_sum (t : ℕ) : ∑ i : Fin 8, finWeight t i = 1 := by
  rw [Fin.sum_univ_eight]
  rcases t with _ | m
  · norm_num [finWeight]
  · dsimp [finWeight]
    ring

private lemma finWeight_edge_hyp₀ (t : ℕ) :
    (∑ i : Fin 8, finWeight t i * mistakeSign (fun _ ↦ true) finHyp₀ id i) =
      match t with
      | 0 => 1 / 4
      | m + 1 => if Even m then 0 else (finRS m).1 := by
  rw [Fin.sum_univ_eight]
  simp_rw [mistakeSign_finHyp₀]
  rcases t with _ | m
  · norm_num [finWeight]
  · dsimp [finWeight]
    split_ifs <;> ring

private lemma finWeight_edge_hyp₁ (t : ℕ) :
    (∑ i : Fin 8, finWeight t i * mistakeSign (fun _ ↦ true) finHyp₁ id i) =
      match t with
      | 0 => 1 / 4
      | m + 1 => if Even m then (finRS m).1 else 0 := by
  rw [Fin.sum_univ_eight]
  simp_rw [mistakeSign_finHyp₁]
  rcases t with _ | m
  · norm_num [finWeight]
  · dsimp [finWeight]
    split_ifs <;> ring

private lemma finWeight_edge_sel (t : ℕ) :
    (∑ i : Fin 8, finWeight t i * mistakeSign (fun _ ↦ true) (finSel t) id i) =
      match t with
      | 0 => 1 / 4
      | m + 1 => (finRS m).1 := by
  rcases t with _ | m
  · simpa [finSel] using finWeight_edge_hyp₀ 0
  · dsimp [finSel]
    split_ifs with hev
    · simpa [hev] using finWeight_edge_hyp₁ (m + 1)
    · simpa [hev] using finWeight_edge_hyp₀ (m + 1)

private lemma finWeight_step (t : ℕ) (i : Fin 8) :
    finWeight (t + 1) i =
      finWeight t i / (1 + mistakeSign (fun _ ↦ true) (finSel t) id i *
        ∑ j : Fin 8, finWeight t j * mistakeSign (fun _ ↦ true) (finSel t) id j) := by
  rw [finWeight_edge_sel t]
  rcases t with _ | m
  · have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [finSel, mistakeSign_finHyp₀]
    fin_cases i <;> norm_num [finWeight, finRS, hev0]
  · rcases finRS_props m with ⟨hr, _, hrm, _⟩
    have hpow : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr1 : (finRS m).1 < 1 := by linarith
    have h1mr : 1 - (finRS m).1 ≠ 0 := by linarith
    have h1mr' : 1 + (-1 : ℝ) * (finRS m).1 ≠ 0 := by linarith
    have h1pr : 1 + (finRS m).1 ≠ 0 := by linarith
    have h1pr' : 1 + (1 : ℝ) * (finRS m).1 ≠ 0 := by linarith
    have h1mr2 : 1 - (finRS m).1 ^ 2 ≠ 0 := by nlinarith
    have heq1 : 1 + (-1 : ℝ) * (finRS m).1 = 1 - (finRS m).1 := by ring
    have heq2 : 1 + (1 : ℝ) * (finRS m).1 = 1 + (finRS m).1 := by ring
    have hpar : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
    dsimp [finSel]
    split_ifs with hev
    · have not_hev1 : ¬ Even (m + 1) := fun h ↦ hpar.mp h hev
      have hif1 : (if Even m then (1 : ℝ) else -1) = 1 := by simp [hev]
      have hif2 : (if Even (m + 1) then (1 : ℝ) else -1) = -1 := by simp [not_hev1]
      rw [mistakeSign_finHyp₁]
      fin_cases i <;>
        · dsimp [finWeight, finRS]
          try rw [hif1]
          try rw [hif2]
          try rw [heq1]
          try rw [heq2]
          field_simp [h1mr, h1mr', h1pr, h1pr', h1mr2]
          ring
    · have hev1 : Even (m + 1) := hpar.mpr hev
      have hif1 : (if Even m then (1 : ℝ) else -1) = -1 := by simp [hev]
      have hif2 : (if Even (m + 1) then (1 : ℝ) else -1) = 1 := by simp [hev1]
      rw [mistakeSign_finHyp₀]
      fin_cases i <;>
        · dsimp [finWeight, finRS]
          try rw [hif1]
          try rw [hif2]
          try rw [heq1]
          try rw [heq2]
          field_simp [h1mr, h1mr', h1pr, h1pr', h1mr2]
          ring

/-- Eight-example Optimal AdaBoost orbit with injective features where $A_t < 1$ for all
$t \in \mathbb{N}$ (`BddAbove`), leaving index $3$ as the unique support vector and unique
asymptotic support vector ($|I(V_\infty)| = 1$). -/
noncomputable def finiteNormConstOrbit : OptimalAdaBoostOrbit (Fin 8) :=
  OptimalAdaBoostOrbit.ofRationalUpdate 8 (by decide) id (fun _ ↦ true)
    {finHyp₀, finHyp₁} finSel finWeight
    (fun _ ↦ by norm_num [finWeight])
    (fun t ↦ by exact finWeight_sum t)
    (fun t ↦ by
      rcases t with _ | m
      · simp [finSel]
      · dsimp [finSel]
        split_ifs <;> simp)
    (fun t h hh ↦ by
      rw [finWeight_edge_sel t]
      rcases t with _ | m
      · rcases hh with rfl | rfl
        · rw [finWeight_edge_hyp₀ 0]
        · rw [finWeight_edge_hyp₁ 0]
      · have hr := (finRS_props m).1.le
        rcases hh with rfl | rfl
        · rw [finWeight_edge_hyp₀ (m + 1)]
          dsimp
          split_ifs <;> [exact hr; exact le_rfl]
        · rw [finWeight_edge_hyp₁ (m + 1)]
          dsimp
          split_ifs <;> [exact le_rfl; exact hr])
    (fun t ↦ by
      rw [finWeight_edge_sel t]
      rcases t with _ | m
      · norm_num
      · exact (finRS_props m).1)
    (fun t ↦ by
      rw [finWeight_edge_sel t]
      rcases t with _ | m
      · norm_num
      · have hrm := (finRS_props m).2.2.1
        have hpow : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith)
    (fun t i ↦ by exact finWeight_step t i)

private lemma finiteNormConstOrbit_weight (t : ℕ) (i : Fin 8) :
    finiteNormConstOrbit.weight t i = finWeight t i :=
  OptimalAdaBoostOrbit.weight_ofRationalUpdate t i

lemma finiteNormConstOrbit_edge (t : ℕ) :
    finiteNormConstOrbit.edge t = match t with
      | 0 => 1 / 4
      | m + 1 => (finRS m).1 := by
  rw [finiteNormConstOrbit, OptimalAdaBoostOrbit.edge_ofRationalUpdate t]
  exact finWeight_edge_sel t

private lemma learningCoeff_le_div_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) ≤ r / (1 - r) := by
  have hlog : Real.log ((1 + r) / (1 - r)) ≤ (1 + r) / (1 - r) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have heq : (1 / 2 : ℝ) * ((1 + r) / (1 - r) - 1) = r / (1 - r) := by
    field_simp [sub_ne_zero.mpr hr1.ne']
    ring
  linarith

/-- Uniform bound $A_t < 1$ (`BddAbove`) on `finiteNormConstOrbit` (`main.tex:325`). -/
theorem finiteNormConstOrbit_normConst_lt_one (t : ℕ) :
    finiteNormConstOrbit.normConst t < 1 := by
  have hbound : ∀ t : ℕ, finiteNormConstOrbit.normConst t ≤
      (1 / 3 : ℝ) + (16 / 33 : ℝ) * (1 - (1 / 4 : ℝ) ^ t) := by
    intro t
    induction t with
    | zero =>
      rw [OptimalAdaBoostOrbit.normConst_zero, OptimalAdaBoostOrbit.learningCoeff_def,
        finiteNormConstOrbit_edge 0]
      have hle := learningCoeff_le_div_one_sub (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      linarith
    | succ t ih =>
      rw [OptimalAdaBoostOrbit.normConst_succ, OptimalAdaBoostOrbit.learningCoeff_def,
        finiteNormConstOrbit_edge (t + 1)]
      rcases finRS_props t with ⟨hr, _, hrt, _⟩
      have hpow : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hr415 : (finRS t).1 ≤ 4 / 15 := by linarith
      have hr1 : (finRS t).1 < 1 := by linarith
      have h1 : (finRS t).1 / (1 - (finRS t).1) ≤ (4 / 11 : ℝ) * (1 / 4 : ℝ) ^ t := by
        rw [div_le_iff₀ (by linarith)]
        calc
          (finRS t).1 ≤ (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ t := hrt
          _ = ((4 / 11 : ℝ) * (1 / 4 : ℝ) ^ t) * (11 / 15 : ℝ) := by ring
          _ ≤ ((4 / 11 : ℝ) * (1 / 4 : ℝ) ^ t) * (1 - (finRS t).1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hle := learningCoeff_le_div_one_sub hr hr1
      calc
        finiteNormConstOrbit.normConst t +
            (1 / 2 : ℝ) * Real.log ((1 + (finRS t).1) / (1 - (finRS t).1))
            ≤ ((1 / 3 : ℝ) + (16 / 33 : ℝ) * (1 - (1 / 4 : ℝ) ^ t)) +
                (4 / 11 : ℝ) * (1 / 4 : ℝ) ^ t := by linarith
        _ = (1 / 3 : ℝ) + (16 / 33 : ℝ) * (1 - (1 / 4 : ℝ) ^ (t + 1)) := by
            rw [pow_succ]
            ring
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ t := by positivity
  linarith [hbound t]

lemma finiteNormConstOrbit_bddAbove :
    BddAbove (Set.range finiteNormConstOrbit.normConst) :=
  ⟨1, fun _ ⟨t, ht⟩ ↦ ht ▸ (finiteNormConstOrbit_normConst_lt_one t).le⟩

lemma finiteNormConstOrbit_weight_three_ge (t : ℕ) :
    (1 / 6 : ℝ) ≤ finiteNormConstOrbit.weight (t + 1) 3 := by
  erw [finiteNormConstOrbit_weight (t + 1) 3]
  rcases finRS_props t with ⟨hr, hs, hrt, hrs⟩
  have hpow : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr415 : (finRS t).1 ≤ 4 / 15 := by linarith
  dsimp [finWeight]
  linarith

private lemma fin_fin8_cases (j : Fin finiteNormConstOrbit.numExamples) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  have hlt : j.1 < 8 := j.isLt
  rcases j with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Sharpness of $A_t \to \infty$ in Theorem 1 (`main.tex:392`): on `finiteNormConstOrbit`,
$I(V) = I(V_\infty) = \{3\}$ and $V = V_\infty = \{3\}$, both of cardinality $1$. -/
theorem finiteNormConstOrbit_supportVectorIndices :
    finiteNormConstOrbit.supportVectorIndices = {3} ∧
      finiteNormConstOrbit.asymptoticSupportVectorIndices = {3} ∧
      finiteNormConstOrbit.supportVectors.ncard = 1 ∧
      finiteNormConstOrbit.asymptoticSupportVectors.ncard = 1 := by
  have hlt_w : ∀ t ≥ 1, ∀ j : Fin finiteNormConstOrbit.numExamples, j ≠ 3 →
      finiteNormConstOrbit.weight (t + 1) j < (19 / 120 : ℝ) ∧
        (22 / 120 : ℝ) < finiteNormConstOrbit.weight (t + 1) 3 := by
    intro t ht j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rcases finRS_props (m + 1) with ⟨hr, hs, hrm, hrs⟩
    have hpow : (1 / 4 : ℝ) ^ (m + 1) ≤ 1 / 4 := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hr15 : (finRS (m + 1)).1 ≤ 1 / 15 := by linarith
    have hw3 : (22 / 120 : ℝ) < finiteNormConstOrbit.weight (m + 2) 3 := by
      erw [finiteNormConstOrbit_weight (m + 2) 3]
      dsimp [finWeight]
      linarith
    refine ⟨?_, hw3⟩
    rcases fin_fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · erw [finiteNormConstOrbit_weight (m + 2) 0]; dsimp [finWeight]; linarith
    · erw [finiteNormConstOrbit_weight (m + 2) 1]; dsimp [finWeight]; linarith
    · erw [finiteNormConstOrbit_weight (m + 2) 2]; dsimp [finWeight]; linarith
    · exact False.elim (hj rfl)
    · erw [finiteNormConstOrbit_weight (m + 2) 4]; dsimp [finWeight]; split_ifs <;> linarith
    · erw [finiteNormConstOrbit_weight (m + 2) 5]; dsimp [finWeight]; split_ifs <;> linarith
    · erw [finiteNormConstOrbit_weight (m + 2) 6]; dsimp [finWeight]; split_ifs <;> linarith
    · erw [finiteNormConstOrbit_weight (m + 2) 7]; dsimp [finWeight]; split_ifs <;> linarith
  have his3 : finiteNormConstOrbit.IsSupportVector 3 := by
    refine ⟨1, fun t ht ↦ ?_⟩
    rw [finiteNormConstOrbit.normMargin_eq_minNormMargin_iff]
    intro j
    by_cases hj : j = 3
    · subst hj; exact le_rfl
    · rcases hlt_w t ht j hj with ⟨h1, h2⟩
      exact (finiteNormConstOrbit.normMargin_lt_normMargin_iff_weight_lt t 3 j).mpr
        (by linarith) |>.le
  have hnot_asv : ∀ j : Fin finiteNormConstOrbit.numExamples, j ≠ 3 →
      ¬ finiteNormConstOrbit.IsAsymptoticSupportVector j := by
    intro j hj hasv
    rw [finiteNormConstOrbit.isAsymptoticSupportVector_iff_frequently_lt] at hasv
    have hlog_pos : 0 < Real.log (22 / 19) := Real.log_pos (by norm_num)
    rcases (Filter.frequently_atTop.mp (hasv (Real.log (22 / 19)) hlog_pos)) 1 with
      ⟨t, ht1, hgap⟩
    rcases hlt_w t ht1 j hj with ⟨hwj, hw3⟩
    have hwj_pos : 0 < finiteNormConstOrbit.weight (t + 1) j :=
      finiteNormConstOrbit.weight_pos (t + 1) j
    have hratio : (22 / 19 : ℝ) ≤
        finiteNormConstOrbit.weight (t + 1) 3 / finiteNormConstOrbit.weight (t + 1) j := by
      rw [le_div_iff₀ hwj_pos]
      nlinarith
    have hmar : Real.log (22 / 19) ≤
        finiteNormConstOrbit.margin t j - finiteNormConstOrbit.margin t 3 := by
      have hexp := finiteNormConstOrbit.weight_succ_div_weight_succ t j 3
      calc
        Real.log (22 / 19)
            ≤ Real.log (finiteNormConstOrbit.weight (t + 1) 3 /
                finiteNormConstOrbit.weight (t + 1) j) := Real.log_le_log (by norm_num) hratio
        _ = finiteNormConstOrbit.margin t j - finiteNormConstOrbit.margin t 3 := by
              rw [hexp, Real.log_exp]
    have hA1 : finiteNormConstOrbit.normConst t < 1 :=
      finiteNormConstOrbit_normConst_lt_one t
    have hA0 : 0 < finiteNormConstOrbit.normConst t :=
      finiteNormConstOrbit.normConst_pos t
    have hmin3 : finiteNormConstOrbit.minNormMargin t = finiteNormConstOrbit.normMargin t 3 := by
      rw [eq_comm, finiteNormConstOrbit.normMargin_eq_minNormMargin_iff]
      intro k
      by_cases hk : k = 3
      · subst hk; exact le_rfl
      · rcases hlt_w t ht1 k hk with ⟨hk1, hk2⟩
        exact (finiteNormConstOrbit.normMargin_lt_normMargin_iff_weight_lt t 3 k).mpr
          (by linarith) |>.le
    have hnorm_ge : Real.log (22 / 19) ≤ finiteNormConstOrbit.marginGap t j := by
      rw [OptimalAdaBoostOrbit.marginGap_def, hmin3, OptimalAdaBoostOrbit.normMargin_def,
        OptimalAdaBoostOrbit.normMargin_def, ← sub_div, le_div_iff₀ hA0]
      nlinarith
    linarith
  have hasv_eq : finiteNormConstOrbit.asymptoticSupportVectorIndices = {3} := by
    ext j
    rw [finiteNormConstOrbit.mem_asymptoticSupportVectorIndices_iff, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      exact hnot_asv j hne hj
    · rintro rfl
      exact finiteNormConstOrbit.isAsymptoticSupportVector_of_isSupportVector his3
  have hsv_eq : finiteNormConstOrbit.supportVectorIndices = {3} := by
    refine Finset.Subset.antisymm ?_ ?_
    · exact hasv_eq ▸
        finiteNormConstOrbit.supportVectorIndices_subset_asymptoticSupportVectorIndices
    · intro j hj
      rw [Finset.mem_singleton.mp hj, finiteNormConstOrbit.mem_supportVectorIndices_iff]
      exact his3
  have hsv_set : finiteNormConstOrbit.supportVectors = {3} := by
    ext x
    simp only [OptimalAdaBoostOrbit.mem_supportVectors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi3 : i = 3 := Finset.mem_singleton.mp (hsv_eq ▸
        (finiteNormConstOrbit.mem_supportVectorIndices_iff i).mpr hi)
      exact Fin.ext (congrArg Fin.val hi3)
    · rintro rfl
      exact ⟨3, his3, rfl⟩
  have hasv_set : finiteNormConstOrbit.asymptoticSupportVectors = {3} := by
    ext x
    simp only [OptimalAdaBoostOrbit.mem_asymptoticSupportVectors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi3 : i = 3 := Finset.mem_singleton.mp (hasv_eq ▸
        (finiteNormConstOrbit.mem_asymptoticSupportVectorIndices_iff i).mpr hi)
      exact Fin.ext (congrArg Fin.val hi3)
    · rintro rfl
      exact ⟨3, finiteNormConstOrbit.isAsymptoticSupportVector_of_isSupportVector his3, rfl⟩
  refine ⟨hsv_eq, hasv_eq, ?_, ?_⟩
  · rw [hsv_set, Set.ncard_singleton]
  · rw [hasv_set, Set.ncard_singleton]

/-- Counterexample to Lemma 1 (`main.tex:256`) and Proposition 3 (`main.tex:277`) without
$A_t \to \infty$: on `finiteNormConstOrbit`, index $3$ is a support vector with
$\overline{\mathrm{mar}}_{t,3} = -1$, while both $-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$
and $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] -
(-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2))$ remain bounded away from zero. -/
theorem finiteNormConstOrbit_lemma1_prop3_counterexample :
    finiteNormConstOrbit.IsSupportVector 3 ∧
      (∀ t : ℕ, finiteNormConstOrbit.normMargin t 3 = -1) ∧
      (∀ t : ℕ, (1 / 2 : ℝ) * Real.log (16 / 15) ≤
        -(finiteNormConstOrbit.normConst t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1),
            (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2)) ∧
      ∃ c > 0, ∀ t : ℕ,
        finiteNormConstOrbit.expectedNormMargin t ≤
          -(finiteNormConstOrbit.normConst t)⁻¹ *
            ∑ k ∈ Finset.range (t + 1),
              (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) - c := by
  have his3 : finiteNormConstOrbit.IsSupportVector 3 :=
    (finiteNormConstOrbit.mem_supportVectorIndices_iff 3).mp
      (finiteNormConstOrbit_supportVectorIndices.1 ▸ Finset.mem_singleton_self 3)
  have hmar3 : ∀ t : ℕ, finiteNormConstOrbit.normMargin t 3 = -1 := by
    intro t
    have hms : ∀ k : ℕ, finiteNormConstOrbit.mistakeSign k 3 = -1 := by
      intro k
      change mistakeSign (fun _ ↦ true) (finSel k) id 3 = -1
      rcases k with _ | m
      · norm_num [mistakeSign_def, finSel, finHyp₀]
      · dsimp [finSel]
        split_ifs <;> norm_num [mistakeSign_def, finHyp₀, finHyp₁]
    rw [OptimalAdaBoostOrbit.normMargin_def,
      finiteNormConstOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff t 3]
    simp_rw [hms, neg_one_mul, Finset.sum_neg_distrib, ← OptimalAdaBoostOrbit.normConst_def]
    rw [neg_div, div_self (finiteNormConstOrbit.normConst_pos t).ne']
  have hkl_ge : ∀ t : ℕ, (1 / 2 : ℝ) * Real.log (16 / 15) ≤
      -(finiteNormConstOrbit.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) := by
    intro t
    have hsum_le : ∑ k ∈ Finset.range (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) ≤
        (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge 0 ^ 2) := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos t), Finset.sum_range_one]
      have hnonpos : ∑ k ∈ Finset.Ico 1 (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) ≤ 0 := by
        refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
        exact Real.log_nonpos (finiteNormConstOrbit.one_sub_edge_sq_pos k).le
          (sub_le_self 1 (sq_nonneg _))
      linarith
    have h0 : -(1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge 0 ^ 2) =
        (1 / 2 : ℝ) * Real.log (16 / 15) := by
      rw [finiteNormConstOrbit_edge 0]
      have hinv : (1 - (1 / 4 : ℝ) ^ 2)⁻¹ = 16 / 15 := by norm_num
      rw [neg_mul, ← mul_neg, ← Real.log_inv, hinv]
    have hA0 : 0 < finiteNormConstOrbit.normConst t := finiteNormConstOrbit.normConst_pos t
    have hA1 : finiteNormConstOrbit.normConst t < 1 := finiteNormConstOrbit_normConst_lt_one t
    have hneg_ge : (1 / 2 : ℝ) * Real.log (16 / 15) ≤
        -∑ k ∈ Finset.range (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) := by
      linarith
    calc
      (1 / 2 : ℝ) * Real.log (16 / 15)
          ≤ -∑ k ∈ Finset.range (t + 1),
              (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) := hneg_ge
      _ ≤ (finiteNormConstOrbit.normConst t)⁻¹ * (-∑ k ∈ Finset.range (t + 1),
            (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2)) :=
          le_mul_of_one_le_left (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 16 / 15)])
            (one_le_inv₀ hA0 |>.mpr hA1.le)
      _ = -(finiteNormConstOrbit.normConst t)⁻¹ * ∑ k ∈ Finset.range (t + 1),
            (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) := by ring
  let q : Fin finiteNormConstOrbit.numExamples → ℝ := fun i ↦ if i = 3 then 1 / 6 else 5 / 42
  have hq_sum : ∑ i : Fin finiteNormConstOrbit.numExamples, q i = 1 := by
    change ∑ i : Fin 8, (fun i : Fin 8 ↦ if i = 3 then (1 / 6 : ℝ) else 5 / 42) i = 1
    rw [Fin.sum_univ_eight]
    norm_num
  have hlog_id : (1 / 6 : ℝ) * Real.log 6 + (5 / 6 : ℝ) * Real.log (42 / 5) =
      Real.log 8 - ((1 / 6 : ℝ) * Real.log (4 / 3) + (5 / 6 : ℝ) * Real.log (20 / 21)) := by
    have h1 : (6 : ℝ) * (4 / 3 : ℝ) = 8 := by norm_num
    have h2 : (42 / 5 : ℝ) * (20 / 21 : ℝ) = 8 := by norm_num
    have hl1 : Real.log 8 = Real.log 6 + Real.log (4 / 3) := by
      rw [← h1, Real.log_mul (by norm_num) (by norm_num)]
    have hl2 : Real.log 8 = Real.log (42 / 5) + Real.log (20 / 21) := by
      rw [← h2, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hc_eq : (1 / 6 : ℝ) * Real.log (4 / 3) + (5 / 6 : ℝ) * Real.log (20 / 21) =
      (1 / 6 : ℝ) * Real.log (12800000 / 12252303) := by
    have h1 : (5 / 6 : ℝ) * Real.log (20 / 21) = (1 / 6 : ℝ) * Real.log ((20 / 21 : ℝ) ^ 5) := by
      rw [Real.log_pow]
      ring
    rw [h1, ← mul_add, ← Real.log_mul (by norm_num) (by positivity)]
    congr 2
    norm_num
  have hc_pos : 0 < (1 / 6 : ℝ) * Real.log (12800000 / 12252303) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨his3, hmar3, hkl_ge, (1 / 6 : ℝ) * Real.log (12800000 / 12252303), hc_pos, fun t ↦ ?_⟩
  set w := finiteNormConstOrbit.weight (t + 1)
  have hkl_le : ∀ i : Fin finiteNormConstOrbit.numExamples,
      w i * Real.log (q i) - w i * Real.log (w i) ≤ q i - w i := by
    intro i
    have hwi : 0 < w i := finiteNormConstOrbit.weight_pos (t + 1) i
    have hqi : 0 < q i := by dsimp [q]; split_ifs <;> norm_num
    have hlog : Real.log (q i / w i) ≤ q i / w i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hqi hwi)
    rw [Real.log_div hqi.ne' hwi.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hwi.le
    have hEq1 : w i * (Real.log (q i) - Real.log (w i)) =
        w i * Real.log (q i) - w i * Real.log (w i) := by ring
    have hEq2 : w i * (q i / w i - 1) = q i - w i := by
      field_simp [hwi.ne']
    linarith
  have hent_le : finiteShannonEntropy w ≤
      -∑ i : Fin finiteNormConstOrbit.numExamples, w i * Real.log (q i) := by
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hkl_le i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq_sum,
      finiteNormConstOrbit.sum_weight_eq_one (t + 1), sub_self] at hsum_le
    dsimp [finiteShannonEntropy]
    linarith
  have hq_eval : -∑ i : Fin finiteNormConstOrbit.numExamples, w i * Real.log (q i) =
      w 3 * Real.log 6 + (1 - w 3) * Real.log (42 / 5) := by
    have hsum_not3 : ∑ i ∈ Finset.univ.erase 3, w i = 1 - w 3 := by
      have hadd :=
        Finset.add_sum_erase (Finset.univ : Finset (Fin finiteNormConstOrbit.numExamples))
          w (Finset.mem_univ 3)
      rw [finiteNormConstOrbit.sum_weight_eq_one (t + 1)] at hadd
      linarith
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin finiteNormConstOrbit.numExamples))
      (fun i ↦ w i * Real.log (q i)) (Finset.mem_univ 3)]
    have hterm3 : w 3 * Real.log (q 3) = -w 3 * Real.log 6 := by
      simp only [q, ↓reduceIte, one_div, Real.log_inv]
      ring
    have hterm_other : ∑ i ∈ Finset.univ.erase 3, w i * Real.log (q i) =
        -(1 - w 3) * Real.log (42 / 5) := by
      have hcongr : ∑ i ∈ Finset.univ.erase 3, w i * Real.log (q i) =
          ∑ i ∈ Finset.univ.erase 3, w i * (-Real.log (42 / 5)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ 3 := (Finset.mem_erase.mp hi).1
        simp only [q, hne, ↓reduceIte]
        have hinv : (5 / 42 : ℝ) = (42 / 5 : ℝ)⁻¹ := by norm_num
        rw [hinv, Real.log_inv]
      rw [hcongr, ← Finset.sum_mul, hsum_not3]
      ring
    rw [hterm3, hterm_other]
    ring
  have hw3_ge : (1 / 6 : ℝ) ≤ w 3 := finiteNormConstOrbit_weight_three_ge t
  have hlog75 : 0 ≤ Real.log (7 / 5) := Real.log_nonneg (by norm_num)
  have hq_upper : w 3 * Real.log 6 + (1 - w 3) * Real.log (42 / 5) ≤
      Real.log 8 - (1 / 6 : ℝ) * Real.log (12800000 / 12252303) := by
    have hdiff : Real.log 6 - Real.log (42 / 5) = -Real.log (7 / 5) := by
      have hdiv : (6 : ℝ) / (42 / 5 : ℝ) = (7 / 5 : ℝ)⁻¹ := by norm_num
      rw [← Real.log_div (by norm_num) (by norm_num), hdiv, Real.log_inv]
    have hident : w 3 * Real.log 6 + (1 - w 3) * Real.log (42 / 5) =
        ((1 / 6 : ℝ) * Real.log 6 + (5 / 6 : ℝ) * Real.log (42 / 5)) -
          (w 3 - 1 / 6) * Real.log (7 / 5) := by
      calc
        w 3 * Real.log 6 + (1 - w 3) * Real.log (42 / 5)
            = ((1 / 6 : ℝ) * Real.log 6 + (5 / 6 : ℝ) * Real.log (42 / 5)) +
                (w 3 - 1 / 6) * (Real.log 6 - Real.log (42 / 5)) := by ring
        _ = ((1 / 6 : ℝ) * Real.log 6 + (5 / 6 : ℝ) * Real.log (42 / 5)) -
              (w 3 - 1 / 6) * Real.log (7 / 5) := by rw [hdiff]; ring
    have hnonneg : 0 ≤ (w 3 - 1 / 6) * Real.log (7 / 5) :=
      mul_nonneg (by linarith) hlog75
    linarith
  have hent_id := finiteNormConstOrbit.finiteShannonEntropy_weight_succ t
  have hexp_le : finiteNormConstOrbit.expectedMargin t ≤
      -∑ k ∈ Finset.range (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) -
        (1 / 6 : ℝ) * Real.log (12800000 / 12252303) := by
    have hcard : (finiteNormConstOrbit.numExamples : ℝ) = 8 := by
      dsimp [finiteNormConstOrbit]
      rw [OptimalAdaBoostOrbit.numExamples_ofRationalUpdate]
      norm_num
    rw [hcard] at hent_id
    linarith
  have hA0 : 0 < finiteNormConstOrbit.normConst t := finiteNormConstOrbit.normConst_pos t
  have hA1 : finiteNormConstOrbit.normConst t < 1 := finiteNormConstOrbit_normConst_lt_one t
  rw [finiteNormConstOrbit.expectedNormMargin_eq_expectedMargin_div t, div_le_iff₀ hA0]
  have hrhs : (-(finiteNormConstOrbit.normConst t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) -
        (1 / 6 : ℝ) * Real.log (12800000 / 12252303)) * finiteNormConstOrbit.normConst t =
      -∑ k ∈ Finset.range (t + 1),
          (1 / 2 : ℝ) * Real.log (1 - finiteNormConstOrbit.edge k ^ 2) -
        (1 / 6 : ℝ) * Real.log (12800000 / 12252303) * finiteNormConstOrbit.normConst t := by
    field_simp [hA0.ne']
  have hcmul : (1 / 6 : ℝ) * Real.log (12800000 / 12252303) * finiteNormConstOrbit.normConst t ≤
      (1 / 6 : ℝ) * Real.log (12800000 / 12252303) :=
    mul_le_of_le_one_right hc_pos.le hA1.le
  linarith

/-! ### 3. Bounded fixed-lag-vanishing divergent sequence (`sin (log (t + 1))`) -/

private lemma sin_log_upper_visit (N : ℕ) :
    ∃ t ≥ N, (1 / 2 : ℝ) ≤ Real.sin (Real.log ((t : ℝ) + 1)) := by
  rcases tendsto_atTop_atTop.mp Real.tendsto_exp_atTop (max (N : ℝ) 4) with ⟨K, hK⟩
  set k : ℕ := Nat.ceil K + 1
  have hk_ge : K ≤ 2 * (k : ℝ) * Real.pi + Real.pi / 2 := by
    have hk1 : K ≤ (k : ℝ) := le_trans (Nat.le_ceil K) (by exact_mod_cast Nat.le_succ _)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  set θ : ℝ := 2 * (k : ℝ) * Real.pi + Real.pi / 2
  have hexp_ge : max (N : ℝ) 4 ≤ Real.exp θ := hK θ hk_ge
  have hexp_ge4 : 4 ≤ Real.exp θ := le_trans (le_max_right _ _) hexp_ge
  have hexp_geN : (N : ℝ) ≤ Real.exp θ := le_trans (le_max_left _ _) hexp_ge
  set t : ℕ := Nat.ceil (Real.exp θ)
  have ht_geN : N ≤ t := by
    exact_mod_cast le_trans hexp_geN (Nat.le_ceil (Real.exp θ))
  have ht_ge_exp : Real.exp θ ≤ (t : ℝ) := Nat.le_ceil (Real.exp θ)
  have ht_lt_exp : (t : ℝ) < Real.exp θ + 1 := Nat.ceil_lt_add_one (Real.exp_pos θ).le
  set δ : ℝ := Real.log ((t : ℝ) + 1) - θ
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    rw [sub_nonneg, ← Real.log_exp θ]
    exact Real.log_le_log (Real.exp_pos θ) (by linarith)
  have hδ_le : δ ≤ Real.pi / 3 := by
    have hlog_eq : δ = Real.log (((t : ℝ) + 1) / Real.exp θ) := by
      dsimp [δ]
      rw [Real.log_div (by positivity) (Real.exp_pos θ).ne', Real.log_exp]
    have hdiv_le : ((t : ℝ) + 1) / Real.exp θ ≤ 1 + 1 / 2 := by
      rw [div_le_iff₀ (Real.exp_pos θ)]
      linarith
    have hlog_le : δ ≤ 1 / 2 := by
      rw [hlog_eq]
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos (Real.exp_pos θ))
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hsin_eq : Real.sin (Real.log ((t : ℝ) + 1)) = Real.cos δ := by
    have harg : Real.log ((t : ℝ) + 1) = (δ + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
      dsimp [δ]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) hδ_le
  exact ⟨t, ht_geN, hsin_eq ▸ hcos_ge⟩

private lemma sin_log_lower_visit (N : ℕ) :
    ∃ t ≥ N, Real.sin (Real.log ((t : ℝ) + 1)) ≤ -(1 / 2 : ℝ) := by
  rcases tendsto_atTop_atTop.mp Real.tendsto_exp_atTop (max (N : ℝ) 4) with ⟨K, hK⟩
  set k : ℕ := Nat.ceil K + 1
  have hk_ge : K ≤ 2 * (k : ℝ) * Real.pi + 3 * Real.pi / 2 := by
    have hk1 : K ≤ (k : ℝ) := le_trans (Nat.le_ceil K) (by exact_mod_cast Nat.le_succ _)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  set ψ : ℝ := 2 * (k : ℝ) * Real.pi + 3 * Real.pi / 2
  have hexp_ge : max (N : ℝ) 4 ≤ Real.exp ψ := hK ψ hk_ge
  have hexp_ge4 : 4 ≤ Real.exp ψ := le_trans (le_max_right _ _) hexp_ge
  have hexp_geN : (N : ℝ) ≤ Real.exp ψ := le_trans (le_max_left _ _) hexp_ge
  set t : ℕ := Nat.ceil (Real.exp ψ)
  have ht_geN : N ≤ t := by
    exact_mod_cast le_trans hexp_geN (Nat.le_ceil (Real.exp ψ))
  have ht_ge_exp : Real.exp ψ ≤ (t : ℝ) := Nat.le_ceil (Real.exp ψ)
  have ht_lt_exp : (t : ℝ) < Real.exp ψ + 1 := Nat.ceil_lt_add_one (Real.exp_pos ψ).le
  set δ : ℝ := Real.log ((t : ℝ) + 1) - ψ
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    rw [sub_nonneg, ← Real.log_exp ψ]
    exact Real.log_le_log (Real.exp_pos ψ) (by linarith)
  have hδ_le : δ ≤ Real.pi / 3 := by
    have hlog_eq : δ = Real.log (((t : ℝ) + 1) / Real.exp ψ) := by
      dsimp [δ]
      rw [Real.log_div (by positivity) (Real.exp_pos ψ).ne', Real.log_exp]
    have hdiv_le : ((t : ℝ) + 1) / Real.exp ψ ≤ 1 + 1 / 2 := by
      rw [div_le_iff₀ (Real.exp_pos ψ)]
      linarith
    have hlog_le : δ ≤ 1 / 2 := by
      rw [hlog_eq]
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos (Real.exp_pos ψ))
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hsin_eq : Real.sin (Real.log ((t : ℝ) + 1)) = -Real.cos δ := by
    have harg : Real.log ((t : ℝ) + 1) =
        ((δ + Real.pi / 2) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      dsimp [δ]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) hδ_le
  exact ⟨t, ht_geN, by linarith⟩

/-- Counterexample to the real-analytic inference used in Lemma 2 (`main.tex:299–300`) and
Proposition 4 (`main.tex:375–376`): $f(t) = \sin(\log(t + 1))$ is bounded and satisfies
$\lim_{t \to \infty}(f(t) - f(t + l)) = 0$ for every fixed $l \in \mathbb{N}$, yet diverges. -/
theorem sinLogLagVanishingCounterexample :
    let f : ℕ → ℝ := fun t ↦ Real.sin (Real.log ((t : ℝ) + 1))
    (∀ t : ℕ, |f t| ≤ 1) ∧
      (∀ l : ℕ, Tendsto (fun t ↦ f t - f (t + l)) atTop (𝓝 0)) ∧
      (¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L)) := by
  intro f
  refine ⟨fun t ↦ Real.abs_sin_le_one _, fun l ↦ ?_, ?_⟩
  · have hbound : ∀ t : ℕ, |f t - f (t + l)| ≤ (l : ℝ) / ((t : ℝ) + 1) := by
      intro t
      have hlip :
          |Real.sin (Real.log ((t : ℝ) + 1)) - Real.sin (Real.log (((t + l : ℕ) : ℝ) + 1))| ≤
            |Real.log ((t : ℝ) + 1) - Real.log (((t + l : ℕ) : ℝ) + 1)| := by
        simpa [Real.dist_eq] using
          Real.lipschitzWith_sin.dist_le_mul (Real.log ((t : ℝ) + 1))
            (Real.log (((t + l : ℕ) : ℝ) + 1))
      have hle : (t : ℝ) + 1 ≤ ((t + l : ℕ) : ℝ) + 1 := by
        push_cast
        linarith
      have hlog_le : Real.log ((t : ℝ) + 1) ≤ Real.log (((t + l : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) hle
      have habs_log : |Real.log ((t : ℝ) + 1) - Real.log (((t + l : ℕ) : ℝ) + 1)| =
          Real.log ((((t + l : ℕ) : ℝ) + 1) / ((t : ℝ) + 1)) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hlog_le), neg_sub,
          Real.log_div (by positivity) (by positivity)]
      have hdiv_le : Real.log ((((t + l : ℕ) : ℝ) + 1) / ((t : ℝ) + 1)) ≤
          (l : ℝ) / ((t : ℝ) + 1) := by
        have hpos_num : (0 : ℝ) < ((t + l : ℕ) : ℝ) + 1 := by positivity
        have hpos_den : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos_num hpos_den)
        have h2 : ((((t + l : ℕ) : ℝ) + 1) / ((t : ℝ) + 1)) - 1 = (l : ℝ) / ((t : ℝ) + 1) := by
          push_cast
          field_simp [hpos_den.ne']
          ring
        linarith
      exact hlip.trans (habs_log ▸ hdiv_le)
    have hzero : Tendsto (fun t : ℕ ↦ (l : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzero_neg : Tendsto (fun t : ℕ ↦ -((l : ℝ) / ((t : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hzero.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero_neg hzero ?_ ?_
    · filter_upwards with t
      linarith [(abs_le.mp (hbound t)).1]
    · filter_upwards with t
      exact (abs_le.mp (hbound t)).2
  · rintro ⟨L, hL⟩
    have hev1 : ∀ᶠ t in atTop, f t < L + 1 / 4 :=
      hL.eventually (Iio_mem_nhds (by linarith))
    rcases eventually_atTop.mp hev1 with ⟨N₁, hN₁⟩
    obtain ⟨t₁, ht₁, hft₁⟩ := sin_log_upper_visit N₁
    have h1 : f t₁ < L + 1 / 4 := hN₁ t₁ ht₁
    have hev2 : ∀ᶠ t in atTop, L - 1 / 4 < f t :=
      hL.eventually (Ioi_mem_nhds (by linarith))
    rcases eventually_atTop.mp hev2 with ⟨N₂, hN₂⟩
    obtain ⟨t₂, ht₂, hft₂⟩ := sin_log_lower_visit N₂
    have h2 : L - 1 / 4 < f t₂ := hN₂ t₂ ht₂
    linarith

end Papers.arxiv_2210_07808
