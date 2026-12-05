module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# WAK Network Strong Converse Exponent: Core Definitions and Structural Identities

Base-$2$ information-theoretic quantities on finite alphabets, block codes for the
Wyner–Ahlswede–Körner (WAK) source coding network with encoded side information, the achievable
rate region $\mathcal{R}_{\mathrm{WAK}}$ and single-letter region $\mathcal{R}$, the optimal
strong converse exponent $G(R_1, R_2 \mid P_{XY})$, and Takeuchi–Watanabe's single-letter
characterization $F(R_1, R_2 \mid P_{XY})$.

## Main declarations

- `Papers.arxiv_2209_10275.totalVarDist`, `Papers.arxiv_2209_10275.klDivBase2`,
  `Papers.arxiv_2209_10275.jointEntropyBase2`, `Papers.arxiv_2209_10275.condEntropyBase2`,
  `Papers.arxiv_2209_10275.jointMutualInfoBase2`,
  `Papers.arxiv_2209_10275.condMutualInfoBase2`.
- `Papers.arxiv_2209_10275.WAKCode`, `Papers.arxiv_2209_10275.wakErrorProb`,
  `Papers.arxiv_2209_10275.wakCorrectProb`, `Papers.arxiv_2209_10275.IsWAKAchievable`,
  `Papers.arxiv_2209_10275.wakAchievableRegion`,
  `Papers.arxiv_2209_10275.IsMarkovChainUXY`,
  `Papers.arxiv_2209_10275.wakSingleLetterRegion`.
- `Papers.arxiv_2209_10275.wakExponentN`, `Papers.arxiv_2209_10275.wakExponent`,
  `Papers.arxiv_2209_10275.wakStrongConverseObj`,
  `Papers.arxiv_2209_10275.wakStrongConverseExp`,
  `Papers.arxiv_2209_10275.wakStrongConverseExpUnbounded`.
- `Papers.arxiv_2209_10275.klDiv_joint_condMarg_eq_add_condMutualInfo`,
  `Papers.arxiv_2209_10275.wakStrongConverseObj_nonneg`.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Sections II and III):
  - Section II-A (Notations): `totalVarDist`, `klDivBase2`, `jointEntropyBase2`,
    `condEntropyBase2`, `jointMutualInfoBase2`, `condMutualInfoBase2`.
  - Section II-B (WAK Network): `WAKCode`, `wakErrorProb`, `wakCorrectProb`,
    `IsWAKAchievable`, `wakAchievableRegion`, `IsMarkovChainUXY`, `wakSingleLetterRegion`,
    `wakExponentN`, `wakExponent`.
  - Section III (Eq. (3), Eq. (5), `main.tex:300–321`): `wakStrongConverseObj`,
    `wakStrongConverseExp`, `klDiv_joint_condMarg_eq_add_condMutualInfo`,
    `wakStrongConverseObj_nonneg`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Base-2 discrete information quantities and total variation distance -/

section InfoQuantities

private lemma toReal_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (b : β) :
    (P.map f b).toReal = ∑ a : α, if f a = b then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = f a
  · simp [h]
  · simp [h, eq_comm]

/-- Total variation distance $d_{\mathrm{var}}(P, Q) = \frac{1}{2} \sum_x |P(x) - Q(x)|$
between two probability mass functions on a finite alphabet. -/
def totalVarDist {X : Type*} [Fintype X] (P Q : PMF X) : ℝ :=
  (1 / 2 : ℝ) * pmfL1Dist P Q

/-- Definitional unfolding of `totalVarDist`. -/
lemma totalVarDist_def {X : Type*} [Fintype X] (P Q : PMF X) :
    totalVarDist P Q = (1 / 2 : ℝ) * pmfL1Dist P Q := rfl

/-- Total variation distance is symmetric. -/
theorem totalVarDist_comm {X : Type*} [Fintype X] (P Q : PMF X) :
    totalVarDist P Q = totalVarDist Q P := by
  rw [totalVarDist_def, totalVarDist_def, pmfL1Dist_comm]

/-- Total variation distance is nonnegative. -/
theorem totalVarDist_nonneg {X : Type*} [Fintype X] (P Q : PMF X) : 0 ≤ totalVarDist P Q :=
  mul_nonneg (by positivity) (pmfL1Dist_nonneg P Q)

/-- Total variation distance is bounded above by `1`. -/
theorem totalVarDist_le_one {X : Type*} [Fintype X] (P Q : PMF X) : totalVarDist P Q ≤ 1 := by
  rw [totalVarDist_def]
  linarith [pmfL1Dist_le_two P Q]

/-- Total variation distance satisfies the triangle inequality. -/
theorem totalVarDist_triangle {X : Type*} [Fintype X] (P Q R : PMF X) :
    totalVarDist P R ≤ totalVarDist P Q + totalVarDist Q R := by
  rw [totalVarDist_def, totalVarDist_def, totalVarDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pmfL1Dist_triangle P Q R) (by positivity)

/-- Base-$2$ Kullback–Leibler divergence $D(P \Vert Q) = \sum_{x} P(x) \log_2 \frac{P(x)}{Q(x)}$
in bits (with $0 \log_2(0 / q) = 0$). -/
def klDivBase2 {X : Type*} [Fintype X] (P Q : PMF X) : ℝ :=
  discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) / Real.log 2

/-- Definitional unfolding of `klDivBase2`. -/
lemma klDivBase2_def {X : Type*} [Fintype X] (P Q : PMF X) :
    klDivBase2 P Q =
      discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) / Real.log 2 := rfl

/-- Explicit sum representation of `klDivBase2`. -/
theorem klDivBase2_eq_sum {X : Type*} [Fintype X] (P Q : PMF X) :
    klDivBase2 P Q = ∑ x : X, (P x).toReal * Real.logb 2 ((P x).toReal / (Q x).toReal) := by
  rw [klDivBase2_def, discreteKLDiv_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by simp only [Real.logb]; ring

/-- Base-$2$ Kullback–Leibler divergence of a distribution relative to itself vanishes. -/
@[simp, grind =] theorem klDivBase2_self {X : Type*} [Fintype X] (P : PMF X) :
    klDivBase2 P P = 0 := by
  rw [klDivBase2_eq_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P x)) with hp0 | hp_pos
  · simp [← hp0]
  · rw [div_self hp_pos.ne', Real.logb_one, mul_zero]

/-- Base-$2$ Kullback–Leibler divergence is nonnegative whenever `P.support ⊆ Q.support`. -/
theorem klDivBase2_nonneg {X : Type*} [Fintype X] (P Q : PMF X)
    (hsupp : ∀ x : X, P x ≠ 0 → Q x ≠ 0) : 0 ≤ klDivBase2 P Q := by
  rw [klDivBase2_def]
  refine div_nonneg ?_ (Real.log_pos one_lt_two).le
  refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    P.sum_toReal_eq_one Q.sum_toReal_eq_one fun x hq0 ↦ ?_
  by_contra hp0
  have hp : P x ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hq : Q x = 0 := by
    rw [ENNReal.toReal_eq_zero_iff] at hq0
    exact hq0.resolve_right (PMF.apply_ne_top Q x)
  exact hsupp x hp hq

/-- Base-$2$ Shannon entropy $H(X)$ of a discrete distribution `P : PMF X`. -/
def jointEntropyBase2 {X : Type*} [Fintype X] (P : PMF X) : ℝ :=
  pmfEntropyBase 2 P

/-- Definitional unfolding of `jointEntropyBase2`. -/
lemma jointEntropyBase2_def {X : Type*} [Fintype X] (P : PMF X) :
    jointEntropyBase2 P = pmfEntropyBase 2 P := rfl

/-- Base-$2$ Shannon entropy is nonnegative. -/
theorem jointEntropyBase2_nonneg {X : Type*} [Fintype X] (P : PMF X) :
    0 ≤ jointEntropyBase2 P :=
  pmfEntropyBase_nonneg 2 P

/-- Base-$2$ Shannon entropy of a point mass vanishes. -/
@[simp, grind =] theorem jointEntropyBase2_pure {X : Type*} [Fintype X] (a : X) :
    jointEntropyBase2 (PMF.pure a) = 0 :=
  pmfEntropyBase_pure 2 a

/-- Base-$2$ Shannon entropy is bounded above by $\log_2 |X|$. -/
theorem jointEntropyBase2_le_logb_card {X : Type*} [Fintype X] (P : PMF X) :
    jointEntropyBase2 P ≤ Real.logb 2 (Fintype.card X) := by
  rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card P)
    (Real.log_pos one_lt_two).le

/-- Base-$2$ conditional entropy $H(X \mid Y) = H(X, Y) - H(Y)$ of a joint distribution
`P : PMF (X × Y)`. -/
def condEntropyBase2 {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) : ℝ :=
  jointEntropyBase2 P - jointEntropyBase2 (P.map Prod.snd)

/-- Definitional unfolding of `condEntropyBase2`. -/
lemma condEntropyBase2_def {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    condEntropyBase2 P = jointEntropyBase2 P - jointEntropyBase2 (P.map Prod.snd) := rfl

/-- Bridge between measure-theoretic `condEntropyReal` and base-$2$ `condEntropyBase2` on
measurable singleton spaces. -/
theorem condEntropyBase2_eq_condEntropyReal_div_log_two {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : PMF (X × Y)) :
    condEntropyBase2 P = condEntropyReal P.toMeasure / Real.log 2 := by
  rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← shannonEntropyReal_toMeasure, ← shannonEntropyReal_toMeasure,
    shannonEntropyReal_eq_snd_add_condEntropyReal P.toMeasure]
  have hsnd : P.toMeasure.snd = (P.map Prod.snd).toMeasure := by
    rw [Measure.snd, P.toMeasure_map Prod.snd measurable_snd]
  rw [hsnd]
  ring

/-- Base-$2$ conditional entropy is nonnegative. -/
theorem condEntropyBase2_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    0 ≤ condEntropyBase2 P := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [condEntropyBase2_eq_condEntropyReal_div_log_two]
  exact div_nonneg (condEntropyReal_nonneg P.toMeasure) (Real.log_pos one_lt_two).le

/-- Base-$2$ mutual information $I(X \land Y) = H(X) + H(Y) - H(X, Y)$ of `P : PMF (X × Y)`. -/
def jointMutualInfoBase2 {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) : ℝ :=
  jointEntropyBase2 (P.map Prod.fst) + jointEntropyBase2 (P.map Prod.snd) - jointEntropyBase2 P

/-- Definitional unfolding of `jointMutualInfoBase2`. -/
lemma jointMutualInfoBase2_def {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    jointMutualInfoBase2 P =
      jointEntropyBase2 (P.map Prod.fst) + jointEntropyBase2 (P.map Prod.snd) -
        jointEntropyBase2 P := rfl

/-- Mutual information in terms of conditional entropy: $I(X \land Y) = H(X) - H(X \mid Y)$. -/
theorem jointMutualInfoBase2_eq_fst_sub_cond {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    jointMutualInfoBase2 P = jointEntropyBase2 (P.map Prod.fst) - condEntropyBase2 P := by
  rw [jointMutualInfoBase2_def, condEntropyBase2_def]; ring

/-- Conditioning does not increase entropy: $H(X \mid Y) \le H(X)$. -/
theorem condEntropyBase2_le_fst {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    condEntropyBase2 P ≤ jointEntropyBase2 (P.map Prod.fst) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hmi : 0 ≤ (mutualInfo P.toMeasure).toReal := ENNReal.toReal_nonneg
  have hfst : P.toMeasure.fst = (P.map Prod.fst).toMeasure := by
    rw [Measure.fst, P.toMeasure_map Prod.fst measurable_fst]
  have hsnd : P.toMeasure.snd = (P.map Prod.snd).toMeasure := by
    rw [Measure.snd, P.toMeasure_map Prod.snd measurable_snd]
  have htot := toReal_mutualInfo_eq P.toMeasure
  rw [hfst, hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure] at htot
  have hle : pmfShannonEntropyReal P - pmfShannonEntropyReal (P.map Prod.snd) ≤
      pmfShannonEntropyReal (P.map Prod.fst) := by linarith
  rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← sub_div]
  exact div_le_div_of_nonneg_right hle (Real.log_pos one_lt_two).le

/-- Base-$2$ mutual information is nonnegative. -/
theorem jointMutualInfoBase2_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    0 ≤ jointMutualInfoBase2 P := by
  rw [jointMutualInfoBase2_eq_fst_sub_cond]
  linarith [condEntropyBase2_le_fst P]

/-- Mutual information is bounded above by $\log_2 |Y|$. -/
theorem jointMutualInfoBase2_le_logb_card_right {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    jointMutualInfoBase2 P ≤ Real.logb 2 (Fintype.card Y) := by
  rw [jointMutualInfoBase2_def]
  have h1 : 0 ≤ jointEntropyBase2 P - jointEntropyBase2 (P.map Prod.fst) := by
    have hsw : condEntropyBase2 (P.map Prod.swap) =
        jointEntropyBase2 P - jointEntropyBase2 (P.map Prod.fst) := by
      rw [condEntropyBase2_def, PMF.map_comp,
        show Prod.snd ∘ (Prod.swap : X × Y → Y × X) = Prod.fst from rfl]
      congr 1
      rw [jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
        Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
      congr 1
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
      refine ((Equiv.prodComm X Y).sum_comp fun w ↦
        Real.negMulLog ((P.map Prod.swap) w).toReal).symm.trans ?_
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 2
      rw [PMF.map_apply, tsum_eq_single z]
      · simp
      · intro z' hz'
        simp [show z.swap ≠ z'.swap by intro h; exact hz' (Prod.swap_injective h).symm]
    linarith [condEntropyBase2_nonneg (P.map Prod.swap)]
  linarith [jointEntropyBase2_le_logb_card (P.map Prod.snd)]

/-- Base-$2$ conditional mutual information $I(U \land X \mid Y) = H(X \mid Y) - H(X \mid U, Y)$
of a triple distribution `P : PMF (U × X × Y)`. -/
def condMutualInfoBase2 {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (U × X × Y)) : ℝ :=
  condEntropyBase2 (P.map Prod.snd) -
    condEntropyBase2 (P.map fun z ↦ (z.2.1, (z.1, z.2.2)))

/-- Definitional unfolding of `condMutualInfoBase2`. -/
lemma condMutualInfoBase2_def {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (U × X × Y)) :
    condMutualInfoBase2 P =
      condEntropyBase2 (P.map Prod.snd) -
        condEntropyBase2 (P.map fun z ↦ (z.2.1, (z.1, z.2.2))) := rfl

private lemma with_discrete_triple (U X Y : Type*) {P : Prop}
    (h : ∀ [MeasurableSpace U] [MeasurableSingletonClass U]
           [MeasurableSpace X] [MeasurableSingletonClass X]
           [MeasurableSpace Y] [MeasurableSingletonClass Y], P) : P :=
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  h

private lemma condMutualInfoBase2_eq_rv {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : PMF (U × X × Y)) :
    condMutualInfoBase2 P =
      condMutualInfoRVReal (fun z : U × X × Y ↦ z.2.1) (fun z : U × X × Y ↦ z.1)
        (fun z : U × X × Y ↦ z.2.2) P.toMeasure / Real.log 2 := by
  rw [condMutualInfoBase2_def, condMutualInfoRVReal_eq_cond_sub
    (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable,
    condEntropyBase2_eq_condEntropyReal_div_log_two,
    condEntropyBase2_eq_condEntropyReal_div_log_two,
    condEntropyRVReal_def, condEntropyRVReal_def,
    P.toMeasure_map (fun z : U × X × Y ↦ (z.2.1, z.2.2)) (measurable_of_countable _),
    P.toMeasure_map (fun z : U × X × Y ↦ (z.2.1, (z.1, z.2.2))) (measurable_of_countable _),
    sub_div]

/-- Base-$2$ conditional mutual information is nonnegative. -/
theorem condMutualInfoBase2_nonneg {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (U × X × Y)) : 0 ≤ condMutualInfoBase2 P :=
  with_discrete_triple U X Y fun [MeasurableSpace U] [MeasurableSingletonClass U]
      [MeasurableSpace X] [MeasurableSingletonClass X]
      [MeasurableSpace Y] [MeasurableSingletonClass Y] ↦ by
    rw [condMutualInfoBase2_eq_rv, condMutualInfoRVReal_eq_cond_sub
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    refine div_nonneg ?_ (Real.log_pos one_lt_two).le
    linarith [condEntropyRVReal_prod_right_le
      (P := P.toMeasure) (measurable_of_countable fun z : U × X × Y ↦ z.2.1).aemeasurable
      (measurable_of_countable fun z : U × X × Y ↦ z.1).aemeasurable
      (measurable_of_countable fun z : U × X × Y ↦ z.2.2).aemeasurable]

/-- Markov chain condition $U - Y - X$ on `P : PMF (U × X × Y)`:
$P_{UXY}(u, x, y) P_Y(y) = P_{XY}(x, y) P_{UY}(u, y)$ for all $(u, x, y)$. -/
def IsMarkovChainUXY {U X Y : Type*} (P : PMF (U × X × Y)) : Prop :=
  ∀ (u : U) (x : X) (y : Y),
    (P (u, x, y)).toReal * (P.map (fun z ↦ z.2.2) y).toReal =
      (P.map Prod.snd (x, y)).toReal * (P.map (fun z ↦ (z.1, z.2.2)) (u, y)).toReal

/-- Definitional unfolding of `IsMarkovChainUXY`. -/
lemma isMarkovChainUXY_def {U X Y : Type*} (P : PMF (U × X × Y)) :
    IsMarkovChainUXY P =
      ∀ (u : U) (x : X) (y : Y),
        (P (u, x, y)).toReal * (P.map (fun z ↦ z.2.2) y).toReal =
          (P.map Prod.snd (x, y)).toReal * (P.map (fun z ↦ (z.1, z.2.2)) (u, y)).toReal := rfl

/-- Conditional mutual information $I(U \land X \mid Y)$ vanishes if and only if $U - Y - X$
forms a Markov chain. -/
theorem condMutualInfoBase2_eq_zero_iff {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (U × X × Y)) :
    condMutualInfoBase2 P = 0 ↔ IsMarkovChainUXY P := by
  classical
  exact with_discrete_triple U X Y fun [MeasurableSpace U] [MeasurableSingletonClass U]
      [MeasurableSpace X] [MeasurableSingletonClass X]
      [MeasurableSpace Y] [MeasurableSingletonClass Y] ↦ by
    rw [condMutualInfoBase2_eq_rv, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
      condMutualInfoRVReal_eq_zero_iff
        (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable, isMarkovChainUXY_def]
    have hpre : ∀ (u : U) (x : X) (y : Y),
        (P.toMeasure.real ((fun z : U × X × Y ↦ z.2.1) ⁻¹' {x} ∩
            ((fun z : U × X × Y ↦ z.1) ⁻¹' {u} ∩ (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y})) *
          P.toMeasure.real ((fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) =
          P.toMeasure.real ((fun z : U × X × Y ↦ z.2.1) ⁻¹' {x} ∩
            (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) *
          P.toMeasure.real ((fun z : U × X × Y ↦ z.1) ⁻¹' {u} ∩
            (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y})) ↔
        ((P (u, x, y)).toReal * (P.map (fun z ↦ z.2.2) y).toReal =
          (P.map Prod.snd (x, y)).toReal * (P.map (fun z ↦ (z.1, z.2.2)) (u, y)).toReal) := by
      intro u x y
      have h1 : P.toMeasure.real ((fun z : U × X × Y ↦ z.2.1) ⁻¹' {x} ∩
          ((fun z : U × X × Y ↦ z.1) ⁻¹' {u} ∩ (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y})) =
          (P (u, x, y)).toReal := by
        have hs : ((fun z : U × X × Y ↦ z.2.1) ⁻¹' {x} ∩
            ((fun z : U × X × Y ↦ z.1) ⁻¹' {u} ∩ (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y})) =
            {(u, x, y)} := by ext ⟨u', x', y'⟩; simp [eq_comm]; tauto
        rw [hs, Measure.real, P.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      have h2 : P.toMeasure.real ((fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) =
          (P.map (fun z ↦ z.2.2) y).toReal := by
        rw [Measure.real,
          ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y),
          P.toMeasure_map _ (measurable_of_countable _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have h3 : P.toMeasure.real ((fun z : U × X × Y ↦ z.2.1) ⁻¹' {x} ∩
          (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) = (P.map Prod.snd (x, y)).toReal := by
        have hs : ((fun z : U × X × Y ↦ z.2.1) ⁻¹' {x} ∩
            (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) = Prod.snd ⁻¹' {(x, y)} := by
          ext ⟨u', x', y'⟩; simp [Prod.ext_iff]
        rw [hs, Measure.real, ← Measure.map_apply measurable_snd (measurableSet_singleton _),
          P.toMeasure_map Prod.snd measurable_snd,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have h4 : P.toMeasure.real ((fun z : U × X × Y ↦ z.1) ⁻¹' {u} ∩
          (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) = (P.map (fun z ↦ (z.1, z.2.2)) (u, y)).toReal := by
        have hs : ((fun z : U × X × Y ↦ z.1) ⁻¹' {u} ∩
            (fun z : U × X × Y ↦ z.2.2) ⁻¹' {y}) =
            (fun z : U × X × Y ↦ (z.1, z.2.2)) ⁻¹' {(u, y)} := by
          ext ⟨u', x', y'⟩; simp [Prod.ext_iff]
        rw [hs, Measure.real,
          ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
          P.toMeasure_map _ (measurable_of_countable _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rw [h1, h2, h3, h4]
    exact ⟨fun h u x y ↦ (hpre u x y).mp (h x u y),
      fun h x u y ↦ (hpre u x y).mpr (h u x y)⟩

end InfoQuantities

/-! ### WAK Network Block Codes, Achievable Region, and Strong Converse Exponents -/

section WAKNetwork

/-- A Wyner–Ahlswede–Körner (WAK) source coding block code $\Phi_n = (\varphi_1, \varphi_2, \psi)$
of block length $n$ with message cardinalities $M_1, M_2 \in \mathbb{N}$:
- $\varphi_1 : X^n \to \mathrm{Fin}\,M_1$ encodes the primary source $X^n$;
- $\varphi_2 : Y^n \to \mathrm{Fin}\,M_2$ encodes the helper side information $Y^n$;
- $\psi : \mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2 \to X^n$ reconstructs $\hat{X}^n$. -/
structure WAKCode (X Y : Type*) (n M₁ M₂ : ℕ) where
  /-- Encoder for the primary source sequence $X^n$. -/
  enc₁ : (Fin n → X) → Fin M₁
  /-- Encoder for the side-information sequence $Y^n$. -/
  enc₂ : (Fin n → Y) → Fin M₂
  /-- Joint decoder reconstructing $\hat{X}^n$ from both messages. -/
  dec : Fin M₁ × Fin M₂ → (Fin n → X)

/-- The set of source-side-information pairs $(x^n, y^n)$ decoded without error by `C`. -/
def wakCorrectSet {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] {n M₁ M₂ : ℕ}
    (C : WAKCode X Y n M₁ M₂) : Finset ((Fin n → X) × (Fin n → Y)) :=
  Finset.univ.filter fun z ↦ C.dec (C.enc₁ z.1, C.enc₂ z.2) = z.1

/-- Definitional unfolding of `wakCorrectSet`. -/
lemma wakCorrectSet_def {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] {n M₁ M₂ : ℕ}
    (C : WAKCode X Y n M₁ M₂) :
    wakCorrectSet C = Finset.univ.filter fun z ↦ C.dec (C.enc₁ z.1, C.enc₂ z.2) = z.1 := rfl

/-- Correct decoding probability $P_{\mathrm{c}}(\Phi_n \mid P_{X^n Y^n}) = \Pr(\hat{X}^n = X^n)$
under the i.i.d. product source $P_{XY}^{\otimes n}$. -/
def wakCorrectProb {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) : ℝ :=
  ∑ z ∈ wakCorrectSet C,
    (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal

/-- Definitional unfolding of `wakCorrectProb`. -/
lemma wakCorrectProb_def {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) :
    wakCorrectProb P C = ∑ z ∈ wakCorrectSet C,
      (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal := rfl

/-- Block error probability
$P_{\mathrm{e}}(\Phi_n \mid P_{X^n Y^n}) = 1 - P_{\mathrm{c}}(\Phi_n \mid P_{X^n Y^n})$. -/
def wakErrorProb {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) : ℝ :=
  1 - wakCorrectProb P C

/-- Definitional unfolding of `wakErrorProb`. -/
lemma wakErrorProb_def {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) :
    wakErrorProb P C = 1 - wakCorrectProb P C := rfl

/-- Correct decoding probability is nonnegative. -/
theorem wakCorrectProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) :
    0 ≤ wakCorrectProb P C :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Correct decoding probability is at most `1`. -/
theorem wakCorrectProb_le_one {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) :
    wakCorrectProb P C ≤ 1 := by
  rw [wakCorrectProb_def]
  let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    ∑ z ∈ wakCorrectSet C, (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal
      ≤ ∑ z : (Fin n → X) × (Fin n → Y), (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = ∑ w : Fin n → X × Y, (PMF.pi (fun _ : Fin n ↦ P) w).toReal :=
        e.sum_comp fun w ↦ (PMF.pi (fun _ : Fin n ↦ P) w).toReal
    _ = 1 := (PMF.pi fun _ : Fin n ↦ P).sum_toReal_eq_one

/-- Error probability is nonnegative. -/
theorem wakErrorProb_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) {n M₁ M₂ : ℕ} (C : WAKCode X Y n M₁ M₂) :
    0 ≤ wakErrorProb P C := by
  rw [wakErrorProb_def]; linarith [wakCorrectProb_le_one P C]

/-- Achievability of a rate pair $(R_1, R_2)$ for the WAK network on source `P : PMF (X × Y)`. -/
def IsWAKAchievable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) (R₁ R₂ : ℝ) : Prop :=
  ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, WAKCode X Y (n + 1) (M₁ n) (M₂ n)),
    (∀ n, 0 < M₁ n ∧ 0 < M₂ n) ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) ∧
    Filter.limsup (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) Filter.atTop ≤ R₁ ∧
    Filter.limsup (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) Filter.atTop ≤ R₂ ∧
    Filter.Tendsto (fun n ↦ wakErrorProb P (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsWAKAchievable`. -/
lemma isWAKAchievable_def {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) (R₁ R₂ : ℝ) :
    IsWAKAchievable P R₁ R₂ =
      ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, WAKCode X Y (n + 1) (M₁ n) (M₂ n)),
        (∀ n, 0 < M₁ n ∧ 0 < M₂ n) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) ∧
        Filter.limsup (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) Filter.atTop ≤ R₁ ∧
        Filter.limsup (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) Filter.atTop ≤ R₂ ∧
        Filter.Tendsto (fun n ↦ wakErrorProb P (C n)) Filter.atTop (nhds 0) := rfl

/-- Operational achievable rate region $\mathcal{R}_{\mathrm{WAK}}$ of the WAK network. -/
def wakAchievableRegion {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : PMF (X × Y)) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | IsWAKAchievable P r.1 r.2}

/-- Single-letter Wyner–Ahlswede–Körner achievable rate region $\mathcal{R}$ with auxiliary
alphabet cardinality $|\mathcal{U}| \le |\mathcal{Y}| + 1$. -/
def wakSingleLetterRegion {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ |
    ∃ (PUXY : PMF (Fin (Fintype.card Y + 1) × X × Y)),
      PUXY.map Prod.snd = P ∧
      IsMarkovChainUXY PUXY ∧
      condEntropyBase2 (PUXY.map fun z ↦ (z.2.1, z.1)) ≤ r.1 ∧
      jointMutualInfoBase2 (PUXY.map fun z ↦ (z.2.2, z.1)) ≤ r.2}

/-- Membership characterization for `wakSingleLetterRegion`. -/
@[simp, grind =] lemma mem_wakSingleLetterRegion_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (r : ℝ × ℝ) :
    r ∈ wakSingleLetterRegion P ↔
      ∃ (PUXY : PMF (Fin (Fintype.card Y + 1) × X × Y)),
        PUXY.map Prod.snd = P ∧
        IsMarkovChainUXY PUXY ∧
        condEntropyBase2 (PUXY.map fun z ↦ (z.2.1, z.1)) ≤ r.1 ∧
        jointMutualInfoBase2 (PUXY.map fun z ↦ (z.2.2, z.1)) ≤ r.2 := Iff.rfl

/-- Finite-blocklength optimal exponent $G^{(n)}(R_1, R_2 \mid P_{X^n Y^n})$ at block length `n`
for rate pair `(R₁, R₂)`. -/
def wakExponentN {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (n : ℕ) (R₁ R₂ : ℝ) (P : PMF (X × Y)) : ℝ :=
  sInf {v : ℝ | ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y n M₁ M₂),
    0 < M₁ ∧ 0 < M₂ ∧
    (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) ∧
    (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) ∧
    0 < wakCorrectProb P C ∧
    v = (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C)}

/-- Definitional unfolding of `wakExponentN`. -/
lemma wakExponentN_def {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (n : ℕ) (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    wakExponentN n R₁ R₂ P =
      sInf {v : ℝ | ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y n M₁ M₂),
        0 < M₁ ∧ 0 < M₂ ∧
        (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) ∧
        (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) ∧
        0 < wakCorrectProb P C ∧
        v = (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C)} := rfl

/-- Asymptotic optimal strong converse exponent
$G(R_1, R_2 \mid P_{XY}) = \lim_{n \to \infty} G^{(n)}(R_1, R_2 \mid P_{X^n Y^n})$. -/
def wakExponent {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ wakExponentN (n + 1) R₁ R₂ P)

/-- Definitional unfolding of `wakExponent`. -/
lemma wakExponent_def {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    wakExponent R₁ R₂ P = Filter.limUnder Filter.atTop (fun n ↦ wakExponentN (n + 1) R₁ R₂ P) :=
  rfl

/-! ### Takeuchi–Watanabe single-letter strong converse exponent $F(R_1, R_2 \mid P_{XY})$ -/

/-- Objective functional
$D(P_{\tilde{U}\tilde{X}\tilde{Y}} \Vert P_{\tilde{U}|\tilde{Y}} P_{XY}) +
|I(\tilde{U} \land \tilde{Y}) - R_2|^+$
in the single-letter strong converse exponent characterization. -/
def wakStrongConverseObj {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUXY : PMF (U × X × Y)) (PXY : PMF (X × Y)) (R₂ : ℝ) : ℝ :=
  (∑ z : U × X × Y,
    (PUXY z).toReal *
      Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
        ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (PXY z.2).toReal))) +
    max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0

/-- Definitional unfolding of `wakStrongConverseObj`. -/
lemma wakStrongConverseObj_def {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUXY : PMF (U × X × Y)) (PXY : PMF (X × Y)) (R₂ : ℝ) :
    wakStrongConverseObj PUXY PXY R₂ =
      (∑ z : U × X × Y,
        (PUXY z).toReal *
          Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
            ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (PXY z.2).toReal))) +
        max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 := rfl

/-- Single-letter strong converse exponent $F(R_1, R_2 \mid P_{XY})$ minimized over auxiliary
alphabets of size $|\mathcal{U}| = |\mathcal{X}||\mathcal{Y}| + 2$ subject to
$H(\tilde{X} \mid \tilde{U}) \le R_1$. -/
def wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) : ℝ :=
  sInf {v : ℝ | ∃ (PUXY : PMF (Fin (Fintype.card X * Fintype.card Y + 2) × X × Y)),
    (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
    condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
    v = wakStrongConverseObj PUXY P R₂}

/-- Definitional unfolding of `wakStrongConverseExp`. -/
lemma wakStrongConverseExp_def {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    wakStrongConverseExp R₁ R₂ P =
      sInf {v : ℝ | ∃ (PUXY : PMF (Fin (Fintype.card X * Fintype.card Y + 2) × X × Y)),
        (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        v = wakStrongConverseObj PUXY P R₂} := rfl

/-- Unbounded-alphabet variant of the single-letter strong converse exponent
$F(R_1, R_2 \mid P_{XY})$ minimized over all finite auxiliary alphabets $\mathrm{Fin}\,m$. -/
def wakStrongConverseExpUnbounded {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) : ℝ :=
  sInf {v : ℝ | ∃ (m : ℕ) (PUXY : PMF (Fin m × X × Y)),
    (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
    condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
    v = wakStrongConverseObj PUXY P R₂}

/-- Definitional unfolding of `wakStrongConverseExpUnbounded`. -/
lemma wakStrongConverseExpUnbounded_def {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    wakStrongConverseExpUnbounded R₁ R₂ P =
      sInf {v : ℝ | ∃ (m : ℕ) (PUXY : PMF (Fin m × X × Y)),
        (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
        v = wakStrongConverseObj PUXY P R₂} := rfl

/-- Divergence decomposition identity (Eq. (5), `main.tex:318–321`):
$D(P_{\tilde{U}\tilde{X}\tilde{Y}} \Vert P_{\tilde{U}|\tilde{Y}} P_{XY}) =
D(P_{\tilde{X}\tilde{Y}} \Vert P_{XY}) + I(\tilde{U} \land \tilde{X} \mid \tilde{Y})$
whenever $P_{\tilde{X}\tilde{Y}} \ll P_{XY}$. -/
theorem klDiv_joint_condMarg_eq_add_condMutualInfo {U X Y : Type*} [Fintype U] [Fintype X]
    [Fintype Y] (PUXY : PMF (U × X × Y)) (PXY : PMF (X × Y))
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → PXY (x, y) ≠ 0) :
    (∑ z : U × X × Y,
      (PUXY z).toReal *
        Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
          ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (PXY z.2).toReal))) =
      klDivBase2 (PUXY.map Prod.snd) PXY + condMutualInfoBase2 PUXY := by
  classical
  exact with_discrete_triple U X Y fun [MeasurableSpace U] [MeasurableSingletonClass U]
      [MeasurableSpace X] [MeasurableSingletonClass X]
      [MeasurableSpace Y] [MeasurableSingletonClass Y] ↦ by
    rw [condMutualInfoBase2_eq_rv, condMutualInfoRVReal_eq_joint
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable,
      klDivBase2_eq_sum]
    have hsum_xy : ∀ (f : X × Y → ℝ),
        (∑ z : U × X × Y, (PUXY z).toReal * f z.2) =
          ∑ w : X × Y, ((PUXY.map Prod.snd) w).toReal * f w := fun f ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.sum_mul, toReal_map_apply_fintype]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hw'; simp [hw']
      · intro h; exact absurd (Finset.mem_univ w) h
    have hsum_uy : ∀ (f : U × Y → ℝ),
        (∑ z : U × X × Y, (PUXY z).toReal * f (z.1, z.2.2)) =
          ∑ w : U × Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) w).toReal * f w := fun f ↦ by
      simp_rw [toReal_map_apply_fintype, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (z.1, z.2.2)]
      · simp
      · intro w _ hw; simp [hw.symm]
      · intro h; exact absurd (Finset.mem_univ (z.1, z.2.2)) h
    have hsum_y : ∀ (f : Y → ℝ),
        (∑ z : U × X × Y, (PUXY z).toReal * f z.2.2) =
          ∑ y : Y, ((PUXY.map fun z ↦ z.2.2) y).toReal * f y := fun f ↦ by
      simp_rw [toReal_map_apply_fintype, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z.2.2]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ z.2.2) h
    have hterm : ∀ z : U × X × Y,
        (PUXY z).toReal *
          Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
            ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (PXY z.2).toReal)) =
        ((PUXY z).toReal * Real.logb 2 (((PUXY.map Prod.snd) z.2).toReal / (PXY z.2).toReal)) +
        ((PUXY z).toReal * Real.log ((PUXY z).toReal) +
         (PUXY z).toReal * Real.log ((PUXY.map fun w ↦ w.2.2) z.2.2).toReal -
         (PUXY z).toReal * Real.log ((PUXY.map fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal -
         (PUXY z).toReal * Real.log ((PUXY.map Prod.snd) z.2).toReal) / Real.log 2 := fun z ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := PUXY z)) with hp0 | hp_pos
      · simp [← hp0]
      have hp_ne : PUXY z ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
      have hxy_ne : (PUXY.map Prod.snd) z.2 ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]
        push Not
        exact ⟨z, by simp [hp_ne]⟩
      have hxy_pos : 0 < ((PUXY.map Prod.snd) z.2).toReal :=
        ENNReal.toReal_pos hxy_ne (PMF.apply_ne_top _ _)
      have huy_ne : (PUXY.map fun w ↦ (w.1, w.2.2)) (z.1, z.2.2) ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]
        push Not
        exact ⟨z, by simp [hp_ne]⟩
      have huy_pos : 0 < ((PUXY.map fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal :=
        ENNReal.toReal_pos huy_ne (PMF.apply_ne_top _ _)
      have hy_ne : (PUXY.map fun w ↦ w.2.2) z.2.2 ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]
        push Not
        exact ⟨z, by simp [hp_ne]⟩
      have hy_pos : 0 < ((PUXY.map fun w ↦ w.2.2) z.2.2).toReal :=
        ENNReal.toReal_pos hy_ne (PMF.apply_ne_top _ _)
      have hpxy_pos : 0 < (PXY z.2).toReal :=
        ENNReal.toReal_pos (hsupp z.2.1 z.2.2 hxy_ne) (PMF.apply_ne_top _ _)
      simp only [Real.logb]
      rw [Real.log_div (mul_pos hp_pos hy_pos).ne' (mul_pos huy_pos hpxy_pos).ne',
        Real.log_mul hp_pos.ne' hy_pos.ne', Real.log_mul huy_pos.ne' hpxy_pos.ne',
        Real.log_div hxy_pos.ne' hpxy_pos.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [hsum_xy (fun w ↦ Real.logb 2 (((PUXY.map Prod.snd) w).toReal / (PXY w).toReal)),
      hsum_y (fun y ↦ Real.log ((PUXY.map fun w ↦ w.2.2) y).toReal),
      hsum_uy (fun w ↦ Real.log ((PUXY.map fun z ↦ (z.1, z.2.2)) w).toReal),
      hsum_xy (fun w ↦ Real.log ((PUXY.map Prod.snd) w).toReal)]
    congr 1
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      shannonEntropyRVReal_def,
      PUXY.toMeasure_map (fun w : U × X × Y ↦ (w.2.1, w.2.2)) (measurable_of_countable _),
      PUXY.toMeasure_map (fun ω : U × X × Y ↦ (ω.1, ω.2.2)) (measurable_of_countable _),
      PUXY.toMeasure_map (fun ω : U × X × Y ↦ ((ω.2.1, ω.1), ω.2.2)) (measurable_of_countable _),
      PUXY.toMeasure_map (fun w : U × X × Y ↦ w.2.2) (measurable_of_countable _),
      shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
      shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    have hmap_vw : (PUXY.map fun z : U × X × Y ↦ (z.2.1, z.2.2)) = PUXY.map Prod.snd := rfl
    have hmap_assoc : (∑ x : (X × U) × Y,
        Real.negMulLog ((PUXY.map fun z : U × X × Y ↦ ((z.2.1, z.1), z.2.2)) x).toReal) =
        ∑ x : U × X × Y, Real.negMulLog (PUXY x).toReal := by
      let e : (U × X × Y) ≃ ((X × U) × Y) :=
        { toFun := fun z ↦ ((z.2.1, z.1), z.2.2)
          invFun := fun w ↦ (w.1.2, w.1.1, w.2)
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      refine (e.sum_comp fun w ↦ Real.negMulLog
        ((PUXY.map fun z : U × X × Y ↦ ((z.2.1, z.1), z.2.2)) w).toReal).symm.trans ?_
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      congr 2
      rw [PMF.map_apply, tsum_eq_single z]
      · simp [e]
      · intro z' hz'
        simp only [e, Equiv.coe_fn_mk, Prod.mk.injEq, ite_eq_right_iff, and_imp]
        intro h1 h2 h3
        exact absurd (by ext <;> simp [h1, h2, h3]) hz'
    rw [hmap_vw, hmap_assoc]
    have h1 : (∑ x : U × X × Y, Real.negMulLog (PUXY x).toReal) =
        -∑ x : U × X × Y, (PUXY x).toReal * Real.log (PUXY x).toReal := by
      simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    have h2 : (∑ x : Y, Real.negMulLog ((PUXY.map fun w ↦ w.2.2) x).toReal) =
        -∑ x : Y, ((PUXY.map fun w ↦ w.2.2) x).toReal *
          Real.log ((PUXY.map fun w ↦ w.2.2) x).toReal := by
      simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    have h3 : (∑ x : U × Y, Real.negMulLog ((PUXY.map fun z ↦ (z.1, z.2.2)) x).toReal) =
        -∑ x : U × Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) x).toReal *
          Real.log ((PUXY.map fun z ↦ (z.1, z.2.2)) x).toReal := by
      simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    have h4 : (∑ x : X × Y, Real.negMulLog ((PUXY.map Prod.snd) x).toReal) =
        -∑ x : X × Y, ((PUXY.map Prod.snd) x).toReal *
          Real.log ((PUXY.map Prod.snd) x).toReal := by
      simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    rw [h1, h2, h3, h4]
    congr 1
    ring

/-- Nonnegativity of the single-letter objective `wakStrongConverseObj` whenever
$P_{\tilde{X}\tilde{Y}} \ll P_{XY}$. -/
theorem wakStrongConverseObj_nonneg {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUXY : PMF (U × X × Y)) (PXY : PMF (X × Y)) (R₂ : ℝ)
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → PXY (x, y) ≠ 0) :
    0 ≤ wakStrongConverseObj PUXY PXY R₂ := by
  rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo PUXY PXY hsupp]
  have hkl := klDivBase2_nonneg (PUXY.map Prod.snd) PXY fun z hz ↦ hsupp z.1 z.2 hz
  have hcmi := condMutualInfoBase2_nonneg PUXY
  have hmax : 0 ≤ max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
    le_max_right _ _
  linarith

end WAKNetwork

end Papers.arxiv_2209_10275
