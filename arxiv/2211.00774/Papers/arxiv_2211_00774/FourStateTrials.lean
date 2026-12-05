module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Distribution of runs and
   patterns in four state trials", arXiv:2211.00774v2, https://arxiv.org/abs/2211.00774, DOI:
   https://doi.org/10.5666/KMJ.2024.64.2.287. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.RunBlocks
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-State Independent Trials and Run-Pattern Stochastic Variables

This module formalizes the foundational probabilistic setting of Section 1 of Jungtaek Oh,
*"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`):

1. **Four-state sample space and categorical step law** (`TrialState`, `stateProb`,
   `stateSimplex`, `stepMeasure`): the discrete alphabet $\mathscr{S} = \{A, B, C, D\}$ equipped
   with probabilities $P_a, P_b, P_c, P_d \ge 0$ summing to $1$.
2. **Canonical infinite-product realization** (`canonicalSampleSpace`, `canonicalMeasure`,
   `canonicalTrial`): explicit realization of i.i.d. four-state trials on the infinite product
   measure space $\mathscr{S}^{\mathbb{N}}$ via `MeasureTheory.Measure.infinitePi` and
   `TauCeti.Probability.categoricalMeasure`, establishing joint intended-domain non-vacuity.
3. **Cylinder-word probability bridge** (`prefixWord`, `prob_prefixWord_eq`,
   `prob_prefixWord_pred_eq_sum`): exact evaluation of finite-prefix word probabilities under any
   i.i.d. sequence $X : \mathbb{N} \to \Omega \to \mathscr{S}$ on an arbitrary probability space.
4. **The eight run and waiting-time random variables** (`nonoverlapRuns`, `exactRuns`,
   `waitingTime`, `firstWaitingTime`, `longestRunRV`, `shortestRunRV`, `longestRunFreqRV`,
   `shortestRunFreqRV`), together with the waiting-time/longest-run duality
   $\mathbf{P}(W_1^k \le n) = \mathbf{P}(L_n \ge k)$
   (`prob_firstWaitingTime_le_eq_prob_le_longestRunRV`) and the $n = 40$ benchmark sequence
   (`example40Word`).

## Main declarations

- `TrialState`, `trialStateEquivFin4`, `stateProb`, `stateSimplex`, `stepMeasure`.
- `canonicalSampleSpace`, `canonicalMeasure`, `canonicalTrial`,
  `iIndepFun_canonicalTrial`, `prob_canonicalTrial_eq`.
- `prefixWord`, `prob_prefixWord_eq`, `prob_prefixWord_pred_eq_sum`.
- `nonoverlapRuns`, `exactRuns`, `waitingTime`, `firstWaitingTime`, `longestRunRV`,
  `shortestRunRV`, `longestRunFreqRV`, `shortestRunFreqRV`.
- `waitingTime_eq_natCast_iff`, `prob_firstWaitingTime_le_eq_prob_le_longestRunRV`,
  `example40Word`, `example40_statistics`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2211_00774

/-! ### 1. The Four-State Alphabet and Categorical Step Distribution -/

/-- The four-state trial alphabet $\mathscr{S} = \{A, B, C, D\}$. -/
inductive TrialState : Type
  | A
  | B
  | C
  | D
  deriving DecidableEq

instance instMeasurableSpaceTrialState : MeasurableSpace TrialState := ⊤

instance instMeasurableSingletonClassTrialState : MeasurableSingletonClass TrialState :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical equivalence between `TrialState` and `Fin 4`. -/
def trialStateEquivFin4 : TrialState ≃ Fin 4 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
    | .D => 3
  invFun i := match i.1 with
    | 0 => .A
    | 1 => .B
    | 2 => .C
    | _ => .D
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeTrialState : Fintype TrialState :=
  Fintype.ofEquiv (Fin 4) trialStateEquivFin4.symm

/-- The three non-`B` symbols $\{A, C, D\}$ indexed by `Fin 3`. -/
def nonBEquivFin3 : {s : TrialState // s ≠ .B} ≃ Fin 3 where
  toFun
    | ⟨.A, _⟩ => 0
    | ⟨.B, h⟩ => absurd rfl h
    | ⟨.C, _⟩ => 1
    | ⟨.D, _⟩ => 2
  invFun
    | ⟨0, _⟩ => ⟨.A, by decide⟩
    | ⟨1, _⟩ => ⟨.C, by decide⟩
    | ⟨_, _⟩ => ⟨.D, by decide⟩
  left_inv
    | ⟨.A, _⟩ => rfl
    | ⟨.B, h⟩ => absurd rfl h
    | ⟨.C, _⟩ => rfl
    | ⟨.D, _⟩ => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- Point-mass probability assignment $P(A) = P_a$, $P(B) = P_b$, $P(C) = P_c$, $P(D) = P_d$. -/
def stateProb (Pa Pb Pc Pd : ℝ) : TrialState → ℝ
  | .A => Pa
  | .B => Pb
  | .C => Pc
  | .D => Pd

@[simp, grind =] lemma stateProb_A (Pa Pb Pc Pd : ℝ) : stateProb Pa Pb Pc Pd .A = Pa := rfl
@[simp, grind =] lemma stateProb_B (Pa Pb Pc Pd : ℝ) : stateProb Pa Pb Pc Pd .B = Pb := rfl
@[simp, grind =] lemma stateProb_C (Pa Pb Pc Pd : ℝ) : stateProb Pa Pb Pc Pd .C = Pc := rfl
@[simp, grind =] lemma stateProb_D (Pa Pb Pc Pd : ℝ) : stateProb Pa Pb Pc Pd .D = Pd := rfl

/-- Sum of `stateProb Pa Pb Pc Pd` over `TrialState` equals `Pa + Pb + Pc + Pd`. -/
lemma sum_stateProb (Pa Pb Pc Pd : ℝ) :
    ∑ s : TrialState, stateProb Pa Pb Pc Pd s = Pa + Pb + Pc + Pd := by
  have huniv : (Finset.univ : Finset TrialState) = {.A, .B, .C, .D} := by decide
  rw [huniv]
  simp [add_assoc]

/-- Nonnegativity of `stateProb` when `Pa, Pb, Pc, Pd ≥ 0`. -/
lemma stateProb_nonneg {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd) (s : TrialState) :
    0 ≤ stateProb Pa Pb Pc Pd s := by
  cases s <;> assumption

/-- Standard simplex point in `Convexity.StdSimplex ℝ≥0 TrialState` corresponding to
`(Pa, Pb, Pc, Pd)`. -/
noncomputable def stateSimplex {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) : Convexity.StdSimplex ℝ≥0 TrialState where
  weights := Finsupp.equivFunOnFinite.symm fun s ↦
    ⟨stateProb Pa Pb Pc Pd s, stateProb_nonneg hPa hPb hPc hPd s⟩
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    ext
    change ∑ i : TrialState, stateProb Pa Pb Pc Pd i = 1
    rw [sum_stateProb, hSum]

/-- The categorical step probability measure on `TrialState` with weights `(Pa, Pb, Pc, Pd)`. -/
noncomputable def stepMeasure {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) : Measure TrialState :=
  TauCeti.Probability.categoricalMeasure (stateSimplex hPa hPb hPc hPd hSum)

instance instIsProbabilityMeasureStepMeasure {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) :
    IsProbabilityMeasure (stepMeasure hPa hPb hPc hPd hSum) := by
  dsimp [stepMeasure]
  infer_instance

/-- Real singleton probability under `stepMeasure`. -/
@[simp] lemma stepMeasure_real_singleton {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) (s : TrialState) :
    (stepMeasure hPa hPb hPc hPd hSum).real {s} = stateProb Pa Pb Pc Pd s := by
  rw [stepMeasure, TauCeti.Probability.categoricalMeasure_real_singleton]
  rfl

/-! ### 2. Canonical Infinite-Product Realization of I.I.D. Four-State Trials -/

/-- Canonical sample space $\mathscr{S}^{\mathbb{N}}$ of infinite four-state trial sequences. -/
abbrev canonicalSampleSpace : Type := ℕ → TrialState

/-- Canonical infinite product probability measure for i.i.d. four-state trials. -/
noncomputable def canonicalMeasure {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) : Measure canonicalSampleSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ stepMeasure hPa hPb hPc hPd hSum)

instance instIsProbabilityMeasureCanonicalMeasure {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) :
    IsProbabilityMeasure (canonicalMeasure hPa hPb hPc hPd hSum) := by
  dsimp [canonicalMeasure]
  infer_instance

/-- The $i$-th trial coordinate projection on `canonicalSampleSpace`. -/
def canonicalTrial (i : ℕ) (ω : canonicalSampleSpace) : TrialState := ω i

/-- Each coordinate trial on `canonicalSampleSpace` is measurable. -/
lemma measurable_canonicalTrial (i : ℕ) : Measurable (canonicalTrial i) :=
  measurable_pi_apply i

/-- Coordinate trials on `canonicalSampleSpace` are mutually independent under
`canonicalMeasure`. -/
theorem iIndepFun_canonicalTrial {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) :
    ProbabilityTheory.iIndepFun canonicalTrial (canonicalMeasure hPa hPb hPc hPd hSum) :=
  iIndepFun_infinitePi (X := fun _ (s : TrialState) ↦ s) fun _ ↦ measurable_id

/-- Each coordinate trial on `canonicalSampleSpace` has marginal distribution `stateProb`. -/
theorem prob_canonicalTrial_eq {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) (i : ℕ) (s : TrialState) :
    (canonicalMeasure hPa hPb hPc hPd hSum).real {ω | canonicalTrial i ω = s} =
      stateProb Pa Pb Pc Pd s := by
  have hev : {ω : canonicalSampleSpace | canonicalTrial i ω = s} =
      (fun ω : canonicalSampleSpace ↦ ω i) ⁻¹' {s} := by
    ext ω; simp [canonicalTrial]
  rw [hev, Measure.real, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton s),
    ← Measure.real]
  dsimp [canonicalMeasure]
  rw [Measure.infinitePi_map_eval, stepMeasure_real_singleton]

/-! ### 3. Cylinder-Word Probability Bridge for Arbitrary I.I.D. Four-State Sequences -/

/-- The finite word $(X_0(\omega), \dots, X_{n-1}(\omega))$ of the first $n$ trials. -/
def prefixWord {Ω : Type*} (X : ℕ → Ω → TrialState) (n : ℕ) (ω : Ω) : List TrialState :=
  List.ofFn (fun i : Fin n ↦ X i.1 ω)

lemma prefixWord_def {Ω : Type*} (X : ℕ → Ω → TrialState) (n : ℕ) (ω : Ω) :
    prefixWord X n ω = List.ofFn (fun i : Fin n ↦ X i.1 ω) := rfl

@[simp] lemma length_prefixWord {Ω : Type*} (X : ℕ → Ω → TrialState) (n : ℕ) (ω : Ω) :
    (prefixWord X n ω).length = n := by
  simp [prefixWord]

private lemma getElem_prefixWord {Ω : Type*} (X : ℕ → Ω → TrialState) (n : ℕ) (ω : Ω)
    (i : ℕ) (hi : i < (prefixWord X n ω).length) :
    (prefixWord X n ω)[i] = X i ω := by
  simp [prefixWord]

lemma prefixWord_succ {Ω : Type*} (X : ℕ → Ω → TrialState) (n : ℕ) (ω : Ω) :
    prefixWord X (n + 1) ω = prefixWord X n ω ++ [X n ω] := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [getElem_prefixWord]
  have hi1' : i < n + 1 := by simpa using hi1
  by_cases hin : i < n
  · have hlt : i < (prefixWord X n ω).length := by simpa using hin
    rw [List.getElem_append_left hlt, getElem_prefixWord]
  · have hieq : i = n := by omega
    subst hieq
    have hge : (prefixWord X i ω).length ≤ i := by simp
    rw [List.getElem_append_right hge]
    simp

lemma isPrefix_prefixWord_of_le {Ω : Type*} (X : ℕ → Ω → TrialState) {m n : ℕ}
    (hmn : m ≤ n) (ω : Ω) :
    prefixWord X m ω <+: prefixWord X n ω := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    exact List.prefix_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact List.prefix_refl _
    · rw [prefixWord_succ]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (List.prefix_append _ _)

private lemma prod_stateProb_eq_pow (Pa Pb Pc Pd : ℝ) :
    ∀ w : List TrialState,
      (∏ i : Fin w.length, stateProb Pa Pb Pc Pd w[i.1]) =
        Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)
  | [] => by simp
  | x :: xs => by
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      prod_stateProb_eq_pow Pa Pb Pc Pd xs]
    cases x <;> simp [pow_succ'] <;> ring

private lemma map_eval_eq_stepMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s) (i : ℕ) :
    P.map (X i) = stepMeasure hPa hPb hPc hPd hSum := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  have h1 : (P.map (X i)).real {s} = (stepMeasure hPa hPb hPc hPd hSum).real {s} := by
    rw [Measure.real, Measure.map_apply (hMeas i) (measurableSet_singleton s), ← Measure.real,
      stepMeasure_real_singleton]
    exact hIdent i s
  simpa only [measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] using h1

/-- Exact cylinder probability for the first $n$ trials to equal a specified word `w`. -/
theorem prob_prefixWord_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    (n : ℕ) (w : List TrialState) :
    P.real {ω | prefixWord X n ω = w} =
      if w.length = n then
        Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)
      else 0 := by
  by_cases hlen : w.length = n
  · subst hlen
    have hfin_indep : ProbabilityTheory.iIndepFun (fun i : Fin w.length ↦ X i.1) P :=
      hIndep.precomp Fin.val_injective
    have hmap : P.map (fun ω (i : Fin w.length) ↦ X i.1 ω) =
        Measure.pi (fun _ : Fin w.length ↦ stepMeasure hPa hPb hPc hPd hSum) := by
      have hmap1 := hfin_indep.map_fun_eq_pi_map
        (fun (i : Fin w.length) ↦ (hMeas i.1).aemeasurable)
      rw [hmap1]
      congr 1; funext i
      exact map_eval_eq_stepMeasure hPa hPb hPc hPd hSum hMeas hIdent i.1
    let f₀ : Fin w.length → TrialState := fun i ↦ w[i.1]
    have hset : {ω | prefixWord X w.length ω = w} =
        (fun ω (i : Fin w.length) ↦ X i.1 ω) ⁻¹' {f₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext i
        have hi := congrArg (fun l : List TrialState ↦ l[i.val]?) h
        simpa [prefixWord, f₀] using hi
      · intro h
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hilen : i < w.length := by simpa using hi
        have hi' := congrFun h ⟨i, hilen⟩
        simpa [prefixWord, f₀] using hi'
    have hmeas_vec : Measurable (fun ω (i : Fin w.length) ↦ X i.1 ω) :=
      measurable_pi_iff.mpr fun i ↦ hMeas i.1
    rw [ite_eq_left rfl, hset, Measure.real,
      ← Measure.map_apply hmeas_vec (measurableSet_singleton f₀), ← Measure.real, hmap]
    have hsing : ({f₀} : Set (Fin w.length → TrialState)) =
        Set.univ.pi (fun i ↦ {f₀ i}) := by
      ext g; simp [funext_iff]
    rw [hsing, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, stepMeasure_real_singleton, f₀]
    exact prod_stateProb_eq_pow Pa Pb Pc Pd w
  · rw [ite_eq_right hlen]
    have hemp : {ω | prefixWord X n ω = w} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hlen (length_prefixWord X n ω)
    rw [hemp, measureReal_empty]

/-- Exact finite-sum formula for the probability of any word predicate `Q` on the first `n`
trials. -/
theorem prob_prefixWord_pred_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Pa Pb Pc Pd : ℝ}
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hSum : Pa + Pb + Pc + Pd = 1) {X : ℕ → Ω → TrialState}
    (hMeas : ∀ i, Measurable (X i)) (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ i s, P.real {ω | X i ω = s} = stateProb Pa Pb Pc Pd s)
    (n : ℕ) (Q : List TrialState → Prop) [DecidablePred Q] :
    P.real {ω | Q (prefixWord X n ω)} =
      ∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D) := by
  have hmeas_eq : ∀ w ∈ (List.wordsOfLength TrialState n).filter Q,
      MeasurableSet {ω | prefixWord X n ω = w} := by
    intro w hw
    have hwlen : w.length = n := List.mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1
    have heq : {ω | prefixWord X n ω = w} =
        ⋂ i : Fin n, (X i.1) ⁻¹' {w[i.1]'(hwlen.symm ▸ i.2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ List.ext_getElem (by simp [hwlen]) fun i hi _ ↦ ?_⟩
      · rintro rfl i
        simp [prefixWord]
      · have hi' := h ⟨i, by simpa using hi⟩
        simpa [prefixWord] using hi'
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ hMeas i.1 (measurableSet_singleton _)
  have hpart : {ω | Q (prefixWord X n ω)} =
      ⋃ w ∈ (List.wordsOfLength TrialState n).filter Q, {ω | prefixWord X n ω = w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, List.mem_wordsOfLength]
    exact ⟨fun h ↦ ⟨prefixWord X n ω, ⟨length_prefixWord X n ω, h⟩, rfl⟩,
      fun ⟨w, ⟨_, hw⟩, heq⟩ ↦ heq ▸ hw⟩
  have hdisj : Set.PairwiseDisjoint
      (↑((List.wordsOfLength TrialState n).filter Q) : Set (List TrialState))
      (fun w ↦ {ω | prefixWord X n ω = w}) := by
    intro w₁ _ w₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpart, measureReal_biUnion_finset hdisj hmeas_eq]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwlen : w.length = n := List.mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1
  rw [prob_prefixWord_eq hPa hPb hPc hPd hSum hMeas hIndep hIdent n w, ite_eq_left hwlen]

/-! ### 4. The Eight Run and Waiting-Time Random Variables -/

/-- Number $N_n^k$ of nonoverlapping runs of `B`'s of order $k$ in the first $n$ trials. -/
def nonoverlapRuns {Ω : Type*} (k n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ :=
  List.nonoverlapRunCount .B k (prefixWord X n ω)

/-- Number $E_n^k$ of maximal runs of `B`'s of exact length $k$ in the first $n$ trials. -/
def exactRuns {Ω : Type*} (k n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ :=
  List.exactRunCount .B k (prefixWord X n ω)

/-- Waiting time $W_r^k \in \mathbb{N}\infty$ for the $r$-th nonoverlapping run of `B`'s of
length $k$ (equal to $\top$ if fewer than $r$ such runs occur). -/
noncomputable def waitingTime {Ω : Type*} (k r : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧ r ≤ nonoverlapRuns k n X ω}

/-- Waiting time $W_1^k \in \mathbb{N}\infty$ for the first run of `B`'s of length $k$. -/
noncomputable def firstWaitingTime {Ω : Type*} (k : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ∞ :=
  waitingTime k 1 X ω

lemma firstWaitingTime_def {Ω : Type*} (k : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) :
    firstWaitingTime k X ω = waitingTime k 1 X ω := rfl

/-- Maximum length $L_n$ of a contiguous run of `B`'s in the first $n$ trials (`0` if none). -/
def longestRunRV {Ω : Type*} (n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ :=
  List.longestRun .B (prefixWord X n ω)

/-- Minimum length $M_n$ of a contiguous run of `B`'s in the first $n$ trials (`0` if none). -/
def shortestRunRV {Ω : Type*} (n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ :=
  List.shortestRun .B (prefixWord X n ω)

lemma shortestRunRV_def {Ω : Type*} (n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) :
    shortestRunRV n X ω = List.shortestRun .B (prefixWord X n ω) := rfl

/-- Multiplicity $NL_n$ of runs of `B`'s of length $L_n$ in the first $n$ trials
(`0` if $L_n = 0$). -/
def longestRunFreqRV {Ω : Type*} (n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ :=
  List.longestRunFreq .B (prefixWord X n ω)

/-- Multiplicity $NM_n$ of runs of `B`'s of length $M_n$ in the first $n$ trials
(`0` if $M_n = 0$). -/
def shortestRunFreqRV {Ω : Type*} (n : ℕ) (X : ℕ → Ω → TrialState) (ω : Ω) : ℕ :=
  List.shortestRunFreq .B (prefixWord X n ω)

private lemma nonoverlapRunCount_append_singleton_le {α : Type*} [DecidableEq α]
    (b a : α) (k : ℕ) (w : List α) :
    List.nonoverlapRunCount b k (w ++ [a]) ≤ List.nonoverlapRunCount b k w + 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    set enc := List.encodeOrderK b hk_pos w
    have hw : w = List.reconstructOrderK b enc.1 enc.2 :=
      (List.reconstructOrderK_encodeOrderK b hk_pos w).symm
    have hcnt : List.nonoverlapRunCount b k w = enc.1.count none := by
      conv_lhs => rw [hw]
      exact List.nonoverlapRunCount_reconstructOrderK b enc.1 enc.2
    by_cases hab : a = b
    · subst a
      by_cases hlt : enc.2.1 + 1 < k
      · have hrec : w ++ [b] = List.reconstructOrderK b enc.1 ⟨enc.2.1 + 1, hlt⟩ := by
          conv_lhs => rw [hw]
          simp [List.reconstructOrderK_def, List.replicate_succ', List.append_assoc]
        rw [hrec, List.nonoverlapRunCount_reconstructOrderK, hcnt]
        exact Nat.le_succ _
      · have heq_k : enc.2.1 + 1 = k := by have := enc.2.2; omega
        have hrec : w ++ [b] = List.reconstructOrderK b (enc.1 ++ [none]) ⟨0, hk_pos⟩ := by
          conv_lhs => rw [hw]
          rw [List.reconstructOrderK_append b hk_pos]
          simp [List.reconstructOrderK_def, ← heq_k, List.replicate_succ', List.append_assoc]
        rw [hrec, List.nonoverlapRunCount_reconstructOrderK, List.count_append,
          List.count_singleton_self, hcnt]
    · have hrec : w ++ [a] =
          List.reconstructOrderK b (enc.1 ++ [some (enc.2, ⟨a, hab⟩)]) ⟨0, hk_pos⟩ := by
        conv_lhs => rw [hw]
        rw [List.reconstructOrderK_append b hk_pos]
        simp [List.reconstructOrderK_def, List.append_assoc]
      rw [hrec, List.nonoverlapRunCount_reconstructOrderK, List.count_append,
        List.count_cons_of_ne (Option.some_ne_none _), List.count_nil, Nat.add_zero, hcnt]
      exact Nat.le_succ _

/-- For $r \ge 1$, the event $\{W_r^k = n\}$ coincides pointwise with `List.FinishesRthRunAtEnd`
on the length-$n$ prefix word. -/
theorem waitingTime_eq_natCast_iff {Ω : Type*} {k r : ℕ} (hr : 0 < r)
    (X : ℕ → Ω → TrialState) (n : ℕ) (ω : Ω) :
    waitingTime k r X ω = (n : ℕ∞) ↔ List.FinishesRthRunAtEnd .B k r (prefixWord X n ω) := by
  classical
  let P_hit : ℕ → Prop := fun m ↦ r ≤ nonoverlapRuns k m X ω
  have h_sInf : waitingTime k r X ω = if h : ∃ m : ℕ, P_hit m then (Nat.find h : ℕ∞) else ⊤ := by
    by_cases h : ∃ m : ℕ, P_hit m
    · rw [dite_eq_left h]
      refine le_antisymm ?_ ?_
      · exact sInf_le ⟨Nat.find h, rfl, Nat.find_spec h⟩
      · refine le_sInf ?_
        rintro _ ⟨m, rfl, hm⟩
        exact Nat.cast_le.mpr (Nat.find_min' h hm)
    · rw [dite_eq_right h]
      have hemp : {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧ P_hit n} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, rfl, hm⟩; exact h ⟨m, hm⟩
      dsimp only [waitingTime]
      rw [hemp, sInf_empty]
  rw [h_sInf]
  constructor
  · intro heq
    by_cases h : ∃ m : ℕ, P_hit m
    · rw [dite_eq_left h] at heq
      have hfind : Nat.find h = n := Nat.cast_injective heq
      have hge : r ≤ nonoverlapRuns k n X ω := hfind ▸ Nat.find_spec h
      have hmin : ∀ m < n, nonoverlapRuns k m X ω < r := fun m hm ↦
        Nat.lt_of_not_ge (Nat.find_min h (hfind ▸ hm))
      have hn_pos : 0 < n := by
        by_contra hn0
        obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn0
        dsimp only [P_hit, nonoverlapRuns, prefixWord] at hge
        simp at hge
        omega
      have hstep : nonoverlapRuns k n X ω ≤ nonoverlapRuns k (n - 1) X ω + 1 := by
        have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
        conv_lhs => rw [hn_eq]
        simpa [nonoverlapRuns, prefixWord_succ] using
          nonoverlapRunCount_append_singleton_le .B (X (n - 1) ω) k (prefixWord X (n - 1) ω)
      have hprev := hmin (n - 1) (Nat.sub_lt hn_pos Nat.one_pos)
      dsimp only [nonoverlapRuns] at hge hprev hstep
      refine ⟨by omega, fun u hu hlen ↦ ?_⟩
      obtain ⟨t, ht⟩ := hu
      have hu_eq : u = prefixWord X u.length ω := by
        have htake := congrArg (List.take u.length) ht
        rw [List.take_left] at htake
        have hlen_le : u.length ≤ n := by simpa using hlen.le
        have hpref := isPrefix_prefixWord_of_le X hlen_le ω
        obtain ⟨t', ht'⟩ := hpref
        have htake' := congrArg (List.take u.length) ht'
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake'
        exact htake.trans htake'.symm
      rw [hu_eq]
      exact hmin u.length (by simpa using hlen)
    · rw [dite_eq_right h] at heq
      exact absurd heq (ENat.natCast_ne_top n).symm
  · rintro ⟨hcnt, hpref⟩
    have h : ∃ m : ℕ, P_hit m := ⟨n, le_of_eq hcnt.symm⟩
    rw [dite_eq_left h]
    congr 1
    refine le_antisymm (Nat.find_min' h (le_of_eq hcnt.symm)) ?_
    by_contra hlt
    push Not at hlt
    have hm_lt : Nat.find h < n := hlt
    have hsub := hpref (prefixWord X (Nat.find h) ω)
      (isPrefix_prefixWord_of_le X hm_lt.le ω) (by simpa using hm_lt)
    exact (Nat.find_spec h).not_gt hsub

/-- Waiting-time / longest-run duality (`arXiv:2211.00774v2`, Section 1):
$\mathbf{P}(W_1^k \le n) = \mathbf{P}(L_n \ge k)$ for every $k \ge 1$ and $n \in \mathbb{N}$. -/
theorem prob_firstWaitingTime_le_eq_prob_le_longestRunRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 0 < k) (n : ℕ) (X : ℕ → Ω → TrialState) :
    P.real {ω | firstWaitingTime k X ω ≤ (n : ℕ∞)} = P.real {ω | k ≤ longestRunRV n X ω} := by
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, firstWaitingTime, waitingTime]
  constructor
  · intro hle
    by_cases h : ∃ m : ℕ, 1 ≤ nonoverlapRuns k m X ω
    · classical
      have hsInf : sInf {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧ 1 ≤ nonoverlapRuns k n X ω} =
          (Nat.find h : ℕ∞) := by
        refine le_antisymm (sInf_le ⟨Nat.find h, rfl, Nat.find_spec h⟩) (le_sInf ?_)
        rintro _ ⟨m, rfl, hm⟩
        exact Nat.cast_le.mpr (Nat.find_min' h hm)
      rw [hsInf, Nat.cast_le] at hle
      have h1 : 1 ≤ nonoverlapRuns k n X ω := by
        have hspec := Nat.find_spec h
        dsimp only [nonoverlapRuns] at hspec ⊢
        exact hspec.trans (List.nonoverlapRunCount_prefix_mono .B k
          (isPrefix_prefixWord_of_le X hle ω))
      dsimp [nonoverlapRuns, longestRunRV] at h1 ⊢
      rw [List.nonoverlapRunCount_eq_sum_runsOf_div] at h1
      by_contra hlt
      push Not at hlt
      have hzero : ((List.runsOf .B (prefixWord X n ω)).map (· / k)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        exact Nat.div_eq_of_lt ((List.le_longestRun_of_mem_runsOf hr).trans_lt hlt)
      omega
    · have hemp : {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧ 1 ≤ nonoverlapRuns k n X ω} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, rfl, hm⟩; exact h ⟨m, hm⟩
      rw [hemp, sInf_empty, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top n)
  · intro hge
    have hmem : .B ∈ prefixWord X n ω := by
      by_contra hnb
      have h0 : List.longestRun .B (prefixWord X n ω) = 0 :=
        (List.longestRun_eq_zero_iff .B (prefixWord X n ω)).mpr hnb
      dsimp [longestRunRV] at hge; omega
    have hrun := List.mem_runsOf_longestRun hmem
    have h1 : 1 ≤ nonoverlapRuns k n X ω := by
      dsimp [nonoverlapRuns]
      rw [List.nonoverlapRunCount_eq_sum_runsOf_div]
      have hdiv : 1 ≤ List.longestRun .B (prefixWord X n ω) / k :=
        (Nat.div_self hk).symm.trans_le (Nat.div_le_div_right hge)
      exact hdiv.trans (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hrun, rfl⟩))
    exact sInf_le ⟨n, rfl, h1⟩

/-! ### 5. Section 1 Numerical Benchmark (`n = 40`) -/

/-- The 40-trial DNA-style sequence `DAAABBBBBCAABBBCCADBBBBCCDABBBBBBCACCDBB` from
Section 1 of `arXiv:2211.00774v2`. -/
def example40Word : List TrialState :=
  [.D, .A, .A, .A, .B, .B, .B, .B, .B, .C,
   .A, .A, .B, .B, .B, .C, .C, .A, .D, .B,
   .B, .B, .B, .C, .C, .D, .A, .B, .B, .B,
   .B, .B, .B, .C, .A, .C, .C, .D, .B, .B]

/-- Verification of all eleven run-pattern statistics reported in Section 1 of
`arXiv:2211.00774v2` on `example40Word`. -/
theorem example40_statistics :
    example40Word.length = 40 ∧
      List.nonoverlapRunCount .B 2 example40Word = 9 ∧
      List.nonoverlapRunCount .B 3 example40Word = 5 ∧
      List.longestRun .B example40Word = 6 ∧
      List.shortestRun .B example40Word = 2 ∧
      List.exactRunCount .B 2 example40Word = 1 ∧
      List.exactRunCount .B 3 example40Word = 1 ∧
      List.exactRunCount .B 4 example40Word = 1 ∧
      List.exactRunCount .B 5 example40Word = 1 ∧
      List.exactRunCount .B 6 example40Word = 1 ∧
      List.longestRunFreq .B example40Word = 1 ∧
      List.shortestRunFreq .B example40Word = 1 := by
  decide

end Papers.arxiv_2211_00774
