module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.OrderedControl
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.ZeroOne

/-!
# Stochastic Matching Model with Impatience and First Perfect Sampling Algorithm

This module formalizes Section 4.1 (`subsec:model`) and Section 4.2 (`subsec:firstalgo`) of
Masanet and Moyal (`arXiv:2202.09341v2`): the patience-profile state space `MatchingProfile V`,
admissible deterministic and randomized matching policies (`def:admissible`), the stochastic
recursive representation (`prop:SpSmatching`), domination by an infinite-server `D/GI/∞` queue
(`eq:recurYtilde`, `varphideux`, `eq:majrecPhi`), and Theorem 2 (`thm:perfectmatching`) in both
the bounded-patience regime (via Algorithm 2 and `prop_simuord`) and the general integrable
patience regime (via backward renovation, Kolmogorov's 0–1 law, and backward coalescence).

## Main declarations

* `Papers.arxiv_2202_09341.MatchingProfile`: patience-profile state space
  `List ({ r : ℝ // 0 < r } × V)` equipped with `TauCeti.instMeasurableSpaceList`.
* `Papers.arxiv_2202_09341.IsAdmissibleMatchingPolicy`,
  `Papers.arxiv_2202_09341.IsAdmissibleRandMatchingPolicy`: admissible matching policies
  (`def:admissible`).
* `Papers.arxiv_2202_09341.ageEntry`, `Papers.arxiv_2202_09341.matchingStep`,
  `Papers.arxiv_2202_09341.matchingRandStep`,
  `Papers.arxiv_2202_09341.measurable_uncurry_matchingStep`,
  `Papers.arxiv_2202_09341.measurable_uncurry_matchingRandStep`: SRS transition maps and joint
  measurability (`prop:SpSmatching`).
* `Papers.arxiv_2202_09341.r_eq_one_sub_one_eq_zero`,
  `Papers.arxiv_2202_09341.matchingStep_erases_le_one`: boundary reneging behavior at `r ≤ 1`.
* `Papers.arxiv_2202_09341.infServerStep`, `Papers.arxiv_2202_09341.maxPatience`,
  `Papers.arxiv_2202_09341.maxPatience_eq_zero_iff`,
  `Papers.arxiv_2202_09341.maxPatience_matchingStep_le`,
  `Papers.arxiv_2202_09341.isDominatedBy_matchingStep_infServerStep`: `D/GI/∞` domination.
* `Papers.arxiv_2202_09341.BoundedProfile`,
  `Papers.arxiv_2202_09341.thm_perfectmatching_bounded`,
  `Papers.arxiv_2202_09341.matchingRenovEvent`,
  `Papers.arxiv_2202_09341.matchingLimit`,
  `Papers.arxiv_2202_09341.matchingStationaryLaw`,
  `Papers.arxiv_2202_09341.thm_perfectmatching`: Theorem 2 (`thm:perfectmatching`) under
  standard Lean axioms.

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Section  (L527–600): `MatchingProfile`, `IsAdmissibleMatchingPolicy`,
    `IsAdmissibleRandMatchingPolicy`, `ageEntry`, `matchingStep`, `matchingRandStep`,
    `measurable_uncurry_matchingStep`, `measurable_uncurry_matchingRandStep`.
  * Section  (L602–680): `infServerStep`, `maxPatience`,
    `maxPatience_matchingStep_le`, `isDominatedBy_matchingStep_infServerStep`,
    `thm_perfectmatching_bounded`, `thm_perfectmatching`.

## Formalization notes

* Proof of Proposition  (L599): the source writes that couples whose
  remaining patience is "strictly less than 1" are erased and the rest decrease by `1`. An entry
  with remaining patience equal to `1` would then become `0 ∉ ℝ_+^*`, violating the state space
  `MatchingProfile V` and breaking `maxPatience⁻¹({0}) = {[]}`. Entries with remaining patience
  `≤ 1` must be erased (`r_eq_one_sub_one_eq_zero`, `matchingStep_erases_le_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_09341

section ModelAndStep

variable {V U : Type*}

/-- Patience-profile state space `𝕏 = {∅} ∪ ⋃_{q ≥ 1} (ℝ_+^* × V)^q` (`subsec:model`, L560),
modeled as `List ({ r : ℝ // 0 < r } × V)` with `TauCeti.instMeasurableSpaceList`. -/
abbrev MatchingProfile (V : Type*) := List ({ r : ℝ // 0 < r } × V)

/-- Admissible deterministic matching policy (`def:admissible`, L575–578) on compatibility graph
`G`: given the current profile `x` and incoming class `v`, returns `some idx` for a compatible
entry `x[idx]` whenever one exists, and `none` when no entry in `x` is adjacent to `v`. -/
def IsAdmissibleMatchingPolicy (G : SimpleGraph V)
    (Φ : MatchingProfile V → V → Option ℕ) : Prop :=
  ∀ (x : MatchingProfile V) (v : V),
    match Φ x v with
    | some idx => ∃ h : idx < x.length, G.Adj (x[idx]'h).2 v
    | none => ∀ e ∈ x, ¬ G.Adj e.2 v

/-- Definitional unfolding of `IsAdmissibleMatchingPolicy`. -/
theorem isAdmissibleMatchingPolicy_def (G : SimpleGraph V)
    (Φ : MatchingProfile V → V → Option ℕ) :
    IsAdmissibleMatchingPolicy G Φ =
      ∀ (x : MatchingProfile V) (v : V),
        match Φ x v with
        | some idx => ∃ h : idx < x.length, G.Adj (x[idx]'h).2 v
        | none => ∀ e ∈ x, ¬ G.Adj e.2 v := by rfl

/-- Equivalence characterization of `IsAdmissibleMatchingPolicy`. -/
@[simp]
theorem isAdmissibleMatchingPolicy_iff (G : SimpleGraph V)
    (Φ : MatchingProfile V → V → Option ℕ) :
    IsAdmissibleMatchingPolicy G Φ ↔
      ∀ (x : MatchingProfile V) (v : V),
        match Φ x v with
        | some idx => ∃ h : idx < x.length, G.Adj (x[idx]'h).2 v
        | none => ∀ e ∈ x, ¬ G.Adj e.2 v := by rfl

/-- Admissible randomized matching policy (`def:admissible`, L577) depending on the profile `x`,
incoming class `v`, and an independent auxiliary draw `u : U`. -/
def IsAdmissibleRandMatchingPolicy (G : SimpleGraph V)
    (Φ : MatchingProfile V → V → U → Option ℕ) : Prop :=
  ∀ u : U, IsAdmissibleMatchingPolicy G (fun x v ↦ Φ x v u)

/-- Equivalence characterization of `IsAdmissibleRandMatchingPolicy`. -/
@[simp]
theorem isAdmissibleRandMatchingPolicy_iff (G : SimpleGraph V)
    (Φ : MatchingProfile V → V → U → Option ℕ) :
    IsAdmissibleRandMatchingPolicy G Φ ↔
      ∀ u : U, IsAdmissibleMatchingPolicy G (fun x v ↦ Φ x v u) := by rfl

/-- One-step aging of a single buffer entry: retains the entry iff its remaining patience exceeds
`1`, decrementing its remaining patience by `1`. -/
noncomputable def ageEntry (e : { r : ℝ // 0 < r } × V) : Option ({ r : ℝ // 0 < r } × V) := by
  classical
  exact if h : 1 < e.1.1 then some (⟨e.1.1 - 1, sub_pos.mpr h⟩, e.2) else none

/-- Definitional unfolding of `ageEntry`. -/
theorem ageEntry_def (e : { r : ℝ // 0 < r } × V) :
    ageEntry e =
      @dite _ (1 < e.1.1) (Classical.propDecidable _)
        (fun h ↦ some (⟨e.1.1 - 1, sub_pos.mpr h⟩, e.2)) (fun _ ↦ none) := by rfl

/-- `ageEntry` decrements patience by `1` whenever `1 < e.1.1`. -/
theorem ageEntry_eq_some_of_gt_one {e : { r : ℝ // 0 < r } × V} (h : 1 < e.1.1) :
    ageEntry e = some (⟨e.1.1 - 1, sub_pos.mpr h⟩, e.2) := by
  classical
  unfold ageEntry; split_ifs; rfl

/-- `ageEntry` drops an entry whenever `e.1.1 ≤ 1`. -/
theorem ageEntry_eq_none_of_le_one {e : { r : ℝ // 0 < r } × V} (h : e.1.1 ≤ 1) :
    ageEntry e = none := by
  classical
  unfold ageEntry; split_ifs with hc
  · exact (not_lt.mpr h hc).elim
  · rfl

/-- Characterization of `ageEntry e = some e'`. -/
@[simp]
theorem ageEntry_eq_some_iff {e e' : { r : ℝ // 0 < r } × V} :
    ageEntry e = some e' ↔ ∃ h : 1 < e.1.1, e' = (⟨e.1.1 - 1, sub_pos.mpr h⟩, e.2) := by
  by_cases h : 1 < e.1.1
  · rw [ageEntry_eq_some_of_gt_one h, Option.some.injEq]
    exact ⟨fun heq ↦ ⟨h, heq.symm⟩, fun ⟨_, heq⟩ ↦ heq.symm⟩
  · rw [ageEntry_eq_none_of_le_one (not_lt.mp h)]
    exact ⟨by simp, fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- Boundary arithmetic witnessing why entries with patience `r = 1` must be erased rather than
retained: `1 - 1 = 0 ∉ ℝ_+^*` (correcting the "strictly less than 1" wording in the proof of
`prop:SpSmatching`). -/
theorem r_eq_one_sub_one_eq_zero {r : ℝ} (hr : r = 1) : r - 1 = 0 ∧ ¬ 0 < r - 1 := by
  subst hr; norm_num

/-- One-step SRS transition `f^Φ(x, (p, v))` (`prop:SpSmatching`): if `Φ x v = some idx`, erase
the matched entry `idx` and age the remaining entries; if `Φ x v = none`, age `x` and append
`(p - 1, v)` whenever `1 < p`. -/
noncomputable def matchingStep (Φ : MatchingProfile V → V → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V) : MatchingProfile V := by
  classical
  exact match Φ x inp.2 with
  | some idx => (x.eraseIdx idx).filterMap ageEntry
  | none =>
      x.filterMap ageEntry ++
        if h : (1 : ℝ) < (inp.1 : ℝ) then [(⟨(inp.1 : ℝ) - 1, sub_pos.mpr h⟩, inp.2)] else []

/-- Evaluation of `matchingStep` when the incoming item matches index `idx`. -/
theorem matchingStep_apply_some (Φ : MatchingProfile V → V → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V) {idx : ℕ} (h : Φ x inp.2 = some idx) :
    matchingStep Φ x inp = (x.eraseIdx idx).filterMap ageEntry := by
  classical
  unfold matchingStep; rw [h]

/-- Evaluation of `matchingStep` when the incoming item finds no match. -/
theorem matchingStep_apply_none (Φ : MatchingProfile V → V → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V) (h : Φ x inp.2 = none) :
    matchingStep Φ x inp =
      x.filterMap ageEntry ++
        @dite _ ((1 : ℝ) < (inp.1 : ℝ)) (Classical.propDecidable _)
          (fun hp ↦ [(⟨(inp.1 : ℝ) - 1, sub_pos.mpr hp⟩, inp.2)]) (fun _ ↦ []) := by
  classical
  unfold matchingStep; rw [h]

/-- `matchingStep` erases all entries with remaining patience `≤ 1` (including `r = 1`), yielding
`[]` whenever every buffered entry and the incoming item have patience `≤ 1`. -/
theorem matchingStep_erases_le_one (Φ : MatchingProfile V → V → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V)
    (hx : ∀ e ∈ x, e.1.1 ≤ 1) (hp : (inp.1 : ℝ) ≤ 1) :
    matchingStep Φ x inp = [] := by
  cases hΦ : Φ x inp.2 with
  | some idx =>
    rw [matchingStep_apply_some Φ x inp hΦ, List.filterMap_eq_nil_iff]
    exact fun e he ↦ ageEntry_eq_none_of_le_one (hx e (List.mem_of_mem_eraseIdx he))
  | none =>
    rw [matchingStep_apply_none Φ x inp hΦ,
      List.filterMap_eq_nil_iff.mpr fun e he ↦ ageEntry_eq_none_of_le_one (hx e he),
      List.nil_append]
    split_ifs with hlt
    · exact (not_lt.mpr hp hlt).elim
    · rfl

/-- Thin randomized SRS transition wrapper on `ℝ≥0 × V × U` for admissible policies depending on
an independent auxiliary draw `u : U` (`def:admissible` / `prop:SpSmatching`). -/
noncomputable def matchingRandStep (Φ : MatchingProfile V → V → U → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V × U) : MatchingProfile V :=
  matchingStep (fun x' v' ↦ Φ x' v' inp.2.2) x (inp.1, inp.2.1)

/-- Pointwise unfolding of `matchingRandStep`. -/
@[simp]
theorem matchingRandStep_apply (Φ : MatchingProfile V → V → U → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V × U) :
    matchingRandStep Φ x inp = matchingStep (fun x' v' ↦ Φ x' v' inp.2.2) x (inp.1, inp.2.1) := by
  rfl

end ModelAndStep

section Measurability

private lemma measurable_list_of_stratum {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Nonempty α]
    {F : List α × β → γ}
    (hF : ∀ n : ℕ, Measurable (fun p : (Fin n → α) × β ↦ F (List.ofFn p.1, p.2))) :
    Measurable F := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro s hs
  have hrec : ∀ (n : ℕ) (l : List α), l.length = n →
      List.ofFn (fun i : Fin n ↦ l.getD i.1 a₀) = l := by
    rintro n l rfl
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have heq : F ⁻¹' s =
      ⋃ n : ℕ, ({p : List α × β | p.1.length = n} ∩
        (fun p : List α × β ↦ ((fun i : Fin n ↦ p.1.getD i.1 a₀), p.2)) ⁻¹'
          ((fun q : (Fin n → α) × β ↦ F (List.ofFn q.1, q.2)) ⁻¹' s)) := by
    ext ⟨l, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨l.length, rfl, by simpa [hrec l.length l rfl] using h⟩,
      fun ⟨n, hn, h⟩ ↦ by subst hn; simpa [hrec l.length l rfl] using h⟩
  rw [heq]
  have hlen : Measurable (fun p : List α × β ↦ p.1.length) :=
    TauCeti.measurable_list_length.comp measurable_fst
  refine MeasurableSet.iUnion fun n ↦ ((measurableSet_singleton n).preimage hlen).inter
    ((hF n hs).preimage ((measurable_pi_iff.2 fun i : Fin n ↦
      (TauCeti.measurable_list_getD i.1 a₀).comp measurable_fst).prodMk measurable_snd))

private lemma measurable_list_cons {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × List α ↦ p.1 :: p.2) := by
  by_cases hα : Nonempty α
  · change Measurable ((fun q : List α × α ↦ q.2 :: q.1) ∘ Prod.swap)
    refine (measurable_list_of_stratum fun n ↦ ?_).comp measurable_swap
    have hcons : (fun q : (Fin n → α) × α ↦ q.2 :: List.ofFn q.1) =
        List.ofFn ∘ (fun q : (Fin n → α) × α ↦ Fin.cons q.2 q.1) := by
      ext ⟨g, a⟩; simp [List.ofFn_succ]
    rw [hcons]
    refine TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.2 fun i ↦
      Fin.cases (by simpa using measurable_snd)
        (fun j ↦ (measurable_pi_apply j).comp measurable_fst) i)
  · have : IsEmpty α := not_nonempty_iff.mp hα
    intro s _; convert MeasurableSet.empty; exact Set.eq_empty_of_isEmpty _

private lemma measurable_list_append {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : List α × List α ↦ p.1 ++ p.2) := by
  by_cases hα : Nonempty α
  · refine measurable_list_of_stratum fun n ↦ ?_
    induction n with
    | zero => simpa using (measurable_snd : Measurable (fun p : (Fin 0 → α) × List α ↦ p.2))
    | succ n ih =>
      have hsucc : (fun p : (Fin (n + 1) → α) × List α ↦ List.ofFn p.1 ++ p.2) =
          (fun q : α × List α ↦ q.1 :: q.2) ∘ (fun p : (Fin (n + 1) → α) × List α ↦
            (p.1 0, List.ofFn (fun i : Fin n ↦ p.1 i.succ) ++ p.2)) := by
        ext ⟨g, l⟩; simp [List.ofFn_succ]
      rw [hsucc]
      exact measurable_list_cons.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
        (ih.comp ((measurable_pi_iff.2 fun i ↦
          (measurable_pi_apply i.succ).comp measurable_fst).prodMk measurable_snd)))
  · have : IsEmpty α := not_nonempty_iff.mp hα
    rw [show (fun p : List α × List α ↦ p.1 ++ p.2) = fun _ ↦ [] by
      ext ⟨l₁, l₂⟩; cases l₁ with
      | nil => cases l₂ with | nil => rfl | cons a _ => exact isEmptyElim a
      | cons a _ => exact isEmptyElim a]
    exact measurable_const

private lemma measurable_list_eraseIdx {α : Type*} [MeasurableSpace α] (idx : ℕ) :
    Measurable (fun l : List α ↦ l.eraseIdx idx) := by
  refine TauCeti.measurable_from_list_iff.2 fun n ↦ ?_
  induction n generalizing idx with
  | zero =>
    rw [show (fun g : Fin 0 → α ↦ (List.ofFn g).eraseIdx idx) = fun _ ↦ [] by ext g; simp]
    exact measurable_const
  | succ n ih =>
    cases idx with
    | zero =>
      rw [show (fun g : Fin (n + 1) → α ↦ (List.ofFn g).eraseIdx 0) =
          List.ofFn ∘ (fun g : Fin (n + 1) → α ↦ fun i : Fin n ↦ g i.succ) by
        ext g; simp [List.ofFn_succ]]
      exact TauCeti.measurable_list_ofFn.comp
        (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ)
    | succ k =>
      rw [show (fun g : Fin (n + 1) → α ↦ (List.ofFn g).eraseIdx (k + 1)) =
          (fun q : α × List α ↦ q.1 :: q.2) ∘ (fun g : Fin (n + 1) → α ↦
            (g 0, (List.ofFn (fun i : Fin n ↦ g i.succ)).eraseIdx k)) by
        ext g; simp [List.ofFn_succ]]
      exact measurable_list_cons.comp ((measurable_pi_apply 0).prodMk
        ((ih k).comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ)))

private lemma measurable_list_filterMap_ageEntry {V : Type*} [MeasurableSpace V] :
    Measurable (List.filterMap (ageEntry (V := V))) := by
  classical
  refine TauCeti.measurable_from_list_iff.2 fun n ↦ ?_
  induction n with
  | zero =>
    rw [show (fun g : Fin 0 → { r : ℝ // 0 < r } × V ↦ (List.ofFn g).filterMap ageEntry) =
        fun _ ↦ [] by ext g; simp]
    exact measurable_const
  | succ n ih =>
    let tail : (Fin (n + 1) → { r : ℝ // 0 < r } × V) → MatchingProfile V :=
      fun g ↦ (List.ofFn (fun i : Fin n ↦ g i.succ)).filterMap ageEntry
    have htail : Measurable tail :=
      ih.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ)
    have hr : Measurable (fun g : Fin (n + 1) → { r : ℝ // 0 < r } × V ↦ (g 0).1.1) :=
      measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply 0))
    have hcond : MeasurableSet {g : Fin (n + 1) → { r : ℝ // 0 < r } × V | 1 < (g 0).1.1} :=
      measurableSet_lt measurable_const hr
    let head : (Fin (n + 1) → { r : ℝ // 0 < r } × V) → { r : ℝ // 0 < r } × V :=
      fun g ↦ (⟨if 1 < (g 0).1.1 then (g 0).1.1 - 1 else 1, by
        split_ifs with h
        · exact sub_pos.mpr h
        · exact zero_lt_one⟩, (g 0).2)
    have hhead : Measurable head :=
      (Measurable.subtype_mk (Measurable.ite hcond (hr.sub measurable_const)
        measurable_const)).prodMk (measurable_snd.comp (measurable_pi_apply 0))
    rw [show (fun g : Fin (n + 1) → { r : ℝ // 0 < r } × V ↦ (List.ofFn g).filterMap ageEntry) =
        fun g ↦ if 1 < (g 0).1.1 then head g :: tail g else tail g by
      ext g; rw [List.ofFn_succ, List.filterMap_cons]
      by_cases h : 1 < (g 0).1.1
      · rw [ageEntry_eq_some_of_gt_one h, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        simp [head, tail, h]
      · rw [ageEntry_eq_none_of_le_one (not_lt.mp h), ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]]
    exact Measurable.ite hcond (measurable_list_cons.comp (hhead.prodMk htail)) htail

private lemma measurableSet_option_singleton (o : Option ℕ) :
    MeasurableSet ({o} : Set (Option ℕ)) := by
  cases o with
  | none => exact Option.measurableSet_none
  | some idx =>
    rw [show ({some idx} : Set (Option ℕ)) = some '' ({idx} : Set ℕ) by ext x; simp]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton idx)

private lemma measurable_matchingStep_core {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {xF : Ω → MatchingProfile V} (hxF : Measurable xF)
    {pF : Ω → ℝ≥0} (hpF : Measurable pF) {vF : Ω → V} (hvF : Measurable vF)
    {cF : Ω → Option ℕ} (hcF : Measurable cF)
    {G : Ω → MatchingProfile V}
    (hG : ∀ ω, G ω = matchingStep (fun _ _ ↦ cF ω) (xF ω) (pF ω, vF ω)) :
    Measurable G := by
  classical
  have hpR : Measurable (fun ω ↦ (pF ω : ℝ)) := measurable_subtype_coe.comp hpF
  have hcond : MeasurableSet {ω | (1 : ℝ) < (pF ω : ℝ)} := measurableSet_lt measurable_const hpR
  let fNone : Ω → MatchingProfile V := fun ω ↦ (xF ω).filterMap ageEntry ++
    if (1 : ℝ) < (pF ω : ℝ) then
      [(⟨if (1 : ℝ) < (pF ω : ℝ) then (pF ω : ℝ) - 1 else 1, by
        split_ifs with h
        · exact sub_pos.mpr h
        · exact zero_lt_one⟩, vF ω)]
    else []
  have hval : Measurable (fun ω ↦
      ((⟨if (1 : ℝ) < (pF ω : ℝ) then (pF ω : ℝ) - 1 else 1, by
        split_ifs with h
        · exact sub_pos.mpr h
        · exact zero_lt_one⟩, vF ω) :
        { r : ℝ // 0 < r } × V)) :=
    (Measurable.subtype_mk (Measurable.ite hcond (hpR.sub measurable_const)
      measurable_const)).prodMk hvF
  have hfNone : Measurable fNone :=
    measurable_list_append.comp ((measurable_list_filterMap_ageEntry.comp hxF).prodMk
      (Measurable.ite hcond (measurable_list_cons.comp (hval.prodMk measurable_const))
        measurable_const))
  have hfSome : ∀ idx : ℕ, Measurable (fun ω ↦ ((xF ω).eraseIdx idx).filterMap ageEntry) :=
    fun idx ↦ measurable_list_filterMap_ageEntry.comp ((measurable_list_eraseIdx idx).comp hxF)
  intro s hs
  have heq : G ⁻¹' s = (cF ⁻¹' {none} ∩ fNone ⁻¹' s) ∪
      ⋃ idx : ℕ, (cF ⁻¹' {some idx} ∩
        (fun ω ↦ ((xF ω).eraseIdx idx).filterMap ageEntry) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_iUnion, hG ω]
    cases hc : cF ω with
    | none =>
      simp only [true_and, reduceCtorEq, false_and, exists_false, or_false]
      rw [matchingStep_apply_none _ _ _ rfl]
      rw [show ((xF ω).filterMap ageEntry ++
            @dite _ ((1 : ℝ) < (pF ω : ℝ)) (Classical.propDecidable _)
              (fun hp ↦ [(⟨(pF ω : ℝ) - 1, sub_pos.mpr hp⟩, vF ω)]) (fun _ ↦ [])) = fNone ω by
        dsimp only [fNone]; by_cases hp : (1 : ℝ) < (pF ω : ℝ) <;> simp [hp]]
    | some idx =>
      simp only [reduceCtorEq, false_and, Option.some.injEq, false_or]
      rw [matchingStep_apply_some _ _ _ rfl]
      exact ⟨fun h ↦ ⟨idx, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  rw [heq]
  exact (((measurableSet_option_singleton none).preimage hcF).inter (hfNone hs)).union
    (MeasurableSet.iUnion fun idx ↦
      ((measurableSet_option_singleton (some idx)).preimage hcF).inter (hfSome idx hs))

/-- **Proposition 3 (`prop:SpSmatching` of `arXiv:2202.09341v2`)**: joint measurability of
`matchingStep Φ` on `MatchingProfile V × (ℝ≥0 × V)` for any measurable policy `Φ`. -/
theorem measurable_uncurry_matchingStep {V : Type*} [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable (Function.uncurry (matchingStep Φ)) := by
  refine measurable_matchingStep_core measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)
    (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) fun ⟨x, p, v⟩ ↦ ?_
  cases h : Φ x v with
  | none =>
    rw [Function.uncurry_apply_pair, matchingStep_apply_none _ _ _ h,
      matchingStep_apply_none _ _ _ h]
    simp only [Function.comp_apply]
  | some idx =>
    rw [Function.uncurry_apply_pair, matchingStep_apply_some _ _ _ h,
      matchingStep_apply_some _ _ _ h]

/-- Joint measurability of the randomized matching step `matchingRandStep Φ` on
`MatchingProfile V × (ℝ≥0 × V × U)` (`prop:SpSmatching` with independent auxiliary draw `U`). -/
theorem measurable_uncurry_matchingRandStep {V U : Type*} [MeasurableSpace V] [MeasurableSpace U]
    {Φ : MatchingProfile V → V → U → Option ℕ}
    (hΦ : Measurable (fun p : (MatchingProfile V × V) × U ↦ Φ p.1.1 p.1.2 p.2)) :
    Measurable (Function.uncurry (matchingRandStep Φ)) := by
  have hcF : Measurable (fun p : MatchingProfile V × (ℝ≥0 × V × U) ↦ Φ p.1 p.2.2.1 p.2.2.2) :=
    hΦ.comp ((measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine measurable_matchingStep_core measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hcF fun ⟨x, p, v, u⟩ ↦ ?_
  rw [Function.uncurry_apply_pair, matchingRandStep_apply]
  cases h : Φ x v u with
  | none =>
    rw [matchingStep_apply_none _ _ _ h, matchingStep_apply_none _ _ _ rfl]
    simp only [Function.comp_apply]
  | some idx => rw [matchingStep_apply_some _ _ _ h, matchingStep_apply_some _ _ _ rfl]

end Measurability

section InfiniteServerControl

variable {V U : Type*}

/-- One-step recursion `g(y, (p, v)) = [max(y, p) - 1]^+` of the dominating `D/GI/∞` queue
(`eq:recurYtilde`, L609). -/
def infServerStep (y : ℝ≥0) (inp : ℝ≥0 × V) : ℝ≥0 :=
  max y inp.1 - 1

/-- Definitional unfolding of `infServerStep`. -/
theorem infServerStep_def : (infServerStep (V := V)) = fun y inp ↦ max y inp.1 - 1 := by rfl

/-- Pointwise evaluation of `infServerStep`. -/
@[simp]
theorem infServerStep_apply (y : ℝ≥0) (inp : ℝ≥0 × V) :
    infServerStep y inp = max y inp.1 - 1 := by rfl

/-- Monotonicity of `infServerStep · inp` in the queue state `y`. -/
theorem monotone_infServerStep (inp : ℝ≥0 × V) :
    Monotone (fun y : ℝ≥0 ↦ infServerStep y inp) := fun _ _ hxy ↦
  tsub_le_tsub_right (max_le_max_right inp.1 hxy) 1

/-- Joint measurability of `infServerStep`. -/
theorem measurable_uncurry_infServerStep [MeasurableSpace V] :
    Measurable (Function.uncurry (infServerStep (V := V))) :=
  (measurable_fst.max (measurable_fst.comp measurable_snd)).sub measurable_const

/-- Maximum remaining patience `φ(x) ∈ ℝ≥0` of a patience profile `x` (`varphideux`, L661–666):
`0` on `[]` and the maximum of the first coordinates otherwise. -/
def maxPatience : MatchingProfile V → ℝ≥0
  | [] => 0
  | e :: xs => max (NNReal.mk e.1.1 e.1.2.le) (maxPatience xs)

/-- `maxPatience` of the empty profile is `0`. -/
@[simp]
theorem maxPatience_nil : maxPatience ([] : MatchingProfile V) = 0 := by rfl

/-- `maxPatience` on a cons list. -/
@[simp]
theorem maxPatience_cons (e : { r : ℝ // 0 < r } × V) (xs : MatchingProfile V) :
    maxPatience (e :: xs) = max (NNReal.mk e.1.1 e.1.2.le) (maxPatience xs) := by rfl

/-- `maxPatience` distributes over list concatenation as `max`. -/
theorem maxPatience_append (xs ys : MatchingProfile V) :
    maxPatience (xs ++ ys) = max (maxPatience xs) (maxPatience ys) := by
  induction xs with
  | nil => simp
  | cons e xs ih => simp only [List.cons_append, maxPatience_cons, ih, max_assoc]

/-- Upper-bound characterization of `maxPatience x ≤ c`. -/
theorem maxPatience_le_iff {x : MatchingProfile V} {c : ℝ≥0} :
    maxPatience x ≤ c ↔ ∀ e ∈ x, e.1.1 ≤ (c : ℝ) := by
  induction x with
  | nil => simp
  | cons e xs ih =>
    rw [maxPatience_cons, max_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, h2⟩⟩

/-- Exact characterization of the zero fiber of `maxPatience`: `φ(x) = 0 ↔ x = []`. -/
theorem maxPatience_eq_zero_iff (x : MatchingProfile V) :
    maxPatience x = 0 ↔ x = [] := by
  cases x with
  | nil => simp
  | cons e xs =>
    simp only [maxPatience_cons, reduceCtorEq, iff_false]
    intro h0
    have hle : e.1.1 ≤ 0 := by
      exact_mod_cast (h0 ▸ le_max_left _ _ : NNReal.mk e.1.1 e.1.2.le ≤ 0)
    linarith [e.1.2]

/-- Preimage of `{0}` under `maxPatience` is `{[]}`. -/
theorem maxPatience_preimage_zero :
    (maxPatience (V := V)) ⁻¹' {(0 : ℝ≥0)} = {([] : MatchingProfile V)} := by
  ext x; simp [maxPatience_eq_zero_iff]

/-- Measurability of `maxPatience` on `MatchingProfile V`. -/
theorem measurable_maxPatience [MeasurableSpace V] :
    Measurable (maxPatience (V := V)) := by
  refine TauCeti.measurable_from_list_iff.2 fun n ↦ ?_
  induction n with
  | zero =>
    have h0 : (fun g : Fin 0 → { r : ℝ // 0 < r } × V ↦ maxPatience (List.ofFn g)) =
        fun _ ↦ 0 := by ext g; simp
    rw [h0]; exact measurable_const
  | succ n ih =>
    have hsucc : (fun g : Fin (n + 1) → { r : ℝ // 0 < r } × V ↦ maxPatience (List.ofFn g)) =
        fun g ↦ max (NNReal.mk (g 0).1.1 (g 0).1.2.le)
          (maxPatience (List.ofFn (fun i : Fin n ↦ g i.succ))) := by
      ext g; simp [List.ofFn_succ]
    rw [hsucc]
    exact (Measurable.subtype_mk
      (measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply 0)))).max
      (ih.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.succ))

private lemma maxPatience_filterMap_ageEntry_le (x : MatchingProfile V) :
    maxPatience (x.filterMap ageEntry) ≤ maxPatience x - 1 := by
  rw [maxPatience_le_iff]
  intro e' he'
  obtain ⟨e, hex, hage⟩ := List.mem_filterMap.mp he'
  obtain ⟨_, rfl⟩ := ageEntry_eq_some_iff.mp hage
  have hle : e.1.1 ≤ (maxPatience x : ℝ) := maxPatience_le_iff.mp le_rfl e hex
  simpa only [NNReal.coe_sub_def, NNReal.coe_one] using
    le_trans (sub_le_sub_right hle 1) (le_max_left _ _)

/-- **Inequality `eq:majrecPhi` (L674)**: `φ(f^Φ(x, (p, v))) ≤ [max(φ(x), p) - 1]^+`. -/
theorem maxPatience_matchingStep_le (Φ : MatchingProfile V → V → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V) :
    maxPatience (matchingStep Φ x inp) ≤ infServerStep (maxPatience x) inp := by
  cases hΦ : Φ x inp.2 with
  | some idx =>
    rw [matchingStep_apply_some Φ x inp hΦ, infServerStep_apply]
    have herase : maxPatience (x.eraseIdx idx) ≤ maxPatience x :=
      maxPatience_le_iff.mpr fun e he ↦
        maxPatience_le_iff.mp le_rfl e (List.mem_of_mem_eraseIdx he)
    exact (maxPatience_filterMap_ageEntry_le (x.eraseIdx idx)).trans
      (tsub_le_tsub_right (herase.trans (le_max_left _ _)) 1)
  | none =>
    rw [matchingStep_apply_none Φ x inp hΦ, maxPatience_append, infServerStep_apply]
    refine max_le ((maxPatience_filterMap_ageEntry_le x).trans
      (tsub_le_tsub_right (le_max_left _ _) 1)) ?_
    split_ifs with hp
    · rw [maxPatience_cons, maxPatience_nil, max_eq_left zero_le, ← NNReal.coe_le_coe]
      have hle : (inp.1 : ℝ) ≤ (max (maxPatience x) inp.1 : ℝ≥0) := by
        exact_mod_cast le_max_right (maxPatience x) inp.1
      simpa only [NNReal.coe_mk, NNReal.coe_sub_def, NNReal.coe_one] using
        le_trans (sub_le_sub_right hle 1) (le_max_left _ _)
    · rw [maxPatience_nil]; exact zero_le

/-- Randomized counterpart of `eq:majrecPhi`: `φ(matchingRandStep Φ x (p, v, u)) ≤ g(φ(x), p)`. -/
theorem maxPatience_matchingRandStep_le (Φ : MatchingProfile V → V → U → Option ℕ)
    (x : MatchingProfile V) (inp : ℝ≥0 × V × U) :
    maxPatience (matchingRandStep Φ x inp) ≤ infServerStep (maxPatience x) (inp.1, inp.2.1) :=
  maxPatience_matchingStep_le (fun x' v' ↦ Φ x' v' inp.2.2) x (inp.1, inp.2.1)

/-- Ordered domination of `matchingStep Φ` by `infServerStep` relative to `(ℝ≥0, maxPatience, id)`
(proof of Theorem 2, L676–678). -/
theorem isDominatedBy_matchingStep_infServerStep (Φ : MatchingProfile V → V → Option ℕ)
    (inp : ℝ≥0 × V) :
    IsDominatedBy maxPatience id
      (fun x ↦ matchingStep Φ x inp) (fun y ↦ infServerStep y inp) := by
  rw [isDominatedBy_iff]
  intro x y hxy
  exact (maxPatience_matchingStep_le Φ x inp).trans (monotone_infServerStep inp hxy)

end InfiniteServerControl

section BoundedPatienceTheorem

variable {V : Type*}

private lemma map_eval_twoSidedIID [MeasurableSpace V] (μ : Measure (ℝ≥0 × V))
    [IsProbabilityMeasure μ] (i : ℤ) :
    (twoSidedIID μ).map (fun v : ℤ → ℝ≥0 × V ↦ v i) = μ := by
  rw [twoSidedIID_def]; exact Measure.infinitePi_map_eval (fun _ ↦ μ) i

private lemma twoSidedIID_preimage_eval [MeasurableSpace V] (μ : Measure (ℝ≥0 × V))
    [IsProbabilityMeasure μ] (i : ℤ) {S : Set (ℝ≥0 × V)} (hS : MeasurableSet S) :
    twoSidedIID μ ((fun v : ℤ → ℝ≥0 × V ↦ v i) ⁻¹' S) = μ S := by
  have h := congrArg (fun ν : Measure (ℝ≥0 × V) ↦ ν S) (map_eval_twoSidedIID μ i)
  rwa [Measure.map_apply (measurable_pi_apply i) hS] at h

/-- Subspace of patience profiles whose remaining patiences are all bounded by `m : ℝ≥0`. -/
abbrev BoundedProfile (V : Type*) (m : ℝ≥0) := { x : MatchingProfile V // maxPatience x ≤ m }

/-- Clamped matching step preserving `BoundedProfile V m`. -/
noncomputable def boundedMatchingStep (Φ : MatchingProfile V → V → Option ℕ) (m : ℝ≥0)
    (x : BoundedProfile V m) (inp : ℝ≥0 × V) : BoundedProfile V m :=
  ⟨matchingStep Φ x.1 (min inp.1 m, inp.2),
    (maxPatience_matchingStep_le Φ x.1 (min inp.1 m, inp.2)).trans
      (tsub_le_self.trans (max_le x.2 (min_le_right _ _)))⟩

private lemma measurable_uncurry_boundedMatchingStep [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ)) (m : ℝ≥0) :
    Measurable (Function.uncurry (boundedMatchingStep Φ m)) := by
  refine Measurable.subtype_mk ?_
  change Measurable (Function.uncurry (matchingStep Φ) ∘
    (fun p : BoundedProfile V m × (ℝ≥0 × V) ↦ (p.1.1, (min p.2.1 m, p.2.2))))
  exact (measurable_uncurry_matchingStep hΦ).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_snd).min measurable_const).prodMk
        (measurable_snd.comp measurable_snd)))

private lemma ae_all_le_of_measure_eq_one [MeasurableSpace V]
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ] {m : ℝ≥0}
    (hbd : μ {inp : ℝ≥0 × V | inp.1 ≤ m} = 1) :
    ∀ᵐ v ∂twoSidedIID μ, ∀ n : ℤ, (v n).1 ≤ m := by
  rw [ae_all_iff]
  intro n
  have hmeas : MeasurableSet ({inp : ℝ≥0 × V | inp.1 ≤ m} : Set (ℝ≥0 × V)) :=
    measurableSet_le measurable_fst measurable_const
  exact ae_iff.mpr ((prob_compl_eq_zero_iff (hmeas.preimage (measurable_pi_apply n))).mpr
    ((twoSidedIID_preimage_eval μ n hmeas).trans hbd))

private lemma srsStepN_infServerStep_le_of_all_le (m : ℝ≥0) {v : ℤ → ℝ≥0 × V}
    (hv : ∀ n : ℤ, (v n).1 ≤ m) (k : ℤ) (n : ℕ) {y : ℝ≥0} (hy : y ≤ m) :
    srsStepN infServerStep v k n y ≤ m := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [srsStepN_succ, infServerStep_apply]; exact tsub_le_self.trans (max_le ih (hv _))

private lemma srsStepN_infServerStep_sub_le (v : ℤ → ℝ≥0 × V) (k : ℤ) (r : ℕ) (y : ℝ≥0)
    (h1 : ∀ j < r, (v (k + (j : ℤ))).1 ≤ 1) :
    srsStepN infServerStep v k r y ≤ y - (r : ℝ≥0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [srsStepN_succ, infServerStep_apply]
    have hmax := tsub_le_tsub_right (max_le_max (ih fun j hj ↦ h1 j (Nat.lt_succ_of_lt hj))
      (h1 r (Nat.lt_succ_self r))) 1
    have hmax1 : max (y - (r : ℝ≥0)) 1 - 1 = (y - (r : ℝ≥0)) - 1 := by
      by_cases h : y - (r : ℝ≥0) ≤ 1
      · rw [max_eq_right h, tsub_self, tsub_eq_zero_of_le h]
      · rw [max_eq_left (le_of_not_ge h)]
    rw [hmax1, tsub_tsub, ← Nat.cast_succ] at hmax
    exact hmax

private lemma srsStepN_infServerStep_le_max_sub (m : ℝ≥0) {v : ℤ → ℝ≥0 × V}
    (hv : ∀ n : ℤ, (v n).1 ≤ m) (n : ℕ) (y : ℝ≥0) :
    srsStepN infServerStep v 0 n y ≤ max (y - (n : ℝ≥0)) m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [srsStepN_succ, infServerStep_apply]
    have h1 : max (srsStepN infServerStep v 0 n y) (v (0 + (n : ℤ))).1 ≤ max (y - (n : ℝ≥0)) m :=
      max_le ih ((hv _).trans (le_max_right _ _))
    have h2 : max (y - (n : ℝ≥0)) m - 1 ≤ max ((y - (n : ℝ≥0)) - 1) m := by
      refine tsub_le_iff_right.mpr (max_le ?_ ((le_max_right _ _).trans le_self_add))
      calc y - (n : ℝ≥0) ≤ (y - (n : ℝ≥0) - 1) + 1 := le_tsub_add
        _ ≤ max (y - (n : ℝ≥0) - 1) m + 1 := by gcongr; exact le_max_left _ _
    rw [tsub_tsub, ← Nat.cast_succ] at h2
    exact (tsub_le_tsub_right h1 1).trans h2

/-- Almost-sure finiteness of the hitting time of `0` from `m` for `infServerStep` when
`μ {inp | inp.1 ≤ m} = 1` and `0 < μ {inp | inp.1 ≤ 1}` (via independent `K`-blocks and the
second Borel–Cantelli lemma). -/
theorem twoSidedIID_infServerStep_hittingSteps_lt_top_of_ae_le [MeasurableSpace V]
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ] {m : ℝ≥0}
    (hbd : μ {inp : ℝ≥0 × V | inp.1 ≤ m} = 1)
    (hpos : 0 < μ {inp : ℝ≥0 × V | inp.1 ≤ 1}) :
    twoSidedIID μ {v | srsHittingSteps infServerStep v 0 0 m < ⊤} = 1 := by
  let K : ℕ := Nat.ceil (m : ℝ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hm_le_K : m ≤ (K : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; dsimp only [K]; push_cast; linarith [Nat.le_ceil (m : ℝ)]
  let S₀ : Set (ℝ≥0 × V) := {inp : ℝ≥0 × V | inp.1 ≤ 1}
  have hS_meas : MeasurableSet S₀ := measurableSet_le measurable_fst measurable_const
  let coord : ℕ × Fin K → ℤ := fun p ↦ ((p.1 * K + p.2.1 : ℕ) : ℤ)
  have hcoord_inj : Function.Injective coord := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    have hnat : k₁ * K + j₁.1 = k₂ * K + j₂.1 := by dsimp only [coord] at heq; exact_mod_cast heq
    have hk : k₁ = k₂ := by
      have hdiv : ∀ (k : ℕ) (j : Fin K), (k * K + j.1) / K = k := fun k j ↦ by
        rw [Nat.mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt j.2, add_zero]
      rw [← hdiv k₁ j₁, ← hdiv k₂ j₂, hnat]
    subst hk; exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hnat))
  let E : ℕ → Set (ℤ → ℝ≥0 × V) := fun k ↦ ⋂ j : Fin K, {v | v (coord (k, j)) ∈ S₀}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    MeasurableSet.iInter fun j ↦ hS_meas.preimage (measurable_pi_apply (coord (k, j)))
  have hgrid := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1.precomp hcoord_inj
  have hbiInter : ∀ s : Finset ℕ, twoSidedIID μ (⋂ k ∈ s, E k) = ∏ k ∈ s, (μ S₀) ^ K := by
    intro s
    have hset : (⋂ k ∈ s, E k) = ⋂ p ∈ (s ×ˢ (Finset.univ : Finset (Fin K))),
        (fun v : ℤ → ℝ≥0 × V ↦ v (coord p)) ⁻¹' S₀ := by
      ext v
      simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.forall]
      exact ⟨fun h a b ha ↦ h a ha b, fun h a ha b ↦ h a b ha⟩
    rw [hset, hgrid.measure_inter_preimage_eq_mul (s ×ˢ Finset.univ) (sets := fun _ ↦ S₀)
      (fun _ _ ↦ hS_meas)]
    simp_rw [twoSidedIID_preimage_eval μ _ hS_meas]; rw [Finset.prod_product]; simp
  have hE_prob : ∀ k : ℕ, twoSidedIID μ (E k) = (μ S₀) ^ K := fun k ↦ by simpa using hbiInter {k}
  have hlimsup1 : twoSidedIID μ (limsup E atTop) = 1 :=
    measure_limsup_eq_one hE_meas
      ((iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦ by simp_rw [hE_prob]; exact hbiInter s)
      (by simp_rw [hE_prob]; exact ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero K hpos.ne'))
  have hlimsup_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]; simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hae_hit : ∀ᵐ v ∂twoSidedIID μ, srsHittingSteps infServerStep v 0 0 m < ⊤ := by
    filter_upwards [ae_all_le_of_measure_eq_one μ hbd,
      ae_iff.mpr ((prob_compl_eq_zero_iff hlimsup_meas).mpr hlimsup1)] with v hv hlim
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hlim
    obtain ⟨k, _, hvk⟩ := hlim 0
    rw [srsHittingSteps_lt_top_iff]
    refine ⟨k * K + K, ?_⟩
    rw [srsStepN_add, zero_add]
    have hyk := srsStepN_infServerStep_le_of_all_le m hv 0 (k * K) (le_rfl : m ≤ m)
    have hblk : ∀ j < K, (v (((k * K : ℕ) : ℤ) + (j : ℤ))).1 ≤ 1 := fun j hj ↦ by
      simpa only [Set.mem_ofPred_eq, coord, S₀, Nat.cast_add] using Set.mem_iInter.mp hvk ⟨j, hj⟩
    have hstep := srsStepN_infServerStep_sub_le v ((k * K : ℕ) : ℤ) K
      (srsStepN infServerStep v 0 (k * K) m) hblk
    rwa [tsub_eq_zero_of_le (hyk.trans hm_le_K), le_zero_iff] at hstep
  exact (prob_compl_eq_zero_iff
    (measurableSet_srsHittingSteps_lt_top measurable_uncurry_infServerStep 0 0 m)).mp
    (ae_iff.mp hae_hit)

private lemma map_srsKernel_boundedMatchingStep [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ] {m : ℝ≥0}
    (hbd : μ {inp : ℝ≥0 × V | inp.1 ≤ m} = 1) (x : BoundedProfile V m) :
    (srsKernel (boundedMatchingStep Φ m) (measurable_uncurry_boundedMatchingStep hΦ m) μ x).map
        Subtype.val =
      srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ x.1 := by
  have hmeas_b : Measurable (boundedMatchingStep Φ m x) :=
    (measurable_uncurry_boundedMatchingStep hΦ m).comp (measurable_const.prodMk measurable_id)
  rw [srsKernel_apply, srsKernel_apply, Measure.map_map measurable_subtype_coe hmeas_b]
  refine Measure.map_congr ?_
  filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff
    (measurableSet_le measurable_fst measurable_const)).mpr hbd)] with inp hinp
  simp only [Function.comp_apply, boundedMatchingStep, min_eq_left hinp]

private lemma invariant_measure_gt_maxPatience_eq_zero [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ] {m : ℝ≥0}
    (hbd : μ {inp : ℝ≥0 × V | inp.1 ≤ m} = 1)
    {π' : Measure (MatchingProfile V)} [IsProbabilityMeasure π']
    (hinv' : (srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ).Invariant π') :
    π' {z : MatchingProfile V | m < maxPatience z} = 0 := by
  let κ := srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ
  let B : Set (MatchingProfile V) := {z | m < maxPatience z}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_maxPatience
  have hpt : ∀ z : MatchingProfile V, Tendsto (fun n : ℕ ↦ (κ ^ n) z B) atTop (𝓝 0) := by
    intro z
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (maxPatience z : ℝ)) fun n hn ↦ ?_
    rw [srsKernel_pow_apply _ _ μ 0 n z,
      Measure.map_apply (measurable_srsStepN (measurable_uncurry_matchingStep hΦ) 0 n z) hB]
    have hzero : ∀ᵐ v ∂twoSidedIID μ, srsStepN (matchingStep Φ) v 0 n z ∉ B := by
      filter_upwards [ae_all_le_of_measure_eq_one μ hbd] with v hv
      have hdom := srsStepN_le_of_isDominatedBy
        (isDominatedBy_matchingStep_infServerStep Φ) v 0 n
        (le_rfl : maxPatience z ≤ maxPatience z)
      have hbound := srsStepN_infServerStep_le_max_sub m hv n (maxPatience z)
      have hle_n : maxPatience z ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        exact (Nat.le_ceil (maxPatience z : ℝ)).trans (by exact_mod_cast hn)
      simp only [tsub_eq_zero_of_le hle_n, max_eq_right zero_le] at hbound
      rw [id_eq] at hdom
      exact not_lt.mpr (hdom.trans hbound)
    have hnull : twoSidedIID μ {v | srsStepN (matchingStep Φ) v 0 n z ∈ B} = 0 := by
      simpa only [not_not] using ae_iff.mp hzero
    exact hnull
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := π') (fun _ ↦ (1 : ℝ≥0∞))
    (fun n ↦ (κ ^ n).measurable_coe hB) (fun _ ↦ ae_of_all _ fun _ ↦ prob_le_one)
    (by simp) (ae_of_all _ hpt)
  have hconst : ∀ n : ℕ, ∫⁻ z, (κ ^ n) z B ∂π' = π' B := fun n ↦ by
    rw [← Measure.bind_apply hB (κ ^ n).aemeasurable]
    exact congrArg (fun ν : Measure (MatchingProfile V) ↦ ν B) (hinv'.pow_comp n)
  simp_rw [hconst, lintegral_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **Theorem 2 (`thm:perfectmatching` of `arXiv:2202.09341v2`), bounded-patience case**:
if `μ {inp | inp.1 ≤ m} = 1` and `0 < μ {inp | inp.1 ≤ 1}`, then Algorithm 2 (`algo1Output` with
`q = 1`, `a₀ = ⟨[], _⟩`, `b₀ = 0`, `y = m` on `BoundedProfile V m`, driven by `infServerStep`)
terminates `twoSidedIID μ`-a.s., and its output (viewed in `MatchingProfile V`) is distributed
according to the unique stationary probability measure `π` of `srsKernel (matchingStep Φ) _ μ`
on `MatchingProfile V`. -/
theorem thm_perfectmatching_bounded [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ] {m : ℝ≥0}
    (hbd : μ {inp : ℝ≥0 × V | inp.1 ≤ m} = 1)
    (hpos : 0 < μ {inp : ℝ≥0 × V | inp.1 ≤ 1}) :
    twoSidedIID μ {v | Algo1Terminates infServerStep (fun _ : Fin 1 ↦ (0 : ℝ≥0)) m v} = 1 ∧
      ∃ π : Measure (MatchingProfile V), IsProbabilityMeasure π ∧
        (srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ).Invariant π ∧
        (∀ π' : Measure (MatchingProfile V), IsProbabilityMeasure π' →
          (srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ).Invariant π' →
          π' = π) ∧
        HasLaw (fun v ↦ (algo1Output (boundedMatchingStep Φ m) infServerStep
          (fun _ : Fin 1 ↦ (⟨[], by simp⟩ : BoundedProfile V m))
          (fun _ : Fin 1 ↦ (0 : ℝ≥0)) m ⟨[], by simp⟩ v).1) π (twoSidedIID μ) := by
  let a₀ : BoundedProfile V m := ⟨[], by simp⟩
  have hf_b := measurable_uncurry_boundedMatchingStep hΦ m
  have hf := measurable_uncurry_matchingStep hΦ
  have hg := measurable_uncurry_infServerStep (V := V)
  have hdom : ∀ inp : ℝ≥0 × V,
      IsDominatedBy (fun x : BoundedProfile V m ↦ maxPatience x.1) id
        (fun x ↦ boundedMatchingStep Φ m x inp) (fun y ↦ infServerStep y inp) := fun inp ↦ by
    rw [isDominatedBy_iff]; intro x y hxy
    exact (maxPatience_matchingStep_le Φ x.1 (min inp.1 m, inp.2)).trans
      (tsub_le_tsub_right (max_le_max hxy (min_le_left _ _)) 1)
  have hpre : (fun x : BoundedProfile V m ↦ maxPatience x.1) ⁻¹' {(0 : ℝ≥0)} = {a₀} := by
    ext ⟨x, _⟩; simp [a₀, maxPatience_eq_zero_iff]
  have hfin := twoSidedIID_infServerStep_hittingSteps_lt_top_of_ae_le μ hbd hpos
  obtain ⟨hterm, π_b, hprob_b, hinv_b, _, hlaw_b⟩ :=
    prop_simuord hf_b hg μ hdom isBot_zero.isMin hpre (fun x ↦ x.2) rfl hfin
  let π : Measure (MatchingProfile V) := π_b.map Subtype.val
  have hprob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr hprob_b
  have hinv : (srsKernel (matchingStep Φ) hf μ).Invariant π := by
    rw [Kernel.Invariant]; ext B hB
    rw [Measure.bind_apply hB (srsKernel (matchingStep Φ) hf μ).aemeasurable,
      Measure.map_apply measurable_subtype_coe hB,
      lintegral_map ((srsKernel (matchingStep Φ) hf μ).measurable_coe hB) measurable_subtype_coe]
    have hker : ∀ x : BoundedProfile V m, srsKernel (matchingStep Φ) hf μ x.1 B =
        srsKernel (boundedMatchingStep Φ m) hf_b μ x (Subtype.val ⁻¹' B) := fun x ↦ by
      rw [← map_srsKernel_boundedMatchingStep hΦ μ hbd x,
        Measure.map_apply measurable_subtype_coe hB]
    simp_rw [hker]
    rw [← Measure.bind_apply (hB.preimage measurable_subtype_coe)
      (srsKernel (boundedMatchingStep Φ m) hf_b μ).aemeasurable]
    exact congrArg (fun ν : Measure (BoundedProfile V m) ↦ ν (Subtype.val ⁻¹' B)) hinv_b
  have hlaw : HasLaw (fun v ↦ (algo1Output (boundedMatchingStep Φ m) infServerStep
      (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ (0 : ℝ≥0)) m a₀ v).1) π (twoSidedIID μ) :=
    ⟨(measurable_subtype_coe.comp (measurable_algo1Output hf_b hg _ _ _ _)).aemeasurable, by
      change (twoSidedIID μ).map (Subtype.val ∘ algo1Output _ _ _ _ _ _) = π_b.map Subtype.val
      rw [← Measure.map_map measurable_subtype_coe (measurable_algo1Output hf_b hg _ _ _ _),
        hlaw_b.map_eq]⟩
  refine ⟨hterm, π, hprob, hinv, ?_, hlaw⟩
  intro π' hprob' hinv'
  have hemb : MeasurableEmbedding (Subtype.val : BoundedProfile V m → MatchingProfile V) :=
    MeasurableEmbedding.subtype_coe (measurableSet_le measurable_maxPatience measurable_const)
  have hcompl_zero : π' {z : MatchingProfile V | maxPatience z ≤ m}ᶜ = 0 := by
    have heq : ({z : MatchingProfile V | maxPatience z ≤ m}ᶜ : Set (MatchingProfile V)) =
        {z | m < maxPatience z} := by ext z; simp
    rw [heq]; exact invariant_measure_gt_maxPatience_eq_zero hΦ μ hbd hinv'
  let π'_b : Measure (BoundedProfile V m) := π'.comap Subtype.val
  have hmap_eq : π'_b.map Subtype.val = π' := by
    rw [hemb.map_comap, Subtype.range_coe_subtype,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)]
  have hprob'_b : IsProbabilityMeasure π'_b := by
    refine ⟨?_⟩
    have h1 : π'_b.map Subtype.val Set.univ = 1 := by rw [hmap_eq]; simp
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at h1
  have hinv'_b : (srsKernel (boundedMatchingStep Φ m) hf_b μ).Invariant π'_b := by
    rw [Kernel.Invariant]; ext A hA
    have hB : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
    have hpreA : Subtype.val ⁻¹' (Subtype.val '' A) = A :=
      Set.preimage_image_eq A Subtype.val_injective
    rw [Measure.bind_apply hA (srsKernel (boundedMatchingStep Φ m) hf_b μ).aemeasurable]
    have hker : ∀ x : BoundedProfile V m, srsKernel (boundedMatchingStep Φ m) hf_b μ x A =
        srsKernel (matchingStep Φ) hf μ x.1 (Subtype.val '' A) := fun x ↦ by
      rw [← map_srsKernel_boundedMatchingStep hΦ μ hbd x,
        Measure.map_apply measurable_subtype_coe hB, hpreA]
    simp_rw [hker]
    rw [← lintegral_map ((srsKernel (matchingStep Φ) hf μ).measurable_coe hB)
        measurable_subtype_coe,
      hmap_eq, ← Measure.bind_apply hB (srsKernel (matchingStep Φ) hf μ).aemeasurable,
      congrArg (fun ν : Measure (MatchingProfile V) ↦ ν (Subtype.val '' A)) hinv',
      ← hmap_eq, Measure.map_apply measurable_subtype_coe hB, hpreA]
  have hctrl_b := isControlledBy_of_isDominatedBy hdom isBot_zero.isMin hpre (fun x ↦ x.2) rfl
  rw [← hmap_eq, eq_algo1OutputLaw_of_invariant hf_b hg a₀ μ hctrl_b ⟨0, hfin⟩ hinv'_b,
    ← eq_algo1OutputLaw_of_invariant hf_b hg a₀ μ hctrl_b ⟨0, hfin⟩ hinv_b]

end BoundedPatienceTheorem

section GeneralIntegrableTheorem

variable {V : Type*}

private abbrev coordSigma (V : Type*) [MeasurableSpace V] (S : Set ℤ) :
    MeasurableSpace (ℤ → ℝ≥0 × V) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun v : ℤ → ℝ≥0 × V ↦ v i) inferInstance

private lemma coordSigma_mono [MeasurableSpace V] {S T : Set ℤ} (h : S ⊆ T) :
    coordSigma V S ≤ coordSigma V T :=
  iSup₂_le fun i hi ↦ le_iSup₂_of_le i (h hi) le_rfl

private lemma coordSigma_le_pi [MeasurableSpace V] (S : Set ℤ) :
    coordSigma V S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma measurable_eval_coordSigma [MeasurableSpace V] {S : Set ℤ} {i : ℤ} (hi : i ∈ S) :
    @Measurable (ℤ → ℝ≥0 × V) (ℝ≥0 × V) (coordSigma V S) _ (fun v ↦ v i) :=
  (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le i hi le_rfl) le_rfl

/-- Backward renovation event `C m`: for all `r ≥ 1`, the incoming patience at time `-m - r` is
at most `r`. On `C m`, every profile trajectory starting sufficiently far in the past empties at
time `-m`. -/
def matchingRenovEvent (m : ℕ) : Set (ℤ → ℝ≥0 × V) :=
  {v : ℤ → ℝ≥0 × V | ∀ r : ℕ, 1 ≤ r → (v (-(m : ℤ) - (r : ℤ))).1 ≤ (r : ℝ≥0)}

/-- Membership characterization for `matchingRenovEvent`. -/
@[simp]
theorem mem_matchingRenovEvent_iff (m : ℕ) (v : ℤ → ℝ≥0 × V) :
    v ∈ matchingRenovEvent m ↔ ∀ r : ℕ, 1 ≤ r → (v (-(m : ℤ) - (r : ℤ))).1 ≤ (r : ℝ≥0) := by rfl

private lemma measurableSet_matchingRenovEvent_le [MeasurableSpace V] (m : ℕ) (K : ℤ)
    (hK : -(m : ℤ) - 1 ≤ K) :
    @MeasurableSet (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | j ≤ K}) (matchingRenovEvent m) := by
  have heq : matchingRenovEvent (V := V) m =
      ⋂ r : ℕ, {v | (v (-(m : ℤ) - ((r + 1 : ℕ) : ℤ))).1 ≤ ((r + 1 : ℕ) : ℝ≥0)} := by
    ext v; simp only [mem_matchingRenovEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h r ↦ h (r + 1) (Nat.succ_pos r), fun h r hr ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; exact h k⟩
  rw [heq]
  refine MeasurableSet.iInter (m := coordSigma V {j : ℤ | j ≤ K}) fun r ↦ ?_
  have hle : -(m : ℤ) - ((r + 1 : ℕ) : ℤ) ∈ ({j : ℤ | j ≤ K} : Set ℤ) := by
    change -(m : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ K; omega
  exact (measurableSet_le measurable_fst measurable_const).preimage
    (measurable_eval_coordSigma hle)

private lemma measurableSet_matchingRenovEvent [MeasurableSpace V] (m : ℕ) :
    MeasurableSet (matchingRenovEvent (V := V) m) :=
  coordSigma_le_pi _ _ (measurableSet_matchingRenovEvent_le m (-(m : ℤ) - 1) le_rfl)

private lemma preimage_shiftℤ_matchingRenovEvent (m : ℕ) :
    shiftℤ (-(m : ℤ)) ⁻¹' matchingRenovEvent (V := V) 0 = matchingRenovEvent m := by
  ext v
  simp only [Set.mem_preimage, mem_matchingRenovEvent_iff, shiftℤ_apply, Nat.cast_zero, neg_zero,
    zero_sub]
  refine forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_
  have hidx : -(r : ℤ) + -(m : ℤ) = -(m : ℤ) - (r : ℤ) := by ring
  rw [hidx]

private lemma shiftℤ_neg_one_mem_matchingRenovEvent_iff (k : ℕ) (v : ℤ → ℝ≥0 × V) :
    shiftℤ (-1) v ∈ matchingRenovEvent k ↔ v ∈ matchingRenovEvent (k + 1) := by
  simp only [mem_matchingRenovEvent_iff, shiftℤ_apply]
  refine forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_
  have hidx : -(k : ℤ) - (r : ℤ) + -1 = -((k + 1 : ℕ) : ℤ) - (r : ℤ) := by push_cast; ring
  rw [hidx]

private lemma tsum_tail_ne_top_of_integrable [MeasurableSpace V]
    (μ : Measure (ℝ≥0 × V)) (hint : Integrable (fun inp : ℝ≥0 × V ↦ (inp.1 : ℝ)) μ) :
    (∑' r : ℕ, μ {inp : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp.1 : ℝ)}) ≠ ⊤ := by
  have hSr : ∀ r : ℕ, MeasurableSet {inp : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp.1 : ℝ)} := fun r ↦
    measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
  have hsum_eq : (∑' r : ℕ, μ {inp : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp.1 : ℝ)}) =
      ∫⁻ inp, ∑' r : ℕ, {inp' : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp'.1 : ℝ)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) inp ∂μ := by
    rw [lintegral_tsum fun r ↦ (measurable_const.indicator (hSr r)).aemeasurable]
    exact tsum_congr fun r ↦ (lintegral_indicator_one (hSr r)).symm
  have hpt : ∀ inp : ℝ≥0 × V, (∑' r : ℕ,
      {inp' : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp'.1 : ℝ)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) inp) ≤ ENNReal.ofReal (inp.1 : ℝ) := by
    intro inp
    let N : ℕ := Nat.floor (inp.1 : ℝ)
    have hsupp : ∀ r ∉ Finset.range N,
        {inp' : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp'.1 : ℝ)}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) inp = 0 := fun r hr ↦ by
      rw [Finset.mem_range, not_lt] at hr
      refine Set.indicator_of_notMem ?_ _
      simp only [Set.mem_ofPred_eq, not_lt]
      have h1 : (inp.1 : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one (inp.1 : ℝ)
      have h2 : (N : ℝ) + 1 ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hr
      exact (h1.trans_le h2).le
    rw [tsum_eq_sum hsupp]
    calc
      ∑ r ∈ Finset.range N,
          {inp' : ℝ≥0 × V | ((r + 1 : ℕ) : ℝ) < (inp'.1 : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) inp
        ≤ ∑ _r ∈ Finset.range N, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl
      _ = ENNReal.ofReal (N : ℝ) := by simp
      _ ≤ ENNReal.ofReal (inp.1 : ℝ) := ENNReal.ofReal_le_ofReal (Nat.floor_le inp.1.coe_nonneg)
  have hlt : ∫⁻ inp, ENNReal.ofReal (inp.1 : ℝ) ∂μ < ⊤ := by
    rw [show (fun inp : ℝ≥0 × V ↦ ENNReal.ofReal (inp.1 : ℝ)) = fun inp ↦ ‖(inp.1 : ℝ)‖ₑ by
      ext inp; exact (Real.eNorm_eq_ofReal inp.1.coe_nonneg).symm]
    exact hint.2
  rw [hsum_eq]; exact ((lintegral_mono hpt).trans_lt hlt).ne

private lemma exists_tail_sum_le_half [MeasurableSpace V] (μ : Measure (ℝ≥0 × V))
    (hint : Integrable (fun inp : ℝ≥0 × V ↦ (inp.1 : ℝ)) μ) :
    ∃ R : ℕ, (∑' r : ℕ, μ {inp : ℝ≥0 × V | ((R + 1 + r : ℕ) : ℝ) < (inp.1 : ℝ)}) ≤ 1 / 2 := by
  let a : ℕ → ℝ≥0∞ := fun n ↦ μ {inp : ℝ≥0 × V | ((n + 1 : ℕ) : ℝ) < (inp.1 : ℝ)}
  let S : ℝ≥0∞ := ∑' n : ℕ, a n
  have hS_ne : S ≠ ⊤ := tsum_tail_ne_top_of_integrable μ hint
  have htail : ∀ R : ℕ, S ≤ (∑ n ∈ Finset.range R, a n) + 1 / 2 →
      (∑' r : ℕ, a (R + r)) ≤ 1 / 2 := fun R hR ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun t ↦ ?_
    have hdisj : Disjoint (Finset.range R) (t.image (R + ·)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx2
        have := Finset.mem_range.mp hx1; omega
    have hsum : (∑ n ∈ Finset.range R, a n) + ∑ r ∈ t, a (R + r) ≤ S := by
      rw [(Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h).symm, ← Finset.sum_union hdisj]
      exact sum_le_tsum _
    exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top hS_ne (sum_le_tsum _))).mp
      (hsum.trans hR)
  have hR_ex : ∃ R : ℕ, S ≤ (∑ n ∈ Finset.range R, a n) + 1 / 2 := by
    by_cases h0 : S = 0
    · exact ⟨0, by simp [h0]⟩
    · have hpos : (0 : ℝ≥0∞) < 1 / 2 := by
        rw [one_div]; exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
      have hlt : S - 1 / 2 < ⨆ s : Finset ℕ, ∑ n ∈ s, a n :=
        (ENNReal.sub_lt_self hS_ne h0 hpos.ne').trans_eq tsum_eq_iSup_sum
      obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
      refine ⟨s.sup id + 1, tsub_le_iff_right.mp (hs.le.trans (Finset.sum_le_sum_of_subset ?_))⟩
      exact fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  obtain ⟨R, hR⟩ := hR_ex
  refine ⟨R, le_trans (le_of_eq (tsum_congr fun r ↦ ?_)) (htail R hR)⟩
  dsimp only [a]; rw [show R + 1 + r = R + r + 1 by omega]

private lemma pos_twoSidedIID_matchingRenovEvent_zero [MeasurableSpace V]
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ]
    (hint : Integrable (fun inp : ℝ≥0 × V ↦ (inp.1 : ℝ)) μ)
    (hpos : 0 < μ {inp : ℝ≥0 × V | inp.1 ≤ 1}) :
    0 < twoSidedIID μ (matchingRenovEvent (V := V) 0) := by
  obtain ⟨R, hR⟩ := exists_tail_sum_le_half μ hint
  let S₀ : Set (ℝ≥0 × V) := {inp : ℝ≥0 × V | inp.1 ≤ 1}
  have hS₀ : MeasurableSet S₀ := measurableSet_le measurable_fst measurable_const
  let A₁ : Set (ℤ → ℝ≥0 × V) := ⋂ j : Fin R, {v | (v (-((j.1 + 1 : ℕ) : ℤ))).1 ≤ 1}
  let A₂ : Set (ℤ → ℝ≥0 × V) :=
    ⋂ r : ℕ, {v | (v (-((R + 1 + r : ℕ) : ℤ))).1 ≤ ((R + 1 + r : ℕ) : ℝ≥0)}
  have hsub : A₁ ∩ A₂ ⊆ matchingRenovEvent 0 := by
    intro v ⟨h1, h2⟩ r hr
    by_cases hleR : r ≤ R
    · have hv1 := Set.mem_iInter.mp h1 ⟨r - 1, by omega⟩
      simp only [Set.mem_ofPred_eq, Nat.sub_add_cancel hr] at hv1
      simpa only [Nat.cast_zero, neg_zero, zero_sub] using
        hv1.trans (by exact_mod_cast hr : (1 : ℝ≥0) ≤ r)
    · push Not at hleR
      have hv2 := Set.mem_iInter.mp h2 (r - (R + 1))
      simp only [Set.mem_ofPred_eq, show R + 1 + (r - (R + 1)) = r by omega] at hv2
      simpa only [Nat.cast_zero, neg_zero, zero_sub] using hv2
  have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
  have hind : Indep (coordSigma V {j : ℤ | -(R : ℤ) ≤ j ∧ j ≤ -1})
      (coordSigma V {j : ℤ | j < -(R : ℤ)}) (twoSidedIID μ) := by
    refine indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi ?_
    rw [Set.disjoint_left]; intro j hj1 hj2; simp only [Set.mem_ofPred_eq] at hj1 hj2; omega
  have hmA₁ : @MeasurableSet (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | -(R : ℤ) ≤ j ∧ j ≤ -1}) A₁ := by
    refine MeasurableSet.iInter (m := coordSigma V {j : ℤ | -(R : ℤ) ≤ j ∧ j ≤ -1}) fun j ↦ ?_
    have hmem : -((j.1 + 1 : ℕ) : ℤ) ∈ ({i : ℤ | -(R : ℤ) ≤ i ∧ i ≤ -1} : Set ℤ) := by
      change -(R : ℤ) ≤ -((j.1 + 1 : ℕ) : ℤ) ∧ -((j.1 + 1 : ℕ) : ℤ) ≤ -1; omega
    exact hS₀.preimage (measurable_eval_coordSigma hmem)
  have hmA₂ : @MeasurableSet (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | j < -(R : ℤ)}) A₂ := by
    refine MeasurableSet.iInter (m := coordSigma V {j : ℤ | j < -(R : ℤ)}) fun r ↦ ?_
    have hmem : -((R + 1 + r : ℕ) : ℤ) ∈ ({i : ℤ | i < -(R : ℤ)} : Set ℤ) := by
      change -((R + 1 + r : ℕ) : ℤ) < -(R : ℤ); omega
    exact (measurableSet_le measurable_fst measurable_const).preimage
      (measurable_eval_coordSigma hmem)
  have hindSet : IndepSet A₁ A₂ (twoSidedIID μ) := hind.indepSet_of_measurableSet hmA₁ hmA₂
  have hA₁_prob : twoSidedIID μ A₁ = (μ S₀) ^ R := by
    have hprecomp := hi.precomp (g := fun j : Fin R ↦ -((j.1 + 1 : ℕ) : ℤ))
      fun j₁ j₂ hj ↦ Fin.ext (by dsimp only at hj; omega)
    have hA₁_eq : A₁ = ⋂ j ∈ (Finset.univ : Finset (Fin R)),
        (fun v : ℤ → ℝ≥0 × V ↦ v (-((j.1 + 1 : ℕ) : ℤ))) ⁻¹' S₀ := by ext v; simp [A₁, S₀]
    rw [hA₁_eq, hprecomp.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ S₀)
      (fun _ _ ↦ hS₀)]
    simp_rw [twoSidedIID_preimage_eval μ _ hS₀]; simp
  have hA₂_meas : MeasurableSet A₂ := coordSigma_le_pi _ _ hmA₂
  have hA₂c_le : twoSidedIID μ A₂ᶜ ≤ 1 / 2 := by
    have hcompl : A₂ᶜ = ⋃ r : ℕ,
        {v : ℤ → ℝ≥0 × V | ((R + 1 + r : ℕ) : ℝ) < (v (-((R + 1 + r : ℕ) : ℤ))).1} := by
      ext v
      simp only [A₂, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion,
        not_forall, not_le]
      exact exists_congr fun r ↦ by exact_mod_cast Iff.rfl
    rw [hcompl]
    calc
      twoSidedIID μ (⋃ r : ℕ,
          {v : ℤ → ℝ≥0 × V | ((R + 1 + r : ℕ) : ℝ) < (v (-((R + 1 + r : ℕ) : ℤ))).1})
        ≤ ∑' r : ℕ, twoSidedIID μ
            {v : ℤ → ℝ≥0 × V | ((R + 1 + r : ℕ) : ℝ) < (v (-((R + 1 + r : ℕ) : ℤ))).1} :=
          measure_iUnion_le _
      _ = ∑' r : ℕ, μ {inp : ℝ≥0 × V | ((R + 1 + r : ℕ) : ℝ) < (inp.1 : ℝ)} :=
          tsum_congr fun r ↦ twoSidedIID_preimage_eval μ (-((R + 1 + r : ℕ) : ℤ))
            (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))
      _ ≤ 1 / 2 := hR
  have hA₂_ge : (1 / 2 : ℝ≥0∞) ≤ twoSidedIID μ A₂ := by
    have hadd : twoSidedIID μ A₂ + twoSidedIID μ A₂ᶜ = 1 := by
      rw [measure_add_measure_compl hA₂_meas, measure_univ]
    by_contra hlt; push Not at hlt
    have hsum_lt : twoSidedIID μ A₂ + twoSidedIID μ A₂ᶜ < 1 :=
      calc twoSidedIID μ A₂ + twoSidedIID μ A₂ᶜ ≤ twoSidedIID μ A₂ + 1 / 2 :=
            add_le_add_right hA₂c_le _
        _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_right (by simp) hlt
        _ = 1 := ENNReal.add_halves 1
    exact hsum_lt.ne hadd
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := by
    rw [one_div]; exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  calc
    0 < (μ S₀) ^ R * (1 / 2) := ENNReal.mul_pos (pow_ne_zero R hpos.ne') hhalf_pos.ne'
    _ ≤ twoSidedIID μ A₁ * twoSidedIID μ A₂ := by rw [hA₁_prob]; exact mul_le_mul_right hA₂_ge _
    _ = twoSidedIID μ (A₁ ∩ A₂) := hindSet.measure_inter_eq_mul.symm
    _ ≤ twoSidedIID μ (matchingRenovEvent 0) := measure_mono hsub

/-- Almost-sure occurrence of infinitely many backward renovation events `matchingRenovEvent m`
under integrability of patience and `0 < μ {inp | inp.1 ≤ 1}` (via Kolmogorov's 0–1 law). -/
theorem twoSidedIID_limsup_matchingRenovEvent_eq_one [MeasurableSpace V]
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ]
    (hint : Integrable (fun inp : ℝ≥0 × V ↦ (inp.1 : ℝ)) μ)
    (hpos : 0 < μ {inp : ℝ≥0 × V | inp.1 ≤ 1}) :
    twoSidedIID μ (limsup (matchingRenovEvent (V := V)) atTop) = 1 := by
  let T : Set (ℤ → ℝ≥0 × V) := limsup (matchingRenovEvent (V := V)) atTop
  let s : ℤ → MeasurableSpace (ℤ → ℝ≥0 × V) :=
    fun j ↦ MeasurableSpace.comap (fun v : ℤ → ℝ≥0 × V ↦ v j) inferInstance
  have hshift : ∀ m : ℕ, twoSidedIID μ (matchingRenovEvent (V := V) m) =
      twoSidedIID μ (matchingRenovEvent (V := V) 0) := fun m ↦ by
    rw [← preimage_shiftℤ_matchingRenovEvent m,
      ← Measure.map_apply (measurable_shiftℤ (-(m : ℤ))) (measurableSet_matchingRenovEvent 0),
      (measurePreserving_shiftℤ μ (-(m : ℤ))).map_eq]
  have hT_pos : 0 < twoSidedIID μ T := by
    let U : ℕ → Set (ℤ → ℝ≥0 × V) := fun N ↦ ⋃ m ≥ N, matchingRenovEvent (V := V) m
    have hT_eq : T = ⋂ N : ℕ, U N := by
      dsimp only [T, U]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    have hanti : Antitone U := fun _ _ hN _ hv ↦ by
      simp only [U, Set.mem_iUnion] at hv ⊢
      obtain ⟨m, hm, hvm⟩ := hv; exact ⟨m, hN.trans hm, hvm⟩
    have hU_meas : ∀ N : ℕ, NullMeasurableSet (U N) (twoSidedIID μ) := fun _ ↦
      (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_matchingRenovEvent m).nullMeasurableSet
    have htend := tendsto_measure_iInter_atTop (μ := twoSidedIID μ) hU_meas hanti
      ⟨0, measure_ne_top _ _⟩
    rw [← hT_eq] at htend
    have hge : ∀ N : ℕ,
        twoSidedIID μ (matchingRenovEvent (V := V) 0) ≤ twoSidedIID μ (U N) := fun N ↦ by
      rw [← hshift N]
      exact measure_mono fun v hv ↦ by simp only [U, Set.mem_iUnion]; exact ⟨N, le_rfl, hv⟩
    exact (pos_twoSidedIID_matchingRenovEvent_zero μ hint hpos).trans_le
      (ge_of_tendsto htend (Filter.Eventually.of_forall hge))
  have hT_tail : MeasurableSet[limsup s atBot] T := by
    have hle_gen : MeasurableSpace.generateFrom {T} ≤ limsup s atBot := by
      rw [Filter.limsup_eq]
      refine le_sInf fun m hm ↦ ?_
      obtain ⟨K, hK⟩ := Filter.eventually_atBot.mp hm
      let N : ℕ := (-K).toNat + 1
      have hNK : -(N : ℤ) - 1 ≤ K := by
        have : -K ≤ ((-K).toNat : ℤ) := Int.self_le_toNat (-K)
        dsimp only [N]; omega
      have hT_eq : T = ⋂ n ≥ N, ⋃ m' ≥ n, matchingRenovEvent (V := V) m' := by
        dsimp only [T]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
        simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
        ext v; simp only [Set.mem_iInter, Set.mem_iUnion]
        exact ⟨fun h n _ ↦ h n, fun h n ↦ by
          obtain ⟨m', hm', hvm'⟩ := h (max n N) (le_max_right _ _)
          exact ⟨m', (le_max_left _ _).trans hm', hvm'⟩⟩
      refine MeasurableSpace.generateFrom_singleton_le ?_
      rw [hT_eq]
      have hmono : coordSigma V {j : ℤ | j ≤ K} ≤ m := iSup₂_le fun i hi ↦ hK i hi
      refine MeasurableSet.iInter (m := m) fun n ↦ MeasurableSet.iInter (m := m) fun hn ↦
        MeasurableSet.iUnion (m := m) fun m' ↦ MeasurableSet.iUnion (m := m) fun hm' ↦ ?_
      exact hmono _ (measurableSet_matchingRenovEvent_le m' K (by omega))
    exact hle_gen T (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton T))
  have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
  rcases measure_zero_or_one_of_measurableSet_limsup_atBot
      (fun j ↦ (measurable_pi_apply j).comap_le) hi hT_tail with h0 | h1
  · exact absurd h0 hT_pos.ne'
  · exact h1

/-- Deterministic backward coalescence on `matchingRenovEvent m`: for any initial profile `x` and
horizon `M ≥ m + Nat.ceil (maxPatience x : ℝ)`, the trajectory starting from `x` at `-M` reaches
`[]` at time `-m`, and hence equals `srsStepN (matchingStep Φ) v (-m) m []` at time `0`. -/
theorem srsStepN_matchingStep_eq_of_mem_matchingRenovEvent
    (Φ : MatchingProfile V → V → Option ℕ) {v : ℤ → ℝ≥0 × V} {m : ℕ}
    (hv : v ∈ matchingRenovEvent m) (x : MatchingProfile V) {M : ℕ}
    (hM : m + Nat.ceil (maxPatience x : ℝ) ≤ M) :
    srsStepN (matchingStep Φ) v (-(M : ℤ)) M x =
      srsStepN (matchingStep Φ) v (-(m : ℤ)) m [] := by
  let k : ℕ := M - m
  have hk_add : k + m = M := Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) hM)
  have hphi_le : maxPatience x ≤ (k : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    exact (Nat.le_ceil (maxPatience x : ℝ)).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ k))
  have hbound : ∀ t ≤ k, srsStepN infServerStep v (-(M : ℤ)) t (maxPatience x) ≤
      ((k - t : ℕ) : ℝ≥0) := by
    intro t ht
    induction t with
    | zero => simpa using hphi_le
    | succ t ih =>
      rw [srsStepN_succ, infServerStep_apply]
      have hvt : (v (-(M : ℤ) + (t : ℤ))).1 ≤ ((k - t : ℕ) : ℝ≥0) := by
        rw [show -(M : ℤ) + (t : ℤ) = -(m : ℤ) - ((k - t : ℕ) : ℤ) by omega]
        exact hv (k - t) (by omega)
      have hle := tsub_le_tsub_right (max_le (ih (Nat.le_of_succ_le ht)) hvt) 1
      have hsub : ((k - t : ℕ) : ℝ≥0) - 1 = ((k - (t + 1) : ℕ) : ℝ≥0) := by
        rw [show k - t = (k - (t + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one,
          add_tsub_cancel_right]
      rwa [hsub] at hle
  have hy0 : srsStepN infServerStep v (-(M : ℤ)) k (maxPatience x) = 0 := by
    simpa using hbound k le_rfl
  have hx0 : srsStepN (matchingStep Φ) v (-(M : ℤ)) k x = [] := by
    have hdom := srsStepN_le_of_isDominatedBy
      (isDominatedBy_matchingStep_infServerStep Φ) v (-(M : ℤ)) k
      (le_rfl : maxPatience x ≤ maxPatience x)
    rw [hy0, id_eq, le_zero_iff] at hdom
    exact (maxPatience_eq_zero_iff _).mp hdom
  conv_lhs => arg 4; rw [← hk_add]
  rw [srsStepN_add, show -(M : ℤ) + (k : ℤ) = -(m : ℤ) by omega, hx0]

/-- Canonical backward-coalescence limit of the matching SRS on `(ℤ → ℝ≥0 × V)`. -/
noncomputable def matchingLimit (Φ : MatchingProfile V → V → Option ℕ)
    (v : ℤ → ℝ≥0 × V) : MatchingProfile V := by
  classical
  exact if h : ∃ m : ℕ, v ∈ matchingRenovEvent m then
    let m := Nat.find h
    srsStepN (matchingStep Φ) v (-(m : ℤ)) m []
  else []

private lemma matchingLimit_eq_of_mem (Φ : MatchingProfile V → V → Option ℕ)
    {v : ℤ → ℝ≥0 × V} {m : ℕ} (hv : v ∈ matchingRenovEvent m) :
    matchingLimit Φ v = srsStepN (matchingStep Φ) v (-(m : ℤ)) m [] := by
  classical
  have hex : ∃ k : ℕ, v ∈ matchingRenovEvent k := ⟨m, hv⟩
  let m₀ : ℕ := Nat.find hex
  have hm₀ : v ∈ matchingRenovEvent m₀ := Nat.find_spec hex
  have hdef : matchingLimit Φ v = srsStepN (matchingStep Φ) v (-(m₀ : ℤ)) m₀ [] := by
    unfold matchingLimit; split_ifs; rfl
  rw [hdef]
  exact (srsStepN_matchingStep_eq_of_mem_matchingRenovEvent Φ hm₀ [] (M := max m₀ m)
    (by simp)).symm.trans
    (srsStepN_matchingStep_eq_of_mem_matchingRenovEvent Φ hv [] (M := max m₀ m) (by simp))

private lemma matchingLimit_of_not_exists (Φ : MatchingProfile V → V → Option ℕ)
    {v : ℤ → ℝ≥0 × V} (h : ¬ ∃ m : ℕ, v ∈ matchingRenovEvent m) :
    matchingLimit Φ v = [] := by
  classical
  unfold matchingLimit; split_ifs; rfl

private lemma preimage_matchingLimit (Φ : MatchingProfile V → V → Option ℕ)
    (s : Set (MatchingProfile V)) :
    matchingLimit Φ ⁻¹' s =
      ({v | ¬ ∃ m : ℕ, v ∈ matchingRenovEvent m} ∩ {_v | ([] : MatchingProfile V) ∈ s}) ∪
        ⋃ m : ℕ, ((matchingRenovEvent m ∩ ⋂ k : Fin m, (matchingRenovEvent k.1)ᶜ) ∩
          {v | srsStepN (matchingStep Φ) v (-(m : ℤ)) m [] ∈ s}) := by
  classical
  ext v
  by_cases hex : ∃ m : ℕ, v ∈ matchingRenovEvent m
  · let m₀ : ℕ := Nat.find hex
    have hm₀ : v ∈ matchingRenovEvent m₀ := Nat.find_spec hex
    rw [Set.mem_preimage, matchingLimit_eq_of_mem Φ hm₀]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_compl_iff]
    refine ⟨fun hv ↦ Or.inr ⟨m₀, ⟨hm₀, fun k hk ↦ Nat.find_min hex k.2 hk⟩, hv⟩, ?_⟩
    rintro (⟨hno, _⟩ | ⟨m, ⟨hm, hmin⟩, hvs⟩)
    · exact (hno hex).elim
    · have heq_m : m = m₀ := le_antisymm
        (by by_contra hgt; push Not at hgt; exact hmin ⟨m₀, hgt⟩ hm₀) (Nat.find_min' hex hm)
      rwa [heq_m] at hvs
  · rw [Set.mem_preimage, matchingLimit_of_not_exists Φ hex]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h0 ↦ Or.inl ⟨hex, h0⟩,
      fun h ↦ h.elim And.right fun ⟨m, ⟨hm, _⟩, _⟩ ↦ (hex ⟨m, hm⟩).elim⟩

private lemma measurable_matchingLimit_lt_zero [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ)) :
    @Measurable (ℤ → ℝ≥0 × V) (MatchingProfile V) (coordSigma V {j : ℤ | j < 0}) _
      (matchingLimit Φ) := by
  have hmC : ∀ m : ℕ, @MeasurableSet (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | j < 0})
      (matchingRenovEvent m) := fun m ↦
    coordSigma_mono (fun i hi ↦ show i < 0 by simp only [Set.mem_ofPred_eq] at hi; omega) _
      (measurableSet_matchingRenovEvent_le m (-1) (by omega))
  have hmEx : @MeasurableSet (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | j < 0})
      {v | ∃ m : ℕ, v ∈ matchingRenovEvent m} := by
    rw [show {v : ℤ → ℝ≥0 × V | ∃ m : ℕ, v ∈ matchingRenovEvent m} =
      ⋃ m : ℕ, matchingRenovEvent m by ext v; simp]
    exact MeasurableSet.iUnion (m := coordSigma V {j : ℤ | j < 0}) hmC
  intro s hs
  rw [preimage_matchingLimit Φ s]
  have hbase : @MeasurableSet (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | j < 0})
      ({v | ¬ ∃ m : ℕ, v ∈ matchingRenovEvent m} ∩ {_v | ([] : MatchingProfile V) ∈ s}) := by
    by_cases h0 : ([] : MatchingProfile V) ∈ s
    · rw [show {_v : ℤ → ℝ≥0 × V | ([] : MatchingProfile V) ∈ s} = Set.univ by ext; simp [h0],
        Set.inter_univ]
      exact hmEx.compl
    · rw [show {_v : ℤ → ℝ≥0 × V | ([] : MatchingProfile V) ∈ s} = ∅ by ext; simp [h0],
        Set.inter_empty]
      exact @MeasurableSet.empty _ (coordSigma V {j : ℤ | j < 0})
  refine @MeasurableSet.union (ℤ → ℝ≥0 × V) (coordSigma V {j : ℤ | j < 0}) _ _ hbase ?_
  refine MeasurableSet.iUnion (m := coordSigma V {j : ℤ | j < 0}) fun m ↦ ?_
  have hstep : @Measurable (ℤ → ℝ≥0 × V) (MatchingProfile V) (coordSigma V {j : ℤ | j < 0}) _
      (fun v ↦ srsStepN (matchingStep Φ) v (-(m : ℤ)) m []) := by
    refine (measurable_srsStepN_le (measurable_uncurry_matchingStep hΦ) (-(m : ℤ)) m []).mono ?_
      le_rfl
    exact iSup₂_le fun j hj ↦
      le_iSup₂_of_le j (show j < 0 by simp only [Set.mem_ofPred_eq] at hj; omega) le_rfl
  exact @MeasurableSet.inter _ (coordSigma V {j : ℤ | j < 0}) _ _
    (@MeasurableSet.inter _ (coordSigma V {j : ℤ | j < 0}) _ _ (hmC m)
      (MeasurableSet.iInter (m := coordSigma V {j : ℤ | j < 0}) fun k ↦ (hmC k.1).compl))
    (hs.preimage hstep)

private lemma measurable_matchingLimit [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable (matchingLimit Φ) :=
  (measurable_matchingLimit_lt_zero hΦ).mono (coordSigma_le_pi _) le_rfl

/-- Stationary probability measure constructed as the law of the backward-coalescence limit
`matchingLimit Φ` under `twoSidedIID μ`. -/
noncomputable def matchingStationaryLaw [MeasurableSpace V]
    (Φ : MatchingProfile V → V → Option ℕ) (μ : Measure (ℝ≥0 × V)) :
    Measure (MatchingProfile V) :=
  (twoSidedIID μ).map (matchingLimit Φ)

/-- Definitional unfolding of `matchingStationaryLaw`. -/
theorem matchingStationaryLaw_def [MeasurableSpace V]
    (Φ : MatchingProfile V → V → Option ℕ) (μ : Measure (ℝ≥0 × V)) :
    matchingStationaryLaw Φ μ = (twoSidedIID μ).map (matchingLimit Φ) := by rfl

private lemma indepFun_matchingLimit_shift_coord [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ] :
    IndepFun (fun v : ℤ → ℝ≥0 × V ↦ matchingLimit Φ (shiftℤ (-1) v))
      (fun v : ℤ → ℝ≥0 × V ↦ v (-1)) (twoSidedIID μ) := by
  have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
  have hind :
      Indep (coordSigma V {j : ℤ | j < -1}) (coordSigma V {(-1 : ℤ)}) (twoSidedIID μ) := by
    refine indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi ?_
    rw [Set.disjoint_singleton_right]; simp
  have hm1_shift : @Measurable (ℤ → ℝ≥0 × V) (ℤ → ℝ≥0 × V)
      (coordSigma V {j : ℤ | j < -1}) (coordSigma V {j : ℤ | j < 0}) (shiftℤ (-1)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun j ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hj ↦ ?_
    have hcomp : ((fun v : ℤ → ℝ≥0 × V ↦ v j) ∘ shiftℤ (-1)) = fun v ↦ v (j + -1) :=
      funext fun v ↦ shiftℤ_apply (-1) v j
    rw [MeasurableSpace.comap_comp, hcomp]
    exact le_iSup₂_of_le (j + -1) (show j + -1 < -1 by simp only [Set.mem_ofPred_eq] at hj; omega)
      le_rfl
  have hm1 := (measurable_matchingLimit_lt_zero hΦ).comp hm1_shift
  have hm2 : @Measurable (ℤ → ℝ≥0 × V) (ℝ≥0 × V) (coordSigma V {(-1 : ℤ)}) _ (fun v ↦ v (-1)) :=
    measurable_eval_coordSigma (by simp)
  exact indep_of_indep_of_le hind hm1.comap_le hm2.comap_le

private lemma matchingLimit_shift_neg_one (Φ : MatchingProfile V → V → Option ℕ)
    {v : ℤ → ℝ≥0 × V} (hv : v ∈ limsup (matchingRenovEvent (V := V)) atTop) :
    matchingStep Φ (matchingLimit Φ (shiftℤ (-1) v)) (v (-1)) = matchingLimit Φ v := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hv
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hv
  obtain ⟨m, hm1, hvm⟩ := hv 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  have hshift_mem := (shiftℤ_neg_one_mem_matchingRenovEvent_iff k v).mpr hvm
  rw [matchingLimit_eq_of_mem Φ hshift_mem, matchingLimit_eq_of_mem Φ hvm]
  have hfn : shiftℤ (-1) v = fun i ↦ v (i + -1) := funext (shiftℤ_apply (-1) v)
  rw [hfn, srsStepN_shift]
  have hidx1 : -(k : ℤ) + -1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have hidx2 : -((k + 1 : ℕ) : ℤ) + (k : ℤ) = -1 := by push_cast; ring
  rw [hidx1, srsStepN_succ, hidx2]

/-- **Theorem 2 (`thm:perfectmatching` of `arXiv:2202.09341v2`), general integrable patience case**:
under integrability of `P` and `0 < μ {inp | inp.1 ≤ 1}` (`eq:condstabmatching`), the matching
profile Markov kernel `srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ` admits
a unique stationary probability measure `π` on `MatchingProfile V` (given by
`matchingStationaryLaw Φ μ`). -/
theorem thm_perfectmatching [MeasurableSpace V]
    {Φ : MatchingProfile V → V → Option ℕ} (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure (ℝ≥0 × V)) [IsProbabilityMeasure μ]
    (hint : Integrable (fun inp : ℝ≥0 × V ↦ (inp.1 : ℝ)) μ)
    (hpos : 0 < μ {inp : ℝ≥0 × V | inp.1 ≤ 1}) :
    ∃! π : Measure (MatchingProfile V), IsProbabilityMeasure π ∧
      (srsKernel (matchingStep Φ) (measurable_uncurry_matchingStep hΦ) μ).Invariant π := by
  have hf := measurable_uncurry_matchingStep hΦ
  have hm_lim := measurable_matchingLimit hΦ
  have hprob : IsProbabilityMeasure (matchingStationaryLaw Φ μ) := by
    rw [matchingStationaryLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hm_lim.aemeasurable).mpr inferInstance
  have hT_meas : MeasurableSet (limsup (matchingRenovEvent (V := V)) atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]; simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_matchingRenovEvent m
  have hae_T : ∀ᵐ v ∂twoSidedIID μ, v ∈ limsup (matchingRenovEvent (V := V)) atTop :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hT_meas).mpr
      (twoSidedIID_limsup_matchingRenovEvent_eq_one μ hint hpos))
  have hinv : (srsKernel (matchingStep Φ) hf μ).Invariant (matchingStationaryLaw Φ μ) := by
    have hae_eq : (fun v : ℤ → ℝ≥0 × V ↦
        matchingStep Φ (matchingLimit Φ (shiftℤ (-1) v)) (v (-1))) =ᵐ[twoSidedIID μ]
        matchingLimit Φ := by
      filter_upwards [hae_T] with v hv; exact matchingLimit_shift_neg_one Φ hv
    have hm_shift : Measurable (fun v : ℤ → ℝ≥0 × V ↦ matchingLimit Φ (shiftℤ (-1) v)) :=
      hm_lim.comp (measurable_shiftℤ (-1))
    have hprod := (indepFun_matchingLimit_shift_coord hΦ μ).map_prod_eq_prod_map_map
      hm_shift.aemeasurable (measurable_pi_apply (-1 : ℤ)).aemeasurable
    have hmarg1 : (twoSidedIID μ).map (fun v : ℤ → ℝ≥0 × V ↦ matchingLimit Φ (shiftℤ (-1) v)) =
        matchingStationaryLaw Φ μ := by
      change (twoSidedIID μ).map (matchingLimit Φ ∘ shiftℤ (-1)) = _
      rw [← Measure.map_map hm_lim (measurable_shiftℤ (-1)),
        (measurePreserving_shiftℤ μ (-1)).map_eq, matchingStationaryLaw_def]
    rw [hmarg1, map_eval_twoSidedIID μ (-1)] at hprod
    have hmap_lhs : (twoSidedIID μ).map
        (fun v : ℤ → ℝ≥0 × V ↦ matchingStep Φ (matchingLimit Φ (shiftℤ (-1) v)) (v (-1))) =
        matchingStationaryLaw Φ μ := by
      rw [Measure.map_congr hae_eq, matchingStationaryLaw_def]
    rw [Kernel.Invariant]
    calc
      srsKernel (matchingStep Φ) hf μ ∘ₘ matchingStationaryLaw Φ μ
        = ((matchingStationaryLaw Φ μ).prod μ).map (Function.uncurry (matchingStep Φ)) := by
            ext s hs
            rw [Measure.bind_apply hs (srsKernel (matchingStep Φ) hf μ).aemeasurable,
              Measure.map_apply hf hs, Measure.prod_apply (hs.preimage hf)]
            refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            have hfx : Measurable (matchingStep Φ x) :=
              hf.comp (measurable_const.prodMk measurable_id)
            rw [srsKernel_apply, Measure.map_apply hfx hs]; rfl
      _ = ((twoSidedIID μ).map (fun v ↦ (matchingLimit Φ (shiftℤ (-1) v), v (-1)))).map
            (Function.uncurry (matchingStep Φ)) := by rw [hprod]
      _ = matchingStationaryLaw Φ μ := by
            rw [Measure.map_map hf (hm_shift.prodMk (measurable_pi_apply (-1)))]; exact hmap_lhs
  refine ⟨matchingStationaryLaw Φ μ, ⟨hprob, hinv⟩, ?_⟩
  rintro π' ⟨hprob', hinv'⟩
  let κ := srsKernel (matchingStep Φ) hf μ
  ext B hB
  have hpt : ∀ x : MatchingProfile V,
      Tendsto (fun M : ℕ ↦ (κ ^ M) x B) atTop (𝓝 (matchingStationaryLaw Φ μ B)) := by
    intro x
    have hrow : ∀ M : ℕ, (κ ^ M) x B = ∫⁻ v : ℤ → ℝ≥0 × V,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (srsStepN (matchingStep Φ) v (-(M : ℤ)) M x)
        ∂twoSidedIID μ := fun M ↦ by
      rw [srsKernel_pow_apply _ _ μ (-(M : ℤ)) M x,
        Measure.map_apply (measurable_srsStepN hf (-(M : ℤ)) M x) hB,
        ← lintegral_indicator_one (hB.preimage (measurable_srsStepN hf (-(M : ℤ)) M x))]; rfl
    have hpi_B : matchingStationaryLaw Φ μ B = ∫⁻ v : ℤ → ℝ≥0 × V,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (matchingLimit Φ v) ∂twoSidedIID μ := by
      rw [matchingStationaryLaw_def, Measure.map_apply hm_lim hB,
        ← lintegral_indicator_one (hB.preimage hm_lim)]; rfl
    simp_rw [hrow, hpi_B]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun M ↦ (measurable_const.indicator hB).comp (measurable_srsStepN hf (-(M : ℤ)) M x))
      (fun M ↦ ae_of_all _ fun v ↦ Set.indicator_apply_le fun _ ↦ le_rfl) (by simp) ?_
    filter_upwards [hae_T] with v hv
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hv
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hv
    obtain ⟨m, _, hvm⟩ := hv 0
    refine tendsto_atTop_of_eventually_const (i₀ := m + Nat.ceil (maxPatience x : ℝ))
      fun M hM ↦ ?_
    rw [srsStepN_matchingStep_eq_of_mem_matchingRenovEvent Φ hvm x hM,
      matchingLimit_eq_of_mem Φ hvm]
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := π') (fun _ ↦ (1 : ℝ≥0∞))
    (fun M ↦ (κ ^ M).measurable_coe hB) (fun _ ↦ ae_of_all _ fun _ ↦ prob_le_one)
    (by simp) (ae_of_all _ hpt)
  have hconst : ∀ M : ℕ, ∫⁻ x, (κ ^ M) x B ∂π' = π' B := fun M ↦ by
    rw [← Measure.bind_apply hB (κ ^ M).aemeasurable]
    exact congrArg (fun ν : Measure (MatchingProfile V) ↦ ν B) (hinv'.pow_comp M)
  simp_rw [hconst, lintegral_const, measure_univ, mul_one] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end GeneralIntegrableTheorem

end Papers.arxiv_2202_09341
