module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Basic
public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.RuralHospitals
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Core definitions for Online 2-stage Stable Matching

Formalizes Section 2 (`sec:def`, `main.tex:173-256`) and the men-dominance definition of
Section 3 (`main.tex:267-269`) of E. Bampis, B. Escoffier, and P. Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`).

## Main definitions

* `CompleteInstance`: one-to-one stable matching instance with `m` men, `n` women, and strict
  complete preferences, bridged to `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance`.
* `CompleteInstance.IsBlockingPair`, `CompleteInstance.IsStable`: blocking pairs and stability
  (`main.tex:183-194`).
* `CompleteInstance.IsValidPartnerForMan`, `CompleteInstance.IsBestValidPartnerForMan`,
  `CompleteInstance.IsValidPartnerForWoman`, `CompleteInstance.IsBestValidPartnerForWoman`:
  valid and best valid partners (`main.tex:196-201`).
* `CompleteInstance.menOptimal`, `CompleteInstance.womenOptimal`: men-optimal and women-optimal
  stable matchings via `IncompleteInstance.deferredAcceptance`.
* `matchingEdges`, `divorces`, `divorceCount`, `sharedPairs`: matching edge sets and divorce
  objective `|M₁ \ M₂|` (`main.tex:239, 242`).
* `MenDominates`: men-dominance relation between matchings (`main.tex:267-269`).
* `TwoStageArrivalInstance` (`2-A-SMP`), `TwoStageLeavingInstance` (`2-L-SMP`),
  `TwoStageLAInstance` (`2-LA-SMP`), `MultiStageArrivalInstance` (`T-A-SMP`) (`main.tex:230-253`).
* `CompleteInstance.restrict`, `CompleteInstance.restrictWomen`, `castWomen`: sub-instances on
  active subsets of men and women, and standalone prefix restriction for online algorithms.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching

/-! ### Complete-preference stable matching instances -/

/-- An instance of the one-to-one stable matching problem with `m` men (`Fin m`) and `n` women
(`Fin n`), where each agent has a strict complete preference ranking over the opposite side
(`0` is the most preferred partner). -/
@[ext]
structure CompleteInstance (m n : ℕ) where
  /-- Man `u`'s strict ranking of all women (`menPref u k` is `u`'s `k`-th choice). -/
  menPref : Fin m → Equiv.Perm (Fin n)
  /-- Woman `w`'s strict ranking of all men (`womenPref w k` is `w`'s `k`-th choice). -/
  womenPref : Fin n → Equiv.Perm (Fin m)

namespace CompleteInstance

variable {m n : ℕ} (I : CompleteInstance m n)

/-- Rank of woman `w` in man `u`'s preference list (`0` is best). -/
@[expose] def menRank (u : Fin m) (w : Fin n) : Fin n :=
  (I.menPref u).symm w

/-- Rank of man `u` in woman `w`'s preference list (`0` is best). -/
@[expose] def womenRank (w : Fin n) (u : Fin m) : Fin m :=
  (I.womenPref w).symm u

theorem menRank_injective (u : Fin m) : Function.Injective (I.menRank u) :=
  (I.menPref u).symm.injective

theorem womenRank_injective (w : Fin n) : Function.Injective (I.womenRank w) :=
  (I.womenPref w).symm.injective

theorem menPref_menRank (u : Fin m) (w : Fin n) : I.menPref u (I.menRank u w) = w :=
  (I.menPref u).apply_symm_apply w

theorem menRank_menPref (u : Fin m) (k : Fin n) : I.menRank u (I.menPref u k) = k :=
  (I.menPref u).symm_apply_apply k

theorem womenPref_womenRank (w : Fin n) (u : Fin m) : I.womenPref w (I.womenRank w u) = u :=
  (I.womenPref w).apply_symm_apply u

theorem womenRank_womenPref (w : Fin n) (k : Fin m) : I.womenRank w (I.womenPref w k) = k :=
  (I.womenPref w).symm_apply_apply k

theorem menRank_mk (mp : Fin m → Equiv.Perm (Fin n)) (wp : Fin n → Equiv.Perm (Fin m))
    (u : Fin m) (w : Fin n) :
    (CompleteInstance.mk mp wp).menRank u w = (mp u).symm w := rfl

theorem womenRank_mk (mp : Fin m → Equiv.Perm (Fin n)) (wp : Fin n → Equiv.Perm (Fin m))
    (w : Fin n) (u : Fin m) :
    (CompleteInstance.mk mp wp).womenRank w u = (wp w).symm u := rfl

theorem menRank_eq_iff {u : Fin m} {w k : Fin n} :
    I.menRank u w = k ↔ I.menPref u k = w :=
  ((I.menPref u).symm_apply_eq).trans eq_comm

theorem womenRank_eq_iff {w : Fin n} {u k : Fin m} :
    I.womenRank w u = k ↔ I.womenPref w k = u :=
  ((I.womenPref w).symm_apply_eq).trans eq_comm

/-- Embed a complete-preference instance into `IncompleteInstance m n`, where every agent lists
all agents of the opposite side in preference order. -/
@[expose] def toIncomplete : IncompleteInstance m n where
  propPref u := List.ofFn (I.menPref u)
  recvPref w := List.ofFn (I.womenPref w)

/-- Restrict a complete-preference instance to active subsets `U` of men and `W` of women,
represented as an `IncompleteInstance m n` whose acceptable lists are the filtered complete
preference lists. -/
@[expose] def restrict (U : Finset (Fin m)) (W : Finset (Fin n)) : IncompleteInstance m n where
  propPref u := if u ∈ U then (List.ofFn (I.menPref u)).filter (· ∈ W) else []
  recvPref w := if w ∈ W then (List.ofFn (I.womenPref w)).filter (· ∈ U) else []

theorem toIncomplete_propPref (u : Fin m) :
    I.toIncomplete.propPref u = List.ofFn (I.menPref u) := rfl

theorem toIncomplete_recvPref (w : Fin n) :
    I.toIncomplete.recvPref w = List.ofFn (I.womenPref w) := rfl

theorem restrict_propPref_of_mem {U : Finset (Fin m)} {W : Finset (Fin n)} {u : Fin m}
    (hu : u ∈ U) :
    (I.restrict U W).propPref u = (List.ofFn (I.menPref u)).filter (· ∈ W) := by
  simp [restrict, hu]

theorem restrict_recvPref_of_mem {U : Finset (Fin m)} {W : Finset (Fin n)} {w : Fin n}
    (hw : w ∈ W) :
    (I.restrict U W).recvPref w = (List.ofFn (I.womenPref w)).filter (· ∈ U) := by
  simp [restrict, hw]

theorem mem_toIncomplete_propPref (u : Fin m) (w : Fin n) :
    w ∈ I.toIncomplete.propPref u :=
  List.mem_ofFn.2 ⟨I.menRank u w, I.menPref_menRank u w⟩

theorem mem_toIncomplete_recvPref (w : Fin n) (u : Fin m) :
    u ∈ I.toIncomplete.recvPref w :=
  List.mem_ofFn.2 ⟨I.womenRank w u, I.womenPref_womenRank w u⟩

theorem nodup_toIncomplete_propPref (u : Fin m) : (I.toIncomplete.propPref u).Nodup :=
  List.nodup_ofFn.2 (I.menPref u).injective

theorem nodup_toIncomplete_recvPref (w : Fin n) : (I.toIncomplete.recvPref w).Nodup :=
  List.nodup_ofFn.2 (I.womenPref w).injective

private theorem idxOf_ofFn_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k) :
    (List.ofFn σ).idxOf a = (σ.symm a).val := by
  simpa [σ.apply_symm_apply a] using
    (List.nodup_ofFn.2 σ.injective).idxOf_getElem (σ.symm a).val (by simp)

theorem toIncomplete_propRank_some (u : Fin m) (w : Fin n) :
    I.toIncomplete.propRank u (some w) = (I.menRank u w).val :=
  idxOf_ofFn_perm (I.menPref u) w

theorem toIncomplete_recvRank_some (w : Fin n) (u : Fin m) :
    I.toIncomplete.recvRank w (some u) = (I.womenRank w u).val :=
  idxOf_ofFn_perm (I.womenPref w) u

theorem toIncomplete_propRank_none (u : Fin m) :
    I.toIncomplete.propRank u none = n :=
  List.length_ofFn

theorem toIncomplete_recvRank_none (w : Fin n) :
    I.toIncomplete.recvRank w none = m :=
  List.length_ofFn

theorem isIndividuallyRational_toIncomplete (μ : PartialMatching m n) :
    I.toIncomplete.IsIndividuallyRational μ :=
  fun u w _ => ⟨I.mem_toIncomplete_propPref u w, I.mem_toIncomplete_recvPref w u⟩

theorem restrict_univ_univ : I.restrict Finset.univ Finset.univ = I.toIncomplete := by
  cases I
  simp [restrict, toIncomplete]

/-! ### Blocking pairs, stability, and valid partners (Section 2.1, `main.tex:183-201`) -/

/-- Definition (blocking pair, `main.tex:183-189`): `(u, w)` is a blocking pair for matching `μ`
when `(u, w) ∉ μ`, man `u` is unmatched or prefers `w` to his partner, and woman `w` is unmatched
or prefers `u` to her partner. -/
@[expose] def IsBlockingPair (μ : PartialMatching m n) (u : Fin m) (w : Fin n) : Prop :=
  μ u ≠ some w ∧
  (μ u = none ∨ ∃ w', μ u = some w' ∧ I.menRank u w < I.menRank u w') ∧
  (μ.symm w = none ∨ ∃ u', μ.symm w = some u' ∧ I.womenRank w u < I.womenRank w u')

/-- Definition (Stable matching, `main.tex:193-194`): a matching with no blocking pair. -/
@[expose] def IsStable (μ : PartialMatching m n) : Prop :=
  ∀ u w, ¬ I.IsBlockingPair μ u w

theorem isBlockingPair_iff_toIncomplete (μ : PartialMatching m n) (u : Fin m) (w : Fin n) :
    I.IsBlockingPair μ u w ↔ I.toIncomplete.IsBlockingPair μ u w := by
  simp only [IsBlockingPair, IncompleteInstance.IsBlockingPair]
  constructor
  · rintro ⟨_, hu, hw⟩
    constructor
    · rcases hu with hnone | ⟨w', hw', hlt⟩
      · rw [hnone, I.toIncomplete_propRank_some, I.toIncomplete_propRank_none]
        exact (I.menRank u w).isLt
      · rw [hw', I.toIncomplete_propRank_some, I.toIncomplete_propRank_some]
        exact hlt
    · rcases hw with hnone | ⟨u', hu', hlt⟩
      · rw [hnone, I.toIncomplete_recvRank_some, I.toIncomplete_recvRank_none]
        exact (I.womenRank w u).isLt
      · rw [hu', I.toIncomplete_recvRank_some, I.toIncomplete_recvRank_some]
        exact hlt
  · rintro ⟨hu, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      rw [hEq] at hu
      exact lt_irrefl _ hu
    · cases hμu : μ u with
      | none => exact Or.inl rfl
      | some w' =>
        rw [hμu, I.toIncomplete_propRank_some, I.toIncomplete_propRank_some] at hu
        exact Or.inr ⟨w', rfl, hu⟩
    · cases hμw : μ.symm w with
      | none => exact Or.inl rfl
      | some u' =>
        rw [hμw, I.toIncomplete_recvRank_some, I.toIncomplete_recvRank_some] at hw
        exact Or.inr ⟨u', rfl, hw⟩

theorem isStable_iff_toIncomplete (μ : PartialMatching m n) :
    I.IsStable μ ↔ I.toIncomplete.IsStable μ := by
  simp only [IsStable, IncompleteInstance.IsStable, I.isIndividuallyRational_toIncomplete, true_and,
    I.isBlockingPair_iff_toIncomplete]

instance (μ : PartialMatching m n) (u : Fin m) (w : Fin n) :
    Decidable (I.IsBlockingPair μ u w) :=
  decidable_of_iff (I.toIncomplete.IsBlockingPair μ u w)
    (I.isBlockingPair_iff_toIncomplete μ u w).symm

instance (μ : PartialMatching m n) : Decidable (I.IsStable μ) :=
  decidable_of_iff (I.toIncomplete.IsStable μ) (I.isStable_iff_toIncomplete μ).symm

/-- Definition (valid partner of a man, `main.tex:196-199`): woman `w` is a valid partner of
man `u` if there exists a stable matching pairing `u` with `w`. -/
@[expose] def IsValidPartnerForMan (u : Fin m) (w : Fin n) : Prop :=
  ∃ μ : PartialMatching m n, I.IsStable μ ∧ μ u = some w

/-- Definition (valid partner of a woman, `main.tex:196-199`): man `u` is a valid partner of
woman `w` if there exists a stable matching pairing `w` with `u`. -/
@[expose] def IsValidPartnerForWoman (w : Fin n) (u : Fin m) : Prop :=
  ∃ μ : PartialMatching m n, I.IsStable μ ∧ μ.symm w = some u

/-- Definition (best valid partner of a man, `main.tex:200`): `w` is a valid partner of `u` and
no valid partner of `u` is strictly preferred by `u` to `w`. -/
@[expose] def IsBestValidPartnerForMan (u : Fin m) (w : Fin n) : Prop :=
  I.IsValidPartnerForMan u w ∧ ∀ w', I.IsValidPartnerForMan u w' → I.menRank u w ≤ I.menRank u w'

/-- Definition (best valid partner of a woman, `main.tex:200`): `u` is a valid partner of `w`
and no valid partner of `w` is strictly preferred by `w` to `u`. -/
@[expose] def IsBestValidPartnerForWoman (w : Fin n) (u : Fin m) : Prop :=
  I.IsValidPartnerForWoman w u ∧
    ∀ u', I.IsValidPartnerForWoman w u' → I.womenRank w u ≤ I.womenRank w u'

/-- The men-optimal stable matching computed by proposer-proposing Gale–Shapley deferred
acceptance (`Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.deferredAcceptance`). -/
@[expose] def menOptimal : PartialMatching m n :=
  I.toIncomplete.deferredAcceptance

/-- The women-optimal stable matching computed by receiver-proposing Gale–Shapley deferred
acceptance. -/
@[expose] def womenOptimal : PartialMatching m n :=
  I.toIncomplete.receiverDeferredAcceptance

theorem isStable_menOptimal : I.IsStable I.menOptimal :=
  (I.isStable_iff_toIncomplete _).2 I.toIncomplete.isStable_deferredAcceptance

theorem isStable_womenOptimal : I.IsStable I.womenOptimal :=
  (I.isStable_iff_toIncomplete _).2 I.toIncomplete.isStable_receiverDeferredAcceptance

theorem exists_isStable : ∃ μ : PartialMatching m n, I.IsStable μ :=
  ⟨I.menOptimal, I.isStable_menOptimal⟩

/-- Every man matched in `I.menOptimal` receives his best valid partner (`main.tex:208-210`). -/
theorem isBestValidPartnerForMan_menOptimal {u : Fin m} {w : Fin n} (h : I.menOptimal u = some w) :
    I.IsBestValidPartnerForMan u w := by
  refine ⟨⟨I.menOptimal, I.isStable_menOptimal, h⟩, ?_⟩
  rintro w' ⟨μ, hμ, hμu⟩
  have hle := I.toIncomplete.propRank_deferredAcceptance_le_of_isStable
    ((I.isStable_iff_toIncomplete μ).1 hμ) u
  change I.toIncomplete.propRank u (I.menOptimal u) ≤ I.toIncomplete.propRank u (μ u) at hle
  rw [h, hμu, I.toIncomplete_propRank_some, I.toIncomplete_propRank_some] at hle
  exact hle

/-- Every woman matched in `I.womenOptimal` receives her best valid partner. -/
theorem isBestValidPartnerForWoman_womenOptimal {w : Fin n} {u : Fin m}
    (h : I.womenOptimal.symm w = some u) :
    I.IsBestValidPartnerForWoman w u := by
  refine ⟨⟨I.womenOptimal, I.isStable_womenOptimal, h⟩, ?_⟩
  rintro u' ⟨μ, hμ, hμw⟩
  have hle := I.toIncomplete.isReceiverOptimal_receiverDeferredAcceptance.2 μ
    ((I.isStable_iff_toIncomplete μ).1 hμ) w
  change I.toIncomplete.recvRank w (I.womenOptimal.symm w) ≤
    I.toIncomplete.recvRank w (μ.symm w) at hle
  rw [h, hμw, I.toIncomplete_recvRank_some, I.toIncomplete_recvRank_some] at hle
  exact hle

/-- Rural Hospitals Theorem (`main.tex:215-217`), recalled from `CslibFrontier`: all stable
matchings match the exact same set of men. -/
theorem matchedMen_eq_of_isStable {μ ν : PartialMatching m n}
    (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    PartialMatching.matchedProposers μ = PartialMatching.matchedProposers ν :=
  I.toIncomplete.matchedProposers_eq_of_isStable
    ((I.isStable_iff_toIncomplete μ).1 hμ) ((I.isStable_iff_toIncomplete ν).1 hν)

/-- Rural Hospitals Theorem (`main.tex:215-217`), recalled from `CslibFrontier`: all stable
matchings match the exact same set of women. -/
theorem matchedWomen_eq_of_isStable {μ ν : PartialMatching m n}
    (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    PartialMatching.matchedReceivers μ = PartialMatching.matchedReceivers ν :=
  I.toIncomplete.matchedReceivers_eq_of_isStable
    ((I.isStable_iff_toIncomplete μ).1 hμ) ((I.isStable_iff_toIncomplete ν).1 hν)

/-- In a complete-preference stable matching, it is impossible for both a man and a woman to be
unmatched. -/
theorem not_unmatched_both_of_isStable {μ : PartialMatching m n} (hμ : I.IsStable μ)
    (u : Fin m) (w : Fin n) (hu : μ u = none) (hw : μ.symm w = none) : False :=
  hμ u w ⟨by simp [hu], Or.inl hu, Or.inl hw⟩

/-- In a complete-preference stable matching, every man is matched whenever `m ≤ n`. -/
theorem isSome_of_isStable_of_le {μ : PartialMatching m n} (hμ : I.IsStable μ)
    (hmn : m ≤ n) (u : Fin m) : (μ u).isSome := by
  by_contra h
  rw [Option.not_isSome_iff_eq_none] at h
  have hlt : (PartialMatching.matchedProposers μ).card < m := by
    have hss : PartialMatching.matchedProposers μ ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : u ∈ PartialMatching.matchedProposers μ := heq ▸ Finset.mem_univ u
      rw [PartialMatching.mem_matchedProposers, h] at hmem
      exact Bool.false_ne_true hmem
    simpa using Finset.card_lt_card hss
  have hltW : (PartialMatching.matchedReceivers μ).card < (Finset.univ : Finset (Fin n)).card := by
    rw [PartialMatching.card_matchedReceivers, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hltW
  rw [PartialMatching.mem_matchedReceivers, Option.not_isSome_iff_eq_none] at hw
  exact I.not_unmatched_both_of_isStable hμ u w h hw

/-- In a complete-preference stable matching, every woman is matched whenever `n ≤ m`. -/
theorem isSome_symm_of_isStable_of_le {μ : PartialMatching m n} (hμ : I.IsStable μ)
    (hnm : n ≤ m) (w : Fin n) : (μ.symm w).isSome := by
  by_contra h
  rw [Option.not_isSome_iff_eq_none] at h
  have hlt : (PartialMatching.matchedReceivers μ).card < n := by
    have hss : PartialMatching.matchedReceivers μ ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : w ∈ PartialMatching.matchedReceivers μ := heq ▸ Finset.mem_univ w
      rw [PartialMatching.mem_matchedReceivers, h] at hmem
      exact Bool.false_ne_true hmem
    simpa using Finset.card_lt_card hss
  have hltU : (PartialMatching.matchedProposers μ).card < (Finset.univ : Finset (Fin m)).card := by
    rw [← PartialMatching.card_matchedReceivers, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hltU
  rw [PartialMatching.mem_matchedProposers, Option.not_isSome_iff_eq_none] at hu
  exact I.not_unmatched_both_of_isStable hμ u w hu h

/-- Every stable matching of a complete-preference instance has size `min m n`. -/
theorem card_matchedProposers_of_isStable {μ : PartialMatching m n} (hμ : I.IsStable μ) :
    (PartialMatching.matchedProposers μ).card = min m n := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    have heq : PartialMatching.matchedProposers μ = Finset.univ := by
      ext u
      simp [PartialMatching.mem_matchedProposers, I.isSome_of_isStable_of_le hμ hmn u]
    simp [heq]
  · rw [min_eq_right hnm, ← PartialMatching.card_matchedReceivers]
    have heq : PartialMatching.matchedReceivers μ = Finset.univ := by
      ext w
      simp [PartialMatching.mem_matchedReceivers, I.isSome_symm_of_isStable_of_le hμ hnm w]
    simp [heq]

/-! ### Sub-instance restriction API (`restrict U W`) -/

private theorem idxOf_filter_lt_iff {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (p : α → Bool) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hpa : p a = true) (hpb : p b = true) :
    (l.filter p).idxOf a < (l.filter p).idxOf b ↔ l.idxOf a < l.idxOf b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · simp
    · have hne : a ≠ b := fun h => hnd.1 (h ▸ hb')
      simp [hpa, List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
    · have hne : b ≠ a := fun h => hnd.1 (h ▸ ha')
      simp [hpb, List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
    · have hxa : x ≠ a := fun h => hnd.1 (h ▸ ha')
      have hxb : x ≠ b := fun h => hnd.1 (h ▸ hb')
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb, Nat.succ_lt_succ_iff]
      simp only [List.filter_cons]
      by_cases hpx : p x = true
      · rw [ite_eq_left hpx, List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb,
          Nat.succ_lt_succ_iff]
        exact ih hnd.2 ha' hb'
      · rw [ite_eq_right hpx]
        exact ih hnd.2 ha' hb'

theorem mem_restrict_propPref_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    (u : Fin m) (w : Fin n) :
    w ∈ (I.restrict U W).propPref u ↔ u ∈ U ∧ w ∈ W := by
  by_cases hu : u ∈ U
  · simp only [restrict, hu, ↓reduceIte, List.mem_filter, decide_eq_true_eq, true_and,
      and_iff_right_iff_imp]
    intro _
    exact I.mem_toIncomplete_propPref u w
  · simp [restrict, hu]

theorem mem_restrict_recvPref_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    (w : Fin n) (u : Fin m) :
    u ∈ (I.restrict U W).recvPref w ↔ w ∈ W ∧ u ∈ U := by
  by_cases hw : w ∈ W
  · simp only [restrict, hw, ↓reduceIte, List.mem_filter, decide_eq_true_eq, true_and,
      and_iff_right_iff_imp]
    intro _
    exact I.mem_toIncomplete_recvPref w u
  · simp [restrict, hw]

theorem nodup_restrict_propPref (U : Finset (Fin m)) (W : Finset (Fin n)) (u : Fin m) :
    ((I.restrict U W).propPref u).Nodup := by
  by_cases hu : u ∈ U
  · simp only [restrict, hu, ↓reduceIte]
    exact (I.nodup_toIncomplete_propPref u).filter _
  · simp [restrict, hu]

theorem nodup_restrict_recvPref (U : Finset (Fin m)) (W : Finset (Fin n)) (w : Fin n) :
    ((I.restrict U W).recvPref w).Nodup := by
  by_cases hw : w ∈ W
  · simp only [restrict, hw, ↓reduceIte]
    exact (I.nodup_toIncomplete_recvPref w).filter _
  · simp [restrict, hw]

theorem restrict_propRank_lt_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    {u : Fin m} (hu : u ∈ U) {w₁ w₂ : Fin n} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    (I.restrict U W).propRank u (some w₁) < (I.restrict U W).propRank u (some w₂) ↔
      I.menRank u w₁ < I.menRank u w₂ := by
  simp only [IncompleteInstance.propRank_some, restrict, hu, ↓reduceIte]
  have hlt := idxOf_filter_lt_iff (l := List.ofFn (I.menPref u))
    (I.nodup_toIncomplete_propPref u) (fun x => decide (x ∈ W))
    (I.mem_toIncomplete_propPref u w₁) (I.mem_toIncomplete_propPref u w₂)
    (by simp [hw₁]) (by simp [hw₂])
  rw [hlt]
  change I.toIncomplete.propRank u (some w₁) < I.toIncomplete.propRank u (some w₂) ↔ _
  rw [I.toIncomplete_propRank_some, I.toIncomplete_propRank_some]
  rfl

theorem restrict_propRank_le_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    {u : Fin m} (hu : u ∈ U) {w₁ w₂ : Fin n} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    (I.restrict U W).propRank u (some w₁) ≤ (I.restrict U W).propRank u (some w₂) ↔
      I.menRank u w₁ ≤ I.menRank u w₂ := by
  rw [← not_lt, ← not_lt, I.restrict_propRank_lt_iff hu hw₂ hw₁]

theorem restrict_recvRank_lt_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    {w : Fin n} (hw : w ∈ W) {u₁ u₂ : Fin m} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    (I.restrict U W).recvRank w (some u₁) < (I.restrict U W).recvRank w (some u₂) ↔
      I.womenRank w u₁ < I.womenRank w u₂ := by
  simp only [IncompleteInstance.recvRank_some, restrict, hw, ↓reduceIte]
  have hlt := idxOf_filter_lt_iff (l := List.ofFn (I.womenPref w))
    (I.nodup_toIncomplete_recvPref w) (fun x => decide (x ∈ U))
    (I.mem_toIncomplete_recvPref w u₁) (I.mem_toIncomplete_recvPref w u₂)
    (by simp [hu₁]) (by simp [hu₂])
  rw [hlt]
  change I.toIncomplete.recvRank w (some u₁) < I.toIncomplete.recvRank w (some u₂) ↔ _
  rw [I.toIncomplete_recvRank_some, I.toIncomplete_recvRank_some]
  rfl

theorem restrict_recvRank_le_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    {w : Fin n} (hw : w ∈ W) {u₁ u₂ : Fin m} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    (I.restrict U W).recvRank w (some u₁) ≤ (I.restrict U W).recvRank w (some u₂) ↔
      I.womenRank w u₁ ≤ I.womenRank w u₂ := by
  rw [← not_lt, ← not_lt, I.restrict_recvRank_lt_iff hw hu₂ hu₁]

/-- Stability on `I.restrict U W` means `μ` only matches pairs in `U × W` and admits no
blocking pair `(u, w) ∈ U × W` with respect to the preferences of `I`. -/
theorem isStable_restrict_iff {U : Finset (Fin m)} {W : Finset (Fin n)}
    (μ : PartialMatching m n) :
    (I.restrict U W).IsStable μ ↔
      (∀ u w, μ u = some w → u ∈ U ∧ w ∈ W) ∧
      ∀ u ∈ U, ∀ w ∈ W,
        ¬ ((μ u = none ∨ ∃ w', μ u = some w' ∧ I.menRank u w < I.menRank u w') ∧
           (μ.symm w = none ∨ ∃ u', μ.symm w = some u' ∧ I.womenRank w u < I.womenRank w u')) := by
  constructor
  · rintro ⟨hir, hnb⟩
    have hdom : ∀ u w, μ u = some w → u ∈ U ∧ w ∈ W := fun u w h =>
      (I.mem_restrict_propPref_iff u w).1 (hir u w h).1
    refine ⟨hdom, fun u hu w hw ⟨hpu, hwu⟩ => hnb u w ⟨?_, ?_⟩⟩
    · rcases hpu with hnone | ⟨w', hw', hlt⟩
      · rw [hnone, (I.restrict U W).propRank_some_lt_none_iff, I.mem_restrict_propPref_iff]
        exact ⟨hu, hw⟩
      · rw [hw', I.restrict_propRank_lt_iff hu hw (hdom u w' hw').2]
        exact hlt
    · rcases hwu with hnone | ⟨u', hu', hlt⟩
      · rw [hnone, (I.restrict U W).recvRank_some_lt_none_iff, I.mem_restrict_recvPref_iff]
        exact ⟨hw, hu⟩
      · rw [hu', I.restrict_recvRank_lt_iff hw hu (hdom u' w (μ.eq_some_iff.1 hu')).1]
        exact hlt
  · rintro ⟨hdom, hnb⟩
    refine ⟨fun u w h => ?_, fun u w ⟨hpu, hwu⟩ => ?_⟩
    · have ⟨hu, hw⟩ := hdom u w h
      exact ⟨(I.mem_restrict_propPref_iff u w).2 ⟨hu, hw⟩,
        (I.mem_restrict_recvPref_iff w u).2 ⟨hw, hu⟩⟩
    · have ⟨hu, hw⟩ := (I.mem_restrict_propPref_iff u w).1
        (IncompleteInstance.IsBlockingPair.mem_propPref (I.restrict U W) ⟨hpu, hwu⟩)
      refine hnb u hu w hw ⟨?_, ?_⟩
      · cases hμu : μ u with
        | none => exact Or.inl rfl
        | some w' =>
          rw [hμu, I.restrict_propRank_lt_iff hu hw (hdom u w' hμu).2] at hpu
          exact Or.inr ⟨w', rfl, hpu⟩
      · cases hμw : μ.symm w with
        | none => exact Or.inl rfl
        | some u' =>
          rw [hμw, I.restrict_recvRank_lt_iff hw hu (hdom u' w (μ.eq_some_iff.1 hμw)).1] at hwu
          exact Or.inr ⟨u', rfl, hwu⟩

/-- In a stable matching of `I.restrict U W`, every active man is matched whenever `|U| ≤ |W|`. -/
theorem isSome_of_isStable_restrict_of_le {U : Finset (Fin m)} {W : Finset (Fin n)}
    {μ : PartialMatching m n} (hμ : (I.restrict U W).IsStable μ)
    (hUW : U.card ≤ W.card) {u : Fin m} (hu : u ∈ U) : (μ u).isSome := by
  have ⟨hdom, hnb⟩ := (I.isStable_restrict_iff μ).1 hμ
  by_contra h
  rw [Option.not_isSome_iff_eq_none] at h
  have hsubU : PartialMatching.matchedProposers μ ⊆ U := fun x hx => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (PartialMatching.mem_matchedProposers.1 hx)
    exact (hdom x w hw).1
  have hltU : (PartialMatching.matchedProposers μ).card < U.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsubU, fun heq => ?_⟩)
    have hmem : u ∈ PartialMatching.matchedProposers μ := heq ▸ hu
    rw [PartialMatching.mem_matchedProposers, h] at hmem
    exact Bool.false_ne_true hmem
  have hltW : (PartialMatching.matchedReceivers μ).card < W.card := by
    rw [PartialMatching.card_matchedReceivers]
    omega
  obtain ⟨w, hwW, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hltW
  rw [PartialMatching.mem_matchedReceivers, Option.not_isSome_iff_eq_none] at hw
  exact hnb u hu w hwW ⟨Or.inl h, Or.inl hw⟩

/-- In a stable matching of `I.restrict U W`, every active woman is matched whenever `|W| ≤ |U|`. -/
theorem isSome_symm_of_isStable_restrict_of_le {U : Finset (Fin m)} {W : Finset (Fin n)}
    {μ : PartialMatching m n} (hμ : (I.restrict U W).IsStable μ)
    (hWU : W.card ≤ U.card) {w : Fin n} (hw : w ∈ W) : (μ.symm w).isSome := by
  have ⟨hdom, hnb⟩ := (I.isStable_restrict_iff μ).1 hμ
  by_contra h
  rw [Option.not_isSome_iff_eq_none] at h
  have hsubW : PartialMatching.matchedReceivers μ ⊆ W := fun y hy => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (PartialMatching.mem_matchedReceivers.1 hy)
    exact (hdom u y (μ.eq_some_iff.1 hu)).2
  have hltW : (PartialMatching.matchedReceivers μ).card < W.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsubW, fun heq => ?_⟩)
    have hmem : w ∈ PartialMatching.matchedReceivers μ := heq ▸ hw
    rw [PartialMatching.mem_matchedReceivers, h] at hmem
    exact Bool.false_ne_true hmem
  have hltU : (PartialMatching.matchedProposers μ).card < U.card := by
    rw [← PartialMatching.card_matchedReceivers]
    omega
  obtain ⟨u, huU, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hltU
  rw [PartialMatching.mem_matchedProposers, Option.not_isSome_iff_eq_none] at hu
  exact hnb u huU w hw ⟨Or.inl hu, Or.inl h⟩

/-- Every stable matching of `I.restrict U W` matches `min U.card W.card` pairs. -/
theorem card_matchedProposers_of_isStable_restrict {U : Finset (Fin m)} {W : Finset (Fin n)}
    {μ : PartialMatching m n} (hμ : (I.restrict U W).IsStable μ) :
    (PartialMatching.matchedProposers μ).card = min U.card W.card := by
  have ⟨hdom, _⟩ := (I.isStable_restrict_iff μ).1 hμ
  rcases le_total U.card W.card with hUW | hWU
  · rw [min_eq_left hUW]
    have heq : PartialMatching.matchedProposers μ = U := by
      ext u
      rw [PartialMatching.mem_matchedProposers]
      constructor
      · intro hs
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        exact (hdom u w hw).1
      · exact I.isSome_of_isStable_restrict_of_le hμ hUW
    rw [heq]
  · rw [min_eq_right hWU, ← PartialMatching.card_matchedReceivers]
    have heq : PartialMatching.matchedReceivers μ = W := by
      ext w
      rw [PartialMatching.mem_matchedReceivers]
      constructor
      · intro hs
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
        exact (hdom u w (μ.eq_some_iff.1 hu)).2
      · exact I.isSome_symm_of_isStable_restrict_of_le hμ hWU
    rw [heq]

private theorem list_eq_of_nodup_of_order_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (hord : ∀ x ∈ l₁, ∀ y ∈ l₁, l₁.idxOf x < l₁.idxOf y ↔ l₂.idxOf x < l₂.idxOf y) :
    l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    have h1 := List.Perm.length_eq ((List.perm_ext_iff_of_nodup hnd₁ hnd₂).2 hmem)
    exact h1
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  by_contra hne
  set a := l₁[i]
  set b := l₂[i]
  have ha₁ : a ∈ l₁ := List.getElem_mem hi₁
  have hb₂ : b ∈ l₂ := List.getElem_mem hi₂
  have ha₂ : a ∈ l₂ := (hmem a).1 ha₁
  have hb₁ : b ∈ l₁ := (hmem b).2 hb₂
  have hidx_a1 : l₁.idxOf a = i := hnd₁.idxOf_getElem i hi₁
  have hidx_a2_ne : l₂.idxOf a ≠ i := by
    intro heq
    have hget : l₂[l₂.idxOf a]'(List.idxOf_lt_length_iff.2 ha₂) = a := List.getElem_idxOf _
    simp only [heq] at hget
    exact hne hget.symm
  -- Count elements preceding `a` in `l₁` vs `l₂`: the bijective order-preserving correspondence
  -- forces `l₁.idxOf a = l₂.idxOf a`.
  have hcard_eq :
      (l₁.toFinset.filter (fun x => l₁.idxOf x < l₁.idxOf a)).card =
      (l₂.toFinset.filter (fun x => l₂.idxOf x < l₂.idxOf a)).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨(hmem x).1 hx, (hord x hx a ha₁).1 hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨(hmem x).2 hx, (hord x ((hmem x).2 hx) a ha₁).2 hlt⟩
  have hcard_idx : ∀ {l : List α} (hnd : l.Nodup) {x : α} (hx : x ∈ l),
      (l.toFinset.filter (fun y => l.idxOf y < l.idxOf x)).card = l.idxOf x := by
    intro l hnd x hx
    have hbij : (l.toFinset.filter (fun y => l.idxOf y < l.idxOf x)).card =
        (Finset.range (l.idxOf x)).card := by
      refine Finset.card_bij (fun y _ => l.idxOf y)
        (fun y hy => Finset.mem_range.2 (Finset.mem_filter.1 hy).2)
        (fun y₁ hy₁ y₂ hy₂ hEq =>
          (List.idxOf_inj (List.mem_toFinset.1 (Finset.mem_filter.1 hy₁).1)).1 hEq)
        (fun k hk => ?_)
      have hk_lt : k < l.length := (Finset.mem_range.1 hk).trans (List.idxOf_lt_length_iff.2 hx)
      refine ⟨l[k], Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem hk_lt), ?_⟩,
        hnd.idxOf_getElem k hk_lt⟩
      rw [hnd.idxOf_getElem k hk_lt]
      exact Finset.mem_range.1 hk
    simpa [Finset.card_range] using hbij
  rw [hcard_idx hnd₁ ha₁, hcard_idx hnd₂ ha₂, hidx_a1] at hcard_eq
  exact hidx_a2_ne hcard_eq.symm

/-- Causality of sub-instance restriction: if two `CompleteInstance`s agree on all pairwise
preference comparisons on `U × W`, then their restricted `IncompleteInstance`s are equal. -/
theorem restrict_eq_of_order_eq {I J : CompleteInstance m n}
    {U : Finset (Fin m)} {W : Finset (Fin n)}
    (hU : ∀ u ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      I.menRank u w₁ < I.menRank u w₂ ↔ J.menRank u w₁ < J.menRank u w₂)
    (hW : ∀ w ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      I.womenRank w u₁ < I.womenRank w u₂ ↔ J.womenRank w u₁ < J.womenRank w u₂) :
    I.restrict U W = J.restrict U W := by
  cases h : I.restrict U W
  have hprop : (I.restrict U W).propPref = (J.restrict U W).propPref := by
    funext u
    by_cases hu : u ∈ U
    · refine list_eq_of_nodup_of_order_eq
        (I.nodup_restrict_propPref U W u) (J.nodup_restrict_propPref U W u)
        (fun w => by simp [I.mem_restrict_propPref_iff, J.mem_restrict_propPref_iff])
        (fun w₁ hw₁ w₂ hw₂ => ?_)
      have hw₁W := ((I.mem_restrict_propPref_iff u w₁).1 hw₁).2
      have hw₂W := ((I.mem_restrict_propPref_iff u w₂).1 hw₂).2
      change (I.restrict U W).propRank u (some w₁) < (I.restrict U W).propRank u (some w₂) ↔
        (J.restrict U W).propRank u (some w₁) < (J.restrict U W).propRank u (some w₂)
      rw [I.restrict_propRank_lt_iff hu hw₁W hw₂W, J.restrict_propRank_lt_iff hu hw₁W hw₂W]
      exact hU u hu w₁ hw₁W w₂ hw₂W
    · simp [restrict, hu]
  have hrecv : (I.restrict U W).recvPref = (J.restrict U W).recvPref := by
    funext w
    by_cases hw : w ∈ W
    · refine list_eq_of_nodup_of_order_eq
        (I.nodup_restrict_recvPref U W w) (J.nodup_restrict_recvPref U W w)
        (fun u => by simp [I.mem_restrict_recvPref_iff, J.mem_restrict_recvPref_iff])
        (fun u₁ hu₁ u₂ hu₂ => ?_)
      have hu₁U := ((I.mem_restrict_recvPref_iff w u₁).1 hu₁).2
      have hu₂U := ((I.mem_restrict_recvPref_iff w u₂).1 hu₂).2
      change (I.restrict U W).recvRank w (some u₁) < (I.restrict U W).recvRank w (some u₂) ↔
        (J.restrict U W).recvRank w (some u₁) < (J.restrict U W).recvRank w (some u₂)
      rw [I.restrict_recvRank_lt_iff hw hu₁U hu₂U, J.restrict_recvRank_lt_iff hw hu₁U hu₂U]
      exact hW w hw u₁ hu₁U u₂ hu₂U
    · simp [restrict, hw]
  rw [← h]
  cases hI : I.restrict U W
  cases hJ : J.restrict U W
  rw [hI, hJ] at hprop hrecv
  simp only at hprop hrecv
  subst hprop hrecv
  rfl

/-! ### Prefix restriction to a standalone `CompleteInstance m n₁` -/

private def prefixWomenList {n₁ n₂ : ℕ} (π : Equiv.Perm (Fin n₂)) :
    List (Fin n₁) :=
  (List.ofFn π).filterMap fun w => if hw : w.val < n₁ then some ⟨w.val, hw⟩ else none

private theorem mem_prefixWomenList {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (π : Equiv.Perm (Fin n₂))
    (w : Fin n₁) : w ∈ (prefixWomenList (n₁ := n₁) π) := by
  rw [prefixWomenList, List.mem_filterMap]
  refine ⟨w.castLE h, List.mem_ofFn.2 ⟨π.symm (w.castLE h), π.apply_symm_apply _⟩, ?_⟩
  simp [w.isLt]

private theorem nodup_prefixWomenList {n₁ n₂ : ℕ} (π : Equiv.Perm (Fin n₂)) :
    (prefixWomenList (n₁ := n₁) π).Nodup := by
  refine (List.nodup_ofFn.2 π.injective).filterMap ?_
  intro a b c ha hb
  simp only [Option.mem_def] at ha hb
  split_ifs at ha hb with ha' hb'
  have hEq : (⟨a.val, ha'⟩ : Fin n₁) = ⟨b.val, hb'⟩ :=
    (Option.some.inj ha).trans (Option.some.inj hb).symm
  exact Fin.ext (by simpa using congrArg Fin.val hEq)

private theorem length_prefixWomenList {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (π : Equiv.Perm (Fin n₂)) :
    (prefixWomenList (n₁ := n₁) π).length = n₁ := by
  have hperm : (prefixWomenList (n₁ := n₁) π).Perm (List.finRange n₁) :=
    (List.perm_ext_iff_of_nodup (nodup_prefixWomenList π) (List.nodup_finRange n₁)).2
      fun w => by simp [mem_prefixWomenList h]
  simpa using hperm.length_eq

/-- Restrict a `CompleteInstance m n₂` to the first `n₁ ≤ n₂` women, yielding a standalone
`CompleteInstance m n₁` with no reference to women `n₁, …, n₂ - 1`. -/
def restrictWomen {n₁ n₂ : ℕ} (I : CompleteInstance m n₂) (h : n₁ ≤ n₂) :
    CompleteInstance m n₁ where
  menPref u :=
    permOfInjective
      (fun k => (prefixWomenList (n₁ := n₁) (I.menPref u))[k.val]'(by
        rw [length_prefixWomenList h]; exact k.isLt))
      (fun k₁ k₂ heq => Fin.ext <|
        (List.Nodup.getElem_inj_iff (nodup_prefixWomenList (I.menPref u))).1 heq)
  womenPref w := I.womenPref (w.castLE h)

private theorem ofFn_restrictWomen_menPref {n₁ n₂ : ℕ} (I : CompleteInstance m n₂)
    (h : n₁ ≤ n₂) (u : Fin m) :
    List.ofFn ((I.restrictWomen h).menPref u) = prefixWomenList (n₁ := n₁) (I.menPref u) := by
  refine List.ext_getElem (by simp [length_prefixWomenList h]) fun i hi₁ hi₂ => ?_
  rw [List.getElem_ofFn]
  rfl

private theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun h => hxa (hf h)),
        List.idxOf_cons_ne _ hxa, ih]

private theorem map_castLE_prefixWomenList {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (π : Equiv.Perm (Fin n₂)) :
    (prefixWomenList (n₁ := n₁) π).map (Fin.castLE h) =
      (List.ofFn π).filter (fun w => decide (w ∈ Finset.univ.map (Fin.castLEEmb h))) := by
  have haux : ∀ l : List (Fin n₂),
      (l.filterMap fun w => if hw : w.val < n₁ then some ⟨w.val, hw⟩ else none).map
        (Fin.castLE h) =
      l.filter (fun w => decide (w ∈ Finset.univ.map (Fin.castLEEmb h))) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hx : x.val < n₁
      · have hmem : x ∈ Finset.univ.map (Fin.castLEEmb h) :=
          Finset.mem_map.2 ⟨⟨x.val, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hx, hmem, ih]
      · have hnot : x ∉ Finset.univ.map (Fin.castLEEmb h) := by
          rintro hmem
          obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hmem
          have := congrArg Fin.val hy
          exact hx (this ▸ y.isLt)
        simp [hx, hnot, ih]
  exact haux (List.ofFn π)

theorem restrictWomen_menRank_lt_iff {n₁ n₂ : ℕ} (I : CompleteInstance m n₂) (h : n₁ ≤ n₂)
    (u : Fin m) (w₁ w₂ : Fin n₁) :
    (I.restrictWomen h).menRank u w₁ < (I.restrictWomen h).menRank u w₂ ↔
      I.menRank u (w₁.castLE h) < I.menRank u (w₂.castLE h) := by
  have h1 : ((I.restrictWomen h).menRank u w₁).val < ((I.restrictWomen h).menRank u w₂).val ↔
      (prefixWomenList (n₁ := n₁) (I.menPref u)).idxOf w₁ <
        (prefixWomenList (n₁ := n₁) (I.menPref u)).idxOf w₂ := by
    rw [← (I.restrictWomen h).toIncomplete_propRank_some,
      ← (I.restrictWomen h).toIncomplete_propRank_some]
    simp [IncompleteInstance.propRank_some, toIncomplete, ofFn_restrictWomen_menPref]
  have h2 : (prefixWomenList (n₁ := n₁) (I.menPref u)).idxOf w₁ <
        (prefixWomenList (n₁ := n₁) (I.menPref u)).idxOf w₂ ↔
      ((prefixWomenList (n₁ := n₁) (I.menPref u)).map (Fin.castLE h)).idxOf (w₁.castLE h) <
        ((prefixWomenList (n₁ := n₁) (I.menPref u)).map (Fin.castLE h)).idxOf (w₂.castLE h) := by
    rw [idxOf_map_inj _ (Fin.castLE_injective h), idxOf_map_inj _ (Fin.castLE_injective h)]
  have h3 : ((prefixWomenList (n₁ := n₁) (I.menPref u)).map (Fin.castLE h)).idxOf (w₁.castLE h) <
        ((prefixWomenList (n₁ := n₁) (I.menPref u)).map (Fin.castLE h)).idxOf (w₂.castLE h) ↔
      I.menRank u (w₁.castLE h) < I.menRank u (w₂.castLE h) := by
    rw [map_castLE_prefixWomenList]
    have hw₁ : w₁.castLE h ∈ Finset.univ.map (Fin.castLEEmb h) :=
      Finset.mem_map.2 ⟨w₁, Finset.mem_univ _, rfl⟩
    have hw₂ : w₂.castLE h ∈ Finset.univ.map (Fin.castLEEmb h) :=
      Finset.mem_map.2 ⟨w₂, Finset.mem_univ _, rfl⟩
    simpa [IncompleteInstance.propRank_some, restrict] using
      I.restrict_propRank_lt_iff (U := Finset.univ)
        (W := Finset.univ.map (Fin.castLEEmb h)) (Finset.mem_univ u) hw₁ hw₂
  exact Fin.lt_def.trans (h1.trans (h2.trans h3))

theorem restrictWomen_womenRank {n₁ n₂ : ℕ} (I : CompleteInstance m n₂) (h : n₁ ≤ n₂)
    (w : Fin n₁) (u : Fin m) :
    (I.restrictWomen h).womenRank w u = I.womenRank (w.castLE h) u := by
  simp [restrictWomen, womenRank]

end CompleteInstance

/-! ### Embedding matchings when new women arrive -/

/-- Embed a partial matching on `Fin m × Fin n₁` into `Fin m × Fin n₂` along `n₁ ≤ n₂`. -/
@[expose] def castWomen {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (μ : PartialMatching m n₁) :
    PartialMatching m n₂ where
  toFun u := (μ u).map (Fin.castLE h)
  invFun w := if hw : w.val < n₁ then μ.symm ⟨w.val, hw⟩ else none
  inv u w := by
    by_cases hw : w.val < n₁
    · simp only [hw, ↓reduceDIte, Option.map_eq_some_iff]
      constructor
      · intro hsym
        exact ⟨⟨w.val, hw⟩, μ.eq_some_iff.1 hsym, Fin.ext rfl⟩
      · rintro ⟨w', hw', hcast⟩
        have hEq : w' = ⟨w.val, hw⟩ := Fin.ext (by simpa using congrArg Fin.val hcast)
        exact μ.eq_some_iff.2 (hEq ▸ hw')
    · simp only [hw, ↓reduceDIte, reduceCtorEq, false_iff, Option.map_eq_some_iff, not_exists,
        not_and]
      intro w' _ hcast
      exact hw (congrArg Fin.val hcast ▸ w'.isLt)

theorem castWomen_apply {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (μ : PartialMatching m n₁) (u : Fin m) :
    castWomen h μ u = (μ u).map (Fin.castLE h) := rfl

theorem castWomen_symm_castLE {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (μ : PartialMatching m n₁)
    (w : Fin n₁) : (castWomen h μ).symm (w.castLE h) = μ.symm w := by
  change (if hw : (w.castLE h).val < n₁ then μ.symm ⟨(w.castLE h).val, hw⟩ else none) = μ.symm w
  simp [w.isLt]

theorem castWomen_symm_of_ge {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (μ : PartialMatching m n₁)
    {w : Fin n₂} (hw : n₁ ≤ w.val) : (castWomen h μ).symm w = none := by
  change (if hw' : w.val < n₁ then μ.symm ⟨w.val, hw'⟩ else none) = none
  exact dite_eq_right (by omega)

/-- The prefix set of the first `n₁` women inside `Fin n₂`. -/
@[expose] def prefixWomen {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Finset (Fin n₂) :=
  Finset.univ.map (Fin.castLEEmb h)

theorem mem_prefixWomen_iff {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (w : Fin n₂) :
    w ∈ prefixWomen h ↔ w.val < n₁ := by
  simp only [prefixWomen, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨w', rfl⟩
    exact w'.isLt
  · intro hw
    exact ⟨⟨w.val, hw⟩, Fin.ext rfl⟩

/-- Stability of `μ` on the standalone stage-1 instance `I.restrictWomen h` is equivalent to
stability of `castWomen h μ` on `I.restrict Finset.univ (prefixWomen h)`. -/
theorem isStable_restrictWomen_iff {m n₁ n₂ : ℕ} (I : CompleteInstance m n₂) (h : n₁ ≤ n₂)
    (μ : PartialMatching m n₁) :
    (I.restrictWomen h).IsStable μ ↔
      (I.restrict Finset.univ (prefixWomen h)).IsStable (castWomen h μ) := by
  rw [I.isStable_restrict_iff]
  constructor
  · intro hμ
    refine ⟨fun u w hw => ?_, fun u _ w hw ⟨hpu, hwu⟩ => ?_⟩
    · simp only [castWomen_apply, Option.map_eq_some_iff] at hw
      obtain ⟨w', -, rfl⟩ := hw
      exact ⟨Finset.mem_univ _, (mem_prefixWomen_iff h _).2 w'.isLt⟩
    · obtain ⟨w₀, rfl⟩ : ∃ w₀ : Fin n₁, w₀.castLE h = w :=
        ⟨⟨w.val, (mem_prefixWomen_iff h w).1 hw⟩, Fin.ext rfl⟩
      have hpu' : μ u = none ∨ ∃ w', μ u = some w' ∧
          (I.restrictWomen h).menRank u w₀ < (I.restrictWomen h).menRank u w' := by
        rcases hpu with hnone | ⟨w', hw', hlt⟩
        · left
          simpa [castWomen_apply] using hnone
        · rw [castWomen_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w₁, hw₁, rfl⟩ := hw'
          exact Or.inr ⟨w₁, hw₁, (I.restrictWomen_menRank_lt_iff h u w₀ w₁).2 hlt⟩
      have hwu' : μ.symm w₀ = none ∨ ∃ u', μ.symm w₀ = some u' ∧
          (I.restrictWomen h).womenRank w₀ u < (I.restrictWomen h).womenRank w₀ u' := by
        rw [castWomen_symm_castLE] at hwu
        simpa only [CompleteInstance.restrictWomen_womenRank] using hwu
      have hne : μ u ≠ some w₀ := by
        intro heq
        rcases hpu' with hnone | ⟨w', hw', hlt⟩
        · simp [heq] at hnone
        · have : w' = w₀ := Option.some.inj (hw'.symm.trans heq)
          exact lt_irrefl _ (this ▸ hlt)
      exact hμ u w₀ ⟨hne, hpu', hwu'⟩
  · rintro ⟨_, hnb⟩ u w₀ ⟨_, hpu, hwu⟩
    refine hnb u (Finset.mem_univ u) (w₀.castLE h) ((mem_prefixWomen_iff h _).2 w₀.isLt) ⟨?_, ?_⟩
    · rcases hpu with hnone | ⟨w', hw', hlt⟩
      · left; simp [castWomen_apply, hnone]
      · exact Or.inr ⟨w'.castLE h, by simp [castWomen_apply, hw'],
          (I.restrictWomen_menRank_lt_iff h u w₀ w').1 hlt⟩
    · rw [castWomen_symm_castLE]
      simpa only [CompleteInstance.restrictWomen_womenRank] using hwu

/-- `castWomen h` commutes with taking the men-optimal matching. -/
theorem castWomen_menOptimal_restrictWomen {m n₁ n₂ : ℕ} (I : CompleteInstance m n₂)
    (h : n₁ ≤ n₂) :
    castWomen h (I.restrictWomen h).menOptimal =
      (I.restrict Finset.univ (prefixWomen h)).deferredAcceptance := by
  have hst : (I.restrict Finset.univ (prefixWomen h)).IsStable
      (castWomen h (I.restrictWomen h).menOptimal) :=
    (isStable_restrictWomen_iff I h _).1 (I.restrictWomen h).isStable_menOptimal
  refine ((I.restrict Finset.univ (prefixWomen h)).isProposerOptimal_iff _).1
    ⟨hst, fun ν hν u => ?_⟩
  have hdom := ((I.isStable_restrict_iff ν).1 hν).1
  let f : Fin m → Option (Fin n₁) := fun x =>
    (ν x).bind fun w => if hw : w.val < n₁ then some ⟨w.val, hw⟩ else none
  have hf_eq : ∀ x w (hνx : ν x = some w),
      f x = some ⟨w.val, (mem_prefixWomen_iff h w).1 (hdom x w hνx).2⟩ := by
    intro x w hνx
    have hw : w.val < n₁ := (mem_prefixWomen_iff h w).1 (hdom x w hνx).2
    simp [f, hνx, hw]
  have hf_none : ∀ x, ν x = none → f x = none := fun x hνx => by simp [f, hνx]
  let ν₁ : PartialMatching m n₁ :=
    PartialMatching.ofInjOn f (fun x y w hx hy => by
      cases hνx : ν x with
      | none => rw [hf_none x hνx] at hx; cases hx
      | some wx =>
        cases hνy : ν y with
        | none => rw [hf_none y hνy] at hy; cases hy
        | some wy =>
          rw [hf_eq x wx hνx] at hx
          rw [hf_eq y wy hνy] at hy
          have hxy : wx = wy := Fin.ext
            ((congrArg Fin.val (Option.some.inj hx)).trans
              (congrArg Fin.val (Option.some.inj hy)).symm)
          exact ν.inj hνx (hxy ▸ hνy))
  have hcast : castWomen h ν₁ = ν := by
    refine PEquiv.ext fun x => ?_
    simp only [castWomen_apply, ν₁, PartialMatching.ofInjOn_apply]
    cases hνx : ν x with
    | none => rw [hf_none x hνx]; rfl
    | some w => rw [hf_eq x w hνx]; rfl
  have hν₁_st : (I.restrictWomen h).IsStable ν₁ :=
    (isStable_restrictWomen_iff I h ν₁).2 (hcast.symm ▸ hν)
  have hopt := (I.restrictWomen h).toIncomplete.propRank_deferredAcceptance_le_of_isStable
    (((I.restrictWomen h).isStable_iff_toIncomplete ν₁).1 hν₁_st) u
  change (I.restrictWomen h).toIncomplete.propRank u ((I.restrictWomen h).menOptimal u) ≤
    (I.restrictWomen h).toIncomplete.propRank u (ν₁ u) at hopt
  cases hM : (I.restrictWomen h).menOptimal u with
  | none =>
    cases hN : ν₁ u with
    | none =>
      have hcastN : ν u = none := by
        rw [← hcast, castWomen_apply, hN]; rfl
      simp [castWomen_apply, hM, hcastN]
    | some w' =>
      rw [hM, hN, CompleteInstance.toIncomplete_propRank_none,
        CompleteInstance.toIncomplete_propRank_some] at hopt
      exact absurd hopt (not_le.2 ((I.restrictWomen h).menRank u w').isLt)
  | some w =>
    cases hN : ν₁ u with
    | none =>
      have hcastN : ν u = none := by
        rw [← hcast, castWomen_apply, hN]; rfl
      rw [hcastN, castWomen_apply, hM, Option.map_some]
      exact (I.restrict Finset.univ (prefixWomen h)).propRank_le_propRank_none u _
    | some w' =>
      have hcastN : ν u = some (w'.castLE h) := by
        rw [← hcast, castWomen_apply, hN]; rfl
      rw [hcastN, castWomen_apply, hM, Option.map_some]
      rw [hM, hN, CompleteInstance.toIncomplete_propRank_some,
        CompleteInstance.toIncomplete_propRank_some] at hopt
      rw [I.restrict_propRank_le_iff (Finset.mem_univ u)
        ((mem_prefixWomen_iff h _).2 w.isLt) ((mem_prefixWomen_iff h _).2 w'.isLt)]
      exact (not_lt.1 fun hlt => (not_lt.2 hopt) ((I.restrictWomen_menRank_lt_iff h u w' w).2 hlt))

/-! ### Matching edge sets, divorces, and men-dominance (`main.tex:239, 242, 267-269`) -/

/-- The finite set of matched pairs `(u, w)` in a partial matching `μ`. -/
@[expose] def matchingEdges {m n : ℕ} (μ : PartialMatching m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p => μ p.1 = some p.2

theorem mem_matchingEdges {m n : ℕ} {μ : PartialMatching m n} {p : Fin m × Fin n} :
    p ∈ matchingEdges μ ↔ μ p.1 = some p.2 := by
  simp [matchingEdges]

theorem card_matchingEdges {m n : ℕ} (μ : PartialMatching m n) :
    (matchingEdges μ).card = (PartialMatching.matchedProposers μ).card := by
  refine Finset.card_bij (fun p _ => p.1)
    (fun p hp => PartialMatching.mem_matchedProposers.2 (by
      rw [mem_matchingEdges.1 hp]; rfl))
    (fun p₁ hp₁ p₂ hp₂ hEq => Prod.ext hEq (Option.some.inj <|
      (mem_matchingEdges.1 hp₁).symm.trans (hEq ▸ mem_matchingEdges.1 hp₂)))
    (fun u hu => ?_)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (PartialMatching.mem_matchedProposers.1 hu)
  exact ⟨(u, w), mem_matchingEdges.2 hw, rfl⟩

/-- The set of divorced pairs `M₁ \ M₂` that appear in `M₁` but not in `M₂` (`main.tex:239`). -/
@[expose] def divorces {m n : ℕ} (M₁ M₂ : PartialMatching m n) : Finset (Fin m × Fin n) :=
  matchingEdges M₁ \ matchingEdges M₂

/-- The number of divorces `|M₁ \ M₂|` between two matchings (`main.tex:239`). -/
@[expose] def divorceCount {m n : ℕ} (M₁ M₂ : PartialMatching m n) : ℕ :=
  (divorces M₁ M₂).card

/-- The set of preserved pairs `M₁ ∩ M₂` shared by both matchings (`main.tex:242`). -/
@[expose] def sharedPairs {m n : ℕ} (M₁ M₂ : PartialMatching m n) : Finset (Fin m × Fin n) :=
  matchingEdges M₁ ∩ matchingEdges M₂

theorem mem_divorces {m n : ℕ} {M₁ M₂ : PartialMatching m n} {p : Fin m × Fin n} :
    p ∈ divorces M₁ M₂ ↔ M₁ p.1 = some p.2 ∧ M₂ p.1 ≠ some p.2 := by
  simp [divorces, mem_matchingEdges]

theorem mem_sharedPairs {m n : ℕ} {M₁ M₂ : PartialMatching m n} {p : Fin m × Fin n} :
    p ∈ sharedPairs M₁ M₂ ↔ M₁ p.1 = some p.2 ∧ M₂ p.1 = some p.2 := by
  simp [sharedPairs, mem_matchingEdges]

/-- The set of men who divorced between `M₁` and `M₂` (matched in `M₁` to a partner different
from their outcome in `M₂`). -/
@[expose] def divorcedMen {m n : ℕ} (M₁ M₂ : PartialMatching m n) : Finset (Fin m) :=
  Finset.univ.filter fun u => (M₁ u).isSome ∧ M₁ u ≠ M₂ u

theorem mem_divorcedMen {m n : ℕ} {M₁ M₂ : PartialMatching m n} {u : Fin m} :
    u ∈ divorcedMen M₁ M₂ ↔ (M₁ u).isSome ∧ M₁ u ≠ M₂ u := by
  simp [divorcedMen]

theorem divorceCount_eq_card_divorcedMen {m n : ℕ} (M₁ M₂ : PartialMatching m n) :
    divorceCount M₁ M₂ = (divorcedMen M₁ M₂).card := by
  refine Finset.card_bij (fun p _ => p.1)
    (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ hEq => Prod.ext hEq (Option.some.inj <|
      (mem_divorces.1 hp₁).1.symm.trans (hEq ▸ (mem_divorces.1 hp₂).1)))
    (fun u hu => ?_)
  · have ⟨h1, h2⟩ := mem_divorces.1 hp
    refine mem_divorcedMen.2 ⟨by simp [h1], fun heq => h2 (heq.symm.trans h1)⟩
  · have ⟨h1, h2⟩ := mem_divorcedMen.1 hu
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h1
    exact ⟨(u, w), mem_divorces.2 ⟨hw, fun h => h2 (hw.trans h.symm)⟩, rfl⟩

/-- `|M₁ \ M₂| + |M₁ ∩ M₂| = |M₁|` (`main.tex:242`). -/
theorem divorceCount_add_card_sharedPairs {m n : ℕ} (M₁ M₂ : PartialMatching m n) :
    divorceCount M₁ M₂ + (sharedPairs M₁ M₂).card = (matchingEdges M₁).card := by
  simp [divorceCount, divorces, sharedPairs]

/-- When `M₁` is fixed (or has equal cardinality to `M₁'`), minimizing `|M₁ \ M₂|` is equivalent
to maximizing `|M₁ ∩ M₂|` (`main.tex:242`). -/
theorem divorceCount_le_iff_card_sharedPairs_ge {m n : ℕ}
    {M₁ M₂ M₂' : PartialMatching m n} :
    divorceCount M₁ M₂ ≤ divorceCount M₁ M₂' ↔
      (sharedPairs M₁ M₂').card ≤ (sharedPairs M₁ M₂).card := by
  have h1 := divorceCount_add_card_sharedPairs M₁ M₂
  have h2 := divorceCount_add_card_sharedPairs M₁ M₂'
  omega

/-- Minimizing `|M₁ \ M₂|` is equivalent to minimizing `|M₂ \ M₁|` across pairs of matchings
with the same stage-1 and stage-2 cardinalities (`main.tex:242`). -/
theorem divorceCount_le_iff_rev_le {m n : ℕ} {M₁ M₂ M₁' M₂' : PartialMatching m n}
    (h1 : (matchingEdges M₁).card = (matchingEdges M₁').card)
    (h2 : (matchingEdges M₂).card = (matchingEdges M₂').card) :
    divorceCount M₁ M₂ ≤ divorceCount M₁' M₂' ↔
      divorceCount M₂ M₁ ≤ divorceCount M₂' M₁' := by
  have a1 := divorceCount_add_card_sharedPairs M₁ M₂
  have a2 := divorceCount_add_card_sharedPairs M₁' M₂'
  have b1 := divorceCount_add_card_sharedPairs M₂ M₁
  have b2 := divorceCount_add_card_sharedPairs M₂' M₁'
  have c1 : (sharedPairs M₁ M₂).card = (sharedPairs M₂ M₁).card := by
    simp [sharedPairs, Finset.inter_comm]
  have c2 : (sharedPairs M₁' M₂').card = (sharedPairs M₂' M₁').card := by
    simp [sharedPairs, Finset.inter_comm]
  omega

/-- Definition (men-dominance, `main.tex:267-269`): matching `M` men-dominates `M'` in `I` when
every man `u` weakly prefers his outcome in `M` to his outcome in `M'`. -/
@[expose] def MenDominates {m n : ℕ} (I : IncompleteInstance m n)
    (M M' : PartialMatching m n) : Prop :=
  ∀ u : Fin m, I.propRank u (M u) ≤ I.propRank u (M' u)

theorem menDominates_iff {m n : ℕ} {I : IncompleteInstance m n}
    {M M' : PartialMatching m n} :
    MenDominates I M M' ↔ ∀ u : Fin m, I.propRank u (M u) ≤ I.propRank u (M' u) :=
  Iff.rfl

theorem menDominates_refl {m n : ℕ} (I : IncompleteInstance m n) (M : PartialMatching m n) :
    MenDominates I M M :=
  fun _ => le_rfl

theorem menDominates_trans {m n : ℕ} {I : IncompleteInstance m n}
    {M₁ M₂ M₃ : PartialMatching m n}
    (h₁₂ : MenDominates I M₁ M₂) (h₂₃ : MenDominates I M₂ M₃) :
    MenDominates I M₁ M₃ :=
  fun u => (h₁₂ u).trans (h₂₃ u)

/-- Men-dominance for two stable matchings on a restricted complete-preference instance agrees
with comparing ranks in the ambient complete instance. -/
theorem menDominates_restrict_iff_toIncomplete {m n : ℕ} (I : CompleteInstance m n)
    {U : Finset (Fin m)} {W : Finset (Fin n)} {M M' : PartialMatching m n}
    (hM : (I.restrict U W).IsStable M) (hM' : (I.restrict U W).IsStable M') :
    MenDominates (I.restrict U W) M M' ↔ MenDominates I.toIncomplete M M' := by
  have hsame := (I.restrict U W).matchedProposers_eq_of_isStable hM hM'
  have hdomM := ((I.isStable_restrict_iff M).1 hM).1
  have hdomM' := ((I.isStable_restrict_iff M').1 hM').1
  constructor <;> intro h u
  · cases hMu : M u with
    | none =>
      have hM'u : M' u = none := by
        have hEq := congrArg (u ∈ ·) hsame
        rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers, hMu] at hEq
        exact Option.not_isSome_iff_eq_none.1 (by simp [← hEq])
      rw [hM'u]
    | some w =>
      cases hM'u : M' u with
      | none => exact I.toIncomplete.propRank_le_propRank_none u _
      | some w' =>
        have hu := (hdomM u w hMu).1
        have hw := (hdomM u w hMu).2
        have hw' := (hdomM' u w' hM'u).2
        have hle := h u
        rw [hMu, hM'u, I.restrict_propRank_le_iff hu hw hw'] at hle
        rw [I.toIncomplete_propRank_some, I.toIncomplete_propRank_some]
        exact hle
  · cases hMu : M u with
    | none =>
      have hM'u : M' u = none := by
        have hEq := congrArg (u ∈ ·) hsame
        rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers, hMu] at hEq
        exact Option.not_isSome_iff_eq_none.1 (by simp [← hEq])
      rw [hM'u]
    | some w =>
      cases hM'u : M' u with
      | none => exact (I.restrict U W).propRank_le_propRank_none u _
      | some w' =>
        have hu := (hdomM u w hMu).1
        have hw := (hdomM u w hMu).2
        have hw' := (hdomM' u w' hM'u).2
        have hle := h u
        rw [hMu, hM'u, I.toIncomplete_propRank_some, I.toIncomplete_propRank_some] at hle
        rw [I.restrict_propRank_le_iff hu hw hw']
        exact hle

/-- Opposing interests (`main.tex:211-213, 468`): if `M` men-dominates `M'` and `M` is
individually rational while `M'` is stable, then every woman weakly prefers `M'` to `M`. -/
theorem womenDominates_of_menDominates {m n : ℕ} {I : IncompleteInstance m n}
    {M M' : PartialMatching m n} (hM : I.IsIndividuallyRational M) (hM' : I.IsStable M')
    (hdom : MenDominates I M M') (w : Fin n) :
    I.recvRank w (M'.symm w) ≤ I.recvRank w (M.symm w) :=
  I.recvRank_le_of_propRank_le hM hM' hdom w

/-! ### Multi-stage stable matching problem instances (Section 2.2, `main.tex:230-253`) -/

/-- Definition (`2-A-SMP`, `main.tex:230-241`): 2-stage women-arrival stable matching problem
instance with men set `Fin m`, stage-2 women set `Fin n`, stage-1 women subset `W₁ ⊆ Fin n`,
and complete strict preferences `prefs`. -/
@[ext]
structure TwoStageArrivalInstance (m n : ℕ) where
  /-- Strict complete preferences between all `m` men and all `n` stage-2 women. -/
  prefs : CompleteInstance m n
  /-- Subset `W₁ ⊆ W₂` of women present at stage 1. -/
  W₁ : Finset (Fin n)

namespace TwoStageArrivalInstance

variable {m n : ℕ} (I : TwoStageArrivalInstance m n)

/-- Stage-1 sub-instance on `(U, W₁)`. -/
@[expose] def stage1 : IncompleteInstance m n :=
  I.prefs.restrict Finset.univ I.W₁

/-- Stage-2 instance on `(U, W₂)`. -/
@[expose] def stage2 : IncompleteInstance m n :=
  I.prefs.toIncomplete

/-- `M₁ ∈ Δ₁`: `M₁` is a stable matching for stage 1 `(U, W₁)`. -/
@[expose] def IsStage1Stable (M₁ : PartialMatching m n) : Prop :=
  I.stage1.IsStable M₁

/-- `M₂ ∈ Δ₂`: `M₂` is a stable matching for stage 2 `(U, W₂)`. -/
@[expose] def IsStage2Stable (M₂ : PartialMatching m n) : Prop :=
  I.prefs.IsStable M₂

/-- An instance is *regular* (`main.tex:325`) when `|W₁| ≤ |W₂| = |U|`. -/
@[expose] def IsRegular : Prop :=
  I.W₁.card ≤ n ∧ n = m

theorem isStage1Stable_iff (M₁ : PartialMatching m n) :
    I.IsStage1Stable M₁ ↔ I.stage1.IsStable M₁ :=
  Iff.rfl

theorem isStage2Stable_iff (M₂ : PartialMatching m n) :
    I.IsStage2Stable M₂ ↔ I.stage2.IsStable M₂ :=
  I.prefs.isStable_iff_toIncomplete M₂

theorem stage2_propRank_some (u : Fin m) (w : Fin n) :
    I.stage2.propRank u (some w) = (I.prefs.menRank u w).val :=
  I.prefs.toIncomplete_propRank_some u w

theorem stage2_propRank_none (u : Fin m) :
    I.stage2.propRank u none = n :=
  I.prefs.toIncomplete_propRank_none u

theorem stage2_recvRank_some (w : Fin n) (u : Fin m) :
    I.stage2.recvRank w (some u) = (I.prefs.womenRank w u).val :=
  I.prefs.toIncomplete_recvRank_some w u

theorem stage2_recvRank_none (w : Fin n) :
    I.stage2.recvRank w none = m :=
  I.prefs.toIncomplete_recvRank_none w

theorem stage1_propRank_lt_iff {u : Fin m} {w₁ w₂ : Fin n}
    (hw₁ : w₁ ∈ I.W₁) (hw₂ : w₂ ∈ I.W₁) :
    I.stage1.propRank u (some w₁) < I.stage1.propRank u (some w₂) ↔
      I.prefs.menRank u w₁ < I.prefs.menRank u w₂ :=
  I.prefs.restrict_propRank_lt_iff (Finset.mem_univ u) hw₁ hw₂

theorem stage1_recvRank_lt_iff {w : Fin n} {u₁ u₂ : Fin m} (hw : w ∈ I.W₁) :
    I.stage1.recvRank w (some u₁) < I.stage1.recvRank w (some u₂) ↔
      I.prefs.womenRank w u₁ < I.prefs.womenRank w u₂ :=
  I.prefs.restrict_recvRank_lt_iff hw (Finset.mem_univ u₁) (Finset.mem_univ u₂)

theorem stage1_recvRank_le_iff {w : Fin n} {u₁ u₂ : Fin m} (hw : w ∈ I.W₁) :
    I.stage1.recvRank w (some u₁) ≤ I.stage1.recvRank w (some u₂) ↔
      I.prefs.womenRank w u₁ ≤ I.prefs.womenRank w u₂ :=
  I.prefs.restrict_recvRank_le_iff hw (Finset.mem_univ u₁) (Finset.mem_univ u₂)

theorem stage1_menDominates_iff {M M' : PartialMatching m n}
    (hM : I.IsStage1Stable M) (hM' : I.IsStage1Stable M') :
    MenDominates I.stage1 M M' ↔ MenDominates I.stage2 M M' :=
  menDominates_restrict_iff_toIncomplete I.prefs hM hM'

theorem stage1_eq_of_order_eq {I J : TwoStageArrivalInstance m n}
    (hW : I.W₁ = J.W₁)
    (hU : ∀ u : Fin m, ∀ w₁ ∈ I.W₁, ∀ w₂ ∈ I.W₁,
      I.prefs.menRank u w₁ < I.prefs.menRank u w₂ ↔
        J.prefs.menRank u w₁ < J.prefs.menRank u w₂)
    (hWpref : ∀ w ∈ I.W₁, ∀ u₁ u₂ : Fin m,
      I.prefs.womenRank w u₁ < I.prefs.womenRank w u₂ ↔
        J.prefs.womenRank w u₁ < J.prefs.womenRank w u₂) :
    I.stage1 = J.stage1 := by
  unfold stage1
  rw [← hW]
  exact CompleteInstance.restrict_eq_of_order_eq
    (fun u _ w₁ hw₁ w₂ hw₂ => hU u w₁ hw₁ w₂ hw₂)
    (fun w hw u₁ _ u₂ _ => hWpref w hw u₁ u₂)

theorem stage2_mk (prefs : CompleteInstance m n) (W₁ : Finset (Fin n)) :
    (TwoStageArrivalInstance.mk prefs W₁).stage2 = prefs.toIncomplete := rfl

/-- The men-optimal stable matching at stage 1. -/
@[expose] def stage1MenOptimal : PartialMatching m n :=
  I.stage1.deferredAcceptance

theorem stage1MenOptimal_congr {I J : TwoStageArrivalInstance m n} (h : I.stage1 = J.stage1) :
    I.stage1MenOptimal = J.stage1MenOptimal := by
  simp [stage1MenOptimal, h]

theorem castWomen_menOptimal_restrictWomen_eq_stage1MenOptimal {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (I₂ : CompleteInstance m n₂) :
    castWomen h (I₂.restrictWomen h).menOptimal =
      (TwoStageArrivalInstance.mk I₂ (prefixWomen h)).stage1MenOptimal :=
  castWomen_menOptimal_restrictWomen I₂ h

theorem isStage1Stable_stage1MenOptimal : I.IsStage1Stable I.stage1MenOptimal :=
  I.stage1.isStable_deferredAcceptance

theorem menDominates_stage1MenOptimal {M₁ : PartialMatching m n} (hM₁ : I.IsStage1Stable M₁) :
    MenDominates I.stage1 I.stage1MenOptimal M₁ :=
  I.stage1.propRank_deferredAcceptance_le_of_isStable hM₁

end TwoStageArrivalInstance

/-- Definition (`2-L-SMP`, `main.tex:250`): 2-stage men-leaving stable matching problem instance
with stage-1 men `Fin m`, stage-2 men `U₂ ⊆ Fin m`, and fixed women `Fin n`. -/
@[ext]
structure TwoStageLeavingInstance (m n : ℕ) where
  /-- Strict complete preferences between all `m` stage-1 men and all `n` women. -/
  prefs : CompleteInstance m n
  /-- Subset `U₂ ⊆ U₁` of men remaining at stage 2. -/
  U₂ : Finset (Fin m)

namespace TwoStageLeavingInstance

variable {m n : ℕ} (I : TwoStageLeavingInstance m n)

/-- Stage-1 instance on `(U₁, W)`. -/
@[expose] def stage1 : IncompleteInstance m n :=
  I.prefs.toIncomplete

/-- Stage-2 sub-instance on `(U₂, W)`. -/
@[expose] def stage2 : IncompleteInstance m n :=
  I.prefs.restrict I.U₂ Finset.univ

/-- `M₁ ∈ Δ₁`: `M₁` is a stable matching at stage 1. -/
@[expose] def IsStage1Stable (M₁ : PartialMatching m n) : Prop :=
  I.prefs.IsStable M₁

/-- `M₂ ∈ Δ₂`: `M₂` is a stable matching at stage 2 `(U₂, W)`. -/
@[expose] def IsStage2Stable (M₂ : PartialMatching m n) : Prop :=
  I.stage2.IsStable M₂

theorem isStage1Stable_iff (M₁ : PartialMatching m n) :
    I.IsStage1Stable M₁ ↔ I.stage1.IsStable M₁ :=
  I.prefs.isStable_iff_toIncomplete M₁

theorem stage1_deferredAcceptance_eq_menOptimal :
    I.stage1.deferredAcceptance = I.prefs.menOptimal := rfl

end TwoStageLeavingInstance

/-- Definition (`2-LA-SMP`, `main.tex:251`): 2-stage men-leaving and women-arriving stable
matching problem instance with `U₂ ⊆ U₁ = Fin m` and `W₁ ⊆ W₂ = Fin n`. -/
@[ext]
structure TwoStageLAInstance (m n : ℕ) where
  /-- Strict complete preferences between all `m` stage-1 men and all `n` stage-2 women. -/
  prefs : CompleteInstance m n
  /-- Subset `U₂ ⊆ U₁` of men remaining at stage 2. -/
  U₂ : Finset (Fin m)
  /-- Subset `W₁ ⊆ W₂` of women present at stage 1. -/
  W₁ : Finset (Fin n)

namespace TwoStageLAInstance

variable {m n : ℕ} (I : TwoStageLAInstance m n)

/-- Stage-1 sub-instance on `(U₁, W₁)`. -/
@[expose] def stage1 : IncompleteInstance m n :=
  I.prefs.restrict Finset.univ I.W₁

/-- Stage-2 sub-instance on `(U₂, W₂)`. -/
@[expose] def stage2 : IncompleteInstance m n :=
  I.prefs.restrict I.U₂ Finset.univ

/-- `M₁ ∈ Δ₁`: `M₁` is a stable matching at stage 1 `(U₁, W₁)`. -/
@[expose] def IsStage1Stable (M₁ : PartialMatching m n) : Prop :=
  I.stage1.IsStable M₁

/-- `M₂ ∈ Δ₂`: `M₂` is a stable matching at stage 2 `(U₂, W₂)`. -/
@[expose] def IsStage2Stable (M₂ : PartialMatching m n) : Prop :=
  I.stage2.IsStable M₂

theorem isStage1Stable_iff (M₁ : PartialMatching m n) :
    I.IsStage1Stable M₁ ↔ I.stage1.IsStable M₁ :=
  Iff.rfl

theorem isStage2Stable_iff (M₂ : PartialMatching m n) :
    I.IsStage2Stable M₂ ↔ I.stage2.IsStable M₂ :=
  Iff.rfl

theorem stage1_mk (prefs : CompleteInstance m n) (U₂ : Finset (Fin m)) (W₁ : Finset (Fin n)) :
    (TwoStageLAInstance.mk prefs U₂ W₁).stage1 = prefs.restrict Finset.univ W₁ := rfl

theorem stage2_mk (prefs : CompleteInstance m n) (U₂ : Finset (Fin m)) (W₁ : Finset (Fin n)) :
    (TwoStageLAInstance.mk prefs U₂ W₁).stage2 = prefs.restrict U₂ Finset.univ := rfl

/-- Embed a `2-L-SMP` instance into `2-LA-SMP` with `W₁ = Finset.univ`. -/
@[expose] def ofLeaving (J : TwoStageLeavingInstance m n) : TwoStageLAInstance m n where
  prefs := J.prefs
  U₂ := J.U₂
  W₁ := Finset.univ

theorem stage1_ofLeaving (J : TwoStageLeavingInstance m n) :
    (ofLeaving J).stage1 = J.stage1 :=
  J.prefs.restrict_univ_univ

theorem stage2_ofLeaving (J : TwoStageLeavingInstance m n) :
    (ofLeaving J).stage2 = J.stage2 := rfl

theorem isStage1Stable_ofLeaving_iff (J : TwoStageLeavingInstance m n)
    (M₁ : PartialMatching m n) :
    (ofLeaving J).IsStage1Stable M₁ ↔ J.IsStage1Stable M₁ := by
  rw [IsStage1Stable, stage1_ofLeaving, ← J.isStage1Stable_iff]

end TwoStageLAInstance

/-- Definition (`T-A-SMP`, `main.tex:252`): `T`-stage women-arrival stable matching problem
instance with men `Fin m` and a monotone chain of women sets `W 0 ⊆ W 1 ⊆ ⋯ ⊆ W (T - 1)`. -/
@[ext]
structure MultiStageArrivalInstance (T m n : ℕ) where
  /-- Strict complete preferences between all `m` men and all `n` women. -/
  prefs : CompleteInstance m n
  /-- Active set of women at each stage `t : Fin T`. -/
  W : Fin T → Finset (Fin n)
  /-- Women only arrive across stages (`W t₁ ⊆ W t₂` for `t₁ ≤ t₂`). -/
  mono : Monotone W

namespace MultiStageArrivalInstance

variable {T m n : ℕ} (I : MultiStageArrivalInstance T m n)

/-- Sub-instance at stage `t : Fin T`. -/
@[expose] def stage (t : Fin T) : IncompleteInstance m n :=
  I.prefs.restrict Finset.univ (I.W t)

/-- `M ∈ Δₜ`: `M` is a stable matching at stage `t`. -/
@[expose] def IsStageStable (t : Fin T) (M : PartialMatching m n) : Prop :=
  (I.stage t).IsStable M

/-- Total number of divorces `∑_{t=0}^{T-2} |M_t \ M_{t+1}|` across a `T`-stage sequence
(`main.tex:252`). -/
@[expose] def totalDivorces (M : Fin T → PartialMatching m n) : ℕ :=
  ∑ t : Fin (T - 1),
    divorceCount (M ⟨t.val, by omega⟩) (M ⟨t.val + 1, by omega⟩)

theorem totalDivorces_le_of_step_le {M M' : Fin T → PartialMatching m n}
    (h : ∀ t : Fin (T - 1),
      divorceCount (M ⟨t.val, by omega⟩) (M ⟨t.val + 1, by omega⟩) ≤
        divorceCount (M' ⟨t.val, by omega⟩) (M' ⟨t.val + 1, by omega⟩)) :
    totalDivorces M ≤ totalDivorces M' :=
  Finset.sum_le_sum fun t _ => h t

end MultiStageArrivalInstance

end Papers.arxiv_2207_02057
