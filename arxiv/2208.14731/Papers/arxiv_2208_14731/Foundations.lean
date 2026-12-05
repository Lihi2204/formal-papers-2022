module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rauch, Markus Holzer, "On the
   Accepting State Complexity of Operations on Permutation Automata", arXiv:2208.14731,
   https://arxiv.org/abs/2208.14731, DOI: https://doi.org/10.4204/EPTCS.367.12. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2208_14731.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG

/-!
# Foundations: Minimal DFAs, Dassow's Theorem, and Cyclic Unary PFAs

Foundational theorems supporting all sections of Christian Rauch and Markus Holzer,
"On the Accepting State Complexity of Operations on Permutation Automata" (`arXiv:2208.14731`,
DOI: `10.4204/EPTCS.367.12`).

## Main results

* `isMinimalDFA_iff_surjective_injective`: a finite DFA is minimal iff all states are reachable and
  pairwise inequivalent (`main.tex:247-249`).
* `asc_eq_acceptCount_of_isMinimal`: **Theorem 1** (`main.tex:252-255`, citing Dassow 2016) —
  if `A` is a minimal DFA accepting `L`, then `asc(L) = asc(A)`.
* `isPRegular_iff_toDFA_isPermutation`: a regular language is p-regular iff its canonical minimal
  DFA `L.toDFA` is a permutation automaton.
* `isPRegular_unary_iff_exists_minimal_cyclicPFA`: every unary p-regular language is accepted by a
  minimal `cyclicPFA j hj I`.
* `cyclicPFA_accepts_eq_iUnion` and `lem_pfa_language`: **Lemma 4** (`lem:pfa-language`,
  `main.tex:349-358`) — language accepted by a cyclic unary PFA and its exact minimality criterion.
* `acceptingStateComplexity_cyclicPFA_dvd`: divisor lemma (`[HoRa21a, Lemma 4]`, cited at
  `main.tex:717-720`).
* Reusable cyclic-PFA minimality criteria (`cyclicPFA_isMinimal_of_unique_feature`,
  `cyclicPFA_isMinimal_of_block`, `cyclicPFA_isMinimal_of_shifted_block`,
  `cyclicPFA_inter_coprime_isMinimal`).
-/

public section

namespace Papers.arxiv_2208_14731

open scoped Computability

universe u v

/-! ### Reachability, Myhill–Nerode minimality, and Theorem 1 (`main.tex:245-255`) -/

private theorem nat_card_range_le {α : Type u} {β : Type v} [Finite α] (f : α → β) :
    Nat.card (Set.range f) ≤ Nat.card α := by
  have : Finite (Set.range f) := (Set.finite_range f).to_subtype
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective

private theorem bijective_of_injective_natCard_eq {α : Type u} {β : Type v}
    [Finite α] [Finite β] {f : α → β} (hinj : Function.Injective f)
    (hcard : Nat.card α = Nat.card β) : Function.Bijective f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private theorem bijective_of_surjective_natCard_eq {α : Type u} {β : Type v}
    [Finite α] [Finite β] {f : α → β} (hsurj : Function.Surjective f)
    (hcard : Nat.card α = Nat.card β) : Function.Bijective f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩

/-- For any DFA `M`, `M.acceptsFrom ∘ M.eval = M.accepts.leftQuotient`, so the range of
`M.accepts.leftQuotient` has cardinality at most `Nat.card σ`. -/
theorem card_range_leftQuotient_le {α : Type u} {σ : Type v} [Finite σ] (M : DFA α σ) :
    Nat.card (Set.range M.accepts.leftQuotient) ≤ Nat.card σ := by
  have hfin : (Set.range M.accepts.leftQuotient).Finite :=
    (Language.isRegular_iff.mpr ⟨σ, Fintype.ofFinite σ, M, rfl⟩).finite_range_leftQuotient
  have : Finite (Set.range M.accepts.leftQuotient) := hfin.to_subtype
  have hsub : Set.range M.accepts.leftQuotient ⊆ Set.range M.acceptsFrom := by
    rw [Language.leftQuotient_accepts]
    exact Set.range_comp_subset_range M.eval M.acceptsFrom
  calc
    Nat.card (Set.range M.accepts.leftQuotient)
        ≤ Nat.card (Set.range M.acceptsFrom) := by
          have : Finite (Set.range M.acceptsFrom) :=
            (Set.finite_range M.acceptsFrom).to_subtype
          exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Nat.card σ := nat_card_range_le M.acceptsFrom

/-- For any finite DFA `M` accepting `L`, the number of accepting states of `L.toDFA` is at most
`acceptCount M`. -/
theorem acceptCount_toDFA_le {α : Type u} {σ : Type v} [Finite σ] (M : DFA α σ) :
    acceptCount M.accepts.toDFA ≤ acceptCount M := by
  classical
  have hfin : (Set.range M.accepts.leftQuotient).Finite :=
    (Language.isRegular_iff.mpr ⟨σ, Fintype.ofFinite σ, M, rfl⟩).finite_range_leftQuotient
  have : Finite (Set.range M.accepts.leftQuotient) := hfin.to_subtype
  let f : M.accept → Option (M.accepts.toDFA.accept) := fun q ↦
    if h : M.acceptsFrom q.1 ∈ Set.range M.accepts.leftQuotient then
      some ⟨⟨M.acceptsFrom q.1, h⟩, by
        rw [Language.mem_accept_toDFA]
        simp [DFA.mem_acceptsFrom]⟩
    else none
  have hsurj : ∀ s : M.accepts.toDFA.accept, ∃ q : M.accept, f q = some s := by
    rintro ⟨⟨L', x, hx⟩, hs⟩
    have hxacc : M.eval x ∈ M.accept := by
      have : [] ∈ L' := hs
      rw [← hx, Language.mem_leftQuotient, List.append_nil, DFA.mem_accepts] at this
      exact this
    refine ⟨⟨M.eval x, hxacc⟩, ?_⟩
    have hmem : M.acceptsFrom (M.eval x) ∈ Set.range M.accepts.leftQuotient :=
      ⟨x, Language.leftQuotient_accepts_apply M x⟩
    dsimp only [f]
    split_ifs
    congr 1
    exact Subtype.ext (Subtype.ext ((Language.leftQuotient_accepts_apply M x).symm.trans hx))
  let g : M.accepts.toDFA.accept → M.accept := fun s ↦ (hsurj s).choose
  have hginj : Function.Injective g := by
    intro s₁ s₂ heq
    have h1 := (hsurj s₁).choose_spec
    have h2 := (hsurj s₂).choose_spec
    change f (g s₁) = some s₁ at h1
    change f (g s₂) = some s₂ at h2
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  rw [acceptCount_eq, acceptCount_eq]
  exact Nat.card_le_card_of_injective g hginj

/-- For any regular language `L`, `stateComplexity L` equals the number of left quotients of `L`.
-/
theorem stateComplexity_eq_card_toDFA {α : Type u} {L : Language α} (hL : L.IsRegular) :
    stateComplexity L = stateCount L.toDFA := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  refine le_antisymm ?_ ?_
  · simpa only [Language.accepts_toDFA] using stateComplexity_le L.toDFA
  · refine le_stateComplexity hL fun τ _ N hacc ↦ ?_
    subst hacc
    rw [stateCount_eq, stateCount_eq]
    exact card_range_leftQuotient_le N

/-- For any regular language `L`, `acceptingStateComplexity L` equals `acceptCount L.toDFA`. -/
theorem acceptingStateComplexity_eq_acceptCount_toDFA {α : Type u} {L : Language α}
    (hL : L.IsRegular) :
    acceptingStateComplexity L = acceptCount L.toDFA := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  refine le_antisymm ?_ ?_
  · simpa only [Language.accepts_toDFA] using acceptingStateComplexity_le L.toDFA
  · refine le_acceptingStateComplexity hL fun τ _ N hacc ↦ ?_
    subst hacc
    exact acceptCount_toDFA_le N

/-- A finite DFA is minimal iff all its states are reachable (`Surjective M.eval`) and pairwise
inequivalent (`Injective M.acceptsFrom`) (`main.tex:247-249`). -/
theorem isMinimalDFA_iff_surjective_injective {α : Type u} {σ : Type v} [Finite σ]
    (M : DFA α σ) :
    IsMinimalDFA M ↔ Function.Surjective M.eval ∧ Function.Injective M.acceptsFrom := by
  have hreg : M.accepts.IsRegular := Language.isRegular_iff.mpr ⟨σ, Fintype.ofFinite σ, M, rfl⟩
  have : Finite (Set.range M.accepts.leftQuotient) := hreg.finite_range_leftQuotient.to_subtype
  constructor
  · intro hmin
    have hcard : Nat.card σ = Nat.card (Set.range M.accepts.leftQuotient) := by
      have h1 := (isMinimalDFA_iff_stateCount_eq M).mp hmin
      rwa [stateComplexity_eq_card_toDFA hreg, stateCount_eq, stateCount_eq] at h1
    let φ : σ → Set.range M.acceptsFrom := fun q ↦ ⟨M.acceptsFrom q, ⟨q, rfl⟩⟩
    have hsub : Set.range M.accepts.leftQuotient ⊆ Set.range M.acceptsFrom := by
      rw [Language.leftQuotient_accepts]
      exact Set.range_comp_subset_range M.eval M.acceptsFrom
    have : Finite (Set.range M.acceptsFrom) := (Set.finite_range M.acceptsFrom).to_subtype
    have hle1 : Nat.card (Set.range M.accepts.leftQuotient) ≤ Nat.card (Set.range M.acceptsFrom) :=
      Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hle2 : Nat.card (Set.range M.acceptsFrom) ≤ Nat.card σ := nat_card_range_le M.acceptsFrom
    have hcard_eq : Nat.card (Set.range M.acceptsFrom) = Nat.card σ := by omega
    have hφ_surj : Function.Surjective φ := fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩
    have hφ_bij : Function.Bijective φ :=
      bijective_of_surjective_natCard_eq hφ_surj hcard_eq.symm
    have hinj : Function.Injective M.acceptsFrom := fun q₁ q₂ h ↦
      hφ_bij.1 (Subtype.ext h)
    have hsub_eq : Set.range M.accepts.leftQuotient = Set.range M.acceptsFrom := by
      have hinc_bij : Function.Bijective (Set.inclusion hsub) :=
        bijective_of_injective_natCard_eq (Set.inclusion_injective hsub) (by omega)
      ext L'
      constructor
      · exact fun h ↦ hsub h
      · intro h
        obtain ⟨⟨L'', hL''⟩, hEq⟩ := hinc_bij.2 ⟨L', h⟩
        have : L'' = L' := congrArg Subtype.val hEq
        rwa [← this]
    refine ⟨?_, hinj⟩
    intro q
    have hqmem : M.acceptsFrom q ∈ Set.range M.accepts.leftQuotient := by
      rw [hsub_eq]
      exact ⟨q, rfl⟩
    obtain ⟨w, hw⟩ := hqmem
    rw [Language.leftQuotient_accepts_apply] at hw
    exact ⟨w, hinj hw⟩
  · rintro ⟨hsurj, hinj⟩
    rw [isMinimalDFA_iff_stateCount_eq, stateComplexity_eq_card_toDFA hreg, stateCount_eq,
      stateCount_eq]
    have hrange : Set.range M.accepts.leftQuotient = Set.range M.acceptsFrom := by
      rw [Language.leftQuotient_accepts]
      ext L'
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨M.eval w, hw⟩
      · rintro ⟨q, hq⟩
        obtain ⟨w, rfl⟩ := hsurj q
        exact ⟨w, hq⟩
    rw [hrange]
    exact Nat.card_congr (Equiv.ofInjective M.acceptsFrom hinj)

/-- Canonical state isomorphism from any minimal DFA `M` to `M.accepts.toDFA`. -/
noncomputable def minimalDFAEquivToDFA {α : Type u} {σ : Type v} [Finite σ]
    (M : DFA α σ) (hM : IsMinimalDFA M) :
    σ ≃ Set.range M.accepts.leftQuotient := by
  have ⟨hsurj, hinj⟩ := (isMinimalDFA_iff_surjective_injective M).mp hM
  refine Equiv.ofBijective
    (fun q ↦ ⟨M.acceptsFrom q, by
      obtain ⟨w, rfl⟩ := hsurj q
      exact ⟨w, Language.leftQuotient_accepts_apply M w⟩⟩) ?_
  constructor
  · intro q₁ q₂ h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨_, w, rfl⟩
    exact ⟨M.eval w, Subtype.ext (Language.leftQuotient_accepts_apply M w).symm⟩

/-- **Theorem 1** (`main.tex:252-255`, citing Dassow 2016):
Let `L` be a language accepted by a minimal DFA `A`. Then `asc(L) = asc(A)`. -/
theorem asc_eq_acceptCount_of_isMinimal {α : Type u} {σ : Type v} [Finite σ]
    {L : Language α} {A : DFA α σ} (hmin : IsMinimalDFA A) (hacc : A.accepts = L) :
    acceptingStateComplexity L = acceptCount A := by
  subst hacc
  have hreg : A.accepts.IsRegular := Language.isRegular_iff.mpr ⟨σ, Fintype.ofFinite σ, A, rfl⟩
  rw [acceptingStateComplexity_eq_acceptCount_toDFA hreg, acceptCount_eq, acceptCount_eq]
  let e := minimalDFAEquivToDFA A hmin
  refine (Nat.card_congr ?_).symm
  refine
    { toFun := fun ⟨q, hq⟩ ↦ ⟨e q, ?_⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨e.symm s, ?_⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (e.symm_apply_apply q)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (e.apply_symm_apply s) }
  · rw [Language.mem_accept_toDFA]
    change [] ∈ A.acceptsFrom q
    simpa [DFA.mem_acceptsFrom] using hq
  · have hmem : [] ∈ (e (e.symm s)).1 := by simpa [Language.mem_accept_toDFA] using hs
    change [] ∈ A.acceptsFrom (e.symm s) at hmem
    simpa [DFA.mem_acceptsFrom] using hmem

/-- Every minimal DFA is a-minimal (`main.tex:250-255`). -/
theorem IsMinimalDFA.isAMinimalDFA {α : Type u} {σ : Type v} [Finite σ]
    {A : DFA α σ} (hmin : IsMinimalDFA A) : IsAMinimalDFA A :=
  (isAMinimalDFA_iff_acceptCount_eq A).mpr (asc_eq_acceptCount_of_isMinimal hmin rfl).symm

/-- Lower bound on `acceptingStateComplexity` from a finite set of pairwise Nerode-inequivalent
words belonging to `L`. -/
theorem card_le_acceptingStateComplexity_of_distinguishable {α : Type u} {L : Language α}
    (hL : L.IsRegular) (S : Finset (List α)) (hmem : ∀ w ∈ S, w ∈ L)
    (hdist : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → L.leftQuotient w₁ ≠ L.leftQuotient w₂) :
    S.card ≤ acceptingStateComplexity L := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  rw [acceptingStateComplexity_eq_acceptCount_toDFA hL, acceptCount_eq]
  let f : S → L.toDFA.accept := fun ⟨w, hw⟩ ↦
    ⟨⟨L.leftQuotient w, ⟨w, rfl⟩⟩, by
      rw [Language.mem_accept_toDFA, Language.mem_leftQuotient, List.append_nil]
      exact hmem w hw⟩
  have hfinj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    by_contra hne
    have hval : L.leftQuotient w₁ = L.leftQuotient w₂ :=
      congrArg (fun x ↦ x.1.1) h
    exact hdist w₁ hw₁ w₂ hw₂ (fun heq ↦ hne (Subtype.ext heq)) hval
  have hcard : Nat.card S ≤ Nat.card L.toDFA.accept := Nat.card_le_card_of_injective f hfinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard

/-! ### Basic complexity properties: zero, top, one, and complement -/

/-- The empty language is p-regular (accepted by the 1-state PFA with no accepting states). -/
theorem isPRegular_zero {α : Type u} : IsPRegular (0 : Language α) := by
  refine isPRegular_iff.mpr
    ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), ∅⟩,
      isPermutationDFA_iff.mpr (fun _ ↦ Function.bijective_id), ?_⟩
  ext w
  simp [DFA.mem_accepts]

/-- The universal language `⊤` is p-regular (accepted by the 1-state PFA with all states
accepting). -/
theorem isPRegular_top {α : Type u} : IsPRegular (⊤ : Language α) := by
  refine isPRegular_iff.mpr
    ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩,
      isPermutationDFA_iff.mpr (fun _ ↦ Function.bijective_id), ?_⟩
  ext w
  simp only [DFA.mem_accepts, Set.mem_univ, true_iff]
  trivial

/-- `L.toDFA` is always minimal when `L` is regular. -/
theorem isMinimalDFA_toDFA {α : Type u} {L : Language α} (hL : L.IsRegular) :
    IsMinimalDFA L.toDFA := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  rw [isMinimalDFA_iff_stateCount_eq, Language.accepts_toDFA, stateComplexity_eq_card_toDFA hL]

/-- `stateComplexity L ≥ 1` for every regular language `L`. -/
theorem one_le_stateComplexity {α : Type u} {L : Language α} (hL : L.IsRegular) :
    1 ≤ stateComplexity L := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  rw [stateComplexity_eq_card_toDFA hL, stateCount_eq]
  have : Nonempty (Set.range L.leftQuotient) := ⟨⟨L, [], rfl⟩⟩
  exact Nat.card_pos

/-- For a regular language `L`, `asc(L) = 0 ↔ L = 0`. -/
theorem acceptingStateComplexity_eq_zero_iff {α : Type u} {L : Language α} (hL : L.IsRegular) :
    acceptingStateComplexity L = 0 ↔ L = 0 := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  rw [acceptingStateComplexity_eq_acceptCount_toDFA hL, acceptCount_eq]
  constructor
  · intro h0
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    have : Nonempty L.toDFA.accept :=
      ⟨⟨⟨L.leftQuotient w, ⟨w, rfl⟩⟩, by
        rw [Language.mem_accept_toDFA, Language.mem_leftQuotient, List.append_nil]
        exact hw⟩⟩
    exact Nat.pos_iff_ne_zero.mp Nat.card_pos h0
  · rintro rfl
    have : IsEmpty (0 : Language α).toDFA.accept := by
      refine ⟨fun ⟨⟨L', w, hw⟩, hmem⟩ ↦ ?_⟩
      have h1 : [] ∈ L' := hmem
      have h2 : [] ∈ (0 : Language α).leftQuotient w := by rwa [hw]
      rw [Language.mem_leftQuotient] at h2
      exact h2
    exact Nat.card_of_isEmpty

/-- `asc(0) = 0`. -/
@[simp]
theorem acceptingStateComplexity_zero {α : Type u} :
    acceptingStateComplexity (0 : Language α) = 0 :=
  (acceptingStateComplexity_eq_zero_iff isPRegular_zero.isRegular).mpr rfl

/-- `asc(⊤) = 1`. -/
@[simp]
theorem acceptingStateComplexity_top {α : Type u} :
    acceptingStateComplexity (⊤ : Language α) = 1 := by
  let M : DFA α Unit := ⟨fun _ _ ↦ (), (), Set.univ⟩
  have hacc : M.accepts = ⊤ := by
    ext w
    simp only [M, DFA.mem_accepts, Set.mem_univ, true_iff]
    trivial
  have hmin : IsMinimalDFA M := by
    refine (isMinimalDFA_iff_surjective_injective M).mpr ⟨fun () ↦ ⟨[], rfl⟩, fun () () _ ↦ rfl⟩
  rw [asc_eq_acceptCount_of_isMinimal hmin hacc, acceptCount_eq]
  change Nat.card (Set.univ : Set Unit) = 1
  simp

/-- If `L` is regular and nonempty, then `1 ≤ asc(L)`. -/
theorem one_le_acceptingStateComplexity {α : Type u} {L : Language α}
    (hL : L.IsRegular) (hne : ∃ w, w ∈ L) : 1 ≤ acceptingStateComplexity L := by
  by_contra h
  have h0 : acceptingStateComplexity L = 0 := by omega
  have hL0 := (acceptingStateComplexity_eq_zero_iff hL).mp h0
  obtain ⟨w, hw⟩ := hne
  rw [hL0] at hw
  exact hw

/-- `asc({[]}) = 1` over any alphabet `α`. -/
@[simp]
theorem acceptingStateComplexity_one {α : Type u} :
    acceptingStateComplexity (1 : Language α) = 1 := by
  let M : DFA α Bool := ⟨fun _ _ ↦ false, true, {true}⟩
  have hacc : M.accepts = 1 := by
    ext w
    cases w with
    | nil => simp [M, DFA.mem_accepts]
    | cons a t =>
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, Language.mem_one,
        List.cons_ne_nil, iff_false]
      have hfalse : ∀ u : List α, M.evalFrom false u = false := by
        intro u
        induction u with
        | nil => rfl
        | cons _ _ ih => exact ih
      simp [M, hfalse]
  have hreg : (1 : Language α).IsRegular :=
    Language.isRegular_iff.mpr ⟨Bool, inferInstance, M, hacc⟩
  refine le_antisymm ?_ (one_le_acceptingStateComplexity hreg ⟨[], Language.nil_mem_one⟩)
  calc
    acceptingStateComplexity (1 : Language α) ≤ acceptCount M := by
      rw [← hacc]
      exact acceptingStateComplexity_le M
    _ = 1 := by simp [M, acceptCount_eq]

/-- Complementing a permutation DFA preserves `IsPermutationDFA`. -/
theorem IsPermutationDFA.compl {α : Type u} {σ : Type v} {M : DFA α σ}
    (hM : IsPermutationDFA M) : IsPermutationDFA Mᶜ :=
  isPermutationDFA_iff.mpr fun a ↦ isPermutationDFA_iff.mp hM a

/-- Complementing a p-regular language preserves `IsPRegular`. -/
theorem IsPRegular.compl {α : Type u} {L : Language α} (hL : IsPRegular L) : IsPRegular Lᶜ := by
  obtain ⟨σ, hfin, M, hperm, rfl⟩ := isPRegular_iff.mp hL
  exact isPRegular_iff.mpr ⟨σ, hfin, Mᶜ, hperm.compl, DFA.accepts_compl M⟩

/-- Complementing a minimal DFA preserves `IsMinimalDFA`. -/
theorem IsMinimalDFA.compl {α : Type u} {σ : Type v} [Finite σ] {M : DFA α σ}
    (hmin : IsMinimalDFA M) : IsMinimalDFA Mᶜ := by
  rw [isMinimalDFA_iff_surjective_injective] at hmin ⊢
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨w, hw⟩ := hmin.1 q
    exact ⟨w, hw⟩
  · intro q₁ q₂ h
    rw [DFA.acceptsFrom_compl, DFA.acceptsFrom_compl] at h
    exact hmin.2 (compl_inj_iff.mp h)

/-- Complementation preserves `stateComplexity`. -/
theorem stateComplexity_compl {α : Type u} {L : Language α} (hL : L.IsRegular) :
    stateComplexity Lᶜ = stateComplexity L := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  have hmin : IsMinimalDFA L.toDFAᶜ := (isMinimalDFA_toDFA hL).compl
  have h1 := (isMinimalDFA_iff_stateCount_eq L.toDFAᶜ).mp hmin
  rw [DFA.accepts_compl, Language.accepts_toDFA] at h1
  rw [← h1, stateComplexity_eq_card_toDFA hL, stateCount_eq, stateCount_eq]

/-- For a regular language `L`, `asc(Lᶜ) = 0 ↔ L = ⊤`. -/
theorem acceptingStateComplexity_compl_eq_zero_iff {α : Type u} {L : Language α}
    (hL : L.IsRegular) : acceptingStateComplexity Lᶜ = 0 ↔ L = ⊤ := by
  rw [acceptingStateComplexity_eq_zero_iff hL.compl]
  constructor
  · intro h
    have : (Lᶜ)ᶜ = (0 : Language α)ᶜ := congrArg Compl.compl h
    rw [Language.compl_compl] at this
    ext w
    rw [this]
    change w ∉ (0 : Language α) ↔ True
    simp [Language.notMem_zero]
  · intro h
    rw [h]
    ext w
    change ¬ (w ∈ (⊤ : Language α)) ↔ w ∈ (0 : Language α)
    simp only [Language.notMem_zero, iff_false, not_not]
    trivial

/-! ### Structure of minimal permutation automata -/

/-- On a finite permutation DFA, every input symbol has a positive period `d ≥ 1` whose
repetition acts as the identity on all states. -/
theorem IsPermutationDFA.exists_pow_eq_id {α : Type u} {σ : Type v} [Finite σ]
    {M : DFA α σ} (hM : IsPermutationDFA M) (a : α) :
    ∃ d : ℕ, 0 < d ∧ ∀ q : σ, M.evalFrom q (List.replicate d a) = q := by
  classical
  have := Fintype.ofFinite σ
  let π : Equiv.Perm σ := Equiv.ofBijective (fun q ↦ M.step q a) (isPermutationDFA_iff.mp hM a)
  have hpow : ∀ (k : ℕ) (q : σ), M.evalFrom q (List.replicate k a) = (π ^ k) q := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [List.replicate_succ, DFA.evalFrom_cons, ih, pow_succ, Equiv.Perm.mul_apply]
      rfl
  refine ⟨orderOf π, orderOf_pos π, fun q ↦ ?_⟩
  rw [hpow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- For every word `w` in a finite permutation DFA, there is a word `w'` acting as its inverse on
all states. -/
theorem IsPermutationDFA.exists_right_inverse_word {α : Type u} {σ : Type v} [Finite σ]
    {M : DFA α σ} (hM : IsPermutationDFA M) (w : List α) :
    ∃ w' : List α, ∀ q : σ, M.evalFrom (M.evalFrom q w) w' = q := by
  induction w with
  | nil => exact ⟨[], fun _ ↦ rfl⟩
  | cons a t ih =>
    obtain ⟨w₁, hw₁⟩ := ih
    obtain ⟨d, hd, hda⟩ := hM.exists_pow_eq_id a
    refine ⟨w₁ ++ List.replicate (d - 1) a, fun q ↦ ?_⟩
    rw [DFA.evalFrom_cons, DFA.evalFrom_of_append, hw₁]
    have hstep : M.evalFrom (M.step q a) (List.replicate (d - 1) a) =
        M.evalFrom q (List.replicate d a) := by
      have : List.replicate d a = a :: List.replicate (d - 1) a := by
        cases d with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [this, DFA.evalFrom_cons]
    rw [hstep, hda]

/-- Every minimal permutation DFA is strongly connected. -/
theorem IsMinimalDFA.strongly_connected {α : Type u} {σ : Type v} [Finite σ]
    {M : DFA α σ} (hmin : IsMinimalDFA M) (hperm : IsPermutationDFA M) (q₁ q₂ : σ) :
    ∃ w : List α, M.evalFrom q₁ w = q₂ := by
  have hsurj := ((isMinimalDFA_iff_surjective_injective M).mp hmin).1
  obtain ⟨u₁, hu₁⟩ := hsurj q₁
  obtain ⟨u₂, hu₂⟩ := hsurj q₂
  obtain ⟨u₁', hu₁'⟩ := hperm.exists_right_inverse_word u₁
  refine ⟨u₁' ++ u₂, ?_⟩
  rw [DFA.evalFrom_of_append, ← hu₁, DFA.eval, hu₁', ← DFA.eval, hu₂]

/-- A regular language is p-regular iff its canonical minimal DFA `L.toDFA` is a permutation
automaton. -/
theorem isPRegular_iff_toDFA_isPermutation {α : Type u} {L : Language α} (hL : L.IsRegular) :
    IsPRegular L ↔ IsPermutationDFA L.toDFA := by
  have : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  constructor
  · intro hp
    obtain ⟨σ, hfin, M, hperm, rfl⟩ := isPRegular_iff.mp hp
    rw [isPermutationDFA_iff]
    intro a
    refine (Finite.injective_iff_bijective).mp ?_
    rintro ⟨L₁, x₁, hx₁⟩ ⟨L₂, x₂, hx₂⟩ hstep
    obtain ⟨d, hd, hda⟩ := hperm.exists_pow_eq_id a
    have hstep' : L₁.leftQuotient [a] = L₂.leftQuotient [a] := congrArg Subtype.val hstep
    apply Subtype.ext
    ext u
    have hrep : ∀ (x : List α),
        M.eval (x ++ a :: List.replicate (d - 1) a) = M.eval x := by
      intro x
      have hd' : a :: List.replicate (d - 1) a = List.replicate d a := by
        cases d with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [hd', DFA.eval, DFA.evalFrom_of_append, hda]
    have hmem : ∀ (L' : Language α) (x : List α), M.accepts.leftQuotient x = L' →
        (u ∈ L' ↔ (List.replicate (d - 1) a ++ u) ∈ L'.leftQuotient [a]) := by
      intro L' x hx
      rw [← hx, Language.mem_leftQuotient, Language.mem_leftQuotient,
        Language.mem_leftQuotient, DFA.mem_accepts, DFA.mem_accepts,
        ← List.append_assoc, ← List.append_assoc]
      have : x ++ [a] ++ List.replicate (d - 1) a = x ++ (a :: List.replicate (d - 1) a) := by
        simp
      rw [this]
      have heval_eq : M.eval (x ++ a :: List.replicate (d - 1) a ++ u) = M.eval (x ++ u) := by
        rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, hrep x, DFA.eval,
          ← DFA.evalFrom_of_append]
      rw [heval_eq]
    rw [hmem L₁ x₁ hx₁, hmem L₂ x₂ hx₂, hstep']
  · intro hperm
    exact isPRegular_iff_exists.mpr ⟨Set.range L.leftQuotient, inferInstance, L.toDFA, hperm,
      Language.accepts_toDFA L⟩

/-- Every p-regular language is accepted by a minimal permutation DFA. -/
theorem IsPRegular.exists_minimal_pfa {α : Type u} {L : Language α} (hL : IsPRegular L) :
    ∃ (σ : Type) (_ : Finite σ) (M : DFA α σ),
      IsMinimalDFA M ∧ IsPermutationDFA M ∧ M.accepts = L := by
  have hreg := hL.isRegular
  have : Finite (Set.range L.leftQuotient) := hreg.finite_range_leftQuotient.to_subtype
  have := Fintype.ofFinite (Set.range L.leftQuotient)
  let e : Set.range L.leftQuotient ≃ Fin (Fintype.card (Set.range L.leftQuotient)) :=
    Fintype.equivFin _
  have hperm : IsPermutationDFA L.toDFA := (isPRegular_iff_toDFA_isPermutation hreg).mp hL
  refine ⟨Fin (Fintype.card (Set.range L.leftQuotient)), inferInstance, DFA.reindex e L.toDFA,
    ?_, hperm.reindex e, by simp⟩
  rw [isMinimalDFA_iff_stateCount_eq, DFA.accepts_reindex, Language.accepts_toDFA,
    stateCount_reindex, stateComplexity_eq_card_toDFA hreg]

/-- Every minimal DFA of a p-regular language is a permutation automaton. -/
theorem IsMinimalDFA.isPermutation_of_isPRegular {α : Type u} {σ : Type v} [Finite σ]
    {M : DFA α σ} (hmin : IsMinimalDFA M) (hp : IsPRegular M.accepts) :
    IsPermutationDFA M := by
  have hreg := hp.isRegular
  have : Finite (Set.range M.accepts.leftQuotient) := hreg.finite_range_leftQuotient.to_subtype
  have hperm := isPermutationDFA_iff.mp ((isPRegular_iff_toDFA_isPermutation hreg).mp hp)
  let e := minimalDFAEquivToDFA M hmin
  rw [isPermutationDFA_iff]
  intro a
  have hcomm : ∀ q : σ, e (M.step q a) = M.accepts.toDFA.step (e q) a := by
    intro q
    apply Subtype.ext
    ext u
    change u ∈ M.acceptsFrom (M.step q a) ↔ u ∈ (M.acceptsFrom q).leftQuotient [a]
    simp [DFA.mem_acceptsFrom, Language.mem_leftQuotient, DFA.evalFrom_cons]
  have hfun : (fun q ↦ M.step q a) = e.symm ∘ (fun s ↦ M.accepts.toDFA.step s a) ∘ e := by
    funext q
    simp [← hcomm q]
  rw [hfun]
  exact e.symm.bijective.comp ((hperm a).comp e.bijective)

/-! ### Unary minimal PFAs are `cyclicPFA`s, and Lemma 4 (`main.tex:349-374`) -/

/-- Every minimal unary PFA is isomorphic to a `cyclicPFA j hj I` with `j = stateCount M` and
`I.card = acceptCount M`. -/
theorem exists_cyclicPFA_of_minimal_unary_pfa {σ : Type v} [Finite σ]
    (M : DFA Unit σ) (hmin : IsMinimalDFA M) (hperm : IsPermutationDFA M) :
    ∃ (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)),
      IsMinimalDFA (cyclicPFA j hj I) ∧
      (cyclicPFA j hj I).accepts = M.accepts ∧
      j = stateCount M ∧ I.card = acceptCount M := by
  classical
  have := Fintype.ofFinite σ
  let j := Fintype.card σ
  have hj : 0 < j := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hsurj : Function.Surjective M.eval := ((isMinimalDFA_iff_surjective_injective M).mp hmin).1
  let f : ℕ → σ := fun k ↦ M.eval (List.replicate k ())
  have hf_succ : ∀ k, f (k + 1) = M.step (f k) () := by
    intro k
    simp only [f, List.replicate_succ', DFA.eval_append_singleton]
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨w, rfl⟩ := hsurj q
    refine ⟨w.length, ?_⟩
    dsimp [f]
    rw [← list_unit_eq_replicate w]
  have hperiod_exists : ∃ p : ℕ, 0 < p ∧ f p = M.start := by
    obtain ⟨d, hd, hda⟩ := hperm.exists_pow_eq_id ()
    exact ⟨d, hd, hda M.start⟩
  let p := Nat.find hperiod_exists
  have hp_spec : 0 < p ∧ f p = M.start := Nat.find_spec hperiod_exists
  have hp_pos : 0 < p := hp_spec.1
  have hf_add : ∀ a b : ℕ, f (a + b) = M.evalFrom (f a) (List.replicate b ()) := by
    intro a b
    simp only [f, List.replicate_add, DFA.eval, DFA.evalFrom_of_append]
  have hf_mod : ∀ n : ℕ, f n = f (n % p) := by
    intro n
    have hmul : ∀ c : ℕ, f (c * p) = M.start := by
      intro c
      induction c with
      | zero => simp [f]
      | succ c ih =>
        rw [Nat.succ_mul, hf_add, ih]
        exact hp_spec.2
    conv_lhs => rw [← Nat.div_add_mod n p, Nat.mul_comm, hf_add, hmul (n / p)]
    rfl
  have hf_inj_p : Function.Injective (fun i : Fin p ↦ f i.val) := by
    intro i₁ i₂ heq
    wlog hle : i₁.val ≤ i₂.val generalizing i₁ i₂
    · exact (this heq.symm (by omega)).symm
    by_contra hne
    have hstep_inj : Function.Injective (fun q ↦ M.step q ()) :=
      (isPermutationDFA_iff.mp hperm ()).1
    have hcancel : ∀ k a b, f (k + a) = f (k + b) → f a = f b := by
      intro k
      induction k with
      | zero => intro a b h; simpa using h
      | succ k ih =>
        intro a b h
        apply ih
        rw [Nat.succ_add, Nat.succ_add, hf_succ, hf_succ] at h
        exact hstep_inj h
    have hdiff : f (i₂.val - i₁.val) = M.start := by
      apply hcancel i₁.val (i₂.val - i₁.val) 0
      rw [Nat.add_sub_of_le hle, Nat.add_zero]
      exact heq.symm
    have hltp : i₂.val - i₁.val < p := by omega
    have hpos : 0 < i₂.val - i₁.val := by
      have : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
      omega
    exact Nat.find_min hperiod_exists hltp ⟨hpos, hdiff⟩
  have hf_surj_p : Function.Surjective (fun i : Fin p ↦ f i.val) := by
    intro q
    obtain ⟨n, rfl⟩ := hf_surj q
    exact ⟨⟨n % p, Nat.mod_lt _ hp_pos⟩, (hf_mod n).symm⟩
  let e : Fin p ≃ σ := Equiv.ofBijective (fun i : Fin p ↦ f i.val) ⟨hf_inj_p, hf_surj_p⟩
  have hp_eq_j : p = j := by
    simpa [j] using Fintype.card_congr e
  let e' : Fin j ≃ σ := (finCongr hp_eq_j.symm).trans e
  let I : Finset (Fin j) := Finset.univ.filter (fun i : Fin j ↦ e' i ∈ M.accept)
  have he'_eval : ∀ k : ℕ, e' ⟨k % j, Nat.mod_lt _ hj⟩ = f k := by
    intro k
    change f ((k % j)) = f k
    rw [← hp_eq_j, ← hf_mod k]
  have hacc : (cyclicPFA j hj I).accepts = M.accepts := by
    ext w
    rw [mem_cyclicPFA_accepts, DFA.mem_accepts]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, he'_eval, f]
    rw [← list_unit_eq_replicate w]
  have hcard_I : I.card = acceptCount M := by
    rw [acceptCount_eq, Nat.card_eq_fintype_card]
    have hbij : I.card = (M.accept.toFinset).card := by
      refine Finset.card_bij (fun i _ ↦ e' i) ?_ ?_ ?_
      · intro i hi
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Set.mem_toFinset.mpr hi
      · intro i₁ _ i₂ _ h
        exact e'.injective h
      · intro q hq
        refine ⟨e'.symm q, ?_, e'.apply_symm_apply q⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, e'.apply_symm_apply]
        exact Set.mem_toFinset.mp hq
    rw [hbij, Set.toFinset_card]
  refine ⟨j, hj, I, ?_, hacc, ?_, hcard_I⟩
  · rw [isMinimalDFA_iff_stateCount_eq, hacc, ← (isMinimalDFA_iff_stateCount_eq M).mp hmin,
      stateCount_eq, stateCount_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · simp [j, stateCount_eq, Nat.card_eq_fintype_card]

/-- Characterization of unary p-regular languages via minimal `cyclicPFA`s. -/
theorem isPRegular_unary_iff_exists_minimal_cyclicPFA (L : Language Unit) :
    IsPRegular L ↔
      ∃ (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)),
        IsMinimalDFA (cyclicPFA j hj I) ∧ (cyclicPFA j hj I).accepts = L := by
  constructor
  · intro hL
    obtain ⟨σ, hfin, M, hmin, hperm, rfl⟩ := hL.exists_minimal_pfa
    obtain ⟨j, hj, I, hminC, haccC, _, _⟩ := exists_cyclicPFA_of_minimal_unary_pfa M hmin hperm
    exact ⟨j, hj, I, hminC, haccC⟩
  · rintro ⟨j, hj, I, _, rfl⟩
    exact cyclicPFA_accepts_isPRegular j hj I

/-- **Lemma 4, Part 1** (`lem:pfa-language`, `main.tex:349-355`):
The cyclic PFA `cyclicPFA j hj I` accepts the language `⋃_{i ∈ I} a^i (a^j)∗`. -/
theorem cyclicPFA_accepts_eq_iUnion (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    (cyclicPFA j hj I).accepts =
      ⨆ i ∈ I, ({List.replicate i.val ()} : Language Unit) *
        ({List.replicate j ()} : Language Unit)∗ := by
  ext w
  rw [mem_cyclicPFA_accepts, Language.mem_iSup]
  constructor
  · intro hmem
    refine ⟨⟨w.length % j, Nat.mod_lt _ hj⟩, ?_⟩
    rw [Language.mem_iSup]
    refine ⟨hmem, Language.mem_mul.mpr ?_⟩
    refine ⟨List.replicate (w.length % j) (), Set.mem_singleton _,
      List.replicate ((w.length / j) * j) (), ?_, ?_⟩
    · refine Language.mem_kstar.mpr ⟨List.replicate (w.length / j) (List.replicate j ()), ?_, ?_⟩
      · simp [List.flatten_replicate_replicate]
      · intro y hy
        exact Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hy)
    · rw [← List.replicate_add, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod,
        ← list_unit_eq_replicate w]
  · rintro ⟨i, hi⟩
    rw [Language.mem_iSup] at hi
    obtain ⟨hiI, hw⟩ := hi
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    have hu' : u = List.replicate i.val () := Set.mem_singleton_iff.mp hu
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hv
    have hlen_S : S.flatten.length = S.length * j := by
      clear hv hw
      induction S with
      | nil => simp
      | cons y rest ih =>
        have hy : y = List.replicate j () := Set.mem_singleton_iff.mp (hS y (by simp))
        rw [List.flatten_cons, List.length_append, hy, List.length_replicate,
          ih (fun z hz ↦ hS z (by simp [hz])), List.length_cons, Nat.succ_mul, Nat.add_comm]
    have hmod : (u ++ S.flatten).length % j = i.val := by
      rw [List.length_append, hu', List.length_replicate, hlen_S, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(u ++ S.flatten).length % j, Nat.mod_lt _ hj⟩ : Fin j) = i := Fin.ext hmod
    rwa [hfin]

/-- Helper: cyclic shift by `d` on `Fin j`. -/
public def cyclicShift {j : ℕ} (hj : 0 < j) (d : ℕ) (q : Fin j) : Fin j :=
  ⟨(q.val + d) % j, Nat.mod_lt _ hj⟩

/-- Value of `cyclicShift`. -/
@[simp]
theorem cyclicShift_val {j : ℕ} (hj : 0 < j) (d : ℕ) (q : Fin j) :
    (cyclicShift hj d q).val = (q.val + d) % j := by
  rfl

/-- Composition of `cyclicShift`s adds shifts. -/
@[simp]
theorem cyclicShift_add {j : ℕ} (hj : 0 < j) (d₁ d₂ : ℕ) (q : Fin j) :
    cyclicShift hj d₂ (cyclicShift hj d₁ q) = cyclicShift hj (d₁ + d₂) q := by
  ext
  simp [Nat.add_assoc]

/-- `cyclicShift hj d` is bijective on `Fin j`. -/
theorem cyclicShift_bijective {j : ℕ} (hj : 0 < j) (d : ℕ) :
    Function.Bijective (cyclicShift hj d) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  have hmod : (x.val + d) % j = (y.val + d) % j := congrArg Fin.val hxy
  have hback : ((x.val + d) + (j - d % j)) % j = ((y.val + d) + (j - d % j)) % j := by
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
  have h1 : ∀ z : Fin j, ((z.val + d) + (j - d % j)) % j = z.val := by
    intro z
    have hlt : d % j < j := Nat.mod_lt d hj
    have hd : d = d / j * j + d % j := by rw [Nat.mul_comm]; exact (Nat.div_add_mod d j).symm
    have hstep : z.val + d + (j - d % j) = z.val + (d / j + 1) * j := by
      have : (d / j + 1) * j = d / j * j + j := by rw [Nat.add_mul, one_mul]
      omega
    rw [hstep, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]
  rw [h1 x, h1 y] at hback
  exact Fin.ext hback

/-- Shift-invariance of a finite subset `I ⊆ Fin j` is equivalent to one-sided inclusion
`∀ q ∈ I, shift q ∈ I`. -/
theorem cyclicShift_mem_iff_of_subset {j : ℕ} (hj : 0 < j) (I : Finset (Fin j)) (d : ℕ)
    (h : ∀ q ∈ I, cyclicShift hj d q ∈ I) :
    ∀ q : Fin j, q ∈ I ↔ cyclicShift hj d q ∈ I := by
  have himg : I.image (cyclicShift hj d) ⊆ I := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact h q hq
  have hcard : (I.image (cyclicShift hj d)).card = I.card :=
    Finset.card_image_of_injective I (cyclicShift_bijective hj d).1
  have heq : I.image (cyclicShift hj d) = I :=
    Finset.eq_of_subset_of_card_le himg (le_of_eq hcard.symm)
  intro q
  constructor
  · exact h q
  · intro hshift
    rw [← heq] at hshift
    obtain ⟨q', hq', hq'eq⟩ := Finset.mem_image.mp hshift
    have : q' = q := (cyclicShift_bijective hj d).1 hq'eq
    rwa [← this]

/-- Exact shift characterization of `IsMinimalDFA (cyclicPFA j hj I)`. -/
theorem cyclicPFA_isMinimal_iff_no_shift (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    IsMinimalDFA (cyclicPFA j hj I) ↔
      ∀ d : ℕ, 0 < d → d < j → ¬ (∀ q : Fin j, q ∈ I ↔ cyclicShift hj d q ∈ I) := by
  rw [isMinimalDFA_iff_surjective_injective]
  have hsurj : Function.Surjective (cyclicPFA j hj I).eval := by
    intro q
    refine ⟨List.replicate q.val (), ?_⟩
    rw [cyclicPFA_eval]
    ext
    simp [Nat.mod_eq_of_lt q.isLt]
  rw [and_iff_right hsurj]
  constructor
  · intro hinj d hd hlt hinv
    have heq : (cyclicPFA j hj I).acceptsFrom ⟨0, hj⟩ =
        (cyclicPFA j hj I).acceptsFrom ⟨d, hlt⟩ := by
      ext w
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, cyclicPFA_evalFrom, cyclicPFA_evalFrom,
        mem_cyclicPFA_accept, mem_cyclicPFA_accept]
      have h1 : (⟨(0 + w.length) % j, Nat.mod_lt _ hj⟩ : Fin j) =
          ⟨w.length % j, Nat.mod_lt _ hj⟩ := by ext; simp
      have h2 : (⟨(d + w.length) % j, Nat.mod_lt _ hj⟩ : Fin j) =
          cyclicShift hj d ⟨w.length % j, Nat.mod_lt _ hj⟩ := by
        ext
        simp [Nat.add_comm]
      rw [h1, h2]
      exact hinv ⟨w.length % j, Nat.mod_lt _ hj⟩
    have hzero : (⟨0, hj⟩ : Fin j) = ⟨d, hlt⟩ := hinj heq
    have : 0 = d := congrArg Fin.val hzero
    omega
  · intro hno q₁ q₂ hacc
    by_contra hne
    wlog hlt : q₁.val < q₂.val generalizing q₁ q₂
    · have hlt2 : q₂.val < q₁.val := by
        have : q₁.val ≠ q₂.val := fun h ↦ hne (Fin.ext h)
        omega
      exact this hacc.symm (Ne.symm hne) hlt2
    let d := q₂.val - q₁.val
    have hd0 : 0 < d := by omega
    have hdj : d < j := by omega
    apply hno d hd0 hdj
    intro q
    let k := (q.val + j - q₁.val) % j
    have hmem : List.replicate k () ∈ (cyclicPFA j hj I).acceptsFrom q₁ ↔
        List.replicate k () ∈ (cyclicPFA j hj I).acceptsFrom q₂ := by
      rw [hacc]
    rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, cyclicPFA_evalFrom, cyclicPFA_evalFrom,
      mem_cyclicPFA_accept, mem_cyclicPFA_accept, List.length_replicate] at hmem
    have hq1 : (⟨(q₁.val + k) % j, Nat.mod_lt _ hj⟩ : Fin j) = q := by
      ext
      dsimp [k]
      rw [Nat.add_mod_mod]
      have : q₁.val + (q.val + j - q₁.val) = q.val + 1 * j := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    have hq2 : (⟨(q₂.val + k) % j, Nat.mod_lt _ hj⟩ : Fin j) = cyclicShift hj d q := by
      ext
      dsimp [k, d]
      rw [Nat.add_mod_mod, cyclicShift_val]
      have : q₂.val + (q.val + j - q₁.val) = (q.val + (q₂.val - q₁.val)) + 1 * j := by omega
      rw [this, Nat.add_mul_mod_self_right]
    rwa [hq1, hq2] at hmem

/-- **Lemma 4, Part 2** (`lem:pfa-language`, `main.tex:355-374`):
`cyclicPFA j hj I` is minimal iff there is no proper positive divisor `t` of `j` (`0 < t < j`)
such that `∀ i ∈ I, (i + t) mod j ∈ I`. -/
theorem lem_pfa_language (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    IsMinimalDFA (cyclicPFA j hj I) ↔
      ¬ ∃ t : ℕ, 0 < t ∧ t < j ∧ t ∣ j ∧ ∀ i ∈ I, cyclicShift hj t i ∈ I := by
  rw [cyclicPFA_isMinimal_iff_no_shift]
  constructor
  · rintro hno ⟨t, ht0, htj, _, hinv⟩
    exact hno t ht0 htj (cyclicShift_mem_iff_of_subset hj I t hinv)
  · intro hno d hd0 hdj hinv
    let t := Nat.gcd d j
    have ht0 : 0 < t := Nat.gcd_pos_of_pos_left j hd0
    have htdvd : t ∣ j := Nat.gcd_dvd_right d j
    have htj : t < j := lt_of_le_of_lt (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d j)) hdj
    have hiter : ∀ k : ℕ, ∀ q : Fin j, q ∈ I ↔ cyclicShift hj (k * d) q ∈ I := by
      intro k
      induction k with
      | zero =>
        intro q
        have : cyclicShift hj 0 q = q := by ext; simp [Nat.mod_eq_of_lt q.isLt]
        simp [this]
      | succ k ih =>
        intro q
        rw [Nat.succ_mul, ← cyclicShift_add, ← hinv, ih]
    have hbez : ∃ k : ℕ, (k * d) % j = t := by
      have hgcd : (t : ℤ) = (d : ℤ) * Nat.gcdA d j + (j : ℤ) * Nat.gcdB d j :=
        Nat.gcd_eq_gcd_ab d j
      let a : ℤ := Nat.gcdA d j % (j : ℤ)
      have ha_nonneg : 0 ≤ a := Int.emod_nonneg _ (by omega)
      refine ⟨a.toNat, ?_⟩
      have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
      have hmodZ : ((a.toNat * d : ℕ) : ℤ) % (j : ℤ) = (t : ℤ) % (j : ℤ) := by
        push_cast
        rw [ha_eq]
        dsimp [a]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]
        have : ((d : ℤ) * Nat.gcdA d j) % (j : ℤ) =
            ((d : ℤ) * Nat.gcdA d j + (j : ℤ) * Nat.gcdB d j) % (j : ℤ) := by
          simp
        rw [this, ← hgcd]
      have hnat : ((a.toNat * d) % j : ℕ) = t % j := by omega
      rwa [Nat.mod_eq_of_lt htj] at hnat
    obtain ⟨k, hk⟩ := hbez
    apply hno
    refine ⟨t, ht0, htj, htdvd, fun q hq ↦ ?_⟩
    have hshift_eq : cyclicShift hj (k * d) q = cyclicShift hj t q := by
      ext
      simp only [cyclicShift_val]
      rw [Nat.add_mod, hk, Nat.mod_eq_of_lt q.isLt]
    rw [← hshift_eq]
    exact (hiter k q).mp hq

/-- **Divisor Lemma** (`[HoRa21a, Lemma 4]`, cited at `main.tex:717-720`):
For any cyclic unary PFA `cyclicPFA j hj I`, `asc(L(A))` divides `I.card`; moreover, if
`cyclicPFA j hj I` is not minimal, then `2 * asc(L(A)) ≤ I.card`. -/
theorem acceptingStateComplexity_cyclicPFA_dvd (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    acceptingStateComplexity (cyclicPFA j hj I).accepts ∣ I.card ∧
      (¬ IsMinimalDFA (cyclicPFA j hj I) →
        2 * acceptingStateComplexity (cyclicPFA j hj I).accepts ≤ I.card) := by
  have hp : IsPRegular (cyclicPFA j hj I).accepts := cyclicPFA_accepts_isPRegular j hj I
  obtain ⟨j', hj', I', hmin', hacc'⟩ := (isPRegular_unary_iff_exists_minimal_cyclicPFA _).mp hp
  have hasc : acceptingStateComplexity (cyclicPFA j hj I).accepts = I'.card := by
    rw [asc_eq_acceptCount_of_isMinimal hmin' hacc', cyclicPFA_acceptCount]
  have hper_j : ∀ n : ℕ, (List.replicate n () ∈ (cyclicPFA j' hj' I').accepts ↔
      List.replicate (n + j) () ∈ (cyclicPFA j' hj' I').accepts) := by
    intro n
    rw [hacc', mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp [List.length_replicate]
  have hj'_dvd : j' ∣ j := by
    by_contra hndvd
    let r := j % j'
    have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h))
    have hrlt : r < j' := Nat.mod_lt j hj'
    have hno := (cyclicPFA_isMinimal_iff_no_shift j' hj' I').mp hmin' r hr0 hrlt
    apply hno
    intro q
    have h := hper_j q.val
    rw [mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, List.length_replicate,
      List.length_replicate] at h
    have h1 : (⟨q.val % j', Nat.mod_lt _ hj'⟩ : Fin j') = q := by
      ext; exact Nat.mod_eq_of_lt q.isLt
    have h2 : (⟨(q.val + j) % j', Nat.mod_lt _ hj'⟩ : Fin j') = cyclicShift hj' r q := by
      ext; simp [r]
    rwa [h1, h2] at h
  obtain ⟨k, hk⟩ := hj'_dvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  let φ : Fin k × Fin j' → Fin j := fun ⟨c, q⟩ ↦ ⟨c.val * j' + q.val, by
    have := q.isLt
    have := c.isLt
    nlinarith⟩
  have hφ_bij : Function.Bijective φ := by
    refine bijective_of_injective_natCard_eq ?_ ?_
    · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ h
      have hval : c₁.val * j' + q₁.val = c₂.val * j' + q₂.val := congrArg Fin.val h
      have hq : q₁.val = q₂.val := by
        have h1 := congrArg (· % j') hval
        simpa [Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] using h1
      have hc : c₁.val = c₂.val := by nlinarith
      exact Prod.ext (Fin.ext hc) (Fin.ext hq)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hk, Nat.mul_comm]
  have hmem_φ : ∀ p : Fin k × Fin j', φ p ∈ I ↔ p.2 ∈ I' := by
    rintro ⟨c, q⟩
    have h : List.replicate (c.val * j' + q.val) () ∈ (cyclicPFA j' hj' I').accepts ↔
        List.replicate (c.val * j' + q.val) () ∈ (cyclicPFA j hj I).accepts := by
      rw [hacc']
    rw [mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, List.length_replicate] at h
    have h1 : (⟨(c.val * j' + q.val) % j', Nat.mod_lt _ hj'⟩ : Fin j') = q := by
      ext; simp [Nat.mod_eq_of_lt q.isLt]
    have h2 : (⟨(c.val * j' + q.val) % j, Nat.mod_lt _ hj⟩ : Fin j) = φ (c, q) := by
      ext
      dsimp [φ]
      exact Nat.mod_eq_of_lt (by nlinarith [c.isLt, q.isLt])
    rw [h1, h2] at h
    exact h.symm
  have hcard_eq : I.card = k * I'.card := by
    let e := Equiv.ofBijective φ hφ_bij
    have hmap : I = (Finset.univ ×ˢ I').map e.toEmbedding := by
      ext x
      rw [Finset.mem_map]
      constructor
      · intro hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : e (e.symm x) ∈ I ↔ (e.symm x).2 ∈ I' := hmem_φ (e.symm x)
        rw [e.apply_symm_apply] at h1
        exact h1.mp hx
      · rintro ⟨p, hp, rfl⟩
        rw [Finset.mem_product] at hp
        exact (hmem_φ p).mpr hp.2
    rw [hmap, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hasc, hcard_eq]
  refine ⟨dvd_mul_left I'.card k, fun hnotmin ↦ ?_⟩
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by omega
    have hj_eq : j = j' := by rw [hk, hk1, mul_one]
    apply hnotmin
    rw [isMinimalDFA_iff_stateCount_eq, ← hacc', ← (isMinimalDFA_iff_stateCount_eq _).mp hmin',
      stateCount_eq, stateCount_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin, hj_eq]
  exact Nat.mul_le_mul_right I'.card hk2

/-! ### Reusable cyclic-PFA minimality criteria -/

/-- General unique-feature criterion for `cyclicPFA` minimality: if a property `P : Fin j → Prop`
is preserved by every `I`-preserving cyclic shift and holds for a unique state `q₀`, then
`cyclicPFA j hj I` is minimal. -/
theorem cyclicPFA_isMinimal_of_unique_feature {j : ℕ} (hj : 0 < j) (I : Finset (Fin j))
    (P : Fin j → Prop) (q₀ : Fin j) (hq₀ : P q₀)
    (huniq : ∀ q : Fin j, P q → q = q₀)
    (hinv : ∀ d : ℕ, (∀ q : Fin j, q ∈ I ↔ cyclicShift hj d q ∈ I) →
      ∀ q : Fin j, P q → P (cyclicShift hj d q)) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  rw [cyclicPFA_isMinimal_iff_no_shift]
  intro d hd0 hdj hshift
  have hfix : cyclicShift hj d q₀ = q₀ := huniq _ (hinv d hshift q₀ hq₀)
  have hval : (q₀.val + d) % j = q₀.val := congrArg Fin.val hfix
  by_cases hsum : q₀.val + d < j
  · rw [Nat.mod_eq_of_lt hsum] at hval; omega
  · have hlt2 : q₀.val + d - j < j := by omega
    have hmod : (q₀.val + d) % j = q₀.val + d - j := by
      have hdecomp : q₀.val + d = (q₀.val + d - j) + 1 * j := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod] at hval; omega

/-- A cyclic PFA whose accepting set is a single contiguous block `[0, len)` with `0 < len < j`
is minimal. -/
theorem cyclicPFA_isMinimal_of_block {j : ℕ} (hj : 0 < j) (I : Finset (Fin j))
    (len : ℕ) (hlen0 : 0 < len) (hlenj : len < j)
    (hI : ∀ q : Fin j, q ∈ I ↔ q.val < len) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  let P : Fin j → Prop := fun q ↦ q ∈ I ∧ cyclicShift hj (j - 1) q ∉ I
  refine cyclicPFA_isMinimal_of_unique_feature hj I P ⟨0, hj⟩ ?_ ?_ ?_
  · refine ⟨(hI _).mpr hlen0, ?_⟩
    rw [hI]
    simp only [cyclicShift_val, zero_add, Nat.mod_eq_of_lt (by omega : j - 1 < j)]
    omega
  · intro q ⟨hq1, hq2⟩
    rw [hI] at hq1 hq2
    ext
    by_contra hne
    have hqpos : 0 < q.val := Nat.pos_of_ne_zero hne
    have hpred : (q.val + (j - 1)) % j = q.val - 1 := by
      have : q.val + (j - 1) = (q.val - 1) + 1 * j := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [cyclicShift_val, hpred] at hq2
    omega
  · intro d hshift q ⟨hq1, hq2⟩
    refine ⟨(hshift q).mp hq1, ?_⟩
    have hcomm : cyclicShift hj (j - 1) (cyclicShift hj d q) =
        cyclicShift hj d (cyclicShift hj (j - 1) q) := by
      rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
    rw [hcomm, ← hshift]
    exact hq2

/-- A cyclic PFA whose accepting set is a shifted contiguous block `{a, ..., a + len - 1} mod j`
with `0 < len < j` is minimal. -/
theorem cyclicPFA_isMinimal_of_shifted_block {j : ℕ} (hj : 0 < j) (I : Finset (Fin j))
    (a len : ℕ) (hlen0 : 0 < len) (hlenj : len < j)
    (hI : ∀ q : Fin j, q ∈ I ↔ (q.val + j - a % j) % j < len) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  let P : Fin j → Prop := fun q ↦ q ∈ I ∧ cyclicShift hj (j - 1) q ∉ I
  have ha_lt : a % j < j := Nat.mod_lt a hj
  refine cyclicPFA_isMinimal_of_unique_feature hj I P ⟨a % j, ha_lt⟩ ?_ ?_ ?_
  · refine ⟨?_, ?_⟩
    · rw [hI]
      have : (a % j + j - a % j) % j = 0 := by simp
      simpa [this] using hlen0
    · rw [hI, cyclicShift_val]
      have hpred : ((a % j + (j - 1)) % j + j - a % j) % j = j - 1 := by
        by_cases h0 : a % j = 0
        · simp [h0, Nat.mod_eq_of_lt (by omega : j - 1 < j)]
        · have hlt : a % j - 1 < j := by omega
          have h1 : (a % j + (j - 1)) % j = a % j - 1 := by
            have : a % j + (j - 1) = (a % j - 1) + 1 * j := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          rw [h1]
          have h2 : a % j - 1 + j - a % j = j - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt (by omega)]
      rw [hpred]
      omega
  · intro q ⟨hq1, hq2⟩
    rw [hI] at hq1 hq2
    let u := (q.val + j - a % j) % j
    have hu_lt : u < len := hq1
    by_cases hu0 : u = 0
    · ext
      change q.val = a % j
      by_cases hge : a % j ≤ q.val
      · have h1 : q.val + j - a % j = (q.val - a % j) + 1 * j := by omega
        have h2 : u = q.val - a % j := by
          dsimp [u]
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h2 : u = q.val + j - a % j := by
          dsimp [u]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    · exfalso
      have hpred_u : ((q.val + (j - 1)) % j + j - a % j) % j = u - 1 := by
        have hqmod : (q.val + (j - 1)) % j + j - a % j =
            if q.val = 0 then (j - 1) + j - a % j else (q.val - 1) + j - a % j := by
          split_ifs with hq0
          · simp [hq0, Nat.mod_eq_of_lt (by omega : j - 1 < j)]
          · have : q.val + (j - 1) = (q.val - 1) + 1 * j := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hqmod]
        split_ifs with hq0
        · have hu' : u = (j - a % j) % j := by simp [u, hq0]
          have ha_pos : 0 < a % j := by
            by_contra h0
            have ha0 : a % j = 0 := by omega
            rw [ha0, Nat.sub_zero, Nat.mod_self] at hu'
            exact hu0 hu'
          have hu_eq : u = j - a % j := by rw [hu', Nat.mod_eq_of_lt (by omega)]
          have : j - 1 + j - a % j = (j - a % j - 1) + 1 * j := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), ← hu_eq]
        · by_cases hge : a % j ≤ q.val
          · have hgt : a % j < q.val := by
              by_contra hle
              have heq : q.val = a % j := by omega
              have : u = 0 := by simp [u, heq]
              exact hu0 this
            have hu_eq : u = q.val - a % j := by
              have : q.val + j - a % j = (q.val - a % j) + 1 * j := by omega
              dsimp [u]
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have : q.val - 1 + j - a % j = (q.val - a % j - 1) + 1 * j := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), ← hu_eq]
          · have hu_eq : u = q.val + j - a % j := by
              dsimp [u]
              exact Nat.mod_eq_of_lt (by omega)
            have : q.val - 1 + j - a % j = u - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [cyclicShift_val, hpred_u] at hq2
      omega
  · intro d hshift q ⟨hq1, hq2⟩
    refine ⟨(hshift q).mp hq1, ?_⟩
    have hcomm : cyclicShift hj (j - 1) (cyclicShift hj d q) =
        cyclicShift hj d (cyclicShift hj (j - 1) q) := by
      rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
    rw [hcomm, ← hshift]
    exact hq2

/-- Unique run of `L` consecutive accepting states implies minimality of `cyclicPFA j hj I`. -/
theorem cyclicPFA_isMinimal_of_unique_one_run {j : ℕ} (hj : 0 < j) (I : Finset (Fin j))
    (L : ℕ) (q₀ : Fin j)
    (hq₀ : ∀ r < L, cyclicShift hj r q₀ ∈ I)
    (huniq : ∀ q : Fin j, (∀ r < L, cyclicShift hj r q ∈ I) → q = q₀) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  let P : Fin j → Prop := fun q ↦ ∀ r < L, cyclicShift hj r q ∈ I
  refine cyclicPFA_isMinimal_of_unique_feature hj I P q₀ hq₀ huniq ?_
  intro d hshift q hq r hr
  have hcomm : cyclicShift hj r (cyclicShift hj d q) = cyclicShift hj d (cyclicShift hj r q) := by
    rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
  rw [hcomm, ← hshift]
  exact hq r hr

/-- Unique run of `L` consecutive rejecting states implies minimality of `cyclicPFA j hj I`. -/
theorem cyclicPFA_isMinimal_of_unique_zero_run {j : ℕ} (hj : 0 < j) (I : Finset (Fin j))
    (L : ℕ) (q₀ : Fin j)
    (hq₀ : ∀ r < L, cyclicShift hj r q₀ ∉ I)
    (huniq : ∀ q : Fin j, (∀ r < L, cyclicShift hj r q ∉ I) → q = q₀) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  let P : Fin j → Prop := fun q ↦ ∀ r < L, cyclicShift hj r q ∉ I
  refine cyclicPFA_isMinimal_of_unique_feature hj I P q₀ hq₀ huniq ?_
  intro d hshift q hq r hr
  have hcomm : cyclicShift hj r (cyclicShift hj d q) = cyclicShift hj d (cyclicShift hj r q) := by
    rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
  rw [hcomm, ← hshift]
  exact hq r hr

/-- Unique maximal run of `v` consecutive rejecting states (bounded by accepting states on both
sides) implies minimality of `cyclicPFA j hj I`. -/
theorem cyclicPFA_isMinimal_of_unique_bounded_zero_run {j : ℕ} (hj : 0 < j) (I : Finset (Fin j))
    (v : ℕ) (q₀ : Fin j)
    (hq₀ : cyclicShift hj (j - 1) q₀ ∈ I ∧ (∀ r < v, cyclicShift hj r q₀ ∉ I) ∧
      cyclicShift hj v q₀ ∈ I)
    (huniq : ∀ q : Fin j,
      (cyclicShift hj (j - 1) q ∈ I ∧ (∀ r < v, cyclicShift hj r q ∉ I) ∧
        cyclicShift hj v q ∈ I) → q = q₀) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  let P : Fin j → Prop := fun q ↦
    cyclicShift hj (j - 1) q ∈ I ∧ (∀ r < v, cyclicShift hj r q ∉ I) ∧ cyclicShift hj v q ∈ I
  refine cyclicPFA_isMinimal_of_unique_feature hj I P q₀ hq₀ huniq ?_
  intro d hshift q ⟨h1, h2, h3⟩
  have hcomm : ∀ s, cyclicShift hj s (cyclicShift hj d q) =
      cyclicShift hj d (cyclicShift hj s q) := fun s ↦ by
    rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomm, ← hshift]; exact h1
  · intro r hr; rw [hcomm, ← hshift]; exact h2 r hr
  · rw [hcomm, ← hshift]; exact h3

/-- **Coprime Product Minimality Lemma**:
If `cyclicPFA p hp I` and `cyclicPFA q hq J` are minimal unary PFAs with coprime lengths `p, q`
and nonempty accepting sets `I, J`, then their intersection is accepted by the minimal cyclic PFA
of length `p * q` with `I.card * J.card` accepting states. -/
theorem cyclicPFA_inter_coprime_isMinimal {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (I : Finset (Fin p)) (J : Finset (Fin q))
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hminI : IsMinimalDFA (cyclicPFA p hp I)) (hminJ : IsMinimalDFA (cyclicPFA q hq J)) :
    let K : Finset (Fin (p * q)) := Finset.univ.filter fun x : Fin (p * q) ↦
      (⟨x.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I ∧ (⟨x.val % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ J
    IsMinimalDFA (cyclicPFA (p * q) (Nat.mul_pos hp hq) K) ∧
      (cyclicPFA (p * q) (Nat.mul_pos hp hq) K).accepts =
        (cyclicPFA p hp I).accepts ⊓ (cyclicPFA q hq J).accepts ∧
      K.card = I.card * J.card := by
  classical
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  let K : Finset (Fin (p * q)) := Finset.univ.filter fun x : Fin (p * q) ↦
    (⟨x.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ I ∧ (⟨x.val % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ J
  let φ : Fin (p * q) → Fin p × Fin q :=
    fun x ↦ (⟨x.val % p, Nat.mod_lt _ hp⟩, ⟨x.val % q, Nat.mod_lt _ hq⟩)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h1 : x.val % p = y.val % p := congrArg (fun t ↦ t.1.val) hxy
    have h2 : x.val % q = y.val % q := congrArg (fun t ↦ t.2.val) hxy
    have hmod : x.val ≡ y.val [MOD p * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod)
  have hφ_bij : Function.Bijective φ :=
    bijective_of_injective_natCard_eq hφ_inj (by
      simp [Nat.card_eq_fintype_card, Fintype.card_prod])
  let e : Fin (p * q) ≃ Fin p × Fin q := Equiv.ofBijective φ hφ_bij
  have hK_mem : ∀ x : Fin (p * q), x ∈ K ↔ (e x).1 ∈ I ∧ (e x).2 ∈ J := by
    intro x
    simp [K, e, φ]
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclicPFA_isMinimal_iff_no_shift]
    intro d hd0 hdpq hinv
    have hinv_I : ∀ a : Fin p, a ∈ I ↔ cyclicShift hp (d % p) a ∈ I := by
      intro a
      obtain ⟨b, hb⟩ := hJ
      let x := e.symm (a, b)
      have hx_ab : e x = (a, b) := e.apply_symm_apply (a, b)
      have hshift_e : e (cyclicShift hpq d x) =
          (cyclicShift hp (d % p) a, cyclicShift hq (d % q) b) := by
        have h1 : x.val % p = a.val := congrArg (fun t ↦ t.1.val) hx_ab
        have h2 : x.val % q = b.val := congrArg (fun t ↦ t.2.val) hx_ab
        apply Prod.ext <;> apply Fin.ext
        · change ((x.val + d) % (p * q)) % p = (a.val + d % p) % p
          rw [Nat.mod_mul_right_mod, Nat.add_mod, h1]
        · change ((x.val + d) % (p * q)) % q = (b.val + d % q) % q
          rw [Nat.mod_mul_left_mod, Nat.add_mod, h2]
      obtain ⟨a₀, ha₀⟩ := hI
      let x₀ := e.symm (a₀, b)
      have hx₀_ab : e x₀ = (a₀, b) := e.apply_symm_apply (a₀, b)
      have hx₀_in : x₀ ∈ K := (hK_mem x₀).mpr (by rw [hx₀_ab]; exact ⟨ha₀, hb⟩)
      have hx₀_shift : cyclicShift hpq d x₀ ∈ K := (hinv x₀).mp hx₀_in
      have hb_shift : cyclicShift hq (d % q) b ∈ J := by
        have hmem := ((hK_mem _).mp hx₀_shift).2
        have h2 : x₀.val % q = b.val := congrArg (fun t ↦ t.2.val) hx₀_ab
        have heq : (e (cyclicShift hpq d x₀)).2 = cyclicShift hq (d % q) b := by
          apply Fin.ext
          change ((x₀.val + d) % (p * q)) % q = (b.val + d % q) % q
          rw [Nat.mod_mul_left_mod, Nat.add_mod, h2]
        rwa [heq] at hmem
      have hiff := hinv x
      rw [hK_mem, hK_mem, hx_ab, hshift_e] at hiff
      simpa [hb, hb_shift] using hiff
    have hinv_J : ∀ b : Fin q, b ∈ J ↔ cyclicShift hq (d % q) b ∈ J := by
      intro b
      obtain ⟨a, ha⟩ := hI
      let x := e.symm (a, b)
      have hx_ab : e x = (a, b) := e.apply_symm_apply (a, b)
      have hshift_e : e (cyclicShift hpq d x) =
          (cyclicShift hp (d % p) a, cyclicShift hq (d % q) b) := by
        have h1 : x.val % p = a.val := congrArg (fun t ↦ t.1.val) hx_ab
        have h2 : x.val % q = b.val := congrArg (fun t ↦ t.2.val) hx_ab
        apply Prod.ext <;> apply Fin.ext
        · change ((x.val + d) % (p * q)) % p = (a.val + d % p) % p
          rw [Nat.mod_mul_right_mod, Nat.add_mod, h1]
        · change ((x.val + d) % (p * q)) % q = (b.val + d % q) % q
          rw [Nat.mod_mul_left_mod, Nat.add_mod, h2]
      obtain ⟨b₀, hb₀⟩ := hJ
      let x₀ := e.symm (a, b₀)
      have hx₀_ab : e x₀ = (a, b₀) := e.apply_symm_apply (a, b₀)
      have hx₀_in : x₀ ∈ K := (hK_mem x₀).mpr (by rw [hx₀_ab]; exact ⟨ha, hb₀⟩)
      have hx₀_shift : cyclicShift hpq d x₀ ∈ K := (hinv x₀).mp hx₀_in
      have ha_shift : cyclicShift hp (d % p) a ∈ I := by
        have hmem := ((hK_mem _).mp hx₀_shift).1
        have h1 : x₀.val % p = a.val := congrArg (fun t ↦ t.1.val) hx₀_ab
        have heq : (e (cyclicShift hpq d x₀)).1 = cyclicShift hp (d % p) a := by
          apply Fin.ext
          change ((x₀.val + d) % (p * q)) % p = (a.val + d % p) % p
          rw [Nat.mod_mul_right_mod, Nat.add_mod, h1]
        rwa [heq] at hmem
      have hiff := hinv x
      rw [hK_mem, hK_mem, hx_ab, hshift_e] at hiff
      simpa [ha, ha_shift] using hiff
    have hdp : d % p = 0 := by
      by_contra hne
      exact (cyclicPFA_isMinimal_iff_no_shift p hp I).mp hminI (d % p)
        (Nat.pos_of_ne_zero hne) (Nat.mod_lt d hp) hinv_I
    have hdq : d % q = 0 := by
      by_contra hne
      exact (cyclicPFA_isMinimal_iff_no_shift q hq J).mp hminJ (d % q)
        (Nat.pos_of_ne_zero hne) (Nat.mod_lt d hq) hinv_J
    have hdpq_dvd : p * q ∣ d :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hdp) (Nat.dvd_of_mod_eq_zero hdq)
    exact absurd (Nat.le_of_dvd hd0 hdpq_dvd) (not_le_of_gt hdpq)
  · ext w
    rw [Language.mem_inf, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_mul_right_mod,
      Nat.mod_mul_left_mod]
  · change K.card = I.card * J.card
    have hmap : K = (I ×ˢ J).map e.symm.toEmbedding := by
      ext x
      rw [Finset.mem_map, hK_mem]
      constructor
      · intro hx
        exact ⟨e x, Finset.mem_product.mpr hx, e.symm_apply_apply x⟩
      · rintro ⟨ab, hab, rfl⟩
        change (e (e.symm ab)).1 ∈ I ∧ (e (e.symm ab)).2 ∈ J
        rw [e.apply_symm_apply]
        exact Finset.mem_product.mp hab
    rw [hmap, Finset.card_map, Finset.card_product]

end Papers.arxiv_2208_14731
