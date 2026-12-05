module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Miltzow, Miloš Stojaković,
   "Avoider-Enforcer Game is NP-hard", arXiv:2208.06687 (v1), https://arxiv.org/abs/2208.06687.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06687.Construction

import Mathlib.Algebra.BigOperators.Fin

/-!
# Monotonicity Lemmas and Same-Box Response Lemma

Formalizes the paper-level specializations of the Subset Avoider–Enforcer monotonicity principles
(Section 2), counterexamples and sharp repairs for the subset-inclusion direction in Lemmas 2
and 3, and the same-box response lemma (Lemma 5, Section 3):

- **Subset-to-strict translation and monotonicity statements**: `subsetToStrictFamily`,
  `strictAvoiderLoses_subsetToStrictFamily_iff`, `avoiderWins_subsetToStrictFamily_iff`,
  `hypergraphDominanceMonotonicity` (Lemma 3), the sharp generalized
  dominance repair `GeneralizedSubsetGameDominates` with
  `avoiderWins_of_generalizedSubsetGameDominates`, `inducedSubsetGame_iff`
  (Observation 4), `subsetVertexDominates_of_literal_inclusion`,
  `avoider_prefers_dominated_vertex`, `enforcer_prefers_dominated_vertex`,
  `avoiderWins_prefer_dominated_iff`, `enforcerWins_prefer_dominated_iff`, and the faithful
  one-sided strategy-preference predicates `AvoiderPrefersWins` and `EnforcerPrefersWins` with
  `avoiderPrefersWins_iff_avoiderWins` and `enforcerPrefersWins_iff_enforcerWins`
  (Lemma 2).
- **Dominance-direction counterexamples**: `counterexample_lem_GraphMonotonicity` and
  `counterexample_lem_domintaion_bijection_reversed`.
- **Same-box response lemma (Lemma 5)**: defines `BalancedBoxes` and proves that in any
  balanced position, whenever Enforcer claims a vertex in box `i`, any winning Avoider response in
  the `boxPrec`-restricted game (`enforcer_in_box_forces_restricted_avoider_same_box`), the
  unrestricted subset game (`enforcer_in_box_forces_avoider_same_box`), or the strict reduction
  game (`enforcer_in_box_forces_strict_avoider_same_box`, witnessed non-vacuously by
  `exists_witness_enforcer_in_box_forces_strict_avoider_same_box`) must lie in the same box `i`.

## Main declarations

- `subsetToStrictFamily`, `subsetToStrictFamily_def`,
  `strictAvoiderLoses_subsetToStrictFamily_iff`, `avoiderWins_subsetToStrictFamily_iff`
- `hypergraphDominanceMonotonicity`, `GeneralizedSubsetGameDominates`,
  `generalizedSubsetGameDominates_def`, `generalizedSubsetGameDominates_iff`,
  `generalizedSubsetGameDominates_of_subsetGameDominates`,
  `generalizedSubsetGameDominates_strictToSubsetFamily`,
  `avoiderWins_of_generalizedSubsetGameDominates`
- `inducedSubsetGame_iff`, `subsetVertexDominates_of_literal_inclusion`,
  `avoider_prefers_dominated_vertex`, `enforcer_prefers_dominated_vertex`,
  `avoiderWins_prefer_dominated_iff`, `enforcerWins_prefer_dominated_iff`,
  `AvoiderPrefersWinsFrom`, `AvoiderPrefersWins`, `avoiderPrefersWins_def`,
  `EnforcerPrefersWinsFrom`, `EnforcerPrefersWins`, `enforcerPrefersWins_def`,
  `avoiderPrefersWins_iff_avoiderWins`, `enforcerPrefersWins_iff_enforcerWins`
- `counterexample_lem_GraphMonotonicity`, `counterexample_lem_domintaion_bijection_reversed`
- `BalancedBoxes`, `balancedBoxes_def`, `balancedBoxes_empty`, `BalancedBoxes.insert_same_box`,
  `enforcer_in_box_forces_restricted_avoider_same_box`, `enforcer_in_box_forces_avoider_same_box`,
  `enforcer_in_box_forces_strict_avoider_same_box`,
  `exists_witness_enforcer_in_box_forces_strict_avoider_same_box`

## Source correspondence

- `main.tex` (`arXiv:2208.06687v1`), Section 2 (subset-to-strict translation, lines 146–147;
  Lemma 2, lines 150–156; Lemma 3, lines 166–177; Observation 4, lines 196–207) and Section 3
  (Lemma 5, lines 263–274). See `README.md#formalization-notes` for notes on the reversed
  subset-inclusion direction in Lemmas 2 and 3, refuted by `counterexample_lem_GraphMonotonicity`
  and `counterexample_lem_domintaion_bijection_reversed` and repaired by
  `GeneralizedSubsetGameDominates` (`avoiderWins_of_generalizedSubsetGameDominates`) and
  `Combinatorics.SubsetVertexDominates` (`avoiderPrefersWins_iff_avoiderWins`,
  `enforcerPrefersWins_iff_enforcerWins`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06687

open scoped BigOperators

/-! ### Section 1: Paper-Level Monotonicity and Induced Subgame Statements -/

section MonotonicityResults

/-- **Hypergraph Dominance Monotonicity**: if
`(X, ℱ) ≺ (X, 𝒢)` and Avoider has a winning strategy for `(B, 𝒢)`, then Avoider also has a
winning strategy for `(B, ℱ)`. -/
theorem hypergraphDominanceMonotonicity {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ 𝒢 : Finset (Finset X × ℕ)} (hDom : Combinatorics.SubsetGameDominates ℱ 𝒢)
    (avoiderFirst : Bool) :
    Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses 𝒢) avoiderFirst →
      Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst :=
  Combinatorics.avoiderWins_of_subsetGameDominates B hDom avoiderFirst

/-- **Induced Subgame Equivalence**: Avoider has a winning strategy in
the half-played Subset Avoider–Enforcer game `(B, ℱ)` from `(turn, A, E)` if and only if Avoider
has a winning strategy in the induced game `(B \ (A ∪ E), inducedSubsetFamily B A E ℱ)` from
`(turn, ∅, ∅)`. -/
theorem inducedSubsetGame_iff {X : Type*} [DecidableEq X] (B A E : Finset X)
    (ℱ : Finset (Finset X × ℕ)) (turn : Bool) :
    Combinatorics.AvoiderWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) turn A E ↔
      Combinatorics.AvoiderWins (B \ (A ∪ E))
        (Combinatorics.SubsetAvoiderLoses (Combinatorics.inducedSubsetFamily B A E ℱ)) turn :=
  Combinatorics.avoiderWinsFrom_iff_inducedSubsetFamily B A E ℱ turn

/-- **Monotonicity Lemma — Avoider One-Step Preference**: if `a, b` are
unclaimed vertices with `L(a) ≺ L(b)` and Avoider wins after claiming `b`, then Avoider also wins
after claiming `a`. -/
theorem avoider_prefers_dominated_vertex {X : Type*} [DecidableEq X] {B A E : Finset X}
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (ha : a ∈ B \ (A ∪ E)) (hb : b ∈ B \ (A ∪ E))
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) :
    Combinatorics.AvoiderWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) false (insert b A) E →
      Combinatorics.AvoiderWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) false (insert a A) E :=
  Combinatorics.avoiderWinsFrom_of_subsetVertexDominates hDom ha hb

/-- **Monotonicity Lemma — Enforcer One-Step Preference**: if `a, b` are
unclaimed vertices with `L(a) ≺ L(b)` and Enforcer wins after claiming `b`, then Enforcer also wins
after claiming `a`. -/
theorem enforcer_prefers_dominated_vertex {X : Type*} [DecidableEq X] {B A E : Finset X}
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (ha : a ∈ B \ (A ∪ E)) (hb : b ∈ B \ (A ∪ E))
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) :
    Combinatorics.EnforcerWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) true A (insert b E) →
      Combinatorics.EnforcerWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) true A (insert a E) :=
  Combinatorics.enforcerWinsFrom_of_subsetVertexDominates hDom ha hb

/-- **Monotonicity Lemma — Global Avoider Preference**: if `a ≠ b`
satisfy `L(a) ≺ L(b)`, Avoider has a winning strategy in `(B, ℱ)` iff Avoider has a winning
strategy that always claims `a` before `b`. -/
theorem avoiderWins_prefer_dominated_iff {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (hab : a ≠ b)
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) (avoiderFirst : Bool) :
    Combinatorics.RestrictedAvoiderWins B (fun u v ↦ u = a ∧ v = b)
        (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst ↔
      Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst := by
  classical
  have hIrr : Std.Irrefl (fun u v : X ↦ u = a ∧ v = b) := ⟨fun _ h ↦ hab (h.1.symm.trans h.2)⟩
  have hTr : IsTrans X (fun u v : X ↦ u = a ∧ v = b) :=
    ⟨fun _ _ _ h1 h2 ↦ False.elim (hab (h1.2.symm.trans h2.1).symm)⟩
  exact Combinatorics.restrictedAvoiderWins_iff_avoiderWins B _ hIrr hTr
    (fun _ _ h ↦ h.1 ▸ h.2 ▸ hDom) avoiderFirst

/-- **Monotonicity Lemma — Global Enforcer Preference**: if `a ≠ b`
satisfy `L(a) ≺ L(b)`, Enforcer has a winning strategy in `(B, ℱ)` iff Enforcer has a winning
strategy that always claims `a` before `b`. -/
theorem enforcerWins_prefer_dominated_iff {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (hab : a ≠ b)
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) (avoiderFirst : Bool) :
    Combinatorics.RestrictedEnforcerWins B (fun u v ↦ u = a ∧ v = b)
        (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst ↔
      Combinatorics.EnforcerWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst := by
  classical
  have hIrr : Std.Irrefl (fun u v : X ↦ u = a ∧ v = b) := ⟨fun _ h ↦ hab (h.1.symm.trans h.2)⟩
  have hTr : IsTrans X (fun u v : X ↦ u = a ∧ v = b) :=
    ⟨fun _ _ _ h1 h2 ↦ False.elim (hab (h1.2.symm.trans h2.1).symm)⟩
  rw [Combinatorics.restrictedEnforcerWins_def, Combinatorics.enforcerWins_def,
    Combinatorics.restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom B _ hIrr hTr,
    Combinatorics.enforcerWinsFrom_iff_not_avoiderWinsFrom]
  exact not_congr (avoiderWins_prefer_dominated_iff B hab hDom avoiderFirst)

/-- Translates a Subset Avoider–Enforcer losing family `ℱ` into a strict losing family by expanding
each pair `(F, k)` into all `k`-element subsets of `F`. -/
def subsetToStrictFamily {X : Type*} [DecidableEq X]
    (ℱ : Finset (Finset X × ℕ)) : Finset (Finset X) :=
  ℱ.biUnion fun p ↦ p.1.powersetCard p.2

/-- Definitional unfolding of `subsetToStrictFamily`. -/
lemma subsetToStrictFamily_def {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ)) :
    subsetToStrictFamily ℱ = ℱ.biUnion fun p ↦ p.1.powersetCard p.2 := rfl

/-- Avoider loses on stone set `A` in the expanded strict game `subsetToStrictFamily ℱ` iff
Avoider loses on `A` in the Subset Avoider–Enforcer game `ℱ`. -/
theorem strictAvoiderLoses_subsetToStrictFamily_iff {X : Type*} [DecidableEq X]
    (ℱ : Finset (Finset X × ℕ)) (A : Finset X) :
    Combinatorics.StrictAvoiderLoses (subsetToStrictFamily ℱ : Set (Finset X)) A ↔
      Combinatorics.SubsetAvoiderLoses ℱ A := by
  rw [Combinatorics.strictAvoiderLoses_iff, Combinatorics.subsetAvoiderLoses_iff]
  constructor
  · rintro ⟨s, hs, hsA⟩
    rw [Finset.mem_coe, subsetToStrictFamily_def, Finset.mem_biUnion] at hs
    obtain ⟨p, hp, hsp⟩ := hs
    rw [Finset.mem_powersetCard] at hsp
    exact ⟨p, hp, hsp.2 ▸ Finset.card_le_card (Finset.subset_inter hsA hsp.1)⟩
  · rintro ⟨p, hp, hCard⟩
    obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq hCard
    refine ⟨s, ?_, hsSub.trans Finset.inter_subset_left⟩
    rw [Finset.mem_coe, subsetToStrictFamily_def, Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_powersetCard.mpr ⟨hsSub.trans Finset.inter_subset_right, hsCard⟩⟩

/-- Avoider wins the expanded strict game on `subsetToStrictFamily ℱ` iff Avoider wins the
Subset Avoider–Enforcer game on `ℱ`. -/
theorem avoiderWins_subsetToStrictFamily_iff {X : Type*} [DecidableEq X] (B : Finset X)
    (ℱ : Finset (Finset X × ℕ)) (avoiderFirst : Bool) :
    Combinatorics.AvoiderWins B
        (Combinatorics.StrictAvoiderLoses (subsetToStrictFamily ℱ : Set (Finset X)))
        avoiderFirst ↔
      Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst :=
  ⟨Combinatorics.AvoiderWins.anti_loses
      (fun A ↦ (strictAvoiderLoses_subsetToStrictFamily_iff ℱ A).mpr),
    Combinatorics.AvoiderWins.anti_loses
      (fun A ↦ (strictAvoiderLoses_subsetToStrictFamily_iff ℱ A).mp)⟩

/-- Sharp generalized dominance relation between Subset Avoider–Enforcer families: every pair
`(F, k) ∈ ℱ` is witnessed by some `(G, ℓ) ∈ 𝒢` with
`ℓ + |F \ G| ≤ k`. This subsumes both `Combinatorics.SubsetGameDominates` (when `F ⊆ G` and
`ℓ ≤ k`) and strict-game hypergraph monotonicity (when `G ⊆ F` and `k = |F|`, `ℓ = |G|`). -/
def GeneralizedSubsetGameDominates {X : Type*} [DecidableEq X]
    (ℱ 𝒢 : Finset (Finset X × ℕ)) : Prop :=
  ∀ p ∈ ℱ, ∃ q ∈ 𝒢, q.2 + (p.1 \ q.1).card ≤ p.2

/-- Definitional unfolding of `GeneralizedSubsetGameDominates`. -/
lemma generalizedSubsetGameDominates_def {X : Type*} [DecidableEq X]
    (ℱ 𝒢 : Finset (Finset X × ℕ)) :
    GeneralizedSubsetGameDominates ℱ 𝒢 ↔
      ∀ p ∈ ℱ, ∃ q ∈ 𝒢, q.2 + (p.1 \ q.1).card ≤ p.2 := Iff.rfl

/-- Characterization of `GeneralizedSubsetGameDominates`. -/
@[simp, grind =]
lemma generalizedSubsetGameDominates_iff {X : Type*} [DecidableEq X]
    (ℱ 𝒢 : Finset (Finset X × ℕ)) :
    GeneralizedSubsetGameDominates ℱ 𝒢 ↔
      ∀ p ∈ ℱ, ∃ q ∈ 𝒢, q.2 + (p.1 \ q.1).card ≤ p.2 := Iff.rfl

/-- `Combinatorics.SubsetGameDominates` implies `GeneralizedSubsetGameDominates`. -/
theorem generalizedSubsetGameDominates_of_subsetGameDominates {X : Type*} [DecidableEq X]
    {ℱ 𝒢 : Finset (Finset X × ℕ)} (hDom : Combinatorics.SubsetGameDominates ℱ 𝒢) :
    GeneralizedSubsetGameDominates ℱ 𝒢 := by
  intro p hp
  obtain ⟨q, hq, hSub, hLe⟩ := (Combinatorics.subsetGameDominates_iff ℱ 𝒢).mp hDom p hp
  refine ⟨q, hq, ?_⟩
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hSub, Finset.card_empty, add_zero]
  exact hLe

/-- For strict games embedded via `strictToSubsetFamily`, the classical subset inclusion
`∀ f ∈ ℱ, ∃ g ∈ 𝒢, g ⊆ f` implies `GeneralizedSubsetGameDominates`. -/
theorem generalizedSubsetGameDominates_strictToSubsetFamily {X : Type*} [DecidableEq X]
    {ℱ 𝒢 : Finset (Finset X)} (hSub : ∀ f ∈ ℱ, ∃ g ∈ 𝒢, g ⊆ f) :
    GeneralizedSubsetGameDominates
      (Combinatorics.strictToSubsetFamily ℱ) (Combinatorics.strictToSubsetFamily 𝒢) := by
  intro p hp
  rw [Combinatorics.mem_strictToSubsetFamily_iff] at hp
  obtain ⟨g, hg, hgf⟩ := hSub p.1 hp.1
  refine ⟨(g, g.card), (Combinatorics.mem_strictToSubsetFamily_iff 𝒢 (g, g.card)).mpr ⟨hg, rfl⟩,
    ?_⟩
  dsimp only
  rw [hp.2, add_comm, Finset.card_sdiff_add_card_eq_card hgf]

/-- **Sharp Hypergraph Dominance Monotonicity**: if
`GeneralizedSubsetGameDominates ℱ 𝒢` and Avoider wins `(B, 𝒢)`, then Avoider wins `(B, ℱ)`. -/
theorem avoiderWins_of_generalizedSubsetGameDominates {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ 𝒢 : Finset (Finset X × ℕ)} (hDom : GeneralizedSubsetGameDominates ℱ 𝒢)
    (avoiderFirst : Bool) :
    Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses 𝒢) avoiderFirst →
      Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst := by
  refine Combinatorics.AvoiderWins.anti_loses fun A hLose ↦ ?_
  rw [Combinatorics.subsetAvoiderLoses_iff] at hLose ⊢
  obtain ⟨p, hp, hCard⟩ := hLose
  obtain ⟨q, hq, hLe⟩ := hDom p hp
  have hSub : A ∩ p.1 ⊆ (A ∩ q.1) ∪ (p.1 \ q.1) := by
    intro x hx
    obtain ⟨hxA, hxp⟩ := Finset.mem_inter.mp hx
    by_cases hxq : x ∈ q.1
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, hxq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxp, hxq⟩)
  have hCardLe : (A ∩ p.1).card ≤ (A ∩ q.1).card + (p.1 \ q.1).card :=
    (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  exact ⟨q, hq, by omega⟩

/-- The literal-inclusion condition `∀ p ∈ L(a), ∃ q ∈ L(b), q.1 ⊆ p.1 ∧ q.2 ≤ p.2` forces every
losing pair containing `a` to also contain `b`, and therefore implies
`Combinatorics.SubsetVertexDominates ℱ a b`. -/
theorem subsetVertexDominates_of_literal_inclusion {X : Type*} [DecidableEq X]
    {ℱ : Finset (Finset X × ℕ)} {a b : X}
    (hLit : ∀ p ∈ Combinatorics.vertexLosingPairs ℱ a,
      ∃ q ∈ Combinatorics.vertexLosingPairs ℱ b, q.1 ⊆ p.1 ∧ q.2 ≤ p.2) :
    Combinatorics.SubsetVertexDominates ℱ a b := by
  intro p hp
  obtain ⟨q, hq, hSub, _⟩ := hLit p hp
  have hb : b ∈ p.1 := hSub ((Combinatorics.mem_vertexLosingPairs_iff ℱ b q).mp hq).2
  exact ⟨p, (Combinatorics.mem_vertexLosingPairs_iff ℱ b p).mpr
    ⟨((Combinatorics.mem_vertexLosingPairs_iff ℱ a p).mp hp).1, hb⟩, Finset.Subset.rfl, le_rfl⟩

/-- One-sided strategy-preference predicate for Avoider from position `(turn, A, E)`: Avoider is
restricted to `Combinatorics.legalMoves r (B \ (A ∪ E))` on Avoider's turns, while Enforcer remains
unrestricted and may claim any unclaimed vertex in `B \ (A ∪ E)`. -/
inductive AvoiderPrefersWinsFrom {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) :
    Bool → Finset X → Finset X → Prop where
  | terminal {turn A E} (hEmpty : B \ (A ∪ E) = ∅) (hSafe : ¬ Loses A) :
      AvoiderPrefersWinsFrom B r Loses turn A E
  | avoiderStep {A E} (m : X) (hm : m ∈ Combinatorics.legalMoves r (B \ (A ∪ E)))
      (hNext : AvoiderPrefersWinsFrom B r Loses false (insert m A) E) :
      AvoiderPrefersWinsFrom B r Loses true A E
  | enforcerStep {A E} (hne : (B \ (A ∪ E)).Nonempty)
      (hNext : ∀ e ∈ B \ (A ∪ E), AvoiderPrefersWinsFrom B r Loses true A (insert e E)) :
      AvoiderPrefersWinsFrom B r Loses false A E

/-- One-sided strategy-preference win predicate for Avoider from the empty initial board `(∅, ∅)`,
where only Avoider obeys the precedence relation `r` while Enforcer is unrestricted. -/
def AvoiderPrefersWins {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) (avoiderFirst : Bool) : Prop :=
  AvoiderPrefersWinsFrom B r Loses avoiderFirst ∅ ∅

/-- Definitional unfolding of `AvoiderPrefersWins`. -/
lemma avoiderPrefersWins_def {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) (avoiderFirst : Bool) :
    AvoiderPrefersWins B r Loses avoiderFirst ↔
      AvoiderPrefersWinsFrom B r Loses avoiderFirst ∅ ∅ := Iff.rfl

/-- One-sided strategy-preference predicate for Enforcer from position `(turn, A, E)`: Enforcer is
restricted to `Combinatorics.legalMoves r (B \ (A ∪ E))` on Enforcer's turns, while Avoider remains
unrestricted and may claim any unclaimed vertex in `B \ (A ∪ E)`. -/
inductive EnforcerPrefersWinsFrom {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) :
    Bool → Finset X → Finset X → Prop where
  | terminal {turn A E} (hEmpty : B \ (A ∪ E) = ∅) (hLose : Loses A) :
      EnforcerPrefersWinsFrom B r Loses turn A E
  | avoiderStep {A E} (hne : (B \ (A ∪ E)).Nonempty)
      (hNext : ∀ m ∈ B \ (A ∪ E), EnforcerPrefersWinsFrom B r Loses false (insert m A) E) :
      EnforcerPrefersWinsFrom B r Loses true A E
  | enforcerStep {A E} (e : X) (he : e ∈ Combinatorics.legalMoves r (B \ (A ∪ E)))
      (hNext : EnforcerPrefersWinsFrom B r Loses true A (insert e E)) :
      EnforcerPrefersWinsFrom B r Loses false A E

/-- One-sided strategy-preference win predicate for Enforcer from the empty initial board `(∅, ∅)`,
where only Enforcer obeys the precedence relation `r` while Avoider is unrestricted. -/
def EnforcerPrefersWins {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) (avoiderFirst : Bool) : Prop :=
  EnforcerPrefersWinsFrom B r Loses avoiderFirst ∅ ∅

/-- Definitional unfolding of `EnforcerPrefersWins`. -/
lemma enforcerPrefersWins_def {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) (avoiderFirst : Bool) :
    EnforcerPrefersWins B r Loses avoiderFirst ↔
      EnforcerPrefersWinsFrom B r Loses avoiderFirst ∅ ∅ := Iff.rfl

private lemma card_sdiff_insert_left_lt_pref {X : Type*} [DecidableEq X] {B A E : Finset X}
    {m : X} (hm : m ∈ B \ (A ∪ E)) :
    (B \ (insert m A ∪ E)).card < (B \ (A ∪ E)).card := by
  have hEq : B \ (insert m A ∪ E) = (B \ (A ∪ E)).erase m := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hEq]
  exact Finset.card_erase_lt_of_mem hm

private lemma card_sdiff_insert_right_lt_pref {X : Type*} [DecidableEq X] {B A E : Finset X}
    {e : X} (he : e ∈ B \ (A ∪ E)) :
    (B \ (A ∪ insert e E)).card < (B \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert e E), Finset.union_comm A E]
  exact card_sdiff_insert_left_lt_pref (by rwa [Finset.union_comm])

private lemma avoiderPrefersWinsFrom_imp_avoiderWinsFrom {X : Type*} [DecidableEq X]
    {B : Finset X} {r : X → X → Prop} [DecidableRel r] {Loses : Finset X → Prop}
    {turn : Bool} {A E : Finset X} (h : AvoiderPrefersWinsFrom B r Loses turn A E) :
    Combinatorics.AvoiderWinsFrom B Loses turn A E := by
  induction h with
  | terminal hEmpty hSafe => exact Combinatorics.AvoiderWinsFrom.terminal hEmpty hSafe
  | avoiderStep m hm _ ih =>
      exact Combinatorics.AvoiderWinsFrom.avoiderStep m (Combinatorics.legalMoves_subset r _ hm) ih
  | enforcerStep hne _ ih =>
      exact Combinatorics.AvoiderWinsFrom.enforcerStep hne fun e he ↦ ih e he

private lemma avoiderPrefersWinsFrom_imp_restrictedAvoiderWinsFrom {X : Type*} [DecidableEq X]
    {B : Finset X} {r : X → X → Prop} [DecidableRel r] {Loses : Finset X → Prop}
    {turn : Bool} {A E : Finset X} (h : AvoiderPrefersWinsFrom B r Loses turn A E) :
    Combinatorics.RestrictedAvoiderWinsFrom B r Loses turn A E := by
  induction h with
  | terminal hEmpty hSafe => exact Combinatorics.RestrictedAvoiderWinsFrom.terminal hEmpty hSafe
  | avoiderStep m hm _ ih => exact Combinatorics.RestrictedAvoiderWinsFrom.avoiderStep m hm ih
  | enforcerStep hne _ ih =>
      exact Combinatorics.RestrictedAvoiderWinsFrom.enforcerStep hne
        fun e he ↦ ih e (Combinatorics.legalMoves_subset r _ he)

private lemma enforcerPrefersWinsFrom_imp_enforcerWinsFrom {X : Type*} [DecidableEq X]
    {B : Finset X} {r : X → X → Prop} [DecidableRel r] {Loses : Finset X → Prop}
    {turn : Bool} {A E : Finset X} (h : EnforcerPrefersWinsFrom B r Loses turn A E) :
    Combinatorics.EnforcerWinsFrom B Loses turn A E := by
  induction h with
  | terminal hEmpty hLose => exact Combinatorics.EnforcerWinsFrom.terminal hEmpty hLose
  | avoiderStep hne _ ih =>
      exact Combinatorics.EnforcerWinsFrom.avoiderStep hne fun m hm ↦ ih m hm
  | enforcerStep e he _ ih =>
      exact Combinatorics.EnforcerWinsFrom.enforcerStep e
        (Combinatorics.legalMoves_subset r _ he) ih

private lemma avoiderWinsFrom_imp_avoiderPrefersWinsFrom {X : Type*} [DecidableEq X]
    (B : Finset X) {ℱ : Finset (Finset X × ℕ)} {a b : X} (hab : a ≠ b)
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) :
    ∀ k : ℕ, ∀ (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      Combinatorics.AvoiderWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) turn A E →
      AvoiderPrefersWinsFrom B (fun u v ↦ u = a ∧ v = b)
        (Combinatorics.SubsetAvoiderLoses ℱ) turn A E := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk hWin
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · exact AvoiderPrefersWinsFrom.terminal hEmpty
        ((Combinatorics.avoiderWinsFrom_terminal_iff hEmpty).mp hWin)
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      cases turn
      · rw [Combinatorics.avoiderWinsFrom_false_iff hne] at hWin
        exact AvoiderPrefersWinsFrom.enforcerStep hne fun e he ↦
          ih _ (hk ▸ card_sdiff_insert_right_lt_pref he) true A (insert e E) rfl (hWin e he)
      · rw [Combinatorics.avoiderWinsFrom_true_iff hne] at hWin
        obtain ⟨m, hm, hmNext⟩ := hWin
        by_cases hmb : m = b ∧ a ∈ B \ (A ∪ E)
        · obtain ⟨hmEq, ha⟩ := hmb
          have haLeg : a ∈ Combinatorics.legalMoves (fun u v ↦ u = a ∧ v = b) (B \ (A ∪ E)) :=
            (Combinatorics.mem_legalMoves_iff _ _ a).mpr ⟨ha, fun _ _ h ↦ hab h.2⟩
          have hb : b ∈ B \ (A ∪ E) := hmEq ▸ hm
          have hbNext : Combinatorics.AvoiderWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ)
              false (insert b A) E := hmEq ▸ hmNext
          exact AvoiderPrefersWinsFrom.avoiderStep a haLeg
            (ih _ (hk ▸ card_sdiff_insert_left_lt_pref ha) false (insert a A) E rfl
              (Combinatorics.avoiderWinsFrom_of_subsetVertexDominates hDom ha hb hbNext))
        · have hmLeg : m ∈ Combinatorics.legalMoves (fun u v ↦ u = a ∧ v = b) (B \ (A ∪ E)) :=
            (Combinatorics.mem_legalMoves_iff _ _ m).mpr
              ⟨hm, fun u hu h ↦ hmb ⟨h.2, h.1 ▸ hu⟩⟩
          exact AvoiderPrefersWinsFrom.avoiderStep m hmLeg
            (ih _ (hk ▸ card_sdiff_insert_left_lt_pref hm) false (insert m A) E rfl hmNext)

private lemma enforcerWinsFrom_imp_enforcerPrefersWinsFrom {X : Type*} [DecidableEq X]
    (B : Finset X) {ℱ : Finset (Finset X × ℕ)} {a b : X} (hab : a ≠ b)
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) :
    ∀ k : ℕ, ∀ (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      Combinatorics.EnforcerWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ) turn A E →
      EnforcerPrefersWinsFrom B (fun u v ↦ u = a ∧ v = b)
        (Combinatorics.SubsetAvoiderLoses ℱ) turn A E := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk hWin
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · exact EnforcerPrefersWinsFrom.terminal hEmpty
        ((Combinatorics.enforcerWinsFrom_terminal_iff hEmpty).mp hWin)
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      cases turn
      · rw [Combinatorics.enforcerWinsFrom_false_iff hne] at hWin
        obtain ⟨e, he, heNext⟩ := hWin
        by_cases heb : e = b ∧ a ∈ B \ (A ∪ E)
        · obtain ⟨heEq, ha⟩ := heb
          have haLeg : a ∈ Combinatorics.legalMoves (fun u v ↦ u = a ∧ v = b) (B \ (A ∪ E)) :=
            (Combinatorics.mem_legalMoves_iff _ _ a).mpr ⟨ha, fun _ _ h ↦ hab h.2⟩
          have hb : b ∈ B \ (A ∪ E) := heEq ▸ he
          have hbNext : Combinatorics.EnforcerWinsFrom B (Combinatorics.SubsetAvoiderLoses ℱ)
              true A (insert b E) := heEq ▸ heNext
          exact EnforcerPrefersWinsFrom.enforcerStep a haLeg
            (ih _ (hk ▸ card_sdiff_insert_right_lt_pref ha) true A (insert a E) rfl
              (Combinatorics.enforcerWinsFrom_of_subsetVertexDominates hDom ha hb hbNext))
        · have heLeg : e ∈ Combinatorics.legalMoves (fun u v ↦ u = a ∧ v = b) (B \ (A ∪ E)) :=
            (Combinatorics.mem_legalMoves_iff _ _ e).mpr
              ⟨he, fun u hu h ↦ heb ⟨h.2, h.1 ▸ hu⟩⟩
          exact EnforcerPrefersWinsFrom.enforcerStep e heLeg
            (ih _ (hk ▸ card_sdiff_insert_right_lt_pref he) true A (insert e E) rfl heNext)
      · rw [Combinatorics.enforcerWinsFrom_true_iff hne] at hWin
        exact EnforcerPrefersWinsFrom.avoiderStep hne fun m hm ↦
          ih _ (hk ▸ card_sdiff_insert_left_lt_pref hm) false (insert m A) E rfl (hWin m hm)

/-- **Faithful One-Sided Monotonicity Lemma — Avoider**: if `a ≠ b`
satisfy `SubsetVertexDominates ℱ a b`, then Avoider has a winning strategy that prefers `a` over
`b` against an unrestricted Enforcer iff Avoider has an unrestricted winning strategy. -/
theorem avoiderPrefersWins_iff_avoiderWins {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (hab : a ≠ b)
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) (avoiderFirst : Bool) :
    AvoiderPrefersWins B (fun u v ↦ u = a ∧ v = b)
        (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst ↔
      Combinatorics.AvoiderWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst :=
  ⟨avoiderPrefersWinsFrom_imp_avoiderWinsFrom,
    avoiderWinsFrom_imp_avoiderPrefersWinsFrom B hab hDom _ avoiderFirst ∅ ∅ rfl⟩

/-- **Faithful One-Sided Monotonicity Lemma — Enforcer**: if `a ≠ b`
satisfy `SubsetVertexDominates ℱ a b`, then Enforcer has a winning strategy that prefers `a` over
`b` against an unrestricted Avoider iff Enforcer has an unrestricted winning strategy. -/
theorem enforcerPrefersWins_iff_enforcerWins {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (hab : a ≠ b)
    (hDom : Combinatorics.SubsetVertexDominates ℱ a b) (avoiderFirst : Bool) :
    EnforcerPrefersWins B (fun u v ↦ u = a ∧ v = b)
        (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst ↔
      Combinatorics.EnforcerWins B (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst :=
  ⟨enforcerPrefersWinsFrom_imp_enforcerWinsFrom,
    enforcerWinsFrom_imp_enforcerPrefersWinsFrom B hab hDom _ avoiderFirst ∅ ∅ rfl⟩

end MonotonicityResults

/-! ### Section 2: Dominance-Direction Counterexamples -/

section SourceErrataCounterexamples

/-- **Counterexample to Literal Inclusion in Hypergraph Dominance**: for both `avoiderFirst =
true` (`n = 2`) and
`avoiderFirst = false` (`n = 3`), there exist valid Subset Avoider–Enforcer families `ℱ, 𝒢`
satisfying the reversed literal condition `∀ p ∈ ℱ, ∃ q ∈ 𝒢, q.1 ⊆ p.1 ∧ q.2 ≤ p.2` such that
Avoider wins `(univ, 𝒢)` yet loses `(univ, ℱ)`. -/
theorem counterexample_lem_GraphMonotonicity (avoiderFirst : Bool) :
    ∃ (n : ℕ) (ℱ 𝒢 : Finset (Finset (Fin n) × ℕ)),
      (∀ p ∈ ℱ ∪ 𝒢, 1 ≤ p.2 ∧ p.2 ≤ p.1.card) ∧
      (∀ p ∈ ℱ, ∃ q ∈ 𝒢, q.1 ⊆ p.1 ∧ q.2 ≤ p.2) ∧
      Combinatorics.AvoiderWins Finset.univ (Combinatorics.SubsetAvoiderLoses 𝒢) avoiderFirst ∧
      ¬ Combinatorics.AvoiderWins Finset.univ
          (Combinatorics.SubsetAvoiderLoses ℱ) avoiderFirst := by
  cases avoiderFirst
  · refine ⟨3, {(Finset.univ, 1)}, {({0}, 1)}, by decide, by decide, ?_, ?_⟩
    · refine Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e _ ↦ ?_
      fin_cases e
      · refine Combinatorics.AvoiderWinsFrom.avoiderStep 1 (by decide)
          (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_)
        have he2Eq : e2 = 2 := by fin_cases e2 <;> simp_all
        subst he2Eq
        exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · refine Combinatorics.AvoiderWinsFrom.avoiderStep 2 (by decide)
          (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_)
        have he2Eq : e2 = 0 := by fin_cases e2 <;> simp_all
        subst he2Eq
        exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · refine Combinatorics.AvoiderWinsFrom.avoiderStep 1 (by decide)
          (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_)
        have he2Eq : e2 = 0 := by fin_cases e2 <;> simp_all
        subst he2Eq
        exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · intro hWin
      rw [Combinatorics.avoiderWins_def,
        Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hWin
      have h0 := hWin 0 (by decide)
      rw [Combinatorics.avoiderWinsFrom_true_iff (by decide)] at h0
      obtain ⟨m, hm, hmNext⟩ := h0
      fin_cases m
      · simp at hm
      · rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hmNext
        have hTerm := hmNext 2 (by decide)
        exact (Combinatorics.avoiderWinsFrom_terminal_iff (by decide)).mp hTerm
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hmNext
        have hTerm := hmNext 1 (by decide)
        exact (Combinatorics.avoiderWinsFrom_terminal_iff (by decide)).mp hTerm
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
  · refine ⟨2, {(Finset.univ, 1)}, {({0}, 1)}, by decide, by decide, ?_, ?_⟩
    · refine Combinatorics.AvoiderWinsFrom.avoiderStep 1 (by decide)
        (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e he ↦ ?_)
      have heEq : e = 0 := by fin_cases e <;> simp_all
      subst heEq
      exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
        (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · intro hWin
      rw [Combinatorics.avoiderWins_def, Combinatorics.avoiderWinsFrom_true_iff (by decide)] at hWin
      obtain ⟨m, _, hmNext⟩ := hWin
      fin_cases m
      · rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hmNext
        have hTerm := hmNext 1 (by decide)
        exact (Combinatorics.avoiderWinsFrom_terminal_iff (by decide)).mp hTerm
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hmNext
        have hTerm := hmNext 0 (by decide)
        exact (Combinatorics.avoiderWinsFrom_terminal_iff (by decide)).mp hTerm
          (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)

/-- **Counterexample to Reversed Bijection-Induced Vertex Dominance**:
for `ℱ = {({0, 2, 3}, 2), ({1, 2}, 2)}` on `Fin 4`, the reversed bijection-induced dominance holds
between vertices `0` and `1`, yet Avoider wins after claiming `1`, loses after claiming `0`, wins
the unrestricted Avoider-first game, and loses both the one-sided (`AvoiderPrefersWins`) and
two-sided (`RestrictedAvoiderWins`) games preferring `0` over `1`. -/
theorem counterexample_lem_domintaion_bijection_reversed :
    ∃ (ℱ : Finset (Finset (Fin 4) × ℕ)),
      (∀ p ∈ ℱ, 1 ≤ p.2 ∧ p.2 ≤ p.1.card) ∧
      (∀ p ∈ Combinatorics.vertexLosingPairs ℱ 0,
        ∃ q ∈ Combinatorics.vertexLosingPairs ℱ 1,
          q.1 \ {0, 1} ⊆ p.1 \ {0, 1} ∧ q.2 ≤ p.2) ∧
      Combinatorics.AvoiderWinsFrom Finset.univ (Combinatorics.SubsetAvoiderLoses ℱ)
        false {1} ∅ ∧
      ¬ Combinatorics.AvoiderWinsFrom Finset.univ (Combinatorics.SubsetAvoiderLoses ℱ)
        false {0} ∅ ∧
      Combinatorics.AvoiderWins Finset.univ (Combinatorics.SubsetAvoiderLoses ℱ) true ∧
      ¬ AvoiderPrefersWins Finset.univ (fun u v : Fin 4 ↦ u = 0 ∧ v = 1)
        (Combinatorics.SubsetAvoiderLoses ℱ) true ∧
      ¬ Combinatorics.RestrictedAvoiderWins Finset.univ (fun u v : Fin 4 ↦ u = 0 ∧ v = 1)
        (Combinatorics.SubsetAvoiderLoses ℱ) true := by
  let ℱ : Finset (Finset (Fin 4) × ℕ) := {({0, 2, 3}, 2), ({1, 2}, 2)}
  have hWin1 : Combinatorics.AvoiderWinsFrom Finset.univ (Combinatorics.SubsetAvoiderLoses ℱ)
      false {1} ∅ := by
    refine Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e he ↦ ?_
    fin_cases e
    · refine Combinatorics.AvoiderWinsFrom.avoiderStep 3 (by decide)
        (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_)
      have he2Eq : e2 = 2 := by fin_cases e2 <;> simp_all
      subst he2Eq
      exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
        (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · simp at he
    · refine Combinatorics.AvoiderWinsFrom.avoiderStep 3 (by decide)
        (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_)
      have he2Eq : e2 = 0 := by fin_cases e2 <;> simp_all
      subst he2Eq
      exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
        (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · refine Combinatorics.AvoiderWinsFrom.avoiderStep 0 (by decide)
        (Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_)
      have he2Eq : e2 = 2 := by fin_cases e2 <;> simp_all
      subst he2Eq
      exact Combinatorics.AvoiderWinsFrom.terminal (by decide)
        (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
  have hLose0 : ¬ Combinatorics.AvoiderWinsFrom Finset.univ (Combinatorics.SubsetAvoiderLoses ℱ)
      false {0} ∅ := by
    intro hWin
    rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hWin
    have h1 := hWin 1 (by decide)
    rw [Combinatorics.avoiderWinsFrom_true_iff (by decide)] at h1
    obtain ⟨m, hm, hmNext⟩ := h1
    fin_cases m
    · simp at hm
    · simp at hm
    · rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hmNext
      exact (Combinatorics.avoiderWinsFrom_terminal_iff (by decide)).mp (hmNext 3 (by decide))
        (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · rw [Combinatorics.avoiderWinsFrom_false_iff (by decide)] at hmNext
      exact (Combinatorics.avoiderWinsFrom_terminal_iff (by decide)).mp (hmNext 2 (by decide))
        (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
  have hNotRestr : ¬ Combinatorics.RestrictedAvoiderWins Finset.univ
      (fun u v : Fin 4 ↦ u = 0 ∧ v = 1) (Combinatorics.SubsetAvoiderLoses ℱ) true := by
    intro hWin
    rw [Combinatorics.restrictedAvoiderWins_def,
      Combinatorics.restrictedAvoiderWinsFrom_true_iff (by decide)] at hWin
    obtain ⟨m, hm, hmNext⟩ := hWin
    fin_cases m
    · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hmNext
      have h1 := hmNext 1 (by decide)
      rw [Combinatorics.restrictedAvoiderWinsFrom_true_iff (by decide)] at h1
      obtain ⟨m2, hm2, hm2Next⟩ := h1
      fin_cases m2
      · simp [Combinatorics.legalMoves_def] at hm2
      · simp [Combinatorics.legalMoves_def] at hm2
      · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hm2Next
        exact (Combinatorics.restrictedAvoiderWinsFrom_terminal_iff (by decide)).mp
          (hm2Next 3 (by decide)) (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hm2Next
        exact (Combinatorics.restrictedAvoiderWinsFrom_terminal_iff (by decide)).mp
          (hm2Next 2 (by decide)) (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · exact absurd hm (by simp [Combinatorics.legalMoves_def])
    · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hmNext
      have h0 := hmNext 0 (by decide)
      rw [Combinatorics.restrictedAvoiderWinsFrom_true_iff (by decide)] at h0
      obtain ⟨m2, hm2, hm2Next⟩ := h0
      fin_cases m2
      · simp [Combinatorics.legalMoves_def] at hm2
      · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hm2Next
        exact (Combinatorics.restrictedAvoiderWinsFrom_terminal_iff (by decide)).mp
          (hm2Next 3 (by decide)) (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · simp [Combinatorics.legalMoves_def] at hm2
      · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hm2Next
        exact (Combinatorics.restrictedAvoiderWinsFrom_terminal_iff (by decide)).mp
          (hm2Next 1 (by decide)) (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
    · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hmNext
      have h2 := hmNext 2 (by decide)
      rw [Combinatorics.restrictedAvoiderWinsFrom_true_iff (by decide)] at h2
      obtain ⟨m2, hm2, hm2Next⟩ := h2
      fin_cases m2
      · rw [Combinatorics.restrictedAvoiderWinsFrom_false_iff (by decide)] at hm2Next
        exact (Combinatorics.restrictedAvoiderWinsFrom_terminal_iff (by decide)).mp
          (hm2Next 1 (by decide)) (by rw [Combinatorics.subsetAvoiderLoses_iff]; decide)
      · exact absurd hm2 (by decide)
      · simp [Combinatorics.legalMoves_def] at hm2
      · simp [Combinatorics.legalMoves_def] at hm2
  refine ⟨ℱ, by decide, by decide, hWin1, hLose0,
    Combinatorics.AvoiderWinsFrom.avoiderStep 1 (by decide) hWin1,
    fun hPref ↦ hNotRestr (avoiderPrefersWinsFrom_imp_restrictedAvoiderWinsFrom hPref),
    hNotRestr⟩

end SourceErrataCounterexamples

/-! ### Section 3: Same-Box Response Lemma -/

section BoxResponseLemma

/-- A board position `(A, E)` on `Fin (4 * n)` has *balanced boxes* if Avoider and Enforcer have
claimed the same number of vertices inside every variable box `boxFinset k`. -/
def BalancedBoxes {n : ℕ} (A E : Finset (Fin (4 * n))) : Prop :=
  ∀ k : Fin n, (A ∩ boxFinset k).card = (E ∩ boxFinset k).card

/-- Definitional unfolding of `BalancedBoxes`. -/
lemma balancedBoxes_def {n : ℕ} (A E : Finset (Fin (4 * n))) :
    BalancedBoxes A E ↔ ∀ k : Fin n, (A ∩ boxFinset k).card = (E ∩ boxFinset k).card := Iff.rfl

/-- The empty initial position `(∅, ∅)` has balanced boxes. -/
lemma balancedBoxes_empty (n : ℕ) : BalancedBoxes (∅ : Finset (Fin (4 * n))) ∅ := by
  intro k; simp

private lemma insert_inter_of_mem {α : Type*} [DecidableEq α] {x : α} {S T : Finset α}
    (hx : x ∈ T) : insert x S ∩ T = insert x (S ∩ T) := by
  ext y; simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun hyS ↦ Or.inr ⟨hyS, h2⟩),
    fun h ↦ h.elim (fun hyx ↦ ⟨Or.inl hyx, hyx ▸ hx⟩) (fun ⟨hyS, hyT⟩ ↦ ⟨Or.inr hyS, hyT⟩)⟩

/-- Claiming `e` in box `i` and `m` in the same box `i` preserves `BalancedBoxes`. -/
lemma BalancedBoxes.insert_same_box {n : ℕ} {A E : Finset (Fin (4 * n))}
    (hBal : BalancedBoxes A E) {e m : Fin (4 * n)} (he : e ∉ A ∪ E)
    (hm : m ∉ A ∪ insert e E) (hBox : boxOf m = boxOf e) :
    BalancedBoxes (insert m A) (insert e E) := by
  intro k
  have heE : e ∉ E := fun h ↦ he (Finset.mem_union_right A h)
  have hmA : m ∉ A := fun h ↦ hm (Finset.mem_union_left _ h)
  by_cases hk : boxOf e = k
  · have hmMem : m ∈ boxFinset k := (mem_boxFinset_iff k m).mpr (hBox.trans hk)
    have heMem : e ∈ boxFinset k := (mem_boxFinset_iff k e).mpr hk
    rw [insert_inter_of_mem hmMem, insert_inter_of_mem heMem,
      Finset.card_insert_of_notMem (fun h ↦ hmA (Finset.mem_inter.mp h).1),
      Finset.card_insert_of_notMem (fun h ↦ heE (Finset.mem_inter.mp h).1), hBal k]
  · have hmNot : m ∉ boxFinset k := fun h ↦ hk (hBox.symm.trans ((mem_boxFinset_iff k m).mp h))
    have heNot : e ∉ boxFinset k := fun h ↦ hk ((mem_boxFinset_iff k e).mp h)
    have hA : insert m A ∩ boxFinset k = A ∩ boxFinset k := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ hmNot (hEq ▸ hxk)), hxk⟩,
        fun ⟨hx, hxk⟩ ↦ ⟨Or.inr hx, hxk⟩⟩
    have hE : insert e E ∩ boxFinset k = E ∩ boxFinset k := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun hEq ↦ heNot (hEq ▸ hxk)), hxk⟩,
        fun ⟨hx, hxk⟩ ↦ ⟨Or.inr hx, hxk⟩⟩
    rw [hA, hE, hBal k]

private lemma card_sdiff_insert_left_lt_box {X : Type*} [DecidableEq X] {B A E : Finset X}
    {m : X} (hm : m ∈ B \ (A ∪ E)) :
    (B \ (insert m A ∪ E)).card < (B \ (A ∪ E)).card := by
  have hEq : B \ (insert m A ∪ E) = (B \ (A ∪ E)).erase m := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hEq]
  exact Finset.card_erase_lt_of_mem hm

private lemma card_sdiff_insert_right_lt_box {X : Type*} [DecidableEq X] {B A E : Finset X}
    {e : X} (he : e ∈ B \ (A ∪ E)) :
    (B \ (A ∪ insert e E)).card < (B \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert e E), Finset.union_comm A E]
  exact card_sdiff_insert_left_lt_box (by rwa [Finset.union_comm])

private lemma card_eq_sum_boxFinset {n : ℕ} (S : Finset (Fin (4 * n))) :
    S.card = ∑ k : Fin n, (S ∩ boxFinset k).card := by
  have hPart : S = (Finset.univ : Finset (Fin n)).biUnion fun k ↦ S ∩ boxFinset k := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, mem_boxFinset_iff]
    exact ⟨fun hx ↦ ⟨boxOf x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  conv_lhs => rw [hPart]
  refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
  exact Finset.disjoint_left.mpr fun x hxi hxj ↦
    Finset.disjoint_left.mp (pairwise_disjoint_boxFinset hij)
      (Finset.mem_inter.mp hxi).2 (Finset.mem_inter.mp hxj).2

private lemma card_sdiff_insert_box {n : ℕ} {A E : Finset (Fin (4 * n))} (i : Fin n)
    {x : Fin (4 * n)} (hxU : x ∈ Finset.univ \ (A ∪ E)) :
    (boxFinset i \ (insert x A ∪ E)).card =
      if x ∈ boxFinset i then (boxFinset i \ (A ∪ E)).card - 1
      else (boxFinset i \ (A ∪ E)).card := by
  have hxNot : x ∉ A ∪ E := (Finset.mem_sdiff.mp hxU).2
  split_ifs with hxi
  · have hEq : boxFinset i \ (insert x A ∪ E) = (boxFinset i \ (A ∪ E)).erase x := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hxi, hxNot⟩)]
  · congr 1
    ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
    exact ⟨fun ⟨hyi, hyNot⟩ ↦ ⟨hyi, fun h ↦ hyNot (h.elim (fun hA ↦ Or.inl (Or.inr hA)) Or.inr)⟩,
      fun ⟨hyi, hyNot⟩ ↦ ⟨hyi, fun h ↦ hyNot (h.elim
        (fun hA ↦ hA.elim (fun hEq ↦ absurd (hEq ▸ hyi) hxi) Or.inl) Or.inr)⟩⟩

private lemma card_sdiff_insert_right_box {n : ℕ} {A E : Finset (Fin (4 * n))} (i : Fin n)
    {x : Fin (4 * n)} (hxU : x ∈ Finset.univ \ (A ∪ E)) :
    (boxFinset i \ (A ∪ insert x E)).card =
      if x ∈ boxFinset i then (boxFinset i \ (A ∪ E)).card - 1
      else (boxFinset i \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert x E), Finset.union_comm A E]
  exact card_sdiff_insert_box i (by rwa [Finset.union_comm])

private lemma card_inter_insert_box {n : ℕ} (S : Finset (Fin (4 * n))) (i : Fin n)
    {x : Fin (4 * n)} (hxNot : x ∉ S) (hxi : x ∈ boxFinset i) :
    (insert x S ∩ boxFinset i).card = (S ∩ boxFinset i).card + 1 := by
  rw [insert_inter_of_mem hxi,
    Finset.card_insert_of_notMem (fun h ↦ hxNot (Finset.mem_inter.mp h).1)]

private lemma exists_legalMove_in_box {n : ℕ} {A E : Finset (Fin (4 * n))} {i : Fin n}
    (hne : (boxFinset i \ (A ∪ E)).Nonempty) :
    ∃ e ∈ Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ E)), e ∈ boxFinset i := by
  obtain ⟨e, he⟩ := Combinatorics.nonempty_legalMoves_of_nonempty (boxPrec n)
    (instIrreflBoxPrec n) (instIsTransBoxPrec n) hne
  rw [Combinatorics.mem_legalMoves_iff, Finset.mem_sdiff] at he
  obtain ⟨⟨hei, heNot⟩, heMin⟩ := he
  refine ⟨e, (Combinatorics.mem_legalMoves_iff (boxPrec n) _ e).mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heNot⟩, fun u hu hPrec ↦ ?_⟩, hei⟩
  have huBox : u ∈ boxFinset i :=
    (mem_boxFinset_iff i u).mpr (hPrec.1.trans ((mem_boxFinset_iff i e).mp hei))
  exact heMin u (Finset.mem_sdiff.mpr ⟨huBox, (Finset.mem_sdiff.mp hu).2⟩) hPrec

private lemma exists_box_three_of_terminal_enforcer_three {n : ℕ}
    {A E : Finset (Fin (4 * n))} (hEmpty : Finset.univ \ (A ∪ E) = ∅)
    (hDisj : Disjoint A E) (hCardEq : A.card = E.card) (i : Fin n)
    (hE3 : 3 ≤ (E ∩ boxFinset i).card) :
    ∃ k : Fin n, 3 ≤ (A ∩ boxFinset k).card := by
  have hUnionUniv : A ∪ E = Finset.univ :=
    Finset.eq_univ_of_forall fun x ↦ by
      by_contra hx
      have : x ∈ Finset.univ \ (A ∪ E) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hEmpty] at this
      exact Finset.notMem_empty x this
  have hTot : A.card + E.card = 4 * n := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnionUniv, Finset.card_univ, Fintype.card_fin]
  have hACard : A.card = 2 * n := by omega
  have hBoxUnion : (A ∩ boxFinset i) ∪ (E ∩ boxFinset i) = boxFinset i := by
    rw [← Finset.union_inter_distrib_right, hUnionUniv, Finset.univ_inter]
  have hBoxDisj : Disjoint (A ∩ boxFinset i) (E ∩ boxFinset i) :=
    hDisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hBoxSum : (A ∩ boxFinset i).card + (E ∩ boxFinset i).card = 4 := by
    rw [← Finset.card_union_of_disjoint hBoxDisj, hBoxUnion, card_boxFinset]
  have hAiLe : (A ∩ boxFinset i).card ≤ 1 := by omega
  by_contra hAllLe
  push Not at hAllLe
  have hSumLe : ∑ k : Fin n, (A ∩ boxFinset k).card < ∑ _k : Fin n, 2 := by
    refine Finset.sum_lt_sum (fun k _ ↦ by have := hAllLe k; omega) ⟨i, Finset.mem_univ i, ?_⟩
    omega
  rw [← card_eq_sum_boxFinset, hACard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hSumLe
  omega

private lemma restrictedEnforcerWinsFrom_of_box_quota {n : ℕ}
    {Loses : Finset (Fin (4 * n)) → Prop}
    (hBox : ∀ (k : Fin n) (A : Finset (Fin (4 * n))), 3 ≤ (A ∩ boxFinset k).card → Loses A)
    (i : Fin n) :
    ∀ (rem : ℕ) (turn : Bool) (A E : Finset (Fin (4 * n))),
      (Finset.univ \ (A ∪ E)).card = rem →
      Disjoint A E →
      (if turn then E.card = A.card + 1 else A.card = E.card) →
      3 ≤ (E ∩ boxFinset i).card +
        (if turn then (boxFinset i \ (A ∪ E)).card / 2
         else ((boxFinset i \ (A ∪ E)).card + 1) / 2) →
      Combinatorics.RestrictedEnforcerWinsFrom Finset.univ (boxPrec n) Loses turn A E := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro turn A E hRem hDisj hBal hQuota
    by_cases hEmpty : Finset.univ \ (A ∪ E) = ∅
    · have hUi0 : (boxFinset i \ (A ∪ E)).card = 0 := by
        have hSub : boxFinset i \ (A ∪ E) ⊆ Finset.univ \ (A ∪ E) :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
        rw [hEmpty, Finset.subset_empty] at hSub
        rw [hSub, Finset.card_empty]
      have hTurnFalse : turn = false := by
        cases turn
        · rfl
        · have hUnion : A ∪ E = Finset.univ := Finset.eq_univ_of_forall fun x ↦ by
            by_contra hx
            exact Finset.notMem_empty x (hEmpty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
          have hTot : A.card + E.card = 4 * n := by
            rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ, Fintype.card_fin]
          simp only [↓reduceIte] at hBal
          omega
      subst hTurnFalse
      simp only [Bool.false_eq_true, ↓reduceIte, hUi0] at hBal hQuota
      obtain ⟨k, hk⟩ := exists_box_three_of_terminal_enforcer_three hEmpty hDisj hBal i (by omega)
      exact Combinatorics.RestrictedEnforcerWinsFrom.terminal hEmpty (hBox k A hk)
    · have hne : (Finset.univ \ (A ∪ E)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      cases turn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBal hQuota
        by_cases hBoxNe : (boxFinset i \ (A ∪ E)).Nonempty
        · obtain ⟨e, heLeg, hei⟩ := exists_legalMove_in_box hBoxNe
          have heU := Combinatorics.legalMoves_subset (boxPrec n) _ heLeg
          have heNot : e ∉ A ∪ E := (Finset.mem_sdiff.mp heU).2
          have heNotA : e ∉ A := fun h ↦ heNot (Finset.mem_union_left E h)
          have heNotE : e ∉ E := fun h ↦ heNot (Finset.mem_union_right A h)
          refine Combinatorics.RestrictedEnforcerWinsFrom.enforcerStep e heLeg
            (ih _ (hRem ▸ card_sdiff_insert_right_lt_box heU) true A (insert e E) rfl
              (Finset.disjoint_insert_right.mpr ⟨heNotA, hDisj⟩) ?_ ?_)
          · simp only [↓reduceIte]
            rw [Finset.card_insert_of_notMem heNotE]
            omega
          · simp only [↓reduceIte]
            rw [card_inter_insert_box E i heNotE hei, card_sdiff_insert_right_box i heU]
            split_ifs
            have hPos : 1 ≤ (boxFinset i \ (A ∪ E)).card := Finset.card_pos.mpr hBoxNe
            omega
        · obtain ⟨e, heLeg⟩ := Combinatorics.nonempty_legalMoves_of_nonempty (boxPrec n)
            (instIrreflBoxPrec n) (instIsTransBoxPrec n) hne
          have heU := Combinatorics.legalMoves_subset (boxPrec n) _ heLeg
          have heNot : e ∉ A ∪ E := (Finset.mem_sdiff.mp heU).2
          have heNotA : e ∉ A := fun h ↦ heNot (Finset.mem_union_left E h)
          have heNotE : e ∉ E := fun h ↦ heNot (Finset.mem_union_right A h)
          have hBoxEmpty : boxFinset i \ (A ∪ E) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hBoxNe
          have hUi0 : (boxFinset i \ (A ∪ E)).card = 0 := by rw [hBoxEmpty, Finset.card_empty]
          have heiNot : e ∉ boxFinset i := fun hei ↦ by
            have : e ∈ boxFinset i \ (A ∪ E) := Finset.mem_sdiff.mpr ⟨hei, heNot⟩
            rw [hBoxEmpty] at this; exact Finset.notMem_empty e this
          refine Combinatorics.RestrictedEnforcerWinsFrom.enforcerStep e heLeg
            (ih _ (hRem ▸ card_sdiff_insert_right_lt_box heU) true A (insert e E) rfl
              (Finset.disjoint_insert_right.mpr ⟨heNotA, hDisj⟩) ?_ ?_)
          · simp only [↓reduceIte]
            rw [Finset.card_insert_of_notMem heNotE]
            omega
          · simp only [↓reduceIte]
            have hMono : (E ∩ boxFinset i).card ≤ (insert e E ∩ boxFinset i).card :=
              Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert e E))
            rw [hUi0] at hQuota
            omega
      · simp only [↓reduceIte] at hBal hQuota
        refine Combinatorics.RestrictedEnforcerWinsFrom.avoiderStep hne fun m hmLeg ↦ ?_
        have hmU := Combinatorics.legalMoves_subset (boxPrec n) _ hmLeg
        have hmNot : m ∉ A ∪ E := (Finset.mem_sdiff.mp hmU).2
        have hmNotA : m ∉ A := fun h ↦ hmNot (Finset.mem_union_left E h)
        have hmNotE : m ∉ E := fun h ↦ hmNot (Finset.mem_union_right A h)
        refine ih _ (hRem ▸ card_sdiff_insert_left_lt_box hmU) false (insert m A) E rfl
          (Finset.disjoint_insert_left.mpr ⟨hmNotE, hDisj⟩) ?_ ?_
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_insert_of_notMem hmNotA]
          omega
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [card_sdiff_insert_box i hmU]
          split_ifs with hmi
          · have hPos : 1 ≤ (boxFinset i \ (A ∪ E)).card :=
              Finset.card_pos.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hmi, hmNot⟩⟩
            omega
          · omega

/-- **Same-Box Response Lemma (`\label{lem:box}`, Restricted Game)**: in a balanced position
`(A, E)` of the `boxPrec`-restricted game where every box triple is losing, whenever Enforcer
plays a legal vertex `e`, any winning Avoider response `m` must belong to the same box
(`boxOf m = boxOf e`). -/
theorem enforcer_in_box_forces_restricted_avoider_same_box {n : ℕ}
    {Loses : Finset (Fin (4 * n)) → Prop}
    (hBox : ∀ (k : Fin n) (A : Finset (Fin (4 * n))), 3 ≤ (A ∩ boxFinset k).card → Loses A)
    {A E : Finset (Fin (4 * n))} (hDisj : Disjoint A E) (hBal : BalancedBoxes A E)
    {e : Fin (4 * n)} (he : e ∈ Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ E)))
    {m : Fin (4 * n)}
    (hm : m ∈ Combinatorics.legalMoves (boxPrec n) (Finset.univ \ (A ∪ insert e E)))
    (hWin : Combinatorics.RestrictedAvoiderWinsFrom Finset.univ (boxPrec n) Loses false
      (insert m A) (insert e E)) :
    boxOf m = boxOf e := by
  by_contra hNe
  set i : Fin n := boxOf e
  have hBalI : (A ∩ boxFinset i).card = (E ∩ boxFinset i).card := hBal i
  have heU := Combinatorics.legalMoves_subset (boxPrec n) _ he
  have hmU := Combinatorics.legalMoves_subset (boxPrec n) _ hm
  have heNot : e ∉ A ∪ E := (Finset.mem_sdiff.mp heU).2
  have heNotA : e ∉ A := fun h ↦ heNot (Finset.mem_union_left E h)
  have heNotE : e ∉ E := fun h ↦ heNot (Finset.mem_union_right A h)
  have hmNot : m ∉ A ∪ insert e E := (Finset.mem_sdiff.mp hmU).2
  have hmNotA : m ∉ A := fun h ↦ hmNot (Finset.mem_union_left _ h)
  have hmNotE : m ∉ insert e E := fun h ↦ hmNot (Finset.mem_union_right A h)
  have hei : e ∈ boxFinset i := (mem_boxFinset_iff i e).mpr rfl
  have hmi : m ∉ boxFinset i := fun h ↦ hNe ((mem_boxFinset_iff i m).mp h)
  have hACardEq : A.card = E.card := by
    rw [card_eq_sum_boxFinset A, card_eq_sum_boxFinset E]
    exact Finset.sum_congr rfl fun k _ ↦ hBal k
  have hBoxDecomp :
      ((A ∪ E) ∩ boxFinset i).card + (boxFinset i \ (A ∪ E)).card = 4 := by
    have hUnion : (boxFinset i \ (A ∪ E)) ∪ (boxFinset i ∩ (A ∪ E)) = boxFinset i :=
      Finset.sdiff_union_inter (boxFinset i) (A ∪ E)
    have hDisjBox : Disjoint (boxFinset i \ (A ∪ E)) (boxFinset i ∩ (A ∪ E)) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    rw [Finset.inter_comm (A ∪ E), add_comm, ← Finset.card_union_of_disjoint hDisjBox, hUnion,
      card_boxFinset]
  have hClaimedDecomp :
      ((A ∪ E) ∩ boxFinset i).card = (A ∩ boxFinset i).card + (E ∩ boxFinset i).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_of_disjoint
      (hDisj.mono Finset.inter_subset_left Finset.inter_subset_left)
  have hQuota :
      3 ≤ (insert e E ∩ boxFinset i).card +
        ((boxFinset i \ (insert m A ∪ insert e E)).card + 1) / 2 := by
    rw [card_inter_insert_box E i heNotE hei,
      card_sdiff_insert_box i hmU, card_sdiff_insert_right_box i heU]
    split_ifs
    omega
  have hEnfWin := restrictedEnforcerWinsFrom_of_box_quota hBox i _ false (insert m A) (insert e E)
    rfl (Finset.disjoint_insert_left.mpr ⟨hmNotE, Finset.disjoint_insert_right.mpr ⟨heNotA, hDisj⟩⟩)
    (by simp [Finset.card_insert_of_notMem hmNotA, Finset.card_insert_of_notMem heNotE, hACardEq])
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hQuota)
  exact (Combinatorics.restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom Finset.univ
    (boxPrec n) (instIrreflBoxPrec n) (instIsTransBoxPrec n) Loses false
    (insert m A) (insert e E)).mp hEnfWin hWin

/-- **Same-Box Response Lemma (`\label{lem:box}`, Unrestricted Game)**: in a balanced position
`(A, E)` of the unrestricted game on `constructionSubsetFamily Φ`, whenever Enforcer claims `e`,
any winning Avoider response `m` must belong to the same box (`boxOf m = boxOf e`). -/
theorem enforcer_in_box_forces_avoider_same_box (Φ : Computability.ThreeSATInstance)
    {A E : Finset (Fin (4 * Φ.numVars))} (hDisj : Disjoint A E) (hBal : BalancedBoxes A E)
    {e : Fin (4 * Φ.numVars)} (he : e ∈ Finset.univ \ (A ∪ E))
    {m : Fin (4 * Φ.numVars)} (hm : m ∈ Finset.univ \ (A ∪ insert e E))
    (hWin : Combinatorics.AvoiderWinsFrom Finset.univ
      (Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)) false
      (insert m A) (insert e E)) :
    boxOf m = boxOf e := by
  by_contra hNe
  set i : Fin Φ.numVars := boxOf e
  have hBalI : (A ∩ boxFinset i).card = (E ∩ boxFinset i).card := hBal i
  have hBox : ∀ (k : Fin Φ.numVars) (S : Finset (Fin (4 * Φ.numVars))),
      3 ≤ (S ∩ boxFinset k).card →
        Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ) S := fun k S hk ↦
    (Combinatorics.subsetAvoiderLoses_iff _ S).mpr
      ⟨(boxFinset k, 3), (mem_constructionSubsetFamily_iff Φ _).mpr (Or.inl ⟨k, rfl⟩), hk⟩
  have hRestrWin : Combinatorics.RestrictedAvoiderWinsFrom Finset.univ (boxPrec Φ.numVars)
      (Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)) false
      (insert m A) (insert e E) :=
    (Combinatorics.restrictedAvoiderWinsFrom_iff_avoiderWinsFrom Finset.univ (boxPrec Φ.numVars)
      (instIrreflBoxPrec Φ.numVars) (instIsTransBoxPrec Φ.numVars)
      (fun _ _ h ↦ subsetVertexDominates_of_boxPrec Φ h) false (insert m A) (insert e E)).mpr hWin
  have heNot : e ∉ A ∪ E := (Finset.mem_sdiff.mp he).2
  have heNotA : e ∉ A := fun h ↦ heNot (Finset.mem_union_left E h)
  have heNotE : e ∉ E := fun h ↦ heNot (Finset.mem_union_right A h)
  have hmNot : m ∉ A ∪ insert e E := (Finset.mem_sdiff.mp hm).2
  have hmNotA : m ∉ A := fun h ↦ hmNot (Finset.mem_union_left _ h)
  have hmNotE : m ∉ insert e E := fun h ↦ hmNot (Finset.mem_union_right A h)
  have hei : e ∈ boxFinset i := (mem_boxFinset_iff i e).mpr rfl
  have hmi : m ∉ boxFinset i := fun h ↦ hNe ((mem_boxFinset_iff i m).mp h)
  have hACardEq : A.card = E.card := by
    rw [card_eq_sum_boxFinset A, card_eq_sum_boxFinset E]
    exact Finset.sum_congr rfl fun k _ ↦ hBal k
  have hBoxDecomp :
      ((A ∪ E) ∩ boxFinset i).card + (boxFinset i \ (A ∪ E)).card = 4 := by
    have hUnion : (boxFinset i \ (A ∪ E)) ∪ (boxFinset i ∩ (A ∪ E)) = boxFinset i :=
      Finset.sdiff_union_inter (boxFinset i) (A ∪ E)
    have hDisjBox : Disjoint (boxFinset i \ (A ∪ E)) (boxFinset i ∩ (A ∪ E)) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    rw [Finset.inter_comm (A ∪ E), add_comm, ← Finset.card_union_of_disjoint hDisjBox, hUnion,
      card_boxFinset]
  have hClaimedDecomp :
      ((A ∪ E) ∩ boxFinset i).card = (A ∩ boxFinset i).card + (E ∩ boxFinset i).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_of_disjoint
      (hDisj.mono Finset.inter_subset_left Finset.inter_subset_left)
  have hQuota :
      3 ≤ (insert e E ∩ boxFinset i).card +
        ((boxFinset i \ (insert m A ∪ insert e E)).card + 1) / 2 := by
    rw [card_inter_insert_box E i heNotE hei,
      card_sdiff_insert_box i hm, card_sdiff_insert_right_box i he]
    split_ifs
    omega
  have hEnfWin := restrictedEnforcerWinsFrom_of_box_quota hBox i _ false (insert m A) (insert e E)
    rfl (Finset.disjoint_insert_left.mpr ⟨hmNotE, Finset.disjoint_insert_right.mpr ⟨heNotA, hDisj⟩⟩)
    (by simp [Finset.card_insert_of_notMem hmNotA, Finset.card_insert_of_notMem heNotE, hACardEq])
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hQuota)
  exact (Combinatorics.restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom Finset.univ
    (boxPrec Φ.numVars) (instIrreflBoxPrec Φ.numVars) (instIsTransBoxPrec Φ.numVars)
    (Combinatorics.SubsetAvoiderLoses (constructionSubsetFamily Φ)) false
    (insert m A) (insert e E)).mp hEnfWin hRestrWin

/-- **Same-Box Response Lemma (`\label{lem:box}`, Strict Reduction Game)**: in a balanced position
`(A, E)` of the strict Avoider–Enforcer game `threeSATToAvoiderEnforcer Φ`, whenever Enforcer
claims `e`, any winning Avoider response `m` must belong to the same box (`boxOf m = boxOf e`). -/
theorem enforcer_in_box_forces_strict_avoider_same_box (Φ : Computability.ThreeSATInstance)
    {A E : Finset (Fin (4 * Φ.numVars))} (hDisj : Disjoint A E) (hBal : BalancedBoxes A E)
    {e : Fin (4 * Φ.numVars)} (he : e ∈ Finset.univ \ (A ∪ E))
    {m : Fin (4 * Φ.numVars)} (hm : m ∈ Finset.univ \ (A ∪ insert e E))
    (hWin : Combinatorics.AvoiderWinsFrom Finset.univ
      (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets))
      false (insert m A) (insert e E)) :
    boxOf m = boxOf e :=
  enforcer_in_box_forces_avoider_same_box Φ hDisj hBal he hm
    (hWin.anti_loses fun S ↦ (subsetAvoiderLoses_constructionSubsetFamily_iff Φ S).mp)

/-- Non-vacuity witness for `enforcer_in_box_forces_strict_avoider_same_box`: there exists a
non-trivial 3-SAT instance `Φ` (`1 ≤ Φ.numVars`, `1 ≤ Φ.clauses.length`) together with a balanced
position `(A, E)` and moves `e, m` satisfying all hypotheses of the strict same-box response
lemma. -/
theorem exists_witness_enforcer_in_box_forces_strict_avoider_same_box :
    ∃ (Φ : Computability.ThreeSATInstance) (A E : Finset (Fin (4 * Φ.numVars)))
      (e m : Fin (4 * Φ.numVars)),
      1 ≤ Φ.numVars ∧ 1 ≤ Φ.clauses.length ∧
      Disjoint A E ∧ BalancedBoxes A E ∧
      e ∈ Finset.univ \ (A ∪ E) ∧ m ∈ Finset.univ \ (A ∪ insert e E) ∧
      Combinatorics.AvoiderWinsFrom Finset.univ
        (Combinatorics.StrictAvoiderLoses (Set.range (threeSATToAvoiderEnforcer Φ).sets))
        false (insert m A) (insert e E) := by
  let Φ : Computability.ThreeSATInstance := ⟨1, [((0, true), (0, true), (0, true))]⟩
  refine ⟨Φ, ∅, ∅, boxVertex 0 0, boxVertex 0 1, le_rfl, le_rfl, Finset.disjoint_empty_left ∅,
    balancedBoxes_empty 1, by decide, by decide, ?_⟩
  refine Combinatorics.AvoiderWinsFrom.anti_loses
    (fun S ↦ (subsetAvoiderLoses_constructionSubsetFamily_iff Φ S).mpr) ?_
  refine Combinatorics.AvoiderWinsFrom.enforcerStep (by decide) fun e2 he2 ↦ ?_
  fin_cases e2
  · exact absurd he2 (by decide)
  · exact absurd he2 (by decide)
  · refine Combinatorics.AvoiderWinsFrom.avoiderStep (boxVertex 0 3) (by decide)
      (Combinatorics.AvoiderWinsFrom.terminal (by decide) ?_)
    intro hLose
    rw [Combinatorics.subsetAvoiderLoses_iff] at hLose
    obtain ⟨p, hp, hCard⟩ := hLose
    rw [mem_constructionSubsetFamily_iff] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨c, hc, rfl⟩
    · fin_cases i
      exact absurd hCard (by decide)
    · have hcEq : c = ((0, true), (0, true), (0, true)) := by simpa [Φ] using hc
      subst hcEq
      exact absurd hCard (by decide)
  · refine Combinatorics.AvoiderWinsFrom.avoiderStep (boxVertex 0 2) (by decide)
      (Combinatorics.AvoiderWinsFrom.terminal (by decide) ?_)
    intro hLose
    rw [Combinatorics.subsetAvoiderLoses_iff] at hLose
    obtain ⟨p, hp, hCard⟩ := hLose
    rw [mem_constructionSubsetFamily_iff] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨c, hc, rfl⟩
    · fin_cases i
      exact absurd hCard (by decide)
    · have hcEq : c = ((0, true), (0, true), (0, true)) := by simpa [Φ] using hc
      subst hcEq
      exact absurd hCard (by decide)

end BoxResponseLemma

end Papers.arxiv_2208_06687
