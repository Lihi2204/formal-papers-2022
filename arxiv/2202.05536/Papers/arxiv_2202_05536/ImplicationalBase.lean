module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lhouari Nourine, Simon Vilmin,
   "Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
   elements", arXiv:2202.05536, https://arxiv.org/abs/2202.05536, DOI:
   https://doi.org/10.1016/j.tcs.2023.114030. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05536.ClosureSystem

/-!
# Implicational Bases, Forward Chaining, and Acyclicity

This module formalizes implicational bases, forward-chaining closure computation, canonical bases,
restricted and bipartite sub-bases, loop-freeness, acyclicity, acyclic convex geometries, and the
introductory cyclic implicational base example of Lhouari Nourine and Simon Vilmin,
*"Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, staged
in `arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Implicational bases, forward chaining, and canonical bases**:
  `Implication`, `GenImplication`, `GenImplication.unitExpand`, `GenImplication.toBase`,
  `ImplicationalBase`, `ImplicationalBase.IsStandardBase`, `ImplicationalBase.IsLoopFree`,
  `ImplicationalBase.empty_rules_of_card_le_one`, `ImplicationalBase.Satisfies`,
  `ImplicationalBase.satisfies_unitExpand_iff`, `ImplicationalBase.closureSystem`,
  `ImplicationalBase.IsStandardBase.empty_mem_closureSystem`,
  `ImplicationalBase.isStandardBase_iff_empty_mem_closureSystem`, `ImplicationalBase.forwardStep`,
  `ImplicationalBase.forwardChain`, `ImplicationalBase.forwardChain_eq_closure`,
  `ImplicationalBase.Equiv`, `ClosureSystem.HoldsIn`, `ClosureSystem.holdsIn_iff_mem_closure`,
  `ClosureSystem.canonicalBase`, `ClosureSystem.closureSystem_canonicalBase`,
  `ClosureSystem.isStandardBase_canonicalBase`, and `ClosureSystem.isLoopFree_canonicalBase`.
- **Sub-bases, acyclicity, and introductory example**:
  `ImplicationalBase.restrict`, `ImplicationalBase.IsStandardBase.restrict`,
  `ImplicationalBase.IsLoopFree.restrict`, `ImplicationalBase.bipartite`,
  `ImplicationalBase.bipartiteBase`, `ImplicationalBase.IsImpStep`, `ImplicationalBase.IsAcyclic`,
  `ImplicationalBase.IsAcyclic.restrict`, `ImplicationalBase.IsAcyclic.isLoopFree`,
  `ClosureSystem.IsAcyclicConvexGeometry`, `ClosureSystem.exampleIntroGround`,
  `ClosureSystem.exampleIntroBase`, `ClosureSystem.not_isAcyclic_exampleIntroBase`,
  `ClosureSystem.exampleIntroBase_closed`, and `ClosureSystem.exampleIntroBase_meetIrreds`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- `sec:trad:prelim` (lines 661–747): `Implication`, `GenImplication`, `GenImplication.unitExpand`,
  `ImplicationalBase.satisfies_unitExpand_iff`, `ImplicationalBase`,
  `ImplicationalBase.IsStandardBase`, `ImplicationalBase.IsLoopFree`,
  `ImplicationalBase.closureSystem`, `ImplicationalBase.forwardChain_eq_closure`,
  `ClosureSystem.HoldsIn`, `ClosureSystem.holdsIn_iff_mem_closure`, `ImplicationalBase.Equiv`,
  `ClosureSystem.canonicalBase`, `ClosureSystem.closureSystem_canonicalBase`,
  `ImplicationalBase.restrict`, `ImplicationalBase.bipartite`, `ImplicationalBase.IsImpStep`,
  `ImplicationalBase.IsAcyclic`, and `ClosureSystem.IsAcyclicConvexGeometry`.
- `ex:intro` (lines 748–767): `ClosureSystem.exampleIntroGround`, `ClosureSystem.exampleIntroBase`,
  `ClosureSystem.exampleIntroBase_cycle`, `ClosureSystem.not_isAcyclic_exampleIntroBase`,
  `ClosureSystem.exampleIntroBase_closed`, `ClosureSystem.mem_meetIrreds_three_exampleIntroBase`,
  `ClosureSystem.exampleIntroBase_meetIrreds_ne`, and `ClosureSystem.exampleIntroBase_meetIrreds`.

## Formalization Notes

- **Omission of meet-irreducible `{3}` in `ex:intro`** (`arXiv:2202.05536v2`,
  `arxiv.tex`, line 753 and Figure 1): For $V = \{1, 2, 3, 4\}$ and
  $\Sigma = \{12 \to 3, 23 \to 4, 4 \to 1\}$, the text lists the meet-irreducible elements of
  $\mathcal{C}$ as $2, 14, 13,$ and $134$ (and highlights those four nodes in Figure 1). In
  $\mathcal{C} = \{\emptyset, 1, 2, 3, 13, 14, 134, 1234\}$, the closed set $\{3\}$ also has unique
  upper cover $\{1, 3\}$ and is therefore meet-irreducible (the intersection of all elements of
  $\{2, 14, 13, 134\}$ containing $\{3\}$ is $\{1, 3\} \neq \{3\}$). We verify that
  `ClosureSystem.exampleIntroBase` satisfies `ImplicationalBase.IsStandardBase` and
  `ClosureSystem.IsStandard`, prove `ClosureSystem.mem_meetIrreds_three_exampleIntroBase` and
  `ClosureSystem.exampleIntroBase_meetIrreds_ne`, and establish the five-element identity
  `ClosureSystem.exampleIntroBase_meetIrreds`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

/-- A unit implication `A → b` over `α`, consisting of a finite `premise` `A` and a single
`conclusion` element `b`. -/
@[ext]
structure Implication (α : Type*) where
  /-- The finite premise `A` of the implication `A → b`. -/
  premise : Finset α
  /-- The conclusion element `b` of the implication `A → b`. -/
  conclusion : α
deriving DecidableEq

/-- A general implication `A → B` over `α`, consisting of a finite `premise` `A` and a finite
`conclusion` `B`. -/
@[ext]
structure GenImplication (α : Type*) where
  /-- The finite premise `A` of the general implication `A → B`. -/
  premise : Finset α
  /-- The finite conclusion `B` of the general implication `A → B`. -/
  conclusion : Finset α
deriving DecidableEq

/-- A finite (unit-expanded) implicational base over a finite ground set `V : Finset α`. -/
@[ext]
structure ImplicationalBase {α : Type*} [DecidableEq α] (V : Finset α) where
  /-- The finite family of unit implications `A → b` in the base. -/
  rules : Finset (Implication α)
  /-- Every implication in `rules` has premise and conclusion contained in `V`. -/
  subset_ground : ∀ r ∈ rules, r.premise ⊆ V ∧ r.conclusion ∈ V

namespace GenImplication

variable {α : Type*} [DecidableEq α]

/-- The unit-expansion `Σ_u = {A → b | A → B ∈ G, b ∈ B}` of a finite family `G` of general
implications. -/
def unitExpand (G : Finset (GenImplication α)) : Finset (Implication α) :=
  G.biUnion fun g ↦ g.conclusion.image (Implication.mk g.premise)

theorem unitExpand_def (G : Finset (GenImplication α)) :
    unitExpand G = G.biUnion fun g ↦ g.conclusion.image (Implication.mk g.premise) := rfl

@[simp, grind =] theorem mem_unitExpand_iff {G : Finset (GenImplication α)} {r : Implication α} :
    r ∈ unitExpand G ↔ ∃ g ∈ G, g.premise = r.premise ∧ r.conclusion ∈ g.conclusion := by
  rw [unitExpand_def, Finset.mem_biUnion]
  refine ⟨fun ⟨g, hgG, hr⟩ ↦ ?_, fun ⟨g, hgG, hprem, hconc⟩ ↦
    ⟨g, hgG, Finset.mem_image.mpr ⟨r.conclusion, hconc, by ext <;> simp [hprem]⟩⟩⟩
  rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩; exact ⟨g, hgG, rfl, hb⟩

/-- The unit-expanded `ImplicationalBase V` induced by a finite family `G` of general implications
over `V`. -/
def toBase {V : Finset α} (G : Finset (GenImplication α))
    (hG : ∀ g ∈ G, g.premise ⊆ V ∧ g.conclusion ⊆ V) : ImplicationalBase V where
  rules := unitExpand G
  subset_ground r hr := by
    rcases mem_unitExpand_iff.mp hr with ⟨g, hgG, hprem, hconc⟩
    exact ⟨hprem ▸ (hG g hgG).1, (hG g hgG).2 hconc⟩

theorem toBase_def {V : Finset α} (G : Finset (GenImplication α))
    (hG : ∀ g ∈ G, g.premise ⊆ V ∧ g.conclusion ⊆ V) :
    (toBase G hG).rules = unitExpand G := rfl

@[simp, grind =] lemma toBase_rules {V : Finset α} (G : Finset (GenImplication α))
    (hG : ∀ g ∈ G, g.premise ⊆ V ∧ g.conclusion ⊆ V) :
    (toBase G hG).rules = unitExpand G := rfl

end GenImplication

namespace ImplicationalBase

section ClosureAndChaining

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Decidable equality on `ImplicationalBase V`. -/
instance instDecidableEq : DecidableEq (ImplicationalBase V) :=
  fun B₁ B₂ ↦ decidable_of_iff (B₁.rules = B₂.rules) ImplicationalBase.ext_iff.symm

/-- An implicational base `B` is standard if every implication in `B` has a non-empty premise
(no implication of the form `∅ → b`). -/
def IsStandardBase (B : ImplicationalBase V) : Prop := ∀ r ∈ B.rules, r.premise.Nonempty

theorem isStandardBase_def (B : ImplicationalBase V) :
    B.IsStandardBase = (∀ r ∈ B.rules, r.premise.Nonempty) := rfl
theorem isStandardBase_iff (B : ImplicationalBase V) :
    B.IsStandardBase ↔ ∀ r ∈ B.rules, r.premise.Nonempty := Iff.rfl

/-- Decidability of `ImplicationalBase.IsStandardBase`. -/
instance instDecidableIsStandardBase (B : ImplicationalBase V) : Decidable B.IsStandardBase :=
  inferInstanceAs (Decidable (∀ r ∈ B.rules, r.premise.Nonempty))

/-- An implicational base `B` is loop-free if no implication `r ∈ B.rules` has its conclusion in
its premise (`r.conclusion ∉ r.premise`). -/
def IsLoopFree (B : ImplicationalBase V) : Prop := ∀ r ∈ B.rules, r.conclusion ∉ r.premise

theorem isLoopFree_def (B : ImplicationalBase V) :
    B.IsLoopFree = (∀ r ∈ B.rules, r.conclusion ∉ r.premise) := rfl
theorem isLoopFree_iff (B : ImplicationalBase V) :
    B.IsLoopFree ↔ ∀ r ∈ B.rules, r.conclusion ∉ r.premise := Iff.rfl

/-- Decidability of `ImplicationalBase.IsLoopFree`. -/
instance instDecidableIsLoopFree (B : ImplicationalBase V) : Decidable B.IsLoopFree :=
  inferInstanceAs (Decidable (∀ r ∈ B.rules, r.conclusion ∉ r.premise))

/-- A standard, loop-free implicational base over a ground set `V` of cardinality at most `1` has
no implications. -/
theorem empty_rules_of_card_le_one {B : ImplicationalBase V}
    (hstd : B.IsStandardBase) (hlf : B.IsLoopFree) (hV : V.card ≤ 1) : B.rules = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
  obtain ⟨x, hx⟩ := hstd r hr
  have hEq : x = r.conclusion :=
    Finset.card_le_one.mp hV x ((B.subset_ground r hr).1 hx) r.conclusion (B.subset_ground r hr).2
  exact hlf r hr (hEq ▸ hx)

/-- A finite set `C` satisfies (models) an implicational base `B` if `r.premise ⊆ C` implies
`r.conclusion ∈ C` for every `r ∈ B.rules`. -/
def Satisfies (B : ImplicationalBase V) (C : Finset α) : Prop :=
  ∀ r ∈ B.rules, r.premise ⊆ C → r.conclusion ∈ C

theorem satisfies_def (B : ImplicationalBase V) (C : Finset α) :
    B.Satisfies C = (∀ r ∈ B.rules, r.premise ⊆ C → r.conclusion ∈ C) := rfl
theorem satisfies_iff (B : ImplicationalBase V) (C : Finset α) :
    B.Satisfies C ↔ ∀ r ∈ B.rules, r.premise ⊆ C → r.conclusion ∈ C := Iff.rfl

/-- Decidability of `B.Satisfies C`. -/
instance instDecidableSatisfies (B : ImplicationalBase V) (C : Finset α) :
    Decidable (B.Satisfies C) :=
  inferInstanceAs (Decidable (∀ r ∈ B.rules, r.premise ⊆ C → r.conclusion ∈ C))

/-- Equivalence between satisfying the unit-expansion of a family `G` of general implications and
satisfying every `A → B ∈ G` (`A ⊆ C → B ⊆ C`). -/
theorem satisfies_unitExpand_iff (G : Finset (GenImplication α))
    (hG : ∀ g ∈ G, g.premise ⊆ V ∧ g.conclusion ⊆ V) (C : Finset α) :
    (GenImplication.toBase G hG).Satisfies C ↔
      ∀ g ∈ G, g.premise ⊆ C → g.conclusion ⊆ C := by
  rw [satisfies_def, GenImplication.toBase_rules]
  refine ⟨fun h g hgG hprem b hb ↦
    h ⟨g.premise, b⟩ (GenImplication.mem_unitExpand_iff.mpr ⟨g, hgG, rfl, hb⟩) hprem, ?_⟩
  intro h r hr hprem
  rcases GenImplication.mem_unitExpand_iff.mp hr with ⟨g, hgG, hgp, hgc⟩
  exact h g hgG (hgp ▸ hprem) hgc

/-- The closure system `{C ⊆ V | B.Satisfies C}` associated with an implicational base `B`. -/
def closureSystem (B : ImplicationalBase V) : ClosureSystem V where
  closed := V.powerset.filter B.Satisfies
  subset_ground _ hC := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  ground_mem := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, fun r hr _ ↦ (B.subset_ground r hr).2⟩
  inter_mem _ h₁ _ h₂ := by
    rcases Finset.mem_filter.mp h₁ with ⟨h₁V, h₁S⟩; rcases Finset.mem_filter.mp h₂ with ⟨-, h₂S⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp h₁V)),
        fun r hr hsub ↦ Finset.mem_inter.mpr ⟨h₁S r hr (hsub.trans Finset.inter_subset_left),
          h₂S r hr (hsub.trans Finset.inter_subset_right)⟩⟩

theorem closureSystem_def (B : ImplicationalBase V) :
    B.closureSystem.closed = V.powerset.filter B.Satisfies := rfl

@[simp, grind =] theorem mem_closureSystem_iff {B : ImplicationalBase V} {C : Finset α} :
    C ∈ B.closureSystem ↔ C ⊆ V ∧ B.Satisfies C := by
  rw [← ClosureSystem.mem_closed_iff, closureSystem_def, Finset.mem_filter, Finset.mem_powerset]

/-- If `B` has no empty-premise implications (`B.IsStandardBase`), then `∅ ∈ B.closureSystem`. -/
theorem IsStandardBase.empty_mem_closureSystem {B : ImplicationalBase V}
    (hB : B.IsStandardBase) : ∅ ∈ B.closureSystem :=
  mem_closureSystem_iff.mpr ⟨Finset.empty_subset V, fun r hr hsub ↦
    let ⟨x, hx⟩ := hB r hr; False.elim (Finset.notMem_empty x (hsub hx))⟩

/-- For a unit implicational base `B`, `B.IsStandardBase` holds iff `∅ ∈ B.closureSystem`. -/
theorem isStandardBase_iff_empty_mem_closureSystem {B : ImplicationalBase V} :
    B.IsStandardBase ↔ ∅ ∈ B.closureSystem := by
  refine ⟨IsStandardBase.empty_mem_closureSystem, fun hemp r hr ↦ ?_⟩
  rw [Finset.nonempty_iff_ne_empty]; intro hprem
  exact Finset.notMem_empty r.conclusion ((mem_closureSystem_iff.mp hemp).2 r hr (by simp [hprem]))

/-- Any unit implicational base representing a standard closure system is a standard base. -/
theorem isStandardBase_of_isStandard_closureSystem {B : ImplicationalBase V}
    (h : B.closureSystem.IsStandard) : B.IsStandardBase :=
  isStandardBase_iff_empty_mem_closureSystem.mpr h.empty_mem

/-- One forward-chaining step for `B`: adds to `X` the conclusions of all implications in `B`
whose premises are contained in `X`. -/
def forwardStep (B : ImplicationalBase V) (X : Finset α) : Finset α :=
  X ∪ (B.rules.filter (·.premise ⊆ X)).image Implication.conclusion

theorem forwardStep_def (B : ImplicationalBase V) (X : Finset α) :
    B.forwardStep X = X ∪ (B.rules.filter (·.premise ⊆ X)).image Implication.conclusion := rfl

@[simp, grind =] theorem mem_forwardStep_iff {B : ImplicationalBase V} {X : Finset α} {x : α} :
    x ∈ B.forwardStep X ↔ x ∈ X ∨ ∃ r ∈ B.rules, r.premise ⊆ X ∧ r.conclusion = x := by
  rw [forwardStep_def, Finset.mem_union, Finset.mem_image]; simp only [Finset.mem_filter, and_assoc]

lemma subset_forwardStep (B : ImplicationalBase V) (X : Finset α) : X ⊆ B.forwardStep X :=
  Finset.subset_union_left

lemma forwardStep_mono (B : ImplicationalBase V) : Monotone B.forwardStep :=
  fun _ _ hXY _ hx ↦ (mem_forwardStep_iff.mp hx).elim
    (fun hxX ↦ mem_forwardStep_iff.mpr (Or.inl (hXY hxX)))
    (fun ⟨r, hr, hprem, hEq⟩ ↦ mem_forwardStep_iff.mpr (Or.inr ⟨r, hr, hprem.trans hXY, hEq⟩))

lemma forwardStep_subset_ground {B : ImplicationalBase V} {X : Finset α} (hX : X ⊆ V) :
    B.forwardStep X ⊆ V := fun _ hx ↦ (mem_forwardStep_iff.mp hx).elim (fun hxX ↦ hX hxX)
  fun ⟨r, hr, _, hEq⟩ ↦ hEq ▸ (B.subset_ground r hr).2

@[simp] lemma forwardStep_eq_self_iff {B : ImplicationalBase V} {X : Finset α} :
    B.forwardStep X = X ↔ B.Satisfies X :=
  ⟨fun hEq r hr hprem ↦ hEq ▸ mem_forwardStep_iff.mpr (Or.inr ⟨r, hr, hprem, rfl⟩),
    fun hSat ↦ Finset.Subset.antisymm (fun _ hx ↦ (mem_forwardStep_iff.mp hx).elim id
      fun ⟨r, hr, hprem, hEq⟩ ↦ hEq ▸ hSat r hr hprem) (B.subset_forwardStep X)⟩

private lemma iterate_forwardStep_subset_ground {B : ImplicationalBase V} {X : Finset α}
    (hX : X ⊆ V) (k : ℕ) : (B.forwardStep)^[k] X ⊆ V := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [Function.iterate_succ_apply']; exact forwardStep_subset_ground ih

private lemma subset_iterate_forwardStep (B : ImplicationalBase V) (X : Finset α) (k : ℕ) :
    X ⊆ (B.forwardStep)^[k] X := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (B.subset_forwardStep _)

private lemma iterate_forwardStep_subset_of_satisfies {B : ImplicationalBase V} {X Y : Finset α}
    (hSat : B.Satisfies Y) (hXY : X ⊆ Y) (k : ℕ) : (B.forwardStep)^[k] X ⊆ Y := by
  induction k with
  | zero => exact hXY
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (B.forwardStep_mono ih).trans (forwardStep_eq_self_iff.mpr hSat).subset

/-- The forward-chaining closure procedure for `B`, computed by iterating `B.forwardStep`
`V.card` times. -/
def forwardChain (B : ImplicationalBase V) (X : Finset α) : Finset α :=
  (B.forwardStep)^[V.card] X

theorem forwardChain_def (B : ImplicationalBase V) (X : Finset α) :
    B.forwardChain X = (B.forwardStep)^[V.card] X := rfl

/-- Forward chaining computes the exact closure `B.closureSystem.closure X` for every subset
`X ⊆ V`. -/
theorem forwardChain_eq_closure {B : ImplicationalBase V} {X : Finset α} (hX : X ⊆ V) :
    B.forwardChain X = B.closureSystem.closure X := by
  rw [forwardChain_def]
  have hcl_sat : B.Satisfies (B.closureSystem.closure X) :=
    (mem_closureSystem_iff.mp (B.closureSystem.closure_mem X)).2
  refine Finset.Subset.antisymm
    (iterate_forwardStep_subset_of_satisfies hcl_sat (B.closureSystem.subset_closure hX) V.card)
    (B.closureSystem.closure_subset_of_mem ?_ (B.subset_iterate_forwardStep X V.card))
  rw [mem_closureSystem_iff, ← forwardStep_eq_self_iff]
  refine ⟨iterate_forwardStep_subset_ground hX V.card, ?_⟩
  by_contra hne
  have hstep_ne : ∀ i ≤ V.card,
      B.forwardStep ((B.forwardStep)^[i] X) ≠ (B.forwardStep)^[i] X := fun i hi hfix ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    exact hne (by rw [hd, Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix d,
      hfix])
  have hcard_lb : ∀ k ≤ V.card + 1, k ≤ ((B.forwardStep)^[k] X).card := by
    intro k hk; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hssub : (B.forwardStep)^[k] X ⊂ (B.forwardStep)^[k + 1] X := by
        rw [Function.iterate_succ_apply']
        exact ssubset_of_subset_of_ne (B.subset_forwardStep _)
          (hstep_ne k (Nat.le_of_succ_le_succ hk)).symm
      have := Finset.card_lt_card hssub; have := ih (Nat.le_of_succ_le hk); omega
  have := hcard_lb (V.card + 1) le_rfl
  have := Finset.card_le_card (iterate_forwardStep_subset_ground (B := B) hX (V.card + 1)); omega

/-- Equivalence of implicational bases over `V`: two bases are equivalent if they represent the
same closure system. -/
def Equiv (B₁ B₂ : ImplicationalBase V) : Prop := B₁.closureSystem = B₂.closureSystem

theorem equiv_def (B₁ B₂ : ImplicationalBase V) :
    B₁.Equiv B₂ = (B₁.closureSystem = B₂.closureSystem) := rfl
theorem equiv_iff (B₁ B₂ : ImplicationalBase V) :
    B₁.Equiv B₂ ↔ B₁.closureSystem = B₂.closureSystem := Iff.rfl

@[refl] lemma Equiv.refl (B : ImplicationalBase V) : B.Equiv B := rfl
@[symm] lemma Equiv.symm {B₁ B₂ : ImplicationalBase V} (h : B₁.Equiv B₂) : B₂.Equiv B₁ :=
  Eq.symm h
@[trans] lemma Equiv.trans {B₁ B₂ B₃ : ImplicationalBase V} (h₁₂ : B₁.Equiv B₂)
    (h₂₃ : B₂.Equiv B₃) : B₁.Equiv B₃ := Eq.trans h₁₂ h₂₃

/-- `ImplicationalBase.Equiv` is an equivalence relation on `ImplicationalBase V`. -/
theorem equivalence_equiv : Equivalence (ImplicationalBase.Equiv (V := V)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end ClosureAndChaining

end ImplicationalBase

namespace ClosureSystem

section CanonicalBase

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A unit implication `r` holds in a closure system `C` if every closed set `X ∈ C` containing
`r.premise` also contains `r.conclusion`. -/
def HoldsIn (C : ClosureSystem V) (r : Implication α) : Prop :=
  ∀ X ∈ C, r.premise ⊆ X → r.conclusion ∈ X

theorem holdsIn_def (C : ClosureSystem V) (r : Implication α) :
    C.HoldsIn r = (∀ X ∈ C, r.premise ⊆ X → r.conclusion ∈ X) := rfl
theorem holdsIn_iff (C : ClosureSystem V) (r : Implication α) :
    C.HoldsIn r ↔ ∀ X ∈ C, r.premise ⊆ X → r.conclusion ∈ X := Iff.rfl

/-- Decidability of `C.HoldsIn r`. -/
instance instDecidableHoldsIn (C : ClosureSystem V) (r : Implication α) :
    Decidable (C.HoldsIn r) :=
  inferInstanceAs (Decidable (∀ X ∈ C, r.premise ⊆ X → r.conclusion ∈ X))

/-- An implication `r` with `r.premise ⊆ V` holds in `C` if and only if `r.conclusion` belongs to
`C.closure r.premise`. -/
theorem holdsIn_iff_mem_closure {C : ClosureSystem V} {r : Implication α}
    (hr : r.premise ⊆ V) : C.HoldsIn r ↔ r.conclusion ∈ C.closure r.premise := by
  rw [holdsIn_def, mem_closure_iff]
  exact ⟨fun h ↦ ⟨h V C.ground_mem_self hr, h⟩, fun h ↦ h.2⟩

/-- Full implicational base `{A → b | A ⊆ V, b ∈ C.closure A \ A}` of non-trivial valid unit
implications of a closure system `C`. -/
def canonicalBase (C : ClosureSystem V) : ImplicationalBase V where
  rules := V.powerset.biUnion fun A ↦ (C.closure A \ A).image (Implication.mk A)
  subset_ground r hr := by
    rcases Finset.mem_biUnion.mp hr with ⟨A, hAV, hAimg⟩
    rcases Finset.mem_image.mp hAimg with ⟨b, hb, rfl⟩
    exact ⟨Finset.mem_powerset.mp hAV, C.closure_subset_ground A (Finset.mem_sdiff.mp hb).1⟩

theorem canonicalBase_def (C : ClosureSystem V) :
    C.canonicalBase.rules =
      V.powerset.biUnion fun A ↦ (C.closure A \ A).image (Implication.mk A) := rfl

@[simp, grind =] theorem mem_canonicalBase_rules_iff {C : ClosureSystem V} {r : Implication α} :
    r ∈ C.canonicalBase.rules ↔ r.premise ⊆ V ∧ r.conclusion ∈ C.closure r.premise \ r.premise := by
  rw [canonicalBase_def, Finset.mem_biUnion]
  refine ⟨fun ⟨A, hAV, hr⟩ ↦ ?_, fun ⟨hprem, hconc⟩ ↦ ⟨r.premise, Finset.mem_powerset.mpr hprem,
    Finset.mem_image.mpr ⟨r.conclusion, hconc, by ext <;> rfl⟩⟩⟩
  rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
  exact ⟨Finset.mem_powerset.mp hAV, hb⟩

/-- Every closure system `C` is represented by `C.canonicalBase`. -/
@[simp, grind =] theorem closureSystem_canonicalBase (C : ClosureSystem V) :
    C.canonicalBase.closureSystem = C := by
  apply ext_mem; intro X
  rw [ImplicationalBase.mem_closureSystem_iff]
  refine ⟨fun ⟨hXV, hSat⟩ ↦ ?_, fun hXC ↦ ⟨C.subset_ground_of_mem hXC, fun r hr hprem ↦
    C.closure_subset_of_mem hXC hprem
      (Finset.mem_sdiff.mp (mem_canonicalBase_rules_iff.mp hr).2).1⟩⟩
  rw [← C.closure_eq_self_iff]
  refine Finset.Subset.antisymm (fun b hb ↦ ?_) (C.subset_closure hXV)
  by_contra hbX
  exact hbX (hSat ⟨X, b⟩
    (mem_canonicalBase_rules_iff.mpr ⟨hXV, Finset.mem_sdiff.mpr ⟨hb, hbX⟩⟩) Finset.Subset.rfl)

/-- Whenever `∅ ∈ C` (in particular for standard closure systems), `C.canonicalBase` contains no
empty-premise implications (`IsStandardBase`). -/
theorem isStandardBase_canonicalBase {C : ClosureSystem V} (hemp : ∅ ∈ C) :
    C.canonicalBase.IsStandardBase := by
  rw [ImplicationalBase.isStandardBase_iff_empty_mem_closureSystem, closureSystem_canonicalBase]
  exact hemp

/-- For every closure system `C`, `C.canonicalBase` is loop-free. -/
theorem isLoopFree_canonicalBase (C : ClosureSystem V) : C.canonicalBase.IsLoopFree :=
  fun _ hr ↦ (Finset.mem_sdiff.mp (mem_canonicalBase_rules_iff.mp hr).2).2

end CanonicalBase

end ClosureSystem

namespace ImplicationalBase

section SubbasesAndAcyclicity

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- The restriction `B[V']` of an implicational base `B` to `V'`, containing all implications in
`B` whose premise and conclusion lie in `V'`. -/
def restrict (B : ImplicationalBase V) (V' : Finset α) : ImplicationalBase V' where
  rules := B.rules.filter fun r ↦ r.premise ⊆ V' ∧ r.conclusion ∈ V'
  subset_ground _ hr := (Finset.mem_filter.mp hr).2

theorem restrict_def (B : ImplicationalBase V) (V' : Finset α) :
    (B.restrict V').rules = B.rules.filter fun r ↦ r.premise ⊆ V' ∧ r.conclusion ∈ V' := rfl

@[simp, grind =] theorem mem_restrict_rules_iff {B : ImplicationalBase V} {V' : Finset α}
    {r : Implication α} :
    r ∈ (B.restrict V').rules ↔ r ∈ B.rules ∧ r.premise ⊆ V' ∧ r.conclusion ∈ V' :=
  Finset.mem_filter
lemma restrict_rules_subset (B : ImplicationalBase V) (V' : Finset α) :
    (B.restrict V').rules ⊆ B.rules := Finset.filter_subset _ _
@[simp] lemma restrict_self (B : ImplicationalBase V) : B.restrict V = B := by
  ext r; simp only [mem_restrict_rules_iff, and_iff_left_iff_imp]; exact B.subset_ground r
lemma restrict_restrict (B : ImplicationalBase V) {V' V'' : Finset α} (h : V'' ⊆ V') :
    (B.restrict V').restrict V'' = B.restrict V'' := by
  ext r; simp only [mem_restrict_rules_iff]
  exact ⟨fun ⟨⟨hr, _, _⟩, hp, hc⟩ ↦ ⟨hr, hp, hc⟩,
    fun ⟨hr, hp, hc⟩ ↦ ⟨⟨hr, hp.trans h, h hc⟩, hp, hc⟩⟩

/-- Restriction preserves `IsStandardBase`. -/
theorem IsStandardBase.restrict {B : ImplicationalBase V} (hB : B.IsStandardBase) (V' : Finset α) :
    (B.restrict V').IsStandardBase := fun r hr ↦ hB r (B.restrict_rules_subset V' hr)

/-- Restriction preserves `IsLoopFree`. -/
theorem IsLoopFree.restrict {B : ImplicationalBase V} (hB : B.IsLoopFree) (V' : Finset α) :
    (B.restrict V').IsLoopFree := fun r hr ↦ hB r (B.restrict_rules_subset V' hr)

/-- The bipartite sub-family `B[V₁, V₂]` of implications in `B` whose premise lies in `V₁` and
conclusion in `V₂`, or whose premise lies in `V₂` and conclusion in `V₁`. -/
def bipartite (B : ImplicationalBase V) (V₁ V₂ : Finset α) : Finset (Implication α) :=
  B.rules.filter fun r ↦
    (r.premise ⊆ V₁ ∧ r.conclusion ∈ V₂) ∨ (r.premise ⊆ V₂ ∧ r.conclusion ∈ V₁)

theorem bipartite_def (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.bipartite V₁ V₂ = B.rules.filter fun r ↦
      (r.premise ⊆ V₁ ∧ r.conclusion ∈ V₂) ∨ (r.premise ⊆ V₂ ∧ r.conclusion ∈ V₁) := rfl

@[simp, grind =] theorem mem_bipartite_iff {B : ImplicationalBase V} {V₁ V₂ : Finset α}
    {r : Implication α} : r ∈ B.bipartite V₁ V₂ ↔ r ∈ B.rules ∧
      ((r.premise ⊆ V₁ ∧ r.conclusion ∈ V₂) ∨ (r.premise ⊆ V₂ ∧ r.conclusion ∈ V₁)) :=
  Finset.mem_filter
lemma bipartite_subset_rules (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.bipartite V₁ V₂ ⊆ B.rules := Finset.filter_subset _ _
lemma bipartite_comm (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    B.bipartite V₁ V₂ = B.bipartite V₂ V₁ := by ext r; simp only [mem_bipartite_iff, or_comm]

/-- Bundled `ImplicationalBase V` formed by the bipartite implications `B.bipartite V₁ V₂`. -/
def bipartiteBase (B : ImplicationalBase V) (V₁ V₂ : Finset α) : ImplicationalBase V where
  rules := B.bipartite V₁ V₂
  subset_ground r hr := B.subset_ground r (B.bipartite_subset_rules V₁ V₂ hr)

theorem bipartiteBase_def (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    (B.bipartiteBase V₁ V₂).rules = B.bipartite V₁ V₂ := rfl
@[simp, grind =] lemma bipartiteBase_rules (B : ImplicationalBase V) (V₁ V₂ : Finset α) :
    (B.bipartiteBase V₁ V₂).rules = B.bipartite V₁ V₂ := rfl

/-- Single directed implication step `u →_B v`: there exists `r ∈ B.rules` with `u ∈ r.premise`
and `r.conclusion = v`. -/
def IsImpStep (B : ImplicationalBase V) (u v : α) : Prop :=
  ∃ r ∈ B.rules, u ∈ r.premise ∧ r.conclusion = v

theorem isImpStep_def (B : ImplicationalBase V) (u v : α) :
    B.IsImpStep u v = (∃ r ∈ B.rules, u ∈ r.premise ∧ r.conclusion = v) := rfl
theorem isImpStep_iff (B : ImplicationalBase V) (u v : α) :
    B.IsImpStep u v ↔ ∃ r ∈ B.rules, u ∈ r.premise ∧ r.conclusion = v := Iff.rfl

/-- Decidability of `B.IsImpStep u v`. -/
instance instDecidableIsImpStep (B : ImplicationalBase V) (u v : α) :
    Decidable (B.IsImpStep u v) :=
  inferInstanceAs (Decidable (∃ r ∈ B.rules, u ∈ r.premise ∧ r.conclusion = v))

lemma IsImpStep.left_mem_ground {B : ImplicationalBase V} {u v : α} (h : B.IsImpStep u v) :
    u ∈ V := let ⟨r, hr, hu, _⟩ := h; (B.subset_ground r hr).1 hu
lemma IsImpStep.right_mem_ground {B : ImplicationalBase V} {u v : α} (h : B.IsImpStep u v) :
    v ∈ V := by rcases h with ⟨r, hr, -, rfl⟩; exact (B.subset_ground r hr).2

/-- An implicational base `B` over `V` is acyclic if no element `u ∈ V` admits a non-empty
directed implication cycle `u →⁺_B u`. -/
def IsAcyclic (B : ImplicationalBase V) : Prop :=
  ∀ u ∈ V, ¬ Relation.TransGen B.IsImpStep u u

theorem isAcyclic_def (B : ImplicationalBase V) :
    B.IsAcyclic = (∀ u ∈ V, ¬ Relation.TransGen B.IsImpStep u u) := rfl
theorem isAcyclic_iff (B : ImplicationalBase V) :
    B.IsAcyclic ↔ ∀ u ∈ V, ¬ Relation.TransGen B.IsImpStep u u := Iff.rfl

/-- Equivalent ambient-free characterization of acyclicity (`∀ u, ¬ u →⁺_B u`). -/
theorem isAcyclic_iff_forall {B : ImplicationalBase V} :
    B.IsAcyclic ↔ ∀ u, ¬ Relation.TransGen B.IsImpStep u u := by
  refine ⟨fun h u hcyc ↦ h u ?_ hcyc, fun h u _ ↦ h u⟩
  cases hcyc with
  | single hstep => exact hstep.left_mem_ground
  | tail _ hstep => exact hstep.right_mem_ground

/-- Acyclicity is hereditary under restriction to any subset `V'`. -/
theorem IsAcyclic.restrict {B : ImplicationalBase V} (hB : B.IsAcyclic) (V' : Finset α) :
    (B.restrict V').IsAcyclic := by
  rw [isAcyclic_iff_forall] at hB ⊢
  exact fun u hcyc ↦ hB u (Relation.TransGen.mono
    (fun _ _ ⟨r, hr, ha, hb⟩ ↦ ⟨r, B.restrict_rules_subset V' hr, ha, hb⟩) u u hcyc)

/-- Every acyclic implicational base is loop-free. -/
theorem IsAcyclic.isLoopFree {B : ImplicationalBase V} (hB : B.IsAcyclic) : B.IsLoopFree :=
  fun r hr hmem ↦ hB r.conclusion (B.subset_ground r hr).2
    (Relation.TransGen.single ⟨r, hr, hmem, rfl⟩)

end SubbasesAndAcyclicity

end ImplicationalBase

namespace ClosureSystem

section AcyclicConvexGeometryAndExample

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A closure system `C` over `V` is an acyclic convex geometry if it admits an acyclic
implicational base over `V`. -/
def IsAcyclicConvexGeometry (C : ClosureSystem V) : Prop :=
  ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclic

theorem isAcyclicConvexGeometry_def (C : ClosureSystem V) :
    C.IsAcyclicConvexGeometry = (∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclic) :=
  rfl
theorem isAcyclicConvexGeometry_iff (C : ClosureSystem V) :
    C.IsAcyclicConvexGeometry ↔ ∃ B : ImplicationalBase V, B.closureSystem = C ∧ B.IsAcyclic :=
  Iff.rfl

/-- Every Boolean closure system is an acyclic convex geometry, witnessed by the empty
implicational base. -/
theorem IsBoolean.isAcyclicConvexGeometry {C : ClosureSystem V} (hC : C.IsBoolean) :
    C.IsAcyclicConvexGeometry := by
  let emptyBase : ImplicationalBase V := ⟨∅, fun _ hr ↦ False.elim (Finset.notMem_empty _ hr)⟩
  refine ⟨emptyBase, ext_mem fun X ↦ ?_, ?_⟩
  · rw [ImplicationalBase.mem_closureSystem_iff, hC.mem_iff]
    exact ⟨fun h ↦ h.1, fun hX ↦ ⟨hX, fun _ hr ↦ False.elim (Finset.notMem_empty _ hr)⟩⟩
  · intro u _ hcyc
    cases hcyc with
    | single hstep => rcases hstep with ⟨_, hr, -⟩; exact Finset.notMem_empty _ hr
    | tail _ hstep => rcases hstep with ⟨_, hr, -⟩; exact Finset.notMem_empty _ hr

/-- Ground set `V = {1, 2, 3, 4} ⊂ ℕ` of the introductory cyclic implicational base example. -/
def exampleIntroGround : Finset ℕ := {1, 2, 3, 4}

theorem exampleIntroGround_def : exampleIntroGround = ({1, 2, 3, 4} : Finset ℕ) := rfl

/-- Rule set `{12 → 3, 23 → 4, 4 → 1}` of the introductory cyclic implicational base example. -/
def exampleIntroRules : Finset (Implication ℕ) := {⟨{1, 2}, 3⟩, ⟨{2, 3}, 4⟩, ⟨{4}, 1⟩}

theorem exampleIntroRules_def :
    exampleIntroRules = ({⟨{1, 2}, 3⟩, ⟨{2, 3}, 4⟩, ⟨{4}, 1⟩} : Finset (Implication ℕ)) := rfl

/-- Implicational base `Σ = {12 → 3, 23 → 4, 4 → 1}` over `V = {1, 2, 3, 4}`. -/
def exampleIntroBase : ImplicationalBase exampleIntroGround where
  rules := exampleIntroRules
  subset_ground := by decide

theorem exampleIntroBase_def : exampleIntroBase.rules = exampleIntroRules := rfl

/-- `exampleIntroBase` has no empty-premise implications (`IsStandardBase`). -/
theorem exampleIntroBase_isStandardBase : exampleIntroBase.IsStandardBase := by decide

/-- The closure system induced by `exampleIntroBase` is standard (`∀ u ∈ V, cl({u}) \ {u} ∈ C`). -/
theorem exampleIntroBase_closureSystem_isStandard :
    exampleIntroBase.closureSystem.IsStandard := by decide

/-- Explicit directed cycle `1 → 3 → 4 → 1` in `exampleIntroBase`. -/
theorem exampleIntroBase_cycle : Relation.TransGen exampleIntroBase.IsImpStep 1 1 :=
  (Relation.TransGen.single (⟨⟨{1, 2}, 3⟩, by decide, by decide, rfl⟩ :
      exampleIntroBase.IsImpStep 1 3)).tail
    ⟨⟨{2, 3}, 4⟩, by decide, by decide, rfl⟩ |>.tail ⟨⟨{4}, 1⟩, by decide, by decide, rfl⟩

/-- `exampleIntroBase` is not acyclic. -/
theorem not_isAcyclic_exampleIntroBase : ¬ exampleIntroBase.IsAcyclic :=
  fun h ↦ h 1 (by decide) exampleIntroBase_cycle

/-- The eight closed sets of `exampleIntroBase.closureSystem` are
`∅, {1}, {2}, {3}, {1, 3}, {1, 4}, {1, 3, 4}, {1, 2, 3, 4}`. -/
theorem exampleIntroBase_closed :
    exampleIntroBase.closureSystem.closed =
      {∅, {1}, {2}, {3}, {1, 3}, {1, 4}, {1, 3, 4}, {1, 2, 3, 4}} := by decide

/-- `{3}` is a meet-irreducible element of `exampleIntroBase.closureSystem` (its unique upper
cover in `exampleIntroBase.closureSystem` is `{1, 3}`). -/
theorem mem_meetIrreds_three_exampleIntroBase :
    ({3} : Finset ℕ) ∈ exampleIntroBase.closureSystem.meetIrreds := by decide

/-- Witness that omitting `{3}` from `exampleIntroBase.closureSystem.meetIrreds` does not yield
the full meet-irreducible family. -/
theorem exampleIntroBase_meetIrreds_ne :
    exampleIntroBase.closureSystem.meetIrreds ≠ {{2}, {1, 4}, {1, 3}, {1, 3, 4}} := fun h ↦
  (by decide : ({3} : Finset ℕ) ∉ ({{2}, {1, 4}, {1, 3}, {1, 3, 4}} : Finset (Finset ℕ)))
    (h ▸ mem_meetIrreds_three_exampleIntroBase)

/-- Exact family of meet-irreducible elements of `exampleIntroBase.closureSystem`:
`{{2}, {3}, {1, 4}, {1, 3}, {1, 3, 4}}`. -/
theorem exampleIntroBase_meetIrreds :
    exampleIntroBase.closureSystem.meetIrreds = {{2}, {3}, {1, 4}, {1, 3}, {1, 3, 4}} := by decide

end AcyclicConvexGeometryAndExample

end ClosureSystem

end Papers.arxiv_2202_05536
