module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Figallo-Orellano, Juan Sebastian
   Slagter, "Paraconsistent models of Zermelo-Fraenkel set theory", arXiv:2210.08070,
   https://arxiv.org/abs/2210.08070, DOI: https://doi.org/10.1215/00294527-2025-0022. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.SetTheory.Forcing.HeytingValued.Basic
public import PaperLib.SetTheory.Forcing.HeytingValued.Formula
public import PaperLib.Logic.NonClassical.Paraconsistent.Syntax

import Mathlib.SetTheory.Ordinal.Family

/-!
# Fidel-Structure-Valued Set Models, Cumulative Rank Stages, and Atomic Congruence

This module formalizes Section 3 of Figallo-Orellano and Slagter (`arXiv:2210.08070`) under
standard Lean axioms: complete $C_\omega$-structures and the least element
$0 = \bigwedge_{x \in A} x$, the cumulative ordinal rank stages
$\mathbf{V}_\xi^{\langle \mathbf{A}, N \rangle}$ and induction principles on
`Forcing.BVSet.{u, v} A`, the Fidel-structure-valued set interpretation carrier
`FidelSetValuation`, standard parity and Boolean constructors (`standard`, `boolean`), the
Leibniz reduction principle `isLeibniz_of_neg_step`, agreement on negation-free sentences,
truth-value clauses, validity, and atomic equality/membership congruence.

## Main declarations

- `frameOfCompleteGeneralizedHeyting`, `isLeast_iInf_all`, `negSet_iInf_all_eq_singleton_top`,
  `iInf_all_mem_negSet_top`.
- `hvStage`, `mem_hvStage_iff`, `hvStage_mono`, `iUnion_hvStage`, `hvStageRank`,
  `sInf_forall_mem_hvStage`, `ordinalRankWitness`, `hvStage_ssubset_hvStage_iff`,
  `wellFounded_bvSet_rank`, `bvSet_rank_induction`, `bvSet_hvStageRank_induction`,
  `bvSet_constituent_induction`.
- `FidelSetValuation`, `FidelSetValuation.Models`, `FidelSetValuation.IsLeibniz`,
  `FidelSetValuation.IsLeibniz.close_cases`, `FidelSetValuation.standard`,
  `FidelSetValuation.boolean`, `FidelSetValuation.close_ne_neg`,
  `FidelSetValuation.isLeibniz_of_neg_step`, `FidelSetValuation.eval_eq_of_isNegFree`.
- `eval_mem_param_eq_iSup`, `eval_eq_param_eq_inf`, `eval_propositional_clauses`,
  `eval_neg_clauses`, `eval_quantifier_clauses`, `models_sentence_iff`, `tecnico1_eq_refl`,
  `tecnico1_val_le_mem`, `tecnico1_eq_symm`, `tecnico1_eq_trans`, `tecnico1_mem_congr_left`,
  `tecnico1_mem_congr_right`, `tecnico1_hv`.

## Source correspondence

All anchors refer to `main.tex` (Section 3, lines 287–371):

- Lines 290–291, 353 ($0 = \bigwedge_{x \in A} x$ and complete Heyting algebra structure):
  `frameOfCompleteGeneralizedHeyting`, `inf_sSup_eq_of_completeGeneralizedHeyting`,
  `isLeast_iInf_all`, `iInf_all_eq_bot`, `negSet_iInf_all_eq_singleton_top`,
  `iInf_all_mem_negSet_top`.
- Lines 292–309 ($\mathbf{V}_\xi^{\langle \mathbf{A}, N \rangle}$, rank induction, and IP):
  `hvStage`, `mem_hvStage_iff`, `hvStage_mono`, `iUnion_hvStage`, `hvStageRank`,
  `hvStageRank_eq_succ_rank`, `sInf_forall_mem_hvStage`, `wellFounded_bvSet_rank`,
  `bvSet_rank_induction`, `bvSet_hvStageRank_induction`, `bvSet_constituent_induction`,
  `ordinalRankWitness`, `hvStage_ssubset_hvStage_iff`.
- Definition 3.1 (lines 311–342) and Definition 3.2 (lines 348–351):
  `FidelSetValuation`, `FidelSetValuation.Models`, `FidelSetValuation.IsLeibniz`,
  `FidelSetValuation.standard`, `FidelSetValuation.boolean`,
  `FidelSetValuation.isLeibniz_of_neg_step`, `FidelSetValuation.eval_eq_of_isNegFree`,
  `eval_mem_param_eq_iSup`, `eval_eq_param_eq_inf`, `eval_propositional_clauses`,
  `eval_neg_clauses`, `eval_quantifier_clauses`, `models_sentence_iff`, `models_imp_iff_le`,
  `models_all_iff`.
- Lemma 3.3 (lines 358–370):
  `tecnico1_eq_refl`, `tecnico1_val_le_mem`, `tecnico1_eq_symm`, `tecnico1_eq_trans`,
  `tecnico1_mem_congr_left`, `tecnico1_mem_congr_right`, `tecnico1_hv`.
-/

universe u v

public section

namespace Papers.arxiv_2210_08070

open Paraconsistent Forcing Forcing.BVSet SetFormula

/-! ### Complete $C_\omega$-Structures and First Element $0 = \bigwedge_{x \in A} x$ -/

/-- Any generalized Heyting algebra equipped with arbitrary least upper bounds and greatest lower
bounds has least element $0 = \bigwedge A$ (`sInf Set.univ`) and pseudocomplement $a \to 0$,
forming a complete Heyting algebra (`Order.Frame A`) with identical lattice and implication
operations. -/
abbrev frameOfCompleteGeneralizedHeyting {A : Type u} [instGHA : GeneralizedHeytingAlgebra A]
    [SupSet A] [InfSet A] (hSup : ∀ s : Set A, IsLUB s (sSup s))
    (hInf : ∀ s : Set A, IsGLB s (sInf s)) : Order.Frame A :=
  { instGHA with
    sSup := sSup, sInf := sInf, isLUB_sSup := hSup, isGLB_sInf := hInf
    bot := sInf (Set.univ : Set A), bot_le := fun _ ↦ (hInf Set.univ).1 trivial
    compl := fun a ↦ a ⇨ sInf (Set.univ : Set A), himp_bot := fun _ ↦ rfl }

/-- In any preorder with greatest lower bounds, `sInf Set.univ` is the least element of `A`. -/
theorem isLeast_sInf_univ_of_isGLB {A : Type u} [Preorder A] [InfSet A]
    (hInf : ∀ s : Set A, IsGLB s (sInf s)) :
    IsLeast (Set.univ : Set A) (sInf (Set.univ : Set A)) :=
  ⟨trivial, fun _ hx ↦ (hInf Set.univ).1 hx⟩

/-- Binary meet distributes over arbitrary suprema in any generalized Heyting algebra with least
upper bounds and greatest lower bounds, confirming the complete Heyting algebra law. -/
theorem inf_sSup_eq_of_completeGeneralizedHeyting {A : Type u} [GeneralizedHeytingAlgebra A]
    [SupSet A] [InfSet A] (hSup : ∀ s : Set A, IsLUB s (sSup s))
    (hInf : ∀ s : Set A, IsGLB s (sInf s)) (a : A) (s : Set A) :
    a ⊓ sSup s = sSup ((fun b ↦ a ⊓ b) '' s) := by
  let _ : Order.Frame A := frameOfCompleteGeneralizedHeyting hSup hInf
  rw [inf_sSup_eq, sSup_image]

/-- In any complete Heyting algebra `A`, $\bigwedge_{x \in A} x$ equals `⊥`. -/
theorem iInf_all_eq_bot (A : Type u) [Order.Frame A] : (⨅ x : A, x) = ⊥ :=
  le_bot_iff.mp (iInf_le (fun x : A ↦ x) ⊥)

/-- In any complete Heyting algebra `A`, $\bigwedge_{x \in A} x$ is the least element of `A`. -/
theorem isLeast_iInf_all (A : Type u) [Order.Frame A] :
    IsLeast (Set.univ : Set A) (⨅ x : A, x) := by
  rw [iInf_all_eq_bot]; exact ⟨trivial, fun _ _ ↦ bot_le⟩

/-- In any complete $C_\omega$-structure `S` over a frame `A`, the negation set of the first
element $0 = \bigwedge_{x \in A} x$ is `{⊤}`. -/
theorem negSet_iInf_all_eq_singleton_top {A : Type u} [Order.Frame A] (S : FidelStructure A) :
    S.negSet (⨅ x : A, x) = {⊤} := by
  rw [iInf_all_eq_bot]; exact S.negSet_bot_eq_singleton_top

/-- In any complete $C_\omega$-structure `S` over a frame `A`, the first element
$0 = \bigwedge_{x \in A} x$ belongs to $N_1 = \mathrm{negSet}(\top)$. -/
theorem iInf_all_mem_negSet_top {A : Type u} [Order.Frame A] (S : FidelStructure A) :
    (⨅ x : A, x) ∈ S.negSet ⊤ := by
  rw [iInf_all_eq_bot]; exact S.bot_mem_negSet_top

/-! ### Transfinite Cumulative Hierarchy, Ordinal Rank, and Induction Principles -/

section Hierarchy

variable {A : Type v}

/-- Transfinite stage $\mathbf{V}_\xi^{\langle \mathbf{A}, N \rangle}$ of names of ordinal rank
strictly below `ξ`. The stage depends solely on the carrier type `A` and is independent of both
the algebraic operations on `A` and the Fidel negation family `N`. -/
def hvStage (A : Type v) (ξ : Ordinal.{u}) : Set (BVSet.{u, v} A) := {x | x.rank < ξ}

/-- Definitional unfolding of `hvStage`. -/
theorem hvStage_def (A : Type v) (ξ : Ordinal.{u}) :
    hvStage.{u, v} A ξ = {x | x.rank < ξ} := by rfl

/-- Membership in `hvStage A ξ` holds iff `x.rank < ξ`. -/
@[simp, grind =] theorem mem_hvStage_rank_iff {ξ : Ordinal.{u}} {x : BVSet.{u, v} A} :
    x ∈ hvStage.{u, v} A ξ ↔ x.rank < ξ := by exact Iff.rfl

/-- Recursive characterization of cumulative stages: `x ∈ hvStage A ξ` iff there is an earlier
stage `ζ < ξ` containing all immediate constituents `x.elem i` for `i : x.dom`. -/
theorem mem_hvStage_iff {ξ : Ordinal.{u}} {x : BVSet.{u, v} A} :
    x ∈ hvStage.{u, v} A ξ ↔ ∃ ζ < ξ, ∀ i : x.dom, x.elem i ∈ hvStage.{u, v} A ζ := by
  rw [mem_hvStage_rank_iff]
  refine ⟨fun hx ↦ ⟨x.rank, hx, fun i ↦ BVSet.rank_elem_lt x i⟩, fun ⟨ζ, hζξ, hdom⟩ ↦ ?_⟩
  rw [BVSet.rank_def]
  exact lt_of_le_of_lt (Ordinal.iSup_le fun i ↦ Order.succ_le_iff.mpr (hdom i)) hζξ

/-- The initial stage `hvStage A 0` is empty. -/
@[simp, grind =] theorem hvStage_zero (A : Type v) : hvStage.{u, v} A 0 = ∅ := by
  ext x; simp [mem_hvStage_rank_iff]

/-- Successor-stage characterization: `x ∈ hvStage A (Order.succ ξ)` iff every constituent of `x`
lies in `hvStage A ξ`. -/
theorem mem_hvStage_succ_iff {ξ : Ordinal.{u}} {x : BVSet.{u, v} A} :
    x ∈ hvStage.{u, v} A (Order.succ ξ) ↔ ∀ i : x.dom, x.elem i ∈ hvStage.{u, v} A ξ := by
  rw [mem_hvStage_rank_iff, Order.lt_succ_iff, BVSet.rank_def, Ordinal.iSup_le_iff]
  exact forall_congr' fun _ ↦ Order.succ_le_iff.trans mem_hvStage_rank_iff.symm

/-- Cumulative stages are monotone with respect to the ordinal index. -/
theorem hvStage_mono {ξ η : Ordinal.{u}} (hξη : ξ ≤ η) :
    hvStage.{u, v} A ξ ⊆ hvStage.{u, v} A η := by
  intro _ hx; rw [mem_hvStage_rank_iff] at hx ⊢; exact lt_of_lt_of_le hx hξη

/-- Every name `x` belongs to the successor stage `hvStage A (Order.succ x.rank)`. -/
theorem mem_hvStage_succ_rank (x : BVSet.{u, v} A) : x ∈ hvStage A (Order.succ x.rank) := by
  rw [mem_hvStage_rank_iff]; exact Order.lt_succ x.rank

/-- Every name in `BVSet A` appears at some ordinal stage. -/
theorem exists_mem_hvStage (x : BVSet.{u, v} A) : ∃ ξ : Ordinal.{u}, x ∈ hvStage.{u, v} A ξ :=
  ⟨Order.succ x.rank, mem_hvStage_succ_rank x⟩

/-- Exhaustiveness: the union of `hvStage A ξ` over all ordinals `ξ` equals `Set.univ`. -/
theorem iUnion_hvStage (A : Type v) : (⋃ ξ : Ordinal.{u}, hvStage.{u, v} A ξ) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_mem_hvStage x)

/-- `x.rank` is the least ordinal `ξ` such that every constituent of `x` is in `hvStage A ξ`. -/
theorem isLeast_forall_mem_hvStage (x : BVSet.{u, v} A) :
    IsLeast {ξ : Ordinal.{u} | ∀ i : x.dom, x.elem i ∈ hvStage.{u, v} A ξ} x.rank := by
  refine ⟨fun i ↦ mem_hvStage_rank_iff.mpr (BVSet.rank_elem_lt x i), fun ξ hξ ↦ ?_⟩
  rw [BVSet.rank_def]
  exact Ordinal.iSup_le fun i ↦ Order.succ_le_iff.mpr (mem_hvStage_rank_iff.mp (hξ i))

/-- Infimum characterization of `BVSet.rank` as the least stage containing `dom(x)`. -/
theorem sInf_forall_mem_hvStage (x : BVSet.{u, v} A) :
    sInf {ξ : Ordinal.{u} | ∀ i : x.dom, x.elem i ∈ hvStage.{u, v} A ξ} = x.rank :=
  (isLeast_forall_mem_hvStage x).csInf_eq

/-- Stage-membership rank of `x`, defined as the least ordinal `ξ` with `x ∈ hvStage A ξ`. -/
noncomputable def hvStageRank (x : BVSet.{u, v} A) : Ordinal.{u} :=
  sInf {ξ : Ordinal.{u} | x ∈ hvStage.{u, v} A ξ}

/-- Definitional unfolding of `hvStageRank`. -/
theorem hvStageRank_def (x : BVSet.{u, v} A) :
    hvStageRank x = sInf {ξ : Ordinal.{u} | x ∈ hvStage.{u, v} A ξ} := by rfl

/-- `Order.succ x.rank` is the least ordinal `ξ` with `x ∈ hvStage A ξ`. -/
theorem isLeast_mem_hvStage (x : BVSet.{u, v} A) :
    IsLeast {ξ : Ordinal.{u} | x ∈ hvStage.{u, v} A ξ} (Order.succ x.rank) :=
  ⟨mem_hvStage_succ_rank x, fun _ hξ ↦ Order.succ_le_iff.mpr (mem_hvStage_rank_iff.mp hξ)⟩

/-- The stage-membership rank `hvStageRank x` equals `Order.succ x.rank`. -/
@[simp, grind =] theorem hvStageRank_eq_succ_rank (x : BVSet.{u, v} A) :
    hvStageRank x = Order.succ x.rank := by
  rw [hvStageRank_def]; exact (isLeast_mem_hvStage x).csInf_eq

/-- Comparing stage-membership ranks is equivalent to comparing syntactic ranks. -/
theorem hvStageRank_lt_iff {x y : BVSet.{u, v} A} :
    hvStageRank x < hvStageRank y ↔ x.rank < y.rank := by simp

/-- Canonical name of exact ordinal rank `ξ` built using a fixed weight `a : A`. -/
noncomputable def ordinalRankWitness (a : A) (ξ : Ordinal.{u}) : BVSet.{u, v} A :=
  ⟨ξ.ToType, fun i ↦ ordinalRankWitness a (Ordinal.ToType.toOrd i).1, fun _ ↦ a⟩
termination_by ξ
decreasing_by exact (Ordinal.ToType.toOrd i).2

/-- Definitional unfolding of `ordinalRankWitness`. -/
theorem ordinalRankWitness_def (a : A) (ξ : Ordinal.{u}) :
    ordinalRankWitness a ξ =
      ⟨ξ.ToType, fun i ↦ ordinalRankWitness a (Ordinal.ToType.toOrd i).1, fun _ ↦ a⟩ := by
  rw [ordinalRankWitness]

/-- For every weight `a : A` and ordinal `ξ`, `ordinalRankWitness a ξ` has rank `ξ`. -/
@[simp, grind =] theorem rank_ordinalRankWitness (a : A) (ξ : Ordinal.{u}) :
    (ordinalRankWitness a ξ).rank = ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rw [ordinalRankWitness_def, BVSet.rank_mk]
    refine le_antisymm (Ordinal.iSup_le fun i ↦ ?_) (le_of_forall_lt fun ζ hζ ↦ ?_)
    · rw [ih (Ordinal.ToType.toOrd i).1 (Ordinal.ToType.toOrd i).2]
      exact Order.succ_le_iff.mpr (Ordinal.ToType.toOrd i).2
    · let i : ξ.ToType := Ordinal.ToType.mk ⟨ζ, hζ⟩
      have hi : (Ordinal.ToType.toOrd i).1 = ζ := by simp [i]
      refine lt_of_lt_of_le
        (b := Order.succ ((ordinalRankWitness a (Ordinal.ToType.toOrd i).1).rank)) ?_
        (Ordinal.le_iSup (fun j : ξ.ToType ↦
          Order.succ ((ordinalRankWitness a (Ordinal.ToType.toOrd j).1).rank)) i)
      rw [ih (Ordinal.ToType.toOrd i).1 (Ordinal.ToType.toOrd i).2, hi]
      exact Order.lt_succ ζ

/-- Over any nonempty carrier `A`, cumulative stages strictly grow at every ordinal step:
`hvStage A ξ ⊂ hvStage A η ↔ ξ < η`. -/
theorem hvStage_ssubset_hvStage_iff [Nonempty A] {ξ η : Ordinal.{u}} :
    hvStage.{u, v} A ξ ⊂ hvStage.{u, v} A η ↔ ξ < η := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨fun hss ↦ by_contra fun hnot ↦ hss.2 (hvStage_mono (le_of_not_gt hnot)), fun hlt ↦ ?_⟩
  refine ⟨hvStage_mono hlt.le, fun hsub ↦ ?_⟩
  have hmem : ordinalRankWitness a ξ ∈ hvStage.{u, v} A η := by
    rw [mem_hvStage_rank_iff, rank_ordinalRankWitness]; exact hlt
  have hmem' := hsub hmem
  rw [mem_hvStage_rank_iff, rank_ordinalRankWitness] at hmem'
  exact lt_irrefl ξ hmem'

/-- The strict syntactic rank relation `y.rank < x.rank` on `BVSet A` is well-founded. -/
theorem wellFounded_bvSet_rank (A : Type v) :
    WellFounded (fun y x : BVSet.{u, v} A ↦ y.rank < x.rank) :=
  InvImage.wf BVSet.rank wellFounded_lt

/-- Principle of induction on syntactic ordinal rank for properties of set names in `BVSet A`. -/
theorem bvSet_rank_induction {Ψ : BVSet.{u, v} A → Prop}
    (hΨ : ∀ x : BVSet.{u, v} A, (∀ y : BVSet.{u, v} A, y.rank < x.rank → Ψ y) → Ψ x)
    (x : BVSet.{u, v} A) : Ψ x :=
  (wellFounded_bvSet_rank A).induction x hΨ

/-- Principle of induction on stage-membership rank `hvStageRank` for properties of set names. -/
theorem bvSet_hvStageRank_induction {Ψ : BVSet.{u, v} A → Prop}
    (hΨ : ∀ x : BVSet.{u, v} A,
      (∀ y : BVSet.{u, v} A, hvStageRank y < hvStageRank x → Ψ y) → Ψ x)
    (x : BVSet.{u, v} A) : Ψ x :=
  bvSet_rank_induction (fun z ih ↦ hΨ z fun y hy ↦ ih y (hvStageRank_lt_iff.mp hy)) x

/-- Constituent Induction Principle (IP) in `BVSet A`: if `Ψ x` follows whenever `Ψ (x.elem i)`
holds for every constituent `i : x.dom`, then `Ψ x` holds for all `x : BVSet A`. Derived directly
from rank induction since `(x.elem i).rank < x.rank`. -/
theorem bvSet_constituent_induction {Ψ : BVSet.{u, v} A → Prop}
    (hΨ : ∀ x : BVSet.{u, v} A, (∀ i : x.dom, Ψ (x.elem i)) → Ψ x) (x : BVSet.{u, v} A) : Ψ x :=
  bvSet_rank_induction (fun z ih ↦ hΨ z fun i ↦ ih (z.elem i) (BVSet.rank_elem_lt z i)) x

end Hierarchy

/-! ### Fidel Set Valuations, Leibniz's Law, and Core Constructors -/

/-- A **Fidel set valuation** into a complete Fidel structure `S : FidelStructure A` over a frame
`A : Type v` interprets closed sentences in `SetFormula (BVSet.{u, v} A) 0` via Heyting equality
and membership, frame connectives, universe suprema/infima for quantifiers, and Fidel negation
`v (¬φ) ∈ S.negSet (v φ)` with double-negation contraction `v (¬¬φ) ≤ v φ`. -/
structure FidelSetValuation {A : Type v} [Order.Frame A] (S : FidelStructure A) :
    Type (max (u + 1) v) where
  /-- Underlying truth assignment on closed sentences with parameters in `BVSet.{u, v} A`. -/
  toFun : SetFormula (BVSet.{u, v} A) 0 → A
  /-- Evaluation of atomic equality `t₁ ≈ t₂`. -/
  map_eq' : ∀ t₁ t₂ : SetTerm (BVSet.{u, v} A) 0,
    toFun (.eq t₁ t₂) = hvEq t₁.paramOfZero t₂.paramOfZero
  /-- Evaluation of atomic membership `t₁ ∈ t₂`. -/
  map_mem' : ∀ t₁ t₂ : SetTerm (BVSet.{u, v} A) 0,
    toFun (.mem t₁ t₂) = hvMem t₁.paramOfZero t₂.paramOfZero
  /-- Preservation of binary conjunction. -/
  map_and' : ∀ φ ψ, toFun (.and φ ψ) = toFun φ ⊓ toFun ψ
  /-- Preservation of binary disjunction. -/
  map_or' : ∀ φ ψ, toFun (.or φ ψ) = toFun φ ⊔ toFun ψ
  /-- Preservation of Heyting implication. -/
  map_imp' : ∀ φ ψ, toFun (.imp φ ψ) = toFun φ ⇨ toFun ψ
  /-- Existential quantification evaluates to the universe supremum over `BVSet A`. -/
  map_ex' : ∀ φ : SetFormula (BVSet.{u, v} A) 1,
    toFun (.ex φ) = ⨆ x : BVSet.{u, v} A, toFun (φ.inst1 x)
  /-- Universal quantification evaluates to the universe infimum over `BVSet A`. -/
  map_all' : ∀ φ : SetFormula (BVSet.{u, v} A) 1,
    toFun (.all φ) = ⨅ x : BVSet.{u, v} A, toFun (φ.inst1 x)
  /-- Fidel negation admissibility: `v (¬φ) ∈ S.negSet (v φ)`. -/
  map_neg_mem' : ∀ φ, toFun (.neg φ) ∈ S.negSet (toFun φ)
  /-- Double-negation contraction: `v (¬¬φ) ≤ v φ`. -/
  map_neg_neg_le' : ∀ φ, toFun (.neg (.neg φ)) ≤ toFun φ

namespace FidelSetValuation

section Basic

variable {A : Type v} [Order.Frame A] {S : FidelStructure A}

/-- Function coercion for `FidelSetValuation`. -/
instance instDFunLike :
    DFunLike (FidelSetValuation.{u, v} S) (SetFormula (BVSet.{u, v} A) 0) (fun _ ↦ A) where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by cases v₁; cases v₂; congr

/-- Underlying function `v.toFun` agrees with function coercion `⇑v`. -/
@[simp, grind =] lemma toFun_eq_coe (v : FidelSetValuation.{u, v} S) : v.toFun = ⇑v := rfl

/-- Extensionality for Fidel set valuations. -/
@[ext] theorem ext {v₁ v₂ : FidelSetValuation.{u, v} S} (h : ∀ φ, v₁ φ = v₂ φ) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- Evaluation of atomic equality `t₁ ≈ t₂` as `hvEq`. -/
@[simp, grind =] theorem map_eq (v : FidelSetValuation.{u, v} S)
    (t₁ t₂ : SetTerm (BVSet.{u, v} A) 0) :
    v (.eq t₁ t₂) = hvEq t₁.paramOfZero t₂.paramOfZero := v.map_eq' t₁ t₂

/-- Evaluation of atomic membership `t₁ ∈ t₂` as `hvMem`. -/
@[simp, grind =] theorem map_mem (v : FidelSetValuation.{u, v} S)
    (t₁ t₂ : SetTerm (BVSet.{u, v} A) 0) :
    v (.mem t₁ t₂) = hvMem t₁.paramOfZero t₂.paramOfZero := v.map_mem' t₁ t₂

/-- Evaluation of conjunction `φ ∧ ψ`. -/
@[simp, grind =] theorem map_and (v : FidelSetValuation.{u, v} S)
    (φ ψ : SetFormula (BVSet.{u, v} A) 0) : v (.and φ ψ) = v φ ⊓ v ψ := v.map_and' φ ψ

/-- Evaluation of disjunction `φ ∨ ψ`. -/
@[simp, grind =] theorem map_or (v : FidelSetValuation.{u, v} S)
    (φ ψ : SetFormula (BVSet.{u, v} A) 0) : v (.or φ ψ) = v φ ⊔ v ψ := v.map_or' φ ψ

/-- Evaluation of Heyting implication `φ → ψ`. -/
@[simp, grind =] theorem map_imp (v : FidelSetValuation.{u, v} S)
    (φ ψ : SetFormula (BVSet.{u, v} A) 0) : v (.imp φ ψ) = v φ ⇨ v ψ := v.map_imp' φ ψ

/-- Evaluation of bi-implication `φ ↔ ψ`. -/
@[simp, grind =] theorem map_biimp (v : FidelSetValuation.{u, v} S)
    (φ ψ : SetFormula (BVSet.{u, v} A) 0) :
    v (biimp φ ψ) = (v φ ⇨ v ψ) ⊓ (v ψ ⇨ v φ) := by
  simp [biimp_def]

/-- Existential quantification evaluates to the universe supremum over `BVSet A`. -/
theorem map_ex (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (.ex φ) = ⨆ x : BVSet.{u, v} A, v (φ.inst1 x) := v.map_ex' φ

/-- Universal quantification evaluates to the universe infimum over `BVSet A`. -/
theorem map_all (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (.all φ) = ⨅ x : BVSet.{u, v} A, v (φ.inst1 x) := v.map_all' φ

/-- Fidel negation admissibility: `v (¬φ) ∈ S.negSet (v φ)`. -/
theorem map_neg_mem (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 0) :
    v (.neg φ) ∈ S.negSet (v φ) := v.map_neg_mem' φ

/-- Double-negation contraction: `v (¬¬φ) ≤ v φ`. -/
theorem map_neg_neg_le (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 0) :
    v (.neg (.neg φ)) ≤ v φ := v.map_neg_neg_le' φ

/-- Evaluation of an existentially quantified formula closed by parameter assignment `ρ`. -/
@[simp] theorem eval_close_ex (v : FidelSetValuation.{u, v} S) {n : ℕ}
    (ρ : Fin n → BVSet.{u, v} A) (φ : SetFormula (BVSet.{u, v} A) (n + 1)) :
    v ((SetFormula.ex φ).close ρ) = ⨆ x : BVSet.{u, v} A, v (φ.close (Fin.cases x ρ)) := by
  rw [close_def, subst_ex, map_ex]
  exact iSup_congr fun x ↦ by rw [inst1_subst_liftSubst]

/-- Evaluation of a universally quantified formula closed by parameter assignment `ρ`. -/
@[simp] theorem eval_close_all (v : FidelSetValuation.{u, v} S) {n : ℕ}
    (ρ : Fin n → BVSet.{u, v} A) (φ : SetFormula (BVSet.{u, v} A) (n + 1)) :
    v ((SetFormula.all φ).close ρ) = ⨅ x : BVSet.{u, v} A, v (φ.close (Fin.cases x ρ)) := by
  rw [close_def, subst_all, map_all]
  exact iInf_congr fun x ↦ by rw [inst1_subst_liftSubst]

/-- Satisfaction relation `v ⊨ φ` (`v φ = ⊤`) for closed sentences `φ`. -/
@[expose] def Models (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 0) :
    Prop :=
  v φ = ⊤

/-- Definitional unfolding of `FidelSetValuation.Models`. -/
lemma models_def (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 0) :
    v.Models φ = (v φ = ⊤) := rfl

/-- Satisfaction `v.Models φ` holds iff `v φ = ⊤`. -/
@[grind =] theorem models_iff {v : FidelSetValuation.{u, v} S}
    {φ : SetFormula (BVSet.{u, v} A) 0} : v.Models φ ↔ v φ = ⊤ := Iff.rfl

/-- **Leibniz's Law** for a Fidel set valuation `v`:
for every one-variable formula `φ(x)` and all `x, y : BVSet A`,
`⟦x = y⟧_A ⊓ v (φ(x)) ≤ v (φ(y))`. -/
@[expose] def IsLeibniz (v : FidelSetValuation.{u, v} S) : Prop :=
  ∀ (φ : SetFormula (BVSet.{u, v} A) 1) (x y : BVSet.{u, v} A),
    hvEq x y ⊓ v (φ.inst1 x) ≤ v (φ.inst1 y)

/-- Definitional unfolding of `FidelSetValuation.IsLeibniz`. -/
lemma isLeibniz_def (v : FidelSetValuation.{u, v} S) :
    v.IsLeibniz = (∀ (φ : SetFormula (BVSet.{u, v} A) 1) (x y : BVSet.{u, v} A),
      hvEq x y ⊓ v (φ.inst1 x) ≤ v (φ.inst1 y)) := rfl

/-- Characterization of `FidelSetValuation.IsLeibniz`. -/
@[grind =] theorem isLeibniz_iff {v : FidelSetValuation.{u, v} S} :
    v.IsLeibniz ↔ ∀ (φ : SetFormula (BVSet.{u, v} A) 1) (x y : BVSet.{u, v} A),
      hvEq x y ⊓ v (φ.inst1 x) ≤ v (φ.inst1 y) := Iff.rfl

/-- Implicational form of Leibniz's law: `⟦x = y⟧_A ≤ v (φ[x]) ⇨ v (φ[y])`. -/
theorem IsLeibniz.le_himp {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    (φ : SetFormula (BVSet.{u, v} A) 1) (x y : BVSet.{u, v} A) :
    hvEq x y ≤ v (φ.inst1 x) ⇨ v (φ.inst1 y) :=
  le_himp_iff.2 (hv φ x y)

/-- Leibniz valuations agree on names with `⟦x = y⟧_A = ⊤`. -/
theorem IsLeibniz.eq_of_hvEq_top {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    (φ : SetFormula (BVSet.{u, v} A) 1) {x y : BVSet.{u, v} A} (hxy : hvEq x y = ⊤) :
    v (φ.inst1 x) = v (φ.inst1 y) := by
  refine le_antisymm ?_ ?_
  · calc v (φ.inst1 x) = hvEq x y ⊓ v (φ.inst1 x) := by rw [hxy, top_inf_eq]
      _ ≤ v (φ.inst1 y) := hv φ x y
  · calc v (φ.inst1 y) = hvEq y x ⊓ v (φ.inst1 y) := by rw [hvEq_symm, hxy, top_inf_eq]
      _ ≤ v (φ.inst1 x) := hv φ y x

/-- Every formula defines an `A`-extensional map under a Leibniz valuation. -/
theorem IsLeibniz.isHVExtensional {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    (φ : SetFormula (BVSet.{u, v} A) 1) : IsHVExtensional (fun x ↦ v (φ.inst1 x)) :=
  fun x y ↦ hv φ x y

/-- Leibniz congruence for an `(n + 1)`-ary formula closed under a parameter extension
`Fin.cases x ρ`. -/
theorem IsLeibniz.close_cases {v : FidelSetValuation.{u, v} S} (hv : v.IsLeibniz)
    {n : ℕ} (ρ : Fin n → BVSet.{u, v} A) (φ : SetFormula (BVSet.{u, v} A) (n + 1))
    (x y : BVSet.{u, v} A) :
    hvEq x y ⊓ v (φ.close (Fin.cases x ρ)) ≤ v (φ.close (Fin.cases y ρ)) := by
  let ψ : SetFormula (BVSet.{u, v} A) 1 :=
    φ.subst (SetTerm.liftSubst (fun i ↦ .param (ρ i)))
  have h := hv ψ x y
  rwa [inst1_subst_liftSubst, inst1_subst_liftSubst] at h

/-- Every Fidel set valuation validates excluded middle `v (φ ∨ ¬φ) = ⊤`. -/
theorem map_or_neg (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 0) :
    v (.or φ (.neg φ)) = ⊤ := by
  rw [map_or]; exact S.sup_eq_top_of_mem (v.map_neg_mem φ)

/-- Every Fidel set valuation validates double-negation elimination `v (¬¬φ → φ) = ⊤`. -/
theorem map_neg_neg_imp (v : FidelSetValuation.{u, v} S) (φ : SetFormula (BVSet.{u, v} A) 0) :
    v (.imp (.neg (.neg φ)) φ) = ⊤ := by
  rw [map_imp, himp_eq_top_iff]; exact v.map_neg_neg_le φ

end Basic

section Constructors

private def standardEvalFun {A : Type v} [Order.Frame A] :
    (φ : SetFormula (BVSet.{u, v} A) 0) → A
  | .eq t₁ t₂ => hvEq t₁.paramOfZero t₂.paramOfZero
  | .mem t₁ t₂ => hvMem t₁.paramOfZero t₂.paramOfZero
  | .and φ ψ => standardEvalFun φ ⊓ standardEvalFun ψ
  | .or φ ψ => standardEvalFun φ ⊔ standardEvalFun ψ
  | .imp φ ψ => standardEvalFun φ ⇨ standardEvalFun ψ
  | .ex φ => ⨆ x : BVSet.{u, v} A, standardEvalFun (φ.inst1 x)
  | .all φ => ⨅ x : BVSet.{u, v} A, standardEvalFun (φ.inst1 x)
  | .neg (.neg φ) => standardEvalFun φ
  | .neg _ => ⊤
termination_by φ => φ.size

private lemma standardEvalFun_neg_of_ne_neg {A : Type v} [Order.Frame A]
    {φ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ ψ, φ ≠ .neg ψ) :
    standardEvalFun (.neg φ) = ⊤ := by
  cases φ with
  | neg ψ => exact absurd rfl (hne ψ)
  | eq _ _ | mem _ _ | and _ _ | or _ _ | imp _ _ | ex _ | all _ =>
      rw [standardEvalFun]; exact fun ψ h ↦ hne ψ h

private lemma standardEvalFun_negPow {A : Type v} [Order.Frame A]
    {χ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ ψ, χ ≠ .neg ψ) :
    ∀ k : ℕ, standardEvalFun (negPow k χ) = if k % 2 = 0 then standardEvalFun χ else ⊤
  | 0 => by simp
  | 1 => by simp [standardEvalFun_neg_of_ne_neg hne]
  | k + 2 => by
      have ih := standardEvalFun_negPow hne k
      change standardEvalFun (.neg (.neg (negPow k χ))) = _
      rw [standardEvalFun.eq_def]; simpa using ih

/-- The **standard parity Fidel set valuation** into any complete Fidel structure `S` satisfying
`∀ x, ⊤ ∈ S.negSet x` and `S.negSet ⊤ = Set.univ` (in particular, any saturated structure). -/
def standard {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ) :
    FidelSetValuation.{u, v} S where
  toFun := standardEvalFun
  map_eq' _ _ := by rw [standardEvalFun]
  map_mem' _ _ := by rw [standardEvalFun]
  map_and' _ _ := by rw [standardEvalFun]
  map_or' _ _ := by rw [standardEvalFun]
  map_imp' _ _ := by rw [standardEvalFun]
  map_ex' _ := by rw [standardEvalFun]
  map_all' _ := by rw [standardEvalFun]
  map_neg_mem' φ := by
    let k := φ.negCount
    let χ := φ.unneg
    have hne : ∀ ψ, χ ≠ .neg ψ := unneg_ne_neg φ
    have hde : φ = negPow k χ := (negPow_unneg φ).symm
    have h1 := standardEvalFun_negPow hne k
    have h2 := standardEvalFun_negPow hne (k + 1)
    rw [← hde] at h1
    change standardEvalFun (.neg (negPow k χ)) = _ at h2
    rw [← hde] at h2; rw [h1, h2]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1, htop]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, huniv]
  map_neg_neg_le' φ := by
    change standardEvalFun (.neg (.neg φ)) ≤ standardEvalFun φ
    rw [standardEvalFun]

/-- On any non-negated sentence `φ`, `standard S` assigns truth value `⊤` to `¬φ`. -/
theorem standard_neg_of_ne_neg {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    {φ : SetFormula (BVSet.{u, v} A) 0} (hne : ∀ ψ, φ ≠ .neg ψ) :
    standard.{u, v} S htop huniv (.neg φ) = ⊤ :=
  standardEvalFun_neg_of_ne_neg hne

/-- Double negation acts identically under `standard S`. -/
@[simp] theorem standard_neg_neg {A : Type v} [Order.Frame A] (S : FidelStructure A)
    (htop : ∀ x : A, ⊤ ∈ S.negSet x) (huniv : S.negSet ⊤ = Set.univ)
    (φ : SetFormula (BVSet.{u, v} A) 0) :
    standard.{u, v} S htop huniv (.neg (.neg φ)) = standard.{u, v} S htop huniv φ := by
  change standardEvalFun (.neg (.neg φ)) = standardEvalFun φ
  rw [standardEvalFun]

private def booleanEvalFun {B : Type v} [CompleteBooleanAlgebra B] :
    SetFormula (BVSet.{u, v} B) 0 → B
  | .eq t₁ t₂ => hvEq t₁.paramOfZero t₂.paramOfZero
  | .mem t₁ t₂ => hvMem t₁.paramOfZero t₂.paramOfZero
  | .and φ ψ => booleanEvalFun φ ⊓ booleanEvalFun ψ
  | .or φ ψ => booleanEvalFun φ ⊔ booleanEvalFun ψ
  | .imp φ ψ => booleanEvalFun φ ⇨ booleanEvalFun ψ
  | .neg φ => (booleanEvalFun φ)ᶜ
  | .ex φ => ⨆ x : BVSet.{u, v} B, booleanEvalFun (φ.inst1 x)
  | .all φ => ⨅ x : BVSet.{u, v} B, booleanEvalFun (φ.inst1 x)
termination_by φ => φ.size

/-- Canonical Boolean-valued set valuation into `FidelStructure.boolean B`. -/
def boolean (B : Type v) [CompleteBooleanAlgebra B] :
    FidelSetValuation.{u, v} (FidelStructure.boolean B) where
  toFun := booleanEvalFun
  map_eq' _ _ := by rw [booleanEvalFun]
  map_mem' _ _ := by rw [booleanEvalFun]
  map_and' _ _ := by rw [booleanEvalFun]
  map_or' _ _ := by rw [booleanEvalFun]
  map_imp' _ _ := by rw [booleanEvalFun]
  map_ex' _ := by rw [booleanEvalFun]
  map_all' _ := by rw [booleanEvalFun]
  map_neg_mem' φ := by
    change booleanEvalFun (.neg φ) ∈ (FidelStructure.boolean B).negSet (booleanEvalFun φ)
    rw [booleanEvalFun, FidelStructure.mem_boolean_negSet_iff]
  map_neg_neg_le' φ := by
    change booleanEvalFun (.neg (.neg φ)) ≤ booleanEvalFun φ
    rw [booleanEvalFun, booleanEvalFun, compl_compl]

/-- Negation under `boolean B` is Boolean complement. -/
@[simp] theorem boolean_neg {B : Type v} [CompleteBooleanAlgebra B]
    (φ : SetFormula (BVSet.{u, v} B) 0) :
    boolean.{u, v} B (.neg φ) = (boolean.{u, v} B φ)ᶜ := by
  change booleanEvalFun (.neg φ) = (booleanEvalFun φ)ᶜ
  rw [booleanEvalFun]

private lemma iInf_hvEq_fin_cases {A : Type v} [Order.Frame A] {n : ℕ} (x : BVSet.{u, v} A)
    (ρ₁ ρ₂ : Fin n → BVSet.{u, v} A) :
    (⨅ j : Fin (n + 1), hvEq (Fin.cases x ρ₁ j) (Fin.cases x ρ₂ j)) =
      ⨅ i : Fin n, hvEq (ρ₁ i) (ρ₂ i) :=
  le_antisymm (le_iInf fun i ↦ iInf_le _ i.succ)
    (le_iInf fun j ↦ Fin.cases (by simp) (fun i ↦ iInf_le _ i) j)

private lemma close_singleton {P : Type*} (x : P) (φ : SetFormula P 1) :
    φ.close ![x] = φ.inst1 x := by
  rw [close_def, inst1_def, inst_def]; congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Closing a formula `ψ` whose outer constructor is not `.neg` never produces a negated
sentence `.neg θ`. -/
theorem close_ne_neg {P : Type*} {n : ℕ} (ρ : Fin n → P) {ψ : SetFormula P n}
    (hψ : ∀ θ, ψ ≠ .neg θ) (θ : SetFormula P 0) : ψ.close ρ ≠ .neg θ := by
  intro h
  cases ψ with
  | neg χ => exact absurd rfl (hψ χ)
  | _ => simp [close_def] at h

/-- Reduction principle for proving `v.IsLeibniz`: it suffices to verify the congruence inequality
`(⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ v ((SetFormula.neg ψ).close ρ₁) ≤ v ((SetFormula.neg ψ).close ρ₂)`
for negated formulas assuming congruence for all formulas of size at most `ψ.size`. -/
theorem isLeibniz_of_neg_step {A : Type v} [Order.Frame A] {S : FidelStructure A}
    (v : FidelSetValuation.{u, v} S)
    (hneg : ∀ (m : ℕ) {n : ℕ} (ψ : SetFormula (BVSet.{u, v} A) n), ψ.size ≤ m →
      (∀ {k : ℕ} (θ : SetFormula (BVSet.{u, v} A) k) (σ₁ σ₂ : Fin k → BVSet.{u, v} A),
        θ.size ≤ m → (⨅ i, hvEq (σ₁ i) (σ₂ i)) ⊓ v (θ.close σ₁) ≤ v (θ.close σ₂)) →
      ∀ (ρ₁ ρ₂ : Fin n → BVSet.{u, v} A),
        (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ v ((SetFormula.neg ψ).close ρ₁) ≤
          v ((SetFormula.neg ψ).close ρ₂)) :
    v.IsLeibniz := by
  have hmain : ∀ (m : ℕ) {n : ℕ} (φ : SetFormula (BVSet.{u, v} A) n), φ.size ≤ m →
      ∀ (ρ₁ ρ₂ : Fin n → BVSet.{u, v} A),
        (⨅ i : Fin n, hvEq (ρ₁ i) (ρ₂ i)) ⊓ v (φ.close ρ₁) ≤ v (φ.close ρ₂) := by
    intro m
    induction m with
    | zero => intro n φ hm _ _; exact absurd (hm.trans_lt (size_pos φ)).ne (by omega)
    | succ m ih =>
      intro n φ hm ρ₁ ρ₂
      have term_eq (t : SetTerm (BVSet.{u, v} A) n) :
          (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ≤ hvEq (t.eval ρ₁ id) (t.eval ρ₂ id) := by
        cases t with | bvar i => exact iInf_le _ i | param _ => simp
      cases φ with
      | eq t₁ t₂ =>
        simp only [close_eq, map_eq, SetTerm.paramOfZero_param]
        have ht : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ hvEq (t₁.eval ρ₁ id) (t₂.eval ρ₁ id) ≤
            hvEq (t₁.eval ρ₂ id) (t₂.eval ρ₁ id) :=
          (inf_le_inf_right _ (by rw [hvEq_symm]; exact term_eq t₁)).trans (hvEq_trans _ _ _)
        exact (le_inf ht (inf_le_left.trans (term_eq t₂))).trans (hvEq_trans _ _ _)
      | mem t₁ t₂ =>
        simp only [close_mem, map_mem, SetTerm.paramOfZero_param]
        have hm1 : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) ⊓ hvMem (t₁.eval ρ₁ id) (t₂.eval ρ₁ id) ≤
            hvMem (t₁.eval ρ₂ id) (t₂.eval ρ₁ id) :=
          (inf_le_inf_right _ (term_eq t₁)).trans (hvMem_congr_left _ _ _)
        exact (le_inf (inf_le_left.trans (term_eq t₂)) hm1).trans (hvMem_congr_right _ _ _)
      | and ψ₁ ψ₂ =>
        simp only [size] at hm
        simp only [close_and, map_and]
        exact le_inf ((inf_le_inf_left _ inf_le_left).trans (ih ψ₁ (by omega) ρ₁ ρ₂))
          ((inf_le_inf_left _ inf_le_right).trans (ih ψ₂ (by omega) ρ₁ ρ₂))
      | or ψ₁ ψ₂ =>
        simp only [size] at hm
        simp only [close_or, map_or, inf_sup_left]
        exact sup_le ((ih ψ₁ (by omega) ρ₁ ρ₂).trans le_sup_left)
          ((ih ψ₂ (by omega) ρ₁ ρ₂).trans le_sup_right)
      | imp ψ₁ ψ₂ =>
        simp only [size] at hm
        have hsym : (⨅ i, hvEq (ρ₁ i) (ρ₂ i)) = ⨅ i, hvEq (ρ₂ i) (ρ₁ i) :=
          iInf_congr fun i ↦ hvEq_symm _ _
        have ih₁ := ih ψ₁ (by omega) ρ₂ ρ₁
        rw [← hsym] at ih₁
        simp only [close_imp, map_imp]
        refine le_himp_iff.2 ((le_inf (inf_le_left.trans inf_le_left) ?_).trans
          (ih ψ₂ (by omega) ρ₁ ρ₂))
        exact (le_inf (inf_le_left.trans inf_le_right)
          ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans ih₁)).trans himp_inf_le
      | neg ψ =>
        simp only [size] at hm
        exact hneg m ψ (by omega) (fun θ σ₁ σ₂ hθ ↦ ih θ hθ σ₁ σ₂) ρ₁ ρ₂
      | ex ψ =>
        simp only [size] at hm
        rw [eval_close_ex, eval_close_ex, inf_iSup_eq]
        refine iSup_le fun x ↦ ?_
        have ihψ := ih ψ (by omega) (Fin.cases x ρ₁) (Fin.cases x ρ₂)
        rw [iInf_hvEq_fin_cases] at ihψ
        exact ihψ.trans (le_iSup (fun y ↦ v (ψ.close (Fin.cases y ρ₂))) x)
      | all ψ =>
        simp only [size] at hm
        rw [eval_close_all, eval_close_all]
        refine le_iInf fun x ↦ ?_
        have ihψ := ih ψ (by omega) (Fin.cases x ρ₁) (Fin.cases x ρ₂)
        rw [iInf_hvEq_fin_cases] at ihψ
        exact (inf_le_inf_left _ (iInf_le _ x)).trans ihψ
  intro φ x y
  have h := hmain φ.size φ le_rfl ![x] ![y]
  have h0 : (⨅ i : Fin 1, hvEq (![x] i) (![y] i)) = hvEq x y :=
    le_antisymm (iInf_le _ 0) (le_iInf fun i ↦ by rw [Fin.eq_zero i]; exact le_rfl)
  rwa [h0, close_singleton, close_singleton] at h

/-- Any two Fidel set valuations over the same frame `A` agree on every negation-free sentence. -/
theorem eval_eq_of_isNegFree {A : Type v} [Order.Frame A] {S₁ S₂ : FidelStructure A}
    (v₁ : FidelSetValuation.{u, v} S₁) (v₂ : FidelSetValuation.{u, v} S₂) :
    ∀ {φ : SetFormula (BVSet.{u, v} A) 0}, φ.IsNegFree → v₁ φ = v₂ φ := by
  suffices ∀ (m : ℕ) {φ : SetFormula (BVSet.{u, v} A) 0}, φ.size ≤ m → φ.IsNegFree → v₁ φ = v₂ φ by
    intro φ hφ
    exact this φ.size le_rfl hφ
  intro m
  induction m with
  | zero => intro φ hm _; exact absurd (hm.trans_lt (size_pos φ)).ne (by omega)
  | succ m ih =>
    intro φ hm hφ
    cases φ with
    | eq t₁ t₂ => simp
    | mem t₁ t₂ => simp
    | and ψ₁ ψ₂ =>
      simp only [size] at hm; simp only [map_and, ih (by omega) hφ.1, ih (by omega) hφ.2]
    | or ψ₁ ψ₂ =>
      simp only [size] at hm; simp only [map_or, ih (by omega) hφ.1, ih (by omega) hφ.2]
    | imp ψ₁ ψ₂ =>
      simp only [size] at hm; simp only [map_imp, ih (by omega) hφ.1, ih (by omega) hφ.2]
    | neg _ => exact False.elim hφ
    | ex ψ =>
      simp only [size] at hm; rw [map_ex, map_ex]
      exact iSup_congr fun x ↦ ih (by rw [size_inst1]; omega) ((isNegFree_inst1 x).2 hφ)
    | all ψ =>
      simp only [size] at hm; rw [map_all, map_all]
      exact iInf_congr fun x ↦ ih (by rw [size_inst1]; omega) ((isNegFree_inst1 x).2 hφ)

end Constructors

end FidelSetValuation

/-! ### Truth-Value Clauses, Validity, and Atomic Congruence on `FidelSetValuation` -/

section Valuation

variable {A : Type v} [Order.Frame A] {S : FidelStructure A} (v : FidelSetValuation.{u, v} S)

/-- Atomic membership truth-value clause:
$||u \in w|| = \bigvee_{j \in \mathrm{dom}(w)} (w(j) \wedge ||w_j \approx u||)$. -/
theorem eval_mem_param_eq_iSup (u w : BVSet.{u, v} A) :
    v (.mem (.param u) (.param w)) =
      ⨆ j : w.dom, w.val j ⊓ v (.eq (.param (w.elem j)) (.param u)) := by
  rw [v.map_mem, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param, BVSet.hvMem_eq_iSup]
  refine iSup_congr fun j ↦ ?_
  rw [v.map_eq, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param, BVSet.hvEq_symm]

/-- Atomic equality truth-value clause:
$||u \approx w|| = \bigwedge_{i \in \mathrm{dom}(u)} (u(i) \to ||u_i \in w||) \wedge
\bigwedge_{j \in \mathrm{dom}(w)} (w(j) \to ||w_j \in u||)$. -/
theorem eval_eq_param_eq_inf (u w : BVSet.{u, v} A) :
    v (.eq (.param u) (.param w)) =
      (⨅ i : u.dom, u.val i ⇨ v (.mem (.param (u.elem i)) (.param w))) ⊓
        (⨅ j : w.dom, w.val j ⇨ v (.mem (.param (w.elem j)) (.param u))) := by
  rw [v.map_eq, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param, BVSet.hvEq_eq_inf]
  congr 1 <;> refine iInf_congr fun _ ↦ ?_ <;>
    rw [v.map_mem, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param]

/-- Binary propositional connective clauses for `∧`, `∨`, and `→` under `FidelSetValuation`. -/
theorem eval_propositional_clauses (φ ψ : SetFormula (BVSet.{u, v} A) 0) :
    v (.and φ ψ) = v φ ⊓ v ψ ∧ v (.or φ ψ) = v φ ⊔ v ψ ∧ v (.imp φ ψ) = v φ ⇨ v ψ :=
  ⟨v.map_and φ ψ, v.map_or φ ψ, v.map_imp φ ψ⟩

/-- Paraconsistent Fidel negation clauses: $||\neg \alpha|| \in N_{||\alpha||}$ and
$||\neg\neg \alpha|| \le ||\alpha||$. -/
theorem eval_neg_clauses (α : SetFormula (BVSet.{u, v} A) 0) :
    v (.neg α) ∈ S.negSet (v α) ∧ v (.neg (.neg α)) ≤ v α :=
  ⟨v.map_neg_mem α, v.map_neg_neg_le α⟩

/-- Existential and universal quantifier clauses over `BVSet A`. -/
theorem eval_quantifier_clauses (φ : SetFormula (BVSet.{u, v} A) 1) :
    v (.ex φ) = (⨆ u : BVSet.{u, v} A, v (φ.inst1 u)) ∧
      v (.all φ) = (⨅ u : BVSet.{u, v} A, v (φ.inst1 u)) :=
  ⟨v.map_ex φ, v.map_all φ⟩

/-- Sentence validity in $\mathbf{V}^{\langle \mathbf{A}, N \rangle}$ holds iff `v φ = ⊤`. -/
theorem models_sentence_iff (φ : SetFormula (BVSet.{u, v} A) 0) : v.Models φ ↔ v φ = ⊤ :=
  v.models_iff

/-- An implication sentence `φ → ψ` is valid in `v` iff `v φ ≤ v ψ`. -/
theorem models_imp_iff_le (φ ψ : SetFormula (BVSet.{u, v} A) 0) :
    v.Models (.imp φ ψ) ↔ v φ ≤ v ψ := by rw [v.models_iff, v.map_imp, himp_eq_top_iff]

/-- A universal sentence `∀ x, φ(x)` is valid in `v` iff every instance `φ(u)` is valid in `v`. -/
theorem models_all_iff (φ : SetFormula (BVSet.{u, v} A) 1) :
    v.Models (.all φ) ↔ ∀ u : BVSet.{u, v} A, v.Models (φ.inst1 u) := by
  simp [v.models_iff, v.map_all, iInf_eq_top]

/-- Reflexivity of truth-valued equality: $||u \approx u||^{\langle \mathbf{A}, N \rangle} = 1$
for every name `u`, proved by constituent induction without assuming `v.IsLeibniz`. -/
theorem tecnico1_eq_refl (u : BVSet.{u, v} A) : v (.eq (.param u) (.param u)) = ⊤ := by
  refine bvSet_constituent_induction
    (Ψ := fun x ↦ v (.eq (.param x) (.param x)) = ⊤) (fun x ih ↦ ?_) u
  rw [eval_eq_param_eq_inf, inf_idem, eq_top_iff, le_iInf_iff]
  intro i; rw [le_himp_iff, top_inf_eq, eval_mem_param_eq_iSup]
  refine le_trans ?_ (le_iSup (fun j : x.dom ↦
    x.val j ⊓ v (.eq (.param (x.elem j)) (.param (x.elem i)))) i)
  rw [ih i, inf_top_eq]

/-- Constituent weight bound: $u(i) \le ||u_i \in u||$ for every `i : u.dom`. -/
theorem tecnico1_val_le_mem (u : BVSet.{u, v} A) (i : u.dom) :
    u.val i ≤ v (.mem (.param (u.elem i)) (.param u)) := by
  rw [eval_mem_param_eq_iSup]
  refine le_trans ?_ (le_iSup (fun j : u.dom ↦
    u.val j ⊓ v (.eq (.param (u.elem j)) (.param (u.elem i)))) i)
  rw [tecnico1_eq_refl, inf_top_eq]

/-- Symmetry of truth-valued equality: $||u \approx w|| = ||w \approx u||$ for all `u, w`. -/
theorem tecnico1_eq_symm (u w : BVSet.{u, v} A) :
    v (.eq (.param u) (.param w)) = v (.eq (.param w) (.param u)) := by
  rw [eval_eq_param_eq_inf v u w, eval_eq_param_eq_inf v w u, inf_comm]

/-- Helper step for constituent induction on the middle name `w` in equality transitivity. -/
private theorem eq_trans_half {w : BVSet.{u, v} A}
    (ih : ∀ j : w.dom, ∀ x z : BVSet.{u, v} A,
      v (.eq (.param x) (.param (w.elem j))) ⊓ v (.eq (.param (w.elem j)) (.param z)) ≤
        v (.eq (.param x) (.param z)))
    (u z : BVSet.{u, v} A) :
    v (.eq (.param u) (.param w)) ⊓ v (.eq (.param w) (.param z)) ≤
      ⨅ i : u.dom, u.val i ⇨ v (.mem (.param (u.elem i)) (.param z)) := by
  refine le_iInf fun i ↦ le_himp_iff.mpr ?_
  have huw : v (.eq (.param u) (.param w)) ⊓ u.val i ≤
      v (.mem (.param (u.elem i)) (.param w)) := by
    rw [eval_eq_param_eq_inf]; exact le_himp_iff.mp (le_trans inf_le_left (iInf_le _ i))
  refine le_trans (le_of_eq_of_le (by ac_rfl)
    (inf_le_inf_left (v (.eq (.param w) (.param z))) huw)) ?_
  rw [eval_mem_param_eq_iSup v (u.elem i) w, inf_iSup_eq]
  refine iSup_le fun j ↦ ?_
  have hwz : v (.eq (.param w) (.param z)) ⊓ w.val j ≤
      v (.mem (.param (w.elem j)) (.param z)) := by
    rw [eval_eq_param_eq_inf]; exact le_himp_iff.mp (le_trans inf_le_left (iInf_le _ j))
  refine le_trans (le_of_eq_of_le (by ac_rfl)
    (inf_le_inf_left (v (.eq (.param (w.elem j)) (.param (u.elem i)))) hwz)) ?_
  rw [eval_mem_param_eq_iSup v (w.elem j) z, eval_mem_param_eq_iSup v (u.elem i) z, inf_iSup_eq]
  refine iSup_le fun k ↦ le_trans (le_of_eq_of_le (by ac_rfl) (inf_le_inf_left (z.val k)
    (ih j (z.elem k) (u.elem i)))) ?_
  exact le_iSup (fun k' : z.dom ↦ z.val k' ⊓ v (.eq (.param (z.elem k')) (.param (u.elem i)))) k

/-- Transitivity of truth-valued equality: $||u \approx w|| \wedge ||w \approx z|| \le
||u \approx z||$ unconditionally, proved by constituent induction on the middle name `w`. -/
theorem tecnico1_eq_trans (u w z : BVSet.{u, v} A) :
    v (.eq (.param u) (.param w)) ⊓ v (.eq (.param w) (.param z)) ≤
      v (.eq (.param u) (.param z)) := by
  revert u z
  refine bvSet_constituent_induction (Ψ := fun w ↦ ∀ u z : BVSet.{u, v} A,
    v (.eq (.param u) (.param w)) ⊓ v (.eq (.param w) (.param z)) ≤
      v (.eq (.param u) (.param z))) (fun w ih u z ↦ ?_) w
  rw [eval_eq_param_eq_inf v u z]
  refine le_inf (eq_trans_half v ih u z) ?_
  rw [tecnico1_eq_symm v u w, tecnico1_eq_symm v w z, inf_comm]
  exact eq_trans_half v ih z u

/-- Left congruence of membership: $||u \approx w|| \wedge ||u \in z|| \le ||w \in z||$. -/
theorem tecnico1_mem_congr_left (u w z : BVSet.{u, v} A) :
    v (.eq (.param u) (.param w)) ⊓ v (.mem (.param u) (.param z)) ≤
      v (.mem (.param w) (.param z)) := by
  rw [eval_mem_param_eq_iSup v u z, eval_mem_param_eq_iSup v w z, inf_iSup_eq]
  refine iSup_le fun k ↦ le_trans (le_of_eq_of_le (by ac_rfl)
    (inf_le_inf_left (z.val k) (tecnico1_eq_trans v (z.elem k) u w))) ?_
  exact le_iSup (fun k' : z.dom ↦ z.val k' ⊓ v (.eq (.param (z.elem k')) (.param w))) k

/-- Right congruence of membership: $||u \approx w|| \wedge ||z \in u|| \le ||z \in w||$. -/
theorem tecnico1_mem_congr_right (u w z : BVSet.{u, v} A) :
    v (.eq (.param u) (.param w)) ⊓ v (.mem (.param z) (.param u)) ≤
      v (.mem (.param z) (.param w)) := by
  rw [eval_mem_param_eq_iSup v z u, inf_iSup_eq]
  refine iSup_le fun i ↦ ?_
  have huw : v (.eq (.param u) (.param w)) ⊓ u.val i ≤
      v (.mem (.param (u.elem i)) (.param w)) := by
    rw [eval_eq_param_eq_inf]; exact le_himp_iff.mp (le_trans inf_le_left (iInf_le _ i))
  exact le_trans (le_of_eq_of_le (by ac_rfl) (inf_le_inf_left _ huw))
    (tecnico1_mem_congr_left v (u.elem i) z w)

/-- Frame-level summary of the atomic equality and membership laws directly in terms of `hvEq` and
`hvMem` over any complete Heyting algebra `A`, derived from the `FidelSetValuation` theorems on
the saturated $C_\omega$-structure without assuming `IsLeibniz`. -/
theorem tecnico1_hv (u w z : BVSet.{u, v} A) :
    BVSet.hvEq u u = ⊤ ∧ (∀ i : u.dom, u.val i ≤ BVSet.hvMem (u.elem i) u) ∧
      BVSet.hvEq u w = BVSet.hvEq w u ∧ BVSet.hvEq u w ⊓ BVSet.hvEq w z ≤ BVSet.hvEq u z ∧
      BVSet.hvEq u w ⊓ BVSet.hvMem u z ≤ BVSet.hvMem w z ∧
      BVSet.hvEq u w ⊓ BVSet.hvMem z u ≤ BVSet.hvMem z w := by
  let v₀ := FidelSetValuation.standard.{u, v} (FidelStructure.saturated A)
    FidelStructure.top_mem_saturated_negSet FidelStructure.saturated_negSet_top
  have heq : ∀ x y : BVSet.{u, v} A, BVSet.hvEq x y = v₀ (.eq (.param x) (.param y)) :=
    fun x y ↦ by rw [v₀.map_eq, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param]
  have hmem : ∀ x y : BVSet.{u, v} A, BVSet.hvMem x y = v₀ (.mem (.param x) (.param y)) :=
    fun x y ↦ by rw [v₀.map_mem, SetTerm.paramOfZero_param, SetTerm.paramOfZero_param]
  refine ⟨?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]; exact tecnico1_eq_refl v₀ u
  · rw [hmem]; exact tecnico1_val_le_mem v₀ u i
  · rw [heq, heq]; exact tecnico1_eq_symm v₀ u w
  · rw [heq, heq, heq]; exact tecnico1_eq_trans v₀ u w z
  · rw [heq, hmem, hmem]; exact tecnico1_mem_congr_left v₀ u w z
  · rw [heq, hmem, hmem]; exact tecnico1_mem_congr_right v₀ u w z

end Valuation

end Papers.arxiv_2210_08070
