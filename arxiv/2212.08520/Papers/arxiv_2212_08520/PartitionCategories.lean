module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.CategoryPrelims
public import Papers.arxiv_2212_08520.ResiduatedLattice
public import Papers.arxiv_2212_08520.PartitionSpaces
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-!
# Categories of $L$-Fuzzy Partition Spaces and Approximation Spaces (`arXiv:2212.08520v1`, §3)

Formalization of Section 3 (`lines 219–341`) of Abha Tripathi and S. P. Tiwari, *On categories of
spaces with $L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras (dialgebras)*
(`arXiv:2212.08520v1`), under standard Lean axioms:
1. **FP-maps and category $\mathbf{FPS}$** (`Definition 3.2` `\label{par}`, `Remark 3.2`,
   `Figure 2` `\label{fig,3}`, `Proposition 3.1`): `relComp`, `FPMap`,
   `LFuzzyPartitionSpace.instCategory`, `FPMap.IsStrict`, `FPMap.IsIndexCompatible`, wide
   subcategories `IdxLFuzzyPartitionSpace` and `StrictLFuzzyPartitionSpace`, `strictToIdxFunctor`,
   and counterexamples `not_comp_isConditionalFPMap_unitInterval` and
   `exists_fpMap_not_isIndexCompatible_unitInterval`.
2. **Products in $\mathbf{FPS}$** (`Proposition 3.2`): weak binary products (`prodFst`, `prodSnd`,
   `exists_prodLift`), refutation `not_hasBinaryProducts_lFuzzyPartitionSpace_unitInterval`, and
   categorical binary products (`GraphLFuzzyPartitionSpace.prodIsLimit`,
   `GraphLFuzzyPartitionSpace.instHasBinaryProducts`) when $\mathcal{W} = \mathrm{Graph}(\psi)$.
3. **Direct $F^\uparrow$-transform** (`Definition 3.3` `\label{DUFT}`, `Propositions 3.3–3.5`):
   `LFuzzyPartitionSpace.upperFTransform`, algebraic laws `(i)–(v)`, existential-scale morphism
   characterizations, and `not_forall_scale_upperFTransform_zadehPull_le_unitInterval`.
4. **Category $\mathbf{FAS}$ and functor $F_1$** (`Definition 3.4`, `Remark 3.3`,
   `Propositions 3.6–3.8`, `Remark 3.4` `\label{op}`): `LFuzzyApproxSpace.instCategory`,
   `upperApprox` characterization, induced relation `partitionRel`, refutation
   `exists_fpMap_not_fasHom_unitInterval`, and functors `fpsToFasFunctor` and
   `strictFpsToFasFunctor`.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale unitInterval

/-! ### 1. Relational Composition, FP-Maps, and Category `FPS` -/

section ConditionalFPMapDiscrepancy

/-- Relational composition `{ (a, c) | ∃ b, (a, b) ∈ W₁ ∧ (b, c) ∈ W₂ }` of binary relations. -/
@[expose] def relComp {α β γ : Type*} (W₁ : Set (α × β)) (W₂ : Set (β × γ)) : Set (α × γ) :=
  {p | ∃ b : β, (p.1, b) ∈ W₁ ∧ (b, p.2) ∈ W₂}

/-- Definitional unfolding of `relComp`. -/
lemma relComp_def {α β γ : Type*} (W₁ : Set (α × β)) (W₂ : Set (β × γ)) :
    relComp W₁ W₂ = {p | ∃ b : β, (p.1, b) ∈ W₁ ∧ (b, p.2) ∈ W₂} := rfl
@[simp, grind =] lemma mem_relComp_iff {α β γ : Type*} {W₁ : Set (α × β)} {W₂ : Set (β × γ)}
    {p : α × γ} : p ∈ relComp W₁ W₂ ↔ ∃ b : β, (p.1, b) ∈ W₁ ∧ (b, p.2) ∈ W₂ := Iff.rfl

/-- Conditional FP-map predicate requiring `Prod.fst '' W = Set.univ` and `l > ⊥` with
`P.part j x * l ≤ Q.part (ψ j) (φ x)` on `W`. -/
def IsConditionalFPMap.{u, v} {L : Type u} [CompleteLattice L] [Mul L] [One L]
    (P Q : LFuzzyPartitionSpace.{u, v} L) (φ : P.carrier → Q.carrier) (ψ : P.idx → Q.idx)
    (W : Set (P.partSet × Q.partSet)) : Prop :=
  Prod.fst '' W = Set.univ ∧ ∃ l : L, ⊥ < l ∧ ∀ (x : P.carrier) (j : P.idx),
    (P.partMem j, Q.partMem (ψ j)) ∈ W → P.part j x * l ≤ Q.part (ψ j) (φ x)
@[simp, grind =] lemma isConditionalFPMap_iff.{u, v} {L : Type u} [CompleteLattice L] [Mul L]
    [One L] {P Q : LFuzzyPartitionSpace.{u, v} L} {φ : P.carrier → Q.carrier}
    {ψ : P.idx → Q.idx} {W : Set (P.partSet × Q.partSet)} :
    IsConditionalFPMap P Q φ ψ W ↔ Prod.fst '' W = Set.univ ∧ ∃ l : L, ⊥ < l ∧
      ∀ (x : P.carrier) (j : P.idx),
        (P.partMem j, Q.partMem (ψ j)) ∈ W → P.part j x * l ≤ Q.part (ψ j) (φ x) := Iff.rfl

private def boolCrispPartition : LFuzzyPartitionSpace unitInterval where
  carrier := Bool; idx := Bool; part j := ⟨fun x ↦ if j = x then 1 else 0⟩
  normal j := isNormalFuzzySet_iff.mpr ⟨j, by simp⟩
  unique_core x := ⟨x, by simp, fun j hj ↦ by
    dsimp only at hj; rw [mem_fuzzyCore_iff] at hj
    cases j <;> cases x <;> first | rfl | exact False.elim (zero_ne_one hj)⟩

/-- Counterexample on `unitInterval`: `IsConditionalFPMap` is not closed under composition of
underlying functions and relational composition `relComp`. -/
theorem not_comp_isConditionalFPMap_unitInterval :
    ¬ ∀ (P Q R : LFuzzyPartitionSpace.{0, 0} unitInterval)
        (φ₁ : P.carrier → Q.carrier) (ψ₁ : P.idx → Q.idx) (W₁ : Set (P.partSet × Q.partSet))
        (φ₂ : Q.carrier → R.carrier) (ψ₂ : Q.idx → R.idx) (W₂ : Set (Q.partSet × R.partSet)),
        IsConditionalFPMap P Q φ₁ ψ₁ W₁ → IsConditionalFPMap Q R φ₂ ψ₂ W₂ →
        IsConditionalFPMap P R (φ₂ ∘ φ₁) (ψ₂ ∘ ψ₁) (relComp W₁ W₂) := by
  intro h; let P := boolCrispPartition
  let W₁ : Set (P.partSet × P.partSet) := {p | p.2 = P.partMem true}
  have h₁ : IsConditionalFPMap P P (fun _ ↦ true) (fun _ ↦ false) W₁ :=
    ⟨Set.eq_univ_of_forall fun a ↦ ⟨(a, P.partMem true), rfl, rfl⟩, 1, bot_lt_one,
      fun _ _ hj ↦ by cases P.partMem_injective (hj : P.partMem false = P.partMem true)⟩
  have h₂ : IsConditionalFPMap P P id id Set.univ :=
    ⟨Set.eq_univ_of_forall fun a ↦ ⟨(a, a), Set.mem_univ _, rfl⟩, 1, bot_lt_one,
      fun _ _ _ ↦ by rw [mul_one]; exact le_rfl⟩
  obtain ⟨_, l, hl, hle⟩ := h P P P (fun _ ↦ true) (fun _ ↦ false) W₁ id id Set.univ h₁ h₂
  have hineq := hle false false ⟨P.partMem true, rfl, Set.mem_univ _⟩
  change (1 : unitInterval) * l ≤ 0 at hineq; rw [one_mul] at hineq; exact not_le_of_gt hl hineq

end ConditionalFPMapDiscrepancy

/-- An FP-map `(φ, ψ, W)` between spaces with $L$-fuzzy partitions over a commutative quantale,
consisting of `toFun`, `idxMap`, and `rel ⊆ P.partSet × Q.partSet` containing the graph of
`idxMap` with `l > ⊥` satisfying `P.part j x * l ≤ Q.part (idxMap j) (toFun x)`. -/
@[ext] structure FPMap.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (P Q : LFuzzyPartitionSpace.{u, v} L) where
  /-- The underlying function `φ : X → Y`. -/
  toFun : P.carrier → Q.carrier
  /-- The index map `ψ : J₁ → J₂`. -/
  idxMap : P.idx → Q.idx
  /-- The block relation `W ⊆ P_X × P_Y`. -/
  rel : Set (P.partSet × Q.partSet)
  /-- Every indexed pair `(A_j, B_{ψ(j)})` lies in `rel`. -/
  graph_mem : ∀ j : P.idx, (P.partMem j, Q.partMem (idxMap j)) ∈ rel
  /-- Existence of `l > ⊥` bounding `P.part j x * l` by `Q.part (idxMap j) (toFun x)`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧
    ∀ (x : P.carrier) (j : P.idx), P.part j x * l ≤ Q.part (idxMap j) (toFun x)

namespace FPMap
section QuantaleAPI
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  {P Q : LFuzzyPartitionSpace L}

/-- The relation `f.rel` of an `FPMap` has full domain `Set.univ` on `P.partSet`. -/
theorem dom_rel (f : FPMap P Q) : Prod.fst '' f.rel = Set.univ :=
  Set.eq_univ_of_forall fun a ↦
    let ⟨j, hj⟩ := P.partMem_surjective a
    ⟨(P.partMem j, Q.partMem (f.idxMap j)), f.graph_mem j, hj⟩

/-- Equivalence of `P.part j x * l ≤ Q.part (ψ j) (φ x)` and its right-residuated form. -/
theorem part_mul_le_iff_le_rightMulResiduation (φ : P.carrier → Q.carrier) (ψ : P.idx → Q.idx)
    (l : L) :
    (∀ (x : P.carrier) (j : P.idx), P.part j x * l ≤ Q.part (ψ j) (φ x)) ↔
      ∀ (x : P.carrier) (j : P.idx), P.part j x ≤ l ⇨ᵣ Q.part (ψ j) (φ x) :=
  forall₂_congr fun _ _ ↦ le_rightMulResiduation_iff.symm

/-- Residuated form of `f.exists_scale` for an `FPMap`. -/
theorem exists_scale_rightMulResiduation (f : FPMap P Q) :
    ∃ l : L, ⊥ < l ∧
      ∀ (x : P.carrier) (j : P.idx), P.part j x ≤ l ⇨ᵣ Q.part (f.idxMap j) (f.toFun x) :=
  let ⟨l, hl, hle⟩ := f.exists_scale
  ⟨l, hl, (part_mul_le_iff_le_rightMulResiduation f.toFun f.idxMap l).mp hle⟩

/-- Every `FPMap` satisfies `IsConditionalFPMap`. -/
theorem isConditionalFPMap (f : FPMap P Q) : IsConditionalFPMap P Q f.toFun f.idxMap f.rel :=
  let ⟨l, hl, hle⟩ := f.exists_scale; ⟨f.dom_rel, l, hl, fun x j _ ↦ hle x j⟩

/-- Identity `FPMap` on `P` over a nontrivial integral commutative quantale. -/
@[expose] def id [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    (P : LFuzzyPartitionSpace L) : FPMap P P where
  toFun := _root_.id; idxMap := _root_.id; rel := {p | p.1 = p.2}; graph_mem _ := rfl
  exists_scale := ⟨1, bot_lt_one, fun _ _ ↦ by rw [mul_one]; exact le_rfl⟩

/-- Composition of two `FPMap`s over a commutative quantale without bottom divisors. -/
@[expose] def comp [Fact (MultiplicativeLattice.IsDomain L)] {P Q R : LFuzzyPartitionSpace L}
    (f : FPMap P Q) (g : FPMap Q R) : FPMap P R where
  toFun := g.toFun ∘ f.toFun; idxMap := g.idxMap ∘ f.idxMap; rel := relComp f.rel g.rel
  graph_mem j := ⟨Q.partMem (f.idxMap j), f.graph_mem j, g.graph_mem (f.idxMap j)⟩
  exists_scale :=
    let ⟨l₁, hl₁, h₁⟩ := f.exists_scale; let ⟨l₂, hl₂, h₂⟩ := g.exists_scale
    ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun x j ↦ by
      rw [← mul_assoc]; exact (mul_le_mul_left (h₁ x j) l₂).trans (h₂ (f.toFun x) (f.idxMap j))⟩

@[simp] lemma id_comp [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] (f : FPMap P Q) :
    (FPMap.id P).comp f = f :=
  FPMap.ext rfl rfl <| Set.ext fun ⟨a, _⟩ ↦ by
    simp only [FPMap.comp, FPMap.id, mem_relComp_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hac, hcb⟩ ↦ hac ▸ hcb, fun hab ↦ ⟨a, rfl, hab⟩⟩

@[simp] lemma comp_id [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] (f : FPMap P Q) :
    f.comp (FPMap.id Q) = f :=
  FPMap.ext rfl rfl <| Set.ext fun ⟨_, b⟩ ↦ by
    simp only [FPMap.comp, FPMap.id, mem_relComp_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hac, hcb⟩ ↦ hcb ▸ hac, fun hab ↦ ⟨b, hab, rfl⟩⟩

lemma comp_assoc [Fact (MultiplicativeLattice.IsDomain L)] {P Q R S : LFuzzyPartitionSpace L}
    (f : FPMap P Q) (g : FPMap Q R) (h : FPMap R S) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  FPMap.ext rfl rfl <| Set.ext fun _ ↦ by
    simp only [FPMap.comp, mem_relComp_iff]
    exact ⟨fun ⟨c, ⟨b, h1, h2⟩, h3⟩ ↦ ⟨b, h1, c, h2, h3⟩,
      fun ⟨b, h1, c, h2, h3⟩ ↦ ⟨c, ⟨b, h1, h2⟩, h3⟩⟩

/-- An `FPMap` is strict (unscaled, `l = 1`) if `P.part j x ≤ Q.part (f.idxMap j) (f.toFun x)`. -/
def IsStrict (f : FPMap P Q) : Prop :=
  ∀ (x : P.carrier) (j : P.idx), P.part j x ≤ Q.part (f.idxMap j) (f.toFun x)
@[simp, grind =] lemma isStrict_iff {f : FPMap P Q} :
    f.IsStrict ↔ ∀ (x : P.carrier) (j : P.idx), P.part j x ≤ Q.part (f.idxMap j) (f.toFun x) :=
  Iff.rfl

/-- An `FPMap` is index-compatible if `Q.indexMap ∘ f.toFun = f.idxMap ∘ P.indexMap`. -/
@[expose] def IsIndexCompatible (f : FPMap P Q) : Prop :=
  Q.indexMap ∘ f.toFun = f.idxMap ∘ P.indexMap
@[simp, grind =] lemma isIndexCompatible_iff {f : FPMap P Q} :
    f.IsIndexCompatible ↔ Q.indexMap ∘ f.toFun = f.idxMap ∘ P.indexMap := Iff.rfl

/-- Pointwise form of `FPMap.IsIndexCompatible`. -/
lemma IsIndexCompatible.indexMap_apply {f : FPMap P Q} (hf : f.IsIndexCompatible) (x : P.carrier) :
    Q.indexMap (f.toFun x) = f.idxMap (P.indexMap x) := congr_fun hf x

/-- Over an integral commutative quantale, every strict (`l = 1`) `FPMap` is index-compatible. -/
theorem IsStrict.isIndexCompatible [MultiplicativeLattice.IsIntegral L] {f : FPMap P Q}
    (hf : f.IsStrict) : f.IsIndexCompatible :=
  funext fun x ↦ Q.indexMap_eq_iff.mpr <| one_le_iff_eq_one.mp
    (P.indexMap_spec x ▸ hf x (P.indexMap x))

/-- Predicate asserting that `f.rel` equals the functional graph of `f.idxMap`. -/
@[expose] def IsGraphRel (f : FPMap P Q) : Prop :=
  f.rel = Set.range fun j ↦ (P.partMem j, Q.partMem (f.idxMap j))
@[simp, grind =] lemma isGraphRel_iff {f : FPMap P Q} :
    f.IsGraphRel ↔ f.rel = Set.range fun j ↦ (P.partMem j, Q.partMem (f.idxMap j)) := Iff.rfl

/-- The identity `FPMap` has functional graph relation. -/
theorem isGraphRel_id [MultiplicativeLattice.IsIntegral L] [Nontrivial L]
    (P : LFuzzyPartitionSpace L) : (FPMap.id P).IsGraphRel := by
  ext ⟨a, b⟩; simp only [FPMap.id, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, id_eq]
  exact ⟨fun h ↦ let ⟨j, hj⟩ := P.partMem_surjective a; ⟨j, hj, h ▸ hj⟩,
    fun ⟨_, hj1, hj2⟩ ↦ hj1.symm.trans hj2⟩

/-- Functional graph relations are closed under `FPMap.comp`. -/
theorem IsGraphRel.comp [Fact (MultiplicativeLattice.IsDomain L)] {R : LFuzzyPartitionSpace L}
    {f : FPMap P Q} {g : FPMap Q R} (hf : f.IsGraphRel) (hg : g.IsGraphRel) :
    (f.comp g).IsGraphRel := by
  rw [FPMap.isGraphRel_iff]; ext ⟨a, c⟩
  simp only [FPMap.comp, mem_relComp_iff, Set.mem_range, Prod.mk.injEq, Function.comp_apply]
  have hf' : ∀ u v, (u, v) ∈ f.rel ↔
      ∃ j : P.idx, P.partMem j = u ∧ Q.partMem (f.idxMap j) = v := fun u v ↦ by
    simpa only [Set.mem_range, Prod.mk.injEq] using Set.ext_iff.mp (isGraphRel_iff.mp hf) (u, v)
  have hg' : ∀ u v, (u, v) ∈ g.rel ↔
      ∃ j : Q.idx, Q.partMem j = u ∧ R.partMem (g.idxMap j) = v := fun u v ↦ by
    simpa only [Set.mem_range, Prod.mk.injEq] using Set.ext_iff.mp (isGraphRel_iff.mp hg) (u, v)
  refine ⟨fun ⟨b, h1, h2⟩ ↦ ?_, fun ⟨j, hj1, hj2⟩ ↦
    ⟨Q.partMem (f.idxMap j), (hf' _ _).mpr ⟨j, hj1, rfl⟩, (hg' _ _).mpr ⟨f.idxMap j, rfl, hj2⟩⟩⟩
  obtain ⟨j₁, h11, h12⟩ := (hf' a b).mp h1; obtain ⟨j₂, h21, h22⟩ := (hg' b c).mp h2
  exact ⟨j₁, h11, (Q.partMem_injective (h12.trans h21.symm)) ▸ h22⟩

end QuantaleAPI
end FPMap

/-- Category instance $\mathbf{FPS}$ on `LFuzzyPartitionSpace L` with `FPMap` morphisms. -/
instance LFuzzyPartitionSpace.instCategory.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Category (LFuzzyPartitionSpace.{u, v} L) where
  Hom := FPMap; id := FPMap.id; comp := FPMap.comp
  id_comp := FPMap.id_comp; comp_id := FPMap.comp_id; assoc := FPMap.comp_assoc

namespace LFuzzyPartitionSpace
section CategoryAPI
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]
  {P Q R : LFuzzyPartitionSpace L}
@[ext] lemma hom_ext {f g : P ⟶ Q} (h₁ : f.toFun = g.toFun) (h₂ : f.idxMap = g.idxMap)
    (h₃ : f.rel = g.rel) : f = g := FPMap.ext h₁ h₂ h₃
@[simp, grind =] lemma id_toFun (P : LFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).toFun = _root_.id := rfl
@[simp, grind =] lemma id_idxMap (P : LFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).idxMap = _root_.id := rfl
@[simp, grind =] lemma id_rel (P : LFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).rel = {p | p.1 = p.2} := rfl
@[simp, grind =] lemma comp_toFun (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
@[simp, grind =] lemma comp_idxMap (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).idxMap = g.idxMap ∘ f.idxMap := rfl
@[simp, grind =] lemma comp_rel (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).rel = relComp f.rel g.rel := rfl
end CategoryAPI
end LFuzzyPartitionSpace

section IndexCompatibleCounterexampleAndSubcategories

private noncomputable def boolHalfPartition : LFuzzyPartitionSpace unitInterval where
  carrier := Bool; idx := Bool
  part
    | false => ⟨fun | false => 1 | true => ⟨1 / 2, by norm_num, by norm_num⟩⟩
    | true => ⟨fun | false => 0 | true => 1⟩
  normal j := isNormalFuzzySet_iff.mpr ⟨j, by cases j <;> rfl⟩
  unique_core
    | false => ⟨false, rfl, fun j hj ↦ by
        dsimp only at hj; rw [mem_fuzzyCore_iff] at hj
        cases j <;> [rfl; exact False.elim (zero_ne_one hj)]⟩
    | true => ⟨true, rfl, fun j hj ↦ by
        dsimp only at hj; rw [mem_fuzzyCore_iff] at hj
        cases j
        · exact False.elim (by have hv := congr_arg Subtype.val hj; norm_num at hv)
        · rfl⟩

private noncomputable def boolHalfSwapFPMap : boolHalfPartition ⟶ boolHalfPartition where
  toFun := Bool.not; idxMap := fun _ ↦ false; rel := Set.univ; graph_mem _ := Set.mem_univ _
  exists_scale := ⟨⟨1 / 2, by norm_num, by norm_num⟩, by rw [← Subtype.coe_lt_coe]; norm_num,
    fun (x : Bool) (j : Bool) ↦ by
      rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]
      dsimp [boolHalfPartition]; cases j <;> cases x <;> norm_num⟩

/-- Counterexample on `unitInterval`: an `FPMap` with scale `l = 1 / 2` need not satisfy
index-compatibility `Q.indexMap ∘ f.toFun = f.idxMap ∘ P.indexMap`. -/
theorem exists_fpMap_not_isIndexCompatible_unitInterval :
    ∃ (P Q : LFuzzyPartitionSpace.{0, 0} unitInterval) (f : P ⟶ Q), ¬ f.IsIndexCompatible := by
  refine ⟨boolHalfPartition, boolHalfPartition, boolHalfSwapFPMap, fun hcompat ↦ ?_⟩
  have hpt := hcompat.indexMap_apply false
  have h1 : boolHalfPartition.indexMap (boolHalfSwapFPMap.toFun false) = true :=
    boolHalfPartition.indexMap_eq_iff.mpr rfl
  have h2 : boolHalfSwapFPMap.idxMap (boolHalfPartition.indexMap false) = false := rfl
  rw [h1, h2] at hpt; cases hpt

/-- Wide subcategory wrapper of `LFuzzyPartitionSpace L` with index-compatible FP-maps. -/
@[ext] structure IdxLFuzzyPartitionSpace.{u, v} (L : Type u) [CompleteLattice L] [One L] where
  /-- The underlying space with an $L$-fuzzy partition. -/
  space : LFuzzyPartitionSpace.{u, v} L

namespace IdxLFuzzyPartitionSpace

/-- Morphisms in `IdxLFuzzyPartitionSpace L`: FP-maps intertwining `indexMap`. -/
@[ext] structure Hom.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (P Q : IdxLFuzzyPartitionSpace.{u, v} L) where
  /-- The underlying `FPMap`. -/
  map : FPMap P.space Q.space
  /-- Index-compatibility `Q.space.indexMap ∘ map.toFun = map.idxMap ∘ P.space.indexMap`. -/
  indexCompatible : map.IsIndexCompatible

/-- Wide subcategory instance on `IdxLFuzzyPartitionSpace L`. -/
instance instCategory.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Category (IdxLFuzzyPartitionSpace.{u, v} L) where
  Hom := Hom; id P := { map := FPMap.id P.space, indexCompatible := rfl }
  comp f g :=
    { map := f.map.comp g.map
      indexCompatible := funext fun x ↦
        (g.indexCompatible.indexMap_apply (f.map.toFun x)).trans
          (congr_arg g.map.idxMap (f.indexCompatible.indexMap_apply x)) }
  id_comp f := Hom.ext f.map.id_comp; comp_id f := Hom.ext f.map.comp_id
  assoc f g h := Hom.ext (f.map.comp_assoc g.map h.map)

section API
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]
  {P Q R : IdxLFuzzyPartitionSpace L}
@[ext] lemma hom_ext {f g : P ⟶ Q} (h : f.map = g.map) : f = g := Hom.ext h
@[simp, grind =] lemma id_map (P : IdxLFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).map = FPMap.id P.space := rfl
@[simp, grind =] lemma comp_map (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).map = f.map.comp g.map := rfl
end API
end IdxLFuzzyPartitionSpace

/-- Wide subcategory wrapper of `LFuzzyPartitionSpace L` with strict (`l = 1`) FP-maps. -/
@[ext] structure StrictLFuzzyPartitionSpace.{u, v} (L : Type u) [CompleteLattice L] [One L] where
  /-- The underlying space with an $L$-fuzzy partition. -/
  space : LFuzzyPartitionSpace.{u, v} L

namespace StrictLFuzzyPartitionSpace

/-- Morphisms in `StrictLFuzzyPartitionSpace L`: pairs `(toFun, idxMap)` with
`P.space.part j x ≤ Q.space.part (idxMap j) (toFun x)`. -/
@[ext] structure Hom.{u, v} {L : Type u} [CompleteLattice L] [One L]
    (P Q : StrictLFuzzyPartitionSpace.{u, v} L) where
  /-- The underlying carrier map `φ : X → Y`. -/
  toFun : P.space.carrier → Q.space.carrier
  /-- The partition index map `ψ : J₁ → J₂`. -/
  idxMap : P.space.idx → Q.space.idx
  /-- Strict (`l = 1`) inequality `A_j(x) ≤ B_{ψ(j)}(φ(x))`. -/
  part_le : ∀ (x : P.space.carrier) (j : P.space.idx),
    P.space.part j x ≤ Q.space.part (idxMap j) (toFun x)

/-- Category instance on `StrictLFuzzyPartitionSpace L` with unscaled FP-map morphisms. -/
instance instCategory.{u, v} {L : Type u} [CompleteLattice L] [One L] :
    Category (StrictLFuzzyPartitionSpace.{u, v} L) where
  Hom := Hom; id _ := ⟨id, id, fun _ _ ↦ le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.idxMap ∘ f.idxMap,
    fun x j ↦ (f.part_le x j).trans (g.part_le (f.toFun x) (f.idxMap j))⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

section API
variable {L : Type*} [CompleteLattice L] [One L] {P Q R : StrictLFuzzyPartitionSpace L}
@[ext] lemma hom_ext {f g : P ⟶ Q} (h₁ : f.toFun = g.toFun) (h₂ : f.idxMap = g.idxMap) : f = g :=
  Hom.ext h₁ h₂
@[simp, grind =] lemma id_toFun (P : StrictLFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).toFun = id := rfl
@[simp, grind =] lemma id_idxMap (P : StrictLFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).idxMap = id := rfl
@[simp, grind =] lemma comp_toFun (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
@[simp, grind =] lemma comp_idxMap (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).idxMap = g.idxMap ∘ f.idxMap := rfl
end API

section ToFPMap
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Nontrivial L] {P Q : StrictLFuzzyPartitionSpace L}

/-- Canonical embedding of a strict morphism `f : P ⟶ Q` into `FPMap P.space Q.space`. -/
@[expose] def Hom.toFPMap (f : P ⟶ Q) : FPMap P.space Q.space where
  toFun := f.toFun; idxMap := f.idxMap
  rel := Set.range fun j ↦ (P.space.partMem j, Q.space.partMem (f.idxMap j))
  graph_mem j := ⟨j, rfl⟩
  exists_scale := ⟨1, bot_lt_one, fun x j ↦ by rw [mul_one]; exact f.part_le x j⟩

/-- The `FPMap` induced by a strict morphism satisfies `FPMap.IsStrict`. -/
theorem Hom.isStrict_toFPMap (f : P ⟶ Q) : f.toFPMap.IsStrict := f.part_le
end ToFPMap
end StrictLFuzzyPartitionSpace

/-- Canonical functor embedding `StrictLFuzzyPartitionSpace L` into
`IdxLFuzzyPartitionSpace L` via functional graph relations and scale `l = 1`. -/
@[simps, expose] def strictToIdxFunctor.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    StrictLFuzzyPartitionSpace.{u, v} L ⥤ IdxLFuzzyPartitionSpace.{u, v} L where
  obj P := ⟨P.space⟩
  map f := ⟨f.toFPMap, f.isStrict_toFPMap.isIndexCompatible⟩
  map_id P := IdxLFuzzyPartitionSpace.hom_ext
    (FPMap.ext rfl rfl (FPMap.isGraphRel_id P.space).symm)
  map_comp f g := IdxLFuzzyPartitionSpace.hom_ext
    (FPMap.ext rfl rfl (FPMap.IsGraphRel.comp (f := f.toFPMap) (g := g.toFPMap) rfl rfl).symm)

end IndexCompatibleCounterexampleAndSubcategories

/-! ### 2. Binary Products in `FPS` and `GraphLFuzzyPartitionSpace` -/

namespace LFuzzyPartitionSpace
section WeakBinaryProduct
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- First projection `FPMap` `P.prod Q ⟶ P` equipped with its functional graph relation. -/
@[expose] def prodFst (P Q : LFuzzyPartitionSpace L) : P.prod Q ⟶ P where
  toFun := Prod.fst; idxMap := Prod.fst
  rel := Set.range fun jk : P.idx × Q.idx ↦ ((P.prod Q).partMem jk, P.partMem jk.1)
  graph_mem jk := ⟨jk, rfl⟩
  exists_scale := ⟨1, bot_lt_one,
    fun (_ : P.carrier × Q.carrier) (_ : P.idx × Q.idx) ↦ by rw [mul_one]; exact inf_le_left⟩

/-- Second projection `FPMap` `P.prod Q ⟶ Q` equipped with its functional graph relation. -/
@[expose] def prodSnd (P Q : LFuzzyPartitionSpace L) : P.prod Q ⟶ Q where
  toFun := Prod.snd; idxMap := Prod.snd
  rel := Set.range fun jk : P.idx × Q.idx ↦ ((P.prod Q).partMem jk, Q.partMem jk.2)
  graph_mem jk := ⟨jk, rfl⟩
  exists_scale := ⟨1, bot_lt_one,
    fun (_ : P.carrier × Q.carrier) (_ : P.idx × Q.idx) ↦ by rw [mul_one]; exact inf_le_right⟩

@[simp, grind =] lemma prodFst_toFun (P Q : LFuzzyPartitionSpace L) :
    (prodFst P Q).toFun = Prod.fst := rfl
@[simp, grind =] lemma prodFst_idxMap (P Q : LFuzzyPartitionSpace L) :
    (prodFst P Q).idxMap = Prod.fst := rfl
@[simp, grind =] lemma prodSnd_toFun (P Q : LFuzzyPartitionSpace L) :
    (prodSnd P Q).toFun = Prod.snd := rfl
@[simp, grind =] lemma prodSnd_idxMap (P Q : LFuzzyPartitionSpace L) :
    (prodSnd P Q).idxMap = Prod.snd := rfl

/-- Mediating `FPMap` `Z ⟶ P.prod Q` pairing two morphisms `f : Z ⟶ P` and `g : Z ⟶ Q`. -/
def prodLift {Z P Q : LFuzzyPartitionSpace L} (f : Z ⟶ P) (g : Z ⟶ Q) : Z ⟶ P.prod Q where
  toFun z := (f.toFun z, g.toFun z); idxMap j := (f.idxMap j, g.idxMap j)
  rel := {p | ∃ jk : P.idx × Q.idx, p.2 = (P.prod Q).partMem jk ∧
    (p.1, P.partMem jk.1) ∈ f.rel ∧ (p.1, Q.partMem jk.2) ∈ g.rel}
  graph_mem j := ⟨(f.idxMap j, g.idxMap j), rfl, f.graph_mem j, g.graph_mem j⟩
  exists_scale :=
    let ⟨l₁, hl₁, h₁⟩ := f.exists_scale; let ⟨l₂, hl₂, h₂⟩ := g.exists_scale
    ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun z j ↦ le_inf
      (by rw [← mul_assoc]; exact (mul_le_left (Z.part j z * l₁) l₂).trans (h₁ z j))
      (by rw [mul_comm l₁ l₂, ← mul_assoc]
          exact (mul_le_left (Z.part j z * l₂) l₁).trans (h₂ z j))⟩

@[simp] theorem prodLift_comp_prodFst {Z P Q : LFuzzyPartitionSpace L}
    (f : Z ⟶ P) (g : Z ⟶ Q) : prodLift f g ≫ prodFst P Q = f :=
  FPMap.ext rfl rfl <| Set.ext fun ⟨c, a⟩ ↦ by
    simp only [comp_rel, mem_relComp_iff, prodLift, prodFst, Set.mem_ofPred_eq, Set.mem_range,
      Prod.mk.injEq]
    refine ⟨fun ⟨_, ⟨_, hb, hf, _⟩, ⟨_, hb', ha⟩⟩ ↦ ?_, fun hca ↦ ?_⟩
    · rwa [← ha, (P.prod Q).partMem_injective (hb'.trans hb)]
    · obtain ⟨j₀, rfl⟩ := Z.partMem_surjective c; obtain ⟨j₁, rfl⟩ := P.partMem_surjective a
      exact ⟨(P.prod Q).partMem (j₁, g.idxMap j₀),
        ⟨(j₁, g.idxMap j₀), rfl, hca, g.graph_mem j₀⟩, ⟨(j₁, g.idxMap j₀), rfl, rfl⟩⟩

@[simp] theorem prodLift_comp_prodSnd {Z P Q : LFuzzyPartitionSpace L}
    (f : Z ⟶ P) (g : Z ⟶ Q) : prodLift f g ≫ prodSnd P Q = g :=
  FPMap.ext rfl rfl <| Set.ext fun ⟨c, b⟩ ↦ by
    simp only [comp_rel, mem_relComp_iff, prodLift, prodSnd, Set.mem_ofPred_eq, Set.mem_range,
      Prod.mk.injEq]
    refine ⟨fun ⟨_, ⟨_, hm, _, hg⟩, ⟨_, hm', hb⟩⟩ ↦ ?_, fun hcb ↦ ?_⟩
    · rwa [← hb, (P.prod Q).partMem_injective (hm'.trans hm)]
    · obtain ⟨j₀, rfl⟩ := Z.partMem_surjective c; obtain ⟨j₂, rfl⟩ := Q.partMem_surjective b
      exact ⟨(P.prod Q).partMem (f.idxMap j₀, j₂),
        ⟨(f.idxMap j₀, j₂), rfl, f.graph_mem j₀, hcb⟩, ⟨(f.idxMap j₀, j₂), rfl, rfl⟩⟩

/-- Existence of a mediating morphism into `P.prod Q` factoring through `prodFst` and `prodSnd`. -/
theorem exists_prodLift {Z P Q : LFuzzyPartitionSpace L} (f : Z ⟶ P) (g : Z ⟶ Q) :
    ∃ h : Z ⟶ P.prod Q, h ≫ prodFst P Q = f ∧ h ≫ prodSnd P Q = g :=
  ⟨prodLift f g, prodLift_comp_prodFst f g, prodLift_comp_prodSnd f g⟩

end WeakBinaryProduct
end LFuzzyPartitionSpace

section BinaryProductCounterexampleAndGraphSubcategory

private def unitCrispPartition : LFuzzyPartitionSpace unitInterval where
  carrier := Unit; idx := Unit; part _ := ⟨fun _ ↦ 1⟩
  normal _ := isNormalFuzzySet_iff.mpr ⟨(), rfl⟩
  unique_core _ := ⟨(), rfl, fun _ _ ↦ rfl⟩

/-- Counterexample on `unitInterval`: the unrestricted category `LFuzzyPartitionSpace unitInterval`
does not admit categorical binary products (`Limits.HasBinaryProducts`). -/
theorem not_hasBinaryProducts_lFuzzyPartitionSpace_unitInterval :
    ¬ Limits.HasBinaryProducts (LFuzzyPartitionSpace.{0, 0} unitInterval) := by
  intro _; classical
  let P := boolCrispPartition; let Z := unitCrispPartition
  let Q : LFuzzyPartitionSpace.{0, 0} unitInterval := Limits.prod P P
  let π₁ : Q ⟶ P := Limits.prod.fst; let π₂ : Q ⟶ P := Limits.prod.snd
  let ptMap (b : Bool) : Z ⟶ P :=
    { toFun := fun _ ↦ b, idxMap := fun _ ↦ b, rel := Set.univ, graph_mem := fun _ ↦ Set.mem_univ _
      exists_scale := ⟨1, bot_lt_one, fun _ _ ↦ by
        rw [mul_one]; dsimp [Z, P, unitCrispPartition, boolCrispPartition]; simp⟩ }
  let k (p : Bool × Bool) : Q.idx := (Limits.prod.lift (ptMap p.1) (ptMap p.2)).idxMap ()
  have hk_fst (p : Bool × Bool) : π₁.idxMap (k p) = p.1 :=
    congr_fun (congr_arg FPMap.idxMap (Limits.prod.lift_fst (ptMap p.1) (ptMap p.2))) ()
  have hk_snd (p : Bool × Bool) : π₂.idxMap (k p) = p.2 :=
    congr_fun (congr_arg FPMap.idxMap (Limits.prod.lift_snd (ptMap p.1) (ptMap p.2))) ()
  have hk_inj : Function.Injective k := fun p₁ p₂ hp ↦
    Prod.ext (by rw [← hk_fst p₁, hp, hk_fst p₂]) (by rw [← hk_snd p₁, hp, hk_snd p₂])
  let m₀ : Z ⟶ Q := Limits.prod.lift (ptMap false) (ptMap false)
  let mkHom (S : Finset (Bool × Bool)) : Z ⟶ Q :=
    { toFun := m₀.toFun, idxMap := m₀.idxMap
      rel := {r | r.2 = Q.partMem (k (false, false)) ∨ ∃ p ∈ S, r.2 = Q.partMem (k p)}
      graph_mem := fun _ ↦ Or.inl rfl, exists_scale := m₀.exists_scale }
  let Sub := {S : Finset (Bool × Bool) // (false, false) ∉ S}
  let ψ (S : Sub) : Bool × Bool :=
    (decide ((Z.partMem (), P.partMem true) ∈ (mkHom S.1 ≫ π₁).rel),
     decide ((Z.partMem (), P.partMem true) ∈ (mkHom S.1 ≫ π₂).rel))
  have hcard : Fintype.card (Bool × Bool) < Fintype.card Sub := by decide
  obtain ⟨S₁, S₂, hne, hψ⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ hcard
  have comp_eq (π : Q ⟶ P) (hidx0 : π.idxMap (k (false, false)) = false)
      (htrue : decide ((Z.partMem (), P.partMem true) ∈ (mkHom S₁.1 ≫ π).rel) =
        decide ((Z.partMem (), P.partMem true) ∈ (mkHom S₂.1 ≫ π).rel)) :
      mkHom S₁.1 ≫ π = mkHom S₂.1 ≫ π := by
    refine FPMap.ext rfl rfl (Set.ext fun ⟨z, p⟩ ↦ ?_)
    obtain ⟨⟨⟩, rfl⟩ := Z.partMem_surjective z; obtain ⟨b, rfl⟩ := P.partMem_surjective p
    cases b
    · have hg₁ := (mkHom S₁.1 ≫ π).graph_mem (); have hg₂ := (mkHom S₂.1 ≫ π).graph_mem ()
      change (Z.partMem (), P.partMem (π.idxMap (k (false, false)))) ∈ _ at hg₁ hg₂
      rw [hidx0] at hg₁ hg₂; exact iff_of_true hg₁ hg₂
    · exact decide_eq_decide.mp htrue
  have hm_eq : mkHom S₁.1 = mkHom S₂.1 :=
    Limits.prod.hom_ext (comp_eq π₁ (hk_fst _) (Prod.ext_iff.mp hψ).1)
      (comp_eq π₂ (hk_snd _) (Prod.ext_iff.mp hψ).2)
  have hrel_eq := congr_arg FPMap.rel hm_eq
  apply hne; apply Subtype.ext; ext p
  have hmem := Set.ext_iff.mp hrel_eq (Z.partMem (), Q.partMem (k p)); dsimp [mkHom] at hmem
  have hne00 : p ≠ (false, false) → Q.partMem (k p) ≠ Q.partMem (k (false, false)) :=
    fun hp hq ↦ hp (hk_inj (Q.partMem_injective hq))
  refine ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
  · rcases hmem.mp (Or.inr ⟨p, hp1, rfl⟩) with h0 | ⟨p', hp2, hk'⟩
    · exact False.elim (hne00 (fun h00 ↦ S₁.2 (h00 ▸ hp1)) h0)
    · rwa [hk_inj (Q.partMem_injective hk')]
  · rcases hmem.mpr (Or.inr ⟨p, hp2, rfl⟩) with h0 | ⟨p', hp1, hk'⟩
    · exact False.elim (hne00 (fun h00 ↦ S₂.2 (h00 ▸ hp2)) h0)
    · rwa [hk_inj (Q.partMem_injective hk')]

/-- Wide subcategory wrapper of `LFuzzyPartitionSpace L` with functional-graph FP-maps. -/
@[ext] structure GraphLFuzzyPartitionSpace.{u, v} (L : Type u) [CompleteLattice L] [One L] where
  /-- The underlying space with an $L$-fuzzy partition. -/
  space : LFuzzyPartitionSpace.{u, v} L

namespace GraphLFuzzyPartitionSpace

/-- Morphisms in `GraphLFuzzyPartitionSpace L`: FP-maps with functional graph relation. -/
@[ext] structure Hom.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (P Q : GraphLFuzzyPartitionSpace.{u, v} L) where
  /-- The underlying `FPMap`. -/
  map : FPMap P.space Q.space
  /-- Functional graph property `map.IsGraphRel`. -/
  isGraph : map.IsGraphRel

/-- Wide subcategory instance on `GraphLFuzzyPartitionSpace L`. -/
instance instCategory.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Category (GraphLFuzzyPartitionSpace.{u, v} L) where
  Hom := Hom; id P := { map := FPMap.id P.space, isGraph := FPMap.isGraphRel_id P.space }
  comp f g := { map := f.map.comp g.map, isGraph := f.isGraph.comp g.isGraph }
  id_comp f := Hom.ext f.map.id_comp; comp_id f := Hom.ext f.map.comp_id
  assoc f g h := Hom.ext (f.map.comp_assoc g.map h.map)

section BinaryProducts
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {P Q : GraphLFuzzyPartitionSpace L} {f g : P ⟶ Q}
    (h₁ : f.map.toFun = g.map.toFun) (h₂ : f.map.idxMap = g.map.idxMap) : f = g :=
  Hom.ext (FPMap.ext h₁ h₂ (by rw [f.isGraph, g.isGraph, h₂]))
@[simp, grind =] lemma id_map (P : GraphLFuzzyPartitionSpace L) :
    (𝟙 P : P ⟶ P).map = FPMap.id P.space := rfl
@[simp, grind =] lemma comp_map {P Q R : GraphLFuzzyPartitionSpace L}
    (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).map = f.map.comp g.map := rfl

/-- Product object in `GraphLFuzzyPartitionSpace L`. -/
@[expose] def prodObj (P Q : GraphLFuzzyPartitionSpace L) : GraphLFuzzyPartitionSpace L :=
  ⟨P.space.prod Q.space⟩

/-- First projection `prodObj P Q ⟶ P` in `GraphLFuzzyPartitionSpace L`. -/
@[expose] def fst (P Q : GraphLFuzzyPartitionSpace L) : prodObj P Q ⟶ P :=
  ⟨LFuzzyPartitionSpace.prodFst P.space Q.space, rfl⟩

/-- Second projection `prodObj P Q ⟶ Q` in `GraphLFuzzyPartitionSpace L`. -/
@[expose] def snd (P Q : GraphLFuzzyPartitionSpace L) : prodObj P Q ⟶ Q :=
  ⟨LFuzzyPartitionSpace.prodSnd P.space Q.space, rfl⟩

/-- Universal pairing morphism `Z ⟶ prodObj P Q` in `GraphLFuzzyPartitionSpace L`. -/
noncomputable def lift {Z P Q : GraphLFuzzyPartitionSpace L} (f : Z ⟶ P) (g : Z ⟶ Q) :
    Z ⟶ prodObj P Q where
  map :=
    { toFun := fun z ↦ (f.map.toFun z, g.map.toFun z)
      idxMap := fun j ↦ (f.map.idxMap j, g.map.idxMap j)
      rel := Set.range fun j ↦
        (Z.space.partMem j, (P.space.prod Q.space).partMem (f.map.idxMap j, g.map.idxMap j))
      graph_mem := fun j ↦ ⟨j, rfl⟩
      exists_scale := (LFuzzyPartitionSpace.prodLift f.map g.map).exists_scale }
  isGraph := rfl

/-- The binary fan `(prodObj P Q, fst P Q, snd P Q)` is a limit cone in
`GraphLFuzzyPartitionSpace L`. -/
noncomputable def prodIsLimit (P Q : GraphLFuzzyPartitionSpace L) :
    Limits.IsLimit (Limits.BinaryFan.mk (fst P Q) (snd P Q)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f g ↦ lift f g)
    (fun _ _ ↦ hom_ext rfl rfl) (fun _ _ ↦ hom_ext rfl rfl)
    (fun _ _ _ hm₁ hm₂ ↦ hom_ext
      (funext fun z ↦ Prod.ext (congr_fun (congr_arg (FPMap.toFun ∘ Hom.map) hm₁) z)
        (congr_fun (congr_arg (FPMap.toFun ∘ Hom.map) hm₂) z))
      (funext fun j ↦ Prod.ext (congr_fun (congr_arg (FPMap.idxMap ∘ Hom.map) hm₁) j)
        (congr_fun (congr_arg (FPMap.idxMap ∘ Hom.map) hm₂) j)))

/-- Every pair of objects in `GraphLFuzzyPartitionSpace L` has a binary product. -/
instance instHasBinaryProduct (P Q : GraphLFuzzyPartitionSpace L) : Limits.HasBinaryProduct P Q :=
  Limits.HasLimit.mk ⟨_, prodIsLimit P Q⟩

end BinaryProducts

/-- The category `GraphLFuzzyPartitionSpace L` admits all binary products. -/
instance instHasBinaryProducts.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Limits.HasBinaryProducts (GraphLFuzzyPartitionSpace.{u, v} L) :=
  Limits.hasBinaryProducts_of_hasLimit_pair (GraphLFuzzyPartitionSpace.{u, v} L)

end GraphLFuzzyPartitionSpace
end BinaryProductCounterexampleAndGraphSubcategory

/-! ### 3. Direct $F^\uparrow$-Transform (`Definition 3.3`, `Propositions 3.3–3.5`) -/

namespace LFuzzyPartitionSpace
section UpperFTransform

/-- The `j`-th component $F^\uparrow_j[f] = \bigvee_{x \in X} A_j(x) \otimes f(x)$ of the direct
$F^\uparrow$-transform of `f : FuzzySet.LFuzzySet L P.carrier`. -/
@[expose] def upperFTransform {L : Type*} [CompleteLattice L] [Mul L] [One L]
    (P : LFuzzyPartitionSpace L) (j : P.idx) (f : FuzzySet.LFuzzySet L P.carrier) : L :=
  ⨆ x : P.carrier, P.part j x * f x

/-- Definitional unfolding of `LFuzzyPartitionSpace.upperFTransform`. -/
lemma upperFTransform_def {L : Type*} [CompleteLattice L] [Mul L] [One L]
    (P : LFuzzyPartitionSpace L) (j : P.idx) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.upperFTransform j f = ⨆ x : P.carrier, P.part j x * f x := rfl
@[simp, grind =] lemma upperFTransform_apply {L : Type*} [CompleteLattice L] [Mul L] [One L]
    (P : LFuzzyPartitionSpace L) (j : P.idx) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.upperFTransform j f = ⨆ x : P.carrier, P.part j x * f x := rfl

section AlgebraicProperties
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  (P : LFuzzyPartitionSpace L) (j : P.idx)

/-- Over an integral commutative quantale, `P.upperFTransform j` maps `constFuzzy _ a` to `a`. -/
theorem upperFTransform_constFuzzy [MultiplicativeLattice.IsIntegral L] (a : L) :
    P.upperFTransform j (constFuzzy P.carrier a) = a := by
  rw [upperFTransform_def]; obtain ⟨x₀, hx₀⟩ := isNormalFuzzySet_iff.mp (P.normal j)
  rw [mem_fuzzyCore_iff] at hx₀
  exact le_antisymm (iSup_le fun x ↦ constFuzzy_apply P.carrier a x ▸ mul_le_right (P.part j x) a)
    (le_iSup_of_le x₀ (by rw [constFuzzy_apply, hx₀, one_mul]))

/-- Each component of the direct $F^\uparrow$-transform is monotone in the $L$-fuzzy set. -/
theorem upperFTransform_mono {f g : FuzzySet.LFuzzySet L P.carrier} (h : f ≤ g) :
    P.upperFTransform j f ≤ P.upperFTransform j g :=
  iSup_mono fun x ↦ mul_le_mul_right (h x) (P.part j x)

/-- Scalar homogeneity of `upperFTransform` under multiplication by a constant $L$-fuzzy set. -/
theorem upperFTransform_constFuzzy_mul (a : L) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.upperFTransform j (constFuzzy P.carrier a * f) = a * P.upperFTransform j f := by
  simp only [upperFTransform_def, lFuzzySet_mul_apply, constFuzzy_apply, Quantale.mul_iSup_distrib]
  exact iSup_congr fun x ↦ mul_left_comm (P.part j x) a (f x)

/-- Each component of the direct $F^\uparrow$-transform preserves arbitrary suprema. -/
theorem upperFTransform_iSup {ι : Sort*} (f : ι → FuzzySet.LFuzzySet L P.carrier) :
    P.upperFTransform j (⨆ i, f i) = ⨆ i, P.upperFTransform j (f i) := by
  simp only [upperFTransform_def, FuzzySet.LFuzzySet.iSup_apply]
  calc (⨆ x, P.part j x * ⨆ i, f i x)
      = ⨆ x, ⨆ i, P.part j x * f i x :=
        iSup_congr fun x ↦ by rw [iSup, mul_sSup_distrib, iSup_range]
    _ = ⨆ i, ⨆ x, P.part j x * f i x := iSup_comm

/-- Subdistributivity of each component of the direct $F^\uparrow$-transform over infima. -/
theorem upperFTransform_iInf_le {ι : Sort*} (f : ι → FuzzySet.LFuzzySet L P.carrier) :
    P.upperFTransform j (⨅ i, f i) ≤ ⨅ i, P.upperFTransform j (f i) :=
  le_iInf fun i ↦ P.upperFTransform_mono j (iInf_le f i)

/-- Evaluating `upperFTransform j` on `crispIndicator {x}` recovers `P.part j x`. -/
theorem upperFTransform_crispIndicator_singleton (x : P.carrier) :
    P.upperFTransform j (crispIndicator (L := L) {x}) = P.part j x := by
  rw [upperFTransform_def]
  refine le_antisymm (iSup_le fun z ↦ ?_)
    (le_iSup_of_le x (by rw [crispIndicator_singleton_self, mul_one]))
  rcases eq_or_ne z x with rfl | hzx
  · rw [crispIndicator_singleton_self, mul_one]
  · rw [crispIndicator_singleton_of_ne hzx, Quantale.mul_bot]; exact bot_le

end AlgebraicProperties
end UpperFTransform
end LFuzzyPartitionSpace

section FTransformCharacterizations

/-- Counterexample on `unitInterval`: an `FPMap` `m : P ⟶ Q` (valid at scale `l = 1 / 2`) need not
satisfy `P.upperFTransform j (zadehPull m.toFun f) * l ≤ Q.upperFTransform (m.idxMap j) f` for
every positive scale `l > ⊥` (such as `l = 1`). -/
theorem not_forall_scale_upperFTransform_zadehPull_le_unitInterval :
    ¬ ∀ (P Q : LFuzzyPartitionSpace.{0, 0} unitInterval) (m : P ⟶ Q) (l : unitInterval),
        ⊥ < l → ∀ (j : P.idx) (f : FuzzySet.LFuzzySet unitInterval Q.carrier),
          P.upperFTransform j (zadehPull m.toFun f) * l ≤ Q.upperFTransform (m.idxMap j) f := by
  intro h
  have h1 := h boolHalfPartition boolHalfPartition boolHalfSwapFPMap 1 bot_lt_one false
    (crispIndicator (L := unitInterval) {true})
  have hidx : boolHalfSwapFPMap.idxMap false = false := rfl; rw [mul_one, hidx] at h1
  have hrhs : boolHalfPartition.upperFTransform false
      (crispIndicator (L := unitInterval) {true}) =
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) :=
    (LFuzzyPartitionSpace.upperFTransform_crispIndicator_singleton
      (P := boolHalfPartition) (j := (false : Bool)) (true : Bool)).trans rfl
  have hge : (1 : unitInterval) ≤ boolHalfPartition.upperFTransform false
      (zadehPull boolHalfSwapFPMap.toFun (crispIndicator (L := unitInterval) {true})) := by
    refine le_iSup_of_le (f := fun x : boolHalfPartition.carrier ↦
      boolHalfPartition.part false x *
        zadehPull boolHalfSwapFPMap.toFun (crispIndicator (L := unitInterval) {true}) x) false ?_
    have hp : boolHalfPartition.part false false = 1 := rfl
    have hz : zadehPull boolHalfSwapFPMap.toFun
        (crispIndicator (L := unitInterval) ({(true : boolHalfPartition.carrier)}))
        (false : boolHalfPartition.carrier) = 1 :=
      (zadehPull_apply _ _ _).trans
        (crispIndicator_singleton_self (L := unitInterval) (true : boolHalfPartition.carrier))
    rw [hp, hz, mul_one]
  have hval := Subtype.coe_le_coe.mpr (hge.trans (h1.trans_eq hrhs)); norm_num at hval

section Quantale
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  {P Q : LFuzzyPartitionSpace L}

/-- Fixed-scale equivalence between scaled partition inequality and scaled Zadeh-pullback
$F^\uparrow$-transform inequality. -/
theorem part_mul_le_iff_upperFTransform_zadehPull_mul_le (φ : P.carrier → Q.carrier)
    (ψ : P.idx → Q.idx) (l : L) :
    (∀ (x : P.carrier) (j : P.idx), P.part j x * l ≤ Q.part (ψ j) (φ x)) ↔
      ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier),
        P.upperFTransform j (zadehPull φ f) * l ≤ Q.upperFTransform (ψ j) f := by
  refine ⟨fun h j f ↦ ?_, fun h x j ↦ ?_⟩
  · rw [LFuzzyPartitionSpace.upperFTransform_def, LFuzzyPartitionSpace.upperFTransform_def,
      iSup_mul_eq]
    refine iSup_le fun x ↦ ?_; rw [zadehPull_apply, mul_right_comm]
    exact (mul_le_mul_left (h x j) (f (φ x))).trans (le_iSup (fun y ↦ Q.part (ψ j) y * f y) (φ x))
  · have hspec := h j (crispIndicator {φ x})
    rw [Q.upperFTransform_crispIndicator_singleton] at hspec
    refine (mul_le_mul_left ?_ l).trans hspec; rw [LFuzzyPartitionSpace.upperFTransform_def]
    exact le_iSup_of_le x (by rw [zadehPull_apply, crispIndicator_singleton_self, mul_one])

/-- Existential-scale characterization of scaled partition bounds via Zadeh pullback and
`upperFTransform`. -/
theorem exists_scale_part_le_iff_upperFTransform_zadehPull (φ : P.carrier → Q.carrier)
    (ψ : P.idx → Q.idx) :
    (∃ l : L, ⊥ < l ∧ ∀ (x : P.carrier) (j : P.idx), P.part j x * l ≤ Q.part (ψ j) (φ x)) ↔
      ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier),
        P.upperFTransform j (zadehPull φ f) * l ≤ Q.upperFTransform (ψ j) f :=
  exists_congr fun l ↦ and_congr_right fun _ ↦
    part_mul_le_iff_upperFTransform_zadehPull_mul_le φ ψ l

/-- Right-residuated form of `exists_scale_part_le_iff_upperFTransform_zadehPull`. -/
theorem exists_scale_part_le_iff_upperFTransform_zadehPull_rightMulResiduation
    (φ : P.carrier → Q.carrier) (ψ : P.idx → Q.idx) :
    (∃ l : L, ⊥ < l ∧ ∀ (x : P.carrier) (j : P.idx), P.part j x * l ≤ Q.part (ψ j) (φ x)) ↔
      ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier),
        P.upperFTransform j (zadehPull φ f) ≤ l ⇨ᵣ Q.upperFTransform (ψ j) f := by
  rw [exists_scale_part_le_iff_upperFTransform_zadehPull]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ le_rightMulResiduation_iff.symm

/-- Given `(φ, ψ, W)` with `W` containing the graph of `ψ`, `(φ, ψ, W)` extends to an
`FPMap P Q` iff there exists `l > ⊥` satisfying the scaled Zadeh-pullback $F^\uparrow$-bound. -/
theorem exists_fpMap_iff_upperFTransform_zadehPull (φ : P.carrier → Q.carrier)
    (ψ : P.idx → Q.idx) (W : Set (P.partSet × Q.partSet))
    (hW : ∀ j : P.idx, (P.partMem j, Q.partMem (ψ j)) ∈ W) :
    (∃ m : FPMap P Q, m.toFun = φ ∧ m.idxMap = ψ ∧ m.rel = W) ↔
      ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier),
        P.upperFTransform j (zadehPull φ f) * l ≤ Q.upperFTransform (ψ j) f := by
  rw [← exists_scale_part_le_iff_upperFTransform_zadehPull]
  exact ⟨fun ⟨m, hm1, hm2, _⟩ ↦ hm1 ▸ hm2 ▸ m.exists_scale,
    fun hex ↦ ⟨⟨φ, ψ, W, hW, hex⟩, rfl, rfl, rfl⟩⟩

/-- Scaled Zadeh-pullback $F^\uparrow$-transform bound for an `FPMap`. -/
theorem FPMap.exists_upperFTransform_zadehPull_le (m : FPMap P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier),
      P.upperFTransform j (zadehPull m.toFun f) * l ≤ Q.upperFTransform (m.idxMap j) f :=
  (exists_scale_part_le_iff_upperFTransform_zadehPull m.toFun m.idxMap).mp m.exists_scale

/-- Right-residuated Zadeh-pullback $F^\uparrow$-transform bound for an `FPMap`. -/
theorem FPMap.exists_upperFTransform_zadehPull_le_rightMulResiduation (m : FPMap P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier),
      P.upperFTransform j (zadehPull m.toFun f) ≤ l ⇨ᵣ Q.upperFTransform (m.idxMap j) f :=
  (exists_scale_part_le_iff_upperFTransform_zadehPull_rightMulResiduation m.toFun m.idxMap).mp
    m.exists_scale

/-- Scaled Zadeh-pushforward $F^\uparrow$-transform bound for an `FPMap`. -/
theorem FPMap.exists_upperFTransform_zadehPush_le (m : FPMap P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L P.carrier),
      P.upperFTransform j f * l ≤ Q.upperFTransform (m.idxMap j) (zadehPush m.toFun f) := by
  obtain ⟨l, hl, hpull⟩ := m.exists_upperFTransform_zadehPull_le
  exact ⟨l, hl, fun j f ↦
    (mul_le_mul_left (P.upperFTransform_mono j (le_zadehPull_zadehPush m.toFun f)) l).trans
      (hpull j (zadehPush m.toFun f))⟩

/-- Right-residuated Zadeh-pushforward $F^\uparrow$-transform bound for an `FPMap`. -/
theorem FPMap.exists_upperFTransform_zadehPush_le_rightMulResiduation (m : FPMap P Q) :
    ∃ l : L, ⊥ < l ∧ ∀ (j : P.idx) (f : FuzzySet.LFuzzySet L P.carrier),
      P.upperFTransform j f ≤ l ⇨ᵣ Q.upperFTransform (m.idxMap j) (zadehPush m.toFun f) := by
  obtain ⟨l, hl, hpush⟩ := m.exists_upperFTransform_zadehPush_le
  exact ⟨l, hl, fun j f ↦ le_rightMulResiduation_iff.mpr (hpush j f)⟩

/-- Unscaled (`l = 1`) pullback $F^\uparrow$-transform bound for strict FP-maps. -/
theorem FPMap.IsStrict.upperFTransform_zadehPull_le {m : FPMap P Q} (hm : m.IsStrict)
    (j : P.idx) (f : FuzzySet.LFuzzySet L Q.carrier) :
    P.upperFTransform j (zadehPull m.toFun f) ≤ Q.upperFTransform (m.idxMap j) f := by
  have h1 : ∀ (x : P.carrier) (k : P.idx), P.part k x * 1 ≤ Q.part (m.idxMap k) (m.toFun x) :=
    fun x k ↦ (mul_one _).trans_le (hm x k)
  simpa only [mul_one] using
    (part_mul_le_iff_upperFTransform_zadehPull_mul_le m.toFun m.idxMap 1).mp h1 j f

/-- Unscaled (`l = 1`) pushforward $F^\uparrow$-transform bound for strict FP-maps. -/
theorem FPMap.IsStrict.upperFTransform_zadehPush_le {m : FPMap P Q} (hm : m.IsStrict)
    (j : P.idx) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.upperFTransform j f ≤ Q.upperFTransform (m.idxMap j) (zadehPush m.toFun f) :=
  (P.upperFTransform_mono j (le_zadehPull_zadehPush m.toFun f)).trans
    (hm.upperFTransform_zadehPull_le j (zadehPush m.toFun f))

end Quantale
end FTransformCharacterizations

/-! ### 4. Category `FAS` and Functor $F_1$ (`Def. 3.4`, `Props. 3.6–3.8`, `Remark 3.4`) -/

namespace LFuzzyApproxSpace

/-- An order-preserving function (morphism of $L$-fuzzy approximation spaces) from `X` to `Y`
over a commutative quantale, consisting of `toFun : X.carrier → Y.carrier` and a scale `l > ⊥`
with `X.rel x z * l ≤ Y.rel (toFun x) (toFun z)`. -/
@[ext] structure Hom.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    (X Y : LFuzzyApproxSpace.{u, v} L) where
  /-- The underlying function `φ : X → Y`. -/
  toFun : X.carrier → Y.carrier
  /-- Existence of `l > ⊥` bounding `X.rel x z * l ≤ Y.rel (toFun x) (toFun z)`. -/
  exists_scale : ∃ l : L, ⊥ < l ∧
    ∀ x z : X.carrier, X.rel x z * l ≤ Y.rel (toFun x) (toFun z)

/-- Residuated form of `LFuzzyApproxSpace.Hom.exists_scale`. -/
theorem Hom.exists_scale_rightMulResiduation {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {X Y : LFuzzyApproxSpace L} (f : Hom X Y) :
    ∃ l : L, ⊥ < l ∧ ∀ x z : X.carrier, X.rel x z ≤ l ⇨ᵣ Y.rel (f.toFun x) (f.toFun z) :=
  let ⟨l, hl, hle⟩ := f.exists_scale; ⟨l, hl, fun x z ↦ le_rightMulResiduation_iff.mpr (hle x z)⟩

/-- Category structure $\mathbf{FAS}$ on `LFuzzyApproxSpace L` with order-preserving functions
as morphisms. -/
instance instCategory.{u, v} {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    Category (LFuzzyApproxSpace.{u, v} L) where
  Hom := Hom; id _ := ⟨id, 1, bot_lt_one, fun _ _ ↦ by rw [mul_one]; exact le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    let ⟨l₁, hl₁, h₁⟩ := f.exists_scale; let ⟨l₂, hl₂, h₂⟩ := g.exists_scale
    ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun x z ↦ by
      rw [← mul_assoc]; exact (mul_le_mul_left (h₁ x z) l₂).trans (h₂ (f.toFun x) (f.toFun z))⟩⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

section CategoryAPI
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]
  {X Y Z : LFuzzyApproxSpace L}
@[ext] lemma hom_ext {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g := Hom.ext h
@[simp, grind =] lemma id_toFun (X : LFuzzyApproxSpace L) : (𝟙 X : X ⟶ X).toFun = id := rfl
@[simp, grind =] lemma comp_toFun (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
end CategoryAPI

section UpperApproxCharacterization
variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  {X Y : LFuzzyApproxSpace L}

/-- Fixed-scale equivalence between scaled relation preservation and the `upperApprox`
Zadeh-pullback inequality. -/
theorem rel_mul_le_iff_upperApprox_zadehPull_mul_le (φ : X.carrier → Y.carrier) (l : L) :
    (∀ x z : X.carrier, X.rel x z * l ≤ Y.rel (φ x) (φ z)) ↔
      ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
        upperApprox X.rel (zadehPull φ f) x * l ≤ zadehPull φ (upperApprox Y.rel f) x := by
  refine ⟨fun h x f ↦ ?_, fun h x z ↦ ?_⟩
  · simp only [upperApprox_apply, zadehPull_apply, iSup_mul_eq]
    exact iSup_le fun z ↦ by
      rw [mul_right_comm]
      exact (mul_le_mul_left (h x z) (f (φ z))).trans (le_iSup (fun y ↦ Y.rel (φ x) y * f y) (φ z))
  · have hspec := h x (crispIndicator {φ z})
    simp only [zadehPull_apply, upperApprox_crispIndicator_singleton] at hspec
    refine (mul_le_mul_left ?_ l).trans hspec; rw [upperApprox_apply]
    exact le_iSup_of_le z (by rw [zadehPull_apply, crispIndicator_singleton_self, mul_one])

/-- Existential-scale characterization of scaled relation preservation via `upperApprox` and
`zadehPull`. -/
theorem exists_scale_rel_le_iff_upperApprox_zadehPull (φ : X.carrier → Y.carrier) :
    (∃ l : L, ⊥ < l ∧ ∀ x z : X.carrier, X.rel x z * l ≤ Y.rel (φ x) (φ z)) ↔
      ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
        upperApprox X.rel (zadehPull φ f) x * l ≤ zadehPull φ (upperApprox Y.rel f) x :=
  exists_congr fun l ↦ and_congr_right fun _ ↦ rel_mul_le_iff_upperApprox_zadehPull_mul_le φ l

/-- Right-residuated form of `exists_scale_rel_le_iff_upperApprox_zadehPull`. -/
theorem exists_scale_rel_le_iff_upperApprox_zadehPull_rightMulResiduation
    (φ : X.carrier → Y.carrier) :
    (∃ l : L, ⊥ < l ∧ ∀ x z : X.carrier, X.rel x z * l ≤ Y.rel (φ x) (φ z)) ↔
      ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
        upperApprox X.rel (zadehPull φ f) x ≤ l ⇨ᵣ zadehPull φ (upperApprox Y.rel f) x := by
  rw [exists_scale_rel_le_iff_upperApprox_zadehPull]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ le_rightMulResiduation_iff.symm

/-- Scaled upper-approximation Zadeh-pullback bound for `LFuzzyApproxSpace.Hom`. -/
theorem Hom.exists_upperApprox_zadehPull_le (m : Hom X Y) :
    ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L Y.carrier),
      upperApprox X.rel (zadehPull m.toFun f) x * l ≤ zadehPull m.toFun (upperApprox Y.rel f) x :=
  (exists_scale_rel_le_iff_upperApprox_zadehPull m.toFun).mp m.exists_scale

end UpperApproxCharacterization
end LFuzzyApproxSpace

/-- Counterexample on `unitInterval`: a morphism `m : X ⟶ Y` (valid at `l = 1 / 2`) need not
satisfy the `upperApprox` Zadeh-pullback inequality at every positive scale `l > ⊥`
(such as `l = 1`). -/
theorem not_forall_scale_upperApprox_zadehPull_le_unitInterval :
    ¬ ∀ (X Y : LFuzzyApproxSpace.{0, 0} unitInterval) (m : X ⟶ Y) (l : unitInterval),
        ⊥ < l → ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet unitInterval Y.carrier),
          upperApprox X.rel (zadehPull m.toFun f) x * l ≤
            zadehPull m.toFun (upperApprox Y.rel f) x := by
  intro h
  let X : LFuzzyApproxSpace.{0, 0} unitInterval := ⟨Unit, fun _ _ ↦ 1⟩
  let l₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Y : LFuzzyApproxSpace.{0, 0} unitInterval := ⟨Unit, fun _ _ ↦ l₀⟩
  have hl₀ : (⊥ : unitInterval) < l₀ := by rw [← Subtype.coe_lt_coe]; norm_num [l₀]
  let m : X ⟶ Y := ⟨id, l₀, hl₀, fun _ _ ↦ by dsimp [X, Y]; rw [one_mul]⟩
  have h1 := h X Y m 1 bot_lt_one () 1
  simp only [mul_one, upperApprox_apply, zadehPull_apply, lFuzzySet_one_apply, ciSup_unique] at h1
  have hval := Subtype.coe_le_coe.mpr h1; dsimp [X, Y, l₀] at hval; norm_num at hval

section PartitionToApproxFunctor

/-- The binary $L$-fuzzy relation $R_{\mathcal{P}}(x, z) = A_{\xi(x)}(z)$ induced on `P.carrier`
by an $L$-fuzzy partition `P` via its core-index function `P.indexMap`. -/
@[expose] noncomputable def LFuzzyPartitionSpace.partitionRel {L : Type*} [CompleteLattice L]
    [One L] (P : LFuzzyPartitionSpace L) (x z : P.carrier) : L :=
  P.part (P.indexMap x) z

/-- Definitional unfolding of `LFuzzyPartitionSpace.partitionRel`. -/
lemma LFuzzyPartitionSpace.partitionRel_def {L : Type*} [CompleteLattice L] [One L]
    (P : LFuzzyPartitionSpace L) (x z : P.carrier) :
    P.partitionRel x z = P.part (P.indexMap x) z := rfl
@[simp, grind =] lemma LFuzzyPartitionSpace.partitionRel_apply {L : Type*} [CompleteLattice L]
    [One L] (P : LFuzzyPartitionSpace L) (x z : P.carrier) :
    P.partitionRel x z = P.part (P.indexMap x) z := rfl

/-- The $L$-fuzzy approximation space `(P.carrier, P.partitionRel)` associated to `P`. -/
@[expose] noncomputable def LFuzzyPartitionSpace.toLFuzzyApproxSpace.{u, v} {L : Type u}
    [CompleteLattice L] [One L] (P : LFuzzyPartitionSpace.{u, v} L) :
    LFuzzyApproxSpace.{u, v} L :=
  ⟨P.carrier, P.partitionRel⟩
@[simp] lemma LFuzzyPartitionSpace.toLFuzzyApproxSpace_carrier {L : Type*} [CompleteLattice L]
    [One L] (P : LFuzzyPartitionSpace L) : P.toLFuzzyApproxSpace.carrier = P.carrier := rfl
@[simp] lemma LFuzzyPartitionSpace.toLFuzzyApproxSpace_rel {L : Type*} [CompleteLattice L] [One L]
    (P : LFuzzyPartitionSpace L) : P.toLFuzzyApproxSpace.rel = P.partitionRel := rfl

/-- Evaluating `upperApprox P.partitionRel f` at `x` coincides with the `P.indexMap x`-component of
`P.upperFTransform`. -/
@[simp] theorem LFuzzyPartitionSpace.upperApprox_partitionRel {L : Type*} [CompleteLattice L]
    [Mul L] [One L] (P : LFuzzyPartitionSpace L) (f : FuzzySet.LFuzzySet L P.carrier)
    (x : P.carrier) :
    upperApprox P.partitionRel f x = P.upperFTransform (P.indexMap x) f := rfl

/-- Counterexample on `unitInterval`: an unrestricted `FPMap` `f : P ⟶ Q` (not index-compatible)
need not have `f.toFun` underlying any morphism `P.toLFuzzyApproxSpace ⟶ Q.toLFuzzyApproxSpace`. -/
theorem exists_fpMap_not_fasHom_unitInterval :
    ∃ (P Q : LFuzzyPartitionSpace.{0, 0} unitInterval) (f : P ⟶ Q),
      ¬ ∃ g : P.toLFuzzyApproxSpace ⟶ Q.toLFuzzyApproxSpace, g.toFun = f.toFun := by
  refine ⟨boolHalfPartition, boolHalfPartition, boolHalfSwapFPMap, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨l, hl, hle⟩ := g.exists_scale; have hxz := hle false true
  rw [boolHalfPartition.toLFuzzyApproxSpace_rel, hg] at hxz
  have hif : boolHalfPartition.indexMap false = (false : boolHalfPartition.idx) :=
    boolHalfPartition.indexMap_eq_iff.mpr rfl
  have hit : boolHalfPartition.indexMap true = (true : boolHalfPartition.idx) :=
    boolHalfPartition.indexMap_eq_iff.mpr rfl
  have hlhs : boolHalfPartition.partitionRel (false : boolHalfPartition.carrier)
      (true : boolHalfPartition.carrier) =
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := by
    change boolHalfPartition.part (boolHalfPartition.indexMap false) true = _; rw [hif]; rfl
  have hrhs : boolHalfPartition.partitionRel
      (boolHalfSwapFPMap.toFun (false : boolHalfPartition.carrier))
      (boolHalfSwapFPMap.toFun (true : boolHalfPartition.carrier)) = ⊥ := by
    change boolHalfPartition.part (boolHalfPartition.indexMap true) false = ⊥; rw [hit]; rfl
  rw [hlhs, hrhs] at hxz
  exact not_le_of_gt (bot_lt_mul' (by rw [← Subtype.coe_lt_coe]; norm_num) hl) hxz

/-- Every index-compatible `FPMap` induces a morphism between the associated $L$-fuzzy
approximation spaces. -/
@[expose] noncomputable def FPMap.IsIndexCompatible.toLFuzzyApproxSpaceHom {L : Type*}
    [CompleteLattice L] [CommMonoid L] [IsQuantale L] {P Q : LFuzzyPartitionSpace L}
    {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    LFuzzyApproxSpace.Hom P.toLFuzzyApproxSpace Q.toLFuzzyApproxSpace where
  toFun := f.toFun
  exists_scale := by
    obtain ⟨l, hl, hle⟩ := f.exists_scale
    refine ⟨l, hl, fun (x z : P.carrier) ↦ ?_⟩
    change P.partitionRel x z * l ≤ Q.partitionRel (f.toFun x) (f.toFun z)
    rw [LFuzzyPartitionSpace.partitionRel_apply, LFuzzyPartitionSpace.partitionRel_apply,
      hf.indexMap_apply x]
    exact hle z (P.indexMap x)

@[simp] lemma FPMap.IsIndexCompatible.toLFuzzyApproxSpaceHom_toFun {L : Type*} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] {P Q : LFuzzyPartitionSpace L}
    {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    hf.toLFuzzyApproxSpaceHom.toFun = f.toFun := rfl

/-- Functor $F_1$ sending each space in `IdxLFuzzyPartitionSpace L` to its induced $L$-fuzzy
approximation space and each index-compatible `FPMap` to its underlying carrier morphism. -/
@[simps, expose] noncomputable def fpsToFasFunctor.{u, v} {L : Type u} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    IdxLFuzzyPartitionSpace.{u, v} L ⥤ LFuzzyApproxSpace.{u, v} L where
  obj P := P.space.toLFuzzyApproxSpace
  map f := f.indexCompatible.toLFuzzyApproxSpaceHom

/-- Composite functor from `StrictLFuzzyPartitionSpace L` to `LFuzzyApproxSpace L` factoring
through `IdxLFuzzyPartitionSpace L`. -/
@[simps!, expose] noncomputable def strictFpsToFasFunctor.{u, v} {L : Type u} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    StrictLFuzzyPartitionSpace.{u, v} L ⥤ LFuzzyApproxSpace.{u, v} L :=
  strictToIdxFunctor ⋙ fpsToFasFunctor

end PartitionToApproxFunctor

end

end Papers.arxiv_2212_08520
