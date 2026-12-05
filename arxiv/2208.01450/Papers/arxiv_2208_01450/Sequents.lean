module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Monotone

/-!
# Sequents, Poset Filtrations, and Sequent Barcodes

This module formalizes under standard Lean axioms the poset of Gentzen-style propositional
sequents, general $[0, 1]$-indexed poset filtrations and their minimal-element barcodes,
measurable data maps on probability spaces, fuzzy set inclusions, the two data-induced sequent
filtrations (Filtration I and Filtration II), and the complete five-point worked example from
`arXiv:2208.01450v1` (Sections 2.0–2.3).

## Main declarations

* `Papers.«arxiv-2208.01450».Sequent`: pairs $(\Gamma, \Delta)$ of finite subsets
  $\Gamma \subseteq V_A$ and $\Delta \subseteq V_S$, equipped with componentwise inclusion order,
  bounded distributive lattice structure, finite cardinality $2^{|V_A|} \cdot 2^{|V_S|}$, and
  Boolean algebra evaluation `Sequent.evalBoolAlg`.
* `Papers.«arxiv-2208.01450».sequent_le_iff_forall_evalBoolAlg_le`: semantic characterization of
  sequent partial order via Boolean algebra evaluations $\bigvee_{a \in \Gamma} \neg a \vee
  \bigvee_{x \in \Delta} x$.
* `Papers.«arxiv-2208.01450».minElements`, `Papers.«arxiv-2208.01450».PosetFiltration`,
  `Papers.«arxiv-2208.01450».persistenceInterval`, `Papers.«arxiv-2208.01450».posetBarcode`:
  minimal elements of subposets, monotone $[0, 1]$-filtrations, persistence intervals
  $I_p(\mathcal{F})$ (proved order-connected and Borel measurable), and poset barcodes, together
  with the half-open $[b, d)$ and closed $[b, 1]$ interval classification on finite posets under
  closed entry thresholds (`PosetFiltration.HasClosedEntry`).
* `Papers.«arxiv-2208.01450».DataMap`, `Papers.«arxiv-2208.01450».fuzzySubset`,
  `Papers.«arxiv-2208.01450».filtrationI`, `Papers.«arxiv-2208.01450».filtrationII`: measurable
  data maps, fuzzy inclusion $S \subset_t T$ (with explicit non-transitivity witness), and the
  two data-induced filtrations of the sequent poset.
* `Papers.«arxiv-2208.01450».exampleMeasure`, `Papers.«arxiv-2208.01450».exampleDataMap`: the
  five-point uniform probability space and four-variable data map from Section 2.3, with exact
  Filtration II truth-set measures and barcode intervals.

## Source correspondence

* `\label{sec:sequents}`, `\label{def:partial-order-on-sequents}`: `Sequent`,
  `Sequent.instPartialOrder`, `Sequent.le_iff`, `card_sequent`.
* `\label{rem:partial-order-on-sequents:1}`, `\label{rem:partial-order-on-sequents:2}`:
  `Sequent.evalBoolAlg`, `sequent_le_iff_forall_evalBoolAlg_le`,
  `sequent_le_iff_forall_evalBoolAlg_le_of_nontrivial`.
* `\label{def:min-poset}`: `minElements`, `mem_minElements_iff`, `mem_minElements_iff_eq`.
* `\label{def:filtration-of-poset}`: `UnitInterval`, `PosetFiltration`, `PosetFiltration.mono`.
* `\label{def:barcode}`: `persistenceInterval`, `posetBarcode`, `mem_posetBarcode_iff`.
* `\label{rem:barcode}`: `PosetFiltration.HasClosedEntry`, `ordConnected_persistenceInterval`,
  `persistenceInterval_eq_Ico_of_notMem_minElements_unitOne`,
  `persistenceInterval_eq_Icc_of_mem_minElements_unitOne`.
* Section 2.1 (Data maps): `DataMap`, `DataMap.antecedentSet`, `DataMap.succedentSet`,
  `DataMap.truthSet`.
* `\label{def:fuzzy}`, `\label{rem:fuzzy}`: `fuzzySubset`, `fuzzySubset_iff_div`,
  `exists_not_trans_fuzzySubset`.
* Section 2.2 (Filtration I) and `\label{def:filtrationII}` (Filtration II): `filtrationI`,
  `filtrationII`, `filtrationIILiteralSet`.
* Section 2.3 (Example): `exampleMeasure`, `exampleDataMap`, and barcode interval theorems.

See `README.md#formalization-notes` for discussion of the Filtration II inequality direction.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2208_01450

/-! ### Sequents and their partial order -/

/-- A Gentzen-style propositional sequent $\Gamma \vdash \Delta$ consisting of finite subsets
$\Gamma \subseteq V_A$ (antecedent) and $\Delta \subseteq V_S$ (succedent). -/
@[ext]
structure Sequent (VA VS : Type*) where
  /-- Finite set of antecedent propositional variables $\Gamma \subseteq V_A$. -/
  antecedent : Finset VA
  /-- Finite set of succedent propositional variables $\Delta \subseteq V_S$. -/
  succedent : Finset VS

/-- Decidable equality on `Sequent VA VS` from decidable equality on the variable sets. -/
instance instDecidableEqSequent {VA VS : Type*} [DecidableEq VA] [DecidableEq VS] :
    DecidableEq (Sequent VA VS) :=
  fun s s' ↦ decidable_of_iff (s.antecedent = s'.antecedent ∧ s.succedent = s'.succedent)
    ⟨fun ⟨h1, h2⟩ ↦ Sequent.ext h1 h2, fun h ↦ ⟨congrArg Sequent.antecedent h,
      congrArg Sequent.succedent h⟩⟩

/-- Canonical equivalence between `Sequent VA VS` and `Finset VA × Finset VS`. -/
def Sequent.equivProd (VA VS : Type*) : Sequent VA VS ≃ Finset VA × Finset VS where
  toFun s := (s.antecedent, s.succedent)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

@[simp]
theorem Sequent.equivProd_apply {VA VS : Type*} (s : Sequent VA VS) :
    Sequent.equivProd VA VS s = (s.antecedent, s.succedent) := by
  rfl

@[simp]
theorem Sequent.equivProd_symm_apply {VA VS : Type*} (p : Finset VA × Finset VS) :
    (Sequent.equivProd VA VS).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- Componentwise subset partial order on sequents:
$(\Gamma \vdash \Delta) \preceq (\Gamma' \vdash \Delta')$ iff
$\Gamma \subseteq \Gamma'$ and $\Delta \subseteq \Delta'$. -/
instance Sequent.instPartialOrder (VA VS : Type*) : PartialOrder (Sequent VA VS) where
  le s s' := s.antecedent ⊆ s'.antecedent ∧ s.succedent ⊆ s'.succedent
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 :=
    Sequent.ext (Finset.Subset.antisymm h1.1 h2.1) (Finset.Subset.antisymm h1.2 h2.2)

/-- Unfolding lemma for the partial order on sequents. -/
theorem Sequent.le_def {VA VS : Type*} (s s' : Sequent VA VS) :
    (s ≤ s') = (s.antecedent ⊆ s'.antecedent ∧ s.succedent ⊆ s'.succedent) := by
  rfl

@[simp, grind =]
theorem Sequent.le_iff {VA VS : Type*} {s s' : Sequent VA VS} :
    s ≤ s' ↔ s.antecedent ⊆ s'.antecedent ∧ s.succedent ⊆ s'.succedent :=
  Iff.rfl

/-- Strict inequality on sequents holds iff both components are subsets and at least one inclusion
is strict. -/
theorem Sequent.lt_iff {VA VS : Type*} {s s' : Sequent VA VS} :
    s < s' ↔ (s.antecedent ⊆ s'.antecedent ∧ s.succedent ⊆ s'.succedent) ∧
      (s.antecedent ⊂ s'.antecedent ∨ s.succedent ⊂ s'.succedent) := by
  rw [lt_iff_le_and_ne, Sequent.le_iff]
  refine and_congr_right fun ⟨hA, hS⟩ ↦ ?_
  rw [ne_eq, Sequent.ext_iff, not_and_or, Finset.ssubset_iff_subset_ne,
    Finset.ssubset_iff_subset_ne]
  exact or_congr ⟨fun h ↦ ⟨hA, h⟩, And.right⟩ ⟨fun h ↦ ⟨hS, h⟩, And.right⟩

/-- Decidable `≤` on sequents when variable equality is decidable. -/
instance Sequent.instDecidableLE {VA VS : Type*} [DecidableEq VA] [DecidableEq VS] :
    DecidableLE (Sequent VA VS) :=
  fun _ _ ↦ instDecidableAnd

/-- Decidable `<` on sequents when variable equality is decidable. -/
instance Sequent.instDecidableLT {VA VS : Type*} [DecidableEq VA] [DecidableEq VS] :
    DecidableLT (Sequent VA VS) :=
  fun s s' ↦ decidable_of_iff (s ≤ s' ∧ ¬ s' ≤ s) lt_iff_le_not_ge.symm

/-- Empty sequent $\emptyset \vdash \emptyset$ as the unique minimum element of `Sequent VA VS`. -/
instance Sequent.instOrderBot (VA VS : Type*) : OrderBot (Sequent VA VS) where
  bot := ⟨∅, ∅⟩
  bot_le _ := ⟨Finset.empty_subset _, Finset.empty_subset _⟩

@[simp]
theorem Sequent.bot_antecedent (VA VS : Type*) : (⊥ : Sequent VA VS).antecedent = ∅ :=
  rfl

@[simp]
theorem Sequent.bot_succedent (VA VS : Type*) : (⊥ : Sequent VA VS).succedent = ∅ :=
  rfl

/-- Full sequent $V_A \vdash V_S$ as the unique maximum element when $V_A, V_S$ are finite. -/
instance Sequent.instOrderTop (VA VS : Type*) [Fintype VA] [Fintype VS] :
    OrderTop (Sequent VA VS) where
  top := ⟨Finset.univ, Finset.univ⟩
  le_top _ := ⟨Finset.subset_univ _, Finset.subset_univ _⟩

@[simp]
theorem Sequent.top_antecedent (VA VS : Type*) [Fintype VA] [Fintype VS] :
    (⊤ : Sequent VA VS).antecedent = Finset.univ :=
  rfl

@[simp]
theorem Sequent.top_succedent (VA VS : Type*) [Fintype VA] [Fintype VS] :
    (⊤ : Sequent VA VS).succedent = Finset.univ :=
  rfl

/-- Bounded order instance on `Sequent VA VS` for finite variable sets. -/
instance Sequent.instBoundedOrder (VA VS : Type*) [Fintype VA] [Fintype VS] :
    BoundedOrder (Sequent VA VS) where
  __ := Sequent.instOrderBot VA VS
  __ := Sequent.instOrderTop VA VS

/-- The full sequent `⊤` is the top element of `Sequent VA VS`. -/
theorem Sequent.isTop_top (VA VS : Type*) [Fintype VA] [Fintype VS] :
    IsTop (⊤ : Sequent VA VS) :=
  _root_.isTop_top

/-- Distributive lattice structure on `Sequent VA VS` given by componentwise union and
intersection. -/
instance Sequent.instDistribLattice (VA VS : Type*) [DecidableEq VA] [DecidableEq VS] :
    DistribLattice (Sequent VA VS) where
  sup s s' := ⟨s.antecedent ∪ s'.antecedent, s.succedent ∪ s'.succedent⟩
  le_sup_left _ _ := ⟨Finset.subset_union_left, Finset.subset_union_left⟩
  le_sup_right _ _ := ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  sup_le _ _ _ h1 h2 := ⟨Finset.union_subset h1.1 h2.1, Finset.union_subset h1.2 h2.2⟩
  inf s s' := ⟨s.antecedent ∩ s'.antecedent, s.succedent ∩ s'.succedent⟩
  inf_le_left _ _ := ⟨Finset.inter_subset_left, Finset.inter_subset_left⟩
  inf_le_right _ _ := ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  le_inf _ _ _ h1 h2 := ⟨Finset.subset_inter h1.1 h2.1, Finset.subset_inter h1.2 h2.2⟩
  le_sup_inf _ _ _ :=
    ⟨(Finset.union_inter_distrib_left _ _ _).ge, (Finset.union_inter_distrib_left _ _ _).ge⟩

@[simp]
theorem Sequent.sup_antecedent {VA VS : Type*} [DecidableEq VA] [DecidableEq VS]
    (s s' : Sequent VA VS) : (s ⊔ s').antecedent = s.antecedent ∪ s'.antecedent :=
  rfl

@[simp]
theorem Sequent.sup_succedent {VA VS : Type*} [DecidableEq VA] [DecidableEq VS]
    (s s' : Sequent VA VS) : (s ⊔ s').succedent = s.succedent ∪ s'.succedent :=
  rfl

@[simp]
theorem Sequent.inf_antecedent {VA VS : Type*} [DecidableEq VA] [DecidableEq VS]
    (s s' : Sequent VA VS) : (s ⊓ s').antecedent = s.antecedent ∩ s'.antecedent :=
  rfl

@[simp]
theorem Sequent.inf_succedent {VA VS : Type*} [DecidableEq VA] [DecidableEq VS]
    (s s' : Sequent VA VS) : (s ⊓ s').succedent = s.succedent ∩ s'.succedent :=
  rfl

/-- Finite type instance on `Sequent VA VS` when `VA` and `VS` are finite. -/
instance Sequent.instFintype (VA VS : Type*) [Fintype VA] [Fintype VS] :
    Fintype (Sequent VA VS) :=
  Fintype.ofEquiv (Finset VA × Finset VS) (Sequent.equivProd VA VS).symm

/-- The poset of sequents over finite variable sets $V_A, V_S$ has cardinality
$2^{|V_A|} \cdot 2^{|V_S|}$. -/
@[simp]
theorem card_sequent (VA VS : Type*) [Fintype VA] [Fintype VS] :
    Fintype.card (Sequent VA VS) = 2 ^ Fintype.card VA * 2 ^ Fintype.card VS := by
  rw [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_finset, Fintype.card_finset]

/-- Interpretation of a sequent $\Gamma \vdash \Delta$ in a Boolean algebra $B$ under a variable
assignment $v : V_A \oplus V_S \to B$ as $\bigvee_{a \in \Gamma} \neg v(a) \vee
\bigvee_{x \in \Delta} v(x)$. -/
def Sequent.evalBoolAlg {VA VS B : Type*} [BooleanAlgebra B] (v : VA ⊕ VS → B)
    (s : Sequent VA VS) : B :=
  (s.antecedent.sup fun a ↦ (v (.inl a))ᶜ) ⊔ (s.succedent.sup fun x ↦ v (.inr x))

/-- Unfolding lemma for `Sequent.evalBoolAlg`. -/
theorem Sequent.evalBoolAlg_def {VA VS B : Type*} [BooleanAlgebra B] (v : VA ⊕ VS → B)
    (s : Sequent VA VS) :
    s.evalBoolAlg v =
      (s.antecedent.sup fun a ↦ (v (.inl a))ᶜ) ⊔ (s.succedent.sup fun x ↦ v (.inr x)) := by
  rfl

/-- Weakening monotonicity: if $s \preceq s'$, then $s$ entails $s'$ under every Boolean algebra
valuation. -/
theorem Sequent.evalBoolAlg_mono {VA VS B : Type*} [BooleanAlgebra B] (v : VA ⊕ VS → B)
    {s s' : Sequent VA VS} (h : s ≤ s') : s.evalBoolAlg v ≤ s'.evalBoolAlg v :=
  sup_le_sup (Finset.sup_mono h.1) (Finset.sup_mono h.2)

/-- Over any nontrivial Boolean algebra $B$, $s \preceq s'$ holds if and only if the Boolean
interpretation of $s$ is below that of $s'$ for every variable valuation into $B$. -/
theorem sequent_le_iff_forall_evalBoolAlg_le_of_nontrivial {VA VS B : Type*}
    [BooleanAlgebra B] [Nontrivial B] {s s' : Sequent VA VS} :
    s ≤ s' ↔ ∀ v : VA ⊕ VS → B, s.evalBoolAlg v ≤ s'.evalBoolAlg v := by
  constructor
  · intro h v
    exact Sequent.evalBoolAlg_mono v h
  · intro h
    classical
    rw [Sequent.le_iff]
    constructor
    · intro a ha
      by_contra ha'
      let v : VA ⊕ VS → B := fun
        | .inl b => if b = a then ⊥ else ⊤
        | .inr _ => ⊥
      have htop : (⊤ : B) ≤ s.evalBoolAlg v := by
        have hmem : (v (.inl a))ᶜ ≤ s.antecedent.sup fun b ↦ (v (.inl b))ᶜ :=
          Finset.le_sup (f := fun b ↦ (v (.inl b))ᶜ) ha
        have hva : (v (.inl a))ᶜ = ⊤ := by simp [v]
        exact hva ▸ hmem.trans le_sup_left
      have hbot : s'.evalBoolAlg v ≤ ⊥ := by
        refine sup_le (Finset.sup_le fun b hb ↦ ?_) (Finset.sup_le fun y _ ↦ ?_)
        · have hba : b ≠ a := fun hEq ↦ ha' (hEq ▸ hb)
          simp [v, hba]
        · simp [v]
      exact top_ne_bot (le_bot_iff.mp ((htop.trans (h v)).trans hbot))
    · intro x hx
      by_contra hx'
      let v : VA ⊕ VS → B := fun
        | .inl _ => ⊤
        | .inr y => if y = x then ⊤ else ⊥
      have htop : (⊤ : B) ≤ s.evalBoolAlg v := by
        have hmem : v (.inr x) ≤ s.succedent.sup fun y ↦ v (.inr y) :=
          Finset.le_sup (f := fun y ↦ v (.inr y)) hx
        have hvx : v (.inr x) = ⊤ := by simp [v]
        exact hvx ▸ hmem.trans le_sup_right
      have hbot : s'.evalBoolAlg v ≤ ⊥ := by
        refine sup_le (Finset.sup_le fun _ _ ↦ ?_) (Finset.sup_le fun y hy ↦ ?_)
        · simp [v]
        · have hyx : y ≠ x := fun hEq ↦ hx' (hEq ▸ hy)
          simp [v, hyx]
      exact top_ne_bot (le_bot_iff.mp ((htop.trans (h v)).trans hbot))

/-- Semantic characterization of the sequent partial order: $s \preceq s'$ holds if and only if
every truth-value assignment $V_A \oplus V_S \to \mathrm{Bool}$ makes the clause of $s$ less than
or equal to the clause of $s'$. -/
theorem sequent_le_iff_forall_evalBoolAlg_le {VA VS : Type*} {s s' : Sequent VA VS} :
    s ≤ s' ↔ ∀ v : VA ⊕ VS → Bool, s.evalBoolAlg v ≤ s'.evalBoolAlg v :=
  sequent_le_iff_forall_evalBoolAlg_le_of_nontrivial (B := Bool)

/-! ### Minimal elements, poset filtrations, and poset barcodes -/

/-- The set $\mathrm{Min}(S)$ of minimal elements of a subset $S$ of a preordered type $P$. -/
def minElements {P : Type*} [Preorder P] (S : Set P) : Set P :=
  {p ∈ S | Minimal (· ∈ S) p}

/-- Unfolding lemma for `minElements`. -/
theorem minElements_def {P : Type*} [Preorder P] (S : Set P) :
    minElements S = {p ∈ S | Minimal (· ∈ S) p} := by
  rfl

@[simp, grind =]
theorem mem_minElements_iff {P : Type*} [Preorder P] {S : Set P} {p : P} :
    p ∈ minElements S ↔ p ∈ S ∧ ∀ q ∈ S, q ≤ p → p ≤ q := by
  simp [minElements, Minimal]

/-- In a partial order, $p \in \mathrm{Min}(S)$ iff $p \in S$ and no strictly smaller element lies
in $S$. -/
theorem mem_minElements_iff_eq {P : Type*} [PartialOrder P] {S : Set P} {p : P} :
    p ∈ minElements S ↔ p ∈ S ∧ ∀ q ∈ S, q ≤ p → q = p := by
  rw [mem_minElements_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hqp ↦ le_antisymm hqp (h hqp), fun h hqp ↦ (h hqp).ge⟩

/-- Every minimal element of $S$ belongs to $S$. -/
theorem minElements_subset {P : Type*} [Preorder P] (S : Set P) : minElements S ⊆ S :=
  fun _ hp ↦ hp.1

/-- The parameter interval $[0, 1] \subseteq \mathbb{R}$ indexing poset filtrations. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- Left endpoint $0 \in [0, 1]$. -/
def unitZero : UnitInterval := ⟨0, by norm_num⟩

/-- Right endpoint $1 \in [0, 1]$. -/
def unitOne : UnitInterval := ⟨1, by norm_num⟩

@[simp]
theorem coe_unitZero : (unitZero : ℝ) = 0 := by
  rfl

@[simp]
theorem coe_unitOne : (unitOne : ℝ) = 1 := by
  rfl

/-- Every parameter in `UnitInterval` is at least `unitZero`. -/
theorem unitZero_le (t : UnitInterval) : unitZero ≤ t :=
  t.2.1

/-- Every parameter in `UnitInterval` is at most `unitOne`. -/
theorem le_unitOne (t : UnitInterval) : t ≤ unitOne :=
  t.2.2

/-- A $[0, 1]$-indexed filtration $\mathcal{F} = (P_t)_{t \in [0, 1]}$ of subsets (subposets) of a
preordered type $P$, satisfying $P_t \subseteq P_{t'}$ whenever $t \le t'$. -/
@[ext]
structure PosetFiltration (P : Type*) [Preorder P] where
  /-- Subposet $P_t \subseteq P$ at filtration parameter $t \in [0, 1]$. -/
  sets : UnitInterval → Set P
  /-- Monotonicity $P_t \subseteq P_{t'}$ for $0 \le t \le t' \le 1$. -/
  monotone' : ∀ ⦃t t' : UnitInterval⦄, t ≤ t' → sets t ⊆ sets t'

/-- Monotonicity of `PosetFiltration.sets`. -/
theorem PosetFiltration.mono {P : Type*} [Preorder P] (F : PosetFiltration P) :
    Monotone F.sets :=
  F.monotone'

/-- The persistence interval $I_p(\mathcal{F}) = \{t \in [0, 1] \mid p \in \mathrm{Min}(P_t)\}$ of
an element $p \in P$ in a poset filtration $\mathcal{F}$. -/
def persistenceInterval {P : Type*} [Preorder P] (F : PosetFiltration P) (p : P) : Set ℝ :=
  {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ minElements (F.sets ⟨t, ht⟩)}

/-- Unfolding lemma for `persistenceInterval`. -/
theorem persistenceInterval_def {P : Type*} [Preorder P] (F : PosetFiltration P) (p : P) :
    persistenceInterval F p =
      {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ minElements (F.sets ⟨t, ht⟩)} := by
  rfl

@[simp, grind =]
theorem mem_persistenceInterval_iff {P : Type*} [Preorder P] (F : PosetFiltration P) (p : P)
    (t : ℝ) :
    t ∈ persistenceInterval F p ↔
      ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ minElements (F.sets ⟨t, ht⟩) := by
  rfl

/-- Membership of a unit-interval parameter in `persistenceInterval F p` reduces to
`minElements`. -/
theorem coe_mem_persistenceInterval_iff {P : Type*} [Preorder P] (F : PosetFiltration P) (p : P)
    (t : UnitInterval) :
    (t : ℝ) ∈ persistenceInterval F p ↔ p ∈ minElements (F.sets t) :=
  ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨t.2, hp⟩⟩

/-- Every persistence interval is contained in $[0, 1]$. -/
theorem persistenceInterval_subset_Icc {P : Type*} [Preorder P] (F : PosetFiltration P) (p : P) :
    persistenceInterval F p ⊆ Set.Icc 0 1 :=
  fun _ ⟨ht, _⟩ ↦ ht

/-- Any element whose persistence interval contains a parameter $t$ belongs to $P_1$. -/
theorem mem_sets_unitOne_of_mem_persistenceInterval {P : Type*} [Preorder P]
    {F : PosetFiltration P} {p : P} {t : ℝ} (ht : t ∈ persistenceInterval F p) :
    p ∈ F.sets unitOne := by
  rcases ht with ⟨htIcc, hp⟩
  exact F.mono (le_unitOne ⟨t, htIcc⟩) hp.1

/-- If $p \notin P_1$, then its persistence interval $I_p(\mathcal{F})$ is empty. -/
theorem persistenceInterval_eq_empty_of_notMem_one {P : Type*} [Preorder P]
    {F : PosetFiltration P} {p : P} (hp : p ∉ F.sets unitOne) :
    persistenceInterval F p = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ hp (mem_sets_unitOne_of_mem_persistenceInterval ht)

/-- Every persistence interval $I_p(\mathcal{F})$ is order-connected in $\mathbb{R}$: once $p$
enters $P_{t_1}$ and remains minimal at $t_2 \ge t_1$, it belongs to and is minimal in $P_t$ for
every intermediate $t \in [t_1, t_2]$. -/
theorem ordConnected_persistenceInterval {P : Type*} [Preorder P] (F : PosetFiltration P) (p : P) :
    (persistenceInterval F p).OrdConnected := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
  rcases ht₁ with ⟨ht₁Icc, hp₁⟩
  rcases ht₂ with ⟨ht₂Icc, hp₂⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁Icc.1.trans ht.1, ht.2.trans ht₂Icc.2⟩
  refine ⟨htIcc, ?_⟩
  rw [mem_minElements_iff] at hp₁ hp₂ ⊢
  have hle1 : (⟨t₁, ht₁Icc⟩ : UnitInterval) ≤ ⟨t, htIcc⟩ := ht.1
  have hle2 : (⟨t, htIcc⟩ : UnitInterval) ≤ ⟨t₂, ht₂Icc⟩ := ht.2
  exact ⟨F.mono hle1 hp₁.1, fun q hq hqp ↦ hp₂.2 q (F.mono hle2 hq) hqp⟩

/-- Every persistence interval $I_p(\mathcal{F})$ is Borel measurable in $\mathbb{R}$. -/
theorem measurableSet_persistenceInterval {P : Type*} [Preorder P] (F : PosetFiltration P)
    (p : P) : MeasurableSet (persistenceInterval F p) :=
  (ordConnected_persistenceInterval F p).measurableSet

/-- The barcode of a poset filtration $\mathcal{F}$, consisting of pairs $(p, I_p(\mathcal{F}))$
with $p \in P_1$ and $I_p(\mathcal{F}) \neq \emptyset$. -/
def posetBarcode {P : Type*} [Preorder P] (F : PosetFiltration P) : Set (P × Set ℝ) :=
  {q | q.1 ∈ F.sets unitOne ∧ q.2 = persistenceInterval F q.1 ∧ q.2.Nonempty}

/-- Unfolding lemma for `posetBarcode`. -/
theorem posetBarcode_def {P : Type*} [Preorder P] (F : PosetFiltration P) :
    posetBarcode F =
      {q | q.1 ∈ F.sets unitOne ∧ q.2 = persistenceInterval F q.1 ∧ q.2.Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_posetBarcode_iff {P : Type*} [Preorder P] (F : PosetFiltration P) (q : P × Set ℝ) :
    q ∈ posetBarcode F ↔ q.2 = persistenceInterval F q.1 ∧ (persistenceInterval F q.1).Nonempty :=
  ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h2 ▸ h3⟩,
    fun ⟨h2, t, ht⟩ ↦ ⟨mem_sets_unitOne_of_mem_persistenceInterval ht, h2, h2 ▸ ⟨t, ht⟩⟩⟩

/-- Closed-entry condition on a poset filtration: every element $p \in P_1$ enters the filtration
on a closed ray $[b, 1] \subseteq [0, 1]$. -/
def PosetFiltration.HasClosedEntry {P : Type*} [Preorder P] (F : PosetFiltration P) : Prop :=
  ∀ p ∈ F.sets unitOne, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∀ t : UnitInterval, p ∈ F.sets t ↔ b ≤ (t : ℝ)

/-- Unfolding lemma for `PosetFiltration.HasClosedEntry`. -/
theorem PosetFiltration.hasClosedEntry_def {P : Type*} [Preorder P] (F : PosetFiltration P) :
    F.HasClosedEntry =
      (∀ p ∈ F.sets unitOne,
        ∃ b ∈ Set.Icc (0 : ℝ) 1, ∀ t : UnitInterval, p ∈ F.sets t ↔ b ≤ (t : ℝ)) := by
  rfl

/-- Sufficient condition for `PosetFiltration.HasClosedEntry` when every element of $P$ has an
entry threshold in $[0, 1]$. -/
theorem PosetFiltration.hasClosedEntry_of_forall {P : Type*} [Preorder P]
    {F : PosetFiltration P}
    (h : ∀ p : P, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∀ t : UnitInterval, p ∈ F.sets t ↔ b ≤ (t : ℝ)) :
    F.HasClosedEntry :=
  fun p _ ↦ h p

/-- `PosetFiltration.HasClosedEntry` holds if and only if for every $p \in P$, the parameter set
$\{t \in [0, 1] \mid p \in P_t\}$ is closed in $\mathbb{R}$. -/
theorem PosetFiltration.hasClosedEntry_iff_isClosed {P : Type*} [Preorder P]
    (F : PosetFiltration P) :
    F.HasClosedEntry ↔
      ∀ p : P, IsClosed {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ F.sets ⟨t, ht⟩} := by
  constructor
  · intro hF p
    by_cases hp1 : p ∈ F.sets unitOne
    · rcases hF p hp1 with ⟨b, hb, hbp⟩
      have hEq : {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ F.sets ⟨t, ht⟩} = Set.Icc b 1 := by
        ext t
        constructor
        · rintro ⟨ht, hpt⟩
          exact ⟨(hbp ⟨t, ht⟩).mp hpt, ht.2⟩
        · rintro ⟨hbt, ht1⟩
          have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.trans hbt, ht1⟩
          exact ⟨ht, (hbp ⟨t, ht⟩).mpr hbt⟩
      rw [hEq]
      exact isClosed_Icc
    · have hEq : {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ F.sets ⟨t, ht⟩} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro ht hpt
        exact hp1 (F.mono (le_unitOne ⟨t, ht⟩) hpt)
      rw [hEq]
      exact isClosed_empty
  · intro hClosed p hp1
    let E : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, p ∈ F.sets ⟨t, ht⟩}
    have hne : E.Nonempty := ⟨1, unitOne.2, hp1⟩
    have hbdd : BddBelow E := ⟨0, fun _ ⟨ht, _⟩ ↦ ht.1⟩
    have hmem : sInf E ∈ E := (hClosed p).csInf_mem hne hbdd
    rcases hmem with ⟨hbIcc, hpb⟩
    refine ⟨sInf E, hbIcc, fun t ↦ ⟨fun hpt ↦ csInf_le hbdd ⟨t.2, hpt⟩, fun hle ↦ ?_⟩⟩
    have hle' : (⟨sInf E, hbIcc⟩ : UnitInterval) ≤ t := hle
    exact F.mono hle' hpb

/-- In a finite poset with closed entry thresholds, any nonempty persistence interval of an element
$p \notin \mathrm{Min}(P_1)$ is a half-open interval $[b, d)$ with $0 \le b < d \le 1$. -/
theorem persistenceInterval_eq_Ico_of_notMem_minElements_unitOne {P : Type*} [PartialOrder P]
    [Finite P] {F : PosetFiltration P} (hF : F.HasClosedEntry) {p : P}
    (hne : (persistenceInterval F p).Nonempty) (hp1 : p ∉ minElements (F.sets unitOne)) :
    ∃ b d : ℝ, 0 ≤ b ∧ b < d ∧ d ≤ 1 ∧ persistenceInterval F p = Set.Ico b d := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rcases hne with ⟨t₀, ht₀⟩
  have hpOne : p ∈ F.sets unitOne := mem_sets_unitOne_of_mem_persistenceInterval ht₀
  rcases hF p hpOne with ⟨b, hb, hbp⟩
  have hexistsKiller : ∃ q ∈ F.sets unitOne, q < p := by
    rw [mem_minElements_iff_eq] at hp1
    push Not at hp1
    rcases hp1 hpOne with ⟨q, hq1, hqp, hne'⟩
    exact ⟨q, hq1, lt_of_le_of_ne hqp hne'⟩
  let K : Finset P := Finset.univ.filter fun q ↦ q ∈ F.sets unitOne ∧ q < p
  have hK : K.Nonempty := by
    rcases hexistsKiller with ⟨q, hq1, hqp⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hqp⟩⟩
  let entryOf : P → ℝ := fun q ↦
    if hq : q ∈ F.sets unitOne then (hF q hq).choose else 1
  have hentry_mem : ∀ q ∈ F.sets unitOne, entryOf q ∈ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    simp only [entryOf, hq, ↓reduceDIte]
    exact (hF q hq).choose_spec.1
  have hentry_iff : ∀ q (hq : q ∈ F.sets unitOne) (t : UnitInterval),
      q ∈ F.sets t ↔ entryOf q ≤ (t : ℝ) := by
    intro q hq t
    simp only [entryOf, hq, ↓reduceDIte]
    exact (hF q hq).choose_spec.2 t
  let d : ℝ := K.inf' hK entryOf
  have hd_le_one : d ≤ 1 := by
    rcases hK with ⟨q₀, hq₀K⟩
    exact (Finset.inf'_le entryOf hq₀K).trans (hentry_mem q₀ (Finset.mem_filter.mp hq₀K).2.1).2
  have hEq : persistenceInterval F p = Set.Ico b d := by
    ext t
    constructor
    · rintro ⟨ht, hpt⟩
      rw [mem_minElements_iff_eq] at hpt
      have hbt : b ≤ t := (hbp ⟨t, ht⟩).mp hpt.1
      have htd : t < d := by
        rw [Finset.lt_inf'_iff]
        intro q hqK
        have hq' := (Finset.mem_filter.mp hqK).2
        by_contra hnotlt
        have hqt : q ∈ F.sets ⟨t, ht⟩ :=
          (hentry_iff q hq'.1 ⟨t, ht⟩).mpr (le_of_not_gt hnotlt)
        exact hq'.2.ne (hpt.2 q hqt hq'.2.le)
      exact ⟨hbt, htd⟩
    · rintro ⟨hbt, htd⟩
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.trans hbt, htd.le.trans hd_le_one⟩
      refine ⟨ht, ?_⟩
      rw [mem_minElements_iff_eq]
      refine ⟨(hbp ⟨t, ht⟩).mpr hbt, fun q hqt hqp ↦ ?_⟩
      by_contra hne'
      have hqlt : q < p := lt_of_le_of_ne hqp hne'
      have hq1 : q ∈ F.sets unitOne := F.mono (le_unitOne ⟨t, ht⟩) hqt
      have hqK : q ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq1, hqlt⟩
      have hd_le_q : d ≤ entryOf q := Finset.inf'_le entryOf hqK
      have hq_le_t : entryOf q ≤ t := (hentry_iff q hq1 ⟨t, ht⟩).mp hqt
      exact not_lt_of_ge (hd_le_q.trans hq_le_t) htd
  have hbd : b < d := by
    have hIcoNe : (Set.Ico b d).Nonempty := hEq ▸ ⟨t₀, ht₀⟩
    exact Set.nonempty_Ico.mp hIcoNe
  exact ⟨b, d, hb.1, hbd, hd_le_one, hEq⟩

/-- In a poset filtration with closed entry thresholds, any nonempty persistence interval of an
element $p \in \mathrm{Min}(P_1)$ is a closed interval $[b, 1]$ with $0 \le b \le 1$. -/
theorem persistenceInterval_eq_Icc_of_mem_minElements_unitOne {P : Type*} [PartialOrder P]
    {F : PosetFiltration P} (hF : F.HasClosedEntry) {p : P}
    (hp1 : p ∈ minElements (F.sets unitOne)) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ persistenceInterval F p = Set.Icc b 1 := by
  rcases hF p hp1.1 with ⟨b, hb, hbp⟩
  refine ⟨b, hb.1, hb.2, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, hpt⟩
    exact ⟨(hbp ⟨t, ht⟩).mp hpt.1, ht.2⟩
  · rintro ⟨hbt, ht1⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.trans hbt, ht1⟩
    refine ⟨ht, ?_⟩
    rw [mem_minElements_iff_eq] at hp1 ⊢
    exact ⟨(hbp ⟨t, ht⟩).mpr hbt, fun q hqt hqp ↦ hp1.2 q (F.mono (le_unitOne ⟨t, ht⟩) hqt) hqp⟩

/-! ### Data maps, fuzzy inclusions, Filtration I, and Filtration II -/

/-- A measurable data map $[[\cdot]] : V_A \oplus V_S \to \mathfrak{M}$ assigning to each
antecedent and succedent variable a measurable subset of $X$. -/
@[ext]
structure DataMap (VA VS X : Type*) [MeasurableSpace X] where
  /-- Assignment of subsets of $X$ to variables in $V_A \oplus V_S$. -/
  toFun : VA ⊕ VS → Set X
  /-- Every variable image is measurable. -/
  measurableSet' : ∀ v : VA ⊕ VS, MeasurableSet (toFun v)

/-- `FunLike` coercion from `DataMap VA VS X` to `VA ⊕ VS → Set X`. -/
instance instFunLikeDataMap (VA VS X : Type*) [MeasurableSpace X] :
    FunLike (DataMap VA VS X) (VA ⊕ VS) (Set X) where
  coe := DataMap.toFun
  coe_injective _ _ h := DataMap.ext h

@[simp]
theorem DataMap.coe_mk {VA VS X : Type*} [MeasurableSpace X] (f : VA ⊕ VS → Set X)
    (hf : ∀ v, MeasurableSet (f v)) : ⇑(DataMap.mk f hf) = f :=
  rfl

/-- Every set assigned by a `DataMap` is measurable. -/
theorem DataMap.measurableSet_apply {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (v : VA ⊕ VS) : MeasurableSet (D v) :=
  D.measurableSet' v

/-- Conjunction set $\bigcap_{a \in \Gamma} [[a]]$ of the antecedent of a sequent $s$. -/
def DataMap.antecedentSet {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    (s : Sequent VA VS) : Set X :=
  ⋂ a ∈ s.antecedent, D (.inl a)

/-- Disjunction set $\bigcup_{x \in \Delta} [[x]]$ of the succedent of a sequent $s$. -/
def DataMap.succedentSet {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    (s : Sequent VA VS) : Set X :=
  ⋃ x ∈ s.succedent, D (.inr x)

/-- Classical truth set $\bigcup_{a \in \Gamma} [[a]]^c \cup \bigcup_{x \in \Delta} [[x]]$ of a
sequent $s$ under a data map $D$. -/
def DataMap.truthSet {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    (s : Sequent VA VS) : Set X :=
  (⋃ a ∈ s.antecedent, (D (.inl a))ᶜ) ∪ (⋃ x ∈ s.succedent, D (.inr x))

/-- Unfolding lemma for `DataMap.antecedentSet`. -/
theorem DataMap.antecedentSet_def {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    (s : Sequent VA VS) : D.antecedentSet s = ⋂ a ∈ s.antecedent, D (.inl a) := by
  rfl

/-- Unfolding lemma for `DataMap.succedentSet`. -/
theorem DataMap.succedentSet_def {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    (s : Sequent VA VS) : D.succedentSet s = ⋃ x ∈ s.succedent, D (.inr x) := by
  rfl

/-- Unfolding lemma for `DataMap.truthSet`. -/
theorem DataMap.truthSet_def {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    (s : Sequent VA VS) :
    D.truthSet s = (⋃ a ∈ s.antecedent, (D (.inl a))ᶜ) ∪ (⋃ x ∈ s.succedent, D (.inr x)) := by
  rfl

/-- De Morgan identity relating `DataMap.truthSet` to the complement of `DataMap.antecedentSet`
and `DataMap.succedentSet`. -/
theorem DataMap.truthSet_eq_compl_diff {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    D.truthSet s = (D.antecedentSet s)ᶜ ∪ D.succedentSet s := by
  simp [DataMap.truthSet, DataMap.antecedentSet, DataMap.succedentSet]

/-- Equivalent representation of `DataMap.truthSet` as the complement of the counterexample locus
`D.antecedentSet s \ D.succedentSet s`. -/
theorem DataMap.truthSet_eq_sdiff_compl {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    D.truthSet s = (D.antecedentSet s \ D.succedentSet s)ᶜ := by
  rw [DataMap.truthSet_eq_compl_diff, Set.compl_sdiff, Set.union_comm]

/-- The truth set of a sequent under $D$ coincides with `Sequent.evalBoolAlg` in the power-set
Boolean algebra `Set X`. -/
theorem DataMap.truthSet_eq_evalBoolAlg {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    D.truthSet s = s.evalBoolAlg D := by
  simp [DataMap.truthSet, Sequent.evalBoolAlg, Finset.sup_set_eq_biUnion]

/-- Monotonicity of `DataMap.truthSet` with respect to the sequent partial order. -/
theorem DataMap.truthSet_mono {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X)
    {s s' : Sequent VA VS} (h : s ≤ s') : D.truthSet s ⊆ D.truthSet s' := by
  rw [D.truthSet_eq_evalBoolAlg, D.truthSet_eq_evalBoolAlg]
  exact Sequent.evalBoolAlg_mono D h

@[simp]
theorem DataMap.antecedentSet_bot {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X) :
    D.antecedentSet (⊥ : Sequent VA VS) = Set.univ := by
  simp [DataMap.antecedentSet]

@[simp]
theorem DataMap.succedentSet_bot {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X) :
    D.succedentSet (⊥ : Sequent VA VS) = ∅ := by
  simp [DataMap.succedentSet]

@[simp]
theorem DataMap.truthSet_bot {VA VS X : Type*} [MeasurableSpace X] (D : DataMap VA VS X) :
    D.truthSet (⊥ : Sequent VA VS) = ∅ := by
  simp [DataMap.truthSet]

/-- `DataMap.antecedentSet` is measurable for every sequent. -/
theorem DataMap.measurableSet_antecedentSet {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (s : Sequent VA VS) : MeasurableSet (D.antecedentSet s) :=
  Finset.measurableSet_biInter s.antecedent fun a _ ↦ D.measurableSet_apply (.inl a)

/-- `DataMap.succedentSet` is measurable for every sequent. -/
theorem DataMap.measurableSet_succedentSet {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (s : Sequent VA VS) : MeasurableSet (D.succedentSet s) :=
  Finset.measurableSet_biUnion s.succedent fun x _ ↦ D.measurableSet_apply (.inr x)

/-- `DataMap.truthSet` is measurable for every sequent. -/
theorem DataMap.measurableSet_truthSet {VA VS X : Type*} [MeasurableSpace X]
    (D : DataMap VA VS X) (s : Sequent VA VS) : MeasurableSet (D.truthSet s) := by
  rw [D.truthSet_eq_compl_diff]
  exact (D.measurableSet_antecedentSet s).compl.union (D.measurableSet_succedentSet s)

/-- Fuzzy set inclusion $S \subset_t T$ with respect to a measure $m$, written cleared of
denominators as $t \cdot m(S) \le m(S \cap T)$ so that null sets $m(S) = 0$ are vacuously
included at every threshold $t \in [0, 1]$. -/
def fuzzySubset {X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X) (t : ℝ)
    (S T : Set X) : Prop :=
  t * m.real S ≤ m.real (S ∩ T)

/-- Unfolding lemma for `fuzzySubset`. -/
theorem fuzzySubset_def {X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X) (t : ℝ)
    (S T : Set X) : fuzzySubset m t S T = (t * m.real S ≤ m.real (S ∩ T)) := by
  rfl

/-- When $m(S) > 0$, `fuzzySubset m t S T` is equivalent to the conditional ratio inequality
$m(S \cap T) / m(S) \ge t$. -/
theorem fuzzySubset_iff_div {X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (t : ℝ) {S T : Set X} (hS : 0 < m.real S) :
    fuzzySubset m t S T ↔ t ≤ m.real (S ∩ T) / m.real S :=
  (le_div_iff₀ hS).symm

/-- `fuzzySubset` is antitone in the threshold parameter $t$: if $t_1 \le t_2$ and
$S \subset_{t_2} T$, then $S \subset_{t_1} T$. -/
theorem fuzzySubset_anti_t {X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {S T : Set X} (h : fuzzySubset m t₂ S T) :
    fuzzySubset m t₁ S T :=
  (mul_le_mul_of_nonneg_right ht MeasureTheory.measureReal_nonneg).trans h

/-- For $t \le 0$, `fuzzySubset m t S T` holds unconditionally for all sets $S, T$. -/
theorem fuzzySubset_zero {X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    {t : ℝ} (ht : t ≤ 0) (S T : Set X) : fuzzySubset m t S T :=
  (mul_nonpos_of_nonpos_of_nonneg ht MeasureTheory.measureReal_nonneg).trans
    MeasureTheory.measureReal_nonneg

/-- Filtration I $\mathcal{F}'([[\cdot]])$ on `Sequent VA VS`, where $s \in \mathcal{S}'_t$ iff
$\bigcap_{a \in \Gamma} [[a]] \subset_{1 - t} \bigcup_{x \in \Delta} [[x]]$. -/
def filtrationI {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (D : DataMap VA VS X) : PosetFiltration (Sequent VA VS) where
  sets t := {s | fuzzySubset m (1 - (t : ℝ)) (D.antecedentSet s) (D.succedentSet s)}
  monotone' _ _ htt' _ hs :=
    fuzzySubset_anti_t m (sub_le_sub_left (Subtype.coe_le_coe.mpr htt') 1) hs

@[simp, grind =]
theorem mem_filtrationI_sets_iff {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (t : UnitInterval) (s : Sequent VA VS) :
    s ∈ (filtrationI m D).sets t ↔
      fuzzySubset m (1 - (t : ℝ)) (D.antecedentSet s) (D.succedentSet s) := by
  rfl

/-- At $t = 1$, Filtration I contains every sequent: $\mathcal{S}'_1([[\cdot]]) = \mathcal{S}$. -/
@[simp]
theorem filtrationI_sets_unitOne {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) :
    (filtrationI m D).sets unitOne = Set.univ := by
  ext s
  simp only [mem_filtrationI_sets_iff, coe_unitOne, sub_self, Set.mem_univ, iff_true]
  exact fuzzySubset_zero m le_rfl _ _

/-- Closed-form entry threshold of a sequent $s$ in Filtration I: $0$ when the antecedent has
zero real measure, and $1 - m(A \cap B) / m(A)$ otherwise. -/
noncomputable def filtrationIEntryTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (s : Sequent VA VS) : ℝ :=
  if m.real (D.antecedentSet s) = 0 then 0
  else 1 - m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s)

/-- On any finite measure space, `filtrationIEntryTime m D s` lies in $[0, 1]$. -/
theorem filtrationIEntryTime_mem_Icc {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    filtrationIEntryTime m D s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold filtrationIEntryTime
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < m.real (D.antecedentSet s) :=
      lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm h0)
    have hle : m.real (D.antecedentSet s ∩ D.succedentSet s) ≤ m.real (D.antecedentSet s) :=
      MeasureTheory.measureReal_mono Set.inter_subset_left
    have hdiv_nonneg :
        0 ≤ m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) :=
      div_nonneg MeasureTheory.measureReal_nonneg hpos.le
    have hdiv_le_one :
        m.real (D.antecedentSet s ∩ D.succedentSet s) / m.real (D.antecedentSet s) ≤ 1 :=
      (div_le_one hpos).mpr hle
    exact ⟨sub_nonneg.mpr hdiv_le_one, sub_le_self 1 hdiv_nonneg⟩

/-- Characterization of membership in `(filtrationI m D).sets t` via `filtrationIEntryTime`. -/
theorem mem_filtrationI_sets_iff_entryTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (t : UnitInterval) (s : Sequent VA VS) :
    s ∈ (filtrationI m D).sets t ↔ filtrationIEntryTime m D s ≤ (t : ℝ) := by
  rw [mem_filtrationI_sets_iff]
  unfold filtrationIEntryTime fuzzySubset
  split_ifs with h0
  · simp only [h0, mul_zero]
    exact ⟨fun _ ↦ t.2.1, fun _ ↦ MeasureTheory.measureReal_nonneg⟩
  · have hpos : 0 < m.real (D.antecedentSet s) :=
      lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm h0)
    rw [← le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- Filtration I satisfies `PosetFiltration.HasClosedEntry` on every finite measure space
(in particular on every probability space). -/
theorem hasClosedEntry_filtrationI {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] (D : DataMap VA VS X) :
    (filtrationI m D).HasClosedEntry :=
  PosetFiltration.hasClosedEntry_of_forall fun s ↦
    ⟨filtrationIEntryTime m D s, filtrationIEntryTime_mem_Icc m D s,
      fun t ↦ mem_filtrationI_sets_iff_entryTime m D t s⟩

/-- Filtration II $\mathcal{F}''([[\cdot]])$ on `Sequent VA VS`, defined with the monotonicity-
preserving threshold $m(\bigcup_{a \in \Gamma} [[a]]^c \cup \bigcup_{x \in \Delta} [[x]]) \ge
1 - t$. -/
def filtrationII {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (D : DataMap VA VS X) : PosetFiltration (Sequent VA VS) where
  sets t := {s | 1 - (t : ℝ) ≤ m.real (D.truthSet s)}
  monotone' _ _ htt' _ hs := (sub_le_sub_left (Subtype.coe_le_coe.mpr htt') 1).trans hs

@[simp, grind =]
theorem mem_filtrationII_sets_iff {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (t : UnitInterval) (s : Sequent VA VS) :
    s ∈ (filtrationII m D).sets t ↔ 1 - (t : ℝ) ≤ m.real (D.truthSet s) := by
  rfl

/-- At $t = 1$, Filtration II contains every sequent: $\mathcal{S}''_1([[\cdot]]) = \mathcal{S}$. -/
@[simp]
theorem filtrationII_sets_unitOne {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) :
    (filtrationII m D).sets unitOne = Set.univ := by
  ext s
  simp

/-- Each subposet $\mathcal{S}''_t([[\cdot]])$ of Filtration II on a finite measure space is
upward-closed in `Sequent VA VS`. -/
theorem isUpperSet_filtrationII_sets {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] (D : DataMap VA VS X)
    (t : UnitInterval) : IsUpperSet ((filtrationII m D).sets t) :=
  fun _ _ hle hs ↦ hs.trans (MeasureTheory.measureReal_mono (D.truthSet_mono hle))

/-- Closed-form entry threshold $1 - m(\mathrm{truthSet}(s))$ of a sequent $s$ in Filtration II. -/
noncomputable def filtrationIIEntryTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (s : Sequent VA VS) : ℝ :=
  1 - m.real (D.truthSet s)

/-- On any probability space, `filtrationIIEntryTime m D s` lies in $[0, 1]$. -/
theorem filtrationIIEntryTime_mem_Icc {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m]
    (D : DataMap VA VS X) (s : Sequent VA VS) :
    filtrationIIEntryTime m D s ∈ Set.Icc (0 : ℝ) 1 := by
  have hle1 : m.real (D.truthSet s) ≤ 1 := by
    calc m.real (D.truthSet s) ≤ m.real Set.univ :=
          MeasureTheory.measureReal_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.probReal_univ
  exact ⟨sub_nonneg.mpr hle1, sub_le_self 1 MeasureTheory.measureReal_nonneg⟩

/-- Characterization of membership in `(filtrationII m D).sets t` via `filtrationIIEntryTime`. -/
theorem mem_filtrationII_sets_iff_entryTime {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) (t : UnitInterval) (s : Sequent VA VS) :
    s ∈ (filtrationII m D).sets t ↔ filtrationIIEntryTime m D s ≤ (t : ℝ) := by
  rw [mem_filtrationII_sets_iff, filtrationIIEntryTime]
  constructor <;> intro h <;> linarith

/-- Filtration II satisfies `PosetFiltration.HasClosedEntry` on every probability space. -/
theorem hasClosedEntry_filtrationII {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m] (D : DataMap VA VS X) :
    (filtrationII m D).HasClosedEntry :=
  PosetFiltration.hasClosedEntry_of_forall fun s ↦
    ⟨filtrationIIEntryTime m D s, filtrationIIEntryTime_mem_Icc m D s,
      fun t ↦ mem_filtrationII_sets_iff_entryTime m D t s⟩

/-- On any probability space, the empty sequent $\bot = (\emptyset \vdash \emptyset)$ has
Filtration I persistence interval $[1, 1] = \{1\}$. -/
theorem persistenceInterval_filtrationI_bot {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure m] (D : DataMap VA VS X) :
    persistenceInterval (filtrationI m D) (⊥ : Sequent VA VS) = Set.Icc 1 1 := by
  ext t
  constructor
  · rintro ⟨ht, hbot⟩
    have hmem : (⊥ : Sequent VA VS) ∈ (filtrationI m D).sets ⟨t, ht⟩ := hbot.1
    rw [mem_filtrationI_sets_iff, fuzzySubset, DataMap.antecedentSet_bot, DataMap.succedentSet_bot,
      Set.inter_empty, MeasureTheory.measureReal_empty, MeasureTheory.probReal_univ, mul_one]
      at hmem
    exact ⟨by linarith, ht.2⟩
  · rintro ⟨h1t, ht1⟩
    have htEq : t = 1 := le_antisymm ht1 h1t
    subst htEq
    refine ⟨unitOne.2, ?_⟩
    rw [mem_minElements_iff_eq, mem_filtrationI_sets_iff]
    exact ⟨fuzzySubset_zero m (by norm_num) _ _, fun q _ hq ↦ le_bot_iff.mp hq⟩

/-- On any measure space, the empty sequent $\bot = (\emptyset \vdash \emptyset)$ has
Filtration II persistence interval $[1, 1] = \{1\}$. -/
theorem persistenceInterval_filtrationII_bot {VA VS X : Type*} [MeasurableSpace X]
    (m : MeasureTheory.Measure X) (D : DataMap VA VS X) :
    persistenceInterval (filtrationII m D) (⊥ : Sequent VA VS) = Set.Icc 1 1 := by
  ext t
  constructor
  · rintro ⟨ht, hbot⟩
    have hmem : (⊥ : Sequent VA VS) ∈ (filtrationII m D).sets ⟨t, ht⟩ := hbot.1
    rw [mem_filtrationII_sets_iff, DataMap.truthSet_bot, MeasureTheory.measureReal_empty] at hmem
    exact ⟨by linarith, ht.2⟩
  · rintro ⟨h1t, ht1⟩
    have htEq : t = 1 := le_antisymm ht1 h1t
    subst htEq
    refine ⟨unitOne.2, ?_⟩
    rw [mem_minElements_iff_eq]
    exact ⟨by simp, fun q _ hq ↦ le_bot_iff.mp hq⟩

/-- Sublevel set family $\{s \mid m(\mathrm{truthSet}(s)) \le 1 - t\}$ reversing the inequality in
`filtrationII`. -/
def filtrationIILiteralSet {VA VS X : Type*} [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (D : DataMap VA VS X) (t : UnitInterval) : Set (Sequent VA VS) :=
  {s | m.real (D.truthSet s) ≤ 1 - (t : ℝ)}

/-! ### Worked five-point example and benchmarks -/

/-- Normalized uniform counting probability measure $\frac{1}{5} \cdot \mathrm{count}$ on
`Fin 5`. -/
noncomputable def exampleMeasure : MeasureTheory.Measure (Fin 5) :=
  (1 / 5 : ℝ≥0∞) • MeasureTheory.Measure.count

/-- `exampleMeasure` is a probability measure on `Fin 5`. -/
instance instIsProbabilityMeasureExampleMeasure :
    MeasureTheory.IsProbabilityMeasure exampleMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set (Fin 5)) = ↑(Finset.univ : Finset (Fin 5)) :=
      Finset.coe_univ.symm
    rw [exampleMeasure, smul_apply, smul_eq_mul, huniv,
      MeasureTheory.Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

/-- Real measure of any finite subset of `Fin 5` under `exampleMeasure` is `A.card / 5`. -/
theorem exampleMeasure_real_coe_finset (A : Finset (Fin 5)) :
    exampleMeasure.real (A : Set (Fin 5)) = (A.card : ℝ) / 5 := by
  rw [exampleMeasure, MeasureTheory.measureReal_ennreal_smul_apply, MeasureTheory.Measure.real,
    MeasureTheory.Measure.count_apply_finset]
  have h15 : (1 / 5 : ℝ≥0∞).toReal = 1 / 5 := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [h15, ENNReal.toReal_natCast]
  ring

/-- Explicit benchmark demonstrating that `fuzzySubset` is not transitive: on the five-point
probability space `(Fin 5, exampleMeasure)` at threshold $t = 1 / 2$, the positive-measure sets
$S = \{0, 1\}$, $T = \{1, 2\}$, $U = \{2\}$ satisfy $S \subset_{1/2} T$ and $T \subset_{1/2} U$,
whereas $S \not\subset_{1/2} U$. -/
theorem exists_not_trans_fuzzySubset :
    ∃ (X : Type) (_ : MeasurableSpace X) (m : MeasureTheory.Measure X)
      (_ : MeasureTheory.IsProbabilityMeasure m) (t : ℝ) (S T U : Set X),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ MeasurableSet S ∧ MeasurableSet T ∧ MeasurableSet U ∧
      0 < m.real S ∧ 0 < m.real T ∧ 0 < m.real U ∧
      fuzzySubset m t S T ∧ fuzzySubset m t T U ∧ ¬ fuzzySubset m t S U := by
  let A : Finset (Fin 5) := {0, 1}
  let B : Finset (Fin 5) := {1, 2}
  let C : Finset (Fin 5) := {2}
  refine ⟨Fin 5, inferInstance, exampleMeasure, inferInstance, 1 / 2, A, B, C,
    by norm_num, MeasurableSet.of_discrete, MeasurableSet.of_discrete, MeasurableSet.of_discrete,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleMeasure_real_coe_finset]
    have hcard : A.card = 2 := by decide
    rw [hcard]; norm_num
  · rw [exampleMeasure_real_coe_finset]
    have hcard : B.card = 2 := by decide
    rw [hcard]; norm_num
  · rw [exampleMeasure_real_coe_finset]
    have hcard : C.card = 1 := by decide
    rw [hcard]; norm_num
  · rw [fuzzySubset, ← Finset.coe_inter, exampleMeasure_real_coe_finset,
      exampleMeasure_real_coe_finset]
    have h1 : A.card = 2 := by decide
    have h2 : (A ∩ B).card = 1 := by decide
    rw [h1, h2]; norm_num
  · rw [fuzzySubset, ← Finset.coe_inter, exampleMeasure_real_coe_finset,
      exampleMeasure_real_coe_finset]
    have h1 : B.card = 2 := by decide
    have h2 : (B ∩ C).card = 1 := by decide
    rw [h1, h2]; norm_num
  · rw [fuzzySubset, ← Finset.coe_inter, exampleMeasure_real_coe_finset,
      exampleMeasure_real_coe_finset]
    have h1 : A.card = 2 := by decide
    have h2 : (A ∩ C).card = 0 := by decide
    rw [h1, h2]; norm_num

/-- Underlying finite-set assignment for the five-point worked data map on `Fin 5`, where
antecedent variables $0, 1 \in \mathrm{Fin}\,2$ represent $a, b$ and succedent variables
$0, 1 \in \mathrm{Fin}\,2$ represent $x, y$. -/
def exampleDataFinset : Fin 2 ⊕ Fin 2 → Finset (Fin 5)
  | .inl 0 => {0, 1, 2, 3}
  | .inl 1 => {1, 2, 3, 4}
  | .inr 0 => {0, 1, 2}
  | .inr 1 => {2, 3, 4}

/-- The four-variable worked data map on `Fin 5` defined by $[[a]] = \{0, 1, 2, 3\}$,
$[[b]] = \{1, 2, 3, 4\}$, $[[x]] = \{0, 1, 2\}$, and $[[y]] = \{2, 3, 4\}$. -/
def exampleDataMap : DataMap (Fin 2) (Fin 2) (Fin 5) where
  toFun v := exampleDataFinset v
  measurableSet' _ := MeasurableSet.of_discrete

@[simp]
theorem exampleDataMap_inl_zero : exampleDataMap (.inl 0) = ({0, 1, 2, 3} : Set (Fin 5)) := by
  simp [exampleDataMap, exampleDataFinset]

@[simp]
theorem exampleDataMap_inl_one : exampleDataMap (.inl 1) = ({1, 2, 3, 4} : Set (Fin 5)) := by
  simp [exampleDataMap, exampleDataFinset]

@[simp]
theorem exampleDataMap_inr_zero : exampleDataMap (.inr 0) = ({0, 1, 2} : Set (Fin 5)) := by
  simp [exampleDataMap, exampleDataFinset]

@[simp]
theorem exampleDataMap_inr_one : exampleDataMap (.inr 1) = ({2, 3, 4} : Set (Fin 5)) := by
  simp [exampleDataMap, exampleDataFinset]

private def exampleTruthFinset (s : Sequent (Fin 2) (Fin 2)) : Finset (Fin 5) :=
  (s.antecedent.biUnion fun a ↦ (exampleDataFinset (.inl a))ᶜ) ∪
    (s.succedent.biUnion fun x ↦ exampleDataFinset (.inr x))

private lemma coe_exampleTruthFinset (s : Sequent (Fin 2) (Fin 2)) :
    (exampleTruthFinset s : Set (Fin 5)) = exampleDataMap.truthSet s := by
  simp [exampleTruthFinset, DataMap.truthSet, exampleDataMap]

private lemma example_truthSet_measure (s : Sequent (Fin 2) (Fin 2)) :
    exampleMeasure.real (exampleDataMap.truthSet s) = ((exampleTruthFinset s).card : ℝ) / 5 := by
  rw [← coe_exampleTruthFinset, exampleMeasure_real_coe_finset]

private def exampleBirthNum (s : Sequent (Fin 2) (Fin 2)) : ℕ :=
  5 - (exampleTruthFinset s).card

private lemma exampleBirthNum_le_five (s : Sequent (Fin 2) (Fin 2)) :
    exampleBirthNum s ≤ 5 :=
  Nat.sub_le _ _

private lemma example_entryTime_eq (s : Sequent (Fin 2) (Fin 2)) :
    filtrationIIEntryTime exampleMeasure exampleDataMap s = (exampleBirthNum s : ℝ) / 5 := by
  have hle : (exampleTruthFinset s).card ≤ 5 :=
    (Finset.card_le_univ _).trans (by simp)
  rw [filtrationIIEntryTime, example_truthSet_measure, exampleBirthNum, Nat.cast_sub hle]
  ring

/-- For `exampleMeasure` and `exampleDataMap`, `filtrationIILiteralSet` at $t = 1$ does not equal
`Set.univ`, showing that the reversed inequality $m(\mathrm{truthSet}(s)) \le 1 - t$ excludes
sequents of positive truth-set measure at $t = 1$. -/
theorem filtrationIILiteralSet_unitOne_ne_univ :
    filtrationIILiteralSet exampleMeasure exampleDataMap unitOne ≠ Set.univ := by
  intro hEq
  let s : Sequent (Fin 2) (Fin 2) := ⟨∅, {0, 1}⟩
  have hs : s ∈ filtrationIILiteralSet exampleMeasure exampleDataMap unitOne :=
    hEq.symm ▸ Set.mem_univ s
  rw [filtrationIILiteralSet, Set.mem_ofPred_eq, coe_unitOne, sub_self,
    example_truthSet_measure] at hs
  have hcard : (exampleTruthFinset s).card = 5 := by decide
  rw [hcard] at hs
  norm_num at hs

/-- For `exampleMeasure` and `exampleDataMap`, `filtrationIILiteralSet` is not monotone in $t$,
showing that the reversed inequality $m(\mathrm{truthSet}(s)) \le 1 - t$ decreases rather than
increases with $t$. -/
theorem not_monotone_filtrationIILiteralSet :
    ¬ Monotone (filtrationIILiteralSet exampleMeasure exampleDataMap) := by
  intro hmono
  let s : Sequent (Fin 2) (Fin 2) := ⟨∅, {0, 1}⟩
  have hcard : (exampleTruthFinset s).card = 5 := by decide
  have hs0 : s ∈ filtrationIILiteralSet exampleMeasure exampleDataMap unitZero := by
    rw [filtrationIILiteralSet, Set.mem_ofPred_eq, coe_unitZero, sub_zero,
      example_truthSet_measure, hcard]
    norm_num
  have hs1 : s ∈ filtrationIILiteralSet exampleMeasure exampleDataMap unitOne :=
    hmono (unitZero_le unitOne) hs0
  rw [filtrationIILiteralSet, Set.mem_ofPred_eq, coe_unitOne, sub_self,
    example_truthSet_measure, hcard] at hs1
  norm_num at hs1

private lemma example_persistenceInterval_eq_Ico_of_nums (s : Sequent (Fin 2) (Fin 2))
    (j k : ℕ) (hbirth : exampleBirthNum s = j)
    (hkiller : ∃ q : Sequent (Fin 2) (Fin 2), q < s ∧ exampleBirthNum q = k)
    (hmin : ∀ q : Sequent (Fin 2) (Fin 2), q < s → k ≤ exampleBirthNum q) :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) s =
      Set.Ico ((j : ℝ) / 5) ((k : ℝ) / 5) := by
  rcases hkiller with ⟨q₀, hq₀lt, hq₀k⟩
  have hk5 : k ≤ 5 := hq₀k ▸ exampleBirthNum_le_five q₀
  ext t
  constructor
  · rintro ⟨ht, hst⟩
    rw [mem_minElements_iff_eq] at hst
    have hjt : (j : ℝ) / 5 ≤ t := by
      have h1 := (mem_filtrationII_sets_iff_entryTime exampleMeasure exampleDataMap
        ⟨t, ht⟩ s).mp hst.1
      rwa [example_entryTime_eq, hbirth] at h1
    have htk : t < (k : ℝ) / 5 := by
      by_contra hnotlt
      have hq₀t : q₀ ∈ (filtrationII exampleMeasure exampleDataMap).sets ⟨t, ht⟩ := by
        rw [mem_filtrationII_sets_iff_entryTime, example_entryTime_eq, hq₀k]
        exact le_of_not_gt hnotlt
      exact hq₀lt.ne (hst.2 q₀ hq₀t hq₀lt.le)
    exact ⟨hjt, htk⟩
  · rintro ⟨hjt, htk⟩
    have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg j) (by norm_num)).trans hjt
    have ht1 : t ≤ 1 := htk.le.trans ((div_le_one (by norm_num)).mpr (by exact_mod_cast hk5))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    refine ⟨ht, ?_⟩
    rw [mem_minElements_iff_eq]
    refine ⟨?_, fun q hqt hqs ↦ ?_⟩
    · rw [mem_filtrationII_sets_iff_entryTime, example_entryTime_eq, hbirth]
      exact hjt
    · by_contra hne
      have hqlt : q < s := lt_of_le_of_ne hqs hne
      have hqt' : (exampleBirthNum q : ℝ) / 5 ≤ t := by
        have h1 := (mem_filtrationII_sets_iff_entryTime exampleMeasure exampleDataMap
          ⟨t, ht⟩ q).mp hqt
        rwa [example_entryTime_eq] at h1
      have hkq : (k : ℝ) / 5 ≤ (exampleBirthNum q : ℝ) / 5 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin q hqlt) (by norm_num)
      exact not_lt_of_ge (hkq.trans hqt') htk

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \{x, y\}$ has truth-set measure
$1$. -/
theorem example_measure_truthSet_empty_xy :
    exampleMeasure.real (exampleDataMap.truthSet ⟨∅, {0, 1}⟩) = 1 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨∅, {0, 1}⟩).card = 5 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a\} \vdash \{x\}$ has truth-set measure
$4 / 5$. -/
theorem example_measure_truthSet_a_x :
    exampleMeasure.real (exampleDataMap.truthSet ⟨{0}, {0}⟩) = 4 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨{0}, {0}⟩).card = 4 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\{b\} \vdash \{y\}$ has truth-set measure
$4 / 5$. -/
theorem example_measure_truthSet_b_y :
    exampleMeasure.real (exampleDataMap.truthSet ⟨{1}, {1}⟩) = 4 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨{1}, {1}⟩).card = 4 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \{x\}$ has truth-set measure
$3 / 5$. -/
theorem example_measure_truthSet_empty_x :
    exampleMeasure.real (exampleDataMap.truthSet ⟨∅, {0}⟩) = 3 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨∅, {0}⟩).card = 3 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \{y\}$ has truth-set measure
$3 / 5$. -/
theorem example_measure_truthSet_empty_y :
    exampleMeasure.real (exampleDataMap.truthSet ⟨∅, {1}⟩) = 3 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨∅, {1}⟩).card = 3 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a, b\} \vdash \emptyset$ has truth-set measure
$2 / 5$. -/
theorem example_measure_truthSet_ab_empty :
    exampleMeasure.real (exampleDataMap.truthSet ⟨{0, 1}, ∅⟩) = 2 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨{0, 1}, ∅⟩).card = 2 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a\} \vdash \emptyset$ has truth-set measure
$1 / 5$. -/
theorem example_measure_truthSet_a_empty :
    exampleMeasure.real (exampleDataMap.truthSet ⟨{0}, ∅⟩) = 1 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨{0}, ∅⟩).card = 1 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\{b\} \vdash \emptyset$ has truth-set measure
$1 / 5$. -/
theorem example_measure_truthSet_b_empty :
    exampleMeasure.real (exampleDataMap.truthSet ⟨{1}, ∅⟩) = 1 / 5 := by
  rw [example_truthSet_measure]
  have h : (exampleTruthFinset ⟨{1}, ∅⟩).card = 1 := by decide
  rw [h]; norm_num

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \emptyset$ has Filtration II
persistence interval $[1, 1]$. -/
theorem example_persistenceInterval_bot :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap)
      (⊥ : Sequent (Fin 2) (Fin 2)) = Set.Icc 1 1 :=
  persistenceInterval_filtrationII_bot exampleMeasure exampleDataMap

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \{x, y\}$ is born at $t = 0$
and dies at $t = 2 / 5$ when $\emptyset \vdash \{x\}$ and $\emptyset \vdash \{y\}$ enter, yielding
Filtration II persistence interval $[0, 2 / 5)$. -/
theorem example_persistenceInterval_empty_xy :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨∅, {0, 1}⟩ =
      Set.Ico 0 (2 / 5) := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨∅, {0, 1}⟩ 0 2
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a\} \vdash \{x\}$ has Filtration II persistence
interval $[1 / 5, 2 / 5)$. -/
theorem example_persistenceInterval_a_x :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨{0}, {0}⟩ =
      Set.Ico (1 / 5) (2 / 5) := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨{0}, {0}⟩ 1 2
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\{b\} \vdash \{y\}$ has Filtration II persistence
interval $[1 / 5, 2 / 5)$. -/
theorem example_persistenceInterval_b_y :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨{1}, {1}⟩ =
      Set.Ico (1 / 5) (2 / 5) := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨{1}, {1}⟩ 1 2
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \{x\}$ has Filtration II
persistence interval $[2 / 5, 1)$. -/
theorem example_persistenceInterval_empty_x :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨∅, {0}⟩ =
      Set.Ico (2 / 5) 1 := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨∅, {0}⟩ 2 5
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\emptyset \vdash \{y\}$ has Filtration II
persistence interval $[2 / 5, 1)$. -/
theorem example_persistenceInterval_empty_y :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨∅, {1}⟩ =
      Set.Ico (2 / 5) 1 := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨∅, {1}⟩ 2 5
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a, b\} \vdash \emptyset$ has Filtration II
persistence interval $[3 / 5, 4 / 5)$. -/
theorem example_persistenceInterval_ab_empty :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨{0, 1}, ∅⟩ =
      Set.Ico (3 / 5) (4 / 5) := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨{0, 1}, ∅⟩ 3 4
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a\} \vdash \emptyset$ has Filtration II
persistence interval $[4 / 5, 1)$. -/
theorem example_persistenceInterval_a_empty :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨{0}, ∅⟩ =
      Set.Ico (4 / 5) 1 := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨{0}, ∅⟩ 4 5
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\{b\} \vdash \emptyset$ has Filtration II
persistence interval $[4 / 5, 1)$. -/
theorem example_persistenceInterval_b_empty :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap) ⟨{1}, ∅⟩ =
      Set.Ico (4 / 5) 1 := by
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨{1}, ∅⟩ 4 5
    (by decide) (by decide) (by decide)

/-- Under `exampleMeasure` and `exampleDataMap`, $\{a, b\} \vdash \{x, y\}$ is never minimal
because $\emptyset \vdash \{x, y\}$ is already present at $t = 0$, so its persistence interval is
empty. -/
theorem example_persistenceInterval_top_eq_empty :
    persistenceInterval (filtrationII exampleMeasure exampleDataMap)
      (⊤ : Sequent (Fin 2) (Fin 2)) = ∅ := by
  have h : (⊤ : Sequent (Fin 2) (Fin 2)) = ⟨{0, 1}, {0, 1}⟩ := by decide
  rw [h]
  simpa using example_persistenceInterval_eq_Ico_of_nums ⟨{0, 1}, {0, 1}⟩ 0 0
    (by decide) (by decide) (by decide)

end Papers.arxiv_2208_01450
