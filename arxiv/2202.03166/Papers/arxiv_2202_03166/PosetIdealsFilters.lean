module

/-
Source paper attribution (adapted work):
- Title: Filters and ideals in pseudocomplemented posets
- Authors: Ivan Chajda and Helmut Länger
- Source: arXiv:2202.03166 (v1), https://arxiv.org/abs/2202.03166
- Copyright: Copyright © 2022 Ivan Chajda and Helmut Länger (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint.
- Non-endorsement: Nothing in this adaptation implies endorsement by the original authors or
  licensors.
-/

public import PaperLib.Order.Lattice.FilterIdeal

import Mathlib.Data.Fintype.Order

/-!
# Ideals, Filters, Cones, Prime Separation, and Chain Conditions in Posets

This module formalizes the general order-theoretic foundations of `arXiv:2202.03166v1` (lines
79–273) under standard Lean axioms, building directly on Mathlib's `Order.Ideal` and
`Order.PFilter` APIs together with `PaperLib.Order.Lattice.FilterIdeal`:

1. **Lower and upper cones**: `lowerCone a b` ($L(a, b) = \{x \in P \mid x \le a, b\}$) and
   `upperCone a b` ($U(a, b) = \{x \in P \mid a, b \le x\}$), their principal-ray intersection
   identities `(a] = Set.Iic a` and `[a) = Set.Ici a`, symmetry, diagonal collapse, extremal
   membership, and `OrderDual` preimage bridges.
2. **Cone characterizations and ultrafilters**: equivalence of Mathlib's `Order.IsIdeal` and
   `Order.IsPFilter` with the cone definitions on preorders, order-convexity (`Set.OrdConnected`)
   of ideals and filters, explicit cone-primality predicates (`Ideal.IsConePrime`,
   `PFilter.IsConePrime`), and poset ultrafilters (`PFilter.IsMaximal`).
3. **Set-complementation duality for cones and closures**: equivalence of downward closure of `I`
   with upward closure of `Iᶜ`, contrapositive cone-complement equivalences for `upperCone` and
   `lowerCone`, and concrete counterexamples documenting statement discrepancies in the literal
   wording of downward directedness and prime filter membership.
4. **Prime ideal and prime filter characterizations and separation**: three-way `List.TFAE`
   characterizations of cone-prime ideals and cone-prime filters via set complementation, bridge
   equivalences `IsConePrime ↔ IsPrime`, the prime-complement bijection
   `Ideal.conePrimeComplEquiv`, and the Separation Theorem for posets.
5. **Principal ideals, principal filters, chain conditions, and ultrafilter existence**: the
   three-way `List.TFAE` characterization `a ≤ b ↔ Iic a ⊆ Iic b ↔ Ici b ⊆ Ici a`, order
   isomorphisms `Order.Ideal P ≃o P` and `Order.PFilter P ≃o Pᵒᵈ` when all ideals or filters are
   principal, equivalence of principality of all ideals (resp. filters) with the ascending chain
   condition `WellFoundedGT P` (resp. descending chain condition `WellFoundedLT P`), principality
   on finite posets, and Zorn's-lemma existence of poset ultrafilters on nontrivial posets with
   bottom.

## Main declarations

- `Papers.arxiv_2202_03166.lowerCone`, `Papers.arxiv_2202_03166.upperCone`: lower cone
  $L(a, b)$ and upper cone $U(a, b)$ of two elements in an ordered type.
- `Papers.arxiv_2202_03166.isIdeal_iff_upperCone_and_Iic`,
  `Papers.arxiv_2202_03166.isPFilter_iff_lowerCone_and_Ici`,
  `Papers.arxiv_2202_03166.Ideal.ordConnected`,
  `Papers.arxiv_2202_03166.PFilter.ordConnected`: cone characterizations and order convexity of
  ideals and filters.
- `Papers.arxiv_2202_03166.Ideal.IsConePrime`, `Papers.arxiv_2202_03166.PFilter.IsConePrime`,
  `Papers.arxiv_2202_03166.PFilter.IsMaximal`: cone-prime ideals, cone-prime filters, and poset
  ultrafilters (maximal proper filters).
- `Papers.arxiv_2202_03166.isLowerSet_iff_isUpperSet_compl`,
  `Papers.arxiv_2202_03166.forall_Iic_subset_iff_forall_Ici_subset_compl`,
  `Papers.arxiv_2202_03166.forall_upperCone_inter_nonempty_iff`,
  `Papers.arxiv_2202_03166.forall_lowerCone_subset_imp_or_iff`: set-complementation duality for
  closures and cones.
- `Papers.arxiv_2202_03166.Ideal.isConePrime_tfae`,
  `Papers.arxiv_2202_03166.Ideal.isConePrime_iff_isPrime`,
  `Papers.arxiv_2202_03166.PFilter.isConePrime_tfae`,
  `Papers.arxiv_2202_03166.PFilter.isConePrime_iff_isPrime`,
  `Papers.arxiv_2202_03166.Ideal.conePrimeComplEquiv`: equivalences of cone-primality with
  complement filters/ideals and Mathlib's `IsPrime`, plus the prime complement bijection.
- `Papers.arxiv_2202_03166.Ideal.exists_isPrime_le_disjoint`,
  `Papers.arxiv_2202_03166.Ideal.exists_isConePrime_le_disjoint`: Separation Theorem for posets.
- `Papers.arxiv_2202_03166.le_tfae_Iic_Ici`,
  `Papers.arxiv_2202_03166.Ideal.orderIsoOfForallIsPrincipal`,
  `Papers.arxiv_2202_03166.PFilter.orderIsoDualOfForallIsPrincipal`: principal-ray order
  characterizations and order isomorphisms when every ideal or filter is principal.
- `Papers.arxiv_2202_03166.Ideal.forall_isPrincipal_iff_wellFoundedGT`,
  `Papers.arxiv_2202_03166.PFilter.forall_isPrincipal_iff_wellFoundedLT`,
  `Papers.arxiv_2202_03166.Ideal.isPrincipal_of_finite`,
  `Papers.arxiv_2202_03166.PFilter.isPrincipal_of_finite`: chain-condition characterizations of
  principality and finite-poset corollaries.
- `Papers.arxiv_2202_03166.PFilter.IsProper.exists_le_isMaximal`,
  `Papers.arxiv_2202_03166.PFilter.exists_isMaximal`: ultrafilter extension and existence on
  posets with a bottom element.

## Source correspondence

From `arXiv:2202.03166v1` (`main.tex`, lines 79–273):

- Lines 79–85 ($L(a, b)$, $U(a, b)$, $(a]$, $[a)$): `Set.Iic`, `Set.Ici`, `lowerCone`,
  `lowerCone_def`, `mem_lowerCone`, `lowerCone_eq_Iic_inter_Iic`, `lowerCone_comm`,
  `lowerCone_self`, `bot_mem_lowerCone`, `upperCone`, `upperCone_def`, `mem_upperCone`,
  `upperCone_eq_Ici_inter_Ici`, `upperCone_comm`, `upperCone_self`, `top_mem_upperCone`,
  `preimage_ofDual_lowerCone`, `preimage_ofDual_upperCone`.
- Lines 89–101 (ideals, filters, convexity, proper/principal/prime ideals and filters,
  ultrafilters): `isIdeal_iff_upperCone_and_Iic`, `isPFilter_iff_lowerCone_and_Ici`,
  `Ideal.ordConnected`, `PFilter.ordConnected`, `Order.Ideal.IsProper`, `Order.PFilter.IsProper`,
  `Order.Ideal.IsPrincipal`, `Order.PFilter.IsPrincipal`, `Ideal.IsConePrime`,
  `Ideal.isConePrime_iff`, `PFilter.IsConePrime`, `PFilter.isConePrime_iff`, `PFilter.IsMaximal`,
  `PFilter.isMaximal_iff`, `PFilter.isMaximal_dual_iff`, `PFilter.isMaximal_iff_maximal_proper`.
- Lemma 1 (`\label{lem5}`, lines 105–139): `isLowerSet_iff_isUpperSet_compl`,
  `forall_Iic_subset_iff_forall_Ici_subset_compl`,
  `exists_poset_subset_directedOn_ge_not_directedOn_le_compl`,
  `exists_poset_ideal_not_directedOn_ge`, `forall_upperCone_inter_nonempty_iff`,
  `forall_lowerCone_subset_imp_or_iff`.
- Corollary 2 (`\label{cor2}`, lines 143–160): `Ideal.isConePrime_tfae`,
  `Ideal.isConePrime_iff_isPrime`, `Ideal.isPrime_iff_lowerCone_subset`.
- Corollary 3 (`\label{cor1}`, lines 164–174) and line 173 bijection: `PFilter.isConePrime_tfae`,
  `PFilter.isConePrime_iff_isPrime`, `PFilter.isPrime_iff_upperCone_subset`,
  `Ideal.conePrimeComplEquiv`, `Ideal.coe_conePrimeComplEquiv_apply`,
  `Ideal.coe_conePrimeComplEquiv_symm_apply`,
  `exists_poset_pfilter_proper_forall_mem_upperCone_not_isPrime`.
- Corollary 4 (`\label{cor3}`, lines 177–183, Separation Theorem for posets):
  `Ideal.exists_isPrime_le_disjoint`, `Ideal.exists_isConePrime_le_disjoint`.
- Remark 6 (lines 232–238): `le_tfae_Iic_Ici`, `Ideal.orderIsoOfForallIsPrincipal`,
  `Ideal.orderIsoOfForallIsPrincipal_symm_apply`,
  `Ideal.principal_orderIsoOfForallIsPrincipal_apply`,
  `Ideal.orderIsoOfForallIsPrincipal_principal`, `PFilter.orderIsoDualOfForallIsPrincipal`,
  `PFilter.orderIsoDualOfForallIsPrincipal_symm_apply`,
  `PFilter.principal_ofDual_orderIsoDualOfForallIsPrincipal_apply`,
  `PFilter.orderIsoDualOfForallIsPrincipal_principal`.
- Lemma 7 (`\label{lem1}`, lines 242–256): `Ideal.forall_isPrincipal_iff_wellFoundedGT`.
- Lemma 8 (lines 260–266): `PFilter.forall_isPrincipal_iff_wellFoundedLT`.
- Corollary 9 (lines 268–270): `Ideal.isPrincipal_of_finite`, `PFilter.isPrincipal_of_finite`.
- Line 272 (proper filters in posets with `0` and Zorn's-lemma ultrafilter existence):
  `Order.PFilter.isProper_iff_bot_notMem` (imported from `PaperLib.Order.Lattice.FilterIdeal`),
  `PFilter.IsProper.exists_le_isMaximal`, `PFilter.exists_isMaximal`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03166

/-! ### Lower and Upper Cones -/

section ConesLE

variable {P : Type*} [LE P]

/-- The lower cone $L(a, b) = \{x \in P \mid x \le a \text{ and } x \le b\}$ of two elements in a
type with `≤`. -/
def lowerCone (a b : P) : Set P := {x : P | x ≤ a ∧ x ≤ b}

/-- Definitional unfolding of `lowerCone`. -/
lemma lowerCone_def (a b : P) : lowerCone a b = {x : P | x ≤ a ∧ x ≤ b} := rfl

/-- Membership in `lowerCone a b` holds if and only if an element is below both `a` and `b`. -/
@[simp, grind =]
lemma mem_lowerCone {a b x : P} : x ∈ lowerCone a b ↔ x ≤ a ∧ x ≤ b := Iff.rfl

/-- Symmetry of the lower cone in its two arguments. -/
lemma lowerCone_comm (a b : P) : lowerCone a b = lowerCone b a := by
  ext x
  simp [and_comm]

/-- The upper cone $U(a, b) = \{x \in P \mid a \le x \text{ and } b \le x\}$ of two elements in a
type with `≤`. -/
def upperCone (a b : P) : Set P := {x : P | a ≤ x ∧ b ≤ x}

/-- Definitional unfolding of `upperCone`. -/
lemma upperCone_def (a b : P) : upperCone a b = {x : P | a ≤ x ∧ b ≤ x} := rfl

/-- Membership in `upperCone a b` holds if and only if an element lies above both `a` and `b`. -/
@[simp, grind =]
lemma mem_upperCone {a b x : P} : x ∈ upperCone a b ↔ a ≤ x ∧ b ≤ x := Iff.rfl

/-- Symmetry of the upper cone in its two arguments. -/
lemma upperCone_comm (a b : P) : upperCone a b = upperCone b a := by
  ext x
  simp [and_comm]

/-- Pulling back `lowerCone a b` along `OrderDual.ofDual` yields the upper cone of
`OrderDual.toDual a` and `OrderDual.toDual b` in `Pᵒᵈ`. -/
@[simp, grind =]
lemma preimage_ofDual_lowerCone (a b : P) :
    OrderDual.ofDual ⁻¹' lowerCone a b = upperCone (OrderDual.toDual a) (OrderDual.toDual b) :=
  rfl

/-- Pulling back `upperCone a b` along `OrderDual.ofDual` yields the lower cone of
`OrderDual.toDual a` and `OrderDual.toDual b` in `Pᵒᵈ`. -/
@[simp, grind =]
lemma preimage_ofDual_upperCone (a b : P) :
    OrderDual.ofDual ⁻¹' upperCone a b = lowerCone (OrderDual.toDual a) (OrderDual.toDual b) :=
  rfl

end ConesLE

section ConesPreorder

variable {P : Type*} [Preorder P]

/-- The lower cone `lowerCone a b` is the intersection of the principal lower rays `Set.Iic a` and
`Set.Iic b`. -/
lemma lowerCone_eq_Iic_inter_Iic (a b : P) : lowerCone a b = Set.Iic a ∩ Set.Iic b := rfl

/-- The lower cone of an element with itself is its principal lower ray `Set.Iic a`. -/
@[simp]
lemma lowerCone_self (a : P) : lowerCone a a = Set.Iic a := by
  ext x
  simp

/-- In a preorder with a bottom element, `⊥` belongs to every lower cone `lowerCone a b`. -/
lemma bot_mem_lowerCone [OrderBot P] (a b : P) : (⊥ : P) ∈ lowerCone a b :=
  ⟨bot_le, bot_le⟩

/-- The upper cone `upperCone a b` is the intersection of the principal upper rays `Set.Ici a` and
`Set.Ici b`. -/
lemma upperCone_eq_Ici_inter_Ici (a b : P) : upperCone a b = Set.Ici a ∩ Set.Ici b := rfl

/-- The upper cone of an element with itself is its principal upper ray `Set.Ici a`. -/
@[simp]
lemma upperCone_self (a : P) : upperCone a a = Set.Ici a := by
  ext x
  simp

/-- In a preorder with a top element, `⊤` belongs to every upper cone `upperCone a b`. -/
lemma top_mem_upperCone [OrderTop P] (a b : P) : (⊤ : P) ∈ upperCone a b :=
  ⟨le_top, le_top⟩

end ConesPreorder

/-! ### Cone Characterizations of Ideals, Filters, Prime Ideals/Filters, and Ultrafilters -/

section ConeCharacterizations

variable {P : Type*} [Preorder P]

/-- A subset `I` of a preorder `P` is an order ideal (`Order.IsIdeal I`) if and only if it is
nonempty, meets `upperCone x y` for every `x, y ∈ I`, and contains `Set.Iic x` for every `x ∈ I`. -/
theorem isIdeal_iff_upperCone_and_Iic {I : Set P} :
    Order.IsIdeal I ↔
      I.Nonempty ∧
        (∀ x ∈ I, ∀ y ∈ I, (upperCone x y ∩ I).Nonempty) ∧
        (∀ x ∈ I, Set.Iic x ⊆ I) := by
  rw [Order.isIdeal_iff]
  refine ⟨fun ⟨hlow, hne, hdir⟩ ↦ ⟨hne, ?_, ?_⟩, fun ⟨hne, hcone, hlow⟩ ↦ ⟨?_, hne, ?_⟩⟩
  · intro x hx y hy
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨z, ⟨hxz, hyz⟩, hz⟩
  · intro x hx y hy
    exact hlow hy hx
  · intro x y hyx hx
    exact hlow x hx hyx
  · intro x hx y hy
    obtain ⟨z, ⟨hxz, hyz⟩, hz⟩ := hcone x hx y hy
    exact ⟨z, hz, hxz, hyz⟩

/-- A subset `F` of a preorder `P` is an order filter (`Order.IsPFilter F`) if and only if it is
nonempty, meets `lowerCone x y` for every `x, y ∈ F`, and contains `Set.Ici x` for every `x ∈ F`. -/
theorem isPFilter_iff_lowerCone_and_Ici {F : Set P} :
    Order.IsPFilter F ↔
      F.Nonempty ∧
        (∀ x ∈ F, ∀ y ∈ F, (lowerCone x y ∩ F).Nonempty) ∧
        (∀ x ∈ F, Set.Ici x ⊆ F) := by
  change Order.IsIdeal (OrderDual.ofDual ⁻¹' F) ↔ _
  rw [isIdeal_iff_upperCone_and_Iic]
  refine ⟨fun ⟨hne, hcone, hlow⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hne, hcone, hup⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨OrderDual.ofDual x, hx⟩
  · intro x hx y hy
    obtain ⟨z, hzcone, hzF⟩ := hcone (OrderDual.toDual x) hx (OrderDual.toDual y) hy
    exact ⟨OrderDual.ofDual z, hzcone, hzF⟩
  · intro x hx y hy
    exact hlow (OrderDual.toDual x) hx hy
  · obtain ⟨x, hx⟩ := hne
    exact ⟨OrderDual.toDual x, hx⟩
  · intro x hx y hy
    obtain ⟨z, hzcone, hzF⟩ := hcone (OrderDual.ofDual x) hx (OrderDual.ofDual y) hy
    exact ⟨OrderDual.toDual z, hzcone, hzF⟩
  · intro x hx y hy
    exact hup (OrderDual.ofDual x) hx hy

/-- Every bundled order ideal `I : Order.Ideal P` on a preorder is order-convex
(`Set.OrdConnected`). -/
theorem Ideal.ordConnected (I : Order.Ideal P) : Set.OrdConnected (I : Set P) :=
  ⟨fun _ _ _ hy _ ⟨_, hzy⟩ ↦ I.lower hzy hy⟩

/-- Every bundled order filter `F : Order.PFilter P` on a preorder is order-convex
(`Set.OrdConnected`). -/
theorem PFilter.ordConnected (F : Order.PFilter P) : Set.OrdConnected (F : Set P) :=
  ⟨fun _ hx _ _ _ ⟨hxz, _⟩ ↦ F.mem_of_le hxz hx⟩

end ConeCharacterizations

namespace Ideal

/-- An ideal `I : Order.Ideal P` is cone-prime if it is proper and for all `a, b : P`, inclusion of
the lower cone `lowerCone a b ⊆ I` implies `a ∈ I` or `b ∈ I`. -/
def IsConePrime {P : Type*} [LE P] (I : Order.Ideal P) : Prop :=
  I.IsProper ∧ ∀ a b : P, lowerCone a b ⊆ (I : Set P) → a ∈ I ∨ b ∈ I

/-- Definitional characterization of `Ideal.IsConePrime`. -/
@[grind =]
lemma isConePrime_iff {P : Type*} [LE P] {I : Order.Ideal P} :
    IsConePrime I ↔ I.IsProper ∧ ∀ a b : P, lowerCone a b ⊆ (I : Set P) → a ∈ I ∨ b ∈ I :=
  Iff.rfl

end Ideal

namespace PFilter

section Preorder

variable {P : Type*} [Preorder P]

/-- A filter `F : Order.PFilter P` is cone-prime if it is proper and for all `a, b : P`, inclusion
of the upper cone `upperCone a b ⊆ F` implies `a ∈ F` or `b ∈ F`. -/
def IsConePrime (F : Order.PFilter P) : Prop :=
  F.IsProper ∧ ∀ a b : P, upperCone a b ⊆ (F : Set P) → a ∈ F ∨ b ∈ F

/-- Definitional characterization of `PFilter.IsConePrime`. -/
@[grind =]
lemma isConePrime_iff {F : Order.PFilter P} :
    IsConePrime F ↔ F.IsProper ∧ ∀ a b : P, upperCone a b ⊆ (F : Set P) → a ∈ F ∨ b ∈ F :=
  Iff.rfl

/-- An ultrafilter on a preorder `P` is a maximal proper filter: a proper `Order.PFilter P` such
that any strictly larger filter has carrier `Set.univ`. -/
class IsMaximal (F : Order.PFilter P) : Prop where
  /-- A maximal filter is proper (`(F : Set P) ≠ Set.univ`). -/
  isProper : F.IsProper
  /-- Every filter strictly containing `F` has carrier `Set.univ`. -/
  maximal_proper : ∀ ⦃G : Order.PFilter P⦄, F < G → (G : Set P) = Set.univ

/-- Definitional characterization of `PFilter.IsMaximal`. -/
@[grind =]
lemma isMaximal_iff {F : Order.PFilter P} :
    IsMaximal F ↔ F.IsProper ∧ ∀ ⦃G : Order.PFilter P⦄, F < G → (G : Set P) = Set.univ :=
  ⟨fun h ↦ ⟨h.isProper, h.maximal_proper⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A filter `F : Order.PFilter P` is an ultrafilter if and only if its dual ideal `F.dual` is a
maximal ideal of `Pᵒᵈ`. -/
@[simp, grind =]
lemma isMaximal_dual_iff {F : Order.PFilter P} : F.dual.IsMaximal ↔ IsMaximal F := by
  rw [Order.Ideal.isMaximal_iff, isMaximal_iff, Order.PFilter.isProper_dual_iff]
  refine and_congr_right fun _ ↦ ⟨fun h G hFG ↦ ?_, fun h J hFJ ↦ ?_⟩
  · have hlt : F.dual < G.dual := hFG
    have huniv : (G.dual : Set Pᵒᵈ) = Set.univ := h hlt
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : OrderDual.toDual x ∈ (G.dual : Set Pᵒᵈ) := by
      rw [huniv]
      trivial
    exact hx
  · have hlt : F < (⟨J⟩ : Order.PFilter P) := hFJ
    have huniv : ((⟨J⟩ : Order.PFilter P) : Set P) = Set.univ := h hlt
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : OrderDual.ofDual x ∈ ((⟨J⟩ : Order.PFilter P) : Set P) := by
      rw [huniv]
      trivial
    exact hx

/-- A filter `F : Order.PFilter P` is maximal if and only if it is proper and no proper filter
strictly extends it. -/
theorem isMaximal_iff_maximal_proper {F : Order.PFilter P} :
    IsMaximal F ↔ F.IsProper ∧ ∀ G : Order.PFilter P, G.IsProper → F ≤ G → F = G := by
  rw [isMaximal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax G hG hle ↦ ?_, fun hmax G hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (Order.PFilter.isProper_iff.mp hG (hmax hlt)).elim
  · by_contra hne
    exact hlt.ne (hmax G (Order.PFilter.isProper_iff.mpr hne) hlt.le)

end Preorder

/-- On a Boolean algebra, every prime filter is an ultrafilter. -/
instance IsPrime.instIsMaximal {B : Type*} [BooleanAlgebra B] (F : Order.PFilter B)
    [hF : F.IsPrime] : IsMaximal F := by
  rw [← isMaximal_dual_iff]
  have hPrimeDual : F.dual.IsPrime := by
    rw [Order.Ideal.isPrime_iff, Order.PFilter.isProper_dual_iff]
    exact ⟨hF.isProper, hF.compl_ideal⟩
  exact Order.Ideal.IsPrime.isMaximal

/-- Concrete ultrafilter witness on the four-element non-chain poset `Bool × Bool`: the principal
filter generated by the atom `(true, false)` is maximal. -/
instance instIsMaximalPrincipalTrueFalse :
    IsMaximal (Order.PFilter.principal (true, false)) := by
  rw [isMaximal_iff]
  refine ⟨Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp), fun G hFG ↦ ?_⟩
  obtain ⟨y, hyG, hyF⟩ := Set.exists_of_ssubset hFG
  have htf : (true, false) ∈ G := hFG.le (Order.PFilter.mem_principal.mpr le_rfl)
  have hbot : (false, false) ∈ G := by
    have hinf : (true, false) ⊓ y ∈ G := G.inf_mem htf hyG
    rcases y with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂
    · exact hyG
    · exact hinf
    · exact (hyF (Order.PFilter.mem_principal.mpr le_rfl)).elim
    · exact (hyF (Order.PFilter.mem_principal.mpr (by decide))).elim
  exact Set.eq_univ_of_forall fun z ↦ G.mem_of_le bot_le hbot

end PFilter

/-! ### Closure Duality, Cone-Complement Equivalences, and Statement Discrepancy Witnesses -/

/-- A subset `I` of a type with `≤` is downward closed (`IsLowerSet I`) if and only if its
complement `Iᶜ` is upward closed (`IsUpperSet Iᶜ`). -/
theorem isLowerSet_iff_isUpperSet_compl {P : Type*} [LE P] {I : Set P} :
    IsLowerSet I ↔ IsUpperSet Iᶜ :=
  isUpperSet_compl.symm

/-- On a preorder `P`, `I` contains the principal lower ray `Set.Iic x` of each of its elements if
and only if `Iᶜ` contains the principal upper ray `Set.Ici x` of each of its elements. -/
theorem forall_Iic_subset_iff_forall_Ici_subset_compl {P : Type*} [Preorder P] {I : Set P} :
    (∀ x ∈ I, Set.Iic x ⊆ I) ↔ (∀ x ∈ Iᶜ, Set.Ici x ⊆ Iᶜ) := by
  refine ⟨fun h x hx y hy hyI ↦ hx (h y hyI hy), fun h x hx y hy ↦ ?_⟩
  by_contra hyI
  exact h y hyI hy hx

/-- On `Bool × Bool`, the subset `{(false, false), (true, true)}` is downward directed (`DirectedOn
(· ≥ ·)`), whereas its complement `{(true, false), (false, true)}` is a two-element antichain and
is not upward directed (`¬ DirectedOn (· ≤ ·)`). -/
theorem exists_poset_subset_directedOn_ge_not_directedOn_le_compl :
    ∃ (I : Set (Bool × Bool)), DirectedOn (· ≥ ·) I ∧ ¬ DirectedOn (· ≤ ·) Iᶜ := by
  refine ⟨{(false, false), (true, true)}, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨(false, false), Or.inl rfl, ?_, ?_⟩
    · rcases hx with rfl | rfl <;> decide
    · rcases hy with rfl | rfl <;> decide
  · intro hdir
    have h₁ : (true, false) ∈ ({(false, false), (true, true)} : Set (Bool × Bool))ᶜ := by simp
    have h₂ : (false, true) ∈ ({(false, false), (true, true)} : Set (Bool × Bool))ᶜ := by simp
    obtain ⟨⟨z₁, z₂⟩, hz, hz₁, hz₂⟩ := hdir (true, false) h₁ (false, true) h₂
    cases z₁ <;> cases z₂
    · exact Bool.noConfusion (le_antisymm (by decide) hz₁.1)
    · exact Bool.noConfusion (le_antisymm (by decide) hz₁.1)
    · exact Bool.noConfusion (le_antisymm (by decide) hz₂.2)
    · exact hz (Or.inr rfl)

/-- There exists a finite poset `P` and an order ideal `I : Order.Ideal P` whose carrier is not
downward directed (`¬ DirectedOn (· ≥ ·) (I : Set P)`): specifically, the poset obtained by
removing `(false, false)` from `Bool × Bool`, with its principal ideal generated by `(true, true)`.
-/
theorem exists_poset_ideal_not_directedOn_ge :
    ∃ (P : Type) (_ : PartialOrder P) (I : Order.Ideal P), ¬ DirectedOn (· ≥ ·) (I : Set P) := by
  let Q := {x : Bool × Bool // x ≠ (false, false)}
  let topQ : Q := ⟨(true, true), by decide⟩
  let a : Q := ⟨(true, false), by decide⟩
  let b : Q := ⟨(false, true), by decide⟩
  refine ⟨Q, inferInstance, Order.Ideal.principal topQ, fun hdir ↦ ?_⟩
  have ha : a ∈ Order.Ideal.principal topQ := Order.Ideal.mem_principal.mpr (by decide)
  have hb : b ∈ Order.Ideal.principal topQ := Order.Ideal.mem_principal.mpr (by decide)
  obtain ⟨⟨⟨z₁, z₂⟩, hz_ne⟩, _, hza, hzb⟩ := hdir a ha b hb
  have hza₂ : z₂ ≤ false := hza.2
  have hzb₁ : z₁ ≤ false := hzb.1
  cases z₁ <;> cases z₂
  · exact hz_ne rfl
  · exact Bool.noConfusion (le_antisymm hza₂ (by decide))
  · exact Bool.noConfusion (le_antisymm hzb₁ (by decide))
  · exact Bool.noConfusion (le_antisymm hzb₁ (by decide))

/-- On `Bool × Bool`, the proper filter `Order.PFilter.principal (true, true)` trivially satisfies
the quantified implication `∀ a ∈ F, ∀ b ∈ F, upperCone a b ⊆ F → a ∈ F ∨ b ∈ F`, yet is not a
prime filter because its complement fails upward directedness on `(true, false)` and
`(false, true)`. -/
theorem exists_poset_pfilter_proper_forall_mem_upperCone_not_isPrime :
    ∃ (F : Order.PFilter (Bool × Bool)),
      F.IsProper ∧
      (∀ a ∈ F, ∀ b ∈ F, upperCone a b ⊆ (F : Set (Bool × Bool)) → a ∈ F ∨ b ∈ F) ∧
      ¬ F.IsPrime := by
  refine ⟨Order.PFilter.principal (true, true),
    Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp),
    fun a ha _ _ _ ↦ Or.inl ha, fun hPrime ↦ ?_⟩
  rw [Order.PFilter.isPrime_iff] at hPrime
  have h₁ : (true, false) ∈ ((Order.PFilter.principal (true, true) : Set (Bool × Bool))ᶜ) := by
    simp [Order.PFilter.mem_principal]
  have h₂ : (false, true) ∈ ((Order.PFilter.principal (true, true) : Set (Bool × Bool))ᶜ) := by
    simp [Order.PFilter.mem_principal]
  obtain ⟨⟨z₁, z₂⟩, hz, hz₁, hz₂⟩ := hPrime.Directed (true, false) h₁ (false, true) h₂
  cases z₁ <;> cases z₂
  · exact Bool.noConfusion (le_antisymm (by decide) hz₁.1)
  · exact Bool.noConfusion (le_antisymm (by decide) hz₁.1)
  · exact Bool.noConfusion (le_antisymm (by decide) hz₂.2)
  · exact hz (Order.PFilter.mem_principal.mpr le_rfl)

/-- For any subset `I` of a type with `≤`, every pair of elements in `I` has a common upper bound in
`I` if and only if for all `a, b : P`, `upperCone a b ⊆ Iᶜ` implies `a ∈ Iᶜ` or `b ∈ Iᶜ`. -/
theorem forall_upperCone_inter_nonempty_iff {P : Type*} [LE P] {I : Set P} :
    (∀ a ∈ I, ∀ b ∈ I, (upperCone a b ∩ I).Nonempty) ↔
      (∀ a b : P, upperCone a b ⊆ Iᶜ → a ∈ Iᶜ ∨ b ∈ Iᶜ) := by
  refine ⟨fun h a b hsub ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · by_contra! hab
    have ha : a ∈ I := Set.notMem_compl_iff.mp hab.1
    have hb : b ∈ I := Set.notMem_compl_iff.mp hab.2
    obtain ⟨z, hzcone, hzI⟩ := h a ha b hb
    exact hsub hzcone hzI
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : upperCone a b ⊆ Iᶜ := fun z hz hzI ↦
      Set.eq_empty_iff_forall_notMem.mp hne z ⟨hz, hzI⟩
    rcases h a b hsub with ha' | hb'
    · exact ha' ha
    · exact hb' hb

/-- For any subset `I` of a type with `≤`, `lowerCone a b ⊆ I → a ∈ I ∨ b ∈ I` holds for all
`a, b : P` if and only if every pair of elements in `Iᶜ` has a common lower bound in `Iᶜ`. -/
theorem forall_lowerCone_subset_imp_or_iff {P : Type*} [LE P] {I : Set P} :
    (∀ a b : P, lowerCone a b ⊆ I → a ∈ I ∨ b ∈ I) ↔
      (∀ a ∈ Iᶜ, ∀ b ∈ Iᶜ, (lowerCone a b ∩ Iᶜ).Nonempty) := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a b hsub ↦ ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : lowerCone a b ⊆ I := fun z hz ↦ by
      by_contra hzI
      exact Set.eq_empty_iff_forall_notMem.mp hne z ⟨hz, hzI⟩
    rcases h a b hsub with ha' | hb'
    · exact ha ha'
    · exact hb hb'
  · by_contra! hab
    obtain ⟨z, hzcone, hzI⟩ := h a hab.1 b hab.2
    exact hzI (hsub hzcone)

/-! ### Equivalences for Cone-Prime Ideals/Filters, Prime Bijection, and Poset Separation -/

namespace Ideal

section Preorder

variable {P : Type*} [Preorder P]

/-- For an ideal `I : Order.Ideal P` on a preorder, the following are equivalent:
1. `I` is cone-prime (`Ideal.IsConePrime I`);
2. `(I : Set P)ᶜ` is a cone-prime filter;
3. `(I : Set P)ᶜ` is a filter (`Order.IsPFilter (I : Set P)ᶜ`). -/
theorem isConePrime_tfae (I : Order.Ideal P) :
    List.TFAE
      [IsConePrime I,
       ∃ h : Order.IsPFilter (I : Set P)ᶜ, PFilter.IsConePrime h.toPFilter,
       Order.IsPFilter (I : Set P)ᶜ] := by
  tfae_have 1 → 2
  | ⟨hprop, hcone⟩ => by
    have hF : Order.IsPFilter (I : Set P)ᶜ := by
      rw [isPFilter_iff_lowerCone_and_Ici]
      exact ⟨Set.nonempty_compl.mpr hprop.ne_univ,
        forall_lowerCone_subset_imp_or_iff.mp hcone,
        forall_Iic_subset_iff_forall_Ici_subset_compl.mp
          (isIdeal_iff_upperCone_and_Iic.mp I.isIdeal).2.2⟩
    refine ⟨hF, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := I.nonempty
      exact Order.PFilter.isProper_of_notMem (x := x) fun hx' ↦ hx' hx
    · exact forall_upperCone_inter_nonempty_iff.mp
        (isIdeal_iff_upperCone_and_Iic.mp I.isIdeal).2.1
  tfae_have 2 → 3
  | ⟨hF, _⟩ => hF
  tfae_have 3 → 1
  | hF => by
    obtain ⟨hne, hcone, _⟩ := isPFilter_iff_lowerCone_and_Ici.mp hF
    obtain ⟨x, hx⟩ := hne
    exact ⟨Order.Ideal.isProper_of_notMem hx, forall_lowerCone_subset_imp_or_iff.mpr hcone⟩
  tfae_finish

/-- An ideal on a preorder is cone-prime if and only if it is prime (`Order.Ideal.IsPrime`). -/
@[simp, grind =]
theorem isConePrime_iff_isPrime {I : Order.Ideal P} : IsConePrime I ↔ I.IsPrime := by
  have h13 : IsConePrime I ↔ Order.IsPFilter (I : Set P)ᶜ := (isConePrime_tfae I).out 1 3
  rw [h13, Order.Ideal.isPrime_iff]
  refine ⟨fun hF ↦ ⟨?_, hF⟩, fun h ↦ h.2⟩
  obtain ⟨x, hx⟩ := (isPFilter_iff_lowerCone_and_Ici.mp hF).1
  exact Order.Ideal.isProper_of_notMem hx

/-- Characterization of `Order.Ideal.IsPrime` on a preorder in terms of properness and lower cones
`lowerCone a b`. -/
theorem isPrime_iff_lowerCone_subset {I : Order.Ideal P} :
    I.IsPrime ↔ I.IsProper ∧ ∀ a b : P, lowerCone a b ⊆ (I : Set P) → a ∈ I ∨ b ∈ I := by
  rw [← isConePrime_iff_isPrime, isConePrime_iff]

end Preorder

end Ideal

namespace PFilter

section Preorder

variable {P : Type*} [Preorder P]

/-- For a filter `F : Order.PFilter P` on a preorder, the following are equivalent:
1. `F` is cone-prime (`PFilter.IsConePrime F`);
2. `(F : Set P)ᶜ` is a cone-prime ideal;
3. `(F : Set P)ᶜ` is an ideal (`Order.IsIdeal (F : Set P)ᶜ`). -/
theorem isConePrime_tfae (F : Order.PFilter P) :
    List.TFAE
      [IsConePrime F,
       ∃ h : Order.IsIdeal (F : Set P)ᶜ, Ideal.IsConePrime h.toIdeal,
       Order.IsIdeal (F : Set P)ᶜ] := by
  tfae_have 1 → 2
  | ⟨hprop, hcone⟩ => by
    have hF_parts := isPFilter_iff_lowerCone_and_Ici.mp F.isPFilter
    have hI : Order.IsIdeal (F : Set P)ᶜ := by
      rw [isIdeal_iff_upperCone_and_Iic]
      refine ⟨Set.nonempty_compl.mpr (Order.PFilter.isProper_iff.mp hprop), ?_, ?_⟩
      · intro a ha b hb
        have hcone_coe :
            ∀ x y : P, upperCone x y ⊆ (F : Set P) → x ∈ (F : Set P) ∨ y ∈ (F : Set P) :=
          hcone
        exact (forall_upperCone_inter_nonempty_iff (I := (F : Set P)ᶜ)).mpr
          (by simpa only [compl_compl] using hcone_coe) a ha b hb
      · exact (forall_Iic_subset_iff_forall_Ici_subset_compl (I := (F : Set P)ᶜ)).mpr
          (by simpa only [compl_compl] using hF_parts.2.2)
    refine ⟨hI, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := F.nonempty
      exact Order.Ideal.isProper_of_notMem (p := x) fun hx' ↦ hx' hx
    · exact (forall_lowerCone_subset_imp_or_iff (I := (F : Set P)ᶜ)).mpr
        (by simpa only [compl_compl] using hF_parts.2.1)
  tfae_have 2 → 3
  | ⟨hI, _⟩ => hI
  tfae_have 3 → 1
  | hI => by
    obtain ⟨hne, hcone, _⟩ := isIdeal_iff_upperCone_and_Iic.mp hI
    obtain ⟨x, hx⟩ := hne
    refine ⟨Order.PFilter.isProper_of_notMem hx, ?_⟩
    have hcone' := (forall_upperCone_inter_nonempty_iff (I := (F : Set P)ᶜ)).mp hcone
    simpa only [compl_compl, SetLike.mem_coe] using hcone'
  tfae_finish

/-- A filter on a preorder is cone-prime if and only if it is prime (`Order.PFilter.IsPrime`). -/
@[simp, grind =]
theorem isConePrime_iff_isPrime {F : Order.PFilter P} : IsConePrime F ↔ F.IsPrime := by
  have h13 : IsConePrime F ↔ Order.IsIdeal (F : Set P)ᶜ := (isConePrime_tfae F).out 1 3
  rw [h13, Order.PFilter.isPrime_iff]

/-- Characterization of `Order.PFilter.IsPrime` on a preorder in terms of properness and upper cones
`upperCone a b`. -/
theorem isPrime_iff_upperCone_subset {F : Order.PFilter P} :
    F.IsPrime ↔ F.IsProper ∧ ∀ a b : P, upperCone a b ⊆ (F : Set P) → a ∈ F ∨ b ∈ F := by
  rw [← isConePrime_iff_isPrime, isConePrime_iff]

end Preorder

end PFilter

namespace Ideal

section SeparationAndBijection

variable {P : Type*} [Preorder P]

variable (P) in
/-- Set complementation `I ↦ P \ I` defines a bijection between the cone-prime ideals and the
cone-prime filters of a preorder `P`. -/
def conePrimeComplEquiv :
    {I : Order.Ideal P // IsConePrime I} ≃ {F : Order.PFilter P // PFilter.IsConePrime F} :=
  (Equiv.subtypeEquivRight fun _ ↦ isConePrime_iff_isPrime).trans <|
    (Order.Ideal.primeComplEquiv P).trans <|
      Equiv.subtypeEquivRight fun _ ↦ PFilter.isConePrime_iff_isPrime.symm

/-- Carrier set of `Ideal.conePrimeComplEquiv P I` as the complement of `I`. -/
@[simp, grind =]
lemma coe_conePrimeComplEquiv_apply (I : {I : Order.Ideal P // IsConePrime I}) :
    ((conePrimeComplEquiv P I).1 : Set P) = (I.1 : Set P)ᶜ :=
  Order.Ideal.coe_primeComplEquiv_apply ⟨I.1, isConePrime_iff_isPrime.mp I.2⟩

/-- Carrier set of `(Ideal.conePrimeComplEquiv P).symm F` as the complement of `F`. -/
@[simp, grind =]
lemma coe_conePrimeComplEquiv_symm_apply (F : {F : Order.PFilter P // PFilter.IsConePrime F}) :
    (((conePrimeComplEquiv P).symm F).1 : Set P) = (F.1 : Set P)ᶜ :=
  Order.Ideal.coe_primeComplEquiv_symm_apply ⟨F.1, PFilter.isConePrime_iff_isPrime.mp F.2⟩

/-- Separation theorem for posets (`Order.Ideal.IsPrime` form): if `I` is an ideal and `F` is a
prime filter of a preorder `P` disjoint from `I`, then there exists a prime ideal `J` of `P`
extending `I` and disjoint from `F`. -/
theorem exists_isPrime_le_disjoint {I : Order.Ideal P} {F : Order.PFilter P}
    (hF : F.IsPrime) (hIF : Disjoint (I : Set P) (F : Set P)) :
    ∃ J : Order.Ideal P, J.IsPrime ∧ I ≤ J ∧ Disjoint (J : Set P) (F : Set P) := by
  let J := (Order.Ideal.primeComplEquiv P).symm ⟨F, hF⟩
  refine ⟨J.1, J.2, ?_, ?_⟩
  · rw [← Order.Ideal.coe_subset_coe, Order.Ideal.coe_primeComplEquiv_symm_apply]
    exact hIF.subset_compl_right
  · rw [Order.Ideal.coe_primeComplEquiv_symm_apply]
    exact disjoint_compl_left

/-- Separation theorem for posets (`Ideal.IsConePrime` form): if `I` is an ideal and `F` is a
cone-prime filter of a preorder `P` disjoint from `I`, then there exists a cone-prime ideal `J` of
`P` extending `I` and disjoint from `F`. -/
theorem exists_isConePrime_le_disjoint {I : Order.Ideal P} {F : Order.PFilter P}
    (hF : PFilter.IsConePrime F) (hIF : Disjoint (I : Set P) (F : Set P)) :
    ∃ J : Order.Ideal P, IsConePrime J ∧ I ≤ J ∧ Disjoint (J : Set P) (F : Set P) := by
  obtain ⟨J, hJ, hIJ, hJF⟩ :=
    exists_isPrime_le_disjoint (PFilter.isConePrime_iff_isPrime.mp hF) hIF
  exact ⟨J, isConePrime_iff_isPrime.mpr hJ, hIJ, hJF⟩

end SeparationAndBijection

end Ideal

/-! ### Principal Ideals and Filters, Chain Conditions, and Ultrafilter Existence -/

/-- In any preorder `P`, `a ≤ b` is equivalent to `Set.Iic a ⊆ Set.Iic b` and to
`Set.Ici b ⊆ Set.Ici a`. -/
theorem le_tfae_Iic_Ici {P : Type*} [Preorder P] (a b : P) :
    List.TFAE [a ≤ b, Set.Iic a ⊆ Set.Iic b, Set.Ici b ⊆ Set.Ici a] := by
  tfae_have 1 → 2
  | hab => Set.Iic_subset_Iic.mpr hab
  tfae_have 2 → 3
  | h => fun _ hx ↦ le_trans (h (Set.mem_Iic.mpr le_rfl)) hx
  tfae_have 3 → 1
  | h => h (Set.mem_Ici.mpr le_rfl)
  tfae_finish

namespace Ideal

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- When every ideal of a poset `P` is principal, `(Order.Ideal P, ≤)` is order-isomorphic to `P`
via `Order.Ideal.principal` as inverse. -/
noncomputable def orderIsoOfForallIsPrincipal (h : ∀ I : Order.Ideal P, I.IsPrincipal) :
    Order.Ideal P ≃o P where
  toFun I := (Order.Ideal.principalEquiv P).symm ⟨I, h I⟩
  invFun a := Order.Ideal.principal a
  left_inv I := Order.Ideal.principal_principalEquiv_symm ⟨I, h I⟩
  right_inv a := Order.Ideal.principalEquiv_symm_principal a
  map_rel_iff' {I J} := by
    dsimp only [Equiv.coe_fn_mk]
    have hI : Order.Ideal.principal ((Order.Ideal.principalEquiv P).symm ⟨I, h I⟩) = I :=
      Order.Ideal.principal_principalEquiv_symm ⟨I, h I⟩
    have hJ : Order.Ideal.principal ((Order.Ideal.principalEquiv P).symm ⟨J, h J⟩) = J :=
      Order.Ideal.principal_principalEquiv_symm ⟨J, h J⟩
    conv_rhs => rw [← hI, ← hJ]
    rw [Order.Ideal.principal_le_iff, Order.Ideal.mem_principal]

/-- Inverse evaluation of `Ideal.orderIsoOfForallIsPrincipal`. -/
@[simp, grind =]
lemma orderIsoOfForallIsPrincipal_symm_apply (h : ∀ I : Order.Ideal P, I.IsPrincipal) (a : P) :
    (orderIsoOfForallIsPrincipal h).symm a = Order.Ideal.principal a :=
  rfl

/-- The principal ideal generated by `Ideal.orderIsoOfForallIsPrincipal h I` equals `I`. -/
@[simp, grind =]
lemma principal_orderIsoOfForallIsPrincipal_apply
    (h : ∀ I : Order.Ideal P, I.IsPrincipal) (I : Order.Ideal P) :
    Order.Ideal.principal (orderIsoOfForallIsPrincipal h I) = I :=
  (orderIsoOfForallIsPrincipal h).symm_apply_apply I

/-- Forward evaluation of `Ideal.orderIsoOfForallIsPrincipal` on a principal ideal. -/
@[simp, grind =]
lemma orderIsoOfForallIsPrincipal_principal (h : ∀ I : Order.Ideal P, I.IsPrincipal) (a : P) :
    orderIsoOfForallIsPrincipal h (Order.Ideal.principal a) = a :=
  (orderIsoOfForallIsPrincipal h).apply_symm_apply a

/-- Every ideal of a poset `P` is principal if and only if `P` satisfies the ascending chain
condition (`WellFoundedGT P`). -/
theorem forall_isPrincipal_iff_wellFoundedGT :
    (∀ I : Order.Ideal P, I.IsPrincipal) ↔ WellFoundedGT P := by
  refine ⟨fun h ↦ ?_, fun hwf I ↦ ?_⟩
  · by_contra hnot
    have hex : ∃ x₀ : P, ¬ Acc (fun a b : P ↦ b < a) x₀ := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hall⟩
    obtain ⟨x₀, hx₀⟩ := hex
    let Q := {x : P // ¬ Acc (fun a b : P ↦ b < a) x}
    have hstep : ∀ q : Q, ∃ q' : Q, q.1 < q'.1 := fun ⟨x, hx⟩ ↦ by
      by_contra hmax
      push Not at hmax
      exact hx (Acc.intro x fun y hyx ↦ by_contra fun hy ↦ hmax ⟨y, hy⟩ hyx)
    let seq : ℕ → Q := Nat.rec ⟨x₀, hx₀⟩ fun _ q ↦ Classical.choose (hstep q)
    have hlt : ∀ n : ℕ, (seq n).1 < (seq (n + 1)).1 := fun n ↦
      Classical.choose_spec (hstep (seq n))
    have hmono : StrictMono (fun n : ℕ ↦ (seq n).1) := strictMono_nat_of_lt_succ hlt
    let J : Order.Ideal P :=
      { carrier := {x : P | ∃ n : ℕ, x ≤ (seq n).1}
        lower' := fun _ _ hxy ⟨n, hn⟩ ↦ ⟨n, hxy.trans hn⟩
        nonempty' := ⟨(seq 0).1, 0, le_rfl⟩
        directed' := fun _ ⟨n, hn⟩ _ ⟨m, hm⟩ ↦
          ⟨(seq (max n m)).1, ⟨max n m, le_rfl⟩,
            hn.trans (hmono.monotone (le_max_left n m)),
            hm.trans (hmono.monotone (le_max_right n m))⟩ }
    obtain ⟨a, ha⟩ := Order.Ideal.isPrincipal_iff _ |>.mp (h J)
    have haJ : a ∈ J := ha.symm ▸ Order.Ideal.mem_principal_self
    obtain ⟨n, han⟩ := haJ
    have hsnJ : (seq (n + 1)).1 ∈ J := ⟨n + 1, le_rfl⟩
    rw [ha, Order.Ideal.mem_principal] at hsnJ
    exact (hlt n).not_ge (hsnJ.trans han)
  · obtain ⟨d, hdI, hdmax⟩ := hwf.has_min (I : Set P) I.nonempty
    refine (Order.Ideal.isPrincipal_iff I).mpr ⟨d, Order.Ideal.ext ?_⟩
    ext e
    simp only [SetLike.mem_coe, Order.Ideal.mem_principal]
    refine ⟨fun heI ↦ ?_, fun hed ↦ I.lower hed hdI⟩
    obtain ⟨f, hfI, hdf, hef⟩ := I.directed d hdI e heI
    have hdf_eq : d = f := eq_of_le_of_not_lt hdf (hdmax f hfI)
    exact hef.trans_eq hdf_eq.symm

/-- Every ideal of a finite poset is principal. -/
theorem isPrincipal_of_finite [Finite P] (I : Order.Ideal P) : I.IsPrincipal :=
  forall_isPrincipal_iff_wellFoundedGT.mpr inferInstance I

end PartialOrder

end Ideal

namespace PFilter

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- When every filter of a poset `P` is principal, `(Order.PFilter P, ≤)` is order-isomorphic to
the dual poset `Pᵒᵈ` via `Order.PFilter.principal ∘ OrderDual.ofDual` as inverse. -/
noncomputable def orderIsoDualOfForallIsPrincipal (h : ∀ F : Order.PFilter P, F.IsPrincipal) :
    Order.PFilter P ≃o Pᵒᵈ where
  toFun F := OrderDual.toDual ((Order.PFilter.principalEquiv P).symm ⟨F, h F⟩)
  invFun a := Order.PFilter.principal (OrderDual.ofDual a)
  left_inv F := by
    dsimp only
    rw [OrderDual.ofDual_toDual]
    exact Order.PFilter.principal_principalEquiv_symm ⟨F, h F⟩
  right_inv a := by
    dsimp only
    rw [← OrderDual.toDual_ofDual a, OrderDual.toDual.injective.eq_iff]
    exact Order.PFilter.principalEquiv_symm_principal (OrderDual.ofDual a)
  map_rel_iff' {F G} := by
    dsimp only [Equiv.coe_fn_mk]
    have hF : Order.PFilter.principal ((Order.PFilter.principalEquiv P).symm ⟨F, h F⟩) = F :=
      Order.PFilter.principal_principalEquiv_symm ⟨F, h F⟩
    have hG : Order.PFilter.principal ((Order.PFilter.principalEquiv P).symm ⟨G, h G⟩) = G :=
      Order.PFilter.principal_principalEquiv_symm ⟨G, h G⟩
    conv_rhs => rw [← hF, ← hG]
    rw [Order.PFilter.principal_le_principal_iff, OrderDual.toDual_le_toDual]

/-- Inverse evaluation of `PFilter.orderIsoDualOfForallIsPrincipal`. -/
@[simp, grind =]
lemma orderIsoDualOfForallIsPrincipal_symm_apply
    (h : ∀ F : Order.PFilter P, F.IsPrincipal) (a : Pᵒᵈ) :
    (orderIsoDualOfForallIsPrincipal h).symm a = Order.PFilter.principal (OrderDual.ofDual a) :=
  rfl

/-- The principal filter generated by `OrderDual.ofDual (orderIsoDualOfForallIsPrincipal h F)`
equals `F`. -/
@[simp, grind =]
lemma principal_ofDual_orderIsoDualOfForallIsPrincipal_apply
    (h : ∀ F : Order.PFilter P, F.IsPrincipal) (F : Order.PFilter P) :
    Order.PFilter.principal (OrderDual.ofDual (orderIsoDualOfForallIsPrincipal h F)) = F :=
  (orderIsoDualOfForallIsPrincipal h).symm_apply_apply F

/-- Forward evaluation of `PFilter.orderIsoDualOfForallIsPrincipal` on a principal filter. -/
@[simp, grind =]
lemma orderIsoDualOfForallIsPrincipal_principal
    (h : ∀ F : Order.PFilter P, F.IsPrincipal) (a : P) :
    orderIsoDualOfForallIsPrincipal h (Order.PFilter.principal a) = OrderDual.toDual a :=
  (orderIsoDualOfForallIsPrincipal h).apply_symm_apply (OrderDual.toDual a)

/-- Every filter of a poset `P` is principal if and only if `P` satisfies the descending chain
condition (`WellFoundedLT P`). -/
theorem forall_isPrincipal_iff_wellFoundedLT :
    (∀ F : Order.PFilter P, F.IsPrincipal) ↔ WellFoundedLT P := by
  have hdual : (∀ F : Order.PFilter P, F.IsPrincipal) ↔ (∀ I : Order.Ideal Pᵒᵈ, I.IsPrincipal) :=
    ⟨fun h I ↦ Order.PFilter.isPrincipal_dual_iff.mpr (h ⟨I⟩),
     fun h F ↦ Order.PFilter.isPrincipal_dual_iff.mp (h F.dual)⟩
  rw [hdual, Ideal.forall_isPrincipal_iff_wellFoundedGT, wellFoundedGT_dual_iff]

/-- Every filter of a finite poset is principal. -/
theorem isPrincipal_of_finite [Finite P] (F : Order.PFilter P) : F.IsPrincipal :=
  forall_isPrincipal_iff_wellFoundedLT.mpr inferInstance F

end PartialOrder

section UltrafilterExistence

/-- In a preorder with a bottom element, every proper filter is contained in an ultrafilter
(`PFilter.IsMaximal`). -/
theorem IsProper.exists_le_isMaximal {P : Type*} [Preorder P] [OrderBot P] {F : Order.PFilter P}
    (hF : F.IsProper) : ∃ G : Order.PFilter P, F ≤ G ∧ IsMaximal G := by
  obtain ⟨J, hFJ, hJmax⟩ :=
    Order.Ideal.IsProper.exists_le_maximal (Order.PFilter.isProper_dual_iff.mpr hF)
  exact ⟨⟨J⟩, hFJ, isMaximal_dual_iff.mp hJmax⟩

/-- Every nontrivial poset with a bottom element possesses at least one ultrafilter
(`PFilter.IsMaximal`). -/
theorem exists_isMaximal {P : Type*} [PartialOrder P] [OrderBot P] [Nontrivial P] :
    ∃ F : Order.PFilter P, IsMaximal F := by
  obtain ⟨J, hJ⟩ := Order.Ideal.exists_maximal (P := Pᵒᵈ)
  exact ⟨⟨J⟩, isMaximal_dual_iff.mp hJ⟩

end UltrafilterExistence

end PFilter

end Papers.arxiv_2202_03166
