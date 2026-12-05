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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Cast.WithTop
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2202_03166.PseudocomplementedPoset

/-!
# Concrete Examples and Statement Discrepancy Witnesses in Pseudocomplemented Posets

This module formalizes the concrete finite and infinite poset examples from `arXiv:2202.03166v1`
(lines 185–238, 281–379, 456–458, 570, and 598–600) under standard Lean axioms, together with
counterexamples on those same posets documenting statement discrepancies in the source text:

1. **The 7-element non-lattice poset of Figure 1 (`Fig1Poset`)**: equipped with its exact Hasse
   partial order, bottom element `0`, and pseudocomplementation `ᶜ`, instantiating
   `IsPseudocomplementedPoset Fig1Poset`. Formalizes non-lattice witnesses, principality of all
   ideals and filters, exact classifications of prime ideals, prime filters, ultrafilters, Boolean
   elements, dense elements, and `*`-ideals, failure of `denseSet Fig1Poset` and of binary
   intersections of ideals/filters to form a filter/ideal, equivalence of ultrafilters with prime
   filters containing `denseSet Fig1Poset`, prime and `*`-ideal separation witnesses, and statement
   discrepancy witnesses on `Fig1Poset`.
2. **The infinite pseudocomplemented chain `WithTop ℕ` ($\mathbb{N} \cup \{\infty\}$)**: using the
   canonical `HeytingAlgebra`-induced `IsPseudocomplementedPoset (WithTop ℕ)` structure with
   `xᶜ = if x = 0 then ⊤ else 0`, formalizes the non-principal ideal `withTopNatFiniteIdeal` of
   finite natural numbers, the classification of all ideals, filters, prime ideals, prime filters,
   ultrafilters, Boolean elements, dense elements, and `*`-ideals, equivalence of prime ideals
   with proper ideals and of ultrafilters with prime filters containing `denseSet (WithTop ℕ)`,
   and the statement discrepancy witness showing why `0*` must be `⊤` ($\infty$) rather than
   `(1 : WithTop ℕ)`.
3. **The 9-element non-lattice poset of Figure 2 (`Fig2Poset`)**: equipped with its exact Hasse
   partial order, bottom element `0`, and pseudocomplementation `ᶜ`, instantiating
   `IsPseudocomplementedPoset Fig2Poset`. Formalizes non-lattice witnesses, principality of all
   ideals and filters, exact classifications of prime ideals, prime filters, ultrafilters, Boolean
   elements, dense elements (`Set.Ici Fig2Poset.c`, which is a filter), and `*`-ideals,
   equivalence of ultrafilters with prime filters containing `denseSet Fig2Poset`, the prime
   separation witness, and the counterexample `[c)` showing that a non-prime proper filter
   containing all dense elements need not satisfy `IsStarPartition`.

## Main declarations

- `Papers.arxiv_2202_03166.Fig1Poset`, `Papers.arxiv_2202_03166.instPartialOrderFig1Poset`,
  `Papers.arxiv_2202_03166.instOrderBotFig1Poset`,
  `Papers.arxiv_2202_03166.instComplFig1Poset`,
  `Papers.arxiv_2202_03166.instIsPseudocomplementedPosetFig1Poset`: the 7-element
  pseudocomplemented non-lattice poset of Figure 1.
- `Papers.arxiv_2202_03166.fig1_not_exists_isLUB_b_c`,
  `Papers.arxiv_2202_03166.fig1_not_exists_isGLB_d_e`,
  `Papers.arxiv_2202_03166.fig1_ideal_eq_principal`,
  `Papers.arxiv_2202_03166.fig1_pfilter_eq_principal`,
  `Papers.arxiv_2202_03166.fig1_isPrime_principal_ideal_iff`,
  `Papers.arxiv_2202_03166.fig1_isPrime_principal_pfilter_iff`,
  `Papers.arxiv_2202_03166.fig1_isMaximal_principal_pfilter_iff`,
  `Papers.arxiv_2202_03166.fig1_isMaximal_iff_isPrime_and_denseSet_subset`,
  `Papers.arxiv_2202_03166.fig1_booleanSet`, `Papers.arxiv_2202_03166.fig1_denseSet`,
  `Papers.arxiv_2202_03166.fig1_not_isPFilter_denseSet`,
  `Papers.arxiv_2202_03166.fig1_isStarIdeal_principal_iff`,
  `Papers.arxiv_2202_03166.fig1_prime_separation_witness`,
  `Papers.arxiv_2202_03166.fig1_starIdeal_separation_witness`: structural classifications and
  separation witnesses on `Fig1Poset`.
- `Papers.arxiv_2202_03166.withTop_nat_compl_eq`,
  `Papers.arxiv_2202_03166.withTopNatFiniteIdeal`,
  `Papers.arxiv_2202_03166.not_isPrincipal_withTopNatFiniteIdeal`,
  `Papers.arxiv_2202_03166.withTop_nat_ideal_classification`,
  `Papers.arxiv_2202_03166.withTop_nat_pfilter_eq_principal`,
  `Papers.arxiv_2202_03166.withTop_nat_isPrime_ideal_iff`,
  `Papers.arxiv_2202_03166.withTop_nat_isPrime_pfilter_iff`,
  `Papers.arxiv_2202_03166.withTop_nat_isMaximal_pfilter_iff`,
  `Papers.arxiv_2202_03166.withTop_nat_isMaximal_iff_isPrime_and_denseSet_subset`,
  `Papers.arxiv_2202_03166.withTop_nat_booleanSet`,
  `Papers.arxiv_2202_03166.withTop_nat_denseSet`,
  `Papers.arxiv_2202_03166.withTop_nat_isPFilter_denseSet`,
  `Papers.arxiv_2202_03166.withTop_nat_isStarIdeal_iff`: pseudocomplement and ideal/filter
  classifications on `WithTop ℕ`.
- `Papers.arxiv_2202_03166.Fig2Poset`, `Papers.arxiv_2202_03166.instPartialOrderFig2Poset`,
  `Papers.arxiv_2202_03166.instOrderBotFig2Poset`,
  `Papers.arxiv_2202_03166.instComplFig2Poset`,
  `Papers.arxiv_2202_03166.instIsPseudocomplementedPosetFig2Poset`: the 9-element
  pseudocomplemented non-lattice poset of Figure 2.
- `Papers.arxiv_2202_03166.fig2_not_exists_isLUB_d_e`,
  `Papers.arxiv_2202_03166.fig2_not_exists_isGLB_f_g`,
  `Papers.arxiv_2202_03166.fig2_ideal_eq_principal`,
  `Papers.arxiv_2202_03166.fig2_pfilter_eq_principal`,
  `Papers.arxiv_2202_03166.fig2_isPrime_principal_ideal_iff`,
  `Papers.arxiv_2202_03166.fig2_isPrime_principal_pfilter_iff`,
  `Papers.arxiv_2202_03166.fig2_isMaximal_principal_pfilter_iff`,
  `Papers.arxiv_2202_03166.fig2_isMaximal_iff_isPrime_and_denseSet_subset`,
  `Papers.arxiv_2202_03166.fig2_booleanSet`, `Papers.arxiv_2202_03166.fig2_denseSet`,
  `Papers.arxiv_2202_03166.fig2_isPFilter_denseSet`,
  `Papers.arxiv_2202_03166.fig2_prime_separation_witness`,
  `Papers.arxiv_2202_03166.fig2_isStarIdeal_principal_iff`,
  `Papers.arxiv_2202_03166.fig2_erratum_proper_denseSet_subset_not_isStarPartition`: structural
  classifications, separation witness, and `*`-condition counterexample on `Fig2Poset`.

## Source correspondence

From `arXiv:2202.03166v1` (`main.tex`):

- Example 5 (`\label{ex2}`, lines 185–230): `Fig1Poset`, `fig1_not_exists_isLUB_b_c`,
  `fig1_not_exists_isGLB_d_e`, `fig1_ideal_eq_principal`, `fig1_pfilter_eq_principal`,
  `fig1_isPrime_principal_ideal_iff`, `fig1_isPrime_principal_pfilter_iff`,
  `fig1_isMaximal_principal_pfilter_iff`, `fig1_prime_separation_witness`.
- Remark 6 (lines 232–238): `fig1_inter_principal_ideal_d_e`,
  `fig1_not_isIdeal_inter_principal_d_e`, `fig1_inter_principal_pfilter_b_c`,
  `fig1_not_isPFilter_inter_principal_b_c`.
- Example 10 (`\label{ex4}`, lines 281–291): `instComplFig1Poset`,
  `instIsPseudocomplementedPosetFig1Poset`, `fig1_bot_eq`, `fig1_topElem_eq`, `fig1_booleanSet`,
  `fig1_denseSet`, `fig1_c_notMem_denseSet`, `fig1_lowerCone_d_e_inter_denseSet`,
  `fig1_not_isPFilter_denseSet`, `fig1_not_isPrime_principal_zero_and_a`.
- Example 11 (`\label{ex1}`, lines 295–315): `withTop_nat_compl_eq`,
  `withTop_nat_printed_compl_not_pseudocomplement`, `withTopNatFiniteIdeal`,
  `withTopNatFiniteIdeal_def`, `mem_withTopNatFiniteIdeal`, `coe_withTopNatFiniteIdeal_eq_range`,
  `not_isPrincipal_withTopNatFiniteIdeal`, `withTop_nat_ideal_classification`,
  `withTop_nat_pfilter_eq_principal`, `withTop_nat_isPrime_ideal_iff`,
  `withTop_nat_isPrime_ideal_iff_isProper`, `withTop_nat_isPrime_pfilter_iff`,
  `withTop_nat_isMaximal_pfilter_iff`, `withTop_nat_booleanSet`, `withTop_nat_denseSet`,
  `withTop_nat_isPFilter_denseSet`.
- Example 12 (`\label{ex3}`, lines 319–379): `Fig2Poset`, `instComplFig2Poset`,
  `instIsPseudocomplementedPosetFig2Poset`, `fig2_bot_eq`, `fig2_topElem_eq`,
  `fig2_not_exists_isLUB_d_e`, `fig2_not_exists_isGLB_f_g`, `fig2_ideal_eq_principal`,
  `fig2_pfilter_eq_principal`, `fig2_isPrime_principal_ideal_iff`,
  `fig2_isPrime_principal_pfilter_iff`, `fig2_isMaximal_principal_pfilter_iff`,
  `fig2_booleanSet`, `fig2_denseSet`, `fig2_isPFilter_denseSet`, `fig2_prime_separation_witness`.
- Example 16 (lines 456–458): `fig1_isStarIdeal_principal_iff`, `withTop_nat_isStarIdeal_iff`,
  `fig2_isStarIdeal_principal_iff`.
- Note (line 570): `fig1_isMaximal_iff_isPrime_and_denseSet_subset`,
  `withTop_nat_isMaximal_iff_isPrime_and_denseSet_subset`,
  `fig2_isMaximal_iff_isPrime_and_denseSet_subset`.
- Example 27 (lines 598–600): `fig1_starIdeal_separation_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03166

/-! ### Shared Finite-Poset Helper Lemmas -/

private lemma lowerCone_eq_singleton_bot_iff_forall {P : Type*} [PartialOrder P] [OrderBot P]
    {a x : P} : lowerCone a x = {⊥} ↔ ∀ z : P, z ≤ a → z ≤ x → z = ⊥ := by
  rw [Set.ext_iff]
  refine ⟨fun h z hza hzx ↦ Set.mem_singleton_iff.mp ((h z).mp (mem_lowerCone.mpr ⟨hza, hzx⟩)),
    fun h z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rw [mem_lowerCone] at hz
    exact Set.mem_singleton_iff.mpr (h z hz.1 hz.2)
  · rw [Set.mem_singleton_iff.mp hz]
    exact bot_mem_lowerCone a x

private lemma not_exists_isLUB_pair {P : Type*} [Preorder P] {a b u₁ u₂ : P}
    (ha₁ : a ≤ u₁) (hb₁ : b ≤ u₁) (ha₂ : a ≤ u₂) (hb₂ : b ≤ u₂)
    (hno : ∀ u : P, a ≤ u → b ≤ u → u ≤ u₁ → u ≤ u₂ → False) :
    ¬ ∃ u : P, IsLUB {a, b} u := by
  rintro ⟨u, hub, hlub⟩
  have hu₁' : u₁ ∈ upperBounds {a, b} := by
    rintro z (rfl | rfl)
    exacts [ha₁, hb₁]
  have hu₂' : u₂ ∈ upperBounds {a, b} := by
    rintro z (rfl | rfl)
    exacts [ha₂, hb₂]
  exact hno u (hub (Set.mem_insert a {b})) (hub (Set.mem_insert_of_mem a rfl))
    (hlub hu₁') (hlub hu₂')

private lemma not_exists_isGLB_pair {P : Type*} [Preorder P] {a b l₁ l₂ : P}
    (ha₁ : l₁ ≤ a) (hb₁ : l₁ ≤ b) (ha₂ : l₂ ≤ a) (hb₂ : l₂ ≤ b)
    (hno : ∀ l : P, l ≤ a → l ≤ b → l₁ ≤ l → l₂ ≤ l → False) :
    ¬ ∃ l : P, IsGLB {a, b} l :=
  not_exists_isLUB_pair (P := Pᵒᵈ) ha₁ hb₁ ha₂ hb₂ hno

private lemma isPrime_principal_ideal_iff_exists_compl_principal {P : Type*} [PartialOrder P]
    [Finite P] (x : P) :
    (Order.Ideal.principal x).IsPrime ↔ ∃ y : P, ∀ z : P, y ≤ z ↔ ¬ z ≤ x := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · let F := (Order.Ideal.primeComplEquiv P ⟨Order.Ideal.principal x, h⟩).1
    obtain ⟨y, hy⟩ := Order.PFilter.isPrincipal_iff _ |>.mp (PFilter.isPrincipal_of_finite F)
    have hcoe : (F : Set P) = (Order.Ideal.principal x : Set P)ᶜ :=
      Order.Ideal.coe_primeComplEquiv_apply ⟨Order.Ideal.principal x, h⟩
    refine ⟨y, fun z ↦ ?_⟩
    have hz := Set.ext_iff.mp hcoe z
    rwa [hy, SetLike.mem_coe, Order.PFilter.mem_principal, Set.mem_compl_iff, SetLike.mem_coe,
      Order.Ideal.mem_principal] at hz
  · rw [Order.Ideal.isPrime_iff]
    have hset : ((Order.Ideal.principal x : Set P)ᶜ) = (Order.PFilter.principal y : Set P) := by
      ext z
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Order.Ideal.mem_principal,
        Order.PFilter.mem_principal]
      exact (hy z).symm
    refine ⟨Order.Ideal.isProper_of_notMem (p := y) ?_, ?_⟩
    · rw [Order.Ideal.mem_principal]
      exact (hy y).mp le_rfl
    · rw [hset]
      exact (Order.PFilter.principal y).isPFilter

private lemma isPrime_principal_pfilter_iff_exists_compl_principal {P : Type*} [PartialOrder P]
    [Finite P] (x : P) :
    (Order.PFilter.principal x).IsPrime ↔ ∃ y : P, ∀ z : P, z ≤ y ↔ ¬ x ≤ z := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · let I := ((Order.Ideal.primeComplEquiv P).symm ⟨Order.PFilter.principal x, h⟩).1
    obtain ⟨y, hy⟩ := Order.Ideal.isPrincipal_iff _ |>.mp (Ideal.isPrincipal_of_finite I)
    have hcoe : (I : Set P) = (Order.PFilter.principal x : Set P)ᶜ :=
      Order.Ideal.coe_primeComplEquiv_symm_apply ⟨Order.PFilter.principal x, h⟩
    refine ⟨y, fun z ↦ ?_⟩
    have hz := Set.ext_iff.mp hcoe z
    rwa [hy, SetLike.mem_coe, Order.Ideal.mem_principal, Set.mem_compl_iff, SetLike.mem_coe,
      Order.PFilter.mem_principal] at hz
  · rw [Order.PFilter.isPrime_iff]
    have hset : ((Order.PFilter.principal x : Set P)ᶜ) = (Order.Ideal.principal y : Set P) := by
      ext z
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Order.PFilter.mem_principal,
        Order.Ideal.mem_principal]
      exact (hy z).symm
    rw [hset]
    exact (Order.Ideal.principal y).isIdeal

private lemma isProper_principal_pfilter_iff_ne_bot {P : Type*} [PartialOrder P] [OrderBot P]
    (x : P) : (Order.PFilter.principal x).IsProper ↔ x ≠ ⊥ := by
  rw [Order.PFilter.isProper_iff_bot_notMem, Order.PFilter.mem_principal, le_bot_iff]

private lemma isMaximal_principal_pfilter_iff_minimal_ne_bot {P : Type*} [PartialOrder P]
    [OrderBot P] [Finite P] (x : P) :
    PFilter.IsMaximal (Order.PFilter.principal x) ↔
      x ≠ ⊥ ∧ ∀ y : P, y ≠ ⊥ → y ≤ x → x = y := by
  rw [PFilter.isMaximal_iff_maximal_proper, isProper_principal_pfilter_iff_ne_bot]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hyx ↦ ?_, fun h G hG hxG ↦ ?_⟩
  · exact Order.PFilter.principal_injective
      (h (Order.PFilter.principal y) ((isProper_principal_pfilter_iff_ne_bot y).mpr hy)
        (Order.PFilter.principal_le_principal_iff.mpr hyx))
  · obtain ⟨y, rfl⟩ := Order.PFilter.isPrincipal_iff _ |>.mp (PFilter.isPrincipal_of_finite G)
    rw [isProper_principal_pfilter_iff_ne_bot] at hG
    rw [Order.PFilter.principal_le_principal_iff] at hxG
    exact congr_arg Order.PFilter.principal (h y hG hxG)

private lemma disjoint_principal_ideal_pfilter_iff {P : Type*} [Preorder P] {x y : P} :
    Disjoint (Order.Ideal.principal x : Set P) (Order.PFilter.principal y : Set P) ↔ ¬ y ≤ x := by
  rw [Set.disjoint_left]
  refine ⟨fun h hyx ↦ h (Order.Ideal.mem_principal.mpr hyx) ?_,
    fun h z hzx hzy ↦ h ((Order.PFilter.mem_principal.mp hzy).trans
      (Order.Ideal.mem_principal.mp hzx))⟩
  exact Order.PFilter.mem_principal.mpr le_rfl

/-! ### Part 1: The 7-Element Non-Lattice Poset of Figure 1 (`Fig1Poset`) -/

/-- The 7-element non-lattice poset $P = \{0, a, b, c, d, e, 1\}$ with covering relations
$0 < a < b$, $0 < c$, $b, c < d, e$, and $d, e < 1$. -/
inductive Fig1Poset : Type
  /-- Bottom element $0$. -/
  | zero
  /-- Element $a$ with $0 < a < b$. -/
  | a
  /-- Boolean element $b$ above $a$ and below $d, e$. -/
  | b
  /-- Minimal nonzero Boolean element $c$ below $d, e$. -/
  | c
  /-- Dense element $d$ above $b, c$ and below $1$. -/
  | d
  /-- Dense element $e$ above $b, c$ and below $1$. -/
  | e
  /-- Greatest element $1$. -/
  | one
  deriving DecidableEq

/-- Finite enumeration of `Fig1Poset`. -/
instance instFintypeFig1Poset : Fintype Fig1Poset where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> simp

/-- Boolean decision table for the partial order on `Fig1Poset`. -/
def fig1LE : Fig1Poset → Fig1Poset → Bool
  | .zero, _ => true
  | .a, .a | .a, .b | .a, .d | .a, .e | .a, .one => true
  | .b, .b | .b, .d | .b, .e | .b, .one => true
  | .c, .c | .c, .d | .c, .e | .c, .one => true
  | .d, .d | .d, .one => true
  | .e, .e | .e, .one => true
  | .one, .one => true
  | _, _ => false

/-- Partial order on `Fig1Poset` generated by $0 < a < b$, $0 < c$, $b, c < d, e$, and
$d, e < 1$. -/
instance instPartialOrderFig1Poset : PartialOrder Fig1Poset where
  le x y := fig1LE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> revert y z <;> decide
  le_antisymm x y := by revert x y; decide

/-- Decidable `≤` relation on `Fig1Poset`. -/
instance instDecidableLEFig1Poset : DecidableLE Fig1Poset :=
  fun x y ↦ inferInstanceAs (Decidable (fig1LE x y = true))

/-- Decidable `<` relation on `Fig1Poset`. -/
instance instDecidableLTFig1Poset : DecidableLT Fig1Poset :=
  fun _ _ ↦ decidable_of_iff' _ lt_iff_le_not_ge

/-- Bottom element `⊥ = Fig1Poset.zero` on `Fig1Poset`. -/
instance instOrderBotFig1Poset : OrderBot Fig1Poset where
  bot := .zero
  bot_le _ := rfl

/-- In `Fig1Poset`, `⊥` equals `Fig1Poset.zero`. -/
@[simp]
theorem fig1_bot_eq : (⊥ : Fig1Poset) = .zero := rfl

/-- Pseudocomplementation on `Fig1Poset`: `zeroᶜ = one`, `aᶜ = c`, `bᶜ = c`, `cᶜ = b`, and
`dᶜ = eᶜ = oneᶜ = zero`. -/
instance instComplFig1Poset : Compl Fig1Poset where
  compl
    | .zero => .one
    | .a => .c
    | .b => .c
    | .c => .b
    | .d => .zero
    | .e => .zero
    | .one => .zero

/-- In `Fig1Poset`, `topElem Fig1Poset` equals `Fig1Poset.one`. -/
@[simp]
theorem fig1_topElem_eq : topElem Fig1Poset = .one := rfl

/-- `Fig1Poset` is a pseudocomplemented poset under `ᶜ`. -/
instance instIsPseudocomplementedPosetFig1Poset : IsPseudocomplementedPoset Fig1Poset where
  le_compl_iff_lowerCone_eq_singleton_bot p x := by
    rw [lowerCone_eq_singleton_bot_iff_forall]
    revert x
    cases p <;> decide

/-- `Fig1Poset` is not a join-semilattice: `{b, c}` has no least upper bound. -/
theorem fig1_not_exists_isLUB_b_c :
    ¬ ∃ u : Fig1Poset, IsLUB {Fig1Poset.b, Fig1Poset.c} u :=
  not_exists_isLUB_pair (u₁ := .d) (u₂ := .e) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- `Fig1Poset` is not a meet-semilattice: `{d, e}` has no greatest lower bound. -/
theorem fig1_not_exists_isGLB_d_e :
    ¬ ∃ l : Fig1Poset, IsGLB {Fig1Poset.d, Fig1Poset.e} l :=
  not_exists_isGLB_pair (l₁ := .b) (l₂ := .c) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Every order ideal of `Fig1Poset` is principal. -/
theorem fig1_ideal_eq_principal (I : Order.Ideal Fig1Poset) :
    ∃ x : Fig1Poset, I = Order.Ideal.principal x :=
  (Order.Ideal.isPrincipal_iff I).mp (Ideal.isPrincipal_of_finite I)

/-- Every order filter of `Fig1Poset` is principal. -/
theorem fig1_pfilter_eq_principal (F : Order.PFilter Fig1Poset) :
    ∃ x : Fig1Poset, F = Order.PFilter.principal x :=
  (Order.PFilter.isPrincipal_iff F).mp (PFilter.isPrincipal_of_finite F)

/-- A principal ideal `(x]` of `Fig1Poset` is prime if and only if
`x ∈ {b, c, d, e}`. -/
theorem fig1_isPrime_principal_ideal_iff (x : Fig1Poset) :
    (Order.Ideal.principal x).IsPrime ↔ x ∈ ({.b, .c, .d, .e} : Set Fig1Poset) := by
  rw [isPrime_principal_ideal_iff_exists_compl_principal]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or, iff_false, iff_true] <;> decide

/-- The principal ideals `(zero]` and `(a]` of `Fig1Poset` are proper ideals that are not
prime. -/
theorem fig1_not_isPrime_principal_zero_and_a :
    (Order.Ideal.principal Fig1Poset.zero).IsProper ∧
      ¬ (Order.Ideal.principal Fig1Poset.zero).IsPrime ∧
      (Order.Ideal.principal Fig1Poset.a).IsProper ∧
      ¬ (Order.Ideal.principal Fig1Poset.a).IsPrime := by
  refine ⟨Order.Ideal.isProper_of_notMem (p := .one) ?_, ?_,
    Order.Ideal.isProper_of_notMem (p := .one) ?_, ?_⟩
  · simp only [Order.Ideal.mem_principal]
    decide
  · rw [fig1_isPrime_principal_ideal_iff]
    simp
  · simp only [Order.Ideal.mem_principal]
    decide
  · rw [fig1_isPrime_principal_ideal_iff]
    simp

/-- A principal filter `[x)` of `Fig1Poset` is prime if and only if
`x ∈ {a, c, d, e}`. -/
theorem fig1_isPrime_principal_pfilter_iff (x : Fig1Poset) :
    (Order.PFilter.principal x).IsPrime ↔ x ∈ ({.a, .c, .d, .e} : Set Fig1Poset) := by
  rw [isPrime_principal_pfilter_iff_exists_compl_principal]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or, iff_false, iff_true] <;> decide

/-- A principal filter `[x)` of `Fig1Poset` is an ultrafilter (`PFilter.IsMaximal`) if
and only if `x ∈ {a, c}`. -/
theorem fig1_isMaximal_principal_pfilter_iff (x : Fig1Poset) :
    PFilter.IsMaximal (Order.PFilter.principal x) ↔ x ∈ ({.a, .c} : Set Fig1Poset) := by
  rw [isMaximal_principal_pfilter_iff_minimal_ne_bot, fig1_bot_eq]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or, iff_false, iff_true] <;> decide

/-- The set of Boolean elements of `Fig1Poset` is `{zero, b, c, one}`. -/
theorem fig1_booleanSet :
    booleanSet Fig1Poset = {.zero, .b, .c, .one} := by
  ext x
  rw [mem_booleanSet, isBooleanElem_iff]
  cases x <;> simp [Compl.compl]

/-- The set of dense elements of `Fig1Poset` is `{d, e, one}`. -/
theorem fig1_denseSet :
    denseSet Fig1Poset = {.d, .e, .one} := by
  ext x
  rw [mem_denseSet, isDenseElem_iff, fig1_bot_eq]
  cases x <;> simp [Compl.compl]

/-- In `Fig1Poset`, `Fig1Poset.c` is not a dense element (`cᶜ = b ≠ zero`). -/
theorem fig1_c_notMem_denseSet : Fig1Poset.c ∉ denseSet Fig1Poset := by
  rw [fig1_denseSet]
  simp

/-- In `Fig1Poset`, the lower cone `L(d, e)` is disjoint from `denseSet Fig1Poset`. -/
theorem fig1_lowerCone_d_e_inter_denseSet :
    lowerCone Fig1Poset.d Fig1Poset.e ∩ denseSet Fig1Poset = ∅ := by
  rw [fig1_denseSet]
  ext x
  simp only [Set.mem_inter_iff, mem_lowerCone, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false]
  revert x
  decide

/-- On `Fig1Poset`, `denseSet Fig1Poset` is not an order filter (`Order.IsPFilter`). -/
theorem fig1_not_isPFilter_denseSet : ¬ Order.IsPFilter (denseSet Fig1Poset) := by
  intro hF
  obtain ⟨_, hcone, _⟩ := isPFilter_iff_lowerCone_and_Ici.mp hF
  have hd : Fig1Poset.d ∈ denseSet Fig1Poset := by rw [fig1_denseSet]; simp
  have he : Fig1Poset.e ∈ denseSet Fig1Poset := by rw [fig1_denseSet]; simp
  have hne := hcone .d hd .e he
  rw [fig1_lowerCone_d_e_inter_denseSet] at hne
  simp at hne

/-- On `Fig1Poset`, a filter is an ultrafilter if and only if it is a prime filter containing
all dense elements. -/
theorem fig1_isMaximal_iff_isPrime_and_denseSet_subset (F : Order.PFilter Fig1Poset) :
    PFilter.IsMaximal F ↔ F.IsPrime ∧ denseSet Fig1Poset ⊆ (F : Set Fig1Poset) := by
  obtain ⟨x, rfl⟩ := fig1_pfilter_eq_principal F
  rw [fig1_isMaximal_principal_pfilter_iff, fig1_isPrime_principal_pfilter_iff, fig1_denseSet,
    Set.subset_def]
  simp only [SetLike.mem_coe, Order.PFilter.mem_principal]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or] <;> decide

/-- Concrete prime separation witness on `Fig1Poset`: `(a]` is not prime, `[c)` is a prime
filter disjoint from `(a]`, and `(b]` is a prime ideal containing `(a]` and disjoint from `[c)`. -/
theorem fig1_prime_separation_witness :
    ¬ (Order.Ideal.principal Fig1Poset.a).IsPrime ∧
      (Order.PFilter.principal Fig1Poset.c).IsPrime ∧
      Disjoint (Order.Ideal.principal Fig1Poset.a : Set Fig1Poset)
        (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset) ∧
      (Order.Ideal.principal Fig1Poset.b).IsPrime ∧
      Order.Ideal.principal Fig1Poset.a ≤ Order.Ideal.principal Fig1Poset.b ∧
      Disjoint (Order.Ideal.principal Fig1Poset.b : Set Fig1Poset)
        (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset) := by
  refine ⟨fig1_not_isPrime_principal_zero_and_a.2.2.2,
    (fig1_isPrime_principal_pfilter_iff .c).mpr (by simp),
    disjoint_principal_ideal_pfilter_iff.mpr (by decide),
    (fig1_isPrime_principal_ideal_iff .b).mpr (by simp),
    Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr (by decide)),
    disjoint_principal_ideal_pfilter_iff.mpr (by decide)⟩

/-- In `Fig1Poset`, `(d] ∩ (e] = {zero, a, b, c}`. -/
theorem fig1_inter_principal_ideal_d_e :
    (Order.Ideal.principal Fig1Poset.d : Set Fig1Poset) ∩
        (Order.Ideal.principal Fig1Poset.e : Set Fig1Poset) =
      {.zero, .a, .b, .c} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Order.Ideal.mem_principal, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x
  decide

/-- In `Fig1Poset`, `(d] ∩ (e]` is not an order ideal (`Order.IsIdeal`). -/
theorem fig1_not_isIdeal_inter_principal_d_e :
    ¬ Order.IsIdeal ((Order.Ideal.principal Fig1Poset.d : Set Fig1Poset) ∩
      (Order.Ideal.principal Fig1Poset.e : Set Fig1Poset)) := by
  rw [fig1_inter_principal_ideal_d_e, isIdeal_iff_upperCone_and_Iic]
  rintro ⟨_, hcone, _⟩
  obtain ⟨z, hzCone, hzMem⟩ := hcone .b (by simp) .c (by simp)
  rw [mem_upperCone] at hzCone
  revert z hzCone hzMem
  decide

/-- In `Fig1Poset`, `[b) ∩ [c) = {d, e, one}`. -/
theorem fig1_inter_principal_pfilter_b_c :
    (Order.PFilter.principal Fig1Poset.b : Set Fig1Poset) ∩
        (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset) =
      {.d, .e, .one} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Order.PFilter.mem_principal, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x
  decide

/-- In `Fig1Poset`, `[b) ∩ [c)` is not an order filter (`Order.IsPFilter`). -/
theorem fig1_not_isPFilter_inter_principal_b_c :
    ¬ Order.IsPFilter ((Order.PFilter.principal Fig1Poset.b : Set Fig1Poset) ∩
      (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset)) := by
  rw [fig1_inter_principal_pfilter_b_c, ← fig1_denseSet]
  exact fig1_not_isPFilter_denseSet

/-- A principal ideal `(x]` of `Fig1Poset` is a `*`-ideal if and only if
`x ∈ {zero, b, c, one}`. -/
theorem fig1_isStarIdeal_principal_iff (x : Fig1Poset) :
    Ideal.IsStarIdeal (Order.Ideal.principal x) ↔
      x ∈ ({.zero, .b, .c, .one} : Set Fig1Poset) := by
  rw [Ideal.isStarIdeal_principal_iff_isBooleanElem, ← mem_booleanSet, fig1_booleanSet]

/-- Concrete `*`-ideal separation witness on `Fig1Poset`: `(a]` is not a `*`-ideal, `[c)`
satisfies `IsStarPartition` and is disjoint from `(a]`, and `(b]` is a `*`-ideal containing
`(a]` and disjoint from `[c)`. -/
theorem fig1_starIdeal_separation_witness :
    ¬ Ideal.IsStarIdeal (Order.Ideal.principal Fig1Poset.a) ∧
      IsStarPartition (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset) ∧
      Disjoint (Order.Ideal.principal Fig1Poset.a : Set Fig1Poset)
        (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset) ∧
      Ideal.IsStarIdeal (Order.Ideal.principal Fig1Poset.b) ∧
      Order.Ideal.principal Fig1Poset.a ≤ Order.Ideal.principal Fig1Poset.b ∧
      Disjoint (Order.Ideal.principal Fig1Poset.b : Set Fig1Poset)
        (Order.PFilter.principal Fig1Poset.c : Set Fig1Poset) := by
  refine ⟨by rw [fig1_isStarIdeal_principal_iff]; simp, ?_,
    disjoint_principal_ideal_pfilter_iff.mpr (by decide),
    (fig1_isStarIdeal_principal_iff .b).mpr (by simp),
    Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr (by decide)),
    disjoint_principal_ideal_pfilter_iff.mpr (by decide)⟩
  rw [isStarPartition_iff_mem_iff_compl_notMem]
  intro x
  simp only [SetLike.mem_coe, Order.PFilter.mem_principal]
  revert x
  decide

/-- Statement discrepancy witness on `Fig1Poset`: the principal filter `[b)` is proper and
trivially satisfies `∀ x ∈ [b), ∀ y ∈ [b), U(x, y) ⊆ [b) → x ∈ [b) ∨ y ∈ [b)`, yet `[b)` is not a
prime filter. -/
theorem fig1_erratum_primeFilter_bound_in_F :
    (Order.PFilter.principal Fig1Poset.b).IsProper ∧
      (∀ x ∈ Order.PFilter.principal Fig1Poset.b,
        ∀ y ∈ Order.PFilter.principal Fig1Poset.b,
          upperCone x y ⊆ (Order.PFilter.principal Fig1Poset.b : Set Fig1Poset) →
            x ∈ Order.PFilter.principal Fig1Poset.b ∨
              y ∈ Order.PFilter.principal Fig1Poset.b) ∧
      ¬ (Order.PFilter.principal Fig1Poset.b).IsPrime := by
  refine ⟨(isProper_principal_pfilter_iff_ne_bot Fig1Poset.b).mpr Fig1Poset.noConfusion,
    fun x hx _ _ _ ↦ Or.inl hx, ?_⟩
  rw [fig1_isPrime_principal_pfilter_iff]
  simp

/-- Statement discrepancy witness on `Fig1Poset`: the subset `{zero, one}` is downward
directed (`DirectedOn (· ≥ ·)`), whereas its complement `{a, b, c, d, e}` is not upward directed
(`¬ DirectedOn (· ≤ ·)`). -/
theorem fig1_erratum_directedOn_compl :
    DirectedOn (· ≥ ·) ({Fig1Poset.zero, Fig1Poset.one} : Set Fig1Poset) ∧
      ¬ DirectedOn (· ≤ ·) ({Fig1Poset.zero, Fig1Poset.one} : Set Fig1Poset)ᶜ := by
  refine ⟨fun x hx y hy ↦ ⟨.zero, Or.inl rfl, bot_le, bot_le⟩, fun hdir ↦ ?_⟩
  obtain ⟨z, hz, hdz, hez⟩ := hdir .d (by simp) .e (by simp)
  rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  revert z hz hdz hez
  decide

/-! ### Part 2: The Infinite Pseudocomplemented Chain `WithTop ℕ` ($\mathbb{N} \cup \{\infty\}$) -/

/-- Pseudocomplementation on `WithTop ℕ`: `0ᶜ = ⊤` and `xᶜ = 0` for `x ≠ 0`. -/
instance instComplWithTopNat : Compl (WithTop ℕ) where
  compl x := if x = 0 then ⊤ else 0

/-- `WithTop ℕ` is a pseudocomplemented poset under `instComplWithTopNat`. -/
instance instIsPseudocomplementedPosetWithTopNat : IsPseudocomplementedPoset (WithTop ℕ) where
  le_compl_iff_lowerCone_eq_singleton_bot a x := by
    rw [lowerCone_eq_singleton_bot_iff_forall]
    change x ≤ (if a = 0 then (⊤ : WithTop ℕ) else 0) ↔ ∀ z : WithTop ℕ, z ≤ a → z ≤ x → z = ⊥
    by_cases ha : a = 0
    · subst ha
      rw [ite_eq_left rfl]
      simp only [le_top, true_iff]
      intro z hza _
      exact le_bot_iff.mp hza
    · rw [ite_eq_right ha]
      refine ⟨fun hx z hza hzx ↦ le_bot_iff.mp (hzx.trans hx), fun h ↦ ?_⟩
      have hmin : min a x ≤ a := min_le_left a x
      have hmin' : min a x ≤ x := min_le_right a x
      have hbot : min a x = ⊥ := h (min a x) hmin hmin'
      rcases min_choice a x with hm | hm
      · exact (ha (hm ▸ hbot)).elim
      · exact (hm ▸ hbot).le

/-- On `WithTop ℕ`, the pseudocomplement `xᶜ` equals `⊤` if `x = 0` and `0` otherwise. -/
theorem withTop_nat_compl_eq (x : WithTop ℕ) :
    xᶜ = if x = 0 then ⊤ else 0 :=
  rfl

/-- Statement discrepancy witness on `WithTop ℕ`: `lowerCone (0 : WithTop ℕ) ⊤ = {⊥}` while
`¬ (⊤ ≤ (1 : WithTop ℕ))`, so `(1 : WithTop ℕ)` is not a pseudocomplement of `0` and
`((1 : WithTop ℕ)ᶜ)ᶜ = ⊤ ≠ 1`. -/
theorem withTop_nat_printed_compl_not_pseudocomplement :
    lowerCone (0 : WithTop ℕ) ⊤ = {⊥} ∧
      ¬ ((⊤ : WithTop ℕ) ≤ (1 : WithTop ℕ)) ∧
      ¬ IsPseudocomplement (0 : WithTop ℕ) (1 : WithTop ℕ) ∧
      ((1 : WithTop ℕ)ᶜ)ᶜ = ⊤ ∧
      ((1 : WithTop ℕ)ᶜ)ᶜ ≠ 1 := by
  have hcone : lowerCone (0 : WithTop ℕ) ⊤ = {⊥} := by
    change lowerCone (⊥ : WithTop ℕ) ⊤ = {⊥}
    rw [lowerCone_eq_singleton_bot_iff_le_compl, ← topElem_def, topElem_eq_top]
  have hnotle : ¬ ((⊤ : WithTop ℕ) ≤ (1 : WithTop ℕ)) := by simp
  have hcc : ((1 : WithTop ℕ)ᶜ)ᶜ = ⊤ := by
    rw [withTop_nat_compl_eq (1 : WithTop ℕ), ite_eq_right one_ne_zero,
      withTop_nat_compl_eq 0, ite_eq_left rfl]
  refine ⟨hcone, hnotle, fun hp ↦ hnotle ((isPseudocomplement_iff_forall_le.mp hp ⊤).mp hcone),
    hcc, ?_⟩
  rw [hcc]
  exact WithTop.top_ne_coe

/-- The non-principal order ideal `{x : WithTop ℕ | x ≠ ⊤}` of finite elements in `WithTop ℕ`. -/
def withTopNatFiniteIdeal : Order.Ideal (WithTop ℕ) where
  carrier := {x : WithTop ℕ | x ≠ ⊤}
  lower' := fun {_ y} hxy hy hx ↦ hy (top_unique (hx ▸ hxy))
  nonempty' := ⟨0, WithTop.zero_ne_top⟩
  directed' := fun x hx y hy ↦
    ⟨max x y, by rcases max_choice x y with h | h <;> rwa [h], le_max_left x y, le_max_right x y⟩

/-- Carrier set of `withTopNatFiniteIdeal`. -/
lemma withTopNatFiniteIdeal_def :
    (withTopNatFiniteIdeal : Set (WithTop ℕ)) = {x : WithTop ℕ | x ≠ ⊤} := rfl

/-- Membership in `withTopNatFiniteIdeal` holds if and only if `x ≠ ⊤`. -/
@[simp, grind =]
lemma mem_withTopNatFiniteIdeal {x : WithTop ℕ} :
    x ∈ withTopNatFiniteIdeal ↔ x ≠ ⊤ := Iff.rfl

/-- The carrier of `withTopNatFiniteIdeal` equals `Set.range (Nat.cast : ℕ → WithTop ℕ)`. -/
theorem coe_withTopNatFiniteIdeal_eq_range :
    (withTopNatFiniteIdeal : Set (WithTop ℕ)) = Set.range (Nat.cast : ℕ → WithTop ℕ) := by
  ext x
  simp only [SetLike.mem_coe, mem_withTopNatFiniteIdeal, Set.mem_range]
  cases x with
  | top => simp
  | coe n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ WithTop.coe_ne_top⟩

/-- `withTopNatFiniteIdeal` is not a principal ideal of `WithTop ℕ`. -/
theorem not_isPrincipal_withTopNatFiniteIdeal : ¬ withTopNatFiniteIdeal.IsPrincipal := by
  rw [Order.Ideal.isPrincipal_iff]
  rintro ⟨a, ha⟩
  have ha_mem : a ∈ withTopNatFiniteIdeal := ha.symm ▸ Order.Ideal.mem_principal_self
  rw [mem_withTopNatFiniteIdeal] at ha_mem
  cases a with
  | top => exact ha_mem rfl
  | coe n =>
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ) ∈ withTopNatFiniteIdeal := WithTop.coe_ne_top
    rw [ha, Order.Ideal.mem_principal] at hsucc
    have hle : n + 1 ≤ n := WithTop.coe_le_coe.mp hsucc
    omega

/-- Every order ideal of `WithTop ℕ` is either `withTopNatFiniteIdeal` or a principal ideal
`Order.Ideal.principal a`. -/
theorem withTop_nat_ideal_classification (I : Order.Ideal (WithTop ℕ)) :
    I = withTopNatFiniteIdeal ∨ ∃ a : WithTop ℕ, I = Order.Ideal.principal a := by
  classical
  by_cases htop : (⊤ : WithTop ℕ) ∈ I
  · right
    refine ⟨⊤, Order.Ideal.ext ?_⟩
    ext x
    simp only [SetLike.mem_coe, Order.Ideal.mem_principal, le_top, iff_true]
    exact I.lower le_top htop
  · by_cases hall : ∀ n : ℕ, (n : WithTop ℕ) ∈ I
    · left
      refine Order.Ideal.ext ?_
      ext x
      simp only [SetLike.mem_coe, mem_withTopNatFiniteIdeal]
      cases x with
      | top => simp [htop]
      | coe n => exact ⟨fun _ ↦ WithTop.coe_ne_top, fun _ ↦ hall n⟩
    · right
      push Not at hall
      let m := Nat.find hall
      have hm_not : (m : WithTop ℕ) ∉ I := Nat.find_spec hall
      have hm_pos : 0 < m := by
        refine Nat.pos_of_ne_zero fun hm0 ↦ hm_not ?_
        obtain ⟨x, hx⟩ := I.nonempty
        rw [hm0, Nat.cast_zero]
        change (⊥ : WithTop ℕ) ∈ I
        exact I.lower bot_le hx
      let k := m - 1
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hk_mem : (k : WithTop ℕ) ∈ I :=
        of_not_not (Nat.find_min hall (Nat.sub_lt hm_pos Nat.one_pos))
      refine ⟨(k : WithTop ℕ), Order.Ideal.ext ?_⟩
      ext x
      simp only [SetLike.mem_coe, Order.Ideal.mem_principal]
      refine ⟨fun hx ↦ ?_, fun hxk ↦ I.lower hxk hk_mem⟩
      cases x with
      | top => exact (htop hx).elim
      | coe j =>
        refine WithTop.coe_le_coe.mpr ?_
        by_contra! hkj
        have hmj : (m : WithTop ℕ) ≤ (j : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr (hkm ▸ hkj)
        exact hm_not (I.lower hmj hx)

/-- Every order filter of `WithTop ℕ` is principal. -/
theorem withTop_nat_pfilter_eq_principal (F : Order.PFilter (WithTop ℕ)) :
    ∃ a : WithTop ℕ, F = Order.PFilter.principal a :=
  (Order.PFilter.isPrincipal_iff F).mp
    (PFilter.forall_isPrincipal_iff_wellFoundedLT.mpr inferInstance F)

/-- On `WithTop ℕ`, an order ideal is prime if and only if it is proper. -/
theorem withTop_nat_isPrime_ideal_iff_isProper (I : Order.Ideal (WithTop ℕ)) :
    I.IsPrime ↔ I.IsProper :=
  Order.Ideal.isPrime_iff_isProper

/-- An order ideal of `WithTop ℕ` is prime if and only if it equals `withTopNatFiniteIdeal`
or `Order.Ideal.principal (n : WithTop ℕ)` for some `n : ℕ`. -/
theorem withTop_nat_isPrime_ideal_iff (I : Order.Ideal (WithTop ℕ)) :
    I.IsPrime ↔
      I = withTopNatFiniteIdeal ∨ ∃ n : ℕ, I = Order.Ideal.principal (n : WithTop ℕ) := by
  rw [Order.Ideal.isPrime_iff_isProper, Ideal.isProper_iff_topElem_notMem, topElem_eq_top]
  refine ⟨fun htop ↦ ?_, ?_⟩
  · rcases withTop_nat_ideal_classification I with rfl | ⟨a, rfl⟩
    · exact Or.inl rfl
    · cases a with
      | top => exact (htop Order.Ideal.mem_principal_self).elim
      | coe n => exact Or.inr ⟨n, rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · simp
    · rw [Order.Ideal.mem_principal]
      simp

/-- An order filter of `WithTop ℕ` is prime if and only if it equals `Order.PFilter.principal a`
for some `a ≠ 0`. -/
theorem withTop_nat_isPrime_pfilter_iff (F : Order.PFilter (WithTop ℕ)) :
    F.IsPrime ↔ ∃ a : WithTop ℕ, a ≠ 0 ∧ F = Order.PFilter.principal a := by
  rw [Order.PFilter.isPrime_iff_isProper, Order.PFilter.isProper_iff_bot_notMem]
  obtain ⟨a, rfl⟩ := withTop_nat_pfilter_eq_principal F
  rw [Order.PFilter.mem_principal, le_bot_iff]
  refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hEq⟩ ↦ ?_⟩
  rw [← Order.PFilter.principal_injective hEq] at hb
  exact hb

private lemma one_le_of_ne_zero_withTop_nat {a : WithTop ℕ} (ha : a ≠ 0) :
    (1 : WithTop ℕ) ≤ a := by
  cases a with
  | top => exact le_top
  | coe n =>
    have hn : n ≠ 0 := fun h ↦ ha (by simp [h])
    exact WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hn)

/-- The unique ultrafilter of `WithTop ℕ` is `Order.PFilter.principal (1 : WithTop ℕ)`. -/
theorem withTop_nat_isMaximal_pfilter_iff (F : Order.PFilter (WithTop ℕ)) :
    PFilter.IsMaximal F ↔ F = Order.PFilter.principal (1 : WithTop ℕ) := by
  rw [PFilter.isMaximal_iff_maximal_proper]
  refine ⟨fun ⟨hprop, hmax⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := withTop_nat_pfilter_eq_principal F
    rw [Order.PFilter.isProper_iff_bot_notMem, Order.PFilter.mem_principal, le_bot_iff] at hprop
    have hprop1 : (Order.PFilter.principal (1 : WithTop ℕ)).IsProper := by
      rw [Order.PFilter.isProper_iff_bot_notMem, Order.PFilter.mem_principal, le_bot_iff]
      exact one_ne_zero
    exact hmax (Order.PFilter.principal (1 : WithTop ℕ)) hprop1
      (Order.PFilter.principal_le_principal_iff.mpr (one_le_of_ne_zero_withTop_nat hprop))
  · subst hEq
    refine ⟨?_, fun G hG hle ↦ ?_⟩
    · rw [Order.PFilter.isProper_iff_bot_notMem, Order.PFilter.mem_principal, le_bot_iff]
      exact one_ne_zero
    · obtain ⟨a, rfl⟩ := withTop_nat_pfilter_eq_principal G
      rw [Order.PFilter.isProper_iff_bot_notMem, Order.PFilter.mem_principal, le_bot_iff] at hG
      exact le_antisymm hle
        (Order.PFilter.principal_le_principal_iff.mpr (one_le_of_ne_zero_withTop_nat hG))

/-- The set of Boolean elements of `WithTop ℕ` is `{0, ⊤}`. -/
theorem withTop_nat_booleanSet :
    booleanSet (WithTop ℕ) = {0, ⊤} := by
  ext x
  rw [mem_booleanSet, isBooleanElem_iff]
  by_cases hx0 : x = 0
  · subst hx0
    rw [withTop_nat_compl_eq 0, ite_eq_left rfl, withTop_nat_compl_eq ⊤,
      ite_eq_right WithTop.top_ne_zero]
    simp
  · rw [withTop_nat_compl_eq x, ite_eq_right hx0, withTop_nat_compl_eq 0, ite_eq_left rfl]
    simp [hx0, eq_comm]

/-- The set of dense elements of `WithTop ℕ` is `Set.Ici (1 : WithTop ℕ)`. -/
theorem withTop_nat_denseSet :
    denseSet (WithTop ℕ) = Set.Ici (1 : WithTop ℕ) := by
  ext x
  rw [mem_denseSet, isDenseElem_iff, withTop_nat_compl_eq, Set.mem_Ici]
  change (if x = 0 then (⊤ : WithTop ℕ) else 0) = 0 ↔ (1 : WithTop ℕ) ≤ x
  split_ifs with hx
  · subst hx
    simp
  · simp [one_le_of_ne_zero_withTop_nat hx]

/-- On `WithTop ℕ`, `denseSet (WithTop ℕ)` is an order filter (`Order.IsPFilter`). -/
theorem withTop_nat_isPFilter_denseSet :
    Order.IsPFilter (denseSet (WithTop ℕ)) := by
  rw [withTop_nat_denseSet]
  exact (Order.PFilter.principal (1 : WithTop ℕ)).isPFilter

/-- On `WithTop ℕ`, a filter is an ultrafilter if and only if it is a prime filter containing all
dense elements. -/
theorem withTop_nat_isMaximal_iff_isPrime_and_denseSet_subset (F : Order.PFilter (WithTop ℕ)) :
    PFilter.IsMaximal F ↔ F.IsPrime ∧ denseSet (WithTop ℕ) ⊆ (F : Set (WithTop ℕ)) := by
  rw [withTop_nat_isMaximal_pfilter_iff, withTop_nat_denseSet]
  refine ⟨fun hEq ↦ ?_, fun ⟨hPrime, hsub⟩ ↦ ?_⟩
  · subst hEq
    refine ⟨(withTop_nat_isPrime_pfilter_iff _).mpr ⟨1, one_ne_zero, rfl⟩, fun _ hx ↦ hx⟩
  · obtain ⟨a, ha0, rfl⟩ := (withTop_nat_isPrime_pfilter_iff F).mp hPrime
    have ha1 : a ≤ (1 : WithTop ℕ) :=
      Order.PFilter.mem_principal.mp (hsub (Set.mem_Ici.mpr le_rfl))
    exact congr_arg Order.PFilter.principal (le_antisymm ha1 (one_le_of_ne_zero_withTop_nat ha0))

/-- An order ideal of `WithTop ℕ` is a `*`-ideal if and only if it equals `Order.Ideal.principal 0`
or `Order.Ideal.principal ⊤`. -/
theorem withTop_nat_isStarIdeal_iff (I : Order.Ideal (WithTop ℕ)) :
    Ideal.IsStarIdeal I ↔ I = Order.Ideal.principal 0 ∨ I = Order.Ideal.principal ⊤ := by
  refine ⟨fun hStar ↦ ?_, ?_⟩
  · rcases withTop_nat_ideal_classification I with rfl | ⟨a, rfl⟩
    · exfalso
      have h1 : (1 : WithTop ℕ) ∈ withTopNatFiniteIdeal := by simp
      have hcc : ((1 : WithTop ℕ)ᶜ)ᶜ ∈ withTopNatFiniteIdeal := hStar.compl_compl_mem h1
      rw [withTop_nat_compl_eq (1 : WithTop ℕ), ite_eq_right one_ne_zero,
        withTop_nat_compl_eq 0, ite_eq_left rfl, mem_withTopNatFiniteIdeal] at hcc
      exact hcc rfl
    · rw [Ideal.isStarIdeal_principal_iff_isBooleanElem, ← mem_booleanSet,
        withTop_nat_booleanSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hStar
      rcases hStar with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (h0 | htop)
    · rw [h0, Ideal.isStarIdeal_principal_iff_isBooleanElem, ← mem_booleanSet,
        withTop_nat_booleanSet]
      exact Or.inl rfl
    · rw [htop, Ideal.isStarIdeal_principal_iff_isBooleanElem, ← mem_booleanSet,
        withTop_nat_booleanSet]
      exact Or.inr rfl

/-! ### Part 3: The 9-Element Non-Lattice Poset of Figure 2 (`Fig2Poset`) -/

/-- The 9-element non-lattice poset $P = \{0, a, b, c, d, e, f, g, 1\}$ with covering relations
$0 < a, b$, $a, b < c$, $c < d, e$, $d, e < f, g$, and $f, g < 1$. -/
inductive Fig2Poset : Type
  /-- Bottom element $0$. -/
  | zero
  /-- Atom and Boolean element $a$ below $c$. -/
  | a
  /-- Atom and Boolean element $b$ below $c$. -/
  | b
  /-- Least dense element $c$ above $a, b$ and below $d, e$. -/
  | c
  /-- Dense element $d$ above $c$ and below $f, g$. -/
  | d
  /-- Dense element $e$ above $c$ and below $f, g$. -/
  | e
  /-- Coatom $f$ above $d, e$ and below $1$. -/
  | f
  /-- Coatom $g$ above $d, e$ and below $1$. -/
  | g
  /-- Greatest element $1$. -/
  | one
  deriving DecidableEq

/-- Finite enumeration of `Fig2Poset`. -/
instance instFintypeFig2Poset : Fintype Fig2Poset where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .one}
  complete x := by cases x <;> simp

/-- Boolean decision table for the partial order on `Fig2Poset`. -/
def fig2LE : Fig2Poset → Fig2Poset → Bool
  | .zero, _ => true
  | .a, .a | .a, .c | .a, .d | .a, .e | .a, .f | .a, .g | .a, .one => true
  | .b, .b | .b, .c | .b, .d | .b, .e | .b, .f | .b, .g | .b, .one => true
  | .c, .c | .c, .d | .c, .e | .c, .f | .c, .g | .c, .one => true
  | .d, .d | .d, .f | .d, .g | .d, .one => true
  | .e, .e | .e, .f | .e, .g | .e, .one => true
  | .f, .f | .f, .one => true
  | .g, .g | .g, .one => true
  | .one, .one => true
  | _, _ => false

/-- Partial order on `Fig2Poset` generated by $0 < a, b < c < d, e < f, g < 1$. -/
instance instPartialOrderFig2Poset : PartialOrder Fig2Poset where
  le x y := fig2LE x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> revert y z <;> decide
  le_antisymm x y := by revert x y; decide

/-- Decidable `≤` relation on `Fig2Poset`. -/
instance instDecidableLEFig2Poset : DecidableLE Fig2Poset :=
  fun x y ↦ inferInstanceAs (Decidable (fig2LE x y = true))

/-- Decidable `<` relation on `Fig2Poset`. -/
instance instDecidableLTFig2Poset : DecidableLT Fig2Poset :=
  fun _ _ ↦ decidable_of_iff' _ lt_iff_le_not_ge

/-- Bottom element `⊥ = Fig2Poset.zero` on `Fig2Poset`. -/
instance instOrderBotFig2Poset : OrderBot Fig2Poset where
  bot := .zero
  bot_le _ := rfl

/-- In `Fig2Poset`, `⊥` equals `Fig2Poset.zero`. -/
@[simp]
theorem fig2_bot_eq : (⊥ : Fig2Poset) = .zero := rfl

/-- Pseudocomplementation on `Fig2Poset`: `zeroᶜ = one`, `aᶜ = b`, `bᶜ = a`, and
`cᶜ = dᶜ = eᶜ = fᶜ = gᶜ = oneᶜ = zero`. -/
instance instComplFig2Poset : Compl Fig2Poset where
  compl
    | .zero => .one
    | .a => .b
    | .b => .a
    | .c => .zero
    | .d => .zero
    | .e => .zero
    | .f => .zero
    | .g => .zero
    | .one => .zero

/-- In `Fig2Poset`, `topElem Fig2Poset` equals `Fig2Poset.one`. -/
@[simp]
theorem fig2_topElem_eq : topElem Fig2Poset = .one := rfl

/-- `Fig2Poset` is a pseudocomplemented poset under `ᶜ`. -/
instance instIsPseudocomplementedPosetFig2Poset : IsPseudocomplementedPoset Fig2Poset where
  le_compl_iff_lowerCone_eq_singleton_bot p x := by
    rw [lowerCone_eq_singleton_bot_iff_forall]
    revert x
    cases p <;> decide

/-- `Fig2Poset` is not a join-semilattice: `{d, e}` has no least upper bound. -/
theorem fig2_not_exists_isLUB_d_e :
    ¬ ∃ u : Fig2Poset, IsLUB {Fig2Poset.d, Fig2Poset.e} u :=
  not_exists_isLUB_pair (u₁ := .f) (u₂ := .g) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- `Fig2Poset` is not a meet-semilattice: `{f, g}` has no greatest lower bound. -/
theorem fig2_not_exists_isGLB_f_g :
    ¬ ∃ l : Fig2Poset, IsGLB {Fig2Poset.f, Fig2Poset.g} l :=
  not_exists_isGLB_pair (l₁ := .d) (l₂ := .e) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Every order ideal of `Fig2Poset` is principal. -/
theorem fig2_ideal_eq_principal (I : Order.Ideal Fig2Poset) :
    ∃ x : Fig2Poset, I = Order.Ideal.principal x :=
  (Order.Ideal.isPrincipal_iff I).mp (Ideal.isPrincipal_of_finite I)

/-- Every order filter of `Fig2Poset` is principal. -/
theorem fig2_pfilter_eq_principal (F : Order.PFilter Fig2Poset) :
    ∃ x : Fig2Poset, F = Order.PFilter.principal x :=
  (Order.PFilter.isPrincipal_iff F).mp (PFilter.isPrincipal_of_finite F)

/-- A principal ideal `(x]` of `Fig2Poset` is prime if and only if
`x ∈ {a, b, d, e, f, g}`. -/
theorem fig2_isPrime_principal_ideal_iff (x : Fig2Poset) :
    (Order.Ideal.principal x).IsPrime ↔ x ∈ ({.a, .b, .d, .e, .f, .g} : Set Fig2Poset) := by
  rw [isPrime_principal_ideal_iff_exists_compl_principal]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or, iff_false, iff_true] <;> decide

/-- A principal filter `[x)` of `Fig2Poset` is prime if and only if
`x ∈ {a, b, d, e, f, g}`. -/
theorem fig2_isPrime_principal_pfilter_iff (x : Fig2Poset) :
    (Order.PFilter.principal x).IsPrime ↔ x ∈ ({.a, .b, .d, .e, .f, .g} : Set Fig2Poset) := by
  rw [isPrime_principal_pfilter_iff_exists_compl_principal]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or, iff_false, iff_true] <;> decide

/-- A principal filter `[x)` of `Fig2Poset` is an ultrafilter (`PFilter.IsMaximal`) if
and only if `x ∈ {a, b}`. -/
theorem fig2_isMaximal_principal_pfilter_iff (x : Fig2Poset) :
    PFilter.IsMaximal (Order.PFilter.principal x) ↔ x ∈ ({.a, .b} : Set Fig2Poset) := by
  rw [isMaximal_principal_pfilter_iff_minimal_ne_bot, fig2_bot_eq]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or, iff_false, iff_true] <;> decide

/-- The set of Boolean elements of `Fig2Poset` is `{zero, a, b, one}`. -/
theorem fig2_booleanSet :
    booleanSet Fig2Poset = {.zero, .a, .b, .one} := by
  ext x
  rw [mem_booleanSet, isBooleanElem_iff]
  cases x <;> simp [Compl.compl]

/-- The set of dense elements of `Fig2Poset` is `Set.Ici Fig2Poset.c`. -/
theorem fig2_denseSet :
    denseSet Fig2Poset = Set.Ici Fig2Poset.c := by
  ext x
  rw [mem_denseSet, isDenseElem_iff, fig2_bot_eq, Set.mem_Ici]
  revert x
  decide

/-- On `Fig2Poset`, `denseSet Fig2Poset` is an order filter (`Order.IsPFilter`). -/
theorem fig2_isPFilter_denseSet :
    Order.IsPFilter (denseSet Fig2Poset) := by
  rw [fig2_denseSet]
  exact (Order.PFilter.principal Fig2Poset.c).isPFilter

/-- On `Fig2Poset`, a filter is an ultrafilter if and only if it is a prime filter containing
all dense elements. -/
theorem fig2_isMaximal_iff_isPrime_and_denseSet_subset (F : Order.PFilter Fig2Poset) :
    PFilter.IsMaximal F ↔ F.IsPrime ∧ denseSet Fig2Poset ⊆ (F : Set Fig2Poset) := by
  obtain ⟨x, rfl⟩ := fig2_pfilter_eq_principal F
  rw [fig2_isMaximal_principal_pfilter_iff, fig2_isPrime_principal_pfilter_iff, fig2_denseSet]
  change x ∈ ({.a, .b} : Set Fig2Poset) ↔
    x ∈ ({.a, .b, .d, .e, .f, .g} : Set Fig2Poset) ∧
      Order.PFilter.principal Fig2Poset.c ≤ Order.PFilter.principal x
  rw [Order.PFilter.principal_le_principal_iff]
  cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, or_true,
    true_or] <;> decide

/-- Concrete prime separation witness on `Fig2Poset`: `(c]` is not prime, `[e)` is a prime
filter disjoint from `(c]`, and `(d]` is a prime ideal containing `(c]` and disjoint from `[e)`. -/
theorem fig2_prime_separation_witness :
    ¬ (Order.Ideal.principal Fig2Poset.c).IsPrime ∧
      (Order.PFilter.principal Fig2Poset.e).IsPrime ∧
      Disjoint (Order.Ideal.principal Fig2Poset.c : Set Fig2Poset)
        (Order.PFilter.principal Fig2Poset.e : Set Fig2Poset) ∧
      (Order.Ideal.principal Fig2Poset.d).IsPrime ∧
      Order.Ideal.principal Fig2Poset.c ≤ Order.Ideal.principal Fig2Poset.d ∧
      Disjoint (Order.Ideal.principal Fig2Poset.d : Set Fig2Poset)
        (Order.PFilter.principal Fig2Poset.e : Set Fig2Poset) := by
  refine ⟨by rw [fig2_isPrime_principal_ideal_iff]; simp,
    (fig2_isPrime_principal_pfilter_iff .e).mpr (by simp),
    disjoint_principal_ideal_pfilter_iff.mpr (by decide),
    (fig2_isPrime_principal_ideal_iff .d).mpr (by simp),
    Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr (by decide)),
    disjoint_principal_ideal_pfilter_iff.mpr (by decide)⟩

/-- A principal ideal `(x]` of `Fig2Poset` is a `*`-ideal if and only if
`x ∈ {zero, a, b, one}`. -/
theorem fig2_isStarIdeal_principal_iff (x : Fig2Poset) :
    Ideal.IsStarIdeal (Order.Ideal.principal x) ↔
      x ∈ ({.zero, .a, .b, .one} : Set Fig2Poset) := by
  rw [Ideal.isStarIdeal_principal_iff_isBooleanElem, ← mem_booleanSet, fig2_booleanSet]

/-- Statement discrepancy witness on `Fig2Poset`: the principal filter `[c)` is proper and
contains `denseSet Fig2Poset`, yet does not satisfy `IsStarPartition` because neither `a` nor
`aᶜ = b` belongs to `[c)`. -/
theorem fig2_erratum_proper_denseSet_subset_not_isStarPartition :
    (Order.PFilter.principal Fig2Poset.c).IsProper ∧
      denseSet Fig2Poset ⊆ (Order.PFilter.principal Fig2Poset.c : Set Fig2Poset) ∧
      ¬ IsStarPartition (Order.PFilter.principal Fig2Poset.c : Set Fig2Poset) := by
  refine ⟨(isProper_principal_pfilter_iff_ne_bot Fig2Poset.c).mpr Fig2Poset.noConfusion, ?_, ?_⟩
  · rw [fig2_denseSet]
    exact fun _ hx ↦ hx
  · rw [isStarPartition_iff_mem_iff_compl_notMem]
    intro h
    have ha := h .a
    simp only [SetLike.mem_coe, Order.PFilter.mem_principal] at ha
    revert ha
    decide

end Papers.arxiv_2202_03166
