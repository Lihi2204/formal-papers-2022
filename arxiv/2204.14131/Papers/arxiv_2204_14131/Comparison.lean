module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.Probability
public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.Semilattice.Congruence

/-!
# Comparison with Symbolic Boolean Algebras of Conditionals `C(A)`

This module formalizes Section 6 (`\label{secComparison}`) and Appendix A3 of Tommaso Flaminio,
Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo, *"Compound conditionals as random quantities and
Boolean algebras"* (`arXiv:2204.14131`):

1. **Symbolic Boolean algebra of conditionals `C(A)` (Definition 6.1, `(R1)–(R4)`, `(C1)–(C5)`)**:
   `CondEventAlgebra A` defined as the quotient of `FreeBooleanAlgebra (BasicCond A)` modulo the
   smallest order ideal `condCongruenceIdeal A` realizing axioms `(C1)–(C5)`, together with
   requirements `(R1)–(R4)`, fiber homomorphisms `condFiberHom b`, and universal descent
   `CondEventAlgebra.lift`.
2. **Atom partition and order isomorphism `T(A) \simeq_o C(A)` (Theorem 6.2, Corollary 6.3)**:
   constructive proofs that `\bigvee_\pi [\omega_\pi]_{\mathfrak{C}} = \top` and that every
   `[\omega_\pi]_{\mathfrak{C}}` decides every term `t` according to `evalLex \pi t`, yielding
   the exact isomorphism `condRandOrderIsoCondEvent : CondRandAlgebra A ≃o CondEventAlgebra A` and
   the atom characterization `isAtom_condRandAlgebra_iff` / `isAtom_condEventAlgebra_iff`.

## Main declarations

- `Papers.«arxiv-2204.14131».IsCondRelGen`, `Papers.«arxiv-2204.14131».condCongruenceIdeal`,
  `Papers.«arxiv-2204.14131».CondEventAlgebra`, `Papers.«arxiv-2204.14131».CondEventAlgebra.mkTerm`,
  `Papers.«arxiv-2204.14131».CondEventAlgebra.mkBasic`,
  `Papers.«arxiv-2204.14131».CondEventAlgebra.lift`,
  `Papers.«arxiv-2204.14131».CondEventAlgebra.condFiberHom`
- `Papers.«arxiv-2204.14131».condEventOrderIsoCondRand`,
  `Papers.«arxiv-2204.14131».condRandOrderIsoCondEvent` (Corollary 6.3)
- `Papers.«arxiv-2204.14131».isAtom_condRandAlgebra_iff`,
  `Papers.«arxiv-2204.14131».isAtom_condEventAlgebra_iff` (Theorem 6.2)

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 6, `(R1)–(R4)`, `(C1)–(C5)`, and Definition 6.1 (`\label{def:BAC}`, lines 1126–1161):
    `IsCondRelGen`, `condCongruenceIdeal`, `CondEventAlgebra`, `CondEventAlgebra.lift`, `(C1)–(C5)`,
    `(R1)–(R4)`.
  - Section 6, Theorem 6.2 (`\label{thmAtomsTA}`, lines 1176–1195): `isAtom_condRandAlgebra_iff`,
    `isAtom_condEventAlgebra_iff`.
  - Section 6, Corollary 6.3 (`\label{mainSec5}`, lines 1203–1208): `condRandOrderIsoCondEvent`.
-/

public section

namespace Papers.arxiv_2204_14131

open scoped symmDiff

/-! ### The Boolean algebra of conditionals `C(A)` (Definition 6.1) -/

section CondEventAlgebraDef

/-- Generating symmetric differences for the congruence `\equiv_{\mathfrak{C}}` on
`\mathrm{Free}(A \mid A')`, enforcing the five conditional congruence axioms. -/
inductive IsCondRelGen {A : Type*} [BooleanAlgebra A] :
    FreeBooleanAlgebra (BasicCond A) → Prop
  | c1 (b : NonBot A) :
      IsCondRelGen (FreeBooleanAlgebra.of (b.1, b))ᶜ
  | c2 (a₁ a₂ : A) (b : NonBot A) :
      IsCondRelGen ((FreeBooleanAlgebra.of (a₁, b) ⊓ FreeBooleanAlgebra.of (a₂, b)) ∆
        FreeBooleanAlgebra.of (a₁ ⊓ a₂, b))
  | c3 (a : A) (b : NonBot A) :
      IsCondRelGen ((FreeBooleanAlgebra.of (a, b))ᶜ ∆ FreeBooleanAlgebra.of (aᶜ, b))
  | c4 (a : A) (b : NonBot A) :
      IsCondRelGen (FreeBooleanAlgebra.of (a ⊓ b.1, b) ∆ FreeBooleanAlgebra.of (a, b))
  | c5 {a : A} {b c : NonBot A} (hab : a ≤ b.1) (hbc : b.1 ≤ c.1) :
      IsCondRelGen ((FreeBooleanAlgebra.of (a, b) ⊓ FreeBooleanAlgebra.of (b.1, c)) ∆
        FreeBooleanAlgebra.of (a, c))

/-- Generating subset (pointed at `⊥`) for the congruence ideal of `\mathcal{C}(\mathbf{A})`. -/
noncomputable def condRelSet (A : Type*) [BooleanAlgebra A] :
    Set (FreeBooleanAlgebra (BasicCond A)) :=
  insert ⊥ {x | IsCondRelGen x}

lemma condRelSet_nonempty (A : Type*) [BooleanAlgebra A] : (condRelSet A).Nonempty :=
  ⟨⊥, Set.mem_insert _ _⟩

/-- The smallest order ideal in `\mathrm{Free}(A \mid A')` enforcing the conditional congruence
axioms. -/
noncomputable def condCongruenceIdeal (A : Type*) [BooleanAlgebra A] :
    Order.Ideal (FreeBooleanAlgebra (BasicCond A)) :=
  Order.Ideal.span (condRelSet A) (condRelSet_nonempty A)

/-- The Boolean algebra of conditionals
`\mathcal{C}(\mathbf{A}) = \mathrm{Free}(A \mid A') / {\equiv_{\mathfrak{C}}}`. -/
abbrev CondEventAlgebra (A : Type*) [BooleanAlgebra A] : Type _ :=
  (condCongruenceIdeal A).BooleanQuotient

namespace CondEventAlgebra

variable {A : Type*} [BooleanAlgebra A]

/-- Canonical quotient map `CondTerm A → CondEventAlgebra A`. -/
noncomputable def mkTerm (t : CondTerm A) : CondEventAlgebra A :=
  (condCongruenceIdeal A).mkBooleanQuotient (FreeBooleanAlgebra.mk t)

/-- Class `[(a \mid b)]_{\mathfrak{C}}` of a basic conditional `(a \mid b)` in `C(A)`. -/
noncomputable def mkBasic (a : A) (b : NonBot A) : CondEventAlgebra A :=
  mkTerm (basicTerm a b)

lemma mkTerm_def (t : CondTerm A) :
    mkTerm t = (condCongruenceIdeal A).mkBooleanQuotient (FreeBooleanAlgebra.mk t) := by rfl

lemma mkBasic_def (a : A) (b : NonBot A) : mkBasic a b = mkTerm (basicTerm a b) := by rfl

@[simp] theorem mkTerm_bot : mkTerm (.bot : CondTerm A) = ⊥ := by
  rw [mkTerm_def, FreeBooleanAlgebra.mk_bot,
    map_bot (condCongruenceIdeal A).mkBooleanQuotient]

@[simp] theorem mkTerm_top : mkTerm (.top : CondTerm A) = ⊤ := by
  rw [mkTerm_def, FreeBooleanAlgebra.mk_top,
    map_top (condCongruenceIdeal A).mkBooleanQuotient]

@[simp] theorem mkTerm_compl (t : CondTerm A) : mkTerm (.compl t) = (mkTerm t)ᶜ := by
  rw [mkTerm_def, FreeBooleanAlgebra.mk_compl,
    map_compl' (condCongruenceIdeal A).mkBooleanQuotient, mkTerm_def]

private lemma mkQuot_inf (x y : FreeBooleanAlgebra (BasicCond A)) :
    (condCongruenceIdeal A).mkBooleanQuotient (x ⊓ y) =
      (condCongruenceIdeal A).mkBooleanQuotient x ⊓
        (condCongruenceIdeal A).mkBooleanQuotient y :=
  (condCongruenceIdeal A).mkBooleanQuotient.map_inf' x y

private lemma mkQuot_sup (x y : FreeBooleanAlgebra (BasicCond A)) :
    (condCongruenceIdeal A).mkBooleanQuotient (x ⊔ y) =
      (condCongruenceIdeal A).mkBooleanQuotient x ⊔
        (condCongruenceIdeal A).mkBooleanQuotient y :=
  (condCongruenceIdeal A).mkBooleanQuotient.map_sup' x y

@[simp] theorem mkTerm_inf (t₁ t₂ : CondTerm A) : mkTerm (.inf t₁ t₂) = mkTerm t₁ ⊓ mkTerm t₂ := by
  rw [mkTerm_def, FreeBooleanAlgebra.mk_inf, mkQuot_inf, mkTerm_def, mkTerm_def]

@[simp] theorem mkTerm_sup (t₁ t₂ : CondTerm A) : mkTerm (.sup t₁ t₂) = mkTerm t₁ ⊔ mkTerm t₂ := by
  rw [mkTerm_def, FreeBooleanAlgebra.mk_sup, mkQuot_sup, mkTerm_def, mkTerm_def]

@[simp] theorem mkTerm_basicTerm (a : A) (b : NonBot A) :
    mkTerm (basicTerm a b) = mkBasic a b := by rfl

theorem mkTerm_surjective : Function.Surjective (mkTerm (A := A)) :=
  (Order.Ideal.mkBooleanQuotient_surjective _).comp FreeBooleanAlgebra.mk_surjective

theorem ind {motive : CondEventAlgebra A → Prop} (h : ∀ t : CondTerm A, motive (mkTerm t))
    (x : CondEventAlgebra A) : motive x := by
  obtain ⟨t, rfl⟩ := mkTerm_surjective x
  exact h t

private theorem mem_condCongruenceIdeal_of_gen {x : FreeBooleanAlgebra (BasicCond A)}
    (hx : IsCondRelGen x) : x ∈ condCongruenceIdeal A :=
  Order.Ideal.subset_span (condRelSet_nonempty A) (Set.mem_insert_of_mem ⊥ hx)

private theorem mkBasic_eq_mkQuotient_of (a : A) (b : NonBot A) :
    mkBasic a b = (condCongruenceIdeal A).mkBooleanQuotient (FreeBooleanAlgebra.of (a, b)) := by
  rw [mkBasic_def, mkTerm_def, basicTerm_def, FreeBooleanAlgebra.of_def]

/-- Top-identity relation `[(b \mid b)]_{\mathfrak{C}} = \top` in `\mathcal{C}(\mathbf{A})`. -/
@[simp] theorem mkBasic_self (b : NonBot A) : mkBasic b.1 b = ⊤ := by
  rw [mkBasic_eq_mkQuotient_of, Order.Ideal.mkBooleanQuotient_eq_top_iff]
  exact mem_condCongruenceIdeal_of_gen (.c1 b)

/-- Same-antecedent conjunction relation
`[(a_1 \mid b)]_{\mathfrak{C}} \sqcap [(a_2 \mid b)]_{\mathfrak{C}} =`
`[(a_1 \sqcap a_2 \mid b)]_{\mathfrak{C}}` in `\mathcal{C}(\mathbf{A})`. -/
theorem mkBasic_inf_same_antecedent (a₁ a₂ : A) (b : NonBot A) :
    mkBasic a₁ b ⊓ mkBasic a₂ b = mkBasic (a₁ ⊓ a₂) b := by
  rw [mkBasic_eq_mkQuotient_of, mkBasic_eq_mkQuotient_of, mkBasic_eq_mkQuotient_of,
    ← mkQuot_inf, Order.Ideal.mkBooleanQuotient_eq_iff]
  exact mem_condCongruenceIdeal_of_gen (.c2 a₁ a₂ b)

/-- Complementation relation `[(a \mid b)]_{\mathfrak{C}}ᶜ = [(\bar{a} \mid b)]_{\mathfrak{C}}`
in `\mathcal{C}(\mathbf{A})`. -/
theorem compl_mkBasic (a : A) (b : NonBot A) : (mkBasic a b)ᶜ = mkBasic aᶜ b := by
  rw [mkBasic_eq_mkQuotient_of, mkBasic_eq_mkQuotient_of,
    ← map_compl' (condCongruenceIdeal A).mkBooleanQuotient, Order.Ideal.mkBooleanQuotient_eq_iff]
  exact mem_condCongruenceIdeal_of_gen (.c3 a b)

/-- Consequent-antecedent absorption relation
`[(a \sqcap b \mid b)]_{\mathfrak{C}} = [(a \mid b)]_{\mathfrak{C}}` in
`\mathcal{C}(\mathbf{A})`. -/
@[simp] theorem mkBasic_inf_antecedent (a : A) (b : NonBot A) :
    mkBasic (a ⊓ b.1) b = mkBasic a b := by
  rw [mkBasic_eq_mkQuotient_of, mkBasic_eq_mkQuotient_of, Order.Ideal.mkBooleanQuotient_eq_iff]
  exact mem_condCongruenceIdeal_of_gen (.c4 a b)

/-- Restricted chaining relation: if `a \le b \le c`, then
`[(a \mid b)]_{\mathfrak{C}} \sqcap [(b \mid c)]_{\mathfrak{C}} = [(a \mid c)]_{\mathfrak{C}}`
in `\mathcal{C}(\mathbf{A})`. -/
theorem mkBasic_inf_chain {a : A} {b c : NonBot A} (hab : a ≤ b.1) (hbc : b.1 ≤ c.1) :
    mkBasic a b ⊓ mkBasic b.1 c = mkBasic a c := by
  rw [mkBasic_eq_mkQuotient_of, mkBasic_eq_mkQuotient_of, mkBasic_eq_mkQuotient_of,
    ← mkQuot_inf, Order.Ideal.mkBooleanQuotient_eq_iff]
  exact mem_condCongruenceIdeal_of_gen (.c5 hab hbc)

/-- Bottom-identity relation `[(\bar{b} \mid b)]_{\mathfrak{C}} = \bot` in
`\mathcal{C}(\mathbf{A})`. -/
@[simp] theorem mkBasic_compl_self (b : NonBot A) : mkBasic b.1ᶜ b = ⊥ := by
  rw [← compl_mkBasic, mkBasic_self, compl_top]

@[simp] theorem mkBasic_top (b : NonBot A) : mkBasic ⊤ b = ⊤ := by
  rw [← mkBasic_inf_antecedent ⊤ b, top_inf_eq, mkBasic_self]

@[simp] theorem mkBasic_bot (b : NonBot A) : mkBasic ⊥ b = ⊥ := by
  rw [← compl_top, ← compl_mkBasic, mkBasic_top, compl_top]

theorem mkBasic_sup_same_antecedent (a₁ a₂ : A) (b : NonBot A) :
    mkBasic (a₁ ⊔ a₂) b = mkBasic a₁ b ⊔ mkBasic a₂ b := by
  rw [← compl_compl (a₁ ⊔ a₂), ← compl_mkBasic, compl_sup, ← mkBasic_inf_same_antecedent,
    ← compl_mkBasic, ← compl_mkBasic, compl_inf, compl_compl, compl_compl]

/-- Fixed-antecedent fiber homomorphism: for every `b \in A'`,
`a \mapsto [(a \mid b)]_{\mathfrak{C}}` is a bounded lattice homomorphism
`A → CondEventAlgebra A`. -/
noncomputable def condFiberHom (b : NonBot A) : BoundedLatticeHom A (CondEventAlgebra A) where
  toFun a := mkBasic a b
  map_sup' a₁ a₂ := mkBasic_sup_same_antecedent a₁ a₂ b
  map_inf' a₁ a₂ := (mkBasic_inf_same_antecedent a₁ a₂ b).symm
  map_top' := mkBasic_top b
  map_bot' := mkBasic_bot b

@[simp] theorem condFiberHom_apply (b : NonBot A) (a : A) : condFiberHom b a = mkBasic a b := by
  rfl

private lemma lift_inf_eq {B : Type*} [BooleanAlgebra B] (v : BasicCond A → B)
    (x y : FreeBooleanAlgebra (BasicCond A)) :
    FreeBooleanAlgebra.lift v (x ⊓ y) =
      FreeBooleanAlgebra.lift v x ⊓ FreeBooleanAlgebra.lift v y :=
  (FreeBooleanAlgebra.lift v).map_inf' x y

private lemma lift_symmDiff_eq_bot {B : Type*} [BooleanAlgebra B] (v : BasicCond A → B)
    {x y : FreeBooleanAlgebra (BasicCond A)}
    (h : FreeBooleanAlgebra.lift v x = FreeBooleanAlgebra.lift v y) :
    FreeBooleanAlgebra.lift v (x ∆ y) = ⊥ := by
  have hs : FreeBooleanAlgebra.lift v (x ∆ y) =
      FreeBooleanAlgebra.lift v x ∆ FreeBooleanAlgebra.lift v y :=
    map_symmDiff' (FreeBooleanAlgebra.lift v) x y
  rw [hs, h, symmDiff_self]

/-- Universal mapping property of `CondEventAlgebra A`: any valuation `v : BasicCond A → B` into a
Boolean algebra `B` satisfying the five conditional congruence axioms factors uniquely through a
bounded lattice homomorphism `CondEventAlgebra A → B`. -/
noncomputable def lift {B : Type*} [BooleanAlgebra B] (v : BasicCond A → B)
    (hc1 : ∀ b : NonBot A, v (b.1, b) = ⊤)
    (hc2 : ∀ a₁ a₂ : A, ∀ b : NonBot A, v (a₁, b) ⊓ v (a₂, b) = v (a₁ ⊓ a₂, b))
    (hc3 : ∀ a : A, ∀ b : NonBot A, (v (a, b))ᶜ = v (aᶜ, b))
    (hc4 : ∀ a : A, ∀ b : NonBot A, v (a ⊓ b.1, b) = v (a, b))
    (hc5 : ∀ {a : A} {b c : NonBot A}, a ≤ b.1 → b.1 ≤ c.1 → v (a, b) ⊓ v (b.1, c) = v (a, c)) :
    BoundedLatticeHom (CondEventAlgebra A) B :=
  (condCongruenceIdeal A).liftBooleanQuotient (FreeBooleanAlgebra.lift v) fun x hx ↦ by
    have hle : condCongruenceIdeal A ≤ (FreeBooleanAlgebra.lift v).kerIdeal := by
      rw [condCongruenceIdeal, Order.Ideal.span_le_iff]
      rintro y (rfl | hy)
      · exact (FreeBooleanAlgebra.lift v).kerIdeal.bot_mem
      · rw [SetLike.mem_coe, BoundedLatticeHom.mem_kerIdeal]
        cases hy with
        | c1 b =>
          rw [map_compl' (FreeBooleanAlgebra.lift v), FreeBooleanAlgebra.lift_of, hc1 b, compl_top]
        | c2 a₁ a₂ b =>
          refine lift_symmDiff_eq_bot v ?_
          rw [lift_inf_eq, FreeBooleanAlgebra.lift_of, FreeBooleanAlgebra.lift_of,
            FreeBooleanAlgebra.lift_of, hc2 a₁ a₂ b]
        | c3 a b =>
          refine lift_symmDiff_eq_bot v ?_
          rw [map_compl' (FreeBooleanAlgebra.lift v), FreeBooleanAlgebra.lift_of,
            FreeBooleanAlgebra.lift_of, hc3 a b]
        | c4 a b =>
          refine lift_symmDiff_eq_bot v ?_
          rw [FreeBooleanAlgebra.lift_of, FreeBooleanAlgebra.lift_of, hc4 a b]
        | c5 hab hbc =>
          refine lift_symmDiff_eq_bot v ?_
          rw [lift_inf_eq, FreeBooleanAlgebra.lift_of, FreeBooleanAlgebra.lift_of,
            FreeBooleanAlgebra.lift_of, hc5 hab hbc]
    exact BoundedLatticeHom.mem_kerIdeal.mp (hle hx)

@[simp] theorem lift_mkTerm {B : Type*} [BooleanAlgebra B] (v : BasicCond A → B)
    (hc1 : ∀ b : NonBot A, v (b.1, b) = ⊤)
    (hc2 : ∀ a₁ a₂ : A, ∀ b : NonBot A, v (a₁, b) ⊓ v (a₂, b) = v (a₁ ⊓ a₂, b))
    (hc3 : ∀ a : A, ∀ b : NonBot A, (v (a, b))ᶜ = v (aᶜ, b))
    (hc4 : ∀ a : A, ∀ b : NonBot A, v (a ⊓ b.1, b) = v (a, b))
    (hc5 : ∀ {a : A} {b c : NonBot A}, a ≤ b.1 → b.1 ≤ c.1 → v (a, b) ⊓ v (b.1, c) = v (a, c))
    (t : CondTerm A) :
    lift v hc1 hc2 hc3 hc4 hc5 (mkTerm t) = t.evalBA v := by
  rw [mkTerm_def, lift, Order.Ideal.liftBooleanQuotient_mk, FreeBooleanAlgebra.lift_mk]

@[simp] theorem lift_mkBasic {B : Type*} [BooleanAlgebra B] (v : BasicCond A → B)
    (hc1 : ∀ b : NonBot A, v (b.1, b) = ⊤)
    (hc2 : ∀ a₁ a₂ : A, ∀ b : NonBot A, v (a₁, b) ⊓ v (a₂, b) = v (a₁ ⊓ a₂, b))
    (hc3 : ∀ a : A, ∀ b : NonBot A, (v (a, b))ᶜ = v (aᶜ, b))
    (hc4 : ∀ a : A, ∀ b : NonBot A, v (a ⊓ b.1, b) = v (a, b))
    (hc5 : ∀ {a : A} {b c : NonBot A}, a ≤ b.1 → b.1 ≤ c.1 → v (a, b) ⊓ v (b.1, c) = v (a, c))
    (a : A) (b : NonBot A) :
    lift v hc1 hc2 hc3 hc4 hc5 (mkBasic a b) = v (a, b) := by
  rw [mkBasic_def, lift_mkTerm, basicTerm_def, FreeBooleanAlgebra.Term.evalBA_var]

end CondEventAlgebra

end CondEventAlgebraDef

/-! ### Atom partition, dichotomy, and `T(A) ≃o C(A)` (Theorem 6.1, Corollary 6.2) -/

section ComparisonIso

private lemma inf_finset_sup {B ι : Type*} [BooleanAlgebra B] (x : B) (s : Finset ι)
    (f : ι → B) : x ⊓ s.sup f = s.sup fun i ↦ x ⊓ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sup_insert, inf_sup_left, ih]

private lemma finset_sup_inf {B ι : Type*} [BooleanAlgebra B] (s : Finset ι) (f : ι → B)
    (x : B) : s.sup f ⊓ x = s.sup fun i ↦ f i ⊓ x := by
  rw [inf_comm, inf_finset_sup]
  refine Finset.sup_congr rfl fun i _ ↦ inf_comm _ _

private lemma orderOmegaTerm_tail_cons {A : Type*} [BooleanAlgebra A] {m : ℕ}
    {S : Finset (Atom A)} (w : {x : Atom A // x ∈ S}) (τ : AtomOrder (eraseAtom S w.1) m) :
    orderOmegaTerm (tailOrder (consOrder w τ)) = orderOmegaTerm τ :=
  orderOmegaTerm_congr_order _ _ fun j ↦ by rw [tailOrder_apply_val, consOrder_succ_val]

private lemma sup_mkTerm_orderOmegaTerm {A : Type*} [BooleanAlgebra A] [Finite A] :
    ∀ (m : ℕ) (S : Finset (Atom A)), S.card = m →
      let _ : Fintype (AtomOrder S m) := Fintype.ofFinite (AtomOrder S m)
      (Finset.univ : Finset (AtomOrder S m)).sup
        (fun σ ↦ CondEventAlgebra.mkTerm (orderOmegaTerm σ)) = ⊤
  | 0, S, hS => by
    dsimp only
    let _ : Fintype (AtomOrder S 0) := Fintype.ofFinite (AtomOrder S 0)
    have h0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst h0
    let σ₀ : AtomOrder (∅ : Finset (Atom A)) 0 :=
      { toFun := fun i ↦ Fin.elim0 i
        invFun := fun x ↦ absurd x.2 (Finset.notMem_empty x.1)
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ absurd x.2 (Finset.notMem_empty x.1) }
    refine le_antisymm le_top ?_
    have heq : CondEventAlgebra.mkTerm (orderOmegaTerm σ₀) = ⊤ := by
      rw [orderOmegaTerm_zero, CondEventAlgebra.mkTerm_top]
    rw [← heq]
    exact Finset.le_sup (f := fun σ : AtomOrder (∅ : Finset (Atom A)) 0 ↦
      CondEventAlgebra.mkTerm (orderOmegaTerm σ)) (Finset.mem_univ σ₀)
  | 1, S, hS => by
    dsimp only
    let _ : Fintype (AtomOrder S 1) := Fintype.ofFinite (AtomOrder S 1)
    have hc : Fintype.card {x : Atom A // x ∈ S} = 1 := by simp [hS]
    let σ₀ : AtomOrder S 1 := (Fintype.equivFinOfCardEq hc).symm
    refine le_antisymm le_top ?_
    have heq : CondEventAlgebra.mkTerm (orderOmegaTerm σ₀) = ⊤ := by
      rw [orderOmegaTerm_one, CondEventAlgebra.mkTerm_top]
    rw [← heq]
    exact Finset.le_sup (f := fun σ : AtomOrder S 1 ↦
      CondEventAlgebra.mkTerm (orderOmegaTerm σ)) (Finset.mem_univ σ₀)
  | 2, S, hS => by
    dsimp only
    let _ : Fintype (AtomOrder S 2) := Fintype.ofFinite (AtomOrder S 2)
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hevS : S.sup Subtype.val ≠ ⊥ := by
      obtain ⟨w, hw⟩ := hne
      exact fun hbot ↦
        w.2.ne_bot (le_bot_iff.mp ((Finset.le_sup (f := Subtype.val) hw).trans hbot.le))
    let evS : NonBot A := ⟨S.sup Subtype.val, hevS⟩
    refine le_antisymm le_top ?_
    have htop_hom : (⊤ : CondEventAlgebra A) =
        (Finset.univ : Finset {x : Atom A // x ∈ S}).sup
          (fun w ↦ CondEventAlgebra.mkBasic w.1.1 evS) := by
      have hsup : (Finset.univ : Finset {x : Atom A // x ∈ S}).sup (fun w ↦ w.1.1) = evS.1 := by
        refine le_antisymm (Finset.sup_le fun w _ ↦ Finset.le_sup (f := Subtype.val) w.2) ?_
        refine Finset.sup_le fun w hw ↦
          Finset.le_sup (f := fun u : {x : Atom A // x ∈ S} ↦ u.1.1) (Finset.mem_univ ⟨w, hw⟩)
      have h1 : (⊤ : CondEventAlgebra A) = CondEventAlgebra.condFiberHom evS evS.1 := by
        simp [CondEventAlgebra.condFiberHom_apply]
      rw [h1, ← hsup, map_finset_sup (CondEventAlgebra.condFiberHom evS)]
      rfl
    rw [htop_hom]
    refine Finset.sup_le fun w _ ↦ ?_
    have hcard1 : Fintype.card {x : Atom A // x ∈ eraseAtom S w.1} = 1 := by
      simp [card_eraseAtom_of_mem w.2, hS]
    let τ : AtomOrder (eraseAtom S w.1) 1 := (Fintype.equivFinOfCardEq hcard1).symm
    let σ : AtomOrder S 2 := consOrder w τ
    have hrem : remEvent σ 0 = evS := Subtype.ext ((coe_remEvent σ 0).trans (remVal_zero_eq_sup σ))
    have hω : CondEventAlgebra.mkTerm (orderOmegaTerm σ) = CondEventAlgebra.mkBasic w.1.1 evS := by
      rw [orderOmegaTerm_two, consOrder_zero_val, hrem, CondEventAlgebra.mkTerm_basicTerm]
    rw [← hω]
    exact Finset.le_sup (f := fun σ' : AtomOrder S 2 ↦
      CondEventAlgebra.mkTerm (orderOmegaTerm σ')) (Finset.mem_univ σ)
  | k + 3, S, hS => by
    dsimp only
    let _ : Fintype (AtomOrder S (k + 3)) := Fintype.ofFinite (AtomOrder S (k + 3))
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hevS : S.sup Subtype.val ≠ ⊥ := by
      obtain ⟨w, hw⟩ := hne
      exact fun hbot ↦
        w.2.ne_bot (le_bot_iff.mp ((Finset.le_sup (f := Subtype.val) hw).trans hbot.le))
    let evS : NonBot A := ⟨S.sup Subtype.val, hevS⟩
    refine le_antisymm le_top ?_
    have htop_hom : (⊤ : CondEventAlgebra A) =
        (Finset.univ : Finset {x : Atom A // x ∈ S}).sup
          (fun w ↦ CondEventAlgebra.mkBasic w.1.1 evS) := by
      have hsup : (Finset.univ : Finset {x : Atom A // x ∈ S}).sup (fun w ↦ w.1.1) = evS.1 := by
        refine le_antisymm (Finset.sup_le fun w _ ↦ Finset.le_sup (f := Subtype.val) w.2) ?_
        refine Finset.sup_le fun w hw ↦
          Finset.le_sup (f := fun u : {x : Atom A // x ∈ S} ↦ u.1.1) (Finset.mem_univ ⟨w, hw⟩)
      have h1 : (⊤ : CondEventAlgebra A) = CondEventAlgebra.condFiberHom evS evS.1 := by
        simp [CondEventAlgebra.condFiberHom_apply]
      rw [h1, ← hsup, map_finset_sup (CondEventAlgebra.condFiberHom evS)]
      rfl
    rw [htop_hom]
    refine Finset.sup_le fun w _ ↦ ?_
    let S' := eraseAtom S w.1
    have hS' : S'.card = k + 2 := by rw [card_eraseAtom_of_mem w.2, hS]; omega
    let _ : Fintype (AtomOrder S' (k + 2)) := Fintype.ofFinite (AtomOrder S' (k + 2))
    have hih := sup_mkTerm_orderOmegaTerm (k + 2) S' hS'
    have hle_w : CondEventAlgebra.mkBasic w.1.1 evS =
        (Finset.univ : Finset (AtomOrder S' (k + 2))).sup fun τ ↦
          CondEventAlgebra.mkBasic w.1.1 evS ⊓ CondEventAlgebra.mkTerm (orderOmegaTerm τ) := by
      rw [← inf_finset_sup, hih, inf_top_eq]
    rw [hle_w]
    refine Finset.sup_le fun τ _ ↦ ?_
    let σ : AtomOrder S (k + 3) := consOrder w τ
    have hrem : remEvent σ 0 = evS := Subtype.ext ((coe_remEvent σ 0).trans (remVal_zero_eq_sup σ))
    have hω : CondEventAlgebra.mkTerm (orderOmegaTerm σ) =
        CondEventAlgebra.mkBasic w.1.1 evS ⊓ CondEventAlgebra.mkTerm (orderOmegaTerm τ) := by
      rw [orderOmegaTerm_succ_two, CondEventAlgebra.mkTerm_inf, CondEventAlgebra.mkTerm_basicTerm,
        orderOmegaTerm_tail_cons w τ, hrem, congrArg Subtype.val (consOrder_zero_val w τ)]
    rw [← hω]
    exact Finset.le_sup (f := fun σ' : AtomOrder S (k + 3) ↦
      CondEventAlgebra.mkTerm (orderOmegaTerm σ')) (Finset.mem_univ σ)

/-- Step A: the canonical atom-chain classes `mkTerm (\omega_\pi)` join to `\top` in
`\mathcal{C}(\mathbf{A})`. -/
theorem sup_mkTerm_omegaTerm_eq_top {A : Type*} [BooleanAlgebra A] [Finite A] :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    (Finset.univ : Finset (AtomPerm A)).sup
      (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π)) = ⊤ := by
  intro _
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  let S := BooleanAlgebra.atomsBelow (⊤ : A)
  have hS : S.card = Nat.card (Atom A) := by
    have htop : S = Finset.univ := by ext w; simp [S]
    rw [htop, Finset.card_univ, Nat.card_eq_fintype_card]
  let _ : Fintype (AtomOrder S (Nat.card (Atom A))) :=
    Fintype.ofFinite (AtomOrder S (Nat.card (Atom A)))
  have hsup := sup_mkTerm_orderOmegaTerm (Nat.card (Atom A)) S hS
  refine le_antisymm le_top ?_
  rw [← hsup]
  refine Finset.sup_le fun σ _ ↦ ?_
  have heq : CondEventAlgebra.mkTerm (orderOmegaTerm σ) =
      CondEventAlgebra.mkTerm (omegaTerm σ.toAtomPerm) := by
    rw [omegaTerm_def, AtomOrder.toAtomPerm_toAtomOrder]
  rw [heq]
  exact Finset.le_sup (f := fun π : AtomPerm A ↦
    CondEventAlgebra.mkTerm (omegaTerm π)) (Finset.mem_univ σ.toAtomPerm)

private lemma mkTerm_orderOmegaTerm_le {A : Type*} [BooleanAlgebra A] :
    ∀ {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m), i.1 + 1 < m →
      CondEventAlgebra.mkTerm (orderOmegaTerm σ) ≤
        CondEventAlgebra.mkBasic (σ i).1.1 (remEvent σ i)
  | 0, _, _, i, hi => Fin.elim0 i
  | 1, _, _, i, hi => by omega
  | 2, _, σ, i, hi => by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rw [orderOmegaTerm_two, CondEventAlgebra.mkTerm_basicTerm]
  | k + 3, _, σ, i, hi => by
    cases i using Fin.cases with
    | zero =>
      rw [orderOmegaTerm_succ_two, CondEventAlgebra.mkTerm_inf, CondEventAlgebra.mkTerm_basicTerm]
      exact inf_le_left
    | succ j =>
      rw [orderOmegaTerm_succ_two, CondEventAlgebra.mkTerm_inf]
      refine inf_le_right.trans ?_
      have hj : j.1 + 1 < k + 2 := by simpa [Fin.val_succ] using hi
      have hih := mkTerm_orderOmegaTerm_le (tailOrder σ) j hj
      rwa [tailOrder_apply_val, remEvent_tailOrder] at hih

private lemma le_remEvent_of_lexMinIdx {A : Type*} [BooleanAlgebra A] [Finite A]
    (π : AtomPerm A) (b : NonBot A) :
    (π (lexMinIdx π b)).1 ≤ b.1 ∧ b.1 ≤ (remEvent π.toAtomOrder (lexMinIdx π b)).1 := by
  obtain ⟨hm, hlt⟩ := models_lexMinIdx π b
  refine ⟨models_iff.mp hm, ?_⟩
  rw [← BooleanAlgebra.sup_atomsBelow b.1]
  refine Finset.sup_le fun w hw ↦ ?_
  rw [BooleanAlgebra.mem_atomsBelow] at hw
  have hnot : ¬ (π.symm w < lexMinIdx π b) := fun hlt' ↦
    hlt (π.symm w) hlt' (by simpa [models_iff] using hw)
  have hle : lexMinIdx π b ≤ π.symm w := le_of_not_gt hnot
  exact models_iff.mp ((models_remEvent_iff π.toAtomOrder (lexMinIdx π b) w).mpr
    ⟨π.symm w, hle, by simp⟩)

private lemma remVal_last_eq {A : Type*} [BooleanAlgebra A] [Finite A]
    (π : AtomPerm A) {k : Fin (Nat.card (Atom A))} (hk : k.1 + 1 = Nat.card (Atom A)) :
    (remEvent π.toAtomOrder k).1 = (π k).1 := by
  rw [coe_remEvent, remVal_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j hj ↦ ?_
    have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
    have hjeq : j = k := Fin.ext (by omega)
    subst hjeq
    rw [AtomPerm.toAtomOrder_apply_val]
  · have hsup := Finset.le_sup (f := fun j : Fin (Nat.card (Atom A)) ↦ (π.toAtomOrder j).1.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩)
    rwa [AtomPerm.toAtomOrder_apply_val] at hsup

private lemma stepB_basicTerm {A : Type*} [BooleanAlgebra A] [Finite A]
    (π : AtomPerm A) (a : A) (b : NonBot A) :
    (evalLex π (basicTerm a b) = true →
      CondEventAlgebra.mkTerm (omegaTerm π) ≤ CondEventAlgebra.mkBasic a b) ∧
    (evalLex π (basicTerm a b) = false →
      Disjoint (CondEventAlgebra.mkTerm (omegaTerm π)) (CondEventAlgebra.mkBasic a b)) := by
  let k := lexMinIdx π b
  let α : Atom A := π k
  have hle_chain := le_remEvent_of_lexMinIdx π b
  have hω_le_αb : CondEventAlgebra.mkTerm (omegaTerm π) ≤ CondEventAlgebra.mkBasic α.1 b := by
    by_cases hk : k.1 + 1 < Nat.card (Atom A)
    · have hle1 := mkTerm_orderOmegaTerm_le π.toAtomOrder k hk
      rw [← omegaTerm_def, AtomPerm.toAtomOrder_apply_val] at hle1
      have hchain := CondEventAlgebra.mkBasic_inf_chain
        (a := α.1) (b := b) (c := remEvent π.toAtomOrder k) hle_chain.1 hle_chain.2
      have hle2 : CondEventAlgebra.mkBasic α.1 (remEvent π.toAtomOrder k) ≤
          CondEventAlgebra.mkBasic α.1 b := by
        rw [← hchain]; exact inf_le_left
      exact hle1.trans hle2
    · have hkeq : k.1 + 1 = Nat.card (Atom A) := by omega
      have hrem : (remEvent π.toAtomOrder k).1 = α.1 := remVal_last_eq π hkeq
      have hbeq : b = ⟨α.1, α.2.ne_bot⟩ := Subtype.ext (le_antisymm (hle_chain.2.trans_eq hrem)
        hle_chain.1)
      have htop : CondEventAlgebra.mkBasic α.1 b = ⊤ := by
        conv_lhs => rw [hbeq]
        exact CondEventAlgebra.mkBasic_self ⟨α.1, α.2.ne_bot⟩
      rw [htop]
      exact le_top
  constructor
  · intro ht
    have hma : Models α a := (evalLex_basicTerm_eq_true π a b).mp ht
    have hinf : α.1 ⊓ a = α.1 := inf_eq_left.mpr (models_iff.mp hma)
    have hle_ab : CondEventAlgebra.mkBasic α.1 b ≤ CondEventAlgebra.mkBasic a b := by
      rw [← hinf, ← CondEventAlgebra.mkBasic_inf_same_antecedent]
      exact inf_le_right
    exact hω_le_αb.trans hle_ab
  · intro hf
    have hnma : ¬ Models α a := by
      intro hm
      have ht : evalLex π (basicTerm a b) = true := (evalLex_basicTerm_eq_true π a b).mpr hm
      rw [hf] at ht
      exact Bool.false_ne_true ht
    have hdisjA : Disjoint α.1 a :=
      (BooleanAlgebra.isAtom_iff_le_or_disjoint.mp α.2).2 a |>.resolve_left (mt models_iff.mpr hnma)
    have hdisjC : Disjoint (CondEventAlgebra.mkBasic α.1 b) (CondEventAlgebra.mkBasic a b) := by
      rw [disjoint_iff, CondEventAlgebra.mkBasic_inf_same_antecedent, hdisjA.eq_bot,
        CondEventAlgebra.mkBasic_bot]
    exact hdisjC.mono_left hω_le_αb

/-- Step B: in `\mathcal{C}(\mathbf{A})`, every `mkTerm (\omega_\pi)` lies below `[t]` when
`evalLex \pi t = true` and is disjoint from `[t]` when `evalLex \pi t = false`. -/
theorem mkTerm_omegaTerm_le_or_disjoint {A : Type*} [BooleanAlgebra A] [Finite A]
    (π : AtomPerm A) (t : CondTerm A) :
    (evalLex π t = true →
      CondEventAlgebra.mkTerm (omegaTerm π) ≤ CondEventAlgebra.mkTerm t) ∧
    (evalLex π t = false →
      Disjoint (CondEventAlgebra.mkTerm (omegaTerm π)) (CondEventAlgebra.mkTerm t)) := by
  induction t with
  | var c =>
    simpa [basicTerm_def, CondEventAlgebra.mkBasic_def] using stepB_basicTerm π c.1 c.2
  | bot =>
    simp [CondEventAlgebra.mkTerm_bot]
  | top =>
    simp [CondEventAlgebra.mkTerm_top]
  | compl u ih =>
    rw [evalLex_compl, CondEventAlgebra.mkTerm_compl]
    constructor
    · intro h
      have hu : evalLex π u = false := by cases he : evalLex π u <;> simp_all
      exact (ih.2 hu).le_compl_right
    · intro h
      have hu : evalLex π u = true := by cases he : evalLex π u <;> simp_all
      exact disjoint_compl_right.mono_left (ih.1 hu)
  | inf u v ihu ihv =>
    rw [evalLex_inf, CondEventAlgebra.mkTerm_inf]
    constructor
    · intro h
      rw [Bool.and_eq_true] at h
      exact le_inf (ihu.1 h.1) (ihv.1 h.2)
    · intro h
      rw [Bool.and_eq_false_iff] at h
      rcases h with hu | hv
      · exact (ihu.2 hu).mono_right inf_le_left
      · exact (ihv.2 hv).mono_right inf_le_right
  | sup u v ihu ihv =>
    rw [evalLex_sup, CondEventAlgebra.mkTerm_sup]
    constructor
    · intro h
      rw [Bool.or_eq_true] at h
      rcases h with hu | hv
      · exact (ihu.1 hu).trans le_sup_left
      · exact (ihv.1 hv).trans le_sup_right
    · intro h
      rw [Bool.or_eq_false_iff] at h
      exact (ihu.2 h.1).sup_right (ihv.2 h.2)

private lemma condRand_c5 {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]
    {a : A} {b c : NonBot A} (hab : a ≤ b.1) (hbc : b.1 ≤ c.1) :
    CondRandAlgebra.mk (basicTerm a b) ⊓ CondRandAlgebra.mk (basicTerm b.1 c) =
      CondRandAlgebra.mk (basicTerm a c) :=
  (CondRandAlgebra.mk_inf _ _).symm.trans (CondRandAlgebra.mk_inf_basicTerm_chain hab hbc)

/-- Canonical bounded lattice homomorphism `CondEventAlgebra A → CondRandAlgebra A` obtained from
universal descent (`CondEventAlgebra.lift`) and the conditional identities on `CondRandAlgebra A`.
-/
noncomputable def condEventToCondRand {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    BoundedLatticeHom (CondEventAlgebra A) (CondRandAlgebra A) :=
  CondEventAlgebra.lift (fun c ↦ CondRandAlgebra.mk (basicTerm c.1 c.2))
    CondRandAlgebra.mk_basicTerm_self
    (fun a₁ a₂ b ↦ (CondRandAlgebra.mk_inf _ _).symm.trans
      (CondRandAlgebra.mk_inf_basicTerm_same_antecedent a₁ a₂ b))
    CondRandAlgebra.compl_mk_basicTerm
    CondRandAlgebra.mk_basicTerm_inf_antecedent
    condRand_c5

@[simp] theorem condEventToCondRand_mkTerm {A : Type*} [BooleanAlgebra A] [Finite A]
    [Nontrivial A] (t : CondTerm A) :
    condEventToCondRand (CondEventAlgebra.mkTerm t) = CondRandAlgebra.mk t := by
  induction t with
  | var c =>
    rw [← basicTerm_def c.1 c.2, ← CondEventAlgebra.mkBasic_def, condEventToCondRand]
    exact CondEventAlgebra.lift_mkBasic _ _ _ _ _ condRand_c5 c.1 c.2
  | bot => rw [CondEventAlgebra.mkTerm_bot, map_bot condEventToCondRand, CondRandAlgebra.mk_bot]
  | top => rw [CondEventAlgebra.mkTerm_top, map_top condEventToCondRand, CondRandAlgebra.mk_top]
  | compl u ih =>
    rw [CondEventAlgebra.mkTerm_compl, map_compl' condEventToCondRand, ih,
      CondRandAlgebra.mk_compl]
  | inf u v ihu ihv =>
    rw [CondEventAlgebra.mkTerm_inf, map_inf condEventToCondRand, ihu, ihv, CondRandAlgebra.mk_inf]
  | sup u v ihu ihv =>
    rw [CondEventAlgebra.mkTerm_sup, map_sup condEventToCondRand, ihu, ihv, CondRandAlgebra.mk_sup]

theorem condEventToCondRand_surjective {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    Function.Surjective (condEventToCondRand (A := A)) := by
  intro y
  obtain ⟨t, rfl⟩ := CondRandAlgebra.mk_surjective y
  exact ⟨CondEventAlgebra.mkTerm t, condEventToCondRand_mkTerm t⟩

theorem condEventToCondRand_injective {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    Function.Injective (condEventToCondRand (A := A)) := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  intro x y hxy
  induction x using CondEventAlgebra.ind with | h t =>
  induction y using CondEventAlgebra.ind with | h s =>
  rw [condEventToCondRand_mkTerm, condEventToCondRand_mkTerm,
    CondRandAlgebra.mk_eq_mk_iff_evalLex] at hxy
  have hmeet : ∀ π : AtomPerm A,
      CondEventAlgebra.mkTerm (omegaTerm π) ⊓ CondEventAlgebra.mkTerm t =
        CondEventAlgebra.mkTerm (omegaTerm π) ⊓ CondEventAlgebra.mkTerm s := by
    intro π
    by_cases ht : evalLex π t = true
    · have hs : evalLex π s = true := (hxy π).symm.trans ht
      have h1 := (mkTerm_omegaTerm_le_or_disjoint π t).1 ht
      have h2 := (mkTerm_omegaTerm_le_or_disjoint π s).1 hs
      rw [inf_eq_left.mpr h1, inf_eq_left.mpr h2]
    · have htf : evalLex π t = false := Bool.eq_false_iff.mpr ht
      have hsf : evalLex π s = false := (hxy π).symm.trans htf
      have h1 := (mkTerm_omegaTerm_le_or_disjoint π t).2 htf
      have h2 := (mkTerm_omegaTerm_le_or_disjoint π s).2 hsf
      rw [h1.eq_bot, h2.eq_bot]
  have hsup := congrArg (Finset.sup (Finset.univ : Finset (AtomPerm A))) (funext hmeet)
  rw [← finset_sup_inf, ← finset_sup_inf, sup_mkTerm_omegaTerm_eq_top, top_inf_eq,
    top_inf_eq] at hsup
  exact hsup

/-- Order isomorphism `\mathcal{C}(\mathbf{A}) \simeq_o \mathcal{T}(\mathbf{A})`. -/
noncomputable def condEventOrderIsoCondRand {A : Type*} [BooleanAlgebra A] [Finite A]
    [Nontrivial A] : CondEventAlgebra A ≃o CondRandAlgebra A where
  toEquiv := Equiv.ofBijective condEventToCondRand
    ⟨condEventToCondRand_injective, condEventToCondRand_surjective⟩
  map_rel_iff' {x y} := by
    change condEventToCondRand x ≤ condEventToCondRand y ↔ x ≤ y
    rw [← inf_eq_left, ← map_inf condEventToCondRand, condEventToCondRand_injective.eq_iff,
      inf_eq_left]

/-- Canonical order isomorphism `\mathcal{T}(\mathbf{A}) \simeq_o \mathcal{C}(\mathbf{A})`
identifying every class `[t]` in `\mathcal{T}(\mathbf{A})` with `[t]_{\mathfrak{C}}` in
`\mathcal{C}(\mathbf{A})`. -/
noncomputable def condRandOrderIsoCondEvent {A : Type*} [BooleanAlgebra A] [Finite A]
    [Nontrivial A] : CondRandAlgebra A ≃o CondEventAlgebra A :=
  condEventOrderIsoCondRand.symm

@[simp] theorem condEventOrderIsoCondRand_mkTerm {A : Type*} [BooleanAlgebra A] [Finite A]
    [Nontrivial A] (t : CondTerm A) :
    condEventOrderIsoCondRand (CondEventAlgebra.mkTerm t) = CondRandAlgebra.mk t :=
  condEventToCondRand_mkTerm t

@[simp] theorem condRandOrderIsoCondEvent_mk {A : Type*} [BooleanAlgebra A] [Finite A]
    [Nontrivial A] (t : CondTerm A) :
    condRandOrderIsoCondEvent (CondRandAlgebra.mk t) = CondEventAlgebra.mkTerm t := by
  exact condEventOrderIsoCondRand.symm_apply_eq.mpr (condEventToCondRand_mkTerm t).symm

/-- Injectivity of `a \mapsto [(a \mid \top)]_{\mathfrak{C}}` as an embedding of `A` into
`\mathcal{C}(\mathbf{A})`. -/
theorem condFiberHom_top_injective {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    Function.Injective (CondEventAlgebra.condFiberHom (⟨⊤, top_ne_bot⟩ : NonBot A)) := by
  intro a₁ a₂ h
  have hr := congrArg condEventToCondRand h
  simp only [CondEventAlgebra.condFiberHom_apply, CondEventAlgebra.mkBasic_def,
    condEventToCondRand_mkTerm, CondRandAlgebra.mk_eq_mk_iff_evalLex] at hr
  refine le_antisymm ?_ ?_
  · rw [← BooleanAlgebra.sup_atomsBelow a₁]
    refine Finset.sup_le fun w hw ↦ ?_
    rw [BooleanAlgebra.mem_atomsBelow] at hw
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := Atom A)).symm
    let i0 : Fin (Nat.card (Atom A)) := ⟨0, natCard_atom_pos A⟩
    let π := Equiv.swap i0 (e w) |>.trans e.symm
    have hw0 : π i0 = w := by
      change e.symm (Equiv.swap i0 (e w) i0) = w
      rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]
    have hmin : lexMinIdx π ⟨⊤, top_ne_bot⟩ = i0 := by
      rw [lexMinIdx_eq_iff]
      exact ⟨models_top _, fun j hj ↦ absurd (hj : j.1 < 0) (Nat.not_lt_zero _)⟩
    have h1 : evalLex π (basicTerm a₁ ⟨⊤, top_ne_bot⟩) = true := by
      rw [evalLex_basicTerm_eq_true, hmin, hw0]
      exact models_iff.mpr hw
    have h2 : evalLex π (basicTerm a₂ ⟨⊤, top_ne_bot⟩) = true := (hr π).symm.trans h1
    rw [evalLex_basicTerm_eq_true, hmin, hw0] at h2
    exact models_iff.mp h2
  · rw [← BooleanAlgebra.sup_atomsBelow a₂]
    refine Finset.sup_le fun w hw ↦ ?_
    rw [BooleanAlgebra.mem_atomsBelow] at hw
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := Atom A)).symm
    let i0 : Fin (Nat.card (Atom A)) := ⟨0, natCard_atom_pos A⟩
    let π := Equiv.swap i0 (e w) |>.trans e.symm
    have hw0 : π i0 = w := by
      change e.symm (Equiv.swap i0 (e w) i0) = w
      rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]
    have hmin : lexMinIdx π ⟨⊤, top_ne_bot⟩ = i0 := by
      rw [lexMinIdx_eq_iff]
      exact ⟨models_top _, fun j hj ↦ absurd (hj : j.1 < 0) (Nat.not_lt_zero _)⟩
    have h2 : evalLex π (basicTerm a₂ ⟨⊤, top_ne_bot⟩) = true := by
      rw [evalLex_basicTerm_eq_true, hmin, hw0]
      exact models_iff.mpr hw
    have h1 : evalLex π (basicTerm a₁ ⟨⊤, top_ne_bot⟩) = true := (hr π).trans h2
    rw [evalLex_basicTerm_eq_true, hmin, hw0] at h1
    exact models_iff.mp h1

/-- Explicit order isomorphism between `A` and the Boolean subalgebra
`\{[(a \mid \top)]_{\mathfrak{C}} : a \in A\}` inside `\mathcal{C}(\mathbf{A})`. -/
noncomputable def condFiberOrderIsoTop {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    A ≃o (CondEventAlgebra.condFiberHom (⟨⊤, top_ne_bot⟩ : NonBot A)).rangeSubalgebra where
  toEquiv := Equiv.ofBijective
    (CondEventAlgebra.condFiberHom (⟨⊤, top_ne_bot⟩ : NonBot A)).rangeRestrict
    ⟨fun _ _ h ↦ condFiberHom_top_injective (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨a, ha⟩ := BoundedLatticeHom.mem_rangeSubalgebra.mp y.2
        exact ⟨a, Subtype.ext ha⟩⟩
  map_rel_iff' {a₁ a₂} := by
    change (CondEventAlgebra.condFiberHom ⟨⊤, top_ne_bot⟩).rangeRestrict a₁ ≤
      (CondEventAlgebra.condFiberHom ⟨⊤, top_ne_bot⟩).rangeRestrict a₂ ↔ a₁ ≤ a₂
    change CondEventAlgebra.condFiberHom ⟨⊤, top_ne_bot⟩ a₁ ≤
      CondEventAlgebra.condFiberHom ⟨⊤, top_ne_bot⟩ a₂ ↔ a₁ ≤ a₂
    rw [← inf_eq_left, ← map_inf (CondEventAlgebra.condFiberHom ⟨⊤, top_ne_bot⟩),
      condFiberHom_top_injective.eq_iff, inf_eq_left]

/-- Every `[\omega_\pi]` is an atom of `\mathcal{T}(\mathbf{A})`. -/
theorem isAtom_condRandAlgebra_omegaTerm {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]
    (π : AtomPerm A) : IsAtom (CondRandAlgebra.mk (omegaTerm π)) := by
  classical
  let _ : DecidableEq (AtomPerm A) := Classical.decEq (AtomPerm A)
  rw [← CondRandAlgebra.evalLexOrderIso.isAtom_iff]
  have hsingle : CondRandAlgebra.evalLexOrderIso (CondRandAlgebra.mk (omegaTerm π)) =
      fun π' ↦ decide (π' = π) := by
    ext π'
    rw [CondRandAlgebra.evalLexOrderIso_apply, CondRandAlgebra.evalLexHomFun_mk]
    by_cases h : π' = π
    · subst h; simp
    · simp [h, Bool.eq_false_iff, evalLex_omegaTerm_iff]
  rw [hsingle]
  refine BooleanAlgebra.isAtom_iff_le_or_disjoint.mpr ⟨fun hbot ↦ ?_, fun f ↦ ?_⟩
  · have h := congrFun hbot π
    simp at h
  · by_cases hf : f π = true
    · left
      intro π'
      by_cases h : π' = π
      · subst h; simp [hf]
      · simp [h]
    · right
      rw [disjoint_iff]
      ext π'
      by_cases h : π' = π
      · subst h
        have hff : f π' = false := Bool.eq_false_iff.mpr hf
        simp [hff]
      · simp [h]

/-- Atom characterization on `\mathcal{T}(\mathbf{A})`: the atoms of `\mathcal{T}(\mathbf{A})`
are precisely the classes `[\omega_\pi]` of canonical atom-chain terms `\omega_\pi`. -/
theorem isAtom_condRandAlgebra_iff {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]
    {x : CondRandAlgebra A} :
    IsAtom x ↔ ∃ π : AtomPerm A, x = CondRandAlgebra.mk (omegaTerm π) := by
  constructor
  · intro hx
    obtain ⟨π, hle⟩ : ∃ π : AtomPerm A,
        CondRandAlgebra.evalLexHomFun x π = true := by
      by_contra hnone
      push Not at hnone
      have hbot : CondRandAlgebra.evalLexOrderIso x = ⊥ := by
        ext π
        rw [CondRandAlgebra.evalLexOrderIso_apply]
        exact Bool.eq_false_iff.mpr (hnone π)
      have hxbot : x = ⊥ := CondRandAlgebra.evalLexOrderIso.injective (by simpa using hbot)
      exact hx.ne_bot hxbot
    have hω_le : CondRandAlgebra.mk (omegaTerm π) ≤ x := by
      rw [CondRandAlgebra.le_iff_forall_evalLex]
      intro π'
      by_cases h : π' = π
      · subst h
        have h1 : CondRandAlgebra.evalLexHomFun (CondRandAlgebra.mk (omegaTerm π')) π' = true := by
          rw [CondRandAlgebra.evalLexHomFun_mk, evalLex_omegaTerm_iff]
        rw [h1, hle]
      · have h1 : CondRandAlgebra.evalLexHomFun (CondRandAlgebra.mk (omegaTerm π)) π' = false := by
          rw [CondRandAlgebra.evalLexHomFun_mk, Bool.eq_false_iff, ne_eq, evalLex_omegaTerm_iff]
          exact h
        rw [h1]
        exact bot_le
    have hω_atom := isAtom_condRandAlgebra_omegaTerm π
    have heq := (hx.le_iff_eq hω_atom.ne_bot).mp hω_le
    exact ⟨π, heq.symm⟩
  · rintro ⟨π, rfl⟩
    exact isAtom_condRandAlgebra_omegaTerm π

/-- Every `[\omega_\pi]_{\mathfrak{C}}` is an atom of `\mathcal{C}(\mathbf{A})`. -/
theorem isAtom_condEventAlgebra_omegaTerm {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]
    (π : AtomPerm A) : IsAtom (CondEventAlgebra.mkTerm (omegaTerm π)) := by
  rw [← condRandOrderIsoCondEvent_mk (omegaTerm π), condRandOrderIsoCondEvent.isAtom_iff]
  exact isAtom_condRandAlgebra_omegaTerm π

/-- Atom characterization on `\mathcal{C}(\mathbf{A})`: the atoms of `\mathcal{C}(\mathbf{A})`
are precisely the classes `[\omega_\pi]_{\mathfrak{C}}`. -/
theorem isAtom_condEventAlgebra_iff {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]
    {y : CondEventAlgebra A} :
    IsAtom y ↔ ∃ π : AtomPerm A, y = CondEventAlgebra.mkTerm (omegaTerm π) := by
  rw [← condRandOrderIsoCondEvent.symm.isAtom_iff, isAtom_condRandAlgebra_iff]
  constructor
  · rintro ⟨π, h⟩
    refine ⟨π, ?_⟩
    have h' := congrArg condRandOrderIsoCondEvent h
    change condRandOrderIsoCondEvent (condRandOrderIsoCondEvent.symm y) =
      condRandOrderIsoCondEvent (CondRandAlgebra.mk (omegaTerm π)) at h'
    rwa [OrderIso.apply_symm_apply, condRandOrderIsoCondEvent_mk] at h'
  · rintro ⟨π, rfl⟩
    refine ⟨π, ?_⟩
    exact condEventOrderIsoCondRand_mkTerm (omegaTerm π)

end ComparisonIso

end Papers.arxiv_2204_14131

