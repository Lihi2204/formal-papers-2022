module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri, "Some
   results on pseudo MV-algebras with square roots", arXiv:2210.09350v1,
   https://arxiv.org/abs/2210.09350v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09350.Defs
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Preliminaries on Pseudo MV-Algebras and Unital $\ell$-Groups

This module formalizes the foundational preliminaries on pseudo MV-algebras, unital
$\ell$-groups, lexicographic products, symmetric non-commutative examples, partial operations,
Boolean skeletons, interval algebras, the categorical equivalence between unital $\ell$-groups and
pseudo MV-algebras, implicative and lattice identities, prime and normal ideals, congruences, and
representability.

All declarations live strictly inside `namespace Papers.arxiv_2210_09350`, including
`comm_iff_pMul_comm_and_mvAlgebra`, `isStrongOrderUnit_iff_pos_nsmul`,
`unitIntervalPseudoMV_ops`, `partialAdd_characterizations`, `unitInterval_partialAdd`,
`partialNSMul_laws`, `booleanSkeleton_laws`, `subsingleton_iff_zero_eq_one`,
`intervalZero_ops_of_isBooleanElement`, `unitInterval_isSymmetric_iff_mem_center`,
`heisenbergLex4_isSymmetric_and_not_add_comm`, `pmv_prop_i`, `pmv_prop_ii`, `pmv_prop_iii`,
`pmv_prop_iv`, `pmv_prop_v`, `pmv_prop_vi`, `pmv_prop_vii`, `pmv_prop_viii`, `pmv_prop_ix`,
`pmv_prop_x`, `pmv_prop_xi` (Proposition 2.3),
`ideal_normal_characterizations`, `ideal_isPrime_iff_pSubL_or_pSubR`,
`congruence_orderIso_normalIdeal_and_quotient_ops`,
`isRepresentablePseudoMV_iff_forall_isNormal_principalPolar`, and
`isRepresentablePseudoMV_unitInterval_iff`.
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra FirstOrder FirstOrder.Language CategoryTheory

public section

section AxiomsAndBasicConstructions

universe u

section PseudoMVBasics

variable {M : Type u} [PseudoMVAlgebra M]

/-- Every `PseudoMVAlgebra` satisfies the equational axioms in `pmvClass` and carries a
bounded distributive lattice structure matching the Lukasiewicz join and meet expressions. -/
theorem pmv_axioms_and_distribLattice :
    pmvBundledOfPseudoMV M ∈ pmvClass.{u} ∧
      (∀ x y : M, pMul x y = pNegR (pNegL y + pNegL x)) ∧
      (∀ x y : M, x ⊔ y = x + pMul (pNegR x) y ∧
        x ⊔ y = pMul x (pNegL y) + y) ∧
      (∀ x y : M, x ⊓ y = pMul x (pNegL x + y) ∧
        x ⊓ y = pMul (x + pNegR y) y) :=
  ⟨pmvBundledOfPseudoMV_mem_pmvClass.{u} M, pMul_def,
    fun x y ↦ ⟨sup_eq_add_pMul_pNegR x y, sup_eq_pMul_pNegL_add x y⟩,
    fun x y ↦ ⟨inf_eq_pMul_pNegL_add x y, inf_eq_add_pNegR_pMul x y⟩⟩

/-- Addition commutes on a pseudo MV-algebra iff derived multiplication commutes; in that case
`M` carries an MV-algebra structure and is symmetric (`pNegL = pNegR`). -/
theorem comm_iff_pMul_comm_and_mvAlgebra :
    ((∀ x y : M, x + y = y + x) ↔ ∀ x y : M, pMul x y = pMul y x) ∧
      ((∀ x y : M, x + y = y + x) →
        Nonempty (MVAlgebra M) ∧ IsSymmetricPseudoMV M ∧ ∀ x : M, pNegL x = pNegR x) :=
  ⟨add_comm_iff_pMul_comm, fun hcomm ↦ ⟨⟨toMVAlgebraOfAddComm M hcomm⟩,
    isSymmetricPseudoMV_of_add_comm hcomm, fun x ↦ pNegL_eq_pNegR_of_add_comm fun y ↦ hcomm x y⟩⟩

/-- Characterization of a strong order unit via nonnegativity and positive integer multiples. -/
theorem isStrongOrderUnit_iff_pos_nsmul {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} :
    Order.IsStrongOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, 1 ≤ n ∧ g ≤ n • u :=
  Order.isStrongOrderUnit_iff_exists_pos_nsmul

/-- Explicit group-interval formulas for the operations on `UnitIntervalPseudoMV G u`. -/
theorem unitIntervalPseudoMV_ops {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (x y : UnitIntervalPseudoMV G u) :
    (x + y).val = (x.val + y.val) ⊓ u ∧
      (pMul x y).val = (x.val - u + y.val) ⊔ 0 ∧
      (pNegL x).val = u - x.val ∧
      (pNegR x).val = -x.val + u :=
  ⟨UnitIntervalPseudoMV.val_add x y, UnitIntervalPseudoMV.val_pMul x y,
    UnitIntervalPseudoMV.val_pNegL x, UnitIntervalPseudoMV.val_pNegR x⟩

/-- Characterizations of partial addition in a pseudo MV-algebra. -/
theorem partialAdd_characterizations (x y : M) :
    (IsPartialAddDefined x y ↔ pMul y x = 0) ∧
      (IsPartialAddDefined x y ↔ x ≤ pNegL y) ∧
      (IsPartialAddDefined x y ↔ y ≤ pNegR x) :=
  ⟨isPartialAddDefined_iff x y, isPartialAddDefined_iff_le_pNegL x y,
    isPartialAddDefined_iff_le_pNegR x y⟩

/-- On a unit interval `UnitIntervalPseudoMV G u`, partial addition holds iff the group sum
stays below `u`, and then agrees with group addition. -/
theorem unitInterval_partialAdd {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (x y : UnitIntervalPseudoMV G u) :
    (IsPartialAddDefined x y ↔ x.val + y.val ≤ u) ∧
      (IsPartialAddDefined x y → (x + y).val = x.val + y.val) :=
  ⟨UnitIntervalPseudoMV.isPartialAddDefined_iff_add_le x y,
    fun h ↦ UnitIntervalPseudoMV.val_add_of_isPartialAddDefined h⟩

/-- Recursion and compatibility laws for total and partial natural-number multiples. -/
theorem partialNSMul_laws (n : ℕ) (x : M) :
    (0 : ℕ) • x = 0 ∧ (n + 1) • x = n • x + x ∧
      IsPartialNSMulDefined 0 x ∧
      (IsPartialNSMulDefined (n + 1) x ↔
        IsPartialNSMulDefined n x ∧ IsPartialAddDefined (n • x) x) :=
  ⟨zero_nsmul x, succ_nsmul x n, isPartialNSMulDefined_zero x, isPartialNSMulDefined_succ n x⟩

/-- Boolean elements form a subalgebra of `M` and `BooleanSkeleton M` is a Boolean algebra. -/
theorem booleanSkeleton_laws :
    (∀ x : M, IsBooleanElement x ↔ x + x = x) ∧
      (∀ x : M, x ∈ PseudoMVSubalgebra.booleanSkeleton M ↔ IsBooleanElement x) ∧
      Nonempty (BooleanAlgebra (BooleanSkeleton M)) :=
  ⟨isBooleanElement_iff, fun _ ↦ PseudoMVSubalgebra.mem_booleanSkeleton, ⟨inferInstance⟩⟩

/-- A pseudo MV-algebra is degenerate (subsingleton) iff `0 = 1`. -/
theorem subsingleton_iff_zero_eq_one : Subsingleton M ↔ (0 : M) = 1 :=
  subsingleton_iff_one_eq_zero.trans eq_comm

/-- Interval operations on `IntervalZero M a` when `a` is a Boolean element. -/
theorem intervalZero_ops_of_isBooleanElement {a : M} (ha : IsBooleanElement a)
    (x y : IntervalZero M a) :
    (0 : IntervalZero M a).val = 0 ∧ (1 : IntervalZero M a).val = a ∧
      (x + y).val = x.val + y.val ∧
      (pNegL x).val = pNegL x.val ⊓ a ∧ (pNegR x).val = pNegR x.val ⊓ a :=
  ⟨IntervalZero.val_zero, IntervalZero.val_one,
    IntervalZero.val_add_of_isBooleanElement ha x y,
    by rw [IntervalZero.val_pNegL, ha.pMul_eq_inf_left, inf_comm],
    by rw [IntervalZero.val_pNegR, ha.pMul_eq_inf_right]⟩

/-- Canonical projection homomorphism `x ↦ x ⊓ a` from `M` onto `[0, a]` for Boolean `a`. -/
@[expose]
def intervalZeroProjHom {a : M} (ha : IsBooleanElement a) :
    PseudoMVHom M (IntervalZero M a) :=
  (PseudoMVHom.fst (IntervalZero M a) (IntervalZero M (pNegL a))).comp
    ha.prodIntervalZeroEquiv.toPseudoMVHom

/-- Definitional formula for `intervalZeroProjHom`. -/
lemma intervalZeroProjHom_def {a : M} (ha : IsBooleanElement a) :
    intervalZeroProjHom ha =
      (PseudoMVHom.fst (IntervalZero M a) (IntervalZero M (pNegL a))).comp
        ha.prodIntervalZeroEquiv.toPseudoMVHom := rfl

/-- Evaluation of `intervalZeroProjHom` on an element `x : M`. -/
@[simp]
lemma intervalZeroProjHom_apply {a : M} (ha : IsBooleanElement a) (x : M) :
    intervalZeroProjHom ha x = ⟨x ⊓ a, inf_le_right⟩ := by
  rw [intervalZeroProjHom_def, PseudoMVHom.comp_apply, PseudoMVHom.fst_apply,
    PseudoMVEquiv.toPseudoMVHom_apply, ha.prodIntervalZeroEquiv_def]

/-- The interval projection `x ↦ x ⊓ a` onto `[0, a]` is surjective when `a` is Boolean. -/
theorem intervalZeroProjHom_surjective {a : M} (ha : IsBooleanElement a) :
    Function.Surjective (intervalZeroProjHom ha) := fun y ↦
  ⟨y.val, by rw [intervalZeroProjHom_apply]; exact IntervalZero.ext (inf_eq_left.mpr y.val_le)⟩

end PseudoMVBasics

section LexicographicProducts

private lemma eq_of_total_of_not_lt {H : Type*} [PartialOrder H]
    (htot : Std.Total (α := H) (· ≤ ·)) {a b : H} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b := by
  rcases htot.total a b with h | h
  · exact (lt_or_eq_of_le h).resolve_left h1
  · exact ((lt_or_eq_of_le h).resolve_left h2).symm

/-- Given a total order on a partially ordered type `H` and a lattice `G`, the lexicographic
product `H ×ₗ G` carries a `Lattice` structure compatible with its partial order. -/
@[instance_reducible]
noncomputable def prodLexLatticeOfTotal {H G : Type*} [PartialOrder H]
    (htot : Std.Total (α := H) (· ≤ ·)) [Lattice G] : Lattice (H ×ₗ G) := by
  classical
  refine
    { __ := (inferInstance : PartialOrder (H ×ₗ G))
      sup := fun x y ↦
        if (ofLex x).1 < (ofLex y).1 then y
        else if (ofLex y).1 < (ofLex x).1 then x
        else toLex ((ofLex x).1, (ofLex x).2 ⊔ (ofLex y).2)
      inf := fun x y ↦
        if (ofLex x).1 < (ofLex y).1 then x
        else if (ofLex y).1 < (ofLex x).1 then y
        else toLex ((ofLex x).1, (ofLex x).2 ⊓ (ofLex y).2)
      le_sup_left := fun x y ↦ ?_
      le_sup_right := fun x y ↦ ?_
      sup_le := fun x y z hxz hyz ↦ ?_
      inf_le_left := fun x y ↦ ?_
      inf_le_right := fun x y ↦ ?_
      le_inf := fun x y z hxy hxz ↦ ?_ }
  · split_ifs with h1 h2 <;> [exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h1); exact le_rfl;
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, le_sup_left⟩)]
  · split_ifs with h1 h2 <;> [exact le_rfl; exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h2);
      exact Prod.Lex.toLex_le_toLex.mpr
        (Or.inr ⟨(eq_of_total_of_not_lt htot h1 h2).symm, le_sup_right⟩)]
  · split_ifs with h1 h2
    · exact hyz
    · exact hxz
    · rcases Prod.Lex.toLex_le_toLex.mp hxz with hxz1 | ⟨ex, hxz2⟩
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hxz1)
      · rcases Prod.Lex.toLex_le_toLex.mp hyz with hyz1 | ⟨_, hyz2⟩
        · exact Prod.Lex.toLex_le_toLex.mpr
            (Or.inl ((eq_of_total_of_not_lt htot h1 h2).trans_lt hyz1))
        · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨ex, sup_le hxz2 hyz2⟩)
  · split_ifs with h1 h2 <;> [exact le_rfl; exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h2);
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, inf_le_left⟩)]
  · split_ifs with h1 h2 <;> [exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h1); exact le_rfl;
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨eq_of_total_of_not_lt htot h1 h2, inf_le_right⟩)]
  · split_ifs with h1 h2
    · exact hxy
    · exact hxz
    · rcases Prod.Lex.toLex_le_toLex.mp hxy with hxy1 | ⟨ey, hxy2⟩
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hxy1)
      · rcases Prod.Lex.toLex_le_toLex.mp hxz with hxz1 | ⟨_, hxz2⟩
        · exact Prod.Lex.toLex_le_toLex.mpr
            (Or.inl (hxz1.trans_eq (eq_of_total_of_not_lt htot h1 h2).symm))
        · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨ey, le_inf hxy2 hxz2⟩)

private lemma prodLex_lub_glb_of_lattice {α : Type*} [P : PartialOrder α] (L : Lattice α)
    (hL : L.toPartialOrder = P) (x y : α) :
    (∃ s, IsLUB {x, y} s) ∧ (∃ i, IsGLB {x, y} i) := by
  have hle : L.toLE = P.toLE := congrArg (fun Q : PartialOrder α ↦ Q.toLE) hL
  let _ : Lattice α := L
  rcases (⟨⟨x ⊔ y, isLUB_pair⟩, ⟨x ⊓ y, isGLB_pair⟩⟩ :
    (∃ s, @IsLUB α L.toLE {x, y} s) ∧ (∃ i, @IsGLB α L.toLE {x, y} i)) with ⟨h1, h2⟩
  exact ⟨hle ▸ h1, hle ▸ h2⟩

/-- For a nontrivial $\ell$-group `G`, the lexicographic product `H ×ₗ G` has all binary joins
and meets iff `H` is linearly ordered. -/
theorem prodLex_lub_glb_iff_total {H G : Type*} [PartialOrder H] [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] [Nontrivial G] :
    (∀ x y : H ×ₗ G, (∃ s : H ×ₗ G, IsLUB {x, y} s) ∧ (∃ i : H ×ₗ G, IsGLB {x, y} i)) ↔
      Std.Total (α := H) (· ≤ ·) := by
  refine ⟨fun h ↦ ⟨fun h₁ h₂ ↦ ?_⟩, fun htot x y ↦
    prodLex_lub_glb_of_lattice (prodLexLatticeOfTotal (G := G) htot) rfl x y⟩
  by_contra hnc; push Not at hnc
  obtain ⟨h12, h21⟩ := hnc
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  have ⟨g, hg⟩ : ∃ g : G, 0 < g := by
    by_cases hp : a⁺ = 0
    · exact ⟨a⁻, lt_of_le_of_ne (negPart_nonneg a) fun h0 ↦
        ha (by rw [← neg_negPart_add_posPart a, ← h0, hp, neg_zero, add_zero])⟩
    · exact ⟨a⁺, lt_of_le_of_ne (posPart_nonneg a) (Ne.symm hp)⟩
  obtain ⟨⟨s, hs⟩, _⟩ := h (toLex (h₁, (0 : G))) (toLex (h₂, (0 : G)))
  have hx := hs.1 (Set.mem_insert _ _)
  have hy := hs.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1lt : h₁ < (ofLex s).1 := (Prod.Lex.le_iff.mp hx).elim id fun ⟨heq, _⟩ ↦
    (Prod.Lex.le_iff.mp hy).elim (fun h ↦ absurd (h.trans_eq heq.symm).le h21)
      fun ⟨heq2, _⟩ ↦ absurd (heq.trans heq2.symm).le h12
  have h2lt : h₂ < (ofLex s).1 := (Prod.Lex.le_iff.mp hy).elim id fun ⟨heq, _⟩ ↦
    absurd (h1lt.trans_eq heq.symm).le h12
  have hs' : s ≤ toLex ((ofLex s).1, (ofLex s).2 - g) := hs.2 fun z hz ↦ by
    rcases hz with rfl | rfl <;>
      [exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h1lt);
       exact Prod.Lex.toLex_le_toLex.mpr (Or.inl h2lt)]
  rcases Prod.Lex.le_iff.mp hs' with hslt | ⟨_, hsle⟩
  · exact lt_irrefl _ hslt
  · exact not_le_of_gt (by simpa [sub_eq_add_neg] using add_lt_add_left hg ((ofLex s).2 - g)) hsle

/-- Existence of a `Lattice` instance on `H ×ₗ G` compatible with its lexicographic partial
order holds iff `H` is linearly ordered (for nontrivial `G`). -/
theorem exists_lattice_prodLex_iff_total {H G : Type*} [PartialOrder H] [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] [Nontrivial G] :
    (∃ L : Lattice (H ×ₗ G), L.toPartialOrder = (inferInstance : PartialOrder (H ×ₗ G))) ↔
      Std.Total (α := H) (· ≤ ·) := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun htot ↦ ⟨prodLexLatticeOfTotal (G := G) htot, rfl⟩⟩
  exact (prodLex_lub_glb_iff_total (H := H) (G := G)).mp (prodLex_lub_glb_of_lattice L hL)

/-- A unit-interval pseudo MV-algebra `UnitIntervalPseudoMV G u` is symmetric iff the strong
unit `u` is central in `G`. -/
theorem unitInterval_isSymmetric_iff_mem_center {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ↔ u ∈ AddSubgroup.center G :=
  (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).symm

/-- The unit interval of `HeisenbergLex4` provides a symmetric pseudo MV-algebra that is not an
MV-algebra. -/
theorem heisenbergLex4_isSymmetric_and_not_add_comm :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV HeisenbergLex4 HeisenbergLex4.unit) ∧
      ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4 HeisenbergLex4.unit, x + y = y + x :=
  ⟨HeisenbergLex4.isSymmetricPseudoMV_unitInterval, HeisenbergLex4.not_add_comm_unitInterval⟩

/-- Given a linearly ordered group `H` with a central strong unit `u` and a non-commutative
$\ell$-group `G`, the lexicographic unit interval `Γ(H ×ₗ G, (u, 0))` is a symmetric pseudo
MV-algebra that is not an MV-algebra. -/
theorem lexProd_unitInterval_isSymmetric_and_not_add_comm {H G : Type*} [AddGroup H]
    [LinearOrder H] [AddLeftMono H] [AddRightMono H] [Nontrivial H] {u : H}
    (hu : Order.IsStrongOrderUnit u) (huc : u ∈ AddSubgroup.center H) [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] (hnc : ∃ a b : G, a + b ≠ b + a) :
    let _ : Fact ((0 : LexLatticeProd H G) ≤ ⟨u, 0⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl hu.pos)⟩
    Order.IsStrongOrderUnit (⟨u, 0⟩ : LexLatticeProd H G) ∧
      IsSymmetricPseudoMV (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) ∧
      ¬ ∀ x y : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩, x + y = y + x := by
  let _ : Fact ((0 : LexLatticeProd H G) ≤ ⟨u, 0⟩) :=
    ⟨LexLatticeProd.le_iff.mpr (Or.inl hu.pos)⟩
  have hsu : Order.IsStrongOrderUnit (⟨u, 0⟩ : LexLatticeProd H G) :=
    LexLatticeProd.isStrongOrderUnit_mk_of_pos hu hu.pos 0
  have hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) :=
    (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hsu).mp
      (AddSubgroup.mem_center_iff.mpr fun p ↦ LexLatticeProd.ext
        (by rw [LexLatticeProd.add_fst, LexLatticeProd.add_fst]
            exact AddSubgroup.mem_center_iff.mp huc p.fst)
        (by simp))
  refine ⟨hsu, hsym, fun hcomm ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hnc
  have hnonneg : ∃ x y : G, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≠ y + x := by
    by_contra hcon; push Not at hcon
    have hcm : ∀ p q : G, 0 ≤ p → 0 ≤ q → AddCommute p q := hcon
    exact hab (by
      rw [← neg_negPart_add_posPart a, ← neg_negPart_add_posPart b]
      exact ((hcm a⁻ b⁻ (negPart_nonneg a) (negPart_nonneg b)).neg_left.neg_right.add_right
        (hcm a⁻ b⁺ (negPart_nonneg a) (posPart_nonneg b)).neg_left).add_left
        ((hcm a⁺ b⁻ (posPart_nonneg a) (negPart_nonneg b)).neg_right.add_right
          (hcm a⁺ b⁺ (posPart_nonneg a) (posPart_nonneg b))))
  obtain ⟨x, y, hx0, hy0, hxy⟩ := hnonneg
  let x' : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩ :=
    ⟨⟨0, x⟩, LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, hx0⟩),
      LexLatticeProd.le_iff.mpr (Or.inl hu.pos)⟩
  let y' : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩ :=
    ⟨⟨0, y⟩, LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, hy0⟩),
      LexLatticeProd.le_iff.mpr (Or.inl hu.pos)⟩
  have hsum := congrArg UnitIntervalPseudoMV.val (hcomm x' y')
  rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_add] at hsum
  dsimp only [x', y'] at hsum
  rw [inf_eq_left.mpr (LexLatticeProd.le_iff.mpr (Or.inl (by simpa using hu.pos))),
    inf_eq_left.mpr (LexLatticeProd.le_iff.mpr (Or.inl (by simpa using hu.pos)))] at hsum
  exact hxy (congrArg LexLatticeProd.snd hsum)

/-- Specialization of the lexicographic construction to any unital subgroup `(H, 1)` of `(ℝ, 1)`
and any non-commutative $\ell$-group `G`. -/
theorem realSubgroup_lexProd_unitInterval_isSymmetric_and_not_add_comm (H : AddSubgroup ℝ)
    (h1 : (1 : ℝ) ∈ H) {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    (hnc : ∃ a b : G, a + b ≠ b + a) :
    let u : H := ⟨1, h1⟩
    let _ : Fact ((0 : LexLatticeProd H G) ≤ ⟨u, 0⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl (Subtype.mk_lt_mk.mpr zero_lt_one))⟩
    Order.IsStrongOrderUnit (⟨u, 0⟩ : LexLatticeProd H G) ∧
      IsSymmetricPseudoMV (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) ∧
      ¬ ∀ x y : UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩, x + y = y + x := by
  let u : H := ⟨1, h1⟩
  have hu : Order.IsStrongOrderUnit u := ⟨Subtype.mk_le_mk.mpr zero_le_one, fun g ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge |(g : ℝ)|
    have hgn : -(n : ℝ) ≤ (g : ℝ) ∧ (g : ℝ) ≤ n := abs_le.mp hn
    exact ⟨n, abs_le.mpr ⟨Subtype.coe_le_coe.mp (by simpa [u] using hgn.1),
      Subtype.coe_le_coe.mp (by simpa [u] using hgn.2)⟩⟩⟩
  have _ : Nontrivial H := ⟨⟨u, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  exact lexProd_unitInterval_isSymmetric_and_not_add_comm hu (AddSubgroup.mem_center_iff.mpr
    fun _ ↦ add_comm _ _) hnc

end LexicographicProducts

end AxiomsAndBasicConstructions

section CategoricalEquivalence

universe u

/-- Objects of the category of pseudo MV-algebras in universe `u`. -/
structure PMVCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Pseudo MV-algebra instance on `carrier`. -/
  [inst : PseudoMVAlgebra carrier]

/-- Canonical `PseudoMVAlgebra` instance on the carrier of a `PMVCat` object. -/
instance PMVCat.instPseudoMVAlgebra (M : PMVCat.{u}) : PseudoMVAlgebra M.carrier := M.inst

/-- Category instance on `PMVCat` with pseudo MV-algebra homomorphisms. -/
instance PMVCat.instCategory : Category.{u, u + 1} PMVCat.{u} where
  Hom X Y := PseudoMVHom X.carrier Y.carrier
  id X := PseudoMVHom.id X.carrier
  comp f g := g.comp f
  id_comp f := PseudoMVHom.comp_id f
  comp_id f := PseudoMVHom.id_comp f
  assoc f g h := (PseudoMVHom.comp_assoc h g f).symm

/-- Concrete category instance on `PMVCat` providing function coercions on morphisms. -/
instance PMVCat.instConcreteCategory :
    ConcreteCategory PMVCat.{u} (fun X Y ↦ PseudoMVHom X.carrier Y.carrier) where
  hom f := f
  ofHom f := f

/-- Objects of the category of unital $\ell$-groups in universe `u`. -/
structure UnitalLGroupCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Additive group structure on the carrier. -/
  [addGroup : AddGroup carrier]
  /-- Lattice structure on the carrier. -/
  [lattice : Lattice carrier]
  [addLeftMono : AddLeftMono carrier]
  [addRightMono : AddRightMono carrier]
  /-- Distinguished strong order unit. -/
  unit : carrier
  isStrongOrderUnit : Order.IsStrongOrderUnit unit

attribute [local instance] UnitalLGroupCat.addGroup UnitalLGroupCat.lattice
  UnitalLGroupCat.addLeftMono UnitalLGroupCat.addRightMono

/-- Nonnegativity fact for the distinguished strong unit of a `UnitalLGroupCat` object. -/
instance UnitalLGroupCat.instFactUnitNonneg (G : UnitalLGroupCat.{u}) : Fact (0 ≤ G.unit) :=
  ⟨G.isStrongOrderUnit.nonneg⟩

/-- Category instance on `UnitalLGroupCat` with unital $\ell$-group homomorphisms. -/
instance UnitalLGroupCat.instCategory : Category.{u, u + 1} UnitalLGroupCat.{u} where
  Hom G H := UnitalLatticeAddMonoidHom G.carrier H.carrier G.unit H.unit
  id G := UnitalLatticeAddMonoidHom.id G.carrier G.unit
  comp f g := g.comp f
  id_comp f := UnitalLatticeAddMonoidHom.comp_id f
  comp_id f := UnitalLatticeAddMonoidHom.id_comp f
  assoc f g h := (UnitalLatticeAddMonoidHom.comp_assoc h g f).symm

/-- Concrete category instance on `UnitalLGroupCat` providing function coercions on morphisms. -/
instance UnitalLGroupCat.instConcreteCategory :
    ConcreteCategory UnitalLGroupCat.{u}
      (fun G H ↦ UnitalLatticeAddMonoidHom G.carrier H.carrier G.unit H.unit) where
  hom f := f
  ofHom f := f

/-- The unit-interval functor `Γ : UnitalLGroupCat ⥤ PMVCat`. -/
@[expose]
def gammaFunctor : UnitalLGroupCat.{u} ⥤ PMVCat.{u} where
  obj G := ⟨UnitIntervalPseudoMV G.carrier G.unit⟩
  map f := UnitIntervalPseudoMV.mapHom f
  map_id _ := UnitIntervalPseudoMV.mapHom_id
  map_comp f g := UnitIntervalPseudoMV.mapHom_comp g f

/-- Object action of `gammaFunctor`. -/
@[simp]
lemma gammaFunctor_obj (G : UnitalLGroupCat.{u}) :
    gammaFunctor.obj G = ⟨UnitIntervalPseudoMV G.carrier G.unit⟩ := rfl

/-- Morphism action of `gammaFunctor`. -/
@[simp]
lemma gammaFunctor_map {G H : UnitalLGroupCat.{u}} (f : G ⟶ H) :
    gammaFunctor.map f = UnitIntervalPseudoMV.mapHom f := rfl

/-- The universal-group functor `Ψ : PMVCat ⥤ UnitalLGroupCat`. -/
@[expose]
noncomputable def psiFunctor : PMVCat.{u} ⥤ UnitalLGroupCat.{u} where
  obj M :=
    ⟨UniversalGroup M.carrier, universalUnit M.carrier, isStrongOrderUnit_universalUnit M.carrier⟩
  map {_ M₂} φ :=
    UniversalGroup.liftUnitalHom ((universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ)
  map_id _ := (UniversalGroup.liftUnitalHom_unique _ fun _ ↦ rfl).symm
  map_comp {M₁ M₂ M₃} f g := (UniversalGroup.liftUnitalHom_unique _ fun x ↦ by
    let f' : PseudoMVHom M₁.carrier M₂.carrier := f
    let g' : PseudoMVHom M₂.carrier M₃.carrier := g
    change UniversalGroup.liftUnitalHom
        ((universalUnitIntervalEquiv M₃.carrier).toPseudoMVHom.comp g')
        (UniversalGroup.liftUnitalHom
          ((universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp f')
          (universalUnitIntervalEquiv M₁.carrier x).val) =
      (universalUnitIntervalEquiv M₃.carrier (g' (f' x))).val
    rw [UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv]
    exact UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv _ _).symm

/-- Object action of `psiFunctor`. -/
@[simp]
lemma psiFunctor_obj (M : PMVCat.{u}) :
    psiFunctor.obj M = ⟨UniversalGroup M.carrier, universalUnit M.carrier,
      isStrongOrderUnit_universalUnit M.carrier⟩ := rfl

/-- Morphism action of `psiFunctor`. -/
@[simp]
lemma psiFunctor_map {M₁ M₂ : PMVCat.{u}} (φ : M₁ ⟶ M₂) :
    psiFunctor.map φ = UniversalGroup.liftUnitalHom
      ((universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ) := rfl

/-- Turn a `PseudoMVEquiv` into a categorical isomorphism in `PMVCat`. -/
@[expose]
def pmvIsoOfEquiv {M N : PMVCat.{u}} (e : PseudoMVEquiv M.carrier N.carrier) : M ≅ N where
  hom := e.toPseudoMVHom
  inv := e.symm.toPseudoMVHom
  hom_inv_id := by
    change e.symm.toPseudoMVHom.comp e.toPseudoMVHom = PseudoMVHom.id M.carrier
    ext x; simp [PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply]
  inv_hom_id := by
    change e.toPseudoMVHom.comp e.symm.toPseudoMVHom = PseudoMVHom.id N.carrier
    ext y; simp [PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply]

/-- Definitional forward morphism of `pmvIsoOfEquiv`. -/
@[simp]
lemma pmvIsoOfEquiv_hom {M N : PMVCat.{u}} (e : PseudoMVEquiv M.carrier N.carrier) :
    (pmvIsoOfEquiv e).hom = e.toPseudoMVHom := rfl

/-- Turn a `UnitalOrderAddMonoidIso` into a categorical isomorphism in `UnitalLGroupCat`. -/
@[expose]
def unitalIsoOfIso {G H : UnitalLGroupCat.{u}}
    (e : UnitalOrderAddMonoidIso G.carrier H.carrier G.unit H.unit) : G ≅ H where
  hom := e.toUnitalLatticeAddMonoidHom
  inv := e.symm.toUnitalLatticeAddMonoidHom
  hom_inv_id := by
    change e.symm.toUnitalLatticeAddMonoidHom.comp e.toUnitalLatticeAddMonoidHom =
      UnitalLatticeAddMonoidHom.id G.carrier G.unit
    ext x; simp [UnitalLatticeAddMonoidHom.comp_apply,
      UnitalOrderAddMonoidIso.toUnitalLatticeAddMonoidHom_apply]
  inv_hom_id := by
    change e.toUnitalLatticeAddMonoidHom.comp e.symm.toUnitalLatticeAddMonoidHom =
      UnitalLatticeAddMonoidHom.id H.carrier H.unit
    ext y; simp [UnitalLatticeAddMonoidHom.comp_apply,
      UnitalOrderAddMonoidIso.toUnitalLatticeAddMonoidHom_apply]

/-- Definitional forward morphism of `unitalIsoOfIso`. -/
@[simp]
lemma unitalIsoOfIso_hom {G H : UnitalLGroupCat.{u}}
    (e : UnitalOrderAddMonoidIso G.carrier H.carrier G.unit H.unit) :
    (unitalIsoOfIso e).hom = e.toUnitalLatticeAddMonoidHom := rfl

/-- Natural isomorphism `Γ ∘ Ψ ≅ Id` on `PMVCat`. -/
noncomputable def gammaCompPsiIso : psiFunctor.{u} ⋙ gammaFunctor.{u} ≅ 𝟭 PMVCat.{u} :=
  (NatIso.ofComponents
    (fun M ↦ pmvIsoOfEquiv (universalUnitIntervalEquiv M.carrier))
    fun {M₁ M₂} φ ↦ by
      let φ' : PseudoMVHom M₁.carrier M₂.carrier := φ
      change (universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ' =
        (UnitIntervalPseudoMV.mapHom (UniversalGroup.liftUnitalHom
          ((universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ'))).comp
            (universalUnitIntervalEquiv M₁.carrier).toPseudoMVHom
      refine PseudoMVHom.ext fun x ↦ UnitIntervalPseudoMV.ext ?_
      rw [PseudoMVHom.comp_apply, PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
        PseudoMVEquiv.toPseudoMVHom_apply, UnitIntervalPseudoMV.val_mapHom_apply,
        UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv]
      rfl).symm

/-- Natural isomorphism `Ψ ∘ Γ ≅ Id` on `UnitalLGroupCat`. -/
noncomputable def psiCompGammaIso :
    gammaFunctor.{u} ⋙ psiFunctor.{u} ≅ 𝟭 UnitalLGroupCat.{u} :=
  NatIso.ofComponents
    (fun G ↦ unitalIsoOfIso (UnitIntervalPseudoMV.universalGroupEquiv G.isStrongOrderUnit))
    fun {G₁ G₂} f ↦ by
      let f' : UnitalLatticeAddMonoidHom G₁.carrier G₂.carrier G₁.unit G₂.unit := f
      change (UnitIntervalPseudoMV.universalGroupEquiv
          G₂.isStrongOrderUnit).toUnitalLatticeAddMonoidHom.comp
          (UniversalGroup.liftUnitalHom ((universalUnitIntervalEquiv _).toPseudoMVHom.comp
            (UnitIntervalPseudoMV.mapHom f'))) =
        f'.comp (UnitIntervalPseudoMV.universalGroupEquiv
          G₁.isStrongOrderUnit).toUnitalLatticeAddMonoidHom
      refine (UniversalGroup.liftUnitalHom_unique
          (UnitIntervalPseudoMV.mapHom f') fun x ↦ ?_).trans
        (UniversalGroup.liftUnitalHom_unique (UnitIntervalPseudoMV.mapHom f') fun x ↦ ?_).symm
      · rw [UnitalLatticeAddMonoidHom.comp_apply,
          UnitalOrderAddMonoidIso.toUnitalLatticeAddMonoidHom_apply,
          UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv,
          PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
          UnitIntervalPseudoMV.universalGroupEquiv_apply,
          UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv]
        rfl
      · rw [UnitalLatticeAddMonoidHom.comp_apply,
          UnitalOrderAddMonoidIso.toUnitalLatticeAddMonoidHom_apply,
          UnitIntervalPseudoMV.universalGroupEquiv_apply,
          UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv,
          UnitIntervalPseudoMV.val_mapHom_apply]
        rfl

/-- Equivalence of categories between unital $\ell$-groups and pseudo MV-algebras. -/
noncomputable def gammaPsiEquivalence : UnitalLGroupCat.{u} ≌ PMVCat.{u} :=
  CategoryTheory.Equivalence.mk gammaFunctor psiFunctor psiCompGammaIso.symm gammaCompPsiIso

/-- `psiFunctor` reflects and preserves injectivity of homomorphisms. -/
theorem psiFunctor_map_injective_iff {M₁ M₂ : PMVCat.{u}} (φ : M₁ ⟶ M₂) :
    Function.Injective (psiFunctor.map φ) ↔ Function.Injective φ := by
  let φ' : PseudoMVHom M₁.carrier M₂.carrier := φ
  change Function.Injective (UniversalGroup.liftUnitalHom
      ((universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ')) ↔ Function.Injective φ'
  rw [UniversalGroup.liftUnitalHom_injective_iff]
  refine ⟨fun h x y hxy ↦ h ?_, fun h x y hxy ↦
    h ((universalUnitIntervalEquiv M₂.carrier).injective
      (by simpa [PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply] using hxy))⟩
  simp [PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply, hxy]

/-- `psiFunctor` reflects and preserves surjectivity of homomorphisms. -/
theorem psiFunctor_map_surjective_iff {M₁ M₂ : PMVCat.{u}} (φ : M₁ ⟶ M₂) :
    Function.Surjective (psiFunctor.map φ) ↔ Function.Surjective φ := by
  let φ' : PseudoMVHom M₁.carrier M₂.carrier := φ
  let ψφ := UniversalGroup.liftUnitalHom
    ((universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ')
  change Function.Surjective ψφ ↔ Function.Surjective φ'
  have hcomm : (UnitIntervalPseudoMV.mapHom ψφ).comp
      (universalUnitIntervalEquiv M₁.carrier).toPseudoMVHom =
      (universalUnitIntervalEquiv M₂.carrier).toPseudoMVHom.comp φ' :=
    PseudoMVHom.ext fun x ↦ UnitIntervalPseudoMV.ext
      ((UnitIntervalPseudoMV.val_mapHom_apply _ _).trans
        (UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv _ x))
  rw [← UnitIntervalPseudoMV.mapHom_surjective_iff
    (isStrongOrderUnit_universalUnit M₂.carrier) ψφ]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h (universalUnitIntervalEquiv M₂.carrier y)
    obtain ⟨x, hx⟩ := (universalUnitIntervalEquiv M₁.carrier).surjective z
    have hcomp := DFunLike.congr_fun hcomm x
    rw [PseudoMVHom.comp_apply, PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
      PseudoMVEquiv.toPseudoMVHom_apply] at hcomp
    exact ⟨x, (universalUnitIntervalEquiv M₂.carrier).injective
      (hcomp.symm.trans ((congrArg (UnitIntervalPseudoMV.mapHom ψφ) hx).trans hz))⟩
  · obtain ⟨x, hx⟩ := h ((universalUnitIntervalEquiv M₂.carrier).symm y)
    refine ⟨universalUnitIntervalEquiv M₁.carrier x, ?_⟩
    have hcomp := DFunLike.congr_fun hcomm x
    rw [PseudoMVHom.comp_apply, PseudoMVHom.comp_apply, PseudoMVEquiv.toPseudoMVHom_apply,
      PseudoMVEquiv.toPseudoMVHom_apply, hx, PseudoMVEquiv.apply_symm_apply] at hcomp
    exact hcomp

end CategoricalEquivalence

section ImplicativeIdentities

variable {M : Type*} [PseudoMVAlgebra M]

/-- Left and right residuation-meet identity: `x ⊙ (x → y) = x ⊓ y ≤ y` and
`(x ⇝ y) ⊙ x = x ⊓ y ≤ y`. -/
theorem pmv_prop_i (x y : M) :
    (pMul x (pImpL x y) = x ⊓ y ∧ x ⊓ y ≤ y) ∧
      (pMul (pImpR x y) x = x ⊓ y ∧ x ⊓ y ≤ y) :=
  ⟨⟨pMul_pImpL x y, inf_le_right⟩, ⟨pImpR_pMul x y, inf_le_right⟩⟩

/-- Join expressed via iterated implications: `x ⊔ y = (x → y) ⇝ y = (x ⇝ y) → y`. -/
theorem pmv_prop_ii (x y : M) :
    x ⊔ y = pImpR (pImpL x y) y ∧ x ⊔ y = pImpL (pImpR x y) y :=
  ⟨by rw [pImpR_def, pImpL_def, pNegR_add, pNegR_pNegL_eq, ← sup_eq_add_pMul_pNegR, sup_comm],
   by rw [pImpL_def, pImpR_def, pNegL_add, pNegL_pNegR_eq, ← sup_eq_pMul_pNegL_add]⟩

/-- Currying identities for left and right implications. -/
theorem pmv_prop_iii (x y z : M) :
    pImpL (pMul x y) z = pImpL y (pImpL x z) ∧
      pImpR (pMul x y) z = pImpR x (pImpR y z) :=
  ⟨by rw [pImpL_def, pNegL_pMul, add_assoc, ← pImpL_def, ← pImpL_def],
   by rw [pImpR_def, pNegR_pMul, ← add_assoc, ← pImpR_def, ← pImpR_def]⟩

/-- Residuation of product with the same factor: `x → (x ⊙ y) = (x → 0) ⊔ y` and
`x ⇝ (y ⊙ x) = (x ⇝ 0) ⊔ y`. -/
theorem pmv_prop_iv (x y : M) :
    pImpL x (pMul x y) = pImpL x 0 ⊔ y ∧
      pImpR x (pMul y x) = pImpR x 0 ⊔ y :=
  ⟨by rw [pImpL_zero, sup_eq_add_pMul_pNegR, pNegR_pNegL_eq, ← pImpL_def],
   by rw [pImpR_zero, sup_comm, sup_eq_pMul_pNegL_add, pNegL_pNegR_eq, ← pImpR_def]⟩

/-- Exchange identity between left and right implications: `x → (y ⇝ z) = y ⇝ (x → z)`. -/
theorem pmv_prop_v (x y z : M) : pImpL x (pImpR y z) = pImpR y (pImpL x z) := by
  rw [pImpL_def, pImpR_def, pImpR_def, pImpL_def, add_assoc]

/-- Residuation adjunction equivalences: `x ⊙ y ≤ z ↔ y ≤ x → z ↔ x ≤ y ⇝ z`. -/
theorem pmv_prop_vi (x y z : M) :
    (pMul x y ≤ z ↔ y ≤ pImpL x z) ∧ (pMul x y ≤ z ↔ x ≤ pImpR y z) :=
  ⟨pMul_le_iff_le_pImpL x y z, pMul_le_iff_le_pImpR x y z⟩

/-- Four residuated expressions for `x ⊓ y`. -/
theorem pmv_prop_vii (x y : M) :
    x ⊓ y = pMul x (pImpL x y) ∧ x ⊓ y = pMul y (pImpL y x) ∧
      x ⊓ y = pMul (pImpR y x) y ∧ x ⊓ y = pMul (pImpR x y) x :=
  ⟨(pMul_pImpL x y).symm, by rw [inf_comm, pMul_pImpL],
    by rw [inf_comm, pImpR_pMul], (pImpR_pMul x y).symm⟩

/-- Distributivity of left and right implications over binary meets in the consequent. -/
theorem pmv_prop_viii (x y z : M) :
    pImpL x (y ⊓ z) = pImpL x y ⊓ pImpL x z ∧
      pImpR x (y ⊓ z) = pImpR x y ⊓ pImpR x z :=
  ⟨pImpL_inf x y z, pImpR_inf x y z⟩

/-- Product decomposition of `x → (y ⊓ z)` and `x ⇝ (y ⊓ z)`. -/
theorem pmv_prop_ix (x y z : M) :
    pImpL x (y ⊓ z) = pMul (pImpL x y) (pImpL (x ⊓ y) z) ∧
      pImpR x (y ⊓ z) = pMul (pImpR (x ⊓ y) z) (pImpR x y) :=
  ⟨by rw [← pMul_pImpL x y, (pmv_prop_iii x (pImpL x y) z).1, pMul_pImpL, pImpL_inf],
   by rw [← pImpR_pMul x y, (pmv_prop_iii (pImpR x y) x z).2, pImpR_pMul, pImpR_inf]⟩

/-- Distributivity of left and right implications over binary meets in the antecedent. -/
theorem pmv_prop_x (x y z : M) :
    pImpL (x ⊓ y) z = pImpL x z ⊔ pImpL y z ∧
      pImpR (x ⊓ y) z = pImpR x z ⊔ pImpR y z :=
  ⟨inf_pImpL x y z, inf_pImpR x y z⟩

/-- Antitonicity of left and right implications in the first argument. -/
theorem pmv_prop_xi {x y : M} (h : x ≤ y) (z : M) :
    pImpL y z ≤ pImpL x z ∧ pImpR y z ≤ pImpR x z :=
  ⟨pImpL_mono h le_rfl, pImpR_mono h le_rfl⟩

end ImplicativeIdentities

section IdealsAndCongruences

variable {M : Type*} [PseudoMVAlgebra M]

/-- Normal ideals characterized via coset equality and symmetry of `pSubL`/`pSubR`, together
with normality of homomorphism kernels. -/
theorem ideal_normal_characterizations (I : PseudoMVIdeal M) :
    (I.IsNormal ↔ ∀ x : M, I.leftCoset x = I.rightCoset x) ∧
      (I.IsNormal ↔ ∀ x y : M, pSubL x y ∈ I ↔ pSubR x y ∈ I) ∧
      (∀ {N : Type*} [PseudoMVAlgebra N] (φ : PseudoMVHom M N), φ.ker.IsNormal) :=
  ⟨I.isNormal_iff_leftCoset_eq_rightCoset, I.isNormal_iff, fun φ ↦ φ.isNormal_ker⟩

/-- Equivalent prime-ideal conditions `(P1)` and `(P2)` in terms of `pSubL` and `pSubR`. -/
theorem ideal_isPrime_iff_pSubL_or_pSubR (P : PseudoMVIdeal M) :
    (P.IsPrime ↔ (1 : M) ∉ P ∧ ∀ x y : M, pSubL x y ∈ P ∨ pSubL y x ∈ P) ∧
      (P.IsPrime ↔ (1 : M) ∉ P ∧ ∀ x y : M, pSubR x y ∈ P ∨ pSubR y x ∈ P) :=
  ⟨P.isPrime_iff_pSubL_mem_or, P.isPrime_iff_pSubR_mem_or⟩

/-- Order isomorphism between congruences and normal ideals, together with the quotient algebra
operations. -/
theorem congruence_orderIso_normalIdeal_and_quotient_ops :
    Nonempty (PseudoMVCongruence M ≃o {I : PseudoMVIdeal M // I.IsNormal}) ∧
      (∀ (I : PseudoMVIdeal M) [I.IsNormalClass] (x y : M),
        I.quotientMk (x + y) = I.quotientMk x + I.quotientMk y ∧
        I.quotientMk (pNegL x) = pNegL (I.quotientMk x) ∧
        I.quotientMk (pNegR x) = pNegR (I.quotientMk x) ∧
        I.quotientMk 0 = 0 ∧
        I.quotientMk 1 = 1) :=
  ⟨⟨PseudoMVCongruence.orderIsoNormalIdeal M⟩, fun I _ x y ↦
    ⟨I.quotientMk_add x y, I.quotientMk_pNegL x, I.quotientMk_pNegR x,
      I.quotientMk_zero, I.quotientMk_one⟩⟩

end IdealsAndCongruences

section Representability

universe u

/-- A pseudo MV-algebra `M` is representable iff it embeds as a subdirect product of linearly
ordered pseudo MV-algebras. -/
theorem isRepresentablePseudoMV_iff_subdirect_chains (M : Type u) [PseudoMVAlgebra M] :
    IsRepresentablePseudoMV M ↔
      ∃ (J : Type u) (L : J → Type u) (_ : ∀ j : J, PseudoMVAlgebra (L j))
        (_ : ∀ j : J, IsPseudoMVChain (L j)) (φ : PseudoMVHom M (∀ j : J, L j)),
        Function.Injective φ ∧ ∀ j : J, Function.Surjective ((PseudoMVHom.proj L j).comp φ) := by
  refine ⟨fun hrep ↦ ?_, fun ⟨J, L, hinst, hchain, φ, hinj, _⟩ ↦ by
    apply ((isRepresentablePseudoMV_tfae M).out 1 3).mpr; exact ⟨J, L, hinst, hchain, φ, hinj⟩⟩
  refine ⟨{P : PseudoMVIdeal M // P.IsPrime ∧ P.IsNormal}, fun P ↦ P.1.Quotient,
    inferInstance, isPseudoMVChain_primeNormalQuotient, primeNormalQuotientPi M,
    ((isRepresentablePseudoMV_tfae M).out 1 2).mp hrep, fun P q ↦ ?_⟩
  obtain ⟨x, hx⟩ := P.1.quotientMk_surjective q
  exact ⟨x, by rwa [PseudoMVHom.comp_apply, PseudoMVHom.proj_apply, primeNormalQuotientPi_apply]⟩

/-- A pseudo MV-algebra `M` is representable iff every principal polar `a^⊥` is normal. -/
theorem isRepresentablePseudoMV_iff_forall_isNormal_principalPolar (M : Type u)
    [PseudoMVAlgebra M] :
    IsRepresentablePseudoMV M ↔ ∀ a : M, (PseudoMVIdeal.principalPolar a).IsNormal :=
  (isRepresentablePseudoMV_tfae M).out 1 6

/-- A unital unit-interval pseudo MV-algebra `Γ(G, u)` is representable iff `G` is a
representable $\ell$-group. -/
theorem isRepresentablePseudoMV_unitInterval_iff {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) :
    IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) ↔ IsRepresentableLatticeGroup G :=
  (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).symm

end Representability

end

end Papers.arxiv_2210_09350
