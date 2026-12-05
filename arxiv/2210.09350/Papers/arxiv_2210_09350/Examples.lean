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

public import Papers.arxiv_2210_09350.SquareRootExamples
public import Papers.arxiv_2210_09350.AlgebraAndVarieties
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

/-!
# Semidirect Lexicographic Products and Non-Symmetric Weak Square Roots (`arxiv-2210.09350`)

Formalizes Section 6 of Anatolij Dvurečenskij and Omid Zahiri, *"Some results on pseudo
MV-algebras with square roots"* (`arXiv:2210.09350`), under standard Lean axioms:
`SemidirectLexProd` (group/order/lattice iff `Std.Total`, unit `⟨u, 0⟩`, `pNegL`/`pNegR`,
symmetry), `PosRealAffineGroup` & Example 6.1 (`exExampleRoot`, `(Sq3)`/standardness
failures, typos, `pmvSQClass.{w} ⊂ pmvWSQClass.{w}`, Example 3.6(2)), and
`ExpAffineGroup` & Example 6.2.
-/

namespace Papers.arxiv_2210_09350
open PseudoMVAlgebra FirstOrder FirstOrder.Language CategoryTheory
attribute [local simp] SquareRootImage.apply_zero_le
attribute [local instance] UnitalLGroupCat.addGroup UnitalLGroupCat.lattice
public section
section SemidirectLexicographicProduct

/-- Right-action law on `φ : H → (G ≃+o G)`: `φ 0 = id` and `φ (a + b) = (φ a).trans (φ b)`
(diagram-order composition `φ_b ∘ φ_a`, required for associativity when `H` is non-abelian). -/
@[expose] def IsRightOrderAutAction {H G : Type*} [AddGroup H] [AddZeroClass G] [Preorder G]
    (φ : H → (G ≃+o G)) : Prop :=
  φ 0 = OrderAddMonoidIso.refl G ∧ ∀ a b : H, φ (a + b) = (φ a).trans (φ b)

/-- Unfolding characterization of `IsRightOrderAutAction`. -/
@[simp, grind =] lemma isRightOrderAutAction_iff {H G : Type*} [AddGroup H] [AddZeroClass G]
    [Preorder G] (φ : H → (G ≃+o G)) : IsRightOrderAutAction φ ↔
      φ 0 = OrderAddMonoidIso.refl G ∧ ∀ a b : H, φ (a + b) = (φ a).trans (φ b) := Iff.rfl
/-- When `H` is abelian, `φ_{a+b} = φ_b ∘ φ_a` coincides with `φ_{a+b} = φ_a ∘ φ_b`. -/
theorem isRightOrderAutAction_iff_of_addComm {H G : Type*} [AddCommGroup H] [AddZeroClass G]
    [Preorder G] (φ : H → (G ≃+o G)) : IsRightOrderAutAction φ ↔
      φ 0 = OrderAddMonoidIso.refl G ∧ ∀ a b : H, φ (a + b) = (φ b).trans (φ a) :=
  ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun a b ↦ add_comm a b ▸ h b a⟩,
   fun ⟨h0, h⟩ ↦ ⟨h0, fun a b ↦ add_comm a b ▸ h b a⟩⟩
/-- Semidirect lexicographic product $H \semid G$ associated to `φ : H → (G ≃+o G)`. -/
structure SemidirectLexProd (H G : Type*) [Add G] [Preorder G] (φ : H → (G ≃+o G)) where
  /-- First (dominating) coordinate in `H`. -/
  fst : H
  /-- Second (fiber) coordinate in `G`. -/
  snd : G

namespace SemidirectLexProd
/-- Coordinatewise extensionality for `SemidirectLexProd H G φ`. -/
@[ext] theorem ext {H G : Type*} [Add G] [Preorder G] {φ : H → (G ≃+o G)}
    {p q : SemidirectLexProd H G φ} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q := by
  cases p; cases q; subst h₁ h₂; rfl
section GroupStructure
variable {H G : Type*} [AddGroup H] [AddGroup G] [Preorder G] {φ : H → (G ≃+o G)}
/-- Neutral element `(0, 0)` of `SemidirectLexProd H G φ`. -/
instance instZero : Zero (SemidirectLexProd H G φ) := ⟨⟨0, 0⟩⟩
/-- Semidirect addition `(h₁, g₁) + (h₂, g₂) = (h₁ + h₂, φ_{h₂}(g₁) + g₂)`. -/
instance instAdd : Add (SemidirectLexProd H G φ) :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, φ q.fst p.snd + q.snd⟩⟩
/-- Semidirect inverse `-(h, g) = (-h, φ_{-h}(-g))`. -/
instance instNeg : Neg (SemidirectLexProd H G φ) := ⟨fun p ↦ ⟨-p.fst, φ (-p.fst) (-p.snd)⟩⟩
/-- Semidirect subtraction defined as `p + (-q)`. -/
instance instSub : Sub (SemidirectLexProd H G φ) := ⟨fun p q ↦ p + (-q)⟩
/-- First coordinate of `0` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma zero_fst : (0 : SemidirectLexProd H G φ).fst = 0 := rfl
/-- Second coordinate of `0` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma zero_snd : (0 : SemidirectLexProd H G φ).snd = 0 := rfl
/-- First coordinate of `p + q` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma add_fst (p q : SemidirectLexProd H G φ) :
    (p + q).fst = p.fst + q.fst := rfl
/-- Second coordinate of `p + q` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma add_snd (p q : SemidirectLexProd H G φ) :
    (p + q).snd = φ q.fst p.snd + q.snd := rfl
/-- First coordinate of `-p` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma neg_fst (p : SemidirectLexProd H G φ) : (-p).fst = -p.fst := rfl
/-- Second coordinate of `-p` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma neg_snd (p : SemidirectLexProd H G φ) :
    (-p).snd = φ (-p.fst) (-p.snd) := rfl
/-- First coordinate of `p - q` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma sub_fst (p q : SemidirectLexProd H G φ) :
    (p - q).fst = p.fst - q.fst := (sub_eq_add_neg p.fst q.fst).symm
/-- Second coordinate of `p - q` in `SemidirectLexProd H G φ`. -/
@[simp, grind =] lemma sub_snd (p q : SemidirectLexProd H G φ) :
    (p - q).snd = φ (-q.fst) (p.snd - q.snd) := by
  change φ (-q.fst) p.snd + φ (-q.fst) (-q.snd) = _; rw [← map_add, sub_eq_add_neg]
/-- Associativity of semidirect addition holds iff `φ (a + b) = (φ a).trans (φ b)`. -/
theorem add_assoc_iff_rightAction (h0 : φ 0 = OrderAddMonoidIso.refl G) :
    (∀ p q r : SemidirectLexProd H G φ, (p + q) + r = p + (q + r)) ↔
      IsRightOrderAutAction φ := by
  refine ⟨fun ha ↦ ⟨h0, fun a b ↦ OrderAddMonoidIso.ext fun g ↦ ?_⟩,
    fun ⟨_, ha⟩ p q r ↦ ext (add_assoc p.fst q.fst r.fst) ?_⟩
  · simpa [OrderAddMonoidIso.trans_apply] using (congrArg snd (ha ⟨0, g⟩ ⟨a, 0⟩ ⟨b, 0⟩)).symm
  · have hc := congrArg (· p.snd) (ha q.fst r.fst).symm; rw [OrderAddMonoidIso.trans_apply] at hc
    simp only [add_fst, add_snd, map_add (φ r.fst), add_assoc, hc]
/-- Additive group structure on `SemidirectLexProd H G φ` for a right action `φ`. -/
instance instAddGroup [hφ : Fact (IsRightOrderAutAction φ)] :
    AddGroup (SemidirectLexProd H G φ) where
  zero := 0; add := (· + ·); neg := (- ·); sub := (· - ·); sub_eq_add_neg _ _ := rfl
  add_assoc := (add_assoc_iff_rightAction hφ.out.1).mpr hφ.out
  zero_add p := ext (zero_add p.fst) (by simp); nsmul := nsmulRec; zsmul := zsmulRec
  add_zero p := ext (add_zero p.fst) (by simp [hφ.out.1])
  neg_add_cancel p := ext (neg_add_cancel p.fst) <| by
    simp only [add_snd, neg_snd, zero_snd]
    rw [← OrderAddMonoidIso.trans_apply, ← hφ.out.2 (-p.fst) p.fst, neg_add_cancel, hφ.out.1]
    exact neg_add_cancel p.snd
end GroupStructure

section OrderAndLattice
/-- Lexicographic partial order on `SemidirectLexProd H G φ`. -/
@[instance_reducible] instance instPartialOrder {H G : Type*} [Add G] [PartialOrder H]
    [PartialOrder G] (φ : H → (G ≃+o G)) : PartialOrder (SemidirectLexProd H G φ) :=
  PartialOrder.lift (fun p ↦ toLex (p.fst, p.snd)) fun _ _ h ↦
    ext (congrArg (fun z : H ×ₗ G ↦ (ofLex z).1) h) (congrArg (fun z : H ×ₗ G ↦ (ofLex z).2) h)
/-- Order equivalence identifying `SemidirectLexProd H G φ` with `H ×ₗ G`. -/
@[expose] def orderIsoProdLex {H G : Type*} [Add G] [PartialOrder H] [PartialOrder G]
    (φ : H → (G ≃+o G)) : SemidirectLexProd H G φ ≃o H ×ₗ G where
  toFun p := toLex (p.fst, p.snd); invFun q := ⟨(ofLex q).1, (ofLex q).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl
/-- Lexicographic `≤` characterization on `SemidirectLexProd H G φ`. -/
@[simp, grind =] theorem le_iff {H G : Type*} [Add G] [PartialOrder H] [PartialOrder G]
    {φ : H → (G ≃+o G)} {p q : SemidirectLexProd H G φ} :
    p ≤ q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd) := Prod.Lex.toLex_le_toLex
/-- Lexicographic `<` characterization on `SemidirectLexProd H G φ`. -/
@[simp, grind =] theorem lt_iff {H G : Type*} [Add G] [PartialOrder H] [PartialOrder G]
    {φ : H → (G ≃+o G)} {p q : SemidirectLexProd H G φ} :
    p < q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd) := Prod.Lex.toLex_lt_toLex
/-- Left translation monotonicity on `SemidirectLexProd H G φ`. -/
instance instAddLeftMono {H G : Type*} [AddGroup H] [PartialOrder H] [AddLeftMono H]
    [AddGroup G] [PartialOrder G] [AddLeftMono G] {φ : H → (G ≃+o G)} :
    AddLeftMono (SemidirectLexProd H G φ) where
  elim c _ _ hpq := (le_iff.mp hpq).elim (fun h ↦ le_iff.mpr (.inl (add_lt_add_right h c.fst)))
    (fun ⟨e, h⟩ ↦ le_iff.mpr (.inr ⟨congrArg (c.fst + ·) e, by
      change φ _ c.snd + _ ≤ φ _ c.snd + _; rw [e]; exact add_le_add_right h _⟩))
/-- Right translation monotonicity on `SemidirectLexProd H G φ`. -/
instance instAddRightMono {H G : Type*} [AddGroup H] [PartialOrder H] [AddRightMono H]
    [AddGroup G] [PartialOrder G] [AddRightMono G] {φ : H → (G ≃+o G)} :
    AddRightMono (SemidirectLexProd H G φ) where
  elim c _ _ hpq := (le_iff.mp hpq).elim (fun h ↦ le_iff.mpr (.inl (add_lt_add_left h c.fst)))
    (fun ⟨e, h⟩ ↦ le_iff.mpr (.inr ⟨congrArg (· + c.fst) e, by
      change φ c.fst _ + c.snd ≤ φ c.fst _ + c.snd
      exact add_le_add_left ((OrderIsoClass.map_le_map_iff (φ c.fst)).mpr h) c.snd⟩))
/-- Lexicographic `Lattice` builder for `SemidirectLexProd H G φ` from a total order on `H`. -/
@[instance_reducible, expose] def latticeOfTotal {H G : Type*} [PartialOrder H] [Add G]
    [Lattice G] (φ : H → (G ≃+o G)) (htot : Std.Total (α := H) (· ≤ ·))
    [DecidableRel (· < · : H → H → Prop)] : Lattice (SemidirectLexProd H G φ) :=
  have heq {a b : H} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b := (htot.total a b).elim
    (fun h ↦ (lt_or_eq_of_le h).resolve_left h1) fun h ↦ ((lt_or_eq_of_le h).resolve_left h2).symm
  { __ := instPartialOrder φ
    sup p q := if p.fst < q.fst then q else if q.fst < p.fst then p else ⟨p.fst, p.snd ⊔ q.snd⟩
    inf p q := if p.fst < q.fst then p else if q.fst < p.fst then q else ⟨p.fst, p.snd ⊓ q.snd⟩
    le_sup_left _ _ := by split_ifs <;> simp [le_iff, *]
    le_sup_right _ _ := by
      split_ifs with h1 h2
      exacts [le_rfl, le_iff.mpr (.inl h2), le_iff.mpr (.inr ⟨(heq h1 h2).symm, le_sup_right⟩)]
    sup_le _ _ _ h1 h2 := by
      split_ifs with ha hb; exacts [h2, h1, (le_iff.mp h1).elim (le_iff.mpr ∘ .inl) fun ⟨e, x⟩ ↦
        (le_iff.mp h2).elim (le_iff.mpr ∘ .inl ∘ (heq ha hb).trans_lt)
          fun ⟨_, y⟩ ↦ le_iff.mpr (.inr ⟨e, sup_le x y⟩)]
    inf_le_left _ _ := by split_ifs <;> simp [le_iff, *]
    inf_le_right _ _ := by
      split_ifs with h1 h2
      exacts [le_iff.mpr (.inl h1), le_rfl, le_iff.mpr (.inr ⟨heq h1 h2, inf_le_right⟩)]
    le_inf _ _ _ h1 h2 := by
      split_ifs with ha hb; exacts [h1, h2, (le_iff.mp h1).elim (le_iff.mpr ∘ .inl) fun ⟨e, x⟩ ↦
        (le_iff.mp h2).elim (fun h ↦ le_iff.mpr (.inl (h.trans_eq (heq ha hb).symm)))
          fun ⟨_, y⟩ ↦ le_iff.mpr (.inr ⟨e, le_inf x y⟩)] }
/-- A `Lattice` compatible with the lexicographic order on `SemidirectLexProd H G φ` exists iff
`H` is linearly ordered (assuming `[Nontrivial G]`). -/
theorem exists_lattice_iff_total {H G : Type*} [PartialOrder H] [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] [Nontrivial G] (φ : H → (G ≃+o G)) :
    (∃ L : Lattice (SemidirectLexProd H G φ), L.toPartialOrder = instPartialOrder φ) ↔
      Std.Total (α := H) (· ≤ ·) := by
  let e := orderIsoProdLex (H := H) (G := G) φ
  refine ⟨fun ⟨L, hL⟩ ↦ (prodLex_lub_glb_iff_total (H := H) (G := G)).mp fun x y ↦ ?_,
    fun htot ↦ by classical exact ⟨latticeOfTotal φ htot, rfl⟩⟩
  have hle : L.toLE = (instPartialOrder φ).toLE := congrArg (·.toLE) hL
  exact ⟨⟨e _, by
      simpa [Set.image_pair] using (e.isLUB_image (s := {e.symm x, e.symm y})).mpr
        (by simpa using hle ▸ @isLUB_pair _ L.toSemilatticeSup (e.symm x) (e.symm y))⟩,
    ⟨e _, by
      simpa [Set.image_pair] using (e.isGLB_image (s := {e.symm x, e.symm y})).mpr
        (by simpa using hle ▸ @isGLB_pair _ L.toSemilatticeInf (e.symm x) (e.symm y))⟩⟩
/-- Lexicographic `Lattice` on `SemidirectLexProd H G φ` for `[LinearOrder H] [Lattice G]`. -/
@[instance_reducible] instance instLattice {H G : Type*} [LinearOrder H] [Add G] [Lattice G]
    (φ : H → (G ≃+o G)) : Lattice (SemidirectLexProd H G φ) := latticeOfTotal φ ⟨le_total⟩
end OrderAndLattice
section UnitIntervalFormulas
variable {H G : Type*} [AddGroup H] [LinearOrder H] [AddLeftMono H] [AddRightMono H]
  [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {φ : H → (G ≃+o G)} [hφ : Fact (IsRightOrderAutAction φ)]
/-- Nonnegativity fact `0 ≤ ⟨u, 0⟩` in `SemidirectLexProd H G φ` from `[Fact (0 ≤ u)]`. -/
instance instFactZeroLeMkZero {u : H} [hu0 : Fact (0 ≤ u)] :
    Fact ((0 : SemidirectLexProd H G φ) ≤ ⟨u, 0⟩) :=
  ⟨(eq_or_lt_of_le hu0.out).elim (fun h0 ↦ le_iff.mpr (.inr ⟨h0, le_rfl⟩)) (le_iff.mpr ∘ .inl)⟩
/-- If `u > 0` is a strong order unit of `H`, then `⟨u, 0⟩` is one of `SemidirectLexProd`. -/
theorem isStrongOrderUnit_mk_zero {u : H} (hu : Order.IsStrongOrderUnit u) (hu0 : 0 < u) :
    Order.IsStrongOrderUnit (⟨u, 0⟩ : SemidirectLexProd H G φ) := by
  have hns : ∀ n : ℕ, (n • (⟨u, 0⟩ : SemidirectLexProd H G φ)).fst = n • u :=
    Nat.rec (by simp) fun n ih ↦ by rw [succ_nsmul, add_fst, ih, succ_nsmul]
  rw [Order.isStrongOrderUnit_iff_exists_le]; refine ⟨le_iff.mpr (.inl hu0), fun p ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Order.isStrongOrderUnit_iff_exists_le.mp hu).2 p.fst
  exact ⟨n + 1, le_iff.mpr (.inl <| hns (n + 1) ▸
    hn.trans_lt ((lt_add_of_pos_right _ hu0).trans_eq (succ_nsmul u n).symm))⟩
omit [AddLeftMono H] [AddRightMono H] [AddLeftMono G] [AddRightMono G] in
/-- First coordinate of `x : UnitIntervalPseudoMV (SemidirectLexProd H G φ) ⟨u, 0⟩` lies in
`[0, u]`. -/
lemma fst_mem_icc_of_unitInterval {u : H}
    (x : UnitIntervalPseudoMV (SemidirectLexProd H G φ) ⟨u, 0⟩) : 0 ≤ x.val.fst ∧ x.val.fst ≤ u :=
  ⟨(le_iff.mp x.val_nonneg).elim le_of_lt (·.1.le),
   (le_iff.mp x.val_le_unit).elim le_of_lt (·.1.le)⟩
/-- Exact formula `(h, g)^- = (h^-, -(φ_{-h} g))` in `M^φ_{H,u}(G)`. -/
theorem unitInterval_pNegL_eq {u : H} [Fact (0 ≤ u)]
    (x : UnitIntervalPseudoMV (SemidirectLexProd H G φ) ⟨u, 0⟩) :
    let xH : UnitIntervalPseudoMV H u :=
      ⟨x.val.fst, (fst_mem_icc_of_unitInterval x).1, (fst_mem_icc_of_unitInterval x).2⟩
    (pNegL x).val.fst = (pNegL xH).val ∧ (pNegL x).val.snd = -(φ (-x.val.fst) x.val.snd) := by
  intro xH; rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_pNegL]
  exact ⟨sub_fst _ _, by simp [sub_snd, map_neg]⟩
/-- Exact formula `(h, g)^~ = (h^~, -(φ_{h^~} g))` in `M^φ_{H,u}(G)`. -/
theorem unitInterval_pNegR_eq {u : H} [Fact (0 ≤ u)]
    (x : UnitIntervalPseudoMV (SemidirectLexProd H G φ) ⟨u, 0⟩) :
    let xH : UnitIntervalPseudoMV H u :=
      ⟨x.val.fst, (fst_mem_icc_of_unitInterval x).1, (fst_mem_icc_of_unitInterval x).2⟩
    (pNegR x).val.fst = (pNegR xH).val ∧ (pNegR x).val.snd = -(φ (pNegR xH).val x.val.snd) := by
  intro xH; rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_pNegR]; refine ⟨rfl, ?_⟩
  change φ u (φ (-x.val.fst) (-x.val.snd)) + 0 = -(φ (-x.val.fst + u) x.val.snd)
  rw [add_zero, ← OrderAddMonoidIso.trans_apply, ← hφ.out.2 (-x.val.fst) u, map_neg]
/-- Symmetry of `M^φ_{H,u}(G)` holds iff `u ∈ AddSubgroup.center H` and `φ u = id`. -/
theorem isSymmetricPseudoMV_unitInterval_iff {u : H} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit (⟨u, 0⟩ : SemidirectLexProd H G φ)) :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV (SemidirectLexProd H G φ) ⟨u, 0⟩) ↔
      u ∈ AddSubgroup.center H ∧ ∀ g : G, φ u g = g := by
  rw [← UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu,
    AddSubgroup.mem_center_iff]
  exact ⟨fun h ↦ ⟨AddSubgroup.mem_center_iff.mpr fun a ↦ congrArg fst (h ⟨a, 0⟩),
      fun g ↦ by simpa [add_snd] using congrArg snd (h ⟨0, g⟩)⟩,
    fun ⟨huc, hφu⟩ p ↦ ext (AddSubgroup.mem_center_iff.mp huc p.fst)
      (by simp only [add_snd, map_zero, zero_add, add_zero, hφu p.snd])⟩
/-- When `u ∈ AddSubgroup.center H`, `M^φ_{H,u}(G)` is symmetric iff `φ u = id`. -/
theorem isSymmetricPseudoMV_unitInterval_iff_of_mem_center {u : H} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit (⟨u, 0⟩ : SemidirectLexProd H G φ))
    (huc : u ∈ AddSubgroup.center H) :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV (SemidirectLexProd H G φ) ⟨u, 0⟩) ↔
      ∀ g : G, φ u g = g :=
  (isSymmetricPseudoMV_unitInterval_iff hu).trans ⟨(·.2), fun h ↦ ⟨huc, h⟩⟩
end UnitIntervalFormulas
end SemidirectLexProd
end SemidirectLexicographicProduct

section PositiveRealAffineGroupAndExample

/-- Multiplicative positive real group `(0, ∞)` written additively for `SemidirectLexProd`. -/
structure PosRealMul : Type where
  /-- Positive real coordinate. -/
  val : ℝ
  /-- Strict positivity of `val`. -/
  pos : 0 < val

namespace PosRealMul
/-- Extensionality for `PosRealMul`. -/
@[ext] lemma ext {x y : PosRealMul} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl
/-- Neutral element `1` of `PosRealMul`. -/
instance : Zero PosRealMul := ⟨⟨1, one_pos⟩⟩
/-- Additive notation for multiplication in `PosRealMul`. -/
instance : Add PosRealMul := ⟨fun x y ↦ ⟨x.val * y.val, mul_pos x.pos y.pos⟩⟩
/-- Additive negation notation for multiplicative inverse in `PosRealMul`. -/
noncomputable instance : Neg PosRealMul := ⟨fun x ↦ ⟨x.val⁻¹, inv_pos.mpr x.pos⟩⟩
/-- Value of `0 : PosRealMul` is `1`. -/
@[simp, grind =] lemma zero_val : (0 : PosRealMul).val = 1 := rfl
/-- Value of `x + y` in `PosRealMul` is `x.val * y.val`. -/
@[simp, grind =] lemma add_val (x y : PosRealMul) : (x + y).val = x.val * y.val := rfl
/-- Value of `-x` in `PosRealMul` is `x.val⁻¹`. -/
@[simp, grind =] lemma neg_val (x : PosRealMul) : (-x).val = x.val⁻¹ := rfl
/-- Commutative additive group structure on `PosRealMul`. -/
noncomputable instance : AddCommGroup PosRealMul where
  zero := 0; add := (· + ·); neg := (- ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext (mul_assoc _ _ _); zero_add _ := ext (one_mul _)
  add_zero _ := ext (mul_one _); neg_add_cancel x := ext (inv_mul_cancel₀ x.pos.ne')
  add_comm _ _ := ext (mul_comm _ _)
/-- Linear order on `PosRealMul` lifted from `ℝ`. -/
noncomputable instance : LinearOrder PosRealMul := LinearOrder.lift' val fun _ _ h ↦ ext h
/-- Order comparison on `PosRealMul`. -/
@[simp, grind =] lemma le_iff {x y : PosRealMul} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
/-- Strict order comparison on `PosRealMul`. -/
@[simp, grind =] lemma lt_iff {x y : PosRealMul} : x < y ↔ x.val < y.val := Iff.rfl
/-- Left translation monotonicity on `PosRealMul`. -/
instance : AddLeftMono PosRealMul where elim c _ _ h := mul_le_mul_of_nonneg_left h c.pos.le
/-- Right translation monotonicity on `PosRealMul`. -/
instance : AddRightMono PosRealMul where elim c _ _ h := mul_le_mul_of_nonneg_right h c.pos.le
/-- Distinguished strong order unit `2` in `PosRealMul`. -/
@[expose] def unitTwo : PosRealMul := ⟨2, two_pos⟩
/-- Underlying real value of `PosRealMul.unitTwo` is `2`. -/
@[simp, grind =] lemma unitTwo_val : unitTwo.val = 2 := rfl
/-- Nonnegativity fact `0 ≤ unitTwo` in `PosRealMul`. -/
instance instFactZeroLeUnitTwo : Fact ((0 : PosRealMul) ≤ unitTwo) := ⟨le_iff.mpr (by norm_num)⟩
/-- `2` is a strong order unit of `PosRealMul`. -/
theorem isStrongOrderUnit_unitTwo : Order.IsStrongOrderUnit unitTwo := by
  have hns : ∀ k : ℕ, (k • unitTwo).val = (2 : ℝ) ^ k :=
    Nat.rec rfl fun k ih ↦ by rw [succ_nsmul, add_val, ih, unitTwo_val, pow_succ]
  rw [Order.isStrongOrderUnit_iff_nonneg]; refine ⟨Fact.out, fun x _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt x.val
  exact ⟨n, le_iff.mpr <| (hns n).symm ▸ hn.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
/-- Order-automorphism action `φ_h(g) = h * g` of `PosRealMul` on `ℝ`. -/
@[expose] noncomputable def scaleAction (h : PosRealMul) : ℝ ≃+o ℝ where
  toFun g := h.val * g; invFun g := h.val⁻¹ * g
  left_inv g := (by simp [h.pos.ne']); right_inv g := (by simp [h.pos.ne'])
  map_add' := mul_add h.val; map_le_map_iff' := mul_le_mul_iff_right₀ h.pos
/-- Evaluation of `PosRealMul.scaleAction h g`. -/
@[simp, grind =] lemma scaleAction_apply (h : PosRealMul) (g : ℝ) :
    scaleAction h g = h.val * g := rfl
/-- `PosRealMul.scaleAction` defines a right order-automorphism action on `ℝ`. -/
instance instFactIsRightOrderAutActionScaleAction : Fact (IsRightOrderAutAction scaleAction) :=
  ⟨⟨OrderAddMonoidIso.ext fun g ↦ one_mul g, fun a b ↦ OrderAddMonoidIso.ext fun g ↦ by
    simp only [OrderAddMonoidIso.trans_apply, scaleAction_apply, add_val]; ring⟩⟩
end PosRealMul

/-- Concrete affine $\ell$-group $H \semid \mathbb{R}$ on `(0, ∞) × ℝ` with operation
`(h₁, g₁) + (h₂, g₂) = (h₁ * h₂, h₂ * g₁ + g₂)` and lexicographic order. -/
structure PosRealAffineGroup : Type where
  /-- Positive scaling coordinate `h > 0`. -/
  h : ℝ
  /-- Strict positivity of `h`. -/
  hh : 0 < h
  /-- Real translation coordinate `g`. -/
  g : ℝ

namespace PosRealAffineGroup
/-- Coordinatewise extensionality for `PosRealAffineGroup`. -/
@[ext] lemma ext {p q : PosRealAffineGroup} (h₁ : p.h = q.h) (h₂ : p.g = q.g) : p = q := by
  cases p; cases q; subst h₁ h₂; rfl
/-- Neutral element `(1, 0)` of `PosRealAffineGroup`. -/
instance : Zero PosRealAffineGroup := ⟨⟨1, one_pos, 0⟩⟩
/-- Group operation `(h₁, g₁) + (h₂, g₂) = (h₁ * h₂, h₂ * g₁ + g₂)` on `PosRealAffineGroup`. -/
instance : Add PosRealAffineGroup := ⟨fun p q ↦ ⟨p.h * q.h, mul_pos p.hh q.hh, q.h * p.g + q.g⟩⟩
/-- Group inverse `-(h, g) = (h⁻¹, -h⁻¹ * g)` on `PosRealAffineGroup`. -/
noncomputable instance : Neg PosRealAffineGroup :=
  ⟨fun p ↦ ⟨p.h⁻¹, inv_pos.mpr p.hh, -p.h⁻¹ * p.g⟩⟩
/-- First coordinate of `0 : PosRealAffineGroup` is `1`. -/
@[simp, grind =] lemma zero_h : (0 : PosRealAffineGroup).h = 1 := rfl
/-- Second coordinate of `0 : PosRealAffineGroup` is `0`. -/
@[simp, grind =] lemma zero_g : (0 : PosRealAffineGroup).g = 0 := rfl
/-- First coordinate of `p + q` in `PosRealAffineGroup`. -/
@[simp, grind =] lemma add_h (p q : PosRealAffineGroup) : (p + q).h = p.h * q.h := rfl
/-- Second coordinate of `p + q` in `PosRealAffineGroup`. -/
@[simp, grind =] lemma add_g (p q : PosRealAffineGroup) : (p + q).g = q.h * p.g + q.g := rfl
/-- First coordinate of `-p` in `PosRealAffineGroup`. -/
@[simp, grind =] lemma neg_h (p : PosRealAffineGroup) : (-p).h = p.h⁻¹ := rfl
/-- Second coordinate of `-p` in `PosRealAffineGroup`. -/
@[simp, grind =] lemma neg_g (p : PosRealAffineGroup) : (-p).g = -p.h⁻¹ * p.g := rfl
/-- Non-abelian additive group structure on `PosRealAffineGroup`. -/
noncomputable instance : AddGroup PosRealAffineGroup where
  zero := 0; add := (· + ·); neg := (- ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext (mul_assoc _ _ _) (by simp only [add_g, add_h]; ring)
  zero_add _ := ext (one_mul _) (by simp); add_zero _ := ext (mul_one _) (by simp)
  neg_add_cancel p := ext (inv_mul_cancel₀ p.hh.ne')
    (by change p.h * (-p.h⁻¹ * p.g) + p.g = 0; field_simp [p.hh.ne']; ring)
/-- Inverse formula `-(h, g) = (1 / h, -(1 / h) * g)`. -/
theorem neg_eq (p : PosRealAffineGroup) :
    -p = ⟨1 / p.h, div_pos one_pos p.hh, -(1 / p.h) * p.g⟩ := ext (one_div p.h).symm (by simp)
/-- Lexicographic linear order on `PosRealAffineGroup` lifted from `ℝ ×ₗ ℝ`. -/
noncomputable instance : LinearOrder PosRealAffineGroup :=
  LinearOrder.lift' (fun p ↦ toLex (p.h, p.g)) fun _ _ h ↦
    ext (congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).1) h) (congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).2) h)
/-- Lexicographic `≤` characterization on `PosRealAffineGroup`. -/
@[simp, grind =] lemma le_def (p q : PosRealAffineGroup) :
    p ≤ q ↔ p.h < q.h ∨ (p.h = q.h ∧ p.g ≤ q.g) := Prod.Lex.toLex_le_toLex
/-- Lexicographic `<` characterization on `PosRealAffineGroup`. -/
@[simp, grind =] lemma lt_iff (p q : PosRealAffineGroup) :
    p < q ↔ p.h < q.h ∨ (p.h = q.h ∧ p.g < q.g) := Prod.Lex.toLex_lt_toLex
/-- Left translation invariance of the lexicographic order on `PosRealAffineGroup`. -/
instance : AddLeftMono PosRealAffineGroup where
  elim c _ _ hpq := (le_def _ _).mp hpq |>.elim
    (fun h ↦ (le_def _ _).mpr (.inl (mul_lt_mul_of_pos_left h c.hh)))
    fun ⟨e, h⟩ ↦ (le_def _ _).mpr (.inr ⟨congrArg (c.h * ·) e, by simpa [e] using h⟩)
/-- Right translation invariance of the lexicographic order on `PosRealAffineGroup`. -/
instance : AddRightMono PosRealAffineGroup where
  elim c _ _ hpq := (le_def _ _).mp hpq |>.elim
    (fun h ↦ (le_def _ _).mpr (.inl (mul_lt_mul_of_pos_right h c.hh)))
    fun ⟨e, h⟩ ↦ (le_def _ _).mpr
      (.inr ⟨congrArg (· * c.h) e, by simp [mul_le_mul_of_nonneg_left h c.hh.le]⟩)
/-- Canonical strong order unit `u = (2, 0)` of `PosRealAffineGroup`. -/
@[expose] def unit : PosRealAffineGroup := ⟨2, two_pos, 0⟩
/-- Scaling coordinate of `PosRealAffineGroup.unit` is `2`. -/
@[simp, grind =] lemma unit_h : unit.h = 2 := rfl
/-- Translation coordinate of `PosRealAffineGroup.unit` is `0`. -/
@[simp, grind =] lemma unit_g : unit.g = 0 := rfl
/-- Nonnegativity fact `0 ≤ unit` in `PosRealAffineGroup`. -/
instance instFactZeroLeUnit : Fact ((0 : PosRealAffineGroup) ≤ unit) :=
  ⟨(le_def 0 unit).mpr (.inl (by change (1 : ℝ) < 2; norm_num))⟩
/-- Unital $\ell$-group isomorphism between `PosRealAffineGroup` and
`SemidirectLexProd PosRealMul ℝ PosRealMul.scaleAction`. -/
@[expose] noncomputable def isoSemidirect :
    UnitalOrderAddMonoidIso PosRealAffineGroup
      (SemidirectLexProd PosRealMul ℝ PosRealMul.scaleAction) unit ⟨PosRealMul.unitTwo, 0⟩ where
  toFun p := ⟨⟨p.h, p.hh⟩, p.g⟩; invFun q := ⟨q.fst.val, q.fst.pos, q.snd⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := SemidirectLexProd.ext rfl rfl
  map_le_map_iff' := by
    simp only [SemidirectLexProd.le_iff, PosRealAffineGroup.le_def]
    exact ⟨(·.imp id fun ⟨e, l⟩ ↦ ⟨congrArg PosRealMul.val e, l⟩),
      (·.imp id fun ⟨e, l⟩ ↦ ⟨PosRealMul.ext e, l⟩)⟩
  map_unit' := SemidirectLexProd.ext rfl rfl
/-- Forward evaluation of `PosRealAffineGroup.isoSemidirect`. -/
@[simp, grind =] lemma isoSemidirect_apply (p : PosRealAffineGroup) :
    isoSemidirect p = ⟨⟨p.h, p.hh⟩, p.g⟩ := rfl
/-- Inverse evaluation of `PosRealAffineGroup.isoSemidirect`. -/
@[simp, grind =] lemma isoSemidirect_symm_apply
    (q : SemidirectLexProd PosRealMul ℝ PosRealMul.scaleAction) :
    isoSemidirect.symm q = ⟨q.fst.val, q.fst.pos, q.snd⟩ := rfl
/-- `PosRealAffineGroup.unit = (2, 0)` is a strong order unit of `PosRealAffineGroup`. -/
theorem isStrongOrderUnit_unit : Order.IsStrongOrderUnit unit :=
  (SemidirectLexProd.isStrongOrderUnit_mk_zero PosRealMul.isStrongOrderUnit_unitTwo
    (PosRealMul.lt_iff.mpr (by change (1 : ℝ) < 2; norm_num))).map_surjective
      isoSemidirect.symm.toOrderAddMonoidIso.toLatticeAddMonoidHom isoSemidirect.symm.surjective
/-- Halving map `(h, g) / 2 = (√h, g / (√h + 1))` on `PosRealAffineGroup`. -/
@[expose] noncomputable def half (p : PosRealAffineGroup) : PosRealAffineGroup :=
  ⟨Real.sqrt p.h, Real.sqrt_pos.mpr p.hh, p.g / (Real.sqrt p.h + 1)⟩
/-- Scaling coordinate of `PosRealAffineGroup.half p`. -/
@[simp, grind =] lemma half_h (p : PosRealAffineGroup) : (half p).h = Real.sqrt p.h := rfl
/-- Translation coordinate of `PosRealAffineGroup.half p`. -/
@[simp, grind =] lemma half_g (p : PosRealAffineGroup) :
    (half p).g = p.g / (Real.sqrt p.h + 1) := rfl
/-- `PosRealAffineGroup` is two-divisible via `half`: `2 • half p = p`. -/
theorem two_nsmul_half (p : PosRealAffineGroup) : 2 • half p = p := by
  rw [two_nsmul]; refine ext (Real.mul_self_sqrt p.hh.le) ?_
  simp only [add_g, half_h, half_g]; field_simp
/-- Doubling `2 • ·` reflects order in `PosRealAffineGroup`. -/
theorem le_of_two_nsmul_le {p q : PosRealAffineGroup} (h : 2 • p ≤ 2 • q) : p ≤ q := by
  rw [two_nsmul, two_nsmul, le_def] at h; rcases h with hlt | ⟨heq, hle⟩
  · exact (le_def p q).mpr (.inl (by change p.h * p.h < q.h * q.h at hlt; nlinarith [p.hh, q.hh]))
  · have hpeq : p.h = q.h := by change p.h * p.h = q.h * q.h at heq; nlinarith [p.hh, q.hh]
    refine (le_def p q).mpr
      (.inr ⟨hpeq, le_of_mul_le_mul_left ?_ (by linarith [q.hh] : 0 < q.h + 1)⟩)
    change p.h * p.g + p.g ≤ q.h * q.g + q.g at hle; rw [hpeq] at hle; linarith
end PosRealAffineGroup

/-- Unit-interval pseudo MV-algebra `M = Γ(PosRealAffineGroup, (2, 0))` from Example 6.1. -/
abbrev PosRealAffineM : Type := UnitIntervalPseudoMV PosRealAffineGroup PosRealAffineGroup.unit

private noncomputable def posRealAffineW11 : PosRealAffineM :=
  ⟨⟨1, one_pos, 1⟩, (PosRealAffineGroup.le_def _ _).mpr (.inr ⟨rfl, zero_le_one⟩),
    (PosRealAffineGroup.le_def _ _).mpr (.inl (by change (1 : ℝ) < 2; norm_num))⟩
/-- `PosRealAffineM` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialPosRealAffineM : Nontrivial PosRealAffineM :=
  ⟨⟨0, 1, fun h ↦ by have hh := congrArg (fun z : PosRealAffineM ↦ z.val.h) h; norm_num at hh⟩⟩
/-- `PosRealAffineM` is isomorphic to `UnitIntervalPseudoMV` of `PosRealMul ⋊ ℝ` at `(2, 0)`. -/
@[expose] noncomputable def posRealAffineMEquivSemidirect :
    PseudoMVEquiv PosRealAffineM
      (UnitIntervalPseudoMV (SemidirectLexProd PosRealMul ℝ PosRealMul.scaleAction)
        ⟨PosRealMul.unitTwo, 0⟩) := UnitIntervalPseudoMV.mapEquiv PosRealAffineGroup.isoSemidirect
/-- `PosRealAffineM` is a linearly ordered pseudo MV-chain. -/
theorem posRealAffineM_isPseudoMVChain : IsPseudoMVChain PosRealAffineM :=
  PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total.mpr
    ⟨inferInstance, fun p q ↦ le_total p.val q.val⟩
/-- `PosRealAffineM` is two-divisible. -/
theorem posRealAffineM_isNDivisible_two : IsNDivisible 2 PosRealAffineM :=
  unitInterval_isNDivisible_two_of_twoDivisible fun p ↦
    ⟨PosRealAffineGroup.half p, (two_nsmul _).symm.trans (PosRealAffineGroup.two_nsmul_half p)⟩
/-- Negation formulas `(h, g)^- = (2/h, -g/h)`, `(h, g)^~ = (2/h, -2g/h)` in `PosRealAffineM`. -/
theorem posRealAffineM_pNegL_pNegR (x : PosRealAffineM) :
    (pNegL x).val.h = 2 / x.val.h ∧ (pNegL x).val.g = -(1 / x.val.h) * x.val.g ∧
      (pNegR x).val.h = 2 / x.val.h ∧ (pNegR x).val.g = -(2 / x.val.h) * x.val.g := by
  rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_pNegR, sub_eq_add_neg]
  exact ⟨by simp [div_eq_mul_inv], by simp [div_eq_mul_inv],
    by simp [div_eq_mul_inv, mul_comm], by simp [div_eq_mul_inv]; ring⟩
/-- `PosRealAffineM` is not symmetric, witnessed at `(1, 1)`. -/
theorem posRealAffineM_not_isSymmetricPseudoMV : ¬ IsSymmetricPseudoMV PosRealAffineM := by
  intro hsym; have hneg := posRealAffineM_pNegL_pNegR posRealAffineW11
  have h := congrArg (fun z : PosRealAffineM ↦ z.val.g)
    (isSymmetricPseudoMV_iff.mp hsym posRealAffineW11)
  rw [hneg.2.1, hneg.2.2.2] at h; change -(1 / (1 : ℝ)) * 1 = -(2 / 1) * 1 at h; norm_num at h
/-- Strong conjunction `(h₁, g₁) ⊙ (h₂, g₂) = ((h₁ h₂) / 2, (h₂ / 2) g₁ + g₂) ∨ (1, 0)`. -/
theorem posRealAffineM_pMul_val (x y : PosRealAffineM) :
    (pMul x y).val =
      (⟨(x.val.h * y.val.h) / 2, div_pos (mul_pos x.val.hh y.val.hh) two_pos,
        (y.val.h / 2) * x.val.g + y.val.g⟩ : PosRealAffineGroup) ⊔ 0 := by
  rw [UnitIntervalPseudoMV.val_pMul, sub_eq_add_neg]; congr 1
  exact PosRealAffineGroup.ext (by simp; ring) (by simp; ring)
private lemma posRealAffineM_h_bounds (x : PosRealAffineM) : 1 ≤ x.val.h ∧ x.val.h ≤ 2 :=
  ⟨((PosRealAffineGroup.le_def 0 x.val).mp x.val_nonneg).elim le_of_lt (·.1.le),
   ((PosRealAffineGroup.le_def x.val PosRealAffineGroup.unit).mp x.val_le_unit).elim le_of_lt
     (·.1.le)⟩
private lemma posRealAffineM_g_nonneg_of_h1 {x : PosRealAffineM} (h1 : 1 = x.val.h) :
    0 ≤ x.val.g :=
  ((PosRealAffineGroup.le_def 0 x.val).mp x.val_nonneg).elim (absurd h1.symm ∘ ne_of_gt) (·.2)
/-- Strict weak square root `r(h, g) = (√(2 h), (2 / (√(2 h) + 2)) * g)` on `PosRealAffineM`. -/
@[expose] noncomputable def exExampleRoot (x : PosRealAffineM) : PosRealAffineM :=
  halfWeakSquareRoot (u := PosRealAffineGroup.unit) PosRealAffineGroup.half
    PosRealAffineGroup.two_nsmul_half (fun _ _ h ↦ PosRealAffineGroup.le_of_two_nsmul_le h) x
/-- Explicit formula `r(h, g) = (√(2 h), (2 / (√(2 h) + 2)) * g)` for `exExampleRoot`. -/
@[simp, grind =] theorem val_exExampleRoot (x : PosRealAffineM) :
    (exExampleRoot x).val =
      ⟨Real.sqrt (2 * x.val.h), Real.sqrt_pos.mpr (mul_pos two_pos x.val.hh),
        (2 / (Real.sqrt (2 * x.val.h) + 2)) * x.val.g⟩ := by
  have hs : Real.sqrt (x.val.h * 2⁻¹) * 2 = Real.sqrt (2 * x.val.h) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg x.val.hh.le (by norm_num)),
        Real.sq_sqrt (mul_nonneg (by norm_num) x.val.hh.le)]; ring
  rw [exExampleRoot, val_halfWeakSquareRoot, sub_eq_add_neg]; refine PosRealAffineGroup.ext
    (by simp only [PosRealAffineGroup.add_h, PosRealAffineGroup.neg_h, PosRealAffineGroup.unit_h,
      PosRealAffineGroup.half_h]; exact hs) <| by
      simp only [PosRealAffineGroup.add_g, PosRealAffineGroup.add_h, PosRealAffineGroup.neg_h,
        PosRealAffineGroup.neg_g, PosRealAffineGroup.unit_h, PosRealAffineGroup.unit_g,
        PosRealAffineGroup.half_g, mul_zero, add_zero, ← hs]
      field_simp
/-- `exExampleRoot` is a strict weak square root on `PosRealAffineM`, with
`r(1, 0) = (√2, 0) = r(1, 0)^- = r(1, 0)^~`. -/
theorem isStrictWeakSquareRoot_exExampleRoot :
    IsStrictWeakSquareRoot exExampleRoot ∧
      (exExampleRoot 0).val = ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos, 0⟩ ∧
      exExampleRoot 0 = pNegL (exExampleRoot 0) ∧ exExampleRoot 0 = pNegR (exExampleRoot 0) :=
  let h := ex_3_4_v_general (u := PosRealAffineGroup.unit) PosRealAffineGroup.half
    PosRealAffineGroup.two_nsmul_half (fun _ _ h ↦ PosRealAffineGroup.le_of_two_nsmul_le h)
  ⟨h.1, PosRealAffineGroup.ext (by simp) (by simp), h.2.2.1, h.2.2.2⟩
private lemma exExample_mk_le_unit {x : PosRealAffineM} {c : ℝ} (hc : 0 ≤ c) :
    (⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
      (-c / (x.val.h + Real.sqrt (2 * x.val.h))) * x.val.g⟩ : PosRealAffineGroup) ≤
      PosRealAffineGroup.unit :=
  (eq_or_lt_of_le (posRealAffineM_h_bounds x).1).elim
    (fun h1 ↦ (PosRealAffineGroup.le_def _ _).mpr <| .inr ⟨by simp [← h1],
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
        (add_nonneg x.val.hh.le (Real.sqrt_nonneg _))) (posRealAffineM_g_nonneg_of_h1 h1)⟩)
    fun h1 ↦ (PosRealAffineGroup.le_def _ _).mpr <| .inl <| by
      change 2 / Real.sqrt x.val.h < 2; rw [div_lt_iff₀ (Real.sqrt_pos.mpr x.val.hh)]
      linarith [(Real.lt_sqrt zero_le_one).mpr (by simpa using h1)]
private lemma val_exExampleRoot_neg {x y : PosRealAffineM} {k : ℝ}
    (hh : y.val.h = 2 / x.val.h) (hg : y.val.g = -(k / x.val.h) * x.val.g) :
    (exExampleRoot y).val = ⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
      (-k / (Real.sqrt x.val.h + x.val.h)) * x.val.g⟩ := by
  have hs : Real.sqrt (2 * (2 / x.val.h)) = 2 / Real.sqrt x.val.h := by
    rw [show 2 * (2 / x.val.h) = 2 ^ 2 / x.val.h by ring, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [val_exExampleRoot]; refine PosRealAffineGroup.ext (by dsimp; rw [hh, hs]) ?_
  dsimp; rw [hh, hg, hs]; set a := Real.sqrt x.val.h
  have ha : a * a = x.val.h := Real.mul_self_sqrt x.val.hh.le
  have ha0 : 0 < a := Real.sqrt_pos.mpr x.val.hh; rw [← ha]; field_simp
private lemma sq3_add_eq (x : PosRealAffineM) (p : PosRealAffineGroup) {c k : ℝ}
    (hp_h : p.h = (2 / (exExampleRoot x).val.h) * (exExampleRoot 0).val.h)
    (hp_g : p.g = c * (-(k / (exExampleRoot x).val.h) * (exExampleRoot x).val.g)) :
    p = ⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
      (-(c * k) / (x.val.h + Real.sqrt (2 * x.val.h))) * x.val.g⟩ := by
  have hs0 := Real.sqrt_pos.mpr x.val.hh; have hs2 := Real.sqrt_pos.mpr two_pos
  have hs2x := Real.sqrt_mul two_pos.le x.val.h
  refine PosRealAffineGroup.ext (by rw [hp_h, val_exExampleRoot,
    isStrictWeakSquareRoot_exExampleRoot.2.1]; dsimp only; rw [hs2x]; field_simp) ?_
  rw [hp_g, val_exExampleRoot]; dsimp only; rw [hs2x]
  set a := Real.sqrt x.val.h; set b := Real.sqrt 2
  have hb : b * b = 2 := Real.mul_self_sqrt two_pos.le
  rw [← Real.mul_self_sqrt x.val.hh.le, ← hb, show b * a + b * b = b * (a + b) by ring,
    show a * a + b * a = a * (a + b) by ring]
  field_simp [hs0.ne', hs2.ne', (add_pos hs0 hs2).ne']
private lemma sq3_contra_LR {xh : ℝ} (hxh : 0 < xh) :
    (-1 / (Real.sqrt xh + xh) = -Real.sqrt 2 / (xh + Real.sqrt (2 * xh)) → False) ∧
      (-2 / (Real.sqrt xh + xh) = -2 / (xh + Real.sqrt (2 * xh)) → False) := by
  have ha0 := Real.sqrt_pos.mpr hxh; have hb := Real.mul_self_sqrt two_pos.le
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> rw [div_eq_div_iff (add_pos ha0 hxh).ne'
    (by positivity : xh + Real.sqrt (2 * xh) ≠ 0), Real.sqrt_mul two_pos.le] at hc
  · have h1 : Real.sqrt 2 = 1 := mul_right_cancel₀ hxh.ne' (by linarith); nlinarith
  · have h1 : Real.sqrt 2 = 1 := mul_right_cancel₀ ha0.ne' (by linarith); nlinarith
/-- Explicit `(Sq3)` left- and right-negation formulas for `exExampleRoot` and failure of both
identities whenever `x.val.g ≠ 0`. -/
theorem exExampleRoot_pNegL_pNegR_formulas (x : PosRealAffineM) :
    ((exExampleRoot (pNegL x)).val =
        ⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
          (-1 / (Real.sqrt x.val.h + x.val.h)) * x.val.g⟩ ∧
      (pNegL (exExampleRoot x) + exExampleRoot 0).val =
        (⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
        (-Real.sqrt 2 / (x.val.h + Real.sqrt (2 * x.val.h))) * x.val.g⟩ ⊓
          PosRealAffineGroup.unit)) ∧
    ((exExampleRoot (pNegR x)).val =
        ⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
          (-2 / (Real.sqrt x.val.h + x.val.h)) * x.val.g⟩ ∧
      (exExampleRoot 0 + pNegR (exExampleRoot x)).val =
        (⟨2 / Real.sqrt x.val.h, div_pos two_pos (Real.sqrt_pos.mpr x.val.hh),
          (-2 / (x.val.h + Real.sqrt (2 * x.val.h))) * x.val.g⟩ ⊓ PosRealAffineGroup.unit)) ∧
    (x.val.g ≠ 0 →
      exExampleRoot (pNegL x) ≠ pImpL (exExampleRoot x) (exExampleRoot 0) ∧
      exExampleRoot (pNegR x) ≠ pImpR (exExampleRoot x) (exExampleRoot 0)) := by
  have hneg := posRealAffineM_pNegL_pNegR x
  have hnegr := posRealAffineM_pNegL_pNegR (exExampleRoot x)
  have hL1 := val_exExampleRoot_neg hneg.1 hneg.2.1
  have hR1 := val_exExampleRoot_neg hneg.2.2.1 hneg.2.2.2
  have hL2 := (UnitIntervalPseudoMV.val_add (pNegL (exExampleRoot x)) (exExampleRoot 0)).trans <|
    congrArg (· ⊓ PosRealAffineGroup.unit) <| by
      simpa only [neg_mul, mul_one] using sq3_add_eq x _ (c := Real.sqrt 2) (k := 1)
        (by rw [PosRealAffineGroup.add_h, hnegr.1]) <| by
          rw [PosRealAffineGroup.add_g, hnegr.2.1, isStrictWeakSquareRoot_exExampleRoot.2.1]
          dsimp only; rw [add_zero]
  have hR2 := (UnitIntervalPseudoMV.val_add (exExampleRoot 0) (pNegR (exExampleRoot x))).trans <|
    congrArg (· ⊓ PosRealAffineGroup.unit) <| by
      simpa only [one_mul] using sq3_add_eq x _ (c := 1) (k := 2)
        (by rw [PosRealAffineGroup.add_h, hnegr.2.2.1, mul_comm]) <| by
          rw [PosRealAffineGroup.add_g, hnegr.2.2.2, isStrictWeakSquareRoot_exExampleRoot.2.1]
          dsimp only; rw [mul_zero, zero_add, one_mul]
  refine ⟨⟨hL1, hL2⟩, ⟨hR1, hR2⟩, fun hxg ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [pImpL_def] at h; have hv := congrArg UnitIntervalPseudoMV.val h
    rw [hL1, hL2, inf_eq_left.mpr (exExample_mk_le_unit (Real.sqrt_nonneg 2))] at hv
    exact (sq3_contra_LR x.val.hh).1 (mul_right_cancel₀ hxg (congrArg PosRealAffineGroup.g hv))
  · rw [pImpR_def] at h; have hv := congrArg UnitIntervalPseudoMV.val h
    rw [hR1, hR2, inf_eq_left.mpr (exExample_mk_le_unit zero_le_two)] at hv
    exact (sq3_contra_LR x.val.hh).2 (mul_right_cancel₀ hxg (congrArg PosRealAffineGroup.g hv))
/-- Witness `(1, 1)` for `¬ IsSquareRoot exExampleRoot` and `¬ HasSquareRoot PosRealAffineM`. -/
theorem not_isSquareRoot_exExampleRoot :
    ¬ IsSquareRoot exExampleRoot ∧ ¬ HasSquareRoot PosRealAffineM :=
  ⟨fun hr ↦ (exExampleRoot_pNegL_pNegR_formulas posRealAffineW11).2.2 one_ne_zero |>.1
      (hr.apply_pNegL posRealAffineW11),
    fun h ↦ posRealAffineM_not_isSymmetricPseudoMV h.isSymmetricPseudoMV⟩
/-- Corrected multiplication-with-`r(0)` formulas for `exExampleRoot` and failure of
standardness for `x.val.g ≠ 0` (`¬ IsStandardSquareRoot exExampleRoot` via `(1, 1)`). -/
theorem exExampleRoot_pMul_apply_zero_formulas (x : PosRealAffineM) :
    (pMul (exExampleRoot x) (exExampleRoot 0)).val =
      ⟨Real.sqrt x.val.h, Real.sqrt_pos.mpr x.val.hh,
        (Real.sqrt 2 / (Real.sqrt (2 * x.val.h) + 2)) * x.val.g⟩ ∧
      (pMul (exExampleRoot 0) (exExampleRoot x)).val =
        ⟨Real.sqrt x.val.h, Real.sqrt_pos.mpr x.val.hh,
          (2 / (Real.sqrt (2 * x.val.h) + 2)) * x.val.g⟩ ∧
      (x.val.g ≠ 0 →
        pMul (exExampleRoot x) (exExampleRoot 0) ≠
          pMul (exExampleRoot 0) (exExampleRoot x)) := by
  have hs0 := Real.sqrt_pos.mpr x.val.hh; have h2sq := Real.mul_self_sqrt two_pos.le
  have hs2x := Real.sqrt_mul two_pos.le x.val.h
  have hsup {c : ℝ} (hc : 0 ≤ c) : (⟨Real.sqrt x.val.h, hs0, c * x.val.g⟩ :
      PosRealAffineGroup) ⊔ 0 = ⟨Real.sqrt x.val.h, hs0, c * x.val.g⟩ := sup_eq_left.mpr <|
    (eq_or_lt_of_le (posRealAffineM_h_bounds x).1).elim
      (fun h1 ↦ (PosRealAffineGroup.le_def _ _).mpr
        (.inr ⟨by simp [← h1], mul_nonneg hc (posRealAffineM_g_nonneg_of_h1 h1)⟩))
      fun h1 ↦ (PosRealAffineGroup.le_def _ _).mpr
        (.inl (by simpa using Real.sqrt_lt_sqrt zero_le_one h1))
  have hlhs := (posRealAffineM_pMul_val (exExampleRoot x) (exExampleRoot 0)).trans <|
    (congrArg (· ⊔ 0) (PosRealAffineGroup.ext (q := ⟨Real.sqrt x.val.h, hs0,
      (Real.sqrt 2 / (Real.sqrt (2 * x.val.h) + 2)) * x.val.g⟩)
      (by simp [hs2x]; nlinarith [h2sq]) (by simp; ring))).trans (hsup (by positivity))
  have hrhs := (posRealAffineM_pMul_val (exExampleRoot 0) (exExampleRoot x)).trans <|
    (congrArg (· ⊔ 0) (PosRealAffineGroup.ext (q := ⟨Real.sqrt x.val.h, hs0,
      (2 / (Real.sqrt (2 * x.val.h) + 2)) * x.val.g⟩)
      (by simp [hs2x]; nlinarith [h2sq]) (by simp))).trans (hsup (by positivity))
  refine ⟨hlhs, hrhs, fun hxg heq ↦ ?_⟩
  have hg := congrArg (fun z : PosRealAffineM ↦ z.val.g) heq; rw [hlhs, hrhs] at hg
  nlinarith [(div_left_inj₀ (by positivity)).mp (mul_right_cancel₀ hxg hg), h2sq]
/-- `exExampleRoot` is not standard (`¬ IsStandardSquareRoot exExampleRoot`), at `(1, 1)`. -/
theorem not_isStandardSquareRoot_exExampleRoot : ¬ IsStandardSquareRoot exExampleRoot :=
  fun h ↦ (exExampleRoot_pMul_apply_zero_formulas posRealAffineW11).2.2 one_ne_zero
    ((isStandardSquareRoot_iff exExampleRoot).mp h posRealAffineW11)
/-- Explicit halving and unit-shift formulas for `(h, g) + (2, 0)` and `(2, 0) + (h, g)`. -/
theorem posRealAffineGroup_add_unit_half (p : PosRealAffineGroup) :
    p + PosRealAffineGroup.unit = ⟨2 * p.h, mul_pos two_pos p.hh, 2 * p.g⟩ ∧
      PosRealAffineGroup.unit + p = ⟨2 * p.h, mul_pos two_pos p.hh, p.g⟩ ∧
      PosRealAffineGroup.half (p + PosRealAffineGroup.unit) =
        ⟨Real.sqrt (2 * p.h), Real.sqrt_pos.mpr (mul_pos two_pos p.hh),
          (2 / (Real.sqrt (2 * p.h) + 1)) * p.g⟩ ∧
      PosRealAffineGroup.half (PosRealAffineGroup.unit + p) =
        ⟨Real.sqrt (2 * p.h), Real.sqrt_pos.mpr (mul_pos two_pos p.hh),
          p.g / (Real.sqrt (2 * p.h) + 1)⟩ :=
  ⟨PosRealAffineGroup.ext (by simp; ring) (by simp), PosRealAffineGroup.ext (by simp) (by simp),
   PosRealAffineGroup.ext (by simp; ring) (by simp [PosRealAffineGroup.half_g]; ring),
   PosRealAffineGroup.ext (by simp) (by simp [PosRealAffineGroup.half_g])⟩
/-- Disproof of the literal typographical claim `((h, g) + (2, 0)) / 2 = (2h, 2g)` at `(1, 0)`. -/
theorem refute_posRealAffine_add_unit_half_typo :
    ¬ ∀ p : PosRealAffineGroup, PosRealAffineGroup.half (p + PosRealAffineGroup.unit) =
      ⟨2 * p.h, mul_pos two_pos p.hh, 2 * p.g⟩ := fun h ↦ by
  have hh := congrArg PosRealAffineGroup.h (h 0)
  simp only [PosRealAffineGroup.half_h, PosRealAffineGroup.add_h, PosRealAffineGroup.zero_h,
    PosRealAffineGroup.unit_h, one_mul, mul_one] at hh; nlinarith [Real.mul_self_sqrt two_pos.le]
/-- Disproof of the literal typo `r(h, g) ⊙ r(1, 0) = (√(2h), ...)` at `(1, 1)`. -/
theorem refute_exExample_pMul_zero_typo :
    let w : PosRealAffineM :=
      ⟨⟨1, one_pos, 1⟩, (PosRealAffineGroup.le_def _ _).mpr (.inr ⟨rfl, zero_le_one⟩),
        (PosRealAffineGroup.le_def _ _).mpr (.inl (by change (1 : ℝ) < 2; norm_num))⟩
    (pMul (exExampleRoot w) (exExampleRoot 0)).val ≠
      ⟨Real.sqrt (2 * w.val.h), Real.sqrt_pos.mpr (mul_pos two_pos w.val.hh),
        (Real.sqrt 2 / (Real.sqrt (2 * w.val.h) + 2)) * w.val.g⟩ := by
  intro w h; have hh := congrArg PosRealAffineGroup.h h
  rw [(exExampleRoot_pMul_apply_zero_formulas w).1] at hh; dsimp only [w] at hh
  have hsq := congrArg (fun t : ℝ ↦ t * t) hh; rw [mul_one] at hsq
  nlinarith [Real.mul_self_sqrt one_pos.le, Real.mul_self_sqrt two_pos.le]
/-- Comparison inequalities for `((h, g) + (2, 0)) / 2`, `r(h, g)`, and
`(√(2h), (2 / √(2h)) * g)`: unequal for `g ≠ 0` and equal at `g = 0`. -/
theorem exExample_half_comparison (x : PosRealAffineM) :
    let lhs := PosRealAffineGroup.half (x.val + PosRealAffineGroup.unit)
    let rhs : PosRealAffineGroup :=
      ⟨Real.sqrt (2 * x.val.h), Real.sqrt_pos.mpr (mul_pos two_pos x.val.hh),
        (2 / Real.sqrt (2 * x.val.h)) * x.val.g⟩
    (x.val.g ≠ 0 → lhs ≠ (exExampleRoot x).val ∧ (exExampleRoot x).val ≠ rhs) ∧
      (x.val.g = 0 → lhs = (exExampleRoot x).val ∧ (exExampleRoot x).val = rhs) := by
  intro lhs rhs; have hform := (posRealAffineGroup_add_unit_half x.val).2.2.1
  have hs2 := Real.sqrt_pos.mpr (mul_pos two_pos x.val.hh)
  refine ⟨fun hxg ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩, fun hxg0 ↦
    ⟨PosRealAffineGroup.ext (by simp [lhs, hform]) (by simp [lhs, hform, hxg0]),
     PosRealAffineGroup.ext (by simp [rhs]) (by simp [rhs, hxg0])⟩⟩
  · have hg := congrArg PosRealAffineGroup.g h1; dsimp only [lhs] at hg
    rw [hform, val_exExampleRoot] at hg; have hc := mul_right_cancel₀ hxg hg
    field_simp at hc; linarith
  · have hg := congrArg PosRealAffineGroup.g h2; dsimp only [rhs] at hg
    rw [val_exExampleRoot] at hg; have hc := mul_right_cancel₀ hxg hg
    field_simp [hs2.ne'] at hc; linarith
/-- Strict inclusion `pmvSQClass.{w} ⊂ pmvWSQClass.{w}` between the varieties of pseudo
MV-algebras with square roots and with weak square roots. -/
theorem pmvSQClass_ssubset_pmvWSQClass.{w} : pmvSQClass.{w} ⊂ pmvWSQClass.{w} := by
  refine ⟨fun A hA e he ↦ hA e (.inr (.inr he)), fun hsub ↦ ?_⟩
  let baseStr := pmvRootStructureOfPseudoMV PosRealAffineM exExampleRoot
  let upStr : pmvRootLanguage.Structure (ULift.{w} PosRealAffineM) :=
    { funMap := fun f v ↦ ULift.up (baseStr.funMap f fun i ↦ (v i).down)
      RelMap := fun r _ ↦ r.elim }
  let e : @Language.Equiv pmvRootLanguage _ _ upStr baseStr :=
    { __ := Equiv.ulift, map_fun' := fun {_} _ _ ↦ rfl, map_rel' := fun {_} r _ ↦ r.elim }
  have hWSQ : (⟨ULift.{w} PosRealAffineM, upStr⟩ : Bundled.{w} pmvRootLanguage.Structure) ∈
      pmvWSQClass.{w} := fun eq heq ↦ e.satisfiesEquation_iff.mpr <| (mem_pmvWSQClass_iff
    (A := pmvRootBundledOfPseudoMV PosRealAffineM exExampleRoot)).mpr ⟨_, _,
      ((isStrictWeakSquareRoot_iff _).mp isStrictWeakSquareRoot_exExampleRoot.1).1, rfl⟩ eq heq
  obtain ⟨inst', r'', hsq'', hstr⟩ := (mem_pmvSQClass_iff (A := ⟨_, upStr⟩)).mp (hsub hWSQ)
  have hf {n} (s : PMVRootFunc n) (v : Fin n → ULift.{w} PosRealAffineM) :=
    congrArg (fun str : pmvRootLanguage.Structure _ ↦ (str.funMap s v).down) hstr
  have hroot z : (r'' z).down = exExampleRoot z.down := hf .root ![z]
  have hadd a b : (@HAdd.hAdd _ _ _ (@instHAdd _ inst'.toAddMonoid.toAdd) a b).down =
      a.down + b.down := hf .add ![a, b]
  have hnegL z : (@pNegL _ inst' z).down = pNegL z.down := hf .pNegL ![z]
  have hzero : (@OfNat.ofNat _ 0 (@Zero.toOfNat0 _ inst'.toAddMonoid.toZero)).down = 0 :=
    hf .zero Fin.elim0
  have h3L := @IsSquareRoot.apply_pNegL _ inst' r'' hsq'' (ULift.up posRealAffineW11)
  rw [@pImpL_def _ inst'] at h3L; have h3L' := congrArg ULift.down h3L
  rw [hroot, hnegL, hadd, hnegL, hroot, hroot, hzero, ← pImpL_def] at h3L'
  exact (exExampleRoot_pNegL_pNegR_formulas posRealAffineW11).2.2 one_ne_zero |>.1 h3L'
/-- Example 3.6 (2) admits a strict weak square root and admits no square root. -/
theorem ex_sym_2_strictWeakSquareRoot_not_hasSquareRoot (H : AddSubgroup ℝ) (h1 : (1 : ℝ) ∈ H)
    (hH2 : ∀ x ∈ H, ∃ y ∈ H, y + y = x) {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] (hG2 : ∀ g : G, ∃ h : G, h + h = g) {g₀ : G}
    (hg₀ : g₀ ∉ AddSubgroup.center G) :
    let u' : H ×ₗ G := toLex (⟨1, h1⟩, g₀)
    let _ : Fact ((0 : H ×ₗ G) ≤ u') :=
      ⟨Prod.Lex.toLex_le_toLex.mpr (.inl (Subtype.mk_lt_mk.mpr zero_lt_one))⟩
    let M' := UnitIntervalPseudoMV (H ×ₗ G) u'
    HasStrictWeakSquareRoot M' ∧ ¬ HasSquareRoot M' := by
  intro u' _ M'; have hnsym := (ex_sym_2 H h1 hH2 hG2 hg₀).2.2.2.2
  choose halfH hH using hH2; choose halfG hG using hG2
  exact ⟨hasStrictWeakSquareRoot_iff.mpr ⟨_, (ex_3_4_v_representable (u := u') (fun p ↦
      toLex (⟨halfH _ (ofLex p).1.2, (hH _ (ofLex p).1.2).1⟩, halfG (ofLex p).2)) fun p ↦ by
        rw [two_nsmul]; exact ofLex.injective <| Prod.ext
          (Subtype.ext (hH _ (ofLex p).1.2).2) (hG (ofLex p).2)).1⟩,
    fun ⟨_, hr⟩ ↦ hnsym hr.isSymmetricPseudoMV⟩
/-- Concrete witness for Example 3.6 (2) on `ℚ ×ₗ HeisenbergLex4Q`. -/
theorem ex_sym_2_heisenbergLex4Q_strictWeakSquareRoot_not_hasSquareRoot :
    let g₀ : HeisenbergLex4Q := ⟨0, 1, 0, 0⟩
    let u' : ℚ ×ₗ HeisenbergLex4Q := toLex (1, g₀)
    let _ : Fact ((0 : ℚ ×ₗ HeisenbergLex4Q) ≤ u') :=
      ⟨Prod.Lex.toLex_le_toLex.mpr (.inl zero_lt_one)⟩
    let M' := UnitIntervalPseudoMV (ℚ ×ₗ HeisenbergLex4Q) u'
    HasStrictWeakSquareRoot M' ∧ ¬ HasSquareRoot M' := by
  intro g₀ u' _ M'
  exact ⟨hasStrictWeakSquareRoot_iff.mpr ⟨_, (ex_3_4_v_representable (u := u')
      (fun p ↦ toLex ((ofLex p).1 / 2, HeisenbergLex4Q.half (ofLex p).2)) fun p ↦ by
        rw [two_nsmul]; exact ofLex.injective (Prod.ext (add_halves _)
          ((two_nsmul _).symm.trans (HeisenbergLex4Q.two_nsmul_half (ofLex p).2)))).1⟩,
    fun ⟨_, hr⟩ ↦ ex_sym_2_heisenbergLex4Q.2.2.2.2 hr.isSymmetricPseudoMV⟩
end PositiveRealAffineGroupAndExample

section ExpAffineGroupAndExample1

/-- Exponential affine group `G_2` on `ℝ × ℝ` with operation
`(x₁, y₁) + (x₂, y₂) = (x₁ + x₂, Real.exp x₂ * y₁ + y₂)` and lexicographic order. -/
structure ExpAffineGroup : Type where
  /-- First (dominating) real coordinate `x`. -/
  x : ℝ
  /-- Second (fiber) real coordinate `y`. -/
  y : ℝ

namespace ExpAffineGroup
/-- Coordinatewise extensionality for `ExpAffineGroup`. -/
@[ext] lemma ext {p q : ExpAffineGroup} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; subst hx hy; rfl
/-- Neutral element `(0, 0)` of `ExpAffineGroup`. -/
instance : Zero ExpAffineGroup := ⟨⟨0, 0⟩⟩
/-- Exponential semidirect addition `(x₁, y₁) + (x₂, y₂) = (x₁ + x₂, exp x₂ * y₁ + y₂)`. -/
noncomputable instance : Add ExpAffineGroup := ⟨fun p q ↦ ⟨p.x + q.x, Real.exp q.x * p.y + q.y⟩⟩
/-- Group inverse `-(x, y) = (-x, -exp (-x) * y)` on `ExpAffineGroup`. -/
noncomputable instance : Neg ExpAffineGroup := ⟨fun p ↦ ⟨-p.x, -Real.exp (-p.x) * p.y⟩⟩
/-- First coordinate of `0 : ExpAffineGroup`. -/
@[simp, grind =] lemma zero_x : (0 : ExpAffineGroup).x = 0 := rfl
/-- Second coordinate of `0 : ExpAffineGroup`. -/
@[simp, grind =] lemma zero_y : (0 : ExpAffineGroup).y = 0 := rfl
/-- First coordinate of `p + q` in `ExpAffineGroup`. -/
@[simp, grind =] lemma add_x (p q : ExpAffineGroup) : (p + q).x = p.x + q.x := rfl
/-- Second coordinate of `p + q` in `ExpAffineGroup`. -/
@[simp, grind =] lemma add_y (p q : ExpAffineGroup) : (p + q).y = Real.exp q.x * p.y + q.y := rfl
/-- First coordinate of `-p` in `ExpAffineGroup`. -/
@[simp, grind =] lemma neg_x (p : ExpAffineGroup) : (-p).x = -p.x := rfl
/-- Second coordinate of `-p` in `ExpAffineGroup`. -/
@[simp, grind =] lemma neg_y (p : ExpAffineGroup) : (-p).y = -Real.exp (-p.x) * p.y := rfl
/-- Non-abelian additive group structure on `ExpAffineGroup`. -/
noncomputable instance : AddGroup ExpAffineGroup where
  zero := 0; add := (· + ·); neg := (- ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext (add_assoc _ _ _) (by simp only [add_y, add_x, Real.exp_add]; ring)
  zero_add _ := ext (zero_add _) (by simp); add_zero _ := ext (add_zero _) (by simp)
  neg_add_cancel p := ext (neg_add_cancel p.x) <| by
    change Real.exp p.x * (-Real.exp (-p.x) * p.y) + p.y = 0
    rw [← mul_assoc, mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
/-- Lexicographic linear order on `ExpAffineGroup` lifted from `ℝ ×ₗ ℝ`. -/
noncomputable instance : LinearOrder ExpAffineGroup :=
  LinearOrder.lift' (fun p ↦ toLex (p.x, p.y)) fun _ _ h ↦
    ext (congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).1) h) (congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).2) h)
/-- Lexicographic `≤` characterization on `ExpAffineGroup`. -/
@[simp, grind =] lemma le_def (p q : ExpAffineGroup) :
    p ≤ q ↔ p.x < q.x ∨ (p.x = q.x ∧ p.y ≤ q.y) := Prod.Lex.toLex_le_toLex
/-- Lexicographic `<` characterization on `ExpAffineGroup`. -/
@[simp, grind =] lemma lt_iff (p q : ExpAffineGroup) :
    p < q ↔ p.x < q.x ∨ (p.x = q.x ∧ p.y < q.y) := Prod.Lex.toLex_lt_toLex
/-- Left translation monotonicity on `ExpAffineGroup`. -/
instance : AddLeftMono ExpAffineGroup where
  elim c _ _ hpq := (le_def _ _).mp hpq |>.elim
    (fun h ↦ (le_def _ _).mpr (.inl (add_lt_add_right h c.x)))
    fun ⟨e, _⟩ ↦ (le_def _ _).mpr (.inr ⟨congrArg (c.x + ·) e, by simp only [add_y, e]; linarith⟩)
/-- Right translation monotonicity on `ExpAffineGroup`. -/
instance : AddRightMono ExpAffineGroup where
  elim c _ _ hpq := (le_def _ _).mp hpq |>.elim
    (fun h ↦ (le_def _ _).mpr (.inl (add_lt_add_left h c.x)))
    fun ⟨e, h⟩ ↦ (le_def _ _).mpr (.inr ⟨congrArg (· + c.x) e,
      by simp only [add_y]; linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c.x).le]⟩)
/-- Halving map `(x, y) / 2 = (x / 2, y / (exp (x / 2) + 1))` on `ExpAffineGroup`. -/
@[expose] noncomputable def half (p : ExpAffineGroup) : ExpAffineGroup :=
  ⟨p.x / 2, p.y / (Real.exp (p.x / 2) + 1)⟩
/-- First coordinate of `ExpAffineGroup.half p`. -/
@[simp, grind =] lemma half_x (p : ExpAffineGroup) : (half p).x = p.x / 2 := rfl
/-- Second coordinate of `ExpAffineGroup.half p`. -/
@[simp, grind =] lemma half_y (p : ExpAffineGroup) :
    (half p).y = p.y / (Real.exp (p.x / 2) + 1) := rfl
/-- `ExpAffineGroup` is two-divisible via `half`: `2 • half p = p`. -/
theorem two_nsmul_half (p : ExpAffineGroup) : 2 • half p = p := by
  rw [two_nsmul]; refine ext (add_halves p.x) ?_
  simp only [add_y, half_x, half_y]; field_simp
/-- Doubling `2 • ·` reflects order in `ExpAffineGroup`. -/
theorem le_of_two_nsmul_le {p q : ExpAffineGroup} (h : 2 • p ≤ 2 • q) : p ≤ q := by
  rw [two_nsmul, two_nsmul, le_def] at h; rcases h with hlt | ⟨heq, hle⟩
  · exact (le_def p q).mpr (.inl (by change p.x + p.x < q.x + q.x at hlt; linarith))
  · have hxe : p.x = q.x := by change p.x + p.x = q.x + q.x at heq; linarith
    refine (le_def p q).mpr (.inr ⟨hxe, le_of_mul_le_mul_left ?_
      (by positivity : 0 < Real.exp q.x + 1)⟩)
    change Real.exp p.x * p.y + p.y ≤ Real.exp q.x * q.y + q.y at hle; rw [hxe] at hle; linarith
/-- First distinguished unit `u_2 = (1, 0)` of `ExpAffineGroup`. -/
@[expose] def unit2 : ExpAffineGroup := ⟨1, 0⟩
/-- First coordinate of `ExpAffineGroup.unit2` is `1`. -/
@[simp, grind =] lemma unit2_x : unit2.x = 1 := rfl
/-- Second coordinate of `ExpAffineGroup.unit2` is `0`. -/
@[simp, grind =] lemma unit2_y : unit2.y = 0 := rfl
/-- Second distinguished unit `u_3 = (ln 2, 0)` of `ExpAffineGroup`. -/
@[expose] noncomputable def unit3 : ExpAffineGroup := ⟨Real.log 2, 0⟩
/-- First coordinate of `ExpAffineGroup.unit3` is `ln 2`. -/
@[simp, grind =] lemma unit3_x : unit3.x = Real.log 2 := rfl
/-- Second coordinate of `ExpAffineGroup.unit3` is `0`. -/
@[simp, grind =] lemma unit3_y : unit3.y = 0 := rfl
/-- Nonnegativity fact `0 ≤ unit2` in `ExpAffineGroup`. -/
instance instFactZeroLeUnit2 : Fact ((0 : ExpAffineGroup) ≤ unit2) :=
  ⟨(le_def 0 unit2).mpr (.inl (by simp))⟩
/-- Nonnegativity fact `0 ≤ unit3` in `ExpAffineGroup`. -/
instance instFactZeroLeUnit3 : Fact ((0 : ExpAffineGroup) ≤ unit3) :=
  ⟨(le_def 0 unit3).mpr (.inl (by simpa using Real.log_pos (by norm_num)))⟩
private lemma unit_of_pos {c : ℝ} (hc : 0 < c) :
    Order.IsStrongOrderUnit (⟨c, 0⟩ : ExpAffineGroup) := by
  rw [Order.isStrongOrderUnit_iff_nonneg]; refine ⟨(le_def 0 _).mpr (.inl hc), fun p _ ↦ ?_⟩
  have hns : ∀ n : ℕ, (n • (⟨c, 0⟩ : ExpAffineGroup)).x = (n : ℝ) * c :=
    Nat.rec (by simp) fun n ih ↦ by rw [succ_nsmul, add_x, ih]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (p.x / c)
  exact ⟨n, (le_def _ _).mpr (.inl (hns n ▸ (div_lt_iff₀ hc).mp hn))⟩
/-- `u_2 = (1, 0)` is a strong order unit of `ExpAffineGroup`. -/
theorem isStrongOrderUnit_unit2 : Order.IsStrongOrderUnit unit2 := unit_of_pos one_pos
/-- `u_3 = (ln 2, 0)` is a strong order unit of `ExpAffineGroup`. -/
theorem isStrongOrderUnit_unit3 : Order.IsStrongOrderUnit unit3 :=
  unit_of_pos (Real.log_pos (by norm_num))
end ExpAffineGroup

/-- Pseudo MV-algebra `M_2 = Γ(ExpAffineGroup, (1, 0))` from Example 6.2. -/
abbrev ExpAffineM2 : Type := UnitIntervalPseudoMV ExpAffineGroup ExpAffineGroup.unit2
/-- Pseudo MV-algebra `M_3 = Γ(ExpAffineGroup, (ln 2, 0))` from Example 6.2. -/
abbrev ExpAffineM3 : Type := UnitIntervalPseudoMV ExpAffineGroup ExpAffineGroup.unit3
/-- `ExpAffineM2` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialExpAffineM2 : Nontrivial ExpAffineM2 :=
  ⟨⟨0, 1, fun h ↦ by have hx := congrArg (fun z : ExpAffineM2 ↦ z.val.x) h; simp at hx⟩⟩
/-- `ExpAffineM2` is a linearly ordered pseudo MV-chain. -/
theorem expAffineM2_isPseudoMVChain : IsPseudoMVChain ExpAffineM2 :=
  PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total.mpr
    ⟨inferInstance, fun p q ↦ le_total p.val q.val⟩
/-- `ExpAffineM2` is two-divisible. -/
theorem expAffineM2_isNDivisible_two : IsNDivisible 2 ExpAffineM2 :=
  unitInterval_isNDivisible_two_of_twoDivisible fun p ↦
    ⟨ExpAffineGroup.half p, (two_nsmul _).symm.trans (ExpAffineGroup.two_nsmul_half p)⟩
/-- Left/right negations `(x, y)^- = (1 - x, -e^{-x} y)` and `(x, y)^~ = (1 - x, -e^{-x+1} y)`. -/
theorem expAffineM2_pNegL_pNegR (z : ExpAffineM2) :
    (pNegL z).val = ⟨1 - z.val.x, -Real.exp (-z.val.x) * z.val.y⟩ ∧
      (pNegR z).val = ⟨1 - z.val.x, -Real.exp (-z.val.x + 1) * z.val.y⟩ := by
  rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_pNegR, sub_eq_add_neg]
  exact ⟨ExpAffineGroup.ext (by simp; ring) (by simp), ExpAffineGroup.ext (by simp; ring)
    (by simp [show -z.val.x + 1 = 1 + -z.val.x by ring, Real.exp_add]; ring)⟩
/-- `ExpAffineM2` is not symmetric, witnessed at `(0, 1)`. -/
theorem expAffineM2_not_isSymmetricPseudoMV : ¬ IsSymmetricPseudoMV ExpAffineM2 := fun hsym ↦ by
  let w : ExpAffineM2 := ⟨⟨0, 1⟩, (ExpAffineGroup.le_def _ _).mpr (.inr ⟨rfl, zero_le_one⟩),
    (ExpAffineGroup.le_def _ _).mpr (.inl (by simp))⟩
  have h := congrArg (fun z : ExpAffineM2 ↦ z.val.y) (isSymmetricPseudoMV_iff.mp hsym w)
  have ⟨hL, hR⟩ := expAffineM2_pNegL_pNegR w
  rw [hL, hR] at h; simp [w] at h; linarith [Real.one_lt_exp_iff.mpr one_pos]
private lemma val_expAffine_halfWeak (u : ExpAffineGroup) (huy : u.y = 0) [Fact (0 ≤ u)]
    (z : UnitIntervalPseudoMV ExpAffineGroup u) :
    (halfWeakSquareRoot (u := u) ExpAffineGroup.half ExpAffineGroup.two_nsmul_half
      (fun _ _ h ↦ ExpAffineGroup.le_of_two_nsmul_le h) z).val =
      ⟨(z.val.x + u.x) / 2, z.val.y / (Real.exp ((z.val.x - u.x) / 2) + 1)⟩ := by
  rw [val_halfWeakSquareRoot, sub_eq_add_neg]; refine ExpAffineGroup.ext
    (by change (z.val.x + -u.x) / 2 + u.x = (z.val.x + u.x) / 2; ring) <| by
      change Real.exp u.x * ((Real.exp (-u.x) * z.val.y + -Real.exp (-u.x) * u.y) /
        (Real.exp ((z.val.x + -u.x) / 2) + 1)) + u.y = _
      simp only [huy, mul_zero, add_zero, show (z.val.x + -u.x) / 2 = (z.val.x - u.x) / 2 by ring]
      rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
/-- Strict weak square root `r_2(x, y) = ((x+1)/2, y/(e^{(x-1)/2}+1))` on `ExpAffineM2`. -/
@[expose] noncomputable def expAffineRoot2 (z : ExpAffineM2) : ExpAffineM2 :=
  halfWeakSquareRoot (u := ExpAffineGroup.unit2) ExpAffineGroup.half
    ExpAffineGroup.two_nsmul_half (fun _ _ h ↦ ExpAffineGroup.le_of_two_nsmul_le h) z
/-- Explicit coordinate formula for `expAffineRoot2`. -/
@[simp, grind =] theorem val_expAffineRoot2 (z : ExpAffineM2) :
    (expAffineRoot2 z).val = ⟨(z.val.x + 1) / 2, z.val.y / (Real.exp ((z.val.x - 1) / 2) + 1)⟩ :=
  val_expAffine_halfWeak ExpAffineGroup.unit2 rfl z
/-- `expAffineRoot2` is a strict weak square root on `ExpAffineM2` (`¬ HasSquareRoot ExpAffineM2`,
correcting `$M$` for `$M_2$` in Example 6.2). -/
theorem isStrictWeakSquareRoot_expAffineRoot2_not_hasSquareRoot :
    IsStrictWeakSquareRoot expAffineRoot2 ∧ ¬ IsSquareRoot expAffineRoot2 ∧
      ¬ HasSquareRoot ExpAffineM2 :=
  let hno : ¬ HasSquareRoot ExpAffineM2 := fun hsq ↦
    expAffineM2_not_isSymmetricPseudoMV hsq.isSymmetricPseudoMV
  ⟨(ex_3_4_v_general (u := ExpAffineGroup.unit2) ExpAffineGroup.half ExpAffineGroup.two_nsmul_half
    (fun _ _ h ↦ ExpAffineGroup.le_of_two_nsmul_le h)).1, fun hr ↦ hno ⟨expAffineRoot2, hr⟩, hno⟩
/-- Unital $\ell$-group iso `ψ : PosRealAffineGroup ≃+o ExpAffineGroup`, `(h, g) ↦ (ln h, g)`. -/
@[expose] noncomputable def posRealAffineIsoExpAffine :
    UnitalOrderAddMonoidIso PosRealAffineGroup ExpAffineGroup
      PosRealAffineGroup.unit ExpAffineGroup.unit3 where
  toFun p := ⟨Real.log p.h, p.g⟩; invFun q := ⟨Real.exp q.x, Real.exp_pos q.x, q.y⟩
  left_inv p := PosRealAffineGroup.ext (Real.exp_log p.hh) rfl
  right_inv q := ExpAffineGroup.ext (Real.log_exp q.x) rfl
  map_add' p q :=
    ExpAffineGroup.ext (Real.log_mul p.hh.ne' q.hh.ne') (by simp [Real.exp_log q.hh])
  map_le_map_iff' {p q} := by
    simp [PosRealAffineGroup.le_def, ExpAffineGroup.le_def, Real.log_lt_log_iff p.hh q.hh,
      Real.log_injOn_pos.eq_iff p.hh q.hh]
  map_unit' := rfl
/-- Forward evaluation of `posRealAffineIsoExpAffine`. -/
@[simp, grind =] lemma posRealAffineIsoExpAffine_apply (p : PosRealAffineGroup) :
    posRealAffineIsoExpAffine p = ⟨Real.log p.h, p.g⟩ := rfl
/-- Inverse evaluation of `posRealAffineIsoExpAffine`. -/
@[simp, grind =] lemma posRealAffineIsoExpAffine_symm_apply (q : ExpAffineGroup) :
    posRealAffineIsoExpAffine.symm q = ⟨Real.exp q.x, Real.exp_pos q.x, q.y⟩ := rfl
/-- Induced pseudo MV-algebra isomorphism `PosRealAffineM ≃ ExpAffineM3`. -/
@[expose] noncomputable def posRealAffineEquivExpAffineM3 :
    PseudoMVEquiv PosRealAffineM ExpAffineM3 :=
  UnitIntervalPseudoMV.mapEquiv posRealAffineIsoExpAffine
/-- Underlying group value of `posRealAffineEquivExpAffineM3 z`. -/
@[simp, grind =] lemma val_posRealAffineEquivExpAffineM3 (z : PosRealAffineM) :
    (posRealAffineEquivExpAffineM3 z).val = ⟨Real.log z.val.h, z.val.g⟩ := rfl
/-- Strict weak square root `r_3(x, y) = half ((x, y) - (ln 2, 0)) + (ln 2, 0)`. -/
@[expose] noncomputable def expAffineRoot3 (z : ExpAffineM3) : ExpAffineM3 :=
  halfWeakSquareRoot (u := ExpAffineGroup.unit3) ExpAffineGroup.half
    ExpAffineGroup.two_nsmul_half (fun _ _ h ↦ ExpAffineGroup.le_of_two_nsmul_le h) z
/-- Explicit coordinate formula for `expAffineRoot3`. -/
@[simp, grind =] theorem val_expAffineRoot3 (z : ExpAffineM3) :
    (expAffineRoot3 z).val =
      ⟨(z.val.x + Real.log 2) / 2, z.val.y / (Real.exp ((z.val.x - Real.log 2) / 2) + 1)⟩ :=
  val_expAffine_halfWeak ExpAffineGroup.unit3 rfl z
/-- `expAffineRoot3` is a strict weak square root on `ExpAffineM3` that is not a square root,
and `posRealAffineEquivExpAffineM3` intertwines `exExampleRoot` with `expAffineRoot3`. -/
theorem isStrictWeakSquareRoot_expAffineRoot3_intertwine :
    IsStrictWeakSquareRoot expAffineRoot3 ∧ ¬ IsSquareRoot expAffineRoot3 ∧
      ¬ HasSquareRoot ExpAffineM3 ∧ ∀ z : PosRealAffineM,
        posRealAffineEquivExpAffineM3 (exExampleRoot z) =
          expAffineRoot3 (posRealAffineEquivExpAffineM3 z) := by
  have hno : ¬ HasSquareRoot ExpAffineM3 := fun hsq ↦
    not_isSquareRoot_exExampleRoot.2 ((posRealAffineEquivExpAffineM3.hasSquareRoot_iff).mpr hsq)
  refine ⟨(ex_3_4_v_general (u := ExpAffineGroup.unit3) ExpAffineGroup.half
    ExpAffineGroup.two_nsmul_half (fun _ _ h ↦ ExpAffineGroup.le_of_two_nsmul_le h)).1,
    fun hr ↦ hno ⟨expAffineRoot3, hr⟩, hno, fun z ↦ UnitIntervalPseudoMV.ext ?_⟩
  rw [val_posRealAffineEquivExpAffineM3, val_expAffineRoot3, val_posRealAffineEquivExpAffineM3,
    val_exExampleRoot]; refine ExpAffineGroup.ext ?_ ?_ <;> dsimp only
  · rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos two_pos z.val.hh),
      Real.log_mul two_ne_zero z.val.hh.ne']; ring
  · have hexp : Real.exp ((Real.log z.val.h - Real.log 2) / 2) = Real.sqrt (2 * z.val.h) / 2 :=
      (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp <| by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * ((Real.log z.val.h - Real.log 2) / 2) =
          Real.log z.val.h - Real.log 2 by push_cast; ring, Real.exp_sub, Real.exp_log z.val.hh,
          Real.exp_log two_pos, div_pow, Real.sq_sqrt (mul_pos two_pos z.val.hh).le]; ring
    rw [hexp]; field_simp
end ExpAffineGroupAndExample1
end
end Papers.arxiv_2210_09350
