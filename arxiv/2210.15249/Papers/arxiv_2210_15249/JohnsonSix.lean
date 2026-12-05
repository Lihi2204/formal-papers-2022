module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ademir Hujdurović, Đorđe Mitrović, "Some
   conditions implying stability of graphs", arXiv:2210.15249, https://arxiv.org/abs/2210.15249,
   DOI: https://doi.org/10.1002/jgt.23018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2210_15249.ManyTriangles

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Exceptional Six-Element Johnson Graphs and Their Exact Indices of Instability

This module formalizes the index of instability of canonical bipartite double covers and establishes
the non-trivial instability and exact indices of instability of the exceptional Johnson graphs on a
six-element ground set (`johnsonGraph (Fin 6) 2`, `johnsonGraph (Fin 6) 4`, and
`johnsonGraph (Fin 6) 3`) from Ademir Hujdurović and Đorđe Mitrović, *Some conditions implying
stability of graphs* (`arXiv:2210.15249`), under standard Lean axioms.

Rather than relying on computer-algebra enumeration of automorphism groups, the indices of
instability are established conceptually:
* For `johnsonGraph (Fin 6) 2` (`15` vertices), we identify the graph with the symplectic
  non-orthogonality graph on the `15` nonzero vectors of `Fin 4 → ZMod 2`, prove that its group of
  double-cover pair automorphisms is canonically in bijection with `GL(4, 𝔽_2)` of order `20,160`,
  prove via `5`-clique stars that its automorphism group has order `6! = 720`, and deduce
  `instabilityIndex = 20,160 / 720 = 28`. Complement duality transports non-trivial instability and
  index `28` to `johnsonGraph (Fin 6) 4`.
* For `johnsonGraph (Fin 6) 3` (`20` vertices), we prove via triangle common-neighbor parity and
  connectedness that every double-cover pair automorphism `(h₁, h₂)` satisfies either `h₂ = h₁` or
  `h₂ = c * h₁` where `c` is subset complementation, and construct an explicit distance-swapping
  bijection via the quadratic norm identity `(i + j)^2 + (i - j)^2 = 2 (i^2 + j^2)` over `ZMod 3`
  on a `3 + 3` partition of `Fin 6`, proving `instabilityIndex = 2`.

## Main declarations

* `Papers.arxiv_2210_15249.instabilityIndex`,
  `Papers.arxiv_2210_15249.instabilityIndex_def`,
  `Papers.arxiv_2210_15249.Iso.instabilityIndex_eq`,
  `Papers.arxiv_2210_15249.isStable_iff_instabilityIndex_eq_one`: the index of instability
  `[Aut(BX) : Aut(X) × S_2]`, isomorphism invariance, and equivalence between stability and index
  `1`.
* `Papers.arxiv_2210_15249.pairAutSubgroup`,
  `Papers.arxiv_2210_15249.pairAutSubgroup_def`,
  `Papers.arxiv_2210_15249.mem_pairAutSubgroup_iff`,
  `Papers.arxiv_2210_15249.instabilityIndex_mul_card_aut`,
  `Papers.arxiv_2210_15249.instabilityIndex_eq_card_pairAut_div`: subgroup of double-cover pair
  automorphisms and Lagrange index reduction `instabilityIndex X * |Aut(X)| = |PairAut(X)|` for
  connected non-bipartite graphs.
* `Papers.arxiv_2210_15249.instabilityIndex_johnsonGraph_six_two`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_johnsonGraph_six_two`,
  `Papers.arxiv_2210_15249.isSRGWith_johnsonGraph_fin_six_two`,
  `Papers.arxiv_2210_15249.isStronglyRegularGraph_johnsonGraph_fin_six_two`,
  `Papers.arxiv_2210_15249.johnsonGraph_fin_six_two_srg_witness`: exact index of instability `28`
  and non-trivial instability of `johnsonGraph (Fin 6) 2`, plus verification that it is a
  `(15, 8, 4, 4)`-strongly regular non-trivially unstable witness.
* `Papers.arxiv_2210_15249.johnsonGraphSixTwoIsoSixFour`,
  `Papers.arxiv_2210_15249.johnsonGraphSixTwoIsoSixFour_apply_val`,
  `Papers.arxiv_2210_15249.johnsonGraphSixTwoIsoSixFour_symm_apply_val`,
  `Papers.arxiv_2210_15249.instabilityIndex_johnsonGraph_six_four`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_johnsonGraph_six_four`: complement
  isomorphism `J(6, 2) ≃g J(6, 4)`, exact index of instability `28`, and non-trivial instability of
  `johnsonGraph (Fin 6) 4`.
* `Papers.arxiv_2210_15249.instabilityIndex_johnsonGraph_six_three`,
  `Papers.arxiv_2210_15249.isGraphNontriviallyUnstable_johnsonGraph_six_three`: exact index of
  instability `2` and non-trivial instability of `johnsonGraph (Fin 6) 3`.

## Source correspondence

* `StabilityConditions2.tex`:
  * `\label{JohnsonStable}` (lines 391–407, parts (3)–(4) and instability indices):
    `instabilityIndex`, `instabilityIndex_johnsonGraph_six_two`,
    `isGraphNontriviallyUnstable_johnsonGraph_six_two`, `johnsonGraphSixTwoIsoSixFour`,
    `instabilityIndex_johnsonGraph_six_four`, `isGraphNontriviallyUnstable_johnsonGraph_six_four`,
    `instabilityIndex_johnsonGraph_six_three`, `isGraphNontriviallyUnstable_johnsonGraph_six_three`.
  * `\label{SRGStable}` (lines 464–466, non-vacuity witness):
    `isSRGWith_johnsonGraph_fin_six_two`, `isStronglyRegularGraph_johnsonGraph_fin_six_two`,
    `johnsonGraph_fin_six_two_srg_witness`.

## Formalization notes

None.
-/

@[expose] public section

open SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2210_15249

/-! ### 1. Index of Instability and Pair-Automorphism Reduction -/

section InstabilityIndex

/-- The index of instability of a simple graph `X`: the subgroup index of the canonical expected
automorphism subgroup `X.canonicalDoubleCoverAut` inside the full automorphism group of
`X.bipartiteDoubleCover`. -/
noncomputable def instabilityIndex {V : Type*} (X : SimpleGraph V) : ℕ :=
  X.canonicalDoubleCoverAut.index

/-- Definitional unfolding of `instabilityIndex`. -/
lemma instabilityIndex_def {V : Type*} (X : SimpleGraph V) :
    instabilityIndex X = X.canonicalDoubleCoverAut.index := rfl

/-- Graph isomorphisms preserve the index of instability. -/
theorem Iso.instabilityIndex_eq {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (e : X ≃g Y) : instabilityIndex X = instabilityIndex Y := by
  let E : X.bipartiteDoubleCover ≃g Y.bipartiteDoubleCover := e.bipartiteDoubleCover
  let conj : (X.bipartiteDoubleCover ≃g X.bipartiteDoubleCover) ≃*
      (Y.bipartiteDoubleCover ≃g Y.bipartiteDoubleCover) :=
    { toFun := fun φ ↦ (E.symm.trans φ).trans E
      invFun := fun ψ ↦ (E.trans ψ).trans E.symm
      left_inv := fun φ ↦ RelIso.ext fun x ↦ by
        change E.symm (E (φ (E.symm (E x)))) = φ x
        rw [E.symm_apply_apply, E.symm_apply_apply]
      right_inv := fun ψ ↦ RelIso.ext fun y ↦ by
        change E (E.symm (ψ (E (E.symm y)))) = ψ y
        rw [E.apply_symm_apply, E.apply_symm_apply]
      map_mul' := fun φ₁ φ₂ ↦ RelIso.ext fun y ↦ by
        change E (φ₁ (φ₂ (E.symm y))) = E (φ₁ (E.symm (E (φ₂ (E.symm y)))))
        rw [E.symm_apply_apply] }
  have hmap : X.canonicalDoubleCoverAut.map (conj : _ →* _) = Y.canonicalDoubleCoverAut := by
    ext ψ
    rw [Subgroup.mem_map, Y.mem_canonicalDoubleCoverAut_iff]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨α, rfl | rfl⟩ := (X.mem_canonicalDoubleCoverAut_iff φ).mp hφ
      · exact ⟨(e.symm.trans α).trans e, Or.inl (by ext (y | y) <;> rfl)⟩
      · exact ⟨(e.symm.trans α).trans e, Or.inr (by ext (y | y) <;> rfl)⟩
    · rintro ⟨β, rfl | rfl⟩
      · have heβ : ∀ y, e (e.symm (β (e (e.symm y)))) = β y := fun _ ↦ by simp
        refine ⟨X.autToBipartiteDoubleCover ((e.trans β).trans e.symm),
          (X.mem_canonicalDoubleCoverAut_iff _).mpr ⟨_, Or.inl rfl⟩, ?_⟩
        ext (y | y); exacts [congrArg Sum.inl (heβ y), congrArg Sum.inr (heβ y)]
      · have heβ : ∀ y, e (e.symm (β (e (e.symm y)))) = β y := fun _ ↦ by simp
        refine ⟨X.bipartiteDoubleCoverSwap * X.autToBipartiteDoubleCover ((e.trans β).trans e.symm),
          (X.mem_canonicalDoubleCoverAut_iff _).mpr ⟨_, Or.inr rfl⟩, ?_⟩
        ext (y | y); exacts [congrArg Sum.inr (heβ y), congrArg Sum.inl (heβ y)]
  rw [instabilityIndex_def, instabilityIndex_def, ← hmap,
    Subgroup.index_map_equiv X.canonicalDoubleCoverAut conj]

/-- A simple graph `X` is stable if and only if its index of instability equals `1`. -/
theorem isStable_iff_instabilityIndex_eq_one {V : Type*} (X : SimpleGraph V) :
    X.IsStable ↔ instabilityIndex X = 1 := by
  rw [X.isStable_def, instabilityIndex_def, Subgroup.index_eq_one]

/-- The subgroup of double-cover pair automorphisms `(g₁, g₂)` of `X` inside
`Equiv.Perm V × Equiv.Perm V`. -/
def pairAutSubgroup {V : Type*} (X : SimpleGraph V) :
    Subgroup (Equiv.Perm V × Equiv.Perm V) where
  carrier := {p | X.IsDoubleCoverPairAut p.1 p.2}
  one_mem' := by exact X.isDoubleCoverPairAut_refl
  mul_mem' hp hq := by exact hp.mul hq
  inv_mem' hp := by exact hp.inv

/-- Definitional unfolding of the carrier of `pairAutSubgroup`. -/
lemma pairAutSubgroup_def {V : Type*} (X : SimpleGraph V) :
    (pairAutSubgroup X).carrier = {p | X.IsDoubleCoverPairAut p.1 p.2} := rfl

/-- Membership characterization for `pairAutSubgroup`. -/
@[simp, grind =]
theorem mem_pairAutSubgroup_iff {V : Type*} {X : SimpleGraph V}
    {p : Equiv.Perm V × Equiv.Perm V} :
    p ∈ pairAutSubgroup X ↔ X.IsDoubleCoverPairAut p.1 p.2 := Iff.rfl

private def pairAutSubgroupEquiv {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (e : X ≃g Y) : pairAutSubgroup X ≃ pairAutSubgroup Y where
  toFun p := ⟨(e.toEquiv.permCongr p.1.1, e.toEquiv.permCongr p.1.2), fun y₁ y₂ ↦ by
    change Y.Adj (e (p.1.1 (e.symm y₁))) (e (p.1.2 (e.symm y₂))) ↔ Y.Adj y₁ y₂
    rw [e.map_rel_iff, p.2 (e.symm y₁) (e.symm y₂), ← e.map_rel_iff, e.apply_symm_apply,
      e.apply_symm_apply]⟩
  invFun q := ⟨(e.symm.toEquiv.permCongr q.1.1, e.symm.toEquiv.permCongr q.1.2), fun x₁ x₂ ↦ by
    change X.Adj (e.symm (q.1.1 (e x₁))) (e.symm (q.1.2 (e x₂))) ↔ X.Adj x₁ x₂
    rw [e.symm.map_rel_iff, q.2 (e x₁) (e x₂), ← e.symm.map_rel_iff, e.symm_apply_apply,
      e.symm_apply_apply]⟩
  left_inv p := Subtype.ext <| Prod.ext
    (Equiv.ext fun x ↦ by change e.symm (e (p.1.1 (e.symm (e x)))) = p.1.1 x; simp)
    (Equiv.ext fun x ↦ by change e.symm (e (p.1.2 (e.symm (e x)))) = p.1.2 x; simp)
  right_inv q := Subtype.ext <| Prod.ext
    (Equiv.ext fun y ↦ by change e (e.symm (q.1.1 (e (e.symm y)))) = q.1.1 y; simp)
    (Equiv.ext fun y ↦ by change e (e.symm (q.1.2 (e (e.symm y)))) = q.1.2 y; simp)

/-- For a connected non-bipartite graph `X`, the product of `instabilityIndex X` and
`Nat.card (X ≃g X)` equals `Nat.card (pairAutSubgroup X)`. -/
theorem instabilityIndex_mul_card_aut {V : Type*} {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) :
    instabilityIndex X * Nat.card (X ≃g X) = Nat.card (pairAutSubgroup X) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  let zEquiv : Bool ≃ Subgroup.zpowers X.bipartiteDoubleCoverSwap :=
    Equiv.ofBijective
      (fun b ↦ if b then ⟨X.bipartiteDoubleCoverSwap, Subgroup.mem_zpowers _⟩ else 1)
      ⟨fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exact (X.bipartiteDoubleCoverSwap_ne_one (congrArg Subtype.val h).symm).elim
        · exact (X.bipartiteDoubleCoverSwap_ne_one (congrArg Subtype.val h)).elim
        · rfl,
       fun ⟨x, hx⟩ ↦ by
        rcases (X.mem_zpowers_bipartiteDoubleCoverSwap_iff x).mp hx with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩⟩
  have hcard_z : Nat.card (Subgroup.zpowers X.bipartiteDoubleCoverSwap) = 2 := by
    rw [← Nat.card_congr zEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard_canon : Nat.card X.canonicalDoubleCoverAut = 2 * Nat.card (X ≃g X) := by
    rw [Nat.card_congr X.canonicalDoubleCoverAutMulEquiv.toEquiv, Nat.card_prod, hcard_z, mul_comm]
  let bdcMap : Bool × pairAutSubgroup X → (X.bipartiteDoubleCover ≃g X.bipartiteDoubleCover) :=
    fun ⟨b, p⟩ ↦ if b then X.bipartiteDoubleCoverSwap * X.doubleCoverPairAut p.2
      else X.doubleCoverPairAut p.2
  have hbdc_bij : Function.Bijective bdcMap := by
    refine ⟨fun ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ heq ↦ ?_, fun φ ↦ ?_⟩
    · have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exact (Sum.inl_ne_inr (DFunLike.congr_fun heq (.inl v₀))).elim
        · exact (Sum.inr_ne_inl (DFunLike.congr_fun heq (.inl v₀))).elim
        · rfl
      subst hb
      have hpair_eq : X.doubleCoverPairAut p₁.2 = X.doubleCoverPairAut p₂.2 := by
        cases b₁; exacts [heq, mul_left_cancel heq]
      have h1 : p₁.1.1 = p₂.1.1 := Equiv.ext fun v ↦
        Sum.inl.inj (DFunLike.congr_fun hpair_eq (.inl v))
      have h2 : p₁.1.2 = p₂.1.2 := Equiv.ext fun v ↦
        Sum.inr.inj (DFunLike.congr_fun hpair_eq (.inr v))
      exact Prod.ext rfl (Subtype.ext (Prod.ext h1 h2))
    · obtain ⟨g₁, g₂, hp, rfl | rfl⟩ := X.bipartiteDoubleCover_aut_decomp hconn hnb φ
      · exact ⟨(false, ⟨(g₁, g₂), hp⟩), rfl⟩
      · exact ⟨(true, ⟨(g₁, g₂), hp⟩), rfl⟩
  have hcard_bdc : Nat.card (X.bipartiteDoubleCover ≃g X.bipartiteDoubleCover) =
      2 * Nat.card (pairAutSubgroup X) := by
    rw [← Nat.card_congr (Equiv.ofBijective bdcMap hbdc_bij), Nat.card_prod,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have hlag := X.canonicalDoubleCoverAut.index_mul_card
  rw [← instabilityIndex_def, hcard_canon, hcard_bdc] at hlag
  exact Nat.mul_left_cancel Nat.two_pos ((mul_left_comm _ _ _).trans hlag)

/-- On a finite vertex type `V`, the index of instability of a connected non-bipartite graph `X`
is the quotient `Nat.card (pairAutSubgroup X) / Nat.card (X ≃g X)`. -/
theorem instabilityIndex_eq_card_pairAut_div {V : Type*} [Finite V] {X : SimpleGraph V}
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) :
    instabilityIndex X = Nat.card (pairAutSubgroup X) / Nat.card (X ≃g X) := by
  have : Finite (X ≃g X) :=
    Finite.of_injective (fun φ : X ≃g X ↦ φ.toEquiv) RelIso.toEquiv_injective
  have hpos : 0 < Nat.card (X ≃g X) := Nat.card_pos
  rw [← instabilityIndex_mul_card_aut hconn hnb, Nat.mul_div_cancel _ hpos]

end InstabilityIndex

/-! ### 2. Symplectic Linear Algebra Model of `J(6, 2)` and Exact Index `28` -/

section JohnsonSixTwo

private abbrev W4 := Fin 4 → ZMod 2
private abbrev NZ4 := {x : W4 // x ≠ 0}
private abbrev V62 := {s : Finset (Fin 6) // s.card = 2}

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by revert a; decide
private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide
private lemma zmod2_eq_of_eq_one_iff {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  revert a b; decide
private lemma zmod2_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide

private def dot4 (x y : W4) : ZMod 2 := ∑ j : Fin 4, x j * y j

private lemma dot4_comm (x y : W4) : dot4 x y = dot4 y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dot4_add_left (x₁ x₂ y : W4) : dot4 (x₁ + x₂) y = dot4 x₁ y + dot4 x₂ y := by
  simp only [dot4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot4_add_right (x y₁ y₂ : W4) : dot4 x (y₁ + y₂) = dot4 x y₁ + dot4 x y₂ := by
  rw [dot4_comm, dot4_add_left, dot4_comm y₁ x, dot4_comm y₂ x]

private lemma dot4_zero_left (y : W4) : dot4 0 y = 0 := by simp [dot4]
private lemma dot4_zero_right (x : W4) : dot4 x 0 = 0 := by simp [dot4]
private lemma dot4_single_left (i : Fin 4) (y : W4) : dot4 (Pi.single i 1) y = y i := by
  simp [dot4, Pi.single_apply]

private lemma dot4_eq_zero_of_forall {x : W4} (h : ∀ y : W4, dot4 x y = 0) : x = 0 := by
  funext i; have hi := h (Pi.single i 1); rwa [dot4_comm, dot4_single_left] at hi

private lemma eq_of_forall_dot4_eq {u v : W4} (h : ∀ x : W4, dot4 x u = dot4 x v) : u = v := by
  funext i; simpa only [dot4_single_left] using h (Pi.single i 1)

private def phiFun (x : W4) : W4 := fun j ↦ x j + ∑ i : Fin 4, x i

private lemma sum_phiFun (x : W4) : ∑ j : Fin 4, phiFun x j = ∑ i : Fin 4, x i := by
  revert x; decide

private lemma phiFun_involutive : Function.Involutive phiFun := fun x ↦ by
  funext j; change phiFun x j + ∑ i : Fin 4, phiFun x i = x j
  rw [sum_phiFun]; simp only [phiFun, add_assoc, zmod2_add_self, add_zero]

private def phiEquiv : W4 ≃ₗ[ZMod 2] W4 where
  toFun := phiFun
  invFun := phiFun
  left_inv := phiFun_involutive
  right_inv := phiFun_involutive
  map_add' x y := by funext j; simp only [phiFun, Pi.add_apply, Finset.sum_add_distrib]; abel
  map_smul' r x := by rcases zmod2_zero_or_one r with rfl | rfl <;> funext j <;> simp [phiFun]

private def sympForm (x y : W4) : ZMod 2 := dot4 (phiFun x) y

private lemma sympForm_eq (x y : W4) :
    sympForm x y = (∑ j : Fin 4, x j * y j) + (∑ i : Fin 4, x i) * (∑ j : Fin 4, y j) := by
  simp only [sympForm, dot4, phiFun, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

private lemma sympForm_symm (x y : W4) : sympForm x y = sympForm y x := by
  rw [sympForm_eq, sympForm_eq]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (mul_comm _ _)

private lemma sympForm_self (x : W4) : sympForm x x = 0 := by
  rw [sympForm_eq, zmod2_mul_self,
    show ∑ j : Fin 4, x j * x j = ∑ j : Fin 4, x j from
      Finset.sum_congr rfl fun j _ ↦ zmod2_mul_self (x j), zmod2_add_self]

private lemma sympForm_add_left (x₁ x₂ y : W4) :
    sympForm (x₁ + x₂) y = sympForm x₁ y + sympForm x₂ y := by
  change dot4 (phiEquiv (x₁ + x₂)) y = dot4 (phiEquiv x₁) y + dot4 (phiEquiv x₂) y
  rw [map_add, dot4_add_left]

private lemma sympForm_zero_left (y : W4) : sympForm 0 y = 0 := by
  change dot4 (phiEquiv 0) y = 0; rw [map_zero, dot4_zero_left]

private lemma sympForm_zero_right (x : W4) : sympForm x 0 = 0 := dot4_zero_right _

private lemma sympForm_nondeg_left {x : W4} (h : ∀ y : W4, sympForm x y = 0) : x = 0 :=
  phiEquiv.injective (by rw [map_zero]; exact dot4_eq_zero_of_forall h)

private lemma eq_of_forall_sympForm_right {u v : W4}
    (h : ∀ x : W4, sympForm x u = sympForm x v) : u = v :=
  eq_of_forall_dot4_eq fun x ↦ by
    have hx := h (phiFun x); rwa [sympForm, sympForm, phiFun_involutive] at hx

private def sympGraph : SimpleGraph NZ4 where
  Adj u v := sympForm u.1 v.1 = 1
  symm.symm _ _ h := by rwa [sympForm_symm]
  loopless := ⟨fun u h ↦ by rw [sympForm_self] at h; exact zero_ne_one h⟩

private def charVec6 (s : Finset (Fin 6)) (i : Fin 6) : ZMod 2 :=
  if i ∈ s then 1 else 0

private lemma sum_charVec6 (s : Finset (Fin 6)) :
    ∑ i : Fin 6, charVec6 s i = (s.card : ZMod 2) := by
  simp [charVec6]

private lemma sum_charVec6_mul (s t : Finset (Fin 6)) :
    ∑ i : Fin 6, charVec6 s i * charVec6 t i = ((s ∩ t).card : ZMod 2) := by
  have h : ∀ i : Fin 6, charVec6 s i * charVec6 t i = charVec6 (s ∩ t) i := fun i ↦ by
    simp only [charVec6, Finset.mem_inter]
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]
  simp_rw [h, sum_charVec6]

private def liftW4 (x : W4) : Fin 6 → ZMod 2
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3
  | ⟨4, _⟩ => x 0 + x 1 + x 2 + x 3
  | ⟨5, _⟩ => 0

private lemma sum_liftW4_mul (x y : W4) :
    ∑ i : Fin 6, liftW4 x i * liftW4 y i = sympForm x y := by
  rw [sympForm_eq, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  change x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 +
      (x 0 + x 1 + x 2 + x 3) * (y 0 + y 1 + y 2 + y 3) + 0 * 0 = _
  ring

private def toW4 (s : V62) : W4 :=
  fun j ↦ charVec6 s.1 ⟨j.val, by omega⟩ + charVec6 s.1 5

private lemma liftW4_toW4 (s : V62) (i : Fin 6) :
    liftW4 (toW4 s) i = charVec6 s.1 i + charVec6 s.1 5 := by
  have hsum : ∑ k : Fin 6, charVec6 s.1 k = 0 := by rw [sum_charVec6, s.2]; rfl
  rw [Fin.sum_univ_six] at hsum
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · refine zmod2_eq_of_add_eq_zero ?_
    change ((charVec6 s.1 0 + charVec6 s.1 5) + (charVec6 s.1 1 + charVec6 s.1 5) +
        (charVec6 s.1 2 + charVec6 s.1 5) + (charVec6 s.1 3 + charVec6 s.1 5)) +
      (charVec6 s.1 4 + charVec6 s.1 5) = 0
    have hlin : ((charVec6 s.1 0 + charVec6 s.1 5) + (charVec6 s.1 1 + charVec6 s.1 5) +
          (charVec6 s.1 2 + charVec6 s.1 5) + (charVec6 s.1 3 + charVec6 s.1 5)) +
        (charVec6 s.1 4 + charVec6 s.1 5) =
      (charVec6 s.1 0 + charVec6 s.1 1 + charVec6 s.1 2 + charVec6 s.1 3 +
          charVec6 s.1 4 + charVec6 s.1 5) + 4 * charVec6 s.1 5 := by ring
    have h4 : (4 : ZMod 2) = 0 := rfl
    rw [hlin, hsum, h4, zero_mul, add_zero]
  · change (0 : ZMod 2) = charVec6 s.1 5 + charVec6 s.1 5
    exact (zmod2_add_self _).symm

private lemma toW4_ne_zero (s : V62) : toW4 s ≠ 0 := by
  intro h0
  have hall : ∀ i : Fin 6, charVec6 s.1 i = charVec6 s.1 5 := fun i ↦ by
    have hi := liftW4_toW4 s i
    rw [h0] at hi
    have hz : liftW4 0 i = 0 := by fin_cases i <;> simp [liftW4]
    exact zmod2_eq_of_add_eq_zero (hi.symm.trans hz)
  by_cases h5 : (5 : Fin 6) ∈ s.1
  · have huniv : s.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
      have hi := hall i
      simp only [charVec6, h5, ↓reduceIte] at hi
      by_contra hni; simp [hni] at hi
    have hc := s.2; rw [huniv, Finset.card_fin] at hc; omega
  · have hemp : s.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i his ↦ by
      have hi := hall i
      simp [charVec6, h5, his] at hi
    have hc := s.2; rw [hemp, Finset.card_empty] at hc; omega

private lemma toW4_injective : Function.Injective toW4 := by
  intro s t hst
  have hall : ∀ i : Fin 6, charVec6 s.1 i + charVec6 s.1 5 = charVec6 t.1 i + charVec6 t.1 5 :=
    fun i ↦ by rw [← liftW4_toW4, ← liftW4_toW4, hst]
  by_cases h5 : charVec6 s.1 5 = charVec6 t.1 5
  · refine Subtype.ext (Finset.ext fun i ↦ ?_)
    have hi : charVec6 s.1 i = charVec6 t.1 i := add_right_cancel (h5 ▸ hall i)
    by_cases hs : i ∈ s.1 <;> by_cases ht : i ∈ t.1 <;> simp_all [charVec6]
  · exfalso
    have hcomp : s.1 = t.1ᶜ := Finset.ext fun i ↦ by
      rw [Finset.mem_compl]
      have hi := hall i
      by_cases hs5 : (5 : Fin 6) ∈ s.1 <;> by_cases ht5 : (5 : Fin 6) ∈ t.1
      · simp [charVec6, hs5, ht5] at h5
      · by_cases hs : i ∈ s.1 <;> by_cases ht : i ∈ t.1 <;> simp_all [charVec6]
      · by_cases hs : i ∈ s.1 <;> by_cases ht : i ∈ t.1 <;> simp_all [charVec6]
      · simp [charVec6, hs5, ht5] at h5
    have hc : s.1.card = 4 := by rw [hcomp, Finset.card_compl, Fintype.card_fin, t.2]
    exact absurd (s.2.symm.trans hc) (by decide)

private lemma sympForm_toW4 (s t : V62) :
    sympForm (toW4 s) (toW4 t) = ((s.1 ∩ t.1).card : ZMod 2) := by
  rw [← sum_liftW4_mul]
  simp_rw [liftW4_toW4]
  have hs0 : ∑ i : Fin 6, charVec6 s.1 i = 0 := by rw [sum_charVec6, s.2]; rfl
  have ht0 : ∑ i : Fin 6, charVec6 t.1 i = 0 := by rw [sum_charVec6, t.2]; rfl
  have hexp : ∀ i : Fin 6,
      (charVec6 s.1 i + charVec6 s.1 5) * (charVec6 t.1 i + charVec6 t.1 5) =
        charVec6 s.1 i * charVec6 t.1 i + charVec6 s.1 i * charVec6 t.1 5 +
          charVec6 s.1 5 * charVec6 t.1 i + charVec6 s.1 5 * charVec6 t.1 5 :=
    fun _ ↦ by ring
  have h6 : ∀ a : ZMod 2, 6 • a = 0 := by decide
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs0, ht0, zero_mul,
    mul_zero, add_zero, Finset.sum_const, Finset.card_fin]
  rw [h6, zero_mul, add_zero, sum_charVec6_mul]

private noncomputable def johnsonSixTwoIsoSympGraph :
    johnsonGraph (Fin 6) 2 ≃g sympGraph := by
  let f : V62 → NZ4 := fun s ↦ ⟨toW4 s, toW4_ne_zero s⟩
  have hcard1 : Fintype.card V62 = 15 := by rw [card_finset_card_eq 2]; decide
  have hcard2 : Fintype.card NZ4 = 15 := by decide
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun s t h ↦ toW4_injective (congrArg Subtype.val h), hcard1.trans hcard2.symm⟩
  refine
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {s t} ↦ ?_ }
  change sympForm (toW4 s) (toW4 t) = 1 ↔ (s.1 ∩ t.1).card + 1 = 2
  rw [sympForm_toW4]
  have hle : (s.1 ∩ t.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
  interval_cases h : (s.1 ∩ t.1).card <;> decide

private def extZero (g : Equiv.Perm NZ4) (x : W4) : W4 :=
  if hx : x = 0 then 0 else (g ⟨x, hx⟩).1

private lemma extZero_zero (g : Equiv.Perm NZ4) : extZero g 0 = 0 := by
  simp [extZero]

private lemma extZero_ne_zero (g : Equiv.Perm NZ4) {x : W4} (hx : x ≠ 0) :
    extZero g x = (g ⟨x, hx⟩).1 := by
  simp [extZero, hx]

private lemma extZero_left_inv (g : Equiv.Perm NZ4) :
    Function.LeftInverse (extZero g.symm) (extZero g) := fun x ↦ by
  by_cases hx : x = 0
  · simp [hx, extZero_zero]
  · have hgx : (g ⟨x, hx⟩).1 ≠ 0 := (g ⟨x, hx⟩).2
    rw [extZero_ne_zero g hx, extZero_ne_zero g.symm hgx]
    exact congrArg Subtype.val (g.symm_apply_apply ⟨x, hx⟩)

private lemma sympForm_extZero {g₁ g₂ : Equiv.Perm NZ4}
    (hp : sympGraph.IsDoubleCoverPairAut g₁ g₂) (x y : W4) :
    sympForm (extZero g₁ x) (extZero g₂ y) = sympForm x y := by
  by_cases hx : x = 0
  · rw [hx, extZero_zero, sympForm_zero_left, sympForm_zero_left]
  · by_cases hy : y = 0
    · rw [hy, extZero_zero, sympForm_zero_right, sympForm_zero_right]
    · rw [extZero_ne_zero g₁ hx, extZero_ne_zero g₂ hy]
      exact zmod2_eq_of_eq_one_iff (hp ⟨x, hx⟩ ⟨y, hy⟩)

private def pairAutToLinEquiv (p : pairAutSubgroup sympGraph) : W4 ≃ₗ[ZMod 2] W4 where
  toFun := extZero p.1.1
  invFun := extZero p.1.1.symm
  left_inv := extZero_left_inv p.1.1
  right_inv := extZero_left_inv p.1.1.symm
  map_add' x₁ x₂ := by
    have hdiff : ∀ z : W4,
        sympForm (extZero p.1.1 (x₁ + x₂) + (extZero p.1.1 x₁ + extZero p.1.1 x₂)) z = 0 :=
      fun z ↦ by
        let y := extZero p.1.2.symm z
        have hy : extZero p.1.2 y = z := extZero_left_inv p.1.2.symm z
        rw [← hy, sympForm_add_left, sympForm_add_left, sympForm_extZero p.2,
          sympForm_extZero p.2, sympForm_extZero p.2, ← sympForm_add_left, zmod2_add_self]
    have h0 := sympForm_nondeg_left hdiff
    funext j
    exact zmod2_eq_of_add_eq_zero (congrFun h0 j)
  map_smul' r x := by
    rcases zmod2_zero_or_one r with rfl | rfl <;> simp [extZero_zero]

private def trLin (f : W4 →ₗ[ZMod 2] W4) : W4 →ₗ[ZMod 2] W4 where
  toFun y i := dot4 (f (Pi.single i 1)) y
  map_add' y₁ y₂ := funext fun i ↦ dot4_add_right _ y₁ y₂
  map_smul' r y := by
    rcases zmod2_zero_or_one r with rfl | rfl <;> funext i <;> simp [dot4_zero_right]

private lemma dot4_apply_eq_trLin (f : W4 →ₗ[ZMod 2] W4) (x y : W4) :
    dot4 (f x) y = dot4 x (trLin f y) := by
  have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [dot4, trLin, LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ j : Fin 4, (∑ i : Fin 4, f (x i • Pi.single i 1)) j * y j
      = ∑ j : Fin 4, ∑ i : Fin 4, (x i * f (Pi.single i 1) j) * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin 4, x i * ∑ j : Fin 4, f (Pi.single i 1) j * y j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

private def dualLinEquiv (L : W4 ≃ₗ[ZMod 2] W4) : W4 ≃ₗ[ZMod 2] W4 :=
  let M : W4 ≃ₗ[ZMod 2] W4 := phiEquiv.symm.trans (L.trans phiEquiv)
  LinearEquiv.ofLinearMap (trLin M.symm.toLinearMap) (trLin M.toLinearMap)
    (LinearMap.ext fun y ↦ eq_of_forall_dot4_eq fun x ↦ by
      change dot4 x (trLin M.symm.toLinearMap (trLin M.toLinearMap y)) = dot4 x y
      rw [← dot4_apply_eq_trLin, ← dot4_apply_eq_trLin]
      exact congrArg (dot4 · y) (M.apply_symm_apply x))
    (LinearMap.ext fun y ↦ eq_of_forall_dot4_eq fun x ↦ by
      change dot4 x (trLin M.toLinearMap (trLin M.symm.toLinearMap y)) = dot4 x y
      rw [← dot4_apply_eq_trLin, ← dot4_apply_eq_trLin]
      exact congrArg (dot4 · y) (M.symm_apply_apply x))

private lemma sympForm_dualLinEquiv (L : W4 ≃ₗ[ZMod 2] W4) (x y : W4) :
    sympForm (L x) (dualLinEquiv L y) = sympForm x y := by
  let M : W4 ≃ₗ[ZMod 2] W4 := phiEquiv.symm.trans (L.trans phiEquiv)
  have hM : phiFun (L x) = M (phiFun x) := by
    change phiEquiv (L x) = phiEquiv (L (phiEquiv.symm (phiEquiv x)))
    rw [phiEquiv.symm_apply_apply]
  change dot4 (phiFun (L x)) (trLin M.symm.toLinearMap y) = dot4 (phiFun x) y
  rw [hM, ← dot4_apply_eq_trLin]
  exact congrArg (dot4 · y) (M.symm_apply_apply (phiFun x))

private def resNZ4 (L : W4 ≃ₗ[ZMod 2] W4) : Equiv.Perm NZ4 where
  toFun u := ⟨L u.1, fun h ↦ u.2 (L.injective (h.trans (map_zero L).symm))⟩
  invFun u := ⟨L.symm u.1, fun h ↦ u.2 (L.symm.injective (h.trans (map_zero L.symm).symm))⟩
  left_inv u := Subtype.ext (L.symm_apply_apply u.1)
  right_inv u := Subtype.ext (L.apply_symm_apply u.1)

private def linEquivToPairAut (L : W4 ≃ₗ[ZMod 2] W4) : pairAutSubgroup sympGraph :=
  ⟨(resNZ4 L, resNZ4 (dualLinEquiv L)), fun u v ↦ by
    change sympForm (L u.1) (dualLinEquiv L v.1) = 1 ↔ sympForm u.1 v.1 = 1
    rw [sympForm_dualLinEquiv]⟩

private def sympPairAutEquivLin : pairAutSubgroup sympGraph ≃ (W4 ≃ₗ[ZMod 2] W4) where
  toFun := pairAutToLinEquiv
  invFun := linEquivToPairAut
  left_inv p := by
    have h1 : resNZ4 (pairAutToLinEquiv p) = p.1.1 := Equiv.ext fun u ↦
      Subtype.ext (extZero_ne_zero p.1.1 u.2)
    have h2_ext : ∀ y : W4, dualLinEquiv (pairAutToLinEquiv p) y = extZero p.1.2 y := fun y ↦
      eq_of_forall_sympForm_right fun z ↦ by
        let x := (pairAutToLinEquiv p).symm z
        have hx : pairAutToLinEquiv p x = z := (pairAutToLinEquiv p).apply_symm_apply z
        have hleft := sympForm_dualLinEquiv (pairAutToLinEquiv p) x y
        have hright := sympForm_extZero p.2 x y
        change sympForm (pairAutToLinEquiv p x) (extZero p.1.2 y) = sympForm x y at hright
        rw [hx] at hleft hright
        exact hleft.trans hright.symm
    have h2 : resNZ4 (dualLinEquiv (pairAutToLinEquiv p)) = p.1.2 := Equiv.ext fun u ↦
      Subtype.ext ((h2_ext u.1).trans (extZero_ne_zero p.1.2 u.2))
    exact Subtype.ext (Prod.ext h1 h2)
  right_inv L := LinearEquiv.ext fun x ↦ by
    by_cases hx : x = 0
    · change extZero (resNZ4 L) x = L x
      rw [hx, extZero_zero, map_zero]
    · exact extZero_ne_zero (resNZ4 L) hx

private lemma card_pairAutSubgroup_johnsonSixTwo :
    Nat.card (pairAutSubgroup (johnsonGraph (Fin 6) 2)) = 20160 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgl : Nat.card (W4 ≃ₗ[ZMod 2] W4) = 20160 := by
    let eGL : GL (Fin 4) (ZMod 2) ≃* (W4 ≃ₗ[ZMod 2] W4) :=
      Matrix.GeneralLinearGroup.toLin.trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) W4)
    rw [← Nat.card_congr eGL.toEquiv, Matrix.card_GL_field (𝔽 := ZMod 2) 4, ZMod.card 2]
    decide
  rw [Nat.card_congr (pairAutSubgroupEquiv johnsonSixTwoIsoSympGraph),
    Nat.card_congr sympPairAutEquivLin, hgl]

private def starClique62 (i : Fin 6) : Finset V62 :=
  Finset.univ.filter fun s ↦ i ∈ s.1

private lemma mem_starClique62 {i : Fin 6} {s : V62} :
    s ∈ starClique62 i ↔ i ∈ s.1 := by
  simp [starClique62]

private lemma card_starClique62 (i : Fin 6) : (starClique62 i).card = 5 := by
  revert i; decide

private lemma isNClique_starClique62 (i : Fin 6) :
    (johnsonGraph (Fin 6) 2).IsNClique 5 (starClique62 i) := by
  refine ⟨fun s hs t ht hst ↦ ?_, card_starClique62 i⟩
  rw [johnsonGraph_adj]
  have hi : i ∈ s.1 ∩ t.1 := Finset.mem_inter.mpr ⟨mem_starClique62.mp hs, mem_starClique62.mp ht⟩
  have hge : 1 ≤ (s.1 ∩ t.1).card := Finset.card_pos.mpr ⟨i, hi⟩
  have hlt : (s.1 ∩ t.1).card < 2 := by
    by_contra h2
    have hle : (s.1 ∩ t.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
    have heq2 : (s.1 ∩ t.1).card = 2 := by omega
    have hs_eq : s.1 ∩ t.1 = s.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq2, s.2])
    have ht_eq : s.1 ∩ t.1 = t.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq2, t.2])
    exact hst (Subtype.ext (hs_eq.symm.trans ht_eq))
  omega

private lemma starClique62_injective : Function.Injective starClique62 := by
  intro i₁ i₂ heq
  by_contra hne
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 6, k ≠ i₁ ∧ k ≠ i₂ := by
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hne rfl).elim | decide
  let s : V62 := ⟨{i₁, k}, Finset.card_pair hk1.symm⟩
  have hs1 : s ∈ starClique62 i₁ := mem_starClique62.mpr (Finset.mem_insert_self i₁ {k})
  have hs2 : i₂ ∈ s.1 := mem_starClique62.mp (heq ▸ hs1)
  rcases Finset.mem_insert.mp hs2 with heq' | hk
  · exact hne heq'.symm
  · exact hk2 (Finset.mem_singleton.mp hk).symm

private lemma eq_starClique62_of_isNClique {C : Finset V62}
    (hC : (johnsonGraph (Fin 6) 2).IsNClique 5 C) : ∃ i : Fin 6, C = starClique62 i := by
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by rw [hC.card_eq]; decide)
  have hc1 : (C.erase s₁).card = 4 := by rw [Finset.card_erase_of_mem hs₁, hC.card_eq]
  obtain ⟨s₂, hs₂'⟩ := Finset.card_pos.mp (by rw [hc1]; decide)
  have hc2 : ((C.erase s₁).erase s₂).card = 3 := by rw [Finset.card_erase_of_mem hs₂', hc1]
  have hs₂ : s₂ ≠ s₁ ∧ s₂ ∈ C := Finset.mem_erase.mp hs₂'
  have hinter12 : (s₁.1 ∩ s₂.1).card = 1 := by
    have h := (johnsonGraph_adj 2 s₁ s₂).mp (hC.isClique hs₁ hs₂.2 hs₂.1.symm); omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hinter12
  have has₁ : a ∈ s₁.1 := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).1
  have has₂ : a ∈ s₂.1 := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (s₁.1.erase a).card = 1 by
    have h := Finset.card_erase_add_one has₁; rw [s₁.2] at h; omega)
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (s₂.1.erase a).card = 1 by
    have h := Finset.card_erase_add_one has₂; rw [s₂.2] at h; omega)
  have hs₁_eq : s₁.1 = {a, b} := by rw [← Finset.insert_erase has₁, hb]
  have hs₂_eq : s₂.1 = {a, c} := by rw [← Finset.insert_erase has₂, hc]
  have hbc : b ≠ c := fun heq ↦ hs₂.1 (Subtype.ext (by rw [hs₂_eq, ← heq, hs₁_eq]))
  let t₀ : V62 := ⟨{b, c}, Finset.card_pair hbc⟩
  have hunique_not_a : ∀ s ∈ C, a ∉ s.1 → s = t₀ := fun s hs hnas ↦ by
    have hne1 : s ≠ s₁ := fun h ↦ hnas (h ▸ has₁)
    have hne2 : s ≠ s₂ := fun h ↦ hnas (h ▸ has₂)
    have hadj1 : (s.1 ∩ s₁.1).card = 1 := by
      have h := (johnsonGraph_adj 2 s s₁).mp (hC.isClique hs hs₁ hne1); omega
    have hadj2 : (s.1 ∩ s₂.1).card = 1 := by
      have h := (johnsonGraph_adj 2 s s₂).mp (hC.isClique hs hs₂.2 hne2); omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (s.1 ∩ s₁.1).card)
    have hxs : x ∈ s.1 := (Finset.mem_inter.mp hx).1
    have hxb : x = b := by
      rcases Finset.mem_insert.mp (hs₁_eq ▸ (Finset.mem_inter.mp hx).2) with hxa | hxb'
      · exact (hnas (hxa ▸ hxs)).elim
      · exact Finset.mem_singleton.mp hxb'
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (s.1 ∩ s₂.1).card)
    have hys : y ∈ s.1 := (Finset.mem_inter.mp hy).1
    have hyc : y = c := by
      rcases Finset.mem_insert.mp (hs₂_eq ▸ (Finset.mem_inter.mp hy).2) with hya | hyc'
      · exact (hnas (hya ▸ hys)).elim
      · exact Finset.mem_singleton.mp hyc'
    have hsub : t₀.1 ⊆ s.1 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with hzb | hz'
      · exact hzb ▸ hxb ▸ hxs
      · exact Finset.mem_singleton.mp hz' ▸ hyc ▸ hys
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t₀.2])).symm
  have hall_a : ∀ s ∈ C, a ∈ s.1 := fun s hs ↦ by
    by_contra hnas
    have ht₀C : t₀ ∈ C := hunique_not_a s hs hnas ▸ hs
    have ht₀_mem : t₀ ∈ (C.erase s₁).erase s₂ := Finset.mem_erase.mpr
      ⟨fun h ↦ hnas (hunique_not_a s hs hnas ▸ h ▸ has₂),
        Finset.mem_erase.mpr ⟨fun h ↦ hnas (hunique_not_a s hs hnas ▸ h ▸ has₁), ht₀C⟩⟩
    have hc3 : (((C.erase s₁).erase s₂).erase t₀).card = 2 := by
      rw [Finset.card_erase_of_mem ht₀_mem, hc2]
    obtain ⟨u, hu'⟩ := Finset.card_pos.mp (by rw [hc3]; decide)
    have hut₀ := (Finset.mem_erase.mp hu').1
    have hu2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu').2).1
    have hu1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu').2).2).1
    have huC := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu').2).2).2
    have hau : a ∈ u.1 := by_contra fun hnau ↦ hut₀ (hunique_not_a u huC hnau)
    have hadj_ut : (u.1 ∩ t₀.1).card = 1 := by
      have h := (johnsonGraph_adj 2 u t₀).mp (hC.isClique huC ht₀C hut₀); omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (u.1 ∩ t₀.1).card)
    have hzu : z ∈ u.1 := (Finset.mem_inter.mp hz).1
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with hzb | hzc
    · have hsub : s₁.1 ⊆ u.1 := fun w hw ↦ by
        rcases Finset.mem_insert.mp (hs₁_eq ▸ hw) with hwa | hwb
        · exact hwa ▸ hau
        · exact (Finset.mem_singleton.mp hwb).trans hzb.symm ▸ hzu
      exact hu1 (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [u.2, s₁.2])).symm)
    · have hzc' : z = c := Finset.mem_singleton.mp hzc
      have hsub : s₂.1 ⊆ u.1 := fun w hw ↦ by
        rcases Finset.mem_insert.mp (hs₂_eq ▸ hw) with hwa | hwc
        · exact hwa ▸ hau
        · exact (Finset.mem_singleton.mp hwc).trans hzc'.symm ▸ hzu
      exact hu2 (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [u.2, s₂.2])).symm)
  have hsub_star : C ⊆ starClique62 a := fun s hs ↦ mem_starClique62.mpr (hall_a s hs)
  exact ⟨a, Finset.eq_of_subset_of_card_le hsub_star (by rw [card_starClique62, hC.card_eq])⟩

private lemma map_isNClique62 (φ : johnsonGraph (Fin 6) 2 ≃g johnsonGraph (Fin 6) 2)
    (i : Fin 6) :
    (johnsonGraph (Fin 6) 2).IsNClique 5 ((starClique62 i).map φ.toEquiv.toEmbedding) := by
  have hcl := isNClique_starClique62 i
  refine ⟨fun x hx y hy hxy ↦ ?_, by simp [hcl.card_eq]⟩
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact φ.map_adj_iff.mpr (hcl.isClique hu hv fun huv ↦ hxy (congrArg φ huv))

private lemma card_aut_johnsonSixTwo :
    Nat.card (johnsonGraph (Fin 6) 2 ≃g johnsonGraph (Fin 6) 2) = 720 := by
  let isoFromPerm : Equiv.Perm (Fin 6) → (johnsonGraph (Fin 6) 2 ≃g johnsonGraph (Fin 6) 2) :=
    fun σ ↦ johnsonGraphIso σ 2
  have hbij : Function.Bijective isoFromPerm := by
    refine ⟨fun σ₁ σ₂ heq ↦ Equiv.ext fun i ↦ ?_, fun φ ↦ ?_⟩
    · obtain ⟨j, k, hji, hki, hjk⟩ : ∃ j k : Fin 6, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
        fin_cases i <;> decide
      let s₁ : V62 := ⟨{i, j}, Finset.card_pair hji.symm⟩
      let s₂ : V62 := ⟨{i, k}, Finset.card_pair hki.symm⟩
      have h1 : (johnsonGraphIso σ₁ 2 s₁).1 = (johnsonGraphIso σ₂ 2 s₁).1 :=
        congrArg Subtype.val (DFunLike.congr_fun heq s₁)
      have h2 : (johnsonGraphIso σ₁ 2 s₂).1 = (johnsonGraphIso σ₂ 2 s₂).1 :=
        congrArg Subtype.val (DFunLike.congr_fun heq s₂)
      have hint : s₁.1 ∩ s₂.1 = {i} := by
        ext x; simp only [s₁, s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hxi ↦ ⟨Or.inl hxi, Or.inl hxi⟩⟩
        rcases hx1 with hxi | hxj <;> rcases hx2 with hxi' | hxk
        · exact hxi
        · exact hxi
        · exact hxi'
        · exact (hjk (hxj.symm.trans hxk)).elim
      have hmap_int : ∀ σ : Equiv.Perm (Fin 6),
          (johnsonGraphIso σ 2 s₁).1 ∩ (johnsonGraphIso σ 2 s₂).1 = {σ i} := fun σ ↦ by
        rw [johnsonGraphIso_apply_val, johnsonGraphIso_apply_val, ← Finset.map_inter, hint,
          Finset.map_singleton, Equiv.coe_toEmbedding]
      have hsingle : ({σ₁ i} : Finset (Fin 6)) = {σ₂ i} := by
        rw [← hmap_int σ₁, ← hmap_int σ₂, h1, h2]
      exact Finset.singleton_injective hsingle
    · choose σFun hσFun using fun i : Fin 6 ↦
        eq_starClique62_of_isNClique (map_isNClique62 φ i)
      choose σInv hσInv using fun i : Fin 6 ↦
        eq_starClique62_of_isNClique (map_isNClique62 φ.symm i)
      have hleft : Function.LeftInverse σInv σFun := fun i ↦ starClique62_injective <| by
        rw [← hσInv (σFun i), ← hσFun i, Finset.map_map]
        ext s; simp
      have hright : Function.RightInverse σInv σFun := fun i ↦ starClique62_injective <| by
        rw [← hσFun (σInv i), ← hσInv i, Finset.map_map]
        ext s; simp
      let σ : Equiv.Perm (Fin 6) := ⟨σFun, σInv, hleft, hright⟩
      refine ⟨σ, RelIso.ext fun s ↦ Subtype.ext ?_⟩
      obtain ⟨i, b, hib, hs_eq⟩ := Finset.card_eq_two.mp s.2
      have hsi : s ∈ starClique62 i :=
        mem_starClique62.mpr (hs_eq ▸ Finset.mem_insert_self i {b})
      have hsb : s ∈ starClique62 b :=
        mem_starClique62.mpr (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hφi : σ i ∈ (φ s).1 := mem_starClique62.mp
        (hσFun i ▸ Finset.mem_map.mpr ⟨s, hsi, rfl⟩)
      have hφb : σ b ∈ (φ s).1 := mem_starClique62.mp
        (hσFun b ▸ Finset.mem_map.mpr ⟨s, hsb, rfl⟩)
      have hsub : ({σ i, σ b} : Finset (Fin 6)) ⊆ (φ s).1 := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with hzi | hzb
        · exact hzi ▸ hφi
        · exact Finset.mem_singleton.mp hzb ▸ hφb
      have hpair_eq : ({σ i, σ b} : Finset (Fin 6)) = (φ s).1 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [(φ s).2, Finset.card_pair (σ.injective.ne hib)])
      rw [johnsonGraphIso_apply_val, hs_eq, Finset.map_insert, Finset.map_singleton,
        Equiv.coe_toEmbedding, hpair_eq]
  rw [← Nat.card_congr (Equiv.ofBijective isoFromPerm hbij), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  decide

private lemma connected_johnsonSixTwo : (johnsonGraph (Fin 6) 2).Connected :=
  connected_johnsonGraph (by decide)

private lemma not_isBipartite_johnsonSixTwo : ¬ (johnsonGraph (Fin 6) 2).IsBipartite := by
  rintro ⟨c⟩
  let s₀ : V62 := ⟨{0, 1}, by decide⟩
  let s₁ : V62 := ⟨{0, 2}, by decide⟩
  let s₂ : V62 := ⟨{0, 3}, by decide⟩
  have h01 : (c s₀).val ≠ (c s₁).val := fun h ↦ c.valid (by decide) (Fin.ext h)
  have h02 : (c s₀).val ≠ (c s₂).val := fun h ↦ c.valid (by decide) (Fin.ext h)
  have h12 : (c s₁).val ≠ (c s₂).val := fun h ↦ c.valid (by decide) (Fin.ext h)
  have c0 := (c s₀).isLt; have c1 := (c s₁).isLt; have c2 := (c s₂).isLt
  omega

private lemma isTwinFree_johnsonSixTwo : (johnsonGraph (Fin 6) 2).IsTwinFree := by
  rw [isTwinFree_iff]
  intro u v hN
  by_contra hne
  by_cases hadj : (johnsonGraph (Fin 6) 2).Adj u v
  · exact not_adj_of_neighborSet_eq hN hadj
  · have hint0 : (u.1 ∩ v.1).card = 0 := by
      have hle : (u.1 ∩ v.1).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
      have hne1 : (u.1 ∩ v.1).card + 1 ≠ 2 := mt (johnsonGraph_adj 2 u v).mpr hadj
      have hne2 : (u.1 ∩ v.1).card ≠ 2 := fun h2 ↦ hne <| Subtype.ext <|
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2, u.2])).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, v.2]))
      omega
    obtain ⟨a, hau⟩ := Finset.card_pos.mp (by rw [u.2]; decide)
    have hu_card : ((u.1 ∪ v.1)ᶜ).card = 2 := by
      have hcu := Finset.card_union_add_card_inter u.1 v.1
      rw [u.2, v.2, hint0] at hcu
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [hu_card]; decide)
    have hdu : d ∉ u.1 := fun h ↦ (Finset.mem_compl.mp hd) (Finset.mem_union_left _ h)
    have hdv : d ∉ v.1 := fun h ↦ (Finset.mem_compl.mp hd) (Finset.mem_union_right _ h)
    have hav : a ∉ v.1 := fun h ↦ by
      have : 0 < (u.1 ∩ v.1).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hau, h⟩⟩
      omega
    let w : V62 := ⟨{a, d}, Finset.card_pair (fun had ↦ hdu (had ▸ hau))⟩
    have huw : (johnsonGraph (Fin 6) 2).Adj u w := by
      rw [johnsonGraph_adj]
      have heq : u.1 ∩ w.1 = {a} := by
        ext z
        simp only [w, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨hzu, rfl | rfl⟩; exacts [rfl, (hdu hzu).elim],
          by rintro rfl; exact ⟨hau, Or.inl rfl⟩⟩
      rw [heq, Finset.card_singleton]
    have hvw : (johnsonGraph (Fin 6) 2).Adj v w := (Set.ext_iff.mp hN w).mp huw
    have hvw_emp : v.1 ∩ w.1 = ∅ := by
      ext z
      simp only [w, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨hzv, rfl | rfl⟩
      · exact hav hzv
      · exact hdv hzv
    have hc := (johnsonGraph_adj 2 v w).mp hvw
    rw [hvw_emp, Finset.card_empty] at hc
    omega

/-- The Johnson graph `johnsonGraph (Fin 6) 2` has exact index of instability `28`. -/
theorem instabilityIndex_johnsonGraph_six_two :
    instabilityIndex (johnsonGraph (Fin 6) 2) = 28 := by
  have hmul := instabilityIndex_mul_card_aut connected_johnsonSixTwo not_isBipartite_johnsonSixTwo
  rw [card_aut_johnsonSixTwo, card_pairAutSubgroup_johnsonSixTwo] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 720) (hmul.trans (by decide : 20160 = 28 * 720))

/-- The Johnson graph `johnsonGraph (Fin 6) 2` is non-trivially unstable. -/
theorem isGraphNontriviallyUnstable_johnsonGraph_six_two :
    (johnsonGraph (Fin 6) 2).IsGraphNontriviallyUnstable := by
  rw [isGraphNontriviallyUnstable_iff, isStable_iff_instabilityIndex_eq_one,
    instabilityIndex_johnsonGraph_six_two]
  exact ⟨by decide, connected_johnsonSixTwo, isTwinFree_johnsonSixTwo,
    not_isBipartite_johnsonSixTwo⟩

/-- Canonical complement isomorphism between `johnsonGraph (Fin 6) 2` and
`johnsonGraph (Fin 6) 4`. -/
def johnsonGraphSixTwoIsoSixFour :
    johnsonGraph (Fin 6) 2 ≃g johnsonGraph (Fin 6) 4 where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
  invFun t := ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv t := Subtype.ext (compl_compl t.1)
  map_rel_iff' {s t} := by
    have h :=
      (johnsonGraphComplIso (V := Fin 6) (r := 2) (by decide)).map_rel_iff' (a := s) (b := t)
    simpa using h

/-- Underlying finset of `johnsonGraphSixTwoIsoSixFour s` is the complement `s.1ᶜ`. -/
@[simp, grind =]
theorem johnsonGraphSixTwoIsoSixFour_apply_val (s : {s : Finset (Fin 6) // s.card = 2}) :
    (johnsonGraphSixTwoIsoSixFour s).1 = s.1ᶜ := rfl

/-- Underlying finset of `johnsonGraphSixTwoIsoSixFour.symm t` is the complement `t.1ᶜ`. -/
@[simp, grind =]
theorem johnsonGraphSixTwoIsoSixFour_symm_apply_val (t : {t : Finset (Fin 6) // t.card = 4}) :
    (johnsonGraphSixTwoIsoSixFour.symm t).1 = t.1ᶜ := rfl

/-- The Johnson graph `johnsonGraph (Fin 6) 4` has exact index of instability `28`. -/
theorem instabilityIndex_johnsonGraph_six_four :
    instabilityIndex (johnsonGraph (Fin 6) 4) = 28 := by
  rw [← Iso.instabilityIndex_eq johnsonGraphSixTwoIsoSixFour,
    instabilityIndex_johnsonGraph_six_two]

/-- The Johnson graph `johnsonGraph (Fin 6) 4` is non-trivially unstable. -/
theorem isGraphNontriviallyUnstable_johnsonGraph_six_four :
    (johnsonGraph (Fin 6) 4).IsGraphNontriviallyUnstable :=
  johnsonGraphSixTwoIsoSixFour.isGraphNontriviallyUnstable_iff.mp
    isGraphNontriviallyUnstable_johnsonGraph_six_two

end JohnsonSixTwo

/-! ### 3. Antipodal Complementation Dichotomy on `J(6, 3)` and Exact Index `2` -/

section JohnsonSixThree

private abbrev V63 := {s : Finset (Fin 6) // s.card = 3}

private def complPerm63 : Equiv.Perm V63 where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
  invFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv s := Subtype.ext (compl_compl s.1)

private lemma complPerm63_val (s : V63) : (complPerm63 s).1 = s.1ᶜ := rfl

private lemma complPerm63_mul_self : complPerm63 * complPerm63 = 1 :=
  Equiv.ext fun s ↦ Subtype.ext (compl_compl s.1)

private lemma complPerm63_inv : complPerm63⁻¹ = complPerm63 := rfl

private lemma complPerm63_ne_self (s : V63) : complPerm63 s ≠ s := by
  intro heq
  have h1 := congrArg Subtype.val heq
  have hemp : s.1 ∩ s.1ᶜ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right
  change s.1ᶜ = s.1 at h1
  rw [h1, Finset.inter_self] at hemp
  have hc := s.2; rw [hemp, Finset.card_empty] at hc; omega

private lemma card_inter_complPerm63_add (u v : V63) :
    (u.1 ∩ (complPerm63 v).1).card + (u.1 ∩ v.1).card = 3 := by
  rw [complPerm63_val, ← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter, u.2]

private lemma everyEdgeInTriangle_johnsonSixThree :
    EveryEdgeInTriangle (johnsonGraph (Fin 6) 3) := by
  intro u v huv
  have hint : (u.1 ∩ v.1).card = 2 := by
    have h := (johnsonGraph_adj 3 u v).mp huv; omega
  have hunion : (u.1 ∪ v.1).card = 4 := by
    have h := Finset.card_union_add_card_inter u.1 v.1
    rw [u.2, v.2, hint] at h; omega
  have hcompl : ((u.1 ∪ v.1)ᶜ).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hunion]
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [hcompl]; decide)
  have hdu : d ∉ u.1 := fun h ↦ (Finset.mem_compl.mp hd) (Finset.mem_union_left _ h)
  have hdv : d ∉ v.1 := fun h ↦ (Finset.mem_compl.mp hd) (Finset.mem_union_right _ h)
  have hd_ni : d ∉ u.1 ∩ v.1 := fun h ↦ hdu (Finset.mem_inter.mp h).1
  let w : V63 := ⟨insert d (u.1 ∩ v.1), by rw [Finset.card_insert_of_notMem hd_ni, hint]⟩
  refine ⟨w, ?_, ?_⟩
  · rw [johnsonGraph_adj]
    have hwu : u.1 ∩ w.1 = u.1 ∩ v.1 := by
      ext x
      simp only [w, Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨hxu, rfl | h⟩; exacts [(hdu hxu).elim, h],
        fun h ↦ ⟨h.1, Or.inr h⟩⟩
    rw [hwu, hint]
  · rw [johnsonGraph_adj]
    have hwv : v.1 ∩ w.1 = u.1 ∩ v.1 := by
      ext x
      simp only [w, Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨hxv, rfl | h⟩; exacts [(hdv hxv).elim, h],
        fun h ↦ ⟨h.2, Or.inr h⟩⟩
    rw [hwv, hint]

private lemma pairAut_pointwise_dichotomy {h₁ h₂ : Equiv.Perm V63}
    (hh : (johnsonGraph (Fin 6) 3).IsDoubleCoverPairAut h₁ h₂) (u : V63) :
    h₂ u = h₁ u ∨ h₂ u = complPerm63 (h₁ u) := by
  have hle : ((h₁ u).1 ∩ (h₂ u).1).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (h₁ u).2
  interval_cases hk : ((h₁ u).1 ∩ (h₂ u).1).card
  · right
    have hc : ((h₁ u).1 ∩ (complPerm63 (h₂ u)).1).card = 3 := by
      have hsum := card_inter_complPerm63_add (h₁ u) (h₂ u); omega
    have h1 : (h₁ u).1 ∩ (complPerm63 (h₂ u)).1 = (h₁ u).1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc, (h₁ u).2])
    have h2 : (h₁ u).1 ∩ (complPerm63 (h₂ u)).1 = (complPerm63 (h₂ u)).1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc, (complPerm63 (h₂ u)).2])
    have heq : h₁ u = complPerm63 (h₂ u) := Subtype.ext (h1.symm.trans h2)
    exact Subtype.ext (by rw [heq, complPerm63_val, complPerm63_val, compl_compl])
  · exfalso
    have hadj_c : (johnsonGraph (Fin 6) 3).Adj (complPerm63 (h₁ u)) (h₂ u) := by
      rw [johnsonGraph_adj, Finset.inter_comm]
      have hsum := card_inter_complPerm63_add (h₂ u) (h₁ u)
      rw [Finset.inter_comm (h₂ u).1 (h₁ u).1, hk] at hsum
      omega
    let x : V63 := h₁.symm (complPerm63 (h₁ u))
    have hx_adj : (johnsonGraph (Fin 6) 3).Adj x u := by
      refine (hh x u).mp ?_
      simpa [x] using hadj_c
    obtain ⟨z, huz, hxz⟩ := everyEdgeInTriangle_johnsonSixThree hx_adj.symm
    have hz1 : ((h₁ u).1 ∩ (h₂ z).1).card = 2 := by
      have h := (johnsonGraph_adj 3 (h₁ u) (h₂ z)).mp ((hh u z).mpr huz); omega
    have hz2 : ((complPerm63 (h₁ u)).1 ∩ (h₂ z).1).card = 2 := by
      have h : (johnsonGraph (Fin 6) 3).Adj (h₁ x) (h₂ z) := (hh x z).mpr hxz
      simpa [x, johnsonGraph_adj] using h
    have hsum := card_inter_complPerm63_add (h₂ z) (h₁ u)
    rw [Finset.inter_comm (h₂ z).1, Finset.inter_comm (h₂ z).1, hz1, hz2] at hsum
    omega
  · exfalso
    have hadj : (johnsonGraph (Fin 6) 3).Adj (h₁ u) (h₂ u) := by
      rw [johnsonGraph_adj]; omega
    exact (johnsonGraph (Fin 6) 3).irrefl ((hh u u).mp hadj)
  · left
    have h1 : (h₁ u).1 ∩ (h₂ u).1 = (h₁ u).1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hk, (h₁ u).2])
    have h2 : (h₁ u).1 ∩ (h₂ u).1 = (h₂ u).1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hk, (h₂ u).2])
    exact Subtype.ext (h2.symm.trans h1)

private lemma pairAut_global_dichotomy {h₁ h₂ : Equiv.Perm V63}
    (hh : (johnsonGraph (Fin 6) 3).IsDoubleCoverPairAut h₁ h₂) :
    h₂ = h₁ ∨ h₂ = complPerm63 * h₁ := by
  have hstep : ∀ {u v : V63}, (johnsonGraph (Fin 6) 3).Adj u v →
      (h₂ u = h₁ u ↔ h₂ v = h₁ v) := by
    have hdir : ∀ {a b : V63}, (johnsonGraph (Fin 6) 3).Adj a b → h₂ a = h₁ a → h₂ b = h₁ b :=
      fun {a b} hab ha ↦ by
        rcases pairAut_pointwise_dichotomy hh b with hb | hb
        · exact hb
        · exfalso
          have h1 : ((h₁ a).1 ∩ (complPerm63 (h₁ b)).1).card = 2 := by
            have h := (johnsonGraph_adj 3 (h₁ a) (h₂ b)).mp ((hh a b).mpr hab)
            rw [hb] at h; omega
          have h2 : ((h₁ a).1 ∩ (h₁ b).1).card = 2 := by
            have h := (johnsonGraph_adj 3 (h₁ b) (h₂ a)).mp ((hh b a).mpr hab.symm)
            rw [ha, Finset.inter_comm] at h; omega
          have hsum := card_inter_complPerm63_add (h₁ a) (h₁ b)
          omega
    exact fun {_ _} huv ↦ ⟨hdir huv, hdir huv.symm⟩
  have hwalk : ∀ {u v : V63} (w : (johnsonGraph (Fin 6) 3).Walk u v),
      h₂ u = h₁ u ↔ h₂ v = h₁ v := fun w ↦ by
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hconn : (johnsonGraph (Fin 6) 3).Connected := connected_johnsonGraph (by decide)
  let u₀ : V63 := ⟨{0, 1, 2}, by decide⟩
  rcases pairAut_pointwise_dichotomy hh u₀ with hu₀ | hu₀
  · left
    refine Equiv.ext fun v ↦ ?_
    obtain ⟨w⟩ := hconn.preconnected u₀ v
    exact (hwalk w).mp hu₀
  · right
    refine Equiv.ext fun v ↦ ?_
    obtain ⟨w⟩ := hconn.preconnected u₀ v
    rcases pairAut_pointwise_dichotomy hh v with hv | hv
    · exfalso
      have heq : h₂ u₀ = h₁ u₀ := (hwalk w).mpr hv
      exact complPerm63_ne_self (h₁ u₀) (hu₀.symm.trans heq)
    · exact hv

private abbrev Model63 := Bool ⊕ (Bool × ZMod 3 × ZMod 3)

private def partA : Finset (Fin 6) := {0, 1, 2}
private def partB : Finset (Fin 6) := {3, 4, 5}

private def embA (i : ZMod 3) : Fin 6 := ⟨i.val, by have := i.val_lt; omega⟩
private def embB (j : ZMod 3) : Fin 6 := ⟨j.val + 3, by have := j.val_lt; omega⟩

private def toV63 : Model63 → V63
  | .inl false => ⟨partA, by decide⟩
  | .inl true => ⟨partB, by decide⟩
  | .inr (false, i, j) => ⟨insert (embB j) (partA.erase (embA i)), by revert i j; decide⟩
  | .inr (true, i, j) => ⟨insert (embA i) (partB.erase (embB j)), by revert i j; decide⟩

private lemma toV63_injective : Function.Injective toV63 := by
  rintro (b₁ | ⟨b₁, i₁, j₁⟩) (b₂ | ⟨b₂, i₂, j₂⟩)
  · revert b₁ b₂; decide
  · cases b₁ <;> cases b₂ <;> (revert i₂ j₂; decide)
  · cases b₁ <;> cases b₂ <;> (revert i₁ j₁; decide)
  · cases b₁ <;> cases b₂ <;> (revert i₁ j₁ i₂ j₂; decide)

private noncomputable def equivModel63 : Model63 ≃ V63 :=
  Equiv.ofBijective toV63 <| (Fintype.bijective_iff_injective_and_card toV63).mpr
    ⟨toV63_injective, by rw [card_finset_card_eq 3]; decide⟩

private def complModel : Equiv.Perm Model63 where
  toFun
    | .inl b => .inl (!b)
    | .inr (b, i, j) => .inr (!b, i, j)
  invFun
    | .inl b => .inl (!b)
    | .inr (b, i, j) => .inr (!b, i, j)
  left_inv := by rintro (b | ⟨b, i, j⟩) <;> simp
  right_inv := by rintro (b | ⟨b, i, j⟩) <;> simp

private lemma toV63_complModel (m : Model63) :
    toV63 (complModel m) = complPerm63 (toV63 m) := by
  revert m; decide

private def sqNorm3 (p q : ZMod 3 × ZMod 3) : ZMod 3 :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private def modelAdj : Model63 → Model63 → Bool
  | .inl _, .inl _ => false
  | .inl b₁, .inr (b₂, _, _) => b₁ == b₂
  | .inr (b₁, _, _), .inl b₂ => b₁ == b₂
  | .inr (b₁, i₁, j₁), .inr (b₂, i₂, j₂) =>
      if b₁ == b₂ then decide (sqNorm3 (i₁, j₁) (i₂, j₂) = 1)
      else decide (sqNorm3 (i₁, j₁) (i₂, j₂) = 2)

private lemma union_inter_partAB {a₁ a₂ b₁ b₂ : Finset (Fin 6)}
    (ha₁ : a₁ ⊆ partA) (ha₂ : a₂ ⊆ partA) (hb₁ : b₁ ⊆ partB) (hb₂ : b₂ ⊆ partB) :
    ((a₁ ∪ b₁) ∩ (a₂ ∪ b₂)).card = (a₁ ∩ a₂).card + (b₁ ∩ b₂).card := by
  have hdisjAB : Disjoint partA partB := by decide
  have heq : (a₁ ∪ b₁) ∩ (a₂ ∪ b₂) = (a₁ ∩ a₂) ∪ (b₁ ∩ b₂) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨by rintro ⟨hx1 | hx1, hx2 | hx2⟩
              · exact Or.inl ⟨hx1, hx2⟩
              · exact (Finset.disjoint_left.mp hdisjAB (ha₁ hx1) (hb₂ hx2)).elim
              · exact (Finset.disjoint_left.mp hdisjAB (ha₂ hx2) (hb₁ hx1)).elim
              · exact Or.inr ⟨hx1, hx2⟩,
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
         · exact ⟨Or.inl h1, Or.inl h2⟩
         · exact ⟨Or.inr h1, Or.inr h2⟩⟩
  have hdisj : Disjoint (a₁ ∩ a₂) (b₁ ∩ b₂) :=
    hdisjAB.mono (Finset.inter_subset_left.trans ha₁) (Finset.inter_subset_left.trans hb₁)
  rw [heq, Finset.card_union_of_disjoint hdisj]

private lemma adj_toV63_iff (m₁ m₂ : Model63) :
    (johnsonGraph (Fin 6) 3).Adj (toV63 m₁) (toV63 m₂) ↔ modelAdj m₁ m₂ = true := by
  have hsubA_er : ∀ i : ZMod 3, partA.erase (embA i) ⊆ partA := fun _ ↦ Finset.erase_subset _ _
  have hsubB_er : ∀ j : ZMod 3, partB.erase (embB j) ⊆ partB := fun _ ↦ Finset.erase_subset _ _
  have hsubA_sg : ∀ i : ZMod 3, ({embA i} : Finset (Fin 6)) ⊆ partA := by decide
  have hsubB_sg : ∀ j : ZMod 3, ({embB j} : Finset (Fin 6)) ⊆ partB := by decide
  have hAer_Aer : ∀ i₁ i₂ : ZMod 3,
      (partA.erase (embA i₁) ∩ partA.erase (embA i₂)).card = if i₁ = i₂ then 2 else 1 := by decide
  have hBer_Ber : ∀ j₁ j₂ : ZMod 3,
      (partB.erase (embB j₁) ∩ partB.erase (embB j₂)).card = if j₁ = j₂ then 2 else 1 := by decide
  have hAsg_Asg : ∀ i₁ i₂ : ZMod 3,
      (({embA i₁} : Finset (Fin 6)) ∩ {embA i₂}).card = if i₁ = i₂ then 1 else 0 := by decide
  have hBsg_Bsg : ∀ j₁ j₂ : ZMod 3,
      (({embB j₁} : Finset (Fin 6)) ∩ {embB j₂}).card = if j₁ = j₂ then 1 else 0 := by decide
  have hAer_Asg : ∀ i₁ i₂ : ZMod 3,
      (partA.erase (embA i₁) ∩ {embA i₂}).card = if i₁ = i₂ then 0 else 1 := by decide
  have hBer_Bsg : ∀ j₁ j₂ : ZMod 3,
      (partB.erase (embB j₁) ∩ {embB j₂}).card = if j₁ = j₂ then 0 else 1 := by decide
  have hsq1 : ∀ i₁ j₁ i₂ j₂ : ZMod 3,
      ((if i₁ = i₂ then 2 else 1) + (if j₁ = j₂ then 1 else 0) + 1 = 3) ↔
        sqNorm3 (i₁, j₁) (i₂, j₂) = 1 := by decide
  have hsq2 : ∀ i₁ j₁ i₂ j₂ : ZMod 3,
      ((if i₁ = i₂ then 0 else 1) + (if j₁ = j₂ then 0 else 1) + 1 = 3) ↔
        sqNorm3 (i₁, j₁) (i₂, j₂) = 2 := by decide
  rw [johnsonGraph_adj]
  rcases m₁ with b₁ | ⟨b₁, i₁, j₁⟩ <;> rcases m₂ with b₂ | ⟨b₂, i₂, j₂⟩
  · revert b₁ b₂; decide
  · revert b₁ b₂ i₂ j₂; decide
  · revert b₁ i₁ j₁ b₂; decide
  · cases b₁ <;> cases b₂
    · change (insert (embB j₁) (partA.erase (embA i₁)) ∩
          insert (embB j₂) (partA.erase (embA i₂))).card + 1 = 3 ↔
        decide (sqNorm3 (i₁, j₁) (i₂, j₂) = 1) = true
      have hu1 : insert (embB j₁) (partA.erase (embA i₁)) =
          partA.erase (embA i₁) ∪ {embB j₁} := by ext x; simp [or_comm]
      have hu2 : insert (embB j₂) (partA.erase (embA i₂)) =
          partA.erase (embA i₂) ∪ {embB j₂} := by ext x; simp [or_comm]
      rw [hu1, hu2, union_inter_partAB (hsubA_er i₁) (hsubA_er i₂) (hsubB_sg j₁) (hsubB_sg j₂),
        hAer_Aer, hBsg_Bsg, decide_eq_true_eq]
      exact hsq1 i₁ j₁ i₂ j₂
    · change (insert (embB j₁) (partA.erase (embA i₁)) ∩
          insert (embA i₂) (partB.erase (embB j₂))).card + 1 = 3 ↔
        decide (sqNorm3 (i₁, j₁) (i₂, j₂) = 2) = true
      have hu1 : insert (embB j₁) (partA.erase (embA i₁)) =
          partA.erase (embA i₁) ∪ {embB j₁} := by ext x; simp [or_comm]
      have hu2 : insert (embA i₂) (partB.erase (embB j₂)) =
          {embA i₂} ∪ partB.erase (embB j₂) := by ext x; simp
      rw [hu1, hu2, union_inter_partAB (hsubA_er i₁) (hsubA_sg i₂) (hsubB_sg j₁) (hsubB_er j₂),
        hAer_Asg, Finset.inter_comm {embB j₁}, hBer_Bsg, decide_eq_true_eq]
      simp only [eq_comm (a := j₂)]
      exact hsq2 i₁ j₁ i₂ j₂
    · change (insert (embA i₁) (partB.erase (embB j₁)) ∩
          insert (embB j₂) (partA.erase (embA i₂))).card + 1 = 3 ↔
        decide (sqNorm3 (i₁, j₁) (i₂, j₂) = 2) = true
      have hu1 : insert (embA i₁) (partB.erase (embB j₁)) =
          {embA i₁} ∪ partB.erase (embB j₁) := by ext x; simp
      have hu2 : insert (embB j₂) (partA.erase (embA i₂)) =
          partA.erase (embA i₂) ∪ {embB j₂} := by ext x; simp [or_comm]
      rw [hu1, hu2, union_inter_partAB (hsubA_sg i₁) (hsubA_er i₂) (hsubB_er j₁) (hsubB_sg j₂),
        Finset.inter_comm {embA i₁}, hAer_Asg, hBer_Bsg, decide_eq_true_eq]
      simp only [eq_comm (a := i₂)]
      exact hsq2 i₁ j₁ i₂ j₂
    · change (insert (embA i₁) (partB.erase (embB j₁)) ∩
          insert (embA i₂) (partB.erase (embB j₂))).card + 1 = 3 ↔
        decide (sqNorm3 (i₁, j₁) (i₂, j₂) = 1) = true
      have hu1 : insert (embA i₁) (partB.erase (embB j₁)) =
          {embA i₁} ∪ partB.erase (embB j₁) := by ext x; simp
      have hu2 : insert (embA i₂) (partB.erase (embB j₂)) =
          {embA i₂} ∪ partB.erase (embB j₂) := by ext x; simp
      rw [hu1, hu2, union_inter_partAB (hsubA_sg i₁) (hsubA_sg i₂) (hsubB_er j₁) (hsubB_er j₂),
        hAsg_Asg, hBer_Ber, decide_eq_true_eq]
      convert hsq1 j₁ i₁ j₂ i₂ using 2
      · omega
      · simp only [sqNorm3]; ring

private def rot3Equiv : (ZMod 3 × ZMod 3) ≃ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := (2 * (q.1 + q.2), 2 * (q.1 - q.2))
  left_inv := by decide
  right_inv := by decide

private lemma sqNorm3_rot3Equiv (p q : ZMod 3 × ZMod 3) :
    sqNorm3 (rot3Equiv p) (rot3Equiv q) = 2 * sqNorm3 p q := by
  simp only [sqNorm3, rot3Equiv, Equiv.coe_fn_mk]
  ring

private def antiModel1 : Equiv.Perm Model63 where
  toFun
    | .inl b => .inl b
    | .inr (b, i, j) => .inr (!b, (rot3Equiv (i, j)).1, (rot3Equiv (i, j)).2)
  invFun
    | .inl b => .inl b
    | .inr (b, x, y) => .inr (!b, (rot3Equiv.symm (x, y)).1, (rot3Equiv.symm (x, y)).2)
  left_inv := by rintro (b | ⟨b, i, j⟩) <;> simp
  right_inv := by rintro (b | ⟨b, x, y⟩) <;> simp

private lemma modelAdj_antiModel (m₁ m₂ : Model63) :
    modelAdj (antiModel1 m₁) (complModel (antiModel1 m₂)) = modelAdj m₁ m₂ := by
  have h2_1 : ∀ s : ZMod 3, decide (2 * s = 1) = decide (s = 2) := by decide
  have h2_2 : ∀ s : ZMod 3, decide (2 * s = 2) = decide (s = 1) := by decide
  rcases m₁ with b₁ | ⟨b₁, i₁, j₁⟩ <;> rcases m₂ with b₂ | ⟨b₂, i₂, j₂⟩
  · rfl
  · cases b₁ <;> cases b₂ <;> rfl
  · cases b₁ <;> cases b₂ <;> rfl
  · simp only [antiModel1, complModel, Equiv.coe_fn_mk, Bool.not_not, modelAdj, Prod.mk.eta,
      sqNorm3_rot3Equiv, h2_1, h2_2]
    cases b₁ <;> cases b₂ <;> rfl

private noncomputable def antiPerm63 : Equiv.Perm V63 :=
  equivModel63.permCongr antiModel1

private lemma isDoubleCoverPairAut_antiPerm63 :
    (johnsonGraph (Fin 6) 3).IsDoubleCoverPairAut antiPerm63 (complPerm63 * antiPerm63) := by
  intro u v
  have h1 : antiPerm63 u = toV63 (antiModel1 (equivModel63.symm u)) := rfl
  have h2 : (complPerm63 * antiPerm63) v =
      toV63 (complModel (antiModel1 (equivModel63.symm v))) := by
    change complPerm63 (toV63 (antiModel1 (equivModel63.symm v))) = _
    rw [toV63_complModel]
  have hu : u = toV63 (equivModel63.symm u) := (equivModel63.apply_symm_apply u).symm
  have hv : v = toV63 (equivModel63.symm v) := (equivModel63.apply_symm_apply v).symm
  rw [h1, h2, adj_toV63_iff, modelAdj_antiModel, ← adj_toV63_iff, ← hu, ← hv]

private lemma connected_johnsonSixThree : (johnsonGraph (Fin 6) 3).Connected :=
  connected_johnsonGraph (by decide)

private lemma not_isBipartite_johnsonSixThree : ¬ (johnsonGraph (Fin 6) 3).IsBipartite :=
  everyEdgeInTriangle_johnsonSixThree.not_isBipartite_of_adj
    (u := ⟨{0, 1, 2}, by decide⟩) (v := ⟨{0, 1, 3}, by decide⟩) (by decide)

private lemma isTwinFree_johnsonSixThree : (johnsonGraph (Fin 6) 3).IsTwinFree := by
  rw [isTwinFree_iff]
  intro u v hN
  by_contra hne
  by_cases hadj : (johnsonGraph (Fin 6) 3).Adj u v
  · exact not_adj_of_neighborSet_eq hN hadj
  · have hint_le : (u.1 ∩ v.1).card ≤ 1 := by
      have hle : (u.1 ∩ v.1).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
      have hne2 : (u.1 ∩ v.1).card + 1 ≠ 3 := mt (johnsonGraph_adj 3 u v).mpr hadj
      have hne3 : (u.1 ∩ v.1).card ≠ 3 := fun h3 ↦ hne <| Subtype.ext <|
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, u.2])).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, v.2]))
      omega
    have hsdiff_u : 1 < (u.1 \ v.1).card := by
      have h := Finset.card_sdiff_add_card_inter u.1 v.1
      rw [u.2] at h; omega
    have hsdiff_v : 0 < (v.1 \ u.1).card := by
      have h := Finset.card_sdiff_add_card_inter v.1 u.1
      rw [v.2, Finset.inter_comm] at h; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hsdiff_u
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hsdiff_v
    have ha₁u : a₁ ∈ u.1 := (Finset.mem_sdiff.mp ha₁).1
    have ha₁nv : a₁ ∉ v.1 := (Finset.mem_sdiff.mp ha₁).2
    have ha₂u : a₂ ∈ u.1 := (Finset.mem_sdiff.mp ha₂).1
    have ha₂nv : a₂ ∉ v.1 := (Finset.mem_sdiff.mp ha₂).2
    have hbv : b ∈ v.1 := (Finset.mem_sdiff.mp hb).1
    have hbnu : b ∉ u.1 := (Finset.mem_sdiff.mp hb).2
    have ha₁b : a₁ ≠ b := fun h ↦ hbnu (h ▸ ha₁u)
    have ha₂b : a₂ ≠ b := fun h ↦ hbnu (h ▸ ha₂u)
    let w : V63 := ⟨{a₁, a₂, b}, by
      rw [Finset.card_insert_of_notMem (by simp [ha12, ha₁b]), Finset.card_pair ha₂b]⟩
    have huw : (johnsonGraph (Fin 6) 3).Adj u w := by
      rw [johnsonGraph_adj]
      have heq : u.1 ∩ w.1 = {a₁, a₂} := by
        ext z
        simp only [w, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨hzu, rfl | rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl, (hbnu hzu).elim],
          by rintro (rfl | rfl); exacts [⟨ha₁u, Or.inl rfl⟩, ⟨ha₂u, Or.inr (Or.inl rfl)⟩]⟩
      rw [heq, Finset.card_pair ha12]
    have hvw : (johnsonGraph (Fin 6) 3).Adj v w := (Set.ext_iff.mp hN w).mp huw
    have hvw_eq : v.1 ∩ w.1 = {b} := by
      ext z
      simp only [w, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨hzv, rfl | rfl | rfl⟩
                exacts [(ha₁nv hzv).elim, (ha₂nv hzv).elim, rfl],
        by rintro rfl; exact ⟨hbv, Or.inr (Or.inr rfl)⟩⟩
    have hc := (johnsonGraph_adj 3 v w).mp hvw
    rw [hvw_eq, Finset.card_singleton] at hc
    omega

/-- The Johnson graph `johnsonGraph (Fin 6) 3` has exact index of instability `2`. -/
theorem instabilityIndex_johnsonGraph_six_three :
    instabilityIndex (johnsonGraph (Fin 6) 3) = 2 := by
  let diagSub : Subgroup (pairAutSubgroup (johnsonGraph (Fin 6) 3)) :=
    { carrier := {p | p.1.1 = p.1.2}
      one_mem' := rfl
      mul_mem' := fun {p q} (hp : p.1.1 = p.1.2) (hq : q.1.1 = q.1.2) ↦ by
        change p.1.1 * q.1.1 = p.1.2 * q.1.2
        rw [hp, hq]
      inv_mem' := fun {p} (hp : p.1.1 = p.1.2) ↦ by
        change p.1.1⁻¹ = p.1.2⁻¹
        rw [hp] }
  let diagEquiv : diagSub ≃ (johnsonGraph (Fin 6) 3 ≃g johnsonGraph (Fin 6) 3) :=
    { toFun := fun p ↦ ⟨p.1.1.1, fun {u v} ↦ by
        have hp : p.1.1.1 = p.1.1.2 := p.2
        simpa [← hp] using p.1.2 u v⟩
      invFun := fun ψ ↦ ⟨⟨(ψ.toEquiv, ψ.toEquiv), isDoubleCoverPairAut_of_iso ψ⟩, rfl⟩
      left_inv := fun p ↦ Subtype.ext <| Subtype.ext <| Prod.ext rfl p.2
      right_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl }
  have hcard_diag : Nat.card diagSub =
      Nat.card (johnsonGraph (Fin 6) 3 ≃g johnsonGraph (Fin 6) 3) :=
    Nat.card_congr diagEquiv
  let a₀ : pairAutSubgroup (johnsonGraph (Fin 6) 3) :=
    ⟨(antiPerm63⁻¹, (complPerm63 * antiPerm63)⁻¹), isDoubleCoverPairAut_antiPerm63.inv⟩
  have hind2 : diagSub.index = 2 := by
    rw [Subgroup.index_eq_two_iff_exists_notMem_and']
    refine ⟨a₀, fun ha₀ ↦ ?_, fun b ↦ ?_⟩
    · change antiPerm63⁻¹ = (complPerm63 * antiPerm63)⁻¹ at ha₀
      have hinv := inv_inj.mp ha₀
      have hc1 : complPerm63 = 1 := mul_right_cancel (hinv.symm.trans (one_mul _).symm)
      exact complPerm63_ne_self ⟨{0, 1, 2}, by decide⟩ (DFunLike.congr_fun hc1 _)
    · rcases pairAut_global_dichotomy b.2 with hb | hb
      · exact Or.inr hb.symm
      · left
        change antiPerm63⁻¹ * b.1.1 = (complPerm63 * antiPerm63)⁻¹ * b.1.2
        rw [hb, mul_inv_rev, complPerm63_inv, mul_assoc, ← mul_assoc complPerm63,
          complPerm63_mul_self, one_mul]
  have hlag := diagSub.index_mul_card
  rw [hind2, hcard_diag] at hlag
  have hmul := instabilityIndex_mul_card_aut connected_johnsonSixThree
    not_isBipartite_johnsonSixThree
  rw [← hlag] at hmul
  have : Finite (johnsonGraph (Fin 6) 3 ≃g johnsonGraph (Fin 6) 3) :=
    Finite.of_injective (fun φ ↦ φ.toEquiv) RelIso.toEquiv_injective
  exact Nat.mul_right_cancel Nat.card_pos hmul

/-- The Johnson graph `johnsonGraph (Fin 6) 3` is non-trivially unstable. -/
theorem isGraphNontriviallyUnstable_johnsonGraph_six_three :
    (johnsonGraph (Fin 6) 3).IsGraphNontriviallyUnstable := by
  rw [isGraphNontriviallyUnstable_iff, isStable_iff_instabilityIndex_eq_one,
    instabilityIndex_johnsonGraph_six_three]
  exact ⟨by decide, connected_johnsonSixThree, isTwinFree_johnsonSixThree,
    not_isBipartite_johnsonSixThree⟩

end JohnsonSixThree

section JohnsonSixTwoWitness

/-- The Johnson graph `johnsonGraph (Fin 6) 2` satisfies `IsSRGWith 15 8 4 4`. -/
theorem isSRGWith_johnsonGraph_fin_six_two :
    (johnsonGraph (Fin 6) 2).IsSRGWith 15 8 4 4 where
  card := by rw [card_finset_card_eq, Fintype.card_fin]; decide
  regular s := by rw [degree_johnsonGraph, Fintype.card_fin]
  of_adj _ _ hadj := by
    rw [Set.fintypeCard_eq_ncard, ncard_commonNeighbors_johnsonGraph_fin_of_adj hadj]
  of_not_adj u v hne hnadj := by
    rw [Set.fintypeCard_eq_ncard]
    have hconn := connected_johnsonGraph_fin (n := 6) (k := 2) (by decide)
    have hle2 : (johnsonGraph (Fin 6) 2).dist u v ≤ 2 := by
      rw [dist_johnsonGraph]
      exact Nat.sub_le _ _
    have hne0 : (johnsonGraph (Fin 6) 2).dist u v ≠ 0 :=
      fun h0 ↦ hne (hconn.dist_eq_zero_iff.mp h0)
    have hne1 : (johnsonGraph (Fin 6) 2).dist u v ≠ 1 :=
      fun h1 ↦ hnadj ((johnsonGraph (Fin 6) 2).dist_eq_one_iff_adj.mp h1)
    exact ncard_commonNeighbors_johnsonGraph_fin_of_dist_two (by omega)

/-- The Johnson graph `johnsonGraph (Fin 6) 2` is a `(15, 8, 4, 4)`-strongly regular graph
(connected of diameter `2`). -/
theorem isStronglyRegularGraph_johnsonGraph_fin_six_two :
    IsStronglyRegularGraph (johnsonGraph (Fin 6) 2) 15 8 4 4 :=
  isStronglyRegularGraph_of_isSRGWith isSRGWith_johnsonGraph_fin_six_two (by decide) (by decide)

/-- Joint intended-domain non-vacuity witness for Proposition 4.3: the
Johnson graph `johnsonGraph (Fin 6) 2` is `(15, 8, 4, 4)`-strongly regular and non-trivially
unstable (with `λ = μ = 4 > 0`). -/
theorem johnsonGraph_fin_six_two_srg_witness :
    IsStronglyRegularGraph (johnsonGraph (Fin 6) 2) 15 8 4 4 ∧
      (johnsonGraph (Fin 6) 2).IsGraphNontriviallyUnstable :=
  ⟨isStronglyRegularGraph_johnsonGraph_fin_six_two,
    isGraphNontriviallyUnstable_johnsonGraph_six_two⟩

end JohnsonSixTwoWitness

end Papers.arxiv_2210_15249
