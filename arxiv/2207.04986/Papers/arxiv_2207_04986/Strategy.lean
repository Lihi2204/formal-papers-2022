module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04986.OrderConstruction
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Duplicator Strategy, Remark `note:y`, and Proposition `prop:fotwoeq` (`arXiv:2207.04986`)

This module formalizes Section 4 (`sec:EFproof`, including Remark `note:y` and Proposition
`prop:fotwoeq`) and the counting-game equivalence of Section 5 (`sec:counting`) of Julien Grange,
*"Order-Invariance in the Two-Variable Fragment of First-Order Logic"* (`arXiv:2207.04986`).
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality Cslib.Logic.FO.FiniteVariable

universe u v w w'

/-! ### Round invariants `(S_r)`, `(E_r)`, `(T_r)` and Remark `note:y` -/

/-- The three game invariants `(S_r)`, `(E_r)`, `(T_r)` (`main.tex:896-900`) maintained by
Duplicator with `r` rounds remaining. -/
structure GameInvariant {L : Language.{u, v}} [Finite L.Constants] [Finite (Σ l, L.Relations l)]
    {d k μ : ℕ} {A₀ : FinStruct.{u, v, w} L} {hA₀ : HasDegreeLe d A₀}
    {A₁ : FinStruct.{u, v, w'} L} {hA₁ : HasDegreeLe d A₁}
    (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (r : ℕ)
    (p₀ : Fin 2 → A₀.carrier) (p₁ : Fin 2 → A₁.carrier) : Prop where
  /-- `(S_r)` left-to-right: any pebble in `S₀^r` is matched by `φ₀`. -/
  seg₀ : ∀ i : Fin 2, p₀ i ∈ C.seg₀ r → p₁ i = C.phi₀ (p₀ i)
  /-- `(S_r)` right-to-left: any pebble in `S₁^r` is matched by `φ₁`. -/
  seg₁ : ∀ i : Fin 2, p₁ i ∈ C.seg₁ r → p₀ i = C.phi₁ (p₁ i)
  /-- `(E_r)`: corresponding pebbles share the same `r`-environment type. -/
  env : ∀ i : Fin 2, OrderedEnvEquiv L r C.lo₀ C.lo₁ (p₀ i) (p₁ i)
  /-- `(T_r)`: `(p₀ 0, p₀ 1)` and `(p₁ 0, p₁ 1)` have the same atomic `(withOrder L)`-type. -/
  tp : @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
    (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 p₀ p₁

private theorem constPartialIso_swap {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {a : Fin 2 → M} {b : Fin 2 → N}
    (h : ConstPartialIso L a b) :
    ConstPartialIso L ![a 1, a 0] ![b 1, b 0] := by
  let sw : VarOrConst L 2 → VarOrConst L 2
    | .inl ⟨0, _⟩ => .inl 1
    | .inl ⟨1, _⟩ => .inl 0
    | .inr c => .inr c
  have hevM : ∀ u : VarOrConst L 2, evalVarOrConst ![a 1, a 0] u = evalVarOrConst a (sw u) := by
    intro u
    cases u with
    | inl i =>
      match i with
      | ⟨0, _⟩ => simp [sw]
      | ⟨1, _⟩ => simp [sw]
    | inr c => simp [sw]
  have hevN : ∀ u : VarOrConst L 2, evalVarOrConst ![b 1, b 0] u = evalVarOrConst b (sw u) := by
    intro u
    cases u with
    | inl i =>
      match i with
      | ⟨0, _⟩ => simp [sw]
      | ⟨1, _⟩ => simp [sw]
    | inr c => simp [sw]
  refine ⟨fun u₁ u₂ => ?_, fun R f => ?_⟩
  · rw [hevM u₁, hevM u₂, hevN u₁, hevN u₂]
    exact h.eq_iff (sw u₁) (sw u₂)
  · have hA : evalVarOrConst ![a 1, a 0] ∘ f = evalVarOrConst a ∘ (sw ∘ f) :=
      funext fun j => hevM (f j)
    have hB : evalVarOrConst ![b 1, b 0] ∘ f = evalVarOrConst b ∘ (sw ∘ f) :=
      funext fun j => hevN (f j)
    rw [hA, hB]
    exact h.relMap_iff R (sw ∘ f)

section Strategy

variable {L : Language.{u, v}} [Finite L.Constants] [Finite (Σ l, L.Relations l)]
  {d k μ : ℕ} {A₀ : FinStruct.{u, v, w} L} {hA₀ : HasDegreeLe d A₀}
  {A₁ : FinStruct.{u, v, w'} L} {hA₁ : HasDegreeLe d A₁}

theorem GameInvariant.symm {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁} {r : ℕ}
    {p₀ : Fin 2 → A₀.carrier} {p₁ : Fin 2 → A₁.carrier}
    (H : GameInvariant C r p₀ p₁) : GameInvariant C.symm r p₁ p₀ :=
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  ⟨H.seg₁, H.seg₀, fun i => (H.env i).symm, H.tp.symm⟩

theorem GameInvariant.swap {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁} {r : ℕ}
    {p₀ : Fin 2 → A₀.carrier} {p₁ : Fin 2 → A₁.carrier}
    (H : GameInvariant C r p₀ p₁) :
    GameInvariant C r ![p₀ 1, p₀ 0] ![p₁ 1, p₁ 0] := by
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, constPartialIso_swap H.tp⟩
  · match i with
    | ⟨0, _⟩ => exact H.seg₀ 1
    | ⟨1, _⟩ => exact H.seg₀ 0
  · match i with
    | ⟨0, _⟩ => exact H.seg₁ 1
    | ⟨1, _⟩ => exact H.seg₁ 0
  · match i with
    | ⟨0, _⟩ => exact H.env 1
    | ⟨1, _⟩ => exact H.env 0

/-- Base case (`sec:EFproof`, `main.tex:909-917`): placing both pebbles on the minimal elements
of `(A₀, <_0)` and `(A₁, <_1)` establishes `(S_k)`, `(E_k)`, and `(T_k)`. -/
theorem gameInvariant_init (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (hμ : 1 ≤ μ) :
    ∃ (p₀ : Fin 2 → A₀.carrier) (p₁ : Fin 2 → A₁.carrier), GameInvariant C k p₀ p₁ := by
  obtain ⟨a₀, ha₀_seg, _, _⟩ := C.exists_min_in_seg₀_zero hμ
  have ha₀_k : a₀ ∈ C.seg₀ k := C.seg₀_mono (Nat.zero_le k) ha₀_seg
  have ha₀_ne : C.segIdx₀ a₀ ≠ 2 * k + 2 := C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) ha₀_k
  refine ⟨![a₀, a₀], ![C.phi₀ a₀, C.phi₀ a₀], ?_, ?_, ?_, ?_⟩
  · intro i _; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro i _
    match i with
    | ⟨0, _⟩ => exact (C.phi₁_phi₀ a₀ ha₀_ne).symm
    | ⟨1, _⟩ => exact (C.phi₁_phi₀ a₀ ha₀_ne).symm
  · intro i
    match i with
    | ⟨0, _⟩ =>
      exact orderedEnvEquiv_iff.2 ⟨C.phi₀, C.envIso_phi₀ a₀ (C.mem_seg₀_iff.1 ha₀_k)⟩
    | ⟨1, _⟩ =>
      exact orderedEnvEquiv_iff.2 ⟨C.phi₀, C.envIso_phi₀ a₀ (C.mem_seg₀_iff.1 ha₀_k)⟩
  · exact C.constPartialIso_phi₀ ha₀_ne ha₀_ne

/-- **Remark `note:y` (`main.tex:989-1017`)**: When pebble `y` (index `1`) is left untouched during
round `r + 1 → r`, the `y`-components of `(S_r)` and `(E_r)` persist automatically. -/
theorem note_y_untouched {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁} {r : ℕ}
    {p₀ : Fin 2 → A₀.carrier} {p₁ : Fin 2 → A₁.carrier}
    (H : GameInvariant C (r + 1) p₀ p₁) :
    (p₀ 1 ∈ C.seg₀ r → p₁ 1 = C.phi₀ (p₀ 1)) ∧
    (p₁ 1 ∈ C.seg₁ r → p₀ 1 = C.phi₁ (p₁ 1)) ∧
    OrderedEnvEquiv L r C.lo₀ C.lo₁ (p₀ 1) (p₁ 1) :=
  ⟨fun h => H.seg₀ 1 (C.seg₀_mono (Nat.le_succ r) h),
   fun h => H.seg₁ 1 (C.seg₁_mono (Nat.le_succ r) h),
   (H.env 1).mono (Nat.le_succ r)⟩

private theorem eval_const₀ {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁}
    (p : Fin 2 → A₀.carrier) (c : (withOrder L).Constants) :
    @evalVarOrConst (withOrder L) A₀.carrier (orderedStructure C.lo₀) 2 p (.inr c) =
      Structure.funMap (L := L) (c : L.Constants) Fin.elim0 := by
  let _ := orderedStructure (L := L) C.lo₀
  rw [evalVarOrConst_inr]
  exact orderedStructure_funMap (L := L) C.lo₀ (n := 0) (c : L.Constants) Fin.elim0

private theorem eval_const₁ {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁}
    (p : Fin 2 → A₁.carrier) (c : (withOrder L).Constants) :
    @evalVarOrConst (withOrder L) A₁.carrier (orderedStructure C.lo₁) 2 p (.inr c) =
      Structure.funMap (L := L) (c : L.Constants) Fin.elim0 := by
  let _ := orderedStructure (L := L) C.lo₁
  rw [evalVarOrConst_inr]
  exact orderedStructure_funMap (L := L) C.lo₁ (n := 0) (c : L.Constants) Fin.elim0

/-- Helper: if `x ∉ seg₀ 0` and `c : L.Constants`, then `x` is neither equal nor adjacent to `c`,
and `c <_0 x`. -/
private theorem const_lt_and_far₀ {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁}
    {x : A₀.carrier} (hx : x ∉ C.seg₀ 0) (c : L.Constants) :
    x ≠ Structure.funMap c Fin.elim0 ∧
    1 < (gaifmanGraph L A₀.carrier).edist (Structure.funMap c Fin.elim0) x ∧
    C.lo₀.lt (Structure.funMap c Fin.elim0) x := by
  have hgt : 1 < C.segIdx₀ x := by
    rw [OrderedPairConstruction.mem_seg₀_iff] at hx; omega
  have hc0 := C.const_segIdx₀ c
  refine ⟨fun h => by rw [h, hc0] at hgt; omega, ?_, C.segIdx₀_lt_imp_lt _ _ (by omega)⟩
  by_contra hle
  rw [not_lt, SimpleGraph.edist_le_one_iff_adj_or_eq] at hle
  rcases hle with hadj | heq
  · have := C.adj_rare₀ hc0 hadj; omega
  · rw [← heq, hc0] at hgt; omega

/-- Helper: if `y ∉ seg₁ 0` and `c : L.Constants`, then `y` is neither equal nor adjacent to `c`,
and `c <_1 y`. -/
private theorem const_lt_and_far₁ {C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁}
    {y : A₁.carrier} (hy : y ∉ C.seg₁ 0) (c : L.Constants) :
    y ≠ Structure.funMap c Fin.elim0 ∧
    1 < (gaifmanGraph L A₁.carrier).edist (Structure.funMap c Fin.elim0) y ∧
    C.lo₁.lt (Structure.funMap c Fin.elim0) y :=
  const_lt_and_far₀ (C := C.symm) hy c

/-- Universal atomic-type preservation for non-adjacent pebbles (used in Cases I, III, V; includes
the final observation of Remark `note:y`, `main.tex:997-1005`, extended faithfully to signatures
with constant symbols). -/
theorem constPartialIso_of_nonadj (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁)
    {x₀ y₀ : A₀.carrier} {x₁ y₁ : A₁.carrier}
    (hfar₀ : x₀ ∉ ball L (fun _ : Fin 1 => y₀) 1)
    (hfar₁ : x₁ ∉ ball L (fun _ : Fin 1 => y₁) 1)
    (hxS₀ : x₀ ∈ C.seg₀ 0 → x₁ = C.phi₀ x₀) (hxS₁ : x₁ ∈ C.seg₁ 0 → x₀ = C.phi₁ x₁)
    (hyS₀ : y₀ ∈ C.seg₀ 0 → y₁ = C.phi₀ y₀) (hyS₁ : y₁ ∈ C.seg₁ 0 → y₀ = C.phi₁ y₁)
    (hxE : OrderedEnvEquiv L 0 C.lo₀ C.lo₁ x₀ x₁)
    (hyE : OrderedEnvEquiv L 0 C.lo₀ C.lo₁ y₀ y₁)
    (hlt : C.lo₀.lt x₀ y₀ ↔ C.lo₁.lt x₁ y₁) :
    @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
      (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 ![x₀, y₀] ![x₁, y₁] := by
  classical
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  have hxne_y₀ : x₀ ≠ y₀ := fun h => hfar₀ (h ▸ mem_ball_self _ 1 0)
  have hxne_y₁ : x₁ ≠ y₁ := fun h => hfar₁ (h ▸ mem_ball_self _ 1 0)
  have hxS_iff : x₀ ∈ C.seg₀ 0 ↔ x₁ ∈ C.seg₁ 0 :=
    ⟨fun h => hxS₀ h ▸ C.phi₀_mem_seg₁ (Nat.zero_le _) h,
     fun h => hxS₁ h ▸ C.phi₁_mem_seg₀ (Nat.zero_le _) h⟩
  have hyS_iff : y₀ ∈ C.seg₀ 0 ↔ y₁ ∈ C.seg₁ 0 :=
    ⟨fun h => hyS₀ h ▸ C.phi₀_mem_seg₁ (Nat.zero_le _) h,
     fun h => hyS₁ h ▸ C.phi₁_mem_seg₀ (Nat.zero_le _) h⟩
  have hconst_eq : ∀ (u₀ : A₀.carrier) (u₁ : A₁.carrier),
      (u₀ ∈ C.seg₀ 0 → u₁ = C.phi₀ u₀) → (u₁ ∈ C.seg₁ 0 → u₀ = C.phi₁ u₁) →
      ∀ c : L.Constants,
        (u₀ = Structure.funMap c Fin.elim0 ↔ u₁ = Structure.funMap c Fin.elim0) := by
    intro u₀ u₁ hS0 hS1 c
    constructor
    · intro h
      have hu : u₀ ∈ C.seg₀ 0 := .inl (by rw [h, C.const_segIdx₀]; omega)
      rw [hS0 hu, h, C.phi₀_const c]
    · intro h
      have hu : u₁ ∈ C.seg₁ 0 := .inl (by rw [h, C.const_segIdx₁]; omega)
      rw [hS1 hu, h, C.phi₁_const c]
  have hconst_lt : ∀ (u₀ : A₀.carrier) (u₁ : A₁.carrier),
      (u₀ ∈ C.seg₀ 0 → u₁ = C.phi₀ u₀) → (u₁ ∈ C.seg₁ 0 → u₀ = C.phi₁ u₁) →
      ∀ c : L.Constants,
        (C.lo₀.lt u₀ (Structure.funMap c Fin.elim0) ↔
          C.lo₁.lt u₁ (Structure.funMap c Fin.elim0)) ∧
        (C.lo₀.lt (Structure.funMap c Fin.elim0) u₀ ↔
          C.lo₁.lt (Structure.funMap c Fin.elim0) u₁) := by
    intro u₀ u₁ hS0 hS1 c
    have hiff : u₀ ∈ C.seg₀ 0 ↔ u₁ ∈ C.seg₁ 0 :=
      ⟨fun h => hS0 h ▸ C.phi₀_mem_seg₁ (Nat.zero_le _) h,
       fun h => hS1 h ▸ C.phi₁_mem_seg₀ (Nat.zero_le _) h⟩
    by_cases hu : u₀ ∈ C.seg₀ 0
    · have hu_ne : C.segIdx₀ u₀ ≠ 2 * k + 2 := C.segIdx₀_ne_middle_of_mem_seg₀ (Nat.zero_le _) hu
      have hc_ne : C.segIdx₀ (Structure.funMap c Fin.elim0) ≠ 2 * k + 2 := by
        rw [C.const_segIdx₀]; omega
      rw [hS0 hu, ← C.phi₀_const c]
      exact ⟨(C.phi₀_lt_iff _ _ hu_ne hc_ne).symm, (C.phi₀_lt_iff _ _ hc_ne hu_ne).symm⟩
    · have hu1 : u₁ ∉ C.seg₁ 0 := fun h => hu (hiff.2 h)
      have h0 := (const_lt_and_far₀ hu c).2.2
      have h1 := (const_lt_and_far₁ hu1 c).2.2
      let _ := C.lo₀
      let _ := C.lo₁
      exact ⟨⟨fun h => absurd h (not_lt_of_gt h0), fun h => absurd h (not_lt_of_gt h1)⟩,
        ⟨fun _ => h1, fun _ => h0⟩⟩
  have hunary_rel : ∀ (u₀ : A₀.carrier) (u₁ : A₁.carrier),
      OrderedEnvEquiv L 0 C.lo₀ C.lo₁ u₀ u₁ →
      ∀ {l : ℕ} (R : L.Relations l),
        Structure.RelMap R (fun _ : Fin l => u₀) ↔ Structure.RelMap R (fun _ : Fin l => u₁) := by
    intro u₀ u₁ hE l R
    let _ := relStruct L A₀.carrier
    let _ := relStruct L A₁.carrier
    obtain ⟨g, H⟩ := orderedEnvEquiv_iff.1 hE
    have hcomp : g ∘ (fun _ : Fin l => u₀) = fun _ : Fin l => u₁ :=
      funext fun _ => H.nbhdIso.map_tuple 0
    have hrel := H.nbhdIso.relMap_iff (RelLangRel.orig R) (fun _ : Fin l => u₀)
      (fun _ => by rw [ball_relStruct]; exact mem_ball_self _ 0 0)
    rw [hcomp] at hrel
    exact (relStruct_relMap_orig R _).symm.trans (hrel.symm.trans (relStruct_relMap_orig R _))
  refine ⟨fun u₁ u₂ => ?_, fun R t => ?_⟩
  · cases u₁ with
    | inl i₁ =>
      cases u₂ with
      | inl i₂ =>
        simp only [evalVarOrConst_inl]
        match i₁, i₂ with
        | ⟨0, _⟩, ⟨0, _⟩ => simp
        | ⟨1, _⟩, ⟨1, _⟩ => simp
        | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨fun h => absurd h hxne_y₀, fun h => absurd h hxne_y₁⟩
        | ⟨1, _⟩, ⟨0, _⟩ =>
          exact ⟨fun h => absurd h.symm hxne_y₀, fun h => absurd h.symm hxne_y₁⟩
      | inr c₂ =>
        rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
        match i₁ with
        | ⟨0, _⟩ => exact hconst_eq x₀ x₁ hxS₀ hxS₁ c₂
        | ⟨1, _⟩ => exact hconst_eq y₀ y₁ hyS₀ hyS₁ c₂
    | inr c₁ =>
      cases u₂ with
      | inl i₂ =>
        rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
        match i₂ with
        | ⟨0, _⟩ => exact eq_comm.trans ((hconst_eq x₀ x₁ hxS₀ hxS₁ c₁).trans eq_comm)
        | ⟨1, _⟩ => exact eq_comm.trans ((hconst_eq y₀ y₁ hyS₀ hyS₁ c₁).trans eq_comm)
      | inr c₂ =>
        rw [eval_const₀, eval_const₀, eval_const₁, eval_const₁]
        let c₁' : L.Constants := c₁
        let c₂' : L.Constants := c₂
        have h1 : C.segIdx₀ (Structure.funMap c₁' Fin.elim0) ≠ 2 * k + 2 := by
          rw [C.const_segIdx₀]; omega
        have h2 : C.segIdx₀ (Structure.funMap c₂' Fin.elim0) ≠ 2 * k + 2 := by
          rw [C.const_segIdx₀]; omega
        constructor
        · intro h; rw [← C.phi₀_const c₁', ← C.phi₀_const c₂', h]
        · intro h
          rw [← C.phi₀_const c₁', ← C.phi₀_const c₂'] at h
          have h' := congrArg C.phi₁ h
          rwa [C.phi₁_phi₀ _ h1, C.phi₁_phi₀ _ h2] at h'
  · cases R with
    | lt =>
      rw [orderedStructure_relMap_lt C.lo₀, orderedStructure_relMap_lt C.lo₁]
      simp only [Function.comp_apply]
      let _ := C.lo₀
      let _ := C.lo₁
      cases ht0 : t 0 with
      | inl i₀ =>
        cases ht1 : t 1 with
        | inl i₁ =>
          simp only [evalVarOrConst_inl]
          match i₀, i₁ with
          | ⟨0, _⟩, ⟨0, _⟩ => simp
          | ⟨1, _⟩, ⟨1, _⟩ => simp
          | ⟨0, _⟩, ⟨1, _⟩ => exact hlt
          | ⟨1, _⟩, ⟨0, _⟩ =>
            constructor
            · intro h
              rcases lt_trichotomy x₁ y₁ with h1 | h2 | h3
              · exact absurd (hlt.2 h1) (not_lt_of_gt h)
              · exact absurd h2 hxne_y₁
              · exact h3
            · intro h
              rcases lt_trichotomy x₀ y₀ with h1 | h2 | h3
              · exact absurd (hlt.1 h1) (not_lt_of_gt h)
              · exact absurd h2 hxne_y₀
              · exact h3
        | inr c₁ =>
          rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
          match i₀ with
          | ⟨0, _⟩ => exact (hconst_lt x₀ x₁ hxS₀ hxS₁ c₁).1
          | ⟨1, _⟩ => exact (hconst_lt y₀ y₁ hyS₀ hyS₁ c₁).1
      | inr c₀ =>
        cases ht1 : t 1 with
        | inl i₁ =>
          rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
          match i₁ with
          | ⟨0, _⟩ => exact (hconst_lt x₀ x₁ hxS₀ hxS₁ c₀).2
          | ⟨1, _⟩ => exact (hconst_lt y₀ y₁ hyS₀ hyS₁ c₀).2
        | inr c₁ =>
          rw [eval_const₀, eval_const₀, eval_const₁, eval_const₁]
          let c₀' : L.Constants := c₀
          let c₁' : L.Constants := c₁
          have h0 : C.segIdx₀ (Structure.funMap c₀' Fin.elim0) ≠ 2 * k + 2 := by
            rw [C.const_segIdx₀]; omega
          have h1 : C.segIdx₀ (Structure.funMap c₁' Fin.elim0) ≠ 2 * k + 2 := by
            rw [C.const_segIdx₀]; omega
          rw [← C.phi₀_const c₀', ← C.phi₀_const c₁']
          exact (C.phi₀_lt_iff _ _ h0 h1).symm
    | base R' =>
      rw [orderedStructure_relMap_base C.lo₀, orderedStructure_relMap_base C.lo₁]
      by_cases hhas0 : ∃ i, t i = .inl 0
      · by_cases hhas1 : ∃ j, t j = .inl 1
        · obtain ⟨i, hi⟩ := hhas0
          obtain ⟨j, hj⟩ := hhas1
          constructor
          · intro hR0
            exfalso
            have hed := edist_le_one_of_relMap hR0 j i
            simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl] at hed
            exact hfar₀ (mem_ball_const.2 hed)
          · intro hR1
            exfalso
            have hed := edist_le_one_of_relMap hR1 j i
            simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl] at hed
            exact hfar₁ (mem_ball_const.2 hed)
        · by_cases hhasC : ∃ j c, t j = .inr c
          · obtain ⟨i, hi⟩ := hhas0
            obtain ⟨j, c, hj⟩ := hhasC
            by_cases hx0 : x₀ ∈ C.seg₀ 0
            · have hval : ∀ p, C.segIdx₀ (evalVarOrConst (L := withOrder L) ![x₀, y₀] (t p)) ≠
                  2 * k + 2 ∧
                  evalVarOrConst (L := withOrder L) ![x₁, y₁] (t p) =
                    C.phi₀ (evalVarOrConst (L := withOrder L) ![x₀, y₀] (t p)) := by
                intro p
                cases hp : t p with
                | inl idx =>
                  match idx with
                  | ⟨0, _⟩ =>
                    simp only [evalVarOrConst_inl]
                    exact ⟨C.segIdx₀_ne_middle_of_mem_seg₀ (Nat.zero_le _) hx0, hxS₀ hx0⟩
                  | ⟨1, _⟩ => exact absurd ⟨p, hp⟩ hhas1
                | inr c' =>
                  rw [eval_const₀, eval_const₁]
                  let c'' : L.Constants := c'
                  exact ⟨by rw [C.const_segIdx₀ c'']; omega, (C.phi₀_const c'').symm⟩
              have hcomp : (evalVarOrConst (L := withOrder L) ![x₁, y₁] ∘ t) =
                  C.phi₀ ∘ (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) :=
                funext fun p => (hval p).2
              rw [hcomp]
              have hrel := C.phi₀_relMap (RelLangRel.orig R')
                (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) (fun p => (hval p).1)
              exact (relStruct_relMap_orig R' _).symm.trans (hrel.symm.trans
                (relStruct_relMap_orig R' _))
            · have hx1 : x₁ ∉ C.seg₁ 0 := fun h => hx0 (hxS_iff.2 h)
              constructor
              · intro hR0
                exfalso
                have hed := edist_le_one_of_relMap hR0 j i
                simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl, eval_const₀] at hed
                exact not_lt_of_ge hed (const_lt_and_far₀ hx0 c).2.1
              · intro hR1
                exfalso
                have hed := edist_le_one_of_relMap hR1 j i
                simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl, eval_const₁] at hed
                exact not_lt_of_ge hed (const_lt_and_far₁ hx1 c).2.1
          · have hall0 : ∀ p, t p = .inl 0 := fun p => by
              cases hp : t p with
              | inl idx =>
                match idx with
                | ⟨0, _⟩ => rfl
                | ⟨1, _⟩ => exact absurd ⟨p, hp⟩ hhas1
              | inr c => exact absurd ⟨p, c, hp⟩ hhasC
            have hA : (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) = fun _ => x₀ :=
              funext fun p => by simp [hall0 p]
            have hB : (evalVarOrConst (L := withOrder L) ![x₁, y₁] ∘ t) = fun _ => x₁ :=
              funext fun p => by simp [hall0 p]
            rw [hA, hB]
            exact hunary_rel x₀ x₁ hxE R'
      · by_cases hhas1 : ∃ j, t j = .inl 1
        · by_cases hhasC : ∃ j c, t j = .inr c
          · obtain ⟨i, hi⟩ := hhas1
            obtain ⟨j, c, hj⟩ := hhasC
            by_cases hy0 : y₀ ∈ C.seg₀ 0
            · have hval : ∀ p, C.segIdx₀ (evalVarOrConst (L := withOrder L) ![x₀, y₀] (t p)) ≠
                  2 * k + 2 ∧
                  evalVarOrConst (L := withOrder L) ![x₁, y₁] (t p) =
                    C.phi₀ (evalVarOrConst (L := withOrder L) ![x₀, y₀] (t p)) := by
                intro p
                cases hp : t p with
                | inl idx =>
                  match idx with
                  | ⟨0, _⟩ => exact absurd ⟨p, hp⟩ hhas0
                  | ⟨1, _⟩ =>
                    simp only [evalVarOrConst_inl]
                    exact ⟨C.segIdx₀_ne_middle_of_mem_seg₀ (Nat.zero_le _) hy0, hyS₀ hy0⟩
                | inr c' =>
                  rw [eval_const₀, eval_const₁]
                  let c'' : L.Constants := c'
                  exact ⟨by rw [C.const_segIdx₀ c'']; omega, (C.phi₀_const c'').symm⟩
              have hcomp : (evalVarOrConst (L := withOrder L) ![x₁, y₁] ∘ t) =
                  C.phi₀ ∘ (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) :=
                funext fun p => (hval p).2
              rw [hcomp]
              have hrel := C.phi₀_relMap (RelLangRel.orig R')
                (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) (fun p => (hval p).1)
              exact (relStruct_relMap_orig R' _).symm.trans (hrel.symm.trans
                (relStruct_relMap_orig R' _))
            · have hy1 : y₁ ∉ C.seg₁ 0 := fun h => hy0 (hyS_iff.2 h)
              constructor
              · intro hR0
                exfalso
                have hed := edist_le_one_of_relMap hR0 j i
                simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl, eval_const₀] at hed
                exact not_lt_of_ge hed (const_lt_and_far₀ hy0 c).2.1
              · intro hR1
                exfalso
                have hed := edist_le_one_of_relMap hR1 j i
                simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl, eval_const₁] at hed
                exact not_lt_of_ge hed (const_lt_and_far₁ hy1 c).2.1
          · have hall1 : ∀ p, t p = .inl 1 := fun p => by
              cases hp : t p with
              | inl idx =>
                match idx with
                | ⟨0, _⟩ => exact absurd ⟨p, hp⟩ hhas0
                | ⟨1, _⟩ => rfl
              | inr c => exact absurd ⟨p, c, hp⟩ hhasC
            have hA : (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) = fun _ => y₀ :=
              funext fun p => by simp [hall1 p]
            have hB : (evalVarOrConst (L := withOrder L) ![x₁, y₁] ∘ t) = fun _ => y₁ :=
              funext fun p => by simp [hall1 p]
            rw [hA, hB]
            exact hunary_rel y₀ y₁ hyE R'
        · -- Pure constants tuple.
          have hval : ∀ p, C.segIdx₀ (evalVarOrConst (L := withOrder L) ![x₀, y₀] (t p)) ≠
              2 * k + 2 ∧
              evalVarOrConst (L := withOrder L) ![x₁, y₁] (t p) =
                C.phi₀ (evalVarOrConst (L := withOrder L) ![x₀, y₀] (t p)) := by
            intro p
            cases hp : t p with
            | inl idx =>
              match idx with
              | ⟨0, _⟩ => exact absurd ⟨p, hp⟩ hhas0
              | ⟨1, _⟩ => exact absurd ⟨p, hp⟩ hhas1
            | inr c' =>
              rw [eval_const₀, eval_const₁]
              let c'' : L.Constants := c'
              exact ⟨by rw [C.const_segIdx₀ c'']; omega, (C.phi₀_const c'').symm⟩
          have hcomp : (evalVarOrConst (L := withOrder L) ![x₁, y₁] ∘ t) =
              C.phi₀ ∘ (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) :=
            funext fun p => (hval p).2
          rw [hcomp]
          have hrel := C.phi₀_relMap (RelLangRel.orig R')
            (evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ t) (fun p => (hval p).1)
          exact (relStruct_relMap_orig R' _).symm.trans (hrel.symm.trans
            (relStruct_relMap_orig R' _))

/-! ### Unified 6-case Duplicator response (Section 4.3–4.5 & Section 5) -/

/-- Unified 6-case Duplicator response for moving pebble `0` to `a` in `A₀` at slot `t : Fin μ`,
together with its invariant preservation and injectivity across distinct moves with distinct slots
(serving both `FO²` and `C²`). -/
private theorem step_forth_tagged (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ}
    (hr : r < k) {x₀ y₀ : A₀.carrier} {x₁ y₁ : A₁.carrier}
    (H : GameInvariant C (r + 1) ![x₀, y₀] ![x₁, y₁]) :
    ∃ resp : A₀.carrier → Fin μ → A₁.carrier,
      (∀ a t, GameInvariant C r ![a, y₀] ![resp a t, y₁]) ∧
      (∀ a₁ t₁ a₂ t₂, a₁ ≠ a₂ → t₁ ≠ t₂ → resp a₁ t₁ ≠ resp a₂ t₂) := by
  classical
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  let _ := relStruct L A₀.carrier
  let _ := relStruct L A₁.carrier
  let _ := C.lo₀
  let _ := C.lo₁
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ψ, hψ⟩ := orderedEnvEquiv_iff.1 (H.env 1)
  change IsOrderedEnvIso L (r + 1) C.lo₀ C.lo₁ y₀ y₁ ψ at hψ
  have hHy0 : y₀ ∈ C.seg₀ (r + 1) → y₁ = C.phi₀ y₀ := H.seg₀ 1
  have hHy1 : y₁ ∈ C.seg₁ (r + 1) → y₀ = C.phi₁ y₁ := H.seg₁ 1
  have hfreq_of_not_seg : ∀ a : A₀.carrier, a ∉ C.seg₀ r →
      (envTypeOf k A₀ hA₀ C.lo₀ a).toNeighType ∈ C.freq := fun a ha => by
    rw [envTypeOf_toNeighType]
    apply C.not_rare_mem_freq₀
    intro h0
    exact ha (C.mem_seg₀_iff.2 (.inl (by omega)))
  let resp : A₀.carrier → Fin μ → A₁.carrier := fun a t =>
    if haI : a ∈ C.seg₀ r then C.phi₀ a
    else if a ∈ ball L (fun _ : Fin 1 => y₀) 1 then ψ a
    else if C.lo₀.lt a y₀ then
      if C.segIdx₀ y₀ ≠ 1 + (r + 1) then
        C.pinL₁ ⟨r + 1, by omega⟩ (envTypeOf k A₀ hA₀ C.lo₀ a) (hfreq_of_not_seg a haI) t
      else C.phi₀ a
    else
      if C.segIdx₀ y₀ ≠ 4 * k + 3 - (r + 1) then
        C.pinR₁ ⟨r + 1, by omega⟩ (envTypeOf k A₀ hA₀ C.lo₀ a) (hfreq_of_not_seg a haI) t
      else C.phi₀ a
  have ⟨hyS₀, hyS₁, hyE⟩ := note_y_untouched H
  change y₀ ∈ C.seg₀ r → y₁ = C.phi₀ y₀ at hyS₀
  change y₁ ∈ C.seg₁ r → y₀ = C.phi₁ y₁ at hyS₁
  change OrderedEnvEquiv L r C.lo₀ C.lo₁ y₀ y₁ at hyE
  have hseg1_y0 : y₀ ∈ C.seg₀ 0 → y₁ = C.phi₀ y₀ := fun h => hyS₀ (C.seg₀_mono (Nat.zero_le r) h)
  have hseg1_y1 : y₁ ∈ C.seg₁ 0 → y₀ = C.phi₁ y₁ := fun h => hyS₁ (C.seg₁_mono (Nat.zero_le r) h)
  -- Helper: Case II target never enters S₁^r.
  have hcaseII_not_seg : ∀ a, a ∉ C.seg₀ r → a ∈ ball L (fun _ : Fin 1 => y₀) 1 →
      ψ a ∉ C.seg₁ r ∧ ψ a ∈ ball L (fun _ : Fin 1 => y₁) 1 := by
    intro a haI haII
    have hball_rel0 : a ∈ @ball (relLang L) A₀.carrier (relStruct L A₀.carrier) 1
        (fun _ => y₀) 1 := by rwa [ball_relStruct]
    have hψa_b1 : ψ a ∈ ball L (fun _ : Fin 1 => y₁) 1 := by
      have h1 := (hψ.mono (by omega : 1 ≤ r + 1)).nbhdIso.bijOn.mapsTo hball_rel0
      rwa [ball_relStruct] at h1
    refine ⟨fun hseg => ?_, hψa_b1⟩
    have hy1_seg : y₁ ∈ C.seg₁ (r + 1) := by
      have hed := mem_ball_const.1 hψa_b1
      rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hed
      rcases hed with hadj | heq
      · exact C.adj_seg₁ (by omega) hseg hadj.symm
      · exact C.seg₁_mono (Nat.le_succ r) (heq ▸ hseg)
    have hy0_eq : y₀ = C.phi₁ y₁ := hHy1 hy1_seg
    have hy0_seg : y₀ ∈ C.seg₀ (r + 1) := hy0_eq ▸ C.phi₁_mem_seg₀ (by omega) hy1_seg
    have hy0_ne : C.segIdx₀ y₀ ≠ 2 * k + 2 := C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) hy0_seg
    have hphi_y0 : C.phi₀ y₀ = y₁ := by
      rw [hy0_eq, C.phi₀_phi₁ y₁ (C.segIdx₁_ne_middle_of_mem_seg₁ (by omega) hy1_seg)]
    have Hphi : IsOrderedEnvIso L (r + 1) C.lo₀ C.lo₁ y₀ y₁ C.phi₀ := by
      have hy0k := C.mem_seg₀_iff.1 (C.seg₀_mono (by omega : r + 1 ≤ k) hy0_seg)
      have h := (C.envIso_phi₀ y₀ hy0k).mono (by omega : r + 1 ≤ k)
      rwa [hphi_y0] at h
    have heq_on := hψ.eqOn_ball Hphi
    have ha_ballr : a ∈ ball L (fun _ : Fin 1 => y₀) (r + 1) := ball_mono (by omega) haII
    have hψa_phi : ψ a = C.phi₀ a := heq_on ha_ballr
    have ha_seg2 : a ∈ C.seg₀ (r + 2) := by
      have hed := mem_ball_const.1 haII
      rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hed
      rcases hed with hadj | heq
      · exact C.adj_seg₀ (by omega) hy0_seg hadj
      · exact C.seg₀_mono (Nat.le_succ _) (heq ▸ hy0_seg)
    have ha_ne : C.segIdx₀ a ≠ 2 * k + 2 := C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) ha_seg2
    rw [hψa_phi, OrderedPairConstruction.mem_seg₁_iff, C.phi₀_segIdx a ha_ne] at hseg
    exact haI (C.mem_seg₀_iff.2 hseg)
  -- Helper: Case IV/VI target is outside ball 1 y₁.
  have hphi_not_ball1 : ∀ a, a ∉ ball L (fun _ : Fin 1 => y₀) 1 →
      C.segIdx₀ a ≠ 2 * k + 2 → y₀ ∈ C.seg₀ (r + 1) →
      C.phi₀ a ∉ ball L (fun _ : Fin 1 => y₁) 1 := by
    intro a haII ha_ne hy0_seg hmem
    have hy1_eq : y₁ = C.phi₀ y₀ := hHy0 hy0_seg
    have Hphi : IsOrderedEnvIso L 1 C.lo₀ C.lo₁ y₀ y₁ C.phi₀ := by
      have hy0k := C.mem_seg₀_iff.1 (C.seg₀_mono (by omega : r + 1 ≤ k) hy0_seg)
      have h := (C.envIso_phi₀ y₀ hy0k).mono hk1
      rwa [← hy1_eq] at h
    have hmem_rel : C.phi₀ a ∈ @ball (relLang L) A₁.carrier (relStruct L A₁.carrier) 1
        (fun _ => y₁) 1 := by rwa [ball_relStruct]
    obtain ⟨a', ha', ha'eq⟩ := Hphi.nbhdIso.bijOn.surjOn hmem_rel
    rw [ball_relStruct] at ha'
    have ha'_seg2 : a' ∈ C.seg₀ (r + 2) := by
      have hed := mem_ball_const.1 ha'
      rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hed
      rcases hed with hadj | heq
      · exact C.adj_seg₀ (by omega) hy0_seg hadj
      · exact C.seg₀_mono (Nat.le_succ _) (heq ▸ hy0_seg)
    have ha'_ne : C.segIdx₀ a' ≠ 2 * k + 2 := C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) ha'_seg2
    have haa' : a' = a := by
      have h := congrArg C.phi₁ ha'eq
      rwa [C.phi₁_phi₀ a' ha'_ne, C.phi₁_phi₀ a ha_ne] at h
    exact haII (haa' ▸ ha')
  -- Verify GameInvariant AND record target region for every case!
  have hmain : ∀ a t, GameInvariant C r ![a, y₀] ![resp a t, y₁] ∧
      ((a ∈ C.seg₀ r ∧ resp a t ∈ C.seg₁ r) ∨
       (a ∉ C.seg₀ r ∧ a ∈ ball L (fun _ : Fin 1 => y₀) 1 ∧
         resp a t ∉ C.seg₁ r ∧ resp a t ∈ ball L (fun _ : Fin 1 => y₁) 1) ∨
       (a ∉ C.seg₀ r ∧ a ∉ ball L (fun _ : Fin 1 => y₀) 1 ∧ C.lo₀.lt a y₀ ∧
         C.segIdx₁ (resp a t) = 1 + (r + 1) ∧ resp a t ∉ ball L (fun _ : Fin 1 => y₁) 1) ∨
       (a ∉ C.seg₀ r ∧ a ∉ ball L (fun _ : Fin 1 => y₀) 1 ∧ C.lo₀.lt y₀ a ∧
         C.segIdx₁ (resp a t) = 4 * k + 3 - (r + 1) ∧
         resp a t ∉ ball L (fun _ : Fin 1 => y₁) 1)) := by
    intro a t
    by_cases haI : a ∈ C.seg₀ r
    · -- CASE (I): a ∈ S₀^r
      have hresp : resp a t = C.phi₀ a := by simp [resp, haI]
      rw [hresp]
      have ha_ne : C.segIdx₀ a ≠ 2 * k + 2 := C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) haI
      have hb_seg : C.phi₀ a ∈ C.seg₁ r := C.phi₀_mem_seg₁ (by omega) haI
      have hEa : OrderedEnvEquiv L r C.lo₀ C.lo₁ a (C.phi₀ a) :=
        orderedEnvEquiv_iff.2 ⟨C.phi₀,
          (C.envIso_phi₀ a (C.mem_seg₀_iff.1 (C.seg₀_mono (by omega : r ≤ k) haI))).mono
            (by omega)⟩
      have htp : @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
          (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 ![a, y₀] ![C.phi₀ a, y₁] := by
        by_cases hy : y₀ ∈ C.seg₀ (r + 1)
        · rw [hHy0 hy]
          exact C.constPartialIso_phi₀ ha_ne (C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) hy)
        · have hy1 : y₁ ∉ C.seg₁ (r + 1) := fun h =>
            hy (hHy1 h ▸ C.phi₁_mem_seg₀ (by omega) h)
          have hfar₀ : a ∉ ball L (fun _ : Fin 1 => y₀) 1 := by
            intro hmem
            have hed := mem_ball_const.1 hmem
            rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hed
            rcases hed with hadj | heq
            · exact hy (C.adj_seg₀ (by omega) haI hadj.symm)
            · exact hy (C.seg₀_mono (Nat.le_succ r) (heq ▸ haI))
          have hfar₁ : C.phi₀ a ∉ ball L (fun _ : Fin 1 => y₁) 1 := by
            intro hmem
            have hed := mem_ball_const.1 hmem
            rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hed
            rcases hed with hadj | heq
            · exact hy1 (C.adj_seg₁ (by omega) hb_seg hadj.symm)
            · exact hy1 (C.seg₁_mono (Nat.le_succ r) (heq ▸ hb_seg))
          have hlt_iff : C.lo₀.lt a y₀ ↔ C.lo₁.lt (C.phi₀ a) y₁ := by
            rw [OrderedPairConstruction.mem_seg₀_iff] at hy haI
            rw [OrderedPairConstruction.mem_seg₁_iff] at hy1
            have hy0_mid : 1 + (r + 1) < C.segIdx₀ y₀ ∧ C.segIdx₀ y₀ < 4 * k + 3 - (r + 1) := by
              omega
            have hy1_mid : 1 + (r + 1) < C.segIdx₁ y₁ ∧ C.segIdx₁ y₁ < 4 * k + 3 - (r + 1) := by
              omega
            have hb_idx : C.segIdx₁ (C.phi₀ a) = C.segIdx₀ a := C.phi₀_segIdx a ha_ne
            rcases haI with haL | haR
            · have h0 : C.lo₀.lt a y₀ := C.segIdx₀_lt_imp_lt a y₀ (by omega)
              have h1 : C.lo₁.lt (C.phi₀ a) y₁ := C.segIdx₁_lt_imp_lt (C.phi₀ a) y₁ (by omega)
              exact ⟨fun _ => h1, fun _ => h0⟩
            · have h0 : C.lo₀.lt y₀ a := C.segIdx₀_lt_imp_lt y₀ a (by omega)
              have h1 : C.lo₁.lt y₁ (C.phi₀ a) := C.segIdx₁_lt_imp_lt y₁ (C.phi₀ a) (by omega)
              exact ⟨fun h => absurd h (not_lt_of_gt h0), fun h => absurd h (not_lt_of_gt h1)⟩
          exact constPartialIso_of_nonadj C hfar₀ hfar₁ (fun _ => rfl)
            (fun _ => (C.phi₁_phi₀ a ha_ne).symm) hseg1_y0 hseg1_y1
            (hEa.mono (Nat.zero_le r)) (hyE.mono (Nat.zero_le r)) hlt_iff
      refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, htp⟩, .inl ⟨haI, hb_seg⟩⟩
      · match i with | ⟨0, _⟩ => exact fun _ => rfl | ⟨1, _⟩ => exact hyS₀
      · match i with | ⟨0, _⟩ => exact fun _ => (C.phi₁_phi₀ a ha_ne).symm | ⟨1, _⟩ => exact hyS₁
      · match i with | ⟨0, _⟩ => exact hEa | ⟨1, _⟩ => exact hyE
    · by_cases haII : a ∈ ball L (fun _ : Fin 1 => y₀) 1
      · -- CASE (II): a ∉ S₀^r, a ∈ N¹(y₀)
        have hresp : resp a t = ψ a := by simp [resp, haI, haII]
        rw [hresp]
        obtain ⟨hψa_not_seg, hψa_b1⟩ := hcaseII_not_seg a haI haII
        have ha_not_seg0 : a ∉ C.seg₀ 0 := fun h => haI (C.seg₀_mono (Nat.zero_le r) h)
        have hb_not_seg0 : ψ a ∉ C.seg₁ 0 := fun h => hψa_not_seg (C.seg₁_mono (Nat.zero_le r) h)
        have hEa : OrderedEnvEquiv L r C.lo₀ C.lo₁ a (ψ a) :=
          orderedEnvEquiv_iff.2 ⟨ψ, hψ.restrict (l := 1) (d := r) haII (by omega)⟩
        have ha_br1 : a ∈ ball L (fun _ : Fin 1 => y₀) (r + 1) := ball_mono (by omega) haII
        have hy_br1 : y₀ ∈ ball L (fun _ : Fin 1 => y₀) (r + 1) := mem_ball_self _ (r + 1) 0
        have hψy0 : ψ y₀ = y₁ := hψ.nbhdIso.map_tuple 0
        have htp : @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
            (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 ![a, y₀] ![ψ a, y₁] := by
          refine ⟨fun u₁ u₂ => ?_, fun R ts => ?_⟩
          · cases u₁ with
            | inl i₁ =>
              cases u₂ with
              | inl i₂ =>
                simp only [evalVarOrConst_inl]
                match i₁, i₂ with
                | ⟨0, _⟩, ⟨0, _⟩ => simp
                | ⟨1, _⟩, ⟨1, _⟩ => simp
                | ⟨0, _⟩, ⟨1, _⟩ =>
                  rw [← hψy0]
                  exact ⟨fun h => congrArg ψ h, fun h => hψ.nbhdIso.bijOn.injOn
                    (by rwa [ball_relStruct]) (by rwa [ball_relStruct]) h⟩
                | ⟨1, _⟩, ⟨0, _⟩ =>
                  rw [← hψy0]
                  exact ⟨fun h => congrArg ψ h, fun h => hψ.nbhdIso.bijOn.injOn
                    (by rwa [ball_relStruct]) (by rwa [ball_relStruct]) h⟩
              | inr c₂ =>
                match i₁ with
                | ⟨0, _⟩ =>
                  rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
                  exact ⟨fun h => absurd h (const_lt_and_far₀ ha_not_seg0 c₂).1,
                    fun h => absurd h (const_lt_and_far₁ hb_not_seg0 c₂).1⟩
                | ⟨1, _⟩ =>
                  simpa [evalVarOrConst_inl, evalVarOrConst_inr] using
                    H.tp.eq_iff (.inl 1) (.inr c₂)
            | inr c₁ =>
              cases u₂ with
              | inl i₂ =>
                match i₂ with
                | ⟨0, _⟩ =>
                  rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
                  exact ⟨fun h => absurd h.symm (const_lt_and_far₀ ha_not_seg0 c₁).1,
                    fun h => absurd h.symm (const_lt_and_far₁ hb_not_seg0 c₁).1⟩
                | ⟨1, _⟩ =>
                  simpa [evalVarOrConst_inl, evalVarOrConst_inr] using
                    H.tp.eq_iff (.inr c₁) (.inl 1)
              | inr c₂ =>
                simpa only [evalVarOrConst_inr] using H.tp.eq_iff (.inr c₁) (.inr c₂)
          · cases R with
            | lt =>
              rw [orderedStructure_relMap_lt C.lo₀, orderedStructure_relMap_lt C.lo₁]
              simp only [Function.comp_apply]
              cases ht0 : ts 0 with
              | inl i₀ =>
                cases ht1 : ts 1 with
                | inl i₁ =>
                  simp only [evalVarOrConst_inl]
                  match i₀, i₁ with
                  | ⟨0, _⟩, ⟨0, _⟩ => simp
                  | ⟨1, _⟩, ⟨1, _⟩ => simp
                  | ⟨0, _⟩, ⟨1, _⟩ => rw [← hψy0]; exact hψ.lt_iff a ha_br1 y₀ hy_br1
                  | ⟨1, _⟩, ⟨0, _⟩ => rw [← hψy0]; exact hψ.lt_iff y₀ hy_br1 a ha_br1
                | inr c₁ =>
                  match i₀ with
                  | ⟨0, _⟩ =>
                    rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
                    exact ⟨fun h => absurd h (not_lt_of_gt (const_lt_and_far₀ ha_not_seg0 c₁).2.2),
                      fun h => absurd h (not_lt_of_gt (const_lt_and_far₁ hb_not_seg0 c₁).2.2)⟩
                  | ⟨1, _⟩ =>
                    have h := H.tp.relMap_iff OrderRel.lt ![.inl 1, .inr c₁]
                    rw [orderedStructure_relMap_lt C.lo₀, orderedStructure_relMap_lt C.lo₁] at h
                    simpa [Function.comp_apply] using h
              | inr c₀ =>
                cases ht1 : ts 1 with
                | inl i₁ =>
                  match i₁ with
                  | ⟨0, _⟩ =>
                    rw [evalVarOrConst_inl, evalVarOrConst_inl, eval_const₀, eval_const₁]
                    exact ⟨fun _ => (const_lt_and_far₁ hb_not_seg0 c₀).2.2,
                      fun _ => (const_lt_and_far₀ ha_not_seg0 c₀).2.2⟩
                  | ⟨1, _⟩ =>
                    have h := H.tp.relMap_iff OrderRel.lt ![.inr c₀, .inl 1]
                    rw [orderedStructure_relMap_lt C.lo₀, orderedStructure_relMap_lt C.lo₁] at h
                    simpa [Function.comp_apply] using h
                | inr c₁ =>
                  have h := H.tp.relMap_iff OrderRel.lt ![.inr c₀, .inr c₁]
                  rw [orderedStructure_relMap_lt C.lo₀, orderedStructure_relMap_lt C.lo₁] at h
                  simpa [Function.comp_apply] using h
            | base R' =>
              rw [orderedStructure_relMap_base C.lo₀, orderedStructure_relMap_base C.lo₁]
              by_cases hhas0 : ∃ i, ts i = .inl 0
              · by_cases hhasC : ∃ j c, ts j = .inr c
                · obtain ⟨i, hi⟩ := hhas0
                  obtain ⟨j, c, hj⟩ := hhasC
                  constructor
                  · intro hR0
                    exfalso
                    have hed := edist_le_one_of_relMap hR0 j i
                    simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl, eval_const₀] at hed
                    exact not_lt_of_ge hed (const_lt_and_far₀ ha_not_seg0 c).2.1
                  · intro hR1
                    exfalso
                    have hed := edist_le_one_of_relMap hR1 j i
                    simp only [Function.comp_apply, hi, hj, evalVarOrConst_inl, eval_const₁] at hed
                    exact not_lt_of_ge hed (const_lt_and_far₁ hb_not_seg0 c).2.1
                · have hball_ts : ∀ j, evalVarOrConst (L := withOrder L) ![a, y₀] (ts j) ∈
                      @ball (relLang L) A₀.carrier (relStruct L A₀.carrier) 1
                        (fun _ => y₀) (r + 1) := by
                    intro j
                    rw [ball_relStruct]
                    cases htj : ts j with
                    | inl idx =>
                      match idx with
                      | ⟨0, _⟩ => simpa using ha_br1
                      | ⟨1, _⟩ => simpa using hy_br1
                    | inr c => exact absurd ⟨j, c, htj⟩ hhasC
                  have hcomp : evalVarOrConst (L := withOrder L) ![ψ a, y₁] ∘ ts =
                      ψ ∘ (evalVarOrConst (L := withOrder L) ![a, y₀] ∘ ts) := by
                    funext j
                    simp only [Function.comp_apply]
                    cases htj : ts j with
                    | inl idx =>
                      match idx with
                      | ⟨0, _⟩ => simp
                      | ⟨1, _⟩ => simp [hψy0]
                    | inr c => exact absurd ⟨j, c, htj⟩ hhasC
                  rw [hcomp]
                  have hrel := hψ.nbhdIso.relMap_iff (RelLangRel.orig R')
                    (evalVarOrConst (L := withOrder L) ![a, y₀] ∘ ts) hball_ts
                  exact (relStruct_relMap_orig R' _).symm.trans (hrel.symm.trans
                    (relStruct_relMap_orig R' _))
              · -- No var 0: matches H.tp verbatim!
                have hA : evalVarOrConst (L := withOrder L) ![a, y₀] ∘ ts =
                    evalVarOrConst (L := withOrder L) ![x₀, y₀] ∘ ts := funext fun j => by
                  cases htj : ts j with
                  | inl idx =>
                    match idx with
                    | ⟨0, _⟩ => exact absurd ⟨j, htj⟩ hhas0
                    | ⟨1, _⟩ => simp [htj]
                  | inr c => simp [htj]
                have hB : evalVarOrConst (L := withOrder L) ![ψ a, y₁] ∘ ts =
                    evalVarOrConst (L := withOrder L) ![x₁, y₁] ∘ ts := funext fun j => by
                  cases htj : ts j with
                  | inl idx =>
                    match idx with
                    | ⟨0, _⟩ => exact absurd ⟨j, htj⟩ hhas0
                    | ⟨1, _⟩ => simp [htj]
                  | inr c => simp [htj]
                rw [hA, hB]
                have h := H.tp.relMap_iff (OrderRel.base R') ts
                rwa [orderedStructure_relMap_base C.lo₀, orderedStructure_relMap_base C.lo₁] at h
        refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, htp⟩,
          .inr (.inl ⟨haI, haII, hψa_not_seg, hψa_b1⟩)⟩
        · match i with | ⟨0, _⟩ => exact fun h => absurd h haI | ⟨1, _⟩ => exact hyS₀
        · match i with | ⟨0, _⟩ => exact fun h => absurd h hψa_not_seg | ⟨1, _⟩ => exact hyS₁
        · match i with | ⟨0, _⟩ => exact hEa | ⟨1, _⟩ => exact hyE
      · -- Cases (III)–(VI): a ∉ S₀^r and a ∉ N¹(y₀) (so a ≠ y₀).
        have ha_ne_y0 : a ≠ y₀ := fun h => haII (h ▸ mem_ball_self _ 1 0)
        by_cases ha_lt : C.lo₀.lt a y₀
        · by_cases hyL : C.segIdx₀ y₀ ≠ 1 + (r + 1)
          · -- CASE (III): a < y₀, y₀ ∉ L₀^{r+1}
            let b := C.pinL₁ ⟨r + 1, by omega⟩ (envTypeOf k A₀ hA₀ C.lo₀ a)
              (hfreq_of_not_seg a haI) t
            have hresp : resp a t = b := by simp [resp, haI, haII, ha_lt, hyL, b]
            rw [hresp]
            have hb_idx : C.segIdx₁ b = 1 + (r + 1) := C.pinL₁_segIdx _ _ _ t
            have hb_not_seg : b ∉ C.seg₁ r := by
              rw [OrderedPairConstruction.mem_seg₁_iff, hb_idx]; omega
            have hEa : OrderedEnvEquiv L r C.lo₀ C.lo₁ a b := by
              have hEq := (C.pinL₁_envType ⟨r + 1, by omega⟩ (envTypeOf k A₀ hA₀ C.lo₀ a)
                (hfreq_of_not_seg a haI) t).symm
              exact ((envTypeOf_eq_iff k hA₀ C.lo₀ hA₁ C.lo₁ a b).1 hEq).mono (by omega)
            have hfar₁ : b ∉ ball L (fun _ : Fin 1 => y₁) 1 := by
              intro hmem
              have hy1_b : y₁ ∈ ball L (fun _ : Fin 1 => b) 1 := by
                rw [mem_ball_const, SimpleGraph.edist_comm (u := b) (v := y₁)]
                exact mem_ball_const.1 hmem
              have hy1_idx : C.segIdx₁ y₁ = 1 + (r + 1) := C.pinL₁_ball_one hk1 _ _ _ t y₁ hy1_b
              have hy1_seg : y₁ ∈ C.seg₁ (r + 1) := .inl (by omega)
              have hy0_idx : C.segIdx₀ y₀ = 1 + (r + 1) := by
                rw [hHy1 hy1_seg, C.phi₁_segIdx y₁ (by omega), hy1_idx]
              exact hyL hy0_idx
            have hb_lt_y1 : C.lo₁.lt b y₁ := by
              apply C.segIdx₁_lt_imp_lt
              rw [hb_idx]
              by_contra hle
              push Not at hle
              have hy1_seg : y₁ ∈ C.seg₁ (r + 1) := .inl hle
              have hy0_idx : C.segIdx₀ y₀ = C.segIdx₁ y₁ := by
                rw [hHy1 hy1_seg, C.phi₁_segIdx y₁ (by omega)]
              have hy0_le : C.segIdx₀ y₀ ≤ 1 + r := by omega
              have ha_gt : 1 + r < C.segIdx₀ a := by
                rw [OrderedPairConstruction.mem_seg₀_iff] at haI; omega
              exact not_lt_of_gt ha_lt (C.segIdx₀_lt_imp_lt y₀ a (by omega))
            have htp := constPartialIso_of_nonadj C haII hfar₁
              (fun h => absurd (C.seg₀_mono (Nat.zero_le r) h) haI)
              (fun h => absurd (C.seg₁_mono (Nat.zero_le r) h) hb_not_seg)
              hseg1_y0 hseg1_y1 (hEa.mono (Nat.zero_le r)) (hyE.mono (Nat.zero_le r))
              ⟨fun _ => hb_lt_y1, fun _ => ha_lt⟩
            refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, htp⟩,
              .inr (.inr (.inl ⟨haI, haII, ha_lt, hb_idx, hfar₁⟩))⟩
            · match i with | ⟨0, _⟩ => exact fun h => absurd h haI | ⟨1, _⟩ => exact hyS₀
            · match i with | ⟨0, _⟩ => exact fun h => absurd h hb_not_seg | ⟨1, _⟩ => exact hyS₁
            · match i with | ⟨0, _⟩ => exact hEa | ⟨1, _⟩ => exact hyE
          · -- CASE (IV): a < y₀, y₀ ∈ L₀^{r+1}
            push Not at hyL
            have hresp : resp a t = C.phi₀ a := by simp [resp, haI, haII, ha_lt, hyL]
            rw [hresp]
            have ha_idx : C.segIdx₀ a = 1 + (r + 1) := by
              have hgt : 1 + r < C.segIdx₀ a := by
                rw [OrderedPairConstruction.mem_seg₀_iff] at haI; omega
              have hle : C.segIdx₀ a ≤ 1 + (r + 1) := by
                by_contra hgt2
                push Not at hgt2
                exact not_lt_of_gt ha_lt (C.segIdx₀_lt_imp_lt y₀ a (by omega))
              omega
            have ha_ne : C.segIdx₀ a ≠ 2 * k + 2 := by omega
            have hb_idx : C.segIdx₁ (C.phi₀ a) = 1 + (r + 1) := by
              rw [C.phi₀_segIdx a ha_ne, ha_idx]
            have hb_not_seg : C.phi₀ a ∉ C.seg₁ r := by
              rw [OrderedPairConstruction.mem_seg₁_iff, hb_idx]; omega
            have hy0_seg : y₀ ∈ C.seg₀ (r + 1) := .inl (by omega)
            have hEa : OrderedEnvEquiv L r C.lo₀ C.lo₁ a (C.phi₀ a) :=
              orderedEnvEquiv_iff.2 ⟨C.phi₀, (C.envIso_phi₀ a (.inl (by omega))).mono (by omega)⟩
            have htp : @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
                (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 ![a, y₀] ![C.phi₀ a, y₁] := by
              rw [hHy0 hy0_seg]
              exact C.constPartialIso_phi₀ ha_ne (by omega)
            have hfar₁ := hphi_not_ball1 a haII ha_ne hy0_seg
            refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, htp⟩,
              .inr (.inr (.inl ⟨haI, haII, ha_lt, hb_idx, hfar₁⟩))⟩
            · match i with | ⟨0, _⟩ => exact fun h => absurd h haI | ⟨1, _⟩ => exact hyS₀
            · match i with | ⟨0, _⟩ => exact fun h => absurd h hb_not_seg | ⟨1, _⟩ => exact hyS₁
            · match i with | ⟨0, _⟩ => exact hEa | ⟨1, _⟩ => exact hyE
        · have hy_lt_a : C.lo₀.lt y₀ a := (lt_or_gt_of_ne ha_ne_y0).resolve_left ha_lt
          by_cases hyR : C.segIdx₀ y₀ ≠ 4 * k + 3 - (r + 1)
          · -- CASE (V): y₀ < a, y₀ ∉ R₀^{r+1}
            let b := C.pinR₁ ⟨r + 1, by omega⟩ (envTypeOf k A₀ hA₀ C.lo₀ a)
              (hfreq_of_not_seg a haI) t
            have hresp : resp a t = b := by
              simp only [resp, haI, haII, ha_lt, eq_true hyR, ↓reduceDIte, ↓reduceIte, b]
            rw [hresp]
            have hb_idx : C.segIdx₁ b = 4 * k + 3 - (r + 1) := C.pinR₁_segIdx _ _ _ t
            have hb_not_seg : b ∉ C.seg₁ r := by
              rw [OrderedPairConstruction.mem_seg₁_iff, hb_idx]; omega
            have hEa : OrderedEnvEquiv L r C.lo₀ C.lo₁ a b := by
              have hEq := (C.pinR₁_envType ⟨r + 1, by omega⟩ (envTypeOf k A₀ hA₀ C.lo₀ a)
                (hfreq_of_not_seg a haI) t).symm
              exact ((envTypeOf_eq_iff k hA₀ C.lo₀ hA₁ C.lo₁ a b).1 hEq).mono (by omega)
            have hfar₁ : b ∉ ball L (fun _ : Fin 1 => y₁) 1 := by
              intro hmem
              have hy1_b : y₁ ∈ ball L (fun _ : Fin 1 => b) 1 := by
                rw [mem_ball_const, SimpleGraph.edist_comm (u := b) (v := y₁)]
                exact mem_ball_const.1 hmem
              have hy1_idx : C.segIdx₁ y₁ = 4 * k + 3 - (r + 1) :=
                C.pinR₁_ball_one hk1 _ _ _ t y₁ hy1_b
              have hy1_seg : y₁ ∈ C.seg₁ (r + 1) := .inr (by omega)
              have hy0_idx : C.segIdx₀ y₀ = 4 * k + 3 - (r + 1) := by
                rw [hHy1 hy1_seg, C.phi₁_segIdx y₁ (by omega), hy1_idx]
              exact hyR hy0_idx
            have hy1_lt_b : C.lo₁.lt y₁ b := by
              apply C.segIdx₁_lt_imp_lt
              rw [hb_idx]
              by_contra hge
              push Not at hge
              have hy1_seg : y₁ ∈ C.seg₁ (r + 1) := .inr hge
              have hy0_idx : C.segIdx₀ y₀ = C.segIdx₁ y₁ := by
                rw [hHy1 hy1_seg, C.phi₁_segIdx y₁ (by omega)]
              have hy0_ge : 4 * k + 3 - r ≤ C.segIdx₀ y₀ := by omega
              have ha_lt_idx : C.segIdx₀ a < 4 * k + 3 - r := by
                rw [OrderedPairConstruction.mem_seg₀_iff] at haI; omega
              exact not_lt_of_gt hy_lt_a (C.segIdx₀_lt_imp_lt a y₀ (by omega))
            have htp := constPartialIso_of_nonadj C haII hfar₁
              (fun h => absurd (C.seg₀_mono (Nat.zero_le r) h) haI)
              (fun h => absurd (C.seg₁_mono (Nat.zero_le r) h) hb_not_seg)
              hseg1_y0 hseg1_y1 (hEa.mono (Nat.zero_le r)) (hyE.mono (Nat.zero_le r))
              ⟨fun h => absurd h ha_lt, fun h => absurd h (not_lt_of_gt hy1_lt_b)⟩
            refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, htp⟩,
              .inr (.inr (.inr ⟨haI, haII, hy_lt_a, hb_idx, hfar₁⟩))⟩
            · match i with | ⟨0, _⟩ => exact fun h => absurd h haI | ⟨1, _⟩ => exact hyS₀
            · match i with | ⟨0, _⟩ => exact fun h => absurd h hb_not_seg | ⟨1, _⟩ => exact hyS₁
            · match i with | ⟨0, _⟩ => exact hEa | ⟨1, _⟩ => exact hyE
          · -- CASE (VI): y₀ < a, y₀ ∈ R₀^{r+1}
            push Not at hyR
            have hresp : resp a t = C.phi₀ a := by simp [resp, haI, haII, ha_lt, hyR]
            rw [hresp]
            have ha_idx : C.segIdx₀ a = 4 * k + 3 - (r + 1) := by
              have hlt_idx : C.segIdx₀ a < 4 * k + 3 - r := by
                rw [OrderedPairConstruction.mem_seg₀_iff] at haI; omega
              have hge_idx : 4 * k + 3 - (r + 1) ≤ C.segIdx₀ a := by
                by_contra hlt2
                push Not at hlt2
                exact not_lt_of_gt hy_lt_a (C.segIdx₀_lt_imp_lt a y₀ (by omega))
              omega
            have ha_ne : C.segIdx₀ a ≠ 2 * k + 2 := by omega
            have hb_idx : C.segIdx₁ (C.phi₀ a) = 4 * k + 3 - (r + 1) := by
              rw [C.phi₀_segIdx a ha_ne, ha_idx]
            have hb_not_seg : C.phi₀ a ∉ C.seg₁ r := by
              rw [OrderedPairConstruction.mem_seg₁_iff, hb_idx]; omega
            have hy0_seg : y₀ ∈ C.seg₀ (r + 1) := .inr (by omega)
            have hEa : OrderedEnvEquiv L r C.lo₀ C.lo₁ a (C.phi₀ a) :=
              orderedEnvEquiv_iff.2 ⟨C.phi₀, (C.envIso_phi₀ a (.inr (by omega))).mono (by omega)⟩
            have htp : @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
                (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 ![a, y₀] ![C.phi₀ a, y₁] := by
              rw [hHy0 hy0_seg]
              exact C.constPartialIso_phi₀ ha_ne (by omega)
            have hfar₁ := hphi_not_ball1 a haII ha_ne hy0_seg
            refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, htp⟩,
              .inr (.inr (.inr ⟨haI, haII, hy_lt_a, hb_idx, hfar₁⟩))⟩
            · match i with | ⟨0, _⟩ => exact fun h => absurd h haI | ⟨1, _⟩ => exact hyS₀
            · match i with | ⟨0, _⟩ => exact fun h => absurd h hb_not_seg | ⟨1, _⟩ => exact hyS₁
            · match i with | ⟨0, _⟩ => exact hEa | ⟨1, _⟩ => exact hyE
  -- Now prove pairwise injectivity across distinct elements with distinct slots!
  refine ⟨resp, fun a t => (hmain a t).1, fun a₁ t₁ a₂ t₂ hne ht hreq => ?_⟩
  have ht1 := (hmain a₁ t₁).2
  have ht2 := (hmain a₂ t₂).2
  have hL_not_seg : ∀ b, C.segIdx₁ b = 1 + (r + 1) → b ∉ C.seg₁ r := fun b h hseg => by
    rw [OrderedPairConstruction.mem_seg₁_iff, h] at hseg; omega
  have hR_not_seg : ∀ b, C.segIdx₁ b = 4 * k + 3 - (r + 1) → b ∉ C.seg₁ r := fun b h hseg => by
    rw [OrderedPairConstruction.mem_seg₁_iff, h] at hseg; omega
  rcases ht1 with ⟨ha1I, hb1⟩ | ⟨ha1I, ha1II, hb1n, hb1b⟩ |
      ⟨ha1I, ha1II, ha1lt, hb1L, hb1nb⟩ | ⟨ha1I, ha1II, ha1gt, hb1R, hb1nb⟩
  · rcases ht2 with ⟨ha2I, _⟩ | ⟨_, _, hb2n, _⟩ | ⟨_, _, _, hb2L, _⟩ | ⟨_, _, _, hb2R, _⟩
    · simp only [resp, ha1I, ha2I, ↓reduceDIte] at hreq
      have h1 := congrArg C.phi₁ hreq
      rw [C.phi₁_phi₀ a₁ (C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) ha1I),
        C.phi₁_phi₀ a₂ (C.segIdx₀_ne_middle_of_mem_seg₀ (by omega) ha2I)] at h1
      exact hne h1
    · exact hb2n (hreq ▸ hb1)
    · exact hL_not_seg _ hb2L (hreq ▸ hb1)
    · exact hR_not_seg _ hb2R (hreq ▸ hb1)
  · rcases ht2 with ⟨_, hb2⟩ | ⟨ha2I, ha2II, _, _⟩ | ⟨_, _, _, _, hb2nb⟩ | ⟨_, _, _, _, hb2nb⟩
    · exact hb1n (hreq.symm ▸ hb2)
    · simp only [resp, ha1I, ha2I, ha1II, ha2II, ↓reduceDIte, ↓reduceIte] at hreq
      have h1 : a₁ ∈ @ball (relLang L) A₀.carrier (relStruct L A₀.carrier) 1
          (fun _ => y₀) (r + 1) := by
        rw [ball_relStruct]; exact ball_mono (by omega) ha1II
      have h2 : a₂ ∈ @ball (relLang L) A₀.carrier (relStruct L A₀.carrier) 1
          (fun _ => y₀) (r + 1) := by
        rw [ball_relStruct]; exact ball_mono (by omega) ha2II
      exact hne (hψ.nbhdIso.bijOn.injOn h1 h2 hreq)
    · exact hb2nb (hreq ▸ hb1b)
    · exact hb2nb (hreq ▸ hb1b)
  · rcases ht2 with ⟨_, hb2⟩ | ⟨_, _, _, hb2b⟩ | ⟨ha2I, ha2II, ha2lt, _, _⟩ | ⟨_, _, _, hb2R, _⟩
    · exact hL_not_seg _ hb1L (hreq.symm ▸ hb2)
    · exact hb1nb (hreq.symm ▸ hb2b)
    · by_cases hyL : C.segIdx₀ y₀ ≠ 1 + (r + 1)
      · simp only [resp, ha1I, ha2I, ha1II, ha2II, ha1lt, ha2lt, eq_true hyL, ↓reduceDIte,
          ↓reduceIte] at hreq
        have hσ : envTypeOf k A₀ hA₀ C.lo₀ a₁ = envTypeOf k A₀ hA₀ C.lo₀ a₂ := by
          have h := congrArg (envTypeOf k A₁ hA₁ C.lo₁) hreq
          rwa [C.pinL₁_envType, C.pinL₁_envType] at h
        have hinj : ∀ {σ₁ : EnvType L d k} (hσ₁ : σ₁.toNeighType ∈ C.freq)
            {σ₂ : EnvType L d k} (hσ₂ : σ₂.toNeighType ∈ C.freq),
            σ₁ = σ₂ →
            C.pinL₁ ⟨r + 1, by omega⟩ σ₁ hσ₁ t₁ = C.pinL₁ ⟨r + 1, by omega⟩ σ₂ hσ₂ t₂ →
            t₁ = t₂ := by
          rintro σ hσ _ _ rfl heq
          exact C.pinL₁_inj ⟨r + 1, by omega⟩ σ hσ heq
        exact ht (hinj _ _ hσ hreq)
      · push Not at hyL
        simp only [resp, ha1I, ha2I, ha1II, ha2II, ha1lt, ha2lt, hyL, ne_eq, not_true_eq_false,
          ↓reduceDIte, ↓reduceIte] at hreq
        have h1_idx : C.segIdx₀ a₁ ≠ 2 * k + 2 := by
          have : C.segIdx₀ a₁ ≤ 1 + (r + 1) := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_gt ha1lt (C.segIdx₀_lt_imp_lt y₀ a₁ (by omega))
          omega
        have h2_idx : C.segIdx₀ a₂ ≠ 2 * k + 2 := by
          have : C.segIdx₀ a₂ ≤ 1 + (r + 1) := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_gt ha2lt (C.segIdx₀_lt_imp_lt y₀ a₂ (by omega))
          omega
        have h := congrArg C.phi₁ hreq
        rw [C.phi₁_phi₀ a₁ h1_idx, C.phi₁_phi₀ a₂ h2_idx] at h
        exact hne h
    · rw [hreq] at hb1L; omega
  · rcases ht2 with ⟨_, hb2⟩ | ⟨_, _, _, hb2b⟩ | ⟨_, _, _, hb2L, _⟩ | ⟨ha2I, ha2II, ha2gt, _, _⟩
    · exact hR_not_seg _ hb1R (hreq.symm ▸ hb2)
    · exact hb1nb (hreq.symm ▸ hb2b)
    · rw [hreq] at hb1R; omega
    · by_cases hyR : C.segIdx₀ y₀ ≠ 4 * k + 3 - (r + 1)
      · have ha1nlt : ¬ C.lo₀.lt a₁ y₀ := not_lt_of_gt ha1gt
        have ha2nlt : ¬ C.lo₀.lt a₂ y₀ := not_lt_of_gt ha2gt
        simp only [resp, ha1I, ha2I, ha1II, ha2II, ha1nlt, ha2nlt, eq_true hyR, ↓reduceDIte,
          ↓reduceIte] at hreq
        have hσ : envTypeOf k A₀ hA₀ C.lo₀ a₁ = envTypeOf k A₀ hA₀ C.lo₀ a₂ := by
          have h := congrArg (envTypeOf k A₁ hA₁ C.lo₁) hreq
          rwa [C.pinR₁_envType, C.pinR₁_envType] at h
        have hinj : ∀ {σ₁ : EnvType L d k} (hσ₁ : σ₁.toNeighType ∈ C.freq)
            {σ₂ : EnvType L d k} (hσ₂ : σ₂.toNeighType ∈ C.freq),
            σ₁ = σ₂ →
            C.pinR₁ ⟨r + 1, by omega⟩ σ₁ hσ₁ t₁ = C.pinR₁ ⟨r + 1, by omega⟩ σ₂ hσ₂ t₂ →
            t₁ = t₂ := by
          rintro σ hσ _ _ rfl heq
          exact C.pinR₁_inj ⟨r + 1, by omega⟩ σ hσ heq
        exact ht (hinj _ _ hσ hreq)
      · push Not at hyR
        have ha1nlt : ¬ C.lo₀.lt a₁ y₀ := not_lt_of_gt ha1gt
        have ha2nlt : ¬ C.lo₀.lt a₂ y₀ := not_lt_of_gt ha2gt
        simp only [resp, ha1I, ha2I, ha1II, ha2II, ha1nlt, ha2nlt, hyR, ne_eq, not_true_eq_false,
          ↓reduceDIte, ↓reduceIte] at hreq
        have h1_idx : C.segIdx₀ a₁ ≠ 2 * k + 2 := by
          have : 4 * k + 3 - (r + 1) ≤ C.segIdx₀ a₁ := by
            by_contra hlt; push Not at hlt
            exact not_lt_of_gt ha1gt (C.segIdx₀_lt_imp_lt a₁ y₀ (by omega))
          omega
        have h2_idx : C.segIdx₀ a₂ ≠ 2 * k + 2 := by
          have : 4 * k + 3 - (r + 1) ≤ C.segIdx₀ a₂ := by
            by_contra hlt; push Not at hlt
            exact not_lt_of_gt ha2gt (C.segIdx₀_lt_imp_lt a₂ y₀ (by omega))
          omega
        have h := congrArg C.phi₁ hreq
        rw [C.phi₁_phi₀ a₁ h1_idx, C.phi₁_phi₀ a₂ h2_idx] at h
        exact hne h

/-- Generalizing `step_forth_tagged` to arbitrary pebble coordinate `i : Fin 2`. -/
private theorem step_forth_fin2 (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ}
    (hr : r < k) {p₀ : Fin 2 → A₀.carrier} {p₁ : Fin 2 → A₁.carrier}
    (H : GameInvariant C (r + 1) p₀ p₁) (i : Fin 2) :
    ∃ resp : A₀.carrier → Fin μ → A₁.carrier,
      (∀ a t, GameInvariant C r (Function.update p₀ i a) (Function.update p₁ i (resp a t))) ∧
      (∀ a₁ t₁ a₂ t₂, a₁ ≠ a₂ → t₁ ≠ t₂ → resp a₁ t₁ ≠ resp a₂ t₂) := by
  have hp0 : p₀ = ![p₀ 0, p₀ 1] := funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hp1 : p₁ = ![p₁ 0, p₁ 1] := funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  match i with
  | ⟨0, hi⟩ =>
    obtain ⟨resp, hinv, hinj⟩ := step_forth_tagged C hr (hp0 ▸ hp1 ▸ H)
    refine ⟨resp, fun a t => ?_, hinj⟩
    have hu0 : Function.update p₀ ⟨0, hi⟩ a = ![a, p₀ 1] := funext fun j => by
      match j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
    have hu1 : Function.update p₁ ⟨0, hi⟩ (resp a t) = ![resp a t, p₁ 1] := funext fun j => by
      match j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
    rw [hu0, hu1]
    exact hinv a t
  | ⟨1, hi⟩ =>
    obtain ⟨resp, hinv, hinj⟩ := step_forth_tagged C hr H.swap
    refine ⟨resp, fun a t => ?_, hinj⟩
    have hu0 : Function.update p₀ ⟨1, hi⟩ a = ![p₀ 0, a] := funext fun j => by
      match j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
    have hu1 : Function.update p₁ ⟨1, hi⟩ (resp a t) = ![p₁ 0, resp a t] := funext fun j => by
      match j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
    rw [hu0, hu1]
    exact (hinv a t).swap

/-! ### Proposition `prop:fotwoeq` and Theorem `th:main` (`FO²`) -/

/-- `GameInvariant C r p₀ p₁` yields a winning strategy in the `r`-round two-pebble game. -/
theorem twoPebbleWins_of_gameInvariant (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁)
    (hμ : 1 ≤ μ) :
    ∀ {r : ℕ}, r ≤ k → ∀ {p₀ : Fin 2 → A₀.carrier} {p₁ : Fin 2 → A₁.carrier},
      GameInvariant C r p₀ p₁ →
      @TwoPebbleWins (withOrder L) A₀.carrier A₁.carrier
        (orderedStructure C.lo₀) (orderedStructure C.lo₁) r p₀ p₁
  | 0, _, _, _, H =>
    let _ := orderedStructure (L := L) C.lo₀
    let _ := orderedStructure (L := L) C.lo₁
    twoPebbleWins_zero.2 H.tp
  | r + 1, hr, p₀, p₁, H => by
    let _ := orderedStructure (L := L) C.lo₀
    let _ := orderedStructure (L := L) C.lo₁
    refine twoPebbleWins_succ.2 ⟨H.tp, fun i a => ?_, fun i b => ?_⟩
    · obtain ⟨resp, hinv, _⟩ := step_forth_fin2 C (by omega) H i
      exact ⟨resp a ⟨0, hμ⟩, twoPebbleWins_of_gameInvariant C hμ (by omega) (hinv a ⟨0, hμ⟩)⟩
    · obtain ⟨resp, hinv, _⟩ := step_forth_fin2 C.symm (by omega) H.symm i
      exact ⟨resp b ⟨0, hμ⟩,
        twoPebbleWins_of_gameInvariant C hμ (by omega) (hinv b ⟨0, hμ⟩).symm⟩

/-- Duplicator wins the `k`-round two-pebble Ehrenfeucht–Fraïssé game on `(A₀, <_0)` and
`(A₁, <_1)`. -/
theorem ordered_twoPebbleGameWins (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁)
    (hμ : 1 ≤ μ) :
    @TwoPebbleGameWins (withOrder L) k A₀.carrier A₁.carrier
      (orderedStructure C.lo₀) (orderedStructure C.lo₁) := by
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  obtain ⟨p₀, p₁, H⟩ := gameInvariant_init C hμ
  exact twoPebbleGameWins_iff.2 ⟨p₀, p₁, twoPebbleWins_of_gameInvariant C hμ le_rfl H⟩

/-- **Proposition `prop:fotwoeq` (`main.tex:864-867`)**: The constructed linearly ordered structures
`(A₀, <_0)` and `(A₁, <_1)` are `FO²`-similar at depth `k`: `(A₀, <_0) ≡^{FO²}_k (A₁, <_1)`. -/
theorem ordered_fo2Equiv (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (hμ : 1 ≤ μ) :
    FO2Equiv k (A₀.withLinearOrder C.lo₀) (A₁.withLinearOrder C.lo₁) :=
  fo2Equiv_of_twoPebbleGameWins (ordered_twoPebbleGameWins C hμ)

/-! ### Counting pebble game (`sec:counting`) -/

/-- `GameInvariant C r p₀ p₁` yields a winning strategy in the `r`-round `m`-bounded counting
two-pebble game whenever `m ≤ μ`. -/
theorem countingPebbleWins_of_gameInvariant (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁)
    {m : ℕ} (hm : m ≤ μ) :
    ∀ {r : ℕ}, r ≤ k → ∀ {p₀ : Fin 2 → A₀.carrier} {p₁ : Fin 2 → A₁.carrier},
      GameInvariant C r p₀ p₁ →
      @CountingPebbleWins (withOrder L) A₀.carrier A₁.carrier
        (orderedStructure C.lo₀) (orderedStructure C.lo₁) r m p₀ p₁
  | 0, _, _, _, H =>
    let _ := orderedStructure (L := L) C.lo₀
    let _ := orderedStructure (L := L) C.lo₁
    countingPebbleWins_zero.2 H.tp
  | r + 1, hr, p₀, p₁, H => by
    classical
    let _ := orderedStructure (L := L) C.lo₀
    let _ := orderedStructure (L := L) C.lo₁
    refine countingPebbleWins_succ.2 ⟨H.tp, fun i P₀ hP₀ => ?_, fun i P₁ hP₁ => ?_⟩
    · obtain ⟨resp, hinv, hinj⟩ := step_forth_fin2 C (by omega) H i
      let eP : P₀ ≃ Fin P₀.card := Fintype.equivFinOfCardEq (Fintype.card_coe P₀)
      let f : P₀ → A₁.carrier := fun x => resp x.1 (Fin.castLE (hP₀.trans hm) (eP x))
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ heq
        by_contra hne
        have hval : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
        have htne : Fin.castLE (hP₀.trans hm) (eP x₁) ≠ Fin.castLE (hP₀.trans hm) (eP x₂) :=
          fun h => hne (eP.injective (Fin.castLE_injective (hP₀.trans hm) h))
        exact hinj x₁.1 _ x₂.1 _ hval htne heq
      let P₁ : Finset A₁.carrier := Finset.univ.image f
      have hcard : P₁.card = P₀.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
      refine ⟨P₁, hcard, fun d hd => ?_⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨x.1, x.2, countingPebbleWins_of_gameInvariant C hm (by omega)
        (hinv x.1 (Fin.castLE (hP₀.trans hm) (eP x)))⟩
    · obtain ⟨resp, hinv, hinj⟩ := step_forth_fin2 C.symm (by omega) H.symm i
      let eP : P₁ ≃ Fin P₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe P₁)
      let f : P₁ → A₀.carrier := fun y => resp y.1 (Fin.castLE (hP₁.trans hm) (eP y))
      have hf_inj : Function.Injective f := by
        intro y₁ y₂ heq
        by_contra hne
        have hval : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
        have htne : Fin.castLE (hP₁.trans hm) (eP y₁) ≠ Fin.castLE (hP₁.trans hm) (eP y₂) :=
          fun h => hne (eP.injective (Fin.castLE_injective (hP₁.trans hm) h))
        exact hinj y₁.1 _ y₂.1 _ hval htne heq
      let P₀ : Finset A₀.carrier := Finset.univ.image f
      have hcard : P₀.card = P₁.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
      refine ⟨P₀, hcard, fun c hc => ?_⟩
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨y.1, y.2, countingPebbleWins_of_gameInvariant C hm (by omega)
        (hinv y.1 (Fin.castLE (hP₁.trans hm) (eP y))).symm⟩

/-- Duplicator wins the `k`-round `m`-bounded counting two-pebble game on `(A₀, <_0)` and
`(A₁, <_1)` whenever `1 ≤ μ` and `m ≤ μ`. -/
theorem ordered_countingPebbleGameWins (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁)
    (hμ : 1 ≤ μ) {m : ℕ} (hm : m ≤ μ) :
    @CountingPebbleGameWins (withOrder L) k m A₀.carrier A₁.carrier
      (orderedStructure C.lo₀) (orderedStructure C.lo₁) := by
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  obtain ⟨p₀, p₁, H⟩ := gameInvariant_init C hμ
  exact countingPebbleGameWins_iff.2 ⟨p₀, p₁, countingPebbleWins_of_gameInvariant C hm le_rfl H⟩

/-- Section 5 (`main.tex:1176`): The constructed linearly ordered structures `(A₀, <_0)` and
`(A₁, <_1)` satisfy `(A₀, <_0) ≡^{C²}_{k, m} (A₁, <_1)` whenever `1 ≤ μ` and `m ≤ μ`. -/
theorem ordered_c2Equiv (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (hμ : 1 ≤ μ)
    {m : ℕ} (hm : m ≤ μ) :
    C2Equiv k m (A₀.withLinearOrder C.lo₀) (A₁.withLinearOrder C.lo₁) :=
  c2Equiv_of_countingPebbleGameWins (ordered_countingPebbleGameWins C hμ hm)

end Strategy

end Papers.arxiv_2207_04986
