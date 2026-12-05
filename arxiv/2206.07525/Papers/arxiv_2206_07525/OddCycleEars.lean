module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2206_07525.Invariants

import Mathlib.Data.Nat.Find

/-!
# Shortest Odd Cycles, Eulerian Symmetric Differences, $C$-Ears, and $C_4$-Closure Propagation

Under standard Lean axioms, this module formalizes the odd-cycle ear machinery and the
$C_4$-closure short-odd-cycle propagation theorem from Maya Sankar, *Homotopy and the Homomorphism
Threshold of Odd Cycles* (`arXiv:2206.07525v1`), building on `Papers.«arxiv-2206.07525».Invariants`.

Over an arbitrary simple graph `H : SimpleGraph W` without finiteness or decidability restrictions,
we formalize:
1. Shortest odd cycles (`IsShortestOddCycle`), chordlessness, and the odd-cycle length-interpolation
   preorder `CyclePrec` ($Y \prec X$).
2. Finite Eulerian edge sets (`IsEulerianEdgeSet`), closure under symmetric difference, odd-cycle
   extraction, and the Eulerian / odd-cycle symmetric-difference cardinality bounds.
3. $C$-ears (`IsCEar`), associated odd cycles `earOddCycle` ($\mathfrak{C}(Q)$), adjacent-edge and
   edge-disjoint-$C_4$ ear propagation, and short odd cycles across $C_4$-closures.

## Main declarations

* `IsShortestOddCycle`, `isShortestOddCycle_iff_oddGirth`, `IsShortestOddCycle.mem_edges_of_adj`,
  `IsShortestOddCycle.mem_edges_of_mem_edgeSet`, `CyclePrec`, `CyclePrec.refl`, `CyclePrec.trans`,
  `cyclePrec_of_length_le`, `cyclePrec_of_length_le_add_two`, `CyclePrec.length_lt_of_cycleFree`.
* `IsEulerianEdgeSet`, `isEulerianEdgeSet_cycle_edges`, `IsEulerianEdgeSet.symmDiff`,
  `odd_ncard_symmDiff_of_mod_two_ne`, `IsEulerianEdgeSet.exists_odd_cycle_subset`,
  `IsShortestOddCycle.length_le_ncard_of_odd`, `ncard_le_add_two_mul_sdiff_of_isEulerianEdgeSet`,
  `length_le_add_two_mul_sdiff_of_odd_cycle`.
* `IsCEar`, `isCEar_iff`, `IsCEar.disjoint_edges`, `earOddCycle`, `IsCEar.earOddCycle_isCycle`,
  `IsCEar.odd_length_earOddCycle`, `IsCEar.edges_earOddCycle_sdiff_eq`,
  `IsCEar.length_earOddCycle_eq_of_endpoints_parity`, `exists_isCEar_of_adj_mem_union`,
  `exists_isCEar_of_mem_c4_disjoint`, `exists_short_odd_cycle_of_mem_c4Closure`.

## Source correspondence

* `main.tex`, Section 4 (lines 513–515) and Section 4.1
  ("Proof of Lemma 4.1", lines 542–668): `\label{dfn:cycle-cons}`, `\label{prop:symdiffweak}`,
  `\label{prop:symdiff}`, `\label{prop:edgeinA-weak}`, `\label{prop:e1-to-e2-weak}`, and
  `\label{keylem2-weak}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_07525

open SimpleGraph

/-! ### 1. Shortest Odd Cycles and the Odd-Cycle Preorder -/

section ShortestOddCycles

variable {W : Type*} {H : SimpleGraph W}

/-- A closed walk `C` in `H` is a shortest odd cycle of `H` if `C` is a simple cycle of odd length
and every simple cycle of odd length in `H` has length at least `C.length`. -/
def IsShortestOddCycle {w₀ : W} (C : H.Walk w₀ w₀) : Prop :=
  C.IsCycle ∧ Odd C.length ∧
    ∀ (u : W) (C' : H.Walk u u), C'.IsCycle → Odd C'.length → C.length ≤ C'.length

/-- Definitional unfolding of `IsShortestOddCycle`. -/
lemma isShortestOddCycle_def {w₀ : W} (C : H.Walk w₀ w₀) :
    IsShortestOddCycle C ↔ C.IsCycle ∧ Odd C.length ∧
      ∀ (u : W) (C' : H.Walk u u), C'.IsCycle → Odd C'.length → C.length ≤ C'.length := Iff.rfl

lemma IsShortestOddCycle.isCycle {w₀ : W} {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C) :
    C.IsCycle := hC.1
lemma IsShortestOddCycle.odd_length {w₀ : W} {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C) :
    Odd C.length := hC.2.1
lemma IsShortestOddCycle.length_le {w₀ : W} {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C)
    {u : W} {C' : H.Walk u u} (hC' : C'.IsCycle) (hodd : Odd C'.length) :
    C.length ≤ C'.length := hC.2.2 u C' hC' hodd

/-- Characterization of `IsShortestOddCycle` via `SimpleGraph.oddGirth`. -/
theorem isShortestOddCycle_iff_oddGirth {w₀ : W} {C : H.Walk w₀ w₀} :
    IsShortestOddCycle C ↔ C.IsCycle ∧ Odd C.length ∧ C.length = H.oddGirth := by
  refine ⟨fun ⟨hc, hodd, hmin⟩ ↦ ⟨hc, hodd, ?_⟩, fun ⟨hc, hodd, heq⟩ ↦ ⟨hc, hodd, ?_⟩⟩
  · have hnb : ¬ H.IsBipartite :=
      fun h ↦ isBipartite_iff_not_exists_odd_isCycle.mp h ⟨w₀, C, hc, hodd⟩
    obtain ⟨u, C₀, hc₀, hodd₀, hg⟩ := exists_oddGirth_eq_length hnb
    exact le_antisymm (hg ▸ hmin u C₀ hc₀ hodd₀) (hc.oddGirth_le_length hodd)
  · exact fun _ _ hc' hodd' ↦ heq ▸ hc'.oddGirth_le_length hodd'

/-- Every closed walk of odd length in `H` has length at least that of a shortest odd cycle. -/
lemma IsShortestOddCycle.length_le_of_odd_walk {w₀ u : W} {C : H.Walk w₀ w₀}
    (hC : IsShortestOddCycle C) {P : H.Walk u u} (hodd : Odd P.length) : C.length ≤ P.length := by
  obtain ⟨_, Z, hZ, hZodd, hZle, _⟩ := P.exists_isCycle_odd_length_le hodd
  exact (hC.length_le hZ hZodd).trans hZle

@[simp] lemma isShortestOddCycle_reverse {w₀ : W} {C : H.Walk w₀ w₀} :
    IsShortestOddCycle C.reverse ↔ IsShortestOddCycle C := by simp [IsShortestOddCycle]

protected alias ⟨_, IsShortestOddCycle.reverse⟩ := isShortestOddCycle_reverse

@[simp] lemma isShortestOddCycle_rotate [DecidableEq W] {w₀ u : W} {C : H.Walk w₀ w₀}
    (hu : u ∈ C.support) :
    IsShortestOddCycle (C.rotate u hu) ↔ IsShortestOddCycle C := by simp [IsShortestOddCycle]

private lemma mem_edges_of_length_eq_one {u v : W} {P : H.Walk u v} (hlen : P.length = 1) :
    s(u, v) ∈ P.edges := by cases P with | nil => simp at hlen | cons _ Q => cases Q <;> simp_all

/-- Chordlessness of shortest odd cycles: any edge of `H` joining two vertices on a shortest odd
cycle `C` must already belong to `C.edges`. -/
theorem IsShortestOddCycle.mem_edges_of_adj {w₀ u v : W} {C : H.Walk w₀ w₀}
    (hC : IsShortestOddCycle C) (hadj : H.Adj u v) (hu : u ∈ C.support) (hv : v ∈ C.support) :
    s(u, v) ∈ C.edges := by
  classical
  by_contra hnot
  let C' : H.Walk u u := C.rotate u hu
  have hnot' : s(u, v) ∉ C'.edges := fun hm ↦ hnot ((C.rotate_edges u hu).perm.mem_iff.mp hm)
  have hv' : v ∈ C'.support := (C.mem_support_rotate_iff u hu).mpr hv
  let P₁ : H.Walk u v := C'.takeUntil v hv'
  let P₂ : H.Walk v u := C'.dropUntil v hv'
  have hsum : P₁.length + P₂.length = C.length := by
    have h := congrArg Walk.length (C'.take_spec hv')
    rwa [Walk.length_append, Walk.length_rotate] at h
  have hP₁_ne_zero : P₁.length ≠ 0 := fun h0 ↦ hadj.ne (Walk.length_eq_zero_iff.mp h0).eq
  have hP₂_ne_zero : P₂.length ≠ 0 := fun h0 ↦ hadj.ne.symm (Walk.length_eq_zero_iff.mp h0).eq
  have hP₁_ne_one : P₁.length ≠ 1 := fun h1 ↦
    hnot' (C'.edges_takeUntil_subset_edges hv' (mem_edges_of_length_eq_one h1))
  have hP₂_ne_one : P₂.length ≠ 1 := fun h1 ↦
    hnot' (C'.edges_dropUntil_subset_edges hv' (Sym2.eq_swap ▸ mem_edges_of_length_eq_one h1))
  have hoddC : Odd (P₁.length + P₂.length) := hsum.symm ▸ hC.odd_length
  by_cases he₁ : Even P₁.length
  · have hge := hC.length_le_of_odd_walk (P := Walk.cons hadj.symm P₁)
      (by rw [Walk.length_cons]; exact he₁.add_one)
    rw [Walk.length_cons] at hge; omega
  · have he₂ : Even P₂.length := by
      rw [Nat.not_even_iff_odd] at he₁
      exact by_contra fun hne₂ ↦ (Nat.not_even_iff_odd.mpr hoddC)
        (he₁.add_odd (Nat.not_even_iff_odd.mp hne₂))
    have hge := hC.length_le_of_odd_walk (P := Walk.cons hadj P₂)
      (by rw [Walk.length_cons]; exact he₂.add_one)
    rw [Walk.length_cons] at hge; omega

/-- Edge-set formulation of chordlessness for shortest odd cycles. -/
theorem IsShortestOddCycle.mem_edges_of_mem_edgeSet {w₀ u v : W} {C : H.Walk w₀ w₀}
    (hC : IsShortestOddCycle C) (he : s(u, v) ∈ H.edgeSet)
    (hu : u ∈ C.support) (hv : v ∈ C.support) : s(u, v) ∈ C.edges := hC.mem_edges_of_adj he hu hv

/-- The odd-cycle length-interpolation preorder $Y \prec X$ on closed walks in `H`: for every odd
natural number `ℓ` with `X.length ≤ ℓ` and `ℓ ≤ Y.length`, `H` contains a simple cycle of length
`ℓ`. -/
def CyclePrec (H : SimpleGraph W) {u v : W} (Y : H.Walk u u) (X : H.Walk v v) : Prop :=
  ∀ ℓ : ℕ, Odd ℓ → X.length ≤ ℓ → ℓ ≤ Y.length →
    ∃ (z : W) (Z : H.Walk z z), Z.IsCycle ∧ Z.length = ℓ

/-- Definitional unfolding of `CyclePrec`. -/
lemma cyclePrec_def (H : SimpleGraph W) {u v : W} (Y : H.Walk u u) (X : H.Walk v v) :
    CyclePrec H Y X ↔ ∀ ℓ : ℕ, Odd ℓ → X.length ≤ ℓ → ℓ ≤ Y.length →
      ∃ (z : W) (Z : H.Walk z z), Z.IsCycle ∧ Z.length = ℓ := Iff.rfl

/-- `CyclePrec H Y X` holds whenever `X` is a cycle and `Y.length ≤ X.length`. -/
theorem cyclePrec_of_length_le {u v : W} {Y : H.Walk u u} {X : H.Walk v v}
    (hX : X.IsCycle) (hle : Y.length ≤ X.length) : CyclePrec H Y X :=
  fun _ _ _ _ ↦ ⟨v, X, hX, by omega⟩

/-- Reflexivity of `CyclePrec` on simple cycles. -/
theorem CyclePrec.refl {u : W} {X : H.Walk u u} (hX : X.IsCycle) : CyclePrec H X X :=
  cyclePrec_of_length_le hX le_rfl

/-- Transitivity of `CyclePrec`. -/
theorem CyclePrec.trans {u v w : W} {Z : H.Walk u u} {Y : H.Walk v v} {X : H.Walk w w}
    (hZY : CyclePrec H Z Y) (hYX : CyclePrec H Y X) : CyclePrec H Z X :=
  fun ℓ hodd hXℓ hℓZ ↦ (le_total ℓ Y.length).elim (hYX ℓ hodd hXℓ) (fun hYℓ ↦ hZY ℓ hodd hYℓ hℓZ)

/-- For cycles `X, Y` with `Odd X.length`, `Y.length ≤ X.length + 2` implies `CyclePrec H Y X`. -/
theorem cyclePrec_of_length_le_add_two {u v : W} {Y : H.Walk u u} {X : H.Walk v v}
    (hX : X.IsCycle) (hXodd : Odd X.length) (hY : Y.IsCycle)
    (hle : Y.length ≤ X.length + 2) : CyclePrec H Y X := fun ℓ hℓodd hXℓ hℓY ↦ by
  obtain ⟨k, hk⟩ := hXodd; obtain ⟨m, hm⟩ := hℓodd
  exact if hne : ℓ = X.length then ⟨v, X, hX, hne.symm⟩ else ⟨u, Y, hY, by omega⟩

/-- If `H` is $C_{2r+1}$-free, `X.length < 2 * r + 1`, and `CyclePrec H Y X`, then
`Y.length < 2 * r + 1`. -/
theorem CyclePrec.length_lt_of_cycleFree {r : ℕ} {u v : W} {Y : H.Walk u u} {X : H.Walk v v}
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (hX : X.length < 2 * r + 1) (hprec : CyclePrec H Y X) : Y.length < 2 * r + 1 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact False.elim (hfree ⟨⟨fun _ ↦ u, fun {_ _} hab ↦ False.elim (cycleGraph_one_adj hab)⟩,
      fun _ _ _ ↦ Fin.ext (by omega)⟩)
  · by_contra hge; push Not at hge
    obtain ⟨z, Z, hZ, hZlen⟩ := hprec (2 * r + 1) ⟨r, rfl⟩ (by omega) hge
    exact hfree ((SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr ⟨z, Z, hZ, hZlen⟩)

end ShortestOddCycles

/-! ### 2. Eulerian Edge Sets and Symmetric-Difference Bounds -/

section EulerianEdgeSets

variable {W : Type*} {H : SimpleGraph W}

private lemma ncard_sdiff_add_inter {α : Type*} {A B : Set α} (hA : A.Finite) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter hA.sdiff (hA.subset Set.inter_subset_left),
    Set.sdiff_union_inter]

private lemma ncard_symmDiff_add_two_mul_inter {α : Type*} {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) :
    (symmDiff A B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
  have hsd := Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff
  have h1 := ncard_sdiff_add_inter (B := B) hA
  have h2 := Set.inter_comm B A ▸ ncard_sdiff_add_inter (B := A) hB
  change (A \ B ∪ B \ A).ncard + _ = _; omega

private lemma ncard_add_ncard_symmDiff {α : Type*} {A B : Set α} (hA : A.Finite) (hB : B.Finite) :
    A.ncard + (symmDiff A B).ncard = B.ncard + 2 * (A \ B).ncard := by
  have h0 := ncard_symmDiff_add_two_mul_inter hA hB
  have h1 := ncard_sdiff_add_inter (B := B) hA; omega

/-- A finite edge subset `E ⊆ H.edgeSet` is Eulerian in `H` if every vertex `w : W` is incident to
an even number of edges of `E`. -/
def IsEulerianEdgeSet (H : SimpleGraph W) (E : Set (Sym2 W)) : Prop :=
  E.Finite ∧ E ⊆ H.edgeSet ∧ ∀ w : W, Even {e ∈ E | w ∈ e}.ncard

/-- Definitional unfolding of `IsEulerianEdgeSet`. -/
lemma isEulerianEdgeSet_def (H : SimpleGraph W) (E : Set (Sym2 W)) :
    IsEulerianEdgeSet H E ↔ E.Finite ∧ E ⊆ H.edgeSet ∧ ∀ w : W, Even {e ∈ E | w ∈ e}.ncard :=
  Iff.rfl

@[simp] lemma isEulerianEdgeSet_empty (H : SimpleGraph W) : IsEulerianEdgeSet H ∅ :=
  ⟨Set.finite_empty, Set.empty_subset _, fun _ ↦ by simp⟩

/-- For any trail `P`, `{e | e ∈ P.edges}` is finite of cardinality `P.length`. -/
lemma ncard_walk_edges_of_isTrail {u v : W} {P : H.Walk u v} (hP : P.IsTrail) :
    {e : Sym2 W | e ∈ P.edges}.ncard = P.length := by
  classical
  have hset : {e : Sym2 W | e ∈ P.edges} = (P.edges.toFinset : Set (Sym2 W)) := by ext; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.edges_nodup, Walk.length_edges]

/-- The edge set `{e | e ∈ X.edges}` of any simple cycle `X` in `H` is a finite Eulerian edge set.
-/
theorem isEulerianEdgeSet_cycle_edges {u : W} {X : H.Walk u u} (hX : X.IsCycle) :
    IsEulerianEdgeSet H {e : Sym2 W | e ∈ X.edges} := by
  classical
  refine ⟨List.finite_toSet X.edges, fun _ he ↦ X.edges_subset_edgeSet he, fun w ↦ ?_⟩
  by_cases hw : w ∈ X.support
  · let X' : H.Walk w w := X.rotate w hw
    have hX' : X'.IsCycle := hX.rotate hw
    have hperm : ∀ e, e ∈ X.edges ↔ e ∈ X'.edges :=
      fun e ↦ (X.rotate_edges w hw).perm.mem_iff.symm
    cases hX'_eq : X' with
    | nil => exact False.elim (hX'.ne_nil hX'_eq)
    | @cons _ x₁ _ h₁ q =>
      rw [hX'_eq] at hX'; obtain ⟨hq_path, hnot_q⟩ := (Walk.cons_isCycle_iff q h₁).mp hX'
      have hpen_mem : s(w, q.penultimate) ∈ q.edges :=
        hq_path.mk_end_mem_edges_iff.mpr ⟨rfl, Walk.not_nil_of_isCycle_cons hX'⟩
      have hne_edges : s(w, x₁) ≠ s(w, q.penultimate) := fun heq ↦ hnot_q (heq ▸ hpen_mem)
      have hset : {e : Sym2 W | e ∈ X.edges ∧ w ∈ e} = {s(w, x₁), s(w, q.penultimate)} := by
        ext e
        simp only [Set.mem_ofPred_eq, hperm, hX'_eq, Walk.edges_cons, List.mem_cons,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ Sym2.mem_mk_left w x₁⟩)
          (fun heq ↦ ⟨Or.inr (heq ▸ hpen_mem), heq ▸ Sym2.mem_mk_left w q.penultimate⟩)⟩
        rintro ⟨rfl | hmem, hwe⟩
        · exact Or.inl rfl
        · induction e using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hwe with hwa | hwb
            · subst hwa
              exact Or.inr (congrArg (fun z ↦ s(w, z)) (hq_path.mk_end_mem_edges_iff.mp hmem).1)
            · subst hwb; rw [Sym2.eq_swap] at hmem ⊢
              exact Or.inr (congrArg (fun z ↦ s(w, z)) (hq_path.mk_end_mem_edges_iff.mp hmem).1)
      change Even {e : Sym2 W | e ∈ X.edges ∧ w ∈ e}.ncard
      rw [hset, Set.ncard_pair hne_edges]; exact even_two
  · have hempty : {e : Sym2 W | e ∈ X.edges ∧ w ∈ e} = ∅ := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro he hwe; induction e using Sym2.ind with
      | _ a b =>
        exact (Sym2.mem_iff.mp hwe).elim (fun h ↦ hw (h ▸ X.fst_mem_support_of_mem_edges he))
          (fun h ↦ hw (h ▸ X.snd_mem_support_of_mem_edges he))
    change Even {e : Sym2 W | e ∈ X.edges ∧ w ∈ e}.ncard
    rw [hempty, Set.ncard_empty]; exact Even.zero

/-- The symmetric difference of two Eulerian edge sets in `H` is Eulerian in `H`. -/
theorem IsEulerianEdgeSet.symmDiff {E₁ E₂ : Set (Sym2 W)}
    (h₁ : IsEulerianEdgeSet H E₁) (h₂ : IsEulerianEdgeSet H E₂) :
    IsEulerianEdgeSet H (_root_.symmDiff E₁ E₂) := by
  refine ⟨h₁.1.sdiff.union h₂.1.sdiff,
    Set.union_subset (Set.sdiff_subset.trans h₁.2.1) (Set.sdiff_subset.trans h₂.2.1), fun w ↦ ?_⟩
  have hfilter : {e ∈ _root_.symmDiff E₁ E₂ | w ∈ e} =
      _root_.symmDiff {e ∈ E₁ | w ∈ e} {e ∈ E₂ | w ∈ e} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]; tauto
  rw [hfilter, Nat.even_iff]
  have hcard := ncard_symmDiff_add_two_mul_inter
    (h₁.1.subset (Set.sep_subset E₁ fun e ↦ w ∈ e)) (h₂.1.subset (Set.sep_subset E₂ fun e ↦ w ∈ e))
  have he₁ := Nat.even_iff.mp (h₁.2.2 w); have he₂ := Nat.even_iff.mp (h₂.2.2 w); omega

/-- If two finite sets have opposite parities, their symmetric difference has odd cardinality. -/
theorem odd_ncard_symmDiff_of_mod_two_ne {α : Type*} {E₁ E₂ : Set α}
    (h₁ : E₁.Finite) (h₂ : E₂.Finite) (hpar : E₁.ncard % 2 ≠ E₂.ncard % 2) :
    Odd (symmDiff E₁ E₂).ncard := by
  have hcard := ncard_symmDiff_add_two_mul_inter h₁ h₂; rw [Nat.odd_iff]; omega

/-- Every nonempty Eulerian edge set in `H` contains the edge set of a simple cycle of `H`. -/
private lemma exists_cycle_subset_of_isEulerianEdgeSet {E : Set (Sym2 W)}
    (hE : IsEulerianEdgeSet H E) (hne : E.Nonempty) :
    ∃ (z : W) (Z : H.Walk z z), Z.IsCycle ∧ {e : Sym2 W | e ∈ Z.edges} ⊆ E := by
  classical
  let G' : SimpleGraph W := SimpleGraph.fromEdgeSet E
  have hG'_le : G' ≤ H := fun _ _ hab ↦ by rw [fromEdgeSet_adj] at hab; exact hE.2.1 hab.1
  have htrail_le : ∀ {a b : W} (P : G'.Walk a b), P.IsPath → P.length ≤ E.ncard := fun P hP ↦ by
    rw [← ncard_walk_edges_of_isTrail hP.isTrail]
    refine Set.ncard_le_ncard (fun e he ↦ ?_) hE.1
    have heG' := P.edges_subset_edgeSet he; rw [edgeSet_fromEdgeSet] at heG'; exact heG'.1
  let hasLen : ℕ → Prop := fun n ↦ ∃ (a b : W) (P : G'.Walk a b), P.IsPath ∧ P.length = n
  obtain ⟨e₀, he₀⟩ := hne
  have hlen1 : hasLen 1 := by
    induction e₀ using Sym2.ind with | _ a₀ b₀ =>
      have hab : G'.Adj a₀ b₀ := by rw [fromEdgeSet_adj]; exact ⟨he₀, (hE.2.1 he₀).ne⟩
      exact ⟨a₀, b₀, hab.toWalk, hab.isPath_toWalk, rfl⟩
  have h1_le_E : 1 ≤ E.ncard := (Set.ncard_pos hE.1).mpr ⟨e₀, he₀⟩
  let k : ℕ := Nat.findGreatest hasLen E.ncard
  have hk_ge_1 : 1 ≤ k := Nat.le_findGreatest h1_le_E hlen1
  obtain ⟨u, v, P, hP, hPlen⟩ := Nat.findGreatest_spec (P := hasLen) h1_le_E hlen1
  cases hP_eq : P with
  | nil => rw [hP_eq, Walk.length_nil] at hPlen; omega
  | @cons _ v₁ _ huv₁ _ =>
    have he₁_mem : s(u, v₁) ∈ {e ∈ E | u ∈ e} := by
      have hadj := huv₁; rw [fromEdgeSet_adj] at hadj; exact ⟨hadj.1, Sym2.mem_mk_left u v₁⟩
    have hinc_pos : 1 ≤ {e ∈ E | u ∈ e}.ncard :=
      (Set.ncard_pos (hE.1.subset (Set.sep_subset _ _))).mpr ⟨s(u, v₁), he₁_mem⟩
    have hev_u := Nat.even_iff.mp (hE.2.2 u)
    have hnot_sub : ¬ {e ∈ E | u ∈ e} ⊆ {s(u, v₁)} := fun hsub ↦ by
      have hle1 := Set.ncard_le_ncard hsub (Set.finite_singleton _)
      rw [Set.ncard_singleton] at hle1; omega
    obtain ⟨e₂, he₂_inc, he₂_ne⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨w, rfl⟩ : ∃ w : W, e₂ = s(u, w) := by
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        exact (Sym2.mem_iff.mp he₂_inc.2).elim (fun h₁ ↦ ⟨b₂, h₁ ▸ rfl⟩)
          (fun h₂ ↦ ⟨a₂, h₂ ▸ Sym2.eq_swap⟩)
    have huwH : H.Adj u w := hE.2.1 he₂_inc.1
    have huw : G'.Adj u w := by rw [fromEdgeSet_adj]; exact ⟨he₂_inc.1, huwH.ne⟩
    have hw_ne_v₁ : w ≠ v₁ := fun h ↦ he₂_ne (h ▸ rfl)
    have hw_supp : w ∈ P.support := by
      by_contra hw_not
      let P' : G'.Walk w v := Walk.cons huw.symm P
      have hP' : P'.IsPath := hP.cons hw_not
      have hP'_len : P'.length = k + 1 := by simp [P', hPlen, k]
      have hle_k : k + 1 ≤ k := Nat.le_findGreatest (P := hasLen)
        (hP'_len ▸ htrail_le P' hP') ⟨w, v, P', hP', hP'_len⟩
      omega
    let Q : G'.Walk u w := P.takeUntil w hw_supp
    have hQ : Q.IsPath := hP.takeUntil hw_supp
    have hnot_edge : s(w, u) ∉ Q.edges := fun hmem ↦ by
      have hQlen1 : Q.length = 1 := hQ.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hmem)
      have hsnd_Q : Q.snd = w := by change Q.getVert 1 = w; rw [← hQlen1, Walk.getVert_length]
      have hsnd_P : P.snd = v₁ := by simp [hP_eq]
      exact hw_ne_v₁ (hsnd_Q.symm.trans ((Walk.snd_takeUntil huwH.ne.symm P hw_supp).trans hsnd_P))
    let Z₀ : G'.Walk w w := Walk.cons huw.symm Q
    have hZ₀ : Z₀.IsCycle := (Walk.cons_isCycle_iff Q huw.symm).mpr ⟨hQ, hnot_edge⟩
    refine ⟨w, Z₀.mapLe hG'_le, hZ₀.mapLe hG'_le, fun e he ↦ ?_⟩
    change e ∈ (Z₀.map (Hom.ofLE hG'_le)).edges at he; rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', heq⟩ := he
    have heG' := Z₀.edges_subset_edgeSet he'; rw [edgeSet_fromEdgeSet] at heG'
    simpa [← heq] using heG'.1

/-- Every Eulerian edge set of odd cardinality in `H` contains the edge set of an odd cycle of `H`.
-/
theorem IsEulerianEdgeSet.exists_odd_cycle_subset {E : Set (Sym2 W)}
    (hE : IsEulerianEdgeSet H E) (hodd : Odd E.ncard) :
    ∃ (z : W) (Z : H.Walk z z), Z.IsCycle ∧ Odd Z.length ∧ {e : Sym2 W | e ∈ Z.edges} ⊆ E := by
  suffices ∀ n : ℕ, ∀ {E : Set (Sym2 W)}, E.ncard = n → IsEulerianEdgeSet H E → Odd E.ncard →
      ∃ (z : W) (Z : H.Walk z z), Z.IsCycle ∧ Odd Z.length ∧ {e : Sym2 W | e ∈ Z.edges} ⊆ E from
    this E.ncard rfl hE hodd
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E hcard hE hodd
    have hne : E.Nonempty := Set.nonempty_of_ncard_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
    obtain ⟨z, Z, hZ, hZsub⟩ := exists_cycle_subset_of_isEulerianEdgeSet hE hne
    by_cases hZodd : Odd Z.length
    · exact ⟨z, Z, hZ, hZodd, hZsub⟩
    · have hZeven : Even Z.length := Nat.not_odd_iff_even.mp hZodd
      let EZ : Set (Sym2 W) := {e : Sym2 W | e ∈ Z.edges}
      have hsd_eq : _root_.symmDiff E EZ = E \ EZ := by
        ext e; simp only [Set.mem_symmDiff, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim id fun h' ↦ False.elim (h'.2 (hZsub h'.1)), Or.inl⟩
      have hE'_eul : IsEulerianEdgeSet H (E \ EZ) :=
        hsd_eq ▸ hE.symmDiff (isEulerianEdgeSet_cycle_edges hZ)
      have hsum : (E \ EZ).ncard + Z.length = E.ncard :=
        ncard_walk_edges_of_isTrail hZ.isTrail ▸ Set.ncard_sdiff_add_ncard_of_subset hZsub hE.1
      have hZ3 : 3 ≤ Z.length := hZ.three_le_length
      obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := hZeven
      obtain ⟨z', Z', hZ', hZ'odd, hZ'sub⟩ :=
        ih (E \ EZ).ncard (by omega) rfl hE'_eul ⟨k - m, by omega⟩
      exact ⟨z', Z', hZ', hZ'odd, hZ'sub.trans Set.sdiff_subset⟩

/-- Every odd-cardinality Eulerian edge set in `H` has cardinality at least `C.length` for any
shortest odd cycle `C` of `H`. -/
theorem IsShortestOddCycle.length_le_ncard_of_odd {w₀ : W} {C : H.Walk w₀ w₀}
    (hC : IsShortestOddCycle C) {E : Set (Sym2 W)}
    (hE : IsEulerianEdgeSet H E) (hodd : Odd E.ncard) : C.length ≤ E.ncard := by
  obtain ⟨_, Z, hZ, hZodd, hZsub⟩ := hE.exists_odd_cycle_subset hodd
  exact (hC.length_le hZ hZodd).trans
    (ncard_walk_edges_of_isTrail hZ.isTrail ▸ Set.ncard_le_ncard hZsub hE.1)

/-- **Eulerian symmetric-difference bound**: for a shortest odd cycle `C` of `H` and Eulerian edge
sets `X, Y` in `H` of the same parity (`X.ncard % 2 = Y.ncard % 2`), setting
`X₁ = X \ {e | e ∈ C.edges}` and `Y₁ = Y \ {e | e ∈ C.edges}`, we have
`Y.ncard ≤ X.ncard + 2 * (Y₁ \ X₁).ncard`. -/
theorem ncard_le_add_two_mul_sdiff_of_isEulerianEdgeSet {w₀ : W} {C : H.Walk w₀ w₀}
    (hC : IsShortestOddCycle C) {X Y : Set (Sym2 W)}
    (hX : IsEulerianEdgeSet H X) (hY : IsEulerianEdgeSet H Y) (hpar : X.ncard % 2 = Y.ncard % 2) :
    Y.ncard ≤ X.ncard +
      2 * ((Y \ {e : Sym2 W | e ∈ C.edges}) \ (X \ {e : Sym2 W | e ∈ C.edges})).ncard := by
  let EC : Set (Sym2 W) := {e : Sym2 W | e ∈ C.edges}
  let X₁ : Set (Sym2 W) := X \ EC; let X₂ : Set (Sym2 W) := X ∩ EC
  let Y₁ : Set (Sym2 W) := Y \ EC; let Y₂ : Set (Sym2 W) := Y ∩ EC
  have hEC_eul : IsEulerianEdgeSet H EC := isEulerianEdgeSet_cycle_edges hC.isCycle
  have hEC_card : EC.ncard = C.length := ncard_walk_edges_of_isTrail hC.isCycle.isTrail
  have hX_split : X₁.ncard + X₂.ncard = X.ncard := ncard_sdiff_add_inter hX.1
  have hY_split : Y₁.ncard + Y₂.ncard = Y.ncard := ncard_sdiff_add_inter hY.1
  have h1 : Y₁.ncard + (symmDiff X₁ Y₁).ncard = X₁.ncard + 2 * (Y₁ \ X₁).ncard :=
    symmDiff_comm Y₁ X₁ ▸ ncard_add_ncard_symmDiff hY.1.sdiff hX.1.sdiff
  have h2 : X₂.ncard + (symmDiff X₂ Y₂).ncard = Y₂.ncard + 2 * (X₂ \ Y₂).ncard :=
    ncard_add_ncard_symmDiff (hX.1.subset Set.inter_subset_left) (hY.1.subset Set.inter_subset_left)
  have hsub_EC : symmDiff X₂ Y₂ ⊆ EC := Set.union_subset
    (Set.sdiff_subset.trans Set.inter_subset_right) (Set.sdiff_subset.trans Set.inter_subset_right)
  have hsd2_eq : symmDiff (symmDiff X₂ Y₂) EC = EC \ symmDiff X₂ Y₂ := by
    ext e; simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun h' ↦ False.elim (h'.2 (hsub_EC h'.1))) id, Or.inr⟩
  have h3 : (symmDiff X₂ Y₂).ncard + (symmDiff (symmDiff X₂ Y₂) EC).ncard = C.length := by
    rw [hsd2_eq, add_comm, Set.ncard_sdiff_add_ncard_of_subset hsub_EC hEC_eul.1, hEC_card]
  let Z : Set (Sym2 W) := symmDiff (symmDiff X Y) EC
  have hZ_part : Z = symmDiff X₁ Y₁ ∪ symmDiff (symmDiff X₂ Y₂) EC := by
    ext e
    simp only [Z, X₁, X₂, Y₁, Y₂, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    by_cases he : e ∈ EC <;> tauto
  have hZ_disj : Disjoint (symmDiff X₁ Y₁) (symmDiff (symmDiff X₂ Y₂) EC) := by
    rw [Set.disjoint_left]; intro e he₁ he₂; rw [hsd2_eq] at he₂
    rcases he₁ with ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> exact h he₂.1
  have hZ_card : Z.ncard = (symmDiff X₁ Y₁).ncard + (symmDiff (symmDiff X₂ Y₂) EC).ncard := by
    rw [hZ_part]; exact Set.ncard_union_eq hZ_disj (hX.1.sdiff.sdiff.union hY.1.sdiff.sdiff)
      (hEC_eul.1.subset (hsd2_eq ▸ Set.sdiff_subset))
  have hsdXY := ncard_symmDiff_add_two_mul_inter hX.1 hY.1
  have hEC_odd : EC.ncard % 2 = 1 := hEC_card ▸ Nat.odd_iff.mp hC.odd_length
  have hZ_ge : C.length ≤ Z.ncard := hC.length_le_ncard_of_odd ((hX.symmDiff hY).symmDiff hEC_eul)
    (odd_ncard_symmDiff_of_mod_two_ne (hX.symmDiff hY).1 hEC_eul.1 (by omega))
  change Y.ncard ≤ X.ncard + 2 * (Y₁ \ X₁).ncard; omega

/-- **Odd-cycle symmetric-difference length bound**: for a shortest odd cycle `C` of `H` and odd
simple cycles `X` and `Y` of `H`,
`Y.length ≤ X.length + 2 * (({e | e ∈ Y.edges} \ {e | e ∈ C.edges}) \
  ({e | e ∈ X.edges} \ {e | e ∈ C.edges})).ncard`. -/
theorem length_le_add_two_mul_sdiff_of_odd_cycle {w₀ u v : W} {C : H.Walk w₀ w₀}
    (hC : IsShortestOddCycle C) {X : H.Walk u u} {Y : H.Walk v v}
    (hX : X.IsCycle) (hXodd : Odd X.length) (hY : Y.IsCycle) (hYodd : Odd Y.length) :
    Y.length ≤ X.length +
      2 * (({e : Sym2 W | e ∈ Y.edges} \ {e : Sym2 W | e ∈ C.edges}) \
        ({e : Sym2 W | e ∈ X.edges} \ {e : Sym2 W | e ∈ C.edges})).ncard := by
  have hEX_card := ncard_walk_edges_of_isTrail hX.isTrail
  have hEY_card := ncard_walk_edges_of_isTrail hY.isTrail
  have hpar : {e : Sym2 W | e ∈ X.edges}.ncard % 2 = {e : Sym2 W | e ∈ Y.edges}.ncard % 2 := by
    rw [hEX_card, hEY_card, Nat.odd_iff.mp hXodd, Nat.odd_iff.mp hYodd]
  have hle := ncard_le_add_two_mul_sdiff_of_isEulerianEdgeSet hC
    (isEulerianEdgeSet_cycle_edges hX) (isEulerianEdgeSet_cycle_edges hY) hpar
  rwa [hEX_card, hEY_card] at hle

end EulerianEdgeSets

/-! ### 3. $C$-Ears and Associated Odd Cycles $\mathfrak{C}(Q)$ -/

section CEars

variable {W : Type*} {H : SimpleGraph W}

/-- A path `Q : H.Walk u v` is a `C`-ear if `Q` is a simple path of length at least `2` whose
distinct endpoints `u, v` lie on `C` and whose strict interior vertices (`Q.support.tail.dropLast`)
do not lie on `C`. -/
def IsCEar {w₀ u v : W} (C : H.Walk w₀ w₀) (Q : H.Walk u v) : Prop :=
  Q.IsPath ∧ 2 ≤ Q.length ∧ u ≠ v ∧ u ∈ C.support ∧ v ∈ C.support ∧
    ∀ x ∈ Q.support.tail.dropLast, x ∉ C.support

/-- Definitional unfolding of `IsCEar`. -/
lemma isCEar_def {w₀ u v : W} (C : H.Walk w₀ w₀) (Q : H.Walk u v) :
    IsCEar C Q ↔ Q.IsPath ∧ 2 ≤ Q.length ∧ u ≠ v ∧ u ∈ C.support ∧ v ∈ C.support ∧
      ∀ x ∈ Q.support.tail.dropLast, x ∉ C.support := Iff.rfl

private lemma support_eq_cons_tail_dropLast_concat {u v : W} {Q : H.Walk u v} (hne : ¬ Q.Nil) :
    Q.support = u :: (Q.support.tail.dropLast ++ [v]) := by
  cases Q with | nil => exact False.elim (hne Walk.Nil.nil) | cons _ R =>
    simp only [Walk.support_cons, List.tail_cons, List.cons.injEq, true_and]
    conv_lhs => rw [← List.dropLast_append_getLast R.support_ne_nil, Walk.getLast_support R]

/-- Support-intersection characterization of `IsCEar`: a path `Q : H.Walk u v` of length at least
`2` with distinct endpoints on `C` is a `C`-ear if and only if every vertex in `Q.support` that
also lies in `C.support` is one of the endpoints `u` or `v`. -/
theorem isCEar_iff {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v} :
    IsCEar C Q ↔ Q.IsPath ∧ 2 ≤ Q.length ∧ u ≠ v ∧ u ∈ C.support ∧ v ∈ C.support ∧
      ∀ x ∈ Q.support, x ∈ C.support → x = u ∨ x = v := by
  refine ⟨fun ⟨hp, hlen, hne, hu, hv, hint⟩ ↦ ⟨hp, hlen, hne, hu, hv, fun x hxQ hxC ↦ ?_⟩,
    fun ⟨hp, hlen, hne, hu, hv, honly⟩ ↦ ⟨hp, hlen, hne, hu, hv, fun x hxint hxC ↦ ?_⟩⟩
  · rw [support_eq_cons_tail_dropLast_concat (Walk.not_nil_of_ne hne), List.mem_cons,
      List.mem_append, List.mem_singleton] at hxQ
    rcases hxQ with rfl | hx_mid | rfl
    · exact Or.inl rfl
    · exact False.elim (hint x hx_mid hxC)
    · exact Or.inr rfl
  · have hnnil : ¬ Q.Nil := Walk.not_nil_of_ne hne
    have hnodup := hp.support_nodup
    rw [support_eq_cons_tail_dropLast_concat hnnil, List.nodup_cons, List.mem_append,
      List.mem_singleton, not_or, List.nodup_append'] at hnodup
    exact (honly x (support_eq_cons_tail_dropLast_concat hnnil ▸
      List.mem_cons_of_mem _ (List.mem_append_left _ hxint)) hxC).elim
      (fun h ↦ hnodup.1.1 (h ▸ hxint)) (fun h ↦ hnodup.2.2.2 hxint (List.mem_singleton.mpr h))

lemma IsCEar.isPath {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v} (hQ : IsCEar C Q) :
    Q.IsPath := hQ.1
lemma IsCEar.two_le_length {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v} (hQ : IsCEar C Q) :
    2 ≤ Q.length := hQ.2.1
lemma IsCEar.ne {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v} (hQ : IsCEar C Q) :
    u ≠ v := hQ.2.2.1
lemma IsCEar.start_mem_support {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) : u ∈ C.support := hQ.2.2.2.1
lemma IsCEar.end_mem_support {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) : v ∈ C.support := hQ.2.2.2.2.1
lemma IsCEar.eq_endpoints_of_mem_support {w₀ u v x : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) (hxQ : x ∈ Q.support) (hxC : x ∈ C.support) : x = u ∨ x = v :=
  (isCEar_iff.mp hQ).2.2.2.2.2 x hxQ hxC

@[simp] lemma isCEar_reverse {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v} :
    IsCEar C Q.reverse ↔ IsCEar C Q := by
  simp only [isCEar_iff, Walk.isPath_reverse_iff, Walk.length_reverse, ne_comm,
    Walk.support_reverse, List.mem_reverse, or_comm (a := _ = v)]; tauto

protected alias ⟨_, IsCEar.reverse⟩ := isCEar_reverse

/-- Every `C`-ear is edge-disjoint from `C`. -/
theorem IsCEar.notMem_edges_cycle {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) {e : Sym2 W} (heQ : e ∈ Q.edges) : e ∉ C.edges := by
  intro heC; induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (Q.adj_of_mem_edges heQ).ne
    have ha := hQ.eq_endpoints_of_mem_support (Q.fst_mem_support_of_mem_edges heQ)
      (C.fst_mem_support_of_mem_edges heC)
    have hb := hQ.eq_endpoints_of_mem_support (Q.snd_mem_support_of_mem_edges heQ)
      (C.snd_mem_support_of_mem_edges heC)
    have huv_eq : s(u, v) = s(a, b) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hab rfl)
    have hlen1 := hQ.isPath.length_eq_one_of_mem_edges (huv_eq ▸ heQ)
    have h2 := hQ.two_le_length; omega

/-- Edge sets `{e | e ∈ Q.edges}` and `{e | e ∈ C.edges}` are disjoint for any `C`-ear `Q`. -/
theorem IsCEar.disjoint_edges {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) : Disjoint {e : Sym2 W | e ∈ Q.edges} {e : Sym2 W | e ∈ C.edges} :=
  Set.disjoint_left.mpr fun _ heQ heC ↦ hQ.notMem_edges_cycle heQ heC

/-- Given an odd cycle `C` and a `C`-ear `Q : H.Walk u v`, `earOddCycle C Q` ($\mathfrak{C}(Q)$) is
the unique odd simple cycle obtained by concatenating `Q` with the arc of `C` between `v` and `u`
whose length parity makes the total cycle length odd. -/
noncomputable def earOddCycle {w₀ u v : W} (C : H.Walk w₀ w₀) (Q : H.Walk u v) : H.Walk u u := by
  classical
  exact if h : u ∈ C.support ∧ v ∈ C.support then
      if Odd (Q.length + ((C.rotate u h.1).dropUntil v
          ((C.mem_support_rotate_iff u h.1).mpr h.2)).length) then
        Q.append ((C.rotate u h.1).dropUntil v ((C.mem_support_rotate_iff u h.1).mpr h.2))
      else
        Q.append ((C.rotate u h.1).takeUntil v ((C.mem_support_rotate_iff u h.1).mpr h.2)).reverse
    else Walk.nil

/-- Definitional unfolding of `earOddCycle` when `u, v ∈ C.support`. -/
lemma earOddCycle_eq_of_mem_support [DecidableEq W] {w₀ u v : W}
    (C : H.Walk w₀ w₀) (Q : H.Walk u v) (hu : u ∈ C.support) (hv : v ∈ C.support) :
    earOddCycle C Q =
      if Odd (Q.length + ((C.rotate u hu).dropUntil v
          ((C.mem_support_rotate_iff u hu).mpr hv)).length) then
        Q.append ((C.rotate u hu).dropUntil v ((C.mem_support_rotate_iff u hu).mpr hv))
      else
        Q.append ((C.rotate u hu).takeUntil v
          ((C.mem_support_rotate_iff u hu).mpr hv)).reverse := by
  cases Subsingleton.elim ‹DecidableEq W› (Classical.typeDecidableEq W)
  unfold earOddCycle; exact dite_eq_left ⟨hu, hv⟩

private lemma isCycle_append_arc_of_isCEar {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) {A : H.Walk v u} (hA : A.IsPath)
    (hA_supp : ∀ x ∈ A.support, x ∈ C.support) : (Q.append A).IsCycle := by
  refine hQ.isPath.isCycle_append hA (List.disjoint_left.mpr fun x hxQ hxA ↦ ?_)
    (Or.inl (Nat.lt_of_lt_of_le one_lt_two hQ.two_le_length))
  have hQ_nodup : (u :: Q.support.tail).Nodup := by
    simpa [Walk.cons_tail_support] using hQ.isPath.support_nodup
  have hA_nodup : (v :: A.support.tail).Nodup := by
    simpa [Walk.cons_tail_support] using hA.support_nodup
  exact (hQ.eq_endpoints_of_mem_support (List.mem_of_mem_tail hxQ)
    (hA_supp x (List.mem_of_mem_tail hxA))).elim
    (fun h ↦ (List.nodup_cons.mp hQ_nodup).1 (h ▸ hxQ))
    (fun h ↦ (List.nodup_cons.mp hA_nodup).1 (h ▸ hxA))

/-- When `C` is a simple cycle and `Q` is a `C`-ear, `earOddCycle C Q` is a simple cycle. -/
theorem IsCEar.earOddCycle_isCycle {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hC : C.IsCycle) (hQ : IsCEar C Q) : (earOddCycle C Q).IsCycle := by
  classical
  rw [earOddCycle_eq_of_mem_support C Q hQ.start_mem_support hQ.end_mem_support]
  have hC' : (C.rotate u hQ.start_mem_support).IsCycle := hC.rotate hQ.start_mem_support
  let hv' := (C.mem_support_rotate_iff u hQ.start_mem_support).mpr hQ.end_mem_support
  split_ifs
  · exact isCycle_append_arc_of_isCEar hQ
      (((C.rotate u hQ.start_mem_support).take_spec hv' ▸ hC').isPath_of_append_right
        (Walk.not_nil_of_ne hQ.ne)) fun x hx ↦ (C.mem_support_rotate_iff u hQ.start_mem_support).mp
        ((C.rotate u hQ.start_mem_support).support_dropUntil_subset_support hv' hx)
  · exact isCycle_append_arc_of_isCEar hQ (hC'.isPath_takeUntil hv').reverse fun x hx ↦
      (C.mem_support_rotate_iff u hQ.start_mem_support).mp
        ((C.rotate u hQ.start_mem_support).support_takeUntil_subset_support hv'
          (List.mem_reverse.mp (Walk.support_reverse _ ▸ hx)))

/-- When `C` is an odd cycle and `Q` is a `C`-ear, `earOddCycle C Q` has odd length. -/
theorem IsCEar.odd_length_earOddCycle {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hCodd : Odd C.length) (hQ : IsCEar C Q) : Odd (earOddCycle C Q).length := by
  classical
  rw [earOddCycle_eq_of_mem_support C Q hQ.start_mem_support hQ.end_mem_support]
  split_ifs with hodd₂
  · rwa [Walk.length_append]
  · rw [Walk.length_append, Walk.length_reverse]
    have hsum := congrArg Walk.length ((C.rotate u hQ.start_mem_support).take_spec
      ((C.mem_support_rotate_iff u hQ.start_mem_support).mpr hQ.end_mem_support))
    rw [Walk.length_append, Walk.length_rotate] at hsum
    obtain ⟨k, hk⟩ := hCodd; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd₂
    exact ⟨Q.length + k - m, by omega⟩

/-- Every edge of a `C`-ear `Q` belongs to `(earOddCycle C Q).edges`. -/
theorem IsCEar.edges_subset_earOddCycle {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) {e : Sym2 W} (he : e ∈ Q.edges) : e ∈ (earOddCycle C Q).edges := by
  classical
  rw [earOddCycle_eq_of_mem_support C Q hQ.start_mem_support hQ.end_mem_support]
  split_ifs <;> simp [Walk.edges_append, he]

/-- The edges of `earOddCycle C Q` outside `C.edges` are precisely the edges of `Q`. -/
theorem IsCEar.edges_earOddCycle_sdiff_eq {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) : {e : Sym2 W | e ∈ (earOddCycle C Q).edges} \ {e : Sym2 W | e ∈ C.edges} =
      {e : Sym2 W | e ∈ Q.edges} := by
  classical
  rw [earOddCycle_eq_of_mem_support C Q hQ.start_mem_support hQ.end_mem_support]
  have hperm : ∀ e, e ∈ (C.rotate u hQ.start_mem_support).edges → e ∈ C.edges :=
    fun e hm ↦ (C.rotate_edges u hQ.start_mem_support).perm.mem_iff.mp hm
  ext e; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; split_ifs
  · rw [Walk.edges_append, List.mem_append]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_right fun hm ↦
        hnot (hperm e ((C.rotate u _).edges_dropUntil_subset_edges _ hm)),
      fun hm ↦ ⟨Or.inl hm, hQ.notMem_edges_cycle hm⟩⟩
  · rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_right fun hm ↦
        hnot (hperm e ((C.rotate u _).edges_takeUntil_subset_edges _ hm)),
      fun hm ↦ ⟨Or.inl hm, hQ.notMem_edges_cycle hm⟩⟩

/-- Upper bound `|\mathfrak{C}(Q)| ≤ |Q| + (|C| - 1)` for any `C`-ear `Q`. -/
theorem IsCEar.length_earOddCycle_le {w₀ u v : W} {C : H.Walk w₀ w₀} {Q : H.Walk u v}
    (hQ : IsCEar C Q) : (earOddCycle C Q).length ≤ Q.length + (C.length - 1) := by
  classical
  rw [earOddCycle_eq_of_mem_support C Q hQ.start_mem_support hQ.end_mem_support]
  have hsum := congrArg Walk.length ((C.rotate u hQ.start_mem_support).take_spec
    ((C.mem_support_rotate_iff u hQ.start_mem_support).mpr hQ.end_mem_support))
  rw [Walk.length_append, Walk.length_rotate] at hsum
  have h1 : ((C.rotate u hQ.start_mem_support).takeUntil v
      ((C.mem_support_rotate_iff u hQ.start_mem_support).mpr hQ.end_mem_support)).length ≠ 0 :=
    fun h0 ↦ hQ.ne (Walk.length_eq_zero_iff.mp h0).eq
  have h2 : ((C.rotate u hQ.start_mem_support).dropUntil v
      ((C.mem_support_rotate_iff u hQ.start_mem_support).mpr hQ.end_mem_support)).length ≠ 0 :=
    fun h0 ↦ hQ.ne.symm (Walk.length_eq_zero_iff.mp h0).eq
  split_ifs
  · rw [Walk.length_append]; omega
  · rw [Walk.length_append, Walk.length_reverse]; omega

/-- If two `C`-ears `Q₁, Q₂ : H.Walk u v` share the same endpoints and length parity, then
`(earOddCycle C Q₂).length + Q₁.length = (earOddCycle C Q₁).length + Q₂.length`. -/
theorem IsCEar.length_earOddCycle_eq_of_endpoints_parity {w₀ u v : W} {C : H.Walk w₀ w₀}
    {Q₁ Q₂ : H.Walk u v} (hQ₁ : IsCEar C Q₁) (hpar : Q₁.length % 2 = Q₂.length % 2) :
    (earOddCycle C Q₂).length + Q₁.length = (earOddCycle C Q₁).length + Q₂.length := by
  classical
  rw [earOddCycle_eq_of_mem_support C Q₁ hQ₁.start_mem_support hQ₁.end_mem_support,
    earOddCycle_eq_of_mem_support C Q₂ hQ₁.start_mem_support hQ₁.end_mem_support]
  split_ifs with h₂ h₁ h₁'
  · simp only [Walk.length_append]; omega
  · exfalso; rw [Nat.odd_iff] at h₂ h₁; omega
  · exfalso; rw [Nat.odd_iff] at h₂ h₁'; omega
  · simp only [Walk.length_append, Walk.length_reverse]; omega

end CEars

/-! ### 4. Ear Surgery Across Adjacent Edges and Edge-Disjoint $C_4$'s -/

section EarPropagation

variable {W : Type*} {H : SimpleGraph W}

private lemma exists_concat_of_mem_edges_end {a x y : W} {L : H.Walk a x} (hL : L.IsPath)
    (he : s(x, y) ∈ L.edges) : ∃ (L' : H.Walk a y) (hadj : H.Adj y x), L = L'.concat hadj := by
  induction L with
  | nil => simp at he
  | @cons u v _ huv R ih =>
    rcases List.mem_cons.mp (Walk.edges_cons huv R ▸ he) with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp at hL
      · cases R with
        | nil => exact ⟨Walk.nil, huv, rfl⟩
        | cons _ _ => simp at hL
    · obtain ⟨R', hadj, rfl⟩ := ih hL.of_cons hmem; exact ⟨Walk.cons huv R', hadj, rfl⟩

private lemma exists_cons_of_mem_edges_start {x b y : W} {R : H.Walk x b} (hR : R.IsPath)
    (he : s(x, y) ∈ R.edges) : ∃ (hadj : H.Adj x y) (R' : H.Walk y b), R = Walk.cons hadj R' := by
  cases R with
  | nil => simp at he
  | @cons _ z _ hxz R' =>
    have hyz : y = z := by simpa using hR.eq_snd_of_mem_edges he
    subst hyz; exact ⟨hxz, R', rfl⟩

private lemma isSubwalk_two_step_of_concat_append {a y₁ x y₂ b : W}
    (L' : H.Walk a y₁) (h₁ : H.Adj y₁ x) (h₂ : H.Adj x y₂) (B : H.Walk y₂ b) :
    (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsSubwalk ((L'.concat h₁).append (Walk.cons h₂ B)) :=
  ⟨L', B, by rw [Walk.concat_eq_append, ← Walk.append_assoc, ← Walk.append_assoc]; simp⟩

private lemma takeUntil_of_eq_concat [DecidableEq W] {a x y₁ y₂ : W}
    {L : H.Walk a x} {L' : H.Walk a y₁} {h : H.Adj y₁ x}
    (hL : L = L'.concat h) (hy₂L : y₂ ∈ L.support) (hy₂L' : y₂ ∈ L'.support) :
    L.takeUntil y₂ hy₂L = L'.takeUntil y₂ hy₂L' := by
  subst hL; have heq := Walk.concat_eq_append L' h; revert hy₂L; rw [heq]; intro hy₂L
  exact Walk.takeUntil_append_of_mem_left L' h.toWalk hy₂L'

private lemma dropUntil_of_eq_cons [DecidableEq W] {x z b y₂ : W}
    {R : H.Walk x b} {R' : H.Walk z b} {h : H.Adj x z}
    (hR : R = Walk.cons h R') (hne : x ≠ y₂) (hy₂R : y₂ ∈ R.support) (hy₂R' : y₂ ∈ R'.support) :
    R.dropUntil y₂ hy₂R = R'.dropUntil y₂ hy₂R' := by subst hR; simp [Walk.dropUntil, hne]

private lemma exists_isCEar_of_adj_oriented {w₀ a b x y₁ y₂ : W}
    {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C) {P : H.Walk a b} (hP : IsCEar C P)
    (he₁P : s(x, y₁) ∈ P.edges) (hbx : b ≠ x) (hby₁ : b ≠ y₁) (hadj₂ : H.Adj x y₂)
    (hy₁₂ : y₁ ≠ y₂) (hy₂ : y₂ ∈ P.support ∨ y₂ ∈ C.support) (he₂C : s(x, y₂) ∉ C.edges) :
    ∃ (u₂ v₂ : W) (Q₂ : H.Walk u₂ v₂), IsCEar C Q₂ ∧ s(x, y₂) ∈ Q₂.edges ∧
      {e : Sym2 W | e ∈ Q₂.edges} ⊆ {e : Sym2 W | e ∈ P.edges} ∪ {s(x, y₂)} ∧
      (∀ z ∈ Q₂.support, z ∈ P.support ∨ z ∈ C.support) ∧
      (((∃ (h₁ : H.Adj y₁ x) (h₂ : H.Adj x y₂),
          (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsSubwalk Q₂) ∨
        (∃ (h₁ : H.Adj y₂ x) (h₂ : H.Adj x y₁),
          (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsSubwalk Q₂)) ∨
        y₁ ∉ {z : W | z ∈ Q₂.support} ∪ {z : W | z ∈ C.support}) := by
  classical
  have hxy₁ : H.Adj x y₁ := P.adj_of_mem_edges he₁P
  have hxP : x ∈ P.support := P.fst_mem_support_of_mem_edges he₁P
  let L : H.Walk a x := P.takeUntil x hxP
  let R : H.Walk x b := P.dropUntil x hxP
  have hLR : L.append R = P := P.take_spec hxP
  have hL_path : L.IsPath := hP.isPath.takeUntil hxP
  have hR_path : R.IsPath := hP.isPath.dropUntil hxP
  have hR_len : 1 ≤ R.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hbx.symm)
  have he₁_LR : s(x, y₁) ∈ L.edges ∨ s(x, y₁) ∈ R.edges := by
    simpa [← hLR, Walk.edges_append] using he₁P
  have hy₁_not_C_of_R : s(x, y₁) ∈ R.edges → y₁ ∉ C.support := fun heR hy₁C ↦ by
    rcases hP.eq_endpoints_of_mem_support (P.snd_mem_support_of_mem_edges he₁P) hy₁C with rfl | rfl
    · exact (hLR ▸ hP.isPath).ne_of_mem_support_of_append hxy₁.ne.symm L.start_mem_support
        (R.snd_mem_support_of_mem_edges heR) rfl
    · exact hby₁ rfl
  by_cases hy₂L : y₂ ∈ L.support
  · let L₁ : H.Walk a y₂ := L.takeUntil y₂ hy₂L
    let Q₂ : H.Walk a b := L₁.append (Walk.cons hadj₂.symm R)
    have hL₁_not_x : x ∉ L₁.support := Walk.endpoint_notMem_support_takeUntil hL_path hy₂L hadj₂.ne
    have hQ₂_supp_eq : Q₂.support = L₁.support ++ R.support := by simp [Q₂, Walk.support_append]
    have hQ₂_nodup : Q₂.support.Nodup := by
      rw [hQ₂_supp_eq, List.nodup_append']
      refine ⟨(hL_path.takeUntil hy₂L).support_nodup, hR_path.support_nodup,
        List.disjoint_left.mpr fun z hzL₁ hzR ↦ ?_⟩
      exact if hzx : z = x then hL₁_not_x (hzx ▸ hzL₁) else
        (hLR ▸ hP.isPath).ne_of_mem_support_of_append hzx
          (L.support_takeUntil_subset_support hy₂L hzL₁) hzR rfl
    have hQ₂_sub_P : ∀ z ∈ Q₂.support, z ∈ P.support := fun z hz ↦ by
      rw [hQ₂_supp_eq, List.mem_append] at hz; rw [← hLR, Walk.mem_support_append_iff]
      exact hz.imp (fun hz₁ ↦ L.support_takeUntil_subset_support hy₂L hz₁) id
    have hQ₂_ear : IsCEar C Q₂ := isCEar_iff.mpr ⟨Walk.IsPath.mk' hQ₂_nodup,
      by simp only [Q₂, Walk.length_append, Walk.length_cons]; omega, hP.ne,
      hP.start_mem_support, hP.end_mem_support,
      fun z hzQ₂ hzC ↦ hP.eq_endpoints_of_mem_support (hQ₂_sub_P z hzQ₂) hzC⟩
    have hQ₂_edges : {e : Sym2 W | e ∈ Q₂.edges} ⊆ {e : Sym2 W | e ∈ P.edges} ∪ {s(x, y₂)} := by
      intro e he
      simp only [Q₂, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
      rcases he with heL₁ | rfl | heR
      · exact Or.inl (hLR ▸ Walk.edges_append L R ▸
          List.mem_append_left _ (L.edges_takeUntil_subset_edges hy₂L heL₁))
      · exact Or.inr Sym2.eq_swap
      · exact Or.inl (hLR ▸ Walk.edges_append L R ▸ List.mem_append_right _ heR)
    refine ⟨a, b, Q₂, hQ₂_ear, by simp [Q₂, Walk.edges_append, Sym2.eq_swap], hQ₂_edges,
      fun z hz ↦ Or.inl (hQ₂_sub_P z hz), ?_⟩
    rcases he₁_LR with he₁L | he₁R
    · right; obtain ⟨L', h_y₁x, hL_eq⟩ := exists_concat_of_mem_edges_end hL_path he₁L
      have hy₂L' : y₂ ∈ L'.support := by
        have hm := hy₂L; rw [hL_eq, Walk.support_concat] at hm; simpa [hadj₂.ne.symm] using hm
      have hL₁_eq : L₁ = L'.takeUntil y₂ hy₂L' := takeUntil_of_eq_concat hL_eq hy₂L hy₂L'
      have hL'_path : L'.IsPath := ((Walk.isPath_concat h_y₁x).mp (hL_eq ▸ hL_path)).1
      have hy₁_not_Q₂ : y₁ ∉ Q₂.support := by
        rw [hQ₂_supp_eq, List.mem_append, not_or]
        exact ⟨hL₁_eq ▸ Walk.endpoint_notMem_support_takeUntil hL'_path hy₂L' hy₁₂,
          fun hy₁R ↦ (hLR ▸ hP.isPath).ne_of_mem_support_of_append hxy₁.ne.symm
            (L.snd_mem_support_of_mem_edges he₁L) hy₁R rfl⟩
      have hy₁_not_C : y₁ ∉ C.support := fun hy₁C ↦ by
        rcases hP.eq_endpoints_of_mem_support (P.snd_mem_support_of_mem_edges he₁P) hy₁C with
          rfl | rfl
        · rw [Walk.nil_iff_support_eq.mp (hL'_path.nil_iff_eq.mpr rfl), List.mem_singleton] at hy₂L'
          exact hy₁₂ hy₂L'.symm
        · exact hby₁ rfl
      exact fun h ↦ h.elim hy₁_not_Q₂ hy₁_not_C
    · left; right; obtain ⟨h_xy₁, R', hR_eq⟩ := exists_cons_of_mem_edges_start hR_path he₁R
      exact ⟨hadj₂.symm, h_xy₁, L₁, R', by rw [← Walk.append_assoc]; simp [Q₂, hR_eq]⟩
  · by_cases hy₂R : y₂ ∈ R.support
    · let R₂ : H.Walk y₂ b := R.dropUntil y₂ hy₂R
      let Q₂ : H.Walk a b := L.append (Walk.cons hadj₂ R₂)
      have hQ₂_supp_eq : Q₂.support = L.support ++ R₂.support := by simp [Q₂, Walk.support_append]
      have hQ₂_nodup : Q₂.support.Nodup := by
        rw [hQ₂_supp_eq, List.nodup_append']
        refine ⟨hL_path.support_nodup, (hR_path.dropUntil hy₂R).support_nodup,
          List.disjoint_left.mpr fun z hzL hzR₂ ↦ ?_⟩
        by_cases hzx : z = x
        · subst hzx; exact (R.take_spec hy₂R ▸ hR_path).ne_of_mem_support_of_append hadj₂.ne
            (R.takeUntil y₂ hy₂R).start_mem_support hzR₂ rfl
        · exact (hLR ▸ hP.isPath).ne_of_mem_support_of_append hzx hzL
            (R.support_dropUntil_subset_support hy₂R hzR₂) rfl
      have hQ₂_sub_P : ∀ z ∈ Q₂.support, z ∈ P.support := fun z hz ↦ by
        rw [hQ₂_supp_eq, List.mem_append] at hz; rw [← hLR, Walk.mem_support_append_iff]
        exact hz.imp id fun hz₂ ↦ R.support_dropUntil_subset_support hy₂R hz₂
      have hQ₂_len2 : 2 ≤ Q₂.length := by
        simp only [Q₂, Walk.length_append, Walk.length_cons]; by_contra hlt2
        have hxa : a = x := (Walk.length_eq_zero_iff.mp (by omega : L.length = 0)).eq
        have hy₂b : y₂ = b := (Walk.length_eq_zero_iff.mp (by omega : R₂.length = 0)).eq
        exact he₂C (hC.mem_edges_of_adj hadj₂ (hxa ▸ hP.start_mem_support)
          (hy₂b.symm ▸ hP.end_mem_support))
      have hQ₂_ear : IsCEar C Q₂ := isCEar_iff.mpr ⟨Walk.IsPath.mk' hQ₂_nodup, hQ₂_len2, hP.ne,
        hP.start_mem_support, hP.end_mem_support,
        fun z hzQ₂ hzC ↦ hP.eq_endpoints_of_mem_support (hQ₂_sub_P z hzQ₂) hzC⟩
      have hQ₂_edges : {e : Sym2 W | e ∈ Q₂.edges} ⊆ {e : Sym2 W | e ∈ P.edges} ∪ {s(x, y₂)} := by
        intro e he
        simp only [Q₂, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
        rcases he with heL | rfl | heR₂
        · exact Or.inl (hLR ▸ Walk.edges_append L R ▸ List.mem_append_left _ heL)
        · exact Or.inr rfl
        · exact Or.inl (hLR ▸ Walk.edges_append L R ▸
            List.mem_append_right _ (R.edges_dropUntil_subset_edges hy₂R heR₂))
      refine ⟨a, b, Q₂, hQ₂_ear, by simp [Q₂, Walk.edges_append], hQ₂_edges,
        fun z hz ↦ Or.inl (hQ₂_sub_P z hz), ?_⟩
      rcases he₁_LR with he₁L | he₁R
      · left; left; obtain ⟨L', h_y₁x, hL_eq⟩ := exists_concat_of_mem_edges_end hL_path he₁L
        exact ⟨h_y₁x, hadj₂, by dsimp only [Q₂]; rw [hL_eq]; exact
          isSubwalk_two_step_of_concat_append L' h_y₁x hadj₂ R₂⟩
      · right; obtain ⟨h_xy₁, R', hR_eq⟩ := exists_cons_of_mem_edges_start hR_path he₁R
        have hy₁_not_L : y₁ ∉ L.support := fun hy₁L ↦
          (hLR ▸ hP.isPath).ne_of_mem_support_of_append hxy₁.ne.symm hy₁L
            (R.snd_mem_support_of_mem_edges he₁R) rfl
        have hy₂R' : y₂ ∈ R'.support := by
          have hm := hy₂R; rw [hR_eq, Walk.support_cons, List.mem_cons] at hm
          exact hm.resolve_left hadj₂.ne.symm
        have hR₂_eq : R₂ = R'.dropUntil y₂ hy₂R' := dropUntil_of_eq_cons hR_eq hadj₂.ne hy₂R hy₂R'
        have hR'_path : R'.IsPath := Walk.IsPath.of_cons (hR_eq ▸ hR_path)
        have hy₁_not_R₂ : y₁ ∉ R₂.support := by
          rw [hR₂_eq]; intro hy₁_mem; cases hR'_cases : R' with
          | nil =>
            rw [hR'_cases, Walk.support_nil, List.mem_singleton] at hy₂R'; exact hy₁₂ hy₂R'.symm
          | @cons _ z _ _ R'' =>
            have hy₂R'' : y₂ ∈ R''.support := by
              have hm := hy₂R'; rw [hR'_cases, Walk.support_cons, List.mem_cons] at hm
              exact hm.resolve_left hy₁₂.symm
            rw [dropUntil_of_eq_cons hR'_cases hy₁₂ hy₂R' hy₂R''] at hy₁_mem
            have hnodup' := (hR'_cases ▸ hR'_path).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (R''.support_dropUntil_subset_support hy₂R'' hy₁_mem)
        have hy₁_not_Q₂ : y₁ ∉ Q₂.support := by
          rw [hQ₂_supp_eq, List.mem_append]; exact not_or.mpr ⟨hy₁_not_L, hy₁_not_R₂⟩
        exact fun h ↦ h.elim hy₁_not_Q₂ (hy₁_not_C_of_R he₁R)
    · have hy₂_not_P : y₂ ∉ P.support := fun hm ↦
        ((Walk.mem_support_append_iff _ _).mp (hLR.symm ▸ hm)).elim hy₂L hy₂R
      have hy₂C : y₂ ∈ C.support := hy₂.resolve_left hy₂_not_P
      let Q₂ : H.Walk a y₂ := L.concat hadj₂
      have hy₂_not_L : y₂ ∉ L.support :=
        fun hm ↦ hy₂_not_P (P.support_takeUntil_subset_support hxP hm)
      have hL_len1 : 1 ≤ L.length := by
        by_contra h0
        have hxa : a = x := (Walk.length_eq_zero_iff.mp (by omega : L.length = 0)).eq
        exact he₂C (hC.mem_edges_of_adj hadj₂ (hxa ▸ hP.start_mem_support) hy₂C)
      have hb_not_L : b ∉ L.support := Walk.endpoint_notMem_support_takeUntil hP.isPath hxP hbx
      have hQ₂_ear : IsCEar C Q₂ := isCEar_iff.mpr ⟨hL_path.concat hy₂_not_L hadj₂,
        by simp [Q₂]; omega, fun h ↦ hy₂_not_P (h ▸ P.start_mem_support), hP.start_mem_support,
        hy₂C, fun z hzQ₂ hzC ↦ by
          simp only [Q₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hzQ₂
          exact hzQ₂.elim (fun hzL ↦ (hP.eq_endpoints_of_mem_support
            (P.support_takeUntil_subset_support hxP hzL) hzC).elim Or.inl
            fun hzb ↦ False.elim (hb_not_L (hzb ▸ hzL))) Or.inr⟩
      have hQ₂_edges : {e : Sym2 W | e ∈ Q₂.edges} ⊆ {e : Sym2 W | e ∈ P.edges} ∪ {s(x, y₂)} := by
        intro e he
        simp only [Q₂, Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at he
        exact he.imp (fun heL ↦ P.edges_takeUntil_subset_edges hxP heL) id
      refine ⟨a, y₂, Q₂, hQ₂_ear, by simp [Q₂, Walk.edges_concat], hQ₂_edges, ?_, ?_⟩
      · intro z hz; simp only [Q₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hzL | rfl
        · exact Or.inl (P.support_takeUntil_subset_support hxP hzL)
        · exact Or.inr hy₂C
      · rcases he₁_LR with he₁L | he₁R
        · left; left; obtain ⟨L', h_y₁x, hL_eq⟩ := exists_concat_of_mem_edges_end hL_path he₁L
          exact ⟨h_y₁x, hadj₂, L', Walk.nil, by
            dsimp only [Q₂]; rw [hL_eq, Walk.concat_eq_append, Walk.concat_eq_append,
              Walk.append_nil, ← Walk.append_assoc]; simp⟩
        · right
          have hy₁_not_L : y₁ ∉ L.support := fun hy₁L ↦
            (hLR ▸ hP.isPath).ne_of_mem_support_of_append hxy₁.ne.symm hy₁L
              (R.snd_mem_support_of_mem_edges he₁R) rfl
          have hy₁_not_Q₂ : y₁ ∉ Q₂.support := by
            simp only [Q₂, Walk.support_concat, List.mem_append, List.mem_singleton]
            exact not_or.mpr ⟨hy₁_not_L, hy₁₂⟩
          exact fun h ↦ h.elim hy₁_not_Q₂ (hy₁_not_C_of_R he₁R)

/-- **Adjacent-edge `C`-ear surgery**: let `C` be a shortest odd cycle of `H`, let `Q₁` be a
`C`-ear containing `s(x, y₁)`, and let `s(x, y₂)` (`y₁ ≠ y₂`) be an adjacent edge of `H` with
`y₂ ∈ {z | z ∈ Q₁.support} ∪ {z | z ∈ C.support}` and `s(x, y₂) ∉ C.edges`. Then there exists a
`C`-ear `Q₂` containing `s(x, y₂)` such that `CyclePrec H (earOddCycle C Q₂) (earOddCycle C Q₁)`,
`{z | z ∈ Q₂.support} ⊆ {z | z ∈ Q₁.support} ∪ {z | z ∈ C.support}`, and either `y₁ - x - y₂` (or
`y₂ - x - y₁`) occurs as a 2-step subwalk of `Q₂` or
`y₁ ∉ {z | z ∈ Q₂.support} ∪ {z | z ∈ C.support}`. -/
theorem exists_isCEar_of_adj_mem_union {w₀ u₁ v₁ x y₁ y₂ : W}
    {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C) {Q₁ : H.Walk u₁ v₁} (hQ₁ : IsCEar C Q₁)
    (he₁ : s(x, y₁) ∈ Q₁.edges) (hadj₂ : H.Adj x y₂) (hy₁₂ : y₁ ≠ y₂)
    (hy₂ : y₂ ∈ {z : W | z ∈ Q₁.support} ∪ {z : W | z ∈ C.support})
    (he₂C : s(x, y₂) ∉ C.edges) :
    ∃ (u₂ v₂ : W) (Q₂ : H.Walk u₂ v₂), IsCEar C Q₂ ∧ s(x, y₂) ∈ Q₂.edges ∧
      CyclePrec H (earOddCycle C Q₂) (earOddCycle C Q₁) ∧
      {z : W | z ∈ Q₂.support} ⊆ {z : W | z ∈ Q₁.support} ∪ {z : W | z ∈ C.support} ∧
      (((∃ (h₁ : H.Adj y₁ x) (h₂ : H.Adj x y₂),
          (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsSubwalk Q₂) ∨
        (∃ (h₁ : H.Adj y₂ x) (h₂ : H.Adj x y₁),
          (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsSubwalk Q₂)) ∨
        y₁ ∉ {z : W | z ∈ Q₂.support} ∪ {z : W | z ∈ C.support}) := by
  classical
  have horient : (v₁ ≠ x ∧ v₁ ≠ y₁) ∨ (u₁ ≠ x ∧ u₁ ≠ y₁) := by
    by_contra hboth; push Not at hboth
    have heq_edge : s(u₁, v₁) = s(x, y₁) := by
      by_cases hvx : v₁ = x
      · subst hvx; exact (hboth.2 fun hux ↦ hQ₁.ne hux) ▸ Sym2.eq_swap
      · have hvy : v₁ = y₁ := hboth.1 hvx; subst hvy
        exact if hux : u₁ = x then hux ▸ rfl else False.elim (hQ₁.ne (hboth.2 hux))
    have hlen1 := hQ₁.isPath.length_eq_one_of_mem_edges (heq_edge ▸ he₁)
    have h2 := hQ₁.two_le_length; omega
  have hprec_of_sdiff : ∀ {u₂ v₂ : W} (Q₂ : H.Walk u₂ v₂),
      IsCEar C Q₂ → {e : Sym2 W | e ∈ Q₂.edges} ⊆ {e : Sym2 W | e ∈ Q₁.edges} ∪ {s(x, y₂)} →
      CyclePrec H (earOddCycle C Q₂) (earOddCycle C Q₁) := fun Q₂ hQ₂ hsub_edges ↦ by
    have hX := hQ₁.earOddCycle_isCycle hC.isCycle
    have hXodd := hQ₁.odd_length_earOddCycle hC.odd_length
    have hY := hQ₂.earOddCycle_isCycle hC.isCycle
    have hbound := length_le_add_two_mul_sdiff_of_odd_cycle hC hX hXodd hY
      (hQ₂.odd_length_earOddCycle hC.odd_length)
    rw [hQ₂.edges_earOddCycle_sdiff_eq, hQ₁.edges_earOddCycle_sdiff_eq] at hbound
    have hsdiff_sub : {e : Sym2 W | e ∈ Q₂.edges} \ {e : Sym2 W | e ∈ Q₁.edges} ⊆ {s(x, y₂)} :=
      fun _ ⟨heQ₂, heQ₁⟩ ↦ (hsub_edges heQ₂).resolve_left heQ₁
    have hncard_le : ({e : Sym2 W | e ∈ Q₂.edges} \ {e : Sym2 W | e ∈ Q₁.edges}).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsdiff_sub (Set.finite_singleton _)
    exact cyclePrec_of_length_le_add_two hX hXodd hY (by omega)
  rcases horient with ⟨hvx, hvy⟩ | ⟨hux, huy⟩
  · obtain ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hEdges, hSupp, hSub⟩ :=
      exists_isCEar_of_adj_oriented hC hQ₁ he₁ hvx hvy hadj₂ hy₁₂ hy₂ he₂C
    exact ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hprec_of_sdiff Q₂ hQ₂ hEdges, hSupp, hSub⟩
  · have hy₂_rev : y₂ ∈ Q₁.reverse.support ∨ y₂ ∈ C.support :=
      hy₂.imp (fun hm ↦ by simpa [Walk.support_reverse] using hm) id
    obtain ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hEdges, hSupp, hSub⟩ :=
      exists_isCEar_of_adj_oriented hC hQ₁.reverse (by simpa using he₁) hux huy
        hadj₂ hy₁₂ hy₂_rev he₂C
    exact ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂,
      hprec_of_sdiff Q₂ hQ₂ (fun _ he ↦ (hEdges he).imp (fun hm ↦ by simpa using hm) id),
      fun z hz ↦ (hSupp z hz).imp (fun hm ↦ by simpa [Walk.support_reverse] using hm) id, hSub⟩

private lemma exists_oriented_subwalk_of_mem_edges {u v a b : W} {Q : H.Walk u v}
    (he : s(a, b) ∈ Q.edges) :
    (∃ (A : H.Walk u a) (hadj : H.Adj a b) (B : H.Walk b v), Q = A.append (Walk.cons hadj B)) ∨
    (∃ (A : H.Walk u b) (hadj : H.Adj b a) (B : H.Walk a v), Q = A.append (Walk.cons hadj B)) := by
  induction Q with
  | nil => simp at he
  | @cons x y _ hxy R ih =>
    rcases List.mem_cons.mp (Walk.edges_cons hxy R ▸ he) with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Walk.nil, hxy, R, rfl⟩
      · exact Or.inr ⟨Walk.nil, hxy, R, rfl⟩
    · exact (ih hmem).imp (fun ⟨A, hadj, B, h⟩ ↦ ⟨Walk.cons hxy A, hadj, B, by simp [h]⟩)
        (fun ⟨A, hadj, B, h⟩ ↦ ⟨Walk.cons hxy A, hadj, B, by simp [h]⟩)

private lemma detour_edge_isCEar_oriented {w₀ u v a b z₁ z₂ : W}
    {C : H.Walk w₀ w₀} (hC : C.IsCycle) (hCodd : Odd C.length) {Q : H.Walk u v} (hQ : IsCEar C Q)
    (A : H.Walk u a) (hadj : H.Adj a b) (B : H.Walk b v) (hQ_eq : Q = A.append (Walk.cons hadj B))
    (ha₁ : H.Adj a z₁) (h₁₂ : H.Adj z₁ z₂) (h₂b : H.Adj z₂ b) (hz₁Q : z₁ ∉ Q.support)
    (hz₂Q : z₂ ∉ Q.support) (hz₁C : z₁ ∉ C.support) (hz₂C : z₂ ∉ C.support) :
    let Q' : H.Walk u v := A.append (Walk.cons ha₁ (Walk.cons h₁₂ (Walk.cons h₂b B)))
    IsCEar C Q' ∧ s(z₁, z₂) ∈ Q'.edges ∧ s(z₂, b) ∈ Q'.edges ∧ s(a, z₁) ∈ Q'.edges ∧
      CyclePrec H (earOddCycle C Q') (earOddCycle C Q) := by
  intro Q'
  have hQ_supp : Q.support = A.support ++ B.support := by simp [hQ_eq, Walk.support_append]
  have hAB := List.nodup_append'.mp (hQ_supp ▸ hQ.isPath.support_nodup)
  have hQ'_supp : Q'.support = A.support ++ (z₁ :: z₂ :: B.support) := by
    simp [Q', Walk.support_append]
  have hQ'_nodup : Q'.support.Nodup := by
    rw [hQ'_supp, List.nodup_append']
    have hz₁B : z₁ ∉ B.support := fun hm ↦ hz₁Q (hQ_supp ▸ List.mem_append_right _ hm)
    have hz₂B : z₂ ∉ B.support := fun hm ↦ hz₂Q (hQ_supp ▸ List.mem_append_right _ hm)
    refine ⟨hAB.1, List.nodup_cons.mpr ⟨by simp [h₁₂.ne, hz₁B],
      List.nodup_cons.mpr ⟨hz₂B, hAB.2.1⟩⟩, List.disjoint_left.mpr fun w hwA hwz ↦ ?_⟩
    rcases List.mem_cons.mp hwz with rfl | hwz'
    · exact hz₁Q (hQ_supp ▸ List.mem_append_left _ hwA)
    · exact (List.mem_cons.mp hwz').elim (fun h ↦ hz₂Q (hQ_supp ▸ List.mem_append_left _ (h ▸ hwA)))
        (hAB.2.2 hwA)
  have hQ'_len : Q'.length = Q.length + 2 := by
    simp only [Q', hQ_eq, Walk.length_append, Walk.length_cons]; omega
  have hQ'_ear : IsCEar C Q' := isCEar_iff.mpr ⟨Walk.IsPath.mk' hQ'_nodup,
    by have := hQ.two_le_length; omega, hQ.ne, hQ.start_mem_support, hQ.end_mem_support,
    fun w hwQ' hwC ↦ by
      rw [hQ'_supp, List.mem_append, List.mem_cons, List.mem_cons] at hwQ'
      rcases hwQ' with hwA | rfl | rfl | hwB
      · exact hQ.eq_endpoints_of_mem_support (hQ_supp ▸ List.mem_append_left _ hwA) hwC
      · exact False.elim (hz₁C hwC)
      · exact False.elim (hz₂C hwC)
      · exact hQ.eq_endpoints_of_mem_support (hQ_supp ▸ List.mem_append_right _ hwB) hwC⟩
  have hlen_ear := hQ.length_earOddCycle_eq_of_endpoints_parity (Q₂ := Q') (by omega)
  have hprec : CyclePrec H (earOddCycle C Q') (earOddCycle C Q) := cyclePrec_of_length_le_add_two
    (hQ.earOddCycle_isCycle hC) (hQ.odd_length_earOddCycle hCodd)
    (hQ'_ear.earOddCycle_isCycle hC) (by omega)
  refine ⟨hQ'_ear, ?_, ?_, ?_, hprec⟩ <;> simp [Q', Walk.edges_append]

private lemma substitute_mid_isCEar_oriented {w₀ u v a m₁ m₂ b : W}
    {C : H.Walk w₀ w₀} (hC : C.IsCycle) {Q : H.Walk u v} (hQ : IsCEar C Q)
    (A : H.Walk u a) (h₁ : H.Adj a m₁) (h₂ : H.Adj m₁ b) (B : H.Walk b v)
    (hQ_eq : Q = (A.append (Walk.cons h₁ (Walk.cons h₂ Walk.nil))).append B)
    (h₁' : H.Adj a m₂) (h₂' : H.Adj m₂ b) (hm₂Q : m₂ ∉ Q.support) (hm₂C : m₂ ∉ C.support) :
    let Q' : H.Walk u v := A.append (Walk.cons h₁' (Walk.cons h₂' B))
    IsCEar C Q' ∧ s(a, m₂) ∈ Q'.edges ∧ s(m₂, b) ∈ Q'.edges ∧
      CyclePrec H (earOddCycle C Q') (earOddCycle C Q) := by
  intro Q'
  have hQ_eq' : Q = A.append (Walk.cons h₁ (Walk.cons h₂ B)) := by
    rw [hQ_eq, ← Walk.append_assoc]; simp
  have hQ_supp : Q.support = A.support ++ (m₁ :: B.support) := by simp [hQ_eq', Walk.support_append]
  have hQ'_supp : Q'.support = A.support ++ (m₂ :: B.support) := by simp [Q', Walk.support_append]
  have hAB := List.nodup_append'.mp (hQ_supp ▸ hQ.isPath.support_nodup)
  have hQ'_nodup : Q'.support.Nodup := by
    rw [hQ'_supp, List.nodup_append']
    have hm₂B : m₂ ∉ B.support :=
      fun hm ↦ hm₂Q (hQ_supp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    refine ⟨hAB.1, List.nodup_cons.mpr ⟨hm₂B, (List.nodup_cons.mp hAB.2.1).2⟩,
      List.disjoint_left.mpr fun w hwA hwmB ↦ ?_⟩
    exact (List.mem_cons.mp hwmB).elim (fun h ↦ hm₂Q (hQ_supp ▸ List.mem_append_left _ (h ▸ hwA)))
      fun hwB ↦ hAB.2.2 hwA (List.mem_cons_of_mem _ hwB)
  have hQ'_len : Q'.length = Q.length := by simp [Q', hQ_eq', Walk.length_append]
  have hQ'_ear : IsCEar C Q' := isCEar_iff.mpr ⟨Walk.IsPath.mk' hQ'_nodup,
    hQ'_len ▸ hQ.two_le_length, hQ.ne, hQ.start_mem_support, hQ.end_mem_support, fun w hwQ' hwC ↦ by
      rw [hQ'_supp, List.mem_append, List.mem_cons] at hwQ'
      rcases hwQ' with hwA | rfl | hwB
      · exact hQ.eq_endpoints_of_mem_support (hQ_supp ▸ List.mem_append_left _ hwA) hwC
      · exact False.elim (hm₂C hwC)
      · exact hQ.eq_endpoints_of_mem_support
          (hQ_supp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hwB)) hwC⟩
  have hlen_ear := hQ.length_earOddCycle_eq_of_endpoints_parity (Q₂ := Q') (by omega)
  have hprec : CyclePrec H (earOddCycle C Q') (earOddCycle C Q) :=
    cyclePrec_of_length_le (hQ.earOddCycle_isCycle hC) (by omega)
  refine ⟨hQ'_ear, ?_, ?_, hprec⟩ <;> simp [Q', Walk.edges_append]

private lemma exists_isCEar_of_adj_c4_disjoint {w₀ u₁ v₁ x₁ x₂ x₃ x₄ : W}
    {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C)
    (h₁₂ : H.Adj x₁ x₂) (h₂₃ : H.Adj x₂ x₃) (h₃₄ : H.Adj x₃ x₄) (h₄₁ : H.Adj x₄ x₁)
    (h13 : x₁ ≠ x₃) (h24 : x₂ ≠ x₄) (he₂C : s(x₂, x₃) ∉ C.edges) (he₄C : s(x₁, x₄) ∉ C.edges)
    {Q₁ : H.Walk u₁ v₁} (hQ₁ : IsCEar C Q₁) (he₁Q : s(x₁, x₂) ∈ Q₁.edges) :
    ∃ (u₂ v₂ : W) (Q₂ : H.Walk u₂ v₂),
      IsCEar C Q₂ ∧ s(x₂, x₃) ∈ Q₂.edges ∧ CyclePrec H (earOddCycle C Q₂) (earOddCycle C Q₁) := by
  let S : Set W := {z : W | z ∈ Q₁.support} ∪ {z : W | z ∈ C.support}
  by_cases hx₃S : x₃ ∈ S
  · obtain ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hprec, _, _⟩ :=
      exists_isCEar_of_adj_mem_union hC hQ₁ (Sym2.eq_swap ▸ he₁Q) h₂₃ h13 hx₃S he₂C
    exact ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hprec⟩
  · by_cases hx₄S : x₄ ∈ S
    · obtain ⟨u₄, v₄, Q₄, hQ₄, he₄Q₄, hprec₄, hQ₄_sub, hsub_or_not⟩ :=
        exists_isCEar_of_adj_mem_union hC hQ₁ he₁Q h₄₁.symm h24 hx₄S he₄C
      have hx₃Q₄ : x₃ ∉ Q₄.support := fun hm ↦ hx₃S (hQ₄_sub hm)
      have hx₃C : x₃ ∉ C.support := fun hm ↦ hx₃S (Or.inr hm)
      rcases hsub_or_not with (⟨h_a, h_b, A, B, hQ₄_eq⟩ | ⟨h_a, h_b, A, B, hQ₄_eq⟩) | hx₂_not
      · obtain ⟨hQ₂, he₂Q₂, _, hprec₂₄⟩ := substitute_mid_isCEar_oriented hC.isCycle hQ₄ A h_a h_b B
          hQ₄_eq h₂₃ h₃₄ hx₃Q₄ hx₃C
        exact ⟨u₄, v₄, _, hQ₂, he₂Q₂, hprec₂₄.trans hprec₄⟩
      · obtain ⟨hQ₂, _, he₂Q₂, hprec₂₄⟩ := substitute_mid_isCEar_oriented hC.isCycle hQ₄ A h_a h_b B
          hQ₄_eq h₃₄.symm h₂₃.symm hx₃Q₄ hx₃C
        exact ⟨u₄, v₄, _, hQ₂, Sym2.eq_swap ▸ he₂Q₂, hprec₂₄.trans hprec₄⟩
      · rcases exists_oriented_subwalk_of_mem_edges he₄Q₄ with
          ⟨A, hadj, B, hQ₄_eq⟩ | ⟨A, hadj, B, hQ₄_eq⟩
        · obtain ⟨hQ₂, he₂Q₂, _, _, hprec₂₄⟩ := detour_edge_isCEar_oriented hC.isCycle hC.odd_length
            hQ₄ A hadj B hQ₄_eq h₁₂ h₂₃ h₃₄ (fun hm ↦ hx₂_not (Or.inl hm)) hx₃Q₄
            (fun hm ↦ hx₂_not (Or.inr hm)) hx₃C
          exact ⟨u₄, v₄, _, hQ₂, he₂Q₂, hprec₂₄.trans hprec₄⟩
        · obtain ⟨hQ₂, he₂Q₂, _, _, hprec₂₄⟩ := detour_edge_isCEar_oriented hC.isCycle hC.odd_length
            hQ₄ A hadj B hQ₄_eq h₃₄.symm h₂₃.symm h₁₂.symm hx₃Q₄ (fun hm ↦ hx₂_not (Or.inl hm))
            hx₃C (fun hm ↦ hx₂_not (Or.inr hm))
          exact ⟨u₄, v₄, _, hQ₂, Sym2.eq_swap ▸ he₂Q₂, hprec₂₄.trans hprec₄⟩
    · rcases exists_oriented_subwalk_of_mem_edges he₁Q with
        ⟨A, hadj, B, hQ₁_eq⟩ | ⟨A, hadj, B, hQ₁_eq⟩
      · obtain ⟨hQ₂, _, he₂Q₂, _, hprec⟩ := detour_edge_isCEar_oriented hC.isCycle hC.odd_length hQ₁
          A hadj B hQ₁_eq h₄₁.symm h₃₄.symm h₂₃.symm (fun hm ↦ hx₄S (Or.inl hm))
          (fun hm ↦ hx₃S (Or.inl hm)) (fun hm ↦ hx₄S (Or.inr hm)) (fun hm ↦ hx₃S (Or.inr hm))
        exact ⟨u₁, v₁, _, hQ₂, Sym2.eq_swap ▸ he₂Q₂, hprec⟩
      · obtain ⟨hQ₂, _, _, he₂Q₂, hprec⟩ := detour_edge_isCEar_oriented hC.isCycle hC.odd_length hQ₁
          A hadj B hQ₁_eq h₂₃ h₃₄ h₄₁ (fun hm ↦ hx₃S (Or.inl hm)) (fun hm ↦ hx₄S (Or.inl hm))
          (fun hm ↦ hx₃S (Or.inr hm)) (fun hm ↦ hx₄S (Or.inr hm))
        exact ⟨u₁, v₁, _, hQ₂, he₂Q₂, hprec⟩

private lemma exists_rotated_c4_vertices {d₀ d₁ d₂ d₃ : W} {e₀ : Sym2 W}
    (h₀₁ : H.Adj d₀ d₁) (h₁₂ : H.Adj d₁ d₂) (h₂₃ : H.Adj d₂ d₃) (h₃₀ : H.Adj d₃ d₀)
    (h02 : d₀ ≠ d₂) (h13 : d₁ ≠ d₃)
    (he₀ : e₀ ∈ ({s(d₀, d₁), s(d₁, d₂), s(d₂, d₃), s(d₃, d₀)} : Set (Sym2 W))) :
    ∃ a₀ a₁ a₂ a₃ : W, H.Adj a₀ a₁ ∧ H.Adj a₁ a₂ ∧ H.Adj a₂ a₃ ∧ H.Adj a₃ a₀ ∧
      a₀ ≠ a₂ ∧ a₁ ≠ a₃ ∧ e₀ = s(a₀, a₁) ∧
      ({s(a₀, a₁), s(a₁, a₂), s(a₂, a₃), s(a₃, a₀)} : Set (Sym2 W)) =
        {s(d₀, d₁), s(d₁, d₂), s(d₂, d₃), s(d₃, d₀)} := by
  rcases he₀ with rfl | rfl | rfl | rfl
  · exact ⟨d₀, d₁, d₂, d₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, rfl, rfl⟩
  · exact ⟨d₁, d₂, d₃, d₀, h₁₂, h₂₃, h₃₀, h₀₁, h13, h02.symm, rfl,
      by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
  · exact ⟨d₂, d₃, d₀, d₁, h₂₃, h₃₀, h₀₁, h₁₂, h02.symm, h13.symm, rfl,
      by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
  · exact ⟨d₃, d₀, d₁, d₂, h₃₀, h₀₁, h₁₂, h₂₃, h13.symm, h02, rfl,
      by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩

/-- **Edge-to-edge `C`-ear propagation across an edge-disjoint $C_4$**: if `C` is a shortest odd
cycle of `H`, `D` is a 4-cycle of `H` edge-disjoint from `C`, `e₁` and `e₂` are distinct edges of
`D`, and `Q₁` is a `C`-ear containing `e₁`, then there exists a `C`-ear `Q₂` containing `e₂` with
`CyclePrec H (earOddCycle C Q₂) (earOddCycle C Q₁)`. -/
theorem exists_isCEar_of_mem_c4_disjoint {w₀ d₀ u₁ v₁ : W} {e₁ e₂ : Sym2 W}
    {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C) {D : H.Walk d₀ d₀} (hD : D.IsCycle)
    (hDlen : D.length = 4) (hDC : Disjoint {e : Sym2 W | e ∈ D.edges} {e : Sym2 W | e ∈ C.edges})
    (he₁D : e₁ ∈ D.edges) (he₂D : e₂ ∈ D.edges) (he₁₂ : e₁ ≠ e₂)
    {Q₁ : H.Walk u₁ v₁} (hQ₁ : IsCEar C Q₁) (he₁Q : e₁ ∈ Q₁.edges) :
    ∃ (u₂ v₂ : W) (Q₂ : H.Walk u₂ v₂),
      IsCEar C Q₂ ∧ e₂ ∈ Q₂.edges ∧ CyclePrec H (earOddCycle C Q₂) (earOddCycle C Q₁) := by
  obtain ⟨d₁, d₂, d₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, rfl⟩ := isCycle_length_four_iff.mp ⟨hD, hDlen⟩
  obtain ⟨a₀, a₁, a₂, a₃, ha₀₁, ha₁₂, ha₂₃, ha₃₀, ha02, ha13, rfl, hset_eq⟩ :=
    exists_rotated_c4_vertices h₀₁ h₁₂ h₂₃ h₃₀ h02 h13 (by simpa using he₁D)
  have hdisj : ∀ g ∈ ({s(a₀, a₁), s(a₁, a₂), s(a₂, a₃), s(a₃, a₀)} : Set (Sym2 W)),
      g ∉ C.edges := fun g hg ↦
    Set.disjoint_left.mp hDC (by simpa using (Set.ext_iff.mp hset_eq g).mp hg)
  have he₂_set : e₂ ∈ ({s(a₀, a₁), s(a₁, a₂), s(a₂, a₃), s(a₃, a₀)} : Set (Sym2 W)) :=
    (Set.ext_iff.mp hset_eq e₂).mpr (by simpa using he₂D)
  rcases he₂_set with rfl | rfl | rfl | rfl
  · exact False.elim (he₁₂ rfl)
  · exact exists_isCEar_of_adj_c4_disjoint hC ha₀₁ ha₁₂ ha₂₃ ha₃₀ ha02 ha13 (hdisj _ (by simp))
      (Sym2.eq_swap ▸ hdisj _ (by simp)) hQ₁ he₁Q
  · obtain ⟨u', v', Q', hQ', he'Q', hprec₁⟩ := exists_isCEar_of_adj_c4_disjoint hC ha₀₁ ha₁₂ ha₂₃
      ha₃₀ ha02 ha13 (hdisj _ (by simp)) (Sym2.eq_swap ▸ hdisj _ (by simp)) hQ₁ he₁Q
    obtain ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hprec₂⟩ := exists_isCEar_of_adj_c4_disjoint hC ha₁₂ ha₂₃ ha₃₀
      ha₀₁ ha13 ha02.symm (hdisj _ (by simp)) (Sym2.eq_swap ▸ hdisj _ (by simp)) hQ' he'Q'
    exact ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hprec₂.trans hprec₁⟩
  · obtain ⟨u₂, v₂, Q₂, hQ₂, he₂Q₂, hprec⟩ := exists_isCEar_of_adj_c4_disjoint hC ha₀₁.symm
      ha₃₀.symm ha₂₃.symm ha₁₂.symm ha13 ha02 (Sym2.eq_swap ▸ hdisj _ (by simp))
      (hdisj _ (by simp)) hQ₁ (Sym2.eq_swap ▸ he₁Q)
    exact ⟨u₂, v₂, Q₂, hQ₂, Sym2.eq_swap ▸ he₂Q₂, hprec⟩

/-! ### 5. Base-Case Ear Construction and Short Odd Cycles in $C_4$-Closures -/

private lemma isCEar_two_step {w₀ a b c : W} {C : H.Walk w₀ w₀} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hac : a ≠ c) (haC : a ∈ C.support) (hbC : b ∉ C.support) (hcC : c ∈ C.support) :
    IsCEar C (Walk.cons hab (Walk.cons hbc Walk.nil)) :=
  isCEar_iff.mpr ⟨by rw [Walk.isPath_def]; simp [hab.ne, hbc.ne, hac], by simp, hac, haC, hcC,
    fun x hx hxC ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hbC hxC)
      · exact Or.inr rfl⟩

private lemma isCEar_three_step {w₀ a b c d : W} {C : H.Walk w₀ w₀}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (haC : a ∈ C.support) (hbC : b ∉ C.support) (hcC : c ∉ C.support) (hdC : d ∈ C.support) :
    IsCEar C (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))) :=
  isCEar_iff.mpr ⟨by rw [Walk.isPath_def]; simp [hab.ne, hbc.ne, hcd.ne, hac, had, hbd], by simp,
    had, haC, hdC, fun x hx hxC ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hbC hxC)
      · exact False.elim (hcC hxC)
      · exact Or.inr rfl⟩

private lemma exists_base_isCEar_of_inSameC4 {w₀ : W} {e₀ e₁ : Sym2 W}
    {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C)
    (he₀C : e₀ ∈ C.edges) (he₁_notC : e₁ ∉ C.edges) (hsame : InSameC4 H e₀ e₁) :
    ∃ (u₁ v₁ : W) (Q₁ : H.Walk u₁ v₁),
      IsCEar C Q₁ ∧ e₁ ∈ Q₁.edges ∧ CyclePrec H (earOddCycle C Q₁) C := by
  obtain ⟨x₀, x₁, x₂, x₃, hx₀₁, hx₁₂, hx₂₃, hx₃₀, hx02, hx13, he₀_x, he₁_x⟩ :=
    inSameC4_iff_exists_four_vertices.mp hsame
  obtain ⟨d₀, d₁, d₂, d₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, rfl, hset_eq⟩ :=
    exists_rotated_c4_vertices hx₀₁ hx₁₂ hx₂₃ hx₃₀ hx02 hx13 he₀_x
  have he₁ : e₁ ∈ ({s(d₀, d₁), s(d₁, d₂), s(d₂, d₃), s(d₃, d₀)} : Set (Sym2 W)) :=
    (Set.ext_iff.mp hset_eq e₁).mpr he₁_x
  have hd₀C : d₀ ∈ C.support := C.fst_mem_support_of_mem_edges he₀C
  have hd₁C : d₁ ∈ C.support := C.snd_mem_support_of_mem_edges he₀C
  have hprec_of_le3 : ∀ {u v : W} (Q : H.Walk u v), IsCEar C Q → Q.length ≤ 3 →
      CyclePrec H (earOddCycle C Q) C := fun Q hQ hlen3 ↦ by
    have hle := hQ.length_earOddCycle_le; have hC3 := hC.isCycle.three_le_length
    exact cyclePrec_of_length_le_add_two hC.isCycle hC.odd_length
      (hQ.earOddCycle_isCycle hC.isCycle) (by omega)
  have hadj_case : ∀ {a b c d : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
      (hda : H.Adj d a) (hac : a ≠ c) (hbd : b ≠ d), a ∈ C.support → b ∈ C.support →
      s(b, c) ∉ C.edges → ∃ (u₁ v₁ : W) (Q₁ : H.Walk u₁ v₁),
        IsCEar C Q₁ ∧ s(b, c) ∈ Q₁.edges ∧ CyclePrec H (earOddCycle C Q₁) C := by
    intro a b c d hab hbc hcd hda hac hbd haC hbC hbc_notC
    have hc_notC : c ∉ C.support := fun hm ↦ hbc_notC (hC.mem_edges_of_adj hbc hbC hm)
    by_cases hdC : d ∈ C.support
    · let Q₁ := Walk.cons hbc (Walk.cons hcd Walk.nil)
      have hQ₁ := isCEar_two_step hbc hcd hbd hbC hc_notC hdC
      exact ⟨b, d, Q₁, hQ₁, by simp [Q₁], hprec_of_le3 Q₁ hQ₁ (by simp [Q₁])⟩
    · let Q₁ := Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil))
      have hQ₁ := isCEar_three_step hbc hcd hda hbd hab.ne.symm hac.symm hbC hc_notC hdC haC
      exact ⟨b, a, Q₁, hQ₁, by simp [Q₁], hprec_of_le3 Q₁ hQ₁ (by simp [Q₁])⟩
  rcases he₁ with rfl | rfl | rfl | rfl
  · exact False.elim (he₁_notC he₀C)
  · exact hadj_case h₀₁ h₁₂ h₂₃ h₃₀ h02 h13 hd₀C hd₁C he₁_notC
  · by_cases hd₂C : d₂ ∈ C.support
    · have hd₃_notC : d₃ ∉ C.support := fun hm ↦ he₁_notC (hC.mem_edges_of_adj h₂₃ hd₂C hm)
      let Q₁ := Walk.cons h₂₃ (Walk.cons h₃₀ Walk.nil)
      have hQ₁ := isCEar_two_step h₂₃ h₃₀ h02.symm hd₂C hd₃_notC hd₀C
      exact ⟨d₂, d₀, Q₁, hQ₁, by simp [Q₁], hprec_of_le3 Q₁ hQ₁ (by simp [Q₁])⟩
    · by_cases hd₃C : d₃ ∈ C.support
      · let Q₁ := Walk.cons h₁₂ (Walk.cons h₂₃ Walk.nil)
        have hQ₁ := isCEar_two_step h₁₂ h₂₃ h13 hd₁C hd₂C hd₃C
        exact ⟨d₁, d₃, Q₁, hQ₁, by simp [Q₁], hprec_of_le3 Q₁ hQ₁ (by simp [Q₁])⟩
      · let Q₁ := Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₀ Walk.nil))
        have hQ₁ := isCEar_three_step h₁₂ h₂₃ h₃₀ h13 h₀₁.ne.symm h02.symm hd₁C hd₂C hd₃C hd₀C
        exact ⟨d₁, d₀, Q₁, hQ₁, by simp [Q₁], hprec_of_le3 Q₁ hQ₁ (by simp [Q₁])⟩
  · obtain ⟨u₁, v₁, Q₁, hQ₁, he₁Q, hprec⟩ :=
      hadj_case h₀₁.symm h₃₀.symm h₂₃.symm h₁₂.symm h13 h02 hd₁C hd₀C (Sym2.eq_swap ▸ he₁_notC)
    exact ⟨u₁, v₁, Q₁, hQ₁, Sym2.eq_swap ▸ he₁Q, hprec⟩

private lemma exists_chain_of_reflTransGen {a b : Sym2 W}
    (hrt : Relation.ReflTransGen (InSameC4 H) a b) :
    ∃ (n : ℕ) (seq : ℕ → Sym2 W),
      seq 0 = a ∧ seq n = b ∧ ∀ i < n, InSameC4 H (seq i) (seq (i + 1)) := by
  induction hrt with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | @tail x y _ hxy ih =>
    obtain ⟨n, seq, h0, hn, hstep⟩ := ih
    let seq' : ℕ → Sym2 W := fun k ↦ if k ≤ n then seq k else y
    refine ⟨n + 1, seq', by simp [seq', h0], by simp [seq'], fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · dsimp only [seq']; rw [ite_eq_left (by omega : i ≤ n), ite_eq_left (by omega : i + 1 ≤ n)]
      exact hstep i hlt
    · dsimp only [seq']; rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ i + 1 ≤ i), hn]
      exact hxy

/-- **Short odd cycles across $C_4$-closures**: fix `2 ≤ r` and suppose `H` is $C_{2r+1}$-free.
Let `C` be a shortest odd cycle of `H` with `C.length < 2 * r + 1` and let `f ∈ C.edges`. Then
every edge `e ∈ c4Closure H f` lies on a simple odd cycle `X` of `H` of length `< 2 * r + 1`
sharing at least one vertex with `C`. -/
theorem exists_short_odd_cycle_of_mem_c4Closure {r : ℕ} (hr : 2 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    {w₀ : W} {C : H.Walk w₀ w₀} (hC : IsShortestOddCycle C) (hClt : C.length < 2 * r + 1)
    {f e : Sym2 W} (hf : f ∈ C.edges) (he : e ∈ c4Closure H f) :
    ∃ (z : W) (X : H.Walk z z), X.IsCycle ∧ Odd X.length ∧ X.length < 2 * r + 1 ∧ e ∈ X.edges ∧
      ∃ u ∈ C.support, u ∈ X.support := by
  classical
  by_cases heC : e ∈ C.edges
  · exact ⟨w₀, C, hC.isCycle, hC.odd_length, hClt, heC, w₀, C.start_mem_support,
      C.start_mem_support⟩
  · obtain ⟨_, hrt⟩ := c4Equiv_iff_reflTransGen.mp (mem_c4Closure_iff.mp he)
    let isChain : ℕ → Prop := fun m ↦
      ∃ seq : ℕ → Sym2 W, seq 0 ∈ C.edges ∧ seq m = e ∧ ∀ i < m, InSameC4 H (seq i) (seq (i + 1))
    have hex : ∃ m : ℕ, isChain m := by
      obtain ⟨n, seq, h0, hn, hstep⟩ := exists_chain_of_reflTransGen hrt
      exact ⟨n, seq, h0 ▸ hf, hn, hstep⟩
    have hspec : isChain (Nat.find hex) := Nat.find_spec hex
    have hmin : ∀ m' < Nat.find hex, ¬ isChain m' := fun m' hm' ↦ Nat.find_min hex hm'
    generalize Nat.find hex = m at hspec hmin
    obtain ⟨seq, he₀, hem, hstep⟩ := hspec
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      exact heC ((hm0 ▸ hem) ▸ he₀)
    have hnot_C : ∀ j, 1 ≤ j → j ≤ m → seq j ∉ C.edges := fun j hj1 hjm hmem ↦
      hmin (m - j) (by omega) ⟨fun k ↦ seq (j + k), by simpa using hmem,
        by dsimp only; rw [Nat.add_sub_of_le hjm, hem], fun k hk ↦ by
          dsimp only; rw [(by omega : j + (k + 1) = j + k + 1)]; exact hstep (j + k) (by omega)⟩
    have hne_adj : ∀ i < m, seq i ≠ seq (i + 1) := fun i hi hseq_eq ↦ by
      by_cases him : i = m - 1
      · refine hmin (m - 1) (by omega) ⟨seq, he₀, ?_, fun k hk ↦ hstep k (by omega)⟩
        rw [← him, hseq_eq, (by omega : i + 1 = m), hem]
      · refine hmin (m - 1) (by omega) ⟨fun k ↦ if k ≤ i then seq k else seq (k + 1),
          by simpa using he₀,
          by dsimp only; rw [ite_eq_right (by omega : ¬ m - 1 ≤ i), Nat.sub_add_cancel hm_pos, hem],
          fun k hk ↦ by
            dsimp only; rcases lt_trichotomy k i with hki | rfl | hik
            · rw [ite_eq_left (by omega : k ≤ i), ite_eq_left (by omega : k + 1 ≤ i)]
              exact hstep k (by omega)
            · rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ k + 1 ≤ k), hseq_eq]
              exact hstep (k + 1) (by omega)
            · rw [ite_eq_right (by omega : ¬ k ≤ i), ite_eq_right (by omega : ¬ k + 1 ≤ i)]
              exact hstep (k + 1) (by omega)⟩
    have hdisj_D : ∀ i, 1 ≤ i → i < m → ∀ {d : W} (D : H.Walk d d),
        D.IsCycle → D.length = 4 → seq (i + 1) ∈ D.edges →
        Disjoint {g : Sym2 W | g ∈ D.edges} {g : Sym2 W | g ∈ C.edges} := by
      intro i hi1 him d D hDcyc hDlen hnext
      refine Set.disjoint_left.mpr fun g hgD hgC ↦ ?_
      have hg_same : InSameC4 H g (seq (i + 1)) := (inSameC4_def H g (seq (i + 1))).mpr
        ⟨D.edges_subset_edgeSet hgD, D.edges_subset_edgeSet hnext, d, D, hDcyc, hDlen, hgD, hnext⟩
      let seq' : ℕ → Sym2 W := fun k ↦ match k with | 0 => g | k' + 1 => seq (i + k' + 1)
      refine hmin (m - i) (by omega) ⟨seq', hgC, ?_, fun k hk ↦ ?_⟩
      · rw [(by omega : m - i = (m - i - 1) + 1)]
        change seq (i + (m - i - 1) + 1) = e
        rw [(by omega : i + (m - i - 1) + 1 = m), hem]
      · cases k with
        | zero => exact hg_same
        | succ k' => exact hstep (i + k' + 1) (by omega)
    have hind : ∀ k, 1 ≤ k → k ≤ m → ∃ (uk vk : W) (Qk : H.Walk uk vk),
        IsCEar C Qk ∧ seq k ∈ Qk.edges ∧ CyclePrec H (earOddCycle C Qk) C := by
      intro k hk1; induction k with
      | zero => omega
      | succ k' ih =>
        intro hk_le; rcases eq_or_ne k' 0 with rfl | hk'0
        · exact exists_base_isCEar_of_inSameC4 hC he₀ (hnot_C 1 le_rfl hm_pos) (hstep 0 hm_pos)
        · obtain ⟨uk, vk, Qk, hQk, hek, hpreck⟩ := ih (by omega) (by omega)
          have hk'_lt : k' < m := by omega
          obtain ⟨_, _, d, D, hDcyc, hDlen, hek_D, hek1_D⟩ :=
            (inSameC4_def H (seq k') (seq (k' + 1))).mp (hstep k' hk'_lt)
          obtain ⟨u', v', Q', hQ', he', hprec'⟩ := exists_isCEar_of_mem_c4_disjoint hC hDcyc hDlen
            (hdisj_D k' (by omega) hk'_lt D hDcyc hDlen hek1_D)
            hek_D hek1_D (hne_adj k' hk'_lt) hQk hek
          exact ⟨u', v', Q', hQ', he', hprec'.trans hpreck⟩
    obtain ⟨um, vm, Qm, hQm, hemQ, hprecm⟩ := hind m hm_pos le_rfl
    let X : H.Walk um um := earOddCycle C Qm
    have hX_lt : X.length < 2 * r + 1 := by
      by_contra hge; push Not at hge
      obtain ⟨z, Z, hZ, hZlen⟩ := hprecm (2 * r + 1) ⟨r, rfl⟩ (le_of_lt hClt) hge
      exact hfree ((SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr ⟨z, Z, hZ, hZlen⟩)
    exact ⟨um, X, hQm.earOddCycle_isCycle hC.isCycle, hQm.odd_length_earOddCycle hC.odd_length,
      hX_lt, hQm.edges_subset_earOddCycle (hem ▸ hemQ), um, hQm.start_mem_support,
      X.start_mem_support⟩

end EarPropagation

end Papers.arxiv_2206_07525
