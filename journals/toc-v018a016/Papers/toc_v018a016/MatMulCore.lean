module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.ConcreteMaps
public import Papers.toc_v018a016.RectMatMulExponent
public import Papers.toc_v018a016.Submultiplicativity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Matrix Multiplication via Tensor Networks (§5.2: Lemmas 5.3, 5.4, 5.5)

This module formalizes Section 5.2 of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Execution-tree operation count utilities**: `BinTree.internalNodes`,
  `execTreeOpCount_le_card_mul_execTreeCost`, identity-vertex zero-arithmetic contraction lemmas
  `execTreeArithOpCount_node_leaf_id_left`, `execTreeArithOpCount_node_leaf_id_right`, and
  `foldIdLeaves`.
* **3-vertex matrix-multiplication star realization (`mmStarRealization`)** and its `k`-fold
  Kronecker power via Theorem 5.1 (`exists_mm_kronPow_execTree`).
* **Lemma 5.3 (`lemma_5_3_rectMatMul`)**: multiplying an `n × ⌊n^h⌋` matrix by an `⌊n^h⌋ × n`
  matrix in `O(n^{ω(h) + ε})` tensor-network operations.
* **Spectator-mode lifting (`matMulSpecMap`, `matMulSpecRealization`,
  `exists_matMulSpec_execTree`)**: attaching `ta` row, `tb` inner, and `tc` column spectator modes
  of length `c` via `I_c` identity-matrix vertices (`IsIdentityVertex`), multiplying `execTreeCost`
  and `execTreeArithOpCount` cleanly by `c^{ta + tb + tc}` with zero arithmetic cost for the
  `I_c` contractions.
* **Lemma 5.4 (`lemma_5_4_rectMatMul_ge`, `lemma_5_4_rectMatMul_le`)**: multiplying an `n × r`
  matrix by an `r × n` matrix in `O(n^{ω + ε - 1} r)` operations when `r ≥ n` and
  `O(n^2 r^{ω + ε - 2})` operations when `r ≤ n`.
* **Lemma 5.5 (`lemma_5_5_powMatMul`)**: multiplying an `n^a × n^b` matrix by an `n^b × n^c`
  matrix in `O(n^{max(a+b, b+c, a+c)(ω + ε)/2})` operations.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Execution-tree operation count and identity-leaf contraction helpers -/

/-- Number of internal (binary contraction) nodes in a `BinTree`. -/
@[expose] def binTreeInternalNodes {α : Type*} : BinTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + binTreeInternalNodes l + binTreeInternalNodes r

/-- Internal node count plus one equals the leaf count. -/
theorem binTreeInternalNodes_add_one {α : Type*} (t : BinTree α) :
    binTreeInternalNodes t + 1 = (treeLeaves t).length := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [binTreeInternalNodes, treeLeaves_node, List.length_append]
    omega

/-- Total contraction operation count is bounded by `binTreeInternalNodes * execTreeCost`. -/
theorem execTreeOpCount_le_internalNodes_mul_execTreeCost {F : Type*}
    (D : HyperTensorNetwork.{0} F) (t : BinTree D.V) :
    D.execTreeOpCount t ≤ binTreeInternalNodes t * D.execTreeCost t := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
    simp only [HyperTensorNetwork.execTreeOpCount_node, binTreeInternalNodes,
      HyperTensorNetwork.execTreeCost_node]
    set M := max (D.nodeCost l r) (max (D.execTreeCost l) (D.execTreeCost r))
    have h1 : D.nodeCost l r ≤ M := le_max_left _ _
    have h2 : D.execTreeCost l ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : D.execTreeCost r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hl : D.execTreeOpCount l ≤ binTreeInternalNodes l * M :=
      ihl.trans (Nat.mul_le_mul_left _ h2)
    have hr : D.execTreeOpCount r ≤ binTreeInternalNodes r * M :=
      ihr.trans (Nat.mul_le_mul_left _ h3)
    have hsum : (1 + binTreeInternalNodes l + binTreeInternalNodes r) * M =
        M + binTreeInternalNodes l * M + binTreeInternalNodes r * M := by ring
    omega

/-- In an execution tree of `D`, `binTreeInternalNodes t + 1 = Fintype.card D.V`. -/
theorem internalNodes_add_one_eq_card {F : Type*} {D : HyperTensorNetwork.{0} F}
    {t : BinTree D.V} (ht : D.IsExecTree t) :
    binTreeInternalNodes t + 1 = Fintype.card D.V := by
  rw [binTreeInternalNodes_add_one, ← List.toFinset_card_of_nodup ht.1]
  have heq : (treeLeaves t).toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact (mem_treeLeaves_iff_mem_leafSet t v).mpr (by rw [ht.2]; trivial)
  rw [heq, Finset.card_univ]

/-- For an execution tree `t` of `D`, `execTreeOpCount t ≤ Fintype.card D.V * execTreeCost t`. -/
theorem execTreeOpCount_le_card_mul_execTreeCost {F : Type*} {D : HyperTensorNetwork.{0} F}
    {t : BinTree D.V} (ht : D.IsExecTree t) :
    D.execTreeOpCount t ≤ Fintype.card D.V * D.execTreeCost t := by
  have h1 := execTreeOpCount_le_internalNodes_mul_execTreeCost D t
  have h2 := internalNodes_add_one_eq_card ht
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

/-- Left-fold a list of leaves onto a base binary tree. -/
@[expose] def foldLeaves {α : Type*} : List α → BinTree α → BinTree α
  | [], base => base
  | v :: vs, base => foldLeaves vs (.node (.leaf v) base)

/-- Leaves of `foldLeaves vs base`. -/
theorem treeLeaves_foldLeaves {α : Type*} (vs : List α) (base : BinTree α) :
    ∀ x, x ∈ treeLeaves (foldLeaves vs base) ↔ x ∈ vs ∨ x ∈ treeLeaves base := by
  induction vs generalizing base with
  | nil => intro x; simp [foldLeaves]
  | cons v vs ih =>
    intro x
    rw [foldLeaves, ih]
    simp only [treeLeaves_node, treeLeaves_leaf, List.mem_cons, List.mem_append]
    tauto

/-- `treeFinset` of `foldLeaves vs base`. -/
theorem treeFinset_foldLeaves {α : Type*} [DecidableEq α] (vs : List α) (base : BinTree α) :
    treeFinset (foldLeaves vs base) = vs.toFinset ∪ treeFinset base := by
  ext x
  rw [mem_treeFinset_iff_mem_treeLeaves, treeLeaves_foldLeaves, Finset.mem_union,
    List.mem_toFinset, mem_treeFinset_iff_mem_treeLeaves]

/-- Nodup preservation for `foldLeaves`. -/
theorem nodup_treeLeaves_foldLeaves {α : Type*} {vs : List α} {base : BinTree α}
    (hvs : vs.Nodup) (hbase : (treeLeaves base).Nodup)
    (hdisj : ∀ v ∈ vs, v ∉ treeLeaves base) :
    (treeLeaves (foldLeaves vs base)).Nodup := by
  induction vs generalizing base with
  | nil => exact hbase
  | cons v vs ih =>
    rw [List.nodup_cons] at hvs
    rw [foldLeaves]
    refine ih hvs.2 ?_ ?_
    · rw [treeLeaves_node, List.nodup_append]
      exact ⟨List.nodup_singleton v, hbase, fun a ha b hb heq => by
        simp only [treeLeaves_leaf, List.mem_singleton] at ha
        rcases ha with rfl
        rcases heq with rfl
        exact hdisj _ (List.mem_cons_self ..) hb⟩
    · intro w hw hmem
      simp only [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with rfl | hbase_w
      · exact hvs.1 hw
      · exact hdisj w (List.mem_cons_of_mem v hw) hbase_w

/-- Folding a list of `IsIdentityVertex` leaves does not change `execTreeArithOpCount`. -/
theorem execTreeArithOpCount_foldLeaves_id {F : Type*} [Zero F] [One F]
    (D : HyperTensorNetwork.{0} F) (vs : List D.V) (base : BinTree D.V)
    (hid : ∀ v ∈ vs, D.IsIdentityVertex v) :
    D.execTreeArithOpCount (foldLeaves vs base) = D.execTreeArithOpCount base := by
  induction vs generalizing base with
  | nil => rfl
  | cons v vs ih =>
    rw [foldLeaves, ih _ (fun w hw => hid w (List.mem_cons_of_mem v hw)),
      HyperTensorNetwork.execTreeArithOpCount_node_leaf_id_left D (hid v (List.mem_cons_self ..))]

/-- Cost bound for `foldLeaves` given a step bound `B` valid for every prefix. -/
theorem execTreeCost_foldLeaves_le {F : Type*} (D : HyperTensorNetwork.{0} F)
    (vs : List D.V) (base : BinTree D.V) (B : ℕ)
    (hstep : ∀ (u : D.V) (acc : BinTree D.V), u ∈ vs →
      treeFinset base ⊆ treeFinset acc →
      treeFinset acc ⊆ vs.toFinset ∪ treeFinset base →
      u ∉ treeFinset acc →
      D.nodeCost (.leaf u) acc ≤ B)
    (hvs : vs.Nodup) (hdisj : ∀ v ∈ vs, v ∉ treeFinset base) :
    D.execTreeCost (foldLeaves vs base) ≤ max B (D.execTreeCost base) := by
  induction vs generalizing base with
  | nil => exact le_max_right _ _
  | cons v vs ih =>
    rw [List.nodup_cons] at hvs
    rw [foldLeaves]
    have hstep_v : D.nodeCost (.leaf v) base ≤ B :=
      hstep v base (List.mem_cons_self ..) Finset.Subset.rfl
        Finset.subset_union_right (hdisj v (List.mem_cons_self ..))
    have hcost_next : D.execTreeCost (.node (.leaf v) base) ≤ max B (D.execTreeCost base) := by
      rw [D.execTreeCost_node, D.execTreeCost_leaf]
      exact max_le (hstep_v.trans (le_max_left _ _)) (max_le (Nat.zero_le _) (le_max_right _ _))
    have hih := ih (.node (.leaf v) base)
      (fun u acc hu hsub1 hsub2 hu_not =>
        hstep u acc (List.mem_cons_of_mem v hu)
          (Finset.subset_union_right.trans (by rwa [treeFinset_node] at hsub1))
          (hsub2.trans (by
            intro x hx
            rw [Finset.mem_union, List.mem_toFinset] at hx ⊢
            rcases hx with hxvs | hxnode
            · exact Or.inl (List.mem_cons_of_mem v hxvs)
            · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union,
                Finset.mem_singleton] at hxnode
              rcases hxnode with rfl | hxb
              · exact Or.inl (List.mem_cons_self ..)
              · exact Or.inr hxb))
          hu_not)
      hvs.2
      (fun w hw hm => by
        rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton] at hm
        rcases hm with rfl | hwb
        · exact hvs.1 hw
        · exact hdisj w (List.mem_cons_of_mem v hw) hwb)
    exact hih.trans (max_le (le_max_left _ _) hcost_next)

/-- Canonical embedding of `Fin n` into any finite type `β` of cardinality at least `n`. -/
noncomputable def embedFinOfLeCard {n : ℕ} {β : Type*} [Fintype β]
    (h : n ≤ Fintype.card β) : Fin n ↪ β :=
  (Fin.castLEEmb h).trans (Fintype.equivFin β).symm.toEmbedding

/-- Elementary analytic bound: `log n + 1 ≤ (1 / δ + 1) * n ^ δ` for `n ≥ 1` and `δ > 0`. -/
theorem log_add_one_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) + 1 ≤ (1 / δ + 1) * (n : ℝ) ^ δ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := by
    have h1 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 δ)
    rw [Real.log_rpow hn0] at h1
    rw [le_div_iff₀ hδ]
    linarith
  have hmul : (1 / δ + 1) * (n : ℝ) ^ δ = (n : ℝ) ^ δ / δ + (n : ℝ) ^ δ := by ring
  linarith

/-! ### 3-vertex matrix-multiplication star realization and Kronecker-power execution -/

/-- Fine-grained tensor evaluation of `matMulMap`. -/
theorem hatTensor_matMulMap {F : Type*} [CommSemiring F] {n r m : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hm : 0 < m)
    (j : ∀ k : Fin 2, Position (Fin 2) (matMulInIdx n r m k))
    (j' : Position (Fin 2) (matMulOutIdx n m)) :
    (matMulMap F n r m hn hr hm).hatTensor ((matMulMap F n r m hn hr hm).combinePos j j') =
      by
        classical
        exact if (j 0 0 : Fin n) = (j' 0 : Fin n) ∧ (j 0 1 : Fin r) = (j 1 0 : Fin r) ∧
            (j 1 1 : Fin m) = (j' 1 : Fin m) then 1 else 0 := by
  let _ := instFintypeMatMulInIdx n r m
  let _ := instDecEqMatMulInIdx n r m
  let _ := nonemptyMatMulInIdx n r m hn hr hm
  let _ := instFintypeMatMulOutIdx n m
  let _ := instDecEqMatMulOutIdx n m
  let _ := nonemptyMatMulOutIdx n m hn hm
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- Core 3-vertex star network of `mmStarRealization` (§5.2, equation (5.4)). -/
@[expose] noncomputable def mmStarCore (F : Type*) [CommSemiring F]
    (p q m d : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hd : 0 < d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm p q m : Cslib.Tensor F _ _ _)) :
    HyperTensorNetwork.{0} F :=
  let A := matMulMap F p q m hp hq hm
  let α : Fin d → Fin p × Fin q → F := hrank.choose
  let β : Fin d → Fin q × Fin m → F := hrank.choose_spec.choose
  let γ : Fin p × Fin m → Fin d → F := hrank.choose_spec.choose_spec.choose
  let m00 : A.AllModes := .inl ⟨(0 : Fin 2), (0 : Fin 2)⟩
  let m01 : A.AllModes := .inl ⟨(0 : Fin 2), (1 : Fin 2)⟩
  let m10 : A.AllModes := .inl ⟨(1 : Fin 2), (0 : Fin 2)⟩
  let m11 : A.AllModes := .inl ⟨(1 : Fin 2), (1 : Fin 2)⟩
  let mO0 : A.AllModes := .inr (0 : Fin 2)
  let mO1 : A.AllModes := .inr (1 : Fin 2)
  { V := Fin 3
    E := Option A.AllModes
    fintypeV := inferInstance
    decEqV := inferInstance
    fintypeE := inferInstance
    decEqE := inferInstance
    inc := fun v e =>
      match e with
      | none => True
      | some (.inl ⟨⟨0, _⟩, _⟩) => v = 0
      | some (.inl ⟨⟨_ + 1, _⟩, _⟩) => v = 1
      | some (.inr _) => v = 2
    decInc := fun v e => by
      cases e with
      | none => exact inferInstanceAs (Decidable True)
      | some a =>
        cases a with
        | inl q =>
          rcases q with ⟨⟨k, _⟩, _⟩
          cases k with
          | zero => exact inferInstanceAs (Decidable (v = 0))
          | succ _ => exact inferInstanceAs (Decidable (v = 1))
        | inr _ => exact inferInstanceAs (Decidable (v = 2))
    boundary := fun e => match e with | some _ => True | none => False
    decBoundary := fun e => match e with | some _ => inferInstance | none => inferInstance
    nondeg := fun e => by
      cases e with
      | none => exact ⟨0, True.intro⟩
      | some a =>
        cases a with
        | inl q =>
          rcases q with ⟨⟨k, _⟩, _⟩
          cases k with
          | zero => exact ⟨0, rfl⟩
          | succ _ => exact ⟨1, rfl⟩
        | inr _ => exact ⟨2, rfl⟩
    idx := fun e => match e with | none => Fin d | some a => A.allIdx a
    fintypeIdx := fun e => match e with | none => inferInstance | some a => A.instFintypeAllIdx a
    decEqIdx := fun e => match e with | none => inferInstance | some a => A.instDecEqAllIdx a
    nonemptyIdx := fun e => match e with | none => ⟨⟨0, hd⟩⟩ | some a => A.instNonemptyAllIdx a
    tensor := fun v x =>
      match v with
      | ⟨0, _⟩ => α (x ⟨none, True.intro⟩) (x ⟨some m00, rfl⟩, x ⟨some m01, rfl⟩)
      | ⟨1, _⟩ => β (x ⟨none, True.intro⟩) (x ⟨some m10, rfl⟩, x ⟨some m11, rfl⟩)
      | ⟨2, _⟩ => γ (x ⟨some mO0, rfl⟩, x ⟨some mO1, rfl⟩) (x ⟨none, True.intro⟩) }

/-- The 3-vertex star realization of `matMulMap F p q m` from a rank-`d` bilinear decomposition
`Cslib.Tensor.Rank d (Cslib.Tensor.mm p q m)` (§5.2, equation (5.4)). -/
@[expose] noncomputable def mmStarRealization (F : Type*) [CommSemiring F]
    (p q m d : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hd : 0 < d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm p q m : Cslib.Tensor F _ _ _)) :
    Realization (matMulMap F p q m hp hq hm) :=
  let A := matMulMap F p q m hp hq hm
  let α : Fin d → Fin p × Fin q → F := hrank.choose
  let β : Fin d → Fin q × Fin m → F := hrank.choose_spec.choose
  let γ : Fin p × Fin m → Fin d → F := hrank.choose_spec.choose_spec.choose
  let hdecomp : Cslib.Tensor.mm p q m = Cslib.Tensor.restrict α β γ (Cslib.Tensor.unit d) :=
    hrank.choose_spec.choose_spec.choose_spec.symm
  let m00 : A.AllModes := .inl ⟨(0 : Fin 2), (0 : Fin 2)⟩
  let m01 : A.AllModes := .inl ⟨(0 : Fin 2), (1 : Fin 2)⟩
  let m10 : A.AllModes := .inl ⟨(1 : Fin 2), (0 : Fin 2)⟩
  let m11 : A.AllModes := .inl ⟨(1 : Fin 2), (1 : Fin 2)⟩
  let mO0 : A.AllModes := .inr (0 : Fin 2)
  let mO1 : A.AllModes := .inr (1 : Fin 2)
  { core := mmStarCore F p q m d hp hq hm hd hrank
    boundaryEquiv :=
      { toFun := fun ⟨e, he⟩ =>
          match e, he with
          | some a, _ => a
          | none, he => False.elim he
        invFun := fun a => ⟨some a, True.intro⟩
        left_inv := fun ⟨e, he⟩ =>
          match e, he with
          | some _, _ => rfl
          | none, he => False.elim he
        right_inv := fun _ => rfl }
    idxEquiv := fun ⟨e, he⟩ =>
      match e, he with
      | some _, _ => Equiv.refl _
      | none, he => False.elim he
    value_eq := fun x => by
      classical
      let core := mmStarCore F p q m d hp hq hm hd hrank
      let bPos : Position core.BoundaryMode (fun e => core.idx e.1) := fun ⟨e, he⟩ =>
        match e, he with
        | some a, _ => x a
        | none, h => False.elim h
      refine (congrArg core.value (show _ = bPos from funext fun ⟨e, he⟩ => by
        cases e with | some _ => rfl | none => exact False.elim he)).trans ?_
      rw [core.value_eq_sum_prod]
      let eInt : Fin d ≃ Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun t ⟨e, he⟩ =>
            match e, he with
            | none, _ => t
            | some _, he => False.elim (he True.intro)
          invFun := fun y => y ⟨none, fun h => h⟩
          left_inv := fun _ => rfl
          right_inv := fun y => funext fun ⟨e, he⟩ => by
            cases e with
            | none => rfl
            | some _ => exact False.elim (he True.intro) }
      let _ := core.fintypeE
      let _ := core.fintypeIdx
      have hterm : ∀ t : Fin d,
          (∏ v : core.V, core.tensor v
            (fun e => core.combinePos bPos (eInt t) e.1)) =
          α t (x m00, x m01) * β t (x m10, x m11) * γ (x mO0, x mO1) t := by
        intro t
        let pos : ∀ e : core.E, core.idx e := core.combinePos bPos (eInt t)
        have h3 : (∏ v : core.V, core.tensor v (fun e => pos e.1)) =
            (core.tensor (0 : Fin 3) (fun e => pos e.1)) *
            (core.tensor (1 : Fin 3) (fun e => pos e.1)) *
            (core.tensor (2 : Fin 3) (fun e => pos e.1)) := by
          change (∏ v : Fin 3, core.tensor v (fun e => pos e.1)) = _
          rw [Fin.prod_univ_three]
        rw [show (∏ v : core.V, core.tensor v
          (fun e => core.combinePos bPos (eInt t) e.1)) = _ from h3]
        have hc_none : pos none = t := by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := none) (fun h => h)]; rfl
        have hc_some : ∀ (a : A.AllModes), pos (some a) = x a := fun a => by
          dsimp only [pos]; rw [core.combinePos_of_boundary bPos _ (e := some a) True.intro]
        dsimp only [core, mmStarCore]
        rw [hc_none, hc_some m00, hc_some m01,
          hc_some m10, hc_some m11, hc_some mO0, hc_some mO1]
      have hsum_eq :
          (∑ y : Position core.InternalMode (fun e => core.idx e.1),
            ∏ v : core.V, core.tensor v (fun e => core.combinePos bPos y e.1)) =
          ∑ t : Fin d, α t (x m00, x m01) * β t (x m10, x m11) * γ (x mO0, x mO1) t :=
        (Fintype.sum_equiv eInt _ _ fun t => (hterm t).symm).symm
      rw [hsum_eq]
      have hmm := congrFun (congrFun (congrFun hdecomp
        (x m00, x m01)) (x m10, x m11)) (x mO0, x mO1)
      rw [Cslib.Tensor.restrict_unit, Cslib.Tensor.mm_apply] at hmm
      rw [← hmm]
      let j : ∀ k : Fin 2, Position (Fin 2) (matMulInIdx p q m k) :=
        fun k e => x (.inl ⟨k, e⟩)
      let j' : Position (Fin 2) (matMulOutIdx p m) := fun e => x (.inr e)
      have hx : x = A.combinePos j j' := by
        funext e; cases e with | inl q => rfl | inr mo => rfl
      rw [hx]
      refine Eq.trans ?_ (hatTensor_matMulMap (F := F) hp hq hm j j').symm
      by_cases hc : x m00 = x mO0 ∧ x m01 = x m10 ∧ x m11 = x mO1
      · trans (1 : F)
        · exact ite_eq_left_iff.mpr fun h => absurd hc h
        · exact (ite_eq_left_iff.mpr fun h => absurd hc h).symm
      · trans (0 : F)
        · exact ite_eq_right_iff.mpr fun h => absurd h hc
        · exact (ite_eq_right_iff.mpr fun h => absurd h hc).symm }

/-- `mmStarRealization` has a loopless core (and hence loopless attached network). -/
theorem mmStarRealization_core_isLoopless (F : Type*) [CommSemiring F]
    (p q m d : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hd : 0 < d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm p q m : Cslib.Tensor F _ _ _)) :
    (mmStarRealization F p q m d hp hq hm hd hrank).core.IsLoopless := by
  change (mmStarCore F p q m d hp hq hm hd hrank).IsLoopless
  intro e ⟨hnb, hcard1⟩
  cases e with
  | none =>
    let _ : DecidablePred (fun v : Fin 3 =>
        (mmStarCore F p q m d hp hq hm hd hrank).inc v none) :=
      fun v => (mmStarCore F p q m d hp hq hm hd hrank).decInc v none
    have hsub : ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun v : Fin 3 =>
          (mmStarCore F p q m d hp hq hm hd hrank).inc v none := by
      intro v _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, True.intro⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at hle
    have hcard_eq : (Finset.univ.filter fun v : Fin 3 =>
        (mmStarCore F p q m d hp hq hm hd hrank).inc v none).card = 1 := by
      rw [← hcard1]
      congr 1
    omega
  | some _ => exact hnb True.intro

/-- Base execution tree for `mmStarRealization` with amortized cost `≤ d` and cost
`≤ d * max (p * q) (max (q * m) (p * m))` (§5.2, equation (5.6)). -/
theorem exists_mmStar_execTree (F : Type*) [CommSemiring F]
    (p q m d : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hd : 0 < d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm p q m : Cslib.Tensor F _ _ _))
    (hd_ge : max (p * q) (max (q * m) (p * m)) ≤ d) :
    let R := mmStarRealization F p q m d hp hq hm hd hrank
    let D := R.attach 0
    ∃ t : BinTree D.V, D.IsExecTree t ∧
      D.execTreeCost t ≤ d * max (p * q) (max (q * m) (p * m)) ∧
      D.execTreeAmortizedCost (fun v => Sum.isRight v = true) t ≤ d := by
  classical
  let R := mmStarRealization F p q m d hp hq hm hd hrank
  let D := R.attach 0
  let inlD : Fin 3 → D.V := Sum.inl
  let inrD : Fin 2 → D.V := Sum.inr
  let isSock : D.V → Prop := fun v => Sum.isRight v = true
  let L₁ : BinTree D.V := .node (.leaf (inrD 0)) (.leaf (inlD 0))
  let R₁ : BinTree D.V := .node (.leaf (inrD 1)) (.leaf (inlD 1))
  let M₁ : BinTree D.V := .node L₁ R₁
  let t : BinTree D.V := .node M₁ (.leaf (inlD 2))
  let toED : Option (matMulMap F p q m hp hq hm).AllModes → D.E := id
  let eNone : D.E := toED none
  let e00 : D.E := toED (some (.inl ⟨(0 : Fin 2), (0 : Fin 2)⟩))
  let e01 : D.E := toED (some (.inl ⟨(0 : Fin 2), (1 : Fin 2)⟩))
  let e10 : D.E := toED (some (.inl ⟨(1 : Fin 2), (0 : Fin 2)⟩))
  let e11 : D.E := toED (some (.inl ⟨(1 : Fin 2), (1 : Fin 2)⟩))
  let eO0 : D.E := toED (some (.inr (0 : Fin 2)))
  let eO1 : D.E := toED (some (.inr (1 : Fin 2)))
  have hc_none : Fintype.card (D.idx eNone) = d := Fintype.card_fin d
  have hc_00 : Fintype.card (D.idx e00) = p := Fintype.card_fin p
  have hc_01 : Fintype.card (D.idx e01) = q := Fintype.card_fin q
  have hc_10 : Fintype.card (D.idx e10) = q := Fintype.card_fin q
  have hc_11 : Fintype.card (D.idx e11) = m := Fintype.card_fin m
  have hc_O0 : Fintype.card (D.idx eO0) = p := Fintype.card_fin p
  have hc_O1 : Fintype.card (D.idx eO1) = m := Fintype.card_fin m
  let k0 : Fin (matMulMap F p q m hp hq hm).arity := (0 : Fin 2)
  let k1 : Fin (matMulMap F p q m hp hq hm).arity := (1 : Fin 2)
  have hinc_in0 : ∀ e : D.E, D.inc (inrD 0) e ↔ e = e00 ∨ e = e01 := fun e => by
    refine (R.isInputMode_iff (k := k0) (e := (e : R.core.E))).trans ?_
    cases e with
    | none =>
      exact ⟨(fun ⟨h, _⟩ => False.elim h),
        (fun h => by dsimp only [e00, e01, toED] at h; rcases h with h | h <;> cases h)⟩
    | some a =>
      cases a with
      | inr mo =>
        exact ⟨(fun ⟨_, _, h⟩ => by cases h),
          (fun h => by dsimp only [e00, e01, toED] at h; rcases h with h | h <;> cases h)⟩
      | inl q' =>
        rcases q' with ⟨k, j⟩
        fin_cases k <;> fin_cases j
        · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨True.intro, (0 : Fin 2), rfl⟩⟩
        · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨True.intro, (1 : Fin 2), rfl⟩⟩
        · refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
            dsimp only [k0] at h'; cases h'
          · dsimp only [e00, e01, toED] at h
            rcases h with h | h <;>
              (have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h')
        · refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
            dsimp only [k0] at h'; cases h'
          · dsimp only [e00, e01, toED] at h
            rcases h with h | h <;>
              (have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h')
  have hinc_in1 : ∀ e : D.E, D.inc (inrD 1) e ↔ e = e10 ∨ e = e11 := fun e => by
    refine (R.isInputMode_iff (k := k1) (e := (e : R.core.E))).trans ?_
    cases e with
    | none =>
      exact ⟨(fun ⟨h, _⟩ => False.elim h),
        (fun h => by dsimp only [e10, e11, toED] at h; rcases h with h | h <;> cases h)⟩
    | some a =>
      cases a with
      | inr mo =>
        exact ⟨(fun ⟨_, _, h⟩ => by cases h),
          (fun h => by dsimp only [e10, e11, toED] at h; rcases h with h | h <;> cases h)⟩
      | inl q' =>
        rcases q' with ⟨k, j⟩
        fin_cases k <;> fin_cases j
        · refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
            dsimp only [k1] at h'; cases h'
          · dsimp only [e10, e11, toED] at h
            rcases h with h | h <;>
              (have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h')
        · refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ?_⟩
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
            dsimp only [k1] at h'; cases h'
          · dsimp only [e10, e11, toED] at h
            rcases h with h | h <;>
              (have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h')
        · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨True.intro, (0 : Fin 2), rfl⟩⟩
        · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨True.intro, (1 : Fin 2), rfl⟩⟩
  have hinc_c0 : ∀ e : D.E, D.inc (inlD 0) e ↔ e = eNone ∨ e = e00 ∨ e = e01 := fun e => by
    cases e with
    | none => exact ⟨fun _ => Or.inl rfl, fun _ => True.intro⟩
    | some a =>
      cases a with
      | inr mo =>
        change (0 : Fin 3) = 2 ↔ _
        exact ⟨(fun h => by cases h),
          (fun h => by
            dsimp only [eNone, e00, e01, toED] at h
            rcases h with h | h | h <;> cases h)⟩
      | inl q' =>
        rcases q' with ⟨k, j⟩
        fin_cases k <;> fin_cases j
        · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
        · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
        · change (0 : Fin 3) = 1 ↔ _
          refine ⟨(fun h => by cases h), fun h => ?_⟩
          dsimp only [eNone, e00, e01, toED] at h
          rcases h with h | h | h
          · cases h
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
        · change (0 : Fin 3) = 1 ↔ _
          refine ⟨(fun h => by cases h), fun h => ?_⟩
          dsimp only [eNone, e00, e01, toED] at h
          rcases h with h | h | h
          · cases h
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
  have hinc_c1 : ∀ e : D.E, D.inc (inlD 1) e ↔ e = eNone ∨ e = e10 ∨ e = e11 := fun e => by
    cases e with
    | none => exact ⟨fun _ => Or.inl rfl, fun _ => True.intro⟩
    | some a =>
      cases a with
      | inr mo =>
        change (1 : Fin 3) = 2 ↔ _
        exact ⟨(fun h => by cases h),
          (fun h => by
            dsimp only [eNone, e10, e11, toED] at h
            rcases h with h | h | h <;> cases h)⟩
      | inl q' =>
        rcases q' with ⟨k, j⟩
        fin_cases k <;> fin_cases j
        · change (1 : Fin 3) = 0 ↔ _
          refine ⟨(fun h => by cases h), fun h => ?_⟩
          dsimp only [eNone, e10, e11, toED] at h
          rcases h with h | h | h
          · cases h
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
        · change (1 : Fin 3) = 0 ↔ _
          refine ⟨(fun h => by cases h), fun h => ?_⟩
          dsimp only [eNone, e10, e11, toED] at h
          rcases h with h | h | h
          · cases h
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
          · have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h'
        · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
        · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
  have hinc_c2 : ∀ e : D.E, D.inc (inlD 2) e ↔ e = eNone ∨ e = eO0 ∨ e = eO1 := fun e => by
    cases e with
    | none => exact ⟨fun _ => Or.inl rfl, fun _ => True.intro⟩
    | some a =>
      cases a with
      | inr mo =>
        fin_cases mo
        · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
        · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
      | inl q' =>
        rcases q' with ⟨k, _⟩
        fin_cases k
        · change (2 : Fin 3) = 0 ↔ _
          exact ⟨(fun h => by cases h),
            (fun h => by
              dsimp only [eNone, eO0, eO1, toED] at h
              rcases h with h | h | h <;> cases h)⟩
        · change (2 : Fin 3) = 1 ↔ _
          exact ⟨(fun h => by cases h),
            (fun h => by
              dsimp only [eNone, eO0, eO1, toED] at h
              rcases h with h | h | h <;> cases h)⟩
  have hbd_D : ∀ e : D.E, D.boundary e ↔ e = eO0 ∨ e = eO1 := fun e => by
    refine (R.isOutputMode_iff (e := (e : R.core.E))).trans ?_
    cases e with
    | none =>
      exact ⟨(fun ⟨h, _⟩ => False.elim h),
        (fun h => by dsimp only [eO0, eO1, toED] at h; rcases h with h | h <;> cases h)⟩
    | some a =>
      cases a with
      | inl q' =>
        exact ⟨(fun ⟨_, _, h⟩ => by cases h),
          (fun h => by dsimp only [eO0, eO1, toED] at h; rcases h with h | h <;> cases h)⟩
      | inr mo =>
        fin_cases mo
        · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨True.intro, (0 : Fin 2), rfl⟩⟩
        · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨True.intro, (1 : Fin 2), rfl⟩⟩
  have hsub_inr0 : D.subBoundary {inrD 0} ⊆ {e00, e01} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; rw [hv, hinc_in0] at hinc
    simpa using hinc
  have hsub_inl0 : D.subBoundary {inlD 0} ⊆ {eNone, e00, e01} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; rw [hv, hinc_c0] at hinc
    simpa using hinc
  have hsub_inr1 : D.subBoundary {inrD 1} ⊆ {e10, e11} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; rw [hv, hinc_in1] at hinc
    simpa using hinc
  have hsub_inl1 : D.subBoundary {inlD 1} ⊆ {eNone, e10, e11} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; rw [hv, hinc_c1] at hinc
    simpa using hinc
  have hsub_inl2 : D.subBoundary {inlD 2} ⊆ {eNone, eO0, eO1} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; rw [hv, hinc_c2] at hinc
    simpa using hinc
  have hno_in0 : ∀ e : D.E, (e = e00 ∨ e = e01) →
      ∀ w : D.V, w ≠ inrD 0 → w ≠ inlD 0 → ¬ D.inc w e := by
    intro e he w hw0 hwc0 hwinc
    cases w with
    | inl u =>
      fin_cases u
      · exact hwc0 rfl
      · have hw' : D.inc (inlD 1) e := hwinc
        rw [hinc_c1] at hw'
        rcases he with rfl | rfl <;> rcases hw' with h | h | h <;>
          (dsimp only [eNone, e00, e01, e10, e11, toED] at h; cases h)
      · have hw' : D.inc (inlD 2) e := hwinc
        rw [hinc_c2] at hw'
        rcases he with rfl | rfl <;> rcases hw' with h | h | h <;>
          (dsimp only [eNone, e00, e01, eO0, eO1, toED] at h; cases h)
    | inr k =>
      fin_cases k
      · exact hw0 rfl
      · have hw' : D.inc (inrD 1) e := hwinc
        rw [hinc_in1] at hw'
        rcases he with rfl | rfl <;> rcases hw' with h | h <;>
          (have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h')
  have hno_in1 : ∀ e : D.E, (e = e10 ∨ e = e11) →
      ∀ w : D.V, w ≠ inrD 1 → w ≠ inlD 1 → ¬ D.inc w e := by
    intro e he w hw1 hwc1 hwinc
    cases w with
    | inl u =>
      fin_cases u
      · have hw' : D.inc (inlD 0) e := hwinc
        rw [hinc_c0] at hw'
        rcases he with rfl | rfl <;> rcases hw' with h | h | h <;>
          (dsimp only [eNone, e00, e01, e10, e11, toED] at h; cases h)
      · exact hwc1 rfl
      · have hw' : D.inc (inlD 2) e := hwinc
        rw [hinc_c2] at hw'
        rcases he with rfl | rfl <;> rcases hw' with h | h | h <;>
          (dsimp only [eNone, e10, e11, eO0, eO1, toED] at h; cases h)
    | inr k =>
      fin_cases k
      · have hw' : D.inc (inrD 0) e := hwinc
        rw [hinc_in0] at hw'
        rcases he with rfl | rfl <;> rcases hw' with h | h <;>
          (have h' := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).1; cases h')
      · exact hw1 rfl
  have hsub_L1 : D.subBoundary (treeFinset L₁) ⊆ {eNone} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd
      simp only [L₁, treeFinset_node, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [hinc_in0] at hinc
        rcases hinc with rfl | rfl <;> rcases hbd with h | h <;>
          (dsimp only [e00, e01, eO0, eO1, toED] at h; cases h)
      · rw [hinc_c0] at hinc
        rcases hinc with rfl | rfl | rfl <;> rcases hbd with h | h <;>
          (dsimp only [eNone, e00, e01, eO0, eO1, toED] at h; cases h)
    · simp only [L₁, treeFinset_node, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton] at hv hw
      push Not at hw
      rcases hv with rfl | rfl
      · rw [hinc_in0] at hinc; exact False.elim (hno_in0 e hinc w hw.1 hw.2 hwinc)
      · rw [hinc_c0] at hinc
        rcases hinc with rfl | h0
        · exact Finset.mem_singleton_self eNone
        · exact False.elim (hno_in0 e h0 w hw.1 hw.2 hwinc)
  have hsub_R1 : D.subBoundary (treeFinset R₁) ⊆ {eNone} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd
      simp only [R₁, treeFinset_node, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [hinc_in1] at hinc
        rcases hinc with rfl | rfl <;> rcases hbd with h | h <;>
          (dsimp only [e10, e11, eO0, eO1, toED] at h; cases h)
      · rw [hinc_c1] at hinc
        rcases hinc with rfl | rfl | rfl <;> rcases hbd with h | h <;>
          (dsimp only [eNone, e10, e11, eO0, eO1, toED] at h; cases h)
    · simp only [R₁, treeFinset_node, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton] at hv hw
      push Not at hw
      rcases hv with rfl | rfl
      · rw [hinc_in1] at hinc; exact False.elim (hno_in1 e hinc w hw.1 hw.2 hwinc)
      · rw [hinc_c1] at hinc
        rcases hinc with rfl | h1
        · exact Finset.mem_singleton_self eNone
        · exact False.elim (hno_in1 e h1 w hw.1 hw.2 hwinc)
  have hsub_M1 : D.subBoundary (treeFinset M₁) ⊆ {eNone} := fun e he => by
    have hmem : e ∈ D.subBoundary (treeFinset L₁) ∪ D.subBoundary (treeFinset R₁) := by
      dsimp only [M₁] at he
      rw [treeFinset_node] at he
      rw [D.mem_subBoundary_iff] at he
      rcases he with ⟨⟨v, hv, hinc⟩, hex⟩
      rw [Finset.mem_union] at hv ⊢
      rcases hv with hvL | hvR
      · left; rw [D.mem_subBoundary_iff]
        refine ⟨⟨v, hvL, hinc⟩, ?_⟩
        rcases hex with hbd | ⟨w, hw, hwinc⟩
        · exact Or.inl hbd
        · exact Or.inr ⟨w, fun h => hw (Finset.mem_union_left _ h), hwinc⟩
      · right; rw [D.mem_subBoundary_iff]
        refine ⟨⟨v, hvR, hinc⟩, ?_⟩
        rcases hex with hbd | ⟨w, hw, hwinc⟩
        · exact Or.inl hbd
        · exact Or.inr ⟨w, fun h => hw (Finset.mem_union_right _ h), hwinc⟩
    rw [Finset.mem_union] at hmem
    rcases hmem with h | h
    · exact hsub_L1 h
    · exact hsub_R1 h
  have hsub_t : D.subBoundary (treeFinset t) ⊆ {eO0, eO1} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.2 with hbd | ⟨w, hw, _⟩
    · rw [hbd_D] at hbd; simpa using hbd
    · exfalso; apply hw
      simp only [t, M₁, L₁, R₁, treeFinset_node, treeFinset_leaf, Finset.mem_union,
        Finset.mem_singleton]
      cases w with
      | inl u =>
        fin_cases u
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr rfl
      | inr k =>
        fin_cases k
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
  have hprod_mono : ∀ {S₁ S₂ : Finset D.E}, S₁ ⊆ S₂ →
      ∏ e ∈ S₁, Fintype.card (D.idx e) ≤ ∏ e ∈ S₂, Fintype.card (D.idx e) := fun hsub =>
    Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
      Fintype.card_pos_iff.mpr (D.nonemptyIdx e)
  have hne_00_01 : e00 ≠ e01 := fun h => by
    have h' := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).2; cases h'
  have hne_10_11 : e10 ≠ e11 := fun h => by
    have h' := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Option.some.inj h))).2; cases h'
  have hne_O0_O1 : eO0 ≠ eO1 := fun h => by
    have h' := Sum.inr.inj (Option.some.inj h); cases h'
  have hnot_none_0 : eNone ∉ ({e00, e01} : Finset D.E) := fun h => by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> (dsimp only [eNone, e00, e01, toED] at h; cases h)
  have hnot_none_1 : eNone ∉ ({e10, e11} : Finset D.E) := fun h => by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> (dsimp only [eNone, e10, e11, toED] at h; cases h)
  have hnot_none_O : eNone ∉ ({eO0, eO1} : Finset D.E) := fun h => by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> (dsimp only [eNone, eO0, eO1, toED] at h; cases h)
  have hvol_inr0 : D.subVolume {inrD 0} ≤ p * q := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary {inrD 0}, Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({e00, e01} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_inr0
      _ = p * q := by rw [Finset.prod_pair hne_00_01, hc_00, hc_01]
  have hvol_inr1 : D.subVolume {inrD 1} ≤ q * m := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary {inrD 1}, Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({e10, e11} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_inr1
      _ = q * m := by rw [Finset.prod_pair hne_10_11, hc_10, hc_11]
  have hvol_L1 : D.subVolume (treeFinset L₁) ≤ d := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary (treeFinset L₁), Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_L1
      _ = d := by rw [Finset.prod_singleton, hc_none]
  have hvol_R1 : D.subVolume (treeFinset R₁) ≤ d := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary (treeFinset R₁), Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_R1
      _ = d := by rw [Finset.prod_singleton, hc_none]
  have hvol_M1 : D.subVolume (treeFinset M₁) ≤ d := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary (treeFinset M₁), Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_M1
      _ = d := by rw [Finset.prod_singleton, hc_none]
  have hvol_t : D.subVolume (treeFinset t) ≤ p * m := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary (treeFinset t), Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eO0, eO1} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_t
      _ = p * m := by rw [Finset.prod_pair hne_O0_O1, hc_O0, hc_O1]
  have hcost_L1 : D.nodeCost (.leaf (inrD 0)) (.leaf (inlD 0)) ≤ d * (p * q) := by
    rw [D.nodeCost_eq_prod, treeFinset_leaf, treeFinset_leaf]
    have hsub : D.subBoundary {inrD 0} ∪ D.subBoundary {inlD 0} ⊆ {eNone, e00, e01} :=
      Finset.union_subset (hsub_inr0.trans (by intro x hx; simp_all)) hsub_inl0
    calc ∏ e ∈ D.subBoundary {inrD 0} ∪ D.subBoundary {inlD 0}, Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone, e00, e01} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub
      _ = d * (p * q) := by
          rw [Finset.prod_insert hnot_none_0, Finset.prod_pair hne_00_01, hc_none, hc_00, hc_01]
  have hcost_R1 : D.nodeCost (.leaf (inrD 1)) (.leaf (inlD 1)) ≤ d * (q * m) := by
    rw [D.nodeCost_eq_prod, treeFinset_leaf, treeFinset_leaf]
    have hsub : D.subBoundary {inrD 1} ∪ D.subBoundary {inlD 1} ⊆ {eNone, e10, e11} :=
      Finset.union_subset (hsub_inr1.trans (by intro x hx; simp_all)) hsub_inl1
    calc ∏ e ∈ D.subBoundary {inrD 1} ∪ D.subBoundary {inlD 1}, Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone, e10, e11} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub
      _ = d * (q * m) := by
          rw [Finset.prod_insert hnot_none_1, Finset.prod_pair hne_10_11, hc_none, hc_10, hc_11]
  have hcost_M1 : D.nodeCost L₁ R₁ ≤ d := by
    rw [D.nodeCost_eq_prod]
    have hsub : D.subBoundary (treeFinset L₁) ∪ D.subBoundary (treeFinset R₁) ⊆ {eNone} :=
      Finset.union_subset hsub_L1 hsub_R1
    calc ∏ e ∈ D.subBoundary (treeFinset L₁) ∪ D.subBoundary (treeFinset R₁),
          Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub
      _ = d := by rw [Finset.prod_singleton, hc_none]
  have hcost_t : D.nodeCost M₁ (.leaf (inlD 2)) ≤ d * (p * m) := by
    rw [D.nodeCost_eq_prod, treeFinset_leaf]
    have hsub : D.subBoundary (treeFinset M₁) ∪ D.subBoundary {inlD 2} ⊆ {eNone, eO0, eO1} :=
      Finset.union_subset (hsub_M1.trans (by intro x hx; simp_all)) hsub_inl2
    calc ∏ e ∈ D.subBoundary (treeFinset M₁) ∪ D.subBoundary {inlD 2}, Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eNone, eO0, eO1} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub
      _ = d * (p * m) := by
          rw [Finset.prod_insert hnot_none_O, Finset.prod_pair hne_O0_O1, hc_none, hc_O0, hc_O1]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_⟩
  · change [inrD 0, inlD 0, inrD 1, inlD 1, inlD 2].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨(fun h => by dsimp only [inrD, inlD] at h; cases h),
      (fun h => by dsimp only [inrD] at h; have h' := Sum.inr.inj h; cases h'),
      (fun h => by dsimp only [inrD, inlD] at h; cases h),
      (fun h => by dsimp only [inrD, inlD] at h; cases h)⟩,
      ⟨(fun h => by dsimp only [inlD, inrD] at h; cases h),
        (fun h => by dsimp only [inlD] at h; have h' := Sum.inl.inj h; cases h'),
        (fun h => by dsimp only [inlD] at h; have h' := Sum.inl.inj h; cases h')⟩,
      ⟨(fun h => by dsimp only [inrD, inlD] at h; cases h),
        (fun h => by dsimp only [inrD, inlD] at h; cases h)⟩,
      (fun h => by dsimp only [inlD] at h; have h' := Sum.inl.inj h; cases h')⟩
  · ext v
    simp only [t, M₁, L₁, R₁, BinTree.leafSet_node, BinTree.leafSet_leaf, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_univ, iff_true]
    cases v with
    | inl u =>
      fin_cases u
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr rfl
    | inr k =>
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
  · set M := max (p * q) (max (q * m) (p * m))
    have hM_pos : 1 ≤ M := le_trans (Nat.mul_pos hp hq) (le_max_left _ _)
    have hL1_le : D.nodeCost (.leaf (inrD 0)) (.leaf (inlD 0)) ≤ d * M :=
      hcost_L1.trans (Nat.mul_le_mul_left d (le_max_left _ _))
    have hR1_le : D.nodeCost (.leaf (inrD 1)) (.leaf (inlD 1)) ≤ d * M :=
      hcost_R1.trans (Nat.mul_le_mul_left d ((le_max_left _ _).trans (le_max_right _ _)))
    have hM1_le : D.nodeCost L₁ R₁ ≤ d * M :=
      hcost_M1.trans (Nat.le_mul_of_pos_right d hM_pos)
    have ht_le : D.nodeCost M₁ (.leaf (inlD 2)) ≤ d * M :=
      hcost_t.trans (Nat.mul_le_mul_left d ((le_max_right _ _).trans (le_max_right _ _)))
    change D.execTreeCost t ≤ d * M
    simp only [t, M₁, L₁, R₁, D.execTreeCost_node, D.execTreeCost_leaf]
    exact max_le ht_le (max_le (max_le hM1_le
      (max_le (max_le hL1_le (max_le (Nat.zero_le _) (Nat.zero_le _)))
              (max_le hR1_le (max_le (Nat.zero_le _) (Nat.zero_le _))))) (Nat.zero_le _))
  · have hs_inr0 : HyperTensorNetwork.subtreeHasSocket isSock (.leaf (inrD 0)) :=
      ⟨inrD 0, by simp , rfl⟩
    have hs_inr1 : HyperTensorNetwork.subtreeHasSocket isSock (.leaf (inrD 1)) :=
      ⟨inrD 1, by simp , rfl⟩
    have hns_inl0 : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (inlD 0)) := by
      rintro ⟨v, hv, h⟩; simp only [treeLeaves_leaf, List.mem_singleton] at hv; subst hv; cases h
    have hns_inl1 : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (inlD 1)) := by
      rintro ⟨v, hv, h⟩; simp only [treeLeaves_leaf, List.mem_singleton] at hv; subst hv; cases h
    have hns_inl2 : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (inlD 2)) := by
      rintro ⟨v, hv, h⟩; simp only [treeLeaves_leaf, List.mem_singleton] at hv; subst hv; cases h
    have hs_L1 : HyperTensorNetwork.subtreeHasSocket isSock L₁ :=
      ⟨inrD 0, by simp [L₁], rfl⟩
    have hs_R1 : HyperTensorNetwork.subtreeHasSocket isSock R₁ :=
      ⟨inrD 1, by simp [R₁], rfl⟩
    have hs_M1 : HyperTensorNetwork.subtreeHasSocket isSock M₁ :=
      ⟨inrD 0, by simp [M₁, L₁], rfl⟩
    have hpq_le : p * q ≤ d := (le_max_left _ _).trans hd_ge
    have hqm_le : q * m ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd_ge
    have hpm_le : p * m ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd_ge
    have ha_L1 : D.nodeAmortizedCost isSock (.leaf (inrD 0)) (.leaf (inlD 0)) ≤ d := by
      rw [D.nodeAmortizedCost_left hs_inr0 hns_inl0, treeFinset_leaf]
      exact max_le hvol_L1 (hvol_inr0.trans hpq_le)
    have ha_R1 : D.nodeAmortizedCost isSock (.leaf (inrD 1)) (.leaf (inlD 1)) ≤ d := by
      rw [D.nodeAmortizedCost_left hs_inr1 hns_inl1, treeFinset_leaf]
      exact max_le hvol_R1 (hvol_inr1.trans hqm_le)
    have ha_M1 : D.nodeAmortizedCost isSock L₁ R₁ ≤ d := by
      rw [D.nodeAmortizedCost_both hs_L1 hs_R1]
      exact hcost_M1
    have ha_t : D.nodeAmortizedCost isSock M₁ (.leaf (inlD 2)) ≤ d := by
      rw [D.nodeAmortizedCost_left hs_M1 hns_inl2]
      exact max_le (hvol_t.trans hpm_le) hvol_M1
    change D.execTreeAmortizedCost isSock t ≤ d
    simp only [t, M₁, L₁, R₁, D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf]
    exact max_le ha_t (max_le (max_le ha_M1
      (max_le (max_le ha_L1 (max_le (Nat.zero_le _) (Nat.zero_le _)))
              (max_le ha_R1 (max_le (Nat.zero_le _) (Nat.zero_le _))))) (Nat.zero_le _))

/-- `k`-fold Kronecker power of `mmStarRealization` via Theorem 5.1:
`3k + 2` vertices, loopless, `execTreeCost ≤ d^k * M`, and `execTreeOpCount ≤ (3k + 1) * d^k * M`.
-/
theorem exists_mm_kronPow_execTree (F : Type*) [CommSemiring F]
    (p q m d : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hd : 0 < d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm p q m : Cslib.Tensor F _ _ _))
    (hd_ge : max (p * q) (max (q * m) (p * m)) ≤ d) (k : ℕ) (hk : 0 < k) :
    let Rk := (mmStarRealization F p q m d hp hq hm hd hrank).kronPow k hk
    let Dk := Rk.attach 0
    Dk.IsLoopless ∧
    Fintype.card Dk.V = 3 * k + 2 ∧
    ∃ tk : BinTree Dk.V, Dk.IsExecTree tk ∧
      Dk.execTreeCost tk ≤ d ^ k * max (p * q) (max (q * m) (p * m)) ∧
      Dk.execTreeOpCount tk ≤ (3 * k + 1) * (d ^ k * max (p * q) (max (q * m) (p * m))) := by
  let R := mmStarRealization F p q m d hp hq hm hd hrank
  let Rk := R.kronPow k hk
  let Dk := Rk.attach 0
  have hll : Dk.IsLoopless :=
    Realization.kronPow_attach_isLoopless
      (mmStarRealization_core_isLoopless F p q m d hp hq hm hd hrank) k hk
  have hcard : Fintype.card Dk.V = 3 * k + 2 := by
    change Fintype.card ((Fin 3 × ULift.{0} (Fin k)) ⊕ Fin 2) = 3 * k + 2
    simp
  obtain ⟨t, ht, ht_cost, ht_amort⟩ :=
    exists_mmStar_execTree F p q m d hp hq hm hd hrank hd_ge
  obtain ⟨tk, htk, htk_cost⟩ := exists_kronPow_execTree R t ht k hk
  have hk_eq : k = (k - 1) + 1 := by omega
  have hcost_le : Dk.execTreeCost tk ≤ d ^ k * max (p * q) (max (q * m) (p * m)) := by
    calc Dk.execTreeCost tk
        ≤ ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
            (R.attach 0).execTreeCost t := htk_cost
      _ ≤ d ^ (k - 1) * (d * max (p * q) (max (q * m) (p * m))) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ht_amort _) ht_cost
      _ = (d ^ (k - 1) * d) * max (p * q) (max (q * m) (p * m)) := by ring
      _ = d ^ k * max (p * q) (max (q * m) (p * m)) := by
            congr 1; conv_rhs => rw [hk_eq, pow_succ]
  have hop_le : Dk.execTreeOpCount tk ≤
      (3 * k + 1) * (d ^ k * max (p * q) (max (q * m) (p * m))) := by
    have hin : binTreeInternalNodes tk + 1 = Fintype.card Dk.V := internalNodes_add_one_eq_card htk
    have hin_eq : binTreeInternalNodes tk = 3 * k + 1 := by omega
    exact (execTreeOpCount_le_internalNodes_mul_execTreeCost Dk tk).trans
      (by rw [hin_eq]; exact Nat.mul_le_mul_left _ hcost_le)
  exact ⟨hll, hcard, tk, htk, hcost_le, hop_le⟩

/-! ### Zero-padding `matMulMap n r m'` into `(matMulMap p q m).kronPow k` -/

/-- Any `Realization` of `(matMulMap F p q m).kronPow k hk` yields a `PaddedRealization` of
`matMulMap F n r m'` whenever `n ≤ p^k`, `r ≤ q^k`, and `m' ≤ m^k`. -/
@[expose] noncomputable def paddedMatMulOfKronPow {F : Type*} [CommSemiring F]
    {p q m k n r m' : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hk : 0 < k)
    (hn : 0 < n) (hr : 0 < r) (hm' : 0 < m')
    (hnp : n ≤ p ^ k) (hrq : r ≤ q ^ k) (hmm : m' ≤ m ^ k)
    (R : Realization ((matMulMap F p q m hp hq hm).kronPow k hk)) :
    PaddedRealization (matMulMap F n r m' hn hr hm') :=
  let ep : Fin n ↪ (ULift.{0} (Fin k) → Fin p) :=
    embedFinOfLeCard (by simp [hnp])
  let eq_ : Fin r ↪ (ULift.{0} (Fin k) → Fin q) :=
    embedFinOfLeCard (by simp [hrq])
  let em : Fin m' ↪ (ULift.{0} (Fin k) → Fin m) :=
    embedFinOfLeCard (by simp [hmm])
  { padded := (matMulMap F p q m hp hq hm).kronPow k hk
    arity_eq := rfl
    real := R
    inEmbed := fun s =>
      match s with
      | ⟨0, _⟩ =>
        ⟨fun pos e => match e with
            | (⟨0, _⟩, t) => ep (pos (0 : Fin 2)) t
            | (⟨_ + 1, _⟩, t) => eq_ (pos (1 : Fin 2)) t,
         fun pos₁ pos₂ h => by
          funext idx
          fin_cases idx
          · exact ep.injective (funext fun t => congrFun h ((0 : Fin 2), t))
          · exact eq_.injective (funext fun t => congrFun h ((1 : Fin 2), t))⟩
      | ⟨_ + 1, _⟩ =>
        ⟨fun pos e => match e with
            | (⟨0, _⟩, t) => eq_ (pos (0 : Fin 2)) t
            | (⟨_ + 1, _⟩, t) => em (pos (1 : Fin 2)) t,
         fun pos₁ pos₂ h => by
          funext idx
          fin_cases idx
          · exact eq_.injective (funext fun t => congrFun h ((0 : Fin 2), t))
          · exact em.injective (funext fun t => congrFun h ((1 : Fin 2), t))⟩
    outEmbed :=
      ⟨fun pos e => match e with
          | (⟨0, _⟩, t) => ep (pos (0 : Fin 2)) t
          | (⟨_ + 1, _⟩, t) => em (pos (1 : Fin 2)) t,
       fun pos₁ pos₂ h => by
        funext idx
        fin_cases idx
        · exact ep.injective (funext fun t => congrFun h ((0 : Fin 2), t))
        · exact em.injective (funext fun t => congrFun h ((1 : Fin 2), t))⟩
    hatTensor_eq := fun j j' => by
      classical
      rw [SocketedMap.hatTensor_kronPow]
      let j00 : Fin n := j (0 : Fin 2) (0 : Fin 2)
      let j01 : Fin r := j (0 : Fin 2) (1 : Fin 2)
      let j10 : Fin r := j (1 : Fin 2) (0 : Fin 2)
      let j11 : Fin m' := j (1 : Fin 2) (1 : Fin 2)
      let j'0 : Fin n := j' (0 : Fin 2)
      let j'1 : Fin m' := j' (1 : Fin 2)
      have hfactor : ∀ t : Fin k,
          (matMulMap F p q m hp hq hm).hatTensor
            (fun e =>
              match e with
              | .inl ⟨⟨0, _⟩, ⟨0, _⟩⟩ => ep j00 ⟨t⟩
              | .inl ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => eq_ j01 ⟨t⟩
              | .inl ⟨⟨_ + 1, _⟩, ⟨0, _⟩⟩ => eq_ j10 ⟨t⟩
              | .inl ⟨⟨_ + 1, _⟩, ⟨_ + 1, _⟩⟩ => em j11 ⟨t⟩
              | .inr ⟨0, _⟩ => ep j'0 ⟨t⟩
              | .inr ⟨_ + 1, _⟩ => em j'1 ⟨t⟩) =
          if ep j00 ⟨t⟩ = ep j'0 ⟨t⟩ ∧ eq_ j01 ⟨t⟩ = eq_ j10 ⟨t⟩ ∧
              em j11 ⟨t⟩ = em j'1 ⟨t⟩ then 1 else 0 := by
        intro t
        let jt : ∀ s : Fin 2, Position (Fin 2) (matMulInIdx p q m s) := fun s idx =>
          match s, idx with
          | ⟨0, _⟩, ⟨0, _⟩ => ep j00 ⟨t⟩
          | ⟨0, _⟩, ⟨_ + 1, _⟩ => eq_ j01 ⟨t⟩
          | ⟨_ + 1, _⟩, ⟨0, _⟩ => eq_ j10 ⟨t⟩
          | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => em j11 ⟨t⟩
        let jt' : Position (Fin 2) (matMulOutIdx p m) := fun idx =>
          match idx with
          | ⟨0, _⟩ => ep j'0 ⟨t⟩
          | ⟨_ + 1, _⟩ => em j'1 ⟨t⟩
        have hpos : (fun e : (matMulMap F p q m hp hq hm).AllModes =>
            match e with
            | .inl ⟨⟨0, _⟩, ⟨0, _⟩⟩ => ep j00 ⟨t⟩
            | .inl ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => eq_ j01 ⟨t⟩
            | .inl ⟨⟨_ + 1, _⟩, ⟨0, _⟩⟩ => eq_ j10 ⟨t⟩
            | .inl ⟨⟨_ + 1, _⟩, ⟨_ + 1, _⟩⟩ => em j11 ⟨t⟩
            | .inr ⟨0, _⟩ => ep j'0 ⟨t⟩
            | .inr ⟨_ + 1, _⟩ => em j'1 ⟨t⟩) =
            (matMulMap F p q m hp hq hm).combinePos jt jt' := by
          funext e
          cases e with
          | inl q' => rcases q' with ⟨s, idx⟩; fin_cases s <;> fin_cases idx <;> rfl
          | inr mo => fin_cases mo <;> rfl
        rw [hpos]
        refine (hatTensor_matMulMap (F := F) hp hq hm jt jt').trans ?_
        by_cases hc : ep j00 ⟨t⟩ = ep j'0 ⟨t⟩ ∧ eq_ j01 ⟨t⟩ = eq_ j10 ⟨t⟩ ∧
            em j11 ⟨t⟩ = em j'1 ⟨t⟩
        · trans (1 : F)
          · exact ite_eq_left_iff.mpr fun h => absurd hc h
          · exact (ite_eq_left_iff.mpr fun h => absurd hc h).symm
        · trans (0 : F)
          · exact ite_eq_right_iff.mpr fun h => absurd h hc
          · exact (ite_eq_right_iff.mpr fun h => absurd h hc).symm
      refine (Finset.prod_congr
        (g := fun t : Fin k =>
          if ep j00 ⟨t⟩ = ep j'0 ⟨t⟩ ∧ eq_ j01 ⟨t⟩ = eq_ j10 ⟨t⟩ ∧
              em j11 ⟨t⟩ = em j'1 ⟨t⟩ then (1 : F) else 0) rfl fun t _ => ?_).trans ?_
      · refine (congrArg (matMulMap F p q m hp hq hm).hatTensor
          (show _ = (fun e : (matMulMap F p q m hp hq hm).AllModes =>
              match e with
              | .inl ⟨⟨0, _⟩, ⟨0, _⟩⟩ => ep j00 ⟨t⟩
              | .inl ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => eq_ j01 ⟨t⟩
              | .inl ⟨⟨_ + 1, _⟩, ⟨0, _⟩⟩ => eq_ j10 ⟨t⟩
              | .inl ⟨⟨_ + 1, _⟩, ⟨_ + 1, _⟩⟩ => em j11 ⟨t⟩
              | .inr ⟨0, _⟩ => ep j'0 ⟨t⟩
              | .inr ⟨_ + 1, _⟩ => em j'1 ⟨t⟩) from funext fun e => by
            cases e with
            | inl q' => rcases q' with ⟨s, idx⟩; fin_cases s <;> fin_cases idx <;> rfl
            | inr mo => fin_cases mo <;> rfl)).trans (hfactor t)
      · have hRHS : (matMulMap F n r m' hn hr hm').hatTensor
            ((matMulMap F n r m' hn hr hm').combinePos j j') =
            if j00 = j'0 ∧ j01 = j10 ∧ j11 = j'1 then 1 else 0 := by
          refine (hatTensor_matMulMap (F := F) hn hr hm' j j').trans ?_
          by_cases hc : j00 = j'0 ∧ j01 = j10 ∧ j11 = j'1
          · trans (1 : F)
            · exact ite_eq_left_iff.mpr fun h => absurd hc h
            · exact (ite_eq_left_iff.mpr fun h => absurd hc h).symm
          · trans (0 : F)
            · exact ite_eq_right_iff.mpr fun h => absurd h hc
            · exact (ite_eq_right_iff.mpr fun h => absurd h hc).symm
        rw [hRHS]
        by_cases hcond : j00 = j'0 ∧ j01 = j10 ∧ j11 = j'1
        · rcases hcond with ⟨h1, h2, h3⟩
          simp only [h1, h2, h3, and_self, ↓reduceIte, Finset.prod_const_one]
        · simp only [hcond, ↓reduceIte]
          have hex : ∃ t : Fin k, ¬ (ep j00 ⟨t⟩ = ep j'0 ⟨t⟩ ∧
              eq_ j01 ⟨t⟩ = eq_ j10 ⟨t⟩ ∧ em j11 ⟨t⟩ = em j'1 ⟨t⟩) := by
            by_contra hall
            push Not at hall
            apply hcond
            refine ⟨ep.injective (funext fun ⟨t⟩ => (hall t).1),
              eq_.injective (funext fun ⟨t⟩ => (hall t).2.1),
              em.injective (funext fun ⟨t⟩ => (hall t).2.2)⟩
          rcases hex with ⟨t, ht⟩
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp only [ht, ↓reduceIte]) }

/-! ### Lemma 5.3: Fast rectangular matrix multiplication `⟨n, ⌊n^h⌋, n⟩` -/

/-- **Lemma 5.3**: For all constants `h > 0` and `ε > 0`, multiplying an `n × ⌊n^h⌋` matrix by
an `⌊n^h⌋ × n` matrix can be performed by a (zero-padded) tensor network execution in
`O(n^{ω(h) + ε})` operations (and `O(n^{ω(h) + ε})` cost). -/
theorem lemma_5_3_rectMatMul (F : Type*) [Field F] {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      let r : ℕ := Nat.floor ((n : ℝ) ^ h)
      have hr : 0 < r := Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hh.le)
      ∃ (P : PaddedRealization (matMulMap F n r n (by omega) hr (by omega)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤ C * (n : ℝ) ^ (omegaRect F h + ε) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ (omegaRect F h + ε) ∧
        ((P.real.attach 0).execTreeOpCount t : ℝ) ≤ C * (n : ℝ) ^ (omegaRect F h + ε) := by
  let δ₁ : ℝ := ε / 4
  let δ₂ : ℝ := min (h / 2) (h * ε / (8 * (h + 2 + ε)))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have hδ₂_lt : δ₂ < h := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨c, b, d, hc2, hb1, hb_lo, hb_hi, hd_ge, hd_hi, hrank⟩ :=
    exists_base_mm_rank_of_gt_omegaRect F hh hδ₁ hδ₂ hδ₂_lt
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) ((le_max_left (c * c) (c * b)).trans hd_ge)
  have hω_le : omegaRect F h ≤ h + 2 := (omegaRect_bounds F hh.le).2
  have hω_ge : 2 ≤ omegaRect F h := (le_max_left 2 (h + 1)).trans (omegaRect_bounds F hh.le).1
  have hexp_le : (omegaRect F h + δ₁) * (h / (h - δ₂)) ≤ omegaRect F h + ε / 2 := by
    have hhm : h / 2 ≤ h - δ₂ := by linarith [min_le_left (h / 2) (h * ε / (8 * (h + 2 + ε)))]
    have hhm_pos : 0 < h - δ₂ := by linarith
    have hδ₂_le : δ₂ ≤ h * ε / (8 * (h + 2 + ε)) := min_le_right _ _
    have hfrac : δ₂ / (h - δ₂) ≤ ε / (4 * (h + 2 + ε)) := by
      rw [div_le_div_iff₀ hhm_pos (by positivity : (0 : ℝ) < 4 * (h + 2 + ε))]
      have h1 : δ₂ * (8 * (h + 2 + ε)) ≤ h * ε :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (h + 2 + ε))).mp hδ₂_le
      nlinarith
    have hstep : (omegaRect F h + δ₁) * (δ₂ / (h - δ₂)) ≤ ε / 4 := by
      have hsum_le : omegaRect F h + δ₁ ≤ h + 2 + ε := by linarith [show δ₁ = ε / 4 from rfl]
      calc (omegaRect F h + δ₁) * (δ₂ / (h - δ₂))
          ≤ (h + 2 + ε) * (ε / (4 * (h + 2 + ε))) :=
            mul_le_mul hsum_le hfrac (by positivity) (by positivity)
        _ = ε / 4 := by field_simp
    have hid : (omegaRect F h + δ₁) * (h / (h - δ₂)) =
        omegaRect F h + δ₁ + (omegaRect F h + δ₁) * (δ₂ / (h - δ₂)) := by
      field_simp; ring
    linarith [show δ₁ = ε / 4 from rfl]
  let M_base : ℕ := max (c * c) (max (c * b) (c * c))
  have hM_eq : M_base = max (c * c) (c * b) := by
    simp only [M_base]; omega
  let α_log : ℝ := h / ((h - δ₂) * Real.log (c : ℝ))
  have hα_pos : 0 < α_log := by
    have : 0 < h - δ₂ := by linarith
    positivity
  let C_log : ℝ := (3 * α_log + 7) * (1 / (ε / 2) + 1)
  let C_const : ℝ := C_log * (d : ℝ) * (M_base : ℝ)
  have hC_pos : 0 < C_const := by
    have hM_pos : (0 : ℝ) < M_base := by
      rw [hM_eq]; exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hc1 hc1) (le_max_left _ _)
    have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
    positivity
  refine ⟨C_const, hC_pos, fun n hn => ?_⟩
  intro r hr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let k : ℕ := max 1 (Nat.ceil (α_log * Real.log (n : ℝ)))
  have hk_pos : 0 < k := le_max_left 1 _
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hk_ge_real : α_log * Real.log (n : ℝ) ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (α_log * Real.log (n : ℝ)) : ℝ) ≤ k := by
      exact_mod_cast le_max_right 1 _
    exact (Nat.le_ceil _).trans h1
  have hk_le_real : (k : ℝ) ≤ α_log * Real.log (n : ℝ) + 1 := by
    by_cases h0 : Nat.ceil (α_log * Real.log (n : ℝ)) = 0
    · have hk1 : k = 1 := by simp [k, h0]
      rw [hk1]; push_cast; linarith [mul_nonneg hα_pos.le hlogn_nn]
    · have hk_eq : k = Nat.ceil (α_log * Real.log (n : ℝ)) := by
        simp only [k]; omega
      rw [hk_eq]
      exact (Nat.ceil_lt_add_one (mul_nonneg hα_pos.le hlogn_nn)).le
  -- Check `r ≤ b ^ k` and `n ≤ c ^ k`.
  have hr_le_bk : r ≤ b ^ k := by
    have h1 : (n : ℝ) ^ h ≤ (c : ℝ) ^ ((h - δ₂) * (k : ℝ)) := by
      have hlog_ineq : h * Real.log (n : ℝ) ≤ (h - δ₂) * (k : ℝ) * Real.log (c : ℝ) := by
        have hhm_pos : 0 < h - δ₂ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hk_ge_real
          (mul_nonneg hhm_pos.le hlogc_pos.le)
        have hsimp : (h - δ₂) * Real.log (c : ℝ) * (α_log * Real.log (n : ℝ)) =
            h * Real.log (n : ℝ) := by
          dsimp only [α_log]; field_simp
        linarith
      calc (n : ℝ) ^ h = Real.exp (h * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn0]; ring_nf
        _ ≤ Real.exp ((h - δ₂) * (k : ℝ) * Real.log (c : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
        _ = (c : ℝ) ^ ((h - δ₂) * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos hc0]; ring_nf
    have h2 : (c : ℝ) ^ ((h - δ₂) * (k : ℝ)) ≤ (b : ℝ) ^ k := by
      rw [← Real.rpow_natCast (b : ℝ) k]
      calc (c : ℝ) ^ ((h - δ₂) * (k : ℝ))
          = ((c : ℝ) ^ (h - δ₂)) ^ (k : ℝ) := by rw [Real.rpow_mul hc0.le]
        _ ≤ (b : ℝ) ^ (k : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hc0.le _) hb_lo (Nat.cast_nonneg k)
    have hr_le : (r : ℝ) ≤ (n : ℝ) ^ h := Nat.floor_le (Real.rpow_nonneg hn0.le h)
    exact_mod_cast hr_le.trans (h1.trans h2)
  have hn_le_ck : n ≤ c ^ k := by
    have hlog_ineq : Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (c : ℝ) := by
      have hhm_le : h - δ₂ ≤ h := by linarith
      have hhm_pos : 0 < h - δ₂ := by linarith
      have hge1 : 1 ≤ h / (h - δ₂) := (one_le_div hhm_pos).mpr hhm_le
      have h1 : Real.log (n : ℝ) / Real.log (c : ℝ) ≤ α_log * Real.log (n : ℝ) := by
        have hmul : (1 : ℝ) * (Real.log (n : ℝ) / Real.log (c : ℝ)) ≤
            (h / (h - δ₂)) * (Real.log (n : ℝ) / Real.log (c : ℝ)) :=
          mul_le_mul_of_nonneg_right hge1 (div_nonneg hlogn_nn hlogc_pos.le)
        dsimp only [α_log]
        linarith [show h / ((h - δ₂) * Real.log (c : ℝ)) * Real.log (n : ℝ) =
            (h / (h - δ₂)) * (Real.log (n : ℝ) / Real.log (c : ℝ)) by field_simp]
      exact (div_le_iff₀ hlogc_pos).mp (h1.trans hk_ge_real)
    have h1 : (n : ℝ) ≤ (c : ℝ) ^ k := by
      rw [← Real.rpow_natCast (c : ℝ) k]
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn0).symm
        _ ≤ Real.exp ((k : ℝ) * Real.log (c : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
        _ = (c : ℝ) ^ (k : ℝ) := by rw [Real.rpow_def_of_pos hc0]; ring_nf
    exact_mod_cast h1
  have hd_ge' : max (c * b) (max (b * c) (c * c)) ≤ d := by
    have hbc : b * c = c * b := mul_comm b c
    rw [hbc]; omega
  obtain ⟨hll, _, tk, htk, htk_cost, htk_op⟩ :=
    exists_mm_kronPow_execTree F c b c d hc1 hb1 hc1 hd_pos hrank hd_ge' k hk_pos
  let P := paddedMatMulOfKronPow hc1 hb1 hc1 hk_pos (by omega) hr (by omega)
    hn_le_ck hr_le_bk hn_le_ck
    ((mmStarRealization F c b c d hc1 hb1 hc1 hd_pos hrank).kronPow k hk_pos)
  -- Bound `d ^ k ≤ d * n ^ (omegaRect F h + ε / 2)`.
  have hdk_le : ((d ^ k : ℕ) : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (omegaRect F h + ε / 2) := by
    have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hpow_step : (d : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (omegaRect F h + ε / 2) := by
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ α_log * Real.log (n : ℝ) := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; linarith
      calc (d : ℝ) ^ (k - 1)
          = (d : ℝ) ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (omegaRect F h + δ₁)) ^ ((k - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = (c : ℝ) ^ ((omegaRect F h + δ₁) * ((k - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul hc0.le]
        _ ≤ (c : ℝ) ^ ((omegaRect F h + δ₁) * (α_log * Real.log (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc1)
              (mul_le_mul_of_nonneg_left hk1_le (by linarith))
        _ = (n : ℝ) ^ ((omegaRect F h + δ₁) * (h / (h - δ₂))) := by
            rw [Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hn0]
            congr 1; dsimp only [α_log]; field_simp
        _ ≤ (n : ℝ) ^ (omegaRect F h + ε / 2) :=
            Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    have hk_eq : k = (k - 1) + 1 := by omega
    push_cast
    calc (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) := by conv_lhs => rw [hk_eq, pow_succ]
      _ ≤ (n : ℝ) ^ (omegaRect F h + ε / 2) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_step hd_rpos.le
      _ = (d : ℝ) * (n : ℝ) ^ (omegaRect F h + ε / 2) := mul_comm _ _
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ (ε / 2) := by
    have hlog := log_add_one_le_rpow (by linarith : (0 : ℝ) < ε / 2) hn
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤ (3 * α_log + 7) * (Real.log (n : ℝ) + 1) := by
      push_cast; nlinarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * α_log + 7) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ (3 * α_log + 7) * ((1 / (ε / 2) + 1) * (n : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ (ε / 2) := by dsimp only [C_log]; ring
  have hM_eq' : max (c * b) (max (b * c) (c * c)) = M_base := by
    have hbc : b * c = c * b := mul_comm b c
    rw [hbc, hM_eq]; omega
  have hop_real : ((P.real.attach 0).execTreeOpCount tk : ℝ) ≤
      C_const * (n : ℝ) ^ (omegaRect F h + ε) := by
    have h1 : ((P.real.attach 0).execTreeOpCount tk : ℝ) ≤
        ((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * (M_base : ℝ)) := by
      have h' : (P.real.attach 0).execTreeOpCount tk ≤ (3 * k + 1) * (d ^ k * M_base) := by
        rw [← hM_eq']
        exact htk_op
      exact_mod_cast h'
    have hM_nn : (0 : ℝ) ≤ M_base := Nat.cast_nonneg _
    have hdk_nn : (0 : ℝ) ≤ ((d ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((P.real.attach 0).execTreeOpCount tk : ℝ)
        ≤ ((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * (M_base : ℝ)) := h1
      _ ≤ (C_log * (n : ℝ) ^ (ε / 2)) *
            (((d : ℝ) * (n : ℝ) ^ (omegaRect F h + ε / 2)) * (M_base : ℝ)) :=
          mul_le_mul h3k_le (mul_le_mul_of_nonneg_right hdk_le hM_nn)
            (mul_nonneg hdk_nn hM_nn) (by positivity)
      _ = C_const * ((n : ℝ) ^ (omegaRect F h + ε / 2) * (n : ℝ) ^ (ε / 2)) := by
            dsimp only [C_const]; ring
      _ = C_const * (n : ℝ) ^ (omegaRect F h + ε) := by
            rw [← Real.rpow_add hn0]; congr 2; ring
  have hcost_le_op : (P.real.attach 0).execTreeCost tk ≤ (P.real.attach 0).execTreeOpCount tk := by
    have hgen : ∀ (D : HyperTensorNetwork.{0} F) (u : BinTree D.V),
        D.execTreeCost u ≤ D.execTreeOpCount u := fun D u => by
      induction u with
      | leaf _ => simp
      | node l r ihl ihr =>
        simp only [D.execTreeCost_node, D.execTreeOpCount_node]
        omega
    exact hgen (P.real.attach 0) tk
  have hreal_cost : P.real.cost ≤ (P.real.attach 0).execTreeCost tk :=
    HyperTensorNetwork.netCost_le_execTreeCost hll htk
  refine ⟨P, tk, hll, htk, ?_, ?_, hop_real⟩
  · exact (by exact_mod_cast hreal_cost.trans hcost_le_op : (P.real.cost : ℝ) ≤ _).trans hop_real
  · exact (by exact_mod_cast hcost_le_op : ((P.real.attach 0).execTreeCost tk : ℝ) ≤ _).trans
      hop_real


end Papers.toc_v018a016
