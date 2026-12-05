/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import PaperLib.Combinatorics.SimpleGraph.ProjectiveCore
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth
public import PaperLib.Computability.ParameterizedComplexity.BaseExpTime

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Problem Encodings, Structural Preliminaries, and $H_i$-Projectivity (`arXiv:2210.06845`)

This module establishes the computational problem carriers and multi-tape Turing machine encodings
for $\textsc{Hom}(H)$ (both parameterized by $\mathrm{cw}(G)$ on general input graphs and given an
explicit clique-width $k$-expression) and $\textsc{HomExt}(H)$, recalls and instantiates all
structural observations from Sections 2 and 4 of Ganian, Hamm, Korchemna, Okrasa, and Simonov
(`arXiv:2210.06845`) (including `signatureNumber_eq_prod_of_factorization` and
`obs_core_factors`), constructs the Figure 1 wheel-graph separation $s(K_3) < s(W_6)$, and defines
$H_i$-idempotency, $H_i$-projectivity, and the Prime Projectivity Conjecture
(`con:prime-projective`). -/

public section

open Cslib.Complexity Function PaperLib PaperLib.Computability PaperLib.SimpleGraph Set
open Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

universe u

/-- Compatibility alias for `PaperLib.SimpleGraph.IsGraphCore`. -/
abbrev IsHomCore {V : Type*} (H : _root_.SimpleGraph V) : Prop :=
  IsGraphCore H

theorem isHomCore_top {V : Type*} [Finite V] : IsHomCore (⊤ : _root_.SimpleGraph V) :=
  isGraphCore_top

theorem card_le_signatureNumber_of_isHomCore {V : Type*} [Finite V] [Nontrivial V]
    {H : _root_.SimpleGraph V} (hH : IsHomCore H) : Nat.card V ≤ signatureNumber H :=
  card_le_signatureNumber_of_isGraphCore hH

theorem isHomCore_iff_forall_injective {V : Type*} [Finite V] {H : _root_.SimpleGraph V} :
    IsHomCore H ↔ ∀ f : H →g H, Function.Injective f :=
  isGraphCore_iff_forall_injective

/-! ### 1. Computational Problem Definitions and Encodings -/

/-- The **Graph Homomorphism** decision problem $\textsc{Hom}(H)$ on encoded input graphs
`G : Cslib.Complexity.Graph`: instances `G` such that `G.induced` maps homomorphically to `H`. -/
@[expose]
def HomProblem {W : Type} (H : _root_.SimpleGraph W) : Set Graph :=
  {G : Graph | Nonempty (G.induced →g H)}

theorem mem_homProblem_iff {W : Type} {H : _root_.SimpleGraph W} {G : Graph} :
    G ∈ HomProblem H ↔ Nonempty (G.induced →g H) :=
  Iff.rfl

/-- Clique-width parameter $\mathrm{cw}(G)$ on `Cslib.Complexity.Graph`. -/
@[expose]
noncomputable def cwParam (G : Graph) : ℕ :=
  G.induced.cliqueWidth

theorem cwParam_eq_cliqueWidth (G : Graph) : cwParam G = G.induced.cliqueWidth :=
  rfl

/-- Encoded clique-width expression input `(width, ops)` in post-order (Reverse Polish Notation):
* `(0, (l, _))`: `.vertex ⟨l, _⟩` if `l < width`, else `.empty`,
* `(1, _)`: `.union` of the top two expressions on the stack,
* `(2, (a, b))`: `.join ⟨a, _⟩ ⟨b, _⟩` when `a < width`, `b < width`, `a ≠ b`,
* `(3, (a, b))`: `.relabel ⟨a, _⟩ ⟨b, _⟩` when `a < width`, `b < width`, `a ≠ b`. -/
@[ext]
structure CwInput where
  /-- Label budget `k`. -/
  width : ℕ
  /-- Post-order instruction list. -/
  ops : List (ℕ × (ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `CwInput` for multi-tape Turing machines. -/
enc_structure encCwInput : CwInput where
  width : encNat,
  ops : (encList (encPair encNat (encPair encNat encNat)))

attribute [local fun_prop] encCwInput_width_polyTime encCwInput_ops_polyTime encCwInput_mk_polyTime

/-- Execute one RPN instruction on a stack of `SimpleGraph.CwExpr k` expressions. -/
@[expose]
def evalCwOp (k : ℕ) (stk : List (_root_.SimpleGraph.CwExpr k))
    (op : ℕ × (ℕ × ℕ)) : List (_root_.SimpleGraph.CwExpr k) :=
  match op.1 with
  | 0 =>
      if h : op.2.1 < k then (.vertex ⟨op.2.1, h⟩) :: stk
      else .empty :: stk
  | 1 =>
      match stk with
      | e₂ :: e₁ :: rest => (.union e₁ e₂) :: rest
      | _ => stk
  | 2 =>
      match stk with
      | e :: rest =>
          if ha : op.2.1 < k then
            if hb : op.2.2 < k then
              if hne : (⟨op.2.1, ha⟩ : Fin k) ≠ ⟨op.2.2, hb⟩ then
                (.join ⟨op.2.1, ha⟩ ⟨op.2.2, hb⟩ hne e) :: rest
              else e :: rest
            else e :: rest
          else e :: rest
      | [] => []
  | 3 =>
      match stk with
      | e :: rest =>
          if ha : op.2.1 < k then
            if hb : op.2.2 < k then
              if hne : (⟨op.2.1, ha⟩ : Fin k) ≠ ⟨op.2.2, hb⟩ then
                (.relabel ⟨op.2.1, ha⟩ ⟨op.2.2, hb⟩ hne e) :: rest
              else e :: rest
            else e :: rest
          else e :: rest
      | [] => []
  | _ => stk

/-- Evaluate an RPN instruction list to a stack of `CwExpr k` expressions. -/
@[expose]
def evalCwOps (k : ℕ) (ops : List (ℕ × (ℕ × ℕ)))
    (stk : List (_root_.SimpleGraph.CwExpr k)) : List (_root_.SimpleGraph.CwExpr k) :=
  ops.foldl (evalCwOp k) stk

@[simp]
theorem evalCwOps_nil (k : ℕ) (stk : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOps k [] stk = stk :=
  rfl

@[simp]
theorem evalCwOps_cons (k : ℕ) (op : ℕ × (ℕ × ℕ)) (ops : List (ℕ × (ℕ × ℕ)))
    (stk : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOps k (op :: ops) stk = evalCwOps k ops (evalCwOp k stk op) :=
  rfl

@[simp]
theorem evalCwOps_append (k : ℕ) (ops₁ ops₂ : List (ℕ × (ℕ × ℕ)))
    (stk : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOps k (ops₁ ++ ops₂) stk = evalCwOps k ops₂ (evalCwOps k ops₁ stk) :=
  List.foldl_append

theorem evalCwOp_zero_lt {k a b : ℕ} (ha : a < k) (stk : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOp k stk (0, (a, b)) = (.vertex ⟨a, ha⟩) :: stk := by
  simp [evalCwOp, ha]

theorem evalCwOp_zero_not_lt {k a b : ℕ} (ha : ¬ a < k)
    (stk : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOp k stk (0, (a, b)) = .empty :: stk := by
  simp [evalCwOp, ha]

@[simp]
theorem evalCwOp_one_nil (k : ℕ) (ab : ℕ × ℕ) : evalCwOp k [] (1, ab) = [] :=
  rfl

@[simp]
theorem evalCwOp_one_singleton (k : ℕ) (e : _root_.SimpleGraph.CwExpr k) (ab : ℕ × ℕ) :
    evalCwOp k [e] (1, ab) = [e] :=
  rfl

@[simp]
theorem evalCwOp_one_cons_cons (k : ℕ) (e₂ e₁ : _root_.SimpleGraph.CwExpr k)
    (rest : List (_root_.SimpleGraph.CwExpr k)) (ab : ℕ × ℕ) :
    evalCwOp k (e₂ :: e₁ :: rest) (1, ab) = (.union e₁ e₂) :: rest :=
  rfl

@[simp]
theorem evalCwOp_two_nil (k : ℕ) (ab : ℕ × ℕ) : evalCwOp k [] (2, ab) = [] :=
  rfl

theorem evalCwOp_two_cons_of_valid {k a b : ℕ} (ha : a < k) (hb : b < k)
    (hne : (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩) (e : _root_.SimpleGraph.CwExpr k)
    (rest : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOp k (e :: rest) (2, (a, b)) = (.join ⟨a, ha⟩ ⟨b, hb⟩ hne e) :: rest := by
  simp [evalCwOp, ha, hb, hne]

theorem evalCwOp_two_cons_of_invalid {k a b : ℕ} (h : ¬ (a < k ∧ b < k ∧ a ≠ b))
    (e : _root_.SimpleGraph.CwExpr k) (rest : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOp k (e :: rest) (2, (a, b)) = e :: rest := by
  unfold evalCwOp
  by_cases ha : a < k
  · by_cases hb : b < k
    · have hab : a = b := by tauto
      have hfeq : (⟨a, ha⟩ : Fin k) = ⟨b, hb⟩ := Fin.ext hab
      simp [ha, hb, hfeq]
    · simp [ha, hb]
  · simp [ha]

@[simp]
theorem evalCwOp_three_nil (k : ℕ) (ab : ℕ × ℕ) : evalCwOp k [] (3, ab) = [] :=
  rfl

theorem evalCwOp_three_cons_of_valid {k a b : ℕ} (ha : a < k) (hb : b < k)
    (hne : (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩) (e : _root_.SimpleGraph.CwExpr k)
    (rest : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOp k (e :: rest) (3, (a, b)) = (.relabel ⟨a, ha⟩ ⟨b, hb⟩ hne e) :: rest := by
  simp [evalCwOp, ha, hb, hne]

theorem evalCwOp_three_cons_of_invalid {k a b : ℕ} (h : ¬ (a < k ∧ b < k ∧ a ≠ b))
    (e : _root_.SimpleGraph.CwExpr k) (rest : List (_root_.SimpleGraph.CwExpr k)) :
    evalCwOp k (e :: rest) (3, (a, b)) = e :: rest := by
  unfold evalCwOp
  by_cases ha : a < k
  · by_cases hb : b < k
    · have hab : a = b := by tauto
      have hfeq : (⟨a, ha⟩ : Fin k) = ⟨b, hb⟩ := Fin.ext hab
      simp [ha, hb, hfeq]
    · simp [ha, hb]
  · simp [ha]

theorem evalCwOp_of_ne {k tag : ℕ} (h0 : tag ≠ 0) (h1 : tag ≠ 1) (h2 : tag ≠ 2) (h3 : tag ≠ 3)
    (stk : List (_root_.SimpleGraph.CwExpr k)) (ab : ℕ × ℕ) :
    evalCwOp k stk (tag, ab) = stk := by
  rcases tag with _ | _ | _ | _ | _ <;> simp_all [evalCwOp]

theorem length_evalCwOp_le (k : ℕ) (stk : List (_root_.SimpleGraph.CwExpr k))
    (op : ℕ × (ℕ × ℕ)) : (evalCwOp k stk op).length ≤ stk.length + 1 := by
  rcases op with ⟨t, a, b⟩
  rcases t with _ | _ | _ | _ | _ <;>
    rcases stk with _ | ⟨_, _ | _⟩ <;> simp [evalCwOp] <;> split_ifs <;> simp

/-- Decode a `CwInput` into its `SimpleGraph.CwExpr inp.width`. -/
@[expose]
def CwInput.toCwExpr (inp : CwInput) : _root_.SimpleGraph.CwExpr inp.width :=
  (evalCwOps inp.width inp.ops []).headD .empty

/-- Serialize any `e : SimpleGraph.CwExpr k` into its RPN instruction list. -/
@[expose]
def cwExprToOps {k : ℕ} : _root_.SimpleGraph.CwExpr k → List (ℕ × (ℕ × ℕ))
  | .empty => [(0, (k, 0))]
  | .vertex l => [(0, (l.1, 0))]
  | .union e₁ e₂ => cwExprToOps e₁ ++ cwExprToOps e₂ ++ [(1, (0, 0))]
  | .join a b _ e => cwExprToOps e ++ [(2, (a.1, b.1))]
  | .relabel a b _ e => cwExprToOps e ++ [(3, (a.1, b.1))]

/-- Canonical embedding of `SimpleGraph.CwExpr k` into `CwInput`. -/
@[expose]
def CwInput.ofCwExpr {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) : CwInput :=
  ⟨k, cwExprToOps e⟩

theorem evalCwOps_cwExprToOps {k : ℕ} :
    ∀ (e : _root_.SimpleGraph.CwExpr k) (stk : List (_root_.SimpleGraph.CwExpr k)),
      evalCwOps k (cwExprToOps e) stk = e :: stk
  | .empty, stk => by simp [cwExprToOps, evalCwOps, evalCwOp]
  | .vertex l, stk => by simp [cwExprToOps, evalCwOps, evalCwOp, l.isLt]
  | .union e₁ e₂, stk => by
      simp only [cwExprToOps, evalCwOps, List.foldl_append]
      change evalCwOps k [(1, (0, 0))] (evalCwOps k (cwExprToOps e₂)
        (evalCwOps k (cwExprToOps e₁) stk)) = _
      rw [evalCwOps_cwExprToOps e₁, evalCwOps_cwExprToOps e₂]
      rfl
  | .join a b hne e, stk => by
      simp only [cwExprToOps, evalCwOps, List.foldl_append]
      change evalCwOps k [(2, (a.1, b.1))] (evalCwOps k (cwExprToOps e) stk) = _
      rw [evalCwOps_cwExprToOps e]
      simp [evalCwOps, evalCwOp, a.isLt, b.isLt, hne]
  | .relabel a b hne e, stk => by
      simp only [cwExprToOps, evalCwOps, List.foldl_append]
      change evalCwOps k [(3, (a.1, b.1))] (evalCwOps k (cwExprToOps e) stk) = _
      rw [evalCwOps_cwExprToOps e]
      simp [evalCwOps, evalCwOp, a.isLt, b.isLt, hne]

/-- Every `SimpleGraph.CwExpr k` round-trips losslessly through `CwInput`. -/
@[simp]
theorem CwInput.toCwExpr_ofCwExpr {k : ℕ} (e : _root_.SimpleGraph.CwExpr k) :
    (CwInput.ofCwExpr e).toCwExpr = e := by
  simp [CwInput.ofCwExpr, CwInput.toCwExpr, evalCwOps_cwExprToOps]

/-- The **Graph Homomorphism** decision problem $\textsc{Hom}(H)$ when given a clique-width
expression `inp : CwInput` of width `inp.width`. -/
@[expose]
def HomGivenCw {W : Type} (H : _root_.SimpleGraph W) : Set CwInput :=
  {inp : CwInput | Nonempty (inp.toCwExpr.graph →g H)}

theorem mem_homGivenCw_iff {W : Type} {H : _root_.SimpleGraph W} {inp : CwInput} :
    inp ∈ HomGivenCw H ↔ Nonempty (inp.toCwExpr.graph →g H) :=
  Iff.rfl

/-- Symmetric-graph variant of `HomGivenCw` for factors $H_i$ possibly with loops
(`cor:algorithm-factors`). -/
@[expose]
def SymmHomGivenCw {W : Type} (H : SymmGraph W) : Set CwInput :=
  {inp : CwInput | Nonempty (SymmHom (ofSimpleGraph inp.toCwExpr.graph) H)}

theorem mem_symmHomGivenCw_iff {W : Type} {H : SymmGraph W} {inp : CwInput} :
    inp ∈ SymmHomGivenCw H ↔ Nonempty (SymmHom (ofSimpleGraph inp.toCwExpr.graph) H) :=
  Iff.rfl

@[simp]
theorem symmHomGivenCw_ofSimpleGraph {W : Type} (H : _root_.SimpleGraph W) :
    SymmHomGivenCw (ofSimpleGraph H) = HomGivenCw H := by
  ext inp
  exact ⟨fun ⟨f⟩ ↦ ⟨symmHomEquivSimpleGraphHom f⟩,
    fun ⟨f⟩ ↦ ⟨symmHomEquivSimpleGraphHom.symm f⟩⟩

/-- Instance `(G', h')` of the **Homomorphism Extension** problem $\textsc{HomExt}(H)$ over target
vertex type `W`. -/
@[ext]
structure HomExtInst (W : Type) where
  /-- Input graph `G'`. -/
  graph : Graph
  /-- Partial precoloring list `(v, w)` specifying $h' \colon V' \to W$ on $V' \subseteq V(G')$. -/
  precolor : List (ℕ × W)
  deriving DecidableEq, Repr

instance instInhabitedHomExtInst (W : Type) : Inhabited (HomExtInst W) :=
  ⟨⟨default, []⟩⟩

/-- Framed binary encoding of `HomExtInst W` given an encoding `encW : W ↪ List Bool` of the fixed
target vertex set `W`. -/
enc_structure encHomExtInst (W : Type) (encW : W ↪ List Bool) : HomExtInst W where
  graph : encGraph,
  precolor : (encList (encPair encNat encW))

/-- Canonical binary encoding of any finite target vertex type `W` enumerated by `eW : W ≃ Fin r`.
-/
@[expose]
def encOfEquivFin {W : Type} {r : ℕ} (eW : W ≃ Fin r) : W ↪ List Bool :=
  (eW.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩).trans encNat

/-- Partial function $h' \colon V(G') \to \mathrm{Option}\ W$ represented by `inst.precolor` (first
entry for each vertex id `v`). -/
@[expose]
def HomExtInst.partialMap {W : Type} (inst : HomExtInst W)
    (v : {u // u ∈ inst.graph.vertices}) : Option W :=
  (inst.precolor.find? fun p ↦ p.1 == v.1).map Prod.snd

theorem HomExtInst.partialMap_apply {W : Type} (inst : HomExtInst W)
    (v : {u // u ∈ inst.graph.vertices}) :
    inst.partialMap v = (inst.precolor.find? fun p ↦ p.1 == v.1).map Prod.snd :=
  rfl

/-- A homomorphism `h : inst.graph.induced →g H` **extends** `inst` if `h v = w` whenever
`inst.partialMap v = some w`. -/
@[expose]
def HomExtInst.IsExtension {W : Type} {H : _root_.SimpleGraph W} (inst : HomExtInst W)
    (h : inst.graph.induced →g H) : Prop :=
  ∀ (v : {u // u ∈ inst.graph.vertices}) (w : W), inst.partialMap v = some w → h v = w

theorem HomExtInst.isExtension_iff {W : Type} {H : _root_.SimpleGraph W} {inst : HomExtInst W}
    {h : inst.graph.induced →g H} :
    inst.IsExtension h ↔
      ∀ (v : {u // u ∈ inst.graph.vertices}) (w : W), inst.partialMap v = some w → h v = w :=
  Iff.rfl

/-- The **Homomorphism Extension** decision problem $\textsc{HomExt}(H)$. -/
@[expose]
def HomExtProblem {W : Type} (H : _root_.SimpleGraph W) : Set (HomExtInst W) :=
  {inst : HomExtInst W | ∃ h : inst.graph.induced →g H, inst.IsExtension h}

theorem mem_homExtProblem_iff {W : Type} {H : _root_.SimpleGraph W} {inst : HomExtInst W} :
    inst ∈ HomExtProblem H ↔ ∃ h : inst.graph.induced →g H, inst.IsExtension h :=
  Iff.rfl

/-- Clique-width parameter $\mathrm{cw}(G')$ of a $\textsc{HomExt}(H)$ instance `(G', h')`. -/
@[expose]
noncomputable def homExtCwParam {W : Type} (inst : HomExtInst W) : ℕ :=
  inst.graph.induced.cliqueWidth

/-! ### 2. Preliminaries and Section 4 Observations (`obs:trivial-cores` – `obs:core-factors`) -/

/-- **Observation (`obs:trivial-cores`, symmetric graphs)**: a finite nonempty symmetric graph `H`
is trivial if and only if it is bipartite or contains a loop. -/
theorem obs_trivial_cores {V : Type*} [Finite V] [Nonempty V] (H : SymmGraph V) :
    IsTrivialSymmGraph H ↔ IsSymmBipartite H ∨ ∃ v : V, H.Adj v v :=
  isTrivialSymmGraph_iff

/-- **Observation (`obs:trivial-cores`, loopless simple graphs)**: a finite nonempty simple graph
`H` is trivial if and only if `H` is $2$-colorable (bipartite). -/
theorem obs_trivial_cores_simple {V : Type*} [Finite V] [Nonempty V] (H : _root_.SimpleGraph V) :
    IsTrivialGraph H ↔ H.Colorable 2 :=
  isTrivialGraph_iff

/-- **Observation (`obs:st-mst`)**: for any simple graph `H` and $A, B \subseteq V(H)$,
$S_H(A \cup B) = S_H(A) \cap S_H(B)$ and $A \subseteq S_H(S_H(A))$. -/
theorem obs_st_mst {V : Type*} (H : _root_.SimpleGraph V) (A B : Set V) :
    sigSet H (A ∪ B) = sigSet H A ∩ sigSet H B ∧ A ⊆ sigSet H (sigSet H A) :=
  ⟨sigSet_union H A B, subset_sigSet_sigSet H A⟩

/-- **Observation (`obs:sh-reverse`)**: for any simple graph `H` and $A \in \mathcal{S}(H)$,
$S_H(S_H(A)) = A$. -/
theorem obs_sh_reverse {V : Type*} (H : _root_.SimpleGraph V) {A : Set V}
    (hA : A ∈ SignatureSets H) : sigSet H (sigSet H A) = A :=
  sigSet_sigSet_eq hA

/-- **Observation (`obs:sh-bound`)**: for any finite nonempty loopless graph `H`,
$s(H) \le 2^{|V(H)|} - 2$, with equality if and only if `H` is a complete graph (`H = ⊤`). -/
theorem obs_sh_bound {V : Type*} [Finite V] [Nonempty V] (H : _root_.SimpleGraph V) :
    signatureNumber H ≤ 2 ^ Nat.card V - 2 ∧
      (signatureNumber H = 2 ^ Nat.card V - 2 ↔ H = ⊤) :=
  ⟨signatureNumber_le_two_pow_sub_two H, signatureNumber_eq_two_pow_sub_two_iff_eq_top⟩

/-- **Observation (`obs:sh-mh`)**: for any simple graph `H`, $\mathcal{S}(H) = \mathcal{M}(H)$. -/
theorem obs_sh_mh {V : Type*} (H : _root_.SimpleGraph V) :
    SignatureSets H = MaxWitnesses H :=
  signatureSets_eq_maxWitnesses H

/-- **Observation (`obs:sh-cores`)**: for any finite core `H` on at least $2$ vertices,
$|V(H)| \le s(H)$. -/
theorem obs_sh_cores {V : Type*} [Finite V] [Nontrivial V] {H : _root_.SimpleGraph V}
    (hH : IsHomCore H) : Nat.card V ≤ signatureNumber H :=
  card_le_signatureNumber_of_isHomCore hH

/-- The $7$-vertex wheel graph $W_6$ from Figure 1 (`main-homocliquewidth.tex:355-415`): center hub
`0` adjacent to all `6` rim vertices `1, 2, 3, 4, 5, 6`, which form a $6$-cycle. -/
@[expose]
def wheelGraph6 : _root_.SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧
      (u.1 = 0 ∨ v.1 = 0 ∨
        (1 ≤ u.1 ∧ 1 ≤ v.1 ∧
          ((u.1 % 6) + 1 = v.1 ∨ (v.1 % 6) + 1 = u.1)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h0 | h0 | ⟨hu, hv, hcyc⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr ⟨hv, hu, hcyc.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelWheelGraph6 : DecidableRel wheelGraph6.Adj :=
  fun u v ↦ by unfold wheelGraph6; infer_instance

/-- Figure 1 (`main-homocliquewidth.tex:356-415`): $K_3$ is the core of $W_6$ (`W_6 →g K_3` and
`K_3 ↪g W_6`), and $\{\{0\}\} \cup \{\{0, i\} \mid 1 \le i \le 6\} \subseteq \mathcal{S}(W_6)$,
witnessing $s(K_3) = 6 < 7 \le s(W_6)$. -/
theorem fig1_wheelGraph6_core_and_signature_gap :
    IsCoreSubgraph (⊤ : _root_.SimpleGraph (Fin 3)) wheelGraph6 ∧
      signatureNumber (⊤ : _root_.SimpleGraph (Fin 3)) < signatureNumber wheelGraph6 := by
  refine ⟨⟨isHomCore_top, ⟨?_⟩, ⟨?_⟩⟩, ?_⟩
  · refine ⟨fun v ↦ if v.1 = 0 then 0 else if v.1 % 2 = 1 then 1 else 2, ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [wheelGraph6]
  · refine ⟨⟨fun i : Fin 3 ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · have hk3 : signatureNumber (⊤ : _root_.SimpleGraph (Fin 3)) = 6 := by simp
    rw [hk3]
    -- Exhibit the 7 Figure-1 signature sets: `{0}` and `{0, i}` for `i ∈ {1..6}`
    let wit : Fin 7 → Set (Fin 7) := fun
      | ⟨0, _⟩ => {(1 : Fin 7), 4}
      | ⟨1, _⟩ => {6, 2}
      | ⟨2, _⟩ => {1, 3}
      | ⟨3, _⟩ => {2, 4}
      | ⟨4, _⟩ => {3, 5}
      | ⟨5, _⟩ => {4, 6}
      | ⟨6, _⟩ => {5, 1}
    let target : Fin 7 → Set (Fin 7) := fun i ↦
      if i.1 = 0 then {0} else {0, i}
    have hsig : ∀ i : Fin 7, sigSet wheelGraph6 (wit i) = target i := by
      intro i
      ext x
      rw [mem_sigSet]
      fin_cases i <;> fin_cases x <;> simp [wit, target, wheelGraph6]
    have hne_wit : ∀ i : Fin 7, (wit i).Nonempty := by
      intro i; fin_cases i <;> exact ⟨_, Or.inl rfl⟩
    have hne_tgt : ∀ i : Fin 7, (target i).Nonempty := by
      intro i; fin_cases i <;> exact ⟨0, by simp [target]⟩
    let emb : Fin 7 ↪ SignatureSets wheelGraph6 :=
      { toFun := fun i ↦ ⟨target i, hne_tgt i, wit i, hne_wit i, hsig i⟩
        inj' := fun i j hij ↦ by
          have hset : target i = target j := Subtype.ext_iff.mp hij
          have htarget : ∀ k : Fin 7, target k = if k = 0 then {0} else {0, k} :=
            fun k ↦ by simp [target]
          rw [htarget i, htarget j] at hset
          by_cases hi : i = 0 <;> by_cases hj : j = 0
          · exact hi.trans hj.symm
          · exfalso
            have hmj : j ∈ (if j = 0 then ({0} : Set (Fin 7)) else {0, j}) := by simp [hj]
            rw [← hset] at hmj
            exact hj (by simpa [hi] using hmj)
          · exfalso
            have hmi : i ∈ (if i = 0 then ({0} : Set (Fin 7)) else {0, i}) := by simp [hi]
            rw [hset] at hmi
            exact hi (by simpa [hj] using hmi)
          · have hmi : i ∈ (if i = 0 then ({0} : Set (Fin 7)) else {0, i}) := by simp [hi]
            rw [hset] at hmi
            have hor : i = 0 ∨ i = j := by simpa [hj] using hmi
            rcases hor with rfl | rfl
            · exact (hi rfl).elim
            · rfl }
    have hle : 7 ≤ signatureNumber wheelGraph6 := by
      rw [signatureNumber_eq_card]
      simpa using Nat.card_le_card_of_injective emb emb.injective
    omega

/-- If `H` is a core of `H'`, then for every graph `G`, `G →g H` if and only if `G →g H'`
(`main-homocliquewidth.tex:357`). -/
theorem nonempty_hom_iff_of_isCoreSubgraph {U V W : Type*} {G : _root_.SimpleGraph U}
    {H : _root_.SimpleGraph W} {H' : _root_.SimpleGraph V} (hC : IsCoreSubgraph H H') :
    Nonempty (G →g H) ↔ Nonempty (G →g H') := by
  obtain ⟨_, ⟨r⟩, ⟨e⟩⟩ := hC
  exact ⟨fun ⟨f⟩ ↦ ⟨e.toHom.comp f⟩, fun ⟨g⟩ ↦ ⟨r.comp g⟩⟩

/-- **Observation (`obs:subgraph-s-bound`)**: if `H` embeds as an induced subgraph of a finite
graph `H'`, then $s(H) \le s(H')$. -/
theorem obs_subgraph_s_bound {V W : Type*} [Finite W] {H : _root_.SimpleGraph V}
    {H' : _root_.SimpleGraph W} (f : H ↪g H') : signatureNumber H ≤ signatureNumber H' :=
  signatureNumber_le_of_embedding f

/-- **Theorem (`thm:prime-factorization`)**: every finite connected non-bipartite symmetric graph
`H` on at least two vertices admits a prime factorization, unique up to permutation and factorwise
isomorphism. -/
theorem thm_prime_factorization {V : Type u} [Finite V] [Nontrivial V] {H : SymmGraph V}
    (hconn : IsSymmConnected H) (hnb : ¬ IsSymmBipartite H) :
    (∃ F : SymmFactorization H, (∀ i, Finite (F.Carrier i)) ∧ IsPrimeFactorization F) ∧
      ∀ (F₁ F₂ : SymmFactorization H),
        IsPrimeFactorization F₁ → IsPrimeFactorization F₂ →
          ∃ σ : Fin F₁.m ≃ Fin F₂.m,
            ∀ i : Fin F₁.m, Nonempty (SymmGraph.Iso (F₁.factor i) (F₂.factor (σ i))) :=
  ⟨exists_isPrimeFactorization hconn hnb, isPrimeFactorization_unique hconn hnb⟩

/-- **Observation (`obs:homo-products`)**: for any symmetric graph `G` and factorization
`F : SymmFactorization H`, `G` maps homomorphically to `H` if and only if `G` maps homomorphically
to each factor `F.factor i`. -/
theorem obs_homo_products {U V : Type u} {G : SymmGraph U} {H : SymmGraph V}
    (F : SymmFactorization H) :
    Nonempty (SymmHom G H) ↔ ∀ i : Fin F.m, Nonempty (SymmHom G (F.factor i)) := by
  rw [← nonempty_symmHom_piTensorProd_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨(SymmHom.ofIso F.iso).comp f⟩,
    fun ⟨f⟩ ↦ ⟨(SymmHom.ofIso F.iso.symm).comp f⟩⟩

/-- **Observation (`obs:s1-times-s2`)**: $\mathcal{S}(H_1 \times H_2)$ is canonically in bijection
with $\mathcal{S}(H_1) \times \mathcal{S}(H_2)$, and consequently
$s(H_1 \times H_2) = s(H_1) \cdot s(H_2)$ (and $s(\prod_{i=1}^m H_i) = \prod_{i=1}^m s(H_i)$). -/
theorem obs_s1_times_s2 {V₁ V₂ : Type*} (H₁ : SymmGraph V₁) (H₂ : SymmGraph V₂) :
    SymmSignatureSets (H₁.tensorProd H₂) =
      Set.image2 (· ×ˢ ·) (SymmSignatureSets H₁) (SymmSignatureSets H₂) ∧
    symmSignatureNumber (H₁.tensorProd H₂) = symmSignatureNumber H₁ * symmSignatureNumber H₂ :=
  ⟨symmSignatureSets_tensorProd_eq H₁ H₂, symmSignatureNumber_tensorProd H₁ H₂⟩

/-- Multiplicativity across a `SymmFactorization` (`main-homocliquewidth.tex:507`). -/
theorem signatureNumber_eq_prod_of_factorization {V : Type u} {H : SymmGraph V}
    (F : SymmFactorization H) :
    symmSignatureNumber H = ∏ i : Fin F.m, symmSignatureNumber (F.factor i) := by
  rw [symmSignatureNumber_eq_of_iso F.iso, symmPiSignatureNumber_eq_prod]

/-- Every prime symmetric graph has at least two vertices and therefore is not isomorphic to
`SymmGraph.unitLoop` ($K_1^*$). -/
theorem IsPrimeSymmGraph.not_iso_unitLoop {V : Type u} {G : SymmGraph V}
    (hG : IsPrimeSymmGraph G) : ¬ Nonempty (SymmGraph.Iso G SymmGraph.unitLoop) := by
  rintro ⟨e⟩
  have : Nontrivial V := hG.nontrivial
  exact not_subsingleton V e.toEquiv.subsingleton

/-- **Observation (`obs:core-factors`)**: if `H` is a finite connected non-trivial core and
`F : SymmFactorization H` has no factor isomorphic to $K_1^*$, then every factor `F.factor i` is
loopless, connected, non-trivial, a core, and homomorphically incomparable with `F.factor j` for
all `j ≠ i`. -/
theorem obs_core_factors {V : Type u} [Finite V] {H : SymmGraph V}
    (hconn : IsSymmConnected H) (hntriv : ¬ IsTrivialSymmGraph H) (hcore : IsSymmCore H)
    (F : SymmFactorization H)
    (hnoUnit : ∀ i : Fin F.m, ¬ Nonempty (SymmGraph.Iso (F.factor i) SymmGraph.unitLoop)) :
    ∀ i : Fin F.m,
      IsSymmLoopless (F.factor i) ∧
      IsSymmConnected (F.factor i) ∧
      ¬ IsTrivialSymmGraph (F.factor i) ∧
      IsSymmCore (F.factor i) ∧
      ∀ j : Fin F.m, j ≠ i →
        IsEmpty (SymmHom (F.factor i) (F.factor j)) ∧
        IsEmpty (SymmHom (F.factor j) (F.factor i)) :=
  IsSymmCore.factor_properties hconn hntriv hcore F hnoUnit

/-- Specialization of `obs_core_factors` to prime factorizations (`IsPrimeFactorization F`), where
`H_i ≄ K_1^*` holds automatically for every `i`. -/
theorem obs_core_factors_of_prime {V : Type u} [Finite V] {H : SymmGraph V}
    (hconn : IsSymmConnected H) (hntriv : ¬ IsTrivialSymmGraph H) (hcore : IsSymmCore H)
    (F : SymmFactorization H) (hprime : IsPrimeFactorization F) :
    ∀ i : Fin F.m,
      IsSymmLoopless (F.factor i) ∧
      IsSymmConnected (F.factor i) ∧
      ¬ IsTrivialSymmGraph (F.factor i) ∧
      IsSymmCore (F.factor i) ∧
      ∀ j : Fin F.m, j ≠ i →
        IsEmpty (SymmHom (F.factor i) (F.factor j)) ∧
        IsEmpty (SymmHom (F.factor j) (F.factor i)) :=
  obs_core_factors hconn hntriv hcore F fun i ↦ IsPrimeSymmGraph.not_iso_unitLoop (hprime i)

/-! ### 3. $H_i$-Idempotency, $H_i$-Projectivity, and Conjecture (`con:prime-projective`) -/

/-- Complementary factor $W = \prod_{j \neq i} H_j$ of a factorization `F` at coordinate `i`.
When `F.m = 1`, the index subtype `{j : Fin 1 // j ≠ 0}` is empty, so `restFactor F i` is a
single-vertex looped graph canonically isomorphic to $K_1^*$ (`SymmGraph.unitLoop`), matching
`main-homocliquewidth.tex:613`. -/
@[expose]
def restFactor {V : Type u} {H : SymmGraph V} (F : SymmFactorization H) (i : Fin F.m) :
    SymmGraph (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :=
  symmPiTensorProd fun j ↦ F.factor j.1

/-- Canonical isomorphism $H \simeq H_i \times W$ splitting factor `i` from `restFactor F i`. -/
@[expose]
def splitFactorIso {V : Type u} {H : SymmGraph V} (F : SymmFactorization H) (i : Fin F.m) :
    SymmGraph.Iso H ((F.factor i).tensorProd (restFactor F i)) :=
  F.iso.trans (symmPiSplitIso F.factor i)

/-- A homomorphism $f \colon H_1^\ell \times W \to H_1$ is **$H_1$-idempotent**
(`main-homocliquewidth.tex:529-532`) if $f(x, \dots, x, y) = x$ for all $x \in V(H_1)$ and
$y \in V(W)$. -/
@[expose]
def IsFactorIdempotent {V₁ V_W : Type*} {H₁ : SymmGraph V₁} {W : SymmGraph V_W} {ℓ : ℕ}
    (f : SymmHom ((symmTensorPow H₁ ℓ).tensorProd W) H₁) : Prop :=
  ∀ (x : V₁) (y : V_W), f (fun _ ↦ x, y) = x

/-- Given a factorization `F : SymmFactorization H` and `i : Fin F.m`, `H` is **$H_i$-projective**
(`main-homocliquewidth.tex:534-536`) if `F.factor i` is non-trivial and for every $\ell \ge 2$,
every $H_i$-idempotent homomorphism $f \colon H_i^\ell \times \prod_{j \neq i} H_j \to H_i$ is a
coordinate projection onto one of the $\ell$ copies of $H_i$. -/
@[expose]
def IsFactorProjective {V : Type u} {H : SymmGraph V} (F : SymmFactorization H)
    (i : Fin F.m) : Prop :=
  ¬ IsTrivialSymmGraph (F.factor i) ∧
    ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ →
      ∀ f : SymmHom ((symmTensorPow (F.factor i) ℓ).tensorProd (restFactor F i)) (F.factor i),
        IsFactorIdempotent f →
        ∃ q : Fin ℓ, ∀ (xs : Fin ℓ → F.Carrier i)
          (y : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1),
          f (xs, y) = xs q

/-- Every finite connected non-trivial projective simple graph `H` is prime (`IsPrimeSymmGraph`)
(`main-homocliquewidth.tex:527, 536`). -/
theorem IsProjectiveGraph.isPrimeSymmGraph {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (hntriv : ¬ IsTrivialGraph H) (hproj : IsProjectiveGraph H) :
    IsPrimeSymmGraph (ofSimpleGraph H) := by
  have : Nonempty V := hconn.nonempty
  have hnb_col : ¬ H.Colorable 2 := fun hc ↦ hntriv (isTrivialGraph_iff.mpr hc)
  have hnb : ¬ IsSymmBipartite (ofSimpleGraph H) :=
    fun hb ↦ hnb_col (isSymmBipartite_ofSimpleGraph_iff.mp hb)
  have hsconn : IsSymmConnected (ofSimpleGraph H) :=
    isSymmConnected_ofSimpleGraph_iff.mpr hconn
  have hntV : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnb_col ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦
      (H.loopless.irrefl u (Subsingleton.elim v u ▸ huv)).elim⟩
  refine IsPrimeSymmGraph.mk hntV fun V₁ V₂ G₁ G₂ ⟨e⟩ ↦ ?_
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨hnu₁, hnu₂⟩ := hboth
  obtain ⟨⟨hc₁, hnb₁⟩, ⟨hc₂, hnb₂⟩⟩ :=
    (symmTensorProd_connected_not_bipartite_iff (G₁ := G₁) (G₂ := G₂)).mp
      ⟨hsconn.of_iso e, fun hb ↦ hnb (hb.pullback (SymmHom.ofIso e))⟩
  have hnt₁ : Nontrivial V₁ := by
    by_contra hs₁
    rw [not_nontrivial_iff_subsingleton] at hs₁
    exact hnu₁ (subsingleton_connected_not_bipartite_iso_unitLoop hc₁ hnb₁)
  have hnt₂ : Nontrivial V₂ := by
    by_contra hs₂
    rw [not_nontrivial_iff_subsingleton] at hs₂
    exact hnu₂ (subsingleton_connected_not_bipartite_iso_unitLoop hc₂ hnb₂)
  -- Diagonal mixing map `((x₁, y₁), (x₂, y₂)) ↦ (x₁, y₂)` on `H² →g H` is idempotent yet not a
  -- projection!
  let mix : simpleTensorPow H 2 →g H :=
    { toFun := fun p ↦ e.symm ((e (p 0)).1, (e (p 1)).2)
      map_rel' := fun {p₁ p₂} hp ↦ by
        rw [simpleTensorPow_adj_of_pos (by decide : 0 < 2)] at hp
        have h0 := (SymmGraph.tensorProd_adj _ _ _ _).mp
          (e.map_rel_iff.mpr ((ofSimpleGraph_adj H _ _).mpr (hp 0)))
        have h1 := (SymmGraph.tensorProd_adj _ _ _ _).mp
          (e.map_rel_iff.mpr ((ofSimpleGraph_adj H _ _).mpr (hp 1)))
        exact (ofSimpleGraph_adj H _ _).mp
          (e.symm.map_rel_iff.mpr ((SymmGraph.tensorProd_adj _ _ _ _).mpr ⟨h0.1, h1.2⟩)) }
  have hidem : IsIdempotentHom mix := fun x ↦ by
    change e.symm ((e x).1, (e x).2) = x
    simp
  obtain ⟨q, hq⟩ := hproj (by decide : 2 ≤ 2) mix hidem
  obtain ⟨a₁, a₂, ha⟩ := hnt₁
  obtain ⟨b₁, b₂, hb⟩ := hnt₂
  let p : Fin 2 → V := fun i ↦ if i = 0 then e.symm (a₁, b₁) else e.symm (a₂, b₂)
  have heval : mix p = e.symm (a₁, b₂) := by
    change e.symm ((e (e.symm (a₁, b₁))).1, (e (e.symm (a₂, b₂))).2) = e.symm (a₁, b₂)
    simp
  have hqp := hq p
  rw [heval] at hqp
  fin_cases q
  · have hqp0 : e.symm (a₁, b₂) = e.symm (a₁, b₁) := hqp
    exact hb (Prod.ext_iff.mp (e.symm.injective hqp0)).2.symm
  · have hqp1 : e.symm (a₁, b₂) = e.symm (a₂, b₂) := hqp
    exact ha (Prod.ext_iff.mp (e.symm.injective hqp1)).1

/-- Canonical single-factor factorization `H ≃ ∏_{i : Fin 1} H` of a prime symmetric graph. -/
@[expose]
def singletonFactorization {V : Type u} (H : SymmGraph V) : SymmFactorization H where
  m := 1
  Carrier _ := V
  factor _ := H
  iso := RelIso.mk
    { toFun := fun v _ ↦ v, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim 0 i) }
    (fun {_ _} ↦ by simp only [symmPiTensorProd_adj]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩)

/-- As observed in `main-homocliquewidth.tex:536-537`, if `H` is a finite connected non-trivial
projective core, then `H` is prime and `H`-projective in its prime factorization. -/
theorem IsProjectiveGraph.isFactorProjective {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (hntriv : ¬ IsTrivialGraph H) (hproj : IsProjectiveGraph H) :
    IsPrimeFactorization (singletonFactorization (ofSimpleGraph H)) ∧
      IsFactorProjective (singletonFactorization (ofSimpleGraph H)) ⟨0, Nat.one_pos⟩ := by
  have : Nonempty V := hconn.nonempty
  have hprime := IsProjectiveGraph.isPrimeSymmGraph hconn hntriv hproj
  have hnt_symm : ¬ IsTrivialSymmGraph (ofSimpleGraph H) := by
    rw [isTrivialSymmGraph_iff]
    rintro (hb | ⟨v, hv⟩)
    · exact hntriv (isTrivialGraph_iff.mpr (isSymmBipartite_ofSimpleGraph_iff.mp hb))
    · exact H.loopless.irrefl v ((ofSimpleGraph_adj H v v).mp hv)
  refine ⟨fun _ ↦ hprime, hnt_symm, fun ℓ hℓ f hf ↦ ?_⟩
  have hsub1 : ∀ j : Fin (singletonFactorization (ofSimpleGraph H)).m,
      j = ⟨0, Nat.one_pos⟩ := fun j ↦
    Fin.ext (Nat.lt_one_iff.mp (show j.1 < 1 from j.isLt))
  let y₀ : ∀ j : {j : Fin (singletonFactorization (ofSimpleGraph H)).m //
      j ≠ ⟨0, Nat.one_pos⟩}, V :=
    fun ⟨j, hj⟩ ↦ absurd (hsub1 j) hj
  let g : simpleTensorPow H ℓ →g H :=
    { toFun := fun xs ↦ f (xs, y₀)
      map_rel' := fun {xs₁ xs₂} hxs ↦ by
        rw [simpleTensorPow_adj_of_pos (by omega : 0 < ℓ)] at hxs
        have h1 : (symmTensorPow (ofSimpleGraph H) ℓ).Adj xs₁ xs₂ :=
          (symmTensorPow_adj _ _ _ _).mpr fun q ↦ (ofSimpleGraph_adj H _ _).mpr (hxs q)
        have h2 : (restFactor (singletonFactorization (ofSimpleGraph H)) ⟨0, Nat.one_pos⟩).Adj
            y₀ y₀ :=
          (symmPiTensorProd_adj _ _ _).mpr fun ⟨j, hj⟩ ↦ absurd (hsub1 j) hj
        exact (ofSimpleGraph_adj H _ _).mp
          (f.map_adj ((SymmGraph.tensorProd_adj _ _ _ _).mpr ⟨h1, h2⟩)) }
  obtain ⟨q, hq⟩ := hproj hℓ g fun x ↦ hf x y₀
  refine ⟨q, fun xs y ↦ ?_⟩
  have hy : y = y₀ := funext fun ⟨j, hj⟩ ↦ absurd (hsub1 j) hj
  rw [hy]
  exact hq xs

/-- **Conjecture (`con:prime-projective`, `main-homocliquewidth.tex:892-895`)**: every finite
connected non-trivial core `H` with prime factorization $H_1 \times \dots \times H_m$ is
$H_i$-projective for every $i \in [m]$. Stated strictly as an explicit `Prop` definition (never an
axiom). -/
@[expose]
def PrimeProjectiveConjecture : Prop :=
  ∀ (V : Type) [Finite V] (H : _root_.SimpleGraph V),
    H.Connected → ¬ IsTrivialGraph H → IsHomCore H →
    ∀ (F : SymmFactorization (ofSimpleGraph H)),
      IsPrimeFactorization F → ∀ i : Fin F.m, IsFactorProjective F i

end Papers.arxiv_2210_06845
