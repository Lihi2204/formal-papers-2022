module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Routing with Teleportation

Core mathematical definitions and basic API for the formalization of
*Quantum Routing with Teleportation* (`arXiv:2204.04185`), Sections 2–6 and Appendix A.

## Main definitions

* `Papers.arxiv_2204_04185.SwapLayer`, `SwapProtocol`, `swapRoutingTime`,
  `worstSwapRoutingTime`, `sparseSwapRoutingTime`: swap-based qubit routing with `a` local ancillas
  per vertex (Section 2, `sec:prelim`).
* `Papers.arxiv_2204_04185.FullSwapStep`, `FullSwapProtocol`: swap routing counting local
  data–ancilla swap layers explicitly toward gate depth (Section 2 and Appendix A, `alg:train`).
* `Papers.arxiv_2204_04185.LocalLOCC`, `EdgeGate`, `GateLayer`, `LOCCProtocol`,
  `loccRoutingTime`, `worstLOCCRoutingTime`: genuine Hilbert-space adaptive LOCC routing with
  arbitrary 2-qubit gates on graph edges, local vertex-factorized Kraus instruments, and adaptive
  classical feedback (Section 2, `sec:prelim`).
* `Papers.arxiv_2204_04185.TeleRound`, `TelePhase`, `TeleProtocol`, `teleRoutingTime`,
  `worstTeleRoutingTime`: teleportation routing along bounded-congestion graph paths (Section 2).
* `Papers.arxiv_2204_04185.teleAdvantagePerm`, `teleAdvantage`, `maxTeleAdvantage`:
  per-permutation, worst-case, and maximum teleportation advantage (Sections 4–6).
* `Papers.arxiv_2204_04185.vertexBoundary`, `vertexExpansion`: vertex boundary `δ X` and vertex
  expansion `c(G)` (Definition 3.1, `def:vertex_expansion`).
* `Papers.arxiv_2204_04185.wheelGraph`, `hypercubeGraph`, `ladderGraph`, `gridGraph`,
  `cyclicButterfly`: the wheel `W_{n+1}`, hypercube `Q_d`, exponential ladder `L(n)`,
  `d`-dimensional grid `P_n^{□ d}`, and cyclic butterfly `B_r`.
-/

public section

namespace Papers.arxiv_2204_04185

universe u

open SimpleGraph
open scoped Matrix

/-! ### 1. Swap routing model -/

/-- A single parallel layer of disjoint adjacent SWAP gates on a graph `G`, represented as an
involutive permutation of `V` moving vertices only along edges of `G`. -/
@[ext]
structure SwapLayer {V : Type*} (G : SimpleGraph V) where
  /-- The involution on vertices pairing swapped endpoints. -/
  perm : Equiv.Perm V
  /-- Every swap pair is an involution (`perm (perm v) = v`). -/
  involutive : Function.Involutive perm
  /-- Every nontrivial pair is an edge of `G`. -/
  adj_of_ne : ∀ v : V, perm v ≠ v → G.Adj v (perm v)

namespace SwapLayer

variable {V : Type*} {G : SimpleGraph V}

/-- The trivial empty swap layer (identity permutation). -/
def id (G : SimpleGraph V) : SwapLayer G where
  perm := 1
  involutive := fun _ ↦ rfl
  adj_of_ne := fun _ h ↦ (h rfl).elim

/-- A single-edge swap layer swapping adjacent vertices `u` and `v`. -/
def single [DecidableEq V] {u v : V} (hadj : G.Adj u v) : SwapLayer G where
  perm := Equiv.swap u v
  involutive := fun x ↦ Equiv.swap_apply_self u v x
  adj_of_ne := by
    intro w hw
    by_cases hwu : w = u
    · subst hwu; simpa using hadj
    · by_cases hwv : w = v
      · subst hwv; simpa using hadj.symm
      · exfalso; exact hw (Equiv.swap_apply_of_ne_of_ne hwu hwv)

@[simp]
theorem single_perm [DecidableEq V] {u v : V} (hadj : G.Adj u v) :
    (single hadj).perm = Equiv.swap u v := by
  rfl

@[simp]
theorem id_perm : (SwapLayer.id G).perm = 1 := by
  rfl

/-- Lift a swap layer on a subgraph `H ≤ G` to `G`. -/
def mono {H : SimpleGraph V} (h : H ≤ G) (L : SwapLayer H) : SwapLayer G where
  perm := L.perm
  involutive := L.involutive
  adj_of_ne := fun v hv ↦ h (L.adj_of_ne v hv)

/-- Transport a swap layer along a graph isomorphism `e : G ≃g H`. -/
def mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (L : SwapLayer G) : SwapLayer H where
  perm := e.toEquiv.symm.trans (L.perm.trans e.toEquiv)
  involutive w := by
    change e (L.perm (e.symm (e (L.perm (e.symm w))))) = w
    rw [RelIso.symm_apply_apply, L.involutive, RelIso.apply_symm_apply]
  adj_of_ne w hw := by
    have hne : L.perm (e.symm w) ≠ e.symm w := by
      intro h
      apply hw
      change e (L.perm (e.symm w)) = w
      rw [h, RelIso.apply_symm_apply]
    have hadj := L.adj_of_ne (e.symm w) hne
    have hmap := e.map_rel_iff.mpr hadj
    rwa [RelIso.apply_symm_apply] at hmap

/-- Action of a swap layer on the data+ancilla site register `V × Fin (a + 1)`, swapping data
qubits `(v, 0) ↦ (L.perm v, 0)` and leaving all ancillas `(v, k)` (`k ≠ 0`) fixed. -/
def toSitePerm (L : SwapLayer G) (a : ℕ) : Equiv.Perm (V × Fin (a + 1)) where
  toFun p := if p.2 = 0 then (L.perm p.1, 0) else p
  invFun p := if p.2 = 0 then (L.perm p.1, 0) else p
  left_inv p := by
    rcases p with ⟨v, k⟩
    by_cases h : k = 0
    · subst h; simp [L.involutive v]
    · simp [h]
  right_inv p := by
    rcases p with ⟨v, k⟩
    by_cases h : k = 0
    · subst h; simp [L.involutive v]
    · simp [h]

@[simp]
theorem toSitePerm_zero (L : SwapLayer G) (a : ℕ) (v : V) :
    L.toSitePerm a (v, 0) = (L.perm v, 0) := by
  simp [toSitePerm]

@[simp]
theorem toSitePerm_ne_zero (L : SwapLayer G) (a : ℕ) (v : V) {k : Fin (a + 1)} (hk : k ≠ 0) :
    L.toSitePerm a (v, k) = (v, k) := by
  simp [toSitePerm, hk]

@[simp]
theorem toSitePerm_symm (L : SwapLayer G) (a : ℕ) :
    (L.toSitePerm a).symm = L.toSitePerm a := by
  rfl

/-- Lift a vertex-wise local ancilla permutation to the site register `V × Fin (a + 1)`. -/
def localSitePerm {V : Type*} {a : ℕ} (loc : V → Equiv.Perm (Fin (a + 1))) :
    Equiv.Perm (V × Fin (a + 1)) where
  toFun p := (p.1, loc p.1 p.2)
  invFun p := (p.1, (loc p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp]
theorem localSitePerm_apply {V : Type*} {a : ℕ} (loc : V → Equiv.Perm (Fin (a + 1)))
    (v : V) (k : Fin (a + 1)) :
    localSitePerm loc (v, k) = (v, loc v k) := by
  rfl

@[simp]
theorem localSitePerm_symm {V : Type*} {a : ℕ} (loc : V → Equiv.Perm (Fin (a + 1))) :
    (localSitePerm loc).symm = localSitePerm (fun v ↦ (loc v).symm) := by
  rfl

@[simp]
theorem localSitePerm_one {V : Type*} {a : ℕ} :
    localSitePerm (V := V) (a := a) (fun _ ↦ 1) = 1 := by
  ext ⟨v, k⟩ <;> rfl

theorem localSitePerm_trans {V : Type*} {a : ℕ} (loc₁ loc₂ : V → Equiv.Perm (Fin (a + 1))) :
    (localSitePerm loc₁).trans (localSitePerm loc₂) =
      localSitePerm (fun v ↦ (loc₁ v).trans (loc₂ v)) := by
  ext ⟨v, k⟩ <;> rfl

end SwapLayer

/-- A swap routing protocol on graph `G` with `a` local ancillas per vertex.
Each step consists of an inter-vertex `SwapLayer` followed by arbitrary depth-0 local permutations
within each vertex's data+ancilla register (`initLocal` runs before the first layer). -/
structure SwapProtocol {V : Type*} (G : SimpleGraph V) (a : ℕ) where
  /-- Local data–ancilla permutation applied at each vertex before the first edge layer. -/
  initLocal : V → Equiv.Perm (Fin (a + 1))
  /-- Sequence of inter-vertex swap layers, each followed by a local data–ancilla permutation. -/
  steps : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))

namespace SwapProtocol

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- The inter-vertex swap depth of a swap protocol. -/
@[expose] def depth (P : SwapProtocol G a) : ℕ := P.steps.length

/-- Evaluate a sequence of `(SwapLayer, postLocal)` steps as a permutation of `V × Fin (a + 1)`. -/
def evalSteps : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))) →
    Equiv.Perm (V × Fin (a + 1))
  | [] => Equiv.refl _
  | (L, post) :: rest =>
      ((L.toSitePerm a).trans (SwapLayer.localSitePerm post)).trans (evalSteps rest)

/-- Total site permutation effected by `P` (initial location `↦` final location). -/
def eval (P : SwapProtocol G a) : Equiv.Perm (V × Fin (a + 1)) :=
  (SwapLayer.localSitePerm P.initLocal).trans (evalSteps P.steps)

/-- A swap protocol implements permutation `π` on data qubits if every data qubit `(v, 0)` ends up
at `(π v, 0)` (hence all ancilla qubits are permuted among themselves). -/
def Implements (P : SwapProtocol G a) (π : Equiv.Perm V) : Prop :=
  ∀ v : V, P.eval (v, 0) = (π v, 0)

theorem evalSteps_nil : evalSteps (G := G) (a := a) [] = Equiv.refl _ := by
  rfl

theorem evalSteps_cons (L : SwapLayer G) (post : V → Equiv.Perm (Fin (a + 1)))
    (rest : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))) :
    evalSteps ((L, post) :: rest) =
      ((L.toSitePerm a).trans (SwapLayer.localSitePerm post)).trans (evalSteps rest) := by
  rfl

theorem depth_eq (P : SwapProtocol G a) : P.depth = P.steps.length := by
  rfl

theorem eval_eq (P : SwapProtocol G a) :
    P.eval = (SwapLayer.localSitePerm P.initLocal).trans (evalSteps P.steps) := by
  rfl

theorem implements_iff (P : SwapProtocol G a) (π : Equiv.Perm V) :
    P.Implements π ↔ ∀ v : V, P.eval (v, 0) = (π v, 0) := by
  rfl

theorem evalSteps_append
    (s₁ s₂ : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))) :
    evalSteps (s₁ ++ s₂) = (evalSteps s₁).trans (evalSteps s₂) := by
  induction s₁ with
  | nil => ext ⟨v, k⟩ <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨L, post⟩
    simp only [List.cons_append, evalSteps, ih, Equiv.trans_assoc]

/-- The depth-0 identity swap protocol. -/
def id (G : SimpleGraph V) (a : ℕ) : SwapProtocol G a where
  initLocal := fun _ ↦ 1
  steps := []

@[simp]
theorem depth_id : (SwapProtocol.id G a).depth = 0 := by
  rfl

@[simp]
theorem eval_id : (SwapProtocol.id G a).eval = Equiv.refl _ := by
  ext ⟨v, k⟩ <;> rfl

theorem implements_id : (SwapProtocol.id G a).Implements 1 := by
  intro v; simp

/-- A depth-1 swap protocol executing a single `SwapLayer`. -/
def ofLayer (L : SwapLayer G) (a : ℕ) : SwapProtocol G a where
  initLocal := fun _ ↦ 1
  steps := [(L, fun _ ↦ 1)]

@[simp]
theorem depth_ofLayer (L : SwapLayer G) : (ofLayer L a).depth = 1 := by
  rfl

@[simp]
theorem eval_ofLayer (L : SwapLayer G) : (ofLayer L a).eval = L.toSitePerm a := by
  ext ⟨v, k⟩ <;> simp [ofLayer, eval, evalSteps]

theorem implements_ofLayer (L : SwapLayer G) : (ofLayer L a).Implements L.perm := by
  intro v; simp

/-- Fuse a trailing local permutation into the end of a non-empty step list. -/
private def fuseTail (loc : V → Equiv.Perm (Fin (a + 1))) :
    List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))) →
      List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))
  | [] => []
  | [(L, post)] => [(L, fun v ↦ (post v).trans (loc v))]
  | hd :: hd₂ :: tl => hd :: fuseTail loc (hd₂ :: tl)

private theorem length_fuseTail (loc : V → Equiv.Perm (Fin (a + 1))) :
    ∀ s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))),
      (fuseTail loc s).length = s.length
  | [] => rfl
  | [(_, _)] => rfl
  | _ :: hd₂ :: tl => by
    simp only [fuseTail, List.length_cons, length_fuseTail loc (hd₂ :: tl)]

private theorem evalSteps_fuseTail (loc : V → Equiv.Perm (Fin (a + 1))) :
    ∀ s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))),
      s ≠ [] →
      evalSteps (fuseTail loc s) = (evalSteps s).trans (SwapLayer.localSitePerm loc)
  | [], hs => (hs rfl).elim
  | [(L, post)], _ => by
    simp only [fuseTail, evalSteps, Equiv.trans_refl, Equiv.trans_assoc,
      SwapLayer.localSitePerm_trans]
  | (L, post) :: hd₂ :: tl, _ => by
    have ih := evalSteps_fuseTail loc (hd₂ :: tl) (List.cons_ne_nil _ _)
    simp only [fuseTail, evalSteps, ih, Equiv.trans_assoc]

/-- Sequential composition of two swap protocols, preserving depth additively. -/
def append (P₁ P₂ : SwapProtocol G a) : SwapProtocol G a :=
  match P₁.steps with
  | [] =>
    { initLocal := fun v ↦ (P₁.initLocal v).trans (P₂.initLocal v)
      steps := P₂.steps }
  | hd :: tl =>
    { initLocal := P₁.initLocal
      steps := fuseTail P₂.initLocal (hd :: tl) ++ P₂.steps }

@[simp]
theorem depth_append (P₁ P₂ : SwapProtocol G a) :
    (P₁.append P₂).depth = P₁.depth + P₂.depth := by
  rcases P₁ with ⟨init₁, steps₁⟩
  cases steps₁ with
  | nil => simp [append, depth]
  | cons hd tl =>
    simp [append, depth, length_fuseTail]

theorem eval_append (P₁ P₂ : SwapProtocol G a) :
    (P₁.append P₂).eval = P₁.eval.trans P₂.eval := by
  rcases P₁ with ⟨init₁, steps₁⟩
  cases steps₁ with
  | nil =>
    simp only [append, eval, evalSteps, Equiv.trans_refl, ← SwapLayer.localSitePerm_trans,
      Equiv.trans_assoc]
  | cons hd tl =>
    simp only [append, eval, evalSteps_append,
      evalSteps_fuseTail P₂.initLocal (hd :: tl) (List.cons_ne_nil _ _), Equiv.trans_assoc]

theorem Implements.append {P₁ P₂ : SwapProtocol G a} {π₁ π₂ : Equiv.Perm V}
    (h₁ : P₁.Implements π₁) (h₂ : P₂.Implements π₂) :
    (P₁.append P₂).Implements (π₁.trans π₂) := by
  intro v
  rw [eval_append, Equiv.trans_apply, h₁ v, h₂ (π₁ v)]
  rfl

/-- Helper reversing a list of `(SwapLayer, postLocal)` steps with a leading local permutation. -/
private def reverseAux (lead : V → Equiv.Perm (Fin (a + 1))) :
    List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))) → SwapProtocol G a
  | [] => ⟨fun v ↦ (lead v).symm, []⟩
  | (L, post) :: rest =>
    (reverseAux post rest).append ⟨fun _ ↦ 1, [(L, fun v ↦ (lead v).symm)]⟩

private theorem depth_reverseAux (lead : V → Equiv.Perm (Fin (a + 1)))
    (steps : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))) :
    (reverseAux lead steps).depth = steps.length := by
  induction steps generalizing lead with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨L, post⟩
    rw [reverseAux, depth_append, ih post]
    rfl

private theorem eval_reverseAux (lead : V → Equiv.Perm (Fin (a + 1)))
    (steps : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1))))) :
    (reverseAux lead steps).eval =
      ((SwapLayer.localSitePerm lead).trans (evalSteps steps)).symm := by
  induction steps generalizing lead with
  | nil =>
    ext ⟨v, k⟩ <;> simp [reverseAux, eval, evalSteps]
  | cons hd tl ih =>
    rcases hd with ⟨L, post⟩
    rw [reverseAux, eval_append, ih post]
    have hstep : ({ initLocal := fun _ ↦ 1, steps := [(L, fun v ↦ (lead v).symm)] } :
        SwapProtocol G a).eval =
          (L.toSitePerm a).trans (SwapLayer.localSitePerm (fun v ↦ (lead v).symm)) := by
      ext ⟨v, k⟩ <;> simp [eval, evalSteps]
    rw [hstep]
    ext ⟨v, k⟩
    · simp only [evalSteps, Equiv.trans_apply, Equiv.symm_trans_apply, SwapLayer.toSitePerm_symm,
        SwapLayer.localSitePerm_symm]
    · simp only [evalSteps, Equiv.trans_apply, Equiv.symm_trans_apply, SwapLayer.toSitePerm_symm,
        SwapLayer.localSitePerm_symm]

/-- Reverse a swap protocol: implements the inverse permutation in the exact same depth. -/
def reverse (P : SwapProtocol G a) : SwapProtocol G a :=
  reverseAux P.initLocal P.steps

@[simp]
theorem depth_reverse (P : SwapProtocol G a) : P.reverse.depth = P.depth :=
  depth_reverseAux P.initLocal P.steps

@[simp]
theorem eval_reverse (P : SwapProtocol G a) : P.reverse.eval = P.eval.symm :=
  eval_reverseAux P.initLocal P.steps

theorem Implements.reverse {P : SwapProtocol G a} {π : Equiv.Perm V}
    (h : P.Implements π) : P.reverse.Implements π.symm := by
  intro v
  rw [eval_reverse]
  exact P.eval.symm_apply_eq.mpr (by simpa using (h (π.symm v)).symm)

/-- Lift a swap protocol from a subgraph `H ≤ G` to `G`. -/
def mono {H : SimpleGraph V} (h : H ≤ G) (P : SwapProtocol H a) : SwapProtocol G a where
  initLocal := P.initLocal
  steps := P.steps.map (fun s ↦ (s.1.mono h, s.2))

@[simp]
theorem depth_mono {H : SimpleGraph V} (h : H ≤ G) (P : SwapProtocol H a) :
    (P.mono h).depth = P.depth := by
  simp [mono, depth]

theorem eval_mono {H : SimpleGraph V} (h : H ≤ G) (P : SwapProtocol H a) :
    (P.mono h).eval = P.eval := by
  have hsteps : ∀ s : List (SwapLayer H × (V → Equiv.Perm (Fin (a + 1)))),
      evalSteps (s.map (fun x ↦ (x.1.mono h, x.2))) = evalSteps s := by
    intro s
    induction s with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨L, post⟩
      simp only [List.map_cons, evalSteps, ih]
      rfl
  simp [mono, eval, hsteps]

theorem Implements.mono {H : SimpleGraph V} (h : H ≤ G) {P : SwapProtocol H a}
    {π : Equiv.Perm V} (hP : P.Implements π) : (P.mono h).Implements π := by
  intro v
  rw [eval_mono]
  exact hP v

/-- Embed a local permutation of `Fin (a + 1)` into `Fin (b + 1)` when `a ≤ b`. -/
def embedLocalPerm {a b : ℕ} (hab : a ≤ b) (σ : Equiv.Perm (Fin (a + 1))) :
    Equiv.Perm (Fin (b + 1)) where
  toFun k :=
    if hk : k.1 < a + 1 then ⟨(σ ⟨k.1, hk⟩).1, by omega⟩ else k
  invFun k :=
    if hk : k.1 < a + 1 then ⟨(σ.symm ⟨k.1, hk⟩).1, by omega⟩ else k
  left_inv k := by
    by_cases hk : k.1 < a + 1
    · simp only [hk, dite_true, Fin.is_lt, Equiv.symm_apply_apply, Fin.eta]
    · simp [hk]
  right_inv k := by
    by_cases hk : k.1 < a + 1
    · simp only [hk, dite_true, Fin.is_lt, Equiv.apply_symm_apply, Fin.eta]
    · simp [hk]

/-- Increase the local ancilla count from `a` to `b` (`a ≤ b`) without changing depth. -/
def liftAncilla {a b : ℕ} (hab : a ≤ b) (P : SwapProtocol G a) : SwapProtocol G b where
  initLocal v := embedLocalPerm hab (P.initLocal v)
  steps := P.steps.map (fun s ↦ (s.1, fun v ↦ embedLocalPerm hab (s.2 v)))

@[simp]
theorem depth_liftAncilla {a b : ℕ} (hab : a ≤ b) (P : SwapProtocol G a) :
    (P.liftAncilla hab).depth = P.depth := by
  simp [liftAncilla, depth]

theorem eval_liftAncilla_of_lt {a b : ℕ} (hab : a ≤ b) (P : SwapProtocol G a)
    (v : V) (k : Fin (a + 1)) :
    (P.liftAncilla hab).eval (v, ⟨k.1, by omega⟩) =
      ((P.eval (v, k)).1, ⟨(P.eval (v, k)).2.1, by omega⟩) := by
  have hloc : ∀ (loc : V → Equiv.Perm (Fin (a + 1))) (u : V) (j : Fin (a + 1)),
      SwapLayer.localSitePerm (fun w ↦ embedLocalPerm hab (loc w)) (u, ⟨j.1, by omega⟩) =
        (u, ⟨(loc u j).1, by omega⟩) := by
    intro loc u j
    have hjlt : j.1 < a + 1 := j.isLt
    simp only [SwapLayer.localSitePerm_apply, embedLocalPerm, Equiv.coe_fn_mk, hjlt, dite_true,
      Fin.eta]
  have hlay : ∀ (L : SwapLayer G) (u : V) (j : Fin (a + 1)),
      L.toSitePerm b (u, ⟨j.1, by omega⟩) =
        ((L.toSitePerm a (u, j)).1, ⟨(L.toSitePerm a (u, j)).2.1, by omega⟩) := by
    intro L u j
    by_cases hj : j = 0
    · subst hj; simp [SwapLayer.toSitePerm]
    · have hj' : (⟨j.1, by omega⟩ : Fin (b + 1)) ≠ 0 := by
        intro h0
        apply hj
        exact Fin.ext (congrArg (fun x : Fin (b + 1) ↦ x.1) h0)
      simp [SwapLayer.toSitePerm, hj, hj']
  have hsteps : ∀ (s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))))
      (u : V) (j : Fin (a + 1)),
      evalSteps (s.map (fun x ↦ (x.1, fun w ↦ embedLocalPerm hab (x.2 w)))) (u, ⟨j.1, by omega⟩) =
        ((evalSteps s (u, j)).1, ⟨(evalSteps s (u, j)).2.1, by omega⟩) := by
    intro s
    induction s with
    | nil => intro u j; rfl
    | cons hd tl ih =>
      rcases hd with ⟨L, post⟩
      intro u j
      simp only [List.map_cons, evalSteps, Equiv.trans_apply, hlay, hloc]
      exact ih _ _
  simp only [liftAncilla, eval, Equiv.trans_apply, hloc]
  exact hsteps P.steps _ _

theorem Implements.liftAncilla {a b : ℕ} (hab : a ≤ b) {P : SwapProtocol G a}
    {π : Equiv.Perm V} (hP : P.Implements π) : (P.liftAncilla hab).Implements π := by
  intro v
  have h := eval_liftAncilla_of_lt hab P v 0
  have h0 : (⟨(0 : Fin (a + 1)).1, by omega⟩ : Fin (b + 1)) = 0 := rfl
  rw [h0] at h
  rw [h]
  have hv : P.eval (v, 0) = (π v, 0) := hP v
  apply Prod.ext
  · exact congrArg (Prod.fst : V × Fin (a + 1) → V) hv
  · exact Fin.ext (congrArg (fun p : V × Fin (a + 1) ↦ p.2.1) hv)

/-- Transport a swap protocol along a graph isomorphism `e : G ≃g H`. -/
def mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (P : SwapProtocol G a) :
    SwapProtocol H a where
  initLocal w := P.initLocal (e.symm w)
  steps := P.steps.map fun s ↦ (s.1.mapIso e, fun w ↦ s.2 (e.symm w))

@[simp]
theorem depth_mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (P : SwapProtocol G a) :
    (P.mapIso e).depth = P.depth := by
  simp [mapIso, depth]

theorem eval_mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (P : SwapProtocol G a)
    (v : V) (k : Fin (a + 1)) :
    (P.mapIso e).eval (e v, k) = (e (P.eval (v, k)).1, (P.eval (v, k)).2) := by
  have hsteps : ∀ (s : List (SwapLayer G × (V → Equiv.Perm (Fin (a + 1)))))
      (u : V) (j : Fin (a + 1)),
      evalSteps (s.map fun x ↦ (x.1.mapIso e, fun w ↦ x.2 (e.symm w))) (e u, j) =
        (e (evalSteps s (u, j)).1, (evalSteps s (u, j)).2) := by
    intro s
    induction s with
    | nil => intro u j; rfl
    | cons hd tl ih =>
      rcases hd with ⟨L, post⟩
      intro u j
      by_cases hj : j = 0
      · subst hj
        have hperm : (L.mapIso e).perm (e u) = e (L.perm u) := by
          change e (L.perm (e.symm (e u))) = e (L.perm u)
          rw [RelIso.symm_apply_apply]
        simp only [List.map_cons, evalSteps, Equiv.trans_apply, SwapLayer.toSitePerm_zero, hperm,
          SwapLayer.localSitePerm_apply, RelIso.symm_apply_apply]
        exact ih _ _
      · simp only [List.map_cons, evalSteps, Equiv.trans_apply,
          SwapLayer.toSitePerm_ne_zero _ _ _ hj, SwapLayer.localSitePerm_apply,
          RelIso.symm_apply_apply]
        exact ih _ _
  simp only [mapIso, eval, Equiv.trans_apply, SwapLayer.localSitePerm_apply,
    RelIso.symm_apply_apply]
  exact hsteps P.steps _ _

theorem Implements.mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    {P : SwapProtocol G a} {π : Equiv.Perm V} (hP : P.Implements π) :
    (P.mapIso e).Implements (e.toEquiv.symm.trans (π.trans e.toEquiv)) := by
  intro w
  have h := eval_mapIso e P (e.symm w) 0
  simp only [RelIso.apply_symm_apply, hP (e.symm w)] at h
  exact h

/-- Swap two adjacent vertices in depth 1. -/
def swapEdge [DecidableEq V] {u v : V} (hadj : G.Adj u v) (a : ℕ) : SwapProtocol G a :=
  ofLayer (SwapLayer.single hadj) a

/-- Swap two vertices connected by a walk `w` in depth at most `2 * w.length` (even with `a = 0`).
-/
def swapAlongWalk [DecidableEq V] (a : ℕ) : ∀ {u v : V}, G.Walk u v → SwapProtocol G a
  | _, _, .nil => SwapProtocol.id G a
  | _, _, .cons h .nil => swapEdge h a
  | u, v, .cons (v := x) h (.cons h' rest) =>
    if _ : u = v then SwapProtocol.id G a
    else if hxv : x = v then swapEdge (hxv ▸ h) a
    else
      let sub := swapAlongWalk a (.cons h' rest)
      ((swapEdge h a).append sub).append (swapEdge h a)

theorem depth_swapAlongWalk_le [DecidableEq V] (a : ℕ) {u v : V} (w : G.Walk u v) :
    (swapAlongWalk a w).depth ≤ 2 * w.length := by
  match w with
  | .nil => simp [swapAlongWalk]
  | .cons h .nil => simp [swapAlongWalk, swapEdge]
  | .cons (u := a₀) (v := x) (w := b₀) h (.cons h' rest) =>
    unfold swapAlongWalk
    split_ifs
    · simp
    · simp only [swapEdge, depth_ofLayer, Walk.length_cons]
      omega
    · have ih := depth_swapAlongWalk_le a (.cons h' rest)
      simp only [depth_append, swapEdge, depth_ofLayer, Walk.length_cons] at ih ⊢
      omega

theorem implements_swapAlongWalk [DecidableEq V] (a : ℕ) {u v : V} (w : G.Walk u v) :
    (swapAlongWalk a w).Implements (Equiv.swap u v) := by
  match w with
  | .nil =>
    rw [swapAlongWalk, Equiv.swap_self]
    exact implements_id (G := G) (a := a)
  | .cons h .nil =>
    simpa [swapAlongWalk, swapEdge, SwapLayer.single] using
      implements_ofLayer (a := a) (SwapLayer.single h)
  | .cons (u := a₀) (v := x) (w := b₀) h (.cons h' rest) =>
    unfold swapAlongWalk
    split_ifs with hab hxv
    · subst hab
      rw [Equiv.swap_self]
      exact implements_id (G := G) (a := a)
    · subst hxv
      simpa [swapEdge, SwapLayer.single] using
        implements_ofLayer (a := a) (SwapLayer.single h)
    · have ih := implements_swapAlongWalk a (.cons h' rest)
      have h1 : (swapEdge h a).Implements (Equiv.swap a₀ x) :=
        implements_ofLayer (SwapLayer.single h)
      have hcomp := (h1.append ih).append h1
      have hax : a₀ ≠ x := h.ne
      have hperm : ((Equiv.swap a₀ x).trans (Equiv.swap x b₀)).trans (Equiv.swap a₀ x) =
          Equiv.swap a₀ b₀ := by
        ext z
        simp only [Equiv.trans_apply, Equiv.swap_apply_def]
        split_ifs <;> subst_vars <;>
          first
          | rfl
          | exact (hax rfl).elim
          | exact (hab rfl).elim
          | exact (hxv rfl).elim
          | contradiction
      simpa [hperm] using hcomp

/-- Every permutation on a finite connected graph is implementable by a swap protocol (for any
ancilla count `a : ℕ`). -/
theorem exists_implements [Finite V] (hconn : G.Connected)
    (a : ℕ) (π : Equiv.Perm V) : ∃ P : SwapProtocol G a, P.Implements π := by
  classical
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨SwapProtocol.id G a, implements_id⟩
  | swap_mul f u v huv ih =>
    rcases ih with ⟨Pf, hPf⟩
    obtain ⟨w⟩ := hconn u v
    refine ⟨Pf.append (swapAlongWalk a w), ?_⟩
    have h := hPf.append (implements_swapAlongWalk a w)
    have heq : f.trans (Equiv.swap u v) = Equiv.swap u v * f := by
      ext x; rfl
    simpa [heq] using h

end SwapProtocol

/-! ### 2. Full gate-depth swap model (counting data–ancilla swaps as depth 1) -/

/-- A single full-depth swap step: either a layer of disjoint adjacent inter-vertex swaps or a
layer of disjoint local data–ancilla swaps at each vertex (as counted in Appendix A,
Algorithm 1 / Lemma A.3). -/
inductive FullSwapStep {V : Type*} (G : SimpleGraph V) (a : ℕ)
  | inter (L : SwapLayer G)
  | localSwap (loc : V → Equiv.Perm (Fin (a + 1)))
      (hinv : ∀ v, Function.Involutive (loc v))

namespace FullSwapStep

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- Permutation of `V × Fin (a + 1)` performed by one full-depth step. -/
def toSitePerm : FullSwapStep G a → Equiv.Perm (V × Fin (a + 1))
  | .inter L => L.toSitePerm a
  | .localSwap loc _ => SwapLayer.localSitePerm loc

@[simp]
theorem toSitePerm_inter (L : SwapLayer G) :
    (FullSwapStep.inter (a := a) L).toSitePerm = L.toSitePerm a := by
  rfl

@[simp]
theorem toSitePerm_localSwap (loc : V → Equiv.Perm (Fin (a + 1)))
    (hinv : ∀ v, Function.Involutive (loc v)) :
    (FullSwapStep.localSwap (G := G) loc hinv).toSitePerm = SwapLayer.localSitePerm loc := by
  rfl

end FullSwapStep

/-- A full gate-depth swap protocol (a list of `FullSwapStep`s). -/
abbrev FullSwapProtocol {V : Type*} (G : SimpleGraph V) (a : ℕ) := List (FullSwapStep G a)

namespace FullSwapProtocol

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- Total site permutation effected by a full-depth swap protocol. -/
def eval : FullSwapProtocol G a → Equiv.Perm (V × Fin (a + 1))
  | [] => Equiv.refl _
  | s :: rest => s.toSitePerm.trans (eval rest)

@[simp]
theorem eval_nil : eval (G := G) (a := a) [] = Equiv.refl _ := by
  rfl

@[simp]
theorem eval_cons (s : FullSwapStep G a) (rest : FullSwapProtocol G a) :
    eval (s :: rest) = s.toSitePerm.trans (eval rest) := by
  rfl

theorem eval_append (P₁ P₂ : FullSwapProtocol G a) :
    eval (P₁ ++ P₂) = (eval P₁).trans (eval P₂) := by
  induction P₁ with
  | nil => ext ⟨v, k⟩ <;> rfl
  | cons s tl ih => simp [eval, ih, Equiv.trans_assoc]

/-- Number of inter-vertex swap layers in a full-depth protocol. -/
def interDepth : FullSwapProtocol G a → ℕ
  | [] => 0
  | .inter _ :: rest => 1 + interDepth rest
  | .localSwap _ _ :: rest => interDepth rest

@[simp]
theorem interDepth_nil : interDepth (G := G) (a := a) [] = 0 := by
  rfl

@[simp]
theorem interDepth_inter (L : SwapLayer G) (rest : FullSwapProtocol G a) :
    interDepth (.inter L :: rest) = 1 + interDepth rest := by
  rfl

@[simp]
theorem interDepth_localSwap (loc : V → Equiv.Perm (Fin (a + 1)))
    (hinv : ∀ v, Function.Involutive (loc v)) (rest : FullSwapProtocol G a) :
    interDepth (.localSwap loc hinv :: rest) = interDepth rest := by
  rfl

theorem interDepth_append (P₁ P₂ : FullSwapProtocol G a) :
    interDepth (P₁ ++ P₂) = interDepth P₁ + interDepth P₂ := by
  induction P₁ with
  | nil => simp [interDepth]
  | cons s tl ih => cases s <;> simp [interDepth, ih, Nat.add_assoc]

/-- Compile a full-depth swap protocol to a `SwapProtocol` with depth equal to `interDepth`. -/
def toSwapProtocol : FullSwapProtocol G a → SwapProtocol G a
  | [] => SwapProtocol.id G a
  | .inter L :: rest => (SwapProtocol.ofLayer L a).append (toSwapProtocol rest)
  | .localSwap loc _ :: rest =>
    ({ initLocal := loc, steps := [] } : SwapProtocol G a).append (toSwapProtocol rest)

theorem depth_toSwapProtocol (P : FullSwapProtocol G a) :
    (toSwapProtocol P).depth = interDepth P := by
  induction P with
  | nil => rfl
  | cons s tl ih =>
    cases s with
    | inter L =>
      rw [toSwapProtocol, SwapProtocol.depth_append, SwapProtocol.depth_ofLayer, ih]
      rfl
    | localSwap loc hinv =>
      rw [toSwapProtocol, SwapProtocol.depth_append, ih]
      have h0 : ({ initLocal := loc, steps := [] } : SwapProtocol G a).depth = 0 := rfl
      rw [h0, zero_add]
      rfl

theorem eval_toSwapProtocol (P : FullSwapProtocol G a) :
    (toSwapProtocol P).eval = eval P := by
  induction P with
  | nil => simp [toSwapProtocol, eval]
  | cons s tl ih =>
    cases s with
    | inter L =>
      rw [toSwapProtocol, SwapProtocol.eval_append, SwapProtocol.eval_ofLayer, ih]
      rfl
    | localSwap loc hinv =>
      rw [toSwapProtocol, SwapProtocol.eval_append, ih]
      have hloc : ({ initLocal := loc, steps := [] } : SwapProtocol G a).eval =
          SwapLayer.localSitePerm loc := by
        ext ⟨v, k⟩ <;> simp [SwapProtocol.eval, SwapProtocol.evalSteps]
      rw [hloc]
      rfl

end FullSwapProtocol

/-! ### 3. Genuine Hilbert-space adaptive LOCC routing model -/

/-- Local computational basis of one vertex (`data` qubit at `0`, `a` ancillas at `1..a`). -/
abbrev LocalBasis (a : ℕ) := Fin (a + 1) → Bool

/-- Full computational basis of `V` vertices with `a` local ancillas each. -/
abbrev Reg (V : Type*) (a : ℕ) := V → LocalBasis a

/-- Vertex-factorized operator `⨂_{v ∈ V} K v` as a matrix on `Reg V a`. -/
def vertexTensorMatrix {V : Type*} [Fintype V] {a : ℕ}
    (K : V → Matrix (LocalBasis a) (LocalBasis a) ℂ) : Matrix (Reg V a) (Reg V a) ℂ :=
  Matrix.of fun y x ↦ ∏ v : V, K v (y v) (x v)

theorem vertexTensorMatrix_apply {V : Type*} [Fintype V] {a : ℕ}
    (K : V → Matrix (LocalBasis a) (LocalBasis a) ℂ) (y x : Reg V a) :
    vertexTensorMatrix K y x = ∏ v : V, K v (y v) (x v) := by
  rfl

/-- A finite vertex-factorized local LOCC instrument on `V` with `a` ancillas per vertex.
Any finite composition of local single-vertex unitaries, local projective measurements, and
classically controlled local unitaries is represented by a `LocalLOCC V a`. -/
structure LocalLOCC (V : Type u) [Fintype V] [DecidableEq V] (a : ℕ) where
  /-- Number of measurement outcomes. -/
  nOutcomes : ℕ
  /-- Vertex-local Kraus factors for each outcome `ω` and vertex `v`. -/
  kraus : Fin nOutcomes → V → Matrix (LocalBasis a) (LocalBasis a) ℂ
  /-- Completeness of the quantum instrument: `∑ ω, K(ω)ᴴ * K(ω) = 1`. -/
  complete :
    ∑ ω : Fin nOutcomes,
      (vertexTensorMatrix (kraus ω))ᴴ * vertexTensorMatrix (kraus ω) = 1

/-- A single 2-qubit unitary gate placed on the data qubits of an edge `(u, v)` of `G`. -/
structure EdgeGate {V : Type*} (G : SimpleGraph V) where
  /-- First endpoint vertex. -/
  u : V
  /-- Second endpoint vertex. -/
  v : V
  /-- The two endpoints are adjacent in `G`. -/
  adj : G.Adj u v
  /-- The 2-qubit unitary acting on `(data(u), data(v))`. -/
  gate : Matrix.unitaryGroup (Bool × Bool) ℂ

namespace EdgeGate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Action of a single `EdgeGate` on the full register `Reg V a`, acting via `g.gate` on
`(x g.u 0, x g.v 0)` and as the identity on all other qubits. -/
def toMatrix (g : EdgeGate G) (a : ℕ) : Matrix (Reg V a) (Reg V a) ℂ :=
  Matrix.of fun y x ↦
    if ∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) → y w k = x w k then
      (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y g.u 0, y g.v 0) (x g.u 0, x g.v 0)
    else 0

theorem toMatrix_apply (g : EdgeGate G) (a : ℕ) (y x : Reg V a) :
    g.toMatrix a y x =
      if ∀ w : V, ∀ k : Fin (a + 1), ¬((w = g.u ∨ w = g.v) ∧ k = 0) → y w k = x w k then
        (g.gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y g.u 0, y g.v 0) (x g.u 0, x g.v 0)
      else 0 := by
  rfl

end EdgeGate

/-- A single parallel layer of disjoint 2-qubit gates on edges of `G`. -/
structure GateLayer {V : Type*} (G : SimpleGraph V) where
  /-- List of edge gates executed in parallel in this depth-1 layer. -/
  gates : List (EdgeGate G)
  /-- All gate endpoints are pairwise distinct (disjoint 2-qubit gates). -/
  nodup_endpoints : (gates.flatMap fun g ↦ [g.u, g.v]).Nodup

namespace GateLayer

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Empty depth-1 gate layer. -/
def empty (G : SimpleGraph V) : GateLayer G where
  gates := []
  nodup_endpoints := List.nodup_nil

/-- Total unitary matrix of a parallel gate layer on `Reg V a`. -/
def toMatrix (L : GateLayer G) (a : ℕ) : Matrix (Reg V a) (Reg V a) ℂ :=
  L.gates.foldl (fun acc g ↦ g.toMatrix a * acc) 1

theorem toMatrix_eq_foldl (L : GateLayer G) (a : ℕ) :
    L.toMatrix a = L.gates.foldl (fun acc g ↦ g.toMatrix a * acc) 1 := by
  rfl

end GateLayer

/-- An adaptive quantum LOCC routing protocol on `G` with `a` ancillas per vertex, indexed by
inter-vertex 2-qubit gate depth `d : ℕ`.
At every step, arbitrary local operations, measurements, and classical communication (`LocalLOCC`)
precede an adaptively chosen layer of disjoint adjacent 2-qubit gates (`GateLayer G`). -/
inductive LOCCProtocol {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) : ℕ → Type u
  | base (loc : LocalLOCC V a) : LOCCProtocol G a 0
  | step {d : ℕ} (loc : LocalLOCC V a)
      (layer : Fin loc.nOutcomes → GateLayer G)
      (next : Fin loc.nOutcomes → LOCCProtocol G a d) : LOCCProtocol G a (d + 1)

/-- One measurement-outcome trajectory of an `LOCCProtocol`, recording the sequence of inter-vertex
gate layers executed along the branch and the total Kraus operator on `Reg V a`. -/
structure LOCCBranch {V : Type*} (G : SimpleGraph V) (a : ℕ) where
  /-- Sequence of inter-vertex gate layers executed along this branch. -/
  layers : List (GateLayer G)
  /-- Total Kraus operator on `Reg V a` along this branch. -/
  op : Matrix (Reg V a) (Reg V a) ℂ

namespace LOCCProtocol

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Enumerate all measurement-outcome branches of an adaptive LOCC protocol. -/
def branches : ∀ {d : ℕ}, LOCCProtocol G a d → List (LOCCBranch G a)
  | 0, .base loc =>
    (List.finRange loc.nOutcomes).map fun ω ↦
      ⟨[], vertexTensorMatrix (loc.kraus ω)⟩
  | _ + 1, .step loc layer next =>
    (List.finRange loc.nOutcomes).flatMap fun ω ↦
      (branches (next ω)).map fun b ↦
        ⟨layer ω :: b.layers,
          b.op * (layer ω).toMatrix a * vertexTensorMatrix (loc.kraus ω)⟩

theorem branches_base (loc : LocalLOCC V a) :
    (LOCCProtocol.base (G := G) loc).branches =
      (List.finRange loc.nOutcomes).map fun ω ↦ ⟨[], vertexTensorMatrix (loc.kraus ω)⟩ := by
  rfl

theorem branches_step {d : ℕ} (loc : LocalLOCC V a) (layer : Fin loc.nOutcomes → GateLayer G)
    (next : Fin loc.nOutcomes → LOCCProtocol G a d) :
    (LOCCProtocol.step loc layer next).branches =
      (List.finRange loc.nOutcomes).flatMap fun ω ↦
        (next ω).branches.map fun b ↦
          ⟨layer ω :: b.layers,
            b.op * (layer ω).toMatrix a * vertexTensorMatrix (loc.kraus ω)⟩ := by
  rfl

theorem length_layers_of_mem_branches {d : ℕ} (P : LOCCProtocol G a d)
    {b : LOCCBranch G a} (hb : b ∈ P.branches) : b.layers.length = d := by
  induction P generalizing b with
  | base loc =>
    simp only [branches, List.mem_map] at hb
    rcases hb with ⟨_, _, rfl⟩
    rfl
  | step loc layer next ih =>
    simp only [branches, List.mem_flatMap, List.mem_map] at hb
    rcases hb with ⟨ω, _, b', hb', rfl⟩
    simp [ih ω hb']

end

/-- Isometric embedding `|x⟩_data ↦ |x⟩_data ⊗ |0⟩_anc` initializing all `a` ancillas per vertex
to `|0⟩`. -/
def embedZero (V : Type*) [Fintype V] (a : ℕ) : Matrix (Reg V a) (V → Bool) ℂ :=
  Matrix.of fun y x ↦
    if (∀ v : V, y v 0 = x v) ∧ (∀ v : V, ∀ k : Fin a, y v k.succ = false) then 1 else 0

theorem embedZero_apply (V : Type*) [Fintype V] (a : ℕ) (y : Reg V a) (x : V → Bool) :
    embedZero V a y x =
      if (∀ v : V, y v 0 = x v) ∧ (∀ v : V, ∀ k : Fin a, y v k.succ = false) then 1 else 0 := by
  rfl

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- The data-qubit permutation unitary matrix `U_π` sending qubit `v` to vertex `π v`, i.e.
mapping computational basis state `|x⟩` to `|fun w ↦ x (π.symm w)⟩`. -/
def permMatrix (π : Equiv.Perm V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun y x ↦ if ∀ v : V, y (π v) = x v then 1 else 0

omit [DecidableEq V] in
theorem permMatrix_apply (π : Equiv.Perm V) (y x : V → Bool) :
    permMatrix π y x = if ∀ v : V, y (π v) = x v then 1 else 0 := by
  rfl

/-- An adaptive LOCC protocol implements permutation `π` on the data qubits if, on every
measurement branch `b`, acting on `|x⟩_data ⊗ |0⟩_anc` produces `(U_π |x⟩)_data ⊗ |φ_b⟩_anc` for
some branch-dependent ancilla state `φ_b` independent of the input data state `x`. -/
def Implements {d : ℕ} (P : LOCCProtocol G a d) (π : Equiv.Perm V) : Prop :=
  ∀ b ∈ P.branches, ∃ φ : (V → Fin a → Bool) → ℂ,
    ∀ (y : Reg V a) (x : V → Bool),
      (b.op * embedZero V a) y x =
        permMatrix π (fun v ↦ y v 0) x * φ (fun v k ↦ y v k.succ)

theorem implements_iff {d : ℕ} (P : LOCCProtocol G a d) (π : Equiv.Perm V) :
    P.Implements π ↔
      ∀ b ∈ P.branches, ∃ φ : (V → Fin a → Bool) → ℂ,
        ∀ (y : Reg V a) (x : V → Bool),
          (b.op * embedZero V a) y x =
            permMatrix π (fun v ↦ y v 0) x * φ (fun v k ↦ y v k.succ) := by
  rfl

end

end LOCCProtocol

/-! ### 4. Teleportation routing model -/

/-- A single round of teleportation routing on `G` with `a` local ancillas per vertex.
Each vertex `u` is routed along a simple path `path u` to `perm u`; each edge along every path is
assigned a Bell-pair preparation layer `layerOf u i < depth` (disjoint endpoints within each layer)
and distinct local ancilla slots `slotOut u i, slotIn u i : Fin a` at its endpoints. -/
structure TeleRound {V : Type*} (G : SimpleGraph V) (a : ℕ) where
  /-- Permutation implemented by this teleportation round. -/
  perm : Equiv.Perm V
  /-- Simple path from each vertex `u` to its target `perm u`. -/
  path : ∀ u : V, G.Walk u (perm u)
  /-- Every teleportation path is simple. -/
  isPath : ∀ u : V, (path u).IsPath
  /-- Number of parallel 2-qubit gate layers used to prepare all Bell pairs along the paths. -/
  depth : ℕ
  /-- Layer index at which the `i`-th edge of `path u` prepares its Bell pair. -/
  layerOf : ∀ (u : V), Fin (path u).length → Fin depth
  /-- Ancilla slot at the source vertex of the `i`-th edge of `path u`. -/
  slotOut : ∀ (u : V), Fin (path u).length → Fin a
  /-- Ancilla slot at the target vertex of the `i`-th edge of `path u`. -/
  slotIn : ∀ (u : V), Fin (path u).length → Fin a
  /-- Edges scheduled in the same layer have pairwise disjoint endpoints. -/
  disjoint_layer :
    ∀ (u₁ : V) (i₁ : Fin (path u₁).length) (u₂ : V) (i₂ : Fin (path u₂).length),
      (u₁ ≠ u₂ ∨ i₁.1 ≠ i₂.1) →
      layerOf u₁ i₁ = layerOf u₂ i₂ →
      let x₁ := (path u₁).getVert i₁.1
      let y₁ := (path u₁).getVert (i₁.1 + 1)
      let x₂ := (path u₂).getVert i₂.1
      let y₂ := (path u₂).getVert (i₂.1 + 1)
      x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂
  /-- Distinct outgoing path-edge endpoints at the same vertex use distinct local ancilla slots. -/
  slotOut_inj :
    ∀ (u₁ : V) (i₁ : Fin (path u₁).length) (u₂ : V) (i₂ : Fin (path u₂).length),
      (path u₁).getVert i₁.1 = (path u₂).getVert i₂.1 →
      slotOut u₁ i₁ = slotOut u₂ i₂ →
      u₁ = u₂ ∧ i₁.1 = i₂.1
  /-- Distinct incoming path-edge endpoints at the same vertex use distinct local ancilla slots. -/
  slotIn_inj :
    ∀ (u₁ : V) (i₁ : Fin (path u₁).length) (u₂ : V) (i₂ : Fin (path u₂).length),
      (path u₁).getVert (i₁.1 + 1) = (path u₂).getVert (i₂.1 + 1) →
      slotIn u₁ i₁ = slotIn u₂ i₂ →
      u₁ = u₂ ∧ i₁.1 = i₂.1
  /-- Outgoing and incoming path-edge endpoints at the same vertex use disjoint ancilla slots. -/
  slotOut_ne_slotIn :
    ∀ (u₁ : V) (i₁ : Fin (path u₁).length) (u₂ : V) (i₂ : Fin (path u₂).length),
      (path u₁).getVert i₁.1 = (path u₂).getVert (i₂.1 + 1) →
      slotOut u₁ i₁ ≠ slotIn u₂ i₂

namespace TeleRound

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- Every nontrivial teleportation round uses at least one Bell-pair preparation layer. -/
theorem pos_depth_of_ne_one (r : TeleRound G a) (h : r.perm ≠ 1) : 0 < r.depth := by
  have ⟨u, hu⟩ : ∃ u, r.perm u ≠ u := by
    by_contra hall
    push Not at hall
    exact h (Equiv.ext hall)
  have hlen : 0 < (r.path u).length := by
    by_contra h0
    have h0' : (r.path u).length = 0 := Nat.eq_zero_of_not_pos h0
    exact hu (Walk.eq_of_length_eq_zero h0').symm
  exact Fin.pos (r.layerOf u ⟨0, hlen⟩)

/-- Every vertex belongs to at most `a` nontrivial paths of a `TeleRound G a`. -/
theorem card_paths_containing_le [Fintype V] [DecidableEq V] (r : TeleRound G a) (v : V) :
    (Finset.univ.filter fun u : V ↦ r.perm u ≠ u ∧ v ∈ (r.path u).support).card ≤ a := by
  classical
  by_cases ha : a = 0
  · subst ha
    have hemp : (Finset.univ.filter fun u : V ↦ r.perm u ≠ u ∧ v ∈ (r.path u).support) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hne, _⟩
      have hlen : 0 < (r.path u).length := by
        by_contra h0
        exact hne (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)).symm
      exact Fin.elim0 (r.slotOut u ⟨0, hlen⟩)
    simp [hemp]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    let slotAt : V → Fin a := fun u ↦
      if h : ∃ i : Fin (r.path u).length, (r.path u).getVert i.1 = v then
        r.slotOut u h.choose
      else if h' : ∃ i : Fin (r.path u).length, (r.path u).getVert (i.1 + 1) = v then
        r.slotIn u h'.choose
      else ⟨0, ha_pos⟩
    have hmem_ex : ∀ u, r.perm u ≠ u → v ∈ (r.path u).support →
        (∃ i : Fin (r.path u).length, (r.path u).getVert i.1 = v) ∨
        (∃ i : Fin (r.path u).length, (r.path u).getVert (i.1 + 1) = v) := by
      intro u hne hv
      rw [Walk.mem_support_iff_exists_getVert] at hv
      rcases hv with ⟨j, hj, hjle⟩
      have hlen : 0 < (r.path u).length := by
        by_contra h0
        exact hne (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)).symm
      by_cases hlt : j < (r.path u).length
      · exact Or.inl ⟨⟨j, hlt⟩, hj⟩
      · have hjeq : j = (r.path u).length := by omega
        refine Or.inr ⟨⟨(r.path u).length - 1, by omega⟩, ?_⟩
        simpa [Nat.sub_add_cancel hlen, hjeq] using hj
    have hinj : Set.InjOn slotAt
        ↑(Finset.univ.filter fun u : V ↦ r.perm u ≠ u ∧ v ∈ (r.path u).support) := by
      intro u₁ hu₁ u₂ hu₂ hfeq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu₁ hu₂
      rcases hmem_ex u₁ hu₁.1 hu₁.2 with h₁ | h₁ <;>
        rcases hmem_ex u₂ hu₂.1 hu₂.2 with h₂ | h₂
      · simp only [slotAt, h₁, h₂, ↓reduceDIte] at hfeq
        exact (r.slotOut_inj u₁ h₁.choose u₂ h₂.choose (h₁.choose_spec.trans h₂.choose_spec.symm)
          hfeq).1
      · by_cases h₂' : ∃ i : Fin (r.path u₂).length, (r.path u₂).getVert i.1 = v
        · simp only [slotAt, h₁, h₂', ↓reduceDIte] at hfeq
          exact (r.slotOut_inj u₁ h₁.choose u₂ h₂'.choose
            (h₁.choose_spec.trans h₂'.choose_spec.symm) hfeq).1
        · simp only [slotAt, h₁, h₂', h₂, ↓reduceDIte] at hfeq
          exact (r.slotOut_ne_slotIn u₁ h₁.choose u₂ h₂.choose
            (h₁.choose_spec.trans h₂.choose_spec.symm) hfeq).elim
      · by_cases h₁' : ∃ i : Fin (r.path u₁).length, (r.path u₁).getVert i.1 = v
        · simp only [slotAt, h₁', h₂, ↓reduceDIte] at hfeq
          exact (r.slotOut_inj u₁ h₁'.choose u₂ h₂.choose
            (h₁'.choose_spec.trans h₂.choose_spec.symm) hfeq).1
        · simp only [slotAt, h₁', h₁, h₂, ↓reduceDIte] at hfeq
          exact (r.slotOut_ne_slotIn u₂ h₂.choose u₁ h₁.choose
            (h₂.choose_spec.trans h₁.choose_spec.symm) hfeq.symm).elim
      · by_cases h₁' : ∃ i : Fin (r.path u₁).length, (r.path u₁).getVert i.1 = v <;>
          by_cases h₂' : ∃ i : Fin (r.path u₂).length, (r.path u₂).getVert i.1 = v
        · simp only [slotAt, h₁', h₂', ↓reduceDIte] at hfeq
          exact (r.slotOut_inj u₁ h₁'.choose u₂ h₂'.choose
            (h₁'.choose_spec.trans h₂'.choose_spec.symm) hfeq).1
        · simp only [slotAt, h₁', h₂', h₂, ↓reduceDIte] at hfeq
          exact (r.slotOut_ne_slotIn u₁ h₁'.choose u₂ h₂.choose
            (h₁'.choose_spec.trans h₂.choose_spec.symm) hfeq).elim
        · simp only [slotAt, h₁', h₁, h₂', ↓reduceDIte] at hfeq
          exact (r.slotOut_ne_slotIn u₂ h₂'.choose u₁ h₁.choose
            (h₂'.choose_spec.trans h₁.choose_spec.symm) hfeq.symm).elim
        · simp only [slotAt, h₁', h₁, h₂', h₂, ↓reduceDIte] at hfeq
          exact (r.slotIn_inj u₁ h₁.choose u₂ h₂.choose
            (h₁.choose_spec.trans h₂.choose_spec.symm) hfeq).1
    calc (Finset.univ.filter fun u : V ↦ r.perm u ≠ u ∧ v ∈ (r.path u).support).card
        ≤ (Finset.univ : Finset (Fin a)).card :=
          Finset.card_le_card_of_injOn slotAt (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = a := Fintype.card_fin a

end TeleRound

/-- A single phase of a teleportation protocol: either a clean-ancilla swap subprotocol or a
path-teleportation round. -/
inductive TelePhase {V : Type*} (G : SimpleGraph V) (a : ℕ)
  | swap (π : Equiv.Perm V) (P : SwapProtocol G a) (hP : P.Implements π)
  | tele (r : TeleRound G a)

namespace TelePhase

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- Permutation implemented by one teleportation phase. -/
def perm : TelePhase G a → Equiv.Perm V
  | .swap π _ _ => π
  | .tele r => r.perm

@[simp]
theorem perm_swap (π : Equiv.Perm V) (P : SwapProtocol G a) (hP : P.Implements π) :
    (TelePhase.swap π P hP).perm = π := by
  rfl

@[simp]
theorem perm_tele (r : TeleRound G a) : (TelePhase.tele r).perm = r.perm := by
  rfl

/-- Depth of one teleportation phase. -/
@[expose] def depth : TelePhase G a → ℕ
  | .swap _ P _ => P.depth
  | .tele r => r.depth

@[simp]
theorem depth_swap (π : Equiv.Perm V) (P : SwapProtocol G a) (hP : P.Implements π) :
    (TelePhase.swap π P hP).depth = P.depth := by
  rfl

@[simp]
theorem depth_tele (r : TeleRound G a) : (TelePhase.tele r).depth = r.depth := by
  rfl

end TelePhase

/-- A teleportation routing protocol on `G` with `a` ancillas per vertex: a sequence of
teleportation phases (`TelePhase G a`). -/
abbrev TeleProtocol {V : Type*} (G : SimpleGraph V) (a : ℕ) :=
  List (TelePhase G a)

namespace TeleProtocol

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

/-- Total depth of a teleportation protocol. -/
@[expose] def depth (P : TeleProtocol G a) : ℕ :=
  (P.map TelePhase.depth).sum

@[simp]
theorem depth_nil : depth (G := G) (a := a) [] = 0 := by
  rfl

@[simp]
theorem depth_cons (ph : TelePhase G a) (rest : TeleProtocol G a) :
    depth (ph :: rest) = ph.depth + depth rest := by
  rfl

/-- Total permutation implemented by a teleportation protocol. -/
def perm : TeleProtocol G a → Equiv.Perm V
  | [] => Equiv.refl _
  | ph :: rest => ph.perm.trans (perm rest)

@[simp]
theorem perm_nil : perm (G := G) (a := a) [] = Equiv.refl _ := by
  rfl

@[simp]
theorem perm_cons (ph : TelePhase G a) (rest : TeleProtocol G a) :
    perm (ph :: rest) = ph.perm.trans (perm rest) := by
  rfl

/-- A teleportation protocol implements `π` if its composed permutation equals `π`. -/
def Implements (P : TeleProtocol G a) (π : Equiv.Perm V) : Prop :=
  P.perm = π

theorem implements_iff (P : TeleProtocol G a) (π : Equiv.Perm V) :
    P.Implements π ↔ P.perm = π := by
  rfl

theorem depth_append (P₁ P₂ : TeleProtocol G a) :
    (P₁ ++ P₂).depth = P₁.depth + P₂.depth := by
  simp [depth]

theorem perm_append (P₁ P₂ : TeleProtocol G a) :
    (P₁ ++ P₂).perm = P₁.perm.trans P₂.perm := by
  induction P₁ with
  | nil => ext v; rfl
  | cons ph tl ih => simp [perm, ih, Equiv.trans_assoc]

/-- Embed any swap protocol implementing `π` into a teleportation protocol of identical depth. -/
def ofSwap {π : Equiv.Perm V} (P : SwapProtocol G a) (hP : P.Implements π) : TeleProtocol G a :=
  [.swap π P hP]

@[simp]
theorem depth_ofSwap {π : Equiv.Perm V} (P : SwapProtocol G a) (hP : P.Implements π) :
    (ofSwap P hP).depth = P.depth := by
  simp [ofSwap, depth, TelePhase.depth]

theorem implements_ofSwap {π : Equiv.Perm V} (P : SwapProtocol G a) (hP : P.Implements π) :
    (ofSwap P hP).Implements π := by
  simp [ofSwap, Implements, perm, TelePhase.perm]

/-- Wrap a single `TeleRound` as a `TeleProtocol` of identical depth. -/
def ofRound (r : TeleRound G a) : TeleProtocol G a :=
  [.tele r]

@[simp]
theorem depth_ofRound (r : TeleRound G a) : (ofRound r).depth = r.depth := by
  simp [ofRound, depth, TelePhase.depth]

theorem implements_ofRound (r : TeleRound G a) : (ofRound r).Implements r.perm := by
  simp [ofRound, Implements, perm, TelePhase.perm]

end TeleProtocol

/-! ### 5. Routing numbers and teleportation advantage -/

section RoutingNumbers

/-- Swap routing time `rt_swap(G, π)` with `a` local ancillas per vertex. -/
noncomputable def swapRoutingTime {V : Type*} (G : SimpleGraph V) (a : ℕ)
    (π : Equiv.Perm V) : ℕ :=
  sInf {d : ℕ | ∃ P : SwapProtocol G a, P.depth = d ∧ P.Implements π}

/-- Worst-case swap routing time `rt_swap(G)` over all permutations of `V`. -/
noncomputable def worstSwapRoutingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) : ℕ :=
  Finset.univ.sup (swapRoutingTime G a)

/-- Sparse swap routing time `rt_swap(G, k)` over permutations moving at most `k` tokens. -/
noncomputable def sparseSwapRoutingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm V ↦
    (Finset.univ.filter fun v : V ↦ π v ≠ v).card ≤ k).sup (swapRoutingTime G a)

/-- Teleportation routing time `rt_tele(G, π)` with `a` local ancillas per vertex. -/
noncomputable def teleRoutingTime {V : Type*} (G : SimpleGraph V) (a : ℕ)
    (π : Equiv.Perm V) : ℕ :=
  sInf {d : ℕ | ∃ P : TeleProtocol G a, P.depth = d ∧ P.Implements π}

/-- Worst-case teleportation routing time `rt_tele(G)` over all permutations of `V`. -/
noncomputable def worstTeleRoutingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) : ℕ :=
  Finset.univ.sup (teleRoutingTime G a)

/-- Adaptive LOCC routing time `rt_LOCC(G, π)` with `a` local ancillas per vertex. -/
noncomputable def loccRoutingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) (π : Equiv.Perm V) : ℕ :=
  sInf {d : ℕ | ∃ P : LOCCProtocol G a d, P.Implements π}

/-- Worst-case LOCC routing time `rt_LOCC(G)` over all permutations of `V`. -/
noncomputable def worstLOCCRoutingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) : ℕ :=
  Finset.univ.sup (loccRoutingTime G a)

/-- Per-permutation teleportation advantage `adv(G, π) = rt_swap(G, π) / rt_tele(G, π)` (Eq. 9). -/
noncomputable def teleAdvantagePerm {V : Type*} (G : SimpleGraph V) (a : ℕ)
    (π : Equiv.Perm V) : ℝ :=
  (swapRoutingTime G a π : ℝ) / (teleRoutingTime G a π : ℝ)

/-- Worst-case teleportation advantage `adv(G) = rt_swap(G) / rt_tele(G)` (Eq. 13). -/
noncomputable def teleAdvantage {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) : ℝ :=
  (worstSwapRoutingTime G a : ℝ) / (worstTeleRoutingTime G a : ℝ)

/-- Maximum worst-case teleportation advantage `adv*(N) = max_G adv(G)` over all connected simple
graphs on `N` vertices (Eq. 15, `eq:advtg`). -/
noncomputable def maxTeleAdvantage (a N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ r = teleAdvantage G a}

theorem swapRoutingTime_le_of_implements {V : Type*} {G : SimpleGraph V} {a : ℕ}
    {π : Equiv.Perm V} (P : SwapProtocol G a) (hP : P.Implements π) :
    swapRoutingTime G a π ≤ P.depth :=
  Nat.sInf_le ⟨P, rfl, hP⟩

theorem exists_swapProtocol_eq_swapRoutingTime {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    ∃ P : SwapProtocol G a, P.depth = swapRoutingTime G a π ∧ P.Implements π := by
  have hne : {d : ℕ | ∃ P : SwapProtocol G a, P.depth = d ∧ P.Implements π}.Nonempty := by
    obtain ⟨P, hP⟩ := SwapProtocol.exists_implements hconn a π
    exact ⟨P.depth, P, rfl, hP⟩
  exact Nat.sInf_mem hne

theorem le_swapRoutingTime_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {a : ℕ} {π : Equiv.Perm V} {n : ℕ} :
    n ≤ swapRoutingTime G a π ↔ ∀ P : SwapProtocol G a, P.Implements π → n ≤ P.depth := by
  constructor
  · intro hn P hP
    exact hn.trans (swapRoutingTime_le_of_implements P hP)
  · intro hall
    obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
    rw [← hdepth]
    exact hall P hP

theorem swapRoutingTime_le_worst {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a : ℕ) (π : Equiv.Perm V) :
    swapRoutingTime G a π ≤ worstSwapRoutingTime G a :=
  Finset.le_sup (f := swapRoutingTime G a) (Finset.mem_univ π)

theorem worstSwapRoutingTime_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a n : ℕ}
    (h : ∀ π : Equiv.Perm V, swapRoutingTime G a π ≤ n) :
    worstSwapRoutingTime G a ≤ n :=
  Finset.sup_le fun π _ ↦ h π

theorem swapRoutingTime_mono_ancilla {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : ℕ} (hab : a ≤ b) (hconn : G.Connected) (π : Equiv.Perm V) :
    swapRoutingTime G b π ≤ swapRoutingTime G a π := by
  obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
  rw [← hdepth, ← SwapProtocol.depth_liftAncilla hab P]
  exact swapRoutingTime_le_of_implements (P.liftAncilla hab) (hP.liftAncilla hab)

theorem swapRoutingTime_mono_graph {V : Type*} [Finite V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    swapRoutingTime H a π ≤ swapRoutingTime G a π := by
  obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
  rw [← hdepth, ← SwapProtocol.depth_mono hle P]
  exact swapRoutingTime_le_of_implements (P.mono hle) (hP.mono hle)

theorem worstSwapRoutingTime_mono_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hle : G ≤ H) (hconn : G.Connected) (a : ℕ) :
    worstSwapRoutingTime H a ≤ worstSwapRoutingTime G a :=
  worstSwapRoutingTime_le fun π ↦
    (swapRoutingTime_mono_graph hle hconn a π).trans (swapRoutingTime_le_worst a π)

theorem swapRoutingTime_mapIso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hconn : G.Connected)
    (a : ℕ) (π : Equiv.Perm V) :
    swapRoutingTime H a (e.toEquiv.symm.trans (π.trans e.toEquiv)) = swapRoutingTime G a π := by
  have hconnH : H.Connected := e.connected_iff.mp hconn
  apply le_antisymm
  · obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
    rw [← hdepth, ← SwapProtocol.depth_mapIso e P]
    exact swapRoutingTime_le_of_implements (P.mapIso e) (hP.mapIso e)
  · obtain ⟨Q, hdepth, hQ⟩ :=
      exists_swapProtocol_eq_swapRoutingTime hconnH a (e.toEquiv.symm.trans (π.trans e.toEquiv))
    rw [← hdepth, ← SwapProtocol.depth_mapIso e.symm Q]
    have hQ' := hQ.mapIso e.symm
    have hpeq : e.symm.toEquiv.symm.trans
        ((e.toEquiv.symm.trans (π.trans e.toEquiv)).trans e.symm.toEquiv) = π := by
      ext v
      change e.symm (e (π (e.symm (e v)))) = π v
      simp
    rw [hpeq] at hQ'
    exact swapRoutingTime_le_of_implements (Q.mapIso e.symm) hQ'

theorem worstSwapRoutingTime_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hconn : G.Connected) (a : ℕ) :
    worstSwapRoutingTime H a = worstSwapRoutingTime G a := by
  apply le_antisymm
  · apply worstSwapRoutingTime_le
    intro σ
    let π : Equiv.Perm V := e.toEquiv.trans (σ.trans e.toEquiv.symm)
    have hσ : σ = e.toEquiv.symm.trans (π.trans e.toEquiv) := by
      ext w; simp [π]
    rw [hσ, swapRoutingTime_mapIso e hconn]
    exact swapRoutingTime_le_worst a π
  · apply worstSwapRoutingTime_le
    intro π
    rw [← swapRoutingTime_mapIso e hconn]
    exact swapRoutingTime_le_worst a _

theorem teleRoutingTime_le_of_implements {V : Type*} {G : SimpleGraph V} {a : ℕ}
    {π : Equiv.Perm V} (P : TeleProtocol G a) (hP : P.Implements π) :
    teleRoutingTime G a π ≤ P.depth :=
  Nat.sInf_le ⟨P, rfl, hP⟩

theorem teleRoutingTime_le_swapRoutingTime {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    teleRoutingTime G a π ≤ swapRoutingTime G a π := by
  obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
  rw [← hdepth, ← TeleProtocol.depth_ofSwap P hP]
  exact teleRoutingTime_le_of_implements (TeleProtocol.ofSwap P hP)
    (TeleProtocol.implements_ofSwap P hP)

theorem exists_teleProtocol_eq_teleRoutingTime {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    ∃ P : TeleProtocol G a, P.depth = teleRoutingTime G a π ∧ P.Implements π := by
  have hne : {d : ℕ | ∃ P : TeleProtocol G a, P.depth = d ∧ P.Implements π}.Nonempty := by
    obtain ⟨P, hP⟩ := SwapProtocol.exists_implements hconn a π
    exact ⟨P.depth, TeleProtocol.ofSwap P hP, TeleProtocol.depth_ofSwap P hP,
      TeleProtocol.implements_ofSwap P hP⟩
  exact Nat.sInf_mem hne

theorem teleRoutingTime_le_worst {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a : ℕ) (π : Equiv.Perm V) :
    teleRoutingTime G a π ≤ worstTeleRoutingTime G a :=
  Finset.le_sup (f := teleRoutingTime G a) (Finset.mem_univ π)

theorem worstTeleRoutingTime_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a n : ℕ}
    (h : ∀ π : Equiv.Perm V, teleRoutingTime G a π ≤ n) :
    worstTeleRoutingTime G a ≤ n :=
  Finset.sup_le fun π _ ↦ h π

theorem worstTeleRoutingTime_le_worstSwapRoutingTime {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (a : ℕ) :
    worstTeleRoutingTime G a ≤ worstSwapRoutingTime G a :=
  worstTeleRoutingTime_le fun π ↦
    (teleRoutingTime_le_swapRoutingTime hconn a π).trans (swapRoutingTime_le_worst a π)

theorem loccRoutingTime_eq_sInf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℕ) (π : Equiv.Perm V) :
    loccRoutingTime G a π = sInf {d : ℕ | ∃ P : LOCCProtocol G a d, P.Implements π} := by
  rfl

theorem loccRoutingTime_le_of_implements {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a d : ℕ} {π : Equiv.Perm V}
    (P : LOCCProtocol G a d) (hP : P.Implements π) :
    loccRoutingTime G a π ≤ d :=
  Nat.sInf_le ⟨P, hP⟩

theorem loccRoutingTime_le_worst {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a : ℕ) (π : Equiv.Perm V) :
    loccRoutingTime G a π ≤ worstLOCCRoutingTime G a :=
  Finset.le_sup (f := loccRoutingTime G a) (Finset.mem_univ π)

theorem worstLOCCRoutingTime_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a n : ℕ}
    (h : ∀ π : Equiv.Perm V, loccRoutingTime G a π ≤ n) :
    worstLOCCRoutingTime G a ≤ n :=
  Finset.sup_le fun π _ ↦ h π

theorem swapRoutingTime_le_sparse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a k : ℕ} {π : Equiv.Perm V}
    (hπ : (Finset.univ.filter fun v : V ↦ π v ≠ v).card ≤ k) :
    swapRoutingTime G a π ≤ sparseSwapRoutingTime G a k :=
  Finset.le_sup (f := swapRoutingTime G a) (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩)

theorem sparseSwapRoutingTime_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a k n : ℕ}
    (h : ∀ π : Equiv.Perm V,
      (Finset.univ.filter fun v : V ↦ π v ≠ v).card ≤ k → swapRoutingTime G a π ≤ n) :
    sparseSwapRoutingTime G a k ≤ n :=
  Finset.sup_le fun π hπ ↦ h π (Finset.mem_filter.mp hπ).2

theorem le_teleRoutingTime_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {a : ℕ} {π : Equiv.Perm V} {n : ℕ} :
    n ≤ teleRoutingTime G a π ↔ ∀ P : TeleProtocol G a, P.Implements π → n ≤ P.depth := by
  constructor
  · intro hn P hP
    exact hn.trans (teleRoutingTime_le_of_implements P hP)
  · intro hall
    obtain ⟨P, hdepth, hP⟩ := exists_teleProtocol_eq_teleRoutingTime hconn a π
    rw [← hdepth]
    exact hall P hP

theorem teleAdvantagePerm_eq {V : Type*} (G : SimpleGraph V) (a : ℕ) (π : Equiv.Perm V) :
    teleAdvantagePerm G a π = (swapRoutingTime G a π : ℝ) / (teleRoutingTime G a π : ℝ) := by
  rfl

theorem teleAdvantage_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : ℕ) :
    teleAdvantage G a = (worstSwapRoutingTime G a : ℝ) / (worstTeleRoutingTime G a : ℝ) := by
  rfl

theorem maxTeleAdvantage_eq (a N : ℕ) :
    maxTeleAdvantage a N =
      sSup {r : ℝ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ r = teleAdvantage G a} := by
  rfl

theorem swapRoutingTime_le_of_comp {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (a : ℕ) (π₁ π₂ : Equiv.Perm V) :
    swapRoutingTime G a (π₁.trans π₂) ≤ swapRoutingTime G a π₁ + swapRoutingTime G a π₂ := by
  obtain ⟨P₁, hd₁, hP₁⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π₁
  obtain ⟨P₂, hd₂, hP₂⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π₂
  rw [← hd₁, ← hd₂, ← SwapProtocol.depth_append P₁ P₂]
  exact swapRoutingTime_le_of_implements (P₁.append P₂) (hP₁.append hP₂)

theorem teleRoutingTime_le_of_comp {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (a : ℕ) (π₁ π₂ : Equiv.Perm V) :
    teleRoutingTime G a (π₁.trans π₂) ≤ teleRoutingTime G a π₁ + teleRoutingTime G a π₂ := by
  obtain ⟨P₁, hd₁, hP₁⟩ := exists_teleProtocol_eq_teleRoutingTime hconn a π₁
  obtain ⟨P₂, hd₂, hP₂⟩ := exists_teleProtocol_eq_teleRoutingTime hconn a π₂
  rw [← hd₁, ← hd₂, ← TeleProtocol.depth_append P₁ P₂]
  exact teleRoutingTime_le_of_implements (P₁ ++ P₂) (by
    simp only [TeleProtocol.Implements, TeleProtocol.perm_append]
    rw [hP₁, hP₂])

end RoutingNumbers

end Papers.arxiv_2204_04185
