module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Inoue, Naoki Kitamura, Taisuke
   Izumi, Toshimitsu Masuzawa, "Computational Power of a Single Oblivious Mobile Agent in
   Two-Edge-Connected Graphs", arXiv:2211.00332, https://arxiv.org/abs/2211.00332. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log

/-!
# Core Model, Bitstring Storage Encoding, and Simulator Algorithm

Formalizes Section 2 (Preliminaries: port-numbered graphs, mobile agent algorithms, configurations,
executions, $\gamma$-configurations, simulation, and round complexity) and Section 3.1–3.3
(storage variables, prefix-free bitstring encoding, and Algorithms 1–5) of
Taichi Inoue, Naoki Kitamura, Taisuke Izumi, and Toshimitsu Masuzawa,
*Computational Power of a Single Oblivious Mobile Agent in Two-Edge-Connected Graphs*
(`arXiv:2211.00332`).

## Main definitions

* `Papers.arxiv_2211_00332.BitString`: finite binary strings `{0, 1}*` (`List Bool`).
* `Papers.arxiv_2211_00332.MobileAgentAlg`: single mobile agent algorithm `(m, M, M', φ)`.
* `Papers.arxiv_2211_00332.Config`: system configuration `((M_i), m, p, l)` (Definition 1).
* `Papers.arxiv_2211_00332.FollowsTransition`, `stepConfig`, `exec`: deterministic execution
  `E(G, C, A)` including termination semantics `-1` (Definition 2, `def:exec`).
* `Papers.arxiv_2211_00332.GammaMap`, `GammaMap.apply`: $\gamma$-configuration interpreter
  (Definition 3, `def:gamma`).
* `Papers.arxiv_2211_00332.Simulates`, `SimulatesWithBound`, `SimulatesLiteralUnique`:
  algorithm simulation and polynomial-time round overhead (Definitions 4–5, `def:simulation`).
* `Papers.arxiv_2211_00332.SimStorage`, `encodeStorage`, `decodeStorage`: node storage fields
  from Table 1 (`tb:variables`) with self-delimiting $O(\lambda^* + \log \Delta)$-bit encoding.
* `Papers.arxiv_2211_00332.localCompStorage`, `dfsStep`, `cleanUpStep`, `transMemStep`,
  `moveResetStep`, `mainStep`, `simAlg`, `simGamma`: Algorithms 1–5 (`alg:main`–`alg:movereset`).

## Main results

* `Papers.arxiv_2211_00332.followsTransition_iff_eq_stepConfig`: unique deterministic step
  characterization for Definition 2 (`def:exec`).
* `Papers.arxiv_2211_00332.decodeStorage_encodeStorage`: lossless bitstring roundtrip.
* `Papers.arxiv_2211_00332.length_encodeStorage_le_log`: $O(\lambda^* + \log \Delta)$ bit bound.
* `Papers.arxiv_2211_00332.simAlg_isOblivious`: the simulator algorithm is oblivious (0-bit).
-/

public section

namespace Papers.arxiv_2211_00332

open Cslib.Distributed.LocalGraph

/-! ### Port-numbering helpers on `SimpleGraph` -/

section PortHelpers

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Neighbor of `u` reached via local port `p`, corresponding to `π_u(p)`. -/
@[expose] def portTarget (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) : V :=
  ((N.port u).symm p).1

/-- The vertex reached via local port `p` is adjacent to `u`. -/
theorem portTarget_adj (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    G.Adj u (portTarget N u p) :=
  ((N.port u).symm p).2

/-- The vertex reached via a local port is distinct from `u`. -/
theorem portTarget_ne_self (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    portTarget N u p ≠ u :=
  (portTarget_adj N u p).ne.symm

/-- Local port at `u` leading to neighbor `w`, corresponding to `π_u⁻¹(w)`. -/
@[expose] def portOfAdj (N : PortNumbering G) {u w : V} (h : G.Adj u w) : Fin (G.degree u) :=
  N.port u ⟨w, h⟩

/-- Entry port at `portTarget N u p` when moving from `u` through port `p`. -/
@[expose] def revPort (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    Fin (G.degree (portTarget N u p)) :=
  portOfAdj N (portTarget_adj N u p).symm

@[simp]
theorem portTarget_portOfAdj (N : PortNumbering G) {u w : V} (h : G.Adj u w) :
    portTarget N u (portOfAdj N h) = w := by
  simp [portTarget, portOfAdj]

@[simp]
theorem portOfAdj_portTarget (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    portOfAdj N (portTarget_adj N u p) = p := by
  simp [portTarget, portOfAdj]

@[simp]
theorem portTarget_revPort (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    portTarget N (portTarget N u p) (revPort N u p) = u := by
  simp [revPort]

/-- Moving through `p` and immediately returning through `revPort` recovers port `p`. -/
theorem revPort_revPort_val (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) :
    (revPort N (portTarget N u p) (revPort N u p)).val = p.val := by
  have haux : ∀ (w : V) (q : Fin (G.degree w)) (u' : V) (hu : portTarget N w q = u')
      (h : G.Adj u' w), (revPort N w q).val = (portOfAdj N h).val := by
    intro w q u' hu h
    subst hu
    rfl
  rw [haux (portTarget N u p) (revPort N u p) u (portTarget_revPort N u p) (portTarget_adj N u p)]
  exact congrArg Fin.val (portOfAdj_portTarget N u p)

/-- Local ports at `u` map injectively to neighbors of `u`. -/
theorem portTarget_injective (N : PortNumbering G) (u : V) :
    Function.Injective (portTarget N u) := by
  intro p q hpq
  have hsub : (N.port u).symm p = (N.port u).symm q := Subtype.ext hpq
  exact (N.port u).symm.injective hsub

/-- Every neighbor `w` of `u` is reached by a unique port `portOfAdj N h`. -/
theorem portTarget_eq_iff (N : PortNumbering G) (u : V) (p : Fin (G.degree u)) {w : V}
    (h : G.Adj u w) : portTarget N u p = w ↔ p = portOfAdj N h := by
  constructor
  · intro hp
    apply portTarget_injective N u
    rw [hp, portTarget_portOfAdj]
  · intro hp
    rw [hp, portTarget_portOfAdj]

/-- In a nontrivial 2-edge-connected finite simple graph, every vertex has degree at least `2`. -/
theorem two_le_degree_of_isEdgeConnected [Nontrivial V] (hG : G.IsEdgeConnected 2) (u : V) :
    2 ≤ G.degree u := by
  have h := SimpleGraph.IsEdgeConnected.le_degree (u := u) hG
  exact_mod_cast h

end PortHelpers

section EdgeConnectedCard

variable {V : Type*} {G : SimpleGraph V}

/-- In a nontrivial 2-edge-connected finite simple graph, `G.maxDegree ≥ 2`. -/
theorem two_le_maxDegree_of_isEdgeConnected [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 2) : 2 ≤ G.maxDegree := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  exact le_trans (two_le_degree_of_isEdgeConnected hG u) (G.degree_le_maxDegree u)

/-- In a nontrivial 2-edge-connected finite simple graph, there are at least `3` vertices. -/
theorem three_le_card_of_isEdgeConnected [Fintype V] [Nontrivial V]
    (hG : G.IsEdgeConnected 2) : 3 ≤ Fintype.card V := by
  classical
  have hmax := two_le_maxDegree_of_isEdgeConnected hG
  have hlt := G.maxDegree_lt_card_verts
  omega

end EdgeConnectedCard

/-! ### Mobile agent algorithms, configurations, and executions (Section 2.2) -/

/-- Finite binary string in `{0, 1}*`. -/
abbrev BitString : Type := List Bool

/-- A single-agent mobile algorithm `A = (m, M, M', φ)` operating on anonymous port-numbered graphs.
The initial location `v` is passed when starting an execution `E(G, v, A)`. -/
@[ext]
structure MobileAgentAlg where
  /-- Initial persistent memory bit `m ∈ {0, 1}`. -/
  initMem : Bool
  /-- Initial node storage `M ∈ {0, 1}*` for every node other than the starting location. -/
  initStorage : BitString
  /-- Initial node storage `M' ∈ {0, 1}*` for the starting location of the agent. -/
  initLocStorage : BitString
  /-- Deterministic transition function `φ(Δ_i, p_in, M_i, m) = (p_out, M'_i, m')`.
  Outgoing port `-1` signals termination. -/
  trans : ℕ → ℤ → BitString → Bool → ℤ × BitString × Bool

/-- An algorithm is *oblivious* (0-bit persistent memory) if its initial memory is `false`,
its transition function always returns `false` memory, and its output is independent of the
persistent memory input (Section 2.2, line 181). -/
@[expose] def MobileAgentAlg.IsOblivious (A : MobileAgentAlg) : Prop :=
  A.initMem = false ∧
    ∀ d p s m, (A.trans d p s m).2.2 = false ∧ A.trans d p s m = A.trans d p s false

/-- An algorithm is *valid* if on every valid degree `d > 0` and valid entry port `-1 ≤ p < d`,
its returned outgoing port lies in `[-1, d - 1]`. -/
@[expose] def MobileAgentAlg.IsValid (A : MobileAgentAlg) : Prop :=
  ∀ (d : ℕ) (p : ℤ) (s : BitString) (m : Bool), 0 < d → -1 ≤ p → p < (d : ℤ) →
    -1 ≤ (A.trans d p s m).1 ∧ (A.trans d p s m).1 < (d : ℤ)

/-- An algorithm uses at most `lam` bits of node storage if its initial storage strings have length
at most `lam` and every transition preserves storage length `≤ lam`. -/
@[expose] def MobileAgentAlg.UsesStorageBound (A : MobileAgentAlg) (lam : ℕ) : Prop :=
  A.initStorage.length ≤ lam ∧ A.initLocStorage.length ≤ lam ∧
    ∀ (d : ℕ) (p : ℤ) (s : BitString) (m : Bool), 0 < d → -1 ≤ p → p < (d : ℤ) →
      s.length ≤ lam → (A.trans d p s m).2.1.length ≤ lam

/-- An algorithm does not depend on the initial entry port number if its round-0 transition at the
initial location storage `M'` and initial memory `m` is independent of the entry port (line 204). -/
@[expose] def MobileAgentAlg.IndepOfInitPort (A : MobileAgentAlg) : Prop :=
  ∀ (d : ℕ) (p₁ p₂ : ℤ), 0 < d → -1 ≤ p₁ → p₁ < (d : ℤ) → -1 ≤ p₂ → p₂ < (d : ℤ) →
    A.trans d p₁ A.initLocStorage A.initMem = A.trans d p₂ A.initLocStorage A.initMem

/-- System configuration `C = ((M_i)_{i ∈ V}, m, p, l)` (Definition 1). -/
@[ext]
structure Config (V : Type*) where
  /-- Storage string `M_i ∈ {0, 1}*` at each node `i`. -/
  storage : V → BitString
  /-- Persistent memory bit `m ∈ {0, 1}` of the agent. -/
  mem : Bool
  /-- Entry port number `p ∈ ℤ_{≥ -1}` of the agent. -/
  entryPort : ℤ
  /-- Current node location `l ∈ V` of the agent. -/
  loc : V

/-- A configuration is *valid* in `G` if its entry port lies in `[-1, Δ_l - 1]` (Definition 1). -/
@[expose] def Config.IsValid {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (C : Config V) :
    Prop :=
  -1 ≤ C.entryPort ∧ C.entryPort < (G.degree C.loc : ℤ)

/-- Initial configuration of algorithm `A` starting at vertex `v` with initial entry port `p₀`. -/
@[expose] def initConfig {V : Type*} [DecidableEq V] (A : MobileAgentAlg) (v : V) (p₀ : ℤ) :
    Config V where
  storage := fun u ↦ if u = v then A.initLocStorage else A.initStorage
  mem := A.initMem
  entryPort := p₀
  loc := v

@[simp]
theorem initConfig_storage_self {V : Type*} [DecidableEq V] (A : MobileAgentAlg) (v : V) (p₀ : ℤ) :
    (initConfig A v p₀).storage v = A.initLocStorage := by
  simp [initConfig]

@[simp]
theorem initConfig_storage_ne {V : Type*} [DecidableEq V] (A : MobileAgentAlg) {u v : V}
    (h : u ≠ v) (p₀ : ℤ) : (initConfig A v p₀).storage u = A.initStorage := by
  simp [initConfig, h]

@[simp]
theorem initConfig_mem {V : Type*} [DecidableEq V] (A : MobileAgentAlg) (v : V) (p₀ : ℤ) :
    (initConfig A v p₀).mem = A.initMem := rfl

@[simp]
theorem initConfig_entryPort {V : Type*} [DecidableEq V] (A : MobileAgentAlg) (v : V) (p₀ : ℤ) :
    (initConfig A v p₀).entryPort = p₀ := rfl

@[simp]
theorem initConfig_loc {V : Type*} [DecidableEq V] (A : MobileAgentAlg) (v : V) (p₀ : ℤ) :
    (initConfig A v p₀).loc = v := rfl

theorem initConfig_isValid {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (A : MobileAgentAlg) (v : V) {p₀ : ℤ} (hlo : -1 ≤ p₀) (hhi : p₀ < (G.degree v : ℤ)) :
    (initConfig A v p₀).IsValid G :=
  ⟨hlo, hhi⟩

section Execution

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Single-round transition relation `C ⟶_{φ, G} C'` (Definition 2, `def:exec`, together with the
termination convention of line 201: outgoing port `-1` leaves the configuration unchanged). -/
@[expose] def FollowsTransition (N : PortNumbering G) (A : MobileAgentAlg) (C C' : Config V) :
    Prop :=
  let res := A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem
  if 0 ≤ res.1 ∧ res.1 < (G.degree C.loc : ℤ) then
    ∃ h : G.Adj C.loc C'.loc,
      res = ((portOfAdj N h : ℤ), C'.storage C.loc, C'.mem) ∧
      (∀ u, u ≠ C.loc → C'.storage u = C.storage u) ∧
      C'.entryPort = (portOfAdj N h.symm : ℤ)
  else
    C' = C

/-- Deterministic one-round transition function on configurations. -/
@[expose] def stepConfig [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    (C : Config V) : Config V :=
  let d := G.degree C.loc
  let res := A.trans d C.entryPort (C.storage C.loc) C.mem
  if h : 0 ≤ res.1 ∧ res.1 < (d : ℤ) then
    let p : Fin d := ⟨res.1.toNat, by omega⟩
    { storage := Function.update C.storage C.loc res.2.1
      mem := res.2.2
      entryPort := (revPort N C.loc p).val
      loc := portTarget N C.loc p }
  else
    C

/-- Semantic move branch of `stepConfig` when the outgoing port is valid (`0 ≤ p < d`). -/
theorem stepConfig_of_move [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    (C : Config V) (p : Fin (G.degree C.loc))
    (hp : (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1 = (p.val : ℤ)) :
    stepConfig N A C =
      { storage := Function.update C.storage C.loc
          (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).2.1
        mem := (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).2.2
        entryPort := (revPort N C.loc p).val
        loc := portTarget N C.loc p } := by
  unfold stepConfig
  dsimp only
  have hcond : 0 ≤ (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1 ∧
      (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1 < (G.degree C.loc : ℤ) := by
    rw [hp]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.isLt⟩
  split_ifs
  have hp_eq : (⟨(A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1.toNat,
      by omega⟩ : Fin (G.degree C.loc)) = p := Fin.ext (by dsimp; omega)
  apply Config.ext
  · rfl
  · rfl
  · exact congrArg (fun q : Fin (G.degree C.loc) ↦ ((revPort N C.loc q).val : ℤ)) hp_eq
  · exact congrArg (portTarget N C.loc) hp_eq

/-- Semantic halting branch of `stepConfig` when the outgoing port is out of `[0, d)`. -/
theorem stepConfig_of_halt [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    (C : Config V)
    (hhalt : ¬ (0 ≤ (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1 ∧
      (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1 < (G.degree C.loc : ℤ))) :
    stepConfig N A C = C := by
  unfold stepConfig
  dsimp only
  split_ifs
  rfl

/-- The infinite execution `E(G, C₀, A) = (C_t)_{t ≥ 0}` starting from `C₀` (Definition 2). -/
@[expose] def exec [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    (C₀ : Config V) (t : ℕ) : Config V :=
  (stepConfig N A)^[t] C₀

@[simp]
theorem exec_zero [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg) (C₀ : Config V) :
    exec N A C₀ 0 = C₀ := rfl

theorem exec_succ [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg) (C₀ : Config V)
    (t : ℕ) : exec N A C₀ (t + 1) = stepConfig N A (exec N A C₀ t) :=
  Function.iterate_succ_apply' (stepConfig N A) t C₀

theorem exec_add [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg) (C₀ : Config V)
    (s t : ℕ) : exec N A C₀ (s + t) = exec N A (exec N A C₀ s) t := by
  unfold exec
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- `stepConfig` uniquely characterizes the transition relation `FollowsTransition`
(Definition 2). -/
theorem followsTransition_iff_eq_stepConfig [DecidableEq V] (N : PortNumbering G)
    (A : MobileAgentAlg) (C C' : Config V) :
    FollowsTransition N A C C' ↔ C' = stepConfig N A C := by
  unfold FollowsTransition stepConfig
  dsimp only
  split_ifs with h
  · constructor
    · rintro ⟨hadj, hres, hother, hentry⟩
      have hres1 : (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1 =
          ((portOfAdj N hadj).val : ℤ) := congrArg Prod.fst hres
      have hres2 : (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).2.1 =
          C'.storage C.loc := congrArg (fun x ↦ x.2.1) hres
      have hres3 : (A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).2.2 =
          C'.mem := congrArg (fun x ↦ x.2.2) hres
      set p : Fin (G.degree C.loc) :=
        ⟨(A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1.toNat, by omega⟩
      have hp : p = portOfAdj N hadj := by
        ext
        dsimp only [p]
        omega
      have hloc : C'.loc = portTarget N C.loc p := by
        rw [hp, portTarget_portOfAdj]
      apply Config.ext
      · funext u
        by_cases hu : u = C.loc
        · subst hu
          simp only [Function.update_self, hres2]
        · simp only [Function.update_of_ne hu, hother u hu]
      · exact hres3.symm
      · rw [hentry]
        have hrev : (revPort N C.loc p).val = (portOfAdj N hadj.symm).val := by
          have haux : ∀ (w : V) (hw : portTarget N C.loc p = w) (h' : G.Adj w C.loc),
              (revPort N C.loc p).val = (portOfAdj N h').val := by
            intro w hw h'
            subst hw
            rfl
          exact haux C'.loc hloc.symm hadj.symm
        exact congrArg Nat.cast hrev.symm
      · exact hloc
    · rintro rfl
      set p : Fin (G.degree C.loc) :=
        ⟨(A.trans (G.degree C.loc) C.entryPort (C.storage C.loc) C.mem).1.toNat, by omega⟩
      refine ⟨portTarget_adj N C.loc p, ?_, ?_, ?_⟩
      · apply Prod.ext
        · dsimp only
          rw [portOfAdj_portTarget]
          dsimp only [p]
          omega
        · apply Prod.ext
          · simp only [Function.update_self]
          · rfl
      · intro u hu
        simp only [Function.update_of_ne hu]
      · rfl
  · rfl

/-- Every step of `exec` satisfies `FollowsTransition`. -/
theorem exec_followsTransition [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    (C₀ : Config V) (t : ℕ) :
    FollowsTransition N A (exec N A C₀ t) (exec N A C₀ (t + 1)) := by
  rw [followsTransition_iff_eq_stepConfig, exec_succ]

/-- `stepConfig` preserves configuration validity. -/
theorem stepConfig_isValid [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    {C : Config V} (hC : C.IsValid G) : (stepConfig N A C).IsValid G := by
  unfold stepConfig
  dsimp only
  split_ifs with h
  · constructor
    · exact le_trans (by omega : (-1 : ℤ) ≤ 0) (Int.natCast_nonneg _)
    · exact Int.ofNat_lt.mpr (revPort N C.loc ⟨_, by omega⟩).isLt
  · exact hC

/-- Every configuration in an execution from a valid initial configuration is valid. -/
theorem exec_isValid [DecidableEq V] (N : PortNumbering G) (A : MobileAgentAlg)
    {C₀ : Config V} (hC₀ : C₀.IsValid G) (t : ℕ) : (exec N A C₀ t).IsValid G := by
  induction t with
  | zero => exact hC₀
  | succ t ih =>
    rw [exec_succ]
    exact stepConfig_isValid N A ih

/-- If `A` does not depend on the initial entry port, then executions from any two valid initial
entry ports agree from round `1` onward. -/
theorem exec_eq_of_indepOfInitPort [DecidableEq V] (N : PortNumbering G) {A : MobileAgentAlg}
    (hind : A.IndepOfInitPort) (v : V) (hd : 0 < G.degree v) {p₁ p₂ : ℤ}
    (hp₁ : -1 ≤ p₁ ∧ p₁ < (G.degree v : ℤ)) (hp₂ : -1 ≤ p₂ ∧ p₂ < (G.degree v : ℤ))
    (hnonterm : 0 ≤ (A.trans (G.degree v) p₁ A.initLocStorage A.initMem).1 ∧
      (A.trans (G.degree v) p₁ A.initLocStorage A.initMem).1 < (G.degree v : ℤ))
    {t : ℕ} (ht : 1 ≤ t) :
    exec N A (initConfig A v p₁) t = exec N A (initConfig A v p₂) t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 1 + k := ⟨t - 1, by omega⟩
  rw [exec_add, exec_add]
  congr 1
  simp only [exec_succ, exec_zero]
  have htr : A.trans (G.degree v) p₁ A.initLocStorage A.initMem =
      A.trans (G.degree v) p₂ A.initLocStorage A.initMem :=
    hind (G.degree v) p₁ p₂ hd hp₁.1 hp₁.2 hp₂.1 hp₂.2
  symm
  rw [← followsTransition_iff_eq_stepConfig]
  have h2 := (followsTransition_iff_eq_stepConfig N A (initConfig A v p₂)
    (stepConfig N A (initConfig A v p₂))).mpr rfl
  dsimp only [FollowsTransition, initConfig] at h2 ⊢
  simp only [↓reduceIte] at h2 ⊢
  rw [htr] at hnonterm ⊢
  simp only [hnonterm, and_self, ↓reduceIte] at h2 ⊢
  exact h2

end Execution

/-! ### Simulation definitions (Section 2.3, Definitions 3–5) -/

/-- Interpretation map pair `γ = (γ_M, γ_A)` translating simulator node storage into simulated node
storage and simulated agent state `(m*, p*)` (Definition 3, `def:gamma`). -/
@[ext]
structure GammaMap where
  /-- Maps simulator node storage to simulated node storage. -/
  gammaM : BitString → BitString
  /-- Maps simulator storage at the agent's current node to `(mem*, entryPort*)`. -/
  gammaA : BitString → Bool × ℤ

/-- The `γ`-configuration `γ(C)` associated with configuration `C` (Definition 3, `def:gamma`). -/
@[expose] def GammaMap.apply {V : Type*} (γ : GammaMap) (C : Config V) : Config V where
  storage := fun u ↦ γ.gammaM (C.storage u)
  mem := (γ.gammaA (C.storage C.loc)).1
  entryPort := (γ.gammaA (C.storage C.loc)).2
  loc := C.loc

@[simp]
theorem GammaMap.apply_storage {V : Type*} (γ : GammaMap) (C : Config V) (u : V) :
    (γ.apply C).storage u = γ.gammaM (C.storage u) := rfl

@[simp]
theorem GammaMap.apply_mem {V : Type*} (γ : GammaMap) (C : Config V) :
    (γ.apply C).mem = (γ.gammaA (C.storage C.loc)).1 := rfl

@[simp]
theorem GammaMap.apply_entryPort {V : Type*} (γ : GammaMap) (C : Config V) :
    (γ.apply C).entryPort = (γ.gammaA (C.storage C.loc)).2 := rfl

@[simp]
theorem GammaMap.apply_loc {V : Type*} (γ : GammaMap) (C : Config V) :
    (γ.apply C).loc = C.loc := rfl

section SimulationDefs

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Algorithm `A` simulates `Astar` on `(G, N)` with per-round overhead at most `bound`
(Definitions 4–5, `def:simulation`): there exists `γ` such that for every initial vertex `v` and
every valid initial entry port `p₀`, there is a strictly increasing schedule `T` with `T 0 = 0`,
`γ(C_{T(t)}) = C*_t`, and `T (t + 1) - T t ≤ bound` for all `t`. -/
@[expose] def SimulatesWithBound (N : PortNumbering G) (A Astar : MobileAgentAlg) (bound : ℕ) :
    Prop :=
  ∃ γ : GammaMap, ∀ (v : V) (p₀ : ℤ), -1 ≤ p₀ → p₀ < (G.degree v : ℤ) →
    ∃ T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧
      (∀ t, γ.apply (exec N A (initConfig A v p₀) (T t)) =
        exec N Astar (initConfig Astar v 0) t) ∧
      (∀ t, T (t + 1) - T t ≤ bound)

/-- Algorithm `A` simulates `Astar` on `(G, N)` (Definition 4, `def:simulation`, existential
schedule formulation). -/
@[expose] def Simulates (N : PortNumbering G) (A Astar : MobileAgentAlg) : Prop :=
  ∃ γ : GammaMap, ∀ (v : V) (p₀ : ℤ), -1 ≤ p₀ → p₀ < (G.degree v : ℤ) →
    ∃ T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧
      ∀ t, γ.apply (exec N A (initConfig A v p₀) (T t)) =
        exec N Astar (initConfig Astar v 0) t

/-- Literal `∃! T` reading of Definition 4 (`def:simulation`, line 230), recorded to formalize the
finite-state pigeonhole counterexample in `MainTheorem.lean` (see `README.md`). -/
@[expose] def SimulatesLiteralUnique (N : PortNumbering G) (A Astar : MobileAgentAlg) : Prop :=
  ∃ γ : GammaMap, ∀ (v : V) (p₀ : ℤ), -1 ≤ p₀ → p₀ < (G.degree v : ℤ) →
    ∃! T : ℕ → ℕ, StrictMono T ∧ T 0 = 0 ∧
      ∀ t, γ.apply (exec N A (initConfig A v p₀) (T t)) =
        exec N Astar (initConfig Astar v 0) t

theorem SimulatesWithBound.toSimulates {N : PortNumbering G} {A Astar : MobileAgentAlg}
    {bound : ℕ} (h : SimulatesWithBound N A Astar bound) : Simulates N A Astar := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, fun v p₀ hlo hhi ↦
    let ⟨T, hmono, h0, hsim, _⟩ := hγ v p₀ hlo hhi
    ⟨T, hmono, h0, hsim⟩⟩

end SimulationDefs

/-! ### Self-delimiting bitstring encoding of `SimStorage` (Table 1) -/

/-- Self-delimiting binary encoding of a natural number using 2 bits per binary digit plus a
terminating `false` bit. Has length `≤ 2 * Nat.log 2 n + 3`. -/
@[expose] def encodeNat : ℕ → BitString
  | 0 => [false]
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    true :: decide ((n + 1) % 2 = 1) :: encodeNat ((n + 1) / 2)

/-- Prefix decoder inverse to `encodeNat`. -/
@[expose] def decodeNat : BitString → ℕ × BitString
  | false :: rest => (0, rest)
  | true :: b :: rest =>
    let r := decodeNat rest
    (2 * r.1 + if b then 1 else 0, r.2)
  | rest => (0, rest)

/-- `decodeNat` recovers `n` and the trailing suffix `rest` from `encodeNat n ++ rest`. -/
theorem decodeNat_encodeNat_append (n : ℕ) (rest : BitString) :
    decodeNat (encodeNat n ++ rest) = (n, rest) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [encodeNat, decodeNat]
    | succ m =>
      rw [encodeNat]
      simp only [List.cons_append, decodeNat]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih ((m + 1) / 2) hlt]
      ext
      · dsimp only
        by_cases hmod : (m + 1) % 2 = 1 <;> simp [hmod] <;> omega
      · rfl

/-- Bit-length bound `(encodeNat n).length ≤ 2 * Nat.log 2 n + 3`. -/
theorem length_encodeNat_le (n : ℕ) : (encodeNat n).length ≤ 2 * Nat.log 2 n + 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [encodeNat]
    | succ m =>
      rw [encodeNat]
      simp only [List.length_cons]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      by_cases hm : m + 1 < 2
      · have hm0 : m = 0 := by omega
        subst hm0
        simp [encodeNat]
      · have hge2 : 2 ≤ m + 1 := by omega
        have hih := ih ((m + 1) / 2) hlt
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) hge2
        omega

/-- Self-delimiting encoding of an integer `z ≥ -1` via shifting to `(z + 1).toNat`. -/
@[expose] def encodeInt (z : ℤ) : BitString :=
  encodeNat (z + 1).toNat

/-- Prefix decoder inverse to `encodeInt`. -/
@[expose] def decodeInt (bs : BitString) : ℤ × BitString :=
  let r := decodeNat bs
  ((r.1 : ℤ) - 1, r.2)

theorem decodeInt_encodeInt_append {z : ℤ} (hz : -1 ≤ z) (rest : BitString) :
    decodeInt (encodeInt z ++ rest) = (z, rest) := by
  unfold decodeInt encodeInt
  rw [decodeNat_encodeNat_append]
  ext
  · dsimp only
    omega
  · rfl

theorem length_encodeInt_le {z : ℤ} {B : ℕ} (hhi : z ≤ (B : ℤ)) :
    (encodeInt z).length ≤ 2 * Nat.log 2 (B + 1) + 3 := by
  unfold encodeInt
  refine le_trans (length_encodeNat_le _) ?_
  have hle : (z + 1).toNat ≤ B + 1 := by omega
  have hlog : Nat.log 2 (z + 1).toNat ≤ Nat.log 2 (B + 1) := Nat.log_mono_right hle
  omega

/-- Encodes a 3-state `Fin 3` value in 2 bits. -/
@[expose] def encodeFin3 : Fin 3 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, false)

/-- Decodes 2 bits back to `Fin 3`. -/
@[expose] def decodeFin3 : Bool → Bool → Fin 3
  | false, false => 0
  | false, true => 1
  | true, _ => 2

theorem decodeFin3_encodeFin3 (x : Fin 3) :
    decodeFin3 (encodeFin3 x).1 (encodeFin3 x).2 = x := by
  fin_cases x <;> rfl

/-- Structured node storage of the oblivious simulator algorithm `A` (Table 1, `tb:variables`). -/
@[ext]
structure SimStorage where
  /-- Location flag `sloc`: `true` iff the simulated agent `a*` is currently at this node. -/
  sloc : Bool
  /-- Simulated agent persistent memory bit `smem`. -/
  smem : Bool
  /-- Memory transfer completion flag `smemupd`. -/
  smemupd : Bool
  /-- Subtask / ITC membership flag `sim`. -/
  sim : Bool
  /-- Three-state DFS status `dfsstat ∈ {0, 1, 2}`. -/
  dfsstat : Fin 3
  /-- Simulated agent entry port `spin`. -/
  spin : ℤ
  /-- Simulated agent outgoing port `spout`. -/
  spout : ℤ
  /-- DFS tree parent / ITC predecessor port `par`. -/
  par : ℤ
  /-- DFS child probe counter / ITC successor port `cld`. -/
  cld : ℤ
  /-- Latest entry port in DFS `lastin`. -/
  lastin : ℤ
  /-- Latest outgoing port in DFS `lastout`. -/
  lastout : ℤ
  /-- Simulated node storage `svars ∈ {0, 1}*`. -/
  svars : BitString

/-- All integer fields of `SimStorage` lie in `[-1, ∞)`. -/
@[expose] def SimStorage.NonNegShift (st : SimStorage) : Prop :=
  -1 ≤ st.spin ∧ -1 ≤ st.spout ∧ -1 ≤ st.par ∧ -1 ≤ st.cld ∧ -1 ≤ st.lastin ∧ -1 ≤ st.lastout

/-- All integer fields of `SimStorage` lie in `[-1, B]`. -/
@[expose] def SimStorage.InRange (st : SimStorage) (B : ℕ) : Prop :=
  (-1 ≤ st.spin ∧ st.spin ≤ (B : ℤ)) ∧
  (-1 ≤ st.spout ∧ st.spout ≤ (B : ℤ)) ∧
  (-1 ≤ st.par ∧ st.par ≤ (B : ℤ)) ∧
  (-1 ≤ st.cld ∧ st.cld ≤ (B : ℤ)) ∧
  (-1 ≤ st.lastin ∧ st.lastin ≤ (B : ℤ)) ∧
  (-1 ≤ st.lastout ∧ st.lastout ≤ (B : ℤ))

theorem SimStorage.InRange.nonNegShift {st : SimStorage} {B : ℕ} (h : st.InRange B) :
    st.NonNegShift :=
  ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1⟩

theorem SimStorage.InRange.mono {st : SimStorage} {B₁ B₂ : ℕ} (h : st.InRange B₁)
    (hle : B₁ ≤ B₂) : st.InRange B₂ := by
  rcases h with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩, ⟨h5a, h5b⟩, ⟨h6a, h6b⟩⟩
  refine ⟨⟨h1a, ?_⟩, ⟨h2a, ?_⟩, ⟨h3a, ?_⟩, ⟨h4a, ?_⟩, ⟨h5a, ?_⟩, ⟨h6a, ?_⟩⟩ <;> omega

/-- Constructor for `SimStorage.InRange` from explicit bounds on all six integer fields. -/
theorem SimStorage.inRange_of_bounds {st : SimStorage} {B : ℕ}
    (hspin : -1 ≤ st.spin ∧ st.spin ≤ (B : ℤ))
    (hspout : -1 ≤ st.spout ∧ st.spout ≤ (B : ℤ))
    (hpar : -1 ≤ st.par ∧ st.par ≤ (B : ℤ))
    (hcld : -1 ≤ st.cld ∧ st.cld ≤ (B : ℤ))
    (hlastin : -1 ≤ st.lastin ∧ st.lastin ≤ (B : ℤ))
    (hlastout : -1 ≤ st.lastout ∧ st.lastout ≤ (B : ℤ)) :
    st.InRange B :=
  ⟨hspin, hspout, hpar, hcld, hlastin, hlastout⟩

/-- Prefix-free encoding of `SimStorage` into `{0, 1}*` (independent of `G`, `Δ`, and `λ*`). -/
@[expose] def encodeStorage (st : SimStorage) : BitString :=
  let df := encodeFin3 st.dfsstat
  st.sloc :: st.smem :: st.smemupd :: st.sim :: df.1 :: df.2 ::
    (encodeInt st.spin ++ encodeInt st.spout ++ encodeInt st.par ++
     encodeInt st.cld ++ encodeInt st.lastin ++ encodeInt st.lastout ++ st.svars)

/-- Decoder inverse to `encodeStorage`. -/
@[expose] def decodeStorage : BitString → SimStorage
  | sloc :: smem :: smemupd :: sim :: d1 :: d2 :: rest =>
    let r1 := decodeInt rest
    let r2 := decodeInt r1.2
    let r3 := decodeInt r2.2
    let r4 := decodeInt r3.2
    let r5 := decodeInt r4.2
    let r6 := decodeInt r5.2
    { sloc := sloc
      smem := smem
      smemupd := smemupd
      sim := sim
      dfsstat := decodeFin3 d1 d2
      spin := r1.1
      spout := r2.1
      par := r3.1
      cld := r4.1
      lastin := r5.1
      lastout := r6.1
      svars := r6.2 }
  | _ =>
    { sloc := false, smem := false, smemupd := false, sim := false, dfsstat := 0,
      spin := 0, spout := 0, par := 0, cld := 0, lastin := 0, lastout := 0, svars := [] }

/-- `decodeStorage` is a left inverse to `encodeStorage` on all valid-range `SimStorage` values. -/
theorem decodeStorage_encodeStorage {st : SimStorage} (h : st.NonNegShift) :
    decodeStorage (encodeStorage st) = st := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold encodeStorage decodeStorage
  simp only [List.append_assoc, decodeInt_encodeInt_append h1, decodeInt_encodeInt_append h2,
    decodeInt_encodeInt_append h3, decodeInt_encodeInt_append h4, decodeInt_encodeInt_append h5,
    decodeInt_encodeInt_append h6, decodeFin3_encodeFin3]

/-- Exact bit-length bound for `encodeStorage` in terms of `Nat.log 2 (B + 1)`. -/
theorem length_encodeStorage_le {st : SimStorage} {B : ℕ} (h : st.InRange B) :
    (encodeStorage st).length ≤ st.svars.length + 24 + 12 * Nat.log 2 (B + 1) := by
  rcases h with ⟨⟨_, h1b⟩, ⟨_, h2b⟩, ⟨_, h3b⟩, ⟨_, h4b⟩, ⟨_, h5b⟩, ⟨_, h6b⟩⟩
  unfold encodeStorage
  simp only [List.length_cons, List.length_append]
  have l1 := length_encodeInt_le h1b
  have l2 := length_encodeInt_le h2b
  have l3 := length_encodeInt_le h3b
  have l4 := length_encodeInt_le h4b
  have l5 := length_encodeInt_le h5b
  have l6 := length_encodeInt_le h6b
  omega

/-- Simplified `λ* + O(log B)` bit-length bound for `B ≥ 2`. -/
theorem length_encodeStorage_le_log {st : SimStorage} {B : ℕ} (hB : 2 ≤ B) (h : st.InRange B) :
    (encodeStorage st).length ≤ st.svars.length + 48 * Nat.log 2 B := by
  have h1 := length_encodeStorage_le h
  have hlog1 : 1 ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by decide) (by simpa using hB)
  have hlog2 : Nat.log 2 (B + 1) ≤ Nat.log 2 B + 1 := by
    have hlt : B + 1 < 2 ^ (Nat.log 2 B + 2) := by
      have hpow : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by decide) B
      have hpos : 1 ≤ 2 ^ (Nat.log 2 B + 1) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    have hlt2 := Nat.log_lt_of_lt_pow (by omega : B + 1 ≠ 0) hlt
    omega
  omega

/-! ### The Five Subroutines and Simulator Algorithm `A` (Algorithms 1–5) -/

/-- Local Computation Phase (`LocalComp()`, Algorithm 1 line 14). -/
@[expose] def localCompStorage (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) : SimStorage :=
  let res := Astar.trans d st.spin st.svars st.smem
  { st with spout := res.1, svars := res.2.1, smem := res.2.2 }

@[simp] theorem localCompStorage_sloc (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).sloc = st.sloc := rfl
@[simp] theorem localCompStorage_smem (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).smem = (Astar.trans d st.spin st.svars st.smem).2.2 := rfl
@[simp] theorem localCompStorage_smemupd (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).smemupd = st.smemupd := rfl
@[simp] theorem localCompStorage_sim (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).sim = st.sim := rfl
@[simp] theorem localCompStorage_dfsstat (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).dfsstat = st.dfsstat := rfl
@[simp] theorem localCompStorage_spin (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).spin = st.spin := rfl
@[simp] theorem localCompStorage_spout (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).spout = (Astar.trans d st.spin st.svars st.smem).1 := rfl
@[simp] theorem localCompStorage_par (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).par = st.par := rfl
@[simp] theorem localCompStorage_cld (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).cld = st.cld := rfl
@[simp] theorem localCompStorage_lastin (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).lastin = st.lastin := rfl
@[simp] theorem localCompStorage_lastout (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).lastout = st.lastout := rfl
@[simp] theorem localCompStorage_svars (Astar : MobileAgentAlg) (d : ℕ) (st : SimStorage) :
    (localCompStorage Astar d st).svars = (Astar.trans d st.spin st.svars st.smem).2.1 := rfl

/-- DFS Phase (`DFS()`, Algorithm 2, `alg:dfs`). -/
@[expose] def dfsStep (d : ℕ) (pIn : ℤ) (st : SimStorage) : ℤ × SimStorage :=
  let st1 := { st with lastin := pIn }
  if st1.sloc then
    let st2 := { st1 with dfsstat := 1, cld := st1.spout, lastout := st1.spout }
    (st2.lastout, st2)
  else if st1.dfsstat = 0 then
    let st2 := { st1 with dfsstat := 1, par := pIn }
    let nextP : ℤ := if st2.par = 0 then 1 else 0
    let st3 := { st2 with cld := nextP, lastout := nextP }
    (st3.lastout, st3)
  else if st1.dfsstat = 1 ∧ pIn = st1.cld then
    let nextCld : ℤ := if st1.par = pIn + 1 then pIn + 2 else pIn + 1
    let st2 := { st1 with cld := nextCld }
    if st2.cld < (d : ℤ) then
      let st3 := { st2 with lastout := st2.cld }
      (st3.lastout, st3)
    else
      let st3 := { st2 with lastout := st2.par, dfsstat := 2 }
      (st3.lastout, st3)
  else
    let st2 := { st1 with lastout := pIn }
    (st2.lastout, st2)

/-- Clean-up Phase (`CleanUp()`, Algorithm 3, `alg:cleanup`). -/
@[expose] def cleanUpStep (d : ℕ) (pIn : ℤ) (st : SimStorage) : ℤ × SimStorage :=
  if !st.sim then
    if st.dfsstat = 1 ∧ st.sloc then
      let st1 := { st with par := pIn, dfsstat := 0, sim := true }
      (st1.cld, st1)
    else
      let nextCld : ℤ := if st.par = 0 then 1 else 0
      let st1 := { st with sim := true, cld := nextCld }
      let st2 :=
        if st1.dfsstat = 1 ∧ st1.lastin = pIn ∧ st1.lastout = st1.cld then
          { st1 with dfsstat := 0 }
        else
          st1
      (st2.cld, st2)
  else if pIn = st.cld then
    let nextCld : ℤ := if st.par = pIn + 1 then st.cld + 2 else st.cld + 1
    let st1 := { st with cld := nextCld }
    if st1.dfsstat = 1 then
      let st2 :=
        if st1.lastin = pIn ∧ st1.lastout = st1.cld then
          { st1 with dfsstat := 0 }
        else
          st1
      (st2.cld, st2)
    else if st1.cld < (d : ℤ) then
      (st1.cld, st1)
    else
      let st2 :=
        if st1.lastin = pIn ∧ st1.lastout = st1.par then
          { st1 with dfsstat := 0, sim := false }
        else
          st1
      (st2.par, st2)
  else
    let st1 :=
      if st.lastin = pIn ∧ st.lastout = pIn then
        if st.dfsstat = 1 then
          { st with dfsstat := 0 }
        else
          { st with dfsstat := 0, sim := false }
      else
        st
    (pIn, st1)

/-- Memory Transfer Phase (`TransMem()`, Algorithm 4, `alg:transmem`). -/
@[expose] def transMemStep (pIn : ℤ) (st : SimStorage) : ℤ × SimStorage :=
  if st.sloc then
    let st1 := { st with smemupd := true }
    if !st1.smem then
      (st1.cld, st1)
    else
      (st1.par, st1)
  else
    let st1 := { st with smemupd := true }
    if pIn = st1.par then
      ({ st1 with smem := false }.cld, { st1 with smem := false })
    else
      ({ st1 with smem := true }.par, { st1 with smem := true })

/-- Move-and-Reset Phase (`MoveReset()`, Algorithm 5, `alg:movereset`). -/
@[expose] def moveResetStep (pIn : ℤ) (st : SimStorage) : ℤ × SimStorage :=
  if st.sloc then
    let st1 := { st with sloc := false }
    (st1.spout, st1)
  else if pIn = st.par then
    let st1 := { st with sloc := true, spin := pIn, sim := false, smemupd := false }
    (st1.par, st1)
  else
    let st1 := { st with sim := false, smemupd := false }
    (st1.par, st1)

/-- Main transition routine dispatching across all five phases (Algorithm 1, `alg:main`). -/
@[expose] def mainStep (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ) (st : SimStorage) :
    ℤ × SimStorage :=
  if st.smemupd then
    moveResetStep pIn st
  else if 0 < st.dfsstat.val then
    if st.sim ∨ pIn = st.par ∨ st.sloc then
      cleanUpStep d pIn st
    else
      dfsStep d pIn st
  else if st.sim then
    transMemStep pIn st
  else
    let st1 := if st.sloc then localCompStorage Astar d st else st
    dfsStep d pIn st1

/-! #### Semantic branch-dispatch lemmas for Algorithms 1–5 -/

theorem mainStep_of_smemupd (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (h : st.smemupd = true) : mainStep Astar d pIn st = moveResetStep pIn st := by
  unfold mainStep; simp [h]

theorem mainStep_of_dfsstat_pos_cleanUp (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ)
    {st : SimStorage} (hupd : st.smemupd = false) (hdf : 0 < st.dfsstat.val)
    (hcond : st.sim = true ∨ pIn = st.par ∨ st.sloc = true) :
    mainStep Astar d pIn st = cleanUpStep d pIn st := by
  unfold mainStep; simp [hupd, hdf, hcond]

theorem mainStep_of_dfsstat_pos_dfs (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ)
    {st : SimStorage} (hupd : st.smemupd = false) (hdf : 0 < st.dfsstat.val)
    (hsim : st.sim = false) (hpar : pIn ≠ st.par) (hsloc : st.sloc = false) :
    mainStep Astar d pIn st = dfsStep d pIn st := by
  unfold mainStep; simp [hupd, hdf, hsim, hpar, hsloc]

theorem mainStep_of_dfsstat_zero_sim (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ)
    {st : SimStorage} (hupd : st.smemupd = false) (hdf : st.dfsstat = 0)
    (hsim : st.sim = true) :
    mainStep Astar d pIn st = transMemStep pIn st := by
  unfold mainStep; simp [hupd, hdf, hsim]

theorem mainStep_of_dfsstat_zero_sloc (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ)
    {st : SimStorage} (hupd : st.smemupd = false) (hdf : st.dfsstat = 0)
    (hsim : st.sim = false) (hsloc : st.sloc = true) :
    mainStep Astar d pIn st = dfsStep d pIn (localCompStorage Astar d st) := by
  unfold mainStep; simp [hupd, hdf, hsim, hsloc]

theorem mainStep_of_dfsstat_zero_not_sloc (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ)
    {st : SimStorage} (hupd : st.smemupd = false) (hdf : st.dfsstat = 0)
    (hsim : st.sim = false) (hsloc : st.sloc = false) :
    mainStep Astar d pIn st = dfsStep d pIn st := by
  unfold mainStep; simp [hupd, hdf, hsim, hsloc]

theorem dfsStep_of_sloc (d : ℕ) (pIn : ℤ) {st : SimStorage} (hsloc : st.sloc = true) :
    dfsStep d pIn st =
      (st.spout,
        { st with lastin := pIn, dfsstat := 1, cld := st.spout, lastout := st.spout }) := by
  unfold dfsStep; simp [hsloc]

theorem dfsStep_of_dfsstat_zero (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hdf : st.dfsstat = 0) :
    let nextP : ℤ := if pIn = 0 then 1 else 0
    dfsStep d pIn st =
      (nextP,
        { st with lastin := pIn, dfsstat := 1, par := pIn, cld := nextP, lastout := nextP }) := by
  unfold dfsStep; simp [hsloc, hdf]

theorem dfsStep_of_dfsstat_one_cld_lt (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hdf : st.dfsstat = 1) (hcld : pIn = st.cld)
    (hlt : (if st.par = pIn + 1 then pIn + 2 else pIn + 1) < (d : ℤ)) :
    let nextCld : ℤ := if st.par = pIn + 1 then pIn + 2 else pIn + 1
    dfsStep d pIn st =
      (nextCld, { st with lastin := pIn, cld := nextCld, lastout := nextCld }) := by
  subst hcld; unfold dfsStep; simp [hsloc, hdf, hlt]

theorem dfsStep_of_dfsstat_one_cld_ge (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hdf : st.dfsstat = 1) (hcld : pIn = st.cld)
    (hge : ¬ (if st.par = pIn + 1 then pIn + 2 else pIn + 1) < (d : ℤ)) :
    let nextCld : ℤ := if st.par = pIn + 1 then pIn + 2 else pIn + 1
    dfsStep d pIn st =
      (st.par, { st with lastin := pIn, cld := nextCld, lastout := st.par, dfsstat := 2 }) := by
  subst hcld; unfold dfsStep; simp [hsloc, hdf, hge]

theorem dfsStep_of_backtrack (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (h0 : st.dfsstat ≠ 0) (h1 : ¬ (st.dfsstat = 1 ∧ pIn = st.cld)) :
    dfsStep d pIn st = (pIn, { st with lastin := pIn, lastout := pIn }) := by
  unfold dfsStep; simp [hsloc, h0, h1]

theorem cleanUpStep_of_not_sim_sloc (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsim : st.sim = false) (hdf : st.dfsstat = 1) (hsloc : st.sloc = true) :
    cleanUpStep d pIn st =
      (st.cld, { st with par := pIn, dfsstat := 0, sim := true }) := by
  unfold cleanUpStep; simp [hsim, hdf, hsloc]

theorem cleanUpStep_of_not_sim_other (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsim : st.sim = false) (hcond : ¬ (st.dfsstat = 1 ∧ st.sloc = true)) :
    let nextCld : ℤ := if st.par = 0 then 1 else 0
    let st1 := { st with sim := true, cld := nextCld }
    cleanUpStep d pIn st =
      (nextCld, if st.dfsstat = 1 ∧ st.lastin = pIn ∧ st.lastout = nextCld then
        { st1 with dfsstat := 0 } else st1) := by
  unfold cleanUpStep
  dsimp only
  simp only [hsim, Bool.not_false, ↓reduceIte, hcond]
  split_ifs <;> rfl

theorem cleanUpStep_of_sim_cld_one (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsim : st.sim = true) (hcld : pIn = st.cld) (hdf : st.dfsstat = 1) :
    let nextCld : ℤ := if st.par = pIn + 1 then st.cld + 2 else st.cld + 1
    let st1 := { st with cld := nextCld }
    cleanUpStep d pIn st =
      (nextCld, if st.lastin = pIn ∧ st.lastout = nextCld then
        { st1 with dfsstat := 0 } else st1) := by
  unfold cleanUpStep
  dsimp only
  simp only [hsim, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcld, hdf]
  split_ifs <;> rfl

theorem cleanUpStep_of_sim_cld_not_one_lt (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsim : st.sim = true) (hcld : pIn = st.cld) (hdf : st.dfsstat ≠ 1)
    (hlt : (if st.par = pIn + 1 then st.cld + 2 else st.cld + 1) < (d : ℤ)) :
    let nextCld : ℤ := if st.par = pIn + 1 then st.cld + 2 else st.cld + 1
    cleanUpStep d pIn st = (nextCld, { st with cld := nextCld }) := by
  subst hcld; unfold cleanUpStep; simp [hsim, hdf, hlt]

theorem cleanUpStep_of_sim_cld_not_one_ge (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsim : st.sim = true) (hcld : pIn = st.cld) (hdf : st.dfsstat ≠ 1)
    (hge : ¬ (if st.par = pIn + 1 then st.cld + 2 else st.cld + 1) < (d : ℤ)) :
    let nextCld : ℤ := if st.par = pIn + 1 then st.cld + 2 else st.cld + 1
    let st1 := { st with cld := nextCld }
    cleanUpStep d pIn st =
      (st.par, if st.lastin = pIn ∧ st.lastout = st.par then
        { st1 with dfsstat := 0, sim := false } else st1) := by
  subst hcld
  unfold cleanUpStep
  dsimp only
  simp only [hsim, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdf, hge]
  split_ifs <;> rfl

theorem cleanUpStep_of_sim_ne_cld (d : ℕ) (pIn : ℤ) {st : SimStorage}
    (hsim : st.sim = true) (hcld : pIn ≠ st.cld) :
    cleanUpStep d pIn st =
      (pIn, if st.lastin = pIn ∧ st.lastout = pIn then
        if st.dfsstat = 1 then { st with dfsstat := 0 }
        else { st with dfsstat := 0, sim := false }
      else st) := by
  unfold cleanUpStep; simp [hsim, hcld]

theorem transMemStep_of_sloc_false (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = true) (hmem : st.smem = false) :
    transMemStep pIn st = (st.cld, { st with smemupd := true }) := by
  unfold transMemStep; simp [hsloc, hmem]

theorem transMemStep_of_sloc_true (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = true) (hmem : st.smem = true) :
    transMemStep pIn st = (st.par, { st with smemupd := true }) := by
  unfold transMemStep; simp [hsloc, hmem]

theorem transMemStep_of_not_sloc_par (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hpar : pIn = st.par) :
    transMemStep pIn st = (st.cld, { st with smemupd := true, smem := false }) := by
  unfold transMemStep; simp [hsloc, hpar]

theorem transMemStep_of_not_sloc_ne_par (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hpar : pIn ≠ st.par) :
    transMemStep pIn st = (st.par, { st with smemupd := true, smem := true }) := by
  unfold transMemStep; simp [hsloc, hpar]

theorem moveResetStep_of_sloc (pIn : ℤ) {st : SimStorage} (hsloc : st.sloc = true) :
    moveResetStep pIn st = (st.spout, { st with sloc := false }) := by
  unfold moveResetStep; simp [hsloc]

theorem moveResetStep_of_not_sloc_par (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hpar : pIn = st.par) :
    moveResetStep pIn st =
      (st.par, { st with sloc := true, spin := pIn, sim := false, smemupd := false }) := by
  unfold moveResetStep; simp [hsloc, hpar]

theorem moveResetStep_of_not_sloc_ne_par (pIn : ℤ) {st : SimStorage}
    (hsloc : st.sloc = false) (hpar : pIn ≠ st.par) :
    moveResetStep pIn st = (st.par, { st with sim := false, smemupd := false }) := by
  unfold moveResetStep; simp [hsloc, hpar]

/-- Initial structured storage for non-starting nodes `u ≠ v` (Table 1). -/
@[expose] def simInitStorage (Astar : MobileAgentAlg) : SimStorage where
  sloc := false
  smem := false
  smemupd := false
  sim := false
  dfsstat := 0
  spin := 0
  spout := 0
  par := 0
  cld := 0
  lastin := 0
  lastout := 0
  svars := Astar.initStorage

/-- Initial structured storage for the starting node `v` (Table 1). -/
@[expose] def simInitLocStorage (Astar : MobileAgentAlg) : SimStorage where
  sloc := true
  smem := Astar.initMem
  smemupd := false
  sim := false
  dfsstat := 0
  spin := 0
  spout := 0
  par := 0
  cld := 0
  lastin := 0
  lastout := 0
  svars := Astar.initLocStorage

theorem simInitStorage_inRange (Astar : MobileAgentAlg) (B : ℕ) :
    (simInitStorage Astar).InRange B := by
  dsimp [simInitStorage, SimStorage.InRange]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem simInitLocStorage_inRange (Astar : MobileAgentAlg) (B : ℕ) :
    (simInitLocStorage Astar).InRange B := by
  dsimp [simInitLocStorage, SimStorage.InRange]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The oblivious simulator algorithm `A` constructed from a 1-bit algorithm `A*`
(Section 3, Algorithms 1–5). -/
@[expose] def simAlg (Astar : MobileAgentAlg) : MobileAgentAlg where
  initMem := false
  initStorage := encodeStorage (simInitStorage Astar)
  initLocStorage := encodeStorage (simInitLocStorage Astar)
  trans := fun d pIn bs _ ↦
    let res := mainStep Astar d pIn (decodeStorage bs)
    (res.1, encodeStorage res.2, false)

@[simp] theorem simAlg_initMem (Astar : MobileAgentAlg) : (simAlg Astar).initMem = false := rfl
@[simp] theorem simAlg_initStorage (Astar : MobileAgentAlg) :
    (simAlg Astar).initStorage = encodeStorage (simInitStorage Astar) := rfl
@[simp] theorem simAlg_initLocStorage (Astar : MobileAgentAlg) :
    (simAlg Astar).initLocStorage = encodeStorage (simInitLocStorage Astar) := rfl
@[simp] theorem simAlg_trans (Astar : MobileAgentAlg) (d : ℕ) (pIn : ℤ) (bs : BitString)
    (m : Bool) :
    (simAlg Astar).trans d pIn bs m =
      let res := mainStep Astar d pIn (decodeStorage bs)
      (res.1, encodeStorage res.2, false) := rfl

/-- The simulator algorithm `simAlg Astar` is oblivious (uses 0-bit persistent memory). -/
theorem simAlg_isOblivious (Astar : MobileAgentAlg) : (simAlg Astar).IsOblivious :=
  ⟨rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Canonical interpretation map `γ = (γ_M, γ_A)` of Section 3.1 (line 301):
`γ_M(M_i) = svars_i` and `γ_A(M_i) = (smem_i, spin_i)`. -/
@[expose] def simGamma : GammaMap where
  gammaM := fun bs ↦ (decodeStorage bs).svars
  gammaA := fun bs ↦ ((decodeStorage bs).smem, (decodeStorage bs).spin)

@[simp] theorem simGamma_gammaM (bs : BitString) :
    simGamma.gammaM bs = (decodeStorage bs).svars := rfl

@[simp] theorem simGamma_gammaA (bs : BitString) :
    simGamma.gammaA bs = ((decodeStorage bs).smem, (decodeStorage bs).spin) := rfl

/-- A node storage is *legal* if `(dfsstat, sim, smemupd) = (0, 0, 0)` (Section 3.4, line 640). -/
@[expose] def IsLegalStorage (st : SimStorage) : Prop :=
  st.dfsstat = 0 ∧ st.sim = false ∧ st.smemupd = false

/-- A configuration is *legal* if every node is legal, `sloc_l = 1` at the agent's current node
`l`, and `sloc_i = 0` at every other node `i ≠ l` (Section 3.1, line 298). -/
@[expose] def IsLegalConfig {V : Type*} (C : Config V) : Prop :=
  (∀ u, IsLegalStorage (decodeStorage (C.storage u))) ∧
    (decodeStorage (C.storage C.loc)).sloc = true ∧
    (∀ u, u ≠ C.loc → (decodeStorage (C.storage u)).sloc = false)

/-- Every node's bitstring storage is a canonical encoding of a `SimStorage` with integer fields in
`[-1, B]` and simulated storage length `≤ lam`. -/
@[expose] def IsWellEncodedConfig {V : Type*} (C : Config V) (B lam : ℕ) : Prop :=
  ∀ u, ∃ st : SimStorage, C.storage u = encodeStorage st ∧ st.InRange B ∧ st.svars.length ≤ lam

/-- Every node storage bitstring in a well-encoded configuration has length
`≤ lam + 24 + 12 * Nat.log 2 (B + 1)`. -/
theorem storage_length_le_of_wellEncoded {V : Type*} {C : Config V} {B lam : ℕ}
    (h : IsWellEncodedConfig C B lam) (u : V) :
    (C.storage u).length ≤ lam + 24 + 12 * Nat.log 2 (B + 1) := by
  obtain ⟨st, hst, hrange, hlen⟩ := h u
  rw [hst]
  have h1 := length_encodeStorage_le hrange
  omega

/-- Every node storage bitstring in a well-encoded configuration with `B ≥ 2` has length
`≤ lam + 48 * Nat.log 2 B`. -/
theorem storage_length_le_log_of_wellEncoded {V : Type*} {C : Config V} {B lam : ℕ}
    (hB : 2 ≤ B) (h : IsWellEncodedConfig C B lam) (u : V) :
    (C.storage u).length ≤ lam + 48 * Nat.log 2 B := by
  obtain ⟨st, hst, hrange, hlen⟩ := h u
  rw [hst]
  have h1 := length_encodeStorage_le_log hB hrange
  omega

/-- The initial configuration of `simAlg Astar` is legal. -/
theorem initConfig_simAlg_isLegal {V : Type*} [DecidableEq V] (Astar : MobileAgentAlg)
    (v : V) (p₀ : ℤ) : IsLegalConfig (initConfig (simAlg Astar) v p₀) := by
  have h0 := (simInitStorage_inRange Astar 0).nonNegShift
  have h1 := (simInitLocStorage_inRange Astar 0).nonNegShift
  refine ⟨fun u ↦ ?_, ?_, fun u hu ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv
      rw [initConfig_storage_self]
      change IsLegalStorage (decodeStorage (encodeStorage (simInitLocStorage Astar)))
      rw [decodeStorage_encodeStorage h1]
      exact ⟨rfl, rfl, rfl⟩
    · rw [initConfig_storage_ne _ huv]
      change IsLegalStorage (decodeStorage (encodeStorage (simInitStorage Astar)))
      rw [decodeStorage_encodeStorage h0]
      exact ⟨rfl, rfl, rfl⟩
  · change (decodeStorage (if v = v then encodeStorage (simInitLocStorage Astar)
      else encodeStorage (simInitStorage Astar))).sloc = true
    simp only [↓reduceIte]
    rw [decodeStorage_encodeStorage h1]
    rfl
  · dsimp only [initConfig] at hu
    change (decodeStorage (if u = v then encodeStorage (simInitLocStorage Astar)
      else encodeStorage (simInitStorage Astar))).sloc = false
    simp only [hu, ↓reduceIte]
    rw [decodeStorage_encodeStorage h0]
    rfl

/-- The initial configuration of `simAlg Astar` is well-encoded whenever `Astar` uses at most `lam`
bits of storage. -/
theorem initConfig_simAlg_isWellEncoded {V : Type*} [DecidableEq V] {Astar : MobileAgentAlg}
    {lam : ℕ} (hbound : Astar.UsesStorageBound lam) (B : ℕ) (v : V) (p₀ : ℤ) :
    IsWellEncodedConfig (initConfig (simAlg Astar) v p₀) B lam := by
  intro u
  by_cases huv : u = v
  · subst huv
    exact ⟨simInitLocStorage Astar, by simp [initConfig, simAlg],
      simInitLocStorage_inRange Astar B, hbound.2.1⟩
  · exact ⟨simInitStorage Astar, by simp [initConfig, huv, simAlg],
      simInitStorage_inRange Astar B, hbound.1⟩

/-- Under `simGamma`, the initial configuration of `simAlg Astar` maps to the initial configuration
of `Astar` at `v` with canonical entry port `0` (Section 3.1, line 306). -/
theorem simGamma_initConfig {V : Type*} [DecidableEq V] (Astar : MobileAgentAlg)
    (v : V) (p₀ : ℤ) :
    simGamma.apply (initConfig (simAlg Astar) v p₀) = initConfig Astar v 0 := by
  have h0 := (simInitStorage_inRange Astar 0).nonNegShift
  have h1 := (simInitLocStorage_inRange Astar 0).nonNegShift
  apply Config.ext
  · funext u
    by_cases huv : u = v
    · subst huv
      change (decodeStorage (if u = u then encodeStorage (simInitLocStorage Astar)
        else encodeStorage (simInitStorage Astar))).svars =
        if u = u then Astar.initLocStorage else Astar.initStorage
      simp only [↓reduceIte]
      rw [decodeStorage_encodeStorage h1]
      rfl
    · change (decodeStorage (if u = v then encodeStorage (simInitLocStorage Astar)
        else encodeStorage (simInitStorage Astar))).svars =
        if u = v then Astar.initLocStorage else Astar.initStorage
      simp only [huv, ↓reduceIte]
      rw [decodeStorage_encodeStorage h0]
      rfl
  · change (decodeStorage (if v = v then encodeStorage (simInitLocStorage Astar)
      else encodeStorage (simInitStorage Astar))).smem = Astar.initMem
    simp only [↓reduceIte]
    rw [decodeStorage_encodeStorage h1]
    rfl
  · change (decodeStorage (if v = v then encodeStorage (simInitLocStorage Astar)
      else encodeStorage (simInitStorage Astar))).spin = 0
    simp only [↓reduceIte]
    rw [decodeStorage_encodeStorage h1]
    rfl
  · rfl

end Papers.arxiv_2211_00332
