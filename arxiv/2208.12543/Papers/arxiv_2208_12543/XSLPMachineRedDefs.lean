module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.XSLPMachineBlockGen
public import Papers.arxiv_2208_12543.XSLPMachineDyck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular-AROSM-to-`BinCSP / td` Reduction Instance and Structural Properties

Defines the subdivided elimination-tree `BinCSPTDInstance` (`redBuildBinCSPTD`) used in
Lemma `lem:regular-reduction` (`arXiv:2208.12543` lines 650–725), together with its exact
membership characterizations, strict ancestor orientation, elimination-forest validity
(`redBuildBinCSPTD_forest_isValidFor`), and parameter bound (`3 * K ^ 2 + K`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity

/-! ### Vertex encoding of the subdivided tree `S` -/

/-- Number of slots per node of `T`: `slot = 0` is the principal node, `slot ∈ [1, K]` are
universal-subdivision nodes `s^1..s^K`, and `slot ∈ [K + 1, 3 * K]` are existential-subdivision
nodes `x^1..x^{2K}`. -/
@[expose] public def redSlotCount (K : ℕ) : ℕ := 3 * K + 1

public theorem redSlotCount_eq (K : ℕ) :
    redSlotCount K = (3 * K + 1) := rfl

/-- Encodes `(v, slot)` as vertex id `v * (3 * K + 1) + slot`. -/
@[expose] public def redVId (K v slot : ℕ) : ℕ := v * redSlotCount K + slot

public theorem redVId_eq (K v slot : ℕ) :
    redVId K v slot = (v * redSlotCount K + slot) := rfl

/-- Recovers the tree-node Dyck position `v` from vertex id `id`. -/
@[expose] public def redVNode (K id : ℕ) : ℕ := id / redSlotCount K

public theorem redVNode_eq (K id : ℕ) :
    redVNode K id = (id / redSlotCount K) := rfl

/-- Recovers the subdivision slot from vertex id `id`. -/
@[expose] public def redVSlot (K id : ℕ) : ℕ := id % redSlotCount K

public theorem redVSlot_eq (K id : ℕ) :
    redVSlot K id = (id % redSlotCount K) := rfl

/-- Total vertex id upper bound `w.length * (3 * K + 1)`. -/
@[expose] public def redMaxV (w : List Bool) (K : ℕ) : ℕ := w.length * redSlotCount K

/-- Membership predicate for vertices of the subdivided tree `S`: valid Dyck node `v` with
`slot = 0` for the root `v = 0` and any `slot < 3 * K + 1` for non-root nodes. -/
@[expose] public def redIsVertex (w : List Bool) (K id : ℕ) : Bool :=
  decide (id < redMaxV w K) && dyckIsNode w (redVNode K id) &&
    (decide (redVNode K id ≠ 0) || decide (redVSlot K id = 0))

/-- Parent map in the subdivided elimination tree `S`:
* `(0, 0) ↦ (0, 0)` (root);
* `(v, 0) ↦ (v, 3 * K)` for `v ≠ 0`;
* `(v, 1) ↦ (dyckParent w v, 0)` for `v ≠ 0`;
* `(v, s + 1) ↦ (v, s)` for `v ≠ 0`, `1 ≤ s < 3 * K`. -/
@[expose] public def redParent (w : List Bool) (K id : ℕ) : ℕ :=
  let v := redVNode K id
  let s := redVSlot K id
  if v = 0 then 0
  else if s = 0 then redVId K v (3 * K)
  else if s = 1 then redVId K (dyckParent w v) 0
  else redVId K v (s - 1)

public theorem redParent_eq (w : List Bool) (K id : ℕ) :
    redParent w K id = (
  let v := redVNode K id
  let s := redVSlot K id
  if v = 0 then 0
  else if s = 0 then redVId K v (3 * K)
  else if s = 1 then redVId K (dyckParent w v) 0
  else redVId K v (s - 1)
    ) := rfl

/-- Conondeterministic-block edge `((dyckParent w v, 0), (v, j))` (`1 ≤ j ≤ K`, `v ≠ 0`). -/
@[expose] public def redIsConondetEdge (w : List Bool) (K u1 u2 : ℕ) : Bool :=
  let v1 := redVNode K u1; let s1 := redVSlot K u1
  let v2 := redVNode K u2; let s2 := redVSlot K u2
  decide (s1 = 0) && decide (1 ≤ s2) && decide (s2 ≤ K) && decide (v2 ≠ 0) &&
    decide (dyckParent w v2 = v1)

public theorem redIsConondetEdge_eq (w : List Bool) (K u1 u2 : ℕ) :
    redIsConondetEdge w K u1 u2 = (
  let v1 := redVNode K u1; let s1 := redVSlot K u1
  let v2 := redVNode K u2; let s2 := redVSlot K u2
  decide (s1 = 0) && decide (1 ≤ s2) && decide (s2 ≤ K) && decide (v2 ≠ 0) &&
    decide (dyckParent w v2 = v1)
    ) := rfl

/-- Nondeterministic-block edge `((v, K + j), (v, K + j + 1))` (`0 ≤ j < 2 * K`) or
`((v, 3 * K), (v, 0))` for `v ≠ 0`. -/
@[expose] public def redIsNondetEdge (K u1 u2 : ℕ) : Bool :=
  let v1 := redVNode K u1; let s1 := redVSlot K u1
  let v2 := redVNode K u2; let s2 := redVSlot K u2
  decide (v2 = v1) && decide (v1 ≠ 0) &&
    ((decide (K ≤ s1) && decide (s1 < 3 * K) && decide (s2 = s1 + 1)) ||
      (decide (s1 = 3 * K) && decide (s2 = 0)))

public theorem redIsNondetEdge_eq (K u1 u2 : ℕ) :
    redIsNondetEdge K u1 u2 = (
  let v1 := redVNode K u1; let s1 := redVSlot K u1
  let v2 := redVNode K u2; let s2 := redVSlot K u2
  decide (v2 = v1) && decide (v1 ≠ 0) &&
    ((decide (K ≤ s1) && decide (s1 < 3 * K) && decide (s2 = s1 + 1)) ||
      (decide (s1 = 3 * K) && decide (s2 = 0)))
    ) := rfl

/-- Acceptance edge `(u1, (ℓ, 0))` from any proper ancestor `u1` of leaf `(ℓ, 0)` in `S`. -/
@[expose] public def redIsAccEdge (w : List Bool) (K u1 u2 : ℕ) : Bool :=
  let v1 := redVNode K u1; let s1 := redVSlot K u1
  let v2 := redVNode K u2; let s2 := redVSlot K u2
  decide (s2 = 0) && dyckIsLeaf w v2 &&
    ((decide (v1 = v2) && decide (1 ≤ s1)) || dyckIsProperAnc w v1 v2)

public theorem redIsAccEdge_eq (w : List Bool) (K u1 u2 : ℕ) :
    redIsAccEdge w K u1 u2 = (
  let v1 := redVNode K u1; let s1 := redVSlot K u1
  let v2 := redVNode K u2; let s2 := redVSlot K u2
  decide (s2 = 0) && dyckIsLeaf w v2 &&
    ((decide (v1 = v2) && decide (1 ≤ s1)) || dyckIsProperAnc w v1 v2)
    ) := rfl

/-- Unified directed edge predicate in the Gaifman graph (strictly ancestor-to-descendant). -/
@[expose] public def redHasEdge (w : List Bool) (K u1 u2 : ℕ) : Bool :=
  redIsVertex w K u1 && redIsVertex w K u2 &&
    (redIsConondetEdge w K u1 u2 || redIsNondetEdge K u1 u2 || redIsAccEdge w K u1 u2)

public theorem redHasEdge_eq (w : List Bool) (K u1 u2 : ℕ) :
    redHasEdge w K u1 u2 = (
  redIsVertex w K u1 && redIsVertex w K u2 &&
    (redIsConondetEdge w K u1 u2 || redIsNondetEdge K u1 u2 || redIsAccEdge w K u1 u2)
    ) := rfl

/-! ### Domain and constraint predicates -/

/-- Initial domain tuple assigned to the root `(0, 0)`. -/
@[expose] public noncomputable def redInitDom {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (n S : ℕ) : DomTuple :=
  { cfg := compactInitCfg M n S, push := 1, nE := 0, nU := 0, stackLen := 0, alt := 0, pol := 0 }

public theorem redInitDom_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (n S : ℕ) :
    redInitDom M n S = (
  { cfg := compactInitCfg M n S, push := 1, nE := 0, nU := 0, stackLen := 0, alt := 0, pol := 0 }
    ) := rfl

/-- Domain membership test for vertex `u` and packed tuple code `code` in `D(u)`.
At `(0, 0)`, fixes `q = redInitDom`; at every leaf `(ℓ, 0)`, enforces final state kind `0`,
valid final index `< q.stackLen`, and self-chunk acceptance `relF Q n S q q = true`. -/
@[expose] public noncomputable def redInDom {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (n S B Ncfg L ADom AUb Alt : ℕ) (w : List Bool) (K u code : ℕ) : Bool :=
  let Q := Fintype.card State
  if code < domCount Ncfg L AUb B Alt then
    let q := unpackDom Ncfg L AUb B Alt code
    let v := redVNode K u
    let s := redVSlot K u
    let baseOk := decide (1 ≤ q.push) && decide (pushLen q.push ≤ q.stackLen) &&
      decide (q.stackLen ≤ ADom) && decide (q.nE ≤ ADom)
    let rootOk := if v = 0 ∧ s = 0 then decide (q = redInitDom M n S) else true
    let leafOk := if s = 0 ∧ dyckIsLeaf w v = true then
      decide (compactStateKind M q.cfg = 0) &&
        decide (compactFinalIndex Q n S q.cfg < q.stackLen) &&
        relF Q n S q q
      else true
    baseOk && rootOk && leafOk
  else false

public theorem redInDom_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (n S B Ncfg L ADom AUb Alt : ℕ) (w : List Bool) (K u code : ℕ) :
    redInDom M n S B Ncfg L ADom AUb Alt w K u code = (
  let Q := Fintype.card State
  if code < domCount Ncfg L AUb B Alt then
    let q := unpackDom Ncfg L AUb B Alt code
    let v := redVNode K u
    let s := redVSlot K u
    let baseOk := decide (1 ≤ q.push) && decide (pushLen q.push ≤ q.stackLen) &&
      decide (q.stackLen ≤ ADom) && decide (q.nE ≤ ADom)
    let rootOk := if v = 0 ∧ s = 0 then decide (q = redInitDom M n S) else true
    let leafOk := if s = 0 ∧ dyckIsLeaf w v = true then
      decide (compactStateKind M q.cfg = 0) &&
        decide (compactFinalIndex Q n S q.cfg < q.stackLen) &&
        relF Q n S q q
      else true
    baseOk && rootOk && leafOk
  else false
    ) := rfl

/-- Unified conjunctive constraint predicate for edge `(u1, u2)` and packed values `(c1, c2)`. -/
@[expose] public noncomputable def redEdgeAllows {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L ADom AUb Alt : ℕ)
    (w : List Bool) (K u1 u2 c1 c2 : ℕ) : Bool :=
  let Q := Fintype.card State
  let n := input.length
  if redHasEdge w K u1 u2 &&
      redInDom M n S B Ncfg L ADom AUb Alt w K u1 c1 &&
      redInDom M n S B Ncfg L ADom AUb Alt w K u2 c2 then
    let q1 := unpackDom Ncfg L AUb B Alt c1
    let q2 := unpackDom Ncfg L AUb B Alt c2
    let v1 := redVNode K u1
    let v2 := redVNode K u2
    let s2 := redVSlot K u2
    let coOk :=
      if redIsConondetEdge w K u1 u2 then
        decide (univBlockLeafCount M input S B Ncfg q1.cfg = some (dyckDegree w v1)) &&
          decide (guidedEntry M input S B Ncfg L AUb Alt q1 (dyckChildIdx w v2) s2 = some q2)
      else true
    let ndOk :=
      if redIsNondetEdge K u1 u2 then
        relE M input S Ncfg L AUb B Alt q1 q2
      else true
    let accOk :=
      if redIsAccEdge w K u1 u2 then
        relF Q n S q1 q2
      else true
    coOk && ndOk && accOk
  else false

public theorem redEdgeAllows_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S B Ncfg L ADom AUb Alt : ℕ) (w : List Bool) (K u1 u2 c1 c2 : ℕ) :
    redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 = (
  let Q := Fintype.card State
  let n := input.length
  if redHasEdge w K u1 u2 &&
      redInDom M n S B Ncfg L ADom AUb Alt w K u1 c1 &&
      redInDom M n S B Ncfg L ADom AUb Alt w K u2 c2 then
    let q1 := unpackDom Ncfg L AUb B Alt c1
    let q2 := unpackDom Ncfg L AUb B Alt c2
    let v1 := redVNode K u1
    let v2 := redVNode K u2
    let s2 := redVSlot K u2
    let coOk :=
      if redIsConondetEdge w K u1 u2 then
        decide (univBlockLeafCount M input S B Ncfg q1.cfg = some (dyckDegree w v1)) &&
          decide (guidedEntry M input S B Ncfg L AUb Alt q1 (dyckChildIdx w v2) s2 = some q2)
      else true
    let ndOk :=
      if redIsNondetEdge K u1 u2 then
        relE M input S Ncfg L AUb B Alt q1 q2
      else true
    let accOk :=
      if redIsAccEdge w K u1 u2 then
        relF Q n S q1 q2
      else true
    coOk && ndOk && accOk
  else false
    ) := rfl

/-- Builds the `BinCSPTDInstance` for Lemma `lem:regular-reduction` from `(T, input)` and
resource dimensions `(S, B, L, K, ADom, Alt)`. -/
@[expose] public noncomputable def redBuildBinCSPTD {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ)
    (T : OrderedTree) : BinCSPTDInstance :=
  let n := input.length
  let Ncfg := cfgCount (Fintype.card State) k n S
  let AUb := K * L
  let w := encOrderedTree T
  let V := redMaxV w K
  let D := domCount Ncfg L AUb B Alt
  let verts := (List.range V).filter (redIsVertex w K)
  let edges := (List.range (V * V)).filterMap fun idx =>
    let u1 := idx / V
    let u2 := idx % V
    if redHasEdge w K u1 u2 then some (u1, u2) else none
  let doms := (List.range (V * D)).filterMap fun idx =>
    let u := idx / D
    let c := idx % D
    if redIsVertex w K u && redInDom M n S B Ncfg L ADom AUb Alt w K u c then
      some (u, c)
    else none
  let cons := (List.range (V * V * D * D)).filterMap fun idx =>
    let r1 := idx / D; let c2 := idx % D
    let r2 := r1 / D; let c1 := r1 % D
    let u1 := r2 / V; let u2 := r2 % V
    if redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 then
      some ((u1, u2), (c1, c2))
    else none
  let pars := (List.range V).filterMap fun u =>
    if redIsVertex w K u then some (u, redParent w K u) else none
  { csp := { graph := { vertices := verts, edges := edges }, domains := doms, constraints := cons }
    forest := { parents := pars, depth := 3 * K ^ 2 + K } }

public theorem redBuildBinCSPTD_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree) :
    redBuildBinCSPTD M input S B L K ADom Alt T = (
  let n := input.length
  let Ncfg := cfgCount (Fintype.card State) k n S
  let AUb := K * L
  let w := encOrderedTree T
  let V := redMaxV w K
  let D := domCount Ncfg L AUb B Alt
  let verts := (List.range V).filter (redIsVertex w K)
  let edges := (List.range (V * V)).filterMap fun idx =>
    let u1 := idx / V
    let u2 := idx % V
    if redHasEdge w K u1 u2 then some (u1, u2) else none
  let doms := (List.range (V * D)).filterMap fun idx =>
    let u := idx / D
    let c := idx % D
    if redIsVertex w K u && redInDom M n S B Ncfg L ADom AUb Alt w K u c then
      some (u, c)
    else none
  let cons := (List.range (V * V * D * D)).filterMap fun idx =>
    let r1 := idx / D; let c2 := idx % D
    let r2 := r1 / D; let c1 := r1 % D
    let u1 := r2 / V; let u2 := r2 % V
    if redEdgeAllows M input S B Ncfg L ADom AUb Alt w K u1 u2 c1 c2 then
      some ((u1, u2), (c1, c2))
    else none
  let pars := (List.range V).filterMap fun u =>
    if redIsVertex w K u then some (u, redParent w K u) else none
  { csp := { graph := { vertices := verts, edges := edges }, domains := doms, constraints := cons }
    forest := { parents := pars, depth := 3 * K ^ 2 + K } }
    ) := rfl

/-! ### Basic arithmetic & membership characterizations -/

public theorem redSlotCount_pos (K : ℕ) : 0 < redSlotCount K := by
  unfold redSlotCount; omega

public theorem redVNode_redVId {K v slot : ℕ} (hs : slot < redSlotCount K) :
    redVNode K (redVId K v slot) = v := by
  unfold redVNode redVId
  rw [mul_comm, Nat.mul_add_div (redSlotCount_pos K), Nat.div_eq_of_lt hs, add_zero]

public theorem redVSlot_redVId {K v slot : ℕ} (hs : slot < redSlotCount K) :
    redVSlot K (redVId K v slot) = slot := by
  unfold redVSlot redVId
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

public theorem redVId_decomp (K id : ℕ) :
    redVId K (redVNode K id) (redVSlot K id) = id := by
  unfold redVId redVNode redVSlot
  rw [mul_comm, Nat.div_add_mod]

public theorem redVSlot_lt (K id : ℕ) : redVSlot K id < redSlotCount K :=
  Nat.mod_lt id (redSlotCount_pos K)

public theorem redVId_lt_redMaxV {w : List Bool} {K v slot : ℕ}
    (hv : v < w.length) (hs : slot < redSlotCount K) :
    redVId K v slot < redMaxV w K := by
  unfold redVId redMaxV
  have h1 : (v + 1) * redSlotCount K ≤ w.length * redSlotCount K :=
    Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul, one_mul] at h1
  omega

public theorem redVNode_lt_of_lt_redMaxV {w : List Bool} {K id : ℕ}
    (h : id < redMaxV w K) : redVNode K id < w.length := by
  unfold redVNode
  unfold redMaxV at h
  rwa [Nat.div_lt_iff_lt_mul (redSlotCount_pos K)]

public theorem redIsVertex_iff {w : List Bool} {K id : ℕ} :
    redIsVertex w K id = true ↔
      id < redMaxV w K ∧ dyckIsNode w (redVNode K id) = true ∧
        (redVNode K id ≠ 0 ∨ redVSlot K id = 0) := by
  unfold redIsVertex
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

public theorem redIsVertex_redVId {w : List Bool} {K v slot : ℕ}
    (hv : v < w.length) (hs : slot < redSlotCount K)
    (hnode : dyckIsNode w v = true) (hroot : v ≠ 0 ∨ slot = 0) :
    redIsVertex w K (redVId K v slot) = true := by
  rw [redIsVertex_iff, redVNode_redVId hs, redVSlot_redVId hs]
  exact ⟨redVId_lt_redMaxV hv hs, hnode, hroot⟩

public theorem redBuildBinCSPTD_param {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree) :
    (redBuildBinCSPTD M input S B L K ADom Alt T).param = 3 * K ^ 2 + K := rfl

public theorem mem_redBuild_vertices {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree) (u : ℕ) :
    u ∈ (redBuildBinCSPTD M input S B L K ADom Alt T).csp.graph.vertices ↔
      redIsVertex (encOrderedTree T) K u = true := by
  unfold redBuildBinCSPTD
  simp only [List.mem_filter, List.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨(redIsVertex_iff.1 h).1, h⟩

public theorem mem_redBuild_edges {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree)
    (u1 u2 : ℕ) :
    (u1, u2) ∈ (redBuildBinCSPTD M input S B L K ADom Alt T).csp.graph.edges ↔
      redHasEdge (encOrderedTree T) K u1 u2 = true := by
  unfold redBuildBinCSPTD
  set V := redMaxV (encOrderedTree T) K
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨idx, _, h⟩
    split_ifs at h with he
    injection h with hp
    injection hp with h1 h2
    subst h1 h2; exact he
  · intro he
    have hv1 : u1 < V := (redIsVertex_iff.1 (by
      unfold redHasEdge at he; simp only [Bool.and_eq_true] at he; exact he.1.1)).1
    have hv2 : u2 < V := (redIsVertex_iff.1 (by
      unfold redHasEdge at he; simp only [Bool.and_eq_true] at he; exact he.1.2)).1
    have hVpos : 0 < V := Nat.lt_of_le_of_lt (Nat.zero_le _) hv1
    refine ⟨u1 * V + u2, ?_, ?_⟩
    · have h1 : (u1 + 1) * V ≤ V * V := Nat.mul_le_mul_right V hv1
      rw [Nat.add_mul, one_mul] at h1
      change u1 * V + u2 < V * V; omega
    · have hd : (u1 * V + u2) / V = u1 := by
        rw [mul_comm, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hv2, add_zero]
      have hm : (u1 * V + u2) % V = u2 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2]
      rw [hd, hm, he]; rfl

public theorem mem_redBuild_domains {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree)
    (u c : ℕ) :
    (u, c) ∈ (redBuildBinCSPTD M input S B L K ADom Alt T).csp.domains ↔
      redIsVertex (encOrderedTree T) K u = true ∧
        redInDom M input.length S B (cfgCount (Fintype.card State) k input.length S)
          L ADom (K * L) Alt (encOrderedTree T) K u c = true := by
  unfold redBuildBinCSPTD
  set V := redMaxV (encOrderedTree T) K
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  set D := domCount Ncfg L (K * L) B Alt
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨idx, _, h⟩
    split_ifs at h with hd
    injection h with hp
    injection hp with h1 h2
    subst h1 h2
    simpa [Bool.and_eq_true] using hd
  · rintro ⟨hv, hd⟩
    have hu : u < V := (redIsVertex_iff.1 hv).1
    have hc : c < D := by
      by_cases hlt : c < D
      · exact hlt
      · unfold redInDom at hd; simp [show ¬ c < domCount Ncfg L (K * L) B Alt from hlt] at hd
    have hDpos : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
    refine ⟨u * D + c, ?_, ?_⟩
    · have h1 : (u + 1) * D ≤ V * D := Nat.mul_le_mul_right D hu
      rw [Nat.add_mul, one_mul] at h1
      change u * D + c < V * D; omega
    · have hdiv : (u * D + c) / D = u := by
        rw [mul_comm, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hc, add_zero]
      have hmod : (u * D + c) % D = c := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      rw [hdiv, hmod, hv, hd]; rfl

public theorem mem_redBuild_constraints {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree)
    (u1 u2 c1 c2 : ℕ) :
    ((u1, u2), (c1, c2)) ∈ (redBuildBinCSPTD M input S B L K ADom Alt T).csp.constraints ↔
      redEdgeAllows M input S B (cfgCount (Fintype.card State) k input.length S)
        L ADom (K * L) Alt (encOrderedTree T) K u1 u2 c1 c2 = true := by
  unfold redBuildBinCSPTD
  set V := redMaxV (encOrderedTree T) K
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  set D := domCount Ncfg L (K * L) B Alt
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨idx, _, h⟩
    split_ifs at h with ha
    injection h with hp
    injection hp with h12 hc12
    injection h12 with hu1 hu2
    injection hc12 with hc1 hc2
    subst hu1 hu2 hc1 hc2; exact ha
  · intro ha
    have hpre : redHasEdge (encOrderedTree T) K u1 u2 = true ∧
        redInDom M input.length S B Ncfg L ADom (K * L) Alt (encOrderedTree T) K u1 c1 = true ∧
        redInDom M input.length S B Ncfg L ADom (K * L) Alt (encOrderedTree T) K u2 c2 = true := by
      by_cases hc : (redHasEdge (encOrderedTree T) K u1 u2 &&
          redInDom M input.length S B Ncfg L ADom (K * L) Alt (encOrderedTree T) K u1 c1 &&
          redInDom M input.length S B Ncfg L ADom (K * L) Alt (encOrderedTree T) K u2 c2) = true
      · simp only [Bool.and_eq_true] at hc
        exact ⟨hc.1.1, hc.1.2, hc.2⟩
      · unfold redEdgeAllows at ha; simp [hc] at ha
    have hre := hpre.1
    unfold redHasEdge at hre; simp only [Bool.and_eq_true] at hre
    have hv1 : u1 < V := (redIsVertex_iff.1 hre.1.1).1
    have hv2 : u2 < V := (redIsVertex_iff.1 hre.1.2).1
    have hc1 : c1 < D := by
      by_cases hlt : c1 < D
      · exact hlt
      · have h := hpre.2.1; unfold redInDom at h
        simp [show ¬ c1 < domCount Ncfg L (K * L) B Alt from hlt] at h
    have hc2 : c2 < D := by
      by_cases hlt : c2 < D
      · exact hlt
      · have h := hpre.2.2; unfold redInDom at h
        simp [show ¬ c2 < domCount Ncfg L (K * L) B Alt from hlt] at h
    have hVpos : 0 < V := Nat.lt_of_le_of_lt (Nat.zero_le _) hv1
    have hDpos : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) hc1
    set r2 := u1 * V + u2
    set r1 := r2 * D + c1
    set idx := r1 * D + c2
    have hr2_lt : r2 < V * V := by
      have h1 : (u1 + 1) * V ≤ V * V := Nat.mul_le_mul_right V hv1
      rw [Nat.add_mul, one_mul] at h1; omega
    have hr1_lt : r1 < V * V * D := by
      have h1 : (r2 + 1) * D ≤ V * V * D := Nat.mul_le_mul_right D hr2_lt
      rw [Nat.add_mul, one_mul] at h1; omega
    have hidx_lt : idx < V * V * D * D := by
      have h1 : (r1 + 1) * D ≤ V * V * D * D := Nat.mul_le_mul_right D hr1_lt
      rw [Nat.add_mul, one_mul] at h1; omega
    have hd1 : idx / D = r1 := by
      dsimp only [idx]; rw [mul_comm, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hc2, add_zero]
    have hm1 : idx % D = c2 := by
      dsimp only [idx]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
    have hd2 : r1 / D = r2 := by
      dsimp only [r1]; rw [mul_comm, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hc1, add_zero]
    have hm2 : r1 % D = c1 := by
      dsimp only [r1]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
    have hd3 : r2 / V = u1 := by
      dsimp only [r2]; rw [mul_comm, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hv2, add_zero]
    have hm3 : r2 % V = u2 := by
      dsimp only [r2]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2]
    refine ⟨idx, hidx_lt, ?_⟩
    rw [hd1, hm1, hd2, hm2, hd3, hm3, ha]; rfl

public theorem redBuild_parentOf {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) (T : OrderedTree)
    {u : ℕ} (hu : redIsVertex (encOrderedTree T) K u = true) :
    (redBuildBinCSPTD M input S B L K ADom Alt T).forest.parentOf u =
      redParent (encOrderedTree T) K u := by
  unfold redBuildBinCSPTD; simp only [ElimForestData.parentOf_eq]
  set w := encOrderedTree T
  set V := redMaxV w K
  have hu_lt : u < V := (redIsVertex_iff.1 hu).1
  set l := (List.range V).filterMap fun x => if redIsVertex w K x then some (x, redParent w K x)
    else none
  have hmem : (u, redParent w K u) ∈ l := by
    simp only [l, List.mem_filterMap, List.mem_range]
    exact ⟨u, hu_lt, by simp [hu]⟩
  have huniq : ∀ p ∈ l, p.1 = u → p = (u, redParent w K u) := by
    intro p hp hp1
    simp only [l, List.mem_filterMap, List.mem_range] at hp
    rcases hp with ⟨x, _, hx⟩
    split_ifs at hx with hxv
    injection hx with hx'
    subst hx'; dsimp only at hp1; subst hp1; rfl
  cases hf : l.find? (fun p => p.1 == u) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf (u, redParent w K u) hmem
    simp at hnone
  | some p =>
    have hpm := List.mem_of_find?_eq_some hf
    have hp1 : p.1 = u := by simpa using List.find?_some hf
    have hpeq := huniq p hpm hp1
    rw [hpeq]

/-! ### Strict ancestor orientation and elimination-forest validity -/

/-- Strict topological rank of a slot within a single node `v`: `1 < 2 < ... < 3 * K < 0`. -/
@[expose] public def slotRank (K s : ℕ) : ℕ := if s = 0 then redSlotCount K else s

/-- Every directed edge `(u1, u2)` in `redHasEdge` strictly increases `(redVNode, slotRank)`. -/
public theorem redHasEdge_lex_lt {T : OrderedTree} {K u1 u2 : ℕ} (hK : 1 ≤ K)
    (he : redHasEdge (encOrderedTree T) K u1 u2 = true) :
    redVNode K u1 < redVNode K u2 ∨
      (redVNode K u1 = redVNode K u2 ∧
        slotRank K (redVSlot K u1) < slotRank K (redVSlot K u2)) := by
  set w := encOrderedTree T
  have hw_eq : w = encOrderedTreeAux T := rfl
  unfold redHasEdge at he
  simp only [Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨⟨hv1, hv2⟩, hkind⟩ := he
  have hv1' := redIsVertex_iff.1 hv1
  have hv2' := redIsVertex_iff.1 hv2
  rcases hkind with (hco | hnd) | hacc
  · unfold redIsConondetEdge at hco
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hv2ne0⟩, hpar⟩ := hco
    have hanc := (dyckParent_valid_and_depth T).1 (redVNode K u2)
      (redVNode_lt_of_lt_redMaxV hv2'.1) hv2'.2.1
    rw [← hw_eq] at hanc
    rcases hanc.2.2 with h0 | hpa
    · exact absurd h0 hv2ne0
    · rw [hpar] at hpa
      simp only [dyckIsProperAnc_eq] at hpa; simp only [decide_eq_true_eq] at hpa
      exact Or.inl hpa.1
  · unfold redIsNondetEdge at hnd
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨⟨hvEq, _⟩, hs⟩ := hnd
    right; refine ⟨hvEq.symm, ?_⟩
    unfold slotRank redSlotCount
    rcases hs with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  · unfold redIsAccEdge at hacc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨hs2, _⟩, hsame | hanc⟩ := hacc
    · right; refine ⟨hsame.1, ?_⟩
      have hlt := redVSlot_lt K u1
      unfold slotRank at *; rw [hs2]
      split_ifs <;> omega
    · simp only [dyckIsProperAnc_eq] at hanc; simp only [decide_eq_true_eq] at hanc
      exact Or.inl hanc.1

/-- `redHasEdge` is irreflexive and strictly antisymmetric (for `1 ≤ K`). -/
public theorem redHasEdge_ne_and_asymm {T : OrderedTree} {K u1 u2 : ℕ} (hK : 1 ≤ K)
    (he : redHasEdge (encOrderedTree T) K u1 u2 = true) :
    u1 ≠ u2 ∧ redHasEdge (encOrderedTree T) K u2 u1 = false := by
  have h1 := redHasEdge_lex_lt hK he
  refine ⟨fun h => by subst h; rcases h1 with hlt | ⟨_, hlt⟩ <;> omega, ?_⟩
  cases h2 : redHasEdge (encOrderedTree T) K u2 u1 with
  | false => rfl
  | true =>
    exfalso
    have hrev := redHasEdge_lex_lt hK h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases hrev with h2 | ⟨e2, h2⟩ <;> omega

/-- Every non-root vertex reaches `(dyckParent w v, 0)` in `slot` steps (for `slot ≥ 1`) or
`3 * K + 1` steps (for `slot = 0`). -/
public theorem redParent_iter_to_parent {w : List Bool} {K v : ℕ} (hK : 1 ≤ K)
    (hv : v ≠ 0) :
    (∀ s, 1 ≤ s → s ≤ 3 * K →
      (redParent w K)^[s] (redVId K v s) = redVId K (dyckParent w v) 0) ∧
    (redParent w K)^[3 * K + 1] (redVId K v 0) = redVId K (dyckParent w v) 0 := by
  have hstep : ∀ s, 1 ≤ s → s ≤ 3 * K →
      (redParent w K)^[s] (redVId K v s) = redVId K (dyckParent w v) 0 := by
    intro s; induction s with
    | zero => intro h1; omega
    | succ s ih =>
      intro _ hsle
      rw [Function.iterate_succ_apply]
      have hslt : s + 1 < redSlotCount K := by unfold redSlotCount; omega
      have hp : redParent w K (redVId K v (s + 1)) =
          if s = 0 then redVId K (dyckParent w v) 0 else redVId K v s := by
        unfold redParent
        rw [redVNode_redVId hslt, redVSlot_redVId hslt]
        by_cases hs0 : s = 0
        · simp [hv, hs0]
        · simp [hv, hs0]
      rw [hp]
      by_cases hs0 : s = 0
      · subst hs0; simp
      · simp only [hs0, ↓reduceIte]; exact ih (by omega) (by omega)
  refine ⟨hstep, ?_⟩
  rw [Function.iterate_succ_apply]
  have hp0 : redParent w K (redVId K v 0) = redVId K v (3 * K) := by
    unfold redParent
    rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
    simp [hv]
  rw [hp0]
  exact hstep (3 * K) (by omega) le_rfl

/-- Iterating `redParent w K` `m * (3 * K + 1)` times from `(v, 0)` gives
`((dyckParent w)^[m] v, 0)`. -/
public theorem redParent_iter_mul {T : OrderedTree} {K : ℕ} (hK : 1 ≤ K) :
    let w := encOrderedTree T
    ∀ m v, v < w.length → dyckIsNode w v = true →
      (redParent w K)^[m * (3 * K + 1)] (redVId K v 0) = redVId K ((dyckParent w)^[m] v) 0 := by
  intro w m; induction m with
  | zero => intro v _ _; simp
  | succ m ih =>
    intro v hv hnode
    rw [Nat.succ_mul, Function.iterate_add_apply]
    by_cases hv0 : v = 0
    · subst hv0
      have hfix_r : ∀ t, (redParent w K)^[t] (redVId K 0 0) = redVId K 0 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply, redParent, redVNode_redVId (redSlotCount_pos K),
            redVSlot_redVId (redSlotCount_pos K)]
          have h0 : redVId K 0 0 = 0 := by simp [redVId]
          simpa [h0] using iht
      have hfix_d : ∀ t, (dyckParent w)^[t] 0 = 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply]
          have hd0 : dyckParent w 0 = 0 := by simp only [dyckParent_eq]; simp
          rwa [hd0]
      rw [hfix_r, hfix_r, hfix_d]
    · rw [(redParent_iter_to_parent (w := w) hK hv0).2]
      have hpar := (dyckParent_valid_and_depth T).1 v hv hnode
      rw [ih (dyckParent w v) hpar.1 hpar.2.1, ← Function.iterate_succ_apply]

/-- `redParent w K` maps every valid vertex of `S` to a valid vertex of `S`. -/
public theorem redParent_closed {T : OrderedTree} {K u : ℕ} (hK : 1 ≤ K)
    (hu : redIsVertex (encOrderedTree T) K u = true) :
    redIsVertex (encOrderedTree T) K (redParent (encOrderedTree T) K u) = true := by
  set w := encOrderedTree T
  have hu' := redIsVertex_iff.1 hu
  have hv_lt : redVNode K u < w.length := redVNode_lt_of_lt_redMaxV hu'.1
  have hs_lt : redVSlot K u < redSlotCount K := redVSlot_lt K u
  unfold redParent; dsimp only
  by_cases hv0 : redVNode K u = 0
  · simp only [hv0, ↓reduceIte]
    have h0_eq : (0 : ℕ) = redVId K 0 0 := by simp [redVId]
    rw [h0_eq]
    exact redIsVertex_redVId (by omega) (redSlotCount_pos K) (by rw [← hv0]; exact hu'.2.1)
      (Or.inr rfl)
  · simp only [hv0, ↓reduceIte]
    by_cases hs0 : redVSlot K u = 0
    · simp only [hs0, ↓reduceIte]
      exact redIsVertex_redVId hv_lt (by unfold redSlotCount; omega) hu'.2.1 (Or.inl hv0)
    · simp only [hs0, ↓reduceIte]
      by_cases hs1 : redVSlot K u = 1
      · simp only [hs1, ↓reduceIte]
        have hpar := (dyckParent_valid_and_depth T).1 (redVNode K u) hv_lt hu'.2.1
        exact redIsVertex_redVId hpar.1 (redSlotCount_pos K) hpar.2.1 (Or.inr rfl)
      · simp only [hs1, ↓reduceIte]
        exact redIsVertex_redVId hv_lt (by unfold redSlotCount at hs_lt ⊢; omega)
          hu'.2.1 (Or.inl hv0)

/-- Every valid vertex `(u)` satisfies `(F.parentOf)^[t] u = (redParent w K)^[t] u`. -/
public theorem redBuild_parentOf_iter {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) {T : OrderedTree}
    (hK : 1 ≤ K) :
    ∀ t u, redIsVertex (encOrderedTree T) K u = true →
      ((redBuildBinCSPTD M input S B L K ADom Alt T).forest.parentOf)^[t] u =
        (redParent (encOrderedTree T) K)^[t] u := by
  intro t; induction t with
  | zero => intro u _; rfl
  | succ t ih =>
    intro u hu
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      redBuild_parentOf M input S B L K ADom Alt T hu,
      ih (redParent (encOrderedTree T) K u) (redParent_closed hK hu)]

/-- Every directed edge `(u1, u2)` in `redHasEdge` makes `u1` an ancestor of `u2` in `F`. -/
public theorem redHasEdge_isAncestor {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) {T : OrderedTree}
    (hK : 1 ≤ K) {u1 u2 : ℕ}
    (he : redHasEdge (encOrderedTree T) K u1 u2 = true) :
    (redBuildBinCSPTD M input S B L K ADom Alt T).forest.IsAncestor u1 u2 := by
  set w := encOrderedTree T
  set I := redBuildBinCSPTD M input S B L K ADom Alt T
  unfold redHasEdge at he
  simp only [Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨⟨hv1, hv2⟩, hkind⟩ := he
  have hiter_eq : ∀ t, (I.forest.parentOf)^[t] u2 = (redParent w K)^[t] u2 :=
    fun t => redBuild_parentOf_iter M input S B L K ADom Alt hK t u2 hv2
  have hu1_eq : u1 = redVId K (redVNode K u1) (redVSlot K u1) := (redVId_decomp K u1).symm
  have hu2_eq : u2 = redVId K (redVNode K u2) (redVSlot K u2) := (redVId_decomp K u2).symm
  rcases hkind with (hco | hnd) | hacc
  · unfold redIsConondetEdge at hco
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    obtain ⟨⟨⟨⟨hs1, hs2_lo⟩, hs2_hi⟩, hv2ne0⟩, hpar⟩ := hco
    refine ⟨redVSlot K u2, ?_⟩
    rw [hiter_eq]
    conv_lhs => arg 3; rw [hu2_eq]
    rw [(redParent_iter_to_parent (w := w) hK hv2ne0).1 _ hs2_lo (by omega),
      hpar, ← hs1, ← hu1_eq]
  · unfold redIsNondetEdge at hnd
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨⟨hvEq, hv1ne0⟩, ⟨⟨hs1_lo, hs1_hi⟩, hs2_eq⟩ | ⟨hs1_eq, hs2_eq⟩⟩ := hnd
    · refine ⟨1, ?_⟩
      rw [hiter_eq 1, Function.iterate_one, hu2_eq, hs2_eq, hvEq]
      unfold redParent
      have hslt : redVSlot K u1 + 1 < redSlotCount K := by unfold redSlotCount; omega
      rw [redVNode_redVId hslt, redVSlot_redVId hslt]
      have hne0 : redVSlot K u1 + 1 ≠ 0 := by omega
      have hne1 : redVSlot K u1 + 1 ≠ 1 := by omega
      simp only [hv1ne0, hne0, hne1, ↓reduceIte, Nat.add_sub_cancel]
      exact hu1_eq.symm
    · refine ⟨1, ?_⟩
      rw [hiter_eq 1, Function.iterate_one, hu2_eq, hs2_eq, hvEq]
      unfold redParent
      rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
      simp only [hv1ne0, ↓reduceIte, ← hs1_eq]
      exact hu1_eq.symm
  · unfold redIsAccEdge at hacc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨hs2, _⟩, ⟨hvEq, hs1_ge⟩ | hanc⟩ := hacc
    · have hv2ne0 : redVNode K u2 ≠ 0 := by
        have hv1' := redIsVertex_iff.1 hv1
        rcases hv1'.2.2 with h | h <;> omega
      have hs1_le : redVSlot K u1 ≤ 3 * K := by
        have := redVSlot_lt K u1; unfold redSlotCount at this; omega
      have hsteps : ∀ t, t ≤ 3 * K - 1 →
          (redParent w K)^[t] (redVId K (redVNode K u2) (3 * K)) =
            redVId K (redVNode K u2) (3 * K - t) := by
        intro t; induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro htle
          rw [Function.iterate_succ_apply', iht (by omega)]
          unfold redParent
          have hslt : 3 * K - t < redSlotCount K := by unfold redSlotCount; omega
          rw [redVNode_redVId hslt, redVSlot_redVId hslt]
          have hne0 : 3 * K - t ≠ 0 := by omega
          have hne1 : 3 * K - t ≠ 1 := by omega
          simp only [hv2ne0, hne0, hne1, ↓reduceIte]
          congr 1
      refine ⟨1 + (3 * K - redVSlot K u1), ?_⟩
      rw [hiter_eq, add_comm, Function.iterate_add_apply, Function.iterate_one, hu2_eq, hs2]
      have hp0 : redParent w K (redVId K (redVNode K u2) 0) =
          redVId K (redVNode K u2) (3 * K) := by
        unfold redParent
        rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
        simp [hv2ne0]
      rw [hp0, hsteps (3 * K - redVSlot K u1) (by omega)]
      have hsub : 3 * K - (3 * K - redVSlot K u1) = redVSlot K u1 := by omega
      rw [hsub, ← hvEq, ← hu1_eq]
    · have hv1' := redIsVertex_iff.1 hv1
      have hv2' := redIsVertex_iff.1 hv2
      obtain ⟨m, hm_pos, hiter_d⟩ := dyckIsProperAnc_implies_parent_iter T
        (redVNode K u1) (redVNode K u2)
        (redVNode_lt_of_lt_redMaxV hv1'.1) (redVNode_lt_of_lt_redMaxV hv2'.1)
        hv1'.2.1 hv2'.2.1 hanc
      change (dyckParent w)^[m] (redVNode K u2) = redVNode K u1 at hiter_d
      by_cases hs1_0 : redVSlot K u1 = 0
      · refine ⟨m * (3 * K + 1), ?_⟩
        rw [hiter_eq, hu2_eq, hs2,
          redParent_iter_mul hK m (redVNode K u2) (redVNode_lt_of_lt_redMaxV hv2'.1) hv2'.2.1,
          hiter_d, ← hs1_0, ← hu1_eq]
      · have hv1ne0 : redVNode K u1 ≠ 0 := by
          rcases hv1'.2.2 with h | h
          · exact h
          · exact absurd h hs1_0
        have hs1_le : redVSlot K u1 ≤ 3 * K := by
          have := redVSlot_lt K u1; unfold redSlotCount at this; omega
        have hsteps : ∀ t, t ≤ 3 * K - 1 →
            (redParent w K)^[t] (redVId K (redVNode K u1) (3 * K)) =
              redVId K (redVNode K u1) (3 * K - t) := by
          intro t; induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro htle
            rw [Function.iterate_succ_apply', iht (by omega)]
            unfold redParent
            have hslt : 3 * K - t < redSlotCount K := by unfold redSlotCount; omega
            rw [redVNode_redVId hslt, redVSlot_redVId hslt]
            have hne0 : 3 * K - t ≠ 0 := by omega
            have hne1 : 3 * K - t ≠ 1 := by omega
            simp only [hv1ne0, hne0, hne1, ↓reduceIte]
            congr 1
        refine ⟨(3 * K - redVSlot K u1) + 1 + m * (3 * K + 1), ?_⟩
        rw [hiter_eq, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_one, hu2_eq, hs2,
          redParent_iter_mul hK m (redVNode K u2) (redVNode_lt_of_lt_redMaxV hv2'.1) hv2'.2.1,
          hiter_d]
        have hp0 : redParent w K (redVId K (redVNode K u1) 0) =
            redVId K (redVNode K u1) (3 * K) := by
          unfold redParent
          rw [redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
          simp [hv1ne0]
        rw [hp0, hsteps (3 * K - redVSlot K u1) (by omega)]
        have hsub : 3 * K - (3 * K - redVSlot K u1) = redVSlot K u1 := by omega
        rw [hsub, ← hu1_eq]

/-- **Elimination-forest validity**: whenever `1 ≤ K` and `T.depth ≤ K`, the elimination forest
of `redBuildBinCSPTD` is valid for its Gaifman graph (with depth `3 * K ^ 2 + K`). -/
public theorem redBuildBinCSPTD_forest_isValidFor {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B L K ADom Alt : ℕ) {T : OrderedTree}
    (hK : 1 ≤ K) (hdepth : T.depth ≤ K) :
    let I := redBuildBinCSPTD M input S B L K ADom Alt T
    I.forest.IsValidFor I.csp.graph := by
  intro I
  set w := encOrderedTree T
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [mem_redBuild_vertices] at hu ⊢
    rw [redBuild_parentOf M input S B L K ADom Alt T hu]
    exact redParent_closed hK hu
  · intro u hu
    rw [mem_redBuild_vertices] at hu
    have hu' := redIsVertex_iff.1 hu
    set v := redVNode K u
    set s := redVSlot K u
    have hv_lt : v < w.length := redVNode_lt_of_lt_redMaxV hu'.1
    have hs_lt : s < redSlotCount K := redVSlot_lt K u
    obtain ⟨m, hm_lt, hiter_d⟩ := (dyckParent_valid_and_depth T).2 v hv_lt hu'.2.1
    change (dyckParent w)^[m] v = 0 at hiter_d
    have h0_vert : redIsVertex w K (redVId K 0 0) = true := by
      have h0_node : dyckIsNode w 0 = true := by
        cases T with
        | node cs =>
          change ((encOrderedTreeAux (.node cs))[0]? == some true) = true
          simp [encOrderedTreeAux_node]
      have h0_lt : 0 < w.length := by
        cases T with
        | node cs =>
          change 0 < (encOrderedTreeAux (.node cs)).length
          simp [encOrderedTreeAux_node]
      exact redIsVertex_redVId h0_lt (redSlotCount_pos K) h0_node (Or.inr rfl)
    have h0_fix : I.forest.parentOf (redVId K 0 0) = redVId K 0 0 := by
      rw [redBuild_parentOf M input S B L K ADom Alt T h0_vert]
      unfold redParent; rw [redVNode_redVId (redSlotCount_pos K)]; simp [redVId]
    have hu_eq : u = redVId K v s := (redVId_decomp K u).symm
    by_cases hs0 : s = 0
    · refine ⟨m * (3 * K + 1), ?_, ?_⟩
      · change m * (3 * K + 1) < 3 * K ^ 2 + K
        have h1 : m ≤ K - 1 := by omega
        have h2 : m * (3 * K + 1) ≤ (K - 1) * (3 * K + 1) := Nat.mul_le_mul_right _ h1
        have h3 : (K - 1) * (3 * K + 1) + (2 * K + 1) = 3 * K ^ 2 := by
          cases K with | zero => omega | succ K' => simp only [Nat.add_sub_cancel]; ring
        omega
      · rw [redBuild_parentOf_iter M input S B L K ADom Alt hK _ u hu, hu_eq, hs0,
          redParent_iter_mul hK m v hv_lt hu'.2.1, hiter_d, h0_fix]
    · have hvne0 : v ≠ 0 := by
        rcases hu'.2.2 with h | h
        · exact h
        · exact absurd h hs0
      have hm_pos : 1 ≤ m := by
        cases m with
        | zero => simp only [Function.iterate_zero, id_eq] at hiter_d; exact absurd hiter_d hvne0
        | succ m' => omega
      have hpar := (dyckParent_valid_and_depth T).1 v hv_lt hu'.2.1
      have hiter_p : (dyckParent w)^[m - 1] (dyckParent w v) = 0 := by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega]
        exact hiter_d
      refine ⟨(m - 1) * (3 * K + 1) + s, ?_, ?_⟩
      · change (m - 1) * (3 * K + 1) + s < 3 * K ^ 2 + K
        have hs_le : s ≤ 3 * K := by unfold redSlotCount at hs_lt; omega
        have hm_le : m - 1 ≤ K - 1 := by omega
        have h2 : (m - 1) * (3 * K + 1) ≤ (K - 1) * (3 * K + 1) := Nat.mul_le_mul_right _ hm_le
        have h3 : (K - 1) * (3 * K + 1) + (2 * K + 1) = 3 * K ^ 2 := by
          cases K with | zero => omega | succ K' => simp only [Nat.add_sub_cancel]; ring
        omega
      · rw [redBuild_parentOf_iter M input S B L K ADom Alt hK _ u hu, Function.iterate_add_apply,
          hu_eq, (redParent_iter_to_parent (w := w) hK hvne0).1 s (by omega)
            (by unfold redSlotCount at hs_lt; omega),
          redParent_iter_mul hK (m - 1) (dyckParent w v) hpar.1 hpar.2.1, hiter_p, h0_fix]
  · intro u1 _ u2 _ hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    rcases hadj.2 with he | he
    · rw [mem_redBuild_edges] at he
      exact Or.inl (redHasEdge_isAncestor M input S B L K ADom Alt hK he)
    · rw [mem_redBuild_edges] at he
      exact Or.inr (redHasEdge_isAncestor M input S B L K ADom Alt hK he)

end Papers.arxiv_2208_12543
