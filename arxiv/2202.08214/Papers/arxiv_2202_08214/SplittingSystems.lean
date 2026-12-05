module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.ProofSystems

import Papers.arxiv_2202_08214.AdditiveComb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Splitting DAG and Tree Proof Systems (`LinDags`, `BinDags`, `BinRegDags`, `LinTrees`)

This module formalizes the splitting-based refutation systems of Section 3 (`gacr.tex:490-548`)
and the trivial exponential `BinRegDags` upper bound (`gacr.tex:188-191`) of arXiv:2202.08214:

1. **`LinDag` and `LinDag.IsBinDag`** (`gacr.tex:492-509`, Definition `\ref{binDagsDef}`):
   DAG refutations splitting on arbitrary linear forms (`LinDags^(p)`) and the variable-splitting
   restriction (`BinDags^(p)`).
2. **`BinRegDag` and `exists_binRegDag_size_le`** (`gacr.tex:511-523`, `188-191`): regular binary
   splitting DAGs (`BinRegDags^(p)`) with the constructive `2 ^ (n + 1) - 1` upper bound.
3. **`LinTree`** (`gacr.tex:527-535`, Definition `\ref{linTreesDef}`): linear splitting trees
   (`LinTrees^(p)`), size, leaf count, and soundness.
4. **Proposition `\ref{peqT}` (`gacr.tex:541-543`)**: bidirectional polynomial-size equivalence
   between `LinTrees^(p)` and tree-like `Res(lin^≠_{𝔽_p})` (`linTree_of_treeResLinNeq`,
   `treeResLinNeq_of_linTree`).

The DAG equivalence Proposition `\ref{peq}` is proved in `SplittingDagsEquiv.lean`.
-/

public section

namespace Papers.arxiv_2202_08214

open Finset

/-! ### `LinDags^(p)` and `BinDags^(p)` (`gacr.tex:492-509`) -/

/-- A `LinDags^(p)` refutation of a 0-1 unsatisfiable finite linear system `F` over `ZMod p`
(`gacr.tex:492-504`). Acyclicity is witnessed by a strictly decreasing topological ranking. -/
structure LinDag (p n : ℕ) (F : Finset (LinEq p n)) where
  /-- Number of vertices in the DAG. -/
  numNodes : ℕ
  /-- System of linear equations `F_v` labeling each node `v`. -/
  sys : Fin numNodes → Finset (LinEq p n)
  /-- Every node system `F_v` is 0-1 unsatisfiable. -/
  sys_boolUnsat : ∀ v, ¬ BoolSatSet (sys v : Set (LinEq p n))
  /-- Distinguished root node. -/
  root : Fin numNodes
  /-- The root is labeled with `F`. -/
  root_sys : sys root = F
  /-- Splitting linear form (`none` for terminal leaves, `some f` for splitting nodes). -/
  splitForm : Fin numNodes → Option (Fin n → ZMod p)
  /-- Outgoing child `v_a` along edge `f_v = a` (`a ∈ f_v({0, 1}^n)`). -/
  children : Fin numNodes → ZMod p → Fin numNodes
  /-- Topological rank strictly decreasing along every directed edge (ensuring acyclicity). -/
  topo : Fin numNodes → ℕ
  /-- Every edge strictly decreases `topo`. -/
  topo_lt : ∀ v f a, splitForm v = some f → a ∈ boolImage p f → topo (children v a) < topo v
  /-- Span condition `⟨F_{v_a}, f_v = a⟩ ≤ ⟨F_v, f_v = a⟩` on every edge (`gacr.tex:501`). -/
  edge_span : ∀ v f a, splitForm v = some f → a ∈ boolImage p f →
    Submodule.span (ZMod p) (insert (LinEq.mk f a) (sys (children v a)) : Set (LinEq p n)) ≤
      Submodule.span (ZMod p) (insert (LinEq.mk f a) (sys v) : Set (LinEq p n))
  /-- Terminal leaf condition: `F_v` has no solution over `(ZMod p)^n` (`gacr.tex:502`). -/
  leaf_fieldUnsat : ∀ v, splitForm v = none → ¬ FieldSat (sys v : Set (LinEq p n))

/-- Size (number of nodes) of a `LinDags^(p)` refutation. -/
def LinDag.size {p n : ℕ} {F : Finset (LinEq p n)} (T : LinDag p n F) : ℕ :=
  T.numNodes

theorem LinDag.size_eq {p n : ℕ} {F : Finset (LinEq p n)} (T : LinDag p n F) :
    T.size = T.numNodes := by rfl

/-- Definition `\ref{binDagsDef}` (`gacr.tex:506-509`): a `BinDags^(p)` refutation is a
`LinDags^(p)` refutation in which every splitting node splits on a single variable `x_i`. -/
def LinDag.IsBinDag {p n : ℕ} {F : Finset (LinEq p n)} (T : LinDag p n F) : Prop :=
  ∀ v f, T.splitForm v = some f → ∃ i : Fin n, f = Pi.single i 1

theorem LinDag.isBinDag_iff {p n : ℕ} {F : Finset (LinEq p n)} (T : LinDag p n F) :
    T.IsBinDag ↔ ∀ v f, T.splitForm v = some f → ∃ i : Fin n, f = Pi.single i 1 := Iff.rfl

/-! ### `BinRegDags^(p)` (`gacr.tex:511-523`) and exponential upper bound (`gacr.tex:188-191`) -/

/-- A `BinRegDags^(p)` refutation of a 0-1 unsatisfiable finite linear system `F` over `ZMod p`
(`gacr.tex:511-523`): every internal node splits on a single variable `x_v ∈ {0, 1}` with
`⟨F_{v_b}⟩ ≤ ⟨F_v⟩|_{x_v ← b}`. -/
structure BinRegDag (p n : ℕ) (F : Finset (LinEq p n)) where
  /-- Number of vertices in the DAG. -/
  numNodes : ℕ
  /-- System of linear equations `F_v` labeling each node `v`. -/
  sys : Fin numNodes → Finset (LinEq p n)
  /-- Every node system `F_v` is 0-1 unsatisfiable. -/
  sys_boolUnsat : ∀ v, ¬ BoolSatSet (sys v : Set (LinEq p n))
  /-- Distinguished root node. -/
  root : Fin numNodes
  /-- The root is labeled with `F`. -/
  root_sys : sys root = F
  /-- Splitting variable (`none` for terminal leaves, `some i` for splitting nodes). -/
  splitVar : Fin numNodes → Option (Fin n)
  /-- Outgoing children `v_0` (`false`) and `v_1` (`true`). -/
  child : Fin numNodes → Bool → Fin numNodes
  /-- Topological rank strictly decreasing along every directed edge. -/
  topo : Fin numNodes → ℕ
  /-- Every edge strictly decreases `topo`. -/
  topo_lt : ∀ v i b, splitVar v = some i → topo (child v b) < topo v
  /-- Restriction condition `⟨F_{v_b}⟩ ≤ ⟨F_v⟩|_{x_v ← b}` (`gacr.tex:520`). -/
  edge_restrict : ∀ v i b, splitVar v = some i →
    Submodule.span (ZMod p) (sys (child v b) : Set (LinEq p n)) ≤
      (Submodule.span (ZMod p) (sys v : Set (LinEq p n))).map
        (LinEq.restrictLin (PartialAssign.setCoord (PartialAssign.empty n) i b))
  /-- Terminal leaf condition: `F_v` has no solution over `(ZMod p)^n` (`gacr.tex:521`). -/
  leaf_fieldUnsat : ∀ v, splitVar v = none → ¬ FieldSat (sys v : Set (LinEq p n))

/-- Size (number of nodes) of a `BinRegDags^(p)` refutation. -/
def BinRegDag.size {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F) : ℕ :=
  T.numNodes

theorem BinRegDag.size_eq {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F) :
    T.size = T.numNodes := by rfl

/-- Trivial exponential upper bound (`gacr.tex:188-191`): every 0-1 unsatisfiable finite linear
system `F` in `n` variables admits a `BinRegDags^(p)` refutation of size `2 ^ (n + 1) - 1`. -/
theorem exists_binRegDag_size_le {p n : ℕ} (F : Finset (LinEq p n))
    (hunsat : ¬ BoolSatSet (F : Set (LinEq p n))) :
    ∃ T : BinRegDag p n F, T.size ≤ 2 ^ (n + 1) - 1 := by
  classical
  let Node := Σ k : Fin (n + 1), Fin k.1 → Bool
  have hcard : Fintype.card Node = 2 ^ (n + 1) - 1 := by
    rw [Fintype.card_sigma]
    have hsum : ∀ m : ℕ, (∑ k : Fin m, 2 ^ k.1) + 1 = 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
    have h1 : (∑ k : Fin (n + 1), Fintype.card (Fin k.1 → Bool)) =
        ∑ k : Fin (n + 1), 2 ^ k.1 := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [h1]
    have h2 := hsum (n + 1)
    omega
  let eNode : Fin (2 ^ (n + 1) - 1) ≃ Node := (Fintype.equivFinOfCardEq hcard).symm
  let assignOf : Node → PartialAssign n := fun ⟨k, bits⟩ i ↦
    if h : i.1 < k.1 then some (bits ⟨i.1, h⟩) else none
  let sysNode : Node → Finset (LinEq p n) := fun q ↦ F.image (LinEq.restrictLin (assignOf q))
  let rootNode : Node := ⟨⟨0, Nat.zero_lt_succ n⟩, Fin.elim0⟩
  have hroot_assign : assignOf rootNode = PartialAssign.empty n := by
    funext i; simp [assignOf, rootNode]
  have hroot_sys : sysNode rootNode = F := by
    ext e
    simp [sysNode, hroot_assign]
  let splitNode : Node → Option (Fin n) := fun ⟨k, _⟩ ↦
    if h : k.1 < n then some ⟨k.1, h⟩ else none
  let childNode : Node → Bool → Node := fun ⟨k, bits⟩ b ↦
    if h : k.1 < n then
      ⟨⟨k.1 + 1, by omega⟩, fun j ↦ if hj : j.1 < k.1 then bits ⟨j.1, hj⟩ else b⟩
    else ⟨k, bits⟩
  have hchild_assign : ∀ (q : Node) (i : Fin n) (b : Bool), splitNode q = some i →
      assignOf (childNode q b) = (assignOf q).setCoord i b := by
    rintro ⟨k, bits⟩ i b hsp
    have hk : k.1 < n := by
      by_contra hnot; simp [splitNode, hnot] at hsp
    have hi : i = ⟨k.1, hk⟩ := by
      simpa [splitNode, hk] using hsp.symm
    subst hi
    funext j
    simp only [childNode, hk, ↓reduceDIte, assignOf, PartialAssign.setCoord_apply]
    by_cases hj : j = ⟨k.1, hk⟩
    · subst hj
      simp
    · have hj_ne : j.1 ≠ k.1 := fun h ↦ hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      by_cases hlt : j.1 < k.1
      · have hlt' : j.1 < k.1 + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ j.1 < k.1 + 1 := by omega
        simp [hlt, hlt']
  have hchild_restrict : ∀ (q : Node) (i : Fin n) (b : Bool) (e : LinEq p n),
      splitNode q = some i →
      LinEq.restrictLin (assignOf (childNode q b)) e =
        LinEq.restrictLin (PartialAssign.setCoord (PartialAssign.empty n) i b)
          (LinEq.restrictLin (assignOf q) e) := by
    intro q i b e hsp
    rcases q with ⟨k, bits⟩
    have hk : k.1 < n := by by_contra hnot; simp [splitNode, hnot] at hsp
    have hi : i = ⟨k.1, hk⟩ := by simpa [splitNode, hk] using hsp.symm
    rw [hchild_assign ⟨k, bits⟩ i b hsp]
    have hnone : assignOf ⟨k, bits⟩ i = none := by
      subst hi; simp [assignOf]
    exact (LinEq.restrictLin_comp_setCoord (Or.inl hnone) e).symm
  have hboolUnsat_node : ∀ q : Node, ¬ BoolSatSet (sysNode q : Set (LinEq p n)) := by
    intro q hsat
    obtain ⟨x, hx⟩ := (boolSatSet_iff _).mp hsat
    apply hunsat
    rw [boolSatSet_iff]
    refine ⟨(assignOf q).extend x, fun e he ↦ ?_⟩
    have hmem : LinEq.restrictLin (assignOf q) e ∈ sysNode q :=
      Finset.mem_image.mpr ⟨e, he, rfl⟩
    exact (LinEq.boolSat_restrictLin_extend_iff (assignOf q) x e).mp (hx _ hmem)
  have hleaf_unsat : ∀ q : Node, splitNode q = none →
      ¬ FieldSat (sysNode q : Set (LinEq p n)) := by
    rintro ⟨k, bits⟩ hsp hsat
    obtain ⟨y, hy⟩ := (fieldSat_iff _).mp hsat
    have hk_eq : k.1 = n := by
      have hnot : ¬ k.1 < n := by
        intro hlt; simp [splitNode, hlt] at hsp
      omega
    let x : Fin n → Bool := fun i ↦ bits ⟨i.1, by omega⟩
    have hx_ag : (assignOf ⟨k, bits⟩).Agrees x := by
      rw [PartialAssign.agrees_iff]
      intro i b hb
      have hi : i.1 < k.1 := by omega
      simp only [assignOf, hi, ↓reduceDIte, Option.some.injEq] at hb
      simpa [x] using hb
    apply hunsat
    rw [boolSatSet_iff]
    refine ⟨x, fun e he ↦ ?_⟩
    have hmem : LinEq.restrictLin (assignOf ⟨k, bits⟩) e ∈ sysNode ⟨k, bits⟩ :=
      Finset.mem_image.mpr ⟨e, he, rfl⟩
    have hsat_y := (LinEq.eval_iff _ _).mp (hy _ hmem)
    have hcoeff0 : (LinEq.restrictLin (assignOf ⟨k, bits⟩) e).coeff = 0 := by
      funext i
      have hi : i.1 < k.1 := by omega
      simp [assignOf, hi]
    have hrhs0 : (LinEq.restrictLin (assignOf ⟨k, bits⟩) e).rhs = 0 := by
      rw [LinEq.evalForm_eq_sum, hcoeff0] at hsat_y
      simpa using hsat_y.symm
    have he_sat : (LinEq.restrictLin (assignOf ⟨k, bits⟩) e).BoolSat x := by
      rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum, hcoeff0, hrhs0]
      simp
    have hext : (assignOf ⟨k, bits⟩).extend x = x := PartialAssign.extend_eq_self_of_agrees hx_ag
    rw [← hext]
    exact (LinEq.boolSat_restrictLin_extend_iff (assignOf ⟨k, bits⟩) x e).mp he_sat
  refine ⟨{
    numNodes := 2 ^ (n + 1) - 1
    sys := fun v ↦ sysNode (eNode v)
    sys_boolUnsat := fun v ↦ hboolUnsat_node (eNode v)
    root := eNode.symm rootNode
    root_sys := by simpa using hroot_sys
    splitVar := fun v ↦ splitNode (eNode v)
    child := fun v b ↦ eNode.symm (childNode (eNode v) b)
    topo := fun v ↦ n - (eNode v).1.1
    topo_lt := fun v i b hsp ↦ by
      rcases hv : eNode v with ⟨k, bits⟩
      rw [hv] at hsp
      have hk : k.1 < n := by by_contra hnot; simp [splitNode, hnot] at hsp
      simp only [Equiv.apply_symm_apply, childNode, hk, ↓reduceDIte]
      omega
    edge_restrict := fun v i b hsp ↦ by
      rw [Submodule.span_le]
      rintro u hu
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp (by simpa [sysNode] using hu)
      rw [hchild_restrict (eNode v) i b e hsp]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (Finset.mem_image.mpr ⟨e, heF, rfl⟩))
    leaf_fieldUnsat := fun v hsp ↦ hleaf_unsat (eNode v) hsp
  }, le_rfl⟩

/-! ### `LinTrees^(p)` (`gacr.tex:527-535`, Definition `\ref{linTreesDef}`) -/

/-- A `LinTrees^(p)` splitting tree (`gacr.tex:527-535`): every internal node queries a linear form
`f` and branches over all `a ∈ f({0, 1}^n)`. -/
inductive LinTree (p n : ℕ) : Type where
  /-- Terminal leaf node. -/
  | leaf : LinTree p n
  /-- Internal splitting node labeled by linear form `f` with children indexed by `f({0, 1}^n)`. -/
  | branch (f : Fin n → ZMod p) (children : ∀ a ∈ boolImage p f, LinTree p n) : LinTree p n

namespace LinTree

/-- Predicate that a `LinTree` is a valid `LinTrees^(p)` refutation of `F` (`gacr.tex:533`): a node
is a leaf iff `F ∪ G` has no solution over `(ZMod p)^n`. -/
def IsRefutation {p n : ℕ} : Set (LinEq p n) → LinTree p n → Prop
  | F, .leaf => ¬ FieldSat F
  | F, .branch f ch =>
      FieldSat F ∧ ∀ a (ha : a ∈ boolImage p f), IsRefutation (insert (LinEq.mk f a) F) (ch a ha)

/-- Total number of nodes (size) of a `LinTree`. -/
def size {p n : ℕ} : LinTree p n → ℕ
  | .leaf => 1
  | .branch f ch => 1 + ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size

/-- Number of leaves of a `LinTree`. -/
def leafCount {p n : ℕ} : LinTree p n → ℕ
  | .leaf => 1
  | .branch f ch => ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).leafCount

@[simp] theorem isRefutation_leaf {p n : ℕ} (F : Set (LinEq p n)) :
    (LinTree.leaf : LinTree p n).IsRefutation F ↔ ¬ FieldSat F := Iff.rfl

theorem isRefutation_branch {p n : ℕ} (F : Set (LinEq p n)) (f : Fin n → ZMod p)
    (ch : ∀ a ∈ boolImage p f, LinTree p n) :
    (LinTree.branch f ch).IsRefutation F ↔
      FieldSat F ∧ ∀ a (ha : a ∈ boolImage p f), (ch a ha).IsRefutation (insert (LinEq.mk f a) F) :=
  Iff.rfl

@[simp] theorem size_leaf {p n : ℕ} : (LinTree.leaf : LinTree p n).size = 1 := by rfl

@[simp] theorem size_branch {p n : ℕ} (f : Fin n → ZMod p)
    (ch : ∀ a ∈ boolImage p f, LinTree p n) :
    (LinTree.branch f ch).size = 1 + ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size := by rfl

@[simp] theorem leafCount_leaf {p n : ℕ} : (LinTree.leaf : LinTree p n).leafCount = 1 := by rfl

@[simp] theorem leafCount_branch {p n : ℕ} (f : Fin n → ZMod p)
    (ch : ∀ a ∈ boolImage p f, LinTree p n) :
    (LinTree.branch f ch).leafCount = ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).leafCount := by rfl

theorem leafCount_le_size {p n : ℕ} : ∀ T : LinTree p n, T.leafCount ≤ T.size
  | .leaf => le_rfl
  | .branch f ch => by
    simp only [leafCount, size]
    have hsum : ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).leafCount ≤
        ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size :=
      Finset.sum_le_sum fun a _ ↦ leafCount_le_size (ch a.1 a.2)
    omega

/-- Soundness of `LinTrees^(p)`: any valid `LinTree` refutation certifies that `F` is 0-1
unsatisfiable. -/
theorem sound {p n : ℕ} : ∀ {T : LinTree p n} {F : Set (LinEq p n)},
    T.IsRefutation F → ¬ BoolSatSet F
  | .leaf, F, hF, hsat => by
    obtain ⟨x, hx⟩ := (boolSatSet_iff F).mp hsat
    exact hF ((fieldSat_iff F).mpr ⟨boolVec p x,
      fun e he ↦ (LinEq.eval_iff _ _).mpr ((LinEq.boolSat_iff _ _).mp (hx e he))⟩)
  | .branch f ch, F, ⟨_, hch⟩, hsat => by
    obtain ⟨x, hx⟩ := (boolSatSet_iff F).mp hsat
    let a : ZMod p := ∑ i : Fin n, f i * boolVec p x i
    have ha : a ∈ boolImage p f := (mem_boolImage_iff f a).mpr ⟨x, rfl⟩
    refine sound (hch a ha) ((boolSatSet_iff _).mpr ⟨x, ?_⟩)
    rintro e (rfl | he)
    · simp [LinEq.boolSat_iff, LinEq.evalForm_eq_sum, a]
    · exact hx e he

/-- Monotonicity / trimming: a `LinTree` refutation of `F₁` trims to a `LinTree` refutation of any
`F₂` with `⟨F₁⟩ ≤ ⟨F₂⟩` without increasing size. -/
noncomputable def trim {p n : ℕ} : ∀ (T : LinTree p n) (F₁ F₂ : Set (LinEq p n)),
    T.IsRefutation F₁ →
    Submodule.span (ZMod p) F₁ ≤ Submodule.span (ZMod p) F₂ →
    {T' : LinTree p n // T'.IsRefutation F₂ ∧ T'.size ≤ T.size}
  | .leaf, F₁, F₂, hF₁, hspan =>
    ⟨.leaf, fun hsat₂ ↦ hF₁ (by
      rw [← fieldSat_span_iff] at hsat₂ ⊢
      obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat₂
      exact (fieldSat_iff _).mpr ⟨x, fun e he ↦ hx e (hspan he)⟩), le_rfl⟩
  | .branch f ch, F₁, F₂, ⟨_, hch⟩, hspan => by
    classical
    by_cases hsat₂ : FieldSat F₂
    · let ch' : ∀ a (ha : a ∈ boolImage p f),
          {T' : LinTree p n // T'.IsRefutation (insert (LinEq.mk f a) F₂) ∧
            T'.size ≤ (ch a ha).size} := fun a ha ↦
        trim (ch a ha) (insert (LinEq.mk f a) F₁) (insert (LinEq.mk f a) F₂) (hch a ha) (by
          rw [Submodule.span_le]
          rintro e (rfl | he)
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.span_mono (Set.subset_insert _ _) (hspan (Submodule.subset_span he)))
      refine ⟨.branch f (fun a ha ↦ (ch' a ha).1), ⟨hsat₂, fun a ha ↦ (ch' a ha).2.1⟩, ?_⟩
      simp only [size]
      have hsum : ∑ a ∈ (boolImage p f).attach, ((ch' a.1 a.2).1).size ≤
          ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size :=
        Finset.sum_le_sum fun a _ ↦ (ch' a.1 a.2).2.2
      omega
    · refine ⟨.leaf, hsat₂, ?_⟩
      simp only [size]
      omega

end LinTree

/-! ### Proposition `\ref{peqT}` (`gacr.tex:541-543`): `LinTrees^(p)` ↔ tree-like `Res(lin^≠)` -/

/-- Helper: tree-like `Res(lin^≠)` derivation of `C ∪ S` from `insert e C` whenever `e ∈ ⟨S⟩`. -/
private theorem treeResLinNeq_expandSpan {p n : ℕ} [NeZero p]
    {Φ : Set (ResLinNeqClause p n)} {C : ResLinNeqClause p n}
    (S : Finset (LinEq p n)) (e : LinEq p n)
    (he : e ∈ Submodule.span (ZMod p) (S : Set (LinEq p n)))
    (d : TreeResLinNeqDeriv Φ (insert e C)) :
    ∃ d' : TreeResLinNeqDeriv Φ (S ∪ C), d'.size ≤ d.size + S.card + 1 := by
  classical
  have hrep : ∃ c : LinEq p n → ZMod p, e = ∑ s ∈ S, c s • s := by
    rw [Submodule.mem_span_finset] at he
    obtain ⟨c, -, hsum⟩ := he
    exact ⟨c, hsum.symm⟩
  obtain ⟨c, hc⟩ := hrep
  have haux : ∀ (T : Finset (LinEq p n)) (R : ResLinNeqClause p n)
      (d0 : TreeResLinNeqDeriv Φ (insert (∑ s ∈ T, c s • s) R)),
      ∃ d' : TreeResLinNeqDeriv Φ (T ∪ R), d'.size ≤ d0.size + T.card + 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro R d0
      have hsum0 : insert (∑ s ∈ (∅ : Finset (LinEq p n)), c s • s) R = insert 0 R := by simp
      have hemp : (∅ : Finset (LinEq p n)) ∪ R = R := Finset.empty_union R
      refine ⟨hemp.symm ▸ TreeResLinNeqDeriv.simplify (hsum0 ▸ d0), ?_⟩
      rw [TreeResLinNeqDeriv.size_cast hemp.symm, TreeResLinNeqDeriv.size_simplify,
        TreeResLinNeqDeriv.size_cast hsum0]
      simp; omega
    | @insert s T' hs ihT =>
      intro R d0
      have hsum_ins : ∑ t ∈ insert s T', c t • t = (∑ t ∈ T', c t • t) + c s • s := by
        rw [Finset.sum_insert hs, add_comm]
      have hlin : (∑ t ∈ insert s T', c t • t) + (-c s) • s = ∑ t ∈ T', c t • t := by
        rw [hsum_ins, neg_smul, add_assoc, add_neg_cancel, add_zero]
      have hcast1 : insert ((∑ t ∈ insert s T', c t • t) + (-c s) • s) (insert s R) =
          insert (∑ t ∈ T', c t • t) (insert s R) := by rw [hlin]
      let d1 : TreeResLinNeqDeriv Φ (insert (∑ t ∈ T', c t • t) (insert s R)) :=
        hcast1 ▸ TreeResLinNeqDeriv.linComb (∑ t ∈ insert s T', c t • t) s (-c s) d0
      obtain ⟨d2, hd2⟩ := ihT (insert s R) d1
      have hunion : T' ∪ insert s R = insert s T' ∪ R := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨hunion ▸ d2, ?_⟩
      have hsz1 : d1.size = 1 + d0.size := by
        dsimp only [d1]
        rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_linComb]
      rw [TreeResLinNeqDeriv.size_cast, Finset.card_insert_of_notMem hs]
      omega
  have hcast0 : insert e C = insert (∑ s ∈ S, c s • s) C := by rw [hc]
  obtain ⟨d', hd'⟩ := haux S C (hcast0 ▸ d)
  rw [TreeResLinNeqDeriv.size_cast] at hd'
  exact ⟨d', hd'⟩

/-- Tree-like `Res(lin^≠)` derivation of `{f ≠ a}` for `a ∉ boolImage p f` of constant size
satisfying `d.size + p + 1 ≤ (p + 3) * 2 ^ k` when `hammingNorm f ≤ k`. -/
noncomputable def treeResLinNeq_notMem_boolImage {p n : ℕ} [Fact p.Prime]
    (Φ : Set (ResLinNeqClause p n)) :
    ∀ (k : ℕ) (f : Fin n → ZMod p), hammingNorm f ≤ k → ∀ a : ZMod p, a ∉ boolImage p f →
    {d : TreeResLinNeqDeriv Φ {LinEq.mk f a} // d.size + p + 1 ≤ (p + 3) * 2 ^ k}
  | 0, f, hk, a, ha => by
    have hf0 : f = 0 := hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hf0
    have ha0 : a ≠ 0 := by
      intro h0; subst h0; exact ha (zero_mem_boolImage 0)
    have hconst : ({LinEq.constEq a} : ResLinNeqClause p n) = {LinEq.mk 0 a} := by
      rw [LinEq.constEq_eq_mk]
    refine ⟨hconst ▸ TreeResLinNeqDeriv.constAxiom a ha0, ?_⟩
    rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_constAxiom]
    simp; omega
  | k + 1, f, hk, a, ha => by
    classical
    by_cases hle : hammingNorm f ≤ k
    · obtain ⟨d, hd⟩ := treeResLinNeq_notMem_boolImage Φ k f hle a ha
      refine ⟨d, hd.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))⟩
    · have hpos : 0 < hammingNorm f := by omega
      have hex : ∃ i : Fin n, f i ≠ 0 := by
        by_contra hall; push Not at hall
        have hf0 : f = 0 := funext hall
        rw [hf0, hammingNorm_zero] at hpos; omega
      let i₀ := Classical.choose hex
      have hi₀ : f i₀ ≠ 0 := Classical.choose_spec hex
      let f' : Fin n → ZMod p := Function.update f i₀ 0
      have hf'_eq : f = f' + f i₀ • Pi.single i₀ (1 : ZMod p) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [f']
        · simp [f', hj]
      have hwt' : hammingNorm f' ≤ k := by
        have hcard : hammingNorm f' + 1 = hammingNorm f := by
          simp only [hammingNorm]
          have hfilt : (Finset.univ.filter fun j : Fin n ↦ f' j ≠ 0) =
              (Finset.univ.filter fun j : Fin n ↦ f j ≠ 0).erase i₀ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f']
            by_cases hj : j = i₀
            · subst hj; simp
            · simp [hj]
          rw [hfilt]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
        omega
      have ha0 : a ∉ boolImage p f' := by
        intro hmem
        obtain ⟨x, hx⟩ := (mem_boolImage_iff f' a).mp hmem
        apply ha
        rw [mem_boolImage_iff]
        refine ⟨Function.update x i₀ false, ?_⟩
        rw [← hx]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i₀
        · subst hj; simp [f', boolVec_apply]
        · simp [f', hj, boolVec_apply]
      have ha1 : a - f i₀ ∉ boolImage p f' := by
        intro hmem
        obtain ⟨x, hx⟩ := (mem_boolImage_iff f' (a - f i₀)).mp hmem
        apply ha
        rw [mem_boolImage_iff]
        refine ⟨Function.update x i₀ true, ?_⟩
        have hsum : (∑ j : Fin n, f j * boolVec p (Function.update x i₀ true) j) =
            (∑ j : Fin n, f' j * boolVec p x j) + f i₀ := by
          conv_lhs => rw [hf'_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = i₀
            · subst hj
              have hf'0 : f' i₀ = 0 := Function.update_self i₀ 0 f
              simp [hf'0]
            · simp [f', hj, boolVec_apply]
          · rw [Finset.sum_eq_single i₀]
            · simp [boolVec_apply]
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
        rw [hsum, hx]
        ring
      obtain ⟨d0, hd0⟩ := treeResLinNeq_notMem_boolImage Φ k f' hwt' a ha0
      obtain ⟨d1, hd1⟩ := treeResLinNeq_notMem_boolImage Φ k f' hwt' (a - f i₀) ha1
      -- Build the `p` premises for Resolution on `x_{i₀}`.
      let Cs : ZMod p → ResLinNeqClause p n := fun b ↦
        if b = 0 ∨ b = 1 then {LinEq.mk f a} else ∅
      have hbiUnion : Finset.univ.biUnion Cs = {LinEq.mk f a} := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cs, Finset.mem_singleton]
        constructor
        · rintro ⟨b, hb⟩
          split_ifs at hb with h
          · simpa using hb
          · exact absurd hb (Finset.notMem_empty _)
        · rintro rfl
          exact ⟨0, by simp⟩
      let pre : ∀ b : ZMod p,
          {t : TreeResLinNeqDeriv Φ (insert (LinEq.mk (Pi.single i₀ 1) b) (Cs b)) //
            t.size ≤ if b = 0 then d0.size + 1 else if b = 1 then d1.size + 1 else 1} := fun b ↦
        if hb0 : b = 0 then by
          subst hb0
          have hlin : LinEq.mk f' a + f i₀ • LinEq.varEq i₀ 0 = LinEq.mk f a := by
            ext j
            · simp only [LinEq.add_coeff, LinEq.smul_coeff, LinEq.varEq_coeff, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              exact (congrFun hf'_eq j).symm
            · simp
          have hcomm : insert (LinEq.mk f a) (insert (LinEq.varEq i₀ 0) ∅) =
              insert (LinEq.mk (Pi.single i₀ 1) 0) (Cs 0) := by
            rw [LinEq.varEq_eq_mk]
            simp [Cs, Finset.pair_comm]
          let d0' : TreeResLinNeqDeriv Φ (insert (LinEq.mk f' a) ∅) := d0
          let t0 := TreeResLinNeqDeriv.linComb (C := ∅) (LinEq.mk f' a)
            (LinEq.varEq i₀ 0) (f i₀) d0'
          have heq_t : insert (LinEq.mk f' a + f i₀ • LinEq.varEq i₀ 0)
              (insert (LinEq.varEq i₀ 0) ∅) = insert (LinEq.mk (Pi.single i₀ 1) 0) (Cs 0) := by
            rw [hlin, hcomm]
          refine ⟨heq_t ▸ t0, ?_⟩
          have hsz : (heq_t ▸ t0).size = 1 + d0.size :=
            (TreeResLinNeqDeriv.size_cast heq_t t0).trans
              (TreeResLinNeqDeriv.size_linComb (LinEq.mk f' a) (LinEq.varEq i₀ 0) (f i₀) d0')
          rw [hsz]; simp; omega
        else if hb1 : b = 1 then by
          subst hb1
          have hlin : LinEq.mk f' (a - f i₀) + f i₀ • LinEq.varEq i₀ 1 = LinEq.mk f a := by
            ext j
            · simp only [LinEq.add_coeff, LinEq.smul_coeff, LinEq.varEq_coeff, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              exact (congrFun hf'_eq j).symm
            · simp
          have hcomm : insert (LinEq.mk f a) (insert (LinEq.varEq i₀ 1) ∅) =
              insert (LinEq.mk (Pi.single i₀ 1) 1) (Cs 1) := by
            rw [LinEq.varEq_eq_mk]
            simp [Cs, Finset.pair_comm]
          let d1' : TreeResLinNeqDeriv Φ (insert (LinEq.mk f' (a - f i₀)) ∅) := d1
          let t1 := TreeResLinNeqDeriv.linComb (C := ∅) (LinEq.mk f' (a - f i₀))
            (LinEq.varEq i₀ 1) (f i₀) d1'
          have heq_t : insert (LinEq.mk f' (a - f i₀) + f i₀ • LinEq.varEq i₀ 1)
              (insert (LinEq.varEq i₀ 1) ∅) = insert (LinEq.mk (Pi.single i₀ 1) 1) (Cs 1) := by
            rw [hlin, hcomm]
          refine ⟨heq_t ▸ t1, ?_⟩
          have hsz : (heq_t ▸ t1).size = 1 + d1.size :=
            (TreeResLinNeqDeriv.size_cast heq_t t1).trans
              (TreeResLinNeqDeriv.size_linComb (LinEq.mk f' (a - f i₀)) (LinEq.varEq i₀ 1)
                (f i₀) d1')
          rw [hsz]; simp [hb0]; omega
        else by
          have hCs : Cs b = ∅ := by simp [Cs, hb0, hb1]
          have heq_t : ({LinEq.varEq i₀ b} : ResLinNeqClause p n) =
              insert (LinEq.mk (Pi.single i₀ 1) b) (Cs b) := by
            rw [LinEq.varEq_eq_mk, hCs]; simp
          refine ⟨heq_t ▸ TreeResLinNeqDeriv.boolAxiom i₀ b hb0 hb1, ?_⟩
          rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_boolAxiom]
          simp [hb0, hb1]
      let res := TreeResLinNeqDeriv.resolution (Pi.single i₀ 1) Cs (fun b ↦ (pre b).1)
      refine ⟨hbiUnion ▸ res, ?_⟩
      rw [TreeResLinNeqDeriv.size_cast]
      dsimp only [res]
      rw [TreeResLinNeqDeriv.size_resolution]
      have hsum_le : ∑ b : ZMod p, ((pre b).1).size ≤ d0.size + d1.size + p := by
        calc ∑ b : ZMod p, ((pre b).1).size
            ≤ ∑ b : ZMod p, (if b = 0 then d0.size + 1 else if b = 1 then d1.size + 1 else 1) :=
              Finset.sum_le_sum fun b _ ↦ (pre b).2
          _ ≤ ∑ b : ZMod p, ((if b = 0 then d0.size else 0) + (if b = 1 then d1.size else 0) + 1) :=
              Finset.sum_le_sum fun b _ ↦ by split_ifs <;> omega
          _ = d0.size + d1.size + p := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
      have hpow : (p + 3) * 2 ^ (k + 1) = (p + 3) * 2 ^ k + (p + 3) * 2 ^ k := by ring
      omega

/-- Helper: resolve away a finite clause `R ⊆ F` from a `TreeResLinNeqDeriv` of `R ∪ C` using
the unit input axioms of `F`. -/
private theorem treeResLinNeq_elimAxioms {p n : ℕ} [NeZero p]
    {F : Finset (LinEq p n)} :
    ∀ (R : Finset (LinEq p n)), R ⊆ F →
    ∀ (C : ResLinNeqClause p n)
      (d : TreeResLinNeqDeriv (eqSetToResLinNeqClauses (F : Set (LinEq p n))) (R ∪ C)),
    ∃ d' : TreeResLinNeqDeriv (eqSetToResLinNeqClauses (F : Set (LinEq p n))) C,
      d'.size ≤ d.size + R.card * p := by
  classical
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ C d
    have hemp : (∅ : Finset (LinEq p n)) ∪ C = C := Finset.empty_union C
    refine ⟨hemp ▸ d, ?_⟩
    rw [TreeResLinNeqDeriv.size_cast]; simp
  | @insert e R' he ihR =>
    intro hsub C d
    have heF : e ∈ F := hsub (Finset.mem_insert_self _ _)
    have hR'_sub : R' ⊆ F := (Finset.subset_insert _ _).trans hsub
    let Φ := eqSetToResLinNeqClauses (F : Set (LinEq p n))
    let Cs : ZMod p → ResLinNeqClause p n := fun b ↦ if b = e.rhs then R' ∪ C else ∅
    have hbiU : Finset.univ.biUnion Cs = R' ∪ C := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cs]
      constructor
      · rintro ⟨b, hb⟩
        split_ifs at hb with h
        · exact hb
        · exact absurd hb (Finset.notMem_empty _)
      · intro hx; exact ⟨e.rhs, by simp [hx]⟩
    let pre : ∀ b : ZMod p,
        {t : TreeResLinNeqDeriv Φ (insert (LinEq.mk e.coeff b) (Cs b)) //
          t.size ≤ if b = e.rhs then d.size else 1} := fun b ↦
      if hb : b = e.rhs then by
        subst hb
        have heq : insert e R' ∪ C = insert (LinEq.mk e.coeff e.rhs) (Cs e.rhs) := by
          simp [Cs, Finset.insert_union]
        refine ⟨heq ▸ d, ?_⟩
        rw [TreeResLinNeqDeriv.size_cast]
        simp
      else by
        have hmem : ({LinEq.mk e.coeff b} : ResLinNeqClause p n) ∈ Φ :=
          (mem_eqSetToResLinNeqClauses_iff _ _).mpr ⟨e, heF, b, hb, rfl⟩
        have heq : ({LinEq.mk e.coeff b} : ResLinNeqClause p n) =
            insert (LinEq.mk e.coeff b) (Cs b) := by simp [Cs, hb]
        refine ⟨heq ▸ TreeResLinNeqDeriv.axiom_mem hmem, ?_⟩
        rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_axiom_mem]
        simp [hb]
    let d1 : TreeResLinNeqDeriv Φ (R' ∪ C) :=
      hbiU ▸ TreeResLinNeqDeriv.resolution e.coeff Cs (fun b ↦ (pre b).1)
    have hd1_size : d1.size ≤ d.size + p := by
      have hsz : d1.size = 1 + ∑ b : ZMod p, ((pre b).1).size := by
        dsimp [d1]
        rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_resolution]
      rw [hsz]
      have hsum : ∑ b : ZMod p, ((pre b).1).size ≤ d.size + (p - 1) := by
        calc ∑ b : ZMod p, ((pre b).1).size
            ≤ ∑ b : ZMod p, (if b = e.rhs then d.size else 1) :=
              Finset.sum_le_sum fun b _ ↦ (pre b).2
          _ = d.size + (Finset.univ.erase e.rhs).card := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.rhs)]
              simp only [↓reduceIte, add_right_inj]
              have hrest : ∀ b ∈ Finset.univ.erase e.rhs, (if b = e.rhs then d.size else 1) = 1 :=
                fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]
              rw [Finset.sum_congr rfl hrest]
              simp
          _ = d.size + (p - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ e.rhs), Finset.card_univ, ZMod.card]
      have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
      omega
    obtain ⟨d2, hd2⟩ := ihR hR'_sub C d1
    refine ⟨d2, ?_⟩
    rw [Finset.card_insert_of_notMem he, Nat.add_mul, one_mul]
    omega

/-- **Proposition `\ref{peqT}` (`gacr.tex:541-543`, forward direction)**: every tree-like
`Res(lin^≠_{𝔽_p})` refutation of `F` yields a `LinTrees^(p)` refutation of `F` of size at most
`3 * d.size`. -/
theorem linTree_of_treeResLinNeq {p n : ℕ} [NeZero p] {F : Set (LinEq p n)}
    (d : TreeResLinNeqRefutation (eqSetToResLinNeqClauses F)) :
    ∃ T : LinTree p n, T.IsRefutation F ∧ T.size ≤ 3 * d.size := by
  classical
  have hgen : ∀ {C : ResLinNeqClause p n}
      (t : TreeResLinNeqDeriv (eqSetToResLinNeqClauses F) C),
      ∃ T : LinTree p n, T.IsRefutation (F ∪ (C : Set (LinEq p n))) ∧ T.size ≤ 3 * t.size := by
    intro C t
    induction t with
    | @axiom_mem C hC =>
      obtain ⟨e, heF, b, hb, rfl⟩ := (mem_eqSetToResLinNeqClauses_iff F C).mp hC
      refine ⟨.leaf, fun hsat ↦ ?_, by simp⟩
      obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat
      have h1 := (LinEq.eval_iff _ _).mp (hx e (Or.inl heF))
      have h2 := (LinEq.eval_iff _ _).mp (hx (LinEq.mk e.coeff b) (Or.inr (by simp)))
      simp only [LinEq.evalForm_eq_sum] at h1 h2
      exact hb (h2.symm.trans h1)
    | boolAxiom i c hc0 hc1 =>
      by_cases hsat : FieldSat (F ∪ (({LinEq.varEq i c} : Finset (LinEq p n)) : Set (LinEq p n)))
      · refine ⟨.branch (Pi.single i 1) (fun _ _ ↦ .leaf), ⟨hsat, fun a ha hsat' ↦ ?_⟩, ?_⟩
        · obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat'
          have h1 := (LinEq.eval_iff _ _).mp (hx (LinEq.mk (Pi.single i 1) a) (Or.inl rfl))
          have h2 := (LinEq.eval_iff _ _).mp
            (hx (LinEq.varEq i c) (Or.inr (Or.inr (by simp))))
          have hxi1 : x i = a := by
            simpa [LinEq.evalForm_eq_sum, Pi.single_apply] using h1
          have hxi2 : x i = c := by simpa [LinEq.evalForm_varEq] using h2
          rw [boolImage_single] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha1
          · exact hc0 (hxi2.symm.trans hxi1)
          · rw [Finset.mem_singleton] at ha1; subst ha1
            exact hc1 (hxi2.symm.trans hxi1)
        · simp only [LinTree.size_branch, LinTree.size_leaf, TreeResLinNeqDeriv.size_boolAxiom,
            Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one, boolImage_single]
          have h2 : ({0, 1} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
          omega
      · exact ⟨.leaf, hsat, by simp⟩
    | constAxiom c hc0 =>
      refine ⟨.leaf, fun hsat ↦ ?_, by simp⟩
      obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat
      have h := (LinEq.eval_iff _ _).mp (hx (LinEq.constEq c) (Or.inr (by simp)))
      simp only [LinEq.evalForm_constEq, LinEq.constEq_rhs] at h
      exact hc0 h.symm
    | resolution f Cs pre ih =>
      by_cases hsat : FieldSat (F ∪ ((Finset.univ.biUnion Cs : Finset _) : Set (LinEq p n)))
      · have hch : ∀ a ∈ boolImage p f,
            ∃ T' : LinTree p n,
              T'.IsRefutation (insert (LinEq.mk f a) (F ∪ ((Finset.univ.biUnion Cs : Finset _) :
                Set (LinEq p n)))) ∧ T'.size ≤ 3 * (pre a).size := fun a _ ↦ by
          obtain ⟨T₀, hT₀, hsz₀⟩ := ih a
          let T' := T₀.trim
            (F ∪ ((insert (LinEq.mk f a) (Cs a) : Finset _) : Set (LinEq p n)))
            (insert (LinEq.mk f a) (F ∪ ((Finset.univ.biUnion Cs : Finset _) : Set (LinEq p n))))
            hT₀ (Submodule.span_mono fun e he ↦ by
              rcases he with heF | heC
              · exact Or.inr (Or.inl heF)
              · rcases Finset.mem_insert.mp (Finset.mem_coe.mp heC) with rfl | heCs
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Finset.mem_coe.mpr
                    (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, heCs⟩))))
          exact ⟨T'.1, T'.2.1, T'.2.2.trans hsz₀⟩
        choose ch hch_ref hch_sz using hch
        refine ⟨.branch f ch, ⟨hsat, hch_ref⟩, ?_⟩
        simp only [LinTree.size_branch, TreeResLinNeqDeriv.size_resolution]
        have hsum : ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size ≤
            ∑ a : ZMod p, 3 * (pre a).size := by
          calc ∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size
              ≤ ∑ a ∈ (boolImage p f).attach, 3 * (pre a.1).size :=
                Finset.sum_le_sum fun a _ ↦ hch_sz a.1 a.2
            _ = ∑ a ∈ boolImage p f, 3 * (pre a).size :=
                Finset.sum_attach (boolImage p f) (fun a ↦ 3 * (pre a).size)
            _ ≤ ∑ a : ZMod p, 3 * (pre a).size :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        rw [← Finset.mul_sum] at hsum
        omega
      · refine ⟨.leaf, hsat, ?_⟩
        simp only [LinTree.size_leaf, TreeResLinNeqDeriv.size_resolution]; omega
    | @simplify C d0 ih =>
      obtain ⟨T₀, hT₀, hsz₀⟩ := ih
      let T' := T₀.trim
        (F ∪ ((insert 0 C : Finset _) : Set (LinEq p n))) (F ∪ (C : Set (LinEq p n))) hT₀ (by
        rw [Submodule.span_le]
        rintro e (heF | heC)
        · exact Submodule.subset_span (Or.inl heF)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp heC) with rfl | heC'
          · exact Submodule.zero_mem _
          · exact Submodule.subset_span (Or.inr heC'))
      exact ⟨T'.1, T'.2.1, by
        simp only [TreeResLinNeqDeriv.size_simplify]; have := T'.2.2; omega⟩
    | @linComb C e₁ e₂ α d0 ih =>
      obtain ⟨T₀, hT₀, hsz₀⟩ := ih
      let T' := T₀.trim
        (F ∪ ((insert e₁ C : Finset _) : Set (LinEq p n)))
        (F ∪ ((insert (e₁ + α • e₂) (insert e₂ C) : Finset _) : Set (LinEq p n))) hT₀ (by
        rw [Submodule.span_le]
        rintro e (heF | heC)
        · exact Submodule.subset_span (Or.inl heF)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp heC) with rfl | heC'
          · have hsub : (e + α • e₂) - α • e₂ ∈ Submodule.span (ZMod p)
                (F ∪ ((insert (e + α • e₂) (insert e₂ C) : Finset _) : Set (LinEq p n))) :=
              Submodule.sub_mem _
                (Submodule.subset_span (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  (Or.inr (Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
            exact (show ∀ (x y : LinEq p n) (S : Submodule (ZMod p) (LinEq p n)),
                x = y → x ∈ S → y ∈ S from fun _ _ _ h hx ↦ h ▸ hx)
              _ _ _ (by abel) hsub
          · exact Submodule.subset_span (Or.inr (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heC')))))
      exact ⟨T'.1, T'.2.1, by
        simp only [TreeResLinNeqDeriv.size_linComb]; have := T'.2.2; omega⟩
  obtain ⟨T, hT, hsz⟩ := hgen d
  refine ⟨T, ?_, hsz⟩
  simpa using hT

/-- **Proposition `\ref{peqT}` (`gacr.tex:541-543`, reverse direction)**: every `LinTrees^(p)`
refutation `T` of a finite system `F` translates into a tree-like `Res(lin^≠_{𝔽_p})` refutation of
`F` of size polynomial in `T.size`, `F.card`, and the constant `p * 2 ^ p` (for fixed prime `p`). -/
theorem treeResLinNeq_of_linTree {p n : ℕ} [Fact p.Prime] {F : Finset (LinEq p n)}
    (T : LinTree p n) (hT : T.IsRefutation (F : Set (LinEq p n))) :
    ∃ d : TreeResLinNeqRefutation (eqSetToResLinNeqClauses (F : Set (LinEq p n))),
      d.size ≤ T.size * (F.card + T.size + p * (p + 3) * 2 ^ p + 3) + F.card * p := by
  classical
  let Φ := eqSetToResLinNeqClauses (F : Set (LinEq p n))
  have hbuild : ∀ (U : LinTree p n) (G : Finset (LinEq p n)),
      U.IsRefutation ((F ∪ G : Finset (LinEq p n)) : Set (LinEq p n)) →
      ∃ d : TreeResLinNeqDeriv Φ (F ∪ G),
        d.size ≤ U.size * (F.card + G.card + U.size + p * (p + 3) * 2 ^ p + 3) := by
    intro U
    induction U with
    | leaf =>
      intro G hU
      have hcontra : LinEq.contradiction p n ∈
          Submodule.span (ZMod p) ((F ∪ G : Finset (LinEq p n)) : Set (LinEq p n)) := by
        rw [← not_fieldSat_submodule_iff]
        intro hsat
        exact hU (fieldSat_span_iff _ |>.mp hsat)
      have h01 : ({LinEq.constEq (1 : ZMod p)} : ResLinNeqClause p n) =
          insert (LinEq.contradiction p n) ∅ := by
        rw [LinEq.constEq_one_eq_contradiction]; rfl
      let d0 : TreeResLinNeqDeriv Φ (insert (LinEq.contradiction p n) ∅) :=
        h01 ▸ TreeResLinNeqDeriv.constAxiom (1 : ZMod p) one_ne_zero
      obtain ⟨d1, hd1⟩ := treeResLinNeq_expandSpan (F ∪ G) (LinEq.contradiction p n) hcontra d0
      have hd1_eq : (F ∪ G) ∪ ∅ = F ∪ G := Finset.union_empty _
      refine ⟨hd1_eq ▸ d1, ?_⟩
      have hsz_eq : (hd1_eq ▸ d1).size = d1.size := TreeResLinNeqDeriv.size_cast _ _
      have hsz0 : d0.size = 1 := by
        dsimp only [d0]; rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_constAxiom]
      have hcard : (F ∪ G).card ≤ F.card + G.card := Finset.card_union_le F G
      have hle := hd1
      rw [hsz0] at hle
      rw [hsz_eq]
      simp only [LinTree.size_leaf]; omega
    | branch f ch ih =>
      intro G ⟨_, hch⟩
      let Cs : ZMod p → ResLinNeqClause p n := fun a ↦
        if a ∈ boolImage p f then F ∪ G else ∅
      have hbiU : Finset.univ.biUnion Cs = F ∪ G := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cs]
        constructor
        · rintro ⟨a, ha⟩
          split_ifs at ha with h
          · exact ha
          · exact absurd ha (Finset.notMem_empty _)
        · intro he; exact ⟨0, by simp [zero_mem_boolImage, he]⟩
      have hpre : ∀ a : ZMod p,
          ∃ t : TreeResLinNeqDeriv Φ (insert (LinEq.mk f a) (Cs a)),
            t.size ≤
              if ha : a ∈ boolImage p f then
                (ch a ha).size * (F.card + (G.card + 1) + (ch a ha).size + p * (p + 3) * 2 ^ p + 3)
              else (p + 3) * 2 ^ p := fun a ↦ by
        by_cases ha : a ∈ boolImage p f
        · have hFG : ((F ∪ insert (LinEq.mk f a) G : Finset (LinEq p n)) : Set (LinEq p n)) =
              insert (LinEq.mk f a) ((F ∪ G : Finset (LinEq p n)) : Set (LinEq p n)) := by
            ext e; simp [or_comm]
          obtain ⟨t, ht⟩ := ih a ha (insert (LinEq.mk f a) G) (hFG ▸ hch a ha)
          have heq : F ∪ insert (LinEq.mk f a) G = insert (LinEq.mk f a) (Cs a) := by
            simp [Cs, ha, Finset.union_insert]
          refine ⟨heq ▸ t, ?_⟩
          have hcard : (insert (LinEq.mk f a) G).card ≤ G.card + 1 := Finset.card_insert_le _ _
          simp only [ha, ↓reduceDIte, TreeResLinNeqDeriv.size_cast]
          have hmul := Nat.mul_le_mul_left (ch a ha).size (show
            F.card + (insert (LinEq.mk f a) G).card + (ch a ha).size + p * (p + 3) * 2 ^ p + 3 ≤
            F.card + (G.card + 1) + (ch a ha).size + p * (p + 3) * 2 ^ p + 3 by omega)
          exact ht.trans hmul
        · have hwt : hammingNorm f ≤ p := by
            by_contra hgt
            push Not at hgt
            obtain ⟨x, hx⟩ :=
              exists_boolVec_eval_eq_of_weight_ge (by omega : p - 1 ≤ hammingNorm f) a
            exact ha ((mem_boolImage_iff f a).mpr ⟨x, hx⟩)
          obtain ⟨t, ht⟩ := treeResLinNeq_notMem_boolImage Φ p f hwt a ha
          have heq : ({LinEq.mk f a} : ResLinNeqClause p n) = insert (LinEq.mk f a) (Cs a) := by
            simp [Cs, ha]
          refine ⟨heq ▸ t, ?_⟩
          simp only [ha, ↓reduceDIte, TreeResLinNeqDeriv.size_cast]
          omega
      choose pre hpre_sz using hpre
      let res := TreeResLinNeqDeriv.resolution f Cs pre
      refine ⟨hbiU ▸ res, ?_⟩
      have hsz_eq : (hbiU ▸ res).size = 1 + ∑ a : ZMod p, (pre a).size := by
        rw [TreeResLinNeqDeriv.size_cast, TreeResLinNeqDeriv.size_resolution]
      rw [hsz_eq]
      let K : ℕ := F.card + G.card + (LinTree.branch f ch).size + p * (p + 3) * 2 ^ p + 3
      have hch_le : ∀ a (ha : a ∈ boolImage p f),
          (ch a ha).size + 1 ≤ (LinTree.branch f ch).size := by
        intro a ha
        simp only [LinTree.size_branch]
        have hmem : (⟨a, ha⟩ : {x // x ∈ boolImage p f}) ∈ (boolImage p f).attach :=
          Finset.mem_attach _ _
        have hle := Finset.single_le_sum (f := fun x : {x // x ∈ boolImage p f} ↦ (ch x.1 x.2).size)
          (fun _ _ ↦ Nat.zero_le _) hmem
        dsimp only at hle
        omega
      have hsum_bound : ∑ a : ZMod p, (pre a).size ≤
          (∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size) * K + p * ((p + 3) * 2 ^ p) := by
        have hsplit : ∑ a : ZMod p, (pre a).size =
            (∑ a ∈ boolImage p f, (pre a).size) +
            (∑ a ∈ Finset.univ \ boolImage p f, (pre a).size) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [hsplit]
        have h1 : ∑ a ∈ boolImage p f, (pre a).size ≤
            (∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size) * K := by
          rw [Finset.sum_mul, ← Finset.sum_attach (boolImage p f)]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h := hpre_sz a.1
          simp only [a.2, ↓reduceDIte] at h
          have hle := hch_le a.1 a.2
          exact h.trans (Nat.mul_le_mul_left _ (by dsimp [K]; omega))
        have h2 : ∑ a ∈ Finset.univ \ boolImage p f, (pre a).size ≤ p * ((p + 3) * 2 ^ p) := by
          calc ∑ a ∈ Finset.univ \ boolImage p f, (pre a).size
              ≤ ∑ _a ∈ Finset.univ \ boolImage p f, ((p + 3) * 2 ^ p) :=
                Finset.sum_le_sum fun a ha ↦ by
                  have hna : a ∉ boolImage p f := (Finset.mem_sdiff.mp ha).2
                  have h := hpre_sz a
                  simpa [hna] using h
            _ = (Finset.univ \ boolImage p f).card * ((p + 3) * 2 ^ p) := by simp
            _ ≤ p * ((p + 3) * 2 ^ p) :=
                Nat.mul_le_mul_right _
                  ((Finset.card_le_univ _).trans (by rw [ZMod.card]))
        omega
      have hmul : (LinTree.branch f ch).size * K =
          K + (∑ a ∈ (boolImage p f).attach, (ch a.1 a.2).size) * K := by
        simp only [LinTree.size_branch, Nat.add_mul, one_mul]
      have hassoc : p * ((p + 3) * 2 ^ p) = p * (p + 3) * 2 ^ p := by ring
      rw [hmul]
      dsimp only [K] at hsum_bound ⊢
      omega
  obtain ⟨d0, hd0⟩ := hbuild T ∅ (by simpa using hT)
  have hd0' : ∃ d0' : TreeResLinNeqDeriv Φ (F ∪ ∅),
      d0'.size ≤ T.size * (F.card + T.size + p * (p + 3) * 2 ^ p + 3) := by
    refine ⟨d0, ?_⟩
    simpa only [Finset.card_empty, add_zero] using hd0
  obtain ⟨d0', hd0'⟩ := hd0'
  obtain ⟨d1, hd1⟩ := treeResLinNeq_elimAxioms F (Finset.Subset.refl F) ∅ d0'
  exact ⟨d1, by omega⟩


end Papers.arxiv_2202_08214
