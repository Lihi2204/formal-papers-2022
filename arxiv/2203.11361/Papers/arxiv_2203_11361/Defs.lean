module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.StronglyConnected
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic

/-!
# Core Definitions for Conjunctive Boolean Networks and Limit-Cycle Complexity

Core mathematical definitions and decision problems for Aracena, Bridoux, Gómez, and Salinas,
*Complexity of limit cycles with block-sequential update schedules in conjunctive networks*
(`arXiv:2203.11361`, Sections 2–5).

## Main definitions

* `Papers.arxiv_2203_11361.conjunctiveFun`, `interactionDigraph`, `IsConjunctive`:
  conjunctive Boolean networks and their interaction digraphs on `Mathlib.Combinatorics.Digraph`.
* `Papers.arxiv_2203_11361.BlockSchedule`, `blockStep`, `applySchedule`:
  block-sequential, parallel, and sequential update schedules and their induced dynamics `f^s`.
* `Papers.arxiv_2203_11361.limitCycleSet`, `attractorSet`, `periodicTrace`, `circRightShift`:
  limit-cycle sets `Φ_k(f)`, periodic traces `ρ_u(x)`, and circular right shifts `σ`.
* `Papers.arxiv_2203_11361.IsNonTrivialSCC`, `IsClosedWalk`, `IsCycle`, `cyclicity`,
  `digraphCyclicity`, `girth`, `IsCyclicallyPartite`, `IsBipartite`:
  directed-graph connectivity, cyclicity, girth, and cyclic `k`-partiteness.
* `Papers.arxiv_2203_11361.updateLabel`, `IsKLabeling`, `IsUpdateDigraph`,
  `IsSequentialUpdateDigraph`, `parallelDigraph`, `reverseDigraph`, `reverseLabel`,
  `HasForbiddenCycle`: update digraphs `D_s`, parallel digraphs `𝒫(D_s)`, and reverse digraphs.
* `Papers.arxiv_2203_11361.landau`: Landau's function `L(n)` (OEIS A000793).
* `Papers.arxiv_2203_11361.PLCE`, `PLCE_stronglyConnected`, `kPLCE`, `kPLCE_stronglyConnected`,
  `BLCE`, `kBLCE`, `SLCE`, `kSLCE`: the decision problems on `Cslib.Complexity.DigraphInstance`
  under the adjacency-matrix encoding `Cslib.Complexity.encDigraph` and binary `k` (`encNat`).
-/

public section

namespace Papers.arxiv_2203_11361

open Cslib.Complexity

/-! ### Boolean networks and conjunctive functions -/

/-- The conjunctive global function associated with a digraph `D`: each vertex updates to the
conjunction of its incoming neighbors (and to `true` when it has no incoming neighbors). -/
@[expose] def conjunctiveFun {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (x : V → Bool) (v : V) : Bool :=
  decide (∀ u : V, D.Adj u v → x u = true)

@[simp]
theorem conjunctiveFun_eq_true {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (x : V → Bool) (v : V) :
    conjunctiveFun D x v = true ↔ ∀ u : V, D.Adj u v → x u = true := by
  simp [conjunctiveFun]

@[simp]
theorem conjunctiveFun_eq_false {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (x : V → Bool) (v : V) :
    conjunctiveFun D x v = false ↔ ∃ u : V, D.Adj u v ∧ x u = false := by
  simp [conjunctiveFun]

theorem conjunctiveFun_eq_of_adj {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {x y : V → Bool} {v : V} (h : ∀ u : V, D.Adj u v → x u = y u) :
    conjunctiveFun D x v = conjunctiveFun D y v := by
  simp only [conjunctiveFun]
  congr 1
  exact propext (forall_congr' fun u => forall_congr' fun huv => by rw [h u huv])

/-- The interaction digraph `D^f` of a global Boolean function `f`: `(u, v)` is an arc iff `f_v`
depends on coordinate `u`. -/
@[expose] def interactionDigraph {V : Type*} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) : Digraph V where
  Adj u v := ∃ x : V → Bool, f x v ≠ f (Function.update x u (!x u)) v

/-- A local Boolean function `g : (V → Bool) → Bool` is conjunctive if it equals the conjunction
of coordinates in some subset `I ⊆ V`. -/
def IsConjunctiveLocal {V : Type*} (g : (V → Bool) → Bool) : Prop :=
  ∃ I : Set V, ∀ x : V → Bool, g x = false ↔ ∃ u ∈ I, x u = false

/-- A global Boolean function `f : (V → Bool) → (V → Bool)` is conjunctive if every local
function `f_v` is conjunctive. -/
def IsConjunctive {V : Type*} (f : (V → Bool) → (V → Bool)) : Prop :=
  ∀ v : V, IsConjunctiveLocal (fun x => f x v)

/-- The conjunctive function of any digraph is conjunctive. -/
theorem isConjunctive_conjunctiveFun {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] : IsConjunctive (conjunctiveFun D) := fun v =>
  ⟨{u | D.Adj u v}, fun x => by simp⟩

/-- The interaction digraph of `conjunctiveFun D` is `D` itself. -/
@[simp]
theorem interactionDigraph_conjunctiveFun {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    interactionDigraph (conjunctiveFun D) = D := by
  ext u v
  simp only [interactionDigraph, conjunctiveFun]
  constructor
  · rintro ⟨x, hx⟩
    by_contra huv
    apply hx
    congr 1
    exact propext ⟨fun h w hw => by
      rw [Function.update_apply]; split_ifs with hwu
      · exact absurd (hwu ▸ hw) huv
      · exact h w hw,
      fun h w hw => by
        have := h w hw; rw [Function.update_apply] at this
        split_ifs at this with hwu
        · exact absurd (hwu ▸ hw) huv
        · exact this⟩
  · intro huv
    refine ⟨fun _ => true, ?_⟩
    have h1 : decide (∀ w : V, D.Adj w v → true = true) = true := by simp
    have h2 : decide (∀ w : V, D.Adj w v → Function.update (fun _ : V => true) u false w = true) =
        false := by
      simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨u, huv, by simp⟩
    simp [h2]

/-- A conjunctive global function on a finite vertex set is uniquely determined by its
interaction digraph. -/
theorem eq_conjunctiveFun_interactionDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {f : (V → Bool) → (V → Bool)} (hf : IsConjunctive f)
    [DecidableRel (interactionDigraph f).Adj] :
    f = conjunctiveFun (interactionDigraph f) := by
  funext x v
  obtain ⟨I, hI⟩ := hf v
  have hAdj : ∀ u : V, (interactionDigraph f).Adj u v ↔ u ∈ I := by
    intro u
    constructor
    · rintro ⟨y, hy⟩
      by_contra hu
      apply hy
      have hiff : f y v = false ↔ f (Function.update y u (!y u)) v = false := by
        rw [hI, hI]
        refine exists_congr fun w => and_congr_right fun hw => ?_
        have hwu : w ≠ u := fun h => hu (h ▸ hw)
        simp [Function.update_of_ne hwu]
      cases hfy : f y v <;> cases hfy' : f (Function.update y u (!y u)) v <;> simp_all
    · intro hu
      refine ⟨fun _ => true, ?_⟩
      have h1 : f (fun _ => true) v = true := by
        cases h : f (fun _ => true) v with
        | true => rfl
        | false =>
          obtain ⟨w, -, hw⟩ := (hI _).mp h
          simp at hw
      have h2 : f (Function.update (fun _ => true) u (!true)) v = false :=
        (hI _).mpr ⟨u, hu, by simp⟩
      rw [h1, h2]
      decide
  cases hfx : f x v
  · rw [eq_comm, conjunctiveFun_eq_false]
    obtain ⟨u, hu, hxu⟩ := (hI x).mp hfx
    exact ⟨u, (hAdj u).mpr hu, hxu⟩
  · rw [eq_comm, conjunctiveFun_eq_true]
    intro u huv
    cases hxu : x u with
    | true => rfl
    | false =>
      have := (hI x).mpr ⟨u, (hAdj u).mp huv, hxu⟩
      simp [hfx] at this

/-! ### Block-sequential update schedules -/

/-- A block-sequential update schedule on vertex set `V`: an ordered partition of `V` into
`numBlocks` nonempty blocks given by the block-index function `block : V → Fin numBlocks`. -/
@[ext]
structure BlockSchedule (V : Type*) where
  /-- The number of blocks in the ordered partition. -/
  numBlocks : ℕ
  /-- The block index of each vertex. -/
  block : V → Fin numBlocks
  /-- Every block is nonempty. -/
  surjective : Function.Surjective block

namespace BlockSchedule

/-- A block-sequential schedule is sequential when every block is a singleton, i.e., `block`
is injective. -/
@[expose] def IsSequential {V : Type*} (s : BlockSchedule V) : Prop :=
  Function.Injective s.block

/-- The parallel update schedule on a nonempty vertex set: all vertices in a single block. -/
@[expose] def parallel (V : Type*) [Nonempty V] : BlockSchedule V where
  numBlocks := 1
  block := fun _ => 0
  surjective := fun i => ⟨Classical.arbitrary V, Subsingleton.elim _ i⟩

/-- The empty update schedule on an empty vertex set. -/
@[expose] def empty (V : Type*) [IsEmpty V] : BlockSchedule V where
  numBlocks := 0
  block := isEmptyElim
  surjective := fun i => Fin.elim0 i

/-- Cyclic rotation moving the last block `p - 1` to the first position `0` (for `p > 0`). -/
@[expose] def rotateLast {V : Type*} (s : BlockSchedule V) (hp : 0 < s.numBlocks) :
    BlockSchedule V where
  numBlocks := s.numBlocks
  block := fun v => ⟨(s.block v + 1) % s.numBlocks, Nat.mod_lt _ hp⟩
  surjective := by
    intro ⟨j, hj⟩
    by_cases hj0 : j = 0
    · obtain ⟨v, hv⟩ := s.surjective ⟨s.numBlocks - 1, Nat.sub_lt hp Nat.one_pos⟩
      refine ⟨v, Fin.ext ?_⟩
      simp only [hv, hj0]
      rw [Nat.sub_add_cancel hp, Nat.mod_self]
    · obtain ⟨v, hv⟩ := s.surjective ⟨j - 1, by omega⟩
      refine ⟨v, Fin.ext ?_⟩
      simp only [hv]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

theorem rotateLast_isSequential {V : Type*} {s : BlockSchedule V} (hp : 0 < s.numBlocks)
    (hs : s.IsSequential) : (s.rotateLast hp).IsSequential := by
  intro u v huv
  have hval : ((s.block u : ℕ) + 1) % s.numBlocks = ((s.block v : ℕ) + 1) % s.numBlocks :=
    congrArg Fin.val huv
  have hu := (s.block u).isLt
  have hv := (s.block v).isLt
  apply hs
  apply Fin.ext
  by_cases hu' : (s.block u : ℕ) + 1 = s.numBlocks <;>
    by_cases hv' : (s.block v : ℕ) + 1 = s.numBlocks
  · omega
  · rw [hu', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [hv', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

theorem parallel_numBlocks {V : Type*} [Nonempty V] :
    (BlockSchedule.parallel V).numBlocks = 1 := rfl

theorem parallel_block_val {V : Type*} [Nonempty V] (v : V) :
    ((BlockSchedule.parallel V).block v).val = 0 := rfl

theorem rotateLast_numBlocks {V : Type*} (s : BlockSchedule V) (hp : 0 < s.numBlocks) :
    (s.rotateLast hp).numBlocks = s.numBlocks := rfl

theorem rotateLast_block_val {V : Type*} (s : BlockSchedule V) (hp : 0 < s.numBlocks) (v : V) :
    ((s.rotateLast hp).block v).val = ((s.block v).val + 1) % s.numBlocks := rfl

end BlockSchedule

/-- Single-block update `f^B`: coordinates in `B` are updated by `f`, others remain unchanged. -/
@[expose] def blockStep {V : Type*} (f : (V → Bool) → (V → Bool)) (B : Set V)
    [DecidablePred (· ∈ B)] (x : V → Bool) (v : V) : Bool :=
  if v ∈ B then f x v else x v

theorem blockStep_apply_of_mem {V : Type*} (f : (V → Bool) → (V → Bool)) (B : Set V)
    [DecidablePred (· ∈ B)] (x : V → Bool) {v : V} (hv : v ∈ B) :
    blockStep f B x v = f x v := by
  simp only [blockStep, hv, ↓reduceIte]

theorem blockStep_apply_of_not_mem {V : Type*} (f : (V → Bool) → (V → Bool)) (B : Set V)
    [DecidablePred (· ∈ B)] (x : V → Bool) {v : V} (hv : v ∉ B) :
    blockStep f B x v = x v := by
  simp only [blockStep, hv, ↓reduceIte]

theorem blockStep_congr_set {V : Type*} (f : (V → Bool) → (V → Bool)) {B₁ B₂ : Set V}
    [DecidablePred (· ∈ B₁)] [DecidablePred (· ∈ B₂)] (hB : B₁ = B₂) (x : V → Bool) :
    blockStep f B₁ x = blockStep f B₂ x := by
  subst hB; funext v; by_cases hv : v ∈ B₁ <;> simp only [blockStep, hv, ↓reduceIte]

/-- Sequential composition of block updates from index `0` up to `m - 1`. -/
def applyBlocksUpTo {V : Type*} (f : (V → Bool) → (V → Bool)) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] : ℕ → (V → Bool) → (V → Bool)
  | 0, x => x
  | m + 1, x =>
    let y := applyBlocksUpTo f s m x
    if h : m < s.numBlocks then
      blockStep f {v | s.block v = ⟨m, h⟩} y
    else y

/-- The block-sequential update dynamics `f^s = f^{B_p} ∘ ... ∘ f^{B_1}`. -/
def applySchedule {V : Type*} (f : (V → Bool) → (V → Bool)) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] (x : V → Bool) : V → Bool :=
  applyBlocksUpTo f s s.numBlocks x

theorem applyBlocksUpTo_zero {V : Type*} (f : (V → Bool) → (V → Bool)) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] (x : V → Bool) :
    applyBlocksUpTo f s 0 x = x := by
  simp [applyBlocksUpTo]

theorem applyBlocksUpTo_succ_of_lt {V : Type*} (f : (V → Bool) → (V → Bool))
    (s : BlockSchedule V) [DecidableEq (Fin s.numBlocks)] {m : ℕ} (hm : m < s.numBlocks)
    (x : V → Bool) :
    applyBlocksUpTo f s (m + 1) x =
      blockStep f {v | s.block v = ⟨m, hm⟩} (applyBlocksUpTo f s m x) := by
  simp [applyBlocksUpTo, hm]

/-- Coordinates not in blocks `< m` are untouched by `applyBlocksUpTo f s m`. -/
theorem applyBlocksUpTo_of_le {V : Type*} (f : (V → Bool) → (V → Bool)) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] {m : ℕ} (x : V → Bool) {v : V} (hv : m ≤ (s.block v).val) :
    applyBlocksUpTo f s m x v = x v := by
  induction m with
  | zero => exact congrFun (applyBlocksUpTo_zero f s x) v
  | succ m ih =>
    have hlt : m < s.numBlocks := lt_of_lt_of_le (Nat.lt_succ_self m)
      (hv.trans (Nat.le_of_lt (s.block v).isLt))
    rw [applyBlocksUpTo_succ_of_lt f s hlt]
    have hne : s.block v ≠ ⟨m, hlt⟩ := fun h => by
      have hval := congrArg Fin.val h; simp at hval; omega
    simp only [blockStep, Set.mem_ofPred_eq, hne, ↓reduceIte]
    exact ih (by omega)

/-- Coordinates in blocks `< m` are already frozen to their final value after step `m`. -/
theorem applyBlocksUpTo_of_lt {V : Type*} (f : (V → Bool) → (V → Bool)) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] {m k : ℕ} (hmk : m ≤ k) (x : V → Bool) {v : V}
    (hv : (s.block v).val < m) :
    applyBlocksUpTo f s k x v = applyBlocksUpTo f s m x v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt'
    · rfl
    · have hk : m ≤ k := Nat.le_of_lt_succ hlt'
      by_cases hkb : k < s.numBlocks
      · rw [applyBlocksUpTo_succ_of_lt f s hkb]
        have hne : s.block v ≠ ⟨k, hkb⟩ := fun h => by
          have hval := congrArg Fin.val h; simp at hval; omega
        simp only [blockStep, Set.mem_ofPred_eq, hne, ↓reduceIte]
        exact ih hk
      · simp only [applyBlocksUpTo, hkb, ↓reduceDIte]
        exact ih hk

/-- Exact coordinate update formula for `f^s`: vertex `v` is updated using the already-updated
values for vertices in strictly earlier blocks and the original values for vertices in the same
or later blocks. -/
theorem applySchedule_apply {V : Type*} (f : (V → Bool) → (V → Bool)) (s : BlockSchedule V)
    [DecidableEq (Fin s.numBlocks)] (x : V → Bool) (v : V) :
    applySchedule f s x v =
      f (fun w => if s.block w < s.block v then applySchedule f s x w else x w) v := by
  have hvlt : (s.block v).val < s.numBlocks := (s.block v).isLt
  have hfreeze := applyBlocksUpTo_of_lt f s (Nat.succ_le_of_lt hvlt) x (Nat.lt_succ_self _)
  rw [applySchedule, hfreeze, applyBlocksUpTo_succ_of_lt f s hvlt]
  simp only [blockStep, Set.mem_ofPred_eq, Fin.eta, ↓reduceIte]
  congr 1
  funext w
  split_ifs with hlt
  · rw [applyBlocksUpTo_of_lt f s (le_of_lt hvlt) x hlt]
  · exact applyBlocksUpTo_of_le f s x (Nat.le_of_not_lt hlt)

/-- Under the parallel update schedule, `f^{s^p} = f`. -/
theorem applySchedule_parallel {V : Type*} [Nonempty V] (f : (V → Bool) → (V → Bool)) :
    applySchedule f (BlockSchedule.parallel V) = f := by
  funext x v
  rw [applySchedule_apply]
  have h : (fun w : V =>
      if (BlockSchedule.parallel V).block w < (BlockSchedule.parallel V).block v then
        applySchedule f (BlockSchedule.parallel V) x w
      else x w) = x := by
    funext w
    simp [BlockSchedule.parallel]
  rw [h]

/-! ### Limit cycles, attractors, periodic traces, and circular shifts -/

/-- The set `Φ_k(f)` of configurations belonging to a limit cycle of exact minimal period `k`
(for `k ≥ 1`; for `k ≥ 2` these are proper limit cycles, and for `k = 1` fixed points). -/
@[expose] def limitCycleSet {α : Type*} (f : α → α) (k : ℕ) : Set α :=
  {x | 0 < k ∧ Function.minimalPeriod f x = k}

/-- `x ∈ Φ_k(f)` iff `k > 0`, `f^[k] x = x`, and no smaller positive iterate returns to `x`. -/
theorem mem_limitCycleSet_iff {α : Type*} {f : α → α} {k : ℕ} {x : α} :
    x ∈ limitCycleSet f k ↔
      0 < k ∧ f^[k] x = x ∧ ∀ r, 0 < r → r < k → f^[r] x ≠ x := by
  simp only [limitCycleSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hk, hmp⟩
    refine ⟨hk, hmp ▸ Function.iterate_minimalPeriod, fun r hr hrl => ?_⟩
    rw [← hmp] at hrl
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hr.ne' hrl
  · rintro ⟨hk, hfk, hmin⟩
    refine ⟨hk, le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hk hfk) ?_⟩
    by_contra hlt
    have hlt' : Function.minimalPeriod f x < k := Nat.lt_of_not_ge hlt
    have hpos : 0 < Function.minimalPeriod f x := Function.IsPeriodicPt.minimalPeriod_pos hk hfk
    exact hmin _ hpos hlt' Function.iterate_minimalPeriod

/-- The set `Φ(f) = ⋃_{k ≥ 2} Φ_k(f)` of configurations in proper limit cycles (length `≥ 2`). -/
@[expose] def attractorSet {α : Type*} (f : α → α) : Set α :=
  {x | 2 ≤ Function.minimalPeriod f x}

/-- The set of all periodic points `⋃_{k ≥ 1} Φ_k(f)` (including fixed points). -/
@[expose] def periodicSet {α : Type*} (f : α → α) : Set α :=
  Function.periodicPts f

theorem mem_attractorSet_iff {α : Type*} {f : α → α} {x : α} :
    x ∈ attractorSet f ↔ ∃ k ≥ 2, x ∈ limitCycleSet f k := by
  simp only [attractorSet, limitCycleSet, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨Function.minimalPeriod f x, h, by omega, rfl⟩,
    fun ⟨k, hk, _, hmp⟩ => by omega⟩

/-- Circular right shift `σ` on words: moves the last letter to the front. -/
@[expose] def circRightShift : List Bool → List Bool
  | [] => []
  | a :: l => (a :: l).getLast (List.cons_ne_nil a l) :: (a :: l).dropLast

theorem circRightShift_length (w : List Bool) : (circRightShift w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a l => simp [circRightShift]

theorem circRightShift_getElem {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (circRightShift w)[i]'(by rw [circRightShift_length]; exact hi) =
      w[(i + w.length - 1) % w.length]'(Nat.mod_lt _ (by omega)) := by
  cases w with
  | nil => simp at hi
  | cons a l =>
    cases i with
    | zero =>
      simp only [circRightShift, List.getElem_cons_zero, List.length_cons, Nat.zero_add,
        Nat.add_sub_cancel, Nat.mod_eq_of_lt (Nat.lt_succ_self l.length)]
      rw [List.getLast_eq_getElem]
      simp
    | succ i =>
      simp only [circRightShift, List.getElem_cons_succ, List.length_cons]
      rw [List.getElem_dropLast]
      have hlen : i < l.length := by simp only [List.length_cons] at hi; omega
      congr 1
      have h1 : i + 1 + (l.length + 1) - 1 = i + (l.length + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The minimal coordinate period of `u` along the orbit of `x` under `f`: the smallest positive
`ℓ` such that `f^[t + ℓ] x u = f^[t] x u` for all `t`. -/
@[expose] noncomputable def coordMinimalPeriod {V : Type*} (f : (V → Bool) → (V → Bool))
    (x : V → Bool) (u : V) : ℕ :=
  @dite _ (∃ ℓ > 0, ∀ t, f^[t + ℓ] x u = f^[t] x u) (Classical.propDecidable _)
    (fun h => @Nat.find _ (Classical.decPred _) h) (fun _ => 0)

theorem coordMinimalPeriod_pos_and_per {V : Type*} {f : (V → Bool) → (V → Bool)} {x : V → Bool}
    {u : V} (hex : ∃ ℓ > 0, ∀ t, f^[t + ℓ] x u = f^[t] x u) :
    0 < coordMinimalPeriod f x u ∧ ∀ t, f^[t + coordMinimalPeriod f x u] x u = f^[t] x u := by
  simp only [coordMinimalPeriod, hex, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) hex

theorem coordMinimalPeriod_le_of_per {V : Type*} {f : (V → Bool) → (V → Bool)} {x : V → Bool}
    {u : V} {ℓ : ℕ} (hℓ : 0 < ℓ) (hper : ∀ t, f^[t + ℓ] x u = f^[t] x u) :
    coordMinimalPeriod f x u ≤ ℓ := by
  have hex : ∃ m > 0, ∀ t, f^[t + m] x u = f^[t] x u := ⟨ℓ, hℓ, hper⟩
  simp only [coordMinimalPeriod, hex, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) hex ℓ ⟨hℓ, hper⟩

/-- The periodic trace `ρ_u(x)` of vertex `u` for a configuration `x`: the word of length
`coordMinimalPeriod f x u` recording `f^[t] x u`. -/
@[expose] noncomputable def periodicTrace {V : Type*} (f : (V → Bool) → (V → Bool))
    (x : V → Bool) (u : V) : List Bool :=
  (List.range (coordMinimalPeriod f x u)).map (fun t => f^[t] x u)

theorem periodicTrace_length {V : Type*} (f : (V → Bool) → (V → Bool)) (x : V → Bool) (u : V) :
    (periodicTrace f x u).length = coordMinimalPeriod f x u := by
  simp [periodicTrace]

theorem periodicTrace_getElem {V : Type*} (f : (V → Bool) → (V → Bool)) (x : V → Bool) (u : V)
    {i : ℕ} (hi : i < (periodicTrace f x u).length) :
    (periodicTrace f x u)[i] = f^[i] x u := by
  simp [periodicTrace]

/-- The minimal period of the restriction of `f`'s orbit to a vertex subset `H`. -/
@[expose] noncomputable def subsetMinimalPeriod {V : Type*} (f : (V → Bool) → (V → Bool))
    (H : Set V) (x : V → Bool) : ℕ :=
  @dite _ (∃ t > 0, ∀ v ∈ H, f^[t] x v = x v) (Classical.propDecidable _)
    (fun h => @Nat.find _ (Classical.decPred _) h) (fun _ => 0)

theorem subsetMinimalPeriod_pos_and_per {V : Type*} {f : (V → Bool) → (V → Bool)} {H : Set V}
    {x : V → Bool} (hex : ∃ t > 0, ∀ v ∈ H, f^[t] x v = x v) :
    0 < subsetMinimalPeriod f H x ∧ ∀ v ∈ H, f^[subsetMinimalPeriod f H x] x v = x v := by
  simp only [subsetMinimalPeriod, hex, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) hex

theorem subsetMinimalPeriod_le_of_per {V : Type*} {f : (V → Bool) → (V → Bool)} {H : Set V}
    {x : V → Bool} {t : ℕ} (ht : 0 < t) (hper : ∀ v ∈ H, f^[t] x v = x v) :
    subsetMinimalPeriod f H x ≤ t := by
  have hex : ∃ m > 0, ∀ v ∈ H, f^[m] x v = x v := ⟨t, ht, hper⟩
  simp only [subsetMinimalPeriod, hex, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) hex t ⟨ht, hper⟩

/-! ### Digraph connectivity, cycles, cyclicity, girth, and partiteness -/

/-- A digraph `D` is strongly connected if every vertex reaches every vertex via a directed
path (possibly of length 0). -/
@[expose] def IsStronglyConnected {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen D.Adj u v

/-- A digraph `D` is non-trivial if it has at least one arc. -/
@[expose] def IsNonTrivial {V : Type*} (D : Digraph V) : Prop :=
  ∃ u v : V, D.Adj u v

theorem not_isNonTrivial_iff {V : Type*} {D : Digraph V} :
    ¬IsNonTrivial D ↔ ∀ u v : V, ¬D.Adj u v := by
  simp only [IsNonTrivial, not_exists]

/-- Two vertices lie in the same strongly connected component of `D`. -/
@[expose] def SameSCC {V : Type*} (D : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen D.Adj u v ∧ Relation.ReflTransGen D.Adj v u

/-- `H` is a non-trivial strongly connected component of `D`: an equivalence class of `SameSCC`
containing at least one arc. -/
@[expose] def IsNonTrivialSCC {V : Type*} (D : Digraph V) (H : Set V) : Prop :=
  ∃ u ∈ H, Relation.TransGen D.Adj u u ∧ H = {v | SameSCC D u v}

/-- A closed directed walk `c = (u_0, ..., u_{m-1})` of length `m ≥ 1` in `D` (with arcs
`(u_i, u_{(i+1) mod m})`). -/
@[expose] def IsClosedWalk {V : Type*} (D : Digraph V) (c : List V) : Prop :=
  c ≠ [] ∧ ∀ i : Fin c.length,
    D.Adj c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)))

/-- A directed (simple) cycle in `D`: a closed directed walk with no repeated vertices. -/
@[expose] def IsCycle {V : Type*} (D : Digraph V) (c : List V) : Prop :=
  IsClosedWalk D c ∧ c.Nodup

/-- A closed walk lies inside vertex subset `H`. -/
@[expose] def IsClosedWalkIn {V : Type*} (D : Digraph V) (H : Set V) (c : List V) : Prop :=
  IsClosedWalk D c ∧ ∀ v ∈ c, v ∈ H

/-- A simple cycle lies inside vertex subset `H`. -/
@[expose] def IsCycleIn {V : Type*} (D : Digraph V) (H : Set V) (c : List V) : Prop :=
  IsCycle D c ∧ ∀ v ∈ c, v ∈ H

/-- The index of cyclicity `c(H)` of a subset `H` of `D`: the greatest common divisor of the
lengths of all cycles contained in `H` (equals `0` if `H` has no cycles). -/
@[expose] noncomputable def cyclicity {V : Type*} (D : Digraph V) (H : Set V) : ℕ :=
  sSup {d : ℕ | ∀ c : List V, IsCycleIn D H c → d ∣ c.length}

/-- The index of cyclicity `c(D)` of a digraph `D`: the `lcm` of `c(H)` over all non-trivial
strongly connected components `H` of `D`, or `1` if `D` has no cycles. -/
@[expose] noncomputable def digraphCyclicity {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  (@Finset.filter V (fun u : V => Relation.TransGen D.Adj u u) (Classical.decPred _)
    Finset.univ).lcm (fun u => cyclicity D {v | SameSCC D u v})

/-- The girth `g(H)` of a subset `H` of `D`: the minimum length of a cycle contained in `H`. -/
@[expose] noncomputable def girth {V : Type*} (D : Digraph V) (H : Set V) : ℕ :=
  sInf {m : ℕ | ∃ c : List V, IsCycleIn D H c ∧ c.length = m}

theorem exists_isCycleIn_length_eq_girth {V : Type*} {D : Digraph V} {H : Set V}
    (hcyc : ∃ c : List V, IsCycleIn D H c) :
    ∃ c : List V, IsCycleIn D H c ∧ c.length = girth D H := by
  obtain ⟨c₀, hc₀⟩ := hcyc
  have hne : {m : ℕ | ∃ c : List V, IsCycleIn D H c ∧ c.length = m}.Nonempty :=
    ⟨c₀.length, c₀, hc₀, rfl⟩
  obtain ⟨c, hc, hlen⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, hlen.trans rfl⟩

/-- A subset `H` of `D` is cyclically `k`-partite if `H` admits a partition into `k` nonempty
parts `H_0, ..., H_{k-1}` such that every arc inside `H` goes from `H_i` to `H_{(i+1) mod k}`. -/
@[expose] def IsCyclicallyPartite {V : Type*} (D : Digraph V) (H : Set V) (k : ℕ) : Prop :=
  ∃ P : V → Fin k, (∀ i : Fin k, ∃ v ∈ H, P v = i) ∧
    ∀ u ∈ H, ∀ v ∈ H, D.Adj u v → (P v).val = ((P u).val + 1) % k

/-- A digraph `D` is symmetric if `(u, v) ∈ A ↔ (v, u) ∈ A`. -/
@[expose] def IsSymmetric {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, D.Adj u v → D.Adj v u

/-- A digraph `D` is bipartite (2-colorable) if its vertices admit a 2-coloring reversing along
every arc. -/
@[expose] def IsBipartite {V : Type*} (D : Digraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v : V, D.Adj u v → col u ≠ col v

/-- A digraph `D` is acyclic if it has no closed directed walks (equivalently no cycles). -/
@[expose] def IsAcyclic {V : Type*} (D : Digraph V) : Prop :=
  ∀ u : V, ¬Relation.TransGen D.Adj u u

/-! ### Update digraphs, `k`-labelings, parallel digraphs, and reverse digraphs -/

/-- The arc-labeling `lab_s : V → V → Bool` induced by a block-sequential schedule `s`:
`true` represents `⊕` (`s(u) ≥ s(v)`) and `false` represents `⊖` (`s(u) < s(v)`). -/
@[expose] def updateLabel {V : Type*} (s : BlockSchedule V) (u v : V) : Bool :=
  decide (s.block v ≤ s.block u)

theorem updateLabel_eq_true_iff {V : Type*} (s : BlockSchedule V) (u v : V) :
    updateLabel s u v = true ↔ s.block v ≤ s.block u := by
  simp only [updateLabel, decide_eq_true_eq]

theorem updateLabel_eq_false_iff {V : Type*} (s : BlockSchedule V) (u v : V) :
    updateLabel s u v = false ↔ s.block u < s.block v := by
  simp only [updateLabel, decide_eq_false_iff_not, not_le]

theorem updateLabel_self {V : Type*} (s : BlockSchedule V) (u : V) :
    updateLabel s u u = true :=
  (updateLabel_eq_true_iff s u u).mpr le_rfl

theorem updateLabel_parallel {V : Type*} [Nonempty V] (u v : V) :
    updateLabel (BlockSchedule.parallel V) u v = true :=
  (updateLabel_eq_true_iff _ u v).mpr le_rfl

theorem updateLabel_eq_decide {V : Type*} (s : BlockSchedule V) (u v : V)
    {p : Prop} [Decidable p] (h : s.block v ≤ s.block u ↔ p) :
    updateLabel s u v = decide p :=
  Bool.eq_iff_iff.mpr ((updateLabel_eq_true_iff s u v).trans (h.trans decide_eq_true_iff.symm))

/-- The number of `⊕`-labeled (`true`) arcs along a closed directed walk `c`. -/
@[expose] def posArcCount {V : Type*} (lab : V → V → Bool) (c : List V) : ℕ :=
  (List.finRange c.length).countP fun i =>
    lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)))

theorem posArcCount_congr {V : Type*} {lab₁ lab₂ : V → V → Bool} {c : List V}
    (h : ∀ i : Fin c.length,
      lab₁ c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) =
      lab₂ c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)))) :
    posArcCount lab₁ c = posArcCount lab₂ c := by
  simp only [posArcCount]; congr 1; funext i; exact h i

theorem posArcCount_eq_countP_of_eq {V : Type*} {lab : V → V → Bool} {c : List V}
    (p : Fin c.length → Bool)
    (h : ∀ i : Fin c.length,
      lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = p i) :
    posArcCount lab c = (List.finRange c.length).countP p := by
  simp only [posArcCount]; congr 1; funext i; exact h i

theorem posArcCount_const_false {V : Type*} (c : List V) :
    posArcCount (fun _ _ => false) c = 0 := by
  simp [posArcCount]

theorem posArcCount_eq_zero_iff {V : Type*} {lab : V → V → Bool} {c : List V} :
    posArcCount lab c = 0 ↔
      ∀ i : Fin c.length,
        lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = false := by
  simp only [posArcCount, List.countP_eq_zero]
  exact ⟨fun h i => by simpa using h i (List.mem_finRange i), fun h i _ => by simpa using h i⟩

theorem posArcCount_eq_length_filter {V : Type*} (lab : V → V → Bool) (c : List V) :
    posArcCount lab c = ((List.finRange c.length).filter fun i =>
      lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)))).length :=
  List.countP_eq_length_filter

theorem posArcCount_eq_countP_map {V : Type*} (lab : V → V → Bool) (c : List V) :
    posArcCount lab c = ((List.finRange c.length).map fun i =>
      lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)))).countP id := by
  simp [posArcCount, List.countP_map]

theorem posArcCount_eq_length_of_forall_true {V : Type*} {lab : V → V → Bool} {c : List V}
    (h : ∀ i : Fin c.length,
      lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = true) :
    posArcCount lab c = c.length := by
  rw [posArcCount, List.countP_eq_length.mpr (fun i _ => h i), List.length_finRange]

theorem posArcCount_pair {V : Type*} (lab : V → V → Bool) (a b : V) :
    posArcCount lab [a, b] = (if lab a b then 1 else 0) + (if lab b a then 1 else 0) := by
  simp only [posArcCount, List.length_cons, List.length_nil, List.finRange_succ,
    List.finRange_zero, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.zero_add, show 1 + 1 = 2 by rfl, show 1 % 2 = 1 by rfl, show 2 % 2 = 0 by rfl]
  cases lab a b <;> cases lab b a <;> decide

theorem posArcCount_triple {V : Type*} (lab : V → V → Bool) (a b c : V) :
    posArcCount lab [a, b, c] =
      (if lab a b then 1 else 0) + (if lab b c then 1 else 0) + (if lab c a then 1 else 0) := by
  simp only [posArcCount, List.length_cons, List.length_nil, List.finRange_succ,
    List.finRange_zero, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.zero_add, show 1 + 1 + 1 = 3 by rfl, show 1 % 3 = 1 by rfl, show 2 % 3 = 2 by rfl,
    show 3 % 3 = 0 by rfl]
  cases lab a b <;> cases lab b c <;> cases lab c a <;> decide

theorem posArcCount_quad {V : Type*} (lab : V → V → Bool) (a b c d : V) :
    posArcCount lab [a, b, c, d] =
      (if lab a b then 1 else 0) + (if lab b c then 1 else 0) +
      (if lab c d then 1 else 0) + (if lab d a then 1 else 0) := by
  simp only [posArcCount, List.length_cons, List.length_nil, List.finRange_succ,
    List.finRange_zero, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.zero_add, show 1 + 1 + 1 + 1 = 4 by rfl, show 1 % 4 = 1 by rfl, show 2 % 4 = 2 by rfl,
    show 3 % 4 = 3 by rfl, show 4 % 4 = 0 by rfl]
  cases lab a b <;> cases lab b c <;> cases lab c d <;> cases lab d a <;> decide

theorem posArcCount_five {V : Type*} (lab : V → V → Bool) (a b c d e : V) :
    posArcCount lab [a, b, c, d, e] =
      (if lab a b then 1 else 0) + (if lab b c then 1 else 0) +
      (if lab c d then 1 else 0) + (if lab d e then 1 else 0) + (if lab e a then 1 else 0) := by
  simp only [posArcCount, List.length_cons, List.length_nil, List.finRange_succ,
    List.finRange_zero, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.zero_add, show 1 + 1 + 1 + 1 + 1 = 5 by rfl, show 1 % 5 = 1 by rfl,
    show 2 % 5 = 2 by rfl, show 3 % 5 = 3 by rfl, show 4 % 5 = 4 by rfl, show 5 % 5 = 0 by rfl]
  cases lab a b <;> cases lab b c <;> cases lab c d <;> cases lab d e <;> cases lab e a <;> decide

/-- A labeling `lab` of `D` is a `k`-labeling if every cycle of `D` has a multiple of `k`
positive (`⊕`) arcs. -/
@[expose] def IsKLabeling {V : Type*} (D : Digraph V) (lab : V → V → Bool) (k : ℕ) : Prop :=
  ∀ c : List V, IsCycle D c → k ∣ posArcCount lab c

/-- `(D, lab)` is an update digraph if `lab` agrees on the arcs of `D` with `updateLabel s` for
some block-sequential schedule `s`. -/
@[expose] def IsUpdateDigraph {V : Type*} (D : Digraph V) (lab : V → V → Bool) : Prop :=
  ∃ s : BlockSchedule V, ∀ u v : V, D.Adj u v → updateLabel s u v = lab u v

/-- `(D, lab)` is a sequential update digraph if `lab` arises from a sequential schedule `s`. -/
@[expose] def IsSequentialUpdateDigraph {V : Type*} (D : Digraph V) (lab : V → V → Bool) : Prop :=
  ∃ s : BlockSchedule V, s.IsSequential ∧ ∀ u v : V, D.Adj u v → updateLabel s u v = lab u v

/-- The parallel digraph `𝒫(D_lab)`: `(u, v)` is an arc iff there is a `⊕`-arc `(u, w)` followed
by a (possibly empty) `⊖`-path from `w` to `v`. -/
@[expose] def parallelDigraph {V : Type*} (D : Digraph V) (lab : V → V → Bool) : Digraph V where
  Adj u v :=
    ∃ w : V, D.Adj u w ∧ lab u w = true ∧
      Relation.ReflTransGen (fun a b => D.Adj a b ∧ lab a b = false) w v

theorem parallelDigraph_adj_iff {V : Type*} (D : Digraph V) (lab : V → V → Bool) (u v : V) :
    (parallelDigraph D lab).Adj u v ↔
      ∃ w : V, D.Adj u w ∧ lab u w = true ∧
        Relation.ReflTransGen (fun a b => D.Adj a b ∧ lab a b = false) w v := Iff.rfl

/-- The reverse digraph `D^R_lab` of a labeled digraph `(D, lab)`. -/
@[expose] def reverseDigraph {V : Type*} (D : Digraph V) (lab : V → V → Bool) : Digraph V where
  Adj u v := (D.Adj u v ∧ lab u v = true) ∨ (D.Adj v u ∧ lab v u = false)

/-- The labeling `lab^R` on the reverse digraph `D^R_lab`: `⊖` (`false`) if `(v, u)` is a
`⊖`-arc in `D`, and `⊕` (`true`) otherwise. -/
@[expose] def reverseLabel {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (lab : V → V → Bool) (u v : V) : Bool :=
  !decide (D.Adj v u ∧ lab v u = false)

/-- `D^R_lab` contains a forbidden cycle if some closed walk in `D^R_lab` contains at least one
`⊖`-labeled arc. -/
@[expose] def HasForbiddenCycle {V : Type*} (D : Digraph V)
    (lab : V → V → Bool) : Prop :=
  ∃ u v : V, D.Adj v u ∧ lab v u = false ∧
    Relation.ReflTransGen (reverseDigraph D lab).Adj v u

/-! ### Landau's function -/

/-- Landau's function `L(n)` (OEIS A000793): the maximum least common multiple of the parts of an
integer partition of `n` (with `L(0) = 1`). -/
@[expose] noncomputable def landau (n : ℕ) : ℕ :=
  Finset.univ.sup fun p : Nat.Partition n => p.parts.toFinset.lcm id

/-! ### Decision problems on `Cslib.Complexity.DigraphInstance` -/

/-- The Mathlib `Digraph` view of a `Cslib.Complexity.DigraphInstance`. -/
@[expose] def toDigraph (G : DigraphInstance) : Digraph (Fin G.n) :=
  Digraph.mk' G.adj

instance instDecidableRelToDigraphAdj (G : DigraphInstance) :
    DecidableRel (toDigraph G).Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' G.adj).Adj)

/-- The conjunctive global function of a `Cslib.Complexity.DigraphInstance`. -/
@[expose] def instanceConjunctiveFun (G : DigraphInstance) :
    (Fin G.n → Bool) → (Fin G.n → Bool) :=
  conjunctiveFun (toDigraph G)

theorem instanceConjunctiveFun_eq (G : DigraphInstance) :
    instanceConjunctiveFun G = conjunctiveFun (toDigraph G) := rfl

theorem instanceConjunctiveFun_apply (G : DigraphInstance) (x : Fin G.n → Bool) (v : Fin G.n) :
    instanceConjunctiveFun G x v = conjunctiveFun (toDigraph G) x v := rfl

/-- **PLCE** (Parallel Limit Cycle Existence, `k` in binary): pairs `(G, k)` with `k ≥ 2` such
that the conjunctive network of `G` has a limit cycle of length `k`. -/
@[expose] def PLCE : Set (DigraphInstance × ℕ) :=
  {x | 2 ≤ x.2 ∧ (limitCycleSet (instanceConjunctiveFun x.1) x.2).Nonempty}

theorem mem_PLCE_iff {G : DigraphInstance} {k : ℕ} :
    (G, k) ∈ PLCE ↔ 2 ≤ k ∧ (limitCycleSet (instanceConjunctiveFun G) k).Nonempty := Iff.rfl

/-- **PLCE** restricted to strongly connected conjunctive networks. -/
@[expose] def PLCE_stronglyConnected : Set (DigraphInstance × ℕ) :=
  {x | x.1 ∈ StronglyConnected ∧ x ∈ PLCE}

theorem mem_PLCE_stronglyConnected_iff {G : DigraphInstance} {k : ℕ} :
    (G, k) ∈ PLCE_stronglyConnected ↔ G ∈ StronglyConnected ∧ (G, k) ∈ PLCE := Iff.rfl

/-- **`k`-PLCE** (Parallel Limit Cycle Existence, fixed `k`): digraphs `G` whose conjunctive
network has a limit cycle of length `k`. -/
@[expose] def kPLCE (k : ℕ) : Set DigraphInstance :=
  {G | (limitCycleSet (instanceConjunctiveFun G) k).Nonempty}

theorem mem_kPLCE_iff {k : ℕ} {G : DigraphInstance} :
    G ∈ kPLCE k ↔ (limitCycleSet (instanceConjunctiveFun G) k).Nonempty := Iff.rfl

/-- **`k`-PLCE** restricted to strongly connected conjunctive networks. -/
@[expose] def kPLCE_stronglyConnected (k : ℕ) : Set DigraphInstance :=
  {G | G ∈ StronglyConnected ∧ G ∈ kPLCE k}

theorem mem_kPLCE_stronglyConnected_iff {k : ℕ} {G : DigraphInstance} :
    G ∈ kPLCE_stronglyConnected k ↔ G ∈ StronglyConnected ∧ G ∈ kPLCE k := Iff.rfl

/-- **BLCE** (Block-sequential Limit Cycle Existence, `k` in binary): pairs `(G, k)` with
`k ≥ 2` admitting a block-sequential schedule `s` such that `f^s` has a limit cycle of
length `k`. -/
@[expose] def BLCE : Set (DigraphInstance × ℕ) :=
  {x | 2 ≤ x.2 ∧ ∃ s : BlockSchedule (Fin x.1.n),
    (limitCycleSet (applySchedule (instanceConjunctiveFun x.1) s) x.2).Nonempty}

/-- **`k`-BLCE** (fixed `k`): digraphs `G` admitting a block-sequential schedule `s` such that
`f^s` has a limit cycle of length `k`. -/
@[expose] def kBLCE (k : ℕ) : Set DigraphInstance :=
  {G | ∃ s : BlockSchedule (Fin G.n),
    (limitCycleSet (applySchedule (instanceConjunctiveFun G) s) k).Nonempty}

theorem mem_BLCE_iff {G : DigraphInstance} {k : ℕ} :
    (G, k) ∈ BLCE ↔ 2 ≤ k ∧ G ∈ kBLCE k := Iff.rfl

theorem mem_kBLCE_iff {k : ℕ} {G : DigraphInstance} :
    G ∈ kBLCE k ↔ ∃ s : BlockSchedule (Fin G.n),
      (limitCycleSet (applySchedule (instanceConjunctiveFun G) s) k).Nonempty := Iff.rfl

/-- **SLCE** (Sequential Limit Cycle Existence, `k` in binary): pairs `(G, k)` with `k ≥ 2`
admitting a sequential schedule `s` such that `f^s` has a limit cycle of length `k`. -/
@[expose] def SLCE : Set (DigraphInstance × ℕ) :=
  {x | 2 ≤ x.2 ∧ ∃ s : BlockSchedule (Fin x.1.n), s.IsSequential ∧
    (limitCycleSet (applySchedule (instanceConjunctiveFun x.1) s) x.2).Nonempty}

/-- **`k`-SLCE** (fixed `k`): digraphs `G` admitting a sequential schedule `s` such that `f^s`
has a limit cycle of length `k`. -/
@[expose] def kSLCE (k : ℕ) : Set DigraphInstance :=
  {G | ∃ s : BlockSchedule (Fin G.n), s.IsSequential ∧
    (limitCycleSet (applySchedule (instanceConjunctiveFun G) s) k).Nonempty}

theorem mem_SLCE_iff {G : DigraphInstance} {k : ℕ} :
    (G, k) ∈ SLCE ↔ 2 ≤ k ∧ G ∈ kSLCE k := Iff.rfl

theorem mem_kSLCE_iff {k : ℕ} {G : DigraphInstance} :
    G ∈ kSLCE k ↔ ∃ s : BlockSchedule (Fin G.n), s.IsSequential ∧
      (limitCycleSet (applySchedule (instanceConjunctiveFun G) s) k).Nonempty := Iff.rfl

end Papers.arxiv_2203_11361
