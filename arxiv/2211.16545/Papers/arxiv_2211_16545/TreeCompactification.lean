module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.Basic
public import Papers.arxiv_2211_16545.Defs

/-!
# Binary Tree Compactification and Stone--Čech Fiber Partition

This module formalizes the prefix order and countability of `BinarySeq` ($D = 2^{<\omega}$),
the topology and universal properties of the binary tree compactification
`TreeCompactification` ($cD = D \cup 2^\omega$), its Stone--Čech comparison map
$e : \beta D \to cD$, the induced partition of $D^*$ into compact fibers $K_x$, and the
branch-tail intersection counterexample from Section 5 ("Another plank") of
Dow--Hart--van Mill--Vermeer, *Some realcompact spaces* (`arXiv:2211.16545`).

## Main declarations

- `BinarySeq.IsPrefix`, `BinarySeq.isPrefix_refl`, `BinarySeq.IsPrefix.trans`,
  `BinarySeq.isPrefix_antisymm`, `BinarySeq.restrict_isPrefix_iff`,
  `BinarySeq.restrict_isPrefix_restrict_iff`, `BinarySeq.finite_length_lt`,
  `BinarySeq.countable`, `BinarySeq.infinite`, `BinarySeq.equivNat`, `BinarySeq.homeomorphNat`:
  the prefix order and countable discrete structure on $D = 2^{<\omega}$.
- `TreeCompactification.instTopologicalSpace`, `TreeCompactification.instT2Space`,
  `TreeCompactification.instZeroDimensionalSpace`, `TreeCompactification.instCompactSpace`,
  `TreeCompactification.wedge`, `TreeCompactification.isHausdorffCompactification_node`,
  `TreeCompactification.isClosedEmbedding_branch`,
  `TreeCompactification.cantorHomeomorphRemainder`,
  `TreeCompactification.exists_continuous_zero_one_of_isClopen`,
  `TreeCompactification.depthDecay`, `TreeCompactification.depthDecay_node`,
  `TreeCompactification.depthDecay_branch`, `TreeCompactification.continuous_depthDecay`:
  topology, compactification, Cantor remainder homeomorphism, clopen separation, and continuous
  depth decay on $cD$.
- `treeStoneCechMap`, `treeFiber`, `treeFiber_eq_iInter_closure_wedge`,
  `iInter_closure_branchTail_subset_treeFiber`, `nonempty_iInter_closure_branchTail`,
  `exists_mem_treeFiber_notMem_iInter_closure_branchTail`,
  `treeFiber_ne_iInter_closure_branchTail`: Stone--Čech comparison map $e : \beta D \to cD$,
  compact fiber partition $K_x$, and refutation of $K_x = \bigcap_n \mathrm{cl}_{\beta D}\{x|_i
  : i \ge n\}$ (`main.tex`, line 570).
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Prefix order and countability of `BinarySeq` -/

/-- Prefix relation $s \subseteq t$ on `BinarySeq`. -/
@[expose] def BinarySeq.IsPrefix (s t : BinarySeq) : Prop :=
  s.toList <+: t.toList

theorem BinarySeq.isPrefix_def (s t : BinarySeq) :
    s.IsPrefix t = (s.toList <+: t.toList) := rfl

@[simp, grind =]
theorem BinarySeq.isPrefix_iff {s t : BinarySeq} :
    s.IsPrefix t ↔ s.toList <+: t.toList := Iff.rfl

/-- Reflexivity of `BinarySeq.IsPrefix`. -/
theorem BinarySeq.isPrefix_refl (s : BinarySeq) : s.IsPrefix s :=
  List.prefix_refl s.toList

/-- Transitivity of `BinarySeq.IsPrefix`. -/
theorem BinarySeq.IsPrefix.trans {r s t : BinarySeq}
    (h₁ : r.IsPrefix s) (h₂ : s.IsPrefix t) : r.IsPrefix t :=
  List.IsPrefix.trans h₁ h₂

/-- Antisymmetry of `BinarySeq.IsPrefix`. -/
theorem BinarySeq.isPrefix_antisymm {s t : BinarySeq}
    (h₁ : s.IsPrefix t) (h₂ : t.IsPrefix s) : s = t :=
  BinarySeq.ext (h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le))

/-- Prefix ordering on `BinarySeq` implies length monotonicity. -/
theorem BinarySeq.length_le_of_isPrefix {s t : BinarySeq} (h : s.IsPrefix t) :
    s.length ≤ t.length :=
  h.length_le

/-- Inductive step for `BinarySeq.restrict`. -/
theorem BinarySeq.restrict_succ (x : ℕ → Bool) (n : ℕ) :
    BinarySeq.restrict x (n + 1) =
      BinarySeq.ofList ((BinarySeq.restrict x n).toList ++ [x n]) := by
  simp [BinarySeq.restrict_def, List.range_succ]

/-- Indexing an initial segment `BinarySeq.restrict x n` at `k < n` yields `some (x k)`. -/
theorem BinarySeq.getElem?_restrict {x : ℕ → Bool} {n k : ℕ} (hk : k < n) :
    (BinarySeq.restrict x n).toList[k]? = some (x k) := by
  simp [BinarySeq.restrict_def, hk]

/-- Characterization of `(BinarySeq.restrict x n).IsPrefix s` by length and coordinates. -/
theorem BinarySeq.restrict_isPrefix_iff {x : ℕ → Bool} {n : ℕ} {s : BinarySeq} :
    (BinarySeq.restrict x n).IsPrefix s ↔
      n ≤ s.length ∧ ∀ k < n, s.toList[k]? = some (x k) := by
  rw [BinarySeq.isPrefix_iff, BinarySeq.length_def]
  constructor
  · rintro ⟨t, ht⟩
    have hlen_res : (BinarySeq.restrict x n).toList.length = n := BinarySeq.restrict_length x n
    have hlen : n ≤ s.toList.length := by
      rw [← ht, List.length_append, hlen_res]; exact Nat.le_add_right n t.length
    refine ⟨hlen, fun k hk ↦ ?_⟩
    rw [← ht, List.getElem?_append_left (lt_of_lt_of_eq hk hlen_res.symm)]
    exact BinarySeq.getElem?_restrict hk
  · rintro ⟨hlen, hcoord⟩
    have htake : (BinarySeq.restrict x n).toList = s.toList.take n := by
      refine List.ext_getElem? fun k ↦ ?_
      have hlen_res : (BinarySeq.restrict x n).toList.length = n := BinarySeq.restrict_length x n
      by_cases hk : k < n
      · rw [BinarySeq.getElem?_restrict hk, List.getElem?_take_of_lt hk, hcoord k hk]
      · have hn : n ≤ k := Nat.le_of_not_lt hk
        rw [List.getElem?_eq_none (le_of_eq_of_le hlen_res hn),
          List.getElem?_eq_none (le_trans (List.length_take_le n s.toList) hn)]
    rw [htake]
    exact List.take_prefix n s.toList

@[grind =]
theorem BinarySeq.restrict_isPrefix_restrict_iff {x : ℕ → Bool} {m n : ℕ} :
    (BinarySeq.restrict x m).IsPrefix (BinarySeq.restrict x n) ↔ m ≤ n := by
  rw [BinarySeq.restrict_isPrefix_iff, BinarySeq.restrict_length]
  exact ⟨fun h ↦ h.1, fun hmn ↦
    ⟨hmn, fun k hk ↦ BinarySeq.getElem?_restrict (lt_of_lt_of_le hk hmn)⟩⟩

/-- Prefix comparison along two sequences forces coordinate agreement up to shorter length. -/
theorem BinarySeq.eq_of_restrict_isPrefix_restrict {x y : ℕ → Bool} {m n : ℕ}
    (h : (BinarySeq.restrict x m).IsPrefix (BinarySeq.restrict y n)) :
    ∀ k < m, x k = y k := by
  rw [BinarySeq.restrict_isPrefix_iff, BinarySeq.restrict_length] at h
  intro k hk
  have hmem := h.2 k hk
  rw [BinarySeq.getElem?_restrict (lt_of_lt_of_le hk h.1)] at hmem
  exact (Option.some.inj hmem).symm

/-- `BinarySeq.restrict x` is injective for every $x \in 2^\omega$. -/
theorem BinarySeq.restrict_injective (x : ℕ → Bool) :
    Function.Injective (BinarySeq.restrict x) := by
  intro m n h
  simpa using congrArg BinarySeq.length h

/-- Every bounded-length level $\{s \in 2^{<\omega} \mid |s| < n\}$ is finite. -/
theorem BinarySeq.finite_length_lt (n : ℕ) : {s : BinarySeq | s.length < n}.Finite := by
  have hsub : {s : BinarySeq | s.length < n} ⊆
      Set.range (fun p : (Σ k : Fin n, Fin k → Bool) ↦ BinarySeq.ofList (List.ofFn p.2)) := by
    intro s hs
    refine ⟨⟨⟨s.length, hs⟩, fun i ↦ s.toList[i.1]'(i.2)⟩, BinarySeq.ext ?_⟩
    refine List.ext_getElem (by simp [BinarySeq.length_def]) fun i hi₁ hi₂ ↦ ?_
    simp [List.getElem_ofFn]; rfl
  exact (Set.finite_range _).subset hsub

/-- `BinarySeq` is countable. -/
theorem BinarySeq.countable : Countable BinarySeq :=
  Function.Injective.countable (f := BinarySeq.toList) fun _ _ h ↦ BinarySeq.ext h

/-- `BinarySeq` is infinite, witnessed by constant-`false` sequences of arbitrary length. -/
theorem BinarySeq.infinite : Infinite BinarySeq :=
  Infinite.of_injective (fun n : ℕ ↦ BinarySeq.ofList (List.replicate n false)) fun m n h ↦ by
    simpa using congrArg BinarySeq.length h

/-- A canonical bijection between `BinarySeq` and `ℕ`. -/
noncomputable def BinarySeq.equivNat : BinarySeq ≃ ℕ :=
  (@nonempty_denumerable BinarySeq BinarySeq.countable BinarySeq.infinite).some.eqv

/-- A canonical homeomorphism between discrete `BinarySeq` and discrete `ℕ`. -/
noncomputable def BinarySeq.homeomorphNat : BinarySeq ≃ₜ ℕ where
  toEquiv := BinarySeq.equivNat
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-! ### 2. Topology and compactification API of `TreeCompactification` -/

namespace TreeCompactification

/-- `TreeCompactification.node` is injective. -/
theorem node_injective : Function.Injective node := fun _ _ h ↦ node.inj h

/-- `TreeCompactification.branch` is injective. -/
theorem branch_injective : Function.Injective branch := fun _ _ h ↦ branch.inj h

theorem node_inj {s t : BinarySeq} : node s = node t ↔ s = t :=
  node_injective.eq_iff

theorem branch_inj {x y : ℕ → Bool} : branch x = branch y ↔ x = y :=
  branch_injective.eq_iff

@[simp]
theorem node_ne_branch (s : BinarySeq) (x : ℕ → Bool) : node s ≠ branch x := by
  intro h; cases h

@[simp]
theorem branch_ne_node (x : ℕ → Bool) (s : BinarySeq) : branch x ≠ node s := by
  intro h; cases h

/-- `TreeCompactification` is nonempty, inhabited by the empty tree node. -/
instance instInhabited : Inhabited TreeCompactification :=
  ⟨node (BinarySeq.ofList [])⟩

/-- The $n$-th wedge neighborhood $U(x, n) = \{s \in cD \mid x|_n \subseteq s\}$ around the branch
$x \in 2^\omega$. -/
@[expose] def wedge (x : ℕ → Bool) (n : ℕ) : Set TreeCompactification :=
  {t | match t with
    | node s => (BinarySeq.restrict x n).IsPrefix s
    | branch y => ∀ k < n, y k = x k}

theorem wedge_def (x : ℕ → Bool) (n : ℕ) :
    wedge x n = {t | match t with
      | node s => (BinarySeq.restrict x n).IsPrefix s
      | branch y => ∀ k < n, y k = x k} := rfl

@[simp, grind =]
theorem node_mem_wedge_iff {x : ℕ → Bool} {n : ℕ} {s : BinarySeq} :
    node s ∈ wedge x n ↔ (BinarySeq.restrict x n).IsPrefix s := Iff.rfl

@[simp, grind =]
theorem branch_mem_wedge_iff {x y : ℕ → Bool} {n : ℕ} :
    branch y ∈ wedge x n ↔ ∀ k < n, y k = x k := Iff.rfl

theorem branch_self_mem_wedge (x : ℕ → Bool) (n : ℕ) : branch x ∈ wedge x n :=
  fun _ _ ↦ rfl

@[simp]
theorem wedge_zero (x : ℕ → Bool) : wedge x 0 = Set.univ := by
  ext t; cases t <;> simp

/-- Wedge neighborhoods decrease as the prefix depth increases. -/
theorem wedge_antitone (x : ℕ → Bool) : Antitone (wedge x) := by
  intro m n hmn t ht
  cases t with
  | node s => exact (BinarySeq.restrict_isPrefix_restrict_iff.mpr hmn).trans ht
  | branch y => exact fun k hk ↦ ht k (lt_of_lt_of_le hk hmn)

/-- Two sequences agreeing below depth `n` determine the same `n`-th wedge neighborhood. -/
theorem wedge_eq_of_eq_lt {x y : ℕ → Bool} {n : ℕ} (h : ∀ k < n, y k = x k) :
    wedge y n = wedge x n := by
  ext t
  cases t with
  | node s =>
    have hres : BinarySeq.restrict y n = BinarySeq.restrict x n := by
      apply BinarySeq.ext
      simp only [BinarySeq.restrict_def, BinarySeq.toList_ofList, List.map_inj_left,
        List.mem_range]
      exact fun k hk ↦ h k hk
    simp [hres]
  | branch z =>
    simp only [branch_mem_wedge_iff]
    exact ⟨fun hz k hk ↦ (hz k hk).trans (h k hk), fun hz k hk ↦ (hz k hk).trans (h k hk).symm⟩

/-- Wedges disagreeing at a coordinate below both depths are disjoint. -/
theorem disjoint_wedge_of_ne {x y : ℕ → Bool} {m n k : ℕ} (hkm : k < m) (hkn : k < n)
    (hne : y k ≠ x k) : Disjoint (wedge x m) (wedge y n) := by
  rw [Set.disjoint_left]
  intro t htx hty
  cases t with
  | node s =>
    rw [node_mem_wedge_iff, BinarySeq.restrict_isPrefix_iff] at htx hty
    have hx := htx.2 k hkm
    rw [hty.2 k hkn] at hx
    exact hne (Option.some.inj hx)
  | branch z =>
    exact hne ((hty k hkn).symm.trans (htx k hkm))

/-- The intersection of all wedges around `x` is the singleton `{branch x}`. -/
theorem iInter_wedge_eq_singleton (x : ℕ → Bool) :
    (⋂ n : ℕ, wedge x n) = {branch x} := by
  ext t
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro ht
    cases t with
    | node s =>
      have hlen := BinarySeq.length_le_of_isPrefix (node_mem_wedge_iff.mp (ht (s.length + 1)))
      rw [BinarySeq.restrict_length] at hlen
      omega
    | branch y =>
      congr 1; funext k; exact ht (k + 1) k (Nat.lt_succ_self k)
  · rintro rfl n
    exact branch_self_mem_wedge x n

/-- The wedge topology on `TreeCompactification`: a set is open iff every branch point in it
contains a wedge neighborhood `wedge x n`. -/
instance instTopologicalSpace : TopologicalSpace TreeCompactification where
  IsOpen U := ∀ x : ℕ → Bool, branch x ∈ U → ∃ n : ℕ, wedge x n ⊆ U
  isOpen_univ _ _ := ⟨0, Set.subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨n₁, hn₁⟩ := hU x hx.1
    obtain ⟨n₂, hn₂⟩ := hV x hx.2
    exact ⟨max n₁ n₂, Set.subset_inter
      ((wedge_antitone x (le_max_left n₁ n₂)).trans hn₁)
      ((wedge_antitone x (le_max_right n₁ n₂)).trans hn₂)⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hUS, hxU⟩ := Set.mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := hS U hUS x hxU
    exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hUS)⟩

theorem isOpen_iff {U : Set TreeCompactification} :
    IsOpen U ↔ ∀ x : ℕ → Bool, branch x ∈ U → ∃ n : ℕ, wedge x n ⊆ U := Iff.rfl

/-- Every singleton `{node s}` ($s \in 2^{<\omega}$) is open in `TreeCompactification`. -/
theorem isOpen_singleton_node (s : BinarySeq) :
    IsOpen ({node s} : Set TreeCompactification) := by
  rw [isOpen_iff]; intro x hx; simp at hx

/-- Every wedge `wedge x n` is open in `TreeCompactification`. -/
theorem isOpen_wedge (x : ℕ → Bool) (n : ℕ) : IsOpen (wedge x n) := by
  rw [isOpen_iff]
  intro y hy
  exact ⟨n, (wedge_eq_of_eq_lt (branch_mem_wedge_iff.mp hy)).subset⟩

/-- Every wedge `wedge x n` is closed in `TreeCompactification`. -/
theorem isClosed_wedge (x : ℕ → Bool) (n : ℕ) : IsClosed (wedge x n) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro y hy
  rw [Set.mem_compl_iff, branch_mem_wedge_iff] at hy
  push Not at hy
  obtain ⟨k, hk, hne⟩ := hy
  refine ⟨n, ?_⟩
  rw [Set.subset_compl_iff_disjoint_right]
  exact (disjoint_wedge_of_ne hk hk hne).symm

/-- Every wedge `wedge x n` is clopen in `TreeCompactification`. -/
theorem isClopen_wedge (x : ℕ → Bool) (n : ℕ) : IsClopen (wedge x n) :=
  ⟨isClosed_wedge x n, isOpen_wedge x n⟩

/-- Neighborhood characterization at a branch point `branch x` in `TreeCompactification`. -/
theorem mem_nhds_branch_iff {U : Set TreeCompactification} {x : ℕ → Bool} :
    U ∈ 𝓝 (branch x) ↔ ∃ n : ℕ, wedge x n ⊆ U := by
  rw [mem_nhds_iff]
  exact ⟨fun ⟨V, hVU, hVo, hxV⟩ ↦ let ⟨n, hn⟩ := isOpen_iff.mp hVo x hxV; ⟨n, hn.trans hVU⟩,
    fun ⟨n, hn⟩ ↦ ⟨wedge x n, hn, isOpen_wedge x n, branch_self_mem_wedge x n⟩⟩

/-- Along every branch $x \in 2^\omega$, the finite restrictions `node (x|_n)` converge to
`branch x` in `TreeCompactification`. -/
theorem tendsto_node_restrict (x : ℕ → Bool) :
    Tendsto (fun n ↦ node (BinarySeq.restrict x n)) atTop (𝓝 (branch x)) := by
  intro U hU
  obtain ⟨m, hm⟩ := mem_nhds_branch_iff.mp hU
  rw [Filter.mem_map, Filter.mem_atTop_sets]
  exact ⟨m, fun n hmn ↦
    hm (node_mem_wedge_iff.mpr (BinarySeq.restrict_isPrefix_restrict_iff.mpr hmn))⟩

/-- `TreeCompactification.node` is continuous. -/
@[continuity, fun_prop]
theorem continuous_node : Continuous node := continuous_of_discreteTopology

/-- `TreeCompactification.node` is an open embedding. -/
theorem isOpenEmbedding_node : Topology.IsOpenEmbedding node := by
  refine .of_continuous_injective_isOpenMap continuous_node node_injective fun S _ ↦ ?_
  have himg : node '' S = ⋃ s ∈ S, ({node s} : Set TreeCompactification) := by
    ext t; simp [eq_comm]
  rw [himg]
  exact isOpen_biUnion fun s _ ↦ isOpen_singleton_node s

/-- `TreeCompactification.node` has dense range in `TreeCompactification`. -/
theorem denseRange_node : DenseRange node := by
  intro t
  rw [mem_closure_iff]
  intro U hU htU
  cases t with
  | node s => exact ⟨node s, htU, s, rfl⟩
  | branch x =>
    obtain ⟨n, hn⟩ := isOpen_iff.mp hU x htU
    exact ⟨node (BinarySeq.restrict x n),
      hn (node_mem_wedge_iff.mpr (BinarySeq.isPrefix_refl _)),
      BinarySeq.restrict x n, rfl⟩

/-- `TreeCompactification.node` is a dense embedding of `BinarySeq` into
`TreeCompactification`. -/
theorem isDenseEmbedding_node : IsDenseEmbedding node :=
  { isOpenEmbedding_node.isEmbedding with dense := denseRange_node }

/-- `TreeCompactification` is Hausdorff ($T_2$). -/
instance instT2Space : T2Space TreeCompactification where
  t2 t₁ t₂ hne := by
    cases t₁ with
    | node s₁ =>
      cases t₂ with
      | node s₂ =>
        exact ⟨{node s₁}, {node s₂}, isOpen_singleton_node s₁, isOpen_singleton_node s₂,
          rfl, rfl, Set.disjoint_singleton.mpr hne⟩
      | branch x₂ =>
        refine ⟨{node s₁}, wedge x₂ (s₁.length + 1), isOpen_singleton_node s₁,
          isOpen_wedge x₂ (s₁.length + 1), rfl, branch_self_mem_wedge _ _, ?_⟩
        rw [Set.disjoint_singleton_left, node_mem_wedge_iff]
        intro hle
        have hlen := BinarySeq.length_le_of_isPrefix hle
        rw [BinarySeq.restrict_length] at hlen
        omega
    | branch x₁ =>
      cases t₂ with
      | node s₂ =>
        refine ⟨wedge x₁ (s₂.length + 1), {node s₂}, isOpen_wedge x₁ (s₂.length + 1),
          isOpen_singleton_node s₂, branch_self_mem_wedge _ _, rfl, ?_⟩
        rw [Set.disjoint_singleton_right, node_mem_wedge_iff]
        intro hle
        have hlen := BinarySeq.length_le_of_isPrefix hle
        rw [BinarySeq.restrict_length] at hlen
        omega
      | branch x₂ =>
        obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg branch h))
        exact ⟨wedge x₁ (k + 1), wedge x₂ (k + 1), isOpen_wedge x₁ (k + 1),
          isOpen_wedge x₂ (k + 1), branch_self_mem_wedge _ _, branch_self_mem_wedge _ _,
          disjoint_wedge_of_ne (Nat.lt_succ_self k) (Nat.lt_succ_self k) hk.symm⟩

/-- Every singleton `{node s}` ($s \in 2^{<\omega}$) is clopen in `TreeCompactification`. -/
theorem isClopen_singleton_node (s : BinarySeq) :
    IsClopen ({node s} : Set TreeCompactification) :=
  ⟨isClosed_singleton, isOpen_singleton_node s⟩

/-- `TreeCompactification` is zero-dimensional. -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace TreeCompactification := by
  refine ZeroDimensionalSpace.of_hasBasis fun t ↦ ?_
  cases t with
  | node s =>
    refine ⟨Unit, fun _ ↦ True, fun _ ↦ {node s}, fun _ _ ↦ isClopen_singleton_node s, ?_⟩
    rw [Filter.hasBasis_iff]
    exact fun U ↦ ⟨fun hU ↦ ⟨(), trivial, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩,
      fun ⟨_, _, hsub⟩ ↦ mem_of_superset ((isOpen_singleton_node s).mem_nhds rfl) hsub⟩
  | branch x =>
    refine ⟨ℕ, fun _ ↦ True, wedge x, fun n _ ↦ isClopen_wedge x n, ?_⟩
    rw [Filter.hasBasis_iff]
    intro U; rw [mem_nhds_branch_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, trivial, hn⟩, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩

private def bitAt (k : ℕ) : TreeCompactification → Bool
  | node s => s.toList.getD k false
  | branch y => y k

private lemma bitAt_eq_of_mem_node_ge {k : ℕ} {s : BinarySeq} (hks : k < s.length) :
    bitAt k (node s) = s.toList[k]'(hks) := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hks]

/-- `TreeCompactification` is compact. -/
instance instCompactSpace : CompactSpace TreeCompactification := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun 𝒰 _ ↦ ?_⟩
  by_cases hnode : ∃ s : BinarySeq, ({node s} : Set TreeCompactification) ∈ 𝒰
  · obtain ⟨s, hs⟩ := hnode
    exact ⟨node s, trivial, _root_.le_trans
      (fun U hU ↦ Filter.mem_of_superset hs (Set.singleton_subset_iff.mpr (mem_pure.mp hU)))
      (pure_le_nhds (node s))⟩
  · push Not at hnode
    classical
    let x : ℕ → Bool := fun k ↦ decide ({t : TreeCompactification | bitAt k t = true} ∈ 𝒰)
    have hbit : ∀ k : ℕ, {t : TreeCompactification | bitAt k t = x k} ∈ 𝒰 := by
      intro k
      by_cases hk : {t : TreeCompactification | bitAt k t = true} ∈ 𝒰
      · have hxk : x k = true := by simp [x, hk]
        simpa [hxk] using hk
      · have hxk : x k = false := by simp [x, hk]
        have hcompl := Ultrafilter.compl_mem_iff_notMem.mpr hk
        have hcompl_eq : {t : TreeCompactification | bitAt k t = true}ᶜ =
            {t : TreeCompactification | bitAt k t = false} := by
          ext t; cases hbt : bitAt k t <;> simp [hbt]
        simpa [hxk, hcompl_eq] using hcompl
    have hnot_lt : ∀ n : ℕ, (node '' {s : BinarySeq | s.length < n})ᶜ ∈ 𝒰 := by
      intro n
      apply Ultrafilter.compl_mem_iff_notMem.mpr
      intro hmem
      obtain ⟨t, ht, huf⟩ :=
        Ultrafilter.eq_pure_of_finite_mem ((BinarySeq.finite_length_lt n).image node) hmem
      rcases ht with ⟨s, _, rfl⟩
      exact hnode s (huf ▸ Ultrafilter.mem_pure.mpr rfl)
    have hwedge : ∀ n : ℕ, wedge x n ∈ 𝒰 := by
      intro n
      have hinter : (node '' {s : BinarySeq | s.length < n})ᶜ ∩
          (⋂ k ∈ Finset.range n, {t : TreeCompactification | bitAt k t = x k}) ∈ 𝒰 :=
        Filter.inter_mem (hnot_lt n)
          ((Filter.biInter_mem (Finset.finite_toSet (Finset.range n))).mpr fun k _ ↦ hbit k)
      refine Filter.mem_of_superset hinter fun t ⟨ht_len, ht_bits⟩ ↦ ?_
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at ht_bits
      cases t with
      | node s =>
        rw [node_mem_wedge_iff, BinarySeq.restrict_isPrefix_iff]
        have hns : n ≤ s.length := by
          by_contra hlt
          exact ht_len ⟨s, Nat.lt_of_not_le hlt, rfl⟩
        refine ⟨hns, fun k hk ↦ ?_⟩
        have hks : k < s.length := lt_of_lt_of_le hk hns
        have hbit_eq := ht_bits k hk
        rw [bitAt_eq_of_mem_node_ge hks] at hbit_eq
        simp [BinarySeq.length_def] at hks
        simp [hks, hbit_eq]
      | branch y =>
        exact branch_mem_wedge_iff.mpr fun k hk ↦ ht_bits k hk
    refine ⟨branch x, trivial, fun U hU ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_nhds_branch_iff.mp hU
    exact Filter.mem_of_superset (hwedge n) hn

/-- `TreeCompactification.node : BinarySeq → TreeCompactification` is a Hausdorff
compactification of `BinarySeq`. -/
theorem isHausdorffCompactification_node : IsHausdorffCompactification node :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_node⟩

/-- `TreeCompactification.branch : (ℕ → Bool) → TreeCompactification` is continuous. -/
@[continuity, fun_prop]
theorem continuous_branch : Continuous branch := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n, hn⟩ := isOpen_iff.mp hU x hx
  refine ⟨{y : ℕ → Bool | ∀ k < n, y k = x k}, fun _ hy ↦ hn (branch_mem_wedge_iff.mpr hy), ?_,
    fun _ _ ↦ rfl⟩
  have heq : {y : ℕ → Bool | ∀ k < n, y k = x k} =
      ⋂ k ∈ Finset.range n, (fun y : ℕ → Bool ↦ y k) ⁻¹' {x k} := by
    ext y; simp
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦
    (continuous_apply (A := fun _ : ℕ ↦ Bool) k).isOpen_preimage {x k} (isOpen_discrete _)

/-- `TreeCompactification.branch : (ℕ → Bool) → TreeCompactification` is a closed embedding. -/
theorem isClosedEmbedding_branch : Topology.IsClosedEmbedding branch :=
  continuous_branch.isClosedEmbedding branch_injective

/-- The range of `branch` is the complement of the range of `node`. -/
theorem range_branch_eq_compl_range_node :
    Set.range branch = (Set.range node)ᶜ := by
  ext t; cases t <;> simp

/-- The compactification remainder of `TreeCompactification.node` equals `Set.range branch`. -/
theorem compactificationRemainder_node :
    compactificationRemainder node = Set.range branch := by
  rw [compactificationRemainder_def, range_branch_eq_compl_range_node]

/-- Closure commutes with `TreeCompactification.branch '' _`. -/
theorem closure_image_branch (S : Set (ℕ → Bool)) :
    closure (branch '' S) = branch '' closure S :=
  isClosedEmbedding_branch.closure_image_eq S

/-- Every point in the remainder `compactificationRemainder node` lies in `Set.range branch`. -/
theorem mem_range_branch_of_mem_remainder {t : TreeCompactification}
    (ht : t ∈ compactificationRemainder node) : t ∈ Set.range branch :=
  compactificationRemainder_node ▸ ht

/-- Canonical homeomorphism between the Cantor space `ℕ → Bool` and the remainder
`compactificationRemainder TreeCompactification.node`. -/
@[expose] noncomputable def cantorHomeomorphRemainder :
    (ℕ → Bool) ≃ₜ compactificationRemainder node where
  toFun x := ⟨branch x, by rw [compactificationRemainder_node]; exact ⟨x, rfl⟩⟩
  invFun t := Classical.choose (mem_range_branch_of_mem_remainder t.2)
  left_inv x := branch_injective
    (Classical.choose_spec (mem_range_branch_of_mem_remainder
      (⟨branch x, by rw [compactificationRemainder_node]; exact ⟨x, rfl⟩⟩ :
        compactificationRemainder node).2))
  right_inv t := Subtype.ext
    (Classical.choose_spec (mem_range_branch_of_mem_remainder t.2))
  continuous_toFun :=
    continuous_branch.subtype_mk fun x ↦ by rw [compactificationRemainder_node]; exact ⟨x, rfl⟩
  continuous_invFun := by
    rw [isClosedEmbedding_branch.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun t ↦
      (Classical.choose_spec (mem_range_branch_of_mem_remainder t.2)).symm

@[simp, grind =]
theorem coe_cantorHomeomorphRemainder_apply (x : ℕ → Bool) :
    (cantorHomeomorphRemainder x : TreeCompactification) = branch x := rfl

@[simp, grind =]
theorem cantorHomeomorphRemainder_symm_branch (x : ℕ → Bool) :
    cantorHomeomorphRemainder.symm
      ⟨branch x, by rw [compactificationRemainder_node]; exact ⟨x, rfl⟩⟩ = x :=
  cantorHomeomorphRemainder.symm_apply_apply x

/-- For every clopen subset $A \subseteq 2^\omega$, there exists a clopen subset $W \subseteq cD$
such that `branch ⁻¹' W = A`. -/
theorem exists_isClopen_preimage_branch_eq (A : Set (ℕ → Bool)) (hA : IsClopen A) :
    ∃ W : Set TreeCompactification, IsClopen W ∧ branch ⁻¹' W = A := by
  have hZ : IsClosed (branch '' A) :=
    isClosedEmbedding_branch.isClosed_iff_image_isClosed.mp hA.isClosed
  have hKc : IsClosed (branch '' Aᶜ) :=
    isClosedEmbedding_branch.isClosed_iff_image_isClosed.mp hA.compl.isClosed
  have hsub : branch '' A ⊆ (branch '' Aᶜ)ᶜ := by
    rintro _ ⟨x, hxA, rfl⟩ ⟨y, hyAc, hyx⟩
    exact hyAc ((branch_injective hyx) ▸ hxA)
  obtain ⟨W, hW_clopen, hW_sub, hW_compl⟩ :=
    exists_clopen_of_closed_subset_open hZ hKc.isOpen_compl hsub
  refine ⟨W, hW_clopen, Set.ext fun x ↦ ⟨fun hxW ↦ ?_, fun hxA ↦ hW_sub ⟨x, hxA, rfl⟩⟩⟩
  by_contra hxAc
  exact (hW_compl hxW) ⟨x, hxAc, rfl⟩

/-- For every clopen subset $A \subseteq 2^\omega$, there exists a continuous function
$f : C(cD, \mathbb{R})$ taking values in $\{0, 1\}$ with $f[A] = \{0\}$ and
$f[2^\omega \setminus A] = \{1\}$. -/
theorem exists_continuous_zero_one_of_isClopen (A : Set (ℕ → Bool)) (hA : IsClopen A) :
    ∃ f : C(TreeCompactification, ℝ),
      (∀ t : TreeCompactification, f t = 0 ∨ f t = 1) ∧
      (∀ x : ℕ → Bool, f (branch x) = 0 ↔ x ∈ A) ∧
      (∀ x : ℕ → Bool, f (branch x) = 1 ↔ x ∉ A) := by
  classical
  obtain ⟨W, hW_clopen, hW_pre⟩ := exists_isClopen_preimage_branch_eq A hA
  let g : TreeCompactification → ℝ := fun t ↦ if t ∈ W then 0 else 1
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro U _
    have hsplit : g ⁻¹' U =
        (if (0 : ℝ) ∈ U then W else ∅) ∪ (if (1 : ℝ) ∈ U then Wᶜ else ∅) := by
      ext t
      by_cases ht : t ∈ W <;> by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U <;>
        simp [g, ht, h0, h1]
    rw [hsplit]
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact hW_clopen.isOpen
      · exact isOpen_empty
    · split_ifs
      · exact hW_clopen.compl.isOpen
      · exact isOpen_empty
  refine ⟨⟨g, hg_cont⟩, fun t ↦ by by_cases ht : t ∈ W <;> simp [g, ht], ?_, ?_⟩
  · intro x
    have hx : branch x ∈ W ↔ x ∈ A := by rw [← hW_pre]; rfl
    by_cases hmem : branch x ∈ W <;> simp [g, hmem, ← hx]
  · intro x
    have hx : branch x ∈ W ↔ x ∈ A := by rw [← hW_pre]; rfl
    by_cases hmem : branch x ∈ W <;> simp [g, hmem, ← hx]

/-- Depth decay weight on `TreeCompactification`, sending each node $s \in 2^{<\omega}$ to
$(1/2)^{|s|}$ and every branch point $x \in 2^\omega$ to $0$. -/
@[expose] noncomputable def depthDecay : TreeCompactification → ℝ
  | node s => (1 / 2 : ℝ) ^ s.length
  | branch _ => 0

@[simp, grind =]
theorem depthDecay_node (s : BinarySeq) :
    depthDecay (node s) = (1 / 2 : ℝ) ^ s.length := rfl

@[simp, grind =]
theorem depthDecay_branch (x : ℕ → Bool) :
    depthDecay (branch x) = 0 := rfl

/-- `TreeCompactification.depthDecay` is continuous on `TreeCompactification`. -/
@[continuity, fun_prop]
theorem continuous_depthDecay : Continuous depthDecay := by
  rw [continuous_iff_continuousAt]
  intro t
  cases t with
  | node s =>
    rw [ContinuousAt]
    have hnhds : 𝓝 (node s) = pure (node s) :=
      le_antisymm (le_pure_iff.mpr (mem_nhds_iff.mpr
        ⟨{node s}, Set.Subset.rfl, isOpen_singleton_node s, rfl⟩)) (pure_le_nhds (node s))
    rw [hnhds]
    exact tendsto_pure_nhds depthDecay (node s)
  | branch x =>
    rw [ContinuousAt, depthDecay_branch, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [mem_nhds_branch_iff.mpr ⟨n, Set.Subset.rfl⟩] with u hu
    cases u with
    | node s =>
      have hlen : n ≤ s.length := by
        have h1 := BinarySeq.length_le_of_isPrefix (node_mem_wedge_iff.mp hu)
        rwa [BinarySeq.restrict_length] at h1
      rw [depthDecay_node, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact lt_of_le_of_lt
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen) hn
    | branch y =>
      simpa using hε

end TreeCompactification

/-! ### 3. Stone--Čech comparison map $e : \beta D \to cD$ and fiber partition $K_x$ -/

/-- The canonical continuous Stone--Čech comparison map $e : \beta D \to cD$ extending
`TreeCompactification.node : BinarySeq → TreeCompactification`. -/
@[expose] noncomputable def treeStoneCechMap : C(StoneCech BinarySeq, TreeCompactification) :=
  ⟨stoneCechExtend TreeCompactification.continuous_node,
    continuous_stoneCechExtend TreeCompactification.continuous_node⟩

theorem treeStoneCechMap_def :
    (treeStoneCechMap : StoneCech BinarySeq → TreeCompactification) =
      stoneCechExtend TreeCompactification.continuous_node := rfl

@[simp, grind =]
theorem treeStoneCechMap_stoneCechUnit (s : BinarySeq) :
    treeStoneCechMap (stoneCechUnit s) = TreeCompactification.node s :=
  stoneCechExtend_stoneCechUnit TreeCompactification.continuous_node s

/-- Composition of `treeStoneCechMap` with `stoneCechUnit` recovers `TreeCompactification.node`. -/
theorem treeStoneCechMap_comp_stoneCechUnit :
    (treeStoneCechMap : StoneCech BinarySeq → TreeCompactification) ∘ stoneCechUnit =
      TreeCompactification.node :=
  stoneCechExtend_extends TreeCompactification.continuous_node

/-- `treeStoneCechMap : StoneCech BinarySeq → TreeCompactification` is surjective. -/
theorem surjective_treeStoneCechMap : Function.Surjective treeStoneCechMap :=
  isHausdorffCompactification_stoneCechUnit.surjective_of_continuous_comp_eq
    TreeCompactification.isHausdorffCompactification_node
    treeStoneCechMap.continuous
    treeStoneCechMap_comp_stoneCechUnit

/-- `treeStoneCechMap z = TreeCompactification.node s` if and only if `z = stoneCechUnit s`. -/
theorem treeStoneCechMap_eq_node_iff {z : StoneCech BinarySeq} {s : BinarySeq} :
    treeStoneCechMap z = TreeCompactification.node s ↔ z = stoneCechUnit s :=
  ⟨fun h ↦ isHausdorffCompactification_stoneCechUnit.eq_apply_of_map_eq
    TreeCompactification.isHausdorffCompactification_node
    treeStoneCechMap.continuous treeStoneCechMap_comp_stoneCechUnit h,
    fun h ↦ h ▸ treeStoneCechMap_stoneCechUnit s⟩

/-- `treeStoneCechMap z ∈ Set.range TreeCompactification.node` if and only if
`z ∈ Set.range stoneCechUnit`. -/
theorem treeStoneCechMap_mem_range_node_iff {z : StoneCech BinarySeq} :
    treeStoneCechMap z ∈ Set.range TreeCompactification.node ↔
      z ∈ Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq) :=
  Set.ext_iff.mp (isHausdorffCompactification_stoneCechUnit.preimage_range_eq
    TreeCompactification.isHausdorffCompactification_node
    treeStoneCechMap.continuous treeStoneCechMap_comp_stoneCechUnit) z

/-- The fiber $K_x = \{u \in D^* \mid e(u) = x\}$ in the Stone--Čech remainder
$D^* = (\mathrm{range}(\eta_D))^c$ over a branch $x \in 2^\omega$. -/
@[expose] noncomputable def treeFiber (x : ℕ → Bool) : Set (StoneCech BinarySeq) :=
  (Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq))ᶜ ∩
    treeStoneCechMap ⁻¹' {TreeCompactification.branch x}

theorem treeFiber_def (x : ℕ → Bool) :
    treeFiber x = (Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq))ᶜ ∩
      treeStoneCechMap ⁻¹' {TreeCompactification.branch x} := rfl

/-- `treeFiber x` equals the full fiber `treeStoneCechMap ⁻¹' {TreeCompactification.branch x}`. -/
theorem treeFiber_eq_preimage (x : ℕ → Bool) :
    treeFiber x = treeStoneCechMap ⁻¹' {TreeCompactification.branch x} := by
  ext u
  refine ⟨fun h ↦ h.2, fun hu ↦ ⟨fun hrange ↦ ?_, hu⟩⟩
  obtain ⟨s, hs⟩ := treeStoneCechMap_mem_range_node_iff.mpr hrange
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hu
  exact TreeCompactification.node_ne_branch s x (hs.trans hu)

@[simp, grind =]
theorem mem_treeFiber_iff {x : ℕ → Bool} {u : StoneCech BinarySeq} :
    u ∈ treeFiber x ↔ treeStoneCechMap u = TreeCompactification.branch x := by
  rw [treeFiber_eq_preimage, Set.mem_preimage, Set.mem_singleton_iff]

/-- Every `treeFiber x` is contained in the Stone--Čech remainder $D^*$. -/
theorem treeFiber_subset_compl_range (x : ℕ → Bool) :
    treeFiber x ⊆ (Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq))ᶜ :=
  Set.inter_subset_left

/-- Every fiber `treeFiber x` is closed in `StoneCech BinarySeq`. -/
theorem isClosed_treeFiber (x : ℕ → Bool) : IsClosed (treeFiber x) := by
  rw [treeFiber_eq_preimage]
  exact isClosed_singleton.preimage treeStoneCechMap.continuous

/-- Every fiber `treeFiber x` is compact in `StoneCech BinarySeq`. -/
theorem isCompact_treeFiber (x : ℕ → Bool) : IsCompact (treeFiber x) :=
  (isClosed_treeFiber x).isCompact

/-- Every fiber `treeFiber x` is nonempty. -/
theorem nonempty_treeFiber (x : ℕ → Bool) : (treeFiber x).Nonempty := by
  obtain ⟨u, hu⟩ := surjective_treeStoneCechMap (TreeCompactification.branch x)
  exact ⟨u, mem_treeFiber_iff.mpr hu⟩

/-- The fibers `treeFiber x` ($x \in 2^\omega$) are pairwise disjoint. -/
theorem pairwise_disjoint_treeFiber : Pairwise (Disjoint on treeFiber) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro u hux huy
  exact hxy (TreeCompactification.branch_injective
    ((mem_treeFiber_iff.mp hux).symm.trans (mem_treeFiber_iff.mp huy)))

/-- The fibers `treeFiber x` ($x \in 2^\omega$) partition the Stone--Čech remainder $D^*$. -/
theorem iUnion_treeFiber_eq_compl_range :
    (⋃ x : ℕ → Bool, treeFiber x) =
      (Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq))ᶜ := by
  ext u
  simp only [Set.mem_iUnion, mem_treeFiber_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨x, hx⟩ hrange
    obtain ⟨s, hs⟩ := treeStoneCechMap_mem_range_node_iff.mpr hrange
    exact TreeCompactification.node_ne_branch s x (hs.trans hx)
  · intro hu
    rw [← treeStoneCechMap_mem_range_node_iff] at hu
    cases he : treeStoneCechMap u with
    | node s => exact False.elim (hu ⟨s, he.symm⟩)
    | branch x => exact ⟨x, rfl⟩

/-- The closure in $\beta D$ of the $n$-th wedge $\{s \in D \mid x|_n \subseteq s\}$ equals the
preimage $e^{-1}(U(x, n))$. -/
theorem closure_stoneCechUnit_wedge_eq_preimage (x : ℕ → Bool) (n : ℕ) :
    closure (stoneCechUnit '' {s : BinarySeq | (BinarySeq.restrict x n).IsPrefix s}) =
      treeStoneCechMap ⁻¹' TreeCompactification.wedge x n := by
  have hinter : treeStoneCechMap ⁻¹' TreeCompactification.wedge x n ∩
      Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq) =
      stoneCechUnit '' {s : BinarySeq | (BinarySeq.restrict x n).IsPrefix s} := by
    ext z
    constructor
    · rintro ⟨hz, s, rfl⟩
      exact ⟨s, by simpa [TreeCompactification.node_mem_wedge_iff] using hz, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by simpa [TreeCompactification.node_mem_wedge_iff] using hs, s, rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_
      ((TreeCompactification.isClosed_wedge x n).preimage treeStoneCechMap.continuous)
    rw [← hinter]
    exact Set.inter_subset_left
  · calc
      treeStoneCechMap ⁻¹' TreeCompactification.wedge x n
        ⊆ closure (treeStoneCechMap ⁻¹' TreeCompactification.wedge x n ∩
            Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq)) :=
          denseRange_stoneCechUnit.open_subset_closure_inter
            ((TreeCompactification.isOpen_wedge x n).preimage treeStoneCechMap.continuous)
      _ = closure (stoneCechUnit '' {s : BinarySeq | (BinarySeq.restrict x n).IsPrefix s}) := by
          rw [hinter]

/-- Exact characterization of $K_x$ as the intersection of closures of full wedges in $D$:
$K_x = \bigcap_n \mathrm{cl}_{\beta D}\{s \in D \mid x|_n \subseteq s\}$. -/
theorem treeFiber_eq_iInter_closure_wedge (x : ℕ → Bool) :
    treeFiber x =
      ⋂ n : ℕ, closure (stoneCechUnit '' {s : BinarySeq | (BinarySeq.restrict x n).IsPrefix s})
        := by
  simp_rw [closure_stoneCechUnit_wedge_eq_preimage]
  rw [← Set.preimage_iInter, TreeCompactification.iInter_wedge_eq_singleton, treeFiber_eq_preimage]

/-- The intersection $\bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$ of branch-tail closures is
contained in $K_x$. -/
theorem iInter_closure_branchTail_subset_treeFiber (x : ℕ → Bool) :
    (⋂ n : ℕ, closure (stoneCechUnit '' (BinarySeq.restrict x '' Set.Ici n))) ⊆
      treeFiber x := by
  rw [treeFiber_eq_iInter_closure_wedge]
  refine Set.iInter_mono fun n ↦ closure_mono (Set.image_mono ?_)
  rintro s ⟨i, hi, rfl⟩
  exact BinarySeq.restrict_isPrefix_restrict_iff.mpr hi

/-- The intersection $\bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$ of branch-tail closures is
nonempty. -/
theorem nonempty_iInter_closure_branchTail (x : ℕ → Bool) :
    (⋂ n : ℕ, closure (stoneCechUnit '' (BinarySeq.restrict x '' Set.Ici n))).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (stoneCechUnit '' (BinarySeq.restrict x '' Set.Ici n)))
    (fun n ↦ closure_mono (Set.image_mono (Set.image_mono
      (Set.Ici_subset_Ici.mpr (Nat.le_succ n)))))
    (fun n ↦ ⟨stoneCechUnit (BinarySeq.restrict x n),
      subset_closure ⟨BinarySeq.restrict x n, ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩, rfl⟩⟩)
    isClosed_closure.isCompact
    fun _ ↦ isClosed_closure

private def offBranch (x : ℕ → Bool) (n : ℕ) : BinarySeq :=
  BinarySeq.ofList ((BinarySeq.restrict x n).toList ++ [!(x n)])

private lemma offBranch_length (x : ℕ → Bool) (n : ℕ) :
    (offBranch x n).length = n + 1 := by
  simp [offBranch, BinarySeq.length_def, BinarySeq.restrict_def]

private lemma restrict_isPrefix_offBranch {x : ℕ → Bool} {n i : ℕ} (hni : n ≤ i) :
    (BinarySeq.restrict x n).IsPrefix (offBranch x i) := by
  rw [BinarySeq.isPrefix_iff]
  have h1 : (BinarySeq.restrict x n).IsPrefix (BinarySeq.restrict x i) :=
    BinarySeq.restrict_isPrefix_restrict_iff.mpr hni
  have h2 : (BinarySeq.restrict x i).toList <+: (offBranch x i).toList := by
    simp [offBranch]
  exact (BinarySeq.isPrefix_iff.mp h1).trans h2

private lemma offBranch_notMem_range_restrict (x : ℕ → Bool) (n : ℕ) :
    offBranch x n ∉ Set.range (BinarySeq.restrict x) := by
  rintro ⟨m, hm⟩
  have hlen : m = n + 1 := by simpa [offBranch_length] using congrArg BinarySeq.length hm
  subst hlen
  have hget := congrArg (fun s : BinarySeq ↦ s.toList[n]?) hm
  have hlhs : (BinarySeq.restrict x (n + 1)).toList[n]? = some (x n) :=
    BinarySeq.getElem?_restrict (Nat.lt_succ_self n)
  have hrhs : (offBranch x n).toList[n]? = some (!(x n)) := by
    have hlen_res : (BinarySeq.restrict x n).toList.length = n := by simp [BinarySeq.restrict_def]
    simp [offBranch, hlen_res]
  rw [hlhs, hrhs] at hget
  exact Bool.not_ne_self (x n) (Option.some.inj hget.symm)

/-- Counterexample refuting the converse of `iInter_closure_branchTail_subset_treeFiber`: for every
branch $x \in 2^\omega$, there exists $u \in K_x$ outside
$\bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$. -/
theorem exists_mem_treeFiber_notMem_iInter_closure_branchTail (x : ℕ → Bool) :
    ∃ u ∈ treeFiber x,
      u ∉ ⋂ n : ℕ, closure (stoneCechUnit '' (BinarySeq.restrict x '' Set.Ici n)) := by
  classical
  have hne : (⋂ n : ℕ, closure (stoneCechUnit '' (offBranch x '' Set.Ici n))).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (stoneCechUnit '' (offBranch x '' Set.Ici n)))
      (fun n ↦ closure_mono (Set.image_mono (Set.image_mono
        (Set.Ici_subset_Ici.mpr (Nat.le_succ n)))))
      (fun n ↦ ⟨stoneCechUnit (offBranch x n),
        subset_closure ⟨offBranch x n, ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩, rfl⟩⟩)
      isClosed_closure.isCompact
      fun _ ↦ isClosed_closure
  obtain ⟨u, hu⟩ := hne
  refine ⟨u, ?_, ?_⟩
  · rw [treeFiber_eq_iInter_closure_wedge]
    refine Set.mem_iInter.mpr fun n ↦ closure_mono (Set.image_mono ?_) (Set.mem_iInter.mp hu n)
    rintro s ⟨i, hi, rfl⟩
    exact restrict_isPrefix_offBranch hi
  · let g : BinarySeq → Bool := fun s ↦ decide (s ∈ Set.range (offBranch x))
    let G : StoneCech BinarySeq → Bool := stoneCechExtend (continuous_of_discreteTopology (f := g))
    have hG_cont : Continuous G := continuous_stoneCechExtend _
    have hG_true : G u = true := by
      have hsub : stoneCechUnit '' (offBranch x '' Set.Ici 0) ⊆ G ⁻¹' {true} := by
        rintro _ ⟨s, ⟨i, _, rfl⟩, rfl⟩
        simp [G, g]
      exact (closure_minimal hsub (isClosed_discrete {true} |>.preimage hG_cont))
        (Set.mem_iInter.mp hu 0)
    intro hu_tail
    have hG_false : G u = false := by
      have hsub : stoneCechUnit '' (BinarySeq.restrict x '' Set.Ici 0) ⊆ G ⁻¹' {false} := by
        rintro _ ⟨s, ⟨i, _, rfl⟩, rfl⟩
        have hnot : ∀ n : ℕ, offBranch x n ≠ BinarySeq.restrict x i := fun n hn ↦
          offBranch_notMem_range_restrict x n ⟨i, hn.symm⟩
        simp [G, g, hnot]
      exact (closure_minimal hsub (isClosed_discrete {false} |>.preimage hG_cont))
        (Set.mem_iInter.mp hu_tail 0)
    rw [hG_true] at hG_false
    cases hG_false

/-- For every branch $x \in 2^\omega$,
$K_x \neq \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$. -/
theorem treeFiber_ne_iInter_closure_branchTail (x : ℕ → Bool) :
    treeFiber x ≠ ⋂ n : ℕ, closure (stoneCechUnit '' (BinarySeq.restrict x '' Set.Ici n)) := by
  intro h
  obtain ⟨u, huK, hu_not⟩ := exists_mem_treeFiber_notMem_iInter_closure_branchTail x
  exact hu_not (h ▸ huK)

end Papers.arxiv_2211_16545
