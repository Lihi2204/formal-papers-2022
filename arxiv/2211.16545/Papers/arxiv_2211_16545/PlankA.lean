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

public import PaperLib.Topology.ContinuousMap.CEmbedded
public import Papers.arxiv_2211_16545.CantorSplitting
public import Papers.arxiv_2211_16545.Helpers
public import Papers.arxiv_2211_16545.TreeCompactification

import PaperLib.MeasureTheory.Constructions.BaireRealcompact

/-!
# The Realcompact Plank $\mathbb{A}$ ($R$ Is $C^*$-Embedded, Not $C$-Embedded)

This module constructs the plank $\mathbb{A} \subseteq \mathfrak{C} \times \beta D$ from
Section 5 ("Another plank") of Dow--Hart--van Mill--Vermeer, *Some realcompact spaces*
(`arXiv:2211.16545`), where $\mathfrak{C} = 2^\omega \cup \{\infty\}$ is the one-point
Lindelöfication `CantorLindelof` and $D = 2^{<\omega}$ is the countable discrete binary tree
`BinarySeq` with tree compactification $cD$ and fiber decomposition
$D^* = \bigsqcup_{x \in 2^\omega} K_x$.

We prove that the right-hand side $R = \{\infty\} \times D$ is a closed copy of $\mathbb{N}$ that
is $C^*$-embedded in $R \cup (2^\omega \times \beta D)$ and in $\mathbb{A}$, yet not
$C$-embedded in $\mathbb{A}$, while $\mathbb{A}$ itself is realcompact. Explicit $C$-embedded
branch sets $N_x$, infinite antichain analysis, $|C(\mathbb{A}, \mathbb{R})| = \mathfrak{c}$, and
bounds on $\kappa$ for Question 1 live in `Papers.arxiv_2211_16545.PlankASubsets`.

## Main declarations

- `plankASet`, `PlankA`, `plankANode`, `plankARightNode`, `t35Space_plankA`, `plankARight`,
  `plankATop`, `plankASlice`, `isClopen_plankASlice`, `isClosed_plankARight`,
  `binarySeqHomeomorphPlankARight`, `isClosedCopyOfNat_plankARight`, `isClosed_plankATop`,
  `not_compactSpace_plankA`: the plank $\mathbb{A}$, its right-hand side $R$, its top line $T$,
  Tychonoff separation, subspace structure, and non-compactness.
- `plankAExtendedSet`, `PlankAExtended`, `plankARightExtended`,
  `isCStarEmbedded_plankARight_extended`, `isCStarEmbedded_plankARight`:
  $C^*$-embedding of $R$ in $R \cup (2^\omega \times \beta D)$ and in $\mathbb{A}$.
- `continuous_plankANode_left`, `mem_closure_plankA_of_mem_closure_stoneCech`,
  `not_isCEmbedded_plankARight`: failure of $C$-embedding of $R$ in $\mathbb{A}$.
- `plankASlice_mem_zeroSets`, `plankATop_mem_zeroSets`, `plankATopPiece`,
  `plankATopPiece_mem_zeroSets_of_isClopen`, `isRealcompactSpace_plankA`:
  zero-set decomposition and realcompactness of $\mathbb{A}$.

## Source correspondence

- `main.tex`:
  - Construction of $\mathbb{A}$, right-hand side $R$, and top line $T$: `plankASet`, `PlankA`,
    `plankARight`, `plankATop`, `isClosedCopyOfNat_plankARight`, `isClosed_plankATop`,
    `not_compactSpace_plankA`.
  - $R$ is $C^*$-embedded in $R \cup (2^\omega \times \beta D)$ and in $\mathbb{A}$:
    `plankAExtendedSet`, `PlankAExtended`, `plankARightExtended`,
    `isCStarEmbedded_plankARight_extended`, `isCStarEmbedded_plankARight`.
  - $R$ is not $C$-embedded in $\mathbb{A}$: `not_isCEmbedded_plankARight`.
  - $\mathbb{A}$ is realcompact: `plankASlice`, `plankASlice_mem_zeroSets`,
    `plankATop_mem_zeroSets`, `plankATopPiece`, `plankATopPiece_mem_zeroSets_of_isClopen`,
    `isRealcompactSpace_plankA`.

## Formalization notes

- In `main.tex` (`\label{sec:another.plank}`, line 570,
  *"$R$ is not $C$-embedded"*), the proof writes
  $K_x = \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\}$; we use the valid nonempty inclusion
  $\emptyset \neq \bigcap_n \mathrm{cl}_{\beta D}\{x|_i : i \ge n\} \subseteq K_x$
  (`nonempty_iInter_closure_branchTail`, `iInter_closure_branchTail_subset_treeFiber` in
  `TreeCompactification`) to deduce `not_isCEmbedded_plankARight`.
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology unitInterval TopologicalSpace
open scoped BoundedContinuousFunction

/-! ### 1. The plank $\mathbb{A}$, its right-hand side $R$, and its top line $T$ -/

/-- Underlying subset $\mathbb{A} = (\mathfrak{C} \times D) \cup \bigcup_{x \in 2^\omega}
\{x\} \times K_x$ inside $\mathfrak{C} \times \beta D$. -/
@[expose] def plankASet : Set (CantorLindelof × StoneCech BinarySeq) :=
  {p | p.2 ∈ Set.range stoneCechUnit ∨
    ∃ x : ℕ → Bool, p.1 = OnePointLindelof.some x ∧ p.2 ∈ treeFiber x}

theorem plankASet_def :
    plankASet =
      {p : CantorLindelof × StoneCech BinarySeq |
        p.2 ∈ Set.range stoneCechUnit ∨
          ∃ x : ℕ → Bool, p.1 = OnePointLindelof.some x ∧ p.2 ∈ treeFiber x} := rfl

@[simp, grind =]
theorem mem_plankASet_iff {p : CantorLindelof × StoneCech BinarySeq} :
    p ∈ plankASet ↔
      p.2 ∈ Set.range stoneCechUnit ∨
        ∃ x : ℕ → Bool, p.1 = OnePointLindelof.some x ∧ p.2 ∈ treeFiber x := Iff.rfl

/-- The plank $\mathbb{A} = (\mathfrak{C} \times D) \cup \bigcup_{x \in 2^\omega} \{x\} \times K_x$
equipped with the subspace topology inherited from $\mathfrak{C} \times \beta D$. -/
abbrev PlankA : Type := ↥plankASet

/-- Inclusion of a horizontal-node pair $(y, \eta_D(s)) \in \mathfrak{C} \times D$ into
`PlankA`. -/
@[expose] noncomputable def plankANode (y : CantorLindelof) (s : BinarySeq) : PlankA :=
  ⟨(y, stoneCechUnit s), Or.inl ⟨s, rfl⟩⟩

theorem plankANode_def (y : CantorLindelof) (s : BinarySeq) :
    plankANode y s = ⟨(y, stoneCechUnit s), Or.inl ⟨s, rfl⟩⟩ := rfl

@[simp, grind =]
theorem coe_plankANode (y : CantorLindelof) (s : BinarySeq) :
    (plankANode y s).1 = (y, stoneCechUnit s) := rfl

/-- Inclusion of a right-edge node $(\infty, \eta_D(s))$ into `PlankA`. -/
@[expose] noncomputable def plankARightNode (s : BinarySeq) : PlankA :=
  plankANode OnePointLindelof.infty s

theorem plankARightNode_def (s : BinarySeq) :
    plankARightNode s = plankANode OnePointLindelof.infty s := rfl

@[simp, grind =]
theorem coe_plankARightNode (s : BinarySeq) :
    (plankARightNode s).1 = (OnePointLindelof.infty, stoneCechUnit s) := rfl

/-- `plankARightNode` is injective. -/
theorem plankARightNode_injective : Function.Injective plankARightNode := by
  intro s t h
  have h2 : (plankARightNode s).1.2 = (plankARightNode t).1.2 :=
    congrArg (fun p : PlankA ↦ p.1.2) h
  exact isEmbedding_stoneCechUnit.injective h2

/-- `PlankA` is inhabited by $(\infty, \eta_D(\emptyset))$. -/
noncomputable scoped instance instInhabitedPlankA : Inhabited PlankA :=
  ⟨plankARightNode (BinarySeq.ofList [])⟩

/-- `PlankA` is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
scoped instance instT35SpacePlankA : T35Space PlankA := by
  have : NormalSpace (StoneCech BinarySeq) := NormalSpace.of_compactSpace_r1Space
  exact IsEmbedding.subtypeVal.t35Space

/-- The plank $\mathbb{A}$ is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
theorem t35Space_plankA : T35Space PlankA :=
  instT35SpacePlankA

/-- The right-hand side $R = \{\infty\} \times D$ of the plank $\mathbb{A}$. -/
@[expose] def plankARight : Set PlankA :=
  {p | p.1.1 = OnePointLindelof.infty}

theorem plankARight_def :
    plankARight = {p : PlankA | p.1.1 = OnePointLindelof.infty} := rfl

@[simp, grind =]
theorem mem_plankARight_iff {p : PlankA} :
    p ∈ plankARight ↔ p.1.1 = OnePointLindelof.infty := Iff.rfl

/-- Every right-edge node `plankARightNode s` lies in `plankARight`. -/
theorem plankARightNode_mem_plankARight (s : BinarySeq) :
    plankARightNode s ∈ plankARight := rfl

/-- `plankARight` coincides with the range of `plankARightNode`. -/
theorem plankARight_eq_range_plankARightNode :
    plankARight = Set.range plankARightNode := by
  ext p
  constructor
  · intro hp
    rw [mem_plankARight_iff] at hp
    rcases p.2 with ⟨s, hs⟩ | ⟨x, hx, _⟩
    · exact ⟨s, Subtype.ext (Prod.ext hp.symm hs)⟩
    · exact False.elim (OnePointLindelof.infty_ne_some x (hp.symm.trans hx))
  · rintro ⟨s, rfl⟩
    rfl

/-- The top line $T = \bigcup_{x \in 2^\omega} \{x\} \times K_x$ of the plank $\mathbb{A}$. -/
@[expose] def plankATop : Set PlankA :=
  {p | p.1.2 ∉ Set.range stoneCechUnit}

theorem plankATop_def :
    plankATop = {p : PlankA | p.1.2 ∉ Set.range stoneCechUnit} := rfl

@[simp, grind =]
theorem mem_plankATop_iff {p : PlankA} :
    p ∈ plankATop ↔ p.1.2 ∉ Set.range stoneCechUnit := Iff.rfl

/-- Characterization of the top line $T$ as $\bigcup_{x \in 2^\omega} \{x\} \times K_x$. -/
theorem mem_plankATop_iff_exists_treeFiber {p : PlankA} :
    p ∈ plankATop ↔
      ∃ x : ℕ → Bool, p.1.1 = OnePointLindelof.some x ∧ p.1.2 ∈ treeFiber x := by
  rw [mem_plankATop_iff]
  constructor
  · intro hnot
    exact p.2.resolve_left hnot
  · rintro ⟨x, _, hfib⟩
    exact treeFiber_subset_compl_range x hfib

/-- The horizontal slice $\mathfrak{C} \times \{\eta_D(s)\}$ in `PlankA` at a node
$s \in 2^{<\omega}$. -/
@[expose] def plankASlice (s : BinarySeq) : Set PlankA :=
  {p | p.1.2 = stoneCechUnit s}

theorem plankASlice_def (s : BinarySeq) :
    plankASlice s = {p : PlankA | p.1.2 = stoneCechUnit s} := rfl

@[simp, grind =]
theorem mem_plankASlice_iff {s : BinarySeq} {p : PlankA} :
    p ∈ plankASlice s ↔ p.1.2 = stoneCechUnit s := Iff.rfl

/-- Every horizontal slice `plankASlice s` is clopen in `PlankA`. -/
theorem isClopen_plankASlice (s : BinarySeq) : IsClopen (plankASlice s) :=
  (isClopen_singleton_stoneCechUnit_of_discrete s).preimage
    (continuous_snd.comp continuous_subtype_val)

/-- `plankARight` is closed in `PlankA`. -/
theorem isClosed_plankARight : IsClosed plankARight :=
  isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)

/-- The subspace `plankARight` carries the discrete topology. -/
scoped instance instDiscreteTopologyPlankARight : DiscreteTopology ↥plankARight := by
  rw [discreteTopology_iff_isOpen_singleton]; intro a
  obtain ⟨s, hs⟩ : a.1 ∈ Set.range plankARightNode := plankARight_eq_range_plankARightNode ▸ a.2
  refine isOpen_induced_iff.mpr ⟨plankASlice s, (isClopen_plankASlice s).isOpen, ?_⟩
  ext b
  simp only [Set.mem_preimage, mem_plankASlice_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  exact ⟨fun hb ↦ Prod.ext (b.2.trans a.2.symm) (hb.trans (congrArg (fun p : PlankA ↦ p.1.2) hs)),
    fun hba ↦ by rw [hba]; exact congrArg (fun p : PlankA ↦ p.1.2) hs.symm⟩

/-- Every point of `plankARight` lies in `Set.range plankARightNode`. -/
theorem mem_range_plankARightNode_of_mem {p : PlankA} (hp : p ∈ plankARight) :
    p ∈ Set.range plankARightNode :=
  plankARight_eq_range_plankARightNode ▸ hp

/-- Canonical homeomorphism between `BinarySeq` and the right-hand side `plankARight`. -/
noncomputable def binarySeqHomeomorphPlankARight : BinarySeq ≃ₜ ↥plankARight where
  toFun s := ⟨plankARightNode s, rfl⟩
  invFun a := Classical.choose (mem_range_plankARightNode_of_mem a.2)
  left_inv s := plankARightNode_injective
    (Classical.choose_spec
      (mem_range_plankARightNode_of_mem (rfl : plankARightNode s ∈ plankARight)))
  right_inv a := Subtype.ext (Classical.choose_spec (mem_range_plankARightNode_of_mem a.2))
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp, grind =]
theorem coe_binarySeqHomeomorphPlankARight_apply (s : BinarySeq) :
    (binarySeqHomeomorphPlankARight s : PlankA) = plankARightNode s := by rfl

/-- The right-hand side $R$ is a closed copy of $\mathbb{N}$ in $\mathbb{A}$. -/
theorem isClosedCopyOfNat_plankARight : IsClosedCopyOfNat plankARight := by
  rw [isClosedCopyOfNat_iff]
  exact ⟨isClosed_plankARight,
    ⟨binarySeqHomeomorphPlankARight.symm.trans BinarySeq.homeomorphNat⟩⟩

/-- The top line $T$ is closed in $\mathbb{A}$. -/
theorem isClosed_plankATop : IsClosed plankATop :=
  isOpen_range_stoneCechUnit_of_discrete.isClosed_compl.preimage
    (continuous_snd.comp continuous_subtype_val)

/-- The plank $\mathbb{A}$ is not compact. -/
theorem not_compactSpace_plankA : ¬ CompactSpace PlankA := by
  intro _
  have hcomp_R : IsCompact plankARight := isClosed_plankARight.isCompact
  have : CompactSpace ↥plankARight := isCompact_iff_compactSpace.mp hcomp_R
  have : CompactSpace BinarySeq := binarySeqHomeomorphPlankARight.symm.compactSpace
  exact Set.infinite_univ (isCompact_univ (X := BinarySeq)).finite_of_discrete

/-! ### 2. $R$ is $C^*$-embedded in $R \cup (2^\omega \times \beta D)$ and in $\mathbb{A}$ -/

/-- The larger ambient subspace $R \cup (2^\omega \times \beta D) \subseteq \mathfrak{C} \times
\beta D$ containing $\mathbb{A}$. -/
def plankAExtendedSet : Set (CantorLindelof × StoneCech BinarySeq) :=
  {p | p.1 = OnePointLindelof.infty → p.2 ∈ Set.range stoneCechUnit}

theorem plankAExtendedSet_def :
    plankAExtendedSet =
      {p : CantorLindelof × StoneCech BinarySeq |
        p.1 = OnePointLindelof.infty → p.2 ∈ Set.range stoneCechUnit} := by rfl

@[simp, grind =]
theorem mem_plankAExtendedSet_iff {p : CantorLindelof × StoneCech BinarySeq} :
    p ∈ plankAExtendedSet ↔
      (p.1 = OnePointLindelof.infty → p.2 ∈ Set.range stoneCechUnit) := by rfl

/-- `plankASet` is contained in `plankAExtendedSet`. -/
theorem plankASet_subset_plankAExtendedSet : plankASet ⊆ plankAExtendedSet := by
  rintro p (hp | ⟨x, hx, _⟩) hinf
  · exact hp
  · exact False.elim (OnePointLindelof.infty_ne_some x (hinf.symm.trans hx))

/-- The subspace $R \cup (2^\omega \times \beta D)$ equipped with the subspace topology. -/
abbrev PlankAExtended : Type := ↥plankAExtendedSet

/-- The right-hand side $R = \{\infty\} \times D$ viewed as a subset of `PlankAExtended`. -/
def plankARightExtended : Set PlankAExtended :=
  {p | p.1.1 = OnePointLindelof.infty}

theorem plankARightExtended_def :
    plankARightExtended = {p : PlankAExtended | p.1.1 = OnePointLindelof.infty} := by rfl

@[simp, grind =]
theorem mem_plankARightExtended_iff {p : PlankAExtended} :
    p ∈ plankARightExtended ↔ p.1.1 = OnePointLindelof.infty := by rfl

/-- The right-hand side $R$ is $C^*$-embedded in the larger subspace
$R \cup (2^\omega \times \beta D)$ (`PlankAExtended`). -/
theorem isCStarEmbedded_plankARight_extended : IsCStarEmbedded plankARightExtended := by
  rw [isCStarEmbedded_iff_unitInterval]
  intro f
  let f₀ : BinarySeq → unitInterval := fun s ↦
    f ⟨⟨(OnePointLindelof.infty, stoneCechUnit s),
      mem_plankAExtendedSet_iff.mpr fun _ ↦ ⟨s, rfl⟩⟩, mem_plankARightExtended_iff.mpr rfl⟩
  have hf₀_cont : Continuous f₀ := continuous_of_discreteTopology
  let g : StoneCech BinarySeq → unitInterval := stoneCechExtend hf₀_cont
  have hg_cont : Continuous g := continuous_stoneCechExtend hf₀_cont
  refine ⟨⟨fun p ↦ g p.1.2, hg_cont.comp (continuous_snd.comp continuous_subtype_val)⟩,
    fun a ↦ ?_⟩
  obtain ⟨s, hs⟩ := mem_plankAExtendedSet_iff.mp a.1.2 (mem_plankARightExtended_iff.mp a.2)
  have ha_eq : a = ⟨⟨(OnePointLindelof.infty, stoneCechUnit s),
      mem_plankAExtendedSet_iff.mpr fun _ ↦ ⟨s, rfl⟩⟩, mem_plankARightExtended_iff.mpr rfl⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (mem_plankARightExtended_iff.mp a.2) hs.symm
  change g a.1.1.2 = f a
  rw [← hs, ha_eq]
  exact stoneCechExtend_stoneCechUnit hf₀_cont s

/-- The right-hand side $R$ is $C^*$-embedded in the plank $\mathbb{A}$. -/
theorem isCStarEmbedded_plankARight : IsCStarEmbedded plankARight := by
  rw [isCStarEmbedded_iff_unitInterval]
  intro f
  let f₀ : BinarySeq → unitInterval := fun s ↦ f ⟨plankARightNode s, rfl⟩
  have hf₀_cont : Continuous f₀ := continuous_of_discreteTopology
  let g : StoneCech BinarySeq → unitInterval := stoneCechExtend hf₀_cont
  have hg_cont : Continuous g := continuous_stoneCechExtend hf₀_cont
  refine ⟨⟨fun p ↦ g p.1.2, hg_cont.comp (continuous_snd.comp continuous_subtype_val)⟩,
    fun a ↦ ?_⟩
  have ha_mem : a.1 ∈ Set.range plankARightNode := plankARight_eq_range_plankARightNode ▸ a.2
  obtain ⟨s, hs⟩ := ha_mem
  have ha_eq : a = ⟨plankARightNode s, rfl⟩ := Subtype.ext hs.symm
  have h2 : a.1.1.2 = stoneCechUnit s := congrArg (fun p : PlankA ↦ p.1.2) hs.symm
  change g a.1.1.2 = f a
  rw [h2, ha_eq]
  exact stoneCechExtend_stoneCechUnit hf₀_cont s

/-! ### 3. $R$ is not $C$-embedded in $\mathbb{A}$ -/

/-- For each node $s \in 2^{<\omega}$, the horizontal section $y \mapsto (y, \eta_D(s))$ into
`PlankA` is continuous. -/
@[continuity, fun_prop]
theorem continuous_plankANode_left (s : BinarySeq) :
    Continuous (fun y : CantorLindelof ↦ plankANode y s) :=
  Continuous.subtype_mk (Continuous.prodMk_left (stoneCechUnit s)) _

/-- A point $(x, u)$ with $u \in K_x$ lies in the closure of `plankANode x '' T` in `PlankA`
whenever $u$ lies in the closure of `stoneCechUnit '' T` in $\beta D$. -/
theorem mem_closure_plankA_of_mem_closure_stoneCech {x : ℕ → Bool} {u : StoneCech BinarySeq}
    (hu_fib : u ∈ treeFiber x) {T : Set BinarySeq}
    (hu_cl : u ∈ closure (stoneCechUnit '' T)) :
    (⟨(OnePointLindelof.some x, u), Or.inr ⟨x, rfl, hu_fib⟩⟩ : PlankA) ∈
      closure (plankANode (OnePointLindelof.some x) '' T) := by
  rw [mem_closure_iff]
  intro O hOo hpO
  obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hOo
  obtain ⟨W₁, W₂, _, hW₂o, hxW₁, huW₂, hprod⟩ :=
    isOpen_prod_iff.mp hWo (OnePointLindelof.some x) u hpO
  obtain ⟨_, ⟨hsW₂, s, hsT, rfl⟩⟩ := mem_closure_iff.mp hu_cl W₂ hW₂o huW₂
  exact ⟨plankANode (OnePointLindelof.some x) s,
    hprod (Set.mk_mem_prod hxW₁ hsW₂), s, hsT, rfl⟩

/-- The right-hand side $R$ is not $C$-embedded in $\mathbb{A}$. -/
theorem not_isCEmbedded_plankARight : ¬ IsCEmbedded plankARight := by
  rw [isCEmbedded_iff]
  intro hC
  let f : C(plankARight, ℝ) :=
    ⟨fun a ↦ ((binarySeqHomeomorphPlankARight.symm a).length : ℝ),
      continuous_of_discreteTopology⟩
  obtain ⟨g, hg⟩ := hC f
  have hg_right : ∀ s : BinarySeq, g (plankARightNode s) = (s.length : ℝ) := fun s ↦ by
    have ha := hg (binarySeqHomeomorphPlankARight s)
    rw [coe_binarySeqHomeomorphPlankARight_apply] at ha
    change g (plankARightNode s) =
      ((binarySeqHomeomorphPlankARight.symm (binarySeqHomeomorphPlankARight s)).length : ℝ) at ha
    simpa using ha
  let bad : BinarySeq → Set (ℕ → Bool) := fun s ↦
    {x : ℕ → Bool | g (plankANode (OnePointLindelof.some x) s) ≠ g (plankARightNode s)}
  have hbad_cnt : (⋃ s : BinarySeq, bad s).Countable := by
    have : Countable BinarySeq := BinarySeq.countable
    refine Set.countable_iUnion fun s ↦ ?_
    let gs : C(CantorLindelof, ℝ) := ⟨fun y ↦ g (plankANode y s),
      g.continuous.comp (continuous_plankANode_left s)⟩
    exact countable_some_ne_infty_of_continuous_cantorLindelof gs
  have hex_x : ∃ x : ℕ → Bool, x ∉ ⋃ s : BinarySeq, bad s := by
    by_contra! hall
    have huniv : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ s : BinarySeq, bad s := fun x _ ↦ hall x
    exact (not_countable_univ_iff.mpr uncountable_cantorSpace) (hbad_cnt.mono huniv)
  obtain ⟨x, hx_good⟩ := hex_x
  have hg_some : ∀ s : BinarySeq, g (plankANode (OnePointLindelof.some x) s) = (s.length : ℝ) := by
    intro s
    have hxs : x ∉ bad s := fun h ↦ hx_good (Set.mem_iUnion.mpr ⟨s, h⟩)
    exact (not_not.mp hxs).trans (hg_right s)
  obtain ⟨u, hu_tail⟩ := nonempty_iInter_closure_branchTail x
  have hu_fib : u ∈ treeFiber x := iInter_closure_branchTail_subset_treeFiber x hu_tail
  let px : PlankA := ⟨(OnePointLindelof.some x, u), Or.inr ⟨x, rfl, hu_fib⟩⟩
  have hge : ∀ n : ℕ, (n : ℝ) ≤ g px := by
    intro n
    have hp_cl : px ∈ closure (plankANode (OnePointLindelof.some x) ''
        (BinarySeq.restrict x '' Set.Ici n)) :=
      mem_closure_plankA_of_mem_closure_stoneCech hu_fib (Set.mem_iInter.mp hu_tail n)
    refine closure_minimal ?_ (isClosed_le continuous_const g.continuous) hp_cl
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    change (n : ℝ) ≤ g (plankANode (OnePointLindelof.some x) (BinarySeq.restrict x i))
    rw [hg_some, BinarySeq.restrict_length]
    exact_mod_cast hi
  obtain ⟨N, hN⟩ := exists_nat_gt (g px)
  exact hN.not_ge (hge N)

/-! ### 4. Zero-set decomposition and realcompactness of $\mathbb{A}$ -/

/-- Every horizontal slice `plankASlice s` belongs to `zeroSets PlankA`. -/
theorem plankASlice_mem_zeroSets (s : BinarySeq) : plankASlice s ∈ zeroSets PlankA :=
  mem_zeroSets_of_isClopen (isClopen_plankASlice s)

/-- The top line `plankATop` is a zero set in `PlankA`, witnessed by the continuous function
mapping $(y, \eta_D(s)) \mapsto 2^{-|s|}$ and $T \mapsto 0$. -/
theorem plankATop_mem_zeroSets : plankATop ∈ zeroSets PlankA := by
  let F : C(PlankA, ℝ) :=
    ⟨fun p ↦ TreeCompactification.depthDecay (treeStoneCechMap p.1.2),
      TreeCompactification.continuous_depthDecay.comp
        (treeStoneCechMap.continuous.comp (continuous_snd.comp continuous_subtype_val))⟩
  refine mem_zeroSets_iff.mpr ⟨F, ?_⟩
  ext p
  rw [ContinuousMap.mem_zeroSet_iff, mem_plankATop_iff, ← treeStoneCechMap_mem_range_node_iff]
  change TreeCompactification.depthDecay (treeStoneCechMap p.1.2) = 0 ↔
    treeStoneCechMap p.1.2 ∉ Set.range TreeCompactification.node
  cases he : treeStoneCechMap p.1.2 with
  | node s => simp
  | branch x => simp

/-- The top-line piece $Z(A) = \bigcup_{x \in A} \{x\} \times K_x$ over a subset
$A \subseteq 2^\omega$. -/
@[expose] def plankATopPiece (A : Set (ℕ → Bool)) : Set PlankA :=
  {p | ∃ x ∈ A, p.1.1 = OnePointLindelof.some x ∧ p.1.2 ∈ treeFiber x}

theorem plankATopPiece_def (A : Set (ℕ → Bool)) :
    plankATopPiece A =
      {p : PlankA | ∃ x ∈ A, p.1.1 = OnePointLindelof.some x ∧ p.1.2 ∈ treeFiber x} := rfl

@[simp, grind =]
theorem mem_plankATopPiece_iff {A : Set (ℕ → Bool)} {p : PlankA} :
    p ∈ plankATopPiece A ↔
      ∃ x ∈ A, p.1.1 = OnePointLindelof.some x ∧ p.1.2 ∈ treeFiber x := Iff.rfl

/-- Whenever $A \subseteq 2^\omega$ is clopen, $Z(A) = \bigcup_{x \in A} \{x\} \times K_x$ belongs
to `zeroSets PlankA`. -/
theorem plankATopPiece_mem_zeroSets_of_isClopen {A : Set (ℕ → Bool)} (hA : IsClopen A) :
    plankATopPiece A ∈ zeroSets PlankA := by
  obtain ⟨f, -, hf0, -⟩ := TreeCompactification.exists_continuous_zero_one_of_isClopen A hA
  let F : C(PlankA, ℝ) :=
    ⟨fun p ↦ f (treeStoneCechMap p.1.2),
      f.continuous.comp
        (treeStoneCechMap.continuous.comp (continuous_snd.comp continuous_subtype_val))⟩
  have heq : plankATopPiece A = plankATop ∩ F.zeroSet := by
    ext p
    rw [mem_plankATopPiece_iff, Set.mem_inter_iff, mem_plankATop_iff_exists_treeFiber,
      ContinuousMap.mem_zeroSet_iff]
    constructor
    · rintro ⟨x, hxA, hp1, hp2⟩
      refine ⟨⟨x, hp1, hp2⟩, ?_⟩
      change f (treeStoneCechMap p.1.2) = 0
      rw [mem_treeFiber_iff.mp hp2]
      exact (hf0 x).mpr hxA
    · rintro ⟨⟨x, hp1, hp2⟩, hFp⟩
      refine ⟨x, ?_, hp1, hp2⟩
      change f (treeStoneCechMap p.1.2) = 0 at hFp
      rw [mem_treeFiber_iff.mp hp2] at hFp
      exact (hf0 x).mp hFp
  rw [heq]
  exact inter_mem_zeroSets plankATop_mem_zeroSets (mem_zeroSets_iff.mpr ⟨F, rfl⟩)

/-- The plank $\mathbb{A}$ is realcompact. -/
theorem isRealcompactSpace_plankA : IsRealcompactSpace PlankA := by
  rw [MeasureTheory.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets,
    hasNoFreeCIPSetUltrafilter_iff]
  intro 𝒰 h𝒰 hcip
  rw [not_isFreeSetFilter_iff_isFixedSetFilter, isFixedSetFilter_iff]
  have hσ : IsSigmaCompleteSetFilter 𝒰 :=
    (h𝒰.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter
      (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) (fun _ hF ↦ iInter_mem_zeroSets hF)).mp hcip
  let S : ℕ → Set PlankA := fun k ↦
    match k with
    | 0 => plankATop
    | n + 1 => plankASlice (BinarySeq.equivNat.symm n)
  have hS_zero : ∀ k, S k ∈ zeroSets PlankA := by
    rintro (_ | n)
    · exact plankATop_mem_zeroSets
    · exact plankASlice_mem_zeroSets _
  have hS_cov : (⋃ k, S k) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hp : p.1.2 ∈ Set.range stoneCechUnit
    · obtain ⟨s, hs⟩ := hp
      exact ⟨BinarySeq.equivNat s + 1, by simp [S, ← hs]⟩
    · exact ⟨0, hp⟩
  obtain ⟨k, hk_mem⟩ := exists_mem_of_iUnion_eq_univ_zeroSetUltrafilter h𝒰 hcip hS_zero hS_cov
  rcases k with _ | n
  · have hT_mem : plankATop ∈ 𝒰 := hk_mem
    let Znb : ℕ → Bool → Set PlankA := fun m b ↦
      plankATopPiece {x : ℕ → Bool | x m = b}
    have hZnb_zero : ∀ m b, Znb m b ∈ zeroSets PlankA := fun m b ↦
      plankATopPiece_mem_zeroSets_of_isClopen (isClopen_cantorCoord m b)
    have hT_split : ∀ m : ℕ, Znb m false ∪ Znb m true = plankATop := fun m ↦ by
      ext p
      rw [Set.mem_union, mem_plankATopPiece_iff, mem_plankATopPiece_iff,
        mem_plankATop_iff_exists_treeFiber]
      constructor
      · rintro (⟨x, _, hp1, hp2⟩ | ⟨x, _, hp1, hp2⟩) <;> exact ⟨x, hp1, hp2⟩
      · rintro ⟨x, hp1, hp2⟩
        cases hxm : x m
        · exact Or.inl ⟨x, hxm, hp1, hp2⟩
        · exact Or.inr ⟨x, hxm, hp1, hp2⟩
    classical
    let x : ℕ → Bool := fun m ↦ decide (Znb m true ∈ 𝒰)
    have hx_mem : ∀ m : ℕ, Znb m (x m) ∈ 𝒰 := fun m ↦ by
      by_cases hm : Znb m true ∈ 𝒰
      · have hxm : x m = true := decide_eq_true hm
        rwa [hxm]
      · have hxm : x m = false := decide_eq_false hm
        rw [hxm]
        have hunion : Znb m false ∪ Znb m true ∈ 𝒰 := (hT_split m).symm ▸ hT_mem
        exact (mem_or_mem_of_union_mem_zeroSetUltrafilter h𝒰
          (hZnb_zero m false) (hZnb_zero m true) hunion).resolve_right hm
    have hK_mem : (⋂ m : ℕ, Znb m (x m)) ∈ 𝒰 := hσ (fun m ↦ Znb m (x m)) hx_mem
    let ιx : ↥(treeFiber x) → PlankA := fun u ↦
      ⟨(OnePointLindelof.some x, u.1), Or.inr ⟨x, rfl, u.2⟩⟩
    have hιx_cont : Continuous ιx :=
      Continuous.subtype_mk
        ((continuous_const (y := OnePointLindelof.some x)).prodMk continuous_subtype_val) _
    have hK_eq : (⋂ m : ℕ, Znb m (x m)) = Set.range ιx := by
      ext p
      simp only [Set.mem_iInter, Znb, mem_plankATopPiece_iff, Set.mem_ofPred_eq, Set.mem_range, ιx]
      constructor
      · intro hp
        obtain ⟨y, -, hp1, hp2⟩ := hp 0
        have hyx : y = x := by
          funext m
          obtain ⟨y', hy'm, hp1', -⟩ := hp m
          have hyy' : y = y' := OnePointLindelof.some_inj.mp (hp1.symm.trans hp1')
          exact hyy' ▸ hy'm
        subst hyx
        exact ⟨⟨p.1.2, hp2⟩, Subtype.ext (Prod.ext hp1.symm rfl)⟩
      · rintro ⟨u, rfl⟩ m
        exact ⟨x, rfl, rfl, u.2⟩
    have : CompactSpace ↥(treeFiber x) := isCompact_iff_compactSpace.mp (isCompact_treeFiber x)
    have hK_comp : IsCompact (⋂ m : ℕ, Znb m (x m)) := by
      rw [hK_eq]
      exact isCompact_range hιx_cont
    exact nonempty_sInter_of_isCompact_mem_zeroSetUltrafilter h𝒰 hK_mem hK_comp
  · let s : BinarySeq := BinarySeq.equivNat.symm n
    have hs_mem : plankASlice s ∈ 𝒰 := hk_mem
    by_cases hinf_mem : plankARightNode s ∈ ⋂₀ 𝒰
    · exact ⟨plankARightNode s, hinf_mem⟩
    · rw [Set.mem_sInter] at hinf_mem
      push Not at hinf_mem
      obtain ⟨Z, hZ_mem, hinf_not⟩ := hinf_mem
      have hZs_mem : Z ∩ plankASlice s ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) hZ_mem hs_mem
      have hZ_closed : IsClosed Z := isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 hZ_mem)
      let U : Set CantorLindelof := {y : CantorLindelof | plankANode y s ∉ Z}
      have hUo : IsOpen U := hZ_closed.isOpen_compl.preimage (continuous_plankANode_left s)
      have hcnt_x : {x : ℕ → Bool | plankANode (OnePointLindelof.some x) s ∈ Z}.Countable := by
        have hsub : {x : ℕ → Bool | plankANode (OnePointLindelof.some x) s ∈ Z} ⊆
            {x : ℕ → Bool | OnePointLindelof.some x ∉ U} := fun x hx hxU ↦ hxU hx
        exact (OnePointLindelof.isOpen_iff.mp hUo hinf_not).mono hsub
      have hZs_sub : Z ∩ plankASlice s ⊆
          (fun x : ℕ → Bool ↦ plankANode (OnePointLindelof.some x) s) ''
            {x : ℕ → Bool | plankANode (OnePointLindelof.some x) s ∈ Z} := by
        rintro p ⟨hpZ, hps⟩
        rw [mem_plankASlice_iff] at hps
        rcases cantorLindelof_eq_infty_or_some p.1.1 with hp1 | ⟨x, hp1⟩
        · have hp_eq : p = plankARightNode s := Subtype.ext (Prod.ext hp1 hps)
          have hrZ : plankARightNode s ∈ Z := hp_eq ▸ hpZ
          exact False.elim (hinf_not hrZ)
        · have hp_eq : p = plankANode (OnePointLindelof.some x) s := Subtype.ext (Prod.ext hp1 hps)
          have hxZ : plankANode (OnePointLindelof.some x) s ∈ Z := hp_eq ▸ hpZ
          exact ⟨x, hxZ, hp_eq.symm⟩
      exact nonempty_sInter_of_countable_mem_cip hcip hZs_mem
        ((hcnt_x.image _).mono hZs_sub)

end Papers.arxiv_2211_16545
