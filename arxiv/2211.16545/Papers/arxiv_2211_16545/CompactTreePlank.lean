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
# The Compact-Tree Plank: Another Closed Copy of $\mathbb{N}$ That Is Not $C^*$-Embedded

This module formalizes the compact-tree plank
$$\mathbb{A}_{cD} = (\mathfrak{C} \times D) \cup \{\langle x, x\rangle : x \in 2^\omega\}
  \subseteq \mathfrak{C} \times cD$$
from the closing subsubsection *"Another closed copy of $\mathbb{N}$ that is not $C^*$-embedded"*
of Section 5 in Dow--Hart--van Mill--Vermeer, *Some realcompact spaces* (`arXiv:2211.16545`).
Here $\mathfrak{C} = L(2^\omega)$ is the one-point Lindelöfication `CantorLindelof` of the Cantor
set, $D = 2^{<\omega}$ is the countable discrete binary tree `BinarySeq`, and
$cD = D \cup 2^\omega$ is its zero-dimensional metric compactification `TreeCompactification`.

Replacing $\beta D$ by $cD$ in the plank $\mathbb{A}$ collapses each remainder fiber $K_x$ to a
single branch point, yielding a Tychonoff realcompact non-compact plank `CompactTreePlank` whose
right-hand edge $R = \{\infty\} \times D$ (`compactTreePlankRight`) is a closed copy of
$\mathbb{N}$ that is not $C^*$-embedded in `CompactTreePlank`.

## Main declarations

- `Papers.arxiv_2211_16545.compactTreePlankSet`, `Papers.arxiv_2211_16545.CompactTreePlank`: the
  subspace
  $\mathbb{A}_{cD} = (\mathfrak{C} \times D) \cup \{\langle x, x\rangle : x \in 2^\omega\}
  \subseteq \mathfrak{C} \times cD$, together with constructors `CompactTreePlank.horiz` and
  `CompactTreePlank.diag`, horizontal lines `compactTreePlankHoriz`, right-hand edge
  `compactTreePlankRight`, and top diagonal `compactTreePlankTop`.
- `Papers.arxiv_2211_16545.instT35SpaceCompactTreePlank`,
  `Papers.arxiv_2211_16545.isClosedCopyOfNat_compactTreePlankRight`,
  `Papers.arxiv_2211_16545.isClosed_compactTreePlankTop`,
  `Papers.arxiv_2211_16545.not_compactSpace_compactTreePlank`: Tychonoff separation, closedness of
  the
  top diagonal, closed-copy-of-$\mathbb{N}$ structure of $R$, and non-compactness of
  `CompactTreePlank`.
- `Papers.arxiv_2211_16545.isRealcompactSpace_compactTreePlank`: realcompactness of
  `CompactTreePlank`,
  proved via zero-set ultrafilters with the countable intersection property.
- `Papers.arxiv_2211_16545.not_isCStarEmbedded_compactTreePlankRight`,
  `Papers.arxiv_2211_16545.not_isCEmbedded_compactTreePlankRight`: proof that $R = \{\infty\}
  \times D$
  is neither $C^*$-embedded nor $C$-embedded in `CompactTreePlank`, using the Cantor boundary
  splitting `exists_disjoint_open_common_frontier_cantor` and the $P$-space stabilization of
  continuous functions on $\mathfrak{C}$.
- `Papers.arxiv_2211_16545.exists_realcompact_plank_closedCopyOfNat_not_isCStarEmbedded`: headline
  existential theorem packaging `CompactTreePlank` and `compactTreePlankRight`.

## Source correspondence

- `main.tex` (`\label{sec:another.plank}`, Section 5, subsubsection
  *"Another closed copy of $\mathbb{N}$ that is not $C^*$-embedded"*, lines 694–719):
  - Construction of $\mathbb{A}_{cD} = (\mathfrak{C} \times D) \cup
    \{\langle x, x\rangle : x \in 2^\omega\} \subseteq \mathfrak{C} \times cD$, right-hand side
    $R = \{\infty\} \times D$, and top diagonal $T = \{\langle x, x\rangle : x \in 2^\omega\}$
    (lines 695–701): `compactTreePlankSet`, `CompactTreePlank`, `compactTreePlankRight`,
    `compactTreePlankTop`, `instT35SpaceCompactTreePlank`,
    `isClosedCopyOfNat_compactTreePlankRight`, `isClosed_compactTreePlankTop`,
    `not_compactSpace_compactTreePlank`.
  - Realcompactness of $\mathbb{A}_{cD}$ along the zero-set ultrafilter argument of Section 5
    (line 702, mirroring lines 586–642): `compactTreePlankTop_mem_zeroSets`,
    `compactTreePlankHoriz_mem_zeroSets`, `compactTreePlankTopZeroSet_mem_zeroSets`,
    `isRealcompactSpace_compactTreePlank`.
  - Proof that $R$ is not $C^*$-embedded in $\mathbb{A}_{cD}$ via disjoint open sets $U, V
    \subseteq 2^\omega$ with common Cantor boundary $F$ and $C \subseteq D$ satisfying
    $\overline{U} \subseteq \overline{C}$ and $\overline{V} \subseteq \overline{D \setminus C}$
    (lines 703–719): `not_isCStarEmbedded_compactTreePlankRight`,
    `not_isCEmbedded_compactTreePlankRight`,
    `exists_realcompact_plank_closedCopyOfNat_not_isCStarEmbedded`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology TopologicalSpace
open scoped BoundedContinuousFunction

/-! ### 1. Definition and basic topology of `CompactTreePlank` -/

/-- The underlying subset $(\mathfrak{C} \times D) \cup \{\langle x, x\rangle : x \in 2^\omega\}$
of $\mathfrak{C} \times cD$ forming the compact-tree plank, where $\mathfrak{C} =
\mathrm{CantorLindelof}$ and $cD = \mathrm{TreeCompactification}$.
-/
@[expose] def compactTreePlankSet : Set (CantorLindelof × TreeCompactification) :=
  {p | (∃ s : BinarySeq, p.2 = TreeCompactification.node s) ∨
    (∃ x : ℕ → Bool, p = (OnePointLindelof.some x, TreeCompactification.branch x))}

/-- Definitional unfolding of `Papers.arxiv_2211_16545.compactTreePlankSet`. -/
theorem compactTreePlankSet_def :
    compactTreePlankSet =
      {p | (∃ s : BinarySeq, p.2 = TreeCompactification.node s) ∨
        (∃ x : ℕ → Bool, p = (OnePointLindelof.some x, TreeCompactification.branch x))} :=
  rfl

@[simp, grind =]
theorem mem_compactTreePlankSet_iff
    {p : CantorLindelof × TreeCompactification} :
    p ∈ compactTreePlankSet ↔
      (∃ s : BinarySeq, p.2 = TreeCompactification.node s) ∨
        (∃ x : ℕ → Bool, p = (OnePointLindelof.some x, TreeCompactification.branch x)) :=
  Iff.rfl

/-- The compact-tree plank
$\mathbb{A}_{cD} = (\mathfrak{C} \times D) \cup \{\langle x, x\rangle : x \in 2^\omega\} \subseteq
\mathfrak{C} \times cD$, equipped with the subspace topology. -/
@[expose] def CompactTreePlank : Type := ↥compactTreePlankSet

/-- Subspace topology on `CompactTreePlank` inherited from
`CantorLindelof × TreeCompactification`. -/
instance instTopologicalSpaceCompactTreePlank : TopologicalSpace CompactTreePlank :=
  inferInstanceAs (TopologicalSpace ↥compactTreePlankSet)

/-- Continuity of the ambient inclusion `CompactTreePlank →
CantorLindelof × TreeCompactification`. -/
theorem CompactTreePlank.continuous_val :
    Continuous (fun p : CompactTreePlank ↦ p.1) :=
  continuous_subtype_val

/-- The ambient inclusion `CompactTreePlank →
CantorLindelof × TreeCompactification` is topology-inducing. -/
theorem CompactTreePlank.isInducing_val :
    IsInducing (fun p : CompactTreePlank ↦ p.1) :=
  IsInducing.subtypeVal

/-- A horizontal point $(y, \mathrm{node}\, s) \in \mathfrak{C} \times D$ inside
`CompactTreePlank`. -/
@[expose] def CompactTreePlank.horiz (y : CantorLindelof) (s : BinarySeq) : CompactTreePlank :=
  ⟨(y, TreeCompactification.node s), Or.inl ⟨s, rfl⟩⟩

/-- Definitional unfolding of `CompactTreePlank.horiz`. -/
theorem CompactTreePlank.horiz_def (y : CantorLindelof) (s : BinarySeq) :
    (CompactTreePlank.horiz y s).1 = (y, TreeCompactification.node s) :=
  rfl

@[simp, grind =]
theorem CompactTreePlank.horiz_fst (y : CantorLindelof) (s : BinarySeq) :
    (CompactTreePlank.horiz y s).1.1 = y :=
  rfl

@[simp, grind =]
theorem CompactTreePlank.horiz_snd (y : CantorLindelof) (s : BinarySeq) :
    (CompactTreePlank.horiz y s).1.2 = TreeCompactification.node s :=
  rfl

/-- A top-diagonal point $(\mathrm{some}\, x, \mathrm{branch}\, x)$ ($x \in 2^\omega$) inside
`CompactTreePlank`. -/
@[expose] def CompactTreePlank.diag (x : ℕ → Bool) : CompactTreePlank :=
  ⟨(OnePointLindelof.some x, TreeCompactification.branch x), Or.inr ⟨x, rfl⟩⟩

/-- Definitional unfolding of `CompactTreePlank.diag`. -/
theorem CompactTreePlank.diag_def (x : ℕ → Bool) :
    (CompactTreePlank.diag x).1 = (OnePointLindelof.some x, TreeCompactification.branch x) :=
  rfl

@[simp, grind =]
theorem CompactTreePlank.diag_fst (x : ℕ → Bool) :
    (CompactTreePlank.diag x).1.1 = OnePointLindelof.some x :=
  rfl

@[simp, grind =]
theorem CompactTreePlank.diag_snd (x : ℕ → Bool) :
    (CompactTreePlank.diag x).1.2 = TreeCompactification.branch x :=
  rfl

/-- `CompactTreePlank` is inhabited by $(\infty, \mathrm{node}\, \emptyset)$. -/
instance instInhabitedCompactTreePlank : Inhabited CompactTreePlank :=
  ⟨CompactTreePlank.horiz OnePointLindelof.infty (BinarySeq.ofList [])⟩

/-- Right-hand edge $R = \{\infty\} \times D$ of `CompactTreePlank`. -/
@[expose] def compactTreePlankRight : Set CompactTreePlank :=
  {p | p.1.1 = OnePointLindelof.infty}

/-- Definitional unfolding of `Papers.arxiv_2211_16545.compactTreePlankRight`. -/
theorem compactTreePlankRight_def :
    compactTreePlankRight = {p : CompactTreePlank | p.1.1 = OnePointLindelof.infty} :=
  rfl

@[simp, grind =]
theorem mem_compactTreePlankRight_iff {p : CompactTreePlank} :
    p ∈ compactTreePlankRight ↔ p.1.1 = OnePointLindelof.infty :=
  Iff.rfl

/-- Top diagonal $T = \{(\mathrm{some}\, x, \mathrm{branch}\, x) : x \in 2^\omega\}$ of
`CompactTreePlank`. -/
@[expose] def compactTreePlankTop : Set CompactTreePlank :=
  {p | ∃ x : ℕ → Bool, p.1 = (OnePointLindelof.some x, TreeCompactification.branch x)}

/-- Definitional unfolding of `Papers.arxiv_2211_16545.compactTreePlankTop`. -/
theorem compactTreePlankTop_def :
    compactTreePlankTop =
      {p : CompactTreePlank |
        ∃ x : ℕ → Bool, p.1 = (OnePointLindelof.some x, TreeCompactification.branch x)} :=
  rfl

@[simp, grind =]
theorem mem_compactTreePlankTop_iff {p : CompactTreePlank} :
    p ∈ compactTreePlankTop ↔
      ∃ x : ℕ → Bool, p.1 = (OnePointLindelof.some x, TreeCompactification.branch x) :=
  Iff.rfl

/-- Horizontal line $H_s = \mathfrak{C} \times \{\mathrm{node}\, s\}$ in `CompactTreePlank` for a
node $s \in D$. -/
@[expose] def compactTreePlankHoriz (s : BinarySeq) : Set CompactTreePlank :=
  {p | p.1.2 = TreeCompactification.node s}

/-- Definitional unfolding of `Papers.arxiv_2211_16545.compactTreePlankHoriz`. -/
theorem compactTreePlankHoriz_def (s : BinarySeq) :
    compactTreePlankHoriz s = {p : CompactTreePlank | p.1.2 = TreeCompactification.node s} :=
  rfl

@[simp, grind =]
theorem mem_compactTreePlankHoriz_iff {s : BinarySeq} {p : CompactTreePlank} :
    p ∈ compactTreePlankHoriz s ↔ p.1.2 = TreeCompactification.node s :=
  Iff.rfl

private lemma compactTreePlank_eq_diag_of_snd_eq_branch {p : CompactTreePlank} {x : ℕ → Bool}
    (h : p.1.2 = TreeCompactification.branch x) :
    p = CompactTreePlank.diag x := by
  rcases p.2 with ⟨s, hs⟩ | ⟨x', hx'⟩
  · exact False.elim (TreeCompactification.branch_ne_node x s (h.symm.trans hs))
  · have hbr : TreeCompactification.branch x = TreeCompactification.branch x' := by
      rw [← h, hx']
    have hxx' : x = x' := TreeCompactification.branch_injective hbr
    apply Subtype.ext
    rw [hx', hxx']
    rfl

private lemma mem_compactTreePlankTop_iff_snd_mem_range_branch {p : CompactTreePlank} :
    p ∈ compactTreePlankTop ↔ p.1.2 ∈ Set.range TreeCompactification.branch := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (congrArg Prod.snd hx).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val (compactTreePlank_eq_diag_of_snd_eq_branch hx.symm)⟩

/-- `CompactTreePlank` is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
instance instT35SpaceCompactTreePlank : T35Space CompactTreePlank := by
  have : T35Space TreeCompactification :=
    IsHausdorffCompactification.t35Space
      (ι := (id : TreeCompactification → TreeCompactification))
      ⟨inferInstance, inferInstance, .id⟩
  exact inferInstanceAs (T35Space ↥compactTreePlankSet)

/-- Top diagonal `compactTreePlankTop` is closed in `CompactTreePlank`. -/
theorem isClosed_compactTreePlankTop : IsClosed compactTreePlankTop := by
  have heq : compactTreePlankTop =
      (fun p : CompactTreePlank ↦ p.1.2) ⁻¹' Set.range TreeCompactification.branch := by
    ext p
    exact mem_compactTreePlankTop_iff_snd_mem_range_branch
  rw [heq]
  exact TreeCompactification.isClosedEmbedding_branch.isClosed_range.preimage
    (continuous_snd.comp CompactTreePlank.continuous_val)

/-- Right-hand edge `compactTreePlankRight` is closed in `CompactTreePlank`. -/
theorem isClosed_compactTreePlankRight : IsClosed compactTreePlankRight :=
  isClosed_singleton.preimage (continuous_fst.comp CompactTreePlank.continuous_val)

/-- Every point of `compactTreePlankRight` has the form $(\infty, \mathrm{node}\, s)$ for some
$s \in D$. -/
theorem exists_eq_horiz_of_mem_compactTreePlankRight {p : CompactTreePlank}
    (hp : p ∈ compactTreePlankRight) :
    ∃ s : BinarySeq, p = CompactTreePlank.horiz OnePointLindelof.infty s := by
  rcases p.2 with ⟨s, hs⟩ | ⟨x, hx⟩
  · exact ⟨s, Subtype.ext (Prod.ext hp hs)⟩
  · exfalso
    have h1 : p.1.1 = OnePointLindelof.some x := congrArg Prod.fst hx
    exact OnePointLindelof.infty_ne_some x (hp.symm.trans h1)

/-- Each horizontal line $H_s = \mathfrak{C} \times \{\mathrm{node}\, s\}$ is clopen in
`CompactTreePlank`. -/
theorem isClopen_compactTreePlankHoriz (s : BinarySeq) : IsClopen (compactTreePlankHoriz s) :=
  (TreeCompactification.isClopen_singleton_node s).preimage
    (continuous_snd.comp CompactTreePlank.continuous_val)

/-- The right-hand edge `compactTreePlankRight` carries the discrete subspace topology. -/
instance instDiscreteTopologyCompactTreePlankRight : DiscreteTopology ↥compactTreePlankRight := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  obtain ⟨s, hs⟩ := exists_eq_horiz_of_mem_compactTreePlankRight q.2
  have hopen : IsOpen ((Subtype.val : ↥compactTreePlankRight → CompactTreePlank) ⁻¹'
      compactTreePlankHoriz s) :=
    (isClopen_compactTreePlankHoriz s).isOpen.preimage continuous_subtype_val
  have hsing : (Subtype.val : ↥compactTreePlankRight → CompactTreePlank) ⁻¹'
      compactTreePlankHoriz s = {q} := by
    ext q'
    simp only [Set.mem_preimage, mem_compactTreePlankHoriz_iff, Set.mem_singleton_iff]
    constructor
    · intro hq'
      apply Subtype.ext
      rw [hs]
      exact Subtype.ext (Prod.ext q'.2 hq')
    · rintro rfl
      rw [hs]
      rfl
  rwa [hsing] at hopen

/-- Canonical homeomorphism between the right-hand edge `compactTreePlankRight` and the discrete
binary tree `BinarySeq`. -/
@[expose] def compactTreePlankRightHomeomorphBinarySeq : ↥compactTreePlankRight ≃ₜ BinarySeq where
  toFun q :=
    match h : q.1.1.2 with
    | TreeCompactification.node s => s
    | TreeCompactification.branch x =>
      False.elim <| by
        rcases q.1.2 with ⟨s, hs⟩ | ⟨x', hx'⟩
        · exact TreeCompactification.branch_ne_node x s (h.symm.trans hs)
        · have h1 : q.1.1.1 = OnePointLindelof.some x' := congrArg Prod.fst hx'
          exact OnePointLindelof.infty_ne_some x' (q.2.symm.trans h1)
  invFun s := ⟨CompactTreePlank.horiz OnePointLindelof.infty s, rfl⟩
  left_inv q := by
    obtain ⟨s, hs⟩ := exists_eq_horiz_of_mem_compactTreePlankRight q.2
    have hq : q = ⟨CompactTreePlank.horiz OnePointLindelof.infty s, rfl⟩ := Subtype.ext hs
    rw [hq]
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp, grind =]
theorem compactTreePlankRightHomeomorphBinarySeq_symm_apply (s : BinarySeq) :
    (compactTreePlankRightHomeomorphBinarySeq.symm s).1 =
      CompactTreePlank.horiz OnePointLindelof.infty s :=
  rfl

/-- Right-hand edge $R = \{\infty\} \times D$ is a closed copy of $\mathbb{N}$ in
`CompactTreePlank`. -/
theorem isClosedCopyOfNat_compactTreePlankRight : IsClosedCopyOfNat compactTreePlankRight :=
  isClosedCopyOfNat_iff.mpr
    ⟨isClosed_compactTreePlankRight,
      ⟨compactTreePlankRightHomeomorphBinarySeq.trans BinarySeq.homeomorphNat⟩⟩

/-- `CompactTreePlank` is not compact. -/
theorem not_compactSpace_compactTreePlank : ¬ CompactSpace CompactTreePlank := by
  intro hcomp
  obtain ⟨hcl, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp isClosedCopyOfNat_compactTreePlankRight
  have : CompactSpace ↥compactTreePlankRight := isCompact_iff_compactSpace.mp hcl.isCompact
  have : CompactSpace ℕ := e.compactSpace
  exact Set.infinite_univ (isCompact_univ (X := ℕ)).finite_of_discrete

/-! ### 2. Zero sets and realcompactness of `CompactTreePlank` -/

/-- Each horizontal line $H_s$ is a zero set in `CompactTreePlank`. -/
theorem compactTreePlankHoriz_mem_zeroSets (s : BinarySeq) :
    compactTreePlankHoriz s ∈ zeroSets CompactTreePlank :=
  mem_zeroSets_of_isClopen (isClopen_compactTreePlankHoriz s)

/-- Each isolated horizontal singleton $\{(\mathrm{some}\, x, \mathrm{node}\, s)\}$ is clopen in
`CompactTreePlank`. -/
theorem isClopen_singleton_horiz_some (x : ℕ → Bool) (s : BinarySeq) :
    IsClopen ({CompactTreePlank.horiz (OnePointLindelof.some x) s} : Set CompactTreePlank) := by
  have hprod : IsClopen (({OnePointLindelof.some x} : Set CantorLindelof) ×ˢ
      ({TreeCompactification.node s} : Set TreeCompactification)) :=
    (OnePointLindelof.isClopen_singleton_some x).prod
      (TreeCompactification.isClopen_singleton_node s)
  have heq : (fun p : CompactTreePlank ↦ p.1) ⁻¹'
      (({OnePointLindelof.some x} : Set CantorLindelof) ×ˢ
        ({TreeCompactification.node s} : Set TreeCompactification)) =
      ({CompactTreePlank.horiz (OnePointLindelof.some x) s} : Set CompactTreePlank) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2), ?_⟩
    rintro rfl
    exact ⟨rfl, rfl⟩
  rw [← heq]
  exact hprod.preimage CompactTreePlank.continuous_val

/-- Top diagonal `compactTreePlankTop` is a zero set in `CompactTreePlank`, witnessed by the
continuous depth-decay map $(y, \mathrm{node}\, s) \mapsto 2^{-|s|}$,
$(\mathrm{some}\, x, \mathrm{branch}\, x) \mapsto 0$. -/
theorem compactTreePlankTop_mem_zeroSets :
    compactTreePlankTop ∈ zeroSets CompactTreePlank := by
  let f₀ : C(CompactTreePlank, ℝ) :=
    ⟨fun p ↦ TreeCompactification.depthDecay p.1.2,
      TreeCompactification.continuous_depthDecay.comp
        (continuous_snd.comp CompactTreePlank.continuous_val)⟩
  refine mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨f₀, ?_⟩
  ext p
  rw [mem_compactTreePlankTop_iff_snd_mem_range_branch]
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, f₀, ContinuousMap.coe_mk]
  cases h : p.1.2 with
  | node s => simp
  | branch x => simp

/-- Top-diagonal slice $Z(A) = \{(\mathrm{some}\, x, \mathrm{branch}\, x) \mid x \in A\}$ inside
`CompactTreePlank` associated to a subset $A \subseteq 2^\omega$. -/
@[expose] def compactTreePlankTopZeroSet (A : Set (ℕ → Bool)) : Set CompactTreePlank :=
  {p | ∃ x ∈ A, p.1 = (OnePointLindelof.some x, TreeCompactification.branch x)}

/-- Definitional unfolding of `Papers.arxiv_2211_16545.compactTreePlankTopZeroSet`. -/
theorem compactTreePlankTopZeroSet_def (A : Set (ℕ → Bool)) :
    compactTreePlankTopZeroSet A =
      {p : CompactTreePlank |
        ∃ x ∈ A, p.1 = (OnePointLindelof.some x, TreeCompactification.branch x)} :=
  rfl

@[simp, grind =]
theorem mem_compactTreePlankTopZeroSet_iff {A : Set (ℕ → Bool)} {p : CompactTreePlank} :
    p ∈ compactTreePlankTopZeroSet A ↔
      ∃ x ∈ A, p.1 = (OnePointLindelof.some x, TreeCompactification.branch x) :=
  Iff.rfl

/-- Whenever $A \subseteq 2^\omega$ is clopen, `compactTreePlankTopZeroSet A` is a zero set in
`CompactTreePlank`. -/
theorem compactTreePlankTopZeroSet_mem_zeroSets {A : Set (ℕ → Bool)} (hA : IsClopen A) :
    compactTreePlankTopZeroSet A ∈ zeroSets CompactTreePlank := by
  obtain ⟨f, -, hf0, -⟩ := TreeCompactification.exists_continuous_zero_one_of_isClopen A hA
  let F : C(CompactTreePlank, ℝ) :=
    f.comp ⟨fun p ↦ p.1.2, continuous_snd.comp CompactTreePlank.continuous_val⟩
  have hF_zero : F ⁻¹' {0} ∈ zeroSets CompactTreePlank :=
    mem_zeroSets_iff_exists_preimage_singleton.mpr ⟨F, rfl⟩
  have heq : compactTreePlankTopZeroSet A = compactTreePlankTop ∩ F ⁻¹' {0} := by
    ext p
    simp only [mem_compactTreePlankTopZeroSet_iff, Set.mem_inter_iff, mem_compactTreePlankTop_iff,
      Set.mem_preimage, Set.mem_singleton_iff, F, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨x, hxA, hp⟩
      exact ⟨⟨x, hp⟩, by rw [hp]; exact (hf0 x).mpr hxA⟩
    · rintro ⟨⟨x, hp⟩, hfp⟩
      rw [hp] at hfp
      exact ⟨x, (hf0 x).mp hfp, hp⟩
  rw [heq]
  exact inter_mem_zeroSets compactTreePlankTop_mem_zeroSets hF_zero

/-- **Realcompactness of the compact-tree plank**: `CompactTreePlank` is realcompact. -/
theorem isRealcompactSpace_compactTreePlank : IsRealcompactSpace CompactTreePlank := by
  refine ((MeasureTheory.isRealcompactSpace_baire_tfae CompactTreePlank).out 3 1).mp ?_
  intro 𝒰 h𝒰 hcip
  have hσ : Set.IsSigmaCompleteSetFilter 𝒰 :=
    (h𝒰.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB)
      (fun _ hF ↦ iInter_mem_zeroSets hF)).mp hcip
  let cover : ℕ → Set CompactTreePlank := fun
    | 0 => compactTreePlankTop
    | n + 1 => compactTreePlankHoriz (BinarySeq.equivNat.symm n)
  have hcover_zero : ∀ k, cover k ∈ zeroSets CompactTreePlank := fun
    | 0 => compactTreePlankTop_mem_zeroSets
    | n + 1 => compactTreePlankHoriz_mem_zeroSets (BinarySeq.equivNat.symm n)
  have hcover_univ : (Set.univ : Set CompactTreePlank) ⊆ ⋃ k, cover k := by
    intro p _
    rcases p.2 with ⟨s, hs⟩ | ⟨x, hx⟩
    · refine Set.mem_iUnion.mpr ⟨BinarySeq.equivNat s + 1, ?_⟩
      change p ∈ compactTreePlankHoriz (BinarySeq.equivNat.symm (BinarySeq.equivNat s))
      rw [Equiv.symm_apply_apply]
      exact hs
    · exact Set.mem_iUnion.mpr ⟨0, ⟨x, hx⟩⟩
  obtain ⟨k, hk⟩ := exists_mem_of_subset_iUnion_zeroSetUltrafilter h𝒰 hcip
    (h𝒰.1.univ_mem univ_mem_zeroSets) hcover_zero hcover_univ
  cases k with
  | succ n =>
    let s : BinarySeq := BinarySeq.equivNat.symm n
    have hHs : compactTreePlankHoriz s ∈ 𝒰 := hk
    by_cases hinf : ∀ Z ∈ 𝒰, CompactTreePlank.horiz OnePointLindelof.infty s ∈ Z
    · exact Set.isFixedSetFilter_iff.mpr ⟨CompactTreePlank.horiz OnePointLindelof.infty s, hinf⟩
    · push Not at hinf
      obtain ⟨Z, hZ_mem, hZ_not⟩ := hinf
      have hZ_closed : IsClosed Z := isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 hZ_mem)
      let ι : CantorLindelof → CompactTreePlank :=
        fun y ↦ CompactTreePlank.horiz y s
      have hι_cont : Continuous ι := (continuous_id.prodMk continuous_const).subtype_mk _
      have hU_open : IsOpen (ι ⁻¹' Zᶜ) := hZ_closed.isOpen_compl.preimage hι_cont
      have hS_cnt :
          {x : ℕ → Bool | CompactTreePlank.horiz (OnePointLindelof.some x) s ∈ Z}.Countable := by
        simpa [ι] using (OnePointLindelof.isOpen_iff.mp hU_open) hZ_not
      let W : Set CompactTreePlank := Z ∩ compactTreePlankHoriz s
      have hW_mem : W ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hZ_mem hHs
      obtain ⟨p₀, hp₀Z, hp₀H⟩ := h𝒰.1.1.nonempty_of_mem hW_mem
      have hS_ne :
          {x : ℕ → Bool | CompactTreePlank.horiz (OnePointLindelof.some x) s ∈ Z}.Nonempty := by
        rcases cantorLindelof_eq_infty_or_some p₀.1.1 with hp₀_inf | ⟨x₀, hx₀⟩
        · exfalso
          have hp₀_eq : p₀ = CompactTreePlank.horiz OnePointLindelof.infty s :=
            Subtype.ext (Prod.ext hp₀_inf hp₀H)
          exact hZ_not (hp₀_eq ▸ hp₀Z)
        · refine ⟨x₀, ?_⟩
          have hp₀_eq : p₀ = CompactTreePlank.horiz (OnePointLindelof.some x₀) s :=
            Subtype.ext (Prod.ext hx₀ hp₀H)
          exact show CompactTreePlank.horiz (OnePointLindelof.some x₀) s ∈ Z from hp₀_eq ▸ hp₀Z
      obtain ⟨g, hg_eq⟩ := hS_cnt.exists_eq_range hS_ne
      have hW_sub : W ⊆ ⋃ m : ℕ,
          ({CompactTreePlank.horiz (OnePointLindelof.some (g m)) s} : Set CompactTreePlank) := by
        rintro p ⟨hpZ, hpH⟩
        rcases cantorLindelof_eq_infty_or_some p.1.1 with hp_inf | ⟨x, hx⟩
        · exfalso
          have hp_eq : p = CompactTreePlank.horiz OnePointLindelof.infty s :=
            Subtype.ext (Prod.ext hp_inf hpH)
          exact hZ_not (hp_eq ▸ hpZ)
        · have hp_eq : p = CompactTreePlank.horiz (OnePointLindelof.some x) s :=
            Subtype.ext (Prod.ext hx hpH)
          have hxS : x ∈ {y : ℕ → Bool |
              CompactTreePlank.horiz (OnePointLindelof.some y) s ∈ Z} :=
            show CompactTreePlank.horiz (OnePointLindelof.some x) s ∈ Z from hp_eq ▸ hpZ
          rw [hg_eq] at hxS
          obtain ⟨m, rfl⟩ := hxS
          exact Set.mem_iUnion.mpr ⟨m, Set.mem_singleton_iff.mpr hp_eq⟩
      obtain ⟨m, hm⟩ := exists_mem_of_subset_iUnion_zeroSetUltrafilter h𝒰 hcip hW_mem
        (fun m ↦ mem_zeroSets_of_isClopen (isClopen_singleton_horiz_some (g m) s)) hW_sub
      exact isFixedSetFilter_of_singleton_mem h𝒰 hm
  | zero =>
    have hTop : compactTreePlankTop ∈ 𝒰 := hk
    have hbit : ∀ n : ℕ, ∃ b : Bool,
        compactTreePlankTopZeroSet {y : ℕ → Bool | y n = b} ∈ 𝒰 := fun n ↦ by
      let pair : ℕ → Set CompactTreePlank := fun
        | 0 => compactTreePlankTopZeroSet {y : ℕ → Bool | y n = false}
        | _ + 1 => compactTreePlankTopZeroSet {y : ℕ → Bool | y n = true}
      have hpair_zero : ∀ j, pair j ∈ zeroSets CompactTreePlank := fun
        | 0 => compactTreePlankTopZeroSet_mem_zeroSets (isClopen_cantorCoord n false)
        | _ + 1 => compactTreePlankTopZeroSet_mem_zeroSets (isClopen_cantorCoord n true)
      have hpair_sub : compactTreePlankTop ⊆ ⋃ j, pair j := by
        rintro p ⟨y, hp⟩
        cases hyn : y n with
        | false => exact Set.mem_iUnion.mpr ⟨0, ⟨y, hyn, hp⟩⟩
        | true => exact Set.mem_iUnion.mpr ⟨1, ⟨y, hyn, hp⟩⟩
      obtain ⟨j, hj⟩ :=
        exists_mem_of_subset_iUnion_zeroSetUltrafilter h𝒰 hcip hTop hpair_zero hpair_sub
      cases j with
      | zero => exact ⟨false, hj⟩
      | succ _ => exact ⟨true, hj⟩
    choose x hx using hbit
    have hsing_inter :
        (⋂ n : ℕ, compactTreePlankTopZeroSet {y : ℕ → Bool | y n = x n}) =
          ({CompactTreePlank.diag x} : Set CompactTreePlank) := by
      ext p
      simp only [Set.mem_iInter, mem_compactTreePlankTopZeroSet_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · intro hp
        obtain ⟨y, -, hpy⟩ := hp 0
        have hyx : y = x := funext fun n ↦ by
          obtain ⟨z, hzn, hpz⟩ := hp n
          have hyz : y = z := OnePointLindelof.some_inj.mp (congrArg Prod.fst (hpy.symm.trans hpz))
          exact (congrFun hyz n).trans hzn
        subst hyx
        exact Subtype.ext hpy
      · rintro rfl n
        exact ⟨x, rfl, rfl⟩
    have hsing_mem : ({CompactTreePlank.diag x} : Set CompactTreePlank) ∈ 𝒰 := by
      rw [← hsing_inter]
      exact Set.isSigmaCompleteSetFilter_iff.mp hσ _ hx
    exact isFixedSetFilter_of_singleton_mem h𝒰 hsing_mem

/-! ### 3. Right-hand edge $R$ is not $C^*$-embedded in `CompactTreePlank` -/

private lemma diag_mem_closure_horiz_image {x : ℕ → Bool} {S : Set BinarySeq}
    (h : TreeCompactification.branch x ∈ closure (TreeCompactification.node '' S)) :
    CompactTreePlank.diag x ∈
      closure ((fun s : BinarySeq ↦ CompactTreePlank.horiz (OnePointLindelof.some x) s) '' S) := by
  rw [mem_closure_iff]
  intro W hW hxW
  obtain ⟨O, hO, rfl⟩ := CompactTreePlank.isInducing_val.isOpen_iff.mp hW
  have hj : Continuous (fun t : TreeCompactification ↦ (OnePointLindelof.some x, t)) :=
    continuous_const.prodMk continuous_id
  obtain ⟨_, hpO, s, hsS, rfl⟩ :=
    mem_closure_iff.mp h ((fun t ↦ (OnePointLindelof.some x, t)) ⁻¹' O) (hO.preimage hj) hxW
  exact ⟨CompactTreePlank.horiz (OnePointLindelof.some x) s, hpO, s, hsS, rfl⟩

/-- The right-hand edge $R = \{\infty\} \times D$ (`compactTreePlankRight`) is not $C^*$-embedded
in `CompactTreePlank`. -/
theorem not_isCStarEmbedded_compactTreePlankRight :
    ¬ IsCStarEmbedded compactTreePlankRight := by
  classical
  intro hCStar
  obtain ⟨U, V, C, -, -, -, -, hF_eq, ⟨hF_homeo⟩, hUC, hVC⟩ :=
    exists_disjoint_open_common_frontier_cantor
  let f : ↥compactTreePlankRight →ᵇ ℝ :=
    { toFun := fun q ↦ if compactTreePlankRightHomeomorphBinarySeq q ∈ C then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := ⟨1, fun q₁ q₂ ↦ by
        rw [Real.dist_eq]
        split_ifs <;> norm_num⟩ }
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp hCStar f
  have hg_right : ∀ s : BinarySeq,
      g (CompactTreePlank.horiz OnePointLindelof.infty s) = if s ∈ C then 1 else 0 := fun s ↦ by
    let rPt : ↥compactTreePlankRight := compactTreePlankRightHomeomorphBinarySeq.symm s
    have hval : rPt.1 = CompactTreePlank.horiz OnePointLindelof.infty s := rfl
    have hgr : g rPt = f rPt := DFunLike.congr_fun hg rPt
    rw [← hval, hgr]
    change (if compactTreePlankRightHomeomorphBinarySeq rPt ∈ C then (1 : ℝ) else 0) =
      if s ∈ C then 1 else 0
    rw [compactTreePlankRightHomeomorphBinarySeq.apply_symm_apply]
  let Bs : BinarySeq → Set (ℕ → Bool) := fun s ↦
    {x : ℕ → Bool |
      g (CompactTreePlank.horiz (OnePointLindelof.some x) s) ≠
        g (CompactTreePlank.horiz OnePointLindelof.infty s)}
  have hBs_cnt : ∀ s : BinarySeq, (Bs s).Countable := fun s ↦ by
    let φ : C(CantorLindelof, ℝ) :=
      ⟨fun y ↦ g (CompactTreePlank.horiz y s),
        g.continuous.comp ((continuous_id.prodMk continuous_const).subtype_mk _)⟩
    exact countable_some_ne_infty_of_continuous_cantorLindelof φ
  let B : Set (ℕ → Bool) := ⋃ s : BinarySeq, Bs s
  have : Countable BinarySeq := BinarySeq.countable
  have hB_cnt : B.Countable := Set.countable_iUnion hBs_cnt
  have hF_not_cnt : ¬ (frontier U).Countable := fun hcnt ↦ by
    have : Countable ↥(frontier U) := hcnt.to_subtype
    exact not_countable_iff.mpr
      (hF_homeo.toEquiv.uncountable_iff.mpr uncountable_cantorSpace) this
  have hFB_ne : (frontier U \ B).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    refine hF_not_cnt (Set.Countable.mono (fun x hxF ↦ ?_) hB_cnt)
    by_contra hxB
    exact Set.notMem_empty x (hemp ▸ ⟨hxF, hxB⟩)
  obtain ⟨x, hxF, hxB⟩ := hFB_ne
  have hg_some : ∀ s : BinarySeq,
      g (CompactTreePlank.horiz (OnePointLindelof.some x) s) = if s ∈ C then 1 else 0 := fun s ↦ by
    have hxBs : x ∉ Bs s := fun h ↦ hxB (Set.mem_iUnion.mpr ⟨s, h⟩)
    have heq : g (CompactTreePlank.horiz (OnePointLindelof.some x) s) =
        g (CompactTreePlank.horiz OnePointLindelof.infty s) := not_not.mp hxBs
    exact heq.trans (hg_right s)
  have hx_clC : CompactTreePlank.diag x ∈
      closure ((fun s : BinarySeq ↦ CompactTreePlank.horiz (OnePointLindelof.some x) s) '' C) :=
    diag_mem_closure_horiz_image (hUC ⟨x, frontier_subset_closure hxF, rfl⟩)
  have hx_clCc : CompactTreePlank.diag x ∈
      closure ((fun s : BinarySeq ↦ CompactTreePlank.horiz (OnePointLindelof.some x) s) '' Cᶜ) :=
    diag_mem_closure_horiz_image (hVC ⟨x, frontier_subset_closure (hF_eq ▸ hxF), rfl⟩)
  have hg1 : g (CompactTreePlank.diag x) = 1 := by
    refine closure_minimal ?_ (isClosed_singleton.preimage g.continuous) hx_clC
    rintro _ ⟨s, hsC, rfl⟩
    change g (CompactTreePlank.horiz (OnePointLindelof.some x) s) = 1
    rw [hg_some s]
    simp [hsC]
  have hg0 : g (CompactTreePlank.diag x) = 0 := by
    refine closure_minimal ?_ (isClosed_singleton.preimage g.continuous) hx_clCc
    rintro _ ⟨s, hsCc, rfl⟩
    change g (CompactTreePlank.horiz (OnePointLindelof.some x) s) = 0
    have hs_not : s ∉ C := hsCc
    rw [hg_some s]
    simp [hs_not]
  exact one_ne_zero (hg1.symm.trans hg0)

/-- The right-hand edge $R = \{\infty\} \times D$ (`compactTreePlankRight`) is not $C$-embedded in
`CompactTreePlank`. -/
theorem not_isCEmbedded_compactTreePlankRight :
    ¬ IsCEmbedded compactTreePlankRight :=
  mt IsCEmbedded.isCStarEmbedded not_isCStarEmbedded_compactTreePlankRight

/-! ### 4. Headline existential summary theorem -/

/-- **Compact-tree plank counterexample**: there exists a realcompact non-compact topological space
containing a closed copy of $\mathbb{N}$ that is not $C^*$-embedded. -/
theorem exists_realcompact_plank_closedCopyOfNat_not_isCStarEmbedded :
    ∃ (X : Type) (tX : TopologicalSpace X) (R : Set X),
      @IsRealcompactSpace X tX ∧ ¬ @CompactSpace X tX ∧
      @IsClosedCopyOfNat X tX R ∧ ¬ @IsCStarEmbedded X tX R :=
  ⟨CompactTreePlank, inferInstance, compactTreePlankRight,
    isRealcompactSpace_compactTreePlank,
    not_compactSpace_compactTreePlank,
    isClosedCopyOfNat_compactTreePlankRight,
    not_isCStarEmbedded_compactTreePlankRight⟩

end Papers.arxiv_2211_16545
