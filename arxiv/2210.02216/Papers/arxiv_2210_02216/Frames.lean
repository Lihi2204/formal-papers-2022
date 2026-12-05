module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Rel
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Papers.arxiv_2210_02216.NuclearBitopology

/-!
# Fairtlough–Mendler Frames, Refined Regular Open Locales, and Modal FM Frames

This module formalizes Fairtlough–Mendler (refined birelational) frames $(X, \le_1, \le_2)$, their
Alexandroff refined bitopological spaces, the complete Heyting algebra (`Order.Frame`)
$\mathbb{H}_{\mathsf{RO}_{12}}$ of refined regular open subsets, and modal Fairtlough–Mendler frames
$(X, \le_1, \le_2, R)$ using Mathlib's `SetRel` (`arXiv:2210.02216`, Sections 2.1–2.2 and 3.2).

## Main declarations

- `Papers.arxiv_2210_02216.FMFrame`: refined birelational (Fairtlough–Mendler) frames
  $(X, \le_1, \le_2)$ with $\le_2 \subseteq \le_1$ partial orders, together with
  `FMFrame.le2_subset_le1_iff_top1_subset_top2` ($\le_2 \subseteq \le_1 \iff \tau_1 \subseteq
  \tau_2$), `FMFrame.toRefinedBitopSpace`, explicit relational characterizations
  `FMFrame.mem_int1_iff`, `FMFrame.mem_cl2_iff`, `FMFrame.mem_ro12Op_iff`, and
  `FMFrame.mem_ro12Op_up1_iff`.
- `Papers.arxiv_2210_02216.FMFrame.ro12Nucleus`,
  `Papers.arxiv_2210_02216.FMFrame.ro12Nucleus_isDense`: the dense nucleus
  $\mathsf{I}_1 \mathsf{C}_2$ on the $\tau_1$-opens of an FM frame.
- `Papers.arxiv_2210_02216.FMFrame.RO12`: the complete Heyting algebra (`Order.Frame`)
  $\mathbb{H}_{\mathsf{RO}_{12}}$ with explicit set-theoretic operations (`bot_val`, `top_val`,
  `inf_val`, `sup_val`, `himp_val`, `compl_val`, `sInf_val`, `sSup_val`) and order isomorphisms
  `ro12OrderIsoFixed` and `ro12OrderIsoSublocale`.
- `Papers.arxiv_2210_02216.FMModalFrame`: modal Fairtlough–Mendler frames $(X, \le_1, \le_2, R)$
  with `rel : SetRel X X` such that `rel.core` preserves refined regular open sets.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 2.1 (lines 166–173): `FMFrame`, `FMFrame.le2_subset_le1_iff_top1_subset_top2`,
  `FMFrame.toRefinedBitopSpace`.
- Section 2.2 (lines 217–221): `FMFrame.ro12Nucleus`, `FMFrame.ro12Nucleus_isDense`,
  `FMFrame.RO12` (Lemma, lines 219–221).
- Section 3.2 (lines 234–241): `SetRel.image`, `SetRel.preimage`, `SetRel.core`, and
  `FMModalFrame`.

## Formalization Notes

None (see `README.md#formalization-notes` for Section 2.2 nucleus note).
-/

public section

namespace Papers.arxiv_2210_02216

universe u

/-! ### Helper for arbitrary intersections under `SetRel.core` -/

/-- `SetRel.core` preserves arbitrary set-theoretic intersections. -/
theorem setRel_core_sInter {X : Type u} (R : SetRel X X) (S : Set (Set X)) :
    R.core (⋂₀ S) = ⋂ Y ∈ S, R.core Y := by
  ext w
  simp only [SetRel.mem_core, Set.mem_sInter, Set.mem_iInter]
  exact ⟨fun h Y hY _ hRv ↦ h hRv Y hY, fun h _ hRv Y hY ↦ h Y hY hRv⟩

/-! ### Fairtlough–Mendler (refined birelational) frames -/

/-- A *refined birelational frame* (or *Fairtlough–Mendler frame*, FM frame) is a tuple
$(X, \le_1, \le_2)$ where $\le_1$ and $\le_2$ are partial orders on $X$ with
$\le_2 \subseteq \le_1$. -/
@[ext]
structure FMFrame (X : Type u) where
  /-- Coarser partial order $\le_1$. -/
  po1 : PartialOrder X
  /-- Finer partial order $\le_2$. -/
  po2 : PartialOrder X
  /-- Refinement inclusion $\le_2 \subseteq \le_1$. -/
  le1_of_le2 : ∀ ⦃x y : X⦄, po2.le x y → po1.le x y

namespace FMFrame

variable {X : Type u}

/-- Relation helper for $\le_1$ in an FM frame. -/
def le1 (F : FMFrame X) (x y : X) : Prop := F.po1.le x y

/-- Relation helper for $\le_2$ in an FM frame. -/
def le2 (F : FMFrame X) (x y : X) : Prop := F.po2.le x y

/-- Definitional expansion of `FMFrame.le1`. -/
lemma le1_def (F : FMFrame X) (x y : X) : F.le1 x y = F.po1.le x y := by rfl

/-- Definitional expansion of `FMFrame.le2`. -/
lemma le2_def (F : FMFrame X) (x y : X) : F.le2 x y = F.po2.le x y := by rfl

@[simp, grind =]
lemma le1_iff (F : FMFrame X) (x y : X) : F.le1 x y ↔ F.po1.le x y := by rfl

@[simp, grind =]
lemma le2_iff (F : FMFrame X) (x y : X) : F.le2 x y ↔ F.po2.le x y := by rfl

lemma le1_refl (F : FMFrame X) (x : X) : F.le1 x x := F.po1.le_refl x

lemma le1_trans (F : FMFrame X) {x y z : X} (h1 : F.le1 x y) (h2 : F.le1 y z) : F.le1 x z :=
  F.po1.le_trans x y z h1 h2

lemma le2_refl (F : FMFrame X) (x : X) : F.le2 x x := F.po2.le_refl x

lemma le2_trans (F : FMFrame X) {x y z : X} (h1 : F.le2 x y) (h2 : F.le2 y z) : F.le2 x z :=
  F.po2.le_trans x y z h1 h2

/-- The Alexandroff upset topology $\tau_{\le_1}$ induced by $\le_1$. -/
@[instance_reducible]
def top1 (F : FMFrame X) : TopologicalSpace X :=
  @Topology.upperSet X F.po1.toPreorder

/-- The Alexandroff upset topology $\tau_{\le_2}$ induced by $\le_2$. -/
@[instance_reducible]
def top2 (F : FMFrame X) : TopologicalSpace X :=
  @Topology.upperSet X F.po2.toPreorder

/-- A subset is $\tau_{\le_1}$-open iff it is upward-closed under $\le_1$. -/
theorem isOpen_top1_iff (F : FMFrame X) (U : Set X) :
    F.top1.IsOpen U ↔ ∀ ⦃x y : X⦄, F.le1 x y → x ∈ U → y ∈ U := Iff.rfl

/-- A subset is $\tau_{\le_2}$-open iff it is upward-closed under $\le_2$. -/
theorem isOpen_top2_iff (F : FMFrame X) (U : Set X) :
    F.top2.IsOpen U ↔ ∀ ⦃x y : X⦄, F.le2 x y → x ∈ U → y ∈ U := Iff.rfl

/-- Refinement characterization:
$\le_2 \subseteq \le_1$ iff $\tau_{\le_1} \subseteq \tau_{\le_2}$. -/
theorem le2_subset_le1_iff_top1_subset_top2 (po1 po2 : PartialOrder X) :
    (∀ ⦃x y : X⦄, po2.le x y → po1.le x y) ↔
      (∀ ⦃U : Set X⦄, (@Topology.upperSet X po1.toPreorder).IsOpen U →
        (@Topology.upperSet X po2.toPreorder).IsOpen U) := by
  constructor
  · intro h U hU x y hxy hx
    exact hU (h hxy) hx
  · intro h x y hxy
    have hU : (@Topology.upperSet X po1.toPreorder).IsOpen {z | po1.le x z} :=
      fun a b hab ha ↦ po1.le_trans _ _ _ ha hab
    exact h hU hxy (po1.le_refl x)

/-- The refined bi-Alexandroff bitopological space $(X, \tau_{\le_1}, \tau_{\le_2})$ associated to
an FM frame $(X, \le_1, \le_2)$. -/
def toRefinedBitopSpace (F : FMFrame X) : RefinedBitopSpace X where
  top1 := F.top1
  top2 := F.top2
  isOpen2_of_isOpen1 :=
    (le2_subset_le1_iff_top1_subset_top2 F.po1 F.po2).mp F.le1_of_le2

@[simp, grind =]
lemma toRefinedBitopSpace_top1 (F : FMFrame X) : F.toRefinedBitopSpace.top1 = F.top1 := by rfl

@[simp, grind =]
lemma toRefinedBitopSpace_top2 (F : FMFrame X) : F.toRefinedBitopSpace.top2 = F.top2 := by rfl

/-- The $\le_1$-upset closure $\uparrow_1 Y = \{z \mid \exists y \in Y,\ y \le_1 z\}$. -/
def up1 (F : FMFrame X) (Y : Set X) : Set X :=
  {z | ∃ y ∈ Y, F.le1 y z}

/-- Definitional expansion of `FMFrame.up1`. -/
lemma up1_def (F : FMFrame X) (Y : Set X) :
    F.up1 Y = {z | ∃ y ∈ Y, F.le1 y z} := by rfl

@[simp, grind =]
lemma mem_up1 {F : FMFrame X} {Y : Set X} {z : X} :
    z ∈ F.up1 Y ↔ ∃ y ∈ Y, F.le1 y z := by rfl

/-- Explicit relational formula for $\tau_1$-interior:
$w \in \mathsf{I}_1(Y) \iff \forall v \ge_1 w,\ v \in Y$. -/
theorem mem_int1_iff (F : FMFrame X) (Y : Set X) (w : X) :
    w ∈ F.toRefinedBitopSpace.int1 Y ↔ ∀ v, F.le1 w v → v ∈ Y := by
  rw [RefinedBitopSpace.int1_eq, toRefinedBitopSpace_top1, @mem_interior X F.top1]
  constructor
  · rintro ⟨U, hUY, hUopen, hwU⟩ v hwv
    exact hUY (hUopen hwv hwU)
  · intro h
    refine ⟨{v | F.le1 w v}, fun v hv ↦ h v hv, ?_, F.le1_refl w⟩
    intro a b hab hwa
    exact F.le1_trans hwa hab

/-- Explicit relational formula for $\tau_2$-closure:
$w \in \mathsf{C}_2(Y) \iff \exists u \ge_2 w,\ u \in Y$. -/
theorem mem_cl2_iff (F : FMFrame X) (Y : Set X) (w : X) :
    w ∈ F.toRefinedBitopSpace.cl2 Y ↔ ∃ u, F.le2 w u ∧ u ∈ Y := by
  rw [RefinedBitopSpace.cl2_eq, toRefinedBitopSpace_top2, @mem_closure_iff X F.top2]
  constructor
  · intro h
    have hU : F.top2.IsOpen {u | F.le2 w u} :=
      fun a b hab hwa ↦ F.le2_trans hwa hab
    exact h {u | F.le2 w u} hU (F.le2_refl w)
  · rintro ⟨u, hwu, huY⟩ U hUopen hwU
    exact ⟨u, hUopen hwu hwU, huY⟩

/-- Explicit relational formula for $\mathsf{I}_1 \mathsf{C}_2(Y)$:
$w \in \mathsf{I}_1 \mathsf{C}_2(Y) \iff \forall v \ge_1 w,\ \exists u \ge_2 v,\ u \in Y$. -/
theorem mem_ro12Op_iff (F : FMFrame X) (Y : Set X) (w : X) :
    w ∈ F.toRefinedBitopSpace.ro12Op Y ↔ ∀ v, F.le1 w v → ∃ u, F.le2 v u ∧ u ∈ Y := by
  rw [RefinedBitopSpace.ro12Op_def, F.mem_int1_iff]
  simp only [F.mem_cl2_iff]

/-- Explicit relational formula for $\mathsf{I}_1 \mathsf{C}_2(\uparrow_1 Y)$:
$w \in \mathsf{I}_1 \mathsf{C}_2(\uparrow_1 Y) \iff
\forall v \ge_1 w,\ \exists u \ge_2 v,\ \exists z' \le_1 u,\ z' \in Y$. -/
theorem mem_ro12Op_up1_iff (F : FMFrame X) (Y : Set X) (w : X) :
    w ∈ F.toRefinedBitopSpace.ro12Op (F.up1 Y) ↔
      ∀ v, F.le1 w v → ∃ u, F.le2 v u ∧ ∃ z', F.le1 z' u ∧ z' ∈ Y := by
  rw [F.mem_ro12Op_iff]
  simp only [mem_up1]
  exact ⟨fun h v hv ↦ let ⟨u, hvu, z', hz', hzu⟩ := h v hv; ⟨u, hvu, z', hzu, hz'⟩,
    fun h v hv ↦ let ⟨u, hvu, z', hzu, hz'⟩ := h v hv; ⟨u, hvu, z', hz', hzu⟩⟩

/-- Every refined regular open set is a $\le_1$-upset. -/
lemma isUpper1_of_isRO12 (F : FMFrame X) {Y : Set X}
    (hY : F.toRefinedBitopSpace.IsRO12 Y) {x y : X} (hxy : F.le1 x y) (hx : x ∈ Y) :
    y ∈ Y := by
  rw [RefinedBitopSpace.isRO12_iff] at hY
  rw [hY, F.mem_ro12Op_iff] at hx ⊢
  intro v hyv
  exact hx v (F.le1_trans hxy hyv)

/-- For any subset $Y$ and any refined regular open set $Z$, $Y \subseteq Z$ implies
$\mathsf{I}_1 \mathsf{C}_2(Y) \subseteq Z$. -/
lemma ro12Op_subset_of_subset (F : FMFrame X) {Y Z : Set X}
    (hZ : F.toRefinedBitopSpace.IsRO12 Z) (hYZ : Y ⊆ Z) :
    F.toRefinedBitopSpace.ro12Op Y ⊆ Z := by
  rw [RefinedBitopSpace.isRO12_iff] at hZ
  calc F.toRefinedBitopSpace.ro12Op Y
    _ ⊆ F.toRefinedBitopSpace.ro12Op Z := F.toRefinedBitopSpace.ro12Op_mono hYZ
    _ = Z := hZ.symm

/-- The nucleus $\mathsf{I}_1 \mathsf{C}_2$ on the complete Heyting algebra of $\tau_1$-opens. -/
def ro12Nucleus (F : FMFrame X) : Nucleus (@TopologicalSpace.Opens X F.top1) :=
  F.toRefinedBitopSpace.ro12Nucleus

/-- The nucleus `F.ro12Nucleus` on $\tau_1$-opens is dense (`Nucleus.IsDense`). -/
theorem ro12Nucleus_isDense (F : FMFrame X) :
    let _ := F.top1
    F.ro12Nucleus.IsDense :=
  F.toRefinedBitopSpace.ro12Nucleus_isDense

/-- The complete Heyting algebra $\mathbb{H}_{\mathsf{RO}_{12}}$ of refined regular open subsets
of an FM frame $(X, \le_1, \le_2)$. -/
@[expose] def RO12 (F : FMFrame X) : Type u :=
  F.toRefinedBitopSpace.RO12

namespace RO12

variable {F : FMFrame X}

@[ext]
lemma ext {Y Z : F.RO12} (h : Y.1 = Z.1) : Y = Z := Subtype.ext h

/-- Partial order on `F.RO12` given by subset inclusion. -/
instance instPartialOrder : PartialOrder F.RO12 := Subtype.partialOrder _

@[simp, grind =]
lemma le_iff {Y Z : F.RO12} : Y ≤ Z ↔ Y.1 ⊆ Z.1 := Iff.rfl

/-- Explicit Heyting implication on `F.RO12`:
$Y \to_{\mathsf{RO}_{12}} Z = \mathsf{I}_1((X \setminus Y) \cup Z)$. -/
def himpSet (F : FMFrame X) (Y Z : Set X) : Set X :=
  F.toRefinedBitopSpace.int1 (Yᶜ ∪ Z)

/-- Definitional expansion of `FMFrame.RO12.himpSet`. -/
lemma himpSet_def (F : FMFrame X) (Y Z : Set X) :
    himpSet F Y Z = F.toRefinedBitopSpace.int1 (Yᶜ ∪ Z) := by rfl

/-- Relational formula for `himpSet`:
$w \in Y \to_{\mathsf{RO}_{12}} Z \iff \forall v \ge_1 w,\ (v \in Y \to v \in Z)$. -/
theorem mem_himpSet_iff (F : FMFrame X) (Y Z : Set X) (w : X) :
    w ∈ himpSet F Y Z ↔ ∀ v, F.le1 w v → v ∈ Y → v ∈ Z := by
  rw [himpSet_def, F.mem_int1_iff]
  simp only [Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]

/-- `himpSet F Y Z` is refined regular open whenever `Y` and `Z` are refined regular open. -/
theorem isRO12_himpSet (F : FMFrame X) {Y Z : Set X}
    (hY : F.toRefinedBitopSpace.IsRO12 Y) (hZ : F.toRefinedBitopSpace.IsRO12 Z) :
    F.toRefinedBitopSpace.IsRO12 (himpSet F Y Z) := by
  rw [RefinedBitopSpace.isRO12_iff] at hZ ⊢
  apply Set.Subset.antisymm
  · rw [himpSet_def, RefinedBitopSpace.int1_eq]
    exact F.toRefinedBitopSpace.subset_ro12Op_of_isOpen1
      (@isOpen_interior X F.top1 (Yᶜ ∪ Z))
  · intro w hw
    rw [mem_himpSet_iff]
    intro v hwv hvY
    rw [hZ, F.mem_ro12Op_iff]
    intro u hvu
    rw [F.mem_ro12Op_iff] at hw
    obtain ⟨t, hut, ht⟩ := hw u (F.le1_trans hwv hvu)
    rw [mem_himpSet_iff] at ht
    have htY : t ∈ Y := F.isUpper1_of_isRO12 hY
      (F.le1_trans hvu (F.le1_of_le2 hut)) hvY
    exact ⟨t, hut, ht t (F.le1_refl t) htY⟩

/-- Arbitrary intersection of refined regular open sets is refined regular open. -/
theorem isRO12_sInter (F : FMFrame X) (S : Set F.RO12) :
    F.toRefinedBitopSpace.IsRO12 (⋂₀ (Subtype.val '' S)) := by
  rw [RefinedBitopSpace.isRO12_iff]
  apply Set.Subset.antisymm
  · intro w hw
    rw [F.mem_ro12Op_iff]
    intro v hwv
    refine ⟨v, F.le2_refl v, ?_⟩
    rintro _ ⟨Y, hYS, rfl⟩
    exact F.isUpper1_of_isRO12 Y.2 hwv (hw Y.1 ⟨Y, hYS, rfl⟩)
  · intro w hw t ht
    obtain ⟨Y, hYS, rfl⟩ := ht
    have hsub : ⋂₀ (Subtype.val '' S) ⊆ Y.1 := Set.sInter_subset_of_mem ⟨Y, hYS, rfl⟩
    exact F.ro12Op_subset_of_subset Y.2 hsub hw

/-- The empty set is refined regular open. -/
lemma isRO12_empty (F : FMFrame X) :
    F.toRefinedBitopSpace.IsRO12 (∅ : Set X) := by
  rw [RefinedBitopSpace.isRO12_iff, RefinedBitopSpace.ro12Op_def,
    RefinedBitopSpace.cl2_eq, RefinedBitopSpace.int1_eq, toRefinedBitopSpace_top2,
    toRefinedBitopSpace_top1, @closure_empty X F.top2, @interior_empty X F.top1]

/-- The whole universe `Set.univ` is refined regular open. -/
lemma isRO12_univ (F : FMFrame X) :
    F.toRefinedBitopSpace.IsRO12 (Set.univ : Set X) := by
  rw [RefinedBitopSpace.isRO12_iff]
  apply Set.Subset.antisymm
  · exact F.toRefinedBitopSpace.subset_ro12Op_of_isOpen1 F.toRefinedBitopSpace.top1.isOpen_univ
  · exact Set.subset_univ _

/-- Complete Heyting algebra (`Order.Frame`) structure on `F.RO12` with exact set-theoretic
operations: $\bot = \emptyset$, $\top = X$, $\land = \cap$,
$Y \lor_{\mathsf{RO}_{12}} Z = \mathsf{I}_1 \mathsf{C}_2(Y \cup Z)$,
$Y \to_{\mathsf{RO}_{12}} Z = \mathsf{I}_1((X \setminus Y) \cup Z)$,
$\bigwedge S = \bigcap S$, and $\bigvee S = \mathsf{I}_1 \mathsf{C}_2(\bigcup S)$. -/
instance instCompleteLattice : CompleteLattice F.RO12 where
  inf Y Z := ⟨Y.1 ∩ Z.1, by
    have hY : F.toRefinedBitopSpace.top1.IsOpen Y.1 := by
      have hy := RefinedBitopSpace.isRO12_iff _ _ |>.mp Y.2
      exact hy.symm ▸ F.toRefinedBitopSpace.isOpen1_ro12Op Y.1
    rw [RefinedBitopSpace.isRO12_iff, F.toRefinedBitopSpace.ro12Op_inter hY,
      ← (RefinedBitopSpace.isRO12_iff _ _).mp Y.2,
      ← (RefinedBitopSpace.isRO12_iff _ _).mp Z.2]⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  sup Y Z := ⟨F.toRefinedBitopSpace.ro12Op (Y.1 ∪ Z.1),
    (RefinedBitopSpace.isRO12_iff _ _).mpr (F.toRefinedBitopSpace.ro12Op_idem (Y.1 ∪ Z.1)).symm⟩
  le_sup_left Y Z := by
    have hY : F.toRefinedBitopSpace.top1.IsOpen Y.1 :=
      ((RefinedBitopSpace.isRO12_iff _ _).mp Y.2).symm ▸ F.toRefinedBitopSpace.isOpen1_ro12Op Y.1
    have hZ : F.toRefinedBitopSpace.top1.IsOpen Z.1 :=
      ((RefinedBitopSpace.isRO12_iff _ _).mp Z.2).symm ▸ F.toRefinedBitopSpace.isOpen1_ro12Op Z.1
    have hYZ : F.toRefinedBitopSpace.top1.IsOpen (Y.1 ∪ Z.1) := by
      simpa using F.toRefinedBitopSpace.top1.isOpen_sUnion {Y.1, Z.1} (by
        rintro U (rfl | rfl) <;> assumption)
    exact Set.subset_union_left.trans (F.toRefinedBitopSpace.subset_ro12Op_of_isOpen1 hYZ)
  le_sup_right Y Z := by
    have hY : F.toRefinedBitopSpace.top1.IsOpen Y.1 :=
      ((RefinedBitopSpace.isRO12_iff _ _).mp Y.2).symm ▸ F.toRefinedBitopSpace.isOpen1_ro12Op Y.1
    have hZ : F.toRefinedBitopSpace.top1.IsOpen Z.1 :=
      ((RefinedBitopSpace.isRO12_iff _ _).mp Z.2).symm ▸ F.toRefinedBitopSpace.isOpen1_ro12Op Z.1
    have hYZ : F.toRefinedBitopSpace.top1.IsOpen (Y.1 ∪ Z.1) := by
      simpa using F.toRefinedBitopSpace.top1.isOpen_sUnion {Y.1, Z.1} (by
        rintro U (rfl | rfl) <;> assumption)
    exact Set.subset_union_right.trans (F.toRefinedBitopSpace.subset_ro12Op_of_isOpen1 hYZ)
  sup_le Y Z W hYW hZW := F.ro12Op_subset_of_subset W.2 (Set.union_subset hYW hZW)
  top := ⟨Set.univ, isRO12_univ F⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, isRO12_empty F⟩
  bot_le _ := Set.empty_subset _
  sInf S := ⟨⋂₀ (Subtype.val '' S), isRO12_sInter F S⟩
  isGLB_sInf S := ⟨fun Y hY ↦ Set.sInter_subset_of_mem ⟨Y, hY, rfl⟩,
    fun Z hZ ↦ Set.subset_sInter (by rintro _ ⟨Y, hY, rfl⟩; exact hZ hY)⟩
  sSup S := ⟨F.toRefinedBitopSpace.ro12Op (⋃₀ (Subtype.val '' S)),
    (RefinedBitopSpace.isRO12_iff _ _).mpr (F.toRefinedBitopSpace.ro12Op_idem _).symm⟩
  isLUB_sSup S := by
    refine ⟨?_, ?_⟩
    · intro Y hY
      have hopen : F.toRefinedBitopSpace.top1.IsOpen (⋃₀ (Subtype.val '' S)) :=
        F.toRefinedBitopSpace.top1.isOpen_sUnion _ (by
          rintro _ ⟨Z, _, rfl⟩
          exact ((RefinedBitopSpace.isRO12_iff _ _).mp Z.2).symm ▸
            F.toRefinedBitopSpace.isOpen1_ro12Op Z.1)
      exact (Set.subset_sUnion_of_mem (Set.mem_image_of_mem Subtype.val hY)).trans
        (F.toRefinedBitopSpace.subset_ro12Op_of_isOpen1 hopen)
    · intro Z hZ
      refine F.ro12Op_subset_of_subset Z.2 (Set.sUnion_subset ?_)
      rintro _ ⟨Y, hY, rfl⟩
      exact hZ hY

/-- Heyting algebra structure on `F.RO12`. -/
instance instHeytingAlgebra : HeytingAlgebra F.RO12 where
  __ := instCompleteLattice
  himp Y Z := ⟨himpSet F Y.1 Z.1, isRO12_himpSet F Y.2 Z.2⟩
  le_himp_iff A Y Z := by
    constructor
    · intro h w ⟨hwA, hwY⟩
      exact (mem_himpSet_iff F Y.1 Z.1 w).mp (h hwA) w (F.le1_refl w) hwY
    · intro h w hwA
      rw [mem_himpSet_iff]
      intro v hwv hvY
      exact h ⟨F.isUpper1_of_isRO12 A.2 hwv hwA, hvY⟩
  compl Y := ⟨himpSet F Y.1 ∅, isRO12_himpSet F Y.2 (isRO12_empty F)⟩
  himp_bot _ := rfl

/-- Complete Heyting algebra (`Order.Frame`) structure on `F.RO12`. -/
instance instFrame : Order.Frame F.RO12 where
  __ := instCompleteLattice
  __ := instHeytingAlgebra

@[simp] lemma bot_val : (⊥ : F.RO12).1 = ∅ := by rfl
@[simp] lemma top_val : (⊤ : F.RO12).1 = Set.univ := by rfl
@[simp, grind =] lemma inf_val (Y Z : F.RO12) : (Y ⊓ Z).1 = Y.1 ∩ Z.1 := by rfl
@[simp, grind =] lemma sup_val (Y Z : F.RO12) :
    (Y ⊔ Z).1 = F.toRefinedBitopSpace.ro12Op (Y.1 ∪ Z.1) := by rfl
@[simp, grind =] lemma himp_val (Y Z : F.RO12) : (Y ⇨ Z).1 = himpSet F Y.1 Z.1 := by rfl
@[simp, grind =] lemma compl_val (Y : F.RO12) : (Yᶜ).1 = himpSet F Y.1 ∅ := by rfl
@[simp, grind =] lemma sInf_val (S : Set F.RO12) :
    (sInf S).1 = ⋂₀ (Subtype.val '' S) := by rfl
@[simp, grind =] lemma sSup_val (S : Set F.RO12) :
    (sSup S).1 = F.toRefinedBitopSpace.ro12Op (⋃₀ (Subtype.val '' S)) := by rfl

end RO12

/-- Order isomorphism between `F.RO12` and `NucleusFixed F.ro12Nucleus`. -/
def ro12OrderIsoFixed (F : FMFrame X) :
    let _ := F.top1
    F.RO12 ≃o NucleusFixed F.ro12Nucleus :=
  F.toRefinedBitopSpace.ro12OrderIsoFixed

/-- Order isomorphism between `F.RO12` and Mathlib's sublocale `F.ro12Nucleus.toSublocale`. -/
def ro12OrderIsoSublocale (F : FMFrame X) :
    let _ := F.top1
    F.RO12 ≃o F.ro12Nucleus.toSublocale :=
  F.toRefinedBitopSpace.ro12OrderIsoSublocale

end FMFrame

/-! ### Modal Fairtlough–Mendler frames -/

/-- A *modal Fairtlough–Mendler frame* (modal FM frame) is a tuple $(X, \le_1, \le_2, R)$ where
$(X, \le_1, \le_2)$ is an FM frame and $R \subseteq X \times X$ is a binary relation
(`SetRel X X`) such that $\Box_{\mathsf{RO}_{12}}(Y) = \{w \in X \mid R[w] \subseteq Y\} \in
\mathsf{RO}_{12}(X)$ for every $Y \in \mathsf{RO}_{12}(X)$. -/
@[ext]
structure FMModalFrame (X : Type u) extends FMFrame X where
  /-- Modal accessibility relation $R$ on $X$ as a canonical `SetRel X X`. -/
  rel : SetRel X X
  /-- Admissibility: $\Box_R$ (`rel.core`) preserves refined regular open subsets. -/
  box_mem_ro12 : ∀ ⦃Y : Set X⦄, toFMFrame.toRefinedBitopSpace.IsRO12 Y →
    toFMFrame.toRefinedBitopSpace.IsRO12 (rel.core Y)

end Papers.arxiv_2210_02216
