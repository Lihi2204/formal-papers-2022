module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Frame.Nucleus
public import Mathlib.Order.Nucleus
public import Mathlib.Order.Sublocale
public import Mathlib.Topology.Sets.Opens

/-!
# Nuclei, Fixed-Point Locales, and Refined Bitopological Spaces

This module formalizes the general bitopological and nuclear algebra preliminaries of Zhiguang
Zhao's correspondence theory for modal Fairtlough–Mendler (FM) semantics of intuitionistic modal
logic (`arXiv:2210.02216`, Sections 2.1–2.2), reusing Mathlib's `Nucleus` and `Sublocale` and
`PaperLib.Order.Frame.Nucleus`'s `Nucleus.IsDense`.

## Main declarations

- `Papers.arxiv_2210_02216.IsDenseNucleus`: density $j(\bot) = \bot$ of a nucleus on a Heyting
  algebra, coinciding with `Nucleus.IsDense` on locales (`isDenseNucleus_iff_nucleus_isDense`).
- `Papers.arxiv_2210_02216.NucleusFixed`: fixed-point subalgebra $H_j = \{a \in H \mid a =
  j(a)\}$ of a nucleus $j : \mathrm{Nucleus}\ H$, equipped with its `HeytingAlgebra` structure for
  arbitrary Heyting algebras (`bot_val`, `top_val`, `inf_val`, `sup_val`, `himp_val`), its
  `Order.Frame` structure for locales (`sInf_val`, `sSup_val`), and explicit order isomorphisms
  `NucleusFixed.orderIsoRange` and `NucleusFixed.orderIsoSublocale` to `Set.range j` and
  `j.toSublocale`.
- `Papers.arxiv_2210_02216.RefinedBitopSpace`: refined bitopological spaces $(X, \tau_1, \tau_2)$
  with $\tau_1 \subseteq \tau_2$, together with `ro12Op` ($\mathsf{I}_1 \mathsf{C}_2$), `IsRO12`,
  idempotence `ro12Op_idem`, finite meet preservation `ro12Op_inter`, the dense nucleus
  `ro12Nucleus` on `TopologicalSpace.Opens` of $(X, \tau_1)$, and `RefinedBitopSpace.RO12`.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 2.1 (lines 160–164): `RefinedBitopSpace` (Definition 5.1.1 in Massas).
- Section 2.2 (lines 174–221): `IsDenseNucleus`, `NucleusFixed` (`HeytingAlgebra` and `Order.Frame`
  theorem, lines 200–215), `RefinedBitopSpace.ro12Op`, `RefinedBitopSpace.IsRO12`,
  `RefinedBitopSpace.ro12Nucleus`, `RefinedBitopSpace.ro12Nucleus_isDense`,
  `RefinedBitopSpace.RO12`.

## Formalization Notes

In Section 2.2 (lines 177–192), the definition of nucleus lists only
$j(a \land b) = j(a) \land j(b)$ and $a \le j(a)$ while asserting $j(j(a)) = j(a)$ follows;
this module uses Mathlib's `Nucleus` (which includes idempotence), and `Examples.lean` exhibits an
explicit counterexample on `Fin 3`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_02216

universe u

/-! ### Nuclei and fixed-point Heyting algebras / locales -/

section Nuclei

/-- A nucleus $j$ on a Heyting algebra is *dense* if $j(\bot) = \bot$. -/
def IsDenseNucleus {H : Type u} [HeytingAlgebra H] (j : Nucleus H) : Prop :=
  j ⊥ = ⊥

/-- Definitional expansion of `IsDenseNucleus`. -/
lemma isDenseNucleus_def {H : Type u} [HeytingAlgebra H] (j : Nucleus H) :
    IsDenseNucleus j = (j ⊥ = ⊥) := by rfl

@[simp, grind =]
lemma isDenseNucleus_iff {H : Type u} [HeytingAlgebra H] (j : Nucleus H) :
    IsDenseNucleus j ↔ j ⊥ = ⊥ := Iff.rfl

/-- On a locale (`Order.Frame`), `IsDenseNucleus j` coincides with `Nucleus.IsDense j`. -/
theorem isDenseNucleus_iff_nucleus_isDense {L : Type u} [Order.Frame L] (j : Nucleus L) :
    IsDenseNucleus j ↔ j.IsDense := by
  rw [isDenseNucleus_iff, Nucleus.isDense_iff]

/-- The fixed-point subalgebra $H_j = \{a \in H \mid a = j(a)\}$ of a nucleus $j$ on a Heyting
algebra $H$. -/
@[expose] def NucleusFixed {H : Type u} [HeytingAlgebra H] (j : Nucleus H) : Type u :=
  {a : H // a = j a}

namespace NucleusFixed

section Heyting

variable {H : Type u} [HeytingAlgebra H]

@[ext]
lemma ext {j : Nucleus H} {a b : NucleusFixed j} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Partial order on `NucleusFixed j` inherited from `H`. -/
instance instPartialOrder (j : Nucleus H) : PartialOrder (NucleusFixed j) :=
  Subtype.partialOrder _

@[simp, grind =]
lemma le_iff {j : Nucleus H} {a b : NucleusFixed j} : a ≤ b ↔ a.1 ≤ b.1 := Iff.rfl

/-- Applying the nucleus `j` to any element lands in `NucleusFixed j`. -/
def toFixed (j : Nucleus H) (a : H) : NucleusFixed j :=
  ⟨j a, (j.idempotent a).symm⟩

/-- Definitional expansion of `NucleusFixed.toFixed`. -/
lemma toFixed_def (j : Nucleus H) (a : H) : (toFixed j a).1 = j a := by rfl

@[simp, grind =]
lemma toFixed_val (j : Nucleus H) (a : H) : (toFixed j a).1 = j a := by rfl

/-- Fixed points of a nucleus on a Heyting algebra satisfy $j(a \Rightarrow b) = a \Rightarrow b$
whenever $b$ is fixed. -/
lemma j_himp_of_fixed (j : Nucleus H) (a : H) {b : H} (hb : b = j b) :
    j (a ⇨ b) = a ⇨ b := by
  apply le_antisymm
  · rw [le_himp_iff]
    calc j (a ⇨ b) ⊓ a
      _ ≤ j (a ⇨ b) ⊓ j a := inf_le_inf_left _ j.le_apply
      _ = j ((a ⇨ b) ⊓ a) := (j.map_inf).symm
      _ ≤ j b := j.monotone himp_inf_le
      _ = b := hb.symm
  · exact j.le_apply

/-- For a nucleus $j$ on a Heyting algebra $\mathbb{H}$, the fixed points $H_j = \{a \in H \mid
a = j(a)\}$ form a Heyting algebra with $\bot_j = j(\bot)$, $\top_j = \top$,
$a \land_j b = a \land b$, $a \lor_j b = j(a \lor b)$, and $a \to_j b = a \to b$. -/
instance instHeytingAlgebra (j : Nucleus H) : HeytingAlgebra (NucleusFixed j) where
  inf a b := ⟨a.1 ⊓ b.1, by rw [j.map_inf, ← a.2, ← b.2]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  sup a b := ⟨j (a.1 ⊔ b.1), (j.idempotent _).symm⟩
  le_sup_left a b := le_sup_left.trans j.le_apply
  le_sup_right a b := le_sup_right.trans j.le_apply
  sup_le a b c ha hb := by
    change j (a.1 ⊔ b.1) ≤ c.1
    rw [c.2]
    exact j.monotone (sup_le ha hb)
  top := ⟨⊤, (map_top j).symm⟩
  le_top _ := le_top
  bot := ⟨j ⊥, (j.idempotent ⊥).symm⟩
  bot_le a := by
    change j ⊥ ≤ a.1
    rw [a.2]
    exact j.monotone bot_le
  himp a b := ⟨a.1 ⇨ b.1, (j_himp_of_fixed j a.1 b.2).symm⟩
  le_himp_iff a b c := le_himp_iff
  compl a := ⟨a.1 ⇨ j ⊥, (j_himp_of_fixed j a.1 (j.idempotent ⊥).symm).symm⟩
  himp_bot _ := rfl

@[simp]
lemma bot_val (j : Nucleus H) : (⊥ : NucleusFixed j).1 = j ⊥ := by rfl

@[simp]
lemma top_val (j : Nucleus H) : (⊤ : NucleusFixed j).1 = ⊤ := by rfl

@[simp, grind =]
lemma inf_val (j : Nucleus H) (a b : NucleusFixed j) : (a ⊓ b).1 = a.1 ⊓ b.1 := by rfl

@[simp, grind =]
lemma sup_val (j : Nucleus H) (a b : NucleusFixed j) : (a ⊔ b).1 = j (a.1 ⊔ b.1) := by rfl

@[simp, grind =]
lemma himp_val (j : Nucleus H) (a b : NucleusFixed j) : (a ⇨ b).1 = a.1 ⇨ b.1 := by rfl

@[simp, grind =]
lemma compl_val (j : Nucleus H) (a : NucleusFixed j) : (aᶜ).1 = a.1 ⇨ j ⊥ := by rfl

end Heyting

section Locale

variable {L : Type u} [Order.Frame L]

/-- In a localic nuclear algebra, the infimum of any family of fixed points is fixed. -/
lemma j_sInf_fixed (j : Nucleus L) (S : Set (NucleusFixed j)) :
    j (sInf (Subtype.val '' S)) = sInf (Subtype.val '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    calc j (sInf (Subtype.val '' S))
      _ ≤ j a.1 := j.monotone (sInf_le ⟨a, ha, rfl⟩)
      _ = a.1 := a.2.symm
  · exact j.le_apply

/-- For a nucleus $j$ on a locale (`Order.Frame L`), the fixed points `NucleusFixed j` form a
locale (`Order.Frame (NucleusFixed j)`) with $\bigwedge_j Y = \bigwedge Y$ and
$\bigvee_j Y = j(\bigvee Y)$. -/
instance instCompleteLattice (j : Nucleus L) : CompleteLattice (NucleusFixed j) where
  __ := instHeytingAlgebra j
  sInf S := ⟨sInf (Subtype.val '' S), (j_sInf_fixed j S).symm⟩
  isGLB_sInf S := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact sInf_le ⟨a, ha, rfl⟩
    · intro b hb
      exact le_sInf (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)
  sSup S := ⟨j (sSup (Subtype.val '' S)), (j.idempotent _).symm⟩
  isLUB_sSup S := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact (le_sSup (Set.mem_image_of_mem Subtype.val ha)).trans j.le_apply
    · intro b hb
      change j (sSup (Subtype.val '' S)) ≤ b.1
      rw [b.2]
      refine j.monotone (sSup_le ?_)
      rintro _ ⟨a, ha, rfl⟩
      exact hb ha

/-- Localic frame structure on `NucleusFixed j`. -/
instance instFrame (j : Nucleus L) : Order.Frame (NucleusFixed j) where
  __ := instCompleteLattice j
  __ := instHeytingAlgebra j

@[simp, grind =]
lemma sInf_val (j : Nucleus L) (S : Set (NucleusFixed j)) :
    (sInf S).1 = sInf (Subtype.val '' S) := by rfl

@[simp, grind =]
lemma sSup_val (j : Nucleus L) (S : Set (NucleusFixed j)) :
    (sSup S).1 = j (sSup (Subtype.val '' S)) := by rfl

/-- Canonical order isomorphism identifying `NucleusFixed j` with Mathlib's `Set.range j`. -/
def orderIsoRange (j : Nucleus L) : NucleusFixed j ≃o Set.range j where
  toFun a := ⟨a.1, Nucleus.mem_range.mpr a.2.symm⟩
  invFun a := ⟨a.1, (Nucleus.mem_range.mp a.2).symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma orderIsoRange_apply_coe (j : Nucleus L) (a : NucleusFixed j) :
    ((orderIsoRange j a : Set.range j) : L) = a.1 := by rfl

@[simp, grind =]
lemma orderIsoRange_symm_apply_coe (j : Nucleus L) (a : Set.range j) :
    ((orderIsoRange j).symm a).1 = a.1 := by rfl

/-- Canonical order isomorphism identifying `NucleusFixed j` with Mathlib's `j.toSublocale`. -/
def orderIsoSublocale (j : Nucleus L) : NucleusFixed j ≃o j.toSublocale where
  toFun a := ⟨a.1, Nucleus.mem_toSublocale.mpr ⟨a.1, a.2.symm⟩⟩
  invFun a := ⟨a.1, by
    obtain ⟨y, hy⟩ := Nucleus.mem_toSublocale.mp a.2
    rw [← hy, j.idempotent]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma orderIsoSublocale_apply_coe (j : Nucleus L) (a : NucleusFixed j) :
    ((orderIsoSublocale j a : j.toSublocale) : L) = a.1 := by rfl

@[simp, grind =]
lemma orderIsoSublocale_symm_apply_coe (j : Nucleus L) (a : j.toSublocale) :
    ((orderIsoSublocale j).symm a).1 = (a : L) := by rfl

end Locale

end NucleusFixed

end Nuclei

/-! ### Refined bitopological spaces -/

section RefinedBitop

/-- A *refined bitopological space* is a triple $(X, \tau_1, \tau_2)$ where $\tau_1$ and $\tau_2$
are topologies on $X$ with $\tau_1 \subseteq \tau_2$ (every $\tau_1$-open set is $\tau_2$-open). -/
@[ext]
structure RefinedBitopSpace (X : Type u) where
  /-- Coarser topology $\tau_1$. -/
  top1 : TopologicalSpace X
  /-- Finer topology $\tau_2$. -/
  top2 : TopologicalSpace X
  /-- Refinement condition $\tau_1 \subseteq \tau_2$. -/
  isOpen2_of_isOpen1 : ∀ ⦃U : Set X⦄, top1.IsOpen U → top2.IsOpen U

namespace RefinedBitopSpace

variable {X : Type u}

/-- Interior operator $\mathsf{I}_1$ in $\tau_1$. -/
def int1 (T : RefinedBitopSpace X) (Y : Set X) : Set X :=
  @interior X T.top1 Y

/-- Closure operator $\mathsf{C}_2$ in $\tau_2$. -/
def cl2 (T : RefinedBitopSpace X) (Y : Set X) : Set X :=
  @closure X T.top2 Y

/-- Topological expansion of `RefinedBitopSpace.int1`. -/
lemma int1_eq (T : RefinedBitopSpace X) (Y : Set X) :
    T.int1 Y = @interior X T.top1 Y := by rfl

/-- Topological expansion of `RefinedBitopSpace.cl2`. -/
lemma cl2_eq (T : RefinedBitopSpace X) (Y : Set X) :
    T.cl2 Y = @closure X T.top2 Y := by rfl

/-- Combined operator $\mathsf{I}_1 \mathsf{C}_2$ on subsets of $X$. -/
def ro12Op (T : RefinedBitopSpace X) (Y : Set X) : Set X :=
  T.int1 (T.cl2 Y)

/-- Definitional expansion of `RefinedBitopSpace.ro12Op`. -/
lemma ro12Op_def (T : RefinedBitopSpace X) (Y : Set X) :
    T.ro12Op Y = T.int1 (T.cl2 Y) := by rfl

/-- Predicate characterizing refined regular open sets $\mathsf{RO}_{12}(X) =
\{Y \subseteq X \mid Y = \mathsf{I}_1 \mathsf{C}_2(Y)\}$. -/
def IsRO12 (T : RefinedBitopSpace X) (Y : Set X) : Prop :=
  Y = T.ro12Op Y

/-- Definitional expansion of `RefinedBitopSpace.IsRO12`. -/
lemma isRO12_def (T : RefinedBitopSpace X) (Y : Set X) :
    T.IsRO12 Y = (Y = T.ro12Op Y) := by rfl

@[simp, grind =]
lemma isRO12_iff (T : RefinedBitopSpace X) (Y : Set X) :
    T.IsRO12 Y ↔ Y = T.ro12Op Y := by rfl

/-- `ro12Op` is monotone with respect to subset inclusion. -/
lemma ro12Op_mono (T : RefinedBitopSpace X) : Monotone T.ro12Op := by
  intro A B hAB
  let _ := T.top1
  have hcl : T.cl2 A ⊆ T.cl2 B := @closure_mono X T.top2 A B hAB
  exact interior_mono hcl

/-- Every $\tau_1$-open set satisfies $U \subseteq \mathsf{I}_1 \mathsf{C}_2(U)$. -/
lemma subset_ro12Op_of_isOpen1 (T : RefinedBitopSpace X) {U : Set X} (hU : T.top1.IsOpen U) :
    U ⊆ T.ro12Op U := by
  let _ := T.top1
  exact interior_maximal (@subset_closure X T.top2 U) hU

/-- `ro12Op Y` is always $\tau_1$-open. -/
lemma isOpen1_ro12Op (T : RefinedBitopSpace X) (Y : Set X) : T.top1.IsOpen (T.ro12Op Y) :=
  @isOpen_interior X T.top1 (T.cl2 Y)

/-- Key topological inclusion: for any $\tau_1$-open set $U$ and arbitrary set $V$,
$U \cap \mathsf{C}_2(V) \subseteq \mathsf{C}_2(U \cap V)$. -/
lemma inter_cl2_subset_cl2_inter (T : RefinedBitopSpace X) {U V : Set X} (hU : T.top1.IsOpen U) :
    U ∩ T.cl2 V ⊆ T.cl2 (U ∩ V) := by
  let _ := T.top2
  have hU2 : IsOpen U := T.isOpen2_of_isOpen1 hU
  exact hU2.inter_closure

/-- `ro12Op` is idempotent on arbitrary subsets: $\mathsf{I}_1 \mathsf{C}_2(\mathsf{I}_1
\mathsf{C}_2(Y)) = \mathsf{I}_1 \mathsf{C}_2(Y)$. -/
theorem ro12Op_idem (T : RefinedBitopSpace X) (Y : Set X) :
    T.ro12Op (T.ro12Op Y) = T.ro12Op Y := by
  apply Set.Subset.antisymm
  · have h1 : T.ro12Op Y ⊆ T.cl2 Y := @interior_subset X T.top1 (T.cl2 Y)
    have h2 : T.cl2 (T.ro12Op Y) ⊆ T.cl2 Y :=
      (@closure_mono X T.top2 _ _ h1).trans (by rw [cl2, @closure_closure X T.top2])
    exact @interior_mono X T.top1 _ _ h2
  · exact T.subset_ro12Op_of_isOpen1 (T.isOpen1_ro12Op Y)

/-- `ro12Op` preserves binary intersections when the first set is $\tau_1$-open. -/
theorem ro12Op_inter (T : RefinedBitopSpace X) {U V : Set X} (hU : T.top1.IsOpen U) :
    T.ro12Op (U ∩ V) = T.ro12Op U ∩ T.ro12Op V := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter (T.ro12Op_mono Set.inter_subset_left)
      (T.ro12Op_mono Set.inter_subset_right)
  · have hopen : T.top1.IsOpen (T.ro12Op U ∩ T.ro12Op V) :=
      T.top1.isOpen_inter _ _ (T.isOpen1_ro12Op U) (T.isOpen1_ro12Op V)
    refine @interior_maximal X T.top1 _ _ ?_ hopen
    intro x ⟨hxU, hxV⟩
    have hxU' : x ∈ T.cl2 U := (@interior_subset X T.top1 (T.cl2 U)) hxU
    have hVopen : T.top1.IsOpen (T.ro12Op V) := T.isOpen1_ro12Op V
    have hstep1 : x ∈ T.cl2 (T.ro12Op V ∩ U) :=
      T.inter_cl2_subset_cl2_inter hVopen ⟨hxV, hxU'⟩
    have hsub : T.ro12Op V ∩ U ⊆ T.cl2 (U ∩ V) := by
      intro y ⟨hyV, hyU⟩
      have hyV' : y ∈ T.cl2 V := (@interior_subset X T.top1 (T.cl2 V)) hyV
      exact T.inter_cl2_subset_cl2_inter hU ⟨hyU, hyV'⟩
    have hstep2 : x ∈ T.cl2 (T.cl2 (U ∩ V)) := (@closure_mono X T.top2 _ _ hsub) hstep1
    rwa [cl2, cl2, @closure_closure X T.top2] at hstep2

/-- On the frame `TopologicalSpace.Opens` of $(X, \tau_1)$, the operator
$U \mapsto \mathsf{I}_1 \mathsf{C}_2(U)$ is a nucleus. -/
def ro12Nucleus (T : RefinedBitopSpace X) : Nucleus (@TopologicalSpace.Opens X T.top1) :=
  let _ := T.top1
  { toFun := fun U ↦ ⟨T.ro12Op U.1, T.isOpen1_ro12Op U.1⟩
    map_inf' := fun U V ↦ by
      apply TopologicalSpace.Opens.ext
      exact T.ro12Op_inter U.2
    idempotent' := fun U ↦ by
      change T.ro12Op (T.ro12Op U.1) ⊆ T.ro12Op U.1
      rw [T.ro12Op_idem]
    le_apply' := fun U ↦ T.subset_ro12Op_of_isOpen1 U.2 }

@[simp]
lemma ro12Nucleus_apply_coe (T : RefinedBitopSpace X)
    (U : @TopologicalSpace.Opens X T.top1) :
    let _ := T.top1
    ((T.ro12Nucleus U : TopologicalSpace.Opens X) : Set X) = T.ro12Op U.1 := by rfl

/-- The nucleus `ro12Nucleus` is dense (`Nucleus.IsDense`):
$\mathsf{I}_1 \mathsf{C}_2(\emptyset) = \emptyset$. -/
theorem ro12Nucleus_isDense (T : RefinedBitopSpace X) :
    let _ := T.top1
    T.ro12Nucleus.IsDense := by
  let _ := T.top1
  rw [Nucleus.isDense_iff]
  apply TopologicalSpace.Opens.ext
  change T.int1 (T.cl2 ∅) = ∅
  rw [cl2, @closure_empty X T.top2, int1, @interior_empty X T.top1]

/-- Refined regular open subsets of $(X, \tau_1, \tau_2)$ as a subtype of `Set X`. -/
@[expose] def RO12 (T : RefinedBitopSpace X) : Type u :=
  {Y : Set X // T.IsRO12 Y}

/-- Partial order on `T.RO12` inherited from `Set X`. -/
instance RO12.instPartialOrder (T : RefinedBitopSpace X) : PartialOrder T.RO12 :=
  Subtype.partialOrder _

/-- Order isomorphism between `T.RO12` and the fixed points `NucleusFixed T.ro12Nucleus` on
$\tau_1$-opens. -/
def ro12OrderIsoFixed (T : RefinedBitopSpace X) :
    let _ := T.top1
    T.RO12 ≃o NucleusFixed T.ro12Nucleus :=
  let _ := T.top1
  { toFun := fun Y ↦ ⟨⟨Y.1, Y.2.symm ▸ T.isOpen1_ro12Op Y.1⟩, by
      apply TopologicalSpace.Opens.ext
      exact Y.2⟩
    invFun := fun U ↦ ⟨U.1.1, by
      have h := congrArg SetLike.coe U.2
      exact h⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (TopologicalSpace.Opens.ext rfl)
    map_rel_iff' := Iff.rfl }

@[simp, grind =]
lemma ro12OrderIsoFixed_apply_coe (T : RefinedBitopSpace X) (Y : T.RO12) :
    ((T.ro12OrderIsoFixed Y).1 : Set X) = Y.1 := by rfl

@[simp, grind =]
lemma ro12OrderIsoFixed_symm_apply_coe (T : RefinedBitopSpace X)
    (U : let _ := T.top1; NucleusFixed T.ro12Nucleus) :
    (T.ro12OrderIsoFixed.symm U).1 = (U.1 : Set X) := by rfl

/-- Order isomorphism between `T.RO12` and Mathlib's sublocale `T.ro12Nucleus.toSublocale`. -/
def ro12OrderIsoSublocale (T : RefinedBitopSpace X) :
    let _ := T.top1
    T.RO12 ≃o T.ro12Nucleus.toSublocale :=
  let _ := T.top1
  T.ro12OrderIsoFixed.trans (NucleusFixed.orderIsoSublocale T.ro12Nucleus)

@[simp, grind =]
lemma ro12OrderIsoSublocale_apply_coe (T : RefinedBitopSpace X) (Y : T.RO12) :
    (((T.ro12OrderIsoSublocale Y : T.ro12Nucleus.toSublocale) :
      @TopologicalSpace.Opens X T.top1) : Set X) = Y.1 := by rfl

@[simp, grind =]
lemma ro12OrderIsoSublocale_symm_apply_coe (T : RefinedBitopSpace X)
    (U : let _ := T.top1; T.ro12Nucleus.toSublocale) :
    (T.ro12OrderIsoSublocale.symm U).1 = ((U : @TopologicalSpace.Opens X T.top1) : Set X) := by
  rfl

end RefinedBitopSpace

end RefinedBitop

end Papers.arxiv_2210_02216
