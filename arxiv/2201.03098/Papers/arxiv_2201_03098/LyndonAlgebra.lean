module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.LinearSpaceGeometry
public import PaperLib.Combinatorics.Configuration.MOLS

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand

/-!
# Dropped Affine Planes and Qualitative Representability of Lyndon Algebras (`arxiv-2201.03098`)

Formalizes the second half of Section 8 (`Algebras \mathfrak{E}_{n+1}^{\{1,3\}}`, Lyndon
algebras) of `arXiv:2201.03098`: the dropped-points construction on finite affine planes
(`thm:drop`) and the sharp finite classification of qualitative representability for Lyndon
algebras (`cor:notstrLyndon`) via `ZMod 3`, `GaloisField 2 2`, prime-order affine planes, and
Bertrand's postulate.

## Main declarations

- `Papers.arxiv_2201_03098.DroppedPoint`, `Papers.arxiv_2201_03098.DroppedLine`,
  `Papers.arxiv_2201_03098.droppedParallel`: point-line carrier and dropped parallelism on
  `P \ D`.
- `Papers.arxiv_2201_03098.linearSpace_dropped`,
  `Papers.arxiv_2201_03098.isParallelism_droppedParallel`,
  `Papers.arxiv_2201_03098.droppedParallelQuotientEquiv`,
  `Papers.arxiv_2201_03098.card_quotient_droppedParallel`,
  `Papers.arxiv_2201_03098.hasLS4_dropped`,
  `Papers.arxiv_2201_03098.hasLS5_dropped`,
  `Papers.arxiv_2201_03098.affineLyndonGeometry_dropped`,
  `Papers.arxiv_2201_03098.affineLyndonGeometry_order_dropped`: Theorem `thm:drop`.
- `Papers.arxiv_2201_03098.not_hasLS4_dropped_zmodThree_singleton`,
  `Papers.arxiv_2201_03098.not_hasLS4_dropped_zmodTwo_empty`: sharpness witnesses for `(LS4)`
  under the dropped-points construction.
- `Papers.arxiv_2201_03098.exists_affineLyndonGeometry_blocks_ge_four`,
  `Papers.arxiv_2201_03098.exists_affineLyndonGeometry_order_ge_three`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_lyndon_of_four_le`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_lyndon_iff`: Corollary `cor:notstrLyndon`
  and sharp classification `n = 1 ∨ 4 ≤ n` for `1 ≤ n`.
- `Papers.arxiv_2201_03098.isStrongColoring_parallelismColoring_of_affinePlane`,
  `Papers.arxiv_2201_03098.affinePlane_cliqueLine_of_isStrongColoring`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_lyndon_iff_affinePlane`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_lyndon_iff`: Lyndon's strong
  representability equivalence (`4 ≤ n`) with finite affine/projective planes of order `n - 1`.

## Source correspondence & errata

- `main.tex` L1374–1375, L1446–1564, L1718–1720
  (Lyndon's strong representability theorem, `thm:drop`, `cor:notstrLyndon`, Summary Table
  row `{1, 3}`).
- Erratum in `main.tex` L1446–1479 (`thm:drop`): for an affine plane of order `n = 3` and
  `|D| = 1`, every line in the new parallel class of the single dropped point contains only `2`
  remaining points, so `(LS4)` fails; the sharp condition requires `4 ≤ order P L ∨ D = ∅`
  alongside `3 ≤ order P L`. Also in the `(old, old, new)` case of `(LS5)` (L1503–1506), the
  chosen line through `d₃` must additionally avoid the directions of `L₁` and `L₂` (which
  remains possible since `n + 1 > k + 2` for `k ≤ n - 2`).
- Erratum in `main.tex` L1550–1564 (`cor:notstrLyndon`) and L1718–1720 (Summary Table):
  `ChromaticAlg (Fin 3) {1, 3}` is not qualitatively or strongly representable (despite the Fano
  plane of order `3 - 1 = 2`), while `ChromaticAlg (Fin 1) {1, 3}` is strongly representable
  (despite no projective plane of order `0`), so the qualitative threshold is `n = 1 ∨ 4 ≤ n`
  for `1 ≤ n` and Lyndon's projective-plane equivalence holds for `4 ≤ n`. Furthermore, order `4`
  (`5` blocks) is realized via `GaloisField 2 2` rather than prime-order `thm:drop`.
-/

namespace Papers.arxiv_2201_03098

public section

/-! ### Theorem `thm:drop`: Dropped affine planes -/

section DroppedAffinePlane

/-- Point carrier `P \ D` obtained by dropping a subset `D : Set P` from `P`. -/
abbrev DroppedPoint (P : Type*) (D : Set P) : Type _ := {p : P // p ∉ D}

/-- Line carrier for the dropped linear space on `P \ D`, wrapping ambient lines `L`. -/
@[ext]
structure DroppedLine {P : Type*} (L : Type*) (D : Set P) : Type _ where
  /-- Underlying line in the ambient configuration. -/
  val : L

/-- Canonical equivalence between `DroppedLine L D` and `L`. -/
@[expose] def droppedLineEquiv {P : Type*} (L : Type*) (D : Set P) :
    DroppedLine L D ≃ L where
  toFun := DroppedLine.val
  invFun := DroppedLine.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `DroppedLine L D` is finite whenever `L` is finite. -/
instance instFiniteDroppedLine {P : Type*} (L : Type*) (D : Set P) [Finite L] :
    Finite (DroppedLine L D) :=
  Finite.of_equiv L (droppedLineEquiv L D).symm

/-- `DroppedLine L D` is nonempty whenever `L` is nonempty. -/
instance instNonemptyDroppedLine {P : Type*} (L : Type*) (D : Set P) [Nonempty L] :
    Nonempty (DroppedLine L D) :=
  Nonempty.map DroppedLine.mk ‹Nonempty L›

/-- Point-line incidence on `(DroppedPoint P D, DroppedLine L D)` inherited from `(P, L)`. -/
instance instMembershipDroppedPointDroppedLine (P L : Type*) [Membership P L] (D : Set P) :
    Membership (DroppedPoint P D) (DroppedLine L D) :=
  ⟨fun l p ↦ p.1 ∈ l.val⟩

@[simp] lemma mem_droppedLine_iff {P L : Type*} [Membership P L] {D : Set P}
    {p : DroppedPoint P D} {l : DroppedLine L D} : p ∈ l ↔ p.1 ∈ l.val := Iff.rfl

/-- Parallelism relation on `DroppedLine L D`: two dropped lines are parallel iff either both
meet `D` in a unique point and that point coincides, or neither meets `D` in a unique point
and their underlying lines are parallel in `(P, L)`. -/
def droppedParallel (P : Type*) {L : Type*} [Membership P L] (D : Set P)
    (l₁ l₂ : DroppedLine L D) : Prop :=
  ((∃! d : P, d ∈ D ∧ d ∈ l₁.val) ∧ (∃! d : P, d ∈ D ∧ d ∈ l₂.val) ∧
    ∀ d : P, d ∈ D → (d ∈ l₁.val ↔ d ∈ l₂.val)) ∨
  (¬ (∃! d : P, d ∈ D ∧ d ∈ l₁.val) ∧ ¬ (∃! d : P, d ∈ D ∧ d ∈ l₂.val) ∧
    Configuration.Parallel P l₁.val l₂.val)

/-- Definitional unfolding of `droppedParallel`. -/
lemma droppedParallel_def (P : Type*) {L : Type*} [Membership P L] (D : Set P)
    (l₁ l₂ : DroppedLine L D) :
    droppedParallel P D l₁ l₂ =
      (((∃! d : P, d ∈ D ∧ d ∈ l₁.val) ∧ (∃! d : P, d ∈ D ∧ d ∈ l₂.val) ∧
        ∀ d : P, d ∈ D → (d ∈ l₁.val ↔ d ∈ l₂.val)) ∨
      (¬ (∃! d : P, d ∈ D ∧ d ∈ l₁.val) ∧ ¬ (∃! d : P, d ∈ D ∧ d ∈ l₂.val) ∧
        Configuration.Parallel P l₁.val l₂.val)) := by
  unfold droppedParallel; rfl

/-- Explicit characterization of `droppedParallel`. -/
lemma droppedParallel_iff {P L : Type*} [Membership P L] {D : Set P}
    {l₁ l₂ : DroppedLine L D} :
    droppedParallel P D l₁ l₂ ↔
      ((∃! d : P, d ∈ D ∧ d ∈ l₁.val) ∧ (∃! d : P, d ∈ D ∧ d ∈ l₂.val) ∧
        ∀ d : P, d ∈ D → (d ∈ l₁.val ↔ d ∈ l₂.val)) ∨
      (¬ (∃! d : P, d ∈ D ∧ d ∈ l₁.val) ∧ ¬ (∃! d : P, d ∈ D ∧ d ∈ l₂.val) ∧
        Configuration.Parallel P l₁.val l₂.val) := by
  unfold droppedParallel; rfl

/-- Dropping at most `order P L - 2` points from a finite affine plane yields a linear space
`(DroppedPoint P D, DroppedLine L D)`. -/
theorem linearSpace_dropped (P L : Type*) [Membership P L] [Configuration.AffinePlane P L]
    [Finite P] [Finite L] (D : Set P)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    LinearSpace (DroppedPoint P D) (DroppedLine L D) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ :=
    (Configuration.PartialLinear.eq_or_eq (P := P) (L := L)
      h₁₁ h₂₁ h₁₂ h₂₂).imp Subtype.ext DroppedLine.ext
  exists_line_mem {p₁ p₂} hne := by
    obtain ⟨l, hl, -⟩ :=
      Configuration.AffinePlane.existsUnique_line (P := P) (L := L) (Subtype.coe_ne_coe.mpr hne)
    exact ⟨⟨l⟩, hl.1, hl.2⟩
  exists_two_points_mem l := by
    classical
    cases nonempty_fintype P
    cases nonempty_fintype L
    let S : Finset P := Finset.univ.filter (· ∈ l.val)
    let Df : Finset P := Finset.univ.filter (· ∈ D)
    have hS : S.card = Configuration.AffinePlane.order P L := by
      have hpc := Configuration.AffinePlane.pointCount_eq (P := P) (L := L) l.val
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
      exact hpc
    have hDf : Df.card = Nat.card D := by
      change (Finset.univ.filter (· ∈ D)).card = Nat.card {p : P // p ∈ D}
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
    have hsdiff : S.card ≤ (S \ Df).card + Df.card := Finset.card_le_card_sdiff_add_card
    have hcard : 1 < (S \ Df).card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
    exact ⟨⟨p₁, fun h ↦ hp₁.2 ⟨Finset.mem_univ _, h⟩⟩,
      ⟨p₂, fun h ↦ hp₂.2 ⟨Finset.mem_univ _, h⟩⟩,
      fun h ↦ hp₁₂ (congrArg Subtype.val h), hp₁.1.2, hp₂.1.2⟩

/-- `droppedParallel P D` is a parallelism on `(DroppedPoint P D, DroppedLine L D)`. -/
theorem isParallelism_droppedParallel (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] (D : Set P) :
    IsParallelism (DroppedPoint P D) (DroppedLine L D) (droppedParallel P D) := by
  refine ⟨⟨fun l ↦ ?_, fun h ↦ ?_, fun h₁₂ h₂₃ ↦ ?_⟩, fun {l₁ l₂} hpar ↦ ?_⟩
  · by_cases hu : ∃! d : P, d ∈ D ∧ d ∈ l.val
    · exact Or.inl ⟨hu, hu, fun _ _ ↦ Iff.rfl⟩
    · exact Or.inr ⟨hu, hu, Configuration.Parallel.refl l.val⟩
  · rcases h with ⟨h₁, h₂, heq⟩ | ⟨h₁, h₂, hpar⟩
    · exact Or.inl ⟨h₂, h₁, fun d hd ↦ (heq d hd).symm⟩
    · exact Or.inr ⟨h₂, h₁, hpar.symm⟩
  · rcases h₁₂ with ⟨h₁, h₂, h₁₂'⟩ | ⟨nh₁, nh₂, hp₁₂⟩ <;>
      rcases h₂₃ with ⟨h₂', h₃, h₂₃'⟩ | ⟨nh₂', nh₃, hp₂₃⟩
    · exact Or.inl ⟨h₁, h₃, fun d hd ↦ (h₁₂' d hd).trans (h₂₃' d hd)⟩
    · exact False.elim (nh₂' h₂)
    · exact False.elim (nh₂ h₂')
    · exact Or.inr ⟨nh₁, nh₃, hp₁₂.trans hp₂₃⟩
  · rw [Configuration.parallel_iff]
    rcases hpar with ⟨⟨d, hd, _⟩, ⟨_, _, _⟩, heq⟩ | ⟨_, _, hpar⟩
    · by_cases hline : l₁ = l₂
      · exact Or.inl hline
      · refine Or.inr fun p ⟨hp₁, hp₂⟩ ↦ hline (DroppedLine.ext ?_)
        have hd₂ : d ∈ l₂.val := (heq d hd.1).mp hd.2
        have hne : p.1 ≠ d := fun h ↦ p.2 (h ▸ hd.1)
        exact Configuration.PartialLinear.eq_of_ne_point hne hp₁ hd.2 hp₂ hd₂
    · rcases hpar with heq | hdisj
      · exact Or.inl (DroppedLine.ext heq)
      · exact Or.inr fun p ⟨hp₁, hp₂⟩ ↦ hdisj p.1 ⟨hp₁, hp₂⟩

section CountingAndEquiv

private lemma finset_filter_card_eq_natCard {P : Type*} [Fintype P] (D : Set P)
    [DecidablePred (· ∈ D)] :
    (Finset.univ.filter (· ∈ D)).card = Nat.card D := by
  change (Finset.univ.filter (· ∈ D)).card = Nat.card {p : P // p ∈ D}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma exists_line_in_direction_disjoint {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L]
    (o : Configuration.Direction P L) (S : Finset P)
    (hS : S.card < Configuration.AffinePlane.order P L) :
    ∃ l : L, Configuration.directionOf P l = o ∧ ∀ p ∈ S, p ∉ l := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  let U : Finset L := Finset.univ.filter (fun l ↦ Configuration.directionOf P l = o)
  obtain ⟨m, rfl⟩ := Configuration.directionOf_surjective (P := P) o
  have hU : U.card = Configuration.AffinePlane.order P L := by
    have hpar := Configuration.AffinePlane.card_parallelClass_eq (P := P) m
    rw [Nat.card_eq_fintype_card] at hpar
    rw [← hpar]
    dsimp [U]
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun ⟨l, hl⟩ ↦ ⟨l, Configuration.directionOf_eq_iff.mp hl⟩,
        fun ⟨l, hl⟩ ↦ ⟨l, Configuration.directionOf_eq_iff.mpr hl⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  let Bad : Finset L :=
    S.image (fun p ↦ Configuration.parallelThrough p (Configuration.directionOf P m))
  have hBad : Bad.card < U.card := (Finset.card_image_le).trans_lt (hU ▸ hS)
  obtain ⟨l, hlU, hlBad⟩ : ∃ l ∈ U, l ∉ Bad := by
    by_contra hsub
    push Not at hsub
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hBad)
  rw [Finset.mem_filter] at hlU
  refine ⟨l, hlU.2, fun p hpS hpl ↦ hlBad ?_⟩
  exact Finset.mem_image.mpr
    ⟨p, hpS, (Configuration.eq_parallelThrough_iff.mpr ⟨hpl, hlU.2⟩).symm⟩

private lemma exists_line_through_avoiding {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L]
    (d : P) (O : Finset (Configuration.Direction P L)) (S : Finset P) (hd : d ∉ S)
    (hcard : O.card + S.card < Configuration.AffinePlane.order P L + 1) :
    ∃ l : L, d ∈ l ∧ Configuration.directionOf P l ∉ O ∧ ∀ p ∈ S, p ∉ l := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  let U : Finset L := Finset.univ.filter (fun l ↦ d ∈ l)
  have hU : U.card = Configuration.AffinePlane.order P L + 1 := by
    have hlc := Configuration.AffinePlane.lineCount_eq (P := P) (L := L) d
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hlc
    exact hlc
  let BadDir : Finset L := O.image (fun o ↦ Configuration.parallelThrough d o)
  let BadPt : Finset L := S.attach.image fun p ↦
    (Configuration.AffinePlane.existsUnique_line (L := L)
      (fun h : d = p.1 ↦ hd (h ▸ p.2))).choose
  let Bad : Finset L := BadDir ∪ BadPt
  have hBad : Bad.card < U.card := by
    have h1 : BadDir.card ≤ O.card := Finset.card_image_le
    have h2 : BadPt.card ≤ S.card := Finset.card_image_le.trans_eq S.card_attach
    have h3 : Bad.card ≤ BadDir.card + BadPt.card := Finset.card_union_le _ _
    omega
  obtain ⟨l, hlU, hlBad⟩ : ∃ l ∈ U, l ∉ Bad := by
    by_contra hsub
    push Not at hsub
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hBad)
  rw [Finset.mem_filter] at hlU
  refine ⟨l, hlU.2, fun hdir ↦ hlBad ?_, fun p hpS hpl ↦ hlBad ?_⟩
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr
        ⟨_, hdir, (Configuration.eq_parallelThrough_iff.mpr ⟨hlU.2, rfl⟩).symm⟩)
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨p, hpS⟩, Finset.mem_attach _ _, ?_⟩)
    exact ((Configuration.AffinePlane.existsUnique_line (L := L)
      (fun h : d = p ↦ hd (h ▸ hpS))).choose_spec.2 l ⟨hlU.2, hpl⟩).symm

private lemma exists_line_disjoint_drop {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2)
    (o : Configuration.Direction P L) :
    ∃ l : L, Configuration.directionOf P l = o ∧ ∀ d ∈ D, d ∉ l := by
  classical
  cases nonempty_fintype P
  let Df : Finset P := Finset.univ.filter (· ∈ D)
  have hDf : Df.card = Nat.card D := finset_filter_card_eq_natCard D
  have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  obtain ⟨l, hlo, hdisj⟩ := exists_line_in_direction_disjoint o Df (by omega)
  exact ⟨l, hlo, fun d hdD ↦ hdisj d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD⟩)⟩

private lemma exists_line_unique_drop {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) (d : D) :
    ∃ l : L, (∃! x : P, x ∈ D ∧ x ∈ l) ∧ d.1 ∈ l := by
  classical
  cases nonempty_fintype P
  let Df : Finset P := Finset.univ.filter (· ∈ D)
  have hDf : Df.card = Nat.card D := finset_filter_card_eq_natCard D
  have hd_mem : d.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩
  have hcard : (∅ : Finset (Configuration.Direction P L)).card + (Df.erase d.1).card <
      Configuration.AffinePlane.order P L + 1 := by
    have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
    have hpos : 0 < Df.card := Finset.card_pos.mpr ⟨d.1, hd_mem⟩
    rw [Finset.card_empty, Finset.card_erase_of_mem hd_mem, zero_add]
    omega
  obtain ⟨l, hdl, -, hdisj⟩ := exists_line_through_avoiding d.1 ∅ (Df.erase d.1)
    (Finset.notMem_erase _ _) hcard
  refine ⟨l, ⟨d.1, ⟨d.2, hdl⟩, fun x ⟨hxD, hxl⟩ ↦ ?_⟩, hdl⟩
  by_contra hne
  exact hdisj x (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩) hxl

/-- Canonical bijection between parallel classes of `droppedParallel P D` and
`Configuration.Direction P L ⊕ D` (old directions plus one new pencil per dropped point). -/
noncomputable def droppedParallelQuotientEquiv (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] (D : Set P)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    Quotient (parallelismSetoid (isParallelism_droppedParallel P L D)) ≃
      Configuration.Direction P L ⊕ D where
  toFun := by
    classical
    refine Quotient.lift
      (fun l : DroppedLine L D ↦
        if h : ∃! d : P, d ∈ D ∧ d ∈ l.val then
          Sum.inr ⟨h.choose, h.choose_spec.1.1⟩
        else
          Sum.inl (Configuration.directionOf P l.val))
      fun l₁ l₂ hpar ↦ ?_
    rcases hpar with ⟨h₁, h₂, heq⟩ | ⟨nh₁, nh₂, hpar⟩
    · simp only [dite_eq_left h₁, dite_eq_left h₂]
      congr 1; apply Subtype.ext
      exact h₂.choose_spec.2 h₁.choose
        ⟨h₁.choose_spec.1.1, (heq h₁.choose h₁.choose_spec.1.1).mp h₁.choose_spec.1.2⟩
    · simp only [dite_eq_right nh₁, dite_eq_right nh₂]
      exact congrArg Sum.inl (Configuration.directionOf_eq_iff.mpr hpar)
  invFun := fun
    | Sum.inl o => Quotient.mk _ ⟨(exists_line_disjoint_drop hk o).choose⟩
    | Sum.inr d => Quotient.mk _ ⟨(exists_line_unique_drop hk d).choose⟩
  left_inv q := by
    classical
    refine Quotient.inductionOn q fun l ↦ ?_
    dsimp only
    rw [Quotient.lift_mk]
    by_cases hu : ∃! d : P, d ∈ D ∧ d ∈ l.val
    · rw [dite_eq_left hu]
      refine Quotient.sound (Or.inl ⟨?_, hu, fun x hxD ↦ ?_⟩)
      · exact (exists_line_unique_drop hk ⟨hu.choose, hu.choose_spec.1.1⟩).choose_spec.1
      · have hx1 := (exists_line_unique_drop hk ⟨hu.choose, hu.choose_spec.1.1⟩).choose_spec.2
        have hspec :=
          (exists_line_unique_drop hk ⟨hu.choose, hu.choose_spec.1.1⟩).choose_spec.1
        constructor
        · intro hx
          have : x = hu.choose := by
            have := hspec.unique ⟨hxD, hx⟩ ⟨hu.choose_spec.1.1, hx1⟩
            exact this
          exact this ▸ hu.choose_spec.1.2
        · intro hx
          have : x = hu.choose := hu.choose_spec.2 x ⟨hxD, hx⟩
          exact this ▸ hx1
    · rw [dite_eq_right hu]
      refine Quotient.sound (Or.inr ⟨?_, hu, ?_⟩)
      · rintro ⟨d, ⟨hdD, hdl⟩, -⟩
        exact (exists_line_disjoint_drop hk (Configuration.directionOf P l.val)).choose_spec.2
          d hdD hdl
      · exact Configuration.directionOf_eq_iff.mp
          (exists_line_disjoint_drop hk (Configuration.directionOf P l.val)).choose_spec.1
  right_inv x := by
    classical
    rcases x with o | d
    · dsimp only
      have ho := (exists_line_disjoint_drop hk o).choose_spec
      have hnu : ¬ (∃! d : P, d ∈ D ∧
          d ∈ (exists_line_disjoint_drop hk o).choose) := by
        rintro ⟨d, ⟨hdD, hdl⟩, -⟩; exact ho.2 d hdD hdl
      change (if h : _ then _ else _) = Sum.inl o
      rw [dite_eq_right hnu, ho.1]
    · dsimp only
      have hd := (exists_line_unique_drop hk d).choose_spec
      change (if h : _ then _ else _) = Sum.inr d
      rw [dite_eq_left hd.1]
      congr 1; apply Subtype.ext
      exact (hd.1.choose_spec.2 d.1 ⟨d.2, hd.2⟩).symm

/-- Value of `droppedParallelQuotientEquiv` on a class whose line meets `D` uniquely. -/
lemma droppedParallelQuotientEquiv_mk_of_unique {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) {l : DroppedLine L D}
    {d : D} (hd : d.1 ∈ l.val) (huniq : ∀ x ∈ D, x ∈ l.val → x = d.1) :
    droppedParallelQuotientEquiv P L D hk (Quotient.mk _ l) = Sum.inr d := by
  classical
  have hu : ∃! x : P, x ∈ D ∧ x ∈ l.val := ⟨d.1, ⟨d.2, hd⟩, fun x hx ↦ huniq x hx.1 hx.2⟩
  change (if h : _ then _ else _) = Sum.inr d
  rw [dite_eq_left hu]
  congr 1; apply Subtype.ext
  exact (hu.choose_spec.2 d.1 ⟨d.2, hd⟩).symm

/-- Value of `droppedParallelQuotientEquiv` on a class whose line does not meet `D` uniquely. -/
lemma droppedParallelQuotientEquiv_mk_of_not_unique {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) {l : DroppedLine L D}
    (hnu : ¬ (∃! x : P, x ∈ D ∧ x ∈ l.val)) :
    droppedParallelQuotientEquiv P L D hk (Quotient.mk _ l) =
      Sum.inl (Configuration.directionOf P l.val) := by
  classical
  change (if h : _ then _ else _) = _
  rw [dite_eq_right hnu]

/-- Under `Nat.card D ≤ order P L - 2`, the dropped parallelism has
`Configuration.AffinePlane.order P L + Nat.card D + 1` parallel classes (`thm:drop`). -/
theorem card_quotient_droppedParallel (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] (D : Set P)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    Nat.card (Quotient (parallelismSetoid (isParallelism_droppedParallel P L D))) =
      Configuration.AffinePlane.order P L + Nat.card D + 1 := by
  rw [Nat.card_congr (droppedParallelQuotientEquiv P L D hk), Nat.card_sum,
    Configuration.AffinePlane.card_direction_eq]
  omega

end CountingAndEquiv

end DroppedAffinePlane

/-! ### Axioms `(LS4)` and `(LS5)` for dropped affine planes -/

section DroppedLS4LS5

private lemma exists_three_mem_finset {α : Type*} {s : Finset α} (hs : 3 ≤ s.card) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  classical
  have h1 : 0 < s.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h2
  have h3 : 0 < ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h3
  rw [Finset.mem_erase, Finset.mem_erase] at hc
  rw [Finset.mem_erase] at hb
  exact ⟨a, b, c, hb.1.symm, hc.2.1.symm, hc.1.symm, ha, hb.2, hc.2.2⟩

/-- Axiom `(LS4)` for `(DroppedPoint P D, DroppedLine L D, droppedParallel P D)`: holds when
`3 ≤ order P L`, `4 ≤ order P L ∨ D = ∅`, and `Nat.card D ≤ order P L - 2` (`thm:drop`). -/
theorem hasLS4_dropped (P L : Type*) [Membership P L] [Configuration.AffinePlane P L]
    [Finite P] [Finite L] (D : Set P)
    (hord₃ : 3 ≤ Configuration.AffinePlane.order P L)
    (hord₄ : 4 ≤ Configuration.AffinePlane.order P L ∨ D = ∅)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    HasLS4 (DroppedPoint P D) (DroppedLine L D) (droppedParallel P D) := by
  classical
  cases nonempty_fintype P
  rw [hasLS4_iff_quotient (isParallelism_droppedParallel P L D)]
  intro c
  obtain ⟨l, rfl⟩ := Quotient.exists_rep c
  by_cases hu : ∃! d : P, d ∈ D ∧ d ∈ l.val
  · obtain ⟨d, ⟨hdD, hdl⟩, hu_uniq⟩ := hu
    have h4 : 4 ≤ Configuration.AffinePlane.order P L :=
      hord₄.resolve_right fun hE ↦ by subst hE; exact hdD
    obtain ⟨l', ⟨x₀, hx₀, hx₀_uniq⟩, hdl'⟩ := exists_line_unique_drop hk ⟨d, hdD⟩
    have hpar : droppedParallel P D l ⟨l'⟩ := by
      refine Or.inl ⟨⟨d, ⟨hdD, hdl⟩, hu_uniq⟩, ⟨x₀, hx₀, hx₀_uniq⟩, fun x hxD ↦ ?_⟩
      constructor
      · intro hxl; exact (hu_uniq x ⟨hxD, hxl⟩) ▸ hdl'
      · intro hxl'
        have : x = d := (hx₀_uniq x ⟨hxD, hxl'⟩).trans (hx₀_uniq d ⟨hdD, hdl'⟩).symm
        exact this ▸ hdl
    let Pts : Finset P := (Finset.univ.filter (· ∈ l')).erase d
    have hPts_card : 3 ≤ Pts.card := by
      have hpc := Configuration.AffinePlane.pointCount_eq (P := P) (L := L) l'
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
      have hd_mem : d ∈ Finset.univ.filter (· ∈ l') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdl'⟩
      rw [Finset.card_erase_of_mem hd_mem, hpc]; omega
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := exists_three_mem_finset hPts_card
    have hnotD : ∀ p ∈ Pts, p ∉ D ∧ p ∈ l' := fun p hp ↦ by
      rw [Finset.mem_erase, Finset.mem_filter] at hp
      exact ⟨fun hpD' ↦ hp.1 ((hx₀_uniq p ⟨hpD', hp.2.2⟩).trans (hx₀_uniq d ⟨hdD, hdl'⟩).symm),
        hp.2.2⟩
    refine ⟨⟨l'⟩, Quotient.sound ((isParallelism_droppedParallel P L D).equiv.symm hpar),
      ⟨p₁, (hnotD p₁ hp₁).1⟩, ⟨p₂, (hnotD p₂ hp₂).1⟩, ⟨p₃, (hnotD p₃ hp₃).1⟩,
      Subtype.coe_ne_coe.mp h₁₂, Subtype.coe_ne_coe.mp h₁₃, Subtype.coe_ne_coe.mp h₂₃,
      (hnotD p₁ hp₁).2, (hnotD p₂ hp₂).2, (hnotD p₃ hp₃).2⟩
  · obtain ⟨l', hdir, hdisj⟩ := exists_line_disjoint_drop hk (Configuration.directionOf P l.val)
    have hnu' : ¬ (∃! d : P, d ∈ D ∧ d ∈ l') := fun ⟨d, ⟨hdD, hdl'⟩, _⟩ ↦ hdisj d hdD hdl'
    have hpar : droppedParallel P D l ⟨l'⟩ :=
      Or.inr ⟨hu, hnu', (Configuration.directionOf_eq_iff.mp hdir).symm⟩
    let Pts : Finset P := Finset.univ.filter (· ∈ l')
    have hPts_card : 3 ≤ Pts.card := by
      have hpc := Configuration.AffinePlane.pointCount_eq (P := P) (L := L) l'
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
      dsimp [Pts]; omega
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := exists_three_mem_finset hPts_card
    have hnotD : ∀ p ∈ Pts, p ∉ D ∧ p ∈ l' := fun p hp ↦
      ⟨fun hpD ↦ hdisj p hpD (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hp).2⟩
    refine ⟨⟨l'⟩, Quotient.sound ((isParallelism_droppedParallel P L D).equiv.symm hpar),
      ⟨p₁, (hnotD p₁ hp₁).1⟩, ⟨p₂, (hnotD p₂ hp₂).1⟩, ⟨p₃, (hnotD p₃ hp₃).1⟩,
      Subtype.coe_ne_coe.mp h₁₂, Subtype.coe_ne_coe.mp h₁₃, Subtype.coe_ne_coe.mp h₂₃,
      (hnotD p₁ hp₁).2, (hnotD p₂ hp₂).2, (hnotD p₃ hp₃).2⟩

private def DroppedMatches {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
    (D : Set P) (l : L) : Configuration.Direction P L ⊕ D → Prop
  | Sum.inl o => Configuration.directionOf P l = o ∧ ∀ d ∈ D, d ∉ l
  | Sum.inr d => d.1 ∈ l ∧ ∀ x ∈ D, x ∈ l → x = d.1

private lemma droppedMatches_quotient_eq {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) {l : L}
    {c : Configuration.Direction P L ⊕ D} (hm : DroppedMatches D l c) :
    droppedParallelQuotientEquiv P L D hk (Quotient.mk _ ⟨l⟩) = c := by
  cases c with
  | inl o =>
    rw [droppedParallelQuotientEquiv_mk_of_not_unique hk
      (fun ⟨d, ⟨hdD, hdl⟩, _⟩ ↦ hm.2 d hdD hdl), hm.1]
  | inr d =>
    exact droppedParallelQuotientEquiv_mk_of_unique hk hm.1 hm.2

private def DroppedLS5Target {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
    [Finite P] [Finite L] (D : Set P)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2)
    (c₁ c₂ c₃ : Configuration.Direction P L ⊕ D) : Prop :=
  ∃ (p₁ p₂ p₃ : DroppedPoint P D) (m₁₂ m₂₃ m₃₁ : DroppedLine L D),
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ (¬ ∃ m : DroppedLine L D, p₁ ∈ m ∧ p₂ ∈ m ∧ p₃ ∈ m) ∧
    p₁ ∈ m₁₂ ∧ p₂ ∈ m₁₂ ∧
      droppedParallelQuotientEquiv P L D hk (Quotient.mk _ m₁₂) = c₁ ∧
    p₂ ∈ m₂₃ ∧ p₃ ∈ m₂₃ ∧
      droppedParallelQuotientEquiv P L D hk (Quotient.mk _ m₂₃) = c₂ ∧
    p₃ ∈ m₃₁ ∧ p₁ ∈ m₃₁ ∧
      droppedParallelQuotientEquiv P L D hk (Quotient.mk _ m₃₁) = c₃

private lemma droppedLS5Target_swap23 {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    {hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2}
    {c₁ c₂ c₃ : Configuration.Direction P L ⊕ D}
    (h : DroppedLS5Target D hk c₁ c₂ c₃) : DroppedLS5Target D hk c₁ c₃ c₂ := by
  obtain ⟨p₁, p₂, p₃, m₁₂, m₂₃, m₃₁, h₁₂, h₁₃, h₂₃, hnc,
    h1a, h1b, hc1, h2a, h2b, hc2, h3a, h3b, hc3⟩ := h
  exact ⟨p₂, p₁, p₃, m₁₂, m₃₁, m₂₃, h₁₂.symm, h₂₃, h₁₃,
    fun ⟨m, hm2, hm1, hm3⟩ ↦ hnc ⟨m, hm1, hm2, hm3⟩,
    h1b, h1a, hc1, h3b, h3a, hc3, h2b, h2a, hc2⟩

private lemma droppedLS5Target_rot {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    {hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2}
    {c₁ c₂ c₃ : Configuration.Direction P L ⊕ D}
    (h : DroppedLS5Target D hk c₁ c₂ c₃) : DroppedLS5Target D hk c₂ c₃ c₁ := by
  obtain ⟨p₁, p₂, p₃, m₁₂, m₂₃, m₃₁, h₁₂, h₁₃, h₂₃, hnc,
    h1a, h1b, hc1, h2a, h2b, hc2, h3a, h3b, hc3⟩ := h
  exact ⟨p₂, p₃, p₁, m₂₃, m₃₁, m₁₂, h₂₃, h₁₂.symm, h₁₃.symm,
    fun ⟨m, hm2, hm3, hm1⟩ ↦ hnc ⟨m, hm1, hm2, hm3⟩,
    h2a, h2b, hc2, h3a, h3b, hc3, h1a, h1b, hc1⟩

private lemma dropped_triangle_of_lines {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    {hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2}
    {c₁ c₂ c₃ : Configuration.Direction P L ⊕ D} {L₁ L₂ L₃ : L}
    (hm₁ : DroppedMatches D L₁ c₁) (hm₂ : DroppedMatches D L₂ c₂)
    (hm₃ : DroppedMatches D L₃ c₃)
    (h₁₂ : ¬ Configuration.Parallel P L₁ L₂) (h₂₃ : ¬ Configuration.Parallel P L₂ L₃)
    (h₃₁ : ¬ Configuration.Parallel P L₃ L₁)
    (hnc : Configuration.AffinePlane.interPoint h₂₃ ∉ L₁)
    (hp₁D : Configuration.AffinePlane.interPoint h₃₁ ∉ D)
    (hp₂D : Configuration.AffinePlane.interPoint h₁₂ ∉ D)
    (hp₃D : Configuration.AffinePlane.interPoint h₂₃ ∉ D) :
    DroppedLS5Target D hk c₁ c₂ c₃ := by
  let p₁ : DroppedPoint P D := ⟨Configuration.AffinePlane.interPoint h₃₁, hp₁D⟩
  let p₂ : DroppedPoint P D := ⟨Configuration.AffinePlane.interPoint h₁₂, hp₂D⟩
  let p₃ : DroppedPoint P D := ⟨Configuration.AffinePlane.interPoint h₂₃, hp₃D⟩
  have hp₁L₃ : p₁.1 ∈ L₃ := Configuration.AffinePlane.interPoint_mem_left h₃₁
  have hp₁L₁ : p₁.1 ∈ L₁ := Configuration.AffinePlane.interPoint_mem_right h₃₁
  have hp₂L₁ : p₂.1 ∈ L₁ := Configuration.AffinePlane.interPoint_mem_left h₁₂
  have hp₂L₂ : p₂.1 ∈ L₂ := Configuration.AffinePlane.interPoint_mem_right h₁₂
  have hp₃L₂ : p₃.1 ∈ L₂ := Configuration.AffinePlane.interPoint_mem_left h₂₃
  have hp₃L₃ : p₃.1 ∈ L₃ := Configuration.AffinePlane.interPoint_mem_right h₂₃
  have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ by
    have hval : p₁.1 = p₂.1 := congrArg Subtype.val heq
    have hp₁L₂ : p₁.1 ∈ L₂ := hval ▸ hp₂L₂
    have heqp₃ : p₁.1 = p₃.1 :=
      (Configuration.AffinePlane.eq_interPoint_iff h₂₃).mpr ⟨hp₁L₂, hp₁L₃⟩
    rw [heqp₃] at hp₁L₁
    exact hnc hp₁L₁
  have hp₁₃ : p₁ ≠ p₃ := fun heq ↦ by
    have hval : p₁.1 = p₃.1 := congrArg Subtype.val heq
    rw [hval] at hp₁L₁
    exact hnc hp₁L₁
  have hp₂₃ : p₂ ≠ p₃ := fun heq ↦ by
    have hval : p₂.1 = p₃.1 := congrArg Subtype.val heq
    rw [hval] at hp₂L₁
    exact hnc hp₂L₁
  refine ⟨p₁, p₂, p₃, ⟨L₁⟩, ⟨L₂⟩, ⟨L₃⟩, hp₁₂, hp₁₃, hp₂₃, ?_,
    hp₁L₁, hp₂L₁, droppedMatches_quotient_eq hk hm₁,
    hp₂L₂, hp₃L₂, droppedMatches_quotient_eq hk hm₂,
    hp₃L₃, hp₁L₃, droppedMatches_quotient_eq hk hm₃⟩
  rintro ⟨m, hm1, hm2, hm3⟩
  have hmL₁ : m.val = L₁ := Configuration.PartialLinear.eq_of_ne_point
    (Subtype.coe_ne_coe.mpr hp₁₂) hm1 hm2 hp₁L₁ hp₂L₁
  exact hnc (hmL₁ ▸ hm3)

private lemma not_mem_D_of_unique_inter {P L : Type*} [Membership P L] {D : Set P}
    {L₁ L₂ : L} {d₁ d₂ : D} (hd : d₁ ≠ d₂)
    (h₁ : ∀ x ∈ D, x ∈ L₁ → x = d₁.1) (h₂ : ∀ x ∈ D, x ∈ L₂ → x = d₂.1)
    {x : P} (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂) : x ∉ D :=
  fun hxD ↦ hd (Subtype.ext ((h₁ x hxD hx₁).symm.trans (h₂ x hxD hx₂)))

private lemma droppedLS5_old_old_old {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2)
    {o₁ o₂ o₃ : Configuration.Direction P L} (h₁₂ : o₁ ≠ o₂) (h₁₃ : o₁ ≠ o₃) (h₂₃ : o₂ ≠ o₃) :
    DroppedLS5Target D hk (Sum.inl o₁) (Sum.inl o₂) (Sum.inl o₃) := by
  classical
  cases nonempty_fintype P
  let Df : Finset P := Finset.univ.filter (· ∈ D)
  have hDf : Df.card = Nat.card D := finset_filter_card_eq_natCard D
  have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  obtain ⟨L₁, hL₁o, hL₁D⟩ := exists_line_disjoint_drop hk o₁
  obtain ⟨L₂, hL₂o, hL₂D⟩ := exists_line_disjoint_drop hk o₂
  have hnp₁₂ : ¬ Configuration.Parallel P L₁ L₂ := fun h ↦
    h₁₂ (hL₁o.symm.trans ((Configuration.directionOf_eq_iff.mpr h).trans hL₂o))
  let p := Configuration.AffinePlane.interPoint hnp₁₂
  have hpD : p ∉ D := fun hpD ↦
    hL₁D p hpD (Configuration.AffinePlane.interPoint_mem_left hnp₁₂)
  have hcardS : (insert p Df).card < Configuration.AffinePlane.order P L := by
    have := Finset.card_insert_le p Df; omega
  obtain ⟨L₃, hL₃o, hL₃S⟩ := exists_line_in_direction_disjoint o₃ (insert p Df) hcardS
  have hL₃D : ∀ d ∈ D, d ∉ L₃ := fun d hdD ↦
    hL₃S d (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD⟩))
  have hnp₂₃ : ¬ Configuration.Parallel P L₂ L₃ := fun h ↦
    h₂₃ (hL₂o.symm.trans ((Configuration.directionOf_eq_iff.mpr h).trans hL₃o))
  have hnp₃₁ : ¬ Configuration.Parallel P L₃ L₁ := fun h ↦
    h₁₃.symm (hL₃o.symm.trans ((Configuration.directionOf_eq_iff.mpr h).trans hL₁o))
  have hnc : Configuration.AffinePlane.interPoint hnp₂₃ ∉ L₁ := fun hmem ↦ by
    have heq : Configuration.AffinePlane.interPoint hnp₂₃ = p :=
      (Configuration.AffinePlane.eq_interPoint_iff hnp₁₂).mpr
        ⟨hmem, Configuration.AffinePlane.interPoint_mem_left hnp₂₃⟩
    exact hL₃S p (Finset.mem_insert_self _ _)
      (heq ▸ Configuration.AffinePlane.interPoint_mem_right hnp₂₃)
  exact dropped_triangle_of_lines ⟨hL₁o, hL₁D⟩ ⟨hL₂o, hL₂D⟩ ⟨hL₃o, hL₃D⟩ hnp₁₂ hnp₂₃ hnp₃₁ hnc
    (fun hd ↦ hL₁D _ hd (Configuration.AffinePlane.interPoint_mem_right hnp₃₁))
    hpD
    (fun hd ↦ hL₃D _ hd (Configuration.AffinePlane.interPoint_mem_right hnp₂₃))

private lemma droppedLS5_old_old_new {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2)
    {o₁ o₂ : Configuration.Direction P L} (h₁₂ : o₁ ≠ o₂) (d₃ : D) :
    DroppedLS5Target D hk (Sum.inl o₁) (Sum.inl o₂) (Sum.inr d₃) := by
  classical
  cases nonempty_fintype P
  let Df : Finset P := Finset.univ.filter (· ∈ D)
  have hDf : Df.card = Nat.card D := finset_filter_card_eq_natCard D
  have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  obtain ⟨L₁, hL₁o, hL₁D⟩ := exists_line_disjoint_drop hk o₁
  obtain ⟨L₂, hL₂o, hL₂D⟩ := exists_line_disjoint_drop hk o₂
  have hnp₁₂ : ¬ Configuration.Parallel P L₁ L₂ := fun h ↦
    h₁₂ (hL₁o.symm.trans ((Configuration.directionOf_eq_iff.mpr h).trans hL₂o))
  let p := Configuration.AffinePlane.interPoint hnp₁₂
  have hpD : p ∉ D := fun hpD ↦
    hL₁D p hpD (Configuration.AffinePlane.interPoint_mem_left hnp₁₂)
  let O : Finset (Configuration.Direction P L) := {o₁, o₂}
  let S : Finset P := insert p (Df.erase d₃.1)
  have hd₃Df : d₃.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₃.2⟩
  have hd₃S : d₃.1 ∉ S := fun h ↦
    (Finset.mem_insert.mp h).elim (fun heq ↦ hpD (heq ▸ d₃.2)) (Finset.notMem_erase _ _)
  have hcard : O.card + S.card < Configuration.AffinePlane.order P L + 1 := by
    have hO : O.card ≤ 2 := Finset.card_le_two
    have hS : S.card ≤ (Df.erase d₃.1).card + 1 := Finset.card_insert_le _ _
    have hE : (Df.erase d₃.1).card = Df.card - 1 := Finset.card_erase_of_mem hd₃Df
    have hpos : 0 < Df.card := Finset.card_pos.mpr ⟨d₃.1, hd₃Df⟩
    omega
  obtain ⟨L₃, hd₃L₃, hL₃O, hL₃S⟩ := exists_line_through_avoiding d₃.1 O S hd₃S hcard
  have hL₃u : ∀ x ∈ D, x ∈ L₃ → x = d₃.1 := fun x hxD hxL₃ ↦ by
    by_contra hne
    exact hL₃S x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩)) hxL₃
  have hnp₂₃ : ¬ Configuration.Parallel P L₂ L₃ := fun h ↦
    hL₃O (by simp [O, (Configuration.directionOf_eq_iff.mpr h).symm.trans hL₂o])
  have hnp₃₁ : ¬ Configuration.Parallel P L₃ L₁ := fun h ↦
    hL₃O (by simp [O, (Configuration.directionOf_eq_iff.mpr h).trans hL₁o])
  have hnc : Configuration.AffinePlane.interPoint hnp₂₃ ∉ L₁ := fun hmem ↦ by
    have heq : Configuration.AffinePlane.interPoint hnp₂₃ = p :=
      (Configuration.AffinePlane.eq_interPoint_iff hnp₁₂).mpr
        ⟨hmem, Configuration.AffinePlane.interPoint_mem_left hnp₂₃⟩
    exact hL₃S p (Finset.mem_insert_self _ _)
      (heq ▸ Configuration.AffinePlane.interPoint_mem_right hnp₂₃)
  exact dropped_triangle_of_lines ⟨hL₁o, hL₁D⟩ ⟨hL₂o, hL₂D⟩ ⟨hd₃L₃, hL₃u⟩ hnp₁₂ hnp₂₃ hnp₃₁ hnc
    (fun hd ↦ hL₁D _ hd (Configuration.AffinePlane.interPoint_mem_right hnp₃₁))
    hpD
    (fun hd ↦ hL₂D _ hd (Configuration.AffinePlane.interPoint_mem_left hnp₂₃))

private lemma droppedLS5_old_new_new {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2)
    (o₁ : Configuration.Direction P L) {d₂ d₃ : D} (h₂₃ : d₂ ≠ d₃) :
    DroppedLS5Target D hk (Sum.inl o₁) (Sum.inr d₂) (Sum.inr d₃) := by
  classical
  cases nonempty_fintype P
  let Df : Finset P := Finset.univ.filter (· ∈ D)
  have hDf : Df.card = Nat.card D := finset_filter_card_eq_natCard D
  have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  have hd₂Df : d₂.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₂.2⟩
  have hd₃Df : d₃.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₃.2⟩
  have hDf2 : 2 ≤ Df.card :=
    Finset.one_lt_card.mpr ⟨d₂.1, hd₂Df, d₃.1, hd₃Df, Subtype.coe_ne_coe.mpr h₂₃⟩
  have hcard₂ : ({o₁} : Finset _).card + (Df.erase d₂.1).card <
      Configuration.AffinePlane.order P L + 1 := by
    rw [Finset.card_singleton, Finset.card_erase_of_mem hd₂Df]; omega
  obtain ⟨L₂, hd₂L₂, hL₂O, hL₂S⟩ :=
    exists_line_through_avoiding d₂.1 {o₁} (Df.erase d₂.1) (Finset.notMem_erase _ _) hcard₂
  let o₂ := Configuration.directionOf P L₂
  have ho₁₂ : o₁ ≠ o₂ := fun h ↦ hL₂O (Finset.mem_singleton.mpr h.symm)
  have hcard₃ : ({o₁, o₂} : Finset _).card + (Df.erase d₃.1).card <
      Configuration.AffinePlane.order P L + 1 := by
    have hO : ({o₁, o₂} : Finset _).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_erase_of_mem hd₃Df]; omega
  obtain ⟨L₃, hd₃L₃, hL₃O, hL₃S⟩ :=
    exists_line_through_avoiding d₃.1 {o₁, o₂} (Df.erase d₃.1) (Finset.notMem_erase _ _) hcard₃
  have hL₂u : ∀ x ∈ D, x ∈ L₂ → x = d₂.1 := fun x hxD hxL₂ ↦ by
    by_contra hne
    exact hL₂S x (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩) hxL₂
  have hL₃u : ∀ x ∈ D, x ∈ L₃ → x = d₃.1 := fun x hxD hxL₃ ↦ by
    by_contra hne
    exact hL₃S x (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩) hxL₃
  have hnp₂₃ : ¬ Configuration.Parallel P L₂ L₃ := fun h ↦
    hL₃O (by simp [(Configuration.directionOf_eq_iff.mpr h).symm, o₂])
  let r := Configuration.AffinePlane.interPoint hnp₂₃
  have hrD : r ∉ D := not_mem_D_of_unique_inter h₂₃ hL₂u hL₃u
    (Configuration.AffinePlane.interPoint_mem_left hnp₂₃)
    (Configuration.AffinePlane.interPoint_mem_right hnp₂₃)
  have hcard₁ : (insert r Df).card < Configuration.AffinePlane.order P L := by
    have := Finset.card_insert_le r Df; omega
  obtain ⟨L₁, hL₁o, hL₁S⟩ := exists_line_in_direction_disjoint o₁ (insert r Df) hcard₁
  have hL₁D : ∀ d ∈ D, d ∉ L₁ := fun d hdD ↦
    hL₁S d (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdD⟩))
  have hnp₁₂ : ¬ Configuration.Parallel P L₁ L₂ := fun h ↦
    ho₁₂ (hL₁o.symm.trans (Configuration.directionOf_eq_iff.mpr h))
  have hnp₃₁ : ¬ Configuration.Parallel P L₃ L₁ := fun h ↦
    hL₃O (by simp [(Configuration.directionOf_eq_iff.mpr h).trans hL₁o])
  exact dropped_triangle_of_lines ⟨hL₁o, hL₁D⟩ ⟨hd₂L₂, hL₂u⟩ ⟨hd₃L₃, hL₃u⟩ hnp₁₂ hnp₂₃ hnp₃₁
    (hL₁S r (Finset.mem_insert_self _ _))
    (fun hd ↦ hL₁D _ hd (Configuration.AffinePlane.interPoint_mem_right hnp₃₁))
    (fun hd ↦ hL₁D _ hd (Configuration.AffinePlane.interPoint_mem_left hnp₁₂))
    hrD

private lemma droppedLS5_new_new_new {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] {D : Set P}
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2)
    {d₁ d₂ d₃ : D} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) :
    DroppedLS5Target D hk (Sum.inr d₁) (Sum.inr d₂) (Sum.inr d₃) := by
  classical
  cases nonempty_fintype P
  let Df : Finset P := Finset.univ.filter (· ∈ D)
  have hDf : Df.card = Nat.card D := finset_filter_card_eq_natCard D
  have htwo := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  have hd₁Df : d₁.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₁.2⟩
  have hd₂Df : d₂.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₂.2⟩
  have hd₃Df : d₃.1 ∈ Df := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₃.2⟩
  have hDf2 : 2 ≤ Df.card :=
    Finset.one_lt_card.mpr ⟨d₂.1, hd₂Df, d₃.1, hd₃Df, Subtype.coe_ne_coe.mpr h₂₃⟩
  have hcard₂ : (∅ : Finset (Configuration.Direction P L)).card + (Df.erase d₂.1).card <
      Configuration.AffinePlane.order P L + 1 := by
    rw [Finset.card_empty, Finset.card_erase_of_mem hd₂Df]; omega
  obtain ⟨L₂, hd₂L₂, -, hL₂S⟩ :=
    exists_line_through_avoiding d₂.1 ∅ (Df.erase d₂.1) (Finset.notMem_erase _ _) hcard₂
  let o₂ := Configuration.directionOf P L₂
  have hcard₃ : ({o₂} : Finset _).card + (Df.erase d₃.1).card <
      Configuration.AffinePlane.order P L + 1 := by
    rw [Finset.card_singleton, Finset.card_erase_of_mem hd₃Df]; omega
  obtain ⟨L₃, hd₃L₃, hL₃O, hL₃S⟩ :=
    exists_line_through_avoiding d₃.1 {o₂} (Df.erase d₃.1) (Finset.notMem_erase _ _) hcard₃
  have hL₂u : ∀ x ∈ D, x ∈ L₂ → x = d₂.1 := fun x hxD hxL₂ ↦ by
    by_contra hne
    exact hL₂S x (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩) hxL₂
  have hL₃u : ∀ x ∈ D, x ∈ L₃ → x = d₃.1 := fun x hxD hxL₃ ↦ by
    by_contra hne
    exact hL₃S x (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩) hxL₃
  have hnp₂₃ : ¬ Configuration.Parallel P L₂ L₃ := fun h ↦
    hL₃O (Finset.mem_singleton.mpr (Configuration.directionOf_eq_iff.mpr h).symm)
  let r := Configuration.AffinePlane.interPoint hnp₂₃
  have hrD : r ∉ D := not_mem_D_of_unique_inter h₂₃ hL₂u hL₃u
    (Configuration.AffinePlane.interPoint_mem_left hnp₂₃)
    (Configuration.AffinePlane.interPoint_mem_right hnp₂₃)
  let O₁ : Finset (Configuration.Direction P L) := {o₂, Configuration.directionOf P L₃}
  let S₁ : Finset P := insert r (Df.erase d₁.1)
  have hd₁S₁ : d₁.1 ∉ S₁ := fun h ↦
    (Finset.mem_insert.mp h).elim (fun heq ↦ hrD (heq ▸ d₁.2)) (Finset.notMem_erase _ _)
  have hcard₁ : O₁.card + S₁.card < Configuration.AffinePlane.order P L + 1 := by
    have hO : O₁.card ≤ 2 := Finset.card_le_two
    have hS : S₁.card ≤ (Df.erase d₁.1).card + 1 := Finset.card_insert_le _ _
    rw [Finset.card_erase_of_mem hd₁Df] at hS
    omega
  obtain ⟨L₁, hd₁L₁, hL₁O, hL₁S⟩ := exists_line_through_avoiding d₁.1 O₁ S₁ hd₁S₁ hcard₁
  have hL₁u : ∀ x ∈ D, x ∈ L₁ → x = d₁.1 := fun x hxD hxL₁ ↦ by
    by_contra hne
    exact hL₁S x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩⟩)) hxL₁
  have hnp₁₂ : ¬ Configuration.Parallel P L₁ L₂ := fun h ↦
    hL₁O (by simp [O₁, o₂, Configuration.directionOf_eq_iff.mpr h])
  have hnp₃₁ : ¬ Configuration.Parallel P L₃ L₁ := fun h ↦
    hL₁O (by simp [O₁, (Configuration.directionOf_eq_iff.mpr h).symm])
  exact dropped_triangle_of_lines ⟨hd₁L₁, hL₁u⟩ ⟨hd₂L₂, hL₂u⟩ ⟨hd₃L₃, hL₃u⟩ hnp₁₂ hnp₂₃ hnp₃₁
    (hL₁S r (Finset.mem_insert_self _ _))
    (not_mem_D_of_unique_inter h₁₃.symm hL₃u hL₁u
      (Configuration.AffinePlane.interPoint_mem_left hnp₃₁)
      (Configuration.AffinePlane.interPoint_mem_right hnp₃₁))
    (not_mem_D_of_unique_inter h₁₂ hL₁u hL₂u
      (Configuration.AffinePlane.interPoint_mem_left hnp₁₂)
      (Configuration.AffinePlane.interPoint_mem_right hnp₁₂))
    hrD

/-- Axiom `(LS5)` for `(DroppedPoint P D, DroppedLine L D, droppedParallel P D)`: holds whenever
`Nat.card D ≤ order P L - 2` (`thm:drop`). -/
theorem hasLS5_dropped (P L : Type*) [Membership P L] [Configuration.AffinePlane P L]
    [Finite P] [Finite L] (D : Set P)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    HasLS5 (DroppedPoint P D) (DroppedLine L D) (droppedParallel P D) := by
  let _ : LinearSpace (DroppedPoint P D) (DroppedLine L D) := linearSpace_dropped P L D hk
  have hr := isParallelism_droppedParallel P L D
  let e := droppedParallelQuotientEquiv P L D hk
  rw [hasLS5_iff_quotient hr]
  intro c₁ c₂ c₃ hc₁₂ hc₁₃ hc₂₃
  have hq₁₂ : e c₁ ≠ e c₂ := e.injective.ne hc₁₂
  have hq₁₃ : e c₁ ≠ e c₃ := e.injective.ne hc₁₃
  have hq₂₃ : e c₂ ≠ e c₃ := e.injective.ne hc₂₃
  have htarget : DroppedLS5Target D hk (e c₁) (e c₂) (e c₃) := by
    generalize e c₁ = x₁ at hq₁₂ hq₁₃
    generalize e c₂ = x₂ at hq₁₂ hq₂₃
    generalize e c₃ = x₃ at hq₁₃ hq₂₃
    rcases x₁ with o₁ | d₁ <;> rcases x₂ with o₂ | d₂ <;> rcases x₃ with o₃ | d₃
    · exact droppedLS5_old_old_old hk
        (fun h ↦ hq₁₂ (congrArg Sum.inl h))
        (fun h ↦ hq₁₃ (congrArg Sum.inl h))
        (fun h ↦ hq₂₃ (congrArg Sum.inl h))
    · exact droppedLS5_old_old_new hk (fun h ↦ hq₁₂ (congrArg Sum.inl h)) d₃
    · exact droppedLS5Target_swap23
        (droppedLS5_old_old_new hk (fun h ↦ hq₁₃ (congrArg Sum.inl h)) d₂)
    · exact droppedLS5_old_new_new hk o₁ (fun h ↦ hq₂₃ (congrArg Sum.inr h))
    · exact droppedLS5Target_rot (droppedLS5Target_rot
        (droppedLS5_old_old_new hk (fun h ↦ hq₂₃ (congrArg Sum.inl h)) d₁))
    · exact droppedLS5Target_rot (droppedLS5Target_rot
        (droppedLS5_old_new_new hk o₂ (fun h ↦ hq₁₃ (congrArg Sum.inr h.symm))))
    · exact droppedLS5Target_rot
        (droppedLS5_old_new_new hk o₃ (fun h ↦ hq₁₂ (congrArg Sum.inr h)))
    · exact droppedLS5_new_new_new hk
        (fun h ↦ hq₁₂ (congrArg Sum.inr h))
        (fun h ↦ hq₁₃ (congrArg Sum.inr h))
        (fun h ↦ hq₂₃ (congrArg Sum.inr h))
  obtain ⟨p₁, p₂, p₃, m₁₂, m₂₃, m₃₁, hp₁₂, hp₁₃, hp₂₃, hnc,
    h1a, h1b, hc1, h2a, h2b, hc2, h3a, h3b, hc3⟩ := htarget
  refine ⟨p₁, p₂, p₃, hp₁₂, hp₂₃, hp₁₃.symm, hnc, ?_, ?_, ?_⟩
  · rw [← (LinearSpace.eq_joinLine_iff hp₁₂).mpr ⟨h1a, h1b⟩]; exact e.injective hc1
  · rw [← (LinearSpace.eq_joinLine_iff hp₂₃).mpr ⟨h2a, h2b⟩]; exact e.injective hc2
  · rw [← (LinearSpace.eq_joinLine_iff hp₁₃.symm).mpr ⟨h3a, h3b⟩]; exact e.injective hc3

/-- Theorem `thm:drop`: dropping `D` with `Nat.card D ≤ order P L - 2` from a finite affine
plane `(P, L)` satisfying `3 ≤ order P L` and `4 ≤ order P L ∨ D = ∅` yields an affine Lyndon
geometry `(DroppedPoint P D, DroppedLine L D, droppedParallel P D)`. -/
theorem affineLyndonGeometry_dropped (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] (D : Set P)
    (hord₃ : 3 ≤ Configuration.AffinePlane.order P L)
    (hord₄ : 4 ≤ Configuration.AffinePlane.order P L ∨ D = ∅)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    AffineLyndonGeometry (DroppedPoint P D) (DroppedLine L D) (droppedParallel P D) where
  toLinearSpace := linearSpace_dropped P L D hk
  isParallelism := isParallelism_droppedParallel P L D
  hasLS4 := hasLS4_dropped P L D hord₃ hord₄ hk
  hasLS5 := hasLS5_dropped P L D hk

/-- Under the hypotheses of `thm:drop`, the affine Lyndon geometry on `DroppedPoint P D` has
order `Configuration.AffinePlane.order P L + Nat.card D`. -/
theorem affineLyndonGeometry_order_dropped (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] (D : Set P)
    (hord₃ : 3 ≤ Configuration.AffinePlane.order P L)
    (hord₄ : 4 ≤ Configuration.AffinePlane.order P L ∨ D = ∅)
    (hk : Nat.card D ≤ Configuration.AffinePlane.order P L - 2) :
    let _ := affineLyndonGeometry_dropped P L D hord₃ hord₄ hk
    AffineLyndonGeometry.order (DroppedPoint P D) (DroppedLine L D) (droppedParallel P D) =
      Configuration.AffinePlane.order P L + Nat.card D := by
  intro _
  rw [AffineLyndonGeometry.order_eq _ _ _ (isParallelism_droppedParallel P L D),
    card_quotient_droppedParallel P L D hk]
  omega

end DroppedLS4LS5

/-! ### Sharpness witnesses for `(LS4)` on dropped affine planes -/

section DroppedSharpness

/-- Sharpness witness for `4 ≤ order P L ∨ D = ∅` in `thm:drop`: dropping one point from
`ZMod 3 × ZMod 3` leaves only `2` points on every line in the new parallel class, violating
`(LS4)`. -/
theorem not_hasLS4_dropped_zmodThree_singleton :
    ¬ HasLS4
      (DroppedPoint (ZMod 3 × ZMod 3) ({(0, 0)} : Set (ZMod 3 × ZMod 3)))
      (DroppedLine (Configuration.AffinePlaneLine (ZMod 3))
        ({(0, 0)} : Set (ZMod 3 × ZMod 3)))
      (droppedParallel (ZMod 3 × ZMod 3) ({(0, 0)} : Set (ZMod 3 × ZMod 3))) := by
  classical
  let P := ZMod 3 × ZMod 3
  let L := Configuration.AffinePlaneLine (ZMod 3)
  let D : Set P := {(0, 0)}
  intro hls4
  obtain ⟨l₀, ⟨hl₀a, _⟩, -⟩ :=
    Configuration.AffinePlane.existsUnique_line (P := P) (L := L) (p₁ := (0, 0)) (p₂ := (1, 0))
      (by decide)
  rw [hasLS4_iff_quotient (isParallelism_droppedParallel P L D)] at hls4
  obtain ⟨l', hq, p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := hls4 (Quotient.mk _ ⟨l₀⟩)
  have hpar : droppedParallel P D ⟨l₀⟩ l' :=
    (parallelismSetoid_quotient_eq_iff (isParallelism_droppedParallel P L D)).mp hq.symm
  have h0l' : ((0, 0) : P) ∈ l'.val := by
    have hu₀ : ∃! d : P, d ∈ D ∧ d ∈ l₀ :=
      ⟨(0, 0), ⟨rfl, hl₀a⟩, fun x hx ↦ hx.1⟩
    rcases hpar with ⟨_, _, heq⟩ | ⟨nhu, _, _⟩
    · exact (heq (0, 0) rfl).mp hl₀a
    · exact False.elim (nhu hu₀)
  let s : Finset P := {p₁.1, p₂.1, p₃.1, (0, 0)}
  have hs4 : s.card = 4 := by
    have h01 : p₁.1 ≠ (0, 0) := fun h ↦ p₁.2 (Set.mem_singleton_iff.mpr h)
    have h02 : p₂.1 ≠ (0, 0) := fun h ↦ p₂.2 (Set.mem_singleton_iff.mpr h)
    have h03 : p₃.1 ≠ (0, 0) := fun h ↦ p₃.2 (Set.mem_singleton_iff.mpr h)
    rw [Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h₁₂,
      Subtype.coe_ne_coe.mpr h₁₃, h01]),
      Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h₂₃, h02]),
      Finset.card_insert_of_notMem (by simp [h03]),
      Finset.card_singleton]
  have hle : s.card ≤ (Finset.univ.filter (· ∈ l'.val)).card := by
    refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact hp₁ | exact hp₂ | exact hp₃ | exact h0l'
  have hpc := Configuration.AffinePlane.pointCount_eq (P := P) (L := L) l'.val
  rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Configuration.affineOrder_coord_eq_card, Nat.card_zmod] at hpc
  have := hle.trans_eq hpc
  omega

/-- Sharpness witness for `3 ≤ order P L` in `thm:drop`: `(ZMod 2 × ZMod 2, AffinePlaneLine
(ZMod 2))` with `D = ∅` has order `2`, so every line has `2` points and `(LS4)` fails. -/
theorem not_hasLS4_dropped_zmodTwo_empty :
    ¬ HasLS4
      (DroppedPoint (ZMod 2 × ZMod 2) (∅ : Set (ZMod 2 × ZMod 2)))
      (DroppedLine (Configuration.AffinePlaneLine (ZMod 2))
        (∅ : Set (ZMod 2 × ZMod 2)))
      (droppedParallel (ZMod 2 × ZMod 2) (∅ : Set (ZMod 2 × ZMod 2))) := by
  classical
  let P := ZMod 2 × ZMod 2
  let L := Configuration.AffinePlaneLine (ZMod 2)
  let D : Set P := ∅
  intro hls4
  have _ : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  let l₀ := Classical.arbitrary L
  rw [hasLS4_iff_quotient (isParallelism_droppedParallel P L D)] at hls4
  obtain ⟨l', -, p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := hls4 (Quotient.mk _ ⟨l₀⟩)
  let s : Finset P := {p₁.1, p₂.1, p₃.1}
  have hs3 : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr h₁₂,
      Subtype.coe_ne_coe.mpr h₁₃]), Finset.card_insert_of_notMem (by simp [Subtype.coe_ne_coe.mpr
      h₂₃]), Finset.card_singleton]
  have hle : s.card ≤ (Finset.univ.filter (· ∈ l'.val)).card := by
    refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact hp₁ | exact hp₂ | exact hp₃
  have hpc := Configuration.AffinePlane.pointCount_eq (P := P) (L := L) l'.val
  rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Configuration.affineOrder_coord_zmodTwo] at hpc
  have := hle.trans_eq hpc
  omega

end DroppedSharpness

/-! ### Corollary `cor:notstrLyndon` and sharp finite classification -/

section SharpClassification

private lemma exists_droppedAffineLyndon_of_affinePlane.{v, w} (P : Type v) (L : Type w)
    [Membership P L]
    [Configuration.AffinePlane P L] [Finite P] [Finite L] (k : ℕ)
    (hord₃ : 3 ≤ Configuration.AffinePlane.order P L)
    (hord₄ : 4 ≤ Configuration.AffinePlane.order P L ∨ k = 0)
    (hk : k ≤ Configuration.AffinePlane.order P L - 2) :
    ∃ (G : Type v) (L' : Type w) (_ : Membership G L') (r : L' → L' → Prop)
      (_ : AffineLyndonGeometry G L' r),
      Nonempty G ∧ Finite (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
        (G := G) (L := L') (r := r)))) ∧
        Nat.card (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
          (G := G) (L := L') (r := r)))) = Configuration.AffinePlane.order P L + k + 1 := by
  classical
  cases nonempty_fintype P
  obtain ⟨D, hDcard, hD4⟩ : ∃ D : Set P, Nat.card D = k ∧
      (4 ≤ Configuration.AffinePlane.order P L ∨ D = ∅) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨∅, by simp, Or.inr rfl⟩
    · have h4 : 4 ≤ Configuration.AffinePlane.order P L := hord₄.resolve_right hk0
      have hP : k ≤ (Finset.univ : Finset P).card := by
        rw [Finset.card_univ, Configuration.AffinePlane.fintypeCard_points_eq P L]
        exact le_trans (show k ≤ Configuration.AffinePlane.order P L by omega)
          (by rw [sq]; exact Nat.le_mul_self _)
      obtain ⟨Df, -, hDf⟩ := Finset.exists_subset_card_eq hP
      refine ⟨(Df : Set P), ?_, Or.inl h4⟩
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hDf]
  have hk' : Nat.card D ≤ Configuration.AffinePlane.order P L - 2 := hDcard ▸ hk
  have hgeom := affineLyndonGeometry_dropped P L D hord₃ hD4 hk'
  have _ : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  have hG : Nonempty (DroppedPoint P D) := by
    let _ := hgeom.toLinearSpace
    obtain ⟨p, -, -, hp, -⟩ :=
      LinearSpace.exists_two_points_mem (G := DroppedPoint P D) (L := DroppedLine L D)
        ⟨Classical.arbitrary L⟩
    exact ⟨p⟩
  have hfin : Finite (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
      (G := DroppedPoint P D) (L := DroppedLine L D) (r := droppedParallel P D)))) :=
    Quotient.finite _
  refine ⟨DroppedPoint P D, DroppedLine L D, inferInstance, droppedParallel P D, hgeom,
    hG, hfin, ?_⟩
  exact (card_quotient_droppedParallel P L D hk').trans (by rw [hDcard])

/-- Corollary `cor:notstrLyndon` (geometric form): for every `c ≥ 4`, there exists a finite
affine Lyndon geometry with `c` parallel classes. -/
theorem exists_affineLyndonGeometry_blocks_ge_four (c : ℕ) (hc : 4 ≤ c) :
    ∃ (G L : Type) (_ : Membership G L) (r : L → L → Prop) (_ : AffineLyndonGeometry G L r),
      Nonempty G ∧ Finite (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
        (G := G) (L := L) (r := r)))) ∧
        Nat.card (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
          (G := G) (L := L) (r := r)))) = c := by
  by_cases hc4 : c = 4
  · subst hc4
    have _ : Finite (Configuration.AffinePlaneLine (ZMod 3)) :=
      Configuration.AffinePlane.finite_lines_of_finite_points (P := ZMod 3 × ZMod 3)
    have hord : Configuration.AffinePlane.order (ZMod 3 × ZMod 3)
        (Configuration.AffinePlaneLine (ZMod 3)) = 3 :=
      (Configuration.affineOrder_coord_eq_card (ZMod 3)).trans (Nat.card_zmod 3)
    obtain ⟨G, L, _, r, hgeom, hG, hfin, hcard⟩ := exists_droppedAffineLyndon_of_affinePlane
      (ZMod 3 × ZMod 3) (Configuration.AffinePlaneLine (ZMod 3)) 0
      (by omega) (Or.inr rfl) (by omega)
    exact ⟨G, L, inferInstance, r, hgeom, hG, hfin, hcard.trans (by omega)⟩
  by_cases hc5 : c = 5
  · subst hc5
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : Finite (Configuration.AffinePlaneLine (GaloisField 2 2)) :=
      Configuration.AffinePlane.finite_lines_of_finite_points
        (P := GaloisField 2 2 × GaloisField 2 2)
    have hcardGF : Nat.card (GaloisField 2 2) = 4 := by
      simpa using GaloisField.card 2 2 (by decide)
    have hord : Configuration.AffinePlane.order (GaloisField 2 2 × GaloisField 2 2)
        (Configuration.AffinePlaneLine (GaloisField 2 2)) = 4 :=
      (Configuration.affineOrder_coord_eq_card (GaloisField 2 2)).trans hcardGF
    obtain ⟨G, L, _, r, hgeom, hG, hfin, hcard⟩ := exists_droppedAffineLyndon_of_affinePlane
      (GaloisField 2 2 × GaloisField 2 2) (Configuration.AffinePlaneLine (GaloisField 2 2)) 0
      (by omega) (Or.inl (by omega)) (by omega)
    exact ⟨G, L, inferInstance, r, hgeom, hG, hfin, hcard.trans (by omega)⟩
  have hc6 : 6 ≤ c := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (c / 2) (by omega)
  have hp4 : 4 ≤ p := by omega
  have hp_lt_c : p < c := by
    by_contra hnot
    have hpeq : p = 2 * (c / 2) := by omega
    have hmod : p % 2 = 0 := by omega
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  obtain ⟨P, L, _, _, _, _, hord⟩ := Configuration.existsFiniteAffinePlane_of_prime hp
  obtain ⟨G, L', _, r, hgeom, hG, hfin, hcard⟩ := exists_droppedAffineLyndon_of_affinePlane
    P L (c - (p + 1)) (by omega) (Or.inl (by omega)) (by omega)
  exact ⟨G, L', inferInstance, r, hgeom, hG, hfin, hcard.trans (by omega)⟩

/-- For every order `m ≥ 3`, there exists a finite affine Lyndon geometry of order `m`. -/
theorem exists_affineLyndonGeometry_order_ge_three (m : ℕ) (hm : 3 ≤ m) :
    ∃ (G L : Type) (_ : Membership G L) (r : L → L → Prop) (_ : AffineLyndonGeometry G L r),
      Nonempty G ∧ Finite (Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
        (G := G) (L := L) (r := r)))) ∧ AffineLyndonGeometry.order G L r = m := by
  obtain ⟨G, L, _, r, hgeom, hG, hfin, hcard⟩ :=
    exists_affineLyndonGeometry_blocks_ge_four (m + 1) (by omega)
  refine ⟨G, L, inferInstance, r, hgeom, hG, hfin, ?_⟩
  rw [AffineLyndonGeometry.order_eq G L r (AffineLyndonGeometry.isParallelism (G := G) (L := L)
    (r := r)), hcard]
  omega

/-- Every Lyndon algebra `ChromaticAlg (Fin n) {1, 3}` with `n ≥ 4` is qualitatively
representable (`cor:notstrLyndon`, corrected sharp bound). -/
theorem isQualitativelyRepresentable_lyndon_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {1, 3}) := by
  obtain ⟨G, L, _, r, _, hG, hfin, hcard⟩ := exists_affineLyndonGeometry_blocks_ge_four n hn
  let Q := Quotient (parallelismSetoid (AffineLyndonGeometry.isParallelism
    (G := G) (L := L) (r := r)))
  cases nonempty_fintype Q
  have hfc : Fintype.card Q = n := Nat.card_eq_fintype_card.symm.trans hcard
  exact isQualitativelyRepresentable_of_affineLyndonGeometry G L r (Fintype.equivFinOfCardEq hfc)

/-- Sharp classification of qualitative representability for finite Lyndon algebras
`ChromaticAlg (Fin n) {1, 3}` (`1 ≤ n`): qualitatively representable iff `n = 1` or `4 ≤ n`.
-/
theorem isQualitativelyRepresentable_lyndon_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {1, 3}) ↔
      n = 1 ∨ 4 ≤ n := by
  constructor
  · intro hrep
    by_cases h1 : n = 1; · exact Or.inl h1
    by_cases h2 : n = 2
    · subst h2; exact False.elim (not_isQualitativelyRepresentable_lyndon_two hrep)
    by_cases h3 : n = 3
    · subst h3; exact False.elim (not_isQualitativelyRepresentable_lyndon_three hrep)
    exact Or.inr (by omega)
  · rintro (rfl | h4)
    · exact isQualitativelyRepresentable_lyndon_one
    · exact isQualitativelyRepresentable_lyndon_of_four_le h4

end SharpClassification

/-! ### Lyndon's strong representability theorem (`4 ≤ n`) -/

section LyndonStrongRepresentability

/-- Forward direction of Lyndon's theorem: any finite-direction affine plane `(P, L)` of order
`≥ 3` induces a strong `{1, 3}`-coloring via its parallel classes. -/
theorem isStrongColoring_parallelismColoring_of_affinePlane (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] [Finite (Configuration.Direction P L)]
    (hord : 3 ≤ Configuration.AffinePlane.order P L) {C : Type*}
    (e : Quotient (parallelismSetoid (isParallelism_parallel P L)) ≃ C) :
    IsStrongColoring ({1, 3} : Set ℕ) (parallelismColoring (isParallelism_parallel P L) e) := by
  classical
  let _ : Nonempty P := (Configuration.AffinePlane.nontrivial_points P L).to_nonempty
  let _ : AffineLyndonGeometry P L (Configuration.Parallel P) :=
    affineLyndonGeometry_of_affinePlane P L hord
  have hfeeble := (isFeebleColoring_iff _).mp
    (isFeebleColoring_parallelismColoring (isParallelism_parallel P L) e)
  rw [isStrongColoring_iff]
  refine ⟨hfeeble.1, hfeeble.2, fun a b d hmem x y hxy hget ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h3
  · obtain ⟨rfl, rfl⟩ := (ncard_triple_eq_one a b d).mp h1
    set l : L := LinearSpace.joinLine (G := P) (L := L) hxy
    have _ : Finite {p : P // p ∈ l} := Configuration.AffinePlane.instIsTactical.finite_pointsOn l
    cases nonempty_fintype {p : P // p ∈ l}
    have he : (3 : ℕ∞) ≤ ENat.card {p : P // p ∈ l} := by
      have hpc := Configuration.AffinePlane.pointCount_eq (P := P) (L := L) l
      rw [Configuration.pointCount, Nat.card_eq_fintype_card] at hpc
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast (show 3 ≤ Fintype.card {p : P // p ∈ l} by omega)
    obtain ⟨z, hzx, hzy⟩ := ENat.exists_ne_ne_of_three_le he
      ⟨x, LinearSpace.mem_joinLine_left hxy⟩ ⟨y, LinearSpace.mem_joinLine_right hxy⟩
    have hxz : x ≠ z.1 := fun h ↦ hzx (Subtype.ext h.symm)
    have hzy' : z.1 ≠ y := fun h ↦ hzy (Subtype.ext h)
    have hjoin₁ : LinearSpace.joinLine (G := P) (L := L) hxz = l :=
      ((LinearSpace.eq_joinLine_iff hxz).mpr ⟨LinearSpace.mem_joinLine_left hxy, z.2⟩).symm
    have hjoin₂ : LinearSpace.joinLine (G := P) (L := L) hzy' = l :=
      ((LinearSpace.eq_joinLine_iff hzy').mpr ⟨z.2, LinearSpace.mem_joinLine_right hxy⟩).symm
    refine ⟨z.1, hxz, hzy', ?_, ?_⟩ <;>
      · simp only [parallelismColoring_get] at hget ⊢
        first | rw [hjoin₁] | rw [hjoin₂]
        exact hget
  · obtain ⟨hab, had, hbd⟩ := (ncard_triple_eq_three a b d).mp h3
    obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep (e.symm a)
    obtain ⟨l₂, hl₂⟩ := Quotient.exists_rep (e.symm b)
    let d₁ := Configuration.directionOf P l₁
    let d₂ := Configuration.directionOf P l₂
    have hd₁₂ : d₁ ≠ d₂ := by
      intro hd
      have hpar : Configuration.Parallel P l₁ l₂ := Configuration.directionOf_eq_iff.mp hd
      have hq : e.symm a = e.symm b := by
        rw [← hl₁, ← hl₂]
        exact Quotient.sound hpar
      exact hab (e.symm.injective hq)
    let m₁ := Configuration.parallelThrough x d₁
    let m₂ := Configuration.parallelThrough y d₂
    have hnp : ¬ Configuration.Parallel P m₁ m₂ :=
      Configuration.not_parallel_parallelThrough_parallelThrough hd₁₂ x y
    let z := Configuration.AffinePlane.interPoint hnp
    have hxm₁ : x ∈ m₁ := Configuration.mem_parallelThrough x d₁
    have hzm₁ : z ∈ m₁ := Configuration.AffinePlane.interPoint_mem_left hnp
    have hym₂ : y ∈ m₂ := Configuration.mem_parallelThrough y d₂
    have hzm₂ : z ∈ m₂ := Configuration.AffinePlane.interPoint_mem_right hnp
    have hxz : x ≠ z := by
      intro h
      have hxm₂ : x ∈ m₂ := h ▸ hzm₂
      have hm₂_eq : m₂ = LinearSpace.joinLine (G := P) (L := L) hxy :=
        (LinearSpace.eq_joinLine_iff hxy).mpr ⟨hxm₂, hym₂⟩
      have hpar₂ : Configuration.Parallel P l₂ m₂ :=
        Configuration.directionOf_eq_iff.mp (Configuration.directionOf_parallelThrough y d₂).symm
      have hb_eq : b = d := by
        calc b = e (Quotient.mk (parallelismSetoid (isParallelism_parallel P L)) l₂) := by
                rw [hl₂, e.apply_symm_apply]
          _ = e (Quotient.mk (parallelismSetoid (isParallelism_parallel P L)) m₂) :=
                congrArg e (Quotient.sound hpar₂)
          _ = e (Quotient.mk (parallelismSetoid (isParallelism_parallel P L))
                (LinearSpace.joinLine hxy)) := by rw [hm₂_eq]
          _ = d := by simpa [parallelismColoring_get] using hget
      exact hbd hb_eq
    have hzy : z ≠ y := by
      intro h
      have hym₁ : y ∈ m₁ := h ▸ hzm₁
      have hm₁_eq : m₁ = LinearSpace.joinLine (G := P) (L := L) hxy :=
        (LinearSpace.eq_joinLine_iff hxy).mpr ⟨hxm₁, hym₁⟩
      have hpar₁ : Configuration.Parallel P l₁ m₁ :=
        Configuration.directionOf_eq_iff.mp (Configuration.directionOf_parallelThrough x d₁).symm
      have ha_eq : a = d := by
        calc a = e (Quotient.mk (parallelismSetoid (isParallelism_parallel P L)) l₁) := by
                rw [hl₁, e.apply_symm_apply]
          _ = e (Quotient.mk (parallelismSetoid (isParallelism_parallel P L)) m₁) :=
                congrArg e (Quotient.sound hpar₁)
          _ = e (Quotient.mk (parallelismSetoid (isParallelism_parallel P L))
                (LinearSpace.joinLine hxy)) := by rw [hm₁_eq]
          _ = d := by simpa [parallelismColoring_get] using hget
      exact had ha_eq
    have hj₁ : LinearSpace.joinLine (G := P) (L := L) hxz = m₁ :=
      ((LinearSpace.eq_joinLine_iff hxz).mpr ⟨hxm₁, hzm₁⟩).symm
    have hj₂ : LinearSpace.joinLine (G := P) (L := L) hzy = m₂ :=
      ((LinearSpace.eq_joinLine_iff hzy).mpr ⟨hzm₂, hym₂⟩).symm
    have hpar₁ : Configuration.Parallel P m₁ l₁ :=
      Configuration.directionOf_eq_iff.mp (Configuration.directionOf_parallelThrough x d₁)
    have hpar₂ : Configuration.Parallel P m₂ l₂ :=
      Configuration.directionOf_eq_iff.mp (Configuration.directionOf_parallelThrough y d₂)
    refine ⟨z, hxz, hzy, ?_, ?_⟩
    · simp only [parallelismColoring_get, hj₁]
      exact (congrArg e (Quotient.sound hpar₁)).trans (by rw [hl₁, e.apply_symm_apply])
    · simp only [parallelismColoring_get, hj₂]
      exact (congrArg e (Quotient.sound hpar₂)).trans (by rw [hl₂, e.apply_symm_apply])

/-- Algebraic forward direction of Lyndon's theorem: a finite affine plane of order `n - 1`
(`4 ≤ n`) yields a strong representation of `ChromaticAlg (Fin n) {1, 3}`. -/
theorem isStronglyRepresentable_lyndon_of_affinePlane {n : ℕ} (hn : 4 ≤ n)
    (haff : Configuration.ExistsFiniteAffinePlane (n - 1)) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {1, 3}) := by
  classical
  obtain ⟨P, L, _, _, _, _, hord⟩ := haff
  have hord3 : 3 ≤ Configuration.AffinePlane.order P L := by omega
  let Q := Quotient (parallelismSetoid (isParallelism_parallel P L))
  let _ : Finite Q := Finite.of_equiv _ (parallelismQuotientEquivDirection P L).symm
  cases nonempty_fintype Q
  have hcard : Fintype.card Q = n := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (parallelismQuotientEquivDirection P L),
      Configuration.AffinePlane.card_direction_eq, hord]
    omega
  exact isStronglyRepresentable_of_coloring
    (isStrongColoring_parallelismColoring_of_affinePlane P L hord3 (Fintype.equivFinOfCardEq hcard))

private lemma cliqueLine_parallel_exists {V C : Type*}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsStrongColoring ({1, 3} : Set ℕ) c)
    (h3 : ∃ a b d : C, a ≠ b ∧ a ≠ d ∧ b ≠ d)
    (l : CliqueLine c) (p : V) (hpl : p ∉ l) :
    ∃ m : CliqueLine c, p ∈ m ∧ m.color = l.color ∧ ∀ q : V, ¬ (q ∈ m ∧ q ∈ l) := by
  have hc_f : IsFeebleColoring ({1, 3} : Set ℕ) c :=
    (isFeebleColoring_iff c).mpr ⟨((isStrongColoring_iff c).mp hc).1,
      ((isStrongColoring_iff c).mp hc).2.1⟩
  let _ : LinearSpace V (CliqueLine c) := linearSpace_cliqueLine hc_f
  obtain ⟨x₁, _, _, hx₁, -⟩ := l.exists_two_points_mem
  have hpx₁ : p ≠ x₁ := fun h ↦ hpl (h ▸ hx₁)
  set u := c.get p x₁ hpx₁
  have hud : u ≠ l.color := by
    intro hu
    apply hpl
    rw [mem_cliqueLine_iff, l.points_eq_of_mem hc_f hx₁]
    refine Or.inr ⟨hpx₁.symm, ?_⟩
    rw [SimpleGraph.EdgeLabeling.get_comm]
    exact hu
  obtain ⟨c₁, c₂, c₃, h₁₂, h₁₃, h₂₃⟩ := h3
  have hb : ∃ b : C, b ≠ l.color ∧ b ≠ u := by
    by_cases h1 : c₁ ≠ l.color ∧ c₁ ≠ u; · exact ⟨c₁, h1⟩
    by_cases h2 : c₂ ≠ l.color ∧ c₂ ≠ u; · exact ⟨c₂, h2⟩
    refine ⟨c₃, fun h3d ↦ ?_, fun h3u ↦ ?_⟩
    · simp only [not_and_or, not_ne_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | exact h₁₂ rfl | exact h₁₃ h3d.symm | exact h₂₃ h3d.symm
    · simp only [not_and_or, not_ne_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | exact h₁₂ rfl | exact h₁₃ h3u.symm | exact h₂₃ h3u.symm
  obtain ⟨b, hbd, hbu⟩ := hb
  have hmem3 : ({l.color, b, u} : Set C).ncard ∈ ({1, 3} : Set ℕ) := by
    rw [(ncard_triple_eq_three l.color b u).mpr ⟨hbd.symm, hud.symm, hbu⟩]; simp
  obtain ⟨q, hpq, hqx₁, hcpq, _⟩ := ((isStrongColoring_iff c).mp hc).2.2 l.color b u hmem3
    p x₁ hpx₁ rfl
  let m := LinearSpace.joinLine (G := V) (L := CliqueLine c) hpq
  have hpm : p ∈ m := LinearSpace.mem_joinLine_left hpq
  have hqm : q ∈ m := LinearSpace.mem_joinLine_right hpq
  have hmcol : m.color = l.color :=
    (m.get_eq_color_of_mem hc_f hpq hpm hqm).symm.trans hcpq
  have hdisj : ∀ z : V, ¬ (z ∈ m ∧ z ∈ l) := by
    have hpar := (isParallelism_cliqueParallel hc_f).parallel_of_rel (cliqueParallel_iff.mpr hmcol)
    rw [Configuration.parallel_iff] at hpar
    rcases hpar with hml | hdisj
    · exact False.elim (hpl (hml ▸ hpm))
    · exact hdisj
  exact ⟨m, hpm, hmcol, hdisj⟩

/-- Converse of Lyndon's theorem: every strong `{1, 3}`-coloring with at least `3` colors yields
a combinatorial affine plane on `(V, CliqueLine c)`. -/
theorem affinePlane_cliqueLine_of_isStrongColoring {V C : Type*}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsStrongColoring ({1, 3} : Set ℕ) c)
    (h3 : ∃ a b d : C, a ≠ b ∧ a ≠ d ∧ b ≠ d) :
    Configuration.AffinePlane V (CliqueLine c) := by
  have hc_f : IsFeebleColoring ({1, 3} : Set ℕ) c :=
    (isFeebleColoring_iff c).mpr ⟨((isStrongColoring_iff c).mp hc).1,
      ((isStrongColoring_iff c).mp hc).2.1⟩
  let _ : LinearSpace V (CliqueLine c) := linearSpace_cliqueLine hc_f
  have hjoin : ∀ {p₁ p₂ : V}, p₁ ≠ p₂ → ∃! l : CliqueLine c, p₁ ∈ l ∧ p₂ ∈ l :=
    fun {_ _} hne ↦ LinearSpace.existsUnique_line hne
  have hnc : ∃ p₁ p₂ p₃ : V, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      ¬ ∃ l : CliqueLine c, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := by
    obtain ⟨a, b, d, hab, had, hbd⟩ := h3
    obtain ⟨p₁, p₂, h₁₂, hc₁₂⟩ := ((isSurjectiveColoring_iff c).mp ((isStrongColoring_iff c).mp
      hc).1).2 d
    have hmem3 : ({a, b, d} : Set C).ncard ∈ ({1, 3} : Set ℕ) := by
      rw [(ncard_triple_eq_three a b d).mpr ⟨hab, had, hbd⟩]; simp
    obtain ⟨p₃, h₁₃, h₃₂, hc₁₃, _⟩ := ((isStrongColoring_iff c).mp hc).2.2 a b d hmem3
      p₁ p₂ h₁₂ hc₁₂
    refine ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₃₂.symm, ?_⟩
    rintro ⟨l, hl₁, hl₂, hl₃⟩
    have hd_eq : d = l.color := hc₁₂.symm.trans (l.get_eq_color_of_mem hc_f h₁₂ hl₁ hl₂)
    have ha_eq : a = l.color := hc₁₃.symm.trans (l.get_eq_color_of_mem hc_f h₁₃ hl₁ hl₃)
    exact had (ha_eq.trans hd_eq.symm)
  have hpar : ∀ (l : CliqueLine c) (p : V), p ∉ l →
      ∃! m : CliqueLine c, p ∈ m ∧ ∀ q : V, ¬ (q ∈ m ∧ q ∈ l) := by
    intro l p hpl
    obtain ⟨m, hpm, hmcol, hdisj⟩ := cliqueLine_parallel_exists hc h3 l p hpl
    refine ⟨m, ⟨hpm, hdisj⟩, fun m' ⟨hpm', hdisj'⟩ ↦ ?_⟩
    obtain ⟨x₁, _, _, hx₁, -⟩ := l.exists_two_points_mem
    have hpx₁ : p ≠ x₁ := fun h ↦ hpl (h ▸ hx₁)
    set u := c.get p x₁ hpx₁
    have hud : u ≠ l.color := by
      intro hu
      apply hpl
      rw [mem_cliqueLine_iff, l.points_eq_of_mem hc_f hx₁]
      exact Or.inr ⟨hpx₁.symm, (SimpleGraph.EdgeLabeling.get_comm _ _ _).trans hu⟩
    have hua' : u ≠ m'.color := by
      intro hu
      apply hdisj' x₁
      refine ⟨?_, hx₁⟩
      rw [mem_cliqueLine_iff, m'.points_eq_of_mem hc_f hpm']
      exact Or.inr ⟨hpx₁, hu⟩
    have hcol_eq : m'.color = l.color := by
      by_contra hne
      have hmem3 : ({m'.color, l.color, u} : Set C).ncard ∈ ({1, 3} : Set ℕ) := by
        rw [(ncard_triple_eq_three m'.color l.color u).mpr ⟨hne, hua'.symm, hud.symm⟩]; simp
      obtain ⟨z, hpz, hzx₁, hcpz, hczx₁⟩ := ((isStrongColoring_iff c).mp hc).2.2
        m'.color l.color u hmem3 p x₁ hpx₁ rfl
      apply hdisj' z
      constructor
      · rw [mem_cliqueLine_iff, m'.points_eq_of_mem hc_f hpm']
        exact Or.inr ⟨hpz, hcpz⟩
      · rw [mem_cliqueLine_iff, l.points_eq_of_mem hc_f hx₁]
        exact Or.inr ⟨hzx₁.symm, (SimpleGraph.EdgeLabeling.get_comm _ _ _).trans hczx₁⟩
    exact (isParallelism_cliqueParallel hc_f).eq_of_mem
      (cliqueParallel_iff.mpr (hcol_eq.trans hmcol.symm)) hpm' hpm
  exact Configuration.AffinePlane.of_playfair hjoin hpar hnc

/-- Every strong `{1, 3}`-coloring with `n ≥ 4` proper colors yields a finite affine plane of
order `n - 1`. -/
theorem existsFiniteAffinePlane_of_isStrongColoring_lyndon {n : ℕ} (hn : 4 ≤ n)
    {V : Type*} {c : SimpleGraph.TopEdgeLabeling V (Fin n)}
    (hc : IsStrongColoring ({1, 3} : Set ℕ) c) :
    Configuration.ExistsFiniteAffinePlane (n - 1) := by
  have h3 : ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  let _ : Configuration.AffinePlane V (CliqueLine c) :=
    affinePlane_cliqueLine_of_isStrongColoring hc h3
  have hc_f : IsFeebleColoring ({1, 3} : Set ℕ) c :=
    (isFeebleColoring_iff c).mpr ⟨((isStrongColoring_iff c).mp hc).1,
      ((isStrongColoring_iff c).mp hc).2.1⟩
  let hr := isParallelism_cliqueParallel hc_f
  have hpar_iff : ∀ l₁ l₂ : CliqueLine c, Configuration.Parallel V l₁ l₂ ↔ l₁.color = l₂.color := by
    intro l₁ l₂
    constructor
    · intro hpar
      obtain ⟨p, _, _, hp₁, -⟩ := l₁.exists_two_points_mem
      by_cases hp₂ : p ∈ l₂
      · exact congrArg CliqueLine.color (hpar.eq_of_mem hp₁ hp₂)
      · obtain ⟨m, hpm, hmcol, hdisj⟩ := cliqueLine_parallel_exists hc h3 l₂ p hp₂
        have hm_par : Configuration.Parallel V l₂ m :=
          Or.inr fun q ⟨hq₂, hqm⟩ ↦ hdisj q ⟨hqm, hq₂⟩
        have huniq := (Configuration.AffinePlane.existsUnique_parallel p l₂).unique
          ⟨hp₁, hpar.symm⟩ ⟨hpm, hm_par⟩
        exact (congrArg CliqueLine.color huniq).trans hmcol
    · intro hcol
      exact hr.parallel_of_rel (cliqueParallel_iff.mpr hcol)
  let eDir0 : Configuration.Direction V (CliqueLine c) ≃ Quotient (parallelismSetoid hr) :=
    { toFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦
        Quotient.sound (cliqueParallel_iff.mpr ((hpar_iff _ _).mp h))
      invFun := Quotient.lift (Quotient.mk _) fun _ _ h ↦
        Quotient.sound ((hpar_iff _ _).mpr (cliqueParallel_iff.mp h))
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  let eDir : Configuration.Direction V (CliqueLine c) ≃ Fin n :=
    eDir0.trans (cliqueQuotientEquiv hc_f)
  have _ : Finite (Configuration.Direction V (CliqueLine c)) := Finite.of_equiv _ eDir.symm
  have hcardDir : Nat.card (Configuration.Direction V (CliqueLine c)) = n :=
    (Nat.card_congr eDir).trans (Nat.card_fin n)
  obtain ⟨l₀⟩ : Nonempty (CliqueLine c) :=
    (Configuration.AffinePlane.nontrivial_lines V (CliqueLine c)).to_nonempty
  have _ : Finite V := Configuration.AffinePlane.finite_points_of_finite_pointsOn
    (Configuration.AffinePlane.instIsTactical.finite_pointsOn l₀)
  have _ : Finite (CliqueLine c) := Configuration.AffinePlane.finite_lines_of_finite_points
  have hord : Configuration.AffinePlane.order V (CliqueLine c) = n - 1 := by
    rw [Configuration.AffinePlane.order_def, hcardDir]
  exact hord ▸ Configuration.existsFiniteAffinePlane_of_affinePlane (P := V) (L := CliqueLine c)

/-- Lyndon's theorem (`main.tex` L1374–1375, affine-plane form): for `4 ≤ n`,
`ChromaticAlg (Fin n) {1, 3}` is strongly representable iff there exists a finite affine plane of
order `n - 1`. -/
theorem isStronglyRepresentable_lyndon_iff_affinePlane {n : ℕ} (hn : 4 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {1, 3}) ↔
      Configuration.ExistsFiniteAffinePlane (n - 1) := by
  constructor
  · intro hrep
    obtain ⟨V, c, hc⟩ := (isStronglyRepresentable_iff_coloring_exists.{0, 0} (Fin n) {1, 3}).mp hrep
    exact existsFiniteAffinePlane_of_isStrongColoring_lyndon hn hc
  · exact isStronglyRepresentable_lyndon_of_affinePlane hn

/-- Lyndon's theorem (`main.tex` L1374–1375, Summary Table L1718–1720): for `4 ≤ n`,
`ChromaticAlg (Fin n) {1, 3}` is strongly representable iff there exists a finite projective plane
of order `n - 1`. -/
theorem isStronglyRepresentable_lyndon_iff {n : ℕ} (hn : 4 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {1, 3}) ↔
      Configuration.ExistsFiniteProjectivePlane (n - 1) :=
  (isStronglyRepresentable_lyndon_iff_affinePlane hn).trans
    (Configuration.existsFiniteAffinePlane_iff_existsFiniteProjectivePlane (n - 1))

end LyndonStrongRepresentability

end

end Papers.arxiv_2201_03098
