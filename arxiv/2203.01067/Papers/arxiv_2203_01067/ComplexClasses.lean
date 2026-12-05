module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Driss Bennis, Juan Ramón García Rozas,
   Hanane Ouberka, Luis Oyonarte, "A new approach to projectivity in the categories of
   complexes, II", arXiv:2203.01067 (v1), https://arxiv.org/abs/2203.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Tilting.Defs.ExtOrthogonal
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_01067.CompactComplexes
public import Papers.arxiv_2203_01067.Foundations
public import Papers.arxiv_2203_01067.HomAndFlat
public import TauCeti.Algebra.Homology.TotallyAcyclic.Abelian

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Splice
import TauCeti.Algebra.Homology.TotallyAcyclic.Abelian.Ext
import TauCeti.Algebra.Homology.TotallyAcyclic.Abelian.Extension

/-!
# Subprojectivity Domains of Classes of Chain Complexes

Over an associative ring with unit `R` (without commutativity assumptions unless explicitly stated),
we formalize under standard Lean axioms the characterizations of subprojectivity domains of
classes of chain complexes in `ChainComplex (ModuleCat.{u} R) ℤ` induced by classes of left
`R`-modules:

1. **Exact-cycles vs. termwise subprojectivity domains**: necessary and sufficient homotopy
   orthogonality criteria for `subprojDom (exactCyclesClass L) = termwiseClass G` and for
   `subprojDom (termwiseClass L) = exactCyclesClass G`.
2. **Gorenstein-projective objects and chain complexes**: identification of the subprojectivity
   domain of Gorenstein-projective objects with their right $\mathrm{Ext}^1$-orthogonal in any
   abelian category with enough projectives (`subprojDom_isGorensteinProjective`), termwise
   characterization of Gorenstein-projective chain complexes
   (`isGorensteinProjective_chainComplex_eq_termwiseClass`), and the resulting homotopy-category
   criterion for `(isGorensteinProjective (ChainComplex (ModuleCat.{u} R) ℤ)).extRightOrthogonal 1`
   to equal `exactCyclesClass ((isGorensteinProjective (ModuleCat.{u} R)).extRightOrthogonal 1)`.
3. **Bounded, bounded-below, and DG classes**: classical DG-projective complexes
   (`dgClass_isProjective_iff`), inclusion `boundedBelowTermwiseClass L ≤ dgClass L` (requiring no
   zero-containment hypothesis because any bounded-below complex in `boundedBelowTermwiseClass L`
   already forces zero modules of `L` in low degrees), and equivalence of `subprojDom L = G` with
   `subprojDom C = exactCyclesClass G` for `C` equal to `boundedTermwiseClass L`,
   `boundedBelowTermwiseClass L`, or `dgClass L` (`subprojDom_complexClasses_tfae`).
4. **Characterizations of flat, exact, and projective chain complexes**: specializations of the
   four-way equivalence to `fpModules R`, `isProjective (ModuleCat.{u} R)`, and `⊤`
   (`flat_complex_tfae`, `acyclic_complex_tfae`, `projective_complex_tfae`).
5. **Non-vacuity over `ZMod 4`**: explicit verification that the principal ideal `(2)` in `ZMod 4`
   is Gorenstein projective yet not projective, producing a non-projective Gorenstein-projective
   chain complex in `dgClass (isGorensteinProjective (ModuleCat.{0} (ZMod 4)))`.

## Main declarations

- `Papers.arxiv_2203_01067.subprojDom_exactCyclesClass_eq_termwiseClass_iff`,
  `Papers.arxiv_2203_01067.subprojDom_termwiseClass_eq_exactCyclesClass_iff`.
- `Papers.arxiv_2203_01067.instHasExtChainComplex`,
  `Papers.arxiv_2203_01067.isGorensteinProjective_extRightOrthogonal_eq_posExtRightOrthogonal`,
  `Papers.arxiv_2203_01067.subprojDom_isGorensteinProjective`,
  `Papers.arxiv_2203_01067.isGorensteinProjective_chainComplex_eq_termwiseClass`,
  `Papers.arxiv_2203_01067.gorensteinProjective_extRightOrthogonal_eq_exactCyclesClass_iff`,
  `Papers.arxiv_2203_01067.gorensteinProjective_posExtRightOrthogonal_eq_exactCyclesClass_iff`.
- `Papers.arxiv_2203_01067.dgClass_isProjective_iff`,
  `Papers.arxiv_2203_01067.boundedBelowTermwiseClass_le_dgClass`,
  `Papers.arxiv_2203_01067.subprojDom_complexClasses_tfae`.
- `Papers.arxiv_2203_01067.flat_complex_tfae`,
  `Papers.arxiv_2203_01067.acyclic_complex_tfae`,
  `Papers.arxiv_2203_01067.projective_complex_tfae`.
- `Papers.arxiv_2203_01067.zmod4IdealTwo`,
  `Papers.arxiv_2203_01067.isGorensteinProjective_zmod4IdealTwo`,
  `Papers.arxiv_2203_01067.not_projective_zmod4IdealTwo`,
  `Papers.arxiv_2203_01067.isGorensteinProjective_sphereComplex_zmod4IdealTwo`,
  `Papers.arxiv_2203_01067.not_projective_sphereComplex_zmod4IdealTwo`.

## Source correspondence

- `main.tex` (`arXiv:2203.01067v1`), Section 3 ("Subprojectivity
  domains of classes of complexes", lines 328–442):
  - Theorem 3.1 (, lines 333–343):
    `subprojDom_exactCyclesClass_eq_termwiseClass_iff`,
    `subprojDom_exactCyclesClass_eq_termwiseClass_iff_homotopy`.
  - Theorem 3.2 (, lines 348–359):
    `subprojDom_termwiseClass_eq_exactCyclesClass_iff`,
    `subprojDom_termwiseClass_eq_exactCyclesClass_iff_homotopy`.
  - Proposition 3.3 (, lines 361–368) and cited Gorenstein-projective pillars:
    `subprojDom_isGorensteinProjective`, `isGorensteinProjective_chainComplex_eq_termwiseClass`,
    `gorensteinProjective_extRightOrthogonal_eq_exactCyclesClass_iff`,
    `gorensteinProjective_posExtRightOrthogonal_eq_exactCyclesClass_iff`.
  - Classical DG-projective remark (lines 378–379) and Lemma 3.5 (, lines
    381–386): `dgClass_isProjective_iff`, `boundedBelowTermwiseClass_le_dgClass`.
  - Theorem 3.6 (, lines 389–405): `subprojDom_complexClasses_tfae`,
    `subprojDom_boundedTermwiseClass_eq_exactCyclesClass_iff`,
    `subprojDom_boundedBelowTermwiseClass_eq_exactCyclesClass_iff`,
    `subprojDom_dgClass_eq_exactCyclesClass_iff`.
  - Corollary 3.7 (, lines 409–417): `flat_complex_tfae`.
  - Corollary 3.8 (, lines 422–430): `acyclic_complex_tfae`.
  - Corollary 3.9 (, lines 434–442): `projective_complex_tfae`.

## Formalization Notes

None.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits

namespace Papers.arxiv_2203_01067

universe w v u

/-! ### 1. Exact-Cycles and Termwise Subprojectivity Domains -/

section ExactCyclesAndTermwise

variable {R : Type u} [Ring R]

/-- Helper: shifted sphere complexes of modules in `L` belong to `termwiseClass L` when `0 ∈ L`. -/
private theorem sphereComplex_mem_termwiseClass {L : ObjectProperty (ModuleCat.{u} R)}
    [L.IsClosedUnderIsomorphisms] {Z₀ : ModuleCat.{u} R} (hZ₀ : IsZero Z₀) (h0 : L Z₀)
    {M : ModuleCat.{u} R} (hM : L M) (n : ℤ) :
    termwiseClass L ((chainShift n).obj (sphereComplex M)) :=
  boundedBelowTermwiseClass_le_termwiseClass L _
    (boundedTermwiseClass_le_boundedBelowTermwiseClass L _
      (sphereComplex_mem_boundedTermwiseClass hZ₀ h0 hM n))

/-- Helper: shifted disk complexes of modules in `L` belong to `termwiseClass L` when `0 ∈ L`. -/
private theorem diskComplex_mem_termwiseClass {L : ObjectProperty (ModuleCat.{u} R)}
    [L.IsClosedUnderIsomorphisms] {Z₀ : ModuleCat.{u} R} (hZ₀ : IsZero Z₀) (h0 : L Z₀)
    {M : ModuleCat.{u} R} (hM : L M) (n : ℤ) :
    termwiseClass L ((chainShift n).obj (diskComplex M)) :=
  boundedBelowTermwiseClass_le_termwiseClass L _
    (boundedTermwiseClass_le_boundedBelowTermwiseClass L _
      (diskComplex_mem_boundedTermwiseClass hZ₀ h0 hM n))

/-- Helper: if a complex class `C_cls ≤ termwiseClass L` contains the unshifted disk complexes of
all modules in `L` and satisfies `subprojDom C_cls = exactCyclesClass G`, then
`subprojDom L = G` (recovering zero-containment of `G` automatically). -/
private theorem subprojDom_eq_of_subprojDom_class_eq_exactCyclesClass
    {L G : ObjectProperty (ModuleCat.{u} R)}
    [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero)
    {C_cls : ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ)}
    (hC_sub : C_cls ≤ termwiseClass L)
    (hC_disk : ∀ ⦃M₀ : ModuleCat.{u} R⦄, L M₀ → C_cls ((chainShift 0).obj (diskComplex M₀)))
    (hEq : subprojDom C_cls = exactCyclesClass G) :
    subprojDom L = G := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  have hD₀ : subprojDom C_cls ((chainShift 0).obj (diskComplex Z_L)) :=
    subprojDom_iff.mpr fun M _ ↦
      (isSubprojective_chainShift_diskComplex_right_iff M Z_L 0).mpr
        (IsZero.isSubprojective_right _ hZL0)
  have hGZ : G Z_L :=
    G.prop_of_iso (chainShiftDiskComplexCyclesSelfIso Z_L 0)
      ((exactCyclesClass_iff.mp (hEq ▸ hD₀)).2 0)
  ext N₀
  rw [subprojDom_iff]
  refine ⟨fun hN₀ ↦ ?_, fun hN₀ M₀ hM₀ ↦ ?_⟩
  · have hDN₀ : subprojDom C_cls ((chainShift 0).obj (diskComplex N₀)) :=
      subprojDom_iff.mpr fun M hM ↦
        (isSubprojective_chainShift_diskComplex_right_iff M N₀ 0).mpr
          (hN₀ (termwiseClass_iff.mp (hC_sub M hM) 0))
    exact G.prop_of_iso (chainShiftDiskComplexCyclesSelfIso N₀ 0)
      ((exactCyclesClass_iff.mp (hEq ▸ hDN₀)).2 0)
  · have hDN₀ : exactCyclesClass G ((chainShift 0).obj (diskComplex N₀)) :=
      diskComplex_mem_exactCyclesClass hZL0 hGZ hN₀ 0
    have hSub : IsSubprojective ((chainShift 0).obj (diskComplex M₀))
        ((chainShift 0).obj (diskComplex N₀)) :=
      (subprojDom_iff.mp (hEq.symm ▸ hDN₀)) (hC_disk hM₀)
    exact ((isSubprojective_chainShift_diskComplex_right_iff _ N₀ 0).mp hSub).of_iso_left
      (chainShiftDiskComplexXIsoSelf M₀ 0)

/-- For isomorphism-closed classes of left `R`-modules `L` and `G` containing zero with `L` closed
under extensions, `subprojDom (exactCyclesClass L) = termwiseClass G` holds if and only if
`subprojDom L = G` and $\mathrm{Hom}_{K(R)}(M, N) = 0$ for all `M ∈ exactCyclesClass L` and
`N ∈ termwiseClass G`. -/
theorem subprojDom_exactCyclesClass_eq_termwiseClass_iff
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    [L.IsClosedUnderExtensions]
    (hL0 : L.ContainsZero) (hG0 : G.ContainsZero) :
    (subprojDom L = G ∧
      ∀ ⦃M N : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        exactCyclesClass L M → termwiseClass G N →
          Subsingleton (((HomotopyCategory.quotient _ _).obj M) ⟶
            ((HomotopyCategory.quotient _ _).obj N))) ↔
      subprojDom (exactCyclesClass L) = termwiseClass G := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  obtain ⟨Z_G, hZG0, hZG⟩ := hG0.exists_zero
  refine ⟨fun ⟨hLG, hHom⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext N
    rw [subprojDom_iff, termwiseClass_iff]
    refine ⟨fun hN n ↦ ?_, fun hN M hM ↦ ?_⟩
    · rw [← hLG, subprojDom_iff]
      intro M₀ hM₀
      have hDisk : exactCyclesClass L ((chainShift (n - 1)).obj (diskComplex M₀)) :=
        diskComplex_mem_exactCyclesClass hZL0 hZL hM₀ (n - 1)
      have hSub : IsSubprojective M₀ (N.X (n - 1 + 1)) :=
        (isSubprojective_chainShift_diskComplex_left_iff M₀ N (n - 1)).mp (hN hDisk)
      exact hSub.of_iso_right (N.XIsoOfEq (sub_add_cancel n 1))
    · have hTermM : termwiseClass L M := exactCyclesClass_le_termwiseClass L M hM
      have hSubDeg : ∀ n : ℤ, IsSubprojective (M.X n) (N.X (n + 1)) := fun n ↦
        (subprojDom_iff.mp (hLG.symm ▸ hN (n + 1))) (termwiseClass_iff.mp hTermM n)
      exact (isSubprojective_chainComplex_iff_subsingleton_homotopyCategory hSubDeg).mpr
        (hHom hM (termwiseClass_iff.mpr hN))
  · refine ⟨?_, fun M N hM hN ↦ ?_⟩
    · ext N₀
      rw [subprojDom_iff]
      refine ⟨fun hN₀ ↦ ?_, fun hN₀ M₀ hM₀ ↦ ?_⟩
      · have hDN₀ : subprojDom (exactCyclesClass L) ((chainShift 0).obj (diskComplex N₀)) :=
          subprojDom_iff.mpr fun M hM ↦
            (isSubprojective_chainShift_diskComplex_right_iff M N₀ 0).mpr
              (hN₀ (termwiseClass_iff.mp (exactCyclesClass_le_termwiseClass L M hM) 0))
        exact G.prop_of_iso (chainShiftDiskComplexXIsoSelf N₀ 0)
          (termwiseClass_iff.mp (hEq ▸ hDN₀) 0)
      · have hDN₀ : termwiseClass G ((chainShift 0).obj (diskComplex N₀)) :=
          diskComplex_mem_termwiseClass hZG0 hZG hN₀ 0
        have hDM₀ : exactCyclesClass L ((chainShift 0).obj (diskComplex M₀)) :=
          diskComplex_mem_exactCyclesClass hZL0 hZL hM₀ 0
        have hSub : IsSubprojective ((chainShift 0).obj (diskComplex M₀))
            ((chainShift 0).obj (diskComplex N₀)) :=
          (subprojDom_iff.mp (hEq.symm ▸ hDN₀)) hDM₀
        exact ((isSubprojective_chainShift_diskComplex_right_iff _ N₀ 0).mp hSub).of_iso_left
          (chainShiftDiskComplexXIsoSelf M₀ 0)
    · have hSub : IsSubprojective M N := (subprojDom_iff.mp (hEq.symm ▸ hN)) hM
      exact (subsingleton_homotopyCategory_hom_iff M N).mpr hSub.nonempty_homotopy_zero

/-- Null-homotopy formulation of `subprojDom_exactCyclesClass_eq_termwiseClass_iff`. -/
theorem subprojDom_exactCyclesClass_eq_termwiseClass_iff_homotopy
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    [L.IsClosedUnderExtensions]
    (hL0 : L.ContainsZero) (hG0 : G.ContainsZero) :
    (subprojDom L = G ∧
      ∀ ⦃M N : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        exactCyclesClass L M → termwiseClass G N →
          ∀ f : M ⟶ N, Nonempty (Homotopy f 0)) ↔
      subprojDom (exactCyclesClass L) = termwiseClass G := by
  rw [← subprojDom_exactCyclesClass_eq_termwiseClass_iff L G hL0 hG0]
  refine and_congr_right' (forall₂_congr fun M N ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ (subsingleton_homotopyCategory_hom_iff M N).symm)

/-- For isomorphism-closed classes of left `R`-modules `L` and `G` with `0 ∈ L` and `R ∈ L`,
`subprojDom (termwiseClass L) = exactCyclesClass G` holds if and only if `G = subprojDom L` and
$\mathrm{Hom}_{K(R)}(M, N) = 0$ for all `M ∈ termwiseClass L` and `N ∈ exactCyclesClass G`. -/
theorem subprojDom_termwiseClass_eq_exactCyclesClass_iff
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    (G = subprojDom L ∧
      ∀ ⦃M N : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        termwiseClass L M → exactCyclesClass G N →
          Subsingleton (((HomotopyCategory.quotient _ _).obj M) ⟶
            ((HomotopyCategory.quotient _ _).obj N))) ↔
      subprojDom (termwiseClass L) = exactCyclesClass G := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  refine ⟨fun ⟨hGL, hHom⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext N
    rw [subprojDom_iff, exactCyclesClass_iff]
    refine ⟨fun hN ↦ ?_, fun hN M hM ↦ ?_⟩
    · refine ⟨(acyclic_iff_forall_isSubprojective_sphereComplex_self N).mpr fun n ↦
          hN (sphereComplex_mem_termwiseClass hZL0 hZL hLR n), fun n ↦ ?_⟩
      rw [hGL, subprojDom_iff]
      intro M₀ hM₀
      exact isSubprojective_cycles_of_chainShift_sphereComplex
        (hN (sphereComplex_mem_termwiseClass hZL0 hZL hM₀ n))
    · have : G.IsClosedUnderExtensions := hGL ▸ inferInstance
      have hTermN : termwiseClass G N :=
        exactCyclesClass_le_termwiseClass G N (exactCyclesClass_iff.mpr hN)
      have hSubDeg : ∀ n : ℤ, IsSubprojective (M.X n) (N.X (n + 1)) := fun n ↦
        (subprojDom_iff.mp (hGL ▸ termwiseClass_iff.mp hTermN (n + 1)))
          (termwiseClass_iff.mp hM n)
      exact (isSubprojective_chainComplex_iff_subsingleton_homotopyCategory hSubDeg).mpr
        (hHom hM (exactCyclesClass_iff.mpr hN))
  · refine ⟨(subprojDom_eq_of_subprojDom_class_eq_exactCyclesClass hL0
        (le_refl (termwiseClass L))
        (fun _ hM₀ ↦ diskComplex_mem_termwiseClass hZL0 hZL hM₀ 0) hEq).symm,
      fun M N hM hN ↦ ?_⟩
    have hSub : IsSubprojective M N := (subprojDom_iff.mp (hEq.symm ▸ hN)) hM
    exact (subsingleton_homotopyCategory_hom_iff M N).mpr hSub.nonempty_homotopy_zero

/-- Null-homotopy formulation of `subprojDom_termwiseClass_eq_exactCyclesClass_iff`. -/
theorem subprojDom_termwiseClass_eq_exactCyclesClass_iff_homotopy
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    (G = subprojDom L ∧
      ∀ ⦃M N : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        termwiseClass L M → exactCyclesClass G N →
          ∀ f : M ⟶ N, Nonempty (Homotopy f 0)) ↔
      subprojDom (termwiseClass L) = exactCyclesClass G := by
  rw [← subprojDom_termwiseClass_eq_exactCyclesClass_iff L G hL0 hLR]
  refine and_congr_right' (forall₂_congr fun M N ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ (subsingleton_homotopyCategory_hom_iff M N).symm)

end ExactCyclesAndTermwise

/-! ### 2. Gorenstein-Projective Objects and Chain Complexes -/

section GorensteinProjectives

/-- For any abelian category `C` with `Ext` groups, the right $\mathrm{Ext}^1$-orthogonal of
`isGorensteinProjective C` coincides with its positive right $\mathrm{Ext}$-orthogonal
`(isGorensteinProjective C).posExtRightOrthogonal`. -/
theorem isGorensteinProjective_extRightOrthogonal_eq_posExtRightOrthogonal
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] :
    (isGorensteinProjective C).extRightOrthogonal 1 =
      (isGorensteinProjective C).posExtRightOrthogonal := by
  ext N
  rw [ObjectProperty.extRightOrthogonal_iff, ObjectProperty.posExtRightOrthogonal_iff]
  refine ⟨fun hN k ↦ ?_, fun hN X hX e ↦ hN 0 hX e⟩
  induction k with
  | zero => exact fun X hX e ↦ hN hX e
  | succ k ih =>
    intro X hX e
    obtain ⟨P, hP, ⟨isoX⟩⟩ := (isGorensteinProjective_iff X).mp hX
    have := hP.projective (-1)
    have hS := P.cyclesShortComplex_shortExact_of_iso (i := -1) (j := 0) (by simp) (hP.acyclic 0)
      (Iso.refl _) isoX
    exact hS.ext_X₃_eq_zero_of_ext_X₁_eq_zero (ih (hP.isGorensteinProjective_cycles (-1))) e

/-- In an abelian category `C` with enough projectives and `Ext` groups, the subprojectivity domain
of Gorenstein-projective objects is their right $\mathrm{Ext}^1$-orthogonal:
`subprojDom (isGorensteinProjective C) = (isGorensteinProjective C).extRightOrthogonal 1`. -/
theorem subprojDom_isGorensteinProjective
    {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C] [HasExt.{w} C] :
    subprojDom (isGorensteinProjective C) =
      (isGorensteinProjective C).extRightOrthogonal 1 := by
  ext N
  rw [subprojDom_iff, ObjectProperty.extRightOrthogonal_iff]
  refine ⟨fun hN X hX e ↦ ?_, fun hN X hX ↦ ?_⟩
  · obtain ⟨P, hP, ⟨isoX⟩⟩ := (isGorensteinProjective_iff X).mp hX
    have := hP.projective (-1)
    have hS := P.cyclesShortComplex_shortExact_of_iso (i := -1) (j := 0) (by simp) (hP.acyclic 0)
      (Iso.refl _) isoX
    refine hS.ext_eq_zero_of_exists_f_comp_eq (fun φ ↦ ?_) e
    obtain ⟨Q, hQ, β, α, rfl⟩ :=
      (isSubprojective_iff_forall_factorsThroughProjective.mp
        (hN (hP.isGorensteinProjective_cycles (-1)))) φ
    obtain ⟨g, hg⟩ :=
      @CochainComplex.IsTotallyAcyclicProjective.exists_comp_iCycles_eq _ _ _ P hP (-1) Q hQ β
    exact ⟨g ≫ α, by simp [reassoc_of% hg]⟩
  · rw [isSubprojective_iff_forall_factorsThroughProjective]
    intro f
    obtain ⟨P, hP, ⟨isoX⟩⟩ := (isGorensteinProjective_iff X).mp hX
    have hS := P.cyclesShortComplex_shortExact_of_iso (i := 0) (j := 1) (by simp) (hP.acyclic 1)
      isoX.symm (Iso.refl _)
    obtain ⟨g, hg⟩ := hS.exists_f_comp_eq_of_ext_eq_zero (hN (hP.isGorensteinProjective_cycles 1)) f
    exact ⟨P.X 0, hP.projective 0, isoX.inv ≫ P.iCycles 0, g, hg⟩

section ChainComplexGorensteinProjective

variable {R : Type u} [Ring R]

/-- Canonical `HasExt.{u}` instance on `ChainComplex (ModuleCat.{u} R) ℤ` obtained from its
enough-projectives structure. -/
instance instHasExtChainComplex : HasExt.{u} (ChainComplex (ModuleCat.{u} R) ℤ) :=
  hasExt_of_enoughProjectives.{u} (ChainComplex (ModuleCat.{u} R) ℤ)

/-- Helper: if `S` is a short exact sequence in `ChainComplex (ModuleCat.{u} R) ℤ` with `S.X₃`
termwise Gorenstein projective, then every chain map `S.X₁ ⟶ Q` into a projective chain complex
`Q` extends to `S.X₂ ⟶ Q`. -/
private theorem exists_ext_to_projective_of_termwise_gp
    {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ)} (hS : S.ShortExact)
    (hX₃ : termwiseClass (isGorensteinProjective (ModuleCat.{u} R)) S.X₃)
    {Q : ChainComplex (ModuleCat.{u} R) ℤ} [Projective Q] (Φ : S.X₁ ⟶ Q) :
    ∃ Ψ : S.X₂ ⟶ Q, S.f ≫ Ψ = Φ := by
  obtain ⟨⟨h⟩, hQX⟩ :=
    (projective_chainComplex_iff_contractible_and_projective_X Q).mp inferInstance
  have hS_deg (k : ℤ) :
      (ShortComplex.mk (S.f.f k) (S.g.f k)
        (by rw [← HomologicalComplex.comp_f, S.zero, HomologicalComplex.zero_f])).ShortExact := by
    let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) k
    have := hS.mono_f
    have := hS.epi_g
    refine
      { exact := ?_
        mono_f := inferInstanceAs (Mono (ev.map S.f))
        epi_g := inferInstanceAs (Epi (ev.map S.g)) }
    rw [ShortComplex.exact_iff_isZero_homology]
    have h0 : IsZero (ev.obj S.homology) :=
      ev.map_isZero ((ShortComplex.exact_iff_isZero_homology S).mp hS.exact)
    exact h0.of_iso (S.mapHomologyIso ev)
  have hExt (k : ℤ) :
      ∃ ψ : S.X₂.X k ⟶ Q.X (k + 1), S.f.f k ≫ ψ = Φ.f k ≫ h.hom k (k + 1) := by
    have := hQX (k + 1)
    exact (hS_deg k).exists_f_comp_eq_of_ext_eq_zero
      (fun x ↦ (termwiseClass_iff.mp hX₃ k).ext_eq_zero (Q.X (k + 1)) x)
      (Φ.f k ≫ h.hom k (k + 1))
  choose ψ hψ using hExt
  have hQd : ∀ {a b c : ℤ} (hab : a = b),
      eqToHom (congrArg Q.X hab) ≫ Q.d b c = Q.d a c := by
    rintro _ _ _ rfl; simp
  let Ψ : S.X₂ ⟶ Q :=
    { f k := S.X₂.d k (k - 1) ≫ ψ (k - 1) ≫ eqToHom (congrArg Q.X (by omega)) +
        ψ k ≫ Q.d (k + 1) k
      comm' i j hij := by
        have hij' : j = i - 1 := by simp only [ComplexShape.down_Rel] at hij; omega
        subst hij'
        simp [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          hQd (by omega : i - 1 + 1 = i)] }
  refine ⟨Ψ, HomologicalComplex.hom_ext _ _ fun k ↦ ?_⟩
  have hh_eq : h.hom (k - 1) (k - 1 + 1) ≫ eqToHom (congrArg Q.X (by omega)) =
      h.hom (k - 1) k := by
    have haux : ∀ {a b : ℤ} (hab : a = b),
        h.hom (k - 1) a ≫ eqToHom (congrArg Q.X hab) = h.hom (k - 1) b := by
      rintro _ _ rfl; simp
    exact haux (by omega)
  have hc := h.comm k
  rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel k (k - 1) by simp),
    prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (k + 1) k by simp),
    HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero] at hc
  calc
    (S.f ≫ Ψ).f k
      = (S.f.f k ≫ S.X₂.d k (k - 1)) ≫ ψ (k - 1) ≫ eqToHom (congrArg Q.X (by omega)) +
          (S.f.f k ≫ ψ k) ≫ Q.d (k + 1) k := by
        simp [Ψ, Preadditive.comp_add, Category.assoc]
    _ = (S.X₁.d k (k - 1) ≫ Φ.f (k - 1)) ≫
          (h.hom (k - 1) (k - 1 + 1) ≫ eqToHom (congrArg Q.X (by omega))) +
          Φ.f k ≫ h.hom k (k + 1) ≫ Q.d (k + 1) k := by
        rw [S.f.comm k (k - 1), Category.assoc (S.X₁.d k (k - 1)),
          ← Category.assoc (S.f.f (k - 1)) (ψ (k - 1)), hψ (k - 1), hψ k]
        simp only [Category.assoc]
    _ = Φ.f k ≫ (Q.d k (k - 1) ≫ h.hom (k - 1) k + h.hom k (k + 1) ≫ Q.d (k + 1) k) := by
        rw [← Φ.comm k (k - 1), hh_eq, Preadditive.comp_add, Category.assoc]
    _ = Φ.f k := by
        rw [← hc, Category.comp_id]

/-- Helper: projective chain complex with degree-`k` term `P₀ k ⊞ P₀ (k + 1)` and differential
projecting onto `P₀ j` and injecting into the second summand, used for syzygies. -/
private abbrev syzygyProjComplex (P₀ : ℤ → ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X k := P₀ k ⊞ P₀ (k + 1)
  d i j :=
    if hij : i = j + 1 then
      eqToHom (congrArg (fun m ↦ P₀ m ⊞ P₀ (m + 1)) hij) ≫ biprod.fst ≫ biprod.inr
    else 0
  shape i j hij := dite_eq_right (by simp only [ComplexShape.down_Rel] at hij; omega)
  d_comp_d' i j k hij hjk := by
    have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    have hjk' : j = k + 1 := by simp only [ComplexShape.down_Rel] at hjk; omega
    subst hij' hjk'
    simp

private lemma syzygyProjComplex_projective (P₀ : ℤ → ModuleCat.{u} R)
    [∀ n : ℤ, Projective (P₀ n)] : Projective (syzygyProjComplex P₀) := by
  let P := syzygyProjComplex P₀
  let s (n : ℤ) : P.X n ⟶ P.X (n + 1) := biprod.snd ≫ biprod.inl
  refine projective_of_homotopy_id_zero (mkHomotopyChainComplexInt (𝟙 P) s fun n ↦ ?_)
    (fun k ↦ inferInstanceAs (Projective (P₀ k ⊞ P₀ (k + 1))))
  have hd1 : P.d (n + 1) n = biprod.fst ≫ biprod.inr := by simp [P, syzygyProjComplex]
  have hd2 : P.d (n + 1 + 1) (n + 1) = biprod.fst ≫ biprod.inr := by simp [P, syzygyProjComplex]
  rw [HomologicalComplex.id_f, hd1, hd2]
  dsimp only [P, s]
  exact biprod.hom_ext' _ _ (by simp) (by simp)

/-- Helper: syzygy step for `termwiseClass (isGorensteinProjective (ModuleCat.{u} R))`. -/
private theorem exists_syzygy_termwise_gp {X : ChainComplex (ModuleCat.{u} R) ℤ}
    (hX : termwiseClass (isGorensteinProjective (ModuleCat.{u} R)) X) :
    ∃ S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ),
      S.X₃ = X ∧ S.ShortExact ∧ Projective S.X₂ ∧
        termwiseClass (isGorensteinProjective (ModuleCat.{u} R)) S.X₁ := by
  have hStep (n : ℤ) :
      ∃ (Z : ModuleCat.{u} R) (P₀ : ModuleCat.{u} R) (_ : Projective P₀)
        (ι : Z ⟶ P₀) (π : P₀ ⟶ X.X n) (h0 : ι ≫ π = 0),
        (ShortComplex.mk ι π h0).ShortExact ∧
          isGorensteinProjective (ModuleCat.{u} R) Z := by
    obtain ⟨Q, hQ, ⟨isoX⟩⟩ := (isGorensteinProjective_iff (X.X n)).mp (termwiseClass_iff.mp hX n)
    refine ⟨Q.cycles (-1), Q.X (-1), hQ.projective (-1), Q.iCycles (-1),
      Q.toCycles (-1) 0 ≫ isoX.hom, by simp [Q.iCycles_toCycles_assoc],
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp))
        (Q.cyclesShortComplex_shortExact_of_iso (i := -1) (by simp) (hQ.acyclic 0)
          (Iso.refl _) isoX),
      hQ.isGorensteinProjective_cycles (-1)⟩
  choose Z P₀ hP₀ ι π h0 hSE hZ using hStep
  let g : syzygyProjComplex P₀ ⟶ X :=
    { f k := biprod.desc (π k) (π (k + 1) ≫ X.d (k + 1) k)
      comm' i j hij := by
        have hij' : i = j + 1 := by simp only [ComplexShape.down_Rel] at hij; omega
        subst hij'
        have hd : (syzygyProjComplex P₀).d (j + 1) j = biprod.fst ≫ biprod.inr := by
          simp [syzygyProjComplex]
        rw [hd]
        exact biprod.hom_ext' _ _ (by simp [Category.assoc]) (by simp [Category.assoc]) }
  have hEpiG : Epi g :=
    ⟨fun u₁ u₂ hu ↦ HomologicalComplex.hom_ext _ _ fun k ↦ by
      have hk : π k ≫ u₁.f k = π k ≫ u₂.f k := by
        simpa [g, ← Category.assoc] using congrArg (biprod.inl ≫ ·)
          (HomologicalComplex.congr_hom hu k)
      have := (hSE k).epi_g
      exact (cancel_epi (π k)).mp hk⟩
  refine ⟨ShortComplex.kernelSequence g, rfl, TauCeti.kernelSequence_shortExact g,
    syzygyProjComplex_projective P₀, termwiseClass_iff.mpr fun k ↦ ?_⟩
  have hEpi_k : Epi (π k) := (hSE k).epi_g
  have hMono_k : Mono (ι k) := (hSE k).mono_f
  let η : P₀ (k + 1) ⟶ P₀ k :=
    @Projective.factorThru _ _ (P₀ (k + 1)) _ _ (hP₀ (k + 1))
      (π (k + 1) ≫ X.d (k + 1) k) (π k) hEpi_k
  have hη : η ≫ π k = π (k + 1) ≫ X.d (k + 1) k :=
    @Projective.factorThru_comp _ _ (P₀ (k + 1)) _ _ (hP₀ (k + 1))
      (π (k + 1) ≫ X.d (k + 1) k) (π k) hEpi_k
  let β : P₀ k ⊞ P₀ (k + 1) ≅ P₀ k ⊞ P₀ (k + 1) :=
    { hom := biprod.lift (biprod.fst + biprod.snd ≫ η) biprod.snd
      inv := biprod.lift (biprod.fst - biprod.snd ≫ η) biprod.snd
      hom_inv_id := biprod.hom_ext _ _ (by simp [Preadditive.comp_sub]) (by simp)
      inv_hom_id := biprod.hom_ext _ _ (by simp [Preadditive.comp_add]) (by simp) }
  have hg_eq : g.f k = β.hom ≫ biprod.fst ≫ π k :=
    biprod.hom_ext' _ _ (by simp [g, β, Preadditive.add_comp])
      (by simp [g, β, Preadditive.add_comp, Category.assoc, hη])
  let ιK : Z k ⊞ P₀ (k + 1) ⟶ (syzygyProjComplex P₀).X k :=
    biprod.map (ι k) (𝟙 (P₀ (k + 1))) ≫ β.inv
  have hιK_w : ιK ≫ g.f k = 0 := by
    dsimp only [ιK]
    rw [hg_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, biprod.map_fst,
      Category.assoc, h0 k, comp_zero]
  have : IsIso β.inv := Iso.isIso_inv β
  have hMono_ιK : Mono ιK := mono_comp (biprod.map (ι k) (𝟙 (P₀ (k + 1)))) β.inv
  have ht_ker {W : ModuleCat.{u} R} (t : W ⟶ (syzygyProjComplex P₀).X k) (ht : t ≫ g.f k = 0) :
      (t ≫ β.hom ≫ biprod.fst) ≫ (ShortComplex.mk (ι k) (π k) (h0 k)).g = 0 := by
    change (t ≫ β.hom ≫ biprod.fst) ≫ π k = 0
    simpa [Category.assoc, ← hg_eq] using ht
  have hfacK {W : ModuleCat.{u} R} (t : W ⟶ (syzygyProjComplex P₀).X k) (ht : t ≫ g.f k = 0) :
      biprod.lift
          ((hSE k).fIsKernel.lift (KernelFork.ofι (t ≫ β.hom ≫ biprod.fst) (ht_ker t ht)))
          (t ≫ β.hom ≫ biprod.snd) ≫ ιK = t := by
    have hlift :
        (hSE k).fIsKernel.lift (KernelFork.ofι (t ≫ β.hom ≫ biprod.fst) (ht_ker t ht)) ≫ ι k =
          t ≫ β.hom ≫ biprod.fst :=
      Fork.IsLimit.lift_ι (hSE k).fIsKernel
    dsimp only [ιK]
    rw [← Category.assoc _ _ β.inv, Iso.comp_inv_eq]
    exact biprod.hom_ext _ _ (by simp [hlift]) (by simp)
  have hLimK : IsLimit (KernelFork.ofι ιK hιK_w) :=
    KernelFork.IsLimit.ofι _ hιK_w
      (fun {W} t ht ↦
        biprod.lift
          ((hSE k).fIsKernel.lift (KernelFork.ofι (t ≫ β.hom ≫ biprod.fst) (ht_ker t ht)))
          (t ≫ β.hom ≫ biprod.snd))
      (fun {W} t ht ↦ hfacK t ht)
      (fun {W} t ht m hm ↦ (cancel_mono ιK).mp (hm.trans (hfacK t ht).symm))
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) k
  let isoK : (kernel g).X k ≅ Z k ⊞ P₀ (k + 1) :=
    IsLimit.conePointUniqueUpToIso (KernelFork.mapIsLimit _ (kernelIsKernel g) ev) hLimK
  have := hP₀ (k + 1)
  exact (isGorensteinProjective (ModuleCat.{u} R)).prop_of_iso isoK.symm
    ((hZ k).biprod (isGorensteinProjective_of_projective (P₀ (k + 1))))

/-- Helper: projective chain complex with degree-`k` term `I₀ k ⊞ I₀ (k - 1)` and differential
projecting onto `I₀ (k - 1)` and injecting into the first summand, used for cosyzygies. -/
private abbrev cosyzygyProjComplex (I₀ : ℤ → ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℤ where
  X k := I₀ k ⊞ I₀ (k - 1)
  d i j :=
    if hij : j = i - 1 then
      biprod.snd ≫ biprod.inl ≫ eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) hij.symm)
    else 0
  shape i j hij := dite_eq_right (by simp only [ComplexShape.down_Rel] at hij; omega)
  d_comp_d' i j k hij hjk := by
    have hij' : j = i - 1 := by simp only [ComplexShape.down_Rel] at hij; omega
    have hjk' : k = j - 1 := by simp only [ComplexShape.down_Rel] at hjk; omega
    subst hij' hjk'
    simp

private lemma cosyzygyProjComplex_projective (I₀ : ℤ → ModuleCat.{u} R)
    [∀ n : ℤ, Projective (I₀ n)] : Projective (cosyzygyProjComplex I₀) := by
  let I := cosyzygyProjComplex I₀
  let s (n : ℤ) : I.X n ⟶ I.X (n + 1) :=
    biprod.fst ≫ biprod.inr ≫ eqToHom (congrArg (fun m ↦ I₀ (n + 1) ⊞ I₀ m) (by omega))
  refine projective_of_homotopy_id_zero (mkHomotopyChainComplexInt (𝟙 I) s fun n ↦ ?_)
    (fun k ↦ inferInstanceAs (Projective (I₀ k ⊞ I₀ (k - 1))))
  have hd1 : I.d (n + 1) n =
      biprod.snd ≫ biprod.inl ≫
        eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) (by omega : n + 1 - 1 = n)) := by
    dsimp [I, cosyzygyProjComplex]; exact dite_eq_left (by omega)
  have hd2 : I.d (n + 1 + 1) (n + 1) =
      biprod.snd ≫ biprod.inl ≫
        eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) (by omega : n + 1 + 1 - 1 = n + 1)) := by
    dsimp [I, cosyzygyProjComplex]; exact dite_eq_left (by omega)
  have hleft :
      (biprod.snd : I₀ (n + 1) ⊞ I₀ (n + 1 - 1) ⟶ I₀ (n + 1 - 1)) ≫
        (biprod.inl ≫ eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) (by omega : n + 1 - 1 = n))) ≫
        biprod.fst ≫ biprod.inr ≫
        eqToHom (congrArg (fun m ↦ I₀ (n + 1) ⊞ I₀ m) (by omega : n = n + 1 - 1)) =
        biprod.snd ≫ biprod.inr := by
    have haux : ∀ {a b : ℤ} (hab : a = b),
        (biprod.inl : I₀ a ⟶ I₀ a ⊞ I₀ (a - 1)) ≫
          eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) hab) ≫
          biprod.fst ≫ biprod.inr ≫
          eqToHom (congrArg (fun m ↦ I₀ (n + 1) ⊞ I₀ m) hab.symm) =
          biprod.inr := by
      rintro _ _ rfl; simp
    rw [Category.assoc, haux (by omega)]
  have hright :
      ((biprod.fst : I₀ (n + 1) ⊞ I₀ (n + 1 - 1) ⟶ I₀ (n + 1)) ≫ biprod.inr ≫
          eqToHom (congrArg (fun m ↦ I₀ (n + 1 + 1) ⊞ I₀ m) (by omega : n + 1 = n + 1 + 1 - 1))) ≫
        biprod.snd ≫ biprod.inl ≫
        eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) (by omega : n + 1 + 1 - 1 = n + 1)) =
        biprod.fst ≫ biprod.inl := by
    have haux : ∀ {a b : ℤ} (hab : a = b),
        (biprod.inr : I₀ a ⟶ I₀ (n + 1 + 1) ⊞ I₀ a) ≫
          eqToHom (congrArg (fun m ↦ I₀ (n + 1 + 1) ⊞ I₀ m) hab) ≫
          biprod.snd ≫ biprod.inl ≫
          eqToHom (congrArg (fun m ↦ I₀ m ⊞ I₀ (m - 1)) hab.symm) =
          biprod.inl := by
      rintro _ _ rfl; simp
    simpa [Category.assoc] using congrArg (biprod.fst ≫ ·) (haux (by omega : n + 1 = n + 1 + 1 - 1))
  rw [HomologicalComplex.id_f, hd1, hd2]
  dsimp only [I, s]
  simp only [Category.assoc] at hleft hright ⊢
  rw [hleft, hright, add_comm (biprod.snd ≫ biprod.inr), biprod.total]

/-- Helper: cosyzygy step for `termwiseClass (isGorensteinProjective (ModuleCat.{u} R))`. -/
private theorem exists_cosyzygy_termwise_gp {X : ChainComplex (ModuleCat.{u} R) ℤ}
    (hX : termwiseClass (isGorensteinProjective (ModuleCat.{u} R)) X) :
    ∃ S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ),
      S.X₁ = X ∧ S.ShortExact ∧ Projective S.X₂ ∧
        termwiseClass (isGorensteinProjective (ModuleCat.{u} R)) S.X₃ := by
  have hStep (n : ℤ) :
      ∃ (I₀ : ModuleCat.{u} R) (Z₁ : ModuleCat.{u} R) (_ : Projective I₀)
        (ι : X.X n ⟶ I₀) (π : I₀ ⟶ Z₁) (h0 : ι ≫ π = 0),
        (ShortComplex.mk ι π h0).ShortExact ∧
          isGorensteinProjective (ModuleCat.{u} R) Z₁ := by
    obtain ⟨Q, hQ, ⟨isoX⟩⟩ := (isGorensteinProjective_iff (X.X n)).mp (termwiseClass_iff.mp hX n)
    refine ⟨Q.X 0, Q.cycles 1, hQ.projective 0, isoX.inv ≫ Q.iCycles 0,
      Q.toCycles 0 1, by simp [Q.iCycles_toCycles],
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp))
        (Q.cyclesShortComplex_shortExact_of_iso (i := 0) (by simp) (hQ.acyclic 1)
          isoX.symm (Iso.refl _)),
      hQ.isGorensteinProjective_cycles 1⟩
  choose I₀ Z₁ hI₀ ι π h0 hSE hZ₁ using hStep
  let f : X ⟶ cosyzygyProjComplex I₀ :=
    { f k := biprod.lift (ι k) (X.d k (k - 1) ≫ ι (k - 1))
      comm' i j hij := by
        have hij' : j = i - 1 := by simp only [ComplexShape.down_Rel] at hij; omega
        subst hij'
        have hd : (cosyzygyProjComplex I₀).d i (i - 1) = biprod.snd ≫ biprod.inl := by
          simp [cosyzygyProjComplex]
        rw [hd]
        exact biprod.hom_ext _ _ (by simp) (by simp) }
  have hMonoF : Mono f :=
    ⟨fun u₁ u₂ hu ↦ HomologicalComplex.hom_ext _ _ fun k ↦ by
      have hk : u₁.f k ≫ ι k = u₂.f k ≫ ι k := by
        simpa [f, Category.assoc] using congrArg (· ≫ biprod.fst)
          (HomologicalComplex.congr_hom hu k)
      have := (hSE k).mono_f
      exact (cancel_mono (ι k)).mp hk⟩
  refine ⟨ShortComplex.cokernelSequence f, rfl, TauCeti.cokernelSequence_shortExact f,
    cosyzygyProjComplex_projective I₀, termwiseClass_iff.mpr fun k ↦ ?_⟩
  have := hI₀ (k - 1)
  have hEpi_k : Epi (π k) := (hSE k).epi_g
  obtain ⟨θ, hθ⟩ := (hSE k).exists_f_comp_eq_of_ext_eq_zero
    (fun x ↦ (hZ₁ k).ext_eq_zero (I₀ (k - 1)) x)
    (X.d k (k - 1) ≫ ι (k - 1))
  let α : I₀ k ⊞ I₀ (k - 1) ≅ I₀ k ⊞ I₀ (k - 1) :=
    { hom := biprod.lift biprod.fst (biprod.snd - biprod.fst ≫ θ)
      inv := biprod.lift biprod.fst (biprod.snd + biprod.fst ≫ θ)
      hom_inv_id := biprod.hom_ext _ _ (by simp) (by simp [Preadditive.comp_add])
      inv_hom_id := biprod.hom_ext _ _ (by simp) (by simp [Preadditive.comp_sub]) }
  have hf_eq : f.f k = ι k ≫ biprod.inl ≫ α.inv := by
    have hθ' : ι k ≫ θ = X.d k (k - 1) ≫ ι (k - 1) := hθ
    exact biprod.hom_ext _ _ (by simp [f, α]) (by simp [f, α, Preadditive.comp_add, hθ'])
  let πC : (cosyzygyProjComplex I₀).X k ⟶ Z₁ k ⊞ I₀ (k - 1) :=
    α.hom ≫ biprod.map (π k) (𝟙 (I₀ (k - 1)))
  have hπC_w : f.f k ≫ πC = 0 := by
    dsimp only [πC]
    rw [hf_eq, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_map,
      ← Category.assoc, h0 k, zero_comp]
  have : IsIso α.hom := Iso.isIso_hom α
  have hEpi_πC : Epi πC := epi_comp α.hom (biprod.map (π k) (𝟙 (I₀ (k - 1))))
  have ht_coker {W : ModuleCat.{u} R} (t : (cosyzygyProjComplex I₀).X k ⟶ W)
      (ht : f.f k ≫ t = 0) :
      (ShortComplex.mk (ι k) (π k) (h0 k)).f ≫ (biprod.inl ≫ α.inv ≫ t) = 0 := by
    change ι k ≫ biprod.inl ≫ α.inv ≫ t = 0
    rw [hf_eq, Category.assoc, Category.assoc] at ht
    exact ht
  have hfacC {W : ModuleCat.{u} R} (t : (cosyzygyProjComplex I₀).X k ⟶ W) (ht : f.f k ≫ t = 0) :
      πC ≫
        biprod.desc
          ((hSE k).gIsCokernel.desc (CokernelCofork.ofπ (biprod.inl ≫ α.inv ≫ t) (ht_coker t ht)))
          (biprod.inr ≫ α.inv ≫ t) = t := by
    have hdesc :
        π k ≫ (hSE k).gIsCokernel.desc
            (CokernelCofork.ofπ (biprod.inl ≫ α.inv ≫ t) (ht_coker t ht)) =
          biprod.inl ≫ α.inv ≫ t :=
      Cofork.IsColimit.π_desc (hSE k).gIsCokernel
    dsimp only [πC]
    rw [Category.assoc, ← Iso.eq_inv_comp]
    exact biprod.hom_ext' _ _ (by simp [hdesc]) (by simp)
  have hColimC : IsColimit (CokernelCofork.ofπ πC hπC_w) :=
    CokernelCofork.IsColimit.ofπ _ hπC_w
      (fun {W} t ht ↦
        biprod.desc
          ((hSE k).gIsCokernel.desc (CokernelCofork.ofπ (biprod.inl ≫ α.inv ≫ t) (ht_coker t ht)))
          (biprod.inr ≫ α.inv ≫ t))
      (fun {W} t ht ↦ hfacC t ht)
      (fun {W} t ht m hm ↦ (cancel_epi πC).mp (hm.trans (hfacC t ht).symm))
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) k
  let isoC : (cokernel f).X k ≅ Z₁ k ⊞ I₀ (k - 1) :=
    IsColimit.coconePointUniqueUpToIso (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) ev)
      hColimC
  exact (isGorensteinProjective (ModuleCat.{u} R)).prop_of_iso isoC.symm
    ((hZ₁ k).biprod (isGorensteinProjective_of_projective (I₀ (k - 1))))

/-- A chain complex of left `R`-modules is Gorenstein projective in
`ChainComplex (ModuleCat.{u} R) ℤ` if and only if each of its component modules is Gorenstein
projective in `ModuleCat.{u} R`. -/
theorem isGorensteinProjective_chainComplex_eq_termwiseClass :
    isGorensteinProjective (ChainComplex (ModuleCat.{u} R) ℤ) =
      termwiseClass (isGorensteinProjective (ModuleCat.{u} R)) := by
  ext X
  rw [isGorensteinProjective_iff, termwiseClass_iff]
  refine ⟨fun ⟨P, hP, ⟨isoX⟩⟩ n ↦ ?_, fun hX ↦ ?_⟩
  · let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℤ) n
    let Pn : CochainComplex (ModuleCat.{u} R) ℤ := (ev.mapHomologicalComplex (.up ℤ)).obj P
    have hPnProj (i : ℤ) : Projective (Pn.X i) :=
      ((projective_chainComplex_iff_contractible_and_projective_X (P.X i)).mp
        (hP.projective i)).2 n
    have hPnAcyc : Pn.Acyclic := fun i ↦ by
      rw [Pn.exactAt_iff_isZero_homology]
      have h0 : IsZero (ev.obj (P.homology i)) :=
        ev.map_isZero ((P.exactAt_iff_isZero_homology i).mp (hP.acyclic i))
      exact h0.of_iso ((ev.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) i).app P)
    have hPnTA : Pn.IsTotallyAcyclicProjective := by
      refine CochainComplex.isTotallyAcyclicProjective_iff_factor.mpr
        ⟨hPnProj, hPnAcyc, fun i j hij Q₀ hQ₀ φ hφ ↦ ?_⟩
      let D := (chainShift n).obj (diskComplex Q₀)
      have hPD : Projective D := projective_chainShift_diskComplex Q₀ n
      let Φ : P.X i ⟶ D := liftToChainShiftDisk (P.X i) Q₀ n φ
      have hΦ0 : P.d (i - 1) i ≫ Φ = 0 := by
        rw [eq_liftToChainShiftDisk (P.d (i - 1) i ≫ Φ),
          eq_liftToChainShiftDisk (0 : P.X (i - 1) ⟶ D)]
        congr 1
        have hφ' : (P.d (i - 1) i).f n ≫ φ = 0 := hφ
        simp [Φ, reassoc_of% hφ']
      obtain ⟨Ψ, hΨ⟩ :=
        (CochainComplex.isTotallyAcyclicProjective_iff_factor.mp hP).2.2 i j hij D Φ hΦ0
      refine ⟨Ψ.f n ≫ (chainShiftDiskComplexXIsoSelf Q₀ n).hom, ?_⟩
      change (P.d i j).f n ≫ Ψ.f n ≫ (chainShiftDiskComplexXIsoSelf Q₀ n).hom = φ
      rw [← Category.assoc, ← HomologicalComplex.comp_f, hΨ]
      simp [Φ]
    let isoCyc : Pn.cycles 0 ≅ X.X n :=
      ((P.sc 0).mapCyclesIso ev) ≪≫ ev.mapIso isoX
    exact (isGorensteinProjective_iff _).mpr ⟨Pn, hPnTA, ⟨isoCyc⟩⟩
  · let GP := termwiseClass (isGorensteinProjective (ModuleCat.{u} R))
    have hX' : GP X := termwiseClass_iff.mpr hX
    choose S_L hSL_X₃ hSL_SE hSL_proj hSL_GP using
      fun (Y : {Y // GP Y}) ↦ exists_syzygy_termwise_gp Y.2
    choose S_R hSR_X₁ hSR_SE hSR_proj hSR_GP using
      fun (Y : {Y // GP Y}) ↦ exists_cosyzygy_termwise_gp Y.2
    let Rn : ℕ → {Y // GP Y} :=
      fun k ↦ Nat.rec ⟨X, hX'⟩ (fun _ Y ↦ ⟨(S_R Y).X₃, hSR_GP Y⟩) k
    let Ln : ℕ → {Y // GP Y} :=
      fun k ↦ Nat.rec ⟨X, hX'⟩ (fun _ Y ↦ ⟨(S_L Y).X₁, hSL_GP Y⟩) k
    let S : ℤ → ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ) := fun n ↦ match n with
      | .ofNat k => S_R (Rn k)
      | .negSucc k => S_L (Ln k)
    let e : ∀ n : ℤ, (S n).X₃ ≅ (S (n + 1)).X₁ := fun n ↦ match n with
      | .ofNat k => eqToIso (hSR_X₁ (Rn (k + 1))).symm
      | .negSucc 0 => eqToIso ((hSL_X₃ (Ln 0)).trans (hSR_X₁ (Rn 0)).symm)
      | .negSucc (k + 1) => eqToIso (hSL_X₃ (Ln (k + 1)))
    have hS (n : ℤ) : (S n).ShortExact := by
      cases n with
      | ofNat k => exact hSR_SE (Rn k)
      | negSucc k => exact hSL_SE (Ln k)
    have hproj (n : ℤ) : Projective (S n).X₂ := by
      cases n with
      | ofNat k => exact hSR_proj (Rn k)
      | negSucc k => exact hSL_proj (Ln k)
    have hGP_X₃ (n : ℤ) : GP (S n).X₃ := by
      cases n with
      | ofNat k => exact hSR_GP (Rn k)
      | negSucc k => rw [hSL_X₃ (Ln k)]; exact (Ln k).2
    have hext (n : ℤ) (Q : ChainComplex (ModuleCat.{u} R) ℤ) [Projective Q]
        (x : Ext.{u} (S n).X₃ Q 1) : x = 0 := by
      have := hproj n
      exact (hS n).ext_eq_zero_of_exists_f_comp_eq
        (exists_ext_to_projective_of_termwise_gp (hS n) (hGP_X₃ n)) x
    refine ⟨CochainComplex.splice S e,
      CochainComplex.isTotallyAcyclicProjective_splice S e hS hproj hext,
      ⟨(CochainComplex.spliceCyclesIso S e hS 0).symm ≪≫ eqToIso (hSR_X₁ (Rn 0))⟩⟩

/-- Over any ring `R`, the right $\mathrm{Ext}^1$-orthogonal of Gorenstein-projective chain
complexes coincides with exact chain complexes having cycles in
`(isGorensteinProjective (ModuleCat.{u} R)).extRightOrthogonal 1` if and only if
$\mathrm{Hom}_{K(R)}(M, N) = 0$ for every Gorenstein-projective chain complex `M` and every
`N ∈ exactCyclesClass ((isGorensteinProjective (ModuleCat.{u} R)).extRightOrthogonal 1)`. -/
theorem gorensteinProjective_extRightOrthogonal_eq_exactCyclesClass_iff :
    (isGorensteinProjective (ChainComplex (ModuleCat.{u} R) ℤ)).extRightOrthogonal 1 =
        exactCyclesClass ((isGorensteinProjective (ModuleCat.{u} R)).extRightOrthogonal 1) ↔
      ∀ ⦃M N : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        isGorensteinProjective (ChainComplex (ModuleCat.{u} R) ℤ) M →
        exactCyclesClass ((isGorensteinProjective (ModuleCat.{u} R)).extRightOrthogonal 1) N →
          Subsingleton (((HomotopyCategory.quotient _ _).obj M) ⟶
            ((HomotopyCategory.quotient _ _).obj N)) := by
  let L := isGorensteinProjective (ModuleCat.{u} R)
  let G := L.extRightOrthogonal 1
  have hLR : L (ModuleCat.of R R) := isGorensteinProjective_of_projective (ModuleCat.of R R)
  have hThm := subprojDom_termwiseClass_eq_exactCyclesClass_iff L G inferInstance hLR
  rw [← isGorensteinProjective_chainComplex_eq_termwiseClass,
    subprojDom_isGorensteinProjective (C := ChainComplex (ModuleCat.{u} R) ℤ),
    subprojDom_isGorensteinProjective (C := ModuleCat.{u} R)] at hThm
  exact ⟨fun hEq ↦ (hThm.mpr hEq).2, fun hHom ↦ hThm.mp ⟨rfl, hHom⟩⟩

/-- Positive-$\mathrm{Ext}$ formulation of
`gorensteinProjective_extRightOrthogonal_eq_exactCyclesClass_iff`. -/
theorem gorensteinProjective_posExtRightOrthogonal_eq_exactCyclesClass_iff :
    (isGorensteinProjective (ChainComplex (ModuleCat.{u} R) ℤ)).posExtRightOrthogonal =
        exactCyclesClass ((isGorensteinProjective (ModuleCat.{u} R)).posExtRightOrthogonal) ↔
      ∀ ⦃M N : ChainComplex (ModuleCat.{u} R) ℤ⦄,
        isGorensteinProjective (ChainComplex (ModuleCat.{u} R) ℤ) M →
        exactCyclesClass ((isGorensteinProjective (ModuleCat.{u} R)).posExtRightOrthogonal) N →
          Subsingleton (((HomotopyCategory.quotient _ _).obj M) ⟶
            ((HomotopyCategory.quotient _ _).obj N)) := by
  rw [← isGorensteinProjective_extRightOrthogonal_eq_posExtRightOrthogonal,
    ← isGorensteinProjective_extRightOrthogonal_eq_posExtRightOrthogonal]
  exact gorensteinProjective_extRightOrthogonal_eq_exactCyclesClass_iff

end ChainComplexGorensteinProjective

end GorensteinProjectives

/-! ### 3. Bounded, Bounded-Below, and DG Classes of Complexes -/

section BoundedAndDgClasses

variable {R : Type u} [Ring R]

/-- When `L = isProjective (ModuleCat.{u} R)`, `dgClass L` coincides with classical DG-projective
chain complexes: termwise projective complexes `X` such that `homBullet X E` is exact for every
exact complex `E`. -/
theorem dgClass_isProjective_iff (X : ChainComplex (ModuleCat.{u} R) ℤ) :
    dgClass (isProjective (ModuleCat.{u} R)) X ↔
      (∀ n : ℤ, Projective (X.X n)) ∧
        ∀ ⦃E : ChainComplex (ModuleCat.{u} R) ℤ⦄, E.Acyclic → (homBullet X E).Acyclic := by
  rw [dgClass_iff, subprojDom_isProjective]
  refine and_congr_right' (forall_congr' fun E ↦ imp_congr_left ?_)
  rw [exactCyclesClass_iff]
  exact ⟨fun ⟨hE, _⟩ ↦ hE, fun hE ↦ ⟨hE, fun _ ↦ trivial⟩⟩

/-- When `L = ⊤`, `dgClass ⊤` is the whole category `⊤` of chain complexes. -/
@[simp]
theorem dgClass_top : dgClass (⊤ : ObjectProperty (ModuleCat.{u} R)) = ⊤ := by
  ext X
  simp only [dgClass_iff, Pi.top_apply, Prop.top_eq_true, implies_true, true_and, iff_true]
  intro G hG
  rw [subprojDom_top, ← isProjective_chainComplex_eq_exactCyclesClass] at hG
  rw [homBullet_acyclic_iff]
  intro n g
  exact (FactorsThroughProjective.nonempty_homotopy_zero ⟨G, hG, g, 𝟙 G, Category.comp_id g⟩)

/-- Every bounded-below complex with terms in `L` belongs to `dgClass L`:
$\mathscr{C}^-(\mathcal{L}) \subseteq dg\widetilde{\mathcal{L}}$. -/
theorem boundedBelowTermwiseClass_le_dgClass (L : ObjectProperty (ModuleCat.{u} R)) :
    boundedBelowTermwiseClass L ≤ dgClass L := by
  intro X hX
  obtain ⟨hBelow, hTerm⟩ := boundedBelowTermwiseClass_iff.mp hX
  refine dgClass_iff.mpr ⟨hTerm, fun G hG ↦ (homBullet_acyclic_iff X G).mpr fun n g ↦ ?_⟩
  obtain ⟨hAcycG, hCycG⟩ := exactCyclesClass_iff.mp hG
  obtain ⟨h, _⟩ := exists_homotopy_factorsThroughClass_of_isBoundedBelow
    (isProjective (ModuleCat.{u} R))
    ((isBoundedBelow_chainShift_iff X n).mpr hBelow)
    hAcycG
    (isCovariantHomExact_isProjective_of_acyclic hAcycG)
    (fun k φ ↦ factorsThroughClass_isProjective_iff.mpr
      ((isSubprojective_iff_forall_factorsThroughProjective.mp
        ((subprojDom_iff.mp (hCycG k)) (hTerm (k - n)))) φ))
    g
  exact ⟨h⟩

/-- Inclusion `boundedTermwiseClass L ≤ dgClass L`. -/
theorem boundedTermwiseClass_le_dgClass (L : ObjectProperty (ModuleCat.{u} R)) :
    boundedTermwiseClass L ≤ dgClass L :=
  (boundedTermwiseClass_le_boundedBelowTermwiseClass L).trans
    (boundedBelowTermwiseClass_le_dgClass L)

/-- Helper: when `0, R ∈ L`, the subprojectivity domain of `boundedTermwiseClass L`,
`boundedBelowTermwiseClass L`, and `dgClass L` all equal `exactCyclesClass (subprojDom L)`. -/
private theorem subprojDom_sandwich_exactCyclesClass
    (L : ObjectProperty (ModuleCat.{u} R)) [L.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom (boundedTermwiseClass L) ≤ exactCyclesClass (subprojDom L) ∧
      exactCyclesClass (subprojDom L) ≤ subprojDom (dgClass L) := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · rw [subprojDom_iff] at hN
    refine exactCyclesClass_iff.mpr ⟨(acyclic_iff_forall_isSubprojective_sphereComplex_self N).mpr
      fun n ↦ hN (sphereComplex_mem_boundedTermwiseClass hZL0 hZL hLR n), fun n ↦ ?_⟩
    rw [subprojDom_iff]
    intro M₀ hM₀
    exact isSubprojective_cycles_of_chainShift_sphereComplex
      (hN (sphereComplex_mem_boundedTermwiseClass hZL0 hZL hM₀ n))
  · rw [subprojDom_iff]
    intro M hM
    obtain ⟨hTermM, hDgM⟩ := dgClass_iff.mp hM
    have hTermN : termwiseClass (subprojDom L) N :=
      exactCyclesClass_le_termwiseClass (subprojDom L) N hN
    have hSubDeg : ∀ n : ℤ, IsSubprojective (M.X n) (N.X (n + 1)) := fun n ↦
      (subprojDom_iff.mp (termwiseClass_iff.mp hTermN (n + 1))) (hTermM n)
    exact (isSubprojective_chainComplex_iff_homotopy hSubDeg).mpr
      ((homBullet_exactAt_zero_iff M N).mp (hDgM hN 0))

/-- For any isomorphism-closed class `L` containing `0` and `R`,
`subprojDom (boundedTermwiseClass L) = exactCyclesClass (subprojDom L)`. -/
theorem subprojDom_boundedTermwiseClass
    (L : ObjectProperty (ModuleCat.{u} R)) [L.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom (boundedTermwiseClass L) = exactCyclesClass (subprojDom L) := by
  obtain ⟨h1, h2⟩ := subprojDom_sandwich_exactCyclesClass L hL0 hLR
  exact le_antisymm h1 (h2.trans (subprojDom_antitone (boundedTermwiseClass_le_dgClass L)))

/-- For any isomorphism-closed class `L` containing `0` and `R`,
`subprojDom (boundedBelowTermwiseClass L) = exactCyclesClass (subprojDom L)`. -/
theorem subprojDom_boundedBelowTermwiseClass
    (L : ObjectProperty (ModuleCat.{u} R)) [L.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom (boundedBelowTermwiseClass L) = exactCyclesClass (subprojDom L) := by
  obtain ⟨h1, h2⟩ := subprojDom_sandwich_exactCyclesClass L hL0 hLR
  exact le_antisymm
    ((subprojDom_antitone (boundedTermwiseClass_le_boundedBelowTermwiseClass L)).trans h1)
    (h2.trans (subprojDom_antitone (boundedBelowTermwiseClass_le_dgClass L)))

/-- For any isomorphism-closed class `L` containing `0` and `R`,
`subprojDom (dgClass L) = exactCyclesClass (subprojDom L)`. -/
theorem subprojDom_dgClass
    (L : ObjectProperty (ModuleCat.{u} R)) [L.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom (dgClass L) = exactCyclesClass (subprojDom L) := by
  obtain ⟨h1, h2⟩ := subprojDom_sandwich_exactCyclesClass L hL0 hLR
  exact le_antisymm ((subprojDom_antitone (boundedTermwiseClass_le_dgClass L)).trans h1) h2

/-- Equivalence of `subprojDom L = G` and `subprojDom (boundedTermwiseClass L) = exactCyclesClass G`
when `0, R ∈ L`. -/
theorem subprojDom_boundedTermwiseClass_eq_exactCyclesClass_iff
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom L = G ↔ subprojDom (boundedTermwiseClass L) = exactCyclesClass G := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  refine ⟨fun h ↦ h ▸ subprojDom_boundedTermwiseClass L hL0 hLR,
    subprojDom_eq_of_subprojDom_class_eq_exactCyclesClass hL0
      ((boundedTermwiseClass_le_boundedBelowTermwiseClass L).trans
        (boundedBelowTermwiseClass_le_termwiseClass L))
      (fun _ hM₀ ↦ diskComplex_mem_boundedTermwiseClass hZL0 hZL hM₀ 0)⟩

/-- Equivalence of `subprojDom L = G` and
`subprojDom (boundedBelowTermwiseClass L) = exactCyclesClass G` when `0, R ∈ L`. -/
theorem subprojDom_boundedBelowTermwiseClass_eq_exactCyclesClass_iff
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom L = G ↔ subprojDom (boundedBelowTermwiseClass L) = exactCyclesClass G := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  refine ⟨fun h ↦ h ▸ subprojDom_boundedBelowTermwiseClass L hL0 hLR,
    subprojDom_eq_of_subprojDom_class_eq_exactCyclesClass hL0
      (boundedBelowTermwiseClass_le_termwiseClass L)
      (fun _ hM₀ ↦ boundedTermwiseClass_le_boundedBelowTermwiseClass L _
        (diskComplex_mem_boundedTermwiseClass hZL0 hZL hM₀ 0))⟩

/-- Equivalence of `subprojDom L = G` and `subprojDom (dgClass L) = exactCyclesClass G` when
`0, R ∈ L`. -/
theorem subprojDom_dgClass_eq_exactCyclesClass_iff
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    subprojDom L = G ↔ subprojDom (dgClass L) = exactCyclesClass G := by
  obtain ⟨Z_L, hZL0, hZL⟩ := hL0.exists_zero
  refine ⟨fun h ↦ h ▸ subprojDom_dgClass L hL0 hLR,
    subprojDom_eq_of_subprojDom_class_eq_exactCyclesClass hL0
      (dgClass_le_termwiseClass L)
      (fun _ hM₀ ↦ boundedTermwiseClass_le_dgClass L _
        (diskComplex_mem_boundedTermwiseClass hZL0 hZL hM₀ 0))⟩

/-- Four-way equivalence for isomorphism-closed module classes `L` and `G` with `0, R ∈ L`:
`subprojDom L = G` is equivalent to `subprojDom C = exactCyclesClass G` for each of
`C = boundedTermwiseClass L`, `C = boundedBelowTermwiseClass L`, and `C = dgClass L`. -/
theorem subprojDom_complexClasses_tfae
    (L G : ObjectProperty (ModuleCat.{u} R))
    [L.IsClosedUnderIsomorphisms] [G.IsClosedUnderIsomorphisms]
    (hL0 : L.ContainsZero) (hLR : L (ModuleCat.of R R)) :
    List.TFAE
      [subprojDom L = G,
       subprojDom (boundedTermwiseClass L) = exactCyclesClass G,
       subprojDom (boundedBelowTermwiseClass L) = exactCyclesClass G,
       subprojDom (dgClass L) = exactCyclesClass G] := by
  refine List.tfae_of_forall (b := subprojDom L = G) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (subprojDom_boundedTermwiseClass_eq_exactCyclesClass_iff L G hL0 hLR).symm
  · exact (subprojDom_boundedBelowTermwiseClass_eq_exactCyclesClass_iff L G hL0 hLR).symm
  · exact (subprojDom_dgClass_eq_exactCyclesClass_iff L G hL0 hLR).symm

end BoundedAndDgClasses

/-! ### 4. Characterizations of Flat, Exact, and Projective Chain Complexes -/

section FlatExactProjectiveCorollaries

variable {R : Type u} [Ring R]

/-- Helper rewriting `subprojDom C_cls F` into projective factorization of all morphisms out of
`C_cls`. -/
private theorem subprojDom_chainComplex_iff_factorsThroughProjective
    (C_cls : ObjectProperty (ChainComplex (ModuleCat.{u} R) ℤ))
    (F : ChainComplex (ModuleCat.{u} R) ℤ) :
    subprojDom C_cls F ↔
      ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, C_cls X →
        ∀ f : X ⟶ F, FactorsThroughProjective f := by
  rw [subprojDom_iff]
  exact forall₂_congr fun _ _ ↦ isSubprojective_iff_forall_factorsThroughProjective

/-- Characterization of flat chain complexes: `F` is exact with flat cycle modules if and only if
every chain map `X ⟶ F` factors through a projective chain complex whenever `X` is finitely
presentable, bounded below of finitely presented modules, or in `dgClass (fpModules R)`. -/
theorem flat_complex_tfae (F : ChainComplex (ModuleCat.{u} R) ℤ) :
    List.TFAE
      [F.Acyclic ∧ ∀ n : ℤ, Module.IsFlat R (F.cycles n),
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, IsFinitelyPresentable.{u} X →
         ∀ f : X ⟶ F, FactorsThroughProjective f,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, boundedBelowTermwiseClass (fpModules R) X →
         ∀ f : X ⟶ F, FactorsThroughProjective f,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, dgClass (fpModules R) X →
         ∀ f : X ⟶ F, FactorsThroughProjective f] := by
  have h0 : (fpModules R).ContainsZero :=
    ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _, zero_mem_fpModules R⟩
  have h1 : F.Acyclic ∧ (∀ n : ℤ, Module.IsFlat R (F.cycles n)) ↔
      exactCyclesClass (subprojDom (fpModules R)) F := by
    rw [subprojDom_fpModules R, exactCyclesClass_iff]
    exact and_congr_right' (forall_congr' fun _ ↦ flatModules_iff.symm)
  have h2 : (∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, IsFinitelyPresentable.{u} X →
      ∀ f : X ⟶ F, FactorsThroughProjective f) ↔
      exactCyclesClass (subprojDom (fpModules R)) F := by
    have heq := congrFun (fpComplexes_eq_boundedTermwiseClass R)
    rw [← subprojDom_boundedTermwiseClass (fpModules R) h0 (self_mem_fpModules R),
      subprojDom_chainComplex_iff_factorsThroughProjective]
    exact forall_congr' fun X ↦ imp_congr_left (by rw [← heq X, fpComplexes_iff])
  have h3 : (∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, boundedBelowTermwiseClass (fpModules R) X →
      ∀ f : X ⟶ F, FactorsThroughProjective f) ↔
      exactCyclesClass (subprojDom (fpModules R)) F := by
    rw [← subprojDom_boundedBelowTermwiseClass (fpModules R) h0 (self_mem_fpModules R),
      subprojDom_chainComplex_iff_factorsThroughProjective]
  have h4 : (∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, dgClass (fpModules R) X →
      ∀ f : X ⟶ F, FactorsThroughProjective f) ↔
      exactCyclesClass (subprojDom (fpModules R)) F := by
    rw [← subprojDom_dgClass (fpModules R) h0 (self_mem_fpModules R),
      subprojDom_chainComplex_iff_factorsThroughProjective]
  refine List.tfae_of_forall (b := exactCyclesClass (subprojDom (fpModules R)) F) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Characterization of exact chain complexes: `F` is exact if and only if every chain map
`X ⟶ F` factors through a projective chain complex whenever `X` is a bounded complex of projective
modules, a bounded-below complex of projective modules, or a DG-projective complex. -/
theorem acyclic_complex_tfae (F : ChainComplex (ModuleCat.{u} R) ℤ) :
    List.TFAE
      [F.Acyclic,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄,
         boundedTermwiseClass (isProjective (ModuleCat.{u} R)) X →
           ∀ f : X ⟶ F, FactorsThroughProjective f,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄,
         boundedBelowTermwiseClass (isProjective (ModuleCat.{u} R)) X →
           ∀ f : X ⟶ F, FactorsThroughProjective f,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄,
         dgClass (isProjective (ModuleCat.{u} R)) X →
           ∀ f : X ⟶ F, FactorsThroughProjective f] := by
  let L := isProjective (ModuleCat.{u} R)
  have h0 : L.ContainsZero :=
    ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)).projective⟩
  have hR : L (ModuleCat.of R R) := inferInstanceAs (Projective (ModuleCat.of R R))
  have hTop : exactCyclesClass (subprojDom L) F ↔ F.Acyclic := by
    rw [subprojDom_isProjective, exactCyclesClass_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ trivial⟩⟩
  refine List.tfae_of_forall (b := F.Acyclic) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · rw [← subprojDom_chainComplex_iff_factorsThroughProjective,
      subprojDom_boundedTermwiseClass L h0 hR, hTop]
  · rw [← subprojDom_chainComplex_iff_factorsThroughProjective,
      subprojDom_boundedBelowTermwiseClass L h0 hR, hTop]
  · rw [← subprojDom_chainComplex_iff_factorsThroughProjective,
      subprojDom_dgClass L h0 hR, hTop]

/-- Characterization of projective chain complexes: `F` is exact with projective cycle modules if
and only if every chain map `X ⟶ F` factors through a projective chain complex for all bounded `X`,
all bounded-below `X`, or all chain complexes `X`. -/
theorem projective_complex_tfae (F : ChainComplex (ModuleCat.{u} R) ℤ) :
    List.TFAE
      [F.Acyclic ∧ ∀ n : ℤ, Projective (F.cycles n),
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, IsBounded X →
         ∀ f : X ⟶ F, FactorsThroughProjective f,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, IsBoundedBelow X →
         ∀ f : X ⟶ F, FactorsThroughProjective f,
       ∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄ (f : X ⟶ F), FactorsThroughProjective f] := by
  let L : ObjectProperty (ModuleCat.{u} R) := ⊤
  have h0 : L.ContainsZero :=
    ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _, trivial⟩
  have hR : L (ModuleCat.of R R) := trivial
  have h1 : (F.Acyclic ∧ ∀ n : ℤ, Projective (F.cycles n)) ↔
      exactCyclesClass (subprojDom L) F := by
    rw [subprojDom_top, exactCyclesClass_iff]
  have h2 : (∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, IsBounded X →
      ∀ f : X ⟶ F, FactorsThroughProjective f) ↔
      exactCyclesClass (subprojDom L) F := by
    rw [← subprojDom_boundedTermwiseClass L h0 hR,
      subprojDom_chainComplex_iff_factorsThroughProjective]
    exact forall_congr' fun X ↦ imp_congr_left
      (by simp only [boundedTermwiseClass_iff, L, Pi.top_apply, Prop.top_eq_true, implies_true,
        and_true])
  have h3 : (∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄, IsBoundedBelow X →
      ∀ f : X ⟶ F, FactorsThroughProjective f) ↔
      exactCyclesClass (subprojDom L) F := by
    rw [← subprojDom_boundedBelowTermwiseClass L h0 hR,
      subprojDom_chainComplex_iff_factorsThroughProjective]
    exact forall_congr' fun X ↦ imp_congr_left
      (by simp only [boundedBelowTermwiseClass_iff, L, Pi.top_apply, Prop.top_eq_true, implies_true,
        and_true])
  have h4 : (∀ ⦃X : ChainComplex (ModuleCat.{u} R) ℤ⦄ (f : X ⟶ F), FactorsThroughProjective f) ↔
      exactCyclesClass (subprojDom L) F := by
    rw [← subprojDom_dgClass L h0 hR, dgClass_top,
      subprojDom_chainComplex_iff_factorsThroughProjective]
    exact forall_congr' fun _ ↦ (imp_iff_right trivial).symm
  refine List.tfae_of_forall (b := exactCyclesClass (subprojDom L) F) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end FlatExactProjectiveCorollaries

/-! ### 5. Non-Vacuity Witness Over `ZMod 4` -/

section ZMod4NonVacuity

private lemma zmod4_two_mul_two : ∀ x : ZMod 4, (2 : ZMod 4) * ((2 : ZMod 4) * x) = 0 := by decide

private lemma zmod4_ker_le_range :
    ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 → ∃ y : ZMod 4, (2 : ZMod 4) * y = x := by decide

private lemma zmod4_half_spec :
    ∀ r : ZMod 4, (2 : ZMod 4) * r = 0 →
      (2 : ZMod 4) * (if r = 2 then (1 : ZMod 4) else 0) = r := by decide

private lemma zmod4_span_two_iff :
    ∀ x : ZMod 4, (∃ a : ZMod 4, a * 2 = x) ↔ (2 : ZMod 4) * x = 0 := by decide

private lemma zmod4_mul_two_of_two_mul :
    ∀ r : ZMod 4, (2 : ZMod 4) * r = 0 → r * 2 = 0 := by decide

private abbrev zmod4MulTwo : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
  ModuleCat.ofHom ((2 : ZMod 4) • LinearMap.id)

/-- Periodic cochain complex `... ⟶ ZMod 4 --(*2)--> ZMod 4 --(*2)--> ZMod 4 ⟶ ...`. -/
private abbrev zmod4PeriodicComplex : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ where
  X _ := ModuleCat.of (ZMod 4) (ZMod 4)
  d i j := if i + 1 = j then zmod4MulTwo else 0
  shape i j hij := ite_eq_right (by simpa [ComplexShape.up_Rel] using hij)
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
    have hjk' : j + 1 = k := by simpa [ComplexShape.up_Rel] using hjk
    rw [ite_eq_left hij', ite_eq_left hjk']
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ zmod4_two_mul_two x

private theorem isTotallyAcyclicProjective_zmod4PeriodicComplex :
    zmod4PeriodicComplex.IsTotallyAcyclicProjective := by
  have hAcyc : zmod4PeriodicComplex.Acyclic := fun n ↦ by
    rw [zmod4PeriodicComplex.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff_ker_sub_range]
    have hd1 : (zmod4PeriodicComplex.sc' (n - 1) n (n + 1)).f = zmod4MulTwo :=
      ite_eq_left (by omega)
    have hd2 : (zmod4PeriodicComplex.sc' (n - 1) n (n + 1)).g = zmod4MulTwo :=
      ite_eq_left rfl
    intro (x : ZMod 4) hx
    have hx' : (2 : ZMod 4) * x = 0 := by
      rw [hd2] at hx; exact hx
    obtain ⟨y, hy⟩ := zmod4_ker_le_range x hx'
    rw [hd1]
    exact ⟨y, hy⟩
  refine CochainComplex.isTotallyAcyclicProjective_iff_factor.mpr
    ⟨fun _ ↦ inferInstanceAs (Projective (ModuleCat.of (ZMod 4) (ZMod 4))), hAcyc,
      fun i j hij Q hQ φ hφ ↦ ?_⟩
  subst hij
  have hd_prev : zmod4PeriodicComplex.d (i - 1) i = zmod4MulTwo := ite_eq_left (by omega)
  have hd_curr : zmod4PeriodicComplex.d i (i + 1) = zmod4MulTwo := ite_eq_left rfl
  rw [hd_prev] at hφ
  rw [hd_curr]
  have hq2 : (2 : ZMod 4) • φ.hom (1 : ZMod 4) = 0 := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hφ) (1 : ZMod 4)
    change φ.hom ((2 : ZMod 4) • (1 : ZMod 4)) = 0 at h1
    rwa [map_smul] at h1
  have hQMod : Module.Projective (ZMod 4) Q := ModuleCat.projective_of_module_projective Q
  obtain ⟨s, hs⟩ := Module.projective_def.mp hQMod
  let f : Q →₀ ZMod 4 := s (φ.hom (1 : ZMod 4))
  have hf2 : (2 : ZMod 4) • f = 0 := by
    dsimp [f]; rw [← map_smul, hq2, map_zero]
  let half : ZMod 4 → ZMod 4 := fun r ↦ if r = 2 then 1 else 0
  let f' : Q →₀ ZMod 4 := f.mapRange half (by decide)
  have hf' : (2 : ZMod 4) • f' = f := by
    ext x
    have hx : (2 : ZMod 4) * f x = 0 := by
      simpa using DFunLike.congr_fun hf2 x
    exact zmod4_half_spec (f x) hx
  let q' : Q := Finsupp.linearCombination (ZMod 4) id f'
  have hq' : (2 : ZMod 4) • q' = φ.hom (1 : ZMod 4) := by
    dsimp [q']
    rw [← map_smul, hf']
    exact hs (φ.hom (1 : ZMod 4))
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 4) Q q'), ?_⟩
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : ZMod 4) ↦ ?_
  change ((2 : ZMod 4) • x) • q' = φ.hom x
  rw [smul_eq_mul, mul_comm, mul_smul, hq', ← map_smul, smul_eq_mul, mul_one]

/-- The principal ideal `(2) ≤ ZMod 4` as an object of `ModuleCat.{0} (ZMod 4)`. -/
def zmod4IdealTwo : ModuleCat.{0} (ZMod 4) :=
  ModuleCat.of (ZMod 4) (Submodule.span (ZMod 4) {(2 : ZMod 4)})

/-- Unfolding identity for `zmod4IdealTwo`. -/
theorem zmod4IdealTwo_def :
    zmod4IdealTwo = ModuleCat.of (ZMod 4) (Submodule.span (ZMod 4) {(2 : ZMod 4)}) := by
  rfl

private def zmod4IdealTwoIsoCycles : zmod4IdealTwo ≅ zmod4PeriodicComplex.cycles 0 := by
  let I₂ := Submodule.span (ZMod 4) {(2 : ZMod 4)}
  have hmem (x : ZMod 4) : x ∈ I₂ ↔ (2 : ZMod 4) * x = 0 := by
    rw [Submodule.mem_span_singleton]
    exact zmod4_span_two_iff x
  have hd0 : (ModuleCat.ofHom I₂.subtype : zmod4IdealTwo ⟶ zmod4PeriodicComplex.X 0) ≫
      zmod4PeriodicComplex.d 0 1 = 0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, hx⟩ ↦ (hmem x).mp hx
  let u : zmod4IdealTwo ⟶ zmod4PeriodicComplex.cycles 0 :=
    zmod4PeriodicComplex.liftCycles (ModuleCat.ofHom I₂.subtype) 1 (by simp) hd0
  have hu_comp : u ≫ zmod4PeriodicComplex.iCycles 0 = ModuleCat.ofHom I₂.subtype :=
    zmod4PeriodicComplex.liftCycles_i (ModuleCat.ofHom I₂.subtype) 1 (by simp) hd0
  have hu_inj : Function.Injective u.hom := fun a b hab ↦ by
    have hsub : (u ≫ zmod4PeriodicComplex.iCycles 0).hom a =
        (u ≫ zmod4PeriodicComplex.iCycles 0).hom b := by simp [hab]
    rw [hu_comp] at hsub
    exact Subtype.ext hsub
  have hu_surj : Function.Surjective u.hom := fun z ↦ by
    let x : ZMod 4 := (zmod4PeriodicComplex.iCycles 0).hom z
    have hx0 : (2 : ZMod 4) * x = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (zmod4PeriodicComplex.iCycles_d 0 1)) z
    let a : zmod4IdealTwo := ⟨x, (hmem x).mpr hx0⟩
    refine ⟨a, ?_⟩
    have hinj : Function.Injective (zmod4PeriodicComplex.iCycles 0).hom :=
      (ModuleCat.mono_iff_injective (zmod4PeriodicComplex.iCycles 0)).mp inferInstance
    apply hinj
    change (u ≫ zmod4PeriodicComplex.iCycles 0).hom a = (zmod4PeriodicComplex.iCycles 0).hom z
    rw [hu_comp]
    rfl
  have : IsIso u := (ConcreteCategory.isIso_iff_bijective u).mpr ⟨hu_inj, hu_surj⟩
  exact asIso u

/-- Over `ZMod 4`, the ideal `zmod4IdealTwo` is Gorenstein projective. -/
theorem isGorensteinProjective_zmod4IdealTwo :
    isGorensteinProjective (ModuleCat.{0} (ZMod 4)) zmod4IdealTwo :=
  (isGorensteinProjective_iff _).mpr
    ⟨zmod4PeriodicComplex, isTotallyAcyclicProjective_zmod4PeriodicComplex,
      ⟨zmod4IdealTwoIsoCycles.symm⟩⟩

/-- Over `ZMod 4`, the ideal `zmod4IdealTwo` is not projective. -/
theorem not_projective_zmod4IdealTwo : ¬ Projective zmod4IdealTwo := by
  intro hProj
  let e₀ : zmod4IdealTwo := ⟨(2 : ZMod 4), Submodule.mem_span_singleton_self (2 : ZMod 4)⟩
  have he₀_two : (2 : ZMod 4) • e₀ = 0 := Subtype.ext (by decide)
  let π : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ zmod4IdealTwo :=
    ModuleCat.ofHom
      { toFun r := ⟨r * 2, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
        map_add' a b := Subtype.ext (by dsimp; ring)
        map_smul' a b := Subtype.ext (by change (a * b) * 2 = a * (b * 2); ring) }
  have hπ_surj : Function.Surjective π.hom := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨r, rfl⟩
  have hEpi : Epi π := (ModuleCat.epi_iff_surjective π).mpr hπ_surj
  let σ : zmod4IdealTwo ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
    Projective.factorThru (𝟙 zmod4IdealTwo) π
  have hσ : σ ≫ π = 𝟙 zmod4IdealTwo := Projective.factorThru_comp (𝟙 zmod4IdealTwo) π
  let r : ZMod 4 := σ.hom e₀
  have hr2 : r * 2 = 0 := by
    have h1 : (2 : ZMod 4) * r = 0 := by
      change (2 : ZMod 4) • σ.hom e₀ = 0
      rw [← map_smul, he₀_two, map_zero]
    exact zmod4_mul_two_of_two_mul r h1
  have hr_eq : r * 2 = 2 :=
    congrArg Subtype.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hσ) e₀)
  have : (0 : ZMod 4) = 2 := hr2.symm.trans hr_eq
  revert this; decide

/-- The sphere complex `sphereComplex zmod4IdealTwo` is Gorenstein projective in
`ChainComplex (ModuleCat.{0} (ZMod 4)) ℤ`. -/
theorem isGorensteinProjective_sphereComplex_zmod4IdealTwo :
    isGorensteinProjective (ChainComplex (ModuleCat.{0} (ZMod 4)) ℤ)
      (sphereComplex zmod4IdealTwo) := by
  rw [isGorensteinProjective_chainComplex_eq_termwiseClass, termwiseClass_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    exact (isGorensteinProjective (ModuleCat.{0} (ZMod 4))).prop_of_iso
      (sphereComplexXIsoZero zmod4IdealTwo).symm isGorensteinProjective_zmod4IdealTwo
  · have := (isZero_sphereComplex_X zmod4IdealTwo n hn).projective
    exact isGorensteinProjective_of_projective _

/-- The sphere complex `sphereComplex zmod4IdealTwo` belongs to
`dgClass (isGorensteinProjective (ModuleCat.{0} (ZMod 4)))`. -/
theorem mem_dgClass_sphereComplex_zmod4IdealTwo :
    dgClass (isGorensteinProjective (ModuleCat.{0} (ZMod 4)))
      (sphereComplex zmod4IdealTwo) := by
  apply boundedTermwiseClass_le_dgClass
  refine boundedTermwiseClass_iff.mpr ⟨isBounded_sphereComplex zmod4IdealTwo, ?_⟩
  exact termwiseClass_iff.mp
    (isGorensteinProjective_chainComplex_eq_termwiseClass (R := ZMod 4) ▸
      isGorensteinProjective_sphereComplex_zmod4IdealTwo)

/-- The sphere complex `sphereComplex zmod4IdealTwo` is not a projective chain complex, witnessing
that Gorenstein-projective chain complexes and `dgClass (isGorensteinProjective _)` strictly extend
projective chain complexes. -/
theorem not_projective_sphereComplex_zmod4IdealTwo :
    ¬ Projective (sphereComplex zmod4IdealTwo) := by
  intro hProj
  have hProj0 : Projective ((sphereComplex zmod4IdealTwo).X 0) :=
    ((projective_chainComplex_iff_contractible_and_projective_X _).mp hProj).2 0
  exact not_projective_zmod4IdealTwo
    (Projective.of_iso (sphereComplexXIsoZero zmod4IdealTwo) hProj0)

end ZMod4NonVacuity

end Papers.arxiv_2203_01067
