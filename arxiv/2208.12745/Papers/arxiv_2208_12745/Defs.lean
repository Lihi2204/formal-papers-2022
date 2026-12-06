module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Advances in
   the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew Field",
   arXiv:2208.12745 (v1), https://arxiv.org/abs/2208.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.DesarguesPlane
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Configuration.LeftAffinePlane
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Core Definitions and Preliminaries for `arXiv:2208.12745v1`

Formalizes Sections 2.1–2.3 and the core ratio definitions of Sections 3.1–3.2 of Zaka and
Peters, *Advances in the Geometry of the Ratio of Linear Points in the Desargues Affine Plane
Skew Field* (`arXiv:2208.12745v1`,
`Paper.1.Ratio.22.August.2022.tex`), under standard Lean axioms.

## Main declarations

- Section 2.1: `Papers.arxiv_2208_12745.isDesarguesianTriple`,
  `Papers.arxiv_2208_12745.euclideanAffinePlane_isDesarguesian`,
  `Papers.arxiv_2208_12745.euclidean_homothetic_triangles_example`.
- Section 2.2: `Papers.arxiv_2208_12745.lineAdd_algorithm_iff`,
  `Papers.arxiv_2208_12745.lineMul_algorithm_iff`.
- Section 2.3: `Papers.arxiv_2208_12745.skewCenter`, `Papers.arxiv_2208_12745.skewCenterField`,
  `Papers.arxiv_2208_12745.skewCentralizer`,
  `Papers.arxiv_2208_12745.quaternion_centralizer_noncomm`,
  `Papers.arxiv_2208_12745.conjClass`,
  `Papers.arxiv_2208_12745.conjClass_eq_singleton_of_mem_skewCenter`.
- Section 3.1–3.2: `Papers.arxiv_2208_12745.ratio2`, `Papers.arxiv_2208_12745.ratio2Map`,
  `Papers.arxiv_2208_12745.ratio2Set`, `Papers.arxiv_2208_12745.ratio3`,
  `Papers.arxiv_2208_12745.ratio3Map`, `Papers.arxiv_2208_12745.ratio3Set`.
- Section 4: `Papers.arxiv_2208_12745.CombinatorialDyckPolygon`.

## Source correspondence

- `Paper.1.Ratio.22.August.2022.tex` Section 2.1 (L112–161), Section 2.2 (L163–198),
  Section 2.3 (L203–243), Section 3.1 Definition 2 (L264, L404, L444),
  Section 3.2 Definition 3 (L595, L783, L979), and Section 4 Definition 4 (L1161).
-/

public section

namespace Papers.arxiv_2208_12745

open Configuration

section Section21DesarguesPlane

/-- Notation (Section 2.1): two vertex triples `(A, B, C)` and `(A', B', C')` with specified
joining lines are called *Desarguesian* when they satisfy Desargues' configuration conditions. -/
def isDesarguesianTriple {P L : Type*} [Membership P L]
    (A B C A' B' C' : P) (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) : Prop :=
  IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C'

/-- Definitional unfolding of `isDesarguesianTriple`. -/
lemma isDesarguesianTriple_def {P L : Type*} [Membership P L]
    (A B C A' B' C' : P) (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) :
    isDesarguesianTriple A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' =
      IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' := by
  unfold isDesarguesianTriple; rfl

/-- Example (Section 2.1): the Euclidean coordinate plane `(ℝ × ℝ, AffinePlaneLine ℝ)` is a
Desarguesian affine plane. -/
theorem euclideanAffinePlane_isDesarguesian : IsDesarguesian (ℝ × ℝ) (AffinePlaneLine ℝ) :=
  isDesarguesian_coord ℝ

private lemma coord_lineOf_mem_iff {x y z : ℝ × ℝ} (h : x ≠ y) :
    z ∈ lineOf (AffinePlaneLine ℝ) h ↔
      ∃ t : ℝ, z = (x.1 + t * (y.1 - x.1), x.2 + t * (y.2 - x.2)) := by
  let e := leftAffineIsoCoord ℝ
  have he_pt : ∀ p : ℝ × ℝ, e.pointEquiv p = p := fun p ↦ by
    rw [leftAffineIsoCoord_pointEquiv]; rfl
  have hv : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  have hL : e.lineEquiv (LeftAffineLine.mkDir x (y - x) hv) = lineOf (AffinePlaneLine ℝ) h := by
    apply eq_lineOf (h := h)
    · have h0 : e.pointEquiv x ∈ e.lineEquiv (LeftAffineLine.mkDir x (y - x) hv) :=
        e.mem_iff.mpr ((LeftAffineLine.mem_mkDir _).mpr ⟨0, by simp⟩)
      rwa [he_pt x] at h0
    · have h1 : e.pointEquiv y ∈ e.lineEquiv (LeftAffineLine.mkDir x (y - x) hv) :=
        e.mem_iff.mpr ((LeftAffineLine.mem_mkDir _).mpr ⟨1, by simp⟩)
      rwa [he_pt y] at h1
  rw [← hL]
  calc z ∈ e.lineEquiv (LeftAffineLine.mkDir x (y - x) hv)
      ↔ e.pointEquiv z ∈ e.lineEquiv (LeftAffineLine.mkDir x (y - x) hv) := by rw [he_pt z]
    _ ↔ z ∈ LeftAffineLine.mkDir x (y - x) hv := e.mem_iff
    _ ↔ ∃ t : ℝ, z = (x.1 + t * (y.1 - x.1), x.2 + t * (y.2 - x.2)) := by
        rw [LeftAffineLine.mem_mkDir]
        simp [Prod.fst_sub, Prod.snd_sub]

private lemma coord_lineOf_parallel_dir {a b c d : ℝ × ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (k : ℝ) (hk : k ≠ 0) (hd : d - c = (k * (b.1 - a.1), k * (b.2 - a.2))) :
    Parallel (ℝ × ℝ) (lineOf (AffinePlaneLine ℝ) hab) (lineOf (AffinePlaneLine ℝ) hcd) := by
  let e := leftAffineIsoCoord ℝ
  have he_pt : ∀ p : ℝ × ℝ, e.pointEquiv p = p := fun p ↦ by
    rw [leftAffineIsoCoord_pointEquiv]; rfl
  have hl1 : e.lineEquiv (lineOf (LeftAffineLine ℝ) hab) = lineOf (AffinePlaneLine ℝ) hab := by
    apply eq_lineOf (h := hab)
    · have ha : e.pointEquiv a ∈ e.lineEquiv (lineOf (LeftAffineLine ℝ) hab) :=
        e.mem_iff.mpr (mem_lineOf_left hab)
      rwa [he_pt a] at ha
    · have hb : e.pointEquiv b ∈ e.lineEquiv (lineOf (LeftAffineLine ℝ) hab) :=
        e.mem_iff.mpr (mem_lineOf_right hab)
      rwa [he_pt b] at hb
  have hl2 : e.lineEquiv (lineOf (LeftAffineLine ℝ) hcd) = lineOf (AffinePlaneLine ℝ) hcd := by
    apply eq_lineOf (h := hcd)
    · have hc : e.pointEquiv c ∈ e.lineEquiv (lineOf (LeftAffineLine ℝ) hcd) :=
        e.mem_iff.mpr (mem_lineOf_left hcd)
      rwa [he_pt c] at hc
    · have hd' : e.pointEquiv d ∈ e.lineEquiv (lineOf (LeftAffineLine ℝ) hcd) :=
        e.mem_iff.mpr (mem_lineOf_right hcd)
      rwa [he_pt d] at hd'
  rw [← hl1, ← hl2, e.parallel_iff]
  have hL1 : lineOf (LeftAffineLine ℝ) hab =
      LeftAffineLine.mkDir a (b - a) (sub_ne_zero.mpr hab.symm) :=
    (eq_lineOf (h := hab) ((LeftAffineLine.mem_mkDir _).mpr ⟨0, by simp⟩)
      ((LeftAffineLine.mem_mkDir _).mpr ⟨1, by simp⟩)).symm
  have hL2 : lineOf (LeftAffineLine ℝ) hcd =
      LeftAffineLine.mkDir c (d - c) (sub_ne_zero.mpr hcd.symm) :=
    (eq_lineOf (h := hcd) ((LeftAffineLine.mem_mkDir _).mpr ⟨0, by simp⟩)
      ((LeftAffineLine.mem_mkDir _).mpr ⟨1, by simp⟩)).symm
  rw [hL1, hL2]
  by_cases hpar : Parallel (ℝ × ℝ)
      (LeftAffineLine.mkDir a (b - a) (sub_ne_zero.mpr hab.symm))
      (LeftAffineLine.mkDir c (d - c) (sub_ne_zero.mpr hcd.symm))
  · exact hpar
  · exfalso
    have hex : ∃ p : ℝ × ℝ, p ∈ LeftAffineLine.mkDir a (b - a) (sub_ne_zero.mpr hab.symm) ∧
        p ∈ LeftAffineLine.mkDir c (d - c) (sub_ne_zero.mpr hcd.symm) := by
      by_contra hnone
      apply hpar
      exact Or.inr fun p hp ↦ hnone ⟨p, hp⟩
    rcases hex with ⟨p, hp1, hp2⟩
    rw [LeftAffineLine.mem_mkDir] at hp1 hp2
    rcases hp1 with ⟨t1, ht1⟩
    rcases hp2 with ⟨t2, ht2⟩
    have hdx := congrArg Prod.fst hd
    have hdy := congrArg Prod.snd hd
    have hpx := congrArg Prod.fst (ht1.symm.trans ht2)
    have hpy := congrArg Prod.snd (ht1.symm.trans ht2)
    dsimp at hdx hdy hpx hpy
    rw [hdx] at hpx
    rw [hdy] at hpy
    have hc1 : c.1 = a.1 + t1 * (b.1 - a.1) - t2 * (k * (b.1 - a.1)) := by linarith
    have hc2 : c.2 = a.2 + t1 * (b.2 - a.2) - t2 * (k * (b.2 - a.2)) := by linarith
    exact hpar (Or.inl (by
      apply SetLike.ext
      intro q
      rw [LeftAffineLine.mem_mkDir, LeftAffineLine.mem_mkDir]
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨(s - t1) * k⁻¹ + t2, Prod.ext ?_ ?_⟩
        · dsimp; rw [hdx, hc1]; field_simp [hk]; ring
        · dsimp; rw [hdy, hc2]; field_simp [hk]; ring
      · rintro ⟨s, rfl⟩
        refine ⟨t1 + (s - t2) * k, Prod.ext ?_ ?_⟩
        · dsimp; rw [hdx, hc1]; ring
        · dsimp; rw [hdy, hc2]; ring))

/-- Example (Section 2.1): concrete homothetic triangles `△ ABC` and `△ A'B'C'` in the Euclidean
plane `(ℝ × ℝ, AffinePlaneLine ℝ)` whose perspective trace lines meet at `(0, 0)` and whose
sides `AC` and `A'C'` are parallel, illustrating Desargues' axiom. -/
theorem euclidean_homothetic_triangles_example :
    ∃ (A B C A' B' C' : ℝ × ℝ)
      (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : AffinePlaneLine ℝ),
      IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' ∧
        Parallel (ℝ × ℝ) lAC lA'C' := by
  let A : ℝ × ℝ := (1, 0)
  let B : ℝ × ℝ := (2, 1)
  let C : ℝ × ℝ := (0, 1)
  let A' : ℝ × ℝ := (2, 0)
  let B' : ℝ × ℝ := (4, 2)
  let C' : ℝ × ℝ := (0, 2)
  have hAC : A ≠ C := by simp [A, C]
  have hA'C' : A' ≠ C' := by simp [A', C']
  have hAB : A ≠ B := by simp [A, B]
  have hA'B' : A' ≠ B' := by simp [A', B']
  have hBC : B ≠ C := by simp [B, C]
  have hB'C' : B' ≠ C' := by simp [B', C']
  have hAA' : A ≠ A' := by simp [A, A']
  have hBB' : B ≠ B' := by simp [B, B']
  have hCC' : C ≠ C' := by simp [C, C']
  let lAA' := lineOf (AffinePlaneLine ℝ) hAA'
  let lBB' := lineOf (AffinePlaneLine ℝ) hBB'
  let lCC' := lineOf (AffinePlaneLine ℝ) hCC'
  let lAB := lineOf (AffinePlaneLine ℝ) hAB
  let lA'B' := lineOf (AffinePlaneLine ℝ) hA'B'
  let lBC := lineOf (AffinePlaneLine ℝ) hBC
  let lB'C' := lineOf (AffinePlaneLine ℝ) hB'C'
  let lAC := lineOf (AffinePlaneLine ℝ) hAC
  let lA'C' := lineOf (AffinePlaneLine ℝ) hA'C'
  have hpar_AB : Parallel (ℝ × ℝ) lAB lA'B' :=
    coord_lineOf_parallel_dir hAB hA'B' 2 (by norm_num) (Prod.ext (by norm_num) (by norm_num))
  have hpar_BC : Parallel (ℝ × ℝ) lBC lB'C' :=
    coord_lineOf_parallel_dir hBC hB'C' 2 (by norm_num) (Prod.ext (by norm_num) (by norm_num))
  have hdet : ∀ {a b : ℝ × ℝ} (hab : a ≠ b) {l : AffinePlaneLine ℝ} {p : ℝ × ℝ},
      p ∈ l → (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) ≠ 0 →
      lineOf (AffinePlaneLine ℝ) hab ≠ l := by
    intro a b hab l p hp hd heq
    obtain ⟨t, ht⟩ := (coord_lineOf_mem_iff hab).mp (heq ▸ hp)
    have hx := congrArg Prod.fst ht
    have hy := congrArg Prod.snd ht
    dsimp at hx hy
    apply hd
    rw [hx, hy]
    ring
  have hlAB_ne : lAB ≠ lA'B' := hdet hAB (mem_lineOf_left hA'B') (by dsimp [A, B, A']; norm_num)
  have hlBC_ne : lBC ≠ lB'C' := hdet hBC (mem_lineOf_left hB'C') (by dsimp [B, C, B']; norm_num)
  have hAA'_ne_BB' : lAA' ≠ lBB' :=
    hdet hAA' (mem_lineOf_left hBB') (by dsimp [A, A', B]; norm_num)
  have hAA'_ne_CC' : lAA' ≠ lCC' :=
    hdet hAA' (mem_lineOf_left hCC') (by dsimp [A, A', C]; norm_num)
  have hAA'_ne_AC : lAA' ≠ lAC :=
    hdet hAA' (mem_lineOf_right hAC) (by dsimp [A, A', C]; norm_num)
  have hAA'_ne_A'C' : lAA' ≠ lA'C' :=
    hdet hAA' (mem_lineOf_right hA'C') (by dsimp [A, A', C']; norm_num)
  have hBB'_ne_CC' : lBB' ≠ lCC' :=
    hdet hBB' (mem_lineOf_left hCC') (by dsimp [B, B', C]; norm_num)
  have hBB'_ne_AC : lBB' ≠ lAC :=
    (hdet hAC (mem_lineOf_left hBB') (by dsimp [A, C, B]; norm_num)).symm
  have hBB'_ne_A'C' : lBB' ≠ lA'C' :=
    (hdet hA'C' (mem_lineOf_left hBB') (by dsimp [A', C', B]; norm_num)).symm
  have hCC'_ne_AC : lCC' ≠ lAC :=
    (hdet hAC (mem_lineOf_right hCC') (by dsimp [A, C, C']; norm_num)).symm
  have hCC'_ne_A'C' : lCC' ≠ lA'C' :=
    (hdet hA'C' (mem_lineOf_left hCC') (by dsimp [A', C', C]; norm_num)).symm
  have hAC_ne_A'C' : lAC ≠ lA'C' :=
    hdet hAC (mem_lineOf_left hA'C') (by dsimp [A, C, A']; norm_num)
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ lAA' ∧ ((0 : ℝ), (0 : ℝ)) ∈ lBB' ∧
      ((0 : ℝ), (0 : ℝ)) ∈ lCC' := by
    refine ⟨(coord_lineOf_mem_iff hAA').mpr ⟨-1, by dsimp [A, A']; norm_num⟩,
      (coord_lineOf_mem_iff hBB').mpr ⟨-1, by dsimp [B, B']; norm_num⟩,
      (coord_lineOf_mem_iff hCC').mpr ⟨-1, by dsimp [C, C']; norm_num⟩⟩
  have hcfg : IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' := by
    rw [isDesarguesConfig_def]
    refine ⟨⟨mem_lineOf_left _, mem_lineOf_right _⟩, ⟨mem_lineOf_left _, mem_lineOf_right _⟩,
      ⟨mem_lineOf_left _, mem_lineOf_right _⟩, ⟨mem_lineOf_left _, mem_lineOf_right _⟩,
      ⟨mem_lineOf_left _, mem_lineOf_right _⟩, ⟨mem_lineOf_left _, mem_lineOf_right _⟩,
      ⟨mem_lineOf_left _, mem_lineOf_right _⟩, ⟨mem_lineOf_left _, mem_lineOf_right _⟩,
      ⟨mem_lineOf_left _, mem_lineOf_right _⟩, hAC, hA'C', hlAB_ne, hlBC_ne, ?_,
      hpar_AB, hpar_BC, Or.inr ⟨(0, 0), hp0⟩⟩
    simp [List.pairwise_cons, hAA'_ne_BB', hAA'_ne_CC', hAA'_ne_AC, hAA'_ne_A'C',
      hBB'_ne_CC', hBB'_ne_AC, hBB'_ne_A'C', hCC'_ne_AC, hCC'_ne_A'C', hAC_ne_A'C']
  exact ⟨A, B, C, A', B', C', lAA', lBB', lCC', lAB, lA'B', lBC, lB'C', lAC, lA'C',
    hcfg, IsDesarguesian.desargues hcfg⟩

end Section21DesarguesPlane

section Section22LineAlgorithms

/-- Addition Algorithm (Section 2.2): `C` is the geometric sum `A + B` on `lineOf L hOI` with
auxiliary point `B₁ ∉ lineOf L hOI` if and only if the intersection `P₁` of the parallel to `ℓ^{OI}`
through `B₁` and the parallel to `ℓ^{OB₁}` through `A` satisfies that `C` lies on the line through
`P₁` parallel to `ℓ^{BB₁}`. -/
theorem lineAdd_algorithm_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) :
    C = AffinePlane.lineAdd hOI hB₁ A B ↔
      ∃ P₁ : P, P₁ ∈ parallelThrough B₁ (directionOf P (lineOf L hOI)) ∧
        P₁ ∈ parallelThrough A.1
          (directionOf P (lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)))) ∧
        C.1 ∈ parallelThrough P₁
          (directionOf P (lineOf L (show B.1 ≠ B₁ from fun e ↦ hB₁ (e ▸ B.2)))) :=
  AffinePlane.eq_lineAdd_iff hOI hB₁ A B C

/-- Multiplication Algorithm (Section 2.2): `C` is the geometric product `A · B` on `lineOf L hOI`
with auxiliary point `B₁ ∉ lineOf L hOI` if and only if the intersection `P₁` of the parallel to
`ℓ^{IB₁}` through `A` and `ℓ^{OB₁}` satisfies that `C` lies on the line through `P₁` parallel to
`ℓ^{BB₁}`. -/
theorem lineMul_algorithm_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) :
    C = AffinePlane.lineMul hOI hB₁ A B ↔
      ∃ P₁ : P, P₁ ∈ parallelThrough A.1
          (directionOf P (lineOf L (show I ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)))) ∧
        P₁ ∈ lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)) ∧
        C.1 ∈ parallelThrough P₁
          (directionOf P (lineOf L (show B.1 ≠ B₁ from fun e ↦ hB₁ (e ▸ B.2)))) :=
  AffinePlane.eq_lineMul_iff hOI hB₁ A B C

end Section22LineAlgorithms

section Section23SkewFieldCenters

/-- The center `z[K] = {k ∈ K | ∀ a ∈ K, a * k = k * a}` of a skew field `K`, bundled as a
commutative `Subfield K` (Section 2.3). -/
def skewCenter (K : Type*) [DivisionRing K] : Subfield K :=
  (Subring.center K).toSubfield fun _ hx ↦ Set.inv_mem_center hx

/-- Membership in `skewCenter K` characterizes elements commuting with every element of `K`. -/
@[simp] lemma mem_skewCenter_iff {K : Type*} [DivisionRing K] {z : K} :
    z ∈ skewCenter K ↔ ∀ a : K, a * z = z * a := by
  change z ∈ Subring.center K ↔ ∀ a : K, a * z = z * a
  exact Subring.mem_center_iff

/-- `0` belongs to `skewCenter K`. -/
lemma skewCenter_zero_mem (K : Type*) [DivisionRing K] : (0 : K) ∈ skewCenter K :=
  (skewCenter K).zero_mem

/-- `1` belongs to `skewCenter K`. -/
lemma skewCenter_one_mem (K : Type*) [DivisionRing K] : (1 : K) ∈ skewCenter K :=
  (skewCenter K).one_mem

/-- `skewCenter K` is closed under subtraction. -/
lemma skewCenter_sub_mem {K : Type*} [DivisionRing K] {a b : K}
    (ha : a ∈ skewCenter K) (hb : b ∈ skewCenter K) : a - b ∈ skewCenter K :=
  (skewCenter K).sub_mem ha hb

/-- `skewCenter K` is closed under multiplication. -/
lemma skewCenter_mul_mem {K : Type*} [DivisionRing K] {a b : K}
    (ha : a ∈ skewCenter K) (hb : b ∈ skewCenter K) : a * b ∈ skewCenter K :=
  (skewCenter K).mul_mem ha hb

/-- `skewCenter K` is closed under multiplicative inverses. -/
lemma skewCenter_inv_mem {K : Type*} [DivisionRing K] {a : K}
    (ha : a ∈ skewCenter K) : a⁻¹ ∈ skewCenter K :=
  (skewCenter K).inv_mem ha

/-- Proposition (Section 2.3): the center `z[K]` of a skew field `K` is a commutative subfield
of `K`. -/
@[expose, instance_reducible]
def skewCenterField (K : Type*) [DivisionRing K] : Field (skewCenter K) :=
  { (skewCenter K).toDivisionRing with
    mul_comm := fun a b ↦ Subtype.ext ((mem_skewCenter_iff.mp b.2) a.1) }

/-- The centralizer `z_K(p) = {k ∈ K | p * k = k * p}` of an element `p` in a skew field `K`,
bundled as a sub-division-ring `Subfield K` (Section 2.3). -/
def skewCentralizer (K : Type*) [DivisionRing K] (p : K) : Subfield K :=
  (Subring.centralizer {p}).toSubfield fun x hx ↦ by
    rw [Subring.mem_centralizer_iff] at hx ⊢
    intro g hg
    rcases Set.mem_singleton_iff.mp hg with rfl
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hp : g * x = x * g := hx g rfl
      calc g * x⁻¹ = x⁻¹ * (x * g) * x⁻¹ := by
            rw [← mul_assoc x⁻¹ x g, inv_mul_cancel₀ hx0, one_mul]
        _ = x⁻¹ * (g * x) * x⁻¹ := by rw [hp]
        _ = x⁻¹ * g := by simp [mul_assoc, mul_inv_cancel₀ hx0]

/-- Membership in `skewCentralizer K p` characterizes elements commuting with `p`. -/
@[simp] lemma mem_skewCentralizer_iff {K : Type*} [DivisionRing K] {p k : K} :
    k ∈ skewCentralizer K p ↔ p * k = k * p := by
  change k ∈ Subring.centralizer {p} ↔ p * k = k * p
  rw [Subring.mem_centralizer_iff]
  exact ⟨fun h ↦ h p rfl, fun h g hg ↦ (Set.mem_singleton_iff.mp hg) ▸ h⟩

/-- The center `z[K]` is contained in every centralizer `z_K(p)`. -/
lemma skewCenter_le_skewCentralizer {K : Type*} [DivisionRing K] (p : K) :
    skewCenter K ≤ skewCentralizer K p := by
  intro k hk
  exact mem_skewCentralizer_iff.mpr (mem_skewCenter_iff.mp hk p)

/-- Witness (Section 2.3): the centralizer `z_K(p)` is a sub-division-ring of `K` that is not
commutative in general (witnessed in `Quaternion ℝ` at `p = 1`). -/
theorem quaternion_centralizer_noncomm :
    ∃ (p : Quaternion ℝ) (a b : skewCentralizer (Quaternion ℝ) p), a * b ≠ b * a := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  refine ⟨1, ⟨qi, mem_skewCentralizer_iff.mpr (by simp)⟩,
    ⟨qj, mem_skewCentralizer_iff.mpr (by simp)⟩, ?_⟩
  intro h
  have hval : qi * qj = qj * qi := congrArg Subtype.val h
  have hk := congrArg QuaternionAlgebra.imK hval
  norm_num [qi, qj] at hk

/-- The conjugacy class `[p_K] = {q⁻¹ * p * q | q ∈ K, q ≠ 0}` of `p` in a skew field `K`
(Section 2.3). -/
def conjClass (K : Type*) [DivisionRing K] (p : K) : Set K :=
  {x : K | ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q}

/-- Membership characterization for `conjClass`. -/
@[simp] lemma mem_conjClass_iff {K : Type*} [DivisionRing K] {p x : K} :
    x ∈ conjClass K p ↔ ∃ q : K, q ≠ 0 ∧ x = q⁻¹ * p * q :=
  Iff.rfl

/-- Every element belongs to its own conjugacy class. -/
lemma mem_conjClass_self {K : Type*} [DivisionRing K] (p : K) : p ∈ conjClass K p :=
  ⟨1, one_ne_zero, by simp⟩

/-- Section 2.3: if `p ∈ z[K]`, then `q⁻¹ * p * q = p` for every nonzero `q ∈ K`, so the
conjugacy class `[p_K]` collapses to `{p}`. -/
theorem conjClass_eq_singleton_of_mem_skewCenter {K : Type*} [DivisionRing K] {p : K}
    (hp : p ∈ skewCenter K) :
    (∀ q : K, q ≠ 0 → q⁻¹ * p * q = p) ∧ conjClass K p = {p} := by
  have hconj : ∀ q : K, q ≠ 0 → q⁻¹ * p * q = p := fun q hq ↦ by
    have hc : q * p = p * q := mem_skewCenter_iff.mp hp q
    calc q⁻¹ * p * q = q⁻¹ * (p * q) := mul_assoc _ _ _
      _ = q⁻¹ * (q * p) := by rw [hc]
      _ = (q⁻¹ * q) * p := (mul_assoc _ _ _).symm
      _ = p := by rw [inv_mul_cancel₀ hq, one_mul]
  refine ⟨hconj, ?_⟩
  ext x; constructor
  · rintro ⟨q, hq, rfl⟩
    exact Set.mem_singleton_iff.mpr (hconj q hq)
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mem_conjClass_self p

end Section23SkewFieldCenters

section Section3RatioDefinitions

/-- Definition 2 (Section 3.1): the ratio of two points `A, B` in a skew
field `K` (`B ≠ 0`), defined as `r(A : B) = B⁻¹ * A`. -/
def ratio2 {K : Type*} [DivisionRing K] (A B : K) : K :=
  B⁻¹ * A

/-- Definitional unfolding of `ratio2`. -/
lemma ratio2_def {K : Type*} [DivisionRing K] (A B : K) :
    ratio2 A B = B⁻¹ * A := by
  unfold ratio2; rfl

/-- The 2-point ratio map `r_B(X) = r(X : B) = B⁻¹ * X` on a skew field `K` (Section 3.1). -/
def ratio2Map {K : Type*} [DivisionRing K] (B X : K) : K :=
  ratio2 X B

/-- Evaluation of `ratio2Map`. -/
@[simp] lemma ratio2Map_apply {K : Type*} [DivisionRing K] (B X : K) :
    ratio2Map B X = ratio2 X B := by
  unfold ratio2Map; rfl

/-- The 2-point ratio image set `R₂ = {r_B(X) | X ∈ K}` (Section 3.1). -/
def ratio2Set {K : Type*} [DivisionRing K] (B : K) : Set K :=
  Set.range (ratio2Map B)

/-- Membership characterization for `ratio2Set`. -/
@[simp] lemma mem_ratio2Set_iff {K : Type*} [DivisionRing K] {B r : K} :
    r ∈ ratio2Set B ↔ ∃ X : K, ratio2 X B = r := by
  unfold ratio2Set
  simp only [Set.mem_range, ratio2Map_apply]

/-- Definition 3 (Section 3.2): the ratio of three points `A, B, C` in a skew
field `K` (`B ≠ C`), defined as `r(A, B; C) = (B - C)⁻¹ * (A - C)`. -/
def ratio3 {K : Type*} [DivisionRing K] (A B C : K) : K :=
  (B - C)⁻¹ * (A - C)

/-- Definitional unfolding of `ratio3`. -/
lemma ratio3_def {K : Type*} [DivisionRing K] (A B C : K) :
    ratio3 A B C = (B - C)⁻¹ * (A - C) := by
  unfold ratio3; rfl

/-- The 3-point ratio map `r_{BC}(X) = r(X, B; C) = (B - C)⁻¹ * (X - C)` on a skew field `K`
(Section 3.2). -/
def ratio3Map {K : Type*} [DivisionRing K] (B C X : K) : K :=
  ratio3 X B C

/-- Evaluation of `ratio3Map`. -/
@[simp] lemma ratio3Map_apply {K : Type*} [DivisionRing K] (B C X : K) :
    ratio3Map B C X = ratio3 X B C := by
  unfold ratio3Map; rfl

/-- The 3-point ratio image set `R₃ = {r_{BC}(X) | X ∈ K}` (Section 3.2). -/
def ratio3Set {K : Type*} [DivisionRing K] (B C : K) : Set K :=
  Set.range (ratio3Map B C)

/-- Membership characterization for `ratio3Set`. -/
@[simp] lemma mem_ratio3Set_iff {K : Type*} [DivisionRing K] {B C r : K} :
    r ∈ ratio3Set B C ↔ ∃ X : K, ratio3 X B C = r := by
  unfold ratio3Set
  simp only [Set.mem_range, ratio3Map_apply]

end Section3RatioDefinitions

section Section4DyckDefinition

/-- Incidence-level Dyck polygon data in an arbitrary combinatorial Desarguesian affine plane
`(P, L)` (`[AffinePlane P L] [IsDesarguesian P L]`): since a general incidence plane carries no
betweenness or order relation for segment non-self-intersection, this carrier captures the cyclic
vertex sequence with `≥ 3` vertices and nondegenerate consecutive edges (Section 4 Definition 4,
L1161). -/
@[ext]
structure CombinatorialDyckPolygon (P L : Type*) [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] where
  /-- Number of vertices in the polygon. -/
  numVertices : ℕ
  /-- A Dyck polygon has at least 3 vertices. -/
  three_le : 3 ≤ numVertices
  /-- Cyclic sequence of vertices in `P`. -/
  vertices : Fin numVertices → P
  /-- Consecutive vertices along the polygon boundary are distinct. -/
  hasNondegenerateEdges : ∀ i : Fin numVertices, vertices i ≠ vertices (finRotate numVertices i)

end Section4DyckDefinition

end Papers.arxiv_2208_12745

end
