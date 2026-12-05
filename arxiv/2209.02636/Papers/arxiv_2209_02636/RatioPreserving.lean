module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Progress in
   Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine
   Plane Skew Field", arXiv:2209.02636 (v1), https://arxiv.org/abs/2209.02636, DOI:
   https://doi.org/10.5269/bspm.68800. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02636.RatioTransforms
public import Papers.arxiv_2209_02636.LineSkewFieldIso
public import Papers.arxiv_2209_02636.DesarguesModel

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Preservation of 2-Point and 3-Point Ratios under Projections, Translations, and Dilatations

Formalization of Section 3 of Zaka and Peters (`arXiv:2209.02636v1`), proving that parallel
projections, translations, and dilatations (both with fixed point off the line and with fixed point
on the line) preserve the ratios of 2 and 3 collinear points on lines of a Desargues affine plane,
together with the coordinate-axis skew-field isomorphism `K ≃+* LinePoint (SkewAffineLine K) hOI`
and concrete non-commutative instantiations over `Quaternion ℝ`.

## Main declarations

- `Papers.«arxiv-2209.02636».parallelProj_preserves_ratio2` (Theorem 9):
  parallel projection between two lines preserves 2-point ratios.
- `Papers.«arxiv-2209.02636».translationSubgroup_preserves_ratio2` (Theorem 10):
  translations in a Desargues affine plane preserve 2-point ratios.
- `Papers.«arxiv-2209.02636».dilatationSubgroup_preserves_ratio2` (Theorem 11):
  dilatations in a Desargues affine plane preserve 2-point ratios.
- `Papers.«arxiv-2209.02636».translationSubgroup_preserves_ratio3` (Theorem 12):
  translations in a Desargues affine plane preserve 3-point ratios.
- `Papers.«arxiv-2209.02636».parallelProj_preserves_ratio3` (Theorem 13),
  `Papers.«arxiv-2209.02636».parallelProj_self_eq_id`,
  `Papers.«arxiv-2209.02636».parallelProj_parallel_eq_translation` (Remark):
  parallel projection preserves 3-point ratios, and reduces to the identity when `l₁ = l₂` and to a
  translation when `l₁ ∥ l₂`.
- `Papers.«arxiv-2209.02636».dilatationSubgroup_preserves_ratio3` (Theorem 14):
  dilatations in a Desargues affine plane preserve 3-point ratios.
- `Papers.«arxiv-2209.02636».skewCoordXAxisRingEquiv`:
  canonical skew-field isomorphism `K ≃+* LinePoint (SkewAffineLine K) hOI` identifying the
  coordinatizing skew field of a line with `K`.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`), Section 3:
  - Theorem 9 (lines 702–723, Fig. `Ratio2points.pp`): `parallelProj_preserves_ratio2`.
  - Theorem 10 (lines 726–751, Fig. `fig:Tr-ratio`): `translationSubgroup_preserves_ratio2`.
  - Theorem 11 (lines 753–818, Figs. `Ratio2points.dil`, `Ratio2points.dil0`):
    `dilatationSubgroup_preserves_ratio2`.
  - Theorem 12 (lines 822–855, Fig. `Ratio3points.tr`): `translationSubgroup_preserves_ratio3`.
  - Theorem 13 (lines 857–942, Fig. `Ratio3points.pp`): `parallelProj_preserves_ratio3`.
  - Remark (lines 943–945): `parallelProj_self_eq_id`, `parallelProj_parallel_eq_translation`.
  - Theorem 14 (lines 947–1044, Figs. `Ratio3points.dil`, `ratio3points.dil2`):
    `dilatationSubgroup_preserves_ratio3`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section RatioPreservationTheorems

variable {P L : Type*} [Membership P L] [IsDesarguesAffinePlane P L]

/-- Any collineation of a Desargues affine plane preserves 2-point ratios along any line
`ℓ^{OI}`. -/
theorem collineation_preserves_ratio2 (φ : Collineation P L) {O I : P} (hOI : O ≠ I)
    (A B : LinePoint L hOI) :
    collineationRingEquiv φ hOI (ratio2 A B) =
      ratio2 (collineationRingEquiv φ hOI A) (collineationRingEquiv φ hOI B) :=
  RingEquiv.map_ratio2 (collineationRingEquiv φ hOI) A B

/-- Any collineation of a Desargues affine plane preserves 3-point ratios along any line
`ℓ^{OI}`. -/
theorem collineation_preserves_ratio3 (φ : Collineation P L) {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint L hOI) :
    collineationRingEquiv φ hOI (ratio3 A B C) =
      ratio3 (collineationRingEquiv φ hOI A) (collineationRingEquiv φ hOI B)
        (collineationRingEquiv φ hOI C) :=
  RingEquiv.map_ratio3 (collineationRingEquiv φ hOI) A B C

/-- **Theorem 9** (Section 3, lines 702–723):
parallel projection `P_P` between two lines `l₁` and `l₂` in a Desargues affine plane preserves
the ratio of 2 collinear points: `P_P(r(A : B)) = r(P_P(A) : P_P(B))`. -/
theorem parallelProj_preserves_ratio2 {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {O I : P} (hOI : O ≠ I) (hO : O ∈ l₁) (hI : I ∈ l₁)
    (A B : LinePoint L hOI) :
    parallelProjRingEquiv hd₁ hd₂ hOI hO hI (ratio2 A B) =
      ratio2 (parallelProjRingEquiv hd₁ hd₂ hOI hO hI A)
        (parallelProjRingEquiv hd₁ hd₂ hOI hO hI B) :=
  RingEquiv.map_ratio2 (parallelProjRingEquiv hd₁ hd₂ hOI hO hI) A B

/-- **Theorem 10** (Section 3, lines 726–751):
translations `φ` in a Desargues affine plane preserve the ratio of 2 collinear points on a line
`ℓ^{OI}`: `φ(r(A : B)) = r(φ(A) : φ(B))`. -/
theorem translationSubgroup_preserves_ratio2 (τ : translationSubgroup P L)
    {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    collineationRingEquiv (τ : Collineation P L) hOI (ratio2 A B) =
      ratio2 (collineationRingEquiv (τ : Collineation P L) hOI A)
        (collineationRingEquiv (τ : Collineation P L) hOI B) :=
  collineation_preserves_ratio2 (τ : Collineation P L) hOI A B

/-- **Theorem 11** (Section 3, lines 753–818):
dilatations `δ` in a Desargues affine plane (whether centered off `ℓ^{OI}` or on `ℓ^{OI}`)
preserve the ratio of 2 collinear points on `ℓ^{OI}`: `δ(r(A : B)) = r(δ(A) : δ(B))`. -/
theorem dilatationSubgroup_preserves_ratio2 (δ : dilatationSubgroup P L)
    {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    collineationRingEquiv (δ : Collineation P L) hOI (ratio2 A B) =
      ratio2 (collineationRingEquiv (δ : Collineation P L) hOI A)
        (collineationRingEquiv (δ : Collineation P L) hOI B) :=
  collineation_preserves_ratio2 (δ : Collineation P L) hOI A B

/-- **Theorem 12** (Section 3, lines 822–855):
translations `φ` in a Desargues affine plane preserve the ratio of 3 collinear points on a line
`ℓ^{OI}`: `φ(r(A, B; C)) = r(φ(A), φ(B); φ(C))`. -/
theorem translationSubgroup_preserves_ratio3 (τ : translationSubgroup P L)
    {O I : P} (hOI : O ≠ I) (A B C : LinePoint L hOI) :
    collineationRingEquiv (τ : Collineation P L) hOI (ratio3 A B C) =
      ratio3 (collineationRingEquiv (τ : Collineation P L) hOI A)
        (collineationRingEquiv (τ : Collineation P L) hOI B)
        (collineationRingEquiv (τ : Collineation P L) hOI C) :=
  collineation_preserves_ratio3 (τ : Collineation P L) hOI A B C

/-- **Theorem 13** (Section 3, lines 857–942):
parallel projection `P_P` between two lines `l₁` and `l₂` in a Desargues affine plane preserves
the ratio of 3 collinear points: `P_P(r(A, B; C)) = r(P_P(A), P_P(B); P_P(C))`. -/
theorem parallelProj_preserves_ratio3 {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {O I : P} (hOI : O ≠ I) (hO : O ∈ l₁) (hI : I ∈ l₁)
    (A B C : LinePoint L hOI) :
    parallelProjRingEquiv hd₁ hd₂ hOI hO hI (ratio3 A B C) =
      ratio3 (parallelProjRingEquiv hd₁ hd₂ hOI hO hI A)
        (parallelProjRingEquiv hd₁ hd₂ hOI hO hI B)
        (parallelProjRingEquiv hd₁ hd₂ hOI hO hI C) :=
  RingEquiv.map_ratio3 (parallelProjRingEquiv hd₁ hd₂ hOI hO hI) A B C

/-- **Remark, Part 1** (Section 3, lines 941, 943–945):
when `l₁ = l₂`, the parallel projection along `d` is the identity transformation on `l₁`. -/
theorem parallelProj_self_eq_id {l : L} {d : Direction P L} (hd : d ≠ directionOf P l)
    (X : {p : P // p ∈ l}) :
    parallelProjEquiv hd hd X = X :=
  ((eq_parallelProjMap_iff hd).mpr (mem_parallelThrough X.1 d)).symm

/-- **Remark, Part 2** (Section 3, lines 941, 943–945):
when `l₁ ∥ l₂`, the parallel projection along `d` coincides on `l₁` with the unique translation
taking a base point `O ∈ l₁` to its projection `O' ∈ l₂`. -/
theorem parallelProj_parallel_eq_translation {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hpar : Parallel P l₁ l₂) {O : P} (hO : O ∈ l₁)
    (X : {p : P // p ∈ l₁}) :
    (parallelProjEquiv hd₁ hd₂ X).1 =
      (translationBetween (L := L) O (parallelProjEquiv hd₁ hd₂ ⟨O, hO⟩).1).pointEquiv X.1 := by
  set π := parallelProjEquiv hd₁ hd₂
  set O' : P := (π ⟨O, hO⟩).1
  set τ := translationBetween (L := L) O O'
  have hτ : IsTranslation τ := isTranslation_translationBetween O O'
  have hO_dir : O' ∈ parallelThrough O d := mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨O, hO⟩
  have hX_dir : τ.pointEquiv X.1 ∈ parallelThrough X.1 d :=
    translationBetween_mem_parallelThrough L hO_dir X.1
  have hτl₁_par : Parallel P (τ.lineEquiv l₁) l₂ :=
    (hτ.1 l₁).trans hpar
  have hO'_mem : O' ∈ τ.lineEquiv l₁ := by
    have hm := τ.mem_iff.mpr hO
    rwa [translationBetween_apply O O'] at hm
  have hτl₁_eq : τ.lineEquiv l₁ = l₂ :=
    hτl₁_par.eq_of_mem hO'_mem (π ⟨O, hO⟩).2
  have hX_mem : τ.pointEquiv X.1 ∈ l₂ := by
    have hm := τ.mem_iff.mpr X.2
    rwa [hτl₁_eq] at hm
  have hπ_eq : (⟨τ.pointEquiv X.1, hX_mem⟩ : {p : P // p ∈ l₂}) = π X :=
    (eq_parallelProjMap_iff hd₂).mpr hX_dir
  exact (congrArg (Subtype.val : {p : P // p ∈ l₂} → P) hπ_eq).symm

/-- **Theorem 14** (Section 3, lines 947–1044):
dilatations `δ` in a Desargues affine plane (whether centered off `ℓ^{OI}` or on `ℓ^{OI}`)
preserve the ratio of 3 collinear points on `ℓ^{OI}`: `δ(r(A, B; C)) = r(δ(A), δ(B); δ(C))`. -/
theorem dilatationSubgroup_preserves_ratio3 (δ : dilatationSubgroup P L)
    {O I : P} (hOI : O ≠ I) (A B C : LinePoint L hOI) :
    collineationRingEquiv (δ : Collineation P L) hOI (ratio3 A B C) =
      ratio3 (collineationRingEquiv (δ : Collineation P L) hOI A)
        (collineationRingEquiv (δ : Collineation P L) hOI B)
        (collineationRingEquiv (δ : Collineation P L) hOI C) :=
  collineation_preserves_ratio3 (δ : Collineation P L) hOI A B C

end RatioPreservationTheorems

section CoordinateSkewFieldBridge

open scoped Quaternion

/-- Distinct origin `(0, 0)` and unit `(1, 0)` on the x-axis of `(K × K, SkewAffineLine K)`. -/
lemma skewCoord_origin_ne_unit (K : Type*) [DivisionRing K] :
    ((0 : K), (0 : K)) ≠ ((1 : K), (0 : K)) := by
  intro h
  exact zero_ne_one (congrArg Prod.fst h)

/-- The geometric join of `(0, 0)` and `(1, 0)` in `(K × K, SkewAffineLine K)` is the x-axis. -/
lemma skewCoord_xAxis_eq_joinLine (K : Type*) [DivisionRing K] :
    joinLine (SkewAffineLine K) (skewCoord_origin_ne_unit K) =
      SkewAffineLine.mk (0, 0) (1, 0) (by simp) := by
  symm
  refine joinLine_unique (L := SkewAffineLine K) (skewCoord_origin_ne_unit K) ?_ ?_
  · rw [mem_skewAffineLine_mk_iff]
    exact ⟨0, by ext <;> simp⟩
  · rw [mem_skewAffineLine_mk_iff]
    exact ⟨1, by ext <;> simp⟩

/-- Every point `(x, 0)` lies on the x-axis
`joinLine (SkewAffineLine K) (skewCoord_origin_ne_unit K)`. -/
lemma skewCoord_mem_xAxis (K : Type*) [DivisionRing K] (x : K) :
    (x, (0 : K)) ∈ joinLine (SkewAffineLine K) (skewCoord_origin_ne_unit K) := by
  rw [skewCoord_xAxis_eq_joinLine K, mem_skewAffineLine_mk_iff]
  exact ⟨x, by ext <;> simp⟩

/-- Every point on the x-axis of `(K × K, SkewAffineLine K)` has second coordinate `0`. -/
lemma skewCoord_snd_eq_zero_of_mem {K : Type*} [DivisionRing K] {p : K × K}
    (hp : p ∈ joinLine (SkewAffineLine K) (skewCoord_origin_ne_unit K)) :
    p.2 = 0 := by
  rw [skewCoord_xAxis_eq_joinLine K, mem_skewAffineLine_mk_iff] at hp
  rcases hp with ⟨t, ht⟩
  simpa using congrArg Prod.snd ht

/-- Canonical skew-field isomorphism
`K ≃+* LinePoint (SkewAffineLine K) (skewCoord_origin_ne_unit K)` identifying any division ring `K`
with the geometric coordinatizing skew field on the x-axis of the Desargues affine plane
`(K × K, SkewAffineLine K)`. -/
noncomputable def skewCoordXAxisRingEquiv (K : Type*) [DivisionRing K] :
    K ≃+* LinePoint (SkewAffineLine K) (skewCoord_origin_ne_unit K) where
  toFun x := ⟨(x, 0), skewCoord_mem_xAxis K x⟩
  invFun X := X.1.1
  left_inv _ := rfl
  right_inv X := by
    ext
    · rfl
    · exact (skewCoord_snd_eq_zero_of_mem X.2).symm
  map_mul' x y := by
    simp only [mul_eq_lineMul]
    ext
    · by_cases hx : x = 0
      · subst hx
        have h0 : (⟨((0 : K), (0 : K)), skewCoord_mem_xAxis K 0⟩ :
            LinePoint (SkewAffineLine K) (skewCoord_origin_ne_unit K)) =
            zeroPoint (SkewAffineLine K) (skewCoord_origin_ne_unit K) := rfl
        rw [h0, lineMul_zero_left, zeroPoint_val]
        simp
      · have h0x : ((0 : K), (0 : K)) ≠ (x, (0 : K)) := fun e ↦ hx (congrArg Prod.fst e).symm
        rw [lineMul_of_ne_zero_val (L := SkewAffineLine K) (skewCoord_origin_ne_unit K) h0x]
        have hδ : centralDilatation (L := SkewAffineLine K) (skewCoord_origin_ne_unit K)
            h0x (skewCoord_mem_xAxis K x) = coordScale ((0 : K), (0 : K)) hx := by
          refine (existsUnique_centralDilatation (L := SkewAffineLine K)
            (skewCoord_origin_ne_unit K) h0x (skewCoord_mem_xAxis K x)).unique
            (existsUnique_centralDilatation (L := SkewAffineLine K)
              (skewCoord_origin_ne_unit K) h0x (skewCoord_mem_xAxis K x)).choose_spec.1 ?_
          refine ⟨isDilatation_coordScale ((0 : K), (0 : K)) hx,
            coordScale_pointEquiv_center ((0 : K), (0 : K)) hx, ?_⟩
          simp [coordScale_pointEquiv_apply]
        rw [hδ]
        simp [coordScale_pointEquiv_apply]
    · exact (skewCoord_snd_eq_zero_of_mem (lineMul (SkewAffineLine K)
        (skewCoord_origin_ne_unit K) _ _).2).symm
  map_add' x y := by
    simp only [add_eq_lineAdd]
    ext
    · simp only [lineAdd_val]
      have hτ : translationBetween (L := SkewAffineLine K) ((0 : K), (0 : K)) (x, (0 : K)) =
          coordTranslation x (0 : K) := by
        refine (existsUnique_translation (L := SkewAffineLine K)
          ((0 : K), (0 : K)) (x, (0 : K))).unique
          (existsUnique_translation (L := SkewAffineLine K)
            ((0 : K), (0 : K)) (x, (0 : K))).choose_spec.1 ?_
        refine ⟨isTranslation_coordTranslation x (0 : K), ?_⟩
        simp [coordTranslation_pointEquiv_apply]
      rw [hτ]
      simp only [coordTranslation_pointEquiv_apply]
      abel
    · exact (skewCoord_snd_eq_zero_of_mem (lineAdd (SkewAffineLine K)
        (skewCoord_origin_ne_unit K) _ _).2).symm

/-- Joint non-vacuity verification on the non-commutative quaternionic Desargues affine plane
`(ℍ[ℝ] × ℍ[ℝ], SkewAffineLine ℍ[ℝ])`: all hypotheses of Theorems 10–12 and 14 are jointly
satisfied by non-identity translations and dilatations centered both off and on the axis. -/
theorem quaternion_ratio_preservation_nonvacuous :
    let hOI := skewCoord_origin_ne_unit ℍ[ℝ]
    let e := skewCoordXAxisRingEquiv ℍ[ℝ]
    let A := e quatI
    let B := e quatJ
    let C := e 0
    let τ : translationSubgroup (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) :=
      ⟨quaternionTranslation, isTranslation_quaternionTranslation⟩
    let δOff : dilatationSubgroup (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) :=
      ⟨quaternionDilatationOffAxis, isDilatation_quaternionDilatationOffAxis⟩
    let δOn : dilatationSubgroup (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) :=
      ⟨quaternionDilatationOnAxis, isDilatation_quaternionDilatationOnAxis⟩
    (collineationRingEquiv (τ : Collineation _ _) hOI (ratio2 A B) =
      ratio2 (collineationRingEquiv (τ : Collineation _ _) hOI A)
        (collineationRingEquiv (τ : Collineation _ _) hOI B)) ∧
    (collineationRingEquiv (δOff : Collineation _ _) hOI (ratio2 A B) =
      ratio2 (collineationRingEquiv (δOff : Collineation _ _) hOI A)
        (collineationRingEquiv (δOff : Collineation _ _) hOI B)) ∧
    (collineationRingEquiv (δOn : Collineation _ _) hOI (ratio2 A B) =
      ratio2 (collineationRingEquiv (δOn : Collineation _ _) hOI A)
        (collineationRingEquiv (δOn : Collineation _ _) hOI B)) ∧
    (collineationRingEquiv (τ : Collineation _ _) hOI (ratio3 A B C) =
      ratio3 (collineationRingEquiv (τ : Collineation _ _) hOI A)
        (collineationRingEquiv (τ : Collineation _ _) hOI B)
        (collineationRingEquiv (τ : Collineation _ _) hOI C)) ∧
    (collineationRingEquiv (δOff : Collineation _ _) hOI (ratio3 A B C) =
      ratio3 (collineationRingEquiv (δOff : Collineation _ _) hOI A)
        (collineationRingEquiv (δOff : Collineation _ _) hOI B)
        (collineationRingEquiv (δOff : Collineation _ _) hOI C)) ∧
    (collineationRingEquiv (δOn : Collineation _ _) hOI (ratio3 A B C) =
      ratio3 (collineationRingEquiv (δOn : Collineation _ _) hOI A)
        (collineationRingEquiv (δOn : Collineation _ _) hOI B)
        (collineationRingEquiv (δOn : Collineation _ _) hOI C)) ∧
    ((quatI, quatJ) ∉ joinLine (SkewAffineLine ℍ[ℝ]) hOI) ∧
    ((quatI, (0 : ℍ[ℝ])) ∈ joinLine (SkewAffineLine ℍ[ℝ]) hOI) :=
  ⟨translationSubgroup_preserves_ratio2 _ _ _ _,
   dilatationSubgroup_preserves_ratio2 _ _ _ _,
   dilatationSubgroup_preserves_ratio2 _ _ _ _,
   translationSubgroup_preserves_ratio3 _ _ _ _ _,
   dilatationSubgroup_preserves_ratio3 _ _ _ _ _,
   dilatationSubgroup_preserves_ratio3 _ _ _ _ _,
   by rw [skewCoord_xAxis_eq_joinLine]; exact quaternionDilatationOffAxis_center_not_mem_xAxis,
   by rw [skewCoord_xAxis_eq_joinLine]; exact quaternionDilatationOnAxis_center_mem_xAxis⟩

end CoordinateSkewFieldBridge

end Papers.arxiv_2209_02636

end
