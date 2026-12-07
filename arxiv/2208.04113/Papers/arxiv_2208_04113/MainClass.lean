module

/- Source paper attribution (adapted work):
   Adapted from: Béla Jónás, "Distribution of rooks on a chess-board representing a Latin
   square partitioned by a subsystem (Part 1.)", arXiv:2208.04113 (v2),
   https://arxiv.org/abs/2208.04113 (Ann. Univ. Sci. Budapest. Sect. Math. 65 (2022), 43-68).
   Copyright (c) 2022 Béla Jónás, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2208_04113.SuperCube
public import TauCeti.GroupTheory.Perm.FinFour.Cube

import Mathlib.GroupTheory.Perm.Closure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# One Cube Represents One Main Class

Composition and projection between Latin squares of order `n` (`_root_.LatinSquare (Fin n)`) and
`3`-dimensional Latin supercubes (`LatinSuperCube 3 n`), correspondence of isotopisms and isotopy,
coordinate plane reflections and central symmetry, the `24`-element proper cube rotation group
`TauCeti.cubeRotationGroup` with right-handed cube face frames, Latin transformations
(`LatinSuperCube.IsLatinTransformed`), and the canonical bijection between main classes of Latin
squares (under `_root_.LatinSquare.Paratopic`) and Latin-transformation classes of
`3`-dimensional Latin supercubes.

## Main declarations

- **Composition, projection, and isotopy**: `LatinSquare.toSuperCube`,
  `LatinSuperCube.isOrthogonalArray3_rooks`, `LatinSuperCube.toLatinSquare`,
  `LatinSquare.equivSuperCube`, `LatinSquare.toSuperCube_isotopicMap`,
  `LatinSuperCube.toLatinSquare_permuteLayers`, `LatinSquare.isotopic_toSuperCube_iff`,
  `LatinSuperCube.isotopic_toLatinSquare_iff`.
- **Axis reversal, plane reflection, and central symmetry**: `finRevPerm`,
  `LatinSuperCube.reflectAxis`, `LatinSuperCube.centralSymmetry`,
  `LatinSuperCube.reflectAxis_involutive`, `LatinSuperCube.centralSymmetry_involutive`,
  `LatinSuperCube.isotopic_reflectAxis`, `LatinSuperCube.isotopic_centralSymmetry`,
  `LatinSuperCube.centralSymmetry_eq_reflectAxis_three`.
- **Proper cube rotations and face frames (`TauCeti.cubeRotationGroup`)**:
  `natCard_cubeRotationGroup`, `card_cubeRotationGroup`, `centerCoord`, `cubeActCell`,
  `cubeActCell_one`, `cubeActCell_mul`, `cubeActCell_injective`, `hammingDist_cubeActCell`,
  `faceBAD`, `faceDAF`, `faceFAB`, `faceEFG`, `faceGHE`, `faceEHC`, `faceCHG`, `faceRotXY`,
  `faceRotYZ`, `closure_faceRotXY_faceRotYZ`, `LatinSuperCube.rotate`,
  `LatinSuperCube.instMulActionCubeRotation`, `LatinSuperCube.projectFace`,
  `LatinSuperCube.isPrimaryConjugate_iff_projectFace_origin`,
  `LatinSuperCube.projectFace_faceEFG_eq_isotopicMap_parastrophy`,
  `LatinSuperCube.isSecondaryConjugate_iff_projectFace_centralSymmetry`,
  `LatinSuperCube.toLatinSquare_rotate_faceRotXY_apply`,
  `LatinSuperCube.paratopic_toLatinSquare_rotate_faceRotXY`, `LatinSuperCube.paratopic_projectFace`.
- **Latin transformations and main classes**: `LatinSuperCube.IsLatinTransformed`,
  `LatinSuperCube.isLatinTransformed_equivalence`, `LatinSuperCube.latinTransformSetoid`,
  `LatinSuperCube.isLatinTransformed_iff_paratopic_toLatinSquare`,
  `LatinSuperCube.isLatinTransformed_iff_exists_paratopic_toSuperCube`,
  `LatinSuperCube.setOf_isLatinTransformed_eq_image_toSuperCube`,
  `LatinSquare.paratopic_iff_isLatinTransformed_toSuperCube`, `LatinSquare.equivMainClass`,
  `LatinSuperCube.exists_ne_and_isLatinTransformed_three`, `LatinSquare.kleinFour`,
  `LatinSquare.not_paratopic_add_kleinFour`, `LatinSquare.instNontrivialMainClassFinFour`,
  `LatinSuperCube.not_isLatinTransformed_add_kleinFour`,
  `LatinSuperCube.not_isotopic_add_kleinFour`,
  `LatinSuperCube.instNontrivialLatinTransformQuotientFour`.

## Source correspondence

Formalizes Section 3 ("One Cube Represents One Main Class", items 3.1–3.13, lines 126–204) of
Béla Jónás, *Distribution of rooks on a chess-board representing a Latin square partitioned by a
subsystem (Part 1.)*, `arXiv:2208.04113v2`:
- Definition 3.1 (line 130): `LatinSquare.toSuperCube`.
- Definitions 3.2 and 3.8 (lines 134, 162): `LatinSuperCube.toLatinSquare`,
  `LatinSquare.equivSuperCube`, `LatinSuperCube.projectFace`.
- Definition 3.3 and Remark 3.4 `\label{rmrk240}` (lines 140–145):
  `LatinSquare.toSuperCube_isotopicMap`, `LatinSuperCube.toLatinSquare_permuteLayers`,
  `LatinSquare.isotopic_toSuperCube_iff`, `LatinSuperCube.isotopic_toLatinSquare_iff`.
- Definition 3.5 (line 148): `TauCeti.cubeRotationGroup`, `natCard_cubeRotationGroup`,
  `cubeActCell`, `LatinSuperCube.rotate`, `LatinSuperCube.IsLatinTransformed`,
  `LatinSuperCube.isLatinTransformed_equivalence`, `LatinSuperCube.latinTransformSetoid`.
- Definition 3.6 and Remark 3.7 `\label{rmrk270}` (lines 153–159): `faceBAD`, `faceDAF`, `faceFAB`,
  `faceEFG`, `faceGHE`, `faceEHC`, `faceCHG`,
  `LatinSuperCube.projectFace_faceEFG_eq_isotopicMap_parastrophy`.
- Theorem 3.9 and proof (items 3.9–3.11, lines 165–195):
  `LatinSuperCube.isPrimaryConjugate_iff_projectFace_origin`,
  `LatinSuperCube.isSecondaryConjugate_iff_projectFace_centralSymmetry`, `faceRotXY`, `faceRotYZ`,
  `closure_faceRotXY_faceRotYZ`, `LatinSuperCube.toLatinSquare_rotate_faceRotXY_apply`,
  `LatinSuperCube.paratopic_toLatinSquare_rotate_faceRotXY`,
  `LatinSuperCube.isLatinTransformed_iff_paratopic_toLatinSquare`,
  `LatinSuperCube.isLatinTransformed_iff_exists_paratopic_toSuperCube`,
  `LatinSuperCube.setOf_isLatinTransformed_eq_image_toSuperCube`, `LatinSquare.equivMainClass`.
- Remark 3.12 (lines 197–199): `finRevPerm`, `LatinSuperCube.reflectAxis`,
  `LatinSuperCube.centralSymmetry`, `LatinSuperCube.isotopic_reflectAxis`,
  `LatinSuperCube.isotopic_centralSymmetry`, `LatinSuperCube.centralSymmetry_eq_reflectAxis_three`.
- Remark 3.13 (lines 201–203): `LatinSuperCube.isSecondaryConjugate_iff_projectFace_centralSymmetry`
  together with `LatinSuperCube.isotopic_centralSymmetry`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04113

open _root_.LatinSquare
open Matrix
open TauCeti

private lemma finThree_ext {α : Type*} {t s : Fin 3 → α}
    (h0 : t 0 = s 0) (h1 : t 1 = s 1) (h2 : t 2 = s 2) : t = s := by
  funext ⟨k, hk⟩; match k with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private lemma vec_self_finThree {α : Type*} (t : Fin 3 → α) : ![t 0, t 1, t 2] = t :=
  finThree_ext rfl rfl rfl

private lemma sum_fin_three {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]; simp [add_assoc]

/-! ### Definitions 3.1–3.4 and 3.8: Composition, projection, and isotopy correspondence -/

namespace LatinSquare

/-- Compose `Q : _root_.LatinSquare (Fin n)` into a `3`-dimensional Latin supercube with rooks
at `![i, j, Q i j]`. -/
def toSuperCube {n : ℕ} (Q : _root_.LatinSquare (Fin n)) : LatinSuperCube 3 n where
  rooks := tripleFinset Q
  two_le_hammingDist _ hx _ hy hne := two_le_hammingDist_of_mem_tripleFinset hx hy hne
  card_rooks := by rw [card_tripleFinset Q, Fintype.card_fin]

lemma toSuperCube_def {n : ℕ} (Q : _root_.LatinSquare (Fin n)) :
    toSuperCube Q =
      ⟨tripleFinset Q, (toSuperCube Q).two_le_hammingDist, (toSuperCube Q).card_rooks⟩ := rfl

@[simp, grind =] lemma rooks_toSuperCube {n : ℕ} (Q : _root_.LatinSquare (Fin n)) :
    (toSuperCube Q).rooks = tripleFinset Q := rfl

lemma mem_rooks_toSuperCube_iff {n : ℕ} {Q : _root_.LatinSquare (Fin n)} {t : Fin 3 → Fin n} :
    t ∈ (toSuperCube Q).rooks ↔ Q (t 0) (t 1) = t 2 := mem_tripleFinset_iff

/-- Composition `LatinSquare.toSuperCube` is injective. -/
theorem toSuperCube_injective {n : ℕ} : Function.Injective (toSuperCube (n := n)) :=
  fun _ _ h ↦ tripleFinset_injective (congrArg LatinSuperCube.rooks h)

@[simp] lemma toSuperCube_inj {n : ℕ} {Q₁ Q₂ : _root_.LatinSquare (Fin n)} :
    toSuperCube Q₁ = toSuperCube Q₂ ↔ Q₁ = Q₂ := toSuperCube_injective.eq_iff

/-- Composing `Q.isotopicMap σR σC σS` equals permuting the row, column, and symbol layers of
`toSuperCube Q` by `![σR, σC, σS]`. -/
theorem toSuperCube_isotopicMap {n : ℕ} (Q : _root_.LatinSquare (Fin n))
    (σR σC σS : Equiv.Perm (Fin n)) :
    toSuperCube (Q.isotopicMap σR σC σS) = (toSuperCube Q).permuteLayers ![σR, σC, σS] := by
  ext t
  simp only [rooks_toSuperCube, mem_tripleFinset_iff, isotopicMap_apply,
    LatinSuperCube.mem_rooks_permuteLayers_iff, LatinSuperCube.permuteCell_apply, Pi.inv_apply]
  change σS (Q (σR.symm (t 0)) (σC.symm (t 1))) = t 2 ↔
    Q (σR.symm (t 0)) (σC.symm (t 1)) = σS.symm (t 2)
  exact σS.eq_symm_apply.symm

/-- Two Latin squares on `Fin n` are isotopic iff their composed `3`-dimensional supercubes are
isotopic. -/
theorem isotopic_toSuperCube_iff {n : ℕ} {Q₁ Q₂ : _root_.LatinSquare (Fin n)} :
    Q₁.Isotopic Q₂ ↔ (toSuperCube Q₁).Isotopic (toSuperCube Q₂) := by
  rw [isotopic_iff, LatinSuperCube.isotopic_iff]
  refine ⟨fun ⟨φ⟩ ↦ ⟨![φ.rowEquiv, φ.colEquiv, φ.symEquiv], ?_⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hQ₂ : Q₂ = Q₁.isotopicMap φ.rowEquiv φ.colEquiv φ.symEquiv := by
      ext i j; rw [isotopicMap_apply, φ.map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (congrArg toSuperCube hQ₂).trans
      (toSuperCube_isotopicMap Q₁ φ.rowEquiv φ.colEquiv φ.symEquiv)
  · have hQ₂ : Q₂ = Q₁.isotopicMap (σ 0) (σ 1) (σ 2) := by
      apply toSuperCube_injective; rw [hσ, toSuperCube_isotopicMap, vec_self_finThree]
    rw [hQ₂]; exact ⟨Q₁.isotopismIsotopicMap (σ 0) (σ 1) (σ 2)⟩

end LatinSquare

namespace LatinSuperCube

/-- The rook set of any `L : LatinSuperCube 3 n` is an orthogonal array of strength `2`. -/
theorem isOrthogonalArray3_rooks {n : ℕ} (L : LatinSuperCube 3 n) :
    _root_.LatinSquare.IsOrthogonalArray3 (L.rooks : Set (Fin 3 → Fin n)) :=
  LatinSquare.isOrthogonalArray3_iff_card_and_hammingDist.mpr
    ⟨by simp [Fintype.card_fin], L.two_le_hammingDist⟩

/-- Project `L : LatinSuperCube 3 n` onto the bottom face `[BAD]`, mapping `(i, j)` to the unique
`k` with `![i, j, k] ∈ L.rooks`. -/
noncomputable def toLatinSquare {n : ℕ} (L : LatinSuperCube 3 n) : _root_.LatinSquare (Fin n) :=
  _root_.LatinSquare.ofOrthogonalArray3 L.isOrthogonalArray3_rooks

lemma toLatinSquare_def {n : ℕ} (L : LatinSuperCube 3 n) :
    L.toLatinSquare = _root_.LatinSquare.ofOrthogonalArray3 L.isOrthogonalArray3_rooks := rfl

/-- Evaluating `L.toLatinSquare i j` yields `k` if and only if `![i, j, k] ∈ L.rooks`. -/
theorem toLatinSquare_apply_eq_iff {n : ℕ} (L : LatinSuperCube 3 n) (i j k : Fin n) :
    L.toLatinSquare i j = k ↔ ![i, j, k] ∈ L.rooks := by
  rw [toLatinSquare_def, _root_.LatinSquare.ofOrthogonalArray3_apply_eq_iff, Finset.mem_coe]

@[simp] theorem tripleSet_toLatinSquare {n : ℕ} (L : LatinSuperCube 3 n) :
    L.toLatinSquare.tripleSet = (L.rooks : Set (Fin 3 → Fin n)) := by
  rw [toLatinSquare_def, _root_.LatinSquare.tripleSet_ofOrthogonalArray3]

@[simp, grind =] theorem tripleFinset_toLatinSquare {n : ℕ} (L : LatinSuperCube 3 n) :
    LatinSquare.tripleFinset L.toLatinSquare = L.rooks :=
  Finset.coe_inj.mp (by rw [LatinSquare.coe_tripleFinset, tripleSet_toLatinSquare])

@[simp] theorem toLatinSquare_toSuperCube {n : ℕ} (Q : _root_.LatinSquare (Fin n)) :
    (LatinSquare.toSuperCube Q).toLatinSquare = Q :=
  LatinSquare.tripleFinset_injective
    (by rw [tripleFinset_toLatinSquare, LatinSquare.rooks_toSuperCube])

@[simp] theorem toSuperCube_toLatinSquare {n : ℕ} (L : LatinSuperCube 3 n) :
    LatinSquare.toSuperCube L.toLatinSquare = L :=
  LatinSuperCube.ext (by rw [LatinSquare.rooks_toSuperCube, tripleFinset_toLatinSquare])

/-- Bottom-face projection `LatinSuperCube.toLatinSquare` is injective. -/
theorem toLatinSquare_injective {n : ℕ} : Function.Injective (toLatinSquare (n := n)) :=
  Function.LeftInverse.injective toSuperCube_toLatinSquare

@[simp] lemma toLatinSquare_inj {n : ℕ} {L₁ L₂ : LatinSuperCube 3 n} :
    L₁.toLatinSquare = L₂.toLatinSquare ↔ L₁ = L₂ := toLatinSquare_injective.eq_iff

/-- Bottom-face projection intertwines `permuteLayers σ` with `isotopicMap (σ 0) (σ 1) (σ 2)`. -/
theorem toLatinSquare_permuteLayers {n : ℕ} (L : LatinSuperCube 3 n)
    (σ : Fin 3 → Equiv.Perm (Fin n)) :
    (L.permuteLayers σ).toLatinSquare = L.toLatinSquare.isotopicMap (σ 0) (σ 1) (σ 2) := by
  apply LatinSquare.toSuperCube_injective
  rw [toSuperCube_toLatinSquare, LatinSquare.toSuperCube_isotopicMap, toSuperCube_toLatinSquare,
    vec_self_finThree]

/-- Two `3`-dimensional Latin supercubes have isotopic bottom-face projections iff they are
isotopic. -/
theorem isotopic_toLatinSquare_iff {n : ℕ} {L₁ L₂ : LatinSuperCube 3 n} :
    L₁.toLatinSquare.Isotopic L₂.toLatinSquare ↔ L₁.Isotopic L₂ := by
  rw [LatinSquare.isotopic_toSuperCube_iff, toSuperCube_toLatinSquare, toSuperCube_toLatinSquare]

end LatinSuperCube

namespace LatinSquare

/-- Canonical equivalence between `_root_.LatinSquare (Fin n)` and `LatinSuperCube 3 n` via
composition and bottom-face projection. -/
noncomputable def equivSuperCube (n : ℕ) :
    _root_.LatinSquare (Fin n) ≃ LatinSuperCube 3 n :=
  ⟨toSuperCube, LatinSuperCube.toLatinSquare, LatinSuperCube.toLatinSquare_toSuperCube,
    LatinSuperCube.toSuperCube_toLatinSquare⟩

lemma equivSuperCube_def (n : ℕ) :
    equivSuperCube n = ⟨toSuperCube, LatinSuperCube.toLatinSquare,
      LatinSuperCube.toLatinSquare_toSuperCube, LatinSuperCube.toSuperCube_toLatinSquare⟩ := rfl

@[simp, grind =] lemma equivSuperCube_apply {n : ℕ} (Q : _root_.LatinSquare (Fin n)) :
    equivSuperCube n Q = toSuperCube Q := rfl

@[simp, grind =] lemma equivSuperCube_symm_apply {n : ℕ} (L : LatinSuperCube 3 n) :
    (equivSuperCube n).symm L = L.toLatinSquare := rfl

end LatinSquare

/-! ### Remark 3.12: Axis reversal, plane reflection, and central symmetry -/

/-- Order-reversing permutation `i ↦ i.rev` (`n - 1 - i`) of `Fin n`. -/
def finRevPerm (n : ℕ) : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

lemma finRevPerm_def (n : ℕ) :
    finRevPerm n = ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ := rfl

@[simp, grind =] lemma finRevPerm_apply {n : ℕ} (x : Fin n) : finRevPerm n x = x.rev := rfl
@[simp] lemma finRevPerm_symm (n : ℕ) : (finRevPerm n).symm = finRevPerm n := rfl
@[simp] lemma finRevPerm_inv (n : ℕ) : (finRevPerm n)⁻¹ = finRevPerm n := rfl
@[simp] theorem finRevPerm_mul_self (n : ℕ) : finRevPerm n * finRevPerm n = 1 := by ext x; simp

namespace LatinSuperCube

/-- Plane reflection of `L : LatinSuperCube d n` reversing layers perpendicular to axis `i`. -/
def reflectAxis {d n : ℕ} (i : Fin d) (L : LatinSuperCube d n) : LatinSuperCube d n :=
  L.permuteLayers (Function.update 1 i (finRevPerm n))

lemma reflectAxis_def {d n : ℕ} (i : Fin d) (L : LatinSuperCube d n) :
    L.reflectAxis i = L.permuteLayers (Function.update 1 i (finRevPerm n)) := rfl

@[simp, grind =] lemma mem_rooks_reflectAxis_iff {d n : ℕ} {i : Fin d} {L : LatinSuperCube d n}
    {x : Fin d → Fin n} :
    x ∈ (L.reflectAxis i).rooks ↔ Function.update x i (x i).rev ∈ L.rooks := by
  rw [reflectAxis_def, mem_rooks_permuteLayers_iff]
  suffices permuteCell (Function.update (1 : Fin d → Equiv.Perm (Fin n)) i (finRevPerm n))⁻¹ x =
      Function.update x i (x i).rev by rw [this]
  funext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

@[simp] theorem reflectAxis_reflectAxis {d n : ℕ} (i : Fin d) (L : LatinSuperCube d n) :
    (L.reflectAxis i).reflectAxis i = L := by
  ext x; simp only [mem_rooks_reflectAxis_iff, Function.update_self, Fin.rev_rev,
    Function.update_idem, Function.update_eq_self]

/-- Coordinate plane reflection `reflectAxis i` is an involution on `LatinSuperCube d n`. -/
theorem reflectAxis_involutive {d n : ℕ} (i : Fin d) :
    Function.Involutive (reflectAxis (n := n) i) := reflectAxis_reflectAxis i

/-- Every Latin supercube `L` is isotopic to its axis reflection `L.reflectAxis i`. -/
theorem isotopic_reflectAxis {d n : ℕ} (i : Fin d) (L : LatinSuperCube d n) :
    L.Isotopic (L.reflectAxis i) := L.isotopic_permuteLayers _

/-- Central symmetry of `L : LatinSuperCube d n`, reversing coordinate layers along all axes. -/
def centralSymmetry {d n : ℕ} (L : LatinSuperCube d n) : LatinSuperCube d n :=
  L.permuteLayers (fun _ ↦ finRevPerm n)

lemma centralSymmetry_def {d n : ℕ} (L : LatinSuperCube d n) :
    L.centralSymmetry = L.permuteLayers (fun _ ↦ finRevPerm n) := rfl

@[simp, grind =] lemma mem_rooks_centralSymmetry_iff {d n : ℕ} {L : LatinSuperCube d n}
    {x : Fin d → Fin n} :
    x ∈ L.centralSymmetry.rooks ↔ (fun i ↦ (x i).rev) ∈ L.rooks := by
  rw [centralSymmetry_def, mem_rooks_permuteLayers_iff]; rfl

@[simp] theorem centralSymmetry_centralSymmetry {d n : ℕ} (L : LatinSuperCube d n) :
    L.centralSymmetry.centralSymmetry = L := by ext x; simp

/-- Central symmetry is an involution on `LatinSuperCube d n`. -/
theorem centralSymmetry_involutive {d n : ℕ} :
    Function.Involutive (centralSymmetry (d := d) (n := n)) := centralSymmetry_centralSymmetry

/-- Every Latin supercube `L` is isotopic to its central symmetry `L.centralSymmetry`. -/
theorem isotopic_centralSymmetry {d n : ℕ} (L : LatinSuperCube d n) :
    L.Isotopic L.centralSymmetry := L.isotopic_permuteLayers _

/-- In dimension `3`, central symmetry is the composition of reflections across all `3` axes. -/
theorem centralSymmetry_eq_reflectAxis_three {n : ℕ} (L : LatinSuperCube 3 n) :
    L.centralSymmetry = ((L.reflectAxis 0).reflectAxis 1).reflectAxis 2 := by
  rw [centralSymmetry_def, reflectAxis_def, reflectAxis_def, reflectAxis_def,
    permuteLayers_comp, permuteLayers_comp]
  congr 1; refine finThree_ext ?_ ?_ ?_ <;> simp

end LatinSuperCube

/-! ### Definitions 3.5–3.7: 24-element proper cube rotation group and face frames -/

/-- The proper cube rotation group `TauCeti.cubeRotationGroup` has cardinality `24`. -/
theorem natCard_cubeRotationGroup : Nat.card TauCeti.cubeRotationGroup = 24 := by
  rw [Nat.card_congr TauCeti.cubeRotationEquiv.toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Finite-type cardinality of `TauCeti.cubeRotationGroup` via `TauCeti.cubeRotationEquiv`. -/
theorem card_cubeRotationGroup :
    @Fintype.card TauCeti.cubeRotationGroup
      (Fintype.ofEquiv _ TauCeti.cubeRotationEquiv.toEquiv.symm) = 24 := by
  rw [Fintype.ofEquiv_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Centered integer coordinate `2 * u - n + 1` on `Fin n`, negating under `Fin.rev`. -/
def centerCoord {n : ℕ} (u : Fin n) : ℤ := 2 * (u : ℤ) - (n : ℤ) + 1

lemma centerCoord_def {n : ℕ} (u : Fin n) :
    centerCoord u = 2 * (u : ℤ) - (n : ℤ) + 1 := rfl

@[simp] theorem centerCoord_rev {n : ℕ} (u : Fin n) :
    centerCoord u.rev = - centerCoord u := by
  simp only [centerCoord_def, Fin.val_rev]
  have hu : (u : ℕ) < n := u.isLt
  omega

/-- `centerCoord : Fin n → ℤ` is injective for every `n : ℕ`. -/
theorem centerCoord_injective {n : ℕ} : Function.Injective (centerCoord (n := n)) := by
  intro u v huv
  simp only [centerCoord_def] at huv
  exact Fin.ext (by omega)

/-- Apply a proper cube rotation `g : TauCeti.cubeRotationGroup` to a cell `x : Fin 3 → Fin n`
using the signed-permutation matrix entries of `(g.1 : Matrix (Fin 3) (Fin 3) ℤ)`. -/
def cubeActCell {n : ℕ} (g : TauCeti.cubeRotationGroup) (x : Fin 3 → Fin n) :
    Fin 3 → Fin n :=
  fun i ↦
    let M : Matrix (Fin 3) (Fin 3) ℤ := g.1
    if M i 0 = 1 then x 0
    else if M i 0 = -1 then (x 0).rev
    else if M i 1 = 1 then x 1
    else if M i 1 = -1 then (x 1).rev
    else if M i 2 = 1 then x 2
    else (x 2).rev

lemma cubeActCell_def {n : ℕ} (g : TauCeti.cubeRotationGroup) (x : Fin 3 → Fin n) :
    cubeActCell g x = fun i ↦
      let M : Matrix (Fin 3) (Fin 3) ℤ := g.1
      if M i 0 = 1 then x 0
      else if M i 0 = -1 then (x 0).rev
      else if M i 1 = 1 then x 1
      else if M i 1 = -1 then (x 1).rev
      else if M i 2 = 1 then x 2
      else (x 2).rev := rfl

private lemma cubeActCell_apply_of_mem {n : ℕ} {g : TauCeti.cubeRotationGroup}
    {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ}
    (hM : ∀ i j, (g.1 : Matrix (Fin 3) (Fin 3) ℤ) i j = if σ j = i then (ε j : ℤ) else 0)
    (x : Fin 3 → Fin n) (i : Fin 3) :
    cubeActCell g x i =
      if ε (σ.symm i) = -1 then (x (σ.symm i)).rev else x (σ.symm i) := by
  have hrow : ∀ j : Fin 3, (g.1 : Matrix (Fin 3) (Fin 3) ℤ) i j =
      if j = σ.symm i then (ε (σ.symm i) : ℤ) else 0 := fun j ↦ by
    rw [hM i j]
    by_cases hj : j = σ.symm i
    · subst hj; simp
    · have hne : σ j ≠ i := fun h ↦ hj (by rw [← h, σ.symm_apply_apply])
      simp [hj, hne]
  dsimp only [cubeActCell]
  rw [hrow 0, hrow 1, hrow 2]
  have hk : σ.symm i = 0 ∨ σ.symm i = 1 ∨ σ.symm i = 2 := by
    rcases σ.symm i with ⟨_ | _ | _ | m, hm⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  (rcases Int.units_eq_one_or (ε (σ.symm i)) with hε | hε) <;>
    (rcases hk with hk | hk | hk <;> [rw [hk] at hε ⊢; rw [hk] at hε ⊢; rw [hk] at hε ⊢]) <;>
    simp [hε]

/-- `cubeActCell g` acts on centered coordinates via matrix-vector multiplication by `g.1`. -/
theorem centerCoord_cubeActCell {n : ℕ} (g : TauCeti.cubeRotationGroup)
    (x : Fin 3 → Fin n) (i : Fin 3) :
    centerCoord (cubeActCell g x i) =
      ((g.1 : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ (fun j ↦ centerCoord (x j))) i := by
  obtain ⟨σ, ε, hM⟩ := TauCeti.mem_cubeRotationGroup_iff.mp g.2
  rw [cubeActCell_apply_of_mem hM]
  simp only [Matrix.mulVec, dotProduct, hM]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rcases Int.units_eq_one_or (ε (σ.symm i)) with hε | hε <;> simp [hε]
  · intro j _ hj
    have hne : σ j ≠ i := fun h ↦ hj (by rw [← h, σ.symm_apply_apply])
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The identity rotation acts trivially via `cubeActCell`. -/
@[simp] theorem cubeActCell_one {n : ℕ} (x : Fin 3 → Fin n) :
    cubeActCell (1 : TauCeti.cubeRotationGroup) x = x := by
  funext i
  apply centerCoord_injective
  rw [centerCoord_cubeActCell]
  simp

/-- `cubeActCell (g₁ * g₂) x = cubeActCell g₁ (cubeActCell g₂ x)` for all `x : Fin 3 → Fin n`. -/
theorem cubeActCell_mul {n : ℕ} (g₁ g₂ : TauCeti.cubeRotationGroup)
    (x : Fin 3 → Fin n) :
    cubeActCell (g₁ * g₂) x = cubeActCell g₁ (cubeActCell g₂ x) := by
  funext i
  apply centerCoord_injective
  rw [centerCoord_cubeActCell, centerCoord_cubeActCell]
  have hcoe : ((g₁ * g₂ : TauCeti.cubeRotationGroup).1 : Matrix (Fin 3) (Fin 3) ℤ) =
      (g₁.1 : Matrix (Fin 3) (Fin 3) ℤ) * (g₂.1 : Matrix (Fin 3) (Fin 3) ℤ) := rfl
  rw [hcoe, ← Matrix.mulVec_mulVec]
  congr 1
  funext j
  exact (centerCoord_cubeActCell g₂ x j).symm

@[simp] lemma cubeActCell_inv_apply_self {n : ℕ} (g : TauCeti.cubeRotationGroup)
    (x : Fin 3 → Fin n) : cubeActCell g⁻¹ (cubeActCell g x) = x := by
  rw [← cubeActCell_mul, inv_mul_cancel, cubeActCell_one]

@[simp] lemma cubeActCell_apply_inv_self {n : ℕ} (g : TauCeti.cubeRotationGroup)
    (x : Fin 3 → Fin n) : cubeActCell g (cubeActCell g⁻¹ x) = x := by
  rw [← cubeActCell_mul, mul_inv_cancel, cubeActCell_one]

/-- `cubeActCell g` is injective on `Fin 3 → Fin n`. -/
theorem cubeActCell_injective {n : ℕ} (g : TauCeti.cubeRotationGroup) :
    Function.Injective (cubeActCell (n := n) g) := fun x y h ↦ by
  rw [← cubeActCell_inv_apply_self g x, ← cubeActCell_inv_apply_self g y, h]

/-- Proper cube rotations preserve Hamming distance on `Fin 3 → Fin n`. -/
@[simp] theorem hammingDist_cubeActCell {n : ℕ} (g : TauCeti.cubeRotationGroup)
    (x y : Fin 3 → Fin n) :
    hammingDist (cubeActCell g x) (cubeActCell g y) = hammingDist x y := by
  obtain ⟨σ, ε, hM⟩ := TauCeti.mem_cubeRotationGroup_iff.mp g.2
  simp only [hammingDist, cubeActCell_apply_of_mem hM]
  refine Finset.card_bij (fun i _ ↦ σ.symm i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ σ.symm.injective h) (fun j hj ↦ ⟨σ j, ?_, σ.symm_apply_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    split_ifs at hi
    · exact Fin.rev_inj.ne.mp hi
    · exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [σ.symm_apply_apply]
    split_ifs
    · exact Fin.rev_inj.ne.mpr hj
    · exact hj

/-- Bottom face frame `[BAD]` (`1`). -/
def faceBAD : TauCeti.cubeRotationGroup := 1

/-- Origin-incident face frame `[DAF]` in right-handed coordinates `(y, z, x)`. -/
def faceDAF : TauCeti.cubeRotationGroup :=
  ⟨⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 0 1 * Equiv.swap 0 2, ![1, 1, 1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Origin-incident face frame `[FAB]` in right-handed coordinates `(z, x, y)`. -/
def faceFAB : TauCeti.cubeRotationGroup :=
  ⟨⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 0 2 * Equiv.swap 0 1, ![1, 1, 1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Cover face frame `[EFG]` at vertex `F` (`(i, j, k) ↦ (j, i, k.rev)`). -/
def faceEFG : TauCeti.cubeRotationGroup :=
  ⟨⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 0 1, ![1, 1, -1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Cover face frame `[GHE]` at vertex `H` (`(i, j, k) ↦ (j.rev, i.rev, k.rev)`). -/
def faceGHE : TauCeti.cubeRotationGroup :=
  ⟨⟨!![0, -1, 0; -1, 0, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 0 1, ![-1, -1, -1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Face frame `[EHC]` at vertex `H` (`(i, j, k) ↦ (i.rev, k.rev, j.rev)`). -/
def faceEHC : TauCeti.cubeRotationGroup :=
  ⟨⟨!![-1, 0, 0; 0, 0, -1; 0, -1, 0], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 1 2, ![-1, -1, -1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Face frame `[CHG]` at vertex `H` (`(i, j, k) ↦ (k.rev, j.rev, i.rev)`). -/
def faceCHG : TauCeti.cubeRotationGroup :=
  ⟨⟨!![0, 0, -1; 0, -1, 0; -1, 0, 0], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 0 2, ![-1, -1, -1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Bottom-face `-90°` rotation moving vertex `B` to the origin (`(i, j, k) ↦ (j, i.rev, k)`). -/
def faceRotXY : TauCeti.cubeRotationGroup :=
  ⟨⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 0 1, ![-1, 1, 1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

/-- Companion `-90°` face rotation in the `[yz]`-plane (`(i, j, k) ↦ (i, k, j.rev)`). -/
def faceRotYZ : TauCeti.cubeRotationGroup :=
  ⟨⟨!![1, 0, 0; 0, 0, 1; 0, -1, 0], by simp [Matrix.det_fin_three]⟩,
    TauCeti.mem_cubeRotationGroup_iff.mpr
      ⟨Equiv.swap 1 2, ![1, -1, 1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩⟩

@[simp] lemma cubeActCell_faceBAD {n : ℕ} (x : Fin 3 → Fin n) : cubeActCell faceBAD x = x :=
  cubeActCell_one x

@[simp] lemma cubeActCell_faceDAF {n : ℕ} (i j k : Fin n) :
    cubeActCell faceDAF ![i, j, k] = ![j, k, i] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceFAB {n : ℕ} (i j k : Fin n) :
    cubeActCell faceFAB ![i, j, k] = ![k, i, j] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceEFG {n : ℕ} (i j k : Fin n) :
    cubeActCell faceEFG ![i, j, k] = ![j, i, k.rev] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceGHE {n : ℕ} (i j k : Fin n) :
    cubeActCell faceGHE ![i, j, k] = ![j.rev, i.rev, k.rev] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceEHC {n : ℕ} (i j k : Fin n) :
    cubeActCell faceEHC ![i, j, k] = ![i.rev, k.rev, j.rev] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceCHG {n : ℕ} (i j k : Fin n) :
    cubeActCell faceCHG ![i, j, k] = ![k.rev, j.rev, i.rev] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceRotXY {n : ℕ} (i j k : Fin n) :
    cubeActCell faceRotXY ![i, j, k] = ![j, i.rev, k] := finThree_ext rfl rfl rfl

@[simp] lemma cubeActCell_faceRotYZ {n : ℕ} (i j k : Fin n) :
    cubeActCell faceRotYZ ![i, j, k] = ![i, k, j.rev] := finThree_ext rfl rfl rfl

private lemma perm_finThree_mem_words (π : Equiv.Perm (Fin 3)) :
    π ∈ ([1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
      Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1)] : List (Equiv.Perm (Fin 3))) := by
  revert π; decide

/-- All `24` proper cube rotations in `TauCeti.cubeRotationGroup` are generated by the `-90°` face
rotations `faceRotXY` and `faceRotYZ`. -/
theorem closure_faceRotXY_faceRotYZ :
    Subgroup.closure ({faceRotXY, faceRotYZ} : Set TauCeti.cubeRotationGroup) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  set H := Subgroup.closure ({faceRotXY, faceRotYZ} : Set TauCeti.cubeRotationGroup)
  have ha : faceRotXY ∈ H := Subgroup.subset_closure (by simp)
  have hb : faceRotYZ ∈ H := Subgroup.subset_closure (by simp)
  obtain ⟨σ, ε, hM⟩ := TauCeti.mem_cubeRotationGroup_iff.mp g.2
  have hword : ∃ h ∈ H, ∃ δ : Fin 3 → ℤˣ, ∀ i j : Fin 3,
      (h.1 : Matrix (Fin 3) (Fin 3) ℤ) i j = if σ.symm j = i then (δ j : ℤ) else 0 := by
    have hlist := perm_finThree_mem_words σ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, H.one_mem, ![1, 1, 1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨faceRotXY, ha, ![-1, 1, 1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨faceRotYZ, hb, ![1, -1, 1], fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨faceRotXY * faceRotYZ, H.mul_mem ha hb, ![-1, -1, 1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨faceRotYZ * faceRotXY, H.mul_mem hb ha, ![1, 1, 1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
    · exact ⟨faceRotXY * faceRotYZ * faceRotXY, H.mul_mem (H.mul_mem ha hb) ha, ![1, -1, 1],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩
  obtain ⟨h, hhH, δ, hH⟩ := hword
  set k : TauCeti.cubeRotationGroup := g * h
  let s : Fin 3 → ℤˣ := fun j ↦ ε (σ.symm j) * δ j
  have hk_entry : ∀ i j : Fin 3,
      (k.1 : Matrix (Fin 3) (Fin 3) ℤ) i j = if j = i then (s j : ℤ) else 0 := fun i j ↦ by
    have hmul : (k.1 : Matrix (Fin 3) (Fin 3) ℤ) i j =
        ∑ m : Fin 3, (g.1 : Matrix (Fin 3) (Fin 3) ℤ) i m *
          (h.1 : Matrix (Fin 3) (Fin 3) ℤ) m j := Matrix.mul_apply
    rw [hmul, Finset.sum_eq_single (σ.symm j)]
    · rw [hM i (σ.symm j), hH (σ.symm j) j]
      simp only [Equiv.apply_symm_apply, ↓reduceIte, s, Units.val_mul]
      split_ifs <;> simp
    · intro m _ hm
      rw [hH m j, ite_eq_right_iff.mpr (fun h_eq ↦ (hm h_eq.symm).elim), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hk_det : (s 0 : ℤ) * (s 1 : ℤ) * (s 2 : ℤ) = 1 := by
    have hdet := k.1.2
    rw [Matrix.det_fin_three] at hdet
    simp only [hk_entry] at hdet
    simpa [mul_assoc] using hdet
  have hk_mem : k ∈ H := by
    have eq_of_diag : ∀ (a b c : ℤ) (r : TauCeti.cubeRotationGroup),
        (s 0 : ℤ) = a → (s 1 : ℤ) = b → (s 2 : ℤ) = c →
        (∀ i j : Fin 3, (r.1 : Matrix (Fin 3) (Fin 3) ℤ) i j =
          ![![a, 0, 0], ![0, b, 0], ![0, 0, c]] i j) → k = r := by
      intro a b c r ha0 hb1 hc2 hr
      refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
      rw [hk_entry i j, hr i j]
      fin_cases i <;> fin_cases j <;> simp [ha0, hb1, hc2]
    rcases Int.units_eq_one_or (s 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s 2) with h2 | h2
    · rw [eq_of_diag 1 1 1 1 (by simp [h0]) (by simp [h1]) (by simp [h2])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)]
      exact H.one_mem
    · exfalso; simp [h0, h1, h2] at hk_det
    · exfalso; simp [h0, h1, h2] at hk_det
    · rw [eq_of_diag 1 (-1) (-1) (faceRotYZ ^ 2) (by simp [h0]) (by simp [h1]) (by simp [h2])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)]
      exact H.pow_mem hb 2
    · exfalso; simp [h0, h1, h2] at hk_det
    · rw [eq_of_diag (-1) 1 (-1) (faceRotXY ^ 2 * faceRotYZ ^ 2)
        (by simp [h0]) (by simp [h1]) (by simp [h2])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)]
      exact H.mul_mem (H.pow_mem ha 2) (H.pow_mem hb 2)
    · rw [eq_of_diag (-1) (-1) 1 (faceRotXY ^ 2) (by simp [h0]) (by simp [h1]) (by simp [h2])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)]
      exact H.pow_mem ha 2
    · exfalso; simp [h0, h1, h2] at hk_det
  exact (mul_inv_cancel_right g h) ▸ H.mul_mem hk_mem (H.inv_mem hhH)

/-! ### Supercube rotation, face projection, conjugates, and Latin transformations -/

namespace LatinSuperCube

/-- Rotate `L : LatinSuperCube 3 n` by a proper cube rotation `g : TauCeti.cubeRotationGroup`. -/
def rotate {n : ℕ} (g : TauCeti.cubeRotationGroup) (L : LatinSuperCube 3 n) :
    LatinSuperCube 3 n where
  rooks := L.rooks.map ⟨cubeActCell g, cubeActCell_injective g⟩
  two_le_hammingDist x hx y hy hne := by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
    dsimp only [Function.Embedding.coeFn_mk] at hne ⊢
    rw [hammingDist_cubeActCell]
    exact L.two_le_hammingDist hx₀ hy₀ (fun h ↦ hne (h ▸ rfl))
  card_rooks := (Finset.card_map _).trans L.card_rooks

lemma rotate_def {n : ℕ} (g : TauCeti.cubeRotationGroup) (L : LatinSuperCube 3 n) :
    L.rotate g = ⟨L.rooks.map ⟨cubeActCell g, cubeActCell_injective g⟩,
      (L.rotate g).two_le_hammingDist, (L.rotate g).card_rooks⟩ := rfl

@[simp, grind =] lemma mem_rooks_rotate_iff {n : ℕ} {g : TauCeti.cubeRotationGroup}
    {L : LatinSuperCube 3 n} {x : Fin 3 → Fin n} :
    x ∈ (L.rotate g).rooks ↔ cubeActCell g⁻¹ x ∈ L.rooks := by
  change x ∈ L.rooks.map ⟨cubeActCell g, cubeActCell_injective g⟩ ↔
    cubeActCell g⁻¹ x ∈ L.rooks
  rw [Finset.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
    fun h ↦ ⟨cubeActCell g⁻¹ x, h, cubeActCell_apply_inv_self g x⟩⟩

@[simp] theorem rotate_one {n : ℕ} (L : LatinSuperCube 3 n) :
    L.rotate (1 : TauCeti.cubeRotationGroup) = L := by
  ext x; simp [inv_one]

/-- Rotating by `g₂` and then by `g₁` equals rotating by `g₁ * g₂`. -/
theorem rotate_mul {n : ℕ} (g₁ g₂ : TauCeti.cubeRotationGroup) (L : LatinSuperCube 3 n) :
    L.rotate (g₁ * g₂) = (L.rotate g₂).rotate g₁ := by
  ext x; simp [mul_inv_rev, cubeActCell_mul]

/-- Left `MulAction` of `TauCeti.cubeRotationGroup` on `LatinSuperCube 3 n`. -/
instance instMulActionCubeRotation {n : ℕ} :
    MulAction TauCeti.cubeRotationGroup (LatinSuperCube 3 n) where
  smul := rotate
  one_smul := rotate_one
  mul_smul := rotate_mul

/-- Project `L : LatinSuperCube 3 n` onto the oriented cube face specified by
`g : TauCeti.cubeRotationGroup`. -/
noncomputable def projectFace {n : ℕ} (g : TauCeti.cubeRotationGroup) (L : LatinSuperCube 3 n) :
    _root_.LatinSquare (Fin n) := (L.rotate g).toLatinSquare

lemma projectFace_def {n : ℕ} (g : TauCeti.cubeRotationGroup) (L : LatinSuperCube 3 n) :
    L.projectFace g = (L.rotate g).toLatinSquare := rfl

@[simp] theorem projectFace_one {n : ℕ} (L : LatinSuperCube 3 n) :
    L.projectFace (1 : TauCeti.cubeRotationGroup) = L.toLatinSquare := by
  rw [projectFace_def, rotate_one]

@[simp] theorem projectFace_faceBAD {n : ℕ} (L : LatinSuperCube 3 n) :
    L.projectFace faceBAD = L.toLatinSquare := L.projectFace_one

private lemma rotate_eq_permuteLayers_parastrophy_of {n : ℕ} {g : TauCeti.cubeRotationGroup}
    {π : Equiv.Perm (Fin 3)} {τ : Fin 3 → Equiv.Perm (Fin n)} (hτ : τ⁻¹ = τ)
    (hact : ∀ x : Fin 3 → Fin n, cubeActCell g (permuteCell τ x ∘ ⇑π) = x)
    (L : LatinSuperCube 3 n) :
    L.rotate g =
      (LatinSquare.toSuperCube (_root_.LatinSquare.parastrophy π L.toLatinSquare)).permuteLayers
        τ := by
  ext x
  rw [mem_rooks_rotate_iff, mem_rooks_permuteLayers_iff, LatinSquare.rooks_toSuperCube,
    LatinSquare.mem_tripleFinset_parastrophy_iff, tripleFinset_toLatinSquare, hτ]
  have hinv : cubeActCell g⁻¹ x = permuteCell τ x ∘ ⇑π :=
    cubeActCell_injective g ((cubeActCell_apply_inv_self g x).trans (hact x).symm)
  rw [hinv]

private lemma projectFace_eq_isotopicMap_parastrophy_of {n : ℕ} {g : TauCeti.cubeRotationGroup}
    {π : Equiv.Perm (Fin 3)} {τ : Fin 3 → Equiv.Perm (Fin n)} (hτ : τ⁻¹ = τ)
    (hact : ∀ x : Fin 3 → Fin n, cubeActCell g (permuteCell τ x ∘ ⇑π) = x)
    (L : LatinSuperCube 3 n) :
    L.projectFace g =
      (_root_.LatinSquare.parastrophy π L.toLatinSquare).isotopicMap (τ 0) (τ 1) (τ 2) := by
  rw [projectFace_def, rotate_eq_permuteLayers_parastrophy_of hτ hact L,
    toLatinSquare_permuteLayers, toLatinSquare_toSuperCube]

/-- Projecting `L` onto any right-handed cube face frame `g` yields a paratope of
`L.toLatinSquare`. -/
theorem paratopic_projectFace {n : ℕ} (g : TauCeti.cubeRotationGroup)
    (L : LatinSuperCube 3 n) :
    _root_.LatinSquare.Paratopic L.toLatinSquare (L.projectFace g) := by
  obtain ⟨π, ε, hM⟩ := TauCeti.mem_cubeRotationGroup_iff.mp g.2
  let τ : Fin 3 → Equiv.Perm (Fin n) := fun i ↦ if ε (π.symm i) = -1 then finRevPerm n else 1
  have hτ : τ⁻¹ = τ := by funext i; dsimp only [Pi.inv_apply, τ]; split_ifs <;> simp
  have hact : ∀ x : Fin 3 → Fin n, cubeActCell g (permuteCell τ x ∘ ⇑π) = x := fun x ↦ by
    funext i
    rw [cubeActCell_apply_of_mem hM]
    dsimp only [Function.comp_apply, permuteCell_apply, τ]
    rw [π.apply_symm_apply]
    split_ifs <;> simp
  rw [projectFace_eq_isotopicMap_parastrophy_of hτ hact L]
  exact (LatinSquare.paratopic_parastrophy L.toLatinSquare π).trans
    (LatinSquare.Isotopic.paratopic
      ((_root_.LatinSquare.parastrophy π L.toLatinSquare).isotopic_isotopicMap _ _ _))

/-- Projecting `L` onto `[DAF]` produces `parastrophy (swap 0 1 * swap 0 2) L.toLatinSquare`. -/
theorem projectFace_faceDAF_eq_parastrophy {n : ℕ} (L : LatinSuperCube 3 n) :
    L.projectFace faceDAF =
      _root_.LatinSquare.parastrophy (Equiv.swap 0 1 * Equiv.swap 0 2) L.toLatinSquare := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hact : ∀ x : Fin 3 → Fin n,
      cubeActCell faceDAF (permuteCell (1 : Fin 3 → Equiv.Perm (Fin n)) x ∘ ⇑π) = x := fun x ↦
    finThree_ext rfl rfl rfl
  rw [projectFace_eq_isotopicMap_parastrophy_of (τ := 1) inv_one hact L]
  ext a b; rfl

/-- Projecting `L` onto `[FAB]` produces `parastrophy (swap 0 2 * swap 0 1) L.toLatinSquare`. -/
theorem projectFace_faceFAB_eq_parastrophy {n : ℕ} (L : LatinSuperCube 3 n) :
    L.projectFace faceFAB =
      _root_.LatinSquare.parastrophy (Equiv.swap 0 2 * Equiv.swap 0 1) L.toLatinSquare := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hact : ∀ x : Fin 3 → Fin n,
      cubeActCell faceFAB (permuteCell (1 : Fin 3 → Equiv.Perm (Fin n)) x ∘ ⇑π) = x := fun x ↦
    finThree_ext rfl rfl rfl
  rw [projectFace_eq_isotopicMap_parastrophy_of (τ := 1) inv_one hact L]
  ext a b; rfl

/-- Projecting `L` onto the cover face `[EFG]` yields `isotopicMap 1 1 (finRevPerm n)` of the
transpose parastrophe `parastrophy (swap 0 1) L.toLatinSquare`. -/
theorem projectFace_faceEFG_eq_isotopicMap_parastrophy {n : ℕ} (L : LatinSuperCube 3 n) :
    L.projectFace faceEFG =
      (_root_.LatinSquare.parastrophy (Equiv.swap 0 1) L.toLatinSquare).isotopicMap
        1 1 (finRevPerm n) := by
  let τ : Fin 3 → Equiv.Perm (Fin n) := ![1, 1, finRevPerm n]
  have hτ : τ⁻¹ = τ := finThree_ext rfl rfl (finRevPerm_inv n)
  have hact : ∀ x : Fin 3 → Fin n,
      cubeActCell faceEFG (permuteCell τ x ∘ ⇑(Equiv.swap 0 1)) = x := fun x ↦
    finThree_ext rfl rfl (Fin.rev_rev (x 2))
  exact projectFace_eq_isotopicMap_parastrophy_of hτ hact L

/-- Bottom-face projection onto `[BAD]` is a primary conjugate of `L.toLatinSquare`. -/
theorem isPrimaryConjugate_projectFace_faceBAD {n : ℕ} (L : LatinSuperCube 3 n) :
    LatinSquare.IsPrimaryConjugate L.toLatinSquare (L.projectFace faceBAD) :=
  L.projectFace_faceBAD ▸ LatinSquare.IsPrimaryConjugate.refl L.toLatinSquare

/-- Face projection onto `[DAF]` is a primary conjugate of `L.toLatinSquare`. -/
theorem isPrimaryConjugate_projectFace_faceDAF {n : ℕ} (L : LatinSuperCube 3 n) :
    LatinSquare.IsPrimaryConjugate L.toLatinSquare (L.projectFace faceDAF) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, L.projectFace_faceDAF_eq_parastrophy⟩

/-- Face projection onto `[FAB]` is a primary conjugate of `L.toLatinSquare`. -/
theorem isPrimaryConjugate_projectFace_faceFAB {n : ℕ} (L : LatinSuperCube 3 n) :
    LatinSquare.IsPrimaryConjugate L.toLatinSquare (L.projectFace faceFAB) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, L.projectFace_faceFAB_eq_parastrophy⟩

private lemma perm_finThree_of_sign_eq_one {π : Equiv.Perm (Fin 3)}
    (hsign : Equiv.Perm.sign π = 1) :
    π = 1 ∨ π = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ π = Equiv.swap 0 2 * Equiv.swap 0 1 := by
  revert π hsign; decide

/-- The primary conjugates of `L.toLatinSquare` are precisely the projections of `L` onto the three
origin-incident faces `faceBAD`, `faceDAF`, and `faceFAB`. -/
theorem isPrimaryConjugate_iff_projectFace_origin {n : ℕ} (L : LatinSuperCube 3 n)
    (Q' : _root_.LatinSquare (Fin n)) :
    LatinSquare.IsPrimaryConjugate L.toLatinSquare Q' ↔
      Q' = L.projectFace faceBAD ∨ Q' = L.projectFace faceDAF ∨ Q' = L.projectFace faceFAB := by
  refine ⟨fun ⟨π, hsign, hQ'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases perm_finThree_of_sign_eq_one hsign with rfl | rfl | rfl
    · exact Or.inl (by rw [hQ', _root_.LatinSquare.parastrophy_one, projectFace_faceBAD])
    · exact Or.inr (Or.inl (hQ'.trans L.projectFace_faceDAF_eq_parastrophy.symm))
    · exact Or.inr (Or.inr (hQ'.trans L.projectFace_faceFAB_eq_parastrophy.symm))
  · rcases h with rfl | rfl | rfl
    exacts [L.isPrimaryConjugate_projectFace_faceBAD, L.isPrimaryConjugate_projectFace_faceDAF,
      L.isPrimaryConjugate_projectFace_faceFAB]

private lemma projectFace_centralSymmetry_of {n : ℕ} (g : TauCeti.cubeRotationGroup)
    (π : Equiv.Perm (Fin 3))
    (hact : ∀ x : Fin 3 → Fin n, cubeActCell g (fun i ↦ (x (π i)).rev) = x)
    (L : LatinSuperCube 3 n) :
    L.centralSymmetry.projectFace g = _root_.LatinSquare.parastrophy π L.toLatinSquare := by
  have hrot : L.centralSymmetry.rotate g =
      LatinSquare.toSuperCube (_root_.LatinSquare.parastrophy π L.toLatinSquare) := by
    ext x
    rw [mem_rooks_rotate_iff, mem_rooks_centralSymmetry_iff, LatinSquare.rooks_toSuperCube,
      LatinSquare.mem_tripleFinset_parastrophy_iff, tripleFinset_toLatinSquare]
    have hinv : (fun i : Fin 3 ↦ (cubeActCell g⁻¹ x i).rev) = x ∘ ⇑π := by
      have hg : cubeActCell g⁻¹ x = fun i ↦ (x (π i)).rev :=
        cubeActCell_injective g ((cubeActCell_apply_inv_self g x).trans (hact x).symm)
      funext i; rw [hg, Fin.rev_rev]; rfl
    rw [hinv]
  rw [projectFace_def, hrot, toLatinSquare_toSuperCube]

/-- Projecting `L.centralSymmetry` onto `[GHE]` yields `parastrophy (swap 0 1) L.toLatinSquare`. -/
theorem projectFace_centralSymmetry_faceGHE_eq_parastrophy {n : ℕ} (L : LatinSuperCube 3 n) :
    L.centralSymmetry.projectFace faceGHE =
      _root_.LatinSquare.parastrophy (Equiv.swap 0 1) L.toLatinSquare :=
  projectFace_centralSymmetry_of faceGHE (Equiv.swap 0 1)
    (fun x ↦ finThree_ext (Fin.rev_rev (x 0)) (Fin.rev_rev (x 1)) (Fin.rev_rev (x 2))) L

/-- Projecting `L.centralSymmetry` onto `[EHC]` yields `parastrophy (swap 1 2) L.toLatinSquare`. -/
theorem projectFace_centralSymmetry_faceEHC_eq_parastrophy {n : ℕ} (L : LatinSuperCube 3 n) :
    L.centralSymmetry.projectFace faceEHC =
      _root_.LatinSquare.parastrophy (Equiv.swap 1 2) L.toLatinSquare :=
  projectFace_centralSymmetry_of faceEHC (Equiv.swap 1 2)
    (fun x ↦ finThree_ext (Fin.rev_rev (x 0)) (Fin.rev_rev (x 1)) (Fin.rev_rev (x 2))) L

/-- Projecting `L.centralSymmetry` onto `[CHG]` yields `parastrophy (swap 0 2) L.toLatinSquare`. -/
theorem projectFace_centralSymmetry_faceCHG_eq_parastrophy {n : ℕ} (L : LatinSuperCube 3 n) :
    L.centralSymmetry.projectFace faceCHG =
      _root_.LatinSquare.parastrophy (Equiv.swap 0 2) L.toLatinSquare :=
  projectFace_centralSymmetry_of faceCHG (Equiv.swap 0 2)
    (fun x ↦ finThree_ext (Fin.rev_rev (x 0)) (Fin.rev_rev (x 1)) (Fin.rev_rev (x 2))) L

/-- Projecting `L.centralSymmetry` onto `[GHE]` gives a secondary conjugate of `L.toLatinSquare`. -/
theorem isSecondaryConjugate_projectFace_centralSymmetry_faceGHE {n : ℕ}
    (L : LatinSuperCube 3 n) :
    LatinSquare.IsSecondaryConjugate L.toLatinSquare (L.centralSymmetry.projectFace faceGHE) :=
  ⟨Equiv.swap 0 1, by decide, L.projectFace_centralSymmetry_faceGHE_eq_parastrophy⟩

/-- Projecting `L.centralSymmetry` onto `[EHC]` gives a secondary conjugate of `L.toLatinSquare`. -/
theorem isSecondaryConjugate_projectFace_centralSymmetry_faceEHC {n : ℕ}
    (L : LatinSuperCube 3 n) :
    LatinSquare.IsSecondaryConjugate L.toLatinSquare (L.centralSymmetry.projectFace faceEHC) :=
  ⟨Equiv.swap 1 2, by decide, L.projectFace_centralSymmetry_faceEHC_eq_parastrophy⟩

/-- Projecting `L.centralSymmetry` onto `[CHG]` gives a secondary conjugate of `L.toLatinSquare`. -/
theorem isSecondaryConjugate_projectFace_centralSymmetry_faceCHG {n : ℕ}
    (L : LatinSuperCube 3 n) :
    LatinSquare.IsSecondaryConjugate L.toLatinSquare (L.centralSymmetry.projectFace faceCHG) :=
  ⟨Equiv.swap 0 2, by decide, L.projectFace_centralSymmetry_faceCHG_eq_parastrophy⟩

private lemma perm_finThree_of_sign_eq_neg_one {π : Equiv.Perm (Fin 3)}
    (hsign : Equiv.Perm.sign π = -1) :
    π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨ π = Equiv.swap 0 2 := by
  revert π hsign; decide

/-- The secondary conjugates of `L.toLatinSquare` are precisely the projections of
`L.centralSymmetry` onto the three vertex-`H` faces `faceGHE`, `faceEHC`, and `faceCHG`. -/
theorem isSecondaryConjugate_iff_projectFace_centralSymmetry {n : ℕ} (L : LatinSuperCube 3 n)
    (Q' : _root_.LatinSquare (Fin n)) :
    LatinSquare.IsSecondaryConjugate L.toLatinSquare Q' ↔
      Q' = L.centralSymmetry.projectFace faceGHE ∨
        Q' = L.centralSymmetry.projectFace faceEHC ∨
        Q' = L.centralSymmetry.projectFace faceCHG := by
  refine ⟨fun ⟨π, hsign, hQ'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases perm_finThree_of_sign_eq_neg_one hsign with rfl | rfl | rfl
    · exact Or.inl (hQ'.trans L.projectFace_centralSymmetry_faceGHE_eq_parastrophy.symm)
    · exact Or.inr (Or.inl (hQ'.trans L.projectFace_centralSymmetry_faceEHC_eq_parastrophy.symm))
    · exact Or.inr (Or.inr (hQ'.trans L.projectFace_centralSymmetry_faceCHG_eq_parastrophy.symm))
  · rcases h with rfl | rfl | rfl
    exacts [L.isSecondaryConjugate_projectFace_centralSymmetry_faceGHE,
      L.isSecondaryConjugate_projectFace_centralSymmetry_faceEHC,
      L.isSecondaryConjugate_projectFace_centralSymmetry_faceCHG]

/-- Rotating `L` by `-90°` (`faceRotXY`) yields the bottom-face Latin square with `(i, j)`-entry
`L.toLatinSquare j.rev i` (`Q(j, n + 1 - i, k)`). -/
@[simp] theorem toLatinSquare_rotate_faceRotXY_apply {n : ℕ} (L : LatinSuperCube 3 n)
    (i j : Fin n) :
    (L.rotate faceRotXY).toLatinSquare i j = L.toLatinSquare j.rev i := by
  rw [toLatinSquare_apply_eq_iff, mem_rooks_rotate_iff]
  have hrot : cubeActCell faceRotXY ![j.rev, i, L.toLatinSquare j.rev i] =
      ![i, j, L.toLatinSquare j.rev i] :=
    finThree_ext rfl (Fin.rev_rev j) rfl
  have hinv : cubeActCell faceRotXY⁻¹ ![i, j, L.toLatinSquare j.rev i] =
      ![j.rev, i, L.toLatinSquare j.rev i] :=
    cubeActCell_injective faceRotXY ((cubeActCell_apply_inv_self faceRotXY _).trans hrot.symm)
  rw [hinv, ← toLatinSquare_apply_eq_iff]

/-- Reversing the columns of `(L.rotate faceRotXY).toLatinSquare` recovers
`L.toLatinSquare.transpose`. -/
theorem isotopicMap_toLatinSquare_rotate_faceRotXY {n : ℕ} (L : LatinSuperCube 3 n) :
    ((L.rotate faceRotXY).toLatinSquare).isotopicMap 1 (finRevPerm n) 1 =
      L.toLatinSquare.transpose := by
  ext i j; simp [toLatinSquare_rotate_faceRotXY_apply]; rfl

/-- Rotating `L` by `faceRotXY` yields a bottom-face Latin square paratopic to `L.toLatinSquare`. -/
theorem paratopic_toLatinSquare_rotate_faceRotXY {n : ℕ} (L : LatinSuperCube 3 n) :
    _root_.LatinSquare.Paratopic L.toLatinSquare (L.rotate faceRotXY).toLatinSquare :=
  L.paratopic_projectFace faceRotXY

/-! ### Definition 3.5 and Theorem 3.9: Latin transformations and main class equivalence -/

/-- `L₁.IsLatinTransformed L₂` holds when `L₂` is obtained from `L₁` by a finite sequence of
coordinate layer permutations (`permuteLayers`) and proper cube rotations (`rotate`). -/
inductive IsLatinTransformed {n : ℕ} : LatinSuperCube 3 n → LatinSuperCube 3 n → Prop
  /-- Every `3`-dimensional Latin supercube is obtained from itself by zero steps. -/
  | refl (L : LatinSuperCube 3 n) : IsLatinTransformed L L
  /-- Applying a coordinate layer permutation `permuteLayers σ` preserves `IsLatinTransformed`. -/
  | permuteLayers {L₁ L₂ : LatinSuperCube 3 n} (σ : Fin 3 → Equiv.Perm (Fin n)) :
      IsLatinTransformed L₁ L₂ → IsLatinTransformed L₁ (L₂.permuteLayers σ)
  /-- Applying a proper cube rotation `rotate g` preserves `IsLatinTransformed`. -/
  | rotate {L₁ L₂ : LatinSuperCube 3 n} (g : TauCeti.cubeRotationGroup) :
      IsLatinTransformed L₁ L₂ → IsLatinTransformed L₁ (L₂.rotate g)

/-- Single-step layer permutation `L ↦ L.permuteLayers σ` is a Latin transformation. -/
theorem IsLatinTransformed.of_permuteLayers {n : ℕ} (L : LatinSuperCube 3 n)
    (σ : Fin 3 → Equiv.Perm (Fin n)) : L.IsLatinTransformed (L.permuteLayers σ) :=
  (IsLatinTransformed.refl L).permuteLayers σ

/-- Single-step proper cube rotation `L ↦ L.rotate g` is a Latin transformation. -/
theorem IsLatinTransformed.of_rotate {n : ℕ} (L : LatinSuperCube 3 n)
    (g : TauCeti.cubeRotationGroup) : L.IsLatinTransformed (L.rotate g) :=
  (IsLatinTransformed.refl L).rotate g

/-- Isotopic `3`-dimensional Latin supercubes are related by `IsLatinTransformed`. -/
theorem IsLatinTransformed.of_isotopic {n : ℕ} {L₁ L₂ : LatinSuperCube 3 n}
    (h : L₁.Isotopic L₂) : L₁.IsLatinTransformed L₂ := by
  obtain ⟨σ, rfl⟩ := h; exact IsLatinTransformed.of_permuteLayers L₁ σ

/-- `IsLatinTransformed` is transitive. -/
theorem IsLatinTransformed.trans {n : ℕ} {L₁ L₂ L₃ : LatinSuperCube 3 n}
    (h₁₂ : L₁.IsLatinTransformed L₂) (h₂₃ : L₂.IsLatinTransformed L₃) :
    L₁.IsLatinTransformed L₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | permuteLayers σ _ ih => exact ih.permuteLayers σ
  | rotate g _ ih => exact ih.rotate g

/-- `IsLatinTransformed` is symmetric. -/
theorem IsLatinTransformed.symm {n : ℕ} {L₁ L₂ : LatinSuperCube 3 n}
    (h : L₁.IsLatinTransformed L₂) : L₂.IsLatinTransformed L₁ := by
  induction h with
  | refl => exact IsLatinTransformed.refl L₁
  | @permuteLayers L₀ σ _ ih =>
    exact (show (L₀.permuteLayers σ).IsLatinTransformed L₀ by
      simpa [permuteLayers_comp] using
        IsLatinTransformed.of_permuteLayers (L₀.permuteLayers σ) σ⁻¹).trans ih
  | @rotate L₀ g _ ih =>
    exact (show (L₀.rotate g).IsLatinTransformed L₀ by
      simpa [← rotate_mul] using IsLatinTransformed.of_rotate (L₀.rotate g) g⁻¹).trans ih

/-- `IsLatinTransformed` is an equivalence relation on `LatinSuperCube 3 n`. -/
theorem isLatinTransformed_equivalence (n : ℕ) : Equivalence (IsLatinTransformed (n := n)) :=
  ⟨IsLatinTransformed.refl, IsLatinTransformed.symm, IsLatinTransformed.trans⟩

/-- Setoid on `LatinSuperCube 3 n` defined by `IsLatinTransformed`. -/
def latinTransformSetoid (n : ℕ) : Setoid (LatinSuperCube 3 n) :=
  ⟨IsLatinTransformed, isLatinTransformed_equivalence n⟩

lemma latinTransformSetoid_def (n : ℕ) :
    latinTransformSetoid n = ⟨IsLatinTransformed, isLatinTransformed_equivalence n⟩ := rfl

@[simp, grind =] lemma latinTransformSetoid_rel_iff {n : ℕ} {L₁ L₂ : LatinSuperCube 3 n} :
    (latinTransformSetoid n).r L₁ L₂ ↔ L₁.IsLatinTransformed L₂ := Iff.rfl

/-- Two `3`-dimensional Latin supercubes are related by Latin transformations iff their bottom-face
projections are paratopic. -/
theorem isLatinTransformed_iff_paratopic_toLatinSquare {n : ℕ} {L L' : LatinSuperCube 3 n} :
    L.IsLatinTransformed L' ↔ _root_.LatinSquare.Paratopic L.toLatinSquare L'.toLatinSquare := by
  refine ⟨fun h ↦ ?_, fun hpara ↦ ?_⟩
  · induction h with
    | refl => exact _root_.LatinSquare.Paratopic.refl L.toLatinSquare
    | @permuteLayers L₀ σ _ ih =>
      rw [toLatinSquare_permuteLayers]
      exact ih.trans
        (LatinSquare.Isotopic.paratopic (L₀.toLatinSquare.isotopic_isotopicMap (σ 0) (σ 1) (σ 2)))
    | @rotate L₀ g _ ih => exact ih.trans (L₀.paratopic_projectFace g)
  · obtain ⟨π, hiso⟩ := _root_.LatinSquare.paratopic_iff.mp hpara.symm
    rcases LatinSquare.isPrimaryConjugate_or_isSecondaryConjugate_of_parastrophy
        L.toLatinSquare π with hprim | hsec
    · rw [isPrimaryConjugate_iff_projectFace_origin] at hprim
      have hrot : ∃ g : TauCeti.cubeRotationGroup,
          L.projectFace g = _root_.LatinSquare.parastrophy π L.toLatinSquare := by
        rcases hprim with h | h | h
        exacts [⟨faceBAD, h.symm⟩, ⟨faceDAF, h.symm⟩, ⟨faceFAB, h.symm⟩]
      obtain ⟨g, hg⟩ := hrot
      rw [← hg, projectFace_def, isotopic_toLatinSquare_iff] at hiso
      exact (IsLatinTransformed.of_rotate L g).trans (IsLatinTransformed.of_isotopic hiso.symm)
    · rw [isSecondaryConjugate_iff_projectFace_centralSymmetry] at hsec
      have hrot : ∃ g : TauCeti.cubeRotationGroup,
          L.centralSymmetry.projectFace g =
            _root_.LatinSquare.parastrophy π L.toLatinSquare := by
        rcases hsec with h | h | h
        exacts [⟨faceGHE, h.symm⟩, ⟨faceEHC, h.symm⟩, ⟨faceCHG, h.symm⟩]
      obtain ⟨g, hg⟩ := hrot
      rw [← hg, projectFace_def, isotopic_toLatinSquare_iff] at hiso
      exact ((IsLatinTransformed.of_isotopic L.isotopic_centralSymmetry).rotate g).trans
        (IsLatinTransformed.of_isotopic hiso.symm)

/-- For every `L : LatinSuperCube 3 n` and every face frame `g : TauCeti.cubeRotationGroup` with
face projection `Q = L.projectFace g`, the supercubes `L'` obtained from `L` by Latin
transformations are all and only those derived by composition `LatinSquare.toSuperCube Q'` from
paratopes `Q'` of `Q`. -/
theorem isLatinTransformed_iff_exists_paratopic_toSuperCube {n : ℕ}
    (L : LatinSuperCube 3 n) (g : TauCeti.cubeRotationGroup) (L' : LatinSuperCube 3 n) :
    L.IsLatinTransformed L' ↔
      ∃ Q' : _root_.LatinSquare (Fin n),
        _root_.LatinSquare.Paratopic (L.projectFace g) Q' ∧ L' = LatinSquare.toSuperCube Q' := by
  have hrot : L.IsLatinTransformed L' ↔ (L.rotate g).IsLatinTransformed L' :=
    ⟨fun h ↦ (IsLatinTransformed.of_rotate L g).symm.trans h,
      fun h ↦ (IsLatinTransformed.of_rotate L g).trans h⟩
  rw [hrot, isLatinTransformed_iff_paratopic_toLatinSquare, ← projectFace_def]
  exact ⟨fun h ↦ ⟨L'.toLatinSquare, h, L'.toSuperCube_toLatinSquare.symm⟩,
    fun ⟨Q', hQ', hL'⟩ ↦ by rwa [hL', toLatinSquare_toSuperCube]⟩

/-- Set-equality form of Theorem 3.9: the set of `3`-dimensional Latin supercubes obtained from
`L` by Latin transformations equals the image under `LatinSquare.toSuperCube` of the paratopism
class of the face projection `L.projectFace g`. -/
theorem setOf_isLatinTransformed_eq_image_toSuperCube {n : ℕ}
    (L : LatinSuperCube 3 n) (g : TauCeti.cubeRotationGroup) :
    {L' : LatinSuperCube 3 n | L.IsLatinTransformed L'} =
      LatinSquare.toSuperCube ''
        {Q' : _root_.LatinSquare (Fin n) | _root_.LatinSquare.Paratopic (L.projectFace g) Q'} := by
  ext L'
  simp only [Set.mem_ofPred_eq, Set.mem_image,
    isLatinTransformed_iff_exists_paratopic_toSuperCube L g L']
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

end LatinSuperCube

namespace LatinSquare

/-- Two Latin squares on `Fin n` are paratopic iff their composed `3`-dimensional supercubes are
related by `IsLatinTransformed`. -/
theorem paratopic_iff_isLatinTransformed_toSuperCube {n : ℕ}
    {Q₁ Q₂ : _root_.LatinSquare (Fin n)} :
    _root_.LatinSquare.Paratopic Q₁ Q₂ ↔
      (toSuperCube Q₁).IsLatinTransformed (toSuperCube Q₂) := by
  rw [LatinSuperCube.isLatinTransformed_iff_paratopic_toLatinSquare,
    LatinSuperCube.toLatinSquare_toSuperCube, LatinSuperCube.toLatinSquare_toSuperCube]

/-- Canonical bijection ("One Cube Represents One Main Class") between main classes of Latin squares
of order `n` and Latin-transformation classes of `3`-dimensional Latin supercubes. -/
noncomputable def equivMainClass (n : ℕ) :
    MainClass (Fin n) ≃ Quotient (LatinSuperCube.latinTransformSetoid n) :=
  Quotient.congr (equivSuperCube n) fun Q₁ Q₂ ↦ by
    rw [mainClassSetoid_rel_iff, LatinSuperCube.latinTransformSetoid_rel_iff,
      equivSuperCube_apply, equivSuperCube_apply, paratopic_iff_isLatinTransformed_toSuperCube]

lemma equivMainClass_def (n : ℕ) :
    equivMainClass n =
      Quotient.congr (equivSuperCube n) (fun Q₁ Q₂ ↦ by
        rw [mainClassSetoid_rel_iff, LatinSuperCube.latinTransformSetoid_rel_iff,
          equivSuperCube_apply, equivSuperCube_apply,
          paratopic_iff_isLatinTransformed_toSuperCube]) := rfl

@[simp, grind =] lemma equivMainClass_mk {n : ℕ} (Q : _root_.LatinSquare (Fin n)) :
    equivMainClass n (mainClass Q) =
      Quotient.mk (LatinSuperCube.latinTransformSetoid n) (toSuperCube Q) := rfl

@[simp, grind =] lemma equivMainClass_symm_mk {n : ℕ} (L : LatinSuperCube 3 n) :
    (equivMainClass n).symm (Quotient.mk (LatinSuperCube.latinTransformSetoid n) L) =
      mainClass L.toLatinSquare := rfl

/-! ### Non-vacuity and separation witnesses on `Fin 3` and `Fin 4` -/

/-- Binary-digit bijection between `Fin 4` and `Fin 2 × Fin 2`. -/
def finFourEquivProd : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun x := (⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv x := Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- The Klein four-group (`ℤ/2ℤ × ℤ/2ℤ`) addition table transported to `Fin 4`. -/
def kleinFour : _root_.LatinSquare (Fin 4) where
  toFun i j := finFourEquivProd.symm (finFourEquivProd i + finFourEquivProd j)
  row_bijective i :=
    finFourEquivProd.symm.bijective.comp
      ((Equiv.addLeft (finFourEquivProd i)).bijective.comp finFourEquivProd.bijective)
  col_bijective j :=
    finFourEquivProd.symm.bijective.comp
      ((Equiv.addRight (finFourEquivProd j)).bijective.comp finFourEquivProd.bijective)

lemma kleinFour_def :
    kleinFour = ⟨fun i j ↦ finFourEquivProd.symm (finFourEquivProd i + finFourEquivProd j),
      kleinFour.row_bijective, kleinFour.col_bijective⟩ := rfl

@[simp, grind =] lemma kleinFour_apply (i j : Fin 4) :
    kleinFour i j = finFourEquivProd.symm (finFourEquivProd i + finFourEquivProd j) := rfl

private lemma prod_finTwo_add_self (a : Fin 2 × Fin 2) : a + a = 0 := by revert a; decide

private lemma kleinFour_mem_tripleFinset_iff (t : Fin 3 → Fin 4) :
    t ∈ tripleFinset kleinFour ↔ ∑ i : Fin 3, finFourEquivProd (t i) = 0 := by
  rw [mem_tripleFinset_iff, kleinFour_apply, finFourEquivProd.symm_apply_eq, sum_fin_three]
  refine ⟨fun h ↦ by rw [h, prod_finTwo_add_self], fun h ↦ ?_⟩
  calc finFourEquivProd (t 0) + finFourEquivProd (t 1)
    _ = finFourEquivProd (t 0) + finFourEquivProd (t 1) +
          (finFourEquivProd (t 2) + finFourEquivProd (t 2)) := by
          rw [prod_finTwo_add_self, add_zero]
    _ = finFourEquivProd (t 2) := by rw [← add_assoc, h, zero_add]

/-- Every `π`-parastrophe of `LatinSquare.kleinFour` equals `LatinSquare.kleinFour` itself. -/
@[simp] theorem parastrophy_kleinFour (π : Equiv.Perm (Fin 3)) :
    parastrophy π kleinFour = kleinFour := by
  apply tripleFinset_injective; ext t
  rw [mem_tripleFinset_parastrophy_iff, kleinFour_mem_tripleFinset_iff,
    kleinFour_mem_tripleFinset_iff,
    show (∑ i : Fin 3, finFourEquivProd ((t ∘ ⇑π) i)) = ∑ i : Fin 3, finFourEquivProd (t i) from
      Equiv.sum_comp π (fun i ↦ finFourEquivProd (t i))]

private lemma kleinFour_quadrangle (r₁ r₂ c₁ c₂ : Fin 4)
    (h : kleinFour r₁ c₁ = kleinFour r₂ c₂) : kleinFour r₁ c₂ = kleinFour r₂ c₁ := by
  simp only [kleinFour_apply, EmbeddingLike.apply_eq_iff_eq] at h ⊢
  calc finFourEquivProd r₁ + finFourEquivProd c₂
    _ = (finFourEquivProd r₁ + finFourEquivProd c₁) +
          (finFourEquivProd c₁ + finFourEquivProd c₂) := by
          rw [add_assoc, ← add_assoc (finFourEquivProd c₁), prod_finTwo_add_self, zero_add]
    _ = (finFourEquivProd r₂ + finFourEquivProd c₂) +
          (finFourEquivProd c₁ + finFourEquivProd c₂) := by rw [h]
    _ = finFourEquivProd r₂ + finFourEquivProd c₁ := by
          rw [add_comm (finFourEquivProd c₁), add_assoc, ← add_assoc (finFourEquivProd c₂),
            prod_finTwo_add_self, zero_add]

/-- On `Fin 4`, `_root_.LatinSquare.add (Fin 4)` and `LatinSquare.kleinFour` lie in distinct main
classes. -/
theorem not_paratopic_add_kleinFour :
    ¬ _root_.LatinSquare.Paratopic (_root_.LatinSquare.add (Fin 4)) kleinFour := by
  intro h
  obtain ⟨π, hiso⟩ := _root_.LatinSquare.paratopic_iff.mp h
  rw [parastrophy_kleinFour, isotopic_iff] at hiso
  obtain ⟨φ⟩ := hiso
  have h0 : kleinFour (φ.rowEquiv 0) (φ.colEquiv 0) =
      kleinFour (φ.rowEquiv 3) (φ.colEquiv 1) := by rw [← φ.map_apply, ← φ.map_apply]; rfl
  have h1 : (_root_.LatinSquare.add (Fin 4)) 0 1 = (_root_.LatinSquare.add (Fin 4)) 3 0 :=
    φ.symEquiv.injective (by rw [φ.map_apply, φ.map_apply]; exact kleinFour_quadrangle _ _ _ _ h0)
  revert h1; decide

/-- There exist at least two distinct main classes of Latin squares of order `4`. -/
instance instNontrivialMainClassFinFour : Nontrivial (MainClass (Fin 4)) :=
  ⟨⟨mainClass (_root_.LatinSquare.add (Fin 4)), mainClass kleinFour,
    fun h ↦ not_paratopic_add_kleinFour (mainClass_eq_iff.mp h)⟩⟩

end LatinSquare

namespace LatinSuperCube

/-- On `Fin 3`, there exist two distinct `3`-dimensional Latin supercubes related by
`IsLatinTransformed` (`LatinSquare.toSuperCube (_root_.LatinSquare.sub (Fin 3))` and its transpose
supercube). -/
theorem exists_ne_and_isLatinTransformed_three :
    ∃ L₁ L₂ : LatinSuperCube 3 3, L₁ ≠ L₂ ∧ L₁.IsLatinTransformed L₂ :=
  ⟨LatinSquare.toSuperCube (_root_.LatinSquare.sub (Fin 3)),
    LatinSquare.toSuperCube (_root_.LatinSquare.sub (Fin 3)).transpose,
    fun h ↦ _root_.LatinSquare.transpose_sub_finThree_ne
      (LatinSquare.toSuperCube_inj.mp h).symm,
    by rw [← LatinSquare.paratopic_iff_isLatinTransformed_toSuperCube,
         ← _root_.LatinSquare.parastrophy_swap_zero_one]
       exact LatinSquare.paratopic_parastrophy
         (_root_.LatinSquare.sub (Fin 3)) (Equiv.swap 0 1)⟩

/-- On `Fin 4`, `LatinSquare.toSuperCube (_root_.LatinSquare.add (Fin 4))` and
`LatinSquare.toSuperCube LatinSquare.kleinFour` are not Latin-transformed to each other. -/
theorem not_isLatinTransformed_add_kleinFour :
    ¬ (LatinSquare.toSuperCube (_root_.LatinSquare.add (Fin 4))).IsLatinTransformed
        (LatinSquare.toSuperCube LatinSquare.kleinFour) :=
  fun h ↦ LatinSquare.not_paratopic_add_kleinFour
    (LatinSquare.paratopic_iff_isLatinTransformed_toSuperCube.mpr h)

/-- On `Fin 4`, `LatinSquare.toSuperCube (_root_.LatinSquare.add (Fin 4))` and
`LatinSquare.toSuperCube LatinSquare.kleinFour` are not isotopic. -/
theorem not_isotopic_add_kleinFour :
    ¬ (LatinSquare.toSuperCube (_root_.LatinSquare.add (Fin 4))).Isotopic
        (LatinSquare.toSuperCube LatinSquare.kleinFour) :=
  fun h ↦ not_isLatinTransformed_add_kleinFour (IsLatinTransformed.of_isotopic h)

/-- There exist at least two distinct Latin-transformation classes of `3`-dimensional Latin
supercubes of order `4`. -/
instance instNontrivialLatinTransformQuotientFour :
    Nontrivial (Quotient (latinTransformSetoid 4)) :=
  ⟨⟨Quotient.mk (latinTransformSetoid 4)
      (LatinSquare.toSuperCube (_root_.LatinSquare.add (Fin 4))),
    Quotient.mk (latinTransformSetoid 4) (LatinSquare.toSuperCube LatinSquare.kleinFour),
    fun h ↦ not_isLatinTransformed_add_kleinFour
      ((Quotient.eq (r := latinTransformSetoid 4)).mp h)⟩⟩

end LatinSuperCube

end Papers.arxiv_2208_04113
