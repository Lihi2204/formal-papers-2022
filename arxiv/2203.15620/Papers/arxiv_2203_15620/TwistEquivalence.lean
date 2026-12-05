module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.GroupoidTwist

/-!
# Twist Equivalences and Quotient Groupoid Equivalences

This module formalizes the middle part of Section 6 (`\label{sec:t-groupoids}`,
`main.tex:1424–1518`) of van Wyk and Williams (*Properties preserved by groupoid equivalence*,
`arXiv:2203.15620v1`):

1. **Induced `Circle`-actions on groupoid spaces (`main.tex:1424–1429`, `\eqref{eq:8a}`)**:
   `GroupoidTwist.leftCircleSMul`, `GroupoidTwist.LeftTwistSpace`, and
   `GroupoidTwist.rightCircleSMul`, together with action laws, continuity, and compatibility with
   the total-arrow `Circle`-action (`GroupoidTwist.totalSMul_smul_leftCircleSMul`).
2. **Twist equivalence and quotient `(G, G')`-equivalence (`\cite{muhwil:plms395}` Definition 3.1,
   `\eqref{eq:7}`, `\label{prop-ggp-equi}`)**: `TwistEquivalence T T' Z`, symmetry
   `TwistEquivalence.symm`, the orbit quotient `TwistEquivalence.OrbitSpace` (`Z_𝕋`), the descended
   free and proper `(G, G')`-actions, `TwistEquivalence.quotientEquivalence`, and
   `TwistEquivalence.equivalentGroupoids`.

The converse imprimitivity groupoid twist construction (`\label{thm-muhwil-3.5}`) is formalized in
`Papers.«arxiv-2203.15620».ImprimitivityTwist`.

## Main declarations

- `Papers.«arxiv-2203.15620».GroupoidTwist.leftCircleSMul`,
  `Papers.«arxiv-2203.15620».GroupoidTwist.LeftTwistSpace`,
  `Papers.«arxiv-2203.15620».GroupoidTwist.rightCircleSMul`: left and right `Circle`-actions on
  spaces acted on by a groupoid twist.
- `Papers.«arxiv-2203.15620».TwistEquivalence`,
  `Papers.«arxiv-2203.15620».TwistEquivalence.symm`,
  `Papers.«arxiv-2203.15620».TwistEquivalence.OrbitSpace`,
  `Papers.«arxiv-2203.15620».TwistEquivalence.orbitLeftAction`,
  `Papers.«arxiv-2203.15620».TwistEquivalence.quotientEquivalence`,
  `Papers.«arxiv-2203.15620».TwistEquivalence.equivalentGroupoids`: `(E, E')`-twist equivalences
  and their descended `(G, G')`-equivalences.

## Source correspondence

- `\cite{muhwil:plms395}` Definition 3.1 (`main.tex:1431–1436`):
  `Papers.«arxiv-2203.15620».TwistEquivalence`.
- `\eqref{eq:8a}` (`main.tex:1455–1458`):
  `Papers.«arxiv-2203.15620».GroupoidTwist.totalSMul_smul_leftCircleSMul`.
- `\eqref{eq:7}` (`main.tex:1463–1471`):
  `Papers.«arxiv-2203.15620».TwistEquivalence.orbitLeftAction`.
- `\label{prop-ggp-equi}` (`main.tex:1475–1518`):
  `Papers.«arxiv-2203.15620».TwistEquivalence.quotientEquivalence`,
  `Papers.«arxiv-2203.15620».TwistEquivalence.equivalentGroupoids`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

/-! ### 1. Induced `Circle`-Actions on Groupoid Spaces (`main.tex:1424–1429`) -/

namespace GroupoidTwist

section Actions

variable {G E : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [Category E] [IsGroupoid E]
  [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] (T : GroupoidTwist G E)

/-- Left `Circle`-action on a left `E`-space `Z` induced by a twist `T : GroupoidTwist G E`:
`t • z = ι(r_Z(z), t) · z` (`main.tex:1424–1425`). -/
def leftCircleSMul {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z)
    (t : Circle) (z : Z) : Z :=
  L.smul (T.ι (T.j.obj (L.anchor z), t)) z (T.ι_left_j_obj (L.anchor z) t)

theorem leftCircleSMul_def {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z)
    (t : Circle) (z : Z) :
    T.leftCircleSMul L t z =
      L.smul (T.ι (T.j.obj (L.anchor z), t)) z (T.ι_left_j_obj (L.anchor z) t) := rfl

private lemma leftCircleSMul_eq_smul {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z)
    (u : G) (t : Circle) (z : Z) (hu : T.j.obj (L.anchor z) = u) :
    T.leftCircleSMul L t z =
      L.smul (T.ι (u, t)) z (by rw [← hu]; exact T.ι_left_j_obj (L.anchor z) t) := by
  subst hu; rfl

@[simp]
theorem anchor_leftCircleSMul {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z)
    (t : Circle) (z : Z) :
    L.anchor (T.leftCircleSMul L t z) = L.anchor z :=
  (L.anchor_smul _ z _).trans (T.ι_right_j_obj (L.anchor z) t)

@[simp]
theorem one_leftCircleSMul {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z)
    (z : Z) : T.leftCircleSMul L 1 z = z := by
  rw [leftCircleSMul_def, LeftGroupoidAction.smul_def]
  simp only [T.ι_j_obj_one]; exact L.one_act z

/-- Multiplicativity of `T.leftCircleSMul L`. -/
theorem mul_leftCircleSMul {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z)
    (t₁ t₂ : Circle) (z : Z) :
    T.leftCircleSMul L (t₁ * t₂) z = T.leftCircleSMul L t₁ (T.leftCircleSMul L t₂ z) := by
  rw [T.leftCircleSMul_eq_smul L (T.j.obj (L.anchor z)) t₁ _
    (congrArg T.j.obj (T.anchor_leftCircleSMul L t₂ z))]
  rw [leftCircleSMul_def, LeftGroupoidAction.smul_def, LeftGroupoidAction.smul_def]
  refine Eq.trans ?_ (L.comp_act (T.ι (T.j.obj (L.anchor z), t₂))
    (T.ι (T.j.obj (L.anchor z), t₁)) z
    ((T.ι_right _ t₂).trans (T.ι_left _ t₁).symm) (T.ι_left_j_obj (L.anchor z) t₂))
  congr 1; exact Subtype.ext (Prod.ext (by rw [mul_comm]; exact T.ι_mul _ t₂ t₁) rfl)

/-- Continuity of the induced left `Circle`-action `(t, z) ↦ T.leftCircleSMul L t z`. -/
theorem continuous_leftCircleSMul {Z : Type*} [TopologicalSpace Z] (L : LeftGroupoidAction E Z) :
    Continuous (fun p : Circle × Z ↦ T.leftCircleSMul L p.1 p.2) :=
  L.continuous_act.comp
    (((T.isEmbedding_ι.continuous.comp
      ((T.continuous_j.continuous_obj.comp (L.continuous_anchor.comp continuous_snd)).prodMk
        continuous_fst)).prodMk continuous_snd).subtype_mk _)

/-- Compatibility `(t • e) · (t' • z) = (t * t') • (e · z)` (`\eqref{eq:8a}`, `main.tex:1456`). -/
theorem totalSMul_smul_leftCircleSMul {Z : Type*} [TopologicalSpace Z]
    (L : LeftGroupoidAction E Z) (t t' : Circle) (e : Quiver.Total E) (z : Z)
    (h : e.left = L.anchor z) :
    L.smul (T.totalSMul t e) (T.leftCircleSMul L t' z)
      ((T.totalSMul_left t e).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm)) =
    T.leftCircleSMul L (t * t') (L.smul e z h) := by
  have he1 : L.smul (T.totalSMul t e) (T.leftCircleSMul L t' z)
        ((T.totalSMul_left t e).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm)) =
      L.smul ((T.ι (T.j.obj e.left, t)).comp e (T.ι_right_j_obj e.left t))
        (T.leftCircleSMul L t' z)
        ((Quiver.Total.comp_left _ _ _).trans
          ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm))) := by
    rw [LeftGroupoidAction.smul_def, LeftGroupoidAction.smul_def]
    congr 1; exact Subtype.ext (Prod.ext (T.totalSMul_eq_left_comp t e) rfl)
  have hinner : L.smul (T.ι (T.j.obj e.left, t)) (T.leftCircleSMul L t' z)
        ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm)) =
      L.smul (T.ι (T.j.obj e.left, t * t')) z
        ((T.ι_left_j_obj e.left (t * t')).trans h) := by
    have h2 : L.smul (T.ι (T.j.obj e.left, t)) (T.leftCircleSMul L t' z)
          ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm)) =
        T.leftCircleSMul L t (T.leftCircleSMul L t' z) :=
      (T.leftCircleSMul_eq_smul L (T.j.obj e.left) t _
        (congrArg T.j.obj ((T.anchor_leftCircleSMul L t' z).trans h.symm))).symm
    exact h2.trans ((T.mul_leftCircleSMul L t t' z).symm.trans
      (T.leftCircleSMul_eq_smul L (T.j.obj e.left) (t * t') z (congrArg T.j.obj h.symm)))
  have hmid : L.smul e (L.smul (T.ι (T.j.obj e.left, t)) (T.leftCircleSMul L t' z)
        ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm)))
        ((T.ι_right_j_obj e.left t).symm.trans (L.anchor_smul _ _ _).symm) =
      L.smul e (L.smul (T.ι (T.j.obj e.left, t * t')) z
        ((T.ι_left_j_obj e.left (t * t')).trans h))
        ((T.ι_right_j_obj e.left (t * t')).symm.trans (L.anchor_smul _ _ _).symm) := by
    change L.act ⟨(_, _), _⟩ = L.act ⟨(_, _), _⟩
    congr 1; exact Subtype.ext (Prod.ext rfl hinner)
  have hcomp1 : L.act ⟨((T.ι (T.j.obj e.left, t)).comp e (T.ι_right_j_obj e.left t),
        T.leftCircleSMul L t' z),
        (Quiver.Total.comp_left _ _ _).trans
          ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm))⟩ =
      L.smul e (L.smul (T.ι (T.j.obj e.left, t)) (T.leftCircleSMul L t' z)
        ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm)))
        ((T.ι_right_j_obj e.left t).symm.trans (L.anchor_smul _ _ _).symm) :=
    L.comp_act (T.ι (T.j.obj e.left, t)) e (T.leftCircleSMul L t' z)
      (T.ι_right_j_obj e.left t)
      ((T.ι_left_j_obj e.left t).trans (h.trans (T.anchor_leftCircleSMul L t' z).symm))
  refine he1.trans (hcomp1.trans (hmid.trans ?_))
  have hcomp2 : L.smul (e.comp (T.ι (T.j.obj e.right, t * t'))
      (T.ι_left_j_obj e.right (t * t')).symm) z ((Quiver.Total.comp_left _ _ _).trans h) =
      T.leftCircleSMul L (t * t') (L.smul e z h) := by
    refine (L.comp_act e (T.ι (T.j.obj e.right, t * t')) z
      (T.ι_left_j_obj e.right (t * t')).symm h).trans ?_
    exact (T.leftCircleSMul_eq_smul L (T.j.obj e.right) (t * t') (L.smul e z h)
      (congrArg T.j.obj (L.anchor_smul e z h))).symm
  refine (L.comp_act (T.ι (T.j.obj e.left, t * t')) e z
    (T.ι_right_j_obj e.left (t * t'))
    ((T.ι_left_j_obj e.left (t * t')).trans h)).symm.trans (Eq.trans ?_ hcomp2)
  change L.act ⟨(_, _), _⟩ = L.act ⟨(_, _), _⟩
  congr 1; exact Subtype.ext (Prod.ext (T.central e (t * t')) rfl)

/-- Right `Circle`-action on a right `E`-space `Z` induced by a twist `T : GroupoidTwist G E`:
`z • t = z · ι(s_Z(z), t)` (`main.tex:1426–1427`). -/
def rightCircleSMul {Z : Type*} [TopologicalSpace Z] (R : RightGroupoidAction E Z)
    (z : Z) (t : Circle) : Z :=
  R.smul z (T.ι (T.j.obj (R.anchor z), t)) (T.ι_right_j_obj (R.anchor z) t).symm

theorem rightCircleSMul_def {Z : Type*} [TopologicalSpace Z] (R : RightGroupoidAction E Z)
    (z : Z) (t : Circle) :
    T.rightCircleSMul R z t =
      R.smul z (T.ι (T.j.obj (R.anchor z), t)) (T.ι_right_j_obj (R.anchor z) t).symm := rfl

/-- Rewrite `T.rightCircleSMul R z t` over a prescribed unit `u = T.j.obj (R.anchor z)`. -/
theorem rightCircleSMul_eq_smul {Z : Type*} [TopologicalSpace Z] (R : RightGroupoidAction E Z)
    (u : G) (z : Z) (t : Circle) (hu : T.j.obj (R.anchor z) = u) :
    T.rightCircleSMul R z t =
      R.smul z (T.ι (u, t)) (by rw [← hu]; exact (T.ι_right_j_obj (R.anchor z) t).symm) := by
  subst hu; rfl

@[simp]
theorem anchor_rightCircleSMul {Z : Type*} [TopologicalSpace Z] (R : RightGroupoidAction E Z)
    (z : Z) (t : Circle) :
    R.anchor (T.rightCircleSMul R z t) = R.anchor z :=
  (R.anchor_smul z _ _).trans (T.ι_left_j_obj (R.anchor z) t)

@[simp]
theorem rightCircleSMul_one {Z : Type*} [TopologicalSpace Z] (R : RightGroupoidAction E Z)
    (z : Z) : T.rightCircleSMul R z 1 = z := by
  change R.act ⟨(z, T.ι (T.j.obj (R.anchor z), 1)), _⟩ = z
  simp only [T.ι_j_obj_one]; exact R.act_one z

/-- Multiplicativity `(z • t₁) • t₂ = z • (t₁ * t₂)` of `T.rightCircleSMul R`. -/
theorem rightCircleSMul_mul {Z : Type*} [TopologicalSpace Z] (R : RightGroupoidAction E Z)
    (z : Z) (t₁ t₂ : Circle) :
    T.rightCircleSMul R (T.rightCircleSMul R z t₁) t₂ = T.rightCircleSMul R z (t₁ * t₂) := by
  rw [T.rightCircleSMul_eq_smul R (T.j.obj (R.anchor z)) _ t₂
    (congrArg T.j.obj (T.anchor_rightCircleSMul R z t₁))]
  refine (R.act_comp z (T.ι (T.j.obj (R.anchor z), t₂)) (T.ι (T.j.obj (R.anchor z), t₁))
    ((T.ι_right _ t₂).trans (T.ι_left _ t₁).symm)
    (T.ι_right_j_obj (R.anchor z) t₁).symm).symm.trans ?_
  change R.act ⟨(z, _), _⟩ = R.act ⟨(z, _), _⟩
  congr 1; exact Subtype.ext (Prod.ext rfl (by rw [mul_comm]; exact (T.ι_mul _ t₂ t₁).symm))

/-- Continuity of the induced right `Circle`-action `(z, t) ↦ T.rightCircleSMul R z t`. -/
theorem continuous_rightCircleSMul {Z : Type*} [TopologicalSpace Z]
    (R : RightGroupoidAction E Z) :
    Continuous (fun p : Z × Circle ↦ T.rightCircleSMul R p.1 p.2) :=
  R.continuous_act.comp
    ((continuous_fst.prodMk (T.isEmbedding_ι.continuous.comp
      ((T.continuous_j.continuous_obj.comp
        (R.continuous_anchor.comp continuous_fst)).prodMk continuous_snd))).subtype_mk _)

end Actions

section LeftTwistSpace

variable {G E Z : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [Category E] [IsGroupoid E]
  [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)] [TopologicalSpace Z]

/-- A left `E`-space `Z` equipped with the left `Circle`-action induced by `T : GroupoidTwist G E`
(`main.tex:1424–1425`). -/
def LeftTwistSpace (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) : Type _ :=
  let _ := (T, L); Z

namespace LeftTwistSpace

/-- Underlying point in `Z` of an element of `T.LeftTwistSpace L`. -/
def toZ {T : GroupoidTwist G E} {L : LeftGroupoidAction E Z} (x : T.LeftTwistSpace L) : Z := x

/-- Element of `T.LeftTwistSpace L` corresponding to `z : Z`. -/
def ofZ (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) (z : Z) : T.LeftTwistSpace L := z

@[simp]
theorem toZ_ofZ (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) (z : Z) :
    (ofZ T L z).toZ = z := rfl

@[simp]
theorem ofZ_toZ {T : GroupoidTwist G E} {L : LeftGroupoidAction E Z} (x : T.LeftTwistSpace L) :
    ofZ T L x.toZ = x := rfl

/-- Topology on `T.LeftTwistSpace L` inherited from `Z`. -/
instance instTopologicalSpace (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) :
    TopologicalSpace (T.LeftTwistSpace L) :=
  ‹TopologicalSpace Z›

/-- Hausdorff separation on `T.LeftTwistSpace L` inherited from `Z`. -/
instance instT2Space [T2Space Z] (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) :
    T2Space (T.LeftTwistSpace L) :=
  ‹T2Space Z›

/-- Local compactness on `T.LeftTwistSpace L` inherited from `Z`. -/
instance instLocallyCompactSpace [LocallyCompactSpace Z] (T : GroupoidTwist G E)
    (L : LeftGroupoidAction E Z) : LocallyCompactSpace (T.LeftTwistSpace L) :=
  ‹LocallyCompactSpace Z›

/-- Left `Circle`-action on `T.LeftTwistSpace L` via `T.leftCircleSMul L`. -/
instance instMulActionCircle (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) :
    MulAction Circle (T.LeftTwistSpace L) where
  smul t x := ofZ T L (T.leftCircleSMul L t x.toZ)
  one_smul x := T.one_leftCircleSMul L x.toZ
  mul_smul t₁ t₂ x := T.mul_leftCircleSMul L t₁ t₂ x.toZ

@[simp]
theorem smul_ofZ (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) (t : Circle) (z : Z) :
    t • ofZ T L z = ofZ T L (T.leftCircleSMul L t z) := rfl

@[simp]
theorem toZ_smul {T : GroupoidTwist G E} {L : LeftGroupoidAction E Z} (t : Circle)
    (x : T.LeftTwistSpace L) :
    (t • x).toZ = T.leftCircleSMul L t x.toZ := rfl

/-- Continuity of the left `Circle`-action on `T.LeftTwistSpace L`. -/
instance instContinuousSMulCircle (T : GroupoidTwist G E) (L : LeftGroupoidAction E Z) :
    ContinuousSMul Circle (T.LeftTwistSpace L) :=
  ⟨T.continuous_leftCircleSMul L⟩

end LeftTwistSpace

end LeftTwistSpace

end GroupoidTwist

/-! ### 2. Twist Equivalence and Quotient Equivalence (`\label{prop-ggp-equi}`) -/

/-- An `(E, E')`-twist equivalence over `(G, G')` (`\cite{muhwil:plms395}` Definition 3.1,
`main.tex:1431–1436`): an `(E, E')`-equivalence `Z` where `E` and `E'` are twists over `G` and `G'`
such that the induced left and right `Circle`-actions agree (`t • z = z • t`). -/
structure TwistEquivalence {G E G' E' : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [Category E] [IsGroupoid E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)]
    [Category G'] [IsGroupoid G'] [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')]
    [Category E'] [IsGroupoid E'] [TopologicalSpace E'] [TopologicalSpace (Quiver.Total E')]
    (T : GroupoidTwist G E) (T' : GroupoidTwist G' E')
    (Z : Type*) [TopologicalSpace Z] extends GroupoidEquivalence E E' Z where
  /-- Compatibility of the induced left and right `Circle`-actions: `t • z = z • t`. -/
  circle_comm : ∀ (t : Circle) (z : Z),
    T.leftCircleSMul left t z = T'.rightCircleSMul right z t

namespace TwistEquivalence

section Symm

variable {G E G' E' Z : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [Category E] [IsGroupoid E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)]
  [IsOpenGroupoid E]
  [Category G'] [IsGroupoid G'] [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')]
  [Category E'] [IsGroupoid E'] [TopologicalSpace E'] [TopologicalSpace (Quiver.Total E')]
  [IsOpenGroupoid E']
  {T : GroupoidTwist G E} {T' : GroupoidTwist G' E'}
  [TopologicalSpace Z] (TE : TwistEquivalence T T' Z)

/-- Left `Circle`-action on the symmetric equivalence agrees with the inverse right action. -/
theorem leftCircleSMul_symm (t : Circle) (z : Z) :
    T'.leftCircleSMul TE.toGroupoidEquivalence.symm.left t z =
      T'.rightCircleSMul TE.right z t⁻¹ := by
  change TE.right.act ⟨(z, _), _⟩ = TE.right.act ⟨(z, _), _⟩
  congr 1; exact Subtype.ext (Prod.ext rfl (T'.ι_inv_eq _ t))

/-- Right `Circle`-action on the symmetric equivalence agrees with the inverse left action. -/
theorem rightCircleSMul_symm (z : Z) (t : Circle) :
    T.rightCircleSMul TE.toGroupoidEquivalence.symm.right z t =
      T.leftCircleSMul TE.left t⁻¹ z := by
  change TE.left.act ⟨(_, z), _⟩ = TE.left.act ⟨(_, z), _⟩
  congr 1; exact Subtype.ext (Prod.ext (T.ι_inv_eq _ t) rfl)

/-- Opposite `(E', E)`-twist equivalence over `(G', G)`. -/
noncomputable def symm : TwistEquivalence T' T Z where
  toGroupoidEquivalence := TE.toGroupoidEquivalence.symm
  circle_comm t z :=
    (TE.leftCircleSMul_symm t z).trans
      ((TE.circle_comm t⁻¹ z).symm.trans (TE.rightCircleSMul_symm z t).symm)

end Symm

section Quotient

variable {G E G' E' Z : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
  [Category E] [IsGroupoid E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)]
  [IsOpenGroupoid E]
  [Category G'] [IsGroupoid G'] [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')]
  [IsOpenGroupoid G']
  [Category E'] [IsGroupoid E'] [TopologicalSpace E'] [TopologicalSpace (Quiver.Total E')]
  [IsOpenGroupoid E']
  {T : GroupoidTwist G E} {T' : GroupoidTwist G' E'}
  [TopologicalSpace Z] (TE : TwistEquivalence T T' Z)

/-- The `Circle`-orbit quotient space `Z_𝕋 = 𝕋 \ Z = Z / 𝕋` (`main.tex:1447–1449`). -/
abbrev OrbitSpace : Type _ :=
  Quotient (MulAction.orbitRel Circle (T.LeftTwistSpace TE.left))

/-- Orbit quotient projection `z ↦ [z]` from `Z` to `TE.OrbitSpace`. -/
noncomputable def mkOrbit (z : Z) : TE.OrbitSpace :=
  Quotient.mk (MulAction.orbitRel Circle (T.LeftTwistSpace TE.left))
    (GroupoidTwist.LeftTwistSpace.ofZ T TE.left z)

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Openness and quotient property of `TE.mkOrbit : Z → TE.OrbitSpace`. -/
theorem isOpenQuotientMap_mkOrbit : IsOpenQuotientMap TE.mkOrbit :=
  circleOrbit_isOpenQuotientMap (X := T.LeftTwistSpace TE.left)

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Orbit equality characterization `[z₁] = [z₂] ↔ ∃ t : Circle, t • z₂ = z₁`. -/
theorem mkOrbit_eq_iff {z₁ z₂ : Z} :
    TE.mkOrbit z₁ = TE.mkOrbit z₂ ↔ ∃ t : Circle, T.leftCircleSMul TE.left t z₂ = z₁ :=
  Quotient.eq

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Well-definedness of the descended left `G`-action on `TE.OrbitSpace`. -/
theorem orbit_well {rAnc : TE.OrbitSpace → G}
    (hr : ∀ z : Z, rAnc (TE.mkOrbit z) = T.j.obj (TE.left.anchor z))
    {e₁ e₂ : Quiver.Total E} {z₁ z₂ : Z} (he₁ : e₁.left = TE.left.anchor z₁)
    (he₂ : e₂.left = TE.left.anchor z₂)
    (hmk : (⟨(T.j.toPrefunctor.mapTotal e₁, TE.mkOrbit z₁),
        (congrArg T.j.obj he₁).trans (hr z₁).symm⟩ : LeftActionPair G rAnc) =
      ⟨(T.j.toPrefunctor.mapTotal e₂, TE.mkOrbit z₂),
        (congrArg T.j.obj he₂).trans (hr z₂).symm⟩) :
    TE.mkOrbit (TE.left.smul e₁ z₁ he₁) = TE.mkOrbit (TE.left.smul e₂ z₂ he₂) := by
  obtain ⟨hj, hqz⟩ := Prod.mk.inj (congrArg Subtype.val hmk)
  obtain ⟨t, rfl⟩ := (T.mapTotal_eq_iff e₂ e₁).mp hj.symm
  obtain ⟨t', rfl⟩ := TE.mkOrbit_eq_iff.mp hqz
  exact TE.mkOrbit_eq_iff.mpr ⟨t * t',
    (GroupoidTwist.totalSMul_smul_leftCircleSMul T TE.left t t' e₂ z₂ he₂).symm⟩

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Left `G`-action on `TE.OrbitSpace` (`\eqref{eq:7}`, `main.tex:1463–1471`). -/
noncomputable def orbitLeftAction : LeftGroupoidAction G TE.OrbitSpace :=
  have hoqmZ : IsOpenQuotientMap TE.mkOrbit := TE.isOpenQuotientMap_mkOrbit
  let rAnc : TE.OrbitSpace → G := Quotient.lift (fun x ↦ T.j.obj (TE.left.anchor x.toZ))
    fun x₁ x₂ ⟨t, htz⟩ ↦ by
      have htz' : T.leftCircleSMul TE.left t x₂.toZ = x₁.toZ :=
        congrArg GroupoidTwist.LeftTwistSpace.toZ htz
      rw [← htz', T.anchor_leftCircleSMul]
  let projL : LeftActionPair E TE.left.anchor → LeftActionPair G rAnc := fun q ↦
    ⟨(T.j.toPrefunctor.mapTotal q.1.1, TE.mkOrbit q.1.2), congrArg T.j.obj q.2⟩
  have hprojL_oqm : IsOpenQuotientMap projL :=
    isOpenQuotientMap_fiberPair ⟨T.surjective_j_mapTotal,
      T.continuous_j.continuous_mapTotal, T.isOpenMap_j_mapTotal⟩ hoqmZ
      (p₁ := fun e z ↦ e.left = TE.left.anchor z) (p₂ := fun g qz ↦ g.left = rAnc qz)
      (fun e z ↦ ⟨congrArg T.j.obj, fun hj ↦ T.j_obj_injective hj⟩)
  let qL : LeftActionPair G rAnc → TE.OrbitSpace := fun q ↦
    TE.mkOrbit (TE.left.act (hprojL_oqm.surjective q).choose)
  have hqL_eq : ∀ q : LeftActionPair E TE.left.anchor,
      qL (projL q) = TE.mkOrbit (TE.left.act q) := fun q ↦
    TE.orbit_well (fun _ ↦ rfl) _ q.2 (hprojL_oqm.surjective (projL q)).choose_spec
  { anchor := rAnc
    continuous_anchor := hoqmZ.isQuotientMap.continuous_iff.mpr
      (T.continuous_j.continuous_obj.comp TE.left.continuous_anchor)
    act := qL
    continuous_act := hprojL_oqm.isQuotientMap.continuous_iff.mpr
      ((hoqmZ.continuous.comp TE.left.continuous_act).congr fun q ↦ (hqL_eq q).symm)
    anchor_act := fun q ↦ by
      obtain ⟨⟨⟨e₁, z₀⟩, hez₀⟩, hez⟩ := hprojL_oqm.surjective q
      rw [← hez, hqL_eq]; exact congrArg T.j.obj (TE.left.anchor_smul e₁ z₀ hez₀)
    one_act := fun qz ↦ by
      induction qz using Quotient.inductionOn with | h x =>
      let z := x.toZ
      have hproj : projL ⟨(⟨TE.left.anchor z, TE.left.anchor z, 𝟙 (TE.left.anchor z)⟩, z), rfl⟩ =
          ⟨(⟨rAnc (TE.mkOrbit z), rAnc (TE.mkOrbit z), 𝟙 (rAnc (TE.mkOrbit z))⟩,
            TE.mkOrbit z), rfl⟩ := by
        apply Subtype.ext; refine Prod.ext ?_ rfl
        change (⟨T.j.obj _, T.j.obj _, T.j.map (𝟙 _)⟩ : Quiver.Total G) = _
        rw [T.j.map_id]; rfl
      change qL ⟨(⟨rAnc (TE.mkOrbit z), rAnc (TE.mkOrbit z), 𝟙 (rAnc (TE.mkOrbit z))⟩,
        TE.mkOrbit z), rfl⟩ = TE.mkOrbit z
      rw [← hproj, hqL_eq]; exact congrArg TE.mkOrbit (TE.left.one_act z)
    comp_act := fun g₁ g₂ qz hg₁₂ hg₁z ↦ by
      have hmap_comp : ∀ (a b : Quiver.Total E) (hab : a.right = b.left),
          T.j.toPrefunctor.mapTotal (a.comp b hab) =
            (T.j.toPrefunctor.mapTotal a).comp (T.j.toPrefunctor.mapTotal b)
              (congrArg T.j.obj hab) := by
        rintro ⟨x₁, y₁, f₁⟩ ⟨y₂, z₂, f₂⟩ hab
        dsimp only at hab; subst hab
        change T.j.toPrefunctor.mapTotal
          (({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total E).comp
            { left := y₁, right := z₂, hom := f₂ } rfl) =
          ({ left := T.j.obj x₁, right := T.j.obj y₁, hom := T.j.map f₁ } : Quiver.Total G).comp
            { left := T.j.obj y₁, right := T.j.obj z₂, hom := T.j.map f₂ } rfl
        rw [Quiver.Total.comp_def, Quiver.Total.comp_def]
        simp [Prefunctor.mapTotal]
      obtain ⟨⟨⟨e₁, z⟩, he₁_raw⟩, he₁z⟩ := hprojL_oqm.surjective ⟨(g₁, qz), hg₁z⟩
      obtain ⟨hg₁_eq, hqz_eq⟩ := Prod.mk.inj (congrArg Subtype.val he₁z)
      subst hg₁_eq hqz_eq
      obtain ⟨e₂, rfl⟩ := T.surjective_j_mapTotal g₂
      have he₁₂ : e₁.right = e₂.left := T.j_obj_injective hg₁₂
      have hproj12 : projL ⟨(e₁.comp e₂ he₁₂, z),
            (Quiver.Total.comp_left e₁ e₂ he₁₂).trans he₁_raw⟩ =
          ⟨((T.j.toPrefunctor.mapTotal e₁).comp (T.j.toPrefunctor.mapTotal e₂) hg₁₂,
            TE.mkOrbit z), (Quiver.Total.comp_left _ _ hg₁₂).trans hg₁z⟩ :=
        Subtype.ext (Prod.ext (hmap_comp e₁ e₂ he₁₂) rfl)
      have hproj2 : projL ⟨(e₂, TE.left.smul e₁ z he₁_raw),
            he₁₂.symm.trans (TE.left.anchor_smul e₁ z he₁_raw).symm⟩ =
          ⟨(T.j.toPrefunctor.mapTotal e₂,
            qL ⟨(T.j.toPrefunctor.mapTotal e₁, TE.mkOrbit z), hg₁z⟩),
            hg₁₂.symm.trans (by
              have hq1 : qL ⟨(T.j.toPrefunctor.mapTotal e₁, TE.mkOrbit z), hg₁z⟩ =
                  qL (projL ⟨(e₁, z), he₁_raw⟩) := congrArg qL (Subtype.ext rfl)
              rw [hq1, hqL_eq]
              exact (congrArg T.j.obj (TE.left.anchor_smul e₁ z he₁_raw)).symm)⟩ :=
        Subtype.ext (Prod.ext rfl (hqL_eq ⟨(e₁, z), he₁_raw⟩).symm)
      calc qL ⟨((T.j.toPrefunctor.mapTotal e₁).comp (T.j.toPrefunctor.mapTotal e₂) hg₁₂,
            TE.mkOrbit z), (Quiver.Total.comp_left _ _ hg₁₂).trans hg₁z⟩
          = qL (projL ⟨(e₁.comp e₂ he₁₂, z),
              (Quiver.Total.comp_left e₁ e₂ he₁₂).trans he₁_raw⟩) :=
            congrArg qL hproj12.symm
        _ = TE.mkOrbit (TE.left.act
            ⟨(e₁.comp e₂ he₁₂, z), (Quiver.Total.comp_left e₁ e₂ he₁₂).trans he₁_raw⟩) :=
            hqL_eq _
        _ = TE.mkOrbit (TE.left.act ⟨(e₂, TE.left.smul e₁ z he₁_raw),
            he₁₂.symm.trans (TE.left.anchor_smul e₁ z he₁_raw).symm⟩) :=
            congrArg TE.mkOrbit (TE.left.comp_act e₁ e₂ z he₁₂ he₁_raw)
        _ = qL (projL ⟨(e₂, TE.left.smul e₁ z he₁_raw),
            he₁₂.symm.trans (TE.left.anchor_smul e₁ z he₁_raw).symm⟩) := (hqL_eq _).symm
        _ = qL ⟨(T.j.toPrefunctor.mapTotal e₂,
              qL ⟨(T.j.toPrefunctor.mapTotal e₁, TE.mkOrbit z), hg₁z⟩),
              hg₁₂.symm.trans (by
                have hq1 : qL ⟨(T.j.toPrefunctor.mapTotal e₁, TE.mkOrbit z), hg₁z⟩ =
                    qL (projL ⟨(e₁, z), he₁_raw⟩) := congrArg qL (Subtype.ext rfl)
                rw [hq1, hqL_eq]
                exact (congrArg T.j.obj (TE.left.anchor_smul e₁ z he₁_raw)).symm)⟩ :=
            congrArg qL hproj2 }

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
@[simp]
theorem orbitLeftAction_anchor_mkOrbit (z : Z) :
    TE.orbitLeftAction.anchor (TE.mkOrbit z) = T.j.obj (TE.left.anchor z) := rfl

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Formula `j(e) · [z] = [e · z]` (`\eqref{eq:7}`) for `TE.orbitLeftAction`. -/
theorem orbitLeftAction_smul_eq (e : Quiver.Total E) (z : Z) (hez : e.left = TE.left.anchor z)
    (hj : (T.j.toPrefunctor.mapTotal e).left = TE.orbitLeftAction.anchor (TE.mkOrbit z)) :
    TE.orbitLeftAction.smul (T.j.toPrefunctor.mapTotal e) (TE.mkOrbit z) hj =
      TE.mkOrbit (TE.left.smul e z hez) := by
  let projL : LeftActionPair E TE.left.anchor → LeftActionPair G TE.orbitLeftAction.anchor :=
    fun q ↦ ⟨(T.j.toPrefunctor.mapTotal q.1.1, TE.mkOrbit q.1.2), congrArg T.j.obj q.2⟩
  have hsurj : Function.Surjective projL := fun ⟨⟨g₀, qz₀⟩, hg₀⟩ ↦ by
    obtain ⟨e₀, rfl⟩ := T.surjective_j_mapTotal g₀
    induction qz₀ using Quotient.inductionOn with | h x₀ =>
    exact ⟨⟨(e₀, x₀.toZ), T.j_obj_injective hg₀⟩, rfl⟩
  exact TE.orbit_well (fun _ ↦ rfl) _ hez
    (hsurj ⟨(T.j.toPrefunctor.mapTotal e, TE.mkOrbit z), hj⟩).choose_spec

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Freeness of the left `G`-action on `TE.OrbitSpace` (`main.tex:1499`). -/
theorem orbitLeftAction_free : TE.orbitLeftAction.IsFree := by
  intro g qz hgq hact
  obtain ⟨e, rfl⟩ := T.surjective_j_mapTotal g
  induction qz using Quotient.inductionOn with | h x =>
  let z := x.toZ
  have hez : e.left = TE.left.anchor z := T.j_obj_injective hgq
  have hact' : TE.orbitLeftAction.smul (T.j.toPrefunctor.mapTotal e) (TE.mkOrbit z) hgq =
      TE.mkOrbit z := hact
  obtain ⟨t, htz⟩ := TE.mkOrbit_eq_iff.mp
    ((TE.orbitLeftAction_smul_eq e z hez hgq).symm.trans hact')
  rw [TE.left.eq_of_smul_eq TE.left_free hez (T.ι_left_j_obj (TE.left.anchor z) t) htz.symm]
  have hmem : T.ι (T.j.obj (TE.left.anchor z), t) ∈ Set.range T.ι := ⟨_, rfl⟩
  rw [T.range_ι] at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  have hl : (T.j.toPrefunctor.mapTotal (T.ι (T.j.obj (TE.left.anchor z), t))).left =
      TE.orbitLeftAction.anchor (TE.mkOrbit z) :=
    congrArg T.j.obj (T.ι_left_j_obj (TE.left.anchor z) t)
  obtain ⟨u, v, φ, ha⟩ : ∃ u v φ,
      T.j.toPrefunctor.mapTotal (T.ι (T.j.obj (TE.left.anchor z), t)) = ⟨u, v, φ⟩ :=
    ⟨_, _, _, rfl⟩
  rw [ha] at hmem hl ⊢
  obtain ⟨hw, hhom⟩ := hmem
  dsimp only at hw hhom hl
  subst hw hl hhom
  simp only [eqToHom_refl]
  exact Quiver.Total.ext rfl rfl HEq.rfl

private lemma ultrafilter_lift_openQuotient {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsOpenQuotientMap f) (𝒰 : Ultrafilter B) (a₀ : A)
    (hlim : Tendsto id (𝒰 : Filter B) (𝓝 (f a₀))) :
    ∃ 𝒱 : Ultrafilter A, Tendsto id (𝒱 : Filter A) (𝓝 a₀) ∧ Filter.map f 𝒱 = 𝒰 := by
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝 a₀ ⊓ Filter.comap f 𝒰) (h := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨U, hU, V, hV, hUV⟩ :=
      Filter.mem_inf_iff.mp (hemp ▸ (Filter.mem_bot : (∅ : Set A) ∈ ⊥))
    obtain ⟨S, hSU, hSV⟩ := Filter.mem_comap.mp hV
    obtain ⟨_, ⟨a, haU, rfl⟩, haS⟩ := Filter.NeBot.nonempty_of_mem 𝒰.neBot
      (Filter.inter_mem (hlim (isOpenMap_iff_nhds_le.mp hf.isOpenMap a₀ (Filter.image_mem_map hU)))
        hSU)
    have hmem : a ∈ (∅ : Set A) := by rw [hUV]; exact ⟨haU, hSV haS⟩
    exact hmem)
  exact ⟨𝒱, h𝒱.trans inf_le_left,
    Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))⟩

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Properness of the left `G`-action on `TE.OrbitSpace` (`main.tex:1494–1500`). -/
theorem orbitLeftAction_proper : TE.orbitLeftAction.IsProper := by
  have := TE.locallyCompactSpace; have := TE.t2Space
  have hoqmZ : IsOpenQuotientMap TE.mkOrbit := TE.isOpenQuotientMap_mkOrbit
  let projL : LeftActionPair E TE.left.anchor → LeftActionPair G TE.orbitLeftAction.anchor :=
    fun q ↦ ⟨(T.j.toPrefunctor.mapTotal q.1.1, TE.mkOrbit q.1.2), congrArg T.j.obj q.2⟩
  rw [LeftGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
  refine ⟨TE.orbitLeftAction.continuous_act.prodMk (continuous_snd.comp continuous_subtype_val), ?_⟩
  rintro 𝒰 ⟨qz₁, qz₂⟩ hlim
  induction qz₂ using Quotient.inductionOn with | h x₂ =>
  let z₂ := x₂.toZ
  obtain ⟨𝒱, hz₂_lim, hv_eq⟩ := ultrafilter_lift_openQuotient hoqmZ
    (𝒰.map fun q : LeftActionPair G TE.orbitLeftAction.anchor ↦ q.1.2) z₂
    (continuous_snd.tendsto _ |>.comp hlim)
  obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le
    (Filter.comap projL 𝒰 ⊓ Filter.comap (fun q : LeftActionPair E TE.left.anchor ↦ q.1.2) 𝒱)
    (h := by
      rw [Filter.neBot_iff]; intro hemp
      obtain ⟨A, hAU, B, hBV, hAB⟩ := Filter.mem_inf_iff.mp
        (hemp ▸ (Filter.mem_bot : (∅ : Set (LeftActionPair E TE.left.anchor)) ∈ ⊥))
      obtain ⟨S₁, hS₁U, hS₁A⟩ := Filter.mem_comap.mp hAU
      obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
      have h2 : TE.mkOrbit '' S₂ ∈ Filter.map TE.mkOrbit 𝒱 := Filter.image_mem_map hS₂V
      rw [hv_eq] at h2
      obtain ⟨_, ⟨⟨⟨g₀, qz₀⟩, hg₀⟩, huS₁, rfl⟩, ⟨z', hz'S₂, hqz'⟩⟩ :=
        (Filter.map_neBot (hf := 𝒰.neBot)).nonempty_of_mem
          (Filter.inter_mem (Filter.image_mem_map hS₁U) h2)
      obtain ⟨e₀, rfl⟩ := T.surjective_j_mapTotal g₀
      induction qz₀ using Quotient.inductionOn with | h x₀ =>
      let z₀ := x₀.toZ
      let q' : LeftActionPair E TE.left.anchor :=
        ⟨(e₀, z'), T.j_obj_injective (hg₀.trans (congrArg TE.orbitLeftAction.anchor hqz'.symm))⟩
      have hmem : q' ∈ (∅ : Set (LeftActionPair E TE.left.anchor)) := by
        rw [hAB]; exact ⟨hS₁A (by
          change projL q' ∈ S₁
          rw [show projL q' = ⟨(T.j.toPrefunctor.mapTotal e₀, TE.mkOrbit z₀), hg₀⟩ from
            Subtype.ext (Prod.ext rfl hqz')]; exact huS₁), hS₂B hz'S₂⟩
      exact hmem)
  have hw_proj : Filter.map projL 𝒲 = 𝒰 :=
    Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_left))
  have hw_z₂ : Tendsto (fun q : LeftActionPair E TE.left.anchor ↦ q.1.2) (𝒲 : Filter _) (𝓝 z₂) :=
    hz₂_lim.comp (Filter.tendsto_comap.mono_left (h𝒲.trans inf_le_right))
  induction qz₁ using Quotient.inductionOn with | h x₁ =>
  let z₁ := x₁.toZ
  have hact_lim : Tendsto (fun q : LeftActionPair E TE.left.anchor ↦
      TE.mkOrbit (TE.left.act q)) (𝒲 : Filter _) (𝓝 (TE.mkOrbit z₁)) := by
    have : (fun q : LeftActionPair E TE.left.anchor ↦ TE.mkOrbit (TE.left.act q)) =
        TE.orbitLeftAction.act ∘ projL :=
      funext fun q ↦ (TE.orbitLeftAction_smul_eq q.1.1 q.1.2 q.2 (congrArg T.j.obj q.2)).symm
    rw [this, ← Filter.tendsto_map'_iff, hw_proj]; exact continuous_fst.tendsto _ |>.comp hlim
  let PairEZ := { qz : LeftActionPair E TE.left.anchor × Z //
    ∃ t : Circle, T.leftCircleSMul TE.left t qz.2 = TE.left.act qz.1 }
  obtain ⟨𝒬, h𝒬⟩ := Ultrafilter.exists_le
    (Filter.comap (fun p : PairEZ ↦ p.1.1) 𝒲 ⊓ Filter.comap (fun p : PairEZ ↦ p.1.2) (𝓝 z₁))
    (h := by
      rw [Filter.neBot_iff]; intro hemp
      obtain ⟨A, hAW, B, hBV, hAB⟩ := Filter.mem_inf_iff.mp
        (hemp ▸ (Filter.mem_bot : (∅ : Set PairEZ) ∈ ⊥))
      obtain ⟨S₁, hS₁W, hS₁A⟩ := Filter.mem_comap.mp hAW
      obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
      obtain ⟨_, ⟨w', hw'S₂, hqw'⟩, ⟨u, huS₁, rfl⟩⟩ :=
        (Filter.map_neBot (hf := 𝒲.neBot)).nonempty_of_mem
          (Filter.inter_mem (hact_lim (isOpenMap_iff_nhds_le.mp hoqmZ.isOpenMap z₁
            (Filter.image_mem_map hS₂V))) (Filter.image_mem_map hS₁W))
      have hmem : (⟨(u, w'), TE.mkOrbit_eq_iff.mp hqw'.symm⟩ : PairEZ) ∈ (∅ : Set PairEZ) := by
        rw [hAB]; exact ⟨hS₁A huS₁, hS₂B hw'S₂⟩
      exact hmem)
  have hq_w : Filter.map (fun p : PairEZ ↦ p.1.1) 𝒬 = 𝒲 :=
    Ultrafilter.unique 𝒲 (Filter.map_le_iff_le_comap.mpr (h𝒬.trans inf_le_left))
  have hq_z₁ : Tendsto (fun p : PairEZ ↦ p.1.2) (𝒬 : Filter _) (𝓝 z₁) :=
    Filter.tendsto_comap.mono_left (h𝒬.trans inf_le_right)
  let tOf : PairEZ → Circle := fun p ↦ Classical.choose p.2
  let toPair : PairEZ → LeftActionPair E TE.left.anchor := fun p ↦
    ⟨(T.totalSMul (tOf p)⁻¹ p.1.1.1.1, p.1.1.1.2),
      (T.totalSMul_left (tOf p)⁻¹ p.1.1.1.1).trans p.1.1.2⟩
  have hq_p2 : Tendsto (fun p : PairEZ ↦ p.1.1.1.2) (𝒬 : Filter _) (𝓝 z₂) :=
    hw_z₂.comp (Filter.tendsto_comap.mono_left (h𝒬.trans inf_le_left))
  have hlim_E : Tendsto (fun q : LeftActionPair E TE.left.anchor ↦ (TE.left.act q, q.1.2))
      (𝒬.map toPair : Filter _) (𝓝 (z₁, z₂)) := by
    refine (hq_z₁.congr' (Eventually.of_forall fun p ↦ ?_)).prodMk_nhds hq_p2
    have h1' := T.totalSMul_smul_leftCircleSMul TE.left (tOf p)⁻¹ 1 p.1.1.1.1 p.1.1.1.2 p.1.1.2
    rw [mul_one] at h1'
    have hone : T.leftCircleSMul TE.left 1 p.1.1.1.2 = p.1.1.1.2 :=
      T.one_leftCircleSMul TE.left _
    have h1'' : TE.left.smul (T.totalSMul (tOf p)⁻¹ p.1.1.1.1) p.1.1.1.2
          ((T.totalSMul_left (tOf p)⁻¹ p.1.1.1.1).trans p.1.1.2) =
        T.leftCircleSMul TE.left (tOf p)⁻¹ (TE.left.act p.1.1) := by
      refine Eq.trans ?_ h1'
      rw [LeftGroupoidAction.smul_def, LeftGroupoidAction.smul_def]
      congr 1; exact Subtype.ext (Prod.ext rfl hone.symm)
    have hact_eq : T.leftCircleSMul TE.left (tOf p)⁻¹ (TE.left.act p.1.1) = p.1.2 := by
      have hspec : T.leftCircleSMul TE.left (tOf p) p.1.2 = TE.left.act p.1.1 :=
        Classical.choose_spec p.2
      rw [← hspec]
      exact (T.mul_leftCircleSMul TE.left (tOf p)⁻¹ (tOf p) p.1.2).symm.trans
        (by rw [inv_mul_cancel]; exact T.one_leftCircleSMul TE.left _)
    exact (h1''.trans hact_eq).symm
  obtain ⟨⟨⟨e₀, z₂'⟩, he₀⟩, hlim₀, hle_E⟩ :=
    (isProperMap_iff_ultrafilter.mp (TE.left.isProper_iff.mp TE.left_proper)).2 hlim_E
  have hz₂'_eq : z₂' = z₂ := tendsto_nhds_unique
    (continuous_snd.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle_E)) hq_p2
  subst hz₂'_eq
  refine ⟨⟨(T.j.toPrefunctor.mapTotal e₀, TE.mkOrbit z₂'),
    congrArg T.j.obj he₀⟩, ?_, ?_⟩
  · refine Prod.ext ?_ rfl
    have hact0 : TE.left.act ⟨(e₀, z₂'), he₀⟩ = z₁ := (Prod.mk.inj hlim₀).1
    exact (TE.orbitLeftAction_smul_eq e₀ z₂' he₀ _).trans (congrArg TE.mkOrbit hact0)
  · have hmap_eq : Filter.map (projL ∘ toPair) 𝒬 = 𝒰 := by
      have hcomp : projL ∘ toPair = projL ∘ (fun p : PairEZ ↦ p.1.1) := by
        funext p; apply Subtype.ext; exact Prod.ext (T.mapTotal_totalSMul (tOf p)⁻¹ p.1.1.1.1) rfl
      rw [hcomp, ← Filter.map_map, hq_w, hw_proj]
    rw [← hmap_eq]
    have hproj_cont : Continuous projL :=
      ((T.continuous_j.continuous_mapTotal.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (hoqmZ.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact (hproj_cont.tendsto ⟨(e₀, z₂'), he₀⟩).comp hle_E

omit [IsOpenGroupoid G] [IsOpenGroupoid E] [IsOpenGroupoid G'] [IsOpenGroupoid E'] in
/-- Openness of the descended left moment map `r_{Z_𝕋} : TE.OrbitSpace → G` (`main.tex:1508`). -/
theorem orbitLeftAction_isOpenMap_anchor : IsOpenMap TE.orbitLeftAction.anchor := by
  intro U hU
  have himg : TE.orbitLeftAction.anchor '' U =
      (T.jObjHomeomorph ∘ TE.left.anchor) '' (TE.mkOrbit ⁻¹' U) := by
    ext g; simp only [Set.mem_image, Set.mem_preimage, Function.comp_apply, T.jObjHomeomorph_apply]
    refine ⟨?_, fun ⟨z, hzU, hgz⟩ ↦ ⟨TE.mkOrbit z, hzU, hgz⟩⟩
    rintro ⟨qz, hqzU, rfl⟩
    induction qz using Quotient.inductionOn with | h x => exact ⟨x.toZ, hqzU, rfl⟩
  rw [himg]
  exact (T.jObjHomeomorph.isOpenMap.comp TE.isOpenMap_left_anchor) _
    (hU.preimage TE.isOpenQuotientMap_mkOrbit.continuous)

/-- **Descended quotient groupoid equivalence (`\label{prop-ggp-equi}`, `main.tex:1475–1518`)**:
if `Z` is an `(E, E')`-twist equivalence over `(G, G')`, then the orbit quotient `Z_𝕋` is a
`(G, G')`-equivalence. -/
noncomputable def quotientEquivalence : GroupoidEquivalence G G' TE.OrbitSpace := by
  have := TE.locallyCompactSpace; have := TE.t2Space
  let symmEquiv : TE.symm.OrbitSpace ≃ₜ TE.OrbitSpace :=
    { toFun := Quotient.lift (fun x ↦ TE.mkOrbit x.toZ) fun x₁ x₂ ⟨t, htz⟩ ↦
        TE.mkOrbit_eq_iff.mpr ⟨t⁻¹,
          (TE.circle_comm t⁻¹ x₂.toZ).trans
            ((TE.leftCircleSMul_symm t x₂.toZ).symm.trans
              (congrArg GroupoidTwist.LeftTwistSpace.toZ htz))⟩
      invFun := Quotient.lift (fun x ↦ TE.symm.mkOrbit x.toZ) fun x₁ x₂ ⟨t, htz⟩ ↦
        TE.symm.mkOrbit_eq_iff.mpr ⟨t⁻¹, by
          have h1 := TE.leftCircleSMul_symm t⁻¹ x₂.toZ
          rw [inv_inv, ← TE.circle_comm] at h1
          exact h1.trans (congrArg GroupoidTwist.LeftTwistSpace.toZ htz)⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
        TE.isOpenQuotientMap_mkOrbit.continuous
      continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
        TE.symm.isOpenQuotientMap_mkOrbit.continuous }
  let rAnc' : TE.OrbitSpace → G' := fun qz ↦ TE.symm.orbitLeftAction.anchor (symmEquiv.symm qz)
  let rightAct : RightGroupoidAction G' TE.OrbitSpace :=
    { anchor := rAnc'
      continuous_anchor := TE.symm.orbitLeftAction.continuous_anchor.comp symmEquiv.symm.continuous
      act := fun q ↦ symmEquiv (TE.symm.orbitLeftAction.act
        ⟨(⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩, symmEquiv.symm q.1.1), q.2.symm⟩)
      continuous_act := symmEquiv.continuous.comp (TE.symm.orbitLeftAction.continuous_act.comp
        (((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
          (continuous_snd.comp continuous_subtype_val)).prodMk
          (symmEquiv.symm.continuous.comp
            (continuous_fst.comp continuous_subtype_val))).subtype_mk _))
      anchor_act := fun q ↦ by
        change TE.symm.orbitLeftAction.anchor
          (symmEquiv.symm (symmEquiv (TE.symm.orbitLeftAction.act _))) = _
        rw [symmEquiv.symm_apply_apply]; exact TE.symm.orbitLeftAction.anchor_act _
      act_one := fun qz ↦ by
        have h1 : (⟨(⟨rAnc' qz, rAnc' qz, inv (𝟙 (rAnc' qz))⟩, symmEquiv.symm qz), rfl⟩ :
            LeftActionPair G' TE.symm.orbitLeftAction.anchor) =
            ⟨(⟨rAnc' qz, rAnc' qz, 𝟙 (rAnc' qz)⟩, symmEquiv.symm qz), rfl⟩ :=
          Subtype.ext (Prod.ext (by simp) rfl)
        change symmEquiv (TE.symm.orbitLeftAction.act _) = qz
        rw [h1]
        exact (congrArg symmEquiv (TE.symm.orbitLeftAction.one_act (symmEquiv.symm qz))).trans
          (symmEquiv.apply_symm_apply qz)
      act_comp := fun qz g₁' g₂' hg₁₂ hq ↦ by
        rcases g₁' with ⟨x₁, y₁, f₁⟩; rcases g₂' with ⟨y₂, z₂, f₂⟩
        dsimp only at hg₁₂; subst hg₁₂
        have hinv_comp :
            (⟨({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total G').comp
                { left := y₁, right := z₂, hom := f₂ } rfl |>.right,
              ({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total G').comp
                { left := y₁, right := z₂, hom := f₂ } rfl |>.left,
              inv (({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total G').comp
                { left := y₁, right := z₂, hom := f₂ } rfl |>.hom)⟩ : Quiver.Total G') =
            (⟨z₂, y₁, inv f₂⟩ : Quiver.Total G').comp ⟨y₁, x₁, inv f₁⟩ rfl := by
          rw [Quiver.Total.comp_def, Quiver.Total.comp_def]; simp
        change symmEquiv (TE.symm.orbitLeftAction.act ⟨(_, symmEquiv.symm qz), _⟩) =
          symmEquiv (TE.symm.orbitLeftAction.act
            ⟨(_, symmEquiv.symm (symmEquiv (TE.symm.orbitLeftAction.act _))), _⟩)
        have hact_eq : TE.symm.orbitLeftAction.act
              ⟨(⟨({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total G').comp
                  { left := y₁, right := z₂, hom := f₂ } rfl |>.right,
                ({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total G').comp
                  { left := y₁, right := z₂, hom := f₂ } rfl |>.left,
                inv (({ left := x₁, right := y₁, hom := f₁ } : Quiver.Total G').comp
                  { left := y₁, right := z₂, hom := f₂ } rfl |>.hom)⟩, symmEquiv.symm qz),
                (Quiver.Total.comp_right _ _ rfl).trans hq.symm⟩ =
            TE.symm.orbitLeftAction.act
              ⟨(⟨y₁, x₁, inv f₁⟩,
                TE.symm.orbitLeftAction.act ⟨(⟨z₂, y₁, inv f₂⟩, symmEquiv.symm qz), hq.symm⟩),
                (TE.symm.orbitLeftAction.anchor_act
                  ⟨(⟨z₂, y₁, inv f₂⟩, symmEquiv.symm qz), hq.symm⟩).symm⟩ := by
          refine Eq.trans ?_
            (TE.symm.orbitLeftAction.comp_act ⟨z₂, y₁, inv f₂⟩ ⟨y₁, x₁, inv f₁⟩
              (symmEquiv.symm qz) rfl hq.symm)
          congr 1; exact Subtype.ext (Prod.ext hinv_comp rfl)
        exact congrArg symmEquiv (hact_eq.trans (congrArg TE.symm.orbitLeftAction.act
          (Subtype.ext (Prod.ext rfl (symmEquiv.symm_apply_apply _).symm)))) }
  have hR_eq : ∀ (z : Z) (e' : Quiver.Total E') (hze' : TE.right.anchor z = e'.right)
      (hj : rightAct.anchor (TE.mkOrbit z) = (T'.j.toPrefunctor.mapTotal e').right),
      rightAct.smul (TE.mkOrbit z) (T'.j.toPrefunctor.mapTotal e') hj =
        TE.mkOrbit (TE.right.smul z e' hze') := fun z e' hze' hj ↦ by
    have hmap_inv :
        (⟨(T'.j.toPrefunctor.mapTotal e').right, (T'.j.toPrefunctor.mapTotal e').left,
          inv (T'.j.toPrefunctor.mapTotal e').hom⟩ : Quiver.Total G') =
        T'.j.toPrefunctor.mapTotal ⟨e'.right, e'.left, inv e'.hom⟩ :=
      Quiver.Total.ext rfl rfl (heq_of_eq (T'.j.map_inv e'.hom).symm)
    have hact1 : rightAct.smul (TE.mkOrbit z) (T'.j.toPrefunctor.mapTotal e') hj =
        symmEquiv (TE.symm.orbitLeftAction.smul
          (T'.j.toPrefunctor.mapTotal ⟨e'.right, e'.left, inv e'.hom⟩)
          (TE.symm.mkOrbit z) hj.symm) := by
      change symmEquiv (TE.symm.orbitLeftAction.act ⟨(_, _), _⟩) =
        symmEquiv (TE.symm.orbitLeftAction.act ⟨(_, _), _⟩)
      congr 2; exact Subtype.ext (Prod.ext hmap_inv rfl)
    rw [hact1, TE.symm.orbitLeftAction_smul_eq ⟨e'.right, e'.left, inv e'.hom⟩ z hze'.symm hj.symm]
    refine congrArg TE.mkOrbit ?_
    change TE.right.act ⟨(z, ⟨e'.left, e'.right, inv (inv e'.hom)⟩), _⟩ =
      TE.right.act ⟨(z, e'), hze'⟩
    congr 1; exact Subtype.ext (Prod.ext rfl
      (Quiver.Total.ext rfl rfl (heq_of_eq (IsIso.inv_inv (f := e'.hom)))))
  refine
    { left := TE.orbitLeftAction
      right := rightAct
      locallyCompactSpace := circleOrbit_locallyCompactSpace (X := T.LeftTwistSpace TE.left)
      t2Space := circleOrbit_t2Space (X := T.LeftTwistSpace TE.left)
      left_free := TE.orbitLeftAction_free
      left_proper := TE.orbitLeftAction_proper
      right_free := fun qz g' hqg' hact ↦ by
        have hunit := TE.symm.orbitLeftAction_free
          ⟨g'.right, g'.left, inv g'.hom⟩ (symmEquiv.symm qz) hqg'.symm
          (symmEquiv.injective (hact.trans (symmEquiv.apply_symm_apply qz).symm))
        rcases g' with ⟨x, y, f⟩; dsimp only at hqg'; subst hqg'
        simp only [Quiver.Total.mk.injEq, true_and] at hunit ⊢
        obtain ⟨_, rfl, hinv⟩ := hunit
        refine ⟨rfl, heq_of_eq ?_⟩
        rw [heq_iff_eq] at hinv; exact IsIso.inv_eq_inv.mp (hinv.trans IsIso.inv_id.symm)
      right_proper := by
        let swapHomeo : RightActionPair G' rightAct.anchor ≃ₜ
            LeftActionPair G' TE.symm.orbitLeftAction.anchor :=
          { toFun := fun q ↦
              ⟨(⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩, symmEquiv.symm q.1.1), q.2.symm⟩
            invFun := fun q ↦
              ⟨(symmEquiv q.1.2, ⟨q.1.1.right, q.1.1.left, inv q.1.1.hom⟩),
                (congrArg TE.symm.orbitLeftAction.anchor (symmEquiv.symm_apply_apply q.1.2)).trans
                  q.2.symm⟩
            left_inv := fun ⟨⟨qz, ⟨x, y, f⟩⟩, h⟩ ↦ by dsimp at h; subst h; simp
            right_inv := fun ⟨⟨⟨x, y, f⟩, qz⟩, h⟩ ↦ by dsimp at h; subst h; simp
            continuous_toFun :=
              ((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
                (continuous_snd.comp continuous_subtype_val)).prodMk
                (symmEquiv.symm.continuous.comp
                  (continuous_fst.comp continuous_subtype_val))).subtype_mk _
            continuous_invFun :=
              ((symmEquiv.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
                (TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
                  (continuous_fst.comp continuous_subtype_val))).subtype_mk _ }
        have hcomp : (fun q : RightActionPair G' rightAct.anchor ↦ (q.1.1, rightAct.act q)) =
            ⇑(Homeomorph.prodComm TE.OrbitSpace TE.OrbitSpace) ∘
              ⇑(symmEquiv.prodCongr symmEquiv) ∘
              (fun q : LeftActionPair G' TE.symm.orbitLeftAction.anchor ↦
                (TE.symm.orbitLeftAction.act q, q.1.2)) ∘ ⇑swapHomeo := by
          funext q; simp [rightAct, swapHomeo]
        rw [RightGroupoidAction.isProper_iff, hcomp]
        exact (Homeomorph.prodComm _ _).isProperMap.comp
          ((symmEquiv.prodCongr symmEquiv).isProperMap.comp
            ((TE.symm.orbitLeftAction.isProper_iff.mp TE.symm.orbitLeftAction_proper).comp
              swapHomeo.isProperMap))
      left_anchor_right_smul := fun qz g' hqg' ↦ by
        obtain ⟨e', rfl⟩ := T'.surjective_j_mapTotal g'
        induction qz using Quotient.inductionOn with | h x =>
        let z := x.toZ
        have hze' : TE.right.anchor z = e'.right :=
          T'.j_obj_injective (hqg' : T'.j.obj (TE.right.anchor z) = T'.j.obj e'.right)
        exact (congrArg TE.orbitLeftAction.anchor (hR_eq z e' hze' hqg')).trans
          (congrArg T.j.obj (TE.left_anchor_right_smul z e' hze'))
      right_anchor_left_smul := fun g qz hgq ↦ by
        obtain ⟨e, rfl⟩ := T.surjective_j_mapTotal g
        induction qz using Quotient.inductionOn with | h x =>
        let z := x.toZ
        have hez : e.left = TE.left.anchor z := T.j_obj_injective hgq
        exact (congrArg rightAct.anchor (TE.orbitLeftAction_smul_eq e z hez hgq)).trans
          (congrArg T'.j.obj (TE.right_anchor_left_smul e z hez))
      smul_comm := fun g qz g' hgq hqg' ↦ by
        obtain ⟨e, rfl⟩ := T.surjective_j_mapTotal g
        obtain ⟨e', rfl⟩ := T'.surjective_j_mapTotal g'
        induction qz using Quotient.inductionOn with | h x =>
        let z := x.toZ
        have hez : e.left = TE.left.anchor z := T.j_obj_injective hgq
        have hze' : TE.right.anchor z = e'.right := T'.j_obj_injective hqg'
        refine Eq.trans ?_ ((congrArg TE.mkOrbit (TE.smul_comm e z e' hez hze')).trans ?_)
        · refine Eq.trans ?_
            (hR_eq (TE.left.smul e z hez) e' ((TE.right_anchor_left_smul e z hez).trans hze')
              (congrArg T'.j.obj ((TE.right_anchor_left_smul e z hez).trans hze')))
          exact congrArg rightAct.act
            (Subtype.ext (Prod.ext (TE.orbitLeftAction_smul_eq e z hez hgq) rfl))
        · refine (Eq.trans ?_
            (TE.orbitLeftAction_smul_eq e (TE.right.smul z e' hze')
              (hez.trans (TE.left_anchor_right_smul z e' hze').symm)
              (congrArg T.j.obj (hez.trans (TE.left_anchor_right_smul z e' hze').symm)))).symm
          exact congrArg TE.orbitLeftAction.act
            (Subtype.ext (Prod.ext rfl (hR_eq z e' hze' hqg')))
      isOpenMap_left_anchor := orbitLeftAction_isOpenMap_anchor TE
      bijective_left_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun g ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h qz₁ =>
          induction q₂ using Quotient.inductionOn with | h qz₂ =>
          induction qz₁ using Quotient.inductionOn with | h x₁ =>
          induction qz₂ using Quotient.inductionOn with | h x₂ =>
          obtain ⟨e', hze', hact⟩ := (TE.left_anchor_eq_iff x₁.toZ x₂.toZ).mp (T.j_obj_injective h)
          exact Quotient.sound ⟨T'.j.toPrefunctor.mapTotal e', congrArg T'.j.obj hze',
            (hR_eq x₁.toZ e' hze' (congrArg T'.j.obj hze')).trans (congrArg TE.mkOrbit hact)⟩
        · obtain ⟨z, hz⟩ := TE.surjective_left_anchor (T.jObjHomeomorph.symm g)
          refine ⟨Quotient.mk _ (TE.mkOrbit z), ?_⟩
          change T.j.obj (TE.left.anchor z) = g
          rw [hz, ← T.jObjHomeomorph_apply]; exact T.jObjHomeomorph.apply_symm_apply g
      isOpenMap_right_anchor :=
        (orbitLeftAction_isOpenMap_anchor TE.symm).comp symmEquiv.symm.isOpenMap
      bijective_right_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun g' ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h qz₁ =>
          induction q₂ using Quotient.inductionOn with | h qz₂ =>
          induction qz₁ using Quotient.inductionOn with | h x₁ =>
          induction qz₂ using Quotient.inductionOn with | h x₂ =>
          obtain ⟨e, hez, hact⟩ := (TE.right_anchor_eq_iff x₁.toZ x₂.toZ).mp (T'.j_obj_injective h)
          exact Quotient.sound ⟨T.j.toPrefunctor.mapTotal e, congrArg T.j.obj hez,
            (TE.orbitLeftAction_smul_eq e x₂.toZ hez (congrArg T.j.obj hez)).trans
              (congrArg TE.mkOrbit hact)⟩
        · obtain ⟨z, hz⟩ := TE.surjective_right_anchor (T'.jObjHomeomorph.symm g')
          refine ⟨Quotient.mk _ (TE.mkOrbit z), ?_⟩
          change T'.j.obj (TE.right.anchor z) = g'
          rw [hz, ← T'.jObjHomeomorph_apply]; exact T'.jObjHomeomorph.apply_symm_apply g' }

end Quotient

/-- **Base groupoid equivalence from twist equivalence (`\label{prop-ggp-equi}`)**: if
`T : GroupoidTwist G E` and `T' : GroupoidTwist G' E'` admit an `(E, E')`-twist equivalence `Z`,
then `G` and `G'` are equivalent groupoids (`EquivalentGroupoids G G'`). -/
theorem equivalentGroupoids.{u, v, uG, uG'}
    {G : Type u} {E : Type u} {G' : Type v} {E' : Type v}
    [Category.{uG, u} G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)]
    [Category.{uG, u} E] [IsGroupoid E] [TopologicalSpace E]
    [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [Category.{uG', v} G'] [IsGroupoid G'] [TopologicalSpace G']
    [TopologicalSpace (Quiver.Total G')] [IsOpenGroupoid G']
    [Category.{uG', v} E'] [IsGroupoid E'] [TopologicalSpace E']
    [TopologicalSpace (Quiver.Total E')] [IsOpenGroupoid E']
    {T : GroupoidTwist G E} {T' : GroupoidTwist G' E'}
    {Z : Type (max u v uG uG')} [TopologicalSpace Z]
    (TE : TwistEquivalence T T' Z) :
    EquivalentGroupoids G G' :=
  ⟨TE.OrbitSpace, inferInstance, ⟨TE.quotientEquivalence⟩⟩

end TwistEquivalence

end Papers.arxiv_2203_15620
