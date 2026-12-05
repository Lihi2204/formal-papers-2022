module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00705.IteratedPicardVessiot

import Mathlib.Order.Zorn

/-!
# Single-Step Picard--Vessiot Closure

Construction and API of the single-step Picard--Vessiot closure $F_1$ (`PVClosure D_F`) of a
characteristic-zero differential field `(F, D_F)` with algebraically closed constant field,
formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».PVClosure`,
  `Papers.«arxiv-2203.00705».pvClosureDeriv`: the single-step Picard--Vessiot closure $F_1$ in the
  same universe `Type u` together with its extending derivation.
- `Papers.«arxiv-2203.00705».isDiffExtension_pvClosure`,
  `Papers.«arxiv-2203.00705».hasNoNewConstants_pvClosure`,
  `Papers.«arxiv-2203.00705».isAlgClosed_constantSubfield_pvClosure`: differential extension
  compatibility, preservation of constants, and algebraic closure of the constant subfield of $F_1$.
- `Papers.«arxiv-2203.00705».hasFullSolutionSet_pvClosure`,
  `Papers.«arxiv-2203.00705».pvSubfieldFor_pvClosure`,
  `Papers.«arxiv-2203.00705».isDifferentialIntermediateField_pvSubfieldFor_pvClosure`,
  `Papers.«arxiv-2203.00705».isPicardVessiotExtFor_pvSubfieldFor_pvClosure`,
  `Papers.«arxiv-2203.00705».isPicardVessiotSubfield_pvSubfieldFor_pvClosure`: full solution spaces
  and canonical Picard--Vessiot intermediate subfields in $F_1$ for every monic homogeneous linear
  differential operator over $F$.
- `Papers.«arxiv-2203.00705».iSup_pvSubfieldFor_pvClosure_eq_top`,
  `Papers.«arxiv-2203.00705».diffAdjoin_solutions_pvClosure_eq_top`,
  `Papers.«arxiv-2203.00705».exists_isPicardVessiotSubfield_finset_pvClosure`,
  `Papers.«arxiv-2203.00705».isLIPV_pvClosure`: minimality/generation of $F_1$ as the compositum of
  all Picard--Vessiot subextensions over $F$ and finite-subset exhaustion by Picard--Vessiot
  subfields.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`):
- Section 1 (Introduction, lines 66--80): construction of the Picard--Vessiot closure $F_1 \supseteq
  F$ as the minimal no-new-constants differential field extension in which every monic homogeneous
  linear differential equation over $F$ has a full set of solutions.
- Section 2 (lines 139--145): defining properties of the single-step Picard--Vessiot closure
  (preservation of constants, full solution sets for all linear homogeneous differential equations
  over the base field, and differential generation by those solutions).
- Section 5 (proof of finite-subset containment, lines 425--427): every finite subset of $F_1$ is
  contained in a Picard--Vessiot subextension over $F$.

## Formalization notes

None.
-/

public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

universe u

section UniversalConstruction

/-! ### Universal differential coordinate algebra over all positive-order monic operators -/

/-- Index type parametrizing all positive-order monic homogeneous linear differential operators
of order `m + 1` over `F`. -/
private abbrev OpIdx (F : Type u) : Type u := Σ m : ℕ, (Fin (m + 1) → F)

/-- Indeterminate index parametrizing matrix entries `(i, j)` for each `α : OpIdx F`. -/
private abbrev OpVar (F : Type u) : Type u := Σ α : OpIdx F, Fin (α.1 + 1) × Fin (α.1 + 1)

/-- Companion matrix `Derivation.diffCompanion (-α.2)` associated to `α : OpIdx F`. -/
private def opCompanion {F : Type u} [Field F] (α : OpIdx F) :
    Matrix (Fin (α.1 + 1)) (Fin (α.1 + 1)) F :=
  Derivation.diffCompanion (-α.2)

/-- Generic `(α.1 + 1) × (α.1 + 1)` matrix of indeterminates for `α : OpIdx F`. -/
private noncomputable def opGenMat (F : Type u) [CommRing F] (α : OpIdx F) :
    Matrix (Fin (α.1 + 1)) (Fin (α.1 + 1)) (MvPolynomial (OpVar F) F) :=
  Matrix.of fun i j => MvPolynomial.X ⟨α, (i, j)⟩

/-- Polynomial derivation on `MvPolynomial (OpVar F) F` extending `D_F` on coefficients and sending
each generic matrix `opGenMat F α` entrywise to `opCompanion α * opGenMat F α`. -/
private noncomputable def opPolyDeriv {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    Derivation ℤ (MvPolynomial (OpVar F) F) (MvPolynomial (OpVar F) F) :=
  MvPolynomial.coeffDerivation (OpVar F) D_F +
    (MvPolynomial.mkDerivation F fun v : OpVar F =>
      ∑ k : Fin (v.1.1 + 1),
        MvPolynomial.C (opCompanion v.1 v.2.1 k) *
          MvPolynomial.X (⟨v.1, (k, v.2.2)⟩ : OpVar F)).restrictScalars ℤ

private lemma opPolyDeriv_C {F : Type u} [Field F] (D_F : Derivation ℤ F F) (f : F) :
    opPolyDeriv D_F (MvPolynomial.C f) = MvPolynomial.C (D_F f) := by
  simp [opPolyDeriv]

private lemma opPolyDeriv_X {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (α : OpIdx F) (i j : Fin (α.1 + 1)) :
    opPolyDeriv D_F (MvPolynomial.X ⟨α, (i, j)⟩) =
      ∑ k : Fin (α.1 + 1),
        MvPolynomial.C (opCompanion α i k) * MvPolynomial.X ⟨α, (k, j)⟩ := by
  simp [opPolyDeriv]

/-- Multiplicative submonoid generated by `det (opGenMat F α)` for all `α : OpIdx F`. -/
private noncomputable def opDetSubmonoid (F : Type u) [CommRing F] :
    Submonoid (MvPolynomial (OpVar F) F) :=
  Submonoid.closure (Set.range fun α : OpIdx F => (opGenMat F α).det)

private lemma det_opGenMat_mem {F : Type u} [CommRing F] (α : OpIdx F) :
    (opGenMat F α).det ∈ opDetSubmonoid F :=
  Submonoid.subset_closure ⟨α, rfl⟩

/-- Universal localized coordinate algebra over all positive-order monic operators, wrapped to
isolate `CommRing` and `ℤ`-algebra instances from `OreLocalization`. -/
private structure OpUnivAlg (F : Type u) [CommRing F] : Type u where
  val : Localization (opDetSubmonoid F)

private def opUnivEquiv (F : Type u) [CommRing F] :
    OpUnivAlg F ≃ Localization (opDetSubmonoid F) where
  toFun := OpUnivAlg.val
  invFun := OpUnivAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instCommRingOpUnivAlg (F : Type u) [CommRing F] :
    CommRing (OpUnivAlg F) :=
  (opUnivEquiv F).commRing

private noncomputable def opUnivRingEquiv (F : Type u) [CommRing F] :
    Localization (opDetSubmonoid F) ≃+* OpUnivAlg F :=
  (opUnivEquiv F).ringEquiv.symm

private noncomputable instance instAlgebraPolyOpUnivAlg (F : Type u) [CommRing F] :
    Algebra (MvPolynomial (OpVar F) F) (OpUnivAlg F) :=
  ((opUnivRingEquiv F).toRingHom.comp
    (algebraMap (MvPolynomial (OpVar F) F) (Localization (opDetSubmonoid F)))).toAlgebra

private noncomputable instance instAlgebraBaseOpUnivAlg (F : Type u) [CommRing F] :
    Algebra F (OpUnivAlg F) :=
  ((algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)).comp MvPolynomial.C).toAlgebra

private instance instIsScalarTowerPolyOpUnivAlg (F : Type u) [CommRing F] :
    IsScalarTower F (MvPolynomial (OpVar F) F) (OpUnivAlg F) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private instance instIsScalarTowerIntPolyOpUnivAlg (F : Type u) [CommRing F] :
    IsScalarTower ℤ (MvPolynomial (OpVar F) F) (OpUnivAlg F) :=
  IsScalarTower.of_algebraMap_eq fun n => by simp

private noncomputable instance instIsLocalizationOpUnivAlg (F : Type u) [CommRing F] :
    IsLocalization (opDetSubmonoid F) (OpUnivAlg F) where
  map_units y := (IsLocalization.map_units (Localization (opDetSubmonoid F)) y).map
    (opUnivRingEquiv F).toRingHom
  surj z := by
    obtain ⟨⟨p, s⟩, h⟩ := IsLocalization.surj (opDetSubmonoid F) ((opUnivRingEquiv F).symm z)
    have h1 := congrArg (opUnivRingEquiv F) h
    rw [map_mul, (opUnivRingEquiv F).apply_symm_apply] at h1
    exact ⟨⟨p, s⟩, h1⟩
  exists_of_eq {x y} h :=
    IsLocalization.exists_of_eq (M := opDetSubmonoid F) ((opUnivRingEquiv F).injective h)

/-- Localized universal derivation on `OpUnivAlg F`. -/
private noncomputable def opUnivDeriv {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    Derivation ℤ (OpUnivAlg F) (OpUnivAlg F) :=
  (opPolyDeriv D_F).localization (opDetSubmonoid F) (OpUnivAlg F)

private lemma opUnivDeriv_algebraMap_poly {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (p : MvPolynomial (OpVar F) F) :
    opUnivDeriv D_F (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) p) =
      algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opPolyDeriv D_F p) :=
  (opPolyDeriv D_F).localization_algebraMap (opDetSubmonoid F) (OpUnivAlg F) p

private lemma opUnivDeriv_algebraMap_base {F : Type u} [Field F] (D_F : Derivation ℤ F F) (f : F) :
    opUnivDeriv D_F (algebraMap F (OpUnivAlg F) f) = algebraMap F (OpUnivAlg F) (D_F f) := by
  have hmap : ∀ x : F, algebraMap F (OpUnivAlg F) x =
      algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.C x) := fun x => by
    rw [← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F (MvPolynomial (OpVar F) F) (OpUnivAlg F)]
  rw [hmap f, opUnivDeriv_algebraMap_poly, opPolyDeriv_C, ← hmap (D_F f)]

/-- Inverse of `algebraMap _ _ (opGenMat F α).det` in `OpUnivAlg F`. -/
private noncomputable def opDetInv (F : Type u) [CommRing F] (α : OpIdx F) : OpUnivAlg F :=
  IsLocalization.mk' (OpUnivAlg F) 1 ⟨(opGenMat F α).det, det_opGenMat_mem α⟩

private lemma det_mul_opDetInv (F : Type u) [CommRing F] (α : OpIdx F) :
    algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F α).det * opDetInv F α = 1 :=
  by simp [opDetInv]

private lemma opUnivDeriv_opDetInv {F : Type u} [Field F] (D_F : Derivation ℤ F F) (α : OpIdx F) :
    opUnivDeriv D_F (opDetInv F α) =
      -(opDetInv F α * opDetInv F α *
        algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
          (opPolyDeriv D_F (opGenMat F α).det)) := by
  have hmul := congrArg (opUnivDeriv D_F) (det_mul_opDetInv F α)
  rw [(opUnivDeriv D_F).map_one_eq_zero, (opUnivDeriv D_F).leibniz, smul_eq_mul, smul_eq_mul,
    opUnivDeriv_algebraMap_poly] at hmul
  have h1 : algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F α).det *
      opUnivDeriv D_F (opDetInv F α) = -(opDetInv F α * algebraMap (MvPolynomial (OpVar F) F)
        (OpUnivAlg F) (opPolyDeriv D_F (opGenMat F α).det)) :=
    eq_neg_of_add_eq_zero_left hmul
  rw [← one_mul (opUnivDeriv D_F (opDetInv F α)), ← det_mul_opDetInv F α,
    mul_comm _ (opDetInv F α), mul_assoc, h1, mul_neg, mul_assoc]

/-! ### Generating sets and subalgebras `opSubalg F J` -/

/-- Generating subset inside `OpUnivAlg F` for a subset `J : Set (OpIdx F)` of operators. -/
private noncomputable def opGenSet (F : Type u) [CommRing F]
    (J : Set (OpIdx F)) : Set (OpUnivAlg F) :=
  {u : OpUnivAlg F | ∃ v : OpVar F, v.1 ∈ J ∧
      algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.X v) = u} ∪
    (opDetInv F '' J)

/-- `F`-subalgebra of `OpUnivAlg F` generated by the matrix entries and inverse determinants for
operators `α ∈ J`. -/
private noncomputable def opSubalg (F : Type u) [CommRing F] (J : Set (OpIdx F)) :
    Subalgebra F (OpUnivAlg F) :=
  Algebra.adjoin F (opGenSet F J)

private lemma opSubalg_mono {F : Type u} [CommRing F] {J₁ J₂ : Set (OpIdx F)} (h : J₁ ⊆ J₂) :
    opSubalg F J₁ ≤ opSubalg F J₂ := Algebra.adjoin_mono <| by
  rintro u (⟨v, hv, rfl⟩ | ⟨α, hα, rfl⟩)
  exacts [Set.mem_union_left _ ⟨v, h hv, rfl⟩, Set.mem_union_right _ ⟨α, h hα, rfl⟩]

private lemma X_mem_opSubalg {F : Type u} [CommRing F] {J : Set (OpIdx F)} {v : OpVar F}
    (hv : v.1 ∈ J) :
    algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.X v) ∈ opSubalg F J :=
  Algebra.subset_adjoin (Set.mem_union_left _ ⟨v, hv, rfl⟩)

private lemma opDetInv_mem_opSubalg {F : Type u} [CommRing F] {J : Set (OpIdx F)} {α : OpIdx F}
    (hα : α ∈ J) :
    opDetInv F α ∈ opSubalg F J :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨α, hα, rfl⟩)

private lemma det_and_deriv_mem_opSubalg {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    {J : Set (OpIdx F)} {α : OpIdx F} (hα : α ∈ J) :
    algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F α).det ∈ opSubalg F J ∧
      algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
        (opPolyDeriv D_F (opGenMat F α).det) ∈ opSubalg F J := by
  let B : Subring (MvPolynomial (OpVar F) F) :=
    { carrier := {p | algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) p ∈ opSubalg F J ∧
        algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opPolyDeriv D_F p) ∈ opSubalg F J}
      zero_mem' := by simp
      one_mem' := by simp [(opPolyDeriv D_F).map_one_eq_zero]
      add_mem' := fun {p q} hp hq =>
        ⟨by rw [map_add]; exact (opSubalg F J).add_mem hp.1 hq.1,
         by rw [map_add, map_add]; exact (opSubalg F J).add_mem hp.2 hq.2⟩
      neg_mem' := fun {p} hp =>
        ⟨by rw [map_neg]; exact (opSubalg F J).neg_mem hp.1,
         by rw [map_neg, map_neg]; exact (opSubalg F J).neg_mem hp.2⟩
      mul_mem' := fun {p q} hp hq =>
        ⟨by rw [map_mul]; exact (opSubalg F J).mul_mem hp.1 hq.1, by
          rw [(opPolyDeriv D_F).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
          exact (opSubalg F J).add_mem ((opSubalg F J).mul_mem hp.1 hq.2)
            ((opSubalg F J).mul_mem hq.1 hp.2)⟩ }
  have hC : ∀ f : F, MvPolynomial.C f ∈ B := fun f => by
    have hmap : ∀ x : F, algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.C x) =
        algebraMap F (OpUnivAlg F) x := fun x => by
      rw [← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (MvPolynomial (OpVar F) F) (OpUnivAlg F) x]
    exact ⟨by rw [hmap]; exact (opSubalg F J).algebraMap_mem f,
      by rw [opPolyDeriv_C, hmap]; exact (opSubalg F J).algebraMap_mem (D_F f)⟩
  have hX : ∀ i j : Fin (α.1 + 1), MvPolynomial.X (⟨α, (i, j)⟩ : OpVar F) ∈ B := fun i j => by
    refine ⟨X_mem_opSubalg hα, ?_⟩
    rw [opPolyDeriv_X, map_sum]
    exact (opSubalg F J).sum_mem fun k _ => by
      rw [map_mul]; exact (opSubalg F J).mul_mem (hC _).1 (X_mem_opSubalg hα)
  change (opGenMat F α).det ∈ B; rw [Matrix.det_apply]
  exact B.sum_mem fun σ _ => B.zsmul_mem (B.prod_mem fun i _ => hX (σ i) i) _

private lemma opUnivDeriv_mem_opSubalg {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (J : Set (OpIdx F)) {u : OpUnivAlg F} (hu : u ∈ opSubalg F J) :
    opUnivDeriv D_F u ∈ opSubalg F J := by
  let S_inv : Subalgebra F (OpUnivAlg F) :=
    { carrier := {x | x ∈ opSubalg F J ∧ opUnivDeriv D_F x ∈ opSubalg F J}
      zero_mem' := ⟨(opSubalg F J).zero_mem, by rw [map_zero]; exact (opSubalg F J).zero_mem⟩
      one_mem' := ⟨(opSubalg F J).one_mem,
        by rw [(opUnivDeriv D_F).map_one_eq_zero]; exact (opSubalg F J).zero_mem⟩
      add_mem' := fun {a b} ha hb => ⟨(opSubalg F J).add_mem ha.1 hb.1,
        by rw [map_add]; exact (opSubalg F J).add_mem ha.2 hb.2⟩
      mul_mem' := fun {a b} ha hb => ⟨(opSubalg F J).mul_mem ha.1 hb.1, by
        rw [(opUnivDeriv D_F).leibniz, smul_eq_mul, smul_eq_mul]
        exact (opSubalg F J).add_mem ((opSubalg F J).mul_mem ha.1 hb.2)
          ((opSubalg F J).mul_mem hb.1 ha.2)⟩
      algebraMap_mem' := fun f => ⟨(opSubalg F J).algebraMap_mem f,
        by rw [opUnivDeriv_algebraMap_base]; exact (opSubalg F J).algebraMap_mem (D_F f)⟩ }
  have hle : opSubalg F J ≤ S_inv := by
    rw [opSubalg, Algebra.adjoin_le_iff]
    rintro _ (⟨⟨α, i, j⟩, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · refine ⟨X_mem_opSubalg hα, ?_⟩
      rw [opUnivDeriv_algebraMap_poly, opPolyDeriv_X, map_sum]
      refine (opSubalg F J).sum_mem fun k _ => ?_
      rw [map_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (MvPolynomial (OpVar F) F) (OpUnivAlg F)]
      exact (opSubalg F J).mul_mem ((opSubalg F J).algebraMap_mem _) (X_mem_opSubalg hα)
    · refine ⟨opDetInv_mem_opSubalg hα, ?_⟩
      rw [opUnivDeriv_opDetInv]
      exact (opSubalg F J).neg_mem ((opSubalg F J).mul_mem
        ((opSubalg F J).mul_mem (opDetInv_mem_opSubalg hα) (opDetInv_mem_opSubalg hα))
        (det_and_deriv_mem_opSubalg D_F hα).2)
  exact (hle hu).2

/-- Restricted derivation on `opSubalg F J` induced by `opUnivDeriv D_F`. -/
private noncomputable def opSubalgDeriv {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (J : Set (OpIdx F)) : Derivation ℤ (opSubalg F J) (opSubalg F J) where
  toFun x := ⟨opUnivDeriv D_F x.1, opUnivDeriv_mem_opSubalg D_F J x.2⟩
  map_add' x y := Subtype.ext (map_add (opUnivDeriv D_F) x.1 y.1)
  map_smul' n x := Subtype.ext ((opUnivDeriv D_F).map_smul n x.1)
  map_one_eq_zero' := Subtype.ext (opUnivDeriv D_F).map_one_eq_zero
  leibniz' x y := Subtype.ext ((opUnivDeriv D_F).leibniz x.1 y.1)

@[simp]
private lemma coe_opSubalgDeriv_apply {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (J : Set (OpIdx F)) (x : opSubalg F J) :
    (opSubalgDeriv D_F J x : OpUnivAlg F) = opUnivDeriv D_F x.1 := rfl

private lemma opSubalgDeriv_algebraMap {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (J : Set (OpIdx F)) (f : F) :
    opSubalgDeriv D_F J (algebraMap F (opSubalg F J) f) =
      algebraMap F (opSubalg F J) (D_F f) :=
  Subtype.ext (opUnivDeriv_algebraMap_base D_F f)

private lemma opSubalg_empty (F : Type u) [CommRing F] : opSubalg F ∅ = ⊥ := by
  have hemp : opGenSet F ∅ = ∅ := by ext u; simp [opGenSet]
  rw [opSubalg, hemp, Algebra.adjoin_empty]

private lemma opSubalg_univ (F : Type u) [CommRing F] : opSubalg F Set.univ = ⊤ := by
  have hpoly : ∀ p : MvPolynomial (OpVar F) F,
      algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) p ∈ opSubalg F Set.univ := fun p => by
    induction p using MvPolynomial.induction_on with
    | C f =>
      rw [← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (MvPolynomial (OpVar F) F) (OpUnivAlg F)]
      exact (opSubalg F Set.univ).algebraMap_mem f
    | add p q hp hq => rw [map_add]; exact (opSubalg F Set.univ).add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]; exact (opSubalg F Set.univ).mul_mem hp (X_mem_opSubalg (Set.mem_univ v.1))
  have hsubmonoid_inv : ∀ s : opDetSubmonoid F, ∃ w ∈ opSubalg F Set.univ,
      algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) s.1 * w = 1 := by
    rintro ⟨s, hs⟩
    refine Submonoid.closure_induction ?_ ⟨1, (opSubalg F Set.univ).one_mem, by simp⟩
      (fun a b _ _ ⟨wa, hwa, ha⟩ ⟨wb, hwb, hb⟩ => ⟨wb * wa,
        (opSubalg F Set.univ).mul_mem hwb hwa, by
        rw [map_mul, mul_assoc, ← mul_assoc (algebraMap _ _ b), hb, one_mul, ha]⟩) hs
    rintro _ ⟨α, rfl⟩
    exact ⟨opDetInv F α, opDetInv_mem_opSubalg (Set.mem_univ α), det_mul_opDetInv F α⟩
  rw [eq_top_iff]; intro u _
  obtain ⟨⟨p, s⟩, hus⟩ := IsLocalization.surj (opDetSubmonoid F) u
  obtain ⟨w, hw, hsw⟩ := hsubmonoid_inv s
  rw [show u = algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) p * w by
    rw [← hus, mul_assoc, hsw, mul_one]]
  exact (opSubalg F Set.univ).mul_mem (hpoly p) hw

private lemma mem_opSubalg_iUnion_of_directed {F : Type u} [CommRing F] {ι : Type u} [Nonempty ι]
    (J : ι → Set (OpIdx F)) (hdir : Directed (· ⊆ ·) J) {u : OpUnivAlg F}
    (hu : u ∈ opSubalg F (⋃ i, J i)) : ∃ i : ι, u ∈ opSubalg F (J i) := by
  let B : Subalgebra F (OpUnivAlg F) :=
    { carrier := {x | ∃ i : ι, x ∈ opSubalg F (J i)}
      zero_mem' := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (opSubalg F (J i₀)).zero_mem⟩
      one_mem' := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (opSubalg F (J i₀)).one_mem⟩
      add_mem' := fun {a b} ⟨i, ha⟩ ⟨j, hb⟩ => let ⟨k, hik, hjk⟩ := hdir i j
        ⟨k, (opSubalg F (J k)).add_mem (opSubalg_mono hik ha) (opSubalg_mono hjk hb)⟩
      mul_mem' := fun {a b} ⟨i, ha⟩ ⟨j, hb⟩ => let ⟨k, hik, hjk⟩ := hdir i j
        ⟨k, (opSubalg F (J k)).mul_mem (opSubalg_mono hik ha) (opSubalg_mono hjk hb)⟩
      algebraMap_mem' := fun f =>
        let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, (opSubalg F (J i₀)).algebraMap_mem f⟩ }
  have hle : opSubalg F (⋃ i, J i) ≤ B := by
    rw [opSubalg, Algebra.adjoin_le_iff]
    rintro _ (⟨v, hv, rfl⟩ | ⟨α, hα, rfl⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv; exact ⟨i, X_mem_opSubalg hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hα; exact ⟨i, opDetInv_mem_opSubalg hi⟩
  exact hle hu

/-! ### Zorn poset of partial no-new-constants prime differential ideals -/

/-- Ring-level formulation of the no-new-constants condition on `FractionRing (opSubalg F J ⧸ p)`:
if `b ∉ p` and `b * D(a) - a * D(b) ∈ p`, then `a / b` agrees modulo `p` with a constant in
`D_F.constantSubfield`. -/
private def NoNewFracConstants {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    (J : Set (OpIdx F)) (p : Ideal (opSubalg F J)) : Prop :=
  ∀ a b : opSubalg F J, b ∉ p →
    b * opSubalgDeriv D_F J a - a * opSubalgDeriv D_F J b ∈ p →
    ∃ c₀ ∈ D_F.constantSubfield, a - algebraMap F (opSubalg F J) c₀ * b ∈ p

/-- Poset of compatible partial Picard--Vessiot closure data `(J, p)` where `p` is a prime
differential ideal of `opSubalg F J` whose quotient fraction field introduces no new constants
over `(F, D_F)`. -/
private structure PartialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) : Type u where
  J : Set (OpIdx F)
  p : Ideal (opSubalg F J)
  isPrime : p.IsPrime
  isDiff : ∀ ⦃x : opSubalg F J⦄, x ∈ p → opSubalgDeriv D_F J x ∈ p
  noNewConst : NoNewFracConstants D_F J p

private instance instLEPartialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    LE (PartialClosure D_F) where
  le c₁ c₂ := ∃ hJ : c₁.J ⊆ c₂.J,
    c₂.p.comap (Subalgebra.inclusion (opSubalg_mono hJ)).toRingHom = c₁.p

private instance instPartialOrderPartialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    PartialOrder (PartialClosure D_F) where
  le := (· ≤ ·)
  le_refl c := ⟨Set.Subset.rfl, Ideal.comap_id c.p⟩
  le_trans _ _ _ := by
    rintro ⟨h₁, hp₁⟩ ⟨h₂, hp₂⟩
    exact ⟨h₁.trans h₂, by ext x; rw [← hp₁, ← hp₂]; rfl⟩
  le_antisymm a b := by
    rintro ⟨h₁, hp₁⟩ ⟨h₂, _⟩
    have hJ : a.J = b.J := Set.Subset.antisymm h₁ h₂
    cases a with | mk Ja pa _ _ _ => cases b with | mk Jb pb _ _ _ =>
    dsimp only at hJ h₁ hp₁; subst hJ
    have hp : pa = pb := ((Ideal.comap_id pb).symm.trans hp₁).symm; subst hp; rfl

/-- Identity-matrix counit `MvPolynomial (OpVar F) F →ₐ[F] F` sending diagonal variables to `1`
and off-diagonal variables to `0`. -/
private noncomputable def opCounit (F : Type u) [CommRing F] :
    MvPolynomial (OpVar F) F →ₐ[F] F :=
  MvPolynomial.aeval fun v : OpVar F => if v.2.1 = v.2.2 then 1 else 0

private lemma opCounit_eq_one_of_mem_opDetSubmonoid {F : Type u} [CommRing F]
    {s : MvPolynomial (OpVar F) F} (hs : s ∈ opDetSubmonoid F) : opCounit F s = 1 := by
  refine Submonoid.closure_induction ?_ (map_one _)
    (fun _ _ _ _ hx hy => by rw [map_mul, hx, hy, mul_one]) hs
  rintro _ ⟨α, rfl⟩
  have hmat : (opGenMat F α).map (opCounit F) = 1 := by
    ext i j; simp [opGenMat, opCounit, Matrix.one_apply]
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hmat, Matrix.det_one]

/-- `OpUnivAlg F` is nontrivial whenever `F` is nontrivial, witnessed by lifting `opCounit F`. -/
private instance instNontrivialOpUnivAlg (F : Type u) [CommRing F] [Nontrivial F] :
    Nontrivial (OpUnivAlg F) :=
  (IsLocalization.liftAlgHom (M := opDetSubmonoid F) (f := opCounit F) fun y => by
    rw [opCounit_eq_one_of_mem_opDetSubmonoid y.2]; exact isUnit_one).toRingHom.domain_nontrivial

private lemma deriv_div_eq_zero_of_mul_sub {K : Type*} [Field K] (D : Derivation ℤ K K)
    {a b : K} (hb : b ≠ 0) (h : b * D a - a * D b = 0) : a / b ∈ D.constantSubring := by
  have hmul : D ((a / b) * b) = D a := by rw [div_mul_cancel₀ a hb]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hmul
  have h2 : b * (b * D (a / b)) = 0 := by
    rw [eq_sub_of_add_eq' hmul, mul_sub, ← mul_assoc, mul_div_cancel₀ a hb, h]
  exact Derivation.mem_constantSubring_iff.mpr
    ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hb)).resolve_left hb)

/-- Base element `(∅, ⊥)` of `PartialClosure D_F`. -/
private noncomputable def emptyPartialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    PartialClosure D_F := by
  have heq : opSubalg F ∅ = ⊥ := opSubalg_empty F
  have hmem_bot : ∀ x : opSubalg F ∅, ∃ f : F, algebraMap F (opSubalg F ∅) f = x := fun x =>
    let ⟨f, hf⟩ := Algebra.mem_bot.mp (heq ▸ x.2 : x.1 ∈ (⊥ : Subalgebra F (OpUnivAlg F)))
    ⟨f, Subtype.ext hf⟩
  have hinj : Function.Injective (algebraMap F (opSubalg F ∅)) :=
    (algebraMap F (opSubalg F ∅)).injective
  have hbot_prime : (⊥ : Ideal (opSubalg F ∅)).IsPrime := ⟨fun htop =>
    one_ne_zero (hinj (by rw [map_one, map_zero]
                          exact Ideal.mem_bot.mp (htop ▸ Submodule.mem_top))),
    fun {x y} hxy => by
      obtain ⟨fx, rfl⟩ := hmem_bot x; obtain ⟨fy, rfl⟩ := hmem_bot y
      rw [Ideal.mem_bot, ← map_mul] at hxy
      rcases mul_eq_zero.mp (hinj (hxy.trans (map_zero _).symm)) with rfl | rfl
      exacts [Or.inl (by simp), Or.inr (by simp)]⟩
  refine ⟨∅, ⊥, hbot_prime, fun x hx => ?_, fun a b hb hder => ?_⟩
  · rw [Ideal.mem_bot] at hx ⊢; rw [hx, map_zero]
  · obtain ⟨fa, rfl⟩ := hmem_bot a; obtain ⟨fb, rfl⟩ := hmem_bot b
    have hfb0 : fb ≠ 0 := by rintro rfl; exact hb (by simp)
    have hderF : fb * D_F fa - fa * D_F fb = 0 := hinj <| by
      simpa [opSubalgDeriv_algebraMap, map_sub, map_mul] using Ideal.mem_bot.mp hder
    refine ⟨fa / fb, Derivation.mem_constantSubfield_iff.mpr
      (Derivation.mem_constantSubring_iff.mp (deriv_div_eq_zero_of_mul_sub D_F hfb0 hderF)), ?_⟩
    rw [Ideal.mem_bot, ← map_mul, ← map_sub, div_mul_cancel₀ fa hfb0, sub_self, map_zero]

/-- Every chain in `PartialClosure D_F` admits an upper bound. -/
private lemma exists_upperBound_chain_partialClosure {F : Type u} [Field F]
    (D_F : Derivation ℤ F F) {C : Set (PartialClosure D_F)} (hC : IsChain (· ≤ ·) C) :
    ∃ ub : PartialClosure D_F, ∀ c ∈ C, c ≤ ub := by
  by_cases hne : C.Nonempty
  · have : Nonempty C := hne.to_subtype
    let J_ub : Set (OpIdx F) := ⋃ c : C, c.1.J
    have hdirC : Directed (· ≤ ·) (fun c : C => c.1) := hC.directed
    have hdirJ : Directed (· ⊆ ·) (fun c : C => c.1.J) := fun c₁ c₂ =>
      let ⟨c₃, h₁₃, h₂₃⟩ := hdirC c₁ c₂; ⟨c₃, h₁₃.choose, h₂₃.choose⟩
    have hsub : ∀ c : C, c.1.J ⊆ J_ub := fun c => Set.subset_iUnion (fun x : C => x.1.J) c
    have hmem_iff : ∀ (c₁ c₂ : C), c₁.1 ≤ c₂.1 → ∀ (u : OpUnivAlg F)
        (h₁ : u ∈ opSubalg F c₁.1.J) (h₂ : u ∈ opSubalg F c₂.1.J),
        (⟨u, h₁⟩ : opSubalg F c₁.1.J) ∈ c₁.1.p ↔ (⟨u, h₂⟩ : opSubalg F c₂.1.J) ∈ c₂.1.p := by
      rintro c₁ c₂ ⟨_, hp₁₂⟩ u h₁ h₂; rw [← hp₁₂, Ideal.mem_comap]; exact Iff.rfl
    obtain ⟨c₀⟩ := ‹Nonempty C›
    let p_ub : Ideal (opSubalg F J_ub) :=
      { carrier := {x | ∃ c : C, ∃ hx : x.1 ∈ opSubalg F c.1.J,
          (⟨x.1, hx⟩ : opSubalg F c.1.J) ∈ c.1.p}
        zero_mem' := ⟨c₀, (opSubalg F c₀.1.J).zero_mem, c₀.1.p.zero_mem⟩
        add_mem' := fun {x y} ⟨c₁, hx₁, hxp⟩ ⟨c₂, hy₂, hyp⟩ => by
          obtain ⟨c₃, h₁₃, h₂₃⟩ := hdirC c₁ c₂
          have hx₃ := opSubalg_mono h₁₃.choose hx₁; have hy₃ := opSubalg_mono h₂₃.choose hy₂
          exact ⟨c₃, (opSubalg F c₃.1.J).add_mem hx₃ hy₃, c₃.1.p.add_mem
            ((hmem_iff c₁ c₃ h₁₃ x.1 hx₁ hx₃).mp hxp) ((hmem_iff c₂ c₃ h₂₃ y.1 hy₂ hy₃).mp hyp)⟩
        smul_mem' := fun r {x} ⟨c₁, hx₁, hxp⟩ => by
          obtain ⟨c₂, hr₂⟩ := mem_opSubalg_iUnion_of_directed (fun c : C => c.1.J) hdirJ r.2
          obtain ⟨c₃, h₁₃, h₂₃⟩ := hdirC c₁ c₂
          have hx₃ := opSubalg_mono h₁₃.choose hx₁; have hr₃ := opSubalg_mono h₂₃.choose hr₂
          exact ⟨c₃, (opSubalg F c₃.1.J).mul_mem hr₃ hx₃,
            c₃.1.p.mul_mem_left ⟨r.1, hr₃⟩ ((hmem_iff c₁ c₃ h₁₃ x.1 hx₁ hx₃).mp hxp)⟩ }
    have hcomap : ∀ c : C,
        p_ub.comap (Subalgebra.inclusion (opSubalg_mono (hsub c))).toRingHom = c.1.p := by
      intro c; ext x; rw [Ideal.mem_comap]
      change (∃ c' : C, ∃ hx' : x.1 ∈ opSubalg F c'.1.J,
        (⟨x.1, hx'⟩ : opSubalg F c'.1.J) ∈ c'.1.p) ↔ x ∈ c.1.p
      refine ⟨fun ⟨c', hx', hxp'⟩ => ?_, fun hx => ⟨c, x.2, hx⟩⟩
      obtain ⟨c₃, hc₃, hc'₃⟩ := hdirC c c'; have hx₃ := opSubalg_mono hc₃.choose x.2
      exact (hmem_iff c c₃ hc₃ x.1 x.2 hx₃).mpr ((hmem_iff c' c₃ hc'₃ x.1 hx' hx₃).mp hxp')
    have hp_prime : p_ub.IsPrime := by
      refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
      · have h1 : (1 : opSubalg F c₀.1.J) ∈ c₀.1.p := by
          rw [← hcomap c₀, Ideal.mem_comap, map_one]; exact htop ▸ Submodule.mem_top
        exact c₀.1.isPrime.ne_top (c₀.1.p.eq_top_iff_one.mpr h1)
      · obtain ⟨c₁, hx₁⟩ := mem_opSubalg_iUnion_of_directed (fun c : C => c.1.J) hdirJ x.2
        obtain ⟨c₂, hy₂⟩ := mem_opSubalg_iUnion_of_directed (fun c : C => c.1.J) hdirJ y.2
        obtain ⟨c₃, hxy₃, hxyp₃⟩ := hxy
        obtain ⟨c₄, h₁₄, h₂₄⟩ := hdirC c₁ c₂; obtain ⟨c₅, h₄₅, h₃₅⟩ := hdirC c₄ c₃
        have hx₅ := opSubalg_mono (h₁₄.choose.trans h₄₅.choose) hx₁
        have hy₅ := opSubalg_mono (h₂₄.choose.trans h₄₅.choose) hy₂
        have hmul₅ : (⟨x.1, hx₅⟩ : opSubalg F c₅.1.J) * ⟨y.1, hy₅⟩ ∈ c₅.1.p :=
          (hmem_iff c₃ c₅ h₃₅ (x * y).1 hxy₃ ((opSubalg F c₅.1.J).mul_mem hx₅ hy₅)).mp hxyp₃
        exact (c₅.1.isPrime.mem_or_mem hmul₅).elim (fun h => Or.inl ⟨c₅, hx₅, h⟩)
          fun h => Or.inr ⟨c₅, hy₅, h⟩
    have hp_diff : ∀ ⦃x : opSubalg F J_ub⦄, x ∈ p_ub → opSubalgDeriv D_F J_ub x ∈ p_ub :=
      fun _ ⟨c, hx, hxp⟩ => ⟨c, opUnivDeriv_mem_opSubalg D_F c.1.J hx, c.1.isDiff hxp⟩
    have hp_nnc : NoNewFracConstants D_F J_ub p_ub := by
      intro a b hb ⟨c₃, hd₃, hdp₃⟩
      obtain ⟨c₁, ha₁⟩ := mem_opSubalg_iUnion_of_directed (fun c : C => c.1.J) hdirJ a.2
      obtain ⟨c₂, hb₂⟩ := mem_opSubalg_iUnion_of_directed (fun c : C => c.1.J) hdirJ b.2
      obtain ⟨c₄, h₁₄, h₂₄⟩ := hdirC c₁ c₂; obtain ⟨c₅, h₄₅, h₃₅⟩ := hdirC c₄ c₃
      let a' : opSubalg F c₅.1.J := ⟨a.1, opSubalg_mono (h₁₄.choose.trans h₄₅.choose) ha₁⟩
      let b' : opSubalg F c₅.1.J := ⟨b.1, opSubalg_mono (h₂₄.choose.trans h₄₅.choose) hb₂⟩
      have hb' : b' ∉ c₅.1.p := fun hb'p => hb ⟨c₅, b'.2, hb'p⟩
      have hder' : b' * opSubalgDeriv D_F c₅.1.J a' - a' * opSubalgDeriv D_F c₅.1.J b' ∈
          c₅.1.p :=
        (hmem_iff c₃ c₅ h₃₅ (b * opSubalgDeriv D_F J_ub a - a * opSubalgDeriv D_F J_ub b).1
          hd₃ (b' * opSubalgDeriv D_F c₅.1.J a' - a' * opSubalgDeriv D_F c₅.1.J b').2).mp hdp₃
      obtain ⟨c_const, hc_const, hrel⟩ := c₅.1.noNewConst a' b' hb' hder'
      exact ⟨c_const, hc_const,
        ⟨c₅, (a' - algebraMap F (opSubalg F c₅.1.J) c_const * b').2, hrel⟩⟩
    exact ⟨⟨J_ub, p_ub, hp_prime, hp_diff, hp_nnc⟩, fun c hc => ⟨hsub ⟨c, hc⟩, hcomap ⟨c, hc⟩⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨emptyPartialClosure D_F, fun _ h => (Set.notMem_empty _ h).elim⟩

private lemma exists_maximal_partialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    ∃ m : PartialClosure D_F, Maximal (fun _ => True) m := by
  obtain ⟨m, -, hm⟩ := zorn_le₀ {c : PartialClosure D_F | True}
    fun C _ hC => let ⟨ub, hub⟩ := exists_upperBound_chain_partialClosure D_F hC;
      ⟨ub, trivial, fun c hc => hub c hc⟩
  exact ⟨m, trivial, fun _ _ hle => hm trivial hle⟩

/-! ### Quotient-fraction differential fields and Zorn maximality (`J = Set.univ`) -/

/-- Local field wrapper isolating `Field` and `Algebra` instances from `OreLocalization`'s
`ℤ`-algebra instance on `FractionRing`. -/
private structure QuotFrac {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] : Type u where
  val : FractionRing (R ⧸ p)

private def quotFracEquiv {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    QuotFrac p ≃ FractionRing (R ⧸ p) where
  toFun := QuotFrac.val
  invFun := QuotFrac.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFieldQuotFrac {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] : Field (QuotFrac p) :=
  (quotFracEquiv p).field

private noncomputable def quotFracRingEquiv {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] : FractionRing (R ⧸ p) ≃+* QuotFrac p :=
  (quotFracEquiv p).ringEquiv.symm

private noncomputable instance instAlgebraQuotFrac {F R : Type u} [Field F] [CommRing R]
    [Algebra F R] (p : Ideal R) [p.IsPrime] : Algebra F (QuotFrac p) :=
  ((quotFracRingEquiv p).toRingHom.comp (algebraMap F (FractionRing (R ⧸ p)))).toAlgebra

private lemma charZero_quotFrac (F : Type u) [Field F] [CharZero F] {R : Type u} [CommRing R]
    [Algebra F R] (p : Ideal R) [p.IsPrime] : CharZero (QuotFrac p) :=
  charZero_of_injective_algebraMap (algebraMap F (QuotFrac p)).injective

/-- Canonical `F`-algebra homomorphism `R →ₐ[F] QuotFrac p`. -/
private noncomputable def quotFracMap {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    (p : Ideal R) [p.IsPrime] : R →ₐ[F] QuotFrac p where
  toRingHom := (quotFracRingEquiv p).toRingHom.comp
    ((algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p))
  commutes' _ := rfl

private lemma quotFracMap_eq_zero_iff {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    (p : Ideal R) [p.IsPrime] (x : R) : quotFracMap (F := F) p x = 0 ↔ x ∈ p := by
  change quotFracRingEquiv p (algebraMap (R ⧸ p) (FractionRing (R ⧸ p))
    (Ideal.Quotient.mk p x)) = 0 ↔ x ∈ p
  rw [map_eq_zero_iff _ (quotFracRingEquiv p).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p))),
    Ideal.Quotient.eq_zero_iff_mem]

private lemma surj_quotFrac {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    (p : Ideal R) [p.IsPrime] (z : QuotFrac p) :
    ∃ a b : R, b ∉ p ∧ z = quotFracMap (F := F) p a / quotFracMap (F := F) p b := by
  obtain ⟨qa, qb, hqb, hdiv⟩ :=
    IsFractionRing.div_surjective (A := R ⧸ p) ((quotFracRingEquiv p).symm z)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective qa
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
  refine ⟨a, b, fun hbp => mem_nonZeroDivisors_iff_ne_zero.mp hqb
    (Ideal.Quotient.eq_zero_iff_mem.mpr hbp), ?_⟩
  have h1 := congrArg (quotFracRingEquiv p) hdiv.symm
  rwa [(quotFracRingEquiv p).apply_symm_apply, map_div₀] at h1

/-- Quotient derivation on `R ⧸ p` constructed via `QuotientAddGroup.lift` to avoid any
`Algebra ℤ` instance mismatch across subalgebras. -/
private noncomputable def quotRingDeriv {R : Type u} [CommRing R]
    (d : Derivation ℤ R R) (p : Ideal R) (hp : ∀ ⦃x : R⦄, x ∈ p → d x ∈ p) :
    Derivation ℤ (R ⧸ p) (R ⧸ p) :=
  let toAdd : (R ⧸ p) →+ (R ⧸ p) :=
    QuotientAddGroup.lift p.toAddSubgroup
      ((Ideal.Quotient.mk p).toAddMonoidHom.comp d.toLinearMap.toAddMonoidHom)
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hp hx)
  { toFun := toAdd, map_add' := toAdd.map_add, map_smul' := fun n q => toAdd.map_zsmul n q
    map_one_eq_zero' := by change Ideal.Quotient.mk p (d 1) = 0; rw [d.map_one_eq_zero, map_zero]
    leibniz' := fun q₁ q₂ => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      change Ideal.Quotient.mk p (d (x * y)) =
        Ideal.Quotient.mk p x * Ideal.Quotient.mk p (d y) +
          Ideal.Quotient.mk p y * Ideal.Quotient.mk p (d x)
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }

private lemma quotRingDeriv_mk {R : Type u} [CommRing R]
    (d : Derivation ℤ R R) (p : Ideal R) (hp : ∀ ⦃x : R⦄, x ∈ p → d x ∈ p) (x : R) :
    quotRingDeriv d p hp (Ideal.Quotient.mk p x) = Ideal.Quotient.mk p (d x) := rfl

private noncomputable def derivationToQuotFrac {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] {mA : Module (FractionRing (R ⧸ p)) (FractionRing (R ⧸ p))}
    {mZ : Module ℤ (FractionRing (R ⧸ p))}
    (hmA : ∀ x y : FractionRing (R ⧸ p), @SMul.smul _ _ mA.toSMul x y = x * y)
    (d : @Derivation ℤ (FractionRing (R ⧸ p)) (FractionRing (R ⧸ p)) _ _ _ _ mA mZ) :
    Derivation ℤ (QuotFrac p) (QuotFrac p) where
  toFun z := quotFracRingEquiv p (d ((quotFracRingEquiv p).symm z))
  map_add' x y := by
    let e := quotFracRingEquiv p
    change e (d (e.symm (x + y))) = e (d (e.symm x)) + e (d (e.symm y))
    rw [map_add, @Derivation.map_add ℤ _ _ _ _ _ _ mA mZ d, map_add]
  map_smul' n x := by
    let e := quotFracRingEquiv p
    change e (d (e.symm (n • x))) = n • e (d (e.symm x))
    let hadd : FractionRing (R ⧸ p) →+ FractionRing (R ⧸ p) :=
      { toFun := d, map_zero' := @Derivation.map_zero ℤ _ _ _ _ _ _ mA mZ d
        map_add' := @Derivation.map_add ℤ _ _ _ _ _ _ mA mZ d }
    rw [map_zsmul]
    exact (congrArg e (hadd.map_zsmul n (e.symm x))).trans (map_zsmul e n (d (e.symm x)))
  map_one_eq_zero' := by
    let e := quotFracRingEquiv p; change e (d (e.symm 1)) = 0
    rw [map_one, @Derivation.map_one_eq_zero ℤ _ _ _ _ _ _ mA mZ d, map_zero]
  leibniz' x y := by
    let e := quotFracRingEquiv p
    change e (d (e.symm (x * y))) = x * e (d (e.symm y)) + y * e (d (e.symm x))
    have hleib := (@Derivation.leibniz ℤ _ _ _ _ _ _ mA mZ d (e.symm x) (e.symm y)).trans
      (congrArg₂ (· + ·) (hmA _ _) (hmA _ _))
    rw [map_mul, hleib, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

/-- Derivation on `QuotFrac p` extending `d : Derivation ℤ R R` across `quotFracMap p`. -/
private noncomputable def quotFracDeriv {R : Type u} [CommRing R]
    (d : Derivation ℤ R R) (p : Ideal R) [p.IsPrime] (hp : ∀ ⦃x : R⦄, x ∈ p → d x ∈ p) :
    Derivation ℤ (QuotFrac p) (QuotFrac p) :=
  derivationToQuotFrac p (fun _ _ => rfl)
    ((quotRingDeriv d p hp).localization (nonZeroDivisors (R ⧸ p)) (FractionRing (R ⧸ p)))

private lemma quotFracDeriv_quotFracMap {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    (d : Derivation ℤ R R) (p : Ideal R) [p.IsPrime] (hp : ∀ ⦃x : R⦄, x ∈ p → d x ∈ p) (x : R) :
    quotFracDeriv d p hp (quotFracMap (F := F) p x) = quotFracMap (F := F) p (d x) := by
  let e := quotFracRingEquiv p
  let d_loc := (quotRingDeriv d p hp).localization (nonZeroDivisors (R ⧸ p)) (FractionRing (R ⧸ p))
  change e (d_loc (e.symm (e (algebraMap (R ⧸ p) (FractionRing (R ⧸ p))
    (Ideal.Quotient.mk p x))))) =
    e (algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p (d x)))
  rw [e.symm_apply_apply, (quotRingDeriv d p hp).localization_algebraMap
    (nonZeroDivisors (R ⧸ p)) (FractionRing (R ⧸ p)), quotRingDeriv_mk]

private lemma isDiffExtension_quotFracDeriv {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    {D_F : Derivation ℤ F F} {d : Derivation ℤ R R}
    (h_ext : ∀ f : F, d (algebraMap F R f) = algebraMap F R (D_F f))
    (p : Ideal R) [p.IsPrime] (hp : ∀ ⦃x : R⦄, x ∈ p → d x ∈ p) :
    IsDiffExtension D_F (quotFracDeriv d p hp) := fun f => by
  have halg : ∀ y : F, algebraMap F (QuotFrac p) y = quotFracMap (F := F) p (algebraMap F R y) :=
    fun y => ((quotFracMap (F := F) p).commutes y).symm
  rw [halg f, quotFracDeriv_quotFracMap, h_ext, ← halg (D_F f)]

private lemma hasNoNewConstants_quotFracDeriv {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    {D_F : Derivation ℤ F F} {d : Derivation ℤ R R}
    (p : Ideal R) [p.IsPrime] (hp : ∀ ⦃x : R⦄, x ∈ p → d x ∈ p)
    (hnnc : ∀ a b : R, b ∉ p → b * d a - a * d b ∈ p →
      ∃ c₀ ∈ D_F.constantSubfield, a - algebraMap F R c₀ * b ∈ p) :
    Derivation.HasNoNewConstants D_F (quotFracDeriv d p hp) := by
  intro z hz
  have hz0 : quotFracDeriv d p hp z = 0 := Derivation.mem_constantSubring_iff.mp hz
  obtain ⟨a, b, hb, rfl⟩ := surj_quotFrac (F := F) p z
  let φ := quotFracMap (F := F) p
  have hφb : φ b ≠ 0 := fun h0 => hb ((quotFracMap_eq_zero_iff (F := F) p b).mp h0)
  have hmul : quotFracDeriv d p hp ((φ a / φ b) * φ b) = quotFracDeriv d p hp (φ a) := by
    rw [div_mul_cancel₀ (φ a) hφb]
  rw [(quotFracDeriv d p hp).leibniz, smul_eq_mul, smul_eq_mul, hz0, mul_zero, add_zero,
    quotFracDeriv_quotFracMap, quotFracDeriv_quotFracMap] at hmul
  have hrel0 : φ (b * d a - a * d b) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hmul, ← mul_assoc, mul_comm (φ b), div_mul_cancel₀ _ hφb,
      sub_self]
  obtain ⟨c₀, hc₀, hc_mem⟩ := hnnc a b hb ((quotFracMap_eq_zero_iff (F := F) p _).mp hrel0)
  have hφ_eq : φ a = algebraMap F (QuotFrac p) c₀ * φ b := by
    have h0 : φ (a - algebraMap F R c₀ * b) = 0 := (quotFracMap_eq_zero_iff (F := F) p _).mpr hc_mem
    rw [map_sub, map_mul, AlgHom.commutes] at h0; exact sub_eq_zero.mp h0
  exact ⟨c₀, hc₀, by rw [hφ_eq, mul_div_cancel_right₀ _ hφb]⟩

private lemma diffCompanion_neg_comp_map {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] (α : OpIdx F) :
    (Derivation.diffCompanion (-(algebraMap F K ∘ α.2))).map (algebraMap K L) =
      (opCompanion α).map (algebraMap F L) := by
  ext i k
  by_cases hi : i.val + 1 < α.1 + 1
  · simp only [opCompanion, Matrix.map_apply]
    rw [Derivation.diffCompanion_apply_of_lt _ k hi, Derivation.diffCompanion_apply_of_lt _ k hi]
    split_ifs <;> simp
  · simp only [opCompanion, Matrix.map_apply]
    rw [Derivation.diffCompanion_apply_of_not_lt _ k hi,
      Derivation.diffCompanion_apply_of_not_lt _ k hi]
    simp [IsScalarTower.algebraMap_apply F K L]

private lemma opUnivAlg_diffHom_of_X {F L : Type u} [Field F] [Field L] [Algebra F L]
    (D_F : Derivation ℤ F F) (D_L : Derivation ℤ L L) (h_ext : IsDiffExtension D_F D_L)
    (Ψ_U : OpUnivAlg F →ₐ[F] L) (J : Set (OpIdx F))
    (hX : ∀ (β : OpIdx F), β ∈ J → ∀ i j : Fin (β.1 + 1),
      Ψ_U (opUnivDeriv D_F (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
        (MvPolynomial.X ⟨β, (i, j)⟩))) =
      D_L (Ψ_U (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
        (MvPolynomial.X ⟨β, (i, j)⟩)))) :
    ∀ x : opSubalg F J, (Ψ_U.comp (opSubalg F J).val) (opSubalgDeriv D_F J x) =
      D_L ((Ψ_U.comp (opSubalg F J).val) x) := by
  let S_diff : Subalgebra F (OpUnivAlg F) :=
    { carrier := {u | Ψ_U (opUnivDeriv D_F u) = D_L (Ψ_U u)}
      zero_mem' := by simp
      one_mem' := by
        change Ψ_U (opUnivDeriv D_F 1) = D_L (Ψ_U 1)
        rw [(opUnivDeriv D_F).map_one_eq_zero, map_zero, map_one, D_L.map_one_eq_zero]
      add_mem' := fun {a b} ha hb => by
        change Ψ_U (opUnivDeriv D_F (a + b)) = D_L (Ψ_U (a + b))
        rw [map_add, map_add, ha, hb, map_add, map_add]
      mul_mem' := fun {a b} ha hb => by
        change Ψ_U (opUnivDeriv D_F (a * b)) = D_L (Ψ_U (a * b))
        rw [(opUnivDeriv D_F).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          ha, hb, map_mul, D_L.leibniz, smul_eq_mul, smul_eq_mul]
      algebraMap_mem' := fun f => by
        change Ψ_U (opUnivDeriv D_F (algebraMap F _ f)) = D_L (Ψ_U (algebraMap F _ f))
        rw [opUnivDeriv_algebraMap_base, AlgHom.commutes, AlgHom.commutes, h_ext] }
  have hle : opSubalg F J ≤ S_diff := by
    rw [opSubalg, Algebra.adjoin_le_iff]
    rintro _ (⟨⟨β, i, j⟩, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · exact hX β hβ i j
    · let d_β := algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det
      have hdet_eq : Ψ_U (opUnivDeriv D_F d_β) = D_L (Ψ_U d_β) := by
        have hmem : algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det ∈
            S_diff := by
          rw [Matrix.det_apply, map_sum]
          refine S_diff.sum_mem fun σ _ => ?_
          rw [Units.smul_def, map_zsmul, map_prod]
          exact S_diff.zsmul_mem (S_diff.prod_mem fun i _ => hX β hβ (σ i) i) _
        exact hmem
      have hmul1 : Ψ_U d_β * Ψ_U (opDetInv F β) = 1 := by
        rw [← map_mul, det_mul_opDetInv, map_one]
      have hder1 := congrArg (fun u => Ψ_U (opUnivDeriv D_F u)) (det_mul_opDetInv F β)
      rw [(opUnivDeriv D_F).map_one_eq_zero, map_zero, (opUnivDeriv D_F).leibniz,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hdet_eq] at hder1
      have hder2 := congrArg D_L hmul1
      rw [D_L.map_one_eq_zero, D_L.leibniz, smul_eq_mul, smul_eq_mul] at hder2
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul1)
        (add_right_cancel (hder1.trans hder2.symm))
  exact fun x => hle x.2

private lemma opGenMat_det_eq_sum_opSubalg {F : Type u} [Field F] (D_F : Derivation ℤ F F)
    {J : Set (OpIdx F)} {β : OpIdx F} (hβ : β ∈ J) :
    (⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det,
        (det_and_deriv_mem_opSubalg D_F hβ).1⟩ : opSubalg F J) =
      ∑ σ : Equiv.Perm (Fin (β.1 + 1)),
        Equiv.Perm.sign σ • ∏ i : Fin (β.1 + 1),
          (⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
            (MvPolynomial.X ⟨β, (σ i, i)⟩), X_mem_opSubalg hβ⟩ : opSubalg F J) := by
  apply Subtype.ext
  change algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det =
    (opSubalg F J).val (∑ σ : Equiv.Perm (Fin (β.1 + 1)),
      Equiv.Perm.sign σ • ∏ i : Fin (β.1 + 1),
        (⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
          (MvPolynomial.X ⟨β, (σ i, i)⟩), X_mem_opSubalg hβ⟩ : opSubalg F J))
  rw [Matrix.det_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, map_prod, map_prod]; rfl

/-- Every maximal element of `PartialClosure D_F` has `J = Set.univ`. -/
private lemma maximal_partialClosure_J_eq_univ {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    {m : PartialClosure D_F} (hm : Maximal (fun _ => True) m) : m.J = Set.univ := by
  classical
  by_contra hne_univ
  obtain ⟨α, -, hα⟩ := Set.not_subset.mp fun h =>
    hne_univ (Set.eq_univ_of_forall fun x => h (Set.mem_univ x))
  let _ : m.p.IsPrime := m.isPrime
  let K₀ : Type u := QuotFrac m.p
  have : CharZero K₀ := charZero_quotFrac F m.p
  let D_K₀ : Derivation ℤ K₀ K₀ := quotFracDeriv (opSubalgDeriv D_F m.J) m.p m.isDiff
  have hK₀_ext := isDiffExtension_quotFracDeriv (opSubalgDeriv_algebraMap D_F m.J) m.p m.isDiff
  have hK₀_nnc := hasNoNewConstants_quotFracDeriv m.p m.isDiff m.noNewConst
  have : IsAlgClosed D_K₀.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants hK₀_ext hK₀_nnc
  obtain ⟨L, instFieldL, instAlgKL, D_L, hPV_L⟩ :=
    exists_isPicardVessiotExtFor D_K₀ (algebraMap F K₀ ∘ α.2)
  let _ : Field L := instFieldL; let _ : Algebra K₀ L := instAlgKL
  let _ : Algebra F L := ((algebraMap K₀ L).comp (algebraMap F K₀)).toAlgebra
  have : IsScalarTower F K₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Z_α, hKL_ext, hZ_α_raw, -, hKL_nnc⟩ :=
    (isPicardVessiotExtFor_iff_companion (algebraMap F K₀ ∘ α.2)).mp hPV_L
  have hFL_ext : IsDiffExtension D_F D_L := hK₀_ext.trans hKL_ext
  have hFL_nnc : Derivation.HasNoNewConstants D_F D_L := hasNoNewConstants_trans hK₀_nnc hKL_nnc
  have hZ_α : D_L.IsFundamentalMatrix ((opCompanion α).map (algebraMap F L)) Z_α := by
    rwa [diffCompanion_neg_comp_map (F := F) (K := K₀) (L := L) α] at hZ_α_raw
  let ι₀ : opSubalg F m.J →ₐ[F] K₀ := quotFracMap (F := F) m.p
  let ι_L : opSubalg F m.J →ₐ[F] L := (IsScalarTower.toAlgHom F K₀ L).comp ι₀
  have hι_L_zero : ∀ x : opSubalg F m.J, ι_L x = 0 ↔ x ∈ m.p := fun x => by
    change algebraMap K₀ L (ι₀ x) = 0 ↔ x ∈ m.p
    rw [map_eq_zero_iff _ (algebraMap K₀ L).injective, quotFracMap_eq_zero_iff]
  have hι_L_diff : ∀ x : opSubalg F m.J, ι_L (opSubalgDeriv D_F m.J x) = D_L (ι_L x) := fun x => by
    change algebraMap K₀ L (ι₀ (opSubalgDeriv D_F m.J x)) = D_L (algebraMap K₀ L (ι₀ x))
    rw [hKL_ext, quotFracDeriv_quotFracMap]
  let evalVar : OpVar F → L := fun v =>
    if hv : v.1 ∈ m.J then
      ι_L ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.X v),
        X_mem_opSubalg hv⟩
    else if hβα : v.1 = α then
      (Z_α : Matrix (Fin (α.1 + 1)) (Fin (α.1 + 1)) L)
        (Fin.cast (by rw [hβα]) v.2.1) (Fin.cast (by rw [hβα]) v.2.2)
    else if v.2.1 = v.2.2 then 1 else 0
  let Ψ_P : MvPolynomial (OpVar F) F →ₐ[F] L := MvPolynomial.aeval evalVar
  have hΨ_P_det_mem : ∀ {β : OpIdx F} (hβ : β ∈ m.J), Ψ_P (opGenMat F β).det =
      ι_L ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det,
        (det_and_deriv_mem_opSubalg D_F hβ).1⟩ := fun {β} hβ => by
    rw [opGenMat_det_eq_sum_opSubalg D_F hβ, Matrix.det_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul, map_prod, map_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ => by simp [Ψ_P, opGenMat, evalVar, hβ]
  have hΨ_P_units : ∀ s : opDetSubmonoid F, IsUnit (Ψ_P s.1) := by
    rintro ⟨s, hs⟩
    refine Submonoid.closure_induction ?_ (by rw [map_one]; exact isUnit_one)
      (fun x y _ _ hx hy => by rw [map_mul]; exact hx.mul hy) hs
    rintro _ ⟨β, rfl⟩; dsimp only
    by_cases hβ : β ∈ m.J
    · rw [hΨ_P_det_mem hβ]
      have hmul1 : (⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det,
          (det_and_deriv_mem_opSubalg D_F hβ).1⟩ : opSubalg F m.J) *
          ⟨opDetInv F β, opDetInv_mem_opSubalg hβ⟩ = 1 := Subtype.ext (det_mul_opDetInv F β)
      exact IsUnit.of_mul_eq_one (ι_L ⟨opDetInv F β, opDetInv_mem_opSubalg hβ⟩)
        (by rw [← map_mul, hmul1, map_one])
    · by_cases hβα : β = α
      · subst hβα
        have hmat : (opGenMat F β).map Ψ_P = (Z_α : Matrix (Fin (β.1 + 1)) (Fin (β.1 + 1)) L) := by
          ext i j; simp [Ψ_P, opGenMat, evalVar, hβ]
        rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hmat]
        exact (Matrix.isUnit_iff_isUnit_det _).mp Z_α.isUnit
      · have hmat : (opGenMat F β).map Ψ_P = 1 := by
          ext i j; simp [Ψ_P, opGenMat, evalVar, hβ, hβα, Matrix.one_apply]
        rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hmat, Matrix.det_one]; exact isUnit_one
  let Ψ_U : OpUnivAlg F →ₐ[F] L :=
    IsLocalization.liftAlgHom (M := opDetSubmonoid F) (f := Ψ_P) hΨ_P_units
  have hΨ_U_poly : ∀ p : MvPolynomial (OpVar F) F,
      Ψ_U (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) p) = Ψ_P p := fun p =>
    IsLocalization.lift_eq (M := opDetSubmonoid F) hΨ_P_units p
  let J' : Set (OpIdx F) := insert α m.J
  let Φ : opSubalg F J' →ₐ[F] L := Ψ_U.comp (opSubalg F J').val
  have hΨ_U_on_J : ∀ x : opSubalg F m.J, Ψ_U x.1 = ι_L x := by
    let B_eq : Subalgebra F (OpUnivAlg F) :=
      { carrier := {u | ∃ hu : u ∈ opSubalg F m.J, Ψ_U u = ι_L ⟨u, hu⟩}
        zero_mem' := ⟨(opSubalg F m.J).zero_mem, by rw [map_zero]; exact (map_zero ι_L).symm⟩
        one_mem' := ⟨(opSubalg F m.J).one_mem, by rw [map_one]; exact (map_one ι_L).symm⟩
        add_mem' := fun {a b} ⟨ha, h₁⟩ ⟨hb, h₂⟩ =>
          ⟨(opSubalg F m.J).add_mem ha hb, by rw [map_add, h₁, h₂]; exact (map_add ι_L _ _).symm⟩
        mul_mem' := fun {a b} ⟨ha, h₁⟩ ⟨hb, h₂⟩ =>
          ⟨(opSubalg F m.J).mul_mem ha hb, by rw [map_mul, h₁, h₂]; exact (map_mul ι_L _ _).symm⟩
        algebraMap_mem' := fun f => ⟨(opSubalg F m.J).algebraMap_mem f,
          by rw [AlgHom.commutes]; exact (ι_L.commutes f).symm⟩ }
    have hle : opSubalg F m.J ≤ B_eq := by
      rw [opSubalg, Algebra.adjoin_le_iff]
      rintro _ (⟨v, hv, rfl⟩ | ⟨β, hβ, rfl⟩)
      · exact ⟨X_mem_opSubalg hv, by simp [hΨ_U_poly, Ψ_P, evalVar, hv]⟩
      · refine ⟨opDetInv_mem_opSubalg hβ, ?_⟩
        have hmul1 : Ψ_U (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det) *
            Ψ_U (opDetInv F β) = 1 := by rw [← map_mul, det_mul_opDetInv, map_one]
        have hmul2 : Ψ_U (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F β).det) *
            ι_L ⟨opDetInv F β, opDetInv_mem_opSubalg hβ⟩ = 1 := by
          rw [hΨ_U_poly, hΨ_P_det_mem hβ, ← map_mul,
            show (⟨_, (det_and_deriv_mem_opSubalg D_F hβ).1⟩ : opSubalg F m.J) *
              ⟨opDetInv F β, opDetInv_mem_opSubalg hβ⟩ = 1 from Subtype.ext (det_mul_opDetInv F β),
            map_one]
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul1) (hmul1.trans hmul2.symm)
    exact fun x => (hle x.2).2
  have hΦ_diff : ∀ x : opSubalg F J', Φ (opSubalgDeriv D_F J' x) = D_L (Φ x) := by
    refine opUnivAlg_diffHom_of_X D_F D_L hFL_ext Ψ_U J' fun β hβ' i j => ?_
    rcases Set.mem_insert_iff.mp hβ' with rfl | hβ
    · rw [opUnivDeriv_algebraMap_poly, hΨ_U_poly, hΨ_U_poly, opPolyDeriv_X, map_sum]
      have hev : ∀ r : Fin (β.1 + 1), Ψ_P (MvPolynomial.X ⟨β, (r, j)⟩) =
          (Z_α : Matrix (Fin (β.1 + 1)) (Fin (β.1 + 1)) L) r j := fun r => by
        simp [Ψ_P, evalVar, hα]
      rw [hev i]
      have hij := congrFun (congrFun
        (Derivation.isMatrixSolution_iff.mp (Derivation.isFundamentalMatrix_iff.mp hZ_α)) i) j
      simp only [Matrix.map_apply, Matrix.mul_apply] at hij
      rw [hij]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.aeval_C, hev k]
    · let x₀ : opSubalg F m.J :=
        ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.X ⟨β, (i, j)⟩),
          X_mem_opSubalg hβ⟩
      rw [show opUnivDeriv D_F (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
          (MvPolynomial.X ⟨β, (i, j)⟩)) = (opSubalgDeriv D_F m.J x₀).1 from rfl,
        hΨ_U_on_J, hι_L_diff, ← hΨ_U_on_J x₀]
  let p' : Ideal (opSubalg F J') := RingHom.ker Φ.toRingHom
  have hp'_diff : ∀ ⦃x : opSubalg F J'⦄, x ∈ p' → opSubalgDeriv D_F J' x ∈ p' := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    change Φ (opSubalgDeriv D_F J' x) = 0; rw [hΦ_diff, show Φ x = 0 from hx, map_zero]
  have hp'_nnc : NoNewFracConstants D_F J' p' := fun a b hb hder => by
    have hΦb : Φ b ≠ 0 := hb
    have hderL : Φ b * D_L (Φ a) - Φ a * D_L (Φ b) = 0 := by
      have h0 : Φ (b * opSubalgDeriv D_F J' a - a * opSubalgDeriv D_F J' b) = 0 := hder
      rwa [map_sub, map_mul, map_mul, hΦ_diff, hΦ_diff] at h0
    obtain ⟨c₀, hc₀, hc_eq⟩ := hFL_nnc _ (deriv_div_eq_zero_of_mul_sub D_L hΦb hderL)
    refine ⟨c₀, hc₀, ?_⟩
    change Φ (a - algebraMap F (opSubalg F J') c₀ * b) = 0
    rw [map_sub, map_mul, AlgHom.commutes, hc_eq, div_mul_cancel₀ _ hΦb, sub_self]
  let c' : PartialClosure D_F := ⟨J', p', RingHom.ker_isPrime Φ.toRingHom, hp'_diff, hp'_nnc⟩
  have hmc' : m ≤ c' := ⟨Set.subset_insert α m.J, by
    ext x; rw [Ideal.mem_comap, RingHom.mem_ker]
    change Ψ_U x.1 = 0 ↔ x ∈ m.p; rw [hΨ_U_on_J x, hι_L_zero]⟩
  exact hα ((hm.2 trivial hmc').choose (Set.mem_insert α m.J))

end UniversalConstruction

section PVClosureConstruction

/-! ### Construction of `PVClosure D_F` and its canonical derivation -/

private noncomputable def maxPartialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    PartialClosure D_F :=
  (exists_maximal_partialClosure D_F).choose

private lemma maxPartialClosure_J_eq_univ {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    (maxPartialClosure D_F).J = Set.univ :=
  maximal_partialClosure_J_eq_univ D_F (exists_maximal_partialClosure D_F).choose_spec

private instance instIsPrimeMaxPartialClosure {F : Type u} [Field F] (D_F : Derivation ℤ F F) :
    (maxPartialClosure D_F).p.IsPrime :=
  (maxPartialClosure D_F).isPrime

/-- Single-step Picard--Vessiot closure of a characteristic-zero differential field `(F, D_F)`
with algebraically closed constant field, constructed in the same universe `Type u`. -/
@[nolint structureInType]
structure PVClosure {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] : Type u where
  private mk ::
  private val : QuotFrac (maxPartialClosure D_F).p

private def pvClosureEquiv {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] :
    PVClosure D_F ≃ QuotFrac (maxPartialClosure D_F).p where
  toFun := PVClosure.val
  invFun := PVClosure.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Field structure on `PVClosure D_F`. -/
@[no_expose] noncomputable instance instFieldPVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Field (PVClosure D_F) :=
  (pvClosureEquiv D_F).field

private noncomputable def pvClosureRingEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    QuotFrac (maxPartialClosure D_F).p ≃+* PVClosure D_F where
  toEquiv := (pvClosureEquiv D_F).symm
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `F`-algebra structure on `PVClosure D_F`. -/
@[no_expose] noncomputable instance instAlgebraPVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Algebra F (PVClosure D_F) :=
  ((pvClosureRingEquiv D_F).toRingHom.comp
    (algebraMap F (QuotFrac (maxPartialClosure D_F).p))).toAlgebra

/-- `PVClosure D_F` has characteristic zero. -/
instance instCharZeroPVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    CharZero (PVClosure D_F) :=
  charZero_of_injective_algebraMap (algebraMap F (PVClosure D_F)).injective

private lemma isPicardVessiotExtFor_diffAdjoin_solutionSpace {F E : Type*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) (h_nnc : Derivation.HasNoNewConstants D_F D_E)
    {n : ℕ} (a : Fin n → F) (hfull : HasFullSolutionSet D_E a) :
    IsPicardVessiotExtFor D_F
      (isDifferentialIntermediateField_diffAdjoin h_ext
        (solutionSpace D_E a : Set E)).restrictDerivation a := by
  let M := diffAdjoin F D_E (solutionSpace D_E a : Set E)
  have hM := isDifferentialIntermediateField_diffAdjoin h_ext (solutionSpace D_E a : Set E)
  let D_M := hM.restrictDerivation
  have h_extM : IsDiffExtension D_F D_M := isDiffExtension_restrictDerivation_left h_ext hM
  have h_nncM : Derivation.HasNoNewConstants D_F D_M :=
    (hasNoNewConstants_of_tower h_extM (isDiffExtension_restrictDerivation_right hM) h_nnc).1
  have hiter_coe : ∀ (r : ℕ) (x : M), ((D_M : M → M)^[r] x : E) = (D_E : E → E)^[r] x.1 :=
    fun r => Nat.rec (fun _ => rfl) (fun _ ih x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]; rfl) r
  have hsol_iff : ∀ y : M, y ∈ solutionSpace D_M a ↔ y.1 ∈ solutionSpace D_E a := fun y => by
    rw [mem_solutionSpace_iff, mem_solutionSpace_iff, monicLinearDiffOp_apply,
      monicLinearDiffOp_apply]
    exact ⟨fun hy => by simpa [IntermediateField.coe_sum, hiter_coe] using congrArg Subtype.val hy,
      fun hy => Subtype.ext (by simpa [IntermediateField.coe_sum, hiter_coe] using hy)⟩
  have hfullM : HasFullSolutionSet D_M a := by
    rw [hasFullSolutionSet_iff]
    have := finiteDimensional_solutionSpace D_E a
    let b := Module.finBasisOfFinrankEq D_E.constantSubfield (solutionSpace D_E a) hfull
    let v : Fin n → solutionSpace D_M a := fun j =>
      ⟨⟨(b j : E), subset_diffAdjoin D_E _ (b j).2⟩, (hsol_iff _).mpr (b j).2⟩
    have hv_li : LinearIndependent D_M.constantSubfield v := by
      rw [linearIndependent_iff']; intro s g hsum j hj
      let g' : Fin n → D_E.constantSubfield := fun i => ⟨(g i : M).1,
        Derivation.mem_constantSubfield_iff.mpr
          (congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp (g i).2))⟩
      have hsum' : ∑ i ∈ s, g' i • b i = 0 := Subtype.ext <| by
        simpa [v, g', Submodule.coe_sum, IntermediateField.coe_sum,
          show ∀ (c : D_M.constantSubfield) (x : M), (c • x : M).1 = (c : M).1 * x.1 from
            fun _ _ => rfl,
          show ∀ (c : D_E.constantSubfield) (x : E), c • x = (c : E) * x from fun _ _ => rfl]
          using congrArg (fun x : solutionSpace D_M a => (x : M).1) hsum
      exact Subtype.ext (Subtype.ext (by
        have h : ((g j : M) : E) = ((0 : D_E.constantSubfield) : E) :=
          congrArg (fun c : D_E.constantSubfield => (c : E))
            (linearIndependent_iff'.mp b.linearIndependent s g' hsum' j hj)
        simpa only [ZeroMemClass.coe_zero] using h))
    have := finiteDimensional_solutionSpace D_M a
    exact le_antisymm (finrank_solutionSpace_le D_M a)
      (by simpa using hv_li.fintype_card_le_finrank)
  have hgenM : diffAdjoin F D_M (solutionSpace D_M a : Set M) = ⊤ := by
    have himg : M.val '' (solutionSpace D_M a : Set M) = (solutionSpace D_E a : Set E) := by
      ext y; exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ (hsol_iff u).mp hu,
        fun hy => ⟨⟨y, subset_diffAdjoin D_E _ hy⟩, (hsol_iff _).mpr hy, rfl⟩⟩
    have hmap : (diffAdjoin F D_M (solutionSpace D_M a : Set M)).map M.val = M := by
      rw [map_diffAdjoin (fun x => hM.coe_restrictDerivation_apply x), himg]
    exact eq_top_iff.mpr fun x _ =>
      let ⟨y, hy, hyx⟩ := (SetLike.ext_iff.mp hmap x.1).mpr x.2; Subtype.ext hyx ▸ hy
  exact ⟨h_extM, h_nncM, hfullM, hgenM⟩

private lemma isPicardVessiotSubfield_of_isPicardVessiotExtFor {F E : Type*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) {M : IntermediateField F E}
    (hM : M.IsDifferentialIntermediateField D_E) {n : ℕ} {a : Fin n → F}
    (hPV : IsPicardVessiotExtFor D_F hM.restrictDerivation a) :
    IsPicardVessiotSubfield D_F D_E M := by
  have hbot := IntermediateField.isDifferentialIntermediateField_bot h_ext
  refine ⟨h_ext, bot_le, hbot, hM, ?_⟩
  let _ : Algebra (⊥ : IntermediateField F E) M :=
    (IntermediateField.inclusion (bot_le : (⊥ : IntermediateField F E) ≤ M)).toRingHom.toAlgebra
  let a_bot : Fin n → (⊥ : IntermediateField F E) := fun j => algebraMap F _ (a j)
  obtain ⟨_, h_nncM, hfullM, hgenM⟩ := hPV
  have hsol_eq : solutionSpace hM.restrictDerivation a_bot =
      solutionSpace hM.restrictDerivation a := by ext y; rfl
  refine ⟨n, a_bot, isDiffExtension_restrictDerivation_of_le bot_le hbot hM, fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nncM c hc
    refine ⟨algebraMap F _ c₀, Derivation.mem_constantSubfield_iff.mpr (Subtype.ext <| by
      change D_E (algebraMap F E c₀) = 0
      rw [h_ext, Derivation.mem_constantSubfield_iff.mp hc₀, map_zero]),
      Subtype.ext (congrArg Subtype.val hc₀_eq)⟩
  · rw [hasFullSolutionSet_iff, hsol_eq]; exact hfullM
  · rw [hsol_eq]
    let L := diffAdjoin (⊥ : IntermediateField F E) hM.restrictDerivation
      (solutionSpace hM.restrictDerivation a : Set M)
    let L_F : IntermediateField F M :=
      { L.toSubfield with algebraMap_mem' := fun f => L.algebraMap_mem (algebraMap F _ f) }
    have hle : diffAdjoin F hM.restrictDerivation (solutionSpace hM.restrictDerivation a : Set M) ≤
        L_F := by
      rw [diffAdjoin_def, IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, s, hs, rfl⟩; exact iterate_mem_diffAdjoin hM.restrictDerivation hs r
    rw [hgenM, top_le_iff] at hle
    exact eq_top_iff.mpr fun x _ => (hle ▸ IntermediateField.mem_top : x ∈ L_F)

section
variable {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
  [IsAlgClosed D_F.constantSubfield]

private lemma algebraMap_pvClosure (f : F) :
    algebraMap F (PVClosure D_F) f =
      pvClosureRingEquiv D_F (algebraMap F (QuotFrac (maxPartialClosure D_F).p) f) := rfl

/-- Canonical extending derivation on the single-step Picard--Vessiot closure `PVClosure D_F`. -/
noncomputable def pvClosureDeriv : Derivation ℤ (PVClosure D_F) (PVClosure D_F) :=
  let m := maxPartialClosure D_F
  let d₀ := quotFracDeriv (opSubalgDeriv D_F m.J) m.p m.isDiff
  let e := pvClosureRingEquiv D_F
  { toFun := fun z => e (d₀ (e.symm z))
    map_add' := fun x y => by rw [map_add, d₀.map_add, map_add]
    map_smul' := fun n x => by
      let hadd : QuotFrac m.p →+ QuotFrac m.p := d₀.toLinearMap.toAddMonoidHom
      rw [map_zsmul, show d₀ (n • e.symm x) = hadd (n • e.symm x) from rfl,
        hadd.map_zsmul, map_zsmul]; rfl
    map_one_eq_zero' := by dsimp; rw [map_one, d₀.map_one_eq_zero, map_zero]
    leibniz' := fun x y => by
      dsimp; rw [map_mul, d₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        e.apply_symm_apply, e.apply_symm_apply] }

private lemma pvClosureDeriv_apply_ringEquiv (x : QuotFrac (maxPartialClosure D_F).p) :
    pvClosureDeriv D_F (pvClosureRingEquiv D_F x) =
      pvClosureRingEquiv D_F (quotFracDeriv (opSubalgDeriv D_F (maxPartialClosure D_F).J)
        (maxPartialClosure D_F).p (maxPartialClosure D_F).isDiff x) := by
  dsimp [pvClosureDeriv]; rw [(pvClosureRingEquiv D_F).symm_apply_apply]

/-- `(PVClosure D_F, pvClosureDeriv D_F)` is a differential field extension of `(F, D_F)`. -/
theorem isDiffExtension_pvClosure : IsDiffExtension D_F (pvClosureDeriv D_F) := fun f => by
  let m := maxPartialClosure D_F
  rw [algebraMap_pvClosure, algebraMap_pvClosure, pvClosureDeriv_apply_ringEquiv,
    isDiffExtension_quotFracDeriv (opSubalgDeriv_algebraMap D_F m.J) m.p m.isDiff f]

/-- `PVClosure D_F` introduces no new constants over `(F, D_F)`. -/
theorem hasNoNewConstants_pvClosure :
    Derivation.HasNoNewConstants D_F (pvClosureDeriv D_F) := fun c hc => by
  let m := maxPartialClosure D_F; let d₀ := quotFracDeriv (opSubalgDeriv D_F m.J) m.p m.isDiff
  let e := pvClosureRingEquiv D_F
  have hc₀ : e.symm c ∈ d₀.constantSubring := Derivation.mem_constantSubring_iff.mpr <|
    e.injective (by rw [map_zero, ← pvClosureDeriv_apply_ringEquiv, e.apply_symm_apply]
                    exact Derivation.mem_constantSubring_iff.mp hc)
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := hasNoNewConstants_quotFracDeriv m.p m.isDiff m.noNewConst _ hc₀
  exact ⟨c₀, hc₀_mem, by rw [algebraMap_pvClosure, hc₀_eq, e.apply_symm_apply]⟩

/-- The constant subfield of `PVClosure D_F` is algebraically closed. -/
theorem isAlgClosed_constantSubfield_pvClosure :
    IsAlgClosed (pvClosureDeriv D_F).constantSubfield :=
  isAlgClosed_constantSubfield_of_hasNoNewConstants
    (isDiffExtension_pvClosure D_F) (hasNoNewConstants_pvClosure D_F)

private noncomputable def pvClosureMap :
    opSubalg F (maxPartialClosure D_F).J →ₐ[F] PVClosure D_F where
  toRingHom := (pvClosureRingEquiv D_F).toRingHom.comp
    (quotFracMap (F := F) (maxPartialClosure D_F).p).toRingHom
  commutes' f := by
    change pvClosureRingEquiv D_F (quotFracMap (F := F) _ (algebraMap F _ f)) = _
    rw [(quotFracMap (F := F) _).commutes, algebraMap_pvClosure]

private lemma pvClosureDeriv_pvClosureMap (x : opSubalg F (maxPartialClosure D_F).J) :
    pvClosureDeriv D_F (pvClosureMap D_F x) =
      pvClosureMap D_F (opSubalgDeriv D_F (maxPartialClosure D_F).J x) := by
  change pvClosureDeriv D_F (pvClosureRingEquiv D_F (quotFracMap (F := F) _ x)) =
    pvClosureRingEquiv D_F (quotFracMap (F := F) _ _)
  rw [pvClosureDeriv_apply_ringEquiv, quotFracDeriv_quotFracMap]

private lemma surj_pvClosureMap (z : PVClosure D_F) :
    ∃ a b : opSubalg F (maxPartialClosure D_F).J,
      pvClosureMap D_F b ≠ 0 ∧ z = pvClosureMap D_F a / pvClosureMap D_F b := by
  let m := maxPartialClosure D_F; let e := pvClosureRingEquiv D_F
  obtain ⟨a, b, hb, hdiv⟩ := surj_quotFrac (F := F) m.p (e.symm z)
  refine ⟨a, b, fun h0 => hb <| (quotFracMap_eq_zero_iff (F := F) m.p b).mp
    (e.injective (by simpa [pvClosureMap] using h0)), ?_⟩
  have h1 := congrArg e hdiv; rwa [e.apply_symm_apply, map_div₀] at h1

private noncomputable def pvClosureGenEntry (α : OpIdx F) (i j : Fin (α.1 + 1)) :
    PVClosure D_F :=
  let hα : α ∈ (maxPartialClosure D_F).J := maxPartialClosure_J_eq_univ D_F ▸ Set.mem_univ α
  pvClosureMap D_F ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
    (MvPolynomial.X ⟨α, (i, j)⟩), X_mem_opSubalg hα⟩

private lemma pvClosureDeriv_genEntry (α : OpIdx F) (i j : Fin (α.1 + 1)) :
    pvClosureDeriv D_F (pvClosureGenEntry D_F α i j) =
      ∑ k : Fin (α.1 + 1), algebraMap F (PVClosure D_F) (opCompanion α i k) *
        pvClosureGenEntry D_F α k j := by
  let hα : α ∈ (maxPartialClosure D_F).J := maxPartialClosure_J_eq_univ D_F ▸ Set.mem_univ α
  have hsub : opSubalgDeriv D_F (maxPartialClosure D_F).J
      ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (MvPolynomial.X ⟨α, (i, j)⟩),
        X_mem_opSubalg hα⟩ =
      ∑ k : Fin (α.1 + 1), algebraMap F (opSubalg F (maxPartialClosure D_F).J)
        (opCompanion α i k) * ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
          (MvPolynomial.X ⟨α, (k, j)⟩), X_mem_opSubalg hα⟩ := by
    apply Subtype.ext
    change opUnivDeriv D_F (algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F)
      (MvPolynomial.X ⟨α, (i, j)⟩)) =
      (opSubalg F (maxPartialClosure D_F).J).val (∑ k : Fin (α.1 + 1), _)
    rw [opUnivDeriv_algebraMap_poly, opPolyDeriv_X, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (MvPolynomial (OpVar F) F) (OpUnivAlg F)]; rfl
  rw [pvClosureGenEntry, pvClosureDeriv_pvClosureMap, hsub, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, AlgHom.commutes]; rfl

private lemma pvClosureGenEntry_eq_iterate (α : OpIdx F) (j : Fin (α.1 + 1)) :
    ∀ (r : ℕ) (hr : r < α.1 + 1), pvClosureGenEntry D_F α ⟨r, hr⟩ j =
      (pvClosureDeriv D_F : PVClosure D_F → PVClosure D_F)^[r] (pvClosureGenEntry D_F α 0 j)
  | 0, _ => rfl
  | r + 1, hr => by
    have hr' : r < α.1 + 1 := Nat.lt_of_succ_lt hr
    rw [Function.iterate_succ_apply', ← pvClosureGenEntry_eq_iterate α j r hr',
      pvClosureDeriv_genEntry]
    simp_rw [show ∀ k : Fin (α.1 + 1), opCompanion α ⟨r, hr'⟩ k =
      if k.val = r + 1 then 1 else 0 from fun k => Derivation.diffCompanion_apply_of_lt (-α.2) k hr]
    rw [Finset.sum_eq_single ⟨r + 1, hr⟩
      (fun k _ hk => by simp [show k.val ≠ r + 1 from fun h => hk (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ (⟨r + 1, hr⟩ : Fin (α.1 + 1))) h)]
    simp

private lemma pvClosureGenEntry_zero_mem_solutionSpace (α : OpIdx F) (j : Fin (α.1 + 1)) :
    pvClosureGenEntry D_F α 0 j ∈ solutionSpace (pvClosureDeriv D_F) α.2 := by
  have hlast := pvClosureGenEntry_eq_iterate D_F α j α.1 (Nat.lt_succ_self α.1)
  rw [mem_solutionSpace_iff, monicLinearDiffOp_apply, Function.iterate_succ_apply', ← hlast,
    pvClosureDeriv_genEntry]
  have hsum : ∑ k : Fin (α.1 + 1),
      algebraMap F (PVClosure D_F) (opCompanion α ⟨α.1, Nat.lt_succ_self α.1⟩ k) *
        pvClosureGenEntry D_F α k j =
      -(∑ k : Fin (α.1 + 1), algebraMap F (PVClosure D_F) (α.2 k) *
        (pvClosureDeriv D_F : PVClosure D_F → PVClosure D_F)^[k.val]
          (pvClosureGenEntry D_F α 0 j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [opCompanion]
    rw [Derivation.diffCompanion_apply_of_not_lt (-α.2) k (by simp), Pi.neg_apply, map_neg,
      neg_mul, ← pvClosureGenEntry_eq_iterate D_F α j k.val k.isLt]
  rw [hsum, neg_add_cancel]

private lemma isUnit_det_pvClosureGenEntry (α : OpIdx F) :
    IsUnit (Matrix.of fun i j : Fin (α.1 + 1) => pvClosureGenEntry D_F α i j).det := by
  let hα : α ∈ (maxPartialClosure D_F).J := maxPartialClosure_J_eq_univ D_F ▸ Set.mem_univ α
  let det_α : opSubalg F (maxPartialClosure D_F).J :=
    ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F α).det,
      (det_and_deriv_mem_opSubalg D_F hα).1⟩
  let inv_α : opSubalg F (maxPartialClosure D_F).J := ⟨opDetInv F α, opDetInv_mem_opSubalg hα⟩
  have hdet_eq :
      (Matrix.of fun i j : Fin (α.1 + 1) => pvClosureGenEntry D_F α i j).det =
        pvClosureMap D_F det_α := by
    dsimp only [det_α]; rw [opGenMat_det_eq_sum_opSubalg D_F hα, Matrix.det_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]; rfl
  rw [hdet_eq]
  exact IsUnit.of_mul_eq_one (pvClosureMap D_F inv_α)
    (by rw [← map_mul, show det_α * inv_α = 1 from Subtype.ext (det_mul_opDetInv F α), map_one])

/-- Every monic homogeneous linear differential equation over `F` has a full solution set in
`PVClosure D_F`. -/
theorem hasFullSolutionSet_pvClosure :
    ∀ {n : ℕ} (a : Fin n → F), HasFullSolutionSet (pvClosureDeriv D_F) a := by
  intro n a
  cases n with
  | zero =>
    rw [hasFullSolutionSet_iff, solutionSpace_zero_eq_bot (pvClosureDeriv D_F) a, finrank_bot]
  | succ k =>
    let α : OpIdx F := ⟨k, a⟩; let D := pvClosureDeriv D_F
    let v : Fin (k + 1) → solutionSpace D a :=
      fun j => ⟨pvClosureGenEntry D_F α 0 j, pvClosureGenEntry_zero_mem_solutionSpace D_F α j⟩
    have hv_li : LinearIndependent D.constantSubfield v := by
      rw [linearIndependent_iff']; intro s g hsum j hj
      have hiter : ∀ r : ℕ, ∑ i ∈ s, (g i : PVClosure D_F) *
          (D : PVClosure D_F → PVClosure D_F)^[r] (pvClosureGenEntry D_F α 0 i) = 0 := by
        intro r; induction r with
        | zero =>
          simpa [v, show ∀ (c : D.constantSubfield) (x : PVClosure D_F),
            c • x = (c : PVClosure D_F) * x from fun _ _ => rfl] using congrArg Subtype.val hsum
        | succ r ih =>
          have hd := congrArg D ih; rw [map_zero, map_sum] at hd
          refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hd
          rw [D.leibniz, smul_eq_mul, smul_eq_mul, Derivation.mem_constantSubfield_iff.mp (g i).2,
            mul_zero, add_zero, Function.iterate_succ_apply']
      let Z : Matrix (Fin (k + 1)) (Fin (k + 1)) (PVClosure D_F) :=
        Matrix.of fun r i => pvClosureGenEntry D_F α r i
      let w : Fin (k + 1) → PVClosure D_F := fun i => if i ∈ s then (g i : PVClosure D_F) else 0
      have hZw : Z *ᵥ w = 0 := by
        ext r; simp only [Matrix.mulVec, dotProduct, Z, Matrix.of_apply, Pi.zero_apply]
        have hterm : ∀ i : Fin (k + 1), pvClosureGenEntry D_F α r i * w i = if i ∈ s then
            (g i : PVClosure D_F) * (D : PVClosure D_F → PVClosure D_F)^[r.val]
              (pvClosureGenEntry D_F α 0 i) else 0 := fun i => by
          by_cases hi : i ∈ s
          · simp only [w, hi, ↓reduceIte, mul_comm]
            rw [← pvClosureGenEntry_eq_iterate D_F α i r.val r.isLt]
          · simp [w, hi]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]; exact hiter r.val
      have hw : w = 0 := by
        rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul Z (isUnit_det_pvClosureGenEntry D_F α),
          ← Matrix.mulVec_mulVec, hZw, Matrix.mulVec_zero]
      exact Subtype.ext (by simpa [w, hj] using congrFun hw j)
    have := finiteDimensional_solutionSpace D a
    exact le_antisymm (finrank_solutionSpace_le D a) (by simpa using hv_li.fintype_card_le_finrank)

/-- Canonical Picard--Vessiot intermediate subfield of `PVClosure D_F` generated over `F` by the
solutions of the monic linear differential equation with coefficients `a : Fin n → F`. -/
noncomputable def pvSubfieldFor_pvClosure {n : ℕ} (a : Fin n → F) :
    IntermediateField F (PVClosure D_F) :=
  diffAdjoin F (pvClosureDeriv D_F) (solutionSpace (pvClosureDeriv D_F) a : Set (PVClosure D_F))

/-- Definitional formula for `pvSubfieldFor_pvClosure`. -/
theorem pvSubfieldFor_pvClosure_def {n : ℕ} (a : Fin n → F) :
    pvSubfieldFor_pvClosure D_F a =
      diffAdjoin F (pvClosureDeriv D_F)
        (solutionSpace (pvClosureDeriv D_F) a : Set (PVClosure D_F)) := by rfl

/-- `pvSubfieldFor_pvClosure D_F a` is a differential intermediate field of `PVClosure D_F`. -/
theorem isDifferentialIntermediateField_pvSubfieldFor_pvClosure {n : ℕ} (a : Fin n → F) :
    (pvSubfieldFor_pvClosure D_F a).IsDifferentialIntermediateField (pvClosureDeriv D_F) := by
  rw [pvSubfieldFor_pvClosure_def]
  exact isDifferentialIntermediateField_diffAdjoin (isDiffExtension_pvClosure D_F) _

/-- `pvSubfieldFor_pvClosure D_F a` is a Picard--Vessiot extension of `(F, D_F)` for `a`. -/
theorem isPicardVessiotExtFor_pvSubfieldFor_pvClosure {n : ℕ} (a : Fin n → F) :
    IsPicardVessiotExtFor D_F
      (isDifferentialIntermediateField_pvSubfieldFor_pvClosure D_F a).restrictDerivation a :=
  isPicardVessiotExtFor_diffAdjoin_solutionSpace (isDiffExtension_pvClosure D_F)
    (hasNoNewConstants_pvClosure D_F) a (hasFullSolutionSet_pvClosure D_F a)

/-- `pvSubfieldFor_pvClosure D_F a` is a Picard--Vessiot subfield of `PVClosure D_F` over
`(F, D_F)`. -/
theorem isPicardVessiotSubfield_pvSubfieldFor_pvClosure {n : ℕ} (a : Fin n → F) :
    IsPicardVessiotSubfield D_F (pvClosureDeriv D_F) (pvSubfieldFor_pvClosure D_F a) :=
  isPicardVessiotSubfield_of_isPicardVessiotExtFor (isDiffExtension_pvClosure D_F)
    (isDifferentialIntermediateField_pvSubfieldFor_pvClosure D_F a)
    (isPicardVessiotExtFor_pvSubfieldFor_pvClosure D_F a)

private lemma pvClosureMap_mem_of_gen (U : IntermediateField F (PVClosure D_F))
    (hgen : ∀ (α : OpIdx F) (i j : Fin (α.1 + 1)), pvClosureGenEntry D_F α i j ∈ U)
    (x : opSubalg F (maxPartialClosure D_F).J) : pvClosureMap D_F x ∈ U := by
  let J := (maxPartialClosure D_F).J
  let B : Subalgebra F (OpUnivAlg F) :=
    { carrier := {u | ∃ hu : u ∈ opSubalg F J, pvClosureMap D_F ⟨u, hu⟩ ∈ U}
      zero_mem' := ⟨(opSubalg F J).zero_mem, by
        rw [show (⟨0, (opSubalg F J).zero_mem⟩ : opSubalg F J) = 0 from rfl, map_zero]
        exact U.zero_mem⟩
      one_mem' := ⟨(opSubalg F J).one_mem, by
        rw [show (⟨1, (opSubalg F J).one_mem⟩ : opSubalg F J) = 1 from rfl, map_one]
        exact U.one_mem⟩
      add_mem' := fun {a b} ⟨ha, haU⟩ ⟨hb, hbU⟩ => ⟨(opSubalg F J).add_mem ha hb, by
        rw [show (⟨a + b, (opSubalg F J).add_mem ha hb⟩ : opSubalg F J) = ⟨a, ha⟩ + ⟨b, hb⟩ from
          rfl, map_add]
        exact U.add_mem haU hbU⟩
      mul_mem' := fun {a b} ⟨ha, haU⟩ ⟨hb, hbU⟩ => ⟨(opSubalg F J).mul_mem ha hb, by
        rw [show (⟨a * b, (opSubalg F J).mul_mem ha hb⟩ : opSubalg F J) = ⟨a, ha⟩ * ⟨b, hb⟩ from
          rfl, map_mul]
        exact U.mul_mem haU hbU⟩
      algebraMap_mem' := fun f => ⟨(opSubalg F J).algebraMap_mem f, by
        rw [show (⟨algebraMap F _ f, (opSubalg F J).algebraMap_mem f⟩ : opSubalg F J) =
          algebraMap F (opSubalg F J) f from rfl, AlgHom.commutes]
        exact U.algebraMap_mem f⟩ }
  have hle : opSubalg F J ≤ B := by
    rw [opSubalg, Algebra.adjoin_le_iff]
    rintro _ (⟨⟨α, i, j⟩, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · exact ⟨X_mem_opSubalg hα, hgen α i j⟩
    · refine ⟨opDetInv_mem_opSubalg hα, ?_⟩
      let det_α : opSubalg F J :=
        ⟨algebraMap (MvPolynomial (OpVar F) F) (OpUnivAlg F) (opGenMat F α).det,
          (det_and_deriv_mem_opSubalg D_F hα).1⟩
      let inv_α : opSubalg F J := ⟨opDetInv F α, opDetInv_mem_opSubalg hα⟩
      have hdet_U : pvClosureMap D_F det_α ∈ U := by
        dsimp only [det_α]; rw [opGenMat_det_eq_sum_opSubalg D_F hα, map_sum]
        refine U.sum_mem fun σ _ => ?_
        rw [Units.smul_def, map_zsmul, map_prod]
        exact U.zsmul_mem (U.prod_mem fun i _ => hgen α (σ i) i) _
      have hmul : pvClosureMap D_F det_α * pvClosureMap D_F inv_α = 1 := by
        rw [← map_mul, show det_α * inv_α = 1 from Subtype.ext (det_mul_opDetInv F α), map_one]
      rw [eq_inv_of_mul_eq_one_right hmul]; exact U.inv_mem hdet_U
  obtain ⟨_, hxU⟩ := hle x.2
  exact hxU

/-- `PVClosure D_F` is the compositum of all canonical Picard--Vessiot subfields
`pvSubfieldFor_pvClosure D_F a`. -/
theorem iSup_pvSubfieldFor_pvClosure_eq_top :
    ⨆ p : (Σ n : ℕ, Fin n → F), pvSubfieldFor_pvClosure D_F p.2 = ⊤ := by
  let U : IntermediateField F (PVClosure D_F) :=
    ⨆ p : (Σ n : ℕ, Fin n → F), pvSubfieldFor_pvClosure D_F p.2
  have hgen : ∀ (α : OpIdx F) (i j : Fin (α.1 + 1)), pvClosureGenEntry D_F α i j ∈ U :=
    fun α i j => (le_iSup (fun p : Σ n : ℕ, Fin n → F => pvSubfieldFor_pvClosure D_F p.2)
      ⟨α.1 + 1, α.2⟩) <| by
        rw [pvSubfieldFor_pvClosure_def, pvClosureGenEntry_eq_iterate D_F α j i.val i.isLt]
        exact iterate_mem_diffAdjoin (pvClosureDeriv D_F)
          (pvClosureGenEntry_zero_mem_solutionSpace D_F α j) i.val
  rw [eq_top_iff]; intro z _
  obtain ⟨a, b, -, rfl⟩ := surj_pvClosureMap D_F z
  exact U.div_mem (pvClosureMap_mem_of_gen D_F U hgen a) (pvClosureMap_mem_of_gen D_F U hgen b)

/-- `PVClosure D_F` is differentially generated over `F` by all solutions of monic homogeneous
linear differential equations over `F`. -/
theorem diffAdjoin_solutions_pvClosure_eq_top :
    diffAdjoin F (pvClosureDeriv D_F)
      {y : PVClosure D_F | ∃ (n : ℕ) (a : Fin n → F),
        y ∈ solutionSpace (pvClosureDeriv D_F) a} = ⊤ :=
  eq_top_iff.mpr <| (iSup_pvSubfieldFor_pvClosure_eq_top D_F).symm ▸ iSup_le fun p => by
    rw [pvSubfieldFor_pvClosure_def]
    exact diffAdjoin_mono (pvClosureDeriv D_F) fun y hy => ⟨p.1, p.2, hy⟩

/-- Every finite subset of `PVClosure D_F` is contained in a Picard--Vessiot subfield over
`(F, D_F)`. -/
theorem exists_isPicardVessiotSubfield_finset_pvClosure :
    ∀ S : Finset (PVClosure D_F), ∃ M : IntermediateField F (PVClosure D_F),
      IsPicardVessiotSubfield D_F (pvClosureDeriv D_F) M ∧
        (S : Set (PVClosure D_F)) ⊆ (M : Set (PVClosure D_F)) := by
  classical
  let M_of : (Σ n : ℕ, Fin n → F) → IntermediateField F (PVClosure D_F) :=
    fun p => pvSubfieldFor_pvClosure D_F p.2
  have hsup_PV : ∀ T : Finset (Σ n : ℕ, Fin n → F),
      IsPicardVessiotSubfield D_F (pvClosureDeriv D_F) (T.sup M_of) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨isDiffExtension_pvClosure D_F, IsPVSubfieldStep.refl
        (IntermediateField.isDifferentialIntermediateField_bot (isDiffExtension_pvClosure D_F))⟩
    | insert a t _ ih =>
      rw [Finset.sup_insert]
      exact ⟨isDiffExtension_pvClosure D_F, isPVStep_sup (isDiffExtension_pvClosure D_F)
        (hasNoNewConstants_pvClosure D_F)
        (isPicardVessiotSubfield_pvSubfieldFor_pvClosure D_F a.2).2 ih.2⟩
  have hdir : Directed (· ≤ ·) (fun T : Finset (Σ n : ℕ, Fin n → F) => T.sup M_of) :=
    fun T₁ T₂ => ⟨T₁ ∪ T₂, Finset.sup_mono Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
  have hiSup_top : (⨆ T : Finset (Σ n : ℕ, Fin n → F), T.sup M_of) = ⊤ := eq_top_iff.mpr <|
    (iSup_pvSubfieldFor_pvClosure_eq_top D_F).symm ▸
      iSup_le fun p => (Finset.le_sup (Finset.mem_singleton_self p)).trans
        (le_iSup (fun T : Finset _ => T.sup M_of) {p})
  have huniv : (⋃ T : Finset (Σ n : ℕ, Fin n → F),
      ((T.sup M_of : IntermediateField F (PVClosure D_F)) : Set (PVClosure D_F))) = Set.univ := by
    rw [← IntermediateField.coe_iSup_of_directed hdir, hiSup_top, IntermediateField.coe_top]
  intro S
  have hex : ∃ T : Finset (Σ n : ℕ, Fin n → F),
      (S : Set (PVClosure D_F)) ⊆
        ((T.sup M_of : IntermediateField F (PVClosure D_F)) : Set (PVClosure D_F)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | insert x t _ ih =>
      obtain ⟨Tt, ht⟩ := ih
      obtain ⟨Tx, hx⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x)
      refine ⟨Tx ∪ Tt, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyt
      · exact (Finset.sup_mono Finset.subset_union_left :
          (Tx.sup M_of : IntermediateField F (PVClosure D_F)) ≤ (Tx ∪ Tt).sup M_of) hx
      · exact (Finset.sup_mono Finset.subset_union_right :
          (Tt.sup M_of : IntermediateField F (PVClosure D_F)) ≤ (Tx ∪ Tt).sup M_of) (ht hyt)
  obtain ⟨T, hST⟩ := hex
  exact ⟨T.sup M_of, hsup_PV T, hST⟩

/-- The single-step Picard--Vessiot closure `PVClosure D_F` is a locally iterated
Picard--Vessiot extension of `(F, D_F)`. -/
theorem isLIPV_pvClosure : IsLIPV D_F (pvClosureDeriv D_F) := by
  refine ⟨isDiffExtension_pvClosure D_F, fun S => ?_⟩
  obtain ⟨M, hM, hSM⟩ := exists_isPicardVessiotSubfield_finset_pvClosure D_F S
  exact ⟨M, isIPVSubfield_of_isPVSubfieldStep (isDiffExtension_pvClosure D_F)
    (isIPVSubfield_bot (isDiffExtension_pvClosure D_F)) hM.2, hSM⟩

end

end PVClosureConstruction

end Papers.arxiv_2203_00705
