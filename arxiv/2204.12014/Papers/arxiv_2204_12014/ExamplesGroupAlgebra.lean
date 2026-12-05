module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.MainTheorems
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table

import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Trichotomy
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RepresentationTheory.Irreducible

/-!
# Examples: Real Group Algebras

This module formalizes Section 5.2 (Group algebras, Proposition 5.4 / `\label{eq-kappagroupring}`)
of Chase Bender and Debraj Chakrabarti, *Polarization identities* (`arXiv:2204.12014`):

- The real group `$*$-algebra` `RealGroupAlg G` wrapping `MonoidAlgebra ℝ G` with the inversion
  involution `(\sum a_g g)^* = \sum a_g g^{-1}`, its polarizability (`isPolarizable_realGroupAlg`),
  and its polarizing signed group subgroup `{±g | g ∈ G}` (`isPolarizing_signedGroupSubgroup`).
- Remark (lines 1500–1501): quaternionic representations (`s(χ) = -1`) have degree at least `2`
  (`two_le_characterDegree_of_frobeniusSchurIndicator_eq_neg_one`), so `deg χ + s(χ) ≥ 1`
  (`one_le_characterDegree_add_frobeniusSchurIndicator`), and the coefficients of
  `\ref{eq-kappagroupring}` are real-valued (`im_groupAlgPolarizationCoeff_eq_zero`).
- Square-root count expansion `\label{eq-r2}` (`squareRootCount_eq_sum_frobeniusSchurIndicator`),
  second-moment idempotent expansion `\label{eq-epschi}`
  (`algebraSecondMoment_realGroupAlg_complex`), and **Proposition 5.4**
  (`polarizationConst_realGroupAlg_complex`, `polarizationConst_realGroupAlg`).

## Main declarations

* `Papers.arxiv_2204_12014.RealGroupAlg`,
  `Papers.arxiv_2204_12014.isPolarizable_realGroupAlg`,
  `Papers.arxiv_2204_12014.isPolarizing_signedGroupSubgroup`
* `Papers.arxiv_2204_12014.two_le_characterDegree_of_frobeniusSchurIndicator_eq_neg_one`,
  `Papers.arxiv_2204_12014.one_le_characterDegree_add_frobeniusSchurIndicator`,
  `Papers.arxiv_2204_12014.im_groupAlgPolarizationCoeff_eq_zero`,
  `Papers.arxiv_2204_12014.polarizationConst_realGroupAlg`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Subsection 5.2, Proposition 5.4 (`\label{eq-kappagroupring}`, lines 1474–1537).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology

namespace Papers.arxiv_2204_12014

/-! ### Section 5.2: Real group `$*$-algebras` (`\mathbb{R}[G]`) -/

section GroupAlgebras

/-- The real group `$*$-algebra` `\mathbb{R}[G]` of a group `G`, wrapping `MonoidAlgebra ℝ G`
with the canonical involution `(\sum a_g g)^* = \sum a_g g^{-1}` and the `ℝ`-module topology. -/
@[ext]
structure RealGroupAlg (G : Type*) [Group G] where
  /-- Construct an element of `RealGroupAlg G` from `MonoidAlgebra ℝ G`. -/
  ofMonoidAlgebra ::
  /-- The underlying element of `MonoidAlgebra ℝ G`. -/
  val : MonoidAlgebra ℝ G

namespace RealGroupAlg

section AlgebraicStructure

variable {G : Type*} [Group G]

noncomputable instance instZero : Zero (RealGroupAlg G) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (RealGroupAlg G) := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add (RealGroupAlg G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
noncomputable instance instNeg : Neg (RealGroupAlg G) := ⟨fun x ↦ ⟨-x.val⟩⟩
noncomputable instance instSub : Sub (RealGroupAlg G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
noncomputable instance instMul : Mul (RealGroupAlg G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
noncomputable instance instSMulNat : SMul ℕ (RealGroupAlg G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
noncomputable instance instSMulInt : SMul ℤ (RealGroupAlg G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
noncomputable instance instPowNat : Pow (RealGroupAlg G) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
noncomputable instance instNatCast : NatCast (RealGroupAlg G) := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance instIntCast : IntCast (RealGroupAlg G) := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance instSMulReal : SMul ℝ (RealGroupAlg G) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem val_ofMonoidAlgebra (x : MonoidAlgebra ℝ G) : (ofMonoidAlgebra x).val = x := rfl
@[simp] theorem val_zero : (0 : RealGroupAlg G).val = 0 := rfl
@[simp] theorem val_one : (1 : RealGroupAlg G).val = 1 := rfl
@[simp] theorem val_add (x y : RealGroupAlg G) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : RealGroupAlg G) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : RealGroupAlg G) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : RealGroupAlg G) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul (r : ℝ) (x : RealGroupAlg G) : (r • x).val = r • x.val := rfl
@[simp] theorem val_pow (x : RealGroupAlg G) (n : ℕ) : (x ^ n).val = x.val ^ n := rfl

noncomputable instance instRing : Ring (RealGroupAlg G) where
  add_assoc a b c := RealGroupAlg.ext (add_assoc a.val b.val c.val)
  zero_add a := RealGroupAlg.ext (zero_add a.val)
  add_zero a := RealGroupAlg.ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := RealGroupAlg.ext (zero_nsmul a.val)
  nsmul_succ n a := RealGroupAlg.ext (succ_nsmul a.val n)
  zsmul := (· • ·)
  zsmul_zero' a := RealGroupAlg.ext (zero_zsmul a.val)
  zsmul_succ' n a := RealGroupAlg.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := RealGroupAlg.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := RealGroupAlg.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := RealGroupAlg.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := RealGroupAlg.ext (add_comm a.val b.val)
  left_distrib a b c := RealGroupAlg.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := RealGroupAlg.ext (right_distrib a.val b.val c.val)
  zero_mul a := RealGroupAlg.ext (zero_mul a.val)
  mul_zero a := RealGroupAlg.ext (mul_zero a.val)
  mul_assoc a b c := RealGroupAlg.ext (mul_assoc a.val b.val c.val)
  one_mul a := RealGroupAlg.ext (one_mul a.val)
  mul_one a := RealGroupAlg.ext (mul_one a.val)
  npow n a := a ^ n
  npow_zero a := RealGroupAlg.ext (pow_zero a.val)
  npow_succ n a := RealGroupAlg.ext (pow_succ a.val n)
  natCast_zero := RealGroupAlg.ext Nat.cast_zero
  natCast_succ n := RealGroupAlg.ext (Nat.cast_succ n)
  intCast_ofNat n := RealGroupAlg.ext (Int.cast_natCast n)
  intCast_negSucc n := RealGroupAlg.ext (Int.cast_negSucc n)

noncomputable instance instModuleReal : Module ℝ (RealGroupAlg G) where
  one_smul a := RealGroupAlg.ext (one_smul ℝ a.val)
  mul_smul r s a := RealGroupAlg.ext (mul_smul r s a.val)
  smul_zero r := RealGroupAlg.ext (smul_zero r)
  smul_add r a b := RealGroupAlg.ext (smul_add r a.val b.val)
  add_smul r s a := RealGroupAlg.ext (add_smul r s a.val)
  zero_smul a := RealGroupAlg.ext (zero_smul ℝ a.val)

noncomputable instance instAlgebraReal : Algebra ℝ (RealGroupAlg G) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ (MonoidAlgebra ℝ G) r⟩
      map_one' := RealGroupAlg.ext (map_one _)
      map_mul' := fun r s ↦ RealGroupAlg.ext (map_mul _ r s)
      map_zero' := RealGroupAlg.ext (map_zero _)
      map_add' := fun r s ↦ RealGroupAlg.ext (map_add _ r s) }
  commutes' r a := RealGroupAlg.ext (Algebra.commutes r a.val)
  smul_def' r a := RealGroupAlg.ext (Algebra.smul_def r a.val)

end AlgebraicStructure

/-- Canonical `ℝ`-algebra isomorphism between `RealGroupAlg G` and `MonoidAlgebra ℝ G`. -/
noncomputable def toMonoidAlgebraEquiv (G : Type*) [Group G] :
    RealGroupAlg G ≃ₐ[ℝ] MonoidAlgebra ℝ G where
  toFun := val
  invFun := ofMonoidAlgebra
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section StarAndBasis

variable {G : Type*} [Group G]

@[simp]
theorem toMonoidAlgebraEquiv_apply (x : RealGroupAlg G) :
    toMonoidAlgebraEquiv G x = x.val := by
  rw [toMonoidAlgebraEquiv]
  rfl

@[simp]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → RealGroupAlg G) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  simpa only [toMonoidAlgebraEquiv_apply] using map_sum (toMonoidAlgebraEquiv G) f s

private lemma mapDomain_inv_mul (x y : MonoidAlgebra ℝ G) :
    MonoidAlgebra.mapDomain (·⁻¹) (x * y) =
      MonoidAlgebra.mapDomain (·⁻¹) y * MonoidAlgebra.mapDomain (·⁻¹) x := by
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp [MonoidAlgebra.mapDomain_zero]
  · intro a b ha hb
    rw [add_mul, MonoidAlgebra.mapDomain_add, ha, hb, MonoidAlgebra.mapDomain_add, mul_add]
  · intro g r
    refine MonoidAlgebra.induction_linear y ?_ ?_ ?_
    · simp [MonoidAlgebra.mapDomain_zero]
    · intro c d hc hd
      rw [mul_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hc, hd, add_mul]
    · intro h s
      simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single, mul_inv_rev,
        mul_comm r s]

noncomputable instance instStarRing : StarRing (RealGroupAlg G) where
  star x := ⟨MonoidAlgebra.mapDomain (·⁻¹) x.val⟩
  star_involutive x := by
    apply RealGroupAlg.ext
    change MonoidAlgebra.mapDomain (·⁻¹) (MonoidAlgebra.mapDomain (·⁻¹) x.val) = x.val
    refine MonoidAlgebra.induction_linear x.val ?_ ?_ ?_
    · simp [MonoidAlgebra.mapDomain_zero]
    · intro a b ha hb
      rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb]
    · intro g r
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, inv_inv]
  star_mul x y := by
    exact RealGroupAlg.ext (mapDomain_inv_mul x.val y.val)
  star_add x y := RealGroupAlg.ext (MonoidAlgebra.mapDomain_add _ x.val y.val)

instance instStarModuleReal : StarModule ℝ (RealGroupAlg G) where
  star_smul r x := by
    apply RealGroupAlg.ext
    rw [star_trivial r]
    change MonoidAlgebra.mapDomain (·⁻¹) (r • x.val) = r • MonoidAlgebra.mapDomain (·⁻¹) x.val
    exact MonoidAlgebra.mapDomain_smul _ r _

noncomputable instance instTopologicalSpace : TopologicalSpace (RealGroupAlg G) :=
  moduleTopology ℝ (RealGroupAlg G)

instance instIsModuleTopology : IsModuleTopology ℝ (RealGroupAlg G) :=
  ⟨rfl⟩

noncomputable instance instFiniteDimensional [Finite G] :
    FiniteDimensional ℝ (RealGroupAlg G) := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  let e : RealGroupAlg G ≃ₗ[ℝ] (G → ℝ) :=
    ((toMonoidAlgebraEquiv G).toLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv ℝ)).trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ G)
  exact Module.Finite.equiv e.symm

/-- Single-term element `a · g` in `RealGroupAlg G`. -/
noncomputable def single (g : G) (a : ℝ) : RealGroupAlg G :=
  ⟨MonoidAlgebra.single g a⟩

/-- Canonical group basis element `1 · g` in `RealGroupAlg G`. -/
noncomputable def ofGroup (g : G) : RealGroupAlg G :=
  single g 1

@[simp]
theorem val_single (g : G) (a : ℝ) : (single g a).val = MonoidAlgebra.single g a := by
  rw [single]

@[simp]
theorem val_ofGroup (g : G) : (ofGroup g).val = MonoidAlgebra.single g 1 := by
  rw [ofGroup, single]

theorem single_eq_smul_ofGroup (g : G) (a : ℝ) : single g a = a • ofGroup g := by
  apply RealGroupAlg.ext
  simp [val_single, val_ofGroup, MonoidAlgebra.smul_single]

@[simp]
theorem ofGroup_one : ofGroup (1 : G) = 1 := by
  apply RealGroupAlg.ext
  rw [val_ofGroup, val_one, MonoidAlgebra.one_def]

@[simp]
theorem ofGroup_mul (g h : G) : ofGroup (g * h) = ofGroup g * ofGroup h := by
  apply RealGroupAlg.ext
  rw [val_ofGroup, val_mul, val_ofGroup, val_ofGroup, MonoidAlgebra.single_mul_single, one_mul]

@[simp]
theorem star_single (g : G) (a : ℝ) : star (single g a) = single g⁻¹ a := by
  apply RealGroupAlg.ext
  change MonoidAlgebra.mapDomain (·⁻¹) (single g a).val = (single g⁻¹ a).val
  rw [val_single, val_single, MonoidAlgebra.mapDomain_single]

@[simp]
theorem star_ofGroup (g : G) : star (ofGroup g) = ofGroup g⁻¹ :=
  star_single g 1

theorem ofGroup_injective : Function.Injective (ofGroup (G := G)) := by
  intro g h hgh
  have hval : MonoidAlgebra.single g (1 : ℝ) = MonoidAlgebra.single h (1 : ℝ) := by
    simpa only [val_ofGroup] using congrArg val hgh
  exact (MonoidAlgebra.single_left_inj (one_ne_zero (α := ℝ))).mp hval

end StarAndBasis

/-- Complexification `ℝ[G] →ₐ[ℝ] ℂ[G]` sending `a · g` to `(a : ℂ) · g`. -/
noncomputable def toComplexAlgHom (G : Type*) [Group G] :
    RealGroupAlg G →ₐ[ℝ] MonoidAlgebra ℂ G :=
  (MonoidAlgebra.lift ℝ (MonoidAlgebra ℂ G) G (MonoidAlgebra.of ℂ G)).comp
    (toMonoidAlgebraEquiv G).toAlgHom

section Complexification

variable {G : Type*} [Group G]

@[simp]
theorem toComplexAlgHom_single (g : G) (a : ℝ) :
    toComplexAlgHom G (single g a) = MonoidAlgebra.single g (a : ℂ) := by
  simp [toComplexAlgHom, MonoidAlgebra.lift_single, MonoidAlgebra.of_apply,
    MonoidAlgebra.smul_single, Complex.real_smul]

@[simp]
theorem toComplexAlgHom_ofGroup (g : G) :
    toComplexAlgHom G (ofGroup g) = MonoidAlgebra.single g (1 : ℂ) := by
  rw [ofGroup]
  simp

theorem toComplexAlgHom_coeff (x : RealGroupAlg G) (g : G) :
    (toComplexAlgHom G x).coeff g = (x.val.coeff g : ℂ) := by
  classical
  refine MonoidAlgebra.induction_linear (motive := fun y ↦
    (toComplexAlgHom G ⟨y⟩).coeff g = (y.coeff g : ℂ)) x.val ?_ ?_ ?_
  · change (toComplexAlgHom G 0).coeff g = _
    simp
  · intro a b ha hb
    change (toComplexAlgHom G (⟨a⟩ + ⟨b⟩)).coeff g = _
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Complex.ofReal_add, ha, hb]
  · intro h r
    change (toComplexAlgHom G (single h r)).coeff g = _
    rw [toComplexAlgHom_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
    by_cases hhg : h = g
    · subst hhg; simp
    · simp [hhg]

end Complexification

/-- Embedding `G →* unitary (RealGroupAlg G)` sending `g` to `1 · g`. -/
noncomputable def groupToUnitary (G : Type*) [Group G] : G →* unitary (RealGroupAlg G) where
  toFun g := ⟨ofGroup g, Unitary.mem_iff.mpr ⟨by rw [star_ofGroup, ← ofGroup_mul, inv_mul_cancel,
    ofGroup_one], by rw [star_ofGroup, ← ofGroup_mul, mul_inv_cancel, ofGroup_one]⟩⟩
  map_one' := Subtype.ext ofGroup_one
  map_mul' g h := Subtype.ext (ofGroup_mul g h)

theorem groupToUnitary_injective {G : Type*} [Group G] :
    Function.Injective (groupToUnitary G) := by
  intro g h hgh
  exact ofGroup_injective (congrArg Subtype.val hgh)

/-- The canonical unitary copy of `G` inside `unitary (RealGroupAlg G)`. -/
noncomputable def groupSubgroup (G : Type*) [Group G] : Subgroup (unitary (RealGroupAlg G)) :=
  (groupToUnitary G).range

/-- Embedding `ℤˣ × G →* unitary (RealGroupAlg G)` sending `(ε, g)` to `(ε : ℝ) · g`. -/
noncomputable def signedGroupToUnitary (G : Type*) [Group G] :
    ℤˣ × G →* unitary (RealGroupAlg G) where
  toFun p := ⟨(p.1 : ℝ) • ofGroup p.2, Unitary.mem_iff.mpr
    ⟨by
      rw [star_smul, star_trivial, star_ofGroup, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← ofGroup_mul, inv_mul_cancel, ofGroup_one]
      have hsq : ((p.1 : ℤ) : ℝ) * ((p.1 : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or p.1 with h | h <;> simp [h]
      rw [hsq, one_smul],
     by
      rw [star_smul, star_trivial, star_ofGroup, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← ofGroup_mul, mul_inv_cancel, ofGroup_one]
      have hsq : ((p.1 : ℤ) : ℝ) * ((p.1 : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or p.1 with h | h <;> simp [h]
      rw [hsq, one_smul]⟩⟩
  map_one' := Subtype.ext (by simp [ofGroup_one])
  map_mul' p q := by
    apply Subtype.ext
    change (((p.1 * q.1 : ℤˣ) : ℤ) : ℝ) • ofGroup (p.2 * q.2) =
      (((p.1 : ℤ) : ℝ) • ofGroup p.2) * (((q.1 : ℤ) : ℝ) • ofGroup q.2)
    rw [Units.val_mul, Int.cast_mul, ofGroup_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The signed group subgroup `{(±1) g : g ∈ G} ≤ unitary (RealGroupAlg G)`. -/
noncomputable def signedGroupSubgroup (G : Type*) [Group G] :
    Subgroup (unitary (RealGroupAlg G)) :=
  (signedGroupToUnitary G).range

section Subgroups

variable {G : Type*} [Group G]

theorem generatesStarAlgebra_groupSubgroup : GeneratesStarAlgebra (groupSubgroup G) := by
  rw [generatesStarAlgebra_iff_span_eq_top, eq_top_iff]
  intro x _
  classical
  refine MonoidAlgebra.induction_linear (motive := fun y ↦
    (⟨y⟩ : RealGroupAlg G) ∈
      Submodule.span ℝ (Subtype.val '' (groupSubgroup G : Set (unitary (RealGroupAlg G))))) x.val
    ?_ ?_ ?_
  · change (0 : RealGroupAlg G) ∈ _; exact Submodule.zero_mem _
  · intro a b ha hb
    change (⟨a⟩ : RealGroupAlg G) + ⟨b⟩ ∈ _
    exact Submodule.add_mem _ ha hb
  · intro g r
    change single g r ∈ _
    rw [single_eq_smul_ofGroup]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨groupToUnitary G g, ⟨g, rfl⟩, rfl⟩)

theorem groupSubgroup_le_signedGroupSubgroup :
    groupSubgroup G ≤ signedGroupSubgroup G := by
  rintro u ⟨g, rfl⟩
  refine ⟨(1, g), ?_⟩
  apply Subtype.ext
  simp [signedGroupToUnitary, groupToUnitary]

theorem neg_one_mem_signedGroupSubgroup :
    (⟨-1, neg_one_mem_unitary (RealGroupAlg G)⟩ : unitary (RealGroupAlg G)) ∈
      signedGroupSubgroup G := by
  refine ⟨(-1, 1), ?_⟩
  apply Subtype.ext
  simp [signedGroupToUnitary]

end Subgroups

end RealGroupAlg

/-- **Section 5.2 (line 1482)**: for every finite group `G`, the real group `$*$-algebra`
`RealGroupAlg G` is polarizable. -/
theorem isPolarizable_realGroupAlg (G : Type*) [Group G] [Finite G] :
    IsPolarizable (RealGroupAlg G) := by
  have _ : Finite (RealGroupAlg.groupSubgroup G) :=
    Set.finite_range (RealGroupAlg.groupToUnitary G)
  exact isPolarizable_of_generatesStarAlgebra (RealGroupAlg.groupSubgroup G)
    RealGroupAlg.generatesStarAlgebra_groupSubgroup

/-- **Section 5.2 (lines 1482–1484)**: for every finite group `G`, the signed group subgroup
`{(±1) g : g ∈ G}` is polarizing in `RealGroupAlg G`. -/
theorem isPolarizing_signedGroupSubgroup (G : Type*) [Group G] [Finite G] :
    IsPolarizing (RealGroupAlg.signedGroupSubgroup G) := by
  have _ : Finite (RealGroupAlg.signedGroupSubgroup G) :=
    Set.finite_range (RealGroupAlg.signedGroupToUnitary G)
  have hcomp : CompactSpace (RealGroupAlg.signedGroupSubgroup G) := inferInstance
  have hgen : GeneratesStarAlgebra (RealGroupAlg.signedGroupSubgroup G) := by
    rw [generatesStarAlgebra_iff_span_eq_top]
    have hsub : Subtype.val '' (RealGroupAlg.groupSubgroup G : Set (unitary (RealGroupAlg G))) ⊆
        Subtype.val '' (RealGroupAlg.signedGroupSubgroup G : Set (unitary (RealGroupAlg G))) :=
      Set.image_mono (SetLike.coe_subset_coe.mpr RealGroupAlg.groupSubgroup_le_signedGroupSubgroup)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℝ
        (Subtype.val '' (RealGroupAlg.groupSubgroup G : Set (unitary (RealGroupAlg G)))) := by
      rw [(generatesStarAlgebra_iff_span_eq_top _).mp
        RealGroupAlg.generatesStarAlgebra_groupSubgroup]
      trivial
    exact Submodule.span_mono hsub hx
  rw [isPolarizing_iff]
  refine ⟨hcomp, (generatesStarAlgebra_iff_span_eq_top _).mp hgen, ?_⟩
  simpa [unitaryMoment_def] using unitaryMoment_one_eq_zero_of_neg_one_mem
    (RealGroupAlg.signedGroupSubgroup G) RealGroupAlg.neg_one_mem_signedGroupSubgroup

/-- **Section 5.2 Remark (line 1500)**: if an irreducible complex character `χ` of a finite group
`G` has Frobenius–Schur indicator `s(χ) = -1` (quaternionic/symplectic type), then `deg χ ≥ 2`. -/
theorem two_le_characterDegree_of_frobeniusSchurIndicator_eq_neg_one {G : Type*} [Group G]
    [Fintype G] (i : Fin (Nat.card (ConjClasses G)))
    (hs : TauCeti.Representation.frobeniusSchurIndicator
      (TauCeti.irreducibleRepresentation ℂ (G := G) i) = -1) :
    2 ≤ TauCeti.characterDegree ℂ (G := G) i := by
  obtain ⟨B, _, hB_alt, hB_nd⟩ :=
    (TauCeti.Representation.frobeniusSchurIndicator_eq_neg_one_iff
      (TauCeti.irreducibleRepresentation ℂ (G := G) i)).mp hs
  have heven : Even (Module.finrank ℂ (Fin (TauCeti.characterDegree ℂ (G := G) i) → ℂ)) :=
    hB_alt.even_finrank hB_nd
  rw [Module.finrank_fin_fun] at heven
  have hpos : 0 < TauCeti.characterDegree ℂ (G := G) i := TauCeti.characterDegree_pos ℂ i
  rcases heven with ⟨m, hm⟩
  omega

/-- **Section 5.2 Remark (lines 1500–1501)**: for every irreducible complex character `χ` of a
finite group `G`, the Frobenius–Schur indicator is real and `deg χ + s(χ) ≥ 1`. -/
theorem one_le_characterDegree_add_frobeniusSchurIndicator {G : Type*} [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) :
    (1 : ℝ) ≤ (TauCeti.characterDegree ℂ (G := G) i : ℝ) +
      (TauCeti.Representation.frobeniusSchurIndicator
        (TauCeti.irreducibleRepresentation ℂ (G := G) i)).re := by
  have hpos : 1 ≤ TauCeti.characterDegree ℂ (G := G) i := TauCeti.characterDegree_pos ℂ i
  rcases TauCeti.Representation.frobeniusSchurIndicator_eq_one_or_eq_zero_or_eq_neg_one
      (TauCeti.irreducibleRepresentation ℂ (G := G) i) with hs | hs | hs
  · rw [hs, Complex.one_re]
    have hposR : (1 : ℝ) ≤ (TauCeti.characterDegree ℂ (G := G) i : ℝ) := by exact_mod_cast hpos
    linarith
  · rw [hs, Complex.zero_re, add_zero]
    exact_mod_cast hpos
  · have h2 : 2 ≤ TauCeti.characterDegree ℂ (G := G) i :=
      two_le_characterDegree_of_frobeniusSchurIndicator_eq_neg_one i hs
    rw [hs, Complex.neg_re, Complex.one_re]
    have h2R : (2 : ℝ) ≤ (TauCeti.characterDegree ℂ (G := G) i : ℝ) := by exact_mod_cast h2
    linarith

theorem characterDegree_add_frobeniusSchurIndicator_ne_zero {G : Type*} [Group G] [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) :
    (TauCeti.characterDegree ℂ (G := G) i : ℂ) +
      TauCeti.Representation.frobeniusSchurIndicator
        (TauCeti.irreducibleRepresentation ℂ (G := G) i) ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [one_le_characterDegree_add_frobeniusSchurIndicator i]

/-- Number of square roots `r₂(g) = |{x ∈ G : x² = g}|` in a finite group `G` (line 1505). -/
noncomputable def squareRootCount (G : Type*) [Group G] [Fintype G] (g : G) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : G ↦ x ^ 2 = g).card

private lemma squareRootCount_conj {G : Type*} [Group G] [Fintype G] (g h : G) :
    squareRootCount G (h * g * h⁻¹) = squareRootCount G g := by
  classical
  unfold squareRootCount
  refine Finset.card_bij (fun x _ ↦ h⁻¹ * x * h) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    calc (h⁻¹ * x * h) ^ 2 = h⁻¹ * x ^ 2 * h := by rw [sq, sq]; group
      _ = h⁻¹ * (h * g * h⁻¹) * h := by rw [hx]
      _ = g := by group
  · intro x₁ _ x₂ _ heq
    have h1 := congrArg (fun z ↦ h * z * h⁻¹) heq
    simpa [mul_assoc] using h1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨h * y * h⁻¹, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc (h * y * h⁻¹) ^ 2 = h * y ^ 2 * h⁻¹ := by rw [sq, sq]; group
      _ = h * g * h⁻¹ := by rw [hy]

private lemma squareRootCount_inv {G : Type*} [Group G] [Fintype G] (g : G) :
    squareRootCount G g⁻¹ = squareRootCount G g := by
  classical
  unfold squareRootCount
  refine Finset.card_bij (fun x _ ↦ x⁻¹) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [inv_pow, hx, inv_inv]
  · intro x₁ _ x₂ _ heq
    exact inv_injective heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y⁻¹, ?_, inv_inv y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inv_pow, hy]

private lemma sum_squareRootCount_mul {G : Type*} [Group G] [Fintype G] {M : Type*}
    [AddCommMonoid M] (f : G → M) :
    ∑ g : G, squareRootCount G g • f g = ∑ x : G, f (x ^ 2) := by
  classical
  have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset G)) (g := fun x : G ↦ x ^ 2)
    (f := fun x : G ↦ f (x ^ 2))
  rw [← hfib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]]
  simp [squareRootCount]

/-- **Equation `\label{eq-r2}`**: the square-root count class function expands in the irreducible
complex characters as `r₂(g) = ∑_{χ ∈ Irr(G)} s(χ) χ(g)`. -/
theorem squareRootCount_eq_sum_frobeniusSchurIndicator {G : Type*} [Group G] [Fintype G] (g : G) :
    (squareRootCount G g : ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.Representation.frobeniusSchurIndicator
          (TauCeti.irreducibleRepresentation ℂ (G := G) i) *
        TauCeti.irreducibleCharacter ℂ (G := G) i g := by
  let r2CF : TauCeti.ClassFunction ℂ G :=
    ⟨fun x ↦ (squareRootCount G x : ℂ),
      TauCeti.ClassFunction.mem_iff.mpr fun x h ↦ by exact_mod_cast squareRootCount_conj x h⟩
  have hpair : ∀ i : Fin (Nat.card (ConjClasses G)),
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i)) r2CF =
      TauCeti.Representation.frobeniusSchurIndicator
        (TauCeti.irreducibleRepresentation ℂ (G := G) i) := by
    intro i
    rw [TauCeti.ClassFunction.characterPairing_apply,
      TauCeti.Representation.frobeniusSchurIndicator_def]
    congr 1
    simp only [TauCeti.ClassFunction.ofCharacter_apply]
    dsimp only [r2CF]
    calc ∑ x : G, (TauCeti.irreducibleRepresentation ℂ (G := G) i).character x *
            (squareRootCount G x⁻¹ : ℂ)
        = ∑ x : G, squareRootCount G x •
            (TauCeti.irreducibleRepresentation ℂ (G := G) i).character x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [squareRootCount_inv, nsmul_eq_mul, mul_comm]
      _ = ∑ x : G, (TauCeti.irreducibleRepresentation ℂ (G := G) i).character (x ^ 2) :=
          sum_squareRootCount_mul _
  have hexp := TauCeti.ClassFunction.apply_eq_sum_characterPairing_mul_character
    (ρ := TauCeti.irreducibleRepresentation ℂ (G := G))
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (by simp) r2CF g
  simpa only [r2CF, hpair, TauCeti.character_irreducibleRepresentation] using hexp

/-- **Equation `\label{eq-epschi}`**: the complexified second moment `\mu_2(\mathbb{R}[G])`
expands in the primitive central idempotents `\epsilon_\chi` as
`\sum_{\chi \in \mathrm{Irr}(G)} (s(\chi) / \deg \chi) \cdot \epsilon_\chi`. -/
theorem algebraSecondMoment_realGroupAlg_complex (G : Type*) [Group G] [Fintype G] :
    RealGroupAlg.toComplexAlgHom G (algebraSecondMoment (RealGroupAlg G)) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.Representation.frobeniusSchurIndicator
          (TauCeti.irreducibleRepresentation ℂ (G := G) i) /
          (TauCeti.characterDegree ℂ (G := G) i : ℂ)) •
        TauCeti.Representation.primitiveCentralIdempotent
          (TauCeti.irreducibleRepresentation ℂ (G := G) i) := by
  have _ : Finite (RealGroupAlg.groupSubgroup G) :=
    Set.finite_range (RealGroupAlg.groupToUnitary G)
  have _ : CompactSpace (RealGroupAlg.groupSubgroup G) := inferInstance
  have _ : IsTopologicalGroup (unitary (RealGroupAlg G)) :=
    isTopologicalGroup_unitary (RealGroupAlg G)
  have _ : T2Space (RealGroupAlg G) := t2Space_of_isModuleTopology (RealGroupAlg G)
  have _ : T2Space (RealGroupAlg.groupSubgroup G) := inferInstance
  have _ : Fintype (RealGroupAlg.groupSubgroup G) := Fintype.ofFinite _
  have hmu : algebraSecondMoment (RealGroupAlg G) =
      (Fintype.card G : ℝ)⁻¹ • ∑ x : G, RealGroupAlg.ofGroup (x ^ 2) := by
    rw [← unitaryMoment_two_eq_algebraSecondMoment RealGroupAlg.generatesStarAlgebra_groupSubgroup,
      unitaryMoment_def, haarIntegral_fintype]
    let e : G ≃ RealGroupAlg.groupSubgroup G :=
      Equiv.ofBijective (fun g ↦ ⟨RealGroupAlg.groupToUnitary G g, ⟨g, rfl⟩⟩)
        ⟨fun g h hgh ↦ RealGroupAlg.groupToUnitary_injective (congrArg Subtype.val hgh),
         fun ⟨u, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
    rw [← Fintype.card_congr e, ← Equiv.sum_comp e]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change RealGroupAlg.ofGroup g ^ 2 = RealGroupAlg.ofGroup (g ^ 2)
    rw [sq, sq, RealGroupAlg.ofGroup_mul]
  rw [hmu, map_smul, map_sum]
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  have hlhs :
      (((Fintype.card G : ℝ)⁻¹ : ℝ) •
        ∑ x : G, RealGroupAlg.toComplexAlgHom G (RealGroupAlg.ofGroup (x ^ 2))).coeff g =
      (Nat.card G : ℂ)⁻¹ * (squareRootCount G g⁻¹ : ℂ) := by
    have hsum : ∑ x : G, RealGroupAlg.toComplexAlgHom G (RealGroupAlg.ofGroup (x ^ 2)) =
        ∑ y : G, MonoidAlgebra.single y (squareRootCount G y : ℂ) := by
      have hfib := sum_squareRootCount_mul (G := G)
        (fun y ↦ MonoidAlgebra.single y (1 : ℂ))
      rw [show (∑ x : G, RealGroupAlg.toComplexAlgHom G (RealGroupAlg.ofGroup (x ^ 2))) =
          ∑ x : G, MonoidAlgebra.single (x ^ 2) (1 : ℂ) by
        simp only [RealGroupAlg.toComplexAlgHom_ofGroup]]
      rw [← hfib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [MonoidAlgebra.smul_single, nsmul_eq_mul, mul_one]
    rw [hsum, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Complex.real_smul,
      MonoidAlgebra.coeff_sum, Finset.sum_apply']
    have heval : (∑ y : G, (MonoidAlgebra.single y (squareRootCount G y : ℂ)).coeff g) =
        (squareRootCount G g : ℂ) := by
      classical
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [heval, squareRootCount_inv, Nat.card_eq_fintype_card, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hrhs :
      (∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.Representation.frobeniusSchurIndicator
          (TauCeti.irreducibleRepresentation ℂ (G := G) i) /
          (TauCeti.characterDegree ℂ (G := G) i : ℂ)) •
        TauCeti.Representation.primitiveCentralIdempotent
          (TauCeti.irreducibleRepresentation ℂ (G := G) i)).coeff g =
      (Nat.card G : ℂ)⁻¹ * (squareRootCount G g⁻¹ : ℂ) := by
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply',
      squareRootCount_eq_sum_frobeniusSchurIndicator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      TauCeti.Representation.primitiveCentralIdempotent_coeff,
      TauCeti.character_irreducibleRepresentation, TauCeti.irreducibleCharacter_one]
    have hd0 : (TauCeti.characterDegree ℂ (G := G) i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
    field_simp [hd0]
  exact hlhs.trans hrhs.symm

/-- **Proposition 5.4 (`\ref{eq-kappagroupring}`)** in complexified form: in `ℂ[G]`, the
polarization constant of `RealGroupAlg G` is
`(|G|⁻¹) ∑_{g ∈ G} (∑_{χ ∈ Irr(G)} (deg χ)² star(χ(g)) / (deg χ + s(χ))) g`. -/
theorem polarizationConst_realGroupAlg_complex (G : Type*) [Group G] [Fintype G] :
    RealGroupAlg.toComplexAlgHom G (polarizationConst (RealGroupAlg G)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, MonoidAlgebra.single g
        (∑ i : Fin (Nat.card (ConjClasses G)),
          (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
            star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
            ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
              TauCeti.Representation.frobeniusSchurIndicator
                (TauCeti.irreducibleRepresentation ℂ (G := G) i))) := by
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  let d := TauCeti.characterDegree ℂ (G := G)
  let s := fun i ↦ TauCeti.Representation.frobeniusSchurIndicator (ρ i)
  let ε := fun i ↦ TauCeti.Representation.primitiveCentralIdempotent (ρ i)
  have hind := TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ (G := G)
  have hsum_eps : ∑ i, ε i = 1 :=
    TauCeti.Representation.sum_primitiveCentralIdempotent ρ hind (by simp)
  have hortho := TauCeti.Representation.orthogonalIdempotents_primitiveCentralIdempotent ρ hind
  let a : MonoidAlgebra ℂ G :=
    RealGroupAlg.toComplexAlgHom G (1 + algebraSecondMoment (RealGroupAlg G))
  let b : MonoidAlgebra ℂ G := RealGroupAlg.toComplexAlgHom G (polarizationConst (RealGroupAlg G))
  let c : MonoidAlgebra ℂ G := ∑ i, ((d i : ℂ) / ((d i : ℂ) + s i)) • ε i
  have ha : a = ∑ i, (1 + s i / (d i : ℂ)) • ε i := by
    simp only [a, map_add, map_one, algebraSecondMoment_realGroupAlg_complex, ← hsum_eps,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_smul, one_smul]
  have hab : a * b = 1 := by
    simp only [a, b, ← map_mul,
      mul_polarizationConst_of_isPolarizable (isPolarizable_realGroupAlg G), map_one]
  have hca : c * a = 1 := by
    rw [ha]
    simp only [c, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [← hsum_eps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hd0 : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
      have hds0 : (d i : ℂ) + s i ≠ 0 := characterDegree_add_frobeniusSchurIndicator_ne_zero i
      have hmul : ((d i : ℂ) / ((d i : ℂ) + s i)) * (1 + s i / (d i : ℂ)) = 1 := by
        field_simp [hd0, hds0]
      rw [smul_smul, mul_comm, hmul, one_smul]
      exact hortho.idem i
    · intro j _ hji
      rw [hortho.ortho hji, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hbc : b = c := by
    calc b = 1 * b := (one_mul b).symm
      _ = (c * a) * b := by rw [hca]
      _ = c * (a * b) := mul_assoc c a b
      _ = c := by rw [hab, mul_one]
  change b = _
  rw [hbc]
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  simp only [c, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  have hrhs_g : (∑ h : G, (MonoidAlgebra.single h
      (∑ i, (d i : ℂ) ^ 2 * star (TauCeti.irreducibleCharacter ℂ (G := G) i h) /
        ((d i : ℂ) + s i))).coeff g) =
      ∑ i, (d i : ℂ) ^ 2 * star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
        ((d i : ℂ) + s i) := by
    classical
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hrhs_g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Representation.primitiveCentralIdempotent_coeff,
    TauCeti.character_irreducibleRepresentation, TauCeti.irreducibleCharacter_one,
    ← TauCeti.conj_irreducibleCharacter]
  simp only [Nat.card_eq_fintype_card]
  change ((d i : ℂ) / ((d i : ℂ) + s i)) *
      ((Fintype.card G : ℂ)⁻¹ * (d i : ℂ) * star (TauCeti.irreducibleCharacter ℂ (G := G) i g)) = _
  ring

/-- **Section 5.2 Remark (line 1501)**: for every `g ∈ G`, the complex coefficient of `g` in
`\ref{eq-kappagroupring}` has zero imaginary part (is real-valued). -/
theorem im_groupAlgPolarizationCoeff_eq_zero {G : Type*} [Group G] [Fintype G] (g : G) :
    ((Fintype.card G : ℂ)⁻¹ *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i))).im = 0 := by
  have h := congrArg (fun x : MonoidAlgebra ℂ G ↦ x.coeff g)
    (polarizationConst_realGroupAlg_complex G)
  rw [RealGroupAlg.toComplexAlgHom_coeff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_sum, Finset.sum_apply'] at h
  have heval : (∑ x : G, (MonoidAlgebra.single x
      (∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i x) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i)))).coeff g) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i)) := by
    classical
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [heval] at h
  rw [← h, Complex.ofReal_im]

/-- **Proposition 5.4 (`\ref{eq-kappagroupring}`)**: for every finite group `G`, the polarization
constant of `RealGroupAlg G` is
`(|G|⁻¹) ∑_{g ∈ G} (∑_{χ ∈ Irr(G)} ((deg χ)² star(χ(g)) / (deg χ + s(χ))).re) • g`. -/
theorem polarizationConst_realGroupAlg (G : Type*) [Group G] [Fintype G] :
    polarizationConst (RealGroupAlg G) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G,
        (∑ i : Fin (Nat.card (ConjClasses G)),
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
            star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
            ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
              TauCeti.Representation.frobeniusSchurIndicator
                (TauCeti.irreducibleRepresentation ℂ (G := G) i))).re) •
        RealGroupAlg.ofGroup g := by
  classical
  apply RealGroupAlg.ext
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  have h := congrArg (fun x : MonoidAlgebra ℂ G ↦ (x.coeff g).re)
    (polarizationConst_realGroupAlg_complex G)
  rw [RealGroupAlg.toComplexAlgHom_coeff, Complex.ofReal_re, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum, Finset.sum_apply'] at h
  have heval : (∑ x : G, (MonoidAlgebra.single x
      (∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i x) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i)))).coeff g) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i)) := by
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [heval] at h
  have hre_mul :
      ((Fintype.card G : ℂ)⁻¹ * ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i))).re =
      (Fintype.card G : ℝ)⁻¹ * ∑ i : Fin (Nat.card (ConjClasses G)),
        ((TauCeti.characterDegree ℂ (G := G) i : ℂ) ^ 2 *
          star (TauCeti.irreducibleCharacter ℂ (G := G) i g) /
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) +
            TauCeti.Representation.frobeniusSchurIndicator
              (TauCeti.irreducibleRepresentation ℂ (G := G) i))).re := by
    rw [show (Fintype.card G : ℂ)⁻¹ = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre_mul] at h
  change (polarizationConst (RealGroupAlg G)).val.coeff g = _
  rw [h]
  simp [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

end GroupAlgebras

end Papers.arxiv_2204_12014
