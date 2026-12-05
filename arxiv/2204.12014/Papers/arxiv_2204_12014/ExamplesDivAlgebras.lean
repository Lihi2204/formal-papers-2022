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
public import Papers.arxiv_2204_12014.QuaternionInfinite
public import PaperLib.GroupTheory.CompactLie.CircleSubgroups
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2204_12014.PolyhedralOrbitCounting
import Papers.arxiv_2204_12014.PolyhedralDihedralTetrahedral
import Papers.arxiv_2204_12014.PolyhedralOctahedral
import Papers.arxiv_2204_12014.PolyhedralIcosahedral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Division Algebra Examples, Quaternionic Classification, and Finite Polarizing Subgroups

This module formalizes Section 5.1 of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`), classifying all polarizing subgroups of the three
real division `$*$-algebras` (`ℝ`, `ℂ`, `ℍ[ℝ]`), deriving the resulting polarization identities,
and establishing the existence of a finite polarizing subgroup in every polarizable algebra:

1. **The real numbers (§5.1.1)**: `mem_unitary_real_iff`, `isPolarizing_real_iff`, and
   `polarization_real`.
2. **The complex numbers (§5.1.2)**: `unitaryComplexContinuousMulEquiv`, `complexRootsSubgroup`,
   `isPolarizing_complex_iff`, the `N`-th root polarization identity
   `polarization_complex_rootsOfUnity` (`\ref{eq-pol-c}`), its classical `N = 4` specialization
   `polarization_complex_four`, and the integral polarization identity
   `haarIntegral_unitary_complex_eq_intervalIntegral` / `polarization_complex_integral`
   (`\ref{eq-pol-int}`).
3. **The quaternions (§5.1.3, Proposition 5.2 `\ref{prop-quaternions}`)**:
   `isPolarizing_quaternion_classification`, assembling the infinite classification
   (`QuaternionInfinite`) and finite polyhedral classification
   (`PolyhedralOrbitCounting`, `PolyhedralDihedralTetrahedral`, `PolyhedralOctahedral`,
   `PolyhedralIcosahedral`), together with the disproof and sharp repair for the `O(2)` vs.
   `Pin(2)` claim on the 1-dimensional subgroup (`\ref{eq-onedim}`).
4. **Existence of finite polarizing subgroups (Proposition 5.3 `\ref{prop-finite}`)**:
   `exists_finite_isPolarizing`.

## Main declarations

* `Papers.arxiv_2204_12014.mem_unitary_real_iff`
* `Papers.arxiv_2204_12014.isPolarizing_real_iff`
* `Papers.arxiv_2204_12014.polarization_real`
* `Papers.arxiv_2204_12014.unitaryComplexContinuousMulEquiv`
* `Papers.arxiv_2204_12014.complexRootsSubgroup`
* `Papers.arxiv_2204_12014.isPolarizing_complex_iff`
* `Papers.arxiv_2204_12014.polarization_complex_rootsOfUnity`
* `Papers.arxiv_2204_12014.polarization_complex_four`
* `Papers.arxiv_2204_12014.haarIntegral_unitary_complex_eq_intervalIntegral`
* `Papers.arxiv_2204_12014.polarization_complex_integral`
* `Papers.arxiv_2204_12014.isPolarizing_quaternion_classification`
* `Papers.arxiv_2204_12014.not_nonempty_mulEquiv_o2LikeSubgroup_orthogonalGroup`
* `Papers.arxiv_2204_12014.o2LikeToOrthogonal`
* `Papers.arxiv_2204_12014.o2LikeSubgroup_quotient_mulEquiv_orthogonalGroup`
* `Papers.arxiv_2204_12014.exists_finite_isPolarizing`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Section 5.1.1 (lines 1319–1324): `mem_unitary_real_iff`, `isPolarizing_real_iff`,
    `polarization_real`.
  - Section 5.1.2 (lines 1325–1340), Equations `\label{eq-pol-c}` and `\label{eq-pol-int}`:
    `unitaryComplexContinuousMulEquiv`, `complexRootsSubgroup`, `isPolarizing_complex_iff`,
    `polarization_complex_rootsOfUnity`, `polarization_complex_four`,
    `haarIntegral_unitary_complex_eq_intervalIntegral`, `polarization_complex_integral`.
  - Section 5.1.3, Proposition 5.2 (`\label{prop-quaternions}`, lines 1380–1445):
    `isPolarizing_quaternion_classification`,
    `not_nonempty_mulEquiv_o2LikeSubgroup_orthogonalGroup`, `o2LikeToOrthogonal`,
    `o2LikeSubgroup_quotient_mulEquiv_orthogonalGroup`.
  - Proposition 5.3 (`\label{prop-finite}`, lines 1466–1473): `exists_finite_isPolarizing`.

## Formalization Notes

* **Section 5.1.3, Proposition 5.2(2) (`polarization.tex:1389`, `arXiv:2204.12014`)**:
  The source paper describes the 1-dimensional polarizing subgroup `o2LikeSubgroup`
  (`{cos θ + i sin θ} ∪ {j cos φ + k sin φ}`, Equation `\ref{eq-onedim}`) as "a Lie group
  isomorphic to `O(2)`". This is false as stated because `o2LikeSubgroup` (the group `Pin(2)`)
  has only two elements satisfying `g ^ 2 = 1` (namely `±1`, since every element in the second
  coset satisfies `g ^ 2 = -1`), whereas `O(2)` contains infinitely many reflections of order 2
  (disproved in `not_nonempty_mulEquiv_o2LikeSubgroup_orthogonalGroup`). The sharp repair is that
  `o2LikeSubgroup` is a double cover of `O(2)` with kernel `{±1} = Subgroup.center o2LikeSubgroup`
  (`o2LikeToOrthogonal`, `ker_o2LikeToOrthogonal_eq_center`,
  `o2LikeSubgroup_quotient_mulEquiv_orthogonalGroup`). All downstream polarization results are
  unaffected.
-/

public section

open MeasureTheory Set Topology
open scoped Matrix Quaternion Real

namespace Papers.arxiv_2204_12014

/-! ### 1. Section 5.1.1: The real numbers -/

section RealNumbers

/-- Membership in `unitary ℝ`: `x ∈ unitary ℝ ↔ x = 1 ∨ x = -1`. -/
theorem mem_unitary_real_iff (x : ℝ) : x ∈ unitary ℝ ↔ x = 1 ∨ x = -1 := by
  rw [Unitary.mem_iff, star_trivial, and_self, mul_self_eq_one_iff]

/-- In `ℝ`, the only polarizing subgroup of `unitary ℝ = {±1}` is the full group `⊤`. -/
theorem isPolarizing_real_iff (G : Subgroup (unitary ℝ)) : IsPolarizing G ↔ G = ⊤ := by
  constructor
  · intro hG
    rcases (isPolarizing_iff G).mp hG with ⟨hcomp, _, hint⟩
    by_cases hneg : (⟨-1, neg_one_mem_unitary ℝ⟩ : unitary ℝ) ∈ G
    · refine eq_top_iff.mpr fun u _ ↦ ?_
      rcases (mem_unitary_real_iff (u : ℝ)).mp u.2 with h1 | hm1
      · have hu : u = 1 := Subtype.ext h1
        exact hu ▸ G.one_mem
      · have hu : u = ⟨-1, neg_one_mem_unitary ℝ⟩ := Subtype.ext hm1
        exact hu ▸ hneg
    · exfalso
      have hconst : (fun g : G ↦ (g.1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
        funext g
        rcases (mem_unitary_real_iff (g.1 : ℝ)).mp g.1.2 with h1 | hm1
        · exact h1
        · exact absurd (show (⟨-1, neg_one_mem_unitary ℝ⟩ : unitary ℝ) ∈ G from
            (Subtype.ext hm1.symm : (⟨-1, neg_one_mem_unitary ℝ⟩ : unitary ℝ) = g.1) ▸ g.2) hneg
      have _ : IsTopologicalGroup (unitary ℝ) := isTopologicalGroup_unitary ℝ
      have _ : CompactSpace G := hcomp
      rw [hconst, haarIntegral_const] at hint
      norm_num at hint
  · rintro rfl
    exact isPolarizing_top (isPolarizable_realDivAlgTag .real)

/-- **Section 5.1.1**: Classical real polarization identity derived from Theorem 1.3
(`polarization_identity_const`) and `polarizationConst_real`. -/
theorem polarization_real {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Q : X → X → ℝ} (hQ : IsHermitianForm Q) (x y : X) :
    Q x y = (1 / 4 : ℝ) * (Q (x + y) (x + y) - Q (x - y) (x - y)) := by
  have htop : IsPolarizing (⊤ : Subgroup (unitary ℝ)) :=
    (isPolarizing_real_iff ⊤).mpr rfl
  have hpol := polarization_identity_const hQ htop x y
  rw [polarizationConst_real] at hpol
  let negOne : (⊤ : Subgroup (unitary ℝ)) := ⟨⟨-1, neg_one_mem_unitary ℝ⟩, trivial⟩
  let e : Bool ≃ (⊤ : Subgroup (unitary ℝ)) :=
    { toFun := fun b ↦ if b then negOne else 1
      invFun := fun g ↦ decide ((g.1 : ℝ) = -1)
      left_inv := fun b ↦ by cases b <;> simp [negOne]; norm_num
      right_inv := fun g ↦ by
        rcases (mem_unitary_real_iff (g.1 : ℝ)).mp g.1.2 with h1 | hm1
        · have hne : (g.1 : ℝ) ≠ -1 := by linarith
          dsimp only; rw [decide_eq_false hne]
          exact Subtype.ext (Subtype.ext h1.symm)
        · dsimp only; rw [decide_eq_true hm1]
          exact Subtype.ext (Subtype.ext hm1.symm) }
  let _ : Fintype (⊤ : Subgroup (unitary ℝ)) := Fintype.ofEquiv Bool e
  have _ : IsTopologicalGroup (unitary ℝ) := isTopologicalGroup_unitary ℝ
  have hcard : Fintype.card (⊤ : Subgroup (unitary ℝ)) = 2 := by
    rw [Fintype.card_congr e.symm, Fintype.card_bool]
  rw [haarIntegral_fintype, hcard] at hpol
  have hsum : (∑ g : (⊤ : Subgroup (unitary ℝ)),
      Q (x + (g.1 : ℝ) • y) (x + (g.1 : ℝ) • y) * (g.1 : ℝ)) =
      ∑ b : Bool,
        Q (x + ((e b).1 : ℝ) • y) (x + ((e b).1 : ℝ) • y) * ((e b).1 : ℝ) :=
    (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  rw [hsum, Fintype.sum_bool] at hpol
  have het : ((e true).1 : ℝ) = -1 := rfl
  have hef : ((e false).1 : ℝ) = 1 := rfl
  rw [het, hef] at hpol
  simp only [one_smul, mul_one, neg_one_smul, ← sub_eq_add_neg, mul_neg, smul_eq_mul] at hpol
  linarith

end RealNumbers

/-! ### 2. Section 5.1.2: Locus classicus — complex numbers -/

section ComplexNumbers

/-- Canonical topological group isomorphism between `unitary ℂ` and `Circle`. -/
noncomputable def unitaryComplexContinuousMulEquiv : unitary ℂ ≃ₜ* Circle where
  toFun u := ⟨(u : ℂ), by
    rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm]
    have h := (Unitary.mem_iff.mp u.2).2
    rw [Complex.star_def, Complex.mul_conj] at h
    have hns : Complex.normSq (u : ℂ) = 1 := by exact_mod_cast h
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hsq : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
      simpa [Complex.normSq_apply] using hns
    rw [sq, sq, hsq, Real.sqrt_one]⟩
  invFun z := ⟨(z : ℂ), by
    rw [Unitary.mem_iff]
    have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have hns : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    constructor
    · rw [Complex.star_def, mul_comm, Complex.mul_conj, hns, Complex.ofReal_one]
    · rw [Complex.star_def, Complex.mul_conj, hns, Complex.ofReal_one]⟩
  left_inv u := Subtype.ext rfl
  right_inv z := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val
  continuous_invFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val

theorem unitaryComplexContinuousMulEquiv_def (u : unitary ℂ) :
    (unitaryComplexContinuousMulEquiv u : ℂ) = (u : ℂ) := by
  rfl

@[simp]
theorem coe_unitaryComplexContinuousMulEquiv_apply (u : unitary ℂ) :
    (unitaryComplexContinuousMulEquiv u : ℂ) = (u : ℂ) := by
  rfl

@[simp]
theorem coe_unitaryComplexContinuousMulEquiv_symm_apply (z : Circle) :
    (unitaryComplexContinuousMulEquiv.symm z : ℂ) = (z : ℂ) := by
  rfl

/-- The subgroup `{u : unitary ℂ | u ^ N = 1}` of `N`-th roots of unity inside `unitary ℂ`. -/
def complexRootsSubgroup (N : ℕ) : Subgroup (unitary ℂ) where
  carrier := {u : unitary ℂ | u ^ N = 1}
  one_mem' := one_pow N
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [inv_pow, ha, inv_one]

theorem complexRootsSubgroup_def (N : ℕ) :
    (complexRootsSubgroup N : Set (unitary ℂ)) = {u : unitary ℂ | u ^ N = 1} := by
  rfl

@[simp, grind =]
theorem mem_complexRootsSubgroup_iff {N : ℕ} {u : unitary ℂ} :
    u ∈ complexRootsSubgroup N ↔ u ^ N = 1 :=
  Iff.rfl

private lemma map_complexRootsSubgroup (N : ℕ) :
    (complexRootsSubgroup N).map unitaryComplexContinuousMulEquiv.toMulEquiv.toMonoidHom =
      Circle.rootsOfUnitySubgroup N := by
  ext z
  simp only [Subgroup.mem_map, mem_complexRootsSubgroup_iff, Circle.mem_rootsOfUnitySubgroup_iff,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← map_pow, hu, map_one]
  · intro hz
    refine ⟨unitaryComplexContinuousMulEquiv.symm z, ?_,
      unitaryComplexContinuousMulEquiv.apply_symm_apply z⟩
    rw [← map_pow, hz, map_one]

/-- **Section 5.1.2**: A subgroup `G ≤ unitary ℂ` is polarizing if and only if `G = ⊤` (`U(1)`)
or `G = complexRootsSubgroup N` for some `N ≥ 3`. -/
theorem isPolarizing_complex_iff (G : Subgroup (unitary ℂ)) :
    IsPolarizing G ↔ G = ⊤ ∨ ∃ N : ℕ, 3 ≤ N ∧ G = complexRootsSubgroup N := by
  let e := unitaryComplexContinuousMulEquiv
  let H : Subgroup Circle := G.map e.toMulEquiv.toMonoidHom
  have himg : Subtype.val '' (G : Set (unitary ℂ)) = Subtype.val '' (H : Set Circle) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, H]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, coe_unitaryComplexContinuousMulEquiv_apply u⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (coe_unitaryComplexContinuousMulEquiv_apply u).symm⟩
  have hclosed_iff : IsClosed (G : Set (unitary ℂ)) ↔ IsClosed (H : Set Circle) := by
    have hset : (H : Set Circle) = e.toHomeomorph '' (G : Set (unitary ℂ)) := by
      ext z; simp [H, e]
    rw [hset]
    exact e.toHomeomorph.isClosed_image.symm
  constructor
  · intro hG
    rcases (isPolarizing_iff G).mp hG with ⟨hcomp, hspan, _⟩
    have hclosedG : IsClosed (G : Set (unitary ℂ)) :=
      (isCompact_iff_compactSpace.mpr hcomp).isClosed
    have hclosedH : IsClosed (H : Set Circle) := hclosed_iff.mp hclosedG
    have hspanH : Submodule.span ℝ (Subtype.val '' (H : Set Circle)) = ⊤ := himg ▸ hspan
    rcases (Circle.span_real_eq_top_iff_of_isClosed hclosedH).mp hspanH with htop | ⟨N, hN, hHN⟩
    · left
      ext u
      simp only [Subgroup.mem_top, iff_true]
      have : e u ∈ H := htop ▸ Subgroup.mem_top (e u)
      rcases this with ⟨v, hv, hvu⟩
      exact (e.injective hvu) ▸ hv
    · right
      refine ⟨N, hN, ?_⟩
      ext u
      have hmem : e u ∈ H ↔ e u ∈ Circle.rootsOfUnitySubgroup N := by rw [hHN]
      rw [← map_complexRootsSubgroup N] at hmem
      simp only [H, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, e] at hmem
      constructor
      · intro hu
        rcases hmem.mp ⟨u, hu, rfl⟩ with ⟨v, hv, hvu⟩
        exact (unitaryComplexContinuousMulEquiv.injective hvu) ▸ hv
      · intro hu
        rcases hmem.mpr ⟨u, hu, rfl⟩ with ⟨v, hv, hvu⟩
        exact (unitaryComplexContinuousMulEquiv.injective hvu) ▸ hv
  · rintro (rfl | ⟨N, hN, rfl⟩)
    · exact isPolarizing_top (isPolarizable_realDivAlgTag .complex)
    · have _ : NeZero N := ⟨by omega⟩
      have hH_closed : IsClosed (Circle.rootsOfUnitySubgroup N : Set Circle) :=
        Circle.isClosed_rootsOfUnitySubgroup N
      have hG_closed : IsClosed (complexRootsSubgroup N : Set (unitary ℂ)) := by
        have hset : (Circle.rootsOfUnitySubgroup N : Set Circle) =
            e.toHomeomorph '' (complexRootsSubgroup N : Set (unitary ℂ)) := by
          rw [← map_complexRootsSubgroup N]; ext z; simp [e]
        exact e.toHomeomorph.isClosed_image.mp (hset ▸ hH_closed)
      have _ : CompactSpace (unitary ℂ) := compactSpace_unitary_complex
      have hcomp : CompactSpace (complexRootsSubgroup N) :=
        isCompact_iff_compactSpace.mp hG_closed.isCompact
      have hspan : Submodule.span ℝ (Subtype.val '' (complexRootsSubgroup N : Set (unitary ℂ))) =
          ⊤ := by
        have hsub : Subtype.val '' (complexRootsSubgroup N : Set (unitary ℂ)) =
            Subtype.val '' (Circle.rootsOfUnitySubgroup N : Set Circle) := by
          rw [← map_complexRootsSubgroup N]
          ext z
          simp only [Set.mem_image, SetLike.mem_coe]
          exact ⟨fun ⟨u, hu, h⟩ ↦
              ⟨e u, ⟨u, hu, rfl⟩, (coe_unitaryComplexContinuousMulEquiv_apply u).trans h⟩,
            fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦
              ⟨u, hu, (coe_unitaryComplexContinuousMulEquiv_apply u).symm.trans h⟩⟩
        rw [hsub]
        exact (Circle.span_real_rootsOfUnitySubgroup_eq_top_iff (by omega)).mpr hN
      have hne_bot : complexRootsSubgroup N ≠ ⊥ := by
        intro hbot
        have hcard : Nat.card (Circle.rootsOfUnitySubgroup N) = N :=
          Circle.natCard_rootsOfUnitySubgroup (by omega)
        have hbotH : Circle.rootsOfUnitySubgroup N = ⊥ := by
          rw [← map_complexRootsSubgroup N, hbot, Subgroup.map_bot]
        rw [hbotH, Nat.card_unique] at hcard
        omega
      have hadj : Algebra.adjoin ℝ (Subtype.val '' (complexRootsSubgroup N : Set (unitary ℂ))) =
          ⊤ :=
        (generatesStarAlgebra_iff_adjoin_eq_top _).mp
          ((generatesStarAlgebra_iff_span_eq_top _).mpr hspan)
      have hsimple : IsSimpleRing
          (Algebra.adjoin ℝ (Subtype.val '' (complexRootsSubgroup N : Set (unitary ℂ)))) := by
        rw [hadj]
        exact IsSimpleRing.of_ringEquiv
          (Subalgebra.topEquiv (R := ℝ) (A := ℂ)).symm.toRingEquiv inferInstance
      have hint : @haarIntegral (complexRootsSubgroup N) _ _
          (by have _ := isTopologicalGroup_unitary ℂ; infer_instance) hcomp
          ℂ _ _ _ (fun g : complexRootsSubgroup N ↦ (g.1 : ℂ)) = 0 := by
        simpa [unitaryMoment_def] using
          unitaryMoment_one_eq_zero_of_isSimpleRing (complexRootsSubgroup N) hne_bot hsimple
      exact (isPolarizing_iff _).mpr ⟨hcomp, hspan, hint⟩

private noncomputable def rootsEquiv (N : ℕ) :
    Circle.rootsOfUnitySubgroup N ≃ complexRootsSubgroup N where
  toFun z := ⟨unitaryComplexContinuousMulEquiv.symm z.1, by
    rw [mem_complexRootsSubgroup_iff, ← map_pow,
      Circle.mem_rootsOfUnitySubgroup_iff.mp z.2, map_one]⟩
  invFun u := ⟨unitaryComplexContinuousMulEquiv u.1, by
    rw [Circle.mem_rootsOfUnitySubgroup_iff, ← map_pow,
      mem_complexRootsSubgroup_iff.mp u.2, map_one]⟩
  left_inv z := Subtype.ext (unitaryComplexContinuousMulEquiv.apply_symm_apply z.1)
  right_inv u := Subtype.ext (unitaryComplexContinuousMulEquiv.symm_apply_apply u.1)

/-- **Equation `\ref{eq-pol-c}`**: the `N`-th root complex polarization identity (`N ≥ 3`),
derived from Theorem 1.3 (`polarization_identity_const`) on `complexRootsSubgroup N`. -/
theorem polarization_complex_rootsOfUnity {N : ℕ} (hN : 3 ≤ N)
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    {Q : X → X → ℂ} (hQ : IsHermitianForm Q) (x y : X) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    Q x y = (1 / (N : ℂ)) *
      ∑ k ∈ Finset.range N, Q (x + ω ^ k • y) (x + ω ^ k • y) * ω ^ k := by
  intro ω
  have _ : NeZero N := ⟨by omega⟩
  have hGN : IsPolarizing (complexRootsSubgroup N) :=
    (isPolarizing_complex_iff _).mpr (Or.inr ⟨N, hN, rfl⟩)
  have hpol := polarization_identity_const hQ hGN x y
  rw [polarizationConst_complex, one_mul] at hpol
  let eFinZMod : Fin N ≃ ZMod N :=
    { toFun := fun k ↦ (k : ZMod N)
      invFun := fun a ↦ ⟨a.val, a.val_lt⟩
      left_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  let eF : Fin N ≃ complexRootsSubgroup N :=
    eFinZMod.trans
      (Multiplicative.ofAdd.trans
        ((Circle.zmodMulEquivRootsOfUnitySubgroup N).toEquiv.trans (rootsEquiv N)))
  let _ : Fintype (complexRootsSubgroup N) := Fintype.ofEquiv (Fin N) eF
  have _ : IsTopologicalGroup (unitary ℂ) := isTopologicalGroup_unitary ℂ
  have hcard : Fintype.card (complexRootsSubgroup N) = N := by
    rw [Fintype.card_congr eF.symm, Fintype.card_fin]
  rw [haarIntegral_fintype, hcard, Complex.real_smul] at hpol
  have hsum : (∑ g : complexRootsSubgroup N,
      Q (x + (g.1 : ℂ) • y) (x + (g.1 : ℂ) • y) * (g.1 : ℂ)) =
      ∑ k : Fin N,
        Q (x + ((eF k).1 : ℂ) • y) (x + ((eF k).1 : ℂ) • y) * ((eF k).1 : ℂ) :=
    (Fintype.sum_equiv eF _ _ (fun _ ↦ rfl)).symm
  have heF_val : ∀ k : Fin N, ((eF k).1 : ℂ) = ω ^ (k : ℕ) := fun k ↦ by
    have h1 : ((eF k).1 : ℂ) = (ZMod.toCircle ((k : ℕ) : ZMod N) : ℂ) := by
      simp [eF, rootsEquiv, eFinZMod]
    rw [h1, ← Complex.exp_nat_mul]
    have hk : ((k : ℕ) : ZMod N) = (((k : ℕ) : ℤ) : ZMod N) := by push_cast; rfl
    rw [hk, ZMod.toCircle_intCast]
    congr 1; push_cast; ring
  rw [hsum] at hpol
  simp_rw [heF_val] at hpol
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Q (x + ω ^ k • y) (x + ω ^ k • y) * ω ^ k)] at hpol
  simpa [one_div] using hpol

/-- Classical `N = 4` complex polarization identity, obtained as the `N = 4` specialization of
`polarization_complex_rootsOfUnity` (`\ref{eq-pol-c}`). -/
theorem polarization_complex_four {X : Type*} [AddCommGroup X] [Module ℂ X]
    {Q : X → X → ℂ} (hQ : IsHermitianForm Q) (x y : X) :
    Q x y = (1 / 4 : ℂ) *
      (Q (x + y) (x + y) - Q (x - y) (x - y) +
        Complex.I * Q (x + Complex.I • y) (x + Complex.I • y) -
        Complex.I * Q (x - Complex.I • y) (x - Complex.I • y)) := by
  have h4 := polarization_complex_rootsOfUnity (N := 4) (by decide) hQ x y
  dsimp only at h4
  have hω : Complex.exp (2 * Real.pi * Complex.I / ((4 : ℕ) : ℂ)) = Complex.I := by
    rw [show (2 * Real.pi * Complex.I / ((4 : ℕ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [hω] at h4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h4
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  rw [pow_zero, pow_one, hI2, hI3] at h4
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, Nat.cast_ofNat] at h4
  rw [h4]
  ring

/-- Identification of the normalized Haar integral on `unitary ℂ` (`U(1)`) with the normalized
interval integral over `[0, 2π]` via `θ ↦ exp(iθ)`. -/
theorem haarIntegral_unitary_complex_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : unitary ℂ → E} (hf : Continuous f) :
    @haarIntegral (unitary ℂ) _ _ (isTopologicalGroup_unitary ℂ) compactSpace_unitary_complex
      E _ _ _ f =
      (2 * Real.pi)⁻¹ •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (unitaryComplexContinuousMulEquiv.symm (Circle.exp θ)) := by
  have _ : IsTopologicalGroup (unitary ℂ) := isTopologicalGroup_unitary ℂ
  have _ : CompactSpace (unitary ℂ) := compactSpace_unitary_complex
  have _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let e : AddCircle (2 * Real.pi) ≃ₜ unitary ℂ :=
    AddCircle.homeomorphCircle'.trans unitaryComplexContinuousMulEquiv.symm.toHomeomorph
  have he_add : ∀ a b : AddCircle (2 * Real.pi), e (a + b) = e a * e b := fun a b ↦ by
    change unitaryComplexContinuousMulEquiv.symm (AddCircle.homeomorphCircle' (a + b)) =
      unitaryComplexContinuousMulEquiv.symm (AddCircle.homeomorphCircle' a) *
        unitaryComplexContinuousMulEquiv.symm (AddCircle.homeomorphCircle' b)
    rw [← map_mul]
    congr 1
    induction a using QuotientAddGroup.induction_on with | H x =>
    induction b using QuotientAddGroup.induction_on with | H y =>
    rw [← QuotientAddGroup.mk_add, AddCircle.homeomorphCircle'_apply_mk,
      AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_add]
  let μ : Measure (unitary ℂ) := (AddCircle.haarAddCircle (T := 2 * Real.pi)).map e
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  have hfin : IsFiniteMeasureOnCompacts μ := inferInstance
  have hopen : μ.IsOpenPosMeasure := by
    refine ⟨fun U hU hne ↦ ?_⟩
    rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero AddCircle.haarAddCircle
      (hne.preimage e.surjective)
  have hmul : μ.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    let a : AddCircle (2 * Real.pi) := e.symm g
    have hcomp : ((g * ·) ∘ e) = e ∘ (a + ·) := by
      funext t
      simp only [Function.comp_apply, he_add, a, e.apply_symm_apply]
    have hm1 : Measurable (fun u : unitary ℂ ↦ g * u) := (continuous_const_mul g).measurable
    have hm2 : Measurable (fun t : AddCircle (2 * Real.pi) ↦ a + t) :=
      (continuous_const_add a).measurable
    change (μ.map (fun u ↦ g * u)) = μ
    rw [Measure.map_map hm1 e.continuous.measurable, hcomp,
      ← Measure.map_map e.continuous.measurable hm2, map_add_left_eq_self]
  have hhaar : μ.IsHaarMeasure := ⟨⟩
  have hμ_eq : μ = TauCeti.haarProb (unitary ℂ) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (TauCeti.haarProb (unitary ℂ))
  rw [haarIntegral_eq_bochnerIntegral (unitary ℂ) hf, ← hμ_eq]
  change ∫ u, f u ∂((AddCircle.haarAddCircle (T := 2 * Real.pi)).map e.toMeasurableEquiv) = _
  rw [integral_map_equiv e.toMeasurableEquiv f, AddCircle.integral_haarAddCircle]
  change (2 * Real.pi)⁻¹ • ∫ t : AddCircle (2 * Real.pi), f (e t) = _
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun t ↦ f (e t)), zero_add]
  congr 1

/-- **Equation `\ref{eq-pol-int}`**: the integral complex polarization identity, derived from
Theorem 1.3 (`polarization_identity_const`) on `⊤ : Subgroup (unitary ℂ)`. -/
theorem polarization_complex_integral {X : Type*} [AddCommGroup X] [Module ℂ X]
    {Q : X → X → ℂ} (hQ : IsHermitianForm Q) (x y : X) :
    Q x y = (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Q (x + Complex.exp (θ * Complex.I) • y) (x + Complex.exp (θ * Complex.I) • y) *
          Complex.exp (θ * Complex.I) := by
  have htop : IsPolarizing (⊤ : Subgroup (unitary ℂ)) :=
    (isPolarizing_complex_iff ⊤).mpr (Or.inl rfl)
  have hpol := polarization_identity_const hQ htop x y
  rw [polarizationConst_complex, one_mul] at hpol
  have _ : IsTopologicalGroup (unitary ℂ) := isTopologicalGroup_unitary ℂ
  have _ : CompactSpace (unitary ℂ) := compactSpace_unitary_complex
  have _ : CompactSpace (⊤ : Subgroup (unitary ℂ)) := htop.compactSpace
  let eTop : (⊤ : Subgroup (unitary ℂ)) ≃ₜ* unitary ℂ :=
    { toFun := Subtype.val
      invFun := fun u ↦ ⟨u, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let f : unitary ℂ → ℂ := fun u ↦ Q (x + (u : ℂ) • y) (x + (u : ℂ) • y) * (u : ℂ)
  have hf_eq : f = fun u : unitary ℂ ↦
      (Q x x + (u : ℂ) * Q y x + Q x y * star (u : ℂ) +
        (u : ℂ) * Q y y * star (u : ℂ)) * (u : ℂ) := by
    funext u
    simp only [f, hQ.add_left, hQ.add_right, hQ.smul_left, hQ.smul_right]
    ring
  have hf_cont : Continuous f := by
    rw [hf_eq]
    have hc : Continuous (fun u : unitary ℂ ↦ (u : ℂ)) := continuous_subtype_val
    fun_prop
  have htrans := haarIntegral_continuousMulEquiv eTop f
  change Q x y = haarIntegral (⊤ : Subgroup (unitary ℂ)) (fun g ↦ f (eTop g)) at hpol
  rw [htrans, haarIntegral_unitary_complex_eq_intervalIntegral hf_cont, Complex.real_smul] at hpol
  rw [hpol]
  have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 / (2 * Real.pi : ℂ) := by
    push_cast; rw [one_div]
  rw [hcast]
  congr 1

end ComplexNumbers

/-! ### 3. Section 5.1.3: Quaternions — Proposition 5.2 and `O(2)` vs. `Pin(2)` erratum -/

section Quaternions

private lemma isPolarizing_of_conj_eq {G H : Subgroup (unitary ℍ[ℝ])} {c : unitary ℍ[ℝ]}
    (hconj : G.map (MulAut.conj c).toMonoidHom = H) (hH : IsPolarizing H) :
    IsPolarizing G := by
  have hG : G = H.map (MulAut.conj c⁻¹).toMonoidHom := by
    rw [← hconj, Subgroup.map_map,
      show (MulAut.conj c⁻¹).toMonoidHom.comp (MulAut.conj c).toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply]; group, Subgroup.map_id]
  exact hG ▸ hH.conj c⁻¹

/-- **Proposition 5.2 (`\ref{prop-quaternions}`)**: Complete classification of polarizing
subgroups of `unitary ℍ[ℝ]` (`Sp(1)`), up to conjugacy: `Sp(1)`, `o2LikeSubgroup` (`Pin(2)`),
binary tetrahedral (`2A_4`), binary octahedral (`2S_4`), binary icosahedral (`2A_5`), and
binary dihedral (`2D_{2n}`, `n ≥ 2`). -/
theorem isPolarizing_quaternion_classification (G : Subgroup (unitary ℍ[ℝ])) :
    IsPolarizing G ↔
      G = ⊤ ∨
      (∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = o2LikeSubgroup) ∨
      (∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryTetrahedral) ∨
      (∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryOctahedral) ∨
      (∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = paperBinaryIcosahedral) ∨
      (∃ n : ℕ, 2 ≤ n ∧ ∃ c : unitary ℍ[ℝ],
        G.map (MulAut.conj c).toMonoidHom = paperBinaryDihedral n) := by
  constructor
  · intro hG
    obtain ⟨hcomp, hnoncomm⟩ := (isPolarizing_quaternion_unitary_iff G).mp hG
    have _ : CompactSpace G := hcomp
    by_cases hfin : Finite G
    · have _ : Finite G := hfin
      rcases classify_pole_signature G hnoncomm with
        ⟨m, p, hm, hK, horb_fin, horb, _⟩ |
        ⟨p, hK, horb_fin, horb, hstab⟩ |
        ⟨p, hK, horb_fin, horb, hstab⟩ |
        ⟨p, hK, horb_fin, horb, hstab⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨m, hm, classify_dihedral G hnoncomm hm hK horb_fin horb⟩))))
      · exact Or.inr (Or.inr (Or.inl
          (classify_tetrahedral G hnoncomm hK horb_fin horb hstab)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (classify_octahedral G hnoncomm hK horb_fin horb hstab))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (classify_icosahedral G hnoncomm hK horb_fin horb hstab)))))
    · have _ : Infinite G := not_finite_iff_infinite.mp hfin
      rcases infinite_polarizing_eq_top_or_conj_o2Like G hnoncomm with htop | ho2
      · exact Or.inl htop
      · exact Or.inr (Or.inl ho2)
  · rintro (rfl | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨n, hn, c, hc⟩)
    · exact isPolarizing_top (isPolarizable_realDivAlgTag .quaternion)
    · exact isPolarizing_of_conj_eq hc isPolarizing_o2LikeSubgroup
    · exact isPolarizing_of_conj_eq hc isPolarizing_paperBinaryTetrahedral
    · exact isPolarizing_of_conj_eq hc isPolarizing_paperBinaryOctahedral
    · exact isPolarizing_of_conj_eq hc isPolarizing_paperBinaryIcosahedral
    · exact isPolarizing_of_conj_eq hc (isPolarizing_paperBinaryDihedral hn)

/-- **Statement Discrepancy Disproof (`polarization.tex:1389`)**:
`o2LikeSubgroup` (`Pin(2)`) is not isomorphic as a group (hence not as a Lie group) to
`Matrix.orthogonalGroup (Fin 2) ℝ` (`O(2)`), since `o2LikeSubgroup` has at most two solutions to
`g ^ 2 = 1` whereas `O(2)` has at least three. -/
theorem not_nonempty_mulEquiv_o2LikeSubgroup_orthogonalGroup :
    IsEmpty (o2LikeSubgroup ≃* Matrix.orthogonalGroup (Fin 2) ℝ) := by
  refine ⟨fun e ↦ ?_⟩
  have hsq_quat : ∀ g : o2LikeSubgroup, g ^ 2 = 1 →
      (g.1 : ℍ[ℝ]) = 1 ∨ (g.1 : ℍ[ℝ]) = -1 := fun g hg ↦ by
    have hq : (g.1 : ℍ[ℝ]) ^ 2 = 1 := by
      have := congrArg (fun x : o2LikeSubgroup ↦ (x.1 : ℍ[ℝ])) hg
      simpa [sq] using this
    have hmul : ((g.1 : ℍ[ℝ]) - 1) * ((g.1 : ℍ[ℝ]) + 1) = 0 := by
      calc ((g.1 : ℍ[ℝ]) - 1) * ((g.1 : ℍ[ℝ]) + 1)
          = (g.1 : ℍ[ℝ]) ^ 2 - 1 := by rw [sq]; noncomm_ring
        _ = 0 := sub_eq_zero.mpr hq
    rcases mul_eq_zero.mp hmul with h1 | hm1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
  let A1 : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  let A2 : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let A3 : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![-1, 0; 0, 1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hA2_sq : A2 ^ 2 = 1 := Subtype.ext <| by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A2]
  have hA3_sq : A3 ^ 2 = 1 := Subtype.ext <| by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A3]
  have h12 : A1 ≠ A2 := fun h ↦ by
    have := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h; norm_num [A1, A2] at this
  have h13 : A1 ≠ A3 := fun h ↦ by
    have := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h; norm_num [A1, A3] at this
  have h23 : A2 ≠ A3 := fun h ↦ by
    have := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h; norm_num [A2, A3] at this
  have hg1 := hsq_quat (e.symm A1) (by rw [← map_pow, one_pow, map_one])
  have hg2 := hsq_quat (e.symm A2) (by rw [← map_pow, hA2_sq, map_one])
  have hg3 := hsq_quat (e.symm A3) (by rw [← map_pow, hA3_sq, map_one])
  have heq : ∀ {X Y : Matrix.orthogonalGroup (Fin 2) ℝ},
      ((e.symm X).1 : ℍ[ℝ]) = ((e.symm Y).1 : ℍ[ℝ]) → X = Y :=
    fun h ↦ e.symm.injective (Subtype.ext (Subtype.ext h))
  rcases hg1 with h1 | h1 <;> rcases hg2 with h2 | h2 <;> rcases hg3 with h3 | h3 <;>
    first | exact h12 (heq (h1.trans h2.symm)) | exact h13 (heq (h1.trans h3.symm))
          | exact h23 (heq (h2.trans h3.symm))

private def o2LikeMatrix (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2, -2 * q.re * q.imI + 2 * q.imJ * q.imK;
     2 * q.re * q.imI + 2 * q.imJ * q.imK, q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

private lemma o2LikeMatrix_orth_ab {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    o2LikeMatrix ⟨a, b, 0, 0⟩ * (o2LikeMatrix ⟨a, b, 0, 0⟩)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [o2LikeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (a ^ 2 + b ^ 2 + 1) * h
  · ring
  · ring
  · linear_combination (a ^ 2 + b ^ 2 + 1) * h

private lemma o2LikeMatrix_orth_cd {c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    o2LikeMatrix ⟨0, 0, c, d⟩ * (o2LikeMatrix ⟨0, 0, c, d⟩)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [o2LikeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (c ^ 2 + d ^ 2 + 1) * h
  · ring
  · ring
  · linear_combination (c ^ 2 + d ^ 2 + 1) * h

private lemma o2LikeMatrix_mul_ab_ab (a₁ b₁ a₂ b₂ : ℝ) :
    o2LikeMatrix (⟨a₁, b₁, 0, 0⟩ * ⟨a₂, b₂, 0, 0⟩) =
      o2LikeMatrix ⟨a₁, b₁, 0, 0⟩ * o2LikeMatrix ⟨a₂, b₂, 0, 0⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [o2LikeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma o2LikeMatrix_mul_ab_cd (a₁ b₁ c₂ d₂ : ℝ) :
    o2LikeMatrix (⟨a₁, b₁, 0, 0⟩ * ⟨0, 0, c₂, d₂⟩) =
      o2LikeMatrix ⟨a₁, b₁, 0, 0⟩ * o2LikeMatrix ⟨0, 0, c₂, d₂⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [o2LikeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma o2LikeMatrix_mul_cd_ab (c₁ d₁ a₂ b₂ : ℝ) :
    o2LikeMatrix (⟨0, 0, c₁, d₁⟩ * ⟨a₂, b₂, 0, 0⟩) =
      o2LikeMatrix ⟨0, 0, c₁, d₁⟩ * o2LikeMatrix ⟨a₂, b₂, 0, 0⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [o2LikeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma o2LikeMatrix_mul_cd_cd (c₁ d₁ c₂ d₂ : ℝ) :
    o2LikeMatrix (⟨0, 0, c₁, d₁⟩ * ⟨0, 0, c₂, d₂⟩) =
      o2LikeMatrix ⟨0, 0, c₁, d₁⟩ * o2LikeMatrix ⟨0, 0, c₂, d₂⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [o2LikeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma o2Like_eq_ab_or_cd (g : o2LikeSubgroup) :
    (∃ a b : ℝ, (g.1 : ℍ[ℝ]) = ⟨a, b, 0, 0⟩ ∧ a ^ 2 + b ^ 2 = 1) ∨
      (∃ c d : ℝ, (g.1 : ℍ[ℝ]) = ⟨0, 0, c, d⟩ ∧ c ^ 2 + d ^ 2 = 1) := by
  have hnorm := Quaternion.normSq_coe_unitary_eq_one g.1
  rw [Quaternion.normSq_def'] at hnorm
  rcases mem_o2LikeSubgroup_iff.mp g.2 with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · exact Or.inl ⟨(g.1 : ℍ[ℝ]).re, (g.1 : ℍ[ℝ]).imI,
      by ext <;> simp [hJ, hK], by rw [hJ, hK] at hnorm; linarith⟩
  · exact Or.inr ⟨(g.1 : ℍ[ℝ]).imJ, (g.1 : ℍ[ℝ]).imK,
      by ext <;> simp [hR, hI], by rw [hR, hI] at hnorm; linarith⟩

/-- Double-cover homomorphism `o2LikeSubgroup →* Matrix.orthogonalGroup (Fin 2) ℝ` sending
`cos θ + i sin θ ↦ R(2θ)` and `j cos φ + k sin φ ↦ S(2φ)` (sharp repair for
`polarization.tex:1389`). -/
def o2LikeToOrthogonal : o2LikeSubgroup →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun g := ⟨o2LikeMatrix (g.1 : ℍ[ℝ]), by
    rw [Matrix.mem_orthogonalGroup_iff]
    rcases o2Like_eq_ab_or_cd g with ⟨a, b, hq, hn⟩ | ⟨c, d, hq, hn⟩
    · exact hq ▸ o2LikeMatrix_orth_ab hn
    · exact hq ▸ o2LikeMatrix_orth_cd hn⟩
  map_one' := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [o2LikeMatrix]
  map_mul' p q := by
    apply Subtype.ext
    change o2LikeMatrix ((p.1 : ℍ[ℝ]) * (q.1 : ℍ[ℝ])) =
      o2LikeMatrix (p.1 : ℍ[ℝ]) * o2LikeMatrix (q.1 : ℍ[ℝ])
    rcases o2Like_eq_ab_or_cd p with ⟨a₁, b₁, hp, -⟩ | ⟨c₁, d₁, hp, -⟩ <;>
      rcases o2Like_eq_ab_or_cd q with ⟨a₂, b₂, hq, -⟩ | ⟨c₂, d₂, hq, -⟩
    · rw [hp, hq]; exact o2LikeMatrix_mul_ab_ab _ _ _ _
    · rw [hp, hq]; exact o2LikeMatrix_mul_ab_cd _ _ _ _
    · rw [hp, hq]; exact o2LikeMatrix_mul_cd_ab _ _ _ _
    · rw [hp, hq]; exact o2LikeMatrix_mul_cd_cd _ _ _ _

theorem coe_o2LikeToOrthogonal_apply (g : o2LikeSubgroup) :
    (o2LikeToOrthogonal g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(g.1 : ℍ[ℝ]).re ^ 2 - (g.1 : ℍ[ℝ]).imI ^ 2 + (g.1 : ℍ[ℝ]).imJ ^ 2 -
          (g.1 : ℍ[ℝ]).imK ^ 2,
        -2 * (g.1 : ℍ[ℝ]).re * (g.1 : ℍ[ℝ]).imI + 2 * (g.1 : ℍ[ℝ]).imJ * (g.1 : ℍ[ℝ]).imK;
        2 * (g.1 : ℍ[ℝ]).re * (g.1 : ℍ[ℝ]).imI + 2 * (g.1 : ℍ[ℝ]).imJ * (g.1 : ℍ[ℝ]).imK,
        (g.1 : ℍ[ℝ]).re ^ 2 - (g.1 : ℍ[ℝ]).imI ^ 2 - (g.1 : ℍ[ℝ]).imJ ^ 2 +
          (g.1 : ℍ[ℝ]).imK ^ 2] := by
  rfl

/-- The double-cover homomorphism `o2LikeToOrthogonal` is continuous. -/
theorem continuous_o2LikeToOrthogonal : Continuous o2LikeToOrthogonal := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hre : Continuous (fun g : o2LikeSubgroup ↦ (g.1 : ℍ[ℝ]).re) :=
    Quaternion.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
  have himI : Continuous (fun g : o2LikeSubgroup ↦ (g.1 : ℍ[ℝ]).imI) :=
    Quaternion.continuous_imI.comp (continuous_subtype_val.comp continuous_subtype_val)
  have himJ : Continuous (fun g : o2LikeSubgroup ↦ (g.1 : ℍ[ℝ]).imJ) :=
    Quaternion.continuous_imJ.comp (continuous_subtype_val.comp continuous_subtype_val)
  have himK : Continuous (fun g : o2LikeSubgroup ↦ (g.1 : ℍ[ℝ]).imK) :=
    Quaternion.continuous_imK.comp (continuous_subtype_val.comp continuous_subtype_val)
  fin_cases i <;> fin_cases j
  · exact (show (fun g : o2LikeSubgroup ↦
        (o2LikeToOrthogonal g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) =
        fun g ↦ (g.1 : ℍ[ℝ]).re ^ 2 - (g.1 : ℍ[ℝ]).imI ^ 2 +
          (g.1 : ℍ[ℝ]).imJ ^ 2 - (g.1 : ℍ[ℝ]).imK ^ 2 from
      funext fun g ↦ by rw [coe_o2LikeToOrthogonal_apply]; rfl).symm ▸ by fun_prop
  · exact (show (fun g : o2LikeSubgroup ↦
        (o2LikeToOrthogonal g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) =
        fun g ↦ -2 * (g.1 : ℍ[ℝ]).re * (g.1 : ℍ[ℝ]).imI +
          2 * (g.1 : ℍ[ℝ]).imJ * (g.1 : ℍ[ℝ]).imK from
      funext fun g ↦ by rw [coe_o2LikeToOrthogonal_apply]; rfl).symm ▸ by fun_prop
  · exact (show (fun g : o2LikeSubgroup ↦
        (o2LikeToOrthogonal g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) =
        fun g ↦ 2 * (g.1 : ℍ[ℝ]).re * (g.1 : ℍ[ℝ]).imI +
          2 * (g.1 : ℍ[ℝ]).imJ * (g.1 : ℍ[ℝ]).imK from
      funext fun g ↦ by rw [coe_o2LikeToOrthogonal_apply]; rfl).symm ▸ by fun_prop
  · exact (show (fun g : o2LikeSubgroup ↦
        (o2LikeToOrthogonal g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
        fun g ↦ (g.1 : ℍ[ℝ]).re ^ 2 - (g.1 : ℍ[ℝ]).imI ^ 2 -
          (g.1 : ℍ[ℝ]).imJ ^ 2 + (g.1 : ℍ[ℝ]).imK ^ 2 from
      funext fun g ↦ by rw [coe_o2LikeToOrthogonal_apply]; rfl).symm ▸ by fun_prop

/-- The kernel of `o2LikeToOrthogonal` is `{±1}`. -/
theorem mem_ker_o2LikeToOrthogonal_iff (g : o2LikeSubgroup) :
    g ∈ o2LikeToOrthogonal.ker ↔ (g.1 : ℍ[ℝ]) = 1 ∨ (g.1 : ℍ[ℝ]) = -1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have h00 := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hg
    have h11 := congrArg (fun M : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) hg
    simp only [coe_o2LikeToOrthogonal_apply, OneMemClass.coe_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq] at h00 h11
    have hnorm := Quaternion.normSq_coe_unitary_eq_one g.1
    rw [Quaternion.normSq_def'] at hnorm
    rcases mem_o2LikeSubgroup_iff.mp g.2 with ⟨hJ, hK⟩ | ⟨hR, hI⟩
    · have hI0 : (g.1 : ℍ[ℝ]).imI = 0 := by nlinarith
      rcases sq_eq_one_iff.mp (by nlinarith : (g.1 : ℍ[ℝ]).re ^ 2 = 1) with h1 | hm1
      · left; ext <;> simp [h1, hI0, hJ, hK]
      · right; ext <;> simp [hm1, hI0, hJ, hK]
    · exfalso; rw [hR, hI] at h00 h11; linarith
  · rintro (h1 | hm1)
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [coe_o2LikeToOrthogonal_apply, h1]
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [coe_o2LikeToOrthogonal_apply, hm1]

/-- The kernel of `o2LikeToOrthogonal` equals the center `Subgroup.center o2LikeSubgroup`. -/
theorem ker_o2LikeToOrthogonal_eq_center :
    o2LikeToOrthogonal.ker = Subgroup.center o2LikeSubgroup := by
  ext g
  rw [mem_ker_o2LikeToOrthogonal_iff, Subgroup.mem_center_iff]
  constructor
  · rintro (h1 | hm1) x
    · apply Subtype.ext; apply Subtype.ext
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, h1, one_mul, mul_one]
    · apply Subtype.ext; apply Subtype.ext
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, hm1, neg_one_mul, mul_neg_one]
  · intro hcomm
    let gI : o2LikeSubgroup :=
      ⟨Quaternion.unitI, mem_o2LikeSubgroup_iff.mpr (Or.inl ⟨by simp, by simp⟩)⟩
    let gJ : o2LikeSubgroup :=
      ⟨Quaternion.unitJ, mem_o2LikeSubgroup_iff.mpr (Or.inr ⟨by simp, by simp⟩)⟩
    have hJ0 : (g.1 : ℍ[ℝ]).imJ = 0 := by
      have h := congrArg (fun x : o2LikeSubgroup ↦ (x.1 : ℍ[ℝ]).imK) (hcomm gI)
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, Quaternion.imK_mul, gI,
        Quaternion.coe_unitI] at h; linarith
    have hK0 : (g.1 : ℍ[ℝ]).imK = 0 := by
      have h := congrArg (fun x : o2LikeSubgroup ↦ (x.1 : ℍ[ℝ]).imJ) (hcomm gI)
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, Quaternion.imJ_mul, gI,
        Quaternion.coe_unitI] at h; linarith
    have hI0 : (g.1 : ℍ[ℝ]).imI = 0 := by
      have h := congrArg (fun x : o2LikeSubgroup ↦ (x.1 : ℍ[ℝ]).imK) (hcomm gJ)
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, Quaternion.imK_mul, gJ,
        Quaternion.coe_unitJ] at h; linarith
    have hnorm := Quaternion.normSq_coe_unitary_eq_one g.1
    rw [Quaternion.normSq_def', hI0, hJ0, hK0] at hnorm
    rcases sq_eq_one_iff.mp (by nlinarith : (g.1 : ℍ[ℝ]).re ^ 2 = 1) with h1 | hm1
    · left; ext <;> simp [h1, hI0, hJ0, hK0]
    · right; ext <;> simp [hm1, hI0, hJ0, hK0]

private lemma exists_angle_unit_circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsin_sq : (Real.sin (Real.arccos x)) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  rcases eq_or_eq_neg_of_sq_eq_sq (Real.sin (Real.arccos x)) y hsin_sq with hs | hs
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, hs⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, hs, neg_neg]⟩

/-- The double-cover homomorphism `o2LikeToOrthogonal` is surjective onto `O(2)`. -/
theorem o2LikeToOrthogonal_surjective : Function.Surjective o2LikeToOrthogonal := by
  intro A
  let x : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let y : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let z : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let w : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hAT : star (A : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (Unitary.mem_iff.mp A.2).1
  have hcol0 : x ^ 2 + y ^ 2 = 1 := by
    have h := congrFun (congrFun hAT 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      Matrix.one_apply_eq] at h; dsimp only [x, y]; nlinarith
  have hcol1 : z ^ 2 + w ^ 2 = 1 := by
    have h := congrFun (congrFun hAT 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      Matrix.one_apply_eq] at h; dsimp only [z, w]; nlinarith
  have horth : x * z + y * w = 0 := by
    have h := congrFun (congrFun hAT 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h; dsimp only [x, y, z, w]; linarith
  have hdet2 : (x * w - y * z) ^ 2 = 1 := by
    calc (x * w - y * z) ^ 2
        = (x ^ 2 + y ^ 2) * (z ^ 2 + w ^ 2) - (x * z + y * w) ^ 2 := by ring
      _ = 1 := by rw [hcol0, hcol1, horth]; ring
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_unit_circle hcol0
  have hc2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = x := by
    have := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this; linarith
  have hs2 : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = y := by
    have := Real.sin_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this; linarith
  rcases sq_eq_one_iff.mp hdet2 with hdet | hdet
  · have hsq : (x - w) ^ 2 + (y + z) ^ 2 = 0 := by linear_combination hcol0 + hcol1 - 2 * hdet
    have hw : w = x := by nlinarith [sq_nonneg (x - w), sq_nonneg (y + z)]
    have hz : z = -y := by nlinarith [sq_nonneg (x - w), sq_nonneg (y + z)]
    let u : unitary ℍ[ℝ] :=
      ⟨⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩,
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
          simp only [Quaternion.normSq_def']; linarith [Real.cos_sq_add_sin_sq (θ / 2)])⟩
    refine ⟨⟨u, mem_o2LikeSubgroup_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simpa [coe_o2LikeToOrthogonal_apply, u] using hc2
    · change (o2LikeToOrthogonal _ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = z
      rw [hz]; simpa [coe_o2LikeToOrthogonal_apply, u] using congrArg Neg.neg hs2
    · simpa [coe_o2LikeToOrthogonal_apply, u] using hs2
    · change (o2LikeToOrthogonal _ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = w
      rw [hw]; simpa [coe_o2LikeToOrthogonal_apply, u] using hc2
  · have hsq : (x + w) ^ 2 + (y - z) ^ 2 = 0 := by linear_combination hcol0 + hcol1 + 2 * hdet
    have hw : w = -x := by nlinarith [sq_nonneg (x + w), sq_nonneg (y - z)]
    have hz : z = y := by nlinarith [sq_nonneg (x + w), sq_nonneg (y - z)]
    let u : unitary ℍ[ℝ] :=
      ⟨⟨0, 0, Real.cos (θ / 2), Real.sin (θ / 2)⟩,
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
          simp only [Quaternion.normSq_def']; linarith [Real.cos_sq_add_sin_sq (θ / 2)])⟩
    refine ⟨⟨u, mem_o2LikeSubgroup_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simpa [coe_o2LikeToOrthogonal_apply, u] using hc2
    · change (o2LikeToOrthogonal _ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = z
      rw [hz]; simpa [coe_o2LikeToOrthogonal_apply, u] using hs2
    · simpa [coe_o2LikeToOrthogonal_apply, u] using hs2
    · change (o2LikeToOrthogonal _ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = w
      rw [hw, coe_o2LikeToOrthogonal_apply]; dsimp only [u]
      change 0 ^ 2 - 0 ^ 2 - Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = -x; linarith

/-- **Sharp repair for `polarization.tex:1389`**: the quotient of `o2LikeSubgroup` (`Pin(2)`) by
its central kernel `{±1}` is isomorphic to `Matrix.orthogonalGroup (Fin 2) ℝ` (`O(2)`). -/
noncomputable def o2LikeSubgroup_quotient_mulEquiv_orthogonalGroup :
    o2LikeSubgroup ⧸ o2LikeToOrthogonal.ker ≃* Matrix.orthogonalGroup (Fin 2) ℝ :=
  QuotientGroup.quotientKerEquivOfSurjective o2LikeToOrthogonal o2LikeToOrthogonal_surjective

end Quaternions

/-! ### 4. Proposition 5.3: Existence of finite polarizing subgroups -/

section FinitePolarizing

private lemma exists_finite_isPolarizing_realDivAlgTag (d : RealDivAlgTag) :
    ∃ G : Subgroup (unitary d.Carrier), Finite G ∧ IsPolarizing G := by
  cases d with
  | real =>
    have hfin : Finite (⊤ : Subgroup (unitary ℝ)) := by
      let f : Bool → (⊤ : Subgroup (unitary ℝ)) :=
        fun b ↦ if b then ⟨⟨-1, neg_one_mem_unitary ℝ⟩, trivial⟩ else 1
      refine Finite.of_surjective f fun g ↦ ?_
      rcases (mem_unitary_real_iff (g.1 : ℝ)).mp g.1.2 with h1 | hm1
      · exact ⟨false, Subtype.ext (Subtype.ext h1.symm)⟩
      · exact ⟨true, Subtype.ext (Subtype.ext hm1.symm)⟩
    exact ⟨⊤, hfin, (isPolarizing_real_iff ⊤).mpr rfl⟩
  | complex =>
    have _ : Finite (Circle.rootsOfUnitySubgroup 3) :=
      Circle.finite_rootsOfUnitySubgroup (by decide)
    exact ⟨complexRootsSubgroup 3, Finite.of_equiv _ (rootsEquiv 3),
      (isPolarizing_complex_iff _).mpr (Or.inr ⟨3, le_refl 3, rfl⟩)⟩
  | quaternion =>
    exact ⟨paperBinaryDihedral 2, finite_paperBinaryDihedral (by decide),
      isPolarizing_paperBinaryDihedral (le_refl 2)⟩

private lemma exists_finite_isPolarizing_matrix_realDivAlgTag (d : RealDivAlgTag) (n : ℕ) :
    ∃ G : Subgroup (unitary (Matrix (Fin n) (Fin n) d.Carrier)),
      Finite G ∧ IsPolarizing G := by
  obtain ⟨Gd, hGd_fin, hGd_pol⟩ := exists_finite_isPolarizing_realDivAlgTag d
  have _ : Finite Gd := hGd_fin
  have _ : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin n))) (Fin n) :=
    ⟨fun i j ↦ ⟨⟨Equiv.swap i j, trivial⟩, Equiv.swap_apply_left i j⟩⟩
  refine ⟨diagPermSubgroup Gd (⊤ : Subgroup (Equiv.Perm (Fin n))), ?_,
    isPolarizing_diagPermSubgroup Gd ⊤ hGd_pol⟩
  have _ : Finite (diagUnitarySubgroup Gd n) :=
    Finite.of_equiv (Fin n → Gd) (diagUnitarySubgroupContinuousMulEquiv Gd n).toEquiv
  have _ : Finite (permMatrixSubgroup d.Carrier (⊤ : Subgroup (Equiv.Perm (Fin n)))) := by
    let φ : Equiv.Perm (Fin n) →
        permMatrixSubgroup d.Carrier (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
      fun σ ↦ ⟨permMatrixUnitaryHom d.Carrier n σ,
        (mem_permMatrixSubgroup_iff d.Carrier ⊤ _).mpr
          ⟨σ, trivial, coe_permMatrixUnitaryHom_apply d.Carrier n σ⟩⟩
    refine Finite.of_surjective φ fun p ↦ ?_
    rcases (mem_permMatrixSubgroup_iff d.Carrier ⊤ p.1).mp p.2 with ⟨σ, _, hσ⟩
    refine ⟨σ, Subtype.ext (Subtype.ext ?_)⟩
    exact (coe_permMatrixUnitaryHom_apply d.Carrier n σ).trans hσ.symm
  let mulMap : diagUnitarySubgroup Gd n ×
      permMatrixSubgroup d.Carrier (⊤ : Subgroup (Equiv.Perm (Fin n))) →
      diagPermSubgroup Gd (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
    fun p ↦ ⟨p.1.1 * p.2.1,
      (mem_diagPermSubgroup_iff Gd ⊤ _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  refine Finite.of_surjective mulMap fun u ↦ ?_
  rcases (mem_diagPermSubgroup_iff Gd ⊤ u.1).mp u.2 with ⟨d₀, hd₀, p₀, hp₀, hu⟩
  exact ⟨(⟨d₀, hd₀⟩, ⟨p₀, hp₀⟩), Subtype.ext hu.symm⟩

/-- **Proposition 5.3 (`\ref{prop-finite}`)**: Every polarizable finite-dimensional real
`$*$-algebra` `(A, *)` admits a finite polarizing subgroup `G ≤ unitary A`. -/
theorem exists_finite_isPolarizing {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) :
    ∃ G : Subgroup (unitary A), Finite G ∧ IsPolarizing G := by
  obtain ⟨N, n, d, _, ⟨e⟩⟩ := exists_starAlgEquiv_pi_matrix_realDivAlgTag hA
  choose Gmat hGmat_fin hGmat_pol using fun j : Fin N ↦
    exists_finite_isPolarizing_matrix_realDivAlgTag (d j) (n j)
  let Gpi := piUnitarySubgroup Gmat
  have hGpi_pol : IsPolarizing Gpi := isPolarizing_pi Gmat hGmat_pol
  have hGpi_fin : Finite Gpi := by
    have _ : ∀ j, Finite (Gmat j) := hGmat_fin
    let ePi : (∀ j, Gmat j) ≃ Gpi :=
      { toFun := fun g ↦ ⟨piUnitaryContinuousMulEquiv _ fun j ↦ (g j).1,
          (mem_piUnitarySubgroup_iff Gmat _).mpr fun j ↦ by
            rw [(piUnitaryContinuousMulEquiv _).symm_apply_apply]; exact (g j).2⟩
        invFun := fun u j ↦ ⟨(piUnitaryContinuousMulEquiv _).symm u.1 j,
          (mem_piUnitarySubgroup_iff Gmat u.1).mp u.2 j⟩
        left_inv := fun g ↦ by
          funext j
          exact Subtype.ext (congrFun ((piUnitaryContinuousMulEquiv _).symm_apply_apply _) j)
        right_inv := fun u ↦ Subtype.ext ((piUnitaryContinuousMulEquiv _).apply_symm_apply u.1) }
    exact Finite.of_equiv (∀ j, Gmat j) ePi
  refine ⟨Gpi.map (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom, ?_, hGpi_pol.map e⟩
  have _ : Finite Gpi := hGpi_fin
  exact Finite.of_equiv Gpi
    (Gpi.equivMapOfInjective (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom
      (unitaryContinuousMulEquiv e).injective).toEquiv

end FinitePolarizing

end Papers.arxiv_2204_12014
