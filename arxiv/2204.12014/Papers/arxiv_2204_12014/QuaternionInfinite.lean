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

public import Papers.arxiv_2204_12014.Semisimplicity
public import Papers.arxiv_2204_12014.Moments
public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.Algebra.Quaternion.SpatialRotation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# Quaternionic Polarizing Subgroups: Characterization and Infinite Case

This module formalizes Section 5.1.3 (Proposition 5.1, conjugacy invariance, subgroup definitions,
and the infinite-subgroup cases of Proposition 5.2) of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`):

1. **Compact and polarizing subgroups of `ℍ[ℝ]ˣ` and `unitary ℍ[ℝ]` (Proposition 5.1)**:
   `subset_unitary_of_compact_subgroup_quaternion_units`, `isPolarizing_quaternion_unitary_iff`,
   `isPolarizing_quaternion_units_iff`, and conjugacy invariance `IsPolarizing.conj`.
2. **Axis–angle unit quaternions and the Proposition 5.2 subgroup families**:
   `axisAngleUnit` and its algebraic/rotation API; `o2LikeSubgroup` (`\ref{eq-onedim}`),
   `paperOmega`, `paperOctahedralGen`, `paperIcosahedralGen`, `paperBinaryTetrahedral`,
   `paperBinaryOctahedral`, `paperBinaryIcosahedral`, and `paperBinaryDihedral`, together with
   identifications to `PaperLib`'s polyhedral subgroups, compactness, noncommutativity, and
   polarizing proofs.
3. **Infinite classification (Proposition 5.2, parts 1 and 2)**:
   `exists_axisAngleCircle_le_of_infinite_compact` and
   `infinite_polarizing_eq_top_or_conj_o2Like`.

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Proposition 5.1 (lines 1347–1370) and conjugacy invariance (lines 1375–1377).
  - Proposition 5.2 (`\label{prop-quaternions}`, lines 1380–1445) and Equation `\label{eq-onedim}`
    (line 1387).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_2204_12014

/-! ### 1. Proposition 5.1 and conjugacy invariance -/

section Prop51

/-- Every compact subgroup `G ≤ ℍ[ℝ]ˣ` is contained in `unitary ℍ[ℝ]` (`Sp(1)`). -/
theorem subset_unitary_of_compact_subgroup_quaternion_units
    (G : Subgroup ℍ[ℝ]ˣ) [CompactSpace G] :
    ∀ g ∈ G, (g : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
  let φ : G → ℝ := fun x ↦ ‖((x : ℍ[ℝ]ˣ) : ℍ[ℝ])‖
  have hφ : Continuous φ :=
    continuous_norm.comp (Units.continuous_val.comp continuous_subtype_val)
  obtain ⟨M, hM⟩ := (isCompact_range hφ).bddAbove
  have hle : ∀ g ∈ G, ‖(g : ℍ[ℝ])‖ ≤ 1 := fun g hg ↦ by
    by_contra! hgt
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop M |>.exists
    have hmem : ‖(g : ℍ[ℝ])‖ ^ n ∈ Set.range φ := ⟨⟨g, hg⟩ ^ n, by simp [φ]⟩
    linarith [hM hmem]
  intro g hg
  have hpos : 0 < ‖(g : ℍ[ℝ])‖ := norm_pos_iff.mpr g.ne_zero
  have h2 : ‖(g : ℍ[ℝ])‖⁻¹ ≤ 1 := by
    simpa [Units.val_inv_eq_inv_val] using hle g⁻¹ (G.inv_mem hg)
  have heq : ‖(g : ℍ[ℝ])‖ = 1 :=
    le_antisymm (hle g hg) ((inv_le_one_iff₀.mp h2).resolve_left hpos.not_ge)
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_eq_norm_mul_self, heq, one_mul]

private lemma ofVec_vecPart (q : ℍ[ℝ]) :
    Quaternion.ofVec q.vecPart = q - q.re • (1 : ℍ[ℝ]) := by
  rw [eq_sub_iff_add_eq']; ext <;>
    simp [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.vecPart_def]

private lemma inner_cross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simpa [RCLike.inner_apply, dotProduct, Fin.sum_univ_three, mul_comm] using
    dot_self_cross (WithLp.ofLp u) (WithLp.ofLp v)

private lemma inner_cross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simpa [RCLike.inner_apply, dotProduct, Fin.sum_univ_three, mul_comm] using
    dot_cross_self (WithLp.ofLp u) (WithLp.ofLp v)

private lemma quaternion_adjoin_eq_top_of_not_isMulCommutative (G : Subgroup (unitary ℍ[ℝ]))
    (hnoncomm : ¬ IsMulCommutative G) :
    Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary ℍ[ℝ]))) = ⊤ := by
  obtain ⟨g₁, g₂, hne12⟩ : ∃ g₁ g₂ : G, g₁ * g₂ ≠ g₂ * g₁ := by
    by_contra! hcomm; exact hnoncomm ⟨⟨fun a b ↦ hcomm a b⟩⟩
  let B := Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary ℍ[ℝ])))
  let v₁ := Quaternion.vecPart (g₁.1 : ℍ[ℝ])
  let v₂ := Quaternion.vecPart (g₂.1 : ℍ[ℝ])
  let v₃ := WithLp.toLp 2 (WithLp.ofLp v₁ ⨯₃ WithLp.ofLp v₂)
  have hof1 : Quaternion.ofVec v₁ ∈ B := by
    rw [ofVec_vecPart, ← Algebra.algebraMap_eq_smul_one]
    exact B.sub_mem (Algebra.subset_adjoin ⟨g₁.1, g₁.2, rfl⟩) (B.algebraMap_mem _)
  have hof2 : Quaternion.ofVec v₂ ∈ B := by
    rw [ofVec_vecPart, ← Algebra.algebraMap_eq_smul_one]
    exact B.sub_mem (Algebra.subset_adjoin ⟨g₂.1, g₂.2, rfl⟩) (B.algebraMap_mem _)
  have hcomm_of : Quaternion.ofVec v₁ * Quaternion.ofVec v₂ ≠
      Quaternion.ofVec v₂ * Quaternion.ofVec v₁ := fun hce ↦ hne12 <| Subtype.ext <|
    Subtype.ext <| by
      have h1 : (g₁.1 : ℍ[ℝ]) = (g₁.1 : ℍ[ℝ]).re • 1 + Quaternion.ofVec v₁ := by
        rw [ofVec_vecPart]; abel
      have h2 : (g₂.1 : ℍ[ℝ]) = (g₂.1 : ℍ[ℝ]).re • 1 + Quaternion.ofVec v₂ := by
        rw [ofVec_vecPart]; abel
      change (g₁.1 : ℍ[ℝ]) * (g₂.1 : ℍ[ℝ]) = (g₂.1 : ℍ[ℝ]) * (g₁.1 : ℍ[ℝ])
      rw [h1, h2]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_add, smul_smul, hce, mul_comm ((g₁.1 : ℍ[ℝ]).re)]
      abel
  have hv3_eq : Quaternion.ofVec v₃ = (2 : ℝ)⁻¹ •
      (Quaternion.ofVec v₁ * Quaternion.ofVec v₂ -
        Quaternion.ofVec v₂ * Quaternion.ofVec v₁) := by
    rw [Quaternion.ofVec_mul_ofVec, Quaternion.ofVec_mul_ofVec, real_inner_comm v₂ v₁,
      show WithLp.toLp 2 (WithLp.ofLp v₂ ⨯₃ WithLp.ofLp v₁) = -v₃ from by
        rw [← WithLp.toLp_neg, cross_anticomm]]
    ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, v₃] <;> ring
  have hof3 : Quaternion.ofVec v₃ ∈ B :=
    hv3_eq ▸ B.smul_mem (B.sub_mem (B.mul_mem hof1 hof2) (B.mul_mem hof2 hof1)) _
  have hv3_ne : v₃ ≠ 0 := fun hv3z ↦ hcomm_of <| sub_eq_zero.mp <|
    (smul_eq_zero.mp (by rw [← hv3_eq, hv3z, Quaternion.ofVec_zero])).resolve_left (by norm_num)
  have hv2_ne : v₂ ≠ 0 := fun hv2z ↦ hv3_ne <| by
    change WithLp.toLp 2 (WithLp.ofLp v₁ ⨯₃ WithLp.ofLp v₂) = 0
    rw [hv2z, WithLp.ofLp_zero, map_zero (crossProduct (WithLp.ofLp v₁)), WithLp.toLp_zero]
  let b : Fin 4 → ℍ[ℝ] := ![1, Quaternion.ofVec v₁, Quaternion.ofVec v₂, Quaternion.ofVec v₃]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • (1 : ℍ[ℝ]) + c 1 • Quaternion.ofVec v₁ + c 2 • Quaternion.ofVec v₂ +
        c 3 • Quaternion.ofVec v₃ = 0 := by simpa [b, Fin.sum_univ_four, add_assoc] using hc
    have hc0 : c 0 = 0 := by simpa using congrArg QuaternionAlgebra.re hc'
    have hvec : c 1 • v₁ + c 2 • v₂ + c 3 • v₃ = 0 := by
      simpa [hc0] using congrArg Quaternion.vecPart hc'
    have hc3 : c 3 = 0 := by
      have hinner := congrArg (fun x ↦ ⟪x, v₃⟫) hvec
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_cross_self_left v₁ v₂, inner_cross_self_right v₁ v₂,
        real_inner_self_eq_norm_sq] at hinner
      simp only [mul_zero, add_zero, zero_add, inner_zero_left] at hinner
      exact (mul_eq_zero.mp hinner).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv3_ne))
    have hvec12 : c 1 • v₁ + c 2 • v₂ = 0 := by simpa [hc3] using hvec
    have hc1 : c 1 = 0 := by
      have hcr : WithLp.toLp 2 ((c 1 • WithLp.ofLp v₁ + c 2 • WithLp.ofLp v₂) ⨯₃
          WithLp.ofLp v₂) = 0 := by
        change WithLp.toLp 2 (WithLp.ofLp (c 1 • v₁ + c 2 • v₂) ⨯₃ WithLp.ofLp v₂) = 0
        rw [hvec12, WithLp.ofLp_zero, LinearMap.map_zero₂ crossProduct, WithLp.toLp_zero]
      rw [LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, cross_self, smul_zero,
        add_zero, WithLp.toLp_smul] at hcr
      exact (smul_eq_zero.mp hcr).resolve_right hv3_ne
    have hc2 : c 2 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hvec12)).resolve_right hv2_ne
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ := hli.span_eq_top_of_card_eq_finrank <| by
    rw [Fintype.card_fin, _root_.QuaternionAlgebra.finrank_eq_four (-1 : ℝ) 0 (-1 : ℝ)]
  have hle : Submodule.span ℝ (Set.range b) ≤ B.toSubmodule := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact B.one_mem; exact hof1; exact hof2; exact hof3]
  exact Subalgebra.toSubmodule.injective (eq_top_iff.mpr (hspan ▸ hle))

/-- **Proposition 5.1 (unitary form)**: a subgroup `G ≤ unitary ℍ[ℝ]` is polarizing if and only
if it is compact and nonabelian. -/
theorem isPolarizing_quaternion_unitary_iff (G : Subgroup (unitary ℍ[ℝ])) :
    IsPolarizing G ↔ CompactSpace G ∧ ¬ IsMulCommutative G := by
  constructor
  · intro hG
    rw [isPolarizing_iff] at hG
    rcases hG with ⟨hcomp, hspan, _⟩
    refine ⟨hcomp, fun hcomm ↦ ?_⟩
    have hmul_comm : ∀ x ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary ℍ[ℝ]))),
        ∀ y ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary ℍ[ℝ]))), x * y = y * x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hxg =>
        rcases hxg with ⟨g₁, hg₁, rfl⟩
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ hyg =>
          rcases hyg with ⟨g₂, hg₂, rfl⟩
          exact congrArg (fun g : G ↦ (g.1 : ℍ[ℝ])) (hcomm.is_comm.comm ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩)
        | zero => simp
        | add _ _ _ _ ha hb => simp [mul_add, add_mul, ha, hb]
        | smul _ _ _ ha => simp [ha]
      | zero => intro y _; simp
      | add _ _ _ _ ha hb => intro y hy; simp [add_mul, mul_add, ha y hy, hb y hy]
      | smul _ _ _ ha => intro y hy; simp [ha y hy]
    have hcontra := congrArg QuaternionAlgebra.imK
      (hmul_comm ⟨0, 1, 0, 0⟩ (hspan ▸ trivial) ⟨0, 0, 1, 0⟩ (hspan ▸ trivial))
    norm_num at hcontra
  · rintro ⟨hcomp, hnoncomm⟩
    have hB : Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary ℍ[ℝ]))) = ⊤ :=
      quaternion_adjoin_eq_top_of_not_isMulCommutative G hnoncomm
    have hsimple : IsSimpleRing (Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary ℍ[ℝ])))) := by
      rw [hB]; exact IsSimpleRing.of_ringEquiv
        (Subalgebra.topEquiv (R := ℝ) (A := ℍ[ℝ])).symm.toRingEquiv inferInstance
    have hmu1 : @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary ℍ[ℝ]; infer_instance)
        hcomp ℍ[ℝ] _ _ _ (fun g : G ↦ (g.1 : ℍ[ℝ])) = 0 := by
      simpa [unitaryMoment_def] using unitaryMoment_one_eq_zero_of_isSimpleRing G
        (fun hbot ↦ hnoncomm (hbot ▸ inferInstance)) hsimple
    rw [isPolarizing_iff]
    exact ⟨hcomp, (generatesStarAlgebra_iff_span_eq_top G).mp
      ((generatesStarAlgebra_iff_adjoin_eq_top G).mpr hB), hmu1⟩

private noncomputable def unitsMapEquiv {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (H : Subgroup (unitary A)) :
    H ≃ₜ* H.map (Unitary.toUnits : unitary A →* Aˣ) :=
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousStar A := continuousStar_of_isModuleTopology A
  { Subgroup.equivMapOfInjective H Unitary.toUnits Unitary.toUnits_injective with
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      rw [Units.continuous_iff]
      exact ⟨continuous_subtype_val.comp continuous_subtype_val,
        continuous_star.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
    continuous_invFun := by
      rw [Topology.IsEmbedding.subtypeVal.continuous_iff,
        Topology.IsEmbedding.subtypeVal.continuous_iff]
      have hcomp : (Subtype.val ∘ Subtype.val ∘
          (H.equivMapOfInjective (Unitary.toUnits : unitary A →* Aˣ)
            Unitary.toUnits_injective).invFun) =
          fun y : H.map Unitary.toUnits ↦ ((y.1 : Aˣ) : A) := by
        ext y
        exact congrArg Units.val <| congrArg Subtype.val <|
          (H.equivMapOfInjective (Unitary.toUnits : unitary A →* Aˣ)
            Unitary.toUnits_injective).apply_symm_apply y
      rw [hcomp]; exact Units.continuous_val.comp continuous_subtype_val }

/-- **Proposition 5.1 (`ℍ[ℝ]ˣ` form)**: a subgroup `G ≤ ℍ[ℝ]ˣ` corresponds to a polarizing
subgroup of `unitary ℍ[ℝ]` if and only if `G` is compact and nonabelian. -/
theorem isPolarizing_quaternion_units_iff (G : Subgroup ℍ[ℝ]ˣ) :
    (∃ H : Subgroup (unitary ℍ[ℝ]),
      H.map (Unitary.toUnits : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ) = G ∧ IsPolarizing H) ↔
      CompactSpace G ∧ ¬ IsMulCommutative G := by
  constructor
  · rintro ⟨H, rfl, hH⟩
    obtain ⟨hcompH, hnoncommH⟩ := (isPolarizing_quaternion_unitary_iff H).mp hH
    let φ := unitsMapEquiv H
    exact ⟨φ.toHomeomorph.compactSpace, fun _ ↦
      hnoncommH (φ.symm.surjective.isMulCommutative (f := φ.symm.toMonoidHom))⟩
  · rintro ⟨hcompG, hnoncommG⟩
    have hsub := subset_unitary_of_compact_subgroup_quaternion_units G
    let H : Subgroup (unitary ℍ[ℝ]) := G.comap Unitary.toUnits
    have hmap : H.map (Unitary.toUnits : unitary ℍ[ℝ] →* ℍ[ℝ]ˣ) = G := by
      ext g
      simp only [Subgroup.mem_map, Subgroup.mem_comap, H]
      refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hg ↦ ⟨⟨(g : ℍ[ℝ]), hsub g hg⟩, ?_, Units.ext rfl⟩⟩
      rw [show (Unitary.toUnits ⟨(g : ℍ[ℝ]), hsub g hg⟩ : ℍ[ℝ]ˣ) = g from Units.ext rfl]; exact hg
    refine ⟨H, hmap, (isPolarizing_quaternion_unitary_iff H).mpr ?_⟩
    let φ : H ≃ₜ* G := (unitsMapEquiv H).trans
      { Equiv.subtypeEquivRight (fun x ↦ by rw [hmap]) with
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact ⟨φ.symm.toHomeomorph.compactSpace,
      fun _ ↦ hnoncommG (φ.surjective.isMulCommutative (f := φ.toMonoidHom))⟩

/-- Conjugating a polarizing subgroup by a unitary element yields a polarizing subgroup. -/
theorem IsPolarizing.conj {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (c : unitary A) {G : Subgroup (unitary A)} (hG : IsPolarizing G) :
    IsPolarizing (G.map (MulAut.conj c).toMonoidHom) := by
  have hc1 : (c : A) * star (c : A) = 1 := (Unitary.mem_iff.mp c.2).2
  have hc2 : star (c : A) * (c : A) = 1 := (Unitary.mem_iff.mp c.2).1
  let e : A ≃⋆ₐ[ℝ] A :=
    { toFun := fun x ↦ (c : A) * x * star (c : A)
      invFun := fun y ↦ star (c : A) * y * (c : A)
      left_inv := fun x ↦ by
        dsimp only; simp only [mul_assoc, hc2, mul_one]; rw [← mul_assoc, hc2, one_mul]
      right_inv := fun y ↦ by
        dsimp only; simp only [mul_assoc, hc1, mul_one]; rw [← mul_assoc, hc1, one_mul]
      map_mul' := fun x y ↦ by
        simp only [mul_assoc]
        rw [← mul_assoc (star (c : A)) (c : A) (y * star (c : A)), hc2, one_mul]
      map_add' := fun x y ↦ by simp only [mul_add, add_mul]
      map_smul' := fun r x ↦ by simp only [mul_smul_comm, smul_mul_assoc]
      map_star' := fun x ↦ by simp only [star_mul, star_star, mul_assoc] }
  have heq : (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom =
      (MulAut.conj c).toMonoidHom := MonoidHom.ext fun g ↦ Subtype.ext <| by
    change ((unitaryContinuousMulEquiv e g : unitary A) : A) =
      ((MulAut.conj c g : unitary A) : A)
    rw [coe_unitaryContinuousMulEquiv_apply]
    simp [e, MulAut.conj_apply, ← Unitary.coe_star, Unitary.star_eq_inv]
  exact heq ▸ hG.map e

end Prop51

/-! ### 2. Axis–angle unit quaternions and Proposition 5.2 subgroup families -/

section TableGroups

/-- Axis–angle element `Quaternion.axisAngleQuat u θ` bundled inside `unitary ℍ[ℝ]`. -/
noncomputable def axisAngleUnit (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    unitary ℍ[ℝ] :=
  ⟨Quaternion.axisAngleQuat u θ,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (Quaternion.normSq_axisAngleQuat hu θ)⟩

theorem axisAngleUnit_def (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    axisAngleUnit u hu θ = ⟨Quaternion.axisAngleQuat u θ,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (Quaternion.normSq_axisAngleQuat hu θ)⟩ :=
  (rfl)

@[simp]
theorem coe_axisAngleUnit (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    (axisAngleUnit u hu θ : ℍ[ℝ]) = Quaternion.axisAngleQuat u θ :=
  (rfl)

@[simp]
theorem axisAngleUnit_zero (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    axisAngleUnit u hu 0 = 1 :=
  Subtype.ext (Quaternion.axisAngleQuat_zero u)

theorem axisAngleUnit_add (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ₁ θ₂ : ℝ) :
    axisAngleUnit u hu θ₁ * axisAngleUnit u hu θ₂ = axisAngleUnit u hu (θ₁ + θ₂) :=
  Subtype.ext (Quaternion.axisAngleQuat_add hu θ₁ θ₂)

theorem axisAngleUnit_inv (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) :
    (axisAngleUnit u hu θ)⁻¹ = axisAngleUnit u hu (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [axisAngleUnit_add, add_neg_cancel, axisAngleUnit_zero])

theorem axisAngleUnit_zpow (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ) (k : ℤ) :
    axisAngleUnit u hu θ ^ k = axisAngleUnit u hu ((k : ℝ) * θ) := by
  have hnpow : ∀ n : ℕ, axisAngleUnit u hu θ ^ n = axisAngleUnit u hu ((n : ℝ) * θ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, axisAngleUnit_add, Nat.cast_succ]; congr 1; ring
  cases k with
  | ofNat n => simpa using hnpow n
  | negSucc n =>
    rw [zpow_negSucc, hnpow (n + 1), axisAngleUnit_inv, Int.cast_negSucc]
    congr 1; push_cast; ring

theorem rotateVec_axisAngleUnit (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec (axisAngleUnit u hu θ : ℍ[ℝ]) v =
      Real.cos (2 * θ) • v +
        Real.sin (2 * θ) • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) +
        (1 - Real.cos (2 * θ)) • (⟪u, v⟫ • u) := by
  rw [coe_axisAngleUnit, Quaternion.rotateVec_axisAngleQuat hu θ v]

theorem mul_axisAngleUnit_mul_inv (c : unitary ℍ[ℝ]) (u : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (θ : ℝ) :
    c * axisAngleUnit u hu θ * c⁻¹ =
      axisAngleUnit (Quaternion.rotateVec (c : ℍ[ℝ]) u)
        (by rw [Quaternion.norm_rotateVec (Quaternion.normSq_coe_unitary_eq_one c), hu]) θ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_axisAngleUnit, coe_axisAngleUnit,
    ← Unitary.star_eq_inv, Unitary.coe_star]
  exact Quaternion.mul_axisAngleQuat_mul_star (Quaternion.normSq_coe_unitary_eq_one c) u θ

private lemma exists_angle_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), x = Real.cos θ ∧ y = Real.sin θ := by
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hy_abs : |y| = Real.sqrt (1 - x ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x,
      ⟨Real.arccos_nonneg x, by linarith [Real.arccos_le_pi x, Real.pi_pos]⟩,
      (Real.cos_arccos hx1 hx2).symm, ?_⟩
    rw [Real.sin_arccos, ← hy_abs, abs_of_nonneg hy]
  · refine ⟨2 * Real.pi - Real.arccos x,
      ⟨by linarith [Real.arccos_le_pi x, Real.pi_pos], by linarith [Real.arccos_nonneg x]⟩,
      by rw [Real.cos_two_pi_sub, Real.cos_arccos hx1 hx2], ?_⟩
    rw [Real.sin_two_pi_sub, Real.sin_arccos, ← hy_abs, abs_of_neg (not_le.mp hy), neg_neg]

/-- The 1-dimensional `O(2)`-like subgroup (`\ref{eq-onedim}`) of `unitary ℍ[ℝ]`, consisting of
`cos θ + i sin θ` and `j cos φ + k sin φ`. -/
def o2LikeSubgroup : Subgroup (unitary ℍ[ℝ]) where
  carrier := {q | ((q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∨
    ((q : ℍ[ℝ]).re = 0 ∧ (q : ℍ[ℝ]).imI = 0)}
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' {p q} hp hq := by
    rcases hp with ⟨hpJ, hpK⟩ | ⟨hpR, hpI⟩ <;> rcases hq with ⟨hqJ, hqK⟩ | ⟨hqR, hqI⟩
    · exact Or.inl ⟨by simp [hpJ, hpK, hqJ, hqK], by simp [hpJ, hpK, hqJ, hqK]⟩
    · exact Or.inr ⟨by simp [hpJ, hpK, hqR, hqI], by simp [hpJ, hpK, hqR, hqI]⟩
    · exact Or.inr ⟨by simp [hpR, hpI, hqJ, hqK], by simp [hpR, hpI, hqJ, hqK]⟩
    · exact Or.inl ⟨by simp [hpR, hpI, hqR, hqI], by simp [hpR, hpI, hqR, hqI]⟩
  inv_mem' {q} hq := by
    rcases hq with ⟨hqJ, hqK⟩ | ⟨hqR, hqI⟩
    · exact Or.inl ⟨by simp [← Unitary.star_eq_inv, hqJ], by simp [← Unitary.star_eq_inv, hqK]⟩
    · exact Or.inr ⟨by simp [← Unitary.star_eq_inv, hqR], by simp [← Unitary.star_eq_inv, hqI]⟩

theorem o2LikeSubgroup_def :
    (o2LikeSubgroup : Set (unitary ℍ[ℝ])) =
      {q : unitary ℍ[ℝ] | ((q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∨
        ((q : ℍ[ℝ]).re = 0 ∧ (q : ℍ[ℝ]).imI = 0)} :=
  (rfl)

@[simp]
theorem mem_o2LikeSubgroup_iff {q : unitary ℍ[ℝ]} :
    q ∈ o2LikeSubgroup ↔
      ((q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∨
        ((q : ℍ[ℝ]).re = 0 ∧ (q : ℍ[ℝ]).imI = 0) :=
  Iff.rfl

/-- Exact match of `o2LikeSubgroup` with Equation `\ref{eq-onedim}`:
`{cos θ + i sin θ : 0 ≤ θ ≤ 2π} ∪ {j cos φ + k sin φ : 0 ≤ φ ≤ 2π}`. -/
theorem mem_o2LikeSubgroup_iff_trig {q : unitary ℍ[ℝ]} :
    q ∈ o2LikeSubgroup ↔
      (∃ θ ∈ Set.Icc 0 (2 * Real.pi), (q : ℍ[ℝ]) = ⟨Real.cos θ, Real.sin θ, 0, 0⟩) ∨
        (∃ φ ∈ Set.Icc 0 (2 * Real.pi), (q : ℍ[ℝ]) = ⟨0, 0, Real.cos φ, Real.sin φ⟩) := by
  constructor
  · intro hq
    rw [mem_o2LikeSubgroup_iff] at hq
    have hnorm := Quaternion.normSq_coe_unitary_eq_one q
    rw [Quaternion.normSq_def'] at hnorm
    rcases hq with ⟨hJ, hK⟩ | ⟨hR, hI⟩
    · obtain ⟨θ, hθ, h1, h2⟩ := exists_angle_of_sq_add_sq_eq_one (by simpa [hJ, hK] using hnorm)
      exact Or.inl ⟨θ, hθ, by ext <;> simp [h1, h2, hJ, hK]⟩
    · obtain ⟨φ, hφ, h1, h2⟩ := exists_angle_of_sq_add_sq_eq_one (by simpa [hR, hI] using hnorm)
      exact Or.inr ⟨φ, hφ, by ext <;> simp [h1, h2, hR, hI]⟩
  · rintro (⟨θ, -, hq⟩ | ⟨φ, -, hq⟩)
    · exact mem_o2LikeSubgroup_iff.mpr (Or.inl ⟨by simp [hq], by simp [hq]⟩)
    · exact mem_o2LikeSubgroup_iff.mpr (Or.inr ⟨by simp [hq], by simp [hq]⟩)

theorem isClosed_o2LikeSubgroup : IsClosed (o2LikeSubgroup : Set (unitary ℍ[ℝ])) := by
  have heq : (o2LikeSubgroup : Set (unitary ℍ[ℝ])) =
      (((fun q : unitary ℍ[ℝ] ↦ (q : ℍ[ℝ]).imJ) ⁻¹' {0}) ∩
        ((fun q : unitary ℍ[ℝ] ↦ (q : ℍ[ℝ]).imK) ⁻¹' {0})) ∪
      (((fun q : unitary ℍ[ℝ] ↦ (q : ℍ[ℝ]).re) ⁻¹' {0}) ∩
        ((fun q : unitary ℍ[ℝ] ↦ (q : ℍ[ℝ]).imI) ⁻¹' {0})) := by ext q; simp
  rw [heq]
  exact ((isClosed_singleton.preimage
      (Quaternion.continuous_imJ.comp continuous_subtype_val)).inter
    (isClosed_singleton.preimage
      (Quaternion.continuous_imK.comp continuous_subtype_val))).union
    ((isClosed_singleton.preimage (Quaternion.continuous_re.comp continuous_subtype_val)).inter
      (isClosed_singleton.preimage (Quaternion.continuous_imI.comp continuous_subtype_val)))

theorem compactSpace_o2LikeSubgroup : CompactSpace o2LikeSubgroup := by
  have _ : CompactSpace (unitary ℍ[ℝ]) := compactSpace_unitary_quaternion
  exact isCompact_iff_compactSpace.mp isClosed_o2LikeSubgroup.isCompact

theorem not_isMulCommutative_o2LikeSubgroup : ¬ IsMulCommutative o2LikeSubgroup := fun hcomm ↦ by
  have heq := congrArg (fun g : o2LikeSubgroup ↦ (g.1 : ℍ[ℝ]).imK)
    (hcomm.is_comm.comm ⟨Quaternion.unitI, mem_o2LikeSubgroup_iff.mpr (Or.inl ⟨by simp, by simp⟩)⟩
      ⟨Quaternion.unitJ, mem_o2LikeSubgroup_iff.mpr (Or.inr ⟨by simp, by simp⟩)⟩)
  change ((Quaternion.unitI : ℍ[ℝ]) * (Quaternion.unitJ : ℍ[ℝ])).imK =
    ((Quaternion.unitJ : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ])).imK at heq
  norm_num [Quaternion.imK_mul] at heq

theorem isPolarizing_o2LikeSubgroup : IsPolarizing o2LikeSubgroup :=
  (isPolarizing_quaternion_unitary_iff o2LikeSubgroup).mpr
    ⟨compactSpace_o2LikeSubgroup, not_isMulCommutative_o2LikeSubgroup⟩

theorem infinite_o2LikeSubgroup : Infinite o2LikeSubgroup := by
  let f : Set.Icc (0 : ℝ) Real.pi → o2LikeSubgroup := fun θ ↦
    ⟨⟨⟨Real.cos θ.1, Real.sin θ.1, 0, 0⟩, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
      (by simp only [Quaternion.normSq_def']; linarith [Real.cos_sq_add_sin_sq θ.1])⟩,
      mem_o2LikeSubgroup_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have _ : Infinite (Set.Icc (0 : ℝ) Real.pi) := Set.Icc.infinite Real.pi_pos
  exact Infinite.of_injective f fun a b hab ↦ Subtype.ext <| Real.injOn_cos a.2 b.2 <|
    congrArg (fun g : o2LikeSubgroup ↦ (g.1 : ℍ[ℝ]).re) hab

/-- The tetrahedral generator `ω = (-1 + i + j + k) / 2` from the Proposition 5.2 table. -/
noncomputable def paperOmega : unitary ℍ[ℝ] :=
  ⟨⟨(-1) / 2, 1 / 2, 1 / 2, 1 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by norm_num [Quaternion.normSq_def'])⟩

theorem paperOmega_def :
    paperOmega = ⟨⟨(-1) / 2, 1 / 2, 1 / 2, 1 / 2⟩,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by norm_num [Quaternion.normSq_def'])⟩ :=
  (rfl)

@[simp]
theorem coe_paperOmega : (paperOmega : ℍ[ℝ]) = ⟨(-1) / 2, 1 / 2, 1 / 2, 1 / 2⟩ := (rfl)

/-- Second generator `(j + k) / √2` of the binary octahedral group from the Prop. 5.2 table. -/
noncomputable def paperOctahedralGen : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])⟩

theorem paperOctahedralGen_def :
    paperOctahedralGen = ⟨⟨0, 0, Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
        simp only [Quaternion.normSq_def']
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])⟩ :=
  (rfl)

@[simp]
theorem coe_paperOctahedralGen :
    (paperOctahedralGen : ℍ[ℝ]) = ⟨0, 0, Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := (rfl)

/-- Second generator `(i / 2) + ((√5 - 1)/4) j + ((√5 + 1)/4) k` of the binary icosahedral group
from the Proposition 5.2 table. -/
noncomputable def paperIcosahedralGen : unitary ℍ[ℝ] :=
  ⟨⟨0, 1 / 2, (Real.sqrt 5 - 1) / 4, (Real.sqrt 5 + 1) / 4⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)])⟩

theorem paperIcosahedralGen_def :
    paperIcosahedralGen = ⟨⟨0, 1 / 2, (Real.sqrt 5 - 1) / 4, (Real.sqrt 5 + 1) / 4⟩,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
        simp only [Quaternion.normSq_def']
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)])⟩ :=
  (rfl)

@[simp]
theorem coe_paperIcosahedralGen :
    (paperIcosahedralGen : ℍ[ℝ]) = ⟨0, 1 / 2, (Real.sqrt 5 - 1) / 4, (Real.sqrt 5 + 1) / 4⟩ :=
  (rfl)

/-- Binary tetrahedral group `⟨ω, i⟩` from the Proposition 5.2 table. -/
noncomputable def paperBinaryTetrahedral : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {paperOmega, Quaternion.unitI}

theorem paperBinaryTetrahedral_def :
    paperBinaryTetrahedral = Subgroup.closure {paperOmega, Quaternion.unitI} := (rfl)

/-- Binary octahedral group `⟨ω, (j + k)/√2⟩` from the Proposition 5.2 table. -/
noncomputable def paperBinaryOctahedral : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {paperOmega, paperOctahedralGen}

theorem paperBinaryOctahedral_def :
    paperBinaryOctahedral = Subgroup.closure {paperOmega, paperOctahedralGen} := (rfl)

/-- Binary icosahedral group `⟨ω, (i/2) + ((√5-1)/4)j + ((√5+1)/4)k⟩` from the Prop. 5.2 table. -/
noncomputable def paperBinaryIcosahedral : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {paperOmega, paperIcosahedralGen}

theorem paperBinaryIcosahedral_def :
    paperBinaryIcosahedral = Subgroup.closure {paperOmega, paperIcosahedralGen} := (rfl)

/-- Binary dihedral group `⟨cos(π/n) + sin(π/n) i, j⟩` from the Proposition 5.2 table. -/
noncomputable def paperBinaryDihedral (n : ℕ) : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {Quaternion.binaryDihedralUnitaryRotation n, Quaternion.unitJ}

theorem paperBinaryDihedral_def (n : ℕ) :
    paperBinaryDihedral n =
      Subgroup.closure {Quaternion.binaryDihedralUnitaryRotation n, Quaternion.unitJ} := (rfl)

private lemma unitI_eq_rot2 :
    Quaternion.unitI = Quaternion.binaryDihedralUnitaryRotation 2 := by
  ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma unitI_mem_dihedral2 :
    Quaternion.unitI ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
  unitI_eq_rot2 ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2

private lemma unitK_mem_dihedral2 :
    Quaternion.unitK ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
  rw [show Quaternion.unitK = Quaternion.unitI * Quaternion.unitJ by ext <;> simp]
  exact mul_mem unitI_mem_dihedral2 (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma unitI_mem_tet : Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup unitI_mem_dihedral2

private lemma unitJ_mem_tet : Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma unitK_mem_tet : Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup unitK_mem_dihedral2

private lemma mem_binaryDihedral_two_coords {u : unitary ℍ[ℝ]}
    (hu : u ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
    (u : ℍ[ℝ]).re ∈ ({-1, 0, 1} : Set ℝ) ∧ (u : ℍ[ℝ]).imI ∈ ({-1, 0, 1} : Set ℝ) ∧
      (u : ℍ[ℝ]).imJ ∈ ({-1, 0, 1} : Set ℝ) ∧ (u : ℍ[ℝ]).imK ∈ ({-1, 0, 1} : Set ℝ) := by
  have hneg_mem : ∀ {x : unitary ℍ[ℝ]}, x ∈ Quaternion.binaryDihedralUnitarySubgroup 2 →
      (-x : unitary ℍ[ℝ]) ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := fun {x} hx ↦ by
    rw [show (-x : unitary ℍ[ℝ]) = ⟨-1, neg_one_mem_unitary ℍ[ℝ]⟩ * x from
      Subtype.ext (by rw [Unitary.coe_neg, Submonoid.coe_mul]; simp)]
    exact mul_mem (Quaternion.neg_one_mem_binaryDihedralUnitarySubgroup 2) hx
  let hJ2 := Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2
  let q8 : Fin 8 → Quaternion.binaryDihedralUnitarySubgroup 2 :=
    ![1, ⟨-1, Quaternion.neg_one_mem_binaryDihedralUnitarySubgroup 2⟩,
      ⟨Quaternion.unitI, unitI_mem_dihedral2⟩, ⟨-Quaternion.unitI, hneg_mem unitI_mem_dihedral2⟩,
      ⟨Quaternion.unitJ, hJ2⟩, ⟨-Quaternion.unitJ, hneg_mem hJ2⟩,
      ⟨Quaternion.unitK, unitK_mem_dihedral2⟩, ⟨-Quaternion.unitK, hneg_mem unitK_mem_dihedral2⟩]
  let idxOf : ℍ[ℝ] → Fin 8 := fun q ↦
    if q.re = 1 then 0 else if q.re = -1 then 1 else
    if q.imI = 1 then 2 else if q.imI = -1 then 3 else
    if q.imJ = 1 then 4 else if q.imJ = -1 then 5 else if q.imK = 1 then 6 else 7
  have hleft : ∀ i : Fin 8, idxOf (q8 i : ℍ[ℝ]) = i := fun i ↦ by
    fin_cases i <;> simp [idxOf, q8, Unitary.coe_neg] <;> norm_num
  have hinj : Function.Injective q8 := fun a b hab ↦ by
    simpa [hleft] using congrArg (fun x : Quaternion.binaryDihedralUnitarySubgroup 2 ↦
      idxOf ((x : unitary ℍ[ℝ]) : ℍ[ℝ])) hab
  obtain ⟨idx, hidx⟩ := ((Fintype.bijective_iff_injective_and_card q8).mpr
    ⟨hinj, by simp [Quaternion.fintypeCard_binaryDihedralUnitarySubgroup]⟩).2 ⟨u, hu⟩
  rw [congrArg (fun x ↦ (x.1 : ℍ[ℝ])) hidx.symm]
  fin_cases idx <;> simp [q8, Unitary.coe_neg]

private lemma conj_q8_of_mem_tet {q : Quaternion.binaryTetrahedralSubgroup}
    {u : unitary ℍ[ℝ]} (hu : u ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
    q.1 * u * q.1⁻¹ ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
  rw [← Quaternion.map_ker_binaryTetrahedralCubicHom, Subgroup.mem_map] at hu ⊢
  rcases hu with ⟨u', hu', rfl⟩
  exact ⟨q * u' * q⁻¹, Quaternion.binaryTetrahedralCubicHom.normal_ker.conj_mem u' hu' q, by simp⟩

private lemma half_coords_of_mem_tet_re_neg_half
    (g : Quaternion.binaryTetrahedralSubgroup) (hre : (g.1 : ℍ[ℝ]).re = -1 / 2) :
    ((g.1 : ℍ[ℝ]).imI = 1 / 2 ∨ (g.1 : ℍ[ℝ]).imI = -1 / 2) ∧
      ((g.1 : ℍ[ℝ]).imJ = 1 / 2 ∨ (g.1 : ℍ[ℝ]).imJ = -1 / 2) ∧
      ((g.1 : ℍ[ℝ]).imK = 1 / 2 ∨ (g.1 : ℍ[ℝ]).imK = -1 / 2) := by
  have hnorm := Quaternion.normSq_coe_unitary_eq_one g.1
  rw [Quaternion.normSq_def', hre] at hnorm
  have hcI :=
    (mem_binaryDihedral_two_coords (conj_q8_of_mem_tet (q := g) unitI_mem_dihedral2)).2.1
  have hcJ := (mem_binaryDihedral_two_coords (conj_q8_of_mem_tet (q := g)
    (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2))).2.2.1
  have hcK := (mem_binaryDihedral_two_coords (conj_q8_of_mem_tet (q := g)
    unitK_mem_dihedral2)).2.2.2
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] at hcI hcJ hcK
  have hcoordI : ((g.1 : ℍ[ℝ]) * Quaternion.unitI * star (g.1 : ℍ[ℝ])).imI =
      2 * (g.1 : ℍ[ℝ]).imI ^ 2 - 1 / 2 := by simp; nlinarith
  have hcoordJ : ((g.1 : ℍ[ℝ]) * Quaternion.unitJ * star (g.1 : ℍ[ℝ])).imJ =
      2 * (g.1 : ℍ[ℝ]).imJ ^ 2 - 1 / 2 := by simp; nlinarith
  have hcoordK : ((g.1 : ℍ[ℝ]) * Quaternion.unitK * star (g.1 : ℍ[ℝ])).imK =
      2 * (g.1 : ℍ[ℝ]).imK ^ 2 - 1 / 2 := by simp; nlinarith
  rw [hcoordI] at hcI; rw [hcoordJ] at hcJ; rw [hcoordK] at hcK
  have hsq_half : ∀ {a x : ℝ}, 2 * a ^ 2 - 1 / 2 = x → x ∈ ({-1, 0, 1} : Set ℝ) →
      a ^ 2 = 1 / 4 ∨ a ^ 2 = 3 / 4 := fun {a _} hax hx ↦ by
    rcases hx with rfl | rfl | rfl
    · exfalso; nlinarith [sq_nonneg a]
    · left; linarith
    · right; linarith
  rcases hsq_half rfl hcI with hi | hi <;> rcases hsq_half rfl hcJ with hj | hj <;>
    rcases hsq_half rfl hcK with hk | hk
  · have hpm : ∀ a : ℝ, a ^ 2 = 1 / 4 → a = 1 / 2 ∨ a = -1 / 2 := fun a ha ↦ by
      rcases eq_or_eq_neg_of_sq_eq_sq a (1 / 2 : ℝ) (by norm_num; linarith) with h | h <;>
        [left; right] <;> linarith
    exact ⟨hpm _ hi, hpm _ hj, hpm _ hk⟩
  all_goals
    exfalso; nlinarith [sq_nonneg (g.1 : ℍ[ℝ]).imI, sq_nonneg (g.1 : ℍ[ℝ]).imJ,
      sq_nonneg (g.1 : ℍ[ℝ]).imK]

private lemma paperOmega_mem_binaryTetrahedralSubgroup :
    paperOmega ∈ Quaternion.binaryTetrahedralSubgroup := by
  classical
  have hex : ∃ g : Quaternion.binaryTetrahedralSubgroup, (g.1 : ℍ[ℝ]).re = -1 / 2 := by
    by_contra! hne
    have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re
      (fun r : ℝ ↦ if r = -1 / 2 then (1 : ℕ) else 0)
    have h0 : ∑ g : Quaternion.binaryTetrahedralSubgroup,
        (if (g.1 : ℍ[ℝ]).re = -1 / 2 then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hne g)
    rw [h0] at hsum; norm_num at hsum
  obtain ⟨g, hr⟩ := hex
  obtain ⟨hi, hj, hk⟩ := half_coords_of_mem_tet_re_neg_half g hr
  have hc1 : ∀ u ∈ Quaternion.binaryTetrahedralSubgroup,
      (u : ℍ[ℝ]) * (g.1 : ℍ[ℝ]) * star (u : ℍ[ℝ]) = (paperOmega : ℍ[ℝ]) →
      paperOmega ∈ Quaternion.binaryTetrahedralSubgroup := fun u hu h ↦
    (show paperOmega = u * g.1 * u⁻¹ from Subtype.ext <| by
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]; exact h.symm) ▸
      mul_mem (mul_mem hu g.2) (inv_mem hu)
  have hc2 : ∀ u ∈ Quaternion.binaryTetrahedralSubgroup,
      (u : ℍ[ℝ]) * star (g.1 : ℍ[ℝ]) * star (u : ℍ[ℝ]) = (paperOmega : ℍ[ℝ]) →
      paperOmega ∈ Quaternion.binaryTetrahedralSubgroup := fun u hu h ↦
    (show paperOmega = u * g.1⁻¹ * u⁻¹ from Subtype.ext <| by
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]; exact h.symm) ▸
      mul_mem (mul_mem hu (inv_mem g.2)) (inv_mem hu)
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk with hk | hk
  · exact (show paperOmega = g.1 from Subtype.ext <| by ext <;> simp [hr, hi, hj, hk]) ▸ g.2
  · exact hc2 _ unitK_mem_tet
      (by ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hr, hi, hj, hk]; norm_num))
  · exact hc2 _ unitJ_mem_tet
      (by ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hr, hi, hj, hk]; norm_num))
  · exact hc1 _ unitI_mem_tet
      (by ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hr, hi, hj, hk]; norm_num))
  · exact hc2 _ unitI_mem_tet
      (by ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hr, hi, hj, hk]; norm_num))
  · exact hc1 _ unitJ_mem_tet
      (by ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hr, hi, hj, hk]; norm_num))
  · exact hc1 _ unitK_mem_tet
      (by ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hr, hi, hj, hk]; norm_num))
  · exact (show paperOmega = g.1⁻¹ from Subtype.ext <| by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> first | (simp [hr, hi, hj, hk]; done) | (simp [hi, hj, hk]; norm_num)) ▸
      inv_mem g.2

/-- `paperBinaryTetrahedral` equals `Quaternion.binaryTetrahedralSubgroup`. -/
theorem paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup :
    paperBinaryTetrahedral = Quaternion.binaryTetrahedralSubgroup := by
  have hle : paperBinaryTetrahedral ≤ Quaternion.binaryTetrahedralSubgroup := by
    rw [paperBinaryTetrahedral_def, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨paperOmega_mem_binaryTetrahedralSubgroup, unitI_mem_tet⟩
  refine le_antisymm hle ?_
  have hw : paperOmega ∈ paperBinaryTetrahedral := Subgroup.subset_closure (by simp)
  have hI : Quaternion.unitI ∈ paperBinaryTetrahedral := Subgroup.subset_closure (by simp)
  have hK : Quaternion.unitK ∈ paperBinaryTetrahedral := by
    rw [show Quaternion.unitK = paperOmega * Quaternion.unitI * paperOmega⁻¹ by
      apply Subtype.ext; simp_rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> (simp; norm_num)]
    exact mul_mem (mul_mem hw hI) (inv_mem hw)
  have hJ : Quaternion.unitJ ∈ paperBinaryTetrahedral := by
    rw [show Quaternion.unitJ = Quaternion.unitK * Quaternion.unitI by ext <;> simp]
    exact mul_mem hK hI
  have hq8_le : Quaternion.binaryDihedralUnitarySubgroup 2 ≤ paperBinaryTetrahedral := by
    rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2, Subgroup.closure_le,
      Set.insert_subset_iff, Set.singleton_subset_iff, ← unitI_eq_rot2]
    exact ⟨hI, hJ⟩
  let T := Quaternion.binaryTetrahedralSubgroup
  let K : Subgroup T := paperBinaryTetrahedral.subgroupOf T
  let Q : Subgroup T := (Quaternion.binaryDihedralUnitarySubgroup 2).subgroupOf T
  have hQK : Q ≤ K := fun _ hx ↦ hq8_le hx
  have hcardQ : Nat.card Q = 8 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup).toEquiv,
      Quaternion.natCard_binaryDihedralUnitarySubgroup 2]
  have hcardT : Nat.card T = 24 := Quaternion.natCard_binaryTetrahedralSubgroup
  have hdvd1 : 8 ∣ Nat.card K := hcardQ ▸ Subgroup.card_dvd_of_le hQK
  have hdvd2 : Nat.card K ∣ 24 := hcardT ▸ Subgroup.card_subgroup_dvd_card K
  have hneQK : Q ≠ K := fun heq ↦ by
    have hre := (mem_binaryDihedral_two_coords
      ((heq ▸ hw : (⟨paperOmega, paperOmega_mem_binaryTetrahedralSubgroup⟩ : T) ∈ Q))).1
    simp [coe_paperOmega] at hre; norm_num at hre
  have hcardK : Nat.card K = 24 := by
    rcases hdvd1 with ⟨m, hm⟩
    have hpos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hm; exact Nat.card_pos.ne' hm
    have hle3 : m ≤ 3 := Nat.le_of_dvd (by decide)
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp (hm ▸ hdvd2))
    have h1 : m ≠ 1 := fun h1 ↦ hneQK <| Subgroup.eq_of_le_of_card_ge hQK (by omega)
    have h2 : m ≠ 2 := fun h2 ↦ by rw [h2] at hm; exact absurd (hm ▸ hdvd2) (by decide)
    rw [hm, show m = 3 by omega]
  intro x hx
  exact ((Subgroup.eq_top_of_card_eq K (hcardK.trans hcardT.symm)) ▸ Subgroup.mem_top _ :
    (⟨x, hx⟩ : T) ∈ K)

theorem finite_paperBinaryTetrahedral : Finite paperBinaryTetrahedral := by
  rw [paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup]; infer_instance

theorem compactSpace_paperBinaryTetrahedral : CompactSpace paperBinaryTetrahedral :=
  @Finite.compactSpace _ _ finite_paperBinaryTetrahedral

theorem not_isMulCommutative_paperBinaryTetrahedral :
    ¬ IsMulCommutative paperBinaryTetrahedral := fun hcomm ↦ by
  have heq := congrArg (fun g : paperBinaryTetrahedral ↦ (g.1 : ℍ[ℝ]).imJ)
    (hcomm.is_comm.comm ⟨paperOmega, Subgroup.subset_closure (by simp)⟩
      ⟨Quaternion.unitI, Subgroup.subset_closure (by simp)⟩)
  change ((paperOmega : ℍ[ℝ]) * (Quaternion.unitI : ℍ[ℝ])).imJ =
    ((Quaternion.unitI : ℍ[ℝ]) * (paperOmega : ℍ[ℝ])).imJ at heq
  norm_num [Quaternion.imJ_mul] at heq

theorem isPolarizing_paperBinaryTetrahedral : IsPolarizing paperBinaryTetrahedral :=
  (isPolarizing_quaternion_unitary_iff paperBinaryTetrahedral).mpr
    ⟨compactSpace_paperBinaryTetrahedral, not_isMulCommutative_paperBinaryTetrahedral⟩

private lemma paperOctahedralGen_mul_octahedralGen_inv :
    paperOctahedralGen * Quaternion.octahedralGen⁻¹ = Quaternion.unitK := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Subtype.ext; rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext <;> first
    | (simp [coe_paperOctahedralGen, Quaternion.coe_octahedralGen]; done)
    | (simp [coe_paperOctahedralGen, Quaternion.coe_octahedralGen]; nlinarith)

/-- `paperBinaryOctahedral` equals `Quaternion.binaryOctahedralSubgroup`. -/
theorem paperBinaryOctahedral_eq_binaryOctahedralSubgroup :
    paperBinaryOctahedral = Quaternion.binaryOctahedralSubgroup := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmemO : paperOctahedralGen ∈ Quaternion.binaryOctahedralSubgroup := by
    rw [Quaternion.mem_binaryOctahedralSubgroup_iff, paperOctahedralGen_mul_octahedralGen_inv]
    exact Or.inr unitK_mem_tet
  have hle : paperBinaryOctahedral ≤ Quaternion.binaryOctahedralSubgroup := by
    rw [paperBinaryOctahedral_def, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
      paperOmega_mem_binaryTetrahedralSubgroup, hmemO⟩
  refine le_antisymm hle ?_
  have hw : paperOmega ∈ paperBinaryOctahedral := Subgroup.subset_closure (by simp)
  have hs : paperOctahedralGen ∈ paperBinaryOctahedral := Subgroup.subset_closure (by simp)
  have hneg : (-1 : unitary ℍ[ℝ]) ∈ paperBinaryOctahedral := by
    rw [show (-1 : unitary ℍ[ℝ]) = paperOctahedralGen ^ 2 by
      apply Subtype.ext; rw [sq, Submonoid.coe_mul]
      ext <;> first
        | (simp [coe_paperOctahedralGen, Unitary.coe_neg]; done)
        | (simp [coe_paperOctahedralGen, Unitary.coe_neg]; nlinarith)]
    exact pow_mem hs 2
  have hJ : Quaternion.unitJ ∈ paperBinaryOctahedral := by
    have hnegJ : -Quaternion.unitJ ∈ paperBinaryOctahedral := by
      rw [show -Quaternion.unitJ =
          paperOmega * (paperOctahedralGen * paperOmega * paperOctahedralGen⁻¹) by
        apply Subtype.ext; simp_rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> first
          | (simp [coe_paperOmega, coe_paperOctahedralGen, Unitary.coe_neg]; done)
          | (simp [coe_paperOmega, coe_paperOctahedralGen, Unitary.coe_neg]; nlinarith)]
      exact mul_mem hw (mul_mem (mul_mem hs hw) (inv_mem hs))
    simpa using mul_mem hneg hnegJ
  have hI : Quaternion.unitI ∈ paperBinaryOctahedral := by
    rw [show Quaternion.unitI = paperOmega * Quaternion.unitJ * paperOmega⁻¹ by
      apply Subtype.ext; simp_rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> (simp; norm_num)]
    exact mul_mem (mul_mem hw hJ) (inv_mem hw)
  have htet_le : Quaternion.binaryTetrahedralSubgroup ≤ paperBinaryOctahedral := by
    rw [← paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup, paperBinaryTetrahedral_def,
      Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hw, hI⟩
  let O := Quaternion.binaryOctahedralSubgroup
  let K : Subgroup O := paperBinaryOctahedral.subgroupOf O
  let T : Subgroup O := Quaternion.binaryTetrahedralSubgroup.subgroupOf O
  have hTK : T ≤ K := fun _ hx ↦ htet_le hx
  have hcardT : Nat.card T = 24 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup).toEquiv,
      Quaternion.natCard_binaryTetrahedralSubgroup]
  have hcardO : Nat.card O = 48 := Quaternion.natCard_binaryOctahedralSubgroup
  have hdvd1 : 24 ∣ Nat.card K := hcardT ▸ Subgroup.card_dvd_of_le hTK
  have hdvd2 : Nat.card K ∣ 48 := hcardO ▸ Subgroup.card_subgroup_dvd_card K
  have hnot_tet : paperOctahedralGen ∉ Quaternion.binaryTetrahedralSubgroup := fun hmem ↦
    Quaternion.octahedralGen_notMem_binaryTetrahedralSubgroup <| by
      rw [show Quaternion.octahedralGen = Quaternion.unitK⁻¹ * paperOctahedralGen by
        rw [← paperOctahedralGen_mul_octahedralGen_inv]; group]
      exact mul_mem (inv_mem unitK_mem_tet) hmem
  have hneTK : T ≠ K := fun heq ↦ hnot_tet (heq ▸ hs : (⟨paperOctahedralGen, hmemO⟩ : O) ∈ T)
  have hcardK : Nat.card K = 48 := by
    rcases hdvd1 with ⟨m, hm⟩
    have hpos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hm; exact Nat.card_pos.ne' hm
    have hle2 : m ≤ 2 := Nat.le_of_dvd (by decide)
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 24)).mp (hm ▸ hdvd2))
    have h1 : m ≠ 1 := fun h1 ↦ hneTK <| Subgroup.eq_of_le_of_card_ge hTK (by omega)
    rw [hm, show m = 2 by omega]
  intro x hx
  exact ((Subgroup.eq_top_of_card_eq K (hcardK.trans hcardO.symm)) ▸ Subgroup.mem_top _ :
    (⟨x, hx⟩ : O) ∈ K)

theorem finite_paperBinaryOctahedral : Finite paperBinaryOctahedral := by
  rw [paperBinaryOctahedral_eq_binaryOctahedralSubgroup]; infer_instance

theorem compactSpace_paperBinaryOctahedral : CompactSpace paperBinaryOctahedral :=
  @Finite.compactSpace _ _ finite_paperBinaryOctahedral

theorem not_isMulCommutative_paperBinaryOctahedral :
    ¬ IsMulCommutative paperBinaryOctahedral := fun hcomm ↦ by
  have heq := congrArg (fun g : paperBinaryOctahedral ↦ (g.1 : ℍ[ℝ]).imJ)
    (hcomm.is_comm.comm ⟨paperOmega, Subgroup.subset_closure (by simp)⟩
      ⟨paperOctahedralGen, Subgroup.subset_closure (by simp)⟩)
  change ((paperOmega : ℍ[ℝ]) * (paperOctahedralGen : ℍ[ℝ])).imJ =
    ((paperOctahedralGen : ℍ[ℝ]) * (paperOmega : ℍ[ℝ])).imJ at heq
  simp only [Quaternion.imJ_mul, coe_paperOmega, coe_paperOctahedralGen] at heq
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

theorem isPolarizing_paperBinaryOctahedral : IsPolarizing paperBinaryOctahedral :=
  (isPolarizing_quaternion_unitary_iff paperBinaryOctahedral).mpr
    ⟨compactSpace_paperBinaryOctahedral, not_isMulCommutative_paperBinaryOctahedral⟩

private noncomputable def icoConjUnit : unitary ℍ[ℝ] :=
  ⟨⟨0, Real.sqrt 2 / 2, 0, -Real.sqrt 2 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])⟩

private lemma icoConj_paperOmega :
    icoConjUnit⁻¹ * paperOmega * icoConjUnit = paperOmega⁻¹ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Subtype.ext; simp_rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext <;> (simp [icoConjUnit]; nlinarith)

private lemma icoConj_paperIcosahedralGen :
    icoConjUnit⁻¹ * paperIcosahedralGen * icoConjUnit =
      paperOmega * Quaternion.icosahedralGen ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply Subtype.ext; simp_rw [sq, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext <;> simp only [icoConjUnit, coe_paperIcosahedralGen, coe_paperOmega,
    Quaternion.coe_icosahedralGen, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] <;> ring_nf <;> simp only [hsq2, hsq5] <;> ring

/-- `paperBinaryIcosahedral` is conjugate in `unitary ℍ[ℝ]` to
`Quaternion.binaryIcosahedralSubgroup`. -/
theorem paperBinaryIcosahedral_eq_conj_binaryIcosahedralSubgroup :
    ∃ c : unitary ℍ[ℝ],
      paperBinaryIcosahedral =
        Quaternion.binaryIcosahedralSubgroup.map (MulAut.conj c).toMonoidHom := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨icoConjUnit, ?_⟩
  have hw : paperOmega ∈ paperBinaryIcosahedral := Subgroup.subset_closure (by simp)
  have hg : paperIcosahedralGen ∈ paperBinaryIcosahedral := Subgroup.subset_closure (by simp)
  have hsub1 : paperBinaryIcosahedral.map (MulAut.conj icoConjUnit⁻¹).toMonoidHom ≤
      Quaternion.binaryIcosahedralSubgroup := by
    rw [paperBinaryIcosahedral_def, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change icoConjUnit⁻¹ * paperOmega * (icoConjUnit⁻¹)⁻¹ ∈ Quaternion.binaryIcosahedralSubgroup
      rw [inv_inv, icoConj_paperOmega]
      exact inv_mem (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup
        paperOmega_mem_binaryTetrahedralSubgroup)
    · change icoConjUnit⁻¹ * paperIcosahedralGen * (icoConjUnit⁻¹)⁻¹ ∈
        Quaternion.binaryIcosahedralSubgroup
      rw [inv_inv, icoConj_paperIcosahedralGen]
      exact mul_mem (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup
        paperOmega_mem_binaryTetrahedralSubgroup)
        (pow_mem Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup 2)
  have hK : Quaternion.unitK ∈ paperBinaryIcosahedral := by
    have hk : Quaternion.unitK * paperIcosahedralGen ∈ paperBinaryIcosahedral := by
      rw [show Quaternion.unitK * paperIcosahedralGen =
          paperIcosahedralGen * paperOmega⁻¹ * paperIcosahedralGen * paperOmega by
        apply Subtype.ext; simp_rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> (simp [coe_paperIcosahedralGen]; nlinarith)]
      exact mul_mem (mul_mem (mul_mem hg (inv_mem hw)) hg) hw
    simpa using mul_mem hk (inv_mem hg)
  have hneg : (-1 : unitary ℍ[ℝ]) ∈ paperBinaryIcosahedral := by
    rw [show (-1 : unitary ℍ[ℝ]) = Quaternion.unitK ^ 2 by ext <;> simp [sq, Unitary.coe_neg]]
    exact pow_mem hK 2
  have hsub2 : Quaternion.binaryIcosahedralSubgroup ≤
      paperBinaryIcosahedral.map (MulAut.conj icoConjUnit⁻¹).toMonoidHom := by
    let H := paperBinaryIcosahedral.map (MulAut.conj icoConjUnit⁻¹).toMonoidHom
    have hconj_mem : ∀ x ∈ paperBinaryIcosahedral, icoConjUnit⁻¹ * x * icoConjUnit ∈ H :=
      fun x hx ↦ ⟨x, hx, by simp⟩
    have hw_H : paperOmega ∈ H := by
      rw [← inv_inv paperOmega]; exact inv_mem (icoConj_paperOmega ▸ hconj_mem paperOmega hw)
    have hI_H : Quaternion.unitI ∈ H := by
      have hico_unitK : icoConjUnit⁻¹ * Quaternion.unitK * icoConjUnit = -Quaternion.unitI := by
        apply Subtype.ext; simp_rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> first
          | (simp [icoConjUnit, Unitary.coe_neg]; done)
          | (simp [icoConjUnit, Unitary.coe_neg]; nlinarith)
      have hnegI : -Quaternion.unitI ∈ H := hico_unitK ▸ hconj_mem Quaternion.unitK hK
      have hneg_H : (-1 : unitary ℍ[ℝ]) ∈ H := by
        simpa [MulAut.conj_apply] using hconj_mem (-1) hneg
      simpa using mul_mem hneg_H hnegI
    have htet_H : Quaternion.binaryTetrahedralSubgroup ≤ H := by
      rw [← paperBinaryTetrahedral_eq_binaryTetrahedralSubgroup, paperBinaryTetrahedral_def,
        Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hw_H, hI_H⟩
    have hico2_H : Quaternion.icosahedralGen ^ 2 ∈ H := by
      rw [show Quaternion.icosahedralGen ^ 2 =
          paperOmega⁻¹ * (paperOmega * Quaternion.icosahedralGen ^ 2) by group]
      exact mul_mem (inv_mem hw_H)
        (icoConj_paperIcosahedralGen ▸ hconj_mem paperIcosahedralGen hg)
    have hico_H : Quaternion.icosahedralGen ∈ H := by
      have h6 : (Quaternion.icosahedralGen ^ 2) ^ 3 = Quaternion.icosahedralGen := by
        rw [← pow_mul, show 2 * 3 = 5 + 1 by decide, pow_succ,
          Quaternion.icosahedralGen_pow_five, one_mul]
      exact h6 ▸ pow_mem hico2_H 3
    intro q hq
    rw [Quaternion.mem_binaryIcosahedralSubgroup_iff] at hq
    rcases hq with ⟨t, ht, k, rfl⟩
    exact mul_mem (htet_H ht) (pow_mem hico_H k)
  have heq : paperBinaryIcosahedral.map (MulAut.conj icoConjUnit⁻¹).toMonoidHom =
      Quaternion.binaryIcosahedralSubgroup := le_antisymm hsub1 hsub2
  rw [← heq, Subgroup.map_map, show ((MulAut.conj icoConjUnit).toMonoidHom.comp
      (MulAut.conj icoConjUnit⁻¹).toMonoidHom) = MonoidHom.id _ from
    MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply]; group, Subgroup.map_id]

theorem finite_paperBinaryIcosahedral : Finite paperBinaryIcosahedral := by
  obtain ⟨c, hc⟩ := paperBinaryIcosahedral_eq_conj_binaryIcosahedralSubgroup
  rw [hc]
  exact Finite.of_equiv _ (Quaternion.binaryIcosahedralSubgroup.equivMapOfInjective
    (MulAut.conj c).toMonoidHom (MulAut.conj c).injective).toEquiv

theorem compactSpace_paperBinaryIcosahedral : CompactSpace paperBinaryIcosahedral :=
  @Finite.compactSpace _ _ finite_paperBinaryIcosahedral

theorem not_isMulCommutative_paperBinaryIcosahedral :
    ¬ IsMulCommutative paperBinaryIcosahedral := fun hcomm ↦ by
  have heq := congrArg (fun g : paperBinaryIcosahedral ↦ (g.1 : ℍ[ℝ]).imI)
    (hcomm.is_comm.comm ⟨paperOmega, Subgroup.subset_closure (by simp)⟩
      ⟨paperIcosahedralGen, Subgroup.subset_closure (by simp)⟩)
  change ((paperOmega : ℍ[ℝ]) * (paperIcosahedralGen : ℍ[ℝ])).imI =
    ((paperIcosahedralGen : ℍ[ℝ]) * (paperOmega : ℍ[ℝ])).imI at heq
  simp only [Quaternion.imI_mul, coe_paperOmega, coe_paperIcosahedralGen] at heq
  linarith

theorem isPolarizing_paperBinaryIcosahedral : IsPolarizing paperBinaryIcosahedral :=
  (isPolarizing_quaternion_unitary_iff paperBinaryIcosahedral).mpr
    ⟨compactSpace_paperBinaryIcosahedral, not_isMulCommutative_paperBinaryIcosahedral⟩

/-- For `n ≠ 0`, `paperBinaryDihedral n` equals `Quaternion.binaryDihedralUnitarySubgroup n`. -/
theorem paperBinaryDihedral_eq_binaryDihedralUnitarySubgroup (n : ℕ) [NeZero n] :
    paperBinaryDihedral n = Quaternion.binaryDihedralUnitarySubgroup n := by
  rw [paperBinaryDihedral_def, Quaternion.binaryDihedralUnitarySubgroup_eq_closure]

theorem finite_paperBinaryDihedral {n : ℕ} (hn : n ≠ 0) : Finite (paperBinaryDihedral n) := by
  have : NeZero n := ⟨hn⟩
  rw [paperBinaryDihedral_eq_binaryDihedralUnitarySubgroup]; infer_instance

theorem compactSpace_paperBinaryDihedral {n : ℕ} (hn : n ≠ 0) :
    CompactSpace (paperBinaryDihedral n) :=
  @Finite.compactSpace _ _ (finite_paperBinaryDihedral hn)

theorem not_isMulCommutative_paperBinaryDihedral {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsMulCommutative (paperBinaryDihedral n) := fun hcomm ↦ by
  have heq := congrArg (fun g : paperBinaryDihedral n ↦ (g.1 : ℍ[ℝ]).imK)
    (hcomm.is_comm.comm
      ⟨Quaternion.binaryDihedralUnitaryRotation n, Subgroup.subset_closure (by simp)⟩
      ⟨Quaternion.unitJ, Subgroup.subset_closure (by simp)⟩)
  change ((Quaternion.binaryDihedralUnitaryRotation n : ℍ[ℝ]) *
      (Quaternion.unitJ : ℍ[ℝ])).imK =
    ((Quaternion.unitJ : ℍ[ℝ]) * (Quaternion.binaryDihedralUnitaryRotation n : ℍ[ℝ])).imK at heq
  simp only [Quaternion.imK_mul, Quaternion.coe_binaryDihedralUnitaryRotation,
    Quaternion.coe_unitJ] at heq
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
  have hlt : Real.pi / n < Real.pi := (div_lt_iff₀ (by positivity)).mpr <| by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]

theorem isPolarizing_paperBinaryDihedral {n : ℕ} (hn : 2 ≤ n) :
    IsPolarizing (paperBinaryDihedral n) :=
  (isPolarizing_quaternion_unitary_iff (paperBinaryDihedral n)).mpr
    ⟨compactSpace_paperBinaryDihedral (by omega), not_isMulCommutative_paperBinaryDihedral hn⟩

end TableGroups

/-! ### 3. Infinite closed subgroups of `unitary ℍ[ℝ]` (`\ref{prop-quaternions}`, parts 1–2) -/

section InfiniteClassification

private lemma abs_re_le_norm (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
  have hsq : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  exact abs_le.mpr ⟨by nlinarith [norm_nonneg q], by nlinarith [norm_nonneg q]⟩

private lemma normSq_eq_re_sq_add_norm_vecPart (q : ℍ[ℝ]) :
    Quaternion.normSq q = q.re ^ 2 + ‖q.vecPart‖ ^ 2 := by
  simpa [Quaternion.mkVec_re_vecPart] using Quaternion.normSq_mkVec q.re q.vecPart

private lemma eq_axisAngleUnit_arccos {q : unitary ℍ[ℝ]} (hv : (q : ℍ[ℝ]).vecPart ≠ 0) :
    ∃ hu : ‖‖(q : ℍ[ℝ]).vecPart‖⁻¹ • (q : ℍ[ℝ]).vecPart‖ = 1,
      q = axisAngleUnit (‖(q : ℍ[ℝ]).vecPart‖⁻¹ • (q : ℍ[ℝ]).vecPart) hu
        (Real.arccos (q : ℍ[ℝ]).re) := by
  have hnv : ‖(q : ℍ[ℝ]).vecPart‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖‖(q : ℍ[ℝ]).vecPart‖⁻¹ • (q : ℍ[ℝ]).vecPart‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnv]
  have hnorm : (q : ℍ[ℝ]).re ^ 2 + ‖(q : ℍ[ℝ]).vecPart‖ ^ 2 = 1 := by
    rw [← normSq_eq_re_sq_add_norm_vecPart, Quaternion.normSq_coe_unitary_eq_one]
  have hre_le : -1 ≤ (q : ℍ[ℝ]).re ∧ (q : ℍ[ℝ]).re ≤ 1 :=
    ⟨by nlinarith [sq_nonneg ‖(q : ℍ[ℝ]).vecPart‖],
      by nlinarith [sq_nonneg ‖(q : ℍ[ℝ]).vecPart‖]⟩
  refine ⟨hu, Subtype.ext ?_⟩
  rw [coe_axisAngleUnit, Quaternion.axisAngleQuat_def, Real.cos_arccos hre_le.1 hre_le.2,
    Real.sin_arccos, show 1 - (q : ℍ[ℝ]).re ^ 2 = ‖(q : ℍ[ℝ]).vecPart‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _), smul_smul, mul_inv_cancel₀ hnv, one_smul,
    Quaternion.mkVec_re_vecPart]

/-- Every infinite compact subgroup `G ≤ unitary ℍ[ℝ]` contains a full one-parameter circle
subgroup `{axisAngleUnit u hu θ | θ : ℝ}` about some unit axis `u ∈ S²`. -/
theorem exists_axisAngleCircle_le_of_infinite_compact (G : Subgroup (unitary ℍ[ℝ]))
    [CompactSpace G] [Infinite G] :
    ∃ (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1),
      ∀ θ : ℝ, axisAngleUnit u hu θ ∈ G := by
  have _ : IsTopologicalGroup (unitary ℍ[ℝ]) := isTopologicalGroup_unitary ℍ[ℝ]
  have hG_closed : IsClosed (G : Set (unitary ℍ[ℝ])) := by
    simpa using ((isCompact_univ (X := G)).image continuous_subtype_val).isClosed
  have hnoniso : ∀ n : ℕ, ∃ g ∈ G, g ≠ 1 ∧ dist (g : ℍ[ℝ]) 1 < 1 / ((n : ℝ) + 2) := fun n ↦ by
    by_contra! hnone
    have hopen : ∀ h : G, IsOpen ({h} : Set G) := fun h ↦ by
      let φ : G → ℝ := fun g ↦ dist ((h⁻¹ * g : G) : ℍ[ℝ]) (1 : ℍ[ℝ])
      have hφ : Continuous φ := (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_const.mul continuous_id))).dist continuous_const
      have heq : ({h} : Set G) = φ ⁻¹' Set.Iio (1 / ((n : ℝ) + 2)) := by
        ext g
        simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Iio, φ]
        refine ⟨fun hgf ↦ by
          subst hgf; simp only [inv_mul_cancel, OneMemClass.coe_one, dist_self]; positivity,
          fun hlt ↦ by_contra fun hne ↦ absurd (hnone (h⁻¹ * g).1 (h⁻¹ * g).2
            (fun h1 ↦ hne (eq_of_inv_mul_eq_one (Subtype.ext h1)).symm)) (not_le_of_gt hlt)⟩
      exact heq ▸ isOpen_Iio.preimage hφ
    obtain ⟨t, ht⟩ := (isCompact_univ (X := G)).elim_finite_subcover
      (fun h : G ↦ ({h} : Set G)) hopen (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, Set.mem_singleton g⟩)
    exact Set.infinite_univ.not_finite
      ((t.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset ht)
  choose g hg_mem hg_ne hg_dist using hnoniso
  have hnorm : ∀ n : ℕ, (g n : ℍ[ℝ]).re ^ 2 + ‖(g n : ℍ[ℝ]).vecPart‖ ^ 2 = 1 := fun n ↦ by
    rw [← normSq_eq_re_sq_add_norm_vecPart, Quaternion.normSq_coe_unitary_eq_one]
  have hdiff : ∀ n : ℕ, |(g n : ℍ[ℝ]).re - 1| ≤ dist (g n : ℍ[ℝ]) 1 := fun n ↦ by
    rw [dist_eq_norm]; simpa using abs_re_le_norm ((g n : ℍ[ℝ]) - 1)
  have hv_ne : ∀ n : ℕ, (g n : ℍ[ℝ]).vecPart ≠ 0 := fun n hv0 ↦ by
    have h12 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hre_gt : (1 : ℝ) / 2 < (g n : ℍ[ℝ]).re := by
      linarith [(abs_lt.mp ((hdiff n).trans_lt (hg_dist n))).1]
    have hn := hnorm n
    rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero] at hn
    rcases sq_eq_one_iff.mp hn with hre1 | hre1
    · exact hg_ne n (Subtype.ext <| by
        rw [← Quaternion.mkVec_re_vecPart (g n : ℍ[ℝ]), hre1, hv0]
        ext <;> simp [Quaternion.mkVec_def])
    · linarith
  let uSeq : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun n ↦ ‖(g n : ℍ[ℝ]).vecPart‖⁻¹ • (g n : ℍ[ℝ]).vecPart
  let θSeq : ℕ → ℝ := fun n ↦ Real.arccos (g n : ℍ[ℝ]).re
  have huSeq : ∀ n : ℕ, ‖uSeq n‖ = 1 := fun n ↦ (eq_axisAngleUnit_arccos (hv_ne n)).1
  have hgEq : ∀ n : ℕ, g n = axisAngleUnit (uSeq n) (huSeq n) (θSeq n) :=
    fun n ↦ (eq_axisAngleUnit_arccos (hv_ne n)).2
  have hθPos : ∀ n : ℕ, 0 < θSeq n := fun n ↦ lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 ↦
    hv_ne n <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      have hge1 : 1 ≤ (g n : ℍ[ℝ]).re := (Real.arccos_eq_zero).mp h0.symm
      nlinarith [hnorm n, sq_nonneg ‖(g n : ℍ[ℝ]).vecPart‖]
  obtain ⟨u, huSphere, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isSeqCompact
      (fun n ↦ Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact huSeq n))
  have hu : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huSphere
  refine ⟨u, hu, fun θ ↦ ?_⟩
  have hre_tend : Filter.Tendsto (fun n ↦ (g n : ℍ[ℝ]).re) Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Real.norm_eq_abs] using (hdiff n).trans
      ((hg_dist n).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hθ_tend : Filter.Tendsto (fun n ↦ θSeq (φ n)) Filter.atTop (nhds 0) :=
    Real.arccos_one ▸ (Real.continuous_arccos.continuousAt.tendsto.comp
      (hre_tend.comp hφ_mono.tendsto_atTop))
  let k : ℕ → ℤ := fun n ↦ Int.floor (θ / θSeq (φ n))
  have hk_tend : Filter.Tendsto (fun n ↦ (k n : ℝ) * θSeq (φ n)) Filter.atTop (nhds θ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hθ_tend
    have hp := hθPos (φ n)
    have h1 : (k n : ℝ) * θSeq (φ n) ≤ θ := (le_div_iff₀ hp).mp (Int.floor_le (θ / θSeq (φ n)))
    have h2 : θ < ((k n : ℝ) + 1) * θSeq (φ n) :=
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / θSeq (φ n)))
    rw [Real.norm_eq_abs, abs_sub_le_iff]; constructor <;> linarith
  have hcont_ax : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      Quaternion.axisAngleQuat p.1 p.2) := by
    have hc : ∀ i : Fin 3, Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 i) :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_fst
    rw [show (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Quaternion.axisAngleQuat p.1 p.2) =
        fun p ↦ Real.cos p.2 • (1 : ℍ[ℝ]) +
          (Real.sin p.2 * p.1 0) • (Quaternion.unitI : ℍ[ℝ]) +
          (Real.sin p.2 * p.1 1) • (Quaternion.unitJ : ℍ[ℝ]) +
          (Real.sin p.2 * p.1 2) • (Quaternion.unitK : ℍ[ℝ]) from funext fun p ↦ by
      rw [Quaternion.axisAngleQuat_def, Quaternion.mkVec_def]; ext <;> simp [PiLp.smul_apply]]
    exact (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
      (((Real.continuous_sin.comp continuous_snd).mul (hc 0)).smul continuous_const)).add
        (((Real.continuous_sin.comp continuous_snd).mul (hc 1)).smul continuous_const) |>.add
      (((Real.continuous_sin.comp continuous_snd).mul (hc 2)).smul continuous_const)
  have hlim : Filter.Tendsto (fun n ↦ (g (φ n)) ^ (k n)) Filter.atTop
      (nhds (axisAngleUnit u hu θ)) := by
    rw [tendsto_subtype_rng, coe_axisAngleUnit]
    have hfn : (fun n ↦ (((g (φ n)) ^ (k n) : unitary ℍ[ℝ]) : ℍ[ℝ])) =
        fun n ↦ Quaternion.axisAngleQuat (uSeq (φ n)) ((k n : ℝ) * θSeq (φ n)) :=
      funext fun n ↦ by rw [hgEq (φ n), axisAngleUnit_zpow, coe_axisAngleUnit]
    exact hfn ▸ hcont_ax.continuousAt.tendsto.comp (hu_tend.prodMk_nhds hk_tend)
  exact hG_closed.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ G.zpow_mem (hg_mem (φ n)) (k n))

private lemma conj_o2Like_of_stabilize_pm (G : Subgroup (unitary ℍ[ℝ]))
    (hnoncomm : ¬ IsMulCommutative G) (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1)
    (huG : ∀ θ : ℝ, axisAngleUnit u hu θ ∈ G)
    (hstab : ∀ g ∈ G, Quaternion.rotateVec (g : ℍ[ℝ]) u = u ∨
      Quaternion.rotateVec (g : ℍ[ℝ]) u = -u) :
    ∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = o2LikeSubgroup := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; simp [e0]
    nlinarith [norm_nonneg e0]
  have hc_ex : ∃ c : unitary ℍ[ℝ], Quaternion.rotateVec (c : ℍ[ℝ]) u = e0 := by
    by_cases hanti : ⟪u, e0⟫ = -1
    · refine ⟨Quaternion.unitJ, ?_⟩
      have hu_neg : u = -e0 := by
        have hsq : ‖u + e0‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hanti,
            (real_inner_comm _ _).trans hanti, hu, he0]; norm_num
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      rw [hu_neg, show -e0 = (-1 : ℝ) • e0 by simp, Quaternion.rotateVec_smul]
      ext i; fin_cases i <;> simp [Quaternion.rotateVec_def, Quaternion.ofVec_def,
        Quaternion.mkVec_def, Quaternion.vecPart_def, e0]
    · exact ⟨⟨Quaternion.arcQuat u e0, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
        (Quaternion.normSq_arcQuat hu he0 hanti)⟩, Quaternion.rotateVec_arcQuat hu he0 hanti⟩
  obtain ⟨c, hc⟩ := hc_ex
  refine ⟨c, ?_⟩
  let G' := G.map (MulAut.conj c).toMonoidHom
  have hcirc : ∀ θ : ℝ, axisAngleUnit e0 he0 θ ∈ G' := fun θ ↦
    ⟨axisAngleUnit u hu θ, huG θ, by
      change c * axisAngleUnit u hu θ * c⁻¹ = axisAngleUnit e0 he0 θ
      rw [mul_axisAngleUnit_mul_inv]; exact Subtype.ext (by simp [hc])⟩
  have hstab' : ∀ q ∈ G', Quaternion.rotateVec (q : ℍ[ℝ]) e0 = e0 ∨
      Quaternion.rotateVec (q : ℍ[ℝ]) e0 = -e0 := by
    rintro _ ⟨g, hg, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    have hq : Quaternion.rotateVec ((MulAut.conj c g : unitary ℍ[ℝ]) : ℍ[ℝ]) e0 =
        Quaternion.rotateVec (c : ℍ[ℝ]) (Quaternion.rotateVec (g : ℍ[ℝ]) u) := by
      simp only [MulAut.conj_apply, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      rw [mul_assoc (c : ℍ[ℝ]), Quaternion.rotateVec_mul, Quaternion.rotateVec_mul, ← hc,
        ← Quaternion.rotateVec_mul (star (c : ℍ[ℝ])) (c : ℍ[ℝ]) u,
        (Unitary.mem_iff.mp c.2).1, Quaternion.rotateVec_one]
    rw [hq]
    rcases hstab g hg with h | h
    · exact Or.inl (by rw [h, hc])
    · exact Or.inr
        (by rw [h, show -u = (-1 : ℝ) • u by simp, Quaternion.rotateVec_smul, hc]; simp)
  have hof_e0 : Quaternion.ofVec e0 = (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
    ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, e0]
  have hle : G' ≤ o2LikeSubgroup := fun q hq ↦ by
    rw [mem_o2LikeSubgroup_iff]
    have hmul : (q : ℍ[ℝ]) * Quaternion.ofVec e0 =
        Quaternion.ofVec (Quaternion.rotateVec (q : ℍ[ℝ]) e0) * (q : ℍ[ℝ]) := by
      rw [Quaternion.ofVec_rotateVec, mul_assoc, mul_assoc, (Unitary.mem_iff.mp q.2).1, mul_one]
    rcases hstab' q hq with h | h <;> rw [h] at hmul
    · rw [hof_e0] at hmul
      exact Or.inl ⟨by have := congrArg QuaternionAlgebra.imK hmul; simp at this; linarith,
        by have := congrArg QuaternionAlgebra.imJ hmul; simp at this; linarith⟩
    · rw [show (-e0 : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • e0 by simp, Quaternion.ofVec_smul,
        neg_one_smul, hof_e0, neg_mul] at hmul
      exact Or.inr ⟨by have := congrArg QuaternionAlgebra.imI hmul; simp at this; linarith,
        by have := congrArg QuaternionAlgebra.re hmul; simp at this; linarith⟩
  have hnoncomm' : ¬ IsMulCommutative G' := fun _ ↦ hnoncomm <| by
    let φ := G.equivMapOfInjective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective
    exact φ.symm.surjective.isMulCommutative (f := φ.symm.toMonoidHom)
  have hex_q0 : ∃ q₀ ∈ G', (q₀ : ℍ[ℝ]).re = 0 ∧ (q₀ : ℍ[ℝ]).imI = 0 := by
    by_contra! hno
    apply hnoncomm'
    refine ⟨⟨fun a b ↦ Subtype.ext <| Subtype.ext ?_⟩⟩
    have ha := (hle a.2).resolve_right fun h ↦ hno a.1 a.2 h.1 h.2
    have hb := (hle b.2).resolve_right fun h ↦ hno b.1 b.2 h.1 h.2
    ext <;> simp [ha.1, ha.2, hb.1, hb.2] <;> ring
  obtain ⟨q₀, hq₀G, hq₀R, hq₀I⟩ := hex_q0
  have hax_e0 : ∀ {x : unitary ℍ[ℝ]} {θ : ℝ},
      (x : ℍ[ℝ]) = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ → x = axisAngleUnit e0 he0 θ :=
    fun hx ↦ Subtype.ext <| by
      rw [hx, coe_axisAngleUnit, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def]
      ext <;> simp [e0]
  refine le_antisymm hle fun q hq ↦ ?_
  rw [mem_o2LikeSubgroup_iff_trig] at hq
  rcases hq with ⟨θ, -, hq⟩ | ⟨φ, -, hq⟩
  · exact hax_e0 hq ▸ hcirc θ
  · have hprod_mem : q * q₀⁻¹ ∈ o2LikeSubgroup := o2LikeSubgroup.mul_mem
      (mem_o2LikeSubgroup_iff.mpr (Or.inr ⟨by simp [hq], by simp [hq]⟩))
      (o2LikeSubgroup.inv_mem (hle hq₀G))
    have hprod_JK : ((q * q₀⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0 ∧
        ((q * q₀⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := by
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      exact ⟨by simp [hq, hq₀R, hq₀I], by simp [hq, hq₀R, hq₀I]⟩
    obtain ⟨θ, -, hθ⟩ | ⟨ψ, -, hψ⟩ := mem_o2LikeSubgroup_iff_trig.mp hprod_mem
    · rw [show q = (q * q₀⁻¹) * q₀ by group, hax_e0 hθ]; exact G'.mul_mem (hcirc θ) hq₀G
    · rw [hψ] at hprod_JK; simp at hprod_JK; exfalso; nlinarith [Real.cos_sq_add_sin_sq ψ]

private noncomputable def orthIter (u y₀ : EuclideanSpace ℝ (Fin 3)) :
    ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => y₀
  | k + 1 => Quaternion.rotateVec (Quaternion.axisAngleQuat (orthIter u y₀ k) (Real.pi / 2)) u

private def InAxisOrbit (G : Subgroup (unitary ℍ[ℝ])) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ hv : ‖v‖ = 1, ∀ θ : ℝ, axisAngleUnit v hv θ ∈ G

private lemma inAxisOrbit_rotateVec {G : Subgroup (unitary ℍ[ℝ])} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : InAxisOrbit G v) {g : unitary ℍ[ℝ]} (hg : g ∈ G) :
    InAxisOrbit G (Quaternion.rotateVec (g : ℍ[ℝ]) v) := by
  rcases hv with ⟨hvn, hvG⟩
  refine ⟨by rw [Quaternion.norm_rotateVec (Quaternion.normSq_coe_unitary_eq_one g), hvn],
    fun θ ↦ ?_⟩
  rw [← mul_axisAngleUnit_mul_inv g v hvn θ]
  exact G.mul_mem (G.mul_mem hg (hvG θ)) (G.inv_mem hg)

private lemma exists_orth_axis_of_not_stabilize_pm (G : Subgroup (unitary ℍ[ℝ]))
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (huG : ∀ θ : ℝ, axisAngleUnit u hu θ ∈ G)
    {g₀ : unitary ℍ[ℝ]} (hg₀G : g₀ ∈ G)
    (hne1 : Quaternion.rotateVec (g₀ : ℍ[ℝ]) u ≠ u)
    (hne2 : Quaternion.rotateVec (g₀ : ℍ[ℝ]) u ≠ -u) :
    ∃ (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1),
      ⟪w, u⟫ = 0 ∧ ∀ θ : ℝ, axisAngleUnit w hw θ ∈ G := by
  have hu_orb : InAxisOrbit G u := ⟨hu, huG⟩
  let y := orthIter u (Quaternion.rotateVec (g₀ : ℍ[ℝ]) u)
  have hy_orb : ∀ k : ℕ, InAxisOrbit G (y k) := fun k ↦ by
    induction k with
    | zero => exact inAxisOrbit_rotateVec hu_orb hg₀G
    | succ k ih =>
      rcases ih with ⟨hyk, hykG⟩
      have h : y (k + 1) = Quaternion.rotateVec
          ((axisAngleUnit (y k) hyk (Real.pi / 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) u := rfl
      exact h ▸ inAxisOrbit_rotateVec hu_orb (hykG (Real.pi / 2))
  have hy_norm : ∀ k : ℕ, ‖y k‖ = 1 := fun k ↦ (hy_orb k).1
  have hy_dot : ∀ k : ℕ, ⟪y (k + 1), u⟫ = 2 * ⟪y k, u⟫ ^ 2 - 1 := fun k ↦ by
    change ⟪Quaternion.rotateVec (Quaternion.axisAngleQuat (y k) (Real.pi / 2)) u, u⟫ = _
    rw [Quaternion.rotateVec_axisAngleQuat (hy_norm k) (Real.pi / 2) u,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi, zero_smul, add_zero,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow]
    ring
  have hy0_lt : ⟪y 0, u⟫ < 1 := by
    have hpos : 0 < ‖y 0 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1))
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy_norm 0, hu] at hpos
    linarith [real_inner_comm (y 0) u]
  have hy0_gt : -1 < ⟪y 0, u⟫ := by
    have hpos : 0 < ‖y 0 + u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hne2 (eq_neg_of_add_eq_zero_left h))
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy_norm 0, hu] at hpos
    linarith [real_inner_comm (y 0) u]
  have hy1_lt : ⟪y 1, u⟫ < 1 := by
    rw [hy_dot 0]
    nlinarith [mul_pos (sub_pos.mpr hy0_lt) (sub_pos.mpr (by linarith : -⟪y 0, u⟫ < 1))]
  have hex_k : ∃ k : ℕ, ⟪y (k + 1), u⟫ ≤ 0 := by
    by_contra! hpos
    have hle1 : ∀ k : ℕ, ⟪y k, u⟫ ≤ 1 := fun k ↦ by
      have := abs_real_inner_le_norm (y k) u
      rw [hy_norm k, hu, mul_one] at this; exact (abs_le.mp this).2
    have hpow : ∀ n : ℕ, 2 ^ n * (1 - ⟪y 1, u⟫) ≤ 1 - ⟪y (n + 1), u⟫ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : 1 - ⟪y (n + 2), u⟫ =
            2 * (1 + ⟪y (n + 1), u⟫) * (1 - ⟪y (n + 1), u⟫) := by rw [hy_dot (n + 1)]; ring
        have := hpos n; have := hle1 (n + 1); rw [pow_succ]; nlinarith
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop (1 / (1 - ⟪y 1, u⟫)) |>.exists
    have h1 : 1 < 2 ^ n * (1 - ⟪y 1, u⟫) := (div_lt_iff₀ (sub_pos.mpr hy1_lt)).mp hn
    linarith [hpow n, hpos n]
  obtain ⟨k, hk_neg⟩ := hex_k
  let f : ℝ → ℝ := fun θ ↦ ⟪Quaternion.rotateVec (Quaternion.axisAngleQuat (y k) θ) u, u⟫
  have hf_eq : f = fun θ ↦ Real.cos (2 * θ) +
      Real.sin (2 * θ) * ⟪WithLp.toLp 2 (WithLp.ofLp (y k) ⨯₃ WithLp.ofLp u), u⟫ +
      (1 - Real.cos (2 * θ)) * ⟪y k, u⟫ ^ 2 := funext fun θ ↦ by
    dsimp [f]
    rw [Quaternion.rotateVec_axisAngleQuat (hy_norm k) θ u, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    ring
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)).add
      ((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        continuous_const))
  obtain ⟨θ₀, -, hθ₀⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hf_cont.continuousOn (⟨hk_neg, by have hf0 : f 0 = 1 := (by simp [f, hu]); linarith⟩ :
      (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0))
  obtain ⟨hw, hwG⟩ := inAxisOrbit_rotateVec hu_orb ((hy_orb k).2 θ₀)
  exact ⟨_, hw, hθ₀, hwG⟩

private lemma eq_top_of_not_stabilize_pm (G : Subgroup (unitary ℍ[ℝ]))
    (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (huG : ∀ θ : ℝ, axisAngleUnit u hu θ ∈ G)
    {g₀ : unitary ℍ[ℝ]} (hg₀G : g₀ ∈ G)
    (hne1 : Quaternion.rotateVec (g₀ : ℍ[ℝ]) u ≠ u)
    (hne2 : Quaternion.rotateVec (g₀ : ℍ[ℝ]) u ≠ -u) :
    G = ⊤ := by
  obtain ⟨w, hw, hwu, hwG⟩ := exists_orth_axis_of_not_stabilize_pm G u hu huG hg₀G hne1 hne2
  let v := WithLp.toLp 2 (WithLp.ofLp w ⨯₃ WithLp.ofLp u)
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_self_right w u
  have hvw : ⟪v, w⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_self_left w u
  have huv : ⟪u, v⟫ = 0 := (real_inner_comm _ _).trans hvu
  have hwv : ⟪w, v⟫ = 0 := (real_inner_comm _ _).trans hvw
  have huw : ⟪u, w⟫ = 0 := (real_inner_comm _ _).trans hwu
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 * ‖u‖ ^ 2 - ⟪w, u⟫ ^ 2 := by
      have hc : (WithLp.ofLp w ⨯₃ WithLp.ofLp u) 0 = w 1 * u 2 - w 2 * u 1 ∧
          (WithLp.ofLp w ⨯₃ WithLp.ofLp u) 1 = w 2 * u 0 - w 0 * u 2 ∧
          (WithLp.ofLp w ⨯₃ WithLp.ofLp u) 2 = w 0 * u 1 - w 1 * u 0 := by simp [cross_apply]
      simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, starRingEnd_apply, star_trivial, v, hc.1, hc.2.1, hc.2.2]
      ring
    rw [hw, hu, hwu] at hsq; nlinarith [norm_nonneg v]
  have huv_cross : WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) = w := by
    ext i
    change (WithLp.ofLp u ⨯₃ (WithLp.ofLp w ⨯₃ WithLp.ofLp u)) i = w i
    rw [cross_cross_eq_smul_sub_smul']
    have hdot_eq : ∀ a b : EuclideanSpace ℝ (Fin 3),
        WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ⟪a, b⟫ := fun a b ↦ by
      rw [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [RCLike.inner_apply, mul_comm]
    have huu : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = 1 := by
      rw [hdot_eq, real_inner_self_eq_norm_sq, hu, one_pow]
    rw [huu, show WithLp.ofLp w ⬝ᵥ WithLp.ofLp u = 0 by rw [hdot_eq, hwu],
      one_smul, zero_smul, sub_zero]
  have hdot (a b c : ℝ) : ⟪a • u + b • v + c • w, u⟫ = a ∧
      ⟪a • u + b • v + c • w, v⟫ = b ∧ ⟪a • u + b • v + c • w, w⟫ = c := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu, hv_norm, hw, hvu, hwu, huv, hwv, huw, hvw]
    refine ⟨by ring, by ring, by ring⟩
  let b : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u, v, w]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • u + c 1 • v + c 2 • w = 0 := by
      simpa [b, Fin.sum_univ_three, add_assoc] using hc
    have h0 : c 0 = 0 := by simpa [(hdot (c 0) (c 1) (c 2)).1] using congrArg (fun x ↦ ⟪x, u⟫) hc'
    have h1 : c 1 = 0 := by
      simpa [(hdot (c 0) (c 1) (c 2)).2.1] using congrArg (fun x ↦ ⟪x, v⟫) hc'
    have h2 : c 2 = 0 := by
      simpa [(hdot (c 0) (c 1) (c 2)).2.2] using congrArg (fun x ↦ ⟪x, w⟫) hc'
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hall_orb : ∀ (z : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ = 1) (θ : ℝ),
      axisAngleUnit z hz θ ∈ G := fun z hz θ ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (hspan ▸ Submodule.mem_top : z ∈ Submodule.span ℝ (Set.range b))
    have hc' : c 0 • u + c 1 • v + c 2 • w = z := by
      simpa [b, Fin.sum_univ_three, add_assoc] using hc
    have hz_eq : z = ⟪z, u⟫ • u + ⟪z, v⟫ • v + ⟪z, w⟫ • w := by
      rw [← hc', (hdot (c 0) (c 1) (c 2)).1, (hdot (c 0) (c 1) (c 2)).2.1,
        (hdot (c 0) (c 1) (c 2)).2.2]
    have hz_sq : 1 = ⟪z, u⟫ ^ 2 + ⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2 := by
      calc (1 : ℝ) = ‖z‖ ^ 2 := by rw [hz, one_pow]
        _ = ⟪z, z⟫ := (real_inner_self_eq_norm_sq z).symm
        _ = ⟪z, u⟫ ^ 2 + ⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2 := by
            conv_lhs => rw [hz_eq]
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, huv, hvu, hwv, hvw, huw, hwu]
            simp only [real_inner_self_eq_norm_sq, hu, hv_norm, hw]; ring
    let r : ℝ := Real.sqrt (⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2)
    have hr_sq : r ^ 2 = ⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2 := Real.sq_sqrt (by positivity)
    let β : ℝ := Real.arccos ⟪z, u⟫ / 2
    have h2β : 2 * β = Real.arccos ⟪z, u⟫ := by ring
    have hcos_b : Real.cos (2 * β) = ⟪z, u⟫ :=
      h2β ▸ Real.cos_arccos (by nlinarith [hr_sq]) (by nlinarith [hr_sq])
    have hsin_b : Real.sin (2 * β) = r := by
      rw [h2β, Real.sin_arccos, show 1 - ⟪z, u⟫ ^ 2 = ⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2 by linarith]
    have hα_ex : ∃ α : ℝ, r * Real.cos (2 * α) = ⟪z, v⟫ ∧ r * Real.sin (2 * α) = ⟪z, w⟫ := by
      by_cases hr_zero : r = 0
      · have hvw0 : ⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2 = 0 := by rw [← hr_sq, hr_zero]; norm_num
        exact ⟨0, by simp [hr_zero]; nlinarith [sq_nonneg ⟪z, v⟫, sq_nonneg ⟪z, w⟫],
          by simp [hr_zero]; nlinarith [sq_nonneg ⟪z, v⟫, sq_nonneg ⟪z, w⟫]⟩
      · obtain ⟨φ, -, h1, h2⟩ := exists_angle_of_sq_add_sq_eq_one
          (by field_simp; linarith [hr_sq] : (⟪z, v⟫ / r) ^ 2 + (⟪z, w⟫ / r) ^ 2 = 1)
        refine ⟨φ / 2, ?_, ?_⟩ <;> [rw [show 2 * (φ / 2) = φ by ring, ← h1];
          rw [show 2 * (φ / 2) = φ by ring, ← h2]] <;> field_simp
    obtain ⟨α, hα1, hα2⟩ := hα_ex
    let q_rot := axisAngleUnit u hu α * axisAngleUnit w hw β
    have hrot : Quaternion.rotateVec (q_rot : ℍ[ℝ]) u = z := by
      rw [Submonoid.coe_mul, Quaternion.rotateVec_mul, rotateVec_axisAngleUnit w hw β u,
        hwu, zero_smul, smul_zero, add_zero, Quaternion.rotateVec_add,
        Quaternion.rotateVec_smul, Quaternion.rotateVec_smul, coe_axisAngleUnit,
        Quaternion.rotateVec_axisAngleQuat_self hu α, ← coe_axisAngleUnit u hu α,
        rotateVec_axisAngleUnit u hu α v, huv, zero_smul, smul_zero, add_zero, huv_cross,
        hcos_b, hsin_b, smul_add, smul_smul, smul_smul, hα1, hα2, ← add_assoc, ← hz_eq]
    have hqG : q_rot ∈ G := G.mul_mem (huG α) (hwG β)
    have hconj : axisAngleUnit z hz θ = q_rot * axisAngleUnit u hu θ * q_rot⁻¹ := by
      rw [mul_axisAngleUnit_mul_inv]; exact Subtype.ext (by simp [hrot])
    exact hconj ▸ G.mul_mem (G.mul_mem hqG (huG θ)) (G.inv_mem hqG)
  ext q; simp only [Subgroup.mem_top, iff_true]
  by_cases hv : (q : ℍ[ℝ]).vecPart = 0
  · have hnorm : (q : ℍ[ℝ]).re ^ 2 = 1 := by
      have := normSq_eq_re_sq_add_norm_vecPart (q : ℍ[ℝ])
      rw [Quaternion.normSq_coe_unitary_eq_one, hv, norm_zero] at this; linarith
    rcases sq_eq_one_iff.mp hnorm with hre | hre
    · exact (show q = axisAngleUnit u hu 0 from Subtype.ext <| by
        rw [coe_axisAngleUnit, Quaternion.axisAngleQuat_zero,
          ← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ]), hre, hv]
        ext <;> simp [Quaternion.mkVec_def]) ▸ huG 0
    · exact (show q = axisAngleUnit u hu Real.pi from Subtype.ext <| by
        rw [coe_axisAngleUnit, Quaternion.axisAngleQuat_def, Real.cos_pi, Real.sin_pi, zero_smul,
          ← Quaternion.mkVec_re_vecPart (q : ℍ[ℝ]), hre, hv]) ▸ huG Real.pi
  · obtain ⟨hz, hq⟩ := eq_axisAngleUnit_arccos hv
    exact hq ▸ hall_orb _ hz (Real.arccos (q : ℍ[ℝ]).re)

/-- **Proposition 5.2 (`\ref{prop-quaternions}`, parts 1–2)**: any infinite polarizing subgroup
`G ≤ unitary ℍ[ℝ]` (equivalently, compact, nonabelian, and infinite) is either all of
`unitary ℍ[ℝ]` or conjugate in `unitary ℍ[ℝ]` to `o2LikeSubgroup` (`\ref{eq-onedim}`). -/
theorem infinite_polarizing_eq_top_or_conj_o2Like (G : Subgroup (unitary ℍ[ℝ]))
    [CompactSpace G] (hnoncomm : ¬ IsMulCommutative G) [Infinite G] :
    G = ⊤ ∨ ∃ c : unitary ℍ[ℝ], G.map (MulAut.conj c).toMonoidHom = o2LikeSubgroup := by
  obtain ⟨u, hu, huG⟩ := exists_axisAngleCircle_le_of_infinite_compact G
  by_cases hstab : ∀ g ∈ G, Quaternion.rotateVec (g : ℍ[ℝ]) u = u ∨
      Quaternion.rotateVec (g : ℍ[ℝ]) u = -u
  · exact Or.inr (conj_o2Like_of_stabilize_pm G hnoncomm u hu huG hstab)
  · push Not at hstab
    obtain ⟨g₀, hg₀G, hne1, hne2⟩ := hstab
    exact Or.inl (eq_top_of_not_stabilize_pm G u hu huG hg₀G hne1 hne2)

end InfiniteClassification

end Papers.arxiv_2204_12014
