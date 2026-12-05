module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.BoundaryControl
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Constructions
public import Papers.arxiv_2204_03292.BeamOperators
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Left-Beam and Combined Two-Beam Port-Hamiltonian Operators and Contraction Semigroups

This module constructs the unconstrained left solar-panel port-Hamiltonian operators
`(𝒜_l, ℬ_l, 𝒞_l)` on `LeftBeamSpace p`, verifies exact equivalence with `LeftH2` weak second
derivatives and endpoint traces at `ξ = -1, 0`, constructs the coupled two-beam operators
`(𝒜_b, ℬ_b, 𝒞_b)` on `BeamSpace p = LeftBeamSpace p × RightBeamSpace p` of Govindaraj, Humaloja,
and Paunonen (`arXiv:2204.03292`) under standard Lean axioms, proves exact energy power balance,
generates the contraction semigroups `T_l` and `T_b`, and builds bounded right inverses `H_l` and
`H_b`.

## Main declarations

* `Papers.arxiv_2204_03292.leftSysDomain`, `Papers.arxiv_2204_03292.leftSysOp`,
  `Papers.arxiv_2204_03292.leftBdryOp`, `Papers.arxiv_2204_03292.leftObsOp`,
  `Papers.arxiv_2204_03292.leftClampedOp`, `Papers.arxiv_2204_03292.leftBeamSemigroup`,
  `Papers.arxiv_2204_03292.leftH`, `Papers.arxiv_2204_03292.leftSysRightInverse` — left
  solar-panel port-Hamiltonian operators, power balance, contraction semigroup `T_l`, and right
  inverse `H_l`.
* `Papers.arxiv_2204_03292.beamSysDomain`, `Papers.arxiv_2204_03292.beamSysOp`,
  `Papers.arxiv_2204_03292.beamBdryOp`, `Papers.arxiv_2204_03292.beamObsOp`,
  `Papers.arxiv_2204_03292.beamClampedOp`, `Papers.arxiv_2204_03292.beamSemigroup`,
  `Papers.arxiv_2204_03292.beamH`, `Papers.arxiv_2204_03292.beamSysRightInverse` — combined
  two-beam port-Hamiltonian operators `(𝒜_b, ℬ_b, 𝒞_b)`, power balance, contraction semigroup
  `T_b`, and right inverse `H_b`.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 2.1 (, , ,
    Remark 2.5 ) — left-beam and combined-beam domains, operators, power balances,
    bounded right inverses, and contraction semigroups `T_l` and `T_b`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2204_03292

/-! ### 1. Left-Beam Operators `(𝒜_l, ℬ_l, 𝒞_l)` and `LeftH2` Traces -/

private lemma exists_leftH2_mom {p : SatelliteConstants} {x : LeftBeamSpace p}
    (h : ∃ w₁ : LeftH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) :
    ∃! w₁ : LeftH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁ := by
  rcases h with ⟨w₁, hw₁⟩
  exact ⟨w₁, hw₁, fun w' hw' ↦ leftH2_value_injective (hw'.symm.trans hw₁)⟩

private lemma exists_leftH2_curv {p : SatelliteConstants} {x : LeftBeamSpace p}
    (h : ∃ w₂ : LeftH2, p.EI • x.curv = Wkp.value 2 w₂ ∧
      leftValAtNeg1 w₂ = 0 ∧ leftDerivAtNeg1 w₂ = 0) :
    ∃! w₂ : LeftH2, p.EI • x.curv = Wkp.value 2 w₂ ∧
      leftValAtNeg1 w₂ = 0 ∧ leftDerivAtNeg1 w₂ = 0 := by
  rcases h with ⟨w₂, hw₂, h1, hd1⟩
  exact ⟨w₂, ⟨hw₂, h1, hd1⟩, fun w' ⟨hw', _, _⟩ ↦ leftH2_value_injective (hw'.symm.trans hw₂)⟩

private lemma leftH2_mom_of_refl {p : SatelliteConstants} {x : RightBeamSpace p}
    (h : ∃ w₁ : RightH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) :
    ∃ w₁ : LeftH2, (p.ρa)⁻¹ • (beamReflectionEquiv p x).mom = Wkp.value 2 w₁ := by
  rcases h with ⟨w₁, hw₁⟩
  refine ⟨h2ReflectionEquiv w₁, ?_⟩
  rw [value_h2ReflectionEquiv, ← hw₁, beamReflectionEquiv_mom, map_smul]

private lemma rightH2_mom_of_refl {p : SatelliteConstants} {x : LeftBeamSpace p}
    (h : ∃ w₁ : LeftH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) :
    ∃ w₁ : RightH2, (p.ρa)⁻¹ • ((beamReflectionEquiv p).symm x).mom = Wkp.value 2 w₁ := by
  rcases h with ⟨w₁, hw₁⟩
  refine ⟨h2ReflectionEquiv.symm w₁, ?_⟩
  rw [value_h2ReflectionEquiv_symm, ← hw₁, beamReflectionEquiv_symm_mom, map_smul]

private lemma leftH2_curv_of_refl {p : SatelliteConstants} {x : RightBeamSpace p}
    (h : ∃ w₂ : RightH2, p.EI • x.curv = Wkp.value 2 w₂ ∧ valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0) :
    ∃ w₂ : LeftH2, p.EI • (beamReflectionEquiv p x).curv = Wkp.value 2 w₂ ∧
      leftValAtNeg1 w₂ = 0 ∧ leftDerivAtNeg1 w₂ = 0 := by
  rcases h with ⟨w₂, hw₂, h1, hd1⟩
  refine ⟨h2ReflectionEquiv w₂, ?_, ?_, ?_⟩
  · rw [value_h2ReflectionEquiv, ← hw₂, beamReflectionEquiv_curv, map_smul]
  · rw [leftValAtNeg1_h2ReflectionEquiv, h1]
  · rw [leftDerivAtNeg1_h2ReflectionEquiv, hd1, neg_zero]

private lemma rightH2_curv_of_refl {p : SatelliteConstants} {x : LeftBeamSpace p}
    (h : ∃ w₂ : LeftH2, p.EI • x.curv = Wkp.value 2 w₂ ∧
      leftValAtNeg1 w₂ = 0 ∧ leftDerivAtNeg1 w₂ = 0) :
    ∃ w₂ : RightH2, p.EI • ((beamReflectionEquiv p).symm x).curv = Wkp.value 2 w₂ ∧
      valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0 := by
  rcases h with ⟨w₂, hw₂, h1, hd1⟩
  refine ⟨h2ReflectionEquiv.symm w₂, ?_, ?_, ?_⟩
  · rw [value_h2ReflectionEquiv_symm, ← hw₂, beamReflectionEquiv_symm_curv, map_smul]
  · have h' := leftValAtNeg1_h2ReflectionEquiv (h2ReflectionEquiv.symm w₂)
    rw [h2ReflectionEquiv.apply_symm_apply, h1] at h'
    exact h'.symm
  · have h' := leftDerivAtNeg1_h2ReflectionEquiv (h2ReflectionEquiv.symm w₂)
    rw [h2ReflectionEquiv.apply_symm_apply, hd1] at h'
    exact neg_eq_zero.mp h'.symm

/-- Domain `D(𝒜_l) = {x_l ∈ X_l | ℋ_l x_l ∈ H²(-1, 0)², x_{l2}(-1) = x'_{l2}(-1) = 0}` of the
left solar panel operator. -/
def leftSysDomain (p : SatelliteConstants) : Submodule ℝ (LeftBeamSpace p) :=
  (rightSysDomain p).comap (beamReflectionEquiv p).symm.toLinearMap

@[simp]
theorem mem_leftSysDomain_iff {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ leftSysDomain p ↔
      (∃ w₁ : LeftH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) ∧
      (∃ w₂ : LeftH2, p.EI • x.curv = Wkp.value 2 w₂ ∧
        leftValAtNeg1 w₂ = 0 ∧ leftDerivAtNeg1 w₂ = 0) := by
  change (beamReflectionEquiv p).symm x ∈ rightSysDomain p ↔ _
  rw [mem_rightSysDomain_iff]
  refine ⟨fun ⟨hm, hc⟩ ↦ ?_, fun ⟨hm, hc⟩ ↦ ⟨rightH2_mom_of_refl hm, rightH2_curv_of_refl hc⟩⟩
  have h1 := leftH2_mom_of_refl hm
  have h2 := leftH2_curv_of_refl hc
  rw [(beamReflectionEquiv p).apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem mem_leftSysDomain_iff_refl {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ leftSysDomain p ↔ (beamReflectionEquiv p).symm x ∈ rightSysDomain p := by
  rfl

theorem beamReflectionEquiv_mem_leftSysDomain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    beamReflectionEquiv p x ∈ leftSysDomain p ↔ x ∈ rightSysDomain p := by
  rw [mem_leftSysDomain_iff_refl, (beamReflectionEquiv p).symm_apply_apply]

/-- Unique `H²(-1, 0)` velocity representative `(ρ a)⁻¹ x_{l1}` for `x ∈ leftSysDomain p`. -/
def leftMomH2 {p : SatelliteConstants} (x : leftSysDomain p) : LeftH2 :=
  (exists_leftH2_mom ((mem_leftSysDomain_iff x.1).mp x.2).1).choose

/-- Unique `H²(-1, 0)` bending-moment representative `E I x_{l2}` for `x ∈ leftSysDomain p`. -/
def leftCurvH2 {p : SatelliteConstants} (x : leftSysDomain p) : LeftH2 :=
  (exists_leftH2_curv ((mem_leftSysDomain_iff x.1).mp x.2).2).choose

theorem value_leftMomH2 {p : SatelliteConstants} (x : leftSysDomain p) :
    Wkp.value 2 (leftMomH2 x) = (p.ρa)⁻¹ • (x : LeftBeamSpace p).mom :=
  (exists_leftH2_mom ((mem_leftSysDomain_iff x.1).mp x.2).1).choose_spec.1.symm

theorem value_leftCurvH2 {p : SatelliteConstants} (x : leftSysDomain p) :
    Wkp.value 2 (leftCurvH2 x) = p.EI • (x : LeftBeamSpace p).curv :=
  (exists_leftH2_curv ((mem_leftSysDomain_iff x.1).mp x.2).2).choose_spec.1.1.symm

theorem leftValAtNeg1_leftCurvH2 {p : SatelliteConstants} (x : leftSysDomain p) :
    leftValAtNeg1 (leftCurvH2 x) = 0 :=
  (exists_leftH2_curv ((mem_leftSysDomain_iff x.1).mp x.2).2).choose_spec.1.2.1

theorem leftDerivAtNeg1_leftCurvH2 {p : SatelliteConstants} (x : leftSysDomain p) :
    leftDerivAtNeg1 (leftCurvH2 x) = 0 :=
  (exists_leftH2_curv ((mem_leftSysDomain_iff x.1).mp x.2).2).choose_spec.1.2.2

theorem leftMomH2_eq_of_value {p : SatelliteConstants} {x : leftSysDomain p} {w₁ : LeftH2}
    (hw₁ : (p.ρa)⁻¹ • (x : LeftBeamSpace p).mom = Wkp.value 2 w₁) : leftMomH2 x = w₁ :=
  leftH2_value_injective ((value_leftMomH2 x).trans hw₁)

theorem leftCurvH2_eq_of_value {p : SatelliteConstants} {x : leftSysDomain p} {w₂ : LeftH2}
    (hw₂ : p.EI • (x : LeftBeamSpace p).curv = Wkp.value 2 w₂) : leftCurvH2 x = w₂ :=
  leftH2_value_injective ((value_leftCurvH2 x).trans hw₂)

private lemma leftMomH2_eq_h2Reflection {p : SatelliteConstants} (x : leftSysDomain p) :
    leftMomH2 x =
      h2ReflectionEquiv (rightMomH2 ⟨(beamReflectionEquiv p).symm x.1, x.2⟩) := by
  apply leftMomH2_eq_of_value
  rw [value_h2ReflectionEquiv, value_rightMomH2, beamReflectionEquiv_symm_mom, map_smul,
    intervalReflectionEquiv.apply_symm_apply]

private lemma leftCurvH2_eq_h2Reflection {p : SatelliteConstants} (x : leftSysDomain p) :
    leftCurvH2 x =
      h2ReflectionEquiv (rightCurvH2 ⟨(beamReflectionEquiv p).symm x.1, x.2⟩) := by
  apply leftCurvH2_eq_of_value
  rw [value_h2ReflectionEquiv, value_rightCurvH2, beamReflectionEquiv_symm_curv, map_smul,
    intervalReflectionEquiv.apply_symm_apply]

private def symmReflRightDom {p : SatelliteConstants} (x : leftSysDomain p) :
    (rightSysOp p).domain :=
  ⟨(beamReflectionEquiv p).symm x.1, (mem_rightSysOp_domain_iff _).mpr x.2⟩

private lemma symmReflRightDom_add {p : SatelliteConstants} (x y : leftSysDomain p) :
    symmReflRightDom (x + y) = symmReflRightDom x + symmReflRightDom y := by
  ext <;> simp [symmReflRightDom, map_add]

private lemma symmReflRightDom_smul {p : SatelliteConstants} (c : ℝ) (x : leftSysDomain p) :
    symmReflRightDom (c • x) = c • symmReflRightDom x := by
  ext <;> simp [symmReflRightDom, map_smul]

/-- Unconstrained left-beam operator
`𝒜_l (x₁, x₂) = (-γ (ρ a)⁻¹ x₁ - (E I x₂)'', ((ρ a)⁻¹ x₁)'')` on `leftSysDomain p`. -/
def leftSysOp (p : SatelliteConstants) : LeftBeamSpace p →ₗ.[ℝ] LeftBeamSpace p where
  domain := leftSysDomain p
  toFun :=
    { toFun := fun x ↦ beamReflectionEquiv p (rightSysOp p (symmReflRightDom x))
      map_add' := fun x y ↦ by
        rw [symmReflRightDom_add, LinearPMap.map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [symmReflRightDom_smul, LinearPMap.map_smul, map_smul]; rfl }

@[simp]
theorem mem_leftSysOp_domain_iff {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ (leftSysOp p).domain ↔ x ∈ leftSysDomain p := by rfl

theorem leftSysOp_domain_eq (p : SatelliteConstants) :
    (leftSysOp p).domain = leftSysDomain p :=
  Submodule.ext mem_leftSysOp_domain_iff

private def toLeftDom {p : SatelliteConstants} (x : (leftSysOp p).domain) : leftSysDomain p :=
  ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩

@[simp]
theorem leftSysOp_apply_refl {p : SatelliteConstants} (x : (rightSysOp p).domain) :
    leftSysOp p ⟨beamReflectionEquiv p x.1,
      (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff x.1).mpr
        ((mem_rightSysOp_domain_iff _).mp x.2))⟩ =
      beamReflectionEquiv p (rightSysOp p x) := by
  change beamReflectionEquiv p (rightSysOp p ⟨(beamReflectionEquiv p).symm
    (beamReflectionEquiv p x.1), _⟩) = _
  have hsub : (⟨(beamReflectionEquiv p).symm (beamReflectionEquiv p x.1),
      (mem_rightSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff x.1).mpr
        ((mem_rightSysOp_domain_iff _).mp x.2))⟩ : (rightSysOp p).domain) = x := by
    apply Subtype.ext; exact (beamReflectionEquiv p).symm_apply_apply x.1
  rw [hsub]

@[simp]
theorem leftSysOp_apply_mom (p : SatelliteConstants) (x : (leftSysOp p).domain) :
    (leftSysOp p x).mom = (-p.γ) • ((p.ρa)⁻¹ • (x : LeftBeamSpace p).mom) -
      leftSecondDerivLp (leftCurvH2 ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩) := by
  change (beamReflectionEquiv p (rightSysOp p (symmReflRightDom (toLeftDom x)))).mom = _
  rw [beamReflectionEquiv_mom, rightSysOp_apply_mom, map_sub, map_smul, map_smul,
    leftCurvH2_eq_h2Reflection, leftSecondDerivLp_h2ReflectionEquiv]
  change (-p.γ) • (p.ρa)⁻¹ • intervalReflectionEquiv ((beamReflectionEquiv p).symm x.1).mom -
    intervalReflectionEquiv (secondDerivLp _) = _
  rw [beamReflectionEquiv_symm_mom, intervalReflectionEquiv.apply_symm_apply]; rfl

@[simp]
theorem leftSysOp_apply_curv (p : SatelliteConstants) (x : (leftSysOp p).domain) :
    (leftSysOp p x).curv =
      leftSecondDerivLp (leftMomH2 ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩) := by
  change (beamReflectionEquiv p (rightSysOp p (symmReflRightDom (toLeftDom x)))).curv = _
  rw [beamReflectionEquiv_curv, rightSysOp_apply_curv, leftMomH2_eq_h2Reflection,
    leftSecondDerivLp_h2ReflectionEquiv]; rfl

/-- Left-beam virtual boundary input operator `ℬ_l x = (w₁(0), w₁'(0))` at the junction `ξ = 0`,
where `w₁ = (ρ a)⁻¹ x_{l1}`. -/
def leftBdryOp (p : SatelliteConstants) : LeftBeamSpace p →ₗ.[ℝ] ControlSpace where
  domain := leftSysDomain p
  toFun :=
    { toFun := fun x ↦ paritySignCLM
        (rightBdryOp p ⟨(symmReflRightDom x).1,
          rightSysOp_domain_le_rightBdryOp p (symmReflRightDom x).2⟩)
      map_add' := fun x y ↦ by
        rw [← map_add paritySignCLM]
        congr 1
        have hadd : (⟨(symmReflRightDom (x + y)).1,
            rightSysOp_domain_le_rightBdryOp p (symmReflRightDom (x + y)).2⟩ :
            (rightBdryOp p).domain) =
          ⟨(symmReflRightDom x).1,
            rightSysOp_domain_le_rightBdryOp p (symmReflRightDom x).2⟩ +
          ⟨(symmReflRightDom y).1,
            rightSysOp_domain_le_rightBdryOp p (symmReflRightDom y).2⟩ := by
          apply Subtype.ext; change (symmReflRightDom (x + y)).1 = _
          rw [symmReflRightDom_add]; rfl
        rw [hadd, LinearPMap.map_add]
      map_smul' := fun c x ↦ by
        rw [← map_smul paritySignCLM]
        congr 1
        have hsm : (⟨(symmReflRightDom (c • x)).1,
            rightSysOp_domain_le_rightBdryOp p (symmReflRightDom (c • x)).2⟩ :
            (rightBdryOp p).domain) =
          c • ⟨(symmReflRightDom x).1,
            rightSysOp_domain_le_rightBdryOp p (symmReflRightDom x).2⟩ := by
          apply Subtype.ext; change (symmReflRightDom (c • x)).1 = _
          rw [symmReflRightDom_smul]; rfl
        rw [hsm, LinearPMap.map_smul]; rfl }

@[simp]
theorem mem_leftBdryOp_domain_iff {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ (leftBdryOp p).domain ↔ x ∈ leftSysDomain p := by rfl

theorem leftBdryOp_domain_eq (p : SatelliteConstants) :
    (leftBdryOp p).domain = leftSysDomain p :=
  Submodule.ext mem_leftBdryOp_domain_iff

theorem leftSysOp_domain_le_leftBdryOp (p : SatelliteConstants) :
    (leftSysOp p).domain ≤ (leftBdryOp p).domain :=
  fun _ hx ↦ (mem_leftBdryOp_domain_iff _).mpr ((mem_leftSysOp_domain_iff _).mp hx)

theorem leftBdryOp_apply_refl {p : SatelliteConstants} (x : (rightSysOp p).domain) :
    leftBdryOp p ⟨beamReflectionEquiv p x.1,
      (mem_leftBdryOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff x.1).mpr
        ((mem_rightSysOp_domain_iff _).mp x.2))⟩ =
      paritySignCLM (rightBdryOp p ⟨x.1, rightSysOp_domain_le_rightBdryOp p x.2⟩) := by
  have hx_mem : (beamReflectionEquiv p).symm (beamReflectionEquiv p x.1) ∈
      (rightSysOp p).domain := by
    rw [(beamReflectionEquiv p).symm_apply_apply x.1]; exact x.2
  have hsub : (⟨(beamReflectionEquiv p).symm (beamReflectionEquiv p x.1),
      rightSysOp_domain_le_rightBdryOp p hx_mem⟩ : (rightBdryOp p).domain) =
      ⟨x.1, rightSysOp_domain_le_rightBdryOp p x.2⟩ :=
    Subtype.ext ((beamReflectionEquiv p).symm_apply_apply x.1)
  exact congrArg paritySignCLM (congrArg (rightBdryOp p) hsub)

theorem leftBdryOp_apply (p : SatelliteConstants) (x : (leftBdryOp p).domain) :
    leftBdryOp p x = mkControl
      (leftValAt0 (leftMomH2 ⟨x.1, (mem_leftBdryOp_domain_iff x.1).mp x.2⟩))
      (leftDerivAt0 (leftMomH2 ⟨x.1, (mem_leftBdryOp_domain_iff x.1).mp x.2⟩)) := by
  let x' : leftSysDomain p := ⟨x.1, (mem_leftBdryOp_domain_iff x.1).mp x.2⟩
  change paritySignCLM (rightBdryOp p ⟨(symmReflRightDom x').1,
    rightSysOp_domain_le_rightBdryOp p (symmReflRightDom x').2⟩) = _
  rw [rightBdryOp_apply, leftMomH2_eq_h2Reflection x', leftValAt0_h2ReflectionEquiv,
    leftDerivAt0_h2ReflectionEquiv]
  apply ofLp_injective 2; ext i; fin_cases i <;> simp <;> rfl

/-- Left-beam virtual boundary observation operator `𝒞_l x = (-w₂'(0), w₂(0))` at `ξ = 0`, where
`w₂ = E I x_{l2}`. -/
def leftObsOp (p : SatelliteConstants) : (leftSysOp p).domain →ₗ[ℝ] ControlSpace where
  toFun x := paritySignCLM (rightObsOp p (symmReflRightDom (toLeftDom x)))
  map_add' x y := by
    change paritySignCLM (rightObsOp p (symmReflRightDom (toLeftDom (x + y)))) = _
    rw [show toLeftDom (x + y) = toLeftDom x + toLeftDom y from rfl, symmReflRightDom_add,
      map_add, map_add]
  map_smul' c x := by
    change paritySignCLM (rightObsOp p (symmReflRightDom (toLeftDom (c • x)))) = _
    rw [show toLeftDom (c • x) = c • toLeftDom x from rfl, symmReflRightDom_smul,
      map_smul, map_smul]; rfl

theorem leftObsOp_apply_refl {p : SatelliteConstants} (x : (rightSysOp p).domain) :
    leftObsOp p ⟨beamReflectionEquiv p x.1,
      (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff x.1).mpr
        ((mem_rightSysOp_domain_iff _).mp x.2))⟩ =
      paritySignCLM (rightObsOp p x) := by
  have hx_mem : (beamReflectionEquiv p).symm (beamReflectionEquiv p x.1) ∈
      (rightSysOp p).domain := by
    rw [(beamReflectionEquiv p).symm_apply_apply x.1]; exact x.2
  have hsub : (⟨(beamReflectionEquiv p).symm (beamReflectionEquiv p x.1), hx_mem⟩ :
      (rightSysOp p).domain) = x :=
    Subtype.ext ((beamReflectionEquiv p).symm_apply_apply x.1)
  exact congrArg paritySignCLM (congrArg (rightObsOp p) hsub)

theorem leftObsOp_apply (p : SatelliteConstants) (x : (leftSysOp p).domain) :
    leftObsOp p x = mkControl
      (-leftDerivAt0 (leftCurvH2 ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩))
      (leftValAt0 (leftCurvH2 ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩)) := by
  let x' : leftSysDomain p := ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩
  change paritySignCLM (rightObsOp p (symmReflRightDom x')) = _
  rw [rightObsOp_apply, leftCurvH2_eq_h2Reflection x', leftDerivAt0_h2ReflectionEquiv,
    leftValAt0_h2ReflectionEquiv, neg_neg]
  apply ofLp_injective 2; ext i; fin_cases i <;> simp <;> rfl

private lemma paritySignCLM_inner (u v : ControlSpace) :
    ⟪paritySignCLM u, paritySignCLM v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [controlSpace_inner, controlSpace_inner, paritySignCLM_zero, paritySignCLM_one,
    paritySignCLM_zero, paritySignCLM_one]
  ring

/-- Exact energy power-balance identity on the left solar panel:
`⟪x, 𝒜_l x⟫_{X_l} = -γ ‖(ρ a)⁻¹ x.mom‖² + ⟪ℬ_l x, 𝒞_l x⟫`. -/
theorem leftSysOp_inner_eq (p : SatelliteConstants) (x : (leftSysOp p).domain) :
    ⟪(x : LeftBeamSpace p), leftSysOp p x⟫_ℝ =
      -p.γ * ‖(p.ρa)⁻¹ • (x : LeftBeamSpace p).mom‖ ^ 2 +
        ⟪leftBdryOp p ⟨x.1, leftSysOp_domain_le_leftBdryOp p x.2⟩, leftObsOp p x⟫_ℝ := by
  let x' : leftSysDomain p := ⟨x.1, (mem_leftSysOp_domain_iff x.1).mp x.2⟩
  let xr : (rightSysOp p).domain := symmReflRightDom x'
  have hx_eq : x.1 = beamReflectionEquiv p xr.1 :=
    ((beamReflectionEquiv p).apply_symm_apply x.1).symm
  have hnorm_mom : ‖(p.ρa)⁻¹ • (x : LeftBeamSpace p).mom‖ = ‖(p.ρa)⁻¹ • xr.1.mom‖ := by
    rw [← intervalReflectionEquiv.norm_map, map_smul]
    congr 1
    rw [← beamReflectionEquiv_mom, ← hx_eq]
  have hreq := rightSysOp_inner_eq p xr
  have hlhs : ⟪(x : LeftBeamSpace p), leftSysOp p x⟫_ℝ = ⟪xr.1, rightSysOp p xr⟫_ℝ := by
    have hsys_eq : leftSysOp p x = beamReflectionEquiv p (rightSysOp p xr) := rfl
    rw [hx_eq, hsys_eq, (beamReflectionEquiv p).inner_map_map]
  have hbdry : leftBdryOp p ⟨x.1, leftSysOp_domain_le_leftBdryOp p x.2⟩ =
      paritySignCLM (rightBdryOp p ⟨xr.1, rightSysOp_domain_le_rightBdryOp p xr.2⟩) := rfl
  have hobs : leftObsOp p x = paritySignCLM (rightObsOp p xr) := rfl
  rw [hlhs, hreq, hnorm_mom, hbdry, hobs, paritySignCLM_inner]

/-- Dissipation inequality `⟪x, 𝒜_l x⟫_{X_l} ≤ ⟪ℬ_l x, 𝒞_l x⟫` on `leftSysDomain p`. -/
theorem leftSysOp_inner_le (p : SatelliteConstants) (x : (leftSysOp p).domain) :
    ⟪(x : LeftBeamSpace p), leftSysOp p x⟫_ℝ ≤
      ⟪leftBdryOp p ⟨x.1, leftSysOp_domain_le_leftBdryOp p x.2⟩, leftObsOp p x⟫_ℝ := by
  rw [leftSysOp_inner_eq]
  nlinarith [p.γ_pos, sq_nonneg ‖(p.ρa)⁻¹ • (x : LeftBeamSpace p).mom‖]

/-- Clamped left-beam generator `A_l = 𝒜_l|_{ker ℬ_l}` on `(-1, 0)`. -/
def leftClampedOp (p : SatelliteConstants) : LeftBeamSpace p →ₗ.[ℝ] LeftBeamSpace p :=
  clampedOperator (leftSysOp p) (leftBdryOp p) (leftSysOp_domain_le_leftBdryOp p)

theorem leftClampedOp_def (p : SatelliteConstants) : leftClampedOp p =
    clampedOperator (leftSysOp p) (leftBdryOp p) (leftSysOp_domain_le_leftBdryOp p) := by rfl

@[simp]
theorem mem_leftClampedOp_domain_iff {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ (leftClampedOp p).domain ↔ ∃ hx : x ∈ (leftSysOp p).domain,
      leftBdryOp p ⟨x, leftSysOp_domain_le_leftBdryOp p hx⟩ = 0 := by
  rw [leftClampedOp_def, clampedOperator_domain, mem_clampedDomain_iff]

theorem leftClampedOp_apply {p : SatelliteConstants} (x : (leftClampedOp p).domain) :
    leftClampedOp p x = leftSysOp p ⟨x.1, ((mem_leftClampedOp_domain_iff x.1).mp x.2).1⟩ := by
  exact clampedOperator_apply (leftSysOp p) (leftBdryOp p) (leftSysOp_domain_le_leftBdryOp p) x

private lemma paritySignCLM_eq_zero_iff (u : ControlSpace) : paritySignCLM u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by simpa using congrArg paritySignCLM h, fun h ↦ by simp [h]⟩

theorem mem_leftClampedOp_domain_iff_refl {p : SatelliteConstants} (x : LeftBeamSpace p) :
    x ∈ (leftClampedOp p).domain ↔ (beamReflectionEquiv p).symm x ∈ (rightClampedOp p).domain := by
  rw [mem_leftClampedOp_domain_iff, mem_rightClampedOp_domain_iff]
  refine ⟨fun ⟨hx, hb⟩ ↦
      ⟨(mem_rightSysOp_domain_iff _).mpr ((mem_leftSysOp_domain_iff _).mp hx), ?_⟩,
    fun ⟨hx, hb⟩ ↦
      ⟨(mem_leftSysOp_domain_iff _).mpr ((mem_rightSysOp_domain_iff _).mp hx), ?_⟩⟩
  · change paritySignCLM (rightBdryOp p ⟨(beamReflectionEquiv p).symm x, _⟩) = 0 at hb
    rwa [paritySignCLM_eq_zero_iff] at hb
  · change paritySignCLM (rightBdryOp p ⟨(beamReflectionEquiv p).symm x, _⟩) = 0
    rw [hb, map_zero]

/-- Left-beam contraction semigroup `T_l(t)` generated by `A_l = leftClampedOp p`. -/
def leftBeamSemigroup (p : SatelliteConstants) : ContractionSemigroup (LeftBeamSpace p) :=
  (rightBeamSemigroup p).similarIsometry (beamReflectionEquiv p)

@[simp]
theorem leftBeamSemigroup_generator (p : SatelliteConstants) :
    (leftBeamSemigroup p).toStronglyContinuousSemigroup.generator = leftClampedOp p := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext x
    rw [StronglyContinuousSemigroup.generator_domain, leftBeamSemigroup,
      ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.mem_similar_domain_iff,
      ← (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator_domain,
      rightBeamSemigroup_generator, mem_leftClampedOp_domain_iff_refl]; rfl
  · have hx_sim : x ∈ ((rightBeamSemigroup p).toStronglyContinuousSemigroup.similar
        (beamReflectionEquiv p).toContinuousLinearEquiv).domain := by
      rw [← ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup]
      change x ∈ (leftBeamSemigroup p).toStronglyContinuousSemigroup.domain
      rwa [← (leftBeamSemigroup p).toStronglyContinuousSemigroup.generator_domain]
    have hsim := (rightBeamSemigroup p).toStronglyContinuousSemigroup.similar_generator_apply
      (beamReflectionEquiv p).toContinuousLinearEquiv hx_sim
    have hsg_eq : (leftBeamSemigroup p).toStronglyContinuousSemigroup =
        (rightBeamSemigroup p).toStronglyContinuousSemigroup.similar
          (beamReflectionEquiv p).toContinuousLinearEquiv :=
      ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup _ _
    have heq : (leftBeamSemigroup p).toStronglyContinuousSemigroup.generator ⟨x, hx₁⟩ =
        ((rightBeamSemigroup p).toStronglyContinuousSemigroup.similar
          (beamReflectionEquiv p).toContinuousLinearEquiv).generator
          ⟨x, by rw [StronglyContinuousSemigroup.generator_domain]; exact hx_sim⟩ :=
      (LinearPMap.ext_iff.mp (congrArg StronglyContinuousSemigroup.generator hsg_eq)).2
        (hf := hx₁) (hg := _)
    rw [heq, hsim]
    have hrx : (beamReflectionEquiv p).symm x ∈
        (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator.domain := by
      rw [StronglyContinuousSemigroup.generator_domain]
      exact ((rightBeamSemigroup p).toStronglyContinuousSemigroup.mem_similar_domain_iff
        (beamReflectionEquiv p).toContinuousLinearEquiv x).mp hx_sim
    have hgen : (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator
        ⟨(beamReflectionEquiv p).symm x, hrx⟩ =
        rightClampedOp p ⟨(beamReflectionEquiv p).symm x,
          (mem_leftClampedOp_domain_iff_refl x).mp hx₂⟩ :=
      (LinearPMap.ext_iff.mp (rightBeamSemigroup_generator p)).2 (hf := hrx)
        (hg := (mem_leftClampedOp_domain_iff_refl x).mp hx₂)
    change beamReflectionEquiv p
        ((rightBeamSemigroup p).toStronglyContinuousSemigroup.generator
          ⟨(beamReflectionEquiv p).symm x, hrx⟩) =
      leftClampedOp p ⟨x, hx₂⟩
    rw [hgen, rightClampedOp_apply, leftClampedOp_apply]; rfl

/-- Bounded right inverse `H_l : ℝ² →L[ℝ] X_l` of `ℬ_l` defined by
`H_l u = beamReflectionEquiv p (H_r (J u))`. -/
def leftH (p : SatelliteConstants) : ControlSpace →L[ℝ] LeftBeamSpace p :=
  ((beamReflectionEquiv p).toContinuousLinearEquiv : RightBeamSpace p →L[ℝ] LeftBeamSpace p).comp
    ((rightH p).comp paritySignCLM)

@[simp]
theorem leftH_apply (p : SatelliteConstants) (u : ControlSpace) :
    leftH p u = beamReflectionEquiv p (rightH p (paritySignCLM u)) := by rfl

theorem leftH_mem_domain (p : SatelliteConstants) (u : ControlSpace) :
    leftH p u ∈ (leftSysOp p).domain :=
  (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
    ((mem_rightSysOp_domain_iff _).mp (rightH_mem_domain p (paritySignCLM u))))

theorem leftBdryOp_leftH (p : SatelliteConstants) (u : ControlSpace) :
    leftBdryOp p ⟨leftH p u, leftSysOp_domain_le_leftBdryOp p (leftH_mem_domain p u)⟩ = u := by
  have h1 := leftBdryOp_apply_refl ⟨rightH p (paritySignCLM u), rightH_mem_domain p _⟩
  rw [rightBdryOp_rightH, paritySignCLM_idem] at h1
  exact h1

theorem leftObsOp_leftH (p : SatelliteConstants) (u : ControlSpace) :
    leftObsOp p ⟨leftH p u, leftH_mem_domain p u⟩ = 0 := by
  have h1 := leftObsOp_apply_refl ⟨rightH p (paritySignCLM u), rightH_mem_domain p _⟩
  rw [rightObsOp_rightH, map_zero] at h1
  exact h1

/-- Bounded linear operator `𝒜_l H_l : ControlSpace →L[ℝ] LeftBeamSpace p`. -/
def leftSysRightInverse (p : SatelliteConstants) : ControlSpace →L[ℝ] LeftBeamSpace p :=
  ((beamReflectionEquiv p).toContinuousLinearEquiv : RightBeamSpace p →L[ℝ] LeftBeamSpace p).comp
    ((rightSysRightInverse p).comp paritySignCLM)

theorem leftSysRightInverse_apply (p : SatelliteConstants) (u : ControlSpace) :
    leftSysRightInverse p u = leftSysOp p ⟨leftH p u, leftH_mem_domain p u⟩ := by
  have h1 := leftSysOp_apply_refl ⟨rightH p (paritySignCLM u), rightH_mem_domain p _⟩
  change beamReflectionEquiv p (rightSysRightInverse p (paritySignCLM u)) = _
  rw [rightSysRightInverse_apply, ← h1]; rfl

/-! ### 2. Combined Two-Beam Operators `(𝒜_b, ℬ_b, 𝒞_b)` and Contraction Semigroup `T_b` -/

/-- Domain `D(𝒜_b) = {(x_l, x_r) ∈ D(𝒜_l) × D(𝒜_r) | ℬ_l x_l = ℬ_r x_r}` of the combined
two-beam operator. -/
def beamSysDomain (p : SatelliteConstants) : Submodule ℝ (BeamSpace p) where
  carrier := {x : BeamSpace p | ∃ (hxl : x.fst ∈ (leftSysOp p).domain)
    (hxr : x.snd ∈ (rightSysOp p).domain),
    leftBdryOp p ⟨x.fst, leftSysOp_domain_le_leftBdryOp p hxl⟩ =
      rightBdryOp p ⟨x.snd, rightSysOp_domain_le_rightBdryOp p hxr⟩}
  zero_mem' := ⟨(leftSysOp p).domain.zero_mem, (rightSysOp p).domain.zero_mem, by
    change leftBdryOp p 0 = rightBdryOp p 0; rw [LinearPMap.map_zero, LinearPMap.map_zero]⟩
  add_mem' := by
    rintro x y ⟨hxl, hxr, heqx⟩ ⟨hyl, hyr, heqy⟩
    refine ⟨(leftSysOp p).domain.add_mem hxl hyl, (rightSysOp p).domain.add_mem hxr hyr, ?_⟩
    have hl : (⟨(x + y).fst, leftSysOp_domain_le_leftBdryOp p
          ((leftSysOp p).domain.add_mem hxl hyl)⟩ : (leftBdryOp p).domain) =
        ⟨x.fst, leftSysOp_domain_le_leftBdryOp p hxl⟩ +
          ⟨y.fst, leftSysOp_domain_le_leftBdryOp p hyl⟩ := rfl
    have hr : (⟨(x + y).snd, rightSysOp_domain_le_rightBdryOp p
          ((rightSysOp p).domain.add_mem hxr hyr)⟩ : (rightBdryOp p).domain) =
        ⟨x.snd, rightSysOp_domain_le_rightBdryOp p hxr⟩ +
          ⟨y.snd, rightSysOp_domain_le_rightBdryOp p hyr⟩ := rfl
    rw [hl, hr, LinearPMap.map_add, LinearPMap.map_add, heqx, heqy]
  smul_mem' := by
    rintro c x ⟨hxl, hxr, heqx⟩
    refine ⟨(leftSysOp p).domain.smul_mem c hxl, (rightSysOp p).domain.smul_mem c hxr, ?_⟩
    have hl : (⟨(c • x).fst, leftSysOp_domain_le_leftBdryOp p
          ((leftSysOp p).domain.smul_mem c hxl)⟩ : (leftBdryOp p).domain) =
        c • ⟨x.fst, leftSysOp_domain_le_leftBdryOp p hxl⟩ := rfl
    have hr : (⟨(c • x).snd, rightSysOp_domain_le_rightBdryOp p
          ((rightSysOp p).domain.smul_mem c hxr)⟩ : (rightBdryOp p).domain) =
        c • ⟨x.snd, rightSysOp_domain_le_rightBdryOp p hxr⟩ := rfl
    rw [hl, hr, LinearPMap.map_smul, LinearPMap.map_smul, heqx]

@[simp]
theorem mem_beamSysDomain_iff {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ beamSysDomain p ↔ ∃ (hxl : x.fst ∈ (leftSysOp p).domain)
      (hxr : x.snd ∈ (rightSysOp p).domain),
      leftBdryOp p ⟨x.fst, leftSysOp_domain_le_leftBdryOp p hxl⟩ =
        rightBdryOp p ⟨x.snd, rightSysOp_domain_le_rightBdryOp p hxr⟩ := by rfl

theorem beamSysDomain_left_mem {p : SatelliteConstants} {x : BeamSpace p}
    (hx : x ∈ beamSysDomain p) : x.fst ∈ (leftSysOp p).domain :=
  ((mem_beamSysDomain_iff x).mp hx).choose

theorem beamSysDomain_right_mem {p : SatelliteConstants} {x : BeamSpace p}
    (hx : x ∈ beamSysDomain p) : x.snd ∈ (rightSysOp p).domain :=
  ((mem_beamSysDomain_iff x).mp hx).choose_spec.choose

theorem beamSysDomain_bdry_eq {p : SatelliteConstants} {x : BeamSpace p}
    (hx : x ∈ beamSysDomain p) :
    leftBdryOp p ⟨x.fst, leftSysOp_domain_le_leftBdryOp p (beamSysDomain_left_mem hx)⟩ =
      rightBdryOp p ⟨x.snd, rightSysOp_domain_le_rightBdryOp p (beamSysDomain_right_mem hx)⟩ :=
  ((mem_beamSysDomain_iff x).mp hx).choose_spec.choose_spec

/-- Unconstrained combined beam operator `𝒜_b = \mathrm{diag}(𝒜_l, 𝒜_r)` on `beamSysDomain p`. -/
def beamSysOp (p : SatelliteConstants) : BeamSpace p →ₗ.[ℝ] BeamSpace p where
  domain := beamSysDomain p
  toFun :=
    { toFun := fun x ↦ toLp 2
        (leftSysOp p ⟨x.1.fst, beamSysDomain_left_mem x.2⟩,
          rightSysOp p ⟨x.1.snd, beamSysDomain_right_mem x.2⟩)
      map_add' := fun x y ↦ by
        apply ofLp_injective 2; apply Prod.ext
        · have hl : (⟨(x + y).1.fst, beamSysDomain_left_mem (x + y).2⟩ : (leftSysOp p).domain) =
              ⟨x.1.fst, beamSysDomain_left_mem x.2⟩ + ⟨y.1.fst, beamSysDomain_left_mem y.2⟩ := rfl
          change leftSysOp p _ = leftSysOp p _ + leftSysOp p _
          rw [hl, LinearPMap.map_add]
        · have hr : (⟨(x + y).1.snd, beamSysDomain_right_mem (x + y).2⟩ : (rightSysOp p).domain) =
              ⟨x.1.snd, beamSysDomain_right_mem x.2⟩ + ⟨y.1.snd, beamSysDomain_right_mem y.2⟩ := rfl
          change rightSysOp p _ = rightSysOp p _ + rightSysOp p _
          rw [hr, LinearPMap.map_add]
      map_smul' := fun c x ↦ by
        apply ofLp_injective 2; apply Prod.ext
        · have hl : (⟨(c • x).1.fst, beamSysDomain_left_mem (c • x).2⟩ : (leftSysOp p).domain) =
              c • ⟨x.1.fst, beamSysDomain_left_mem x.2⟩ := rfl
          change leftSysOp p _ = c • leftSysOp p _
          rw [hl, LinearPMap.map_smul]
        · have hr : (⟨(c • x).1.snd, beamSysDomain_right_mem (c • x).2⟩ :
              (rightSysOp p).domain) = c • ⟨x.1.snd, beamSysDomain_right_mem x.2⟩ := rfl
          change rightSysOp p _ = c • rightSysOp p _
          rw [hr, LinearPMap.map_smul] }

@[simp]
theorem mem_beamSysOp_domain_iff {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ (beamSysOp p).domain ↔ x ∈ beamSysDomain p := by rfl

theorem beamSysOp_domain_eq (p : SatelliteConstants) :
    (beamSysOp p).domain = beamSysDomain p :=
  Submodule.ext mem_beamSysOp_domain_iff

@[simp]
theorem beamSysOp_apply_fst (p : SatelliteConstants) (x : (beamSysOp p).domain) :
    (beamSysOp p x).fst = leftSysOp p ⟨x.1.fst,
      beamSysDomain_left_mem ((mem_beamSysOp_domain_iff x.1).mp x.2)⟩ := by rfl

@[simp]
theorem beamSysOp_apply_snd (p : SatelliteConstants) (x : (beamSysOp p).domain) :
    (beamSysOp p x).snd = rightSysOp p ⟨x.1.snd,
      beamSysDomain_right_mem ((mem_beamSysOp_domain_iff x.1).mp x.2)⟩ := by rfl

/-- Combined beam virtual boundary input operator
`ℬ_b (x_l, x_r) = (1/2) ℬ_l x_l + (1/2) ℬ_r x_r` on `beamSysDomain p`. -/
def beamBdryOp (p : SatelliteConstants) : BeamSpace p →ₗ.[ℝ] ControlSpace where
  domain := beamSysDomain p
  toFun :=
    { toFun := fun x ↦
        (1 / 2 : ℝ) • leftBdryOp p ⟨x.1.fst, leftSysOp_domain_le_leftBdryOp p
            (beamSysDomain_left_mem x.2)⟩ +
          (1 / 2 : ℝ) • rightBdryOp p ⟨x.1.snd, rightSysOp_domain_le_rightBdryOp p
            (beamSysDomain_right_mem x.2)⟩
      map_add' := fun x y ↦ by
        have hl : (⟨(x + y).1.fst, leftSysOp_domain_le_leftBdryOp p
              (beamSysDomain_left_mem (x + y).2)⟩ : (leftBdryOp p).domain) =
            ⟨x.1.fst, leftSysOp_domain_le_leftBdryOp p (beamSysDomain_left_mem x.2)⟩ +
              ⟨y.1.fst, leftSysOp_domain_le_leftBdryOp p (beamSysDomain_left_mem y.2)⟩ := rfl
        have hr : (⟨(x + y).1.snd, rightSysOp_domain_le_rightBdryOp p
              (beamSysDomain_right_mem (x + y).2)⟩ : (rightBdryOp p).domain) =
            ⟨x.1.snd, rightSysOp_domain_le_rightBdryOp p (beamSysDomain_right_mem x.2)⟩ +
              ⟨y.1.snd, rightSysOp_domain_le_rightBdryOp p (beamSysDomain_right_mem y.2)⟩ := rfl
        change (1 / 2 : ℝ) • leftBdryOp p _ + (1 / 2 : ℝ) • rightBdryOp p _ = _
        rw [hl, hr, LinearPMap.map_add, LinearPMap.map_add, smul_add, smul_add]; abel
      map_smul' := fun c x ↦ by
        have hl : (⟨(c • x).1.fst, leftSysOp_domain_le_leftBdryOp p
              (beamSysDomain_left_mem (c • x).2)⟩ : (leftBdryOp p).domain) =
            c • ⟨x.1.fst, leftSysOp_domain_le_leftBdryOp p (beamSysDomain_left_mem x.2)⟩ := rfl
        have hr : (⟨(c • x).1.snd, rightSysOp_domain_le_rightBdryOp p
              (beamSysDomain_right_mem (c • x).2)⟩ : (rightBdryOp p).domain) =
            c • ⟨x.1.snd, rightSysOp_domain_le_rightBdryOp p (beamSysDomain_right_mem x.2)⟩ := rfl
        change (1 / 2 : ℝ) • leftBdryOp p _ + (1 / 2 : ℝ) • rightBdryOp p _ = _
        rw [hl, hr, LinearPMap.map_smul, LinearPMap.map_smul, smul_add,
          smul_comm (1 / 2 : ℝ) c, smul_comm (1 / 2 : ℝ) c]; rfl }

@[simp]
theorem mem_beamBdryOp_domain_iff {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ (beamBdryOp p).domain ↔ x ∈ beamSysDomain p := by rfl

theorem beamBdryOp_domain_eq (p : SatelliteConstants) :
    (beamBdryOp p).domain = beamSysDomain p :=
  Submodule.ext mem_beamBdryOp_domain_iff

theorem beamSysOp_domain_le_beamBdryOp (p : SatelliteConstants) :
    (beamSysOp p).domain ≤ (beamBdryOp p).domain :=
  fun _ hx ↦ hx

theorem beamBdryOp_eq_left (p : SatelliteConstants) (x : (beamBdryOp p).domain) :
    beamBdryOp p x =
      leftBdryOp p ⟨x.1.fst, leftSysOp_domain_le_leftBdryOp p
        (beamSysDomain_left_mem ((mem_beamBdryOp_domain_iff x.1).mp x.2))⟩ := by
  change (1 / 2 : ℝ) • leftBdryOp p _ + (1 / 2 : ℝ) • rightBdryOp p _ = _
  rw [← beamSysDomain_bdry_eq ((mem_beamBdryOp_domain_iff x.1).mp x.2), ← add_smul]
  norm_num

theorem beamBdryOp_eq_right (p : SatelliteConstants) (x : (beamBdryOp p).domain) :
    beamBdryOp p x =
      rightBdryOp p ⟨x.1.snd, rightSysOp_domain_le_rightBdryOp p
        (beamSysDomain_right_mem ((mem_beamBdryOp_domain_iff x.1).mp x.2))⟩ :=
  (beamBdryOp_eq_left p x).trans (beamSysDomain_bdry_eq ((mem_beamBdryOp_domain_iff x.1).mp x.2))

/-- Combined beam virtual boundary observation operator `𝒞_b (x_l, x_r) = 𝒞_l x_l + 𝒞_r x_r`. -/
def beamObsOp (p : SatelliteConstants) : (beamSysOp p).domain →ₗ[ℝ] ControlSpace where
  toFun x :=
    leftObsOp p ⟨x.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff x.1).mp x.2)⟩ +
      rightObsOp p ⟨x.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff x.1).mp x.2)⟩
  map_add' x y := by
    have hl : (⟨(x + y).1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp (x + y).2)⟩ :
          (leftSysOp p).domain) =
        ⟨x.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp x.2)⟩ +
          ⟨y.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp y.2)⟩ := rfl
    have hr : (⟨(x + y).1.snd, beamSysDomain_right_mem
          ((mem_beamSysOp_domain_iff _).mp (x + y).2)⟩ : (rightSysOp p).domain) =
        ⟨x.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp x.2)⟩ +
          ⟨y.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp y.2)⟩ := rfl
    change leftObsOp p _ + rightObsOp p _ = _
    rw [hl, hr, map_add, map_add]; abel
  map_smul' c x := by
    have hl : (⟨(c • x).1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp (c • x).2)⟩ :
          (leftSysOp p).domain) =
        c • ⟨x.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp x.2)⟩ := rfl
    have hr : (⟨(c • x).1.snd, beamSysDomain_right_mem
          ((mem_beamSysOp_domain_iff _).mp (c • x).2)⟩ : (rightSysOp p).domain) =
        c • ⟨x.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp x.2)⟩ := rfl
    change leftObsOp p _ + rightObsOp p _ = _
    rw [hl, hr, map_smul, map_smul, smul_add]; rfl

@[simp]
theorem beamObsOp_apply (p : SatelliteConstants) (x : (beamSysOp p).domain) :
    beamObsOp p x =
      leftObsOp p ⟨x.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff x.1).mp x.2)⟩ +
        rightObsOp p
          ⟨x.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff x.1).mp x.2)⟩ := by
  rfl

/-- Exact energy power-balance identity on the combined beam system:
`⟪x, 𝒜_b x⟫_{X_b} = -γ (‖(ρ a)⁻¹ x_l.mom‖² + ‖(ρ a)⁻¹ x_r.mom‖²) + ⟪ℬ_b x, 𝒞_b x⟫`. -/
theorem beamSysOp_inner_eq (p : SatelliteConstants) (x : (beamSysOp p).domain) :
    ⟪(x : BeamSpace p), beamSysOp p x⟫_ℝ =
      -p.γ * (‖(p.ρa)⁻¹ • x.1.fst.mom‖ ^ 2 + ‖(p.ρa)⁻¹ • x.1.snd.mom‖ ^ 2) +
        ⟪beamBdryOp p ⟨x.1, beamSysOp_domain_le_beamBdryOp p x.2⟩, beamObsOp p x⟫_ℝ := by
  have hx := (mem_beamSysOp_domain_iff x.1).mp x.2
  have hl := leftSysOp_inner_eq p ⟨x.1.fst, beamSysDomain_left_mem hx⟩
  have hr := rightSysOp_inner_eq p ⟨x.1.snd, beamSysDomain_right_mem hx⟩
  change ⟪x.1.fst, (beamSysOp p x).fst⟫_ℝ + ⟪x.1.snd, (beamSysOp p x).snd⟫_ℝ = _
  rw [beamSysOp_apply_fst, beamSysOp_apply_snd, hl, hr, beamObsOp_apply,
    inner_add_right, ← beamBdryOp_eq_left p ⟨x.1, beamSysOp_domain_le_beamBdryOp p x.2⟩,
    ← beamBdryOp_eq_right p ⟨x.1, beamSysOp_domain_le_beamBdryOp p x.2⟩]
  ring

/-- Dissipation inequality `⟪x, 𝒜_b x⟫_{X_b} ≤ ⟪ℬ_b x, 𝒞_b x⟫` on `beamSysDomain p`. -/
theorem beamSysOp_inner_le (p : SatelliteConstants) (x : (beamSysOp p).domain) :
    ⟪(x : BeamSpace p), beamSysOp p x⟫_ℝ ≤
      ⟪beamBdryOp p ⟨x.1, beamSysOp_domain_le_beamBdryOp p x.2⟩, beamObsOp p x⟫_ℝ := by
  rw [beamSysOp_inner_eq]
  nlinarith [p.γ_pos, sq_nonneg ‖(p.ρa)⁻¹ • x.1.fst.mom‖, sq_nonneg ‖(p.ρa)⁻¹ • x.1.snd.mom‖]

/-- Clamped combined beam generator `A_b = 𝒜_b|_{ker ℬ_b}` on `BeamSpace p`. -/
def beamClampedOp (p : SatelliteConstants) : BeamSpace p →ₗ.[ℝ] BeamSpace p :=
  clampedOperator (beamSysOp p) (beamBdryOp p) (beamSysOp_domain_le_beamBdryOp p)

theorem beamClampedOp_def (p : SatelliteConstants) : beamClampedOp p =
    clampedOperator (beamSysOp p) (beamBdryOp p) (beamSysOp_domain_le_beamBdryOp p) := by rfl

@[simp]
theorem mem_beamClampedOp_domain_iff {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ (beamClampedOp p).domain ↔ ∃ hx : x ∈ (beamSysOp p).domain,
      beamBdryOp p ⟨x, beamSysOp_domain_le_beamBdryOp p hx⟩ = 0 := by
  rw [beamClampedOp_def, clampedOperator_domain, mem_clampedDomain_iff]

theorem beamClampedOp_apply {p : SatelliteConstants} (x : (beamClampedOp p).domain) :
    beamClampedOp p x = beamSysOp p ⟨x.1, ((mem_beamClampedOp_domain_iff x.1).mp x.2).1⟩ := by
  exact clampedOperator_apply (beamSysOp p) (beamBdryOp p) (beamSysOp_domain_le_beamBdryOp p) x

theorem mem_beamClampedOp_domain_iff_prod {p : SatelliteConstants} (x : BeamSpace p) :
    x ∈ (beamClampedOp p).domain ↔
      x.fst ∈ (leftClampedOp p).domain ∧ x.snd ∈ (rightClampedOp p).domain := by
  rw [mem_beamClampedOp_domain_iff]
  constructor
  · rintro ⟨hx, hb⟩
    have hx' := (mem_beamSysOp_domain_iff x).mp hx
    refine ⟨(mem_leftClampedOp_domain_iff _).mpr ⟨beamSysDomain_left_mem hx', ?_⟩,
      (mem_rightClampedOp_domain_iff _).mpr ⟨beamSysDomain_right_mem hx', ?_⟩⟩
    · rw [← beamBdryOp_eq_left p ⟨x, beamSysOp_domain_le_beamBdryOp p hx⟩]; exact hb
    · rw [← beamBdryOp_eq_right p ⟨x, beamSysOp_domain_le_beamBdryOp p hx⟩]; exact hb
  · rintro ⟨hxl, hxr⟩
    obtain ⟨hx_l, hbl⟩ := (mem_leftClampedOp_domain_iff _).mp hxl
    obtain ⟨hx_r, hbr⟩ := (mem_rightClampedOp_domain_iff _).mp hxr
    refine ⟨(mem_beamSysOp_domain_iff _).mpr ⟨hx_l, hx_r, hbl.trans hbr.symm⟩, ?_⟩
    rw [beamBdryOp_eq_left]; exact hbl

/-- Combined beam contraction semigroup `T_b(t) = \mathrm{diag}(T_l(t), T_r(t))` generated by
`A_b = beamClampedOp p`. -/
def beamSemigroup (p : SatelliteConstants) : ContractionSemigroup (BeamSpace p) :=
  (leftBeamSemigroup p).prodL2 (rightBeamSemigroup p)

@[simp]
theorem beamSemigroup_generator (p : SatelliteConstants) :
    (beamSemigroup p).toStronglyContinuousSemigroup.generator = beamClampedOp p := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext x
    rw [StronglyContinuousSemigroup.generator_domain, beamSemigroup,
      ContractionSemigroup.prodL2_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.mem_prodL2_domain_iff,
      ← (leftBeamSemigroup p).toStronglyContinuousSemigroup.generator_domain,
      ← (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator_domain,
      leftBeamSemigroup_generator, rightBeamSemigroup_generator, mem_beamClampedOp_domain_iff_prod]
  · have hx_prod : x ∈
        ((leftBeamSemigroup p).toStronglyContinuousSemigroup.prodL2
          (rightBeamSemigroup p).toStronglyContinuousSemigroup).generator.domain := by
      rw [← ContractionSemigroup.prodL2_toStronglyContinuousSemigroup]; exact hx₁
    have hp := StronglyContinuousSemigroup.prodL2_generator_apply
      (leftBeamSemigroup p).toStronglyContinuousSemigroup
      (rightBeamSemigroup p).toStronglyContinuousSemigroup ⟨x, hx_prod⟩
    have hsg_eq : (beamSemigroup p).toStronglyContinuousSemigroup =
        (leftBeamSemigroup p).toStronglyContinuousSemigroup.prodL2
          (rightBeamSemigroup p).toStronglyContinuousSemigroup :=
      ContractionSemigroup.prodL2_toStronglyContinuousSemigroup _ _
    have heq : (beamSemigroup p).toStronglyContinuousSemigroup.generator ⟨x, hx₁⟩ =
        ((leftBeamSemigroup p).toStronglyContinuousSemigroup.prodL2
          (rightBeamSemigroup p).toStronglyContinuousSemigroup).generator ⟨x, hx_prod⟩ :=
      (LinearPMap.ext_iff.mp (congrArg StronglyContinuousSemigroup.generator hsg_eq)).2
        (hf := hx₁) (hg := hx_prod)
    rw [heq, hp]
    have hx_l : x.fst ∈ (leftClampedOp p).domain :=
      ((mem_beamClampedOp_domain_iff_prod x).mp hx₂).1
    have hx_r : x.snd ∈ (rightClampedOp p).domain :=
      ((mem_beamClampedOp_domain_iff_prod x).mp hx₂).2
    have hxl_dom : x.fst ∈
        (leftBeamSemigroup p).toStronglyContinuousSemigroup.generator.domain := by
      rw [leftBeamSemigroup_generator]; exact hx_l
    have hxr_dom : x.snd ∈
        (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator.domain := by
      rw [rightBeamSemigroup_generator]; exact hx_r
    have hl := (LinearPMap.ext_iff.mp (leftBeamSemigroup_generator p)).2
      (hf := hxl_dom) (hg := hx_l)
    have hr := (LinearPMap.ext_iff.mp (rightBeamSemigroup_generator p)).2
      (hf := hxr_dom) (hg := hx_r)
    change toLp 2 ((leftBeamSemigroup p).toStronglyContinuousSemigroup.generator ⟨x.fst, hxl_dom⟩,
      (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator ⟨x.snd, hxr_dom⟩) =
      beamClampedOp p ⟨x, hx₂⟩
    rw [hl, hr, leftClampedOp_apply, rightClampedOp_apply, beamClampedOp_apply]
    apply ofLp_injective 2; apply Prod.ext <;> rfl

/-- Bounded right inverse `H_b : ℝ² →L[ℝ] X_b` of `ℬ_b` lifting `u` to `(H_l u, H_r u)`. -/
def beamH (p : SatelliteConstants) : ControlSpace →L[ℝ] BeamSpace p :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (LeftBeamSpace p) (RightBeamSpace p)).symm :
    LeftBeamSpace p × RightBeamSpace p →L[ℝ] BeamSpace p).comp
    ((leftH p).prod (rightH p))

@[simp]
theorem beamH_apply_fst (p : SatelliteConstants) (u : ControlSpace) :
    (beamH p u).fst = leftH p u := by rfl

@[simp]
theorem beamH_apply_snd (p : SatelliteConstants) (u : ControlSpace) :
    (beamH p u).snd = rightH p u := by rfl

theorem beamH_mem_domain (p : SatelliteConstants) (u : ControlSpace) :
    beamH p u ∈ (beamSysOp p).domain :=
  (mem_beamSysOp_domain_iff _).mpr
    ⟨leftH_mem_domain p u, rightH_mem_domain p u,
      (leftBdryOp_leftH p u).trans (rightBdryOp_rightH p u).symm⟩

theorem beamBdryOp_beamH (p : SatelliteConstants) (u : ControlSpace) :
    beamBdryOp p ⟨beamH p u, beamSysOp_domain_le_beamBdryOp p (beamH_mem_domain p u)⟩ = u := by
  have h1 := beamBdryOp_eq_right p
    ⟨beamH p u, beamSysOp_domain_le_beamBdryOp p (beamH_mem_domain p u)⟩
  rw [h1]; exact rightBdryOp_rightH p u

theorem beamObsOp_beamH (p : SatelliteConstants) (u : ControlSpace) :
    beamObsOp p ⟨beamH p u, beamH_mem_domain p u⟩ = 0 := by
  rw [beamObsOp_apply]
  change leftObsOp p ⟨leftH p u, leftH_mem_domain p u⟩ +
    rightObsOp p ⟨rightH p u, rightH_mem_domain p u⟩ = 0
  rw [leftObsOp_leftH, rightObsOp_rightH, add_zero]

/-- Bounded linear operator `𝒜_b H_b : ControlSpace →L[ℝ] BeamSpace p`. -/
def beamSysRightInverse (p : SatelliteConstants) : ControlSpace →L[ℝ] BeamSpace p :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (LeftBeamSpace p) (RightBeamSpace p)).symm :
    LeftBeamSpace p × RightBeamSpace p →L[ℝ] BeamSpace p).comp
    ((leftSysRightInverse p).prod (rightSysRightInverse p))

theorem beamSysRightInverse_apply (p : SatelliteConstants) (u : ControlSpace) :
    beamSysRightInverse p u = beamSysOp p ⟨beamH p u, beamH_mem_domain p u⟩ := by
  apply ofLp_injective 2; apply Prod.ext
  · change leftSysRightInverse p u = leftSysOp p ⟨leftH p u, _⟩
    exact leftSysRightInverse_apply p u
  · change rightSysRightInverse p u = rightSysOp p ⟨rightH p u, _⟩
    exact rightSysRightInverse_apply p u

end Papers.arxiv_2204_03292
end
