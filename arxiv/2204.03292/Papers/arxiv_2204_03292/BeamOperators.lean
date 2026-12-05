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
public import Papers.arxiv_2204_03292.BeamSpaces
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Right Euler–Bernoulli Beam Boundary Operators and Contraction Semigroup

This module constructs the unconstrained right solar-panel port-Hamiltonian operators
`(𝒜_r, ℬ_r, 𝒞_r)` on the weighted energy Hilbert space `RightBeamSpace p` of Govindaraj,
Humaloja, and Paunonen (`arXiv:2204.03292`) under standard Lean axioms, proves the exact
Green-identity power balance, establishes `0 ∈ ρ(A_r)` and `m`-dissipativity, generates the
contraction semigroup `T_r`, and builds the bounded right inverse `H_r`.

## Main declarations

* `Papers.arxiv_2204_03292.rightSysDomain`, `Papers.arxiv_2204_03292.rightSysOp`,
  `Papers.arxiv_2204_03292.rightBdryOp`, `Papers.arxiv_2204_03292.rightObsOp`,
  `Papers.arxiv_2204_03292.rightClampedOp` — right solar panel port-Hamiltonian operators and
  clamped generator `A_r`.
* `Papers.arxiv_2204_03292.rightSysOp_inner_eq`,
  `Papers.arxiv_2204_03292.rightSysOp_inner_le` — Green-identity power balance and dissipation.
* `Papers.arxiv_2204_03292.zero_mem_resolventSet_rightClampedOp`,
  `Papers.arxiv_2204_03292.isMDissipative_rightClampedOp`,
  `Papers.arxiv_2204_03292.dense_rightClampedOp_domain`,
  `Papers.arxiv_2204_03292.rightBeamSemigroup` — `m`-dissipativity and contraction semigroup
  `T_r`.
* `Papers.arxiv_2204_03292.rightH`, `Papers.arxiv_2204_03292.rightSysRightInverse` —
  bounded right inverse `H_r` of `ℬ_r` and `𝒜_r H_r`.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 2.1 (, Remark 2.5 ) — right-beam domain, operators,
    power balance, bounded right inverse, and contraction semigroup `T_r`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2204_03292

/-! ### 1. Right-Beam Operators `(𝒜_r, ℬ_r, 𝒞_r)` and Green-Identity Power Balance -/

private lemma exists_rightH2_mom {p : SatelliteConstants} {x : RightBeamSpace p}
    (h : ∃ w₁ : RightH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) :
    ∃! w₁ : RightH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁ := by
  rcases h with ⟨w₁, hw₁⟩
  exact ⟨w₁, hw₁, fun w' hw' ↦ rightH2_value_injective (hw'.symm.trans hw₁)⟩

private lemma exists_rightH2_curv {p : SatelliteConstants} {x : RightBeamSpace p}
    (h : ∃ w₂ : RightH2, p.EI • x.curv = Wkp.value 2 w₂ ∧ valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0) :
    ∃! w₂ : RightH2, p.EI • x.curv = Wkp.value 2 w₂ ∧ valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0 := by
  rcases h with ⟨w₂, hw₂, h1, hd1⟩
  exact ⟨w₂, ⟨hw₂, h1, hd1⟩, fun w' ⟨hw', _, _⟩ ↦ rightH2_value_injective (hw'.symm.trans hw₂)⟩

/-- Domain `D(𝒜_r) = {x_r ∈ X_r | ℋ_r x_r ∈ H²(0, 1)², x_{r2}(1) = x'_{r2}(1) = 0}` of the right
solar panel operator. -/
def rightSysDomain (p : SatelliteConstants) : Submodule ℝ (RightBeamSpace p) where
  carrier := {x : RightBeamSpace p |
    (∃ w₁ : RightH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) ∧
    (∃ w₂ : RightH2, p.EI • x.curv = Wkp.value 2 w₂ ∧ valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0)}
  zero_mem' := ⟨⟨0, by simp [← Wkp.valueL_apply]⟩,
    ⟨0, by simp [← Wkp.valueL_apply], map_zero valAt1, map_zero derivAt1⟩⟩
  add_mem' := by
    rintro x y ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂, h1w, hd1w⟩⟩ ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂, h1v, hd1v⟩⟩
    refine ⟨⟨w₁ + v₁, ?_⟩, ⟨w₂ + v₂, ?_, by simp [h1w, h1v], by simp [hd1w, hd1v]⟩⟩
    · rw [BeamStateSpace.add_mom, smul_add, hw₁, hv₁, ← Wkp.valueL_apply, ← Wkp.valueL_apply,
        ← Wkp.valueL_apply, map_add]
    · rw [BeamStateSpace.add_curv, smul_add, hw₂, hv₂, ← Wkp.valueL_apply, ← Wkp.valueL_apply,
        ← Wkp.valueL_apply, map_add]
  smul_mem' := by
    rintro c x ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂, h1w, hd1w⟩⟩
    refine ⟨⟨c • w₁, ?_⟩, ⟨c • w₂, ?_, by simp [h1w], by simp [hd1w]⟩⟩
    · rw [BeamStateSpace.smul_mom, smul_comm (p.ρa)⁻¹ c x.mom, hw₁, ← Wkp.valueL_apply,
        ← Wkp.valueL_apply, map_smul]
    · rw [BeamStateSpace.smul_curv, smul_comm p.EI c x.curv, hw₂, ← Wkp.valueL_apply,
        ← Wkp.valueL_apply, map_smul]

@[simp]
theorem mem_rightSysDomain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    x ∈ rightSysDomain p ↔
      (∃ w₁ : RightH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁) ∧
      (∃ w₂ : RightH2, p.EI • x.curv = Wkp.value 2 w₂ ∧ valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0) := by
  rfl

/-- Constructor verifying membership of `(ρ a w₁, (E I)⁻¹ w₂)` in `rightSysDomain p`. -/
theorem mkRightDom_mem {p : SatelliteConstants} (w₁ w₂ : RightH2) (h1 : valAt1 w₂ = 0)
    (hd1 : derivAt1 w₂ = 0) :
    (⟨p.ρa • Wkp.value 2 w₁, (p.EI)⁻¹ • Wkp.value 2 w₂⟩ : RightBeamSpace p) ∈ rightSysDomain p :=
  (mem_rightSysDomain_iff _).mpr
    ⟨⟨w₁, by dsimp only; rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul]⟩,
      ⟨w₂, by dsimp only; rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul], h1, hd1⟩⟩

/-- Unique `H²(0, 1)` velocity representative `(ρ a)⁻¹ x_{r1}` for `x ∈ rightSysDomain p`. -/
def rightMomH2 {p : SatelliteConstants} (x : rightSysDomain p) : RightH2 :=
  (exists_rightH2_mom ((mem_rightSysDomain_iff x.1).mp x.2).1).choose

/-- Unique `H²(0, 1)` bending-moment representative `E I x_{r2}` for `x ∈ rightSysDomain p`. -/
def rightCurvH2 {p : SatelliteConstants} (x : rightSysDomain p) : RightH2 :=
  (exists_rightH2_curv ((mem_rightSysDomain_iff x.1).mp x.2).2).choose

theorem value_rightMomH2 {p : SatelliteConstants} (x : rightSysDomain p) :
    Wkp.value 2 (rightMomH2 x) = (p.ρa)⁻¹ • (x : RightBeamSpace p).mom :=
  (exists_rightH2_mom ((mem_rightSysDomain_iff x.1).mp x.2).1).choose_spec.1.symm

theorem value_rightCurvH2 {p : SatelliteConstants} (x : rightSysDomain p) :
    Wkp.value 2 (rightCurvH2 x) = p.EI • (x : RightBeamSpace p).curv :=
  (exists_rightH2_curv ((mem_rightSysDomain_iff x.1).mp x.2).2).choose_spec.1.1.symm

theorem valAt1_rightCurvH2 {p : SatelliteConstants} (x : rightSysDomain p) :
    valAt1 (rightCurvH2 x) = 0 :=
  (exists_rightH2_curv ((mem_rightSysDomain_iff x.1).mp x.2).2).choose_spec.1.2.1

theorem derivAt1_rightCurvH2 {p : SatelliteConstants} (x : rightSysDomain p) :
    derivAt1 (rightCurvH2 x) = 0 :=
  (exists_rightH2_curv ((mem_rightSysDomain_iff x.1).mp x.2).2).choose_spec.1.2.2

theorem rightMomH2_eq_of_value {p : SatelliteConstants} {x : rightSysDomain p} {w₁ : RightH2}
    (hw₁ : (p.ρa)⁻¹ • (x : RightBeamSpace p).mom = Wkp.value 2 w₁) : rightMomH2 x = w₁ :=
  rightH2_value_injective ((value_rightMomH2 x).trans hw₁)

theorem rightCurvH2_eq_of_value {p : SatelliteConstants} {x : rightSysDomain p} {w₂ : RightH2}
    (hw₂ : p.EI • (x : RightBeamSpace p).curv = Wkp.value 2 w₂) : rightCurvH2 x = w₂ :=
  rightH2_value_injective ((value_rightCurvH2 x).trans hw₂)

private lemma rightMomH2_add {p : SatelliteConstants} (x y : rightSysDomain p) :
    rightMomH2 (x + y) = rightMomH2 x + rightMomH2 y := by
  apply rightMomH2_eq_of_value
  change (p.ρa)⁻¹ • ((x : RightBeamSpace p).mom + (y : RightBeamSpace p).mom) = _
  rw [smul_add, ← value_rightMomH2 x, ← value_rightMomH2 y, ← Wkp.valueL_apply,
    ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_add]

private lemma rightMomH2_smul {p : SatelliteConstants} (c : ℝ) (x : rightSysDomain p) :
    rightMomH2 (c • x) = c • rightMomH2 x := by
  apply rightMomH2_eq_of_value
  change (p.ρa)⁻¹ • (c • (x : RightBeamSpace p).mom) = _
  rw [smul_comm (p.ρa)⁻¹ c _, ← value_rightMomH2 x, ← Wkp.valueL_apply, ← Wkp.valueL_apply,
    map_smul]

private lemma rightCurvH2_add {p : SatelliteConstants} (x y : rightSysDomain p) :
    rightCurvH2 (x + y) = rightCurvH2 x + rightCurvH2 y := by
  apply rightCurvH2_eq_of_value
  change p.EI • ((x : RightBeamSpace p).curv + (y : RightBeamSpace p).curv) = _
  rw [smul_add, ← value_rightCurvH2 x, ← value_rightCurvH2 y, ← Wkp.valueL_apply,
    ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_add]

private lemma rightCurvH2_smul {p : SatelliteConstants} (c : ℝ) (x : rightSysDomain p) :
    rightCurvH2 (c • x) = c • rightCurvH2 x := by
  apply rightCurvH2_eq_of_value
  change p.EI • (c • (x : RightBeamSpace p).curv) = _
  rw [smul_comm p.EI c _, ← value_rightCurvH2 x, ← Wkp.valueL_apply, ← Wkp.valueL_apply,
    map_smul]

/-- Unconstrained right-beam operator `𝒜_r (x₁, x₂) = (-γ (ρ a)⁻¹ x₁ - (E I x₂)'', ((ρ a)⁻¹ x₁)'')`
on `rightSysDomain p`. -/
def rightSysOp (p : SatelliteConstants) : RightBeamSpace p →ₗ.[ℝ] RightBeamSpace p where
  domain := rightSysDomain p
  toFun :=
    { toFun := fun x ↦ ⟨(-p.γ) • ((p.ρa)⁻¹ • (x : RightBeamSpace p).mom) -
        secondDerivLp (rightCurvH2 x), secondDerivLp (rightMomH2 x)⟩
      map_add' := fun x y ↦ by
        apply BeamStateSpace.ext
        · change (-p.γ) • ((p.ρa)⁻¹ • ((x : RightBeamSpace p).mom + (y : RightBeamSpace p).mom)) -
              secondDerivLp (rightCurvH2 (x + y)) =
            ((-p.γ) • ((p.ρa)⁻¹ • (x : RightBeamSpace p).mom) - secondDerivLp (rightCurvH2 x)) +
              ((-p.γ) • ((p.ρa)⁻¹ • (y : RightBeamSpace p).mom) - secondDerivLp (rightCurvH2 y))
          rw [rightCurvH2_add, map_add, smul_add, smul_add]; abel
        · change secondDerivLp (rightMomH2 (x + y)) =
            secondDerivLp (rightMomH2 x) + secondDerivLp (rightMomH2 y)
          rw [rightMomH2_add, map_add]
      map_smul' := fun c x ↦ by
        apply BeamStateSpace.ext
        · change (-p.γ) • ((p.ρa)⁻¹ • (c • (x : RightBeamSpace p).mom)) -
              secondDerivLp (rightCurvH2 (c • x)) =
            c • ((-p.γ) • ((p.ρa)⁻¹ • (x : RightBeamSpace p).mom) - secondDerivLp (rightCurvH2 x))
          rw [rightCurvH2_smul, map_smul, smul_comm (p.ρa)⁻¹ c, smul_comm (-p.γ) c, smul_sub]
        · change secondDerivLp (rightMomH2 (c • x)) = c • secondDerivLp (rightMomH2 x)
          rw [rightMomH2_smul, map_smul] }

@[simp]
theorem mem_rightSysOp_domain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    x ∈ (rightSysOp p).domain ↔ x ∈ rightSysDomain p := by rfl

theorem rightSysOp_domain_eq (p : SatelliteConstants) :
    (rightSysOp p).domain = rightSysDomain p :=
  Submodule.ext mem_rightSysOp_domain_iff

private def toRightDom {p : SatelliteConstants} (x : (rightSysOp p).domain) : rightSysDomain p :=
  ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩

@[simp]
theorem rightSysOp_apply_mom (p : SatelliteConstants) (x : (rightSysOp p).domain) :
    (rightSysOp p x).mom = (-p.γ) • ((p.ρa)⁻¹ • (x : RightBeamSpace p).mom) -
      secondDerivLp (rightCurvH2 ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩) := by rfl

@[simp]
theorem rightSysOp_apply_curv (p : SatelliteConstants) (x : (rightSysOp p).domain) :
    (rightSysOp p x).curv =
      secondDerivLp (rightMomH2 ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩) := by rfl

/-- Right-beam virtual boundary input operator `ℬ_r x = (w₁(0), w₁'(0))` at the junction `ξ = 0`,
where `w₁ = (ρ a)⁻¹ x_{r1}`. -/
def rightBdryOp (p : SatelliteConstants) : RightBeamSpace p →ₗ.[ℝ] ControlSpace where
  domain := rightSysDomain p
  toFun :=
    { toFun := fun x ↦ mkControl (valAt0 (rightMomH2 x)) (derivAt0 (rightMomH2 x))
      map_add' := fun x y ↦ by
        apply ofLp_injective 2; ext i; fin_cases i <;>
          simp [rightMomH2_add, map_add]
      map_smul' := fun c x ↦ by
        apply ofLp_injective 2; ext i; fin_cases i <;>
          simp [rightMomH2_smul, map_smul] }

@[simp]
theorem mem_rightBdryOp_domain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    x ∈ (rightBdryOp p).domain ↔ x ∈ rightSysDomain p := by rfl

theorem rightBdryOp_domain_eq (p : SatelliteConstants) :
    (rightBdryOp p).domain = rightSysDomain p :=
  Submodule.ext mem_rightBdryOp_domain_iff

theorem rightSysOp_domain_le_rightBdryOp (p : SatelliteConstants) :
    (rightSysOp p).domain ≤ (rightBdryOp p).domain :=
  fun _ hx ↦ (mem_rightBdryOp_domain_iff _).mpr ((mem_rightSysOp_domain_iff _).mp hx)

@[simp]
theorem rightBdryOp_apply (p : SatelliteConstants) (x : (rightBdryOp p).domain) :
    rightBdryOp p x = mkControl
      (valAt0 (rightMomH2 ⟨x.1, (mem_rightBdryOp_domain_iff x.1).mp x.2⟩))
      (derivAt0 (rightMomH2 ⟨x.1, (mem_rightBdryOp_domain_iff x.1).mp x.2⟩)) := by rfl

/-- Right-beam virtual boundary observation operator `𝒞_r x = (w₂'(0), -w₂(0))` at `ξ = 0`, where
`w₂ = E I x_{r2}`. -/
def rightObsOp (p : SatelliteConstants) : (rightSysOp p).domain →ₗ[ℝ] ControlSpace where
  toFun x :=
    mkControl (derivAt0 (rightCurvH2 (toRightDom x))) (-valAt0 (rightCurvH2 (toRightDom x)))
  map_add' x y := by
    have hadd : toRightDom (x + y) = toRightDom x + toRightDom y := rfl
    apply ofLp_injective 2; ext i; fin_cases i
    · simp [hadd, rightCurvH2_add, map_add]
    · simp only [Fin.mk_one, PiLp.add_apply, mkControl_one, hadd, rightCurvH2_add, map_add]
      ring
  map_smul' c x := by
    have hsm : toRightDom (c • x) = c • toRightDom x := rfl
    apply ofLp_injective 2; ext i; fin_cases i
    · simp [hsm, rightCurvH2_smul, map_smul]
    · simp only [Fin.mk_one, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mkControl_one,
        hsm, rightCurvH2_smul, map_smul]
      ring

@[simp]
theorem rightObsOp_apply (p : SatelliteConstants) (x : (rightSysOp p).domain) :
    rightObsOp p x = mkControl
      (derivAt0 (rightCurvH2 ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩))
      (-valAt0 (rightCurvH2 ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩)) := by rfl

/-- Exact energy power-balance identity on the right solar panel:
`⟪x, 𝒜_r x⟫_{X_r} = -γ ‖(ρ a)⁻¹ x.mom‖² + ⟪ℬ_r x, 𝒞_r x⟫`. -/
theorem rightSysOp_inner_eq (p : SatelliteConstants) (x : (rightSysOp p).domain) :
    ⟪(x : RightBeamSpace p), rightSysOp p x⟫_ℝ =
      -p.γ * ‖(p.ρa)⁻¹ • (x : RightBeamSpace p).mom‖ ^ 2 +
        ⟪rightBdryOp p ⟨x.1, rightSysOp_domain_le_rightBdryOp p x.2⟩, rightObsOp p x⟫_ℝ := by
  let x' : rightSysDomain p := ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩
  have h1 : (p.ρa)⁻¹ * ⟪(x : RightBeamSpace p).mom,
      (-p.γ) • ((p.ρa)⁻¹ • (x : RightBeamSpace p).mom) - secondDerivLp (rightCurvH2 x')⟫_ℝ =
      -p.γ * ‖(p.ρa)⁻¹ • (x : RightBeamSpace p).mom‖ ^ 2 -
        ⟪Wkp.value 2 (rightMomH2 x'), secondDerivLp (rightCurvH2 x')⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right, mul_sub, ← real_inner_self_eq_norm_sq,
      ← value_rightMomH2 x']
    have ha : (p.ρa)⁻¹ * (-p.γ * ⟪(x : RightBeamSpace p).mom, Wkp.value 2 (rightMomH2 x')⟫_ℝ) =
        -p.γ * ⟪Wkp.value 2 (rightMomH2 x'), Wkp.value 2 (rightMomH2 x')⟫_ℝ := by
      rw [mul_left_comm, ← real_inner_smul_left, ← value_rightMomH2 x']
    have hb : (p.ρa)⁻¹ * ⟪(x : RightBeamSpace p).mom, secondDerivLp (rightCurvH2 x')⟫_ℝ =
        ⟪Wkp.value 2 (rightMomH2 x'), secondDerivLp (rightCurvH2 x')⟫_ℝ := by
      rw [← real_inner_smul_left, ← value_rightMomH2 x']
    rw [ha, hb]
  have h2 : p.EI * ⟪(x : RightBeamSpace p).curv, secondDerivLp (rightMomH2 x')⟫_ℝ =
      ⟪Wkp.value 2 (rightCurvH2 x'), secondDerivLp (rightMomH2 x')⟫_ℝ := by
    rw [← real_inner_smul_left, ← value_rightCurvH2 x']
  have hgreen := rightH2_green_secondDeriv (rightCurvH2 x') (rightMomH2 x')
  rw [valAt1_rightCurvH2 x', derivAt1_rightCurvH2 x', zero_mul, zero_mul, sub_zero, zero_sub]
    at hgreen
  have hcomm : ⟪secondDerivLp (rightCurvH2 x'), Wkp.value 2 (rightMomH2 x')⟫_ℝ =
      ⟪Wkp.value 2 (rightMomH2 x'), secondDerivLp (rightCurvH2 x')⟫_ℝ := real_inner_comm _ _
  rw [BeamStateSpace.inner_eq, rightSysOp_apply_mom, rightSysOp_apply_curv]
  change (p.ρa)⁻¹ * ⟪(x : RightBeamSpace p).mom,
      (-p.γ) • ((p.ρa)⁻¹ • (x : RightBeamSpace p).mom) - secondDerivLp (rightCurvH2 x')⟫_ℝ +
    p.EI * ⟪(x : RightBeamSpace p).curv, secondDerivLp (rightMomH2 x')⟫_ℝ = _
  rw [h1, h2, controlSpace_inner, rightBdryOp_apply, rightObsOp_apply, mkControl_zero,
    mkControl_one, mkControl_zero, mkControl_one]
  dsimp only [x'] at hgreen hcomm ⊢
  linarith only [hgreen, hcomm]

/-- Dissipation inequality `⟪x, 𝒜_r x⟫_{X_r} ≤ ⟪ℬ_r x, 𝒞_r x⟫` on `rightSysDomain p`. -/
theorem rightSysOp_inner_le (p : SatelliteConstants) (x : (rightSysOp p).domain) :
    ⟪(x : RightBeamSpace p), rightSysOp p x⟫_ℝ ≤
      ⟪rightBdryOp p ⟨x.1, rightSysOp_domain_le_rightBdryOp p x.2⟩, rightObsOp p x⟫_ℝ := by
  rw [rightSysOp_inner_eq]
  nlinarith [p.γ_pos, sq_nonneg ‖(p.ρa)⁻¹ • (x : RightBeamSpace p).mom‖]

/-- Clamped right-beam generator `A_r = 𝒜_r|_{ker ℬ_r}` on `(0, 1)`. -/
def rightClampedOp (p : SatelliteConstants) : RightBeamSpace p →ₗ.[ℝ] RightBeamSpace p :=
  clampedOperator (rightSysOp p) (rightBdryOp p) (rightSysOp_domain_le_rightBdryOp p)

theorem rightClampedOp_def (p : SatelliteConstants) : rightClampedOp p =
    clampedOperator (rightSysOp p) (rightBdryOp p) (rightSysOp_domain_le_rightBdryOp p) := by rfl

@[simp]
theorem mem_rightClampedOp_domain_iff {p : SatelliteConstants} (x : RightBeamSpace p) :
    x ∈ (rightClampedOp p).domain ↔ ∃ hx : x ∈ (rightSysOp p).domain,
      rightBdryOp p ⟨x, rightSysOp_domain_le_rightBdryOp p hx⟩ = 0 := by
  rw [rightClampedOp_def, clampedOperator_domain, mem_clampedDomain_iff]

theorem rightClampedOp_apply {p : SatelliteConstants} (x : (rightClampedOp p).domain) :
    rightClampedOp p x = rightSysOp p ⟨x.1, ((mem_rightClampedOp_domain_iff x.1).mp x.2).1⟩ := by
  exact clampedOperator_apply (rightSysOp p) (rightBdryOp p) (rightSysOp_domain_le_rightBdryOp p) x

/-! ### 2. `0 ∈ ρ(A_r)`, `m`-Dissipativity, Density, and Contraction Semigroup `T_r` -/

private lemma mkControl_zero_zero : mkControl 0 0 = 0 := by
  apply ofLp_injective 2; ext i; fin_cases i <;> simp

private lemma rightH2OfSecondDerivAt0_zero_add (h₁ h₂ : RightIntervalLp) :
    rightH2OfSecondDerivAt0 0 0 (h₁ + h₂) =
      rightH2OfSecondDerivAt0 0 0 h₁ + rightH2OfSecondDerivAt0 0 0 h₂ := by
  refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
    rw [map_sub, map_add, secondDerivLp_rightH2OfSecondDerivAt0,
      secondDerivLp_rightH2OfSecondDerivAt0, secondDerivLp_rightH2OfSecondDerivAt0, sub_self])
    (by rw [map_sub, map_add, valAt0_rightH2OfSecondDerivAt0, valAt0_rightH2OfSecondDerivAt0,
      valAt0_rightH2OfSecondDerivAt0, add_zero, sub_self])
    (by rw [map_sub, map_add, derivAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
      derivAt0_rightH2OfSecondDerivAt0, add_zero, sub_self]))

private lemma rightH2OfSecondDerivAt0_zero_smul (c : ℝ) (h : RightIntervalLp) :
    rightH2OfSecondDerivAt0 0 0 (c • h) = c • rightH2OfSecondDerivAt0 0 0 h := by
  refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
    rw [map_sub, map_smul, secondDerivLp_rightH2OfSecondDerivAt0,
      secondDerivLp_rightH2OfSecondDerivAt0, sub_self])
    (by rw [map_sub, map_smul, valAt0_rightH2OfSecondDerivAt0, valAt0_rightH2OfSecondDerivAt0,
      smul_zero, sub_self])
    (by rw [map_sub, map_smul, derivAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
      smul_zero, sub_self]))

private lemma rightH2OfSecondDerivAt1_zero_add (h₁ h₂ : RightIntervalLp) :
    rightH2OfSecondDerivAt1 0 0 (h₁ + h₂) =
      rightH2OfSecondDerivAt1 0 0 h₁ + rightH2OfSecondDerivAt1 0 0 h₂ := by
  refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at1 (by
    rw [map_sub, map_add, secondDerivLp_rightH2OfSecondDerivAt1,
      secondDerivLp_rightH2OfSecondDerivAt1, secondDerivLp_rightH2OfSecondDerivAt1, sub_self])
    (by rw [map_sub, map_add, valAt1_rightH2OfSecondDerivAt1, valAt1_rightH2OfSecondDerivAt1,
      valAt1_rightH2OfSecondDerivAt1, add_zero, sub_self])
    (by rw [map_sub, map_add, derivAt1_rightH2OfSecondDerivAt1, derivAt1_rightH2OfSecondDerivAt1,
      derivAt1_rightH2OfSecondDerivAt1, add_zero, sub_self]))

private lemma rightH2OfSecondDerivAt1_zero_smul (c : ℝ) (h : RightIntervalLp) :
    rightH2OfSecondDerivAt1 0 0 (c • h) = c • rightH2OfSecondDerivAt1 0 0 h := by
  refine sub_eq_zero.mp (eq_zero_of_secondDerivLp_at1 (by
    rw [map_sub, map_smul, secondDerivLp_rightH2OfSecondDerivAt1,
      secondDerivLp_rightH2OfSecondDerivAt1, sub_self])
    (by rw [map_sub, map_smul, valAt1_rightH2OfSecondDerivAt1, valAt1_rightH2OfSecondDerivAt1,
      smul_zero, sub_self])
    (by rw [map_sub, map_smul, derivAt1_rightH2OfSecondDerivAt1, derivAt1_rightH2OfSecondDerivAt1,
      smul_zero, sub_self]))

private def rightInvMap (p : SatelliteConstants) : RightBeamSpace p →ₗ[ℝ] RightBeamSpace p where
  toFun f :=
    let w₁ := rightH2OfSecondDerivAt0 0 0 (-f.curv)
    let w₂ := rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
    ⟨p.ρa • Wkp.value 2 w₁, (p.EI)⁻¹ • Wkp.value 2 w₂⟩
  map_add' f g := by
    have hw1 : rightH2OfSecondDerivAt0 0 0 (-(f.curv + g.curv)) =
        rightH2OfSecondDerivAt0 0 0 (-f.curv) + rightH2OfSecondDerivAt0 0 0 (-g.curv) := by
      rw [neg_add, rightH2OfSecondDerivAt0_zero_add]
    have hw2 : rightH2OfSecondDerivAt1 0 0 ((f.mom + g.mom) -
          p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-(f.curv + g.curv)))) =
        rightH2OfSecondDerivAt1 0 0
          (f.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-f.curv))) +
        rightH2OfSecondDerivAt1 0 0
          (g.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-g.curv))) := by
      rw [hw1, ← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply, smul_add,
        show (f.mom + g.mom) - (p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-f.curv)) +
            p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-g.curv))) =
          (f.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-f.curv))) +
          (g.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-g.curv))) by abel,
        rightH2OfSecondDerivAt1_zero_add]
    apply BeamStateSpace.ext <;> dsimp only
    · rw [BeamStateSpace.add_curv, hw1, ← Wkp.valueL_apply, map_add, Wkp.valueL_apply,
        Wkp.valueL_apply, smul_add]; rfl
    · rw [BeamStateSpace.add_mom, BeamStateSpace.add_curv, hw2, ← Wkp.valueL_apply, map_add,
        Wkp.valueL_apply, Wkp.valueL_apply, smul_add]; rfl
  map_smul' c f := by
    have hw1 : rightH2OfSecondDerivAt0 0 0 (-(c • f.curv)) =
        c • rightH2OfSecondDerivAt0 0 0 (-f.curv) := by
      rw [← smul_neg, rightH2OfSecondDerivAt0_zero_smul]
    have hw2 : rightH2OfSecondDerivAt1 0 0
        (c • f.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-(c • f.curv)))) =
        c • rightH2OfSecondDerivAt1 0 0
          (f.mom - p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-f.curv))) := by
      rw [hw1, ← Wkp.valueL_apply, map_smul, Wkp.valueL_apply, smul_comm p.γ c, ← smul_sub,
        rightH2OfSecondDerivAt1_zero_smul]
    apply BeamStateSpace.ext <;> dsimp only
    · rw [BeamStateSpace.smul_curv, hw1, ← Wkp.valueL_apply, map_smul, Wkp.valueL_apply,
        smul_comm]; rfl
    · rw [BeamStateSpace.smul_mom, BeamStateSpace.smul_curv, hw2, ← Wkp.valueL_apply, map_smul,
        Wkp.valueL_apply, smul_comm]; rfl

private lemma rightInvMap_mem_domain (p : SatelliteConstants) (f : RightBeamSpace p) :
    rightInvMap p f ∈ (rightClampedOp p).domain := by
  let w₁ := rightH2OfSecondDerivAt0 0 0 (-f.curv)
  let w₂ := rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
  have hsys : rightInvMap p f ∈ (rightSysOp p).domain := (mem_rightSysOp_domain_iff _).mpr
    (mkRightDom_mem w₁ w₂ (valAt1_rightH2OfSecondDerivAt1 _ _ _)
      (derivAt1_rightH2OfSecondDerivAt1 _ _ _))
  refine (mem_rightClampedOp_domain_iff _).mpr ⟨hsys, ?_⟩
  have hw1_eq : rightMomH2 ⟨rightInvMap p f, hsys⟩ = w₁ :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • Wkp.value 2 w₁) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  rw [rightBdryOp_apply, hw1_eq, valAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
    mkControl_zero_zero]

private def rightInvBound (p : SatelliteConstants) : ℝ :=
  Real.sqrt (p.ρa / p.EI + 32 * (p.EI)⁻¹ * (p.ρa + p.γ ^ 2 / p.EI)) + 1

private lemma rightBeam_mom_norm_sq_le (p : SatelliteConstants) (f : RightBeamSpace p) :
    ‖f.mom‖ ^ 2 ≤ p.ρa * ‖f‖ ^ 2 := by
  have hEI_pos := p.EI_pos
  have hge : (p.ρa)⁻¹ * ‖f.mom‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hnn : 0 ≤ p.EI * ‖f.curv‖ ^ 2 := mul_nonneg hEI_pos.le (sq_nonneg _)
    linarith only [BeamStateSpace.norm_sq_eq f, hnn]
  calc ‖f.mom‖ ^ 2 = p.ρa * ((p.ρa)⁻¹ * ‖f.mom‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ p.ρa_ne_zero, one_mul]
    _ ≤ p.ρa * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hge p.ρa_pos.le

private lemma rightBeam_curv_norm_sq_le (p : SatelliteConstants) (f : RightBeamSpace p) :
    ‖f.curv‖ ^ 2 ≤ (p.EI)⁻¹ * ‖f‖ ^ 2 := by
  have hρa_inv : 0 < (p.ρa)⁻¹ := inv_pos.mpr p.ρa_pos
  have hge : p.EI * ‖f.curv‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hnn : 0 ≤ (p.ρa)⁻¹ * ‖f.mom‖ ^ 2 := mul_nonneg hρa_inv.le (sq_nonneg _)
    linarith only [BeamStateSpace.norm_sq_eq f, hnn]
  calc ‖f.curv‖ ^ 2 = (p.EI)⁻¹ * (p.EI * ‖f.curv‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ p.EI_ne_zero, one_mul]
    _ ≤ (p.EI)⁻¹ * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hge (inv_pos.mpr p.EI_pos).le

private lemma rightInvMap_norm_le (p : SatelliteConstants) (f : RightBeamSpace p) :
    ‖rightInvMap p f‖ ≤ rightInvBound p * ‖f‖ := by
  have hρa_pos := p.ρa_pos; have hEI_pos := p.EI_pos; have hγ_pos := p.γ_pos
  have hEI_inv : 0 < (p.EI)⁻¹ := inv_pos.mpr hEI_pos
  have hm_sq := rightBeam_mom_norm_sq_le p f
  have hc_sq := rightBeam_curv_norm_sq_le p f
  have hm_le : ‖f.mom‖ ≤ Real.sqrt p.ρa * ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f.mom), ← Real.sqrt_sq (norm_nonneg f)]
    exact (Real.sqrt_le_sqrt hm_sq).trans_eq (Real.sqrt_mul hρa_pos.le _)
  have hc_le : ‖f.curv‖ ≤ (Real.sqrt p.EI)⁻¹ * ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f.curv), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt hc_sq).trans_eq (Real.sqrt_mul hEI_inv.le _)
  set w₁ := rightH2OfSecondDerivAt0 0 0 (-f.curv)
  set w₂ := rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
  have hw1_le : ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ ≤ ‖f.curv‖ :=
    (norm_value_rightH2OfSecondDerivAt0_le 0 0 (-f.curv)).trans_eq (by simp)
  have hw2_le : ‖(Wkp.value 2 w₂ : RightIntervalLp)‖ ≤ 4 * (‖f.mom‖ + p.γ * ‖f.curv‖) := by
    have hb := norm_value_rightH2OfSecondDerivAt1_le 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
    simp only [abs_zero, zero_add] at hb
    have hsub : ‖f.mom - p.γ • Wkp.value 2 w₁‖ ≤ ‖f.mom‖ + p.γ * ‖f.curv‖ := by
      calc ‖f.mom - p.γ • Wkp.value 2 w₁‖
          ≤ ‖f.mom‖ + ‖p.γ • Wkp.value 2 w₁‖ := norm_sub_le _ _
        _ = ‖f.mom‖ + p.γ * ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
        _ ≤ ‖f.mom‖ + p.γ * ‖f.curv‖ := by gcongr
    exact hb.trans (mul_le_mul_of_nonneg_left hsub (by norm_num))
  have hinv_sq : ‖rightInvMap p f‖ ^ 2 = p.ρa * ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ ^ 2 +
      (p.EI)⁻¹ * ‖(Wkp.value 2 w₂ : RightIntervalLp)‖ ^ 2 := by
    rw [BeamStateSpace.norm_sq_eq]
    change (p.ρa)⁻¹ * ‖p.ρa • (Wkp.value 2 w₁ : RightIntervalLp)‖ ^ 2 +
      p.EI * ‖(p.EI)⁻¹ • (Wkp.value 2 w₂ : RightIntervalLp)‖ ^ 2 = _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρa_pos.le, Real.norm_of_nonneg hEI_inv.le,
      mul_pow, mul_pow]
    field_simp [p.ρa_ne_zero, p.EI_ne_zero]
  have hw1_sq : p.ρa * ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ ^ 2 ≤ (p.ρa / p.EI) * ‖f‖ ^ 2 := by
    have h1 : ‖(Wkp.value 2 w₁ : RightIntervalLp)‖ ^ 2 ≤ (p.EI)⁻¹ * ‖f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hw1_le 2).trans hc_sq
    exact (mul_le_mul_of_nonneg_left h1 hρa_pos.le).trans_eq (by ring)
  have hsum : ‖f.mom‖ + p.γ * ‖f.curv‖ ≤
      (Real.sqrt p.ρa + p.γ * (Real.sqrt p.EI)⁻¹) * ‖f‖ := by
    have hg := mul_le_mul_of_nonneg_left hc_le hγ_pos.le
    linarith only [hm_le, hg]
  have h2ab : (Real.sqrt p.ρa + p.γ * (Real.sqrt p.EI)⁻¹) ^ 2 ≤ 2 * (p.ρa + p.γ ^ 2 / p.EI) := by
    have hs : 0 ≤ (Real.sqrt p.ρa - p.γ * (Real.sqrt p.EI)⁻¹) ^ 2 := sq_nonneg _
    have hsq : Real.sqrt p.ρa ^ 2 = p.ρa := Real.sq_sqrt hρa_pos.le
    have hsq2 : (p.γ * (Real.sqrt p.EI)⁻¹) ^ 2 = p.γ ^ 2 / p.EI := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hEI_pos.le, div_eq_mul_inv]
    linarith only [hs, hsq, hsq2]
  have hsum2 : (‖f.mom‖ + p.γ * ‖f.curv‖) ^ 2 ≤ 2 * (p.ρa + p.γ ^ 2 / p.EI) * ‖f‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hsum 2).trans
      ((mul_pow _ _ 2).le.trans (mul_le_mul_of_nonneg_right h2ab (sq_nonneg _)))
  have h32 : ‖(Wkp.value 2 w₂ : RightIntervalLp)‖ ^ 2 ≤ 32 * (p.ρa + p.γ ^ 2 / p.EI) * ‖f‖ ^ 2 :=
    calc ‖(Wkp.value 2 w₂ : RightIntervalLp)‖ ^ 2
        ≤ (4 * (‖f.mom‖ + p.γ * ‖f.curv‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw2_le 2
      _ = 16 * (‖f.mom‖ + p.γ * ‖f.curv‖) ^ 2 := by ring
      _ ≤ 16 * (2 * (p.ρa + p.γ ^ 2 / p.EI) * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum2 (by norm_num)
      _ = 32 * (p.ρa + p.γ ^ 2 / p.EI) * ‖f‖ ^ 2 := by ring
  have hw2_sq : (p.EI)⁻¹ * ‖(Wkp.value 2 w₂ : RightIntervalLp)‖ ^ 2 ≤
      32 * (p.EI)⁻¹ * (p.ρa + p.γ ^ 2 / p.EI) * ‖f‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left h32 hEI_inv.le).trans_eq (by ring)
  set C₀ : ℝ := Real.sqrt (p.ρa / p.EI + 32 * (p.EI)⁻¹ * (p.ρa + p.γ ^ 2 / p.EI))
  have hrad_nn : 0 ≤ p.ρa / p.EI + 32 * (p.EI)⁻¹ * (p.ρa + p.γ ^ 2 / p.EI) := by positivity
  have hrad : ‖rightInvMap p f‖ ^ 2 ≤ (C₀ * ‖f‖) ^ 2 := by
    rw [hinv_sq, mul_pow, Real.sq_sqrt hrad_nn]
    exact (add_le_add hw1_sq hw2_sq).trans_eq (by ring)
  have hleC : ‖rightInvMap p f‖ ≤ C₀ * ‖f‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hrad
  exact hleC.trans (mul_le_mul_of_nonneg_right (by dsimp [rightInvBound, C₀]; linarith)
    (norm_nonneg f))

private def rightInvCLM (p : SatelliteConstants) :
    RightBeamSpace p →L[ℝ] RightBeamSpace p :=
  (rightInvMap p).mkContinuous (rightInvBound p) (rightInvMap_norm_le p)

private lemma rightInvCLM_apply (p : SatelliteConstants) (f : RightBeamSpace p) :
    rightInvCLM p f = rightInvMap p f := rfl

/-- `0` lies in the real resolvent set of the clamped right-beam operator `A_r`. -/
theorem zero_mem_resolventSet_rightClampedOp (p : SatelliteConstants) :
    (0 : ℝ) ∈ (rightClampedOp p).resolventSet := by
  rw [LinearPMap.mem_resolventSet_iff]
  refine ⟨rightInvCLM p, ⟨fun f ↦ rightInvMap_mem_domain p f, fun f ↦ ?_, fun x ↦ ?_⟩⟩
  · let w₁ := rightH2OfSecondDerivAt0 0 0 (-f.curv)
    let w₂ := rightH2OfSecondDerivAt1 0 0 (f.mom - p.γ • Wkp.value 2 w₁)
    have hmem : rightInvCLM p f ∈ (rightClampedOp p).domain := rightInvMap_mem_domain p f
    have hsys : rightInvMap p f ∈ (rightSysOp p).domain :=
      ((mem_rightClampedOp_domain_iff _).mp hmem).1
    have hw1_eq : rightMomH2 ⟨rightInvMap p f, hsys⟩ = w₁ := rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • Wkp.value 2 w₁) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
    have hw2_eq : rightCurvH2 ⟨rightInvMap p f, hsys⟩ = w₂ := rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • Wkp.value 2 w₂) = _
      rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
    rw [zero_smul, zero_sub, rightClampedOp_apply]
    change -(rightSysOp p ⟨rightInvMap p f, hsys⟩) = f
    apply BeamStateSpace.ext
    · rw [BeamStateSpace.neg_mom, rightSysOp_apply_mom]
      change -((-p.γ) • ((p.ρa)⁻¹ • (p.ρa • Wkp.value 2 w₁)) -
        secondDerivLp (rightCurvH2 ⟨rightInvMap p f, hsys⟩)) = f.mom
      rw [hw2_eq, smul_smul (p.ρa)⁻¹ p.ρa, inv_mul_cancel₀ p.ρa_ne_zero, one_smul,
        secondDerivLp_rightH2OfSecondDerivAt1, neg_smul, neg_sub, sub_neg_eq_add, sub_add_cancel]
    · rw [BeamStateSpace.neg_curv, rightSysOp_apply_curv]
      change -(secondDerivLp (rightMomH2 ⟨rightInvMap p f, hsys⟩)) = f.curv
      rw [hw1_eq, secondDerivLp_rightH2OfSecondDerivAt0, neg_neg]
  · let hx := ((mem_rightClampedOp_domain_iff x.1).mp x.2).1
    let x' : rightSysDomain p := ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp hx⟩
    have hbdry : rightBdryOp p ⟨x.1, rightSysOp_domain_le_rightBdryOp p hx⟩ = 0 :=
      ((mem_rightClampedOp_domain_iff x.1).mp x.2).2
    have hval0 : valAt0 (rightMomH2 x') = 0 := by
      simpa [rightBdryOp_apply] using congrArg (fun u : ControlSpace ↦ u.ofLp 0) hbdry
    have hderiv0 : derivAt0 (rightMomH2 x') = 0 := by
      simpa [rightBdryOp_apply] using congrArg (fun u : ControlSpace ↦ u.ofLp 1) hbdry
    rw [zero_smul, zero_sub, rightClampedOp_apply, rightInvCLM_apply]
    change rightInvMap p (-rightSysOp p ⟨x.1, hx⟩) = x.1
    have hcurv_eq : -(-rightSysOp p ⟨x.1, hx⟩).curv = secondDerivLp (rightMomH2 x') := by
      rw [BeamStateSpace.neg_curv, neg_neg, rightSysOp_apply_curv]
    have hw1 : rightH2OfSecondDerivAt0 0 0 (-(-rightSysOp p ⟨x.1, hx⟩).curv) =
        rightMomH2 x' :=
      sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0
        (by rw [map_sub, secondDerivLp_rightH2OfSecondDerivAt0, hcurv_eq, sub_self])
        (by rw [map_sub, valAt0_rightH2OfSecondDerivAt0, hval0, sub_self])
        (by rw [map_sub, derivAt0_rightH2OfSecondDerivAt0, hderiv0, sub_self]))
    have hw2 : rightH2OfSecondDerivAt1 0 0 ((-rightSysOp p ⟨x.1, hx⟩).mom -
          p.γ • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 (-(-rightSysOp p ⟨x.1, hx⟩).curv))) =
        rightCurvH2 x' :=
      sub_eq_zero.mp (eq_zero_of_secondDerivLp_at1 (by
        rw [map_sub, secondDerivLp_rightH2OfSecondDerivAt1, hw1, BeamStateSpace.neg_mom,
          rightSysOp_apply_mom, value_rightMomH2 x']
        change -((-p.γ) • ((p.ρa)⁻¹ • x.1.mom) - secondDerivLp (rightCurvH2 x')) -
          p.γ • ((p.ρa)⁻¹ • x.1.mom) - secondDerivLp (rightCurvH2 x') = 0
        rw [neg_sub, neg_smul, sub_neg_eq_add]; abel)
        (by rw [map_sub, valAt1_rightH2OfSecondDerivAt1, valAt1_rightCurvH2 x', sub_self])
        (by rw [map_sub, derivAt1_rightH2OfSecondDerivAt1, derivAt1_rightCurvH2 x', sub_self]))
    apply BeamStateSpace.ext <;> dsimp only [rightInvMap, LinearMap.coe_mk, AddHom.coe_mk]
    · rw [hw1, value_rightMomH2 x', smul_smul, mul_inv_cancel₀ p.ρa_ne_zero, one_smul]
    · rw [hw2, value_rightCurvH2 x', smul_smul, inv_mul_cancel₀ p.EI_ne_zero, one_smul]

/-- Dissipativity of `A_r = rightClampedOp p`. -/
theorem isDissipative_rightClampedOp (p : SatelliteConstants) :
    IsDissipative (rightClampedOp p) := by
  rw [isDissipative_iff_real_inner_nonpos]
  intro x
  have hmem := ((mem_rightClampedOp_domain_iff x.1).mp x.2)
  have hle := rightSysOp_inner_le p ⟨x.1, hmem.1⟩
  rw [hmem.2, inner_zero_left] at hle
  rwa [real_inner_comm, rightClampedOp_apply]

/-- `m`-dissipativity of `A_r = rightClampedOp p`. -/
theorem isMDissipative_rightClampedOp (p : SatelliteConstants) :
    IsMDissipative (rightClampedOp p) := by
  have hdiss := isDissipative_rightClampedOp p
  have h0 := zero_mem_resolventSet_rightClampedOp p
  set lam : ℝ := 1 / (2 * (‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖ + 1))
  have hlam_pos : 0 < lam := by positivity
  have hsmall : ‖lam - (0 : ℝ)‖ * ‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖ < 1 := by
    rw [sub_zero, Real.norm_of_nonneg hlam_pos.le]
    have hden : 0 < ‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖ + 1 := by positivity
    calc lam * ‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖
        ≤ 1 / (2 * (‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖ + 1)) *
            (‖LinearPMap.resolvent (rightClampedOp p) (0 : ℝ)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ = 1 / 2 := by field_simp [hden.ne']
      _ < 1 := by norm_num
  exact hdiss.isMDissipative hlam_pos
    (LinearPMap.smul_sub_bijective
      (TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one h0 hsmall)).surjective

/-- Density of `D(A_r)` in `RightBeamSpace p`. -/
theorem dense_rightClampedOp_domain (p : SatelliteConstants) :
    Dense ((rightClampedOp p).domain : Set (RightBeamSpace p)) := by
  let S : Set RightIntervalLp := (Wkp.value 2 : RightH2 → RightIntervalLp) ''
    {u : RightH2 | valAt0 u = 0 ∧ derivAt0 u = 0 ∧ valAt1 u = 0 ∧ derivAt1 u = 0}
  have hS_dense : Dense S := dense_rightH2_zero_traces
  have hprod_dense : Dense (S ×ˢ S) := hS_dense.prod hS_dense
  let toBeam : RightIntervalLp × RightIntervalLp →ₗ[ℝ] RightBeamSpace p :=
    { toFun := fun uv ↦ ⟨p.ρa • uv.1, (p.EI)⁻¹ • uv.2⟩
      map_add' := fun uv₁ uv₂ ↦ by apply BeamStateSpace.ext <;> simp [smul_add]
      map_smul' := fun c uv ↦ by
        apply BeamStateSpace.ext
        · change p.ρa • (c • uv.1) = c • (p.ρa • uv.1); rw [smul_comm]
        · change (p.EI)⁻¹ • (c • uv.2) = c • ((p.EI)⁻¹ • uv.2); rw [smul_comm] }
  let toBeamCLM : (RightIntervalLp × RightIntervalLp) →L[ℝ] RightBeamSpace p :=
    toBeam.mkContinuous (Real.sqrt (2 * max p.ρa (p.EI)⁻¹)) fun uv ↦ by
      have hρa := p.ρa_pos
      have hEI := p.EI_pos
      have hEI_inv : 0 < (p.EI)⁻¹ := inv_pos.mpr hEI
      have hM_nn : 0 ≤ max p.ρa (p.EI)⁻¹ := le_max_of_le_left hρa.le
      have hsq : ‖toBeam uv‖ ^ 2 = p.ρa * ‖uv.1‖ ^ 2 + (p.EI)⁻¹ * ‖uv.2‖ ^ 2 := by
        rw [BeamStateSpace.norm_sq_eq]
        change (p.ρa)⁻¹ * ‖p.ρa • uv.1‖ ^ 2 + p.EI * ‖(p.EI)⁻¹ • uv.2‖ ^ 2 = _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hρa.le, Real.norm_of_nonneg hEI_inv.le,
          mul_pow, mul_pow]
        field_simp [p.ρa_ne_zero, p.EI_ne_zero]
      have hsq1 : ‖uv.1‖ ^ 2 ≤ ‖uv‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le uv) 2
      have hsq2 : ‖uv.2‖ ^ 2 ≤ ‖uv‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le uv) 2
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), hsq]
      have ha : p.ρa * ‖uv.1‖ ^ 2 ≤ max p.ρa (p.EI)⁻¹ * ‖uv‖ ^ 2 :=
        mul_le_mul (le_max_left _ _) hsq1 (sq_nonneg _) hM_nn
      have hb : (p.EI)⁻¹ * ‖uv.2‖ ^ 2 ≤ max p.ρa (p.EI)⁻¹ * ‖uv‖ ^ 2 :=
        mul_le_mul (le_max_right _ _) hsq2 (sq_nonneg _) hM_nn
      linarith only [ha, hb]
  let fromBeam : RightBeamSpace p →ₗ[ℝ] (RightIntervalLp × RightIntervalLp) :=
    { toFun := fun x ↦ ((p.ρa)⁻¹ • x.mom, p.EI • x.curv)
      map_add' := fun x y ↦ by apply Prod.ext <;> simp [smul_add]
      map_smul' := fun c x ↦ by
        apply Prod.ext
        · change (p.ρa)⁻¹ • (c • x.mom) = c • ((p.ρa)⁻¹ • x.mom); rw [smul_comm]
        · change p.EI • (c • x.curv) = c • (p.EI • x.curv); rw [smul_comm] }
  let fromBeamCLM : RightBeamSpace p →L[ℝ] (RightIntervalLp × RightIntervalLp) :=
    fromBeam.mkContinuous (Real.sqrt (max (p.ρa)⁻¹ p.EI)) fun x ↦ by
      have hρa_pos := p.ρa_pos
      have hEI_pos := p.EI_pos
      have hρa_inv : 0 < (p.ρa)⁻¹ := inv_pos.mpr hρa_pos
      have hx_sq := BeamStateSpace.norm_sq_eq x
      have hm_sq : ‖(p.ρa)⁻¹ • x.mom‖ ^ 2 = (p.ρa)⁻¹ * ((p.ρa)⁻¹ * ‖x.mom‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hρa_inv.le, mul_pow]; ring
      have hc_sq : ‖p.EI • x.curv‖ ^ 2 = p.EI * (p.EI * ‖x.curv‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hEI_pos.le, mul_pow]; ring
      have hM_nn : 0 ≤ max (p.ρa)⁻¹ p.EI := le_max_of_le_right hEI_pos.le
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
      rw [mul_pow, Real.sq_sqrt hM_nn, Prod.norm_def]
      have hmax_sq : (max ‖(fromBeam x).1‖ ‖(fromBeam x).2‖) ^ 2 =
          max (‖(fromBeam x).1‖ ^ 2) (‖(fromBeam x).2‖ ^ 2) := by
        rcases le_total ‖(fromBeam x).1‖ ‖(fromBeam x).2‖ with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
      change (max ‖(fromBeam x).1‖ ‖(fromBeam x).2‖) ^ 2 ≤ _
      rw [hmax_sq]
      change max (‖(p.ρa)⁻¹ • x.mom‖ ^ 2) (‖p.EI • x.curv‖ ^ 2) ≤ _
      rw [hm_sq, hc_sq]
      refine max_le ?_ ?_
      · have hle : (p.ρa)⁻¹ * ‖x.mom‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have hnn : 0 ≤ p.EI * ‖x.curv‖ ^ 2 := mul_nonneg hEI_pos.le (sq_nonneg _)
          linarith only [hx_sq, hnn]
        exact mul_le_mul (le_max_left _ _) hle (by positivity) hM_nn
      · have hle : p.EI * ‖x.curv‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have hnn : 0 ≤ (p.ρa)⁻¹ * ‖x.mom‖ ^ 2 := mul_nonneg hρa_inv.le (sq_nonneg _)
          linarith only [hx_sq, hnn]
        exact mul_le_mul (le_max_right _ _) hle (by positivity) hM_nn
  have hdense_img : Dense (toBeamCLM '' (S ×ˢ S)) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hy : fromBeamCLM x ∈ closure (S ×ˢ S) := hprod_dense (fromBeamCLM x)
    have himg : toBeamCLM (fromBeamCLM x) ∈ closure (toBeamCLM '' (S ×ˢ S)) :=
      (image_closure_subset_closure_image toBeamCLM.continuous) ⟨fromBeamCLM x, hy, rfl⟩
    have hid : toBeamCLM (fromBeamCLM x) = x := by
      apply BeamStateSpace.ext
      · change p.ρa • ((p.ρa)⁻¹ • x.mom) = x.mom
        rw [smul_smul, mul_inv_cancel₀ p.ρa_ne_zero, one_smul]
      · change (p.EI)⁻¹ • (p.EI • x.curv) = x.curv
        rw [smul_smul, inv_mul_cancel₀ p.EI_ne_zero, one_smul]
    rwa [hid] at himg
  refine hdense_img.mono ?_
  rintro x ⟨⟨u₁, u₂⟩, ⟨⟨w₁, ⟨hw1_0, hdw1_0, _, _⟩, rfl⟩, ⟨w₂, ⟨_, _, hw2_1, hdw2_1⟩, rfl⟩⟩, rfl⟩
  have hsys : toBeamCLM (Wkp.value 2 w₁, Wkp.value 2 w₂) ∈ (rightSysOp p).domain :=
    (mem_rightSysOp_domain_iff _).mpr (mkRightDom_mem w₁ w₂ hw2_1 hdw2_1)
  refine (mem_rightClampedOp_domain_iff _).mpr ⟨hsys, ?_⟩
  have hw1_eq : rightMomH2 ⟨toBeamCLM (Wkp.value 2 w₁, Wkp.value 2 w₂), hsys⟩ = w₁ :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • Wkp.value 2 w₁) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  rw [rightBdryOp_apply, hw1_eq, hw1_0, hdw1_0, mkControl_zero_zero]

/-- Right-beam contraction semigroup `T_r(t)` generated by `A_r = rightClampedOp p`. -/
def rightBeamSemigroup (p : SatelliteConstants) : ContractionSemigroup (RightBeamSpace p) :=
  (isMDissipative_rightClampedOp p).yosidaLimitSemigroup (dense_rightClampedOp_domain p)

@[simp]
theorem rightBeamSemigroup_generator (p : SatelliteConstants) :
    (rightBeamSemigroup p).toStronglyContinuousSemigroup.generator = rightClampedOp p :=
  (isMDissipative_rightClampedOp p).yosidaLimitSemigroup_generator _

/-! ### 3. Bounded Right Inverse `H_r` of `ℬ_r` -/

private lemma rightLiftH2_add (u v : ControlSpace) :
    rightH2OfSecondDerivAt0 ((u + v).ofLp 0) ((u + v).ofLp 1) 0 =
      rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0 +
      rightH2OfSecondDerivAt0 (v.ofLp 0) (v.ofLp 1) 0 :=
  sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
    rw [map_sub, map_add, secondDerivLp_rightH2OfSecondDerivAt0,
      secondDerivLp_rightH2OfSecondDerivAt0, secondDerivLp_rightH2OfSecondDerivAt0, add_zero,
      sub_self])
    (by rw [map_sub, map_add, valAt0_rightH2OfSecondDerivAt0, valAt0_rightH2OfSecondDerivAt0,
      valAt0_rightH2OfSecondDerivAt0]; simp)
    (by rw [map_sub, map_add, derivAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
      derivAt0_rightH2OfSecondDerivAt0]; simp))

private lemma rightLiftH2_smul (c : ℝ) (u : ControlSpace) :
    rightH2OfSecondDerivAt0 ((c • u).ofLp 0) ((c • u).ofLp 1) 0 =
      c • rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0 :=
  sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0 (by
    rw [map_sub, map_smul, secondDerivLp_rightH2OfSecondDerivAt0,
      secondDerivLp_rightH2OfSecondDerivAt0, smul_zero, sub_self])
    (by rw [map_sub, map_smul, valAt0_rightH2OfSecondDerivAt0,
        valAt0_rightH2OfSecondDerivAt0]; simp)
    (by rw [map_sub, map_smul, derivAt0_rightH2OfSecondDerivAt0,
        derivAt0_rightH2OfSecondDerivAt0]; simp))

/-- Bounded right inverse `H_r : ℝ² →L[ℝ] X_r` of `ℬ_r` lifting `(u₀, u₁)` to
`(ρ a (u₀ + u₁ ξ), 0)`. -/
def rightH (p : SatelliteConstants) : ControlSpace →L[ℝ] RightBeamSpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ⟨p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0), 0⟩
      map_add' := fun u v ↦ by
        apply BeamStateSpace.ext <;> dsimp only
        · rw [BeamStateSpace.add_mom, rightLiftH2_add, ← Wkp.valueL_apply, map_add,
            Wkp.valueL_apply, Wkp.valueL_apply, smul_add]
        · simp only [BeamStateSpace.add_curv, add_zero]
      map_smul' := fun c u ↦ by
        apply BeamStateSpace.ext <;> dsimp only
        · rw [BeamStateSpace.smul_mom, rightLiftH2_smul, ← Wkp.valueL_apply, map_smul,
            Wkp.valueL_apply, smul_comm]; rfl
        · simp only [BeamStateSpace.smul_curv, smul_zero] }

@[simp]
theorem rightH_apply (p : SatelliteConstants) (u : ControlSpace) :
    rightH p u = ⟨p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0), 0⟩ := by
  rfl

theorem rightH_mem_domain (p : SatelliteConstants) (u : ControlSpace) :
    rightH p u ∈ (rightSysOp p).domain := by
  have h := mkRightDom_mem (p := p) (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0) (0 : RightH2)
    (map_zero valAt1) (map_zero derivAt1)
  have hz : (p.EI)⁻¹ • Wkp.value 2 (0 : RightH2) = 0 := by
    rw [← Wkp.valueL_apply, map_zero, smul_zero]
  rw [hz] at h
  exact (mem_rightSysOp_domain_iff _).mpr h

theorem rightBdryOp_rightH (p : SatelliteConstants) (u : ControlSpace) :
    rightBdryOp p ⟨rightH p u, rightSysOp_domain_le_rightBdryOp p (rightH_mem_domain p u)⟩ = u := by
  have hsys : rightH p u ∈ (rightSysOp p).domain := rightH_mem_domain p u
  have hw1 : rightMomH2 ⟨rightH p u, (mem_rightSysOp_domain_iff _).mp hsys⟩ =
      rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0 :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • _) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  rw [rightBdryOp_apply, hw1, valAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
    mkControl_eta]

theorem rightObsOp_rightH (p : SatelliteConstants) (u : ControlSpace) :
    rightObsOp p ⟨rightH p u, rightH_mem_domain p u⟩ = 0 := by
  have hsys : rightH p u ∈ (rightSysOp p).domain := rightH_mem_domain p u
  have hw2 : rightCurvH2 ⟨rightH p u, (mem_rightSysOp_domain_iff _).mp hsys⟩ = 0 :=
    rightCurvH2_eq_of_value (by
      change p.EI • (0 : RightIntervalLp) = _
      rw [smul_zero, ← Wkp.valueL_apply, map_zero])
  rw [rightObsOp_apply, hw2, map_zero, map_zero, neg_zero, mkControl_zero_zero]

/-- Bounded linear operator `𝒜_r H_r : ControlSpace →L[ℝ] RightBeamSpace p`. -/
def rightSysRightInverse (p : SatelliteConstants) : ControlSpace →L[ℝ] RightBeamSpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ⟨(-p.γ) • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0), 0⟩
      map_add' := fun u v ↦ by
        apply BeamStateSpace.ext <;> dsimp only
        · rw [BeamStateSpace.add_mom, rightLiftH2_add, ← Wkp.valueL_apply, map_add,
            Wkp.valueL_apply, Wkp.valueL_apply, smul_add]
        · simp only [BeamStateSpace.add_curv, add_zero]
      map_smul' := fun c u ↦ by
        apply BeamStateSpace.ext <;> dsimp only
        · rw [BeamStateSpace.smul_mom, rightLiftH2_smul, ← Wkp.valueL_apply, map_smul,
            Wkp.valueL_apply, smul_comm]; rfl
        · simp only [BeamStateSpace.smul_curv, smul_zero] }

@[simp]
theorem rightSysRightInverse_apply (p : SatelliteConstants) (u : ControlSpace) :
    rightSysRightInverse p u = rightSysOp p ⟨rightH p u, rightH_mem_domain p u⟩ := by
  have hsys : rightH p u ∈ (rightSysOp p).domain := rightH_mem_domain p u
  have hw1 : rightMomH2 ⟨rightH p u, (mem_rightSysOp_domain_iff _).mp hsys⟩ =
      rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0 :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • _) = _
      rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  have hw2 : rightCurvH2 ⟨rightH p u, (mem_rightSysOp_domain_iff _).mp hsys⟩ = 0 :=
    rightCurvH2_eq_of_value (by
      change p.EI • (0 : RightIntervalLp) = _
      rw [smul_zero, ← Wkp.valueL_apply, map_zero])
  apply BeamStateSpace.ext <;> dsimp only [rightSysRightInverse]
  · rw [rightSysOp_apply_mom, hw2, map_zero, sub_zero]
    change (-p.γ) • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0) =
      (-p.γ) • ((p.ρa)⁻¹ • (p.ρa • Wkp.value 2 (rightH2OfSecondDerivAt0 (u.ofLp 0) (u.ofLp 1) 0)))
    rw [smul_smul (p.ρa)⁻¹ p.ρa, inv_mul_cancel₀ p.ρa_ne_zero, one_smul]
  · rw [rightSysOp_apply_curv, hw1, secondDerivLp_rightH2OfSecondDerivAt0]; rfl

end Papers.arxiv_2204_03292
end
