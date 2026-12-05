module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Solvable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_07610.InvarianceSufficiency
public import Papers.arxiv_2208_07610.MatrixActions
public import TauCeti.GroupTheory.Amenable.Basic

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Discrete
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Linear Regression Scale-Shift Group, Orthonormal Complement, and Maximal Invariance

This module formalizes the group-theoretic, algebraic, topological, and Gaussian invariance
structure of the linear regression testing example in Section 6.2 (`sec:regression`) of
Pérez-Ortiz, Lardy, de Heide, and Grünwald (arXiv:2208.07610):

1. **The regression scale-shift group `RegScaleShiftGroup d`**: pairs `(c, v) ∈ ℝ⁺ × ℝ^d` with
   `(c₁, v₁) * (c₂, v₂) = (c₁ c₂, c₁ • v₂ + v₁)`, embedding into `AffineLinearGroup d` via
   `(c, v) ↦ (c I_d, v)` (injective for `0 < d`), topological group structure, solvability, and
   amenability via the short exact sequence `0 → ℝ^d → RegScaleShiftGroup d → ℝ⁺ → 1`.
2. **Parameter/data actions and conditional Gaussian invariance**: actions on
   `(γ, β, σ) ∈ ℝ × ℝ^d × ℝ⁺` and `(X, Y, Z)`, maximal invariance of `δ = γ / σ`, product-Gaussian
   representation of `regCondLaw`, and invariance of `regCondLaw` under `(c, v)`.
3. **Orthonormal complement matrix `regOrthMatrix` (`A_n : Matrix (Fin n) (Fin (n - d)) ℝ`)**:
   constructed from `stdOrthonormalBasis` of `(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ` for
   full-column-rank `Z`, satisfying `A_nᵀ * A_n = 1`, `A_nᵀ * Z = 0`, and
   `A_n * A_nᵀ = 1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ`.
4. **Maximal invariance, freeness, and properness on `{Y | Aᵀ *ᵥ Y ≠ 0}`**:
   maximal invariance of `regMaxInvStat A (X, Y, Z) = (‖Aᵀ Y‖₂⁻¹ • (Aᵀ Y), X, Z)` and freeness
   and properness of the `RegScaleShiftGroup d` action on `RegNonzeroY Z A hAZ`.

## Main declarations

* `Papers.«arxiv-2208.07610».RegScaleShiftGroup`,
  `Papers.«arxiv-2208.07610».toAffineLinearGroup`,
  `Papers.«arxiv-2208.07610».toAffineLinearGroup_injective`,
  `Papers.«arxiv-2208.07610».instIsTopologicalGroupRegScaleShiftGroup`,
  `Papers.«arxiv-2208.07610».instIsSolvableRegScaleShiftGroup`,
  `Papers.«arxiv-2208.07610».instAmenableRegScaleShiftGroup`.
* `Papers.«arxiv-2208.07610».RegParam`, `Papers.«arxiv-2208.07610».RegData`,
  `Papers.«arxiv-2208.07610».regMaxInvParam`,
  `Papers.«arxiv-2208.07610».regMaxInvParam_isMaximalInvariant`,
  `Papers.«arxiv-2208.07610».regCondDensity`, `Papers.«arxiv-2208.07610».regCondLaw`,
  `Papers.«arxiv-2208.07610».regCondLaw_eq_pi_gaussianReal`,
  `Papers.«arxiv-2208.07610».regCondLaw_map_action`.
* `Papers.«arxiv-2208.07610».regOrthBasis`, `Papers.«arxiv-2208.07610».regOrthMatrix`,
  `Papers.«arxiv-2208.07610».transpose_mul_self_regOrthMatrix`,
  `Papers.«arxiv-2208.07610».transpose_mul_design_regOrthMatrix`,
  `Papers.«arxiv-2208.07610».mul_transpose_regOrthMatrix`.
* `Papers.«arxiv-2208.07610».RegNonzeroY`, `Papers.«arxiv-2208.07610».regMaxInvStat`,
  `Papers.«arxiv-2208.07610».regMaxInvStat_isMaximalInvariant`,
  `Papers.«arxiv-2208.07610».isFreeAction_reg_nonzero`,
  `Papers.«arxiv-2208.07610».properSMul_reg_nonzero`.

## Source correspondence

* `HaarPaper.tex` (`sec:regression`, lines 1544–1615):
  - Subgroup `{(c I_d, v)} ⊆ AL(d)` and amenability (L1567–1570):
    `RegScaleShiftGroup`, `toAffineLinearGroup`, `toAffineLinearGroup_injective`,
    `instIsSolvableRegScaleShiftGroup`, `instAmenableRegScaleShiftGroup`.
  - Parameter/data actions, `δ = γ / σ`, and Gaussian model (L1551–1584):
    `RegParam`, `RegData`, `regMaxInvParam`, `regMaxInvParam_isMaximalInvariant`,
    `regCondDensity`, `regCondLaw`, `regCondLaw_eq_pi_gaussianReal`, `regCondLaw_map_action`.
  - Matrix `A^n`, projector identities, and maximal invariant `M_n` (L1588–1594):
    `regOrthMatrix`, `transpose_mul_self_regOrthMatrix`, `transpose_mul_design_regOrthMatrix`,
    `mul_transpose_regOrthMatrix`, `RegNonzeroY`, `regMaxInvStat`,
    `regMaxInvStat_isMaximalInvariant`, `isFreeAction_reg_nonzero`, `properSMul_reg_nonzero`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2208_07610

/-! ### 1. The Regression Scale-Shift Group `{(c I_d, v)}` -/

section RegScaleShiftGroup

/-- Positive scale-shift subgroup `{(c I_d, v) : c > 0, v ∈ ℝ^d}` of `AL(d)` (`sec:regression`). -/
@[ext]
structure RegScaleShiftGroup (d : ℕ) where
  /-- Positive scale factor `c > 0`. -/
  scale : {c : ℝ // 0 < c}
  /-- Shift vector `v ∈ ℝ^d`. -/
  shift : Fin d → ℝ

/-- Semidirect-product group structure `(c₁, v₁) * (c₂, v₂) = (c₁ * c₂, c₁ • v₂ + v₁)`. -/
instance instGroupRegScaleShiftGroup (d : ℕ) : Group (RegScaleShiftGroup d) where
  mul g₁ g₂ := ⟨g₁.scale * g₂.scale, g₁.scale.1 • g₂.shift + g₁.shift⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.scale⁻¹, -(g.scale.1⁻¹ • g.shift)⟩
  mul_assoc g₁ g₂ g₃ := RegScaleShiftGroup.ext (mul_assoc _ _ _) <| by
    change (g₁.scale.1 * g₂.scale.1) • g₃.shift + (g₁.scale.1 • g₂.shift + g₁.shift) =
      g₁.scale.1 • (g₂.scale.1 • g₃.shift + g₂.shift) + g₁.shift
    rw [smul_add, smul_smul, add_assoc]
  one_mul g := RegScaleShiftGroup.ext (one_mul _) <| by
    change (1 : ℝ) • g.shift + 0 = g.shift; rw [one_smul, add_zero]
  mul_one g := RegScaleShiftGroup.ext (mul_one _) <| by
    change g.scale.1 • (0 : Fin d → ℝ) + g.shift = g.shift; rw [smul_zero, zero_add]
  inv_mul_cancel g := RegScaleShiftGroup.ext (inv_mul_cancel _) <| by
    change g.scale.1⁻¹ • g.shift + -(g.scale.1⁻¹ • g.shift) = 0; exact add_neg_cancel _

@[simp, grind =]
lemma regScaleShiftGroup_mul_scale {d : ℕ} (g₁ g₂ : RegScaleShiftGroup d) :
    (g₁ * g₂).scale = g₁.scale * g₂.scale := rfl

@[simp, grind =]
lemma regScaleShiftGroup_mul_shift {d : ℕ} (g₁ g₂ : RegScaleShiftGroup d) :
    (g₁ * g₂).shift = g₁.scale.1 • g₂.shift + g₁.shift := rfl

@[simp, grind =]
lemma regScaleShiftGroup_one_scale {d : ℕ} : (1 : RegScaleShiftGroup d).scale = 1 := rfl

@[simp, grind =]
lemma regScaleShiftGroup_one_shift {d : ℕ} : (1 : RegScaleShiftGroup d).shift = 0 := rfl

@[simp, grind =]
lemma regScaleShiftGroup_inv_scale {d : ℕ} (g : RegScaleShiftGroup d) :
    g⁻¹.scale = g.scale⁻¹ := rfl

@[simp, grind =]
lemma regScaleShiftGroup_inv_shift {d : ℕ} (g : RegScaleShiftGroup d) :
    g⁻¹.shift = -(g.scale.1⁻¹ • g.shift) := rfl

/-- Homomorphism embedding `RegScaleShiftGroup d` into `AffineLinearGroup d` via
`(c, v) ↦ (c I_d, v)`. -/
def toAffineLinearGroup (d : ℕ) : RegScaleShiftGroup d →* AffineLinearGroup d where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (g.scale.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) (by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero d g.scale.2.ne'),
     g.shift⟩
  map_one' := by
    ext i j
    · simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · rfl
  map_mul' g₁ g₂ := by
    ext i j
    · change (((g₁.scale.1 * g₂.scale.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) =
        ((g₁.scale.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          (g₂.scale.1 • (1 : Matrix (Fin d) (Fin d) ℝ))) i j
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    · change (g₁.scale.1 • g₂.shift + g₁.shift) i =
        ((g₁.scale.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ g₂.shift + g₁.shift) i
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]

@[simp, grind =]
lemma toAffineLinearGroup_linear_val {d : ℕ} (g : RegScaleShiftGroup d) :
    ((toAffineLinearGroup d g).linear : Matrix (Fin d) (Fin d) ℝ) =
      g.scale.1 • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
lemma toAffineLinearGroup_translation {d : ℕ} (g : RegScaleShiftGroup d) :
    (toAffineLinearGroup d g).translation = g.shift := rfl

/-- For `0 < d`, `toAffineLinearGroup d` is injective (realizing `RegScaleShiftGroup d` as a
subgroup of `AL(d)`). -/
theorem toAffineLinearGroup_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (toAffineLinearGroup d) := by
  intro g₁ g₂ h
  have htr : g₁.shift = g₂.shift := congrArg AffineLinearGroup.translation h
  have hlin : ((toAffineLinearGroup d g₁).linear : Matrix (Fin d) (Fin d) ℝ) =
      ((toAffineLinearGroup d g₂).linear : Matrix (Fin d) (Fin d) ℝ) :=
    congrArg (fun a : AffineLinearGroup d ↦ (a.linear : Matrix (Fin d) (Fin d) ℝ)) h
  have h0 := congrFun (congrFun hlin ⟨0, hd⟩) ⟨0, hd⟩
  simp only [toAffineLinearGroup_linear_val, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h0
  exact RegScaleShiftGroup.ext (Subtype.ext h0) htr

/-- Product topology on `RegScaleShiftGroup d` induced by `g ↦ (g.scale, g.shift)`. -/
instance instTopologicalSpaceRegScaleShiftGroup (d : ℕ) :
    TopologicalSpace (RegScaleShiftGroup d) :=
  TopologicalSpace.induced (fun g ↦ (g.scale, g.shift)) inferInstance

private lemma isInducing_regScaleShiftGroup (d : ℕ) :
    Topology.IsInducing (fun g : RegScaleShiftGroup d ↦ (g.scale, g.shift)) := ⟨rfl⟩

/-- `RegScaleShiftGroup d` is Hausdorff. -/
instance instT2SpaceRegScaleShiftGroup (d : ℕ) : T2Space (RegScaleShiftGroup d) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_regScaleShiftGroup d, fun _ _ h ↦
    RegScaleShiftGroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- `RegScaleShiftGroup d` is a topological group. -/
instance instIsTopologicalGroupRegScaleShiftGroup (d : ℕ) :
    IsTopologicalGroup (RegScaleShiftGroup d) where
  continuous_mul := by
    have hind := isInducing_regScaleShiftGroup d
    have hsc : Continuous (fun g : RegScaleShiftGroup d ↦ g.scale) :=
      continuous_fst.comp hind.continuous
    have hsh : Continuous (fun g : RegScaleShiftGroup d ↦ g.shift) :=
      continuous_snd.comp hind.continuous
    rw [hind.continuous_iff]
    exact Continuous.prodMk
      (((continuous_subtype_val.comp (hsc.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hsc.comp continuous_snd))).subtype_mk _)
      (((continuous_subtype_val.comp (hsc.comp continuous_fst)).smul
        (hsh.comp continuous_snd)).add (hsh.comp continuous_fst))
  continuous_inv := by
    have hind := isInducing_regScaleShiftGroup d
    have hsc : Continuous (fun g : RegScaleShiftGroup d ↦ g.scale) :=
      continuous_fst.comp hind.continuous
    have hsh : Continuous (fun g : RegScaleShiftGroup d ↦ g.shift) :=
      continuous_snd.comp hind.continuous
    have hinv_val : Continuous (fun g : RegScaleShiftGroup d ↦ g.scale.1⁻¹) :=
      (continuous_subtype_val.comp hsc).inv₀ fun g ↦ g.scale.2.ne'
    rw [hind.continuous_iff]
    exact Continuous.prodMk (hinv_val.subtype_mk _) (hinv_val.smul hsh).neg

/-- Inclusion of the normal shift subgroup `Multiplicative (Fin d → ℝ)` into
`RegScaleShiftGroup d`. -/
def regShiftHom (d : ℕ) : Multiplicative (Fin d → ℝ) →* RegScaleShiftGroup d where
  toFun v := ⟨1, Multiplicative.toAdd v⟩
  map_one' := rfl
  map_mul' v₁ v₂ := RegScaleShiftGroup.ext (by simp) <| by
    change Multiplicative.toAdd v₁ + Multiplicative.toAdd v₂ =
      (1 : ℝ) • Multiplicative.toAdd v₂ + Multiplicative.toAdd v₁
    rw [one_smul, add_comm]

/-- Projection of `RegScaleShiftGroup d` onto `{c : ℝ // 0 < c}`. -/
def regScaleHom (d : ℕ) : RegScaleShiftGroup d →* {c : ℝ // 0 < c} where
  toFun g := g.scale
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exactness of `0 → ℝ^d → RegScaleShiftGroup d → ℝ⁺ → 1`. -/
lemma ker_regScaleHom_le_range_regShiftHom (d : ℕ) :
    (regScaleHom d).ker ≤ (regShiftHom d).range := fun g hg ↦
  ⟨Multiplicative.ofAdd g.shift, RegScaleShiftGroup.ext hg.symm rfl⟩

/-- `RegScaleShiftGroup d` is solvable. -/
instance instIsSolvableRegScaleShiftGroup (d : ℕ) : Group.IsSolvable (RegScaleShiftGroup d) :=
  Group.isSolvable_of_ker_le_range (regShiftHom d) (regScaleHom d)
    (ker_regScaleHom_le_range_regShiftHom d)

/-- `RegScaleShiftGroup d` is an amenable topological group (`sec:regression`). -/
instance instAmenableRegScaleShiftGroup (d : ℕ) : Amenable (RegScaleShiftGroup d) := by
  refine Amenable.of_discrete ?_
  let _ : TopologicalSpace (RegScaleShiftGroup d) := ⊥
  let _ := discreteTopology_bot (RegScaleShiftGroup d)
  let _ : TopologicalSpace (Multiplicative (Fin d → ℝ)) := ⊥
  let _ := discreteTopology_bot (Multiplicative (Fin d → ℝ))
  let _ : TopologicalSpace {c : ℝ // 0 < c} := ⊥
  let _ := discreteTopology_bot {c : ℝ // 0 < c}
  have _ : Amenable (Multiplicative (Fin d → ℝ)) := Amenable.of_commGroup
  have _ : Amenable {c : ℝ // 0 < c} := Amenable.of_commGroup
  exact Amenable.of_ker_le_range (regShiftHom d) (regScaleHom d)
    (ker_regScaleHom_le_range_regShiftHom d)

end RegScaleShiftGroup

/-! ### 2. Actions, Maximal Invariant Parameter `δ = γ / σ`, and Model Invariance -/

section ActionsAndModel

/-- Parameter space `ℝ × ℝ^d × ℝ⁺` for the linear regression model `(γ, β, σ)`. -/
abbrev RegParam (d : ℕ) : Type := ℝ × (Fin d → ℝ) × {σ : ℝ // 0 < σ}

/-- Action of `RegScaleShiftGroup d` on `RegParam d`: `(c, v) • (γ, β, σ) = (c γ, c β + v, c σ)`. -/
instance instMulActionRegParam (d : ℕ) : MulAction (RegScaleShiftGroup d) (RegParam d) where
  smul g θ := (g.scale.1 * θ.1, g.scale.1 • θ.2.1 + g.shift, g.scale * θ.2.2)
  one_smul θ := Prod.ext (one_mul _) <| Prod.ext
    (by change (1 : ℝ) • θ.2.1 + 0 = θ.2.1; rw [one_smul, add_zero]) (one_mul _)
  mul_smul g₁ g₂ θ := Prod.ext (mul_assoc _ _ _) <| Prod.ext
    (by
      change (g₁.scale.1 * g₂.scale.1) • θ.2.1 + (g₁.scale.1 • g₂.shift + g₁.shift) =
        g₁.scale.1 • (g₂.scale.1 • θ.2.1 + g₂.shift) + g₁.shift
      rw [smul_add, smul_smul, add_assoc])
    (mul_assoc _ _ _)

@[simp, grind =]
lemma regParam_smul_def {d : ℕ} (g : RegScaleShiftGroup d) (θ : RegParam d) :
    g • θ = (g.scale.1 * θ.1, g.scale.1 • θ.2.1 + g.shift, g.scale * θ.2.2) := rfl

/-- The effect-size parameter `δ(γ, β, σ) = γ / σ` (`sec:regression`). -/
def regMaxInvParam {d : ℕ} (θ : RegParam d) : ℝ := θ.1 / θ.2.2.1

lemma regMaxInvParam_def {d : ℕ} (θ : RegParam d) : regMaxInvParam θ = θ.1 / θ.2.2.1 := rfl

@[simp, grind =]
lemma regMaxInvParam_apply {d : ℕ} (γ : ℝ) (β : Fin d → ℝ) (σ : {σ : ℝ // 0 < σ}) :
    regMaxInvParam (γ, β, σ) = γ / σ.1 := rfl

/-- The effect-size parameter `δ = γ / σ` is maximally invariant on `RegParam d`. -/
theorem regMaxInvParam_isMaximalInvariant (d : ℕ) :
    IsMaximalInvariant (RegScaleShiftGroup d) (regMaxInvParam (d := d)) := by
  rw [isMaximalInvariant_iff]
  refine ⟨fun g θ ↦ ?_, fun θ₁ θ₂ h ↦ ?_⟩
  · simp only [regParam_smul_def, regMaxInvParam_apply]
    exact mul_div_mul_left θ.1 θ.2.2.1 g.scale.2.ne'
  · let c : {c : ℝ // 0 < c} := θ₂.2.2 * θ₁.2.2⁻¹
    refine ⟨⟨c, θ₂.2.1 - c.1 • θ₁.2.1⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change (θ₂.2.2.1 * θ₁.2.2.1⁻¹) * θ₁.1 = θ₂.1
      have hδ : θ₁.1 / θ₁.2.2.1 = θ₂.1 / θ₂.2.2.1 := h
      calc θ₂.2.2.1 * θ₁.2.2.1⁻¹ * θ₁.1 = θ₂.2.2.1 * (θ₁.1 / θ₁.2.2.1) := by ring
        _ = θ₂.2.2.1 * (θ₂.1 / θ₂.2.2.1) := by rw [hδ]
        _ = θ₂.1 := by field_simp [θ₂.2.2.2.ne']
    · change c.1 • θ₁.2.1 + (θ₂.2.1 - c.1 • θ₁.2.1) = θ₂.2.1
      rw [add_sub_cancel]
    · change c * θ₁.2.2 = θ₂.2.2; simp [c]

/-- Observation space `(Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ` for `(X, Y, Z)`. -/
abbrev RegData (n d : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ

/-- Action of `RegScaleShiftGroup d` on `RegData n d`: `(c, v) • (X, Y, Z) = (X, c Y + Z v, Z)`. -/
instance instMulActionRegData (n d : ℕ) : MulAction (RegScaleShiftGroup d) (RegData n d) where
  smul g D := (D.1, g.scale.1 • D.2.1 + D.2.2 *ᵥ g.shift, D.2.2)
  one_smul D := Prod.ext rfl <| Prod.ext
    (by change (1 : ℝ) • D.2.1 + D.2.2 *ᵥ 0 = D.2.1; rw [one_smul, Matrix.mulVec_zero, add_zero])
    rfl
  mul_smul g₁ g₂ D := Prod.ext rfl <| Prod.ext
    (by
      change (g₁.scale.1 * g₂.scale.1) • D.2.1 + D.2.2 *ᵥ (g₁.scale.1 • g₂.shift + g₁.shift) =
        g₁.scale.1 • (g₂.scale.1 • D.2.1 + D.2.2 *ᵥ g₂.shift) + D.2.2 *ᵥ g₁.shift
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, add_assoc])
    rfl

@[simp, grind =]
lemma regData_smul_def {n d : ℕ} (g : RegScaleShiftGroup d) (D : RegData n d) :
    g • D = (D.1, g.scale.1 • D.2.1 + D.2.2 *ᵥ g.shift, D.2.2) := rfl

/-- Conditional Gaussian linear regression density of `Y ∈ ℝ^n` given `(X, Z)` under
`θ = (γ, β, σ)`. -/
def regCondDensity {n d : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    (θ : RegParam d) (y : Fin n → ℝ) : ℝ :=
  (2 * π * θ.2.2.1 ^ 2) ^ (-(n : ℝ) / 2) *
    Real.exp (-∑ i : Fin n, (y i - θ.1 * X i - (Z *ᵥ θ.2.1) i) ^ 2 / (2 * θ.2.2.1 ^ 2))

lemma regCondDensity_def {n d : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    (θ : RegParam d) (y : Fin n → ℝ) :
    regCondDensity X Z θ y = (2 * π * θ.2.2.1 ^ 2) ^ (-(n : ℝ) / 2) *
      Real.exp (-∑ i : Fin n, (y i - θ.1 * X i - (Z *ᵥ θ.2.1) i) ^ 2 / (2 * θ.2.2.1 ^ 2)) := rfl

/-- Conditional Gaussian linear regression law on `Fin n → ℝ` given `(X, Z)` under
`θ = (γ, β, σ)`. -/
def regCondLaw {n d : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    (θ : RegParam d) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).withDensity fun y ↦ ENNReal.ofReal (regCondDensity X Z θ y)

lemma regCondLaw_def {n d : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    (θ : RegParam d) :
    regCondLaw X Z θ =
      (volume : Measure (Fin n → ℝ)).withDensity
        fun y ↦ ENNReal.ofReal (regCondDensity X Z θ y) := rfl

/-- `regCondLaw X Z θ` equals the product of independent Gaussians `N(γ X_i + (Z β)_i, σ²)`. -/
theorem regCondLaw_eq_pi_gaussianReal {n d : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    (θ : RegParam d) :
    regCondLaw X Z θ =
      Measure.pi fun i : Fin n ↦
        gaussianReal (θ.1 * X i + (Z *ᵥ θ.2.1) i) (NNReal.mk (θ.2.2.1 ^ 2) (sq_nonneg _)) := by
  let v : ℝ≥0 := NNReal.mk (θ.2.2.1 ^ 2) (sq_nonneg _)
  have hv_ne : v ≠ 0 := fun h ↦ θ.2.2.2.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hfac : ∀ i : Fin n, gaussianReal (θ.1 * X i + (Z *ᵥ θ.2.1) i) v =
      volume.withDensity fun t ↦
        ENNReal.ofReal (gaussianPDFReal (θ.1 * X i + (Z *ᵥ θ.2.1) i) v t) := fun i ↦ by
    rw [gaussianReal_of_var_ne_zero _ hv_ne, gaussianPDF_def]
  have hpi : (Measure.pi fun i : Fin n ↦ gaussianReal (θ.1 * X i + (Z *ᵥ θ.2.1) i) v) =
      (volume : Measure (Fin n → ℝ)).withDensity fun y ↦
        ∏ i : Fin n, ENNReal.ofReal (gaussianPDFReal (θ.1 * X i + (Z *ᵥ θ.2.1) i) v (y i)) := by
    have hprob : ∀ i : Fin n, IsProbabilityMeasure (volume.withDensity fun t ↦
        ENNReal.ofReal (gaussianPDFReal (θ.1 * X i + (Z *ᵥ θ.2.1) i) v t)) := fun i ↦ by
      rw [← hfac i]; infer_instance
    rw [funext hfac, pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      fun i ↦ (measurable_gaussianPDFReal _ v).ennreal_ofReal, volume_pi]
  rw [hpi, regCondLaw_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ v (y i)]
  congr 1
  have h2πσ : (0 : ℝ) < 2 * π * θ.2.2.1 ^ 2 := by have := θ.2.2.2; positivity
  have hconst : (√(2 * π * θ.2.2.1 ^ 2))⁻¹ ^ n = (2 * π * θ.2.2.1 ^ 2) ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2πσ.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h2πσ.le]
    congr 1; ring
  simp only [gaussianPDFReal_def, v, NNReal.coe_mk, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hconst, regCondDensity_def]
  congr 2
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- `regCondLaw X Z θ` is a probability measure. -/
instance isProbabilityMeasure_regCondLaw {n d : ℕ} (X : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin d) ℝ) (θ : RegParam d) :
    IsProbabilityMeasure (regCondLaw X Z θ) := by
  rw [regCondLaw_eq_pi_gaussianReal]; infer_instance

/-- **Invariance of the conditional Gaussian regression model**: pushing `regCondLaw X Z θ` forward
along `y ↦ c • y + Z *ᵥ v` yields `regCondLaw X Z ((c, v) • θ)`. -/
theorem regCondLaw_map_action {n d : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    (g : RegScaleShiftGroup d) (θ : RegParam d) :
    (regCondLaw X Z θ).map (fun y ↦ g.scale.1 • y + Z *ᵥ g.shift) =
      regCondLaw X Z (g • θ) := by
  rw [regCondLaw_eq_pi_gaussianReal, regCondLaw_eq_pi_gaussianReal]
  change (Measure.pi _).map (fun y i ↦ g.scale.1 * y i + (Z *ᵥ g.shift) i) = _
  rw [Measure.pi_map_pi (f := fun i t ↦ g.scale.1 * t + (Z *ᵥ g.shift) i) fun _ ↦ by fun_prop]
  congr 1; funext i
  have hcomp : (fun t : ℝ ↦ g.scale.1 * t + (Z *ᵥ g.shift) i) =
      (fun t ↦ t + (Z *ᵥ g.shift) i) ∘ (fun t ↦ g.scale.1 * t) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · simp only [regParam_smul_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · ext; simp [regParam_smul_def, mul_pow]

end ActionsAndModel

/-! ### 3. Orthonormal Complement Matrix `A_n` and Projector Identities -/

section OrthonormalComplement

/-- For full-column-rank `Z : Matrix (Fin n) (Fin d) ℝ`, the orthogonal complement of
`LinearMap.range (Matrix.toEuclideanLin Z)` in `EuclideanSpace ℝ (Fin n)` has dimension `n - d`. -/
lemma finrank_orthogonal_range_toEuclideanLin {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) :
    Module.finrank ℝ ↥(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ = n - d := by
  have hinj : Function.Injective (Matrix.toEuclideanLin Z) := fun v₁ v₂ h ↦ by
    have hmul : Z *ᵥ v₁.ofLp = Z *ᵥ v₂.ofLp := by
      simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using congrArg WithLp.ofLp h
    exact WithLp.ofLp_injective 2 (hZ hmul)
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (Matrix.toEuclideanLin Z))
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at hsum
  omega

/-- Orthonormal basis of `(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ` indexed by `Fin (n - d)`. -/
def regOrthBasis {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (hZ : Function.Injective Z.mulVec) :
    OrthonormalBasis (Fin (n - d)) ℝ ↥(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ :=
  (stdOrthonormalBasis ℝ ↥(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ).reindex
    (finCongr (finrank_orthogonal_range_toEuclideanLin Z hZ))

/-- The `n × (n - d)` matrix `A_n` whose columns are `regOrthBasis Z hZ` (`sec:regression`). -/
def regOrthMatrix {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (hZ : Function.Injective Z.mulVec) :
    Matrix (Fin n) (Fin (n - d)) ℝ :=
  Matrix.of fun i j ↦ (regOrthBasis Z hZ j : EuclideanSpace ℝ (Fin n)).ofLp i

@[simp, grind =]
lemma regOrthMatrix_apply {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) (i : Fin n) (j : Fin (n - d)) :
    regOrthMatrix Z hZ i j = (regOrthBasis Z hZ j : EuclideanSpace ℝ (Fin n)).ofLp i := rfl

/-- **Orthonormal columns identity**: `A_nᵀ * A_n = I_{n - d}` (`sec:regression`). -/
theorem transpose_mul_self_regOrthMatrix {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) :
    (regOrthMatrix Z hZ)ᵀ * regOrthMatrix Z hZ = 1 := by
  ext j₁ j₂
  have horth := (orthonormal_iff_ite.mp (regOrthBasis Z hZ).orthonormal) j₁ j₂
  have hinner : ⟪regOrthBasis Z hZ j₁, regOrthBasis Z hZ j₂⟫ =
      ∑ i : Fin n, regOrthMatrix Z hZ i j₁ * regOrthMatrix Z hZ i j₂ := by
    change ⟪(regOrthBasis Z hZ j₁ : EuclideanSpace ℝ (Fin n)),
      (regOrthBasis Z hZ j₂ : EuclideanSpace ℝ (Fin n))⟫ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [Matrix.mul_apply]
  simpa [Matrix.transpose_apply, Matrix.one_apply, hinner] using horth

/-- **Column-space orthogonality**: `A_nᵀ * Z = 0` (`sec:regression`). -/
theorem transpose_mul_design_regOrthMatrix {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) :
    (regOrthMatrix Z hZ)ᵀ * Z = 0 := by
  ext j l
  let el : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single l (1 : ℝ))
  have h0 : ⟪Matrix.toEuclideanLin Z el, (regOrthBasis Z hZ j : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (regOrthBasis Z hZ j).2 _ ⟨el, rfl⟩
  have hval : ∀ i : Fin n, (Matrix.toEuclideanLin Z el).ofLp i = Z i l := fun i ↦ by
    have hmul : (Matrix.toEuclideanLin Z el).ofLp = Z *ᵥ el.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Z el
    rw [hmul, Matrix.mulVec, dotProduct]; simp [el, Pi.single_apply]
  rw [PiLp.inner_apply] at h0
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simpa [Matrix.transpose_apply, hval] using h0

/-- **Orthogonal projector identity**: `A_n * A_nᵀ = I_n - Z (Zᵀ Z)⁻¹ Zᵀ` (`sec:regression`). -/
theorem mul_transpose_regOrthMatrix {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : Function.Injective Z.mulVec) :
    regOrthMatrix Z hZ * (regOrthMatrix Z hZ)ᵀ =
      1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix Z).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Z).mpr hZ
  let A := regOrthMatrix Z hZ
  have hAZ : Aᵀ * Z = 0 := transpose_mul_design_regOrthMatrix Z hZ
  have hmulVec : ∀ y : Fin n → ℝ,
      (A * Aᵀ) *ᵥ y = (1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ) *ᵥ y := fun y ↦ by
    let βhat := ProbabilityTheory.multipleOlsEstimate Z y
    let r := ProbabilityTheory.multipleOlsResidual Z y
    have hy : y = Z *ᵥ βhat + r := by
      ext i; simp [r, βhat, ProbabilityTheory.multipleOlsResidual_apply]
    have hr_orth : Zᵀ *ᵥ r = 0 := ProbabilityTheory.transpose_mulVec_multipleOlsResidual hunit y
    have hr_mem : WithLp.toLp 2 r ∈ (LinearMap.range (Matrix.toEuclideanLin Z))ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨v, rfl⟩
      rw [PiLp.inner_apply]
      have hZv : (Matrix.toEuclideanLin Z v).ofLp = Z *ᵥ v.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Z v
      have hdot : (∑ i : Fin n, r i * (Z *ᵥ v.ofLp) i) = 0 := by
        change r ⬝ᵥ (Z *ᵥ v.ofLp) = 0
        rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hr_orth,
          dotProduct_zero]
      simpa [hZv] using hdot
    let rsub : ↥(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ := ⟨WithLp.toLp 2 r, hr_mem⟩
    have hrepr := (regOrthBasis Z hZ).sum_repr' rsub
    have hAAr : (A * Aᵀ) *ᵥ r = r := by
      ext i
      have hi := congrArg (fun x : ↥(LinearMap.range (Matrix.toEuclideanLin Z))ᗮ ↦
        (x : EuclideanSpace ℝ (Fin n)).ofLp i) hrepr
      have hcoeff : ∀ j : Fin (n - d), ⟪regOrthBasis Z hZ j, rsub⟫ = (Aᵀ *ᵥ r) j := fun j ↦ by
        change ⟪(regOrthBasis Z hZ j : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 r⟫ = _
        rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [A, Matrix.transpose_apply, mul_comm]
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      have hsum_val : (∑ j : Fin (n - d), ⟪regOrthBasis Z hZ j, rsub⟫ * A i j) = r i := by
        simpa [A, rsub, Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul] using hi
      rw [← hsum_val]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j, mul_comm]
    have hAAZ : (A * Aᵀ) *ᵥ (Z *ᵥ βhat) = 0 := by
      rw [← Matrix.mulVec_mulVec (Z *ᵥ βhat) A Aᵀ, Matrix.mulVec_mulVec βhat Aᵀ Z, hAZ,
        Matrix.zero_mulVec, Matrix.mulVec_zero]
    have hrhs : (1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ) *ᵥ y = r := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]; rfl
    rw [hrhs]; conv_lhs => rw [hy]
    rw [Matrix.mulVec_add, hAAZ, zero_add, hAAr]
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hmulVec (Pi.single j 1)) i

end OrthonormalComplement

/-! ### 4. Maximal Invariance of `M_n = (U_n, X_n, Z_n)` and Freeness/Properness -/

section MaximalInvarianceAndProperAction

/-- Response vectors `Y ∈ ℝ^n` with `Aᵀ *ᵥ Y ≠ 0`, tagged with `Z` and `A` satisfying `Aᵀ * Z = 0`
so `RegScaleShiftGroup d` acts via `(c, v) • Y = c • Y + Z *ᵥ v`. -/
@[ext]
structure RegNonzeroY {n d k : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (hAZ : Aᵀ * Z = 0) where
  /-- The underlying response vector `Y ∈ ℝ^n`. -/
  val : Fin n → ℝ
  /-- Nonvanishing of `Aᵀ *ᵥ Y`. -/
  ne_zero : Aᵀ *ᵥ val ≠ 0

instance instTopologicalSpaceRegNonzeroY {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {hAZ : Aᵀ * Z = 0} :
    TopologicalSpace (RegNonzeroY Z A hAZ) :=
  TopologicalSpace.induced RegNonzeroY.val inferInstance

instance instT2SpaceRegNonzeroY {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {hAZ : Aᵀ * Z = 0} :
    T2Space (RegNonzeroY Z A hAZ) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h ↦ RegNonzeroY.ext h⟩

instance instMulActionRegNonzeroY {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {hAZ : Aᵀ * Z = 0} :
    MulAction (RegScaleShiftGroup d) (RegNonzeroY Z A hAZ) where
  smul g Y := ⟨g.scale.1 • Y.val + Z *ᵥ g.shift, by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec,
      add_zero]
    exact smul_ne_zero g.scale.2.ne' Y.ne_zero⟩
  one_smul Y := RegNonzeroY.ext <| by
    change (1 : ℝ) • Y.val + Z *ᵥ 0 = Y.val; rw [one_smul, Matrix.mulVec_zero, add_zero]
  mul_smul g₁ g₂ Y := RegNonzeroY.ext <| by
    change (g₁.scale.1 * g₂.scale.1) • Y.val + Z *ᵥ (g₁.scale.1 • g₂.shift + g₁.shift) =
      g₁.scale.1 • (g₂.scale.1 • Y.val + Z *ᵥ g₂.shift) + Z *ᵥ g₁.shift
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, add_assoc]

@[simp, grind =]
lemma regNonzeroY_smul_val {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {hAZ : Aᵀ * Z = 0}
    (g : RegScaleShiftGroup d) (Y : RegNonzeroY Z A hAZ) :
    (g • Y).val = g.scale.1 • Y.val + Z *ᵥ g.shift := rfl

instance instContinuousSMulRegNonzeroY {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {hAZ : Aᵀ * Z = 0} :
    ContinuousSMul (RegScaleShiftGroup d) (RegNonzeroY Z A hAZ) where
  continuous_smul := by
    have hindY : Topology.IsInducing (RegNonzeroY.val (hAZ := hAZ)) := ⟨rfl⟩
    have hindG := isInducing_regScaleShiftGroup d
    have hsc : Continuous (fun g : RegScaleShiftGroup d ↦ g.scale.1) :=
      continuous_subtype_val.comp (continuous_fst.comp hindG.continuous)
    have hsh : Continuous (fun g : RegScaleShiftGroup d ↦ g.shift) :=
      continuous_snd.comp hindG.continuous
    rw [hindY.continuous_iff]
    exact ((hsc.comp continuous_fst).smul (hindY.continuous.comp continuous_snd)).add
      (continuous_const.matrix_mulVec (hsh.comp continuous_fst))

/-- Action of `RegScaleShiftGroup d` on `(Fin n → ℝ) × RegNonzeroY Z A hAZ` fixing `X`. -/
scoped instance instMulActionRegXNonzeroY {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} {hAZ : Aᵀ * Z = 0} :
    MulAction (RegScaleShiftGroup d) ((Fin n → ℝ) × RegNonzeroY Z A hAZ) where
  smul g p := (p.1, g • p.2)
  one_smul p := Prod.ext rfl (one_smul _ p.2)
  mul_smul g₁ g₂ p := Prod.ext rfl (mul_smul g₁ g₂ p.2)

/-- The maximal invariant statistic `M_n(X, Y, Z) = (‖Aᵀ Y‖₂⁻¹ • (Aᵀ Y), X, Z)` (`sec:regression`),
with Euclidean unit vector component in `EuclideanSpace ℝ (Fin k)`. -/
def regMaxInvStat {n d k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (D : RegData n d) :
    EuclideanSpace ℝ (Fin k) × (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ :=
  (‖WithLp.toLp 2 (Aᵀ *ᵥ D.2.1)‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ D.2.1), D.1, D.2.2)

lemma regMaxInvStat_def {n d k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (D : RegData n d) :
    regMaxInvStat A D =
      (‖WithLp.toLp 2 (Aᵀ *ᵥ D.2.1)‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ D.2.1), D.1, D.2.2) := rfl

/-- **Maximal invariance of `M_n = (U_n, X_n, Z_n)`** on `{Y | Aᵀ *ᵥ Y ≠ 0}`: for any `Z` and `A`
satisfying `Aᵀ * Z = 0` and `A * Aᵀ = 1 - Z (Zᵀ Z)⁻¹ Zᵀ`, `(X, Y) ↦ regMaxInvStat A (X, Y.val, Z)`
is maximally invariant under `RegScaleShiftGroup d`. -/
theorem regMaxInvStat_isMaximalInvariant {n d k : ℕ}
    {Z : Matrix (Fin n) (Fin d) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hAZ : Aᵀ * Z = 0)
    (hProj : A * Aᵀ = 1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ) :
    IsMaximalInvariant (RegScaleShiftGroup d)
      (fun p : (Fin n → ℝ) × RegNonzeroY Z A hAZ ↦ regMaxInvStat A (p.1, p.2.val, Z)) := by
  rw [isMaximalInvariant_iff]
  refine ⟨fun g p ↦ ?_, fun p₁ p₂ h ↦ ?_⟩
  · have hAY : Aᵀ *ᵥ (g • p.2).val = g.scale.1 • (Aᵀ *ᵥ p.2.val) := by
      rw [regNonzeroY_smul_val, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAZ,
        Matrix.zero_mulVec, add_zero]
    simp only [regMaxInvStat_def]
    refine Prod.ext ?_ rfl
    change ‖WithLp.toLp 2 (Aᵀ *ᵥ (g • p.2).val)‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ (g • p.2).val) =
      ‖WithLp.toLp 2 (Aᵀ *ᵥ p.2.val)‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ p.2.val)
    rw [hAY, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg g.scale.2.le, mul_inv, smul_smul]
    congr 1
    field_simp [g.scale.2.ne']
  · have hX : p₁.1 = p₂.1 := congrArg (fun q ↦ q.2.1) h
    have hU : ‖WithLp.toLp 2 (Aᵀ *ᵥ p₁.2.val)‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ p₁.2.val) =
        ‖WithLp.toLp 2 (Aᵀ *ᵥ p₂.2.val)‖⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ p₂.2.val) :=
      congrArg Prod.fst h
    have hn₁ : 0 < ‖WithLp.toLp 2 (Aᵀ *ᵥ p₁.2.val)‖ :=
      norm_pos_iff.mpr fun h0 ↦ p₁.2.ne_zero (congrArg WithLp.ofLp h0)
    have hn₂ : 0 < ‖WithLp.toLp 2 (Aᵀ *ᵥ p₂.2.val)‖ :=
      norm_pos_iff.mpr fun h0 ↦ p₂.2.ne_zero (congrArg WithLp.ofLp h0)
    let c : {c : ℝ // 0 < c} :=
      ⟨‖WithLp.toLp 2 (Aᵀ *ᵥ p₂.2.val)‖ / ‖WithLp.toLp 2 (Aᵀ *ᵥ p₁.2.val)‖, div_pos hn₂ hn₁⟩
    have hAw : c.1 • (Aᵀ *ᵥ p₁.2.val) = Aᵀ *ᵥ p₂.2.val := by
      have hsc := congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦
        ‖WithLp.toLp 2 (Aᵀ *ᵥ p₂.2.val)‖ • w) hU
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hn₂.ne', one_smul] at hsc
      simpa [c, div_eq_mul_inv] using congrArg WithLp.ofLp hsc
    let diff : Fin n → ℝ := p₂.2.val - c.1 • p₁.2.val
    have hAdiff : Aᵀ *ᵥ diff = 0 := by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAw, sub_self]
    refine ⟨⟨c, ProbabilityTheory.multipleOlsEstimate Z diff⟩,
      Prod.ext hX (RegNonzeroY.ext ?_)⟩
    have hproj_diff : (A * Aᵀ) *ᵥ diff = 0 := by
      rw [← Matrix.mulVec_mulVec, hAdiff, Matrix.mulVec_zero]
    rw [hProj, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at hproj_diff
    have hdiff_eq : diff = Z *ᵥ ProbabilityTheory.multipleOlsEstimate Z diff :=
      sub_eq_zero.mp hproj_diff
    change c.1 • p₁.2.val + Z *ᵥ ProbabilityTheory.multipleOlsEstimate Z diff = p₂.2.val
    rw [← hdiff_eq]; simp [diff]

/-- Specialization of `regMaxInvStat_isMaximalInvariant` to `regOrthMatrix Z hZ`. -/
theorem regMaxInvStat_regOrthMatrix_isMaximalInvariant {n d : ℕ}
    (Z : Matrix (Fin n) (Fin d) ℝ) (hZ : Function.Injective Z.mulVec) :
    IsMaximalInvariant (RegScaleShiftGroup d)
      (fun p : (Fin n → ℝ) ×
          RegNonzeroY Z (regOrthMatrix Z hZ) (transpose_mul_design_regOrthMatrix Z hZ) ↦
        regMaxInvStat (regOrthMatrix Z hZ) (p.1, p.2.val, Z)) :=
  regMaxInvStat_isMaximalInvariant (transpose_mul_design_regOrthMatrix Z hZ)
    (mul_transpose_regOrthMatrix Z hZ)

/-- For full-column-rank `Z` and `Aᵀ * Z = 0`, the action `(c, v) • Y = c • Y + Z *ᵥ v` of
`RegScaleShiftGroup d` on `{Y | Aᵀ *ᵥ Y ≠ 0}` is free. -/
theorem isFreeAction_reg_nonzero {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} (hZ : Function.Injective Z.mulVec) (hAZ : Aᵀ * Z = 0) :
    IsFreeAction (RegScaleShiftGroup d) (RegNonzeroY Z A hAZ) := by
  rw [isFreeAction_iff]
  intro g Y hfix
  have hval : g.scale.1 • Y.val + Z *ᵥ g.shift = Y.val := congrArg RegNonzeroY.val hfix
  have hA : g.scale.1 • (Aᵀ *ᵥ Y.val) = Aᵀ *ᵥ Y.val := by
    have := congrArg (Aᵀ *ᵥ ·) hval
    rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec,
      add_zero] at this
  have hsc_val : g.scale.1 = 1 := sub_eq_zero.mp <|
    (smul_eq_zero.mp (by rw [sub_smul, one_smul, hA, sub_self])).resolve_right Y.ne_zero
  have hsc : g.scale = 1 := Subtype.ext hsc_val
  have hsh : g.shift = 0 := by
    rw [hsc_val, one_smul, add_eq_left] at hval
    exact hZ (by rw [hval, Matrix.mulVec_zero])
  exact RegScaleShiftGroup.ext hsc hsh

/-- For full-column-rank `Z` and `Aᵀ * Z = 0`, the action `(c, v) • Y = c • Y + Z *ᵥ v` of
`RegScaleShiftGroup d` on `{Y | Aᵀ *ᵥ Y ≠ 0}` is proper. -/
theorem properSMul_reg_nonzero {n d k : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ} (hZ : Function.Injective Z.mulVec) (hAZ : Aᵀ * Z = 0) :
    ProperSMul (RegScaleShiftGroup d) (RegNonzeroY Z A hAZ) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 Y₂ Y₁ hlim ↦ ?_⟩
  have hindY : Topology.IsInducing (RegNonzeroY.val (hAZ := hAZ)) := ⟨rfl⟩
  have hlim1 : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦ (p.1 • p.2).val)
      𝒰 (𝓝 Y₂.val) := (hindY.continuous.comp continuous_fst).tendsto (Y₂, Y₁) |>.comp hlim
  have hlim2 : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦ p.2.val)
      𝒰 (𝓝 Y₁.val) := (hindY.continuous.comp continuous_snd).tendsto (Y₂, Y₁) |>.comp hlim
  have hAT_cont : Continuous (fun y : Fin n → ℝ ↦ Aᵀ *ᵥ y) :=
    continuous_const.matrix_mulVec continuous_id
  have hnorm1 : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦
      ‖Aᵀ *ᵥ (p.1 • p.2).val‖) 𝒰 (𝓝 ‖Aᵀ *ᵥ Y₂.val‖) :=
    (continuous_norm.comp hAT_cont).tendsto Y₂.val |>.comp hlim1
  have hnorm2 : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦
      ‖Aᵀ *ᵥ p.2.val‖) 𝒰 (𝓝 ‖Aᵀ *ᵥ Y₁.val‖) :=
    (continuous_norm.comp hAT_cont).tendsto Y₁.val |>.comp hlim2
  have hn₁ : 0 < ‖Aᵀ *ᵥ Y₁.val‖ := norm_pos_iff.mpr Y₁.ne_zero
  have hn₂ : 0 < ‖Aᵀ *ᵥ Y₂.val‖ := norm_pos_iff.mpr Y₂.ne_zero
  let c₀ : {c : ℝ // 0 < c} := ⟨‖Aᵀ *ᵥ Y₂.val‖ / ‖Aᵀ *ᵥ Y₁.val‖, div_pos hn₂ hn₁⟩
  have hc_val_lim : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦ p.1.scale.1)
      𝒰 (𝓝 c₀.1) := by
    refine (hnorm1.div hnorm2 hn₁.ne').congr fun p ↦ ?_
    simp only [Pi.div_apply]
    have hAp : Aᵀ *ᵥ (p.1 • p.2).val = p.1.scale.1 • (Aᵀ *ᵥ p.2.val) := by
      rw [regNonzeroY_smul_val, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAZ,
        Matrix.zero_mulVec, add_zero]
    rw [hAp, norm_smul, Real.norm_of_nonneg p.1.scale.2.le,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr p.2.ne_zero)]
  have hunit : IsUnit (ProbabilityTheory.gramMatrix Z).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Z).mpr hZ
  let v₀ : Fin d → ℝ := ProbabilityTheory.multipleOlsEstimate Z (Y₂.val - c₀.1 • Y₁.val)
  have hv_lim : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦ p.1.shift)
      𝒰 (𝓝 v₀) := by
    have hdiff : Tendsto (fun p : RegScaleShiftGroup d × RegNonzeroY Z A hAZ ↦
        (p.1 • p.2).val - p.1.scale.1 • p.2.val) 𝒰 (𝓝 (Y₂.val - c₀.1 • Y₁.val)) :=
      hlim1.sub (hc_val_lim.smul hlim2)
    have hols_cont : Continuous (fun y : Fin n → ℝ ↦ ProbabilityTheory.multipleOlsEstimate Z y) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
    refine ((hols_cont.tendsto _).comp hdiff).congr fun p ↦ ?_
    simp only [Function.comp_apply]
    have hZv : (p.1 • p.2).val - p.1.scale.1 • p.2.val = Z *ᵥ p.1.shift := by
      simp [regNonzeroY_smul_val]
    rw [hZv, ProbabilityTheory.multipleOlsEstimate_mulVec hunit]
  refine ⟨⟨c₀, v₀⟩, ?_⟩
  rw [(isInducing_regScaleShiftGroup d).tendsto_nhds_iff]
  exact (tendsto_subtype_rng.mpr hc_val_lim).prodMk_nhds hv_lim

end MaximalInvarianceAndProperAction

end Papers.arxiv_2208_07610
