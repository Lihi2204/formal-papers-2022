module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Optimization.GeometricProgramming.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Ambient Positive Orthant Lie Group and Open Probabilistic Simplex

This module formalizes Section 1 of Birtea and Gavra (`arXiv:2206.03774`), establishing:

1. **Positive orthant carrier and Abelian Lie group structure**: `PositiveOrthant ι` as the
   strictly positive subtype of `ι → ℝ` (`Optimization.positiveOrthant ι`), equipped with
   componentwise multiplication `x * y`, identity `1`, inversion `x⁻¹`, smooth open-submanifold
   structure `IsManifold 𝓘(ℝ, ι → ℝ) ∞`, and `LieGroup 𝓘(ℝ, ι → ℝ) ∞` instance.
2. **Global exponential and logarithmic diffeomorphisms**: `orthantExp` and `orthantLog`
   forming both a smooth diffeomorphism `orthantDiffeomorph` between `ι → ℝ` and
   `PositiveOrthant ι` and a continuous multiplicative isomorphism
   `orthantMulEquiv : Additive (ι → ℝ) ≃ₜ* PositiveOrthant ι`.
3. **Real vector space structure on the positive orthant**: scalar multiplication
   `orthantSmul c x := orthantExp (c • orthantLog x)`, coordinate formula
   `(orthantSmul c x).1 i = (x.1 i) ^ c`, and the full vector space laws.
4. **Open simplex carrier and perturbation**: `OpenSimplexCarrier ι` as the subtype of
   `Convexity.openSimplex ι`, Aitchison's perturbation operation `simplexPerturb`, and non-closure
   of `OpenSimplexCarrier ι` under ambient orthant multiplication when `Nontrivial ι`.

## Main declarations

- `PositiveOrthant`, `OpenSimplexCarrier`, `ZeroSumTangent`.
- `orthantExp`, `orthantLog`, `orthantDiffeomorph`, `orthantMulEquiv`.
- `orthantSmul`, `orthantSmul_apply`, `orthantSmul_add`, `add_orthantSmul`, `mul_orthantSmul`,
  `one_orthantSmul`, `zero_orthantSmul`.
- `simplexPerturb`, `simplexPerturb_comm`, `simplexPerturb_assoc`,
  `not_closed_ambient_mul_openSimplex`.

## Source correspondence

Read against `BG_QuotientMetrics.tex` (Section 1, lines 87–125):
- Ambient Abelian Lie group $(\mathbb{R}^{N+1}_{>0}, \oplus)$: `CommGroup (PositiveOrthant ι)`,
  `LieGroup 𝓘(ℝ, ι → ℝ) ∞ (PositiveOrthant ι)`.
- Global diffeomorphisms $\mathrm{Exp}$ and $\mathrm{Log}$: `orthantExp`, `orthantLog`,
  `orthantDiffeomorph`, `orthantMulEquiv`.
- Scalar multiplication $c \odot x = \mathrm{Exp}(c\,\mathrm{Log}\,x) = (x_i^c)_i$:
  `orthantSmul` and its algebraic laws.
- Open simplex $\Delta_N^0$, perturbation $\lambda * \mu$, and non-closure under $\oplus$:
  `OpenSimplexCarrier`, `simplexPerturb`, `not_closed_ambient_mul_openSimplex`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset
open scoped Topology Manifold ContDiff

namespace Papers.arxiv_2206_03774

/-! ### 1. Positive Orthant and Open Simplex Carriers -/

section Carriers

/-- The open positive orthant
$\mathbb{R}^{\iota}_{>0} = \{x : \iota \to \mathbb{R} \mid \forall i,\, 0 < x_i\}$
as a subtype of `ι → ℝ`. -/
abbrev PositiveOrthant (ι : Type*) : Type _ :=
  {x : ι → ℝ // x ∈ Optimization.positiveOrthant ι}

/-- The open probabilistic simplex
$\Delta_\iota^0 = \{\lambda : \iota \to \mathbb{R} \mid
  (\forall i,\, 0 < \lambda_i) \wedge \sum_i \lambda_i = 1\}$
as a subtype of `ι → ℝ`. -/
abbrev OpenSimplexCarrier (ι : Type*) [Fintype ι] : Type _ :=
  {π : ι → ℝ // π ∈ Convexity.openSimplex ι}

/-- The zero-sum hyperplane
$T_{e_a}\Delta_\iota^0 = \{\xi : \iota \to \mathbb{R} \mid \sum_i \xi_i = 0\}$. -/
abbrev ZeroSumTangent (ι : Type*) [Fintype ι] : Type _ :=
  Convexity.zeroSumHyperplane ι

end Carriers

/-! ### 2. Abelian Group and Open-Submanifold Lie Group Structure on `PositiveOrthant ι` -/

section OrthantGroup

variable {ι : Type*}

/-- `Optimization.positiveOrthant ι` is open in `ι → ℝ` for finite `ι`. -/
theorem isOpen_positiveOrthant [Finite ι] : IsOpen (Optimization.positiveOrthant ι) := by
  have h : Optimization.positiveOrthant ι = ⋂ i : ι, {x : ι → ℝ | 0 < x i} := by
    ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- Every point of `OpenSimplexCarrier ι` lies in `PositiveOrthant ι`. -/
def OpenSimplexCarrier.toPositiveOrthant [Fintype ι] (π : OpenSimplexCarrier ι) :
    PositiveOrthant ι :=
  ⟨π.1, (Convexity.mem_openSimplex_iff.mp π.2).1⟩

@[simp]
lemma OpenSimplexCarrier.toPositiveOrthant_val [Fintype ι] (π : OpenSimplexCarrier ι) :
    π.toPositiveOrthant.1 = π.1 :=
  rfl

/-- `OpenSimplexCarrier.toPositiveOrthant` is injective. -/
theorem OpenSimplexCarrier.toPositiveOrthant_injective [Fintype ι] :
    Function.Injective (OpenSimplexCarrier.toPositiveOrthant (ι := ι)) := by
  intro π₁ π₂ h
  exact Subtype.ext (congrArg (fun x : PositiveOrthant ι ↦ x.1) h)

noncomputable instance instCommGroupPositiveOrthant : CommGroup (PositiveOrthant ι) where
  mul x y := ⟨fun i ↦ x.1 i * y.1 i, fun i ↦ mul_pos (x.2 i) (y.2 i)⟩
  mul_assoc x y z := Subtype.ext (funext fun i ↦ mul_assoc (x.1 i) (y.1 i) (z.1 i))
  one := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  one_mul x := Subtype.ext (funext fun i ↦ one_mul (x.1 i))
  mul_one x := Subtype.ext (funext fun i ↦ mul_one (x.1 i))
  inv x := ⟨fun i ↦ (x.1 i)⁻¹, fun i ↦ inv_pos.mpr (x.2 i)⟩
  inv_mul_cancel x := Subtype.ext (funext fun i ↦ inv_mul_cancel₀ (x.2 i).ne')
  mul_comm x y := Subtype.ext (funext fun i ↦ mul_comm (x.1 i) (y.1 i))

@[simp]
lemma PositiveOrthant.mul_val (x y : PositiveOrthant ι) (i : ι) :
    (x * y).1 i = x.1 i * y.1 i :=
  rfl

@[simp]
lemma PositiveOrthant.one_val (i : ι) :
    (1 : PositiveOrthant ι).1 i = 1 :=
  rfl

@[simp]
lemma PositiveOrthant.inv_val (x : PositiveOrthant ι) (i : ι) :
    (x⁻¹).1 i = (x.1 i)⁻¹ :=
  rfl

@[simp]
lemma PositiveOrthant.div_val (x y : PositiveOrthant ι) (i : ι) :
    (x / y).1 i = x.1 i / y.1 i := by
  rw [div_eq_mul_inv, PositiveOrthant.mul_val, PositiveOrthant.inv_val, div_eq_mul_inv]

@[simp]
lemma PositiveOrthant.npow_val (x : PositiveOrthant ι) (n : ℕ) (i : ι) :
    (x ^ n).1 i = (x.1 i) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, PositiveOrthant.mul_val, ih, pow_succ]

@[simp]
lemma PositiveOrthant.zpow_val (x : PositiveOrthant ι) (n : ℤ) (i : ι) :
    (x ^ n).1 i = (x.1 i) ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, PositiveOrthant.inv_val, PositiveOrthant.npow_val, zpow_negSucc]

/-- The inclusion `Subtype.val : PositiveOrthant ι → (ι → ℝ)` is an open embedding. -/
theorem isOpenEmbedding_orthantVal [Finite ι] :
    Topology.IsOpenEmbedding (Subtype.val : PositiveOrthant ι → (ι → ℝ)) :=
  isOpen_positiveOrthant.isOpenEmbedding_subtypeVal

noncomputable instance instChartedSpacePositiveOrthant [Finite ι] :
    ChartedSpace (ι → ℝ) (PositiveOrthant ι) :=
  isOpenEmbedding_orthantVal.singletonChartedSpace

section Manifold

variable [Fintype ι]

noncomputable instance instIsManifoldPositiveOrthant (n : ℕ∞ω) :
    IsManifold 𝓘(ℝ, ι → ℝ) n (PositiveOrthant ι) :=
  isOpenEmbedding_orthantVal.isManifold_singleton

/-- The inclusion `Subtype.val : PositiveOrthant ι → (ι → ℝ)` is smooth. -/
theorem contMDiff_orthantVal (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n (Subtype.val : PositiveOrthant ι → (ι → ℝ)) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_orthantVal

/-- `PositiveOrthant ι` is a smooth Abelian Lie group under componentwise multiplication. -/
noncomputable instance instLieGroupPositiveOrthant :
    LieGroup 𝓘(ℝ, ι → ℝ) ∞ (PositiveOrthant ι) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_orthantVal
    have hEq :
        (Subtype.val : PositiveOrthant ι → ι → ℝ) ∘
            (fun p : PositiveOrthant ι × PositiveOrthant ι ↦ p.1 * p.2) =
          (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ p.1 i * p.2 i) ∘
            (fun p : PositiveOrthant ι × PositiveOrthant ι ↦ (p.1.1, p.2.1)) := by
      ext p i; rfl
    rw [hEq]
    have hpair :
        ContMDiff (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) ∞
          (fun p : PositiveOrthant ι × PositiveOrthant ι ↦ (p.1.1, p.2.1)) :=
      ((contMDiff_orthantVal ∞).comp contMDiff_fst).prodMk_space
        ((contMDiff_orthantVal ∞).comp contMDiff_snd)
    refine ContMDiff.comp ?_ hpair
    rw [contMDiff_iff_contDiff]
    exact contDiff_pi.mpr fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
        contDiff_fst).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
          contDiff_snd)
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_orthantVal
    have hEq :
        (Subtype.val : PositiveOrthant ι → ι → ℝ) ∘ (fun x : PositiveOrthant ι ↦ x⁻¹) =
          (fun u : ι → ℝ ↦ fun i ↦ (u i)⁻¹) ∘ Subtype.val := by
      ext x i; rfl
    rw [hEq]
    intro x
    refine ContMDiffAt.comp x ?_ ((contMDiff_orthantVal ∞) x)
    rw [contMDiffAt_iff_contDiffAt]
    exact contDiffAt_pi.mpr fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt.inv
        (x.2 i).ne'

end Manifold

end OrthantGroup

/-! ### 3. Global Exponential and Logarithmic Diffeomorphisms -/

section ExpLog

variable {ι : Type*}

/-- Componentwise exponential map `orthantExp : (ι → ℝ) → PositiveOrthant ι`. -/
noncomputable def orthantExp (ξ : ι → ℝ) : PositiveOrthant ι :=
  ⟨Optimization.coordExp ξ, Optimization.coordExp_mem_positiveOrthant ξ⟩

/-- Definitional unfolding of `orthantExp`. -/
lemma orthantExp_def (ξ : ι → ℝ) :
    orthantExp ξ = ⟨Optimization.coordExp ξ, Optimization.coordExp_mem_positiveOrthant ξ⟩ :=
  rfl

@[simp]
lemma orthantExp_val (ξ : ι → ℝ) (i : ι) :
    (orthantExp ξ).1 i = Real.exp (ξ i) :=
  rfl

/-- Componentwise logarithm map `orthantLog : PositiveOrthant ι → (ι → ℝ)`. -/
noncomputable def orthantLog (x : PositiveOrthant ι) : ι → ℝ :=
  Optimization.coordLog x.1

/-- Definitional unfolding of `orthantLog`. -/
lemma orthantLog_def (x : PositiveOrthant ι) :
    orthantLog x = Optimization.coordLog x.1 :=
  rfl

@[simp]
lemma orthantLog_apply (x : PositiveOrthant ι) (i : ι) :
    orthantLog x i = Real.log (x.1 i) :=
  rfl

@[simp]
lemma orthantLog_orthantExp (ξ : ι → ℝ) :
    orthantLog (orthantExp ξ) = ξ :=
  Optimization.coordLog_coordExp ξ

@[simp]
lemma orthantExp_orthantLog (x : PositiveOrthant ι) :
    orthantExp (orthantLog x) = x :=
  Subtype.ext (Optimization.coordExp_coordLog x.2)

@[simp]
lemma orthantExp_zero :
    orthantExp (0 : ι → ℝ) = 1 :=
  Subtype.ext Optimization.coordExp_zero

@[simp]
lemma orthantLog_one :
    orthantLog (1 : PositiveOrthant ι) = 0 :=
  Optimization.coordLog_one

theorem orthantExp_add (ξ η : ι → ℝ) :
    orthantExp (ξ + η) = orthantExp ξ * orthantExp η :=
  Subtype.ext (funext fun i ↦ Real.exp_add (ξ i) (η i))

theorem orthantLog_mul (x y : PositiveOrthant ι) :
    orthantLog (x * y) = orthantLog x + orthantLog y :=
  funext fun i ↦ Real.log_mul (x.2 i).ne' (y.2 i).ne'

theorem orthantLog_inv (x : PositiveOrthant ι) :
    orthantLog (x⁻¹) = -orthantLog x :=
  funext fun i ↦ Real.log_inv (x.1 i)

theorem orthantExp_injective : Function.Injective (orthantExp (ι := ι)) :=
  Function.LeftInverse.injective orthantLog_orthantExp

theorem orthantLog_injective : Function.Injective (orthantLog (ι := ι)) :=
  Function.LeftInverse.injective orthantExp_orthantLog

section FiniteExpLog

variable [Fintype ι]

/-- `orthantExp` is `C^∞` smooth. -/
theorem contDiff_orthantExp_val : ContDiff ℝ ∞ (fun ξ : ι → ℝ ↦ (orthantExp ξ).1) :=
  contDiff_pi.mpr fun i ↦
    Real.contDiff_exp.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff

/-- `orthantLog` is `C^∞` smooth on `PositiveOrthant ι`. -/
theorem contDiffAt_orthantLog (x : PositiveOrthant ι) :
    ContDiffAt ℝ ∞ (Optimization.coordLog (ι := ι)) x.1 :=
  contDiffAt_pi.mpr fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt.log
      (x.2 i).ne')

/-- Global `C^∞` diffeomorphism between `ι → ℝ` and `PositiveOrthant ι`. -/
noncomputable def orthantDiffeomorph :
    Diffeomorph 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (ι → ℝ) (PositiveOrthant ι) ∞ where
  toFun := orthantExp
  invFun := orthantLog
  left_inv := orthantLog_orthantExp
  right_inv := orthantExp_orthantLog
  contMDiff_toFun := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_orthantVal
    change ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) ∞ (fun ξ : ι → ℝ ↦ (orthantExp ξ).1)
    rw [contMDiff_iff_contDiff]
    exact contDiff_orthantExp_val
  contMDiff_invFun := by
    intro x
    change ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) ∞ (Optimization.coordLog ∘ Subtype.val) x
    refine ContMDiffAt.comp x ?_ ((contMDiff_orthantVal ∞) x)
    rw [contMDiffAt_iff_contDiffAt]
    exact contDiffAt_orthantLog x

/-- Continuous group isomorphism `(Multiplicative (ι → ℝ)) ≃ₜ* PositiveOrthant ι`. -/
noncomputable def orthantMulEquiv : Multiplicative (ι → ℝ) ≃ₜ* PositiveOrthant ι where
  toFun ξ := orthantExp (Multiplicative.toAdd ξ)
  invFun x := Multiplicative.ofAdd (orthantLog x)
  left_inv ξ := by simp
  right_inv x := by simp
  map_mul' ξ η := orthantExp_add (Multiplicative.toAdd ξ) (Multiplicative.toAdd η)
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)) _
  continuous_invFun := by
    refine continuous_ofAdd.comp (continuous_pi fun i ↦ ?_)
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hc : Continuous (fun y : PositiveOrthant ι ↦ y.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact ContinuousAt.comp (g := Real.log) (f := fun y : PositiveOrthant ι ↦ y.1 i)
      (Real.continuousAt_log (x.2 i).ne') hc.continuousAt

end FiniteExpLog

end ExpLog

/-! ### 4. Real Vector Space Structure on `PositiveOrthant ι` -/

section OrthantVectorSpace

variable {ι : Type*}

/-- Scalar multiplication $c \odot x := \mathrm{Exp}(c\,\mathrm{Log}\,x)$ on `PositiveOrthant ι`. -/
noncomputable def orthantSmul (c : ℝ) (x : PositiveOrthant ι) : PositiveOrthant ι :=
  orthantExp (c • orthantLog x)

/-- Definitional unfolding of `orthantSmul`. -/
lemma orthantSmul_def (c : ℝ) (x : PositiveOrthant ι) :
    orthantSmul c x = orthantExp (c • orthantLog x) :=
  rfl

/-- Coordinate formula $(c \odot x)_i = x_i^c$. -/
@[simp]
lemma orthantSmul_apply (c : ℝ) (x : PositiveOrthant ι) (i : ι) :
    (orthantSmul c x).1 i = (x.1 i) ^ c := by
  rw [orthantSmul_def, orthantExp_val, Pi.smul_apply, smul_eq_mul, orthantLog_apply,
    mul_comm, Real.rpow_def_of_pos (x.2 i)]

@[simp]
lemma orthantLog_orthantSmul (c : ℝ) (x : PositiveOrthant ι) :
    orthantLog (orthantSmul c x) = c • orthantLog x :=
  orthantLog_orthantExp (c • orthantLog x)

@[simp]
lemma orthantExp_smul (c : ℝ) (ξ : ι → ℝ) :
    orthantExp (c • ξ) = orthantSmul c (orthantExp ξ) := by
  rw [orthantSmul_def, orthantLog_orthantExp]

@[simp]
lemma one_orthantSmul (x : PositiveOrthant ι) :
    orthantSmul 1 x = x := by
  rw [orthantSmul_def, one_smul, orthantExp_orthantLog]

@[simp]
lemma zero_orthantSmul (x : PositiveOrthant ι) :
    orthantSmul 0 x = 1 := by
  rw [orthantSmul_def, zero_smul, orthantExp_zero]

@[simp]
lemma orthantSmul_one (c : ℝ) :
    orthantSmul c (1 : PositiveOrthant ι) = 1 := by
  rw [orthantSmul_def, orthantLog_one, smul_zero, orthantExp_zero]

theorem mul_orthantSmul (a b : ℝ) (x : PositiveOrthant ι) :
    orthantSmul (a * b) x = orthantSmul a (orthantSmul b x) := by
  rw [orthantSmul_def, orthantSmul_def, orthantLog_orthantSmul, mul_smul]

theorem orthantSmul_mul (c : ℝ) (x y : PositiveOrthant ι) :
    orthantSmul c (x * y) = orthantSmul c x * orthantSmul c y := by
  rw [orthantSmul_def, orthantLog_mul, smul_add, orthantExp_add, orthantSmul_def, orthantSmul_def]

theorem add_orthantSmul (a b : ℝ) (x : PositiveOrthant ι) :
    orthantSmul (a + b) x = orthantSmul a x * orthantSmul b x := by
  rw [orthantSmul_def, add_smul, orthantExp_add, orthantSmul_def, orthantSmul_def]

theorem neg_one_orthantSmul (x : PositiveOrthant ι) :
    orthantSmul (-1) x = x⁻¹ := by
  apply orthantLog_injective
  rw [orthantLog_orthantSmul, orthantLog_inv, neg_one_smul]

/-- `Additive (PositiveOrthant ι)` forms a real vector space under `⊕` and `⊙`. -/
noncomputable instance instModuleAdditivePositiveOrthant :
    Module ℝ (Additive (PositiveOrthant ι)) where
  smul c x := Additive.ofMul (orthantSmul c (Additive.toMul x))
  one_smul x := one_orthantSmul (Additive.toMul x)
  mul_smul a b x := mul_orthantSmul a b (Additive.toMul x)
  smul_zero c := orthantSmul_one c
  smul_add c x y := orthantSmul_mul c (Additive.toMul x) (Additive.toMul y)
  add_smul a b x := add_orthantSmul a b (Additive.toMul x)
  zero_smul x := zero_orthantSmul (Additive.toMul x)

/-- Real linear isomorphism `(ι → ℝ) ≃ₗ[ℝ] Additive (PositiveOrthant ι)` given by `orthantExp`
and `orthantLog`. -/
noncomputable def orthantLinearEquiv : (ι → ℝ) ≃ₗ[ℝ] Additive (PositiveOrthant ι) where
  toFun ξ := Additive.ofMul (orthantExp ξ)
  invFun x := orthantLog (Additive.toMul x)
  left_inv ξ := orthantLog_orthantExp ξ
  right_inv x := orthantExp_orthantLog (Additive.toMul x)
  map_add' ξ η := orthantExp_add ξ η
  map_smul' c ξ := by
    change Additive.ofMul (orthantExp (c • ξ)) = Additive.ofMul (orthantSmul c (orthantExp ξ))
    rw [orthantExp_smul]

end OrthantVectorSpace

/-! ### 5. Perturbation Operation on the Open Simplex -/

section SimplexPerturbation

variable {ι : Type*} [Fintype ι]

/-- Aitchison perturbation
$\lambda * \mu = \frac{1}{\sum_i \lambda_i \mu_i} (\lambda_i \mu_i)_i$
on `OpenSimplexCarrier ι`. -/
noncomputable def simplexPerturb (π₁ π₂ : OpenSimplexCarrier ι) : OpenSimplexCarrier ι :=
  let s := ∑ i, π₁.1 i * π₂.1 i
  have hs : 0 < s := by
    have hne : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π₁.2
    exact Finset.sum_pos (fun i _ ↦ mul_pos ((Convexity.mem_openSimplex_iff.mp π₁.2).1 i)
      ((Convexity.mem_openSimplex_iff.mp π₂.2).1 i)) Finset.univ_nonempty
  ⟨fun i ↦ (π₁.1 i * π₂.1 i) / s, by
    rw [Convexity.mem_openSimplex_iff]
    refine ⟨fun i ↦ div_pos (mul_pos ((Convexity.mem_openSimplex_iff.mp π₁.2).1 i)
      ((Convexity.mem_openSimplex_iff.mp π₂.2).1 i)) hs, ?_⟩
    rw [← Finset.sum_div, div_self hs.ne']⟩

@[simp]
lemma simplexPerturb_val (π₁ π₂ : OpenSimplexCarrier ι) (i : ι) :
    (simplexPerturb π₁ π₂).1 i = (π₁.1 i * π₂.1 i) / ∑ j, π₁.1 j * π₂.1 j :=
  rfl

theorem simplexPerturb_comm (π₁ π₂ : OpenSimplexCarrier ι) :
    simplexPerturb π₁ π₂ = simplexPerturb π₂ π₁ := by
  ext i
  simp only [simplexPerturb_val, mul_comm]

theorem simplexPerturb_assoc (π₁ π₂ π₃ : OpenSimplexCarrier ι) :
    simplexPerturb (simplexPerturb π₁ π₂) π₃ = simplexPerturb π₁ (simplexPerturb π₂ π₃) := by
  have hs₁₂ : 0 < ∑ j, π₁.1 j * π₂.1 j := by
    have hne : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π₁.2
    exact Finset.sum_pos (fun i _ ↦ mul_pos ((Convexity.mem_openSimplex_iff.mp π₁.2).1 i)
      ((Convexity.mem_openSimplex_iff.mp π₂.2).1 i)) Finset.univ_nonempty
  have hs₂₃ : 0 < ∑ j, π₂.1 j * π₃.1 j := by
    have hne : Nonempty ι := Convexity.nonempty_of_mem_openSimplex π₂.2
    exact Finset.sum_pos (fun i _ ↦ mul_pos ((Convexity.mem_openSimplex_iff.mp π₂.2).1 i)
      ((Convexity.mem_openSimplex_iff.mp π₃.2).1 i)) Finset.univ_nonempty
  ext i
  simp only [simplexPerturb_val]
  have hsL :
      ∑ j, (π₁.1 j * π₂.1 j / ∑ k, π₁.1 k * π₂.1 k) * π₃.1 j =
        (∑ j, π₁.1 j * π₂.1 j * π₃.1 j) / ∑ k, π₁.1 k * π₂.1 k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsR :
      ∑ j, π₁.1 j * (π₂.1 j * π₃.1 j / ∑ k, π₂.1 k * π₃.1 k) =
        (∑ j, π₁.1 j * π₂.1 j * π₃.1 j) / ∑ k, π₂.1 k * π₃.1 k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsL, hsR]
  have hL :
      (π₁.1 i * π₂.1 i / ∑ j, π₁.1 j * π₂.1 j) * π₃.1 i /
          ((∑ j, π₁.1 j * π₂.1 j * π₃.1 j) / ∑ k, π₁.1 k * π₂.1 k) =
        (π₁.1 i * π₂.1 i * π₃.1 i) / ∑ j, π₁.1 j * π₂.1 j * π₃.1 j := by
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hs₁₂.ne']
  have hR :
      π₁.1 i * (π₂.1 i * π₃.1 i / ∑ j, π₂.1 j * π₃.1 j) /
          ((∑ j, π₁.1 j * π₂.1 j * π₃.1 j) / ∑ k, π₂.1 k * π₃.1 k) =
        (π₁.1 i * π₂.1 i * π₃.1 i) / ∑ j, π₁.1 j * π₂.1 j * π₃.1 j := by
    rw [mul_div_assoc', div_div_div_cancel_right₀ hs₂₃.ne', mul_assoc]
  rw [hL, hR]

/-- When `2 ≤ Fintype.card ι`, `OpenSimplexCarrier ι` is not closed under ambient multiplication
in `PositiveOrthant ι`. -/
theorem not_closed_ambient_mul_openSimplex (hcard : 2 ≤ Fintype.card ι) :
    ∃ π : OpenSimplexCarrier ι,
      (π.toPositiveOrthant * π.toPositiveOrthant).1 ∉ Convexity.openSimplex ι := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let u : OpenSimplexCarrier ι :=
    ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, Convexity.uniform_mem_openSimplex⟩
  refine ⟨u, fun hmem ↦ ?_⟩
  have hsum := (Convexity.mem_openSimplex_iff.mp hmem).2
  simp only [PositiveOrthant.mul_val, OpenSimplexCarrier.toPositiveOrthant_val, u,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv : (Fintype.card ι : ℝ)⁻¹ = 1 := by
    calc (Fintype.card ι : ℝ)⁻¹
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹) := by
          field_simp [hc]
      _ = 1 := hsum
  have heq : (Fintype.card ι : ℝ) = ((1 : ℕ) : ℝ) := by
    simpa using inv_eq_one.mp hinv
  have hcard1 : Fintype.card ι = 1 := Nat.cast_injective heq
  omega

end SimplexPerturbation

end Papers.arxiv_2206_03774
