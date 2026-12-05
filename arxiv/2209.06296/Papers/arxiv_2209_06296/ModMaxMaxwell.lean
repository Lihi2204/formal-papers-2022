module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Nonlinear Maxwell Formalism and Symmetry Criteria

First half of Appendix C of `arXiv:2209.06296v1` under standard Lean axioms: 3D Euclidean cross
products and vector calculus (`spatialDiv`, `spatialCurl`), Riesz constitutive relations,
sourceless nonlinear Maxwell PDEs, energy and canonical momentum continuity laws, stress-tensor
symmetry and trace criteria, and rotational, Lorentz boost, and electromagnetic $SO(2)$ duality
invariance conditions.

## Main declarations

* `Papers.arxiv_2209_06296.Vec3`, `cross3`, `spatialDiv`, `spatialCurl`, `constitutiveE`,
  `constitutiveH`: 3D field-theoretic operators and constitutive relations.
* `Papers.arxiv_2209_06296.SatisfiesSourcelessMaxwell`, `emMomentumDensity`,
  `emStressTensor`, `canonicalEmStressTensor`, `energy_continuity`,
  `momentum_continuity_canonical`: Maxwell PDEs and energy/momentum conservation laws.
* `Papers.arxiv_2209_06296.IsRotationInvariantH`, `SatisfiesLorentzCondition`,
  `IsDualityInvariantH`: rotational, Lorentz boost, conformal, and duality criteria.

## Source correspondence

* Appendix C (`2209.06296v1.tex:954-1005`): sourceless nonlinear Maxwell formalism and symmetry
  conditions.

## Formalization notes

* `\label{H-punto-P-punto}` (`2209.06296v1.tex:974, 979`): omits the time-derivative dot on
  $\mathcal{P}_i$ and swaps $B^i H_j$ to $H^i B_j$ in $T^i_{\ j}$; both `emStressTensor` and
  `canonicalEmStressTensor` are formalized (`Papers/arxiv_2209_06296/README.md`,
  `Papers/arxiv_2209_06296/Errata.lean`).
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace
open ContinuousLinearMap (comp_apply fst snd coe_fst' coe_snd' inl inr inl_apply inr_apply)
open InnerProductSpace (toDual toDual_apply_apply toDual_symm_apply)

/-- Canonical three-dimensional Euclidean vector carrier `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional Euclidean cross product on `Vec3` induced by `crossProduct`. -/
noncomputable def cross3 (u v : Vec3) : Vec3 := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

theorem cross3_def : cross3 = fun u v ↦ WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := (rfl)

@[simp] theorem cross3_apply_zero (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3, cross_apply]

@[simp] theorem cross3_apply_one (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3, cross_apply]

@[simp] theorem cross3_apply_two (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3, cross_apply]

private theorem inner_eq_three (u v : Vec3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

private theorem norm_sq_eq_three (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

theorem norm_cross3_sq (u v : Vec3) : ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_eq_three, norm_sq_eq_three, norm_sq_eq_three, inner_eq_three]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

theorem cross3_linComb (a₁ b₁ a₂ b₂ : ℝ) (D B : Vec3) :
    cross3 (a₁ • D + b₁ • B) (a₂ • D + b₂ • B) = (a₁ * b₂ - b₁ * a₂) • cross3 D B := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Spatial divergence $\nabla \cdot \mathbf{F}$ on `Vec3`. -/
noncomputable def spatialDiv (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

theorem spatialDiv_def : spatialDiv =
    fun F x ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := (rfl)

@[simp] theorem spatialDiv_apply (F : Vec3 → Vec3) (x : Vec3) :
    spatialDiv F x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := (rfl)

/-- Spatial curl $\nabla \times \mathbf{F}$ on `Vec3`. -/
noncomputable def spatialCurl (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  let d i j := fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j 1)
  WithLp.toLp 2 ![d 2 1 - d 1 2, d 0 2 - d 2 0, d 1 0 - d 0 1]

theorem spatialCurl_def : spatialCurl = fun F x ↦ WithLp.toLp 2
    ![fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
        fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1),
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
        fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1),
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1)] := (rfl)

@[simp] theorem spatialCurl_apply_zero (F : Vec3 → Vec3) (x : Vec3) :
    spatialCurl F x 0 = fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1) := by simp [spatialCurl]

@[simp] theorem spatialCurl_apply_one (F : Vec3 → Vec3) (x : Vec3) :
    spatialCurl F x 1 = fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
      fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1) := by simp [spatialCurl]

@[simp] theorem spatialCurl_apply_two (F : Vec3 → Vec3) (x : Vec3) :
    spatialCurl F x 2 = fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1) := by simp [spatialCurl]

/-- Constitutive electric field $\mathbf{E} = \partial \mathcal{H} / \partial \mathbf{D}$ via
Riesz representation. -/
noncomputable def constitutiveE (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) : Vec3 :=
  (toDual ℝ Vec3).symm (fderiv ℝ (fun D' ↦ ℋ D' B) D)

theorem constitutiveE_def : constitutiveE =
    fun ℋ D B ↦ (toDual ℝ Vec3).symm (fderiv ℝ (fun D' ↦ ℋ D' B) D) := (rfl)

@[simp] theorem inner_constitutiveE (ℋ : Vec3 → Vec3 → ℝ) (D B v : Vec3) :
    ⟪constitutiveE ℋ D B, v⟫ = fderiv ℝ (fun D' ↦ ℋ D' B) D v := toDual_symm_apply

/-- Constitutive magnetic intensity $\mathbf{H} = \partial \mathcal{H} / \partial \mathbf{B}$ via
Riesz representation. -/
noncomputable def constitutiveH (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) : Vec3 :=
  (toDual ℝ Vec3).symm (fderiv ℝ (fun B' ↦ ℋ D B') B)

theorem constitutiveH_def : constitutiveH =
    fun ℋ D B ↦ (toDual ℝ Vec3).symm (fderiv ℝ (fun B' ↦ ℋ D B') B) := (rfl)

@[simp] theorem inner_constitutiveH (ℋ : Vec3 → Vec3 → ℝ) (D B v : Vec3) :
    ⟪constitutiveH ℋ D B, v⟫ = fderiv ℝ (fun B' ↦ ℋ D B') B v := toDual_symm_apply

theorem hasFDerivAt_uncurry_constitutive {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3}
    (hℋ : DifferentiableAt ℝ (Function.uncurry ℋ) (D, B)) : HasFDerivAt (Function.uncurry ℋ)
      ((toDual ℝ Vec3 (constitutiveE ℋ D B)).comp (fst ℝ _ _) +
        (toDual ℝ Vec3 (constitutiveH ℋ D B)).comp (snd ℝ _ _)) (D, B) := by
  have hf := hℋ.hasFDerivAt
  refine hf.congr_fderiv ?_
  ext w
  · have h1 := DFunLike.congr_fun (hf.comp D (hasFDerivAt_prodMk_left (𝕜 := ℝ) D B)).fderiv w
    simp only [comp_apply, add_apply, coe_fst', coe_snd', inl_apply, map_zero, add_zero,
      toDual_apply_apply, inner_constitutiveE]
    exact h1.symm
  · have h2 := DFunLike.congr_fun (hf.comp B (hasFDerivAt_prodMk_right (𝕜 := ℝ) D B)).fderiv w
    simp only [comp_apply, add_apply, coe_fst', coe_snd', inr_apply, map_zero, zero_add,
      toDual_apply_apply, inner_constitutiveH]
    exact h2.symm

/-- Sourceless nonlinear Maxwell PDEs for $(\mathbf{D}, \mathbf{B})$ with Hamiltonian
$\mathcal{H}$. -/
def SatisfiesSourcelessMaxwell (ℋ : Vec3 → Vec3 → ℝ) (D B : ℝ → Vec3 → Vec3) : Prop :=
  ∀ t x, deriv (fun s ↦ B s x) t = -spatialCurl (fun y ↦ constitutiveE ℋ (D t y) (B t y)) x ∧
    spatialDiv (B t) x = 0 ∧
    deriv (fun s ↦ D s x) t = spatialCurl (fun y ↦ constitutiveH ℋ (D t y) (B t y)) x ∧
    spatialDiv (D t) x = 0

theorem satisfiesSourcelessMaxwell_iff (ℋ : Vec3 → Vec3 → ℝ) (D B : ℝ → Vec3 → Vec3) :
    SatisfiesSourcelessMaxwell ℋ D B ↔ ∀ t x,
      deriv (fun s ↦ B s x) t = -spatialCurl (fun y ↦ constitutiveE ℋ (D t y) (B t y)) x ∧
      spatialDiv (B t) x = 0 ∧
      deriv (fun s ↦ D s x) t = spatialCurl (fun y ↦ constitutiveH ℋ (D t y) (B t y)) x ∧
      spatialDiv (D t) x = 0 := Iff.rfl

/-- Electromagnetic momentum density $\mathcal{P} = \mathbf{D} \times \mathbf{B}$. -/
noncomputable def emMomentumDensity (D B : Vec3) : Vec3 := cross3 D B

theorem emMomentumDensity_def : emMomentumDensity = cross3 := (rfl)

@[simp] theorem emMomentumDensity_apply (D B : Vec3) : emMomentumDensity D B = cross3 D B := (rfl)

/-- Spatial $3 \times 3$ electromagnetic stress tensor with $-D^i E_j - H^i B_j$. -/
noncomputable def emStressTensor (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ (if i = j then ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - ℋ D B else 0) -
    (D i * constitutiveE ℋ D B j + constitutiveH ℋ D B i * B j)

theorem emStressTensor_def : emStressTensor = fun ℋ D B i j ↦
    (if i = j then ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - ℋ D B else 0) -
      (D i * constitutiveE ℋ D B j + constitutiveH ℋ D B i * B j) := (rfl)

@[simp] theorem emStressTensor_apply (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) (i j : Fin 3) :
    emStressTensor ℋ D B i j =
      (if i = j then ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - ℋ D B else 0) -
        (D i * constitutiveE ℋ D B j + constitutiveH ℋ D B i * B j) := (rfl)

/-- Canonical $3 \times 3$ electromagnetic stress tensor with $-D^i E_j - B^i H_j$. -/
noncomputable def canonicalEmStressTensor
    (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ (if i = j then ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - ℋ D B else 0) -
    (D i * constitutiveE ℋ D B j + B i * constitutiveH ℋ D B j)

theorem canonicalEmStressTensor_def : canonicalEmStressTensor = fun ℋ D B i j ↦
    (if i = j then ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - ℋ D B else 0) -
      (D i * constitutiveE ℋ D B j + B i * constitutiveH ℋ D B j) := (rfl)

@[simp] theorem canonicalEmStressTensor_apply (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) (i j : Fin 3) :
    canonicalEmStressTensor ℋ D B i j =
      (if i = j then ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - ℋ D B else 0) -
        (D i * constitutiveE ℋ D B j + B i * constitutiveH ℋ D B j) := (rfl)

private theorem spatialDiv_cross3 {E H : Vec3 → Vec3} {x : Vec3}
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x) :
    spatialDiv (fun y ↦ cross3 (E y) (H y)) x =
      ⟪H x, spatialCurl E x⟫ - ⟪E x, spatialCurl H x⟫ := by
  have cE := differentiableAt_euclidean.mp hE
  have cH := differentiableAt_euclidean.mp hH
  have hsub (i j : Fin 3) (v : Vec3) : fderiv ℝ (fun y ↦ E y i * H y j - E y j * H y i) x v =
      (fderiv ℝ (fun y ↦ E y i) x v * H x j + E x i * fderiv ℝ (fun y ↦ H y j) x v) -
      (fderiv ℝ (fun y ↦ E y j) x v * H x i + E x j * fderiv ℝ (fun y ↦ H y i) x v) := by
    have hs := DFunLike.congr_fun (((cE i).hasFDerivAt.mul (cH j).hasFDerivAt).sub
      ((cE j).hasFDerivAt.mul (cH i).hasFDerivAt)).fderiv v
    change fderiv ℝ (fun y ↦ E y i * H y j - E y j * H y i) x v = _ at hs
    rw [hs]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [spatialDiv_apply, Fin.sum_univ_three, inner_eq_three, inner_eq_three]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two, hsub,
    spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two]
  ring

private theorem differentiable_constitutive {ℋ : Vec3 → Vec3 → ℝ}
    (hℋ : ContDiff ℝ 2 (Function.uncurry ℋ)) :
    Differentiable ℝ (Function.uncurry (constitutiveE ℋ)) ∧
      Differentiable ℝ (Function.uncurry (constitutiveH ℋ)) := by
  let LE : ((Vec3 × Vec3) →L[ℝ] ℝ) →L[ℝ] Vec3 :=
    (toDual ℝ Vec3).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ Vec3 (Vec3 × Vec3) ℝ).flip (inl ℝ Vec3 Vec3))
  let LH : ((Vec3 × Vec3) →L[ℝ] ℝ) →L[ℝ] Vec3 :=
    (toDual ℝ Vec3).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ Vec3 (Vec3 × Vec3) ℝ).flip (inr ℝ Vec3 Vec3))
  have hd : Differentiable ℝ (fderiv ℝ (Function.uncurry ℋ)) :=
    (hℋ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hE : Function.uncurry (constitutiveE ℋ) = LE ∘ fderiv ℝ (Function.uncurry ℋ) := by
    funext ⟨D, B⟩
    have h1 := (((hℋ.differentiable two_ne_zero).differentiableAt).hasFDerivAt.comp D
      (hasFDerivAt_prodMk_left D B)).fderiv
    change (toDual ℝ Vec3).symm (fderiv ℝ (fun D' ↦ ℋ D' B) D) =
      (toDual ℝ Vec3).symm ((fderiv ℝ (Function.uncurry ℋ) (D, B)).comp (inl ℝ Vec3 Vec3))
    rw [show (fun D' ↦ ℋ D' B) = Function.uncurry ℋ ∘ fun e ↦ (e, B) from rfl, h1]
  have hH : Function.uncurry (constitutiveH ℋ) = LH ∘ fderiv ℝ (Function.uncurry ℋ) := by
    funext ⟨D, B⟩
    have h1 := (((hℋ.differentiable two_ne_zero).differentiableAt).hasFDerivAt.comp B
      (hasFDerivAt_prodMk_right D B)).fderiv
    change (toDual ℝ Vec3).symm (fderiv ℝ (fun B' ↦ ℋ D B') B) =
      (toDual ℝ Vec3).symm ((fderiv ℝ (Function.uncurry ℋ) (D, B)).comp (inr ℝ Vec3 Vec3))
    rw [show (fun B' ↦ ℋ D B') = Function.uncurry ℋ ∘ fun f ↦ (D, f) from rfl, h1]
  exact ⟨hE ▸ LE.differentiable.comp hd, hH ▸ LH.differentiable.comp hd⟩

/-- Energy continuity law $\dot{\mathcal{H}} = -\nabla \cdot (\mathbf{E} \times \mathbf{H})$
for smooth solutions of sourceless nonlinear Maxwell electrodynamics. -/
theorem energy_continuity {ℋ : Vec3 → Vec3 → ℝ} {D B : ℝ → Vec3 → Vec3}
    (hMax : SatisfiesSourcelessMaxwell ℋ D B) (hℋ : ContDiff ℝ 2 (Function.uncurry ℋ))
    (hD_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ D s x) t)
    (hB_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ B s x) t)
    (hD_x : ∀ t x, DifferentiableAt ℝ (D t) x) (hB_x : ∀ t x, DifferentiableAt ℝ (B t) x)
    (t : ℝ) (x : Vec3) : deriv (fun s ↦ ℋ (D s x) (B s x)) t = -spatialDiv (fun y ↦
      cross3 (constitutiveE ℋ (D t y) (B t y)) (constitutiveH ℋ (D t y) (B t y))) x := by
  have hdℋ := (hℋ.differentiable two_ne_zero).differentiableAt (x := (D t x, B t x))
  have hcomp := (hasFDerivAt_uncurry_constitutive hdℋ).comp_hasDerivAt t
    ((hD_t t x).hasDerivAt.prodMk (hB_t t x).hasDerivAt)
  obtain ⟨dE, dH⟩ := differentiable_constitutive hℋ
  have hEx : DifferentiableAt ℝ (fun y ↦ constitutiveE ℋ (D t y) (B t y)) x :=
    dE.differentiableAt.comp x ((hD_x t x).prodMk (hB_x t x))
  have hHx : DifferentiableAt ℝ (fun y ↦ constitutiveH ℋ (D t y) (B t y)) x :=
    dH.differentiableAt.comp x ((hD_x t x).prodMk (hB_x t x))
  obtain ⟨hBt_eq, _, hDt_eq, _⟩ := hMax t x
  have hd := hcomp.deriv
  change deriv (fun s ↦ ℋ (D s x) (B s x)) t = _ at hd
  simp only [add_apply, comp_apply, coe_fst', coe_snd', toDual_apply_apply] at hd
  rw [hd, spatialDiv_cross3 hEx hHx, hDt_eq, hBt_eq, inner_neg_right]
  ring

private theorem fderiv_legendre_energy {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3 → Vec3} {x : Vec3}
    (hD : DifferentiableAt ℝ D x) (hB : DifferentiableAt ℝ B x)
    (hℋ : ContDiff ℝ 2 (Function.uncurry ℋ)) :
    let E : Vec3 → Vec3 := fun y ↦ constitutiveE ℋ (D y) (B y)
    let H : Vec3 → Vec3 := fun y ↦ constitutiveH ℋ (D y) (B y)
    DifferentiableAt ℝ (fun y ↦ ⟪D y, E y⟫ + ⟪H y, B y⟫ - ℋ (D y) (B y)) x ∧
      ∀ v, fderiv ℝ (fun y ↦ ⟪D y, E y⟫ + ⟪H y, B y⟫ - ℋ (D y) (B y)) x v =
        ⟪D x, fderiv ℝ E x v⟫ + ⟪fderiv ℝ H x v, B x⟫ := by
  intro E H
  obtain ⟨dE, dH⟩ := differentiable_constitutive hℋ
  have hEx : DifferentiableAt ℝ E x := dE.differentiableAt.comp x (hD.prodMk hB)
  have hHx : DifferentiableAt ℝ H x := dH.differentiableAt.comp x (hD.prodMk hB)
  have hdℋ := (hℋ.differentiable two_ne_zero).differentiableAt (x := (D x, B x))
  have hc : DifferentiableAt ℝ (fun y ↦ ℋ (D y) (B y)) x :=
    (hdℋ.comp x (hD.prodMk hB) : DifferentiableAt ℝ (Function.uncurry ℋ ∘ fun y ↦ (D y, B y)) x)
  refine ⟨((hD.inner ℝ hEx).add (hHx.inner ℝ hB)).sub hc, fun v ↦ ?_⟩
  have happ := DFunLike.congr_fun (((hD.hasFDerivAt.inner ℝ hEx.hasFDerivAt).add
    (hHx.hasFDerivAt.inner ℝ hB.hasFDerivAt)).sub ((hasFDerivAt_uncurry_constitutive hdℋ).comp x
      (hD.hasFDerivAt.prodMk hB.hasFDerivAt))).fderiv v
  change fderiv ℝ (fun y ↦ ⟪D y, E y⟫ + ⟪H y, B y⟫ - ℋ (D y) (B y)) x v = _ at happ
  simp only [sub_apply, add_apply, comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    coe_fst', coe_snd', toDual_apply_apply] at happ
  linarith [real_inner_comm (fderiv ℝ D x v) (E x), real_inner_comm (H x) (fderiv ℝ B x v)]

private theorem fderiv_vec3_proj {G : Vec3 → Vec3} {x : Vec3} (hG : DifferentiableAt ℝ G x)
    (v : Vec3) (k : Fin 3) : fderiv ℝ G x v k = fderiv ℝ (fun y ↦ G y k) x v := by
  have hp := DFunLike.congr_fun
    ((PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp x hG.hasFDerivAt).fderiv v
  change (fderiv ℝ G x v).ofLp k = fderiv ℝ (fun y ↦ (G y).ofLp k) x v
  exact hp.symm

private theorem canonicalStress_fderiv_entry {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3 → Vec3} {x : Vec3}
    (hD : DifferentiableAt ℝ D x) (hB : DifferentiableAt ℝ B x)
    (hℋ : ContDiff ℝ 2 (Function.uncurry ℋ)) (i j : Fin 3) :
    fderiv ℝ (fun y ↦ canonicalEmStressTensor ℋ (D y) (B y) j i) x (EuclideanSpace.single j 1) =
      (if j = i then ∑ k : Fin 3, (D x k * fderiv ℝ (fun y ↦ constitutiveE ℋ (D y) (B y) k) x
            (EuclideanSpace.single i 1) + fderiv ℝ (fun y ↦ constitutiveH ℋ (D y) (B y) k) x
            (EuclideanSpace.single i 1) * B x k) else 0) -
        ((fderiv ℝ (fun y ↦ D y j) x (EuclideanSpace.single j 1) * constitutiveE ℋ (D x) (B x) i +
            D x j * fderiv ℝ (fun y ↦ constitutiveE ℋ (D y) (B y) i) x
              (EuclideanSpace.single j 1)) +
          (fderiv ℝ (fun y ↦ B y j) x (EuclideanSpace.single j 1) * constitutiveH ℋ (D x) (B x) i +
            B x j * fderiv ℝ (fun y ↦ constitutiveH ℋ (D y) (B y) i) x
              (EuclideanSpace.single j 1))) := by
  let E : Vec3 → Vec3 := fun y ↦ constitutiveE ℋ (D y) (B y)
  let H : Vec3 → Vec3 := fun y ↦ constitutiveH ℋ (D y) (B y)
  obtain ⟨dE, dH⟩ := differentiable_constitutive hℋ
  have hEx : DifferentiableAt ℝ E x := dE.differentiableAt.comp x (hD.prodMk hB)
  have hHx : DifferentiableAt ℝ H x := dH.differentiableAt.comp x (hD.prodMk hB)
  have hcD := differentiableAt_euclidean.mp hD
  have hcB := differentiableAt_euclidean.mp hB
  have hcE := differentiableAt_euclidean.mp hEx
  have hcH := differentiableAt_euclidean.mp hHx
  obtain ⟨hd1, hleg⟩ := fderiv_legendre_energy hD hB hℋ
  have hd2 := ((hcD j).hasFDerivAt.mul (hcE i).hasFDerivAt).add
    ((hcB j).hasFDerivAt.mul (hcH i).hasFDerivAt)
  by_cases hji : j = i
  · subst hji
    simp only [canonicalEmStressTensor_apply, ↓reduceIte]
    have hs := DFunLike.congr_fun (hd1.hasFDerivAt.sub hd2).fderiv (EuclideanSpace.single j 1)
    change fderiv ℝ (fun y ↦ ⟪D y, E y⟫ + ⟪H y, B y⟫ - ℋ (D y) (B y) -
      (D y j * E y j + B y j * H y j)) x _ = _ at hs
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at hs
    rw [hs, hleg, inner_eq_three, inner_eq_three, Fin.sum_univ_three]
    rw [fderiv_vec3_proj hEx, fderiv_vec3_proj hEx, fderiv_vec3_proj hEx,
      fderiv_vec3_proj hHx, fderiv_vec3_proj hHx, fderiv_vec3_proj hHx]
    dsimp only [E, H]
    ring
  · simp only [canonicalEmStressTensor_apply, hji, ↓reduceIte, zero_sub]
    have hn := DFunLike.congr_fun hd2.neg.fderiv (EuclideanSpace.single j 1)
    change fderiv ℝ (fun y ↦ -(D y j * E y i + B y j * H y i)) x _ = _ at hn
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul] at hn
    rw [hn]
    ring

/-- Repaired momentum continuity law $\dot{\mathcal{P}}_i = -\partial_j (T^{\mathrm{can}})^j_{\ i}$
for solutions of sourceless nonlinear Maxwell electrodynamics. -/
theorem momentum_continuity_canonical {ℋ : Vec3 → Vec3 → ℝ} {D B : ℝ → Vec3 → Vec3}
    (hMax : SatisfiesSourcelessMaxwell ℋ D B) (hℋ : ContDiff ℝ 2 (Function.uncurry ℋ))
    (hD_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ D s x) t)
    (hB_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ B s x) t)
    (hD_x : ∀ t x, DifferentiableAt ℝ (D t) x) (hB_x : ∀ t x, DifferentiableAt ℝ (B t) x)
    (t : ℝ) (x : Vec3) (i : Fin 3) : deriv (fun s ↦ emMomentumDensity (D s x) (B s x) i) t =
      -∑ j : Fin 3, fderiv ℝ (fun y ↦ canonicalEmStressTensor ℋ (D t y) (B t y) j i) x
        (EuclideanSpace.single j 1) := by
  let E : Vec3 → Vec3 := fun y ↦ constitutiveE ℋ (D t y) (B t y)
  let H : Vec3 → Vec3 := fun y ↦ constitutiveH ℋ (D t y) (B t y)
  obtain ⟨hBt_eq, hdivB, hDt_eq, hdivD⟩ := hMax t x
  rw [spatialDiv_apply, Fin.sum_univ_three] at hdivB hdivD
  have hterm : ∀ j, fderiv ℝ (fun y ↦ canonicalEmStressTensor ℋ (D t y) (B t y) j i) x
        (EuclideanSpace.single j 1) =
      (if j = i then ∑ k : Fin 3, (D t x k * fderiv ℝ (fun y ↦ constitutiveE ℋ (D t y) (B t y) k)
          x (EuclideanSpace.single i 1) + fderiv ℝ (fun y ↦ constitutiveH ℋ (D t y) (B t y) k) x
          (EuclideanSpace.single i 1) * B t x k) else 0) -
        ((fderiv ℝ (fun y ↦ D t y j) x (EuclideanSpace.single j 1) *
            constitutiveE ℋ (D t x) (B t x) i + D t x j *
            fderiv ℝ (fun y ↦ constitutiveE ℋ (D t y) (B t y) i) x (EuclideanSpace.single j 1)) +
          (fderiv ℝ (fun y ↦ B t y j) x (EuclideanSpace.single j 1) *
            constitutiveH ℋ (D t x) (B t x) i + B t x j *
            fderiv ℝ (fun y ↦ constitutiveH ℋ (D t y) (B t y) i) x
              (EuclideanSpace.single j 1))) :=
    fun j ↦ canonicalStress_fderiv_entry (hD_x t x) (hB_x t x) hℋ i j
  simp_rw [hterm, Fin.sum_univ_three]
  have hcomp (a b : Fin 3) : deriv (fun s ↦ D s x a * B s x b - D s x b * B s x a) t =
      (deriv (fun s ↦ D s x) t a * B t x b + D t x a * deriv (fun s ↦ B s x) t b) -
        (deriv (fun s ↦ D s x) t b * B t x a + D t x b * deriv (fun s ↦ B s x) t a) :=
    let hd (F : ℝ → Vec3 → Vec3) (hF : DifferentiableAt ℝ (fun s ↦ F s x) t) (k) :=
      (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt t hF.hasDerivAt
    (((hd D (hD_t t x) a).mul (hd B (hB_t t x) b)).sub
      ((hd D (hD_t t x) b).mul (hd B (hB_t t x) a))).deriv
  fin_cases i
  · simp only [emMomentumDensity_apply, cross3_apply_zero, ↓reduceIte, Fin.isValue, Fin.zero_eta,
      Fin.reduceEq, hcomp 1 2, hDt_eq, hBt_eq, PiLp.neg_apply, spatialCurl_apply_one,
      spatialCurl_apply_two]
    linear_combination -E x 0 * hdivD - H x 0 * hdivB
  · simp only [emMomentumDensity_apply, cross3_apply_one, ↓reduceIte, Fin.isValue, Fin.mk_one,
      Fin.reduceEq, hcomp 2 0, hDt_eq, hBt_eq, PiLp.neg_apply, spatialCurl_apply_zero,
      spatialCurl_apply_two]
    linear_combination -E x 1 * hdivD - H x 1 * hdivB
  · simp only [emMomentumDensity_apply, cross3_apply_two, ↓reduceIte, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, hcomp 0 1, hDt_eq, hBt_eq, PiLp.neg_apply, spatialCurl_apply_zero,
      spatialCurl_apply_one]
    linear_combination -E x 2 * hdivD - H x 2 * hdivB

private theorem mat3_skew_iff_vec3_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3)
    (h0 : M 1 2 = v 0) (h1 : M 2 0 = v 1) (h2 : M 0 1 = v 2)
    (hd : ∀ i, M i i = 0) (ha : ∀ i j, M i j = -M j i) : M = 0 ↔ v = 0 := by
  refine ⟨fun hM ↦ by ext k; fin_cases k <;> simp [← h0, ← h1, ← h2, hM], fun hv ↦ ?_⟩
  have e0 : v 0 = 0 := by simp [hv]
  have e1 : v 1 = 0 := by simp [hv]
  have e2 : v 2 = 0 := by simp [hv]
  have m12 : M 1 2 = 0 := h0.trans e0
  have m20 : M 2 0 = 0 := h1.trans e1
  have m01 : M 0 1 = 0 := h2.trans e2
  have m21 : M 2 1 = 0 := by rw [ha 2 1, m12, neg_zero]
  have m02 : M 0 2 = 0 := by rw [ha 0 2, m20, neg_zero]
  have m10 : M 1 0 = 0 := by rw [ha 1 0, m01, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd, m01, m02, m10, m12, m20, m21]

/-- `emStressTensor` coincides with `canonicalEmStressTensor` iff
$\mathbf{B} \times \mathbf{H} = 0$. -/
theorem emStressTensor_eq_canonical_iff (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    emStressTensor ℋ D B = canonicalEmStressTensor ℋ D B ↔ cross3 B (constitutiveH ℋ D B) = 0 := by
  rw [← sub_eq_zero]
  exact mat3_skew_iff_vec3_zero _ _ (by simp; ring) (by simp; ring)
    (by simp; ring) (fun i ↦ by simp; ring) (fun i j ↦ by simp; ring)

/-- Momentum continuity holds for `emStressTensor` whenever $\mathbf{B} \times \mathbf{H} = 0$. -/
theorem momentum_continuity_of_cross3_eq_zero {ℋ : Vec3 → Vec3 → ℝ} {D B : ℝ → Vec3 → Vec3}
    (hMax : SatisfiesSourcelessMaxwell ℋ D B) (hℋ : ContDiff ℝ 2 (Function.uncurry ℋ))
    (hD_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ D s x) t)
    (hB_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ B s x) t)
    (hD_x : ∀ t x, DifferentiableAt ℝ (D t) x) (hB_x : ∀ t x, DifferentiableAt ℝ (B t) x)
    {t : ℝ} (hBH : ∀ y, cross3 (B t y) (constitutiveH ℋ (D t y) (B t y)) = 0)
    (x : Vec3) (i : Fin 3) : deriv (fun s ↦ emMomentumDensity (D s x) (B s x) i) t = -∑ j : Fin 3,
      fderiv ℝ (fun y ↦ emStressTensor ℋ (D t y) (B t y) j i) x (EuclideanSpace.single j 1) := by
  simp_rw [fun y ↦ (emStressTensor_eq_canonical_iff ℋ (D t y) (B t y)).mpr (hBH y)]
  exact momentum_continuity_canonical hMax hℋ hD_t hB_t hD_x hB_x t x i

/-- `canonicalEmStressTensor` is symmetric iff
$\mathbf{B}\times\mathbf{H} + \mathbf{D}\times\mathbf{E} = 0$. -/
theorem canonicalEmStressTensor_isSymm_iff (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    (canonicalEmStressTensor ℋ D B).IsSymm ↔
      cross3 B (constitutiveH ℋ D B) + cross3 D (constitutiveE ℋ D B) = 0 := by
  rw [Matrix.IsSymm, ← sub_eq_zero]
  exact mat3_skew_iff_vec3_zero _ _ (by simp; ring)
    (by simp; ring) (by simp; ring) (fun i ↦ by simp) (fun i j ↦ by simp [eq_comm])

/-- `emStressTensor` is symmetric iff $\mathbf{B}\times\mathbf{H} = \mathbf{D}\times\mathbf{E}$. -/
theorem emStressTensor_isSymm_iff (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    (emStressTensor ℋ D B).IsSymm ↔
      cross3 B (constitutiveH ℋ D B) = cross3 D (constitutiveE ℋ D B) := by
  rw [Matrix.IsSymm, ← sub_eq_zero, eq_comm (a := cross3 B _), ← sub_eq_zero (a := cross3 D _)]
  exact mat3_skew_iff_vec3_zero _ _ (by simp; ring) (by simp; ring) (by simp; ring)
    (fun i ↦ by simp) (fun i j ↦ by simp [eq_comm])

theorem emStressTensor_trace_eq_canonical (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    Matrix.trace (emStressTensor ℋ D B) = Matrix.trace (canonicalEmStressTensor ℋ D B) := by
  rw [Matrix.trace_fin_three, Matrix.trace_fin_three]
  simp
  ring

/-- Trace identity $T^i_{\ i} - \mathcal{H} =
2(\mathbf{D}\cdot\mathbf{E} + \mathbf{H}\cdot\mathbf{B} - 2\mathcal{H})$. -/
theorem emStressTensor_trace_sub_hamiltonian (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    Matrix.trace (emStressTensor ℋ D B) - ℋ D B =
      2 * (⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ - 2 * ℋ D B) := by
  simp only [Matrix.trace_fin_three, emStressTensor_apply, ↓reduceIte, inner_eq_three]
  ring

theorem emStressTensor_trace_eq_iff_conformal (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    Matrix.trace (emStressTensor ℋ D B) - ℋ D B = 0 ↔
      ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ = 2 * ℋ D B := by
  rw [emStressTensor_trace_sub_hamiltonian]
  constructor <;> intro h <;> linarith

/-- Euler's degree-$2$ homogeneous function relation for $\mathcal{H}(\mathbf{D}, \mathbf{B})$. -/
theorem conformal_condition_of_homogeneous_deg2 {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3}
    (hℋ : DifferentiableAt ℝ (Function.uncurry ℋ) (D, B))
    (hhom : ∀ c : ℝ, 0 < c → ℋ (c • D) (c • B) = c ^ 2 * ℋ D B) :
    ⟪D, constitutiveE ℋ D B⟫ + ⟪constitutiveH ℋ D B, B⟫ = 2 * ℋ D B := by
  have hpair : HasDerivAt (fun c : ℝ ↦ (c • D, c • B)) (D, B) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const D).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const B)
  have hf1 : HasFDerivAt (Function.uncurry ℋ) ((toDual ℝ Vec3 (constitutiveE ℋ D B)).comp
      (fst ℝ _ _) + (toDual ℝ Vec3 (constitutiveH ℋ D B)).comp (snd ℝ _ _))
      ((1 : ℝ) • D, (1 : ℝ) • B) := by
    simpa only [one_smul] using hasFDerivAt_uncurry_constitutive hℋ
  have hc := hf1.comp_hasDerivAt (1 : ℝ) hpair
  change HasDerivAt (fun c : ℝ ↦ ℋ (c • D) (c • B)) _ 1 at hc
  have hev : (fun c : ℝ ↦ ℋ (c • D) (c • B)) =ᶠ[nhds 1] fun c : ℝ ↦ c ^ 2 * ℋ D B :=
    Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun c hc ↦ hhom c hc
  have hu := (hc.congr_of_eventuallyEq hev.symm).unique
    (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (ℋ D B))
  simp only [add_apply, comp_apply, coe_fst', coe_snd', toDual_apply_apply] at hu
  linarith [real_inner_comm D (constitutiveE ℋ D B)]

/-- Invariance of $\mathcal{H}(\mathbf{D}, \mathbf{B})$ under proper $SO(3)$ rotations. -/
def IsRotationInvariantH (ℋ : Vec3 → Vec3 → ℝ) : Prop := ∀ (Q : Vec3 ≃ₗᵢ[ℝ] Vec3),
  (∀ u v, Q (cross3 u v) = cross3 (Q u) (Q v)) → ∀ D B, ℋ (Q D) (Q B) = ℋ D B

theorem isRotationInvariantH_iff (ℋ : Vec3 → Vec3 → ℝ) : IsRotationInvariantH ℋ ↔
    ∀ (Q : Vec3 ≃ₗᵢ[ℝ] Vec3), (∀ u v, Q (cross3 u v) = cross3 (Q u) (Q v)) →
      ∀ D B, ℋ (Q D) (Q B) = ℋ D B := Iff.rfl

private noncomputable def rotXY (θ : ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun v := WithLp.toLp 2
    ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  invFun v := WithLp.toLp 2
    ![Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1, Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1, v 2]
  left_inv u := by
    ext i
    fin_cases i <;> simp
    · linear_combination u 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination u 1 * Real.cos_sq_add_sin_sq θ
  right_inv u := by
    ext i
    fin_cases i <;> simp
    · linear_combination u 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination u 1 * Real.cos_sq_add_sin_sq θ
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_three, norm_sq_eq_three]
    simp
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem rotXY_apply (θ : ℝ) (v : Vec3) :
    rotXY θ v = WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
      Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := (rfl)

private noncomputable def cycVec3 : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun v := WithLp.toLp 2 ![v 1, v 2, v 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := WithLp.toLp 2 ![v 2, v 0, v 1]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_three, norm_sq_eq_three]
    simp
    ring

private theorem cyc_a (v : Vec3) : cycVec3 v = WithLp.toLp 2 ![v 1, v 2, v 0] := rfl
private theorem cyc_s (v : Vec3) : cycVec3.symm v = WithLp.toLp 2 ![v 2, v 0, v 1] := rfl

private theorem rotXY_cross3 (θ : ℝ) (u v : Vec3) :
    rotXY θ (cross3 u v) = cross3 (rotXY θ u) (rotXY θ v) := by
  ext i
  fin_cases i
  · simp [rotXY_apply]; ring
  · simp [rotXY_apply]; ring
  · simp [rotXY_apply]
    linear_combination (u 1 * v 0 - u 0 * v 1) * Real.cos_sq_add_sin_sq θ

private theorem hasDerivAt_rotXY (v : Vec3) :
    HasDerivAt (fun θ ↦ rotXY θ v) (WithLp.toLp 2 ![-v 1, v 0, 0]) 0 := by
  have heq : (fun θ ↦ rotXY θ v) = fun θ ↦
      (Real.cos θ * v 0 - Real.sin θ * v 1) • EuclideanSpace.single 0 1 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := funext fun θ ↦ by
    ext i; fin_cases i <;> simp [rotXY_apply]
  rw [heq]
  have h0 := (((Real.hasDerivAt_cos 0).mul_const (v 0)).sub
    ((Real.hasDerivAt_sin 0).mul_const (v 1))).congr_deriv (by simp : _ = -v 1)
  have h1 := (((Real.hasDerivAt_sin 0).mul_const (v 0)).add
    ((Real.hasDerivAt_cos 0).mul_const (v 1))).congr_deriv (by simp : _ = v 0)
  convert ((h0.smul_const (EuclideanSpace.single 0 1)).add (h1.smul_const
    (EuclideanSpace.single 1 1))).add (hasDerivAt_const 0
    (v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) using 1
  ext i
  fin_cases i <;> simp

/-- Proper $SO(3)$ rotational invariance implies
$\mathbf{B}\times\mathbf{H} + \mathbf{D}\times\mathbf{E} = 0$. -/
theorem cross3_add_eq_zero_of_isRotationInvariantH {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3}
    (hrot : IsRotationInvariantH ℋ) (hℋ : DifferentiableAt ℝ (Function.uncurry ℋ) (D, B)) :
    cross3 B (constitutiveH ℋ D B) + cross3 D (constitutiveE ℋ D B) = 0 := by
  have hconj (P : Vec3 ≃ₗᵢ[ℝ] Vec3) (hP : ∀ u v, P (cross3 u v) = cross3 (P u) (P v)) :
      ⟪constitutiveE ℋ D B, P.symm (WithLp.toLp 2 ![-(P D) 1, (P D) 0, 0])⟫ +
        ⟪constitutiveH ℋ D B, P.symm (WithLp.toLp 2 ![-(P B) 1, (P B) 0, 0])⟫ = 0 := by
    let Q : ℝ → Vec3 ≃ₗᵢ[ℝ] Vec3 := fun θ ↦ P.trans ((rotXY θ).trans P.symm)
    have hQ0 : Q 0 = LinearIsometryEquiv.refl ℝ Vec3 := by
      ext v i
      have hv : rotXY 0 (P v) = P v := by ext j; fin_cases j <;> simp [rotXY_apply]
      simp [Q, hv]
    have hdQ (v) := P.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_rotXY (P v))
    have hc := (hasFDerivAt_uncurry_constitutive (D := Q 0 D) (B := Q 0 B)
      (by simpa [hQ0])).comp_hasDerivAt 0 ((hdQ D).prodMk (hdQ B))
    have hd0 : HasDerivAt (fun θ ↦ ℋ (Q θ D) (Q θ B)) 0 0 := (funext fun θ ↦ hrot (Q θ) (fun u v ↦
      by simp only [Q, LinearIsometryEquiv.trans_apply, hP, rotXY_cross3]
         exact P.injective (by simp [hP])) D B) ▸ hasDerivAt_const 0 (ℋ D B)
    rw [Function.uncurry_def, hQ0] at hc
    simpa using hc.unique hd0
  have h2 := hconj (LinearIsometryEquiv.refl ℝ Vec3) fun _ _ ↦ rfl
  have h0 := hconj cycVec3 fun u v ↦ by ext i; fin_cases i <;> simp [cyc_a]
  have h1 := hconj cycVec3.symm fun u v ↦ by ext i; fin_cases i <;> simp [cyc_s]
  change ⟪_, LinearIsometryEquiv.refl ℝ Vec3 _⟫ + ⟪_, LinearIsometryEquiv.refl ℝ Vec3 _⟫ = 0 at h2
  change ⟪_, cycVec3 _⟫ + ⟪_, cycVec3 _⟫ = 0 at h1
  rw [inner_eq_three, inner_eq_three] at h0 h1 h2
  simp [cyc_a, cyc_s] at h0 h1 h2
  ext k
  fin_cases k <;> simp <;> linarith

/-- Lorentz boost invariance condition $\mathbf{E}\times\mathbf{H} = \mathbf{D}\times\mathbf{B}$. -/
def SatisfiesLorentzCondition (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) : Prop :=
  cross3 (constitutiveE ℋ D B) (constitutiveH ℋ D B) = cross3 D B

@[simp] theorem satisfiesLorentzCondition_iff (ℋ : Vec3 → Vec3 → ℝ) (D B : Vec3) :
    SatisfiesLorentzCondition ℋ D B ↔
      cross3 (constitutiveE ℋ D B) (constitutiveH ℋ D B) = cross3 D B := Iff.rfl

/-- Invariance of $\mathcal{H}(\mathbf{D}, \mathbf{B})$ under $SO(2)$ electromagnetic duality
rotations. -/
def IsDualityInvariantH (ℋ : Vec3 → Vec3 → ℝ) : Prop := ∀ (θ : ℝ) (D B : Vec3),
  ℋ (Real.cos θ • D - Real.sin θ • B) (Real.sin θ • D + Real.cos θ • B) = ℋ D B

theorem isDualityInvariantH_iff (ℋ : Vec3 → Vec3 → ℝ) : IsDualityInvariantH ℋ ↔
    ∀ (θ : ℝ) (D B : Vec3),
      ℋ (Real.cos θ • D - Real.sin θ • B) (Real.sin θ • D + Real.cos θ • B) = ℋ D B := Iff.rfl

/-- Infinitesimal $SO(2)$ duality derivative vanishes at $\theta = 0$ iff
$\mathbf{E} \cdot \mathbf{B} = \mathbf{D} \cdot \mathbf{H}$. -/
theorem deriv_dualityRotate_eq_zero_iff {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3}
    (hℋ : DifferentiableAt ℝ (Function.uncurry ℋ) (D, B)) :
    deriv (fun θ ↦ ℋ (Real.cos θ • D - Real.sin θ • B) (Real.sin θ • D + Real.cos θ • B)) 0 = 0 ↔
      ⟪constitutiveE ℋ D B, B⟫ = ⟪D, constitutiveH ℋ D B⟫ := by
  have hd := ((hasFDerivAt_uncurry_constitutive (D := Real.cos 0 • D - Real.sin 0 • B)
    (B := Real.sin 0 • D + Real.cos 0 • B) (by simpa)).comp_hasDerivAt 0
    (((((Real.hasDerivAt_cos 0).smul_const D).sub
        ((Real.hasDerivAt_sin 0).smul_const B)).congr_deriv (by simp : _ = -B)).prodMk
      ((((Real.hasDerivAt_sin 0).smul_const D).add
        ((Real.hasDerivAt_cos 0).smul_const B)).congr_deriv (by simp : _ = D)))).deriv
  change deriv (fun θ ↦ ℋ (Real.cos θ • D - Real.sin θ • B)
    (Real.sin θ • D + Real.cos θ • B)) 0 = _ at hd
  simp only [add_apply, comp_apply, coe_fst', coe_snd', toDual_apply_apply, Real.cos_zero,
    one_smul, Real.sin_zero, zero_smul, sub_zero, zero_add, inner_neg_right] at hd
  rw [hd, real_inner_comm (constitutiveH ℋ D B) D]
  constructor <;> intro h <;> linarith

theorem duality_condition_of_isDualityInvariantH {ℋ : Vec3 → Vec3 → ℝ} {D B : Vec3}
    (hdual : IsDualityInvariantH ℋ) (hℋ : DifferentiableAt ℝ (Function.uncurry ℋ) (D, B)) :
    ⟪constitutiveE ℋ D B, B⟫ = ⟪D, constitutiveH ℋ D B⟫ := by
  rw [← deriv_dualityRotate_eq_zero_iff hℋ,
    show (fun θ ↦ ℋ (Real.cos θ • D - Real.sin θ • B) (Real.sin θ • D + Real.cos θ • B)) =
      fun _ ↦ ℋ D B from funext fun θ ↦ hdual θ D B, deriv_const]

end Papers.arxiv_2209_06296
