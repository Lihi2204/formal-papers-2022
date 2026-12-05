module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2209_04700.EuclideanPotentialsFrame

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Euclidean 2D Potentials at Zero Energy: Homothetic Vector Case

Formalization of Subsection 4.1 of Mitsopoulos and Tsamparlis (`arXiv:2209.04700v1`, Section 4
`sec.example1`, equations `eq.cons.pot3`--`eq.cons.pot11.3`), proved under standard Lean axioms.

## Main declarations
- `hvField`, `hvOneForm`, `symmCovDerivOneForm_hvOneForm`, `isHomotheticFieldWith_hvField`,
  `isConformalKillingTensor2With_hvOneForm`, `hvReducedLFI`, `qfiTypeTwo_hv_eq_hvReducedLFI`,
  `isTypeTwoQFICondition_hv_of_pde`, `isConstrainedQFI_hvReducedLFI`: homothetic vector
  `L_a = (x, y)`, PDE `eq.cons.pot4`, and reduced LFI `I₂ = x x' + y y' + c t` (`eq.cons.pot3`).
- `ermakovPotential`, `ermakovPotential_satisfies_pde`, `ermakovQFI`,
  `IsConservativeTrajectoryOn.ermakovQFI_eq`, `isConstrainedQFI_ermakovQFI`: general potential
  `V = F(y/x)/r² + c/2` (`eq.cons.pot5`) and Ermakov QFI `I₁` (`eq.cons.pot6`), conserved along
  both constrained and unconstrained trajectories.
- `lagrange_identity_2d`, `ermakov_hv_zeroEnergy_relation`,
  `hasDerivWithinAt_radiusSq_of_hvReducedLFI`, `radiusSq_eq_of_hvReducedLFI`,
  `ermakov_hv_compatibility_eq`, `polar_angular_momentum_sq_eq`,
  `polar_angular_velocity_eq_sqrt`: algebraic and polar orbit reductions
  (`eq.cons.pot7`--`eq.cons.pot10`).
- `newtonCotesPotential`, `newtonCotesRadius`, `newtonCotesAngle`, `newtonCotesAngleNeg`,
  `newtonCotesCurve`, `newtonCotes_polar_eulerLagrange`,
  `isConstrainedTrajectoryOn_newtonCotesCurve`, `newtonCotes_orbit_eq_exp`,
  `newtonCotes_orbit_neg_eq_exp`, `logarithmicSpiral_strictMono_of_pos`,
  `logarithmicSpiral_strictAnti_of_neg`, `nonvacuous_newtonCotes_logarithmicSpiral`:
  Newton--Cotes potential, logarithmic spiral orbits, and monotonicity
  (`eq.cons.pot11.1`--`eq.cons.pot11.3`).

## Source correspondence
`main.tex`, Section 4.1 (lines 353--420):
`eq.cons.pot3`--`eq.cons.pot11.3`.

## Formalization Notes
None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TopologicalSpace
open TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section HomotheticCase

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [heq]
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  refine (hf.mul hinv).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp; ring

/-! ### 1. Homothetic Vector `L_a = (x, y)`, Reduced LFI `eq.cons.pot3`, and PDE `eq.cons.pot4` -/

/-- The radial homothetic vector field `L^a = (x, y)` on `U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def hvField (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  eucVecField U Subtype.val p

theorem hvField_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    hvField U p = eucVecField U Subtype.val p := by rfl

/-- The radial homothetic 1-form `L_a = (x, y)` on `U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def hvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ] ℝ :=
  eucOneForm U Subtype.val p

theorem hvOneForm_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    hvOneForm U p = eucOneForm U Subtype.val p := by rfl

@[simp, grind =] theorem hvOneForm_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    hvOneForm U p v = p.1 0 * (eucCoord p v) 0 + p.1 1 * (eucCoord p v) 1 := by
  rw [hvOneForm_def, eucOneForm_apply_coord]

theorem sharp_hvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).sharp p (hvOneForm U p) = hvField U p :=
  sharp_eucOneForm U Subtype.val p

theorem contMDiff_hvField (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (hvField U)) :=
  contMDiff_eucVecField_iff.2 contMDiff_subtype_val

theorem contMDiff_hvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ] ℝ)
        p (hvOneForm U p)) :=
  contMDiff_eucOneForm_iff.2 contMDiff_subtype_val

/-- `L_{(a;b)} = δ_{ab}` for the homothetic 1-form `L_a = (x, y)`. -/
theorem symmCovDerivOneForm_hvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).symmCovDerivOneForm (hvOneForm U) p = eucMetric2On U p := by
  ext u v
  have hv : hvOneForm U = eucOneForm U Subtype.val := rfl
  rw [hv, symmCovDerivOneForm_eucOneForm (mdifferentiableAt_subtypeVal_euc p) u v,
    mvfderiv_subtypeVal_euc, mvfderiv_subtypeVal_euc, eucMetric2On_eq_inner_eucCoord,
    real_inner_comm (eucCoord p v) (eucCoord p u)]
  ring

/-- `L = x ∂_x + y ∂_y` is a homothetic vector field of `E²` with constant `1`. -/
theorem isHomotheticFieldWith_hvField (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (eucMetric2On U).IsHomotheticFieldWith 1 (hvField U) := by
  rw [ContMDiffNondegenerateMetric.isHomotheticFieldWith_iff]
  have hsh : (fun p : U ↦ (eucMetric2On U).sharp p (hvOneForm U p)) = hvField U :=
    funext (sharp_hvOneForm U)
  rw [← hsh]
  exact ((eucMetric2On U).isConformalKillingFieldWith_sharp_iff (contMDiff_hvOneForm U)
    (fun _ ↦ 1)).2 fun p ↦ by rw [symmCovDerivOneForm_hvOneForm, one_smul]

/-- `L_{(a;b)}` is a Killing tensor (CKT with `Y = 0`). -/
theorem isConformalKillingTensor2With_hvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (eucMetric2On U).IsConformalKillingTensor2With 0
      ((eucMetric2On U).symmCovDerivOneForm (hvOneForm U)) := by
  have heq : (eucMetric2On U).symmCovDerivOneForm (hvOneForm U) = eucMetric2On U :=
    funext (symmCovDerivOneForm_hvOneForm U)
  rw [heq]
  exact (eucMetric2On U).isKillingTensor2_metric

/-- The reduced linear first integral `I₂ = x x' + y y' + c t` (`eq.cons.pot3`). -/
def hvReducedLFI (U : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ) (t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) : ℝ :=
  hvOneForm U p v + c * t

theorem hvReducedLFI_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ) (t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    hvReducedLFI U c t p v = hvOneForm U p v + c * t := by rfl

@[simp, grind =] theorem hvReducedLFI_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (t : ℝ) (p : U) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    hvReducedLFI U c t p v = p.1 0 * (eucCoord p v) 0 + p.1 1 * (eucCoord p v) 1 + c * t := by
  rw [hvReducedLFI_def, hvOneForm_apply]

/-- Under the zero-energy constraint `eq.cons.pot0` and the PDE `eq.cons.pot4`, `qfiTypeTwo`
reduces to `hvReducedLFI` (`eq.cons.pot3`). -/
theorem qfiTypeTwo_hv_eq_hvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ} {c : ℝ}
    {t : ℝ} {p : U} {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p}
    (hen : totalEnergyAt (eucMetric2On U) V p v = 0)
    (hpde : p.1 0 * eucPartialDerivX U V p + p.1 1 * eucPartialDerivY U V p + 2 * V p = c) :
    qfiTypeTwo (eucMetric2On U) V 0 (fun _ ↦ hvOneForm U) t p v = hvReducedLFI U c t p v := by
  have hg : eucMetric2On U p v v = -2 * V p := by
    rw [totalEnergyAt_apply] at hen; linarith
  have hgrad := eucCoord_lorentzGrad U V p
  rw [qfiTypeTwo_zero_apply, symmCovDerivOneForm_hvOneForm, hg, hvReducedLFI_def,
    hvOneForm_apply U p (lorentzGrad (eucMetric2On U) V p), hgrad.1, hgrad.2]
  linear_combination t * hpde

/-- The PDE `x V_x + y V_y + 2 V = c` (`eq.cons.pot4`) implies `IsTypeTwoQFICondition` at
`ℓ = 0`, `E₀ = 0` (`eq.cons.pot2`) with `L = hvOneForm U` and `Y = 0`. -/
theorem isTypeTwoQFICondition_hv_of_pde {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ}
    {c : ℝ} (hV : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ V)
    (hpde : ∀ p : U,
      p.1 0 * eucPartialDerivX U V p + p.1 1 * eucPartialDerivY U V p + 2 * V p = c) :
    IsTypeTwoQFICondition (eucMetric2On U) V 0 0 (fun _ ↦ hvOneForm U) 0 := by
  refine (isTypeTwoQFICondition_zero_iff (eucMetric2On U) V _ _).2
    ⟨hV, contMDiff_hvOneForm U, isConformalKillingTensor2With_hvOneForm U, fun p u ↦ ?_⟩
  have hfun : (fun y : U ↦ hvOneForm U y (lorentzGrad (eucMetric2On U) V y)) =
      fun y : U ↦ c - 2 * V y := by
    funext y
    have hgrad := eucCoord_lorentzGrad U V y
    rw [hvOneForm_apply, hgrad.1, hgrad.2]
    linarith [hpde y]
  have hV_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) V p :=
    (hV p).mdifferentiableAt (by simp)
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ c - 2 * V y) p u =
      -2 * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V p u := by
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
        ((fun _ : U ↦ (2 : ℝ)) * V) p :=
      (mdifferentiableAt_const (c := (2 : ℝ))).mul hV_diff
    have heq : (fun y : U ↦ c - 2 * V y) = (fun _ ↦ c) - (fun _ : U ↦ (2 : ℝ)) * V := rfl
    rw [heq, mvfderiv_sub mdifferentiableAt_const h2, mvfderiv_const,
      mvfderiv_mul mdifferentiableAt_const hV_diff, mvfderiv_const]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul]; ring
  rw [hfun, hmv, symmCovDerivOneForm_hvOneForm, apply_apply_lorentzGrad]
  simp only [Pi.zero_apply, zero_apply, mul_zero, sub_zero]

/-- Consequently, `hvReducedLFI U c` (`eq.cons.pot3`) is a constrained first integral at `E₀ = 0`
whenever `V` solves `eq.cons.pot4`. -/
theorem isConstrainedQFI_hvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ} {c : ℝ}
    (hV : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ V)
    (hpde : ∀ p : U,
      p.1 0 * eucPartialDerivX U V p + p.1 1 * eucPartialDerivY U V p + 2 * V p = c) :
    IsConstrainedQFI (eucMetric2On U) V 0 (hvReducedLFI U c) := by
  have hqfi := isConstrainedQFI_qfiTypeTwo_zero (eucMetric2On U)
    (isTypeTwoQFICondition_hv_of_pde hV hpde)
  rw [isConstrainedQFI_iff] at hqfi ⊢
  intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  have h1 := qfiTypeTwo_hv_eq_hvReducedLFI (t := t₁) (hγ.energy_eq t₁ ht₁) (hpde (γ t₁))
  have h2 := qfiTypeTwo_hv_eq_hvReducedLFI (t := t₂) (hγ.energy_eq t₂ ht₂) (hpde (γ t₂))
  rw [← h1, ← h2]
  exact hqfi hconn hγ ht₁ ht₂

/-! ### 2. Ermakov Potential `eq.cons.pot5` and Ermakov QFI `eq.cons.pot6` -/

/-- The general potential `V(x, y) = F(y / x) / (x² + y²) + c / 2` (`eq.cons.pot5`) on
`eucXNeZeroOpen = {(x, y) | x ≠ 0}`. -/
def ermakovPotential (F : ℝ → ℝ) (c : ℝ) (p : eucXNeZeroOpen) : ℝ :=
  F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) + c / 2

theorem ermakovPotential_def (F : ℝ → ℝ) (c : ℝ) (p : eucXNeZeroOpen) :
    ermakovPotential F c p = F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) + c / 2 := by rfl

@[simp, grind =] theorem ermakovPotential_apply (F : ℝ → ℝ) (c : ℝ) (p : eucXNeZeroOpen) :
    ermakovPotential F c p = F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) + c / 2 := by rfl

theorem contMDiff_ermakovPotential {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (ermakovPotential F c) := by
  intro p
  have hx : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hF_comp : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 1 / q 0)) p.1 :=
    hF.contDiffAt.comp p.1 (hy.contDiffAt.div hx.contDiffAt ((mem_eucXNeZeroOpen_iff p.1).1 p.2))
  have hc : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + c / 2) p.1 :=
    (hF_comp.div (((hx.pow 2).add (hy.pow 2)).contDiffAt)
      (eucXNeZeroOpen_sum_sq_pos p).ne').add contDiffAt_const
  exact hc.contMDiffAt.comp p (contMDiff_subtype_val p)

private lemma hasFDerivAt_ermakovAmbient {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c : ℝ)
    (p : eucXNeZeroOpen) :
    let x := p.1 0
    let y := p.1 1
    let r2 := x ^ 2 + y ^ 2
    let xP := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let yP := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + c / 2)
      ((((-deriv F (y / x) * y / x ^ 2) * r2 - F (y / x) * (2 * x)) / r2 ^ 2) • xP +
        (((deriv F (y / x) / x) * r2 - F (y / x) * (2 * y)) / r2 ^ 2) • yP) p.1 := by
  intro x y r2 xP yP
  have hx : HasFDerivAt xP (xP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := xP.hasFDerivAt
  have hy : HasFDerivAt yP (yP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := yP.hasFDerivAt
  have hq : HasFDerivAt (fun q ↦ yP q / xP q) ((1 / x) • yP - (y / x ^ 2) • xP) p.1 :=
    hasFDerivAt_div_real hy hx ((mem_eucXNeZeroOpen_iff p.1).1 p.2)
  have hFc : HasFDerivAt (fun q ↦ F (yP q / xP q))
      ((deriv F (y / x)) • ((1 / x) • yP - (y / x ^ 2) • xP)) p.1 :=
    (hF (y / x)).hasDerivAt.comp_hasFDerivAt p.1 hq
  have hr2 : HasFDerivAt (fun q ↦ xP q ^ 2 + yP q ^ 2) ((2 * x) • xP + (2 * y) • yP) p.1 := by
    convert (hx.pow 2).add (hy.pow 2) using 1
    ext v; simp [xP, yP, x, y]
  have hdiv := (hasFDerivAt_div_real hFc hr2 (eucXNeZeroOpen_sum_sq_pos p).ne').add_const (c / 2)
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hx0 : xP v = v 0 := rfl
  have hy0 : yP v = v 1 := rfl
  have hx_val : xP p.1 = x := rfl
  have hy_val : yP p.1 = y := rfl
  rw [hx0, hy0, hx_val, hy_val]
  have hxne : x ≠ 0 := (mem_eucXNeZeroOpen_iff p.1).1 p.2
  have hrne : r2 ≠ 0 := (eucXNeZeroOpen_sum_sq_pos p).ne'
  field_simp; ring

theorem eucPartialDerivX_ermakovPotential {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c : ℝ)
    (p : eucXNeZeroOpen) :
    eucPartialDerivX eucXNeZeroOpen (ermakovPotential F c) p =
      -(p.1 1 / p.1 0 ^ 2) * deriv F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) -
        2 * p.1 0 * F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
  have hcomp : ermakovPotential F c =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + c / 2) ∘
        Subtype.val := rfl
  rw [hcomp, eucPartialDerivX_comp_val_of_hasFDerivAt (hasFDerivAt_ermakovAmbient hF c p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hb0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp
  have hb1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by simp
  rw [hb0, hb1]
  have hxne : p.1 0 ≠ 0 := (mem_eucXNeZeroOpen_iff p.1).1 p.2
  have hrne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := (eucXNeZeroOpen_sum_sq_pos p).ne'
  field_simp; ring

theorem eucPartialDerivY_ermakovPotential {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c : ℝ)
    (p : eucXNeZeroOpen) :
    eucPartialDerivY eucXNeZeroOpen (ermakovPotential F c) p =
      (1 / p.1 0) * deriv F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) -
        2 * p.1 1 * F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
  have hcomp : ermakovPotential F c =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 1 / q 0) / (q 0 ^ 2 + q 1 ^ 2) + c / 2) ∘
        Subtype.val := rfl
  rw [hcomp, eucPartialDerivY_comp_val_of_hasFDerivAt (hasFDerivAt_ermakovAmbient hF c p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hb0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by simp
  have hb1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by simp
  rw [hb0, hb1]
  have hxne : p.1 0 ≠ 0 := (mem_eucXNeZeroOpen_iff p.1).1 p.2
  have hrne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := (eucXNeZeroOpen_sum_sq_pos p).ne'
  field_simp; ring

/-- The potential `ermakovPotential F c` (`eq.cons.pot5`) solves `eq.cons.pot4`. -/
theorem ermakovPotential_satisfies_pde {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c : ℝ)
    (p : eucXNeZeroOpen) :
    p.1 0 * eucPartialDerivX eucXNeZeroOpen (ermakovPotential F c) p +
      p.1 1 * eucPartialDerivY eucXNeZeroOpen (ermakovPotential F c) p +
      2 * ermakovPotential F c p = c := by
  rw [eucPartialDerivX_ermakovPotential hF, eucPartialDerivY_ermakovPotential hF,
    ermakovPotential_apply]
  have hxne : p.1 0 ≠ 0 := (mem_eucXNeZeroOpen_iff p.1).1 p.2
  have hrne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := (eucXNeZeroOpen_sum_sq_pos p).ne'
  field_simp; ring

/-- The Ermakov quadratic first integral `I₁ = (x y' - y x')² + 2 F(y / x)` (`eq.cons.pot6`). -/
def ermakovQFI (F : ℝ → ℝ) (p : eucXNeZeroOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) : ℝ :=
  (p.1 0 * (eucCoord p v) 1 - p.1 1 * (eucCoord p v) 0) ^ 2 + 2 * F (p.1 1 / p.1 0)

theorem ermakovQFI_def (F : ℝ → ℝ) (p : eucXNeZeroOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    ermakovQFI F p v =
      (p.1 0 * (eucCoord p v) 1 - p.1 1 * (eucCoord p v) 0) ^ 2 + 2 * F (p.1 1 / p.1 0) := by rfl

@[simp, grind =] theorem ermakovQFI_apply (F : ℝ → ℝ) (p : eucXNeZeroOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    ermakovQFI F p v =
      (p.1 0 * (eucCoord p v) 1 - p.1 1 * (eucCoord p v) 0) ^ 2 + 2 * F (p.1 1 / p.1 0) := by rfl

/-- The Ermakov QFI `eq.cons.pot6` is conserved along **every unconstrained** conservative
trajectory of `ermakovPotential F c` on any preconnected parameter set `s`. -/
theorem IsConservativeTrajectoryOn.ermakovQFI_eq {F : ℝ → ℝ} (hF : Differentiable ℝ F) {c : ℝ}
    {γ : ℝ → eucXNeZeroOpen} {s : Set ℝ} (hconn : IsPreconnected s)
    (hγ : IsConservativeTrajectoryOn (eucMetric2On eucXNeZeroOpen) (ermakovPotential F c) γ s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ermakovQFI F (γ t₁) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t₁) =
      ermakovQFI F (γ t₂) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t₂) := by
  obtain ⟨hs, hγ_C2, hacc⟩ := isConservativeTrajectoryOn_eucMetric2On_iff.1 hγ
  have hval : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) s :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (U := eucXNeZeroOpen) (n := 2)).comp_contMDiffOn hγ_C2)
  let x : ℝ → ℝ := fun r ↦ (γ r).1 0
  let y : ℝ → ℝ := fun r ↦ (γ r).1 1
  let vx : ℝ → ℝ := derivWithin x s
  let vy : ℝ → ℝ := derivWithin y s
  have hx_c2 : ContDiffOn ℝ 2 x s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hval
  have hy_c2 : ContDiffOn ℝ 2 y s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hval
  have hmd : ∀ r ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s r :=
    hγ.mdifferentiableOn
  have heq : Set.EqOn
      (fun r ↦ ermakovQFI F (γ r) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s r))
      (fun r ↦ (x r * vy r - y r * vx r) ^ 2 + 2 * F (y r / x r)) s := fun r hr ↦ by
    dsimp only
    rw [ermakovQFI_apply, eucCoord_curveVelocityWithin_zero (hmd r hr) (hs r hr),
      eucCoord_curveVelocityWithin_one (hmd r hr) (hs r hr)]
  have hconst : (x t₁ * vy t₁ - y t₁ * vx t₁) ^ 2 + 2 * F (y t₁ / x t₁) =
      (x t₂ * vy t₂ - y t₂ * vx t₂) ^ 2 + 2 * F (y t₂ / x t₂) := by
    refine IsPreconnected.eq_of_hasDerivWithinAt_zero (G := ℝ) hconn
      (f := fun r ↦ (x r * vy r - y r * vx r) ^ 2 + 2 * F (y r / x r)) (fun t ht ↦ ?_) ht₁ ht₂
    have hx_d : HasDerivWithinAt x (vx t) s t :=
      (hx_c2.differentiableOn (by decide) t ht).hasDerivWithinAt
    have hy_d : HasDerivWithinAt y (vy t) s t :=
      (hy_c2.differentiableOn (by decide) t ht).hasDerivWithinAt
    have hvx_d : HasDerivWithinAt vx (derivWithin vx s t) s t :=
      ((hx_c2.derivWithin hs (m := 1) (by decide)).differentiableOn one_ne_zero t
        ht).hasDerivWithinAt
    have hvy_d : HasDerivWithinAt vy (derivWithin vy s t) s t :=
      ((hy_c2.derivWithin hs (m := 1) (by decide)).differentiableOn one_ne_zero t
        ht).hasDerivWithinAt
    have hL_d := ((hx_d.mul hvy_d).sub (hy_d.mul hvx_d)).pow 2
    have hF_d := ((hF (y t / x t)).hasDerivAt.comp_hasDerivWithinAt t
      (hy_d.div hx_d ((mem_eucXNeZeroOpen_iff (γ t).1).1 (γ t).2))).const_mul 2
    refine (hL_d.add hF_d).congr_deriv ?_
    obtain ⟨hx'', hy''⟩ := hacc t ht
    have hx''_val :
        derivWithin vx s t = -eucPartialDerivX eucXNeZeroOpen (ermakovPotential F c) (γ t) :=
      hx''
    have hy''_val :
        derivWithin vy s t = -eucPartialDerivY eucXNeZeroOpen (ermakovPotential F c) (γ t) :=
      hy''
    rw [hx''_val, hy''_val, eucPartialDerivX_ermakovPotential hF c (γ t),
      eucPartialDerivY_ermakovPotential hF c (γ t)]
    have hxne : (γ t).1 0 ≠ 0 := (mem_eucXNeZeroOpen_iff (γ t).1).1 (γ t).2
    have hrne : (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 ≠ 0 := (eucXNeZeroOpen_sum_sq_pos (γ t)).ne'
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Pi.sub_apply, Pi.mul_apply, x, y]
    field_simp; ring
  exact (heq ht₁).trans (hconst.trans (heq ht₂).symm)

/-- In particular, `ermakovQFI F` is a constrained QFI of `ermakovPotential F c` at any energy `E₀`.
-/
theorem isConstrainedQFI_ermakovQFI {F : ℝ → ℝ} (hF : Differentiable ℝ F) (c E₀ : ℝ) :
    IsConstrainedQFI (eucMetric2On eucXNeZeroOpen) (ermakovPotential F c) E₀
      (fun _ ↦ ermakovQFI F) := by
  rw [isConstrainedQFI_iff]
  intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  exact hγ.isConservativeTrajectoryOn.ermakovQFI_eq hF hconn ht₁ ht₂

/-! ### 3. Algebraic and Polar Orbit Reductions (`eq.cons.pot7`–`eq.cons.pot10`) -/

/-- Two-dimensional Lagrange identity: `(x vy - y vx)² + (x vx + y vy)² = (x² + y²)(vx² + vy²)`. -/
theorem lagrange_identity_2d (x y vx vy : ℝ) :
    (x * vy - y * vx) ^ 2 + (x * vx + y * vy) ^ 2 = (x ^ 2 + y ^ 2) * (vx ^ 2 + vy ^ 2) := by
  ring

/-- Algebraic relation `(I₂ - c t)² + I₁ + c r² = 0` (`eq.cons.pot7`) at zero energy. -/
theorem ermakov_hv_zeroEnergy_relation {F : ℝ → ℝ} {c t : ℝ} {p : eucXNeZeroOpen}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p}
    (hen : totalEnergyAt (eucMetric2On eucXNeZeroOpen) (ermakovPotential F c) p v = 0) :
    (hvReducedLFI eucXNeZeroOpen c t p v - c * t) ^ 2 + ermakovQFI F p v +
      c * (p.1 0 ^ 2 + p.1 1 ^ 2) = 0 := by
  have he : (eucCoord p v) 0 ^ 2 + (eucCoord p v) 1 ^ 2 +
      2 * (F (p.1 1 / p.1 0) / (p.1 0 ^ 2 + p.1 1 ^ 2) + c / 2) = 0 := by
    have h0 := hen
    rw [totalEnergyAt_apply, eucMetric2On_apply_coord, ermakovPotential_apply] at h0
    linear_combination 2 * h0
  have hrne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := (eucXNeZeroOpen_sum_sq_pos p).ne'
  have he_mul : (p.1 0 ^ 2 + p.1 1 ^ 2) * ((eucCoord p v) 0 ^ 2 + (eucCoord p v) 1 ^ 2) +
      2 * F (p.1 1 / p.1 0) + c * (p.1 0 ^ 2 + p.1 1 ^ 2) = 0 := by
    have := congrArg (· * (p.1 0 ^ 2 + p.1 1 ^ 2)) he
    field_simp at this
    linarith
  rw [hvReducedLFI_apply, ermakovQFI_apply]
  linear_combination he_mul +
    lagrange_identity_2d (p.1 0) (p.1 1) ((eucCoord p v) 0) ((eucCoord p v) 1)

/-- Differential equation `(r²)' = 2 (I₂ - c t)` from `hvReducedLFI = I₂` (`eq.cons.pot8`). -/
theorem hasDerivWithinAt_radiusSq_of_hvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → U} {s : Set ℝ} {t c I₂ : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hI₂ : hvReducedLFI U c t (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) =
      I₂) :
    HasDerivWithinAt (fun τ ↦ (γ τ).1 0 ^ 2 + (γ τ).1 1 ^ 2) (2 * (I₂ - c * t)) s t := by
  have hval : DifferentiableWithinAt ℝ (fun r ↦ (γ r).1) s t :=
    ((mdifferentiableAt_subtypeVal_euc (γ t)).comp_mdifferentiableWithinAt t
      hγ).differentiableWithinAt
  have hx := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
    hval.hasDerivWithinAt).pow 2
  have hy := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
    hval.hasDerivWithinAt).pow 2
  refine (hx.add hy).congr_deriv ?_
  have hx' : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (derivWithin (fun r ↦ (γ r).1) s t) =
      (eucCoord (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) 0 := by
    rw [eucCoord_curveVelocityWithin_zero hγ hs]
    exact derivWithin_euc_coord hval hs 0
  have hy' : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (derivWithin (fun r ↦ (γ r).1) s t) =
      (eucCoord (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) 1 := by
    rw [eucCoord_curveVelocityWithin_one hγ hs]
    exact derivWithin_euc_coord hval hs 1
  rw [hvReducedLFI_apply] at hI₂
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Function.comp_apply]
  have hp0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (γ t).1 = (γ t).1 0 := rfl
  have hp1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (γ t).1 = (γ t).1 1 := rfl
  rw [hp0, hp1, hx', hy']
  linear_combination 2 * hI₂

/-- Integration of `(r²)' = 2 (I₂ - c t)` (`eq.cons.pot8`): on a preconnected set `s`,
`r²(t) = -c t² + 2 I₂ t + c₁` and `r(t) = √(-c t² + 2 I₂ t + c₁)`. -/
theorem radiusSq_eq_of_hvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → U} {s : Set ℝ}
    {c I₂ : ℝ} (hs : UniqueDiffOn ℝ s) (hconn : IsPreconnected s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s)
    (hI₂ : ∀ t ∈ s, hvReducedLFI U c t (γ t)
      (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = I₂) :
    ∃ c₁ : ℝ, ∀ t ∈ s,
      (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 = -c * t ^ 2 + 2 * I₂ * t + c₁ ∧
      Real.sqrt ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2) = Real.sqrt (-c * t ^ 2 + 2 * I₂ * t + c₁) := by
  by_cases hne : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let c₁ := ((γ t₀).1 0 ^ 2 + (γ t₀).1 1 ^ 2) - (-c * t₀ ^ 2 + 2 * I₂ * t₀)
    refine ⟨c₁, fun t ht ↦ ?_⟩
    have hconst : (fun τ ↦ ((γ τ).1 0 ^ 2 + (γ τ).1 1 ^ 2) - (-c * τ ^ 2 + 2 * I₂ * τ)) t =
        (fun τ ↦ ((γ τ).1 0 ^ 2 + (γ τ).1 1 ^ 2) - (-c * τ ^ 2 + 2 * I₂ * τ)) t₀ := by
      refine IsPreconnected.eq_of_hasDerivWithinAt_zero (G := ℝ) hconn
        (f := fun τ ↦ ((γ τ).1 0 ^ 2 + (γ τ).1 1 ^ 2) - (-c * τ ^ 2 + 2 * I₂ * τ))
        (fun τ hτ ↦ ?_) ht ht₀
      have hd1 := hasDerivWithinAt_radiusSq_of_hvReducedLFI (hs τ hτ) (hγ τ hτ) (hI₂ τ hτ)
      have hd2 : HasDerivWithinAt (fun τ ↦ -c * τ ^ 2 + 2 * I₂ * τ) (2 * (I₂ - c * τ)) s τ := by
        have hp := ((hasDerivWithinAt_id τ s).pow 2).const_mul (-c)
        have hl := (hasDerivWithinAt_id τ s).const_mul (2 * I₂)
        refine (hp.add hl).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl
          |>.congr_deriv ?_
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, id_eq]; ring
      exact ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl
        |>.congr_deriv (sub_self _))
    have hr2 : (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 = -c * t ^ 2 + 2 * I₂ * t + c₁ := by
      dsimp only [c₁] at hconst ⊢; linarith
    exact ⟨hr2, congrArg Real.sqrt hr2⟩
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-- Compatibility condition `I₁ = -I₂² - c c₁` (`eq.cons.pot9`). -/
theorem ermakov_hv_compatibility_eq {F : ℝ → ℝ} {c I₁ I₂ c₁ t : ℝ} {p : eucXNeZeroOpen}
    {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p}
    (hen : totalEnergyAt (eucMetric2On eucXNeZeroOpen) (ermakovPotential F c) p v = 0)
    (hI₁ : ermakovQFI F p v = I₁) (hI₂ : hvReducedLFI eucXNeZeroOpen c t p v = I₂)
    (hr2 : p.1 0 ^ 2 + p.1 1 ^ 2 = -c * t ^ 2 + 2 * I₂ * t + c₁) :
    I₁ = -I₂ ^ 2 - c * c₁ := by
  have hrel := ermakov_hv_zeroEnergy_relation (F := F) (c := c) (t := t) hen
  rw [hI₁, hI₂, hr2] at hrel
  linarith

/-- Polar angular equation `(r² θ')² = -I₂² - c c₁ - 2 F(tan θ)` (`eq.cons.pot10`). -/
theorem polar_angular_momentum_sq_eq {F : ℝ → ℝ} {c I₁ I₂ c₁ : ℝ} {r θ : ℝ → ℝ}
    {γ : ℝ → eucXNeZeroOpen} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hr : DifferentiableWithinAt ℝ r s t) (hθ : DifferentiableWithinAt ℝ θ s t)
    (hx_eq : Set.EqOn (fun τ ↦ (γ τ).1 0) (fun τ ↦ r τ * Real.cos (θ τ)) s)
    (hy_eq : Set.EqOn (fun τ ↦ (γ τ).1 1) (fun τ ↦ r τ * Real.sin (θ τ)) s)
    (hI₁ : ermakovQFI F (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = I₁)
    (hcompat : I₁ = -I₂ ^ 2 - c * c₁) :
    (r t ^ 2 * derivWithin θ s t) ^ 2 = -I₂ ^ 2 - c * c₁ - 2 * F (Real.tan (θ t)) := by
  have hxt : (γ t).1 0 = r t * Real.cos (θ t) := hx_eq ht
  have hyt : (γ t).1 1 = r t * Real.sin (θ t) := hy_eq ht
  have hcos_ne : Real.cos (θ t) ≠ 0 := by
    intro hc; rw [hc, mul_zero] at hxt; exact (mem_eucXNeZeroOpen_iff (γ t).1).1 (γ t).2 hxt
  have hr_ne : r t ≠ 0 := by
    intro hrz; rw [hrz, zero_mul] at hxt; exact (mem_eucXNeZeroOpen_iff (γ t).1).1 (γ t).2 hxt
  have htan : (γ t).1 1 / (γ t).1 0 = Real.tan (θ t) := by
    rw [hyt, hxt, Real.tan_eq_sin_div_cos]
    field_simp
  have hdx : HasDerivWithinAt (fun τ ↦ (γ τ).1 0)
      (derivWithin r s t * Real.cos (θ t) - r t * Real.sin (θ t) * derivWithin θ s t) s t := by
    have h := (hr.hasDerivWithinAt.mul hθ.hasDerivWithinAt.cos).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hx_eq) hxt
    convert h using 1; ring
  have hdy : HasDerivWithinAt (fun τ ↦ (γ τ).1 1)
      (derivWithin r s t * Real.sin (θ t) + r t * Real.cos (θ t) * derivWithin θ s t) s t := by
    have h := (hr.hasDerivWithinAt.mul hθ.hasDerivWithinAt.sin).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hy_eq) hyt
    convert h using 1; ring
  have hang : (γ t).1 0 * (eucCoord (γ t)
      (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) 1 -
      (γ t).1 1 * (eucCoord (γ t)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)) 0 =
      r t ^ 2 * derivWithin θ s t := by
    rw [eucCoord_curveVelocityWithin_zero hγ hs, eucCoord_curveVelocityWithin_one hγ hs,
      hdx.derivWithin hs, hdy.derivWithin hs, hxt, hyt]
    have hcs := Real.sin_sq_add_cos_sq (θ t)
    linear_combination (r t ^ 2 * derivWithin θ s t) * hcs
  rw [ermakovQFI_apply, hang, htan] at hI₁
  linarith

/-- Positive square-root branch of `eq.cons.pot10`. -/
theorem polar_angular_velocity_eq_sqrt {F : ℝ → ℝ} {c I₁ I₂ c₁ : ℝ} {r θ : ℝ → ℝ}
    {γ : ℝ → eucXNeZeroOpen} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hr : DifferentiableWithinAt ℝ r s t) (hθ : DifferentiableWithinAt ℝ θ s t)
    (hx_eq : Set.EqOn (fun τ ↦ (γ τ).1 0) (fun τ ↦ r τ * Real.cos (θ τ)) s)
    (hy_eq : Set.EqOn (fun τ ↦ (γ τ).1 1) (fun τ ↦ r τ * Real.sin (θ τ)) s)
    (hI₁ : ermakovQFI F (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = I₁)
    (hcompat : I₁ = -I₂ ^ 2 - c * c₁)
    (hr2_eq : r t ^ 2 = -c * t ^ 2 + 2 * I₂ * t + c₁) (hr_ne : r t ≠ 0)
    (hsign : 0 ≤ r t ^ 2 * derivWithin θ s t) :
    r t ^ 2 * derivWithin θ s t = Real.sqrt (-I₂ ^ 2 - c * c₁ - 2 * F (Real.tan (θ t))) ∧
      derivWithin θ s t =
        Real.sqrt (-I₂ ^ 2 - c * c₁ - 2 * F (Real.tan (θ t))) /
          (-c * t ^ 2 + 2 * I₂ * t + c₁) := by
  have hsq := polar_angular_momentum_sq_eq ht hs hγ hr hθ hx_eq hy_eq hI₁ hcompat
  have hroot : r t ^ 2 * derivWithin θ s t =
      Real.sqrt (-I₂ ^ 2 - c * c₁ - 2 * F (Real.tan (θ t))) := by
    rw [← hsq, Real.sqrt_sq hsign]
  refine ⟨hroot, ?_⟩
  rw [← hr2_eq, ← hroot]
  have hr2_ne : r t ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  field_simp

/-! ### 4. Newton--Cotes Potential and Logarithmic Spiral (`eq.cons.pot11.1`–`eq.cons.pot11.3`) -/

/-- The Newton--Cotes central potential `V(x, y) = k / (x² + y²)` (`eq.cons.pot11.1`) on
`eucPuncturedOpen = E² \ {0}`. -/
def newtonCotesPotential (k : ℝ) (p : eucPuncturedOpen) : ℝ :=
  k / (p.1 0 ^ 2 + p.1 1 ^ 2)

theorem newtonCotesPotential_def (k : ℝ) (p : eucPuncturedOpen) :
    newtonCotesPotential k p = k / (p.1 0 ^ 2 + p.1 1 ^ 2) := by rfl

@[simp, grind =] theorem newtonCotesPotential_apply (k : ℝ) (p : eucPuncturedOpen) :
    newtonCotesPotential k p = k / (p.1 0 ^ 2 + p.1 1 ^ 2) := by rfl

theorem contMDiff_newtonCotesPotential (k : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (newtonCotesPotential k) := by
  intro p
  have hx : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hc : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ k / (q 0 ^ 2 + q 1 ^ 2)) p.1 :=
    contDiffAt_const.div ((hx.pow 2).add (hy.pow 2)).contDiffAt
      (eucPuncturedOpen_sum_sq_pos p).ne'
  exact hc.contMDiffAt.comp p (contMDiff_subtype_val p)

theorem newtonCotesPotential_eq_ermakovPotential (k : ℝ) (p : eucXNeZeroOpen) :
    newtonCotesPotential k
        ⟨p.1, (mem_eucPuncturedOpen_iff _).2 fun hp ↦
          (mem_eucXNeZeroOpen_iff p.1).1 p.2 (by rw [hp]; rfl)⟩ =
      ermakovPotential (fun _ ↦ k) 0 p := by
  simp

private lemma hasFDerivAt_newtonCotesAmbient (k : ℝ) (p : eucPuncturedOpen) :
    let x := p.1 0
    let y := p.1 1
    let r2 := x ^ 2 + y ^ 2
    let xP := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let yP := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ k / (q 0 ^ 2 + q 1 ^ 2))
      ((-2 * k * x / r2 ^ 2) • xP + (-2 * k * y / r2 ^ 2) • yP) p.1 := by
  intro x y r2 xP yP
  have hx : HasFDerivAt xP (xP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := xP.hasFDerivAt
  have hy : HasFDerivAt yP (yP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := yP.hasFDerivAt
  have hr2 : HasFDerivAt (fun q ↦ xP q ^ 2 + yP q ^ 2) ((2 * x) • xP + (2 * y) • yP) p.1 := by
    convert (hx.pow 2).add (hy.pow 2) using 1
    ext v; simp [xP, yP, x, y]
  have hdiv := hasFDerivAt_div_real (hasFDerivAt_const k p.1) hr2
    (eucPuncturedOpen_sum_sq_pos p).ne'
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
  have hx0 : xP v = v 0 := rfl
  have hy0 : yP v = v 1 := rfl
  have hx_val : xP p.1 = x := rfl
  have hy_val : yP p.1 = y := rfl
  rw [hx0, hy0, hx_val, hy_val]
  have hrne : r2 ≠ 0 := (eucPuncturedOpen_sum_sq_pos p).ne'
  dsimp only [r2] at hrne ⊢
  field_simp; ring

theorem eucPartialDerivX_newtonCotesPotential (k : ℝ) (p : eucPuncturedOpen) :
    eucPartialDerivX eucPuncturedOpen (newtonCotesPotential k) p =
      -2 * k * p.1 0 / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
  have hcomp : newtonCotesPotential k =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ k / (q 0 ^ 2 + q 1 ^ 2)) ∘ Subtype.val := rfl
  rw [hcomp, eucPartialDerivX_comp_val_of_hasFDerivAt (hasFDerivAt_newtonCotesAmbient k p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hb0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp
  have hb1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by simp
  rw [hb0, hb1]; ring

theorem eucPartialDerivY_newtonCotesPotential (k : ℝ) (p : eucPuncturedOpen) :
    eucPartialDerivY eucPuncturedOpen (newtonCotesPotential k) p =
      -2 * k * p.1 1 / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
  have hcomp : newtonCotesPotential k =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ k / (q 0 ^ 2 + q 1 ^ 2)) ∘ Subtype.val := rfl
  rw [hcomp, eucPartialDerivY_comp_val_of_hasFDerivAt (hasFDerivAt_newtonCotesAmbient k p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hb0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by simp
  have hb1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by simp
  rw [hb0, hb1]; ring

/-- Parameter domain `{t : ℝ | 0 < 2 * I₂ * t + c₁}` for the Newton--Cotes spiral solution. -/
def newtonCotesDomain (I₂ c₁ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < 2 * I₂ * t + c₁}

theorem isOpen_newtonCotesDomain (I₂ c₁ : ℝ) : IsOpen (newtonCotesDomain I₂ c₁) := by
  have heq : newtonCotesDomain I₂ c₁ = (fun t : ℝ ↦ 2 * I₂ * t + c₁) ⁻¹' Set.Ioi 0 := rfl
  rw [heq]
  exact isOpen_Ioi.preimage (by fun_prop)

theorem isPreconnected_newtonCotesDomain (I₂ c₁ : ℝ) :
    IsPreconnected (newtonCotesDomain I₂ c₁) := by
  refine Real.convex_iff_isPreconnected.1 fun x hx y hy a b ha hb hab ↦ ?_
  have hx' : 0 < 2 * I₂ * x + c₁ := hx
  have hy' : 0 < 2 * I₂ * y + c₁ := hy
  change 0 < 2 * I₂ * (a * x + b * y) + c₁
  have hcomb : 2 * I₂ * (a * x + b * y) + c₁ =
      a * (2 * I₂ * x + c₁) + b * (2 * I₂ * y + c₁) := by
    linear_combination -c₁ * hab
  rw [hcomb]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)

/-- Radial coordinate `r(t) = √(2 I₂ t + c₁)` (`eq.cons.pot11.2`). -/
def newtonCotesRadius (I₂ c₁ t : ℝ) : ℝ :=
  Real.sqrt (2 * I₂ * t + c₁)

/-- Angular coordinate `θ(t) = √(-1/4 - k / (2 I₂²)) ln(2 I₂ t + c₁) + θ₀` (`eq.cons.pot11.2`). -/
def newtonCotesAngle (I₂ c₁ k θ₀ t : ℝ) : ℝ :=
  Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) * Real.log (2 * I₂ * t + c₁) + θ₀

/-- Opposite-orientation angular branch `θ₋(t) = -√(-1/4 - k / (2 I₂²)) ln(2 I₂ t + c₁) + θ₀`. -/
def newtonCotesAngleNeg (I₂ c₁ k θ₀ t : ℝ) : ℝ :=
  -Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) * Real.log (2 * I₂ * t + c₁) + θ₀

/-- Ambient Cartesian curve `(r(t) cos θ(t), r(t) sin θ(t))` of `eq.cons.pot11.2`. -/
def newtonCotesVec (I₂ c₁ k θ₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![newtonCotesRadius I₂ c₁ t * Real.cos (newtonCotesAngle I₂ c₁ k θ₀ t),
      newtonCotesRadius I₂ c₁ t * Real.sin (newtonCotesAngle I₂ c₁ k θ₀ t)]

@[simp] theorem newtonCotesVec_apply_zero (I₂ c₁ k θ₀ t : ℝ) :
    newtonCotesVec I₂ c₁ k θ₀ t 0 =
      newtonCotesRadius I₂ c₁ t * Real.cos (newtonCotesAngle I₂ c₁ k θ₀ t) := by
  simp [newtonCotesVec]

@[simp] theorem newtonCotesVec_apply_one (I₂ c₁ k θ₀ t : ℝ) :
    newtonCotesVec I₂ c₁ k θ₀ t 1 =
      newtonCotesRadius I₂ c₁ t * Real.sin (newtonCotesAngle I₂ c₁ k θ₀ t) := by
  simp [newtonCotesVec]

private lemma newtonCotesVec_ne_zero {I₂ c₁ k θ₀ t : ℝ} (ht : t ∈ newtonCotesDomain I₂ c₁) :
    newtonCotesVec I₂ c₁ k θ₀ t ≠ 0 := by
  intro h0
  have hsq : newtonCotesVec I₂ c₁ k θ₀ t 0 ^ 2 + newtonCotesVec I₂ c₁ k θ₀ t 1 ^ 2 =
      2 * I₂ * t + c₁ := by
    simp only [newtonCotesVec_apply_zero, newtonCotesVec_apply_one, newtonCotesRadius]
    calc (Real.sqrt (2 * I₂ * t + c₁) * Real.cos _) ^ 2 +
          (Real.sqrt (2 * I₂ * t + c₁) * Real.sin _) ^ 2
        = Real.sqrt (2 * I₂ * t + c₁) ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
      _ = (2 * I₂ * t + c₁) * 1 := by
        rw [Real.sq_sqrt (le_of_lt ht), Real.cos_sq_add_sin_sq]
      _ = 2 * I₂ * t + c₁ := mul_one _
  rw [h0] at hsq
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hsq
  linarith [show 0 < 2 * I₂ * t + c₁ from ht]

/-- Punctured-plane trajectory `newtonCotesCurve` of `eq.cons.pot11.2`. -/
def newtonCotesCurve (I₂ c₁ k θ₀ t : ℝ) : eucPuncturedOpen := by
  classical
  exact if h : t ∈ newtonCotesDomain I₂ c₁ then
    ⟨newtonCotesVec I₂ c₁ k θ₀ t, (mem_eucPuncturedOpen_iff _).2 (newtonCotesVec_ne_zero h)⟩
  else ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, (mem_eucPuncturedOpen_iff _).2 <| by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h0'⟩

private lemma newtonCotes_polar_derivs {I₂ c₁ k θ₀ t : ℝ} (ht : t ∈ newtonCotesDomain I₂ c₁) :
    HasDerivAt (newtonCotesRadius I₂ c₁) (I₂ / newtonCotesRadius I₂ c₁ t) t ∧
      HasDerivAt (fun τ ↦ I₂ / newtonCotesRadius I₂ c₁ τ)
        (-I₂ ^ 2 / newtonCotesRadius I₂ c₁ t ^ 3) t ∧
      HasDerivAt (newtonCotesAngle I₂ c₁ k θ₀)
        (2 * I₂ * Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) / newtonCotesRadius I₂ c₁ t ^ 2) t ∧
      HasDerivAt (fun τ ↦ 2 * I₂ * Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) /
          newtonCotesRadius I₂ c₁ τ ^ 2)
        (-4 * I₂ ^ 2 * Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) /
          newtonCotesRadius I₂ c₁ t ^ 4) t := by
  let r := newtonCotesRadius I₂ c₁
  let omega := Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2))
  have hu : 0 < 2 * I₂ * t + c₁ := ht
  have hr_pos : 0 < r t := Real.sqrt_pos.2 hu
  have hr_sq : r t ^ 2 = 2 * I₂ * t + c₁ := Real.sq_sqrt hu.le
  have hlin : HasDerivAt (fun τ ↦ 2 * I₂ * τ + c₁) (2 * I₂) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * I₂)).add_const c₁
  have hr_d : HasDerivAt r (I₂ / r t) t := by
    change HasDerivAt (fun τ ↦ Real.sqrt (2 * I₂ * τ + c₁)) (I₂ / r t) t
    convert hlin.sqrt hu.ne' using 1
    change I₂ / Real.sqrt (2 * I₂ * t + c₁) = _
    field_simp
  have hr'_d : HasDerivAt (fun τ ↦ I₂ / r τ) (-I₂ ^ 2 / r t ^ 3) t := by
    convert (hasDerivAt_const t I₂).div hr_d hr_pos.ne' using 1; field_simp; ring
  have hθ_d : HasDerivAt (newtonCotesAngle I₂ c₁ k θ₀) (2 * I₂ * omega / r t ^ 2) t := by
    have hlog := hlin.log hu.ne'
    change HasDerivAt (fun τ ↦ omega * Real.log (2 * I₂ * τ + c₁) + θ₀)
      (2 * I₂ * omega / r t ^ 2) t
    convert (hlog.const_mul omega).add_const θ₀ using 1
    rw [hr_sq]; ring
  have hθ'_d : HasDerivAt (fun τ ↦ 2 * I₂ * omega / r τ ^ 2) (-4 * I₂ ^ 2 * omega / r t ^ 4) t := by
    convert (hasDerivAt_const t (2 * I₂ * omega)).div (hr_d.pow 2) (pow_ne_zero 2 hr_pos.ne')
      using 1
    simp only [Pi.pow_apply]; field_simp; ring
  exact ⟨hr_d, hr'_d, hθ_d, hθ'_d⟩

/-- Polar Euler--Lagrange and angular momentum check (`main.tex` footnote, `eq.cons.pot10`):
`r'' = r θ'² + 2 k / r³` and `(r² θ')' = 0`. -/
theorem newtonCotes_polar_eulerLagrange {I₂ c₁ k θ₀ t : ℝ} (hI₂ : I₂ ≠ 0)
    (hk : k ≤ -I₂ ^ 2 / 2) (ht : t ∈ newtonCotesDomain I₂ c₁) :
    let s := newtonCotesDomain I₂ c₁
    let r := newtonCotesRadius I₂ c₁
    let θ := newtonCotesAngle I₂ c₁ k θ₀
    derivWithin (derivWithin r s) s t = r t * derivWithin θ s t ^ 2 + 2 * k / r t ^ 3 ∧
      HasDerivWithinAt (fun τ ↦ r τ ^ 2 * derivWithin θ s τ) 0 s t ∧
      r t ^ 2 * derivWithin θ s t = 2 * I₂ * Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) := by
  intro s r θ
  let omega := Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2))
  have hs_open : IsOpen s := isOpen_newtonCotesDomain I₂ c₁
  have hr_pos : ∀ τ ∈ s, 0 < r τ := fun τ hτ ↦ Real.sqrt_pos.2 hτ
  have hdr_eq : Set.EqOn (derivWithin r s) (fun τ ↦ I₂ / r τ) s := fun τ hτ ↦
    ((newtonCotes_polar_derivs (k := k) (θ₀ := θ₀) hτ).1.hasDerivWithinAt.derivWithin
      (hs_open.uniqueDiffOn τ hτ))
  have hdθ_eq : Set.EqOn (derivWithin θ s)
      (fun τ ↦ 2 * I₂ * omega / r τ ^ 2) s := fun τ hτ ↦
    ((newtonCotes_polar_derivs hτ).2.2.1.hasDerivWithinAt.derivWithin
      (hs_open.uniqueDiffOn τ hτ))
  have hr'' : derivWithin (derivWithin r s) s t = -I₂ ^ 2 / r t ^ 3 := by
    rw [derivWithin_congr hdr_eq (hdr_eq ht)]
    exact (newtonCotes_polar_derivs (k := k) (θ₀ := θ₀) ht).2.1.hasDerivWithinAt.derivWithin
      (hs_open.uniqueDiffOn t ht)
  have hω_nonneg : 0 ≤ -1 / 4 - k / (2 * I₂ ^ 2) := by
    have hI2_pos : 0 < I₂ ^ 2 := sq_pos_of_ne_zero hI₂
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hω_sq : omega ^ 2 = -1 / 4 - k / (2 * I₂ ^ 2) := Real.sq_sqrt hω_nonneg
  have hrt_ne : r t ≠ 0 := (hr_pos t ht).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hr'', hdθ_eq ht]
    calc -I₂ ^ 2 / r t ^ 3
        = (4 * I₂ ^ 2 * (-1 / 4 - k / (2 * I₂ ^ 2)) + 2 * k) / r t ^ 3 := by
          field_simp; ring
      _ = (4 * I₂ ^ 2 * omega ^ 2 + 2 * k) / r t ^ 3 := by
          rw [hω_sq]
      _ = r t * (2 * I₂ * omega / r t ^ 2) ^ 2 + 2 * k / r t ^ 3 := by
          field_simp; ring
  · have hconst : Set.EqOn (fun τ ↦ r τ ^ 2 * derivWithin θ s τ)
        (fun _ ↦ 2 * I₂ * omega) s := fun τ hτ ↦ by
      dsimp only
      rw [hdθ_eq hτ]
      have hτne : r τ ≠ 0 := (hr_pos τ hτ).ne'
      field_simp
    exact (hasDerivWithinAt_const t s _).congr hconst (hconst ht)
  · rw [hdθ_eq ht, mul_div_cancel₀ _ (pow_ne_zero 2 hrt_ne)]

/-- The explicit logarithmic spiral `newtonCotesCurve` (`eq.cons.pot11.2`) is a constrained
trajectory of `newtonCotesPotential k` (`eq.cons.pot11.1`) at `E₀ = 0`, with constant
`hvReducedLFI = I₂` and constant angular momentum squared `(x y' - y x')² + 2 k = -I₂²`. -/
theorem isConstrainedTrajectoryOn_newtonCotesCurve {I₂ c₁ k θ₀ : ℝ} (hI₂ : I₂ ≠ 0)
    (hk : k ≤ -I₂ ^ 2 / 2) :
    IsConstrainedTrajectoryOn (eucMetric2On eucPuncturedOpen) (newtonCotesPotential k) 0
      (newtonCotesCurve I₂ c₁ k θ₀) (newtonCotesDomain I₂ c₁) ∧
      (∀ t ∈ newtonCotesDomain I₂ c₁,
        hvReducedLFI eucPuncturedOpen 0 t (newtonCotesCurve I₂ c₁ k θ₀ t)
          (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (newtonCotesCurve I₂ c₁ k θ₀)
            (newtonCotesDomain I₂ c₁) t) = I₂) ∧
      (∀ t ∈ newtonCotesDomain I₂ c₁,
        ((newtonCotesCurve I₂ c₁ k θ₀ t).1 0 *
            (eucCoord (newtonCotesCurve I₂ c₁ k θ₀ t)
              (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (newtonCotesCurve I₂ c₁ k θ₀)
                (newtonCotesDomain I₂ c₁) t)) 1 -
          (newtonCotesCurve I₂ c₁ k θ₀ t).1 1 *
            (eucCoord (newtonCotesCurve I₂ c₁ k θ₀ t)
              (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (newtonCotesCurve I₂ c₁ k θ₀)
                (newtonCotesDomain I₂ c₁) t)) 0) ^ 2 + 2 * k = -I₂ ^ 2) := by
  let s := newtonCotesDomain I₂ c₁
  let r := newtonCotesRadius I₂ c₁
  let θ := newtonCotesAngle I₂ c₁ k θ₀
  let omega := Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2))
  have hs_open : IsOpen s := isOpen_newtonCotesDomain I₂ c₁
  have hω_nonneg : 0 ≤ -1 / 4 - k / (2 * I₂ ^ 2) := by
    have hI2_pos : 0 < I₂ ^ 2 := sq_pos_of_ne_zero hI₂
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hω_sq : omega ^ 2 = -1 / 4 - k / (2 * I₂ ^ 2) := Real.sq_sqrt hω_nonneg
  have hcomb : -I₂ ^ 2 - 4 * I₂ ^ 2 * omega ^ 2 = 2 * k := by
    rw [hω_sq]; field_simp; ring
  have hlin_c : ContDiffOn ℝ ∞ (fun τ ↦ 2 * I₂ * τ + c₁) s := by fun_prop
  have hr_c : ContDiffOn ℝ ∞ r s := fun τ hτ ↦
    (hlin_c.contDiffAt (hs_open.mem_nhds hτ)).sqrt (ne_of_gt hτ) |>.contDiffWithinAt
  have hθ_c : ContDiffOn ℝ ∞ θ s :=
    (contDiffOn_const.mul (hlin_c.log fun τ hτ ↦ ne_of_gt hτ)).add contDiffOn_const
  have hvec_c : ContDiffOn ℝ ∞ (newtonCotesVec I₂ c₁ k θ₀) s := by
    have heq : newtonCotesVec I₂ c₁ k θ₀ =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv ∘
          fun τ ↦ ![(r τ * Real.cos (θ τ)), (r τ * Real.sin (θ τ))] := rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · simpa using hr_c.mul hθ_c.cos
    · simpa using hr_c.mul hθ_c.sin
  have hγ_val : ContDiffOn ℝ 2 (fun τ ↦ (newtonCotesCurve I₂ c₁ k θ₀ τ).1) s := by
    refine (hvec_c.of_le (by simp)).congr fun τ hτ ↦ ?_
    rw [newtonCotesCurve]; split_ifs with hmem
    · rfl
    · exact False.elim (hmem hτ)
  have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2
      (newtonCotesCurve I₂ c₁ k θ₀) s :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff eucPuncturedOpen _ s).1
      (contMDiffOn_iff_contDiffOn.2 hγ_val)
  have hγ_md : ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (newtonCotesCurve I₂ c₁ k θ₀) s t :=
    hγ_C2.mdifferentiableOn (by decide)
  have hxy_val (τ : ℝ) (hτ : τ ∈ s) :
      (newtonCotesCurve I₂ c₁ k θ₀ τ).1 0 = r τ * Real.cos (θ τ) ∧
      (newtonCotesCurve I₂ c₁ k θ₀ τ).1 1 = r τ * Real.sin (θ τ) := by
    rw [newtonCotesCurve]; split_ifs with hmem
    · exact ⟨newtonCotesVec_apply_zero I₂ c₁ k θ₀ τ, newtonCotesVec_apply_one I₂ c₁ k θ₀ τ⟩
    · exact False.elim (hmem hτ)
  have hderivs (t : ℝ) (ht : t ∈ s) :
      let r' := I₂ / r t
      let r'' := -I₂ ^ 2 / r t ^ 3
      let θ' := 2 * I₂ * omega / r t ^ 2
      let θ'' := -4 * I₂ ^ 2 * omega / r t ^ 4
      HasDerivWithinAt (fun τ ↦ (newtonCotesCurve I₂ c₁ k θ₀ τ).1 0)
        (r' * Real.cos (θ t) - r t * Real.sin (θ t) * θ') s t ∧
      HasDerivWithinAt (fun τ ↦ (newtonCotesCurve I₂ c₁ k θ₀ τ).1 1)
        (r' * Real.sin (θ t) + r t * Real.cos (θ t) * θ') s t ∧
      HasDerivWithinAt (derivWithin (fun τ ↦ (newtonCotesCurve I₂ c₁ k θ₀ τ).1 0) s)
        ((r'' - r t * θ' ^ 2) * Real.cos (θ t) - (2 * r' * θ' + r t * θ'') * Real.sin (θ t))
        s t ∧
      HasDerivWithinAt (derivWithin (fun τ ↦ (newtonCotesCurve I₂ c₁ k θ₀ τ).1 1) s)
        ((r'' - r t * θ' ^ 2) * Real.sin (θ t) + (2 * r' * θ' + r t * θ'') * Real.cos (θ t))
        s t := by
    have hpd (τ : ℝ) (hτ : τ ∈ s) := newtonCotes_polar_derivs (k := k) (θ₀ := θ₀) hτ
    have hx1 (τ : ℝ) (hτ : τ ∈ s) : HasDerivWithinAt (fun u ↦ (newtonCotesCurve I₂ c₁ k θ₀ u).1 0)
        ((I₂ / r τ) * Real.cos (θ τ) - r τ * Real.sin (θ τ) * (2 * I₂ * omega / r τ ^ 2))
        s τ := by
      have hd := ((hpd τ hτ).1.hasDerivWithinAt (s := s)).mul
        ((hpd τ hτ).2.2.1.hasDerivWithinAt (s := s)).cos
      refine (hd.congr_of_eventuallyEq
        (Eventually.mono self_mem_nhdsWithin fun u hu ↦ (hxy_val u hu).1)
        (hxy_val τ hτ).1).congr_deriv (by ring)
    have hy1 (τ : ℝ) (hτ : τ ∈ s) : HasDerivWithinAt (fun u ↦ (newtonCotesCurve I₂ c₁ k θ₀ u).1 1)
        ((I₂ / r τ) * Real.sin (θ τ) + r τ * Real.cos (θ τ) * (2 * I₂ * omega / r τ ^ 2))
        s τ := by
      have hd := ((hpd τ hτ).1.hasDerivWithinAt (s := s)).mul
        ((hpd τ hτ).2.2.1.hasDerivWithinAt (s := s)).sin
      refine (hd.congr_of_eventuallyEq
        (Eventually.mono self_mem_nhdsWithin fun u hu ↦ (hxy_val u hu).2)
        (hxy_val τ hτ).2).congr_deriv (by ring)
    have hr_d := (hpd t ht).1.hasDerivWithinAt (s := s)
    have hr'_eq := (hpd t ht).2.1.hasDerivWithinAt (s := s)
    have hθ_d := (hpd t ht).2.2.1.hasDerivWithinAt (s := s)
    have hθ'_eq := (hpd t ht).2.2.2.hasDerivWithinAt (s := s)
    refine ⟨hx1 t ht, hy1 t ht, ?_, ?_⟩
    · have hdx2 := (hr'_eq.mul hθ_d.cos).sub ((hr_d.mul hθ_d.sin).mul hθ'_eq)
      refine (hdx2.congr (fun τ hτ ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply]
          rw [(hx1 τ hτ).derivWithin (hs_open.uniqueDiffOn τ hτ)])
        (by
          simp only [Pi.sub_apply, Pi.mul_apply]
          rw [(hx1 t ht).derivWithin (hs_open.uniqueDiffOn t ht)])).congr_deriv ?_
      dsimp only [r, θ, omega]
      simp only [Pi.mul_apply]; ring
    · have hdy2 := (hr'_eq.mul hθ_d.sin).add ((hr_d.mul hθ_d.cos).mul hθ'_eq)
      refine (hdy2.congr (fun τ hτ ↦ by
          simp only [Pi.add_apply, Pi.mul_apply]
          rw [(hy1 τ hτ).derivWithin (hs_open.uniqueDiffOn τ hτ)])
        (by
          simp only [Pi.add_apply, Pi.mul_apply]
          rw [(hy1 t ht).derivWithin (hs_open.uniqueDiffOn t ht)])).congr_deriv ?_
      dsimp only [r, θ, omega]
      simp only [Pi.mul_apply]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine isConservativeTrajectoryOn_eucMetric2On_iff.2
      ⟨hs_open.uniqueDiffOn, hγ_C2, fun t ht ↦ ?_⟩
    have hr_pos : 0 < r t := Real.sqrt_pos.2 ht
    have hrne : r t ≠ 0 := hr_pos.ne'
    have hcs := Real.sin_sq_add_cos_sq (θ t)
    have hxyz : (newtonCotesCurve I₂ c₁ k θ₀ t).1 0 ^ 2 +
        (newtonCotesCurve I₂ c₁ k θ₀ t).1 1 ^ 2 = r t ^ 2 := by
      rw [(hxy_val t ht).1, (hxy_val t ht).2]
      linear_combination r t ^ 2 * hcs
    obtain ⟨_, _, hx2, hy2⟩ := hderivs t ht
    rw [hx2.derivWithin (hs_open.uniqueDiffOn t ht), hy2.derivWithin (hs_open.uniqueDiffOn t ht),
      eucPartialDerivX_newtonCotesPotential, eucPartialDerivY_newtonCotesPotential, hxyz,
      (hxy_val t ht).1, (hxy_val t ht).2]
    have hrad : -I₂ ^ 2 / r t ^ 3 - r t * (2 * I₂ * omega / r t ^ 2) ^ 2 = 2 * k / r t ^ 3 := by
      calc -I₂ ^ 2 / r t ^ 3 - r t * (2 * I₂ * omega / r t ^ 2) ^ 2
          = (-I₂ ^ 2 - 4 * I₂ ^ 2 * omega ^ 2) / r t ^ 3 := by field_simp; ring
        _ = 2 * k / r t ^ 3 := by rw [hcomb]
    have hcr : 2 * (I₂ / r t) * (2 * I₂ * omega / r t ^ 2) +
        r t * (-4 * I₂ ^ 2 * omega / r t ^ 4) = 0 := by
      field_simp; ring
    rw [hrad, hcr]
    constructor <;> · field_simp; ring
  · intro t ht
    rw [totalEnergyAt_eucMetric2On_zero_iff (hγ_md t ht) (hs_open.uniqueDiffOn t ht),
      newtonCotesPotential_apply]
    obtain ⟨hx1, hy1, _, _⟩ := hderivs t ht
    rw [hx1.derivWithin (hs_open.uniqueDiffOn t ht), hy1.derivWithin (hs_open.uniqueDiffOn t ht)]
    have hr_pos : 0 < r t := Real.sqrt_pos.2 ht
    have hrne : r t ≠ 0 := hr_pos.ne'
    have hcs := Real.sin_sq_add_cos_sq (θ t)
    have hxyz : (newtonCotesCurve I₂ c₁ k θ₀ t).1 0 ^ 2 +
        (newtonCotesCurve I₂ c₁ k θ₀ t).1 1 ^ 2 = r t ^ 2 := by
      rw [(hxy_val t ht).1, (hxy_val t ht).2]
      linear_combination r t ^ 2 * hcs
    rw [hxyz]
    calc (I₂ / r t * Real.cos (θ t) - r t * Real.sin (θ t) * (2 * I₂ * omega / r t ^ 2)) ^ 2 +
          (I₂ / r t * Real.sin (θ t) + r t * Real.cos (θ t) * (2 * I₂ * omega / r t ^ 2)) ^ 2 +
          2 * (k / r t ^ 2)
        = (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) *
            (I₂ ^ 2 + 4 * I₂ ^ 2 * omega ^ 2) / r t ^ 2 + 2 * k / r t ^ 2 := by
          field_simp; ring
      _ = (I₂ ^ 2 + 4 * I₂ ^ 2 * omega ^ 2 + 2 * k) / r t ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, one_mul]; ring
      _ = 0 := by rw [show I₂ ^ 2 + 4 * I₂ ^ 2 * omega ^ 2 + 2 * k = 0 by linarith [hcomb],
          zero_div]
  · intro t ht
    obtain ⟨hx1, hy1, _, _⟩ := hderivs t ht
    rw [hvReducedLFI_apply,
      eucCoord_curveVelocityWithin_zero (hγ_md t ht) (hs_open.uniqueDiffOn t ht),
      eucCoord_curveVelocityWithin_one (hγ_md t ht) (hs_open.uniqueDiffOn t ht),
      hx1.derivWithin (hs_open.uniqueDiffOn t ht), hy1.derivWithin (hs_open.uniqueDiffOn t ht),
      zero_mul, add_zero, (hxy_val t ht).1, (hxy_val t ht).2]
    have hr_pos : 0 < r t := Real.sqrt_pos.2 ht
    have hrne : r t ≠ 0 := hr_pos.ne'
    have hcs := Real.sin_sq_add_cos_sq (θ t)
    have hcalc : r t * Real.cos (θ t) * (I₂ / r t * Real.cos (θ t) -
        r t * Real.sin (θ t) * (2 * I₂ * omega / r t ^ 2)) +
        r t * Real.sin (θ t) * (I₂ / r t * Real.sin (θ t) +
        r t * Real.cos (θ t) * (2 * I₂ * omega / r t ^ 2)) =
        I₂ * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by
      field_simp; ring
    rw [hcalc, hcs, mul_one]
  · intro t ht
    obtain ⟨hx1, hy1, _, _⟩ := hderivs t ht
    rw [eucCoord_curveVelocityWithin_zero (hγ_md t ht) (hs_open.uniqueDiffOn t ht),
      eucCoord_curveVelocityWithin_one (hγ_md t ht) (hs_open.uniqueDiffOn t ht),
      hx1.derivWithin (hs_open.uniqueDiffOn t ht), hy1.derivWithin (hs_open.uniqueDiffOn t ht),
      (hxy_val t ht).1, (hxy_val t ht).2]
    have hr_pos : 0 < r t := Real.sqrt_pos.2 ht
    have hrne : r t ≠ 0 := hr_pos.ne'
    have hcs := Real.sin_sq_add_cos_sq (θ t)
    have hang : r t * Real.cos (θ t) * (I₂ / r t * Real.sin (θ t) +
        r t * Real.cos (θ t) * (2 * I₂ * omega / r t ^ 2)) -
        r t * Real.sin (θ t) * (I₂ / r t * Real.cos (θ t) -
          r t * Real.sin (θ t) * (2 * I₂ * omega / r t ^ 2)) =
        2 * I₂ * omega * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by
      field_simp; ring
    rw [hang, hcs, mul_one]
    have hsq : (2 * I₂ * omega) ^ 2 + 2 * k = 4 * I₂ ^ 2 * omega ^ 2 + 2 * k := by ring
    rw [hsq, hω_sq]
    field_simp; ring

/-- Orbit equation `r = A e^{B θ}` (`eq.cons.pot11.3`) for the logarithmic spiral `eq.cons.pot11.2`
with `B = 1 / √(-1 - 2 k / I₂²)` and `A = e^{-B θ₀}`. -/
theorem newtonCotes_orbit_eq_exp {I₂ c₁ k θ₀ t : ℝ} (hI₂ : I₂ ≠ 0) (hk : k < -I₂ ^ 2 / 2)
    (ht : t ∈ newtonCotesDomain I₂ c₁) :
    let B := (Real.sqrt (-1 - 2 * k / I₂ ^ 2))⁻¹
    let A := Real.exp (-B * θ₀)
    0 < B ∧ 0 < A ∧
      newtonCotesRadius I₂ c₁ t = A * Real.exp (B * newtonCotesAngle I₂ c₁ k θ₀ t) := by
  intro B A
  have hI2_pos : 0 < I₂ ^ 2 := sq_pos_of_ne_zero hI₂
  have hrad_pos : 0 < -1 - 2 * k / I₂ ^ 2 := by
    rw [sub_pos, div_lt_iff₀ hI2_pos]; linarith
  have hB_pos : 0 < B := inv_pos.mpr (Real.sqrt_pos.2 hrad_pos)
  have hA_pos : 0 < A := Real.exp_pos _
  refine ⟨hB_pos, hA_pos, ?_⟩
  have hω_eq : Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) =
      (1 / 2 : ℝ) * Real.sqrt (-1 - 2 * k / I₂ ^ 2) := by
    rw [show -1 / 4 - k / (2 * I₂ ^ 2) = (1 / 2 : ℝ) ^ 2 * (-1 - 2 * k / I₂ ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hprod : B * Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) = 1 / 2 := by
    rw [hω_eq, show B * ((1 / 2 : ℝ) * Real.sqrt (-1 - 2 * k / I₂ ^ 2)) =
      (1 / 2 : ℝ) * (B * Real.sqrt (-1 - 2 * k / I₂ ^ 2)) by ring,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hrad_pos).ne', mul_one]
  have hr_eq : newtonCotesRadius I₂ c₁ t =
      Real.exp ((1 / 2 : ℝ) * Real.log (2 * I₂ * t + c₁)) := by
    rw [newtonCotesRadius, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
  rw [hr_eq, newtonCotesAngle, ← Real.exp_add]
  congr 1
  calc (1 / 2 : ℝ) * Real.log (2 * I₂ * t + c₁)
      = (B * Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2))) * Real.log (2 * I₂ * t + c₁) := by rw [hprod]
    _ = -B * θ₀ +
        B * (Real.sqrt (-1 / 4 - k / (2 * I₂ ^ 2)) * Real.log (2 * I₂ * t + c₁) + θ₀) := by
      ring

/-- Opposite-orientation spiral `r = A e^{-B θ₋}` with negative exponent `-B < 0`. -/
theorem newtonCotes_orbit_neg_eq_exp {I₂ c₁ k θ₀ t : ℝ} (hI₂ : I₂ ≠ 0) (hk : k < -I₂ ^ 2 / 2)
    (ht : t ∈ newtonCotesDomain I₂ c₁) :
    let B := -(Real.sqrt (-1 - 2 * k / I₂ ^ 2))⁻¹
    let A := Real.exp (-B * θ₀)
    B < 0 ∧ 0 < A ∧
      newtonCotesRadius I₂ c₁ t = A * Real.exp (B * newtonCotesAngleNeg I₂ c₁ k θ₀ t) := by
  intro B A
  have hpos := newtonCotes_orbit_eq_exp (c₁ := c₁) (θ₀ := -θ₀) hI₂ hk ht
  refine ⟨neg_lt_zero.mpr hpos.1, Real.exp_pos _, ?_⟩
  have heq : B * newtonCotesAngleNeg I₂ c₁ k θ₀ t =
      (Real.sqrt (-1 - 2 * k / I₂ ^ 2))⁻¹ * newtonCotesAngle I₂ c₁ k (-θ₀) t := by
    simp only [B, newtonCotesAngleNeg, newtonCotesAngle]; ring
  have hA : -B * θ₀ = -(Real.sqrt (-1 - 2 * k / I₂ ^ 2))⁻¹ * (-θ₀) := by simp only [B]; ring
  rw [hpos.2.2]
  simp only [A, heq, hA]

/-- Outward monotonicity of `r(θ) = A e^{B θ}` for `A > 0` and `B > 0`. -/
theorem logarithmicSpiral_strictMono_of_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictMono (fun θ : ℝ ↦ A * Real.exp (B * θ)) := fun _ _ hθ ↦
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hθ hB)) hA

/-- Inward monotonicity of `r(θ) = A e^{B θ}` for `A > 0` and `B < 0`. -/
theorem logarithmicSpiral_strictAnti_of_neg {A B : ℝ} (hA : 0 < A) (hB : B < 0) :
    StrictAnti (fun θ : ℝ ↦ A * Real.exp (B * θ)) := fun _ _ hθ ↦
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hθ hB)) hA

/-- Non-vacuity witness for the Newton--Cotes logarithmic spiral (`k = -1, I₂ = 1, c₁ = 1, θ₀ = 0`).
-/
theorem nonvacuous_newtonCotes_logarithmicSpiral :
    ∃ (k I₂ c₁ θ₀ : ℝ), I₂ ≠ 0 ∧ k < -I₂ ^ 2 / 2 ∧ (0 : ℝ) ∈ newtonCotesDomain I₂ c₁ ∧
      IsConstrainedTrajectoryOn (eucMetric2On eucPuncturedOpen) (newtonCotesPotential k) 0
        (newtonCotesCurve I₂ c₁ k θ₀) (newtonCotesDomain I₂ c₁) := by
  refine ⟨-1, 1, 1, 0, one_ne_zero, by norm_num, by simp [newtonCotesDomain],
    (isConstrainedTrajectoryOn_newtonCotesCurve one_ne_zero (by norm_num)).1⟩

end HomotheticCase

end Papers.arxiv_2209_04700
