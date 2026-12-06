module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. Vestal, Z. E. Musielak, "Null
   Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities",
   arXiv:2210.08144 (v1), https://arxiv.org/abs/2210.08144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complex One-Dimensional Variational Calculus and Exponential Forcing

Complex 1D Euler–Lagrange calculus for `L : ℂ × ℂ × ℝ → ℂ` and `Φ : ℂ × ℝ → ℂ`, energy gauge
modifications, and Table 1 Row 4 exponential forcing `F(t) = F₀ e^{it}` with real/imaginary
projections. Proved under standard Lean axioms.

## Main declarations

* `partialPosC`, `partialTimeC`, `lagrangianVelDerivC`, `lagrangianPosDerivC`,
  `lagrangianMomentumC`, `eulerLagrange1DC`, `totalTimeDerivC`, `energyFunctionC`,
  `energyGaugeTermC`, `stdHarmonicLagrangianC` (`Papers.arxiv_2210_08144`).
* `partialPosC_partialTimeC_eq_partialTimeC_partialPosC`, `eulerLagrange1DC_add`,
  `eulerLagrange1DC_sub`, `eulerLagrange1DC_totalTimeDerivC_eq_zero`,
  `eulerLagrange1DC_stdHarmonicLagrangianC`, `eulerLagrange1DC_modified_stdHarmonicC`.
* `expForceGaugeC`, `expForceNullLagC`, `expForceResonantSolC`, `totalTimeDerivC_expForceGaugeC`,
  `eulerLagrange1DC_expForceNullLagC`, `eulerLagrange1DC_modified_expForceC`,
  `eulerLagrange1DC_modified_expForceC_resonant`, `re_expForce_ofReal`, `im_expForce_ofReal`,
  `eulerLagrange1D_re_expForce_eq_zero`, `eulerLagrange1D_im_expForce_eq_zero`.

## Source correspondence

Table 1, Row 4 (`F(t) = F_0 e^{i t}`, `\Phi_1(x, t) = -i x F_0 e^{i t}`, `\Phi_2 = 0`)
of `JPA_vm.tex`, projecting to Rows 1 (`F_0 \cos t`) and 6
(`E_0 \sin t`).

## Formalization Notes

None.
-/

@[expose] public section
open Filter Topology
namespace Papers.arxiv_2210_08144

/-! ### 1. Complex 1D Euler–Lagrange Operator and Gauge Calculus -/
section ComplexEulerLagrange

/-- Complex position partial derivative `∂_q Φ(q, t)` of `Φ : ℂ × ℝ → ℂ`. -/
noncomputable def partialPosC (Φ : ℂ × ℝ → ℂ) (q : ℂ) (t : ℝ) : ℂ := deriv (fun z ↦ Φ (z, t)) q
/-- Real time partial derivative `∂_t Φ(q, t)` of `Φ : ℂ × ℝ → ℂ`. -/
noncomputable def partialTimeC (Φ : ℂ × ℝ → ℂ) (q : ℂ) (t : ℝ) : ℂ := deriv (fun s ↦ Φ (q, s)) t
/-- Complex velocity partial derivative `∂_v L(v, q, t)` of `L : ℂ × ℂ × ℝ → ℂ`. -/
noncomputable def lagrangianVelDerivC (L : ℂ × ℂ × ℝ → ℂ) (v q : ℂ) (t : ℝ) : ℂ :=
  deriv (fun w ↦ L (w, q, t)) v
/-- Complex position partial derivative `∂_q L(v, q, t)` of `L : ℂ × ℂ × ℝ → ℂ`. -/
noncomputable def lagrangianPosDerivC (L : ℂ × ℂ × ℝ → ℂ) (v q : ℂ) (t : ℝ) : ℂ :=
  deriv (fun z ↦ L (v, z, t)) q
/-- Canonical complex momentum `∂_v L(x'(t), x(t), t)` along `x : ℝ → ℂ`. -/
noncomputable def lagrangianMomentumC (L : ℂ × ℂ × ℝ → ℂ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  lagrangianVelDerivC L (deriv x t) (x t) t
/-- Pointwise 1D complex Euler–Lagrange operator `d/dt (∂_v L(x', x, t)) - ∂_q L(x', x, t)`. -/
noncomputable def eulerLagrange1DC (L : ℂ × ℂ × ℝ → ℂ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (lagrangianMomentumC L x) t - lagrangianPosDerivC L (deriv x t) (x t) t
/-- Total time derivative `∂_q Φ(q, t) * v + ∂_t Φ(q, t)` of `Φ : ℂ × ℝ → ℂ`. -/
noncomputable def totalTimeDerivC (Φ : ℂ × ℝ → ℂ) (v q : ℂ) (t : ℝ) : ℂ :=
  partialPosC Φ q t * v + partialTimeC Φ q t
/-- Energy function `v * ∂_v L(v, q, t) - L(v, q, t)` of `L : ℂ × ℂ × ℝ → ℂ`. -/
noncomputable def energyFunctionC (L : ℂ × ℂ × ℝ → ℂ) (v q : ℂ) (t : ℝ) : ℂ :=
  v * lagrangianVelDerivC L v q t - L (v, q, t)
/-- Energy gauge term `E_n(v, q, t) = -∂_t Φ(q, t)` associated with gauge function `Φ`. -/
noncomputable def energyGaugeTermC (Φ : ℂ × ℝ → ℂ) : ℂ × ℂ × ℝ → ℂ :=
  fun (_, q, t) ↦ -partialTimeC Φ q t
/-- Standard complex harmonic oscillator Lagrangian `v^2 / 2 - q^2 / 2`. -/
noncomputable def stdHarmonicLagrangianC (v q : ℂ) : ℂ := v ^ 2 / 2 - q ^ 2 / 2

variable (c : ℂ) (Φ : ℂ × ℝ → ℂ) (L : ℂ × ℂ × ℝ → ℂ) (U : ℂ × ℝ → ℂ)
  (x : ℝ → ℂ) (v q : ℂ) (t : ℝ)

/-- Definitional unfolding of `partialPosC`. -/
theorem partialPosC_def : partialPosC Φ q t = deriv (fun z ↦ Φ (z, t)) q := rfl
/-- Definitional unfolding of `partialTimeC`. -/
theorem partialTimeC_def : partialTimeC Φ q t = deriv (fun s ↦ Φ (q, s)) t := rfl
/-- Definitional unfolding of `lagrangianVelDerivC`. -/
theorem lagrangianVelDerivC_def :
    lagrangianVelDerivC L v q t = deriv (fun w ↦ L (w, q, t)) v := rfl
/-- Definitional unfolding of `lagrangianPosDerivC`. -/
theorem lagrangianPosDerivC_def :
    lagrangianPosDerivC L v q t = deriv (fun z ↦ L (v, z, t)) q := rfl
/-- Definitional unfolding of `lagrangianMomentumC`. -/
theorem lagrangianMomentumC_def :
    lagrangianMomentumC L x t = lagrangianVelDerivC L (deriv x t) (x t) t := rfl
/-- Definitional unfolding of `eulerLagrange1DC`. -/
theorem eulerLagrange1DC_def : eulerLagrange1DC L x t =
    deriv (lagrangianMomentumC L x) t - lagrangianPosDerivC L (deriv x t) (x t) t := rfl
/-- Definitional unfolding of `totalTimeDerivC`. -/
theorem totalTimeDerivC_def :
    totalTimeDerivC Φ v q t = partialPosC Φ q t * v + partialTimeC Φ q t := rfl
/-- Definitional unfolding of `energyFunctionC`. -/
theorem energyFunctionC_def :
    energyFunctionC L v q t = v * lagrangianVelDerivC L v q t - L (v, q, t) := rfl
/-- Definitional unfolding of `energyGaugeTermC`. -/
theorem energyGaugeTermC_def : energyGaugeTermC Φ = fun (_, q, t) ↦ -partialTimeC Φ q t := rfl
/-- Definitional unfolding of `stdHarmonicLagrangianC`. -/
theorem stdHarmonicLagrangianC_def : stdHarmonicLagrangianC v q = v ^ 2 / 2 - q ^ 2 / 2 := rfl

/-- Constant gauge functions have zero `partialPosC`. -/
@[simp] theorem partialPosC_const : partialPosC (fun _ ↦ c) q t = 0 := deriv_const q c
/-- Zero gauge function has zero `partialPosC`. -/
@[simp, grind =] theorem partialPosC_zero : partialPosC 0 q t = 0 := deriv_const q 0
/-- Negation rule for `partialPosC`. -/
@[simp] theorem partialPosC_neg : partialPosC (fun p ↦ -Φ p) q t = -partialPosC Φ q t := deriv.neg
/-- Scaling rule for `partialPosC`. -/
@[simp] theorem partialPosC_const_smul :
    partialPosC (fun p ↦ c * Φ p) q t = c * partialPosC Φ q t := deriv_const_mul_field c
/-- Constant gauge functions have zero `partialTimeC`. -/
@[simp] theorem partialTimeC_const : partialTimeC (fun _ ↦ c) q t = 0 := deriv_const t c
/-- Zero gauge function has zero `partialTimeC`. -/
@[simp, grind =] theorem partialTimeC_zero : partialTimeC 0 q t = 0 := deriv_const t 0
/-- Negation rule for `partialTimeC`. -/
@[simp] theorem partialTimeC_neg :
    partialTimeC (fun p ↦ -Φ p) q t = -partialTimeC Φ q t := deriv.neg
/-- Scaling rule for `partialTimeC`. -/
@[simp] theorem partialTimeC_const_smul :
    partialTimeC (fun p ↦ c * Φ p) q t = c * partialTimeC Φ q t := deriv_const_mul_field c
/-- Constant Lagrangians have zero `lagrangianVelDerivC`. -/
@[simp] theorem lagrangianVelDerivC_const : lagrangianVelDerivC (fun _ ↦ c) v q t = 0 :=
  deriv_const v c
/-- Zero Lagrangian has zero `lagrangianVelDerivC`. -/
@[simp, grind =] theorem lagrangianVelDerivC_zero : lagrangianVelDerivC 0 v q t = 0 :=
  deriv_const v 0
/-- Velocity-independent Lagrangians have zero `lagrangianVelDerivC`. -/
@[simp] theorem lagrangianVelDerivC_posOnly :
    lagrangianVelDerivC (fun (_, z, s) ↦ U (z, s)) v q t = 0 := by simp [lagrangianVelDerivC_def]
/-- Negation rule for `lagrangianVelDerivC`. -/
@[simp] theorem lagrangianVelDerivC_neg :
    lagrangianVelDerivC (fun p ↦ -L p) v q t = -lagrangianVelDerivC L v q t := deriv.neg
/-- Scaling rule for `lagrangianVelDerivC`. -/
@[simp] theorem lagrangianVelDerivC_const_smul :
    lagrangianVelDerivC (fun p ↦ c * L p) v q t = c * lagrangianVelDerivC L v q t :=
  deriv_const_mul_field c
/-- Velocity derivative of `totalTimeDerivC Φ` equals `partialPosC Φ`. -/
@[simp] theorem lagrangianVelDerivC_totalTimeDerivC :
    lagrangianVelDerivC (fun (w, z, s) ↦ totalTimeDerivC Φ w z s) v q t = partialPosC Φ q t := by
  simp [lagrangianVelDerivC_def, totalTimeDerivC_def]
/-- Constant Lagrangians have zero `lagrangianPosDerivC`. -/
@[simp] theorem lagrangianPosDerivC_const : lagrangianPosDerivC (fun _ ↦ c) v q t = 0 :=
  deriv_const q c
/-- Zero Lagrangian has zero `lagrangianPosDerivC`. -/
@[simp, grind =] theorem lagrangianPosDerivC_zero : lagrangianPosDerivC 0 v q t = 0 :=
  deriv_const q 0
/-- Position derivative of a velocity-independent Lagrangian reduces to `partialPosC`. -/
@[simp] theorem lagrangianPosDerivC_posOnly :
    lagrangianPosDerivC (fun (_, z, s) ↦ U (z, s)) v q t = partialPosC U q t := rfl
/-- Negation rule for `lagrangianPosDerivC`. -/
@[simp] theorem lagrangianPosDerivC_neg :
    lagrangianPosDerivC (fun p ↦ -L p) v q t = -lagrangianPosDerivC L v q t := deriv.neg
/-- Scaling rule for `lagrangianPosDerivC`. -/
@[simp] theorem lagrangianPosDerivC_const_smul :
    lagrangianPosDerivC (fun p ↦ c * L p) v q t = c * lagrangianPosDerivC L v q t :=
  deriv_const_mul_field c
/-- Zero Lagrangian has zero `lagrangianMomentumC`. -/
@[simp, grind =] theorem lagrangianMomentumC_zero : lagrangianMomentumC 0 x t = 0 :=
  deriv_const (deriv x t) 0
/-- Canonical momentum of `totalTimeDerivC Φ` equals `partialPosC Φ (x t) t`. -/
@[simp] theorem lagrangianMomentumC_totalTimeDerivC :
    lagrangianMomentumC (fun (w, z, s) ↦ totalTimeDerivC Φ w z s) x t = partialPosC Φ (x t) t :=
  lagrangianVelDerivC_totalTimeDerivC Φ (deriv x t) (x t) t
/-- Constant Lagrangians have zero `eulerLagrange1DC`. -/
@[simp] theorem eulerLagrange1DC_const : eulerLagrange1DC (fun _ ↦ c) x t = 0 := by
  simp [eulerLagrange1DC_def, show lagrangianMomentumC (fun _ ↦ c) x = 0 from
    funext fun _ ↦ lagrangianVelDerivC_const c ..]
/-- Zero Lagrangian has zero `eulerLagrange1DC`. -/
@[simp, grind =] theorem eulerLagrange1DC_zero : eulerLagrange1DC 0 x t = 0 := by
  simp [eulerLagrange1DC_def, funext (lagrangianMomentumC_zero x)]
/-- Euler–Lagrange operator on a velocity-independent Lagrangian equals `-∂_q U`. -/
@[simp] theorem eulerLagrange1DC_posOnly_eq_neg_partialPosC :
    eulerLagrange1DC (fun (_, z, s) ↦ U (z, s)) x t = -partialPosC U (x t) t := by
  simp [eulerLagrange1DC_def, show lagrangianMomentumC (fun (_, z, s) ↦ U (z, s)) x = 0 from
    funext fun _ ↦ lagrangianVelDerivC_posOnly U ..]
/-- Negation rule for `eulerLagrange1DC`. -/
@[simp] theorem eulerLagrange1DC_neg :
    eulerLagrange1DC (fun p ↦ -L p) x t = -eulerLagrange1DC L x t := by
  rw [eulerLagrange1DC_def, show lagrangianMomentumC (fun p ↦ -L p) x = -lagrangianMomentumC L x
    from funext fun _ ↦ lagrangianVelDerivC_neg .., deriv.neg, lagrangianPosDerivC_neg,
    eulerLagrange1DC_def]; ring
/-- Scaling rule for `eulerLagrange1DC`. -/
@[simp] theorem eulerLagrange1DC_const_smul :
    eulerLagrange1DC (fun p ↦ c * L p) x t = c * eulerLagrange1DC L x t := by
  rw [eulerLagrange1DC_def, show lagrangianMomentumC (fun p ↦ c * L p) x =
    fun s ↦ c * lagrangianMomentumC L x s from funext fun _ ↦ lagrangianVelDerivC_const_smul ..,
    deriv_const_mul_field, lagrangianPosDerivC_const_smul, eulerLagrange1DC_def]; ring
/-- Constant gauge functions have zero `totalTimeDerivC`. -/
@[simp] theorem totalTimeDerivC_const : totalTimeDerivC (fun _ ↦ c) v q t = 0 := by
  simp [totalTimeDerivC_def]
/-- Zero gauge function has zero `totalTimeDerivC`. -/
@[simp, grind =] theorem totalTimeDerivC_zero : totalTimeDerivC 0 v q t = 0 := by
  simp [totalTimeDerivC_def]
/-- Negation rule for `totalTimeDerivC`. -/
@[simp] theorem totalTimeDerivC_neg :
    totalTimeDerivC (fun p ↦ -Φ p) v q t = -totalTimeDerivC Φ v q t := by
  simp [totalTimeDerivC_def]; ring
/-- Scaling rule for `totalTimeDerivC`. -/
@[simp] theorem totalTimeDerivC_const_smul :
    totalTimeDerivC (fun p ↦ c * Φ p) v q t = c * totalTimeDerivC Φ v q t := by
  simp [totalTimeDerivC_def]; ring
/-- Evaluation of `energyGaugeTermC` at `(v, q, t)`. -/
@[simp] theorem energyGaugeTermC_apply : energyGaugeTermC Φ (v, q, t) = -partialTimeC Φ q t := rfl
/-- Zero gauge function has zero `energyGaugeTermC`. -/
@[simp, grind =] theorem energyGaugeTermC_zero : energyGaugeTermC 0 = 0 := by ext ⟨_, q, t⟩; simp
/-- Energy function of the zero Lagrangian is `0`. -/
@[simp, grind =] theorem energyFunctionC_zero : energyFunctionC 0 v q t = 0 := by
  simp [energyFunctionC_def]
/-- Energy function of a complex total time derivative `dΦ/dt` equals `-∂_t Φ(q, t)`. -/
@[simp] theorem energyFunctionC_totalTimeDerivC :
    energyFunctionC (fun (w, z, s) ↦ totalTimeDerivC Φ w z s) v q t = -partialTimeC Φ q t := by
  rw [energyFunctionC_def, lagrangianVelDerivC_totalTimeDerivC]; dsimp only
  rw [totalTimeDerivC_def]; ring
/-- Velocity derivative of `stdHarmonicLagrangianC` is `v`. -/
@[simp] theorem lagrangianVelDerivC_stdHarmonicLagrangianC :
    lagrangianVelDerivC (fun (w, z, _) ↦ stdHarmonicLagrangianC w z) v q t = v :=
  (show HasDerivAt (fun w : ℂ ↦ stdHarmonicLagrangianC w q) v v by
    simpa [stdHarmonicLagrangianC_def] using
      ((hasDerivAt_pow 2 v).div_const 2).sub_const (q ^ 2 / 2)).deriv
/-- Position derivative of `stdHarmonicLagrangianC` is `-q`. -/
@[simp] theorem lagrangianPosDerivC_stdHarmonicLagrangianC :
    lagrangianPosDerivC (fun (w, z, _) ↦ stdHarmonicLagrangianC w z) v q t = -q :=
  (show HasDerivAt (fun z : ℂ ↦ stdHarmonicLagrangianC v z) (-q) q by
    simpa [stdHarmonicLagrangianC_def] using
      (hasDerivAt_const q (v ^ 2 / 2)).fun_sub ((hasDerivAt_pow 2 q).div_const 2)).deriv
/-- Canonical momentum of `stdHarmonicLagrangianC` is `deriv x t`. -/
@[simp] theorem lagrangianMomentumC_stdHarmonicLagrangianC :
    lagrangianMomentumC (fun (w, z, _) ↦ stdHarmonicLagrangianC w z) x t = deriv x t :=
  lagrangianVelDerivC_stdHarmonicLagrangianC (deriv x t) (x t) t
/-- Energy function of `stdHarmonicLagrangianC` is `v^2 / 2 + q^2 / 2`. -/
@[simp] theorem energyFunctionC_stdHarmonicLagrangianC :
    energyFunctionC (fun (w, z, _) ↦ stdHarmonicLagrangianC w z) v q t = v ^ 2 / 2 + q ^ 2 / 2 := by
  rw [energyFunctionC_def, lagrangianVelDerivC_stdHarmonicLagrangianC]; dsimp only
  rw [stdHarmonicLagrangianC_def]; ring

end ComplexEulerLagrange

/-! ### 2. Complex Variational Identities, Mixed Partials, and Null Lagrangians -/
section ComplexVariationalTheorems

private lemma hasDerivAt_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma partialPosC_and_CR {Φ : ℂ × ℝ → ℂ} {q : ℂ} {s : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (q, s)) (hhol : DifferentiableAt ℂ (fun z : ℂ ↦ Φ (z, s)) q) :
    partialPosC Φ q s = fderiv ℝ Φ (q, s) (1, 0) ∧
      fderiv ℝ Φ (q, s) (Complex.I, 0) = Complex.I * fderiv ℝ Φ (q, s) (1, 0) := by
  have hu := hhol.hasDerivAt.complexToReal_fderiv.unique (hΦ.hasFDerivAt.comp q
    ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const (𝕜 := ℝ) s q)))
  have h1 : partialPosC Φ q s = fderiv ℝ Φ (q, s) (1, 0) := by
    simpa [partialPosC_def] using congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f 1) hu
  refine ⟨h1, ?_⟩
  rw [← h1, partialPosC_def]
  simpa [mul_comm] using congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f Complex.I) hu.symm

private lemma partialPosC_nhds_fderiv {Φ : ℂ × ℝ → ℂ} {q : ℂ} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 Φ (q, t))
    (hhol : ∀ᶠ p : ℂ × ℝ in 𝓝 (q, t), DifferentiableAt ℂ (fun z : ℂ ↦ Φ (z, p.2)) p.1) :
    (∀ᶠ p in 𝓝 (q, t), DifferentiableAt ℝ Φ p) ∧
      ((fun s ↦ partialPosC Φ q s) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ Φ (q, s) (1, 0)) ∧
      ((fun z ↦ partialPosC Φ z t) =ᶠ[𝓝 q] fun z ↦ fderiv ℝ Φ (z, t) (1, 0)) := by
  have hd : ∀ᶠ p in 𝓝 (q, t), DifferentiableAt ℝ Φ p :=
    ((hc2.of_le one_le_two).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  exact ⟨hd, ((continuousAt_const.prodMk continuousAt_id).eventually (hd.and hhol)).mono
      fun _ hs ↦ (partialPosC_and_CR hs.1 hs.2).1,
    ((continuousAt_id.prodMk continuousAt_const).eventually (hd.and hhol)).mono
      fun _ hz ↦ (partialPosC_and_CR hz.1 hz.2).1⟩

private lemma mixed_partial_helper {Φ : ℂ × ℝ → ℂ} {q : ℂ} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 Φ (q, t))
    (hhol : ∀ᶠ p : ℂ × ℝ in 𝓝 (q, t), DifferentiableAt ℂ (fun z : ℂ ↦ Φ (z, p.2)) p.1) :
    HasDerivAt (fun z ↦ partialTimeC Φ z t) (fderiv ℝ (fderiv ℝ Φ) (q, t) (0, 1) (1, 0)) q ∧
      HasDerivAt (fun s ↦ partialPosC Φ q s) (fderiv ℝ (fderiv ℝ Φ) (q, t) (0, 1) (1, 0)) t ∧
      HasFDerivAt (fun p ↦ fderiv ℝ Φ p (1, 0))
        ((fderiv ℝ (fderiv ℝ Φ) (q, t)).flip (1, 0)) (q, t) := by
  obtain ⟨hd_ev, h_ev_t, _⟩ := partialPosC_nhds_fderiv hc2 hhol
  set D2 := fderiv ℝ (fderiv ℝ Φ) (q, t)
  have hfev : ∀ v : ℂ × ℝ, HasFDerivAt (fun p ↦ fderiv ℝ Φ p v) (D2.flip v) (q, t) := fun v ↦ by
    simpa using ((hc2.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const v (q, t))
  have hs : ∀ v : ℂ × ℝ, HasDerivAt (fun s ↦ fderiv ℝ Φ (q, s) v) (D2 (0, 1) v) t := fun v ↦
    (hfev v).comp_hasDerivAt t (hasDerivAt_pair (hasDerivAt_const t q) (hasDerivAt_id t))
  have hIc : D2 (0, 1) (Complex.I, 0) = Complex.I * D2 (0, 1) (1, 0) := by
    have hCR : (fun s ↦ fderiv ℝ Φ (q, s) (Complex.I, 0)) =ᶠ[𝓝 t]
        fun s ↦ Complex.I * fderiv ℝ Φ (q, s) (1, 0) :=
      ((continuousAt_const.prodMk continuousAt_id).eventually (hd_ev.and hhol)).mono
        fun _ h ↦ (partialPosC_and_CR h.1 h.2).2
    rw [← (hs (Complex.I, 0)).deriv, hCR.deriv_eq, ((hs (1, 0)).const_mul Complex.I).deriv]
  have h_ceq : (D2.flip (0, 1)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) =
      (D2 (0, 1) (1, 0) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
    ext1 w
    have hw : (w, (0 : ℝ)) = w.re • ((1 : ℂ), (0 : ℝ)) + w.im • (Complex.I, (0 : ℝ)) := by
      ext <;> simp [Complex.re_add_im]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply, Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, zero_apply, smul_eq_mul]
    rw [hc2.isSymmSndFDerivAt (by simp) (w, 0) (0, 1), hw, map_add, map_smul, map_smul, hIc]
    simp only [Complex.real_smul]
    rw [show (w.re : ℂ) * D2 (0, 1) (1, 0) + (w.im : ℂ) * (Complex.I * D2 (0, 1) (1, 0)) =
      D2 (0, 1) (1, 0) * ((w.re : ℂ) + w.im * Complex.I) by ring, Complex.re_add_im]
  have h_q := (hfev (0, 1)).comp q ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) t q))
  refine ⟨((hasFDerivAt_of_restrictScalars ℝ h_q h_ceq.symm).hasDerivAt.congr_deriv
      (by simp)).congr_of_eventuallyEq (((continuousAt_id.prodMk continuousAt_const).eventually
      hd_ev).mono fun z hz ↦ (hz.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair
      (hasDerivAt_const t z) (hasDerivAt_id t))).deriv),
    (hs (1, 0)).congr_of_eventuallyEq h_ev_t, hfev (1, 0)⟩

/-- Symmetry of mixed `ℂ`-position and `ℝ`-time partial derivatives, together with
`ℂ`-differentiability of `q ↦ ∂_t Φ(q, t)` at `(q, t)`. -/
theorem partialPosC_partialTimeC_eq_partialTimeC_partialPosC {Φ : ℂ × ℝ → ℂ} {q : ℂ} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 Φ (q, t))
    (hhol : ∀ᶠ p : ℂ × ℝ in 𝓝 (q, t), DifferentiableAt ℂ (fun z : ℂ ↦ Φ (z, p.2)) p.1) :
    DifferentiableAt ℂ (fun z ↦ partialTimeC Φ z t) q ∧
      partialPosC (fun p ↦ partialTimeC Φ p.1 p.2) q t =
        partialTimeC (fun p ↦ partialPosC Φ p.1 p.2) q t := by
  obtain ⟨hq, ht, _⟩ := mixed_partial_helper hc2 hhol
  exact ⟨hq.differentiableAt,
    by rw [partialPosC_def, partialTimeC_def]; exact hq.deriv.trans ht.deriv.symm⟩

private lemma differentiableAt_lagrangianMomentumC {L : ℂ × ℂ × ℝ → ℂ} {x : ℝ → ℂ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t)) (hLv : ∀ᶠ p in 𝓝 (deriv x t, x t, t),
      DifferentiableAt ℂ (fun w ↦ L (w, p.2.1, p.2.2)) p.1)
    (hx : ContDiffAt ℝ 2 x t) : DifferentiableAt ℝ (lagrangianMomentumC L x) t := by
  have hjet : ContDiffAt ℝ 1 (fun s ↦ (deriv x s, x s, s)) t :=
    (hx.derivWithin (m := 1) le_rfl).prodMk ((hx.of_le one_le_two).prodMk contDiffAt_id)
  have hm_ev : lagrangianMomentumC L x =ᶠ[𝓝 t]
      (fun p ↦ fderiv ℝ L p (1, (0 : ℂ × ℝ))) ∘ fun s ↦ (deriv x s, x s, s) := by
    filter_upwards [hjet.continuousAt.eventually
      ((((hL.of_le one_le_two).eventually (by simp)).mono
        fun _ h ↦ h.differentiableAt one_ne_zero).and hLv)] with s hs
    have hu := hs.2.hasDerivAt.complexToReal_fderiv.unique (hs.1.hasFDerivAt.comp (deriv x s)
      ((hasFDerivAt_id (𝕜 := ℝ) (deriv x s)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (x s, s) _)))
    simpa [lagrangianMomentumC_def, lagrangianVelDerivC_def] using
      congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f 1) hu
  exact ((((hL.fderiv_right le_rfl).clm_apply contDiffAt_const).comp t hjet).differentiableAt
    one_ne_zero).congr_of_eventuallyEq hm_ev

/-- Pointwise additivity of `eulerLagrange1DC` for `C²` complex Lagrangians holomorphic in the
velocity and position slices at `(x' t, x t, t)`. -/
theorem eulerLagrange1DC_add {L₁ L₂ : ℂ × ℂ × ℝ → ℂ} {x : ℝ → ℂ} {t : ℝ}
    (hL₁ : ContDiffAt ℝ 2 L₁ (deriv x t, x t, t)) (hL₂ : ContDiffAt ℝ 2 L₂ (deriv x t, x t, t))
    (hL₁v : ∀ᶠ p in 𝓝 (deriv x t, x t, t), DifferentiableAt ℂ (fun w ↦ L₁ (w, p.2.1, p.2.2)) p.1)
    (hL₂v : ∀ᶠ p in 𝓝 (deriv x t, x t, t), DifferentiableAt ℂ (fun w ↦ L₂ (w, p.2.1, p.2.2)) p.1)
    (hL₁q : DifferentiableAt ℂ (fun z ↦ L₁ (deriv x t, z, t)) (x t))
    (hL₂q : DifferentiableAt ℂ (fun z ↦ L₂ (deriv x t, z, t)) (x t)) (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1DC (fun p ↦ L₁ p + L₂ p) x t =
      eulerLagrange1DC L₁ x t + eulerLagrange1DC L₂ x t := by
  have hm_ev : lagrangianMomentumC (fun p ↦ L₁ p + L₂ p) x =ᶠ[𝓝 t]
      fun s ↦ lagrangianMomentumC L₁ x s + lagrangianMomentumC L₂ x s :=
    (((hx.derivWithin (m := 1) le_rfl).prodMk ((hx.of_le one_le_two).prodMk
      contDiffAt_id)).continuousAt.eventually (hL₁v.and hL₂v)).mono fun _ hs ↦
      deriv_fun_add hs.1 hs.2
  rw [eulerLagrange1DC_def, hm_ev.deriv_eq, deriv_fun_add
    (differentiableAt_lagrangianMomentumC hL₁ hL₁v hx)
    (differentiableAt_lagrangianMomentumC hL₂ hL₂v hx), lagrangianPosDerivC_def,
    deriv_fun_add hL₁q hL₂q, eulerLagrange1DC_def, eulerLagrange1DC_def, lagrangianPosDerivC_def,
    lagrangianPosDerivC_def]; ring

/-- Pointwise subtractivity of `eulerLagrange1DC` for `C²` complex Lagrangians holomorphic in the
velocity and position slices at `(x' t, x t, t)`. -/
theorem eulerLagrange1DC_sub {L₁ L₂ : ℂ × ℂ × ℝ → ℂ} {x : ℝ → ℂ} {t : ℝ}
    (hL₁ : ContDiffAt ℝ 2 L₁ (deriv x t, x t, t)) (hL₂ : ContDiffAt ℝ 2 L₂ (deriv x t, x t, t))
    (hL₁v : ∀ᶠ p in 𝓝 (deriv x t, x t, t), DifferentiableAt ℂ (fun w ↦ L₁ (w, p.2.1, p.2.2)) p.1)
    (hL₂v : ∀ᶠ p in 𝓝 (deriv x t, x t, t), DifferentiableAt ℂ (fun w ↦ L₂ (w, p.2.1, p.2.2)) p.1)
    (hL₁q : DifferentiableAt ℂ (fun z ↦ L₁ (deriv x t, z, t)) (x t))
    (hL₂q : DifferentiableAt ℂ (fun z ↦ L₂ (deriv x t, z, t)) (x t)) (hx : ContDiffAt ℝ 2 x t) :
    eulerLagrange1DC (fun p ↦ L₁ p - L₂ p) x t =
      eulerLagrange1DC L₁ x t - eulerLagrange1DC L₂ x t := by
  rw [show (fun p ↦ L₁ p - L₂ p) = fun p ↦ L₁ p + (-L₂ p) by ext; ring,
    eulerLagrange1DC_add hL₁ hL₂.neg hL₁v (hL₂v.mono fun _ h ↦ h.neg) hL₁q hL₂q.neg hx,
    eulerLagrange1DC_neg, sub_eq_add_neg]

/-- A `C²` complex-holomorphic-in-position total time derivative identically annihilates
`eulerLagrange1DC` along any `ℝ`-differentiable curve `x : ℝ → ℂ`. -/
theorem eulerLagrange1DC_totalTimeDerivC_eq_zero {Φ : ℂ × ℝ → ℂ} {x : ℝ → ℂ} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 Φ (x t, t))
    (hhol : ∀ᶠ p : ℂ × ℝ in 𝓝 (x t, t), DifferentiableAt ℂ (fun z : ℂ ↦ Φ (z, p.2)) p.1)
    (hx : DifferentiableAt ℝ x t) :
    eulerLagrange1DC (fun (v, q, s) ↦ totalTimeDerivC Φ v q s) x t = 0 := by
  obtain ⟨hdiff_ev, _, h_ev_q⟩ := partialPosC_nhds_fderiv hc2 hhol
  obtain ⟨hpos2, _, hD1⟩ := mixed_partial_helper hc2 hhol
  have hm : HasDerivAt (lagrangianMomentumC (fun (v, q, s) ↦ totalTimeDerivC Φ v q s) x)
      (fderiv ℝ (fderiv ℝ Φ) (x t, t) (deriv x t, 1) (1, 0)) t :=
    (hD1.comp_hasDerivAt (f := fun s : ℝ ↦ (x s, s)) t
      (hasDerivAt_pair hx.hasDerivAt (hasDerivAt_id t))).congr_of_eventuallyEq
      (((hx.continuousAt.prodMk continuousAt_id).eventually (hdiff_ev.and hhol)).mono fun _ hs ↦
        (lagrangianMomentumC_totalTimeDerivC Φ x _).trans (partialPosC_and_CR hs.1 hs.2).1)
  have hpos1 : HasDerivAt (fun z ↦ partialPosC Φ z t)
      (partialPosC (fun p ↦ partialPosC Φ p.1 p.2) (x t) t) (x t) := by
    rcases eventually_nhds_iff.mp ((continuousAt_id.prodMk continuousAt_const).eventually hhol)
      with ⟨U, hU, hUo, hxU⟩
    exact ((DifferentiableOn.deriv (fun z hz ↦ (hU z hz).differentiableWithinAt) hUo)
      (x t) hxU).differentiableAt (hUo.mem_nhds hxU) |>.hasDerivAt
  have hpos1_fd : fderiv ℝ (fderiv ℝ Φ) (x t, t) (deriv x t, 0) (1, 0) =
      partialPosC (fun p ↦ partialPosC Φ p.1 p.2) (x t) t * deriv x t := by
    have ha := hD1.comp (x t) ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) t (x t)))
    simpa [smul_eq_mul, partialPosC_def] using congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f (deriv x t))
      (ha.unique (hpos1.congr_of_eventuallyEq h_ev_q.symm).complexToReal_fderiv)
  have hpos_tot : HasDerivAt (fun z ↦ totalTimeDerivC Φ (deriv x t) z t)
      (partialPosC (fun p ↦ partialPosC Φ p.1 p.2) (x t) t * deriv x t +
        fderiv ℝ (fderiv ℝ Φ) (x t, t) (0, 1) (1, 0)) (x t) := by
    simpa [totalTimeDerivC_def, partialPosC_def] using (hpos1.mul_const (deriv x t)).fun_add hpos2
  rw [eulerLagrange1DC_def, lagrangianPosDerivC_def, hm.deriv, hpos_tot.deriv,
    show (deriv x t, (1 : ℝ)) = (deriv x t, (0 : ℝ)) + ((0 : ℂ), (1 : ℝ)) by ext <;> simp,
    map_add, add_apply, hpos1_fd, sub_self]

/-- The 1D Euler–Lagrange operator applied to `stdHarmonicLagrangianC` evaluates to
`x''(t) + x(t)`. -/
theorem eulerLagrange1DC_stdHarmonicLagrangianC (x : ℝ → ℂ) (t : ℝ) :
    eulerLagrange1DC (fun (w, z, _) ↦ stdHarmonicLagrangianC w z) x t =
      deriv (deriv x) t + x t := by
  rw [eulerLagrange1DC_def, funext (lagrangianMomentumC_stdHarmonicLagrangianC x),
    lagrangianPosDerivC_stdHarmonicLagrangianC, sub_neg_eq_add]

/-- Modified harmonic Euler–Lagrange characterization for `L_tot = L_std - E_n = L_std + ∂_t Φ`. -/
theorem eulerLagrange1DC_modified_stdHarmonicC {Φ : ℂ × ℝ → ℂ} {x : ℝ → ℂ} {t : ℝ}
    (hΦ : DifferentiableAt ℂ (fun z ↦ partialTimeC Φ z t) (x t)) :
    eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
        energyGaugeTermC Φ (v, q, s)) x t = 0 ↔
      deriv (deriv x) t + x t = partialPosC (fun p ↦ partialTimeC Φ p.1 p.2) (x t) t := by
  have hm : lagrangianMomentumC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
      energyGaugeTermC Φ (v, q, s)) x = deriv x := funext fun s ↦
    (show HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2 - (x s) ^ 2 / 2 - (-partialTimeC Φ (x s) s))
        (deriv x s) (deriv x s) by
      simpa using (((hasDerivAt_pow 2 (deriv x s)).div_const 2).sub_const
        ((x s) ^ 2 / 2)).sub_const (-partialTimeC Φ (x s) s)).deriv
  have h1 : HasDerivAt (fun z : ℂ ↦ (deriv x t) ^ 2 / 2 - z ^ 2 / 2) (-x t) (x t) := by
    simpa using (hasDerivAt_const (x t) ((deriv x t) ^ 2 / 2)).fun_sub
      ((hasDerivAt_pow 2 (x t)).div_const 2)
  have hp : HasDerivAt (fun z ↦ stdHarmonicLagrangianC (deriv x t) z -
      energyGaugeTermC Φ (deriv x t, z, t))
      (-x t + partialPosC (fun p ↦ partialTimeC Φ p.1 p.2) (x t) t) (x t) :=
    (h1.fun_add hΦ.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [stdHarmonicLagrangianC_def, energyGaugeTermC_apply, sub_neg_eq_add])
  rw [eulerLagrange1DC_def, hm, lagrangianPosDerivC_def]; dsimp only
  rw [hp.deriv, show deriv (deriv x) t - (-x t + partialPosC (fun p ↦ partialTimeC Φ p.1 p.2)
    (x t) t) = (deriv (deriv x) t + x t) -
    partialPosC (fun p ↦ partialTimeC Φ p.1 p.2) (x t) t by ring, sub_eq_zero]

end ComplexVariationalTheorems

/-! ### 3. Exponential Forcing `F(t) = F₀ e^{it}`, Resonant Solution, and Real Projections -/
section ExponentialForcing

/-- Gauge function `Φ₁(q, t) = -i q F₀ e^{it}` for complex exponential forcing. -/
noncomputable def expForceGaugeC (F₀ : ℂ) (p : ℂ × ℝ) : ℂ :=
  -Complex.I * p.1 * F₀ * Complex.exp (Complex.I * p.2)
/-- Null Lagrangian `L_n(v, q, t) = F₀ e^{it} (q - i v)` generated by `expForceGaugeC`. -/
noncomputable def expForceNullLagC (F₀ : ℂ) (v q : ℂ) (t : ℝ) : ℂ :=
  F₀ * Complex.exp (Complex.I * t) * (q - Complex.I * v)
/-- Resonant complex trajectory `(F₀ / (2i)) t e^{it}` solving `x'' + x = F₀ e^{it}`. -/
noncomputable def expForceResonantSolC (F₀ : ℂ) (t : ℝ) : ℂ :=
  (F₀ / (2 * Complex.I)) * t * Complex.exp (Complex.I * t)

/-- Definitional unfolding of `expForceGaugeC`. -/
theorem expForceGaugeC_def (F₀ : ℂ) (p : ℂ × ℝ) :
    expForceGaugeC F₀ p = -Complex.I * p.1 * F₀ * Complex.exp (Complex.I * p.2) := rfl
/-- Definitional unfolding of `expForceNullLagC`. -/
theorem expForceNullLagC_def (F₀ v q : ℂ) (t : ℝ) :
    expForceNullLagC F₀ v q t = F₀ * Complex.exp (Complex.I * t) * (q - Complex.I * v) := rfl
/-- Definitional unfolding of `expForceResonantSolC`. -/
theorem expForceResonantSolC_def (F₀ : ℂ) (t : ℝ) :
    expForceResonantSolC F₀ t = (F₀ / (2 * Complex.I)) * t * Complex.exp (Complex.I * t) := rfl
/-- Evaluation of `expForceGaugeC` at a pair `(q, t)`. -/
@[simp] theorem expForceGaugeC_apply (F₀ q : ℂ) (t : ℝ) :
    expForceGaugeC F₀ (q, t) = -Complex.I * q * F₀ * Complex.exp (Complex.I * t) := rfl
/-- Zero-amplitude simplification for `expForceGaugeC`. -/
@[simp] theorem expForceGaugeC_zero (p : ℂ × ℝ) : expForceGaugeC 0 p = 0 := by
  simp [expForceGaugeC_def]
/-- Zero-amplitude simplification for `expForceNullLagC`. -/
@[simp] theorem expForceNullLagC_zero (v q : ℂ) (t : ℝ) : expForceNullLagC 0 v q t = 0 := by
  simp [expForceNullLagC_def]
/-- Position partial derivative of `expForceGaugeC F₀` equals `-i F₀ e^{it}`. -/
@[simp] theorem partialPosC_expForceGaugeC (F₀ q : ℂ) (t : ℝ) :
    partialPosC (expForceGaugeC F₀) q t = -Complex.I * F₀ * Complex.exp (Complex.I * t) := by
  simp [partialPosC_def]

/-- Time partial derivative of `expForceGaugeC F₀` equals `q F₀ e^{it}`. -/
@[simp] theorem partialTimeC_expForceGaugeC (F₀ q : ℂ) (t : ℝ) :
    partialTimeC (expForceGaugeC F₀) q t = q * F₀ * Complex.exp (Complex.I * t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
      (Complex.exp (Complex.I * t) * Complex.I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).const_mul Complex.I).cexp
  have h2 : HasDerivAt (fun s : ℝ ↦ expForceGaugeC F₀ (q, s))
      ((-Complex.I * q * F₀) * (Complex.exp (Complex.I * t) * Complex.I)) t := by
    simpa [expForceGaugeC_apply, mul_assoc] using h1.const_mul (-Complex.I * q * F₀)
  rw [partialTimeC_def, h2.deriv, show (-Complex.I * q * F₀) * (Complex.exp (Complex.I * t) *
    Complex.I) = -(Complex.I * Complex.I) * q * F₀ * Complex.exp (Complex.I * t) by ring]; simp

/-- Total time derivative of `expForceGaugeC F₀` equals `expForceNullLagC F₀`. -/
theorem totalTimeDerivC_expForceGaugeC (F₀ v q : ℂ) (t : ℝ) :
    totalTimeDerivC (expForceGaugeC F₀) v q t = expForceNullLagC F₀ v q t := by
  rw [totalTimeDerivC_def, partialPosC_expForceGaugeC, partialTimeC_expForceGaugeC,
    expForceNullLagC_def]; ring

/-- `expForceNullLagC` identically annihilates `eulerLagrange1DC` along any
`ℝ`-differentiable curve `x : ℝ → ℂ`. -/
theorem eulerLagrange1DC_expForceNullLagC (F₀ : ℂ) {x : ℝ → ℂ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) :
    eulerLagrange1DC (fun (v, q, s) ↦ expForceNullLagC F₀ v q s) x t = 0 := by
  have heq : (fun (v, q, s) ↦ expForceNullLagC F₀ v q s) =
      fun (v, q, s) ↦ totalTimeDerivC (expForceGaugeC F₀) v q s :=
    funext fun ⟨v, q, s⟩ ↦ (totalTimeDerivC_expForceGaugeC F₀ v q s).symm
  exact (congrArg (fun L ↦ eulerLagrange1DC L x t) heq).trans
    (eulerLagrange1DC_totalTimeDerivC_eq_zero (((contDiff_const.mul contDiff_fst).mul
      contDiff_const).mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      contDiff_snd)).cexp |>.contDiffAt) (.of_forall fun p ↦ by
      simp only [expForceGaugeC_apply]
      exact (((differentiableAt_id (𝕜 := ℂ)).const_mul (-Complex.I)).mul_const F₀).mul_const _) hx)

/-- Energy gauge term of `expForceGaugeC F₀` evaluates to `-(q * F₀ * e^{it})`. -/
theorem energyGaugeTermC_expForceGaugeC (F₀ v q : ℂ) (t : ℝ) :
    energyGaugeTermC (expForceGaugeC F₀) (v, q, t) =
      -(q * F₀ * Complex.exp (Complex.I * t)) := by simp [energyGaugeTermC_apply]
/-- Position derivative of `∂_t (expForceGaugeC F₀)` equals the exponential force `F₀ e^{it}`. -/
theorem partialPosC_partialTimeC_expForceGaugeC (F₀ q : ℂ) (t : ℝ) :
    partialPosC (fun p ↦ partialTimeC (expForceGaugeC F₀) p.1 p.2) q t =
      F₀ * Complex.exp (Complex.I * t) := by simp [partialPosC_def]

/-- Modified harmonic oscillator Euler–Lagrange equation for complex exponential forcing. -/
theorem eulerLagrange1DC_modified_expForceC (F₀ : ℂ) (x : ℝ → ℂ) (t : ℝ) :
    eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
        energyGaugeTermC (expForceGaugeC F₀) (v, q, s)) x t = 0 ↔
      deriv (deriv x) t + x t = F₀ * Complex.exp (Complex.I * t) := by
  have hd : DifferentiableAt ℂ (fun z ↦ partialTimeC (expForceGaugeC F₀) z t) (x t) := by
    simp only [partialTimeC_expForceGaugeC]
    exact ((differentiableAt_id (𝕜 := ℂ)).mul_const F₀).mul_const _
  rw [eulerLagrange1DC_modified_stdHarmonicC hd, partialPosC_partialTimeC_expForceGaugeC]

/-- The resonant trajectory `expForceResonantSolC F₀` identically solves the exponentially
forced harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1DC_modified_expForceC_resonant (F₀ : ℂ) (t : ℝ) :
    eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
        energyGaugeTermC (expForceGaugeC F₀) (v, q, s)) (expForceResonantSolC F₀) t = 0 := by
  have hexp : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * τ))
      (Complex.I * Complex.exp (Complex.I * s)) s := fun s ↦ by
    simpa [mul_comm] using (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).cexp
  have h1 : ∀ s : ℝ, HasDerivAt (expForceResonantSolC F₀)
      ((F₀ / (2 * Complex.I)) * (1 + Complex.I * s) * Complex.exp (Complex.I * s)) s := fun s ↦
    ((((hasDerivAt_id s).ofReal_comp).fun_mul (hexp s)).const_mul (F₀ / (2 * Complex.I))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp [expForceResonantSolC_def, mul_assoc])).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (deriv (expForceResonantSolC F₀))
      ((F₀ / (2 * Complex.I)) * (2 * Complex.I - t) * Complex.exp (Complex.I * t)) t := by
    rw [show deriv (expForceResonantSolC F₀) = fun s : ℝ ↦ (F₀ / (2 * Complex.I)) *
      (1 + Complex.I * s) * Complex.exp (Complex.I * s) from funext fun s ↦ (h1 s).deriv]
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + Complex.I * τ) Complex.I t := by
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_add
        (((hasDerivAt_id t).ofReal_comp).const_mul Complex.I)
    refine ((hlin.fun_mul (hexp t)).const_mul (F₀ / (2 * Complex.I)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).congr_deriv ?_
    calc (F₀ / (2 * Complex.I)) * (Complex.I * Complex.exp (Complex.I * t) +
          (1 + Complex.I * t) * (Complex.I * Complex.exp (Complex.I * t)))
        = (F₀ / (2 * Complex.I)) * (2 * Complex.I + Complex.I * Complex.I * t) *
          Complex.exp (Complex.I * t) := by ring
      _ = _ := by simp [sub_eq_add_neg]
  rw [eulerLagrange1DC_modified_expForceC, h2.deriv, expForceResonantSolC_def, ← add_mul, ← mul_add,
    show (2 * Complex.I - t + t : ℂ) = 2 * Complex.I by ring,
    div_mul_cancel₀ F₀ (by norm_num [Complex.I_ne_zero])]

private lemma exp_I_re (t : ℝ) : (Complex.exp (Complex.I * t)).re = Real.cos t := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
private lemma exp_I_im (t : ℝ) : (Complex.exp (Complex.I * t)).im = Real.sin t := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- Real part of `F₀ e^{it}` for real amplitude `F₀` equals `F₀ cos t`. -/
theorem re_expForce_ofReal (F₀ t : ℝ) :
    ((F₀ : ℂ) * Complex.exp (Complex.I * t)).re = F₀ * Real.cos t := by simp [exp_I_re]
/-- Imaginary part of `F₀ e^{it}` for real amplitude `F₀` equals `F₀ sin t`. -/
theorem im_expForce_ofReal (F₀ t : ℝ) :
    ((F₀ : ℂ) * Complex.exp (Complex.I * t)).im = F₀ * Real.sin t := by simp [exp_I_im]
/-- Real part of `expForceGaugeC F₀ (q, t)` for real `(F₀, q, t)` equals `q F₀ sin t`. -/
theorem re_expForceGaugeC_ofReal (F₀ q t : ℝ) :
    (expForceGaugeC F₀ (q, t)).re = q * F₀ * Real.sin t := by
  simp [expForceGaugeC_apply, exp_I_re, exp_I_im]
/-- Imaginary part of `expForceGaugeC F₀ (q, t)` for real `(F₀, q, t)` equals `-q F₀ cos t`. -/
theorem im_expForceGaugeC_ofReal (F₀ q t : ℝ) :
    (expForceGaugeC F₀ (q, t)).im = -(q * F₀ * Real.cos t) := by
  simp [expForceGaugeC_apply, exp_I_re, exp_I_im]

private lemma eulerLagrange1D_proj_expForce (P : ℂ →L[ℝ] ℝ) (f : ℝ → ℝ) {x : ℝ → ℂ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (heq : P (deriv (deriv x) t) + P (x t) = f t) :
    TauCeti.eulerLagrange1D (fun (v, q, s) ↦ v ^ 2 / 2 - q ^ 2 / 2 + q * f s)
      (fun s ↦ P (x s)) t = 0 := by
  have hx' : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ x s :=
    ((hx.of_le one_le_two).eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt one_ne_zero
  have hd1 : (fun s ↦ deriv (fun τ ↦ P (x τ)) s) =ᶠ[𝓝 t] fun s ↦ P (deriv x s) :=
    hx'.mono fun s hs ↦ (P.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
  have hm : TauCeti.lagrangianMomentum (fun (v, q, s) ↦ v ^ 2 / 2 - q ^ 2 / 2 + q * f s)
      (fun s ↦ P (x s)) = deriv (fun s ↦ P (x s)) := funext fun s ↦
    (show HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2 - P (x s) ^ 2 / 2 + P (x s) * f s)
        (deriv (fun τ ↦ P (x τ)) s) (deriv (fun τ ↦ P (x τ)) s) by
      simpa using (((hasDerivAt_pow 2 (deriv (fun τ ↦ P (x τ)) s)).div_const 2).sub_const
        (P (x s) ^ 2 / 2)).add_const (P (x s) * f s)).deriv
  have hp : HasDerivAt (fun q : ℝ ↦ deriv (fun s ↦ P (x s)) t ^ 2 / 2 - q ^ 2 / 2 + q * f t)
      (-P (x t) + f t) (P (x t)) := by
    simpa using (((hasDerivAt_const (P (x t)) ((deriv (fun s ↦ P (x s)) t) ^ 2 / 2)).fun_sub
      ((hasDerivAt_pow 2 (P (x t))).div_const 2)).fun_add
      ((hasDerivAt_id (P (x t))).mul_const (f t)))
  rw [TauCeti.eulerLagrange1D_def, hm, TauCeti.lagrangianPosDeriv_def]; dsimp only
  rw [hp.deriv, ((P.hasFDerivAt.comp_hasDerivAt t ((hx.derivWithin (m := 1)
    le_rfl).differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq hd1).deriv]
  linarith

/-- Real projection of a `C²` complex solution to the exponentially forced oscillator solves the
real cosine-forced harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1D_re_expForce_eq_zero (F₀ : ℝ) {x : ℝ → ℂ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t)
    (hsol : eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
      energyGaugeTermC (expForceGaugeC F₀) (v, q, s)) x t = 0) :
    TauCeti.eulerLagrange1D (fun (v, q, s) ↦ v ^ 2 / 2 - q ^ 2 / 2 + q * (F₀ * Real.cos s))
      (fun s ↦ (x s).re) t = 0 := by
  have hre := congrArg Complex.re ((eulerLagrange1DC_modified_expForceC F₀ x t).1 hsol)
  rw [Complex.add_re, re_expForce_ofReal] at hre
  exact eulerLagrange1D_proj_expForce Complex.reCLM (fun s ↦ F₀ * Real.cos s) hx hre

/-- Imaginary projection of a `C²` complex solution to the exponentially forced oscillator solves
the real sine-forced harmonic oscillator Euler–Lagrange equation. -/
theorem eulerLagrange1D_im_expForce_eq_zero (E₀ : ℝ) {x : ℝ → ℂ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t)
    (hsol : eulerLagrange1DC (fun (v, q, s) ↦ stdHarmonicLagrangianC v q -
      energyGaugeTermC (expForceGaugeC E₀) (v, q, s)) x t = 0) :
    TauCeti.eulerLagrange1D (fun (v, q, s) ↦ v ^ 2 / 2 - q ^ 2 / 2 + q * (E₀ * Real.sin s))
      (fun s ↦ (x s).im) t = 0 := by
  have him := congrArg Complex.im ((eulerLagrange1DC_modified_expForceC E₀ x t).1 hsol)
  rw [Complex.add_im, im_expForce_ofReal] at him
  exact eulerLagrange1D_proj_expForce Complex.imCLM (fun s ↦ E₀ * Real.sin s) hx him

end ExponentialForcing
end Papers.arxiv_2210_08144
