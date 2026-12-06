module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jannatul Ferdous Ema, Jing-Mei
   Qiu, "A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous
   Galerkin method for the Vlasov dynamics", arXiv:2210.07208 (v1),
   https://arxiv.org/abs/2210.07208v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous Vlasov–Poisson System and Macroscopic Moment Balance Laws

Formalization of Section 2 of Guo, Ema, and Qiu (`arXiv:2210.07208v1`) under standard Lean
axioms: $d$-dimensional and 1D1V macroscopic moments and bridges, velocity integration-by-parts
and local/periodic moment balance laws, and the explicit counterexample (`fEx`, `φEx`, `φEx_def`,
`EEx`, `ρ0Ex`, `ρ0Ex_def`, `erratum_eq_ener_counterexample`) for `\eqref{eq:ener}`.
-/

public section
namespace Papers.arxiv_2210_07208

open Filter Function KineticTransport MeasureTheory Metric Real Set
open scoped InnerProductSpace Interval RealInnerProductSpace Topology

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "e1(" i ")" => EuclideanSpace.single i (1 : ℝ)
local notation "Fd(" d ")" => ℝ → Ed(d) → Ed(d) → ℝ
local notation "Vd(" d ")" => ℝ → Ed(d) → Ed(d)
local notation "F1" => ℝ → ℝ → ℝ → ℝ
local notation "V1" => ℝ → ℝ → ℝ

/-! ### 1. Macroscopic Moments and 1D1V Bridges -/
section Moments
/-- Current density $\mathbf{J} = \int f \mathbf{v}\,d\mathbf{v}$. -/
noncomputable def macroCurrent (d : ℕ) (f : Fd(d)) (t : ℝ) (x : Ed(d)) : Ed(d) := ∫ v, f t x v • v
theorem macroCurrent_def (d f) : macroCurrent d f = fun t x ↦ ∫ v, f t x v • v := by rfl
@[simp, grind =] theorem macroCurrent_apply (d f t x) :
    macroCurrent d f t x = ∫ v, f t x v • v := by rfl
/-- Kinetic energy $\kappa = \frac{1}{2} \int |\mathbf{v}|^2 f\,d\mathbf{v}$. -/
noncomputable def macroKineticEnergy (d : ℕ) (f : Fd(d)) (t : ℝ) (x : Ed(d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f t x v
theorem macroKineticEnergy_def (d f) :
    macroKineticEnergy d f = fun t x ↦ (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f t x v := by rfl
@[simp, grind =] theorem macroKineticEnergy_apply (d f t x) :
    macroKineticEnergy d f t x = (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f t x v := by rfl
/-- Total energy $e = \kappa + \frac{1}{2}|\mathbf{E}|^2$. -/
noncomputable def macroTotalEnergy (d : ℕ) (f : Fd(d)) (E : Vd(d)) (t : ℝ) (x : Ed(d)) : ℝ :=
  macroKineticEnergy d f t x + (1 / 2 : ℝ) * ‖E t x‖ ^ 2
theorem macroTotalEnergy_def (d f E) : macroTotalEnergy d f E =
    fun t x ↦ macroKineticEnergy d f t x + (1 / 2 : ℝ) * ‖E t x‖ ^ 2 := by rfl
@[simp, grind =] theorem macroTotalEnergy_apply (d f E t x) :
    macroTotalEnergy d f E t x = macroKineticEnergy d f t x + (1 / 2 : ℝ) * ‖E t x‖ ^ 2 := by rfl
/-- Stress tensor $\sigma_{ij} = \int v_i v_j f\,d\mathbf{v}$. -/
noncomputable def macroStress (d : ℕ) (f : Fd(d)) (t : ℝ) (x : Ed(d)) (i j : Fin d) : ℝ :=
  ∫ v, v i * v j * f t x v
theorem macroStress_def (d f) : macroStress d f = fun t x i j ↦ ∫ v, v i * v j * f t x v := by rfl
@[simp, grind =] theorem macroStress_apply (d f t x i j) :
    macroStress d f t x i j = ∫ v, v i * v j * f t x v := by rfl
/-- Energy flux $\mathbf{Q} = \frac{1}{2} \int |\mathbf{v}|^2 f \mathbf{v}\,d\mathbf{v}$. -/
noncomputable def macroEnergyFlux (d : ℕ) (f : Fd(d)) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  (1 / 2 : ℝ) • ∫ v, (‖v‖ ^ 2 * f t x v) • v
theorem macroEnergyFlux_def (d f) :
    macroEnergyFlux d f = fun t x ↦ (1 / 2 : ℝ) • ∫ v, (‖v‖ ^ 2 * f t x v) • v := by rfl
@[simp, grind =] theorem macroEnergyFlux_apply (d f t x) :
    macroEnergyFlux d f t x = (1 / 2 : ℝ) • ∫ v, (‖v‖ ^ 2 * f t x v) • v := by rfl
/-- 1D1V charge density $\rho = \int f\,dv$. -/
noncomputable def vlasovMass1D (f : F1) (t x : ℝ) : ℝ := ∫ v, f t x v
theorem vlasovMass1D_def (f) : vlasovMass1D f = fun t x ↦ ∫ v, f t x v := by rfl
@[simp, grind =] theorem vlasovMass1D_apply (f t x) : vlasovMass1D f t x = ∫ v, f t x v := by rfl
/-- 1D1V current density $J = \int v f\,dv$. -/
noncomputable def vlasovCurrent1D (f : F1) (t x : ℝ) : ℝ := ∫ v, v * f t x v
theorem vlasovCurrent1D_def (f) : vlasovCurrent1D f = fun t x ↦ ∫ v, v * f t x v := by rfl
@[simp, grind =] theorem vlasovCurrent1D_apply (f t x) :
    vlasovCurrent1D f t x = ∫ v, v * f t x v := by rfl
/-- 1D1V kinetic energy $\kappa = \frac{1}{2} \int v^2 f\,dv$. -/
noncomputable def vlasovKineticEnergy1D (f : F1) (t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v, v ^ 2 * f t x v
theorem vlasovKineticEnergy1D_def (f) :
    vlasovKineticEnergy1D f = fun t x ↦ (1 / 2 : ℝ) * ∫ v, v ^ 2 * f t x v := by rfl
@[simp, grind =] theorem vlasovKineticEnergy1D_apply (f t x) :
    vlasovKineticEnergy1D f t x = (1 / 2 : ℝ) * ∫ v, v ^ 2 * f t x v := by rfl
/-- 1D1V total energy $e = \kappa + \frac{1}{2} E^2$. -/
noncomputable def vlasovTotalEnergy1D (f : F1) (E : V1) (t x : ℝ) : ℝ :=
  vlasovKineticEnergy1D f t x + (1 / 2 : ℝ) * (E t x) ^ 2
theorem vlasovTotalEnergy1D_def (f E) : vlasovTotalEnergy1D f E =
    fun t x ↦ vlasovKineticEnergy1D f t x + (1 / 2 : ℝ) * (E t x) ^ 2 := by rfl
@[simp, grind =] theorem vlasovTotalEnergy1D_apply (f E t x) : vlasovTotalEnergy1D f E t x =
    vlasovKineticEnergy1D f t x + (1 / 2 : ℝ) * (E t x) ^ 2 := by rfl
/-- 1D1V stress $\sigma = \int v^2 f\,dv$. -/
noncomputable def vlasovStress1D (f : F1) (t x : ℝ) : ℝ := ∫ v, v ^ 2 * f t x v
theorem vlasovStress1D_def (f) : vlasovStress1D f = fun t x ↦ ∫ v, v ^ 2 * f t x v := by rfl
@[simp, grind =] theorem vlasovStress1D_apply (f t x) :
    vlasovStress1D f t x = ∫ v, v ^ 2 * f t x v := by rfl
/-- 1D1V energy flux $Q = \frac{1}{2} \int v^3 f\,dv$. -/
noncomputable def vlasovEnergyFlux1D (f : F1) (t x : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ v, v ^ 3 * f t x v
theorem vlasovEnergyFlux1D_def (f) :
    vlasovEnergyFlux1D f = fun t x ↦ (1 / 2 : ℝ) * ∫ v, v ^ 3 * f t x v := by rfl
@[simp, grind =] theorem vlasovEnergyFlux1D_apply (f t x) :
    vlasovEnergyFlux1D f t x = (1 / 2 : ℝ) * ∫ v, v ^ 3 * f t x v := by rfl
/-- Pointwise 1D1V Vlasov transport operator $\partial_t f + v \partial_x f + E \partial_v f$. -/
noncomputable def vlasovTransport1D (E : V1) (f : F1) (t x v : ℝ) : ℝ :=
  deriv (f · x v) t + v * deriv (f t · v) x + E t x * deriv (f t x) v
theorem vlasovTransport1D_def (E f) : vlasovTransport1D E f =
    fun t x v ↦ deriv (f · x v) t + v * deriv (f t · v) x + E t x * deriv (f t x) v := by rfl
@[simp, grind =] theorem vlasovTransport1D_apply (E f t x v) : vlasovTransport1D E f t x v =
    deriv (f · x v) t + v * deriv (f t · v) x + E t x * deriv (f t x) v := by rfl
/-- Lift a 1D1V scalar distribution to `Ed(1)`. -/
def liftScalar1D (f : F1) (t : ℝ) (x v : Ed(1)) : ℝ := f t (x 0) (v 0)
theorem liftScalar1D_def (f) : liftScalar1D f = fun t x v ↦ f t (x 0) (v 0) := by rfl
@[simp, grind =] theorem liftScalar1D_apply (f t x v) :
    liftScalar1D f t x v = f t (x 0) (v 0) := by rfl
/-- Lift a 1D electric field to `Ed(1)`. -/
noncomputable def liftField1D (E : V1) (t : ℝ) (x : Ed(1)) : Ed(1) :=
  EuclideanSpace.single 0 (E t (x 0))
theorem liftField1D_def (E) : liftField1D E = fun t x ↦ EuclideanSpace.single 0 (E t (x 0)) := by
  rfl
@[simp, grind =] theorem liftField1D_apply (E t x) :
    liftField1D E t x = EuclideanSpace.single 0 (E t (x 0)) := by rfl

private noncomputable def proj (d : ℕ) (i : Fin d) : Ed(d) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i
private noncomputable def equiv1D : Ed(1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
private lemma mp_equiv1D : MeasurePreserving equiv1D :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
private lemma integral_zero1D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    (∫ v : Ed(1), g (v 0)) = ∫ r, g r := by simpa [equiv1D] using mp_equiv1D.integral_comp' g
private lemma proj_integral_smul {d : ℕ} (i : Fin d) {g : Ed(d) → ℝ}
    (hg : Integrable fun v : Ed(d) ↦ g v • v) : (∫ v : Ed(d), g v • v) i = ∫ v, g v * v i := by
  change proj d i (∫ v, g v • v) = _; rw [← (proj d i).integral_comp_comm hg]
  simp [proj, PiLp.proj_apply]
private lemma integral_proj0_lift1D {g : ℝ → ℝ} (hg : Integrable fun r ↦ g r * r) :
    (∫ r, g r * r) = (∫ v : Ed(1), g (v 0) • v) 0 := by
  have hint : Integrable fun v : Ed(1) ↦ g (v 0) • v := by
    rw [← mp_equiv1D.symm.integrable_comp_emb equiv1D.symm.measurableEmbedding]
    refine (hg.smul_const e1((0 : Fin 1))).congr (ae_of_all _ fun r ↦ ?_)
    have hsym : equiv1D.symm r = r • e1((0 : Fin 1)) := by ext i; fin_cases i; simp [equiv1D]
    change (g r * r) • _ = g ((equiv1D.symm r) 0) • equiv1D.symm r; rw [hsym, smul_smul]; simp
  rw [proj_integral_smul 0 hint]; exact (integral_zero1D fun r ↦ g r * r).symm

theorem vlasovMass1D_eq_vlasovMacroscopicDensity (f : F1) (t : ℝ) (x : Ed(1)) :
    vlasovMass1D f t (x 0) = vlasovMacroscopicDensity 1 (liftScalar1D f) t x :=
  (integral_zero1D (f t (x 0))).symm
theorem vlasovCurrent1D_eq_macroCurrent (f : F1) (t : ℝ) (x : Ed(1))
    (hint : Integrable fun v ↦ v * f t (x 0) v) :
    vlasovCurrent1D f t (x 0) = (macroCurrent 1 (liftScalar1D f) t x) 0 := by
  rw [vlasovCurrent1D_apply, show (fun v ↦ v * f t (x 0) v) = fun v ↦ f t (x 0) v * v from
    funext fun v ↦ mul_comm v _]
  exact integral_proj0_lift1D (hint.congr (ae_of_all _ fun r ↦ mul_comm r _))
theorem vlasovKineticEnergy1D_eq_macroKineticEnergy (f : F1) (t : ℝ) (x : Ed(1)) :
    vlasovKineticEnergy1D f t (x 0) = macroKineticEnergy 1 (liftScalar1D f) t x := by
  simp only [vlasovKineticEnergy1D_apply, macroKineticEnergy_apply, liftScalar1D_apply,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  exact congrArg ((1 / 2 : ℝ) * ·) (integral_zero1D fun r ↦ r ^ 2 * f t (x 0) r).symm
theorem vlasovTotalEnergy1D_eq_macroTotalEnergy (f : F1) (E : V1) (t : ℝ) (x : Ed(1)) :
    vlasovTotalEnergy1D f E t (x 0) =
      macroTotalEnergy 1 (liftScalar1D f) (liftField1D E) t x := by
  rw [vlasovTotalEnergy1D_apply, macroTotalEnergy_apply,
    vlasovKineticEnergy1D_eq_macroKineticEnergy]; simp [EuclideanSpace.real_norm_sq_eq]
theorem vlasovStress1D_eq_macroStress (f : F1) (t : ℝ) (x : Ed(1)) :
    vlasovStress1D f t (x 0) = macroStress 1 (liftScalar1D f) t x 0 0 := by
  simpa [sq] using (integral_zero1D fun r ↦ r * r * f t (x 0) r).symm
theorem vlasovEnergyFlux1D_eq_macroEnergyFlux (f : F1) (t : ℝ) (x : Ed(1))
    (hint : Integrable fun v ↦ v ^ 3 * f t (x 0) v) :
    vlasovEnergyFlux1D f t (x 0) = (macroEnergyFlux 1 (liftScalar1D f) t x) 0 := by
  rw [vlasovEnergyFlux1D_apply, macroEnergyFlux_apply, PiLp.smul_apply, smul_eq_mul,
    show (fun v ↦ v ^ 3 * f t (x 0) v) = fun v ↦ (v ^ 2 * f t (x 0) v) * v from
      funext fun _ ↦ by ring, integral_proj0_lift1D (hint.congr (ae_of_all _ fun _ ↦ by ring))]
  exact congrArg (fun z : Ed(1) ↦ (1 / 2 : ℝ) * z 0)
    (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [EuclideanSpace.real_norm_sq_eq]))
theorem vlasovTransport1D_eq_vlasovTransportEval {E : V1} {f : F1} {t : ℝ} {x v : Ed(1)}
    (hx : DifferentiableAt ℝ (f t · (v 0)) (x 0)) (hv : DifferentiableAt ℝ (f t (x 0)) (v 0)) :
    vlasovTransport1D E f t (x 0) (v 0) =
      vlasovTransportEval 1 (liftField1D E) (liftScalar1D f) t x v := by
  have hdx := hx.hasDerivAt.comp_hasFDerivAt x (proj 1 0).hasFDerivAt
  have hdv := hv.hasDerivAt.comp_hasFDerivAt v (proj 1 0).hasFDerivAt
  rw [vlasovTransport1D_apply, vlasovTransportEval_apply]; simp only [liftScalar1D_apply]
  change _ = _ + fderiv ℝ ((f t · (v 0)) ∘ ⇑(proj 1 0)) x v +
    fderiv ℝ (f t (x 0) ∘ ⇑(proj 1 0)) v (liftField1D E t x)
  rw [hdx.fderiv, hdv.fderiv]; simp [liftField1D_apply, proj, PiLp.proj_apply, mul_comm]
end Moments

/-! ### 2. Velocity Integration by Parts (1D and $d$-D) -/
section VelocityIBP
private lemma basis_sum_Ed {d : ℕ} (v : Ed(d)) : v = ∑ i : Fin d, v i • e1(i) := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
    ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v).symm
private lemma vector_repr_fderiv {d : ℕ} {g : Ed(d) → ℝ} {x v : Ed(d)} :
    fderiv ℝ g x v = ∑ i : Fin d, v i * fderiv ℝ g x e1(i) := by
  conv_lhs => rw [basis_sum_Ed v]; simp [map_sum, map_smul, smul_eq_mul]
/-- 1D velocity integration by parts: $\int g'(v)\,dv = 0$ when $g(\pm\infty) = 0$. -/
theorem integral_hasDerivAt_eq_zero {g g' : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g' v) v)
    (hg' : Integrable g') (htop : Tendsto g atTop (𝓝 0)) (hbot : Tendsto g atBot (𝓝 0)) :
    ∫ v, g' v = 0 :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral hg' tendsto_neg_atTop_atBot tendsto_id)
    ((by simpa using htop.sub (hbot.comp tendsto_neg_atTop_atBot) :
      Tendsto (fun R ↦ g R - g (-R)) atTop (𝓝 0)).congr fun _ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hg v)
        hg'.intervalIntegrable).symm)
/-- 1D velocity IBP with weight $v$: $\int v g'(v)\,dv = -\int g(v)\,dv$. -/
theorem integral_mul_hasDerivAt_eq_neg {g g' : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g' v) v)
    (hg_int : Integrable g) (hvg'_int : Integrable fun v ↦ v * g' v)
    (htop : Tendsto (fun v ↦ v * g v) atTop (𝓝 0))
    (hbot : Tendsto (fun v ↦ v * g v) atBot (𝓝 0)) : ∫ v, v * g' v = -∫ v, g v := by
  have h0 := integral_hasDerivAt_eq_zero (fun v ↦ by
    convert (hasDerivAt_id' v).mul (hg v) using 1; dsimp; ring) (hg_int.add hvg'_int) htop hbot
  change (∫ v, g v + v * g' v) = 0 at h0; rw [integral_add hg_int hvg'_int] at h0; linarith
/-- 1D IBP with weight $\frac{1}{2}v^2$: $\int \frac{1}{2}v^2 g'(v)\,dv = -\int v g\,dv$. -/
theorem integral_half_sq_mul_hasDerivAt_eq_neg {g g' : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g' v) v)
    (hvg_int : Integrable fun v ↦ v * g v)
    (hv2g'_int : Integrable fun v ↦ (1 / 2 : ℝ) * v ^ 2 * g' v)
    (htop : Tendsto (fun v ↦ v ^ 2 * g v) atTop (𝓝 0))
    (hbot : Tendsto (fun v ↦ v ^ 2 * g v) atBot (𝓝 0)) :
    ∫ v, (1 / 2 : ℝ) * v ^ 2 * g' v = -∫ v, v * g v := by
  have hw : ∀ v, HasDerivAt (fun u ↦ (1 / 2 : ℝ) * u ^ 2 * g u)
      (v * g v + (1 / 2 : ℝ) * v ^ 2 * g' v) v := fun v ↦
    (by convert (hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ) using 1; ring :
      HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) v v).mul (hg v)
  have h0 := integral_hasDerivAt_eq_zero hw (hvg_int.add hv2g'_int)
    (by simpa [mul_assoc] using htop.const_mul (1 / 2 : ℝ))
    (by simpa [mul_assoc] using hbot.const_mul (1 / 2 : ℝ))
  rw [integral_add hvg_int hv2g'_int] at h0; linarith
/-- $d$-dimensional velocity IBP along coordinate `i` via Fubini slice decomposition. -/
theorem integral_fderiv_single_eq_zero {d : ℕ} {g : Ed(d) → ℝ} (i : Fin d)
    (hg_diff : Differentiable ℝ g) (hg_int : Integrable fun v ↦ fderiv ℝ g v e1(i))
    (hg_decay : Tendsto g (cocompact Ed(d)) (𝓝 0)) : ∫ v, fderiv ℝ g v e1(i) = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    let e : Ed(n + 1) ≃ᵐ ℝ × (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)
    have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
    have hint : Integrable fun p ↦ fderiv ℝ g (e.symm p) e1(i) :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
    have hline (w : Fin n → ℝ) (r : ℝ) : e.symm (r, w) = e.symm (0, w) + r • e1(i) := by
      ext j; rcases eq_or_ne j i with rfl | hji
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
    have htend (w : Fin n → ℝ) {l : Filter ℝ} (hl : Tendsto abs l atTop) :
        Tendsto (e.symm ⟨·, w⟩) l (cocompact Ed(n + 1)) := by
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun r ↦ by
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using
          PiLp.norm_apply_le (e.symm (r, w)) i) hl
    rw [← he.symm.integral_comp', Measure.volume_eq_prod, integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae ?_; filter_upwards [hint.prod_left_ae] with w hw
    refine integral_hasDerivAt_eq_zero (fun r ↦ (hg_diff _).hasFDerivAt.comp_hasDerivAt r ?_) hw
      (hg_decay.comp (htend w tendsto_abs_atTop_atTop))
      (hg_decay.comp (htend w tendsto_abs_atBot_atTop))
    rw [show (e.symm ⟨·, w⟩) = fun s : ℝ ↦ e.symm (0, w) + s • e1(i) from funext (hline w)]
    simpa using ((hasDerivAt_id r).smul_const e1(i)).const_add (e.symm (0, w))
/-- $d$-dimensional velocity IBP in direction `u`: $\int D_v g(v)(u)\,dv = 0$. -/
theorem integral_fderiv_dir_eq_zero {d : ℕ} {g : Ed(d) → ℝ} (u : Ed(d))
    (hg_diff : Differentiable ℝ g) (hg_int : ∀ i, Integrable fun v ↦ fderiv ℝ g v e1(i))
    (hg_decay : Tendsto g (cocompact Ed(d)) (𝓝 0)) : ∫ v, fderiv ℝ g v u = 0 := by
  rw [show (fun v ↦ fderiv ℝ g v u) = fun v ↦ ∑ i, u i * fderiv ℝ g v e1(i) from
    funext fun _ ↦ vector_repr_fderiv, integral_finsetSum _ fun i _ ↦ (hg_int i).const_mul (u i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_fderiv_single_eq_zero i hg_diff (hg_int i) hg_decay]
    exact mul_zero _
end VelocityIBP

/-! ### 3. Macroscopic Balance Laws (1D1V and $d$-D) -/
section BalanceLaws
local notation "ρd" => vlasovMacroscopicDensity
local notation "Jd" => macroCurrent
local notation "κd" => macroKineticEnergy
local notation "ed" => macroTotalEnergy
local notation "σd" => macroStress
local notation "Qd" => macroEnergyFlux
local notation "ρ1" => vlasovMass1D
local notation "J1" => vlasovCurrent1D
local notation "κ1" => vlasovKineticEnergy1D
local notation "e1v" => vlasovTotalEnergy1D
local notation "σ1" => vlasovStress1D
local notation "Q1" => vlasovEnergyFlux1D

private lemma contDiffOn_prod_partials {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → X → V → ℝ} {t ε δ : ℝ} {x : X}
    (hε : 0 < ε) (hδ : 0 < δ) (hf : ContDiffOn ℝ 1 (fun p : ℝ × X × V ↦ f p.1 p.2.1 p.2.2)
      (ball t ε ×ˢ ball x δ ×ˢ univ)) :
    (∀ s ∈ ball t ε, Continuous (f s x)) ∧ (∀ z ∈ ball x δ, Continuous (f t z)) ∧
    (∀ s ∈ ball t ε, ∀ v, DifferentiableAt ℝ (f · x v) s) ∧
    (∀ z ∈ ball x δ, ∀ v, DifferentiableAt ℝ (f t · v) z) ∧
    (∀ v, DifferentiableAt ℝ (f t x) v) ∧ Continuous (fun v ↦ deriv (f · x v) t) ∧
    Continuous (fun v ↦ fderiv ℝ (f t · v) x) ∧ Continuous (fun v ↦ fderiv ℝ (f t x) v) := by
  let F : ℝ × X × V → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have ho : IsOpen (ball t ε ×ˢ ball x δ ×ˢ (univ : Set V)) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_univ)
  have hd (s) (hs : s ∈ ball t ε) (y) (hy : y ∈ ball x δ) (v) : DifferentiableAt ℝ F (s, y, v) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds ⟨hs, hy, trivial⟩)
  let Lx : X →L[ℝ] ℝ × X × V := (0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod 0)
  let Lv : V →L[ℝ] ℝ × X × V := (0 : V →L[ℝ] ℝ).prod ((0 : V →L[ℝ] X).prod (.id ℝ V))
  have hdt (s) (hs : s ∈ ball t ε) (v) :
      HasDerivAt (f · x v) (fderiv ℝ F (s, x, v) (1, 0, 0)) s := by
    simpa [F, Function.comp_def, Prod.zero_eq_mk] using
      ((hd s hs x (mem_ball_self hδ) v).hasFDerivAt.comp (f := fun r : ℝ ↦ (r, x, v)) s
        ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) (x, v) s))).hasDerivAt
  have hdx (z) (hz : z ∈ ball x δ) (v) :
      HasFDerivAt (f t · v) ((fderiv ℝ F (t, z, v)).comp Lx) z :=
    (hd t (mem_ball_self hε) z hz v).hasFDerivAt.comp (f := fun y : X ↦ (t, y, v)) z
      ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (𝕜 := ℝ) v z)))
  have hdv (v) : HasFDerivAt (f t x) ((fderiv ℝ F (t, x, v)).comp Lv) v :=
    (hd t (mem_ball_self hε) x (mem_ball_self hδ) v).hasFDerivAt.comp
      (f := fun u : V ↦ (t, x, u)) v ((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)))
  have hc (a : ℝ) (b : X) : Continuous fun v : V ↦ (a, b, v) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hfc := (hf.continuousOn_fderiv_of_isOpen ho le_rfl).comp_continuous (hc t x)
    fun _ ↦ ⟨mem_ball_self hε, mem_ball_self hδ, trivial⟩
  refine ⟨fun s hs ↦ hf.continuousOn.comp_continuous (hc s x)
      fun _ ↦ ⟨hs, mem_ball_self hδ, trivial⟩,
    fun z hz ↦ hf.continuousOn.comp_continuous (hc t z) fun _ ↦ ⟨mem_ball_self hε, hz, trivial⟩,
    fun s hs v ↦ (hdt s hs v).differentiableAt, fun z hz v ↦ (hdx z hz v).differentiableAt,
    fun v ↦ (hdv v).differentiableAt, ?_, ?_, ?_⟩
  · simp_rw [fun v ↦ (hdt t (mem_ball_self hε) v).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : X), (0 : V))).continuous.comp hfc
  · simp_rw [fun v ↦ (hdx x (mem_ball_self hδ) v).fderiv]
    exact ((ContinuousLinearMap.compL ℝ X (ℝ × X × V) ℝ).flip Lx).continuous.comp hfc
  · simp_rw [fun v ↦ (hdv v).fderiv]
    exact ((ContinuousLinearMap.compL ℝ V (ℝ × X × V) ℝ).flip Lv).continuous.comp hfc

private lemma integrable_smul_id_of_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {g : X → Ed(d) → ℝ} {x₀ y : X} {b : Ed(d) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hy : y ∈ ball x₀ δ) (hm : AEStronglyMeasurable fun v : Ed(d) ↦ g y v • v)
    (h0 : Integrable fun v : Ed(d) ↦ g x₀ v • v) (hb : Integrable b)
    (hdiff : ∀ z ∈ ball x₀ δ, ∀ v, DifferentiableAt ℝ (g · v) z)
    (hbound : ∀ z ∈ ball x₀ δ, ∀ v, ‖fderiv ℝ (g · v) z‖ * ‖v‖ ≤ b v) :
    Integrable fun v : Ed(d) ↦ g y v • v :=
  integrable_of_norm_sub_le hm h0 (hb.mul_const ‖y - x₀‖) (ae_of_all _ fun v ↦ by
    have hsc := (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u ↦ ‖v‖ * g u v)
      (fun z hz ↦ ((hdiff z hz v).hasFDerivAt.const_mul ‖v‖).hasFDerivWithinAt)
      (fun z hz ↦ by rw [norm_smul, norm_eq_abs, abs_norm, mul_comm]; exact hbound z hz v)
      (mem_ball_self hδ) hy
    rw [← sub_smul, norm_smul, norm_eq_abs, ← abs_norm v, ← abs_mul,
      show (g x₀ v - g y v) * ‖v‖ = -(‖v‖ * g y v - ‖v‖ * g x₀ v) by ring, abs_neg]
    simpa [norm_eq_abs] using hsc)

private lemma vlasov_dd_weighted_balance {d : ℕ} {E : Vd(d)} {f : Fd(d)} {t ε δ : ℝ} {x : Ed(d)}
    (hε : 0 < ε) (hδ : 0 < δ) (w : Ed(d) → ℝ) (w' : Ed(d) → Ed(d)) (hw : Continuous w)
    (hw_fderiv : ∀ v, HasFDerivAt w (innerSL ℝ (w' v)) v)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2)
      (ball t ε ×ˢ ball x δ ×ˢ univ)) (hvp : ∀ v, vlasovTransportEval d E f t x v = 0)
    {bt bx : Ed(d) → ℝ} (hbt_int : Integrable bt) (hbx_int : Integrable bx)
    (hbt : ∀ s ∈ ball t ε, ∀ v, |w v * deriv (f · x v) s| ≤ bt v)
    (hbx : ∀ z ∈ ball x δ, ∀ v, ‖fderiv ℝ (f t · v) z‖ * |w v| * ‖v‖ ≤ bx v)
    (hw_int : Integrable fun v ↦ w v * f t x v) (hwx_int : Integrable fun v ↦ (w v * f t x v) • v)
    (hw'_int : ∀ i, Integrable fun v ↦ w' v i * f t x v)
    (hwv_int : ∀ i, Integrable fun v ↦ w v * fderiv ℝ (f t x) v e1(i))
    (hdec : Tendsto (fun v ↦ w v * f t x v) (cocompact Ed(d)) (𝓝 0)) :
    HasDerivAt (fun s ↦ ∫ v, w v * f s x v) (∫ v, w v * deriv (f · x v) t) t ∧
    (∀ y ∈ ball x δ, Integrable fun v ↦ (w v * f t y v) • v) ∧
    deriv (fun s ↦ ∫ v, w v * f s x v) t +
      ∑ i, fderiv ℝ (fun y ↦ ∫ v, w v * v i * f t y v) x e1(i) =
      ∫ v, ⟪w' v, E t x⟫ * f t x v := by
  obtain ⟨hct, hcx, hdt, hdx, hdv, hcdt, hcdx, _⟩ := contDiffOn_prod_partials hε hδ hf
  have hsb {L : Ed(d) →L[ℝ] ℝ} {u : Ed(d)} {b : ℝ} (hb : ‖L‖ * |w u| * ‖u‖ ≤ b) (i : Fin d) :
      ‖(w u * u i) • L‖ ≤ b ∧ |w u * u i * L e1(i)| ≤ b := by
    have h1 := mul_le_mul_of_nonneg_left
      (by simpa [norm_eq_abs] using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖) (abs_nonneg (w u))
    have h2 : |w u| * |u i| * ‖L‖ ≤ b :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg L)).trans (by linarith)
    refine ⟨by rwa [norm_smul, norm_eq_abs, abs_mul], ?_⟩; rw [abs_mul, abs_mul, ← norm_eq_abs]
    have hL : ‖L e1(i)‖ ≤ ‖L‖ := by simpa [PiLp.norm_single] using L.le_opNorm e1(i)
    exact (mul_le_mul_of_nonneg_left hL (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans h2
  have hwt : HasDerivAt (fun s ↦ ∫ v, w v * f s x v) (∫ v, w v * deriv (f · x v) t) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hε)
      (eventually_of_mem (ball_mem_nhds t hε) fun s hs ↦ (hw.mul (hct s hs)).aestronglyMeasurable)
      hw_int (hw.mul hcdt).aestronglyMeasurable
      (ae_of_all _ fun v s hs ↦ by simpa [norm_eq_abs] using hbt s hs v) hbt_int
      (ae_of_all _ fun v s hs ↦ (hdt s hs v).hasDerivAt.const_mul (w v))).2
  have hmt : Integrable fun v ↦ w v * deriv (f · x v) t :=
    hbt_int.mono' (hw.mul hcdt).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa [norm_eq_abs] using hbt t (mem_ball_self hε) v)
  have hInt_ball (y) (hy : y ∈ ball x δ) : Integrable fun v ↦ (w v * f t y v) • v :=
    integrable_smul_id_of_bound (g := fun z v ↦ w v * f t z v) hδ hy
      ((hw.mul (hcx y hy)).smul continuous_id).aestronglyMeasurable hwx_int hbx_int
      (fun z hz v ↦ (hdx z hz v).const_mul (w v)) fun z hz v ↦ by
        rw [((hdx z hz v).hasFDerivAt.const_mul (w v)).fderiv, norm_smul, norm_eq_abs,
          mul_comm |w v|]; exact hbx z hz v
  have hterm_int (i : Fin d) : Integrable fun v ↦ w v * v i * fderiv ℝ (f t · v) x e1(i) :=
    hbx_int.mono' (((hw.mul (proj d i).continuous).mul
      ((ContinuousLinearMap.apply ℝ ℝ e1(i)).continuous.comp hcdx)).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ (hsb (hbx x (mem_ball_self hδ) v) i).2)
  have hdiv (i : Fin d) : fderiv ℝ (fun y ↦ ∫ v, w v * v i * f t y v) x e1(i) =
      ∫ v, w v * v i * fderiv ℝ (f t · v) x e1(i) := by
    have hxi : Integrable fun v ↦ w v * v i * f t x v :=
      ((proj d i).integrable_comp hwx_int).congr (ae_of_all _ fun _ ↦ by
        simp only [proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm, mul_assoc])
    have hmc : Continuous fun v ↦ (w v * v i) • fderiv ℝ (f t · v) x :=
      (hw.mul (proj d i).continuous).smul hcdx
    have hsp : HasFDerivAt (fun y ↦ ∫ v, w v * v i * f t y v)
        (∫ v, (w v * v i) • fderiv ℝ (f t · v) x) x :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x hδ)
        (eventually_of_mem (ball_mem_nhds x hδ) fun z hz ↦
          ((hw.mul (proj d i).continuous).mul (hcx z hz)).aestronglyMeasurable)
        hxi hmc.aestronglyMeasurable (ae_of_all _ fun v z hz ↦ (hsb (hbx z hz v) i).1) hbx_int
        (ae_of_all _ fun v z hz ↦ (hdx z hz v).hasFDerivAt.const_mul (w v * v i))
    rw [hsp.fderiv]; exact ((ContinuousLinearMap.apply ℝ ℝ e1(i)).integral_comp_comm
      (hbx_int.mono' hmc.aestronglyMeasurable
        (ae_of_all _ fun v ↦ (hsb (hbx x (mem_ball_self hδ) v) i).1))).symm
  have hlin_x (v : Ed(d)) : w v * fderiv ℝ (f t · v) x v =
      ∑ i, w v * v i * fderiv ℝ (f t · v) x e1(i) := by
    rw [vector_repr_fderiv, Finset.mul_sum]; congr 1; ext i; ring
  have hx_int : Integrable fun v ↦ w v * fderiv ℝ (f t · v) x v :=
    (integrable_finsetSum _ fun i _ ↦ hterm_int i).congr (ae_of_all _ fun v ↦ (hlin_x v).symm)
  have hg_deriv (v u : Ed(d)) : fderiv ℝ (fun z ↦ w z * f t x z) v u =
      ⟪w' v, u⟫ * f t x v + w v * fderiv ℝ (f t x) v u := by
    have hm : HasFDerivAt (fun z ↦ w z * f t x z) _ v := (hw_fderiv v).mul (hdv v).hasFDerivAt
    rw [hm.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change w v * fderiv ℝ (f t x) v u + f t x v * ⟪w' v, u⟫ = _; ring
  have hw'_E_int : Integrable fun v ↦ ⟪w' v, E t x⟫ * f t x v := by
    rw [show (fun v ↦ ⟪w' v, E t x⟫ * f t x v) = fun v ↦ ∑ i, (E t x) i * (w' v i * f t x v) from
      funext fun v ↦ by
        conv_lhs => rw [basis_sum_Ed (E t x), inner_sum]
        simp only [inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial,
          Finset.sum_mul]; congr 1; ext i; ring]
    exact integrable_finsetSum _ fun i _ ↦ (hw'_int i).const_mul _
  have hvp_w (v : Ed(d)) : w v * fderiv ℝ (f t x) v (E t x) =
      -(w v * deriv (f · x v) t + w v * fderiv ℝ (f t · v) x v) := by
    have h := hvp v; rw [vlasovTransportEval_apply] at h; linear_combination w v * h
  have hev_int : Integrable fun v ↦ w v * fderiv ℝ (f t x) v (E t x) :=
    ((hmt.add hx_int).neg).congr (ae_of_all _ fun v ↦ (hvp_w v).symm)
  have hvp_int : (∫ v, w v * deriv (f · x v) t) + (∫ v, w v * fderiv ℝ (f t · v) x v) +
      ∫ v, w v * fderiv ℝ (f t x) v (E t x) = 0 := by
    have h12 : Integrable fun v ↦ w v * deriv (f · x v) t + w v * fderiv ℝ (f t · v) x v :=
      hmt.add hx_int
    rw [← integral_add hmt hx_int, ← integral_add h12 hev_int]
    exact integral_eq_zero_of_ae (ae_of_all _ fun v ↦ by dsimp; linarith [hvp_w v])
  have hg_ibp : ∫ v, fderiv ℝ (fun z ↦ w z * f t x z) v (E t x) = 0 :=
    integral_fderiv_dir_eq_zero (E t x) (fun v ↦ (hw_fderiv v).differentiableAt.mul (hdv v))
      (fun i ↦ by
        rw [show (fun v ↦ fderiv ℝ (fun z ↦ w z * f t x z) v e1(i)) =
            fun v ↦ w' v i * f t x v + w v * fderiv ℝ (f t x) v e1(i) from
          funext fun v ↦ by rw [hg_deriv, EuclideanSpace.inner_single_right]; simp]
        exact (hw'_int i).add (hwv_int i)) hdec
  rw [show (fun v ↦ fderiv ℝ (fun z ↦ w z * f t x z) v (E t x)) =
      fun v ↦ ⟪w' v, E t x⟫ * f t x v + w v * fderiv ℝ (f t x) v (E t x) from
    funext fun v ↦ hg_deriv v (E t x), integral_add hw'_E_int hev_int] at hg_ibp
  refine ⟨hwt, hInt_ball, ?_⟩
  rw [hwt.deriv]; simp_rw [hdiv, ← integral_finsetSum _ fun i _ ↦ hterm_int i, ← hlin_x]
  linarith

private lemma hasFDerivAt_half_norm_sq {d : ℕ} (v : Ed(d)) :
    HasFDerivAt (fun u : Ed(d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ v) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hid : (fun h : Ed(d) ↦ (1 / 2 : ℝ) * ‖v + h‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 -
      innerSL ℝ v h) = fun h : Ed(d) ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h; rw [norm_add_sq_real, innerSL_apply_apply]; ring
  rw [hid, Asymptotics.isLittleO_iff]
  intro c hc
  refine eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < 2 * c)) fun h hh ↦ ?_
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

/-- Local mass conservation `\eqref{eq:mass}`: `\partial_t \rho + \nabla_x \cdot J = 0`. -/
theorem vlasov_dd_mass_balance {d : ℕ} {E : Vd(d)} {f : Fd(d)} {t ε δ : ℝ} {x : Ed(d)}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2)
      (ball t ε ×ˢ ball x δ ×ˢ univ))
    (hvp : ∀ v, vlasovTransportEval d E f t x v = 0)
    {bt bx : Ed(d) → ℝ} (hbt_int : Integrable bt) (hbx_int : Integrable bx)
    (hbt : ∀ s ∈ ball t ε, ∀ v, |deriv (f · x v) s| ≤ bt v)
    (hbx : ∀ z ∈ ball x δ, ∀ v, ‖fderiv ℝ (f t · v) z‖ * ‖v‖ ≤ bx v)
    (hρ_int : Integrable fun v ↦ f t x v) (hJ_int : Integrable fun v ↦ f t x v • v)
    (hv_int : ∀ i, Integrable fun v ↦ fderiv ℝ (f t x) v e1(i))
    (hdec : Tendsto (fun v ↦ f t x v) (cocompact Ed(d)) (𝓝 0)) :
    deriv (ρd d f · x) t + ∑ i, fderiv ℝ (fun y ↦ Jd d f t y i) x e1(i) = 0 := by
  obtain ⟨_, hInt_ball, hbal⟩ := vlasov_dd_weighted_balance hε hδ (fun _ ↦ 1) (fun _ ↦ 0)
    continuous_const (fun v ↦ by simpa using hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) v) hf hvp
    hbt_int hbx_int (by simpa using hbt) (by simpa using hbx) (by simpa using hρ_int)
    (by simpa using hJ_int) (fun _ ↦ by simp)
    (by simpa using hv_int) (by simpa using hdec)
  have hJ_comp (i : Fin d) :
      (fun y ↦ ∫ v, 1 * v i * f t y v) =ᶠ[𝓝 x] fun y ↦ Jd d f t y i :=
    eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦ by
      dsimp only
      rw [macroCurrent_apply, proj_integral_smul i (by simpa using hInt_ball y hy)]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  simp only [one_mul, inner_zero_left, zero_mul, integral_zero] at hbal
  have hρ_eq : (fun s ↦ ∫ v, f s x v) = fun s ↦ ρd d f s x :=
    funext fun s ↦ (vlasovMacroscopicDensity_apply d f s x).symm
  rw [hρ_eq] at hbal
  convert hbal using 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← (hJ_comp i).fderiv_eq]; simp

/-- Local momentum balance `\eqref{eq:mom}`:
`\partial_t J_j + \nabla_x \cdot \sigma_{\cdot j} = \rho E_j`. -/
theorem vlasov_dd_momentum_balance {d : ℕ} {E : Vd(d)} {f : Fd(d)} {t ε δ : ℝ} {x : Ed(d)}
    (j : Fin d) (hε : 0 < ε) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2)
      (ball t ε ×ˢ ball x δ ×ˢ univ))
    (hvp : ∀ v, vlasovTransportEval d E f t x v = 0)
    {bt bx : Ed(d) → ℝ} (hbt_int : Integrable bt) (hbx_int : Integrable bx)
    (hbt : ∀ s ∈ ball t ε, ∀ v, |v j * deriv (f · x v) s| ≤ bt v)
    (hbx : ∀ z ∈ ball x δ, ∀ v, ‖fderiv ℝ (f t · v) z‖ * |v j| * ‖v‖ ≤ bx v)
    (hJ_ball : ∀ s ∈ ball t ε, Integrable fun v ↦ f s x v • v)
    (hρ_int : Integrable fun v ↦ f t x v)
    (hσ_int : Integrable fun v ↦ (v j * f t x v) • v)
    (hv_int : ∀ i, Integrable fun v ↦ v j * fderiv ℝ (f t x) v e1(i))
    (hdec : Tendsto (fun v ↦ v j * f t x v) (cocompact Ed(d)) (𝓝 0)) :
    deriv (fun s ↦ Jd d f s x j) t + ∑ i, fderiv ℝ (fun y ↦ σd d f t y i j) x e1(i) =
      ρd d f t x * E t x j := by
  have hw_fd : ∀ v : Ed(d), HasFDerivAt (fun u : Ed(d) ↦ u j) (innerSL ℝ e1(j)) v := fun v ↦ by
    have hp : innerSL ℝ e1(j) = proj d j := by
      ext u; simp [proj, PiLp.proj_apply, EuclideanSpace.inner_single_left]
    rw [hp]; exact (proj d j).hasFDerivAt
  have hJ0 := hJ_ball t (mem_ball_self hε)
  obtain ⟨_, _, hbal⟩ := vlasov_dd_weighted_balance hε hδ (fun v ↦ v j) (fun _ ↦ e1(j))
    (proj d j).continuous hw_fd hf hvp hbt_int hbx_int hbt hbx
    ((proj d j).integrable_comp hJ0 |>.congr (ae_of_all _ fun v ↦ by
      simp [proj, PiLp.proj_apply, mul_comm]))
    hσ_int
    (fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa using hρ_int
      · simp [hij])
    hv_int hdec
  have hJt : (fun s ↦ ∫ v, v j * f s x v) =ᶠ[𝓝 t] fun s ↦ Jd d f s x j :=
    eventually_of_mem (ball_mem_nhds t hε) fun s hs ↦ by
      dsimp only
      rw [macroCurrent_apply, proj_integral_smul j (hJ_ball s hs)]
      exact integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)
  have hσ_eq (i : Fin d) :
      (fun y ↦ ∫ v, v j * v i * f t y v) = fun y ↦ σd d f t y i j :=
    funext fun y ↦ by
      rw [macroStress_apply]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [mul_comm])
  have hRHS : (∫ v, ⟪e1(j), E t x⟫ * f t x v) = ρd d f t x * E t x j := by
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [integral_const_mul, vlasovMacroscopicDensity_apply, mul_comm]
  rw [hJt.deriv_eq, hRHS] at hbal
  simpa only [hσ_eq] using hbal

/-- Local kinetic energy balance: `\partial_t \kappa + \nabla_x \cdot Q = E \cdot J`. -/
theorem vlasov_dd_kinetic_energy_balance {d : ℕ} {E : Vd(d)} {f : Fd(d)} {t ε δ : ℝ} {x : Ed(d)}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2)
      (ball t ε ×ˢ ball x δ ×ˢ univ))
    (hvp : ∀ v, vlasovTransportEval d E f t x v = 0)
    {bt bx : Ed(d) → ℝ} (hbt_int : Integrable bt) (hbx_int : Integrable bx)
    (hbt : ∀ s ∈ ball t ε, ∀ v, |(1 / 2 : ℝ) * ‖v‖ ^ 2 * deriv (f · x v) s| ≤ bt v)
    (hbx : ∀ z ∈ ball x δ, ∀ v,
      ‖fderiv ℝ (f t · v) z‖ * |(1 / 2 : ℝ) * ‖v‖ ^ 2| * ‖v‖ ≤ bx v)
    (hJ_int : Integrable fun v ↦ f t x v • v)
    (hκ_int : Integrable fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * f t x v)
    (hQ_int : Integrable fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2 * f t x v) • v)
    (hv_int : ∀ i, Integrable fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * fderiv ℝ (f t x) v e1(i))
    (hdec : Tendsto (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * f t x v) (cocompact Ed(d)) (𝓝 0)) :
    deriv (κd d f · x) t + ∑ i, fderiv ℝ (fun y ↦ Qd d f t y i) x e1(i) =
      ⟪E t x, Jd d f t x⟫ := by
  obtain ⟨_, hInt_ball, hbal⟩ := vlasov_dd_weighted_balance hε hδ
    (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (fun v ↦ v)
    (continuous_const.mul (continuous_norm.pow 2)) hasFDerivAt_half_norm_sq hf hvp
    hbt_int hbx_int hbt hbx hκ_int hQ_int
    (fun i ↦ ((proj d i).integrable_comp hJ_int).congr (ae_of_all _ fun v ↦ by
      simp [proj, PiLp.proj_apply, mul_comm]))
    hv_int hdec
  have hκt : (fun s ↦ ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * f s x v) = fun s ↦ κd d f s x :=
    funext fun s ↦ by
      rw [macroKineticEnergy_apply, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hQ_comp (i : Fin d) :
      (fun y ↦ ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * v i * f t y v) =ᶠ[𝓝 x] fun y ↦ Qd d f t y i :=
    eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦ by
      dsimp only
      have h2 : Integrable fun v : Ed(d) ↦ (‖v‖ ^ 2 * f t y v) • v :=
        ((hInt_ball y hy).smul (2 : ℝ)).congr (ae_of_all _ fun v ↦ by
          simp only [Pi.smul_apply, ← smul_assoc, smul_eq_mul]; congr 1; ring)
      rw [macroEnergyFlux_apply, PiLp.smul_apply, smul_eq_mul,
        proj_integral_smul i h2, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  have hRHS : (∫ v, ⟪v, E t x⟫ * f t x v) = ⟪E t x, Jd d f t x⟫ := by
    rw [show (fun v ↦ ⟪v, E t x⟫ * f t x v) = fun v ↦ innerSL ℝ (E t x) (f t x v • v) from
      funext fun v ↦ by simp [real_inner_comm, mul_comm],
      (innerSL ℝ (E t x)).integral_comp_comm hJ_int]; rfl
  rw [hκt, hRHS] at hbal
  convert hbal using 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(hQ_comp i).fderiv_eq]

/-- Repaired local total energy balance `\eqref{eq:ener}`:
`\partial_t e + \nabla_x \cdot Q = E \cdot (\partial_t E + J)`. -/
theorem vlasov_dd_total_energy_balance {d : ℕ} {E : Vd(d)} {f : Fd(d)} {t ε δ : ℝ} {x : Ed(d)}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2)
      (ball t ε ×ˢ ball x δ ×ˢ univ))
    (hE_diff : DifferentiableAt ℝ (E · x) t)
    (hvp : ∀ v, vlasovTransportEval d E f t x v = 0)
    {bt bx : Ed(d) → ℝ} (hbt_int : Integrable bt) (hbx_int : Integrable bx)
    (hbt : ∀ s ∈ ball t ε, ∀ v, |(1 / 2 : ℝ) * ‖v‖ ^ 2 * deriv (f · x v) s| ≤ bt v)
    (hbx : ∀ z ∈ ball x δ, ∀ v,
      ‖fderiv ℝ (f t · v) z‖ * |(1 / 2 : ℝ) * ‖v‖ ^ 2| * ‖v‖ ≤ bx v)
    (hJ_int : Integrable fun v ↦ f t x v • v)
    (hκ_int : Integrable fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * f t x v)
    (hQ_int : Integrable fun v ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2 * f t x v) • v)
    (hv_int : ∀ i, Integrable fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * fderiv ℝ (f t x) v e1(i))
    (hdec : Tendsto (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * f t x v) (cocompact Ed(d)) (𝓝 0)) :
    deriv (ed d f E · x) t + ∑ i, fderiv ℝ (fun y ↦ Qd d f t y i) x e1(i) =
      ⟪E t x, deriv (E · x) t + Jd d f t x⟫ := by
  have hκ_diff : DifferentiableAt ℝ (κd d f · x) t := by
    have hw := (vlasov_dd_weighted_balance hε hδ (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (fun v ↦ v)
      (continuous_const.mul (continuous_norm.pow 2)) hasFDerivAt_half_norm_sq hf hvp
      hbt_int hbx_int hbt hbx hκ_int hQ_int
      (fun i ↦ ((proj d i).integrable_comp hJ_int).congr (ae_of_all _ fun v ↦ by
        simp [proj, PiLp.proj_apply, mul_comm])) hv_int hdec).1.differentiableAt
    convert hw using 1
    ext s; rw [macroKineticEnergy_apply, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hE_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖E s x‖ ^ 2)
      ⟪E t x, deriv (E · x) t⟫ t := by
    exact (hasFDerivAt_half_norm_sq (E t x)).comp_hasDerivAt t hE_diff.hasDerivAt
  have he_deriv : deriv (ed d f E · x) t =
      deriv (κd d f · x) t + ⟪E t x, deriv (E · x) t⟫ := by
    have he_fn : (fun s ↦ ed d f E s x) =
        (fun s ↦ κd d f s x) + (fun s ↦ (1 / 2 : ℝ) * ‖E s x‖ ^ 2) :=
      funext fun s ↦ macroTotalEnergy_apply d f E s x
    rw [he_fn, deriv_add hκ_diff hE_sq.differentiableAt, hE_sq.deriv]
  rw [he_deriv, add_right_comm, vlasov_dd_kinetic_energy_balance hε hδ hf hvp hbt_int hbx_int
    hbt hbx hJ_int hκ_int hQ_int hv_int hdec, inner_add_right, add_comm]

/-- Explicit smooth electron distribution solving `\eqref{vlasov1}`–`\eqref{poisson}` while
violating `\eqref{eq:ener}` locally. -/
@[expose] noncomputable def fEx (t _x v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v - t) ^ 2 / 2)
/-- Electrostatic potential `\phi(x, t) = -x` for the `\eqref{eq:ener}` counterexample. -/
@[expose] noncomputable def φEx (_t x : ℝ) : ℝ := -x
theorem φEx_def (t : ℝ) : φEx t = fun x ↦ -x := rfl
/-- Uniform electric field `E = -\partial_x \phi \equiv 1` for the `\eqref{eq:ener}` counterexample.
-/
@[expose] noncomputable def EEx (t x : ℝ) : ℝ := -deriv (φEx t) x
/-- Uniform ion background charge density `\rho_0 = 1` for the `\eqref{eq:ener}` counterexample.
-/
@[expose] def ρ0Ex : ℝ := 1
theorem ρ0Ex_def : ρ0Ex = 1 := rfl

private theorem fEx_eq_gaussian_shift (t x v : ℝ) :
    fEx t x v = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (v - t) ^ 2) := by
  simp only [fEx]; ring_nf

private theorem vlasovMass1D_fEx (t x : ℝ) : vlasovMass1D fEx t x = 1 := by
  rw [vlasovMass1D_apply]
  simp_rw [fEx_eq_gaussian_shift]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) t,
    integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

private theorem EEx_eq_one (t x : ℝ) : EEx t x = 1 := by
  have hd : HasDerivAt (φEx t) (-1) x := (hasDerivAt_id' x).neg
  rw [EEx, hd.deriv]; norm_num

private theorem tendsto_mul_exp_half_sq_atTop :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ ((1 / 2 : ℝ) * u) ^ 1 * Real.exp (-((1 / 2 : ℝ) * u)))
      atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h0.const_mul 4)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦
      mul_nonneg (by linarith) (Real.exp_pos _).le)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
  have hle : (1 / 2 : ℝ) * u ≤ (1 / 2 : ℝ) * u ^ 2 := by nlinarith
  calc u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ u * Real.exp (-((1 / 2 : ℝ) * u)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    _ ≤ 4 * (2⁻¹ * u * Real.exp (-(2⁻¹ * u))) := by
        have := Real.exp_pos (-(2⁻¹ * u)); nlinarith

private theorem gaussian_odd_integral_zero :
    ∫ u : ℝ, u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) = 0 := by
  have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2))
      (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) u := fun u ↦ by
    convert ((hasDerivAt_pow 2 u).const_mul (-(1 / 2 : ℝ))).exp.neg using 1
    dsimp; ring
  have hint : Integrable fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hdecay : Tendsto (fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
      |>.comp (tendsto_pow_atTop two_ne_zero))).neg.trans (by simp)
  have hdecay' : Tendsto (fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atBot (𝓝 0) := by
    have hcomp := hdecay.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, neg_sq] using hcomp
  exact integral_hasDerivAt_eq_zero hder hint hdecay hdecay'

private theorem gaussian_sq_integral :
    ∫ u : ℝ, u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.sqrt (2 * Real.pi) := by
  have hder : ∀ u : ℝ, HasDerivAt (fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2))
      (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) u := fun u ↦ by
    convert ((hasDerivAt_pow 2 u).const_mul (-(1 / 2 : ℝ))).exp.neg using 1
    dsimp; ring
  have hg_int : Integrable fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).neg
  have hvg'_int : Integrable fun u : ℝ ↦ u * (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
    simpa [sq, mul_assoc, mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2)
  have htop : Tendsto (fun u : ℝ ↦ u * -Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) := by
    simpa [mul_neg] using tendsto_mul_exp_half_sq_atTop.neg
  have hbot : Tendsto (fun u : ℝ ↦ u * -Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atBot (𝓝 0) := by
    have hcomp := tendsto_mul_exp_half_sq_atTop.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def, neg_sq] using hcomp
  have hibp := integral_mul_hasDerivAt_eq_neg hder hg_int hvg'_int htop hbot
  simp_rw [← mul_assoc, ← sq] at hibp
  rw [hibp, integral_neg, neg_neg, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]

private theorem vlasovTotalEnergy1D_fEx (t x : ℝ) :
    vlasovTotalEnergy1D fEx EEx t x = 1 + t ^ 2 / 2 := by
  rw [vlasovTotalEnergy1D_apply, vlasovKineticEnergy1D_apply, EEx_eq_one]
  simp_rw [fEx_eq_gaussian_shift,
    show ∀ v : ℝ, v ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (v - t) ^ 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (((v - t) + t) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (v - t) ^ 2)) from
      fun _ ↦ by ring]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u ↦ (u + t) ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) t]
  have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : Integrable fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : Integrable fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    simpa [mul_comm] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2)
  let g2 : ℝ → ℝ := fun u ↦ u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  let g1 : ℝ → ℝ := fun u ↦ (2 * t) * (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
  let g0 : ℝ → ℝ := fun u ↦ t ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hexp : (fun u : ℝ ↦ (u + t) ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
      fun u : ℝ ↦ (g2 u + g1 u) + g0 u := by
    ext u; dsimp [g2, g1, g0]; ring
  rw [hexp, integral_add (f := fun u ↦ g2 u + g1 u) (g := g0)
      (h2.add (h1.const_mul (2 * t))) (h0.const_mul (t ^ 2)),
    integral_add (f := g2) (g := g1) h2 (h1.const_mul (2 * t))]
  dsimp only [g2, g1, g0]
  rw [integral_const_mul, integral_const_mul,
    gaussian_sq_integral, gaussian_odd_integral_zero, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [hpi]; field_simp [hne]; ring

/-- Explicit smooth counterexample demonstrating that literal `\eqref{eq:ener}`
`\partial_t e + \partial_x Q = 0` fails locally for a genuine Vlasov–Poisson solution
`(fEx, φEx, EEx, ρ0Ex)`, whereas the repaired balance law gives `1`. -/
theorem erratum_eq_ener_counterexample :
    (∀ t x v, vlasovTransport1D EEx fEx t x v = 0) ∧
    (∀ t x, EEx t x = -deriv (φEx t) x) ∧
    (∀ t x, -deriv (deriv (φEx t)) x = vlasovMass1D fEx t x - ρ0Ex) ∧
    deriv (vlasovTotalEnergy1D fEx EEx · 0) 1 + deriv (vlasovEnergyFlux1D fEx 1) 0 = 1 ∧
    deriv (vlasovTotalEnergy1D fEx EEx · 0) 1 + deriv (vlasovEnergyFlux1D fEx 1) 0 ≠ 0 := by
  have hvp : ∀ t x v, vlasovTransport1D EEx fEx t x v = 0 := by
    intro t x v
    have hdt : HasDerivAt (fEx · x v)
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(v - t) ^ 2 / 2) * (v - t))) t := by
      have hi : HasDerivAt (fun s : ℝ ↦ -(v - s) ^ 2 / 2) (v - t) t := by
        convert (((hasDerivAt_const t v).sub (hasDerivAt_id' t)).pow 2).neg.div_const 2 using 1
        dsimp; ring
      exact (hi.exp).const_mul _
    have hdx : HasDerivAt (fEx t · v) 0 x := hasDerivAt_const x _
    have hdv : HasDerivAt (fEx t x)
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(v - t) ^ 2 / 2) * (-(v - t)))) v := by
      have hi : HasDerivAt (fun u : ℝ ↦ -(u - t) ^ 2 / 2) (-(v - t)) v := by
        convert (((hasDerivAt_id' v).sub (hasDerivAt_const v t)).pow 2).neg.div_const 2 using 1
        dsimp; ring
      exact (hi.exp).const_mul _
    rw [vlasovTransport1D_apply, hdt.deriv, hdx.deriv, hdv.deriv, EEx_eq_one]; ring
  have hpois : ∀ t x, -deriv (deriv (φEx t)) x = vlasovMass1D fEx t x - ρ0Ex := by
    intro t x
    have hd1 : deriv (φEx t) = fun _ ↦ -1 := funext fun y ↦ by
      have h : HasDerivAt (φEx t) (-1) y := (hasDerivAt_id' y).neg
      exact h.deriv
    rw [hd1, deriv_const, neg_zero, vlasovMass1D_fEx, ρ0Ex_def, sub_self]
  have het : deriv (vlasovTotalEnergy1D fEx EEx · 0) 1 = 1 := by
    have hfn : (vlasovTotalEnergy1D fEx EEx · 0) = fun s : ℝ ↦ 1 + s ^ 2 / 2 :=
      funext fun s ↦ vlasovTotalEnergy1D_fEx s 0
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) 1 1 := by
      convert ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).const_add 1 using 1; norm_num
    rw [hfn, hd.deriv]
  have hqx : deriv (vlasovEnergyFlux1D fEx 1) 0 = 0 := by
    have hfn : vlasovEnergyFlux1D fEx 1 = fun _ : ℝ ↦ vlasovEnergyFlux1D fEx 1 0 := rfl
    rw [hfn, deriv_const]
  refine ⟨hvp, fun _ _ ↦ rfl, hpois, by rw [het, hqx, add_zero], ?_⟩
  rw [het, hqx, add_zero]; norm_num

private lemma integrable_poly_exp_Ed1 (C : ℝ) :
    Integrable fun v : Ed(1) ↦ C * (2 + (v 0) ^ 4) * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) := by
  have h0 : Integrable fun r : ℝ ↦ (2 * C) * Real.exp (-(1 / 4 : ℝ) * r ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 * C)
  have h4 : Integrable fun r : ℝ ↦ C * (r ^ 4 * Real.exp (-(1 / 4 : ℝ) * r ^ 2)) := by
    have hr := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (-1 : ℝ) < 4)
    exact (hr.congr (ae_of_all _ fun r ↦ by norm_cast)).const_mul C
  have hcomb : Integrable fun r : ℝ ↦ C * (2 + r ^ 4) * Real.exp (-(1 / 4 : ℝ) * r ^ 2) :=
    (h0.add h4).congr (ae_of_all _ fun r ↦ by dsimp only [Pi.add_apply]; ring)
  exact (mp_equiv1D.integrable_comp_emb equiv1D.measurableEmbedding).mpr hcomb

private lemma fEx_exp_bound {s : ℝ} (hs : s ∈ ball (1 : ℝ) 1) (u : ℝ) :
    Real.exp (-(u - s) ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
  have h : |s - 1| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
  have h12 := abs_lt.mp h
  have hs_sq : s ^ 2 ≤ 4 := by nlinarith
  have hquad : -(u - s) ^ 2 / 2 ≤ -(1 / 4 : ℝ) * u ^ 2 + 2 := by
    nlinarith [sq_nonneg (u - 2 * s)]
  calc Real.exp (-(u - s) ^ 2 / 2) ≤ Real.exp (-(1 / 4 : ℝ) * u ^ 2 + 2) :=
        Real.exp_le_exp.mpr hquad
    _ = Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by rw [Real.exp_add]; ring

private lemma poly_abs_le_two_add_pow4 (u : ℝ) :
    (1 + u ^ 2) * (|u| + 2) ≤ 6 * (2 + u ^ 4) := by
  have h1 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have h2 : u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
  have h3 : |u| * u ^ 2 ≤ 1 + u ^ 4 := by
    rcases le_or_gt |u| 1 with hu | hu
    · have husq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2), abs_nonneg u]
    · have h4 : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith [mul_le_mul_of_nonneg_right hu.le (sq_nonneg u)]
  have h4 : 0 ≤ u ^ 4 := by positivity
  have hexp : (1 + u ^ 2) * (|u| + 2) = |u| + |u| * u ^ 2 + 2 + 2 * u ^ 2 := by ring
  have hrhs : 6 * (2 + u ^ 4) = 12 + 6 * u ^ 4 := by ring
  linarith

/-- Joint non-vacuity witness: all hypotheses of `vlasov_dd_mass_balance`,
`vlasov_dd_momentum_balance`, `vlasov_dd_kinetic_energy_balance`, and
`vlasov_dd_total_energy_balance` hold simultaneously at `d = 1` on the smooth Vlasov–Poisson
solution `(liftField1D EEx, liftScalar1D fEx)`, where `⟪E, ∂_t E + J⟫ = 1`. -/
theorem liftScalar1D_fEx_balance_witness :
    let f := liftScalar1D fEx
    let E := liftField1D EEx
    (∀ v, vlasovTransportEval 1 E f 1 0 v = 0) ∧
    deriv (vlasovMacroscopicDensity 1 f · 0) 1 +
      ∑ i : Fin 1, fderiv ℝ (fun y ↦ macroCurrent 1 f 1 y i) 0 e1(i) = 0 ∧
    deriv (fun s ↦ macroCurrent 1 f s 0 0) 1 +
      ∑ i : Fin 1, fderiv ℝ (fun y ↦ macroStress 1 f 1 y i 0) 0 e1(i) =
        vlasovMacroscopicDensity 1 f 1 0 * E 1 0 0 ∧
    deriv (macroKineticEnergy 1 f · 0) 1 +
      ∑ i : Fin 1, fderiv ℝ (fun y ↦ macroEnergyFlux 1 f 1 y i) 0 e1(i) =
        ⟪E 1 0, macroCurrent 1 f 1 0⟫ ∧
    deriv (macroTotalEnergy 1 f E · 0) 1 +
      ∑ i : Fin 1, fderiv ℝ (fun y ↦ macroEnergyFlux 1 f 1 y i) 0 e1(i) =
        ⟪E 1 0, deriv (E · 0) 1 + macroCurrent 1 f 1 0⟫ ∧
    ⟪E 1 0, deriv (E · 0) 1 + macroCurrent 1 f 1 0⟫ = 1 := by
  intro f E
  let C : ℝ := 6 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2)
  let bt : Ed(1) → ℝ := fun v ↦ C * (2 + (v 0) ^ 4) * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)
  have hbt_int : Integrable bt := integrable_poly_exp_Ed1 C
  have hbx_int : Integrable (0 : Ed(1) → ℝ) := integrable_zero _ _ _
  have hEd : (1 : ℝ) > 0 := one_pos
  have hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(1) × Ed(1) ↦ f p.1 p.2.1 p.2.2)
      (ball (1 : ℝ) 1 ×ˢ ball (0 : Ed(1)) 1 ×ˢ univ) := by
    let L : ℝ × Ed(1) × Ed(1) →L[ℝ] ℝ :=
      ((proj 1 0).comp ((ContinuousLinearMap.snd ℝ (Ed(1)) (Ed(1))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Ed(1) × Ed(1))))) -
        ContinuousLinearMap.fst ℝ ℝ (Ed(1) × Ed(1))
    have hsmooth : ContDiff ℝ (1 : ℕ∞) (fun p : ℝ × Ed(1) × Ed(1) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(L p) ^ 2 / 2)) :=
      contDiff_const.mul ((((L.contDiff (n := (1 : ℕ∞))).pow 2).neg.div_const 2).exp)
    exact hsmooth.contDiffOn.congr fun p _ ↦ by
      simp [f, liftScalar1D_apply, fEx, L, proj, PiLp.proj_apply]
  have hvp_1d := erratum_eq_ener_counterexample.1
  have hdt_eq : ∀ s x v, HasDerivAt (fEx · x v)
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(v - s) ^ 2 / 2) * (v - s))) s := by
    intro s x v
    have hi : HasDerivAt (fun r : ℝ ↦ -(v - r) ^ 2 / 2) (v - s) s := by
      convert (((hasDerivAt_const s v).sub (hasDerivAt_id' s)).pow 2).neg.div_const 2 using 1
      dsimp; ring
    exact hi.exp.const_mul _
  have hdv_eq : ∀ t x v, HasDerivAt (fEx t x)
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(v - t) ^ 2 / 2) * (-(v - t)))) v := by
    intro t x v
    have hi : HasDerivAt (fun u : ℝ ↦ -(u - t) ^ 2 / 2) (-(v - t)) v := by
      convert (((hasDerivAt_id' v).sub (hasDerivAt_const v t)).pow 2).neg.div_const 2 using 1
      dsimp; ring
    exact hi.exp.const_mul _
  have hvp : ∀ v : Ed(1), vlasovTransportEval 1 E f 1 0 v = 0 := by
    intro v
    have hx : DifferentiableAt ℝ (fEx 1 · (v 0)) (0 : ℝ) := differentiableAt_const _
    have hv : DifferentiableAt ℝ (fEx 1 0) (v 0) := (hdv_eq 1 0 (v 0)).differentiableAt
    rw [show (0 : ℝ) = ((0 : Ed(1)) 0) from rfl, ← vlasovTransport1D_eq_vlasovTransportEval hx hv]
    exact hvp_1d 1 0 (v 0)
  have hdx_zero : ∀ z : Ed(1), ∀ v : Ed(1), fderiv ℝ (f 1 · v) z = 0 := by
    intro z v
    have hc : (fun y : Ed(1) ↦ f 1 y v) = fun _ ↦ fEx 1 0 (v 0) :=
      funext fun y ↦ by simp [f, liftScalar1D_apply, fEx]
    rw [hc]; simp
  have hnorm_v (v : Ed(1)) : ‖v‖ = |v 0| := by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      exact (sq_abs (v 0)).symm
    nlinarith [norm_nonneg v, abs_nonneg (v 0)]
  have hderiv_t_bd (s : ℝ) (hs : s ∈ ball (1 : ℝ) 1) (v : Ed(1)) :
      |deriv (f · 0 v) s| ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) *
        (|v 0| + 2) * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) := by
    have hda : deriv (f · 0 v) s =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(v 0 - s) ^ 2 / 2) * (v 0 - s)) :=
      (hdt_eq s 0 (v 0)).deriv
    have hs_abs : |s| < 2 := by
      have h : |s - 1| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
      have h12 := abs_lt.mp h
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hva : |v 0 - s| ≤ |v 0| + 2 := (abs_sub (v 0) s).trans (by linarith)
    have hexp := fEx_exp_bound hs (v 0)
    rw [hda, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul hexp hva (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
    linarith [show (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) * (|v 0| + 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 * (|v 0| + 2) *
          Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) by ring]
  have hbt_gen (w : Ed(1) → ℝ) (hw : ∀ v, |w v| ≤ 1 + (v 0) ^ 2)
      (s : ℝ) (hs : s ∈ ball (1 : ℝ) 1) (v : Ed(1)) :
      |w v * deriv (f · 0 v) s| ≤ bt v := by
    rw [abs_mul]
    have h1 := mul_le_mul (hw v) (hderiv_t_bd s hs v) (abs_nonneg _) (by positivity)
    have h2 : (1 + (v 0) ^ 2) * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) *
        (|v 0| + 2) * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) ≤ bt v := by
      have hpoly := poly_abs_le_two_add_pow4 (v 0)
      have hpos : 0 ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) *
          Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) := by positivity
      calc _ = ((1 + (v 0) ^ 2) * (|v 0| + 2)) *
              (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) *
                Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) := by ring
        _ ≤ (6 * (2 + (v 0) ^ 4)) *
              (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) *
                Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) := mul_le_mul_of_nonneg_right hpoly hpos
        _ = bt v := by simp only [bt, C]; ring
    exact h1.trans h2
  have hf_slice_cont (s : ℝ) : Continuous fun v : Ed(1) ↦ f s 0 v := by
    refine continuous_const.mul (Real.continuous_exp.comp ?_)
    exact (((((proj 1 0).continuous.sub continuous_const).pow 2).neg).div_const 2)
  have hbase_bd (w : Ed(1) → ℝ) (hwc : Continuous w) (hw : ∀ v : Ed(1), |w v| ≤ 1 + (v 0) ^ 2)
      (s : ℝ) (hs : s ∈ ball (1 : ℝ) 1) :
      Integrable fun v : Ed(1) ↦ w v * f s 0 v := by
    refine hbt_int.mono' (hwc.mul (hf_slice_cont s)).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    have hexp : Real.exp (-(v 0 - s) ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) :=
      fEx_exp_bound hs (v 0)
    have hpoly : 1 + (v 0) ^ 2 ≤ 6 * (2 + (v 0) ^ 4) := by
      have h1 : 1 ≤ |v 0| + 2 := by linarith [abs_nonneg (v 0)]
      exact (le_mul_of_one_le_right (by positivity) h1).trans (poly_abs_le_two_add_pow4 (v 0))
    have hfs : |f s 0 v| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
        Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) := by
      simp only [f, liftScalar1D_apply, fEx, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
    rw [Real.norm_eq_abs, abs_mul]
    calc |w v| * |f s 0 v|
        ≤ (1 + (v 0) ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
            Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) :=
          mul_le_mul (hw v) hfs (abs_nonneg _) (by positivity)
      _ ≤ (6 * (2 + (v 0) ^ 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
            Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = bt v := by simp only [bt, C]; ring
  have hsmul_bd (w : Ed(1) → ℝ) (hwc : Continuous w) (hw : ∀ v : Ed(1), |w v| ≤ 1 + (v 0) ^ 2)
      (s : ℝ) (hs : s ∈ ball (1 : ℝ) 1) :
      Integrable fun v : Ed(1) ↦ (w v * f s 0 v) • v := by
    refine hbt_int.mono' ((hwc.mul (hf_slice_cont s)).smul continuous_id).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    have hexp : Real.exp (-(v 0 - s) ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) :=
      fEx_exp_bound hs (v 0)
    have hpoly : (1 + (v 0) ^ 2) * |v 0| ≤ 6 * (2 + (v 0) ^ 4) := by
      have h1 : |v 0| ≤ |v 0| + 2 := by linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (poly_abs_le_two_add_pow4 (v 0))
    have hfs : |f s 0 v| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
        Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) := by
      simp only [f, liftScalar1D_apply, fEx, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hnorm_v]
    calc |w v| * |f s 0 v| * |v 0|
        ≤ (1 + (v 0) ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
            Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) * |v 0| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hw v) hfs (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = ((1 + (v 0) ^ 2) * |v 0|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
            Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) := by ring
      _ ≤ (6 * (2 + (v 0) ^ 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
            Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = bt v := by simp only [bt, C]; ring
  have hfd_val (v : Ed(1)) : fderiv ℝ (f 1 0) v e1((0 : Fin 1)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(v 0 - 1) ^ 2 / 2) * (-(v 0 - 1))) := by
    have hfd := (hdv_eq 1 0 (v 0)).comp_hasFDerivAt v (proj 1 0).hasFDerivAt
    change fderiv ℝ (fEx 1 0 ∘ ⇑(proj 1 0)) v e1((0 : Fin 1)) = _
    rw [hfd.fderiv]; simp [proj, PiLp.proj_apply]
  have hv_int_gen (w : Ed(1) → ℝ) (hwc : Continuous w) (hw : ∀ v : Ed(1), |w v| ≤ 1 + (v 0) ^ 2)
      (i : Fin 1) : Integrable fun v : Ed(1) ↦ w v * fderiv ℝ (f 1 0) v e1(i) := by
    fin_cases i
    change Integrable fun v : Ed(1) ↦ w v * fderiv ℝ (f 1 0) v e1((0 : Fin 1))
    have hcont : Continuous fun v : Ed(1) ↦ w v * fderiv ℝ (f 1 0) v e1((0 : Fin 1)) := by
      simp_rw [hfd_val]
      refine hwc.mul (continuous_const.mul ((Real.continuous_exp.comp ?_).mul ?_))
      · exact (((((proj 1 0).continuous.sub continuous_const).pow 2).neg).div_const 2)
      · exact ((proj 1 0).continuous.sub continuous_const).neg
    refine hbt_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, hfd_val, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
    have hexp := fEx_exp_bound (mem_ball_self hEd) (v 0)
    have hva : |v 0 - 1| ≤ |v 0| + 2 := (abs_sub (v 0) 1).trans (by rw [abs_one]; linarith)
    have h1 := mul_le_mul hexp hva (abs_nonneg _) (by positivity)
    have h2 : (1 + (v 0) ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(v 0 - 1) ^ 2 / 2) * |v 0 - 1|)) ≤ bt v := by
      have hpoly := poly_abs_le_two_add_pow4 (v 0)
      calc _ ≤ (1 + (v 0) ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) * (|v 0| + 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))))
              (by positivity)
        _ = ((1 + (v 0) ^ 2) * (|v 0| + 2)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) := by
            ring
        _ ≤ (6 * (2 + (v 0) ^ 4)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2)) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = bt v := by simp only [bt, C]; ring
    exact (mul_le_mul_of_nonneg_right (hw v) (by positivity)).trans h2
  have hdec_gen (w : Ed(1) → ℝ) (hw : ∀ v : Ed(1), |w v| ≤ 1 + (v 0) ^ 2) :
      Tendsto (fun v : Ed(1) ↦ w v * f 1 0 v) (cocompact Ed(1)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun r : ℝ ↦ ((1 / 4 : ℝ) * r) ^ 2 * Real.exp (-((1 / 4 : ℝ) * r)))
        atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    have hsq : Tendsto (fun r : ℝ ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) * 32 *
          (((1 / 4 : ℝ) * r) ^ 2 * Real.exp (-((1 / 4 : ℝ) * r)))) atTop (𝓝 0) := by
      simpa using h0.const_mul (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) * 32)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsq.comp tendsto_norm_cocompact_atTop) (Eventually.of_forall fun v ↦ norm_nonneg _) ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with v hv
    have hexp : Real.exp (-(v 0 - 1) ^ 2 / 2) ≤
        Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * (v 0) ^ 2) :=
      fEx_exp_bound (mem_ball_self hEd) (v 0)
    have hfs : |f 1 0 v| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
        Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := by
      simp only [f, liftScalar1D_apply, fEx, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
      rw [hnorm_v, sq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
    have hle_exp : Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) ≤ Real.exp (-((1 / 4 : ℝ) * ‖v‖)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hv0 : 1 ≤ |v 0| := (hnorm_v v) ▸ hv
    have hv0sq : 1 ≤ (v 0) ^ 2 := by nlinarith [sq_abs (v 0)]
    have h1n : 1 + (v 0) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by rw [hnorm_v, sq_abs]; linarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |w v| * |f 1 0 v|
        ≤ (2 * ‖v‖ ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2 *
            Real.exp (-((1 / 4 : ℝ) * ‖v‖))) :=
          mul_le_mul ((hw v).trans h1n)
            (hfs.trans (mul_le_mul_of_nonneg_left hle_exp (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 2) * 32 *
            (((1 / 4 : ℝ) * ‖v‖) ^ 2 * Real.exp (-((1 / 4 : ℝ) * ‖v‖))) := by ring
  have hbx_zero (z : Ed(1)) (v : Ed(1)) : ‖fderiv ℝ (f 1 · v) z‖ * ‖v‖ ≤ 0 := by
    simp [hdx_zero]
  have hbx_w (w : Ed(1) → ℝ) (z : Ed(1)) (v : Ed(1)) :
      ‖fderiv ℝ (f 1 · v) z‖ * |w v| * ‖v‖ ≤ 0 := by
    simp [hdx_zero]
  have hone_bd : ∀ v : Ed(1), |(1 : ℝ)| ≤ 1 + (v 0) ^ 2 := fun v ↦ by
    rw [abs_one]; linarith [sq_nonneg (v 0)]
  have hsmul_one : Integrable fun v : Ed(1) ↦ f 1 0 v • v := by
    simpa using hsmul_bd (fun _ ↦ 1) continuous_const hone_bd 1 (mem_ball_self hEd)
  have hmass := vlasov_dd_mass_balance hEd hEd hf_cd hvp hbt_int hbx_int
    (fun s hs v ↦ by simpa using hbt_gen (fun _ ↦ 1) hone_bd s hs v)
    (fun z _ v ↦ hbx_zero z v)
    (by simpa using hbase_bd (fun _ ↦ 1) continuous_const hone_bd 1 (mem_ball_self hEd))
    hsmul_one
    (fun i ↦ by simpa using hv_int_gen (fun _ ↦ 1) continuous_const hone_bd i)
    (by simpa using hdec_gen (fun _ ↦ 1) hone_bd)
  have hv0_bd : ∀ u : Ed(1), |u 0| ≤ 1 + (u 0) ^ 2 := fun u ↦ by
    nlinarith [sq_nonneg (|u 0| - 1), sq_abs (u 0)]
  have hmom := vlasov_dd_momentum_balance (0 : Fin 1) hEd hEd hf_cd hvp hbt_int hbx_int
    (fun s hs v ↦ hbt_gen (fun u ↦ u 0) hv0_bd s hs v)
    (fun z _ v ↦ hbx_w (fun u ↦ u 0) z v)
    (fun s hs ↦ by simpa using hsmul_bd (fun _ ↦ 1) continuous_const hone_bd s hs)
    (by simpa using hbase_bd (fun _ ↦ 1) continuous_const hone_bd 1 (mem_ball_self hEd))
    (hsmul_bd (fun u ↦ u 0) (proj 1 0).continuous hv0_bd 1 (mem_ball_self hEd))
    (hv_int_gen (fun u ↦ u 0) (proj 1 0).continuous hv0_bd)
    (hdec_gen (fun u ↦ u 0) hv0_bd)
  have hkin_bd : ∀ v : Ed(1), |(1 / 2 : ℝ) * ‖v‖ ^ 2| ≤ 1 + (v 0) ^ 2 := fun v ↦ by
    rw [abs_of_nonneg (by positivity), hnorm_v, sq_abs]; nlinarith [sq_nonneg (v 0)]
  have hkin_cont : Continuous fun v : Ed(1) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
    continuous_const.mul (continuous_norm.pow 2)
  have hkin := vlasov_dd_kinetic_energy_balance hEd hEd hf_cd hvp hbt_int hbx_int
    (fun s hs v ↦ hbt_gen (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_bd s hs v)
    (fun z _ v ↦ hbx_w (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) z v)
    hsmul_one
    (hbase_bd (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_cont hkin_bd 1 (mem_ball_self hEd))
    (hsmul_bd (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_cont hkin_bd 1 (mem_ball_self hEd))
    (hv_int_gen (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_cont hkin_bd)
    (hdec_gen (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_bd)
  have hE_const : ∀ s : ℝ, E s 0 = e1(0) := fun s ↦ by
    simp [E, liftField1D_apply, EEx_eq_one]
  have hE_diff : DifferentiableAt ℝ (E · 0) 1 := by
    rw [show (E · 0) = fun _ : ℝ ↦ e1((0 : Fin 1)) from funext hE_const]
    exact differentiableAt_const _
  have htot := vlasov_dd_total_energy_balance hEd hEd hf_cd hE_diff hvp hbt_int hbx_int
    (fun s hs v ↦ hbt_gen (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_bd s hs v)
    (fun z _ v ↦ hbx_w (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) z v)
    hsmul_one
    (hbase_bd (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_cont hkin_bd 1 (mem_ball_self hEd))
    (hsmul_bd (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_cont hkin_bd 1 (mem_ball_self hEd))
    (hv_int_gen (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_cont hkin_bd)
    (hdec_gen (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) hkin_bd)
  have hJ1d : vlasovCurrent1D fEx 1 0 = 1 := by
    rw [vlasovCurrent1D_apply]
    simp_rw [fEx_eq_gaussian_shift,
      show ∀ v : ℝ, v * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (v - 1) ^ 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (((v - 1) + 1) * Real.exp (-(1 / 2 : ℝ) * (v - 1) ^ 2)) from
        fun _ ↦ by ring]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u ↦ (u + 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) 1]
    have h1 : Integrable fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      simpa [mul_comm] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have h0 : Integrable fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (fun u : ℝ ↦ (u + 1) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
        fun u ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) + Real.exp (-(1 / 2 : ℝ) * u ^ 2) from
        funext fun _ ↦ by ring,
      integral_add h1 h0, gaussian_odd_integral_zero, zero_add, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
  have hJ_int1 : Integrable fun v : ℝ ↦ v * fEx 1 0 v := by
    have hp : Integrable fun v : Ed(1) ↦ v 0 * fEx 1 0 (v 0) :=
      ((proj 1 0).integrable_comp hsmul_one).congr (ae_of_all _ fun _ ↦ by
        simp [proj, PiLp.proj_apply, f, liftScalar1D_apply]; ring)
    exact ((mp_equiv1D.symm.integrable_comp_emb equiv1D.symm.measurableEmbedding).mpr hp).congr
      (ae_of_all _ fun _ ↦ by simp [equiv1D])
  have hrhs_val : ⟪E 1 0, deriv (E · 0) 1 + macroCurrent 1 f 1 0⟫ = 1 := by
    have hEd0 : deriv (E · 0) 1 = 0 := by
      rw [show (E · 0) = fun _ : ℝ ↦ e1((0 : Fin 1)) from funext hE_const, deriv_const]
    rw [hEd0, zero_add, hE_const 1, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    change (macroCurrent 1 (liftScalar1D fEx) 1 (0 : Ed(1))) 0 = 1
    rw [← vlasovCurrent1D_eq_macroCurrent fEx 1 (0 : Ed(1)) hJ_int1]
    exact hJ1d
  exact ⟨hvp, hmass, hmom, hkin, htot, hrhs_val⟩

/-- In 1D periodic Vlasov–Poisson, any solution satisfying the repaired local energy balance
`\partial_t e + \partial_x Q = E(\partial_t E + J)` with spatially periodic potential `\phi` and
energy flux `Q` and spatially constant `\partial_t E + J` conserves global total energy
`\int_a^b \partial_t e\,dx = 0`. -/
theorem vlasov_1d_periodic_global_energy_conservation {f : F1} {E φ : V1} {t a b : ℝ}
    (hloc : ∀ x ∈ uIcc a b, deriv (vlasovTotalEnergy1D f E · x) t +
      deriv (vlasovEnergyFlux1D f t) x = E t x * (deriv (E · x) t + vlasovCurrent1D f t x))
    (hφ_deriv : ∀ x ∈ uIcc a b, HasDerivAt (φ t) (-E t x) x)
    (hφ_per : φ t a = φ t b)
    (hQ_deriv : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (vlasovEnergyFlux1D f t) x)
    (hQ_per : vlasovEnergyFlux1D f t a = vlasovEnergyFlux1D f t b)
    (hQ_int : IntervalIntegrable (deriv (vlasovEnergyFlux1D f t)) volume a b)
    (hE_int : IntervalIntegrable (E t) volume a b)
    (hAmp : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ deriv (E · y) t + vlasovCurrent1D f t y) 0 x) :
    ∫ x in a..b, deriv (vlasovTotalEnergy1D f E · x) t = 0 := by
  let g : ℝ → ℝ := fun y ↦ deriv (E · y) t + vlasovCurrent1D f t y
  have hg_const : ∀ x ∈ uIcc a b, g x = g a := fun x hx ↦ by
    have hzero : ∫ _ in a..x, (0 : ℝ) = g x - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ hAmp y (Set.uIcc_subset_uIcc_left hx hy)) IntervalIntegrable.zero
    rw [intervalIntegral.integral_zero] at hzero
    linarith
  have hQ_zero : ∫ x in a..b, deriv (vlasovEnergyFlux1D f t) x = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hQ_deriv x hx).hasDerivAt) hQ_int
    linarith [hQ_per]
  have hE_zero : ∫ x in a..b, E t x * g a = 0 := by
    have hneg : ∫ x in a..b, (-E t x) = φ t b - φ t a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hE_int.neg
    have hE0 : ∫ x in a..b, E t x = 0 := by
      rw [intervalIntegral.integral_neg] at hneg
      linarith [hφ_per]
    rw [intervalIntegral.integral_mul_const, hE0, zero_mul]
  have hrhs_eq : Set.EqOn (fun x ↦ deriv (vlasovTotalEnergy1D f E · x) t)
      (fun x ↦ E t x * g a - deriv (vlasovEnergyFlux1D f t) x) (uIcc a b) := fun x hx ↦ by
    have hl := hloc x hx
    change deriv (vlasovTotalEnergy1D f E · x) t + deriv (vlasovEnergyFlux1D f t) x =
      E t x * g x at hl
    rw [hg_const x hx] at hl
    linarith
  rw [intervalIntegral.integral_congr hrhs_eq,
    intervalIntegral.integral_sub (hE_int.mul_const (g a)) hQ_int, hE_zero, hQ_zero, sub_zero]

/-- Continuous low-rank Schmidt decomposition moment factorization (`\eqref{eq: fn1}`). -/
theorem vlasov_1d_lowRank_moments {r : ℕ} (C : Fin r → ℝ → ℝ)
    (U1 : Fin r → ℝ → ℝ → ℝ) (U2 : Fin r → ℝ → ℝ → ℝ) (t x : ℝ)
    (h0 : ∀ l, Integrable fun v ↦ U2 l t v)
    (h1 : ∀ l, Integrable fun v ↦ v * U2 l t v)
    (h2 : ∀ l, Integrable fun v ↦ v ^ 2 * U2 l t v) :
    let f : F1 := fun s y v ↦ ∑ l : Fin r, C l s * U1 l s y * U2 l s v
    vlasovMass1D f t x = ∑ l : Fin r, C l t * (∫ v, U2 l t v) * U1 l t x ∧
    vlasovCurrent1D f t x = ∑ l : Fin r, C l t * (∫ v, v * U2 l t v) * U1 l t x ∧
    vlasovKineticEnergy1D f t x =
      ∑ l : Fin r, C l t * ((1 / 2 : ℝ) * ∫ v, v ^ 2 * U2 l t v) * U1 l t x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [vlasovMass1D_apply]
    rw [integral_finsetSum _ fun l _ ↦ (h0 l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
  · rw [vlasovCurrent1D_apply]
    simp_rw [Finset.mul_sum, show ∀ v (l : Fin r), v * (C l t * U1 l t x * U2 l t v) =
        (C l t * U1 l t x) * (v * U2 l t v) from fun _ _ ↦ by ring]
    rw [integral_finsetSum _ fun l _ ↦ (h1 l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
  · rw [vlasovKineticEnergy1D_apply]
    simp_rw [Finset.mul_sum, show ∀ v (l : Fin r), v ^ 2 * (C l t * U1 l t x * U2 l t v) =
        (C l t * U1 l t x) * (v ^ 2 * U2 l t v) from fun _ _ ↦ by ring]
    rw [integral_finsetSum _ fun l _ ↦ (h2 l).const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring

end BalanceLaws
end Papers.arxiv_2210_07208
