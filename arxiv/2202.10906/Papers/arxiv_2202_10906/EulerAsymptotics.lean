module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.OperatorConservation
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Compressible Euler Asymptotics for the Diatomic ES-BGK Model

Formalizes the local Maxwellian and ES-BGK target moments, equilibrium pressure, non-dimensional
kinetic equation, exact transport-moment identities, hydrodynamic family regularity, and
conservative/non-conservative compressible Euler limits (Section 5, `prop:Euler`, `eq-euler`,
`eq-euler_nc`) of Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , ,
  (lines 1294–1338).

## Formalization notes

None.
-/

public section
noncomputable section
open MeasureTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev e3 (a : Fin 3) : Vec3 := EuclideanSpace.single a 1
private abbrev l0 : Filter ℝ := 𝓝[≠] (0 : ℝ)
private abbrev oneFn : ℝ → ℝ := fun _ ↦ 1

/-! ### 1. Equilibrium Pressure, Non-Dimensional Equation, and Transport Moments -/

/-- Equilibrium thermodynamic pressure `p = ρ R T_{eq}` (Prop. `prop:Euler`, Eq. `eq-euler`). -/
def equilibriumPressure (R ρ Teq : ℝ) : ℝ := ρ * R * Teq
@[simp, grind =] theorem equilibriumPressure_apply (R ρ Teq : ℝ) :
    equilibriumPressure R ρ Teq = ρ * R * Teq := by rfl

/-- Non-dimensionalized ES-BGK kinetic equation
`∂_t f + v · ∇_x f = (1 / (Kn τ)) (𝒢[f] - f)` at `(t, x, v, ε, i)` (Eq. `eq: nd_kinetic`). -/
def nonDimEsbgkEquation (δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : Prop :=
  deriv (fun s ↦ f s x v ε i) t + ∑ a : Fin 3, v a *
    fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1) =
    (1 / (Kn * τ)) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i - f t x v ε i)
@[simp, grind =] theorem nonDimEsbgkEquation_iff (δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i ↔
      deriv (fun s ↦ f s x v ε i) t + ∑ a : Fin 3, v a *
        fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1) = (1 / (Kn * τ)) *
        (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i - f t x v ε i) := by rfl

/-- Kinetic transport operator `(∂_t + v · ∇_x) f(t, x, v, ε, i)`. -/
def kineticTransportOp (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  deriv (fun s ↦ f s x v ε i) t +
    ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1)
@[simp, grind =] theorem kineticTransportOp_apply
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    kineticTransportOp f t x v ε i = deriv (fun s ↦ f s x v ε i) t +
      ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single a 1) := by rfl

/-- Rotational energy moment `⟨ε (∂_t + v · ∇_x) f⟩_{v,ε,i}` of the transport operator. -/
def transportRotMoment (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kineticIntegral (fun v ε i ↦ ε * kineticTransportOp f t x v ε i)
@[simp, grind =] theorem transportRotMoment_apply
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : transportRotMoment f t x =
      kineticIntegral (fun v ε i ↦ ε * kineticTransportOp f t x v ε i) := by rfl

/-- Vibrational energy moment `⟨i R T₀ (∂_t + v · ∇_x) f⟩_{v,ε,i}` of the transport operator. -/
def transportVibMoment (R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * kineticTransportOp f t x v ε i)
@[simp, grind =] theorem transportVibMoment_apply (R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : transportVibMoment R T₀ f t x =
      kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * kineticTransportOp f t x v ε i) := by rfl

/-- Centered stress moment `⟨(v - u) ⊗ (v - u) (∂_t + v · ∇_x) f⟩_{v,ε,i}`. -/
def transportStressMoment (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ kineticIntegral (fun v ε i ↦ (v a - bulkVelocity (f t x) a) *
    (v b - bulkVelocity (f t x) b) * kineticTransportOp f t x v ε i)
@[simp, grind =] theorem transportStressMoment_apply
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) : transportStressMoment f t x a b =
      kineticIntegral (fun v ε i ↦ (v a - bulkVelocity (f t x) a) *
        (v b - bulkVelocity (f t x) b) * kineticTransportOp f t x v ε i) := by rfl

/-- Centered heat-flux moment `⟨((1/2)|v - u|² + ε + i R T₀)(v - u)(∂_t + v · ∇_x) f⟩`. -/
def transportHeatMoment (R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 +
    ε + (i : ℝ) * R * T₀) * (v a - bulkVelocity (f t x) a) * kineticTransportOp f t x v ε i)
@[simp, grind =] theorem transportHeatMoment_apply (R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) : transportHeatMoment R T₀ f t x a =
      kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 + ε + (i : ℝ) * R *
        T₀) * (v a - bulkVelocity (f t x) a) * kineticTransportOp f t x v ε i) := by rfl

/-! ### 2. Exact Moments of `localMaxwellianParam` and `esbgkTarget` -/

private lemma localMaxwellianParam_eq (δ R T₀ ρ : ℝ) (u : Vec3) (Teq : ℝ) :
    localMaxwellianParam δ R T₀ ρ u Teq =
      esbgkGaussianParam δ R T₀ ρ u ((R * Teq) • (1 : Mat3)) Teq Teq := by
  ext v ε i; exact localMaxwellianParam_apply ..
private lemma esbgkTarget_eq (δ R T₀ Pr τ Zrot Zvib τc : ℝ) (f : Vec3 → ℝ → ℕ → ℝ) :
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f = esbgkGaussianParam δ R T₀ (massDensity f)
      (bulkVelocity f) (relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib
        τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f))
      (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
      (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) := by
  ext v ε i; exact esbgkTarget_apply ..
private lemma kineticIntegral_mul3 (gv : Vec3 → ℝ) (gε : ℝ → ℝ) (gi : ℕ → ℝ) :
    kineticIntegral (fun v ε i ↦ gv v * gε ε * gi i) =
      (∫ v, gv v) * (∫ ε in Ioi (0 : ℝ), gε ε) * (∑' i : ℕ, gi i) := by
  rw [kineticIntegral_apply]
  have h1 (i : ℕ) (v : Vec3) : (∫ ε in Ioi (0 : ℝ), gv v * gε ε * gi i) = (gv v * gi i) *
      ∫ ε in Ioi (0 : ℝ), gε ε := by
    rw [show (fun ε ↦ gv v * gε ε * gi i) = fun ε ↦ (gv v * gi i) * gε ε by ext; ring,
      integral_const_mul]
  have h2 (i : ℕ) : (∫ v, (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) = ((∫ v, gv v) *
      ∫ ε in Ioi (0 : ℝ), gε ε) * gi i := by
    rw [show (fun v ↦ (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) =
        fun v ↦ (gi i * ∫ ε in Ioi (0 : ℝ), gε ε) * gv v by ext; ring, integral_const_mul]; ring
  simp_rw [h1, h2, tsum_mul_left]
private lemma kineticIntegral_velPoly_esbgkGaussianParam {δ R T₀ ρ TrotRel TvibRel : ℝ}
    (u : Vec3) {Pi : Mat3} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) (φ : Vec3 → ℝ) :
    kineticIntegral (fun v ε i ↦ φ v * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
      ∫ v, φ v * esbgkGaussianTr ρ u Pi v := by
  rw [show (fun v ε i ↦ φ v * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) =
        fun v ε i ↦ (φ v * esbgkGaussianTr ρ u Pi v) * esbgkGaussianRot δ R TrotRel ε *
          esbgkGaussianVib T₀ TvibRel i by ext v ε i; rw [esbgkGaussianParam_apply]; ring,
    kineticIntegral_mul3, integral_esbgkGaussianRot hδ hR hTrot,
    tsum_esbgkGaussianVib hT₀ hTvib, mul_one, mul_one]
private lemma bulkVelocity_esbgkGaussianParam {δ R T₀ ρ TrotRel TvibRel : ℝ}
    (u : Vec3) {Pi : Mat3} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0)
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) (hPi : Pi.PosDef) :
    bulkVelocity (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) = u := by
  have hmass : massDensity (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) = ρ := by
    rw [massDensity_apply, show esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel =
        fun v ε i ↦ esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
          esbgkGaussianVib T₀ TvibRel i by ext v ε i; exact esbgkGaussianParam_apply ..,
      kineticIntegral_mul3, integral_esbgkGaussianTr ρ u hPi,
      integral_esbgkGaussianRot hδ hR hTrot, tsum_esbgkGaussianVib hT₀ hTvib, mul_one, mul_one]
  ext a; rw [bulkVelocity_apply, hmass, momentumDensity_apply,
    kineticIntegral_velPoly_esbgkGaussianParam u hδ hR hT₀ hTrot hTvib (fun v ↦ v a),
    integral_coord_esbgkGaussianTr ρ u hPi a, inv_mul_cancel_left₀ hρ]
private lemma pressureTensor_esbgkGaussianParam {δ R T₀ ρ TrotRel TvibRel : ℝ}
    (u : Vec3) {Pi : Mat3} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0)
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) (hPi : Pi.PosDef) :
    pressureTensor (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) = ρ • Pi := by
  ext a b; rw [pressureTensor_apply, bulkVelocity_esbgkGaussianParam u hδ hR hT₀ hρ hTrot hTvib hPi,
    kineticIntegral_velPoly_esbgkGaussianParam u hδ hR hT₀ hTrot hTvib
      (fun v ↦ (v a - u a) * (v b - u b)), integral_outer_esbgkGaussianTr ρ u hPi a b,
    Matrix.smul_apply, smul_eq_mul]
private lemma heatFlux_esbgkGaussianParam {δ R T₀ ρ TrotRel TvibRel : ℝ}
    (u : Vec3) {Pi : Mat3} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0)
    (hTrot : 0 < TrotRel) (hTvib : 0 < TvibRel) (hPi : Pi.PosDef) :
    heatFlux R T₀ (esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel) = 0 := by
  ext a; rw [heatFlux_apply, bulkVelocity_esbgkGaussianParam u hδ hR hT₀ hρ hTrot hTvib hPi,
    kineticIntegral_apply]
  have hrot_int (k : ℝ) (hk : 0 < δ / 2 + k) :
      IntegrableOn (fun ε ↦ ε ^ k * esbgkGaussianRot δ R TrotRel ε) (Ioi 0) :=
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hk
      (inv_pos.mpr (mul_pos hR hTrot))).const_mul
      ((1 / Real.Gamma (δ / 2)) / (R * TrotRel) ^ (δ / 2))) (fun ε hε ↦ by
      rw [esbgkGaussianRot_of_pos hε, show -ε / (R * TrotRel) = -((R * TrotRel)⁻¹ * ε) by ring]
      have hp : ε ^ k * ε ^ ((δ - 2) / 2) = ε ^ (δ / 2 + k - 1) := by
        rw [← Real.rpow_add hε]; congr 1; ring
      rw [← hp]; ring) measurableSet_Ioi
  have hint1 : IntegrableOn (fun ε ↦ esbgkGaussianRot δ R TrotRel ε) (Ioi 0) :=
    (hrot_int 0 (by linarith)).congr_fun (fun ε _ ↦ by simp) measurableSet_Ioi
  have hint2 : IntegrableOn (fun ε ↦ ε * esbgkGaussianRot δ R TrotRel ε) (Ioi 0) :=
    (hrot_int 1 (by linarith)).congr_fun (fun ε _ ↦ by simp) measurableSet_Ioi
  have hzero_i (i : ℕ) : (∫ v, ∫ ε in Ioi (0 : ℝ), ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
      (v a - u a) * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) = 0 := by
    let g : Vec3 → ℝ := fun v ↦
      ((∫ ε in Ioi (0 : ℝ), esbgkGaussianRot δ R TrotRel ε) * esbgkGaussianVib T₀ TvibRel i) *
        (((i : ℝ) * R * T₀ + (1 / 2) * ‖v - u‖ ^ 2) * (v a - u a) * esbgkGaussianTr ρ u Pi v) +
      ((∫ ε in Ioi (0 : ℝ), ε * esbgkGaussianRot δ R TrotRel ε) * esbgkGaussianVib T₀ TvibRel i) *
        ((v a - u a) * esbgkGaussianTr ρ u Pi v)
    have h2 : (fun v ↦ ∫ ε in Ioi (0 : ℝ), ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v a - u a) * esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i) = g := by
      ext v; simp only [esbgkGaussianParam_apply, g]
      set c₁ := ((i : ℝ) * R * T₀ + (1 / 2) * ‖v - u‖ ^ 2) * (v a - u a) *
        esbgkGaussianTr ρ u Pi v * esbgkGaussianVib T₀ TvibRel i
      set c₂ := (v a - u a) * esbgkGaussianTr ρ u Pi v * esbgkGaussianVib T₀ TvibRel i
      rw [show (fun ε : ℝ ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * (v a - u a) *
            (esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel
              i)) = fun ε ↦ c₁ * esbgkGaussianRot δ R TrotRel ε +
            c₂ * (ε * esbgkGaussianRot δ R TrotRel ε) by ext; dsimp [c₁, c₂]; ring,
        integral_add (hint1.const_mul c₁) (hint2.const_mul c₂), integral_const_mul,
        integral_const_mul]; dsimp [c₁, c₂]; ring
    rw [h2]; have hrefl := MeasureTheory.integral_sub_left_eq_self g volume ((2 : ℝ) • u)
    have hanti (v : Vec3) : g ((2 : ℝ) • u - v) = -g v := by
      dsimp [g]; have hvec : (2 : ℝ) • u - v - u = -(v - u) := by module
      have hg : esbgkGaussianTr ρ u Pi ((2 : ℝ) • u - v) = esbgkGaussianTr ρ u Pi v := by
        rw [esbgkGaussianTr_eq_formula ρ u hPi, esbgkGaussianTr_eq_formula ρ u hPi, hvec, map_neg,
          inner_neg_neg]
      rw [show ‖(2 : ℝ) • u - v - u‖ ^ 2 = ‖v - u‖ ^ 2 by rw [hvec, norm_neg],
        show 2 * u a - v a - u a = -(v a - u a) by ring, hg]; ring
    simp_rw [hanti, integral_neg] at hrefl; linarith
  simp_rw [hzero_i]; simp

/-- Pressure tensor of a local Maxwellian is isotropic: `P(ℳ[ρ, u, T_{eq}]) = p I`
with `p = ρ R T_{eq}` (Prop. `prop:Euler`). -/
theorem pressureTensor_localMaxwellian {δ R T₀ ρ : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    {Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0) (hTeq : 0 < Teq) :
    pressureTensor (localMaxwellianParam δ R T₀ ρ u Teq) =
      equilibriumPressure R ρ Teq • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [localMaxwellianParam_eq, pressureTensor_esbgkGaussianParam u hδ hR hT₀ hρ hTeq hTeq
    (Matrix.PosDef.one.smul (mul_pos hR hTeq)), smul_smul, equilibriumPressure_apply, mul_assoc]

/-- Heat flux of a local Maxwellian vanishes: `q(ℳ[ρ, u, T_{eq}]) = 0` (Prop. `prop:Euler`). -/
theorem heatFlux_localMaxwellian {δ R T₀ ρ : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    {Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0) (hTeq : 0 < Teq) :
    heatFlux R T₀ (localMaxwellianParam δ R T₀ ρ u Teq) = 0 := by
  rw [localMaxwellianParam_eq]
  exact heatFlux_esbgkGaussianParam u hδ hR hT₀ hρ hTeq hTeq
    (Matrix.PosDef.one.smul (mul_pos hR hTeq))

/-- Heat flux of the ES-BGK target vanishes identically: `q(𝒢[f]) = 0`. -/
theorem heatFlux_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : massDensity f ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hPi : (relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f)).PosDef) :
    heatFlux R T₀ (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) = 0 := by
  rw [esbgkTarget_eq]; exact heatFlux_esbgkGaussianParam _ hδ hR hT₀ hρ hTrotRel hTvibRel hPi

/-- Pressure tensor of the ES-BGK target equals `ρ(f) • Π(f)`. -/
theorem pressureTensor_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : massDensity f ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hPi : (relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f)).PosDef) :
    pressureTensor (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) = massDensity f •
      relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
        (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f) := by
  rw [esbgkTarget_eq]; exact pressureTensor_esbgkGaussianParam _ hδ hR hT₀ hρ hTrotRel hTvibRel hPi

/-- Rotational energy moment of the ES-BGK target equals `ρ(f) e_{rot}(T_{rot}^{rel})`. -/
theorem kineticIntegral_rot_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hPi : (relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f)).PosDef) :
    kineticIntegral (fun v ε i ↦ ε * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      massDensity f * relaxationEnergyRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f) := by
  let Pi := relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
    (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f)
  let Tr := relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)
  let Tv := relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)
  rw [show (fun v ε i ↦ ε * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) = fun v ε i ↦
        esbgkGaussianTr (massDensity f) (bulkVelocity f) Pi v * (ε * esbgkGaussianRot δ R Tr ε) *
        esbgkGaussianVib T₀ Tv i by
      ext v ε i; simp only [esbgkTarget_apply, esbgkGaussianParam_apply, Pi, Tr, Tv]; ring,
    kineticIntegral_mul3, integral_esbgkGaussianTr _ _ hPi,
    integral_energy_esbgkGaussianRot hδ hR hTrotRel, tsum_esbgkGaussianVib hT₀ hTvibRel, mul_one,
    relaxationTempRot_apply, eRot_eRotInv hδ.ne' hR.ne']

/-- Vibrational energy moment of the ES-BGK target equals `ρ(f) e_{vib}(T_{vib}^{rel})`. -/
theorem kineticIntegral_vib_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hPi : (relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f)).PosDef) :
    kineticIntegral (fun v ε (i : ℕ) ↦
        (i : ℝ) * R * T₀ * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      massDensity f * relaxationEnergyVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f) := by
  have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f) := by
    rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hEvibRel
  let Pi := relaxationTensorPi R Pr (trTemp R f) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
    (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f)) (tempTensor f)
  let Tr := relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)
  let Tv := relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)
  rw [show (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
        fun v ε (i : ℕ) ↦ esbgkGaussianTr (massDensity f) (bulkVelocity f) Pi v *
        esbgkGaussianRot δ R Tr ε * ((i : ℝ) * R * T₀ * esbgkGaussianVib T₀ Tv i) by
      ext v ε i; simp only [esbgkTarget_apply, esbgkGaussianParam_apply, Pi, Tr, Tv]; ring,
    kineticIntegral_mul3, integral_esbgkGaussianTr _ _ hPi,
    integral_esbgkGaussianRot hδ hR hTrotRel, tsum_energy_esbgkGaussianVib hT₀ hTvibRel, mul_one,
    relaxationTempVib_apply, eVib_eVibInv hR hT₀ hEvibRel]

/-- Derivative of total equilibrium specific energy `de(T)/dT = c_v(T)` for `T > 0`
(Prop. `prop:Euler`, line 1336). -/
theorem hasDerivAt_eTot {δ R T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (eTot δ R T₀) (cvTot δ R T₀ T) T := by
  have h1 : HasDerivAt (eTr R) (cvTr R) T :=
    (((hasDerivAt_id T).const_mul ((3 / 2) * R)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [eTr_apply])).congr_deriv (by simp [cvTr_apply])
  have h2 : HasDerivAt (eRot δ R) (cvRot δ R) T :=
    (((hasDerivAt_id T).const_mul ((δ / 2) * R)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [eRot_apply])).congr_deriv (by simp [cvRot_apply])
  exact (((h1.add h2).add (hasDerivAt_eVib (R := R) hT₀ hT)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [eTot_apply])).congr_deriv (by simp [cvTot_apply])

/-- Ideal-gas relation `p = ρ R T_{eq} = (γ - 1) ρ c_v(T_{eq}) T_{eq}` (Prop. `prop:Euler`). -/
theorem equilibriumPressure_eq_adiabaticIndex {δ R T₀ ρ Teq : ℝ} (hcv : cvTot δ R T₀ Teq ≠ 0) :
    equilibriumPressure R ρ Teq = (adiabaticIndex δ R T₀ Teq - 1) * ρ * cvTot δ R T₀ Teq * Teq := by
  rw [equilibriumPressure_apply, adiabaticIndex_apply, cpTot_apply]; field_simp [hcv]; ring

/-! ### 3. Exact Moment Identities and Conservation Laws from `nonDimEsbgkEquation` -/

private lemma kineticIntegral_target_sub_eq {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3} (w : Vec3 → ℝ → ℕ → ℝ)
    (hKn : Kn ≠ 0) (hτ : τ ≠ 0)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hG : HasKineticIntegrals
      (fun v ε i ↦ w v ε i * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hf : HasKineticIntegrals (fun v ε i ↦ w v ε i * f t x v ε i)) :
    kineticIntegral (fun v ε i ↦ w v ε i * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i) -
      kineticIntegral (fun v ε i ↦ w v ε i * f t x v ε i) =
      (Kn * τ) * kineticIntegral (fun v ε i ↦ w v ε i * kineticTransportOp f t x v ε i) := by
  rw [← kineticIntegral_sub hG hf, ← kineticIntegral_const_mul]; congr 1; ext v ε i
  rw [kineticTransportOp_apply, (nonDimEsbgkEquation_iff ..).mp (hkin v ε i)]; field_simp [hKn, hτ]

/-- Exact rotational temperature deviation identity from `nonDimEsbgkEquation`. -/
theorem nonDimEsbgk_rot_moment {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hτ : τ ≠ 0) (hZrot : Zrot ≠ 0) (hτc : τc ≠ 0) (hKn : Kn ≠ 0) (hρ : massDensity (f t x) ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f t x)) (rotTemp δ R (f t x)))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)))
    (hPi : (relaxationTensorPi R Pr (trTemp R (f t x)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x))) (tempTensor (f t x))).PosDef)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hrot_G : HasKineticIntegrals
      (fun v ε i ↦ ε * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hrot_f : HasKineticIntegrals (fun v ε i ↦ ε * f t x v ε i)) :
    trTemp R (f t x) - rotTemp δ R (f t x) =
      Kn * (2 * Zrot * τc / (δ * R * massDensity (f t x))) * transportRotMoment f t x := by
  have hm := kineticIntegral_target_sub_eq (fun _ ε _ ↦ ε) hKn hτ hkin hrot_G hrot_f
  rw [kineticIntegral_rot_esbgkTarget hδ hR hT₀ hTrotRel hTvibRel hPi,
    show kineticIntegral (fun v ε i ↦ ε * f t x v ε i) = massDensity (f t x) *
      eRot δ R (rotTemp δ R (f t x)) by rw [rotTemp_apply, eRot_eRotInv hδ.ne' hR.ne',
        specificRotEnergy_apply, mul_inv_cancel_left₀ hρ],
    relaxationEnergyRot_apply, eRot_apply, eRot_apply, ← transportRotMoment_apply] at hm
  field_simp [hδ.ne', hR.ne', hτ, hZrot, hτc, hρ] at hm ⊢
  exact mul_left_cancel₀ hτ (by linear_combination hm)

/-- Exact vibrational energy deviation identity from `nonDimEsbgkEquation`. -/
theorem nonDimEsbgk_vib_moment {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hτ : τ ≠ 0) (hZvib : Zvib ≠ 0) (hτc : τc ≠ 0) (hKn : Kn ≠ 0) (hρ : massDensity (f t x) ≠ 0)
    (hEvib : 0 < specificVibEnergy R T₀ (f t x))
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f t x)) (rotTemp δ R (f t x)))
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)))
    (hPi : (relaxationTensorPi R Pr (trTemp R (f t x)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x))) (tempTensor (f t x))).PosDef)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hvib_G : HasKineticIntegrals
      (fun v ε i ↦ (i : ℝ) * R * T₀ * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hvib_f : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f t x v ε i)) :
    eVib R T₀ (trTemp R (f t x)) - eVib R T₀ (vibTemp R T₀ (f t x)) =
      Kn * (Zvib * τc / massDensity (f t x)) * transportVibMoment R T₀ f t x := by
  have hm := kineticIntegral_target_sub_eq (fun _ _ i ↦ (i : ℝ) * R * T₀) hKn hτ hkin hvib_G hvib_f
  rw [kineticIntegral_vib_esbgkTarget hδ hR hT₀ hTrotRel hEvibRel hPi,
    show kineticIntegral (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * f t x v ε i) = massDensity (f t x) *
      eVib R T₀ (vibTemp R T₀ (f t x)) by rw [vibTemp_apply, eVib_eVibInv hR hT₀ hEvib,
        specificVibEnergy_apply, mul_inv_cancel_left₀ hρ],
    relaxationEnergyVib_apply, ← transportVibMoment_apply] at hm
  field_simp [hτ, hZvib, hτc, hρ] at hm ⊢; exact mul_left_cancel₀ hτ (by linear_combination hm)

/-- Exact translational relaxation temperature deviation identity from `nonDimEsbgkEquation`. -/
theorem nonDimEsbgk_trRel_diff {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hτ : τ ≠ 0) (hZrot : Zrot ≠ 0) (hZvib : Zvib ≠ 0) (hτc : τc ≠ 0) (hKn : Kn ≠ 0)
    (hρ : massDensity (f t x) ≠ 0) (hEvib : 0 < specificVibEnergy R T₀ (f t x))
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f t x)) (rotTemp δ R (f t x)))
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)))
    (hPi : (relaxationTensorPi R Pr (trTemp R (f t x)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x))) (tempTensor (f t x))).PosDef)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hrot_G : HasKineticIntegrals
      (fun v ε i ↦ ε * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hrot_f : HasKineticIntegrals (fun v ε i ↦ ε * f t x v ε i))
    (hvib_G : HasKineticIntegrals
      (fun v ε i ↦ (i : ℝ) * R * T₀ * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hvib_f : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f t x v ε i)) :
    massDensity (f t x) * R * (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x)) - trTemp R (f t x)) =
      -(2 / 3) * Kn * τ * (transportRotMoment f t x + transportVibMoment R T₀ f t x) := by
  have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)) :=
    by rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hEvibRel
  have hrot := nonDimEsbgk_rot_moment hδ hR hT₀ hτ hZrot hτc hKn hρ hTrotRel hTvibRel hPi hkin
    hrot_G hrot_f
  have hvib := nonDimEsbgk_vib_moment hδ hR hT₀ hτ hZvib hτc hKn hρ hEvib hTrotRel hEvibRel hPi
    hkin hvib_G hvib_f
  rw [relaxationTempTr_apply, eTrInv_apply, relaxationEnergyTr_apply, eTr_apply, eRot_apply,
    eRot_apply, show (δ / 2) * R * trTemp R (f t x) - (δ / 2) * R * rotTemp δ R (f t x) =
      (δ / 2) * R * (trTemp R (f t x) - rotTemp δ R (f t x)) by ring, hrot, hvib]
  field_simp [hδ.ne', hR.ne', hZrot, hZvib, hτc, hρ]; ring

/-- Exact pressure-tensor moment identity from `nonDimEsbgkEquation`. -/
theorem nonDimEsbgk_pressure_moment {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hτ : τ ≠ 0) (hKn : Kn ≠ 0) (hρ : massDensity (f t x) ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f t x)) (rotTemp δ R (f t x)))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)))
    (hPi : (relaxationTensorPi R Pr (trTemp R (f t x)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x))) (tempTensor (f t x))).PosDef)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hP_G : ∀ a b : Fin 3, HasKineticIntegrals (fun v ε i ↦ (v a - bulkVelocity (f t x) a) *
      (v b - bulkVelocity (f t x) b) * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hP_f : ∀ a b : Fin 3, HasKineticIntegrals (fun v ε i ↦
      (v a - bulkVelocity (f t x) a) * (v b - bulkVelocity (f t x) b) * f t x v ε i)) :
    massDensity (f t x) • relaxationTensorPi R Pr (trTemp R (f t x))
        (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R (f t x)) (rotTemp δ R (f t x))
          (vibTemp R T₀ (f t x))) (tempTensor (f t x)) - pressureTensor (f t x) =
      (Kn * τ) • transportStressMoment f t x := by
  have hbu : bulkVelocity (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x)) = bulkVelocity (f t x) :=
    esbgkTarget_eq .. ▸ bulkVelocity_esbgkGaussianParam _ hδ hR hT₀ hρ hTrotRel hTvibRel hPi
  ext a b
  rw [Matrix.sub_apply, ← pressureTensor_esbgkTarget hδ hR hT₀ hρ hTrotRel hTvibRel hPi,
    pressureTensor_apply, hbu, pressureTensor_apply, Matrix.smul_apply, smul_eq_mul,
    transportStressMoment_apply]
  exact kineticIntegral_target_sub_eq
    (fun v _ _ ↦ (v a - bulkVelocity (f t x) a) * (v b - bulkVelocity (f t x) b))
    hKn hτ hkin (hP_G a b) (hP_f a b)

/-- Exact heat-flux moment identity `q(f) = -(Kn τ) • transportHeatMoment` from
`nonDimEsbgkEquation`. -/
theorem nonDimEsbgk_heatFlux_moment {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hτ : τ ≠ 0) (hKn : Kn ≠ 0) (hρ : massDensity (f t x) ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f t x)) (rotTemp δ R (f t x)))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)))
    (hPi : (relaxationTensorPi R Pr (trTemp R (f t x)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x))) (tempTensor (f t x))).PosDef)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hq_G : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v a - bulkVelocity (f t x) a) * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i))
    (hq_f : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v a - bulkVelocity (f t x) a) * f t x v ε i)) :
    heatFlux R T₀ (f t x) = -(Kn * τ) • transportHeatMoment R T₀ f t x := by
  have hbu : bulkVelocity (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x)) = bulkVelocity (f t x) :=
    esbgkTarget_eq .. ▸ bulkVelocity_esbgkGaussianParam _ hδ hR hT₀ hρ hTrotRel hTvibRel hPi
  have hq0 := heatFlux_esbgkTarget hδ hR hT₀ hρ hTrotRel hTvibRel hPi; ext a
  have hm := kineticIntegral_target_sub_eq (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 +
    ε + (i : ℝ) * R * T₀) * (v a - bulkVelocity (f t x) a)) hKn hτ hkin (hq_G a) (hq_f a)
  have hqG : kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 + ε + (i : ℝ) *
      R * T₀) * (v a - bulkVelocity (f t x) a) *
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i) = 0 := by
    have ha := congrArg (fun w : Vec3 ↦ w a) hq0; rw [heatFlux_apply, hbu] at ha; simpa using ha
  rw [hqG, zero_sub, ← heatFlux_apply, ← transportHeatMoment_apply] at hm
  simp only [PiLp.smul_apply, smul_eq_mul, neg_mul]; linarith

private lemma spatialDiv_congr_nhds {F₁ F₂ : Vec3 → Vec3} {x : Vec3} (h : F₁ =ᶠ[𝓝 x] F₂) :
    spatialDiv F₁ x = spatialDiv F₂ x := by
  simp only [spatialDiv_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (e3 a))
    (Filter.EventuallyEq.fderiv_eq (h.mono fun y hy ↦ congrArg (fun w : Vec3 ↦ w a) hy))
private lemma matrixDiv_congr_nhds {M₁ M₂ : Vec3 → Mat3} {x : Vec3} (h : M₁ =ᶠ[𝓝 x] M₂) :
    matrixDiv M₁ x = matrixDiv M₂ x := by
  ext a; simp only [matrixDiv_apply]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (e3 b))
    (Filter.EventuallyEq.fderiv_eq (h.mono fun y hy ↦ congrArg (fun M : Mat3 ↦ M a b) hy))

/-- Integral-derivative commutation and derivative-moment integrability at `(t, x)` required to
pass from the kinetic transport equation to the macroscopic conservation laws. -/
@[expose] def HasConservationCommutation (R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  HasKineticIntegrals (fun v ε i ↦ deriv (fun s ↦ f s x v ε i) t) ∧
  (∀ b : Fin 3, HasKineticIntegrals (fun v ε i ↦ v b * fderiv ℝ (fun y ↦ f t y v ε i) x
    (EuclideanSpace.single b 1))) ∧
  (∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * deriv (fun s ↦ f s x v ε i) t)) ∧
  (∀ a b : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * v b * fderiv ℝ (fun y ↦ f t y v ε i) x
    (EuclideanSpace.single b 1))) ∧
  HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
    deriv (fun s ↦ f s x v ε i) t) ∧
  (∀ b : Fin 3, HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
    v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1))) ∧
  (deriv (fun s ↦ massDensity (f s x)) t = kineticIntegral (fun v ε i ↦ deriv (fun s ↦ f s x v ε i)
    t)) ∧
  (∀ b : Fin 3, fderiv ℝ (fun y ↦ kineticIntegral (fun v ε i ↦ v b * f t y v ε i)) x
    (EuclideanSpace.single b 1) = kineticIntegral (fun v ε i ↦ v b *
      fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1))) ∧
  (∀ a : Fin 3, deriv (fun s ↦ momentumDensity (f s x) a) t = kineticIntegral (fun v ε i ↦ v a *
    deriv (fun s ↦ f s x v ε i) t)) ∧
  (∀ a b : Fin 3, fderiv ℝ (fun y ↦ kineticIntegral (fun v ε i ↦ v a * v b * f t y v ε i)) x
    (EuclideanSpace.single b 1) = kineticIntegral (fun v ε i ↦ v a * v b *
      fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1))) ∧
  (deriv (fun s ↦ totalEnergyDensity R T₀ (f s x)) t = kineticIntegral (fun v ε i ↦
    ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * deriv (fun s ↦ f s x v ε i) t)) ∧
  (∀ b : Fin 3, fderiv ℝ (fun y ↦ kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε +
      (i : ℝ) * R * T₀) * v b * f t y v ε i)) x (EuclideanSpace.single b 1) = kineticIntegral
    (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * v b *
      fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)))

/-- Exact macroscopic conservation laws of mass, momentum, and total energy for a solution of
`nonDimEsbgkEquation` (`Kn ≠ 0`). -/
theorem nonDimEsbgk_conservation_laws {δ R T₀ Pr τ Zrot Zvib τc Kn : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hPr : Pr ≠ 0) (hKn : Kn ≠ 0)
    (hkin : ∀ v ε i, nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn f t x v ε i)
    (hEvib_x : 0 < specificVibEnergy R T₀ (f t x))
    (hTrotRel_x : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f t x)) (rotTemp δ R (f t x)))
    (hEvibRel_x : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)))
    (hPi_x : (relaxationTensorPi R Pr (trTemp R (f t x)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f t x)) (rotTemp δ R (f t x)) (vibTemp R T₀ (f t x))) (tempTensor (f t x))).PosDef)
    (htr_x : HasKineticIntegrals
      (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity (f t x)‖ ^ 2 * f t x v ε i))
    (hrot_x : HasKineticIntegrals (fun v ε i ↦ ε * f t x v ε i))
    (hvib_x : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f t x v ε i))
    (hnhds : ∀ᶠ y in 𝓝 x, massDensity (f t y) ≠ 0 ∧ HasKineticIntegrals (f t y) ∧
      (∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f t y v ε i)) ∧
      (∀ a b : Fin 3, HasKineticIntegrals (fun v ε i ↦
        (v a - bulkVelocity (f t y) a) * (v b - bulkVelocity (f t y) b) * f t y v ε i)) ∧
      HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f t y v ε i) ∧
      (∀ b : Fin 3, HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f t y)‖ ^ 2 + ε +
        (i : ℝ) * R * T₀) * (v b - bulkVelocity (f t y) b) * f t y v ε i)))
    (hdiff_ρ : DifferentiableAt ℝ (fun y ↦ massDensity (f t y)) x)
    (hdiff_u : DifferentiableAt ℝ (fun y ↦ bulkVelocity (f t y)) x)
    (hdiff_P : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ pressureTensor (f t y) a b) x)
    (hdiff_E : DifferentiableAt ℝ (fun y ↦ totalEnergyDensity R T₀ (f t y)) x)
    (hdiff_q : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ heatFlux R T₀ (f t y) b) x)
    (hcomm : HasConservationCommutation R T₀ f t x) :
    (deriv (fun s ↦ massDensity (f s x)) t +
        spatialDiv (fun y ↦ massDensity (f t y) • bulkVelocity (f t y)) x = 0) ∧
      (WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f s x) a) t) +
        matrixDiv (fun y ↦
          massDensity (f t y) • outerProduct (bulkVelocity (f t y)) (bulkVelocity (f t y))) x +
        matrixDiv (fun y ↦ pressureTensor (f t y)) x = 0) ∧
      (deriv (fun s ↦ totalEnergyDensity R T₀ (f s x)) t +
        spatialDiv (fun y ↦ totalEnergyDensity R T₀ (f t y) • bulkVelocity (f t y)) x +
        spatialDiv (fun y ↦ matrixMulVec (pressureTensor (f t y)) (bulkVelocity (f t y))) x +
        spatialDiv (fun y ↦ heatFlux R T₀ (f t y)) x = 0) := by
  classical
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp hnhds
  let f' : ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ := fun s y v ε i ↦ if y ∈ U then f s y v ε i else f s x v ε i
  let Q' : ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ := fun s y v ε i ↦
    (1 / Kn) * esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc (f' s y) v ε i
  have hf'_x (s : ℝ) : f' s x = f s x := by
    ext v ε i; exact ite_eq_left_iff.mpr fun h ↦ (h hxU).elim
  have hf'_ev : ∀ᶠ y in 𝓝 x, f' t y = f t y := Filter.mem_of_superset (hU_open.mem_nhds hxU)
    fun y hy ↦ by ext v ε i; exact ite_eq_left_iff.mpr fun h ↦ (h hy).elim
  have hloc {α : Type} (G : (Vec3 → ℝ → ℕ → ℝ) → α) : (fun y ↦ G (f' t y)) =ᶠ[𝓝 x] fun y ↦ G (f t y)
      := hf'_ev.mono fun _ hy ↦ congrArg G hy
  have hf'_fd (v : Vec3) (ε : ℝ) (i : ℕ) :
      fderiv ℝ (fun y ↦ f' t y v ε i) x = fderiv ℝ (fun y ↦ f t y v ε i) x :=
    (hloc (α := ℝ) (fun g ↦ g v ε i)).fderiv_eq
  have hfy (y : Vec3) : f' t y = f t (if y ∈ U then y else x) := by
    ext v ε i; dsimp only [f']; split_ifs <;> rfl
  have hf'_all (y : Vec3) := (hfy y).symm ▸ hU_sub _ (by split_ifs with hy; exacts [hy, hxU])
  have hx_p := hU_sub x hxU
  have hTvib_x : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f t x)) (vibTemp R T₀ (f t x)) :=
    by rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hEvibRel_x
  have hkin' (v : Vec3) (ε : ℝ) (i : ℕ) : deriv (fun s ↦ f' s x v ε i) t + ∑ b : Fin 3, v b *
      fderiv ℝ (fun y ↦ f' t y v ε i) x (EuclideanSpace.single b 1) = Q' t x v ε i := by
    simp only [hf'_x, hf'_fd, Q', esbgkCollisionOp_apply]
    rw [(nonDimEsbgkEquation_iff ..).mp (hkin v ε i)]; field_simp [hKn]
  rcases hcomm with ⟨hdt_f, hdx_f, hdt_vf, hdx_vf, hdt_ef, hdx_ef, hcomm_dt_ρ, hcomm_dx_ρ,
    hcomm_dt_u, hcomm_dx_u, hcomm_dt_E, hcomm_dx_E⟩
  have hQ (w : Vec3 → ℝ → ℕ → ℝ) : (fun v ε i ↦ w v ε i * Q' t x v ε i) = fun v ε i ↦ (1 / Kn) *
      (w v ε i * esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i) := by
    ext; simp only [Q', hf'_x]; ring
  have hcons' := macroscopic_conservation_laws (R := R) (T₀ := T₀) (f := f') (Q := Q') hkin'
    (fun y ↦ (hf'_all y).1) (fun y ↦ (hf'_all y).2.1) (fun y ↦ (hf'_all y).2.2.1)
    (fun y ↦ (hf'_all y).2.2.2.1) (fun y ↦ (hf'_all y).2.2.2.2.1) (fun y ↦ (hf'_all y).2.2.2.2.2)
    ((hloc massDensity).differentiableAt_iff.mpr hdiff_ρ)
    ((hloc bulkVelocity).differentiableAt_iff.mpr hdiff_u)
    (fun a b ↦ (hloc (fun g ↦ pressureTensor g a b)).differentiableAt_iff.mpr (hdiff_P a b))
    ((hloc (totalEnergyDensity R T₀)).differentiableAt_iff.mpr hdiff_E)
    (fun b ↦ (hloc (fun g ↦ heatFlux R T₀ g b)).differentiableAt_iff.mpr (hdiff_q b))
    (by simpa [hf'_x] using hdt_f) (fun b ↦ by simpa [hf'_fd] using hdx_f b)
    (fun a ↦ by simpa [hf'_x] using hdt_vf a) (fun a b ↦ by simpa [hf'_fd] using hdx_vf a b)
    (by simpa [hf'_x] using hdt_ef) (fun b ↦ by simpa [hf'_fd] using hdx_ef b)
    (by simpa [hf'_x] using hcomm_dt_ρ)
    (fun b ↦ by rw [(hloc (fun g ↦ kineticIntegral (fun v ε i ↦ v b * g v ε i))).fderiv_eq]
                simpa [hf'_fd] using hcomm_dx_ρ b)
    (fun a ↦ by simpa [hf'_x] using hcomm_dt_u a)
    (fun a b ↦ by rw [(hloc (fun g ↦ kineticIntegral (fun v ε i ↦ v a * v b * g v ε i))).fderiv_eq]
                  simpa [hf'_fd] using hcomm_dx_u a b)
    (by simpa [hf'_x] using hcomm_dt_E)
    (fun b ↦ by rw [(hloc (fun g ↦ kineticIntegral (fun v ε (i : ℕ) ↦ ((1 / 2) * ‖v‖ ^ 2 + ε +
        (i : ℝ) * R * T₀) * v b * g v ε i))).fderiv_eq]; simpa [hf'_fd] using hcomm_dx_E b)
    (by simp only [Q', hf'_x, kineticIntegral_const_mul]
        rw [esbgkOperator_conservation_mass hδ hR hT₀ hTrotRel_x hTvib_x hPi_x hx_p.2.1, mul_zero])
    (fun a ↦ by rw [hQ (fun v _ _ ↦ v a), kineticIntegral_const_mul,
        esbgkOperator_conservation_momentum hδ hR hT₀ hx_p.1 hTrotRel_x hTvib_x hPi_x
          hx_p.2.2.1 a, mul_zero])
    (by rw [hQ (fun v ε i ↦ (1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀), kineticIntegral_const_mul,
        esbgkOperator_conservation_total_energy hδ hR hT₀ hx_p.1 hPr hEvib_x hEvibRel_x
          hTrotRel_x hPi_x (trace_tempTensor hR.ne' fun a ↦ hx_p.2.2.2.1 a a)
          hx_p.2.1 hx_p.2.2.1 htr_x hrot_x hvib_x, mul_zero])
  rcases hcons' with ⟨h1, h2, h3⟩; simp only [hf'_x] at h1 h2 h3
  rw [spatialDiv_congr_nhds (hloc fun g ↦ massDensity g • bulkVelocity g)] at h1
  rw [matrixDiv_congr_nhds (hloc fun g ↦ massDensity g • outerProduct (bulkVelocity g)
    (bulkVelocity g)), matrixDiv_congr_nhds (hloc pressureTensor)] at h2
  rw [spatialDiv_congr_nhds (hloc fun g ↦ totalEnergyDensity R T₀ g • bulkVelocity g),
    spatialDiv_congr_nhds (hloc fun g ↦ matrixMulVec (pressureTensor g) (bulkVelocity g)),
    spatialDiv_congr_nhds (hloc (heatFlux R T₀))] at h3
  exact ⟨h1, h2, h3⟩

/-! ### 4. Hydrodynamic Family Regularity and Derived `O(Kn)` Estimates -/

/-- Hydrodynamic-regime regularity for a family `f Kn` of solutions to `nonDimEsbgkEquation`
around `(t, x)` as `Kn → 0` (`Kn ≠ 0`). Contains only kinetic PDE, positivity, integrability,
differentiability, and uniform `O(1)` bounds on macroscopic gradients and transport moments. -/
structure IsHydrodynamicEsbgkFamily (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop where
  hpos_params : 0 < δ ∧ 0 < R ∧ 0 < T₀ ∧ 0 < Pr ∧ 0 < τ ∧ 0 < Zrot ∧ 0 < Zvib ∧ 0 < τc
  hbounds : ∃ ρMin ρMax TMin TMax UMax : ℝ, 0 < ρMin ∧ ρMin ≤ ρMax ∧ 0 < TMin ∧ TMin ≤ TMax ∧
    0 ≤ UMax ∧ ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), massDensity (f Kn t x) ∈ Icc ρMin ρMax ∧
      trTemp R (f Kn t x) ∈ Icc TMin TMax ∧ rotTemp δ R (f Kn t x) ∈ Icc TMin TMax ∧
      vibTemp R T₀ (f Kn t x) ∈ Icc TMin TMax ∧ eqTemp δ R T₀ (f Kn t x) ∈ Icc TMin TMax ∧
      ‖bulkVelocity (f Kn t x)‖ ≤ UMax
  hkin_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ v ε i,
    nonDimEsbgkEquation δ R T₀ Pr τ Zrot Zvib τc Kn (f Kn) t y v ε i
  hpos_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x, 0 < massDensity (f Kn t y) ∧
    0 < trTemp R (f Kn t y) ∧ 0 < rotTemp δ R (f Kn t y) ∧ 0 < specificVibEnergy R T₀ (f Kn t y) ∧
    0 < relaxationTempRot δ R τ Zrot τc (trTemp R (f Kn t y)) (rotTemp δ R (f Kn t y)) ∧
    0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R (f Kn t y)) (vibTemp R T₀ (f Kn t y)) ∧
    (relaxationTensorPi R Pr (trTemp R (f Kn t y)) (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (trTemp R (f Kn t y)) (rotTemp δ R (f Kn t y)) (vibTemp R T₀ (f Kn t y)))
      (tempTensor (f Kn t y))).PosDef
  hint_f_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x, HasKineticIntegrals (f Kn t y) ∧ (∀ a : Fin 3,
    HasKineticIntegrals (fun v ε i ↦ v a * f Kn t y v ε i)) ∧ HasKineticIntegrals (fun v ε i ↦
    (1 / 2) * ‖v - bulkVelocity (f Kn t y)‖ ^ 2 * f Kn t y v ε i) ∧ HasKineticIntegrals
    (fun v ε i ↦ ε * f Kn t y v ε i) ∧ HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ *
    f Kn t y v ε i) ∧ HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
    f Kn t y v ε i) ∧ (∀ a b : Fin 3, HasKineticIntegrals (fun v ε i ↦ (v a - bulkVelocity
    (f Kn t y) a) * (v b - bulkVelocity (f Kn t y) b) * f Kn t y v ε i)) ∧ (∀ b : Fin 3,
    HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f Kn t y)‖ ^ 2 + ε + (i : ℝ) * R
    * T₀) * (v b - bulkVelocity (f Kn t y) b) * f Kn t y v ε i))
  hint_G_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x, HasKineticIntegrals (fun v ε i ↦ ε *
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t y) v ε i) ∧ HasKineticIntegrals (fun v ε i ↦
    (i : ℝ) * R * T₀ * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t y) v ε i) ∧ (∀ a b : Fin 3,
    HasKineticIntegrals (fun v ε i ↦ (v a - bulkVelocity (f Kn t y) a) * (v b - bulkVelocity
    (f Kn t y) b) * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t y) v ε i)) ∧ (∀ b : Fin 3,
    HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f Kn t y)‖ ^ 2 + ε + (i : ℝ) * R
    * T₀) * (v b - bulkVelocity (f Kn t y) b) * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t y) v ε
    i))
  hdiff_x : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), DifferentiableAt ℝ (fun y ↦ massDensity (f Kn t y)) x ∧
    DifferentiableAt ℝ (fun y ↦ bulkVelocity (f Kn t y)) x ∧ DifferentiableAt ℝ (fun y ↦ trTemp R
      (f Kn t y)) x ∧ DifferentiableAt ℝ (fun y ↦ rotTemp δ R (f Kn t y)) x ∧ DifferentiableAt ℝ
      (fun y ↦ vibTemp R T₀ (f Kn t y)) x ∧ DifferentiableAt ℝ (fun y ↦ eqTemp δ R T₀ (f Kn t y)) x
    ∧ (∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ pressureTensor (f Kn t y) a b) x) ∧
    DifferentiableAt ℝ (fun y ↦ totalEnergyDensity R T₀ (f Kn t y)) x ∧ (∀ b : Fin 3,
      DifferentiableAt ℝ (fun y ↦ heatFlux R T₀ (f Kn t y) b) x) ∧ DifferentiableAt ℝ (fun y ↦
      transportRotMoment (f Kn) t y) x ∧ DifferentiableAt ℝ (fun y ↦ transportVibMoment R T₀ (f Kn)
      t y) x ∧ (∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ transportStressMoment (f Kn) t y a b) x)
    ∧ (∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ transportHeatMoment R T₀ (f Kn) t y b) x)
  hcomm_x : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), HasConservationCommutation R T₀ (f Kn) t x
  hO_grad_macro : (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ massDensity (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧ (∀ a b : Fin 3, (fun Kn ↦
      fderiv ℝ (fun y ↦ bulkVelocity (f Kn t y) a) x (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ))) ∧ (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ trTemp R (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧ (∀ b : Fin 3, (fun Kn ↦
      fderiv ℝ (fun y ↦ rotTemp δ R (f Kn t y)) x (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ))) ∧ (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ vibTemp R T₀ (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧ (∀ b : Fin 3, (fun Kn ↦
      fderiv ℝ (fun y ↦ eqTemp δ R T₀ (f Kn t y)) x (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)))
  hO_transport : ((fun Kn ↦ transportRotMoment (f Kn) t x) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧
    ((fun Kn ↦ transportVibMoment R T₀ (f Kn) t x) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧
    (∀ a b : Fin 3, (fun Kn ↦ transportStressMoment (f Kn) t x a b) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦
      (1 : ℝ))) ∧ (∀ a : Fin 3, (fun Kn ↦ transportHeatMoment R T₀ (f Kn) t x a) =O[𝓝[≠] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ))) ∧
        (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ transportRotMoment (f Kn) t y) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧ (∀ b : Fin 3, (fun Kn ↦
      fderiv ℝ (fun y ↦ transportVibMoment R T₀ (f Kn) t y) x (EuclideanSpace.single b 1))
      =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧ (∀ a b c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦
      transportStressMoment (f Kn) t y a b) x (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ))) ∧ (∀ a b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ transportHeatMoment R T₀
      (f Kn) t y a) x (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))

private lemma specificInternalEnergy_eq_and_pos {δ R T₀ : ℝ} {g : Vec3 → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < trTemp R g) (hTrot : 0 < rotTemp δ R g)
    (hEvib : 0 < specificVibEnergy R T₀ g)
    (htr : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity g‖ ^ 2 * g v ε i))
    (hrot : HasKineticIntegrals (fun v ε i ↦ ε * g v ε i))
    (hvib : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * g v ε i)) :
    specificInternalEnergy R T₀ g = eTr R (trTemp R g) + eRot δ R (rotTemp δ R g) +
      eVib R T₀ (vibTemp R T₀ g) ∧ 0 < specificInternalEnergy R T₀ g := by
  have heq : specificInternalEnergy R T₀ g = eTr R (trTemp R g) + eRot δ R (rotTemp δ R g) +
      eVib R T₀ (vibTemp R T₀ g) := by
    rw [specificInternalEnergy_eq_add htr hrot hvib, trTemp_apply, rotTemp_apply, vibTemp_apply,
      eTr_eTrInv hR.ne', eRot_eRotInv hδ.ne' hR.ne', eVib_eVibInv hR hT₀ hEvib]
  exact ⟨heq, heq ▸ add_pos (add_pos (eTr_pos hR hTtr) (eRot_pos hδ hR hTrot))
    (eVib_pos hR hT₀ (by rw [vibTemp_apply]; exact eVibInv_pos hR hT₀ hEvib))⟩
private lemma isBigO_of_mvt {g g' a b : ℝ → ℝ} {TMin TMax c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ Kn in l0, a Kn ∈ Icc TMin TMax) (hb : ∀ᶠ Kn in l0, b Kn ∈ Icc TMin TMax)
    (hd : ∀ z ∈ Icc TMin TMax, HasDerivAt g (g' z) z) (hge : ∀ z ∈ Icc TMin TMax, c ≤ g' z)
    (hO : (fun Kn ↦ g (a Kn) - g (b Kn)) =O[l0] id) : (fun Kn ↦ a Kn - b Kn) =O[l0] id := by
  have hlip : ∀ u ∈ Icc TMin TMax, ∀ v ∈ Icc TMin TMax, c * |u - v| ≤ |g u - g v| := by
    intro u hu v hv; wlog hle : u ≤ v generalizing u v
    · rw [abs_sub_comm u v, abs_sub_comm (g u)]; exact this v hv u hu (le_of_not_ge hle)
    rcases eq_or_lt_of_le hle with rfl | hlt; · simp
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun z hz ↦ (hd z ⟨le_trans hu.1 hz.1, le_trans hz.2 hv.2⟩).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z ⟨le_trans hu.1 hz.1.le, le_trans hz.2.le hv.2⟩)
    have hξm : ξ ∈ Icc TMin TMax := ⟨le_trans hu.1 hξ.1.le, le_trans hξ.2.le hv.2⟩
    have hvu := sub_pos.mpr hlt
    rw [abs_sub_comm (g u), abs_sub_comm u v, abs_of_pos hvu,
      show g v - g u = g' ξ * (v - u) by rw [hs]; field_simp [hvu.ne'],
      abs_of_pos (mul_pos (lt_of_lt_of_le hc (hge ξ hξm)) hvu)]
    exact mul_le_mul_of_nonneg_right (hge ξ hξm) hvu.le
  obtain ⟨C, hC⟩ := hO.bound; refine Asymptotics.IsBigO.of_bound (c⁻¹ * C) ?_
  filter_upwards [hC, ha, hb] with Kn hKC hKa hKb
  rw [Real.norm_eq_abs] at hKC ⊢; rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hc]
  exact le_trans (hlip _ hKa _ hKb) hKC
private lemma cvVib_lipschitzOn {R T₀ TMin TMax : ℝ} (hT₀ : 0 < T₀) (hTMin : 0 < TMin) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ Icc TMin TMax, ∀ b ∈ Icc TMin TMax,
      |cvVib R T₀ a - cvVib R T₀ b| ≤ L * |a - b| := by
  let g' : ℝ → ℝ := fun T ↦ R * T₀ ^ 2 / T ^ 3 * Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 3 *
    ((T₀ / T) * (Real.exp (T₀ / T) + 1) - 2 * (Real.exp (T₀ / T) - 1))
  have hcont : ContinuousOn g' (Icc TMin TMax) := fun T hT ↦ by
    have hTp := lt_of_lt_of_le hTMin hT.1
    have hsub : Real.exp (T₀ / T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hTp))).ne'
    exact (by fun_prop (disch := positivity) : ContinuousAt g' T).continuousWithinAt
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max L₀ 0, le_max_right _ _, fun a ha b hb ↦ ?_⟩
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm (cvVib R T₀ a), abs_sub_comm a b]; exact this b hb a ha (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (cvVib R T₀) g' hlt
    (fun z hz ↦ (hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin
      (le_trans ha.1 hz.1))).continuousAt.continuousWithinAt)
    (fun z hz ↦ hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin (le_trans ha.1 hz.1.le)))
  have hba := sub_pos.mpr hlt
  have hξm : ξ ∈ Icc TMin TMax := ⟨le_trans ha.1 hξ.1.le, le_trans hξ.2.le hb.2⟩
  rw [abs_sub_comm (cvVib R T₀ a), abs_sub_comm a b, abs_of_pos hba,
    show cvVib R T₀ b - cvVib R T₀ a = g' ξ * (b - a) by rw [hslope]; field_simp [hba.ne'],
    abs_mul, abs_of_pos hba]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by simpa [Real.norm_eq_abs] using hL₀ ξ hξm) (le_max_left _ _)) hba.le
private lemma isBigO_mul_one {α : Type*} {l : Filter α} {u v g : α → ℝ}
    (hu : u =O[l] (fun _ ↦ (1 : ℝ))) (hv : v =O[l] g) : (fun k ↦ u k * v k) =O[l] g := by
  simpa using hu.mul hv
private lemma isBigO_id_mul_one {l : Filter ℝ} {v : ℝ → ℝ} (hv : v =O[l] oneFn) :
    (fun Kn ↦ Kn * v Kn) =O[l] id := by
  obtain ⟨C, hC⟩ := hv.bound; refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with Kn hKn; rw [norm_one, mul_one] at hKn; rw [norm_mul, id, mul_comm C]
  exact mul_le_mul_of_nonneg_left hKn (norm_nonneg _)
private lemma isBigO_vec3_of_coord {α : Type*} {l : Filter α} {F : α → Vec3} {g : α → ℝ}
    (h : ∀ a : Fin 3, (fun k ↦ F k a) =O[l] g) : F =O[l] g := by
  choose C hC using fun a ↦ (h a).bound; refine Asymptotics.IsBigO.of_bound (|C 0| + |C 1| + |C 2|)
    ?_
  filter_upwards [hC 0, hC 1, hC 2] with k hk0 hk1 hk2
  have hnorm : ‖F k‖ ≤ |F k 0| + |F k 1| + |F k 2| := le_of_sq_le_sq (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have := abs_nonneg (F k 0); have := abs_nonneg (F k 1); have := abs_nonneg (F k 2)
    nlinarith [sq_abs (F k 0), sq_abs (F k 1), sq_abs (F k 2)]) (by positivity)
  have hgn := norm_nonneg (g k); rw [Real.norm_eq_abs] at hk0 hk1 hk2
  linarith [le_trans hk0 (mul_le_mul_of_nonneg_right (le_abs_self _) hgn),
    le_trans hk1 (mul_le_mul_of_nonneg_right (le_abs_self _) hgn),
    le_trans hk2 (mul_le_mul_of_nonneg_right (le_abs_self _) hgn)]
private lemma isBigO_mat3_of_entry {α : Type*} {l : Filter α} {M : α → Mat3} {g : α → ℝ}
    (h : ∀ a b : Fin 3, (fun k ↦ M k a b) =O[l] g) : M =O[l] g := by
  choose C hC using fun a b ↦ (h a b).bound; let Cmax : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, |C a b|
  have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Asymptotics.IsBigO.of_bound Cmax ?_
  filter_upwards [Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ hC a b] with k
    hk
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun b ↦ ?_
  have h1 : |C a b| ≤ ∑ b' : Fin 3, |C a b'| :=
    Finset.single_le_sum (f := fun b' ↦ |C a b'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
  have h2 : ∑ b' : Fin 3, |C a b'| ≤ Cmax := Finset.single_le_sum
    (f := fun a' ↦ ∑ b' : Fin 3, |C a' b'|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ a)
  exact le_trans (hk a b) (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (C a b)])
    (norm_nonneg _))
private lemma fderiv_kn_inv_mul_isBigO {ρ M F : ℝ → Vec3 → ℝ} {x : Vec3} {ρMin c : ℝ}
    (hρMin : 0 < ρMin) (b : Fin 3) (hloc : ∀ᶠ Kn in l0, ∀ᶠ y in 𝓝 x, F Kn y = Kn * (c * ((ρ Kn y)⁻¹
      * M Kn y))) (hρ_ge : ∀ᶠ Kn in l0, ρMin ≤ ρ Kn x)
    (hdiff_ρ : ∀ᶠ Kn in l0, DifferentiableAt ℝ (ρ Kn) x)
    (hdiff_M : ∀ᶠ Kn in l0, DifferentiableAt ℝ (M Kn) x)
    (hO_dρ : (fun Kn ↦ fderiv ℝ (ρ Kn) x (e3 b)) =O[l0] oneFn)
    (hO_M : (fun Kn ↦ M Kn x) =O[l0] oneFn)
    (hO_dM : (fun Kn ↦ fderiv ℝ (M Kn) x (e3 b)) =O[l0] oneFn) :
    (fun Kn ↦ fderiv ℝ (F Kn) x (e3 b)) =O[l0] id := by
  have hO_inv : (fun Kn ↦ (ρ Kn x)⁻¹) =O[l0] oneFn := Asymptotics.IsBigO.of_bound ρMin⁻¹ <|
    hρ_ge.mono fun _ hKn ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hρMin hKn)), norm_one, mul_one]
      exact inv_anti₀ hρMin hKn
  have hO_inv2 : (fun Kn ↦ -((ρ Kn x) ^ 2)⁻¹) =O[l0] oneFn := ((isBigO_mul_one hO_inv hO_inv).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl).neg_left
  have hd : (fun Kn ↦ fderiv ℝ (fun y ↦ (ρ Kn y)⁻¹ * M Kn y) x (e3 b)) =O[l0] oneFn := by
    refine ((isBigO_mul_one (isBigO_mul_one hO_inv2 hO_dρ) hO_M).add
      (isBigO_mul_one hO_inv hO_dM)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hρ_ge, hdiff_ρ, hdiff_M] with Kn hKn hdρ hdM
    have hne : ρ Kn x ≠ 0 := (lt_of_lt_of_le hρMin hKn).ne'
    rw [fderiv_fun_mul (hdρ.fun_inv hne) hdM]; simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_comp_scalar_apply (hasDerivAt_inv hne) hdρ b]; ring
  refine (isBigO_id_mul_one (hd.const_mul_left c)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hloc, hρ_ge, hdiff_ρ, hdiff_M] with Kn hK hKn hdρ hdM
  rw [Filter.EventuallyEq.fderiv_eq hK, show (fun y ↦ Kn * (c * ((ρ Kn y)⁻¹ * M Kn y))) =
      fun y ↦ (Kn * c) * ((ρ Kn y)⁻¹ * M Kn y) by ext; ring,
    fderiv_const_mul ((hdρ.fun_inv (lt_of_lt_of_le hρMin hKn).ne').fun_mul hdM)]
  simp only [smul_apply, smul_eq_mul]; ring
private lemma isBigO_fderiv_sub_of_comp {g g' : ℝ → ℝ} {T₁ T₂ : ℝ → Vec3 → ℝ} {x : Vec3} {c : ℝ}
    (hc : 0 < c) (b : Fin 3) (hd₁ : ∀ᶠ Kn in l0, DifferentiableAt ℝ (T₁ Kn) x)
    (hd₂ : ∀ᶠ Kn in l0, DifferentiableAt ℝ (T₂ Kn) x)
    (hg₁ : ∀ᶠ Kn in l0, HasDerivAt g (g' (T₁ Kn x)) (T₁ Kn x))
    (hg₂ : ∀ᶠ Kn in l0, HasDerivAt g (g' (T₂ Kn x)) (T₂ Kn x))
    (hge : ∀ᶠ Kn in l0, c ≤ g' (T₁ Kn x))
    (hO_dg : (fun Kn ↦ fderiv ℝ (fun y ↦ g (T₁ Kn y) - g (T₂ Kn y)) x (e3 b)) =O[l0] id)
    (hO_dg' : (fun Kn ↦ g' (T₁ Kn x) - g' (T₂ Kn x)) =O[l0] id)
    (hO_dT₂ : (fun Kn ↦ fderiv ℝ (T₂ Kn) x (e3 b)) =O[l0] oneFn) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ T₁ Kn y - T₂ Kn y) x (e3 b)) =O[l0] id := by
  have hprod : (fun Kn ↦ g' (T₁ Kn x) * fderiv ℝ (fun y ↦ T₁ Kn y - T₂ Kn y) x (e3 b)) =O[l0] id :=
    (hO_dg.sub (isBigO_mul_one hO_dT₂ hO_dg')).congr' (by
      filter_upwards [hd₁, hd₂, hg₁, hg₂] with Kn h1 h2 hdg1 hdg2
      have h1' : DifferentiableAt ℝ (fun y ↦ g (T₁ Kn y)) x :=
        DifferentiableAt.comp x hdg1.differentiableAt h1
      have h2' : DifferentiableAt ℝ (fun y ↦ g (T₂ Kn y)) x :=
        DifferentiableAt.comp x hdg2.differentiableAt h2
      rw [fderiv_fun_sub h1' h2', fderiv_fun_sub h1 h2]; simp only [sub_apply]
      rw [fderiv_comp_scalar_apply hdg1 h1 b, fderiv_comp_scalar_apply hdg2 h2 b]; ring)
      EventuallyEq.rfl
  obtain ⟨C, hC⟩ := hprod.bound; refine Asymptotics.IsBigO.of_bound (c⁻¹ * C) ?_
  filter_upwards [hC, hge] with Kn hKC hKge
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hc hKge)] at hKC
  rw [Real.norm_eq_abs, mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hc]
  exact le_trans (mul_le_mul_of_nonneg_right hKge (abs_nonneg _)) hKC

/-- All internal-temperature deviations (`T_{tr} - T_{rot}`, `T_{tr} - T_{vib}`,
`T_{tr} - T_{eq}`, `T_{rot} - T_{eq}`, `T_{vib} - T_{eq}`) and their spatial partial derivatives
at `x` are `O(Kn)` as `Kn → 0` (`Kn ≠ 0`) for any hydrodynamic ES-BGK family. -/
theorem euler_temp_deviations_isBigO {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    ((fun Kn ↦ trTemp R (f Kn t x) - rotTemp δ R (f Kn t x)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ trTemp R (f Kn t x) - vibTemp R T₀ (f Kn t x)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ trTemp R (f Kn t x) - eqTemp δ R T₀ (f Kn t x)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ rotTemp δ R (f Kn t x) - eqTemp δ R T₀ (f Kn t x)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ vibTemp R T₀ (f Kn t x) - eqTemp δ R T₀ (f Kn t x)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ trTemp R (f Kn t y) - rotTemp δ R (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ trTemp R (f Kn t y) - vibTemp R T₀ (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ trTemp R (f Kn t y) - eqTemp δ R T₀ (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ rotTemp δ R (f Kn t y) - eqTemp δ R T₀ (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ b : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ vibTemp R T₀ (f Kn t y) - eqTemp δ R T₀ (f Kn t y)) x
      (EuclideanSpace.single b 1)) =O[𝓝[≠] (0 : ℝ)] id) := by
  rcases h.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, hZrot, hZvib, hτc⟩
  obtain ⟨ρMin, _, TMin, TMax, _, hρMin, _, hTMin, _, _, hbd⟩ := h.hbounds
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let Ttr : ℝ → Vec3 → ℝ := fun Kn y ↦ trTemp R (f Kn t y)
  let Trot : ℝ → Vec3 → ℝ := fun Kn y ↦ rotTemp δ R (f Kn t y)
  let Tvib : ℝ → Vec3 → ℝ := fun Kn y ↦ vibTemp R T₀ (f Kn t y)
  let Teq : ℝ → Vec3 → ℝ := fun Kn y ↦ eqTemp δ R T₀ (f Kn t y)
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  have hO_invρ : (fun Kn ↦ (ρ Kn x)⁻¹) =O[l0] oneFn := Asymptotics.IsBigO.of_bound ρMin⁻¹ <|
    hbd.mono fun _ hK ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hρMin hK.1.1)), norm_one,
        mul_one]; exact inv_anti₀ hρMin hK.1.1
  have hall_loc : ∀ᶠ Kn in l0, ∀ᶠ y in 𝓝 x, (Ttr Kn y - Trot Kn y = Kn * ((2 * Zrot * τc /
      (δ * R)) * ((ρ Kn y)⁻¹ * transportRotMoment (f Kn) t y))) ∧ (eVib R T₀ (Ttr Kn y) -
      eVib R T₀ (Tvib Kn y) =
        Kn * ((Zvib * τc) * ((ρ Kn y)⁻¹ * transportVibMoment R T₀ (f Kn) t y)))
      ∧ (eTot δ R T₀ (Ttr Kn y) - eTot δ R T₀ (Teq Kn y) = (δ / 2) * R * (Ttr Kn y - Trot Kn y) +
      (eVib R T₀ (Ttr Kn y) - eVib R T₀ (Tvib Kn y))) := by
    filter_upwards [hKn_ne, h.hkin_nhds, h.hpos_nhds, h.hint_f_nhds, h.hint_G_nhds] with Kn hKn hkin
      hpos hintf hintG
    filter_upwards [hkin, hpos, hintf, hintG] with y hky hpy hfy hGy
    obtain ⟨hE_eq, hE_pos⟩ := specificInternalEnergy_eq_and_pos hδ hR hT₀ hpy.2.1 hpy.2.2.1
      hpy.2.2.2.1 hfy.2.2.1 hfy.2.2.2.1 hfy.2.2.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [nonDimEsbgk_rot_moment hδ hR hT₀ hτ.ne' hZrot.ne' hτc.ne' hKn hpy.1.ne' hpy.2.2.2.2.1
        (by rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hpy.2.2.2.2.2.1)
        hpy.2.2.2.2.2.2 hky hGy.1 hfy.2.2.2.1]; ring
    · rw [nonDimEsbgk_vib_moment hδ hR hT₀ hτ.ne' hZvib.ne' hτc.ne' hKn hpy.1.ne' hpy.2.2.2.1
        hpy.2.2.2.2.1 hpy.2.2.2.2.2.1 hpy.2.2.2.2.2.2 hky hGy.2.1 hfy.2.2.2.2.1]; ring
    · dsimp only [Ttr, Trot, Tvib, Teq]; rw [eqTemp_apply, eTot_eTotInv hδ hR hT₀ hE_pos, hE_eq,
        eTot_apply, eRot_apply, eRot_apply]; ring
  have hO_rot : (fun Kn ↦ Ttr Kn x - Trot Kn x) =O[l0] id := (isBigO_id_mul_one ((isBigO_mul_one
    hO_invρ h.hO_transport.1).const_mul_left (2 * Zrot * τc / (δ * R)))).congr'
    (hall_loc.mono fun _ k ↦ k.self_of_nhds.1.symm) EventuallyEq.rfl
  have hO_evib : (fun Kn ↦ eVib R T₀ (Ttr Kn x) - eVib R T₀ (Tvib Kn x)) =O[l0] id :=
    (isBigO_id_mul_one ((isBigO_mul_one hO_invρ h.hO_transport.2.1).const_mul_left
      (Zvib * τc))).congr' (hall_loc.mono fun _ k ↦ k.self_of_nhds.2.1.symm) EventuallyEq.rfl
  have hcv_min := cvVib_pos hR hT₀ hTMin; have h32 : 0 < (3 / 2) * R := by linarith
  have hO_vib := isBigO_of_mvt hcv_min (hbd.mono fun _ k ↦ k.2.1) (hbd.mono fun _ k ↦ k.2.2.2.1)
    (fun z hz ↦ hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTMin hz.1)) (fun z hz ↦
      (strictMonoOn_cvVib hR hT₀).monotoneOn hTMin (lt_of_lt_of_le hTMin hz.1) hz.1) hO_evib
  have hO_eTot := ((hO_rot.const_mul_left ((δ / 2) * R)).add hO_evib).congr'
    (hall_loc.mono fun _ k ↦ k.self_of_nhds.2.2.symm) EventuallyEq.rfl
  have hO_tr_eq := isBigO_of_mvt h32 (hbd.mono fun _ k ↦ k.2.1) (hbd.mono fun _ k ↦ k.2.2.2.2.1)
    (fun z hz ↦ hasDerivAt_eTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le hTMin hz.1)) (fun z hz ↦ by
      rw [cvTot_apply, cvTr_apply, cvRot_apply]
      have := cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin hz.1); nlinarith) hO_eTot
  have hO_d_rot (b : Fin 3) := fderiv_kn_inv_mul_isBigO hρMin b (hall_loc.mono fun _ k ↦ k.mono
    fun _ y ↦ y.1) (hbd.mono fun _ k ↦ k.1.1) (h.hdiff_x.mono fun _ d ↦ d.1) (h.hdiff_x.mono fun _ d
    ↦ d.2.2.2.2.2.2.2.2.2.1) (h.hO_grad_macro.1 b) h.hO_transport.1 (h.hO_transport.2.2.2.2.1 b)
  have hO_d_evib (b : Fin 3) := fderiv_kn_inv_mul_isBigO hρMin b (hall_loc.mono fun _ k ↦ k.mono
    fun _ y ↦ y.2.1) (hbd.mono fun _ k ↦ k.1.1) (h.hdiff_x.mono fun _ d ↦ d.1) (h.hdiff_x.mono
    fun _ d ↦ d.2.2.2.2.2.2.2.2.2.2.1) (h.hO_grad_macro.1 b) h.hO_transport.2.1
    (h.hO_transport.2.2.2.2.2.1 b)
  obtain ⟨Lcv, hLcv_nn, hLcv⟩ := cvVib_lipschitzOn (R := R) (TMax := TMax) hT₀ hTMin
  have hO_cv_lip {a b : ℝ → ℝ} (ha : ∀ᶠ Kn in l0, a Kn ∈ Icc TMin TMax)
      (hb : ∀ᶠ Kn in l0, b Kn ∈ Icc TMin TMax) (hO : (fun Kn ↦ a Kn - b Kn) =O[l0] id) :
      (fun Kn ↦ cvVib R T₀ (a Kn) - cvVib R T₀ (b Kn)) =O[l0] id := by
    obtain ⟨C, hC⟩ := hO.bound; refine Asymptotics.IsBigO.of_bound (Lcv * C) ?_
    filter_upwards [hC, ha, hb] with Kn hKC hKa hKb
    rw [Real.norm_eq_abs] at hKC ⊢
    exact le_trans (hLcv _ hKa _ hKb)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKC hLcv_nn)
  have hO_d_vib (b : Fin 3) := isBigO_fderiv_sub_of_comp hcv_min b
    (h.hdiff_x.mono fun _ d ↦ d.2.2.1) (h.hdiff_x.mono fun _ d ↦ d.2.2.2.2.1)
    (hbd.mono fun _ k ↦ hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTMin k.2.1.1))
    (hbd.mono fun _ k ↦ hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTMin k.2.2.2.1.1))
    (hbd.mono fun _ k ↦ (strictMonoOn_cvVib hR hT₀).monotoneOn hTMin
      (lt_of_lt_of_le hTMin k.2.1.1) k.2.1.1) (hO_d_evib b)
    (hO_cv_lip (hbd.mono fun _ k ↦ k.2.1) (hbd.mono fun _ k ↦ k.2.2.2.1) hO_vib)
    (h.hO_grad_macro.2.2.2.2.1 b)
  have hO_d_tr_eq (b : Fin 3) : (fun Kn ↦ fderiv ℝ (fun y ↦ Ttr Kn y - Teq Kn y) x (e3 b)) =O[l0] id
      := by
    have hO_deTot : (fun Kn ↦ fderiv ℝ (fun y ↦ eTot δ R T₀ (Ttr Kn y) - eTot δ R T₀ (Teq Kn y)) x
        (e3 b)) =O[l0] id := (((hO_d_rot b).const_mul_left ((δ / 2) * R)).add
        (hO_d_evib b)).congr' (by
      filter_upwards [hall_loc, hbd, h.hdiff_x] with Kn hK hKb hKd
      have h1' : DifferentiableAt ℝ (fun y ↦ eVib R T₀ (Ttr Kn y)) x := DifferentiableAt.comp x
        (hasDerivAt_eVib (R := R) hT₀ (lt_of_lt_of_le hTMin hKb.2.1.1)).differentiableAt hKd.2.2.1
      have h2' : DifferentiableAt ℝ (fun y ↦ eVib R T₀ (Tvib Kn y)) x := DifferentiableAt.comp x
        (hasDerivAt_eVib (R := R) hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.1.1)).differentiableAt
        hKd.2.2.2.2.1
      rw [Filter.EventuallyEq.fderiv_eq (hK.mono fun _ y ↦ y.2.2), fderiv_fun_add
        ((hKd.2.2.1.fun_sub hKd.2.2.2.1).const_mul _) (h1'.fun_sub h2'),
        fderiv_const_mul (hKd.2.2.1.fun_sub hKd.2.2.2.1)]
      simp only [add_apply, smul_apply, smul_eq_mul]; rfl) EventuallyEq.rfl
    exact isBigO_fderiv_sub_of_comp h32 b (h.hdiff_x.mono fun _ d ↦ d.2.2.1) (h.hdiff_x.mono fun _ d
      ↦ d.2.2.2.2.2.1) (hbd.mono fun _ k ↦ hasDerivAt_eTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le
      hTMin k.2.1.1)) (hbd.mono fun _ k ↦ hasDerivAt_eTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le
      hTMin k.2.2.2.2.1.1)) (hbd.mono fun _ k ↦ by
        rw [cvTot_apply, cvTr_apply, cvRot_apply]
        have := cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin k.2.1.1); nlinarith) hO_deTot
      ((hO_cv_lip (hbd.mono fun _ k ↦ k.2.1) (hbd.mono fun _ k ↦ k.2.2.2.2.1) hO_tr_eq).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only [Ttr, Teq]; simp only [cvTot_apply]; ring)
        EventuallyEq.rfl) (h.hO_grad_macro.2.2.2.2.2 b)
  exact ⟨hO_rot, hO_vib, hO_tr_eq, (hO_tr_eq.sub hO_rot).congr' (Eventually.of_forall fun _ ↦ by
      ring) EventuallyEq.rfl, (hO_tr_eq.sub hO_vib).congr' (Eventually.of_forall fun _ ↦ by ring)
      EventuallyEq.rfl, hO_d_rot, hO_d_vib, hO_d_tr_eq,
    fun b ↦ ((hO_d_tr_eq b).sub (hO_d_rot b)).congr' (h.hdiff_x.mono fun _ hKd ↦ by
      dsimp only [Ttr, Trot, Teq]; rw [fderiv_fun_sub hKd.2.2.1 hKd.2.2.2.2.2.1,
        fderiv_fun_sub hKd.2.2.1 hKd.2.2.2.1, fderiv_fun_sub hKd.2.2.2.1 hKd.2.2.2.2.2.1]
      simp only [sub_apply]; ring) EventuallyEq.rfl,
    fun b ↦ ((hO_d_tr_eq b).sub (hO_d_vib b)).congr' (h.hdiff_x.mono fun _ hKd ↦ by
      dsimp only [Ttr, Tvib, Teq]; rw [fderiv_fun_sub hKd.2.2.1 hKd.2.2.2.2.2.1,
        fderiv_fun_sub hKd.2.2.1 hKd.2.2.2.2.1, fderiv_fun_sub hKd.2.2.2.2.1 hKd.2.2.2.2.2.1]
      simp only [sub_apply]; ring) EventuallyEq.rfl⟩

/-- Derived `O(Kn)` asymptotic bounds on the pressure-tensor deviation `P - p I`, heat flux `q`,
and their spatial divergences for any hydrodynamic ES-BGK family. -/
theorem euler_pressure_heatFlux_isBigO {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    ((fun Kn ↦ pressureTensor (f Kn t x) -
      equilibriumPressure R (massDensity (f Kn t x)) (eqTemp δ R T₀ (f Kn t x)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ heatFlux R T₀ (f Kn t x)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ matrixDiv (fun y ↦ pressureTensor (f Kn t y) -
      equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) x) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ spatialDiv (fun y ↦
      matrixMulVec (pressureTensor (f Kn t y) -
        equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) (bulkVelocity (f Kn t y)) +
        heatFlux R T₀ (f Kn t y)) x) =O[𝓝[≠] (0 : ℝ)] id) := by
  rcases h.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, hZrot, hZvib, hτc⟩
  obtain ⟨ρMin, ρMax, _, _, UMax, hρMin, _, _, _, _, hbd⟩ := h.hbounds
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let u : ℝ → Vec3 → Vec3 := fun Kn y ↦ bulkVelocity (f Kn t y)
  let ΔP : ℝ → Vec3 → Mat3 := fun Kn y ↦ pressureTensor (f Kn t y) -
    equilibriumPressure R (ρ Kn y) (eqTemp δ R T₀ (f Kn t y)) • (1 : Mat3)
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  obtain ⟨_, _, hO_tr_eq, _, _, _, _, hO_d_tr_eq, _, _⟩ := euler_temp_deviations_isBigO h
  have hPq_loc : ∀ᶠ Kn in l0, ∀ᶠ y in 𝓝 x,
      (∀ a b : Fin 3, ΔP Kn y a b =
        (ρ Kn y * R * (trTemp R (f Kn t y) - eqTemp δ R T₀ (f Kn t y)) -
          (2 / 3) * Pr * Kn * τ * (transportRotMoment (f Kn) t y +
            transportVibMoment R T₀ (f Kn) t y)) * (1 : Mat3) a b -
          (Pr * Kn * τ) * transportStressMoment (f Kn) t y a b) ∧
      (∀ a : Fin 3, heatFlux R T₀ (f Kn t y) a =
        -(Kn * τ) * transportHeatMoment R T₀ (f Kn) t y a) := by
    filter_upwards [hKn_ne, h.hkin_nhds, h.hpos_nhds, h.hint_f_nhds, h.hint_G_nhds] with
      Kn hKn hkin hpos hintf hintG
    filter_upwards [hkin, hpos, hintf, hintG] with y hky hpy hfy hGy
    have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t y))
        (vibTemp R T₀ (f Kn t y)) := by
      rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hpy.2.2.2.2.2.1
    have hPm := nonDimEsbgk_pressure_moment hδ hR hT₀ hτ.ne' hKn hpy.1.ne' hpy.2.2.2.2.1 hTvibRel
      hpy.2.2.2.2.2.2 hky hGy.2.2.1 hfy.2.2.2.2.2.2.1
    have hTrel := nonDimEsbgk_trRel_diff hδ hR hT₀ hτ.ne' hZrot.ne' hZvib.ne' hτc.ne' hKn hpy.1.ne'
      hpy.2.2.2.1 hpy.2.2.2.2.1 hpy.2.2.2.2.2.1 hpy.2.2.2.2.2.2 hky hGy.1 hfy.2.2.2.1 hGy.2.1
      hfy.2.2.2.2.1
    have hqm := nonDimEsbgk_heatFlux_moment hδ hR hT₀ hτ.ne' hKn hpy.1.ne' hpy.2.2.2.2.1 hTvibRel
      hpy.2.2.2.2.2.2 hky hGy.2.2.2 hfy.2.2.2.2.2.2.2
    refine ⟨fun a b ↦ ?_, fun a ↦ by
      simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun w : Vec3 ↦ w a) hqm⟩
    have hab := congrArg (fun M : Mat3 ↦ M a b) hPm
    simp only [ΔP, ρ, Matrix.sub_apply, Matrix.smul_apply, relaxationTensorPi_apply,
      Matrix.add_apply, tempTensor_apply, equilibriumPressure_apply, smul_eq_mul] at hab ⊢
    have hρP : massDensity (f Kn t y) * ((massDensity (f Kn t y))⁻¹ * pressureTensor (f Kn t y) a b)
        = pressureTensor (f Kn t y) a b := mul_inv_cancel_left₀ hpy.1.ne' _
    field_simp [hPr.ne'] at hab
    linear_combination -hab + (Pr - 1) * hρP + Pr * (1 : Mat3) a b * hTrel
  have hO_ρ : (fun Kn ↦ ρ Kn x) =O[l0] oneFn := Asymptotics.IsBigO.of_bound ρMax <|
    hbd.mono fun _ hK ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hρMin hK.1.1), norm_one, mul_one]
      exact hK.1.2
  have hO_u (a : Fin 3) : (fun Kn ↦ u Kn x a) =O[l0] oneFn := Asymptotics.IsBigO.of_bound UMax <|
    hbd.mono fun _ hK ↦ by
      rw [norm_one, mul_one]; exact le_trans (PiLp.norm_apply_le _ a) hK.2.2.2.2.2
  have hO_ΔP_entry (a b : Fin 3) : (fun Kn ↦ ΔP Kn x a b) =O[l0] id :=
    (((((isBigO_mul_one hO_ρ hO_tr_eq).const_mul_left R).sub
      ((isBigO_id_mul_one (h.hO_transport.1.add h.hO_transport.2.1)).const_mul_left
        ((2 / 3) * Pr * τ))).const_mul_left ((1 : Mat3) a b)).sub
      ((isBigO_id_mul_one (h.hO_transport.2.2.1 a b)).const_mul_left (Pr * τ))).congr'
      (hPq_loc.mono fun _ hK ↦ by dsimp only; rw [hK.self_of_nhds.1 a b]; ring) EventuallyEq.rfl
  have hO_dΔP_entry (a b c : Fin 3) : (fun Kn ↦ fderiv ℝ (fun y ↦ ΔP Kn y a b) x (e3 c)) =O[l0] id
      := by
    have hMv := (h.hO_transport.2.2.2.2.1 c).add (h.hO_transport.2.2.2.2.2.1 c)
    have h1 := ((isBigO_mul_one (h.hO_grad_macro.1 c) hO_tr_eq).add
      (isBigO_mul_one hO_ρ (hO_d_tr_eq c))).const_mul_left R
    refine (((h1.sub ((isBigO_id_mul_one hMv).const_mul_left ((2 / 3) * Pr * τ))).const_mul_left
      ((1 : Mat3) a b)).sub ((isBigO_id_mul_one (h.hO_transport.2.2.2.2.2.2.1 a b c)).const_mul_left
        (Pr * τ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hPq_loc, h.hdiff_x] with Kn hK hKd
    rw [Filter.EventuallyEq.fderiv_eq (hK.mono fun y hy ↦ hy.1 a b)]
    set c₁ := (2 / 3) * Pr * Kn * τ; set c₂ := Pr * Kn * τ; set δab := (1 : Mat3) a b
    have hd_ρ := hKd.1; have hd_dT := hKd.2.2.1.fun_sub hKd.2.2.2.2.2.1
    have hd_Mr := hKd.2.2.2.2.2.2.2.2.2.1; have hd_Mv := hKd.2.2.2.2.2.2.2.2.2.2.1
    have hd_Ms := hKd.2.2.2.2.2.2.2.2.2.2.2.1 a b
    have ht1 := ((hd_ρ.mul_const R).fun_mul hd_dT).mul_const δab
    have ht2 := ((hd_Mr.fun_add hd_Mv).const_mul c₁).mul_const δab
    rw [show (fun y ↦ (ρ Kn y * R * (trTemp R (f Kn t y) - eqTemp δ R T₀ (f Kn t y)) - c₁ *
          (transportRotMoment (f Kn) t y + transportVibMoment R T₀ (f Kn) t y)) * δab - c₂ *
          transportStressMoment (f Kn) t y a b) = fun y ↦ ((ρ Kn y * R * (trTemp R (f Kn t y) -
          eqTemp δ R T₀ (f Kn t y))) * δab - (c₁ * (transportRotMoment (f Kn) t y +
          transportVibMoment R T₀ (f Kn) t y)) * δab) - c₂ * transportStressMoment (f Kn) t y a b
          by ext; ring, fderiv_fun_sub (ht1.fun_sub ht2) (hd_Ms.const_mul _),
      fderiv_fun_sub ht1 ht2, fderiv_mul_const ((hd_ρ.mul_const R).fun_mul hd_dT),
      fderiv_mul_const ((hd_Mr.fun_add hd_Mv).const_mul _), fderiv_fun_mul (hd_ρ.mul_const R) hd_dT,
      fderiv_mul_const hd_ρ, fderiv_const_mul (hd_Mr.fun_add hd_Mv), fderiv_fun_add hd_Mr hd_Mv,
      fderiv_const_mul hd_Ms]; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, c₁, c₂,
      δab]; ring
  have hO_q_coord (a : Fin 3) : (fun Kn ↦ heatFlux R T₀ (f Kn t x) a) =O[l0] id :=
    ((isBigO_id_mul_one (h.hO_transport.2.2.2.1 a)).const_mul_left (-τ)).congr'
      (hPq_loc.mono fun _ hK ↦ by dsimp only; rw [hK.self_of_nhds.2 a]; ring) EventuallyEq.rfl
  have hO_dq_coord (a b : Fin 3) :
      (fun Kn ↦ fderiv ℝ (fun y ↦ heatFlux R T₀ (f Kn t y) a) x (e3 b)) =O[l0] id :=
    ((isBigO_id_mul_one (h.hO_transport.2.2.2.2.2.2.2 a b)).const_mul_left (-τ)).congr' (by
      filter_upwards [hPq_loc, h.hdiff_x] with Kn hK hKd
      rw [Filter.EventuallyEq.fderiv_eq (hK.mono fun y hy ↦ hy.2 a),
        fderiv_const_mul (hKd.2.2.2.2.2.2.2.2.2.2.2.2 a)]
      simp only [smul_apply, smul_eq_mul]; ring) EventuallyEq.rfl
  refine ⟨isBigO_mat3_of_entry hO_ΔP_entry, isBigO_vec3_of_coord hO_q_coord,
    isBigO_vec3_of_coord fun a ↦ (((hO_dΔP_entry a 0 0).add (hO_dΔP_entry a 1 1)).add
      (hO_dΔP_entry a 2 2)).congr' (Eventually.of_forall fun _ ↦ by
        dsimp only [ΔP, ρ]; simp only [matrixDiv_apply, Fin.sum_univ_three]) EventuallyEq.rfl, ?_⟩
  have hdiff_ΔP : ∀ᶠ Kn in l0, ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ ΔP Kn y a b) x :=
    h.hdiff_x.mono fun _ hKd a b ↦ (hKd.2.2.2.2.2.2.1 a b).fun_sub <| by
      by_cases hab : a = b
      · subst hab; dsimp only [ρ]
        simpa [Matrix.smul_apply] using (hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1
      · simp [Matrix.smul_apply, hab]
  have hrow (a : Fin 3) : (fun Kn ↦ fderiv ℝ (fun y ↦ (matrixMulVec (ΔP Kn y) (u Kn y) +
      heatFlux R T₀ (f Kn t y)) a) x (e3 a)) =O[l0] id := by
    have hterm (b : Fin 3) : (fun Kn ↦ fderiv ℝ (fun y ↦ ΔP Kn y a b * u Kn y b) x (e3 a)) =O[l0] id
        := ((isBigO_mul_one (hO_u b) (hO_dΔP_entry a b a)).add
        (isBigO_mul_one (h.hO_grad_macro.2.1 b a) (hO_ΔP_entry a b))).congr' (by
          filter_upwards [h.hdiff_x, hdiff_ΔP] with Kn hKd hdΔP
          dsimp only [u]; rw [fderiv_fun_mul (hdΔP a b) (diff_coord hKd.2.1 b)]
          simp only [add_apply, smul_apply, smul_eq_mul]; ring) EventuallyEq.rfl
    exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hO_dq_coord a a)).congr' (by
      filter_upwards [h.hdiff_x, hdiff_ΔP] with Kn hKd hdΔP
      have hd_m := fun b : Fin 3 ↦ (hdΔP a b).fun_mul (diff_coord hKd.2.1 b)
      dsimp only [u]; simp only [PiLp.add_apply, matrixMulVec_apply, Fin.sum_univ_three]
      rw [fderiv_fun_add (((hd_m 0).fun_add (hd_m 1)).fun_add (hd_m 2)) (hKd.2.2.2.2.2.2.2.2.1 a),
        fderiv_fun_add ((hd_m 0).fun_add (hd_m 1)) (hd_m 2), fderiv_fun_add (hd_m 0) (hd_m 1)]
      simp only [add_apply]) EventuallyEq.rfl
  exact (((hrow 0).add (hrow 1)).add (hrow 2)).congr' (Eventually.of_forall fun _ ↦ by
    dsimp only [ΔP, ρ, u]; simp only [spatialDiv_apply, Fin.sum_univ_three]) EventuallyEq.rfl

/-! ### 5. Perturbed Conservation Identity and Compressible Euler Limits (`prop:Euler`) -/

/-- Perturbed momentum and energy conservation residual identities around an arbitrary stress-flux
ansatz `(P₀, q₀)`. -/
lemma perturbed_conservation_asymptotics {R : ℝ} {ρ Teq : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {dtE : ℝ} {dtM : EuclideanSpace ℝ (Fin 3)} {E : EuclideanSpace ℝ (Fin 3) → ℝ}
    {P P₀ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {q q₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hdiff_p : DifferentiableAt ℝ (fun y ↦ equilibriumPressure R (ρ y) (Teq y)) x)
    (hdiff_u : DifferentiableAt ℝ u x) (hdiff_E : DifferentiableAt ℝ E x)
    (hdiff_P : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ P y a b) x)
    (hdiff_P₀ : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ P₀ y a b) x)
    (hdiff_q : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ q y b) x)
    (hdiff_q₀ : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ q₀ y b) x)
    (hcons_mom : dtM + matrixDiv (fun y ↦ ρ y • outerProduct (u y) (u y)) x + matrixDiv P x = 0)
    (hcons_en : dtE + spatialDiv (fun y ↦ E y • u y) x +
      spatialDiv (fun y ↦ matrixMulVec (P y) (u y)) x + spatialDiv q x = 0) :
    (dtM + matrixDiv (fun y ↦ ρ y • outerProduct (u y) (u y)) x +
        spatialGrad (fun y ↦ equilibriumPressure R (ρ y) (Teq y)) x + matrixDiv P₀ x =
      -matrixDiv (fun y ↦ P y - equilibriumPressure R (ρ y) (Teq y) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) - P₀ y) x) ∧
    (dtE + spatialDiv (fun y ↦ (E y + equilibriumPressure R (ρ y) (Teq y)) • u y) x +
        spatialDiv (fun y ↦ matrixMulVec (P₀ y) (u y)) x + spatialDiv q₀ x =
      -spatialDiv (fun y ↦ matrixMulVec
        (P y - equilibriumPressure R (ρ y) (Teq y) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) - P₀ y) (u y) +
        (q y - q₀ y)) x) := by
  let p : Vec3 → ℝ := fun y ↦ equilibriumPressure R (ρ y) (Teq y)
  have hcomp_u := diff_coord hdiff_u
  have hdiff_p1 (a b : Fin 3) : DifferentiableAt ℝ (fun y ↦ (p y • (1 : Mat3)) a b) x := by
    by_cases hab : a = b
    · subst hab; simpa [Matrix.smul_apply, p] using hdiff_p
    · simp [Matrix.smul_apply, hab]
  refine ⟨?_, ?_⟩
  · have hdiv : matrixDiv (fun y ↦ P y - p y • (1 : Mat3) - P₀ y) x =
        matrixDiv P x - spatialGrad p x - matrixDiv P₀ x := by
      rw [matrixDiv_sub (A := fun y ↦ P y - p y • (1 : Mat3))
            (fun a b ↦ (hdiff_P a b).sub (hdiff_p1 a b)) hdiff_P₀,
          matrixDiv_sub hdiff_P hdiff_p1, matrixDiv_scalar_one]
    change _ = -matrixDiv (fun y ↦ P y - p y • (1 : Mat3) - P₀ y) x; rw [hdiv]; ext a
    have ha := congrArg (fun w : Vec3 ↦ w a) hcons_mom
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at ha ⊢; linarith
  · have hfn : (fun y ↦ matrixMulVec (P y - p y • (1 : Mat3) - P₀ y) (u y) + (q y - q₀ y)) = fun y
        ↦ (matrixMulVec (P y) (u y) + q y) - (p y • u y + matrixMulVec (P₀ y) (u y) + q₀ y) := by
      ext y a; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        matrixMulVec_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_three]; fin_cases a <;> simp <;> ring
    have hdPu := diff_matVec hdiff_P hdiff_u; have hdP₀u := diff_matVec hdiff_P₀ hdiff_u
    have hdpu (b : Fin 3) : DifferentiableAt ℝ (fun y ↦ (p y • u y) b) x := by
      simpa [PiLp.smul_apply, smul_eq_mul, p] using hdiff_p.fun_mul (hcomp_u b)
    have hdEu (b : Fin 3) : DifferentiableAt ℝ (fun y ↦ (E y • u y) b) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using hdiff_E.fun_mul (hcomp_u b)
    have hdiv_en : spatialDiv (fun y ↦ matrixMulVec (P y - p y • (1 : Mat3) - P₀ y) (u y) +
          (q y - q₀ y)) x = spatialDiv (fun y ↦ matrixMulVec (P y) (u y)) x + spatialDiv q x -
          (spatialDiv (fun y ↦ p y • u y) x + spatialDiv (fun y ↦ matrixMulVec (P₀ y) (u y)) x +
            spatialDiv q₀ x) := by
      rw [hfn, spatialDiv_sub (fun b ↦ (hdPu b).fun_add (hdiff_q b))
          (fun b ↦ ((hdpu b).fun_add (hdP₀u b)).fun_add (hdiff_q₀ b)), spatialDiv_add hdPu hdiff_q,
        spatialDiv_add (fun b ↦ (hdpu b).fun_add (hdP₀u b)) hdiff_q₀, spatialDiv_add hdpu hdP₀u]
    have hsplit_Eu : spatialDiv (fun y ↦ (E y + p y) • u y) x = spatialDiv (fun y ↦ E y • u y) x +
        spatialDiv (fun y ↦ p y • u y) x := by
      rw [show (fun y ↦ (E y + p y) • u y) = fun y ↦ E y • u y + p y • u y by
          ext y a; simp [PiLp.add_apply, PiLp.smul_apply, add_mul], spatialDiv_add hdEu hdpu]
    linarith [hcons_en, hdiv_en, hsplit_Eu]

/-- Conservative compressible Euler asymptotics up to `O(Kn)` derived directly from the
non-dimensional ES-BGK kinetic equation (Prop. `prop:Euler`, Eq. `eq-euler`). -/
theorem euler_conservative_asymptotics {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (∀ᶠ Kn in 𝓝[≠] (0 : ℝ), deriv (fun s ↦ massDensity (f Kn s x)) t +
        spatialDiv (fun y ↦ massDensity (f Kn t y) • bulkVelocity (f Kn t y)) x = 0) ∧
    ((fun Kn ↦ WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f Kn s x) a) t) +
        matrixDiv (fun y ↦ massDensity (f Kn t y) •
          outerProduct (bulkVelocity (f Kn t y)) (bulkVelocity (f Kn t y))) x +
        spatialGrad (fun y ↦ equilibriumPressure R (massDensity (f Kn t y))
          (eqTemp δ R T₀ (f Kn t y))) x) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ deriv (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) t +
        spatialDiv (fun y ↦ (totalEnergyDensity R T₀ (f Kn t y) +
          equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y))) •
          bulkVelocity (f Kn t y)) x) =O[𝓝[≠] (0 : ℝ)] id) := by
  rcases h.hpos_params with ⟨hδ, hR, hT₀, hPr, _, _, _, _⟩
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let u : ℝ → Vec3 → Vec3 := fun Kn y ↦ bulkVelocity (f Kn t y)
  let p : ℝ → Vec3 → ℝ := fun Kn y ↦ equilibriumPressure R (ρ Kn y) (eqTemp δ R T₀ (f Kn t y))
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  obtain ⟨_, _, hO_divP, hO_divEn⟩ := euler_pressure_heatFlux_isBigO h
  have hcons : ∀ᶠ Kn in l0,
      (deriv (fun s ↦ massDensity (f Kn s x)) t + spatialDiv (fun y ↦ ρ Kn y • u Kn y) x = 0) ∧
      (WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f Kn s x) a) t) +
        matrixDiv (fun y ↦ ρ Kn y • outerProduct (u Kn y) (u Kn y)) x + spatialGrad (p Kn) x =
        -matrixDiv (fun y ↦ pressureTensor (f Kn t y) - p Kn y • (1 : Mat3)) x) ∧
      (deriv (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) t +
        spatialDiv (fun y ↦ (totalEnergyDensity R T₀ (f Kn t y) + p Kn y) • u Kn y) x =
        -spatialDiv (fun y ↦ matrixMulVec (pressureTensor (f Kn t y) - p Kn y • (1 : Mat3)) (u Kn y)
          + heatFlux R T₀ (f Kn t y)) x) := by
    filter_upwards [hKn_ne, h.hkin_nhds, h.hpos_nhds, h.hint_f_nhds, h.hdiff_x, h.hcomm_x] with
      Kn hKn hkin hpos hintf hKd hKc
    have hpx := hpos.self_of_nhds; have hfx := hintf.self_of_nhds
    have hcl := nonDimEsbgk_conservation_laws hδ hR hT₀ hPr.ne' hKn hkin.self_of_nhds
      hpx.2.2.2.1 hpx.2.2.2.2.1 hpx.2.2.2.2.2.1 hpx.2.2.2.2.2.2 hfx.2.2.1 hfx.2.2.2.1 hfx.2.2.2.2.1
      (by filter_upwards [hpos, hintf] with y hpy hfy
          exact ⟨hpy.1.ne', hfy.1, hfy.2.1, hfy.2.2.2.2.2.2.1, hfy.2.2.2.2.2.1, hfy.2.2.2.2.2.2.2⟩)
      hKd.1 hKd.2.1 hKd.2.2.2.2.2.2.1 hKd.2.2.2.2.2.2.2.1 hKd.2.2.2.2.2.2.2.2.1 hKc
    obtain ⟨hmom, hen⟩ := perturbed_conservation_asymptotics (P₀ := fun _ ↦ 0) (q₀ := fun _ ↦ 0)
      ((hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1) hKd.2.1 hKd.2.2.2.2.2.2.2.1 hKd.2.2.2.2.2.2.1
      (fun _ _ ↦ differentiableAt_const _) hKd.2.2.2.2.2.2.2.2.1 (fun _ ↦ differentiableAt_const _)
      hcl.2.1 hcl.2.2
    have hP0 : matrixDiv (fun _ : Vec3 ↦ (0 : Mat3)) x = 0 := by
      ext; simp [matrixDiv_apply, fderiv_const_apply]
    have hq0 : spatialDiv (fun _ : Vec3 ↦ (0 : Vec3)) x = 0 := by
      simp [spatialDiv_apply, fderiv_const_apply]
    have hPu0 : spatialDiv (fun y ↦ matrixMulVec (0 : Mat3) (bulkVelocity (f Kn t y))) x = 0 := by
      simp [spatialDiv_apply, matrixMulVec_apply, fderiv_const_apply]
    simp only [sub_zero, hP0, hq0, hPu0, add_zero] at hmom hen; exact ⟨hcl.1, hmom, hen⟩
  exact ⟨hcons.mono fun _ hc ↦ hc.1,
    hO_divP.neg_left.congr' (hcons.mono fun _ hc ↦ hc.2.1.symm) EventuallyEq.rfl,
    hO_divEn.neg_left.congr' (hcons.mono fun _ hc ↦ hc.2.2.symm) EventuallyEq.rfl⟩

/-- Non-conservative Euler asymptotics up to `O(Kn)` (Prop. `prop:Euler`, Eq. `eq-euler_nc`). -/
theorem euler_nonconservative_asymptotics {δ R T₀ Kn C₁ C₂ : ℝ}
    {ρ Teq : EuclideanSpace ℝ (Fin 3) → ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {dtρ dtTeq : ℝ} {dtu Rmom : EuclideanSpace ℝ (Fin 3)} {Ren : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ_pos : 0 < ρ x) (hTeq_pos : 0 < Teq x)
    (hdiff_ρ : DifferentiableAt ℝ ρ x) (hdiff_u : DifferentiableAt ℝ u x)
    (hdiff_Teq : DifferentiableAt ℝ Teq x)
    (hdiff_p : DifferentiableAt ℝ (fun y ↦ equilibriumPressure R (ρ y) (Teq y)) x)
    (hcons_mass : dtρ + spatialDiv (fun y ↦ ρ y • u y) x = 0)
    (hcons_mom : (dtρ • u x + ρ x • dtu) + matrixDiv (fun y ↦ ρ y • outerProduct (u y) (u y)) x +
      spatialGrad (fun y ↦ equilibriumPressure R (ρ y) (Teq y)) x = Rmom)
    (hcons_en : ((1 / 2) * dtρ * ‖u x‖ ^ 2 + ρ x * ⟪u x, dtu⟫ +
      dtρ * eTot δ R T₀ (Teq x) + ρ x * cvTot δ R T₀ (Teq x) * dtTeq) +
      spatialDiv (fun y ↦ ((1 / 2) * ρ y * ‖u y‖ ^ 2 + ρ y * eTot δ R T₀ (Teq y) +
        equilibriumPressure R (ρ y) (Teq y)) • u y) x = Ren)
    (hO_mom : ‖Rmom‖ ≤ C₁ * |Kn|) (hO_en : |Ren - ⟪u x, Rmom⟫| ≤ C₂ * |Kn|) :
    (dtρ + ⟪spatialGrad ρ x, u x⟫ + ρ x * spatialDiv u x = 0) ∧
      ‖dtu + matrixMulVec (velGrad u x) (u x) +
        (ρ x)⁻¹ • spatialGrad (fun y ↦ equilibriumPressure R (ρ y) (Teq y)) x‖ ≤
        (ρ x)⁻¹ * C₁ * |Kn| ∧
      |dtTeq + ⟪spatialGrad Teq x, u x⟫ +
        (adiabaticIndex δ R T₀ (Teq x) - 1) * Teq x * spatialDiv u x| ≤
        (ρ x * cvTot δ R T₀ (Teq x))⁻¹ * C₂ * |Kn| := by
  let p : Vec3 → ℝ := fun y ↦ equilibriumPressure R (ρ y) (Teq y)
  have hcomp_u := diff_coord hdiff_u; have hcv_pos := cvTot_pos hδ hR hT₀ hTeq_pos
  have hcont : dtρ + ⟪spatialGrad ρ x, u x⟫ + ρ x * spatialDiv u x = 0 := by
    rw [spatialDiv_scalar_smul hdiff_ρ hdiff_u] at hcons_mass; linarith
  have hmom_res : dtu + matrixMulVec (velGrad u x) (u x) + (ρ x)⁻¹ • spatialGrad p x =
      (ρ x)⁻¹ • Rmom := by
    ext a; have ha := congrArg (fun w : Vec3 ↦ w a) hcons_mom
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matrixDiv_apply,
      matrixMulVec_apply, velGrad_apply, Fin.sum_univ_three] at ha ⊢
    have hdiv_uu (b : Fin 3) : fderiv ℝ (fun y ↦ (ρ y • outerProduct (u y) (u y)) a b) x (e3 b) =
        fderiv ℝ (fun y ↦ ρ y * u y b) x (e3 b) * u x a +
          (ρ x * u x b) * fderiv ℝ (fun y ↦ u y a) x (e3 b) := by
      rw [show (fun y ↦ (ρ y • outerProduct (u y) (u y)) a b) = fun y ↦ (ρ y * u y b) * u y a by
            ext; simp [Matrix.smul_apply, outerProduct_apply]; ring,
        fderiv_fun_mul (hdiff_ρ.fun_mul (hcomp_u b)) (hcomp_u a)]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    rw [hdiv_uu 0, hdiv_uu 1, hdiv_uu 2] at ha
    have hdiv_ρu : fderiv ℝ (fun y ↦ ρ y * u y 0) x (e3 0) + fderiv ℝ (fun y ↦ ρ y * u y 1) x (e3 1)
        + fderiv ℝ (fun y ↦ ρ y * u y 2) x (e3 2) = spatialDiv (fun y ↦ ρ y • u y) x := by
      simp [spatialDiv_apply, Fin.sum_univ_three]
    have h1 : ρ x * (dtu a + (fderiv ℝ (fun y ↦ u y a) x (e3 0) * u x 0 +
        fderiv ℝ (fun y ↦ u y a) x (e3 1) * u x 1 + fderiv ℝ (fun y ↦ u y a) x (e3 2) * u x 2)) +
        spatialGrad p x a = Rmom a := by
      dsimp only [p]; linear_combination ha - u x a * hcons_mass - u x a * hdiv_ρu
    rw [← h1]; field_simp [hρ_pos.ne']
  have htemp_res : dtTeq + ⟪spatialGrad Teq x, u x⟫ + (adiabaticIndex δ R T₀ (Teq x) - 1) * Teq x *
      spatialDiv u x = (ρ x * cvTot δ R T₀ (Teq x))⁻¹ * (Ren - ⟪u x, Rmom⟫) := by
    have hdiff_norm : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ 2) x := by
      rw [show (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2 by
        ext; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring]
      exact (((hcomp_u 0).fun_mul (hcomp_u 0)).fun_add
        ((hcomp_u 1).fun_mul (hcomp_u 1))).fun_add ((hcomp_u 2).fun_mul (hcomp_u 2))
    have hdiff_e : DifferentiableAt ℝ (fun y ↦ eTot δ R T₀ (Teq y)) x :=
      DifferentiableAt.comp x
        (hasDerivAt_eTot (δ := δ) (R := R) hT₀ hTeq_pos).differentiableAt hdiff_Teq
    have hd1 := (hdiff_ρ.const_mul (1 / 2)).fun_mul hdiff_norm; have hd2 := hdiff_ρ.fun_mul hdiff_e
    rw [spatialDiv_scalar_smul ((hd1.fun_add hd2).fun_add hdiff_p) hdiff_u] at hcons_en
    have hgrad_sc : ⟪spatialGrad (fun y ↦ (1 / 2) * ρ y * ‖u y‖ ^ 2 + ρ y * eTot δ R T₀ (Teq y) +
        p y) x, u x⟫ = (1 / 2) * ‖u x‖ ^ 2 * ⟪spatialGrad ρ x, u x⟫ + ρ x * ⟪u x, matrixMulVec
        (velGrad u x) (u x)⟫ + eTot δ R T₀ (Teq x) * ⟪spatialGrad ρ x, u x⟫ +
        ρ x * cvTot δ R T₀ (Teq x) * ⟪spatialGrad Teq x, u x⟫ + ⟪spatialGrad p x, u x⟫ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        spatialGrad_apply, matrixMulVec_apply, velGrad_apply, Fin.sum_univ_three]
      have hterm (b : Fin 3) : fderiv ℝ (fun y ↦ (1 / 2) * ρ y * ‖u y‖ ^ 2 + ρ y * eTot δ R T₀
          (Teq y) + p y) x (e3 b) = (1 / 2) * ‖u x‖ ^ 2 * fderiv ℝ ρ x (e3 b) + ρ x * (u x 0 *
          fderiv ℝ (fun y ↦ u y 0) x (e3 b) + u x 1 * fderiv ℝ (fun y ↦ u y 1) x (e3 b) + u x 2 *
          fderiv ℝ (fun y ↦ u y 2) x (e3 b)) + eTot δ R T₀ (Teq x) * fderiv ℝ ρ x (e3 b) +
          ρ x * cvTot δ R T₀ (Teq x) * fderiv ℝ Teq x (e3 b) + fderiv ℝ p x (e3 b) := by
        rw [fderiv_fun_add (hd1.fun_add hd2) hdiff_p, fderiv_fun_add hd1 hd2,
          fderiv_fun_mul (hdiff_ρ.const_mul (1 / 2)) hdiff_norm, fderiv_fun_mul hdiff_ρ hdiff_e,
          fderiv_const_mul hdiff_ρ (1 / 2)]; simp only [add_apply, smul_apply, smul_eq_mul]
        rw [fderiv_norm_sq_apply hdiff_u b,
          fderiv_comp_scalar_apply (hasDerivAt_eTot (δ := δ) (R := R) hT₀ hTeq_pos) hdiff_Teq b]
        ring
      rw [hterm 0, hterm 1, hterm 2]; ring
    have hinner_mom : ⟪u x, dtu + matrixMulVec (velGrad u x) (u x) + (ρ x)⁻¹ • spatialGrad p x⟫ =
        (ρ x)⁻¹ * ⟪u x, Rmom⟫ := by rw [hmom_res, inner_smul_right]
    rw [inner_add_right, inner_add_right, inner_smul_right] at hinner_mom
    have hinner_mom' : ρ x * ⟪u x, dtu⟫ + ρ x * ⟪u x, matrixMulVec (velGrad u x) (u x)⟫ +
        ⟪u x, spatialGrad p x⟫ = ⟪u x, Rmom⟫ := by
      have hmul := congrArg (fun s ↦ ρ x * s) hinner_mom; field_simp [hρ_pos.ne'] at hmul; linarith
    rw [hgrad_sc] at hcons_en
    have hbal : ρ x * cvTot δ R T₀ (Teq x) * (dtTeq + ⟪spatialGrad Teq x, u x⟫ +
        (adiabaticIndex δ R T₀ (Teq x) - 1) * Teq x * spatialDiv u x) = Ren - ⟪u x, Rmom⟫ := by
      have hz : ((1 / 2) * ‖u x‖ ^ 2 + eTot δ R T₀ (Teq x)) *
          (dtρ + ⟪spatialGrad ρ x, u x⟫ + ρ x * spatialDiv u x) = 0 := by rw [hcont]; ring
      have hp_mul : p x * spatialDiv u x = ρ x * cvTot δ R T₀ (Teq x) *
          ((adiabaticIndex δ R T₀ (Teq x) - 1) * Teq x * spatialDiv u x) := by
        dsimp [p]; rw [equilibriumPressure_eq_adiabaticIndex (ρ := ρ x) hcv_pos.ne']; ring
      linarith [hcons_en, hinner_mom', real_inner_comm (spatialGrad p x) (u x), hz, hp_mul]
    rw [← hbal]; field_simp [hρ_pos.ne', hcv_pos.ne']
  refine ⟨hcont, ?_, ?_⟩
  · rw [hmom_res, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left hO_mom (inv_nonneg.mpr hρ_pos.le)
  · rw [htemp_res, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hρ_pos hcv_pos)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hO_en (inv_nonneg.mpr (mul_pos hρ_pos hcv_pos).le)

/-- Non-conservative compressible Euler asymptotics up to `O(Kn)` derived directly from the
non-dimensional ES-BGK kinetic equation (Prop. `prop:Euler`, Eq. `eq-euler_nc`). -/
theorem euler_nonconservative_asymptotics_of_esbgk {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x)
    (hdiff_t_ρ : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), DifferentiableAt ℝ (fun s ↦ massDensity (f Kn s x)) t)
    (hdiff_t_u : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), DifferentiableAt ℝ (fun s ↦ bulkVelocity (f Kn s x)) t)
    (hdiff_t_Teq : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ eqTemp δ R T₀ (f Kn s x)) t)
    (ht_int : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      HasKineticIntegrals (f Kn s x) ∧
      (∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f Kn s x v ε i)) ∧
      HasKineticIntegrals (fun v ε i ↦
        ((1 / 2) * ‖v - bulkVelocity (f Kn s x)‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f Kn s x v ε i) ∧
      0 < specificInternalEnergy R T₀ (f Kn s x)) :
    (∀ᶠ Kn in 𝓝[≠] (0 : ℝ), deriv (fun s ↦ massDensity (f Kn s x)) t +
      ⟪spatialGrad (fun y ↦ massDensity (f Kn t y)) x, bulkVelocity (f Kn t x)⟫ +
      massDensity (f Kn t x) * spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x = 0) ∧
    ((fun Kn ↦ WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f Kn s x) a) t) +
      matrixMulVec (velGrad (fun y ↦ bulkVelocity (f Kn t y)) x) (bulkVelocity (f Kn t x)) +
      (massDensity (f Kn t x))⁻¹ • spatialGrad (fun y ↦
        equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y))) x)
      =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ deriv (fun s ↦ eqTemp δ R T₀ (f Kn s x)) t +
      ⟪spatialGrad (fun y ↦ eqTemp δ R T₀ (f Kn t y)) x, bulkVelocity (f Kn t x)⟫ +
      (adiabaticIndex δ R T₀ (eqTemp δ R T₀ (f Kn t x)) - 1) * eqTemp δ R T₀ (f Kn t x) *
        spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x) =O[𝓝[≠] (0 : ℝ)] id) := by
  rcases h.hpos_params with ⟨hδ, hR, hT₀, _, _, _, _, _⟩
  obtain ⟨ρMin, _, TMin, _, UMax, hρMin, _, hTMin, _, hUMax, hbd⟩ := h.hbounds
  obtain ⟨hcons_m, hO_mom, hO_en⟩ := euler_conservative_asymptotics h
  obtain ⟨C₁, hC₁⟩ := hO_mom.bound; obtain ⟨C₂, hC₂⟩ := hO_en.bound
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let u : ℝ → Vec3 → Vec3 := fun Kn y ↦ bulkVelocity (f Kn t y)
  let Teq : ℝ → Vec3 → ℝ := fun Kn y ↦ eqTemp δ R T₀ (f Kn t y)
  let p : ℝ → Vec3 → ℝ := fun Kn y ↦ equilibriumPressure R (ρ Kn y) (Teq Kn y)
  let rM : ℝ → ℝ := fun Kn ↦ deriv (fun s ↦ massDensity (f Kn s x)) t +
    ⟪spatialGrad (ρ Kn) x, u Kn x⟫ + ρ Kn x * spatialDiv (u Kn) x
  let rU : ℝ → Vec3 := fun Kn ↦ WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f Kn s x) a) t)
    + matrixMulVec (velGrad (u Kn) x) (u Kn x) + (ρ Kn x)⁻¹ • spatialGrad (p Kn) x
  let rT : ℝ → ℝ := fun Kn ↦ deriv (fun s ↦ eqTemp δ R T₀ (f Kn s x)) t + ⟪spatialGrad (Teq Kn) x,
    u Kn x⟫ + (adiabaticIndex δ R T₀ (Teq Kn x) - 1) * Teq Kn x * spatialDiv (u Kn) x
  have hnc : ∀ᶠ Kn in l0, rM Kn = 0 ∧ ‖rU Kn‖ ≤ ρMin⁻¹ * |C₁| * ‖Kn‖ ∧
      |rT Kn| ≤ (ρMin * ((3 / 2) * R))⁻¹ * (|C₂| + UMax * |C₁|) * ‖Kn‖ := by
    filter_upwards [hbd, h.hpos_nhds, h.hint_f_nhds, h.hdiff_x, hcons_m, hC₁, hC₂, hdiff_t_ρ,
      hdiff_t_u, hdiff_t_Teq, ht_int] with Kn hK hpos hintf hKd hcm hm_bd he_bd hdρt hdut hdTeqt hti
    have hρ_pos := lt_of_lt_of_le hρMin hK.1.1; have hTeq_pos := lt_of_lt_of_le hTMin hK.2.2.2.2.1.1
    have hdu_c (a : Fin 3) : DifferentiableAt ℝ (fun s ↦ bulkVelocity (f Kn s x) a) t :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t
        hdut.hasDerivAt).differentiableAt
    have hρ_ev : ∀ᶠ s in 𝓝 t, massDensity (f Kn s x) ≠ 0 :=
      hdρt.continuousAt.eventually_ne hρ_pos.ne'
    have hdtM : WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f Kn s x) a) t) =
        deriv (fun s ↦ massDensity (f Kn s x)) t • u Kn x +
          ρ Kn x • WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f Kn s x) a) t) := by
      ext a
      have hev : (fun s ↦ momentumDensity (f Kn s x) a) =ᶠ[𝓝 t] fun s ↦ massDensity (f Kn s x) *
          bulkVelocity (f Kn s x) a := hρ_ev.mono fun s hs ↦ by
            dsimp only; rw [bulkVelocity_apply, mul_inv_cancel_left₀ hs]
      rw [PiLp.toLp_apply, hev.deriv_eq, deriv_fun_mul hdρt (hdu_c a)]
      simp [ρ, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdtE : deriv (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) t =
        (1 / 2) * deriv (fun s ↦ massDensity (f Kn s x)) t * ‖u Kn x‖ ^ 2 + ρ Kn x * ⟪u Kn x,
          WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f Kn s x) a) t)⟫ +
        deriv (fun s ↦ massDensity (f Kn s x)) t * eTot δ R T₀ (Teq Kn x) +
        ρ Kn x * cvTot δ R T₀ (Teq Kn x) * deriv (fun s ↦ eqTemp δ R T₀ (f Kn s x)) t := by
      have hev : (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) =ᶠ[𝓝 t] fun s ↦ (1 / 2) *
          massDensity (f Kn s x) * ‖bulkVelocity (f Kn s x)‖ ^ 2 +
          massDensity (f Kn s x) * eTot δ R T₀ (eqTemp δ R T₀ (f Kn s x)) := by
        filter_upwards [hρ_ev, hti] with s hρs ⟨hf1, hf2, hf3, hEs⟩
        rw [totalEnergyDensity_eq_kinetic_add_internal hf1 hf2 hf3 hρs,
          eqTemp_apply, eTot_eTotInv hδ hR hT₀ hEs]
      have hd_n2 : HasDerivAt (fun s ↦ ‖bulkVelocity (f Kn s x)‖ ^ 2) (2 * ⟪u Kn x,
          WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f Kn s x) a) t)⟫) t :=
        ((((hdu_c 0).hasDerivAt.mul (hdu_c 0).hasDerivAt).add ((hdu_c 1).hasDerivAt.mul
          (hdu_c 1).hasDerivAt)).add ((hdu_c 2).hasDerivAt.mul (hdu_c 2).hasDerivAt))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
            dsimp only [Pi.add_apply, Pi.mul_apply]
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring) |>.congr_deriv (by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            simp only [star_trivial]; ring)
      have hd_e : HasDerivAt (fun s ↦ eTot δ R T₀ (eqTemp δ R T₀ (f Kn s x)))
          (cvTot δ R T₀ (Teq Kn x) * deriv (fun s ↦ eqTemp δ R T₀ (f Kn s x)) t) t :=
        (hasDerivAt_eTot (δ := δ) (R := R) hT₀ hTeq_pos).comp t hdTeqt.hasDerivAt
      rw [hev.deriv_eq, (((hdρt.hasDerivAt.const_mul (1 / 2)).fun_mul hd_n2).fun_add
        (hdρt.hasDerivAt.fun_mul hd_e)).deriv]; dsimp only [ρ, u, Teq]; ring
    have hsp_E : spatialDiv (fun y ↦ (totalEnergyDensity R T₀ (f Kn t y) + p Kn y) • u Kn y) x =
        spatialDiv (fun y ↦ ((1 / 2) * ρ Kn y * ‖u Kn y‖ ^ 2 + ρ Kn y * eTot δ R T₀ (Teq Kn y) +
          p Kn y) • u Kn y) x := by
      refine spatialDiv_congr_nhds ?_; filter_upwards [hpos, hintf] with y hpy hfy
      have hint_int : HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v - u Kn y‖ ^ 2 + ε +
          (i : ℝ) * R * T₀) * f Kn t y v ε i) :=
        by convert (hfy.2.2.1.add hfy.2.2.2.1).add hfy.2.2.2.2.1 using 1; ext; ring
      obtain ⟨_, hE_pos⟩ := specificInternalEnergy_eq_and_pos hδ hR hT₀ hpy.2.1 hpy.2.2.1
        hpy.2.2.2.1 hfy.2.2.1 hfy.2.2.2.1 hfy.2.2.2.2.1; dsimp only [ρ, u, Teq, p]
      rw [totalEnergyDensity_eq_kinetic_add_internal hfy.1 hfy.2.1 hint_int hpy.1.ne',
        eqTemp_apply, eTot_eTotInv hδ hR hT₀ hE_pos]
    set Rmom := WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f Kn s x) a) t) +
      matrixDiv (fun y ↦ ρ Kn y • outerProduct (u Kn y) (u Kn y)) x + spatialGrad (p Kn) x
    set Ren := deriv (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) t +
      spatialDiv (fun y ↦ (totalEnergyDensity R T₀ (f Kn t y) + p Kn y) • u Kn y) x
    have hRm : ‖Rmom‖ ≤ |C₁| * |Kn| := le_trans hm_bd (by
      rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    have hRe : |Ren - ⟪u Kn x, Rmom⟫| ≤ (|C₂| + UMax * |C₁|) * |Kn| := by
      have h1 : |Ren| ≤ |C₂| * |Kn| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at he_bd
        exact le_trans he_bd (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
      have h2 := le_trans (abs_real_inner_le_norm (u Kn x) Rmom)
        (mul_le_mul hK.2.2.2.2.2 hRm (norm_nonneg _) hUMax)
      linarith [abs_sub Ren ⟪u Kn x, Rmom⟫]
    obtain ⟨h1, h2, h3⟩ := euler_nonconservative_asymptotics hδ hR hT₀ hρ_pos hTeq_pos hKd.1
      hKd.2.1 hKd.2.2.2.2.2.1 ((hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1) hcm
      (by rw [← hdtM]) (by rw [← hdtE, ← hsp_E]) hRm hRe
    have hcv_ge : (3 / 2) * R ≤ cvTot δ R T₀ (Teq Kn x) := by
      rw [cvTot_apply, cvTr_apply, cvRot_apply]; have := cvVib_pos hR hT₀ hTeq_pos; nlinarith
    have h32 : 0 < (3 / 2) * R := by linarith
    refine ⟨h1, le_trans h2 ?_, le_trans h3 ?_⟩
    · rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀ hρMin hK.1.1)
        (abs_nonneg _)) (abs_nonneg _)
    · rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hρMin h32)
        (mul_le_mul hK.1.1 hcv_ge h32.le hρ_pos.le)) (by positivity)) (abs_nonneg _)
  exact ⟨hnc.mono fun _ hc ↦ hc.1,
    Asymptotics.IsBigO.of_bound (ρMin⁻¹ * |C₁|) (hnc.mono fun _ hc ↦ hc.2.1),
    Asymptotics.IsBigO.of_bound ((ρMin * ((3 / 2) * R))⁻¹ * (|C₂| + UMax * |C₁|))
      (hnc.mono fun _ hc ↦ by rw [Real.norm_eq_abs]; exact hc.2.2)⟩
end Papers.arxiv_2202_10906
