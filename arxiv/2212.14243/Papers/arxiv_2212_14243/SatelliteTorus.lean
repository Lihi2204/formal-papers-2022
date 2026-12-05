module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.TorusFourier
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# The Satellite Problem and Secular/Periodic Torus Projections

Formalization (under standard Lean axioms) of Section 2 (lines 167–203) and the torus averaging
framework of Section 3 (lines 274–292) of Niccolò Pilloni and Claudio Saccon, *"On an analytical
method for the satellite problem revisited"*, `arXiv:2212.14243v1`
(`Satellite_revisited.tex`).

## Main declarations

- **Section 2**: `zonalHarmonicTerm`, `oblateEarthPotential`,
  `zonalHarmonicTerm_two`, `rotZ`, `zonalHarmonicTerm_rotZ`, `oblateEarthPotential_rotZ`,
  `reflectZ`, `zonalHarmonicTerm_reflectZ`, `IsSatelliteTrajectory`,
  `circularKeplerOrbit_isSatelliteTrajectory`.
- **Section 3 — Torus Projections**: `secularPart`, `periodicPart`,
  `torusMeanV_fin_one_eq_intervalIntegral`, `torusMeanV_fin_two_eq_intervalIntegral`,
  `torusMeanV_fin_three_eq_intervalIntegral`, `torusMeanV_fin_three_indep_third`,
  `secularPart_fin_one_eq_intervalIntegral`, `secularPart_fin_two_eq_intervalIntegral`,
  `secularPart_fin_three_eq_intervalIntegral`, `secularPart_fin_three_indep_third`,
  and projection identities (`secularPart_add_periodicPart`, `secularPart_secularPart`,
  `periodicPart_secularPart`, `secularPart_periodicPart`, `periodicPart_periodicPart`,
  `eq_secularPart_iff_indep`).
-/

namespace Papers.arxiv_2212_14243

open Set Filter Topology MeasureTheory
open scoped Real InnerProductSpace Gradient Interval

@[expose] public section
noncomputable section

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### Section 2: The Satellite Problem and Oblate-Earth Zonal Harmonics -/

/-- Degree-$n$ zonal harmonic term $\frac{\mu}{\|\mathbf{r}\|} J_n (R / \|\mathbf{r}\|)^n
P_n(r_2 / \|\mathbf{r}\|)$ of the oblate-Earth gravitational potential on $\mathbb{R}^3$. -/
def zonalHarmonicTerm (μ R : ℝ) (J : ℕ → ℝ) (n : ℕ) (r : Euc 3) : ℝ :=
  (μ / ‖r‖) * J n * (R / ‖r‖) ^ n * (Polynomial.legendre n).eval (r.ofLp 2 / ‖r‖)

lemma zonalHarmonicTerm_def (μ R : ℝ) (J : ℕ → ℝ) (n : ℕ) (r : Euc 3) :
    zonalHarmonicTerm μ R J n r =
      (μ / ‖r‖) * J n * (R / ‖r‖) ^ n * (Polynomial.legendre n).eval (r.ofLp 2 / ‖r‖) := rfl

/-- Oblate-Earth zonal harmonic gravitational potential
$U(\mathbf{r}) = \sum_{n=2}^\infty \frac{\mu}{\|\mathbf{r}\|} J_n (R / \|\mathbf{r}\|)^n
P_n(\sin \beta)$ on $\mathbb{R}^3$. -/
def oblateEarthPotential (μ R : ℝ) (J : ℕ → ℝ) (r : Euc 3) : ℝ :=
  ∑' n : ℕ, zonalHarmonicTerm μ R J (n + 2) r

lemma oblateEarthPotential_def (μ R : ℝ) (J : ℕ → ℝ) (r : Euc 3) :
    oblateEarthPotential μ R J r = ∑' n : ℕ, zonalHarmonicTerm μ R J (n + 2) r := rfl

/-- Closed-form quadrupole ($J_2$) zonal harmonic term for $\mathbf{r} \neq 0$:
$\frac{\mu J_2 R^2}{2 \|\mathbf{r}\|^3} (3 (r_2 / \|\mathbf{r}\|)^2 - 1)$. -/
theorem zonalHarmonicTerm_two (μ R : ℝ) (J : ℕ → ℝ) {r : Euc 3} (hr : r ≠ 0) :
    zonalHarmonicTerm μ R J 2 r =
      (μ * J 2 * R ^ 2 / (2 * ‖r‖ ^ 3)) * (3 * (r.ofLp 2 / ‖r‖) ^ 2 - 1) := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [zonalHarmonicTerm_def, Polynomial.legendre_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  field_simp [hnorm]

/-- Rotation by angle $\theta$ around the $z$-axis on `EuclideanSpace ℝ (Fin 3)`. -/
def rotZ (θ : ℝ) (r : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![Real.cos θ * r.ofLp 0 - Real.sin θ * r.ofLp 1,
    Real.sin θ * r.ofLp 0 + Real.cos θ * r.ofLp 1, r.ofLp 2]

lemma rotZ_def (θ : ℝ) (r : Euc 3) :
    rotZ θ r = WithLp.toLp 2 ![Real.cos θ * r.ofLp 0 - Real.sin θ * r.ofLp 1,
      Real.sin θ * r.ofLp 0 + Real.cos θ * r.ofLp 1, r.ofLp 2] := rfl

@[simp, grind =] lemma rotZ_ofLp_two (θ : ℝ) (r : Euc 3) : (rotZ θ r).ofLp 2 = r.ofLp 2 := rfl

private lemma norm_eq_of_norm_sq_eq {x y : Euc 3} (hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2) : ‖x‖ = ‖y‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =]
lemma norm_rotZ (θ : ℝ) (r : Euc 3) : ‖rotZ θ r‖ = ‖r‖ := by
  refine norm_eq_of_norm_sq_eq ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [rotZ_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  linear_combination (r.ofLp 0 ^ 2 + r.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Rotational symmetry of every zonal harmonic term around the $z$-axis. -/
@[simp, grind =]
theorem zonalHarmonicTerm_rotZ (μ R : ℝ) (J : ℕ → ℝ) (n : ℕ) (θ : ℝ) (r : Euc 3) :
    zonalHarmonicTerm μ R J n (rotZ θ r) = zonalHarmonicTerm μ R J n r := by
  simp only [zonalHarmonicTerm_def, norm_rotZ, rotZ_ofLp_two]

/-- Rotational symmetry of the full oblate-Earth zonal potential around the $z$-axis. -/
@[simp, grind =]
theorem oblateEarthPotential_rotZ (μ R : ℝ) (J : ℕ → ℝ) (θ : ℝ) (r : Euc 3) :
    oblateEarthPotential μ R J (rotZ θ r) = oblateEarthPotential μ R J r := by
  simp only [oblateEarthPotential_def, zonalHarmonicTerm_rotZ]

/-- Equatorial reflection $(x, y, z) \mapsto (x, y, -z)$ on `EuclideanSpace ℝ (Fin 3)`. -/
def reflectZ (r : Euc 3) : Euc 3 := WithLp.toLp 2 ![r.ofLp 0, r.ofLp 1, -r.ofLp 2]

lemma reflectZ_def (r : Euc 3) : reflectZ r = WithLp.toLp 2 ![r.ofLp 0, r.ofLp 1, -r.ofLp 2] := rfl

@[simp, grind =] lemma reflectZ_ofLp_two (r : Euc 3) : (reflectZ r).ofLp 2 = -r.ofLp 2 := rfl

@[simp, grind =]
lemma norm_reflectZ (r : Euc 3) : ‖reflectZ r‖ = ‖r‖ := by
  refine norm_eq_of_norm_sq_eq ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [reflectZ_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, neg_sq]

/-- Equatorial reflection parity of the $n$-th zonal harmonic term: symmetric for even $n$ and
antisymmetric for odd $n$, multiplying by $(-1)^n$. -/
theorem zonalHarmonicTerm_reflectZ (μ R : ℝ) (J : ℕ → ℝ) (n : ℕ) (r : Euc 3) :
    zonalHarmonicTerm μ R J n (reflectZ r) = (-1 : ℝ) ^ n * zonalHarmonicTerm μ R J n r := by
  rw [zonalHarmonicTerm_def, zonalHarmonicTerm_def, norm_reflectZ, reflectZ_ofLp_two, neg_div,
    Polynomial.legendre_eval_neg]; ring

/-- A trajectory $\mathbf{r} : \mathbb{R} \to \mathbb{R}^3$ solves the satellite equation of motion
$\ddot{\mathbf{r}} = -\frac{\mu \mathbf{r}}{\|\mathbf{r}\|^3} - \nabla U(\mathbf{r}) +
\mathbf{F}(\mathbf{r})$ if it avoids the origin and is twice differentiable with the prescribed
acceleration. -/
def IsSatelliteTrajectory (μ : ℝ) (U : Euc 3 → ℝ) (F : Euc 3 → Euc 3) (r : ℝ → Euc 3) : Prop :=
  ∀ t : ℝ, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧
    HasDerivAt (deriv r) (-(μ / ‖r t‖ ^ 3) • r t - gradient U (r t) + F (r t)) t

lemma isSatelliteTrajectory_def (μ : ℝ) (U : Euc 3 → ℝ) (F : Euc 3 → Euc 3) (r : ℝ → Euc 3) :
    IsSatelliteTrajectory μ U F r = (∀ t : ℝ, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧
      HasDerivAt (deriv r) (-(μ / ‖r t‖ ^ 3) • r t - gradient U (r t) + F (r t)) t) := rfl

@[simp, grind =]
lemma isSatelliteTrajectory_iff {μ : ℝ} {U : Euc 3 → ℝ} {F : Euc 3 → Euc 3} {r : ℝ → Euc 3} :
    IsSatelliteTrajectory μ U F r ↔ ∀ t : ℝ, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧
      HasDerivAt (deriv r) (-(μ / ‖r t‖ ^ 3) • r t - gradient U (r t) + F (r t)) t := Iff.rfl

/-- Intended-domain non-vacuity witness for `IsSatelliteTrajectory`: the unit circular equatorial
Keplerian orbit $\mathbf{r}(t) = (\cos t, \sin t, 0)$ satisfies $\|\mathbf{r}(t)\| = 1$ and solves
the unperturbed satellite equation of motion with $\mu = 1$, $U \equiv 0$, and
$\mathbf{F} \equiv 0$. -/
theorem circularKeplerOrbit_isSatelliteTrajectory :
    let r : ℝ → Euc 3 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]
    (∀ t : ℝ, ‖r t‖ = 1) ∧ IsSatelliteTrajectory 1 (fun _ ↦ 0) (fun _ ↦ 0) r := by
  intro r
  set e₀ : Euc 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e₁ : Euc 3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hr_eq : ∀ t : ℝ, r t = Real.cos t • e₀ + Real.sin t • e₁ := fun t ↦ by
    ext i; fin_cases i <;> simp [r, e₀, e₁]
  have hnorm : ∀ t : ℝ, ‖r t‖ = 1 := fun t ↦ by
    have hsq : ‖r t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
        sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg (r t)]
  have hd1 : ∀ t : ℝ, HasDerivAt r ((-Real.sin t) • e₀ + Real.cos t • e₁) t := fun t ↦ by
    rw [show r = fun s ↦ Real.cos s • e₀ + Real.sin s • e₁ from funext hr_eq]
    exact ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
  have hderiv : deriv r = fun t ↦ (-Real.sin t) • e₀ + Real.cos t • e₁ :=
    funext fun t ↦ (hd1 t).deriv
  refine ⟨hnorm, fun t ↦ ⟨?_, (hd1 t).differentiableAt, ?_⟩⟩
  · intro h0; have := hnorm t; rw [h0, norm_zero] at this; norm_num at this
  · rw [hderiv]
    have hd2 : HasDerivAt (fun s : ℝ ↦ (-Real.sin s) • e₀ + Real.cos s • e₁)
        ((-Real.cos t) • e₀ + (-Real.sin t) • e₁) t :=
      (((Real.hasDerivAt_sin t).neg).smul_const e₀).add ((Real.hasDerivAt_cos t).smul_const e₁)
    refine hd2.congr_deriv ?_
    have hgrad : gradient (fun _ : Euc 3 ↦ (0 : ℝ)) (r t) = 0 := gradient_const (r t) (0 : ℝ)
    rw [hnorm t, hgrad, hr_eq t]
    simp only [one_pow, div_one, sub_zero, add_zero, neg_smul, one_smul, smul_add]

/-! ### Section 3: Secular and Periodic Decomposition on the $N$-Torus -/

section SecularPeriodic

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Secular part $f_{\mathrm{sec}}(p) = \frac{1}{(2\pi)^N} \int_{[0, 2\pi]^N} f(p, q)\,dq$ of
$f(p, q)$ on $\mathbb{R}^N \times \mathbb{R}^N$, defined via `Dynamics.torusMeanV`. -/
def secularPart (f : Euc N → Euc N → E) (p : Euc N) : E := Dynamics.torusMeanV (f p)

lemma secularPart_def (f : Euc N → Euc N → E) (p : Euc N) :
    secularPart f p = Dynamics.torusMeanV (f p) := rfl

/-- Periodic part $f_{\mathrm{per}}(p, q) = f(p, q) - f_{\mathrm{sec}}(p)$ of $f(p, q)$ on
$\mathbb{R}^N \times \mathbb{R}^N$. -/
def periodicPart (f : Euc N → Euc N → E) (p q : Euc N) : E := f p q - secularPart f p

lemma periodicPart_def (f : Euc N → Euc N → E) (p q : Euc N) :
    periodicPart f p q = f p q - secularPart f p := rfl

/-- Pointwise decomposition $f(p, q) = f_{\mathrm{sec}}(p) + f_{\mathrm{per}}(p, q)$. -/
theorem secularPart_add_periodicPart (f : Euc N → Euc N → E) (p q : Euc N) :
    secularPart f p + periodicPart f p q = f p q := add_sub_cancel _ _

/-- Periodicity of `periodicPart f p` whenever `f p` is $2\pi\mathbb{Z}^N$-periodic. -/
theorem isTwoPiPeriodic_periodicPart {f : Euc N → Euc N → E} {p : Euc N}
    (hper : Dynamics.IsTwoPiPeriodic (f p)) :
    Dynamics.IsTwoPiPeriodic (periodicPart f p) := hper.sub (Dynamics.isTwoPiPeriodic_const _)

/-- Continuity of `periodicPart f p` whenever `f p` is continuous. -/
theorem continuous_periodicPart {f : Euc N → Euc N → E} {p : Euc N} (hcont : Continuous (f p)) :
    Continuous (periodicPart f p) := hcont.sub continuous_const

/-- Additivity of `secularPart` for continuous $2\pi\mathbb{Z}^N$-periodic observables. -/
theorem secularPart_add {f g : Euc N → Euc N → E} {p : Euc N}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p))
    (hgc : Continuous (g p)) (hgp : Dynamics.IsTwoPiPeriodic (g p)) :
    secularPart (f + g) p = secularPart f p + secularPart g p :=
  Dynamics.torusMeanV_add hfc hfp hgc hgp

/-- Real scalar homogeneity of `secularPart`. -/
@[simp, grind =]
theorem secularPart_smul (c : ℝ) (f : Euc N → Euc N → E) (p : Euc N) :
    secularPart (c • f) p = c • secularPart f p := Dynamics.torusMeanV_smul c (f p)

/-- Additivity of `periodicPart` for continuous $2\pi\mathbb{Z}^N$-periodic observables. -/
theorem periodicPart_add {f g : Euc N → Euc N → E} {p : Euc N}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p))
    (hgc : Continuous (g p)) (hgp : Dynamics.IsTwoPiPeriodic (g p)) (q : Euc N) :
    periodicPart (f + g) p q = periodicPart f p q + periodicPart g p q := by
  rw [periodicPart_def, periodicPart_def, periodicPart_def, Pi.add_apply, Pi.add_apply,
    secularPart_add hfc hfp hgc hgp, add_sub_add_comm]

/-- Real scalar homogeneity of `periodicPart`. -/
@[simp, grind =]
theorem periodicPart_smul (c : ℝ) (f : Euc N → Euc N → E) (p q : Euc N) :
    periodicPart (c • f) p q = c • periodicPart f p q := by
  rw [periodicPart_def, periodicPart_def, Pi.smul_apply, Pi.smul_apply, secularPart_smul, smul_sub]

/-- Idempotence of the secular projection: $[f_{\mathrm{sec}}]_{\mathrm{sec}} =
f_{\mathrm{sec}}$. -/
@[simp]
theorem secularPart_secularPart [CompleteSpace E] (f : Euc N → Euc N → E) (p : Euc N) :
    secularPart (fun p' _ ↦ secularPart f p') p = secularPart f p :=
  Dynamics.torusMeanV_const (secularPart f p)

/-- Orthogonality $[f_{\mathrm{sec}}]_{\mathrm{per}} = 0$. -/
@[simp]
theorem periodicPart_secularPart [CompleteSpace E] (f : Euc N → Euc N → E) (p q : Euc N) :
    periodicPart (fun p' _ ↦ secularPart f p') p q = 0 := by
  rw [periodicPart_def, secularPart_secularPart, sub_self]

/-- Orthogonality $[f_{\mathrm{per}}]_{\mathrm{sec}} = 0$ for continuous
$2\pi\mathbb{Z}^N$-periodic `f p`. -/
theorem secularPart_periodicPart [CompleteSpace E] {f : Euc N → Euc N → E} {p : Euc N}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p)) :
    secularPart (periodicPart f) p = 0 := by
  have heq : periodicPart f p = f p - fun _ ↦ secularPart f p := rfl
  rw [secularPart_def, heq,
    Dynamics.torusMeanV_sub hfc hfp continuous_const (Dynamics.isTwoPiPeriodic_const _),
    Dynamics.torusMeanV_const, secularPart_def, sub_self]

/-- Idempotence $[f_{\mathrm{per}}]_{\mathrm{per}} = f_{\mathrm{per}}$ for continuous
$2\pi\mathbb{Z}^N$-periodic `f p`. -/
theorem periodicPart_periodicPart [CompleteSpace E] {f : Euc N → Euc N → E} {p : Euc N}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p)) (q : Euc N) :
    periodicPart (periodicPart f) p q = periodicPart f p q := by
  rw [periodicPart_def, secularPart_periodicPart hfc hfp, sub_zero]

/-- Characterization of the secular subspace: $f(p, q) = f_{\mathrm{sec}}(p)$ for all $q$ if and
only if $f(p, q)$ does not depend on $q$. -/
theorem eq_secularPart_iff_indep [CompleteSpace E] {f : Euc N → Euc N → E} {p : Euc N} :
    (∀ q, f p q = secularPart f p) ↔ ∀ q₁ q₂, f p q₁ = f p q₂ := by
  refine ⟨fun h q₁ q₂ ↦ by rw [h q₁, h q₂], fun hindep q ↦ ?_⟩
  have hfun : f p = fun _ ↦ f p q := funext fun q' ↦ hindep q' q
  rw [secularPart_def, hfun, Dynamics.torusMeanV_const]

private lemma torusMeanV_eq_integral_toUnitTorusReal [CompleteSpace E] {d : ℕ}
    {g : Euc d → E} (hgc : Continuous g) (hgp : Dynamics.IsTwoPiPeriodic g) :
    Dynamics.torusMeanV g = ∫ z : UnitAddTorus (Fin d), Dynamics.toUnitTorusReal g z := by
  have hint_torus := Dynamics.integrable_toUnitTorusReal hgc hgp
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro L
  have hcomm := Dynamics.torusMeanV_comp_clm L hgc hgp
  have hreal := Dynamics.ofReal_torusMeanV (L.continuous.comp hgc) (hgp.comp_left L)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hreal
  have hfun : (fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-0) z • Dynamics.toUnitTorus (L ∘ g) z) =
      Complex.ofRealCLM ∘ (fun z ↦ L (Dynamics.toUnitTorusReal g z)) := by
    ext z; obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [Function.comp_apply, neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      one_smul, Dynamics.toUnitTorus_coe (hgp.comp_left L), Dynamics.toUnitTorusReal_coe hgp]; rfl
  rw [hfun] at hreal
  have hof := Complex.ofRealCLM.integral_comp_comm (L.integrable_comp hint_torus)
  change ∫ z, (Complex.ofRealCLM ∘ fun z ↦ L (Dynamics.toUnitTorusReal g z)) z = _ at hof
  rw [hof] at hreal
  have heqL : Dynamics.torusMeanV (L ∘ g) = ∫ z, L (Dynamics.toUnitTorusReal g z) :=
    Complex.ofReal_injective hreal
  rw [← hcomm, heqL, L.integral_comp_comm hint_torus]

private lemma unitAddTorus_volume_eq_pi (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))) =
    Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  simp [AddCircle.volume_eq_smul_haarAddCircle]

/-- Explicit $1$-torus (`Fin 1`) interval-integral formula for `Dynamics.torusMeanV`. -/
theorem torusMeanV_fin_one_eq_intervalIntegral [CompleteSpace E]
    {g : Euc 1 → E} (hgc : Continuous g) (hgp : Dynamics.IsTwoPiPeriodic g) :
    Dynamics.torusMeanV g =
      (2 * Real.pi)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![q]) := by
  rw [torusMeanV_eq_integral_toUnitTorusReal hgc hgp, unitAddTorus_volume_eq_pi 1]
  have hstep := (measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)).symm
    |>.integral_comp (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.measurableEmbedding
    (Dynamics.toUnitTorusReal g)
  refine hstep.symm.trans ?_; rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have hcongr : ∫ a in (0 : ℝ)..1, Dynamics.toUnitTorusReal g
      ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm (a : UnitAddCircle)) =
      ∫ a in (0 : ℝ)..1, g (WithLp.toLp 2 ![2 * Real.pi * a]) :=
    intervalIntegral.integral_congr fun a _ ↦ by
      change Dynamics.toUnitTorusReal g (fun _ ↦ (a : UnitAddCircle)) = _
      rw [Dynamics.toUnitTorusReal_coe hgp]
      congr 1; ext i; fin_cases i; simp [Dynamics.scaleTorusEquiv_ofLp]
  rw [hcongr]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun q : ℝ ↦ g (WithLp.toLp 2 ![q])) (2 * Real.pi) (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  rw [← hsub, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- Explicit $1$-torus (`Fin 1`) interval-integral formula for `secularPart`. -/
theorem secularPart_fin_one_eq_intervalIntegral [CompleteSpace E]
    {f : Euc 1 → Euc 1 → E} {p : Euc 1}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p)) :
    secularPart f p =
      (2 * Real.pi)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi), f p (WithLp.toLp 2 ![q]) :=
  torusMeanV_fin_one_eq_intervalIntegral hfc hfp

/-- Explicit $2$-torus (`Fin 2`) iterated interval-integral formula for `Dynamics.torusMeanV`. -/
theorem torusMeanV_fin_two_eq_intervalIntegral [CompleteSpace E]
    {g : Euc 2 → E} (hgc : Continuous g) (hgp : Dynamics.IsTwoPiPeriodic g) :
    Dynamics.torusMeanV g = (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ •
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi), ∫ q₂ in (0 : ℝ)..(2 * Real.pi),
        g (WithLp.toLp 2 ![q₁, q₂]) := by
  have hint_torus := Dynamics.integrable_toUnitTorusReal hgc hgp
  rw [torusMeanV_eq_integral_toUnitTorusReal hgc hgp, unitAddTorus_volume_eq_pi 2]
  have hmp := measurePreserving_finTwoArrow (volume : Measure UnitAddCircle)
  have hstep := hmp.symm.integral_comp
    (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm.measurableEmbedding
    (Dynamics.toUnitTorusReal g)
  refine hstep.symm.trans ?_
  have hprod_int : Integrable (fun x : UnitAddCircle × UnitAddCircle ↦
      Dynamics.toUnitTorusReal g ((MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm x))
      ((volume : Measure UnitAddCircle).prod volume) := by
    change Integrable
      (Dynamics.toUnitTorusReal g ∘ (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm) _
    rw [hmp.symm.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm.measurableEmbedding]
    simpa [unitAddTorus_volume_eq_pi 2] using hint_torus
  rw [integral_prod _ hprod_int]
  have hout : (∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
      Dynamics.toUnitTorusReal g ((MeasurableEquiv.finTwoArrow (α := UnitAddCircle)).symm (x, y))) =
      ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1,
        g (WithLp.toLp 2 ![2 * Real.pi * u₁, 2 * Real.pi * u₂]) := by
    rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    refine intervalIntegral.integral_congr fun u₁ _ ↦ ?_
    rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    refine intervalIntegral.integral_congr fun u₂ _ ↦ ?_
    change Dynamics.toUnitTorusReal g ![(u₁ : UnitAddCircle), (u₂ : UnitAddCircle)] = _
    have hvec : (![(u₁ : UnitAddCircle), (u₂ : UnitAddCircle)] : Fin 2 → UnitAddCircle) =
        fun i ↦ ((![u₁, u₂] i : ℝ) : UnitAddCircle) := by ext i; fin_cases i <;> rfl
    rw [hvec, Dynamics.toUnitTorusReal_coe hgp]
    congr 1; ext i; fin_cases i <;> simp [Dynamics.scaleTorusEquiv_ofLp]
  rw [hout]
  have hscale : ∀ (F : ℝ → E), (∫ u in (0 : ℝ)..1, F (2 * Real.pi * u)) =
      (2 * Real.pi)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi), F q := fun F ↦ by
    have hsub := intervalIntegral.smul_integral_comp_mul_left
      (f := F) (2 * Real.pi) (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hsub
    rw [← hsub, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  simp_rw [fun u₁ ↦ hscale (fun q₂ ↦ g (WithLp.toLp 2 ![2 * Real.pi * u₁, q₂])),
    intervalIntegral.integral_smul]
  rw [hscale (fun q₁ ↦ ∫ q₂ in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![q₁, q₂])), smul_comm]

/-- Explicit $2$-torus (`Fin 2`) iterated interval-integral formula for `secularPart`. -/
theorem secularPart_fin_two_eq_intervalIntegral [CompleteSpace E]
    {f : Euc 2 → Euc 2 → E} {p : Euc 2}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p)) :
    secularPart f p = (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ •
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi), ∫ q₂ in (0 : ℝ)..(2 * Real.pi),
        f p (WithLp.toLp 2 ![q₁, q₂]) :=
  torusMeanV_fin_two_eq_intervalIntegral hfc hfp

/-- Explicit $3$-torus (`Fin 3`) iterated interval-integral formula for `Dynamics.torusMeanV`. -/
theorem torusMeanV_fin_three_eq_intervalIntegral [CompleteSpace E]
    {g : Euc 3 → E} (hgc : Continuous g) (hgp : Dynamics.IsTwoPiPeriodic g) :
    Dynamics.torusMeanV g = (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ •
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi), ∫ q₂ in (0 : ℝ)..(2 * Real.pi),
        ∫ q₃ in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![q₁, q₂, q₃]) := by
  have hint_torus := Dynamics.integrable_toUnitTorusReal hgc hgp
  rw [torusMeanV_eq_integral_toUnitTorusReal hgc hgp, unitAddTorus_volume_eq_pi 3]
  let e1 : (Fin 3 → UnitAddCircle) ≃ᵐ UnitAddCircle × (Fin 2 → UnitAddCircle) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ UnitAddCircle) (0 : Fin 3)
  let e2 : UnitAddCircle × (Fin 2 → UnitAddCircle) ≃ᵐ
      UnitAddCircle × (UnitAddCircle × UnitAddCircle) :=
    (MeasurableEquiv.refl UnitAddCircle).prodCongr
      (MeasurableEquiv.finTwoArrow (α := UnitAddCircle))
  let e : (Fin 3 → UnitAddCircle) ≃ᵐ UnitAddCircle × (UnitAddCircle × UnitAddCircle) := e1.trans e2
  have hmp1 : MeasurePreserving e1 (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure UnitAddCircle)))
      ((volume : Measure UnitAddCircle).prod
        (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle)))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure UnitAddCircle)) (0 : Fin 3)
  have hmp2 : MeasurePreserving e2
      ((volume : Measure UnitAddCircle).prod
        (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle))))
      ((volume : Measure UnitAddCircle).prod
        ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :=
    (MeasurePreserving.id (volume : Measure UnitAddCircle)).prod
      (measurePreserving_finTwoArrow (volume : Measure UnitAddCircle))
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin 3 ↦ (volume : Measure UnitAddCircle)))
      ((volume : Measure UnitAddCircle).prod
        ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) :=
    hmp2.comp hmp1
  have hstep := hmp.symm.integral_comp e.symm.measurableEmbedding (Dynamics.toUnitTorusReal g)
  refine hstep.symm.trans ?_
  have hprod_int : Integrable (fun x : UnitAddCircle × (UnitAddCircle × UnitAddCircle) ↦
      Dynamics.toUnitTorusReal g (e.symm x))
      ((volume : Measure UnitAddCircle).prod
        ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))) := by
    change Integrable (Dynamics.toUnitTorusReal g ∘ e.symm) _
    rw [hmp.symm.integrable_comp_emb e.symm.measurableEmbedding]
    simpa [unitAddTorus_volume_eq_pi 3] using hint_torus
  rw [integral_prod _ hprod_int]
  have hcont_torus : Continuous (Dynamics.toUnitTorusReal g) :=
    Dynamics.continuous_toUnitTorusReal hgc hgp
  have he_symm : ∀ x : UnitAddCircle × (UnitAddCircle × UnitAddCircle),
      e.symm x = ![x.1, x.2.1, x.2.2] := fun x ↦ by ext i; fin_cases i <;> rfl
  have hcont_symm : Continuous (fun x : UnitAddCircle × (UnitAddCircle × UnitAddCircle) ↦
      e.symm x) := by
    refine continuous_pi fun i ↦ ?_
    simp_rw [he_symm]
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hout : (∫ x : UnitAddCircle, ∫ yz : UnitAddCircle × UnitAddCircle,
      Dynamics.toUnitTorusReal g (e.symm (x, yz)) ∂((volume : Measure UnitAddCircle).prod volume)) =
      ∫ u₁ in (0 : ℝ)..1, ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1,
        g (WithLp.toLp 2 ![2 * Real.pi * u₁, 2 * Real.pi * u₂, 2 * Real.pi * u₃]) := by
    rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    refine intervalIntegral.integral_congr fun u₁ _ ↦ ?_
    have hint2 : Integrable (fun yz : UnitAddCircle × UnitAddCircle ↦
        Dynamics.toUnitTorusReal g (e.symm ((u₁ : UnitAddCircle), yz)))
        ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) :=
      (hcont_torus.comp (hcont_symm.comp (continuous_const.prodMk continuous_id)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hint2, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    refine intervalIntegral.integral_congr fun u₂ _ ↦ ?_
    rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    refine intervalIntegral.integral_congr fun u₃ _ ↦ ?_
    have hvec : e.symm ((u₁ : UnitAddCircle), ((u₂ : UnitAddCircle), (u₃ : UnitAddCircle))) =
        fun i : Fin 3 ↦ ((![u₁, u₂, u₃] i : ℝ) : UnitAddCircle) := by
      ext i; fin_cases i <;> rfl
    rw [hvec, Dynamics.toUnitTorusReal_coe hgp]
    congr 1; ext i; fin_cases i <;> simp [Dynamics.scaleTorusEquiv_ofLp]
  rw [hout]
  have hscale : ∀ (F : ℝ → E), (∫ u in (0 : ℝ)..1, F (2 * Real.pi * u)) =
      (2 * Real.pi)⁻¹ • ∫ q in (0 : ℝ)..(2 * Real.pi), F q := fun F ↦ by
    have hsub := intervalIntegral.smul_integral_comp_mul_left
      (f := F) (2 * Real.pi) (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hsub
    rw [← hsub, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  simp_rw [fun u₁ u₂ ↦ hscale (fun q₃ ↦
      g (WithLp.toLp 2 ![2 * Real.pi * u₁, 2 * Real.pi * u₂, q₃])),
    intervalIntegral.integral_smul]
  simp_rw [fun u₁ ↦ hscale (fun q₂ ↦
      ∫ q₃ in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![2 * Real.pi * u₁, q₂, q₃])),
    intervalIntegral.integral_smul]
  rw [hscale (fun q₁ ↦ ∫ q₂ in (0 : ℝ)..(2 * Real.pi), ∫ q₃ in (0 : ℝ)..(2 * Real.pi),
    g (WithLp.toLp 2 ![q₁, q₂, q₃]))]

/-- Explicit $3$-torus (`Fin 3`) iterated interval-integral formula for `secularPart`. -/
theorem secularPart_fin_three_eq_intervalIntegral [CompleteSpace E]
    {f : Euc 3 → Euc 3 → E} {p : Euc 3}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p)) :
    secularPart f p = (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ •
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi), ∫ q₂ in (0 : ℝ)..(2 * Real.pi),
        ∫ q₃ in (0 : ℝ)..(2 * Real.pi), f p (WithLp.toLp 2 ![q₁, q₂, q₃]) :=
  torusMeanV_fin_three_eq_intervalIntegral hfc hfp

/-- Reduction of the $3$-torus average `Dynamics.torusMeanV` to a $2$-torus double average when
the observable is independent of the third angle coordinate (such as the longitude of the
ascending node $h$ in the zonal satellite problem). -/
theorem torusMeanV_fin_three_indep_third [CompleteSpace E]
    {g : Euc 3 → E} (hgc : Continuous g) (hgp : Dynamics.IsTwoPiPeriodic g)
    (hindep : ∀ x y z₁ z₂ : ℝ, g (WithLp.toLp 2 ![x, y, z₁]) = g (WithLp.toLp 2 ![x, y, z₂])) :
    Dynamics.torusMeanV g = (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ •
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi), ∫ q₂ in (0 : ℝ)..(2 * Real.pi),
        g (WithLp.toLp 2 ![q₁, q₂, 0]) := by
  rw [torusMeanV_fin_three_eq_intervalIntegral hgc hgp]
  have hinner : ∀ q₁ q₂ : ℝ, ∫ q₃ in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![q₁, q₂, q₃]) =
      (2 * Real.pi) • g (WithLp.toLp 2 ![q₁, q₂, 0]) := fun q₁ q₂ ↦ by
    have hcongr : ∫ q₃ in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![q₁, q₂, q₃]) =
        ∫ _q₃ in (0 : ℝ)..(2 * Real.pi), g (WithLp.toLp 2 ![q₁, q₂, 0]) :=
      intervalIntegral.integral_congr fun q₃ _ ↦ hindep q₁ q₂ q₃ 0
    rw [hcongr, intervalIntegral.integral_const, sub_zero]
  simp_rw [hinner, intervalIntegral.integral_smul, smul_smul]
  rw [inv_mul_cancel₀ Real.two_pi_pos.ne', mul_one]

/-- Reduction of the $3$-torus `secularPart` to a $2$-torus double average when $f(p, q)$ does
not depend on the third angle coordinate. -/
theorem secularPart_fin_three_indep_third [CompleteSpace E]
    {f : Euc 3 → Euc 3 → E} {p : Euc 3}
    (hfc : Continuous (f p)) (hfp : Dynamics.IsTwoPiPeriodic (f p))
    (hindep : ∀ x y z₁ z₂ : ℝ,
      f p (WithLp.toLp 2 ![x, y, z₁]) = f p (WithLp.toLp 2 ![x, y, z₂])) :
    secularPart f p = (2 * Real.pi)⁻¹ • (2 * Real.pi)⁻¹ •
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi), ∫ q₂ in (0 : ℝ)..(2 * Real.pi),
        f p (WithLp.toLp 2 ![q₁, q₂, 0]) :=
  torusMeanV_fin_three_indep_third hfc hfp hindep

end SecularPeriodic

end

end

end Papers.arxiv_2212_14243
