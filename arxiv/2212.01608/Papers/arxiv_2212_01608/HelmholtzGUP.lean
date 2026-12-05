module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Sauvik Sen,
   "Refractive index profiles for a $\mathcal{PT}$-symmetric optical structure",
   arXiv:2212.01608 (v1), https://arxiv.org/abs/2212.01608, DOI:
   https://doi.org/10.1142/S0217732324500822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_01608.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 1: Scalar Helmholtz Factorization, Non-Paraxial Envelope, and GUP Correspondence

Formalization of Section 1 (`Main.tex:103-170`) of Bagchi, Ghosh, and Sen (`arXiv:2212.01608v1`):

* Factorization of the two-dimensional scalar Helmholtz equation on transverse plane-wave modes
  $e^{i k_x x} w(z)$.
* Longitudinal envelope substitution $\mathcal{E}(x, z) = e^{i k z} \phi(x, z)$ under $z = c t$
  yielding the nonlocal non-paraxial evolution equation.
* Second-order binomial expansion $(1 + u)^{1/2} = 1 + \frac{1}{2} u - \frac{1}{8} u^2 + O(u^3)$
  with exact derivatives at $u = 0$ and quantitative cubic remainder bound.
* Equivalence of the fourth-order truncated non-paraxial PDE and its quantum
  momentum operator representation with $\hat{p} = -i\hbar\partial_x$.
* Exact operator matching between and the fourth-order GUP-modified Schrödinger
  equation, deriving $k = \frac{mc}{\hbar}$, $mc = \frac{\hbar}{\bar{\lambda}}$,
  $\tau = \frac{3}{8 m^2 c^2} = \frac{3}{8}(\frac{\bar{\lambda}}{\hbar})^2$, and the dimensionless
  Planck-scale parameter $\tau_0 = \frac{3}{8}\frac{m_P^2}{m^2}$, together with the
  electron-mass order-of-magnitude bound
  $10^{44} < \tau_0 < 10^{45}$ (`Main.tex:165`).
* Parity $\mathcal{P}$ and time-reversal $\mathcal{T}$ action on $(i, x, \hat{p})$ and equivalence
  with optical $\mathcal{PT}$-symmetry (`Main.tex:168, 255`).

## Main declarations

* `Papers.arxiv_2212_01608.oneWayHelmholtzConjModeOp_comp_oneWayHelmholtzModeOp`
* `Papers.arxiv_2212_01608.scalarHelmholtz2D_of_oneWayHelmholtzMode`
* `Papers.arxiv_2212_01608.oneWayHelmholtzMode_envelope_eq_zero_iff`
* `Papers.arxiv_2212_01608.abs_sqrt_one_add_sub_binomialSqrtQuadPoly_le`
* `Papers.arxiv_2212_01608.nonparaxialEnvelope_iff_momentumForm`
* `Papers.arxiv_2212_01608.nonparaxialMomentumRhs_eq_gupSchrodingerRhs_iff`
* `Papers.arxiv_2212_01608.dimensionlessGupTau0_eq_three_eighths_planck_ratio`
* `Papers.arxiv_2212_01608.parityOp_momentumOp1D`,
  `Papers.arxiv_2212_01608.timeReversalOp_momentumOp1D`

## Source correspondence

* , ,  (`Main.tex:107-120`)
* , , ,  (`Main.tex:122-141`)
* , ,  (`Main.tex:145-165`)
* Parity and time-reversal transformations (`Main.tex:168`)

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2212_01608

/-! ### Wave Number, Helmholtz Factorization, and Envelope Substitution -/

/-- The transverse wave number $k = \frac{2\pi}{\lambda}$ equals the reciprocal $1 / \bar{\lambda}$
of the reduced wavelength $\bar{\lambda} = \frac{\lambda}{2\pi}$. -/
theorem waveNumber_eq_one_div_reducedWavelength (lam : ℝ) :
    2 * Real.pi / lam = 1 / reducedWavelength lam := by
  simp [reducedWavelength_apply]

private lemma hasDerivAt_exp_I_mul_real (α x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)))
      (Complex.I * (α : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ))) x := by
  have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
    have hfun : (fun t : ℝ ↦ (t : ℂ)) = ⇑Complex.ofRealCLM := by
      ext t; simp
    rw [hfun]
    simpa using (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt x (hasDerivAt_id x)
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (α : ℂ) * (t : ℂ))
      (Complex.I * (α : ℂ)) x := by
    simpa [mul_one] using hofR.const_mul (Complex.I * (α : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

private lemma deriv_exp_I_mul_real (α x : ℝ) :
    deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) x =
      Complex.I * (α : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) :=
  (hasDerivAt_exp_I_mul_real α x).deriv

/-- On a transverse Fourier mode $\mathcal{E}(x, z) = e^{i k_x x} w(z)$, the two-dimensional scalar
Helmholtz operator reduces to $e^{i k_x x} (w''(z) + (k^2 - k_x^2) w(z))$. -/
theorem scalarHelmholtz2DOp_transverseMode (k kx : ℝ) (w : ℝ → ℂ) (x z : ℝ) :
    scalarHelmholtz2DOp k
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (p.1 : ℂ)) * w p.2) (x, z) =
      Complex.exp (Complex.I * (kx : ℂ) * (x : ℂ)) *
        (deriv (deriv w) z + ((k : ℂ) ^ 2 - (kx : ℂ) ^ 2) * w z) := by
  have hpx : ∀ p : ℝ × ℝ,
      partialX (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2) p =
        Complex.I * (kx : ℂ) *
          (Complex.exp (Complex.I * (kx : ℂ) * (p.1 : ℂ)) * w p.2) := by
    intro p
    simp only [partialX_apply]
    have hd := (hasDerivAt_exp_I_mul_real kx p.1).mul_const (w p.2)
    rw [hd.deriv]
    ring
  have hpx2 :
      partialX (partialX
        (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2)) (x, z) =
        -((kx : ℂ) ^ 2) * (Complex.exp (Complex.I * (kx : ℂ) * (x : ℂ)) * w z) := by
    have hfun :
        partialX (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2) =
          fun p ↦ Complex.I * (kx : ℂ) *
            (Complex.exp (Complex.I * (kx : ℂ) * (p.1 : ℂ)) * w p.2) :=
      funext hpx
    rw [hfun]
    simp only [partialX_apply]
    have hd := ((hasDerivAt_exp_I_mul_real kx x).mul_const (w z)).const_mul (Complex.I * (kx : ℂ))
    rw [hd.deriv]
    linear_combination
      ((kx : ℂ) ^ 2 * (Complex.exp (Complex.I * (kx : ℂ) * (x : ℂ)) * w z)) * Complex.I_sq
  have hpz : ∀ p : ℝ × ℝ,
      partialZ (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2) p =
        Complex.exp (Complex.I * (kx : ℂ) * (p.1 : ℂ)) * deriv w p.2 := by
    intro p
    simp [partialZ_apply, deriv_const_mul_field]
  have hpz2 :
      partialZ (partialZ
        (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2)) (x, z) =
        Complex.exp (Complex.I * (kx : ℂ) * (x : ℂ)) * deriv (deriv w) z := by
    have hfun :
        partialZ (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2) =
          fun p ↦ Complex.exp (Complex.I * (kx : ℂ) * (p.1 : ℂ)) * deriv w p.2 :=
      funext hpz
    rw [hfun]
    simp [partialZ_apply, deriv_const_mul_field]
  simp only [scalarHelmholtz2DOp_apply, hpz2, hpx2]
  ring

/-- Operator factorization `(i ∂_z - √(k^2 - k_x^2)) (i ∂_z + √(k^2 - k_x^2)) w = -(w'' + (k^2 -
k_x^2) w)` for propagating transverse modes (`|k_x| ≤ |k|`). -/
theorem oneWayHelmholtzConjModeOp_comp_oneWayHelmholtzModeOp {k kx : ℝ} {w : ℝ → ℂ}
    (hk : |kx| ≤ |k|) (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w)) (z : ℝ) :
    oneWayHelmholtzConjModeOp k kx (oneWayHelmholtzModeOp k kx w) z =
      -(deriv (deriv w) z + ((k : ℂ) ^ 2 - (kx : ℂ) ^ 2) * w z) := by
  have hd1 : HasDerivAt (fun t ↦ Complex.I * deriv w t) (Complex.I * deriv (deriv w) z) z :=
    (hw'.differentiableAt.hasDerivAt).const_mul Complex.I
  have hd2 : HasDerivAt (fun t ↦ (transverseHelmholtzSymbol k kx : ℂ) * w t)
      ((transverseHelmholtzSymbol k kx : ℂ) * deriv w z) z :=
    (hw.differentiableAt.hasDerivAt).const_mul (transverseHelmholtzSymbol k kx : ℂ)
  have hd_sum : deriv (oneWayHelmholtzModeOp k kx w) z =
      Complex.I * deriv (deriv w) z + (transverseHelmholtzSymbol k kx : ℂ) * deriv w z := by
    have hfun : oneWayHelmholtzModeOp k kx w =
        fun t ↦ Complex.I * deriv w t + (transverseHelmholtzSymbol k kx : ℂ) * w t := by
      ext t
      exact oneWayHelmholtzModeOp_apply k kx w t
    rw [hfun]
    exact (hd1.add hd2).deriv
  have hnonneg : 0 ≤ k ^ 2 - kx ^ 2 := by
    have hsq : kx ^ 2 ≤ k ^ 2 := by
      nlinarith [abs_nonneg kx, abs_nonneg k, sq_abs kx, sq_abs k]
    linarith
  have hsym_sq : ((transverseHelmholtzSymbol k kx : ℂ)) ^ 2 = (k : ℂ) ^ 2 - (kx : ℂ) ^ 2 := by
    norm_cast
    simp [transverseHelmholtzSymbol_apply, Real.sq_sqrt hnonneg]
  simp only [oneWayHelmholtzConjModeOp_apply, hd_sum]
  simp only [oneWayHelmholtzModeOp_apply]
  linear_combination (deriv (deriv w) z) * Complex.I_sq - w z * hsym_sq

/-- Any solution $w$ of the factorized one-way Helmholtz equation
$(i\partial_z + \sqrt{k^2 - k_x^2}) w = 0$ with $|k_x| \le |k|$ produces an exact solution
$\mathcal{E}(x, z) = e^{i k_x x} w(z)$ of the two-dimensional scalar Helmholtz equation. -/
theorem scalarHelmholtz2D_of_oneWayHelmholtzMode {k kx : ℝ} {w : ℝ → ℂ}
    (hk : |kx| ≤ |k|) (hw : Differentiable ℝ w)
    (hmode : ∀ z : ℝ, oneWayHelmholtzModeOp k kx w z = 0) (p : ℝ × ℝ) :
    scalarHelmholtz2DOp k
      (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (kx : ℂ) * (q.1 : ℂ)) * w q.2) p = 0 := by
  have hw_deriv_eq : deriv w = fun z ↦ Complex.I * (transverseHelmholtzSymbol k kx : ℂ) * w z := by
    ext z
    have hz := hmode z
    simp only [oneWayHelmholtzModeOp_apply] at hz
    linear_combination -Complex.I * hz + (deriv w z) * Complex.I_sq
  have hw' : Differentiable ℝ (deriv w) := by
    rw [hw_deriv_eq]
    exact hw.const_mul (Complex.I * (transverseHelmholtzSymbol k kx : ℂ))
  have hcomp := oneWayHelmholtzConjModeOp_comp_oneWayHelmholtzModeOp hk hw hw' p.2
  have hzero_op : oneWayHelmholtzModeOp k kx w = 0 := funext hmode
  rw [hzero_op] at hcomp
  have hcomp0 : oneWayHelmholtzConjModeOp k kx 0 p.2 = 0 := by
    simp [oneWayHelmholtzConjModeOp_apply]
  rw [hcomp0] at hcomp
  have hinner : deriv (deriv w) p.2 + ((k : ℂ) ^ 2 - (kx : ℂ) ^ 2) * w p.2 = 0 := by
    linear_combination hcomp
  rcases p with ⟨x, z⟩
  rw [scalarHelmholtz2DOp_transverseMode, hinner, mul_zero]

/-- Envelope substitution $\mathcal{E}(x, z) = e^{i k z} \phi(x, z)$ under $z = c t$: on a
transverse mode $\phi(x, z) = e^{i k_x x} u(z / c)$, the one-way Helmholtz operator evaluates at
$z = c t$ to $e^{i k c t} \left(\frac{i}{c} u'(t) - k u(t) + k \sqrt{1 - (k_x/k)^2}\, u(t)\right)$.
-/
theorem oneWayHelmholtzModeOp_envelope {k kx c : ℝ} {u : ℝ → ℂ}
    (hk : 0 < k) (hc : c ≠ 0) (hu : Differentiable ℝ u) (t : ℝ) :
    oneWayHelmholtzModeOp k kx
      (fun z ↦ Complex.exp (Complex.I * (k : ℂ) * (z : ℂ)) * u (z / c)) (c * t) =
      Complex.exp (Complex.I * (k : ℂ) * ((c * t : ℝ) : ℂ)) *
        ((Complex.I / (c : ℂ)) * deriv u t - (k : ℂ) * u t +
          (k : ℂ) * (Real.sqrt (1 - (kx / k) ^ 2) : ℂ) * u t) := by
  have hdiv : HasDerivAt (fun z : ℝ ↦ z / c) (1 / c) (c * t) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (c * t)).mul_const c⁻¹
  have hu_at : HasDerivAt (fun z : ℝ ↦ u (z / c)) (deriv u t * ((1 / c : ℝ) : ℂ)) (c * t) := by
    have hct : c * t / c = t := mul_div_cancel_left₀ t hc
    have hbase : HasDerivAt u (deriv u (c * t / c)) (c * t / c) :=
      (hu (c * t / c)).hasDerivAt
    have hcomp : HasDerivAt (u ∘ fun z : ℝ ↦ z / c)
        ((1 / c : ℝ) • deriv u (c * t / c)) (c * t) :=
      hbase.scomp (c * t) hdiv
    rw [hct, Complex.real_smul, mul_comm] at hcomp
    exact hcomp
  have hexp_at := hasDerivAt_exp_I_mul_real k (c * t)
  have hprod : deriv (fun z : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (z : ℂ)) * u (z / c))
      (c * t) =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((c * t : ℝ) : ℂ)) *
        u (c * t / c) +
      Complex.exp (Complex.I * (k : ℂ) * ((c * t : ℝ) : ℂ)) *
        (deriv u t * ((1 / c : ℝ) : ℂ)) :=
    (hexp_at.mul hu_at).deriv
  have hsym : transverseHelmholtzSymbol k kx = k * Real.sqrt (1 - (kx / k) ^ 2) := by
    have hk_ne : k ≠ 0 := hk.ne'
    have hrad : k ^ 2 - kx ^ 2 = k ^ 2 * (1 - (kx / k) ^ 2) := by
      field_simp [hk_ne]
    rw [transverseHelmholtzSymbol_apply, hrad, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  simp only [oneWayHelmholtzModeOp_apply]
  rw [hprod, hsym, mul_div_cancel_left₀ t hc]
  push_cast
  linear_combination
    (Complex.exp (Complex.I * (k : ℂ) * ((c : ℂ) * (t : ℂ))) * (k : ℂ) * u t) * Complex.I_sq

/-- Equivalence between the factorized one-way Helmholtz mode equation and the envelope evolution
equation $\frac{i}{c}\partial_t u - k u + k (1 - k_x^2 / k^2)^{1/2} u = 0$ under $z = c t$. -/
theorem oneWayHelmholtzMode_envelope_eq_zero_iff {k kx c : ℝ} {u : ℝ → ℂ}
    (hk : 0 < k) (hc : c ≠ 0) (hu : Differentiable ℝ u) (t : ℝ) :
    oneWayHelmholtzModeOp k kx
        (fun z ↦ Complex.exp (Complex.I * (k : ℂ) * (z : ℂ)) * u (z / c)) (c * t) = 0 ↔
      (Complex.I / (c : ℂ)) * deriv u t - (k : ℂ) * u t +
        (k : ℂ) * (Real.sqrt (1 - (kx / k) ^ 2) : ℂ) * u t = 0 := by
  rw [oneWayHelmholtzModeOp_envelope hk hc hu t]
  exact mul_eq_zero.trans (or_iff_right (Complex.exp_ne_zero _))

/-! ### Binomial Expansion of $(1 + u)^{1/2}$ -/

/-- Exact polynomial identity $(1 + \frac{1}{2} u - \frac{1}{8} u^2)^2 - (1 + u) =
\frac{u^3 (u - 8)}{64}$ governing the cubic remainder of the binomial expansion of $\sqrt{1 + u}$.
-/
theorem binomialSqrtQuadPoly_sq_sub (u : ℝ) :
    (binomialSqrtQuadPoly u) ^ 2 - (1 + u) = u ^ 3 * (u - 8) / 64 := by
  simp only [binomialSqrtQuadPoly_apply]
  ring

/-- Agreement of $\sqrt{1 + u}$ and its quadratic binomial polynomial $1 + \frac{1}{2} u -
\frac{1}{8} u^2$ in value and first derivative at $u = 0$. -/
theorem hasDerivAt_sqrt_one_add_zero :
    Real.sqrt (1 + 0) = binomialSqrtQuadPoly 0 ∧
      HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u)) (1 / 2 : ℝ) 0 ∧
      HasDerivAt binomialSqrtQuadPoly (1 / 2 : ℝ) 0 := by
  refine ⟨by norm_num [binomialSqrtQuadPoly_apply], ?_, ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hsq := hlin.sqrt (by norm_num)
    convert hsq using 1
    norm_num
  · have hfun : binomialSqrtQuadPoly = fun u : ℝ ↦ 1 + u / 2 - u ^ 2 / 8 := by
      ext u
      exact binomialSqrtQuadPoly_apply u
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 8) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const (8 : ℝ))
    convert h1.sub h2 using 1
    norm_num

/-- Quantitative Taylor remainder bound $\left|\sqrt{1 + u} - (1 + \frac{1}{2} u - \frac{1}{8}
u^2)\right| \le \frac{3}{8} |u|^3$ for all $|u| \le 1$. -/
theorem abs_sqrt_one_add_sub_binomialSqrtQuadPoly_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sqrt (1 + u) - binomialSqrtQuadPoly u| ≤ (3 / 8 : ℝ) * |u| ^ 3 := by
  have hu_bounds : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
  have h1u : 0 ≤ 1 + u := by linarith
  have hpoly_lb : (3 / 8 : ℝ) ≤ binomialSqrtQuadPoly u := by
    simp only [binomialSqrtQuadPoly_apply]
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    linarith
  have hsum_pos : (3 / 8 : ℝ) ≤ Real.sqrt (1 + u) + binomialSqrtQuadPoly u := by
    linarith [Real.sqrt_nonneg (1 + u)]
  have hprod :
      (binomialSqrtQuadPoly u - Real.sqrt (1 + u)) *
          (Real.sqrt (1 + u) + binomialSqrtQuadPoly u) =
        u ^ 3 * (u - 8) / 64 := by
    calc
      (binomialSqrtQuadPoly u - Real.sqrt (1 + u)) *
          (Real.sqrt (1 + u) + binomialSqrtQuadPoly u)
        = (binomialSqrtQuadPoly u) ^ 2 - (Real.sqrt (1 + u)) ^ 2 := by ring
      _ = (binomialSqrtQuadPoly u) ^ 2 - (1 + u) := by rw [Real.sq_sqrt h1u]
      _ = u ^ 3 * (u - 8) / 64 := binomialSqrtQuadPoly_sq_sub u
  have habs_prod :
      |Real.sqrt (1 + u) - binomialSqrtQuadPoly u| *
          (Real.sqrt (1 + u) + binomialSqrtQuadPoly u) ≤
        (9 / 64 : ℝ) * |u| ^ 3 := by
    have hpos_sum : 0 ≤ Real.sqrt (1 + u) + binomialSqrtQuadPoly u := by linarith
    calc
      |Real.sqrt (1 + u) - binomialSqrtQuadPoly u| *
          (Real.sqrt (1 + u) + binomialSqrtQuadPoly u)
        = |(binomialSqrtQuadPoly u - Real.sqrt (1 + u)) *
            (Real.sqrt (1 + u) + binomialSqrtQuadPoly u)| := by
          rw [abs_sub_comm, abs_mul, abs_of_nonneg hpos_sum]
      _ = |u ^ 3 * (u - 8) / 64| := by rw [hprod]
      _ = |u| ^ 3 * (|u - 8| / 64) := by
          rw [abs_div, abs_mul, abs_pow]
          norm_num
          ring
      _ ≤ |u| ^ 3 * (9 / 64 : ℝ) := by
          have hu8 : |u - 8| ≤ 9 := by
            rw [abs_le]
            constructor <;> linarith
          have hpow_nonneg : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
          nlinarith
      _ = (9 / 64 : ℝ) * |u| ^ 3 := by ring
  nlinarith [abs_nonneg (Real.sqrt (1 + u) - binomialSqrtQuadPoly u)]

/-! ### Momentum Operator Powers, Fourth-Order Non-Paraxial PDE, and GUP Matching -/

/-- The square of the transverse momentum operator $\hat{p} = -i\hbar\partial_x$ equals
$-\hbar^2 \partial_x^2$. -/
theorem momentumOpX_sq_apply (ħ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ((momentumOpX ħ)^[2] φ) p = -((ħ : ℂ) ^ 2) * partialX (partialX φ) p := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    momentumOpX_apply, partialX_apply, deriv_const_mul_field]
  linear_combination ((ħ : ℂ) ^ 2 * deriv (fun x ↦ deriv (fun x' ↦ φ (x', p.2)) x) p.1) *
    Complex.I_sq

/-- The fourth power of the transverse momentum operator $\hat{p} = -i\hbar\partial_x$ equals
$\hbar^4 \partial_x^4$. -/
theorem momentumOpX_pow_four_apply (ħ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ((momentumOpX ħ)^[4] φ) p = ((ħ : ℂ) ^ 4) * (partialX^[4] φ) p := by
  have h2 : (momentumOpX ħ)^[2] = fun ψ q ↦ -((ħ : ℂ) ^ 2) * partialX (partialX ψ) q := by
    ext ψ q
    exact momentumOpX_sq_apply ħ ψ q
  change ((momentumOpX ħ)^[2] ((momentumOpX ħ)^[2] φ)) p = ((ħ : ℂ) ^ 4) * (partialX^[4] φ) p
  rw [h2]
  simp only [partialX_apply, deriv_const_mul_field, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq]
  ring

/-- Equivalence between the fourth-order non-paraxial spatial PDE
$\frac{i}{c}\partial_t \phi = -\frac{1}{2k}\partial_x^2 \phi + \frac{1}{8k^3}\partial_x^4 \phi$
and its momentum-operator form $i\hbar\partial_t \phi = \frac{c}{2k}\frac{\hat{p}^2}{\hbar}\phi +
\frac{c}{8k^3}\frac{\hat{p}^4}{\hbar^3}\phi$ for $c \neq 0$ and $\hbar \neq 0$. -/
theorem nonparaxialEnvelope_iff_momentumForm {c k ħ : ℝ} (hc : c ≠ 0) (hħ : ħ ≠ 0)
    (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    (Complex.I / (c : ℂ)) * partialT φ p = nonparaxialEnvelopeRhs k φ p ↔
      Complex.I * (ħ : ℂ) * partialT φ p = nonparaxialMomentumRhs c k ħ φ p := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hrhs : nonparaxialMomentumRhs c k ħ φ p =
      (c : ℂ) * (ħ : ℂ) * nonparaxialEnvelopeRhs k φ p := by
    simp only [nonparaxialMomentumRhs_apply, nonparaxialEnvelopeRhs_apply,
      momentumOpX_sq_apply, momentumOpX_pow_four_apply]
    field_simp [hħC]
  rw [hrhs]
  constructor <;> intro h
  · calc
      Complex.I * (ħ : ℂ) * partialT φ p
        = (c : ℂ) * (ħ : ℂ) * ((Complex.I / (c : ℂ)) * partialT φ p) := by
          field_simp [hcC]
      _ = (c : ℂ) * (ħ : ℂ) * nonparaxialEnvelopeRhs k φ p := by rw [h]
  · calc
      (Complex.I / (c : ℂ)) * partialT φ p
        = (Complex.I * (ħ : ℂ) * partialT φ p) / ((c : ℂ) * (ħ : ℂ)) := by
          field_simp [hcC, hħC]
      _ = ((c : ℂ) * (ħ : ℂ) * nonparaxialEnvelopeRhs k φ p) / ((c : ℂ) * (ħ : ℂ)) := by rw [h]
      _ = nonparaxialEnvelopeRhs k φ p := by field_simp [hcC, hħC]

private lemma momentumOpX_exp_mode (ħ α : ℝ) (x t : ℝ) :
    ((momentumOpX ħ)^[2] (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ)))) (x, t) =
      ((ħ : ℂ) * (α : ℂ)) ^ 2 * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) ∧
    ((momentumOpX ħ)^[4] (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ)))) (x, t) =
      ((ħ : ℂ) * (α : ℂ)) ^ 4 * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) := by
  have hp1 : ∀ q : ℝ × ℝ,
      partialX (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ))) q =
        Complex.I * (α : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (q.1 : ℂ)) := by
    intro q
    simp [partialX_apply, deriv_exp_I_mul_real]
  have hp2 : ∀ q : ℝ × ℝ,
      partialX (partialX (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ)))) q =
        -((α : ℂ) ^ 2) * Complex.exp (Complex.I * (α : ℂ) * (q.1 : ℂ)) := by
    intro q
    rw [funext hp1]
    simp only [partialX_apply, deriv_const_mul_field, deriv_exp_I_mul_real]
    linear_combination ((α : ℂ) ^ 2 * Complex.exp (Complex.I * (α : ℂ) * (q.1 : ℂ))) * Complex.I_sq
  have hp3 : ∀ q : ℝ × ℝ,
      (partialX^[3] (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ)))) q =
        -Complex.I * (α : ℂ) ^ 3 * Complex.exp (Complex.I * (α : ℂ) * (q.1 : ℂ)) := by
    intro q
    change partialX (partialX (partialX _)) q = _
    rw [funext hp2]
    simp only [partialX_apply, deriv_const_mul_field, deriv_exp_I_mul_real]
    ring
  have hp4 :
      (partialX^[4] (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (p.1 : ℂ)))) (x, t) =
        (α : ℂ) ^ 4 * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) := by
    change partialX (partialX^[3] _) (x, t) = _
    rw [funext hp3]
    simp only [partialX_apply, deriv_const_mul_field, deriv_exp_I_mul_real]
    linear_combination
      -((α : ℂ) ^ 4 * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ))) * Complex.I_sq
  constructor
  · rw [momentumOpX_sq_apply, hp2]
    ring
  · rw [momentumOpX_pow_four_apply, hp4]
    ring

/-- The fourth-order non-paraxial momentum operator coincides identically with the GUP-modified
Schrödinger operator if and only if the parameter matching relations $k = \frac{mc}{\hbar}$ and
$\tau = \frac{3}{8 m^2 c^2}$ hold. -/
theorem nonparaxialMomentumRhs_eq_gupSchrodingerRhs_iff {c k ħ m τ : ℝ}
    (hc : c ≠ 0) (hk : k ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    (∀ φ : ℝ × ℝ → ℂ, ∀ p : ℝ × ℝ,
        nonparaxialMomentumRhs c k ħ φ p = gupSchrodingerRhs m τ ħ φ p) ↔
      k = m * c / ħ ∧ τ = (3 / 8 : ℝ) * (1 / (m ^ 2 * c ^ 2)) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  constructor
  · intro hall
    have h1 := hall (fun p ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (p.1 : ℂ))) (0, 0)
    have h2 := hall (fun p ↦ Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (p.1 : ℂ))) (0, 0)
    obtain ⟨hm1_2, hm1_4⟩ := momentumOpX_exp_mode ħ 1 0 0
    obtain ⟨hm2_2, hm2_4⟩ := momentumOpX_exp_mode ħ 2 0 0
    rw [nonparaxialMomentumRhs_apply, gupSchrodingerRhs_apply, hm1_2, hm1_4] at h1
    rw [nonparaxialMomentumRhs_apply, gupSchrodingerRhs_apply, hm2_2, hm2_4] at h2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1 h2
    have h1r : (c / (2 * k)) * ((ħ * 1) ^ 2 / ħ) +
        (c / (8 * k ^ 3)) * ((ħ * 1) ^ 4 / ħ ^ 3) =
        (ħ * 1) ^ 2 / (2 * m) + (τ * (ħ * 1) ^ 4) / (3 * m) := by
      exact_mod_cast h1
    have h2r : (c / (2 * k)) * ((ħ * 2) ^ 2 / ħ) +
        (c / (8 * k ^ 3)) * ((ħ * 2) ^ 4 / ħ ^ 3) =
        (ħ * 2) ^ 2 / (2 * m) + (τ * (ħ * 2) ^ 4) / (3 * m) := by
      exact_mod_cast h2
    have heq1 : c / (2 * k * ħ) + c / (8 * k ^ 3 * ħ ^ 3) * ħ ^ 2 =
        1 / (2 * m) + τ / (3 * m) * ħ ^ 2 := by
      field_simp [hk, hħ, hm] at h1r ⊢
      linarith
    have heq2 : 4 * (c / (2 * k * ħ)) + 16 * (c / (8 * k ^ 3 * ħ ^ 3) * ħ ^ 2) =
        4 * (1 / (2 * m)) + 16 * (τ / (3 * m) * ħ ^ 2) := by
      field_simp [hk, hħ, hm] at h2r ⊢
      linarith
    have hcoef1 : c / (2 * k * ħ) = 1 / (2 * m) := by linarith
    have hcoef2 : c / (8 * k ^ 3 * ħ ^ 3) * ħ ^ 2 = τ / (3 * m) * ħ ^ 2 := by linarith
    have hk_eq : k = m * c / ħ := by
      field_simp [hk, hħ, hm] at hcoef1
      calc
        k = (k * ħ) / ħ := by field_simp [hħ]
        _ = (m * c) / ħ := by
          congr 1
          linarith
    have hτ_eq : τ = (3 / 8 : ℝ) * (1 / (m ^ 2 * c ^ 2)) := by
      have hkh : k * ħ = m * c := by
        rw [hk_eq]
        field_simp [hħ]
      have hcoef2' : c / (8 * (k * ħ) ^ 3) = τ / (3 * m) := by
        have hsq_pos : ħ ^ 2 ≠ 0 := pow_ne_zero 2 hħ
        have hcancel : c / (8 * k ^ 3 * ħ ^ 3) = τ / (3 * m) :=
          mul_right_cancel₀ hsq_pos hcoef2
        calc
          c / (8 * (k * ħ) ^ 3) = c / (8 * k ^ 3 * ħ ^ 3) := by ring
          _ = τ / (3 * m) := hcancel
      rw [hkh] at hcoef2'
      field_simp [hm, hc] at hcoef2' ⊢
      linarith
    exact ⟨hk_eq, hτ_eq⟩
  · rintro ⟨hk_eq, hτ_eq⟩ φ p
    have hkC_eq : (k : ℂ) = (m : ℂ) * (c : ℂ) / (ħ : ℂ) := by
      rw [hk_eq]
      push_cast
      rfl
    have hτC_eq : (τ : ℂ) = (3 / 8 : ℂ) * (1 / ((m : ℂ) ^ 2 * (c : ℂ) ^ 2)) := by
      rw [hτ_eq]
      push_cast
      rfl
    simp only [nonparaxialMomentumRhs_apply, gupSchrodingerRhs_apply, hkC_eq, hτC_eq]
    field_simp [hcC, hħC, hmC]

/-- De Broglie and GUP deformation relations in terms of reduced wavelength $\bar{\lambda}$:
for $k = 1 / \bar{\lambda}$, $k = mc/\hbar \iff mc = \hbar / \bar{\lambda}$, under which
$\frac{3}{8 m^2 c^2} = \frac{3}{8} (\frac{\bar{\lambda}}{\hbar})^2$. -/
theorem gupTau_eq_reducedWavelength_sq {k m c ħ lam : ℝ}
    (hm : m ≠ 0) (hc : c ≠ 0) (hħ : ħ ≠ 0) (hlam : lam ≠ 0)
    (hk_lam : k = 1 / reducedWavelength lam) :
    (k = m * c / ħ ↔ m * c = ħ / reducedWavelength lam) ∧
      (m * c = ħ / reducedWavelength lam →
        (3 / 8 : ℝ) * (1 / (m ^ 2 * c ^ 2)) =
          (3 / 8 : ℝ) * (reducedWavelength lam / ħ) ^ 2) := by
  have hrlam : reducedWavelength lam ≠ 0 := by
    simp [reducedWavelength_apply, hlam, Real.pi_ne_zero]
  constructor
  · rw [hk_lam]
    constructor <;> intro h
    · field_simp [hrlam, hħ] at h ⊢
      linarith
    · field_simp [hrlam, hħ] at h ⊢
      linarith
  · intro hmc
    have hprod : ħ = m * c * reducedWavelength lam := by
      field_simp [hrlam] at hmc
      linarith
    rw [hprod]
    field_simp [hm, hc]

/-- Under the Planck-mass identity $m_P^2 = \frac{\hbar c}{G}$ and the GUP matching relation
$\tau = \frac{3}{8 m^2 c^2}$, the dimensionless deformation parameter $\tau_0 =
\frac{\hbar c^3}{G}\tau$ equals $m_P^2 c^2 \tau = \frac{3}{8}\frac{m_P^2}{m^2}$. -/
theorem dimensionlessGupTau0_eq_three_eighths_planck_ratio {ħ c G m mP τ : ℝ}
    (hm : m ≠ 0) (hc : c ≠ 0) (hG : G ≠ 0)
    (hmP : mP ^ 2 = ħ * c / G) (hτ : τ = (3 / 8 : ℝ) * (1 / (m ^ 2 * c ^ 2))) :
    dimensionlessGupTau0 ħ c G τ = mP ^ 2 * c ^ 2 * τ ∧
      dimensionlessGupTau0 ħ c G τ = (3 / 8 : ℝ) * (mP ^ 2 / m ^ 2) := by
  have hfirst : dimensionlessGupTau0 ħ c G τ = mP ^ 2 * c ^ 2 * τ := by
    simp only [dimensionlessGupTau0_apply]
    calc
      ħ * c ^ 3 / G * τ = (ħ * c / G) * c ^ 2 * τ := by field_simp [hG]
      _ = mP ^ 2 * c ^ 2 * τ := by rw [← hmP]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, hτ]
  field_simp [hm, hc]

/-- Electron-mass order-of-magnitude check (`Main.tex:165`): at SI constants
$\hbar = 1.05457 \times 10^{-34}\;\mathrm{J\cdot s}$, $c = 2.99792 \times 10^8\;\mathrm{m/s}$,
$G = 6.6743 \times 10^{-11}\;\mathrm{m^3 kg^{-1} s^{-2}}$, and electron mass
$m_e = 9.1 \times 10^{-31}\;\mathrm{kg}$, the dimensionless GUP parameter
$\tau_0 = \frac{\hbar c^3}{G}\tau$ with $\tau = \frac{3}{8 m_e^2 c^2}$ satisfies
$10^{44} < \tau_0 < 10^{45}$. -/
theorem electron_dimensionlessGupTau0_bounds :
    let ħ : ℝ := (1.05457 : ℝ) * (10 : ℝ) ^ (-34 : ℤ)
    let c : ℝ := (2.99792 : ℝ) * (10 : ℝ) ^ (8 : ℤ)
    let G : ℝ := (6.6743 : ℝ) * (10 : ℝ) ^ (-11 : ℤ)
    let me : ℝ := (9.1 : ℝ) * (10 : ℝ) ^ (-31 : ℤ)
    let τ : ℝ := (3 / 8 : ℝ) * (1 / (me ^ 2 * c ^ 2))
    (10 : ℝ) ^ (44 : ℕ) < dimensionlessGupTau0 ħ c G τ ∧
      dimensionlessGupTau0 ħ c G τ < (10 : ℝ) ^ (45 : ℕ) := by
  norm_num [dimensionlessGupTau0_apply]

/-! ### Parity $\mathcal{P}$, Time-Reversal $\mathcal{T}$, and $\mathcal{PT}$ Operations -/

/-- Parity $\mathcal{P}$ and time-reversal $\mathcal{T}$ are commuting involutions whose composite
is `ptOp`, so optical $\mathcal{PT}$-symmetry $n(z) = \overline{n(-z)}$ is fixed-point invariance
$\mathcal{PT} n = n$. -/
theorem ptOp_algebraic_properties (ψ : ℝ → ℂ) :
    parityOp (parityOp ψ) = ψ ∧
      timeReversalOp (timeReversalOp ψ) = ψ ∧
      parityOp (timeReversalOp ψ) = timeReversalOp (parityOp ψ) ∧
      ptOp ψ = parityOp (timeReversalOp ψ) ∧
      ptOp (ptOp ψ) = ψ ∧
      (IsPTSymmetric ψ ↔ ptOp ψ = ψ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [parityOp_apply]
  · ext x; simp [timeReversalOp_apply]
  · ext x; simp [parityOp_apply, timeReversalOp_apply]
  · ext x; simp [ptOp_apply, parityOp_apply, timeReversalOp_apply]
  · ext x; simp [ptOp_apply]
  · simp [isPTSymmetric_iff, ptOp_apply, funext_iff, eq_comm]

/-- Under spatial parity $\mathcal{P}$, $(i, x, \hat{p}) \mapsto (i, -x, -\hat{p})$ on
one-dimensional complex wavefunctions (`Main.tex:168`). -/
theorem parityOp_momentumOp1D (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    parityOp (fun y ↦ Complex.I * ψ y) x = Complex.I * parityOp ψ x ∧
      parityOp (fun y ↦ (y : ℂ) * ψ y) x = -(x : ℂ) * parityOp ψ x ∧
      momentumOp1D ħ (parityOp ψ) x = -parityOp (momentumOp1D ħ ψ) x := by
  refine ⟨by simp [parityOp_apply], by simp [parityOp_apply], ?_⟩
  have hp_fun : parityOp ψ = fun y ↦ ψ (-y) := by
    ext y
    exact parityOp_apply ψ y
  rw [hp_fun]
  simp only [momentumOp1D_apply, parityOp_apply]
  have hd : deriv (fun y : ℝ ↦ ψ (-y)) x = -deriv ψ (-x) := by
    simpa using deriv_comp_neg ψ x
  rw [hd]
  ring

/-- Under antiunitary time reversal $\mathcal{T}$, $(i, x, \hat{p}) \mapsto (-i, x, -\hat{p})$ on
differentiable one-dimensional complex wavefunctions (`Main.tex:168`). -/
theorem timeReversalOp_momentumOp1D (ħ : ℝ) {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) (x : ℝ) :
    timeReversalOp (fun y ↦ Complex.I * ψ y) x = -Complex.I * timeReversalOp ψ x ∧
      timeReversalOp (fun y ↦ (y : ℂ) * ψ y) x = (x : ℂ) * timeReversalOp ψ x ∧
      momentumOp1D ħ (timeReversalOp ψ) x = -timeReversalOp (momentumOp1D ħ ψ) x := by
  refine ⟨by simp [timeReversalOp_apply], by simp [timeReversalOp_apply], ?_⟩
  have ht_fun : timeReversalOp ψ = fun y ↦ starRingEnd ℂ (ψ y) := by
    ext y
    exact timeReversalOp_apply ψ y
  rw [ht_fun]
  simp only [momentumOp1D_apply, timeReversalOp_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (ψ y)) (starRingEnd ℂ (deriv ψ x)) x := by
    simpa [Function.comp_def] using
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x (hψ x).hasDerivAt
  rw [hd.deriv, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

end Papers.arxiv_2212_01608
