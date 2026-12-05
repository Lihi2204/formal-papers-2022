module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v2, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_06518.DirichletToNeumann

/-!
# Unbounded Helmholtz Transmission Operators in a Rectangular Cavity Context

This module formalizes Section 6 of N. Marsic, C. Geuzaine, and H. De Gersem, *Transmission
operators for the non-overlapping Schwarz method for solving Helmholtz problems in rectangular
cavities* (`arXiv:2205.06518v2`), under standard Lean axioms. It defines the two-dimensional
Helmholtz problem on $\mathbb{R}^2$ with the radial Sommerfeld radiation condition, the half-space
Dirichlet-to-Neumann (DtN) Fourier symbol $\lambda^{\mathrm{u,dtn}}(k, s)$ and operator
$\mathcal{S}^{\mathrm{u,dtn}}$, the one-dimensional outgoing/evanescent half-space mode realization,
the regime-by-regime comparison with the cavity DtN symbol $\lambda^{\mathrm{c,dtn}}(L, k, s)$, the
non-overlapping Schwarz convergence radius $|\rho(s)|$ when using $\lambda^{\mathrm{u,dtn}}$ in a
rectangular cavity, and the Després zeroth-order operator $\lambda^{\mathrm{u,oo0}} = -i k$.

## Main declarations

* `Papers.arxiv_2205_06518.HasSommerfeldRadiation`,
  `Papers.arxiv_2205_06518.IsUnboundedHelmholtzSolution`: radial
  Sommerfeld radiation condition $\lim_{r \to \infty} \sqrt{r}\,(\partial_r p - i k p) = 0$ along
  every unit direction in $\mathbb{R}^2$ and classical global Helmholtz problem on $\mathbb{R}^2$.
* `Papers.arxiv_2205_06518.unboundedDtNSymbol`,
  `Papers.arxiv_2205_06518.unboundedDtNSymbol_eq_modeExponent`,
  `Papers.arxiv_2205_06518.unboundedDtNSymbol_eq_neg_I_mul_sqrt_one_sub`,
  `Papers.arxiv_2205_06518.unboundedDtNOp`,
  `Papers.arxiv_2205_06518.unboundedModeProfile`: exact half-space DtN Fourier symbol
  $\lambda^{\mathrm{u,dtn}}(k, s)$, transverse sine-mode operator $\mathcal{S}^{\mathrm{u,dtn}}$,
  and half-space mode profile realizing the 1D Helmholtz ODE, outgoing/evanescent radiation, and
  outward interface DtN law.
* `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_of_eq`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_of_gt`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_sqrt_of_gt`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_eq_div_exp_of_gt`,
  `Papers.arxiv_2205_06518.tendsto_cavityDtNSymbol_sub_unboundedDtNSymbol_atTop`,
  `Papers.arxiv_2205_06518.sqrt_le_norm_cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt`: piecewise
  difference
  $\lambda^{\mathrm{c,dtn}} - \lambda^{\mathrm{u,dtn}}$, exponential evanescent residual,
  high-frequency decay to $0$, and propagating-mode codomain mismatch lower bound.
* `Papers.arxiv_2205_06518.schwarzConvRadius`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_of_lt`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_of_eq`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_of_gt`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_eq_exp_of_gt`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius_of_le`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius_of_gt`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius_eq_ite`: Fourier Schwarz convergence radius
  $|\rho(s)|$ and exact evaluation ($1$ for $s^2 \le k^2$, $\exp(-\ell\sqrt{s^2 - k^2})$ for
  $s^2 > k^2$).
* `Papers.arxiv_2205_06518.unboundedOO0Symbol`, `Papers.arxiv_2205_06518.unboundedOO0Op`,
  `Papers.arxiv_2205_06518.norm_schwarzConvFactorSq_unboundedOO0Symbol`,
  `Papers.arxiv_2205_06518.schwarzConvRadius_unboundedOO0Symbol`: Després zeroth-order
  transmission symbol
  $-i k$, operator, and universal unit convergence radius $|\rho(s)| = 1$ for all $k \neq 0$.

## Source correspondence

* `\label{sec:open}`, `\label{eq:open:lambda:dtn}` (`ddm.tex:1078–1120`):
  `Papers.arxiv_2205_06518.HasSommerfeldRadiation`,
  `Papers.arxiv_2205_06518.IsUnboundedHelmholtzSolution`,
  `Papers.arxiv_2205_06518.unboundedDtNSymbol`, `Papers.arxiv_2205_06518.unboundedDtNOp`,
  `Papers.arxiv_2205_06518.unboundedModeProfile`,
  `Papers.arxiv_2205_06518.neg_deriv_unboundedModeProfile_at_interface`.
* `\label{eq:open:close}`,
  `\label{eq:open:close:lim}` (`ddm.tex:1121–1175`):
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_of_eq`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_of_gt`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_sub_unboundedDtNSymbol_eq_div_exp_of_gt`,
  `Papers.arxiv_2205_06518.tendsto_cavityDtNSymbol_sub_unboundedDtNSymbol_atTop`,
  `Papers.arxiv_2205_06518.sqrt_le_norm_cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt`.
* `\label{eq:open:rho}` (`ddm.tex:1186–1230`):
  `Papers.arxiv_2205_06518.schwarzConvRadius`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius`,
  `Papers.arxiv_2205_06518.unboundedInCavityConvRadius_eq_ite`.
* `\label{eq:open:rho:oo0}` (`ddm.tex:1231–1239`):
  `Papers.arxiv_2205_06518.unboundedOO0Symbol`, `Papers.arxiv_2205_06518.unboundedOO0Op`,
  `Papers.arxiv_2205_06518.schwarzConvRadius_unboundedOO0Symbol`.

## Formalization Notes

* **Complex conjugation in the propagating branch of $\rho^2(s)$ (`ddm.tex:1197–1200`,
  `arXiv:2205.06518v2`)**: Substituting $\lambda^{\mathrm{u,dtn}}(s) = -i\beta$ and
  $\lambda_{ij}^{\mathrm{c,dtn}}(s) = \beta\cot(\ell_{ji}\beta)$ ($\beta = \sqrt{k^2 - s^2} > 0$)
  into `\eqref{eq:fourier:rho}` yields
  $\frac{i + \cot(\ell_{10}\beta)}{i - \cot(\ell_{01}\beta)}
   \frac{i + \cot(\ell_{01}\beta)}{i - \cot(\ell_{10}\beta)}$
  (`Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_of_lt`), which is the complex conjugate
  of the
  expression $\frac{i - \cot(\ell_{10}\beta)}{i + \cot(\ell_{01}\beta)}
  \frac{i - \cot(\ell_{01}\beta)}{i + \cot(\ell_{10}\beta)}$ printed on lines 1197–1200
  (`Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_eq_conj_printed_of_lt`). On non-resonant
  propagating cavity modes with nonzero imaginary part, the two expressions differ strictly
  (`Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq_ne_printed_propagating_witness`), while
  the
  modulus identity $|\rho(s)| = 1$ in `\eqref{eq:open:rho}` is unaffected.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Filter Set
open scoped Real Topology

/-! ### 1. Unbounded Helmholtz problem, half-space DtN operator, and symbol comparison -/

section UnboundedDtN

/-- Radial Sommerfeld outgoing radiation condition in $\mathbb{R}^2$ at wavenumber $k$: along every
unit radial direction $e \in \mathbb{R}^2$ ($\|e\| = 1$),
$\lim_{r \to +\infty} \sqrt{r}\,(\partial_r p(r e) - i k p(r e)) = 0$. -/
def HasSommerfeldRadiation (k : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
    Tendsto (fun r : ℝ ↦ Complex.ofReal (Real.sqrt r) *
      (deriv (fun ρ : ℝ ↦ p (ρ • e)) r - Complex.I * (k : ℂ) * p (r • e))) atTop (𝓝 0)

@[simp, grind =] theorem hasSommerfeldRadiation_iff (k : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasSommerfeldRadiation k p ↔
      ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
        Tendsto (fun r : ℝ ↦ Complex.ofReal (Real.sqrt r) *
          (deriv (fun ρ : ℝ ↦ p (ρ • e)) r - Complex.I * (k : ℂ) * p (r • e)))
          atTop (𝓝 0) := Iff.rfl

/-- The identically zero field satisfies `HasSommerfeldRadiation` for every wavenumber $k$. -/
theorem hasSommerfeldRadiation_zero (k : ℝ) : HasSommerfeldRadiation k 0 := by
  intro e _; simp only [Pi.zero_apply, deriv_const, mul_zero, sub_zero]; exact tendsto_const_nhds

/-- Scalar-multiple closure of `HasSommerfeldRadiation` for $\mathbb{R}$-differentiable fields. -/
theorem HasSommerfeldRadiation.const_smul {k : ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hp : Differentiable ℝ p) (c : ℂ) (hrad : HasSommerfeldRadiation k p) :
    HasSommerfeldRadiation k (c • p) := by
  intro e he
  have hrew : (fun r : ℝ ↦ Complex.ofReal (Real.sqrt r) *
      (deriv (fun ρ : ℝ ↦ (c • p) (ρ • e)) r - Complex.I * (k : ℂ) * (c • p) (r • e))) =
      fun r : ℝ ↦ c * (Complex.ofReal (Real.sqrt r) *
        (deriv (fun ρ : ℝ ↦ p (ρ • e)) r - Complex.I * (k : ℂ) * p (r • e))) := by
    ext r
    have hray : DifferentiableAt ℝ (fun ρ : ℝ ↦ p (ρ • e)) r :=
      (hp (r • e)).comp r (differentiable_id.smul_const e).differentiableAt
    simp only [Pi.smul_apply, smul_eq_mul, (hray.hasDerivAt.const_mul c).deriv]; ring
  rw [hrew]; simpa using (hrad e he).const_mul c

/-- Classical solution predicate for the two-dimensional time-harmonic Helmholtz problem without
obstacles on $\mathbb{R}^2$: $p \in C^2(\mathbb{R}^2)$ satisfies $\Delta p + k^2 p = g$ everywhere
on $\mathbb{R}^2$ together with the radial Sommerfeld radiation condition at wavenumber $k$. -/
def IsUnboundedHelmholtzSolution (k : ℝ) (g p : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 p ∧ (∀ x : EuclideanSpace ℝ (Fin 2), helmholtzOp k p x = g x) ∧
    HasSommerfeldRadiation k p

@[simp, grind =] theorem isUnboundedHelmholtzSolution_iff (k : ℝ)
    (g p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsUnboundedHelmholtzSolution k g p ↔
      ContDiff ℝ 2 p ∧ (∀ x : EuclideanSpace ℝ (Fin 2), helmholtzOp k p x = g x) ∧
        HasSommerfeldRadiation k p := Iff.rfl

/-- The identically zero field solves the homogeneous unbounded Helmholtz problem on $\mathbb{R}^2$.
-/
theorem isUnboundedHelmholtzSolution_zero (k : ℝ) :
    IsUnboundedHelmholtzSolution k 0 0 :=
  ⟨contDiff_const, fun x ↦ by rw [helmholtzOp_zero], hasSommerfeldRadiation_zero k⟩

/-- Exact Fourier symbol $\lambda^{\mathrm{u,dtn}}(k, s)$ of the unbounded half-space
Dirichlet-to-Neumann map: $-i\sqrt{k^2 - s^2}$ for propagating modes $s^2 < k^2$, $0$ at cutoff
$s^2 = k^2$, and $\sqrt{s^2 - k^2}$ for evanescent modes $s^2 > k^2$. -/
def unboundedDtNSymbol (k s : ℝ) : ℂ :=
  if s ^ 2 < k ^ 2 then -Complex.I * Real.sqrt (k ^ 2 - s ^ 2)
  else if s ^ 2 = k ^ 2 then 0
  else Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2))

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedDtNSymbol`. -/
theorem unboundedDtNSymbol_def (k s : ℝ) :
    unboundedDtNSymbol k s =
      if s ^ 2 < k ^ 2 then -Complex.I * Real.sqrt (k ^ 2 - s ^ 2)
      else if s ^ 2 = k ^ 2 then 0
      else Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2)) := rfl

/-- Evaluation of `unboundedDtNSymbol k s` in the propagating regime $s^2 < k^2$. -/
theorem unboundedDtNSymbol_of_lt {k s : ℝ} (h : s ^ 2 < k ^ 2) :
    unboundedDtNSymbol k s = -Complex.I * Real.sqrt (k ^ 2 - s ^ 2) := ite_eq_left h

/-- Evaluation of `unboundedDtNSymbol k s` at the cutoff frequency $s^2 = k^2$. -/
theorem unboundedDtNSymbol_of_eq {k s : ℝ} (h : s ^ 2 = k ^ 2) :
    unboundedDtNSymbol k s = 0 := by
  rw [unboundedDtNSymbol_def, ite_eq_right h.not_lt, ite_eq_left h]

/-- Evaluation of `unboundedDtNSymbol k s` in the evanescent regime $s^2 > k^2$. -/
theorem unboundedDtNSymbol_of_gt {k s : ℝ} (h : k ^ 2 < s ^ 2) :
    unboundedDtNSymbol k s = Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2)) := by
  rw [unboundedDtNSymbol_def, ite_eq_right h.not_gt, ite_eq_right h.ne']

@[simp, grind =] theorem unboundedDtNSymbol_eq_modeExponent (k s : ℝ) :
    unboundedDtNSymbol k s = modeExponent k s := by
  rw [unboundedDtNSymbol_def, modeExponent_def]

/-- Evenness of `unboundedDtNSymbol` in the transverse frequency $s$. -/
theorem unboundedDtNSymbol_neg_right (k s : ℝ) :
    unboundedDtNSymbol k (-s) = unboundedDtNSymbol k s := by
  rw [unboundedDtNSymbol_eq_modeExponent, unboundedDtNSymbol_eq_modeExponent,
    modeExponent_neg_right]

/-- Normalized square-root representation $\lambda^{\mathrm{u,dtn}}(k, s) = -i k \sqrt{1 - s^2/k^2}$
for $k > 0$ across the propagating and cutoff regimes $s^2 \le k^2$. -/
theorem unboundedDtNSymbol_eq_neg_I_mul_sqrt_one_sub {k s : ℝ} (hk : 0 < k) (hs : s ^ 2 ≤ k ^ 2) :
    unboundedDtNSymbol k s =
      -Complex.I * (k : ℂ) * Complex.ofReal (Real.sqrt (1 - s ^ 2 / k ^ 2)) := by
  have hsqrt : k * Real.sqrt (1 - s ^ 2 / k ^ 2) = Real.sqrt (k ^ 2 - s ^ 2) := by
    calc k * Real.sqrt (1 - s ^ 2 / k ^ 2)
        = Real.sqrt (k ^ 2) * Real.sqrt (1 - s ^ 2 / k ^ 2) := by rw [Real.sqrt_sq hk.le]
      _ = Real.sqrt (k ^ 2 * (1 - s ^ 2 / k ^ 2)) :=
        (Real.sqrt_mul (sq_nonneg k) (1 - s ^ 2 / k ^ 2)).symm
      _ = Real.sqrt (k ^ 2 - s ^ 2) := by congr 1; field_simp [hk.ne']
  rcases eq_or_lt_of_le hs with heq | hlt
  · rw [unboundedDtNSymbol_of_eq heq, mul_assoc, ← Complex.ofReal_mul, hsqrt, heq, sub_self,
      Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
  · rw [unboundedDtNSymbol_of_lt hlt, mul_assoc, ← Complex.ofReal_mul, hsqrt]

/-- Non-local unbounded half-space Dirichlet-to-Neumann transmission operator
$\mathcal{S}^{\mathrm{u,dtn}} = \mathrm{Op}(\lambda^{\mathrm{u,dtn}}(k, \cdot))$ on $[0, h]$. -/
def unboundedDtNOp (h k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) := sineSymbolOp h (unboundedDtNSymbol k)

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedDtNOp`. -/
theorem unboundedDtNOp_def (h k : ℝ) :
    unboundedDtNOp h k = sineSymbolOp h (unboundedDtNSymbol k) := rfl

/-- Action of `unboundedDtNOp h k` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem unboundedDtNOp_sine {h k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    unboundedDtNOp h k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ unboundedDtNSymbol k s * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh (unboundedDtNSymbol k) hs

/-- Action of `unboundedDtNOp h k` on the interface trace of a finite transverse sine expansion. -/
theorem unboundedDtNOp_interfaceTrace_finiteSineExpansion {h : ℝ} (hh : 0 < h) (ℓ t k : ℝ)
    (N : ℕ) (pHat : ℕ → ℝ → ℂ) :
    unboundedDtNOp h k (interfaceTrace ℓ t (finiteSineExpansion h N pHat)) =
      interfaceTrace ℓ t (finiteSineExpansion h N
        (fun m x ↦ unboundedDtNSymbol k (fourierModeFreq h m) * pHat m x)) :=
  sineSymbolOp_interfaceTrace_finiteSineExpansion hh ℓ t (unboundedDtNSymbol k) N pHat

/-- Outgoing/evanescent 1D half-space Helmholtz mode profile
$x \mapsto P \exp(-\lambda^{\mathrm{u,dtn}}(k, s)\,(x - \gamma))$ on $[\gamma, \infty)$ with
interface value $P \in \mathbb{C}$ at $x = \gamma$. -/
def unboundedModeProfile (k s γ : ℝ) (P : ℂ) (x : ℝ) : ℂ :=
  P * Complex.exp (-unboundedDtNSymbol k s * ((x : ℂ) - γ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedModeProfile`. -/
theorem unboundedModeProfile_def (k s γ : ℝ) (P : ℂ) :
    unboundedModeProfile k s γ P =
      fun x : ℝ ↦ P * Complex.exp (-unboundedDtNSymbol k s * ((x : ℂ) - γ)) := rfl

@[simp, grind =] theorem unboundedModeProfile_apply (k s γ : ℝ) (P : ℂ) (x : ℝ) :
    unboundedModeProfile k s γ P x =
      P * Complex.exp (-unboundedDtNSymbol k s * ((x : ℂ) - γ)) := rfl

/-- Interface evaluation `unboundedModeProfile k s γ P γ = P`. -/
theorem unboundedModeProfile_at_interface (k s γ : ℝ) (P : ℂ) :
    unboundedModeProfile k s γ P γ = P := by simp [unboundedModeProfile_apply]

private lemma hasDerivAt_unboundedModeProfile (k s γ : ℝ) (P : ℂ) (x : ℝ) :
    HasDerivAt (unboundedModeProfile k s γ P)
      (-unboundedDtNSymbol k s * unboundedModeProfile k s γ P x) x := by
  let a := -unboundedDtNSymbol k s
  have hlin : HasDerivAt (fun y : ℝ ↦ a * ((y : ℂ) - γ)) a x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (γ : ℂ)).const_mul a
  rw [unboundedModeProfile_def]
  convert hlin.cexp.const_mul P using 1
  dsimp only [a]; ring

/-- Global $C^\infty$ smoothness of `unboundedModeProfile`. -/
theorem contDiff_unboundedModeProfile (k s γ : ℝ) (P : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (unboundedModeProfile k s γ P) := by
  rw [unboundedModeProfile_def]
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const)))

/-- First derivative $u'(x) = -\lambda^{\mathrm{u,dtn}}(k, s)\,u(x)$ of `unboundedModeProfile`. -/
theorem deriv_unboundedModeProfile (k s γ : ℝ) (P : ℂ) (x : ℝ) :
    deriv (unboundedModeProfile k s γ P) x =
      -unboundedDtNSymbol k s * unboundedModeProfile k s γ P x :=
  (hasDerivAt_unboundedModeProfile k s γ P x).deriv

/-- Global 1D Helmholtz mode ODE $u''(x) + (k^2 - s^2)\,u(x) = 0$ satisfied by
`unboundedModeProfile k s γ P` on $\mathbb{R}$. -/
theorem deriv_deriv_unboundedModeProfile_add_eq_zero (k s γ : ℝ) (P : ℂ) (x : ℝ) :
    deriv (deriv (unboundedModeProfile k s γ P)) x +
      ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * unboundedModeProfile k s γ P x = 0 := by
  have hd1 : deriv (unboundedModeProfile k s γ P) =
      fun y ↦ -unboundedDtNSymbol k s * unboundedModeProfile k s γ P y :=
    funext (deriv_unboundedModeProfile k s γ P)
  have hd2 : deriv (deriv (unboundedModeProfile k s γ P)) x =
      unboundedDtNSymbol k s ^ 2 * unboundedModeProfile k s γ P x := by
    rw [hd1]
    convert ((hasDerivAt_unboundedModeProfile k s γ P x).const_mul
      (-unboundedDtNSymbol k s)).deriv using 1; ring
  rw [hd2, unboundedDtNSymbol_eq_modeExponent, modeExponent_sq]; ring

/-- `unboundedModeProfile k s γ P` satisfies the intrinsic 1D Helmholtz mode ODE predicate
`IsModeHelmholtzODE k s (Ici γ)` on the half-space $[\gamma, \infty)$. -/
theorem isModeHelmholtzODE_Ici_unboundedModeProfile (k s γ : ℝ) (P : ℂ) :
    IsModeHelmholtzODE k s (Ici γ) (unboundedModeProfile k s γ P) := by
  have hc2 : ContDiff ℝ 2 (unboundedModeProfile k s γ P) := contDiff_unboundedModeProfile k s γ P
  refine (isModeHelmholtzODE_iff k s (Ici γ) _).mpr ⟨hc2.contDiffOn, fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici γ) hc2.contDiffAt hx,
    iteratedDeriv_eq_iterate]
  exact deriv_deriv_unboundedModeProfile_add_eq_zero k s γ P x

/-- Exact 2D homogeneous Helmholtz equation satisfied by the transverse sine wave built from
`unboundedModeProfile`. -/
theorem helmholtzOp_sineWaveMode_unboundedModeProfile (k s γ : ℝ) (P : ℂ) (x y : ℝ) :
    helmholtzOp k (sineWaveMode s (unboundedModeProfile k s γ P)) (point2D x y) = 0 := by
  rw [helmholtzOp_sineWaveMode (contDiff_unboundedModeProfile k s γ P) x y,
    deriv_deriv_unboundedModeProfile_add_eq_zero, zero_mul]

/-- Outgoing 1D radiation equation $u'(x) - i\sqrt{k^2 - s^2}\,u(x) = 0$ satisfied everywhere by
`unboundedModeProfile k s γ P` in the propagating regime $s^2 < k^2$. -/
theorem deriv_unboundedModeProfile_outgoing_of_lt {k s : ℝ} (hs : s ^ 2 < k ^ 2) (γ : ℝ)
    (P : ℂ) (x : ℝ) :
    deriv (unboundedModeProfile k s γ P) x -
      Complex.I * Complex.ofReal (Real.sqrt (k ^ 2 - s ^ 2)) *
        unboundedModeProfile k s γ P x = 0 := by
  rw [deriv_unboundedModeProfile, unboundedDtNSymbol_of_lt hs]; ring

/-- Exponential decay $\lim_{x \to +\infty} u(x) = 0$ of `unboundedModeProfile k s γ P` in the
evanescent regime $s^2 > k^2$. -/
theorem tendsto_unboundedModeProfile_atTop_of_gt {k s : ℝ} (hs : k ^ 2 < s ^ 2) (γ : ℝ)
    (P : ℂ) :
    Tendsto (unboundedModeProfile k s γ P) atTop (𝓝 0) := by
  have hα : 0 < Real.sqrt (s ^ 2 - k ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hrew : unboundedModeProfile k s γ P =
      fun x : ℝ ↦ P * Complex.ofReal (Real.exp (-(Real.sqrt (s ^ 2 - k ^ 2) * (x - γ)))) := by
    ext x; rw [unboundedModeProfile_apply, unboundedDtNSymbol_of_gt hs]
    have harg : -Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2)) * ((x : ℂ) - γ) =
        Complex.ofReal (-(Real.sqrt (s ^ 2 - k ^ 2) * (x - γ))) := by push_cast; ring
    rw [harg, Complex.ofReal_exp]
  rw [hrew]
  have hlin : Tendsto (fun x : ℝ ↦ Real.sqrt (s ^ 2 - k ^ 2) * (x - γ)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hα
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(Real.sqrt (s ^ 2 - k ^ 2) * (x - γ))))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have hc : Tendsto (fun x : ℝ ↦
      Complex.ofReal (Real.exp (-(Real.sqrt (s ^ 2 - k ^ 2) * (x - γ))))) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]; exact (Complex.continuous_ofReal.tendsto 0).comp hexp
  have hmul := hc.const_mul P; rwa [mul_zero] at hmul

/-- Outward half-space Dirichlet-to-Neumann relation at $x = \gamma$:
$-u'(\gamma) = \lambda^{\mathrm{u,dtn}}(k, s)\,u(\gamma)$. -/
theorem neg_deriv_unboundedModeProfile_at_interface (k s γ : ℝ) (P : ℂ) :
    -deriv (unboundedModeProfile k s γ P) γ =
      unboundedDtNSymbol k s * unboundedModeProfile k s γ P γ := by
  rw [deriv_unboundedModeProfile]; ring

/-- Intrinsic half-space outward Dirichlet-to-Neumann relation at $x = \gamma$ using
`derivWithin` on $[\gamma, \infty)$. -/
theorem neg_derivWithin_Ici_unboundedModeProfile_at_interface (k s γ : ℝ) (P : ℂ) :
    -derivWithin (unboundedModeProfile k s γ P) (Ici γ) γ =
      unboundedDtNSymbol k s * unboundedModeProfile k s γ P γ := by
  rw [(hasDerivAt_unboundedModeProfile k s γ P γ).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici γ γ (le_rfl : γ ∈ Ici γ))]; ring

/-- Propagating-mode difference $\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s)$
for $s^2 < k^2$: $\sqrt{k^2 - s^2}\cot(L\sqrt{k^2 - s^2}) + i\sqrt{k^2 - s^2}$. -/
theorem cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt {L k s : ℝ} (hs : s ^ 2 < k ^ 2) :
    (cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s =
      Complex.ofReal (Real.sqrt (k ^ 2 - s ^ 2) * Real.cot (L * Real.sqrt (k ^ 2 - s ^ 2))) +
        Complex.I * Complex.ofReal (Real.sqrt (k ^ 2 - s ^ 2)) := by
  rw [cavityDtNSymbol_of_lt hs, unboundedDtNSymbol_of_lt hs]; ring

/-- Cutoff-mode difference $\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s) =
1 / L$ for $s^2 = k^2$. -/
theorem cavityDtNSymbol_sub_unboundedDtNSymbol_of_eq {L k s : ℝ} (hs : s ^ 2 = k ^ 2) :
    (cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s = Complex.ofReal (1 / L) := by
  rw [cavityDtNSymbol_of_eq hs, unboundedDtNSymbol_of_eq hs, sub_zero]

/-- Evanescent-mode difference $\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s)$
for $s^2 > k^2$: $\sqrt{s^2 - k^2}\coth(L\sqrt{s^2 - k^2}) - \sqrt{s^2 - k^2}$. -/
theorem cavityDtNSymbol_sub_unboundedDtNSymbol_of_gt {L k s : ℝ} (hs : k ^ 2 < s ^ 2) :
    (cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s =
      Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2) * Real.coth (L * Real.sqrt (s ^ 2 - k ^ 2)) -
        Real.sqrt (s ^ 2 - k ^ 2)) := by
  rw [cavityDtNSymbol_of_gt hs, unboundedDtNSymbol_of_gt hs, Complex.ofReal_sub]

private lemma coth_sub_one_eq_two_div_exp_sub_one {x : ℝ} (hx : x ≠ 0) :
    Real.coth x - 1 = 2 / (Real.exp (2 * x) - 1) := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hexp2_ne : Real.exp (2 * x) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by rw [ne_eq, Real.exp_eq_one_iff]; exact mul_ne_zero two_ne_zero hx)
  rw [Real.coth_def]; field_simp [hsh, hexp2_ne]
  rw [Real.cosh_sub_sinh, mul_sub, mul_one, ← Real.exp_add, show -x + 2 * x = x by ring,
    Real.sinh_eq]; ring

/-- Real-valued exponential simplification of
$\lambda^{\mathrm{c,dtn}}(L, k, s) - \sqrt{s^2 - k^2}$ in the evanescent regime $s^2 > k^2$ for
$L \neq 0$: $\frac{2\sqrt{s^2 - k^2}}{\exp(2 L \sqrt{s^2 - k^2}) - 1}$. -/
theorem cavityDtNSymbol_sub_sqrt_of_gt {L k s : ℝ} (hL : L ≠ 0) (hs : k ^ 2 < s ^ 2) :
    cavityDtNSymbol L k s - Real.sqrt (s ^ 2 - k ^ 2) =
      2 * Real.sqrt (s ^ 2 - k ^ 2) / (Real.exp (2 * L * Real.sqrt (s ^ 2 - k ^ 2)) - 1) := by
  have hα : Real.sqrt (s ^ 2 - k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'
  rw [cavityDtNSymbol_of_gt hs,
    show Real.sqrt (s ^ 2 - k ^ 2) * Real.coth (L * Real.sqrt (s ^ 2 - k ^ 2)) -
        Real.sqrt (s ^ 2 - k ^ 2) =
      Real.sqrt (s ^ 2 - k ^ 2) * (Real.coth (L * Real.sqrt (s ^ 2 - k ^ 2)) - 1) by ring,
    coth_sub_one_eq_two_div_exp_sub_one (mul_ne_zero hL hα), ← mul_assoc 2 L]; ring

/-- Complex-valued exponential simplification of
$\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s)$ in the evanescent regime
$s^2 > k^2$ for $L \neq 0$. -/
theorem cavityDtNSymbol_sub_unboundedDtNSymbol_eq_div_exp_of_gt {L k s : ℝ} (hL : L ≠ 0)
    (hs : k ^ 2 < s ^ 2) :
    (cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s =
      Complex.ofReal (2 * Real.sqrt (s ^ 2 - k ^ 2) /
        (Real.exp (2 * L * Real.sqrt (s ^ 2 - k ^ 2)) - 1)) := by
  rw [unboundedDtNSymbol_of_gt hs, ← Complex.ofReal_sub, cavityDtNSymbol_sub_sqrt_of_gt hL hs]

private lemma tendsto_self_div_exp_sub_one_atTop :
    Tendsto (fun u : ℝ ↦ u / (Real.exp u - 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_nonneg hu.le (sub_nonneg.mpr (Real.one_le_exp hu.le))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hsum := Real.sum_le_exp_of_nonneg hu.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two] at hsum
    have hden_le : u ^ 2 / 2 ≤ Real.exp u - 1 := by norm_num at hsum; linarith
    calc u / (Real.exp u - 1) ≤ u / (u ^ 2 / 2) :=
          div_le_div_of_nonneg_left hu.le (by positivity) hden_le
      _ = 2 / u := by field_simp [hu.ne']

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
  calc b ≤ max 0 b := le_max_right 0 b
    _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

/-- High-frequency real-valued asymptotic convergence
$\lim_{s \to +\infty} (\lambda^{\mathrm{c,dtn}}(L, k, s) - \sqrt{s^2 - k^2}) = 0$ for $L > 0$. -/
theorem tendsto_cavityDtNSymbol_sub_sqrt_atTop {L : ℝ} (hL : 0 < L) (k : ℝ) :
    Tendsto (fun s : ℝ ↦ cavityDtNSymbol L k s - Real.sqrt (s ^ 2 - k ^ 2)) atTop (𝓝 0) := by
  have hu : Tendsto (fun s : ℝ ↦ 2 * L * Real.sqrt (s ^ 2 - k ^ 2)) atTop atTop := by
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2 - k ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
    exact (tendsto_sqrt_atTop.comp hsq).const_mul_atTop (by positivity)
  have hlim : Tendsto (fun s : ℝ ↦ L⁻¹ * ((2 * L * Real.sqrt (s ^ 2 - k ^ 2)) /
      (Real.exp (2 * L * Real.sqrt (s ^ 2 - k ^ 2)) - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_self_div_exp_sub_one_atTop.comp hu).const_mul L⁻¹
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop |k|] with s hs
  have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg k) hs
  have hk_lt : k ^ 2 < s ^ 2 := by
    rw [← sq_abs k, ← sq_abs s, abs_of_pos hs_pos]
    exact pow_lt_pow_left₀ hs (abs_nonneg k) two_ne_zero
  rw [cavityDtNSymbol_sub_sqrt_of_gt hL.ne' hk_lt]; field_simp [hL.ne']

/-- **High-frequency symbol convergence as $s \to +\infty$:** for $L > 0$ and $k \in \mathbb{R}$,
$\lim_{s \to +\infty} (\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s)) = 0$. -/
theorem tendsto_cavityDtNSymbol_sub_unboundedDtNSymbol_atTop {L : ℝ} (hL : 0 < L) (k : ℝ) :
    Tendsto (fun s : ℝ ↦ (cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s) atTop (𝓝 0) := by
  have hc : Tendsto (fun s : ℝ ↦
      Complex.ofReal (cavityDtNSymbol L k s - Real.sqrt (s ^ 2 - k ^ 2))) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp (tendsto_cavityDtNSymbol_sub_sqrt_atTop hL k)
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop |k|] with s hs
  have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg k) hs
  have hk_lt : k ^ 2 < s ^ 2 := by
    rw [← sq_abs k, ← sq_abs s, abs_of_pos hs_pos]
    exact pow_lt_pow_left₀ hs (abs_nonneg k) two_ne_zero
  rw [unboundedDtNSymbol_of_gt hk_lt, Complex.ofReal_sub]

/-- **High-frequency symbol convergence as $s \to -\infty$:** for $L > 0$ and $k \in \mathbb{R}$,
$\lim_{s \to -\infty} (\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s)) = 0$. -/
theorem tendsto_cavityDtNSymbol_sub_unboundedDtNSymbol_atBot {L : ℝ} (hL : 0 < L) (k : ℝ) :
    Tendsto (fun s : ℝ ↦ (cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s) atBot (𝓝 0) := by
  refine ((tendsto_cavityDtNSymbol_sub_unboundedDtNSymbol_atTop hL k).comp
    tendsto_neg_atBot_atTop).congr fun s ↦ ?_
  dsimp only [Function.comp_apply]; rw [cavityDtNSymbol_neg_right, unboundedDtNSymbol_neg_right]

/-- In the propagating regime $s^2 < k^2$, `unboundedDtNSymbol k s` has zero real part. -/
theorem re_unboundedDtNSymbol_of_lt {k s : ℝ} (hs : s ^ 2 < k ^ 2) :
    (unboundedDtNSymbol k s).re = 0 := by rw [unboundedDtNSymbol_of_lt hs]; simp

/-- In the propagating regime $s^2 < k^2$, the imaginary part of `unboundedDtNSymbol k s` equals
$-\sqrt{k^2 - s^2}$. -/
theorem im_unboundedDtNSymbol_of_lt {k s : ℝ} (hs : s ^ 2 < k ^ 2) :
    (unboundedDtNSymbol k s).im = -Real.sqrt (k ^ 2 - s ^ 2) := by
  rw [unboundedDtNSymbol_of_lt hs]; simp

/-- In the propagating regime $s^2 < k^2$, `unboundedDtNSymbol k s` has strictly negative imaginary
part. -/
theorem im_unboundedDtNSymbol_neg_of_lt {k s : ℝ} (hs : s ^ 2 < k ^ 2) :
    (unboundedDtNSymbol k s).im < 0 := by
  rw [im_unboundedDtNSymbol_of_lt hs]; exact neg_neg_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr hs))

/-- **Propagating-mode codomain mismatch lower bound:** for $s^2 < k^2$ and all $L \in \mathbb{R}$,
$\sqrt{k^2 - s^2} \le |\lambda^{\mathrm{c,dtn}}(L, k, s) - \lambda^{\mathrm{u,dtn}}(k, s)|$. -/
theorem sqrt_le_norm_cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt {k s : ℝ} (L : ℝ)
    (hs : s ^ 2 < k ^ 2) :
    Real.sqrt (k ^ 2 - s ^ 2) ≤ ‖(cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s‖ := by
  have him : ((cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s).im =
      Real.sqrt (k ^ 2 - s ^ 2) := by
    rw [Complex.sub_im, Complex.ofReal_im, im_unboundedDtNSymbol_of_lt hs, zero_sub, neg_neg]
  calc Real.sqrt (k ^ 2 - s ^ 2)
      = |((cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s).im| := by
        rw [him, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ‖(cavityDtNSymbol L k s : ℂ) - unboundedDtNSymbol k s‖ := Complex.abs_im_le_norm _

/-- For $s^2 < k^2$ and every $L \in \mathbb{R}$, the real cavity DtN symbol and purely imaginary
unbounded DtN symbol are strictly distinct. -/
theorem cavityDtNSymbol_ne_unboundedDtNSymbol_of_lt {k s : ℝ} (L : ℝ) (hs : s ^ 2 < k ^ 2) :
    (cavityDtNSymbol L k s : ℂ) ≠ unboundedDtNSymbol k s := by
  intro heq
  have hle := sqrt_le_norm_cavityDtNSymbol_sub_unboundedDtNSymbol_of_lt L hs
  rw [heq, sub_self, norm_zero] at hle
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr hs)]

end UnboundedDtN

/-! ### 2. Best convergence radius of the unbounded DtN operator in a cavity -/

section UnboundedConvergenceRadius

/-- Non-overlapping Fourier Schwarz convergence radius $|\rho(s)| = \sqrt{|\rho^2(s)|}$ associated
with transmission symbols $\lambda_{01}, \lambda_{10} \in \mathbb{C}$. -/
def schwarzConvRadius (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : ℝ :=
  Real.sqrt ‖schwarzConvFactorSq ℓ t k s lam01 lam10‖

/-- Definitional expansion of `Papers.arxiv_2205_06518.schwarzConvRadius`. -/
theorem schwarzConvRadius_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    schwarzConvRadius ℓ t k s lam01 lam10 =
      Real.sqrt ‖schwarzConvFactorSq ℓ t k s lam01 lam10‖ := rfl

/-- Nonnegativity of `schwarzConvRadius`. -/
theorem schwarzConvRadius_nonneg (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    0 ≤ schwarzConvRadius ℓ t k s lam01 lam10 := Real.sqrt_nonneg _

@[simp, grind =] theorem schwarzConvRadius_sq (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    schwarzConvRadius ℓ t k s lam01 lam10 ^ 2 = ‖schwarzConvFactorSq ℓ t k s lam01 lam10‖ :=
  Real.sq_sqrt (norm_nonneg _)

@[simp] theorem schwarzConvRadius_cavityDtNSymbol01 (ℓ t k s : ℝ) (lam10 : ℂ) :
    schwarzConvRadius ℓ t k s (cavityDtNSymbol01 ℓ t k s) lam10 = 0 := by
  rw [schwarzConvRadius_def, schwarzConvFactorSq_cavityDtNSymbol01, norm_zero, Real.sqrt_zero]

@[simp] theorem schwarzConvRadius_cavityDtNSymbol10 (ℓ t k s : ℝ) (lam01 : ℂ) :
    schwarzConvRadius ℓ t k s lam01 (cavityDtNSymbol10 ℓ t k s) = 0 := by
  rw [schwarzConvRadius_def, schwarzConvFactorSq_cavityDtNSymbol10, norm_zero, Real.sqrt_zero]

/-- Squared Fourier Schwarz convergence factor $\rho^2(s)$ in a rectangular cavity when both
interfaces use the unbounded DtN symbol $\lambda^{\mathrm{u,dtn}}(k, s)$. -/
def unboundedInCavityConvFactorSq (ℓ t k s : ℝ) : ℂ :=
  schwarzConvFactorSq ℓ t k s (unboundedDtNSymbol k s) (unboundedDtNSymbol k s)

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedInCavityConvFactorSq`. -/
theorem unboundedInCavityConvFactorSq_def (ℓ t k s : ℝ) :
    unboundedInCavityConvFactorSq ℓ t k s =
      schwarzConvFactorSq ℓ t k s (unboundedDtNSymbol k s) (unboundedDtNSymbol k s) := rfl

/-- Fourier Schwarz convergence radius $|\rho(s)|$ in a rectangular cavity when both interfaces use
the unbounded DtN symbol $\lambda^{\mathrm{u,dtn}}(k, s)$. -/
def unboundedInCavityConvRadius (ℓ t k s : ℝ) : ℝ :=
  schwarzConvRadius ℓ t k s (unboundedDtNSymbol k s) (unboundedDtNSymbol k s)

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedInCavityConvRadius`. -/
theorem unboundedInCavityConvRadius_def (ℓ t k s : ℝ) :
    unboundedInCavityConvRadius ℓ t k s =
      schwarzConvRadius ℓ t k s (unboundedDtNSymbol k s) (unboundedDtNSymbol k s) := rfl

/-- Square-root-of-norm characterization of `unboundedInCavityConvRadius`. -/
theorem unboundedInCavityConvRadius_eq_sqrt_norm (ℓ t k s : ℝ) :
    unboundedInCavityConvRadius ℓ t k s =
      Real.sqrt ‖unboundedInCavityConvFactorSq ℓ t k s‖ := rfl

/-- Nonnegativity of `unboundedInCavityConvRadius`. -/
theorem unboundedInCavityConvRadius_nonneg (ℓ t k s : ℝ) :
    0 ≤ unboundedInCavityConvRadius ℓ t k s := schwarzConvRadius_nonneg ℓ t k s _ _

@[simp, grind =] theorem unboundedInCavityConvRadius_sq (ℓ t k s : ℝ) :
    unboundedInCavityConvRadius ℓ t k s ^ 2 = ‖unboundedInCavityConvFactorSq ℓ t k s‖ :=
  schwarzConvRadius_sq ℓ t k s _ _

private lemma I_sub_ofReal_ne_zero (c : ℝ) : Complex.I - (c : ℂ) ≠ 0 := by
  intro h; have him := congrArg Complex.im h; simp at him

private lemma norm_I_add_ofReal_eq_norm_I_sub_ofReal (c : ℝ) :
    ‖Complex.I + (c : ℂ)‖ = ‖Complex.I - (c : ℂ)‖ := by
  have hconj : Complex.I + (c : ℂ) = -(starRingEnd ℂ (Complex.I - (c : ℂ))) := by
    simp [map_sub, Complex.conj_ofReal]; ring
  rw [hconj, norm_neg, RCLike.norm_conj]

/-- Exact propagating-branch formula for `unboundedInCavityConvFactorSq ℓ t k s` ($s^2 < k^2$):
$\frac{i + \cot(\ell_{10}\sqrt{k^2 - s^2})}{i - \cot(\ell_{01}\sqrt{k^2 - s^2})}
 \frac{i + \cot(\ell_{01}\sqrt{k^2 - s^2})}{i - \cot(\ell_{10}\sqrt{k^2 - s^2})}$. -/
theorem unboundedInCavityConvFactorSq_of_lt {k s : ℝ} (ℓ t : ℝ) (hs : s ^ 2 < k ^ 2) :
    unboundedInCavityConvFactorSq ℓ t k s =
      ((Complex.I + ↑(Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))) /
        (Complex.I - ↑(Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))))) *
      ((Complex.I + ↑(Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))) /
        (Complex.I - ↑(Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))))) := by
  let β := Real.sqrt (k ^ 2 - s ^ 2)
  have hβ : (-(β : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne')
  rw [unboundedInCavityConvFactorSq_def, schwarzConvFactorSq_def, cavityDtNSymbol01_def,
    cavityDtNSymbol10_def, unboundedDtNSymbol_of_lt hs, cavityDtNSymbol_of_lt hs,
    cavityDtNSymbol_of_lt hs]
  have hn : ∀ L : ℝ, -Complex.I * (β : ℂ) - ↑(β * Real.cot (L * β)) =
      (-(β : ℂ)) * (Complex.I + ↑(Real.cot (L * β))) := fun L ↦ by push_cast; ring
  have hd : ∀ L : ℝ, -Complex.I * (β : ℂ) + ↑(β * Real.cot (L * β)) =
      (-(β : ℂ)) * (Complex.I - ↑(Real.cot (L * β))) := fun L ↦ by push_cast; ring
  rw [hn, hd, hn, hd, mul_div_mul_left _ _ hβ, mul_div_mul_left _ _ hβ]

/-- For $s^2 < k^2$, `unboundedInCavityConvFactorSq ℓ t k s` equals the complex conjugate of
$\frac{i - \cot(\ell_{10}\sqrt{k^2 - s^2})}{i + \cot(\ell_{01}\sqrt{k^2 - s^2})}
 \frac{i - \cot(\ell_{01}\sqrt{k^2 - s^2})}{i + \cot(\ell_{10}\sqrt{k^2 - s^2})}$. -/
theorem unboundedInCavityConvFactorSq_eq_conj_printed_of_lt {k s : ℝ} (ℓ t : ℝ)
    (hs : s ^ 2 < k ^ 2) :
    unboundedInCavityConvFactorSq ℓ t k s =
      starRingEnd ℂ
        (((Complex.I - ↑(Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))) /
          (Complex.I + ↑(Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))))) *
        ((Complex.I - ↑(Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))) /
          (Complex.I + ↑(Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))))) := by
  rw [unboundedInCavityConvFactorSq_of_lt ℓ t hs, map_mul, map_div₀, map_div₀]
  have hc1 : ∀ c : ℝ, starRingEnd ℂ (Complex.I - (c : ℂ)) = -(Complex.I + (c : ℂ)) := fun c ↦ by
    simp [map_sub, Complex.conj_ofReal]; ring
  have hc2 : ∀ c : ℝ, starRingEnd ℂ (Complex.I + (c : ℂ)) = -(Complex.I - (c : ℂ)) := fun c ↦ by
    simp [map_add, Complex.conj_ofReal]; ring
  rw [hc1, hc2, hc1, hc2, neg_div_neg_eq, neg_div_neg_eq]

/-- Concrete witness for the Section 6.2 propagating-branch conjugation discrepancy: on $\ell = 2$,
$h = 1$, $t = 1/2$, $s = \pi \in \mathbb{S}$, and $k = \sqrt{37/36}\,\pi$, all global and subdomain
Dirichlet non-resonance assumptions hold with $s^2 < k^2$, while
`unboundedInCavityConvFactorSq ℓ t k s` differs strictly from its unconjugated counterpart. -/
theorem unboundedInCavityConvFactorSq_ne_printed_propagating_witness :
    let ℓ : ℝ := 2; let h : ℝ := 1; let t : ℝ := 1 / 2
    let k : ℝ := Real.sqrt (37 / 36) * Real.pi; let s : ℝ := Real.pi
    0 < ℓ ∧ 0 < h ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < k ∧
      IsNonResonantWavenumber ℓ h k ∧ s ∈ fourierFreqSet h ∧ s ^ 2 < k ^ 2 ∧
      IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s ∧
      IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s ∧
      unboundedInCavityConvFactorSq ℓ t k s ≠
        ((Complex.I - ↑(Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))) /
          (Complex.I + ↑(Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))))) *
        ((Complex.I - ↑(Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2)))) /
          (Complex.I + ↑(Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))))) := by
  intro ℓ h t k s
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_sq : k ^ 2 = 37 / 36 * Real.pi ^ 2 := by
    dsimp only [k]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlt : s ^ 2 < k ^ 2 := by dsimp only [s]; rw [hk_sq]; nlinarith [sq_pos_of_pos hpi_pos]
  have hβ : Real.sqrt (k ^ 2 - s ^ 2) = Real.pi / 6 := by
    have hdiff : k ^ 2 - s ^ 2 = (Real.pi / 6) ^ 2 := by dsimp only [s]; rw [hk_sq]; ring
    rw [hdiff, Real.sqrt_sq (by positivity)]
  have hl01 : subdomainLen01 ℓ t = 1 := by rw [subdomainLen01_def]; norm_num [ℓ, t]
  have hl10 : subdomainLen10 ℓ t = 1 := by rw [subdomainLen10_def]; norm_num [ℓ, t]
  have hsin_pi6 : Real.sin (1 * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0 := by
    rw [hβ, one_mul, Real.sin_pi_div_six]; norm_num
  have hnonres : IsNonResonantWavenumber ℓ h k := by
    rw [isNonResonantWavenumber_iff]; intro mx my
    rw [cavityEigenvalue_def, hk_sq]; dsimp only [ℓ, h]
    have hmx : (1 : ℝ) ≤ ((mx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos mx
    have hmy : (1 : ℝ) ≤ ((my + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos my
    have hx_ge : (Real.pi / 2) ^ 2 ≤ (((mx + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 := by
      have h1 : Real.pi / 2 ≤ ((mx + 1 : ℕ) : ℝ) * Real.pi / 2 := by nlinarith
      nlinarith
    have hy_ge : Real.pi ^ 2 ≤ (((my + 1 : ℕ) : ℝ) * Real.pi / 1) ^ 2 := by
      have h1 : Real.pi ≤ ((my + 1 : ℕ) : ℝ) * Real.pi / 1 := by nlinarith
      nlinarith
    nlinarith [sq_pos_of_pos hpi_pos]
  have hs_freq : s ∈ fourierFreqSet h := by
    rw [mem_fourierFreqSet_iff]; refine ⟨1, Nat.one_pos, ?_⟩
    rw [fourierModeFreq_def]; dsimp only [s, h]; ring
  have hres01 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s := by
    rw [hl01, isSubdomainDirichletNonResonant_iff]; exact ⟨zero_lt_one, fun _ ↦ hsin_pi6⟩
  have hres10 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s := by
    rw [hl10, isSubdomainDirichletNonResonant_iff]; exact ⟨zero_lt_one, fun _ ↦ hsin_pi6⟩
  refine ⟨by norm_num [ℓ], by norm_num [h], ⟨by norm_num [t], by norm_num [t]⟩,
    by dsimp only [k]; positivity, hnonres, hs_freq, hlt, hres01, hres10, ?_⟩
  have hcot : Real.cot (Real.pi / 6) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  rw [unboundedInCavityConvFactorSq_eq_conj_printed_of_lt ℓ t hlt, hl01, hl10, hβ, one_mul, hcot]
  intro heq
  let r3 : ℂ := Complex.ofReal (Real.sqrt 3)
  have hsq3 : r3 ^ 2 = 3 := by
    dsimp only [r3]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden_ne : Complex.I + r3 ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [r3] at him
  have hval : (Complex.I - r3) / (Complex.I + r3) = (-1 + r3 * Complex.I) / 2 := by
    rw [div_eq_iff hden_ne]; symm
    calc (-1 + r3 * Complex.I) / 2 * (Complex.I + r3)
        = (r3 * (Complex.I ^ 2 + 1) + Complex.I * (r3 ^ 2 - 3)) / 2 + (Complex.I - r3) := by ring
      _ = Complex.I - r3 := by rw [Complex.I_sq, hsq3]; ring
  have hprod : ((-1 + r3 * Complex.I) / 2) * ((-1 + r3 * Complex.I) / 2) =
      (-1 - r3 * Complex.I) / 2 := by
    calc ((-1 + r3 * Complex.I) / 2) * ((-1 + r3 * Complex.I) / 2)
        = (1 + r3 ^ 2 * Complex.I ^ 2 - 2 * r3 * Complex.I) / 4 := by ring
      _ = (-1 - r3 * Complex.I) / 2 := by rw [hsq3, Complex.I_sq]; ring
  change starRingEnd ℂ (((Complex.I - r3) / (Complex.I + r3)) *
      ((Complex.I - r3) / (Complex.I + r3))) =
    ((Complex.I - r3) / (Complex.I + r3)) * ((Complex.I - r3) / (Complex.I + r3)) at heq
  rw [hval, hprod] at heq
  have him := congrArg Complex.im heq
  simp only [r3, Complex.conj_im, Complex.div_ofNat_im, Complex.sub_im, Complex.neg_im,
    Complex.one_im, neg_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_sub] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Exact cutoff-branch evaluation `unboundedInCavityConvFactorSq ℓ t k s = 1` ($s^2 = k^2$) for
nonzero subdomain widths $\ell_{01} \neq 0$ and $\ell_{10} \neq 0$. -/
theorem unboundedInCavityConvFactorSq_of_eq {ℓ t k s : ℝ}
    (h01 : subdomainLen01 ℓ t ≠ 0) (h10 : subdomainLen10 ℓ t ≠ 0) (hs : s ^ 2 = k ^ 2) :
    unboundedInCavityConvFactorSq ℓ t k s = 1 := by
  have h01C : (subdomainLen01 ℓ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h01
  have h10C : (subdomainLen10 ℓ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h10
  rw [unboundedInCavityConvFactorSq_def, schwarzConvFactorSq_def, cavityDtNSymbol01_def,
    cavityDtNSymbol10_def, unboundedDtNSymbol_of_eq hs, cavityDtNSymbol_of_eq hs,
    cavityDtNSymbol_of_eq hs]
  push_cast; field_simp [h01C, h10C]; ring

/-- Exact evanescent-branch hyperbolic cotangent formula for `unboundedInCavityConvFactorSq ℓ t k s`
($s^2 > k^2$):
$\frac{1 - \coth(\ell_{10}\sqrt{s^2 - k^2})}{1 + \coth(\ell_{01}\sqrt{s^2 - k^2})}
 \frac{1 - \coth(\ell_{01}\sqrt{s^2 - k^2})}{1 + \coth(\ell_{10}\sqrt{s^2 - k^2})}$. -/
theorem unboundedInCavityConvFactorSq_of_gt {k s : ℝ} (ℓ t : ℝ) (hs : k ^ 2 < s ^ 2) :
    unboundedInCavityConvFactorSq ℓ t k s =
      ((1 - ↑(Real.coth (subdomainLen10 ℓ t * Real.sqrt (s ^ 2 - k ^ 2)))) /
        (1 + ↑(Real.coth (subdomainLen01 ℓ t * Real.sqrt (s ^ 2 - k ^ 2))))) *
      ((1 - ↑(Real.coth (subdomainLen01 ℓ t * Real.sqrt (s ^ 2 - k ^ 2)))) /
        (1 + ↑(Real.coth (subdomainLen10 ℓ t * Real.sqrt (s ^ 2 - k ^ 2))))) := by
  let α := Real.sqrt (s ^ 2 - k ^ 2)
  have hα : (α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'
  rw [unboundedInCavityConvFactorSq_def, schwarzConvFactorSq_def, cavityDtNSymbol01_def,
    cavityDtNSymbol10_def, unboundedDtNSymbol_of_gt hs, cavityDtNSymbol_of_gt hs,
    cavityDtNSymbol_of_gt hs]
  have hn : ∀ L : ℝ, (α : ℂ) - ↑(α * Real.coth (L * α)) =
      (α : ℂ) * (1 - ↑(Real.coth (L * α))) := fun L ↦ by push_cast; ring
  have hd : ∀ L : ℝ, (α : ℂ) + ↑(α * Real.coth (L * α)) =
      (α : ℂ) * (1 + ↑(Real.coth (L * α))) := fun L ↦ by push_cast; ring
  rw [hn, hd, hn, hd, mul_div_mul_left _ _ hα, mul_div_mul_left _ _ hα]

private lemma one_sub_coth_div_one_add_coth {x : ℝ} (hx : x ≠ 0) :
    (1 - Real.coth x) / (1 + Real.coth x) = -Real.exp (-2 * x) := by
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hsum : Real.sinh x + Real.cosh x = Real.exp x := by rw [add_comm, Real.cosh_add_sinh]
  have hdiff : Real.sinh x - Real.cosh x = -Real.exp (-x) := by
    linear_combination -(Real.cosh_sub_sinh x)
  rw [Real.coth_def]
  have hsimp : (1 - Real.cosh x / Real.sinh x) / (1 + Real.cosh x / Real.sinh x) =
      (Real.sinh x - Real.cosh x) / (Real.sinh x + Real.cosh x) := by field_simp [hsh]
  rw [hsimp, hdiff, hsum, div_eq_iff (Real.exp_pos x).ne', neg_mul, ← Real.exp_add]; congr 2; ring

/-- Closed-form exponential identity for `unboundedInCavityConvFactorSq ℓ t k s` in the evanescent
regime ($s^2 > k^2$, $\ell_{01} \neq 0$, $\ell_{10} \neq 0$):
$\rho^2(s) = \exp(-2(\ell_{01} + \ell_{10})\sqrt{s^2 - k^2})$. -/
theorem unboundedInCavityConvFactorSq_eq_exp_of_gt {ℓ t k s : ℝ}
    (h01 : subdomainLen01 ℓ t ≠ 0) (h10 : subdomainLen10 ℓ t ≠ 0) (hs : k ^ 2 < s ^ 2) :
    unboundedInCavityConvFactorSq ℓ t k s =
      Complex.ofReal (Real.exp
        (-2 * (subdomainLen01 ℓ t + subdomainLen10 ℓ t) * Real.sqrt (s ^ 2 - k ^ 2))) := by
  let α := Real.sqrt (s ^ 2 - k ^ 2)
  have hα : α ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'
  rw [unboundedInCavityConvFactorSq_of_gt ℓ t hs]
  have hswap : ∀ a b c d : ℂ, (a / b) * (c / d) = (a / d) * (c / b) := fun a b c d ↦ by
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm b d]
  rw [hswap]
  have hr : ∀ {L : ℝ}, L ≠ 0 →
      ((1 : ℂ) - ↑(Real.coth (L * α))) / ((1 : ℂ) + ↑(Real.coth (L * α))) =
        Complex.ofReal (-Real.exp (-2 * (L * α))) := fun hL ↦ by
    rw [← one_sub_coth_div_one_add_coth (mul_ne_zero hL hα)]; push_cast; rfl
  rw [hr h10, hr h01, ← Complex.ofReal_mul, neg_mul_neg, ← Real.exp_add]; congr 2; ring

/-- Closed-form exponential identity for `unboundedInCavityConvFactorSq ℓ t k s` in the evanescent
regime $s^2 > k^2$ on any nondegenerate two-subdomain partition ($\ell > 0$, $t \in (0, 1)$). -/
theorem unboundedInCavityConvFactorSq_eq_exp_neg_two_mul_len_of_gt {ℓ t k s : ℝ} (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : k ^ 2 < s ^ 2) :
    unboundedInCavityConvFactorSq ℓ t k s =
      Complex.ofReal (Real.exp (-2 * ℓ * Real.sqrt (s ^ 2 - k ^ 2))) := by
  have h01 : subdomainLen01 ℓ t ≠ 0 := by
    rw [subdomainLen01_def]; exact mul_ne_zero ht.1.ne' hℓ.ne'
  have h10 : subdomainLen10 ℓ t ≠ 0 := by
    rw [subdomainLen10_def]; exact mul_ne_zero (sub_pos.mpr ht.2).ne' hℓ.ne'
  rw [unboundedInCavityConvFactorSq_eq_exp_of_gt h01 h10 hs, subdomainLen01_add_subdomainLen10]

/-- In the propagating regime $s^2 < k^2$, the convergence radius `unboundedInCavityConvRadius`
equals $1$ unconditionally. -/
theorem unboundedInCavityConvRadius_of_lt {k s : ℝ} (ℓ t : ℝ) (hs : s ^ 2 < k ^ 2) :
    unboundedInCavityConvRadius ℓ t k s = 1 := by
  let c01 := Real.cot (subdomainLen01 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))
  let c10 := Real.cot (subdomainLen10 ℓ t * Real.sqrt (k ^ 2 - s ^ 2))
  have hd01 : ‖Complex.I - (c01 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (I_sub_ofReal_ne_zero c01)
  have hd10 : ‖Complex.I - (c10 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (I_sub_ofReal_ne_zero c10)
  rw [unboundedInCavityConvRadius_eq_sqrt_norm, unboundedInCavityConvFactorSq_of_lt ℓ t hs]
  change Real.sqrt ‖((Complex.I + (c10 : ℂ)) / (Complex.I - (c01 : ℂ))) *
      ((Complex.I + (c01 : ℂ)) / (Complex.I - (c10 : ℂ)))‖ = 1
  rw [norm_mul, norm_div, norm_div, norm_I_add_ofReal_eq_norm_I_sub_ofReal c10,
    norm_I_add_ofReal_eq_norm_I_sub_ofReal c01]
  have h1 : (‖Complex.I - (c10 : ℂ)‖ / ‖Complex.I - (c01 : ℂ)‖) *
      (‖Complex.I - (c01 : ℂ)‖ / ‖Complex.I - (c10 : ℂ)‖) = 1 := by field_simp [hd01, hd10]
  rw [h1, Real.sqrt_one]

/-- Across the propagating and cutoff regimes $s^2 \le k^2$ (with $\ell_{01} \neq 0$ and
$\ell_{10} \neq 0$), `unboundedInCavityConvRadius ℓ t k s = 1`. -/
theorem unboundedInCavityConvRadius_of_le {ℓ t k s : ℝ}
    (h01 : subdomainLen01 ℓ t ≠ 0) (h10 : subdomainLen10 ℓ t ≠ 0) (hs : s ^ 2 ≤ k ^ 2) :
    unboundedInCavityConvRadius ℓ t k s = 1 := by
  rcases eq_or_lt_of_le hs with heq | hlt
  · rw [unboundedInCavityConvRadius_eq_sqrt_norm,
      unboundedInCavityConvFactorSq_of_eq h01 h10 heq, norm_one, Real.sqrt_one]
  · exact unboundedInCavityConvRadius_of_lt ℓ t hlt

/-- In the evanescent regime $s^2 > k^2$ (with $\ell_{01} \neq 0$ and $\ell_{10} \neq 0$),
`unboundedInCavityConvRadius ℓ t k s = exp(-(\ell_{01} + \ell_{10})\sqrt{s^2 - k^2})`. -/
theorem unboundedInCavityConvRadius_of_gt {ℓ t k s : ℝ}
    (h01 : subdomainLen01 ℓ t ≠ 0) (h10 : subdomainLen10 ℓ t ≠ 0) (hs : k ^ 2 < s ^ 2) :
    unboundedInCavityConvRadius ℓ t k s =
      Real.exp (-(subdomainLen01 ℓ t + subdomainLen10 ℓ t) * Real.sqrt (s ^ 2 - k ^ 2)) := by
  have hsq : Real.exp (-2 * (subdomainLen01 ℓ t + subdomainLen10 ℓ t) * Real.sqrt (s ^ 2 - k ^ 2)) =
      Real.exp (-(subdomainLen01 ℓ t + subdomainLen10 ℓ t) * Real.sqrt (s ^ 2 - k ^ 2)) ^ 2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
  rw [unboundedInCavityConvRadius_eq_sqrt_norm,
    unboundedInCavityConvFactorSq_eq_exp_of_gt h01 h10 hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- **Exact piecewise convergence radius of the unbounded DtN operator in a rectangular cavity:**
for $\ell > 0$ and $t \in (0, 1)$, $|\rho(s)| = 1$ if $s^2 \le k^2$ and
$|\rho(s)| = \exp(-\ell\sqrt{s^2 - k^2})$ if $s^2 > k^2$. -/
theorem unboundedInCavityConvRadius_eq_ite {ℓ t k s : ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    unboundedInCavityConvRadius ℓ t k s =
      if s ^ 2 ≤ k ^ 2 then 1 else Real.exp (-ℓ * Real.sqrt (s ^ 2 - k ^ 2)) := by
  have h01 : subdomainLen01 ℓ t ≠ 0 := by
    rw [subdomainLen01_def]; exact mul_ne_zero ht.1.ne' hℓ.ne'
  have h10 : subdomainLen10 ℓ t ≠ 0 := by
    rw [subdomainLen10_def]; exact mul_ne_zero (sub_pos.mpr ht.2).ne' hℓ.ne'
  split_ifs with hs
  · exact unboundedInCavityConvRadius_of_le h01 h10 hs
  · rw [unboundedInCavityConvRadius_of_gt h01 h10 (lt_of_not_ge hs),
      subdomainLen01_add_subdomainLen10]

/-- Strict evanescent contraction $0 < |\rho(s)| < 1$ of `unboundedInCavityConvRadius` for
$\ell > 0$, $t \in (0, 1)$, and $s^2 > k^2$. -/
theorem unboundedInCavityConvRadius_pos_and_lt_one_of_gt {ℓ t k s : ℝ} (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : k ^ 2 < s ^ 2) :
    0 < unboundedInCavityConvRadius ℓ t k s ∧ unboundedInCavityConvRadius ℓ t k s < 1 := by
  rw [unboundedInCavityConvRadius_eq_ite hℓ ht, ite_eq_right hs.not_ge]
  have hneg : -ℓ * Real.sqrt (s ^ 2 - k ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hℓ) (Real.sqrt_pos.mpr (sub_pos.mpr hs))
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg⟩

end UnboundedConvergenceRadius

/-! ### 3. Particular case of the Després unbounded order-0 operator -/

section UnboundedOrderZero

/-- Fourier symbol $\lambda^{\mathrm{u,oo0}}(k) = -i k$ of the Després zeroth-order radiation
transmission condition. -/
def unboundedOO0Symbol (k : ℝ) : ℂ := -Complex.I * (k : ℂ)

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedOO0Symbol`. -/
theorem unboundedOO0Symbol_def (k : ℝ) : unboundedOO0Symbol k = -Complex.I * (k : ℂ) := rfl

/-- At normal incidence ($s = 0$) and $k \ge 0$, `unboundedDtNSymbol k 0` coincides with
`unboundedOO0Symbol k`. -/
theorem unboundedDtNSymbol_zero_of_nonneg {k : ℝ} (hk : 0 ≤ k) :
    unboundedDtNSymbol k 0 = unboundedOO0Symbol k := by
  rcases eq_or_lt_of_le hk with rfl | hpos
  · rw [unboundedDtNSymbol_of_eq rfl, unboundedOO0Symbol_def]; simp
  · rw [unboundedDtNSymbol_of_lt (by simpa using sq_pos_of_pos hpos : (0 : ℝ) ^ 2 < k ^ 2),
      unboundedOO0Symbol_def]; simp [Real.sqrt_sq hk]

/-- Local zeroth-order unbounded transmission operator $\mathcal{S}^{\mathrm{u,oo0}} = -i k I$
on $\mathbb{R} \to \mathbb{C}$. -/
def unboundedOO0Op (k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) := unboundedOO0Symbol k • LinearMap.id

/-- Definitional expansion of `Papers.arxiv_2205_06518.unboundedOO0Op`. -/
theorem unboundedOO0Op_def (k : ℝ) : unboundedOO0Op k = unboundedOO0Symbol k • LinearMap.id := rfl

@[simp, grind =] theorem unboundedOO0Op_apply (k : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    unboundedOO0Op k f y = unboundedOO0Symbol k * f y := rfl

/-- Action of `unboundedOO0Op k` on a transverse sine profile $y \mapsto \sin(s y)$. -/
theorem unboundedOO0Op_sine (k s : ℝ) :
    unboundedOO0Op k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ unboundedOO0Symbol k * Complex.ofReal (Real.sin (s * y)) := rfl

/-- On admissible transverse sine modes $s \in \mathbb{S}$ ($h > 0$), `sineSymbolOp` applied to the
constant symbol `unboundedOO0Symbol k` agrees with `unboundedOO0Op k`. -/
theorem sineSymbolOp_unboundedOO0Symbol_sine {h : ℝ} (hh : 0 < h) (k : ℝ) {s : ℝ}
    (hs : s ∈ fourierFreqSet h) :
    sineSymbolOp h (fun _ ↦ unboundedOO0Symbol k) (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      unboundedOO0Op k (fun y ↦ Complex.ofReal (Real.sin (s * y))) :=
  sineSymbolOp_sine hh _ hs

/-- Non-vanishing of `-i k + d` for every nonzero real wavenumber $k \neq 0$ and real DtN value
$d \in \mathbb{R}$ (ensuring well-posedness of the Després Schwarz denominators). -/
theorem unboundedOO0Symbol_add_ofReal_ne_zero {k : ℝ} (hk : k ≠ 0) (d : ℝ) :
    unboundedOO0Symbol k + (d : ℂ) ≠ 0 := by
  intro h0; have him := congrArg Complex.im h0; rw [unboundedOO0Symbol_def] at him; simp [hk] at him

/-- **Unit modulus of $\rho^2(s)$ for the Després order-0 operator:** for every $k \neq 0$ and all
$\ell, t, s \in \mathbb{R}$, $|\rho^2(s)| = 1$ when $\lambda_{01} = \lambda_{10} = -i k$. -/
theorem norm_schwarzConvFactorSq_unboundedOO0Symbol {k : ℝ} (hk : k ≠ 0) (ℓ t s : ℝ) :
    ‖schwarzConvFactorSq ℓ t k s (unboundedOO0Symbol k) (unboundedOO0Symbol k)‖ = 1 := by
  let d01 := cavityDtNSymbol01 ℓ t k s
  let d10 := cavityDtNSymbol10 ℓ t k s
  have hnorm_eq : ∀ d : ℝ,
      ‖unboundedOO0Symbol k - (d : ℂ)‖ = ‖unboundedOO0Symbol k + (d : ℂ)‖ := fun d ↦ by
    have hconj : unboundedOO0Symbol k - (d : ℂ) =
        -(starRingEnd ℂ (unboundedOO0Symbol k + (d : ℂ))) := by
      rw [unboundedOO0Symbol_def]; simp [map_add, Complex.conj_ofReal]; ring
    rw [hconj, norm_neg, RCLike.norm_conj]
  have hd01_ne : ‖unboundedOO0Symbol k + (d01 : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (unboundedOO0Symbol_add_ofReal_ne_zero hk d01)
  have hd10_ne : ‖unboundedOO0Symbol k + (d10 : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (unboundedOO0Symbol_add_ofReal_ne_zero hk d10)
  rw [schwarzConvFactorSq_def]
  change ‖((unboundedOO0Symbol k - (d01 : ℂ)) / (unboundedOO0Symbol k + (d10 : ℂ))) *
      ((unboundedOO0Symbol k - (d10 : ℂ)) / (unboundedOO0Symbol k + (d01 : ℂ)))‖ = 1
  rw [norm_mul, norm_div, norm_div, hnorm_eq d01, hnorm_eq d10]; field_simp [hd01_ne, hd10_ne]

/-- **Universal unit convergence radius $|\rho(s)| = 1$ for the Després order-0 operator:** for
every $k \neq 0$ and all $\ell, t, s \in \mathbb{R}$,
`schwarzConvRadius ℓ t k s (unboundedOO0Symbol k) (unboundedOO0Symbol k) = 1`. -/
theorem schwarzConvRadius_unboundedOO0Symbol {k : ℝ} (hk : k ≠ 0) (ℓ t s : ℝ) :
    schwarzConvRadius ℓ t k s (unboundedOO0Symbol k) (unboundedOO0Symbol k) = 1 := by
  rw [schwarzConvRadius_def, norm_schwarzConvFactorSq_unboundedOO0Symbol hk ℓ t s, Real.sqrt_one]

end UnboundedOrderZero

end Papers.arxiv_2205_06518

end
