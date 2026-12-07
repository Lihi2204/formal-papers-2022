module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v3, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.MittagLeffler
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.PoleConvergence
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.Poles
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.Polynomials
public import Papers.arxiv_2205_06518.DirichletToNeumann

/-!
# Local Transmission Operators, Regularizations, and Pole-Count Estimates for Cavities

This module formalizes the local transmission operators, imaginary-shift and convex-mixed
regularizations, and minimum auxiliary-unknown estimates for the two-subdomain non-overlapping
Schwarz method in rectangular Helmholtz cavities from Section 4 of N. Marsic,
C. Geuzaine, and H. De Gersem, *Transmission operators for the non-overlapping Schwarz method for
solving Helmholtz problems in rectangular cavities* (`arXiv:2205.06518v3`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2205_06518.tangentialLaplacian`,
  `Papers.arxiv_2205_06518.tangentialLaplacian_sine`,
  `Papers.arxiv_2205_06518.add_tangentialLaplacian_div_sq_sine`,
  `Papers.arxiv_2205_06518.auxMode_eq_div_of_tangentialLaplacian_eq`: tangential interface
  operator
  $\partial_{yy}$ along $\Sigma_{ij}$, its eigenvalue $-s^2$ on transverse sine modes, and the
  auxiliary-variable resolvent bridge on $\mathbb{S}$.
* `Papers.arxiv_2205_06518.cavityOO0Symbol`, `Papers.arxiv_2205_06518.cavityOO0Symbol01`,
  `Papers.arxiv_2205_06518.cavityOO0Symbol10`, `Papers.arxiv_2205_06518.cavityOO0Op`,
  `Papers.arxiv_2205_06518.cavityOO0Op01`, `Papers.arxiv_2205_06518.cavityOO0Op10`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_zero`,
  `Papers.arxiv_2205_06518.exists_oo0_schwarzDenom_eq_zero_witness`,
  `Papers.arxiv_2205_06518.exists_oo0_schwarzDenom_sign_change_witness`: zeroth-order Taylor
  symbol
  $\lambda_{ij}^{\mathrm{c,oo0}} = k\cot(k\ell_{ji})$, local multiplication operator, exact $s = 0$
  agreement with $\lambda^{\mathrm{c,dtn}}$, and non-resonant cavity witnesses for $d_{01}(s) = 0$
  and propagating-regime sign changes.
* `Papers.arxiv_2205_06518.hasSum_cavityDtNSymbol_mittagLeffler`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_eq_mittagLeffler_tsum`,
  `Papers.arxiv_2205_06518.cavityMLSymbol`,
  `Papers.arxiv_2205_06518.cavityMLSymbol01`, `Papers.arxiv_2205_06518.cavityMLSymbol10`,
  `Papers.arxiv_2205_06518.cavityMLOp`, `Papers.arxiv_2205_06518.cavityMLOp01`,
  `Papers.arxiv_2205_06518.cavityMLOp10`,
  `Papers.arxiv_2205_06518.cavityMLSymbol_of_sq_eq`,
  `Papers.arxiv_2205_06518.tendsto_cavityMLSymbol`,
  `Papers.arxiv_2205_06518.cavityMLOp_eq_of_auxModes`: Mittag-Leffler series of
  $\lambda^{\mathrm{c,dtn}}$
  across all three regimes, $N$-term truncated symbol and operator, cutoff exactness, pointwise
  convergence, and auxiliary-field differential realization.
* `Papers.arxiv_2205_06518.padeCotA`, `Papers.arxiv_2205_06518.padeCotB`,
  `Papers.arxiv_2205_06518.padeCotA_two_mul_div_padeCotB_two_mul`,
  `Papers.arxiv_2205_06518.exists_real_ne_partialFractions_padeCotA_one`,
  `Papers.arxiv_2205_06518.not_exists_partialFractions_padeCotA_one`,
  `Papers.arxiv_2205_06518.cavityPadeSymbol`, `Papers.arxiv_2205_06518.cavityPadeSymbol01`,
  `Papers.arxiv_2205_06518.cavityPadeSymbol10`, `Papers.arxiv_2205_06518.cavityPadeOp`,
  `Papers.arxiv_2205_06518.cavityPadeOp01`, `Papers.arxiv_2205_06518.cavityPadeOp10`,
  `Papers.arxiv_2205_06518.cavityPadeSymbol_eq_eval_div`,
  `Papers.arxiv_2205_06518.cavityPadeSymbol_of_sq_eq`,
  `Papers.arxiv_2205_06518.tendsto_cavityPadeSymbol`,
  `Papers.arxiv_2205_06518.tendsto_sqrt_padeCotPoleNat_mul_pi`,
  `Papers.arxiv_2205_06518.cavityPadeOp_eq_of_auxModes`: Lambert polynomials $A_m(z), B_l(z)$,
  diagonal
  $[N/N]$ partial-fraction expansion, Table 1 evaluations and enclosures, Padé symbol and operator,
  cutoff exactness, three-regime pointwise convergence, pole convergence $\sqrt{\widetilde{B}_i(N)}
  \to (i + 1)\pi$, and auxiliary-field differential realization.
* `Papers.arxiv_2205_06518.regularizedSymbol`, `Papers.arxiv_2205_06518.regularizedOp`,
  `Papers.arxiv_2205_06518.abs_mul_le_norm_schwarzDenom_regularizedSymbol`,
  `Papers.arxiv_2205_06518.schwarzDenom_regularizedSymbol_ne_zero`,
  `Papers.arxiv_2205_06518.mixedSymbol`, `Papers.arxiv_2205_06518.mixedOp`,
  `Papers.arxiv_2205_06518.schwarzDenom_mixedSymbol_im`,
  `Papers.arxiv_2205_06518.schwarzDenom_mixedSymbol_ne_zero`:
  imaginary-shift regularization $\mathcal{S} + i\chi k$ and convex-mixed regularization
  $\varepsilon\mathcal{S}^{\mathrm{c}} + (1 - \varepsilon)\mathcal{S}^{\mathrm{u}}$ with
  unconditional nonvanishing of $d_{ij}(s)$ and zero-shift / unit-weight limits.
* `Papers.arxiv_2205_06518.wavelength`,
  `Papers.arxiv_2205_06518.pos_pole_iff_lt_two_mul_div_wavelength`,
  `Papers.arxiv_2205_06518.minPoleAuxTerms`, `Papers.arxiv_2205_06518.propagatingPoleFinset`,
  `Papers.arxiv_2205_06518.mem_propagatingPoleFinset_iff`,
  `Papers.arxiv_2205_06518.card_propagatingPoleFinset_eq`,
  `Papers.arxiv_2205_06518.card_propagatingPoleFinset_le_minPoleAuxTerms`: wavelength $\lambda_w =
  2\pi/k$,
  propagating-pole bound $0 < n < 2\ell_{ij}/\lambda_w$, ceiling estimate
  $N_{\min}^{\mathrm{pole}} = \lceil 2\ell_{ij}/\lambda_w \rceil$, and exact propagating-pole count.

## Source correspondence

* `\label{sec:tc}`, `\label{eq:dij}`
  (`ddm.tex:543–581`): `Papers.arxiv_2205_06518.cavityOO0Symbol`,
  `Papers.arxiv_2205_06518.cavityOO0Symbol01`,
  `Papers.arxiv_2205_06518.cavityOO0Symbol10`, `Papers.arxiv_2205_06518.cavityOO0Op`,
  `Papers.arxiv_2205_06518.cavityOO0Op01`, `Papers.arxiv_2205_06518.cavityOO0Op10`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_zero`,
  `Papers.arxiv_2205_06518.exists_oo0_schwarzDenom_eq_zero_witness`,
  `Papers.arxiv_2205_06518.exists_oo0_schwarzDenom_sign_change_witness`.
* `\label{eq:closed:ml:cot}`, `\label{eq:closed:ml:S}`
  (`ddm.tex:582–632`): `Real.mul_cot_mul_eq_inv_mul_one_add_two_tsum`,
  `Papers.arxiv_2205_06518.tangentialLaplacian`,
  `Papers.arxiv_2205_06518.hasSum_cavityDtNSymbol_mittagLeffler`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_eq_mittagLeffler_tsum`,
  `Papers.arxiv_2205_06518.cavityMLSymbol`,
  `Papers.arxiv_2205_06518.cavityMLOp`, `Papers.arxiv_2205_06518.tendsto_cavityMLSymbol`,
  `Papers.arxiv_2205_06518.cavityMLOp_eq_of_auxModes`.
* `\label{eq:closed:pade:cot:cfrac}`, `\label{eq:pade:ml:poles}`
  (`ddm.tex:633–830`): `Papers.arxiv_2205_06518.padeCotA`, `Papers.arxiv_2205_06518.padeCotB`,
  `Papers.arxiv_2205_06518.nums_lambertCotContFract_eq_padeCotA`,
  `Papers.arxiv_2205_06518.dens_lambertCotContFract_eq_padeCotB`,
  `Papers.arxiv_2205_06518.padeCotA_two_mul_div_padeCotB_two_mul`,
  `Papers.arxiv_2205_06518.padeCotResidueNat_two_zero_bounds`,
  `Papers.arxiv_2205_06518.padeCotResidueNat_two_one_bounds`,
  `Papers.arxiv_2205_06518.cavityPadeSymbol`,
  `Papers.arxiv_2205_06518.cavityPadeOp`,
  `Papers.arxiv_2205_06518.cavityPadeSymbol_eq_eval_div`,
  `Papers.arxiv_2205_06518.tendsto_cavityPadeSymbol`,
  `Papers.arxiv_2205_06518.tendsto_sqrt_padeCotPoleNat_mul_pi`,
  `Papers.arxiv_2205_06518.cavityPadeOp_eq_of_auxModes`.
* `\label{sec:tc:reg}`, `\label{eq:closed:reg}` (`ddm.tex:890–919`):
  `Papers.arxiv_2205_06518.regularizedSymbol`, `Papers.arxiv_2205_06518.regularizedOp`,
  `Papers.arxiv_2205_06518.abs_mul_le_norm_schwarzDenom_regularizedSymbol`,
  `Papers.arxiv_2205_06518.schwarzDenom_regularizedSymbol_ne_zero`,
  `Papers.arxiv_2205_06518.tendsto_regularizedSymbol_zero`.
* `\label{sec:tc:mixed}`, `\label{eq:closed:mixed}` (`ddm.tex:920–952`):
  `Papers.arxiv_2205_06518.mixedSymbol`, `Papers.arxiv_2205_06518.mixedOp`,
  `Papers.arxiv_2205_06518.schwarzDenom_mixedSymbol_im`,
  `Papers.arxiv_2205_06518.schwarzDenom_mixedSymbol_ne_zero`,
  `Papers.arxiv_2205_06518.tendsto_mixedSymbol_one`.
* `\label{sec:tc:nmin}`, `\label{eq:closed:nmin}` (`ddm.tex:953–993`):
  `Papers.arxiv_2205_06518.wavelength`,
  `Papers.arxiv_2205_06518.pos_pole_iff_lt_two_mul_div_wavelength`,
  `Papers.arxiv_2205_06518.pos_and_pos_pole_iff_mem_Ioo`,
  `Papers.arxiv_2205_06518.minPoleAuxTerms`,
  `Papers.arxiv_2205_06518.propagatingPoleFinset`,
  `Papers.arxiv_2205_06518.mem_propagatingPoleFinset_iff`,
  `Papers.arxiv_2205_06518.card_propagatingPoleFinset_eq`,
  `Papers.arxiv_2205_06518.card_propagatingPoleFinset_le_minPoleAuxTerms`.

## Formalization Notes

* **Diagonal convergent index and summation upper bound in `\eqref{eq:pade:cot}`
  (`ddm.tex:708–712` vs `ddm.tex:744–790, 818–821`)**: Equation `\eqref{eq:pade:cot}` writes
  $A_N / B_N = \widetilde{C}_0 + \sum_{i=0}^N \widetilde{A}_i / (z^2 - \widetilde{B}_i)$ directly
  from `\eqref{eq:closed:pade:euler:cot}`. Because $A_m$ has degree $\lfloor (m + 1)/2 \rfloor$ in
  $z^2$ while $B_m$ has degree $\lfloor m/2 \rfloor$ in $z^2$, odd indices $m$ are super-diagonal:
  at $N = 1$, $A_1(z) / B_1(z) = (3 - z^2)/3 = 1 - z^2/3$ grows unboundedly as $z \to \infty$ and
  admits no partial-fraction expansion $\widetilde{C}_0 + \sum_i \widetilde{A}_i / (z^2 -
  \widetilde{B}_i)$ (`Papers.arxiv_2205_06518.exists_real_ne_partialFractions_padeCotA_one`,
  `Papers.arxiv_2205_06518.not_exists_partialFractions_padeCotA_one`). Moreover, the diagonal
  $[N/N]$
  approximant in $z^2$ is the even-index convergent $A_{2N} / B_{2N}$, which has $N$ simple poles
  indexed by $0 \le i < N$ rather than $N + 1$ poles ($0 \le i \le N$), matching Table 1
  (`\label{tab:closed:pade}`, e.g. $A_2 / B_2 = (15 - 6z^2)/(15 - z^2) = 6 + 75/(z^2 - 15)$ at
  $N = 1$), `\eqref{eq:closed:pade:symbol}` ($\sum_{n=1}^N$), and `\eqref{eq:pade:ml:poles}`. This
  repaired $N$-term identity is proved in
  `Papers.arxiv_2205_06518.padeCotA_two_mul_div_padeCotB_two_mul`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Filter Set
open scoped Nat Polynomial Real Topology

/-! ### 1. Tangential interface operator and auxiliary-variable resolvent bridge -/

section TangentialLaplacian

/-- One-dimensional tangential Laplace-Beltrami operator
$\mathrm{div}_{\Sigma_{ij}}\mathrm{grad}_{\Sigma_{ij}} u(y) = u''(y)$ along $\Sigma_{ij}$. -/
def tangentialLaplacian (u : ℝ → ℂ) (y : ℝ) : ℂ := deriv (deriv u) y

/-- Definitional expansion of `Papers.arxiv_2205_06518.tangentialLaplacian`. -/
theorem tangentialLaplacian_def (u : ℝ → ℂ) : tangentialLaplacian u = deriv (deriv u) := rfl

@[simp, grind =] theorem tangentialLaplacian_apply (u : ℝ → ℂ) (y : ℝ) :
    tangentialLaplacian u y = deriv (deriv u) y := rfl

@[simp] theorem tangentialLaplacian_zero : tangentialLaplacian 0 = 0 := by
  ext y; change deriv (deriv (fun _ : ℝ ↦ (0 : ℂ))) y = 0; simp

private lemma hasDerivAt_const_mul_sine (A : ℂ) (s y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A * Complex.ofReal (Real.sin (s * t)))
      (A * Complex.ofReal (s * Real.cos (s * y))) y := by
  have hreal : HasDerivAt (fun t : ℝ ↦ Real.sin (s * t)) (s * Real.cos (s * y)) y := by
    simpa [mul_comm] using ((hasDerivAt_id' y).const_mul s).sin
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hreal).const_mul A

/-- Action of `tangentialLaplacian` on $y \mapsto A \sin(s y)$, multiplying by $-s^2$. -/
theorem tangentialLaplacian_const_mul_sine (A : ℂ) (s : ℝ) :
    tangentialLaplacian (fun y ↦ A * Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ -(s : ℂ) ^ 2 * (A * Complex.ofReal (Real.sin (s * y))) := by
  ext y
  rw [tangentialLaplacian_apply,
    show deriv (fun t : ℝ ↦ A * Complex.ofReal (Real.sin (s * t))) =
      fun t : ℝ ↦ A * Complex.ofReal (s * Real.cos (s * t)) from
      funext fun t ↦ (hasDerivAt_const_mul_sine A s t).deriv]
  have hreal : HasDerivAt (fun t : ℝ ↦ s * Real.cos (s * t)) (-(s ^ 2 * Real.sin (s * y))) y := by
    convert (((hasDerivAt_id' y).const_mul s).cos).const_mul s using 1; ring
  have hd2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hreal).const_mul A).deriv
  change deriv (fun t : ℝ ↦ A * Complex.ofReal (s * Real.cos (s * t))) y =
    A * Complex.ofReal (-(s ^ 2 * Real.sin (s * y))) at hd2
  rw [hd2]; push_cast; ring

/-- Action of `tangentialLaplacian` on $y \mapsto \sin(s y)$: $\partial_{yy}(\sin(s y)) = -s^2
\sin(s y)$. -/
theorem tangentialLaplacian_sine (s : ℝ) :
    tangentialLaplacian (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ -(s : ℂ) ^ 2 * Complex.ofReal (Real.sin (s * y)) := by
  simpa using tangentialLaplacian_const_mul_sine 1 s

/-- Action of $1 + k^{-2}\partial_{yy}$ on $y \mapsto \sin(s y)$, producing $(1 - s^2/k^2)\sin(sy)$.
-/
theorem add_tangentialLaplacian_div_sq_sine (k s y : ℝ) :
    Complex.ofReal (Real.sin (s * y)) +
        tangentialLaplacian (fun t ↦ Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2 =
      (1 - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) * Complex.ofReal (Real.sin (s * y)) := by
  rw [congrFun (tangentialLaplacian_sine s) y]; ring

private lemma exists_mem_Icc_sin_fourierFreqSet_eq_one {h s : ℝ} (hh : 0 < h)
    (hs : s ∈ fourierFreqSet h) : ∃ y ∈ Icc 0 h, Real.sin (s * y) = 1 := by
  obtain ⟨m, hm, rfl⟩ := (mem_fourierFreqSet_iff h s).mp hs
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨h / (2 * (m : ℝ)), ⟨by positivity, div_le_self hh.le (by linarith)⟩, ?_⟩
  rw [show fourierModeFreq h m * (h / (2 * (m : ℝ))) = Real.pi / 2 by
    rw [fourierModeFreq_def]; field_simp [hh.ne', hm_ne], Real.sin_pi_div_two]

/-- **Auxiliary-variable resolvent bridge on transverse sine modes.**
If $h > 0$, $s \in \mathbb{S}$, $c - s^2/k^2 \neq 0$, and $\varphi(y) = A \sin(s y)$ solves
$c\,\varphi + k^{-2}\partial_{yy}\varphi = d\,u + e\,k^{-2}\partial_{yy}u$ on $[0, h]$ for
$u(y) = \sin(s y)$, then $A = (d - e\,s^2/k^2) / (c - s^2/k^2)$. -/
theorem auxMode_eq_div_of_tangentialLaplacian_eq {h k s : ℝ} {c d e A : ℂ} (hh : 0 < h)
    (hs : s ∈ fourierFreqSet h) (hden : c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2 ≠ 0)
    (heq : ∀ y ∈ Icc 0 h,
      c * (A * Complex.ofReal (Real.sin (s * y))) +
          tangentialLaplacian (fun t ↦ A * Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2 =
        d * Complex.ofReal (Real.sin (s * y)) +
          e * tangentialLaplacian (fun t ↦ Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2) :
    A = (d - e * (s : ℂ) ^ 2 / (k : ℂ) ^ 2) / (c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) := by
  obtain ⟨y₀, hy₀, hsin1⟩ := exists_mem_Icc_sin_fourierFreqSet_eq_one hh hs
  have hy := heq y₀ hy₀
  rw [congrFun (tangentialLaplacian_const_mul_sine A s) y₀,
    congrFun (tangentialLaplacian_sine s) y₀, hsin1, Complex.ofReal_one, mul_one, mul_one] at hy
  have hlin : (c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) * A = d - e * (s : ℂ) ^ 2 / (k : ℂ) ^ 2 := by
    linear_combination hy
  exact mul_left_cancel₀ hden (hlin.trans (mul_div_cancel₀ _ hden).symm)

/-- Global equivalence form of the auxiliary-variable resolvent bridge on $\mathbb{R}$. -/
theorem tangentialLaplacian_auxMode_eq_iff {h k s : ℝ} {c d e A : ℂ} (hh : 0 < h)
    (hs : s ∈ fourierFreqSet h) (hden : c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2 ≠ 0) :
    (∀ y : ℝ,
      c * (A * Complex.ofReal (Real.sin (s * y))) +
          tangentialLaplacian (fun t ↦ A * Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2 =
        d * Complex.ofReal (Real.sin (s * y)) +
          e * tangentialLaplacian (fun t ↦ Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2) ↔
      A = (d - e * (s : ℂ) ^ 2 / (k : ℂ) ^ 2) / (c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) := by
  refine ⟨fun hall ↦ auxMode_eq_div_of_tangentialLaplacian_eq hh hs hden fun y _ ↦ hall y, ?_⟩
  rintro rfl y
  rw [congrFun (tangentialLaplacian_const_mul_sine _ s) y, congrFun (tangentialLaplacian_sine s) y]
  have hmul : (c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) *
      ((d - e * (s : ℂ) ^ 2 / (k : ℂ) ^ 2) / (c - (s : ℂ) ^ 2 / (k : ℂ) ^ 2)) =
      d - e * (s : ℂ) ^ 2 / (k : ℂ) ^ 2 := mul_div_cancel₀ _ hden
  linear_combination Complex.ofReal (Real.sin (s * y)) * hmul

end TangentialLaplacian

/-! ### 2. Section 4.1: Zeroth-order transmission condition and ill-posedness witnesses -/

section ZerothOrder

/-- Constant Fourier symbol $\lambda^{\mathrm{c,oo0}}(L, k) = k\cot(k L)$
(`\eqref{eq:close:lambda:oo0}`). -/
def cavityOO0Symbol (L k : ℝ) : ℝ := k * Real.cot (k * L)

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityOO0Symbol`. -/
theorem cavityOO0Symbol_def (L k : ℝ) : cavityOO0Symbol L k = k * Real.cot (k * L) := rfl

@[simp, grind =] theorem cavityOO0Symbol_neg_right (L k : ℝ) :
    cavityOO0Symbol L (-k) = cavityOO0Symbol L k := by
  rw [cavityOO0Symbol_def, cavityOO0Symbol_def, neg_mul, neg_mul, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  ring

/-- Zeroth-order Taylor evaluation at $s = 0$ for any $k \neq 0$:
`cavityDtNSymbol L k 0 = cavityOO0Symbol L k`. -/
theorem cavityDtNSymbol_zero_of_ne_zero (L : ℝ) {k : ℝ} (hk : k ≠ 0) :
    cavityDtNSymbol L k 0 = cavityOO0Symbol L k := by
  have hk2 : (0 : ℝ) ^ 2 < k ^ 2 := by simpa using sq_pos_of_ne_zero hk
  rw [cavityDtNSymbol_of_lt hk2, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · rw [abs_of_neg hneg, ← cavityOO0Symbol_neg_right L k, cavityOO0Symbol_def, mul_comm L (-k)]
  · rw [abs_of_pos hpos, cavityOO0Symbol_def, mul_comm L k]

/-- Zeroth-order Taylor evaluation at $s = 0$ for $k > 0$:
`cavityDtNSymbol L k 0 = cavityOO0Symbol L k`. -/
theorem cavityDtNSymbol_zero (L : ℝ) {k : ℝ} (hk : 0 < k) :
    cavityDtNSymbol L k 0 = cavityOO0Symbol L k :=
  cavityDtNSymbol_zero_of_ne_zero L hk.ne'

/-- Zeroth-order symbol $\lambda_{01}^{\mathrm{c,oo0}} = k\cot(k\ell_{10})$ on $\Sigma_{01}$. -/
def cavityOO0Symbol01 (ℓ t k : ℝ) : ℝ := cavityOO0Symbol (subdomainLen10 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityOO0Symbol01`. -/
theorem cavityOO0Symbol01_def (ℓ t k : ℝ) :
    cavityOO0Symbol01 ℓ t k = cavityOO0Symbol (subdomainLen10 ℓ t) k := rfl

/-- Zeroth-order symbol $\lambda_{10}^{\mathrm{c,oo0}} = k\cot(k\ell_{01})$ on $\Sigma_{10}$. -/
def cavityOO0Symbol10 (ℓ t k : ℝ) : ℝ := cavityOO0Symbol (subdomainLen01 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityOO0Symbol10`. -/
theorem cavityOO0Symbol10_def (ℓ t k : ℝ) :
    cavityOO0Symbol10 ℓ t k = cavityOO0Symbol (subdomainLen01 ℓ t) k := rfl

/-- Local zeroth-order multiplication operator $\mathcal{S}^{\mathrm{c,oo0}}(u) = k\cot(k L)\,u$
(`\eqref{eq:close:S:oo0}`). -/
def cavityOO0Op (L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  (cavityOO0Symbol L k : ℂ) • LinearMap.id

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityOO0Op`. -/
theorem cavityOO0Op_def (L k : ℝ) :
    cavityOO0Op L k = (cavityOO0Symbol L k : ℂ) • LinearMap.id := rfl

@[simp, grind =] theorem cavityOO0Op_apply (L k : ℝ) (u : ℝ → ℂ) (y : ℝ) :
    cavityOO0Op L k u y = (cavityOO0Symbol L k : ℂ) * u y := rfl

/-- Local zeroth-order transmission operator $\mathcal{S}_{01}^{\mathrm{c,oo0}}$ on $\Sigma_{01}$.
-/
def cavityOO0Op01 (ℓ t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityOO0Op (subdomainLen10 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityOO0Op01`. -/
theorem cavityOO0Op01_def (ℓ t k : ℝ) :
    cavityOO0Op01 ℓ t k = cavityOO0Op (subdomainLen10 ℓ t) k := rfl

@[simp, grind =] theorem cavityOO0Op01_apply (ℓ t k : ℝ) (u : ℝ → ℂ) (y : ℝ) :
    cavityOO0Op01 ℓ t k u y = (cavityOO0Symbol01 ℓ t k : ℂ) * u y := rfl

/-- Local zeroth-order transmission operator $\mathcal{S}_{10}^{\mathrm{c,oo0}}$ on $\Sigma_{10}$.
-/
def cavityOO0Op10 (ℓ t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityOO0Op (subdomainLen01 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityOO0Op10`. -/
theorem cavityOO0Op10_def (ℓ t k : ℝ) :
    cavityOO0Op10 ℓ t k = cavityOO0Op (subdomainLen01 ℓ t) k := rfl

@[simp, grind =] theorem cavityOO0Op10_apply (ℓ t k : ℝ) (u : ℝ → ℂ) (y : ℝ) :
    cavityOO0Op10 ℓ t k u y = (cavityOO0Symbol10 ℓ t k : ℂ) * u y := rfl

/-- Agreement of `cavityOO0Op L k` with `sineSymbolOp h (fun _ ↦ (cavityOO0Symbol L k : ℂ))` on
admissible transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityOO0Op_eq_sineSymbolOp_sine {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityOO0Op L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      sineSymbolOp h (fun _ ↦ (cavityOO0Symbol L k : ℂ))
        (fun y ↦ Complex.ofReal (Real.sin (s * y))) := by
  rw [sineSymbolOp_sine hh _ hs]; rfl

/-- **Ill-posedness witness for the unregularized zeroth-order cavity transmission condition**
(`ddm.tex:575–579`): there exist $\ell > 0, h > 0, t \in (0, 1)$, non-resonant $k > 0$, and
propagating $s \in \mathbb{S}$ ($s^2 < k^2$) Dirichlet non-resonant on both subdomains with
$d_{01}(s) = 0$. -/
theorem exists_oo0_schwarzDenom_eq_zero_witness :
    ∃ (ℓ h t k s : ℝ),
      0 < ℓ ∧ 0 < h ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < k ∧
        IsNonResonantWavenumber ℓ h k ∧
        s ∈ fourierFreqSet h ∧ s ^ 2 < k ^ 2 ∧
        IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s ∧
        IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s ∧
        schwarzDenom (cavityOO0Symbol01 ℓ t k) (cavityDtNSymbol10 ℓ t k s) = 0 := by
  let L01 : ℝ := 1 / 2
  let L10 : ℝ := 1 / (2 * Real.sqrt 2)
  let ℓ : ℝ := L01 + L10
  let h : ℝ := 1
  let t : ℝ := L01 / ℓ
  let k : ℝ := Real.sqrt 2 * Real.pi
  let s : ℝ := fourierModeFreq h 1
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := zero_lt_one.trans hsqrt2_gt
  have hL01_pos : 0 < L01 := by norm_num [L01]
  have hL10_pos : 0 < L10 := by dsimp [L10]; positivity
  have hℓ_pos : 0 < ℓ := add_pos hL01_pos hL10_pos
  have hℓ_lt_one : ℓ < 1 := by
    have hL10_lt : L10 < 1 / 2 := by
      dsimp [L10]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp [ℓ, L01]; linarith
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hL01_pos hℓ_pos, (div_lt_one hℓ_pos).mpr (by dsimp [ℓ]; linarith)⟩
  have hlen01 : subdomainLen01 ℓ t = L01 := by
    rw [subdomainLen01_def]; dsimp [t]; exact div_mul_cancel₀ L01 hℓ_pos.ne'
  have hlen10 : subdomainLen10 ℓ t = L10 := by
    rw [subdomainLen10_def]; dsimp [t, ℓ]; field_simp [hℓ_pos.ne']; ring
  have hs_eq : s = Real.pi := by dsimp [s, h]; rw [fourierModeFreq_def]; norm_num
  have hk_sq : k ^ 2 = 2 * Real.pi ^ 2 := by
    dsimp [k]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hs_lt_k : s ^ 2 < k ^ 2 := by rw [hs_eq, hk_sq]; nlinarith [sq_pos_of_pos Real.pi_pos]
  have hsqrt_diff : Real.sqrt (k ^ 2 - s ^ 2) = Real.pi := by
    rw [hk_sq, hs_eq, show 2 * Real.pi ^ 2 - Real.pi ^ 2 = Real.pi ^ 2 by ring,
      Real.sqrt_sq Real.pi_pos.le]
  refine ⟨ℓ, h, t, k, s, hℓ_pos, zero_lt_one, ht_mem, by dsimp [k]; positivity, ?_,
    fourierModeFreq_mem_fourierFreqSet h zero_lt_one, hs_lt_k, ?_, ?_, ?_⟩
  · rw [isNonResonantWavenumber_iff]
    intro mx my
    rw [cavityEigenvalue_def, hk_sq]
    have hmx_ge : (1 : ℝ) ≤ ((mx + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos mx)
    have hmy_ge : (1 : ℝ) ≤ ((my + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos my)
    have hx_gt : Real.pi < ((mx + 1 : ℕ) : ℝ) * Real.pi / ℓ := by
      rw [lt_div_iff₀ hℓ_pos]; nlinarith [Real.pi_pos]
    have hy_ge : Real.pi ≤ ((my + 1 : ℕ) : ℝ) * Real.pi / h := by
      dsimp [h]; rw [div_one]; nlinarith [Real.pi_pos]
    have hx_sq := pow_lt_pow_left₀ hx_gt Real.pi_pos.le two_ne_zero
    have hy_sq := pow_le_pow_left₀ Real.pi_pos.le hy_ge 2
    linarith
  · rw [isSubdomainDirichletNonResonant_iff, hlen01]
    refine ⟨hL01_pos, fun _ ↦ ?_⟩
    rw [hsqrt_diff, show L01 * Real.pi = Real.pi / 2 by dsimp [L01]; ring, Real.sin_pi_div_two]
    exact one_ne_zero
  · rw [isSubdomainDirichletNonResonant_iff, hlen10]
    refine ⟨hL10_pos, fun _ ↦ ?_⟩
    rw [hsqrt_diff]
    have harg_lt : L10 * Real.pi < Real.pi := by
      dsimp [L10]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hL10_pos Real.pi_pos) harg_lt).ne'
  · rw [schwarzDenom_def, cavityOO0Symbol01_def, hlen10, cavityOO0Symbol_def,
      cavityDtNSymbol10_def, hlen01, cavityDtNSymbol_of_lt hs_lt_k, hsqrt_diff]
    have harg1 : k * L10 = Real.pi / 2 := by dsimp [k, L10]; field_simp [hsqrt2_pos.ne']
    have harg2 : L01 * Real.pi = Real.pi / 2 := by dsimp [L01]; ring
    rw [harg1, harg2, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, mul_zero]
    simp

/-- **Sign-change witness for $d_{01}(s)$ in the propagating regime** (`ddm.tex:570–575`):
there exist $\ell > 0, h > 0, t \in (0, 1)$, non-resonant $k > 0$, and propagating frequencies
$s_1, s_2 \in \mathbb{S}$ Dirichlet non-resonant on both subdomains with $d_{01}(s_1) < 0 <
d_{01}(s_2)$. -/
theorem exists_oo0_schwarzDenom_sign_change_witness :
    ∃ (ℓ h t k s₁ s₂ : ℝ),
      0 < ℓ ∧ 0 < h ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < k ∧
        IsNonResonantWavenumber ℓ h k ∧
        s₁ ∈ fourierFreqSet h ∧ s₂ ∈ fourierFreqSet h ∧
        s₁ ^ 2 < k ^ 2 ∧ s₂ ^ 2 < k ^ 2 ∧
        IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s₁ ∧
        IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s₁ ∧
        IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s₂ ∧
        IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s₂ ∧
        (schwarzDenom (cavityOO0Symbol01 ℓ t k) (cavityDtNSymbol10 ℓ t k s₁)).re < 0 ∧
        0 < (schwarzDenom (cavityOO0Symbol01 ℓ t k) (cavityDtNSymbol10 ℓ t k s₂)).re := by
  let ℓ : ℝ := 11 / 10
  let h : ℝ := 3
  let t : ℝ := 6 / 11
  let k : ℝ := Real.pi
  let s₁ : ℝ := fourierModeFreq h 1
  let s₂ : ℝ := fourierModeFreq h 2
  have hlen01 : subdomainLen01 ℓ t = 3 / 5 := by rw [subdomainLen01_def]; norm_num [ℓ, t]
  have hlen10 : subdomainLen10 ℓ t = 1 / 2 := by rw [subdomainLen10_def]; norm_num [ℓ, t]
  have hs₁_eq : s₁ = Real.pi / 3 := by dsimp [s₁, h]; rw [fourierModeFreq_def]; ring
  have hs₂_eq : s₂ = 2 * Real.pi / 3 := by dsimp [s₂, h]; rw [fourierModeFreq_def]; ring
  have hs₁_lt : s₁ ^ 2 < k ^ 2 := by rw [hs₁_eq]; dsimp [k]; nlinarith [sq_pos_of_pos Real.pi_pos]
  have hs₂_lt : s₂ ^ 2 < k ^ 2 := by rw [hs₂_eq]; dsimp [k]; nlinarith [sq_pos_of_pos Real.pi_pos]
  have hβ₁ : Real.sqrt (k ^ 2 - s₁ ^ 2) = Real.sqrt (8 / 9) * Real.pi := by
    rw [hs₁_eq]; dsimp [k]
    rw [show Real.pi ^ 2 - (Real.pi / 3) ^ 2 = (8 / 9 : ℝ) * Real.pi ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
  have hβ₂ : Real.sqrt (k ^ 2 - s₂ ^ 2) = Real.sqrt (5 / 9) * Real.pi := by
    rw [hs₂_eq]; dsimp [k]
    rw [show Real.pi ^ 2 - (2 * Real.pi / 3) ^ 2 = (5 / 9 : ℝ) * Real.pi ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
  have hsqrt89_lo : 5 / 6 < Real.sqrt (8 / 9) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt89_hi : Real.sqrt (8 / 9) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
  have hsqrt59_pos : 0 < Real.sqrt (5 / 9) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt59_hi : Real.sqrt (5 / 9) < 5 / 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hoo0_zero : cavityOO0Symbol01 ℓ t k = 0 := by
    rw [cavityOO0Symbol01_def, hlen10, cavityOO0Symbol_def]; dsimp [k]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_two, zero_div, mul_zero]
  have hnonres : ∀ {L s : ℝ}, 0 < L → L ≤ 3 / 5 →
      (Real.sqrt (k ^ 2 - s ^ 2) = Real.sqrt (8 / 9) * Real.pi ∨
        Real.sqrt (k ^ 2 - s ^ 2) = Real.sqrt (5 / 9) * Real.pi) →
      IsSubdomainDirichletNonResonant L k s := by
    intro L s hL hL_hi hβ
    rw [isSubdomainDirichletNonResonant_iff]
    refine ⟨hL, fun _ ↦ ?_⟩
    rcases hβ with hβ | hβ <;> rw [hβ]
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hL (by nlinarith [Real.pi_pos]))
        (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left Real.pi_pos (by nlinarith))).ne'
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hL (mul_pos hsqrt59_pos Real.pi_pos))
        (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left Real.pi_pos (by nlinarith))).ne'
  refine ⟨ℓ, h, t, k, s₁, s₂, by norm_num [ℓ], by norm_num [h],
    ⟨by norm_num [t], by norm_num [t]⟩, Real.pi_pos, ?_,
    fourierModeFreq_mem_fourierFreqSet h zero_lt_one,
    fourierModeFreq_mem_fourierFreqSet h (by omega), hs₁_lt, hs₂_lt,
    hlen01 ▸ hnonres (by norm_num) le_rfl (Or.inl hβ₁),
    hlen10 ▸ hnonres (by norm_num) (by norm_num) (Or.inl hβ₁),
    hlen01 ▸ hnonres (by norm_num) le_rfl (Or.inr hβ₂),
    hlen10 ▸ hnonres (by norm_num) (by norm_num) (Or.inr hβ₂), ?_, ?_⟩
  · rw [isNonResonantWavenumber_iff]
    intro mx my
    rw [cavityEigenvalue_def]; dsimp [ℓ, h, k]
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rcases mx with _ | mx
    · rcases my with _ | my
      · norm_num; nlinarith
      · have hmy2 : (2 : ℝ) ≤ ((my + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 my
        have hy_ge : (2 * Real.pi / 3) ^ 2 ≤ (((my + 1 + 1 : ℕ) : ℝ) * Real.pi / 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
        have hx_eq : (((0 + 1 : ℕ) : ℝ) * Real.pi / (11 / 10)) ^ 2 =
            (100 / 121 : ℝ) * Real.pi ^ 2 := by push_cast; ring
        rw [hx_eq]; nlinarith
    · have hmx2 : (2 : ℝ) ≤ ((mx + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 mx
      have hx_ge : (2 * Real.pi / (11 / 10)) ^ 2 ≤
          (((mx + 1 + 1 : ℕ) : ℝ) * Real.pi / (11 / 10)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
      nlinarith [sq_nonneg (((my + 1 : ℕ) : ℝ) * Real.pi / 3)]
  · rw [schwarzDenom_def, hoo0_zero, Complex.ofReal_zero, zero_add, Complex.ofReal_re,
      cavityDtNSymbol10_def, hlen01, cavityDtNSymbol_of_lt hs₁_lt, hβ₁, Real.cot_eq_cos_div_sin]
    exact mul_neg_of_pos_of_neg (by nlinarith [Real.pi_pos]) (div_neg_of_neg_of_pos
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])))
  · rw [schwarzDenom_def, hoo0_zero, Complex.ofReal_zero, zero_add, Complex.ofReal_re,
      cavityDtNSymbol10_def, hlen01, cavityDtNSymbol_of_lt hs₂_lt, hβ₂, Real.cot_eq_cos_div_sin]
    exact mul_pos (mul_pos hsqrt59_pos Real.pi_pos) (div_pos
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])))

end ZerothOrder

/-! ### 3. Section 4.2: Truncated Mittag-Leffler transmission condition -/

section MittagLefflerTC

private lemma mlNormalizedTerm_eq_complex_term {L k s : ℝ} (hL : L ≠ 0) (hk : k ≠ 0)
    (z : ℂ) (hz_sq : z ^ 2 = (L : ℂ) ^ 2 * ((k : ℂ) ^ 2 - (s : ℂ) ^ 2)) (n : ℕ) :
    (((1 - s ^ 2 / k ^ 2) /
        (1 - (((n + 1 : ℕ) : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2) : ℝ) : ℂ) =
      z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * Real.pi) ^ 2) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hL_C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hkL_sq : ((k : ℂ) * (L : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hkC hL_C)
  have hnum : ((k : ℂ) * (L : ℂ)) ^ 2 * (1 - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) = z ^ 2 := by
    rw [hz_sq]; field_simp [hkC]
  have hden : ((k : ℂ) * (L : ℂ)) ^ 2 *
      (1 - (((n : ℂ) + 1) * Real.pi / ((k : ℂ) * (L : ℂ))) ^ 2 - (s : ℂ) ^ 2 / (k : ℂ) ^ 2) =
      z ^ 2 - ((n + 1 : ℂ) * Real.pi) ^ 2 := by
    rw [hz_sq]; field_simp [hkC, hL_C]; ring
  push_cast
  rw [← mul_div_mul_left _ _ hkL_sq, hnum, hden]

private lemma complex_arg_ne_int_pi_of_nonResonant {L k s : ℝ}
    (hres : IsSubdomainDirichletNonResonant L k s) :
    ∃ z : ℂ, z ^ 2 = (L : ℂ) ^ 2 * ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) ∧
      (∀ m : ℤ, m ≠ 0 → z ≠ (m : ℂ) * Real.pi) ∧
      Complex.mulCot z = (L * cavityDtNSymbol L k s : ℝ) := by
  have hL : 0 < L := (isSubdomainDirichletNonResonant_iff L k s).mp hres |>.1
  have hsin := (isSubdomainDirichletNonResonant_iff L k s).mp hres |>.2
  rcases le_total (s ^ 2) (k ^ 2) with hle | hge
  · let x : ℝ := L * Real.sqrt (k ^ 2 - s ^ 2)
    refine ⟨(x : ℂ), ?_, ?_, ?_⟩
    · have hx2 : x ^ 2 = L ^ 2 * (k ^ 2 - s ^ 2) := by
        dsimp [x]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]
      exact_mod_cast hx2
    · intro m hm heq
      have hxr : x = (m : ℝ) * Real.pi := by exact_mod_cast heq
      rcases eq_or_lt_of_le hle with hsq_eq | hlt
      · have hx0 : x = 0 := by dsimp [x]; rw [hsq_eq, sub_self, Real.sqrt_zero, mul_zero]
        rw [hx0] at hxr
        exact mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero hxr.symm
      · exact hsin hlt (by change Real.sin x = 0; rw [hxr, Real.sin_int_mul_pi])
    · rw [Complex.mulCot_ofReal, cavityDtNSymbol_eq_inv_mul_mulCot hL.ne' hle,
        mul_inv_cancel_left₀ hL.ne']
  · let y : ℝ := L * Real.sqrt (s ^ 2 - k ^ 2)
    refine ⟨Complex.I * (y : ℂ), ?_, ?_, ?_⟩
    · have hy2 : y ^ 2 = L ^ 2 * (s ^ 2 - k ^ 2) := by
        dsimp [y]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hge)]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hy2]; push_cast; ring
    · intro m hm heq
      have hre := congrArg Complex.re heq
      have hcast : ((m : ℂ) * Real.pi) = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.I_mul_re, Complex.ofReal_im, neg_zero, hcast, Complex.ofReal_re] at hre
      exact mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero hre.symm
    · rw [Complex.mulCot_mul_I, Complex.mulCoth_ofReal,
        cavityDtNSymbol_eq_inv_mul_mulCoth hL.ne' hge, mul_inv_cancel_left₀ hL.ne']

/-- **Summability and `HasSum` of the Mittag-Leffler series for $\lambda^{\mathrm{c,dtn}}(s)$**
(`\eqref{eq:closed:ml:opt}`) across propagating, cutoff, and evanescent regimes whenever $k \neq 0$
and `IsSubdomainDirichletNonResonant L k s`. -/
theorem hasSum_cavityDtNSymbol_mittagLeffler {L k s : ℝ} (hk : k ≠ 0)
    (hres : IsSubdomainDirichletNonResonant L k s) :
    HasSum
      (fun n : ℕ ↦
        (2 / L) * ((1 - s ^ 2 / k ^ 2) /
          (1 - (((n + 1 : ℕ) : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2)))
      (cavityDtNSymbol L k s - 1 / L) := by
  have hL : 0 < L := (isSubdomainDirichletNonResonant_iff L k s).mp hres |>.1
  obtain ⟨z, hz_sq, hz_ne, hz_cot⟩ := complex_arg_ne_int_pi_of_nonResonant hres
  have hre :=
    Complex.reCLM.hasSum ((Complex.hasSum_mulCot_sub_one hz_ne).mul_left ((1 / L : ℝ) : ℂ))
  have htarget : Complex.reCLM (((1 / L : ℝ) : ℂ) * (Complex.mulCot z - 1)) =
      cavityDtNSymbol L k s - 1 / L := by
    change (((1 / L : ℝ) : ℂ) * (Complex.mulCot z - 1)).re = _
    rw [hz_cot, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    field_simp [hL.ne']
  rw [htarget] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hterm := mlNormalizedTerm_eq_complex_term hL.ne' hk z hz_sq n
  have hmul_eq : ((1 / L : ℝ) : ℂ) * (2 * z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * Real.pi) ^ 2)) =
      (((2 / L) * ((1 - s ^ 2 / k ^ 2) /
        (1 - (((n + 1 : ℕ) : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, hterm]; push_cast; ring
  symm
  change (((1 / L : ℝ) : ℂ) * (2 * z ^ 2 / (z ^ 2 - ((n + 1 : ℂ) * Real.pi) ^ 2))).re = _
  rw [hmul_eq, Complex.ofReal_re]

/-- **Exact Mittag-Leffler series expansion of the cavity DtN symbol**
(`\eqref{eq:closed:ml:opt}`), valid across all three regimes whenever $k \neq 0$ and
`IsSubdomainDirichletNonResonant L k s`. -/
theorem cavityDtNSymbol_eq_mittagLeffler_tsum {L k s : ℝ} (hk : k ≠ 0)
    (hres : IsSubdomainDirichletNonResonant L k s) :
    cavityDtNSymbol L k s =
      (1 / L) * (1 + 2 * ∑' n : ℕ,
        (1 - s ^ 2 / k ^ 2) /
          (1 - (((n + 1 : ℕ) : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2)) := by
  have hs := (hasSum_cavityDtNSymbol_mittagLeffler hk hres).tsum_eq
  rw [tsum_mul_left] at hs
  linear_combination -hs

/-- $N$-term truncated Mittag-Leffler Fourier symbol $\lambda^{\mathrm{c,ml}(N)}(L, k, s)$
localizing `\eqref{eq:closed:ml:opt}`. -/
def cavityMLSymbol (N : ℕ) (L k s : ℝ) : ℝ :=
  (1 / L) * (1 + 2 * ∑ n ∈ Finset.Icc 1 N,
    (1 - s ^ 2 / k ^ 2) / (1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2))

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityMLSymbol`. -/
theorem cavityMLSymbol_def (N : ℕ) (L k s : ℝ) :
    cavityMLSymbol N L k s =
      (1 / L) * (1 + 2 * ∑ n ∈ Finset.Icc 1 N,
        (1 - s ^ 2 / k ^ 2) / (1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2)) := rfl

@[simp, grind =] theorem cavityMLSymbol_zero (L k s : ℝ) :
    cavityMLSymbol 0 L k s = 1 / L := by simp [cavityMLSymbol_def]

@[simp, grind =] theorem cavityMLSymbol_neg_right (N : ℕ) (L k s : ℝ) :
    cavityMLSymbol N L k (-s) = cavityMLSymbol N L k s := by simp only [cavityMLSymbol_def, neg_sq]

@[simp, grind =] theorem cavityMLSymbol_neg_mid (N : ℕ) (L k s : ℝ) :
    cavityMLSymbol N L (-k) s = cavityMLSymbol N L k s := by
  simp only [cavityMLSymbol_def, neg_sq, neg_mul, div_neg]

/-- Cutoff exactness of `cavityMLSymbol`: when $s^2 = k^2$ and $k \neq 0$,
`cavityMLSymbol N L k s = cavityDtNSymbol L k s`. -/
theorem cavityMLSymbol_of_sq_eq (N : ℕ) (L : ℝ) {k s : ℝ} (hk : k ≠ 0) (hs : s ^ 2 = k ^ 2) :
    cavityMLSymbol N L k s = cavityDtNSymbol L k s := by
  rw [cavityMLSymbol_def, cavityDtNSymbol_of_eq hs, hs, div_self (pow_ne_zero 2 hk), sub_self]
  simp

/-- **Pointwise convergence of `cavityMLSymbol` to `cavityDtNSymbol`** across propagating, cutoff,
and evanescent modes whenever $k \neq 0$ and `IsSubdomainDirichletNonResonant L k s`. -/
theorem tendsto_cavityMLSymbol {L k s : ℝ} (hk : k ≠ 0)
    (hres : IsSubdomainDirichletNonResonant L k s) :
    Tendsto (fun N : ℕ ↦ cavityMLSymbol N L k s) atTop (𝓝 (cavityDtNSymbol L k s)) := by
  have hadd := (tendsto_const_nhds (x := 1 / L)).add
    (hasSum_cavityDtNSymbol_mittagLeffler hk hres).tendsto_sum_nat
  rw [add_sub_cancel] at hadd
  refine hadd.congr fun N ↦ ?_
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext; simp
  have hrange : (∑ n ∈ Finset.Icc 1 N,
      (1 - s ^ 2 / k ^ 2) / (1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2)) =
      ∑ n ∈ Finset.range N,
        (1 - s ^ 2 / k ^ 2) /
          (1 - (((n + 1 : ℕ) : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Nat.add_comm 1 n]
  rw [cavityMLSymbol_def, hrange, mul_add, mul_one, ← mul_assoc,
    show (1 / L) * 2 = 2 / L by ring, Finset.mul_sum]

/-- Truncated Mittag-Leffler symbol $\lambda_{01}^{\mathrm{c,ml}(N)}(s)$ on $\Sigma_{01}$. -/
def cavityMLSymbol01 (N : ℕ) (ℓ t k s : ℝ) : ℝ := cavityMLSymbol N (subdomainLen10 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityMLSymbol01`. -/
theorem cavityMLSymbol01_def (N : ℕ) (ℓ t k s : ℝ) :
    cavityMLSymbol01 N ℓ t k s = cavityMLSymbol N (subdomainLen10 ℓ t) k s := rfl

/-- Truncated Mittag-Leffler symbol $\lambda_{10}^{\mathrm{c,ml}(N)}(s)$ on $\Sigma_{10}$. -/
def cavityMLSymbol10 (N : ℕ) (ℓ t k s : ℝ) : ℝ := cavityMLSymbol N (subdomainLen01 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityMLSymbol10`. -/
theorem cavityMLSymbol10_def (N : ℕ) (ℓ t k s : ℝ) :
    cavityMLSymbol10 N ℓ t k s = cavityMLSymbol N (subdomainLen01 ℓ t) k s := rfl

/-- $N$-term truncated Mittag-Leffler operator $\mathcal{S}^{\mathrm{c,ml}(N)}$
(`\eqref{eq:closed:ml:S}`). -/
def cavityMLOp (N : ℕ) (h L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  sineSymbolOp h (fun s ↦ (cavityMLSymbol N L k s : ℂ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityMLOp`. -/
theorem cavityMLOp_def (N : ℕ) (h L k : ℝ) :
    cavityMLOp N h L k = sineSymbolOp h (fun s ↦ (cavityMLSymbol N L k s : ℂ)) := rfl

/-- Action of `cavityMLOp N h L k` on transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityMLOp_sine {N : ℕ} {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityMLOp N h L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityMLSymbol N L k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh _ hs

/-- Truncated Mittag-Leffler operator $\mathcal{S}_{01}^{\mathrm{c,ml}(N)}$ on $\Sigma_{01}$. -/
def cavityMLOp01 (N : ℕ) (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityMLOp N h (subdomainLen10 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityMLOp01`. -/
theorem cavityMLOp01_def (N : ℕ) (ℓ h t k : ℝ) :
    cavityMLOp01 N ℓ h t k = cavityMLOp N h (subdomainLen10 ℓ t) k := rfl

/-- Action of `cavityMLOp01 N ℓ h t k` on transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityMLOp01_sine {N : ℕ} {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityMLOp01 N ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityMLSymbol01 N ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  cavityMLOp_sine hh hs

/-- Truncated Mittag-Leffler operator $\mathcal{S}_{10}^{\mathrm{c,ml}(N)}$ on $\Sigma_{10}$. -/
def cavityMLOp10 (N : ℕ) (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityMLOp N h (subdomainLen01 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityMLOp10`. -/
theorem cavityMLOp10_def (N : ℕ) (ℓ h t k : ℝ) :
    cavityMLOp10 N ℓ h t k = cavityMLOp N h (subdomainLen01 ℓ t) k := rfl

/-- Action of `cavityMLOp10 N ℓ h t k` on transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityMLOp10_sine {N : ℕ} {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityMLOp10 N ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityMLSymbol10 N ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  cavityMLOp_sine hh hs

/-- **Differential auxiliary-field realization of `\eqref{eq:closed:ml:S}`** on $u(y) = \sin(s y)$
($s \in \mathbb{S}$, $h > 0$). -/
theorem cavityMLOp_eq_of_auxModes {N : ℕ} {h L k s : ℝ} {A : ℕ → ℂ} (hh : 0 < h)
    (hs : s ∈ fourierFreqSet h)
    (hden : ∀ n ∈ Finset.Icc 1 N, 1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2 ≠ 0)
    (haux : ∀ n ∈ Finset.Icc 1 N, ∀ y ∈ Icc 0 h,
      ((1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 : ℝ) : ℂ) *
          (A n * Complex.ofReal (Real.sin (s * y))) +
        tangentialLaplacian (fun t ↦ A n * Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2 =
      Complex.ofReal (Real.sin (s * y)) +
        tangentialLaplacian (fun t ↦ Complex.ofReal (Real.sin (s * t))) y / (k : ℂ) ^ 2)
    (y : ℝ) :
    ((1 / L : ℝ) : ℂ) * (Complex.ofReal (Real.sin (s * y)) +
        2 * ∑ n ∈ Finset.Icc 1 N, A n * Complex.ofReal (Real.sin (s * y))) =
      cavityMLOp N h L k (fun t ↦ Complex.ofReal (Real.sin (s * t))) y := by
  rw [congrFun (cavityMLOp_sine hh hs) y, cavityMLSymbol_def]
  have hA : ∀ n ∈ Finset.Icc 1 N,
      A n = (((1 - s ^ 2 / k ^ 2) /
        (1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2) : ℝ) : ℂ) := by
    intro n hn
    have hdenC : ((1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 : ℝ) : ℂ) -
        (s : ℂ) ^ 2 / (k : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden n hn
    have hsol := auxMode_eq_div_of_tangentialLaplacian_eq (d := 1) (e := 1) hh hs hdenC
      fun t ht ↦ by simpa using haux n hn t ht
    rw [hsol]; push_cast; ring
  have hsum : (∑ n ∈ Finset.Icc 1 N, A n * Complex.ofReal (Real.sin (s * y))) =
      (∑ n ∈ Finset.Icc 1 N, (((1 - s ^ 2 / k ^ 2) /
        (1 - ((n : ℝ) * Real.pi / (k * L)) ^ 2 - s ^ 2 / k ^ 2) : ℝ) : ℂ)) *
        Complex.ofReal (Real.sin (s * y)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n hn ↦ by rw [hA n hn]
  rw [hsum]; push_cast; ring

end MittagLefflerTC

/-! ### 4. Section 4.3: Padé approximant transmission condition, Table 1, and pole limit -/

section PadeTC

/-- Paper numerator polynomial $A_m(z) = P_m(z^2)$ (`\eqref{eq:closed:pade:euler:cot}`). -/
def padeCotA (m : ℕ) (z : ℝ) : ℝ := (Polynomial.padeCotNum m).eval (z ^ 2)

/-- Definitional expansion of `Papers.arxiv_2205_06518.padeCotA`. -/
theorem padeCotA_def (m : ℕ) (z : ℝ) : padeCotA m z = (Polynomial.padeCotNum m).eval (z ^ 2) := rfl

/-- Paper denominator polynomial $B_l(z) = Q_l(z^2)$ (`\eqref{eq:closed:pade:euler:cot}`). -/
def padeCotB (l : ℕ) (z : ℝ) : ℝ := (Polynomial.padeCotDen l).eval (z ^ 2)

/-- Definitional expansion of `Papers.arxiv_2205_06518.padeCotB`. -/
theorem padeCotB_def (l : ℕ) (z : ℝ) : padeCotB l z = (Polynomial.padeCotDen l).eval (z ^ 2) := rfl

@[simp, grind =] theorem padeCotA_zero (z : ℝ) : padeCotA 0 z = 1 := by simp [padeCotA_def]
@[simp, grind =] theorem padeCotB_zero (z : ℝ) : padeCotB 0 z = 1 := by simp [padeCotB_def]
@[simp, grind =] theorem padeCotA_one (z : ℝ) : padeCotA 1 z = 3 - z ^ 2 := by simp [padeCotA_def]
@[simp, grind =] theorem padeCotB_one (z : ℝ) : padeCotB 1 z = 3 := by simp [padeCotB_def]

/-- Three-term recurrence for $A_{m+2}(z)$ (`\eqref{eq:closed:pade:euler:cot}`). -/
theorem padeCotA_add_two (m : ℕ) (z : ℝ) :
    padeCotA (m + 2) z =
      (2 * ((m + 2 : ℕ) : ℝ) + 1) * padeCotA (m + 1) z - z ^ 2 * padeCotA m z := by
  rw [padeCotA_def, padeCotA_def, padeCotA_def, Polynomial.eval_padeCotNum_add_two]
  push_cast; ring

/-- Three-term recurrence for $B_{l+2}(z)$ (`\eqref{eq:closed:pade:euler:cot}`). -/
theorem padeCotB_add_two (l : ℕ) (z : ℝ) :
    padeCotB (l + 2) z =
      (2 * ((l + 2 : ℕ) : ℝ) + 1) * padeCotB (l + 1) z - z ^ 2 * padeCotB l z := by
  rw [padeCotB_def, padeCotB_def, padeCotB_def, Polynomial.eval_padeCotDen_add_two]
  push_cast; ring

/-- Continued-fraction numerator bridge `(lambertCotContFract z).nums m = padeCotA m z`
(`\eqref{eq:closed:pade:cot:cfrac}`, `\eqref{eq:closed:pade:euler}`). -/
theorem nums_lambertCotContFract_eq_padeCotA (z : ℝ) (m : ℕ) :
    (Polynomial.lambertCotContFract z).nums m = padeCotA m z :=
  Polynomial.nums_lambertCotContFract z m

/-- Continued-fraction denominator bridge `(lambertCotContFract z).dens l = padeCotB l z`
(`\eqref{eq:closed:pade:cot:cfrac}`, `\eqref{eq:closed:pade:euler}`). -/
theorem dens_lambertCotContFract_eq_padeCotB (z : ℝ) (l : ℕ) :
    (Polynomial.lambertCotContFract z).dens l = padeCotB l z :=
  Polynomial.dens_lambertCotContFract z l

/-- **Repaired diagonal $[N/N]$ partial-fraction decomposition of $A_{2N}(z)/B_{2N}(z)$**
(`\eqref{eq:pade:cot}`). -/
theorem padeCotA_two_mul_div_padeCotB_two_mul (N : ℕ) {z : ℝ}
    (hz : ∀ i < N, z ^ 2 ≠ Polynomial.padeCotPoleNat N i) :
    padeCotA (2 * N) z / padeCotB (2 * N) z =
      Polynomial.padeCotConstTerm N +
        ∑ i ∈ Finset.range N,
          Polynomial.padeCotResidueNat N i / (z ^ 2 - Polynomial.padeCotPoleNat N i) := by
  rw [padeCotA_def, padeCotB_def,
    Polynomial.padeCotNum_div_padeCotDen_eq_partialFractions N fun i ↦ by
      simpa [Polynomial.padeCotPoleNat_of_lt i.isLt] using hz i.val i.isLt]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.padeCotResidueNat_of_lt i.isLt, Polynomial.padeCotPoleNat_of_lt i.isLt]

/-- **Witness for the Section 4.3 odd-index discrepancy in `\eqref{eq:pade:cot}`**
(`ddm.tex:708–712`): for any $C_0 \in \mathbb{R}$, $M \in \mathbb{N}$, and $A, B : \mathrm{Fin}\,M
\to \mathbb{R}$, there exists $z > 0$ avoiding every $B_i$ such that $A_1(z) / B_1(z) \neq C_0 +
\sum_{i < M} A_i / (z^2 - B_i)$. -/
theorem exists_real_ne_partialFractions_padeCotA_one (C₀ : ℝ) {M : ℕ} (A B : Fin M → ℝ) :
    ∃ z : ℝ, 0 < z ∧ (∀ i : Fin M, z ^ 2 ≠ B i) ∧
      padeCotA 1 z / padeCotB 1 z ≠ C₀ + ∑ i : Fin M, A i / (z ^ 2 - B i) := by
  let R : ℝ := |C₀| + (∑ i : Fin M, |A i|) + (∑ i : Fin M, |B i|) + 10
  let w : ℝ := 3 * (R + 1)
  have hSA : 0 ≤ ∑ i : Fin M, |A i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSB : 0 ≤ ∑ i : Fin M, |B i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hw_pos : 0 < w := by dsimp [w]; positivity
  let z : ℝ := Real.sqrt w
  have hz_sq : z ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hden_ge : ∀ i : Fin M, 1 ≤ |z ^ 2 - B i| := fun i ↦ by
    rw [hz_sq]
    have hBi : |B i| ≤ ∑ j : Fin M, |B j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (B j)) (Finset.mem_univ i)
    have htri : w - |B i| ≤ |w - B i| := by
      simpa [abs_of_pos hw_pos] using abs_sub_abs_le_abs_sub w (B i)
    dsimp [w, R] at htri ⊢; linarith [abs_nonneg C₀]
  refine ⟨z, Real.sqrt_pos.mpr hw_pos, fun i heq ↦ ?_, fun h_eq ↦ ?_⟩
  · have h1 := hden_ge i; rw [heq, sub_self, abs_zero] at h1; linarith
  · have hlhs : padeCotA 1 z / padeCotB 1 z = -R := by
      rw [padeCotA_one, padeCotB_one, hz_sq]; dsimp [w]; ring
    have hrhs_le : |C₀ + ∑ i : Fin M, A i / (z ^ 2 - B i)| ≤ |C₀| + ∑ i : Fin M, |A i| :=
      (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_div]; exact div_le_self (abs_nonneg _) (hden_ge i))) _)
    rw [← h_eq, hlhs, abs_neg, abs_of_pos hR_pos] at hrhs_le
    dsimp [R] at hrhs_le; linarith

/-- Non-existence of any partial-fraction decomposition $C_0 + \sum_{i < M} A_i / (z^2 - B_i)$
for $A_1(z) / B_1(z) = 1 - z^2 / 3$. -/
theorem not_exists_partialFractions_padeCotA_one (M : ℕ) :
    ¬ ∃ (C₀ : ℝ) (A B : Fin M → ℝ), ∀ z : ℝ, (∀ i : Fin M, z ^ 2 ≠ B i) →
      padeCotA 1 z / padeCotB 1 z = C₀ + ∑ i : Fin M, A i / (z ^ 2 - B i) := by
  rintro ⟨C₀, A, B, hall⟩
  obtain ⟨z, -, hz_ne, hz_neq⟩ := exists_real_ne_partialFractions_padeCotA_one C₀ A B
  exact hz_neq (hall z hz_ne)

/-- Rational enclosure `20.5 < Polynomial.padeCotResidueNat 2 0 < 20.6` verifying Table 1's entry
$\widetilde{A}_0(2) \approx 2.05 \times 10^1$. -/
theorem padeCotResidueNat_two_zero_bounds :
    (20.5 : ℝ) < Polynomial.padeCotResidueNat 2 0 ∧ Polynomial.padeCotResidueNat 2 0 < 20.6 := by
  have hlo : (85.1175 : ℝ) < Real.sqrt 7245 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 7245 < 85.1176 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Polynomial.padeCotResidueNat_two_zero]; constructor <;> linarith

/-- Rational enclosure `1134 < Polynomial.padeCotResidueNat 2 1 < 1135` verifying Table 1's entry
$\widetilde{A}_1(2) \approx 1.13 \times 10^3$. -/
theorem padeCotResidueNat_two_one_bounds :
    (1134 : ℝ) < Polynomial.padeCotResidueNat 2 1 ∧ Polynomial.padeCotResidueNat 2 1 < 1135 := by
  have hlo : (85.1175 : ℝ) < Real.sqrt 7245 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 7245 < 85.1176 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Polynomial.padeCotResidueNat_two_one]; constructor <;> linarith

/-- $N$-term diagonal Padé Fourier symbol $\lambda^{\mathrm{c,pade}(N)}(L, k, s)$
(`\eqref{eq:closed:pade:symbol}`). -/
def cavityPadeSymbol (N : ℕ) (L k s : ℝ) : ℝ :=
  (1 / L) * (Polynomial.padeCotConstTerm N +
    ∑ i ∈ Finset.range N,
      Polynomial.padeCotResidueNat N i /
        ((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i))

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityPadeSymbol`. -/
theorem cavityPadeSymbol_def (N : ℕ) (L k s : ℝ) :
    cavityPadeSymbol N L k s =
      (1 / L) * (Polynomial.padeCotConstTerm N +
        ∑ i ∈ Finset.range N,
          Polynomial.padeCotResidueNat N i /
            ((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i)) := rfl

@[simp, grind =] theorem cavityPadeSymbol_zero (L k s : ℝ) :
    cavityPadeSymbol 0 L k s = 1 / L := by simp [cavityPadeSymbol_def]

@[simp, grind =] theorem cavityPadeSymbol_neg_right (N : ℕ) (L k s : ℝ) :
    cavityPadeSymbol N L k (-s) = cavityPadeSymbol N L k s := by
  simp only [cavityPadeSymbol_def, neg_sq]

@[simp, grind =] theorem cavityPadeSymbol_neg_mid (N : ℕ) (L k s : ℝ) :
    cavityPadeSymbol N L (-k) s = cavityPadeSymbol N L k s := by
  simp only [cavityPadeSymbol_def, neg_mul, neg_sq]

/-- Closed-form Table 1 evaluation of `cavityPadeSymbol` at $N = 1$. -/
theorem cavityPadeSymbol_one (L k s : ℝ) :
    cavityPadeSymbol 1 L k s =
      (1 / L) * (6 + 75 / ((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - 15)) := by
  rw [cavityPadeSymbol_def, Finset.sum_range_one, Polynomial.padeCotConstTerm_one,
    Polynomial.padeCotResidueNat_one_zero, Polynomial.padeCotPoleNat_one_zero]

/-- **Rational quotient identity for `cavityPadeSymbol`** away from the $N$ Padé poles ($k \neq 0$).
-/
theorem cavityPadeSymbol_eq_eval_div (N : ℕ) {L k s : ℝ} (hk : k ≠ 0)
    (hpole : ∀ i < N, L ^ 2 * (k ^ 2 - s ^ 2) ≠ Polynomial.padeCotPoleNat N i) :
    cavityPadeSymbol N L k s =
      (1 / L) * ((Polynomial.padeCotNum (2 * N)).eval (L ^ 2 * (k ^ 2 - s ^ 2)) /
        (Polynomial.padeCotDen (2 * N)).eval (L ^ 2 * (k ^ 2 - s ^ 2))) := by
  have hw_eq : (k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) = L ^ 2 * (k ^ 2 - s ^ 2) := by field_simp [hk]
  rw [cavityPadeSymbol_def, hw_eq,
    Polynomial.padeCotNum_div_padeCotDen_eq_partialFractions N fun i ↦ by
      simpa [Polynomial.padeCotPoleNat_of_lt i.isLt] using hpole i.val i.isLt]
  congr 2; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.padeCotResidueNat_of_lt i.isLt, Polynomial.padeCotPoleNat_of_lt i.isLt]

/-- Unconditional absence of Padé poles across all cutoff and evanescent modes ($k^2 \le s^2$). -/
theorem cavityPade_arg_ne_pole_of_le (N : ℕ) (L : ℝ) {k s : ℝ} (hs : k ^ 2 ≤ s ^ 2)
    {i : ℕ} (hi : i < N) :
    L ^ 2 * (k ^ 2 - s ^ 2) ≠ Polynomial.padeCotPoleNat N i := by
  rw [Polynomial.padeCotPoleNat_of_lt hi]
  exact ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) (sub_nonpos.mpr hs)).trans_lt
    (Polynomial.padeCotPole_pos N ⟨i, hi⟩)).ne

/-- Cutoff exactness of `cavityPadeSymbol`: when $s^2 = k^2$ and $k \neq 0$,
`cavityPadeSymbol N L k s = cavityDtNSymbol L k s`. -/
theorem cavityPadeSymbol_of_sq_eq (N : ℕ) (L : ℝ) {k s : ℝ} (hk : k ≠ 0) (hs : s ^ 2 = k ^ 2) :
    cavityPadeSymbol N L k s = cavityDtNSymbol L k s := by
  rw [cavityPadeSymbol_eq_eval_div N hk fun i hi ↦ cavityPade_arg_ne_pole_of_le N L hs.ge hi,
    cavityDtNSymbol_of_eq hs, hs, sub_self, mul_zero, Polynomial.eval_zero_padeCotNum,
    Polynomial.eval_zero_padeCotDen, div_self (by positivity), mul_one]

/-- **Pointwise convergence of `cavityPadeSymbol` to `cavityDtNSymbol`** across propagating,
cutoff, and evanescent modes whenever $k \neq 0$ and `IsSubdomainDirichletNonResonant L k s`. -/
theorem tendsto_cavityPadeSymbol {L k s : ℝ} (hk : k ≠ 0)
    (hres : IsSubdomainDirichletNonResonant L k s) :
    Tendsto (fun N : ℕ ↦ cavityPadeSymbol N L k s) atTop (𝓝 (cavityDtNSymbol L k s)) := by
  have hL : 0 < L := (isSubdomainDirichletNonResonant_iff L k s).mp hres |>.1
  have hsin := (isSubdomainDirichletNonResonant_iff L k s).mp hres |>.2
  rcases le_total (s ^ 2) (k ^ 2) with hle | hge
  · let z : ℝ := L * Real.sqrt (k ^ 2 - s ^ 2)
    have hz_sq : z ^ 2 = L ^ 2 * (k ^ 2 - s ^ 2) := by
      dsimp [z]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]
    have hz_ne : ∀ m : ℤ, m ≠ 0 → z ≠ (m : ℝ) * Real.pi := by
      intro m hm heq
      rcases eq_or_lt_of_le hle with hsq_eq | hlt
      · have hz0 : z = 0 := by dsimp [z]; rw [hsq_eq, sub_self, Real.sqrt_zero, mul_zero]
        rw [hz0] at heq; exact mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero heq.symm
      · exact hsin hlt (by change Real.sin z = 0; rw [heq, Real.sin_int_mul_pi])
    obtain ⟨hden_ne, hlim⟩ := Polynomial.tendsto_padeCot_eval_sq_mulCot hz_ne
    have hmul := hlim.const_mul (1 / L)
    rw [show 1 / L * Real.mulCot z = cavityDtNSymbol L k s by
      rw [cavityDtNSymbol_eq_inv_mul_mulCot hL.ne' hle, one_div]] at hmul
    refine hmul.congr' ?_
    filter_upwards [hden_ne] with N hN_ne
    symm; rw [hz_sq]
    refine cavityPadeSymbol_eq_eval_div N hk fun i hi h_eq ↦ hN_ne ?_
    rw [hz_sq, h_eq, Polynomial.padeCotPoleNat_of_lt hi, Polynomial.eval_padeCotPole]
  · let y : ℝ := L * Real.sqrt (s ^ 2 - k ^ 2)
    have hy_sq : -(y ^ 2) = L ^ 2 * (k ^ 2 - s ^ 2) := by
      dsimp [y]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hge)]; ring
    obtain ⟨_, hlim⟩ := Polynomial.tendsto_padeCot_eval_neg_sq_mulCoth y
    have hmul := hlim.const_mul (1 / L)
    rw [show 1 / L * Real.mulCoth y = cavityDtNSymbol L k s by
      rw [cavityDtNSymbol_eq_inv_mul_mulCoth hL.ne' hge, one_div]] at hmul
    refine hmul.congr fun N ↦ ?_
    symm; rw [hy_sq]
    exact cavityPadeSymbol_eq_eval_div N hk fun i hi ↦ cavityPade_arg_ne_pole_of_le N L hge hi

/-- **Asymptotic convergence of the square roots of the Padé poles to the Mittag-Leffler poles**
(`\eqref{eq:pade:ml:poles}`): $\lim_{N \to \infty} \sqrt{\widetilde{B}_i(N)} = (i + 1)\pi$. -/
theorem tendsto_sqrt_padeCotPoleNat_mul_pi (i : ℕ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (Polynomial.padeCotPoleNat N i))
      atTop (𝓝 (((i + 1 : ℕ) : ℝ) * Real.pi)) := by
  simpa [Nat.cast_add, Nat.cast_one] using Polynomial.tendsto_sqrt_padeCotPoleNat i

/-- Padé transmission symbol $\lambda_{01}^{\mathrm{c,pade}(N)}(s)$ on $\Sigma_{01}$. -/
def cavityPadeSymbol01 (N : ℕ) (ℓ t k s : ℝ) : ℝ := cavityPadeSymbol N (subdomainLen10 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityPadeSymbol01`. -/
theorem cavityPadeSymbol01_def (N : ℕ) (ℓ t k s : ℝ) :
    cavityPadeSymbol01 N ℓ t k s = cavityPadeSymbol N (subdomainLen10 ℓ t) k s := rfl

/-- Padé transmission symbol $\lambda_{10}^{\mathrm{c,pade}(N)}(s)$ on $\Sigma_{10}$. -/
def cavityPadeSymbol10 (N : ℕ) (ℓ t k s : ℝ) : ℝ := cavityPadeSymbol N (subdomainLen01 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityPadeSymbol10`. -/
theorem cavityPadeSymbol10_def (N : ℕ) (ℓ t k s : ℝ) :
    cavityPadeSymbol10 N ℓ t k s = cavityPadeSymbol N (subdomainLen01 ℓ t) k s := rfl

/-- $N$-term Padé cavity transmission operator $\mathcal{S}^{\mathrm{c,pade}(N)}$
(`\eqref{eq:closed:pade:S}`). -/
def cavityPadeOp (N : ℕ) (h L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  sineSymbolOp h (fun s ↦ (cavityPadeSymbol N L k s : ℂ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityPadeOp`. -/
theorem cavityPadeOp_def (N : ℕ) (h L k : ℝ) :
    cavityPadeOp N h L k = sineSymbolOp h (fun s ↦ (cavityPadeSymbol N L k s : ℂ)) := rfl

/-- Action of `cavityPadeOp N h L k` on transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityPadeOp_sine {N : ℕ} {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityPadeOp N h L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityPadeSymbol N L k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh _ hs

/-- Padé transmission operator $\mathcal{S}_{01}^{\mathrm{c,pade}(N)}$ on $\Sigma_{01}$. -/
def cavityPadeOp01 (N : ℕ) (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityPadeOp N h (subdomainLen10 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityPadeOp01`. -/
theorem cavityPadeOp01_def (N : ℕ) (ℓ h t k : ℝ) :
    cavityPadeOp01 N ℓ h t k = cavityPadeOp N h (subdomainLen10 ℓ t) k := rfl

/-- Action of `cavityPadeOp01 N ℓ h t k` on transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityPadeOp01_sine {N : ℕ} {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityPadeOp01 N ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityPadeSymbol01 N ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  cavityPadeOp_sine hh hs

/-- Padé transmission operator $\mathcal{S}_{10}^{\mathrm{c,pade}(N)}$ on $\Sigma_{10}$. -/
def cavityPadeOp10 (N : ℕ) (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityPadeOp N h (subdomainLen01 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityPadeOp10`. -/
theorem cavityPadeOp10_def (N : ℕ) (ℓ h t k : ℝ) :
    cavityPadeOp10 N ℓ h t k = cavityPadeOp N h (subdomainLen01 ℓ t) k := rfl

/-- Action of `cavityPadeOp10 N ℓ h t k` on transverse sine modes $s \in \mathbb{S}$ ($h > 0$). -/
theorem cavityPadeOp10_sine {N : ℕ} {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityPadeOp10 N ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityPadeSymbol10 N ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  cavityPadeOp_sine hh hs

/-- **Differential auxiliary-field realization of `\eqref{eq:closed:pade:S}`** on $u(y) = \sin(s y)$
($s \in \mathbb{S}$, $h > 0$, $L \neq 0$, $k \neq 0$). -/
theorem cavityPadeOp_eq_of_auxModes {N : ℕ} {h L k s : ℝ} {C : ℕ → ℂ} (hh : 0 < h)
    (hL : L ≠ 0) (hk : k ≠ 0) (hs : s ∈ fourierFreqSet h)
    (hden : ∀ i < N, (k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i ≠ 0)
    (haux : ∀ i < N, ∀ y ∈ Icc 0 h,
      (((k * L) ^ 2 - Polynomial.padeCotPoleNat N i : ℝ) : ℂ) *
          (C i * Complex.ofReal (Real.sin (s * y))) +
        ((k * L : ℝ) : ℂ) ^ 2 *
          (tangentialLaplacian (fun t ↦ C i * Complex.ofReal (Real.sin (s * t))) y /
            (k : ℂ) ^ 2) =
      (Polynomial.padeCotResidueNat N i : ℂ) * Complex.ofReal (Real.sin (s * y)))
    (y : ℝ) :
    ((1 / L : ℝ) : ℂ) * ((Polynomial.padeCotConstTerm N : ℂ) * Complex.ofReal (Real.sin (s * y)) +
        ∑ i ∈ Finset.range N, C i * Complex.ofReal (Real.sin (s * y))) =
      cavityPadeOp N h L k (fun t ↦ Complex.ofReal (Real.sin (s * t))) y := by
  rw [congrFun (cavityPadeOp_sine hh hs) y, cavityPadeSymbol_def]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hkL_ne : ((k * L : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mul_ne_zero hk hL))
  have hC : ∀ i ∈ Finset.range N,
      C i = ((Polynomial.padeCotResidueNat N i /
        ((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i) : ℝ) : ℂ) := by
    intro i hi
    have hi_lt : i < N := Finset.mem_range.mp hi
    have hden_scaled :
        (((k * L) ^ 2 - Polynomial.padeCotPoleNat N i : ℝ) : ℂ) / ((k * L : ℝ) : ℂ) ^ 2 -
          (s : ℂ) ^ 2 / (k : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have hmul := congrArg (((k * L : ℝ) : ℂ) ^ 2 * ·) h0
      have hsimp : ((k * L : ℝ) : ℂ) ^ 2 *
          ((((k * L) ^ 2 - Polynomial.padeCotPoleNat N i : ℝ) : ℂ) / ((k * L : ℝ) : ℂ) ^ 2 -
            (s : ℂ) ^ 2 / (k : ℂ) ^ 2) =
          (((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i : ℝ) : ℂ) := by
        push_cast; field_simp [hkC, hLC]; ring
      rw [hsimp, mul_zero] at hmul
      exact hden i hi_lt (by exact_mod_cast hmul)
    have hsol := auxMode_eq_div_of_tangentialLaplacian_eq
      (c := (((k * L) ^ 2 - Polynomial.padeCotPoleNat N i : ℝ) : ℂ) / ((k * L : ℝ) : ℂ) ^ 2)
      (d := (Polynomial.padeCotResidueNat N i : ℂ) / ((k * L : ℝ) : ℂ) ^ 2)
      (e := 0) hh hs hden_scaled fun t ht ↦ by
        have ht0 := congrArg (· / ((k * L : ℝ) : ℂ) ^ 2) (haux i hi_lt t ht)
        rw [add_div, mul_div_cancel_left₀ _ hkL_ne] at ht0
        simpa [div_mul_eq_mul_div] using ht0
    have hnum_den :
        ((Polynomial.padeCotResidueNat N i : ℂ) / ((k * L : ℝ) : ℂ) ^ 2 -
            0 * (s : ℂ) ^ 2 / (k : ℂ) ^ 2) /
          ((((k * L) ^ 2 - Polynomial.padeCotPoleNat N i : ℝ) : ℂ) / ((k * L : ℝ) : ℂ) ^ 2 -
            (s : ℂ) ^ 2 / (k : ℂ) ^ 2) =
        ((Polynomial.padeCotResidueNat N i /
          ((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i) : ℝ) : ℂ) := by
      rw [zero_mul, zero_div, sub_zero, ← mul_div_mul_left _ _ hkL_ne,
        mul_div_cancel₀ _ hkL_ne]
      push_cast; field_simp [hkC, hLC]; ring
    exact hsol.trans hnum_den
  have hsum : (∑ i ∈ Finset.range N, C i * Complex.ofReal (Real.sin (s * y))) =
      (∑ i ∈ Finset.range N, ((Polynomial.padeCotResidueNat N i /
        ((k * L) ^ 2 * (1 - s ^ 2 / k ^ 2) - Polynomial.padeCotPoleNat N i) : ℝ) : ℂ)) *
        Complex.ofReal (Real.sin (s * y)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hC i hi]
  rw [hsum]; push_cast; ring

end PadeTC

/-! ### 5. Sections 4.5 and 4.5bis: Imaginary-shift and convex-mixed regularizations -/

section Regularizations

/-- Constant imaginary-shift regularized symbol $\lambda^{\mathrm{r}(\chi)}(s) = \lambda(s) +
i\chi k$ (`\eqref{eq:closed:reg}`). -/
def regularizedSymbol (lam : ℝ → ℝ) (χ k s : ℝ) : ℂ := (lam s : ℂ) + Complex.I * (χ * k)

/-- Definitional expansion of `Papers.arxiv_2205_06518.regularizedSymbol`. -/
theorem regularizedSymbol_def (lam : ℝ → ℝ) (χ k s : ℝ) :
    regularizedSymbol lam χ k s = (lam s : ℂ) + Complex.I * (χ * k) := rfl

@[simp, grind =] theorem regularizedSymbol_re (lam : ℝ → ℝ) (χ k s : ℝ) :
    (regularizedSymbol lam χ k s).re = lam s := by
  rw [regularizedSymbol_def, ← Complex.ofReal_mul]; simp

@[simp, grind =] theorem regularizedSymbol_im (lam : ℝ → ℝ) (χ k s : ℝ) :
    (regularizedSymbol lam χ k s).im = χ * k := by
  rw [regularizedSymbol_def, ← Complex.ofReal_mul]; simp

@[simp] theorem regularizedSymbol_zero_left (lam : ℝ → ℝ) (k s : ℝ) :
    regularizedSymbol lam 0 k s = (lam s : ℂ) := by simp [regularizedSymbol_def]

/-- Constant imaginary-shift regularized operator $\mathcal{S}^{\mathrm{r}(\chi)} = \mathcal{S} +
i\chi k\,\mathrm{Id}$ (`\eqref{eq:closed:reg}`). -/
def regularizedOp (S : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) (χ k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  S + (Complex.I * (χ * k)) • LinearMap.id

/-- Definitional expansion of `Papers.arxiv_2205_06518.regularizedOp`. -/
theorem regularizedOp_def (S : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) (χ k : ℝ) :
    regularizedOp S χ k = S + (Complex.I * (χ * k)) • LinearMap.id := rfl

@[simp, grind =] theorem regularizedOp_apply (S : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) (χ k : ℝ)
    (u : ℝ → ℂ) (y : ℝ) :
    regularizedOp S χ k u y = S u y + Complex.I * (χ * k) * u y := rfl

/-- Agreement of `regularizedOp` with `sineSymbolOp h (regularizedSymbol lam χ k)` on $s \in
\mathbb{S}$ ($h > 0$). -/
theorem regularizedOp_sineSymbolOp_sine {h : ℝ} (hh : 0 < h) (lam : ℝ → ℝ) (χ k : ℝ) {s : ℝ}
    (hs : s ∈ fourierFreqSet h) :
    regularizedOp (sineSymbolOp h (fun t ↦ (lam t : ℂ))) χ k
        (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      sineSymbolOp h (regularizedSymbol lam χ k)
        (fun y ↦ Complex.ofReal (Real.sin (s * y))) := by
  ext y
  rw [regularizedOp_apply, congrFun (sineSymbolOp_sine hh _ hs) y,
    congrFun (sineSymbolOp_sine hh _ hs) y, regularizedSymbol_def, add_mul]

@[simp, grind =] theorem schwarzDenom_regularizedSymbol_im (lam : ℝ → ℝ) (χ k s L : ℝ) :
    (schwarzDenom (regularizedSymbol lam χ k s) (cavityDtNSymbol L k s)).im = χ * k := by
  rw [schwarzDenom_def, Complex.add_im, regularizedSymbol_im, Complex.ofReal_im, add_zero]

/-- **Quantitative lower bound $|\chi k| \le \|d_{ij}(s)\|$ under imaginary regularization**
(`ddm.tex:901–906`). -/
theorem abs_mul_le_norm_schwarzDenom_regularizedSymbol (lam : ℝ → ℝ) (χ k s L : ℝ) :
    |χ * k| ≤ ‖schwarzDenom (regularizedSymbol lam χ k s) (cavityDtNSymbol L k s)‖ := by
  simpa [schwarzDenom_regularizedSymbol_im] using
    Complex.abs_im_le_norm (schwarzDenom (regularizedSymbol lam χ k s) (cavityDtNSymbol L k s))

/-- **Unconditional nonvanishing of $d_{ij}(s)$ under nonzero imaginary regularization**
(`ddm.tex:904–915`). -/
theorem schwarzDenom_regularizedSymbol_ne_zero (lam : ℝ → ℝ) {χ k : ℝ} (hχ : χ ≠ 0) (hk : k ≠ 0)
    (s L : ℝ) :
    schwarzDenom (regularizedSymbol lam χ k s) (cavityDtNSymbol L k s) ≠ 0 :=
  norm_pos_iff.mp ((abs_pos.mpr (mul_ne_zero hχ hk)).trans_le
    (abs_mul_le_norm_schwarzDenom_regularizedSymbol lam χ k s L))

/-- Zero-regularization limit $\lim_{\chi \to 0} \lambda^{\mathrm{r}(\chi)}(s) = \lambda(s)$. -/
theorem tendsto_regularizedSymbol_zero (lam : ℝ → ℝ) (k s : ℝ) :
    Tendsto (fun χ : ℝ ↦ regularizedSymbol lam χ k s) (𝓝 0) (𝓝 (lam s : ℂ)) := by
  have hcont : Continuous (fun χ : ℝ ↦ regularizedSymbol lam χ k s) := by
    simp only [regularizedSymbol_def]; fun_prop
  simpa [regularizedSymbol_zero_left] using (hcont.continuousAt (x := 0)).tendsto

/-- Convex-mixed transmission symbol $\varepsilon\,\lambda^{\mathrm{c}}(s) + (1 - \varepsilon)\,
\lambda^{\mathrm{u}}(s)$ (`\eqref{eq:closed:mixed}`). -/
def mixedSymbol (ε : ℝ) (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) (s : ℝ) : ℂ :=
  (ε : ℂ) * (lamC s : ℂ) + ((1 - ε : ℝ) : ℂ) * lamU s

/-- Definitional expansion of `Papers.arxiv_2205_06518.mixedSymbol`. -/
theorem mixedSymbol_def (ε : ℝ) (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) (s : ℝ) :
    mixedSymbol ε lamC lamU s = (ε : ℂ) * (lamC s : ℂ) + ((1 - ε : ℝ) : ℂ) * lamU s := rfl

@[simp, grind =] theorem mixedSymbol_im (ε : ℝ) (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) (s : ℝ) :
    (mixedSymbol ε lamC lamU s).im = (1 - ε) * (lamU s).im := by
  rw [mixedSymbol_def, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

@[simp] theorem mixedSymbol_one (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) (s : ℝ) :
    mixedSymbol 1 lamC lamU s = (lamC s : ℂ) := by simp [mixedSymbol_def]

@[simp] theorem mixedSymbol_zero (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) (s : ℝ) :
    mixedSymbol 0 lamC lamU s = lamU s := by simp [mixedSymbol_def]

/-- Convex-mixed transmission operator $\varepsilon\,\mathcal{S}^{\mathrm{c}} + (1 - \varepsilon)\,
\mathcal{S}^{\mathrm{u}}$ (`\eqref{eq:closed:mixed}`). -/
def mixedOp (ε : ℝ) (SC SU : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  (ε : ℂ) • SC + ((1 - ε : ℝ) : ℂ) • SU

/-- Definitional expansion of `Papers.arxiv_2205_06518.mixedOp`. -/
theorem mixedOp_def (ε : ℝ) (SC SU : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) :
    mixedOp ε SC SU = (ε : ℂ) • SC + ((1 - ε : ℝ) : ℂ) • SU := rfl

@[simp, grind =] theorem mixedOp_apply (ε : ℝ) (SC SU : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (u : ℝ → ℂ) (y : ℝ) :
    mixedOp ε SC SU u y = (ε : ℂ) * SC u y + ((1 - ε : ℝ) : ℂ) * SU u y := rfl

/-- Operator-level linearity `mixedOp ε (sineSymbolOp h lamC) (sineSymbolOp h lamU) =
sineSymbolOp h (mixedSymbol ε lamC lamU)`. -/
theorem mixedOp_sineSymbolOp (h ε : ℝ) (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) :
    mixedOp ε (sineSymbolOp h (fun s ↦ (lamC s : ℂ))) (sineSymbolOp h lamU) =
      sineSymbolOp h (mixedSymbol ε lamC lamU) := by
  have hfun : mixedSymbol ε lamC lamU =
      (ε : ℂ) • (fun s : ℝ ↦ (lamC s : ℂ)) + ((1 - ε : ℝ) : ℂ) • lamU := by ext s; rfl
  rw [hfun, map_add, map_smul, map_smul, mixedOp_def]

@[simp, grind =] theorem schwarzDenom_mixedSymbol_im (ε : ℝ) (lamC : ℝ → ℝ) (lamU : ℝ → ℂ)
    (L k s : ℝ) :
    (schwarzDenom (mixedSymbol ε lamC lamU s) (cavityDtNSymbol L k s)).im =
      (1 - ε) * (lamU s).im := by
  rw [schwarzDenom_def, Complex.add_im, mixedSymbol_im, Complex.ofReal_im, add_zero]

/-- **Well-posedness of convex-mixed regularization** (`ddm.tex:938–951`): for $\varepsilon \in
(0, 1)$ and $\mathrm{Im}\,\lambda^{\mathrm{u}}(s) \neq 0$, $d_{ij}(s) \neq 0$. -/
theorem schwarzDenom_mixedSymbol_ne_zero {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (lamC : ℝ → ℝ)
    {lamU : ℝ → ℂ} (L k : ℝ) {s : ℝ} (him : (lamU s).im ≠ 0) :
    schwarzDenom (mixedSymbol ε lamC lamU s) (cavityDtNSymbol L k s) ≠ 0 := by
  intro h0
  have him0 := congrArg Complex.im h0
  rw [schwarzDenom_mixedSymbol_im, Complex.zero_im] at him0
  exact mul_ne_zero (sub_pos.mpr hε.2).ne' him him0

/-- Pure-cavity limit $\lim_{\varepsilon \to 1} \lambda^{\mathrm{m}(\varepsilon)}(s) =
\lambda^{\mathrm{c}}(s)$. -/
theorem tendsto_mixedSymbol_one (lamC : ℝ → ℝ) (lamU : ℝ → ℂ) (s : ℝ) :
    Tendsto (fun ε : ℝ ↦ mixedSymbol ε lamC lamU s) (𝓝 1) (𝓝 (lamC s : ℂ)) := by
  have hcont : Continuous (fun ε : ℝ ↦ mixedSymbol ε lamC lamU s) := by
    simp only [mixedSymbol_def]; fun_prop
  simpa [mixedSymbol_one] using (hcont.continuousAt (x := 1)).tendsto

end Regularizations

/-! ### 6. Section 4.6: Estimate for the minimum number of auxiliary unknowns -/

section MinAuxTerms

/-- Acoustic wavelength $\lambda_w = 2\pi / k$ (`ddm.tex:851, 976–988`). -/
def wavelength (k : ℝ) : ℝ := 2 * Real.pi / k

/-- Definitional expansion of `Papers.arxiv_2205_06518.wavelength`. -/
theorem wavelength_def (k : ℝ) : wavelength k = 2 * Real.pi / k := rfl

/-- Strict positivity of `wavelength k` for $k > 0$. -/
theorem wavelength_pos {k : ℝ} (hk : 0 < k) : 0 < wavelength k := by
  rw [wavelength_def]; positivity

/-- Scaling identity $2 L / \lambda_w = k L / \pi$. -/
theorem two_mul_div_wavelength (L k : ℝ) : 2 * L / wavelength k = k * L / Real.pi := by
  rw [wavelength_def, div_div_eq_mul_div]; field_simp [Real.pi_ne_zero]

/-- **Propagating-pole positivity characterization** (`\eqref{eq:closed:nmin:poles}`,
`\eqref{eq:closed:nmin:pos}`, `\eqref{eq:closed:nmin:range}`): for $L > 0, k > 0$,
$k^2 - (n\pi / L)^2 > 0 \iff n < 2 L / \lambda_w$. -/
theorem pos_pole_iff_lt_two_mul_div_wavelength {L k : ℝ} (hL : 0 < L) (hk : 0 < k) (n : ℕ) :
    0 < k ^ 2 - ((n : ℝ) * Real.pi / L) ^ 2 ↔ (n : ℝ) < 2 * L / wavelength k := by
  rw [sub_pos, two_mul_div_wavelength]
  have hnn : 0 ≤ (n : ℝ) * Real.pi / L := by positivity
  have hsq : ((n : ℝ) * Real.pi / L) ^ 2 < k ^ 2 ↔ (n : ℝ) * Real.pi / L < k :=
    ⟨fun h ↦ by nlinarith, fun h ↦ pow_lt_pow_left₀ h hnn two_ne_zero⟩
  rw [hsq, div_lt_iff₀ hL, lt_div_iff₀ Real.pi_pos]

/-- Interval characterization $0 < n < 2 L / \lambda_w$ (`\eqref{eq:closed:nmin:range}`). -/
theorem pos_and_pos_pole_iff_mem_Ioo {L k : ℝ} (hL : 0 < L) (hk : 0 < k) (n : ℕ) :
    0 < n ∧ 0 < k ^ 2 - ((n : ℝ) * Real.pi / L) ^ 2 ↔
      (n : ℝ) ∈ Ioo 0 (2 * L / wavelength k) := by
  rw [pos_pole_iff_lt_two_mul_div_wavelength hL hk n, mem_Ioo, Nat.cast_pos]

/-- Minimum pole-criterion auxiliary-term count $N_{\min}^{\mathrm{pole}} =
\lceil 2 L / \lambda_w \rceil$ (`\eqref{eq:closed:nmin}`). -/
def minPoleAuxTerms (L k : ℝ) : ℕ := Nat.ceil (2 * L / wavelength k)

/-- Definitional expansion of `Papers.arxiv_2205_06518.minPoleAuxTerms`. -/
theorem minPoleAuxTerms_def (L k : ℝ) :
    minPoleAuxTerms L k = Nat.ceil (2 * L / wavelength k) := rfl

/-- For $L > 0$ and $k > 0$, `1 ≤ minPoleAuxTerms L k`. -/
theorem one_le_minPoleAuxTerms {L k : ℝ} (hL : 0 < L) (hk : 0 < k) :
    1 ≤ minPoleAuxTerms L k := by
  rw [minPoleAuxTerms_def, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  exact div_pos (mul_pos two_pos hL) (wavelength_pos hk)

/-- Finite set `{n ∈ ℕ | 0 < n < minPoleAuxTerms L k}` of positive-$s^2$ DtN pole indices. -/
def propagatingPoleFinset (L k : ℝ) : Finset ℕ := Finset.Ioo 0 (minPoleAuxTerms L k)

/-- Definitional expansion of `Papers.arxiv_2205_06518.propagatingPoleFinset`. -/
theorem propagatingPoleFinset_def (L k : ℝ) :
    propagatingPoleFinset L k = Finset.Ioo 0 (minPoleAuxTerms L k) := rfl

/-- **Exact characterization of `propagatingPoleFinset`** for $L > 0, k > 0$, and $n \in
\mathbb{N}$: `n ∈ propagatingPoleFinset L k ↔ 0 < n ∧ 0 < k ^ 2 - (n * π / L) ^ 2`. -/
theorem mem_propagatingPoleFinset_iff {L k : ℝ} (hL : 0 < L) (hk : 0 < k) (n : ℕ) :
    n ∈ propagatingPoleFinset L k ↔ 0 < n ∧ 0 < k ^ 2 - ((n : ℝ) * Real.pi / L) ^ 2 := by
  rw [propagatingPoleFinset_def, Finset.mem_Ioo, minPoleAuxTerms_def, Nat.lt_ceil,
    pos_pole_iff_lt_two_mul_div_wavelength hL hk n]

/-- Exact cardinality `(propagatingPoleFinset L k).card = minPoleAuxTerms L k - 1`. -/
theorem card_propagatingPoleFinset_eq (L k : ℝ) :
    (propagatingPoleFinset L k).card = minPoleAuxTerms L k - 1 := by
  rw [propagatingPoleFinset_def, Nat.card_Ioo, Nat.sub_zero]

/-- Strict upper bound `(propagatingPoleFinset L k).card < minPoleAuxTerms L k` for $L > 0, k > 0$.
-/
theorem card_propagatingPoleFinset_lt_minPoleAuxTerms {L k : ℝ} (hL : 0 < L) (hk : 0 < k) :
    (propagatingPoleFinset L k).card < minPoleAuxTerms L k := by
  have h1 := one_le_minPoleAuxTerms hL hk
  rw [card_propagatingPoleFinset_eq]; omega

/-- Upper bound `(propagatingPoleFinset L k).card ≤ minPoleAuxTerms L k`. -/
theorem card_propagatingPoleFinset_le_minPoleAuxTerms (L k : ℝ) :
    (propagatingPoleFinset L k).card ≤ minPoleAuxTerms L k := by
  rw [card_propagatingPoleFinset_eq]; exact Nat.sub_le _ 1

end MinAuxTerms

end Papers.arxiv_2205_06518

end
