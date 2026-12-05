module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zikang Dong, Bin Wei, "A note on the large
   values of $|\zeta^{(\ell)}(1+{\rm i}t)|$", arXiv:2203.16086,
   https://arxiv.org/abs/2203.16086. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2203_16086.ResonatorMertens

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Fourier.Decay

/-!
# Resonator Polynomial, Smooth Weight Function, and Moment Asymptotics

This module formalizes the maximal derivative $Z^{(\ell)}(T)$ of the Riemann zeta function on
$[T, 2T]$, the smooth compactly supported weight function $\phi$ and the rapid decay of its
Fourier transform $\widehat{\phi}$, the resonator polynomial $R(t)$ and moment integrals
$M_1(R, T)$ and $M_2(R, T)$, the parameter bounds $\mathcal{P} \le \sqrt{T}$ and
$|\mathcal{M}| \le T^{1/4}$, the ratio inequality $Z^{(\ell)}(T) \ge |M_2(R, T)| / M_1(R, T)$,
and the diagonal/off-diagonal moment expansions.

## Main declarations

- `Papers.arxiv_2203_16086.zetaDerivMax`, `Papers.arxiv_2203_16086.exists_eq_zetaDerivMax`,
  `Papers.arxiv_2203_16086.norm_iteratedDeriv_riemannZeta_le_zetaDerivMax`: maximal derivative
  $Z^{(\ell)}(T)$ on $[T, 2T]$ and attainment by compactness.
- `Papers.arxiv_2203_16086.resonanceWeight`, `Papers.arxiv_2203_16086.resonanceWeightFourier`,
  `Papers.arxiv_2203_16086.exists_abs_pow_mul_norm_resonanceWeightFourier_le`: smooth weight
  function supported in $[1, 2]$ and rapid decay of $\widehat{\phi}(u)$.
- `Papers.arxiv_2203_16086.resonatorParamX`, `Papers.arxiv_2203_16086.resonatorParamB`,
  `Papers.arxiv_2203_16086.resonatorPoly`, `Papers.arxiv_2203_16086.resonatorMomentOne`,
  `Papers.arxiv_2203_16086.resonatorMomentTwo`,
  `Papers.arxiv_2203_16086.norm_resonatorMomentTwo_div_resonatorMomentOne_le_zetaDerivMax`:
  resonator polynomial, moment integrals, and ratio bound (`\eqref{z^(l)}`).
- `Papers.arxiv_2203_16086.resonatorModulus_le_sqrt`,
  `Papers.arxiv_2203_16086.resonatorSet_card_le_rpow`: prime-product modulus and cardinality
  upper bounds for $x = \log T / (3 \log_2 T)$ and $b = \lfloor \log_2 T \rfloor$.
- `Papers.arxiv_2203_16086.abs_resonatorMomentOne_sub_le`,
  `Papers.arxiv_2203_16086.dirichletPolyMoment`,
  `Papers.arxiv_2203_16086.norm_dirichletPolyMoment_sub_diagonal_le`,
  `Papers.arxiv_2203_16086.norm_resonatorMomentTwo_sub_dirichletPolyMoment_le`: asymptotic
  evaluation of $M_1(R, T)$ (`\eqref{qe531}`, `\eqref{qe532}`), uniform Dirichlet polynomial moment
  (`\eqref{qe533}`), and moment-difference transfer bound.

## Source correspondence

- `main.tex`:
  - Maximal derivative $Z^{(\ell)}(T)$ (lines 200–201): `Papers.arxiv_2203_16086.zetaDerivMax`.
  - Smooth weight $\phi$ and Fourier transform decay (lines 380–383):
    `Papers.arxiv_2203_16086.resonanceWeight`, `Papers.arxiv_2203_16086.resonanceWeightFourier`,
    `Papers.arxiv_2203_16086.exists_abs_pow_mul_norm_resonanceWeightFourier_le`.
  - Resonator parameters, $\mathcal{P} \le \sqrt{T}$, moments $M_1, M_2$, and ratio bound
    `\eqref{z^(l)}` (lines 385–397): `Papers.arxiv_2203_16086.resonatorModulus_le_sqrt`,
    `Papers.arxiv_2203_16086.norm_resonatorMomentTwo_div_resonatorMomentOne_le_zetaDerivMax`.
  - Off-diagonal decay `\eqref{qe531}`, $M_1(R, T)$ asymptotic `\eqref{qe532}`, and Dirichlet
    moment expansion `\eqref{qe533}` (lines 399–437):
    `Papers.arxiv_2203_16086.abs_resonatorMomentOne_sub_le`,
    `Papers.arxiv_2203_16086.norm_dirichletPolyMoment_sub_diagonal_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform Topology

namespace Papers.arxiv_2203_16086

/-! ### Maximal Derivative of the Riemann Zeta Function on `[T, 2T]` -/

section ZetaDerivMax

/-- The supremum of $|\zeta^{(\ell)}(1 + \mathrm{i} t)|$ over $t \in [T, 2T]$. -/
@[expose] noncomputable def zetaDerivMax (ℓ : ℕ) (T : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I)‖) ''
    Set.Icc T (2 * T))

/-- Definitional equation for `zetaDerivMax`. -/
lemma zetaDerivMax_def (ℓ : ℕ) (T : ℝ) :
    zetaDerivMax ℓ T =
      sSup ((fun t : ℝ ↦ ‖iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I)‖) ''
        Set.Icc T (2 * T)) := rfl

private lemma analyticOnNhd_iteratedDeriv_riemannZeta (ℓ : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv ℓ riemannZeta) ({1}ᶜ) := by
  induction ℓ with
  | zero => simpa only [iteratedDeriv_zero] using analyticOn_riemannZeta
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

private lemma continuousOn_norm_iteratedDeriv_riemannZeta (ℓ : ℕ) {T : ℝ} (hT : 0 < T) :
    ContinuousOn
      (fun t : ℝ ↦ ‖iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I)‖)
      (Set.Icc T (2 * T)) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) (Set.Icc T (2 * T)) ({1}ᶜ) :=
    fun t ht h1 ↦ by
      have him := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im] at him
      simp only [Complex.one_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, zero_add] at him
      linarith [ht.1]
  have hcont_line : Continuous (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  exact ((analyticOnNhd_iteratedDeriv_riemannZeta ℓ).continuousOn.comp
    hcont_line.continuousOn hmaps).norm

/-- Pointwise upper bound by `zetaDerivMax ℓ T` on $[T, 2T]$ for $T > 0$. -/
theorem norm_iteratedDeriv_riemannZeta_le_zetaDerivMax {ℓ : ℕ} {T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Set.Icc T (2 * T)) :
    ‖iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I)‖ ≤ zetaDerivMax ℓ T := by
  rw [zetaDerivMax_def]
  have hbdd : BddAbove
      ((fun s : ℝ ↦ ‖iteratedDeriv ℓ riemannZeta (1 + (s : ℂ) * Complex.I)‖) ''
        Set.Icc T (2 * T)) :=
    isCompact_Icc.bddAbove_image (continuousOn_norm_iteratedDeriv_riemannZeta ℓ hT)
  exact le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- For $T > 0$, `zetaDerivMax ℓ T` is attained at some $t \in [T, 2T]$. -/
theorem exists_eq_zetaDerivMax {ℓ : ℕ} {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Icc T (2 * T),
      ‖iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I)‖ = zetaDerivMax ℓ T := by
  have hne : (Set.Icc T (2 * T)).Nonempty := ⟨T, le_rfl, by linarith⟩
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuousOn_norm_iteratedDeriv_riemannZeta ℓ hT)
  refine ⟨t₀, ht₀, le_antisymm (norm_iteratedDeriv_riemannZeta_le_zetaDerivMax hT ht₀) ?_⟩
  rw [zetaDerivMax_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hmax hs

/-- Nonnegativity of `zetaDerivMax ℓ T` for $T > 0$. -/
theorem zetaDerivMax_nonneg {ℓ : ℕ} {T : ℝ} (hT : 0 < T) : 0 ≤ zetaDerivMax ℓ T :=
  (norm_nonneg _).trans (norm_iteratedDeriv_riemannZeta_le_zetaDerivMax hT ⟨le_rfl, by linarith⟩)

end ZetaDerivMax

/-! ### Smooth Weight Function and Rapid Decay of Its Fourier Transform -/

section SmoothWeight

private noncomputable def resonanceBump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smooth compactly supported weight function $\phi : \mathbb{R} \to \mathbb{R}$ supported in
$[1, 2]$ and identically $1$ on $(5/4, 7/4)$. -/
noncomputable def resonanceWeight : ℝ → ℝ := resonanceBump

/-- Nonnegativity of `resonanceWeight`. -/
theorem resonanceWeight_nonneg (t : ℝ) : 0 ≤ resonanceWeight t :=
  resonanceBump.nonneg

/-- Upper bound `resonanceWeight t ≤ 1`. -/
theorem resonanceWeight_le_one (t : ℝ) : resonanceWeight t ≤ 1 :=
  resonanceBump.le_one

/-- `resonanceWeight t = 1` for $t \in (5/4, 7/4)$. -/
theorem resonanceWeight_eq_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (5 / 4 : ℝ) (7 / 4)) :
    resonanceWeight t = 1 := by
  refine resonanceBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp [resonanceBump]
  constructor <;> linarith [ht.1, ht.2]

/-- `resonanceWeight t = 0` outside $[1, 2]$. -/
theorem resonanceWeight_eq_zero_of_notMem_Icc {t : ℝ} (ht : t ∉ Set.Icc (1 : ℝ) 2) :
    resonanceWeight t = 0 := by
  refine resonanceBump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  dsimp [resonanceBump]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

/-- `resonanceWeight` is $C^\infty$ smooth. -/
theorem contDiff_resonanceWeight : ContDiff ℝ ∞ resonanceWeight :=
  resonanceBump.contDiff

/-- `resonanceWeight` has compact support. -/
theorem hasCompactSupport_resonanceWeight : HasCompactSupport resonanceWeight :=
  resonanceBump.hasCompactSupport

private lemma continuous_resonanceWeight : Continuous resonanceWeight :=
  contDiff_resonanceWeight.continuous

private lemma integrable_resonanceWeight : Integrable resonanceWeight :=
  continuous_resonanceWeight.integrable_of_hasCompactSupport hasCompactSupport_resonanceWeight

/-- The Fourier transform
$\widehat{\phi}(u) = \int_{\mathbb{R}} \phi(t) e^{-\mathrm{i} u t} \, \mathrm{d}t$. -/
@[expose] noncomputable def resonanceWeightFourier (u : ℝ) : ℂ :=
  ∫ t : ℝ, (resonanceWeight t : ℂ) * Complex.exp (-((u : ℂ) * (t : ℂ) * Complex.I))

/-- Definitional equation for `resonanceWeightFourier`. -/
lemma resonanceWeightFourier_def (u : ℝ) :
    resonanceWeightFourier u =
      ∫ t : ℝ, (resonanceWeight t : ℂ) * Complex.exp (-((u : ℂ) * (t : ℂ) * Complex.I)) := rfl

private lemma resonanceWeightFourier_zero_eq_ofReal :
    resonanceWeightFourier 0 = ((∫ t : ℝ, resonanceWeight t : ℝ) : ℂ) := by
  rw [resonanceWeightFourier_def]
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  exact integral_ofReal

/-- Strict positivity of $\mathrm{Re}\,\widehat{\phi}(0)$. -/
theorem resonanceWeightFourier_zero_re_pos : 0 < (resonanceWeightFourier 0).re := by
  rw [resonanceWeightFourier_zero_eq_ofReal, Complex.ofReal_re]
  refine integral_pos_of_integrable_nonneg_ne_zero continuous_resonanceWeight
    integrable_resonanceWeight resonanceWeight_nonneg (x := 3 / 2) ?_
  rw [resonanceWeight_eq_one_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
  exact one_ne_zero

/-- The imaginary part of $\widehat{\phi}(0)$ vanishes. -/
theorem resonanceWeightFourier_zero_im_eq_zero : (resonanceWeightFourier 0).im = 0 := by
  rw [resonanceWeightFourier_zero_eq_ofReal, Complex.ofReal_im]

/-- Rapid decay of $\widehat{\phi}(u)$: for every $\alpha \in \mathbb{N}$, there exists $C > 0$
such that $|u|^\alpha \|\widehat{\phi}(u)\| \le C$ for all $u \in \mathbb{R}$. -/
theorem exists_abs_pow_mul_norm_resonanceWeightFourier_le (α : ℕ) :
    ∃ C > (0 : ℝ), ∀ u : ℝ, |u| ^ α * ‖resonanceWeightFourier u‖ ≤ C := by
  let f : ℝ → ℂ := fun t ↦ (resonanceWeight t : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp contDiff_resonanceWeight
  have hsupp : HasCompactSupport f :=
    hasCompactSupport_resonanceWeight.comp_left Complex.ofReal_zero
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := TauCeti.exists_norm_pow_mul_norm_fourier_le hf hsupp α
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine ⟨(2 * Real.pi) ^ α * C₀, by positivity, fun u ↦ ?_⟩
  have hfourier_eq : resonanceWeightFourier u = 𝓕 f ((2 * Real.pi)⁻¹ • u) := by
    rw [← TauCeti.integral_exp_smul_eq_fourier f u, resonanceWeightFourier_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [f, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hbound := hdecay ((2 * Real.pi)⁻¹ • u)
  rw [← hfourier_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr h2pi_pos), mul_pow, inv_pow] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (pow_nonneg h2pi_pos.le α)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero α h2pi_pos.ne'), one_mul] at hmul
  exact hmul

end SmoothWeight

/-! ### Resonator Polynomial, Parameter Bounds, and Moment Estimates -/

section ResonatorMoments

/-- Resonator prime cutoff $x(T) = \frac{\log T}{3 \log_2 T}$. -/
@[expose] noncomputable def resonatorParamX (T : ℝ) : ℝ :=
  Real.log T / (3 * Real.log (Real.log T))

/-- Definitional equation for `resonatorParamX`. -/
lemma resonatorParamX_def (T : ℝ) :
    resonatorParamX T = Real.log T / (3 * Real.log (Real.log T)) := rfl

/-- Resonator prime-power exponent bound $b(T) = \lfloor \log_2 T \rfloor_+$. -/
@[expose] noncomputable def resonatorParamB (T : ℝ) : ℕ :=
  ⌊Real.log (Real.log T)⌋₊

/-- Definitional equation for `resonatorParamB`. -/
lemma resonatorParamB_def (T : ℝ) :
    resonatorParamB T = ⌊Real.log (Real.log T)⌋₊ := rfl

/-- The resonator Dirichlet polynomial $R(t) = \sum_{m \in \mathcal{M}(x, b)} m^{\mathrm{i} t}$. -/
@[expose] noncomputable def resonatorPoly (x : ℝ) (b : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ resonatorSet x b, (m : ℂ) ^ ((t : ℂ) * Complex.I)

/-- Definitional equation for `resonatorPoly`. -/
lemma resonatorPoly_def (x : ℝ) (b : ℕ) (t : ℝ) :
    resonatorPoly x b t = ∑ m ∈ resonatorSet x b, (m : ℂ) ^ ((t : ℂ) * Complex.I) := rfl

/-- The first resonator moment
$M_1(R, T) = \int_{\mathbb{R}} |R(t)|^2 \phi(t / T) \, \mathrm{d}t$. -/
@[expose] noncomputable def resonatorMomentOne (x : ℝ) (b : ℕ) (T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T)

/-- Definitional equation for `resonatorMomentOne`. -/
lemma resonatorMomentOne_def (x : ℝ) (b : ℕ) (T : ℝ) :
    resonatorMomentOne x b T = ∫ t : ℝ, ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) := rfl

/-- Nonnegativity of `resonatorMomentOne`. -/
theorem resonatorMomentOne_nonneg (x : ℝ) (b : ℕ) (T : ℝ) : 0 ≤ resonatorMomentOne x b T := by
  rw [resonatorMomentOne_def]
  exact integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (resonanceWeight_nonneg _)

/-- The second resonator moment
$M_2(R, T) = \int_{\mathbb{R}} (-1)^\ell \zeta^{(\ell)}(1 + \mathrm{i} t) |R(t)|^2 \phi(t / T)
\, \mathrm{d}t$. -/
@[expose] noncomputable def resonatorMomentTwo (x : ℝ) (b ℓ : ℕ) (T : ℝ) : ℂ :=
  ∫ t : ℝ, (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) *
    ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ)

/-- Definitional equation for `resonatorMomentTwo`. -/
lemma resonatorMomentTwo_def (x : ℝ) (b ℓ : ℕ) (T : ℝ) :
    resonatorMomentTwo x b ℓ T =
      ∫ t : ℝ, (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) *
        ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ) := rfl

private lemma continuous_finset_sum_of {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_resonatorPoly (x : ℝ) (b : ℕ) : Continuous (resonatorPoly x b) := by
  rw [funext (resonatorPoly_def x b)]
  refine continuous_finset_sum_of _ fun m hm ↦ ?_
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_resonatorSet hm).ne'
  exact Continuous.const_cpow (by fun_prop) (Or.inl hm_ne)

private lemma resonanceWeight_div_eq_zero_of_notMem_Icc {T t : ℝ} (hT : 0 < T)
    (ht : t ∉ Set.Icc T (2 * T)) : resonanceWeight (t / T) = 0 := by
  apply resonanceWeight_eq_zero_of_notMem_Icc
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht ⊢
  rcases ht with hlt | hgt
  · exact Or.inl ((div_lt_one hT).mpr (by linarith))
  · exact Or.inr ((lt_div_iff₀ hT).mpr (by linarith))

private lemma integrable_resonatorWeight_div {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ ↦ resonanceWeight (t / T)) := by
  have hcont : Continuous (fun t : ℝ ↦ resonanceWeight (t / T)) :=
    continuous_resonanceWeight.comp (continuous_id.div_const T)
  have hsupp : HasCompactSupport (fun t : ℝ ↦ resonanceWeight (t / T)) :=
    HasCompactSupport.intro (isCompact_Icc (a := T) (b := 2 * T)) fun t ht ↦
      resonanceWeight_div_eq_zero_of_notMem_Icc hT ht
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma integrable_norm_sq_resonatorPoly_mul_weight (x : ℝ) (b : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ ↦ ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T)) := by
  let w : ℝ → ℝ := fun t ↦ ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T)
  have hcont : Continuous w :=
    ((continuous_resonatorPoly x b).norm.pow 2).mul
      (continuous_resonanceWeight.comp (continuous_id.div_const T))
  have hsupp : HasCompactSupport w :=
    HasCompactSupport.intro (isCompact_Icc (a := T) (b := 2 * T)) fun t ht ↦ by
      simp [w, resonanceWeight_div_eq_zero_of_notMem_Icc hT ht]
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Ratio inequality $\|M_2(R, T)\| / M_1(R, T) \le Z^{(\ell)}(T)$ for all $x \in \mathbb{R}$,
$b, \ell \in \mathbb{N}$, and $T > 0$ (including when $M_1(R, T) = 0$ by totalized division). -/
theorem norm_resonatorMomentTwo_div_resonatorMomentOne_le_zetaDerivMax
    {x : ℝ} {b ℓ : ℕ} {T : ℝ} (hT : 0 < T) :
    ‖resonatorMomentTwo x b ℓ T‖ / resonatorMomentOne x b T ≤ zetaDerivMax ℓ T := by
  rcases eq_or_lt_of_le (resonatorMomentOne_nonneg x b T) with h0 | hpos
  · rw [← h0, div_zero]
    exact zetaDerivMax_nonneg hT
  · rw [div_le_iff₀ hpos]
    let w : ℝ → ℝ := fun t ↦ ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T)
    have hint_w : Integrable (fun t : ℝ ↦ zetaDerivMax ℓ T * w t) :=
      (integrable_norm_sq_resonatorPoly_mul_weight x b hT).const_mul _
    have hbound : ∀ t : ℝ,
        ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) * (w t : ℂ)‖ ≤
          zetaDerivMax ℓ T * w t := by
      intro t
      have hw_nn : 0 ≤ w t := mul_nonneg (sq_nonneg _) (resonanceWeight_nonneg _)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
      by_cases ht : t ∈ Set.Icc T (2 * T)
      · exact mul_le_mul_of_nonneg_right
          (norm_iteratedDeriv_riemannZeta_le_zetaDerivMax hT ht) hw_nn
      · simp [w, resonanceWeight_div_eq_zero_of_notMem_Icc hT ht]
    rw [resonatorMomentTwo_def, resonatorMomentOne_def, ← integral_const_mul]
    exact norm_integral_le_of_norm_le hint_w (ae_of_all _ hbound)

private lemma sum_log_resonatorPrimes_eq_theta (x : ℝ) :
    ∑ p ∈ resonatorPrimes x, Real.log (p : ℝ) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, resonatorPrimes_def]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨Nat.zero_le p, h2⟩, hp⟩,
    fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.pos, h2⟩, hp⟩⟩

private lemma card_resonatorPrimes_eq_primeCounting (x : ℝ) :
    (resonatorPrimes x).card = (⌊x⌋₊).primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, resonatorPrimes_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le h2, hp⟩,
    fun ⟨h2, hp⟩ ↦ ⟨⟨hp.pos, Nat.le_of_lt_succ h2⟩, hp⟩⟩

private lemma resonator_params_large_bounds {T : ℝ} (hT : Real.exp (Real.exp 10) ≤ T) :
    10 ≤ Real.log T ∧ 10 ≤ Real.log (Real.log T) ∧
      10 ≤ resonatorParamX T ∧ 10 ≤ resonatorParamB T ∧
      (Real.log (Real.log T)) ^ 2 ≤ resonatorParamX T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL_ge_exp10 : Real.exp 10 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 10) hL_ge_exp10
  have hLL_ge10 : 10 ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge_exp10
  have hLL_pos : 0 < Real.log (Real.log T) := by linarith
  have he10_ge : (22000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2718281828 / 1000000000 : ℝ) ^ (10 : ℕ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
    norm_num at h1
    linarith
  have hL_ge22000 : 22000 ≤ Real.log T := he10_ge.trans hL_ge_exp10
  set L : ℝ := Real.log T
  set u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt L))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos))
  have hu2 : u ^ 2 = Real.sqrt (Real.sqrt L) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = Real.sqrt L := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt L := by rw [hu2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hu8 : u ^ 8 = L := by
    calc u ^ 8 = (u ^ 4) ^ 2 := by ring
      _ = L := by rw [hu4, Real.sq_sqrt hL_pos.le]
  have hlog_u : Real.log u ≤ u / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
    rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hLL_le_u : Real.log L ≤ 3 * u := by
    have hL_eq : Real.log L = 8 * Real.log u := by
      rw [← hu8, Real.log_pow]
      norm_num
    have h8e : 8 * (u / Real.exp 1) ≤ 3 * u := by
      rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  have hLL4 : (Real.log L) ^ 4 ≤ 81 * Real.sqrt L := by
    calc (Real.log L) ^ 4 ≤ (3 * u) ^ 4 := pow_le_pow_left₀ hLL_pos.le hLL_le_u 4
      _ = 81 * u ^ 4 := by ring
      _ = 81 * Real.sqrt L := by rw [hu4]
  have hsqrtL_ge : 148 ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 148)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtL_le : Real.sqrt L ≤ L / 148 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.sq_sqrt hL_pos.le]
  have hLL3_le : 3 * (Real.log L) ^ 3 ≤ L := by
    have h4 : 10 * (Real.log L) ^ 3 ≤ (Real.log L) ^ 4 := by
      calc 10 * (Real.log L) ^ 3 ≤ Real.log L * (Real.log L) ^ 3 :=
            mul_le_mul_of_nonneg_right hLL_ge10 (pow_nonneg hLL_pos.le 3)
        _ = (Real.log L) ^ 4 := by ring
    linarith
  have hLL2_le_x : (Real.log L) ^ 2 ≤ resonatorParamX T := by
    rw [resonatorParamX_def, le_div_iff₀ (by linarith)]
    calc (Real.log L) ^ 2 * (3 * Real.log L) = 3 * (Real.log L) ^ 3 := by ring
      _ ≤ L := hLL3_le
  refine ⟨by linarith, hLL_ge10, ?_, Nat.le_floor hLL_ge10, hLL2_le_x⟩
  have h100 : (10 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith
  linarith

/-- Modulus bound $\mathcal{P}(x(T), b(T)) \le \sqrt{T}$ for sufficiently large $T$. -/
theorem resonatorModulus_le_sqrt :
    ∀ᶠ T in atTop,
      (resonatorModulus (resonatorParamX T) (resonatorParamB T) : ℝ) ≤ Real.sqrt T := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 10))] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  obtain ⟨hL10, hLL10, hx10, hb10, _⟩ := resonator_params_large_bounds hT
  set x := resonatorParamX T
  set b := resonatorParamB T
  have hx_nn : 0 ≤ x := by linarith
  have hP_pos : (0 : ℝ) < (resonatorModulus x b : ℝ) :=
    Nat.cast_pos.mpr (resonatorModulus_pos x b)
  have hlogP : Real.log (resonatorModulus x b : ℝ) = ((b - 1 : ℕ) : ℝ) * Chebyshev.theta x := by
    rw [resonatorModulus_def, Nat.cast_prod]
    simp_rw [Nat.cast_pow]
    rw [Real.log_prod fun p hp ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (mem_resonatorPrimes.mp hp).2.2.ne_zero)]
    simp_rw [Real.log_pow, ← mul_sum, sum_log_resonatorPrimes_eq_theta]
  have hb_le : ((b - 1 : ℕ) : ℝ) ≤ Real.log (Real.log T) := by
    have h1 : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.sub_le b 1)
    exact h1.trans (Nat.floor_le (by linarith))
  have hlog4_le : Real.log 4 ≤ 3 / 2 := by
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hpow : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      rw [hpow, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hlog_bound : Real.log (resonatorModulus x b : ℝ) ≤ Real.log (Real.sqrt T) := by
    rw [hlogP, Real.log_sqrt hT_pos.le]
    calc ((b - 1 : ℕ) : ℝ) * Chebyshev.theta x
        ≤ Real.log (Real.log T) * (Real.log 4 * x) :=
          mul_le_mul hb_le (Chebyshev.theta_le_log4_mul_x hx_nn)
            (Chebyshev.theta_nonneg x) (by linarith)
      _ = (Real.log 4 / 3) * Real.log T := by
          dsimp [x, resonatorParamX]
          field_simp [(by linarith : Real.log (Real.log T) ≠ 0)]
      _ ≤ (1 / 2 : ℝ) * Real.log T :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.log T / 2 := by ring
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rwa [Real.exp_log hP_pos, Real.exp_log (Real.sqrt_pos.mpr hT_pos)] at hexp

private lemma tendsto_resonatorParamX_atTop : Tendsto resonatorParamX atTop atTop := by
  have hll : Tendsto (fun T : ℝ ↦ (Real.log (Real.log T)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine tendsto_atTop_mono' atTop ?_ hll
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 10))] with T hT
  exact (resonator_params_large_bounds hT).2.2.2.2

/-- Cardinality bound $|\mathcal{M}(x(T), b(T))| \le T^{1/4}$ for sufficiently large $T$. -/
theorem resonatorSet_card_le_rpow :
    ∀ᶠ T in atTop,
      ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
  have hpi_ev : ∀ᶠ T in atTop,
      ((⌊resonatorParamX T⌋₊).primeCounting : ℝ) ≤
        (Real.log 4 + 1 / 100) * resonatorParamX T / Real.log (resonatorParamX T) :=
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 100) (by norm_num)).filter_mono
      tendsto_resonatorParamX_atTop
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 10)), hpi_ev] with T hT hpi_raw
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  obtain ⟨hL10, hLL10, hx10, hb10, hLL2_le_x⟩ := resonator_params_large_bounds hT
  set x := resonatorParamX T
  set b := resonatorParamB T
  have hb1 : 1 ≤ b := by omega
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hcard_eq : ((resonatorSet x b).card : ℝ) = (b : ℝ) ^ (resonatorPrimes x).card := by
    rw [resonatorSet_card hb1, Nat.cast_pow]
  have hcard_pos : (0 : ℝ) < ((resonatorSet x b).card : ℝ) := by
    rw [hcard_eq]
    exact pow_pos hb_pos _
  have hpi_le : ((resonatorPrimes x).card : ℝ) ≤
      (Real.log 4 + 1 / 100) * x / Real.log x := by
    rw [card_resonatorPrimes_eq_primeCounting]
    exact hpi_raw
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log (Real.log (Real.log T)) :=
    Real.log_le_log hb_pos (Nat.floor_le (by linarith))
  have hratio_le : Real.log (Real.log (Real.log T)) / Real.log x ≤ 1 / 2 := by
    have h1 : 2 * Real.log (Real.log (Real.log T)) ≤ Real.log x := by
      have h2 := Real.log_le_log (sq_pos_of_pos (by linarith : 0 < Real.log (Real.log T))) hLL2_le_x
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    rw [div_le_div_iff₀ hlogx_pos (by norm_num)]
    linarith
  have hlog4_bound : Real.log 4 + 1 / 100 ≤ 7 / 5 := by
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hpow : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      rw [hpow, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hlog_card : Real.log ((resonatorSet x b).card : ℝ) ≤ Real.log (T ^ (1 / 4 : ℝ)) := by
    rw [hcard_eq, Real.log_pow, Real.log_rpow hT_pos]
    have hlll_nn : 0 ≤ Real.log (Real.log (Real.log T)) := Real.log_nonneg (by linarith)
    have hll1 : 1 ≤ Real.log (Real.log T) := by linarith
    calc ((resonatorPrimes x).card : ℝ) * Real.log (b : ℝ)
        ≤ ((Real.log 4 + 1 / 100) * x / Real.log x) * Real.log (Real.log (Real.log T)) :=
          mul_le_mul hpi_le hlogb_le (Real.log_nonneg (by linarith)) (by positivity)
      _ = ((Real.log 4 + 1 / 100) / 3) * (Real.log (Real.log (Real.log T)) / Real.log x) *
            (Real.log T / Real.log (Real.log T)) := by
          dsimp [x, resonatorParamX]
          field_simp [(by linarith : Real.log (Real.log T) ≠ 0), hlogx_pos.ne']
      _ ≤ ((7 / 5 : ℝ) / 3) * (1 / 2 : ℝ) * Real.log T := by
          have hdiv_le : (Real.log 4 + 1 / 100) / 3 ≤ (7 / 5 : ℝ) / 3 := by gcongr
          have hL_div_le : Real.log T / Real.log (Real.log T) ≤ Real.log T :=
            div_le_self (by linarith) hll1
          have hmul_le : ((Real.log 4 + 1 / 100) / 3) *
              (Real.log (Real.log (Real.log T)) / Real.log x) ≤ ((7 / 5 : ℝ) / 3) * (1 / 2 : ℝ) :=
            mul_le_mul hdiv_le hratio_le (div_nonneg hlll_nn hlogx_pos.le) (by norm_num)
          exact mul_le_mul hmul_le hL_div_le (div_nonneg (by linarith) (by linarith)) (by norm_num)
      _ ≤ 1 / 4 * Real.log T := by
          linarith
  have hexp := Real.exp_le_exp.mpr hlog_card
  rwa [Real.exp_log hcard_pos, Real.exp_log (Real.rpow_pos_of_pos hT_pos _)] at hexp

private lemma sqrt_div_two_le_mul_abs_log_div {T : ℝ} (hT : 1 ≤ T)
    {k m n : ℕ} (hk1 : 1 ≤ k) (_hkT : (k : ℝ) ≤ T)
    (hm1 : 1 ≤ m) (hmT : (m : ℝ) ≤ Real.sqrt T)
    (hn1 : 1 ≤ n) (_hnT : (n : ℝ) ≤ Real.sqrt T)
    (hne : k * n ≠ m) :
    Real.sqrt T / 2 ≤ T * |Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))| := by
  have hT_pos : 0 < T := by linarith
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
  have hsqrt_le_T : Real.sqrt T ≤ T :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hsqrt_half_eq : Real.sqrt T / 2 = T * (1 / (2 * Real.sqrt T)) := by
    have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
    calc Real.sqrt T / 2 = (Real.sqrt T * Real.sqrt T) * (1 / (2 * Real.sqrt T)) := by
          field_simp [hsqrt_pos.ne']
      _ = T * (1 / (2 * Real.sqrt T)) := by rw [hsq]
  by_cases hbig : 2 * m < k * n
  · have hbigR : 2 * (m : ℝ) < (k : ℝ) * (n : ℝ) := by exact_mod_cast hbig
    have hgt2 : (2 : ℝ) < ((k : ℝ) * (n : ℝ)) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr hbigR
    have hlog_gt : (1 / 2 : ℝ) ≤ Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) := by
      have h2 := Real.log_le_log (by norm_num) hgt2.le
      linarith [Real.log_two_gt_d9]
    have habs : (1 / 2 : ℝ) ≤ |Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))| :=
      hlog_gt.trans (le_abs_self _)
    calc Real.sqrt T / 2 = Real.sqrt T * (1 / 2) := by ring
      _ ≤ T * |Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))| :=
          mul_le_mul hsqrt_le_T habs (by norm_num) hT_pos.le
  · push Not at hbig
    have hbigR : (k : ℝ) * (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hbig
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff1 : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) * (n : ℝ) := by
        have hnat : (1 : ℝ) ≤ ((m - k * n : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ m - k * n by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_mul] at hnat
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hkn_pos hm_pos)
      have hneg : 1 / Real.sqrt T ≤ -Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) := by
        calc 1 / Real.sqrt T ≤ 1 / (m : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one hm_pos hmT
          _ ≤ ((m : ℝ) - (k : ℝ) * (n : ℝ)) / (m : ℝ) :=
              div_le_div_of_nonneg_right hdiff1 hm_pos.le
          _ = 1 - ((k : ℝ) * (n : ℝ)) / (m : ℝ) := by field_simp [hm_pos.ne']
          _ ≤ -Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) := by linarith
      have habs : 1 / (2 * Real.sqrt T) ≤ |Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))| := by
        have hhalf : 1 / (2 * Real.sqrt T) ≤ 1 / Real.sqrt T :=
          div_le_div_of_nonneg_left zero_le_one hsqrt_pos (by linarith)
        exact hhalf.trans (hneg.trans (neg_le_abs _))
      rw [hsqrt_half_eq]
      exact mul_le_mul_of_nonneg_left habs hT_pos.le
    · have hdiff1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) - (m : ℝ) := by
        have hnat : (1 : ℝ) ≤ ((k * n - m : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ k * n - m by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_mul] at hnat
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hm_pos hkn_pos)
      have hpos_log : 1 / (2 * Real.sqrt T) ≤ Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) := by
        have hinv : Real.log ((m : ℝ) / ((k : ℝ) * (n : ℝ))) =
            -Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) := by
          rw [Real.log_div hm_pos.ne' hkn_pos.ne', Real.log_div hkn_pos.ne' hm_pos.ne']
          ring
        calc 1 / (2 * Real.sqrt T) ≤ 1 / (2 * (m : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          _ ≤ ((k : ℝ) * (n : ℝ) - (m : ℝ)) / ((k : ℝ) * (n : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) hkn_pos]
              nlinarith
          _ = 1 - (m : ℝ) / ((k : ℝ) * (n : ℝ)) := by field_simp [hkn_pos.ne']
          _ ≤ Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) := by linarith
      rw [hsqrt_half_eq]
      exact mul_le_mul_of_nonneg_left (hpos_log.trans (le_abs_self _)) hT_pos.le

/-- Off-diagonal Fourier transform decay: there exists $C > 0$ such that for all $T \ge 1$,
$x \in \mathbb{R}$, $b \in \mathbb{N}$ with $\mathcal{P}(x, b) \le \sqrt{T}$, and distinct
$m, n \in \mathcal{M}(x, b)$, $\|\widehat{\phi}(T \log(n / m))\| \le C / T^2$. -/
theorem norm_resonanceWeightFourier_mul_log_div_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ} {b m n : ℕ} {T : ℝ}, 1 ≤ T →
      (resonatorModulus x b : ℝ) ≤ Real.sqrt T →
      m ∈ resonatorSet x b → n ∈ resonatorSet x b → m ≠ n →
      ‖resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ)))‖ ≤ C / T ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := exists_abs_pow_mul_norm_resonanceWeightFourier_le 4
  refine ⟨16 * C₀, by positivity, fun {x b m n T} hT hP hm hn hne ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hm1 := pos_of_mem_resonatorSet hm
  have hn1 := pos_of_mem_resonatorSet hn
  have hmT : (m : ℝ) ≤ Real.sqrt T :=
    (Nat.cast_le.mpr (le_resonatorModulus_of_mem_resonatorSet hm)).trans hP
  have hnT : (n : ℝ) ≤ Real.sqrt T :=
    (Nat.cast_le.mpr (le_resonatorModulus_of_mem_resonatorSet hn)).trans hP
  have hgap :=
    sqrt_div_two_le_mul_abs_log_div hT le_rfl (by simpa using hT) hm1 hmT hn1 hnT
      (by simpa using hne.symm)
  simp only [Nat.cast_one, one_mul] at hgap
  set u : ℝ := T * Real.log ((n : ℝ) / (m : ℝ))
  have habs_u : Real.sqrt T / 2 ≤ |u| := by
    rwa [abs_mul, abs_of_pos hT_pos]
  have hu4 : T ^ 2 / 16 ≤ |u| ^ 4 := by
    calc T ^ 2 / 16 = (Real.sqrt T / 2) ^ 4 := by
          rw [div_pow, show (Real.sqrt T) ^ 4 = ((Real.sqrt T) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hT_pos.le]
          ring
      _ ≤ |u| ^ 4 := pow_le_pow_left₀ (by positivity) habs_u 4
  have hbound := hdecay u
  rw [le_div_iff₀ (sq_pos_of_pos hT_pos)]
  calc ‖resonanceWeightFourier u‖ * T ^ 2
      = 16 * ((T ^ 2 / 16) * ‖resonanceWeightFourier u‖) := by ring
    _ ≤ 16 * (|u| ^ 4 * ‖resonanceWeightFourier u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu4 (norm_nonneg _)) (by norm_num)
    _ ≤ 16 * C₀ := mul_le_mul_of_nonneg_left hbound (by norm_num)

private lemma norm_sq_resonatorPoly_coe (x : ℝ) (b : ℕ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    ((‖resonatorPoly x b t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ resonatorSet x b, ∑ n ∈ resonatorSet x b,
        Complex.exp (-(((T * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
          ((t / T : ℝ) : ℂ) * Complex.I)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, resonatorPoly_def, map_sum, sum_mul_sum]
  refine sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (pos_of_mem_resonatorSet hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_mem_resonatorSet hn)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_resonatorSet hm).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_resonatorSet hn).ne'
  rw [Complex.cpow_def_of_ne_zero hm_ne, Complex.cpow_def_of_ne_zero hn_ne,
    ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_log hm_pos.le, ← Complex.ofReal_log hn_pos.le,
    Real.log_div hn_pos.ne' hm_pos.ne']
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  field_simp [hT]
  ring

private lemma integral_cexp_mul_resonanceWeight_div {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ∫ t : ℝ, (resonanceWeight (t / T) : ℂ) *
        Complex.exp (-((ξ : ℂ) * ((t / T : ℝ) : ℂ) * Complex.I)) =
      (T : ℂ) * resonanceWeightFourier ξ := by
  have h := Measure.integral_comp_div
    (fun s : ℝ ↦ (resonanceWeight s : ℂ) * Complex.exp (-((ξ : ℂ) * (s : ℂ) * Complex.I))) T
  rw [h, abs_of_pos hT, Complex.real_smul, resonanceWeightFourier_def]

private lemma integrable_cexp_mul_resonanceWeight_div {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    Integrable (fun t : ℝ ↦ (resonanceWeight (t / T) : ℂ) *
      Complex.exp (-((ξ : ℂ) * ((t / T : ℝ) : ℂ) * Complex.I))) := by
  have hw := (integrable_resonatorWeight_div hT).ofReal (𝕜 := ℂ)
  refine hw.norm.mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp
      (continuous_resonanceWeight.comp (continuous_id.div_const T))).mul
        (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp]
    have hre : (-((ξ : ℂ) * ((t / T : ℝ) : ℂ) * Complex.I)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
    exact le_rfl

private lemma integral_finset_sum_of_integrable {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma resonatorMomentOne_coe_eq (x : ℝ) (b : ℕ) {T : ℝ} (hT : 0 < T) :
    ((resonatorMomentOne x b T : ℝ) : ℂ) =
      (T : ℂ) * ∑ m ∈ resonatorSet x b, ∑ n ∈ resonatorSet x b,
        resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ))) := by
  rw [resonatorMomentOne_def,
    show ((∫ t : ℝ, ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ) =
      ∫ t : ℝ, ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ) from
      (integral_ofReal (𝕜 := ℂ)).symm]
  have heq : (fun t : ℝ ↦ ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ)) =
      fun t : ℝ ↦ ∑ m ∈ resonatorSet x b, ∑ n ∈ resonatorSet x b,
        (resonanceWeight (t / T) : ℂ) *
          Complex.exp (-(((T * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
            ((t / T : ℝ) : ℂ) * Complex.I)) := by
    ext t
    rw [Complex.ofReal_mul, norm_sq_resonatorPoly_coe x b hT.ne' t, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [heq, integral_finset_sum_of_integrable _ fun m _ ↦
    integrable_finsetSum _ fun n _ ↦ integrable_cexp_mul_resonanceWeight_div hT _]
  rw [mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_finset_sum_of_integrable _ fun n _ ↦
    integrable_cexp_mul_resonanceWeight_div hT _, mul_sum]
  exact sum_congr rfl fun n _ ↦ integral_cexp_mul_resonanceWeight_div hT _

/-- Asymptotic formula for the first resonator moment at $x(T) = \mathrm{resonatorParamX}(T)$ and
$b(T) = \mathrm{resonatorParamB}(T)$: there exists $C_1 > 0$ such that for all sufficiently large
$T$,
$|M_1(R, T) - T \mathrm{Re}\,\widehat{\phi}(0) |\mathcal{M}(x(T), b(T))|| \le
C_1 |\mathcal{M}(x(T), b(T))|^2 / T$. -/
theorem abs_resonatorMomentOne_sub_le :
    ∃ C₁ > (0 : ℝ), ∀ᶠ T in atTop,
      |resonatorMomentOne (resonatorParamX T) (resonatorParamB T) T -
          T * (resonanceWeightFourier 0).re *
            ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ)| ≤
        C₁ * ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) ^ 2 / T := by
  obtain ⟨C₁, hC₁_pos, hoff⟩ := norm_resonanceWeightFourier_mul_log_div_le
  refine ⟨C₁, hC₁_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), resonatorModulus_le_sqrt] with T hT1 hP
  have hT_pos : 0 < T := by linarith
  set x := resonatorParamX T
  set b := resonatorParamB T
  set M := resonatorSet x b
  have hsplit : ((resonatorMomentOne x b T : ℝ) : ℂ) =
      (T : ℂ) * ((M.card : ℂ) * resonanceWeightFourier 0) +
        (T : ℂ) * ∑ m ∈ M, ∑ n ∈ M.erase m,
          resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ))) := by
    rw [resonatorMomentOne_coe_eq x b hT_pos, ← mul_add]
    congr 1
    have hdiag : (∑ m ∈ M, resonanceWeightFourier 0) = (M.card : ℂ) * resonanceWeightFourier 0 := by
      simp [nsmul_eq_mul]
    rw [← hdiag, ← sum_add_distrib]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.add_sum_erase M _ hm]
    congr 1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_resonatorSet hm).ne'
    simp [div_self hm_ne]
  have hre := congrArg Complex.re hsplit
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.natCast_re, Complex.natCast_im] at hre
  have hsub : resonatorMomentOne x b T - T * (resonanceWeightFourier 0).re * (M.card : ℝ) =
      T * (∑ m ∈ M, ∑ n ∈ M.erase m,
        resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ)))).re := by
    linarith
  rw [hsub, abs_mul, abs_of_pos hT_pos]
  calc T * |(∑ m ∈ M, ∑ n ∈ M.erase m,
          resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ)))).re|
      ≤ T * ‖∑ m ∈ M, ∑ n ∈ M.erase m,
          resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hT_pos.le
    _ ≤ T * ∑ m ∈ M, ∑ n ∈ M.erase m,
          ‖resonanceWeightFourier (T * Real.log ((n : ℝ) / (m : ℝ)))‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ T * ∑ m ∈ M, ∑ _n ∈ M.erase m, (C₁ / T ^ 2) := by
        gcongr with m hm n hn
        exact hoff hT1 hP hm (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn).symm
    _ ≤ T * ((M.card : ℝ) ^ 2 * (C₁ / T ^ 2)) := by
        gcongr
        have herase : ∀ m ∈ M, ((M.erase m).card : ℝ) ≤ (M.card : ℝ) := fun m _ ↦
          Nat.cast_le.mpr (Finset.card_erase_le)
        calc ∑ m ∈ M, ∑ _n ∈ M.erase m, (C₁ / T ^ 2)
            = ∑ m ∈ M, ((M.erase m).card : ℝ) * (C₁ / T ^ 2) := by simp [nsmul_eq_mul]
          _ ≤ ∑ _m ∈ M, (M.card : ℝ) * (C₁ / T ^ 2) :=
              sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (herase m hm) (by positivity)
          _ = (M.card : ℝ) ^ 2 * (C₁ / T ^ 2) := by simp [nsmul_eq_mul, sq, mul_assoc]
    _ = C₁ * (M.card : ℝ) ^ 2 / T := by
        field_simp [hT_pos.ne']

/-- Dirichlet-polynomial approximation to the second resonator moment:
$\int_{\mathbb{R}} \left(\sum_{k \le T} \frac{(\log k)^\ell}{k^{1 + \mathrm{i} t}}\right)
|R(t)|^2 \phi(t / T) \, \mathrm{d}t$. -/
@[expose] noncomputable def dirichletPolyMoment (x : ℝ) (b ℓ : ℕ) (T : ℝ) : ℂ :=
  ∫ t : ℝ,
    (∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ((Real.log (k : ℝ)) ^ ℓ : ℂ) / (k : ℂ) ^ (1 + (t : ℂ) * Complex.I)) *
      ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ)

/-- Definitional equation for `dirichletPolyMoment`. -/
lemma dirichletPolyMoment_def (x : ℝ) (b ℓ : ℕ) (T : ℝ) :
    dirichletPolyMoment x b ℓ T =
      ∫ t : ℝ,
        (∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ((Real.log (k : ℝ)) ^ ℓ : ℂ) / (k : ℂ) ^ (1 + (t : ℂ) * Complex.I)) *
          ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ) := rfl

private lemma dirichletPolyMoment_eq (x : ℝ) (b ℓ : ℕ) {T : ℝ} (hT : 0 < T) :
    dirichletPolyMoment x b ℓ T =
      (T : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
        (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ resonatorSet x b, ∑ n ∈ resonatorSet x b,
            resonanceWeightFourier (T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))) := by
  rw [dirichletPolyMoment_def]
  have heq :
      (fun t : ℝ ↦
        (∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ((Real.log (k : ℝ)) ^ ℓ : ℂ) / (k : ℂ) ^ (1 + (t : ℂ) * Complex.I)) *
          ((‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T) : ℝ) : ℂ)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ∑ m ∈ resonatorSet x b, ∑ n ∈ resonatorSet x b,
        (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) *
          ((resonanceWeight (t / T) : ℂ) *
            Complex.exp (-(((T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) : ℝ) : ℂ) *
              ((t / T : ℝ) : ℂ) * Complex.I))) := by
    ext t
    rw [Complex.ofReal_mul, norm_sq_resonatorPoly_coe x b hT.ne' t, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    rw [← mul_assoc, mul_sum, sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (pos_of_mem_resonatorSet hm)
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_mem_resonatorSet hn)
    rw [Complex.cpow_add _ _ hk_ne, Complex.cpow_one, Complex.cpow_def_of_ne_zero hk_ne,
      ← Complex.ofReal_natCast k, ← Complex.ofReal_log hk_pos.le]
    have hexp_inv : (Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * ((t : ℂ) * Complex.I)))⁻¹ =
        Complex.exp (-(((Real.log (k : ℝ) : ℝ) : ℂ) * ((t : ℂ) * Complex.I))) :=
      (Complex.exp_neg _).symm
    have hlog_eq : Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) =
        Real.log (k : ℝ) + Real.log ((n : ℝ) / (m : ℝ)) := by
      rw [mul_div_assoc, Real.log_mul hk_pos.ne' (div_pos hn_pos hm_pos).ne']
    rw [div_eq_mul_inv, mul_inv, hexp_inv]
    calc ((Real.log (k : ℝ) : ℂ) ^ ℓ *
            ((k : ℂ)⁻¹ * Complex.exp (-(((Real.log (k : ℝ) : ℝ) : ℂ) * ((t : ℂ) * Complex.I)))) *
          Complex.exp (-(((T * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
            ((t / T : ℝ) : ℂ) * Complex.I))) * (resonanceWeight (t / T) : ℂ)
        = (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) * ((resonanceWeight (t / T) : ℂ) *
            (Complex.exp (-(((Real.log (k : ℝ) : ℝ) : ℂ) * ((t : ℂ) * Complex.I))) *
              Complex.exp (-(((T * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) *
                ((t / T : ℝ) : ℂ) * Complex.I)))) := by
            rw [div_eq_mul_inv]
            push_cast
            ring
      _ = (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) * ((resonanceWeight (t / T) : ℂ) *
            Complex.exp (-(((T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)) : ℝ) : ℂ) *
              ((t / T : ℝ) : ℂ) * Complex.I))) := by
            congr 2
            rw [← Complex.exp_add]
            congr 1
            rw [hlog_eq]
            push_cast
            field_simp [hT.ne']
            ring
  rw [heq, integral_finset_sum_of_integrable _ fun k _ ↦
    integrable_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦
        (integrable_cexp_mul_resonanceWeight_div hT _).const_mul _]
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_finset_sum_of_integrable _ fun m _ ↦
    integrable_finsetSum _ fun n _ ↦
      (integrable_cexp_mul_resonanceWeight_div hT _).const_mul _]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_finset_sum_of_integrable _ fun n _ ↦
    (integrable_cexp_mul_resonanceWeight_div hT _).const_mul _]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_cexp_mul_resonanceWeight_div hT]
  ring

private lemma dirichletPolyMoment_diagonal_eq {x : ℝ} {b ℓ : ℕ} {T : ℝ}
    (hT : 1 ≤ T) (hP : (resonatorModulus x b : ℝ) ≤ Real.sqrt T) :
    (T : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ resonatorSet x b, ∑ n ∈ resonatorSet x b,
          (if k * n = m then resonanceWeightFourier 0 else 0) =
    (T : ℂ) * resonanceWeightFourier 0 * (resonatorWeightedSum x b ℓ : ℂ) := by
  have hT_pos : 0 < T := by linarith
  have hsqrt_le_T : Real.sqrt T ≤ T :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set M := resonatorSet x b
  have hswap :
      (∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
        (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ M, ∑ n ∈ M, (if k * n = m then resonanceWeightFourier 0 else 0)) =
      resonanceWeightFourier 0 *
        ∑ m ∈ M, ∑ n ∈ M, ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          (if k * n = m then (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) else 0) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun n _ ↦ ?_
    refine sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hinner : ∀ m ∈ M,
      (∑ n ∈ M, ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
        (if k * n = m then (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) else 0)) =
      ((∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) := by
    intro m hm
    have hm_pos : 0 < m := pos_of_mem_resonatorSet hm
    have hk_term : ∀ n ∈ M,
        (∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          (if k * n = m then (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) else 0)) =
        if n ∣ m then (((Real.log ((m / n : ℕ) : ℝ)) ^ ℓ / ((m / n : ℕ) : ℝ) : ℝ) : ℂ) else 0 := by
      intro n hn
      have hn_pos : 0 < n := pos_of_mem_resonatorSet hn
      by_cases hdvd : n ∣ m
      · have hk_mem : m / n ∈ Finset.Icc 1 ⌊T⌋₊ := by
          rw [Finset.mem_Icc]
          refine ⟨Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hn_pos, Nat.le_floor ?_⟩
          have hle_m : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.div_le_self m n)
          have hm_le_T : (m : ℝ) ≤ T :=
            (Nat.cast_le.mpr (le_resonatorModulus_of_mem_resonatorSet hm)).trans
              (hP.trans hsqrt_le_T)
          exact hle_m.trans hm_le_T
        rw [Finset.sum_eq_single (m / n)]
        · simp [hdvd, Nat.div_mul_cancel hdvd]
        · intro k _ hkne
          split_ifs with hkn
          · exfalso
            exact hkne (by rw [← hkn, Nat.mul_div_cancel _ hn_pos])
          · rfl
        · intro hnot
          exact absurd hk_mem hnot
      · split_ifs
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hkn
        · exfalso
          exact hdvd ⟨k, by linarith [mul_comm k n]⟩
        · rfl
    rw [sum_congr rfl hk_term, ← sum_filter, Complex.ofReal_sum]
    have hfilt : M.filter (fun n ↦ n ∣ m) = m.divisors := by
      ext n
      simp only [mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨_, hd⟩ ↦ ⟨hd, hm_pos.ne'⟩,
        fun ⟨hd, _⟩ ↦ ⟨mem_resonatorSet_of_dvd hm hd, hd⟩⟩
    rw [hfilt]
    refine sum_nbij' (fun n ↦ m / n) (fun k ↦ m / k) ?_ ?_ ?_ ?_ fun n _ ↦ rfl
    · intro n hn
      rw [Nat.mem_divisors] at hn ⊢
      exact ⟨Nat.div_dvd_of_dvd hn.1, hm_pos.ne'⟩
    · intro k hk
      rw [Nat.mem_divisors] at hk ⊢
      exact ⟨Nat.div_dvd_of_dvd hk.1, hm_pos.ne'⟩
    · intro n hn
      rw [Nat.mem_divisors] at hn
      exact Nat.div_div_self hn.1 hm_pos.ne'
    · intro k hk
      rw [Nat.mem_divisors] at hk
      exact Nat.div_div_self hk.1 hm_pos.ne'
  rw [hswap]
  have hsum_m : (∑ m ∈ M, ∑ n ∈ M, ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
        (if k * n = m then (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) else 0)) =
      ∑ m ∈ M, ((∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) :=
    sum_congr rfl hinner
  rw [hsum_m, ← Complex.ofReal_sum, resonatorWeightedSum_def]
  ring

private lemma sum_Icc_log_pow_div_le (ℓ : ℕ) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) ≤ 2 * (Real.log T) ^ (ℓ + 1) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have h1_le_T : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
  have hlogT_ge1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hlogT_nn : 0 ≤ Real.log T := by linarith
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
      (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) ≤ (Real.log T) ^ ℓ * (k : ℝ)⁻¹ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hk_le_T : (k : ℝ) ≤ T := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le hT_pos.le)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hk_pos.le)
    exact pow_le_pow_left₀ (Real.log_natCast_nonneg k) (Real.log_le_log hk_pos hk_le_T) ℓ
  have hharm : (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (k : ℝ)⁻¹) ≤ 2 * Real.log T := by
    have h1 := harmonic_floor_le_one_add_log T h1_le_T
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h1
    simp only [Rat.cast_inv, Rat.cast_natCast] at h1
    linarith
  calc ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log T) ^ ℓ * (k : ℝ)⁻¹ := sum_le_sum hterm
    _ = (Real.log T) ^ ℓ * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (k : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (Real.log T) ^ ℓ * (2 * Real.log T) :=
        mul_le_mul_of_nonneg_left hharm (pow_nonneg hlogT_nn ℓ)
    _ = 2 * (Real.log T) ^ (ℓ + 1) := by ring

/-- Dirichlet-polynomial moment expansion at $x(T) = \mathrm{resonatorParamX}(T)$ and
$b(T) = \mathrm{resonatorParamB}(T)$: there exists $C_2 > 0$ such that for all sufficiently large
$T$ and all $\ell \in \mathbb{N}$,
$\|\mathrm{dirichletPolyMoment}(x(T), b(T), \ell, T) - T \widehat{\phi}(0)
\mathcal{S}(x(T); b(T), \ell)\| \le
C_2 \frac{(\log T)^{\ell + 1}}{T} |\mathcal{M}(x(T), b(T))|^2$. -/
theorem norm_dirichletPolyMoment_sub_diagonal_le :
    ∃ C₂ > (0 : ℝ), ∀ᶠ T in atTop, ∀ ℓ : ℕ,
      ‖dirichletPolyMoment (resonatorParamX T) (resonatorParamB T) ℓ T -
          (T : ℂ) * resonanceWeightFourier 0 *
            (resonatorWeightedSum (resonatorParamX T) (resonatorParamB T) ℓ : ℂ)‖ ≤
        C₂ * (Real.log T) ^ (ℓ + 1) / T *
          ((resonatorSet (resonatorParamX T) (resonatorParamB T)).card : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := exists_abs_pow_mul_norm_resonanceWeightFourier_le 4
  refine ⟨32 * C₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), resonatorModulus_le_sqrt] with T hT hP ℓ
  have h1_le_T : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
  have hT_pos : 0 < T := by linarith
  set x := resonatorParamX T
  set b := resonatorParamB T
  set M := resonatorSet x b
  have hdiff_eq :
      dirichletPolyMoment x b ℓ T -
          (T : ℂ) * resonanceWeightFourier 0 * (resonatorWeightedSum x b ℓ : ℂ) =
        (T : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ M, ∑ n ∈ M,
              (if k * n = m then 0
               else resonanceWeightFourier (T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)))) := by
    rw [dirichletPolyMoment_eq x b ℓ hT_pos, ← dirichletPolyMoment_diagonal_eq h1_le_T hP,
      ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun m hm ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    by_cases hkn : k * n = m
    · have hdiv1 : ((k : ℝ) * (n : ℝ)) / (m : ℝ) = 1 := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_mem_resonatorSet hm).ne'
        rw [div_eq_one_iff_eq hm_ne]
        exact_mod_cast hkn
      simp [hkn, hdiv1]
    · simp [hkn]
  have hoff_term : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊, ∀ m ∈ M, ∀ n ∈ M,
      ‖if k * n = m then (0 : ℂ)
       else resonanceWeightFourier (T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)))‖ ≤
        16 * C₀ / T ^ 2 := by
    intro k hk m hm n hn
    split_ifs with hkn
    · simp only [norm_zero]
      positivity
    · rw [Finset.mem_Icc] at hk
      have hkT : (k : ℝ) ≤ T := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le hT_pos.le)
      have hm1 := pos_of_mem_resonatorSet hm
      have hn1 := pos_of_mem_resonatorSet hn
      have hmT : (m : ℝ) ≤ Real.sqrt T :=
        (Nat.cast_le.mpr (le_resonatorModulus_of_mem_resonatorSet hm)).trans hP
      have hnT : (n : ℝ) ≤ Real.sqrt T :=
        (Nat.cast_le.mpr (le_resonatorModulus_of_mem_resonatorSet hn)).trans hP
      have hgap := sqrt_div_two_le_mul_abs_log_div h1_le_T hk.1 hkT hm1 hmT hn1 hnT hkn
      set u : ℝ := T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))
      have habs_u : Real.sqrt T / 2 ≤ |u| := by
        rwa [abs_mul, abs_of_pos hT_pos]
      have hu4 : T ^ 2 / 16 ≤ |u| ^ 4 := by
        calc T ^ 2 / 16 = (Real.sqrt T / 2) ^ 4 := by
              rw [div_pow, show (Real.sqrt T) ^ 4 = ((Real.sqrt T) ^ 2) ^ 2 by ring,
                Real.sq_sqrt hT_pos.le]
              ring
          _ ≤ |u| ^ 4 := pow_le_pow_left₀ (by positivity) habs_u 4
      have hbound := hdecay u
      rw [le_div_iff₀ (sq_pos_of_pos hT_pos)]
      calc ‖resonanceWeightFourier u‖ * T ^ 2
          = 16 * ((T ^ 2 / 16) * ‖resonanceWeightFourier u‖) := by ring
        _ ≤ 16 * (|u| ^ 4 * ‖resonanceWeightFourier u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu4 (norm_nonneg _)) (by norm_num)
        _ ≤ 16 * C₀ := mul_le_mul_of_nonneg_left hbound (by norm_num)
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
  calc T * ‖∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          (((Real.log (k : ℝ)) ^ ℓ / (k : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ M, ∑ n ∈ M,
              (if k * n = m then 0
               else resonanceWeightFourier (T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ))))‖
      ≤ T * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
            ∑ m ∈ M, ∑ n ∈ M,
              ‖if k * n = m then (0 : ℂ)
               else resonanceWeightFourier (T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)))‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hk_nn : 0 ≤ (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) :=
          div_nonneg (pow_nonneg (Real.log_natCast_nonneg k) ℓ) (Nat.cast_nonneg k)
        rw [abs_of_nonneg hk_nn]
        refine mul_le_mul_of_nonneg_left ?_ hk_nn
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ T * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) * ((M.card : ℝ) ^ 2 * (16 * C₀ / T ^ 2)) := by
        gcongr with k hk
        calc ∑ m ∈ M, ∑ n ∈ M,
              ‖if k * n = m then (0 : ℂ)
               else resonanceWeightFourier (T * Real.log (((k : ℝ) * (n : ℝ)) / (m : ℝ)))‖
            ≤ ∑ _m ∈ M, ∑ _n ∈ M, (16 * C₀ / T ^ 2) :=
              sum_le_sum fun m hm ↦ sum_le_sum fun n hn ↦ hoff_term k hk m hm n hn
          _ = (M.card : ℝ) ^ 2 * (16 * C₀ / T ^ 2) := by
              simp [nsmul_eq_mul, sq, mul_assoc]
    _ = T * ((∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
          ((M.card : ℝ) ^ 2 * (16 * C₀ / T ^ 2))) := by
        rw [sum_mul]
    _ ≤ T * ((2 * (Real.log T) ^ (ℓ + 1)) * ((M.card : ℝ) ^ 2 * (16 * C₀ / T ^ 2))) := by
        gcongr
        exact sum_Icc_log_pow_div_le ℓ hT
    _ = (32 * C₀) * (Real.log T) ^ (ℓ + 1) / T * (M.card : ℝ) ^ 2 := by
        field_simp [hT_pos.ne']
        ring

/-- Transfers a uniform pointwise approximation on $[T, 2T]$ between
$(-1)^\ell \zeta^{(\ell)}(1 + \mathrm{i} t)$ and its length-$T$ Dirichlet polynomial to
$\|M_2(R, T) - \mathrm{dirichletPolyMoment}(x, b, \ell, T)\|$. -/
theorem norm_resonatorMomentTwo_sub_dirichletPolyMoment_le {x : ℝ} {b ℓ : ℕ} {T E : ℝ}
    (hT : 0 < T)
    (hbound : ∀ t ∈ Set.Icc T (2 * T),
      ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) -
        ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ((Real.log (k : ℝ)) ^ ℓ : ℂ) / (k : ℂ) ^ (1 + (t : ℂ) * Complex.I)‖ ≤ E) :
    ‖resonatorMomentTwo x b ℓ T - dirichletPolyMoment x b ℓ T‖ ≤
      E * resonatorMomentOne x b T := by
  let w : ℝ → ℝ := fun t ↦ ‖resonatorPoly x b t‖ ^ 2 * resonanceWeight (t / T)
  let f : ℝ → ℂ := fun t ↦
    ((-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I)) * (w t : ℂ)
  let g : ℝ → ℂ := fun t ↦
    (∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ((Real.log (k : ℝ)) ^ ℓ : ℂ) / (k : ℂ) ^ (1 + (t : ℂ) * Complex.I)) * (w t : ℂ)
  have hw_zero : ∀ {t : ℝ}, t ∉ Set.Icc T (2 * T) → w t = 0 := fun ht ↦ by
    simp [w, resonanceWeight_div_eq_zero_of_notMem_Icc hT ht]
  have hw_cont : Continuous w :=
    ((continuous_resonatorPoly x b).norm.pow 2).mul
      (continuous_resonanceWeight.comp (continuous_id.div_const T))
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t < T
    · have hev : f =ᶠ[𝓝 t] 0 := by
        filter_upwards [eventually_lt_nhds ht] with u hu
        simp [f, hw_zero (fun h ↦ absurd hu (not_lt.mpr h.1))]
      exact continuousAt_const.congr hev.symm
    · have ht_half : T / 2 < t := by linarith
      have hmaps : Set.MapsTo (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * Complex.I)
          (Set.Ioi (T / 2)) ({1}ᶜ) := fun u hu h1 ↦ by
        have him := congrArg Complex.im h1
        simp at him
        have : u ∈ Set.Ioi (T / 2) := hu
        linarith [Set.mem_Ioi.mp this]
      have hline : Continuous (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
      have hzeta_cont : ContinuousOn
          (fun u : ℝ ↦ (-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (u : ℂ) * Complex.I))
          (Set.Ioi (T / 2)) :=
        continuousOn_const.mul
          ((analyticOnNhd_iteratedDeriv_riemannZeta ℓ).continuousOn.comp hline.continuousOn hmaps)
      have hf_on : ContinuousOn f (Set.Ioi (T / 2)) :=
        hzeta_cont.mul (Complex.continuous_ofReal.comp hw_cont).continuousOn
      exact hf_on.continuousAt (isOpen_Ioi.mem_nhds ht_half)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_Icc (a := T) (b := 2 * T)) fun t ht ↦ by
      simp [f, hw_zero ht]
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hg_sum_cont : Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ((Real.log (k : ℝ)) ^ ℓ : ℂ) / (k : ℂ) ^ (1 + (t : ℂ) * Complex.I)) := by
    refine continuous_finset_sum_of _ fun k hk ↦ ?_
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    exact continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hk_ne))
      fun t ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne)
  have hg_cont : Continuous g := hg_sum_cont.mul (Complex.continuous_ofReal.comp hw_cont)
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := T) (b := 2 * T)) fun t ht ↦ by
      simp [g, hw_zero ht]
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hE_nn : 0 ≤ E := (norm_nonneg _).trans (hbound T ⟨le_rfl, by linarith⟩)
  have hint_w : Integrable (fun t : ℝ ↦ E * w t) :=
    (integrable_norm_sq_resonatorPoly_mul_weight x b hT).const_mul E
  have hnorm_le : ∀ t : ℝ, ‖f t - g t‖ ≤ E * w t := by
    intro t
    by_cases ht : t ∈ Set.Icc T (2 * T)
    · have hw_nn : 0 ≤ w t := mul_nonneg (sq_nonneg _) (resonanceWeight_nonneg _)
      dsimp only [f, g]
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_right (hbound t ht) hw_nn
    · simp [f, g, hw_zero ht]
  rw [resonatorMomentTwo_def, dirichletPolyMoment_def, ← integral_sub hf_int hg_int,
    resonatorMomentOne_def, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hint_w (ae_of_all _ hnorm_le)

end ResonatorMoments

end Papers.arxiv_2203_16086
