module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.BSplineBiorthogonality

import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical $\ell^1$-Invariant Profile Functions and Derivative Bounds for $H_{n,d}$

This module establishes the analytic ingredients required for Section 4 of Buhmann--Jäger--Xu
(`arXiv:2208.02167v1`) under standard Lean axioms:

1. An iterated antiderivative operator `antiderivIter` producing a $C^k(\mathbb{R})$ function
   with prescribed $k$-th derivative from any continuous function on $\mathbb{R}$, together with
   the cosine-knot lift `torusHermiteGenocchi` evaluating `Lagrange.hermiteGenocchi (d - 1) F`
   at $(\cos\theta_1, \ldots, \cos\theta_d)$ on `Torus d`.
2. Sharp uniform bounds on $[-1, 1]$ for all derivatives of order $0 \le k \le d - 1$ of the
   Chebyshev-type polynomials $H_{n,d}$ (`HPoly d n`) in terms of the $\ell^1$-sphere cardinality
   $N_d(n)$ (`l1SphereCard d n`), derived from the diagonal evaluation
   $h_{n,d}(u) = (d - 1)! E_n(\arccos u, \ldots, \arccos u)$ and Cauchy--Rolle mean values.
3. The canonical profile series `l1ProfileFun` (incorporating the repaired $n = 0$ term
   $a_0 G_{0,d}(u)$ and repaired sign $(-1)^{\lfloor(d-1)/2\rfloor}$) together with its global
   $C^{d-1}(\mathbb{R})$ extension `l1ProfileExt`, proving $C^{d-1}([-1, 1])$ regularity, the
   repaired trigonometric series formula at $u = \cos\theta$, the Hermite--Genocchi and
   divided-difference identities $\sum_{n=0}^\infty a_n E_n(\theta)$, and the equivalence between
   $\ell^1$-Fourier summability on $\mathbb{Z}^d$ and weighted radial summability
   $\sum_{n=0}^\infty |a_n| N_d(n) < \infty$.

## Main declarations

* `antiderivIter`, `contDiff_antiderivIter`, `iteratedDeriv_antiderivIter`: iterated
  antiderivatives of continuous functions on $\mathbb{R}$.
* `torusCosKnots`, `torusHermiteGenocchi`, `torusHermiteGenocchi_succ`,
  `continuous_torusHermiteGenocchi`, `torusHermiteGenocchi_eq_dividedDiff`: Hermite--Genocchi
  divided difference evaluated on torus cosine knots.
* `eval_hPoly_eq_factorial_mul_l1ShellSum_arccos`,
  `abs_eval_hPoly_le_factorial_mul_l1SphereCard`, `abs_eval_HPoly_le_two`,
  `exists_bound_iterate_derivative_HPoly`: uniform derivative bounds for $H_{n,d}$ on $[-1, 1]$.
* `l1ProfileFun`, `l1ProfileFun_def`, `l1ProfileExt`, `l1ProfileFun_cos`,
  `contDiff_l1ProfileExt`, `iteratedDeriv_l1ProfileExt_eq_tsum_hPoly`,
  `l1ProfileExt_eq_l1ProfileFun`, `contDiffOn_l1ProfileFun`,
  `torusHermiteGenocchi_l1ProfileExt_eq_tsum_l1ShellSum`,
  `dividedDiff_l1ProfileFun_eq_tsum_l1ShellSum`,
  `torusFourierCoeffReal_torusHermiteGenocchi_l1ProfileExt`,
  `isL1Invariant_torusHermiteGenocchi_l1ProfileExt`,
  `l1FourierCoeff_torusHermiteGenocchi_l1ProfileExt`,
  `summable_torusFourierCoeffReal_iff_of_isL1Invariant`,
  `torusFourierCoeffReal_torusHermiteGenocchi`,
  `isL1Invariant_torusHermiteGenocchi`,
  `l1FourierCoeff_torusHermiteGenocchi`: canonical profile series and Hermite--Genocchi Fourier API.

## Source correspondence

* `main.tex` (Section 4, lines 862–892):
  - Repaired profile series `\label{eq:Fd=}`: `l1ProfileFun`, `l1ProfileFun_cos`,
    `contDiffOn_l1ProfileFun`, `l1ProfileExt`, `contDiff_l1ProfileExt`.
  - Repaired divided-difference expansion `\label{eq:f=divideFd}`:
    `torusHermiteGenocchi_l1ProfileExt_eq_tsum_l1ShellSum`,
    `dividedDiff_l1ProfileFun_eq_tsum_l1ShellSum`,
    `l1FourierCoeff_torusHermiteGenocchi_l1ProfileExt`,
    `torusFourierCoeffReal_torusHermiteGenocchi`,
    `l1FourierCoeff_torusHermiteGenocchi`.

## Formalization notes

* In `\label{eq:Fd=}` (line 869 of `arXiv:2208.02167v1`), the printed sign factor
  $(-1)^{\lfloor(d+1)/2\rfloor}$ is opposite to the sign $(-1)^{\lfloor(d-1)/2\rfloor}$ of
  `HPoly_eval_cos`, and the $n = 0$ term in the printed sum evaluates to $0$ for even $d$ (and
  $2 G_{0,d}$ for odd $d$). The canonical profile `l1ProfileFun` separates the $n = 0$ mode as
  $a_0 G_{0,d}(u)$ and sums $a_n H_{n,d}(u)$ over $n \ge 1$ with sign
  $(-1)^{\lfloor(d-1)/2\rfloor}$. Counterexamples to the literal printed formula are established
  in `L1InvariantDividedDiff`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_2208_02167

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Iterated antiderivatives and torus Hermite--Genocchi evaluation -/

/-- Iterated antiderivative of order `k` anchored at `0`: `antiderivIter 0 g = g` and
`antiderivIter (k + 1) g u = ∫ t in 0..u, antiderivIter k g t`. -/
def antiderivIter : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g => g
  | k + 1, g => fun u ↦ ∫ t in (0 : ℝ)..u, antiderivIter k g t

/-- Pointwise evaluation of `antiderivIter` at order `0`. -/
@[simp]
theorem antiderivIter_zero (g : ℝ → ℝ) (u : ℝ) : antiderivIter 0 g u = g u := by
  rfl

/-- Pointwise recursive unfolding of `antiderivIter` at order `k + 1`. -/
theorem antiderivIter_succ (k : ℕ) (g : ℝ → ℝ) (u : ℝ) :
    antiderivIter (k + 1) g u = ∫ t in (0 : ℝ)..u, antiderivIter k g t := by
  rfl

private lemma hasDerivAt_intervalIntegral_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) (g u) u :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- For any continuous `g : ℝ → ℝ`, `antiderivIter k g` is `C^k` on `ℝ`. -/
theorem contDiff_antiderivIter (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ (k : ℕ) (antiderivIter k g) := by
  induction k with
  | zero => exact (contDiff_zero (𝕜 := ℝ)).mpr hg
  | succ k ih =>
    have hcont : Continuous (antiderivIter k g) := ih.continuous
    have hhd (u : ℝ) : HasDerivAt (antiderivIter (k + 1) g) (antiderivIter k g u) u :=
      hasDerivAt_intervalIntegral_of_continuous hcont u
    have hderiv : deriv (antiderivIter (k + 1) g) = antiderivIter k g :=
      funext fun u ↦ (hhd u).deriv
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hhd u).differentiableAt, ?_, ?_⟩
    · intro hω; exact absurd hω (by simp)
    · rwa [hderiv]

/-- For any continuous `g : ℝ → ℝ`, the `k`-th derivative of `antiderivIter k g` equals `g`. -/
theorem iteratedDeriv_antiderivIter (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    iteratedDeriv k (antiderivIter k g) = g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcont : Continuous (antiderivIter k g) := (contDiff_antiderivIter k hg).continuous
    have hderiv : deriv (antiderivIter (k + 1) g) = antiderivIter k g :=
      funext fun u ↦ (hasDerivAt_intervalIntegral_of_continuous hcont u).deriv
    rw [iteratedDeriv_succ', hderiv, ih]

/-- The cosine knot vector `(cos θ₁, ..., cos θ_d)` indexed by `Fin (d - 1 + 1)` for `1 ≤ d`
(and `0` for `d = 0`), bridging `Torus d` cleanly with `Lagrange.hermiteGenocchi (d - 1)`. -/
def torusCosKnots (d : ℕ) (θ : Torus d) : Fin (d - 1 + 1) → ℝ :=
  if h : 1 ≤ d then fun i ↦ cosCircle (θ ⟨i.1, by omega⟩) else 0

/-- Definitional unfolding of `torusCosKnots`. -/
theorem torusCosKnots_def (d : ℕ) (θ : Torus d) :
    torusCosKnots d θ =
      if h : 1 ≤ d then fun i : Fin (d - 1 + 1) ↦ cosCircle (θ ⟨i.1, by omega⟩) else 0 := by
  rfl

/-- Evaluation of `Lagrange.hermiteGenocchi (d - 1) F` at the cosine knots of `θ : Torus d`
(0 when `d = 0`). For `d = m + 1`, this is definitionally
`Lagrange.hermiteGenocchi m F (fun i ↦ cosCircle (θ i))`. -/
def torusHermiteGenocchi : (d : ℕ) → (ℝ → ℝ) → Torus d → ℝ
  | 0, _, _ => 0
  | m + 1, F, θ => Lagrange.hermiteGenocchi m F (fun i ↦ cosCircle (θ i))

@[simp]
theorem torusHermiteGenocchi_zero (F : ℝ → ℝ) (θ : Torus 0) :
    torusHermiteGenocchi 0 F θ = 0 := by
  rfl

@[simp]
theorem torusHermiteGenocchi_succ (m : ℕ) (F : ℝ → ℝ) (θ : Torus (m + 1)) :
    torusHermiteGenocchi (m + 1) F θ =
      Lagrange.hermiteGenocchi m F (fun i ↦ cosCircle (θ i)) := by
  rfl

/-- For `1 ≤ d`, `torusHermiteGenocchi d F θ` equals
`Lagrange.hermiteGenocchi (d - 1) F (torusCosKnots d θ)`. -/
theorem torusHermiteGenocchi_eq_hermiteGenocchi {d : ℕ} (hd : 1 ≤ d) (F : ℝ → ℝ) (θ : Torus d) :
    torusHermiteGenocchi d F θ = Lagrange.hermiteGenocchi (d - 1) F (torusCosKnots d θ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [torusHermiteGenocchi_succ, torusCosKnots_def]
  simp only [hd, ↓reduceDIte]
  rfl

/-- Continuity of `torusHermiteGenocchi d F` on `Torus d` for `F ∈ C^{d-1}(ℝ)`. -/
theorem continuous_torusHermiteGenocchi {d : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ (d - 1 : ℕ) F) :
    Continuous (torusHermiteGenocchi d F) := by
  cases d with
  | zero => exact continuous_const
  | succ m =>
    rw [Nat.add_sub_cancel] at hF
    have hF' : ContDiff ℝ ((m + (0 : ℕ∞) : ℕ∞)) F := by simpa using hF
    have hcd := Lagrange.contDiff_hermiteGenocchi (m := m) (k := (0 : ℕ∞)) hF'
    exact hcd.continuous.comp (continuous_pi fun i ↦ continuous_cosCircle.comp (continuous_apply i))

/-- On pairwise distinct cosine knots (`1 ≤ d`), `torusHermiteGenocchi d F θ` agrees with
`Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) F` whenever `F ∈ C^{d-1}(ℝ)`. -/
theorem torusHermiteGenocchi_eq_dividedDiff {d : ℕ} (hd : 1 ≤ d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ (d - 1 : ℕ) F) {θ : Torus d}
    (hinj : Function.Injective (fun i ↦ cosCircle (θ i))) :
    torusHermiteGenocchi d F θ = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) F := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hF
  rw [torusHermiteGenocchi_succ, ← Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hF hinj]

/-- Peano B-spline interval integral representation of `torusHermiteGenocchi d F θ` for `2 ≤ d`,
`F ∈ C^{d-1}(ℝ)`, and `θ` with at least two distinct cosine knots. -/
theorem torusHermiteGenocchi_eq_integral_torusBSpline {d : ℕ} (hd : 2 ≤ d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ (d - 1 : ℕ) F) {θ : Torus d}
    (hne : ∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)) :
    torusHermiteGenocchi d F θ =
      ∫ u in (-1 : ℝ)..1, iteratedDeriv (d - 1) F u * torusBSpline d u θ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hF ⊢
  rw [torusHermiteGenocchi_succ,
    hermiteGenocchi_eq_intervalIntegral_peanoBSpline (by omega : 1 ≤ m)
      (by norm_num : (-1 : ℝ) ≤ 1) hF (fun i ↦ cosCircle_mem_Icc (θ i)) hne]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [smul_eq_mul, mul_comm, torusBSpline_succ]

/-! ### 2. Sharp derivative bounds for $H_{n,d}$ on $[-1, 1]$ -/

/-- Diagonal evaluation of `hPoly d n` on `[-1, 1]`: for `2 ≤ d`, `n : ℕ`, and `u ∈ [-1, 1]`,
`(hPoly d n).eval u = (d - 1)! * l1ShellSum d n (arccos u, ..., arccos u)`. -/
theorem eval_hPoly_eq_factorial_mul_l1ShellSum_arccos {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (hPoly d n).eval u =
      (((d - 1)! : ℕ) : ℝ) *
        l1ShellSum d n (fun _ ↦ (Real.arccos u : AddCircle (2 * Real.pi))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hcos : (fun _ : Fin (m + 1) ↦ cosCircle (Real.arccos u : AddCircle (2 * Real.pi))) =
      fun _ ↦ u := funext fun _ ↦ by rw [cosCircle_coe, Real.cos_arccos hu.1 hu.2]
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.add_sub_cancel]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [l1ShellSum_zero_eq_hermiteGenocchi_GPoly hm, hcos,
      hermiteGenocchi_const_nodes_eq_inv_factorial_smul, smul_eq_mul,
      Lagrange.iteratedDeriv_polynomial_eval,
      show Polynomial.derivative^[m] (GPoly (m + 1) 0) = hPoly (m + 1) 0 by
        simpa only [Nat.add_sub_cancel] using iterate_derivative_GPoly_zero (d := m + 1) (by omega)]
    field_simp [hfac]
  · rw [l1ShellSum_eq_hermiteGenocchi_HPoly hm (Nat.pos_of_ne_zero hn0), hcos,
      hermiteGenocchi_const_nodes_eq_inv_factorial_smul, smul_eq_mul,
      Lagrange.iteratedDeriv_polynomial_eval,
      show Polynomial.derivative^[m] (HPoly (m + 1) n) = hPoly (m + 1) n by
        simpa only [Nat.add_sub_cancel] using
          iterate_derivative_HPoly (d := m + 1) (by omega) (Nat.pos_of_ne_zero hn0)]
    field_simp [hfac]

/-- Sharp uniform bound `|(hPoly d n).eval u| ≤ (d - 1)! * l1SphereCard d n` on `[-1, 1]`
for `2 ≤ d`. -/
theorem abs_eval_hPoly_le_factorial_mul_l1SphereCard {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |(hPoly d n).eval u| ≤ (((d - 1)! : ℕ) : ℝ) * (l1SphereCard d n : ℝ) := by
  rw [eval_hPoly_eq_factorial_mul_l1ShellSum_arccos hd n hu, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_l1ShellSum_le d n _) (Nat.cast_nonneg _)

/-- Uniform $L^\infty$ bound `|(HPoly d n).eval u| ≤ 2` on `[-1, 1]` for `2 ≤ d`. -/
theorem abs_eval_HPoly_le_two {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |(HPoly d n).eval u| ≤ 2 := by
  have hcos : u = Real.cos (Real.arccos u) := (Real.cos_arccos hu.1 hu.2).symm
  rw [hcos, HPoly_eval_cos hd n (Real.arccos u), abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  have h1 : |(-1 : ℝ)| ^ ((d - 1) / 2) = 1 := by simp
  have h2 : |Real.sin (Real.arccos u)| ^ (d - 1) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |if Even d then -Real.sin ((n : ℝ) * Real.arccos u)
      else Real.cos ((n : ℝ) * Real.arccos u)| ≤ 1 := by
    split_ifs
    · rw [abs_neg]; exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  rw [h1, abs_of_pos two_pos, mul_one]
  calc 2 * |Real.sin (Real.arccos u)| ^ (d - 1) *
        |if Even d then -Real.sin ((n : ℝ) * Real.arccos u)
         else Real.cos ((n : ℝ) * Real.arccos u)|
      ≤ 2 * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h3 (abs_nonneg _) (by norm_num)
    _ = 2 := by ring

private lemma exists_const_iteratedDeriv_bound (m : ℕ) :
    ∀ r ≤ m, ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (B : ℝ), 0 ≤ B → ContDiff ℝ (m : ℕ) f →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, |f u| ≤ B) →
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv m f u| ≤ B) →
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv (m - r) f u| ≤ C * B := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, one_pos, fun f B _ _ _ hBm u hu ↦ ?_⟩
    simpa only [Nat.sub_zero, one_mul] using hBm u hu
  | succ r ih =>
    intro hr
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := ih (by omega)
    set k : ℕ := m - (r + 1)
    have hk_succ : k + 1 = m - r := by omega
    by_cases hk0 : k = 0
    · refine ⟨1, one_pos, fun f B _ _ hB0 _ u hu ↦ ?_⟩
      simpa only [k, hk0, iteratedDeriv_zero, one_mul] using hB0 u hu
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      let x : Fin (k + 1) → ℝ := fun i ↦ -1 + 2 * ((i.1 : ℝ) / (k : ℝ))
      have hx_inj : Function.Injective x := fun i j hij ↦ by
        dsimp only [x] at hij
        have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by
          have : (i.1 : ℝ) / (k : ℝ) = (j.1 : ℝ) / (k : ℝ) := by linarith
          exact (div_left_inj₀ hk_pos.ne').mp this
        exact Fin.ext (Nat.cast_injective h1)
      have hx_mem (i : Fin (k + 1)) : x i ∈ Set.Icc (-1 : ℝ) 1 := by
        dsimp only [x]
        have hi_le : (i.1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
        have hdiv_le : (i.1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hi_le
        have hdiv_nn : 0 ≤ (i.1 : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) hk_pos.le
        exact ⟨by linarith, by linarith⟩
      let W : ℝ :=
        (k ! : ℝ) * ∑ i : Fin (k + 1), |∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹|
      refine ⟨W + 2 * C₁, by positivity, fun f B hB_nn hf hB0 hBm u hu ↦ ?_⟩
      have hf_k : ContDiff ℝ (k : ℕ) f := hf.of_le (by exact_mod_cast (by omega : k ≤ m))
      have hf_k1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f :=
        hf.of_le (by exact_mod_cast (by omega : k + 1 ≤ m))
      obtain ⟨ξ, hξ_hull, hξ_eq⟩ :=
        Lagrange.exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi
          isOpen_univ convex_univ hf_k.contDiffOn (x := x) (fun _ ↦ Set.mem_univ _)
      have hξ_mem : ξ ∈ Set.Icc (-1 : ℝ) 1 :=
        (convex_Icc (-1 : ℝ) 1).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hx_mem) hξ_hull
      have hdd_eq : Lagrange.hermiteGenocchi k f x = Lagrange.dividedDiff x f :=
        (Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hf_k hx_inj).symm
      have hξ_bd : |iteratedDeriv k f ξ| ≤ W * B := by
        have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hval : iteratedDeriv k f ξ = (k ! : ℝ) * Lagrange.dividedDiff x f := by
          rw [← hdd_eq, hξ_eq]; field_simp [hfac_ne]
        rw [hval, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Lagrange.dividedDiff_apply]
        calc (k ! : ℝ) * |∑ i : Fin (k + 1), f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹|
            ≤ (k ! : ℝ) * ∑ i : Fin (k + 1),
                |f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
          _ ≤ (k ! : ℝ) * ∑ i : Fin (k + 1),
                (B * |∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹|) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hB0 (x i) (hx_mem i)) (abs_nonneg _)
          _ = W * B := by rw [← Finset.mul_sum]; dsimp only [W]; ring
      have hderiv_k (t : ℝ) :
          HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (hf_k1.differentiable_iteratedDeriv k
          (by exact_mod_cast Nat.lt_succ_self k) t).hasDerivAt
      have hcont_k1 : Continuous (iteratedDeriv (k + 1) f) :=
        hf_k1.continuous_iteratedDeriv (k + 1) le_rfl
      have hftc : ∫ t in ξ..u, iteratedDeriv (k + 1) f t =
          iteratedDeriv k f u - iteratedDeriv k f ξ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_k t)
          (hcont_k1.intervalIntegrable ξ u)
      have hint_bd : |∫ t in ξ..u, iteratedDeriv (k + 1) f t| ≤ (C₁ * B) * 2 := by
        have h1 : ‖∫ t in ξ..u, iteratedDeriv (k + 1) f t‖ ≤ (C₁ * B) * |u - ξ| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
            (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hξ_mem hu)) ht
          rw [Real.norm_eq_abs, hk_succ]
          exact hC₁ f B hB_nn hf hB0 hBm t ht_mem
        have hdist : |u - ξ| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1, hξ_mem.2],
          by linarith [hu.2, hξ_mem.1]⟩
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hC₁_pos.le hB_nn))
      have hdiff : iteratedDeriv k f u =
          iteratedDeriv k f ξ + ∫ t in ξ..u, iteratedDeriv (k + 1) f t := by linarith
      calc |iteratedDeriv k f u|
          ≤ |iteratedDeriv k f ξ| + |∫ t in ξ..u, iteratedDeriv (k + 1) f t| := by
            rw [hdiff]; exact abs_add_le _ _
        _ ≤ W * B + (C₁ * B) * 2 := add_le_add hξ_bd hint_bd
        _ = (W + 2 * C₁) * B := by ring

/-- **Uniform derivative bound for `HPoly d n` on `[-1, 1]`:** for every `2 ≤ d`, there exists
`K > 0` such that for all `1 ≤ n`, all `k ≤ d - 1`, and all `u ∈ [-1, 1]`,
`|(Polynomial.derivative^[k] (HPoly d n)).eval u| ≤ K * l1SphereCard d n`. -/
theorem exists_bound_iterate_derivative_HPoly {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ k ≤ d - 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |(Polynomial.derivative^[k] (HPoly d n)).eval u| ≤ K * (l1SphereCard d n : ℝ) := by
  let m : ℕ := d - 1
  have hC : ∀ r : Fin (m + 1), ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ → ℝ) (B : ℝ), 0 ≤ B → ContDiff ℝ (m : ℕ) f →
        (∀ u ∈ Set.Icc (-1 : ℝ) 1, |f u| ≤ B) →
        (∀ u ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv m f u| ≤ B) →
        ∀ u ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv (m - r.1) f u| ≤ C * B :=
    fun r ↦ exists_const_iteratedDeriv_bound m r.1 (Nat.lt_succ_iff.mp r.isLt)
  choose C hC_pos hC_bd using hC
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty C
  have hCmax_pos : 0 < Cmax :=
    (hC_pos 0).trans_le (Finset.le_sup' C (Finset.mem_univ (0 : Fin (m + 1))))
  let M₀ : ℝ := 2 + (((d - 1)! : ℕ) : ℝ)
  have hM₀_pos : 0 < M₀ := by positivity
  refine ⟨Cmax * M₀, mul_pos hCmax_pos hM₀_pos, fun n hn k hk u hu ↦ ?_⟩
  let B : ℝ := M₀ * (l1SphereCard d n : ℝ)
  have hcard_ge : (1 : ℝ) ≤ (l1SphereCard d n : ℝ) := by
    exact_mod_cast l1SphereCard_pos (by omega : 1 ≤ d) n
  have hB_nn : 0 ≤ B := mul_nonneg hM₀_pos.le (Nat.cast_nonneg _)
  have hcd : ContDiff ℝ (m : ℕ) (fun t : ℝ ↦ (HPoly d n).eval t) :=
    Lagrange.contDiff_polynomial_eval (HPoly d n) _
  have hB0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(HPoly d n).eval t| ≤ B := fun t ht ↦ by
    have h1 := abs_eval_HPoly_le_two hd n ht
    have h2 : (2 : ℝ) ≤ M₀ := by dsimp only [M₀]; linarith [Nat.cast_nonneg (α := ℝ) ((d - 1)!)]
    calc |(HPoly d n).eval t| ≤ 2 := h1
      _ ≤ M₀ := h2
      _ = M₀ * 1 := (mul_one M₀).symm
      _ ≤ M₀ * (l1SphereCard d n : ℝ) := mul_le_mul_of_nonneg_left hcard_ge hM₀_pos.le
  have hBm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv m (fun s ↦ (HPoly d n).eval s) t| ≤ B := by
    intro t ht
    rw [Lagrange.iteratedDeriv_polynomial_eval, iterate_derivative_HPoly hd hn]
    have h1 := abs_eval_hPoly_le_factorial_mul_l1SphereCard hd n ht
    have h2 : (((d - 1)! : ℕ) : ℝ) ≤ M₀ := by dsimp only [M₀]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  let r : Fin (m + 1) := ⟨m - k, by omega⟩
  have hmr : m - r.1 = k := by dsimp only [r]; omega
  have hstep := hC_bd r (fun t ↦ (HPoly d n).eval t) B hB_nn hcd hB0 hBm u hu
  rw [hmr, Lagrange.iteratedDeriv_polynomial_eval] at hstep
  have hCle : C r ≤ Cmax := Finset.le_sup' C (Finset.mem_univ r)
  calc |(Polynomial.derivative^[k] (HPoly d n)).eval u|
      ≤ C r * B := hstep
    _ ≤ Cmax * B := mul_le_mul_of_nonneg_right hCle hB_nn
    _ = Cmax * M₀ * (l1SphereCard d n : ℝ) := by dsimp only [B]; ring

/-! ### 3. Canonical profile series `l1ProfileFun` and its global $C^{d-1}$ extension -/

/-- Termwise `k`-th derivative series associated to a radial sequence `a : ℕ → ℝ` in dimension `d`:
`a 0 * G_{0,d}^{(k)}(u) + ∑_{n ≥ 1} a n * H_{n,d}^{(k)}(u)`. -/
def l1ProfileDerivTerm (d k : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  a 0 * (Polynomial.derivative^[k] (GPoly d 0)).eval u +
    ∑' n : ℕ, a (n + 1) * (Polynomial.derivative^[k] (HPoly d (n + 1))).eval u

/-- Definitional unfolding of `l1ProfileDerivTerm`. -/
theorem l1ProfileDerivTerm_def (d k : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    l1ProfileDerivTerm d k a u =
      a 0 * (Polynomial.derivative^[k] (GPoly d 0)).eval u +
        ∑' n : ℕ, a (n + 1) * (Polynomial.derivative^[k] (HPoly d (n + 1))).eval u := by
  rfl

/-- The canonical profile function $F_d(u) = a_0 G_{0,d}(u) + \sum_{n=1}^\infty a_n H_{n,d}(u)$
on $[-1, 1]$ corresponding to radial Fourier coefficients `a : ℕ → ℝ`. -/
def l1ProfileFun (d : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  a 0 * (GPoly d 0).eval u + ∑' n : ℕ, a (n + 1) * (HPoly d (n + 1)).eval u

/-- Definitional unfolding of `l1ProfileFun`. -/
theorem l1ProfileFun_def (d : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    l1ProfileFun d a u =
      a 0 * (GPoly d 0).eval u + ∑' n : ℕ, a (n + 1) * (HPoly d (n + 1)).eval u := by
  rfl

private lemma l1ProfileDerivTerm_zero_eq (d : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    l1ProfileDerivTerm d 0 a u = l1ProfileFun d a u := rfl

/-- **Trigonometric series evaluation of `l1ProfileFun` at `u = Real.cos θ`:** for `2 ≤ d` and
`a : ℕ → ℝ` with `∑ |a n| N_d(n) < ∞`, the trigonometric series in `l1ProfileFun` is summable,
separates the $n = 0$ term $a_0 G_{0,d}(\cos\theta)$, and sums $n \ge 1$ with sign factor
$(-1)^{\lfloor(d-1)/2\rfloor}$. -/
theorem l1ProfileFun_cos {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) (θ : ℝ) :
    Summable (fun n : ℕ ↦ a (n + 1) *
      (if Even d then -Real.sin (((n + 1 : ℕ) : ℝ) * θ)
       else Real.cos (((n + 1 : ℕ) : ℝ) * θ))) ∧
    l1ProfileFun d a (Real.cos θ) =
      a 0 * (GPoly d 0).eval (Real.cos θ) +
        2 * (-1 : ℝ) ^ ((d - 1) / 2) * (Real.sin θ) ^ (d - 1) *
          ∑' n : ℕ, a (n + 1) *
            (if Even d then -Real.sin (((n + 1 : ℕ) : ℝ) * θ)
             else Real.cos (((n + 1 : ℕ) : ℝ) * θ)) := by
  have ha_shift : Summable fun n : ℕ ↦ |a (n + 1)| * (l1SphereCard d (n + 1) : ℝ) :=
    (summable_nat_add_iff 1).mpr ha
  refine ⟨Summable.of_norm_bounded ha_shift fun n ↦ ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_mul]
    have htrig : |if Even d then -Real.sin (((n + 1 : ℕ) : ℝ) * θ)
        else Real.cos (((n + 1 : ℕ) : ℝ) * θ)| ≤ 1 := by
      split_ifs
      · rw [abs_neg]; exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hcard : (1 : ℝ) ≤ (l1SphereCard d (n + 1) : ℝ) := by
      exact_mod_cast l1SphereCard_pos (by omega) (n + 1)
    exact mul_le_mul_of_nonneg_left (htrig.trans hcard) (abs_nonneg _)
  · rw [l1ProfileFun_def, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [HPoly_eval_cos hd (n + 1) θ]
    ring

private def clampUnit (u : ℝ) : ℝ := max (-1 : ℝ) (min 1 u)

private lemma clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [clampUnit]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : clampUnit u = u := by
  dsimp only [clampUnit]
  rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit; fun_prop

private def l1ProfileExtAux (d : ℕ) (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, u => l1ProfileDerivTerm d (d - 1) a (clampUnit u)
  | r + 1, u =>
      l1ProfileDerivTerm d (d - 1 - (r + 1)) a 0 +
        ∫ t in (0 : ℝ)..u, l1ProfileExtAux d a r t

/-- Canonical global $C^{d-1}(\mathbb{R})$ extension of `l1ProfileFun d a`, constructed by
integrating the clamped $(d-1)$-th derivative series $(d - 1)$ times from $0$ with initial
conditions matching `l1ProfileDerivTerm` at $0$. On `[-1, 1]`, it agrees pointwise with
`l1ProfileFun d a`. -/
def l1ProfileExt (d : ℕ) (a : ℕ → ℝ) : ℝ → ℝ :=
  l1ProfileExtAux d a (d - 1)

private lemma l1ProfileDerivTerm_top_eq_tsum_hPoly {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ))
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    l1ProfileDerivTerm d (d - 1) a u = ∑' n : ℕ, a n * (hPoly d n).eval u := by
  rw [l1ProfileDerivTerm_def, iterate_derivative_GPoly_zero hd]
  have hsum_h : Summable fun n : ℕ ↦ a n * (hPoly d n).eval u := by
    refine Summable.of_norm_bounded (ha.mul_left (((d - 1)! : ℕ) : ℝ)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |a n| * |(hPoly d n).eval u|
        ≤ |a n| * ((((d - 1)! : ℕ) : ℝ) * (l1SphereCard d n : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_eval_hPoly_le_factorial_mul_l1SphereCard hd n hu)
            (abs_nonneg _)
      _ = (((d - 1)! : ℕ) : ℝ) * (|a n| * (l1SphereCard d n : ℝ)) := by ring
  rw [hsum_h.tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [iterate_derivative_HPoly hd (Nat.succ_pos n)]

private lemma continuous_l1ProfileExtAux_zero {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) :
    Continuous (l1ProfileExtAux d a 0) := by
  have heq : l1ProfileExtAux d a 0 = fun u ↦ ∑' n : ℕ, a n * (hPoly d n).eval (clampUnit u) :=
    funext fun u ↦ l1ProfileDerivTerm_top_eq_tsum_hPoly hd ha (clampUnit_mem_Icc u)
  rw [heq]
  refine continuous_tsum (fun n ↦ continuous_const.mul ((hPoly d n).continuous.comp
    continuous_clampUnit)) (ha.mul_left (((d - 1)! : ℕ) : ℝ)) fun n u ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |a n| * |(hPoly d n).eval (clampUnit u)|
      ≤ |a n| * ((((d - 1)! : ℕ) : ℝ) * (l1SphereCard d n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (abs_eval_hPoly_le_factorial_mul_l1SphereCard hd n (clampUnit_mem_Icc u)) (abs_nonneg _)
    _ = (((d - 1)! : ℕ) : ℝ) * (|a n| * (l1SphereCard d n : ℝ)) := by ring

private lemma contDiff_l1ProfileExtAux {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) (r : ℕ) :
    ContDiff ℝ (r : ℕ) (l1ProfileExtAux d a r) := by
  induction r with
  | zero => exact (contDiff_zero (𝕜 := ℝ)).mpr (continuous_l1ProfileExtAux_zero hd ha)
  | succ r ih =>
    have hcont : Continuous (l1ProfileExtAux d a r) := ih.continuous
    have hhd (u : ℝ) : HasDerivAt (l1ProfileExtAux d a (r + 1)) (l1ProfileExtAux d a r u) u := by
      simpa [l1ProfileExtAux] using
        (hasDerivAt_intervalIntegral_of_continuous hcont u).const_add
          (l1ProfileDerivTerm d (d - 1 - (r + 1)) a 0)
    have hderiv : deriv (l1ProfileExtAux d a (r + 1)) = l1ProfileExtAux d a r :=
      funext fun u ↦ (hhd u).deriv
    rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hhd u).differentiableAt, ?_, ?_⟩
    · intro hω; exact absurd hω (by simp)
    · rwa [hderiv]

private lemma iteratedDeriv_l1ProfileExtAux {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) (r : ℕ) :
    iteratedDeriv r (l1ProfileExtAux d a r) = l1ProfileExtAux d a 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hcont : Continuous (l1ProfileExtAux d a r) := (contDiff_l1ProfileExtAux hd ha r).continuous
    have hderiv : deriv (l1ProfileExtAux d a (r + 1)) = l1ProfileExtAux d a r :=
      funext fun u ↦ ((hasDerivAt_intervalIntegral_of_continuous hcont u).const_add _).deriv
    rw [iteratedDeriv_succ', hderiv, ih]

private lemma intervalIntegral_tsum_of_norm_le {f : ℕ → ℝ → ℝ} {v : ℕ → ℝ} {a b : ℝ}
    (hcont : ∀ n, Continuous (f n)) (hv : Summable v)
    (hbd : ∀ n, ∀ t ∈ Set.uIcc a b, ‖f n t‖ ≤ v n) :
    ∫ t in a..b, ∑' n : ℕ, f n t = ∑' n : ℕ, ∫ t in a..b, f n t := by
  have hIoc (x y : ℝ) (hxy : x ≤ y) (hsub : Set.Ioc x y ⊆ Set.uIcc a b) :
      ∫ t in Set.Ioc x y, ∑' n : ℕ, f n t = ∑' n : ℕ, ∫ t in Set.Ioc x y, f n t := by
    have hint : ∀ n : ℕ, IntegrableOn (f n) (Set.Ioc x y) volume := fun n ↦
      (hcont n).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnorm : Summable fun n : ℕ ↦ ∫ t in Set.Ioc x y, ‖f n t‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hv.mul_right (y - x))
      calc ∫ t in Set.Ioc x y, ‖f n t‖
          ≤ ∫ _t in Set.Ioc x y, v n := by
            refine setIntegral_mono_on (hint n).norm
              (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦ hbd n t (hsub ht)
        _ = v n * (y - x) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxy, mul_comm]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm).symm
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]
    exact hIoc a b hab (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hab]))
  · simp_rw [intervalIntegral.integral_of_ge hba]
    rw [hIoc b a hba (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_ge hba])), ← tsum_neg]

private lemma l1ProfileExtAux_eq_derivTerm {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) :
    ∀ r ≤ d - 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      l1ProfileExtAux d a r u = l1ProfileDerivTerm d (d - 1 - r) a u := by
  obtain ⟨K, _, hK⟩ := exists_bound_iterate_derivative_HPoly hd
  have ha_shift : Summable fun n : ℕ ↦ |a (n + 1)| * (l1SphereCard d (n + 1) : ℝ) :=
    (summable_nat_add_iff 1).mpr ha
  intro r
  induction r with
  | zero =>
    intro _ u hu
    simp only [l1ProfileExtAux, Nat.sub_zero, clampUnit_of_mem_Icc hu]
  | succ r ih =>
    intro hr u hu
    set j : ℕ := d - 1 - (r + 1)
    have hj_succ : j + 1 = d - 1 - r := by omega
    have hj_le : j ≤ d - 1 := by omega
    have hj1_le : j + 1 ≤ d - 1 := by omega
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have huIcc_sub : Set.uIcc (0 : ℝ) u ⊆ Set.Icc (-1 : ℝ) 1 := Set.uIcc_subset_Icc h0_mem hu
    have hcongr : ∫ t in (0 : ℝ)..u, l1ProfileExtAux d a r t =
        ∫ t in (0 : ℝ)..u, l1ProfileDerivTerm d (j + 1) a t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hj_succ]
      exact ih (by omega) t (huIcc_sub ht)
    have hterm_bd (k : ℕ) (hk : k ≤ d - 1) (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
        ‖a (n + 1) * (Polynomial.derivative^[k] (HPoly d (n + 1))).eval t‖ ≤
          K * (|a (n + 1)| * (l1SphereCard d (n + 1) : ℝ)) := by
      rw [Real.norm_eq_abs, abs_mul]
      calc |a (n + 1)| * |(Polynomial.derivative^[k] (HPoly d (n + 1))).eval t|
          ≤ |a (n + 1)| * (K * (l1SphereCard d (n + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hK (n + 1) (Nat.succ_pos n) k hk t ht) (abs_nonneg _)
        _ = K * (|a (n + 1)| * (l1SphereCard d (n + 1) : ℝ)) := by ring
    have hsum_j (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
        Summable fun n : ℕ ↦ a (n + 1) * (Polynomial.derivative^[j] (HPoly d (n + 1))).eval t :=
      Summable.of_norm_bounded (ha_shift.mul_left K) fun n ↦ hterm_bd j hj_le n t ht
    have hcont_tsum : ContinuousOn
        (fun t : ℝ ↦ ∑' n : ℕ, a (n + 1) *
          (Polynomial.derivative^[j + 1] (HPoly d (n + 1))).eval t)
        (Set.Icc (-1 : ℝ) 1) :=
      continuousOn_tsum (fun n ↦ (continuous_const.mul
        (Polynomial.derivative^[j + 1] (HPoly d (n + 1))).continuous).continuousOn)
        (ha_shift.mul_left K) (fun n t ht ↦ hterm_bd (j + 1) hj1_le n t ht)
    have hint_poly (P : ℝ[X]) :
        ∫ t in (0 : ℝ)..u, (Polynomial.derivative^[j + 1] P).eval t =
          (Polynomial.derivative^[j] P).eval u - (Polynomial.derivative^[j] P).eval 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ (Polynomial.derivative^[j] P).eval s)
        (f' := fun s : ℝ ↦ (Polynomial.derivative^[j + 1] P).eval s) (fun t _ ↦ ?_)
        ((Polynomial.derivative^[j + 1] P).continuous.intervalIntegrable 0 u)
      rw [Function.iterate_succ_apply']
      exact (Polynomial.derivative^[j] P).hasDerivAt t
    have hint_G :
        ∫ t in (0 : ℝ)..u, a 0 * (Polynomial.derivative^[j + 1] (GPoly d 0)).eval t =
          a 0 * (Polynomial.derivative^[j] (GPoly d 0)).eval u -
            a 0 * (Polynomial.derivative^[j] (GPoly d 0)).eval 0 := by
      rw [intervalIntegral.integral_const_mul, hint_poly]; ring
    have hint_H :
        ∫ t in (0 : ℝ)..u,
            ∑' n : ℕ, a (n + 1) * (Polynomial.derivative^[j + 1] (HPoly d (n + 1))).eval t =
          (∑' n : ℕ, a (n + 1) * (Polynomial.derivative^[j] (HPoly d (n + 1))).eval u) -
            (∑' n : ℕ, a (n + 1) * (Polynomial.derivative^[j] (HPoly d (n + 1))).eval 0) := by
      rw [intervalIntegral_tsum_of_norm_le
          (f := fun n t ↦ a (n + 1) * (Polynomial.derivative^[j + 1] (HPoly d (n + 1))).eval t)
          (fun n ↦ continuous_const.mul
            (Polynomial.derivative^[j + 1] (HPoly d (n + 1))).continuous)
          (ha_shift.mul_left K) (fun n t ht ↦ hterm_bd (j + 1) hj1_le n t (huIcc_sub ht)),
        ← (hsum_j u hu).tsum_sub (hsum_j 0 h0_mem)]
      refine tsum_congr fun n ↦ ?_
      rw [intervalIntegral.integral_const_mul, hint_poly]; ring
    have hadd_int :
        ∫ t in (0 : ℝ)..u, l1ProfileDerivTerm d (j + 1) a t =
          (∫ t in (0 : ℝ)..u, a 0 * (Polynomial.derivative^[j + 1] (GPoly d 0)).eval t) +
            ∫ t in (0 : ℝ)..u,
              ∑' n : ℕ, a (n + 1) * (Polynomial.derivative^[j + 1] (HPoly d (n + 1))).eval t := by
      simp_rw [l1ProfileDerivTerm_def]
      exact intervalIntegral.integral_add
        ((continuous_const.mul
          (Polynomial.derivative^[j + 1] (GPoly d 0)).continuous).intervalIntegrable 0 u)
        ((hcont_tsum.mono huIcc_sub).intervalIntegrable)
    change l1ProfileDerivTerm d j a 0 + ∫ t in (0 : ℝ)..u, l1ProfileExtAux d a r t =
      l1ProfileDerivTerm d j a u
    rw [hcongr, hadd_int, hint_G, hint_H, l1ProfileDerivTerm_def, l1ProfileDerivTerm_def]
    ring

/-- Global $C^{d-1}(\mathbb{R})$ regularity of `l1ProfileExt d a` whenever `2 ≤ d` and
`∑ |a n| N_d(n) < ∞`. -/
theorem contDiff_l1ProfileExt {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) :
    ContDiff ℝ (d - 1 : ℕ) (l1ProfileExt d a) := by
  simpa only [l1ProfileExt] using contDiff_l1ProfileExtAux hd ha (d - 1)

/-- Identification of the `(d - 1)`-th derivative of `l1ProfileExt d a` on `[-1, 1]` with the
`hPoly` series `∑' n, a n * (hPoly d n).eval u`. -/
theorem iteratedDeriv_l1ProfileExt_eq_tsum_hPoly {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ))
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    iteratedDeriv (d - 1) (l1ProfileExt d a) u = ∑' n : ℕ, a n * (hPoly d n).eval u := by
  change iteratedDeriv (d - 1) (l1ProfileExtAux d a (d - 1)) u = _
  rw [iteratedDeriv_l1ProfileExtAux hd ha (d - 1)]
  simpa only [l1ProfileExtAux, clampUnit_of_mem_Icc hu] using
    l1ProfileDerivTerm_top_eq_tsum_hPoly hd ha hu

/-- Pointwise agreement `l1ProfileExt d a u = l1ProfileFun d a u` on `[-1, 1]`. -/
theorem l1ProfileExt_eq_l1ProfileFun {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ))
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    l1ProfileExt d a u = l1ProfileFun d a u := by
  change l1ProfileExtAux d a (d - 1) u = _
  rw [l1ProfileExtAux_eq_derivTerm hd ha (d - 1) le_rfl u hu, Nat.sub_self,
    l1ProfileDerivTerm_zero_eq]

/-- $C^{d-1}([-1, 1])$ regularity of the canonical profile series `l1ProfileFun d a`. -/
theorem contDiffOn_l1ProfileFun {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) :
    ContDiffOn ℝ (d - 1 : ℕ) (l1ProfileFun d a) (Set.Icc (-1 : ℝ) 1) :=
  (contDiff_l1ProfileExt hd ha).contDiffOn.congr fun _ hu ↦
    (l1ProfileExt_eq_l1ProfileFun hd ha hu).symm

/-- **Hermite--Genocchi expansion of `l1ProfileExt d a`:** for `2 ≤ d`, summable `|a n| N_d(n)`,
and all `θ : Torus d` (including coalescing cosine knots),
`torusHermiteGenocchi d (l1ProfileExt d a) θ = ∑' n, a n * E_n(θ)`. -/
theorem torusHermiteGenocchi_l1ProfileExt_eq_tsum_l1ShellSum {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) (θ : Torus d) :
    torusHermiteGenocchi d (l1ProfileExt d a) θ =
      ∑' n : ℕ, a n * l1ShellSum d n θ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [torusHermiteGenocchi_succ, Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply]
  let x : Fin (m + 1) → ℝ := fun i ↦ cosCircle (θ i)
  have hsub : convexHull ℝ (Set.range x) ⊆ Set.Icc (-1 : ℝ) 1 :=
    (convex_Icc (-1 : ℝ) 1).convexHull_subset_iff.mpr
      (Set.range_subset_iff.mpr fun i ↦ cosCircle_mem_Icc (θ i))
  have hcongr :
      ∫ u in TauCeti.fullSimplex m, iteratedDeriv m (l1ProfileExt (m + 1) a)
          (Lagrange.simplexBarycenter x u) =
        ∫ u in TauCeti.fullSimplex m,
          ∑' n : ℕ, a n * (hPoly (m + 1) n).eval (Lagrange.simplexBarycenter x u) :=
    setIntegral_congr_fun (TauCeti.isClosed_fullSimplex m).measurableSet fun u hu ↦ by
      have hmem : Lagrange.simplexBarycenter x u ∈ Set.Icc (-1 : ℝ) 1 :=
        hsub (Lagrange.simplexBarycenter_mem_convexHull x hu)
      simpa only [Nat.add_sub_cancel] using
        iteratedDeriv_l1ProfileExt_eq_tsum_hPoly hd ha hmem
  rw [hcongr]
  have hint_n (n : ℕ) : IntegrableOn
      (fun u ↦ a n * (hPoly (m + 1) n).eval (Lagrange.simplexBarycenter x u))
      (TauCeti.fullSimplex m) volume :=
    ((continuous_const.mul
      ((hPoly (m + 1) n).continuous.comp
        (Lagrange.continuous_simplexBarycenter x))).continuousOn).integrableOn_compact
      (TauCeti.isCompact_fullSimplex m)
  have hnorm_sum : Summable fun n : ℕ ↦
      ∫ u in TauCeti.fullSimplex m,
        ‖a n * (hPoly (m + 1) n).eval (Lagrange.simplexBarycenter x u)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ha
    calc ∫ u in TauCeti.fullSimplex m,
          ‖a n * (hPoly (m + 1) n).eval (Lagrange.simplexBarycenter x u)‖
        ≤ ∫ _u in TauCeti.fullSimplex m,
            (m ! : ℝ) * (|a n| * (l1SphereCard (m + 1) n : ℝ)) := by
          refine setIntegral_mono_on (hint_n n).norm
            (integrableOn_const (TauCeti.isCompact_fullSimplex m).measure_lt_top.ne)
            (TauCeti.isClosed_fullSimplex m).measurableSet fun u hu ↦ ?_
          have hmem : Lagrange.simplexBarycenter x u ∈ Set.Icc (-1 : ℝ) 1 :=
            hsub (Lagrange.simplexBarycenter_mem_convexHull x hu)
          rw [Real.norm_eq_abs, abs_mul]
          have hbd := abs_eval_hPoly_le_factorial_mul_l1SphereCard hd n hmem
          rw [Nat.add_sub_cancel] at hbd
          calc |a n| * |(hPoly (m + 1) n).eval (Lagrange.simplexBarycenter x u)|
              ≤ |a n| * ((m ! : ℝ) * (l1SphereCard (m + 1) n : ℝ)) :=
                mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
            _ = (m ! : ℝ) * (|a n| * (l1SphereCard (m + 1) n : ℝ)) := by ring
      _ = |a n| * (l1SphereCard (m + 1) n : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, TauCeti.volume_real_fullSimplex m]
          have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hfac]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_n hnorm_sum]
  refine tsum_congr fun n ↦ ?_
  rw [integral_const_mul]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [l1ShellSum_zero_eq_hermiteGenocchi_GPoly hm θ, Lagrange.hermiteGenocchi_apply,
      Lagrange.simplexAverage_apply]
    refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex m).measurableSet fun u _ ↦ ?_
    rw [Lagrange.iteratedDeriv_polynomial_eval,
      show Polynomial.derivative^[m] (GPoly (m + 1) 0) = hPoly (m + 1) 0 by
        simpa only [Nat.add_sub_cancel] using iterate_derivative_GPoly_zero hd]
  · rw [l1ShellSum_eq_hermiteGenocchi_HPoly hm (Nat.pos_of_ne_zero hn0) θ,
      Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply]
    refine setIntegral_congr_fun (TauCeti.isClosed_fullSimplex m).measurableSet fun u _ ↦ ?_
    rw [Lagrange.iteratedDeriv_polynomial_eval,
      show Polynomial.derivative^[m] (HPoly (m + 1) n) = hPoly (m + 1) n by
        simpa only [Nat.add_sub_cancel] using
          iterate_derivative_HPoly hd (Nat.pos_of_ne_zero hn0)]

/-- **Divided-difference expansion of `l1ProfileFun d a` on pairwise distinct cosine knots:**
for `2 ≤ d`, summable `|a n| N_d(n)`, and injective `i ↦ cosCircle (θ i)`,
`Lagrange.dividedDiff (cosCircle ∘ θ) (l1ProfileFun d a) = ∑' n, a n * E_n(θ)`. -/
theorem dividedDiff_l1ProfileFun_eq_tsum_l1ShellSum {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) {θ : Torus d}
    (hinj : Function.Injective (fun i ↦ cosCircle (θ i))) :
    Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileFun d a) =
      ∑' n : ℕ, a n * l1ShellSum d n θ := by
  have hdd_eq :
      Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileFun d a) =
        Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (l1ProfileExt d a) := by
    rw [Lagrange.dividedDiff_apply, Lagrange.dividedDiff_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [l1ProfileExt_eq_l1ProfileFun hd ha (cosCircle_mem_Icc (θ i))]
  rw [hdd_eq, ← torusHermiteGenocchi_eq_dividedDiff (by omega) (contDiff_l1ProfileExt hd ha) hinj,
    torusHermiteGenocchi_l1ProfileExt_eq_tsum_l1ShellSum hd ha θ]

/-- Fourier coefficients of the torus function generated by `l1ProfileExt d a`:
`torusFourierCoeffReal f α = a (l1Norm α)`. -/
theorem torusFourierCoeffReal_torusHermiteGenocchi_l1ProfileExt {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) (α : Fin d → ℤ) :
    torusFourierCoeffReal (torusHermiteGenocchi d (l1ProfileExt d a)) α =
      (a (l1Norm α) : ℂ) := by
  rw [torusFourierCoeffReal_def]
  have hrew :
      (fun θ : Torus d ↦ torusChar (-α) θ *
          ((torusHermiteGenocchi d (l1ProfileExt d a) θ : ℝ) : ℂ)) =
        fun θ ↦ ∑' n : ℕ, (a n : ℂ) * (torusChar (-α) θ * (l1ShellSum d n θ : ℂ)) := by
    funext θ
    rw [torusHermiteGenocchi_l1ProfileExt_eq_tsum_l1ShellSum hd ha θ]
    have hsum_R : Summable fun n : ℕ ↦ a n * l1ShellSum d n θ :=
      Summable.of_norm_bounded ha fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_l1ShellSum_le d n θ) (abs_nonneg _)
    have hofR : ((∑' n : ℕ, a n * l1ShellSum d n θ : ℝ) : ℂ) =
        ∑' n : ℕ, ((a n * l1ShellSum d n θ : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum_R.hasSum).tsum_eq.symm
    rw [hofR, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    push_cast; ring
  rw [hrew]
  have hint_n (n : ℕ) : Integrable
      (fun θ : Torus d ↦ (a n : ℂ) * (torusChar (-α) θ * (l1ShellSum d n θ : ℂ)))
      (torusMeasure d) :=
    ((continuous_const.mul ((torusChar (-α)).continuous.mul
      (Complex.continuous_ofReal.comp (continuous_l1ShellSum d n)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hnorm_sum : Summable fun n : ℕ ↦
      ∫ θ, ‖(a n : ℂ) * (torusChar (-α) θ * (l1ShellSum d n θ : ℂ))‖ ∂torusMeasure d := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ha
    calc ∫ θ, ‖(a n : ℂ) * (torusChar (-α) θ * (l1ShellSum d n θ : ℂ))‖ ∂torusMeasure d
        ≤ ∫ _θ, |a n| * (l1SphereCard d n : ℝ) ∂torusMeasure d :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun θ ↦ by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_torusChar_apply,
                one_mul]
              exact mul_le_mul_of_nonneg_left (abs_l1ShellSum_le d n θ) (abs_nonneg _))
      _ = |a n| * (l1SphereCard d n : ℝ) := by simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_n hnorm_sum]
  have hterm (n : ℕ) :
      ∫ θ, (a n : ℂ) * (torusChar (-α) θ * (l1ShellSum d n θ : ℂ)) ∂torusMeasure d =
        if n = l1Norm α then (a (l1Norm α) : ℂ) else 0 := by
    rw [integral_const_mul, ← torusFourierCoeffReal_def, torusFourierCoeffReal_l1ShellSum]
    by_cases h : n = l1Norm α
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm, tsum_ite_eq]

/-- The torus function generated by `l1ProfileExt d a` is $\ell^1$-invariant. -/
theorem isL1Invariant_torusHermiteGenocchi_l1ProfileExt {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) :
    IsL1Invariant (torusHermiteGenocchi d (l1ProfileExt d a)) :=
  fun α β h ↦ by
    rw [torusFourierCoeffReal_torusHermiteGenocchi_l1ProfileExt hd ha α,
      torusFourierCoeffReal_torusHermiteGenocchi_l1ProfileExt hd ha β, h]

/-- Radial Fourier coefficients of `torusHermiteGenocchi d (l1ProfileExt d a)` recover `a`. -/
theorem l1FourierCoeff_torusHermiteGenocchi_l1ProfileExt {d : ℕ} (hd : 2 ≤ d) {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ |a n| * (l1SphereCard d n : ℝ)) (n : ℕ) :
    l1FourierCoeff (torusHermiteGenocchi d (l1ProfileExt d a)) n = (a n : ℂ) := by
  have hd0 : d ≠ 0 := by omega
  simp only [l1FourierCoeff_def, hd0, ↓reduceDIte]
  rw [torusFourierCoeffReal_torusHermiteGenocchi_l1ProfileExt hd ha,
    l1Norm_single_zero (by omega) n]

/-- Equivalence between full Fourier-series summability on $\mathbb{Z}^d$ and weighted radial
summability $\sum_{n=0}^\infty |\mathrm{Re}(\hat{f}_n)| N_d(n) < \infty$ for $\ell^1$-invariant
functions (`1 ≤ d`). -/
theorem summable_torusFourierCoeffReal_iff_of_isL1Invariant {d : ℕ} (hd : 1 ≤ d)
    {f : Torus d → ℝ} (hinv : IsL1Invariant f) :
    Summable (torusFourierCoeffReal f) ↔
      Summable (fun n : ℕ ↦ |(l1FourierCoeff f n).re| * (l1SphereCard d n : ℝ)) := by
  have hnorm_eq (α : Fin d → ℤ) :
      ‖torusFourierCoeffReal f α‖ = |(l1FourierCoeff f (l1Norm α)).re| := by
    rw [hinv.torusFourierCoeffReal_eq hd α]
    have hc : l1FourierCoeff f (l1Norm α) = ((l1FourierCoeff f (l1Norm α)).re : ℂ) :=
      Complex.ext rfl (by simpa using hinv.l1FourierCoeff_im_eq_zero (l1Norm α))
    conv_lhs => rw [hc]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hdisj {i j : ℕ} (hij : i ≠ j) : Disjoint (l1Sphere d i) (l1Sphere d j) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hij ((mem_l1Sphere_iff.mp h1).symm.trans (mem_l1Sphere_iff.mp h2))
  constructor
  · intro hsum
    have hnorm := hsum.norm
    refine summable_of_sum_le (c := ∑' α : Fin d → ℤ, ‖torusFourierCoeffReal f α‖)
      (fun _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) fun s ↦ ?_
    calc ∑ n ∈ s, |(l1FourierCoeff f n).re| * (l1SphereCard d n : ℝ)
        = ∑ α ∈ s.biUnion (l1Sphere d), ‖torusFourierCoeffReal f α‖ := by
          rw [Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_congr rfl (fun α hα ↦ by rw [hnorm_eq α, mem_l1Sphere_iff.mp hα]),
            Finset.sum_const, nsmul_eq_mul, mul_comm, l1SphereCard_def]
      _ ≤ ∑' α : Fin d → ℤ, ‖torusFourierCoeffReal f α‖ :=
          hnorm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  · intro hsum
    refine Summable.of_norm <|
      summable_of_sum_le (c := ∑' n : ℕ, |(l1FourierCoeff f n).re| * (l1SphereCard d n : ℝ))
        (fun _ ↦ norm_nonneg _) fun F ↦ ?_
    let N : ℕ := F.sup l1Norm
    have hsub : F ⊆ l1Ball d N := fun α hα ↦
      mem_l1Ball_iff.mpr (Finset.le_sup (f := l1Norm) hα)
    calc ∑ α ∈ F, ‖torusFourierCoeffReal f α‖
        ≤ ∑ α ∈ l1Ball d N, ‖torusFourierCoeffReal f α‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ n ∈ Finset.range (N + 1), |(l1FourierCoeff f n).re| * (l1SphereCard d n : ℝ) := by
          rw [l1Ball_eq_biUnion_l1Sphere, Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_congr rfl (fun α hα ↦ by rw [hnorm_eq α, mem_l1Sphere_iff.mp hα]),
            Finset.sum_const, nsmul_eq_mul, mul_comm, l1SphereCard_def]
      _ ≤ ∑' n : ℕ, |(l1FourierCoeff f n).re| * (l1SphereCard d n : ℝ) :=
          hsum.sum_le_tsum _ (fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

/-- Fourier coefficients of `torusHermiteGenocchi d F` (`2 ≤ d`, `F ∈ C^{d-1}(ℝ)`):
`torusFourierCoeffReal (torusHermiteGenocchi d F) α` equals
`∫ u in -1..1, iteratedDeriv (d - 1) F u * bsplineFourierMean d (l1Norm α) u`. -/
theorem torusFourierCoeffReal_torusHermiteGenocchi {d : ℕ} (hd : 2 ≤ d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ (d - 1 : ℕ) F) (α : Fin d → ℤ) :
    torusFourierCoeffReal (torusHermiteGenocchi d F) α =
      ((∫ u in (-1 : ℝ)..1,
        iteratedDeriv (d - 1) F u * bsplineFourierMean d (l1Norm α) u : ℝ) : ℂ) := by
  let g : ℝ → ℝ := iteratedDeriv (d - 1) F
  have hg_cont : Continuous g := hF.continuous_iteratedDeriv (d - 1) le_rfl
  obtain ⟨u₀, _, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num)) (continuous_abs.comp hg_cont).continuousOn
  let M : ℝ := |g u₀|
  have hg_bd {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |g u| ≤ M := hmax hu
  have hae_peano : ∀ᵐ θ ∂torusMeasure d,
      torusHermiteGenocchi d F θ = ∫ u in (-1 : ℝ)..1, g u * torusBSpline d u θ :=
    (ae_exists_cosCircle_ne hd).mono fun θ hne ↦
      torusHermiteGenocchi_eq_integral_torusBSpline hd hF hne
  rw [torusFourierCoeffReal_def]
  have hcongr : ∫ θ, torusChar (-α) θ * ((torusHermiteGenocchi d F θ : ℝ) : ℂ) ∂torusMeasure d =
      ∫ θ, (∫ u in Set.Ioc (-1 : ℝ) 1,
        torusChar (-α) θ * ((g u * torusBSpline d u θ : ℝ) : ℂ)) ∂torusMeasure d := by
    refine integral_congr_ae (hae_peano.mono fun θ hθ ↦ ?_)
    dsimp only
    rw [hθ, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_complex_ofReal, ← integral_const_mul]
  rw [hcongr]
  let H : ℝ × Torus d → ℂ := fun p ↦
    torusChar (-α) p.2 * ((g p.1 * torusBSpline d p.1 p.2 : ℝ) : ℂ)
  have hH_int : Integrable H
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)) := by
    have hmeas : Measurable H :=
      ((torusChar (-α)).continuous.comp continuous_snd).measurable.mul <|
        Complex.continuous_ofReal.measurable.comp <|
          (hg_cont.comp continuous_fst).measurable.mul (measurable_torusBSpline d)
    refine ((integrable_uncurry_torusBSpline hd).norm.const_mul M).mono'
      hmeas.aestronglyMeasurable ?_
    have hae_ioc : ∀ᵐ p : ℝ × Torus d
        ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)),
        p.1 ∈ Set.Ioc (-1 : ℝ) 1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_ioc] with p hp
    change ‖H p‖ ≤ M * ‖torusBSpline d p.1 p.2‖
    simp only [H, norm_mul, norm_torusChar_apply, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (torusBSpline_nonneg d p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (hg_bd (Set.Ioc_subset_Icc_self hp))
      (torusBSpline_nonneg d p.1 p.2)
  rw [← MeasureTheory.integral_integral_swap (f := fun u θ ↦ H (u, θ)) hH_int,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hpull : (fun θ : Torus d ↦ H (u, θ)) =
      fun θ ↦ (g u : ℂ) * (torusChar (-α) θ * (torusBSpline d u θ : ℂ)) :=
    funext fun θ ↦ by simp only [H, Complex.ofReal_mul]; ring
  rw [hpull, integral_const_mul, ← torusFourierCoeffReal_def,
    torusFourierCoeffReal_torusBSpline hd u α, Complex.ofReal_mul]

/-- Every torus function of the form `torusHermiteGenocchi d F` (`2 ≤ d`, `F ∈ C^{d-1}(ℝ)`) is
$\ell^1$-invariant. -/
theorem isL1Invariant_torusHermiteGenocchi {d : ℕ} (hd : 2 ≤ d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ (d - 1 : ℕ) F) :
    IsL1Invariant (torusHermiteGenocchi d F) :=
  fun α β h ↦ by
    rw [torusFourierCoeffReal_torusHermiteGenocchi hd hF α,
      torusFourierCoeffReal_torusHermiteGenocchi hd hF β, h]

/-- Radial Fourier coefficient formula for `torusHermiteGenocchi d F` (`2 ≤ d`, `F ∈ C^{d-1}(ℝ)`):
`l1FourierCoeff (torusHermiteGenocchi d F) n` equals
`∫ u in -1..1, iteratedDeriv (d - 1) F u * bsplineFourierMean d n u`. -/
theorem l1FourierCoeff_torusHermiteGenocchi {d : ℕ} (hd : 2 ≤ d) {F : ℝ → ℝ}
    (hF : ContDiff ℝ (d - 1 : ℕ) F) (n : ℕ) :
    l1FourierCoeff (torusHermiteGenocchi d F) n =
      ((∫ u in (-1 : ℝ)..1,
        iteratedDeriv (d - 1) F u * bsplineFourierMean d n u : ℝ) : ℂ) := by
  have hd0 : d ≠ 0 := by omega
  simp only [l1FourierCoeff_def, hd0, ↓reduceDIte]
  rw [torusFourierCoeffReal_torusHermiteGenocchi hd hF, l1Norm_single_zero (by omega) n]

end Papers.arxiv_2208_02167

end
