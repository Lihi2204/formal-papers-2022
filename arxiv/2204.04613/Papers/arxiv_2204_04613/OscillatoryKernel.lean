module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On an exponential sum related
   to the M\"{o}bius function", arXiv:2204.04613 (v2), https://arxiv.org/abs/2204.04613.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Mellin-Exponential Kernel Estimates (`arXiv:2204.04613v2`)

This module establishes pointwise, stationary-phase, and $L^1$-integrated estimates for the
oscillatory Mellin-exponential kernel

$$J(t) = \int_1^y u^{\sigma - 1 + it}\,e(\gamma u)\,du \qquad (1/2 \le \sigma < 1,\; y \ge 1)$$

under standard Lean axioms. These bounds arise after continuous Abel partial summation and
integration by parts on shifted Perron integrals of Dirichlet $L$-function reciprocals, and
underpin the Baker–Harman rational-approximation bound in `BakerHarman.lean`.

The estimates combine:
1. Trivial $L^1$ domination $|J(t)| \le 2 y^\sigma$ for small heights $|t| \le 1$.
2. First-derivative integration by parts $|J_{[u_1, u_2]}(t)| \le 5 u_2^\sigma / M_0$ on intervals
   where the phase derivative $|t + 2\pi\gamma u|$ is bounded below by $M_0 > 0$.
3. Dyadic stationary-phase excision of width $\delta = U / \sqrt{|t|}$ around the stationary point
   $u_0 = -t / (2\pi\gamma)$, yielding $|J(t)| \lesssim \log(2y)\,y^\sigma / \sqrt{|t|}$ for
   $|t| \ge 1$.
4. Non-stationary tail decay $|J(t)| \le 10 y^\sigma / |t|$ for $|t| \ge \max(1, 4\pi y |\gamma|)$,
   giving the integrated $L^1$ bound over $t \in [-T, T]$ of order
   $O(\log(2y)\,\log(2T)\,y^\sigma (1 + y|\gamma|)^{1/2})$.

## Main declarations

- `Papers.«arxiv-2204.04613».oscIntegrand`, `Papers.«arxiv-2204.04613».oscIntegrand_def`:
  the oscillatory integrand $u^{\sigma - 1 + it}\,e(\gamma u)$.
- `Papers.«arxiv-2204.04613».continuousOn_oscIntegrand`,
  `Papers.«arxiv-2204.04613».continuous_integral_oscIntegrand`:
  continuity in $u > 0$ and parametric continuity of $t \mapsto \int_1^y \mathrm{oscIntegrand}$.
- `Papers.«arxiv-2204.04613».norm_integral_oscIntegrand_le_trivial`:
  trivial bound $|J(t)| \le 2 y^\sigma$ for $\sigma \ge 1/2$ and $y \ge 1$.
- `Papers.«arxiv-2204.04613».norm_integral_oscIntegrand_le_of_phase_deriv_ge`:
  first-derivative integration-by-parts bound on $[u_1, u_2]$.
- `Papers.«arxiv-2204.04613».norm_integral_oscIntegrand_le_of_one_le_abs_t`:
  dyadic stationary-phase bound for $|t| \ge 1$.
- `Papers.«arxiv-2204.04613».norm_integral_oscIntegrand_l1_le`:
  integrated $L^1$ bound over $t \in [-T, T]$.

## Source correspondence

- `main.tex` (`arXiv:2204.04613v2`, Section 2, Lemma 2.2), oscillatory kernel estimates
  underlying R. C. Baker and G. Harman, *Exponential sums formed with the Möbius function*,
  J. London Math. Soc. (2) 43 (1991), 193–198.
-/

public section

namespace Papers.arxiv_2204_04613

open Complex Real Filter Set Finset MeasureTheory

/-- The oscillatory Mellin-exponential integrand
$u^{\sigma - 1 + it}\,e(\gamma u)$ appearing after integration by parts on a shifted Perron
contour. -/
noncomputable def oscIntegrand (σ t γ u : ℝ) : ℂ :=
  (u : ℂ) ^ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u)

/-- Definitional equality for `oscIntegrand`. -/
theorem oscIntegrand_def (σ t γ u : ℝ) :
    oscIntegrand σ t γ u =
      (u : ℂ) ^ (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I) * CircleMethod.stdExp (γ * u) := by
  rfl

private lemma oscIntegrand_eq_rpow_mul_exp {σ t γ u : ℝ} (hu : 0 < u) :
    oscIntegrand σ t γ u =
      ((u ^ (σ - 1) : ℝ) : ℂ) *
        Complex.exp (I * ((t * Real.log u + 2 * Real.pi * γ * u : ℝ) : ℂ)) := by
  rw [oscIntegrand_def, CircleMethod.stdExp_def,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, Real.rpow_def_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_oscIntegrand {σ t γ u : ℝ} (hu : 0 < u) :
    ‖oscIntegrand σ t γ u‖ = u ^ (σ - 1) := by
  rw [oscIntegrand_eq_rpow_mul_exp hu, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]

/-- Continuity of `oscIntegrand σ t γ` on any subset of $(0, \infty)$. -/
theorem continuousOn_oscIntegrand (σ t γ : ℝ) {s : Set ℝ} (hs : ∀ u ∈ s, 0 < u) :
    ContinuousOn (oscIntegrand σ t γ) s := by
  refine ContinuousOn.congr ?_ fun u hu ↦ oscIntegrand_eq_rpow_mul_exp (hs u hu)
  refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul ?_
  · exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (hs u hu).ne'
  · refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (continuousOn_const.mul (Real.continuousOn_log.mono fun u hu ↦ (hs u hu).ne')).add
      (continuousOn_const.mul continuousOn_id)

/-- Parametric continuity of $t \mapsto \int_1^y \mathrm{oscIntegrand}\,\sigma\,t\,\gamma\,u\,du$
for $y \ge 1$. -/
theorem continuous_integral_oscIntegrand (σ γ : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    Continuous fun t : ℝ ↦ ∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u := by
  set F : ℝ → ℝ → ℂ := fun t u ↦ oscIntegrand σ t γ (max (1 / 2) u)
  have hpos : ∀ u : ℝ, 0 < max (1 / 2 : ℝ) u := fun u ↦
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hF_eq : F.uncurry = fun p : ℝ × ℝ ↦
      (((max (1 / 2 : ℝ) p.2) ^ (σ - 1) : ℝ) : ℂ) *
        Complex.exp (I * ((p.1 * Real.log (max (1 / 2 : ℝ) p.2) +
          2 * Real.pi * γ * max (1 / 2 : ℝ) p.2 : ℝ) : ℂ)) :=
    funext fun p ↦ oscIntegrand_eq_rpow_mul_exp (hpos p.2)
  have hF_cont : Continuous F.uncurry := by
    rw [hF_eq]
    have hmax : Continuous fun p : ℝ × ℝ ↦ max (1 / 2 : ℝ) p.2 :=
      continuous_const.max continuous_snd
    refine (Complex.continuous_ofReal.comp
      (hmax.rpow_const fun p ↦ Or.inl (hpos p.2).ne')).mul ?_
    refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    exact (continuous_fst.mul (hmax.log fun p ↦ (hpos p.2).ne')).add
      (continuous_const.mul hmax)
  have hparam : Continuous fun t : ℝ ↦ ∫ u in (1 : ℝ)..y, F t u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 1 y
  refine hparam.congr fun t ↦ intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hy] at hu
  dsimp only [F]
  rw [max_eq_right (by linarith [hu.1])]

/-- Trivial $L^1$ bound $\left|\int_1^y \mathrm{oscIntegrand}\,\sigma\,t\,\gamma\,u\,du\right| \le
2 y^\sigma$ for $\sigma \ge 1/2$ and $y \ge 1$. -/
theorem norm_integral_oscIntegrand_le_trivial {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t γ : ℝ)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖ ≤ 2 * y ^ σ := by
  have hσ_pos : 0 < σ := by linarith
  have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (σ - 1)) volume 1 y :=
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by
      rw [Set.uIcc_of_le hy] at hu; dsimp; linarith [hu.1])).intervalIntegrable
  calc
    ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖
      ≤ ∫ u in (1 : ℝ)..y, u ^ (σ - 1) :=
        intervalIntegral.norm_integral_le_of_norm_le hy
          (Filter.Eventually.of_forall fun u hu ↦ (norm_oscIntegrand (by linarith [hu.1])).le)
          hrpow_int
    _ = (y ^ σ - 1 ^ σ) / σ := by
        simpa [sub_add_cancel] using integral_rpow (a := 1) (b := y) (r := σ - 1)
          (Or.inl (by linarith))
    _ ≤ y ^ σ / (1 / 2) := by
        rw [Real.one_rpow]
        have hyσ : 0 ≤ y ^ σ := Real.rpow_nonneg (by linarith) σ
        exact (div_le_div_of_nonneg_right (by linarith : y ^ σ - 1 ≤ y ^ σ) hσ_pos.le).trans
          (div_le_div_of_nonneg_left hyσ (by norm_num) hσ)
    _ = 2 * y ^ σ := by ring

/-- First-derivative integration-by-parts bound on $[u_1, u_2]$ ($1 \le u_1 \le u_2$): if
$M_0 \le |t + 2\pi\gamma u|$ throughout $[u_1, u_2]$ with $M_0 > 0$ and $\sigma > 0$, then
$\left|\int_{u_1}^{u_2} \mathrm{oscIntegrand}\,\sigma\,t\,\gamma\,u\,du\right| \le
5 u_2^\sigma / M_0$. -/
theorem norm_integral_oscIntegrand_le_of_phase_deriv_ge {σ t γ u₁ u₂ M₀ : ℝ}
    (hσ : 0 < σ) (hu₁ : 1 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hM₀ : 0 < M₀)
    (hphase : ∀ u ∈ Set.Icc u₁ u₂, M₀ ≤ |t + 2 * Real.pi * γ * u|) :
    ‖∫ u in u₁..u₂, oscIntegrand σ t γ u‖ ≤ 5 * u₂ ^ σ / M₀ := by
  set φ : ℝ → ℝ := fun u ↦ t * Real.log u + 2 * Real.pi * γ * u
  set d : ℝ → ℝ := fun u ↦ t + 2 * Real.pi * γ * u
  set f₁ : ℝ → ℝ := fun u ↦ u ^ σ
  set f₁' : ℝ → ℝ := fun u ↦ σ * u ^ (σ - 1)
  set f₂ : ℝ → ℝ := fun u ↦ (d u)⁻¹
  set f₂' : ℝ → ℝ := fun u ↦ -(2 * Real.pi * γ) / (d u) ^ 2
  set g : ℝ → ℝ := fun u ↦ f₁ u * f₂ u
  set g' : ℝ → ℝ := fun u ↦ f₁' u * f₂ u + f₁ u * f₂' u
  set v : ℝ → ℂ := fun u ↦ -I * Complex.exp (I * (φ u : ℂ))
  set v' : ℝ → ℂ := fun u ↦ ((d u / u : ℝ) : ℂ) * Complex.exp (I * (φ u : ℂ))
  have hu_pos : ∀ u ∈ Set.uIcc u₁ u₂, 0 < u := fun u hu ↦ by
    rw [Set.uIcc_of_le hu₁₂] at hu; linarith [hu.1]
  have hd_ge : ∀ u ∈ Set.uIcc u₁ u₂, M₀ ≤ |d u| := fun u hu ↦ by
    rw [Set.uIcc_of_le hu₁₂] at hu; exact hphase u hu
  have hd_ne : ∀ u ∈ Set.uIcc u₁ u₂, d u ≠ 0 := fun u hu h0 ↦ by
    have := hd_ge u hu; rw [h0, abs_zero] at this; linarith
  have hf₁_deriv : ∀ u ∈ Set.uIcc u₁ u₂, HasDerivAt f₁ (f₁' u) u := fun u hu ↦
    Real.hasDerivAt_rpow_const (Or.inl (hu_pos u hu).ne')
  have hf₂_deriv : ∀ u ∈ Set.uIcc u₁ u₂, HasDerivAt f₂ (f₂' u) u := fun u hu ↦ by
    have hd_lin : HasDerivAt d (2 * Real.pi * γ) u := by
      simpa [d] using ((hasDerivAt_id u).const_mul (2 * Real.pi * γ)).const_add t
    exact hd_lin.inv (hd_ne u hu)
  have hg_deriv : ∀ u ∈ Set.uIcc u₁ u₂, HasDerivAt (fun x ↦ (g x : ℂ)) (g' u : ℂ) u :=
    fun u hu ↦ ((hf₁_deriv u hu).mul (hf₂_deriv u hu)).ofReal_comp
  have hv_deriv : ∀ u ∈ Set.uIcc u₁ u₂, HasDerivAt v (v' u) u := fun u hu ↦ by
    have hup : 0 < u := hu_pos u hu
    have hφ : HasDerivAt φ (d u / u) u := by
      have h1 : HasDerivAt (fun x ↦ t * Real.log x) (t * u⁻¹) u :=
        (Real.hasDerivAt_log hup.ne').const_mul t
      have h2 : HasDerivAt (fun x ↦ 2 * Real.pi * γ * x) (2 * Real.pi * γ * 1) u :=
        (hasDerivAt_id u).const_mul (2 * Real.pi * γ)
      convert h1.add h2 using 1
      dsimp only [d]; field_simp [hup.ne']
    have hφC : HasDerivAt (fun x ↦ (φ x : ℂ)) ((d u / u : ℝ) : ℂ) u := hφ.ofReal_comp
    have hexp : HasDerivAt (fun x ↦ Complex.exp (I * (φ x : ℂ)))
        (Complex.exp (I * (φ u : ℂ)) * (I * ((d u / u : ℝ) : ℂ))) u :=
      (hφC.const_mul I).cexp
    convert hexp.const_mul (-I) using 1
    dsimp only [v']
    calc
      ((d u / u : ℝ) : ℂ) * Complex.exp (I * (φ u : ℂ))
        = (-I * I) * (((d u / u : ℝ) : ℂ) * Complex.exp (I * (φ u : ℂ))) := by simp
      _ = -I * (Complex.exp (I * (φ u : ℂ)) * (I * ((d u / u : ℝ) : ℂ))) := by ring
  have hg'_cont : ContinuousOn (fun x ↦ (g' x : ℂ)) (Set.uIcc u₁ u₂) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ((continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦
      Or.inl (by dsimp; exact (hu_pos u hu).ne'))).mul
      (ContinuousOn.inv₀ (by fun_prop) hd_ne)).add ?_
    exact (continuousOn_id.rpow_const fun u hu ↦
      Or.inl (by dsimp; exact (hu_pos u hu).ne')).mul
      (continuousOn_const.div ((by fun_prop : Continuous d).continuousOn.pow 2)
        fun u hu ↦ pow_ne_zero 2 (hd_ne u hu))
  have hv'_cont : ContinuousOn v' (Set.uIcc u₁ u₂) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      ((by fun_prop : Continuous d).continuousOn.div continuousOn_id
        fun u hu ↦ (hu_pos u hu).ne')).mul ?_
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (continuousOn_const.mul (Real.continuousOn_log.mono fun u hu ↦ (hu_pos u hu).ne')).add
      (continuousOn_const.mul continuousOn_id)
  have heq_int : ∫ u in u₁..u₂, oscIntegrand σ t γ u = ∫ u in u₁..u₂, (g u : ℂ) * v' u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hup : 0 < u := hu_pos u hu
    have hdn : d u ≠ 0 := hd_ne u hu
    rw [oscIntegrand_eq_rpow_mul_exp hup]
    dsimp only [g, f₁, f₂, v', φ]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_inj, Real.rpow_sub_one hup.ne' σ]
    field_simp [hup.ne', hdn]
  rw [heq_int, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv_deriv
    hg'_cont.intervalIntegrable hv'_cont.intervalIntegrable]
  have hv_norm : ∀ u : ℝ, ‖v u‖ = 1 := fun u ↦ by
    dsimp only [v]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have hf₂_le : ∀ u ∈ Set.uIcc u₁ u₂, |f₂ u| ≤ M₀⁻¹ := fun u hu ↦ by
    dsimp only [f₂]; rw [abs_inv]; exact inv_anti₀ hM₀ (hd_ge u hu)
  have hu₂_pos : 0 < u₂ := by linarith
  have hbnd : ‖(g u₂ : ℂ) * v u₂ - (g u₁ : ℂ) * v u₁‖ ≤ 2 * u₂ ^ σ / M₀ := by
    have h2 : u₂ ∈ Set.uIcc u₁ u₂ := by rw [Set.uIcc_of_le hu₁₂]; exact ⟨hu₁₂, le_rfl⟩
    have h1 : u₁ ∈ Set.uIcc u₁ u₂ := by rw [Set.uIcc_of_le hu₁₂]; exact ⟨le_rfl, hu₁₂⟩
    calc
      ‖(g u₂ : ℂ) * v u₂ - (g u₁ : ℂ) * v u₁‖
        ≤ ‖(g u₂ : ℂ) * v u₂‖ + ‖(g u₁ : ℂ) * v u₁‖ := norm_sub_le _ _
      _ = |g u₂| + |g u₁| := by
          simp only [norm_mul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ u₂ ^ σ * M₀⁻¹ + u₂ ^ σ * M₀⁻¹ := by
          dsimp only [g, f₁]
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu₂_pos σ),
            abs_of_pos (Real.rpow_pos_of_pos (by linarith) σ)]
          refine add_le_add (mul_le_mul_of_nonneg_left (hf₂_le u₂ h2) (by positivity)) ?_
          exact mul_le_mul (Real.rpow_le_rpow (by linarith) hu₁₂ hσ.le) (hf₂_le u₁ h1)
            (abs_nonneg _) (by positivity)
      _ = 2 * u₂ ^ σ / M₀ := by ring
  set sgn : ℝ := if 0 ≤ -(2 * Real.pi * γ) then 1 else -1
  set maj : ℝ → ℝ := fun u ↦ M₀⁻¹ * f₁' u + u₂ ^ σ * (sgn * f₂' u)
  have hmaj_deriv : ∀ u ∈ Set.uIcc u₁ u₂,
      HasDerivAt (fun x ↦ M₀⁻¹ * f₁ x + u₂ ^ σ * (sgn * f₂ x)) (maj u) u := fun u hu ↦
    ((hf₁_deriv u hu).const_mul M₀⁻¹).add (((hf₂_deriv u hu).const_mul sgn).const_mul (u₂ ^ σ))
  have hmaj_cont : ContinuousOn maj (Set.uIcc u₁ u₂) := by
    refine (continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by dsimp; exact (hu_pos u hu).ne')))).add ?_
    exact continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_const.div ((by fun_prop : Continuous d).continuousOn.pow 2)
        fun u hu ↦ pow_ne_zero 2 (hd_ne u hu)))
  have hrem : ‖∫ u in u₁..u₂, (g' u : ℂ) * v u‖ ≤ 3 * u₂ ^ σ / M₀ := by
    have hpt : ∀ u ∈ Set.Ioc u₁ u₂, ‖(g' u : ℂ) * v u‖ ≤ maj u := fun u hu ↦ by
      have hu_mem : u ∈ Set.uIcc u₁ u₂ := by
        rw [Set.uIcc_of_le hu₁₂]; exact ⟨hu.1.le, hu.2⟩
      have hup : 0 < u := hu_pos u hu_mem
      rw [norm_mul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hf₁'_nn : 0 ≤ f₁' u := by dsimp only [f₁']; positivity
      have hf₁_pos : 0 < f₁ u := Real.rpow_pos_of_pos hup σ
      have hf₁_le : f₁ u ≤ u₂ ^ σ := Real.rpow_le_rpow hup.le hu.2 hσ.le
      have hf₂'_abs : |f₂' u| = sgn * f₂' u := by
        dsimp only [f₂', sgn]
        split_ifs with hsign
        · rw [one_mul, abs_of_nonneg (div_nonneg hsign (sq_nonneg _))]
        · push Not at hsign
          rw [neg_one_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hsign.le (sq_nonneg _))]
      calc
        |g' u| ≤ |f₁' u * f₂ u| + |f₁ u * f₂' u| := abs_add_le _ _
        _ = f₁' u * |f₂ u| + f₁ u * |f₂' u| := by
            rw [abs_mul (f₁' u), abs_mul (f₁ u), abs_of_nonneg hf₁'_nn, abs_of_pos hf₁_pos]
        _ ≤ M₀⁻¹ * f₁' u + u₂ ^ σ * (sgn * f₂' u) := by
            rw [mul_comm (M₀⁻¹), hf₂'_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left (hf₂_le u hu_mem) hf₁'_nn)
              (mul_le_mul_of_nonneg_right hf₁_le (hf₂'_abs ▸ abs_nonneg _))
    calc
      ‖∫ u in u₁..u₂, (g' u : ℂ) * v u‖
        ≤ ∫ u in u₁..u₂, maj u :=
          intervalIntegral.norm_integral_le_of_norm_le hu₁₂ (Filter.Eventually.of_forall hpt)
            hmaj_cont.intervalIntegrable
      _ = (M₀⁻¹ * f₁ u₂ + u₂ ^ σ * (sgn * f₂ u₂)) -
            (M₀⁻¹ * f₁ u₁ + u₂ ^ σ * (sgn * f₂ u₁)) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hmaj_deriv hmaj_cont.intervalIntegrable
      _ = M₀⁻¹ * (u₂ ^ σ - u₁ ^ σ) + u₂ ^ σ * (sgn * (f₂ u₂ - f₂ u₁)) := by
          dsimp only [f₁]; ring
      _ ≤ M₀⁻¹ * u₂ ^ σ + u₂ ^ σ * (2 * M₀⁻¹) := by
          have hu₁σ_nn : 0 ≤ u₁ ^ σ := Real.rpow_nonneg (by linarith) σ
          have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          have h2 : u₂ ∈ Set.uIcc u₁ u₂ := by rw [Set.uIcc_of_le hu₁₂]; exact ⟨hu₁₂, le_rfl⟩
          have h1 : u₁ ∈ Set.uIcc u₁ u₂ := by rw [Set.uIcc_of_le hu₁₂]; exact ⟨le_rfl, hu₁₂⟩
          have hf₂_diff : sgn * (f₂ u₂ - f₂ u₁) ≤ 2 * M₀⁻¹ := by
            calc
              sgn * (f₂ u₂ - f₂ u₁) ≤ |sgn * (f₂ u₂ - f₂ u₁)| := le_abs_self _
              _ = |f₂ u₂ - f₂ u₁| := by rw [abs_mul, hsgn_abs, one_mul]
              _ ≤ |f₂ u₂| + |f₂ u₁| := abs_sub _ _
              _ ≤ M₀⁻¹ + M₀⁻¹ := add_le_add (hf₂_le u₂ h2) (hf₂_le u₁ h1)
              _ = 2 * M₀⁻¹ := by ring
          exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (mul_le_mul_of_nonneg_left hf₂_diff (by positivity))
      _ = 3 * u₂ ^ σ / M₀ := by ring
  calc
    ‖(g u₂ : ℂ) * v u₂ - (g u₁ : ℂ) * v u₁ - ∫ u in u₁..u₂, (g' u : ℂ) * v u‖
      ≤ ‖(g u₂ : ℂ) * v u₂ - (g u₁ : ℂ) * v u₁‖ + ‖∫ u in u₁..u₂, (g' u : ℂ) * v u‖ :=
        norm_sub_le _ _
    _ ≤ 2 * u₂ ^ σ / M₀ + 3 * u₂ ^ σ / M₀ := add_le_add hbnd hrem
    _ = 5 * u₂ ^ σ / M₀ := by ring

private lemma norm_integral_oscIntegrand_le_of_large_t {σ t γ y : ℝ}
    (hσ : 0 < σ) (hy : 1 ≤ y) (ht : max 1 (4 * Real.pi * y * |γ|) ≤ |t|) :
    ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖ ≤ 10 * y ^ σ / |t| := by
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have ht_pos : 0 < |t| := by linarith
  have ht_γ : 4 * Real.pi * y * |γ| ≤ |t| := (le_max_right _ _).trans ht
  have hphase : ∀ u ∈ Set.Icc (1 : ℝ) y, |t| / 2 ≤ |t + 2 * Real.pi * γ * u| := fun u hu ↦ by
    have hu_pos : 0 ≤ u := by linarith [hu.1]
    have h1 : |2 * Real.pi * γ * u| ≤ |t| / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg hu_pos]
      have hmul : 2 * Real.pi * |γ| * u ≤ 2 * Real.pi * |γ| * y :=
        mul_le_mul_of_nonneg_left hu.2 (by positivity)
      linarith
    have htri := abs_sub_abs_le_abs_sub t (-(2 * Real.pi * γ * u))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  calc
    ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖
      ≤ 5 * y ^ σ / (|t| / 2) :=
        norm_integral_oscIntegrand_le_of_phase_deriv_ge hσ le_rfl hy (half_pos ht_pos) hphase
    _ = 10 * y ^ σ / |t| := by ring

private lemma norm_integral_oscIntegrand_dyadic_le {σ t γ U V : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hU : 1 ≤ U) (hUV : U ≤ V) (hV : V ≤ 2 * U) (ht : 1 ≤ |t|) :
    ‖∫ u in U..V, oscIntegrand σ t γ u‖ ≤ 82 * U ^ σ / Real.sqrt |t| := by
  have hsqrt_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt |t| ≤ |t| := by
    have h := Real.sqrt_le_sqrt (show |t| ≤ |t| ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (abs_nonneg t)] at h
  have hVσ : V ^ σ ≤ 2 * U ^ σ := by
    calc
      V ^ σ ≤ (2 * U) ^ σ := Real.rpow_le_rpow (by linarith) hV hσ0.le
      _ = (2 : ℝ) ^ σ * U ^ σ := Real.mul_rpow zero_le_two (by linarith)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * U ^ σ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hσ1.le)
            (Real.rpow_nonneg (by linarith) σ)
      _ = 2 * U ^ σ := by rw [Real.rpow_one]
  by_cases hnonstat : 8 * Real.pi * |γ| * U < |t|
  · have hphase : ∀ u ∈ Set.Icc U V, Real.sqrt |t| / 2 ≤ |t + 2 * Real.pi * γ * u| :=
      fun u hu ↦ by
      have hu_nn : 0 ≤ u := by linarith [hu.1]
      have h1 : |2 * Real.pi * γ * u| ≤ |t| / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg hu_nn]
        have hu2 : u ≤ 2 * U := hu.2.trans hV
        have hmul : 2 * Real.pi * |γ| * u ≤ 2 * Real.pi * |γ| * (2 * U) :=
          mul_le_mul_of_nonneg_left hu2 (by positivity)
        linarith
      have htri := abs_sub_abs_le_abs_sub t (-(2 * Real.pi * γ * u))
      rw [sub_neg_eq_add, abs_neg] at htri
      linarith
    calc
      ‖∫ u in U..V, oscIntegrand σ t γ u‖
        ≤ 5 * V ^ σ / (Real.sqrt |t| / 2) :=
          norm_integral_oscIntegrand_le_of_phase_deriv_ge hσ0 hU hUV (half_pos hsqrt_pos) hphase
      _ = 10 * V ^ σ / Real.sqrt |t| := by ring
      _ ≤ 10 * (2 * U ^ σ) / Real.sqrt |t| := by gcongr
      _ ≤ 82 * U ^ σ / Real.sqrt |t| := by
          have : 0 ≤ U ^ σ / Real.sqrt |t| := by positivity
          linarith [show 10 * (2 * U ^ σ) / Real.sqrt |t| = 20 * (U ^ σ / Real.sqrt |t|) by ring,
            show 82 * U ^ σ / Real.sqrt |t| = 82 * (U ^ σ / Real.sqrt |t|) by ring]
  · push Not at hnonstat
    have hγ_pos : 0 < |γ| := by
      by_contra! hle
      have h0 : |γ| = 0 := le_antisymm hle (abs_nonneg γ)
      rw [h0, mul_zero, zero_mul] at hnonstat
      linarith
    have hγ_ne : γ ≠ 0 := abs_pos.mp hγ_pos
    have h2πγ_ne : 2 * Real.pi * γ ≠ 0 := mul_ne_zero (by positivity) hγ_ne
    have h2πγ_ge : |t| / (4 * U) ≤ 2 * Real.pi * |γ| := by
      rw [div_le_iff₀ (by linarith)]; linarith
    set u0 : ℝ := -t / (2 * Real.pi * γ)
    set δ : ℝ := U / Real.sqrt |t|
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    set a₁ : ℝ := min V (max U (u0 - δ))
    set a₂ : ℝ := min V (max U (u0 + δ))
    have hUa₁ : U ≤ a₁ := le_min hUV (le_max_left _ _)
    have ha₁₂ : a₁ ≤ a₂ := min_le_min_left V (max_le_max_left U (by linarith))
    have ha₂V : a₂ ≤ V := min_le_left _ _
    have hint : ∀ p q : ℝ, U ≤ p → p ≤ q → IntervalIntegrable (oscIntegrand σ t γ) volume p q :=
      fun p q hp hpq ↦ (continuousOn_oscIntegrand σ t γ fun u hu ↦ by
        rw [Set.uIcc_of_le hpq] at hu; linarith [hu.1]).intervalIntegrable
    have hsplit : ∫ u in U..V, oscIntegrand σ t γ u =
        (∫ u in U..a₁, oscIntegrand σ t γ u) +
          (∫ u in a₁..a₂, oscIntegrand σ t γ u) +
          (∫ u in a₂..V, oscIntegrand σ t γ u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint U a₂ le_rfl (hUa₁.trans ha₁₂))
          (hint a₂ V (hUa₁.trans ha₁₂) ha₂V),
        ← intervalIntegral.integral_add_adjacent_intervals (hint U a₁ le_rfl hUa₁)
          (hint a₁ a₂ hUa₁ ha₁₂)]
    have hphase_of_dist : ∀ u : ℝ, δ ≤ |u - u0| →
        Real.sqrt |t| / 4 ≤ |t + 2 * Real.pi * γ * u| := fun u hdist ↦ by
      have hfac : t + 2 * Real.pi * γ * u = 2 * Real.pi * γ * (u - u0) := by
        dsimp only [u0]; field_simp [h2πγ_ne]; ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc
        Real.sqrt |t| / 4
          = (Real.sqrt |t| * Real.sqrt |t|) / (4 * U) * (U / Real.sqrt |t|) := by
            field_simp [(by linarith : U ≠ 0), hsqrt_pos.ne']
        _ = (|t| / (4 * U)) * δ := by rw [Real.mul_self_sqrt (abs_nonneg t)]
        _ ≤ (2 * Real.pi * |γ|) * |u - u0| :=
            mul_le_mul h2πγ_ge hdist hδ_pos.le (by positivity)
    have hleft : ‖∫ u in U..a₁, oscIntegrand σ t γ u‖ ≤ 40 * U ^ σ / Real.sqrt |t| := by
      rcases eq_or_lt_of_le hUa₁ with hEq | hlt
      · rw [← hEq, intervalIntegral.integral_same, norm_zero]; positivity
      · have ha₁_le_u0 : a₁ ≤ u0 - δ := by
          have hmax_gt : U < max U (u0 - δ) := lt_of_lt_of_le hlt (min_le_right _ _)
          have hu0_gt : U < u0 - δ := by
            by_contra! hle; rw [max_eq_left hle] at hmax_gt; exact lt_irrefl _ hmax_gt
          exact (min_le_right _ _).trans_eq (max_eq_right hu0_gt.le)
        have hph : ∀ u ∈ Set.Icc U a₁, Real.sqrt |t| / 4 ≤ |t + 2 * Real.pi * γ * u| :=
          fun u hu ↦ hphase_of_dist u (by
            rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
        have ha₁σ : a₁ ^ σ ≤ 2 * U ^ σ :=
          (Real.rpow_le_rpow (by linarith) (ha₁₂.trans ha₂V) hσ0.le).trans hVσ
        calc
          ‖∫ u in U..a₁, oscIntegrand σ t γ u‖
            ≤ 5 * a₁ ^ σ / (Real.sqrt |t| / 4) :=
              norm_integral_oscIntegrand_le_of_phase_deriv_ge hσ0 hU hlt.le (by positivity) hph
          _ = 20 * a₁ ^ σ / Real.sqrt |t| := by ring
          _ ≤ 20 * (2 * U ^ σ) / Real.sqrt |t| := by gcongr
          _ = 40 * U ^ σ / Real.sqrt |t| := by ring
    have hmid : ‖∫ u in a₁..a₂, oscIntegrand σ t γ u‖ ≤ 2 * U ^ σ / Real.sqrt |t| := by
      have hlen : a₂ - a₁ ≤ 2 * δ := by
        dsimp only [a₁, a₂]
        by_cases h1 : V ≤ u0 - δ
        · rw [max_eq_right (hUV.trans h1), min_eq_left h1,
            max_eq_right (by linarith : U ≤ u0 + δ), min_eq_left (by linarith), sub_self]
          positivity
        · push Not at h1
          rw [min_eq_right (max_le hUV h1.le)]
          by_cases h2 : u0 + δ ≤ U
          · rw [max_eq_left h2, min_eq_right hUV]
            linarith [le_max_left U (u0 - δ)]
          · push Not at h2
            rw [max_eq_right h2.le]
            linarith [min_le_right V (u0 + δ), le_max_right U (u0 - δ)]
      have hpt : ∀ u ∈ Set.uIoc a₁ a₂, ‖oscIntegrand σ t γ u‖ ≤ U ^ (σ - 1) := fun u hu ↦ by
        rw [Set.uIoc_of_le ha₁₂] at hu
        have huU : U ≤ u := hUa₁.trans hu.1.le
        rw [norm_oscIntegrand (by linarith)]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) huU (by linarith)
      calc
        ‖∫ u in a₁..a₂, oscIntegrand σ t γ u‖
          ≤ U ^ (σ - 1) * |a₂ - a₁| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ ≤ U ^ (σ - 1) * (2 * δ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr ha₁₂)]
            exact mul_le_mul_of_nonneg_left hlen (Real.rpow_nonneg (by linarith) _)
        _ = 2 * U ^ σ / Real.sqrt |t| := by
            dsimp only [δ]
            rw [Real.rpow_sub_one (by linarith : U ≠ 0) σ]
            field_simp [(by linarith : U ≠ 0), hsqrt_pos.ne']
    have hright : ‖∫ u in a₂..V, oscIntegrand σ t γ u‖ ≤ 40 * U ^ σ / Real.sqrt |t| := by
      rcases eq_or_lt_of_le ha₂V with hEq | hlt
      · rw [hEq, intervalIntegral.integral_same, norm_zero]; positivity
      · have hu0_le_a₂ : u0 + δ ≤ a₂ := by
          have hmax_lt : max U (u0 + δ) < V := by
            by_contra! hge
            have hlt' : min V (max U (u0 + δ)) < V := hlt
            rw [min_eq_left hge] at hlt'; exact lt_irrefl _ hlt'
          exact (le_max_right U (u0 + δ)).trans_eq (min_eq_right hmax_lt.le).symm
        have hph : ∀ u ∈ Set.Icc a₂ V, Real.sqrt |t| / 4 ≤ |t + 2 * Real.pi * γ * u| :=
          fun u hu ↦ hphase_of_dist u (by
            rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])
        calc
          ‖∫ u in a₂..V, oscIntegrand σ t γ u‖
            ≤ 5 * V ^ σ / (Real.sqrt |t| / 4) :=
              norm_integral_oscIntegrand_le_of_phase_deriv_ge hσ0
                (hU.trans (hUa₁.trans ha₁₂)) hlt.le (by positivity) hph
          _ = 20 * V ^ σ / Real.sqrt |t| := by ring
          _ ≤ 20 * (2 * U ^ σ) / Real.sqrt |t| := by gcongr
          _ = 40 * U ^ σ / Real.sqrt |t| := by ring
    rw [hsplit]
    calc
      ‖(∫ u in U..a₁, oscIntegrand σ t γ u) + (∫ u in a₁..a₂, oscIntegrand σ t γ u) +
          (∫ u in a₂..V, oscIntegrand σ t γ u)‖
        ≤ ‖∫ u in U..a₁, oscIntegrand σ t γ u‖ + ‖∫ u in a₁..a₂, oscIntegrand σ t γ u‖ +
            ‖∫ u in a₂..V, oscIntegrand σ t γ u‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 40 * U ^ σ / Real.sqrt |t| + 2 * U ^ σ / Real.sqrt |t| +
            40 * U ^ σ / Real.sqrt |t| :=
          add_le_add (add_le_add hleft hmid) hright
      _ = 82 * U ^ σ / Real.sqrt |t| := by ring

private lemma norm_integral_oscIntegrand_le_pow_two_aux {σ t γ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ht : 1 ≤ |t|) :
    ∀ (K : ℕ) {y : ℝ}, 1 ≤ y → y ≤ (2 : ℝ) ^ K →
      ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖ ≤ 82 * (K : ℝ) * y ^ σ / Real.sqrt |t| := by
  intro K
  induction K with
  | zero =>
    intro y hy1 hy0
    have hy_eq : y = 1 := le_antisymm (by simpa using hy0) hy1
    subst hy_eq; simp
  | succ k ih =>
    intro y hy1 hyk
    have hsqrt_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr (by linarith)
    by_cases hle : y ≤ (2 : ℝ) ^ k
    · calc
        ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖
          ≤ 82 * (k : ℝ) * y ^ σ / Real.sqrt |t| := ih hy1 hle
        _ ≤ 82 * ((k + 1 : ℕ) : ℝ) * y ^ σ / Real.sqrt |t| := by
            have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
            gcongr
    · push Not at hle
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      have hint1 : IntervalIntegrable (oscIntegrand σ t γ) volume 1 ((2 : ℝ) ^ k) :=
        (continuousOn_oscIntegrand σ t γ fun u hu ↦ by
          rw [Set.uIcc_of_le h2k_ge1] at hu; linarith [hu.1]).intervalIntegrable
      have hint2 : IntervalIntegrable (oscIntegrand σ t γ) volume ((2 : ℝ) ^ k) y :=
        (continuousOn_oscIntegrand σ t γ fun u hu ↦ by
          rw [Set.uIcc_of_le hle.le] at hu; linarith [hu.1]).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 := ih h2k_ge1 le_rfl
      have h2 := norm_integral_oscIntegrand_dyadic_le (γ := γ) hσ0 hσ1 h2k_ge1 hle.le
        (by simpa [pow_succ'] using hyk) ht
      have hpow_le : ((2 : ℝ) ^ k) ^ σ ≤ y ^ σ :=
        Real.rpow_le_rpow (by positivity) hle.le hσ0.le
      calc
        ‖(∫ u in (1 : ℝ)..((2 : ℝ) ^ k), oscIntegrand σ t γ u) +
            (∫ u in ((2 : ℝ) ^ k)..y, oscIntegrand σ t γ u)‖
          ≤ ‖∫ u in (1 : ℝ)..((2 : ℝ) ^ k), oscIntegrand σ t γ u‖ +
              ‖∫ u in ((2 : ℝ) ^ k)..y, oscIntegrand σ t γ u‖ := norm_add_le _ _
        _ ≤ 82 * (k : ℝ) * ((2 : ℝ) ^ k) ^ σ / Real.sqrt |t| +
              82 * ((2 : ℝ) ^ k) ^ σ / Real.sqrt |t| := add_le_add h1 h2
        _ ≤ 82 * (k : ℝ) * y ^ σ / Real.sqrt |t| + 82 * y ^ σ / Real.sqrt |t| := by gcongr
        _ = 82 * ((k + 1 : ℕ) : ℝ) * y ^ σ / Real.sqrt |t| := by push_cast; ring

/-- Stationary-phase bound on $[1, y]$ ($y \ge 1$, $0 < \sigma < 1$, $|t| \ge 1$):
$\left|\int_1^y \mathrm{oscIntegrand}\,\sigma\,t\,\gamma\,u\,du\right| \le
(82 / \log 2)\,\log(2y)\,y^\sigma / \sqrt{|t|}$. -/
theorem norm_integral_oscIntegrand_le_of_one_le_abs_t {σ t γ y : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hy : 1 ≤ y) (ht : 1 ≤ |t|) :
    ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖ ≤
      (82 / Real.log 2) * Real.log (2 * y) * y ^ σ / Real.sqrt |t| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy_pos : 0 < y := by linarith
  set K : ℕ := ⌊Real.log y / Real.log 2⌋₊ + 1
  have hy_le : y ≤ (2 : ℝ) ^ K := by
    have hlt : Real.log y / Real.log 2 < (K : ℝ) := by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log y < Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog2).mp hlt
    exact (Real.log_lt_log_iff hy_pos (by positivity)).mp hlog_lt |>.le
  have hK_le : (K : ℝ) ≤ Real.log (2 * y) / Real.log 2 := by
    dsimp only [K]; push_cast
    have hfl : (⌊Real.log y / Real.log 2⌋₊ : ℝ) ≤ Real.log y / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hy) hlog2.le)
    rw [Real.log_mul two_ne_zero hy_pos.ne', add_div, div_self hlog2.ne']
    linarith
  calc
    ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖
      ≤ 82 * (K : ℝ) * y ^ σ / Real.sqrt |t| :=
        norm_integral_oscIntegrand_le_pow_two_aux hσ0 hσ1 ht K hy hy_le
    _ ≤ 82 * (Real.log (2 * y) / Real.log 2) * y ^ σ / Real.sqrt |t| := by gcongr
    _ = (82 / Real.log 2) * Real.log (2 * y) * y ^ σ / Real.sqrt |t| := by ring

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    have h1 := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    nlinarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- **Integrated $L^1$ bound for the oscillatory Mellin-exponential kernel**: for
$1/2 \le \sigma < 1$, $y \ge 1$, $T \ge 2$, and any $\gamma \in \mathbb{R}$,
$$\int_{-T}^T \left|\int_1^y u^{\sigma - 1 + it}\,e(\gamma u)\,du\right| dt
  \le 2000\,\log(2y)\,\log(2T)\,y^\sigma\,(1 + y|\gamma|)^{1/2}.$$ -/
theorem norm_integral_oscIntegrand_l1_le {σ y T : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ < 1)
    (hy : 1 ≤ y) (hT : 2 ≤ T) (γ : ℝ) :
    ∫ t in (-T)..T, ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖ ≤
      2000 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
  have hσ_pos : 0 < σ := by linarith
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := two_thirds_lt_log_two
  have hlog2y_ge : Real.log 2 ≤ Real.log (2 * y) :=
    Real.log_le_log zero_lt_two (by linarith)
  have hlog2T_ge1 : 1 ≤ Real.log (2 * T) := by
    have h4 : Real.log 4 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
    have h4_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    linarith
  have hyσ_nn : 0 ≤ y ^ σ := Real.rpow_nonneg (by linarith) σ
  have h1γ_ge1 : 1 ≤ 1 + y * |γ| := by nlinarith [abs_nonneg γ]
  have hrpow_ge1 : 1 ≤ (1 + y * |γ|) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1γ_ge1 (by norm_num)
  set J : ℝ → ℝ := fun t ↦ ‖∫ u in (1 : ℝ)..y, oscIntegrand σ t γ u‖
  have hJ_cont : Continuous J := (continuous_integral_oscIntegrand σ γ hy).norm
  have hJn_cont : Continuous fun t : ℝ ↦ J (-t) := hJ_cont.comp continuous_neg
  set g : ℝ → ℝ := fun t ↦ J t + J (-t)
  have hg_cont : Continuous g := hJ_cont.add hJn_cont
  have hfold : ∫ t in (-T)..T, J t = ∫ t in (0 : ℝ)..T, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hJ_cont.intervalIntegrable (-T) 0)
      (hJ_cont.intervalIntegrable 0 T), add_comm]
    have hneg : ∫ t in (-T)..(0 : ℝ), J t = ∫ t in (0 : ℝ)..T, J (-t) := by
      simp [intervalIntegral.integral_comp_neg J (a := 0) (b := T)]
    rw [hneg, ← intervalIntegral.integral_add (hJ_cont.intervalIntegrable 0 T)
      (hJn_cont.intervalIntegrable 0 T)]
  set B : ℝ := max 1 (4 * Real.pi * y * |γ|)
  set M : ℝ := min T B
  have hB1 : 1 ≤ B := le_max_left _ _
  have h1M : 1 ≤ M := le_min (by linarith) hB1
  have hsplit : ∫ t in (0 : ℝ)..T, g t =
      (∫ t in (0 : ℝ)..1, g t) + (∫ t in (1 : ℝ)..M, g t) + (∫ t in M..T, g t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 M)
        (hg_cont.intervalIntegrable M T),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 1)
        (hg_cont.intervalIntegrable 1 M)]
  have hI1 : ∫ t in (0 : ℝ)..1, g t ≤ 4 * y ^ σ :=
    (intervalIntegral.integral_mono_on (g := fun _ ↦ 4 * y ^ σ) zero_le_one
      (hg_cont.intervalIntegrable 0 1) intervalIntegrable_const fun t _ ↦ by
        dsimp only [g, J]
        linarith [norm_integral_oscIntegrand_le_trivial hσ0 t γ hy,
          norm_integral_oscIntegrand_le_trivial hσ0 (-t) γ hy]).trans_eq (by simp)
  set A : ℝ := (82 / Real.log 2) * Real.log (2 * y) * y ^ σ
  have hly : 0 ≤ Real.log (2 * y) := by linarith
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    have : 0 < Real.log 2 := by linarith
    positivity
  have hA_le : A ≤ 123 * Real.log (2 * y) * y ^ σ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by rw [div_le_iff₀ (by linarith)]; linarith) hly) hyσ_nn
  have hsqrtB_le : B ^ (1 / 2 : ℝ) ≤ (15 / 4) * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
    have hB_le : B ≤ (15 / 4) ^ 2 * (1 + y * |γ|) :=
      max_le (by nlinarith [abs_nonneg γ])
        (by nlinarith [Real.pi_lt_d2, show 0 ≤ y * |γ| by positivity])
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hB_le).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)])
  have hI2 : ∫ t in (1 : ℝ)..M, g t ≤
      1845 * Real.log (2 * y) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
    have hrpow_cont : ContinuousOn (fun t : ℝ ↦ (2 * A) * t ^ (-(1 / 2 : ℝ))) (Set.uIcc 1 M) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by
        rw [Set.uIcc_of_le h1M] at ht; dsimp; linarith [ht.1]))
    have hmono : ∫ t in (1 : ℝ)..M, g t ≤ ∫ t in (1 : ℝ)..M, (2 * A) * t ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on h1M (hg_cont.intervalIntegrable 1 M)
        hrpow_cont.intervalIntegrable fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have ht1 : 1 ≤ |t| := by rw [abs_of_pos ht_pos]; exact ht.1
      have ht2 : 1 ≤ |-t| := by rw [abs_neg]; exact ht1
      have h1 := norm_integral_oscIntegrand_le_of_one_le_abs_t (γ := γ) hσ_pos hσ1 hy ht1
      have h2 := norm_integral_oscIntegrand_le_of_one_le_abs_t (γ := γ) hσ_pos hσ1 hy ht2
      rw [abs_of_pos ht_pos] at h1
      rw [abs_neg, abs_of_pos ht_pos] at h2
      have hsq_eq : A / Real.sqrt t = A * t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
      dsimp only [g, J]
      linarith
    have hint : ∫ t in (1 : ℝ)..M, (2 * A) * t ^ (-(1 / 2 : ℝ)) =
        4 * A * (M ^ (1 / 2 : ℝ) - 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (a := 1) (b := M) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num)),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.one_rpow]
      ring
    have hMB : M ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (min_le_right T B) (by norm_num)
    calc
      ∫ t in (1 : ℝ)..M, g t ≤ 4 * A * (M ^ (1 / 2 : ℝ) - 1) := hmono.trans_eq hint
      _ ≤ 4 * A * B ^ (1 / 2 : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hMB (by linarith : 0 ≤ 4 * A)]
      _ ≤ 4 * (123 * Real.log (2 * y) * y ^ σ) * ((15 / 4) * (1 + y * |γ|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hsqrtB_le
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = 1845 * Real.log (2 * y) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by ring
  have hI3 : ∫ t in M..T, g t ≤ 20 * y ^ σ * Real.log (2 * T) := by
    by_cases hBT : B < T
    · rw [show M = B from min_eq_right hBT.le]
      have hinv_cont : ContinuousOn (fun t : ℝ ↦ (20 * y ^ σ) * (1 / t)) (Set.uIcc B T) := by
        refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
        intro t ht; rw [Set.uIcc_of_le hBT.le] at ht; linarith [ht.1]
      calc
        ∫ t in B..T, g t ≤ ∫ t in B..T, (20 * y ^ σ) * (1 / t) := by
          refine intervalIntegral.integral_mono_on hBT.le (hg_cont.intervalIntegrable B T)
            hinv_cont.intervalIntegrable fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          have htB1 : B ≤ |t| := by rw [abs_of_pos ht_pos]; exact ht.1
          have htB2 : B ≤ |-t| := by rw [abs_neg]; exact htB1
          have h1 := norm_integral_oscIntegrand_le_of_large_t hσ_pos hy htB1
          have h2 := norm_integral_oscIntegrand_le_of_large_t hσ_pos hy htB2
          rw [abs_of_pos ht_pos] at h1
          rw [abs_neg, abs_of_pos ht_pos] at h2
          dsimp only [g, J]
          linarith [show 10 * y ^ σ / t + 10 * y ^ σ / t = (20 * y ^ σ) * (1 / t) by ring]
        _ = (20 * y ^ σ) * Real.log (T / B) := by
            rw [intervalIntegral.integral_const_mul,
              integral_one_div_of_pos (by linarith) (by linarith)]
        _ ≤ 20 * y ^ σ * Real.log (2 * T) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
              ((div_le_self (by linarith) hB1).trans (by linarith))) (by positivity)
    · push Not at hBT
      rw [show M = T from min_eq_left hBT, intervalIntegral.integral_same]
      positivity
  set P : ℝ := Real.log (2 * y) * Real.log (2 * T) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ)
  have h1_le_ly : 1 ≤ (3 / 2) * Real.log (2 * y) := by linarith
  have hP_nn : 0 ≤ P := by
    dsimp only [P]
    have : 0 ≤ Real.log (2 * y) := by linarith
    positivity
  have hI1_P : ∫ t in (0 : ℝ)..1, g t ≤ 6 * P := by
    refine hI1.trans ?_
    dsimp only [P]
    have hsub : 1 ≤ ((3 / 2) * Real.log (2 * y)) * Real.log (2 * T) *
        (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
      simpa using mul_le_mul (mul_le_mul h1_le_ly hlog2T_ge1 zero_le_one (by linarith))
        hrpow_ge1 zero_le_one (by positivity)
    linarith [mul_le_mul_of_nonneg_right hsub hyσ_nn,
      show 6 * (Real.log (2 * y) * Real.log (2 * T) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ)) =
        4 * ((((3 / 2) * Real.log (2 * y)) * Real.log (2 * T) *
          (1 + y * |γ|) ^ (1 / 2 : ℝ)) * y ^ σ) by ring]
  have hI2_P : ∫ t in (1 : ℝ)..M, g t ≤ 1845 * P := by
    refine hI2.trans ?_
    dsimp only [P]
    have hly : 0 ≤ Real.log (2 * y) := by linarith
    linarith [le_mul_of_one_le_right
      (by positivity : 0 ≤ 1845 * Real.log (2 * y) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ))
      hlog2T_ge1,
      show (1845 * Real.log (2 * y) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ)) * Real.log (2 * T) =
        1845 * (Real.log (2 * y) * Real.log (2 * T) * y ^ σ *
          (1 + y * |γ|) ^ (1 / 2 : ℝ)) by ring]
  have hI3_P : ∫ t in M..T, g t ≤ 30 * P := by
    refine hI3.trans ?_
    dsimp only [P]
    have hsub : 1 ≤ ((3 / 2) * Real.log (2 * y)) * (1 + y * |γ|) ^ (1 / 2 : ℝ) := by
      simpa using mul_le_mul h1_le_ly hrpow_ge1 zero_le_one (by linarith)
    linarith [mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 20 * y ^ σ * Real.log (2 * T)),
      show 30 * (Real.log (2 * y) * Real.log (2 * T) * y ^ σ * (1 + y * |γ|) ^ (1 / 2 : ℝ)) =
        (20 * y ^ σ * Real.log (2 * T)) *
          (((3 / 2) * Real.log (2 * y)) * (1 + y * |γ|) ^ (1 / 2 : ℝ)) by ring]
  rw [hfold, hsplit]
  linarith [show 2000 * Real.log (2 * y) * Real.log (2 * T) * y ^ σ *
      (1 + y * |γ|) ^ (1 / 2 : ℝ) = 2000 * P by dsimp only [P]; ring]

end Papers.arxiv_2204_04613
