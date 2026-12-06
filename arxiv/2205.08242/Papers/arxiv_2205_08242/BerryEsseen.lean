module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Bulla, Shahid M Shah, "Outage
   Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System",
   arXiv:2205.08242 (v1), https://arxiv.org/abs/2205.08242. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant
public import Papers.arxiv_2205_08242.ProductMoments
public import Papers.arxiv_2205_08242.SystemModel
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.NoncentralChi.Moments

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Berry–Esseen Convergence Rate and Third Central Moment Analysis for IRS Cascaded Channels

This module formalizes the Berry–Esseen normal approximation bounds for the cascaded channel
amplitude sum in an $N$-element intelligent reflecting surface (IRS) aided wireless communication
system, together with the third central moment identity, complete counterexamples to the printed
Section III-C Berry–Esseen and third central moment discrepancies, and joint intended-domain
non-vacuity witnesses for both Rayleigh (NLOS) and Rician (LOS) channel models.

All declarations in this module — including both `abs_outage_sub_gaussian_cdf_le_berryEsseen`
($c = 27$) and `abs_outage_sub_gaussian_cdf_le_shevtsova` ($c = 0.56$, via `PaperLib`'s
`ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`) — are proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2205_08242.shevtsovaConstant`: The Shevtsova Berry–Esseen constant $c = 0.56$.
* `Papers.arxiv_2205_08242.berryEsseenBound`: The Berry–Esseen upper bound
  $\frac{c \rho}{\{\mathrm{Var}(x_i)\}^{3/2}\sqrt{N}}$ on the normal approximation error, together
  with its $O(1/\sqrt{N})$ factorization (`berryEsseenBound_eq_const_div_sqrt_N`) and strict
  monotonic decay in $N$ (`berryEsseenBound_strictAntiOn_N`).
* `Papers.arxiv_2205_08242.abs_outage_sub_gaussian_cdf_le_berryEsseen`: Measure-theoretic
  i.i.d. Berry–Esseen bound with explicit constant $c = 27$ under standard Lean axioms.
* `Papers.arxiv_2205_08242.abs_outage_sub_gaussian_cdf_le_shevtsova`: Sharp measure-theoretic
  i.i.d. Berry–Esseen bound with Shevtsova's constant $c = 0.56$ on `Fin N`-indexed channel sums.
* `Papers.arxiv_2205_08242.centralMomentThreeFormula`,
  `Papers.arxiv_2205_08242.paperCentralMomentThreeFormula`,
  `Papers.arxiv_2205_08242.integral_sub_mean_pow_three_eq`, and
  `Papers.arxiv_2205_08242.integral_sub_mean_pow_three_ne_paperCentralMomentThreeFormula`:
  Exact third central moment expansion
  $\mathrm{E}[(X - \mathrm{E}[X])^3] = \mathrm{E}[X^3] - 3\mathrm{E}[X]\mathrm{E}[X^2] +
  2(\mathrm{E}[X])^3$ and disproof of the $+3(\mathrm{E}[X])^3$ coefficient printed in the source.
* `Papers.arxiv_2205_08242.not_berryEsseen_with_signed_third_moment`: Counterexample showing
  that replacing $\mathrm{E}[|x_i - \mathrm{E}[x_i]|^3]$ by the signed third central moment
  $\mathrm{E}[(x_i - \mathrm{E}[x_i])^3]$ falsifies the Berry–Esseen bound for every constant $c$.
* `Papers.arxiv_2205_08242.not_berryEsseen_with_unstandardized_cdf_arg`: Counterexample on the
  Rayleigh IRS channel model showing that evaluating the unstandardized CDF $F_X$ at
  $(\sqrt{Q} - \mu) / \sigma$ falsifies the Berry–Esseen bound for every constant $c > 0$.
* `Papers.arxiv_2205_08242.exists_rayleigh_irs_berryEsseen_model` and
  `Papers.arxiv_2205_08242.exists_rician_irs_product_model`: Joint intended-domain non-vacuity
  witnesses for Case 2 (Rayleigh) and Case 1 (Rician) IRS cascaded channels under standard Lean
  axioms.

## Source correspondence

* Section III-C ("Berry Esseen bound", lines 323–343 of `Outage_IRS_EE.tex`):
  * Equation (22) and $O(1/\sqrt{N})$ rate (lines 324–330, 342): `shevtsovaConstant`,
    `berryEsseenBound`, `berryEsseenBound_eq_const_div_sqrt_N`, `berryEsseenBound_strictAntiOn_N`,
    `abs_outage_sub_gaussian_cdf_le_berryEsseen`, `abs_outage_sub_gaussian_cdf_le_shevtsova`.
  * Third central moment expansion and Berry–Esseen formula discrepancies (lines 327–330):
    `centralMomentThreeFormula`, `paperCentralMomentThreeFormula`,
    `integral_sub_mean_pow_three_eq`,
    `paperCentralMomentThreeFormula_sub_centralMomentThreeFormula`,
    `integral_sub_mean_pow_three_ne_paperCentralMomentThreeFormula`,
    `centralMomentThreeFormula_ne_paperCentralMomentThreeFormula_rayleigh`,
    `not_berryEsseen_with_signed_third_moment`, `not_berryEsseen_with_unstandardized_cdf_arg`.
  * Equations (23)–(24) raw moments are imported from `Papers.arxiv_2205_08242.ProductMoments`
    and jointly instantiated in `exists_rayleigh_irs_berryEsseen_model` and
    `exists_rician_irs_product_model`.

## Formalization notes

* On line 330 of `Outage_IRS_EE.tex` (`arXiv:2205.08242v1`), the binomial expansion of the third
  central moment is written as
  $\mathrm{E}[\{x_i - \mathrm{E}[x_i]\}^3] =
  \mathrm{E}[x_i^3] - 3\mathrm{E}[x_i]\mathrm{E}[x_i^2] + 3[\mathrm{E}[x_i]]^3$, and $\rho$ in the
  Berry–Esseen numerator is written without absolute values. The exact identity has coefficient
  $+2(\mathrm{E}[x_i])^3$ (`integral_sub_mean_pow_three_eq`), differing by $(\mathrm{E}[x_i])^3$
  whenever $\mathrm{E}[x_i] \ne 0$ (`integral_sub_mean_pow_three_ne_paperCentralMomentThreeFormula`,
  `centralMomentThreeFormula_ne_paperCentralMomentThreeFormula_rayleigh`). Omitting absolute values
  in $\rho$ falsifies the Berry–Esseen bound for every constant $c \in \mathbb{R}$
  (`not_berryEsseen_with_signed_third_moment`).
* In Equation (22) (line 327), the left-hand side writes
  $|F_X((\sqrt{Q} - \mu)/\sigma) - \Phi_X((\sqrt{Q} - \mu)/\sigma)|$. Evaluating the unstandardized
  CDF $F_X$ at $(\sqrt{Q} - \mu)/\sigma$ falsifies the Berry–Esseen inequality for every constant
  $c > 0$ on the Rayleigh IRS model (`not_berryEsseen_with_unstandardized_cdf_arg`); the corrected
  left-hand side evaluates $F_X$ at $\sqrt{Q}$ (equivalently, the standardized sum CDF at
  $(\sqrt{Q} - \mu)/\sigma$), as formalized in `abs_outage_sub_gaussian_cdf_le_berryEsseen` and
  `abs_outage_sub_gaussian_cdf_le_shevtsova`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08242

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Berry–Esseen Bound and $O(1/\sqrt{N})$ Convergence Rate -/

/-- Shevtsova's constant $c = 0.56$ in the i.i.d. Berry–Esseen inequality. -/
def shevtsovaConstant : ℝ :=
  0.56

/-- Definitional expansion of `shevtsovaConstant`. -/
theorem shevtsovaConstant_def : shevtsovaConstant = 0.56 := by
  rfl

/-- Shevtsova's constant $c = 0.56$ is strictly positive. -/
theorem shevtsovaConstant_pos : 0 < shevtsovaConstant := by
  rw [shevtsovaConstant]
  norm_num

/-- Berry–Esseen normal approximation error bound
$\frac{c \rho}{\{\mathrm{Var}(x_i)\}^{3/2} \sqrt{N}}$ for the sum of $N$ i.i.d. cascaded channel
amplitude products with per-element variance $\sigma_1^2 = \mathrm{Var}(x_i)$ and third central
moment parameter $\rho$. -/
def berryEsseenBound (c ρ σ₁_sq : ℝ) (N : ℕ) : ℝ :=
  c * ρ / (σ₁_sq ^ (3 / 2 : ℝ) * √(N : ℝ))

/-- Definitional expansion of `berryEsseenBound`. -/
theorem berryEsseenBound_def (c ρ σ₁_sq : ℝ) (N : ℕ) :
    berryEsseenBound c ρ σ₁_sq N = c * ρ / (σ₁_sq ^ (3 / 2 : ℝ) * √(N : ℝ)) := by
  rfl

/-- The Berry–Esseen upper bound is strictly positive for $c > 0$, $\rho > 0$, $\sigma_1^2 > 0$,
and $N \ge 1$. -/
theorem berryEsseenBound_pos {c ρ σ₁_sq : ℝ} {N : ℕ}
    (hc : 0 < c) (hρ : 0 < ρ) (hσ : 0 < σ₁_sq) (hN : 1 ≤ N) :
    0 < berryEsseenBound c ρ σ₁_sq N := by
  rw [berryEsseenBound]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact div_pos (mul_pos hc hρ) (mul_pos (Real.rpow_pos_of_pos hσ _) (Real.sqrt_pos.mpr hN_pos))

/-- The Berry–Esseen upper bound is non-negative for non-negative parameters
$c, \rho, \sigma_1^2$. -/
theorem berryEsseenBound_nonneg {c ρ σ₁_sq : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ₁_sq)
    (N : ℕ) :
    0 ≤ berryEsseenBound c ρ σ₁_sq N := by
  rw [berryEsseenBound]
  exact div_nonneg (mul_nonneg hc hρ)
    (mul_nonneg (Real.rpow_nonneg hσ _) (Real.sqrt_nonneg _))

/-- Factorization of the Berry–Esseen bound showing that the normal approximation error bound is
directly proportional to $1 / \sqrt{N}$ with proportionality constant
$c \rho / (\sigma_1^2)^{3/2}$. -/
theorem berryEsseenBound_eq_const_div_sqrt_N (c ρ σ₁_sq : ℝ) (N : ℕ) :
    berryEsseenBound c ρ σ₁_sq N = (c * ρ / σ₁_sq ^ (3 / 2 : ℝ)) * (1 / √(N : ℝ)) := by
  rw [berryEsseenBound, div_mul_div_comm, mul_one]

/-- The Berry–Esseen error bound strictly decreases as the number of IRS reflecting elements $N$
increases ($1 \le N_1 < N_2$). -/
theorem berryEsseenBound_strictAntiOn_N {c ρ σ₁_sq : ℝ}
    (hc : 0 < c) (hρ : 0 < ρ) (hσ : 0 < σ₁_sq) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂) :
    berryEsseenBound c ρ σ₁_sq N₂ < berryEsseenBound c ρ σ₁_sq N₁ := by
  rw [berryEsseenBound_eq_const_div_sqrt_N, berryEsseenBound_eq_const_div_sqrt_N]
  have hconst : 0 < c * ρ / σ₁_sq ^ (3 / 2 : ℝ) :=
    div_pos (mul_pos hc hρ) (Real.rpow_pos_of_pos hσ _)
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN_lt : (N₁ : ℝ) < N₂ := Nat.cast_lt.mpr hN
  refine mul_lt_mul_of_pos_left ?_ hconst
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hN₁_pos) (Real.sqrt_lt_sqrt hN₁_pos.le hN_lt)

/-- Measure-theoretic i.i.d. Berry–Esseen inequality for the cascaded channel amplitude sum outage
probability: for mutually independent, identically distributed channel-product random variables
$x_0, x_1, \dots$ on a probability space $(\Omega, P)$ with finite third absolute moment, positive
variance $\mathrm{Var}(x_0) > 0$, sample size $N \ge 1$, and threshold parameter $Q$, the absolute
difference between the exact cumulative probability $P(\sum_{j < N} x_j \le \sqrt{Q})$ and the
Gaussian approximation $\Phi((\sqrt{Q} - N \mathrm{E}[x_0]) / (\sqrt{\mathrm{Var}(x_0)}\sqrt{N}))$
is bounded above by
`berryEsseenBound 27 (∫ ω, |x 0 ω - P[x 0]| ^ 3 ∂P) (Var[x 0; P]) N`. -/
theorem abs_outage_sub_gaussian_cdf_le_berryEsseen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → Ω → ℝ} {N : ℕ} (hind : iIndepFun x P)
    (hident : ∀ j : ℕ, IdentDistrib (x j) (x 0) P P)
    (hint3 : Integrable (fun ω ↦ |x 0 ω| ^ 3) P) (hvar : 0 < Var[x 0; P])
    (hN : 1 ≤ N) (Q : ℝ) :
    |P.real {ω | ∑ j ∈ Finset.range N, x j ω ≤ √Q} -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((√Q - (N : ℝ) * P[x 0]) /
          (√(ProbabilityTheory.variance (x 0) P) * √(N : ℝ)))| ≤
      berryEsseenBound 27 (∫ ω, |x 0 ω - P[x 0]| ^ 3 ∂P)
        (ProbabilityTheory.variance (x 0) P) N := by
  let σ : ℝ := √(Var[x 0; P]) * √(N : ℝ)
  let z : ℝ := (√Q - (N : ℝ) * P[x 0]) / σ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hσ_pos : 0 < σ := mul_pos (Real.sqrt_pos.mpr hvar) (Real.sqrt_pos.mpr hN_pos)
  have hset : {ω | ∑ j ∈ Finset.range N, x j ω ≤ √Q} =
      {ω | σ⁻¹ * ∑ j ∈ Finset.range N, (x j ω - P[x 0]) ≤ z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_eq_div, div_le_div_iff_of_pos_right hσ_pos, sub_le_sub_iff_right]
  have hbdd : BddAbove (Set.range fun u : ℝ ↦
      |P.real {ω | σ⁻¹ * ∑ j ∈ Finset.range N, (x j ω - P[x 0]) ≤ u} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hP0 : 0 ≤ P.real {ω | σ⁻¹ * ∑ j ∈ Finset.range N, (x j ω - P[x 0]) ≤ u} :=
      measureReal_nonneg
    have hP1 : P.real {ω | σ⁻¹ * ∑ j ∈ Finset.range N, (x j ω - P[x 0]) ≤ u} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hC0 : 0 ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u :=
      ProbabilityTheory.cdf_nonneg _ _
    have hC1 : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u ≤ 1 :=
      ProbabilityTheory.cdf_le_one _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hle_sup :
      |P.real {ω | σ⁻¹ * ∑ j ∈ Finset.range N, (x j ω - P[x 0]) ≤ z} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z| ≤
      sSup (Set.range fun u : ℝ ↦
        |P.real {ω | σ⁻¹ * ∑ j ∈ Finset.range N, (x j ω - P[x 0]) ≤ u} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u|) :=
    le_csSup hbdd (Set.mem_range_self z)
  have hbe := ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
    hind hident hint3 hvar hN
  have hpow : (√(Var[x 0; P])) ^ 3 = (Var[x 0; P]) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hvar.le]
    norm_num
  rw [hset]
  exact (hle_sup.trans hbe).trans_eq (by rw [berryEsseenBound, hpow])

/-- Sharp i.i.d. Berry–Esseen inequality for the cascaded channel amplitude sum outage
probability with Shevtsova's constant `shevtsovaConstant` ($c = 0.56$): for mutually independent,
identically distributed channel-product random variables $x : \mathrm{Fin}\,N \to \Omega \to
\mathbb{R}$ ($N \ge 1$) with integrable third absolute moment and strictly positive variance
$\mathrm{Var}(x_0) > 0$,
$$|P(\sum_{j : \mathrm{Fin}\,N} x_j \le \sqrt{Q}) -
\Phi((\sqrt{Q} - N \mathrm{E}[x_0]) / (\sqrt{\mathrm{Var}(x_0)}\sqrt{N}))| \le
\frac{0.56\,\mathrm{E}[|x_0 - \mathrm{E}[x_0]|^3]}{(\mathrm{Var}(x_0))^{3/2}\sqrt{N}}.$$ -/
theorem abs_outage_sub_gaussian_cdf_le_shevtsova
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {x : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hind : iIndepFun x P)
    (hident : ∀ j : Fin N, IdentDistrib (x j) (x ⟨0, hN⟩) P P)
    (hint3 : Integrable (fun ω ↦ |x ⟨0, hN⟩ ω| ^ 3) P)
    (hvar : 0 < Var[x ⟨0, hN⟩; P]) (Q : ℝ) :
    |P.real {ω | ∑ j : Fin N, x j ω ≤ √Q} -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((√Q - (N : ℝ) * P[x ⟨0, hN⟩]) /
          (√(ProbabilityTheory.variance (x ⟨0, hN⟩) P) * √(N : ℝ)))| ≤
      berryEsseenBound shevtsovaConstant
        (∫ ω, |x ⟨0, hN⟩ ω - P[x ⟨0, hN⟩]| ^ 3 ∂P)
        (ProbabilityTheory.variance (x ⟨0, hN⟩) P) N := by
  let i0 : Fin N := ⟨0, hN⟩
  let μ : ℝ := P[x i0]
  let Y : Fin N → Ω → ℝ := fun j ω ↦ x j ω - μ
  have hx0_aem : AEMeasurable (x i0) P := (hident i0).aemeasurable_fst
  have hx0_int1 : Integrable (x i0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hx0_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, i0]
    rcases le_total |x ⟨0, hN⟩ ω| 1 with h1 | h1
    · linarith [pow_nonneg (abs_nonneg (x ⟨0, hN⟩ ω)) 3]
    · have hsq : |x ⟨0, hN⟩ ω| ≤ |x ⟨0, hN⟩ ω| ^ 2 := by nlinarith
      have hcb : |x ⟨0, hN⟩ ω| ^ 2 ≤ |x ⟨0, hN⟩ ω| ^ 3 := by nlinarith
      linarith
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun _ u ↦ u - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hY_ident : ∀ j : Fin N, IdentDistrib (Y j) (Y i0) P P :=
    fun j ↦ (hident j).comp (measurable_id.sub_const μ)
  have hY_mean : ∫ ω, Y i0 ω ∂P = 0 := by
    change ∫ ω, (x i0 ω - μ) ∂P = 0
    rw [integral_sub hx0_int1 (integrable_const μ), integral_const, probReal_univ, one_smul]
    exact sub_self μ
  have hY_sq_eq : ∫ ω, (Y i0 ω) ^ 2 ∂P = Var[x i0; P] :=
    (variance_eq_integral hx0_aem).symm
  have hY_var : 0 < ∫ ω, (Y i0 ω) ^ 2 ∂P := hY_sq_eq.symm ▸ hvar
  have hY_int3 : Integrable (fun ω ↦ |Y i0 ω| ^ 3) P := by
    have hdom : Integrable (fun ω ↦ 4 * (|x i0 ω| ^ 3 + |μ| ^ 3)) P :=
      (hint3.add (integrable_const _)).const_mul 4
    refine hdom.mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable
        (hx0_aem.sub_const μ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_pow, abs_abs, Y]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub (x i0 ω) μ) 3,
      mul_nonneg (by positivity : 0 ≤ 3 * (|x i0 ω| + |μ|))
        (sq_nonneg (|x i0 ω| - |μ|))]
  let σ : ℝ := √(Var[x i0; P]) * √(N : ℝ)
  let z : ℝ := (√Q - (N : ℝ) * μ) / σ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hσ_pos : 0 < σ := mul_pos (Real.sqrt_pos.mpr hvar) (Real.sqrt_pos.mpr hN_pos)
  have hset : {ω | ∑ j : Fin N, x j ω ≤ √Q} =
      {ω | (√(∫ ω', (Y i0 ω') ^ 2 ∂P) * √(N : ℝ))⁻¹ * ∑ j : Fin N, Y j ω ≤ z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hY_sq_eq, z, σ, Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_eq_div, div_le_div_iff_of_pos_right hσ_pos, sub_le_sub_iff_right]
  have hsh := ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova
    hN hY_ind hY_ident hY_mean hY_var hY_int3 z
  have hpow : (√(Var[x i0; P])) ^ 3 = (Var[x i0; P]) ^ (3 / 2 : ℝ) := by
    dsimp only [i0]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hvar.le]
    norm_num
  have hρ_nonneg : 0 ≤ ∫ ω, |Y i0 ω| ^ 3 ∂P := integral_nonneg fun ω ↦ by positivity
  have hden_pos : 0 < (Var[x i0; P]) ^ (3 / 2 : ℝ) * √(N : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hvar _) (Real.sqrt_pos.mpr hN_pos)
  rw [hset]
  refine hsh.trans ?_
  rw [hY_sq_eq, hpow, berryEsseenBound, shevtsovaConstant]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hρ_nonneg) hden_pos.le

/-! ### Third Central Moment Expansion and Berry–Esseen Formula Counterexamples -/

/-- Exact third central moment polynomial
$\mu_3(m_1, m_2, m_3) = m_3 - 3 m_1 m_2 + 2 m_1^3$ expressing $\mathrm{E}[(X - \mathrm{E}[X])^3]$
in terms of the first three raw moments $m_k = \mathrm{E}[X^k]$. -/
def centralMomentThreeFormula (m₁ m₂ m₃ : ℝ) : ℝ :=
  m₃ - 3 * m₁ * m₂ + 2 * m₁ ^ 3

/-- Definitional expansion of `centralMomentThreeFormula`. -/
theorem centralMomentThreeFormula_def (m₁ m₂ m₃ : ℝ) :
    centralMomentThreeFormula m₁ m₂ m₃ = m₃ - 3 * m₁ * m₂ + 2 * m₁ ^ 3 := by
  rfl

/-- Expression $m_3 - 3 m_1 m_2 + 3 m_1^3$ printed in the source text for the third central moment
expansion in terms of raw moments $m_1, m_2, m_3$. -/
def paperCentralMomentThreeFormula (m₁ m₂ m₃ : ℝ) : ℝ :=
  m₃ - 3 * m₁ * m₂ + 3 * m₁ ^ 3

/-- Definitional expansion of `paperCentralMomentThreeFormula`. -/
theorem paperCentralMomentThreeFormula_def (m₁ m₂ m₃ : ℝ) :
    paperCentralMomentThreeFormula m₁ m₂ m₃ = m₃ - 3 * m₁ * m₂ + 3 * m₁ ^ 3 := by
  rfl

/-- The difference between `paperCentralMomentThreeFormula` and `centralMomentThreeFormula` is
exactly $m_1^3$. -/
theorem paperCentralMomentThreeFormula_sub_centralMomentThreeFormula (m₁ m₂ m₃ : ℝ) :
    paperCentralMomentThreeFormula m₁ m₂ m₃ - centralMomentThreeFormula m₁ m₂ m₃ = m₁ ^ 3 := by
  rw [paperCentralMomentThreeFormula, centralMomentThreeFormula]
  ring

/-- `paperCentralMomentThreeFormula` agrees with `centralMomentThreeFormula` if and only if the
first moment $m_1$ is zero. -/
@[simp, grind =]
theorem paperCentralMomentThreeFormula_eq_iff (m₁ m₂ m₃ : ℝ) :
    paperCentralMomentThreeFormula m₁ m₂ m₃ = centralMomentThreeFormula m₁ m₂ m₃ ↔ m₁ = 0 := by
  rw [← sub_eq_zero, paperCentralMomentThreeFormula_sub_centralMomentThreeFormula,
    pow_eq_zero_iff (by norm_num : 3 ≠ 0)]

/-- Exact measure-theoretic third central moment identity: for any real random variable $X$ on a
probability space $(\Omega, P)$ with integrable first, second, and third powers,
$\mathrm{E}[(X - \mathrm{E}[X])^3] = \mathrm{E}[X^3] - 3\mathrm{E}[X]\mathrm{E}[X^2] +
2(\mathrm{E}[X])^3$. -/
theorem integral_sub_mean_pow_three_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX1 : Integrable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX3 : Integrable (fun ω ↦ X ω ^ 3) P) :
    ∫ ω, (X ω - P[X]) ^ 3 ∂P =
      centralMomentThreeFormula (P[X]) (∫ ω, X ω ^ 2 ∂P) (∫ ω, X ω ^ 3 ∂P) := by
  let μ : ℝ := P[X]
  have hpoly : (fun ω ↦ (X ω - μ) ^ 3) =
      fun ω ↦ (X ω ^ 3 - 3 * μ * X ω ^ 2) + (3 * μ ^ 2 * X ω - μ ^ 3) := by
    ext ω
    ring
  have hintA : Integrable (fun ω ↦ X ω ^ 3 - 3 * μ * X ω ^ 2) P :=
    hX3.sub (hX2.const_mul (3 * μ))
  have hintB : Integrable (fun ω ↦ 3 * μ ^ 2 * X ω - μ ^ 3) P :=
    (hX1.const_mul (3 * μ ^ 2)).sub (integrable_const (μ ^ 3))
  change ∫ ω, (X ω - μ) ^ 3 ∂P = centralMomentThreeFormula μ (∫ ω, X ω ^ 2 ∂P) (∫ ω, X ω ^ 3 ∂P)
  rw [hpoly, integral_add hintA hintB,
    integral_sub hX3 (hX2.const_mul (3 * μ)),
    integral_sub (hX1.const_mul (3 * μ ^ 2)) (integrable_const (μ ^ 3)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    centralMomentThreeFormula]
  change (∫ ω, X ω ^ 3 ∂P) - 3 * μ * (∫ ω, X ω ^ 2 ∂P) + (3 * μ ^ 2 * μ - μ ^ 3) =
    (∫ ω, X ω ^ 3 ∂P) - 3 * μ * (∫ ω, X ω ^ 2 ∂P) + 2 * μ ^ 3
  ring

/-- For any random variable $X$ on a probability space $(\Omega, P)$ with nonzero mean
$\mathrm{E}[X] \ne 0$, the third central moment $\mathrm{E}[(X - \mathrm{E}[X])^3]$ does not equal
`paperCentralMomentThreeFormula`. -/
theorem integral_sub_mean_pow_three_ne_paperCentralMomentThreeFormula
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX1 : Integrable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX3 : Integrable (fun ω ↦ X ω ^ 3) P) (hmean : P[X] ≠ 0) :
    ∫ ω, (X ω - P[X]) ^ 3 ∂P ≠
      paperCentralMomentThreeFormula (P[X]) (∫ ω, X ω ^ 2 ∂P) (∫ ω, X ω ^ 3 ∂P) := by
  rw [integral_sub_mean_pow_three_eq hX1 hX2 hX3, ne_comm]
  exact (paperCentralMomentThreeFormula_eq_iff _ _ _).not.mpr hmean

/-- For any random variable $X$ with strictly positive mean $\mathrm{E}[X] > 0$, the third central
moment $\mathrm{E}[(X - \mathrm{E}[X])^3]$ is strictly less than
`paperCentralMomentThreeFormula`. -/
theorem integral_sub_mean_pow_three_lt_paperCentralMomentThreeFormula
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX1 : Integrable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hX3 : Integrable (fun ω ↦ X ω ^ 3) P) (hmean : 0 < P[X]) :
    ∫ ω, (X ω - P[X]) ^ 3 ∂P <
      paperCentralMomentThreeFormula (P[X]) (∫ ω, X ω ^ 2 ∂P) (∫ ω, X ω ^ 3 ∂P) := by
  rw [integral_sub_mean_pow_three_eq hX1 hX2 hX3, ← sub_pos,
    paperCentralMomentThreeFormula_sub_centralMomentThreeFormula]
  exact pow_pos hmean 3

/-- Concrete counterexample on the normalized Rayleigh channel product moments
($m_1 = \pi / 4 > 0$, $m_2 = 1$, $m_3 = 9\pi / 16$): the exact third central moment formula and
`paperCentralMomentThreeFormula` differ by $(\pi / 4)^3 > 0$. -/
theorem centralMomentThreeFormula_ne_paperCentralMomentThreeFormula_rayleigh :
    centralMomentThreeFormula (Real.pi / 4) 1 (9 * Real.pi / 16) ≠
      paperCentralMomentThreeFormula (Real.pi / 4) 1 (9 * Real.pi / 16) := by
  rw [ne_comm, ne_eq, paperCentralMomentThreeFormula_eq_iff]
  exact div_ne_zero Real.pi_ne_zero (by norm_num)

/-- Disproof of the Berry–Esseen inequality when the third absolute central moment
$\mathrm{E}[|x_i - \mathrm{E}[x_i]|^3]$ is replaced by the signed third central moment
$\mathrm{E}[(x_i - \mathrm{E}[x_i])^3]$: on a uniform Bernoulli($1/2$) probability space on
`Bool` with $x_0(\text{false}) = 0$, $x_0(\text{true}) = 1$, we have $x_0 \ge 0$,
$\mathrm{E}[x_0] = 1/2$, $\mathrm{Var}(x_0) = 1/4 > 0$, and
$\mathrm{E}[(x_0 - \mathrm{E}[x_0])^3] = 0$, so the Berry–Esseen right-hand side with the signed
third central moment vanishes for every constant $c \in \mathbb{R}$, whereas at $Q = 0$ the
left-hand side $|P(x_0 \le \sqrt{0}) - \Phi(-1)|$ is strictly positive. -/
theorem not_berryEsseen_with_signed_third_moment :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (x : Fin 1 → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun x P ∧
      (∀ j : Fin 1, IdentDistrib (x j) (x 0) P P) ∧
      (∀ j : Fin 1, ∀ ω : Ω, 0 ≤ x j ω) ∧
      Integrable (fun ω ↦ |x 0 ω| ^ 3) P ∧
      0 < Var[x 0; P] ∧
      ∫ ω, (x 0 ω - P[x 0]) ^ 3 ∂P = 0 ∧
      ∀ c : ℝ,
        berryEsseenBound c (∫ ω, (x 0 ω - P[x 0]) ^ 3 ∂P) (Var[x 0; P]) 1 <
          |P.real {ω | ∑ j : Fin 1, x j ω ≤ √0} -
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
              ((√0 - (1 : ℝ) * P[x 0]) / (√(Var[x 0; P]) * √(1 : ℝ)))| := by
  let P : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, ENNReal.inv_two_add_inv_two]
  let x : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hint_eval (f : Bool → ℝ) : ∫ b, f b ∂P = (f false + f true) / 2 := by
    let _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    let _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hf1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    have hf2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
    ring
  have hind : iIndepFun x P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨a, ha⟩
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty]
      exact hP_prob.measure_univ
    · have hS0 : S = {0} := by
        ext i
        rw [Fin.eq_zero i]
        simpa [Fin.eq_zero a] using ha
      subst hS0
      simp
  have hident : ∀ j : Fin 1, IdentDistrib (x j) (x 0) P P := fun j ↦ by
    rw [Fin.eq_zero j]
    exact IdentDistrib.refl (measurable_of_finite (x 0)).aemeasurable
  have hnonneg : ∀ j : Fin 1, ∀ b : Bool, 0 ≤ x j b := fun _ b ↦ by
    dsimp [x]; split_ifs <;> norm_num
  have hint3 : Integrable (fun b ↦ |x 0 b| ^ 3) P := Integrable.of_finite
  have hmean : P[x 0] = 1 / 2 := by
    change ∫ b, x 0 b ∂P = 1 / 2
    rw [hint_eval]
    simp [x]
  have hvar_eq : Var[x 0; P] = 1 / 4 := by
    rw [variance_eq_integral (measurable_of_finite (x 0)).aemeasurable, hmean, hint_eval]
    simp [x]
    norm_num
  have hvar_pos : 0 < Var[x 0; P] := by rw [hvar_eq]; norm_num
  have hcm3 : ∫ b, (x 0 b - P[x 0]) ^ 3 ∂P = 0 := by
    rw [hmean, hint_eval]
    simp [x]
    norm_num
  have hPreal : P.real {b : Bool | ∑ j : Fin 1, x j b ≤ √0} = 1 / 2 := by
    have hset : {b : Bool | ∑ j : Fin 1, x j b ≤ √0} = {false} := by
      ext b
      cases b <;> simp [x]
    rw [hset, Measure.real_def]
    simp [P]
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-1) < 1 / 2 := by
    have h0 := TauCeti.Probability.cdf_gaussianReal_self (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal (0 : ℝ)
      (one_ne_zero : (1 : ℝ≥0) ≠ 0) (by norm_num : (-1 : ℝ) < 0)
    linarith
  refine ⟨Bool, inferInstance, P, x, hP_prob, hind, hident, hnonneg, hint3, hvar_pos, hcm3,
    fun c ↦ ?_⟩
  rw [hcm3, hPreal, hmean, hvar_eq, berryEsseenBound]
  have hz : (√0 - (1 : ℝ) * (1 / 2)) / (√(1 / 4 : ℝ) * √(1 : ℝ)) = -1 := by
    have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_zero, Real.sqrt_one, hsqrt]
    norm_num
  rw [hz, mul_zero, zero_div]
  exact abs_pos.mpr (sub_ne_zero.mpr hcdf_lt.ne')

/-! ### Joint Intended-Domain Rayleigh and Rician Models -/

private structure RayleighIRSModel where
  P : Measure (ℕ → Bool → ℝ)
  hP : IsProbabilityMeasure P
  α : ℕ → (ℕ → Bool → ℝ) → ℝ
  β : ℕ → (ℕ → Bool → ℝ) → ℝ
  x : ℕ → (ℕ → Bool → ℝ) → ℝ
  hx_eq : ∀ j ω, x j ω = α j ω * β j ω
  hind_αβ : ∀ j, IndepFun (α j) (β j) P
  hα_law : ∀ j, HasLaw (α j) (TauCeti.Probability.chiMeasure 2 (1 / √2)) P
  hβ_law : ∀ j, HasLaw (β j) (TauCeti.Probability.chiMeasure 2 (1 / √2)) P
  hx_indep : iIndepFun x P
  hx_ident : ∀ j, IdentDistrib (x j) (x 0) P P
  hx_int : ∀ k : ℕ, Integrable (fun ω ↦ (x 0 ω) ^ k) P
  hx_abs3 : Integrable (fun ω ↦ |x 0 ω| ^ 3) P
  hm1 : P[x 0] = Real.pi / 4
  hm2 : ∫ ω, (x 0 ω) ^ 2 ∂P = 1
  hm3 : ∫ ω, (x 0 ω) ^ 3 ∂P = 9 * Real.pi / 16
  hvar_eq : Var[x 0; P] = 1 - Real.pi ^ 2 / 16
  hvar_pos : 0 < Var[x 0; P]

private def mkRayleighIRSModel : RayleighIRSModel := by
  let ρ : ℝ := 1 / √2
  have hρ : 0 < ρ := by positivity
  let μ : Measure ℝ := TauCeti.Probability.chiMeasure 2 ρ
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by norm_num : (0 : ℝ) ≤ 2) hρ
  let ν : Measure (Bool → ℝ) := Measure.infinitePi fun _ : Bool ↦ μ
  let P : Measure (ℕ → Bool → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let α : ℕ → (ℕ → Bool → ℝ) → ℝ := fun j ω ↦ ω j false
  let β : ℕ → (ℕ → Bool → ℝ) → ℝ := fun j ω ↦ ω j true
  let x : ℕ → (ℕ → Bool → ℝ) → ℝ := fun j ω ↦ α j ω * β j ω
  have hmp (j : ℕ) : MeasurePreserving (fun ω : ℕ → Bool → ℝ ↦ ω j) P ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j
  have hmp_b (b : Bool) : MeasurePreserving (fun u : Bool → ℝ ↦ u b) ν μ :=
    measurePreserving_eval_infinitePi (fun _ : Bool ↦ μ) b
  have hα_law (j : ℕ) : HasLaw (α j) μ P :=
    ⟨((measurable_pi_apply false).comp (measurable_pi_apply j)).aemeasurable,
      ((hmp_b false).comp (hmp j)).map_eq⟩
  have hβ_law (j : ℕ) : HasLaw (β j) μ P :=
    ⟨((measurable_pi_apply true).comp (measurable_pi_apply j)).aemeasurable,
      ((hmp_b true).comp (hmp j)).map_eq⟩
  have hind_all : iIndepFun (fun (p : ℕ × Bool) (ω : ℕ → Bool → ℝ) ↦ ω p.1 p.2) P :=
    iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : Bool) ↦ μ) (fun _ _ ↦ measurable_id)
  have hind_αβ (j : ℕ) : IndepFun (α j) (β j) P :=
    hind_all.indepFun (by simp : (j, false) ≠ (j, true))
  have hm_mul : Measurable (fun u : Bool → ℝ ↦ u false * u true) :=
    (measurable_pi_apply false).mul (measurable_pi_apply true)
  have hx_indep : iIndepFun x P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (u : Bool → ℝ) ↦ u false * u true)
      (fun _ ↦ hm_mul)
  have hx_ident (j : ℕ) : IdentDistrib (x j) (x 0) P P := by
    refine ⟨(hm_mul.comp (measurable_pi_apply j)).aemeasurable,
      (hm_mul.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hmap (i : ℕ) : P.map (x i) = ν.map (fun u : Bool → ℝ ↦ u false * u true) := by
      have hcomp : x i =
          (fun u : Bool → ℝ ↦ u false * u true) ∘ (fun ω : ℕ → Bool → ℝ ↦ ω i) := rfl
      rw [hcomp, ← Measure.map_map hm_mul (measurable_pi_apply i), (hmp i).map_eq]
    rw [hmap j, hmap 0]
  have hmom (k : ℕ) : ∫ ω, (x 0 ω) ^ k ∂P = rayleighProductMomentFormula ρ k :=
    integral_pow_mul_of_hasLaw_chiMeasure_two hρ (hind_αβ 0) (hα_law 0) (hβ_law 0) k
  have hm1 : P[x 0] = Real.pi / 4 := by
    simpa only [pow_one] using (hmom 1).trans rayleighProductMomentFormula_one_div_sqrt_two_one
  have hm2 : ∫ ω, (x 0 ω) ^ 2 ∂P = 1 :=
    (hmom 2).trans rayleighProductMomentFormula_one_div_sqrt_two_two
  have hm3 : ∫ ω, (x 0 ω) ^ 3 ∂P = 9 * Real.pi / 16 :=
    (hmom 3).trans rayleighProductMomentFormula_one_div_sqrt_two_three
  have hα_int (k : ℕ) : Integrable (fun ω ↦ (α 0 ω) ^ k) P :=
    (hα_law 0).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 2 ρ k)
  have hβ_int (k : ℕ) : Integrable (fun ω ↦ (β 0 ω) ^ k) P :=
    (hβ_law 0).integrable_fun_comp (TauCeti.Probability.integrable_pow_chiMeasure 2 ρ k)
  have hx_int (k : ℕ) : Integrable (fun ω ↦ (x 0 ω) ^ k) P := by
    simp_rw [show ∀ ω, (x 0 ω) ^ k = (α 0 ω) ^ k * (β 0 ω) ^ k from fun _ ↦ mul_pow _ _ _]
    exact ((hind_αβ 0).comp (measurable_id.pow_const k) (measurable_id.pow_const k)).integrable_mul
      (hα_int k) (hβ_int k)
  have hx_int1 : Integrable (x 0) P := by simpa only [pow_one] using hx_int 1
  have hx_abs3 : Integrable (fun ω ↦ |x 0 ω| ^ 3) P :=
    (hx_int 3).norm.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  have hvar_eq : Var[x 0; P] = 1 - Real.pi ^ 2 / 16 := by
    have hLp : MemLp (x 0) 2 P :=
      (memLp_two_iff_integrable_sq hx_int1.aestronglyMeasurable).2 (hx_int 2)
    rw [variance_eq_sub hLp]; simp_rw [Pi.pow_apply]; rw [hm2, hm1]; ring
  have hvar_pos : 0 < Var[x 0; P] := by rw [hvar_eq]; nlinarith [Real.pi_lt_four, Real.pi_pos]
  exact ⟨P, inferInstance, α, β, x, fun _ _ ↦ rfl, hind_αβ, hα_law, hβ_law, hx_indep, hx_ident,
    hx_int, hx_abs3, hm1, hm2, hm3, hvar_eq, hvar_pos⟩

/-- Disproof of the Berry–Esseen inequality with an unstandardized CDF argument
$|F_X((\sqrt{Q} - \mu)/\sigma) - \Phi((\sqrt{Q} - \mu)/\sigma)|$: on the infinite-product
probability space of i.i.d. Rayleigh cascaded channel amplitude products $x_j = \alpha_j \beta_j$
($\alpha_j, \beta_j \sim \chi(2, 1/\sqrt{2})$ independent), for every constant $c > 0$ there exist
$N \ge 1$ and $Q > 0$ (namely $Q = (N \mathrm{E}[x_0])^2$, so $(\sqrt{Q} - \mu)/\sigma = 0$) such
that $P(\sum_{j < N} x_j \le (\sqrt{Q} - \mu)/\sigma) = 0$ and $\Phi((\sqrt{Q} - \mu)/\sigma) =
1/2$, making the unstandardized left-hand side equal to $1/2$, strictly exceeding
`berryEsseenBound c (∫ ω, |x 0 ω - P[x 0]| ^ 3 ∂P) (Var[x 0; P]) N`. -/
theorem not_berryEsseen_with_unstandardized_cdf_arg :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (α β x : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ j : ℕ, ∀ ω : Ω, x j ω = α j ω * β j ω) ∧
      (∀ j : ℕ, IndepFun (α j) (β j) P ∧
        HasLaw (α j) (TauCeti.Probability.chiMeasure 2 (1 / √2)) P ∧
        HasLaw (β j) (TauCeti.Probability.chiMeasure 2 (1 / √2)) P) ∧
      iIndepFun x P ∧ (∀ j : ℕ, IdentDistrib (x j) (x 0) P P) ∧
      Integrable (fun ω ↦ |x 0 ω| ^ 3) P ∧ 0 < Var[x 0; P] ∧
      ∀ c : ℝ, 0 < c → ∃ (N : ℕ) (Q : ℝ), 1 ≤ N ∧ 0 < Q ∧
        let z := (√Q - (N : ℝ) * P[x 0]) / (√(Var[x 0; P]) * √(N : ℝ))
        berryEsseenBound c (∫ ω, |x 0 ω - P[x 0]| ^ 3 ∂P) (Var[x 0; P]) N <
          |P.real {ω | ∑ j ∈ Finset.range N, x j ω ≤ z} -
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z| := by
  let M := mkRayleighIRSModel
  let _ : IsProbabilityMeasure M.P := M.hP
  refine ⟨ℕ → Bool → ℝ, inferInstance, M.P, M.α, M.β, M.x, M.hP, M.hx_eq,
    fun j ↦ ⟨M.hind_αβ j, M.hα_law j, M.hβ_law j⟩, M.hx_indep, M.hx_ident, M.hx_abs3,
    M.hvar_pos, fun c hc ↦ ?_⟩
  let ρ₃ : ℝ := ∫ ω, |M.x 0 ω - M.P[M.x 0]| ^ 3 ∂M.P
  have hρ₃_nn : 0 ≤ ρ₃ := integral_nonneg fun ω ↦ by positivity
  let A : ℝ := c * ρ₃ / (Var[M.x 0; M.P]) ^ (3 / 2 : ℝ)
  have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg hc.le hρ₃_nn) (Real.rpow_nonneg M.hvar_pos.le _)
  let N : ℕ := Nat.ceil ((2 * A) ^ 2) + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm1_pos : 0 < M.P[M.x 0] := by rw [M.hm1]; positivity
  let Q : ℝ := ((N : ℝ) * M.P[M.x 0]) ^ 2
  have hQ_pos : 0 < Q := sq_pos_of_pos (mul_pos hN_pos hm1_pos)
  have hsqrtQ : √Q = (N : ℝ) * M.P[M.x 0] :=
    Real.sqrt_sq (mul_nonneg hN_pos.le hm1_pos.le)
  have hz : (√Q - (N : ℝ) * M.P[M.x 0]) / (√(Var[M.x 0; M.P]) * √(N : ℝ)) = 0 := by
    rw [hsqrtQ, sub_self, zero_div]
  have hx_ae_pos : ∀ j : ℕ, ∀ᵐ ω ∂M.P, 0 < M.x j ω := fun j ↦ by
    have hα_pos : ∀ᵐ ω ∂M.P, 0 < M.α j ω := by
      have h := TauCeti.Probability.ae_pos_chiMeasure (k := 2) (s := 1 / √2) (by norm_num)
      rw [← (M.hα_law j).map_eq] at h
      exact (ae_map_iff (M.hα_law j).aemeasurable measurableSet_Ioi).mp h
    have hβ_pos : ∀ᵐ ω ∂M.P, 0 < M.β j ω := by
      have h := TauCeti.Probability.ae_pos_chiMeasure (k := 2) (s := 1 / √2) (by norm_num)
      rw [← (M.hβ_law j).map_eq] at h
      exact (ae_map_iff (M.hβ_law j).aemeasurable measurableSet_Ioi).mp h
    filter_upwards [hα_pos, hβ_pos] with ω hαω hβω
    rw [M.hx_eq j ω]
    exact mul_pos hαω hβω
  have hsum_ae_pos : ∀ᵐ ω ∂M.P, 0 < ∑ j ∈ Finset.range N, M.x j ω := by
    have hall : ∀ᵐ ω ∂M.P, ∀ j ∈ Finset.range N, 0 < M.x j ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hx_ae_pos j
    filter_upwards [hall] with ω hω
    exact Finset.sum_pos hω (Finset.nonempty_range_iff.mpr (by omega))
  have hP_zero : M.P.real {ω | ∑ j ∈ Finset.range N, M.x j ω ≤ 0} = 0 := by
    have hnull : M.P {ω | ∑ j ∈ Finset.range N, M.x j ω ≤ 0} = 0 :=
      measure_mono_null
        (fun ω hω ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]; exact hω)
        hsum_ae_pos
    simp [Measure.real_def, hnull]
  have hcdf0 : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hN_gt : (2 * A) ^ 2 < (N : ℝ) := by
    have hceil : (2 * A) ^ 2 ≤ (Nat.ceil ((2 * A) ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : (N : ℝ) = (Nat.ceil ((2 * A) ^ 2) : ℝ) + 1 := by
      simp [N]
    linarith
  have h2A_lt : 2 * A < √(N : ℝ) := by
    calc 2 * A = √((2 * A) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < √(N : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
  have hbound_lt : berryEsseenBound c ρ₃ (Var[M.x 0; M.P]) N < 1 / 2 := by
    rw [berryEsseenBound_eq_const_div_sqrt_N, mul_one_div]
    change A / √(N : ℝ) < 1 / 2
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hN_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨N, Q, hN, hQ_pos, ?_⟩
  dsimp only
  rw [hz, hP_zero, hcdf0]
  have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [habs]
  exact hbound_lt

/-- Joint intended-domain non-vacuity verification on an infinite-product probability space of
i.i.d. Rayleigh cascaded IRS channel amplitude products
($\alpha_j, \beta_j \sim \chi(2, 1/\sqrt{2})$ independent, $x_j = \alpha_j \beta_j$): all
hypotheses of the i.i.d. Berry–Esseen outage bound `abs_outage_sub_gaussian_cdf_le_berryEsseen`,
the Rayleigh raw moment theorem `integral_pow_mul_of_hasLaw_chiMeasure_two`, the exact third
central moment identity `integral_sub_mean_pow_three_eq`, and the nonzero-mean discrepancy
`integral_sub_mean_pow_three_ne_paperCentralMomentThreeFormula` are simultaneously satisfied with
$\mathrm{E}[x_0] = \pi / 4 > 0$, $\mathrm{E}[x_0^2] = 1$, $\mathrm{E}[x_0^3] = 9\pi / 16$, and
$\mathrm{Var}(x_0) = 1 - \pi^2 / 16 > 0$. -/
theorem exists_rayleigh_irs_berryEsseen_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (α β x : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ j : ℕ, ∀ ω : Ω, x j ω = α j ω * β j ω) ∧
      (∀ j : ℕ, IndepFun (α j) (β j) P ∧
        HasLaw (α j) (TauCeti.Probability.chiMeasure 2 (1 / √2)) P ∧
        HasLaw (β j) (TauCeti.Probability.chiMeasure 2 (1 / √2)) P) ∧
      iIndepFun x P ∧ (∀ j : ℕ, IdentDistrib (x j) (x 0) P P) ∧
      Integrable (fun ω ↦ |x 0 ω| ^ 3) P ∧ P[x 0] = Real.pi / 4 ∧
      ∫ ω, (x 0 ω) ^ 2 ∂P = 1 ∧ ∫ ω, (x 0 ω) ^ 3 ∂P = 9 * Real.pi / 16 ∧
      Var[x 0; P] = 1 - Real.pi ^ 2 / 16 ∧ 0 < Var[x 0; P] ∧
      ∫ ω, (x 0 ω - P[x 0]) ^ 3 ∂P =
        centralMomentThreeFormula (P[x 0]) (∫ ω, (x 0 ω) ^ 2 ∂P) (∫ ω, (x 0 ω) ^ 3 ∂P) ∧
      ∫ ω, (x 0 ω - P[x 0]) ^ 3 ∂P ≠
        paperCentralMomentThreeFormula (P[x 0]) (∫ ω, (x 0 ω) ^ 2 ∂P) (∫ ω, (x 0 ω) ^ 3 ∂P) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ Q : ℝ,
        0 < berryEsseenBound 27 (∫ ω, |x 0 ω - P[x 0]| ^ 3 ∂P) (Var[x 0; P]) N ∧
        |P.real {ω | ∑ j ∈ Finset.range N, x j ω ≤ √Q} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            ((√Q - (N : ℝ) * P[x 0]) / (√(Var[x 0; P]) * √(N : ℝ)))| ≤
          berryEsseenBound 27 (∫ ω, |x 0 ω - P[x 0]| ^ 3 ∂P) (Var[x 0; P]) N := by
  let M := mkRayleighIRSModel
  let _ : IsProbabilityMeasure M.P := M.hP
  have hx_int1 : Integrable (M.x 0) M.P := by simpa only [pow_one] using M.hx_int 1
  have hm1_pos : 0 < M.P[M.x 0] := by rw [M.hm1]; positivity
  have hcm_eq : ∫ ω, (M.x 0 ω - M.P[M.x 0]) ^ 3 ∂M.P =
      centralMomentThreeFormula (M.P[M.x 0])
        (∫ ω, (M.x 0 ω) ^ 2 ∂M.P) (∫ ω, (M.x 0 ω) ^ 3 ∂M.P) :=
    integral_sub_mean_pow_three_eq hx_int1 (M.hx_int 2) (M.hx_int 3)
  have hcm_ne : ∫ ω, (M.x 0 ω - M.P[M.x 0]) ^ 3 ∂M.P ≠
      paperCentralMomentThreeFormula (M.P[M.x 0])
        (∫ ω, (M.x 0 ω) ^ 2 ∂M.P) (∫ ω, (M.x 0 ω) ^ 3 ∂M.P) :=
    integral_sub_mean_pow_three_ne_paperCentralMomentThreeFormula
      hx_int1 (M.hx_int 2) (M.hx_int 3) hm1_pos.ne'
  have hρ3_pos : 0 < ∫ ω, |M.x 0 ω - M.P[M.x 0]| ^ 3 ∂M.P := by
    let Y : (ℕ → Bool → ℝ) → ℝ := fun ω ↦ M.x 0 ω - M.P[M.x 0]
    let σ : ℝ := √(Var[M.x 0; M.P])
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr M.hvar_pos
    have hσ_sq : σ ^ 2 = ∫ ω, Y ω ^ 2 ∂M.P :=
      (Real.sq_sqrt M.hvar_pos.le).trans (variance_eq_integral hx_int1.aemeasurable)
    have hY_sq : Integrable (fun ω ↦ Y ω ^ 2) M.P :=
      ((M.hx_int 2).sub ((hx_int1.const_mul (2 * M.P[M.x 0])).sub
        (integrable_const (M.P[M.x 0] ^ 2)))).congr (ae_of_all _ fun ω ↦ by dsimp [Y]; ring)
    have hY_abs3 : Integrable (fun ω ↦ |Y ω| ^ 3) M.P := by
      have hdom : Integrable (fun ω ↦ 4 * (|M.x 0 ω| ^ 3 + |M.P[M.x 0]| ^ 3)) M.P :=
        (M.hx_abs3.add (integrable_const _)).const_mul 4
      refine hdom.mono'
        ((continuous_abs.pow 3).measurable.comp_aemeasurable
          (hx_int1.aemeasurable.sub_const _)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, abs_pow, abs_abs, Y]
      linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub (M.x 0 ω) (M.P[M.x 0])) 3,
        mul_nonneg (by positivity : 0 ≤ 3 * (|M.x 0 ω| + |M.P[M.x 0]|))
          (sq_nonneg (|M.x 0 ω| - |M.P[M.x 0]|))]
    have hmono : ∫ ω, (3 * σ * Y ω ^ 2 - σ ^ 3) ∂M.P ≤ ∫ ω, 2 * |Y ω| ^ 3 ∂M.P :=
      integral_mono ((hY_sq.const_mul (3 * σ)).sub (integrable_const _)) (hY_abs3.const_mul 2)
        fun ω ↦ by
          rw [← sq_abs (Y ω)]
          linarith [mul_nonneg (sq_nonneg (|Y ω| - σ)) (by positivity : 0 ≤ 2 * |Y ω| + σ)]
    rw [integral_sub (hY_sq.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_const_mul, ← hσ_sq] at hmono
    have hσ3_pos : 0 < σ ^ 3 := pow_pos hσ_pos 3
    change 0 < ∫ ω, |Y ω| ^ 3 ∂M.P
    linarith
  refine ⟨ℕ → Bool → ℝ, inferInstance, M.P, M.α, M.β, M.x, M.hP, M.hx_eq,
    fun j ↦ ⟨M.hind_αβ j, M.hα_law j, M.hβ_law j⟩, M.hx_indep, M.hx_ident, M.hx_abs3,
    M.hm1, M.hm2, M.hm3, M.hvar_eq, M.hvar_pos, hcm_eq, hcm_ne, fun N hN Q ↦ ⟨?_, ?_⟩⟩
  · exact berryEsseenBound_pos (by norm_num) hρ3_pos M.hvar_pos hN
  · exact abs_outage_sub_gaussian_cdf_le_berryEsseen
      M.hx_indep M.hx_ident M.hx_abs3 M.hvar_pos hN Q

/-- Joint intended-domain non-vacuity verification for unit-power LOS Rician cascaded IRS channel
amplitudes ($K_1 = K_2 = 1$, $s_1 = s_2 = 1/2$, $\mathrm{E}[\alpha^2] = \mathrm{E}[\beta^2] = 1$,
$\Omega_1 = \Omega_2 = 2$): simultaneously instantiates `integral_rician_product_eq`,
`variance_rician_product_eq`, `variance_rician_product_pos`, `integral_pow_mul_of_hasLaw_rician`,
and the mixed-scale inconsistency `not_exists_omega_matching_paper_rician_mean_and_var_unit_power`
on a genuine product probability space under standard Lean axioms. -/
theorem exists_rician_irs_product_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (α β : Ω → ℝ),
      IsProbabilityMeasure P ∧ IndepFun α β P ∧
      HasLaw α (TauCeti.Probability.noncentralChiMeasure 2 (√(2 : ℝ)).toNNReal (1 / 2)) P ∧
      HasLaw β (TauCeti.Probability.noncentralChiMeasure 2 (√(2 : ℝ)).toNNReal (1 / 2)) P ∧
      ∫ ω, α ω * β ω ∂P = ricianProductMean 1 1 2 2 ∧
      ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P = ricianProductVar 1 1 2 2 ∧
      0 < ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P ∧
      (∀ k : ℕ, ∫ ω, (α ω * β ω) ^ k ∂P = ricianProductMomentFormula 1 1 1 1 k) ∧
      ¬ ∃ Ω₁ Ω₂ : ℝ, 0 < Ω₁ ∧ 0 < Ω₂ ∧
        ricianProductMeanPaper 1 1 Ω₁ Ω₂ = ∫ ω, α ω * β ω ∂P ∧
        ricianProductVar 1 1 Ω₁ Ω₂ =
          ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P := by
  let μ : Measure ℝ :=
    TauCeti.Probability.noncentralChiMeasure 2 (√(2 : ℝ)).toNNReal (1 / 2)
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let P : Measure (Bool → ℝ) := Measure.infinitePi fun _ : Bool ↦ μ
  let α : (Bool → ℝ) → ℝ := fun u ↦ u false
  let β : (Bool → ℝ) → ℝ := fun u ↦ u true
  have hmp (b : Bool) : MeasurePreserving (fun u : Bool → ℝ ↦ u b) P μ :=
    measurePreserving_eval_infinitePi (fun _ : Bool ↦ μ) b
  have hα_law : HasLaw α μ P := ⟨(measurable_pi_apply false).aemeasurable, (hmp false).map_eq⟩
  have hβ_law : HasLaw β μ P := ⟨(measurable_pi_apply true).aemeasurable, (hmp true).map_eq⟩
  have hind : IndepFun α β P :=
    (iIndepFun_infinitePi (P := fun _ : Bool ↦ μ) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)).indepFun (by decide : false ≠ true)
  have hδ : (√(2 * ((1 : ℝ≥0) : ℝ))).toNNReal = (√(2 : ℝ)).toNNReal := by simp
  have hα_law' : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * ((1 : ℝ≥0) : ℝ))).toNNReal (1 / 2)) P := by
    rwa [hδ]
  have hβ_law' : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * ((1 : ℝ≥0) : ℝ))).toNNReal (1 / 2)) P := by
    rwa [hδ]
  have hΩ : (2 * (1 / 2 : ℝ) ^ 2)⁻¹ = 2 := by norm_num
  have hmean : ∫ ω, α ω * β ω ∂P = ricianProductMean 1 1 2 2 := by
    simpa only [NNReal.coe_one, hΩ] using
      integral_rician_product_eq (by norm_num) (by norm_num) hind hα_law' hβ_law'
  have hvar : ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P = ricianProductVar 1 1 2 2 := by
    simpa only [NNReal.coe_one, hΩ] using
      variance_rician_product_eq (by norm_num) (by norm_num) hind hα_law' hβ_law'
  have hvar_pos : 0 < ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P :=
    variance_rician_product_pos (by norm_num) (by norm_num) hind hα_law' hβ_law'
  have hsq_α : ∫ ω, α ω ^ 2 ∂P = 1 := by
    rw [TauCeti.Probability.integral_sq_of_hasLaw_noncentralChiMeasure
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) hα_law]
    have hsq2 : (((√(2 : ℝ)).toNNReal : ℝ≥0) : ℝ) ^ 2 = 2 := by
      change max (√(2 : ℝ)) 0 ^ 2 = 2
      rw [max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two]
    rw [hsq2]
    norm_num
  have hsq_β : ∫ ω, β ω ^ 2 ∂P = 1 := by
    rw [TauCeti.Probability.integral_sq_of_hasLaw_noncentralChiMeasure
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) hβ_law]
    have hsq2 : (((√(2 : ℝ)).toNNReal : ℝ≥0) : ℝ) ^ 2 = 2 := by
      change max (√(2 : ℝ)) 0 ^ 2 = 2
      rw [max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two]
    rw [hsq2]
    norm_num
  have hmom : ∀ k : ℕ, ∫ ω, (α ω * β ω) ^ k ∂P = ricianProductMomentFormula 1 1 1 1 k := fun k ↦ by
    have h := integral_pow_mul_of_hasLaw_rician (by norm_num) (by norm_num) hind hα_law' hβ_law' k
    simpa only [hsq_α, hsq_β, Real.sqrt_one, NNReal.coe_one] using h
  have hno := not_exists_omega_matching_paper_rician_mean_and_var_unit_power hind hα_law' hβ_law'
  exact ⟨Bool → ℝ, inferInstance, P, α, β, inferInstance, hind, hα_law, hβ_law,
    hmean, hvar, hvar_pos, hmom, hno⟩

end Papers.arxiv_2205_08242

end
