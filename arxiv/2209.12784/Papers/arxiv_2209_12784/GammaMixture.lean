module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.Pi
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# Gamma Mixture Weights, Independent Gamma Joint CDF, and High-SNR Asymptotics

This module formalizes the negative-multinomial mixture weights $W_{\mathbf{n}}$ (Eq. (9)),
the degree-$t$ multinomial slice identities and tail geometric series (Eq. (15)), the joint
cumulative distribution function $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ of $K$
independent Gamma random variables (Eq. (10)), the alternating power-series expansion of
$F_{\mathbf{A}_{\mathbf{n}}}$ (Appendix B, Eq. (28)), and the high-SNR asymptotic expansions
and ratio estimates of $F_{\mathbf{A}_{\mathbf{n}}}$ (Section III-C, Lemma 2, Eqs. (17)–(18)
and Appendix B, Eqs. (29)–(31)) from `arXiv:2209.12784v1`.

## Main declarations

- `Papers.«arxiv-2209.12784».corrRatioSum`: the correlation ratio sum
  $\sum_{k=1}^K \frac{\rho^{2(k+\delta-1)}}{1-\rho^{2(k+\delta-1)}}$ appearing in $W_{\mathbf{n}}$.
- `Papers.«arxiv-2209.12784».mixtureWeight`: the negative-multinomial mixture weight
  $W_{\mathbf{n}}$ (Eq. (9)).
- `Papers.«arxiv-2209.12784».sum_mixtureWeight_degree_eq`: exact evaluation of the degree-$t$
  slice $\sum_{n_1+\dots+n_K=t} W_{\mathbf{n}}$ via the multinomial theorem.
- `Papers.«arxiv-2209.12784».tsum_mixtureWeight_eq_one`: normalization
  $\sum_{n_1,\dots,n_K=0}^\infty W_{\mathbf{n}} = 1$ (Eq. (9) and Appendix A).
- `Papers.«arxiv-2209.12784».tsum_tail_degree_mixtureWeight_eq`: exact evaluation of the degree
  tail $\sum_{t=N+1}^\infty \sum_{n_1+\dots+n_K=t} W_{\mathbf{n}}$ (Eq. (15)).
- `Papers.«arxiv-2209.12784».indepGammaJointCdf`: the independent Gamma joint CDF
  $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ (Eq. (10)).
- `Papers.«arxiv-2209.12784».indepGammaJointCdf_eq_measureReal_pi_gammaMeasure`: identification
  of $F_{\mathbf{A}_{\mathbf{n}}}$ with the joint lower orthant probability of the product
  measure of $K$ independent Gamma laws.
- `Papers.«arxiv-2209.12784».indepGammaJointCdf_div_zero_le`: uniform upper bound on the ratio
  $F_{\mathbf{A}_{\mathbf{n}}}(z) / F_{\mathbf{A}_{\mathbf{0}}}(z)$ for high-SNR tail control.
- `Papers.«arxiv-2209.12784».hasSum_lowerIncompleteGamma_nat_add_one`: alternating series
  expansion of $\Upsilon(m+1, x)$ (Gradshteyn & Ryzhik 8.354.1).
- `Papers.«arxiv-2209.12784».indepGammaJointCdf_eq_prod_tsum`: series representation of
  $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ (Appendix B, Eq. (28)).
- `Papers.«arxiv-2209.12784».indepGammaAsympCoeff`: leading high-SNR asymptotic coefficient of
  $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ (Eq. (17)).
- `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_sub_asymp`: high-SNR asymptotic
  expansion of $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ (Lemma 2, Eq. (17) and
  Appendix B, Eq. (29)).
- `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_div_zero_sub_asymp`: high-SNR
  asymptotic expansion of $F_{\mathbf{A}_{\mathbf{n}}}(z) / F_{\mathbf{A}_{\mathbf{0}}}(z)$
  (Appendix B, Eq. (30)).
- `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_div_zero`: general power-law decay
  $F_{\mathbf{A}_{\mathbf{n}}}(z) / F_{\mathbf{A}_{\mathbf{0}}}(z) = o(P_T^{-\kappa})$ for
  $\mathbf{n} \ne \mathbf{0}$ and $\kappa < \sum_{k=1}^K n_k$ (Appendix B, Eq. (31)).
- `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_div_zero_half`: high-SNR decay
  $F_{\mathbf{A}_{\mathbf{n}}}(2^R-1, \dots, 2^R-1) /
  F_{\mathbf{A}_{\mathbf{0}}}(2^R-1, \dots, 2^R-1) = o(P_T^{-0.5})$ for
  $\mathbf{n} \ne \mathbf{0}$ (Lemma 2, Eq. (18)).

## Source correspondence

- `\label{eqn:W_n_def}` (Eq. (9)): `Papers.«arxiv-2209.12784».corrRatioSum`,
  `Papers.«arxiv-2209.12784».mixtureWeight`,
  `Papers.«arxiv-2209.12784».tsum_mixtureWeight_eq_one`
- `\label{eqn:F_ind_snr_CDF}` (Eq. (10)): `Papers.«arxiv-2209.12784».indepGammaJointCdf`,
  `Papers.«arxiv-2209.12784».indepGammaJointCdf_eq_prod_regularizedGamma`,
  `Papers.«arxiv-2209.12784».indepGammaJointCdf_eq_measureReal_pi_gammaMeasure`
- `\label{eqn:trun_err_upp_fur}` (Eq. (15)):
  `Papers.«arxiv-2209.12784».sum_mixtureWeight_degree_eq`,
  `Papers.«arxiv-2209.12784».tsum_tail_degree_mixtureWeight_eq`
- `\label{lem:cdf_An_asym}`, `\label{eqn:lem_cdf_ind_fin_asy}` (Lemma 2, Eq. (17)):
  `Papers.«arxiv-2209.12784».indepGammaAsympCoeff`,
  `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_sub_asymp`
- `\label{eqn:lemma_ratio_two_cdf_ind1}` (Lemma 2, Eq. (18)):
  `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_div_zero_half`
- `\label{app:proof_lemma_2}`, `\label{eqn:F_ind_snr_cdf_fur}` (Appendix B, Eq. (28)):
  `Papers.«arxiv-2209.12784».hasSum_lowerIncompleteGamma_nat_add_one`,
  `Papers.«arxiv-2209.12784».indepGammaJointCdf_eq_prod_tsum`
- `\label{eqn:F_ind_snr_cdf_fur2}` (Appendix B, Eq. (29)):
  `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_sub_asymp`
- `\label{eqn:ratio_two_cdf_ind}` (Appendix B, Eq. (30)):
  `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_div_zero_sub_asymp`
- `\label{eqn:ratio_two_cdf_ind1}` (Appendix B, Eq. (31)):
  `Papers.«arxiv-2209.12784».isLittleO_indepGammaJointCdf_div_zero`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal Interval

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### Section 1: Mixture Weights $W_{\mathbf{n}}$ and Multinomial Slice Sums -/

/-- The correlation ratio sum
$\sum_{k=1}^K \frac{\rho^{2(k+\delta-1)}}{1-\rho^{2(k+\delta-1)}}$ appearing in the
negative-multinomial mixture weights $W_{\mathbf{n}}$ (Eq. (9)). -/
def corrRatioSum (ρ δ : ℝ) (K : ℕ) : ℝ :=
  ∑ k : Fin K,
    ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))

/-- Definitional expansion of `corrRatioSum`. -/
theorem corrRatioSum_def (ρ δ : ℝ) (K : ℕ) :
    corrRatioSum ρ δ K =
      ∑ k : Fin K,
        ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) := by
  rfl

@[simp]
theorem corrRatioSum_zero_right (ρ δ : ℝ) : corrRatioSum ρ δ 0 = 0 := by
  simp [corrRatioSum]

@[simp]
theorem corrRatioSum_zero_left {δ : ℝ} (hδ : 0 < δ) (K : ℕ) : corrRatioSum 0 δ K = 0 := by
  rw [corrRatioSum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have he : 2 * (((k : ℕ) : ℝ) + 1 + δ - 1) ≠ 0 := by
    have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg k
    linarith
  simp [Real.zero_rpow he]

private lemma two_mul_delayExp_pos (k : Fin K) {δ : ℝ} (hδ : 0 < δ) :
    0 < 2 * (((k : ℕ) : ℝ) + 1 + δ - 1) := by
  have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg k
  linarith

private lemma one_sub_rpow_delayExp_pos {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (k : Fin K) :
    0 < 1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) := by
  have hlt : ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) < 1 :=
    Real.rpow_lt_one hρ0 hρ1 (two_mul_delayExp_pos k hδ)
  linarith

private lemma corrRatioTerm_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (k : Fin K) :
    0 ≤ ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) :=
  div_nonneg (Real.rpow_nonneg hρ0 _) (one_sub_rpow_delayExp_pos hρ0 hρ1 hδ k).le

private lemma corrRatioTerm_pos {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (k : Fin K) :
    0 < ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) / (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) :=
  div_pos (Real.rpow_pos_of_pos hρ0 _) (one_sub_rpow_delayExp_pos hρ0.le hρ1 hδ k)

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the correlation ratio sum `corrRatioSum ρ δ K`
is nonnegative. -/
theorem corrRatioSum_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (K : ℕ) :
    0 ≤ corrRatioSum ρ δ K :=
  Finset.sum_nonneg fun k _ ↦ corrRatioTerm_nonneg hρ0 hρ1 hδ k

/-- For $\rho \in [0, 1)$ and $\delta > 0$, $1 + \mathrm{corrRatioSum}(\rho, \delta, K) > 0$. -/
theorem one_add_corrRatioSum_pos {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (K : ℕ) :
    0 < 1 + corrRatioSum ρ δ K := by
  linarith [corrRatioSum_nonneg hρ0 hρ1 hδ K]

/-- The negative-multinomial mixture weight $W_{\mathbf{n}}$ from Eq. (9):
$$W_{\mathbf{n}} = \frac{1}{1 + S} \frac{(\sum_{k=1}^K n_k)!}{\prod_{k=1}^K n_k!}
  \prod_{k=1}^K \left(\frac{\rho^{2(k+\delta-1)} / (1 - \rho^{2(k+\delta-1)})}{1 + S}\right)^{n_k}$$
where $S = \sum_{k=1}^K \frac{\rho^{2(k+\delta-1)}}{1-\rho^{2(k+\delta-1)}}$. -/
def mixtureWeight (ρ δ : ℝ) (n : Fin K → ℕ) : ℝ :=
  (1 / (1 + corrRatioSum ρ δ K)) *
    (((∑ k : Fin K, n k).factorial : ℝ) / (∏ k : Fin K, ((n k).factorial : ℝ))) *
    ∏ k : Fin K,
      ((ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) /
          (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) /
        (1 + corrRatioSum ρ δ K)) ^ (n k)

/-- Definitional expansion of `mixtureWeight`. -/
theorem mixtureWeight_def (ρ δ : ℝ) (n : Fin K → ℕ) :
    mixtureWeight ρ δ n =
      (1 / (1 + corrRatioSum ρ δ K)) *
        (((∑ k : Fin K, n k).factorial : ℝ) / (∏ k : Fin K, ((n k).factorial : ℝ))) *
        ∏ k : Fin K,
          ((ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) /
              (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) /
            (1 + corrRatioSum ρ δ K)) ^ (n k) := by
  rfl

/-- At the zero multi-index $\mathbf{n} = \mathbf{0}$, the mixture weight equals
$W_{\mathbf{0}} = (1 + \mathrm{corrRatioSum}(\rho, \delta, K))^{-1}$. -/
@[simp]
theorem mixtureWeight_zero (ρ δ : ℝ) :
    mixtureWeight ρ δ (0 : Fin K → ℕ) = 1 / (1 + corrRatioSum ρ δ K) := by
  simp [mixtureWeight]

/-- For $\rho \in [0, 1)$ and $\delta > 0$, every mixture weight $W_{\mathbf{n}}$ is
nonnegative. -/
theorem mixtureWeight_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) : 0 ≤ mixtureWeight ρ δ n := by
  rw [mixtureWeight_def]
  have h1 : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
  refine Finset.prod_nonneg fun k _ ↦ pow_nonneg ?_ _
  exact div_nonneg (corrRatioTerm_nonneg hρ0 hρ1 hδ k) h1.le

/-- For $\rho \in (0, 1)$ and $\delta > 0$, every mixture weight $W_{\mathbf{n}}$ is strictly
positive. -/
theorem mixtureWeight_pos {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) : 0 < mixtureWeight ρ δ n := by
  rw [mixtureWeight_def]
  have h1 : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0.le hρ1 hδ K
  have hfac : 0 < ((∑ k : Fin K, n k).factorial : ℝ) / (∏ k : Fin K, ((n k).factorial : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine mul_pos (mul_pos (div_pos one_pos h1) hfac) ?_
  refine Finset.prod_pos fun k _ ↦ pow_pos ?_ _
  exact div_pos (corrRatioTerm_pos hρ0 hρ1 hδ k) h1

private lemma factorial_sum_div_prod_factorial_eq_multinomial (n : Fin K → ℕ) :
    (((∑ k : Fin K, n k).factorial : ℝ) / (∏ k : Fin K, ((n k).factorial : ℝ))) =
      (Nat.multinomial Finset.univ n : ℝ) := by
  have hspec :
      ((∏ i ∈ (Finset.univ : Finset (Fin K)), (n i).factorial : ℕ) : ℝ) *
        (Nat.multinomial Finset.univ n : ℝ) =
      ((∑ i ∈ (Finset.univ : Finset (Fin K)), n i).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ n
  have hprod_ne : (∏ k : Fin K, ((n k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hprod_ne, mul_comm]
  simpa using hspec.symm

/-- Exact evaluation of the degree-$t$ slice sum of the mixture weights $W_{\mathbf{n}}$ via the
multinomial theorem (used in Eq. (15)):
$$\sum_{n_1+\dots+n_K=t} W_{\mathbf{n}}
  = \frac{1}{1 + S} \left(\frac{S}{1 + S}\right)^t.$$ -/
theorem sum_mixtureWeight_degree_eq (ρ δ : ℝ) (t : ℕ) :
    ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t, mixtureWeight ρ δ n =
      (1 / (1 + corrRatioSum ρ δ K)) *
        (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) ^ t := by
  let f : Fin K → ℝ := fun k ↦
    (ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) /
        (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) /
      (1 + corrRatioSum ρ δ K)
  have hrewrite : ∀ n : Fin K → ℕ,
      mixtureWeight ρ δ n =
        (1 / (1 + corrRatioSum ρ δ K)) *
          ((Nat.multinomial Finset.univ n : ℝ) * ∏ k : Fin K, f k ^ n k) := by
    intro n
    rw [mixtureWeight_def, factorial_sum_div_prod_factorial_eq_multinomial, mul_assoc]
  simp_rw [hrewrite, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ f t]
  congr 1
  rw [← Finset.sum_div, corrRatioSum_def]

/-- The degree-$t$ geometric series for `mixtureWeight` converges to $1$ for $\rho \in [0, 1)$
and $\delta > 0$. -/
private lemma hasSum_degree_mixtureWeight {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    HasSum
      (fun t : ℕ ↦ ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t, mixtureWeight ρ δ n)
      1 := by
  simp_rw [sum_mixtureWeight_degree_eq]
  have hS : 0 ≤ corrRatioSum ρ δ K := corrRatioSum_nonneg hρ0 hρ1 hδ K
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  have hq0 : 0 ≤ corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K) := div_nonneg hS h1S.le
  have hq1 : corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K) < 1 := by
    rw [div_lt_one h1S]
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 / (1 + corrRatioSum ρ δ K))
  convert hgeom using 1
  have hsub : 1 - corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K) =
      1 / (1 + corrRatioSum ρ δ K) := by
    field_simp [h1S.ne']
    ring
  rw [hsub, one_div, inv_inv, inv_mul_cancel₀ h1S.ne']

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the multi-indexed family of mixture weights
$W_{\mathbf{n}}$ is summable over $\mathbf{n} \in \mathbb{N}^K$. -/
theorem summable_mixtureWeight {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    Summable (mixtureWeight ρ δ : (Fin K → ℕ) → ℝ) := by
  let s : ℕ → Set (Fin K → ℕ) :=
    fun t ↦ ↑(Finset.piAntidiag (Finset.univ : Finset (Fin K)) t)
  have hs : ∀ n : Fin K → ℕ, ∃! t : ℕ, n ∈ s t := fun n ↦
    ⟨∑ k : Fin K, n k, by simp [s], fun t ht ↦ by simpa [s, eq_comm] using ht⟩
  rw [summable_partition (fun n ↦ mixtureWeight_nonneg hρ0 hρ1 hδ n) hs]
  refine ⟨fun t ↦ (hasSum_fintype _).summable, ?_⟩
  have htsum : ∀ t : ℕ,
      (∑' n : s t, mixtureWeight ρ δ (n : Fin K → ℕ)) =
        ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t, mixtureWeight ρ δ n := by
    intro t
    rw [tsum_fintype, Finset.sum_finset_coe]
  simp_rw [htsum]
  exact (hasSum_degree_mixtureWeight (K := K) hρ0 hρ1 hδ).summable

/-- For $\rho \in [0, 1)$ and $\delta > 0$, the mixture weights $W_{\mathbf{n}}$ sum to $1$
over $\mathbf{n} \in \mathbb{N}^K$ (Eq. (9) and Appendix A). -/
theorem hasSum_mixtureWeight {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    HasSum (mixtureWeight ρ δ : (Fin K → ℕ) → ℝ) 1 := by
  let s : ℕ → Set (Fin K → ℕ) :=
    fun t ↦ ↑(Finset.piAntidiag (Finset.univ : Finset (Fin K)) t)
  have hs : ∀ n : Fin K → ℕ, ∃! t : ℕ, n ∈ s t := fun n ↦
    ⟨∑ k : Fin K, n k, by simp [s], fun t ht ↦ by simpa [s, eq_comm] using ht⟩
  rw [← (Set.sigmaEquiv s hs).hasSum_iff]
  refine HasSum.sigma_of_hasSum (hasSum_degree_mixtureWeight (K := K) hρ0 hρ1 hδ)
    (g := fun t ↦ ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t, mixtureWeight ρ δ n)
    (fun t ↦ ?_) ?_
  · have hsum := hasSum_fintype (fun n : s t ↦ mixtureWeight ρ δ (n : Fin K → ℕ))
    rwa [Finset.sum_finset_coe] at hsum
  · exact (Set.sigmaEquiv s hs).summable_iff.mpr (summable_mixtureWeight hρ0 hρ1 hδ)

/-- Normalization of the mixture weights:
$\sum_{n_1, \dots, n_K = 0}^\infty W_{\mathbf{n}} = 1$ (Eq. (9) and Appendix A). -/
@[simp]
theorem tsum_mixtureWeight_eq_one {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    (∑' n : Fin K → ℕ, mixtureWeight ρ δ n) = 1 :=
  (hasSum_mixtureWeight hρ0 hρ1 hδ).tsum_eq

/-- Exact evaluation of the degree tail of the mixture weights (Eq. (15)):
$$\sum_{t=N+1}^\infty \sum_{n_1+\dots+n_K=t} W_{\mathbf{n}}
  = \left(\frac{\mathrm{corrRatioSum}(\rho, \delta, K)}
      {1 + \mathrm{corrRatioSum}(\rho, \delta, K)}\right)^{N+1}.$$ -/
theorem tsum_tail_degree_mixtureWeight_eq {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (N : ℕ) :
    (∑' t : ℕ,
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (t + (N + 1)),
        mixtureWeight ρ δ n) =
      (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) ^ (N + 1) := by
  let q : ℝ := corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)
  have hS : 0 ≤ corrRatioSum ρ δ K := corrRatioSum_nonneg hρ0 hρ1 hδ K
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  have hq0 : 0 ≤ q := div_nonneg hS h1S.le
  have hq1 : q < 1 := by
    rw [div_lt_one h1S]
    linarith
  have hterm : ∀ t : ℕ,
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (t + (N + 1)),
        mixtureWeight ρ δ n =
        ((1 / (1 + corrRatioSum ρ δ K)) * q ^ (N + 1)) * q ^ t := by
    intro t
    rw [sum_mixtureWeight_degree_eq, pow_add]
    ring
  simp_rw [hterm]
  have hgeom := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left
    ((1 / (1 + corrRatioSum ρ δ K)) * q ^ (N + 1))).tsum_eq
  rw [hgeom]
  have hsub : 1 - q = 1 / (1 + corrRatioSum ρ δ K) := by
    dsimp [q]
    field_simp [h1S.ne']
    ring
  rw [hsub, one_div, inv_inv, mul_right_comm, inv_mul_cancel₀ h1S.ne', one_mul]

/-! ### Section 2: Independent Gamma Joint CDF $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ -/

/-- The joint cumulative distribution function $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ of
$K$ independent Gamma random variables with parameters
$(n_k + 1, P_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)}))$ from Eq. (10):
$$F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)
  = \prod_{k=1}^K \frac{\Upsilon\left(n_k + 1,
      \frac{z_k}{P_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)}{n_k!}.$$ -/
def indepGammaJointCdf (ρ δ : ℝ) (P σ : Fin K → ℝ) (n : Fin K → ℕ) (z : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K,
    TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1)
      (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) /
      ((n k).factorial : ℝ)

/-- Definitional expansion of `indepGammaJointCdf`. -/
theorem indepGammaJointCdf_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (n : Fin K → ℕ) (z : Fin K → ℝ) :
    indepGammaJointCdf ρ δ P σ n z =
      ∏ k : Fin K,
        TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1)
          (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) /
          ((n k).factorial : ℝ) := by
  rfl

/-- Expression of $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ as a product of regularized
lower incomplete Gamma functions $P(n_k + 1, \cdot)$. -/
theorem indepGammaJointCdf_eq_prod_regularizedGamma (ρ δ : ℝ) (P σ : Fin K → ℝ)
    (n : Fin K → ℕ) (z : Fin K → ℝ) :
    indepGammaJointCdf ρ δ P σ n z =
      ∏ k : Fin K,
        TauCeti.regularizedGamma ((n k : ℝ) + 1)
          (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
  rw [indepGammaJointCdf_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_nat_eq_factorial]

private lemma scaleDenom_pos {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (k : Fin K) :
    0 < P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) :=
  mul_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k))) (one_sub_rpow_delayExp_pos hρ0 hρ1 hδ k)

/-- Measure-theoretic identification of $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ with the
joint lower orthant probability $\mathbb{P}(A_{n,1} \le z_1, \dots, A_{n,K} \le z_K)$ under the
product measure of $K$ independent Gamma laws with shapes $n_k + 1$ and rates
$(P_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)}))^{-1}$ (Theorem 1, Eq. (10)). -/
theorem indepGammaJointCdf_eq_measureReal_pi_gammaMeasure {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) (z : Fin K → ℝ) :
    indepGammaJointCdf ρ δ P σ n z =
      (Measure.pi (fun k : Fin K ↦
        gammaMeasure ((n k : ℝ) + 1)
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))⁻¹)).real
        (Set.pi Set.univ (fun k ↦ Set.Iic (z k))) := by
  let a : Fin K → ℝ := fun k ↦ (n k : ℝ) + 1
  let r : Fin K → ℝ := fun k ↦
    (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))⁻¹
  have ha : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; positivity
  have hr : ∀ k, 0 < r k := fun k ↦ inv_pos.mpr (scaleDenom_pos hP hσ hρ0 hρ1 hδ k)
  let _ (k : Fin K) : IsProbabilityMeasure (gammaMeasure (a k) (r k)) :=
    isProbabilityMeasure_gammaMeasure (ha k) (hr k)
  rw [indepGammaJointCdf_eq_prod_regularizedGamma, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← measureReal_def, TauCeti.Probability.measureReal_Iic_gammaMeasure (ha k) (hr k) (z k)]
  dsimp [a, r]
  rw [inv_mul_eq_div]

/-- The independent Gamma joint CDF $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ is always
nonnegative. -/
theorem indepGammaJointCdf_nonneg (ρ δ : ℝ) (P σ : Fin K → ℝ) (n : Fin K → ℕ) (z : Fin K → ℝ) :
    0 ≤ indepGammaJointCdf ρ δ P σ n z := by
  rw [indepGammaJointCdf_eq_prod_regularizedGamma]
  exact Finset.prod_nonneg fun k _ ↦ TauCeti.regularizedGamma_nonneg _ _

/-- The independent Gamma joint CDF $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ is at most $1$
(used in Section III-B, Eq. (15)). -/
theorem indepGammaJointCdf_le_one (ρ δ : ℝ) (P σ : Fin K → ℝ) (n : Fin K → ℕ) (z : Fin K → ℝ) :
    indepGammaJointCdf ρ δ P σ n z ≤ 1 := by
  rw [indepGammaJointCdf_eq_prod_regularizedGamma]
  exact Finset.prod_le_one₀ (fun k _ ↦ TauCeti.regularizedGamma_nonneg _ _)
    (fun k _ ↦ TauCeti.regularizedGamma_le_one _ _)

/-- For positive powers $P_k > 0$, nonzero $\sigma_k$, $\rho \in [0, 1)$, $\delta > 0$, and
positive thresholds $z_k > 0$, $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K) > 0$. -/
theorem indepGammaJointCdf_pos {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) :
    0 < indepGammaJointCdf ρ δ P σ n z := by
  rw [indepGammaJointCdf_eq_prod_regularizedGamma]
  refine Finset.prod_pos fun k _ ↦ TauCeti.regularizedGamma_pos (by positivity) ?_
  exact div_pos (hz k) (scaleDenom_pos hP hσ hρ0 hρ1 hδ k)

/-- Closed-form exponential expression for $F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)$ at the
zero multi-index $\mathbf{n} = \mathbf{0}$ for $z_k \ge 0$:
$$F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)
  = \prod_{k=1}^K
    \left(1 - \exp\left(-\frac{z_k}{P_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)\right).$$ -/
theorem indepGammaJointCdf_zero {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    indepGammaJointCdf ρ δ P σ 0 z =
      ∏ k : Fin K,
        (1 - Real.exp
          (-(z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))))) := by
  rw [indepGammaJointCdf_eq_prod_regularizedGamma]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hx : 0 ≤ z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) :=
    div_nonneg (hz k) (scaleDenom_pos hP hσ hρ0 hρ1 hδ k).le
  simpa using TauCeti.regularizedGamma_one hx

/-- As the common threshold $z_0 \to \infty$, the independent Gamma joint CDF
$F_{\mathbf{A}_{\mathbf{n}}}(z_0, \dots, z_0)$ converges to $1$ (Appendix A). -/
theorem tendsto_indepGammaJointCdf_atTop {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (n : Fin K → ℕ) :
    Tendsto (fun z₀ : ℝ ↦ indepGammaJointCdf ρ δ P σ n (fun _ ↦ z₀)) atTop (𝓝 1) := by
  simp_rw [indepGammaJointCdf_eq_prod_regularizedGamma]
  have h1 : (1 : ℝ) = ∏ _k ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by simp
  conv_rhs => rw [h1]
  refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
  have hshape : 0 < (n k : ℝ) + 1 := by positivity
  have hdenom : 0 < P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) :=
    scaleDenom_pos hP hσ hρ0 hρ1 hδ k
  exact (TauCeti.tendsto_regularizedGamma_atTop hshape).comp (tendsto_id.atTop_div_const hdenom)

/-- For $m \in \mathbb{N}$ and $x \ge 0$, the lower incomplete Gamma function satisfies
$\Upsilon(m + 1, x) = \int_0^x t^m e^{-t} \, dt$. -/
theorem lowerIncompleteGamma_nat_add_one_eq_integral (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x =
      ∫ t in (0 : ℝ)..x, t ^ m * Real.exp (-t) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- Pointwise integral upper bound $\Upsilon(m + 1, x) \le x^m \Upsilon(1, x)$ for
$m \in \mathbb{N}$ and $x \ge 0$. -/
theorem lowerIncompleteGamma_nat_add_one_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x ≤
      x ^ m * TauCeti.lowerIncompleteGamma 1 x := by
  have h0 : TauCeti.lowerIncompleteGamma 1 x =
      ∫ t in (0 : ℝ)..x, Real.exp (-t) := by
    simpa using lowerIncompleteGamma_nat_add_one_eq_integral 0 hx
  rw [lowerIncompleteGamma_nat_add_one_eq_integral m hx, h0,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx ?_ ?_ fun t ht ↦ ?_
  · exact ((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x
  · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 m) (Real.exp_pos _).le

/-- Normalized incomplete Gamma ratio bound
$\Upsilon(m + 1, x) / m! \le x^m \Upsilon(1, x)$ for $m \in \mathbb{N}$ and $x \ge 0$. -/
theorem lowerIncompleteGamma_nat_add_one_div_factorial_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) ≤
      x ^ m * TauCeti.lowerIncompleteGamma 1 x := by
  have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
  have hnonneg : 0 ≤ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x :=
    TauCeti.lowerIncompleteGamma_nonneg _ _
  calc TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)
      ≤ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / 1 :=
        div_le_div_of_nonneg_left hnonneg zero_lt_one hfac
    _ = TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x := div_one _
    _ ≤ x ^ m * TauCeti.lowerIncompleteGamma 1 x :=
        lowerIncompleteGamma_nat_add_one_le m hx

/-- Uniform upper bound on the CDF ratio
$F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K) / F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)$
for all multi-indices $\mathbf{n} \in \mathbb{N}^K$ and positive thresholds $z_k > 0$:
$$\frac{F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)}
    {F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)}
  \le \prod_{k=1}^K \left(\frac{z_k}{P_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)^{n_k}.$$ -/
theorem indepGammaJointCdf_div_zero_le {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) :
    indepGammaJointCdf ρ δ P σ n z / indepGammaJointCdf ρ δ P σ 0 z ≤
      ∏ k : Fin K,
        (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^ (n k) := by
  rw [indepGammaJointCdf_def, indepGammaJointCdf_def, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · exact div_nonneg
      (div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (by positivity))
      (div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (by positivity))
  · simp only [Pi.zero_apply, CharP.cast_eq_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      div_one]
    have hx : 0 < z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) :=
      div_pos (hz k) (scaleDenom_pos hP hσ hρ0 hρ1 hδ k)
    have hγ1 : 0 < TauCeti.lowerIncompleteGamma 1
        (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) := by
      simpa [TauCeti.regularizedGamma_eq_div] using TauCeti.regularizedGamma_pos zero_lt_one hx
    rw [div_le_iff₀ hγ1]
    exact lowerIncompleteGamma_nat_add_one_div_factorial_le (n k) hx.le

/-! ### Section 3: Lemma 2 and Appendix B High-SNR Asymptotics -/

/-- Alternating series expansion of the lower incomplete Gamma function $\Upsilon(m + 1, x)$
for $m \in \mathbb{N}$ and $x \ge 0$ (Gradshteyn & Ryzhik 8.354.1, used in Appendix B, Eq. (28)):
$$\Upsilon(m + 1, x) = \sum_{j=0}^\infty \frac{(-1)^j x^{m + j + 1}}{j! (m + j + 1)}.$$ -/
theorem hasSum_lowerIncompleteGamma_nat_add_one (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℝ) ^ j * x ^ (m + j + 1) / ((j.factorial : ℝ) * ((m : ℝ) + (j : ℝ) + 1)))
      (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hasSum_zero]
  have ha_re : (0 : ℝ) < ((m : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have ha_ne : ∀ k : ℕ, ((m : ℂ) + 1) ≠ -(k : ℂ) := by
    intro k h
    have := congr_arg Complex.re h
    simp at this
    linarith
  have hGamma_ne : Complex.Gamma ((m : ℂ) + 1) ≠ 0 := by
    rw [Complex.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hint_c := Complex.tricomiIncompleteGamma_eq_integral ha_re (x : ℂ)
  have hsum_c := Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha_ne (x : ℂ)
  rw [hint_c] at hsum_c
  have hsum_mul := hsum_c.mul_left ((x : ℂ) ^ (m + 1) * Complex.Gamma ((m : ℂ) + 1))
  have hre := Complex.reCLM.hasSum hsum_mul
  have hlhs :
      (fun j : ℕ ↦
        Complex.reCLM ((x : ℂ) ^ (m + 1) * Complex.Gamma ((m : ℂ) + 1) *
          ((Complex.Gamma ((m : ℂ) + 1))⁻¹ *
            ((-(x : ℂ)) ^ j / ((j.factorial : ℂ) * ((m : ℂ) + 1 + j)))))) =
        fun j : ℕ ↦ (-1 : ℝ) ^ j * x ^ (m + j + 1) / ((j.factorial : ℝ) * ((m : ℝ) + j + 1)) := by
    ext j
    have h1 :
        (x : ℂ) ^ (m + 1) * Complex.Gamma ((m : ℂ) + 1) *
          ((Complex.Gamma ((m : ℂ) + 1))⁻¹ *
            ((-(x : ℂ)) ^ j / ((j.factorial : ℂ) * ((m : ℂ) + 1 + j)))) =
          (((-1 : ℝ) ^ j * x ^ (m + j + 1) / ((j.factorial : ℝ) * ((m : ℝ) + j + 1)) : ℝ) : ℂ) := by
      rw [mul_assoc, ← mul_assoc (Complex.Gamma _), mul_inv_cancel₀ hGamma_ne, one_mul]
      push_cast
      rw [neg_eq_neg_one_mul (x : ℂ), mul_pow, pow_add]
      ring
    rw [h1, Complex.reCLM_apply, Complex.ofReal_re]
  have hrhs :
      Complex.reCLM (((x : ℂ) ^ (m + 1) * Complex.Gamma ((m : ℂ) + 1)) *
        ((Complex.Gamma ((m : ℂ) + 1))⁻¹ *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (((m : ℂ) + 1) - 1) * Complex.exp (-((x : ℂ) * t)))) =
        TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x := by
    have hcancel :
        (x : ℂ) ^ (m + 1) * Complex.Gamma ((m : ℂ) + 1) *
          ((Complex.Gamma ((m : ℂ) + 1))⁻¹ *
            ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (((m : ℂ) + 1) - 1) * Complex.exp (-((x : ℂ) * t))) =
          (x : ℂ) ^ (m + 1) *
            ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (m : ℕ) * Complex.exp (-((x : ℂ) * t)) := by
      rw [mul_assoc, ← mul_assoc (Complex.Gamma _), mul_inv_cancel₀ hGamma_ne, one_mul]
      congr 2
      ext t
      simp [add_sub_cancel_right]
    rw [hcancel]
    have hreal_int :
        (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (m : ℕ) * Complex.exp (-((x : ℂ) * t))) =
          ((∫ t in (0 : ℝ)..1, t ^ m * Real.exp (-(x * t)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      push_cast
      rfl
    rw [hreal_int, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.reCLM_apply,
      Complex.ofReal_re]
    have hsubst := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := x)
      (fun u : ℝ ↦ u ^ m * Real.exp (-u)) hx_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsubst
    have hsplit :
        (∫ t in (0 : ℝ)..1, (x * t) ^ m * Real.exp (-(x * t))) =
          x ^ m * ∫ t in (0 : ℝ)..1, t ^ m * Real.exp (-(x * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [mul_pow, mul_assoc]
    rw [hsplit] at hsubst
    have hfinal :
        x ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ m * Real.exp (-(x * t)) =
          ∫ u in (0 : ℝ)..x, u ^ m * Real.exp (-u) := by
      calc x ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ m * Real.exp (-(x * t))
          = x * (x ^ m * ∫ t in (0 : ℝ)..1, t ^ m * Real.exp (-(x * t))) := by
              rw [pow_succ', mul_assoc]
        _ = x * (x⁻¹ * ∫ u in (0 : ℝ)..x, u ^ m * Real.exp (-u)) := by rw [hsubst]
        _ = ∫ u in (0 : ℝ)..x, u ^ m * Real.exp (-u) := by
              rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
    rw [hfinal, lowerIncompleteGamma_nat_add_one_eq_integral m hx_pos.le]
  rwa [hlhs, hrhs] at hre

/-- Series expansion of $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ under $P_k = p_k P_T$
(Appendix B, Eq. (28)):
$$F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)
  = \prod_{k=1}^K \frac{1}{n_k!} \sum_{m_k=0}^\infty
    \frac{(-1)^{m_k}
        \left(\frac{z_k}{p_k P_T \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)^{n_k + m_k + 1}}
      {m_k! (n_k + m_k + 1)}.$$ -/
theorem indepGammaJointCdf_eq_prod_tsum {ρ δ P_T : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hPT : 0 < P_T) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (n : Fin K → ℕ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ n z =
      ∏ k : Fin K,
        (1 / ((n k).factorial : ℝ)) *
          ∑' m_k : ℕ,
            (-1 : ℝ) ^ m_k *
              (z k / (p k * P_T * (σ k) ^ 2 *
                (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^ (n k + m_k + 1) /
              ((m_k.factorial : ℝ) * ((n k : ℝ) + (m_k : ℝ) + 1)) := by
  rw [indepGammaJointCdf_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hP : ∀ j, 0 < p j * P_T := fun j ↦ mul_pos (hp j) hPT
  have hx : 0 ≤ z k / (p k * P_T * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) :=
    div_nonneg (hz k) (scaleDenom_pos hP hσ hρ0 hρ1 hδ k).le
  rw [← (hasSum_lowerIncompleteGamma_nat_add_one (n k) hx).tsum_eq, div_eq_inv_mul, one_div]

/-- Small-argument limit of the normalized lower incomplete Gamma function:
$$\lim_{x \to 0^+} \frac{\Upsilon(m + 1, x) / m!}{x^{m + 1}} = \frac{1}{m! (m + 1)}.$$ -/
theorem tendsto_lowerIncompleteGamma_div_factorial_div_pow (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ)) / (x ^ (m + 1)))
      (𝓝[>] 0) (𝓝 (1 / ((m.factorial : ℝ) * ((m : ℝ) + 1)))) := by
  have hmain :
      Tendsto (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (x ^ (m + 1)))
        (𝓝[>] 0) (𝓝 (1 / ((m : ℝ) + 1))) := by
    have hlow : ∀ x : ℝ, 0 < x →
        Real.exp (-x) * (1 / ((m : ℝ) + 1)) ≤
          TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (x ^ (m + 1)) := by
      intro x hx
      have hpow_pos : 0 < x ^ (m + 1) := pow_pos hx (m + 1)
      rw [le_div_iff₀ hpow_pos, lowerIncompleteGamma_nat_add_one_eq_integral m hx.le]
      have hint : (∫ t in (0 : ℝ)..x, Real.exp (-x) * t ^ m) =
          Real.exp (-x) * (1 / ((m : ℝ) + 1)) * x ^ (m + 1) := by
        rw [intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero m), sub_zero]
        ring
      rw [← hint]
      refine intervalIntegral.integral_mono_on hx.le
        ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 x)
        (((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x)
        fun t ht ↦ ?_
      rw [mul_comm (Real.exp (-x))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg ht.1 m)
      linarith [ht.2]
    have hhigh : ∀ x : ℝ, 0 < x →
        TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (x ^ (m + 1)) ≤
          1 / ((m : ℝ) + 1) := by
      intro x hx
      have hpow_pos : 0 < x ^ (m + 1) := pow_pos hx (m + 1)
      rw [div_le_iff₀ hpow_pos, lowerIncompleteGamma_nat_add_one_eq_integral m hx.le]
      have hint : (∫ t in (0 : ℝ)..x, t ^ m) = 1 / ((m : ℝ) + 1) * x ^ (m + 1) := by
        rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
        ring
      rw [← hint]
      refine intervalIntegral.integral_mono_on hx.le
        (((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x)
        ((continuous_pow m).intervalIntegrable 0 x)
        fun t ht ↦ ?_
      refine mul_le_of_le_one_right (pow_nonneg ht.1 m) ?_
      exact Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hlim_low :
        Tendsto (fun x : ℝ ↦ Real.exp (-x) * (1 / ((m : ℝ) + 1)))
          (𝓝[>] 0) (𝓝 (1 / ((m : ℝ) + 1))) := by
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x) * (1 / ((m : ℝ) + 1))) := by fun_prop
      have hten :
          Tendsto (fun x : ℝ ↦ Real.exp (-x) * (1 / ((m : ℝ) + 1)))
            (𝓝 (0 : ℝ)) (𝓝 (Real.exp (-(0 : ℝ)) * (1 / ((m : ℝ) + 1)))) :=
        hcont.continuousAt.tendsto
      rw [neg_zero, Real.exp_zero, one_mul] at hten
      exact hten.mono_left inf_le_left
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using hlow x hx
    · filter_upwards [self_mem_nhdsWithin] with x hx using hhigh x hx
  have hdiv := hmain.div_const (m.factorial : ℝ)
  simpa only [div_right_comm _ (m.factorial : ℝ), div_div,
    mul_comm ((m : ℝ) + 1) (m.factorial : ℝ)] using hdiv

/-- Leading high-SNR asymptotic coefficient of $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$
under $P_k = p_k P_T$ (Section III-C, Lemma 2, Eq. (17)):
$$\prod_{k=1}^K
  \frac{\left(\frac{z_k}{p_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)^{n_k + 1}}
    {n_k! (n_k + 1)}.$$ -/
def indepGammaAsympCoeff (ρ δ : ℝ) (p σ : Fin K → ℝ) (n : Fin K → ℕ) (z : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K,
    (z k / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^ (n k + 1) /
      (((n k).factorial : ℝ) * ((n k : ℝ) + 1))

/-- Definitional expansion of `indepGammaAsympCoeff`. -/
theorem indepGammaAsympCoeff_def (ρ δ : ℝ) (p σ : Fin K → ℝ) (n : Fin K → ℕ) (z : Fin K → ℝ) :
    indepGammaAsympCoeff ρ δ p σ n z =
      ∏ k : Fin K,
        (z k / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^ (n k + 1) /
          (((n k).factorial : ℝ) * ((n k : ℝ) + 1)) := by
  rfl

private lemma tendsto_const_div_atTop_nhdsWithin_Ioi {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P_T : ℝ ↦ c / P_T) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using tendsto_const_nhds.div_atTop tendsto_id
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    exact div_pos hc hPT

private lemma tendsto_scaled_lowerIncompleteGamma_atTop (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto
      (fun P_T : ℝ ↦
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (c / P_T) / (m.factorial : ℝ)) *
          P_T ^ (m + 1))
      atTop (𝓝 (c ^ (m + 1) / ((m.factorial : ℝ) * ((m : ℝ) + 1)))) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hcomp := (tendsto_lowerIncompleteGamma_div_factorial_div_pow m).comp
    (tendsto_const_div_atTop_nhdsWithin_Ioi hc)
  have hmul := hcomp.mul_const (c ^ (m + 1))
  rw [one_div_mul_eq_div] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  dsimp [Function.comp]
  have hc_ne : c ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hc.ne'
  have hPT_ne : P_T ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hPT.ne'
  rw [div_pow, div_div_eq_mul_div, div_mul_cancel₀ _ hc_ne]

private lemma rpow_neg_sum_eq_inv_prod_pow {P_T : ℝ} (hPT : 0 < P_T) (f : Fin K → ℕ) :
    P_T ^ (-(∑ k : Fin K, (f k : ℝ))) = (∏ k : Fin K, P_T ^ (f k))⁻¹ := by
  rw [Real.rpow_neg hPT.le, ← Nat.cast_sum, Real.rpow_natCast, Finset.prod_pow_eq_pow_sum]

/-- **Lemma 2, part 1 (Eq. (17) and Appendix B, Eq. (29))**: High-SNR asymptotic expansion of
$F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ under $P_k = p_k P_T$ as $P_T \to \infty$:
$$F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)
  = P_T^{-\sum_{k=1}^K (n_k + 1)} \prod_{k=1}^K
    \frac{\left(\frac{z_k}{p_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)^{n_k + 1}}
      {n_k! (n_k + 1)}
  + o\left(P_T^{-\sum_{k=1}^K (n_k + 1)}\right).$$ -/
theorem isLittleO_indepGammaJointCdf_sub_asymp {ρ δ : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ n z -
          P_T ^ (-(∑ k : Fin K, ((n k : ℝ) + 1))) * indepGammaAsympCoeff ρ δ p σ n z)
      (fun P_T : ℝ ↦ P_T ^ (-(∑ k : Fin K, ((n k : ℝ) + 1)))) := by
  let c : Fin K → ℝ := fun k ↦
    z k / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))
  have hc : ∀ k, 0 ≤ c k := fun k ↦ div_nonneg (hz k) (scaleDenom_pos hp hσ hρ0 hρ1 hδ k).le
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hprod :
        Tendsto
          (fun P_T : ℝ ↦
            ∏ k : Fin K,
              (TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1) (c k / P_T) / ((n k).factorial : ℝ)) *
                P_T ^ (n k + 1))
          atTop (𝓝 (indepGammaAsympCoeff ρ δ p σ n z)) := by
      rw [indepGammaAsympCoeff_def]
      exact tendsto_finsetProd Finset.univ fun k _ ↦
        tendsto_scaled_lowerIncompleteGamma_atTop (n k) (hc k)
    have hsub := hprod.sub_const (indepGammaAsympCoeff ρ δ p σ n z)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    have hpow : P_T ^ (-(∑ k : Fin K, ((n k : ℝ) + 1))) =
        (∏ k : Fin K, P_T ^ (n k + 1))⁻¹ := by
      simpa using rpow_neg_sum_eq_inv_prod_pow hPT (fun k ↦ n k + 1)
    have hpow_ne : P_T ^ (-(∑ k : Fin K, ((n k : ℝ) + 1))) ≠ 0 :=
      (Real.rpow_pos_of_pos hPT _).ne'
    rw [sub_div, mul_div_cancel_left₀ _ hpow_ne]
    congr 1
    rw [hpow, div_inv_eq_mul, indepGammaJointCdf_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 3
    dsimp [c]
    rw [div_div]
    ring_nf
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT hzero
    exact absurd hzero (Real.rpow_pos_of_pos hPT _).ne'

/-- **Appendix B, Eq. (30)**: High-SNR asymptotic expansion of the CDF ratio
$F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K) / F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)$
under $P_k = p_k P_T$ as $P_T \to \infty$:
$$\frac{F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)}
    {F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)}
  = P_T^{-\sum_{k=1}^K n_k} \prod_{k=1}^K
    \frac{\left(\frac{z_k}{p_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}\right)^{n_k}}
      {n_k! (n_k + 1)}
  + o\left(P_T^{-\sum_{k=1}^K n_k}\right).$$ -/
theorem isLittleO_indepGammaJointCdf_div_zero_sub_asymp {ρ δ : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ n z /
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ 0 z -
          P_T ^ (-(∑ k : Fin K, (n k : ℝ))) *
            ∏ k : Fin K,
              (z k / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^ (n k) /
                (((n k).factorial : ℝ) * ((n k : ℝ) + 1)))
      (fun P_T : ℝ ↦ P_T ^ (-(∑ k : Fin K, (n k : ℝ)))) := by
  let c : Fin K → ℝ := fun k ↦
    z k / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))
  let L : ℝ := ∏ k : Fin K, (c k) ^ (n k) / (((n k).factorial : ℝ) * ((n k : ℝ) + 1))
  have hc : ∀ k, 0 < c k := fun k ↦ div_pos (hz k) (scaleDenom_pos hp hσ hρ0 hρ1 hδ k)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hprod :
        Tendsto
          (fun P_T : ℝ ↦
            ∏ k : Fin K,
              (((TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1) (c k / P_T) /
                  ((n k).factorial : ℝ)) * P_T ^ (n k + 1)) /
                ((TauCeti.lowerIncompleteGamma (((0 : ℕ) : ℝ) + 1) (c k / P_T) /
                  ((0 : ℕ).factorial : ℝ)) * P_T ^ (0 + 1))))
          atTop (𝓝 L) := by
      dsimp [L]
      refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
      have hnum := tendsto_scaled_lowerIncompleteGamma_atTop (n k) (hc k).le
      have hden := tendsto_scaled_lowerIncompleteGamma_atTop 0 (hc k).le
      have hden_lim : (c k) ^ (0 + 1) / (((0 : ℕ).factorial : ℝ) * (((0 : ℕ) : ℝ) + 1)) = c k := by
        simp
      have hdiv := hnum.div hden (by rw [hden_lim]; exact (hc k).ne')
      rw [hden_lim] at hdiv
      have hdiv' :
          Tendsto
            (fun P_T : ℝ ↦
              ((TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1) (c k / P_T) /
                  ((n k).factorial : ℝ)) * P_T ^ (n k + 1)) /
                ((TauCeti.lowerIncompleteGamma (((0 : ℕ) : ℝ) + 1) (c k / P_T) /
                  ((0 : ℕ).factorial : ℝ)) * P_T ^ (0 + 1)))
            atTop (𝓝 ((c k) ^ (n k) / (((n k).factorial : ℝ) * ((n k : ℝ) + 1)))) := by
        convert hdiv using 2
        rw [pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ (hc k).ne']
      refine hdiv'.congr' (Eventually.of_forall fun P_T ↦ ?_)
      simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have hsub := hprod.sub_const L
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    have hpow : P_T ^ (-(∑ k : Fin K, (n k : ℝ))) =
        (∏ k : Fin K, P_T ^ (n k))⁻¹ :=
      rpow_neg_sum_eq_inv_prod_pow hPT n
    have hpow_ne : P_T ^ (-(∑ k : Fin K, (n k : ℝ))) ≠ 0 :=
      (Real.rpow_pos_of_pos hPT _).ne'
    rw [sub_div, mul_div_cancel_left₀ _ hpow_ne]
    congr 1
    rw [hpow, div_inv_eq_mul, indepGammaJointCdf_def, indepGammaJointCdf_def,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have harg : z k / (p k * P_T * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)))) =
        c k / P_T := by
      dsimp [c]
      rw [div_div]
      ring_nf
    rw [harg]
    simp only [Pi.zero_apply, pow_succ, pow_zero, one_mul, ← mul_assoc]
    rw [mul_div_mul_right _ _ hPT.ne', mul_div_right_comm]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT hzero
    exact absurd hzero (Real.rpow_pos_of_pos hPT _).ne'

/-- When $\mathbf{n} \ne \mathbf{0}$, the total degree satisfies $\sum_{k=1}^K n_k \ge 1$
(Appendix B, line 294). -/
theorem one_le_sum_of_ne_zero {n : Fin K → ℕ} (hn : n ≠ 0) :
    (1 : ℝ) ≤ ∑ k : Fin K, (n k : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hn
  have h1 : 1 ≤ n k₀ := Nat.pos_of_ne_zero hk₀
  have hle : n k₀ ≤ ∑ k : Fin K, n k :=
    Finset.single_le_sum (fun k _ ↦ Nat.zero_le (n k)) (Finset.mem_univ k₀)
  exact_mod_cast h1.trans hle

/-- **Appendix B, Eq. (31)**: For $\mathbf{n} \ne \mathbf{0}$ and any $\kappa < \sum_{k=1}^K n_k$,
the CDF ratio satisfies
$$\frac{F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)}
    {F_{\mathbf{A}_{\mathbf{0}}}(z_1, \dots, z_K)}
  = o\left(P_T^{-\kappa}\right)$$
as $P_T \to \infty$. -/
theorem isLittleO_indepGammaJointCdf_div_zero {ρ δ κ : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {n : Fin K → ℕ} (hn : n ≠ 0) (hκ : κ < ∑ k : Fin K, (n k : ℝ))
    {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ n z /
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ 0 z)
      (fun P_T : ℝ ↦ P_T ^ (-κ)) := by
  let S : ℝ := ∑ k : Fin K, (n k : ℝ)
  let L : ℝ :=
    ∏ k : Fin K,
      (z k / (p k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))))) ^ (n k) /
        (((n k).factorial : ℝ) * ((n k : ℝ) + 1))
  have hS1 : 1 ≤ S := one_le_sum_of_ne_zero hn
  have h27 :
      Asymptotics.IsLittleO atTop
        (fun P_T : ℝ ↦
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ n z /
            indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ 0 z -
            P_T ^ (-S) * L)
        (fun P_T : ℝ ↦ P_T ^ (-S)) :=
    isLittleO_indepGammaJointCdf_div_zero_sub_asymp hp hσ hρ0 hρ1 hδ n hz
  have hpow_o :
      Asymptotics.IsLittleO atTop (fun P_T : ℝ ↦ P_T ^ (-S)) (fun P_T : ℝ ↦ P_T ^ (-κ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · rcases le_or_gt κ 0 with hκ0 | hκ0
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_rpow_neg_atTop zero_lt_one) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
          exact div_nonneg (Real.rpow_nonneg hPT.le _) (Real.rpow_nonneg hPT.le _)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with P_T hPT
          have hPT0 : 0 < P_T := zero_lt_one.trans_le hPT
          rw [← Real.rpow_sub hPT0]
          refine Real.rpow_le_rpow_of_exponent_le hPT ?_
          linarith [hS1, hκ0]
      · have hdiff : 0 < S - κ := by linarith [hκ, hκ0]
        refine (tendsto_rpow_neg_atTop hdiff).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
        rw [← Real.rpow_sub hPT]
        congr 1
        ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT hzero
      exact absurd hzero (Real.rpow_pos_of_pos hPT _).ne'
  have hlead_o :
      Asymptotics.IsLittleO atTop (fun P_T : ℝ ↦ P_T ^ (-S) * L) (fun P_T : ℝ ↦ P_T ^ (-κ)) := by
    simpa only [mul_comm L] using hpow_o.const_mul_left L
  have hsum_o := (h27.trans hpow_o).add hlead_o
  simpa only [sub_add_cancel] using hsum_o

/-- **Lemma 2, part 2 (Eq. (18))**: For $\mathbf{n} \ne \mathbf{0}$ and target rate $R > 0$,
the CDF ratio evaluated at the outage threshold $2^R - 1$ satisfies
$$\frac{F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)}
    {F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)}
  = o\left(P_T^{-0.5}\right)$$
as $P_T \to \infty$. -/
theorem isLittleO_indepGammaJointCdf_div_zero_half {ρ δ R : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hR : 0 < R) {n : Fin K → ℕ} (hn : n ≠ 0) :
    Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦
        indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ n (fun _ ↦ (2 : ℝ) ^ R - 1) /
          indepGammaJointCdf ρ δ (fun k ↦ p k * P_T) σ 0 (fun _ ↦ (2 : ℝ) ^ R - 1))
      (fun P_T : ℝ ↦ P_T ^ (-(0.5 : ℝ))) := by
  have hS : (0.5 : ℝ) < ∑ k : Fin K, (n k : ℝ) := by
    linarith [one_le_sum_of_ne_zero hn]
  have hz : ∀ _k : Fin K, 0 < (2 : ℝ) ^ R - 1 := fun _ ↦
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  exact isLittleO_indepGammaJointCdf_div_zero hp hσ hρ0 hρ1 hδ hn hS hz

end Papers.arxiv_2209_12784

end
