module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587 (v1), https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2212_04587.ComparisonExample

/-!
# Quintic 1D Comparison Example: Jacobian Mode Shift and Unique MUD Point

Formalization of the mode-shift optimization and Bayesian posterior pushforward analysis in
Section 2.2 (`\label{sec:comparison_example}`, lines 592–608, 631–636) of M. Pilosov,
C. del-Castillo-Negrete, T. Yu Yen, T. Butler, and C. Dawson, *Parameter Estimation with Maximal
Updated Densities* (`arXiv:2212.04587 (v1)`), proved in standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

For $\Lambda = [-1, 1]$, $Q(\lambda) = \lambda^5$, uniform initial/prior density on $[-1, 1]$, and
observed distribution $N(0.25, 0.1^2)$, the Jacobian factor $|Q'(\lambda)| = 5\lambda^4$ in
$\pi_{\mathrm{update}}(\lambda) = 5\lambda^4 \pi_{\mathrm{obs}}(\lambda^5)$ shifts the mode away
from the Bayesian MAP point $0.25^{1/5}$ to the unique MUD point $q_\star^{1/5}$, where
$q_\star = (5 + \sqrt{189/5}) / 40 \approx 0.2787$, while the pushforward of the normalized
Bayesian posterior under $Q$ fails to match the observed measure.

## Main declarations

- `Papers.arxiv_2212_04587.quinticUpdatedDensityReal_quarter_lt`,
  `Papers.arxiv_2212_04587.quinticUpdatedDensityReal_truncated_quarter_lt`: strict increase of
  the untruncated and truncated quintic updated densities from $0.25^{1/5}$ to $0.28^{1/5}$.
- `Papers.arxiv_2212_04587.quinticMudTargetQ`,
  `Papers.arxiv_2212_04587.quinticMudTargetLam`,
  `Papers.arxiv_2212_04587.quinticMudTargetLam_mem_Icc`:
  exact maximizer $q_\star^{1/5} \in [-1, 1]$.
- `Papers.arxiv_2212_04587.isUniqueMudPointReal_quinticUpdatedDensityReal`,
  `Papers.arxiv_2212_04587.isUniqueMudPointReal_quinticUpdatedDensityReal_truncated`,
  `Papers.arxiv_2212_04587.isUniqueMudPointReal_quinticUpdatedDensityReal_Icc`,
  `Papers.arxiv_2212_04587.isMudPoint_dciUpdatedDensity_quintic_iff`: uniqueness of the MUD
  point $q_\star^{1/5}$ on $\mathbb{R}$, on $[-1, 1]$, and for `dciUpdatedDensity`.
- `Papers.arxiv_2212_04587.quinticPosteriorUnnormReal`,
  `Papers.arxiv_2212_04587.isUniqueMudPointReal_quinticPosterior`,
  `Papers.arxiv_2212_04587.isUniqueMudPointReal_quinticPosterior_Icc`: uniqueness of the
  Bayesian MAP point $0.25^{1/5}$ on $\mathbb{R}$ and on $[-1, 1]$.
- `Papers.arxiv_2212_04587.quintic_map_ne_mud`: strict separation
  $0.25^{1/5} < q_\star^{1/5}$ (and $0.25^{1/5} \neq q_\star^{1/5}$).
- `Papers.arxiv_2212_04587.quintic_bayesianPosterior_not_isDataConsistentPullback`:
  the normalized Bayesian posterior is a probability measure whose pushforward under $Q$ is not
  data-consistent (`main.tex:604`), contrasting with `isDataConsistentPullback_quintic_truncated`.

## Source correspondence

* `main.tex`, Section 2.2 (`\label{sec:comparison_example}`,
  lines 592–608, 631–636).

## Formalization Notes

Lines 631–636 of `main.tex` state that for $Q(\lambda) = \lambda^5$
on $[-1, 1]$ with uniform initial/prior density and $\pi_{\mathrm{obs}} = N(0.25, 0.1^2)$, the
exact MUD point equals the Bayesian MAP point $0.25^{1/5}$. While the Bayesian MAP point under the
uniform prior is indeed uniquely $0.25^{1/5}$
(`Papers.arxiv_2212_04587.isUniqueMudPointReal_quinticPosterior`), the Jacobian factor
$|Q'(\lambda)| = 5\lambda^4$ in $\pi_{\mathrm{update}}(\lambda)$ shifts the unique MUD point
strictly above $0.25^{1/5}$ to $q_\star^{1/5}$
(`Papers.arxiv_2212_04587.isMudPoint_dciUpdatedDensity_quintic_iff`,
`Papers.arxiv_2212_04587.quintic_map_ne_mud`).
-/

public section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Real

noncomputable section

section QuinticModeShift

private lemma pow_five_strictMono : StrictMono (fun x : ℝ ↦ x ^ 5) :=
  (by decide : Odd 5).strictMono_pow

private lemma pow_five_mem_Icc_iff {x : ℝ} :
    x ^ 5 ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc]
  have hm1 : (-1 : ℝ) ^ 5 = -1 := by norm_num
  have h1 : (1 : ℝ) ^ 5 = 1 := by norm_num
  simpa only [hm1, h1] using
    and_congr (pow_five_strictMono.le_iff_le (a := -1) (b := x))
      (pow_five_strictMono.le_iff_le (a := x) (b := 1))

/-- Refutation witness for line 631 of `main.tex`: for the exact updated density
`5 * λ ^ 4 * π_obs(λ ^ 5)` with `π_obs = N(0.25, 0.1 ^ 2)`, the value at `0.28 ^ (1 / 5)` is
strictly larger than at `0.25 ^ (1 / 5)`. -/
theorem quinticUpdatedDensityReal_quarter_lt :
    quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))
      ((0.25 : ℝ) ^ (1 / 5 : ℝ)) <
    quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))
      ((0.28 : ℝ) ^ (1 / 5 : ℝ)) := by
  have hlam1_5 : ((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 0.25 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlam2_5 : ((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 0.28 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp_bound : rexp (9 / 40 : ℝ) < (28 / 25 : ℝ) ^ 4 := by
    have h1 := Real.add_one_le_exp (-9 / 40 : ℝ)
    have h2 : (31 / 40 : ℝ) ≤ rexp (-9 / 40 : ℝ) := by linarith
    have h3 : rexp (9 / 40 : ℝ) = (rexp (-9 / 40 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    have h4 : rexp (9 / 40 : ℝ) ≤ 40 / 31 := by
      rw [h3, show (40 / 31 : ℝ) = (31 / 40 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h2
    linarith
  have hpow5_lt : (((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * 1) ^ 5 <
      (((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * rexp (-9 / 200 : ℝ)) ^ 5 := by
    have hA : (((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * 1) ^ 5 = (0.25 : ℝ) ^ 4 := by
      rw [mul_one, ← pow_mul, mul_comm 4 5, pow_mul, hlam1_5]
    have hB : (((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * rexp (-9 / 200 : ℝ)) ^ 5 =
        (0.28 : ℝ) ^ 4 * rexp (-9 / 40 : ℝ) := by
      rw [mul_pow, ← pow_mul, mul_comm 4 5, pow_mul, hlam2_5, ← Real.exp_nat_mul]
      norm_num
    rw [hA, hB]
    have hexp_pos : 0 < rexp (9 / 40 : ℝ) := Real.exp_pos _
    have hinv : rexp (-9 / 40 : ℝ) = (rexp (9 / 40 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hinv, lt_mul_inv_iff₀ hexp_pos]
    have hdiv : (0.25 : ℝ) ^ 4 * rexp (9 / 40 : ℝ) < (0.25 : ℝ) ^ 4 * (28 / 25 : ℝ) ^ 4 :=
      mul_lt_mul_of_pos_left hexp_bound (by norm_num)
    have hid : (0.25 : ℝ) ^ 4 * (28 / 25 : ℝ) ^ 4 = (0.28 : ℝ) ^ 4 := by norm_num
    linarith
  have hbase_lt : ((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * 1 <
      ((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * rexp (-9 / 200 : ℝ) := by
    by_contra! hle
    have hle5 : (((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * rexp (-9 / 200 : ℝ)) ^ 5 ≤
        (((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * 1) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hle 5
    linarith
  have hC_pos : 0 < 5 * (√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹ := by
    have hv : ((0.01 : ℝ≥0) : ℝ) = 1 / 100 := by norm_num
    rw [hv]
    positivity
  simp only [quinticUpdatedDensityReal_apply, gaussianPDFReal_def, hlam1_5, hlam2_5]
  have hv : ((0.01 : ℝ≥0) : ℝ) = 1 / 100 := by norm_num
  have hleft_eq : 5 * ((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 *
      ((√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹ *
        rexp (-((0.25 : ℝ) - 0.25) ^ 2 / (2 * ((0.01 : ℝ≥0) : ℝ)))) =
      (5 * (√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹) *
        (((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * 1) := by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero, mul_one]
    ring
  have hright_eq : 5 * ((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 *
      ((√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹ *
        rexp (-((0.28 : ℝ) - 0.25) ^ 2 / (2 * ((0.01 : ℝ≥0) : ℝ)))) =
      (5 * (√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹) *
        (((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 4 * rexp (-9 / 200 : ℝ)) := by
    rw [hv]
    norm_num [mul_comm, mul_assoc, mul_left_comm]
  rw [hleft_eq, hright_eq]
  exact mul_lt_mul_of_pos_left hbase_lt hC_pos

/-- Truncated version of `quinticUpdatedDensityReal_quarter_lt` on `[-1, 1]`. -/
theorem quinticUpdatedDensityReal_truncated_quarter_lt :
    quinticUpdatedDensityReal
      (Set.indicator (Set.Icc (-1 : ℝ) 1) (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)))
      ((0.25 : ℝ) ^ (1 / 5 : ℝ)) <
    quinticUpdatedDensityReal
      (Set.indicator (Set.Icc (-1 : ℝ) 1) (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)))
      ((0.28 : ℝ) ^ (1 / 5 : ℝ)) := by
  have h1 : ((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((0.28 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  simpa only [quinticUpdatedDensityReal_apply, Set.indicator_of_mem h1,
    Set.indicator_of_mem h2] using quinticUpdatedDensityReal_quarter_lt

/-- Exact QoI-coordinate maximizer `q_star = (5 + √(189 / 5)) / 40` of the quintic updated
density with `π_obs = N(0.25, 0.1 ^ 2)`. -/
def quinticMudTargetQ : ℝ :=
  (5 + √(189 / 5)) / 40

/-- Definitional expansion of `quinticMudTargetQ`. -/
lemma quinticMudTargetQ_def : quinticMudTargetQ = (5 + √(189 / 5)) / 40 := by
  unfold quinticMudTargetQ
  rfl

/-- Exact unique MUD point `λ_star = q_star ^ (1 / 5)` of the quintic updated density with
`π_obs = N(0.25, 0.1 ^ 2)`. -/
def quinticMudTargetLam : ℝ :=
  quinticMudTargetQ ^ (1 / 5 : ℝ)

/-- Definitional expansion of `quinticMudTargetLam`. -/
lemma quinticMudTargetLam_def : quinticMudTargetLam = quinticMudTargetQ ^ (1 / 5 : ℝ) := by
  unfold quinticMudTargetLam
  rfl

private lemma quinticMudTargetQ_bounds :
    11 / 40 < quinticMudTargetQ ∧ quinticMudTargetQ < 3 / 10 := by
  have hsq1 : (6 : ℝ) < √(189 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq2 : √(189 / 5) < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [quinticMudTargetQ_def]
  constructor <;> linarith

private lemma quinticMudTargetQ_pos : 0 < quinticMudTargetQ := by
  linarith [quinticMudTargetQ_bounds.1]

private lemma quinticMudTargetQ_lt_one : quinticMudTargetQ < 1 := by
  linarith [quinticMudTargetQ_bounds.2]

private lemma quinticMudTargetQ_eq_poly :
    500 * quinticMudTargetQ ^ 2 - 125 * quinticMudTargetQ - 4 = 0 := by
  have hsq : (40 * quinticMudTargetQ - 5) ^ 2 = 189 / 5 := by
    have heq : 40 * quinticMudTargetQ - 5 = √(189 / 5) := by
      rw [quinticMudTargetQ_def]
      ring
    rw [heq, Real.sq_sqrt (by norm_num)]
  linarith

/-- `quinticMudTargetLam` lies in `[-1, 1]`. -/
theorem quinticMudTargetLam_mem_Icc : quinticMudTargetLam ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [quinticMudTargetLam_def, Set.mem_Icc]
  have h0 : 0 ≤ quinticMudTargetQ ^ (1 / 5 : ℝ) := Real.rpow_nonneg quinticMudTargetQ_pos.le _
  have h1 : quinticMudTargetQ ^ (1 / 5 : ℝ) ≤ 1 :=
    Real.rpow_le_one quinticMudTargetQ_pos.le quinticMudTargetQ_lt_one.le (by norm_num)
  exact ⟨by linarith, h1⟩

private lemma quinticMudTargetLam_pow_five : quinticMudTargetLam ^ 5 = quinticMudTargetQ := by
  rw [quinticMudTargetLam_def, ← Real.rpow_natCast, ← Real.rpow_mul quinticMudTargetQ_pos.le]
  norm_num

private lemma quinticUpdatedDensityReal_strict_max (lam : ℝ) (hne : lam ≠ quinticMudTargetLam) :
    quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) lam <
      quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) quinticMudTargetLam := by
  let C : ℝ := 5 * (√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹
  have hC_pos : 0 < C := by
    have hv_pos : (0 : ℝ) < ((0.01 : ℝ≥0) : ℝ) := by norm_num
    dsimp [C]
    positivity
  have hval : ∀ x : ℝ,
      quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) x =
        C * (x ^ 4 * rexp (-50 * (x ^ 5 - 1 / 4) ^ 2)) := by
    intro x
    have hv : ((0.01 : ℝ≥0) : ℝ) = 1 / 100 := by norm_num
    simp only [quinticUpdatedDensityReal_apply, gaussianPDFReal_def, hv, C]
    ring_nf
  have hg_lt : ∀ q : ℝ, 0 < q → q ≠ quinticMudTargetQ →
      q ^ (4 / 5 : ℝ) * rexp (-50 * (q - 1 / 4) ^ 2) <
        quinticMudTargetQ ^ (4 / 5 : ℝ) * rexp (-50 * (quinticMudTargetQ - 1 / 4) ^ 2) := by
    intro q hq hq_ne
    let g : ℝ → ℝ := fun u ↦ (4 / 5 : ℝ) * Real.log u - 50 * (u - 1 / 4) ^ 2
    have hlog_exp : ∀ u : ℝ, 0 < u →
        u ^ (4 / 5 : ℝ) * rexp (-50 * (u - 1 / 4) ^ 2) = rexp (g u) := by
      intro u hu
      dsimp [g]
      rw [Real.rpow_def_of_pos hu, mul_comm (Real.log u) (4 / 5), ← Real.exp_add]
      congr 1
      ring
    rw [hlog_exp q hq, hlog_exp quinticMudTargetQ quinticMudTargetQ_pos, Real.exp_lt_exp]
    have hg_deriv : ∀ u : ℝ, 0 < u →
        HasDerivAt g (-(500 * (u - quinticMudTargetQ) * (u + quinticMudTargetQ - 1 / 4)) /
          (5 * u)) u := by
      intro u hu
      have hd1 : HasDerivAt (fun x ↦ (4 / 5 : ℝ) * Real.log x) ((4 / 5 : ℝ) * u⁻¹) u :=
        (Real.hasDerivAt_log hu.ne').const_mul (4 / 5)
      have hd2 : HasDerivAt (fun x ↦ 50 * (x - 1 / 4) ^ 2) (50 * (2 * (u - 1 / 4))) u := by
        have hlin : HasDerivAt (fun x : ℝ ↦ x - 1 / 4) 1 u := (hasDerivAt_id u).sub_const (1 / 4)
        simpa using (hlin.pow 2).const_mul 50
      convert hd1.sub hd2 using 1
      have hpoly : 500 * quinticMudTargetQ ^ 2 - 125 * quinticMudTargetQ = 4 := by
        linarith [quinticMudTargetQ_eq_poly]
      field_simp [hu.ne']
      linarith
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · have hcont : ContinuousOn g (Set.Icc q quinticMudTargetQ) := by
        refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
        refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono ?_)
        intro u hu
        exact (hq.trans_le hu.1).ne'
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont
        fun u hu ↦ hg_deriv u (hq.trans hu.1)
      have hc_pos : 0 < c := hq.trans hc.1
      have hc_deriv_pos : 0 < -(500 * (c - quinticMudTargetQ) *
          (c + quinticMudTargetQ - 1 / 4)) / (5 * c) := by
        have hsum : 0 < c + quinticMudTargetQ - 1 / 4 := by
          linarith [quinticMudTargetQ_bounds.1]
        have hnum : 0 < -(500 * (c - quinticMudTargetQ) * (c + quinticMudTargetQ - 1 / 4)) := by
          nlinarith [hc.2]
        exact div_pos hnum (by positivity)
      rw [hslope, lt_div_iff₀ (sub_pos.2 hlt)] at hc_deriv_pos
      linarith
    · have hcont : ContinuousOn g (Set.Icc quinticMudTargetQ q) := by
        refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
        refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono ?_)
        intro u hu
        exact (quinticMudTargetQ_pos.trans_le hu.1).ne'
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hgt hcont
        fun u hu ↦ hg_deriv u (quinticMudTargetQ_pos.trans hu.1)
      have hc_pos : 0 < c := quinticMudTargetQ_pos.trans hc.1
      have hc_deriv_neg : -(500 * (c - quinticMudTargetQ) *
          (c + quinticMudTargetQ - 1 / 4)) / (5 * c) < 0 := by
        have hsum : 0 < c + quinticMudTargetQ - 1 / 4 := by
          linarith [quinticMudTargetQ_bounds.1]
        have hnum : -(500 * (c - quinticMudTargetQ) * (c + quinticMudTargetQ - 1 / 4)) < 0 := by
          nlinarith [hc.1]
        exact div_neg_of_neg_of_pos hnum (by positivity)
      rw [hslope, div_lt_iff₀ (sub_pos.2 hgt)] at hc_deriv_neg
      linarith
  have hpos_case : ∀ x : ℝ, 0 < x → x ≠ quinticMudTargetLam →
      x ^ 4 * rexp (-50 * (x ^ 5 - 1 / 4) ^ 2) <
        quinticMudTargetLam ^ 4 * rexp (-50 * (quinticMudTargetLam ^ 5 - 1 / 4) ^ 2) := by
    intro x hx hx_ne
    have hx5_pos : 0 < x ^ 5 := pow_pos hx 5
    have hx5_ne : x ^ 5 ≠ quinticMudTargetQ := by
      rw [← quinticMudTargetLam_pow_five]
      exact fun heq ↦ hx_ne (pow_five_strictMono.injective heq)
    have hrpow_x : (x ^ 5) ^ (4 / 5 : ℝ) = x ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hlam_pos : 0 < quinticMudTargetLam :=
      Real.rpow_pos_of_pos quinticMudTargetQ_pos _
    have hrpow_lam : quinticMudTargetQ ^ (4 / 5 : ℝ) = quinticMudTargetLam ^ 4 := by
      rw [← quinticMudTargetLam_pow_five, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]
      norm_num
    rw [quinticMudTargetLam_pow_five, ← hrpow_x, ← hrpow_lam]
    exact hg_lt (x ^ 5) hx5_pos hx5_ne
  rw [hval lam, hval quinticMudTargetLam]
  refine mul_lt_mul_of_pos_left ?_ hC_pos
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hneg_pos : 0 < -lam := neg_pos.2 hneg
    have hsq_lt : ((-lam) ^ 5 - 1 / 4) ^ 2 < (lam ^ 5 - 1 / 4) ^ 2 := by
      have hodd : lam ^ 5 = -((-lam) ^ 5) := by ring
      set y := (-lam) ^ 5
      have hy : 0 < y := pow_pos hneg_pos 5
      rw [hodd]
      nlinarith
    have hexp_lt : rexp (-50 * (lam ^ 5 - 1 / 4) ^ 2) <
        rexp (-50 * ((-lam) ^ 5 - 1 / 4) ^ 2) := by
      rw [Real.exp_lt_exp]
      linarith
    have h4_eq : (-lam) ^ 4 = lam ^ 4 := by ring
    have h4_pos : 0 < (-lam) ^ 4 := pow_pos hneg_pos 4
    have hstep1 : lam ^ 4 * rexp (-50 * (lam ^ 5 - 1 / 4) ^ 2) <
        (-lam) ^ 4 * rexp (-50 * ((-lam) ^ 5 - 1 / 4) ^ 2) := by
      rw [h4_eq]
      exact mul_lt_mul_of_pos_left hexp_lt (by rw [← h4_eq]; exact h4_pos)
    by_cases hneg_eq : -lam = quinticMudTargetLam
    · rwa [hneg_eq] at hstep1
    · exact hstep1.trans (hpos_case (-lam) hneg_pos hneg_eq)
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    have hlam_pos : 0 < quinticMudTargetLam :=
      Real.rpow_pos_of_pos quinticMudTargetQ_pos _
    positivity
  · exact hpos_case lam hpos hne

/-- `quinticMudTargetLam` is the unique global MUD point of `quinticUpdatedDensityReal` for
`π_obs = N(0.25, 0.1 ^ 2)` on `ℝ`. -/
theorem isUniqueMudPointReal_quinticUpdatedDensityReal :
    IsUniqueMudPointReal (quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)))
      quinticMudTargetLam := by
  rw [isUniqueMudPointReal_iff]
  refine ⟨(isMudPointReal_iff _ _).2 fun lam' ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · by_cases heq : lam' = quinticMudTargetLam
    · rw [heq]
    · exact (quinticUpdatedDensityReal_strict_max lam' heq).le
  · by_contra hne
    have hlt := quinticUpdatedDensityReal_strict_max lam' hne
    have hle := (isMudPointReal_iff _ _).1 hlam' quinticMudTargetLam
    linarith

/-- `quinticMudTargetLam` is the unique MUD point of `quinticUpdatedDensityReal` for the
truncated Gaussian density on `[-1, 1]`. -/
theorem isUniqueMudPointReal_quinticUpdatedDensityReal_truncated :
    IsUniqueMudPointReal
      (quinticUpdatedDensityReal
        (Set.indicator (Set.Icc (-1 : ℝ) 1) (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))))
      quinticMudTargetLam := by
  have htarget_pos :
      0 < quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))
        quinticMudTargetLam := by
    rw [quinticUpdatedDensityReal_apply]
    have hlam_pos : 0 < quinticMudTargetLam :=
      Real.rpow_pos_of_pos quinticMudTargetQ_pos _
    exact mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ (by norm_num))
  have h5_mem : quinticMudTargetLam ^ 5 ∈ Set.Icc (-1 : ℝ) 1 :=
    pow_five_mem_Icc_iff.2 quinticMudTargetLam_mem_Icc
  rw [isUniqueMudPointReal_iff]
  refine ⟨(isMudPointReal_iff _ _).2 fun lam' ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · simp only [quinticUpdatedDensityReal_apply, Set.indicator_of_mem h5_mem]
    by_cases hmem : lam' ^ 5 ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem]
      exact (isMudPointReal_iff _ _).1
        isUniqueMudPointReal_quinticUpdatedDensityReal.isMudPointReal lam'
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      exact htarget_pos.le
  · have hmem' : lam' ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot
      have hle := (isMudPointReal_iff _ _).1 hlam' quinticMudTargetLam
      simp only [quinticUpdatedDensityReal_apply, Set.indicator_of_notMem hnot, mul_zero,
        Set.indicator_of_mem h5_mem] at hle
      exact absurd hle (not_le.2 htarget_pos)
    by_contra hne
    have hlt := quinticUpdatedDensityReal_strict_max lam' hne
    have hle := (isMudPointReal_iff _ _).1 hlam' quinticMudTargetLam
    simp only [quinticUpdatedDensityReal_apply, Set.indicator_of_mem hmem',
      Set.indicator_of_mem h5_mem] at hle
    exact absurd hle (not_le.2 hlt)

/-- `quinticMudTargetLam` is the unique MUD point of `quinticUpdatedDensityReal` on the
parameter interval `[-1, 1]`. -/
theorem isUniqueMudPointReal_quinticUpdatedDensityReal_Icc :
    IsUniqueMudPointReal
      (fun lam : Set.Icc (-1 : ℝ) 1 ↦
        quinticUpdatedDensityReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) lam)
      ⟨quinticMudTargetLam, quinticMudTargetLam_mem_Icc⟩ := by
  rw [isUniqueMudPointReal_iff]
  refine ⟨(isMudPointReal_iff _ _).2 fun lam' ↦
    (isMudPointReal_iff _ _).1
      isUniqueMudPointReal_quinticUpdatedDensityReal.isMudPointReal lam'.1, ?_⟩
  rintro ⟨lam', hmem'⟩ hlam'
  ext
  by_contra hne
  have hlt := quinticUpdatedDensityReal_strict_max lam' hne
  have hle := (isMudPointReal_iff _ _).1 hlam' ⟨quinticMudTargetLam, quinticMudTargetLam_mem_Icc⟩
  linarith

/-- Measure-theoretic `IsMudPoint` characterization for the quintic DCI updated density with
uniform initial density on `[-1, 1]` and truncated `N(0.25, 0.1 ^ 2)` observation density:
`lam` is a MUD point if and only if `lam = quinticMudTargetLam`. -/
theorem isMudPoint_dciUpdatedDensity_quintic_iff (lam : ℝ) :
    IsMudPoint
      (dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) uniformUnitIntervalNegOneOne
        (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
          (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q))
        quinticPushforwardDensity) lam ↔
      lam = quinticMudTargetLam := by
  let π_obs : ℝ → ℝ := gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)
  let π_obs_trunc : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) π_obs
  have hfun :
      dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) uniformUnitIntervalNegOneOne
        (fun q ↦ ENNReal.ofReal (π_obs_trunc q)) quinticPushforwardDensity =
      fun x ↦ ENNReal.ofReal (quinticUpdatedDensityReal π_obs_trunc x) :=
    funext (dciUpdatedDensity_quintic_uniform_eq_ofReal π_obs)
  have hex_pos : ∃ x : ℝ, 0 < quinticUpdatedDensityReal π_obs_trunc x := by
    refine ⟨quinticMudTargetLam, ?_⟩
    have hlam_pos : 0 < quinticMudTargetLam :=
      Real.rpow_pos_of_pos quinticMudTargetQ_pos _
    have h5_mem : quinticMudTargetLam ^ 5 ∈ Set.Icc (-1 : ℝ) 1 :=
      pow_five_mem_Icc_iff.2 quinticMudTargetLam_mem_Icc
    rw [quinticUpdatedDensityReal_apply]
    dsimp [π_obs_trunc]
    rw [Set.indicator_of_mem h5_mem]
    exact mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ (by norm_num))
  rw [hfun, isMudPoint_ofReal_iff_of_exists_pos hex_pos]
  exact ⟨isUniqueMudPointReal_quinticUpdatedDensityReal_truncated.eq_of_isMudPointReal,
    fun h ↦ h ▸ isUniqueMudPointReal_quinticUpdatedDensityReal_truncated.isMudPointReal⟩

/-- Unnormalized Bayesian posterior density `(1 / 2) * π_obs(λ ^ 5)` supported on `[-1, 1]`
under the uniform prior `U([-1, 1])` and data-likelihood matching `π_obs(Q(λ))`
(`main.tex:598-599, 632`). -/
def quinticPosteriorUnnormReal (π_obs : ℝ → ℝ) (lam : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) * π_obs (x ^ 5)) lam

/-- Definitional expansion of `quinticPosteriorUnnormReal`. -/
lemma quinticPosteriorUnnormReal_def (π_obs : ℝ → ℝ) :
    quinticPosteriorUnnormReal π_obs =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) * π_obs (x ^ 5)) := by
  unfold quinticPosteriorUnnormReal
  rfl

/-- Pointwise evaluation of `quinticPosteriorUnnormReal`. -/
@[simp, grind =]
lemma quinticPosteriorUnnormReal_apply (π_obs : ℝ → ℝ) (lam : ℝ) :
    quinticPosteriorUnnormReal π_obs lam =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x ↦ (1 / 2 : ℝ) * π_obs (x ^ 5)) lam := by
  unfold quinticPosteriorUnnormReal
  rfl

private lemma quinticPosterior_strict_max (lam : ℝ) (hne : lam ≠ (0.25 : ℝ) ^ (1 / 5 : ℝ)) :
    (1 / 2 : ℝ) * gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) (lam ^ 5) <
      (1 / 2 : ℝ) *
        gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) (((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 5) := by
  have hlam0_pow : ((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 0.25 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpow_ne : lam ^ 5 ≠ 0.25 := by
    rw [← hlam0_pow]
    exact fun heq ↦ hne (pow_five_strictMono.injective heq)
  have hgauss_lt : gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) (lam ^ 5) <
      gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) (((0.25 : ℝ) ^ (1 / 5 : ℝ)) ^ 5) := by
    simp only [gaussianPDFReal_def, hlam0_pow]
    have hnorm_pos : 0 < (√(2 * Real.pi * ((0.01 : ℝ≥0) : ℝ)))⁻¹ := by
      have hv_pos : (0 : ℝ) < ((0.01 : ℝ≥0) : ℝ) := by norm_num
      positivity
    refine mul_lt_mul_of_pos_left ?_ hnorm_pos
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero, Real.exp_lt_one_iff]
    have hsq_pos : 0 < (lam ^ 5 - 0.25) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hpow_ne)
    have hden_pos : (0 : ℝ) < 2 * ((0.01 : ℝ≥0) : ℝ) := by norm_num
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hsq_pos) hden_pos
  exact mul_lt_mul_of_pos_left hgauss_lt (by norm_num)

/-- `(0.25 : ℝ) ^ (1 / 5 : ℝ)` is the unique global maximizer (Bayesian MAP point under uniform
prior on `[-1, 1]`, `main.tex:598-599, 632`) of
`quinticPosteriorUnnormReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))` on `ℝ`. -/
theorem isUniqueMudPointReal_quinticPosterior :
    IsUniqueMudPointReal
      (quinticPosteriorUnnormReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)))
      ((0.25 : ℝ) ^ (1 / 5 : ℝ)) := by
  set lam₀ : ℝ := (0.25 : ℝ) ^ (1 / 5 : ℝ)
  have hlam₀_mem : lam₀ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)⟩
  have hlam₀_pos :
      0 < quinticPosteriorUnnormReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) lam₀ := by
    rw [quinticPosteriorUnnormReal_apply, Set.indicator_of_mem hlam₀_mem]
    exact mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ (by norm_num))
  rw [isUniqueMudPointReal_iff]
  refine ⟨(isMudPointReal_iff _ _).2 fun lam' ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · rw [quinticPosteriorUnnormReal_apply, quinticPosteriorUnnormReal_apply,
      Set.indicator_of_mem hlam₀_mem]
    by_cases hmem : lam' ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hmem]
      by_cases heq : lam' = lam₀
      · rw [heq]
      · exact (quinticPosterior_strict_max lam' heq).le
    · rw [Set.indicator_of_notMem hmem]
      simpa only [quinticPosteriorUnnormReal_apply, Set.indicator_of_mem hlam₀_mem] using
        hlam₀_pos.le
  · have hmem' : lam' ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot
      have hle := (isMudPointReal_iff _ _).1 hlam' lam₀
      simp only [quinticPosteriorUnnormReal_apply, Set.indicator_of_notMem hnot] at hle
      exact absurd hle (not_le.2 hlam₀_pos)
    by_contra hne
    have hlt := quinticPosterior_strict_max lam' hne
    have hle := (isMudPointReal_iff _ _).1 hlam' lam₀
    rw [quinticPosteriorUnnormReal_apply, quinticPosteriorUnnormReal_apply,
      Set.indicator_of_mem hmem', Set.indicator_of_mem hlam₀_mem] at hle
    exact absurd hle (not_le.2 hlt)

/-- `(0.25 : ℝ) ^ (1 / 5 : ℝ)` is the unique maximizer (Bayesian MAP point under uniform prior on
`[-1, 1]`, `main.tex:598-599, 632`) of
`quinticPosteriorUnnormReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0))` on `Set.Icc (-1 : ℝ) 1`. -/
theorem isUniqueMudPointReal_quinticPosterior_Icc :
    IsUniqueMudPointReal
      (fun lam : Set.Icc (-1 : ℝ) 1 ↦
        quinticPosteriorUnnormReal (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) lam)
      ⟨(0.25 : ℝ) ^ (1 / 5 : ℝ),
        ⟨le_trans (by norm_num) (Real.rpow_nonneg (by norm_num) _),
          Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)⟩⟩ := by
  set lam₀ : ℝ := (0.25 : ℝ) ^ (1 / 5 : ℝ)
  have hlam₀_mem : lam₀ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)⟩
  rw [isUniqueMudPointReal_iff]
  refine ⟨(isMudPointReal_iff _ _).2 fun lam' ↦
    (isMudPointReal_iff _ _).1
      isUniqueMudPointReal_quinticPosterior.isMudPointReal lam'.1, ?_⟩
  rintro ⟨lam', hmem'⟩ hlam'
  ext
  by_contra hne
  have hlt := quinticPosterior_strict_max lam' hne
  have hle := (isMudPointReal_iff _ _).1 hlam' ⟨lam₀, hlam₀_mem⟩
  rw [quinticPosteriorUnnormReal_apply, quinticPosteriorUnnormReal_apply,
    Set.indicator_of_mem hmem', Set.indicator_of_mem hlam₀_mem] at hle
  exact absurd hle (not_le.2 hlt)

/-- Refutation summary (`main.tex:631-633`): the exact Bayesian MAP point `(0.25 : ℝ) ^ (1 / 5)`
is strictly less than—and hence distinct from—the exact DCI MUD point
`quinticMudTargetLam = q_star ^ (1 / 5)`. -/
theorem quintic_map_ne_mud :
    (0.25 : ℝ) ^ (1 / 5 : ℝ) < quinticMudTargetLam ∧
      (0.25 : ℝ) ^ (1 / 5 : ℝ) ≠ quinticMudTargetLam := by
  have hsqrt : (5 : ℝ) < √(189 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hq_lt : (0.25 : ℝ) < quinticMudTargetQ := by
    rw [quinticMudTargetQ_def]
    linarith
  have hlam_lt : (0.25 : ℝ) ^ (1 / 5 : ℝ) < quinticMudTargetLam := by
    rw [quinticMudTargetLam_def]
    exact Real.rpow_lt_rpow (by norm_num) hq_lt (by norm_num)
  exact ⟨hlam_lt, hlam_lt.ne⟩

private lemma quintic_obs_trunc_le_ten (q : ℝ) :
    ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
      (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q) ≤ 10 := by
  by_cases hq : q ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hq, show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    have hv : ((0.01 : ℝ≥0) : ℝ) = 1 / 100 := by norm_num
    have hexp_le : rexp (-(q - 0.25) ^ 2 / (2 * (1 / 100 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (by norm_num))
    have hsqrt_ge : (1 / 10 : ℝ) ≤ √(2 * Real.pi * (1 / 100 : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    have hinv_le : (√(2 * Real.pi * (1 / 100 : ℝ)))⁻¹ ≤ 10 := by
      rw [show (10 : ℝ) = (1 / 10 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hsqrt_ge
    rw [hv]
    nlinarith [Real.exp_pos (-(q - 0.25) ^ 2 / (2 * (1 / 100 : ℝ)))]
  · simp [hq]

private lemma quintic_obs_trunc_lower_on_small {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-(1 / 100 : ℝ)) (1 / 100)) :
    ENNReal.ofReal (1 / 1000 : ℝ) ≤
      ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) (lam ^ 5)) := by
  rcases Set.mem_Ioo.mp hlam with ⟨hlo, hhi⟩
  have hlam_Icc : lam ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h5_Icc : lam ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := pow_five_mem_Icc_iff.2 hlam_Icc
  rw [Set.indicator_of_mem h5_Icc]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  have hv : ((0.01 : ℝ≥0) : ℝ) = 1 / 100 := by norm_num
  rw [hv]
  have hsqrt_lt : √(2 * Real.pi * (1 / 100 : ℝ)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_le_four]
  have hsqrt_pos : 0 < √(2 * Real.pi * (1 / 100 : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hinv_ge : (1 : ℝ) ≤ (√(2 * Real.pi * (1 / 100 : ℝ)))⁻¹ :=
    (one_lt_inv₀ hsqrt_pos).2 hsqrt_lt |>.le
  have h5_lo : -(1 / 100 : ℝ) ≤ lam ^ 5 := by
    have h := pow_five_strictMono.monotone (show -(1 / 100 : ℝ) ≤ lam from hlo.le)
    linarith
  have h5_hi : lam ^ 5 ≤ 1 / 100 := by
    have h := pow_five_strictMono.monotone (show lam ≤ 1 / 100 from hhi.le)
    linarith
  have hsq_le : (lam ^ 5 - 1 / 4 : ℝ) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith
  have hexp_arg : (-6 : ℝ) ≤ -(lam ^ 5 - 0.25) ^ 2 / (2 * (1 / 100 : ℝ)) := by
    rw [show (0.25 : ℝ) = 1 / 4 by norm_num, show (2 * (1 / 100 : ℝ)) = 1 / 50 by norm_num]
    norm_num at hsq_le
    linarith
  have hexp_six : (1 / 1000 : ℝ) ≤ rexp (-6 : ℝ) := by
    have he1 : rexp 1 < 3 := by
      have h16 := Real.add_one_le_exp (-1 / 6 : ℝ)
      have hinv6 : rexp (1 / 6 : ℝ) ≤ 6 / 5 := by
        rw [show (1 / 6 : ℝ) = -(-1 / 6 : ℝ) by norm_num, Real.exp_neg,
          show (6 / 5 : ℝ) = (5 / 6 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) (by linarith)
      have hpow6 : rexp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
        rw [show (1 : ℝ) = (6 : ℕ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hinv6 6
      linarith [show ((6 / 5 : ℝ) ^ 6) < 3 by norm_num]
    have he6 : rexp (6 : ℝ) < 1000 := by
      have h6 : rexp (6 : ℝ) = rexp 1 ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h6]
      have hpow : rexp 1 ^ 6 < 3 ^ 6 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith
    rw [show (-6 : ℝ) = -(6 : ℝ) by norm_num, Real.exp_neg,
      show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    exact (inv_anti₀ (Real.exp_pos 6) he6.le)
  have hexp_ge : (1 / 1000 : ℝ) ≤ rexp (-(lam ^ 5 - 0.25) ^ 2 / (2 * (1 / 100 : ℝ))) :=
    hexp_six.trans (Real.exp_le_exp.2 hexp_arg)
  nlinarith

/-- Pushforward non-consistency of the Bayesian posterior for the quintic model (`main.tex:604`):
with `Q(λ) = λ ^ 5`, uniform prior on `[-1, 1]`, and truncated Gaussian observed/likelihood
density `N(0.25, 0.1 ^ 2)` on `[-1, 1]`, the normalized Bayesian posterior is a probability measure
whose pushforward under `Q` does not match the observed measure, contrasting with
`isDataConsistentPullback_quintic_truncated`. -/
theorem quintic_bayesianPosterior_not_isDataConsistentPullback :
    IsProbabilityMeasure
      (bayesianPosterior volume uniformUnitIntervalNegOneOne
        (fun lam ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
          (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) (lam ^ 5)))) ∧
    ¬ IsDataConsistentPullback (fun x : ℝ ↦ x ^ 5)
      (volume.withDensity (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q)))
      (bayesianPosterior volume uniformUnitIntervalNegOneOne
        (fun lam ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
          (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) (lam ^ 5)))) := by
  let π_obs : ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
      (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q)
  let Z : ℝ≥0∞ := ∫⁻ lam, uniformUnitIntervalNegOneOne lam * π_obs (lam ^ 5) ∂volume
  let I : Set ℝ := Set.Ioo (-(1 / 100 : ℝ)) (1 / 100)
  have hZ_le : Z ≤ 10 := by
    calc
      Z ≤ ∫⁻ lam, uniformUnitIntervalNegOneOne lam * 10 ∂volume :=
          lintegral_mono fun lam ↦ mul_le_mul_of_nonneg_left
            (quintic_obs_trunc_le_ten (lam ^ 5)) zero_le
      _ = (∫⁻ lam, uniformUnitIntervalNegOneOne lam ∂volume) * 10 :=
          lintegral_mul_const' _ _ (by norm_num)
      _ = 1 * 10 := by
          have hprob := isProbabilityMeasure_uniformUnitIntervalNegOneOne.measure_univ
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
          rw [hprob]
      _ = 10 := one_mul 10
  have hZ_ne_top : Z ≠ ⊤ := (lt_of_le_of_lt hZ_le (by norm_num)).ne
  have hvol_I : volume I = ENNReal.ofReal (1 / 50 : ℝ) := by
    rw [Real.volume_Ioo]
    congr 1
    norm_num
  have hnum_ge : ENNReal.ofReal (1 / 100000 : ℝ) ≤
      ∫⁻ lam in I, uniformUnitIntervalNegOneOne lam * π_obs (lam ^ 5) ∂volume := by
    have hae : ∀ᵐ lam ∂volume.restrict I,
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / 1000 : ℝ) ≤
          uniformUnitIntervalNegOneOne lam * π_obs (lam ^ 5) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
      have hlam_Icc : lam ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases Set.mem_Ioo.mp hlam with ⟨hlo, hhi⟩
        exact ⟨by linarith, by linarith⟩
      rw [uniformUnitIntervalNegOneOne_apply, Set.indicator_of_mem hlam_Icc]
      exact mul_le_mul_of_nonneg_left (quintic_obs_trunc_lower_on_small hlam) zero_le
    have hconst : ∫⁻ _ in I, (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / 1000 : ℝ) ∂volume =
        ENNReal.ofReal (1 / 100000 : ℝ) := by
      rw [setLIntegral_const, hvol_I,
        show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      norm_num
    exact hconst ▸ lintegral_mono_ae hae
  have hZ_pos : 0 < Z :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num))
      (hnum_ge.trans (setLIntegral_le_lintegral _ _))
  refine ⟨isProbabilityMeasure_bayesianPosterior volume uniformUnitIntervalNegOneOne
    (fun lam ↦ π_obs (lam ^ 5)) hZ_pos hZ_ne_top, ?_⟩
  intro h
  let E : Set ℝ := Set.Ioo (-(1 / 100 : ℝ) ^ 5) ((1 / 100 : ℝ) ^ 5)
  have hE := h.apply (continuous_pow 5).measurable (measurableSet_Ioo : MeasurableSet E)
  have hpre : (fun x : ℝ ↦ x ^ 5) ⁻¹' E = I := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo, E, I]
    have hm : (-(1 / 100 : ℝ)) ^ 5 = -(1 / 100 : ℝ) ^ 5 := by ring
    rw [← hm]
    exact and_congr (pow_five_strictMono.lt_iff_lt (a := -(1 / 100 : ℝ)) (b := x))
      (pow_five_strictMono.lt_iff_lt (a := x) (b := 1 / 100))
  have hlhs_ge : ENNReal.ofReal (1 / 10 ^ 6 : ℝ) ≤
      bayesianPosterior volume uniformUnitIntervalNegOneOne (fun lam ↦ π_obs (lam ^ 5))
        ((fun x : ℝ ↦ x ^ 5) ⁻¹' E) := by
    rw [hpre, bayesianPosterior_apply_eq_div _ _ _ hZ_pos measurableSet_Ioo]
    calc
      ENNReal.ofReal (1 / 10 ^ 6 : ℝ) = ENNReal.ofReal (1 / 100000 : ℝ) / 10 := by
          rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
            ← ENNReal.ofReal_div_of_pos (by norm_num)]
          congr 1
          norm_num
      _ ≤ (∫⁻ lam in I, uniformUnitIntervalNegOneOne lam * π_obs (lam ^ 5) ∂volume) / 10 :=
          ENNReal.div_le_div_right hnum_ge 10
      _ ≤ (∫⁻ lam in I, uniformUnitIntervalNegOneOne lam * π_obs (lam ^ 5) ∂volume) / Z :=
          ENNReal.div_le_div_left hZ_le _
  have hrhs_le : (volume.withDensity π_obs) E ≤ ENNReal.ofReal (2 / 10 ^ 9 : ℝ) := by
    rw [withDensity_apply _ measurableSet_Ioo]
    have hvol_E : volume E = ENNReal.ofReal (2 / 10 ^ 10 : ℝ) := by
      rw [Real.volume_Ioo]
      congr 1
      norm_num
    calc
      ∫⁻ q in E, π_obs q ∂volume ≤ ∫⁻ _ in E, (10 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono_ae aemeasurable_const
            (ae_of_all _ fun q _ ↦ quintic_obs_trunc_le_ten q)
      _ = 10 * volume E := setLIntegral_const E 10
      _ = ENNReal.ofReal (2 / 10 ^ 9 : ℝ) := by
          rw [hvol_E, show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          norm_num
  have hcontr : ENNReal.ofReal (1 / 10 ^ 6 : ℝ) ≤ ENNReal.ofReal (2 / 10 ^ 9 : ℝ) :=
    hlhs_ge.trans (hE ▸ hrhs_le)
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontr
  norm_num at hcontr

end QuinticModeShift

end

end Papers.arxiv_2212_04587

end
