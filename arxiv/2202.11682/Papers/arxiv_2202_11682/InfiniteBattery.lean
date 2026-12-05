module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.Model
public import PaperLib.Probability.MonteCarlo.DiscreteRejection.GeometricCost

/-!
# Infinite-Battery Minimum AoI, Geometric Distribution, and Gibbs Rate Bound

Formalization of Section III-A (*Minimum AoI and Channel Capacity*, first part) of Omur Ozel,
Aylin Yener, and Sennur Ulukus, *"State Amplification and Masking While Timely Updating"*
(`arXiv:2202.11682v1`):

1. **Minimum peak and average AoI for infinite battery (Section III-A)**:
   minimum peak AoI $A_p^{\min,\infty} = 1 / q$ (`minPeakAoIInf`), fractional period weight
   $g_f = \lfloor 1 / q \rfloor + 1 - 1 / q$ (`fracProb`), minimum average AoI
   $A_a^{\min,\infty} = \frac{1}{2q} + \frac{q g_f (1 - g_f)}{2}$ (`minAvgAoIInf`), integer-period
   specialization $1 / q = k \in \mathbb{N} \implies A_a^{\min,\infty} = \frac{1}{2q}$, the
   canonical two-point optimal periodic distribution (`optimalPeriodicPMF`) supported on
   $\{\lfloor 1 / q \rfloor, \lfloor 1 / q \rfloor + 1\}$ simultaneously achieving
   $A_p = A_p^{\min,\infty}$ and $A_a = A_a^{\min,\infty}$, global optimality
   (`minPeakAoIInf_le_peakAoI`, `minAvgAoIInf_le_avgAoI`) across all energy-causal
   `InterUpdatePMF`, and deterministic periodic rigidity (`eq_pureInterUpdatePMF_of_avgAoI_le`).
2. **Geometric inter-update distribution, canonical `PMF.geometricPMF` bridge, and Gibbs bound**:
   geometric distribution $p(v) = \beta (1 - \beta)^{v - 1}$ on $\mathbb{N}_{\ge 1}$ (`geomPMF`,
   `geomInterUpdatePMF`), exact identification with `(PMF.geometricPMF ...).map (· + 1)`
   (`geomPMF_eq_map_geometricPMF`) and `(ProbabilityTheory.geometricMeasure ...).map (· + 1)`
   (`toMeasure_geomPMF`), exact closed-form moments, peak/average AoI, Shannon entropy
   $H_b(\beta) / \beta$, and timing rate $H_b(\beta)$ using
   `InformationTheory.realBinaryEntropyBits`, together with the Gibbs inequality proving
   $H(V) \le \mathbb{E}[V] H_b(1 / \mathbb{E}[V])$ and $R(V) \le H_b(1 / \mathbb{E}[V]) \le 1$
   for every `V : InterUpdatePMF`.

## Main declarations

- `minPeakAoIInf`, `minPeakAoIInf_def`, `minPeakAoIInf_pos`, `fracProb`, `fracProb_def`,
  `fracProb_pos`, `fracProb_le_one`, `minAvgAoIInf`, `minAvgAoIInf_def`,
  `fracProb_of_inv_eq_nat`, `minAvgAoIInf_of_inv_eq_nat`, `toNNReal_fracProb_add_one_sub`.
- `optimalPeriodicPMF`, `optimalPeriodicPMF_def`, `firstMoment_optimalPeriodicPMF`,
  `peakAoI_optimalPeriodicPMF`, `secondMoment_optimalPeriodicPMF`, `avgAoI_optimalPeriodicPMF`.
- `minPeakAoIInf_le_peakAoI`, `nat_sq_ge_linear`, `secondMoment_ge_linear_firstMoment`,
  `minAvgAoIInf_le_avgAoI`, `eq_pureInterUpdatePMF_of_avgAoI_le`,
  `timingRate_eq_zero_of_avgAoI_le`.
- `geomNatFun`, `geomNatFun_zero`, `geomNatFun_succ`, `hasSum_geomNatFun`, `geomPMF`,
  `geomPMF_apply`, `geomPMF_eq_map_geometricPMF`, `toMeasure_geomPMF`, `geomInterUpdatePMF`,
  `geomInterUpdatePMF_pmf`, `geomInterUpdatePMF_pmf_apply_succ`,
  `firstMoment_geomInterUpdatePMF`, `peakAoI_geomInterUpdatePMF`,
  `secondMoment_geomInterUpdatePMF`, `avgAoI_geomInterUpdatePMF`,
  `entropyBits_geomInterUpdatePMF`, `timingRate_geomInterUpdatePMF`.
- `entropyBits_le_firstMoment_mul_realBinaryEntropyBits`,
  `timingRate_le_realBinaryEntropyBits`, `timingRate_le_one`, `bddAbove_image_timingRate`.

## Source correspondence

Corresponds to `isit_final.tex`, Section III
(`\`), Subsection III-A (ll. 128–137):
- Minimum peak and average AoI, optimal periodic distribution, and global AoI optimality:
  `minPeakAoIInf`, `fracProb`, `minAvgAoIInf`, `fracProb_of_inv_eq_nat`,
  `minAvgAoIInf_of_inv_eq_nat`, `optimalPeriodicPMF`, `minPeakAoIInf_le_peakAoI`,
  `minAvgAoIInf_le_avgAoI`, `eq_pureInterUpdatePMF_of_avgAoI_le`.
- Geometric inter-update distribution and Gibbs upper bound on timing channel rate:
  `geomPMF`, `geomPMF_eq_map_geometricPMF`, `toMeasure_geomPMF`, `geomInterUpdatePMF`,
  `entropyBits_le_firstMoment_mul_realBinaryEntropyBits`,
  `timingRate_le_realBinaryEntropyBits`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_11682

open InterUpdatePMF

/-! ### 1. Minimum Peak AoI and Minimum Average AoI for Infinite Battery (Section III-A) -/

section MinimumAoIInfiniteBattery

/-- Minimum achievable single-letter average peak AoI $A_p^{\min,\infty} = \frac{1}{q}$ in the
infinite-battery regime under energy arrival rate $q$. -/
def minPeakAoIInf (q : ℝ) : ℝ :=
  1 / q

/-- Definitional unfolding of `minPeakAoIInf`. -/
lemma minPeakAoIInf_def (q : ℝ) : minPeakAoIInf q = 1 / q := by rfl

/-- Minimum peak AoI $A_p^{\min,\infty} = 1 / q$ is strictly positive for $q > 0$. -/
theorem minPeakAoIInf_pos {q : ℝ} (hq : 0 < q) : 0 < minPeakAoIInf q :=
  one_div_pos.mpr hq

/-- Fractional mixing probability $g_f = \lfloor 1 / q \rfloor + 1 - 1 / q$ assigned to the lower
integer period $\lfloor 1 / q \rfloor$ in the optimal two-period update policy. -/
def fracProb (q : ℝ) : ℝ :=
  (⌊1 / q⌋₊ : ℝ) + 1 - 1 / q

/-- Definitional unfolding of `fracProb`. -/
lemma fracProb_def (q : ℝ) : fracProb q = (⌊1 / q⌋₊ : ℝ) + 1 - 1 / q := by rfl

/-- The fractional mixing probability $g_f = \lfloor 1 / q \rfloor + 1 - 1 / q$ is strictly
positive ($0 < g_f$). -/
theorem fracProb_pos (q : ℝ) : 0 < fracProb q := by
  rw [fracProb_def]
  linarith [Nat.lt_floor_add_one (1 / q)]

/-- For $q > 0$, the fractional mixing probability $g_f$ satisfies $g_f \le 1$. -/
theorem fracProb_le_one {q : ℝ} (hq : 0 < q) : fracProb q ≤ 1 := by
  rw [fracProb_def]
  have hfloor : (⌊1 / q⌋₊ : ℝ) ≤ 1 / q := Nat.floor_le (one_div_nonneg.mpr hq.le)
  linarith

/-- Minimum achievable single-letter average AoI
$A_a^{\min,\infty} = \frac{1}{2q} + \frac{q g_f (1 - g_f)}{2}$ in the infinite-battery regime. -/
def minAvgAoIInf (q : ℝ) : ℝ :=
  1 / (2 * q) + q * fracProb q * (1 - fracProb q) / 2

/-- Definitional unfolding of `minAvgAoIInf`. -/
lemma minAvgAoIInf_def (q : ℝ) :
    minAvgAoIInf q = 1 / (2 * q) + q * fracProb q * (1 - fracProb q) / 2 := by rfl

/-- When $1 / q = k \in \mathbb{N}$ is an integer, the mixing weight $g_f$ equals $1$. -/
theorem fracProb_of_inv_eq_nat {q : ℝ} {k : ℕ} (hk : 1 / q = (k : ℝ)) :
    fracProb q = 1 := by
  rw [fracProb_def, hk, Nat.floor_natCast]
  ring

/-- When $1 / q = k \in \mathbb{N}$ is an integer, the discrete-time additive penalty vanishes and
$A_a^{\min,\infty} = \frac{1}{2q}$. -/
theorem minAvgAoIInf_of_inv_eq_nat {q : ℝ} {k : ℕ} (hk : 1 / q = (k : ℝ)) :
    minAvgAoIInf q = 1 / (2 * q) := by
  rw [minAvgAoIInf_def, fracProb_of_inv_eq_nat hk]
  ring

/-- For $0 < q$, the `NNReal` mixing weights `Real.toNNReal (fracProb q)` and
`Real.toNNReal (1 - fracProb q)` sum to $1$. -/
lemma toNNReal_fracProb_add_one_sub {q : ℝ} (hq0 : 0 < q) :
    Real.toNNReal (fracProb q) + Real.toNNReal (1 - fracProb q) = 1 := by
  ext
  have h1 : 0 ≤ fracProb q := (fracProb_pos q).le
  have h2 : 0 ≤ 1 - fracProb q := sub_nonneg.mpr (fracProb_le_one hq0)
  simp [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]

/-- Canonical two-point optimal periodic inter-update distribution supported on
$\{\lfloor 1 / q \rfloor, \lfloor 1 / q \rfloor + 1\}$ with probabilities $g_f$ and $1 - g_f$ for
$0 < q \le 1$. -/
def optimalPeriodicPMF (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) : InterUpdatePMF :=
  mixInterUpdatePMF (toNNReal_fracProb_add_one_sub hq0)
    (pureInterUpdatePMF ⌊1 / q⌋₊ (Nat.le_floor (by norm_cast; exact one_le_one_div hq0 hq1)))
    (pureInterUpdatePMF (⌊1 / q⌋₊ + 1) (by omega))

/-- Definitional unfolding of `optimalPeriodicPMF`. -/
lemma optimalPeriodicPMF_def (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    optimalPeriodicPMF q hq0 hq1 =
      mixInterUpdatePMF (toNNReal_fracProb_add_one_sub hq0)
        (pureInterUpdatePMF ⌊1 / q⌋₊ (Nat.le_floor (by norm_cast; exact one_le_one_div hq0 hq1)))
        (pureInterUpdatePMF (⌊1 / q⌋₊ + 1) (by omega)) := by rfl

/-- The optimal periodic distribution has expected inter-update duration $\mathbb{E}[V] = 1 / q$. -/
@[simp, grind =] theorem firstMoment_optimalPeriodicPMF (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (optimalPeriodicPMF q hq0 hq1).firstMoment = 1 / q := by
  have h1 : 0 ≤ fracProb q := (fracProb_pos q).le
  have h2 : 0 ≤ 1 - fracProb q := sub_nonneg.mpr (fracProb_le_one hq0)
  simp only [optimalPeriodicPMF_def, firstMoment_mixInterUpdatePMF, firstMoment_pureInterUpdatePMF,
    Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2, Nat.cast_add, Nat.cast_one]
  rw [fracProb_def]
  ring

/-- The optimal periodic distribution achieves the minimum peak AoI
$A_p = A_p^{\min,\infty} = 1 / q$. -/
@[simp, grind =] theorem peakAoI_optimalPeriodicPMF (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (optimalPeriodicPMF q hq0 hq1).peakAoI = minPeakAoIInf q := by
  rw [peakAoI_def, firstMoment_optimalPeriodicPMF, minPeakAoIInf_def]

/-- Closed-form second moment of the optimal periodic distribution:
$\mathbb{E}[V^2] = (2 \lfloor 1 / q \rfloor + 1) \frac{1}{q} -
\lfloor 1 / q \rfloor (\lfloor 1 / q \rfloor + 1)$. -/
theorem secondMoment_optimalPeriodicPMF (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (optimalPeriodicPMF q hq0 hq1).secondMoment =
      (2 * (⌊1 / q⌋₊ : ℝ) + 1) * (1 / q) - (⌊1 / q⌋₊ : ℝ) * ((⌊1 / q⌋₊ : ℝ) + 1) := by
  have h1 : 0 ≤ fracProb q := (fracProb_pos q).le
  have h2 : 0 ≤ 1 - fracProb q := sub_nonneg.mpr (fracProb_le_one hq0)
  simp only [optimalPeriodicPMF_def, secondMoment_mixInterUpdatePMF,
    secondMoment_pureInterUpdatePMF,
    Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2, Nat.cast_add, Nat.cast_one]
  rw [fracProb_def]
  ring

/-- The optimal periodic distribution achieves the minimum average AoI
$A_a = A_a^{\min,\infty} = \frac{1}{2q} + \frac{q g_f (1 - g_f)}{2}$. -/
@[simp, grind =] theorem avgAoI_optimalPeriodicPMF (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (optimalPeriodicPMF q hq0 hq1).avgAoI = minAvgAoIInf q := by
  have hq_ne : q ≠ 0 := hq0.ne'
  rw [avgAoI_def, secondMoment_optimalPeriodicPMF, firstMoment_optimalPeriodicPMF, minAvgAoIInf_def,
    fracProb_def]
  field_simp
  ring

/-- For $q > 0$, any inter-update distribution satisfying the long-term energy causality
constraint $1 / q \le \mathbb{E}[V]$ has peak AoI at least $A_p^{\min,\infty} = 1 / q$. -/
theorem minPeakAoIInf_le_peakAoI {q : ℝ} (hq0 : 0 < q) {V : InterUpdatePMF}
    (hcausal : 1 / q ≤ V.firstMoment) :
    minPeakAoIInf q ≤ V.peakAoI := by
  have hmul : 1 ≤ V.firstMoment * q := (div_le_iff₀ hq0).mp hcausal
  rw [minPeakAoIInf_def, peakAoI_def, div_le_iff₀ hq0]
  exact hmul

/-- Pointwise integer convexity inequality: for all $k, v \in \mathbb{N}$,
$(2k + 1) v - k(k + 1) \le v^2$, with equality at $v \in \{k, k + 1\}$. -/
theorem nat_sq_ge_linear (k v : ℕ) :
    (2 * (k : ℝ) + 1) * (v : ℝ) - (k : ℝ) * ((k : ℝ) + 1) ≤ (v : ℝ) ^ 2 := by
  have hfact : (v : ℝ) ^ 2 - ((2 * (k : ℝ) + 1) * (v : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) =
      ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - ((k : ℝ) + 1)) := by ring
  suffices h : 0 ≤ ((v : ℝ) - (k : ℝ)) * ((v : ℝ) - ((k : ℝ) + 1)) by linarith
  rcases le_or_gt v k with hvk | hkv
  · have h1 : (v : ℝ) - (k : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hvk)
    have h2 : (v : ℝ) - ((k : ℝ) + 1) ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have hkv' : k + 1 ≤ v := hkv
    have h2 : 0 ≤ (v : ℝ) - ((k : ℝ) + 1) := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hkv'
      push_cast at this
      linarith
    have h1 : 0 ≤ (v : ℝ) - (k : ℝ) := by linarith
    exact mul_nonneg h1 h2

/-- Supporting-secant lower bound on the second moment of any inter-update distribution: for every
$k \in \mathbb{N}$, $(2k + 1) \mathbb{E}[V] - k(k + 1) \le \mathbb{E}[V^2]$. -/
theorem secondMoment_ge_linear_firstMoment (V : InterUpdatePMF) (k : ℕ) :
    (2 * (k : ℝ) + 1) * V.firstMoment - (k : ℝ) * ((k : ℝ) + 1) ≤ V.secondMoment := by
  have hsum1 : Summable (fun v : ℕ ↦ (2 * (k : ℝ) + 1) * ((V.pmf v).toReal * (v : ℝ))) :=
    V.summable_firstMoment.mul_left (2 * (k : ℝ) + 1)
  have hsum2 : Summable (fun v : ℕ ↦ (k : ℝ) * ((k : ℝ) + 1) * (V.pmf v).toReal) :=
    (summable_toReal_pmf V.pmf).mul_left ((k : ℝ) * ((k : ℝ) + 1))
  have hlhs : (2 * (k : ℝ) + 1) * V.firstMoment - (k : ℝ) * ((k : ℝ) + 1) =
      ∑' v : ℕ, ((2 * (k : ℝ) + 1) * ((V.pmf v).toReal * (v : ℝ)) -
        (k : ℝ) * ((k : ℝ) + 1) * (V.pmf v).toReal) := by
    rw [hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left, tsum_toReal_pmf, mul_one,
      firstMoment_def]
  rw [hlhs, secondMoment_def]
  refine (hsum1.sub hsum2).tsum_le_tsum (fun v ↦ ?_) V.summable_secondMoment
  have hterm : (2 * (k : ℝ) + 1) * ((V.pmf v).toReal * (v : ℝ)) -
      (k : ℝ) * ((k : ℝ) + 1) * (V.pmf v).toReal =
      (V.pmf v).toReal * ((2 * (k : ℝ) + 1) * (v : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) := by ring
  rw [hterm]
  exact mul_le_mul_of_nonneg_left (nat_sq_ge_linear k v) ENNReal.toReal_nonneg

/-- Global optimality of $A_a^{\min,\infty}$: any inter-update distribution satisfying the long-term
energy causality constraint $1 / q \le \mathbb{E}[V]$ has average AoI at least `minAvgAoIInf q`. -/
theorem minAvgAoIInf_le_avgAoI {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {V : InterUpdatePMF}
    (hcausal : 1 / q ≤ V.firstMoment) :
    minAvgAoIInf q ≤ V.avgAoI := by
  let k := ⌊1 / q⌋₊
  have hsec := secondMoment_ge_linear_firstMoment V k
  have hopt_avg := avgAoI_optimalPeriodicPMF q hq0 hq1
  have hopt_first := firstMoment_optimalPeriodicPMF q hq0 hq1
  have hopt_sec := secondMoment_optimalPeriodicPMF q hq0 hq1
  rw [← hopt_avg, avgAoI_def, avgAoI_def, hopt_first, hopt_sec]
  have hq_inv_pos : 0 < 1 / q := one_div_pos.mpr hq0
  have hV_pos : 0 < V.firstMoment := V.firstMoment_pos
  rw [div_le_div_iff₀ (mul_pos zero_lt_two hq_inv_pos) (mul_pos zero_lt_two hV_pos)]
  have hk_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
  nlinarith

/-- Deterministic period rigidity at an integer inverse rate $k \ge 1$: if $\mathbb{E}[V] \ge k$ and
$A_a(V) \le k / 2$, then $V$ is necessarily the deterministic point-mass distribution
`pureInterUpdatePMF k hk`. -/
theorem eq_pureInterUpdatePMF_of_avgAoI_le {k : ℕ} (hk : 1 ≤ k) {V : InterUpdatePMF}
    (hmean : (k : ℝ) ≤ V.firstMoment) (havg : V.avgAoI ≤ (k : ℝ) / 2) :
    V = pureInterUpdatePMF k hk := by
  have hsec_le : V.secondMoment ≤ (k : ℝ) * V.firstMoment := by
    have h := (V.avgAoI_le_iff ((k : ℝ) / 2)).mp havg
    linarith
  have hsum_sq : Summable (fun v : ℕ ↦ (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2) := by
    have hfun : (fun v : ℕ ↦ (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2) =
        fun v : ℕ ↦ ((V.pmf v).toReal * (v : ℝ) ^ 2 -
          2 * (k : ℝ) * ((V.pmf v).toReal * (v : ℝ))) +
          (k : ℝ) ^ 2 * (V.pmf v).toReal := by
      ext v; ring
    rw [hfun]
    exact (V.summable_secondMoment.sub (V.summable_firstMoment.mul_left _)).add
      ((summable_toReal_pmf V.pmf).mul_left _)
  have htsum_le : (∑' v : ℕ, (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2) ≤ 0 := by
    have hfun : (fun v : ℕ ↦ (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2) =
        fun v : ℕ ↦ ((V.pmf v).toReal * (v : ℝ) ^ 2 -
          2 * (k : ℝ) * ((V.pmf v).toReal * (v : ℝ))) +
          (k : ℝ) ^ 2 * (V.pmf v).toReal := by
      ext v; ring
    have hs1 := V.summable_secondMoment
    have hs2 := V.summable_firstMoment.mul_left (2 * (k : ℝ))
    have hs3 := (summable_toReal_pmf V.pmf).mul_left ((k : ℝ) ^ 2)
    rw [hfun, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
      tsum_toReal_pmf, mul_one, ← secondMoment_def, ← firstMoment_def]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hvanish : ∀ v : ℕ, v ≠ k → V.pmf v = 0 := by
    intro v hvk
    have hterm_le : (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2 ≤ 0 :=
      (hsum_sq.le_tsum v fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).trans htsum_le
    have hterm_ge : 0 ≤ (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2 :=
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hterm_zero : (V.pmf v).toReal * ((v : ℝ) - (k : ℝ)) ^ 2 = 0 :=
      le_antisymm hterm_le hterm_ge
    have hsq_ne : ((v : ℝ) - (k : ℝ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast hvk))
    have htoReal : (V.pmf v).toReal = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_right hsq_ne
    exact (ENNReal.toReal_eq_zero_iff (V.pmf v)).mp htoReal |>.resolve_right (V.pmf.apply_ne_top v)
  have hpmf_k : V.pmf k = 1 := by
    rw [← V.pmf.tsum_coe, tsum_eq_single k (fun v hvk ↦ hvanish v hvk)]
  ext v
  rw [pureInterUpdatePMF_pmf, PMF.pure_apply]
  split_ifs with hvk
  · subst hvk; exact hpmf_k
  · exact hvanish v hvk

/-- When $1 / q = k \in \mathbb{N}$ ($k \ge 1$), any inter-update distribution with
$\mathbb{E}[V] \ge k$ and $A_a(V) \le k / 2$ has zero timing rate. -/
theorem timingRate_eq_zero_of_avgAoI_le {k : ℕ} (hk : 1 ≤ k) {V : InterUpdatePMF}
    (hmean : (k : ℝ) ≤ V.firstMoment) (havg : V.avgAoI ≤ (k : ℝ) / 2) :
    V.timingRate = 0 := by
  rw [eq_pureInterUpdatePMF_of_avgAoI_le hk hmean havg, timingRate_pureInterUpdatePMF]

end MinimumAoIInfiniteBattery

/-! ### 2. Geometric Inter-Update Distribution and Gibbs Maximum-Entropy Bound -/

section GeometricAndGibbsBound

private lemma norm_one_sub_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ‖1 - β‖ < 1 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hβ1)]
  linarith

private lemma hasSum_geom_prob {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (fun n : ℕ ↦ β * (1 - β) ^ n) 1 := by
  have h := (hasSum_geometric_of_norm_lt_one (norm_one_sub_lt_one hβ0 hβ1)).mul_left β
  rwa [sub_sub_cancel, mul_inv_cancel₀ hβ0.ne'] at h

private lemma hasSum_geom_firstMoment {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (fun n : ℕ ↦ (β * (1 - β) ^ n) * ((n + 1 : ℕ) : ℝ)) (1 / β) := by
  have hr := norm_one_sub_lt_one hβ0 hβ1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h0 := hasSum_geometric_of_norm_lt_one hr
  have hcomb := (h1.add h0).mul_left β
  have hfun : (fun n : ℕ ↦ β * ((n : ℝ) * (1 - β) ^ n + (1 - β) ^ n)) =
      fun n : ℕ ↦ (β * (1 - β) ^ n) * ((n + 1 : ℕ) : ℝ) := by
    ext n; push_cast; ring
  have hval : β * ((1 - β) / (1 - (1 - β)) ^ 2 + (1 - (1 - β))⁻¹) = 1 / β := by
    have hβ_ne : β ≠ 0 := hβ0.ne'
    rw [sub_sub_cancel]
    field_simp
    ring
  rwa [hfun, hval] at hcomb

private lemma hasSum_geom_secondMoment {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (fun n : ℕ ↦ (β * (1 - β) ^ n) * ((n + 1 : ℕ) : ℝ) ^ 2) ((2 - β) / β ^ 2) := by
  have hr := norm_one_sub_lt_one hβ0 hβ1
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 2
  have h0 := hasSum_geometric_of_norm_lt_one hr
  have hcomb := ((h2.add h1).add h0).mul_left β
  have hfun : (fun n : ℕ ↦
      β * ((n : ℝ) ^ 2 * (1 - β) ^ n + 2 * ((n : ℝ) * (1 - β) ^ n) + (1 - β) ^ n)) =
      fun n : ℕ ↦ (β * (1 - β) ^ n) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    ext n; push_cast; ring
  have hval : β * ((1 - β) * (1 + (1 - β)) / (1 - (1 - β)) ^ 3 +
      2 * ((1 - β) / (1 - (1 - β)) ^ 2) + (1 - (1 - β))⁻¹) = (2 - β) / β ^ 2 := by
    have hβ_ne : β ≠ 0 := hβ0.ne'
    rw [sub_sub_cancel]
    field_simp
    ring
  rwa [hfun, hval] at hcomb

private lemma hasSum_geom_entropy {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (fun n : ℕ ↦ Real.negMulLog (β * (1 - β) ^ n))
      (InformationTheory.realBinaryEntropy β / β) := by
  rcases hβ1.eq_or_lt with rfl | hβ1'
  · simp only [InformationTheory.realBinaryEntropy_one, zero_div]
    have hfun : (fun n : ℕ ↦ Real.negMulLog (1 * (1 - (1 : ℝ)) ^ n)) = fun _ ↦ 0 := by
      ext (_ | n) <;> simp
    rw [hfun]
    exact hasSum_zero
  · have hr := norm_one_sub_lt_one hβ0 hβ1
    have h0 := (hasSum_geometric_of_norm_lt_one hr).mul_left (-β * Real.log β)
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (-β * Real.log (1 - β))
    have hcomb := h0.add h1
    have hfun : (fun n : ℕ ↦
        -β * Real.log β * (1 - β) ^ n + -β * Real.log (1 - β) * ((n : ℝ) * (1 - β) ^ n)) =
        fun n : ℕ ↦ Real.negMulLog (β * (1 - β) ^ n) := by
      ext n
      have hpos : 0 < (1 - β) ^ n := pow_pos (sub_pos.mpr hβ1') n
      simp only [Real.negMulLog, Real.log_mul hβ0.ne' hpos.ne', Real.log_pow]
      ring
    have hval : -β * Real.log β * (1 - (1 - β))⁻¹ +
        -β * Real.log (1 - β) * ((1 - β) / (1 - (1 - β)) ^ 2) =
        InformationTheory.realBinaryEntropy β / β := by
      have hβ_ne : β ≠ 0 := hβ0.ne'
      rw [sub_sub_cancel, InformationTheory.realBinaryEntropy_def, Real.negMulLog, Real.negMulLog]
      field_simp
    rwa [hfun, hval] at hcomb

/-- Raw probability mass function on $\mathbb{N}$ of the geometric distribution on
$\mathbb{N}_{\ge 1}$ with parameter $\beta \in (0, 1]$. -/
def geomNatFun (β : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => ENNReal.ofReal (β * (1 - β) ^ n)

@[simp, grind =] lemma geomNatFun_zero (β : ℝ) : geomNatFun β 0 = 0 := by rfl

@[simp, grind =] lemma geomNatFun_succ (β : ℝ) (n : ℕ) :
    geomNatFun β (n + 1) = ENNReal.ofReal (β * (1 - β) ^ n) := by rfl

private lemma toReal_ofReal_geom {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) :
    (ENNReal.ofReal (β * (1 - β) ^ n)).toReal = β * (1 - β) ^ n :=
  ENNReal.toReal_ofReal (mul_nonneg hβ0.le (pow_nonneg (sub_nonneg.mpr hβ1) n))

/-- The raw geometric mass function `geomNatFun β` sums to $1$ over $\mathbb{N}$ for
$\beta \in (0, 1]$. -/
lemma hasSum_geomNatFun {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (geomNatFun β) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, tsum_eq_zero_add' CompleteLattice.summable,
    geomNatFun_zero, zero_add]
  simp only [geomNatFun_succ]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg hβ0.le (pow_nonneg (sub_nonneg.mpr hβ1) n))
    (hasSum_geom_prob hβ0 hβ1).summable, (hasSum_geom_prob hβ0 hβ1).tsum_eq, ENNReal.ofReal_one]

/-- Underlying `PMF ℕ` of the geometric inter-update distribution on $\mathbb{N}_{\ge 1}$ with
parameter $\beta \in (0, 1]$. -/
def geomPMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) : PMF ℕ :=
  ⟨geomNatFun β, hasSum_geomNatFun hβ0 hβ1⟩

@[simp, grind =] lemma geomPMF_apply (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (v : ℕ) :
    geomPMF β hβ0 hβ1 v = geomNatFun β v := by rfl

/-- Canonical identification of `geomPMF β` with the shifted PaperLib geometric distribution
`(PMF.geometricPMF (ENNReal.ofReal β) ...).map (· + 1)`. -/
theorem geomPMF_eq_map_geometricPMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    geomPMF β hβ0 hβ1 =
      (PMF.geometricPMF (ENNReal.ofReal β) (ENNReal.ofReal_pos.mpr hβ0)
        (ENNReal.ofReal_le_one.mpr hβ1)).map (· + 1) := by
  ext v
  rw [geomPMF_apply, PMF.map_apply]
  cases v with
  | zero =>
    simp [geomNatFun_zero]
  | succ n =>
    rw [geomNatFun_succ, tsum_eq_single n]
    · simp only [↓reduceIte, PMF.geometricPMF_apply]
      have hsub : 1 - ENNReal.ofReal β = ENNReal.ofReal (1 - β) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hβ0.le]
      rw [hsub, ← ENNReal.ofReal_pow (sub_nonneg.mpr hβ1),
        ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hβ1) n), mul_comm]
    · intro k hk
      simp [hk.symm]

/-- Measure-theoretic identification of `(geomPMF β hβ0 hβ1).toMeasure` with the shifted
Mathlib geometric measure `(ProbabilityTheory.geometricMeasure ...).map (· + 1)`. -/
theorem toMeasure_geomPMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomPMF β hβ0 hβ1).toMeasure =
      (ProbabilityTheory.geometricMeasure
        (PMF.geometricUnitInterval (ENNReal.ofReal β)
          (ENNReal.ofReal_le_one.mpr hβ1))).map (· + 1) := by
  rw [geomPMF_eq_map_geometricPMF, ← PMF.toMeasure_geometricPMF,
    PMF.toMeasure_map (· + 1) _ measurable_from_top]

/-- Geometric inter-update distribution on $\mathbb{N}_{\ge 1}$ with success parameter
$\beta \in (0, 1]$: $p(0) = 0$ and $p(n + 1) = \beta (1 - \beta)^n$. -/
def geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) : InterUpdatePMF where
  pmf := geomPMF β hβ0 hβ1
  apply_zero := rfl
  summable_firstMoment := by
    rw [← summable_nat_add_iff 1]
    simpa [toReal_ofReal_geom hβ0 hβ1] using (hasSum_geom_firstMoment hβ0 hβ1).summable
  summable_secondMoment := by
    rw [← summable_nat_add_iff 1]
    simpa [toReal_ofReal_geom hβ0 hβ1] using (hasSum_geom_secondMoment hβ0 hβ1).summable
  summable_entropy := by
    rw [← summable_nat_add_iff 1]
    simpa [toReal_ofReal_geom hβ0 hβ1] using (hasSum_geom_entropy hβ0 hβ1).summable

@[simp, grind =] lemma geomInterUpdatePMF_pmf (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).pmf = geomPMF β hβ0 hβ1 := by rfl

/-- Pointwise evaluation of `(geomInterUpdatePMF β hβ0 hβ1).pmf` at `n + 1`. -/
@[grind =] theorem geomInterUpdatePMF_pmf_apply_succ (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (n : ℕ) :
    (geomInterUpdatePMF β hβ0 hβ1).pmf (n + 1) = ENNReal.ofReal (β * (1 - β) ^ n) := by rfl

/-- First moment of the geometric inter-update distribution: $\mathbb{E}[V] = 1 / \beta$. -/
@[simp, grind =] theorem firstMoment_geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).firstMoment = 1 / β := by
  rw [firstMoment_def]
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' 1]
  simpa [geomInterUpdatePMF_pmf, toReal_ofReal_geom hβ0 hβ1] using hasSum_geom_firstMoment hβ0 hβ1

/-- Peak AoI of the geometric inter-update distribution: $A_p = 1 / \beta$. -/
@[simp, grind =] theorem peakAoI_geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).peakAoI = 1 / β := by
  rw [peakAoI_def, firstMoment_geomInterUpdatePMF]

/-- Second moment of the geometric inter-update distribution:
$\mathbb{E}[V^2] = \frac{2 - \beta}{\beta^2}$. -/
@[simp, grind =] theorem secondMoment_geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).secondMoment = (2 - β) / β ^ 2 := by
  rw [secondMoment_def]
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' 1]
  simpa [geomInterUpdatePMF_pmf, toReal_ofReal_geom hβ0 hβ1] using hasSum_geom_secondMoment hβ0 hβ1

/-- Average AoI of the geometric inter-update distribution:
$A_a = \frac{2 - \beta}{2 \beta}$. -/
@[simp, grind =] theorem avgAoI_geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).avgAoI = (2 - β) / (2 * β) := by
  have hβ_ne : β ≠ 0 := hβ0.ne'
  rw [avgAoI_def, secondMoment_geomInterUpdatePMF, firstMoment_geomInterUpdatePMF]
  field_simp

/-- Discrete Shannon entropy in bits of the geometric inter-update distribution:
$H(V) = \frac{H_b(\beta)}{\beta}$. -/
@[simp, grind =] theorem entropyBits_geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).entropyBits = InformationTheory.realBinaryEntropyBits β / β := by
  rw [entropyBits_def, InformationTheory.realBinaryEntropyBits_def, div_right_comm]
  congr 1
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' 1]
  simpa [geomInterUpdatePMF_pmf, toReal_ofReal_geom hβ0 hβ1] using hasSum_geom_entropy hβ0 hβ1

/-- Timing channel information rate of the geometric inter-update distribution:
$R = \frac{H(V)}{\mathbb{E}[V]} = H_b(\beta)$. -/
@[simp, grind =] theorem timingRate_geomInterUpdatePMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (geomInterUpdatePMF β hβ0 hβ1).timingRate = InformationTheory.realBinaryEntropyBits β := by
  rw [timingRate_def, entropyBits_geomInterUpdatePMF, firstMoment_geomInterUpdatePMF, one_div,
    div_inv_eq_mul, div_mul_cancel₀ _ hβ0.ne']

private lemma negMulLog_le_geom_cross {p β : ℝ} (hp : 0 ≤ p) (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) :
    Real.negMulLog p ≤
      -p * (Real.log β + (n : ℝ) * Real.log (1 - β)) + (β * (1 - β) ^ n - p) := by
  have hq : 0 < β * (1 - β) ^ n := mul_pos hβ0 (pow_pos (sub_pos.mpr hβ1) n)
  rcases hp.eq_or_lt with rfl | hp'
  · simp [hq.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp')
    have hmul : p * Real.log (β * (1 - β) ^ n / p) ≤ β * (1 - β) ^ n - p := by
      have h := mul_le_mul_of_nonneg_left hlog hp'.le
      rwa [mul_sub, mul_div_cancel₀ _ hp'.ne', mul_one] at h
    rw [Real.log_div hq.ne' hp'.ne', Real.log_mul hβ0.ne' (pow_pos (sub_pos.mpr hβ1) n).ne',
      Real.log_pow] at hmul
    simp only [Real.negMulLog]
    linarith

private lemma eq_pureInterUpdatePMF_one_of_firstMoment_le_one {V : InterUpdatePMF}
    (h : V.firstMoment ≤ 1) :
    V = pureInterUpdatePMF 1 le_rfl := by
  refine eq_pureInterUpdatePMF_of_avgAoI_le le_rfl (by exact_mod_cast V.one_le_firstMoment) ?_
  have h1 : V.firstMoment = 1 := le_antisymm h V.one_le_firstMoment
  have hdiff : Summable (fun v : ℕ ↦ (V.pmf v).toReal * (v : ℝ) - (V.pmf v).toReal) :=
    V.summable_firstMoment.sub (summable_toReal_pmf V.pmf)
  have htsum_diff : (∑' v : ℕ, ((V.pmf v).toReal * (v : ℝ) - (V.pmf v).toReal)) = 0 := by
    rw [V.summable_firstMoment.tsum_sub (summable_toReal_pmf V.pmf), ← firstMoment_def,
      tsum_toReal_pmf, h1, sub_self]
  have hterm_zero : ∀ v : ℕ, (V.pmf v).toReal * (v : ℝ) - (V.pmf v).toReal = 0 := by
    intro v
    have hle : (V.pmf v).toReal * (v : ℝ) - (V.pmf v).toReal ≤ 0 :=
      (hdiff.le_tsum v fun u _ ↦ sub_nonneg.mpr (V.toReal_le_mul_self u)).trans htsum_diff.le
    exact le_antisymm hle (sub_nonneg.mpr (V.toReal_le_mul_self v))
  have hsec : V.secondMoment = 1 := by
    rw [secondMoment_def, ← h1, firstMoment_def]
    congr 1; ext v
    have hv := hterm_zero v
    have hfac : (V.pmf v).toReal * ((v : ℝ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hp0 | hv1
    · simp [hp0]
    · have hv' : (v : ℝ) = 1 := sub_eq_zero.mp hv1
      simp [hv']
  rw [avgAoI_def, hsec, h1]
  norm_num

/-- Gibbs maximum-entropy bound on `InterUpdatePMF`: among all positive integer inter-update
distributions with a given mean $\mathbb{E}[V]$, the geometric distribution maximizes the discrete
Shannon entropy, yielding
$H(V) \le \mathbb{E}[V] \cdot \mathrm{realBinaryEntropyBits}(1 / \mathbb{E}[V])$. -/
theorem entropyBits_le_firstMoment_mul_realBinaryEntropyBits (V : InterUpdatePMF) :
    V.entropyBits ≤
      V.firstMoment * InformationTheory.realBinaryEntropyBits (1 / V.firstMoment) := by
  rcases V.one_le_firstMoment.eq_or_lt with h1 | hgt
  · rw [eq_pureInterUpdatePMF_one_of_firstMoment_le_one h1.symm.le]
    simp [InformationTheory.realBinaryEntropyBits_one]
  · let β := 1 / V.firstMoment
    have hβ0 : 0 < β := one_div_pos.mpr V.firstMoment_pos
    have hβ1 : β < 1 := (div_lt_one V.firstMoment_pos).mpr hgt
    have hsum_ent : Summable (fun n : ℕ ↦ Real.negMulLog (V.pmf (n + 1)).toReal) :=
      (summable_nat_add_iff 1).mpr V.summable_entropy
    have hsum_p : Summable (fun n : ℕ ↦ (V.pmf (n + 1)).toReal) :=
      (summable_nat_add_iff 1).mpr (summable_toReal_pmf V.pmf)
    have hsum_m1 : Summable (fun n : ℕ ↦ (V.pmf (n + 1)).toReal * ((n + 1 : ℕ) : ℝ)) :=
      (summable_nat_add_iff 1).mpr V.summable_firstMoment
    have hsum_n : Summable (fun n : ℕ ↦ (V.pmf (n + 1)).toReal * (n : ℝ)) := by
      have hfun : (fun n : ℕ ↦ (V.pmf (n + 1)).toReal * (n : ℝ)) =
          fun n : ℕ ↦ (V.pmf (n + 1)).toReal * ((n + 1 : ℕ) : ℝ) - (V.pmf (n + 1)).toReal := by
        ext n; push_cast; ring
      rw [hfun]
      exact hsum_m1.sub hsum_p
    have hsum_q : Summable (fun n : ℕ ↦ β * (1 - β) ^ n) :=
      (hasSum_geom_prob hβ0 hβ1.le).summable
    have hsum_rhs : Summable (fun n : ℕ ↦
        -(V.pmf (n + 1)).toReal * (Real.log β + (n : ℝ) * Real.log (1 - β)) +
          (β * (1 - β) ^ n - (V.pmf (n + 1)).toReal)) := by
      have hfun : (fun n : ℕ ↦
          -(V.pmf (n + 1)).toReal * (Real.log β + (n : ℝ) * Real.log (1 - β)) +
            (β * (1 - β) ^ n - (V.pmf (n + 1)).toReal)) =
          fun n : ℕ ↦ (-Real.log β * (V.pmf (n + 1)).toReal +
            -Real.log (1 - β) * ((V.pmf (n + 1)).toReal * (n : ℝ))) +
            (β * (1 - β) ^ n - (V.pmf (n + 1)).toReal) := by
        ext n; ring
      rw [hfun]
      exact ((hsum_p.mul_left _).add (hsum_n.mul_left _)).add (hsum_q.sub hsum_p)
    have htsum_ent : (∑' v : ℕ, Real.negMulLog (V.pmf v).toReal) =
        ∑' n : ℕ, Real.negMulLog (V.pmf (n + 1)).toReal := by
      rw [← V.summable_entropy.sum_add_tsum_nat_add 1]
      simp
    have htsum_p : (∑' n : ℕ, (V.pmf (n + 1)).toReal) = 1 := by
      have h := (summable_toReal_pmf V.pmf).sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, V.toReal_apply_zero, zero_add, tsum_toReal_pmf] at h
      exact h
    have htsum_m1 : (∑' n : ℕ, (V.pmf (n + 1)).toReal * ((n + 1 : ℕ) : ℝ)) = V.firstMoment := by
      have h := V.summable_firstMoment.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, V.toReal_apply_zero, zero_mul, zero_add] at h
      rw [firstMoment_def]
      exact h
    have htsum_n : (∑' n : ℕ, (V.pmf (n + 1)).toReal * (n : ℝ)) = V.firstMoment - 1 := by
      have hfun : (fun n : ℕ ↦ (V.pmf (n + 1)).toReal * (n : ℝ)) =
          fun n : ℕ ↦ (V.pmf (n + 1)).toReal * ((n + 1 : ℕ) : ℝ) - (V.pmf (n + 1)).toReal := by
        ext n; push_cast; ring
      rw [hfun, hsum_m1.tsum_sub hsum_p, htsum_m1, htsum_p]
    have hle := hsum_ent.tsum_le_tsum
      (fun n ↦ negMulLog_le_geom_cross ENNReal.toReal_nonneg hβ0 hβ1 n) hsum_rhs
    have hrhs_eval : (∑' n : ℕ,
        (-(V.pmf (n + 1)).toReal * (Real.log β + (n : ℝ) * Real.log (1 - β)) +
          (β * (1 - β) ^ n - (V.pmf (n + 1)).toReal))) =
        V.firstMoment * InformationTheory.realBinaryEntropy β := by
      have hfun : (fun n : ℕ ↦
          -(V.pmf (n + 1)).toReal * (Real.log β + (n : ℝ) * Real.log (1 - β)) +
            (β * (1 - β) ^ n - (V.pmf (n + 1)).toReal)) =
          fun n : ℕ ↦ (-Real.log β * (V.pmf (n + 1)).toReal +
            -Real.log (1 - β) * ((V.pmf (n + 1)).toReal * (n : ℝ))) +
            (β * (1 - β) ^ n - (V.pmf (n + 1)).toReal) := by
        ext n; ring
      have hs1 := hsum_p.mul_left (-Real.log β)
      have hs2 := hsum_n.mul_left (-Real.log (1 - β))
      have hs3 := hsum_q.sub hsum_p
      rw [hfun, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, hsum_q.tsum_sub hsum_p,
        tsum_mul_left, tsum_mul_left, htsum_p, htsum_n, (hasSum_geom_prob hβ0 hβ1.le).tsum_eq,
        sub_self, add_zero, InformationTheory.realBinaryEntropy_def, Real.negMulLog,
        Real.negMulLog]
      have hμ_ne : V.firstMoment ≠ 0 := V.firstMoment_pos.ne'
      dsimp only [β]
      field_simp
    rw [entropyBits_def, InformationTheory.realBinaryEntropyBits_def, htsum_ent, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hle.trans hrhs_eval.le) (Real.log_nonneg one_le_two)

/-- Fundamental timing-channel rate bound: for any inter-update distribution $V$,
$R(V) = \frac{H(V)}{\mathbb{E}[V]} \le H_b\left(\frac{1}{\mathbb{E}[V]}\right)$. -/
theorem timingRate_le_realBinaryEntropyBits (V : InterUpdatePMF) :
    V.timingRate ≤ InformationTheory.realBinaryEntropyBits (1 / V.firstMoment) := by
  rw [timingRate_def, div_le_iff₀ V.firstMoment_pos, mul_comm]
  exact entropyBits_le_firstMoment_mul_realBinaryEntropyBits V

/-- Every inter-update distribution has timing channel rate at most $1$ bit per channel use. -/
theorem timingRate_le_one (V : InterUpdatePMF) : V.timingRate ≤ 1 :=
  (timingRate_le_realBinaryEntropyBits V).trans (InformationTheory.realBinaryEntropyBits_le_one _)

/-- The image of any set of inter-update distributions under `timingRate` is bounded above. -/
theorem bddAbove_image_timingRate (S : Set InterUpdatePMF) :
    BddAbove (timingRate '' S) :=
  ⟨1, by rintro _ ⟨V, _, rfl⟩; exact timingRate_le_one V⟩

end GeometricAndGibbsBound

end Papers.arxiv_2202_11682

end
