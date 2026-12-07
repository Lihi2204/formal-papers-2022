module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v3), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_05125.DegreeDistribution

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-Free Exponents and Degree Moments for the HDDM Visibility Graph

This module formalizes the power-law scaling exponents, asymptotic degree distributions, exact
first and second degree moments, and the moment convergence criterion
from Section II.A of Jonas Berx, *"Hierarchical deposition and scale-free networks: a visibility
algorithm approach"* (`arXiv:2202.05125v3`), proved under standard Lean axioms:

1. **Scale-free degree exponents**: `evenDegreeExponent`
   ($\gamma_e = \ln 3 / \ln 2 \approx 1.585$) and `oddDegreeExponent` ($\gamma_o = 1$), with the
   sharp rational bracket `evenDegreeExponent_bounds` ($84 / 53 < \gamma_e < 65 / 41$, hence
   $1 < \gamma_e < 2$).
2. **Exact odd and even power-law scaling**: `odd_degree_mul_hddmDegreeProb`, vanishing odd
   total mass `tendsto_hddmOddTotalMass`, limiting even probabilities `hddmEvenLimProb`,
   convergence `tendsto_hddmDegreeProb_even`, exact power law `evenDegree_scaling_exact`, and
   asymptotic scaling `tendsto_evenDegree_rpow_mul_evenLimProb`.
3. **Exact degree moments**: `hddmDegreeMoment`, spectral decomposition
   `hddmDegreeMoment_eq_sum_spectrum`, exact first moment `hddmDegreeMoment_one`
   ($\langle k \rangle = 4(1 - (2/3)^n) \to 4$) and edge-count identity
   `hddmDegreeMoment_one_eq_twice_edgeFinset_div`, and exact second moment
   `hddmDegreeMoment_two` together with its asymptotic growth `tendsto_hddmDegreeMoment_two_div`
   ($\langle k^2 \rangle \sim 2 (4/3)^n$) and divergence `tendsto_hddmDegreeMoment_two_atTop`.
4. **Sharp moment convergence criterion and erratum (`main.tex:148`)**: refutation
   `not_one_lt_evenDegreeExponent_sub_one` of the prose claim $m < \gamma - 1$, and sharp
   summability threshold `summable_evenLimMoment_iff` ($m < \gamma_e$) with integer corollary
   `hddm_finite_integer_moments`.

## Main declarations

- `Papers.arxiv_2202_05125.evenDegreeExponent`,
  `Papers.arxiv_2202_05125.oddDegreeExponent`:
  scale-free degree exponents $\gamma_e, \gamma_o$.
- `Papers.arxiv_2202_05125.evenDegreeExponent_bounds`:
  rational bracket $84 / 53 < \gamma_e < 65 / 41$.
- `Papers.arxiv_2202_05125.odd_degree_mul_hddmDegreeProb`,
  `Papers.arxiv_2202_05125.tendsto_hddmOddTotalMass`: odd-branch power law and vanishing mass.
- `Papers.arxiv_2202_05125.hddmEvenLimProb`,
  `Papers.arxiv_2202_05125.tendsto_hddmDegreeProb_even`,
  `Papers.arxiv_2202_05125.evenDegree_scaling_exact`,
  `Papers.arxiv_2202_05125.tendsto_evenDegree_rpow_mul_evenLimProb`:
  even-branch limiting power-law scaling.
- `Papers.arxiv_2202_05125.hddmDegreeMoment`:
  empirical $m$-th degree moment $\langle k^m(n) \rangle$.
- `Papers.arxiv_2202_05125.hddmDegreeMoment_one`,
  `Papers.arxiv_2202_05125.tendsto_hddmDegreeMoment_one`: exact mean degree and limit $4$.
- `Papers.arxiv_2202_05125.hddmDegreeMoment_two`,
  `Papers.arxiv_2202_05125.tendsto_hddmDegreeMoment_two_div`,
  `Papers.arxiv_2202_05125.tendsto_hddmDegreeMoment_two_atTop`: exact second moment and
  asymptotic $2(4/3)^n$ divergence.
- `Papers.arxiv_2202_05125.not_one_lt_evenDegreeExponent_sub_one`,
  `Papers.arxiv_2202_05125.summable_evenLimMoment_iff`,
  `Papers.arxiv_2202_05125.hddm_finite_integer_moments`: Section II.A convergence erratum and
  sharp threshold $m < \gamma_e$.

## Source correspondence

- Power-law scaling (`main.tex:134-135`): `evenDegreeExponent`, `oddDegreeExponent`,
  `odd_degree_mul_hddmDegreeProb`, `tendsto_hddmOddTotalMass`, `hddmEvenLimProb`,
  `tendsto_hddmDegreeProb_even`, `evenDegree_scaling_exact`,
  `tendsto_evenDegree_rpow_mul_evenLimProb`.
-  (`main.tex:145-156`): `hddmDegreeMoment`,
  `hddmDegreeMoment_eq_sum_spectrum`, `hddmDegreeMoment_one`,
  `hddmDegreeMoment_one_eq_twice_edgeFinset_div`, `tendsto_hddmDegreeMoment_one`,
  `hddmDegreeMoment_two`, `tendsto_hddmDegreeMoment_two_div`,
  `tendsto_hddmDegreeMoment_two_atTop`.

## Formalization Notes

- Section II.A (`main.tex:148`): the prose claims that the moment sum
  converges only for $m < \gamma - 1$, asserting that only the mean degree ($m = 1$) is finite.
  Because $\gamma_e = \ln 3 / \ln 2 \approx 1.585 < 2$, we have $\gamma_e - 1 < 1$, so $m = 1$
  does not satisfy $m < \gamma_e - 1$ (`not_one_lt_evenDegreeExponent_sub_one`). On the
  exponentially spaced degree support $k_l = 2 + 2^{l - 1}$, the limiting $m$-th moment sum
  converges if and only if $m < \gamma_e$ (`summable_evenLimMoment_iff`), which indeed yields a
  finite $m = 1$ mean degree and divergent integer moments for all $m \ge 2$
  (`hddm_finite_integer_moments`).
-/

public section

namespace Papers.arxiv_2202_05125

open Filter
open scoped Topology

/-! ### 1. Scale-Free Degree Exponents -/

/-- The even-degree power-law scaling exponent $\gamma_e = \ln 3 / \ln 2 \approx 1.585$ of the
HDDM visibility graph (`main.tex:134`). -/
noncomputable def evenDegreeExponent : ℝ := Real.log 3 / Real.log 2

/-- Definitional unfolding of `evenDegreeExponent`. -/
theorem evenDegreeExponent_def : evenDegreeExponent = Real.log 3 / Real.log 2 := by rfl

/-- The odd-degree power-law scaling exponent $\gamma_o = 1$ of the HDDM visibility graph
(`main.tex:134`). -/
def oddDegreeExponent : ℝ := 1

/-- Definitional unfolding of `oddDegreeExponent`. -/
theorem oddDegreeExponent_def : oddDegreeExponent = 1 := by rfl

/-- Rational bounds $84 / 53 < \gamma_e < 65 / 41$ on `evenDegreeExponent`, proved from
$2^{84} < 3^{53}$ and $3^{41} < 2^{65}$. -/
theorem evenDegreeExponent_bounds :
    (84 / 53 : ℝ) < evenDegreeExponent ∧ evenDegreeExponent < 65 / 41 := by
  rw [evenDegreeExponent_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
    have hlog : Real.log ((2 : ℝ) ^ 84) < Real.log ((3 : ℝ) ^ 53) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    norm_num at hlog ⊢
    linarith
  · have hpow : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 65 := by norm_num
    have hlog : Real.log ((3 : ℝ) ^ 41) < Real.log ((2 : ℝ) ^ 65) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    norm_num at hlog ⊢
    linarith

/-- The even-degree exponent satisfies $1 < \gamma_e$. -/
theorem one_lt_evenDegreeExponent : 1 < evenDegreeExponent := by
  linarith [evenDegreeExponent_bounds.1]

/-- The even-degree exponent satisfies $\gamma_e < 2$. -/
theorem evenDegreeExponent_lt_two : evenDegreeExponent < 2 := by
  linarith [evenDegreeExponent_bounds.2]

/-! ### 2. Exact Odd and Even Power-Law Scaling -/

/-- Exact odd-degree power-law relation: for $2 \le m \le n - 1$ and $k = 1 + 2^m$,
$(k - 1) P^{(n)}(k) = (2 / 3)^n$, i.e., $P^{(n)}(k) \sim (2 / 3)^n k^{-\gamma_o}$ with
$\gamma_o = 1$ (`main.tex:134`). -/
theorem odd_degree_mul_hddmDegreeProb {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n - 1) :
    (((1 + 2 ^ m : ℕ) : ℝ) - 1) * hddmDegreeProb n (1 + 2 ^ m) = (2 / 3 : ℝ) ^ n := by
  rw [hddmDegreeProb_one_add_two_pow hm hmn]
  push_cast
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma one_add_two_pow_injective_aux : Function.Injective (fun m : ℕ ↦ 1 + 2 ^ m) := by
  intro a b h
  dsimp only at h
  have hpow : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

private lemma sum_Icc_two_neg_zpow (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 (n - 1), (2 : ℝ) ^ (-(m : ℤ)) =
      1 / 2 - (1 / 2 : ℝ) ^ (n - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 2 (r + 1 + 2 - 1) =
        insert (r + 2) (Finset.Icc 2 (r + 2 - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 2 ∉ Finset.Icc 2 (r + 2 - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    rw [show r + 1 + 2 - 1 = r + 2 by omega, show r + 2 - 1 = r + 1 by omega]
    have hpow1 : (2 : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (r + 2) := by
      rw [zpow_neg, zpow_natCast, div_pow, one_pow, inv_eq_one_div]
    rw [hpow1, pow_succ, pow_succ]
    ring

private lemma sum_hddmOddDegrees_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ hddmOddDegrees n, hddmDegreeProb n k =
      2 * (2 / 3 : ℝ) ^ n - 4 * (1 / 3 : ℝ) ^ n := by
  rw [hddmOddDegrees_def, Finset.sum_image (fun a _ b _ h ↦ one_add_two_pow_injective_aux h)]
  have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot, pow_one, show 1 + 2 = 3 by decide,
    hddmDegreeProb_three hn]
  have htail : ∑ m ∈ Finset.Icc 2 (n - 1), hddmDegreeProb n (1 + 2 ^ m) =
      (1 / 2 - (1 / 2 : ℝ) ^ (n - 1)) * (2 / 3 : ℝ) ^ n := by
    calc ∑ m ∈ Finset.Icc 2 (n - 1), hddmDegreeProb n (1 + 2 ^ m)
        = ∑ m ∈ Finset.Icc 2 (n - 1), (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3 : ℝ) ^ n := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm' := Finset.mem_Icc.mp hm
            exact hddmDegreeProb_one_add_two_pow hm'.1 hm'.2
      _ = (∑ m ∈ Finset.Icc 2 (n - 1), (2 : ℝ) ^ (-(m : ℤ))) * (2 / 3 : ℝ) ^ n := by
            rw [← Finset.sum_mul]
      _ = (1 / 2 - (1 / 2 : ℝ) ^ (n - 1)) * (2 / 3 : ℝ) ^ n := by
            rw [sum_Icc_two_neg_zpow n hn]
  rw [htail]
  have hp23 : (2 / 3 : ℝ) ^ n = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp12 : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow3 : 2 / (3 : ℝ) ^ n = 2 * ((1 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) := by
    rw [← mul_pow]
    have h13 : (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 := by norm_num
    rw [h13, div_pow, one_pow]
    ring
  have hprod : (1 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = (1 / 3 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [hpow3]
  calc (2 / 3 : ℝ) ^ (n - 1) - 2 * ((1 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) +
        (1 / 2 - (1 / 2 : ℝ) ^ (n - 1)) * (2 / 3 : ℝ) ^ n
      = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ n - 2 * ((1 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) +
          (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ n - 2 * ((1 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) := by
          rw [hp23, hp12]; ring
    _ = 2 * (2 / 3 : ℝ) ^ n - 4 * ((1 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) := by ring
    _ = 2 * (2 / 3 : ℝ) ^ n - 4 * (1 / 3 : ℝ) ^ n := by rw [hprod]

/-- Total odd-degree probability mass $\sum_{k \in \Lambda^{(n)}_{\mathrm{odd}}} P^{(n)}(k)$
vanishes as $n \to \infty$ (`main.tex:134`). -/
theorem tendsto_hddmOddTotalMass :
    Tendsto (fun n ↦ ∑ k ∈ hddmOddDegrees n, hddmDegreeProb n k) atTop (𝓝 0) := by
  have h23 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h13 : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (2 / 3 : ℝ) ^ n - 4 * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (h23.const_mul 2).sub (h13.const_mul 4)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (sum_hddmOddDegrees_eq hn).symm

/-- Limiting even-degree probability $P_\infty(2 + 2^{l - 1}) = 2 \cdot 3^{-l}$ as
$n \to \infty$ (`main.tex:134`). -/
noncomputable def hddmEvenLimProb (l : ℕ) : ℝ := 2 * (3 : ℝ) ^ (-(l : ℤ))

/-- Definitional unfolding of `hddmEvenLimProb`. -/
theorem hddmEvenLimProb_def (l : ℕ) : hddmEvenLimProb l = 2 * (3 : ℝ) ^ (-(l : ℤ)) := by rfl

/-- Convergence of the finite-generation even-degree probabilities to the limiting distribution
`hddmEvenLimProb l` for every $l \ge 3$. -/
theorem tendsto_hddmDegreeProb_even {l : ℕ} (hl : 3 ≤ l) :
    Tendsto (fun n ↦ hddmDegreeProb n (2 + 2 ^ (l - 1))) atTop (𝓝 (hddmEvenLimProb l)) := by
  have h23 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto
      (fun n : ℕ ↦ 2 * ((3 : ℝ) ^ (-(l : ℤ)) - (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n))
      atTop (𝓝 (hddmEvenLimProb l)) := by
    have h0 :=
      ((h23.const_mul ((2 : ℝ) ^ (-(l : ℤ)))).const_sub ((3 : ℝ) ^ (-(l : ℤ)))).const_mul 2
    simpa [hddmEvenLimProb_def] using h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (l + 1)] with n hn
  exact (hddmDegreeProb_two_add_two_pow hl (by omega)).symm

/-- Exact power-law relation on the shifted even degree $k_l - 2 = 2^{l-1}$: for every
$l \ge 1$, $(k_l - 2)^{\gamma_e} P_\infty(k_l) = 2 / 3$. -/
theorem evenDegree_scaling_exact {l : ℕ} (hl : 1 ≤ l) :
    (((2 + 2 ^ (l - 1) : ℕ) : ℝ) - 2) ^ evenDegreeExponent * hddmEvenLimProb l = 2 / 3 := by
  have hbase : (((2 + 2 ^ (l - 1) : ℕ) : ℝ) - 2) = (2 : ℝ) ^ (l - 1) := by push_cast; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (l - 1) := by positivity
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hrpow : ((2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent = (3 : ℝ) ^ (l - 1) := by
    rw [evenDegreeExponent_def, Real.rpow_def_of_pos hpos, Real.log_pow]
    have hmul : ((l - 1 : ℕ) : ℝ) * Real.log 2 * (Real.log 3 / Real.log 2) =
        Real.log ((3 : ℝ) ^ (l - 1)) := by
      rw [Real.log_pow]; field_simp
    rw [hmul, Real.exp_log (by positivity)]
  rw [hbase, hrpow, hddmEvenLimProb_def, zpow_neg, zpow_natCast]
  have h3l : (3 : ℝ) ^ l = 3 * (3 : ℝ) ^ (l - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  have h3pos : (3 : ℝ) ^ (l - 1) ≠ 0 := by positivity
  rw [h3l]
  field_simp

/-- Asymptotic even-degree power law $k_l^{\gamma_e} P_\infty(k_l) \to 2 / 3$ along
$k_l = 2 + 2^{l - 1}$ (`main.tex:134`). -/
theorem tendsto_evenDegree_rpow_mul_evenLimProb :
    Tendsto (fun l ↦ ((2 + 2 ^ (l - 1) : ℕ) : ℝ) ^ evenDegreeExponent * hddmEvenLimProb l)
      atTop (𝓝 (2 / 3)) := by
  have h12 : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ (l - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hpow.comp (tendsto_sub_atTop_nat 1)
  have hfac : Tendsto (fun l : ℕ ↦ (1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent)
      atTop (𝓝 1) := by
    have hbase : Tendsto (fun l : ℕ ↦ 1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) atTop (𝓝 1) := by
      simpa using (h12.const_mul 2).const_add 1
    have hrpow :=
      hbase.rpow_const (p := evenDegreeExponent) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    simpa using hrpow
  have hlim : Tendsto
      (fun l : ℕ ↦ (2 / 3 : ℝ) * (1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent)
      atTop (𝓝 (2 / 3)) := by
    simpa using hfac.const_mul (2 / 3 : ℝ)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hsplit : ((2 + 2 ^ (l - 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (l - 1) * (1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) := by
    push_cast
    have h2l : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
    have hinv : (1 / 2 : ℝ) ^ (l - 1) = ((2 : ℝ) ^ (l - 1))⁻¹ := by rw [one_div, inv_pow]
    rw [hinv]
    field_simp
    ring
  have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (l - 1) := by positivity
  have h1nonneg : (0 : ℝ) ≤ 1 + 2 * (1 / 2 : ℝ) ^ (l - 1) := by positivity
  rw [hsplit, Real.mul_rpow h2nonneg h1nonneg]
  have hexact := evenDegree_scaling_exact hl
  have hbase : (((2 + 2 ^ (l - 1) : ℕ) : ℝ) - 2) = (2 : ℝ) ^ (l - 1) := by push_cast; ring
  rw [hbase] at hexact
  calc (2 / 3 : ℝ) * (1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent
      = (((2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent * hddmEvenLimProb l) *
          (1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent := by rw [hexact]
    _ = ((2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent *
          (1 + 2 * (1 / 2 : ℝ) ^ (l - 1)) ^ evenDegreeExponent * hddmEvenLimProb l := by ring

/-! ### 3. Exact First and Second Degree Moments -/

/-- The empirical $m$-th degree moment $\langle k^m(n) \rangle = 3^{-n} \sum_{j=0}^{3^n-1}
\deg_n(j)^m$ of generation $n$ of the HDDM visibility graph. -/
noncomputable def hddmDegreeMoment (n m : ℕ) : ℝ :=
  (∑ j : Fin (3 ^ n), ((hddmGraph n).degree j : ℝ) ^ m) / (3 : ℝ) ^ n

/-- Definitional unfolding of `hddmDegreeMoment`. -/
theorem hddmDegreeMoment_def (n m : ℕ) :
    hddmDegreeMoment n m =
      (∑ j : Fin (3 ^ n), ((hddmGraph n).degree j : ℝ) ^ m) / (3 : ℝ) ^ n := by rfl

/-- Spectral moment formula : for every $n \ge 1$ and $m \in \mathbb{N}$,
$\langle k^m(n) \rangle = \sum_{k \in K^{(n)}} k^m P^{(n)}(k)$. -/
theorem hddmDegreeMoment_eq_sum_spectrum {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    hddmDegreeMoment n m = ∑ k ∈ hddmDegreeSpectrum n, (k : ℝ) ^ m * hddmDegreeProb n k := by
  rw [hddmDegreeMoment_def, Finset.sum_div]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (3 ^ n))))
    (t := hddmDegreeSpectrum n)
    (g := fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j)
    (fun j _ ↦ hddmGraph_degree_mem_spectrum hn j)
    (fun j : Fin (3 ^ n) ↦ ((hddmGraph n).degree j : ℝ) ^ m / (3 : ℝ) ^ n)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k),
        ((hddmGraph n).degree j : ℝ) ^ m / (3 : ℝ) ^ n =
      (k : ℝ) ^ m *
        (((Finset.univ.filter (fun j : Fin (3 ^ n) ↦
          (hddmGraph n).degree j = k)).card : ℕ) : ℝ) / (3 : ℝ) ^ n := by
    have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k),
          ((hddmGraph n).degree j : ℝ) ^ m / (3 : ℝ) ^ n =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k),
          (k : ℝ) ^ m / (3 : ℝ) ^ n := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hinner, mul_div_assoc]
  have hprob := empirical_hddmDegree_eq_hddmDegreeProb hn k
  push_cast at hprob
  rw [hprob]

private lemma sum_fin_three_pow_succ_nat (n : ℕ) (f : Fin (3 ^ (n + 1)) → ℕ) :
    ∑ i : Fin (3 ^ (n + 1)), f i =
      (∑ u : Fin (3 ^ n), f ⟨u.val, lt_three_pow_succ u.isLt⟩) +
      (∑ u : Fin (3 ^ n), f ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩) +
      (∑ u : Fin (3 ^ n),
        f ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩) := by
  let g : ℕ → ℕ := fun m ↦ if hm : m < 3 ^ (n + 1) then f ⟨m, hm⟩ else 0
  have h1 : ∑ i : Fin (3 ^ (n + 1)), f i = ∑ m ∈ Finset.range (3 ^ (n + 1)), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  have hpow : 3 ^ (n + 1) = (3 ^ n + 3 ^ n) + 3 ^ n := by ring
  conv_lhs => rw [h1, hpow, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;> refine Finset.sum_congr rfl fun u _ ↦ ?_
    · simp [g, lt_three_pow_succ u.isLt]
    · simp [g, three_pow_add_lt_three_pow_succ u.isLt]
  · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show 3 ^ n + 3 ^ n + u.val = 2 * 3 ^ n + u.val by ring]
    simp [g, two_mul_three_pow_add_lt_three_pow_succ u.isLt]

private lemma hddmDegreeSum_zero : ∑ j : Fin (3 ^ 0), (hddmGraph 0).degree j = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [SimpleGraph.mem_neighborFinset] at hk
  have hkj : k = j := Fin.ext (by have := k.isLt; have := j.isLt; omega)
  subst hkj
  exact (hddmGraph 0).loopless.irrefl k hk

private lemma hddmDegreeSum_succ (n : ℕ) :
    ∑ j : Fin (3 ^ (n + 1)), (hddmGraph (n + 1)).degree j =
      3 * (∑ j : Fin (3 ^ n), (hddmGraph n).degree j) + 4 * 2 ^ n := by
  rw [sum_fin_three_pow_succ_nat]
  have hleft : ∑ u : Fin (3 ^ n), (hddmGraph (n + 1)).degree ⟨u.val, lt_three_pow_succ u.isLt⟩ =
      (∑ u : Fin (3 ^ n), (hddmGraph n).degree u) + 2 ^ n := by
    simp_rw [hddmGraph_degree_succ_left, Finset.sum_add_distrib, sum_hddmLinkVec]
  have hmid : ∑ u : Fin (3 ^ n),
        (hddmGraph (n + 1)).degree ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩ =
      (∑ u : Fin (3 ^ n), (hddmGraph n).degree u) + 2 * 2 ^ n := by
    simp_rw [hddmGraph_degree_succ_mid, Finset.sum_add_distrib]
    have h0 : ∑ u : Fin (3 ^ n), (if u.val = 0 then 2 ^ n else 0) = 2 ^ n := by
      rw [Finset.sum_eq_single ⟨0, Nat.one_le_pow n 3 (by decide)⟩]
      · simp
      · intro u _ hu; simp [show u.val ≠ 0 from fun h ↦ hu (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hl : ∑ u : Fin (3 ^ n), (if u.val = 3 ^ n - 1 then 2 ^ n else 0) = 2 ^ n := by
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      rw [Finset.sum_eq_single ⟨3 ^ n - 1, by omega⟩]
      · simp
      · intro u _ hu; simp [show u.val ≠ 3 ^ n - 1 from fun h ↦ hu (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0, hl]; ring
  have hright : ∑ u : Fin (3 ^ n),
        (hddmGraph (n + 1)).degree
          ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩ =
      (∑ u : Fin (3 ^ n), (hddmGraph n).degree u) + 2 ^ n := by
    simp_rw [hddmGraph_degree_succ_right, Finset.sum_add_distrib]
    have hrev : ∑ u : Fin (3 ^ n), hddmLinkVec n ⟨3 ^ n - 1 - u.val, by omega⟩ =
        ∑ u : Fin (3 ^ n), hddmLinkVec n u := by
      refine Finset.sum_bij (fun u _ ↦ (⟨3 ^ n - 1 - u.val, by omega⟩ : Fin (3 ^ n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by have hv := congrArg Fin.val h; dsimp at hv; ext; omega)
        (fun v _ ↦ ⟨⟨3 ^ n - 1 - v.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrev, sum_hddmLinkVec]
  rw [hleft, hmid, hright]; ring

private lemma hddmDegreeSum_eq (n : ℕ) :
    ∑ j : Fin (3 ^ n), (hddmGraph n).degree j = 4 * (3 ^ n - 2 ^ n) := by
  induction n with
  | zero => rw [hddmDegreeSum_zero]; norm_num
  | succ n ih =>
    rw [hddmDegreeSum_succ, ih]
    have hle1 : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    have hle2 : 2 ^ (n + 1) ≤ 3 ^ (n + 1) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (n + 1)
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- Exact first degree moment (mean degree): $\langle k(n) \rangle = 4(1 - (2/3)^n)$ for every
generation $n \in \mathbb{N}$ (`main.tex:148`). -/
theorem hddmDegreeMoment_one (n : ℕ) :
    hddmDegreeMoment n 1 = 4 * (1 - (2 / 3 : ℝ) ^ n) := by
  rw [hddmDegreeMoment_def]
  have hsum : ∑ j : Fin (3 ^ n), ((hddmGraph n).degree j : ℝ) ^ 1 =
      ((4 * (3 ^ n - 2 ^ n) : ℕ) : ℝ) := by
    simp_rw [pow_one, ← Nat.cast_sum, hddmDegreeSum_eq]
  have hle : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  rw [hsum, Nat.cast_mul, Nat.cast_sub hle]
  push_cast
  rw [div_pow]
  field_simp

/-- Handshaking-lemma identity for the mean degree:
$\langle k(n) \rangle = 2 |E(G^{(n)})| / 3^n$ for all $n \in \mathbb{N}$. -/
theorem hddmDegreeMoment_one_eq_twice_edgeFinset_div (n : ℕ) :
    hddmDegreeMoment n 1 = 2 * ((hddmGraph n).edgeFinset.card : ℝ) / (3 : ℝ) ^ n := by
  rw [hddmDegreeMoment_def]
  have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (hddmGraph n)
  have hsum : ∑ j : Fin (3 ^ n), ((hddmGraph n).degree j : ℝ) ^ 1 =
      2 * ((hddmGraph n).edgeFinset.card : ℝ) := by
    simp_rw [pow_one, ← Nat.cast_sum, hhs]
    push_cast
    ring
  rw [hsum]

/-- Convergence of the mean degree to the sparse aperiodic limit $\langle k^\infty \rangle = 4$
(`main.tex:148`). -/
theorem tendsto_hddmDegreeMoment_one :
    Tendsto (fun n ↦ hddmDegreeMoment n 1) atTop (𝓝 4) := by
  simp_rw [hddmDegreeMoment_one]
  have h23 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (h23.const_sub 1).const_mul 4

private lemma sum_fin_three_pow_one_nat (f : Fin (3 ^ 1) → ℕ) :
    ∑ j : Fin (3 ^ 1), f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  let e : Fin (3 ^ 1) ≃ Fin 3 := finCongr (by decide : 3 ^ 1 = 3)
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_three]; rfl

private lemma hddmLinkDegSum_one :
    ∑ r : Fin (3 ^ 1), hddmLinkVec 1 r * (hddmGraph 1).degree r = 3 := by
  rw [sum_fin_three_pow_one_nat]
  have h0v : hddmLinkVec 1 ⟨0, by decide⟩ = 0 := hddmLinkVec_zero_site (by decide)
  have h1v : hddmLinkVec 1 ⟨1, by decide⟩ = 1 := by
    have hc : (⟨1, by decide⟩ : Fin (3 ^ 1)) = ⟨hddmCenter 1, hddmCenter_lt 1⟩ := by
      ext; simp [hddmCenter_def]
    rw [hc]; exact hddmLinkVec_center 1
  have h2v : hddmLinkVec 1 ⟨2, by decide⟩ = 1 := hddmLinkVec_last 1
  have h1d : (hddmGraph 1).degree ⟨1, by decide⟩ = 2 := by
    have hc : (⟨1, by decide⟩ : Fin (3 ^ 1)) = ⟨hddmCenter 1, hddmCenter_lt 1⟩ := by
      ext; simp [hddmCenter_def]
    rw [hc]; exact hddmGraph_degree_center (n := 1) (by decide)
  have h2d : (hddmGraph 1).degree ⟨2, by decide⟩ = 1 :=
    hddmGraph_degree_last (n := 1) (by decide)
  rw [h0v, h1v, h2v, h1d, h2d]
  ring

private lemma hddmLinkDegSum_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ r : Fin (3 ^ (n + 1)), hddmLinkVec (n + 1) r * (hddmGraph (n + 1)).degree r =
      2 * (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) + 2 ^ n + 1 := by
  rw [sum_fin_three_pow_succ_nat]
  have hleft : ∑ r : Fin (3 ^ n),
      hddmLinkVec (n + 1) ⟨r.val, lt_three_pow_succ r.isLt⟩ *
        (hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [hddmLinkVec_succ_left _ r.isLt, zero_mul]
  have hmid : ∑ r : Fin (3 ^ n),
        hddmLinkVec (n + 1) ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ *
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ =
      (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) + 2 ^ n := by
    have hcongr : ∀ r : Fin (3 ^ n),
        hddmLinkVec (n + 1) ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ *
          (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ =
        hddmLinkVec n r * (hddmGraph n).degree r +
          (if r.val = 0 then hddmLinkVec n r * 2 ^ n else 0) +
          (if r.val = 3 ^ n - 1 then hddmLinkVec n r * 2 ^ n else 0) := fun r ↦ by
      rw [hddmLinkVec_succ_mid, hddmGraph_degree_succ_mid]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun r _ ↦ hcongr r), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have h0 : ∑ r : Fin (3 ^ n), (if r.val = 0 then hddmLinkVec n r * 2 ^ n else 0) = 0 := by
      rw [Finset.sum_eq_single ⟨0, Nat.one_le_pow n 3 (by decide)⟩]
      · simp only [↓reduceIte]; rw [hddmLinkVec_zero_site hn, zero_mul]
      · intro r _ hr; simp [show r.val ≠ 0 from fun h ↦ hr (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hl : ∑ r : Fin (3 ^ n), (if r.val = 3 ^ n - 1 then hddmLinkVec n r * 2 ^ n else 0) =
        2 ^ n := by
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      rw [Finset.sum_eq_single ⟨3 ^ n - 1, by omega⟩]
      · simp [hddmLinkVec_last n]
      · intro r _ hr; simp [show r.val ≠ 3 ^ n - 1 from fun h ↦ hr (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0, hl, add_zero]
  have hright : ∑ r : Fin (3 ^ n),
        hddmLinkVec (n + 1)
          ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ *
          (hddmGraph (n + 1)).degree
            ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
      (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) + 1 := by
    have hcongr : ∀ r : Fin (3 ^ n),
        hddmLinkVec (n + 1)
          ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ *
          (hddmGraph (n + 1)).degree
            ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
        hddmLinkVec n r * (hddmGraph n).degree r +
          hddmLinkVec n r * hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ := fun r ↦ by
      rw [hddmLinkVec_succ_right, hddmGraph_degree_succ_right, mul_add]
    rw [Finset.sum_congr rfl (fun r _ ↦ hcongr r), Finset.sum_add_distrib]
    have hc : ∑ r : Fin (3 ^ n),
        hddmLinkVec n r * hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ = 1 := by
      rw [Finset.sum_eq_single ⟨hddmCenter n, hddmCenter_lt n⟩]
      · have hc2 := two_mul_hddmCenter_add_one n
        have hsym : (⟨3 ^ n - 1 - hddmCenter n, by omega⟩ : Fin (3 ^ n)) =
            ⟨hddmCenter n, hddmCenter_lt n⟩ := by
          ext; dsimp only; omega
        rw [hddmLinkVec_center n, hsym, hddmLinkVec_center n]
      · intro r _ hr
        have hne : r.val ≠ hddmCenter n := fun h ↦ hr (Fin.ext h)
        by_cases h1 : hddmLinkVec n r = 1
        · have hne2 : hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ ≠ 1 :=
            fun h2 ↦ hne ((hddmLinkVec_reflect_center_iff n r).mp ⟨h1, h2⟩)
          simp [hddmLinkVec_eq_zero_of_ne_one hne2]
        · simp [hddmLinkVec_eq_zero_of_ne_one h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hc]
  rw [hleft, hmid, hright, zero_add]; ring

private lemma hddmLinkDegSum_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) + 1 =
      (n + 3) * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => rw [hddmLinkDegSum_one]; norm_num
  | succ m ih =>
    rw [hddmLinkDegSum_succ (by omega)]
    simp only [Nat.add_sub_cancel] at ih ⊢
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hstep : 2 * ((m + 1 + 3) * 2 ^ m) + 2 ^ (m + 1) = (m + 1 + 1 + 3) * 2 ^ (m + 1) := by
      rw [h2]; ring
    omega

private lemma hddmLinkVec_sq (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmLinkVec n r) ^ 2 = hddmLinkVec n r := by
  have := hddmLinkVec_le_one n r
  rcases (by omega : hddmLinkVec n r = 0 ∨ hddmLinkVec n r = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma hddmDegreeSqSum_one :
    ∑ j : Fin (3 ^ 1), ((hddmGraph 1).degree j) ^ 2 = 6 := by
  rw [sum_fin_three_pow_one_nat]
  have h0d : (hddmGraph 1).degree ⟨0, by decide⟩ = 1 := hddmGraph_degree_zero (by decide)
  have h1d : (hddmGraph 1).degree ⟨1, by decide⟩ = 2 := by
    have hc : (⟨1, by decide⟩ : Fin (3 ^ 1)) = ⟨hddmCenter 1, hddmCenter_lt 1⟩ := by
      ext; simp [hddmCenter_def]
    rw [hc]; exact hddmGraph_degree_center (n := 1) (by decide)
  have h2d : (hddmGraph 1).degree ⟨2, by decide⟩ = 1 :=
    hddmGraph_degree_last (n := 1) (by decide)
  rw [h0d, h1d, h2d]
  norm_num

private lemma hddmDegreeSqSum_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin (3 ^ (n + 1)), ((hddmGraph (n + 1)).degree j) ^ 2 =
      3 * (∑ j : Fin (3 ^ n), ((hddmGraph n).degree j) ^ 2) +
        4 * (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) +
        6 * 2 ^ n + 2 * 4 ^ n := by
  rw [sum_fin_three_pow_succ_nat]
  have hleft : ∑ r : Fin (3 ^ n),
        ((hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩) ^ 2 =
      (∑ r : Fin (3 ^ n), ((hddmGraph n).degree r) ^ 2) +
        2 * (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) + 2 ^ n := by
    have hcongr : ∀ r : Fin (3 ^ n),
        ((hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩) ^ 2 =
        ((hddmGraph n).degree r) ^ 2 + 2 * (hddmLinkVec n r * (hddmGraph n).degree r) +
          hddmLinkVec n r := fun r ↦ by
      rw [hddmGraph_degree_succ_left]
      have hsq := hddmLinkVec_sq n r
      linarith [show ((hddmGraph n).degree r + hddmLinkVec n r) ^ 2 =
        ((hddmGraph n).degree r) ^ 2 + 2 * (hddmLinkVec n r * (hddmGraph n).degree r) +
          (hddmLinkVec n r) ^ 2 by ring]
    rw [Finset.sum_congr rfl (fun r _ ↦ hcongr r), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_hddmLinkVec]
  have h4pow : (2 ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmid : ∑ r : Fin (3 ^ n),
        ((hddmGraph (n + 1)).degree
          ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩) ^ 2 =
      (∑ r : Fin (3 ^ n), ((hddmGraph n).degree r) ^ 2) + 4 * 2 ^ n + 2 * 4 ^ n := by
    have h3 : 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn
    have hcongr : ∀ r : Fin (3 ^ n),
        ((hddmGraph (n + 1)).degree
          ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩) ^ 2 =
        ((hddmGraph n).degree r) ^ 2 +
          (if r.val = 0 then 2 * 2 ^ n * (hddmGraph n).degree r + 4 ^ n else 0) +
          (if r.val = 3 ^ n - 1 then 2 * 2 ^ n * (hddmGraph n).degree r + 4 ^ n else 0) :=
      fun r ↦ by
        rw [hddmGraph_degree_succ_mid]
        by_cases h0 : r.val = 0
        · have hne_last : (0 : ℕ) ≠ 3 ^ n - 1 := by omega
          simp only [h0, hne_last, ↓reduceIte]
          calc ((hddmGraph n).degree r + 2 ^ n + 0) ^ 2
              = (hddmGraph n).degree r ^ 2 + 2 * 2 ^ n * (hddmGraph n).degree r +
                  (2 ^ n) ^ 2 := by ring
            _ = (hddmGraph n).degree r ^ 2 + (2 * 2 ^ n * (hddmGraph n).degree r + 4 ^ n) +
                  0 := by rw [h4pow]; ring
        · by_cases hl : r.val = 3 ^ n - 1
          · have hne_zero : 3 ^ n - 1 ≠ 0 := by omega
            simp only [hl, hne_zero, ↓reduceIte]
            calc ((hddmGraph n).degree r + 0 + 2 ^ n) ^ 2
                = (hddmGraph n).degree r ^ 2 + 2 * 2 ^ n * (hddmGraph n).degree r +
                    (2 ^ n) ^ 2 := by ring
              _ = (hddmGraph n).degree r ^ 2 + 0 +
                    (2 * 2 ^ n * (hddmGraph n).degree r + 4 ^ n) := by rw [h4pow]; ring
          · simp [h0, hl]
    rw [Finset.sum_congr rfl (fun r _ ↦ hcongr r), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hs0 : ∑ r : Fin (3 ^ n),
          (if r.val = 0 then 2 * 2 ^ n * (hddmGraph n).degree r + 4 ^ n else 0) =
        2 * 2 ^ n + 4 ^ n := by
      rw [Finset.sum_eq_single ⟨0, Nat.one_le_pow n 3 (by decide)⟩]
      · simp only [↓reduceIte]; rw [hddmGraph_degree_zero hn, mul_one]
      · intro r _ hr; simp [show r.val ≠ 0 from fun h ↦ hr (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsl : ∑ r : Fin (3 ^ n),
          (if r.val = 3 ^ n - 1 then 2 * 2 ^ n * (hddmGraph n).degree r + 4 ^ n else 0) =
        2 * 2 ^ n + 4 ^ n := by
      rw [Finset.sum_eq_single ⟨3 ^ n - 1, by omega⟩]
      · simp [hddmGraph_degree_last hn]
      · intro r _ hr; simp [show r.val ≠ 3 ^ n - 1 from fun h ↦ hr (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs0, hsl]; ring
  have hright : ∑ r : Fin (3 ^ n),
        ((hddmGraph (n + 1)).degree
          ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩) ^ 2 =
      (∑ r : Fin (3 ^ n), ((hddmGraph n).degree r) ^ 2) +
        2 * (∑ r : Fin (3 ^ n), hddmLinkVec n r * (hddmGraph n).degree r) + 2 ^ n := by
    let rev : Fin (3 ^ n) → Fin (3 ^ n) := fun r ↦ ⟨3 ^ n - 1 - r.val, by omega⟩
    have hcongr : ∀ r : Fin (3 ^ n),
        ((hddmGraph (n + 1)).degree
          ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩) ^ 2 =
        ((hddmGraph n).degree r) ^ 2 +
          2 * (hddmLinkVec n (rev r) * (hddmGraph n).degree (rev r)) +
          hddmLinkVec n (rev r) := fun r ↦ by
      rw [hddmGraph_degree_succ_right]
      have hsq := hddmLinkVec_sq n (rev r)
      have href := hddmGraph_degree_reflect n r
      change ((hddmGraph n).degree r + hddmLinkVec n (rev r)) ^ 2 = _
      rw [← href]
      linarith [show ((hddmGraph n).degree (rev r) + hddmLinkVec n (rev r)) ^ 2 =
        ((hddmGraph n).degree (rev r)) ^ 2 +
          2 * (hddmLinkVec n (rev r) * (hddmGraph n).degree (rev r)) +
          (hddmLinkVec n (rev r)) ^ 2 by ring]
    have hbij : ∀ (g : Fin (3 ^ n) → ℕ),
        ∑ r : Fin (3 ^ n), g (rev r) = ∑ r : Fin (3 ^ n), g r := fun g ↦
      Finset.sum_bij (fun r _ ↦ rev r) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by have hv := congrArg Fin.val h; dsimp [rev] at hv; ext; omega)
        (fun v _ ↦ ⟨rev v, Finset.mem_univ _, by ext; dsimp [rev]; omega⟩) (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl (fun r _ ↦ hcongr r), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      hbij (fun r ↦ hddmLinkVec n r * (hddmGraph n).degree r),
      hbij (fun r ↦ hddmLinkVec n r), sum_hddmLinkVec]
  rw [hleft, hmid, hright]; ring

private lemma hddmDegreeSqSum_eq {n : ℕ} (hn : 1 ≤ n) :
    3 * (∑ j : Fin (3 ^ n), ((hddmGraph n).degree j) ^ 2) + (6 * n + 48) * 2 ^ n =
      6 * 4 ^ n + 32 * 3 ^ n + 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => rw [hddmDegreeSqSum_one]; norm_num
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hlink := hddmLinkDegSum_eq hm1
    simp only [Nat.add_sub_cancel] at hlink
    have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hlink4 : 4 * (∑ r : Fin (3 ^ (m + 1)),
          hddmLinkVec (m + 1) r * (hddmGraph (m + 1)).degree r) + 4 =
        (2 * (m + 1) + 6) * 2 ^ (m + 1) := by
      have hmul : 4 * ((m + 1 + 3) * 2 ^ m) = (2 * (m + 1) + 6) * 2 ^ (m + 1) := by
        rw [h2m]; ring
      omega
    have hsucc := hddmDegreeSqSum_succ hm1
    have h4p : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
    have h3p : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
    have h2p : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    let S := ∑ j : Fin (3 ^ (m + 1)), ((hddmGraph (m + 1)).degree j) ^ 2
    let V := ∑ r : Fin (3 ^ (m + 1)), hddmLinkVec (m + 1) r * (hddmGraph (m + 1)).degree r
    let S' := ∑ j : Fin (3 ^ (m + 2)), ((hddmGraph (m + 2)).degree j) ^ 2
    change S' = 3 * S + 4 * V + 6 * 2 ^ (m + 1) + 2 * 4 ^ (m + 1) at hsucc
    change 3 * S + (6 * (m + 1) + 48) * 2 ^ (m + 1) =
        6 * 4 ^ (m + 1) + 32 * 3 ^ (m + 1) + 6 at ih
    change 4 * V + 4 = (2 * (m + 1) + 6) * 2 ^ (m + 1) at hlink4
    have h4 : 3 * (4 * V) + 12 = 3 * ((2 * (m + 1) + 6) * 2 ^ (m + 1)) := by rw [← hlink4]; ring
    have h3S : 3 * (3 * S) + 3 * ((6 * (m + 1) + 48) * 2 ^ (m + 1)) =
        3 * (6 * 4 ^ (m + 1) + 32 * 3 ^ (m + 1) + 6) := by rw [← ih]; ring
    have hadd : 3 * S' + (6 * (m + 1 + 1) + 48) * 2 ^ (m + 2) +
          (3 * ((6 * (m + 1) + 48) * 2 ^ (m + 1)) + 12) =
        (6 * 4 ^ (m + 2) + 32 * 3 ^ (m + 2) + 6) +
          (3 * ((6 * (m + 1) + 48) * 2 ^ (m + 1)) + 12) := by
      calc 3 * S' + (6 * (m + 1 + 1) + 48) * 2 ^ (m + 2) +
            (3 * ((6 * (m + 1) + 48) * 2 ^ (m + 1)) + 12)
          = (3 * (3 * S) + 3 * ((6 * (m + 1) + 48) * 2 ^ (m + 1))) + (3 * (4 * V) + 12) +
              18 * 2 ^ (m + 1) + 6 * 4 ^ (m + 1) +
              (6 * (m + 1 + 1) + 48) * 2 ^ (m + 2) := by rw [hsucc]; ring
        _ = 3 * (6 * 4 ^ (m + 1) + 32 * 3 ^ (m + 1) + 6) +
              3 * ((2 * (m + 1) + 6) * 2 ^ (m + 1)) +
              18 * 2 ^ (m + 1) + 6 * 4 ^ (m + 1) +
              (6 * (m + 1 + 1) + 48) * 2 ^ (m + 2) := by rw [h3S, h4]
        _ = (6 * 4 ^ (m + 2) + 32 * 3 ^ (m + 2) + 6) +
              (3 * ((6 * (m + 1) + 48) * 2 ^ (m + 1)) + 12) := by
            rw [h4p, h3p, h2p]; ring
    exact Nat.add_right_cancel hadd

/-- Exact second degree moment for every generation $n \ge 1$ (`main.tex:156`):
$$\langle k^2(n) \rangle = 2 \left(\frac{4}{3}\right)^n + \frac{32}{3} -
  (2n + 16)\left(\frac{2}{3}\right)^n + \frac{2}{3^n}.$$ -/
theorem hddmDegreeMoment_two {n : ℕ} (hn : 1 ≤ n) :
    hddmDegreeMoment n 2 =
      2 * (4 / 3 : ℝ) ^ n + 32 / 3 -
        (2 * (n : ℝ) + 16) * (2 / 3 : ℝ) ^ n + 2 / (3 : ℝ) ^ n := by
  rw [hddmDegreeMoment_def]
  have hcast : (3 : ℝ) * (∑ j : Fin (3 ^ n), ((hddmGraph n).degree j : ℝ) ^ 2) +
      (6 * (n : ℝ) + 48) * (2 : ℝ) ^ n =
      6 * (4 : ℝ) ^ n + 32 * (3 : ℝ) ^ n + 6 := by
    have hnat := hddmDegreeSqSum_eq hn
    have hR := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
    push_cast at hR
    exact hR
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  have hsum : ∑ j : Fin (3 ^ n), ((hddmGraph n).degree j : ℝ) ^ 2 =
      (6 * (4 : ℝ) ^ n + 32 * (3 : ℝ) ^ n + 6 - (6 * (n : ℝ) + 48) * (2 : ℝ) ^ n) / 3 := by
    linarith
  rw [hsum, div_pow, div_pow]
  field_simp
  ring

private lemma nat_le_four_mul_three_halves_pow (n : ℕ) : (n : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := by rw [pow_succ']
    have hge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [hpow]
    linarith

/-- Asymptotic scaling $\langle k^2(n) \rangle / (2 (4/3)^n) \to 1$ as $n \to \infty$
(`main.tex:156`). -/
theorem tendsto_hddmDegreeMoment_two_div :
    Tendsto (fun n ↦ hddmDegreeMoment n 2 / (2 * (4 / 3 : ℝ) ^ n)) atTop (𝓝 1) := by
  have h34 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h12 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h14 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hn12 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ 4 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using h34.const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
    · intro n; positivity
    · intro n
      calc (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 4 * (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (nat_le_four_mul_three_halves_pow n) (by positivity)
        _ = 4 * (3 / 4 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
  have hlim : Tendsto
      (fun n : ℕ ↦
        1 + (16 / 3 : ℝ) * (3 / 4 : ℝ) ^ n - ((n : ℝ) * (1 / 2 : ℝ) ^ n + 8 * (1 / 2 : ℝ) ^ n) +
          (1 / 4 : ℝ) ^ n)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.add (h34.const_mul (16 / 3 : ℝ))).sub
      (hn12.add (h12.const_mul 8))).add h14
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hddmDegreeMoment_two hn]
  have h43 : (4 / 3 : ℝ) ^ n ≠ 0 := by positivity
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  have h34_eq : (3 / 4 : ℝ) ^ n = ((4 / 3 : ℝ) ^ n)⁻¹ := by rw [← inv_pow]; norm_num
  have h12_eq : (1 / 2 : ℝ) ^ n = (2 / 3 : ℝ) ^ n / (4 / 3 : ℝ) ^ n := by
    rw [← div_pow]; norm_num
  have h14_eq : (1 / 4 : ℝ) ^ n = (1 / (3 : ℝ) ^ n) / (4 / 3 : ℝ) ^ n := by
    rw [div_pow, one_pow, div_pow, div_div_div_cancel_right₀ h3n]
  rw [h34_eq, h12_eq, h14_eq]
  field_simp
  ring

/-- Divergence of the second degree moment: $\langle k^2(n) \rangle \to \infty$ as
$n \to \infty$ (`main.tex:156`). -/
theorem tendsto_hddmDegreeMoment_two_atTop :
    Tendsto (fun n ↦ hddmDegreeMoment n 2) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ 2 * (4 / 3 : ℝ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  have hprod : Tendsto
      (fun n ↦ (hddmDegreeMoment n 2 / (2 * (4 / 3 : ℝ) ^ n)) * (2 * (4 / 3 : ℝ) ^ n))
      atTop atTop :=
    Filter.Tendsto.pos_mul_atTop
      (by norm_num : (0 : ℝ) < 1) tendsto_hddmDegreeMoment_two_div hpow
  refine hprod.congr fun n ↦ ?_
  have hne : 2 * (4 / 3 : ℝ) ^ n ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hne

/-! ### 4. Moment Convergence Criterion and Section II.A Erratum (`main.tex:148`) -/

/-- Refutation of the prose claim (`main.tex:148`) that  converges only for
$m < \gamma - 1$ while asserting $m = 1$ is finite: since $\gamma_e = \ln 3 / \ln 2 < 2$,
$m = 1$ does not satisfy $1 < \gamma_e - 1$. -/
theorem not_one_lt_evenDegreeExponent_sub_one : ¬ ((1 : ℝ) < evenDegreeExponent - 1) := by
  linarith [evenDegreeExponent_lt_two]

private lemma hddmEvenLimProb_nonneg (k : ℕ) : 0 ≤ hddmEvenLimProb k := by
  rw [hddmEvenLimProb_def]
  positivity

private lemma evenLimMoment_bound_nonneg {m : ℝ} (hm : 0 ≤ m) (l : ℕ) :
    ((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3) ≤
        ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3) ∧
      ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3) ≤
        (2 : ℝ) ^ m * (((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3)) := by
  have hprob : 0 ≤ hddmEvenLimProb (l + 3) := hddmEvenLimProb_nonneg (l + 3)
  have hlo : (2 : ℝ) ^ (l + 2) ≤ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) := by push_cast; linarith
  have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (l + 2) := by
    have hnat : 2 ≤ 2 ^ (l + 2) := by
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ']
      have := Nat.two_pow_pos (l + 1)
      omega
    exact_mod_cast hnat
  have hhi : ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (l + 2) := by push_cast; linarith
  have hr1 : ((2 : ℝ) ^ (l + 2)) ^ m ≤ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m :=
    Real.rpow_le_rpow (by positivity) hlo hm
  have hr2 : ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m ≤ (2 * (2 : ℝ) ^ (l + 2)) ^ m :=
    Real.rpow_le_rpow (by positivity) hhi hm
  rw [Real.mul_rpow (by positivity) (by positivity)] at hr2
  refine ⟨mul_le_mul_of_nonneg_right hr1 hprob, ?_⟩
  calc ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3)
      ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ (l + 2)) ^ m) * hddmEvenLimProb (l + 3) :=
        mul_le_mul_of_nonneg_right hr2 hprob
    _ = (2 : ℝ) ^ m * (((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3)) := by ring

private lemma evenLimMoment_geom_eq (m : ℝ) (l : ℕ) :
    ((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3) =
      (2 / 27 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ m / 3) ^ l := by
  have hrpow : ((2 : ℝ) ^ (l + 2)) ^ m = ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ m) ^ l := by
    rw [← Real.rpow_natCast (2 : ℝ) (l + 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, pow_add, mul_comm]
  have hprob : hddmEvenLimProb (l + 3) = (2 / 27 : ℝ) * (1 / 3 : ℝ) ^ l := by
    rw [hddmEvenLimProb_def, zpow_neg, zpow_natCast, ← inv_pow, ← one_div, pow_add]
    norm_num [mul_assoc]
    ring
  rw [hrpow, hprob, div_pow, div_pow, one_pow]
  ring

private lemma summable_evenLimMoment_base_iff (m : ℝ) :
    Summable (fun l : ℕ ↦ ((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3)) ↔
      m < evenDegreeExponent := by
  simp_rw [evenLimMoment_geom_eq]
  have hc : (2 / 27 : ℝ) * ((2 : ℝ) ^ m) ^ 2 ≠ 0 := by positivity
  rw [summable_mul_left_iff hc]
  have hr0 : 0 ≤ (2 : ℝ) ^ m / 3 := by positivity
  rw [summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg hr0]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (2 : ℝ) ^ m / 3 < 1
      ↔ (2 : ℝ) ^ m < 3 := div_lt_one (by norm_num : (0 : ℝ) < 3)
    _ ↔ Real.log ((2 : ℝ) ^ m) < Real.log 3 :=
        (Real.log_lt_log_iff h2pos (by norm_num : (0 : ℝ) < 3)).symm
    _ ↔ m * Real.log 2 < Real.log 3 := by rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    _ ↔ m < evenDegreeExponent := by rw [evenDegreeExponent_def, lt_div_iff₀ hlog2]

/-- Sharp moment convergence theorem on the exponentially spaced degree support
$k_l = 2 + 2^{l - 1}$ ($l \ge 3$): the limiting $m$-th moment sum $\sum_{l \ge 3} k_l^m
P_\infty(k_l)$ converges if and only if $m < \gamma_e = \ln 3 / \ln 2$. -/
theorem summable_evenLimMoment_iff (m : ℝ) :
    Summable (fun l : ℕ ↦ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3)) ↔
      m < evenDegreeExponent := by
  rw [← summable_evenLimMoment_base_iff m]
  have hnonneg : ∀ l : ℕ, 0 ≤ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3) :=
    fun l ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (hddmEvenLimProb_nonneg (l + 3))
  have hbase_nonneg : ∀ l : ℕ, 0 ≤ ((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3) :=
    fun l ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (hddmEvenLimProb_nonneg (l + 3))
  by_cases hm : 0 ≤ m
  · constructor
    · intro hsum
      exact Summable.of_nonneg_of_le hbase_nonneg
        (fun l ↦ (evenLimMoment_bound_nonneg hm l).1) hsum
    · intro hsum
      exact Summable.of_nonneg_of_le hnonneg
        (fun l ↦ (evenLimMoment_bound_nonneg hm l).2) (hsum.mul_left ((2 : ℝ) ^ m))
  · have hm_lt : m < 0 := lt_of_not_ge hm
    have hbase : Summable (fun l : ℕ ↦ ((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3)) := by
      rw [summable_evenLimMoment_base_iff]
      linarith [one_lt_evenDegreeExponent]
    have hle : ∀ l : ℕ,
        ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3) ≤
          ((2 : ℝ) ^ (l + 2)) ^ m * hddmEvenLimProb (l + 3) := fun l ↦ by
      have hprob : 0 ≤ hddmEvenLimProb (l + 3) := hddmEvenLimProb_nonneg (l + 3)
      have hlo : (2 : ℝ) ^ (l + 2) ≤ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (le_of_lt hm_lt)) hprob
    exact ⟨fun _ ↦ hbase, fun _ ↦ Summable.of_nonneg_of_le hnonneg hle hbase⟩

/-- Integer-order moment dichotomy (`main.tex:148`): on the limiting even-degree distribution,
the first moment ($m = 1$) converges whereas every integer moment of order $m \ge 2$
diverges. -/
theorem hddm_finite_integer_moments :
    Summable (fun l : ℕ ↦ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) * hddmEvenLimProb (l + 3)) ∧
      ∀ m : ℕ, 2 ≤ m →
        ¬ Summable (fun l : ℕ ↦ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ m * hddmEvenLimProb (l + 3)) := by
  refine ⟨?_, ?_⟩
  · have h1 := (summable_evenLimMoment_iff 1).mpr one_lt_evenDegreeExponent
    simpa [Real.rpow_one] using h1
  · intro m hm hsum
    have hsum' : Summable
        (fun l : ℕ ↦ ((2 + 2 ^ (l + 2) : ℕ) : ℝ) ^ (m : ℝ) * hddmEvenLimProb (l + 3)) := by
      simpa [Real.rpow_natCast] using hsum
    have hm_lt := (summable_evenLimMoment_iff (m : ℝ)).mp hsum'
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [evenDegreeExponent_lt_two]

end Papers.arxiv_2202_05125

end
