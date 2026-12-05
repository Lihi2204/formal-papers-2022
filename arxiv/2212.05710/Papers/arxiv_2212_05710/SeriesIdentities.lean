module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Real Dilogarithm and Closed-Form Power Series Identities

Real dilogarithm $\mathrm{Li}_2(x)$ on $[-1, 1]$ via `TauCeti.Polylog.polylog 2` together with all
closed-form logarithmic, dilogarithmic, and alternating series identities used in Section 2 of
`arXiv:2212.05710`.

## Main declarations

* `Papers.arxiv_2212_05710.realDilog`: real-valued dilogarithm $\mathrm{Li}_2(x)$ for
  $x \in \mathbb{R}$.
* `Papers.arxiv_2212_05710.realDilog_eq_tsum`, `Papers.arxiv_2212_05710.realDilog_zero`,
  `Papers.arxiv_2212_05710.realDilog_one`,
  `Papers.arxiv_2212_05710.realDilog_add_realDilog_one_sub`,
  `Papers.arxiv_2212_05710.continuousOn_realDilog_Icc`.
* `Papers.arxiv_2212_05710.tsum_pow_div_nat_eq_neg_log`,
  `Papers.arxiv_2212_05710.tsum_pow_div_nat_ge_two`,
  `Papers.arxiv_2212_05710.tsum_pow_div_nat_tail`,
  `Papers.arxiv_2212_05710.tsum_pow_sq_div_nat_sq_tail`.
* `Papers.arxiv_2212_05710.tsum_pow_div_mul_pred_ge_two`,
  `Papers.arxiv_2212_05710.tsum_pow_div_mul_pred_tail`,
  `Papers.arxiv_2212_05710.tsum_pow_sq_div_mul_pred_sq_ge_two`,
  `Papers.arxiv_2212_05710.tsum_pow_sq_div_mul_pred_sq_tail`.
* `Papers.arxiv_2212_05710.tendsto_sum_range_neg_one_pow_succ_div_ge_two`,
  `Papers.arxiv_2212_05710.tendsto_sum_range_neg_one_pow_succ_div_mul_pred_ge_two`,
  `Papers.arxiv_2212_05710.tendsto_radial_lower_PAlpha`,
  `Papers.arxiv_2212_05710.tendsto_radial_lower_PM`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.05710`):
* Section 2 (unlabelled dilogarithm display, lines 398–413): `realDilog`,
  `realDilog_eq_tsum`, `realDilog_add_realDilog_one_sub`, `tendsto_realDilog_one_sub_sq`.
* Section 2, Subsection 2.1 (eqs. `\label{e-2.3}`):
  `tendsto_sum_range_neg_one_pow_succ_div_ge_two`, `tsum_pow_div_nat_ge_two`,
  `tsum_pow_div_nat_tail`, `tsum_pow_sq_div_nat_sq_tail`, `tendsto_radial_lower_PAlpha`.
* Section 2, Subsection 2.2 (unlabelled display at start of Proof of Theorem `\label{th-2.2}`,
  eq. `\label{e-2.23}`): `tsum_pow_div_mul_pred_ge_two`, `tsum_pow_div_mul_pred_tail`,
  `tsum_pow_sq_div_mul_pred_sq_ge_two`, `tsum_pow_sq_div_mul_pred_sq_tail`,
  `tendsto_sum_range_neg_one_pow_succ_div_mul_pred_ge_two`, `tendsto_radial_lower_PM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology

/-! ### Real Dilogarithm $\mathrm{Li}_2(x)$ -/

section RealDilog

/-- The real dilogarithm $\mathrm{Li}_2(x) = \mathrm{Re}\,\mathrm{Li}_2((x : \mathbb{C}))$. -/
noncomputable def realDilog (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (x : ℂ)).re

/-- Definitional expansion of `realDilog`. -/
theorem realDilog_def (x : ℝ) :
    realDilog x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re := rfl

/-- Value of `realDilog` at `0`: $\mathrm{Li}_2(0) = 0$. -/
@[simp]
theorem realDilog_zero : realDilog 0 = 0 := by
  simp [realDilog, TauCeti.Polylog.polylog_zero]

/-- Basel value of `realDilog` at `1`: $\mathrm{Li}_2(1) = \pi^2 / 6$. -/
@[simp]
theorem realDilog_one : realDilog 1 = Real.pi ^ 2 / 6 := by
  rw [realDilog, Complex.ofReal_one, TauCeti.Polylog.polylog_two_one]; norm_cast

/-- Power-series identity $\mathrm{Li}_2(x) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n+1)^2}$ for
`|x| ≤ 1`. -/
theorem hasSum_realDilog {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (realDilog x) := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have h := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hz)
  refine h.congr_fun fun n ↦ ?_
  have hcast : ((x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) =
      (((x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]

/-- Closed-form `tsum` formula for `realDilog x` when `|x| ≤ 1`. -/
theorem realDilog_eq_tsum {x : ℝ} (hx : |x| ≤ 1) :
    realDilog x = ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) :=
  (hasSum_realDilog hx).tsum_eq.symm

/-- Continuity of `realDilog` on `[-1, 1]`. -/
theorem continuousOn_realDilog_Icc : ContinuousOn realDilog (Icc (-1 : ℝ) 1) := by
  have hmaps : MapsTo (fun x : ℝ ↦ (x : ℂ)) (Icc (-1 : ℝ) 1) (closedBall (0 : ℂ) 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hx
  exact (Complex.continuous_re.comp_continuousOn
    (TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp
      Complex.continuous_ofReal.continuousOn hmaps))

/-- Euler's reflection identity $\mathrm{Li}_2(r) + \mathrm{Li}_2(1 - r) = \frac{\pi^2}{6} -
\log r \log(1 - r)$ for $0 < r < 1$. -/
theorem realDilog_add_realDilog_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    realDilog r + realDilog (1 - r) = Real.pi ^ 2 / 6 - Real.log r * Real.log (1 - r) := by
  have hz : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr0)
  have h1z : 1 - (r : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
  have h := congrArg Complex.re (TauCeti.Polylog.polylog_two_add_polylog_two_one_sub hz h1z)
  have hlogr : Complex.log (r : ℂ) = (Real.log r : ℂ) := (Complex.ofReal_log hr0.le).symm
  have hlog1r : Complex.log (1 - (r : ℂ)) = (Real.log (1 - r) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
  simp only [realDilog, Complex.add_re, Complex.sub_re, hlogr, hlog1r] at h ⊢
  norm_cast at h

/-- Limit $\mathrm{Li}_2(1 - r^2) \to 0$ as $r \to 1^-$. -/
theorem tendsto_realDilog_one_sub_sq :
    Tendsto (fun r : ℝ ↦ realDilog (1 - r ^ 2)) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ realDilog (1 - r ^ 2)) 1 := by
    refine ContinuousWithinAt.continuousAt ?_
      (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4 / 3))
    refine (continuousOn_realDilog_Icc.comp
      (continuous_const.sub (continuous_pow 2)).continuousOn fun x hx ↦ ?_).continuousWithinAt
      (by norm_num)
    dsimp only [Pi.sub_apply]
    exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end RealDilog

/-! ### Closed-Form Geometric, Logarithmic, and Dilogarithmic Series on $[0, 1)$ -/

section RadialSeries

/-- Mercator series $\sum_{n=0}^{\infty} \frac{r^{n+1}}{n+1} = -\log(1 - r)$ for $r \in [0, 1)$. -/
theorem tsum_pow_div_nat_eq_neg_log {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, r ^ (n + 1) / (n + 1 : ℝ) = -Real.log (1 - r) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr0])).tsum_eq

/-- Summability of $\sum_{n=0}^{\infty} \frac{r^{n+1}}{n+1}$ for $r \in [0, 1)$. -/
theorem summable_pow_div_nat {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ r ^ (n + 1) / (n + 1 : ℝ)) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr0])).summable

/-- Shifted logarithmic series $\sum_{k=0}^{\infty} \frac{r^{k+2}}{k+2} = -(r + \log(1 - r))$ for
$r \in [0, 1)$. -/
theorem tsum_pow_div_nat_ge_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (k + 2) / (k + 2 : ℝ) = -(r + Real.log (1 - r)) := by
  have hs := summable_pow_div_nat hr0 hr1
  have hsplit := hs.sum_add_tsum_nat_add 1
  rw [tsum_pow_div_nat_eq_neg_log hr0 hr1] at hsplit
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, Nat.cast_add,
    Nat.cast_one] at hsplit
  have heq : (∑' k : ℕ, r ^ (k + 2) / (k + 2 : ℝ)) =
      ∑' i : ℕ, r ^ (i + 1 + 1) / ((i : ℝ) + 1 + 1) := by
    congr 1; ext k; ring_nf
  rw [heq]
  linarith

/-- Tail logarithmic series $\sum_{k=0}^{\infty} \frac{r^{k+N}}{k+N} =
-\left(\log(1 - r) + \sum_{n=1}^{N-1} \frac{r^n}{n}\right)$ for $1 \le N$ and $r \in [0, 1)$. -/
theorem tsum_pow_div_nat_tail {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (k + N) / (k + N : ℝ) =
      -(Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) := by
  have hs := summable_pow_div_nat hr0 hr1
  have hsplit := hs.sum_add_tsum_nat_add (N - 1)
  rw [tsum_pow_div_nat_eq_neg_log hr0 hr1] at hsplit
  have hfin : ∑ i ∈ Finset.range (N - 1), r ^ (i + 1) / ((i : ℝ) + 1) =
      ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ) := by
    have hshift : Finset.Icc 1 (N - 1) = (Finset.range (N - 1)).image (· + 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hn⟩ ↦ ⟨n - 1, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  rw [hfin] at hsplit
  have htail' : (∑' k : ℕ, r ^ (k + N) / (k + N : ℝ)) =
      ∑' i : ℕ, r ^ (i + (N - 1) + 1) / ((i : ℝ) + ((N - 1 : ℕ) : ℝ) + 1) := by
    congr 1; ext i
    have hiN : i + N = i + (N - 1) + 1 := by omega
    have hden : (i : ℝ) + (N : ℝ) = (i : ℝ) + ((N - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hiN
    rw [hiN, hden]
  push_cast at hsplit
  rw [htail']
  linarith

/-- Summability of $\sum_{n=0}^{\infty} \frac{r^{2(n+1)}}{(n+1)^2}$ for $r \in [0, 1]$. -/
theorem summable_pow_sq_div_nat_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Summable (fun n : ℕ ↦ r ^ (2 * (n + 1)) / ((n + 1 : ℝ) ^ 2)) := by
  have hr2 : |r ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]; nlinarith
  refine (hasSum_realDilog hr2).summable.congr fun n ↦ ?_
  rw [← pow_mul]

/-- Tail dilogarithm series $\sum_{k=0}^{\infty} \frac{r^{2(k+t+1)}}{(k+t+1)^2} =
\mathrm{Li}_2(r^2) - \sum_{n=1}^t \frac{r^{2n}}{n^2}$ for $r \in [0, 1]$. -/
theorem tsum_pow_sq_div_nat_sq_tail (t : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k + t + 1 : ℝ) ^ 2) =
      realDilog (r ^ 2) - ∑ n ∈ Finset.Icc 1 t, r ^ (2 * n) / ((n : ℝ) ^ 2) := by
  have hr2 : |r ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith
  have hs := summable_pow_sq_div_nat_sq hr0 hr1
  have hsplit := hs.sum_add_tsum_nat_add t
  have htot : ∑' n : ℕ, r ^ (2 * (n + 1)) / ((n + 1 : ℝ) ^ 2) = realDilog (r ^ 2) := by
    rw [realDilog_eq_tsum hr2]; congr 1; ext n; rw [← pow_mul]
  rw [htot] at hsplit
  have hfin : ∑ i ∈ Finset.range t, r ^ (2 * (i + 1)) / ((i : ℝ) + 1) ^ 2 =
      ∑ n ∈ Finset.Icc 1 t, r ^ (2 * n) / ((n : ℝ) ^ 2) := by
    have hshift : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hn⟩ ↦ ⟨n - 1, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  rw [hfin] at hsplit
  have htail : (∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k + t + 1 : ℝ) ^ 2)) =
      ∑' i : ℕ, r ^ (2 * (i + t + 1)) / ((i : ℝ) + (t : ℝ) + 1) ^ 2 := by
    congr 1
  rw [htail]
  push_cast at hsplit
  linarith

/-- Partial-fraction identity $\sum_{k=0}^{\infty} \frac{r^{k+2}}{(k+2)(k+1)} =
r + (1 - r)\log(1 - r)$ for $r \in [0, 1)$. -/
theorem tsum_pow_div_mul_pred_ge_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) = r + (1 - r) * Real.log (1 - r) := by
  have hs1 : Summable (fun k : ℕ ↦ r * (r ^ (k + 1) / (k + 1 : ℝ))) :=
    (summable_pow_div_nat hr0 hr1).mul_left r
  have hs2 : Summable (fun k : ℕ ↦ r ^ (k + 2) / (k + 2 : ℝ)) := by
    refine ((summable_nat_add_iff 1).mpr (summable_pow_div_nat hr0 hr1)).congr fun k ↦ ?_
    push_cast; ring_nf
  have hpf : (fun k : ℕ ↦ r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ)))) =
      fun k : ℕ ↦ r * (r ^ (k + 1) / (k + 1 : ℝ)) - r ^ (k + 2) / (k + 2 : ℝ) := by
    ext k
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hk1, hk2]
    ring
  rw [hpf, hs1.tsum_sub hs2, tsum_mul_left, tsum_pow_div_nat_eq_neg_log hr0 hr1,
    tsum_pow_div_nat_ge_two hr0 hr1]
  ring

/-- Summability of $\sum_{k=0}^{\infty} \frac{r^{k+2}}{(k+2)(k+1)}$ for $r \in [0, 1)$. -/
theorem summable_pow_div_mul_pred_ge_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ)))) := by
  have hs1 : Summable (fun k : ℕ ↦ r * (r ^ (k + 1) / (k + 1 : ℝ))) :=
    (summable_pow_div_nat hr0 hr1).mul_left r
  have hs2 : Summable (fun k : ℕ ↦ r ^ (k + 2) / (k + 2 : ℝ)) := by
    refine ((summable_nat_add_iff 1).mpr (summable_pow_div_nat hr0 hr1)).congr fun k ↦ ?_
    push_cast; ring_nf
  refine (hs1.sub hs2).congr fun k ↦ ?_
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  rw [pow_succ']
  field_simp [hk1, hk2]
  ring

/-- Tail series $\sum_{k=0}^{\infty} \frac{r^{k+N}}{(k+N)(k+N-1)} =
r + (1 - r)\log(1 - r) - \sum_{n=2}^{N-1} \frac{r^n}{n(n-1)}$ for $2 \le N$ and $r \in [0, 1)$. -/
theorem tsum_pow_div_mul_pred_tail {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (k + N) / (((k + N : ℝ)) * ((k + N : ℝ) - 1)) =
      r + (1 - r) * Real.log (1 - r) -
        ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hs := summable_pow_div_mul_pred_ge_two hr0 hr1
  have hsplit := hs.sum_add_tsum_nat_add (N - 2)
  rw [tsum_pow_div_mul_pred_ge_two hr0 hr1] at hsplit
  have hfin : ∑ i ∈ Finset.range (N - 2), r ^ (i + 2) / (((i : ℝ) + 2) * ((i : ℝ) + 1)) =
      ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hshift : Finset.Icc 2 (N - 1) = (Finset.range (N - 2)).image (· + 2) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h2, hn⟩ ↦ ⟨n - 2, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  rw [hfin] at hsplit
  push_cast at hsplit
  have htail : (∑' k : ℕ, r ^ (k + N) / (((k + N : ℝ)) * ((k + N : ℝ) - 1))) =
      ∑' i : ℕ, r ^ (i + (N - 2) + 2) / (((i : ℝ) + ((N - 2 : ℕ) : ℝ) + 2) *
        ((i : ℝ) + ((N - 2 : ℕ) : ℝ) + 1)) := by
    congr 1; ext i
    have hiN : i + N = i + (N - 2) + 2 := by omega
    have hden1 : (i : ℝ) + (N : ℝ) = (i : ℝ) + ((N - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hiN
    rw [hiN, hden1]
    ring
  rw [htail]
  linarith

/-- Quadratic partial-fraction identity
$\sum_{k=0}^{\infty} \frac{r^{2(k+2)}}{(k+2)^2 (k+1)^2} =
(r^2 + 1)\mathrm{Li}_2(r^2) + 2(r^2 - 1)\log(1 - r^2) - 3r^2$ for $r \in [0, 1)$. -/
theorem tsum_pow_sq_div_mul_pred_sq_ge_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (2 * (k + 2)) / (((k + 2 : ℝ) ^ 2) * ((k + 1 : ℝ) ^ 2)) =
      (r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2 := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hs_dilog : Summable (fun k : ℕ ↦ (r ^ 2) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) :=
    (hasSum_realDilog (by rw [abs_of_nonneg hr2_0]; exact hr2_1.le)).summable
  have hs_log : Summable (fun k : ℕ ↦ (r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) :=
    summable_pow_div_nat hr2_0 hr2_1
  have hs1 : Summable (fun k : ℕ ↦ r ^ 2 * ((r ^ 2) ^ (k + 1) / ((k + 1 : ℝ) ^ 2))) :=
    hs_dilog.mul_left (r ^ 2)
  have hs2 : Summable (fun k : ℕ ↦ (r ^ 2) ^ (k + 2) / ((k + 2 : ℝ) ^ 2)) := by
    refine ((summable_nat_add_iff 1).mpr hs_dilog).congr fun k ↦ ?_
    push_cast; ring_nf
  have hs3 : Summable (fun k : ℕ ↦ 2 * r ^ 2 * ((r ^ 2) ^ (k + 1) / (k + 1 : ℝ))) :=
    hs_log.mul_left (2 * r ^ 2)
  have hs4 : Summable (fun k : ℕ ↦ 2 * ((r ^ 2) ^ (k + 2) / (k + 2 : ℝ))) := by
    refine (((summable_nat_add_iff 1).mpr hs_log).mul_left 2).congr fun k ↦ ?_
    push_cast; ring_nf
  have hpf : (fun k : ℕ ↦ r ^ (2 * (k + 2)) / (((k + 2 : ℝ) ^ 2) * ((k + 1 : ℝ) ^ 2))) =
      fun k : ℕ ↦
        (r ^ 2 * ((r ^ 2) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) +
          (r ^ 2) ^ (k + 2) / ((k + 2 : ℝ) ^ 2)) -
        2 * r ^ 2 * ((r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) +
        2 * ((r ^ 2) ^ (k + 2) / (k + 2 : ℝ)) := by
    ext k
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have hpow : r ^ (2 * (k + 2)) = (r ^ 2) ^ (k + 2) := by rw [← pow_mul]
    rw [hpow, pow_succ' (r ^ 2) (k + 1)]
    field_simp [hk1, hk2]
    ring
  rw [hpf, ((hs1.add hs2).sub hs3).tsum_add hs4, (hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2]
  have ht1 : ∑' k : ℕ, r ^ 2 * ((r ^ 2) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) =
      r ^ 2 * realDilog (r ^ 2) := by
    rw [tsum_mul_left, realDilog_eq_tsum (by rw [abs_of_nonneg hr2_0]; exact hr2_1.le)]
  have ht2 : ∑' k : ℕ, (r ^ 2) ^ (k + 2) / ((k + 2 : ℝ) ^ 2) = realDilog (r ^ 2) - r ^ 2 := by
    have h := tsum_pow_sq_div_nat_sq_tail 1 hr0 hr1.le
    simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one, one_pow, div_one] at h
    convert h using 2
    ext k
    rw [← pow_mul]
    ring
  have ht3 : ∑' k : ℕ, 2 * r ^ 2 * ((r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) =
      2 * r ^ 2 * (-Real.log (1 - r ^ 2)) := by
    rw [tsum_mul_left, tsum_pow_div_nat_eq_neg_log hr2_0 hr2_1]
  have ht4 : ∑' k : ℕ, 2 * ((r ^ 2) ^ (k + 2) / (k + 2 : ℝ)) =
      2 * (-(r ^ 2 + Real.log (1 - r ^ 2))) := by
    rw [tsum_mul_left, tsum_pow_div_nat_ge_two hr2_0 hr2_1]
  rw [ht1, ht2, ht3, ht4]
  ring

/-- Summability of $\sum_{k=0}^{\infty} \frac{r^{2(k+2)}}{(k+2)^2 (k+1)^2}$ for $r \in [0, 1)$. -/
theorem summable_pow_sq_div_mul_pred_sq_ge_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ r ^ (2 * (k + 2)) / (((k + 2 : ℝ) ^ 2) * ((k + 1 : ℝ) ^ 2))) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hs_dilog : Summable (fun k : ℕ ↦ (r ^ 2) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) :=
    (hasSum_realDilog (by rw [abs_of_nonneg hr2_0]; exact hr2_1.le)).summable
  have hs_log : Summable (fun k : ℕ ↦ (r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) :=
    summable_pow_div_nat hr2_0 hr2_1
  have hs1 : Summable (fun k : ℕ ↦ r ^ 2 * ((r ^ 2) ^ (k + 1) / ((k + 1 : ℝ) ^ 2))) :=
    hs_dilog.mul_left (r ^ 2)
  have hs2 : Summable (fun k : ℕ ↦ (r ^ 2) ^ (k + 2) / ((k + 2 : ℝ) ^ 2)) := by
    refine ((summable_nat_add_iff 1).mpr hs_dilog).congr fun k ↦ ?_
    push_cast; ring_nf
  have hs3 : Summable (fun k : ℕ ↦ 2 * r ^ 2 * ((r ^ 2) ^ (k + 1) / (k + 1 : ℝ))) :=
    hs_log.mul_left (2 * r ^ 2)
  have hs4 : Summable (fun k : ℕ ↦ 2 * ((r ^ 2) ^ (k + 2) / (k + 2 : ℝ))) := by
    refine (((summable_nat_add_iff 1).mpr hs_log).mul_left 2).congr fun k ↦ ?_
    push_cast; ring_nf
  refine (((hs1.add hs2).sub hs3).add hs4).congr fun k ↦ ?_
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  have hpow : r ^ (2 * (k + 2)) = (r ^ 2) ^ (k + 2) := by rw [← pow_mul]
  rw [hpow, pow_succ' (r ^ 2) (k + 1)]
  field_simp [hk1, hk2]
  ring

/-- Tail quadratic partial-fraction series
$\sum_{k=0}^{\infty} \frac{r^{2(k+t+1)}}{(k+t+1)^2 (k+t)^2} =
(r^2 + 1)\mathrm{Li}_2(r^2) + 2(r^2 - 1)\log(1 - r^2) - 3r^2 -
\sum_{n=2}^t \frac{r^{2n}}{n^2 (n-1)^2}$ for $1 \le t$ and $r \in [0, 1)$. -/
theorem tsum_pow_sq_div_mul_pred_sq_tail {t : ℕ} (ht : 1 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ (2 * (k + t + 1)) / (((k + t + 1 : ℝ) ^ 2) * ((k + t : ℝ) ^ 2)) =
      (r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2 -
        ∑ n ∈ Finset.Icc 2 t, r ^ (2 * n) / (((n : ℝ) ^ 2) * (((n : ℝ) - 1) ^ 2)) := by
  have hs := summable_pow_sq_div_mul_pred_sq_ge_two hr0 hr1
  have hsplit := hs.sum_add_tsum_nat_add (t - 1)
  rw [tsum_pow_sq_div_mul_pred_sq_ge_two hr0 hr1] at hsplit
  have hfin : ∑ i ∈ Finset.range (t - 1),
      r ^ (2 * (i + 2)) / (((i : ℝ) + 2) ^ 2 * ((i : ℝ) + 1) ^ 2) =
      ∑ n ∈ Finset.Icc 2 t, r ^ (2 * n) / (((n : ℝ) ^ 2) * (((n : ℝ) - 1) ^ 2)) := by
    have hshift : Finset.Icc 2 t = (Finset.range (t - 1)).image (· + 2) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h2, hn⟩ ↦ ⟨n - 2, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  rw [hfin] at hsplit
  push_cast at hsplit
  have htail : (∑' k : ℕ, r ^ (2 * (k + t + 1)) / (((k + t + 1 : ℝ) ^ 2) * ((k + t : ℝ) ^ 2))) =
      ∑' i : ℕ, r ^ (2 * (i + (t - 1) + 2)) /
        (((i : ℝ) + ((t - 1 : ℕ) : ℝ) + 2) ^ 2 * ((i : ℝ) + ((t - 1 : ℕ) : ℝ) + 1) ^ 2) := by
    congr 1; ext i
    have hit : i + t + 1 = i + (t - 1) + 2 := by omega
    have h2 : 2 * (i + t + 1) = 2 * (i + (t - 1) + 2) := by omega
    have hden1 : (i : ℝ) + (t : ℝ) + 1 = (i : ℝ) + ((t - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast hit
    have hden2 : (i : ℝ) + (t : ℝ) = (i : ℝ) + ((t - 1 : ℕ) : ℝ) + 1 := by linarith
    rw [h2, hden1, hden2]
  rw [htail]
  linarith

end RadialSeries

/-! ### Alternating Series Partial-Sum Limits and Radial Limits as $r \to 1^-$ -/

section AlternatingSeries

private lemma sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Partial-sum convergence $\sum_{n=0}^{N-1} \frac{(-1)^n}{n+1} \to \log 2$ as $N \to \infty$. -/
theorem tendsto_sum_range_neg_one_pow_div_nat :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (n + 1 : ℝ)
  have hpair : HasSum (fun k : ℕ ↦ a (2 * k) + a (2 * k + 1)) (Real.log 2) := by
    have hbase := Harmonic.hasSum_one_div_nat_add_one_mul_two_mul_add_one.mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (2 * Real.log 2) = Real.log 2 by ring] at hbase
    refine hbase.congr_fun fun k ↦ ?_
    dsimp only [a]
    have hp1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hp2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hp1]; ring
    rw [hp1, hp2]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hk3 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk1, hk2, hk3]
    ring
  have hpair_lim : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (a (2 * k) + a (2 * k + 1)))
      atTop (𝓝 (Real.log 2)) :=
    hpair.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hpair_lim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hpair_lim (ε / 2) (half_pos hε)
  have hvan : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simp [a, norm_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hvan (ε / 2) (half_pos hε)
  refine ⟨max (2 * M) (N₁ + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h2m : 2 * M ≤ 2 * m := le_of_max_le_left hn
    have hm : M ≤ m := by omega
    rw [sum_range_two_mul]
    exact (hM m hm).trans (half_lt_self hε)
  · have h2m : 2 * M ≤ 2 * m + 1 := le_of_max_le_left hn
    have hm : M ≤ m := by omega
    have hn1 : N₁ ≤ 2 * m := by
      have h2m1 : N₁ + 1 ≤ 2 * m + 1 := le_of_max_le_right hn
      omega
    rw [Finset.sum_range_succ, sum_range_two_mul, Real.dist_eq]
    have h1 := Real.dist_eq _ _ ▸ hM m hm
    have h2 := Real.dist_eq _ _ ▸ hN₁ (2 * m) hn1
    simp only [sub_zero] at h2
    calc |(∑ k ∈ Finset.range m, (a (2 * k) + a (2 * k + 1))) + a (2 * m) - Real.log 2|
        = |(∑ k ∈ Finset.range m, (a (2 * k) + a (2 * k + 1)) - Real.log 2) + a (2 * m)| := by
          ring_nf
      _ ≤ |∑ k ∈ Finset.range m, (a (2 * k) + a (2 * k + 1)) - Real.log 2| + |a (2 * m)| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- Partial-sum convergence $\sum_{k=0}^{N-1} \frac{(-1)^{k+1}}{k+2} \to \log 2 - 1$ as
$N \to \infty$ (eq. `\label{e-2.3}`). -/
theorem tendsto_sum_range_neg_one_pow_succ_div_ge_two :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ))
      atTop (𝓝 (Real.log 2 - 1)) := by
  have hshift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / (n + 1 : ℝ))
      atTop (𝓝 (Real.log 2)) :=
    tendsto_sum_range_neg_one_pow_div_nat.comp (tendsto_add_atTop_nat 1)
  have hsub := hshift.sub_const (1 : ℝ)
  refine hsub.congr fun N ↦ ?_
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; ring

/-- Partial-sum convergence $\sum_{k=0}^{N-1} \frac{(-1)^{k+1}}{(k+2)(k+1)} \to 1 - 2\log 2$ as
$N \to \infty$ (eq. `\label{e-2.23}`). -/
theorem tendsto_sum_range_neg_one_pow_succ_div_mul_pred_ge_two :
    Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))))
      atTop (𝓝 (1 - 2 * Real.log 2)) := by
  have h1 := tendsto_sum_range_neg_one_pow_div_nat.neg
  have h2 := tendsto_sum_range_neg_one_pow_succ_div_ge_two
  have hcomb := h1.sub h2
  rw [show -Real.log 2 - (Real.log 2 - 1) = 1 - 2 * Real.log 2 by ring] at hcomb
  refine hcomb.congr fun N ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
  rw [pow_succ']
  field_simp [hk1, hk2]
  ring

/-- Radial lower-bound identity for $\mathcal{P}^0_{\mathcal{H}}(\alpha)$:
for $r \in [0, 1)$, $r + \sum_{k=0}^{\infty} \frac{2(1-\alpha)(-1)^{k+1} r^{k+2}}{k+2} =
r + 2(1-\alpha)(\log(1 + r) - r)$. -/
theorem tsum_radial_lower_PAlpha (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r + ∑' k : ℕ, 2 * (1 - α) * (-1 : ℝ) ^ (k + 1) * r ^ (k + 2) / (k + 2 : ℝ) =
      r + 2 * (1 - α) * (Real.log (1 + r) - r) := by
  have hnegr : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr0]; exact hr1
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hnegr).summable
  have hsplit := hs.sum_add_tsum_nat_add 1
  rw [(Real.hasSum_pow_div_log_of_abs_lt_one hnegr).tsum_eq] at hsplit
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add]
    at hsplit
  push_cast at hsplit
  have htail : (∑' k : ℕ, 2 * (1 - α) * (-1 : ℝ) ^ (k + 1) * r ^ (k + 2) / (k + 2 : ℝ)) =
      -(2 * (1 - α)) * ∑' i : ℕ, (-r) ^ (i + 1 + 1) / ((i : ℝ) + 1 + 1) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    have hpow : (-r) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1) * r ^ (k + 2)) := by
      have h1 : (-r) ^ (k + 1 + 1) = (-1 : ℝ) ^ (k + 2) * r ^ (k + 2) := by
        rw [show (-r : ℝ) = (-1 : ℝ) * r by ring, mul_pow]
      rw [h1, pow_succ (-1 : ℝ) (k + 1)]
      ring
    rw [hpow]
    ring_nf
  rw [htail]
  linear_combination -(2 * (1 - α)) * hsplit

/-- Radial limit as $r \to 1^-$ of the lower-bound expression in
$\mathcal{P}^0_{\mathcal{H}}(\alpha)$. -/
theorem tendsto_radial_lower_PAlpha (α : ℝ) :
    Tendsto (fun r : ℝ ↦ r + 2 * (1 - α) * (Real.log (1 + r) - r))
      (nhdsWithin 1 (Iio 1)) (𝓝 (1 + 2 * (1 - α) * (Real.log 2 - 1))) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ r + 2 * (1 - α) * (Real.log (1 + r) - r)) 1 := by
    refine ContinuousAt.add continuousAt_id (ContinuousAt.mul continuousAt_const ?_)
    refine ContinuousAt.sub ?_ continuousAt_id
    exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
  ring_nf

/-- Radial lower-bound identity for $\mathcal{P}^0_{\mathcal{H}}(M)$:
for $r \in [0, 1)$, $r + 2M \sum_{k=0}^{\infty} \frac{(-1)^{k+1} r^{k+2}}{(k+2)(k+1)} =
r + 2M(r - (1 + r)\log(1 + r))$. -/
theorem tsum_radial_lower_PM (M : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r + 2 * M * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) =
      r + 2 * M * (r - (1 + r) * Real.log (1 + r)) := by
  have hnegr : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr0]; exact hr1
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hnegr).summable
  have hs1 : Summable (fun k : ℕ ↦ r * ((-r) ^ (k + 1) / (k + 1 : ℝ))) := hs.mul_left r
  have hs2 : Summable (fun k : ℕ ↦ (-r) ^ (k + 2) / (k + 2 : ℝ)) := by
    refine ((summable_nat_add_iff 1).mpr hs).congr fun k ↦ ?_
    push_cast; ring_nf
  have hsplit := hs.sum_add_tsum_nat_add 1
  rw [(Real.hasSum_pow_div_log_of_abs_lt_one hnegr).tsum_eq] at hsplit
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add]
    at hsplit
  push_cast at hsplit
  have hts2 : ∑' k : ℕ, (-r) ^ (k + 2) / (k + 2 : ℝ) = r - Real.log (1 + r) := by
    have heq : (∑' k : ℕ, (-r) ^ (k + 2) / (k + 2 : ℝ)) =
        ∑' i : ℕ, (-r) ^ (i + 1 + 1) / ((i : ℝ) + 1 + 1) := by
      congr 1; ext k; ring_nf
    rw [heq]; linarith
  have hpf : (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ)))) =
      fun k : ℕ ↦ r * ((-r) ^ (k + 1) / (k + 1 : ℝ)) + (-r) ^ (k + 2) / (k + 2 : ℝ) := by
    ext k
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have hp1 : (-r) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * r ^ (k + 1) := by
      rw [show (-r : ℝ) = (-1 : ℝ) * r by ring, mul_pow]
    have hp2 : (-r) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1) * r ^ (k + 2)) := by
      rw [show (-r : ℝ) = (-1 : ℝ) * r by ring, mul_pow, pow_succ (-1 : ℝ) (k + 1)]
      ring
    rw [hp1, hp2, pow_succ' r (k + 1)]
    field_simp [hk1, hk2]
    ring
  rw [hpf, hs1.tsum_add hs2, tsum_mul_left,
    (Real.hasSum_pow_div_log_of_abs_lt_one hnegr).tsum_eq, hts2]
  simp only [sub_neg_eq_add]
  ring_nf

/-- Radial limit as $r \to 1^-$ of the lower-bound expression in
$\mathcal{P}^0_{\mathcal{H}}(M)$. -/
theorem tendsto_radial_lower_PM (M : ℝ) :
    Tendsto (fun r : ℝ ↦ r + 2 * M * (r - (1 + r) * Real.log (1 + r)))
      (nhdsWithin 1 (Iio 1)) (𝓝 (1 + 2 * M * (1 - 2 * Real.log 2))) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ r + 2 * M * (r - (1 + r) * Real.log (1 + r))) 1 := by
    refine ContinuousAt.add continuousAt_id (ContinuousAt.mul continuousAt_const ?_)
    refine ContinuousAt.sub continuousAt_id (ContinuousAt.mul (by fun_prop) ?_)
    exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
  ring_nf

end AlternatingSeries

end Papers.arxiv_2212_05710
