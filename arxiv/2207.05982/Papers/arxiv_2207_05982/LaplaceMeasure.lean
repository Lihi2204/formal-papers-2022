module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v1),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2207_05982.SublinearBase

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Centered Laplace($1/n$) Measures, Logarithmic Asymptotics, and Inverted V-Shaped Exposing Maps

This module constructs the centered Laplace($1/n$) probability measures on `ℝ` with Lebesgue
density $h_n(x) = \frac{n}{2} e^{-n |x|}$ and establishes all concrete measure-theoretic identities
and logarithmic asymptotics needed for the classical Laplace large deviation example in Section 5 of
José M. Zapata, *"On the representation of weakly maxitive monetary risk measures and their rate
functions"* (`arXiv:2207.05982v1`):

1. **Centered Laplace($1/n$) density, probability measure, and sublinear expectation sequence**:
   `laplaceScaleDensity`, `laplaceScaleMeasure` (extended by `Measure.dirac 0` at `n = 0` so every
   `n : ℕ` yields a genuine Borel probability measure on `ℝ`), and `laplaceSublinearSeq`.
2. **Exact tail measures, interval mass, and logarithmic tail limits**: closed-form evaluation of
   `laplaceScaleMeasure n (Set.Icc (-r) r)ᶜ = ENNReal.ofReal (Real.exp (-n * r))` for `n ≠ 0` and
   `0 ≤ r`, scaled logarithmic convergence at speed `1 / n` to `-r`, and exact evaluation on
   `[0, 1]` with logarithmic limit `0`.
3. **Linear test functions (`y ∈ ℝ`)**: closed-form evaluation of the scaled exponential integral
   $\int_{\mathbb{R}} e^{n y x} \, d\mu_n(x)$, equal to $(1 - y^2)^{-1}$ when $|y| < 1$ (giving
   scaled logarithmic limit `0`) and `⊤` when `1 ≤ |y|` (giving scaled logarithmic limit `⊤`).
4. **Inverted V-shaped exposing functions $f_a(x) = |a| - 2 |x - a|$**: bundled continuous maps
   `invertedVFun a : C(ℝ, ℝ)`, pointwise exposing inequalities relative to `|x|`, supremum over
   `a : ℝ` (contrasted with `0 ≤ a` at `x = -1`), uniform integral sandwich bounds in
   $[e^{-3}, 1]$, and scaled logarithmic convergence to `0`.

## Main declarations

- `Papers.arxiv_2207_05982.laplaceScaleDensity`, `Papers.arxiv_2207_05982.laplaceScaleMeasure`,
  `Papers.arxiv_2207_05982.instIsProbabilityMeasureLaplaceScaleMeasure`,
  `Papers.arxiv_2207_05982.laplaceSublinearSeq`,
  `Papers.arxiv_2207_05982.isBorelSublinearExpectation_laplaceSublinearSeq`,
  `Papers.arxiv_2207_05982.sublinearCapacity_laplaceSublinearSeq`.
- `Papers.arxiv_2207_05982.laplaceScaleMeasure_compl_Icc`,
  `Papers.arxiv_2207_05982.tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc`,
  `Papers.arxiv_2207_05982.limsup_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc`,
  `Papers.arxiv_2207_05982.liminf_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc`,
  `Papers.arxiv_2207_05982.laplaceScaleMeasure_Icc_zero_one`,
  `Papers.arxiv_2207_05982.limsup_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one`.
- `Papers.arxiv_2207_05982.lintegral_exp_mul_laplaceScaleMeasure_of_abs_lt_one`,
  `Papers.arxiv_2207_05982.tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one`,
  `Papers.arxiv_2207_05982.lintegral_exp_mul_laplaceScaleMeasure_of_one_le_abs`,
  `Papers.arxiv_2207_05982.tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs`.
- `Papers.arxiv_2207_05982.invertedVFun`, `Papers.arxiv_2207_05982.invertedVFun_self`,
  `Papers.arxiv_2207_05982.invertedVFun_le_abs`,
  `Papers.arxiv_2207_05982.invertedVFun_lt_abs_of_ne`,
  `Papers.arxiv_2207_05982.iSup_invertedVFun_real`,
  `Papers.arxiv_2207_05982.iSup_invertedVFun_nonneg_neg_one`,
  `Papers.arxiv_2207_05982.ofReal_exp_neg_three_le_lintegral_exp_invertedVFun`,
  `Papers.arxiv_2207_05982.lintegral_exp_invertedVFun_le_one`,
  `Papers.arxiv_2207_05982.tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun`.

## Source correspondence

- Section 5, Example 5.5 (lines 1042–1051 of `submissionJMAA.tex`):
  `laplaceScaleDensity`, `laplaceScaleMeasure`, `laplaceSublinearSeq`,
  `laplaceScaleMeasure_compl_Icc`, `tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc`.
- Section 5, Example 5.5 (lines 1052–1060 of `submissionJMAA.tex`):
  `lintegral_exp_mul_laplaceScaleMeasure_of_abs_lt_one`,
  `lintegral_exp_mul_laplaceScaleMeasure_of_one_le_abs`,
  `tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one`,
  `tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs`.
- Section 5, Example 5.5 (lines 1067–1103 of `submissionJMAA.tex`):
  `invertedVFun`, `iSup_invertedVFun_real`, `iSup_invertedVFun_nonneg_neg_one`,
  `tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun`,
  `laplaceScaleMeasure_Icc_zero_one`,
  `limsup_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one`.
-/

public section

namespace Papers.arxiv_2207_05982

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Centered Laplace($1/n$) Density, Probability Measure, and Sublinear Expectation -/

/-- Lebesgue density $h_n(x) = \frac{n}{2} e^{-n |x|}$ (valued in `ℝ≥0∞`) of the centered Laplace
distribution with scale parameter $1 / n$ on `ℝ`. -/
noncomputable def laplaceScaleDensity (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n : ℝ) / 2) * Real.exp (-(n : ℝ) * |x|))

/-- Definitional unfolding of `laplaceScaleDensity`. -/
theorem laplaceScaleDensity_def (n : ℕ) (x : ℝ) :
    laplaceScaleDensity n x = ENNReal.ofReal (((n : ℝ) / 2) * Real.exp (-(n : ℝ) * |x|)) := by
  rfl

@[simp, grind =]
theorem laplaceScaleDensity_zero (x : ℝ) : laplaceScaleDensity 0 x = 0 := by
  simp [laplaceScaleDensity_def]

@[simp, grind =]
theorem laplaceScaleDensity_neg (n : ℕ) (x : ℝ) :
    laplaceScaleDensity n (-x) = laplaceScaleDensity n x := by
  simp [laplaceScaleDensity_def]

@[simp]
theorem laplaceScaleDensity_ne_top (n : ℕ) (x : ℝ) : laplaceScaleDensity n x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- For every `n : ℕ`, `laplaceScaleDensity n` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_laplaceScaleDensity (n : ℕ) : Measurable (laplaceScaleDensity n) := by
  unfold laplaceScaleDensity
  fun_prop

private lemma setLIntegral_ofReal_exp_neg_mul_Ioi {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫⁻ x in Ioi c, ENNReal.ofReal (Real.exp (-b * x)) =
      ENNReal.ofReal (Real.exp (-b * c) / b) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * x)) (Ioi c) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 hb) c]
  congr 1
  ring

private lemma setLIntegral_ofReal_exp_mul_Iic {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫⁻ x in Iic c, ENNReal.ofReal (Real.exp (b * x)) =
      ENNReal.ofReal (Real.exp (b * c) / b) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (b * x)) (Iic c) :=
    integrableOn_exp_mul_Iic hb c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  rw [integral_exp_mul_Iic hb c]

private lemma setLIntegral_laplaceScaleDensity_Ioi {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in Ioi r, laplaceScaleDensity n x =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * r) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hcongr : EqOn (laplaceScaleDensity n)
      (fun x ↦ ENNReal.ofReal ((n : ℝ) / 2) * ENNReal.ofReal (Real.exp (-(n : ℝ) * x)))
      (Ioi r) := fun x hx ↦ by
    have hx_nonneg : 0 ≤ x := hr.trans (mem_Ioi.1 hx).le
    rw [laplaceScaleDensity_def, abs_of_nonneg hx_nonneg,
      ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ (by fun_prop),
    setLIntegral_ofReal_exp_neg_mul_Ioi hn_pos r,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hn_ne]

private lemma setLIntegral_laplaceScaleDensity_Iic_neg {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in Iic (-r), laplaceScaleDensity n x =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * r) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hcongr : EqOn (laplaceScaleDensity n)
      (fun x ↦ ENNReal.ofReal ((n : ℝ) / 2) * ENNReal.ofReal (Real.exp ((n : ℝ) * x)))
      (Iic (-r)) := fun x hx ↦ by
    have hx_nonpos : x ≤ 0 := (mem_Iic.1 hx).trans (neg_nonpos.2 hr)
    dsimp only
    rw [laplaceScaleDensity_def, abs_of_nonpos hx_nonpos, ENNReal.ofReal_mul (by positivity)]
    congr 3
    ring
  rw [setLIntegral_congr_fun measurableSet_Iic hcongr,
    lintegral_const_mul _ (by fun_prop),
    setLIntegral_ofReal_exp_mul_Iic hn_pos (-r),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hexp : (n : ℝ) * (-r) = -(n : ℝ) * r := by ring
  rw [hexp]
  field_simp [hn_ne]

private lemma lintegral_laplaceScaleDensity {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x, laplaceScaleDensity n x = 1 := by
  have hsplit : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
  rw [← setLIntegral_univ, hsplit,
    lintegral_union measurableSet_Ioi hdisj,
    show Iic (0 : ℝ) = Iic (-(0 : ℝ)) by simp,
    setLIntegral_laplaceScaleDensity_Iic_neg hn le_rfl,
    setLIntegral_laplaceScaleDensity_Ioi hn le_rfl]
  simp only [mul_zero, Real.exp_zero]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-- Centered Laplace probability measure on `ℝ` with scale parameter $1 / n$ for $n \ge 1$
(density $\frac{n}{2} e^{-n |x|}$ with respect to Lebesgue measure), extended by `Measure.dirac 0`
at the degenerate index `n = 0`. -/
noncomputable def laplaceScaleMeasure (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0 else volume.withDensity (laplaceScaleDensity n)

/-- Definitional unfolding of `laplaceScaleMeasure`. -/
theorem laplaceScaleMeasure_def (n : ℕ) :
    laplaceScaleMeasure n =
      if n = 0 then Measure.dirac 0 else volume.withDensity (laplaceScaleDensity n) := by
  rfl

@[simp, grind =]
theorem laplaceScaleMeasure_zero : laplaceScaleMeasure 0 = Measure.dirac 0 := by
  simp [laplaceScaleMeasure_def]

/-- For every nonzero `n : ℕ`, `laplaceScaleMeasure n` is Lebesgue measure weighted by
`laplaceScaleDensity n`. -/
@[grind =]
theorem laplaceScaleMeasure_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    laplaceScaleMeasure n = volume.withDensity (laplaceScaleDensity n) := by
  simp [laplaceScaleMeasure_def, hn]

/-- Evaluation of `laplaceScaleMeasure n` (`n ≠ 0`) on a measurable set `A ⊆ ℝ` as a Lebesgue set
integral of `laplaceScaleDensity n`. -/
theorem laplaceScaleMeasure_apply {n : ℕ} (hn : n ≠ 0) {A : Set ℝ} (hA : MeasurableSet A) :
    laplaceScaleMeasure n A = ∫⁻ x in A, laplaceScaleDensity n x := by
  rw [laplaceScaleMeasure_of_ne_zero hn, withDensity_apply _ hA]

/-- Lebesgue integral against `laplaceScaleMeasure n` (`n ≠ 0`) of any measurable nonnegative
function `g : ℝ → ℝ≥0∞`. -/
theorem lintegral_laplaceScaleMeasure_of_ne_zero {n : ℕ} (hn : n ≠ 0) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂(laplaceScaleMeasure n) = ∫⁻ x, laplaceScaleDensity n x * g x := by
  rw [laplaceScaleMeasure_of_ne_zero hn,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_laplaceScaleDensity n) hg]
  rfl

/-- Every `laplaceScaleMeasure n` (`n : ℕ`) is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureLaplaceScaleMeasure (n : ℕ) :
    IsProbabilityMeasure (laplaceScaleMeasure n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [laplaceScaleMeasure_zero]
    infer_instance
  · refine ⟨?_⟩
    rw [laplaceScaleMeasure_apply hn MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_laplaceScaleDensity hn

/-- Sequence of Borel sublinear (in fact linear) expectations
$\mathcal{E}_n(f) = \int_{\mathbb{R}} f(x) \, d\mu_n(x)$ induced by `laplaceScaleMeasure n` on
`BorelNNRealFun ℝ`. -/
noncomputable def laplaceSublinearSeq (n : ℕ) : BorelNNRealFun ℝ → ℝ≥0∞ :=
  probBorelExpectation (laplaceScaleMeasure n) id

/-- Definitional unfolding of `laplaceSublinearSeq`. -/
theorem laplaceSublinearSeq_def (n : ℕ) :
    laplaceSublinearSeq n = probBorelExpectation (laplaceScaleMeasure n) id := by
  rfl

@[simp, grind =]
theorem laplaceSublinearSeq_apply (n : ℕ) (f : BorelNNRealFun ℝ) :
    laplaceSublinearSeq n f = ∫⁻ x, (f x : ℝ≥0∞) ∂(laplaceScaleMeasure n) := by
  rw [laplaceSublinearSeq_def, probBorelExpectation_def]
  rfl

/-- Evaluating `laplaceSublinearSeq n` on `BorelNNRealFun.ofERealExp` for a coerced real-valued
measurable function reduces directly to the `lintegral` of `ENNReal.ofReal (Real.exp ·)`. -/
theorem laplaceSublinearSeq_ofERealExp_coe (n : ℕ) (g : ℝ → ℝ)
    (hg : Measurable (fun x : ℝ ↦ (g x : EReal)))
    (htop : ∀ x : ℝ, (g x : EReal) ≠ ⊤) :
    laplaceSublinearSeq n (BorelNNRealFun.ofERealExp ℝ (fun x ↦ (g x : EReal)) hg htop) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂(laplaceScaleMeasure n) := by
  rw [laplaceSublinearSeq_apply]
  refine lintegral_congr fun x ↦ ?_
  rw [BorelNNRealFun.coe_ofERealExp_apply, EReal.exp_coe]

/-- For every `n : ℕ`, `laplaceSublinearSeq n` is a Borel sublinear expectation on
`BorelNNRealFun ℝ`. -/
theorem isBorelSublinearExpectation_laplaceSublinearSeq (n : ℕ) :
    IsBorelSublinearExpectation (laplaceSublinearSeq n) := by
  rw [laplaceSublinearSeq_def]
  exact isBorelSublinearExpectation_probBorelExpectation (laplaceScaleMeasure n) measurable_id

/-- On every Borel measurable set `A : Set ℝ`, the capacity associated with `laplaceSublinearSeq n`
recovers `laplaceScaleMeasure n A`. -/
@[grind =]
theorem sublinearCapacity_laplaceSublinearSeq (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    sublinearCapacity (laplaceSublinearSeq n) A = laplaceScaleMeasure n A := by
  rw [laplaceSublinearSeq_def, sublinearCapacity_probBorelExpectation _ measurable_id hA,
    preimage_id]

/-! ### 2. Exact Tail Measures, `[0, 1]` Mass, and Logarithmic Asymptotics -/

/-- Exact upper tail mass `laplaceScaleMeasure n (r, ∞) = \frac{1}{2} e^{-n r}` for `n ≠ 0` and
`0 ≤ r`. -/
theorem laplaceScaleMeasure_Ioi {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    laplaceScaleMeasure n (Ioi r) = ENNReal.ofReal (Real.exp (-(n : ℝ) * r) / 2) := by
  rw [laplaceScaleMeasure_apply hn measurableSet_Ioi]
  exact setLIntegral_laplaceScaleDensity_Ioi hn hr

/-- Exact lower tail mass `laplaceScaleMeasure n (-∞, -r) = \frac{1}{2} e^{-n r}` for `n ≠ 0` and
`0 ≤ r`. -/
theorem laplaceScaleMeasure_Iio_neg {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    laplaceScaleMeasure n (Iio (-r)) = ENNReal.ofReal (Real.exp (-(n : ℝ) * r) / 2) := by
  rw [laplaceScaleMeasure_apply hn measurableSet_Iio, setLIntegral_congr Iio_ae_eq_Iic]
  exact setLIntegral_laplaceScaleDensity_Iic_neg hn hr

/-- For every nonzero `n : ℕ` and `0 ≤ r`, the two-sided Laplace($1/n$) tail outside `[-r, r]` has
exact mass $e^{-n r}$. -/
theorem laplaceScaleMeasure_compl_Icc {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    laplaceScaleMeasure n (Icc (-r) r)ᶜ = ENNReal.ofReal (Real.exp (-(n : ℝ) * r)) := by
  have hcompl : (Icc (-r) r)ᶜ = Iio (-r) ∪ Ioi r := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio (-r)) (Ioi r) :=
    disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ (mem_Iio.1 hx1).not_ge
      ((neg_le_self hr).trans (mem_Ioi.1 hx2).le)
  rw [hcompl, measure_union hdisj measurableSet_Ioi,
    laplaceScaleMeasure_Iio_neg hn hr, laplaceScaleMeasure_Ioi hn hr,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Specialization of `laplaceScaleMeasure_compl_Icc` to integer radii `m : ℕ` (`K_m = [-m, m]`). -/
theorem laplaceScaleMeasure_compl_Icc_nat {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    laplaceScaleMeasure n (Icc (-(m : ℝ)) (m : ℝ))ᶜ =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (m : ℝ))) :=
  laplaceScaleMeasure_compl_Icc hn (Nat.cast_nonneg m)

/-- For every `0 ≤ r`, the scaled logarithmic tail mass
$\frac{1}{n} \log \mu_n([-r, r]^c)$ converges to $-r$ in `EReal` as $n \to \infty$. -/
theorem tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc {r : ℝ} (hr : 0 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Icc (-r) r)ᶜ))
      atTop (𝓝 (-((r : ℝ) : EReal))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [laplaceScaleMeasure_compl_Icc hn hr, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, ← EReal.coe_mul, ← EReal.coe_neg]
  congr 1
  field_simp [hn_real]

/-- Scaled logarithmic `limsup` of the Laplace($1/n$) tail outside `[-r, r]` equals `-r` for
`0 ≤ r`. -/
theorem limsup_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc {r : ℝ} (hr : 0 ≤ r) :
    limsup
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Icc (-r) r)ᶜ))
      atTop = -((r : ℝ) : EReal) :=
  (tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc hr).limsup_eq

/-- Scaled logarithmic `liminf` of the Laplace($1/n$) tail outside `[-r, r]` equals `-r` for
`0 ≤ r`. -/
theorem liminf_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc {r : ℝ} (hr : 0 ≤ r) :
    liminf
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Icc (-r) r)ᶜ))
      atTop = -((r : ℝ) : EReal) :=
  (tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc hr).liminf_eq

/-- For every `m : ℕ`, the scaled logarithmic tail mass outside `[-m, m]` converges to `-m` in
`EReal`. -/
theorem tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc_nat (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (laplaceScaleMeasure n (Icc (-(m : ℝ)) (m : ℝ))ᶜ))
      atTop (𝓝 (-((m : ℝ) : EReal))) :=
  tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc (Nat.cast_nonneg m)

/-- Scaled logarithmic `limsup` of the Laplace($1/n$) tail outside `[-m, m]` (`m : ℕ`) equals
`-m`. -/
theorem limsup_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc_nat (m : ℕ) :
    limsup
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (laplaceScaleMeasure n (Icc (-(m : ℝ)) (m : ℝ))ᶜ))
      atTop = -((m : ℝ) : EReal) :=
  limsup_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc (Nat.cast_nonneg m)

/-- Scaled logarithmic `liminf` of the Laplace($1/n$) tail outside `[-m, m]` (`m : ℕ`) equals
`-m`. -/
theorem liminf_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc_nat (m : ℕ) :
    liminf
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (laplaceScaleMeasure n (Icc (-(m : ℝ)) (m : ℝ))ᶜ))
      atTop = -((m : ℝ) : EReal) :=
  liminf_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc (Nat.cast_nonneg m)

/-- Exact Laplace($1/n$) mass of `[0, 1]` for `n ≠ 0`:
$\mu_n([0, 1]) = \frac{1 - e^{-n}}{2}$. -/
theorem laplaceScaleMeasure_Icc_zero_one {n : ℕ} (hn : n ≠ 0) :
    laplaceScaleMeasure n (Icc 0 1) = ENNReal.ofReal ((1 - Real.exp (-(n : ℝ))) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hn_pos.le)
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2.not_gt (mem_Ioi.1 hx2)
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hIoc : laplaceScaleMeasure n (Ioc 0 1) = laplaceScaleMeasure n (Icc 0 1) := by
    rw [laplaceScaleMeasure_apply hn measurableSet_Ioc,
      laplaceScaleMeasure_apply hn measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc]
  have hsum :
      laplaceScaleMeasure n (Icc 0 1) + ENNReal.ofReal (Real.exp (-(n : ℝ)) / 2) =
        ENNReal.ofReal ((1 - Real.exp (-(n : ℝ))) / 2) +
          ENNReal.ofReal (Real.exp (-(n : ℝ)) / 2) := by
    calc
      laplaceScaleMeasure n (Icc 0 1) + ENNReal.ofReal (Real.exp (-(n : ℝ)) / 2)
        = laplaceScaleMeasure n (Ioc 0 1) + laplaceScaleMeasure n (Ioi 1) := by
            rw [hIoc, laplaceScaleMeasure_Ioi hn zero_le_one, mul_one]
      _ = laplaceScaleMeasure n (Ioi 0) := by
            rw [← measure_union hdisj measurableSet_Ioi, hunion]
      _ = ENNReal.ofReal (1 / 2) := by
            rw [laplaceScaleMeasure_Ioi hn le_rfl, mul_zero, Real.exp_zero]
      _ = ENNReal.ofReal ((1 - Real.exp (-(n : ℝ))) / 2 + Real.exp (-(n : ℝ)) / 2) := by
            congr 1; ring
      _ = ENNReal.ofReal ((1 - Real.exp (-(n : ℝ))) / 2) +
            ENNReal.ofReal (Real.exp (-(n : ℝ)) / 2) :=
            ENNReal.ofReal_add (div_nonneg (sub_nonneg.2 hexp_le) zero_le_two) (by positivity)
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 hsum

/-- On `[0, 1]`, the scaled logarithmic mass $\frac{1}{n} \log \mu_n([0, 1])$ converges to `0` as
$n \to \infty$. -/
theorem tendsto_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Icc 0 1)))
      atTop (𝓝 0) := by
  have hreal :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((1 - Real.exp (-(n : ℝ))) / 2))
        atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hinner : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-(n : ℝ))) / 2) atTop (𝓝 (1 / 2)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div_const (2 : ℝ)
      rwa [sub_zero] at h
    have hlog :
        Tendsto (fun n : ℕ ↦ Real.log ((1 - Real.exp (-(n : ℝ))) / 2))
          atTop (𝓝 (Real.log (1 / 2))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp hinner
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using hinv.mul hlog
  have hereal :
      Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * Real.log ((1 - Real.exp (-(n : ℝ))) / 2) : ℝ) : EReal))
        atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.2 hreal
  refine hereal.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hexp_lt : Real.exp (-(n : ℝ)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hn_pos)
  have hpos : 0 < (1 - Real.exp (-(n : ℝ))) / 2 :=
    div_pos (sub_pos.2 hexp_lt) zero_lt_two
  rw [laplaceScaleMeasure_Icc_zero_one hn, ENNReal.log_ofReal_of_pos hpos, EReal.coe_mul]

/-- On `A = [0, 1]`, the scaled logarithmic `limsup` of `laplaceScaleMeasure n (Icc 0 1)` equals
`0 = -\inf_{y ∈ [0, 1]} |y|` (rather than `-\sup_{y ∈ [0, 1]} |y| = -1`). -/
theorem limsup_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one :
    limsup
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Icc 0 1)))
      atTop = 0 :=
  tendsto_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one.limsup_eq

/-- On `A = [0, 1]`, the scaled logarithmic `liminf` of `laplaceScaleMeasure n (Icc 0 1)` equals
`0`. -/
theorem liminf_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one :
    liminf
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (laplaceScaleMeasure n (Icc 0 1)))
      atTop = 0 :=
  tendsto_inv_nat_mul_log_laplaceScaleMeasure_Icc_zero_one.liminf_eq

/-! ### 3. Linear Test Functions (`y ∈ ℝ`) -/

/-- For `|y| < 1` and `n ≠ 0`, the scaled Laplace($1/n$) moment generating integral evaluates to the
`n`-independent finite constant `(1 - y ^ 2)⁻¹`:
$\int_{\mathbb{R}} e^{n y x} \, d\mu_n(x) = (1 - y^2)^{-1}$. -/
theorem lintegral_exp_mul_laplaceScaleMeasure_of_abs_lt_one {n : ℕ} (hn : n ≠ 0) {y : ℝ}
    (hy : |y| < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n) =
      ENNReal.ofReal ((1 - y ^ 2)⁻¹) := by
  obtain ⟨hy_gt, hy_lt⟩ := abs_lt.1 hy
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have hb₁ : 0 < (n : ℝ) * (1 + y) := mul_pos hn_pos h1py
  have hb₂ : 0 < (n : ℝ) * (1 - y) := mul_pos hn_pos h1my
  rw [lintegral_laplaceScaleMeasure_of_ne_zero hn (by fun_prop)]
  have hpt :
      (fun x : ℝ ↦ laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x)))) =
        fun x : ℝ ↦
          ENNReal.ofReal ((n : ℝ) / 2) *
            ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)) := by
    ext x
    rw [laplaceScaleDensity_def, ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring
  rw [hpt, lintegral_const_mul _ (by fun_prop)]
  have hsplit : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Iic_disjoint_Ioi le_rfl
  rw [← setLIntegral_univ, hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hleft :
      ∫⁻ x in Iic 0, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)) =
        ENNReal.ofReal (1 / ((n : ℝ) * (1 + y))) := by
    have hcongr :
        EqOn (fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)))
          (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (((n : ℝ) * (1 + y)) * x))) (Iic 0) :=
      fun x hx ↦ by
        dsimp only
        rw [abs_of_nonpos (mem_Iic.1 hx)]
        congr 2
        ring
    rw [setLIntegral_congr_fun measurableSet_Iic hcongr,
      setLIntegral_ofReal_exp_mul_Iic hb₁ 0, mul_zero, Real.exp_zero]
  have hright :
      ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)) =
        ENNReal.ofReal (1 / ((n : ℝ) * (1 - y))) := by
    have hcongr :
        EqOn (fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)))
          (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-((n : ℝ) * (1 - y)) * x))) (Ioi 0) :=
      fun x hx ↦ by
        dsimp only
        rw [abs_of_pos (mem_Ioi.1 hx)]
        congr 2
        ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      setLIntegral_ofReal_exp_neg_mul_Ioi hb₂ 0, mul_zero, Real.exp_zero]
  rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1py_ne : 1 + y ≠ 0 := h1py.ne'
  have h1my_ne : 1 - y ≠ 0 := h1my.ne'
  have hsq : 1 - y ^ 2 = (1 + y) * (1 - y) := by ring
  rw [hsq]
  field_simp [hn_ne, h1py_ne, h1my_ne]
  ring

/-- For `|y| < 1`, the scaled logarithmic Laplace($1/n$) exponential integral along the linear
functional `x ↦ y * x` converges to `0` as $n \to \infty$. -/
theorem tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one {y : ℝ} (hy : |y| < 1) :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n)))
      atTop (𝓝 0) := by
  have hy_sq : y ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one y).2 hy
  have hpos : 0 < (1 - y ^ 2)⁻¹ := inv_pos.2 (sub_pos.2 hy_sq)
  have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((1 - y ^ 2)⁻¹)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using hinv.mul_const (Real.log ((1 - y ^ 2)⁻¹))
  have hereal :
      Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * Real.log ((1 - y ^ 2)⁻¹) : ℝ) : EReal))
        atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.2 hreal
  refine hereal.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [lintegral_exp_mul_laplaceScaleMeasure_of_abs_lt_one hn hy,
    ENNReal.log_ofReal_of_pos hpos, EReal.coe_mul]

/-- Scaled logarithmic `limsup` along `x ↦ y * x` equals `0` whenever `|y| < 1`. -/
theorem limsup_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one {y : ℝ} (hy : |y| < 1) :
    limsup
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n)))
      atTop = 0 :=
  (tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one hy).limsup_eq

/-- Scaled logarithmic `liminf` along `x ↦ y * x` equals `0` whenever `|y| < 1`. -/
theorem liminf_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one {y : ℝ} (hy : |y| < 1) :
    liminf
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n)))
      atTop = 0 :=
  (tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one hy).liminf_eq

/-- For `1 ≤ |y|` and every `n ≠ 0`, the scaled Laplace($1/n$) exponential integral along
`x ↦ y * x` diverges to `⊤`. -/
theorem lintegral_exp_mul_laplaceScaleMeasure_of_one_le_abs {n : ℕ} (hn : n ≠ 0) {y : ℝ}
    (hy : 1 ≤ |y|) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n) = ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hc_ne : ENNReal.ofReal ((n : ℝ) / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (half_pos hn_pos)).ne'
  rw [lintegral_laplaceScaleMeasure_of_ne_zero hn (by fun_prop), eq_top_iff]
  rcases le_abs.1 hy with hy_ge | hy_le
  · calc
      (⊤ : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) / 2) * volume (Ioi (0 : ℝ)) := by
        rw [Real.volume_Ioi, ENNReal.mul_top hc_ne]
      _ = ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal ((n : ℝ) / 2) :=
        (setLIntegral_const (Ioi (0 : ℝ)) _).symm
      _ ≤ ∫⁻ x in Ioi (0 : ℝ),
            laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hx_pos : 0 < x := mem_Ioi.1 hx
        have hexp_ge : 1 ≤ Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|) := by
          rw [abs_of_pos hx_pos, Real.one_le_exp_iff]
          have hsub : (n : ℝ) * (y * x) - (n : ℝ) * x = (n : ℝ) * (y - 1) * x := by ring
          rw [hsub]
          exact mul_nonneg (mul_nonneg hn_pos.le (sub_nonneg.2 hy_ge)) hx_pos.le
        calc
          ENNReal.ofReal ((n : ℝ) / 2)
            = ENNReal.ofReal (((n : ℝ) / 2) * 1) := by rw [mul_one]
          _ ≤ ENNReal.ofReal (((n : ℝ) / 2) * Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
          _ = laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) := by
              rw [laplaceScaleDensity_def, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
                ← Real.exp_add]
              congr 3
              ring
      _ ≤ ∫⁻ x, laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) :=
        setLIntegral_le_lintegral _ _
  · calc
      (⊤ : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) / 2) * volume (Iio (0 : ℝ)) := by
        rw [Real.volume_Iio, ENNReal.mul_top hc_ne]
      _ = ∫⁻ _ in Iio (0 : ℝ), ENNReal.ofReal ((n : ℝ) / 2) :=
        (setLIntegral_const (Iio (0 : ℝ)) _).symm
      _ ≤ ∫⁻ x in Iio (0 : ℝ),
            laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) := by
        refine setLIntegral_mono' measurableSet_Iio fun x hx ↦ ?_
        have hx_neg : x < 0 := mem_Iio.1 hx
        have hexp_ge : 1 ≤ Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|) := by
          rw [abs_of_neg hx_neg, Real.one_le_exp_iff]
          have hsub : (n : ℝ) * (y * x) - (n : ℝ) * (-x) = (n : ℝ) * ((-y - 1) * (-x)) := by ring
          rw [hsub]
          exact mul_nonneg hn_pos.le
            (mul_nonneg (sub_nonneg.2 hy_le) (neg_nonneg.2 hx_neg.le))
        calc
          ENNReal.ofReal ((n : ℝ) / 2)
            = ENNReal.ofReal (((n : ℝ) / 2) * 1) := by rw [mul_one]
          _ ≤ ENNReal.ofReal (((n : ℝ) / 2) * Real.exp ((n : ℝ) * (y * x) - (n : ℝ) * |x|)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
          _ = laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) := by
              rw [laplaceScaleDensity_def, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
                ← Real.exp_add]
              congr 3
              ring
      _ ≤ ∫⁻ x, laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) :=
        setLIntegral_le_lintegral _ _

/-- For `1 ≤ |y|`, the scaled logarithmic Laplace($1/n$) exponential integral along `x ↦ y * x`
converges to `⊤` in `EReal` (being identically `⊤` for every `n ≥ 1`). -/
theorem tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n)))
      atTop (𝓝 ⊤) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hpos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_pos.2 (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))
  rw [lintegral_exp_mul_laplaceScaleMeasure_of_one_le_abs hn hy, ENNReal.log_top,
    EReal.mul_top_of_pos hpos]

/-- Scaled logarithmic `limsup` along `x ↦ y * x` equals `⊤` whenever `1 ≤ |y|`. -/
theorem limsup_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    limsup
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n)))
      atTop = ⊤ :=
  (tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs hy).limsup_eq

/-- Scaled logarithmic `liminf` along `x ↦ y * x` equals `⊤` whenever `1 ≤ |y|`. -/
theorem liminf_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    liminf
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * (y * x))) ∂(laplaceScaleMeasure n)))
      atTop = ⊤ :=
  (tendsto_inv_nat_mul_log_lintegral_exp_mul_of_one_le_abs hy).liminf_eq

/-! ### 4. Inverted V-Shaped Exposing Functions $f_a(x) = |a| - 2 |x - a|$ -/

/-- Bundled continuous inverted V-shaped function $f_a(x) = |a| - 2 |x - a|$ on `ℝ`. -/
noncomputable def invertedVFun (a : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ |a| - 2 * |x - a|, by fun_prop⟩

/-- Definitional unfolding of `invertedVFun`. -/
theorem invertedVFun_def (a : ℝ) :
    invertedVFun a = ⟨fun x ↦ |a| - 2 * |x - a|, by fun_prop⟩ := by
  rfl

@[simp, grind =]
theorem invertedVFun_apply (a x : ℝ) : invertedVFun a x = |a| - 2 * |x - a| := by
  rfl

/-- At `x = a`, `invertedVFun a a` attains `|a|`. -/
@[grind =]
theorem invertedVFun_self (a : ℝ) : invertedVFun a a = |a| := by
  simp

/-- Quantitative upper bound `invertedVFun a x - |x| ≤ -|x - a|` for all `a, x : ℝ`. -/
theorem invertedVFun_sub_abs_le (a x : ℝ) : invertedVFun a x - |x| ≤ -|x - a| := by
  have htri : |a| - |x| ≤ |x - a| := by
    rw [abs_sub_comm x a]
    exact abs_sub_abs_le_abs_sub a x
  rw [invertedVFun_apply]
  linarith

/-- Quantitative lower bound `-3 * |x - a| ≤ invertedVFun a x - |x|` for all `a, x : ℝ`. -/
theorem neg_three_mul_abs_sub_le_invertedVFun_sub_abs (a x : ℝ) :
    -3 * |x - a| ≤ invertedVFun a x - |x| := by
  have htri : |x| ≤ |a| + |x - a| := by
    simpa [add_sub_cancel] using abs_add_le a (x - a)
  rw [invertedVFun_apply]
  linarith

/-- Every inverted V-shaped function `invertedVFun a` is bounded above by `|x|` on `ℝ`. -/
theorem invertedVFun_le_abs (a x : ℝ) : invertedVFun a x ≤ |x| := by
  have h := invertedVFun_sub_abs_le a x
  have hnn : 0 ≤ |x - a| := abs_nonneg (x - a)
  linarith

/-- Strict exposing inequality: whenever `x ≠ a`, `invertedVFun a x < |x|`. -/
theorem invertedVFun_lt_abs_of_ne {a x : ℝ} (hx : x ≠ a) : invertedVFun a x < |x| := by
  have h := invertedVFun_sub_abs_le a x
  have hpos : 0 < |x - a| := abs_sub_pos.2 hx
  linarith

/-- Pointwise supremum in `EReal` of `invertedVFun a x` over all `a : ℝ` recovers `|x|`. -/
theorem iSup_invertedVFun_real (x : ℝ) :
    (⨆ a : ℝ, (invertedVFun a x : EReal)) = ((|x| : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun a ↦ EReal.coe_le_coe_iff.2 (invertedVFun_le_abs a x)) ?_
  refine le_iSup_of_le x ?_
  rw [invertedVFun_self]

/-- Restricting the index `a` to `0 ≤ a` gives supremum `-2` (rather than `|-1| = 1`) at
`x = -1`. -/
theorem iSup_invertedVFun_nonneg_neg_one :
    (⨆ (a : ℝ) (_ : 0 ≤ a), (invertedVFun a (-1) : EReal)) = (-2 : EReal) := by
  have hcast : ((-2 : ℝ) : EReal) = (-2 : EReal) := EReal.coe_neg 2
  rw [← hcast]
  refine le_antisymm (iSup₂_le fun a (ha : 0 ≤ a) ↦ ?_) ?_
  · rw [EReal.coe_le_coe_iff, invertedVFun_apply, abs_of_nonneg ha]
    have habs : |-1 - a| = a + 1 := by
      rw [show (-1 : ℝ) - a = -(a + 1) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [habs]
    linarith
  · refine le_iSup₂_of_le (0 : ℝ) le_rfl ?_
    rw [EReal.coe_le_coe_iff, invertedVFun_apply]
    norm_num

/-- Uniform upper bound `≤ 1` on the scaled Laplace($1/n$) exponential integral of
`invertedVFun a`, proved via `invertedVFun a x - |x| ≤ -|x - a|` and Lebesgue translation
invariance. -/
theorem lintegral_exp_invertedVFun_le_one (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) ∂(laplaceScaleMeasure n) ≤ 1 := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [lintegral_laplaceScaleMeasure_of_ne_zero hn (by fun_prop)]
  calc
    ∫⁻ x, laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x))
      ≤ ∫⁻ x, laplaceScaleDensity n (x + -a) := by
        refine lintegral_mono fun x ↦ ?_
        have hexp :
            Real.exp (-(n : ℝ) * |x| + (n : ℝ) * invertedVFun a x) ≤
              Real.exp (-(n : ℝ) * |x - a|) := by
          refine Real.exp_le_exp.2 ?_
          have hsub := invertedVFun_sub_abs_le a x
          have hmul : (n : ℝ) * (invertedVFun a x - |x|) ≤ (n : ℝ) * (-|x - a|) :=
            mul_le_mul_of_nonneg_left hsub hn_nn
          linarith
        rw [laplaceScaleDensity_def, laplaceScaleDensity_def, ← sub_eq_add_neg,
          ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by positivity))
    _ = ∫⁻ x, laplaceScaleDensity n x := lintegral_add_right_eq_self (laplaceScaleDensity n) (-a)
    _ = 1 := lintegral_laplaceScaleDensity hn

/-- Uniform positive lower bound `ENNReal.ofReal (Real.exp (-3)) ≤ ...` on the scaled Laplace($1/n$)
exponential integral of `invertedVFun a` for `n ≠ 0`, obtained by restricting to the $1/n$-ball
`[a - n⁻¹, a + n⁻¹]`. -/
theorem ofReal_exp_neg_three_le_lintegral_exp_invertedVFun (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ENNReal.ofReal (Real.exp (-3)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) ∂(laplaceScaleMeasure n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [lintegral_laplaceScaleMeasure_of_ne_zero hn (by fun_prop)]
  let I : Set ℝ := Icc (a - (n : ℝ)⁻¹) (a + (n : ℝ)⁻¹)
  calc
    ENNReal.ofReal (Real.exp (-3))
      = ENNReal.ofReal ((((n : ℝ) / 2) * Real.exp (-3)) * (2 * (n : ℝ)⁻¹)) := by
          congr 1
          field_simp [hn_ne]
    _ = ENNReal.ofReal (((n : ℝ) / 2) * Real.exp (-3)) * ENNReal.ofReal (2 * (n : ℝ)⁻¹) :=
          ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (((n : ℝ) / 2) * Real.exp (-3)) * volume I := by
          rw [Real.volume_Icc]
          congr 2
          ring
    _ = ∫⁻ _ in I, ENNReal.ofReal (((n : ℝ) / 2) * Real.exp (-3)) :=
          (setLIntegral_const I _).symm
    _ ≤ ∫⁻ x in I,
          laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        obtain ⟨hx_lo, hx_hi⟩ := mem_Icc.1 hx
        have habs : |x - a| ≤ (n : ℝ)⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
        have hlow := neg_three_mul_abs_sub_le_invertedVFun_sub_abs a x
        have hexp :
            Real.exp (-3) ≤ Real.exp (-(n : ℝ) * |x| + (n : ℝ) * invertedVFun a x) := by
          refine Real.exp_le_exp.2 ?_
          have h1 : (n : ℝ) * |x - a| ≤ 1 := by
            calc
              (n : ℝ) * |x - a| ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left habs hn_pos.le
              _ = 1 := mul_inv_cancel₀ hn_ne
          have h2 : (n : ℝ) * (-3 * |x - a|) ≤ (n : ℝ) * (invertedVFun a x - |x|) :=
            mul_le_mul_of_nonneg_left hlow hn_pos.le
          linarith
        rw [laplaceScaleDensity_def, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
          ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by positivity))
    _ ≤ ∫⁻ x, laplaceScaleDensity n x * ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) :=
          setLIntegral_le_lintegral _ _

/-- For every `a : ℝ`, the scaled logarithmic Laplace($1/n$) exponential integral of
`invertedVFun a` converges to `0` as $n \to \infty$. -/
theorem tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun (a : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x,
              ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) ∂(laplaceScaleMeasure n)))
      atTop (𝓝 0) := by
  let u : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ x, ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) ∂(laplaceScaleMeasure n)
  have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (u n).toReal) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlow_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (-3 : ℝ)) atTop (𝓝 0) := by
      simpa using hinv.mul_const (-3 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hge := ofReal_exp_neg_three_le_lintegral_exp_invertedVFun a hn
      have hle := lintegral_exp_invertedVFun_le_one a hn
      have hne_top : u n ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
      have htoReal : Real.exp (-3) ≤ (u n).toReal :=
        (ENNReal.toReal_ofReal (Real.exp_nonneg (-3))).symm.trans_le
          (ENNReal.toReal_mono hne_top hge)
      have hlog : -3 ≤ Real.log (u n).toReal :=
        (Real.log_exp (-3)).symm.trans_le (Real.log_le_log (Real.exp_pos (-3)) htoReal)
      exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 (Nat.cast_nonneg n))
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hge := ofReal_exp_neg_three_le_lintegral_exp_invertedVFun a hn
      have hle := lintegral_exp_invertedVFun_le_one a hn
      have hpos_ofReal : 0 < ENNReal.ofReal (Real.exp (-3)) :=
        ENNReal.ofReal_pos.2 (Real.exp_pos (-3))
      have hpos : 0 < (u n).toReal :=
        ENNReal.toReal_pos (hpos_ofReal.trans_le hge).ne' (hle.trans_lt ENNReal.one_lt_top).ne
      have htoReal : (u n).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg n))
        (Real.log_nonpos hpos.le htoReal)
  have hereal :
      Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * Real.log (u n).toReal : ℝ) : EReal)) atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.2 hreal
  refine hereal.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hge := ofReal_exp_neg_three_le_lintegral_exp_invertedVFun a hn
  have hle := lintegral_exp_invertedVFun_le_one a hn
  have hne_zero : u n ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (Real.exp_pos (-3))).trans_le hge).ne'
  have hne_top : u n ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.log_pos_real hne_zero hne_top, EReal.coe_mul]

/-- Scaled logarithmic `limsup` of the Laplace($1/n$) exponential integral of `invertedVFun a`
equals `0` for every `a : ℝ`. -/
theorem limsup_inv_nat_mul_log_lintegral_exp_invertedVFun (a : ℝ) :
    limsup
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x,
              ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) ∂(laplaceScaleMeasure n)))
      atTop = 0 :=
  (tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun a).limsup_eq

/-- Scaled logarithmic `liminf` of the Laplace($1/n$) exponential integral of `invertedVFun a`
equals `0` for every `a : ℝ`. -/
theorem liminf_inv_nat_mul_log_lintegral_exp_invertedVFun (a : ℝ) :
    liminf
      (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x,
              ENNReal.ofReal (Real.exp ((n : ℝ) * invertedVFun a x)) ∂(laplaceScaleMeasure n)))
      atTop = 0 :=
  (tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun a).liminf_eq

end Papers.arxiv_2207_05982

end
