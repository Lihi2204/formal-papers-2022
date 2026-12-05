module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Oona Rainio, Matti Vuorinen,
   "Landen transformations applied to approximation", arXiv:2212.09336,
   https://arxiv.org/abs/2212.09336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Papers.arxiv_2212_09336.LandenSequence
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Complete Elliptic Integrals, Landen Products, and the Arithmetic-Geometric Mean

This module formalizes Section 2.5 through Remark 2.9 of Rahim Kargar, Oona Rainio, and Matti
Vuorinen, *Landen transformations applied to approximation* (`arXiv:2212.09336`).

## Main declarations

* `Papers.arxiv_2212_09336.legendreK_eq_integral_inv_sqrt`: integral formula for $\mathcal{K}(r)$.
* `Papers.arxiv_2212_09336.legendreKOrderIso`, `Papers.arxiv_2212_09336.legendreKHomeomorph`:
  $\mathcal{K} : (0, 1) \simeq_t (\pi / 2, \infty)$.
* `Papers.arxiv_2212_09336.legendreK_two_mul_sqrt_div_one_add`,
  `Papers.arxiv_2212_09336.legendreK_one_sub_div_one_add`: Landen functional equations for
  $\mathcal{K}$ (Eq. `\eqref{two iden K}`).
* `Papers.arxiv_2212_09336.legendreK_tendsto_prod_one_add_neg`,
  `Papers.arxiv_2212_09336.legendreK_tendsto_prod_two_div_compl`: Landen products (Lemma 2.5).
* `Papers.arxiv_2212_09336.agm_real_scale`,
  `Papers.arxiv_2212_09336.legendreK_eq_pi_div_two_mul_agm`,
  `Papers.arxiv_2212_09336.agm_one_tendsto_prod`: AGM scaling, Gauss's identity, and Landen
  product for $AG(1, s)$ (Theorem 2.7).
* `Papers.arxiv_2212_09336.agmSequences_fst_lt_landenSeq`: $b_n < L(b^\alpha, n)$ (Lemma 2.8).
* `Papers.arxiv_2212_09336.logMean_tendsto_prod`, `Papers.arxiv_2212_09336.powerLogMean`,
  `Papers.arxiv_2212_09336.logMean_one_lt_agm_lt_powerLogMean`: logarithmic mean product and
  $\mathcal{L}(1, x) < AG(1, x) < \mathcal{L}_{3/2}(1, x)$ (Remark 2.9).

## Source correspondence

* `pafa-KRV20240520.tex`:
  * Section 2.5 (lines 328–344, Eq. `\eqref{two iden K}`): `legendreK_eq_integral_inv_sqrt`,
    `legendreKOrderIso`, `legendreKHomeomorph`, `legendreK_two_mul_sqrt_div_one_add`,
    `legendreK_one_sub_div_one_add`.
  * Lemma 2.5 (`\label{lem-K(r)=pi 2}`, lines 350–356): `legendreK_tendsto_prod_one_add_neg`,
    `legendreK_tendsto_prod_two_div_compl`.
  * Section 2.6 (`\label{AG mean sec}`, lines 360–374): `agm_real_scale`.
  * Theorem 2.7 (`\label{Thm-Gauss}`, lines 376–385): `legendreK_eq_pi_div_two_mul_agm`,
    `agm_one_tendsto_prod`.
  * Lemma 2.8 (lines 387–402): `agmSequences_fst_lt_landenSeq`.
  * Remark 2.9 (lines 404–416): `logMean_one_eq_sub_div_log`,
    `sqrt_lt_logMean_one_lt_arithMean`, `logMean_one_lt_agm`.

## Formalization Notes

* In Lemma 2.5 (`\label{lem-K(r)=pi 2}`, line 353) and the display after Theorem 2.7
  (`\label{Thm-Gauss}`, line 384) of `arXiv:2212.09336`, the complementary index is printed as
  $L(r', -n)$ and $L(s, -n)$. By Proposition 2.3(2), the valid identities use $+n$; with $-n$,
  $\prod_{n=0}^{N-1} (1 + L(s, -n)) / 2 \to 0 \ne AG(1, s)$
  (`tendsto_prod_half_one_add_landenSeq_neg_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09336

open _root_.Real Filter Set
open scoped Topology NNReal

/-! ### Algebraic integral representation and homeomorphism property of `legendreK` -/

/-- Algebraic integral representation of the complete elliptic integral of the first kind
(Section 2.5, line 330):
$$\mathcal{K}(r) = \int_0^1 \frac{dx}{\sqrt{(1 - x^2)(1 - r^2 x^2)}}, \quad r \in (0, 1).$$ -/
theorem legendreK_eq_integral_inv_sqrt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, (√((1 - x ^ 2) * (1 - r ^ 2 * x ^ 2)))⁻¹ =
      TauCeti.Real.legendreK r := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := π / 2)
    (f := sin) (f' := cos)
    (g := fun x ↦ (√((1 - x ^ 2) * (1 - r ^ 2 * x ^ 2)))⁻¹)
    continuous_sin.continuousOn
    (fun θ _ ↦ hasDerivAt_sin θ)
    (fun θ hθ ↦ by
      rw [min_eq_left pi_div_two_pos.le, max_eq_right pi_div_two_pos.le] at hθ
      exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩).le)
  rw [sin_zero, sin_pi_div_two] at hsub
  rw [← hsub, TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ π / 2 :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hae] with θ hne hθ
  rw [uIoc_of_le pi_div_two_pos.le] at hθ
  have hθ_lt : θ < π / 2 := lt_of_le_of_ne hθ.2 hne
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ_lt⟩
  have hΔ : 0 < 1 - r ^ 2 * sin θ ^ 2 := by
    nlinarith [sin_sq_le_one θ, sq_nonneg (sin θ), hr.1, hr.2]
  have hsq_sin : 1 - sin θ ^ 2 = cos θ ^ 2 := (cos_sq' θ).symm
  simp only [Function.comp_apply]
  rw [hsq_sin, sqrt_mul (sq_nonneg (cos θ)), sqrt_sq hcos.le, mul_inv, mul_comm (cos θ)⁻¹,
    inv_mul_cancel_right₀ hcos.ne', TauCeti.Real.legendreF_integrand_eq_inv_sqrt]

/-- For `r ∈ (0, 1)`, `TauCeti.Real.legendreK r > π / 2`. -/
theorem legendreK_mem_Ioi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK r ∈ Ioi (π / 2) := by
  rw [mem_Ioi, ← TauCeti.Real.legendreK_zero]
  exact TauCeti.Real.strictMonoOn_legendreK ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- The complete elliptic integral `legendreK` as an order isomorphism `(0, 1) ≃o (π / 2, ∞)`. -/
noncomputable def legendreKOrderIso : Ioo (0 : ℝ) 1 ≃o Ioi (π / 2) :=
  StrictMono.orderIsoOfSurjective
    (fun r ↦ ⟨TauCeti.Real.legendreK r.1, legendreK_mem_Ioi r.2⟩)
    (fun x y hxy ↦ Subtype.mk_lt_mk.mpr
      (TauCeti.Real.strictMonoOn_legendreK ⟨x.2.1.le, x.2.2⟩ ⟨y.2.1.le, y.2.2⟩ hxy))
    (by
      rintro ⟨y, hy⟩
      rw [mem_Ioi] at hy
      obtain ⟨b, hbK, hb_mem⟩ :=
        ((tendsto_atTop.mp TauCeti.Real.tendsto_legendreK_nhdsLT_one (y + 1)).and
          (Ioo_mem_nhdsLT zero_lt_one)).exists
      have hsub : Icc (0 : ℝ) b ⊆ {k : ℝ | k ^ 2 < 1} := by
        intro k hk
        rw [mem_ofPred_eq]
        nlinarith [hk.1, hk.2, hb_mem.1, hb_mem.2]
      have hcont : ContinuousOn TauCeti.Real.legendreK (Icc 0 b) :=
        TauCeti.Real.continuousOn_legendreK.mono hsub
      have hy_mem : y ∈ Icc (TauCeti.Real.legendreK 0) (TauCeti.Real.legendreK b) := by
        rw [TauCeti.Real.legendreK_zero]
        exact ⟨hy.le, by linarith⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont hy_mem
      have hr0 : 0 < r := by
        refine lt_of_le_of_ne hr_mem.1 ?_
        rintro rfl
        rw [TauCeti.Real.legendreK_zero] at hr_eq
        linarith
      exact ⟨⟨r, hr0, hr_mem.2.trans_lt hb_mem.2⟩, Subtype.ext hr_eq⟩)

/-- The complete elliptic integral `legendreK` defines a strictly increasing homeomorphism
`(0, 1) ≃ₜ (π / 2, ∞)` (Section 2.5, line 333). -/
noncomputable def legendreKHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioi (π / 2) :=
  legendreKOrderIso.toHomeomorph

@[simp]
theorem legendreKHomeomorph_apply (r : Ioo (0 : ℝ) 1) :
    ((legendreKHomeomorph r : Ioi (π / 2)) : ℝ) = TauCeti.Real.legendreK r.1 := rfl

theorem strictMono_legendreKHomeomorph : StrictMono legendreKHomeomorph :=
  legendreKOrderIso.strictMono

/-! ### Landen's identities and infinite product expansions (Lemma 2.5) -/

private lemma sqrt_one_sub_sq_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact ⟨sqrt_pos.2 h1r2,
    (sqrt_lt_sqrt h1r2.le (by nlinarith [hr.1] : 1 - r ^ 2 < 1)).trans_eq sqrt_one⟩

private lemma sqrt_one_sub_sq_compl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    √(1 - (√(1 - r ^ 2)) ^ 2) = r := by
  rw [sq_sqrt (by nlinarith [hr.1, hr.2] : 0 ≤ 1 - r ^ 2), sub_sub_cancel, sqrt_sq hr.1.le]

/-- First Landen identity for $\mathcal{K}$ (`\eqref{two iden K}`, line 340):
$$\mathcal{K}(2\sqrt{r} / (1 + r)) = (1 + r)\,\mathcal{K}(r), \quad r \in (0, 1).$$ -/
theorem legendreK_two_mul_sqrt_div_one_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK (2 * √r / (1 + r)) = (1 + r) * TauCeti.Real.legendreK r :=
  TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hr.1.le hr.2

/-- Second Landen identity for $\mathcal{K}$ (`\eqref{two iden K}`, line 341):
$$\mathcal{K}\!\left(\frac{1 - r}{1 + r}\right) = \frac{1}{2}(1 + r)\,\mathcal{K}(r'),
\quad r \in (0, 1),\ r' = \sqrt{1 - r^2}.$$ -/
theorem legendreK_one_sub_div_one_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK ((1 - r) / (1 + r)) =
      (1 / 2) * (1 + r) * TauCeti.Real.legendreK √(1 - r ^ 2) := by
  have hr' := sqrt_one_sub_sq_mem_Ioo hr
  have hdesc := TauCeti.Real.legendreK_eq_one_add_mul_legendreK
    (by nlinarith [hr'.1, hr'.2] : (√(1 - r ^ 2)) ^ 2 < 1)
  rw [sqrt_one_sub_sq_compl hr] at hdesc
  have h1r : 1 + r ≠ 0 := by linarith [hr.1]
  rw [show 1 + (1 - r) / (1 + r) = 2 / (1 + r) by field_simp [h1r]; ring] at hdesc
  field_simp [h1r] at hdesc ⊢; linarith

/-- One-step Landen recurrence for $\mathcal{K}$:
$\mathcal{K}(L(r, p)) = (1 + L(r, p - 1))\,\mathcal{K}(L(r, p - 1))$ for $r \in (0, 1)$ and
$p \in \mathbb{Z}$. -/
theorem legendreK_landenSeq_eq_one_add_mul {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    TauCeti.Real.legendreK (landenSeq r p) =
      (1 + landenSeq r (p - 1)) * TauCeti.Real.legendreK (landenSeq r (p - 1)) := by
  rw [show landenSeq r p = 2 * √(landenSeq r (p - 1)) / (1 + landenSeq r (p - 1)) by
    rw [landenSeq_sub_one hr p]; exact (landenStepUp_landenStepDown (landenSeq_mem_Ioo hr p)).symm]
  exact legendreK_two_mul_sqrt_div_one_add (landenSeq_mem_Ioo hr (p - 1))

/-- Finite Landen product factorization of $\mathcal{K}(r)$ after $N$ descending steps. -/
theorem legendreK_eq_prod_mul_legendreK_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (N : ℕ) :
    TauCeti.Real.legendreK r =
      (∏ n ∈ Finset.range N, (1 + landenSeq r (-((n + 1 : ℕ) : ℤ)))) *
        TauCeti.Real.legendreK (landenSeq r (-N : ℤ)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc,
      show -((k + 1 : ℕ) : ℤ) = (-k : ℤ) - 1 by omega,
      ← legendreK_landenSeq_eq_one_add_mul hr (-k : ℤ), ← ih]

/-- Descending Landen iterates converge to `0` as $N \to \infty$. -/
theorem tendsto_landenSeq_neg_zero {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ landenSeq r (-N : ℤ)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hpow : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (pow_right_mono₀ one_le_two)
      fun b ↦ ⟨b, Nat.lt_two_pow_self.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp hpow)
    (Eventually.of_forall fun k ↦ (landenSeq_mem_Ioo hr (-((k + 1 : ℕ) : ℤ))).1.le)
    (Eventually.of_forall fun k ↦ ?_)
  rw [show -(((k + 1 : ℕ) : ℤ)) = -(k + 1 : ℤ) by omega]
  exact (landenSeq_neg_succ_lt_rpow hr k).1.le

/-- Along descending Landen iterates, $\mathcal{K}(L(r, -N)) \to \pi / 2$ as $N \to \infty$
(line 349). -/
theorem tendsto_legendreK_landenSeq_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ TauCeti.Real.legendreK (landenSeq r (-N : ℤ))) atTop (𝓝 (π / 2)) := by
  have hcont : ContinuousAt TauCeti.Real.legendreK 0 :=
    TauCeti.Real.continuousOn_legendreK.continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
        fun x hx ↦ by rw [mem_ofPred_eq]; nlinarith [hx.1, hx.2])
  rw [← TauCeti.Real.legendreK_zero]
  exact hcont.tendsto.comp (tendsto_landenSeq_neg_zero hr)

/-- Lemma 2.5 (`\label{lem-K(r)=pi 2}`, second infinite product): for $r \in (0, 1)$,
$$\mathcal{K}(r) = \frac{\pi}{2} \prod_{n=1}^{\infty} (1 + L(r, -n)).$$ -/
theorem legendreK_tendsto_prod_one_add_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        (π / 2) * ∏ n ∈ Finset.range N, (1 + landenSeq r (-((n + 1 : ℕ) : ℤ))))
      atTop (𝓝 (TauCeti.Real.legendreK r)) := by
  have hpi2 : (π / 2 : ℝ) ≠ 0 := pi_div_two_pos.ne'
  have hquot : Tendsto (fun N : ℕ ↦
      (π / 2) * (TauCeti.Real.legendreK r / TauCeti.Real.legendreK (landenSeq r (-N : ℤ))))
      atTop (𝓝 ((π / 2) * (TauCeti.Real.legendreK r / (π / 2)))) :=
    (tendsto_const_nhds.div (tendsto_legendreK_landenSeq_neg hr) hpi2).const_mul (π / 2)
  rw [mul_div_cancel₀ _ hpi2] at hquot
  refine hquot.congr fun N ↦ ?_
  have hmem := landenSeq_mem_Ioo hr (-N : ℤ)
  have hKpos : TauCeti.Real.legendreK (landenSeq r (-N : ℤ)) ≠ 0 :=
    (TauCeti.Real.legendreK_pos (by nlinarith [hmem.1, hmem.2])).ne'
  rw [legendreK_eq_prod_mul_legendreK_neg hr N, mul_div_cancel_right₀ _ hKpos]

/-- Algebraic factor identity linking the ascending complementary Landen sequence to the
descending Landen sequence: $2 / (1 + L(r', n)) = 1 + L(r, -(n + 1))$. -/
theorem two_div_one_add_landenSeq_compl_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    2 / (1 + landenSeq √(1 - r ^ 2) (n : ℤ)) = 1 + landenSeq r (-((n + 1 : ℕ) : ℤ)) := by
  have h2 := landenSeq_sub_one_eq (sqrt_one_sub_sq_mem_Ioo hr) (n + 1)
  rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega, sqrt_one_sub_sq_compl hr] at h2
  set y := landenSeq r (-((n + 1 : ℕ) : ℤ))
  have hy := landenSeq_mem_Ioo hr (-((n + 1 : ℕ) : ℤ))
  have h1y : 1 + y ≠ 0 := by linarith [hy.1]
  have hden : 1 + (1 - y) / (1 + y) ≠ 0 := by
    rw [show 1 + (1 - y) / (1 + y) = 2 / (1 + y) by field_simp [h1y]; ring]; positivity
  rw [h2]; field_simp [h1y, hden]; ring

/-- Lemma 2.5 (`\label{lem-K(r)=pi 2}`, first infinite product, with repaired positive index):
for $r \in (0, 1)$ and $r' = \sqrt{1 - r^2}$,
$$\mathcal{K}(r) = \frac{\pi}{2} \prod_{n=0}^{\infty} \frac{2}{1 + L(r', n)}.$$ -/
theorem legendreK_tendsto_prod_two_div_compl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        (π / 2) * ∏ n ∈ Finset.range N, (2 / (1 + landenSeq √(1 - r ^ 2) (n : ℤ))))
      atTop (𝓝 (TauCeti.Real.legendreK r)) := by
  simpa only [two_div_one_add_landenSeq_compl_eq hr] using legendreK_tendsto_prod_one_add_neg hr

/-! ### Arithmetic-geometric mean and Gauss's theorem (Section 2.6 & Theorem 2.7) -/

/-- Positive homogeneity of the arithmetic-geometric mean (Section 2.6, line 372):
$$AG(a, b) = a \, AG(1, b / a), \quad a > 0,\ b \ge 0.$$ -/
theorem agm_real_scale {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (NNReal.agm ⟨a, ha.le⟩ ⟨b, hb⟩ : ℝ) =
      a * (NNReal.agm 1 ⟨b / a, div_nonneg hb ha.le⟩ : ℝ) := by
  let a' : ℝ≥0 := ⟨a, ha.le⟩; let u : ℝ≥0 := ⟨b / a, div_nonneg hb ha.le⟩
  have hdist := NNReal.agm_mul_distrib (k := a') (x := 1) (y := u)
  rw [mul_one, show a' * u = ⟨b, hb⟩ by ext; exact mul_div_cancel₀ b ha.ne'] at hdist
  exact congrArg NNReal.toReal hdist

/-- Theorem 2.7 (`\label{Thm-Gauss}`, Gauss): for $r \in (0, 1)$ and $r' = \sqrt{1 - r^2}$,
$$\mathcal{K}(r) = \frac{\pi}{2 \, AG(1, r')}.$$ -/
theorem legendreK_eq_pi_div_two_mul_agm {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK r =
      π / (2 * (NNReal.agm 1 ⟨√(1 - r ^ 2), sqrt_nonneg _⟩ : ℝ)) := by
  have h := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)
  rwa [Real.toNNReal_of_nonneg (sqrt_nonneg _)] at h

/-- Infinite product representation for $AG(1, s)$ (line 384, with repaired positive index):
for $s \in (0, 1)$,
$$AG(1, s) = \prod_{n=0}^{\infty} \frac{1 + L(s, n)}{2}.$$ -/
theorem agm_one_tendsto_prod {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, ((1 + landenSeq s (n : ℤ)) / 2))
      atTop (𝓝 (NNReal.agm 1 ⟨s, hs.1.le⟩ : ℝ)) := by
  set r := √(1 - s ^ 2)
  have hr : r ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hs
  have hr' : √(1 - r ^ 2) = s := sqrt_one_sub_sq_compl hs
  have hgauss := legendreK_eq_pi_div_two_mul_agm hr
  rw [show (⟨√(1 - r ^ 2), sqrt_nonneg _⟩ : ℝ≥0) = ⟨s, hs.1.le⟩ from Subtype.ext hr'] at hgauss
  have hpi2 : (π / 2 : ℝ) ≠ 0 := pi_div_two_pos.ne'
  have hprod_K : Tendsto (fun N : ℕ ↦
      (π / 2) * ∏ n ∈ Finset.range N, (2 / (1 + landenSeq s (n : ℤ))))
      atTop (𝓝 (TauCeti.Real.legendreK r)) := by
    simpa only [hr'] using legendreK_tendsto_prod_two_div_compl hr
  have hlim := (tendsto_const_nhds (x := π / 2)).div hprod_K
    (TauCeti.Real.legendreK_pos (by nlinarith [hr.1, hr.2])).ne'
  rw [show (π / 2) / TauCeti.Real.legendreK r = (NNReal.agm 1 ⟨s, hs.1.le⟩ : ℝ) by
    have hagm_ne : ((NNReal.agm 1 ⟨s, hs.1.le⟩ : ℝ≥0) : ℝ) ≠ 0 :=
      NNReal.coe_ne_zero.mpr
        (NNReal.agm_pos zero_lt_one (show (0 : ℝ≥0) < ⟨s, hs.1.le⟩ from hs.1)).ne'
    rw [hgauss]; field_simp [hpi2, hagm_ne]] at hlim
  refine hlim.congr fun N ↦ ?_
  have hinv : (∏ n ∈ Finset.range N, (2 / (1 + landenSeq s (n : ℤ))))⁻¹ =
      ∏ n ∈ Finset.range N, ((1 + landenSeq s (n : ℤ)) / 2) := by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun n _ ↦ inv_div _ _
  simp only [Pi.div_apply, div_mul_eq_div_div, div_self hpi2, one_div, hinv]

/-- Counterexample witness for the AGM product display after Theorem 2.7 (line 384): with the
printed index `-n`, $\prod_{n=0}^{N-1} (1 + L(s, -n)) / 2 \to 0$ for all $s \in (0, 1)$, whereas
$AG(1, s) > 0$. -/
theorem tendsto_prod_half_one_add_landenSeq_neg_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, ((1 + landenSeq s (-n : ℤ)) / 2))
      atTop (𝓝 0) := by
  have hq0 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have hq1 : (1 + s) / 2 < 1 := by linarith [hs.2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    (Eventually.of_forall fun N ↦ Finset.prod_nonneg fun n _ ↦ by
      have hn := landenSeq_mem_Ioo hs (-n : ℤ)
      linarith [hn.1])
    (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hk := landenSeq_mem_Ioo hs (-k : ℤ)
    have hle : landenSeq s (-k : ℤ) ≤ s := by
      cases k with
      | zero => simp
      | succ m =>
        have hidx : -((m + 1 : ℕ) : ℤ) = -(m + 1 : ℤ) := by omega
        rw [hidx]
        have h := landenSeq_neg_succ_lt_rpow hs m
        exact h.1.le.trans h.2
    exact mul_le_mul ih (by linarith) (by linarith [hk.1]) (pow_nonneg hq0 k)

/-! ### Comparison of AGM iterates with Landen sequences and logarithmic mean -/

private lemma coe_nnreal_sqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = √(x : ℝ) := by
  rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]

private lemma strictMonoOn_landenStepUp_Ioc : StrictMonoOn landenStepUp (Ioc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases hy.2.eq_or_lt with rfl | hy1
  · have hup1 : landenStepUp 1 = 1 := by
      rw [landenStepUp_def, sqrt_one]
      norm_num
    rw [hup1]
    exact (landenStepUp_mem_Ioo ⟨hx.1, hxy⟩).2
  · exact strictMonoOn_landenStepUp ⟨hx.1, hxy.trans hy1⟩ ⟨hy.1, hy1⟩ hxy

/-- Lemma 2.8 (lines 387–402): for $b \in (0, 1)$, $\alpha \in [0, 1]$, and $n \ge 1$, the
$n$-th geometric-mean iterate $b_n$ starting from $(a_0, b_0) = (1, b)$ satisfies
$b_n < L(b^\alpha, n)$. -/
theorem agmSequences_fst_lt_landenSeq {b : ℝ≥0} (hb0 : 0 < (b : ℝ)) (hb1 : (b : ℝ) < 1)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ((NNReal.agmSequences 1 b (n - 1)).1 : ℝ) < landenSeq ((b : ℝ) ^ α) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.succ_sub_one]
  have hb_ne : (1 : ℝ≥0) ≠ b := by
    intro heq
    have := congrArg NNReal.toReal heq
    norm_num at this
    linarith
  have hba_pos : 0 < (b : ℝ) ^ α := rpow_pos_of_pos hb0 α
  have hba_le_one : (b : ℝ) ^ α ≤ 1 := rpow_le_one hb0.le hb1.le hα.1
  have hb_le_ba : (b : ℝ) ≤ (b : ℝ) ^ α := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hb0 hb1.le hα.2
  have hL_Ioc : ∀ m : ℕ, landenSeq ((b : ℝ) ^ α) m ∈ Ioc (0 : ℝ) 1 := by
    intro m
    rcases hba_le_one.eq_or_lt with h1 | hlt1
    · rw [h1]
      have hL1 : ∀ j : ℕ, landenSeq 1 j = 1 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [landenSeq_natCast_succ, ih, landenStepUp_def, sqrt_one]
          norm_num
      rw [hL1 m]
      exact ⟨zero_lt_one, le_rfl⟩
    · have hm := landenSeq_mem_Ioo ⟨hba_pos, hlt1⟩ m
      exact ⟨hm.1, hm.2.le⟩
  induction k with
  | zero =>
    have hfst : ((NNReal.agmSequences 1 b 0).1 : ℝ) = √(b : ℝ) := by
      rw [NNReal.agmSequences_zero, coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_one, one_mul]
    rw [hfst, Nat.cast_one, landenSeq_one]
    have hsqrt_le : √(b : ℝ) ≤ √((b : ℝ) ^ α) := sqrt_le_sqrt hb_le_ba
    have hsqrt_lt_one : √(b : ℝ) < 1 := by
      calc √(b : ℝ) < √1 := sqrt_lt_sqrt hb0.le hb1
        _ = 1 := sqrt_one
    rcases hba_le_one.eq_or_lt with h1 | hlt1
    · rw [h1, sqrt_one]
      linarith
    · have hmid : √((b : ℝ) ^ α) < 2 * √((b : ℝ) ^ α) / (1 + (b : ℝ) ^ α) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith [sqrt_pos.2 hba_pos]
      exact hsqrt_le.trans_lt hmid
  | succ m ih =>
    have hfst_succ : ((NNReal.agmSequences 1 b (m + 1)).1 : ℝ) =
        √(((NNReal.agmSequences 1 b m).1 : ℝ) * ((NNReal.agmSequences 1 b m).2 : ℝ)) := by
      rw [NNReal.agmSequences_succ', coe_nnreal_sqrt, NNReal.coe_mul]
    rw [hfst_succ, landenSeq_natCast_succ]
    set bm := ((NNReal.agmSequences 1 b m).1 : ℝ)
    set am := ((NNReal.agmSequences 1 b m).2 : ℝ)
    have hbm_pos : 0 < bm := by
      have h0 : (0 : ℝ≥0) < (NNReal.agmSequences 1 b 0).1 := by
        simp only [NNReal.agmSequences_zero, one_mul]
        exact NNReal.sqrt_pos.mpr hb0
      exact lt_of_lt_of_le h0 (NNReal.agmSequences_fst_monotone (Nat.zero_le m))
    have hbm_lt_am : bm < am := NNReal.agmSequences_fst_lt_snd_of_ne hb_ne m m
    have ham_lt_one : am < 1 := by
      have hle : (NNReal.agmSequences 1 b m).2 ≤ (NNReal.agmSequences 1 b 0).2 :=
        NNReal.agmSequences_snd_antitone (Nat.zero_le m)
      have h0 : ((NNReal.agmSequences 1 b 0).2 : ℝ) = (1 + (b : ℝ)) / 2 := by
        simp [NNReal.agmSequences_zero]
      have hle' : am ≤ (1 + (b : ℝ)) / 2 := (NNReal.coe_le_coe.mpr hle).trans_eq h0
      linarith
    have hbm_lt_one : bm < 1 := hbm_lt_am.trans ham_lt_one
    have h1 : √(bm * am) < √bm := by
      refine sqrt_lt_sqrt (mul_nonneg hbm_pos.le (hbm_pos.trans hbm_lt_am).le) ?_
      nlinarith
    have h2 : √bm < landenStepUp bm := by
      rw [landenStepUp_def, lt_div_iff₀ (by linarith)]
      nlinarith [sqrt_pos.2 hbm_pos]
    have h3 : landenStepUp bm < landenStepUp (landenSeq ((b : ℝ) ^ α) ((m + 1 : ℕ) : ℤ)) :=
      strictMonoOn_landenStepUp_Ioc ⟨hbm_pos, hbm_lt_one.le⟩ (hL_Ioc (m + 1)) ih
    exact h1.trans (h2.trans h3)

/-- Remark 2.9(2) (line 409): on `(0, 1)`, the logarithmic mean `Real.logMean 1 x` equals
$(1 - x) / \log(1 / x)$. -/
theorem logMean_one_eq_sub_div_log {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.logMean 1 x = (1 - x) / Real.log (1 / x) := by
  rw [Real.logMean_of_ne hx.2.ne.symm, Real.log_div one_ne_zero hx.1.ne']

/-- Positivity of `Real.logMean 1 x` for `x ∈ (0, 1)`. -/
theorem logMean_one_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Real.logMean 1 x :=
  Real.logMean_pos zero_lt_one hx.1

/-- Sharp geometric–logarithmic–arithmetic mean chain on `(1, x)` for `x ∈ (0, 1)`
(Remark 2.9(2)): $\sqrt{x} < \mathcal{L}(1, x) < (1 + x) / 2$. -/
theorem sqrt_lt_logMean_one_lt_arithMean {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    √x < Real.logMean 1 x ∧ Real.logMean 1 x < (1 + x) / 2 := by
  refine ⟨?_, Real.logMean_lt_arithMean zero_lt_one hx.1 hx.2.ne.symm⟩
  simpa only [one_mul] using Real.sqrt_mul_lt_logMean zero_lt_one hx.1 hx.2.ne.symm

private lemma logMean_one_sq_lt_logMean_gm_am {s : ℝ} (hs : 1 < s) :
    Real.logMean 1 (s ^ 2) < Real.logMean s ((1 + s ^ 2) / 2) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1_ne : (1 : ℝ) ≠ s ^ 2 := by nlinarith
  have hgm_lt_am : s < (1 + s ^ 2) / 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]
  rw [Real.logMean_of_ne hs1_ne, Real.logMean_of_ne hgm_lt_am.ne, Real.log_one, zero_sub,
    Real.log_pow, Nat.cast_ofNat]
  have h1 : (1 - s ^ 2) / -(2 * Real.log s) = (s ^ 2 - 1) / (2 * Real.log s) := by ring
  have h2 : (s - (1 + s ^ 2) / 2) / (Real.log s - Real.log ((1 + s ^ 2) / 2)) =
      ((1 + s ^ 2) / 2 - s) / (Real.log ((1 + s ^ 2) / 2) - Real.log s) := by
    rw [← neg_div_neg_eq (s - (1 + s ^ 2) / 2), neg_sub, neg_sub]
  rw [h1, h2]
  have hlog_sub : Real.log ((1 + s ^ 2) / 2) - Real.log s =
      Real.log ((1 + s ^ 2) / (2 * s)) := by
    rw [← Real.log_div (by positivity) hs0.ne', div_div]
  rw [hlog_sub]
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs
  have harg_gt_one : 1 < (1 + s ^ 2) / (2 * s) := by
    rw [one_lt_div (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]
  have hlog2_pos : 0 < Real.log ((1 + s ^ 2) / (2 * s)) := Real.log_pos harg_gt_one
  rw [div_lt_div_iff₀ (by positivity) hlog2_pos]
  let f : ℝ → ℝ := fun t ↦ (t - 1) * Real.log t - (t + 1) * Real.log ((1 + t ^ 2) / (2 * t))
  let f' : ℝ → ℝ := fun t ↦ Real.log (2 * t ^ 2 / (1 + t ^ 2)) + 2 * (1 - t) / (1 + t ^ 2)
  have hf'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f'
      (2 * (t - 1) ^ 2 * (t + 1) / (t * (1 + t ^ 2) ^ 2)) t := by
    intro t ht
    rw [mem_Ioi] at ht
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2 / (1 + u ^ 2))
        (4 * t / (1 + t ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
      have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_add 1 using 1; ring
      convert hnum.div hden h1t2.ne' using 1; field_simp [h1t2.ne']; ring
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log (2 * u ^ 2 / (1 + u ^ 2)))
        (2 / (t * (1 + t ^ 2))) t := by
      convert hd1.log (by positivity) using 1; field_simp [ht.ne', h1t2.ne']; ring
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u) / (1 + u ^ 2))
        (2 * (t ^ 2 - 2 * t - 1) / (1 + t ^ 2) ^ 2) t := by
      convert (((hasDerivAt_id' t).const_sub 1).const_mul 2).div
        ((hasDerivAt_pow 2 t).const_add 1) h1t2.ne' using 1
      field_simp [h1t2.ne']; ring
    convert hdlog.add hd2 using 1; field_simp [ht.ne', h1t2.ne']; ring
  have hf'_mono : StrictMonoOn f' (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun t ht ↦
      (hf'_deriv t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht; rw [(hf'_deriv t (zero_lt_one.trans ht)).deriv]
    exact div_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr ht))) (by linarith))
      (mul_pos (zero_lt_one.trans ht) (by positivity))
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht; rw [mem_Ioi] at ht
    have h1t2 : 0 < 1 + t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u - 1) * Real.log u) (Real.log t + (t - 1) / t) t := by
      convert ((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_log ht.ne') using 1
      field_simp [ht.ne']
    have hq : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) / (2 * u)) ((t ^ 2 - 1) / (2 * t ^ 2)) t := by
      convert ((hasDerivAt_pow 2 t).const_add 1).div
        ((hasDerivAt_id' t).const_mul 2) (mul_ne_zero two_ne_zero ht.ne') using 1
      field_simp [ht.ne']; ring
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u ^ 2) / (2 * u)))
        ((t ^ 2 - 1) / (t * (1 + t ^ 2))) t := by
      convert hq.log (by positivity) using 1; field_simp [ht.ne', h1t2.ne']
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u + 1) * Real.log ((1 + u ^ 2) / (2 * u)))
        (Real.log ((1 + t ^ 2) / (2 * t)) + (t + 1) * ((t ^ 2 - 1) / (t * (1 + t ^ 2)))) t := by
      convert ((hasDerivAt_id' t).add_const 1).mul hdlog using 1; ring
    convert hd1.sub hd2 using 1
    have hlog_eq : Real.log t - Real.log ((1 + t ^ 2) / (2 * t)) =
        Real.log (2 * t ^ 2 / (1 + t ^ 2)) := by
      rw [← Real.log_div ht.ne' (by positivity)]; congr 1; field_simp [ht.ne', h1t2.ne']
    have halg : (t - 1) / t - (t + 1) * ((t ^ 2 - 1) / (t * (1 + t ^ 2))) =
        2 * (1 - t) / (1 + t ^ 2) := by field_simp [ht.ne', h1t2.ne']; ring
    dsimp only [f']; linarith
  have hf_mono : StrictMonoOn f (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun t ht ↦
      (hf_deriv t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht; rw [(hf_deriv t (zero_lt_one.trans ht)).deriv]
    have hf'1 : f' 1 = 0 := by norm_num [f']
    rw [← hf'1]; exact hf'_mono self_mem_Ici ht.le ht
  have hf1 : f 1 = 0 := by simp [f]
  have hfs : 0 < f s := by rw [← hf1]; exact hf_mono self_mem_Ici hs.le hs
  dsimp only [f] at hfs
  have hnum_eq : ((1 + s ^ 2) / 2 - s) * (2 * Real.log s) = (s - 1) * ((s - 1) * Real.log s) := by
    ring
  have hden_eq : (s ^ 2 - 1) * Real.log ((1 + s ^ 2) / (2 * s)) =
      (s - 1) * ((s + 1) * Real.log ((1 + s ^ 2) / (2 * s))) := by ring
  rw [hnum_eq, hden_eq]; nlinarith [sub_pos.mpr hs]

private lemma logMean_lt_logMean_gm_am {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.logMean a b < Real.logMean √(a * b) ((a + b) / 2) := by
  wlog hlt : a < b generalizing a b
  · rw [Real.logMean_comm a b, mul_comm a b, add_comm a b]
    exact this hb ha hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  set s := √(b / a)
  have hs : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div ha).mpr hlt)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hb_eq : b = a * s ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hb.le ha.le), mul_div_cancel₀ _ ha.ne']
  have hgm_eq : √(a * b) = a * s := by
    rw [hb_eq, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
      Real.sqrt_sq hs0.le]
  have ham_eq : (a + b) / 2 = a * ((1 + s ^ 2) / 2) := by rw [hb_eq]; ring
  have hL_lhs : Real.logMean a (a * s ^ 2) = a * Real.logMean 1 (s ^ 2) := by
    simpa only [mul_one] using Real.logMean_mul_left ha zero_lt_one (sq_pos_of_pos hs0)
  rw [hb_eq, hL_lhs, ← hb_eq, hgm_eq, ham_eq, Real.logMean_mul_left ha hs0 (by positivity)]
  exact mul_lt_mul_of_pos_left (logMean_one_sq_lt_logMean_gm_am hs) ha

private lemma logMean_le_agm_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logMean a b ≤ (NNReal.agm ⟨a, ha.le⟩ ⟨b, hb.le⟩ : ℝ) := by
  let a' : ℝ≥0 := ⟨a, ha.le⟩; let b' : ℝ≥0 := ⟨b, hb.le⟩
  let x : ℕ → ℝ := fun k ↦ ((NNReal.agmSequences a' b' k).1 : ℝ)
  let y : ℕ → ℝ := fun k ↦ ((NNReal.agmSequences a' b' k).2 : ℝ)
  have hx_pos : ∀ k : ℕ, 0 < x k := fun k ↦ lt_of_lt_of_le
    (by simp only [NNReal.agmSequences_zero]; exact NNReal.sqrt_pos.mpr (mul_pos ha hb))
    (NNReal.agmSequences_fst_monotone (Nat.zero_le k))
  have hstep : ∀ n : ℕ, Real.logMean a b ≤ y n := by
    intro n
    have hmono : Real.logMean a b ≤ Real.logMean (x n) (y n) := by
      induction n with
      | zero =>
        simp only [x, y, NNReal.agmSequences_zero, coe_nnreal_sqrt]
        change Real.logMean a b ≤ Real.logMean √(a * b) ((a + b) / 2)
        rcases eq_or_ne a b with rfl | hne
        · rw [Real.logMean_self, ← sq, Real.sqrt_sq ha.le, show (a + a) / 2 = a by ring,
            Real.logMean_self]
        · exact (logMean_lt_logMean_gm_am ha hb hne).le
      | succ k ih =>
        refine ih.trans ?_
        have hxk : 0 < x k := hx_pos k
        have hyk : 0 < y k := lt_of_lt_of_le hxk (NNReal.agmSequences_fst_le_snd k k)
        simp only [x, y, NNReal.agmSequences_succ', coe_nnreal_sqrt]
        change Real.logMean (x k) (y k) ≤ Real.logMean √(x k * y k) ((x k + y k) / 2)
        rcases eq_or_ne (x k) (y k) with heq | hne
        · rw [heq, Real.logMean_self, ← sq, Real.sqrt_sq hyk.le, show (y k + y k) / 2 = y k by ring,
            Real.logMean_self]
        · exact (logMean_lt_logMean_gm_am hxk hyk hne).le
    refine hmono.trans ?_
    have hle : x n ≤ y n := NNReal.agmSequences_fst_le_snd n n
    exact (Real.logMean_le_max (hx_pos n) ((hx_pos n).trans_le hle)).trans_eq (max_eq_right hle)
  exact ge_of_tendsto'
    ((NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm) hstep

private lemma agm_eq_gm_am_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (NNReal.agm ⟨a, ha.le⟩ ⟨b, hb.le⟩ : ℝ) =
      (NNReal.agm ⟨√(a * b), Real.sqrt_nonneg _⟩ ⟨(a + b) / 2, by positivity⟩ : ℝ) := by
  let a' : ℝ≥0 := ⟨a, ha.le⟩; let b' : ℝ≥0 := ⟨b, hb.le⟩
  have h := NNReal.agm_eq_agm_gm_am (x := a') (y := b')
  have h1 : NNReal.sqrt (a' * b') = ⟨√(a * b), Real.sqrt_nonneg _⟩ :=
    Subtype.ext (coe_nnreal_sqrt (a' * b'))
  have h2 : ((a' + b') / 2 : ℝ≥0) = ⟨(a + b) / 2, by positivity⟩ := by ext; rfl
  rw [h1, h2] at h; exact congrArg NNReal.toReal h

/-- Carlson's strict logarithmic–AGM inequality: $\mathcal{L}(a, b) < AG(a, b)$ ($a \ne b$). -/
theorem logMean_lt_agm_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.logMean a b < (NNReal.agm ⟨a, ha.le⟩ ⟨b, hb.le⟩ : ℝ) := by
  rw [agm_eq_gm_am_real ha hb]
  exact (logMean_lt_logMean_gm_am ha hb hne).trans_le
    (logMean_le_agm_of_pos (Real.sqrt_pos.mpr (mul_pos ha hb)) (by positivity))

/-- Remark 2.9(2) (line 414): for $x \in (0, 1)$, $\mathcal{L}(1, x) < AG(1, x)$. -/
theorem logMean_one_lt_agm {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.logMean 1 x < (NNReal.agm 1 ⟨x, hx.1.le⟩ : ℝ) :=
  logMean_lt_agm_of_ne zero_lt_one hx.1 hx.2.ne.symm

private lemma rpow_two_pow_neg_sub_tendsto_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N * (a ^ ((2 : ℝ) ^ (-(N : ℤ))) - 1))
      atTop (𝓝 (Real.log a)) := by
  let h : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) ^ N
  have hh_tendsto : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun N ↦ (pow_pos (by norm_num) N).ne')
  let g : ℝ → ℝ := fun t ↦ Real.exp (t * Real.log a)
  have hg_deriv : HasDerivAt g (Real.log a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log a) (Real.log a) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (Real.log a)
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (0 * Real.log a)).comp (0 : ℝ) h1
  refine (by simpa [Function.comp_def, smul_eq_mul] using
    hg_deriv.tendsto_slope_zero.comp hh_tendsto :
      Tendsto (fun N : ℕ ↦ (h N)⁻¹ * (g (h N) - g 0)) atTop (𝓝 (Real.log a))).congr fun N ↦ ?_
  have hh_eq : (2 : ℝ) ^ (-(N : ℤ)) = h N := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num [h]
  simp only [g, zero_mul, Real.exp_zero, hh_eq, h, one_div, inv_pow, inv_inv,
    Real.rpow_def_of_pos ha, mul_comm (Real.log a)]

/-- Finite telescoping product for the logarithmic mean (Remark 2.9(2), line 409):
for $a, b > 0$ with $a \ne b$ and $N \in \mathbb{N}$,
$\prod_{k=1}^{N} (a^{2^{-k}} + b^{2^{-k}})/2 = (a - b) / (2^N (a^{2^{-N}} - b^{2^{-N}}))$. -/
theorem logMean_finset_prod_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N,
        (a ^ ((2 : ℝ) ^ (-(k : ℤ))) + b ^ ((2 : ℝ) ^ (-(k : ℤ)))) / 2) =
      (a - b) / ((2 : ℝ) ^ N * (a ^ ((2 : ℝ) ^ (-(N : ℤ))) - b ^ ((2 : ℝ) ^ (-(N : ℤ))))) := by
  induction N with
  | zero => simp [sub_ne_zero.mpr hne]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    set e : ℝ := (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ))
    set u : ℝ := a ^ e; set v : ℝ := b ^ e
    have he_pos : 0 < e := zpow_pos two_pos _
    have hexp_sq : e * 2 = (2 : ℝ) ^ (-(N : ℤ)) := by
      change (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(N : ℤ))
      rw [show (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ two_ne_zero, zpow_one]; ring
    have hu_sq : a ^ ((2 : ℝ) ^ (-(N : ℤ))) = u ^ 2 := by
      dsimp [u]; rw [← Real.rpow_natCast (a ^ e), ← Real.rpow_mul ha.le, Nat.cast_ofNat, hexp_sq]
    have hv_sq : b ^ ((2 : ℝ) ^ (-(N : ℤ))) = v ^ 2 := by
      dsimp [v]; rw [← Real.rpow_natCast (b ^ e), ← Real.rpow_mul hb.le, Nat.cast_ofNat, hexp_sq]
    have huv_ne : u ≠ v := by
      intro huv; apply hne
      have h1 : (a ^ e) ^ (1 / e) = (b ^ e) ^ (1 / e) := congrArg (fun x : ℝ ↦ x ^ (1 / e)) huv
      rwa [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_one_div_cancel he_pos.ne',
        Real.rpow_one, Real.rpow_one] at h1
    rw [hu_sq, hv_sq, show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring]
    have hdiff_ne : u - v ≠ 0 := sub_ne_zero.mpr huv_ne
    have hsum_ne : u + v ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)).ne'
    rw [pow_succ]; field_simp [hdiff_ne, hsum_ne, pow_ne_zero N two_ne_zero]

/-- Remark 2.9(2) (line 409): for $a, b > 0$ with $a \ne b$,
$\mathcal{L}(a, b) = \prod_{k=1}^{\infty} \frac{a^{2^{-k}} + b^{2^{-k}}}{2}$. -/
theorem logMean_tendsto_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 N,
        (a ^ ((2 : ℝ) ^ (-(k : ℤ))) + b ^ ((2 : ℝ) ^ (-(k : ℤ)))) / 2)
      atTop (𝓝 (Real.logMean a b)) := by
  have hcongr : (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 N,
        (a ^ ((2 : ℝ) ^ (-(k : ℤ))) + b ^ ((2 : ℝ) ^ (-(k : ℤ)))) / 2) =
      fun N : ℕ ↦ (a - b) / ((2 : ℝ) ^ N * (a ^ ((2 : ℝ) ^ (-(N : ℤ))) - 1) -
        (2 : ℝ) ^ N * (b ^ ((2 : ℝ) ^ (-(N : ℤ))) - 1)) := by
    ext N; rw [logMean_finset_prod_eq ha hb hne N]; congr 1; ring
  rw [hcongr, Real.logMean_of_ne hne]
  have hden : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N * (a ^ ((2 : ℝ) ^ (-(N : ℤ))) - 1) -
      (2 : ℝ) ^ N * (b ^ ((2 : ℝ) ^ (-(N : ℤ))) - 1)) atTop (𝓝 (Real.log a - Real.log b)) :=
    (rpow_two_pow_neg_sub_tendsto_log ha).sub (rpow_two_pow_neg_sub_tendsto_log hb)
  have hlog_ne : Real.log a - Real.log b ≠ 0 := by
    rw [sub_ne_zero]; exact fun h ↦ hne ((Real.log_injOn_pos ha hb) h)
  exact tendsto_const_nhds.div hden hlog_ne

/-- Power logarithmic mean $\mathcal{L}_t(a, b) = \mathcal{L}(a^t, b^t)^{1/t}$ (Remark 2.9(2)). -/
noncomputable def powerLogMean (t a b : ℝ) : ℝ := (Real.logMean (a ^ t) (b ^ t)) ^ (1 / t)

/-- At $t = 1$, `powerLogMean 1 a b` reduces to `Real.logMean a b`. -/
theorem powerLogMean_one (a b : ℝ) : powerLogMean 1 a b = Real.logMean a b := by
  simp [powerLogMean, Real.rpow_one]

/-- Positivity of `powerLogMean t a b` for $a, b > 0$. -/
theorem powerLogMean_pos {t a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < powerLogMean t a b :=
  Real.rpow_pos_of_pos (Real.logMean_pos (Real.rpow_pos_of_pos ha t) (Real.rpow_pos_of_pos hb t)) _

/-- Symmetry of `powerLogMean t a b` in $a$ and $b$. -/
theorem powerLogMean_comm (t a b : ℝ) : powerLogMean t a b = powerLogMean t b a := by
  simp [powerLogMean, Real.logMean_comm]

/-- Positive homogeneity of `powerLogMean t` for $t \ne 0$. -/
theorem powerLogMean_mul_left {t a x y : ℝ} (ht : t ≠ 0) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    powerLogMean t (a * x) (a * y) = a * powerLogMean t x y := by
  dsimp [powerLogMean]
  rw [Real.mul_rpow ha.le hx.le, Real.mul_rpow ha.le hy.le,
    Real.logMean_mul_left (Real.rpow_pos_of_pos ha t) (Real.rpow_pos_of_pos hx t)
      (Real.rpow_pos_of_pos hy t),
    Real.mul_rpow (Real.rpow_nonneg ha.le t)
      (Real.logMean_pos (Real.rpow_pos_of_pos hx t) (Real.rpow_pos_of_pos hy t)).le,
    ← Real.rpow_mul ha.le, mul_one_div_cancel ht, Real.rpow_one]

private lemma log_ge_two_mul_add_two_thirds_cube {c : ℝ} (hc : 1 < c) :
    let y := (c - 1) / (c + 1)
    2 * y + 2 / 3 * y ^ 3 ≤ Real.log c := by
  intro y
  have hy0 : 0 < y := div_pos (by linarith) (by linarith)
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [show c = (1 + y) / (1 - y) by dsimp [y]; field_simp [show c + 1 ≠ 0 by linarith]; ring]
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ Real.log ((1 + z) / (1 - z)) - (2 * z + 2 / 3 * z ^ 3))
        (2 * t ^ 4 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hq : HasDerivAt (fun z : ℝ ↦ (1 + z) / (1 - z)) (2 / (1 - t) ^ 2) t := by
      convert ((hasDerivAt_id' t).const_add 1).div ((hasDerivAt_id' t).const_sub 1) ht1 using 1
      field_simp [ht1]; ring
    have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log ((1 + z) / (1 - z))) (2 / (1 - t ^ 2)) t := by
      convert hq.log (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne' using 1
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
      field_simp [ht1, show 1 + t ≠ 0 by linarith [ht.1]]
    have hd2 : HasDerivAt (fun z : ℝ ↦ 2 * z + 2 / 3 * z ^ 3) (2 + 2 * t ^ 2) t := by
      convert (((hasDerivAt_id' t).const_mul 2).add
        ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))) using 1; ring
    convert hd1.sub hd2 using 1; field_simp [ht2]; ring
  have hmono : MonotoneOn
      (fun z : ℝ ↦ Real.log ((1 + z) / (1 - z)) - (2 * z + 2 / 3 * z ^ 3)) (Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ico] at ht; rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
    exact div_nonneg (by positivity) (by nlinarith [ht.1, ht.2])
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy0.le, hy1⟩ hy0.le; dsimp at hge; simp at hge; linarith

private lemma exp_ge_one_add_sq_half {s : ℝ} (hs : 0 ≤ s) : 1 + s + s ^ 2 / 2 ≤ Real.exp s :=
  Real.quadratic_le_exp_of_nonneg hs

private lemma exp_taylor3_lb (t B : ℝ) (_ht : 0 ≤ t)
    (hB : B ≤ (1 + t / 4 + (t / 4) ^ 2 / 2 + (t / 4) ^ 3 / 6) ^ 4) : B ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 4) 4
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, div_one] at h
  have hpow : Real.exp t = Real.exp (t / 4) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  exact hB.trans (by rw [hpow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 4)

private lemma exp_neg_ge_taylor3 {z : ℝ} (hz : 0 ≤ z) :
    1 - z + z ^ 2 / 2 - z ^ 3 / 6 ≤ Real.exp (-z) := by
  have hmono :
      MonotoneOn (fun w : ℝ ↦ Real.exp (-w) - (1 - w + w ^ 2 / 2 - w ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (by fun_prop) fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (-w) - (1 - w + w ^ 2 / 2 - w ^ 3 / 6))
        (-Real.exp (-s) + (1 - s + s ^ 2 / 2)) s := by
      have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      have h2 : HasDerivAt (fun w : ℝ ↦ 1 - w + w ^ 2 / 2 - w ^ 3 / 6)
          (-(1 - s + s ^ 2 / 2)) s := by
        convert ((((hasDerivAt_id' s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)).sub
          ((hasDerivAt_pow 3 s).div_const 6)) using 1; ring
      convert h1.sub h2 using 1; ring
    rw [hd.deriv]
    have hprod : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq := exp_ge_one_add_sq_half hs.le
    have hneg_pos : 0 < Real.exp (-s) := Real.exp_pos _; nlinarith [sq_nonneg s]
  have hge := hmono self_mem_Ici hz hz; dsimp at hge; norm_num at hge; linarith

private lemma exp_taylor3_ub (t B : ℝ) (ht0 : 0 ≤ t) (_ht1 : t ≤ 2)
    (hden : 0 < 1 - t / 4 + (t / 4) ^ 2 / 2 - (t / 4) ^ 3 / 6)
    (hB : 1 ≤ B * (1 - t / 4 + (t / 4) ^ 2 / 2 - (t / 4) ^ 3 / 6) ^ 4) : Real.exp t ≤ B := by
  have hge := exp_neg_ge_taylor3 (by linarith : (0 : ℝ) ≤ t / 4); rw [Real.exp_neg] at hge
  have hpos : 0 < Real.exp (t / 4) := Real.exp_pos _
  have hle := (le_inv_comm₀ hden hpos).mp hge
  have hpow : Real.exp t = Real.exp (t / 4) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 := mul_le_mul_of_nonneg_right hB (pow_nonneg (inv_nonneg.mpr hden.le) 4)
  rw [one_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hden.ne', one_pow, mul_one] at h1
  exact (hpow ▸ pow_le_pow_left₀ hpos.le hle 4).trans h1

private lemma lt_sinh_poly_ub {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 3 / 4) :
    let s := (Real.exp u - Real.exp (-u)) / 2
    u < s * (1 - s ^ 2 / 6 + 3 / 40 * s ^ 4) := by
  intro s
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      let st := (Real.exp t - Real.exp (-t)) / 2
      let ct := (Real.exp t + Real.exp (-t)) / 2
      HasDerivAt (fun z : ℝ ↦
          let sz := (Real.exp z - Real.exp (-z)) / 2
          sz * (1 - sz ^ 2 / 6 + 3 / 40 * sz ^ 4) - z)
        (ct * (1 - st ^ 2 / 2 + 3 / 8 * st ^ 4) - 1) t := by
    intro t _ st ct
    have hs_d : HasDerivAt (fun z : ℝ ↦ (Real.exp z - Real.exp (-z)) / 2) ct t := by
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      convert ((Real.hasDerivAt_exp t).sub h1).div_const 2 using 1; dsimp [ct]; ring
    have hp_d : HasDerivAt (fun w : ℝ ↦ w * (1 - w ^ 2 / 6 + 3 / 40 * w ^ 4))
        (1 - st ^ 2 / 2 + 3 / 8 * st ^ 4) st := by
      have h1 : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2 / 6 + 3 / 40 * w ^ 4)
          (-st / 3 + 3 / 10 * st ^ 3) st := by
        convert (((hasDerivAt_pow 2 st).div_const 6).const_sub 1).add
          ((hasDerivAt_pow 4 st).const_mul (3 / 40 : ℝ)) using 1; ring
      convert (hasDerivAt_id' st).mul h1 using 1; ring
    convert (hp_d.comp t hs_d).sub (hasDerivAt_id' t) using 1
    · ext z; dsimp
    · ring
  have hmono : StrictMonoOn (fun z : ℝ ↦
      let sz := (Real.exp z - Real.exp (-z)) / 2
      sz * (1 - sz ^ 2 / 6 + 3 / 40 * sz ^ 4) - z) (Icc 0 (3 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (3 / 4)) (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ ?_
    rw [interior_Icc, mem_Ioo] at ht; rw [(hderiv t ht.1).deriv]
    set st := (Real.exp t - Real.exp (-t)) / 2
    set ct := (Real.exp t + Real.exp (-t)) / 2
    have hct_pos : 0 < ct := by dsimp [ct]; positivity [Real.exp_pos t, Real.exp_pos (-t)]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hct_sq : ct ^ 2 = 1 + st ^ 2 := by
      dsimp [ct, st]
      calc ((Real.exp t + Real.exp (-t)) / 2) ^ 2 =
            1 + ((Real.exp t - Real.exp (-t)) / 2) ^ 2 + (Real.exp t * Real.exp (-t) - 1) := by ring
        _ = 1 + ((Real.exp t - Real.exp (-t)) / 2) ^ 2 := by rw [hprod]; ring
    have hEt_le : Real.exp t ≤ 221 / 100 := (Real.exp_le_exp.mpr ht.2.le).trans
      (exp_taylor3_ub (3 / 4) (221 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hst_nonneg : 0 ≤ st := by
      dsimp [st]; rw [Real.exp_neg]
      have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1.le
      have h2 : (Real.exp t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    have hst_le : st ≤ 89 / 100 := by
      dsimp [st]; rw [Real.exp_neg]
      have hinv : (221 / 100 : ℝ)⁻¹ ≤ (Real.exp t)⁻¹ :=
        (inv_le_inv₀ (by norm_num) (Real.exp_pos t)).mpr hEt_le
      linarith
    have hst2 : st ^ 2 ≤ 4 / 5 := by nlinarith
    have hfac_pos : 0 < 1 - st ^ 2 / 2 + 3 / 8 * st ^ 4 := by nlinarith [sq_nonneg (st ^ 2)]
    have hprod_pos : 0 < ct * (1 - st ^ 2 / 2 + 3 / 8 * st ^ 4) := mul_pos hct_pos hfac_pos
    suffices hsq : 1 < (ct * (1 - st ^ 2 / 2 + 3 / 8 * st ^ 4)) ^ 2 by nlinarith
    have hid : (ct * (1 - st ^ 2 / 2 + 3 / 8 * st ^ 4)) ^ 2 =
        1 + st ^ 6 * (5 / 8 - 15 / 64 * st ^ 2 + 9 / 64 * st ^ 4) := by
      rw [mul_pow, hct_sq]; ring
    rw [hid]
    have hst_pos : 0 < st := by
      dsimp [st]; rw [Real.exp_neg]
      have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht.1
      have h2 : (Real.exp t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have hterm : 0 < st ^ 6 * (5 / 8 - 15 / 64 * st ^ 2 + 9 / 64 * st ^ 4) :=
      mul_pos (pow_pos hst_pos 6) (by nlinarith [sq_nonneg (st ^ 2)])
    linarith
  have hgt := hmono ⟨le_rfl, by norm_num⟩ ⟨hu.le, hu1⟩ hu
  dsimp [s] at *; simp at hgt; linarith

private lemma poly10_pos_on {x a b : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hnum : 0 < 189 / 20 + 306 / 5 * a + 113877 / 800 * a ^ 2 + 11937 / 100 * a ^ 3 -
      9057 / 160 * b ^ 4 - 74467 / 400 * b ^ 5 - 4473 / 32 * b ^ 6 - 9297 / 200 * b ^ 7 -
      7459 / 800 * b ^ 8 - 99 / 80 * b ^ 9 - 81 / 200 * b ^ 10) :
    0 < 189 / 20 + 306 / 5 * x + 113877 / 800 * x ^ 2 + 11937 / 100 * x ^ 3 -
      9057 / 160 * x ^ 4 - 74467 / 400 * x ^ 5 - 4473 / 32 * x ^ 6 - 9297 / 200 * x ^ 7 -
      7459 / 800 * x ^ 8 - 99 / 80 * x ^ 9 - 81 / 200 * x ^ 10 := by
  have hx0 : 0 ≤ x := ha0.trans hax
  have hp : ∀ k : ℕ, a ^ k ≤ x ^ k := fun k ↦ pow_le_pow_left₀ ha0 hax k
  have hq : ∀ k : ℕ, x ^ k ≤ b ^ k := fun k ↦ pow_le_pow_left₀ hx0 hxb k
  linarith [hp 2, hp 3, hq 4, hq 5, hq 6, hq 7, hq 8, hq 9, hq 10]

private lemma poly_bound_small {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 4 / 5) :
    3 * (1 + x) ^ 3 * (1 - x / 6 + 3 / 40 * x ^ 2) * ((1 + 2 * x) * √(1 + 2 * x) - 1) <
      x * (3 + 4 * x) * (3 * (1 + x) ^ 2 + x ^ 2) := by
  set B : ℝ := 3 * (1 + x) ^ 3 * (1 - x / 6 + 3 / 40 * x ^ 2)
  set P : ℝ := x * (3 + 4 * x) * (3 * (1 + x) ^ 2 + x ^ 2) + B
  set Q : ℝ := B * ((1 + 2 * x) * √(1 + 2 * x))
  have hB_pos : 0 < B := by
    dsimp [B]; nlinarith [sq_nonneg x, pow_pos (by linarith : 0 < 1 + x) 3]
  suffices hsq : Q ^ 2 < P ^ 2 by nlinarith [show 0 < P by positivity, show 0 ≤ Q by positivity]
  have hQ2 : Q ^ 2 = B ^ 2 * (1 + 2 * x) ^ 3 := by
    calc Q ^ 2 = B ^ 2 * ((1 + 2 * x) ^ 2 * √(1 + 2 * x) ^ 2) := by dsimp [Q]; ring
      _ = B ^ 2 * (1 + 2 * x) ^ 3 := by rw [Real.sq_sqrt (by linarith)]; ring
  rw [hQ2]
  have hid : P ^ 2 - B ^ 2 * (1 + 2 * x) ^ 3 =
      x ^ 3 * (189 / 20 + 306 / 5 * x + 113877 / 800 * x ^ 2 + 11937 / 100 * x ^ 3 -
        9057 / 160 * x ^ 4 - 74467 / 400 * x ^ 5 - 4473 / 32 * x ^ 6 - 9297 / 200 * x ^ 7 -
        7459 / 800 * x ^ 8 - 99 / 80 * x ^ 9 - 81 / 200 * x ^ 10) := by
    dsimp [P, B]; ring
  have hpos_poly : 0 < 189 / 20 + 306 / 5 * x + 113877 / 800 * x ^ 2 + 11937 / 100 * x ^ 3 -
      9057 / 160 * x ^ 4 - 74467 / 400 * x ^ 5 - 4473 / 32 * x ^ 6 - 9297 / 200 * x ^ 7 -
      7459 / 800 * x ^ 8 - 99 / 80 * x ^ 9 - 81 / 200 * x ^ 10 := by
    by_cases h1 : x ≤ 2 / 5
    · exact poly10_pos_on (a := 0) (b := 2 / 5) le_rfl hx0.le h1 (by norm_num)
    by_cases h2 : x ≤ 3 / 5
    · exact poly10_pos_on (a := 2 / 5) (b := 3 / 5) (by norm_num) (by linarith) h2 (by norm_num)
    by_cases h3 : x ≤ 7 / 10
    · exact poly10_pos_on (a := 3 / 5) (b := 7 / 10) (by norm_num) (by linarith) h3 (by norm_num)
    exact poly10_pos_on (a := 7 / 10) (b := 4 / 5) (by norm_num) (by linarith) hx1 (by norm_num)
  have hpos : 0 < P ^ 2 - B ^ 2 * (1 + 2 * x) ^ 3 := by
    rw [hid]; exact mul_pos (pow_pos hx0 3) hpos_poly
  linarith

private lemma exp_cosh_pos {u : ℝ} (hu : 0 < u) :
    1 < Real.exp u ∧ 0 < Real.exp u ∧ 0 < (Real.exp u)⁻¹ ∧
      0 < (Real.exp u ^ 2 + (Real.exp u)⁻¹ ^ 2) / 2 := by
  have h1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h2 : 0 < Real.exp u := zero_lt_one.trans h1
  exact ⟨h1, h2, inv_pos.mpr h2, by positivity⟩

private lemma exp_u_mul_log_cosh_two_gt_small {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 3 / 4) :
    let E := Real.exp u
    let C := (E ^ 2 + E⁻¹ ^ 2) / 2
    let S3 := (E ^ 3 - E⁻¹ ^ 3) / 2
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  intro E C S3
  rcases exp_cosh_pos hu with ⟨hE_gt1, hE_pos, hEinv_pos, _⟩
  have hEinv_lt1 : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE_gt1
  have hC_gt1 : 1 < C := by
    dsimp [C]; have hprod : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
    nlinarith [sq_pos_of_pos (by linarith : 0 < E - E⁻¹)]
  have hS3_pos : 0 < S3 := by
    dsimp [S3]
    linarith [pow_lt_pow_left₀ (hEinv_lt1.trans hE_gt1) hEinv_pos.le (by norm_num : (3 : ℕ) ≠ 0)]
  set s : ℝ := (E - E⁻¹) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hE_le : E ≤ 221 / 100 := (Real.exp_le_exp.mpr hu1).trans
    (exp_taylor3_ub (3 / 4) (221 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hs_le : s ≤ 89 / 100 := by
    have hinv_ge : (221 / 100 : ℝ)⁻¹ ≤ E⁻¹ := (inv_le_inv₀ (by norm_num) hE_pos).mpr hE_le
    dsimp [s]; linarith
  set x : ℝ := s ^ 2
  have hx_pos : 0 < x := sq_pos_of_pos hs_pos
  have hx_le : x ≤ 4 / 5 := by nlinarith
  have hu_lt : u < s * (1 - x / 6 + 3 / 40 * x ^ 2) := by
    have h := lt_sinh_poly_ub hu hu1; dsimp at h; rw [Real.exp_neg] at h
    dsimp [s, x, E]; convert h using 2; ring
  have hC_eq : C = 1 + 2 * x := by
    dsimp [C, x, s]; have hprod : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
    calc (E ^ 2 + E⁻¹ ^ 2) / 2 = 1 + 2 * ((E - E⁻¹) / 2) ^ 2 + (E * E⁻¹ - 1) := by ring
      _ = 1 + 2 * ((E - E⁻¹) / 2) ^ 2 := by rw [hprod]; ring
  have hS3_eq : S3 = s * (3 + 4 * x) := by
    dsimp [S3, x, s]; have hprod : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
    calc (E ^ 3 - E⁻¹ ^ 3) / 2 = (E - E⁻¹) / 2 * (3 + 4 * ((E - E⁻¹) / 2) ^ 2) +
          3 * (E - E⁻¹) / 2 * (E * E⁻¹ - 1) := by ring
      _ = (E - E⁻¹) / 2 * (3 + 4 * ((E - E⁻¹) / 2) ^ 2) := by rw [hprod]; ring
  set y : ℝ := (C - 1) / (C + 1)
  have hy_eq : y = x / (1 + x) := by
    dsimp [y]; rw [hC_eq]; field_simp [show 1 + x ≠ 0 by linarith]; ring
  have hpow32 : C ^ ((3 : ℝ) / 2) = (1 + 2 * x) * √(1 + 2 * x) := by
    rw [hC_eq, show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
  have hpos32 : 0 < (1 + 2 * x) * √(1 + 2 * x) - 1 := by
    have hsqrt_gt : 1 < √(1 + 2 * x) :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
    nlinarith
  have hstep1 : 2 * u * (C ^ ((3 : ℝ) / 2) - 1) <
      2 * (s * (1 - x / 6 + 3 / 40 * x ^ 2)) * ((1 + 2 * x) * √(1 + 2 * x) - 1) := by
    rw [hpow32]; nlinarith
  have hstep2 : 2 * (s * (1 - x / 6 + 3 / 40 * x ^ 2)) * ((1 + 2 * x) * √(1 + 2 * x) - 1) <
      S3 * (2 * y + 2 / 3 * y ^ 3) := by
    rw [hS3_eq, hy_eq]
    have hy_expand : 2 * (x / (1 + x)) + 2 / 3 * (x / (1 + x)) ^ 3 =
        2 * x * (3 * (1 + x) ^ 2 + x ^ 2) / (3 * (1 + x) ^ 3) := by
      field_simp [show 1 + x ≠ 0 by linarith]
    rw [hy_expand, ← mul_div_assoc (s * (3 + 4 * x)),
      lt_div_iff₀ (by positivity : 0 < 3 * (1 + x) ^ 3)]
    have h1 : s * (3 + 4 * x) * (2 * x * (3 * (1 + x) ^ 2 + x ^ 2)) =
        2 * s * (x * (3 + 4 * x) * (3 * (1 + x) ^ 2 + x ^ 2)) := by ring
    have h2 : 2 * (s * (1 - x / 6 + 3 / 40 * x ^ 2)) * ((1 + 2 * x) * √(1 + 2 * x) - 1) *
        (3 * (1 + x) ^ 3) = 2 * s * (3 * (1 + x) ^ 3 * (1 - x / 6 + 3 / 40 * x ^ 2) *
          ((1 + 2 * x) * √(1 + 2 * x) - 1)) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left (poly_bound_small hx_pos hx_le) (mul_pos zero_lt_two hs_pos)
  exact hstep1.trans (hstep2.trans_le (mul_le_mul_of_nonneg_left
    (log_ge_two_mul_add_two_thirds_cube hC_gt1) hS3_pos.le))

private lemma log_cosh_two_ge_lin (a u m g0 eb : ℝ) (hau : a ≤ u) (heb_pos : 0 < eb)
    (he2 : eb ≤ Real.exp (2 * a)) (hm : m ≤ 2 * (eb - eb⁻¹) / (eb + eb⁻¹))
    (hg0 : g0 ≤ Real.log ((Real.exp (2 * a) + Real.exp (-(2 * a))) / 2)) :
    g0 + m * (u - a) ≤ Real.log ((Real.exp u ^ 2 + (Real.exp u)⁻¹ ^ 2) / 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.log ((Real.exp (2 * t) + Real.exp (-(2 * t))) / 2)
  have hg_pos : ∀ t : ℝ, 0 < (Real.exp (2 * t) + Real.exp (-(2 * t))) / 2 := fun t ↦ by
    positivity [Real.exp_pos (2 * t), Real.exp_pos (-(2 * t))]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * (Real.exp (2 * t) - Real.exp (-(2 * t))) /
      (Real.exp (2 * t) + Real.exp (-(2 * t)))) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (2 * z)) (2 * Real.exp (2 * t)) t := by
      simpa [Function.comp_def, mul_comm, mul_one] using
        (Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id' t).const_mul 2)
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-(2 * z))) (-2 * Real.exp (-(2 * t))) t := by
      simpa [Function.comp_def, mul_comm, mul_one] using
        (Real.hasDerivAt_exp (-(2 * t))).comp t (((hasDerivAt_id' t).const_mul 2).neg)
    have hnum : HasDerivAt (fun z : ℝ ↦ (Real.exp (2 * z) + Real.exp (-(2 * z))) / 2)
        ((2 * Real.exp (2 * t) + -2 * Real.exp (-(2 * t))) / 2) t := by
      simpa [Pi.add_def, Pi.div_def] using (h1.add h2).div_const 2
    convert hnum.log (hg_pos t).ne' using 1; field_simp [(hg_pos t).ne']; ring
  have hmono : MonotoneOn (fun t : ℝ ↦ g t - m * t) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun t _ ↦
        ((hg_deriv t).sub ((hasDerivAt_id' t).const_mul m)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hg_deriv t).sub
        ((hasDerivAt_id' t).const_mul m)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt (fun z : ℝ ↦ g z - m * z)
        (2 * (Real.exp (2 * t) - Real.exp (-(2 * t))) /
          (Real.exp (2 * t) + Real.exp (-(2 * t))) - m) t := by
      convert (hg_deriv t).sub ((hasDerivAt_id' t).const_mul m) using 1; ring
    rw [hd.deriv]
    have hden_pos : 0 < Real.exp (2 * t) + Real.exp (-(2 * t)) := by
      positivity [Real.exp_pos (2 * t), Real.exp_pos (-(2 * t))]
    have he2_ge : eb ≤ Real.exp (2 * t) := he2.trans (Real.exp_le_exp.mpr (by linarith))
    have hprod : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hneg_le : Real.exp (-(2 * t)) ≤ eb⁻¹ := by
      rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos _) heb_pos).mpr he2_ge
    have hnum_ge : m * (eb + eb⁻¹) ≤ 2 * (eb - eb⁻¹) := (le_div_iff₀ (by positivity)).mp hm
    have hcross : (eb - eb⁻¹) * (Real.exp (2 * t) + Real.exp (-(2 * t))) ≤
        (Real.exp (2 * t) - Real.exp (-(2 * t))) * (eb + eb⁻¹) := by
      nlinarith [mul_inv_cancel₀ heb_pos.ne']
    rw [sub_nonneg, le_div_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_right hnum_ge hden_pos.le
    have h2 := mul_le_mul_of_nonneg_left hcross zero_le_two
    nlinarith [show (0 : ℝ) < eb + eb⁻¹ by positivity]
  have hge := hmono self_mem_Ici hau hau
  have hgu_eq : g u = Real.log ((Real.exp u ^ 2 + (Real.exp u)⁻¹ ^ 2) / 2) := by
    dsimp [g]; congr 2
    rw [show 2 * u = (2 : ℕ) * u by norm_num, Real.exp_nat_mul, Real.exp_neg, Real.exp_nat_mul,
      inv_pow]
  dsimp at hge; linarith

private lemma exp_cubic_cosh_gap {c32 cS3 m b0 a b B M u E : ℝ} (ha : a ≤ u) (hub : u ≤ b)
    (hE_pos : 0 < E) (hEu : E = Real.exp u) (hcn : (cS3 * m - 2 * c32) * u + cS3 * b0 ≤ 0)
    (hcm : (cS3 * m - 2 * c32) * a + cS3 * b0 ≤ (cS3 * m - 2 * c32) * u + cS3 * b0)
    (hnum : 0 ≤ b ∧ b ≤ 2 ∧ 0 < 1 - b / 4 + (b / 4) ^ 2 / 2 - (b / 4) ^ 3 / 6 ∧
      1 ≤ B * (1 - b / 4 + (b / 4) ^ 2 / 2 - (b / 4) ^ 3 / 6) ^ 4 ∧ B ^ 3 ≤ M ∧
      0 < ((cS3 * m - 2 * c32) * a + cS3 * b0) * M + 2 * a) :
    (2 * c32) * u * E ^ 3 - 2 * u < (cS3 * (m * u + b0)) * E ^ 3 := by
  rcases hnum with ⟨hb0, hb2, hd, hB, hBM, hpos⟩
  have hM : E ^ 3 ≤ M := by
    rw [hEu]
    exact (pow_le_pow_left₀ (Real.exp_pos u).le
      ((Real.exp_le_exp.mpr hub).trans (exp_taylor3_ub b B hb0 hb2 hd hB)) 3).trans hBM
  have hE3 : 0 ≤ E ^ 3 := pow_nonneg hE_pos.le 3
  have hm1 := mul_le_mul_of_nonpos_left hM hcn
  have hm2 := mul_le_mul_of_nonneg_right hcm (hE3.trans hM)
  have hm3 := mul_le_mul_of_nonneg_left ha zero_le_two
  linarith

private lemma cosh_three_halves_ub {E cC c32 : ℝ} (hE_pos : 0 < E)
    (hC_pos : 0 < (E ^ 2 + E⁻¹ ^ 2) / 2) (hC : (E ^ 2 + E⁻¹ ^ 2) / 2 < cC * E ^ 2)
    (hcC : 0 ≤ cC) (hc32 : 0 ≤ c32) (hsq : cC ^ 3 ≤ c32 ^ 2) :
    ((E ^ 2 + E⁻¹ ^ 2) / 2) ^ ((3 : ℝ) / 2) < c32 * E ^ 3 := by
  set C := (E ^ 2 + E⁻¹ ^ 2) / 2
  rw [show C ^ ((3 : ℝ) / 2) = C * √C by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hC_pos, Real.rpow_one, Real.sqrt_eq_rpow]]
  have hsqrt : √C < √cC * E := by
    have hsqC : √C ^ 2 = C := Real.sq_sqrt hC_pos.le
    have hsqE : (√cC * E) ^ 2 = cC * E ^ 2 := by rw [mul_pow, Real.sq_sqrt hcC]
    nlinarith [Real.sqrt_nonneg C, mul_nonneg (Real.sqrt_nonneg cC) hE_pos.le]
  have h1 : C * √C < (cC * E ^ 2) * (√cC * E) :=
    mul_lt_mul'' hC hsqrt hC_pos.le (Real.sqrt_nonneg C)
  have h3 : cC * √cC ≤ c32 := by
    have hsq1 : (cC * √cC) ^ 2 ≤ c32 ^ 2 := by
      calc (cC * √cC) ^ 2 = cC ^ 2 * √cC ^ 2 := by ring
        _ = cC ^ 3 := by rw [Real.sq_sqrt hcC]; ring
        _ ≤ c32 ^ 2 := hsq
    nlinarith [mul_nonneg hcC (Real.sqrt_nonneg cC)]
  exact h1.trans_le (by
    rw [show (cC * E ^ 2) * (√cC * E) = (cC * √cC) * E ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hE_pos.le 3))

private lemma sinh3_lb_of_ge {E a0 c3 inv3 pow3 : ℝ} (ha0 : 0 < a0) (hE_ge : a0 < E)
    (hEinv_pos : 0 < E⁻¹) (hpow_pos : 0 < pow3) (hinv : a0⁻¹ ^ 3 < inv3) (hpow : pow3 < a0 ^ 3)
    (hnum : inv3 ≤ (1 - 2 * c3) * pow3) :
    c3 * E ^ 3 < (E ^ 3 - E⁻¹ ^ 3) / 2 := by
  have hEinv_lt : E⁻¹ < a0⁻¹ := (inv_lt_inv₀ (ha0.trans hE_ge) ha0).mpr hE_ge
  have h1 : E⁻¹ ^ 3 < inv3 :=
    (pow_lt_pow_left₀ hEinv_lt hEinv_pos.le (by norm_num : (3 : ℕ) ≠ 0)).trans hinv
  have h2 : pow3 < E ^ 3 :=
    hpow.trans (pow_lt_pow_left₀ hE_ge ha0.le (by norm_num : (3 : ℕ) ≠ 0))
  have hc3 : 0 < 1 - 2 * c3 := by nlinarith [pow_pos hEinv_pos 3]
  nlinarith

private lemma cosh_ub_of_ge {E a0 cC inv2 pow2 : ℝ} (ha0 : 0 < a0) (hE_ge : a0 < E)
    (hEinv_pos : 0 < E⁻¹) (hpow_pos : 0 < pow2) (hinv : a0⁻¹ ^ 2 < inv2) (hpow : pow2 ≤ a0 ^ 2)
    (hnum : inv2 ≤ (2 * cC - 1) * pow2) :
    (E ^ 2 + E⁻¹ ^ 2) / 2 < cC * E ^ 2 := by
  have hEinv_lt : E⁻¹ < a0⁻¹ := (inv_lt_inv₀ (ha0.trans hE_ge) ha0).mpr hE_ge
  have h1 : E⁻¹ ^ 2 < inv2 :=
    (pow_lt_pow_left₀ hEinv_lt hEinv_pos.le (by norm_num : (2 : ℕ) ≠ 0)).trans hinv
  have h2 : pow2 < E ^ 2 :=
    hpow.trans_lt (pow_lt_pow_left₀ hE_ge ha0.le (by norm_num : (2 : ℕ) ≠ 0))
  have hc2 : 0 < 2 * cC - 1 := by nlinarith [pow_pos hEinv_pos 2]
  nlinarith

private lemma log_cosh_lb_of_bounds {t g0 eg eb_lo negb : ℝ} (hnegb_pos : 0 < negb)
    (heg : Real.exp g0 ≤ eg) (heb_lo : eb_lo ≤ Real.exp t) (heb_hi : Real.exp t ≤ negb⁻¹)
    (hnum : 2 * eg ≤ eb_lo + negb) :
    g0 ≤ Real.log ((Real.exp t + Real.exp (-t)) / 2) := by
  rw [Real.le_log_iff_exp_le (by positivity [Real.exp_pos t, Real.exp_pos (-t)])]
  have hneg : negb ≤ Real.exp (-t) := by
    rw [Real.exp_neg]; exact (le_inv_comm₀ hnegb_pos (Real.exp_pos t)).mpr heb_hi
  linarith

private lemma cosh_log_step_of_lin {u E C S3 c32 cS3 m b0 : ℝ} (hu : 0 < u)
    (hE_pos : 0 < E) (hcS3 : 0 < cS3) (hC32_ub : C ^ ((3 : ℝ) / 2) < c32 * E ^ 3)
    (hS3_lb : cS3 * E ^ 3 < S3) (hlog_lin : m * u + b0 ≤ Real.log C)
    (hlog_pos : 0 < m * u + b0)
    (hgap : (2 * c32) * u * E ^ 3 - 2 * u < (cS3 * (m * u + b0)) * E ^ 3) :
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  have hE3 : 0 < E ^ 3 := pow_pos hE_pos 3
  have h1 : 2 * u * (C ^ ((3 : ℝ) / 2) - 1) < (2 * c32) * u * E ^ 3 - 2 * u := by
    nlinarith [mul_pos zero_lt_two hu]
  have h2 : (cS3 * (m * u + b0)) * E ^ 3 ≤ (cS3 * Real.log C) * E ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_lin hcS3.le) hE3.le
  have h3 : (cS3 * Real.log C) * E ^ 3 < S3 * Real.log C := by
    rw [show (cS3 * Real.log C) * E ^ 3 = (cS3 * E ^ 3) * Real.log C by ring]
    exact mul_lt_mul_of_pos_right hS3_lb (hlog_pos.trans_le hlog_lin)
  linarith

private lemma exp_u_mul_log_cosh_two_gt_mid1a {u : ℝ} (hu1 : 3 / 4 < u) (hu2 : u ≤ 805 / 1000) :
    let E := Real.exp u
    let C := (E ^ 2 + E⁻¹ ^ 2) / 2
    let S3 := (E ^ 3 - E⁻¹ ^ 3) / 2
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  intro E C S3
  rcases exp_cosh_pos (by linarith : 0 < u) with ⟨_, hE_pos, hEinv_pos, hC_pos⟩
  have h34_lb := exp_taylor3_lb (3 / 4) (21166 / 10000) (by norm_num) (by norm_num)
  have hE_ge : 21166 / 10000 < E := h34_lb.trans_lt (Real.exp_lt_exp.mpr hu1)
  have he32_lb : 4479 / 1000 ≤ Real.exp (2 * (3 / 4 : ℝ)) := by
    rw [show 2 * (3 / 4 : ℝ) = (2 : ℕ) * (3 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (4479 / 1000 : ℝ) ≤ (21166 / 10000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h34_lb 2)
  have hlog_lin : 9 / 5 * u + -(496 / 1000) ≤ Real.log C := by
    have hg34 := log_cosh_lb_of_bounds (t := 2 * (3 / 4 : ℝ)) (g0 := 854 / 1000)
      (eg := 2350 / 1000) (eb_lo := 4479 / 1000) (negb := 222 / 1000) (by norm_num)
      (exp_taylor3_ub (854 / 1000) (2350 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) he32_lb
      ((exp_taylor3_ub (2 * (3 / 4 : ℝ)) (1000 / 222) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans_eq (by norm_num)) (by norm_num)
    have hlin := log_cosh_two_ge_lin (3 / 4) u (9 / 5) (854 / 1000) (4479 / 1000) hu1.le
      (by norm_num) he32_lb (by norm_num) hg34
    dsimp [C, E]; linarith
  have hS3_lb : 494 / 1000 * E ^ 3 < S3 := sinh3_lb_of_ge (by norm_num) hE_ge hEinv_pos
    (by norm_num) (inv3 := 11 / 100) (pow3 := 948 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hC_ub : C < 52495 / 100000 * E ^ 2 := cosh_ub_of_ge (by norm_num) hE_ge hEinv_pos
    (by norm_num) (inv2 := 2233 / 10000) (pow2 := 4479 / 1000) (by norm_num) (by norm_num)
    (by norm_num)
  have hC32_ub : C ^ ((3 : ℝ) / 2) < 3804 / 10000 * E ^ 3 :=
    cosh_three_halves_ub hE_pos hC_pos hC_ub (by norm_num) (by norm_num) (by norm_num)
  have hgap2 : 2 * (3804 / 10000) * u * E ^ 3 - 2 * u <
      (494 / 1000 * (9 / 5 * u + -(496 / 1000))) * E ^ 3 := by
    by_cases h1 : u ≤ 765 / 1000
    · exact exp_cubic_cosh_gap (a := 3 / 4) (B := 216 / 100) (M := 1008 / 100)
        hu1.le h1 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h2 : u ≤ 777 / 1000
    · exact exp_cubic_cosh_gap (a := 765 / 1000) (B := 218 / 100) (M := 1037 / 100)
        (by linarith) h2 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h3 : u ≤ 787 / 1000
    · exact exp_cubic_cosh_gap (a := 777 / 1000) (B := 220 / 100) (M := 1065 / 100)
        (by linarith) h3 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h4 : u ≤ 795 / 1000
    · exact exp_cubic_cosh_gap (a := 787 / 1000) (B := 2217 / 1000) (M := 1090 / 100)
        (by linarith) h4 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h5 : u ≤ 801 / 1000
    · exact exp_cubic_cosh_gap (a := 795 / 1000) (B := 2232 / 1000) (M := 1112 / 100)
        (by linarith) h5 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    exact exp_cubic_cosh_gap (a := 801 / 1000) (B := 2241 / 1000) (M := 1126 / 100)
      (by linarith) hu2 hE_pos rfl (by linarith) (by linarith) (by norm_num)
  exact cosh_log_step_of_lin (by linarith) hE_pos (by norm_num) hC32_ub hS3_lb hlog_lin
    (by linarith) hgap2

private lemma exp_u_mul_log_cosh_two_gt_mid1b {u : ℝ} (hu1 : 805 / 1000 < u) (hu2 : u ≤ 85 / 100) :
    let E := Real.exp u; let C := (E ^ 2 + E⁻¹ ^ 2) / 2; let S3 := (E ^ 3 - E⁻¹ ^ 3) / 2
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  intro E C S3
  rcases exp_cosh_pos (by linarith : 0 < u) with ⟨_, hE_pos, hEinv_pos, hC_pos⟩
  have h805_lb := exp_taylor3_lb (805 / 1000) (2236 / 1000) (by norm_num) (by norm_num)
  have hE_ge : 2236 / 1000 < E := h805_lb.trans_lt (Real.exp_lt_exp.mpr hu1)
  have he161_lb : 4999 / 1000 ≤ Real.exp (2 * (805 / 1000 : ℝ)) := by
    rw [show 2 * (805 / 1000 : ℝ) = (2 : ℕ) * (805 / 1000 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (4999 / 1000 : ℝ) ≤ (2236 / 1000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h805_lb 2)
  have hlog_lin : 1846 / 1000 * u + -(53203 / 100000) ≤ Real.log C := by
    have hg805 := log_cosh_lb_of_bounds (t := 2 * (805 / 1000 : ℝ)) (g0 := 954 / 1000)
      (eg := 2598 / 1000) (eb_lo := 4999 / 1000) (negb := 198 / 1000) (by norm_num)
      (exp_taylor3_ub (954 / 1000) (2598 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) he161_lb
      ((exp_taylor3_ub (2 * (805 / 1000 : ℝ)) (1000 / 198) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans_eq (by norm_num)) (by norm_num)
    have hlin := log_cosh_two_ge_lin (805 / 1000) u (1846 / 1000) (954 / 1000) (4999 / 1000)
      hu1.le (by norm_num) he161_lb (by norm_num) hg805
    dsimp [C, E]; linarith
  have hS3_lb : 4955 / 10000 * E ^ 3 < S3 := sinh3_lb_of_ge (by norm_num) hE_ge hEinv_pos
    (by norm_num) (inv3 := 9 / 100) (pow3 := 1117 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hC_ub : C < 5202 / 10000 * E ^ 2 := cosh_ub_of_ge (by norm_num) hE_ge hEinv_pos
    (by norm_num) (inv2 := 201 / 1000) (pow2 := 4999 / 1000) (by norm_num) (by norm_num)
    (by norm_num)
  have hC32_ub : C ^ ((3 : ℝ) / 2) < 3752 / 10000 * E ^ 3 :=
    cosh_three_halves_ub hE_pos hC_pos hC_ub (by norm_num) (by norm_num) (by norm_num)
  have hgap2 : 2 * (3752 / 10000) * u * E ^ 3 - 2 * u <
      (4955 / 10000 * (1846 / 1000 * u + -(53203 / 100000))) * E ^ 3 := by
    by_cases h1 : u ≤ 828 / 1000
    · exact exp_cubic_cosh_gap (a := 805 / 1000) (B := 2295 / 1000) (M := 1209 / 100)
        hu1.le h1 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    exact exp_cubic_cosh_gap (a := 828 / 1000) (B := 2345 / 1000) (M := 1290 / 100)
      (by linarith) hu2 hE_pos rfl (by linarith) (by linarith) (by norm_num)
  exact cosh_log_step_of_lin (by linarith) hE_pos (by norm_num) hC32_ub hS3_lb hlog_lin
    (by linarith) hgap2

private lemma exp_u_mul_log_cosh_two_gt_mid2 {u : ℝ} (hu1 : 85 / 100 < u) (hu2 : u ≤ 19 / 20) :
    let E := Real.exp u; let C := (E ^ 2 + E⁻¹ ^ 2) / 2; let S3 := (E ^ 3 - E⁻¹ ^ 3) / 2
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  intro E C S3
  rcases exp_cosh_pos (by linarith : 0 < u) with ⟨_, hE_pos, hEinv_pos, hC_pos⟩
  have h85_lb := exp_taylor3_lb (85 / 100) (23385 / 10000) (by norm_num) (by norm_num)
  have hE_ge : 23385 / 10000 < E := h85_lb.trans_lt (Real.exp_lt_exp.mpr hu1)
  have he170_lb : 54685 / 10000 ≤ Real.exp (2 * (85 / 100 : ℝ)) := by
    rw [show 2 * (85 / 100 : ℝ) = (2 : ℕ) * (85 / 100 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (54685 / 10000 : ℝ) ≤ (23385 / 10000) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h85_lb 2)
  have hlog_lin : 187 / 100 * u + -(5535 / 10000) ≤ Real.log C := by
    have hg85 := log_cosh_lb_of_bounds (t := 2 * (85 / 100 : ℝ)) (g0 := 1036 / 1000)
      (eg := 2824 / 1000) (eb_lo := 54685 / 10000) (negb := 181 / 1000) (by norm_num)
      (exp_taylor3_ub (1036 / 1000) (2824 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) he170_lb
      ((exp_taylor3_ub (2 * (85 / 100 : ℝ)) (1000 / 181) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans_eq (by norm_num)) (by norm_num)
    have hlin := log_cosh_two_ge_lin (85 / 100) u (187 / 100) (1036 / 1000) (54685 / 10000)
      hu1.le (by norm_num) he170_lb (by norm_num) hg85
    dsimp [C, E]; linarith
  have hS3_lb : 496 / 1000 * E ^ 3 < S3 := sinh3_lb_of_ge (by norm_num) hE_ge hEinv_pos
    (by norm_num) (inv3 := 8 / 100) (pow3 := 1278 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hC_ub : C < 517 / 1000 * E ^ 2 := cosh_ub_of_ge (by norm_num) hE_ge hEinv_pos
    (by norm_num) (inv2 := 183 / 1000) (pow2 := 5468 / 1000) (by norm_num) (by norm_num)
    (by norm_num)
  have hC32_ub : C ^ ((3 : ℝ) / 2) < 372 / 1000 * E ^ 3 :=
    cosh_three_halves_ub hE_pos hC_pos hC_ub (by norm_num) (by norm_num) (by norm_num)
  have hgap2 : 2 * (372 / 1000) * u * E ^ 3 - 2 * u <
      (496 / 1000 * (187 / 100 * u + -(5535 / 10000))) * E ^ 3 := by
    by_cases h1 : u ≤ 875 / 1000
    · exact exp_cubic_cosh_gap (a := 85 / 100) (B := 2405 / 1000) (M := 1392 / 100)
        hu1.le h1 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h2 : u ≤ 90 / 100
    · exact exp_cubic_cosh_gap (a := 875 / 1000) (B := 2465 / 1000) (M := 1498 / 100)
        (by linarith) h2 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h3 : u ≤ 925 / 1000
    · exact exp_cubic_cosh_gap (a := 90 / 100) (B := 253 / 100) (M := 1620 / 100)
        (by linarith) h3 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    exact exp_cubic_cosh_gap (a := 925 / 1000) (B := 259 / 100) (M := 1738 / 100)
      (by linarith) hu2 hE_pos rfl (by linarith) (by linarith) (by norm_num)
  exact cosh_log_step_of_lin (by linarith) hE_pos (by norm_num) hC32_ub hS3_lb hlog_lin
    (by linarith) hgap2

private lemma exp_u_mul_log_cosh_two_gt_large {u : ℝ} (hu2 : 19 / 20 < u) :
    let E := Real.exp u; let C := (E ^ 2 + E⁻¹ ^ 2) / 2; let S3 := (E ^ 3 - E⁻¹ ^ 3) / 2
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  intro E C S3
  rcases exp_cosh_pos (by linarith : 0 < u) with ⟨_, hE_pos, hEinv_pos, hC_pos⟩
  have hE_gt : 258 / 100 < E := (exp_taylor3_lb (19 / 20) (258 / 100) (by norm_num)
    (by norm_num)).trans_lt (Real.exp_lt_exp.mpr hu2)
  have hS3_lb : 498 / 1000 * E ^ 3 < S3 := sinh3_lb_of_ge (by norm_num) hE_gt hEinv_pos
    (by norm_num) (inv3 := 59 / 1000) (pow3 := 1717 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hC_ub : C < 512 / 1000 * E ^ 2 := cosh_ub_of_ge (by norm_num) hE_gt hEinv_pos
    (by norm_num) (inv2 := 151 / 1000) (pow2 := 665 / 100) (by norm_num) (by norm_num)
    (by norm_num)
  have hC32_ub : C ^ ((3 : ℝ) / 2) < 367 / 1000 * E ^ 3 :=
    cosh_three_halves_ub hE_pos hC_pos hC_ub (by norm_num) (by norm_num) (by norm_num)
  have hlog_lin : 2 * u + -(7 / 10) ≤ Real.log C := by
    have hexp_lt : Real.exp (2 * u - 7 / 10) < C := by
      have h2 : 2 < Real.exp (7 / 10) := lt_of_lt_of_le (by norm_num)
        (exp_taylor3_lb (7 / 10) (201 / 100) (by norm_num) (by norm_num))
      have hsplit : Real.exp (2 * u - 7 / 10) = E ^ 2 / Real.exp (7 / 10) := by
        dsimp [E]; rw [Real.exp_sub, show 2 * u = (2 : ℕ) * u by norm_num, Real.exp_nat_mul]
      rw [hsplit, div_lt_iff₀ (Real.exp_pos _)]
      dsimp [C]; nlinarith [sq_pos_of_pos hEinv_pos]
    linarith [(Real.lt_log_iff_exp_lt hC_pos).mpr hexp_lt]
  have hE3_pos : 0 < E ^ 3 := pow_pos hE_pos 3
  have hlin_gap : 2 * (367 / 1000) * u * E ^ 3 - 2 * u <
      (498 / 1000 * (2 * u + -(7 / 10))) * E ^ 3 := by
    by_cases h1 : u ≤ 98 / 100
    · exact exp_cubic_cosh_gap (a := 19 / 20) (B := 267 / 100) (M := 1904 / 100)
        hu2.le h1 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h2 : u ≤ 101 / 100
    · exact exp_cubic_cosh_gap (a := 98 / 100) (B := 275 / 100) (M := 2080 / 100)
        (by linarith) h2 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h3 : u ≤ 105 / 100
    · exact exp_cubic_cosh_gap (a := 101 / 100) (B := 287 / 100) (M := 2364 / 100)
        (by linarith) h3 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h4 : u ≤ 111 / 100
    · exact exp_cubic_cosh_gap (a := 105 / 100) (B := 304 / 100) (M := 2810 / 100)
        (by linarith) h4 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h5 : u ≤ 120 / 100
    · exact exp_cubic_cosh_gap (a := 111 / 100) (B := 333 / 100) (M := 3693 / 100)
        (by linarith) h5 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    by_cases h6 : u ≤ 1743 / 1310
    · exact exp_cubic_cosh_gap (a := 120 / 100) (B := 380 / 100) (M := 5488 / 100)
        (by linarith) h6 hE_pos rfl (by linarith) (by linarith) (by norm_num)
    have hmul := mul_pos (by linarith : 0 < 498 / 1000 * (2 * u + -(7 / 10)) -
      2 * (367 / 1000) * u) hE3_pos
    linarith
  exact cosh_log_step_of_lin (by linarith) hE_pos (by norm_num) hC32_ub hS3_lb hlog_lin
    (by linarith) hlin_gap

private lemma exp_u_mul_log_cosh_two_gt {u : ℝ} (hu : 0 < u) :
    let E := Real.exp u; let C := (E ^ 2 + E⁻¹ ^ 2) / 2; let S3 := (E ^ 3 - E⁻¹ ^ 3) / 2
    2 * u * (C ^ ((3 : ℝ) / 2) - 1) < S3 * Real.log C := by
  by_cases hu1 : u ≤ 3 / 4
  · exact exp_u_mul_log_cosh_two_gt_small hu hu1
  by_cases hu2 : u ≤ 805 / 1000
  · exact exp_u_mul_log_cosh_two_gt_mid1a (by linarith) hu2
  by_cases hu3 : u ≤ 85 / 100
  · exact exp_u_mul_log_cosh_two_gt_mid1b (by linarith) hu3
  by_cases hu4 : u ≤ 19 / 20
  · exact exp_u_mul_log_cosh_two_gt_mid2 (by linarith) hu4
  exact exp_u_mul_log_cosh_two_gt_large (by linarith)

private lemma powerLogMean_three_halves_gm_am_lt_one_sq {s : ℝ} (hs : 1 < s) :
    powerLogMean ((3 : ℝ) / 2) s ((1 + s ^ 2) / 2) < powerLogMean ((3 : ℝ) / 2) 1 (s ^ 2) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs3 : 1 < s ^ 3 := one_lt_pow₀ hs (by norm_num)
  have hgm32_lt_am32 : s ^ ((3 : ℝ) / 2) < ((1 + s ^ 2) / 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow hs0.le (by nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]) (by norm_num)
  dsimp [powerLogMean]
  have hlhs_pos : 0 < Real.logMean (s ^ ((3 : ℝ) / 2)) (((1 + s ^ 2) / 2) ^ ((3 : ℝ) / 2)) :=
    Real.logMean_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos (by positivity) _)
  rw [Real.one_rpow]
  suffices hbase : Real.logMean (s ^ ((3 : ℝ) / 2)) (((1 + s ^ 2) / 2) ^ ((3 : ℝ) / 2)) <
      Real.logMean 1 ((s ^ 2) ^ ((3 : ℝ) / 2)) from
    Real.rpow_lt_rpow hlhs_pos.le hbase (by norm_num)
  have hs2_32 : (s ^ 2) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]; norm_num
  rw [hs2_32, Real.logMean_of_ne hgm32_lt_am32.ne, Real.logMean_of_ne hs3.ne, Real.log_one,
    zero_sub, ← Real.rpow_natCast s 3, Real.log_rpow hs0, Nat.cast_ofNat,
    ← neg_div_neg_eq (s ^ ((3 : ℝ) / 2) - _), neg_sub, neg_sub, Real.log_rpow hs0,
    Real.log_rpow (by positivity : 0 < (1 + s ^ 2) / 2), ← mul_sub,
    ← Real.log_div (by positivity) hs0.ne', div_div, ← neg_div_neg_eq (1 - s ^ 3), neg_sub, neg_neg]
  set u : ℝ := Real.log s / 2
  have hu : 0 < u := div_pos (Real.log_pos hs) zero_lt_two
  have hs_exp : s = Real.exp (2 * u) := by
    dsimp [u]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hs0]
  have hcosh_eq : (1 + s ^ 2) / (2 * s) = (Real.exp u ^ 2 + (Real.exp u)⁻¹ ^ 2) / 2 := by
    rw [hs_exp, show 2 * u = (2 : ℕ) * u by norm_num, Real.exp_nat_mul]
    field_simp [(Real.exp_pos u).ne']; ring
  have hs32_exp : s ^ ((3 : ℝ) / 2) = Real.exp u ^ 3 := by
    rw [hs_exp, ← Real.exp_mul, show 2 * u * ((3 : ℝ) / 2) = (3 : ℕ) * u by push_cast; ring,
      Real.exp_nat_mul]
  have hs3_exp : s ^ 3 = Real.exp u ^ 6 := by
    rw [hs_exp, ← Real.exp_nat_mul, show (3 : ℕ) * (2 * u) = (6 : ℕ) * u by push_cast; ring,
      Real.exp_nat_mul]
  rw [hcosh_eq, show 3 * Real.log s = 6 * u by dsimp [u]; ring]
  set E : ℝ := Real.exp u
  set C : ℝ := (E ^ 2 + E⁻¹ ^ 2) / 2
  set S3 : ℝ := (E ^ 3 - E⁻¹ ^ 3) / 2
  rcases exp_cosh_pos hu with ⟨hE_gt1, hE_pos, _, hC_pos⟩
  change 1 < E at hE_gt1; change 0 < E at hE_pos
  have hC_gt1 : 1 < C := by
    dsimp [C]; have hprod : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
    have hsq : 0 < (E - E⁻¹) ^ 2 := sq_pos_of_pos (by linarith [inv_lt_one_of_one_lt₀ hE_gt1])
    nlinarith
  have hlog_C_pos : 0 < Real.log C := Real.log_pos hC_gt1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hnum_lhs : (((1 + s ^ 2) / 2) ^ ((3 : ℝ) / 2) - s ^ ((3 : ℝ) / 2)) =
      E ^ 3 * (C ^ ((3 : ℝ) / 2) - 1) := by
    have hquot : (1 + s ^ 2) / 2 = s * ((1 + s ^ 2) / (2 * s)) := by field_simp [hs0.ne']
    rw [hquot, hcosh_eq]
    change (s * C) ^ ((3 : ℝ) / 2) - s ^ ((3 : ℝ) / 2) = E ^ 3 * (C ^ ((3 : ℝ) / 2) - 1)
    rw [Real.mul_rpow hs0.le hC_pos.le, hs32_exp]; dsimp [E]; ring
  suffices hfin : E ^ 3 * (C ^ ((3 : ℝ) / 2) - 1) * (6 * u) <
      (s ^ (3 : ℝ) - 1) * (((3 : ℝ) / 2) * Real.log C) by simpa only [hnum_lhs] using hfin
  rw [show s ^ (3 : ℝ) = s ^ (3 : ℕ) by norm_num, hs3_exp]
  have hlt : 3 * E ^ 3 * (2 * u * (C ^ ((3 : ℝ) / 2) - 1)) < 3 * E ^ 3 * (S3 * Real.log C) :=
    mul_lt_mul_of_pos_left (exp_u_mul_log_cosh_two_gt hu) (by positivity)
  have hprodE : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
  have hrhs_id : (Real.exp u ^ 6 - 1) * (((3 : ℝ) / 2) * Real.log C) =
      3 * E ^ 3 * (S3 * Real.log C) := by
    change (E ^ 6 - 1) * (3 / 2 * Real.log C) = 3 * E ^ 3 * (((E ^ 3 - E⁻¹ ^ 3) / 2) * Real.log C)
    calc (E ^ 6 - 1) * (3 / 2 * Real.log C) = 3 * E ^ 3 * (((E ^ 3 - E⁻¹ ^ 3) / 2) * Real.log C) +
          3 / 2 * Real.log C * ((E * E⁻¹) ^ 3 - 1) := by ring
      _ = 3 * E ^ 3 * (((E ^ 3 - E⁻¹ ^ 3) / 2) * Real.log C) := by rw [hprodE]; ring
  rw [hrhs_id]
  linarith [show E ^ 3 * (C ^ ((3 : ℝ) / 2) - 1) * (6 * u) =
    3 * E ^ 3 * (2 * u * (C ^ ((3 : ℝ) / 2) - 1)) by ring]

private lemma powerLogMean_three_halves_gm_am_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    powerLogMean ((3 : ℝ) / 2) √(a * b) ((a + b) / 2) < powerLogMean ((3 : ℝ) / 2) a b := by
  wlog hlt : a < b generalizing a b
  · rw [powerLogMean_comm _ a b, mul_comm a b, add_comm a b]
    exact this hb ha hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  set s := √(b / a)
  have hs : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div ha).mpr hlt)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hb_eq : b = a * s ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hb.le ha.le), mul_div_cancel₀ _ ha.ne']
  have hgm_eq : √(a * b) = a * s := by
    rw [hb_eq, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
      Real.sqrt_sq hs0.le]
  have hrhs :
      powerLogMean ((3 : ℝ) / 2) a (a * s ^ 2) = a * powerLogMean ((3 : ℝ) / 2) 1 (s ^ 2) := by
    simpa only [mul_one] using
      powerLogMean_mul_left (by norm_num) ha zero_lt_one (sq_pos_of_pos hs0)
  rw [hb_eq, hrhs, ← hb_eq, hgm_eq, show (a + b) / 2 = a * ((1 + s ^ 2) / 2) by rw [hb_eq]; ring,
    powerLogMean_mul_left (by norm_num) ha hs0 (by positivity)]
  exact mul_lt_mul_of_pos_left (powerLogMean_three_halves_gm_am_lt_one_sq hs) ha
private lemma powerLogMean_three_halves_gm_am_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    powerLogMean ((3 : ℝ) / 2) √(a * b) ((a + b) / 2) ≤ powerLogMean ((3 : ℝ) / 2) a b := by
  rcases eq_or_ne a b with rfl | hne
  · rw [← sq, Real.sqrt_sq ha.le, show (a + a) / 2 = a by ring]
  · exact (powerLogMean_three_halves_gm_am_lt ha hb hne).le
private lemma agm_le_powerLogMean_three_halves {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (NNReal.agm ⟨a, ha.le⟩ ⟨b, hb.le⟩ : ℝ) ≤ powerLogMean ((3 : ℝ) / 2) a b := by
  let a' : ℝ≥0 := ⟨a, ha.le⟩; let b' : ℝ≥0 := ⟨b, hb.le⟩
  let x : ℕ → ℝ := fun k ↦ ((NNReal.agmSequences a' b' k).1 : ℝ)
  let y : ℕ → ℝ := fun k ↦ ((NNReal.agmSequences a' b' k).2 : ℝ)
  have hx_pos : ∀ k : ℕ, 0 < x k := fun k ↦ lt_of_lt_of_le
    (by simp only [NNReal.agmSequences_zero]; exact NNReal.sqrt_pos.mpr (mul_pos ha hb))
    (NNReal.agmSequences_fst_monotone (Nat.zero_le k))
  have hstep : ∀ n : ℕ, x n ≤ powerLogMean ((3 : ℝ) / 2) a b := by
    intro n
    have hanti : powerLogMean ((3 : ℝ) / 2) (x n) (y n) ≤ powerLogMean ((3 : ℝ) / 2) a b := by
      induction n with
      | zero =>
        simp only [x, y, NNReal.agmSequences_zero, coe_nnreal_sqrt]
        exact powerLogMean_three_halves_gm_am_le ha hb
      | succ k ih =>
        refine le_trans ?_ ih
        have hxk : 0 < x k := hx_pos k
        simp only [x, y, NNReal.agmSequences_succ', coe_nnreal_sqrt]
        exact powerLogMean_three_halves_gm_am_le hxk
          (lt_of_lt_of_le hxk (NNReal.agmSequences_fst_le_snd k k))
    refine le_trans ?_ hanti
    have hle : x n ≤ y n := NNReal.agmSequences_fst_le_snd n n
    have hmin := Real.min_le_logMean (Real.rpow_pos_of_pos (hx_pos n) ((3 : ℝ) / 2))
      (Real.rpow_pos_of_pos ((hx_pos n).trans_le hle) ((3 : ℝ) / 2))
    rw [min_eq_left (Real.rpow_le_rpow (hx_pos n).le hle (by norm_num))] at hmin
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hx_pos n).le ((3 : ℝ) / 2)) hmin
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (hx_pos n).le] at hpow
    simpa [powerLogMean] using hpow
  exact le_of_tendsto'
    ((NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_fst_agm) hstep

/-- Borwein–Borwein upper bound (1993, Prop. 2.7): $AG(a, b) < \mathcal{L}_{3/2}(a, b)$. -/
theorem agm_lt_powerLogMean_three_halves_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (NNReal.agm ⟨a, ha.le⟩ ⟨b, hb.le⟩ : ℝ) < powerLogMean ((3 : ℝ) / 2) a b := by
  rw [agm_eq_gm_am_real ha hb]
  exact (agm_le_powerLogMean_three_halves (Real.sqrt_pos.mpr (mul_pos ha hb))
    (by positivity)).trans_lt (powerLogMean_three_halves_gm_am_lt ha hb hne)

/-- Remark 2.9(2) (line 414): for $x \in (0, 1)$, $AG(1, x) < \mathcal{L}_{3/2}(1, x)$. -/
theorem agm_one_lt_powerLogMean {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (NNReal.agm 1 ⟨x, hx.1.le⟩ : ℝ) < powerLogMean ((3 : ℝ) / 2) 1 x :=
  agm_lt_powerLogMean_three_halves_of_ne zero_lt_one hx.1 hx.2.ne.symm

/-- Remark 2.9(2) (line 414): $\mathcal{L}(1, x) < AG(1, x) < \mathcal{L}_{3/2}(1, x)$. -/
theorem logMean_one_lt_agm_lt_powerLogMean {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.logMean 1 x < (NNReal.agm 1 ⟨x, hx.1.le⟩ : ℝ) ∧
      (NNReal.agm 1 ⟨x, hx.1.le⟩ : ℝ) < powerLogMean ((3 : ℝ) / 2) 1 x :=
  ⟨logMean_one_lt_agm hx, agm_one_lt_powerLogMean hx⟩

end Papers.arxiv_2212_09336
