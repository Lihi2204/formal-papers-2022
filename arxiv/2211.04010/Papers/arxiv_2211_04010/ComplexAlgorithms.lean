module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weslley da Silva Pereira, Ali Lotfi, and Julien Langou, "Numerical analysis of Givens rotation",
arXiv:2211.04010 (v1), https://arxiv.org/abs/2211.04010. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.Gamma
public import Papers.arxiv_2211_04010.GivensBasics

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Rounding-Error Analysis of Complex Givens Algorithms (`arXiv:2211.04010v1`, §3.2–3.3)

Formalization of the floating-point worst-case rounding-error analyses in Sections 3.2, 3.3, and
3.3.1 (and Table `\label{tab:comparisonWorstCaseMethods}`) of Weslley da Silva Pereira, Ali Lotfi,
and Julien Langou, *Numerical analysis of Givens rotation* (`arXiv:2211.04010v1`).

All three unscaled `clartg` algorithms are modeled directly in the standard IEEE relative-error
floating-point model $\mathrm{fl}(x \circ y) = (x \circ y)(1 + \delta)$,
$\mathrm{fl}(\sqrt{x}) = \sqrt{x}(1 + \delta)$ with $|\delta| \le u$ on canonical complex inputs
$f, g \in \mathbb{C} \setminus \{0\}$:
- **Common squared norms**:
  $f_2 = (\mathrm{re}(f)^2(1+\delta_1) + \mathrm{im}(f)^2(1+\delta_1'))(1+\delta_3)$
  and $g_2 = (\mathrm{re}(g)^2(1+\delta_2) + \mathrm{im}(g)^2(1+\delta_2'))(1+\delta_4)$,
  with $h_2 = (f_2 + g_2)(1 + \delta_5)$.
- **LAPACK 3.9 (`\label{sec:analysis391}`)**:
  $|\hat{c} - c| / |c| \le \gamma_6$, $|\hat{r} - r| / |r| \le \gamma_6$,
  $|\hat{s} - s| / |s| \le \gamma_{10}$, singular-value error $|\hat{\sigma} - 1| \le \gamma_{10}$,
  and relative backward error $\le \gamma_{16}$.
- **LAPACK 3.10 (Section 3.3)**:
  $p$ has relative error $\le \gamma_6$, $|\hat{c} - c| / |c| \le \gamma_7$,
  $|\hat{r} - r| / |r| \le \gamma_8$, $|\hat{s} - s| / |s| \le \gamma_9$,
  singular-value error $|\hat{\sigma} - 1| \le \gamma_9$, and relative backward error
  $\le \gamma_{17}$.
- **Proposed algorithm (Section 3.3.1)**:
  - Branch 2 ($\mathtt{safmin}\cdot h_2 \le f_2$): $|\hat{c} - c| / |c| \le \gamma_5$,
    $|\hat{r} - r| / |r| \le \gamma_6$, $|\hat{s} - s| / |s| \le \gamma_8$ (when
    $\mathtt{rtmin} < f_2$ and $h_2 < \mathtt{rtmax}$) or $\gamma_9$ (fallback),
    singular-value error $\le \gamma_8$, and relative backward error $\le \gamma_{14}$.
  - Branch 3 ($\mathtt{safmin}\cdot h_2 > f_2$): $h_2 = g_2$ floating-point absorption
    (`proposed_case3_absorption_delta`, `proposed_case3_rnBinade_absorption`), range bounds
    $\sqrt{\mathtt{safmin}} \le \sqrt{f_2 h_2} \le \sqrt{\mathtt{safmax}}$
    (`proposed_case3_sqrt_f2_h2_bounds`) with counterexample
    `exists_proposed_case3_sqrt_f2_h2_gt_sqrt_safmin` to the line 514 typo,
    $d = \sqrt{f_2 h_2 (1 + \delta)}(1 + \delta)$ with relative error $\le \gamma_4$,
    $|\hat{c} - c| / |c| \le \gamma_5$, $|\hat{r} - r| / |r| \le \gamma_6$ (both sub-branches),
    and $|\hat{s} - s| / |s| \le \gamma_7$.
- **Table 1 comparison (`\label{tab:comparisonWorstCaseMethods}`)**:
  strict ordering of the worst-case bounds showing the proposed algorithm improves on both
  LAPACK 3.9 and LAPACK 3.10 across all five error metrics.

## Main declarations

- `Papers.arxiv_2211_04010.flNormSq`, `Papers.arxiv_2211_04010.flNormSq_eq_mul`,
  `Papers.arxiv_2211_04010.flSumNormSq`.
- `Papers.arxiv_2211_04010.lapack39_c_error`,
  `Papers.arxiv_2211_04010.lapack39_r_error`,
  `Papers.arxiv_2211_04010.lapack39_s_error`,
  `Papers.arxiv_2211_04010.lapack39_sigma_and_backward_error`.
- `Papers.arxiv_2211_04010.lapack310_p_error`,
  `Papers.arxiv_2211_04010.lapack310_c_error`,
  `Papers.arxiv_2211_04010.lapack310_r_error`,
  `Papers.arxiv_2211_04010.lapack310_s_error`,
  `Papers.arxiv_2211_04010.lapack310_sigma_and_backward_error`.
- `Papers.arxiv_2211_04010.proposed_case2_c_error`,
  `Papers.arxiv_2211_04010.proposed_case2_r_error`,
  `Papers.arxiv_2211_04010.proposed_case2_s_direct_error`,
  `Papers.arxiv_2211_04010.proposed_case2_s_fallback_error`,
  `Papers.arxiv_2211_04010.proposed_case2_sigma_and_backward_error`.
- `Papers.arxiv_2211_04010.proposed_case3_absorption_delta`,
  `Papers.arxiv_2211_04010.proposed_case3_rnBinade_absorption`,
  `Papers.arxiv_2211_04010.proposed_case3_sqrt_f2_h2_bounds`,
  `Papers.arxiv_2211_04010.exists_proposed_case3_sqrt_f2_h2_gt_sqrt_safmin`,
  `Papers.arxiv_2211_04010.proposed_case3_d_error`,
  `Papers.arxiv_2211_04010.proposed_case3_c_error`,
  `Papers.arxiv_2211_04010.proposed_case3_r_div_c_error`,
  `Papers.arxiv_2211_04010.proposed_case3_r_mul_h2_error`,
  `Papers.arxiv_2211_04010.proposed_case3_s_error`.
- `Papers.arxiv_2211_04010.table1_proposed_strictly_better`.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.04010v1`):
- Section 3.2 (`\label{sec:analysis391}`, lines 395–437): `flNormSq`, `lapack39_c_error`,
  `lapack39_r_error`, `lapack39_s_error`, `lapack39_sigma_and_backward_error`.
- Section 3.3 (lines 438–474): `lapack310_p_error`, `lapack310_c_error`, `lapack310_r_error`,
  `lapack310_s_error`, `lapack310_sigma_and_backward_error`.
- Section 3.3.1 (lines 475–543): `proposed_case2_*`, `proposed_case3_*`,
  `exists_proposed_case3_sqrt_f2_h2_gt_sqrt_safmin`.
- Table 1 (`\label{tab:comparisonWorstCaseMethods}`, lines 544–556):
  `table1_proposed_strictly_better`.
-/

public section

open Matrix FloatingPoint

namespace Papers.arxiv_2211_04010

/-! ### Common floating-point squared-norm primitives and factored error-band algebra -/

section CommonHelpers

/-- Floating-point squared modulus of a complex number `z`:
`flNormSq z δ₁ δ₂ δ₃ = (z.re^2 * (1 + δ₁) + z.im^2 * (1 + δ₂)) * (1 + δ₃)`. -/
def flNormSq (z : ℂ) (δ₁ δ₂ δ₃ : ℝ) : ℝ :=
  (z.re ^ 2 * (1 + δ₁) + z.im ^ 2 * (1 + δ₂)) * (1 + δ₃)

/-- Definitional expansion of `flNormSq`. -/
theorem flNormSq_def (z : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    flNormSq z δ₁ δ₂ δ₃ = (z.re ^ 2 * (1 + δ₁) + z.im ^ 2 * (1 + δ₂)) * (1 + δ₃) := by rfl

/-- Floating-point sum `h₂ = (f₂ + g₂) * (1 + δ₅)` of the two floating-point squared norms. -/
def flSumNormSq (f g : ℂ) (δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ : ℝ) : ℝ :=
  (flNormSq f δ₁ δ₁' δ₃ + flNormSq g δ₂ δ₂' δ₄) * (1 + δ₅)

/-- Definitional expansion of `flSumNormSq`. -/
theorem flSumNormSq_def (f g : ℂ) (δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ : ℝ) :
    flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ =
      (flNormSq f δ₁ δ₁' δ₃ + flNormSq g δ₂ δ₂' δ₄) * (1 + δ₅) := by rfl

private lemma re_sq_add_im_sq_eq_norm_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Weighted-average collapsing lemma: for `z ≠ 0` and `|δ₁|, |δ₂| ≤ u`, there exists `|δ'| ≤ u`
such that `flNormSq z δ₁ δ₂ δ₃ = ‖z‖^2 * (1 + δ') * (1 + δ₃)`. -/
theorem flNormSq_eq_mul {u δ₁ δ₂ δ₃ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) :
    ∃ δ' : ℝ, |δ'| ≤ u ∧ flNormSq z δ₁ δ₂ δ₃ = ‖z‖ ^ 2 * (1 + δ') * (1 + δ₃) := by
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hsum : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := re_sq_add_im_sq_eq_norm_sq z
  refine ⟨(z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂) / ‖z‖ ^ 2, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
    calc |z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂|
        ≤ |z.re ^ 2 * δ₁| + |z.im ^ 2 * δ₂| := abs_add_le _ _
      _ = z.re ^ 2 * |δ₁| + z.im ^ 2 * |δ₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg z.re), abs_of_nonneg (sq_nonneg z.im)]
      _ ≤ z.re ^ 2 * u + z.im ^ 2 * u := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg z.re)
          have := mul_le_mul_of_nonneg_left h2 (sq_nonneg z.im)
          linarith
      _ = u * ‖z‖ ^ 2 := by rw [← hsum]; ring
  · rw [flNormSq_def]
    have hmul : (z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂) / ‖z‖ ^ 2 * ‖z‖ ^ 2 =
        z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂ := div_mul_cancel₀ _ hnorm_pos.ne'
    have hinner : z.re ^ 2 * (1 + δ₁) + z.im ^ 2 * (1 + δ₂) =
        ‖z‖ ^ 2 * (1 + (z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂) / ‖z‖ ^ 2) := by
      have : ‖z‖ ^ 2 * ((z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂) / ‖z‖ ^ 2) =
          z.re ^ 2 * δ₁ + z.im ^ 2 * δ₂ := by rw [mul_comm]; exact hmul
      linarith
    rw [hinner]

/-- Compact error-band predicate: `InBand u k x` means `(1 - u)^k ≤ x ∧ x ≤ (1 - u)⁻¹^k`. -/
private def InBand (u : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  (1 - u) ^ k ≤ x ∧ x ≤ (1 - u)⁻¹ ^ k

private lemma one_add_le_inv_one_sub {u : ℝ} (hu1 : u < 1) : 1 + u ≤ (1 - u)⁻¹ := by
  have hmu : 0 < 1 - u := sub_pos.mpr hu1
  rw [inv_eq_one_div, le_div_iff₀ hmu]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith

private lemma one_sub_le_inv_one_add {u : ℝ} (hu : 0 ≤ u) : 1 - u ≤ (1 + u)⁻¹ := by
  have hpu : 0 < 1 + u := by linarith
  rw [inv_eq_one_div, le_div_iff₀ hpu]; nlinarith

private lemma inBand_pos {u x : ℝ} {k : ℕ} (hu1 : u < 1) (hx : InBand u k x) : 0 < x :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hu1) k) hx.1

private lemma inBand_one {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (k : ℕ) : InBand u k 1 :=
  ⟨pow_le_one₀ (sub_pos.mpr hu1).le (by linarith),
   one_le_pow₀ ((one_le_inv₀ (sub_pos.mpr hu1)).mpr (by linarith))⟩

private lemma inBand_mono {u x : ℝ} {m n : ℕ} (hu : 0 ≤ u) (hu1 : u < 1) (hmn : m ≤ n)
    (hx : InBand u m x) : InBand u n x :=
  ⟨le_trans (pow_le_pow_of_le_one (sub_pos.mpr hu1).le (by linarith) hmn) hx.1,
   le_trans hx.2 (pow_le_pow_right₀ ((one_le_inv₀ (sub_pos.mpr hu1)).mpr (by linarith)) hmn)⟩

private lemma inBand_factor {u δ : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) : InBand u 1 (1 + δ) := by
  have hd := abs_le.mp hδ
  refine ⟨by rw [pow_one]; linarith [hd.1], ?_⟩
  rw [pow_one]
  exact le_trans (by linarith [hd.2] : 1 + δ ≤ 1 + u) (one_add_le_inv_one_sub hu1)

private lemma inBand_inv {u x : ℝ} {k : ℕ} (hu1 : u < 1) (hx : InBand u k x) :
    InBand u k x⁻¹ := by
  have hmu : 0 < 1 - u := sub_pos.mpr hu1
  have hxpos : 0 < x := inBand_pos hu1 hx
  constructor
  · calc (1 - u) ^ k = ((1 - u)⁻¹ ^ k)⁻¹ := by rw [inv_pow, inv_inv]
      _ ≤ x⁻¹ := inv_anti₀ hxpos hx.2
  · calc x⁻¹ ≤ ((1 - u) ^ k)⁻¹ := inv_anti₀ (pow_pos hmu k) hx.1
      _ = (1 - u)⁻¹ ^ k := (inv_pow (1 - u) k).symm

private lemma inBand_mul {u x y : ℝ} {a b : ℕ} (hu1 : u < 1)
    (hx : InBand u a x) (hy : InBand u b y) : InBand u (a + b) (x * y) := by
  have hmu : 0 < 1 - u := sub_pos.mpr hu1
  constructor
  · rw [pow_add]
    exact mul_le_mul hx.1 hy.1 (pow_nonneg hmu.le b) (inBand_pos hu1 hx).le
  · rw [pow_add]
    exact mul_le_mul hx.2 hy.2 (inBand_pos hu1 hy).le (pow_nonneg (inv_nonneg.mpr hmu.le) a)

private lemma inBand_div {u x y : ℝ} {a b : ℕ} (hu1 : u < 1)
    (hx : InBand u a x) (hy : InBand u b y) : InBand u (a + b) (x / y) := by
  rw [div_eq_mul_inv]; exact inBand_mul hu1 hx (inBand_inv hu1 hy)

private lemma inBand_sqrt {u x : ℝ} {k : ℕ} (hu1 : u < 1) (hx : InBand u (2 * k) x) :
    InBand u k (Real.sqrt x) := by
  have hmu : 0 ≤ 1 - u := (sub_pos.mpr hu1).le
  have hlo : ((1 - u) ^ k) ^ 2 ≤ x := by rw [← pow_mul, mul_comm]; exact hx.1
  have hhi : x ≤ ((1 - u)⁻¹ ^ k) ^ 2 := by rw [← pow_mul, mul_comm]; exact hx.2
  exact ⟨Real.le_sqrt_of_sq_le hlo,
    (Real.sqrt_le_iff).mpr ⟨pow_nonneg (inv_nonneg.mpr hmu) k, hhi⟩⟩

private lemma inBand_weighted_add {u A B a b : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (ha : InBand u k a) (hb : InBand u k b) :
    InBand u k ((A * a + B * b) / (A + B)) := by
  constructor
  · rw [le_div_iff₀ hAB]
    have h1 := mul_le_mul_of_nonneg_left ha.1 hA
    have h2 := mul_le_mul_of_nonneg_left hb.1 hB
    linarith
  · rw [div_le_iff₀ hAB]
    have h1 := mul_le_mul_of_nonneg_left ha.2 hA
    have h2 := mul_le_mul_of_nonneg_left hb.2 hB
    linarith

private lemma inBand_thetaProd {u θ : ℝ} {n : ℕ} (hu1 : u < 1)
    (h : IsThetaProd u n θ) : InBand u n (1 + θ) := by
  rw [isThetaProd_iff] at h
  rcases h with ⟨δ, ρ, hδ, heq⟩
  rw [heq]
  have hmu : 0 < 1 - u := sub_pos.mpr hu1
  have hfac : ∀ i : Fin n,
      InBand u 1 (if ρ i then 1 + δ i else (1 + δ i)⁻¹) := fun i ↦ by
    cases ρ i
    · simpa using inBand_inv hu1 (inBand_factor hu1 (hδ i))
    · simpa using inBand_factor hu1 (hδ i)
  constructor
  · calc (1 - u) ^ n = ∏ _i : Fin n, (1 - u) := by simp
      _ ≤ ∏ i : Fin n, (if ρ i then 1 + δ i else (1 + δ i)⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hmu.le) fun i _ ↦ by simpa using (hfac i).1
  · calc ∏ i : Fin n, (if ρ i then 1 + δ i else (1 + δ i)⁻¹)
        ≤ ∏ _i : Fin n, (1 - u)⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ ↦ (inBand_pos hu1 (hfac i)).le)
            fun i _ ↦ by simpa using (hfac i).2
      _ = (1 - u)⁻¹ ^ n := by simp

private lemma inBand_flNormSq {u δ₁ δ₂ δ₃ : ℝ} {z : ℂ} (hu1 : u < 1) (hz : z ≠ 0)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u) :
    InBand u 2 (flNormSq z δ₁ δ₂ δ₃ / ‖z‖ ^ 2) := by
  rcases flNormSq_eq_mul hz h1 h2 with ⟨δ', hδ', heq⟩
  have hzn : ‖z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne'
  have hsimp : flNormSq z δ₁ δ₂ δ₃ / ‖z‖ ^ 2 = (1 + δ') * (1 + δ₃) := by
    rw [heq]; field_simp [hzn]
  rw [hsimp]
  exact inBand_mul hu1 (inBand_factor hu1 hδ') (inBand_factor hu1 h3)

private lemma flNormSq_pos {u δ₁ δ₂ δ₃ : ℝ} {z : ℂ} (hu1 : u < 1) (hz : z ≠ 0)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |δ₃| ≤ u) :
    0 < flNormSq z δ₁ δ₂ δ₃ :=
  (div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp
    (inBand_pos hu1 (inBand_flNormSq hu1 hz h1 h2 h3))

private lemma inBand_flSumNormSq {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ : ℝ} {f g : ℂ}
    (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u) :
    InBand u 3 (flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ / (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
  have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hfb := inBand_flNormSq hu1 hf h1 h1' h3
  have hgb := inBand_flNormSq hu1 hg h2 h2' h4
  have hsum := inBand_weighted_add hfn.le hgn.le (add_pos hfn hgn) hfb hgb
  have hmul := inBand_mul hu1 hsum (inBand_factor hu1 h5)
  have heq : (‖f‖ ^ 2 * (flNormSq f δ₁ δ₁' δ₃ / ‖f‖ ^ 2) +
        ‖g‖ ^ 2 * (flNormSq g δ₂ δ₂' δ₄ / ‖g‖ ^ 2)) / (‖f‖ ^ 2 + ‖g‖ ^ 2) * (1 + δ₅) =
      flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ / (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
    rw [flSumNormSq_def, mul_div_cancel₀ _ hfn.ne', mul_div_cancel₀ _ hgn.ne', div_mul_eq_mul_div]
  rwa [heq] at hmul

private lemma inBand_one_add_ratio {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) :
    InBand u 4 ((1 + flNormSq g δ₂ δ₂' δ₄ / flNormSq f δ₁ δ₁' δ₃) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2)) := by
  have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hfb := inBand_flNormSq hu1 hf h1 h1' h3
  have hgb := inBand_flNormSq hu1 hg h2 h2' h4
  have hrat := inBand_div hu1 hgb hfb
  have hsum := inBand_weighted_add zero_le_one (div_nonneg hgn.le hfn.le)
    (by positivity : 0 < 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) (inBand_one hu hu1 4) hrat
  have hf₂_pos : 0 < flNormSq f δ₁ δ₁' δ₃ := by
    have := inBand_pos hu1 hfb; exact (div_pos_iff_of_pos_right hfn).mp this
  have heq : (1 * 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2 *
        (flNormSq g δ₂ δ₂' δ₄ / ‖g‖ ^ 2 / (flNormSq f δ₁ δ₁' δ₃ / ‖f‖ ^ 2))) /
        (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) =
      (1 + flNormSq g δ₂ δ₂' δ₄ / flNormSq f δ₁ δ₁' δ₃) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
    field_simp [hfn.ne', hgn.ne', hf₂_pos.ne']
  rwa [heq] at hsum

private lemma inBand_one_add_ratio_mul {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δq : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (hq : |δq| ≤ u) :
    InBand u 5 ((1 + flNormSq g δ₂ δ₂' δ₄ / flNormSq f δ₁ δ₁' δ₃ * (1 + δq)) /
      (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2)) := by
  have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hfb := inBand_flNormSq hu1 hf h1 h1' h3
  have hgb := inBand_flNormSq hu1 hg h2 h2' h4
  have hrat := inBand_mul hu1 (inBand_div hu1 hgb hfb) (inBand_factor hu1 hq)
  have hsum := inBand_weighted_add zero_le_one (div_nonneg hgn.le hfn.le)
    (by positivity : 0 < 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) (inBand_one hu hu1 5) hrat
  have hf₂_pos : 0 < flNormSq f δ₁ δ₁' δ₃ := by
    have := inBand_pos hu1 hfb; exact (div_pos_iff_of_pos_right hfn).mp this
  have heq : (1 * 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2 *
        (flNormSq g δ₂ δ₂' δ₄ / ‖g‖ ^ 2 / (flNormSq f δ₁ δ₁' δ₃ / ‖f‖ ^ 2) * (1 + δq))) /
        (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) =
      (1 + flNormSq g δ₂ δ₂' δ₄ / flNormSq f δ₁ δ₁' δ₃ * (1 + δq)) /
        (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
    field_simp [hfn.ne', hgn.ne', hf₂_pos.ne']
  rwa [heq] at hsum

private lemma inBand_abs_sub_one_le {u r : ℝ} {k : ℕ} (hku : (k : ℝ) * u < 1)
    (hr : InBand u k r) : |r - 1| ≤ highamGamma u k := by
  cases k with
  | zero =>
    have h1 : r = 1 := le_antisymm (by simpa using hr.2) (by simpa using hr.1)
    simp [h1]
  | succ m =>
    set n := m + 1
    have hu1 : u < 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hbern : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
      clear hr hku
      induction n with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : (1 - (j : ℝ) * u) * (1 - u) ≤ (1 - u) ^ j * (1 - u) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have h2 : 1 - ((j : ℝ) + 1) * u ≤ (1 - (j : ℝ) * u) * (1 - u) := by
          have : 0 ≤ (j : ℝ) * u ^ 2 := by positivity
          nlinarith
        linarith
    have hdenom : 0 < 1 - (n : ℝ) * u := sub_pos.mpr hku
    have hhi : r ≤ 1 + highamGamma u n := by
      rw [one_add_highamGamma hku.ne, one_div]
      calc r ≤ (1 - u)⁻¹ ^ n := hr.2
        _ = ((1 - u) ^ n)⁻¹ := inv_pow (1 - u) n
        _ ≤ (1 - (n : ℝ) * u)⁻¹ := inv_anti₀ hdenom hbern
    have hlo : 1 - highamGamma u n ≤ r := by
      have hnu_le : (n : ℝ) * u ≤ highamGamma u n := by
        rw [highamGamma_def, le_div_iff₀ hdenom]
        have : 0 ≤ ((n : ℝ) * u) ^ 2 := sq_nonneg _
        nlinarith
      linarith [hr.1]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma complexGivens_nonzero_formulas {f g : ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    complexGivensCos f g = 1 / Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) ∧
      complexGivensR f g = f * (Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) : ℂ) ∧
      complexGivensSin f g = star g * f / ((‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℝ) : ℂ) := by
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hpos : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 := by positivity
  have hsqrt_eq : Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) =
      ‖f‖ * Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
    have hfact : ‖f‖ ^ 2 + ‖g‖ ^ 2 = ‖f‖ ^ 2 * (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
      field_simp [hfn.ne']
    rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfn.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [complexGivensCos_def, ite_eq_right hg, ite_eq_right hf, hsqrt_eq,
      div_mul_eq_div_div, div_self hfn.ne']
  · rw [complexGivensR_def, ite_eq_right hg, ite_eq_right hf, hsqrt_eq, Complex.ofReal_mul,
      ← mul_assoc, complexSign_mul_norm]
  · rw [complexGivensSin_def, ite_eq_right hg, ite_eq_right hf, complexSign_def, ite_eq_right hf,
      Complex.ofReal_mul]
    ring

private lemma inBand_f2_h2_mul {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm : ℝ} {f g : ℂ}
    (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u) (hm : |δm| ≤ u) :
    InBand u 3 (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) /
      Real.sqrt (flNormSq f δ₁ δ₁' δ₃ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δm))) := by
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hpos : 0 < ‖f‖ ^ 2 + ‖g‖ ^ 2 := by positivity
  have hfb := inBand_flNormSq hu1 hf h1 h1' h3
  have hhb := inBand_flSumNormSq hu1 hf hg h1 h1' h3 h2 h2' h4 h5
  have hprod := inBand_mul hu1 (inBand_mul hu1 hfb hhb) (inBand_factor hu1 hm)
  have hinv := inBand_inv hu1 hprod
  have hsq : InBand u 3 (Real.sqrt
      ((flNormSq f δ₁ δ₁' δ₃ / ‖f‖ ^ 2 *
        (flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ / (‖f‖ ^ 2 + ‖g‖ ^ 2)) * (1 + δm))⁻¹)) :=
    inBand_sqrt hu1 hinv
  have hD_pos : 0 < ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := mul_pos hfn (Real.sqrt_pos.mpr hpos)
  have hD_sq : (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) ^ 2 = ‖f‖ ^ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
  have heq : Real.sqrt
      ((flNormSq f δ₁ δ₁' δ₃ / ‖f‖ ^ 2 *
        (flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ / (‖f‖ ^ 2 + ‖g‖ ^ 2)) * (1 + δm))⁻¹) =
      ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) /
        Real.sqrt (flNormSq f δ₁ δ₁' δ₃ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δm)) := by
    have hinner :
        (flNormSq f δ₁ δ₁' δ₃ / ‖f‖ ^ 2 *
          (flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ / (‖f‖ ^ 2 + ‖g‖ ^ 2)) * (1 + δm))⁻¹ =
        (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) ^ 2 /
          (flNormSq f δ₁ δ₁' δ₃ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δm)) := by
      rw [hD_sq]
      field_simp [hfn.ne', hpos.ne']
    rw [hinner, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hD_pos.le]
  rwa [heq] at hsq

private lemma complexGivens_sigma_backward_helper {u c_hat θc θs θr : ℝ} {f g s_hat r_hat : ℂ}
    {a b d : ℕ} (hu : 0 ≤ u) (hmu : ((max a b : ℕ) : ℝ) * u ≤ 1 / 2)
    (hmd : ((max a b + d : ℕ) : ℝ) * u < 1)
    (hc : c_hat = complexGivensCos f g * (1 + θc))
    (hs : s_hat = complexGivensSin f g * ((1 + θs : ℝ) : ℂ))
    (hr : r_hat = complexGivensR f g * ((1 + θr : ℝ) : ℂ))
    (hθc : |θc| ≤ highamGamma u a) (hθs : |θs| ≤ highamGamma u b)
    (hθr : |θr| ≤ highamGamma u d) :
    |givensSigma c_hat s_hat - 1| ≤ highamGamma u ((max a b : ℕ) : ℝ) ∧
      (let v := (givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]
      Real.sqrt (‖v 0 - f‖ ^ 2 + ‖v 1 - g‖ ^ 2) ≤
        highamGamma u (max a b + d : ℕ) * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
  have hQ_u := complexGivensMatrix_mem_unitaryGroup f g
  have hQ_mul := complexGivensMatrix_mulVec f g
  have hinv : (complexGivensMatrix f g)ᴴ *ᵥ ![complexGivensR f g, 0] = ![f, g] := by
    have h1 : (complexGivensMatrix f g)ᴴ * complexGivensMatrix f g = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hQ_u
    rw [← hQ_mul, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hcr : (complexGivensCos f g : ℂ) * complexGivensR f g = f := by
    have h0 := congr_fun hinv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexGivensMatrix_def,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal] using h0
  have hsr : star (complexGivensSin f g) * complexGivensR f g = g := by
    have h1 := congr_fun hinv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexGivensMatrix_def,
      Matrix.conjTranspose_apply] using h1
  exact ⟨givens2x2_sigma_error hu hmu (complexGivensCos_sq_add_norm_sin_sq f g) hc hs hθc hθs,
    givens2x2_backward_error_norm hu hmd hcr hsr hc hs hr hθc hθs hθr⟩

private lemma ofReal_mul_comm_helper (z : ℂ) (a b : ℝ) :
    z * ((a * b : ℝ) : ℂ) = z * (a : ℂ) * (b : ℂ) := by
  push_cast; ring

private lemma complexGivensR_div_cos {f g : ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    f / (complexGivensCos f g : ℂ) = complexGivensR f g := by
  obtain ⟨hc, hr, _⟩ := complexGivens_nonzero_formulas hf hg
  rw [hc, hr, Complex.ofReal_div, Complex.ofReal_one, div_eq_mul_inv, inv_div, div_one]

private lemma r_div_c_error_of_inBand {u c_hat rc δr : ℝ} {f g : ℂ} {k m : ℕ}
    (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) (hkm : k + 1 ≤ m) (hf : f ≠ 0) (hg : g ≠ 0)
    (hr : |δr| ≤ u) (hrc : InBand u k rc) (hc_eq : c_hat = complexGivensCos f g * rc) :
    ∃ θ : ℝ, |θ| ≤ highamGamma u m ∧
      f / (c_hat : ℂ) * ((1 + δr : ℝ) : ℂ) = complexGivensR f g * ((1 + θ : ℝ) : ℂ) := by
  have hu1 : u < 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hband := inBand_mono hu hu1 hkm
    (inBand_mul hu1 (inBand_inv hu1 hrc) (inBand_factor hu1 hr))
  refine ⟨rc⁻¹ * (1 + δr) - 1, inBand_abs_sub_one_le hmu hband, ?_⟩
  rw [add_sub_cancel, hc_eq, Complex.ofReal_mul, ← div_div, complexGivensR_div_cos hf hg,
    ofReal_mul_comm_helper]
  push_cast; ring

private lemma flNormSq_ratio_facts {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let g₂ := flNormSq g δ₂ δ₂' δ₄
    0 < f₂ ∧ 0 < g₂ ∧ 0 < 1 + δ₅ ∧ 0 < 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2 ∧
      InBand u 4 ((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2)) :=
  ⟨flNormSq_pos hu1 hf h1 h1' h3, flNormSq_pos hu1 hg h2 h2' h4,
   inBand_pos hu1 (inBand_factor hu1 h5), by positivity,
   inBand_one_add_ratio hu hu1 hf hg h1 h1' h3 h2 h2' h4⟩

private lemma sqrt_f2_div_h2_band {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δdiv δsq : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hdiv : |δdiv| ≤ u) (hsq : |δsq| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    ∃ rc : ℝ, InBand u 4 rc ∧
      Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq) = complexGivensCos f g * rc := by
  obtain ⟨hf₂_pos, hg₂_pos, h5_pos, hS_pos, h4b⟩ :=
    flNormSq_ratio_facts hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  have h6b := inBand_mul hu1 (inBand_div hu1 (inBand_inv hu1 h4b) (inBand_factor hu1 h5))
    (inBand_factor hu1 hdiv)
  have h3s := inBand_sqrt (k := 3) hu1 h6b
  set R := ((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2))⁻¹ / (1 + δ₅) * (1 + δdiv)
  refine ⟨Real.sqrt R * (1 + δsq), inBand_mul hu1 h3s (inBand_factor hu1 hsq), ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).1]
  have hR_eq : f₂ / flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δdiv) =
      R / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
    simp only [R, flSumNormSq_def]
    have hsum_eq : flNormSq f δ₁ δ₁' δ₃ + flNormSq g δ₂ δ₂' δ₄ = f₂ + g₂ := rfl
    rw [hsum_eq]
    field_simp [hf₂_pos.ne', h5_pos.ne', hS_pos.ne', (add_pos hf₂_pos hg₂_pos).ne']
  rw [hR_eq, Real.sqrt_div (inBand_pos hu1 h6b).le]
  ring

private lemma f2_div_sqrt_f2_h2_band {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    ∃ rc : ℝ, InBand u 5 rc ∧
      f₂ / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)) * (1 + δdiv) =
        complexGivensCos f g * rc := by
  obtain ⟨hf₂_pos, hg₂_pos, h5_pos, hS_pos, h4b⟩ :=
    flNormSq_ratio_facts hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  have hm_pos : 0 < 1 + δm := inBand_pos hu1 (inBand_factor hu1 hm)
  have h6b := inBand_mul hu1 (inBand_mul hu1 h4b (inBand_factor hu1 h5)) (inBand_factor hu1 hm)
  have h3s := inBand_sqrt hu1 (inBand_inv hu1 (by simpa using h6b : InBand u (2 * 3) _))
  set ratio := Real.sqrt (((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δ₅) * (1 + δm))⁻¹) *
    (1 + δdiv) / (1 + δsq)
  refine ⟨ratio, inBand_div hu1 (inBand_mul hu1 h3s (inBand_factor hu1 hdiv))
    (inBand_factor hu1 hsq), ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).1]
  have hin_pos : 0 < (1 + g₂ / f₂) * (1 + δ₅) * (1 + δm) := by positivity
  have hfh_eq : f₂ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δm) =
      f₂ ^ 2 * ((1 + g₂ / f₂) * (1 + δ₅) * (1 + δm)) := by
    simp only [flSumNormSq_def]
    field_simp [hf₂_pos.ne']
    ring
  have hsqrt_fh : Real.sqrt (f₂ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δm)) =
      f₂ * Real.sqrt ((1 + g₂ / f₂) * (1 + δ₅) * (1 + δm)) := by
    rw [hfh_eq, Real.sqrt_mul (sq_nonneg f₂), Real.sqrt_sq hf₂_pos.le]
  have hsqrt_id :
      Real.sqrt (((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δ₅) * (1 + δm))⁻¹) =
        Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) /
          Real.sqrt ((1 + g₂ / f₂) * (1 + δ₅) * (1 + δm)) := by
    have hrew : ((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δ₅) * (1 + δm))⁻¹ =
        (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) / ((1 + g₂ / f₂) * (1 + δ₅) * (1 + δm)) := by
      field_simp [hS_pos.ne', hin_pos.ne']
    rw [hrew, Real.sqrt_div hS_pos.le]
  have hsq_ne : 1 + δsq ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 hsq)).ne'
  simp only [ratio]
  rw [hsqrt_fh, hsqrt_id]
  field_simp [hf₂_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hin_pos).ne', hsq_ne]

private lemma h2_div_sqrt_f2_h2_band {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq θ₂ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hθ₂ : IsThetaProd u 2 θ₂) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    ∃ rr : ℝ, InBand u 6 rr ∧
      f * ((h₂ / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)) * (1 + θ₂) : ℝ) : ℂ) =
        complexGivensR f g * ((rr : ℝ) : ℂ) := by
  obtain ⟨hf₂_pos, hg₂_pos, h5_pos, hS_pos, h4b⟩ :=
    flNormSq_ratio_facts hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hm_pos : 0 < 1 + δm := inBand_pos hu1 (inBand_factor hu1 hm)
  have hh₂_pos : 0 < h₂ := mul_pos (add_pos hf₂_pos hg₂_pos) h5_pos
  have h6b := inBand_div hu1 (inBand_mul hu1 h4b (inBand_factor hu1 h5)) (inBand_factor hu1 hm)
  have h3s := inBand_sqrt hu1 (by simpa using h6b : InBand u (2 * 3) _)
  set ratio := Real.sqrt ((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δ₅) / (1 + δm)) /
    (1 + δsq) * (1 + θ₂)
  refine ⟨ratio, inBand_mul hu1 (inBand_div hu1 h3s (inBand_factor hu1 hsq))
    (inBand_thetaProd hu1 hθ₂), ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.1,
    ← ofReal_mul_comm_helper f (Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2)) ratio]
  congr 2
  have hdiv_id : h₂ / Real.sqrt (f₂ * h₂ * (1 + δm)) =
      Real.sqrt ((1 + g₂ / f₂) * (1 + δ₅) / (1 + δm)) := by
    have h1 : h₂ ^ 2 / (f₂ * h₂ * (1 + δm)) = (1 + g₂ / f₂) * (1 + δ₅) / (1 + δm) := by
      simp only [h₂, flSumNormSq_def]
      field_simp [hf₂_pos.ne', hh₂_pos.ne', hm_pos.ne', (add_pos hf₂_pos hg₂_pos).ne', h5_pos.ne']
      ring
    rw [← h1, Real.sqrt_div (sq_nonneg h₂), Real.sqrt_sq hh₂_pos.le]
  have hsqrt_id :
      Real.sqrt ((1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δ₅) / (1 + δm)) =
        Real.sqrt ((1 + g₂ / f₂) * (1 + δ₅) / (1 + δm)) /
          Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
    have hin_pos : 0 < (1 + g₂ / f₂) * (1 + δ₅) / (1 + δm) := by positivity
    rw [show (1 + g₂ / f₂) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δ₅) / (1 + δm) =
        ((1 + g₂ / f₂) * (1 + δ₅) / (1 + δm)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) by ring,
      Real.sqrt_div hin_pos.le]
  have hsq_ne : 1 + δsq ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 hsq)).ne'
  have hden : Real.sqrt (f₂ * h₂ * (1 + δm)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos hf₂_pos hh₂_pos) hm_pos)).ne'
  simp only [ratio]
  rw [hsqrt_id, ← hdiv_id]
  field_simp [hden, hsq_ne, (Real.sqrt_pos.mpr hS_pos).ne']

end CommonHelpers

/-! ### Section 3.2: LAPACK 3.9 `clartg` worst-case analysis -/

section Lapack39

/-- **LAPACK 3.9 `clartg` cosine error bound** (`\label{sec:analysis391}`):
for nonzero `f, g : ℂ`, `0 ≤ u`, `6 * u < 1`, and relative rounding errors `|δ_i| ≤ u`,
the LAPACK 3.9 formula satisfies `c_hat = complexGivensCos f g * (1 + θ)` with `|θ| ≤ γ_6(u)`. -/
theorem lapack39_c_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δq δa δsq δdiv : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu6 : 6 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u)
    (hq : |δq| ≤ u) (ha : |δa| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let g₂ := flNormSq g δ₂ δ₂' δ₄
    let c_hat := (1 + δdiv) / (Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) * (1 + δsq))
    ∃ θ : ℝ, |θ| ≤ highamGamma u 6 ∧ c_hat = complexGivensCos f g * (1 + θ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  have h5 := inBand_one_add_ratio_mul hu hu1 hf hg h1 h1' h3 h2 h2' h4 hq
  have h6 := inBand_mul hu1 h5 (inBand_factor hu1 ha)
  have h3s := inBand_sqrt hu1 (inBand_inv hu1 (by simpa using h6 : InBand u (2 * 3) _))
  have hband := inBand_mono hu hu1 (by omega : 3 + 1 + 1 ≤ 6)
    (inBand_div hu1 (inBand_mul hu1 h3s (inBand_factor hu1 hdiv)) (inBand_factor hu1 hsq))
  set ratio := Real.sqrt (((1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa))⁻¹) *
    (1 + δdiv) / (1 + δsq)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu6 hband, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).1, add_sub_cancel]
  have hS_pos : 0 < 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2 := by positivity
  have hin_pos : 0 < (1 + g₂ / f₂ * (1 + δq)) * (1 + δa) := by
    have := inBand_pos hu1 h6
    have heq : (1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa) =
        (1 + g₂ / f₂ * (1 + δq)) * (1 + δa) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by ring
    rw [heq] at this; exact (div_pos_iff_of_pos_right hS_pos).mp this
  have hsqrt_id :
      Real.sqrt (((1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa))⁻¹) =
        Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) / Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) := by
    have hrew : ((1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa))⁻¹ =
        (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) / ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) := by
      field_simp [hS_pos.ne', hin_pos.ne']
    rw [hrew, Real.sqrt_div hS_pos.le]
  simp only [ratio]
  rw [hsqrt_id]
  have hsq_ne : 1 + δsq ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 hsq)).ne'
  field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hin_pos).ne', hsq_ne]

/-- **LAPACK 3.9 `clartg` radius error bound** (`\label{sec:analysis391}`):
`r_hat = f * (√((1 + g₂/f₂ * (1+δq)) * (1+δa)) * (1+δsq) * (1+δm))` satisfies
`r_hat = complexGivensR f g * (1 + θ)` with `|θ| ≤ γ_6(u)`. -/
theorem lapack39_r_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δq δa δsq δm : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu6 : 6 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u)
    (hq : |δq| ≤ u) (ha : |δa| ≤ u) (hsq : |δsq| ≤ u) (hm : |δm| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let g₂ := flNormSq g δ₂ δ₂' δ₄
    let r_hat : ℂ := f * ((Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) *
      (1 + δsq) * (1 + δm) : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 6 ∧ r_hat = complexGivensR f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  have h5 := inBand_one_add_ratio_mul hu hu1 hf hg h1 h1' h3 h2 h2' h4 hq
  have h6 := inBand_mul hu1 h5 (inBand_factor hu1 ha)
  have h3s := inBand_sqrt hu1 (by simpa using h6 : InBand u (2 * 3) _)
  have hband := inBand_mono hu hu1 (by omega : 3 + 1 + 1 ≤ 6)
    (inBand_mul hu1 (inBand_mul hu1 h3s (inBand_factor hu1 hsq)) (inBand_factor hu1 hm))
  set ratio := Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa)) *
    (1 + δsq) * (1 + δm)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu6 hband, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.1, add_sub_cancel,
    ← ofReal_mul_comm_helper f (Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2)) ratio]
  congr 2
  have hS_pos : 0 < 1 + ‖g‖ ^ 2 / ‖f‖ ^ 2 := by positivity
  have hin_pos : 0 < (1 + g₂ / f₂ * (1 + δq)) * (1 + δa) := by
    have := inBand_pos hu1 h6
    have heq : (1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa) =
        (1 + g₂ / f₂ * (1 + δq)) * (1 + δa) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by ring
    rw [heq] at this; exact (div_pos_iff_of_pos_right hS_pos).mp this
  have hsqrt_id :
      Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa)) =
        Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) / Real.sqrt (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) := by
    rw [show (1 + g₂ / f₂ * (1 + δq)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) * (1 + δa) =
        ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) / (1 + ‖g‖ ^ 2 / ‖f‖ ^ 2) by ring,
      Real.sqrt_div hin_pos.le]
  simp only [ratio]
  rw [hsqrt_id]
  field_simp [(Real.sqrt_pos.mpr hS_pos).ne']

/-- **LAPACK 3.9 `clartg` sine error bound** (`\label{sec:analysis391}`):
`s_hat = star g * (r_hat / h₂) * (1 + θ₃)` satisfies `s_hat = complexGivensSin f g * (1 + θ)`
with `|θ| ≤ γ_10(u)`. -/
theorem lapack39_s_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δq δa δsq δm θ₃ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu10 : 10 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hq : |δq| ≤ u) (ha : |δa| ≤ u) (hsq : |δsq| ≤ u) (hm : |δm| ≤ u)
    (hθ₃ : IsThetaProd u 3 θ₃) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let g₂ := flNormSq g δ₂ δ₂' δ₄
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let r_hat : ℂ := f * ((Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) *
      (1 + δsq) * (1 + δm) : ℝ) : ℂ)
    let s_hat : ℂ := star g * (r_hat / (h₂ : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 10 ∧ s_hat = complexGivensSin f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hfb := inBand_flNormSq hu1 hf h1 h1' h3
  have hgb := inBand_flNormSq hu1 hg h2 h2' h4
  have hf₂_pos : 0 < f₂ := (div_pos_iff_of_pos_right hfn).mp (inBand_pos hu1 hfb)
  have hg₂_pos : 0 < g₂ := (div_pos_iff_of_pos_right hgn).mp (inBand_pos hu1 hgb)
  have hfg₂_pos : 0 < f₂ + g₂ := add_pos hf₂_pos hg₂_pos
  have hfg_sum := inBand_weighted_add hfn.le hgn.le (add_pos hfn hgn) hfb hgb
  have hA := inBand_mul hu1
    (inBand_weighted_add hf₂_pos.le hg₂_pos.le hfg₂_pos (inBand_one hu hu1 1)
      (inBand_factor hu1 hq)) (inBand_factor hu1 ha)
  have hB := inBand_inv hu1 (inBand_mul hu1 hfb hfg_sum)
  set A := (f₂ * 1 + g₂ * (1 + δq)) / (f₂ + g₂) * (1 + δa)
  set B := (f₂ / ‖f‖ ^ 2 *
    ((‖f‖ ^ 2 * (f₂ / ‖f‖ ^ 2) + ‖g‖ ^ 2 * (g₂ / ‖g‖ ^ 2)) / (‖f‖ ^ 2 + ‖g‖ ^ 2)))⁻¹
  have hA2 : InBand u 2 A := hA
  have hB4 : InBand u 4 B := hB
  have hAB6 : InBand u (2 * 3) (A * B) := inBand_mul (a := 2) (b := 4) hu1 hA2 hB4
  have hAB : InBand u 3 (Real.sqrt (A * B)) := inBand_sqrt hu1 hAB6
  set ratio := Real.sqrt (A * B) * (1 + δsq) * (1 + δm) / (1 + δ₅) * (1 + θ₃)
  have hband : InBand u 10 ratio := inBand_mono hu hu1 (by omega : 3 + 1 + 1 + 1 + 3 ≤ 10)
    (inBand_mul hu1
      (inBand_div hu1
        (inBand_mul hu1 (inBand_mul hu1 hAB (inBand_factor hu1 hsq)) (inBand_factor hu1 hm))
        (inBand_factor hu1 h5))
      (inBand_thetaProd hu1 hθ₃))
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu10 hband, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.2, add_sub_cancel]
  have hAB_eq : A * B =
      ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) * (‖f‖ ^ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2)) /
        (f₂ + g₂) ^ 2 := by
    simp only [A, B]
    field_simp [hfn.ne', hgn.ne', hf₂_pos.ne', hfg₂_pos.ne', (add_pos hfn hgn).ne']
  have hsqrt_id : Real.sqrt (A * B) =
      Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) *
        (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) / (f₂ + g₂) := by
    have ha_pos : 0 < 1 + δa := inBand_pos hu1 (inBand_factor hu1 ha)
    have hq_pos : 0 < 1 + δq := inBand_pos hu1 (inBand_factor hu1 hq)
    rw [hAB_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hfg₂_pos.le,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg f)]
  have hreal_id :
      Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) * (1 + δsq) * (1 + δm) / h₂ * (1 + θ₃) =
        ratio / (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
    simp only [ratio, h₂, flSumNormSq_def]
    rw [hsqrt_id]
    have h1 : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    have h2 : Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (add_pos hfn hgn)).ne'
    have h5ne : 1 + δ₅ ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 h5)).ne'
    have hsum_eq : flNormSq f δ₁ δ₁' δ₃ + flNormSq g δ₂ δ₂' δ₄ = f₂ + g₂ := rfl
    rw [hsum_eq]
    field_simp [h1, h2, hfg₂_pos.ne', h5ne]
  have hC : ((Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) *
        (1 + δsq) * (1 + δm) / h₂ * (1 + θ₃) : ℝ) : ℂ) =
      ((ratio / (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) : ℝ) : ℂ) := by
    exact_mod_cast hreal_id
  calc star g * (f * ((Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) *
          (1 + δsq) * (1 + δm) : ℝ) : ℂ) / (h₂ : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
      = star g * f * ((Real.sqrt ((1 + g₂ / f₂ * (1 + δq)) * (1 + δa)) *
          (1 + δsq) * (1 + δm) / h₂ * (1 + θ₃) : ℝ) : ℂ) := by push_cast; ring
    _ = star g * f * ((ratio / (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) : ℝ) : ℂ) := by rw [hC]
    _ = star g * f / ((‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) : ℝ) : ℂ) * (ratio : ℂ) := by
        push_cast; ring

/-- **LAPACK 3.9 Table 1 summary**: combining `c` ($\gamma_6$), `r` ($\gamma_6$), and `s`
($\gamma_{10}$) gives singular-value error $\le \gamma_{10}$ and relative backward error
$\le \gamma_{16}$ (for $10 u \le 1/2$, i.e., $20 u \le 1$). -/
theorem lapack39_sigma_and_backward_error {u c_hat θc θs θr : ℝ} {f g s_hat r_hat : ℂ}
    (hu : 0 ≤ u) (hu10 : 10 * u ≤ 1 / 2)
    (hc : c_hat = complexGivensCos f g * (1 + θc))
    (hs : s_hat = complexGivensSin f g * ((1 + θs : ℝ) : ℂ))
    (hr : r_hat = complexGivensR f g * ((1 + θr : ℝ) : ℂ))
    (hθc : |θc| ≤ highamGamma u 6) (hθs : |θs| ≤ highamGamma u 10)
    (hθr : |θr| ≤ highamGamma u 6) :
    |givensSigma c_hat s_hat - 1| ≤ highamGamma u 10 ∧
      (let v := (givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]
      Real.sqrt (‖v 0 - f‖ ^ 2 + ‖v 1 - g‖ ^ 2) ≤
        highamGamma u 16 * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
  have h := complexGivens_sigma_backward_helper (a := 6) (b := 10) (d := 6) hu
    (by norm_num; linarith) (by norm_num; linarith) hc hs hr hθc hθs hθr
  exact ⟨by simpa using h.1, by simpa using h.2⟩

end Lapack39

/-! ### Section 3.3: LAPACK 3.10 `clartg` worst-case analysis -/

section Lapack310

/-- **LAPACK 3.10 `clartg` intermediate factor `p` error bound** (Section 3.3):
`p = (1 + δdiv) / (√(f₂ * h₂ * (1 + δm)) * (1 + δsq))` satisfies
`p = (1 / (‖f‖ * √(‖f‖^2 + ‖g‖^2))) * (1 + θ)` with `|θ| ≤ γ_6(u)`. -/
theorem lapack310_p_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu6 : 6 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let p := (1 + δdiv) / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq))
    ∃ θ : ℝ, |θ| ≤ highamGamma u 6 ∧
      p = 1 / (‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) * (1 + θ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hD := inBand_f2_h2_mul hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm
  have hband := inBand_mono hu hu1 (by omega : 3 + 1 + 1 ≤ 6)
    (inBand_div hu1 (inBand_mul hu1 hD (inBand_factor hu1 hdiv)) (inBand_factor hu1 hsq))
  set ratio := ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) / Real.sqrt (f₂ * h₂ * (1 + δm)) *
    (1 + δdiv) / (1 + δsq)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu6 hband, ?_⟩
  rw [add_sub_cancel]
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hD_pos : 0 < ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) :=
    mul_pos hfn (Real.sqrt_pos.mpr (by positivity))
  have hsq_ne : 1 + δsq ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 hsq)).ne'
  simp only [ratio]
  field_simp [hD_pos.ne', hsq_ne]

/-- **LAPACK 3.10 `clartg` cosine error bound** (Section 3.3):
`c_hat = (f₂ * p) * (1 + δc)` satisfies `c_hat = complexGivensCos f g * (1 + θ)`
with `|θ| ≤ γ_7(u)`. -/
theorem lapack310_c_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv δc : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu7 : 7 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u) (hc : |δc| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let p := (1 + δdiv) / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq))
    let c_hat := f₂ * p * (1 + δc)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 7 ∧ c_hat = complexGivensCos f g * (1 + θ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases f2_div_sqrt_f2_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm hsq hdiv with
    ⟨rc, hrc, hceq⟩
  have hband := inBand_mono hu hu1 (by omega : 5 + 1 ≤ 7)
    (inBand_mul hu1 hrc (inBand_factor hu1 hc))
  refine ⟨rc * (1 + δc) - 1, inBand_abs_sub_one_le hu7 hband, ?_⟩
  have hmul : flNormSq f δ₁ δ₁' δ₃ * ((1 + δdiv) /
      (Real.sqrt (flNormSq f δ₁ δ₁' δ₃ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ *
        (1 + δm)) * (1 + δsq))) =
      flNormSq f δ₁ δ₁' δ₃ / (Real.sqrt (flNormSq f δ₁ δ₁' δ₃ *
        flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ * (1 + δm)) * (1 + δsq)) * (1 + δdiv) := by ring
  rw [hmul, hceq]
  ring

/-- **LAPACK 3.10 `clartg` radius error bound** (Section 3.3):
`r_hat = f * (h₂ * p) * (1 + θ₂)` with `IsThetaProd u 2 θ₂` satisfies
`r_hat = complexGivensR f g * (1 + θ)` with `|θ| ≤ γ_8(u)`. -/
theorem lapack310_r_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv θ₂ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu8 : 8 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u)
    (hθ₂ : IsThetaProd u 2 θ₂) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let p := (1 + δdiv) / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq))
    let r_hat : ℂ := f * ((h₂ * p * (1 + θ₂) : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 8 ∧ r_hat = complexGivensR f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases h2_div_sqrt_f2_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm hsq hθ₂ with
    ⟨rr, hrr, hreq⟩
  have hband := inBand_mono hu hu1 (by omega : 6 + 1 ≤ 8)
    (inBand_mul hu1 hrr (inBand_factor hu1 hdiv))
  refine ⟨rr * (1 + δdiv) - 1, inBand_abs_sub_one_le hu8 hband, ?_⟩
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hrew : h₂ * ((1 + δdiv) / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq))) * (1 + θ₂) =
      (h₂ / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)) * (1 + θ₂)) * (1 + δdiv) := by ring
  rw [hrew, Complex.ofReal_mul, ← mul_assoc, hreq]
  push_cast; ring

/-- **LAPACK 3.10 `clartg` sine error bound** (Section 3.3):
`s_hat = star g * (f * p) * (1 + θ₃)` with `IsThetaProd u 3 θ₃` satisfies
`s_hat = complexGivensSin f g * (1 + θ)` with `|θ| ≤ γ_9(u)`. -/
theorem lapack310_s_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv θ₃ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu9 : 9 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u)
    (hθ₃ : IsThetaProd u 3 θ₃) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let p := (1 + δdiv) / (Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq))
    let s_hat : ℂ := star g * (f * (p : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 9 ∧ s_hat = complexGivensSin f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu6 : 6 * u < 1 := by linarith
  have hu3 : 3 * u < 1 := by linarith
  rcases lapack310_p_error hu hu6 hf hg h1 h1' h3 h2 h2' h4 h5 hm hsq hdiv with
    ⟨θp, hθp, hp_eq⟩
  have hθ₃_le : |θ₃| ≤ highamGamma u 3 := hθ₃.abs_le_highamGamma hu hu3
  set θ := (1 + θp) * (1 + θ₃) - 1
  have hθ_le : |θ| ≤ highamGamma u 9 := by
    have hcomb := highamGamma_add_le hu (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 3)
      (by linarith : ((6 : ℝ) + 3) * u < 1)
    rw [show (6 : ℝ) + 3 = 9 by norm_num] at hcomb
    have hid : θ = θp + θ₃ + θp * θ₃ := by simp only [θ]; ring
    rw [hid]
    calc |θp + θ₃ + θp * θ₃|
        ≤ |θp + θ₃| + |θp * θ₃| := abs_add_le _ _
      _ ≤ |θp| + |θ₃| + |θp| * |θ₃| := by rw [abs_mul]; linarith [abs_add_le θp θ₃]
      _ ≤ highamGamma u 6 + highamGamma u 3 + highamGamma u 6 * highamGamma u 3 := by
          have hmul := mul_le_mul hθp hθ₃_le (abs_nonneg _)
            (highamGamma_nonneg (by positivity) hu6)
          linarith
      _ ≤ highamGamma u 9 := hcomb
  refine ⟨θ, hθ_le, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.2, hp_eq]
  simp only [θ]
  push_cast
  ring

/-- **LAPACK 3.10 Table 1 summary**: combining `c` ($\gamma_7$), `r` ($\gamma_8$), and `s`
($\gamma_9$) gives singular-value error $\le \gamma_9$ and relative backward error
$\le \gamma_{17}$ (for $9 u \le 1/2$, i.e., $18 u \le 1$). -/
theorem lapack310_sigma_and_backward_error {u c_hat θc θs θr : ℝ} {f g s_hat r_hat : ℂ}
    (hu : 0 ≤ u) (hu9 : 9 * u ≤ 1 / 2)
    (hc : c_hat = complexGivensCos f g * (1 + θc))
    (hs : s_hat = complexGivensSin f g * ((1 + θs : ℝ) : ℂ))
    (hr : r_hat = complexGivensR f g * ((1 + θr : ℝ) : ℂ))
    (hθc : |θc| ≤ highamGamma u 7) (hθs : |θs| ≤ highamGamma u 9)
    (hθr : |θr| ≤ highamGamma u 8) :
    |givensSigma c_hat s_hat - 1| ≤ highamGamma u 9 ∧
      (let v := (givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]
      Real.sqrt (‖v 0 - f‖ ^ 2 + ‖v 1 - g‖ ^ 2) ≤
        highamGamma u 17 * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
  have h := complexGivens_sigma_backward_helper (a := 7) (b := 9) (d := 8) hu
    (by norm_num; linarith) (by norm_num; linarith) hc hs hr hθc hθs hθr
  exact ⟨by simpa using h.1, by simpa using h.2⟩

end Lapack310

/-! ### Section 3.3.1: Proposed new `clartg` algorithm worst-case analysis -/

section ProposedAlgorithm

/-- **Proposed algorithm Branch 2 cosine error bound** (Section 3.3.1, item 2):
`c_hat = √((f₂ / h₂) * (1 + δdiv)) * (1 + δsq)` satisfies `c_hat = complexGivensCos f g * (1 + θ)`
with `|θ| ≤ γ_5(u)`. -/
theorem proposed_case2_c_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δdiv δsq : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu5 : 5 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hdiv : |δdiv| ≤ u) (hsq : |δsq| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let c_hat := Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 5 ∧ c_hat = complexGivensCos f g * (1 + θ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases sqrt_f2_div_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hdiv hsq with ⟨rc, hrc, hceq⟩
  exact ⟨rc - 1, inBand_abs_sub_one_le hu5 (inBand_mono hu hu1 (by omega : 4 ≤ 5) hrc),
    by rw [add_sub_cancel, hceq]⟩

/-- **Proposed algorithm Branch 2 radius error bound** (Section 3.3.1, item 2):
`r_hat = (f / c_hat) * (1 + δr)` satisfies `r_hat = complexGivensR f g * (1 + θ)`
with `|θ| ≤ γ_6(u)`. -/
theorem proposed_case2_r_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δdiv δsq δr : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu6 : 6 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hdiv : |δdiv| ≤ u) (hsq : |δsq| ≤ u) (hr : |δr| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let c_hat := Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq)
    let r_hat : ℂ := f / (c_hat : ℂ) * ((1 + δr : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 6 ∧ r_hat = complexGivensR f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases sqrt_f2_div_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hdiv hsq with ⟨rc, hrc, hceq⟩
  exact r_div_c_error_of_inBand hu hu6 (by omega : 4 + 1 ≤ 6) hf hg hr hrc hceq

/-- **Proposed algorithm Branch 2 sine error bound (direct path `f₂ > rtmin ∧ h₂ < rtmax`)**
(Section 3.3.1, item 2):
`s_hat = star g * (f / √(f₂ * h₂ * (1 + δm))) * (1 + θ₄)` with `IsThetaProd u 4 θ₄` satisfies
`s_hat = complexGivensSin f g * (1 + θ)` with `|θ| ≤ γ_8(u)`. -/
theorem proposed_case2_s_direct_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm θ₄ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu8 : 8 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hθ₄ : IsThetaProd u 4 θ₄) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let s_hat : ℂ := star g * (f / (Real.sqrt (f₂ * h₂ * (1 + δm)) : ℂ)) * ((1 + θ₄ : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 8 ∧ s_hat = complexGivensSin f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hD := inBand_f2_h2_mul hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm
  have hband := inBand_mono hu hu1 (by omega : 3 + 4 ≤ 8)
    (inBand_mul hu1 hD (inBand_thetaProd hu1 hθ₄))
  set D := ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)
  set D_hat := Real.sqrt (f₂ * h₂ * (1 + δm))
  set ratio := D / D_hat * (1 + θ₄)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu8 hband, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.2, add_sub_cancel]
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hD_pos : 0 < D := mul_pos hfn (Real.sqrt_pos.mpr (by positivity))
  have hreal_id : (1 + θ₄) / D_hat = ratio / D := by
    simp only [ratio]; field_simp [hD_pos.ne']
  calc star g * (f / (D_hat : ℂ)) * ((1 + θ₄ : ℝ) : ℂ)
      = star g * f * (((1 + θ₄) / D_hat : ℝ) : ℂ) := by push_cast; ring
    _ = star g * f * ((ratio / D : ℝ) : ℂ) := by rw [hreal_id]
    _ = star g * f / (D : ℂ) * (ratio : ℂ) := by push_cast; ring

/-- **Proposed algorithm Branch 2 sine error bound (fallback path)** (Section 3.3.1, item 2):
`s_hat = star g * (r_hat / h₂) * (1 + θ₃)` with `r_hat = f / c_hat * (1 + δr)` and
`IsThetaProd u 3 θ₃` satisfies `s_hat = complexGivensSin f g * (1 + θ)` with `|θ| ≤ γ_9(u)`. -/
theorem proposed_case2_s_fallback_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δdiv δsq δr θ₃ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu9 : 9 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hdiv : |δdiv| ≤ u) (hsq : |δsq| ≤ u) (hr : |δr| ≤ u)
    (hθ₃ : IsThetaProd u 3 θ₃) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let c_hat := Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq)
    let r_hat : ℂ := f / (c_hat : ℂ) * ((1 + δr : ℝ) : ℂ)
    let s_hat : ℂ := star g * (r_hat / (h₂ : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 9 ∧ s_hat = complexGivensSin f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hgn : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hD := inBand_f2_h2_mul hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hdiv
  have hband := inBand_mono hu hu1 (by omega : 3 + 1 + 1 + 3 ≤ 9)
    (inBand_mul hu1
      (inBand_mul hu1 (inBand_div hu1 hD (inBand_factor hu1 hsq)) (inBand_factor hu1 hr))
      (inBand_thetaProd hu1 hθ₃))
  set D := ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)
  set D_hat := Real.sqrt (f₂ * h₂ * (1 + δdiv))
  set ratio := D / D_hat / (1 + δsq) * (1 + δr) * (1 + θ₃)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu9 hband, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.2, add_sub_cancel]
  have hh₂_pos : 0 < h₂ := (div_pos_iff_of_pos_right (add_pos hfn hgn)).mp
    (inBand_pos hu1 (inBand_flSumNormSq hu1 hf hg h1 h1' h3 h2 h2' h4 h5))
  have hh_sqrt : h₂ * Real.sqrt (f₂ / h₂ * (1 + δdiv)) = D_hat := by
    have heq : f₂ * h₂ * (1 + δdiv) = h₂ ^ 2 * (f₂ / h₂ * (1 + δdiv)) := by
      field_simp [hh₂_pos.ne']
    rw [show D_hat = Real.sqrt (h₂ ^ 2 * (f₂ / h₂ * (1 + δdiv))) by rw [← heq],
      Real.sqrt_mul (sq_nonneg h₂), Real.sqrt_sq hh₂_pos.le]
  have hD_pos : 0 < D := mul_pos (norm_pos_iff.mpr hf) (Real.sqrt_pos.mpr (add_pos hfn hgn))
  have hsq_ne : 1 + δsq ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 hsq)).ne'
  have hreal_id :
      (1 + δr) * (1 + θ₃) / (Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq) * h₂) = ratio / D := by
    rw [show Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq) * h₂ = D_hat * (1 + δsq) by
      rw [← hh_sqrt]; ring]
    simp only [ratio]
    field_simp [hD_pos.ne', hsq_ne]
  have hC : (((1 + δr) * (1 + θ₃) /
      (Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq) * h₂) : ℝ) : ℂ) =
      ((ratio / D : ℝ) : ℂ) := by
    exact_mod_cast hreal_id
  calc star g * (f / ((Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq) : ℝ) : ℂ) *
          ((1 + δr : ℝ) : ℂ) / (h₂ : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
      = star g * f * (((1 + δr) * (1 + θ₃) /
          (Real.sqrt (f₂ / h₂ * (1 + δdiv)) * (1 + δsq) * h₂) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        simp only [Complex.ofReal_mul, div_eq_mul_inv, mul_inv]
        ring
    _ = star g * f * ((ratio / D : ℝ) : ℂ) := by rw [hC]
    _ = star g * f / (D : ℂ) * (ratio : ℂ) := by
        rw [Complex.ofReal_div]
        ring

/-- **Proposed algorithm Table 1 summary**: combining `c` ($\gamma_5$), `r` ($\gamma_6$), and `s`
($\gamma_8$) gives singular-value error $\le \gamma_8$ and relative backward error
$\le \gamma_{14}$ (for $8 u \le 1/2$, i.e., $16 u \le 1$). -/
theorem proposed_case2_sigma_and_backward_error {u c_hat θc θs θr : ℝ} {f g s_hat r_hat : ℂ}
    (hu : 0 ≤ u) (hu8 : 8 * u ≤ 1 / 2)
    (hc : c_hat = complexGivensCos f g * (1 + θc))
    (hs : s_hat = complexGivensSin f g * ((1 + θs : ℝ) : ℂ))
    (hr : r_hat = complexGivensR f g * ((1 + θr : ℝ) : ℂ))
    (hθc : |θc| ≤ highamGamma u 5) (hθs : |θs| ≤ highamGamma u 8)
    (hθr : |θr| ≤ highamGamma u 6) :
    |givensSigma c_hat s_hat - 1| ≤ highamGamma u 8 ∧
      (let v := (givens2x2 c_hat s_hat)ᴴ *ᵥ ![r_hat, 0]
      Real.sqrt (‖v 0 - f‖ ^ 2 + ‖v 1 - g‖ ^ 2) ≤
        highamGamma u 14 * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
  have h := complexGivens_sigma_backward_helper (a := 5) (b := 8) (d := 6) hu
    (by norm_num; linarith) (by norm_num; linarith) hc hs hr hθc hθs hθr
  exact ⟨by simpa using h.1, by simpa using h.2⟩

/-- **Branch 3 absorption equivalence** (Section 3.3.1, item 3, line 515):
whenever `f₂ ≤ u * g₂` (`f₂ = flNormSq f ...`, `g₂ = flNormSq g ...`), choosing
`δ₅ = -f₂ / (f₂ + g₂)` satisfies `|δ₅| ≤ u` and realizes the absorbed sum `h₂ = g₂`
inside `flSumNormSq`. -/
theorem proposed_case3_absorption_delta {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ : ℝ} {f g : ℂ}
    (hu1 : u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u)
    (habs : flNormSq f δ₁ δ₁' δ₃ ≤ u * flNormSq g δ₂ δ₂' δ₄) :
    ∃ δ₅ : ℝ, |δ₅| ≤ u ∧
      flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ = flNormSq g δ₂ δ₂' δ₄ := by
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  have hf₂_pos : 0 < f₂ := flNormSq_pos hu1 hf h1 h1' h3
  have hg₂_pos : 0 < g₂ := flNormSq_pos hu1 hg h2 h2' h4
  have hsum_pos : 0 < f₂ + g₂ := add_pos hf₂_pos hg₂_pos
  refine ⟨-f₂ / (f₂ + g₂), ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos hf₂_pos, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    have hnn : 0 ≤ u * f₂ := by
      have hu0 : 0 ≤ u := le_trans (abs_nonneg δ₁) h1
      positivity
    linarith
  · rw [flSumNormSq_def]
    change (f₂ + g₂) * (1 + -f₂ / (f₂ + g₂)) = g₂
    field_simp [hsum_pos.ne']
    ring

/-- **IEEE-754 binade absorption for Branch 3** (Section 3.3.1, item 3, line 515):
if `g₂ = flNormSq g ...` is a binary precision-`p` float (`1 ≤ p`) in `[2^k, 2^(k+1))` and
`0 < f₂ < 2^(k - p)`, then IEEE-754 round-to-nearest addition returns `rnBinade p (g₂ + f₂) = g₂`,
and `g₂` is realized as `flSumNormSq` with `|δ₅| ≤ unitRoundoff p`. -/
theorem proposed_case3_rnBinade_absorption {p : ℕ} (hp : 1 ≤ p) (k : ℤ)
    {δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ : ℝ} {f g : ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ unitRoundoff p) (h1' : |δ₁'| ≤ unitRoundoff p) (h3 : |δ₃| ≤ unitRoundoff p)
    (h2 : |δ₂| ≤ unitRoundoff p) (h2' : |δ₂'| ≤ unitRoundoff p) (h4 : |δ₄| ≤ unitRoundoff p)
    (hg_bin : IsBinaryFloat p (flNormSq g δ₂ δ₂' δ₄))
    (hlo : (2 : ℝ) ^ k ≤ flNormSq g δ₂ δ₂' δ₄)
    (hhi : flNormSq g δ₂ δ₂' δ₄ < (2 : ℝ) ^ (k + 1))
    (hf_lt : flNormSq f δ₁ δ₁' δ₃ < (2 : ℝ) ^ (k - (p : ℤ))) :
    rnBinade p (flNormSq g δ₂ δ₂' δ₄ + flNormSq f δ₁ δ₁' δ₃) = flNormSq g δ₂ δ₂' δ₄ ∧
      ∃ δ₅ : ℝ, |δ₅| ≤ unitRoundoff p ∧
        flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ = flNormSq g δ₂ δ₂' δ₄ := by
  have hu1 : unitRoundoff p < 1 := lt_of_le_of_lt (unitRoundoff_le_half hp) (by norm_num)
  have hf₂_pos : 0 < flNormSq f δ₁ δ₁' δ₃ := flNormSq_pos hu1 hf h1 h1' h3
  have hrn : rnBinade p (flNormSq g δ₂ δ₂' δ₄ + flNormSq f δ₁ δ₁' δ₃) =
      flNormSq g δ₂ δ₂' δ₄ :=
    rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp hp k hg_bin hlo hhi hf₂_pos.le hf_lt
  have hzpow : (2 : ℝ) ^ (k - (p : ℤ)) = unitRoundoff p * (2 : ℝ) ^ k := by
    rw [unitRoundoff_def, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  have habs : flNormSq f δ₁ δ₁' δ₃ ≤ unitRoundoff p * flNormSq g δ₂ δ₂' δ₄ := by
    have hmul : unitRoundoff p * (2 : ℝ) ^ k ≤ unitRoundoff p * flNormSq g δ₂ δ₂' δ₄ :=
      mul_le_mul_of_nonneg_left hlo (unitRoundoff_pos p).le
    linarith [hf_lt, hzpow]
  exact ⟨hrn, proposed_case3_absorption_delta hu1 hf hg h1 h1' h3 h2 h2' h4 habs⟩

/-- **Repaired Branch 3 range bound for `√(f₂ * h₂)`** (Section 3.3.1, lines 513–514):
from `safmin ≤ f₂^2 * safmax < f₂ * h₂ < h₂^2 * safmin ≤ safmax`, taking square roots gives
`√safmin ≤ √(f₂ * h₂) ≤ √safmax` (rather than the typo `≤ √safmin` on line 514). -/
theorem proposed_case3_sqrt_f2_h2_bounds {safmin safmax δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ : ℝ}
    {f g : ℂ}
    (h1 : safmin ≤ flNormSq f δ₁ δ₁' δ₃ ^ 2 * safmax)
    (h2 : flNormSq f δ₁ δ₁' δ₃ ^ 2 * safmax <
      flNormSq f δ₁ δ₁' δ₃ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅)
    (h3 : flNormSq f δ₁ δ₁' δ₃ * flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ <
      flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ ^ 2 * safmin)
    (h4 : flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ ^ 2 * safmin ≤ safmax) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    Real.sqrt safmin ≤ Real.sqrt (f₂ * h₂) ∧ Real.sqrt (f₂ * h₂) ≤ Real.sqrt safmax := by
  dsimp only
  exact ⟨Real.sqrt_le_sqrt (le_trans h1 h2.le), Real.sqrt_le_sqrt (le_trans h3.le h4)⟩

/-- **Counterexample to the line 514 upper bound typo `√(f₂ * h₂) ≤ √safmin`**:
under IEEE-754 single-precision parameters `u = 2^-24`, `safmin = 2^-126`, `safmax = 2^126`, and
`(f, g) = (2^-16, 2^48)` with zero rounding perturbations, all Branch 3 range hypotheses on
lines 484 and 512–513 hold, yet `√(f₂ * h₂) > √safmin`. -/
theorem exists_proposed_case3_sqrt_f2_h2_gt_sqrt_safmin :
    ∃ (u safmin safmax : ℝ) (f g : ℂ) (δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ : ℝ),
      u = (1 : ℝ) / 2 ^ 24 ∧ safmin = (2 : ℝ) ^ (-126 : ℤ) ∧ safmax = (2 : ℝ) ^ (126 : ℤ) ∧
      f ≠ 0 ∧ g ≠ 0 ∧
      |δ₁| ≤ u ∧ |δ₁'| ≤ u ∧ |δ₃| ≤ u ∧ |δ₂| ≤ u ∧ |δ₂'| ≤ u ∧ |δ₄| ≤ u ∧ |δ₅| ≤ u ∧
      let f₂ := flNormSq f δ₁ δ₁' δ₃
      let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
      safmin * f₂ ≤ h₂ * safmax ∧
      safmin * h₂ > f₂ ∧
      safmin ≤ f₂ ^ 2 * safmax ∧ f₂ ^ 2 * safmax < f₂ * h₂ ∧
      f₂ * h₂ < h₂ ^ 2 * safmin ∧ h₂ ^ 2 * safmin ≤ safmax ∧
      ¬ (Real.sqrt (f₂ * h₂) ≤ Real.sqrt safmin) := by
  let u : ℝ := 1 / 2 ^ 24
  let safmin : ℝ := (2 : ℝ) ^ (-126 : ℤ)
  let safmax : ℝ := (2 : ℝ) ^ (126 : ℤ)
  let f : ℂ := ((2 : ℝ) ^ (-16 : ℤ) : ℂ)
  let g : ℂ := ((2 : ℝ) ^ (48 : ℤ) : ℂ)
  refine ⟨u, safmin, safmax, f, g, 0, 0, 0, 0, 0, 0, 0, rfl, rfl, rfl, ?_, ?_,
    by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
    by norm_num [u], by norm_num [u], ?_⟩
  · simp [f]
  · simp [g]
  · dsimp only
    have hf₂ : flNormSq f 0 0 0 = (2 : ℝ) ^ (-32 : ℤ) := by
      simp only [flNormSq_def, f]
      norm_num
    have hg₂ : flNormSq g 0 0 0 = (2 : ℝ) ^ (96 : ℤ) := by
      simp only [flNormSq_def, g]
      norm_num
    have hh₂ : flSumNormSq f g 0 0 0 0 0 0 0 = (2 : ℝ) ^ (-32 : ℤ) + (2 : ℝ) ^ (96 : ℤ) := by
      rw [flSumNormSq_def, hf₂, hg₂]
      ring
    rw [hf₂, hh₂]
    refine ⟨by norm_num [safmin, safmax], by norm_num [safmin], by norm_num [safmin, safmax],
      by norm_num [safmax], by norm_num [safmin], by norm_num [safmin, safmax], ?_⟩
    exact not_le.mpr (Real.sqrt_lt_sqrt (by norm_num [safmin]) (by norm_num [safmin]))

/-- **Proposed algorithm Branch 3 intermediate `d` error bound** (Section 3.3.1, item 3):
when `h₂ = g₂` (floating-point absorption of `f₂` into `g₂`),
`d = √(f₂ * g₂ * (1 + δm)) * (1 + δsq)` satisfies `d = ‖f‖ * ‖g‖ * (1 + θ)` with `|θ| ≤ γ_4(u)`. -/
theorem proposed_case3_d_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δm δsq : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu4 : 4 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let g₂ := flNormSq g δ₂ δ₂' δ₄
    let d := Real.sqrt (f₂ * g₂ * (1 + δm)) * (1 + δsq)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 4 ∧ d = ‖f‖ * ‖g‖ * (1 + θ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set g₂ := flNormSq g δ₂ δ₂' δ₄
  have h5b := inBand_mul hu1
    (inBand_mul hu1 (inBand_flNormSq hu1 hf h1 h1' h3) (inBand_flNormSq hu1 hg h2 h2' h4))
    (inBand_factor hu1 hm)
  have h3s := inBand_sqrt hu1 (inBand_mono hu hu1 (by omega : 2 + 2 + 1 ≤ 2 * 3) h5b)
  have hband := inBand_mul hu1 h3s (inBand_factor hu1 hsq)
  set ratio := Real.sqrt (f₂ / ‖f‖ ^ 2 * (g₂ / ‖g‖ ^ 2) * (1 + δm)) * (1 + δsq)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu4 hband, ?_⟩
  rw [add_sub_cancel]
  have hrew : f₂ / ‖f‖ ^ 2 * (g₂ / ‖g‖ ^ 2) * (1 + δm) =
      f₂ * g₂ * (1 + δm) / (‖f‖ * ‖g‖) ^ 2 := by ring
  have hpos : 0 < f₂ * g₂ * (1 + δm) := by
    have := inBand_pos hu1 h5b
    rw [hrew] at this
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  simp only [ratio]
  rw [hrew, Real.sqrt_div hpos.le, Real.sqrt_sq (mul_nonneg hfn.le hgn.le)]
  field_simp [hfn.ne', hgn.ne']

/-- **Proposed algorithm Branch 3 cosine error bound** (Section 3.3.1, item 3):
with `d = √(f₂ * h₂ * (1 + δm)) * (1 + δsq)` and `h₂ = flSumNormSq f g ...`,
`c_hat = (f₂ / d) * (1 + δdiv)` satisfies `c_hat = complexGivensCos f g * (1 + θ)`
with `|θ| ≤ γ_5(u)`. -/
theorem proposed_case3_c_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu5 : 5 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let d := Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)
    let c_hat := f₂ / d * (1 + δdiv)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 5 ∧ c_hat = complexGivensCos f g * (1 + θ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases f2_div_sqrt_f2_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm hsq hdiv with
    ⟨rc, hrc, hceq⟩
  exact ⟨rc - 1, inBand_abs_sub_one_le hu5 hrc, by rw [add_sub_cancel, hceq]⟩

/-- **Proposed algorithm Branch 3 radius error bound (sub-branch `c > safmin`)**
(Section 3.3.1, item 3): `r_hat = (f / c_hat) * (1 + δr)` satisfies
`r_hat = complexGivensR f g * (1 + θ)` with `|θ| ≤ γ_6(u)`. -/
theorem proposed_case3_r_div_c_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq δdiv δr : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu6 : 6 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hdiv : |δdiv| ≤ u) (hr : |δr| ≤ u) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let d := Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)
    let c_hat := f₂ / d * (1 + δdiv)
    let r_hat : ℂ := f / (c_hat : ℂ) * ((1 + δr : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 6 ∧ r_hat = complexGivensR f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases f2_div_sqrt_f2_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm hsq hdiv with
    ⟨rc, hrc, hceq⟩
  exact r_div_c_error_of_inBand hu hu6 (by omega : 5 + 1 ≤ 6) hf hg hr hrc hceq

/-- **Proposed algorithm Branch 3 radius error bound (sub-branch `c ≤ safmin`)**
(Section 3.3.1, item 3): `r_hat = f * (h₂ / d) * (1 + θ₂)` with `IsThetaProd u 2 θ₂` satisfies
`r_hat = complexGivensR f g * (1 + θ)` with `|θ| ≤ γ_6(u)`. -/
theorem proposed_case3_r_mul_h2_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq θ₂ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu6 : 6 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hθ₂ : IsThetaProd u 2 θ₂) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let d := Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)
    let r_hat : ℂ := f * ((h₂ / d * (1 + θ₂) : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 6 ∧ r_hat = complexGivensR f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  rcases h2_div_sqrt_f2_h2_band hu hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm hsq hθ₂ with
    ⟨rr, hrr, hreq⟩
  exact ⟨rr - 1, inBand_abs_sub_one_le hu6 hrr, by simpa only [add_sub_cancel] using hreq⟩

/-- **Proposed algorithm Branch 3 sine error bound** (Section 3.3.1, item 3):
`s_hat = star g * (f / d) * (1 + θ₃)` with `d = √(f₂ * h₂ * (1 + δm)) * (1 + δsq)` and
`IsThetaProd u 3 θ₃` satisfies `s_hat = complexGivensSin f g * (1 + θ)` with `|θ| ≤ γ_7(u)`. -/
theorem proposed_case3_s_error {u δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅ δm δsq θ₃ : ℝ} {f g : ℂ}
    (hu : 0 ≤ u) (hu7 : 7 * u < 1) (hf : f ≠ 0) (hg : g ≠ 0)
    (h1 : |δ₁| ≤ u) (h1' : |δ₁'| ≤ u) (h3 : |δ₃| ≤ u)
    (h2 : |δ₂| ≤ u) (h2' : |δ₂'| ≤ u) (h4 : |δ₄| ≤ u) (h5 : |δ₅| ≤ u)
    (hm : |δm| ≤ u) (hsq : |δsq| ≤ u) (hθ₃ : IsThetaProd u 3 θ₃) :
    let f₂ := flNormSq f δ₁ δ₁' δ₃
    let h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
    let d := Real.sqrt (f₂ * h₂ * (1 + δm)) * (1 + δsq)
    let s_hat : ℂ := star g * (f / (d : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
    ∃ θ : ℝ, |θ| ≤ highamGamma u 7 ∧ s_hat = complexGivensSin f g * ((1 + θ : ℝ) : ℂ) := by
  dsimp only
  have hu1 : u < 1 := by linarith
  set f₂ := flNormSq f δ₁ δ₁' δ₃
  set h₂ := flSumNormSq f g δ₁ δ₁' δ₃ δ₂ δ₂' δ₄ δ₅
  have hD := inBand_f2_h2_mul hu1 hf hg h1 h1' h3 h2 h2' h4 h5 hm
  have hband := inBand_mono hu hu1 (by omega : 3 + 1 + 3 ≤ 7)
    (inBand_mul hu1 (inBand_div hu1 hD (inBand_factor hu1 hsq)) (inBand_thetaProd hu1 hθ₃))
  set D := ‖f‖ * Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)
  set D_hat := Real.sqrt (f₂ * h₂ * (1 + δm))
  set ratio := D / D_hat / (1 + δsq) * (1 + θ₃)
  refine ⟨ratio - 1, inBand_abs_sub_one_le hu7 hband, ?_⟩
  rw [(complexGivens_nonzero_formulas hf hg).2.2, add_sub_cancel]
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hD_pos : 0 < D := mul_pos hfn (Real.sqrt_pos.mpr (by positivity))
  have hsq_ne : 1 + δsq ≠ 0 := (inBand_pos hu1 (inBand_factor hu1 hsq)).ne'
  have hreal_id : (1 + θ₃) / (D_hat * (1 + δsq)) = ratio / D := by
    simp only [ratio]; field_simp [hD_pos.ne', hsq_ne]
  calc star g * (f / ((D_hat * (1 + δsq) : ℝ) : ℂ)) * ((1 + θ₃ : ℝ) : ℂ)
      = star g * f * (((1 + θ₃) / (D_hat * (1 + δsq)) : ℝ) : ℂ) := by push_cast; ring
    _ = star g * f * ((ratio / D : ℝ) : ℂ) := by rw [hreal_id]
    _ = star g * f / (D : ℂ) * (ratio : ℂ) := by push_cast; ring

/-- **Table 1 worst-case comparison** (`\label{tab:comparisonWorstCaseMethods}`):
for every unit roundoff `0 < u` with `17 * u < 1`, the proposed algorithm's worst-case bounds
strictly beat both LAPACK 3.9 and LAPACK 3.10 on `c`, `s`, `σ`, and backward error, and match
LAPACK 3.9 while strictly beating LAPACK 3.10 on `r`. -/
theorem table1_proposed_strictly_better {u : ℝ} (hu : 0 < u) (hu17 : 17 * u < 1) :
    highamGamma u 5 < highamGamma u 6 ∧ highamGamma u 6 < highamGamma u 7 ∧
      highamGamma u 6 < highamGamma u 8 ∧
      highamGamma u 8 < highamGamma u 9 ∧ highamGamma u 9 < highamGamma u 10 ∧
      highamGamma u 14 < highamGamma u 16 ∧ highamGamma u 16 < highamGamma u 17 :=
  ⟨highamGamma_strictMono hu (by norm_num) (by linarith),
   highamGamma_strictMono hu (by norm_num) (by linarith),
   highamGamma_strictMono hu (by norm_num) (by linarith),
   highamGamma_strictMono hu (by norm_num) (by linarith),
   highamGamma_strictMono hu (by norm_num) (by linarith),
   highamGamma_strictMono hu (by norm_num) (by linarith),
   highamGamma_strictMono hu (by norm_num) (by linarith)⟩

end ProposedAlgorithm

end Papers.arxiv_2211_04010
