module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Paweł Siedlecki, Mario Ullrich,
   and Henryk Woźniakowski, "Exponential tractability of L_2-approximation with function values",
   arXiv:2205.04141 (v2), https://arxiv.org/abs/2205.04141 (Adv. Comput. Math. 49, 18 (2023),
   DOI 10.1007/s10444-023-10021-7). Original paper copyright (c) 2022-2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2205_04141.TractabilityDefs

import Papers.arxiv_2205_04141.TechnicalLemmas

/-!
# Polynomial and Quasi-Polynomial Exponential Tractability with Function Values

This module establishes the quantitative polylogarithmic and quasi-polynomial standard sampling
complexity bounds and exponential tractability equivalences for $L_2(\mu)$-approximation on
separable Banach function spaces, derived under standard Lean axioms from the
Dolbeault–Krieg–Ullrich $L_2$ sampling theorem
(`MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le`) and Pietsch's linear-to-Gelfand width
inequality:

1. **Universal $\ell_1$ sampling constant**: `Papers.arxiv_2205_04141.dkuConstantOne` selects
   the universal oversampling factor $b \ge 1$ in the $r = 1$ specialization of the
   Dolbeault–Krieg–Ullrich linear sampling bound
   (`MeasureTheory.exists_nat_linearSamplingWidth_le_tsum_div`).
2. **Single-space polylogarithmic transfer**:
   `Papers.arxiv_2205_04141.stdComplexity_le_stdLinComplexity_le_of_allComplexity_le` proves
   that whenever $n^{\mathrm{all}}(\varepsilon, F) \le A (1 + \ln \varepsilon^{-1})^B$ on
   $(0, 1)$ with $B > 0$ and $A \ge 1$, linear standard sampling achieves
   $n^{\mathrm{std}}(\varepsilon, F) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F) \le
   3 b A \bigl(\ln(36 A)(1 + B^3)\bigr)^B (1 + \ln \varepsilon^{-1})^B$.
3. **Multivariate polynomial and strong polynomial tractability**:
   `Papers.arxiv_2205_04141.exists_const_stdLinComplexity_le_of_poly_log` and
   `Papers.arxiv_2205_04141.exists_stdLinComplexity_le_of_allComplexity_poly_log` transfer
   $c\,d^q\,(1 + \ln \varepsilon^{-1})^p$ bounds on $n^{\mathrm{all}}$ to
   $C\,d^q\,(1 + \ln d)^p\,(1 + \ln \varepsilon^{-1})^p$ bounds on $n^{\mathrm{std\text{-}lin}}$
   with $C > 0$ depending only on $(c, p, q)$, yielding the equivalences among
   $\Lambda^{\mathrm{all}}$, $\Lambda^{\mathrm{std}}$, and $\Lambda^{\mathrm{std\text{-}lin}}$ for
   both `EXP-SPT` and `EXP-PT`.
4. **Quasi-polynomial bounds and uniform weak tractability**:
   `Papers.arxiv_2205_04141.exists_const_stdComplexity_le_of_qpt` and
   `Papers.arxiv_2205_04141.exists_stdComplexity_le_of_allComplexity_qpt` prove the explicit
   quasi-polynomial transfer above the dimension threshold
   $(\mathrm{e} + 1 / c)^{1 / t}\,\mathrm{e}^{-1}$ with $C > 0$ depending only on $c$, and
   `Papers.arxiv_2205_04141.IsExpQPTAll.isExpUWTStdLin` and
   `Papers.arxiv_2205_04141.IsExpQPTAll.isExpUWTStd` deduce that `EXP-QPT` under
   $\Lambda^{\mathrm{all}}$ implies `EXP-UWT` under $\Lambda^{\mathrm{std\text{-}lin}}$ and
   $\Lambda^{\mathrm{std}}$.

## Main declarations

* `Papers.arxiv_2205_04141.dkuConstantOne`, `Papers.arxiv_2205_04141.dkuConstantOne_def`,
  `Papers.arxiv_2205_04141.one_le_dkuConstantOne`,
  `Papers.arxiv_2205_04141.dkuConstantOne_spec`:
  universal $r = 1$ Dolbeault–Krieg–Ullrich oversampling constant and its $\ell_1$-tail bound.
* `Papers.arxiv_2205_04141.stdComplexity_le_stdLinComplexity_le_of_allComplexity_le`:
  explicit polylogarithmic complexity transfer from $n^{\mathrm{all}}$ to
  $n^{\mathrm{std\text{-}lin}}$ and $n^{\mathrm{std}}$.
* `Papers.arxiv_2205_04141.exists_const_stdLinComplexity_le_of_poly_log`,
  `Papers.arxiv_2205_04141.exists_stdLinComplexity_le_of_allComplexity_poly_log`:
  multivariate polynomial-logarithmic complexity transfer with constant $C > 0$ depending only on
  $c$, $p$, and $q$.
* `Papers.arxiv_2205_04141.IsExpSPTAll.isExpSPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpSPTAll.isExpSPTStd`,
  `Papers.arxiv_2205_04141.isExpSPTAll_iff_isExpSPTStd`,
  `Papers.arxiv_2205_04141.isExpSPTAll_iff_isExpSPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpPTAll.isExpPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpPTAll.isExpPTStd`,
  `Papers.arxiv_2205_04141.isExpPTAll_iff_isExpPTStd`,
  `Papers.arxiv_2205_04141.isExpPTAll_iff_isExpPTStdLin`:
  equivalences of exponential strong polynomial and polynomial tractability across
  $\Lambda^{\mathrm{all}}$, $\Lambda^{\mathrm{std}}$, and $\Lambda^{\mathrm{std\text{-}lin}}$.
* `Papers.arxiv_2205_04141.exists_const_stdComplexity_le_of_qpt`,
  `Papers.arxiv_2205_04141.exists_stdComplexity_le_of_allComplexity_qpt`,
  `Papers.arxiv_2205_04141.IsExpQPTAll.isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpQPTAll.isExpUWTStd`:
  quasi-polynomial standard complexity bound with constant $C > 0$ depending only on $c$, and the
  implication from `EXP-QPT` for $\Lambda^{\mathrm{all}}$ to `EXP-UWT` for
  $\Lambda^{\mathrm{std\text{-}lin}}$ and $\Lambda^{\mathrm{std}}$.

## Source correspondence

From `20230202-std-exp-tract.tex`:
* Universal $r = 1$ oversampling constant $b \in \mathbb{N}$ from `\label{thm:DKU}` (Section 3):
  `Papers.arxiv_2205_04141.dkuConstantOne`, `Papers.arxiv_2205_04141.dkuConstantOne_def`,
  `Papers.arxiv_2205_04141.one_le_dkuConstantOne`,
  `Papers.arxiv_2205_04141.dkuConstantOne_spec`.
* `\label{thm:main1}` (Theorem 4, Section 3):
  `Papers.arxiv_2205_04141.stdComplexity_le_stdLinComplexity_le_of_allComplexity_le`.
* Introductory `thm-intro` (Section 1), `\label{cor:main}` (Corollary 5, Section 3), and
  Section 2 `EXP-SPT` and `EXP-PT` equivalences:
  `Papers.arxiv_2205_04141.exists_const_stdLinComplexity_le_of_poly_log`,
  `Papers.arxiv_2205_04141.exists_stdLinComplexity_le_of_allComplexity_poly_log`,
  `Papers.arxiv_2205_04141.IsExpSPTAll.isExpSPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpSPTAll.isExpSPTStd`,
  `Papers.arxiv_2205_04141.isExpSPTAll_iff_isExpSPTStd`,
  `Papers.arxiv_2205_04141.isExpSPTAll_iff_isExpSPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpPTAll.isExpPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpPTAll.isExpPTStd`,
  `Papers.arxiv_2205_04141.isExpPTAll_iff_isExpPTStd`,
  `Papers.arxiv_2205_04141.isExpPTAll_iff_isExpPTStdLin`.
* `\label{exp-qpt-to-uwt}` (Corollary 6, Section 3):
  `Papers.arxiv_2205_04141.exists_const_stdComplexity_le_of_qpt`,
  `Papers.arxiv_2205_04141.exists_stdComplexity_le_of_allComplexity_qpt`,
  `Papers.arxiv_2205_04141.IsExpQPTAll.isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpQPTAll.isExpUWTStd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04141

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

/-! ### 1. Universal Oversampling Constant in the $r = 1$ Dolbeault–Krieg–Ullrich Bound -/

/-- Universal natural-number oversampling constant $b \ge 1$ in the $r = 1$ specialization of the
Dolbeault–Krieg–Ullrich linear $L_2$ sampling bound
(`MeasureTheory.exists_nat_linearSamplingWidth_le_tsum_div`). -/
noncomputable def dkuConstantOne.{u, v, w} : ℕ :=
  (exists_nat_linearSamplingWidth_le_tsum_div.{u, v, w}).choose

/-- Definitional unfolding of `dkuConstantOne`. -/
theorem dkuConstantOne_def.{u, v, w} :
    dkuConstantOne.{u, v, w} =
      (exists_nat_linearSamplingWidth_le_tsum_div.{u, v, w}).choose :=
  (rfl)

/-- The universal oversampling constant `dkuConstantOne` satisfies $1 \le b$. -/
theorem one_le_dkuConstantOne.{u, v, w} : 1 ≤ dkuConstantOne.{u, v, w} :=
  (exists_nat_linearSamplingWidth_le_tsum_div.{u, v, w}).choose_spec.1

/-- **Dolbeault–Krieg–Ullrich $\ell_1$ tail inequality** at `b = dkuConstantOne`: for every
separable `𝕜`-Banach space `F` of functions on a nonempty measurable space `(D, μ)` satisfying
`FunctionSpaceL2 𝕜 F D μ` and every integer $n \ge 2$, summability of `linearWidth 𝕜 F D μ` implies
$e_{b n}(F, L_2) \le n^{-1} \sum_{k = 0}^\infty a_{n + k}(F, L_2)$. -/
theorem dkuConstantOne_spec.{u, v, w}
    {𝕜 : Type u} {F : Type v} {D : Type w} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
    [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
    {n : ℕ} (hn : 2 ≤ n) (hsum : Summable (linearWidth 𝕜 F D μ)) :
    linearSamplingWidth 𝕜 F D μ (dkuConstantOne.{u, v, w} * n) ≤
      (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) :=
  (exists_nat_linearSamplingWidth_le_tsum_div.{u, v, w}).choose_spec.2 𝕜 F D μ n hn hsum

/-! ### 2. Single-Space Polylogarithmic Complexity Transfer -/

/-- **Polylogarithmic complexity transfer from $\Lambda^{\mathrm{all}}$ to
$\Lambda^{\mathrm{std\text{-}lin}}$ and $\Lambda^{\mathrm{std}}$** (derived from the
Dolbeault–Krieg–Ullrich sampling bound and Pietsch's linear-to-Gelfand width inequality): for every
separable `𝕜`-Banach space `F` of functions on a nonempty measurable space `(D, μ)` satisfying
`FunctionSpaceL2 𝕜 F D μ`, if $n^{\mathrm{all}}(\varepsilon, F) \le A\,(1 + \ln \varepsilon^{-1})^B$
for all $\varepsilon \in (0, 1)$ with $B > 0$ and $A \ge 1$, then for all $\varepsilon \in (0, 1)$,
$$n^{\mathrm{std}}(\varepsilon, F) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F) \le
3 b A \bigl(\ln(36 A)(1 + B^3)\bigr)^B (1 + \ln \varepsilon^{-1})^B$$
where $b = \mathrm{dkuConstantOne}$. -/
theorem stdComplexity_le_stdLinComplexity_le_of_allComplexity_le.{u, v, w}
    {𝕜 : Type u} {F : Type v} {D : Type w} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
    [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
    {A B : ℝ} (hB : 0 < B) (hA : 1 ≤ A)
    (hall : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤ ENNReal.ofReal (A * (1 + Real.log ε⁻¹) ^ B)) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      stdComplexity 𝕜 F D μ ε ≤ stdLinComplexity 𝕜 F D μ ε ∧
        (stdLinComplexity 𝕜 F D μ ε : ℝ≥0∞) ≤
          ENNReal.ofReal
            ((3 * (dkuConstantOne.{u, v, w} : ℝ) * A *
                (Real.log (36 * A) * (1 + B ^ 3)) ^ B) *
              (1 + Real.log ε⁻¹) ^ B) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hlin_le : ∀ {m : ℕ}, A ≤ (m : ℝ) →
      linearWidth 𝕜 F D μ m ≤
        2 * Real.exp 1 * (Real.sqrt m * Real.exp (-(((m : ℝ) / A) ^ (1 / B)))) := by
    intro m hm
    have hm1 : 1 ≤ m := Nat.one_le_cast.mp (hA.trans hm)
    have hgelf := gelfandWidth_le_exp_of_allComplexity_le_Ioo hA_pos hB hall hm
    calc
      linearWidth 𝕜 F D μ m
        ≤ 2 * Real.sqrt m * gelfandWidth 𝕜 F D μ m :=
          linearWidth_le_two_sqrt_mul_gelfandWidth μ hm1
      _ ≤ 2 * Real.sqrt m * (Real.exp 1 * Real.exp (-(((m : ℝ) / A) ^ (1 / B)))) :=
          mul_le_mul_of_nonneg_left hgelf (by positivity)
      _ = 2 * Real.exp 1 * (Real.sqrt m * Real.exp (-(((m : ℝ) / A) ^ (1 / B)))) := by ring
  have hsum : Summable (linearWidth 𝕜 F D μ) := by
    set N₀ : ℕ := ⌈A⌉₊
    have hmaj : Summable (fun k : ℕ ↦
        2 * Real.exp 1 *
          (Real.sqrt (k + N₀ : ℕ) * Real.exp (-((((k + N₀ : ℕ) : ℝ) / A) ^ (1 / B))))) :=
      ((_root_.summable_nat_add_iff N₀).mpr
        (summable_nat_sqrt_mul_exp_neg_div_rpow hA_pos hB)).mul_left (2 * Real.exp 1)
    have hshift : Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ (k + N₀)) :=
      Summable.of_nonneg_of_le (fun k ↦ linearWidth_nonneg (k + N₀))
        (fun k ↦ hlin_le ((Nat.le_ceil A).trans (by exact_mod_cast Nat.le_add_left N₀ k))) hmaj
    exact (_root_.summable_nat_add_iff N₀).mp hshift
  intro ε hε
  refine ⟨stdComplexity_le_stdLinComplexity ε, ?_⟩
  set b : ℕ := dkuConstantOne.{u, v, w}
  have hb : 1 ≤ b := one_le_dkuConstantOne.{u, v, w}
  obtain ⟨n, hn2, _, hn_ge, hunif, hbn_le⟩ :=
    exists_nat_unified_exp_le_eps hA hB hε.1 hε.2 hb
  have hAMB : A ≤ A * max (3 * B / 2) 1 ^ B :=
    le_mul_of_one_le_right hA_pos.le (Real.one_le_rpow (le_max_right _ _) hB.le)
  have hn_ge_A : A ≤ (n : ℝ) := by linarith
  have hsum_shift : Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ (n + k)) := by
    have h1 : (fun k : ℕ ↦ linearWidth 𝕜 F D μ (k + n)) =
        fun k : ℕ ↦ linearWidth 𝕜 F D μ (n + k) := by
      ext k
      rw [add_comm]
    exact h1 ▸ (_root_.summable_nat_add_iff n).mpr hsum
  have hsum_maj : Summable (fun k : ℕ ↦
      Real.sqrt (n + k : ℕ) * Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) :=
    summable_nat_add_sqrt_mul_exp_neg_div_rpow hA_pos hB n
  have htail_lin :
      ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ≤
        2 * Real.exp 1 *
          ∑' k : ℕ, Real.sqrt (n + k : ℕ) *
            Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B))) := by
    calc
      ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k)
        ≤ ∑' k : ℕ, 2 * Real.exp 1 *
            (Real.sqrt (n + k : ℕ) * Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) :=
          hsum_shift.tsum_le_tsum
            (fun k ↦ hlin_le (hn_ge_A.trans (by exact_mod_cast Nat.le_add_right n k)))
            (hsum_maj.mul_left (2 * Real.exp 1))
      _ = 2 * Real.exp 1 *
            ∑' k : ℕ, Real.sqrt (n + k : ℕ) *
              Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B))) := tsum_mul_left
  have hw_le : linearSamplingWidth 𝕜 F D μ (b * n) ≤ ε := by
    calc
      linearSamplingWidth 𝕜 F D μ (b * n)
        ≤ (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) :=
          dkuConstantOne_spec μ hn2 hsum
      _ ≤ (n : ℝ)⁻¹ * (2 * Real.exp 1 *
            ∑' k : ℕ, Real.sqrt (n + k : ℕ) *
              Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) :=
          mul_le_mul_of_nonneg_left htail_lin (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ *
            (6 * A ^ (1 / B) * B * max (3 * B / 2) 1 * ((n - 1 : ℕ) : ℝ) ^ (3 / 2 - 1 / B) *
              Real.exp (-((((n - 1 : ℕ) : ℝ) / A) ^ (1 / B)))) :=
          mul_le_mul_of_nonneg_left
            (two_mul_exp_one_mul_tsum_sqrt_mul_exp_le hA_pos hB hn_ge)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ 36 * A ^ (1 / 2 : ℝ) * max (B / 2) 1 ^ (max (B / 2) 1 + 1) *
            Real.exp (-(1 / max (B / 2) 1) * (((n - 1 : ℕ) : ℝ) / A) ^ (1 / B)) :=
          inv_nat_mul_tail_bound_le_unified_exp hA hB hn_ge
      _ ≤ ε := hunif
  exact (toENNReal_stdLinComplexity_le_ofReal_iff
    ((Nat.cast_nonneg (b * n)).trans hbn_le)).mpr ⟨b * n, hbn_le, hw_le⟩

/-! ### 3. Multivariate Polynomial and Strong Polynomial Tractability -/

/-- **Multivariate polynomial-logarithmic complexity transfer with universal constant
independence**: for any real exponents $p > 0$, $c > 0$, and $q \ge 0$, there exists $C > 0$
(depending only on $c$, $p$, and $q$, quantified prior to the spaces) such that for every sequence
of separable `𝕜`-Banach spaces $(F_d)_{d \in \mathbb{N}}$ on nonempty measurable spaces
$(D_d, \mu_d)$ satisfying `FunctionSpaceL2 𝕜 (F d) (D d) (μ d)`, if
$n^{\mathrm{all}}(\varepsilon, F_d) \le c\,d^q\,(1 + \ln \varepsilon^{-1})^p$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$, then
$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
C\,d^q\,(1 + \ln d)^p\,(1 + \ln \varepsilon^{-1})^p$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$. -/
theorem exists_const_stdLinComplexity_le_of_poly_log.{u, v, w}
    {p c q : ℝ} (hp : 0 < p) (hc : 0 < c) (hq : 0 ≤ q) :
    ∃ C > (0 : ℝ),
      ∀ (𝕜 : Type u) (F : ℕ → Type v) (D : ℕ → Type w) [RCLike 𝕜]
        [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
        [∀ d, CompleteSpace (F d)] [∀ d, SeparableSpace (F d)]
        [∀ d, MeasurableSpace (D d)] [∀ d, Nonempty (D d)]
        (μ : ∀ d, Measure (D d)) [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)],
        (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (allComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
            ENNReal.ofReal (c * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p)) →
        ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          stdComplexity 𝕜 (F d) (D d) (μ d) ε ≤ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε ∧
            (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
              ENNReal.ofReal
                (C * (d : ℝ) ^ q * (1 + Real.log d) ^ p * (1 + Real.log ε⁻¹) ^ p) := by
  set b : ℕ := dkuConstantOne.{u, v, w}
  have hb_pos : (0 : ℝ) < (b : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_dkuConstantOne.{u, v, w})
  have hlog36c1 : 0 < Real.log (36 * (c + 1)) := Real.log_pos (by linarith)
  have hbase_pos : 0 < (Real.log (36 * (c + 1)) + q) * (1 + p ^ 3) := by positivity
  set C : ℝ := 3 * (b : ℝ) * (c + 1) * ((Real.log (36 * (c + 1)) + q) * (1 + p ^ 3)) ^ p
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun 𝕜 F D _ _ _ _ _ _ _ μ _ hall d hd ε hε ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hdq_ge1 : 1 ≤ (d : ℝ) ^ q := Real.one_le_rpow hd_ge1 hq
  have hdq_pos : 0 < (d : ℝ) ^ q := zero_lt_one.trans_le hdq_ge1
  set A : ℝ := c * (d : ℝ) ^ q + 1
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    nlinarith
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hall_A : ∀ ε' ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 (F d) (D d) (μ d) ε' : ℝ≥0∞) ≤
        ENNReal.ofReal (A * (1 + Real.log ε'⁻¹) ^ p) := by
    intro ε' hε'
    refine (hall d hd ε' hε').trans (ENNReal.ofReal_le_ofReal ?_)
    have hinv : 1 < ε'⁻¹ := (one_lt_inv₀ hε'.1).mpr hε'.2
    have hlog_nn : 0 ≤ 1 + Real.log ε'⁻¹ := by linarith [Real.log_pos hinv]
    exact mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (Real.rpow_nonneg hlog_nn p)
  obtain ⟨hstd_le, hlin_le⟩ :=
    stdComplexity_le_stdLinComplexity_le_of_allComplexity_le (μ d) hp hA1 hall_A ε hε
  refine ⟨hstd_le, hlin_le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hA_le : A ≤ (c + 1) * (d : ℝ) ^ q := by
    dsimp only [A]
    nlinarith
  have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg hd_ge1
  have hlog36A_nn : 0 ≤ Real.log (36 * A) := Real.log_nonneg (by linarith)
  have hlog36A_le : Real.log (36 * A) ≤ (Real.log (36 * (c + 1)) + q) * (1 + Real.log d) := by
    calc
      Real.log (36 * A)
        ≤ Real.log (36 * ((c + 1) * (d : ℝ) ^ q)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log (36 * (c + 1)) + q * Real.log d := by
          rw [← mul_assoc, Real.log_mul (by positivity) hdq_pos.ne', Real.log_rpow hd_pos]
      _ ≤ (Real.log (36 * (c + 1)) + q) * (1 + Real.log d) := by
          nlinarith [mul_nonneg hlog36c1.le hlogd_nn]
  have hrpow_le :
      (Real.log (36 * A) * (1 + p ^ 3)) ^ p ≤
        ((Real.log (36 * (c + 1)) + q) * (1 + p ^ 3)) ^ p * (1 + Real.log d) ^ p := by
    have h1 : Real.log (36 * A) * (1 + p ^ 3) ≤
        ((Real.log (36 * (c + 1)) + q) * (1 + p ^ 3)) * (1 + Real.log d) := by
      calc
        Real.log (36 * A) * (1 + p ^ 3)
          ≤ ((Real.log (36 * (c + 1)) + q) * (1 + Real.log d)) * (1 + p ^ 3) :=
            mul_le_mul_of_nonneg_right hlog36A_le (by positivity)
        _ = ((Real.log (36 * (c + 1)) + q) * (1 + p ^ 3)) * (1 + Real.log d) := by ring
    exact (Real.rpow_le_rpow (by positivity) h1 hp.le).trans_eq
      (Real.mul_rpow hbase_pos.le (by positivity))
  have hinv_eps : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have heps_nn : 0 ≤ (1 + Real.log ε⁻¹) ^ p :=
    Real.rpow_nonneg (by linarith [Real.log_pos hinv_eps]) p
  have h3bA_le : 3 * (b : ℝ) * A ≤ 3 * (b : ℝ) * (c + 1) * (d : ℝ) ^ q := by
    calc
      3 * (b : ℝ) * A ≤ 3 * (b : ℝ) * ((c + 1) * (d : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left hA_le (by positivity)
      _ = 3 * (b : ℝ) * (c + 1) * (d : ℝ) ^ q := by ring
  have hcoeff_le :
      3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + p ^ 3)) ^ p ≤
        C * (d : ℝ) ^ q * (1 + Real.log d) ^ p := by
    calc
      3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + p ^ 3)) ^ p
        ≤ (3 * (b : ℝ) * (c + 1) * (d : ℝ) ^ q) *
            (((Real.log (36 * (c + 1)) + q) * (1 + p ^ 3)) ^ p * (1 + Real.log d) ^ p) :=
          mul_le_mul h3bA_le hrpow_le (by positivity) (by positivity)
      _ = C * (d : ℝ) ^ q * (1 + Real.log d) ^ p := by
          dsimp only [C]
          ring
  exact mul_le_mul_of_nonneg_right hcoeff_le heps_nn

section MultivariatePolyAndQPT

variable {𝕜 : Type*} {F : ℕ → Type*} {D : ℕ → Type*} [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, SeparableSpace (F d)]
  [∀ d, MeasurableSpace (D d)] [∀ d, Nonempty (D d)]

/-- Fixed-family multivariate polynomial-logarithmic complexity transfer: if a sequence of
separable `𝕜`-Banach function spaces $(F_d)_{d \in \mathbb{N}}$ on nonempty measurable spaces
$(D_d, \mu_d)$ satisfies
$n^{\mathrm{all}}(\varepsilon, F_d) \le c\,d^q\,(1 + \ln \varepsilon^{-1})^p$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$ with $p, c > 0$ and $q \ge 0$, then there exists $C > 0$ such that
$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
C\,d^q\,(1 + \ln d)^p\,(1 + \ln \varepsilon^{-1})^p$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$. -/
theorem exists_stdLinComplexity_le_of_allComplexity_poly_log
    (μ : ∀ d, Measure (D d)) [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]
    {p c q : ℝ} (hp : 0 < p) (hc : 0 < c) (hq : 0 ≤ q)
    (hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
        ENNReal.ofReal (c * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p)) :
    ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      stdComplexity 𝕜 (F d) (D d) (μ d) ε ≤ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε ∧
        (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
          ENNReal.ofReal
            (C * (d : ℝ) ^ q * (1 + Real.log d) ^ p * (1 + Real.log ε⁻¹) ^ p) := by
  obtain ⟨C, hC, h⟩ := exists_const_stdLinComplexity_le_of_poly_log hp hc hq
  exact ⟨C, hC, h 𝕜 F D μ hall⟩

section TractabilityEquivalences

variable {μ : ∀ d, Measure (D d)} [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]

/-- **EXP-SPT for $\Lambda^{\mathrm{all}}$ implies EXP-SPT for $\Lambda^{\mathrm{std\text{-}lin}}$**
on sequences of separable Banach function spaces over nonempty domains. -/
theorem IsExpSPTAll.isExpSPTStdLin (h : IsExpSPTAll 𝕜 F D μ) : IsExpSPTStdLin 𝕜 F D μ := by
  rw [isExpSPTAll_def, isExpSPTComplexity_def] at h
  rw [isExpSPTStdLin_def, isExpSPTComplexity_def]
  obtain ⟨c, hc, p, hp, hb⟩ := h
  set A : ℝ := c + 1
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    linarith
  have hb_pos : (0 : ℝ) < (dkuConstantOne : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_dkuConstantOne)
  have hlog_pos : 0 < Real.log (36 * A) := Real.log_pos (by linarith)
  set C : ℝ := 3 * (dkuConstantOne : ℝ) * A * (Real.log (36 * A) * (1 + p ^ 3)) ^ p
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, p, hp, fun d hd ε hε ↦ ?_⟩
  have hall_d : ∀ ε' ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 (F d) (D d) (μ d) ε' : ℝ≥0∞) ≤
        ENNReal.ofReal (A * (1 + Real.log ε'⁻¹) ^ p) := by
    intro ε' hε'
    refine (hb d hd ε' hε').trans (ENNReal.ofReal_le_ofReal ?_)
    have hinv : 1 < ε'⁻¹ := (one_lt_inv₀ hε'.1).mpr hε'.2
    have hlog_nn : 0 ≤ 1 + Real.log ε'⁻¹ := by linarith [Real.log_pos hinv]
    exact mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (Real.rpow_nonneg hlog_nn p)
  exact (stdComplexity_le_stdLinComplexity_le_of_allComplexity_le (μ d) hp hA1 hall_d ε hε).2

/-- **EXP-SPT for $\Lambda^{\mathrm{all}}$ implies EXP-SPT for $\Lambda^{\mathrm{std}}$** on
sequences of separable Banach function spaces over nonempty domains. -/
theorem IsExpSPTAll.isExpSPTStd (h : IsExpSPTAll 𝕜 F D μ) : IsExpSPTStd 𝕜 F D μ :=
  h.isExpSPTStdLin.isExpSPTStd

/-- **Equivalence of EXP-SPT for $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$** on
sequences of separable Banach function spaces over nonempty domains. -/
theorem isExpSPTAll_iff_isExpSPTStd : IsExpSPTAll 𝕜 F D μ ↔ IsExpSPTStd 𝕜 F D μ :=
  ⟨IsExpSPTAll.isExpSPTStd, IsExpSPTStd.isExpSPTAll⟩

/-- **Equivalence of EXP-SPT for $\Lambda^{\mathrm{all}}$ and
$\Lambda^{\mathrm{std\text{-}lin}}$** on sequences of separable Banach function spaces over nonempty
domains. -/
theorem isExpSPTAll_iff_isExpSPTStdLin : IsExpSPTAll 𝕜 F D μ ↔ IsExpSPTStdLin 𝕜 F D μ :=
  ⟨IsExpSPTAll.isExpSPTStdLin, IsExpSPTStdLin.isExpSPTAll⟩

/-- **EXP-PT for $\Lambda^{\mathrm{all}}$ implies EXP-PT for $\Lambda^{\mathrm{std\text{-}lin}}$**
on sequences of separable Banach function spaces over nonempty domains. -/
theorem IsExpPTAll.isExpPTStdLin (h : IsExpPTAll 𝕜 F D μ) : IsExpPTStdLin 𝕜 F D μ := by
  rw [isExpPTAll_def, isExpPTComplexity_def] at h
  rw [isExpPTStdLin_def, isExpPTComplexity_def]
  obtain ⟨c, hc, p, hp, q, hq, hb⟩ := h
  obtain ⟨C, hC, htrans⟩ :=
    exists_stdLinComplexity_le_of_allComplexity_poly_log μ hp hc hq.le hb
  refine ⟨C, hC, p, hp, q + p, add_pos hq hp, fun d hd ε hε ↦ ?_⟩
  refine (htrans d hd ε hε).2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hlogd_le : 1 + Real.log d ≤ (d : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hd_pos]
  have hlogd_nn : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd_ge1]
  have hrpow_le : (1 + Real.log d) ^ p ≤ (d : ℝ) ^ p :=
    Real.rpow_le_rpow hlogd_nn hlogd_le hp.le
  have hinv_eps : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have heps_nn : 0 ≤ (1 + Real.log ε⁻¹) ^ p :=
    Real.rpow_nonneg (by linarith [Real.log_pos hinv_eps]) p
  calc
    C * (d : ℝ) ^ q * (1 + Real.log d) ^ p * (1 + Real.log ε⁻¹) ^ p
      ≤ C * (d : ℝ) ^ q * (d : ℝ) ^ p * (1 + Real.log ε⁻¹) ^ p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) heps_nn
    _ = C * ((d : ℝ) ^ q * (d : ℝ) ^ p) * (1 + Real.log ε⁻¹) ^ p := by ring
    _ = C * (d : ℝ) ^ (q + p) * (1 + Real.log ε⁻¹) ^ p := by rw [← Real.rpow_add hd_pos]

/-- **EXP-PT for $\Lambda^{\mathrm{all}}$ implies EXP-PT for $\Lambda^{\mathrm{std}}$** on sequences
of separable Banach function spaces over nonempty domains. -/
theorem IsExpPTAll.isExpPTStd (h : IsExpPTAll 𝕜 F D μ) : IsExpPTStd 𝕜 F D μ :=
  h.isExpPTStdLin.isExpPTStd

/-- **Equivalence of EXP-PT for $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$** on sequences
of separable Banach function spaces over nonempty domains. -/
theorem isExpPTAll_iff_isExpPTStd : IsExpPTAll 𝕜 F D μ ↔ IsExpPTStd 𝕜 F D μ :=
  ⟨IsExpPTAll.isExpPTStd, IsExpPTStd.isExpPTAll⟩

/-- **Equivalence of EXP-PT for $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std\text{-}lin}}$**
on sequences of separable Banach function spaces over nonempty domains. -/
theorem isExpPTAll_iff_isExpPTStdLin : IsExpPTAll 𝕜 F D μ ↔ IsExpPTStdLin 𝕜 F D μ :=
  ⟨IsExpPTAll.isExpPTStdLin, IsExpPTStdLin.isExpPTAll⟩

end TractabilityEquivalences

end MultivariatePolyAndQPT

/-! ### 4. Quasi-Polynomial Complexity Bound and Uniform Weak Tractability -/

/-- **Quasi-polynomial complexity transfer with constant $C > 0$ depending only on $c$**: for every
$c > 0$, there exists $C > 0$ (quantified prior to $t$ and the spaces, hence depending only on $c$)
such that for every $t > 0$ and every sequence of separable `𝕜`-Banach spaces
$(F_d)_{d \in \mathbb{N}}$ on nonempty measurable spaces $(D_d, \mu_d)$ satisfying
`FunctionSpaceL2 𝕜 (F d) (D d) (μ d)`, if
$n^{\mathrm{all}}(\varepsilon, F_d) \le c\,\exp(t\,\ln_+ d\,\ln_+ \ln_+ \varepsilon^{-1})$ for all
$d \ge 1$ and $\varepsilon \in (0, 1)$, then for every $d \in \mathbb{N}$ satisfying
$(\mathrm{e} + 1 / c)^{1 / t}\,\mathrm{e}^{-1} < d$ and every $\varepsilon \in (0, 1)$,
$$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
c\,\exp\Bigl(t\,\ln_+ d\,\bigl(\ln_+ \ln_+ \varepsilon^{-1} + 4 \ln(t\,\ln_+ d) + C\bigr)\Bigr).$$
-/
theorem exists_const_stdComplexity_le_of_qpt.{u, v, w}
    {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ),
      ∀ {t : ℝ}, 0 < t →
        ∀ (𝕜 : Type u) (F : ℕ → Type v) (D : ℕ → Type w) [RCLike 𝕜]
          [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
          [∀ d, CompleteSpace (F d)] [∀ d, SeparableSpace (F d)]
          [∀ d, MeasurableSpace (D d)] [∀ d, Nonempty (D d)]
          (μ : ∀ d, Measure (D d)) [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)],
          (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
            (allComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
              ENNReal.ofReal
                (c * Real.exp (t * logPlus d * logPlus (logPlus ε⁻¹)))) →
          ∀ d : ℕ, (Real.exp 1 + 1 / c) ^ (1 / t) * (Real.exp 1)⁻¹ < (d : ℝ) →
            ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
              stdComplexity 𝕜 (F d) (D d) (μ d) ε ≤
                stdLinComplexity 𝕜 (F d) (D d) (μ d) ε ∧
                (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
                  ENNReal.ofReal
                    (c * Real.exp
                      (t * logPlus d *
                        (logPlus (logPlus ε⁻¹) +
                          4 * Real.log (t * logPlus d) + C))) := by
  set b : ℕ := dkuConstantOne.{u, v, w}
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr one_le_dkuConstantOne.{u, v, w}
  have hlog3b : 0 < Real.log (3 * (b : ℝ)) := Real.log_pos (by linarith)
  set K_c : ℝ := 2 * (|Real.log (36 * c)| + 1)
  have hKc_gt1 : 1 < K_c := by
    have habs : 0 ≤ |Real.log (36 * c)| := abs_nonneg _
    dsimp only [K_c]
    linarith
  have hKc_pos : 0 < K_c := zero_lt_one.trans hKc_gt1
  have hlogKc : 0 < Real.log K_c := Real.log_pos hKc_gt1
  set C : ℝ := Real.log (3 * (b : ℝ)) + Real.log K_c
  refine ⟨C, add_pos hlog3b hlogKc, fun {t} ht 𝕜 F D _ _ _ _ _ _ _ μ _ hall d hd_thresh ε hε ↦ ?_⟩
  have hthresh_pos : 0 < (Real.exp 1 + 1 / c) ^ (1 / t) * (Real.exp 1)⁻¹ := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := hthresh_pos.trans hd_thresh
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.cast_pos.mp hd_pos)
  set B : ℝ := t * logPlus d
  set A : ℝ := c * Real.exp B
  have hexpB_eq : Real.exp B = (Real.exp 1 * (d : ℝ)) ^ t := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (Real.exp_ne_zero 1) hd_pos.ne',
      Real.log_exp]
    dsimp only [B]
    rw [logPlus_def]
    ring_nf
  have hexp1_mul_lt : (Real.exp 1 + 1 / c) ^ (1 / t) < Real.exp 1 * (d : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hd_thresh (Real.exp_pos 1)
    rwa [inv_mul_cancel_right₀ (Real.exp_ne_zero 1), mul_comm (d : ℝ)] at hmul
  have hexpB_gt : Real.exp 1 + 1 / c < Real.exp B := by
    rw [hexpB_eq]
    have hlhs : (((Real.exp 1 + 1 / c) ^ (1 / t)) ^ t) = Real.exp 1 + 1 / c := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht.ne', Real.rpow_one]
    exact hlhs ▸ Real.rpow_lt_rpow (by positivity) hexp1_mul_lt ht
  have hB_gt1 : 1 < B :=
    Real.exp_lt_exp.mp ((lt_add_of_pos_right (Real.exp 1) (by positivity)).trans hexpB_gt)
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have hA_gt1 : 1 < A := by
    have hmul := mul_lt_mul_of_pos_left hexpB_gt hc
    have hlhs : c * (Real.exp 1 + 1 / c) = c * Real.exp 1 + 1 := by
      field_simp [hc.ne']
    have hce : 0 < c * Real.exp 1 := by positivity
    dsimp only [A]
    linarith
  have hall_AB : ∀ ε' ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 (F d) (D d) (μ d) ε' : ℝ≥0∞) ≤
        ENNReal.ofReal (A * (1 + Real.log ε'⁻¹) ^ B) := by
    intro ε' hε'
    refine (hall d hd1 ε' hε').trans_eq ?_
    congr 1
    have hinv : 1 < ε'⁻¹ := (one_lt_inv₀ hε'.1).mpr hε'.2
    have hL_pos : 0 < logPlus ε'⁻¹ := logPlus_pos hinv.le
    calc
      c * Real.exp (t * logPlus d * logPlus (logPlus ε'⁻¹))
        = c * Real.exp (B + Real.log (logPlus ε'⁻¹) * B) := by
          dsimp only [B]
          rw [logPlus_def (logPlus ε'⁻¹)]
          ring_nf
      _ = c * (Real.exp B * Real.exp (Real.log (logPlus ε'⁻¹) * B)) := by
          rw [Real.exp_add]
      _ = A * (1 + Real.log ε'⁻¹) ^ B := by
          rw [← Real.rpow_def_of_pos hL_pos]
          dsimp only [A]
          rw [logPlus_def ε'⁻¹]
          ring
  obtain ⟨hstd_le, hlin_le⟩ :=
    stdComplexity_le_stdLinComplexity_le_of_allComplexity_le (μ d) hB_pos hA_gt1.le hall_AB ε hε
  refine ⟨hstd_le, hlin_le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hlog36A_eq : Real.log (36 * A) = Real.log (36 * c) + B := by
    dsimp only [A]
    rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_ne_zero B), Real.log_exp]
  have hlog36A_pos : 0 < Real.log (36 * A) := Real.log_pos (by linarith)
  have hlog36A_le : Real.log (36 * A) ≤ (|Real.log (36 * c)| + 1) * B := by
    rw [hlog36A_eq]
    have habs_le : Real.log (36 * c) ≤ |Real.log (36 * c)| := le_abs_self _
    have habs_nn : 0 ≤ |Real.log (36 * c)| := abs_nonneg _
    nlinarith
  have h1B3_le : 1 + B ^ 3 ≤ 2 * B ^ 3 := by
    have hB3 : 1 < B ^ 3 := one_lt_pow₀ hB_gt1 (by norm_num)
    linarith
  have hbase_le : Real.log (36 * A) * (1 + B ^ 3) ≤ K_c * B ^ (4 : ℕ) := by
    calc
      Real.log (36 * A) * (1 + B ^ 3)
        ≤ ((|Real.log (36 * c)| + 1) * B) * (2 * B ^ 3) :=
          mul_le_mul hlog36A_le h1B3_le (by positivity) (by positivity)
      _ = K_c * B ^ (4 : ℕ) := by
          dsimp only [K_c]
          ring
  have hrpow_le :
      (Real.log (36 * A) * (1 + B ^ 3)) ^ B ≤
        Real.exp (B * (Real.log K_c + 4 * Real.log B)) := by
    calc
      (Real.log (36 * A) * (1 + B ^ 3)) ^ B
        ≤ (K_c * B ^ (4 : ℕ)) ^ B := Real.rpow_le_rpow (by positivity) hbase_le hB_pos.le
      _ = Real.exp (Real.log (K_c * B ^ (4 : ℕ)) * B) := Real.rpow_def_of_pos (by positivity) B
      _ = Real.exp (B * (Real.log K_c + 4 * Real.log B)) := by
          rw [Real.log_mul hKc_pos.ne' (pow_ne_zero 4 hB_pos.ne'), Real.log_pow]
          ring_nf
  have h3b_le : 3 * (b : ℝ) ≤ Real.exp (B * Real.log (3 * (b : ℝ))) := by
    calc
      3 * (b : ℝ) = Real.exp (Real.log (3 * (b : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (B * Real.log (3 * (b : ℝ))) :=
          Real.exp_le_exp.mpr (le_mul_of_one_le_left hlog3b.le hB_gt1.le)
  have hinv_eps : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have hL_pos : 0 < logPlus ε⁻¹ := logPlus_pos hinv_eps.le
  have heps_eq : (1 + Real.log ε⁻¹) ^ B = Real.exp (B * Real.log (logPlus ε⁻¹)) := by
    rw [← logPlus_def ε⁻¹, Real.rpow_def_of_pos hL_pos, mul_comm]
  have heps_nn : 0 ≤ (1 + Real.log ε⁻¹) ^ B := by
    rw [heps_eq]
    positivity
  calc
    (3 * (b : ℝ) * A * (Real.log (36 * A) * (1 + B ^ 3)) ^ B) * (1 + Real.log ε⁻¹) ^ B
      = c * ((3 * (b : ℝ)) * (Real.log (36 * A) * (1 + B ^ 3)) ^ B) *
          Real.exp B * (1 + Real.log ε⁻¹) ^ B := by
        dsimp only [A]
        ring
    _ ≤ c * (Real.exp (B * Real.log (3 * (b : ℝ))) *
          Real.exp (B * (Real.log K_c + 4 * Real.log B))) *
          Real.exp B * (1 + Real.log ε⁻¹) ^ B := by
        gcongr
    _ = c * Real.exp (B * (logPlus (logPlus ε⁻¹) + 4 * Real.log B + C)) := by
        rw [heps_eq, logPlus_def (logPlus ε⁻¹)]
        dsimp only [C]
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring

section FixedFamilyQPT

variable {𝕜 : Type*} {F : ℕ → Type*} {D : ℕ → Type*} [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, SeparableSpace (F d)]
  [∀ d, MeasurableSpace (D d)] [∀ d, Nonempty (D d)]

/-- Fixed-family quasi-polynomial complexity transfer: if a sequence of separable `𝕜`-Banach
function spaces $(F_d)_{d \in \mathbb{N}}$ on nonempty measurable spaces $(D_d, \mu_d)$ satisfies
$n^{\mathrm{all}}(\varepsilon, F_d) \le c\,\exp(t\,\ln_+ d\,\ln_+ \ln_+ \varepsilon^{-1})$ for all
$d \ge 1$ and $\varepsilon \in (0, 1)$ with $c, t > 0$, then there exists $C > 0$ such that for all
$d \in \mathbb{N}$ with $(\mathrm{e} + 1 / c)^{1 / t}\,\mathrm{e}^{-1} < d$ and all
$\varepsilon \in (0, 1)$,
$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
c\,\exp\bigl(t\,\ln_+ d\,(\ln_+ \ln_+ \varepsilon^{-1} + 4 \ln(t\,\ln_+ d) + C)\bigr)$. -/
theorem exists_stdComplexity_le_of_allComplexity_qpt
    (μ : ∀ d, Measure (D d)) [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
        ENNReal.ofReal (c * Real.exp (t * logPlus d * logPlus (logPlus ε⁻¹)))) :
    ∃ C > (0 : ℝ), ∀ d : ℕ, (Real.exp 1 + 1 / c) ^ (1 / t) * (Real.exp 1)⁻¹ < (d : ℝ) →
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        stdComplexity 𝕜 (F d) (D d) (μ d) ε ≤ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε ∧
          (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
            ENNReal.ofReal
              (c * Real.exp
                (t * logPlus d *
                  (logPlus (logPlus ε⁻¹) + 4 * Real.log (t * logPlus d) + C))) := by
  obtain ⟨C, hC, h⟩ := exists_const_stdComplexity_le_of_qpt hc
  exact ⟨C, hC, h ht 𝕜 F D μ hall⟩

end FixedFamilyQPT

section QPTCalculus

private lemma logPlus_le_const_mul_rpow {u γ : ℝ} (hu : 1 ≤ u) (hγ : 0 < γ) :
    logPlus u ≤ (1 + 1 / γ) * u ^ γ := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hur_pos : 0 < u ^ γ := Real.rpow_pos_of_pos hu_pos γ
  have hur_ge1 : 1 ≤ u ^ γ := Real.one_le_rpow hu hγ.le
  have hlog_eq : γ * Real.log u = Real.log (u ^ γ) := (Real.log_rpow hu_pos γ).symm
  have hlog_le : γ * Real.log u ≤ u ^ γ := by
    linarith [Real.log_le_sub_one_of_pos hur_pos]
  have hdiv : Real.log u ≤ (1 / γ) * u ^ γ := by
    rw [one_div_mul_eq_div, le_div_iff₀' hγ]
    exact hlog_le
  rw [logPlus_def]
  nlinarith

private lemma log_toNat_le_of_toENNReal_le_exp {x : ℕ∞} {c E : ℝ} (hc : 1 ≤ c) (hE : 0 ≤ E)
    (hb : (x : ℝ≥0∞) ≤ ENNReal.ofReal (c * Real.exp E)) :
    Real.log ((max (ENat.toNat x) 1 : ℕ) : ℝ) ≤ Real.log c + E := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
  set N : ℕ := ENat.toNat x
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · rw [hN0, max_eq_right zero_le_one, Nat.cast_one, Real.log_one]
    linarith
  · rw [max_eq_left hN_pos]
    have hx_top : x ≠ ⊤ := ENat.toENNReal_ne_top.mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
    have hN_le : (N : ℝ) ≤ c * Real.exp E := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rwa [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.natCast_toNat hx_top]
    calc
      Real.log (N : ℝ)
        ≤ Real.log (c * Real.exp E) := Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_le
      _ = Real.log c + E := by rw [Real.log_mul hc_pos.ne' (Real.exp_ne_zero E), Real.log_exp]

private lemma qpt_threshold_lt_one {c' t' : ℝ} (hc' : 1 ≤ c') (ht' : 2 ≤ t') :
    (Real.exp 1 + 1 / c') ^ (1 / t') * (Real.exp 1)⁻¹ < 1 := by
  have hc'_pos : 0 < c' := zero_lt_one.trans_le hc'
  have ht'_pos : 0 < t' := by linarith
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hbase_ge1 : 1 ≤ Real.exp 1 + 1 / c' := by
    have : 0 < 1 / c' := by positivity
    linarith
  have hbase_lt_sq : Real.exp 1 + 1 / c' < Real.exp 1 ^ (2 : ℕ) := by
    have hinv_le1 : 1 / c' ≤ 1 := div_le_one_of_le₀ hc' hc'_pos.le
    nlinarith
  have hexp_le_half : 1 / t' ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le zero_lt_two ht'
  have hrpow_lt : (Real.exp 1 + 1 / c') ^ (1 / t') < Real.exp 1 := by
    calc
      (Real.exp 1 + 1 / c') ^ (1 / t')
        ≤ (Real.exp 1 + 1 / c') ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le_half
      _ < (Real.exp 1 ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hbase_lt_sq (by norm_num)
      _ = Real.exp 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos 1).le]
          norm_num
  have hmul := mul_lt_mul_of_pos_right hrpow_lt (inv_pos.mpr (Real.exp_pos 1))
  rwa [mul_inv_cancel₀ (Real.exp_ne_zero 1)] at hmul

private lemma rpow_sum_ge_of_add_inv_ge {R α β ε : ℝ} {d : ℕ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd : 1 ≤ d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hVle : 2 * max (R ^ (1 / α)) (Real.exp (R ^ (1 / β))) ≤ (d : ℝ) + ε⁻¹) :
    R ≤ (d : ℝ) ^ α + (logPlus ε⁻¹) ^ β := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hinv_eps : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have hL_ge1 : 1 ≤ logPlus ε⁻¹ := one_le_logPlus hinv_eps.le
  have hmax_le : max (R ^ (1 / α)) (Real.exp (R ^ (1 / β))) ≤ ((d : ℝ) + ε⁻¹) / 2 := by
    linarith
  rcases le_total (d : ℝ) ε⁻¹ with hdε | hεd
  · have hexp_le : Real.exp (R ^ (1 / β)) ≤ ε⁻¹ :=
      (le_max_right _ _).trans (hmax_le.trans (by linarith))
    have hlog_R : R ^ (1 / β) ≤ logPlus ε⁻¹ := by
      have h1 : R ^ (1 / β) ≤ Real.log ε⁻¹ := by
        rw [← Real.log_exp (R ^ (1 / β))]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      rw [logPlus_def]
      linarith
    have hpow_R : R ≤ (logPlus ε⁻¹) ^ β := by
      calc
        R = (R ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hR.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
        _ ≤ (logPlus ε⁻¹) ^ β := Real.rpow_le_rpow (by positivity) hlog_R hβ.le
    exact hpow_R.trans (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) α))
  · have hr_le : R ^ (1 / α) ≤ (d : ℝ) :=
      (le_max_left _ _).trans (hmax_le.trans (by linarith))
    have hpow_R : R ≤ (d : ℝ) ^ α := by
      calc
        R = (R ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hR.le, one_div_mul_cancel hα.ne', Real.rpow_one]
        _ ≤ (d : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hr_le hα.le
    exact hpow_R.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) β))

private lemma isExpUWTComplexity_of_qpt_log_bound {nx : ℝ → ℕ → ℕ∞} {c' t' C' : ℝ}
    (hc'1 : 1 ≤ c') (ht'2 : 2 ≤ t') (hC' : 0 < C')
    (hbound : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (nx ε d : ℝ≥0∞) ≤
        ENNReal.ofReal
          (c' * Real.exp
            (t' * logPlus d *
              (logPlus (logPlus ε⁻¹) + 4 * Real.log (t' * logPlus d) + C')))) :
    IsExpUWTComplexity nx := by
  have ht'_pos : 0 < t' := by linarith
  rw [isExpUWTComplexity_iff]
  refine ⟨fun d hd ε hε ↦ ENat.toENNReal_ne_top.mp
    ((hbound d hd ε hε).trans_lt ENNReal.ofReal_lt_top).ne, fun α hα β hβ η hη ↦ ?_⟩
  set M : ℝ := t' + 4 * t' ^ 2 + C' * t'
  have hM_pos : 0 < M := by positivity
  set K : ℝ := Real.log c' + M * (1 + 1 / (α / 8)) ^ 2 * (1 + 1 / (β / 4))
  have hlogc'_nn : 0 ≤ Real.log c' := Real.log_nonneg hc'1
  have hK_pos : 0 < K := by positivity
  set R : ℝ := (K / η) ^ (2 : ℕ)
  have hR_pos : 0 < R := by positivity
  set V : ℝ := 2 * max (R ^ (1 / α)) (Real.exp (R ^ (1 / β)))
  refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hinv_eps : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  set L : ℝ := logPlus ε⁻¹
  have hL_ge1 : 1 ≤ L := one_le_logPlus hinv_eps.le
  set D_denom : ℝ := (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β
  have hD_eq : D_denom = (d : ℝ) ^ α + L ^ β := by
    dsimp only [D_denom, L]
    rw [logPlus_def]
  have hD_gt1 : 1 < D_denom := by
    rw [hD_eq]
    have h1 : 1 ≤ (d : ℝ) ^ α := Real.one_le_rpow hd_ge1 hα.le
    have h2 : 1 ≤ L ^ β := Real.one_le_rpow hL_ge1 hβ.le
    linarith
  have hD_pos : 0 < D_denom := zero_lt_one.trans hD_gt1
  set E : ℝ :=
    t' * logPlus d * (logPlus L + 4 * Real.log (t' * logPlus d) + C')
  have hlogd_ge1 : 1 ≤ logPlus d := one_le_logPlus hd_ge1
  have hlogL_ge1 : 1 ≤ logPlus L := one_le_logPlus hL_ge1
  have ht'logd_ge2 : 2 ≤ t' * logPlus d := by nlinarith
  have hlog_t'd_nn : 0 ≤ Real.log (t' * logPlus d) := Real.log_nonneg (by linarith)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hlog_t'd_le : Real.log (t' * logPlus d) ≤ t' * logPlus d := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t' * logPlus d)]
  have hE_le : E ≤ M * (logPlus d) ^ 2 * logPlus L := by
    have h1 : E ≤ t' * logPlus d * (logPlus L + 4 * (t' * logPlus d) + C') := by
      dsimp only [E]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : logPlus d ≤ (logPlus d) ^ 2 := by nlinarith
    have hprod1 : logPlus d * logPlus L ≤ (logPlus d) ^ 2 * logPlus L :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hprod2 : (logPlus d) ^ 2 ≤ (logPlus d) ^ 2 * logPlus L :=
      le_mul_of_one_le_right (by positivity) hlogL_ge1
    have hprod3 : logPlus d ≤ (logPlus d) ^ 2 * logPlus L :=
      hsq.trans hprod2
    calc
      E ≤ t' * logPlus d * (logPlus L + 4 * (t' * logPlus d) + C') := h1
      _ = t' * (logPlus d * logPlus L) + 4 * t' ^ 2 * (logPlus d) ^ 2 +
            (C' * t') * logPlus d := by ring
      _ ≤ t' * ((logPlus d) ^ 2 * logPlus L) +
            4 * t' ^ 2 * ((logPlus d) ^ 2 * logPlus L) +
            (C' * t') * ((logPlus d) ^ 2 * logPlus L) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprod1 ht'_pos.le)
          (mul_le_mul_of_nonneg_left hprod2 (by positivity)))
          (mul_le_mul_of_nonneg_left hprod3 (by positivity))
      _ = M * (logPlus d) ^ 2 * logPlus L := by
        dsimp only [M]
        ring
  have hd_rpow : (logPlus d) ^ 2 ≤ (1 + 1 / (α / 8)) ^ 2 * D_denom ^ (1 / 4 : ℝ) := by
    have h1 := logPlus_le_const_mul_rpow hd_ge1 (by positivity : 0 < α / 8)
    have hsq : (logPlus d) ^ 2 ≤
        ((1 + 1 / (α / 8)) * (d : ℝ) ^ (α / 8)) * ((1 + 1 / (α / 8)) * (d : ℝ) ^ (α / 8)) :=
      (sq (logPlus d)).symm ▸ mul_le_mul h1 h1 (by positivity) (by positivity)
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
    have hd_add : (d : ℝ) ^ (α / 8) * (d : ℝ) ^ (α / 8) = (d : ℝ) ^ (α / 4) := by
      rw [← Real.rpow_add hd_pos]
      congr 1
      ring
    have hd_quarter : (d : ℝ) ^ (α / 4) ≤ D_denom ^ (1 / 4 : ℝ) := by
      have heq : (d : ℝ) ^ (α / 4) = ((d : ℝ) ^ α) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hd_pos.le]
        congr 1
        ring
      rw [heq, hD_eq]
      exact Real.rpow_le_rpow (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) β)) (by norm_num)
    calc
      (logPlus d) ^ 2
        ≤ (1 + 1 / (α / 8)) ^ 2 * ((d : ℝ) ^ (α / 8) * (d : ℝ) ^ (α / 8)) := by
          linarith [hsq, (by ring : ((1 + 1 / (α / 8)) * (d : ℝ) ^ (α / 8)) *
            ((1 + 1 / (α / 8)) * (d : ℝ) ^ (α / 8)) =
            (1 + 1 / (α / 8)) ^ 2 * ((d : ℝ) ^ (α / 8) * (d : ℝ) ^ (α / 8)))]
      _ = (1 + 1 / (α / 8)) ^ 2 * (d : ℝ) ^ (α / 4) := by rw [hd_add]
      _ ≤ (1 + 1 / (α / 8)) ^ 2 * D_denom ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hd_quarter (by positivity)
  have hL_rpow : logPlus L ≤ (1 + 1 / (β / 4)) * D_denom ^ (1 / 4 : ℝ) := by
    have h1 := logPlus_le_const_mul_rpow hL_ge1 (by positivity : 0 < β / 4)
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
    have hL_quarter : L ^ (β / 4) ≤ D_denom ^ (1 / 4 : ℝ) := by
      have heq : L ^ (β / 4) = (L ^ β) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hL_pos.le]
        congr 1
        ring
      rw [heq, hD_eq]
      exact Real.rpow_le_rpow (by positivity)
        (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) α)) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left hL_quarter (by positivity))
  have hD_quart_mul : D_denom ^ (1 / 4 : ℝ) * D_denom ^ (1 / 4 : ℝ) = D_denom ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hD_pos]
    congr 1
    norm_num
  have hlog_le :
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) ≤ K * D_denom ^ (1 / 2 : ℝ) := by
    have h1 := log_toNat_le_of_toENNReal_le_exp hc'1 hE_nn (hbound d hd ε hε)
    have hprod_le :
        (logPlus d) ^ 2 * logPlus L ≤
          (1 + 1 / (α / 8)) ^ 2 * (1 + 1 / (β / 4)) * D_denom ^ (1 / 2 : ℝ) := by
      calc
        (logPlus d) ^ 2 * logPlus L
          ≤ ((1 + 1 / (α / 8)) ^ 2 * D_denom ^ (1 / 4 : ℝ)) *
              ((1 + 1 / (β / 4)) * D_denom ^ (1 / 4 : ℝ)) :=
            mul_le_mul hd_rpow hL_rpow (by positivity) (by positivity)
        _ = (1 + 1 / (α / 8)) ^ 2 * (1 + 1 / (β / 4)) *
              (D_denom ^ (1 / 4 : ℝ) * D_denom ^ (1 / 4 : ℝ)) := by ring
        _ = (1 + 1 / (α / 8)) ^ 2 * (1 + 1 / (β / 4)) * D_denom ^ (1 / 2 : ℝ) := by
            rw [hD_quart_mul]
    have hD_half_ge1 : 1 ≤ D_denom ^ (1 / 2 : ℝ) := Real.one_le_rpow hD_gt1.le (by norm_num)
    have hlogc'_le : Real.log c' ≤ Real.log c' * D_denom ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right hlogc'_nn hD_half_ge1
    calc
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ)
        ≤ Real.log c' + E := h1
      _ ≤ Real.log c' + M * ((logPlus d) ^ 2 * logPlus L) := by linarith
      _ ≤ Real.log c' * D_denom ^ (1 / 2 : ℝ) +
            M * ((1 + 1 / (α / 8)) ^ 2 * (1 + 1 / (β / 4)) * D_denom ^ (1 / 2 : ℝ)) :=
          add_le_add hlogc'_le (mul_le_mul_of_nonneg_left hprod_le hM_pos.le)
      _ = K * D_denom ^ (1 / 2 : ℝ) := by
          dsimp only [K]
          ring
  have hR_le_D : R ≤ D_denom := by
    rw [hD_eq]
    exact rpow_sum_ge_of_add_inv_ge hR_pos hα hβ hd hε hVle
  have hK_eta_le : K / η ≤ D_denom ^ (1 / 2 : ℝ) := by
    have hlhs : R ^ (1 / 2 : ℝ) = K / η := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    exact hlhs ▸ Real.rpow_le_rpow hR_pos.le hR_le_D (by norm_num)
  have hD_split : D_denom = D_denom ^ (1 / 2 : ℝ) * D_denom ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hD_pos]
    norm_num
  have hD_half_pos : 0 < D_denom ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hD_pos _
  calc
    Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) / D_denom
      ≤ (K * D_denom ^ (1 / 2 : ℝ)) / D_denom :=
        div_le_div_of_nonneg_right hlog_le hD_pos.le
    _ = (K * D_denom ^ (1 / 2 : ℝ)) / (D_denom ^ (1 / 2 : ℝ) * D_denom ^ (1 / 2 : ℝ)) := by
        rw [← hD_split]
    _ = K / D_denom ^ (1 / 2 : ℝ) :=
        mul_div_mul_right K (D_denom ^ (1 / 2 : ℝ)) hD_half_pos.ne'
    _ ≤ K / (K / η) := div_le_div_of_nonneg_left hK_pos.le (div_pos hK_pos hη) hK_eta_le
    _ = η := div_div_cancel₀ hK_pos.ne'

end QPTCalculus

section QPTToUWT

variable {𝕜 : Type*} {F : ℕ → Type*} {D : ℕ → Type*} [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, SeparableSpace (F d)]
  [∀ d, MeasurableSpace (D d)] [∀ d, Nonempty (D d)]
  {μ : ∀ d, Measure (D d)} [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]

/-- **EXP-QPT for $\Lambda^{\mathrm{all}}$ implies EXP-UWT for
$\Lambda^{\mathrm{std\text{-}lin}}$** on sequences of separable Banach function spaces over
nonempty domains. -/
theorem IsExpQPTAll.isExpUWTStdLin (h : IsExpQPTAll 𝕜 F D μ) : IsExpUWTStdLin 𝕜 F D μ := by
  rw [isExpQPTAll_def, isExpQPTComplexity_iff_logPlus] at h
  obtain ⟨c, _, t, _, hb⟩ := h
  set c' : ℝ := max c 1
  set t' : ℝ := max t 2
  have hc'1 : 1 ≤ c' := le_max_right c 1
  have hc'_pos : 0 < c' := zero_lt_one.trans_le hc'1
  have ht'2 : 2 ≤ t' := le_max_right t 2
  have ht'_pos : 0 < t' := by linarith
  have hall' : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity 𝕜 (F d) (D d) (μ d) ε : ℝ≥0∞) ≤
        ENNReal.ofReal (c' * Real.exp (t' * logPlus d * logPlus (logPlus ε⁻¹))) := by
    intro d hd ε hε
    refine (hb d hd ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
    have h1 : 0 ≤ logPlus d := logPlus_nonneg hd_ge1
    have h2 : 0 ≤ logPlus (logPlus ε⁻¹) :=
      logPlus_nonneg (one_le_logPlus hinv.le)
    have hexp_le :
        Real.exp (t * logPlus d * logPlus (logPlus ε⁻¹)) ≤
          Real.exp (t' * logPlus d * logPlus (logPlus ε⁻¹)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left t 2) h1) h2)
    exact mul_le_mul (le_max_left c 1) hexp_le (Real.exp_nonneg _) hc'_pos.le
  obtain ⟨C', hC', hqpt_std⟩ :=
    exists_stdComplexity_le_of_allComplexity_qpt μ hc'_pos ht'_pos hall'
  have hthresh_lt1 : (Real.exp 1 + 1 / c') ^ (1 / t') * (Real.exp 1)⁻¹ < 1 :=
    qpt_threshold_lt_one hc'1 ht'2
  rw [isExpUWTStdLin_def]
  exact isExpUWTComplexity_of_qpt_log_bound hc'1 ht'2 hC' fun d hd ε hε ↦
    (hqpt_std d (hthresh_lt1.trans_le (Nat.one_le_cast.mpr hd)) ε hε).2

/-- **EXP-QPT for $\Lambda^{\mathrm{all}}$ implies EXP-UWT for $\Lambda^{\mathrm{std}}$** on
sequences of separable Banach function spaces over nonempty domains. -/
theorem IsExpQPTAll.isExpUWTStd (h : IsExpQPTAll 𝕜 F D μ) : IsExpUWTStd 𝕜 F D μ :=
  h.isExpUWTStdLin.isExpUWTStd

end QPTToUWT

end Papers.arxiv_2205_04141
