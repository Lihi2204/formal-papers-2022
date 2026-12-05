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

public import Papers.arxiv_2205_04141.AnalyticWitness
public import Papers.arxiv_2205_04141.PolynomialAndQuasiPolynomial
public import Papers.arxiv_2205_04141.WeakTractability

/-!
# Exponential Tractability of Multivariate Analytic Functions on the Unit Torus

This module instantiates the exponential tractability theory of multivariate $L_2$-approximation
on the infinite-dimensional family of weighted Hilbert spaces of analytic trigonometric series on
the unit torus `UnitAddTorus (Fin (max d 1))` ($= \mathbb{T}^d$ for every $d \ge 1$) equipped with
normalized Haar measure `volume`:

1. **Gelfand complexity bounds and strict dimension dependence**
   (`Papers.arxiv_2205_04141.allComplexity_analyticTorus_le`,
   `Papers.arxiv_2205_04141.le_allComplexity_analyticTorus_exp_neg_two`,
   `Papers.arxiv_2205_04141.not_isExpSPTAll_analyticTorus`): under standard Lean axioms, the
   worst-case linear information complexity satisfies $n^{\mathrm{all}}(\varepsilon, F_d) \le
   d\,(1 + \ln \varepsilon^{-1})$ for all $d \ge 1$ and $\varepsilon \in (0, 1)$, while
   $d \le n^{\mathrm{all}}(\mathrm{e}^{-2}, F_d)$ for all $d \ge 1$, ruling out `EXP-SPT` even
   under arbitrary continuous linear measurements $\Lambda^{\mathrm{all}}$.
2. **Exponential tractability under arbitrary continuous linear information**
   (`Papers.arxiv_2205_04141.isExpPTAll_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpQPTAll_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpUWTAll_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpWTAll_analyticTorus`): the analytic torus family satisfies
   `EXP-PT` (with $C = p = q = 1$), `EXP-QPT`, `EXP-UWT`, and `EXP-WT` under
   $\Lambda^{\mathrm{all}}$ under standard Lean axioms.
3. **Standard-sampling complexity bounds and tractability transfers on $\mathbb{T}^d$**
   (`Papers.arxiv_2205_04141.stdLinComplexity_analyticTorus_le`,
   `Papers.arxiv_2205_04141.exists_stdLinComplexity_analyticTorus_le`,
   `Papers.arxiv_2205_04141.isExpPTStdLin_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpPTStd_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpQPTStdLin_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpQPTStd_analyticTorus`,
   `Papers.arxiv_2205_04141.exists_stdComplexity_analyticTorus_qpt_le`,
   `Papers.arxiv_2205_04141.isExpUWTStdLin_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpUWTStd_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpWTStdLin_analyticTorus`,
   `Papers.arxiv_2205_04141.isExpWTStd_analyticTorus`):
   combining the Gelfand complexity bound with the Dolbeault–Krieg–Ullrich $L_2$ sampling bound
   (`MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le`) and Pietsch's inequality yields
   explicit polylogarithmic, polynomial-logarithmic, and quasi-polynomial bounds on
   $n^{\mathrm{std}}$ and $n^{\mathrm{std\text{-}lin}}$, together with `EXP-PT`, `EXP-QPT`,
   `EXP-UWT`, and `EXP-WT` under both $\Lambda^{\mathrm{std\text{-}lin}}$ and
   $\Lambda^{\mathrm{std}}$.
4. **Strong polynomial tractability on the infinite-dimensional analytic circle family**
   (`Papers.arxiv_2205_04141.isExpSPTAll_analyticCircle`,
   `Papers.arxiv_2205_04141.isExpSPTStdLin_analyticCircle`,
   `Papers.arxiv_2205_04141.isExpSPTStd_analyticCircle`): the constant-domain analytic circle
   family `D := fun _ : ℕ ↦ UnitAddTorus (Fin 1)` witnesses `EXP-SPT` under
   $\Lambda^{\mathrm{all}}$, $\Lambda^{\mathrm{std\text{-}lin}}$, and $\Lambda^{\mathrm{std}}$
   on an infinite-dimensional analytic function space.

## Main declarations

* `Papers.arxiv_2205_04141.instNeZeroMaxOne`: `NeZero (max d 1)` scoped instance enabling
  `MeasureTheory.FunctionSpaceL2` synthesis uniformly over all `d : ℕ`.
* `Papers.arxiv_2205_04141.allComplexity_analyticTorus_le`,
  `Papers.arxiv_2205_04141.le_allComplexity_analyticTorus_exp_neg_two`,
  `Papers.arxiv_2205_04141.not_isExpSPTAll_analyticTorus`: linear information complexity upper
  bound $d\,(1 + \ln \varepsilon^{-1})$, lower bound $d$ at $\varepsilon = \mathrm{e}^{-2}$, and
  failure of `EXP-SPT` on the analytic torus family.
* `Papers.arxiv_2205_04141.isExpPTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpQPTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpUWTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpWTAll_analyticTorus`: exponential tractability hierarchy under
  $\Lambda^{\mathrm{all}}$ on $\mathbb{T}^d$.
* `Papers.arxiv_2205_04141.stdLinComplexity_analyticTorus_le`,
  `Papers.arxiv_2205_04141.exists_stdLinComplexity_analyticTorus_le`,
  `Papers.arxiv_2205_04141.isExpPTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpPTStd_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpQPTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpQPTStd_analyticTorus`,
  `Papers.arxiv_2205_04141.exists_stdComplexity_analyticTorus_qpt_le`,
  `Papers.arxiv_2205_04141.isExpUWTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpUWTStd_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpWTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpWTStd_analyticTorus`: quantitative standard-sampling bounds and
  exponential tractability under $\Lambda^{\mathrm{std\text{-}lin}}$ and
  $\Lambda^{\mathrm{std}}$ on $\mathbb{T}^d$.
* `Papers.arxiv_2205_04141.isExpSPTAll_analyticCircle`,
  `Papers.arxiv_2205_04141.isExpSPTStdLin_analyticCircle`,
  `Papers.arxiv_2205_04141.isExpSPTStd_analyticCircle`: `EXP-SPT` on the infinite-dimensional
  analytic circle family.

## Source correspondence

From `20230202-std-exp-tract.tex`:
* `\label{eq:n}` and `\label{sec:notions}` (weighted Hilbert spaces of analytic functions on
  $\mathbb{T}^d$ satisfying polylogarithmic complexity in $\varepsilon^{-1}$ and exponential
  tractability hierarchy):
  `Papers.arxiv_2205_04141.allComplexity_analyticTorus_le`,
  `Papers.arxiv_2205_04141.le_allComplexity_analyticTorus_exp_neg_two`,
  `Papers.arxiv_2205_04141.not_isExpSPTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpPTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpQPTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpUWTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpWTAll_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpSPTAll_analyticCircle`.
* `\label{thm:main1}` (single-space polylogarithmic standard complexity bound instantiated on
  $\mathbb{T}^d$): `Papers.arxiv_2205_04141.stdLinComplexity_analyticTorus_le`.
* Introductory `thm-intro` and `\label{cor:main}` (multivariate polynomial-logarithmic standard
  complexity bound and `EXP-SPT` / `EXP-PT` transfer instantiated on $\mathbb{T}^d$ and
  $\mathbb{T}^1$):
  `Papers.arxiv_2205_04141.exists_stdLinComplexity_analyticTorus_le`,
  `Papers.arxiv_2205_04141.isExpPTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpPTStd_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpQPTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpQPTStd_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpSPTStdLin_analyticCircle`,
  `Papers.arxiv_2205_04141.isExpSPTStd_analyticCircle`.
* `\label{exp-qpt-to-uwt}` (quasi-polynomial standard complexity bound instantiated on
  $\mathbb{T}^d$): `Papers.arxiv_2205_04141.exists_stdComplexity_analyticTorus_qpt_le`.
* `\label{thm:main2}` (`EXP-UWT` and `EXP-WT` transfer to standard information instantiated on
  $\mathbb{T}^d$):
  `Papers.arxiv_2205_04141.isExpUWTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpUWTStd_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpWTStdLin_analyticTorus`,
  `Papers.arxiv_2205_04141.isExpWTStd_analyticTorus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04141

open MeasureTheory
open scoped ENNReal NNReal

/-- For every `d : ℕ`, `max d 1` is nonzero. -/
scoped instance instNeZeroMaxOne (d : ℕ) : NeZero (max d 1) :=
  ⟨by positivity⟩

/-! ### 1. Linear Information Complexity Bounds and Strict Separation from `EXP-SPT` -/

/-- On the weighted analytic trigonometric Hilbert space on `UnitAddTorus (Fin (max d 1))`
(`= UnitAddTorus (Fin d)` for $d \ge 1$), the worst-case linear information complexity satisfies
$n^{\mathrm{all}}(\varepsilon, F_d) \le d\,(1 + \ln \varepsilon^{-1})$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$. -/
theorem allComplexity_analyticTorus_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (allComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
        volume ε : ℝ≥0∞) ≤
      ENNReal.ofReal ((d : ℝ) * (1 + Real.log ε⁻¹)) := by
  obtain ⟨n, hn_le, hgw⟩ := exists_nat_gelfandWidth_analyticTorus_le (max d 1) hε
  rw [max_eq_left hd] at hn_le
  exact (toENNReal_allComplexity_le_ofReal_iff
    ((Nat.cast_nonneg n).trans hn_le)).mpr ⟨n, hn_le, hgw⟩

/-- At error threshold $\varepsilon = \mathrm{e}^{-2} \in (0, 1)$, the linear information
complexity of the analytic trigonometric space on $\mathbb{T}^d$ ($d \ge 1$) is at least $d$,
since $c_n(F_d, L_2) = \mathrm{e}^{-1} > \mathrm{e}^{-2}$ for every $n < d$. -/
theorem le_allComplexity_analyticTorus_exp_neg_two {d : ℕ} (hd : 1 ≤ d) :
    (d : ℕ∞) ≤
      allComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
        volume (Real.exp (-2)) := by
  cases hall : allComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
      volume (Real.exp (-2)) with
  | top => exact le_top
  | coe n =>
    have hgw : gelfandWidth ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
        volume n ≤ Real.exp (-2) :=
      allComplexity_le_nat_iff.mp hall.le
    rw [gelfandWidth_analyticTorus, max_eq_left hd] at hgw
    have hexp : (2 : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) := by
      linarith [Real.exp_le_exp.mp hgw]
    have hdiv : 1 ≤ n / d := by
      have h2 : 2 ≤ n / d + 1 := by exact_mod_cast hexp
      omega
    refine Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ ?_)
    rw [Nat.div_eq_of_lt hlt] at hdiv
    omega

/-- The infinite-dimensional analytic torus family is **not** exponentially strongly polynomially
tractable even under arbitrary continuous linear information (`¬ IsExpSPTAll`), witnessing genuine
dimension dependence on an infinite-dimensional analytic function space family. -/
theorem not_isExpSPTAll_analyticTorus :
    ¬ IsExpSPTAll ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) := by
  rw [isExpSPTAll_def, isExpSPTComplexity_def]
  rintro ⟨C, hC, p, _, hb⟩
  have hmem : Real.exp (-2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  set B : ℝ := C * (1 + Real.log (Real.exp (-2))⁻¹) ^ p
  have hlog : 1 + Real.log (Real.exp (-2))⁻¹ = 3 := by
    rw [← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  have hB_pos : 0 < B := by
    dsimp only [B]
    rw [hlog]
    positivity
  set d : ℕ := max 1 (⌊B⌋₊ + 1)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hle : ((d : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal B :=
    (ENat.toENNReal_mono (le_allComplexity_analyticTorus_exp_neg_two hd1)).trans
      (hb d hd1 (Real.exp (-2)) hmem)
  have hd_le_B : (d : ℝ) ≤ B := by
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp hle
  have hB_lt_d : B < (d : ℝ) :=
    (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast le_max_right 1 (⌊B⌋₊ + 1))
  exact hB_lt_d.not_ge hd_le_B

/-! ### 2. Exponential Tractability Hierarchy Under $\Lambda^{\mathrm{all}}$ on $\mathbb{T}^d$ -/

/-- The infinite-dimensional analytic torus family is exponentially polynomially tractable under
arbitrary continuous linear information (`IsExpPTAll`), with $C = 1$, $p = 1$, and $q = 1$. -/
theorem isExpPTAll_analyticTorus :
    IsExpPTAll ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) := by
  rw [isExpPTAll_def, isExpPTComplexity_def]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun d hd ε hε ↦ ?_⟩
  simpa only [one_mul, Real.rpow_one] using allComplexity_analyticTorus_le hd hε

/-- The infinite-dimensional analytic torus family is exponentially quasi-polynomially tractable
under arbitrary continuous linear information (`IsExpQPTAll`). -/
theorem isExpQPTAll_analyticTorus :
    IsExpQPTAll ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpPTAll_analyticTorus.isExpQPTAll

/-- The infinite-dimensional analytic torus family is exponentially uniformly weakly tractable
under arbitrary continuous linear information (`IsExpUWTAll`). -/
theorem isExpUWTAll_analyticTorus :
    IsExpUWTAll ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpQPTAll_analyticTorus.isExpUWTAll

/-- The infinite-dimensional analytic torus family is exponentially weakly tractable under
arbitrary continuous linear information (`IsExpWTAll`). -/
theorem isExpWTAll_analyticTorus :
    IsExpWTAll ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpUWTAll_analyticTorus.isExpWTAll

/-! ### 3. Quantitative and Qualitative Standard-Sampling Bounds on $\mathbb{T}^d$ -/

/-- Single-space polylogarithmic standard-sampling complexity bound on the $d$-dimensional analytic
torus space ($d \ge 1$): for all $\varepsilon \in (0, 1)$,
$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
6\,b\,d\,\ln(36 d)\,(1 + \ln \varepsilon^{-1})$, where $b = \mathrm{dkuConstantOne}$. -/
theorem stdLinComplexity_analyticTorus_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    stdComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1))) volume ε ≤
      stdLinComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1))) volume ε ∧
      (stdLinComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
          volume ε : ℝ≥0∞) ≤
        ENNReal.ofReal
          (6 * (dkuConstantOne.{0, 0, 0} : ℝ) * (d : ℝ) * Real.log (36 * (d : ℝ)) *
            (1 + Real.log ε⁻¹)) := by
  have hall : ∀ ε' ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
          volume ε' : ℝ≥0∞) ≤
        ENNReal.ofReal ((d : ℝ) * (1 + Real.log ε'⁻¹) ^ (1 : ℝ)) := by
    intro ε' hε'
    simpa only [Real.rpow_one] using allComplexity_analyticTorus_le hd hε'
  obtain ⟨hstd, hlin⟩ :=
    stdComplexity_le_stdLinComplexity_le_of_allComplexity_le
      (𝕜 := ℂ) (F := lp (fun _ : ℕ ↦ ℂ) 2) (D := UnitAddTorus (Fin (max d 1)))
      volume zero_lt_one (Nat.one_le_cast.mpr hd) hall ε hε
  refine ⟨hstd, hlin.trans_eq ?_⟩
  congr 1
  rw [Real.rpow_one, Real.rpow_one]
  ring

/-- Multivariate polynomial-logarithmic standard-sampling complexity bound on the analytic torus
family: there exists $C > 0$ such that for all $d \ge 1$ and $\varepsilon \in (0, 1)$,
$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
C\,d\,(1 + \ln d)\,(1 + \ln \varepsilon^{-1})$. -/
theorem exists_stdLinComplexity_analyticTorus_le :
    ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      stdComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1))) volume ε ≤
        stdLinComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1))) volume ε ∧
        (stdLinComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
            volume ε : ℝ≥0∞) ≤
          ENNReal.ofReal (C * (d : ℝ) * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := by
  have hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
          volume ε : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 : ℝ) * (d : ℝ) ^ (1 : ℝ) * (1 + Real.log ε⁻¹) ^ (1 : ℝ)) := by
    intro d hd ε hε
    simpa only [one_mul, Real.rpow_one] using allComplexity_analyticTorus_le hd hε
  obtain ⟨C, hC, h⟩ :=
    exists_stdLinComplexity_le_of_allComplexity_poly_log
      (𝕜 := ℂ) (F := fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (D := fun d : ℕ ↦ UnitAddTorus (Fin (max d 1)))
      (fun _ ↦ volume) zero_lt_one zero_lt_one zero_le_one hall
  refine ⟨C, hC, fun d hd ε hε ↦ ?_⟩
  simpa only [Real.rpow_one] using h d hd ε hε

/-- The infinite-dimensional analytic torus family is exponentially polynomially tractable under
linear standard information (`IsExpPTStdLin`). -/
theorem isExpPTStdLin_analyticTorus :
    IsExpPTStdLin ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpPTAll_analyticTorus.isExpPTStdLin

/-- The infinite-dimensional analytic torus family is exponentially polynomially tractable under
nonlinear standard information (`IsExpPTStd`). -/
theorem isExpPTStd_analyticTorus :
    IsExpPTStd ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpPTAll_analyticTorus.isExpPTStd

/-- The infinite-dimensional analytic torus family is exponentially quasi-polynomially tractable
under linear standard information (`IsExpQPTStdLin`). -/
theorem isExpQPTStdLin_analyticTorus :
    IsExpQPTStdLin ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpPTStdLin_analyticTorus.isExpQPTStdLin

/-- The infinite-dimensional analytic torus family is exponentially quasi-polynomially tractable
under nonlinear standard information (`IsExpQPTStd`). -/
theorem isExpQPTStd_analyticTorus :
    IsExpQPTStd ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  isExpPTStd_analyticTorus.isExpQPTStd

/-- Quasi-polynomial standard-sampling complexity bound on the analytic torus family (at $c = 1$
and $t = 1$): there exists $C > 0$ such that for all $d \in \mathbb{N}$ with
$(\mathrm{e} + 1)\,\mathrm{e}^{-1} < d$ and all $\varepsilon \in (0, 1)$,
$n^{\mathrm{std}}(\varepsilon, F_d) \le n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d) \le
\exp\bigl(\ln_+ d\,(\ln_+ \ln_+ \varepsilon^{-1} + 4 \ln(\ln_+ d) + C)\bigr)$. -/
theorem exists_stdComplexity_analyticTorus_qpt_le :
    ∃ C > (0 : ℝ), ∀ d : ℕ, (Real.exp 1 + 1) * (Real.exp 1)⁻¹ < (d : ℝ) →
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        stdComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1))) volume ε ≤
          stdLinComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1))) volume ε ∧
          (stdLinComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
              volume ε : ℝ≥0∞) ≤
            ENNReal.ofReal
              (Real.exp
                (logPlus d *
                  (logPlus (logPlus ε⁻¹) + 4 * Real.log (logPlus d) + C))) := by
  have hall : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (allComplexity ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (UnitAddTorus (Fin (max d 1)))
          volume ε : ℝ≥0∞) ≤
        ENNReal.ofReal
          ((1 : ℝ) * Real.exp
            ((1 : ℝ) * logPlus d * logPlus (logPlus ε⁻¹))) := by
    intro d hd ε hε
    refine (allComplexity_analyticTorus_le hd hε).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd1
    have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
    have hL1 : 1 ≤ logPlus ε⁻¹ := one_le_logPlus hinv.le
    have hL_pos : 0 < logPlus ε⁻¹ := zero_lt_one.trans_le hL1
    have hu : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hv : 0 ≤ Real.log (logPlus ε⁻¹) := Real.log_nonneg hL1
    calc
      (d : ℝ) * (1 + Real.log ε⁻¹)
        = Real.exp (Real.log d) * Real.exp (Real.log (logPlus ε⁻¹)) := by
          rw [Real.exp_log hd_pos, Real.exp_log hL_pos, logPlus_def]
      _ = Real.exp (Real.log d + Real.log (logPlus ε⁻¹)) := (Real.exp_add _ _).symm
      _ ≤ (1 : ℝ) * Real.exp ((1 : ℝ) * logPlus d * logPlus (logPlus ε⁻¹)) := by
          rw [one_mul, one_mul, logPlus_def (d : ℝ), logPlus_def (logPlus ε⁻¹)]
          exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hu hv])
  obtain ⟨C, hC, hqpt⟩ :=
    exists_stdComplexity_le_of_allComplexity_qpt
      (𝕜 := ℂ) (F := fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (D := fun d : ℕ ↦ UnitAddTorus (Fin (max d 1)))
      (fun _ ↦ volume) zero_lt_one zero_lt_one hall
  refine ⟨C, hC, fun d hd ε hε ↦ ?_⟩
  have hd' : (Real.exp 1 + 1 / (1 : ℝ)) ^ (1 / (1 : ℝ)) * (Real.exp 1)⁻¹ < (d : ℝ) := by
    simpa only [div_one, Real.rpow_one] using hd
  simpa only [one_mul] using hqpt d hd' ε hε

/-- Exponential uniform weak tractability transfer instantiated on the infinite-dimensional
analytic torus family under linear standard information (`IsExpUWTStdLin`). -/
theorem isExpUWTStdLin_analyticTorus :
    IsExpUWTStdLin ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  IsExpUWTAll.isExpUWTStdLin isExpUWTAll_analyticTorus

/-- Exponential uniform weak tractability transfer instantiated on the infinite-dimensional
analytic torus family under nonlinear standard information (`IsExpUWTStd`). -/
theorem isExpUWTStd_analyticTorus :
    IsExpUWTStd ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  IsExpUWTAll.isExpUWTStd isExpUWTAll_analyticTorus

/-- Exponential weak tractability transfer instantiated on the infinite-dimensional analytic torus
family under linear standard information (`IsExpWTStdLin`). -/
theorem isExpWTStdLin_analyticTorus :
    IsExpWTStdLin ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  IsExpWTAll.isExpWTStdLin isExpWTAll_analyticTorus

/-- Exponential weak tractability transfer instantiated on the infinite-dimensional analytic torus
family under nonlinear standard information (`IsExpWTStd`). -/
theorem isExpWTStd_analyticTorus :
    IsExpWTStd ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun d : ℕ ↦ UnitAddTorus (Fin (max d 1))) (fun _ ↦ volume) :=
  IsExpWTAll.isExpWTStd isExpWTAll_analyticTorus

/-! ### 4. Strong Polynomial Tractability on the Infinite-Dimensional Analytic Circle Family -/

/-- The constant-domain infinite-dimensional analytic circle family
`D := fun _ : ℕ ↦ UnitAddTorus (Fin 1)` is exponentially strongly polynomially tractable under
arbitrary continuous linear information (`IsExpSPTAll`), with $C = 1$ and $p = 1$. -/
theorem isExpSPTAll_analyticCircle :
    IsExpSPTAll ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun _ : ℕ ↦ UnitAddTorus (Fin 1)) (fun _ ↦ volume) := by
  rw [isExpSPTAll_def, isExpSPTComplexity_def]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ε hε ↦ ?_⟩
  obtain ⟨n, hn_le, hgw⟩ := exists_nat_gelfandWidth_analyticTorus_le 1 hε
  rw [Nat.cast_one] at hn_le
  rw [Real.rpow_one]
  exact (toENNReal_allComplexity_le_ofReal_iff
    ((Nat.cast_nonneg n).trans hn_le)).mpr ⟨n, hn_le, hgw⟩

/-- The constant-domain infinite-dimensional analytic circle family
`D := fun _ : ℕ ↦ UnitAddTorus (Fin 1)` is exponentially strongly polynomially tractable under
linear standard information (`IsExpSPTStdLin`). -/
theorem isExpSPTStdLin_analyticCircle :
    IsExpSPTStdLin ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun _ : ℕ ↦ UnitAddTorus (Fin 1)) (fun _ ↦ volume) :=
  isExpSPTAll_analyticCircle.isExpSPTStdLin

/-- The constant-domain infinite-dimensional analytic circle family
`D := fun _ : ℕ ↦ UnitAddTorus (Fin 1)` is exponentially strongly polynomially tractable under
nonlinear standard information (`IsExpSPTStd`). -/
theorem isExpSPTStd_analyticCircle :
    IsExpSPTStd ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (fun _ : ℕ ↦ UnitAddTorus (Fin 1)) (fun _ ↦ volume) :=
  isExpSPTAll_analyticCircle.isExpSPTStd

end Papers.arxiv_2205_04141
