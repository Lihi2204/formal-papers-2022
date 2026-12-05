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

public import Papers.arxiv_2205_04141.InformationComplexity

/-!
# Exponential Tractability Notions, Hierarchy, and Multivariate Specializations

This module formalizes the shifted logarithm $\ln_+(x) = 1 + \ln x$, the joint high-dimensional
and small-error asymptotic filter $d + \varepsilon^{-1} \to \infty$, the five notions of
exponential tractability (EXP-SPT, EXP-PT, EXP-QPT, EXP-UWT, EXP-WT, using the
totalization-free $\ln \max(n, 1)$ formulation for EXP-UWT and EXP-WT), their $\varepsilon$-$V$
characterizations, monotonicity, and complete four-step implication hierarchy, together with
their specializations to multivariate $L_2$-approximation problems under $\Lambda^{\mathrm{all}}$,
$\Lambda^{\mathrm{std}}$, and $\Lambda^{\mathrm{std\text{-}lin}}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04141.logPlus`, `Papers.arxiv_2205_04141.logPlus_def`,
  `Papers.arxiv_2205_04141.logPlus_one`, `Papers.arxiv_2205_04141.one_le_logPlus`,
  `Papers.arxiv_2205_04141.one_lt_logPlus`, `Papers.arxiv_2205_04141.logPlus_pos`,
  `Papers.arxiv_2205_04141.logPlus_nonneg`, `Papers.arxiv_2205_04141.logPlus_mono`:
  the shifted logarithm $\ln_+(x) := 1 + \ln x$ and its order properties.
* `Papers.arxiv_2205_04141.TractabilityIndex`, `Papers.arxiv_2205_04141.tractabilityFilter`,
  `Papers.arxiv_2205_04141.tractabilityFilter_def`,
  `Papers.arxiv_2205_04141.tractabilityFilter_neBot`:
  the index domain $\{(d, \varepsilon) \in \mathbb{N} \times \mathbb{R} : d \ge 1,\;
  \varepsilon \in (0, 1)\}$ and non-bottom comap filter $d + \varepsilon^{-1} \to \infty$.
* `Papers.arxiv_2205_04141.IsExpSPTComplexity`, `Papers.arxiv_2205_04141.IsExpPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpQPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpUWTComplexity`, `Papers.arxiv_2205_04141.IsExpWTComplexity`:
  abstract complexity predicates for exponential strong polynomial, polynomial, quasi-polynomial,
  uniform weak, and weak tractability (with $\ln \max(n(\varepsilon, d), 1)$ in EXP-UWT and
  EXP-WT), `_def` lemmas, `Papers.arxiv_2205_04141.isExpQPTComplexity_iff_logPlus`, explicit
  $\varepsilon$-$V$ characterizations (`Papers.arxiv_2205_04141.isExpUWTComplexity_iff`,
  `Papers.arxiv_2205_04141.isExpUWTComplexity_iff_lt`,
  `Papers.arxiv_2205_04141.isExpWTComplexity_iff`,
  `Papers.arxiv_2205_04141.isExpWTComplexity_iff_lt`), and pointwise dominance monotonicity
  (`.mono`).
* `Papers.arxiv_2205_04141.IsExpSPTComplexity.isExpPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpPTComplexity.isExpQPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpQPTComplexity.isExpUWTComplexity`,
  `Papers.arxiv_2205_04141.IsExpUWTComplexity.isExpWTComplexity`:
  the four-step exponential tractability hierarchy $\text{EXP-SPT} \implies \text{EXP-PT}
  \implies \text{EXP-QPT} \implies \text{EXP-UWT} \implies \text{EXP-WT}$.
* `Papers.arxiv_2205_04141.IsExpSPTAll`, `Papers.arxiv_2205_04141.IsExpSPTStd`,
  `Papers.arxiv_2205_04141.IsExpSPTStdLin`, `Papers.arxiv_2205_04141.IsExpPTAll`,
  `Papers.arxiv_2205_04141.IsExpPTStd`, `Papers.arxiv_2205_04141.IsExpPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpQPTAll`, `Papers.arxiv_2205_04141.IsExpQPTStd`,
  `Papers.arxiv_2205_04141.IsExpQPTStdLin`, `Papers.arxiv_2205_04141.IsExpUWTAll`,
  `Papers.arxiv_2205_04141.IsExpUWTStd`, `Papers.arxiv_2205_04141.IsExpUWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpWTAll`, `Papers.arxiv_2205_04141.IsExpWTStd`,
  `Papers.arxiv_2205_04141.IsExpWTStdLin`:
  multivariate $L_2$-approximation specializations, their four-step hierarchies, and the
  information-class comparisons $\Lambda^{\mathrm{std\text{-}lin}} \implies
  \Lambda^{\mathrm{std}} \implies \Lambda^{\mathrm{all}}$.
* `Papers.arxiv_2205_04141.isExpPTStdLin_euclideanSpace`,
  `Papers.arxiv_2205_04141.not_isExpSPTAll_euclideanSpace`:
  benchmark verification on `EuclideanSpace 𝕜 (Fin d)` witnessing EXP-PT under linear standard
  information and strict separation from EXP-SPT.

## Source correspondence

From `20230202-std-exp-tract.tex`:
* Shifted logarithm $\ln_+(x) := 1 + \ln(x)$ (Section 3):
  `Papers.arxiv_2205_04141.logPlus`, `Papers.arxiv_2205_04141.logPlus_def`,
  `Papers.arxiv_2205_04141.logPlus_one`, `Papers.arxiv_2205_04141.one_le_logPlus`,
  `Papers.arxiv_2205_04141.one_lt_logPlus`.
* `\label{sec:notions}` (Section 2, exponential tractability definitions, hierarchy, and
  information-class relations): `Papers.arxiv_2205_04141.TractabilityIndex`,
  `Papers.arxiv_2205_04141.tractabilityFilter`,
  `Papers.arxiv_2205_04141.IsExpSPTComplexity`, `Papers.arxiv_2205_04141.IsExpPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpQPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpUWTComplexity`, `Papers.arxiv_2205_04141.IsExpWTComplexity`,
  `Papers.arxiv_2205_04141.IsExpSPTComplexity.isExpPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpPTComplexity.isExpQPTComplexity`,
  `Papers.arxiv_2205_04141.IsExpQPTComplexity.isExpUWTComplexity`,
  `Papers.arxiv_2205_04141.IsExpUWTComplexity.isExpWTComplexity`,
  `Papers.arxiv_2205_04141.IsExpSPTAll`, `Papers.arxiv_2205_04141.IsExpSPTStd`,
  `Papers.arxiv_2205_04141.IsExpSPTStdLin`, `Papers.arxiv_2205_04141.IsExpPTAll`,
  `Papers.arxiv_2205_04141.IsExpPTStd`, `Papers.arxiv_2205_04141.IsExpPTStdLin`,
  `Papers.arxiv_2205_04141.IsExpQPTAll`, `Papers.arxiv_2205_04141.IsExpQPTStd`,
  `Papers.arxiv_2205_04141.IsExpQPTStdLin`, `Papers.arxiv_2205_04141.IsExpUWTAll`,
  `Papers.arxiv_2205_04141.IsExpUWTStd`, `Papers.arxiv_2205_04141.IsExpUWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpWTAll`, `Papers.arxiv_2205_04141.IsExpWTStd`,
  `Papers.arxiv_2205_04141.IsExpWTStdLin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04141

open MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. The Shifted Logarithm $\ln_+(x) := 1 + \ln x$ -/

/-- The shifted natural logarithm $\ln_+(x) := 1 + \ln x$. -/
noncomputable def logPlus (x : ℝ) : ℝ :=
  1 + Real.log x

/-- Definitional unfolding of `logPlus`. -/
theorem logPlus_def (x : ℝ) : logPlus x = 1 + Real.log x :=
  (rfl)

@[simp, grind =]
theorem logPlus_one : logPlus 1 = 1 := by
  simp [logPlus_def]

/-- For every $x \ge 1$, $1 \le \ln_+(x)$. -/
theorem one_le_logPlus {x : ℝ} (hx : 1 ≤ x) : 1 ≤ logPlus x := by
  rw [logPlus_def]
  linarith [Real.log_nonneg hx]

/-- For every $x > 1$, $1 < \ln_+(x)$. -/
theorem one_lt_logPlus {x : ℝ} (hx : 1 < x) : 1 < logPlus x := by
  rw [logPlus_def]
  linarith [Real.log_pos hx]

/-- For every $x \ge 1$, $\ln_+(x) > 0$. -/
theorem logPlus_pos {x : ℝ} (hx : 1 ≤ x) : 0 < logPlus x :=
  zero_lt_one.trans_le (one_le_logPlus hx)

/-- For every $x \ge 1$, $\ln_+(x) \ge 0$. -/
theorem logPlus_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logPlus x :=
  (logPlus_pos hx).le

/-- Monotonicity of `logPlus` on $(0, \infty)$. -/
theorem logPlus_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logPlus x ≤ logPlus y := by
  rw [logPlus_def, logPlus_def]
  linarith [Real.log_le_log hx hxy]

/-! ### 2. Asymptotic Regime $d + \varepsilon^{-1} \to \infty$ and Abstract Tractability -/

/-- Parameter domain $\{(d, \varepsilon) \in \mathbb{N} \times \mathbb{R} : d \ge 1,\;
\varepsilon \in (0, 1)\}$ for multivariate approximation tractability. -/
abbrev TractabilityIndex : Type :=
  {p : ℕ × ℝ // 1 ≤ p.1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1}

/-- The asymptotic filter $d + \varepsilon^{-1} \to \infty$ on `TractabilityIndex`. -/
noncomputable def tractabilityFilter : Filter TractabilityIndex :=
  Filter.comap (fun p : TractabilityIndex ↦ (p.1.1 : ℝ) + p.1.2⁻¹) Filter.atTop

/-- Definitional unfolding of `tractabilityFilter`. -/
theorem tractabilityFilter_def :
    tractabilityFilter =
      Filter.comap (fun p : TractabilityIndex ↦ (p.1.1 : ℝ) + p.1.2⁻¹) Filter.atTop :=
  (rfl)

/-- The asymptotic filter `tractabilityFilter` ($d + \varepsilon^{-1} \to \infty$) is nontrivial
(`Filter.NeBot`). -/
theorem tractabilityFilter_neBot : Filter.NeBot tractabilityFilter := by
  rw [tractabilityFilter_def]
  refine Filter.comap_neBot fun t ht ↦ ?_
  obtain ⟨V, hV⟩ := Filter.mem_atTop_sets.mp ht
  refine ⟨⟨(max 1 ⌈V⌉₊, 1 / 2), ⟨le_max_left 1 ⌈V⌉₊, by norm_num, by norm_num⟩⟩, hV _ ?_⟩
  have hceil : V ≤ (max 1 ⌈V⌉₊ : ℝ) :=
    (Nat.le_ceil V).trans (by exact_mod_cast le_max_right 1 ⌈V⌉₊)
  norm_num
  linarith

/-- **Exponential strong polynomial tractability (EXP-SPT)** of an abstract complexity function
`nx : ℝ → ℕ → ℕ∞`: there exist real $C > 0$ and $p > 0$ such that
$n(\varepsilon, d) \le C\,(1 + \ln \varepsilon^{-1})^p$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$. -/
def IsExpSPTComplexity (nx : ℝ → ℕ → ℕ∞) : Prop :=
  ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (nx ε d : ℝ≥0∞) ≤ ENNReal.ofReal (C * (1 + Real.log ε⁻¹) ^ p)

/-- Definitional unfolding of `IsExpSPTComplexity`. -/
theorem isExpSPTComplexity_def {nx : ℝ → ℕ → ℕ∞} :
    IsExpSPTComplexity nx ↔
      ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (nx ε d : ℝ≥0∞) ≤ ENNReal.ofReal (C * (1 + Real.log ε⁻¹) ^ p) :=
  (Iff.rfl)

/-- **Exponential polynomial tractability (EXP-PT)** of an abstract complexity function
`nx : ℝ → ℕ → ℕ∞`: there exist real $C > 0$, $p > 0$, and $q > 0$ such that
$n(\varepsilon, d) \le C\,d^q\,(1 + \ln \varepsilon^{-1})^p$ for all $d \ge 1$ and
$\varepsilon \in (0, 1)$. -/
def IsExpPTComplexity (nx : ℝ → ℕ → ℕ∞) : Prop :=
  ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∃ q > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (nx ε d : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p)

/-- Definitional unfolding of `IsExpPTComplexity`. -/
theorem isExpPTComplexity_def {nx : ℝ → ℕ → ℕ∞} :
    IsExpPTComplexity nx ↔
      ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∃ q > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (nx ε d : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * (1 + Real.log ε⁻¹) ^ p) :=
  (Iff.rfl)

/-- **Exponential quasi-polynomial tractability (EXP-QPT)** of an abstract complexity function
`nx : ℝ → ℕ → ℕ∞`: there exist real $C > 0$ and $t > 0$ such that
$n(\varepsilon, d) \le C\,\exp\bigl(t\,(1 + \ln d)\,(1 + \ln(1 + \ln \varepsilon^{-1}))\bigr)$
for all $d \ge 1$ and $\varepsilon \in (0, 1)$. -/
def IsExpQPTComplexity (nx : ℝ → ℕ → ℕ∞) : Prop :=
  ∃ C > (0 : ℝ), ∃ t > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (nx ε d : ℝ≥0∞) ≤
      ENNReal.ofReal (C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹))))

/-- Definitional unfolding of `IsExpQPTComplexity`. -/
theorem isExpQPTComplexity_def {nx : ℝ → ℕ → ℕ∞} :
    IsExpQPTComplexity nx ↔
      ∃ C > (0 : ℝ), ∃ t > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (nx ε d : ℝ≥0∞) ≤
          ENNReal.ofReal
            (C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (1 + Real.log ε⁻¹)))) :=
  (Iff.rfl)

/-- Reformulation of `IsExpQPTComplexity` using `logPlus` ($\ln_+$). -/
theorem isExpQPTComplexity_iff_logPlus {nx : ℝ → ℕ → ℕ∞} :
    IsExpQPTComplexity nx ↔
      ∃ C > (0 : ℝ), ∃ t > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (nx ε d : ℝ≥0∞) ≤
          ENNReal.ofReal
            (C * Real.exp (t * logPlus d * logPlus (logPlus ε⁻¹))) := by
  simp only [isExpQPTComplexity_def, logPlus_def]

/-- **Exponential uniform weak tractability (EXP-UWT)** of an abstract complexity function
`nx : ℝ → ℕ → ℕ∞`: `nx ε d` is finite for all $d \ge 1$ and $\varepsilon \in (0, 1)$, and for all
real $\alpha, \beta > 0$,
$\lim_{d + \varepsilon^{-1} \to \infty} \frac{\ln \max(n(\varepsilon, d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$. -/
def IsExpUWTComplexity (nx : ℝ → ℕ → ℕ∞) : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
    ∀ α > (0 : ℝ), ∀ β > (0 : ℝ),
      Filter.Tendsto
        (fun p : TractabilityIndex ↦
          Real.log ((max (ENat.toNat (nx p.1.2 p.1.1)) 1 : ℕ) : ℝ) /
            ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
        tractabilityFilter (nhds 0)

/-- Definitional unfolding of `IsExpUWTComplexity`. -/
theorem isExpUWTComplexity_def {nx : ℝ → ℕ → ℕ∞} :
    IsExpUWTComplexity nx ↔
      (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
        ∀ α > (0 : ℝ), ∀ β > (0 : ℝ),
          Filter.Tendsto
            (fun p : TractabilityIndex ↦
              Real.log ((max (ENat.toNat (nx p.1.2 p.1.1)) 1 : ℕ) : ℝ) /
                ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
            tractabilityFilter (nhds 0) :=
  (Iff.rfl)

/-- **Exponential weak tractability (EXP-WT)** of an abstract complexity function
`nx : ℝ → ℕ → ℕ∞`: `nx ε d` is finite for all $d \ge 1$ and $\varepsilon \in (0, 1)$, and
$\lim_{d + \varepsilon^{-1} \to \infty} \frac{\ln \max(n(\varepsilon, d), 1)}{d +
(1 + \ln \varepsilon^{-1})} = 0$. -/
def IsExpWTComplexity (nx : ℝ → ℕ → ℕ∞) : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
    Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log ((max (ENat.toNat (nx p.1.2 p.1.1)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) + (1 + Real.log p.1.2⁻¹)))
      tractabilityFilter (nhds 0)

/-- Definitional unfolding of `IsExpWTComplexity`. -/
theorem isExpWTComplexity_def {nx : ℝ → ℕ → ℕ∞} :
    IsExpWTComplexity nx ↔
      (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
        Filter.Tendsto
          (fun p : TractabilityIndex ↦
            Real.log ((max (ENat.toNat (nx p.1.2 p.1.1)) 1 : ℕ) : ℝ) /
              ((p.1.1 : ℝ) + (1 + Real.log p.1.2⁻¹)))
          tractabilityFilter (nhds 0) :=
  (Iff.rfl)

/-! ### 3. $\varepsilon$-$V$ Characterizations, Monotonicity, and the Tractability Hierarchy -/

section AbstractCalculus

private lemma log_max_one_nonneg (n : ℕ) : 0 ≤ Real.log ((max n 1 : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (le_max_right n 1))

private lemma log_max_one_mono {m n : ℕ} (hmn : m ≤ n) :
    Real.log ((max m 1 : ℕ) : ℝ) ≤ Real.log ((max n 1 : ℕ) : ℝ) :=
  Real.log_le_log (by positivity) (Nat.cast_le.mpr (max_le_max_right 1 hmn))

private lemma toNat_le_toNat_of_ne_top {a b : ℕ∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    ENat.toNat a ≤ ENat.toNat b := by
  have ha : a ≠ ⊤ := (hab.trans_lt hb.lt_top).ne
  have hcast : ((ENat.toNat a : ℕ) : ℕ∞) ≤ ((ENat.toNat b : ℕ) : ℕ∞) := by
    rwa [ENat.natCast_toNat ha, ENat.natCast_toNat hb]
  exact Nat.cast_le.mp hcast

private lemma one_lt_inv_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : 1 < ε⁻¹ :=
  (one_lt_inv₀ hε.1).mpr hε.2

private lemma one_lt_one_add_log_inv {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 < 1 + Real.log ε⁻¹ := by
  linarith [Real.log_pos (one_lt_inv_of_mem_Ioo hε)]

private lemma uwt_denom_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (α β : ℝ) : 0 < (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β :=
  add_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)) α)
    (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_one_add_log_inv hε)) β)

private lemma wt_denom_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (d : ℝ) + (1 + Real.log ε⁻¹) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  linarith [one_lt_one_add_log_inv hε]

private lemma tendsto_tractabilityFilter_nhds_zero_iff_lt (g : ℕ → ℝ → ℝ)
    (hg : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g d ε) :
    Filter.Tendsto (fun p : TractabilityIndex ↦ g p.1.1 p.1.2) tractabilityFilter (nhds 0) ↔
      ∀ η > (0 : ℝ), ∃ V : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        V ≤ (d : ℝ) + ε⁻¹ → g d ε < η := by
  rw [tractabilityFilter_def, Metric.tendsto_nhds]
  constructor
  · intro h η hη
    obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp (h η hη)
    obtain ⟨V, hV⟩ := Filter.mem_atTop_sets.mp hs
    refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
    have hmem : (⟨(d, ε), ⟨hd, hε⟩⟩ : TractabilityIndex) ∈
        {p : TractabilityIndex | dist (g p.1.1 p.1.2) 0 < η} := hsub (hV _ hVle)
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (hg d hd ε hε)] using hmem
  · intro h η hη
    obtain ⟨V, hV⟩ := h η hη
    refine Filter.mem_comap.mpr ⟨Set.Ici V, Filter.Ici_mem_atTop V, fun p hp ↦ ?_⟩
    change dist (g p.1.1 p.1.2) 0 < η
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hg p.1.1 p.2.1 p.1.2 p.2.2)]
    exact hV p.1.1 p.2.1 p.1.2 p.2.2 hp

private lemma tendsto_tractabilityFilter_nhds_zero_iff_le (g : ℕ → ℝ → ℝ)
    (hg : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g d ε) :
    Filter.Tendsto (fun p : TractabilityIndex ↦ g p.1.1 p.1.2) tractabilityFilter (nhds 0) ↔
      ∀ η > (0 : ℝ), ∃ V : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        V ≤ (d : ℝ) + ε⁻¹ → g d ε ≤ η := by
  rw [tendsto_tractabilityFilter_nhds_zero_iff_lt g hg]
  constructor
  · intro h η hη
    obtain ⟨V, hV⟩ := h η hη
    exact ⟨V, fun d hd ε hε hVle ↦ (hV d hd ε hε hVle).le⟩
  · intro h η hη
    obtain ⟨V, hV⟩ := h (η / 2) (half_pos hη)
    exact ⟨V, fun d hd ε hε hVle ↦ (hV d hd ε hε hVle).trans_lt (half_lt_self hη)⟩

/-- Strict $\varepsilon$-$V$ characterization of `IsExpUWTComplexity`. -/
theorem isExpUWTComplexity_iff_lt {nx : ℝ → ℕ → ℕ∞} :
    IsExpUWTComplexity nx ↔
      (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
        ∀ α > (0 : ℝ), ∀ β > (0 : ℝ), ∀ η > (0 : ℝ), ∃ V : ℝ,
          ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, V ≤ (d : ℝ) + ε⁻¹ →
            Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) /
              ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β) < η := by
  rw [isExpUWTComplexity_def]
  refine and_congr_right' (forall₂_congr fun α _ ↦ forall₂_congr fun β _ ↦ ?_)
  exact tendsto_tractabilityFilter_nhds_zero_iff_lt
    (fun d ε ↦
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) /
        ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    (fun d hd ε hε ↦ div_nonneg (log_max_one_nonneg _) (uwt_denom_pos hd hε α β).le)

/-- Non-strict $\varepsilon$-$V$ characterization of `IsExpUWTComplexity`. -/
theorem isExpUWTComplexity_iff {nx : ℝ → ℕ → ℕ∞} :
    IsExpUWTComplexity nx ↔
      (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
        ∀ α > (0 : ℝ), ∀ β > (0 : ℝ), ∀ η > (0 : ℝ), ∃ V : ℝ,
          ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, V ≤ (d : ℝ) + ε⁻¹ →
            Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) /
              ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β) ≤ η := by
  rw [isExpUWTComplexity_def]
  refine and_congr_right' (forall₂_congr fun α _ ↦ forall₂_congr fun β _ ↦ ?_)
  exact tendsto_tractabilityFilter_nhds_zero_iff_le
    (fun d ε ↦
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) /
        ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    (fun d hd ε hε ↦ div_nonneg (log_max_one_nonneg _) (uwt_denom_pos hd hε α β).le)

/-- Strict $\varepsilon$-$V$ characterization of `IsExpWTComplexity`. -/
theorem isExpWTComplexity_iff_lt {nx : ℝ → ℕ → ℕ∞} :
    IsExpWTComplexity nx ↔
      (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
        ∀ η > (0 : ℝ), ∃ V : ℝ,
          ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, V ≤ (d : ℝ) + ε⁻¹ →
            Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) /
              ((d : ℝ) + (1 + Real.log ε⁻¹)) < η := by
  rw [isExpWTComplexity_def]
  refine and_congr_right' ?_
  exact tendsto_tractabilityFilter_nhds_zero_iff_lt
    (fun d ε ↦
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) / ((d : ℝ) + (1 + Real.log ε⁻¹)))
    (fun d hd ε hε ↦ div_nonneg (log_max_one_nonneg _) (wt_denom_pos hd hε).le)

/-- Non-strict $\varepsilon$-$V$ characterization of `IsExpWTComplexity`. -/
theorem isExpWTComplexity_iff {nx : ℝ → ℕ → ℕ∞} :
    IsExpWTComplexity nx ↔
      (∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx ε d ≠ ⊤) ∧
        ∀ η > (0 : ℝ), ∃ V : ℝ,
          ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, V ≤ (d : ℝ) + ε⁻¹ →
            Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) /
              ((d : ℝ) + (1 + Real.log ε⁻¹)) ≤ η := by
  rw [isExpWTComplexity_def]
  refine and_congr_right' ?_
  exact tendsto_tractabilityFilter_nhds_zero_iff_le
    (fun d ε ↦
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) / ((d : ℝ) + (1 + Real.log ε⁻¹)))
    (fun d hd ε hε ↦ div_nonneg (log_max_one_nonneg _) (wt_denom_pos hd hε).le)

/-- Pointwise downward monotonicity of `IsExpSPTComplexity`. -/
theorem IsExpSPTComplexity.mono {nx₁ nx₂ : ℝ → ℕ → ℕ∞} (h : IsExpSPTComplexity nx₂)
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx₁ ε d ≤ nx₂ ε d) :
    IsExpSPTComplexity nx₁ := by
  obtain ⟨C, hC, p, hp, hb⟩ := h
  exact ⟨C, hC, p, hp, fun d hd ε hε ↦ (ENat.toENNReal_mono (hle d hd ε hε)).trans (hb d hd ε hε)⟩

/-- Pointwise downward monotonicity of `IsExpPTComplexity`. -/
theorem IsExpPTComplexity.mono {nx₁ nx₂ : ℝ → ℕ → ℕ∞} (h : IsExpPTComplexity nx₂)
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx₁ ε d ≤ nx₂ ε d) :
    IsExpPTComplexity nx₁ := by
  obtain ⟨C, hC, p, hp, q, hq, hb⟩ := h
  exact ⟨C, hC, p, hp, q, hq, fun d hd ε hε ↦
    (ENat.toENNReal_mono (hle d hd ε hε)).trans (hb d hd ε hε)⟩

/-- Pointwise downward monotonicity of `IsExpQPTComplexity`. -/
theorem IsExpQPTComplexity.mono {nx₁ nx₂ : ℝ → ℕ → ℕ∞} (h : IsExpQPTComplexity nx₂)
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx₁ ε d ≤ nx₂ ε d) :
    IsExpQPTComplexity nx₁ := by
  obtain ⟨C, hC, t, ht, hb⟩ := h
  exact ⟨C, hC, t, ht, fun d hd ε hε ↦ (ENat.toENNReal_mono (hle d hd ε hε)).trans (hb d hd ε hε)⟩

/-- Pointwise downward monotonicity of `IsExpUWTComplexity`. -/
theorem IsExpUWTComplexity.mono {nx₁ nx₂ : ℝ → ℕ → ℕ∞} (h : IsExpUWTComplexity nx₂)
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx₁ ε d ≤ nx₂ ε d) :
    IsExpUWTComplexity nx₁ := by
  rw [isExpUWTComplexity_iff] at h ⊢
  refine ⟨fun d hd ε hε ↦ ((hle d hd ε hε).trans_lt (h.1 d hd ε hε).lt_top).ne,
    fun α hα β hβ η hη ↦ ?_⟩
  obtain ⟨V, hV⟩ := h.2 α hα β hβ η hη
  refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
  have hlog :
      Real.log ((max (ENat.toNat (nx₁ ε d)) 1 : ℕ) : ℝ) ≤
        Real.log ((max (ENat.toNat (nx₂ ε d)) 1 : ℕ) : ℝ) :=
    log_max_one_mono (toNat_le_toNat_of_ne_top (hle d hd ε hε) (h.1 d hd ε hε))
  exact (div_le_div_of_nonneg_right hlog (uwt_denom_pos hd hε α β).le).trans (hV d hd ε hε hVle)

/-- Pointwise downward monotonicity of `IsExpWTComplexity`. -/
theorem IsExpWTComplexity.mono {nx₁ nx₂ : ℝ → ℕ → ℕ∞} (h : IsExpWTComplexity nx₂)
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, nx₁ ε d ≤ nx₂ ε d) :
    IsExpWTComplexity nx₁ := by
  rw [isExpWTComplexity_iff] at h ⊢
  refine ⟨fun d hd ε hε ↦ ((hle d hd ε hε).trans_lt (h.1 d hd ε hε).lt_top).ne, fun η hη ↦ ?_⟩
  obtain ⟨V, hV⟩ := h.2 η hη
  refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
  have hlog :
      Real.log ((max (ENat.toNat (nx₁ ε d)) 1 : ℕ) : ℝ) ≤
        Real.log ((max (ENat.toNat (nx₂ ε d)) 1 : ℕ) : ℝ) :=
    log_max_one_mono (toNat_le_toNat_of_ne_top (hle d hd ε hε) (h.1 d hd ε hε))
  exact (div_le_div_of_nonneg_right hlog (wt_denom_pos hd hε).le).trans (hV d hd ε hε hVle)

/-- **EXP-SPT implies EXP-PT**: exponential strong polynomial tractability implies exponential
polynomial tractability (taking $q = 1$). -/
theorem IsExpSPTComplexity.isExpPTComplexity {nx : ℝ → ℕ → ℕ∞} (h : IsExpSPTComplexity nx) :
    IsExpPTComplexity nx := by
  obtain ⟨C, hC, p, hp, hb⟩ := h
  refine ⟨C, hC, p, hp, 1, zero_lt_one, fun d hd ε hε ↦ (hb d hd ε hε).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact Nat.one_le_cast.mpr hd
  have hrpow_nn : 0 ≤ (1 + Real.log ε⁻¹) ^ p :=
    Real.rpow_nonneg (zero_lt_one.trans (one_lt_one_add_log_inv hε)).le p
  calc C * (1 + Real.log ε⁻¹) ^ p = C * 1 * (1 + Real.log ε⁻¹) ^ p := by ring
    _ ≤ C * (d : ℝ) ^ (1 : ℝ) * (1 + Real.log ε⁻¹) ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hC.le) hrpow_nn

/-- **EXP-PT implies EXP-QPT**: exponential polynomial tractability implies exponential
quasi-polynomial tractability (taking $t = \max(p, q)$). -/
theorem IsExpPTComplexity.isExpQPTComplexity {nx : ℝ → ℕ → ℕ∞} (h : IsExpPTComplexity nx) :
    IsExpQPTComplexity nx := by
  obtain ⟨C, hC, p, hp, q, _, hb⟩ := h
  refine ⟨C, hC, max p q, lt_max_of_lt_left hp, fun d hd ε hε ↦ (hb d hd ε hε).trans ?_⟩
  rw [mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge
  set L : ℝ := 1 + Real.log ε⁻¹
  have hL_gt : 1 < L := one_lt_one_add_log_inv hε
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt
  have hu : 0 ≤ Real.log d := Real.log_nonneg hd_ge
  have hv : 0 ≤ Real.log L := Real.log_nonneg hL_gt.le
  set t : ℝ := max p q
  have ht : 0 < t := lt_max_of_lt_left hp
  have hpt : p ≤ t := le_max_left p q
  have hqt : q ≤ t := le_max_right p q
  rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  calc Real.log d * q + Real.log L * p
      ≤ Real.log d * t + Real.log L * t :=
        add_le_add (mul_le_mul_of_nonneg_left hqt hu) (mul_le_mul_of_nonneg_left hpt hv)
    _ ≤ t * (1 + Real.log d + Real.log L + Real.log d * Real.log L) := by
        nlinarith [mul_nonneg hu hv]
    _ = t * (1 + Real.log d) * (1 + Real.log L) := by ring

private lemma one_add_log_le_const_mul_rpow_quarter {u γ : ℝ} (hu : 1 ≤ u) (hγ : 0 < γ) :
    1 + Real.log u ≤ (1 + 4 / γ) * u ^ (γ / 4) := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hγ4 : 0 < γ / 4 := by positivity
  have hur_pos : 0 < u ^ (γ / 4) := Real.rpow_pos_of_pos hu_pos _
  have hur_ge : 1 ≤ u ^ (γ / 4) := Real.one_le_rpow hu hγ4.le
  have hlog_eq : (γ / 4) * Real.log u = Real.log (u ^ (γ / 4)) :=
    (Real.log_rpow hu_pos (γ / 4)).symm
  have hlog_le : (γ / 4) * Real.log u ≤ u ^ (γ / 4) := by
    linarith [Real.log_le_sub_one_of_pos hur_pos]
  have hdiv : Real.log u ≤ (4 / γ) * u ^ (γ / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith
  nlinarith

private lemma log_toNat_le_of_toENNReal_le {x : ℕ∞} {C E : ℝ} (hC : 0 < C) (hE : 0 ≤ E)
    (hb : (x : ℝ≥0∞) ≤ ENNReal.ofReal (C * Real.exp E)) :
    Real.log ((max (ENat.toNat x) 1 : ℕ) : ℝ) ≤ max (Real.log C) 0 + E := by
  set N : ℕ := ENat.toNat x
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · rw [hN0, max_eq_right zero_le_one, Nat.cast_one, Real.log_one]
    linarith [le_max_right (Real.log C) 0]
  · rw [max_eq_left hN_pos]
    have hx_top : x ≠ ⊤ := ENat.toENNReal_ne_top.mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
    have hN_le : (N : ℝ) ≤ C * Real.exp E := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rwa [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.natCast_toNat hx_top]
    have hlogN : Real.log (N : ℝ) ≤ Real.log C + E := by
      calc Real.log (N : ℝ)
          ≤ Real.log (C * Real.exp E) := Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_le
        _ = Real.log C + E := by rw [Real.log_mul hC.ne' (Real.exp_ne_zero E), Real.log_exp]
    linarith [le_max_left (Real.log C) 0]

private lemma sq_le_half_mul_pow_four_add (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    z ^ 2 ≤ (δ / 2) * z ^ (4 : ℕ) + 1 / (2 * δ) := by
  rw [show (δ / 2) * z ^ (4 : ℕ) + 1 / (2 * δ) = (δ ^ 2 * z ^ (4 : ℕ) + 1) / (2 * δ) by
    field_simp, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (δ * z ^ 2 - 1)]

/-- **EXP-QPT implies EXP-UWT**: exponential quasi-polynomial tractability implies exponential
uniform weak tractability. -/
theorem IsExpQPTComplexity.isExpUWTComplexity {nx : ℝ → ℕ → ℕ∞} (h : IsExpQPTComplexity nx) :
    IsExpUWTComplexity nx := by
  obtain ⟨C, hC, t, ht, hb⟩ := h
  rw [isExpUWTComplexity_iff]
  refine ⟨fun d hd ε hε ↦ ENat.toENNReal_ne_top.mp ((hb d hd ε hε).trans_lt
    ENNReal.ofReal_lt_top).ne, fun α hα β hβ η hη ↦ ?_⟩
  set K : ℝ := t * (1 + 4 / α) * (1 + 4 / β)
  have hK : 0 < K := by positivity
  set δ : ℝ := η / K
  have hδ : 0 < δ := div_pos hη hK
  set M₀ : ℝ := max (Real.log C) 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hnum_pos : 0 < M₀ + K / δ := add_pos_of_nonneg_of_pos hM₀_nn (div_pos hK hδ)
  set R : ℝ := (M₀ + K / δ) / (η / 2)
  have hR_pos : 0 < R := div_pos hnum_pos (half_pos hη)
  set V : ℝ := 2 * max (R ^ (1 / α)) (Real.exp (R ^ (1 / β)))
  refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  set L : ℝ := 1 + Real.log ε⁻¹
  have hL_ge : 1 ≤ L := (one_lt_one_add_log_inv hε).le
  set x : ℝ := (d : ℝ) ^ (α / 4)
  set y : ℝ := L ^ (β / 4)
  have hx4 : x ^ (4 : ℕ) = (d : ℝ) ^ α := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hd_ge)]
    ring_nf
  have hy4 : y ^ (4 : ℕ) = L ^ β := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hL_ge)]
    ring_nf
  set D_denom : ℝ := (d : ℝ) ^ α + L ^ β
  have hD_pos : 0 < D_denom := uwt_denom_pos hd hε α β
  set E : ℝ := t * (1 + Real.log d) * (1 + Real.log L)
  have hE_nn : 0 ≤ E := by
    dsimp [E]
    have h1 : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd_ge]
    have h2 : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL_ge]
    positivity
  have hE_le : E ≤ (η / 2) * D_denom + K / δ := by
    have h1 := one_add_log_le_const_mul_rpow_quarter hd_ge hα
    have h2 := one_add_log_le_const_mul_rpow_quarter hL_ge hβ
    have hprod : E ≤ K * (x * y) := by
      have hmul := mul_le_mul h1 h2 (by linarith [Real.log_nonneg hL_ge]) (by positivity)
      calc E = t * ((1 + Real.log d) * (1 + Real.log L)) := by ring
        _ ≤ t * (((1 + 4 / α) * x) * ((1 + 4 / β) * y)) := mul_le_mul_of_nonneg_left hmul ht.le
        _ = K * (x * y) := by ring
    have hxy : x * y ≤ x ^ 2 + y ^ 2 := by
      have hx_nn : 0 ≤ x := by dsimp [x]; exact Real.rpow_nonneg (zero_le_one.trans hd_ge) _
      have hy_nn : 0 ≤ y := by dsimp [y]; exact Real.rpow_nonneg (zero_le_one.trans hL_ge) _
      nlinarith [sq_nonneg (x - y)]
    have hsum_sq : x ^ 2 + y ^ 2 ≤ (δ / 2) * D_denom + 1 / δ := by
      have hadd := add_le_add (sq_le_half_mul_pow_four_add x hδ) (sq_le_half_mul_pow_four_add y hδ)
      rw [hx4, hy4] at hadd
      calc x ^ 2 + y ^ 2
          ≤ (δ / 2) * (d : ℝ) ^ α + 1 / (2 * δ) + ((δ / 2) * L ^ β + 1 / (2 * δ)) := hadd
        _ = (δ / 2) * D_denom + 1 / δ := by dsimp [D_denom]; field_simp; ring
    have hKδ : K * (δ / 2) = η / 2 := by
      dsimp [δ]
      field_simp
    calc E ≤ K * (x ^ 2 + y ^ 2) := hprod.trans (mul_le_mul_of_nonneg_left hxy hK.le)
      _ ≤ K * ((δ / 2) * D_denom + 1 / δ) := mul_le_mul_of_nonneg_left hsum_sq hK.le
      _ = K * (δ / 2) * D_denom + K / δ := by ring
      _ = (η / 2) * D_denom + K / δ := by rw [hKδ]
  have hlog_le :
      Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) ≤ (η / 2) * D_denom + (M₀ + K / δ) := by
    linarith [log_toNat_le_of_toENNReal_le hC hE_nn (hb d hd ε hε)]
  have hR_le_D : R ≤ D_denom := by
    have hmax_le : max (R ^ (1 / α)) (Real.exp (R ^ (1 / β))) ≤ ((d : ℝ) + ε⁻¹) / 2 := by
      linarith
    rcases le_total (d : ℝ) ε⁻¹ with hdε | hεd
    · have hexp_le : Real.exp (R ^ (1 / β)) ≤ ε⁻¹ :=
        (le_max_right _ _).trans (hmax_le.trans (by linarith))
      have hlog_R : R ^ (1 / β) ≤ L := by
        have h1 : R ^ (1 / β) ≤ Real.log ε⁻¹ := by
          rw [← Real.log_exp (R ^ (1 / β))]
          exact Real.log_le_log (Real.exp_pos _) hexp_le
        dsimp [L]
        linarith
      have hpow_R : R ≤ L ^ β := by
        calc R = (R ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
          _ ≤ L ^ β := Real.rpow_le_rpow (by positivity) hlog_R hβ.le
      exact hpow_R.trans (le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hd_ge) α))
    · have hr_le : R ^ (1 / α) ≤ (d : ℝ) :=
        (le_max_left _ _).trans (hmax_le.trans (by linarith))
      have hpow_R : R ≤ (d : ℝ) ^ α := by
        calc R = (R ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
          _ ≤ (d : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hr_le hα.le
      exact hpow_R.trans (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hL_ge) β))
  have hrem_le : (M₀ + K / δ) / D_denom ≤ η / 2 := by
    calc (M₀ + K / δ) / D_denom
        ≤ (M₀ + K / δ) / R := div_le_div_of_nonneg_left hnum_pos.le hR_pos hR_le_D
      _ = η / 2 := by dsimp [R]; field_simp
  calc Real.log ((max (ENat.toNat (nx ε d)) 1 : ℕ) : ℝ) / D_denom
      ≤ ((η / 2) * D_denom + (M₀ + K / δ)) / D_denom :=
        div_le_div_of_nonneg_right hlog_le hD_pos.le
    _ = η / 2 + (M₀ + K / δ) / D_denom := by rw [add_div, mul_div_cancel_right₀ _ hD_pos.ne']
    _ ≤ η / 2 + η / 2 := add_le_add_right hrem_le (η / 2)
    _ = η := add_halves η

/-- **EXP-UWT implies EXP-WT**: exponential uniform weak tractability implies exponential weak
tractability (specializing $\alpha = \beta = 1$). -/
theorem IsExpUWTComplexity.isExpWTComplexity {nx : ℝ → ℕ → ℕ∞} (h : IsExpUWTComplexity nx) :
    IsExpWTComplexity nx :=
  ⟨h.1, by simpa only [Real.rpow_one] using h.2 1 zero_lt_one 1 zero_lt_one⟩

end AbstractCalculus

/-! ### 4. Multivariate Approximation Problem Specializations -/

section MultivariateDefinitions

variable (𝕜 : Type*) (F : ℕ → Type*) (D : ℕ → Type*) [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, MeasurableSpace (D d)] (μ : ∀ d, Measure (D d))
  [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]

/-- Exponential strong polynomial tractability for $\Lambda^{\mathrm{all}}$. -/
def IsExpSPTAll : Prop :=
  IsExpSPTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpSPTAll`. -/
theorem isExpSPTAll_def :
    IsExpSPTAll 𝕜 F D μ ↔
      IsExpSPTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential strong polynomial tractability for $\Lambda^{\mathrm{std}}$. -/
def IsExpSPTStd : Prop :=
  IsExpSPTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpSPTStd`. -/
theorem isExpSPTStd_def :
    IsExpSPTStd 𝕜 F D μ ↔
      IsExpSPTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential strong polynomial tractability for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
def IsExpSPTStdLin : Prop :=
  IsExpSPTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpSPTStdLin`. -/
theorem isExpSPTStdLin_def :
    IsExpSPTStdLin 𝕜 F D μ ↔
      IsExpSPTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential polynomial tractability for $\Lambda^{\mathrm{all}}$. -/
def IsExpPTAll : Prop :=
  IsExpPTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpPTAll`. -/
theorem isExpPTAll_def :
    IsExpPTAll 𝕜 F D μ ↔
      IsExpPTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential polynomial tractability for $\Lambda^{\mathrm{std}}$. -/
def IsExpPTStd : Prop :=
  IsExpPTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpPTStd`. -/
theorem isExpPTStd_def :
    IsExpPTStd 𝕜 F D μ ↔
      IsExpPTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential polynomial tractability for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
def IsExpPTStdLin : Prop :=
  IsExpPTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpPTStdLin`. -/
theorem isExpPTStdLin_def :
    IsExpPTStdLin 𝕜 F D μ ↔
      IsExpPTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential quasi-polynomial tractability for $\Lambda^{\mathrm{all}}$. -/
def IsExpQPTAll : Prop :=
  IsExpQPTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpQPTAll`. -/
theorem isExpQPTAll_def :
    IsExpQPTAll 𝕜 F D μ ↔
      IsExpQPTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential quasi-polynomial tractability for $\Lambda^{\mathrm{std}}$. -/
def IsExpQPTStd : Prop :=
  IsExpQPTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpQPTStd`. -/
theorem isExpQPTStd_def :
    IsExpQPTStd 𝕜 F D μ ↔
      IsExpQPTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential quasi-polynomial tractability for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
def IsExpQPTStdLin : Prop :=
  IsExpQPTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpQPTStdLin`. -/
theorem isExpQPTStdLin_def :
    IsExpQPTStdLin 𝕜 F D μ ↔
      IsExpQPTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential uniform weak tractability for $\Lambda^{\mathrm{all}}$. -/
def IsExpUWTAll : Prop :=
  IsExpUWTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpUWTAll`. -/
theorem isExpUWTAll_def :
    IsExpUWTAll 𝕜 F D μ ↔
      IsExpUWTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential uniform weak tractability for $\Lambda^{\mathrm{std}}$. -/
def IsExpUWTStd : Prop :=
  IsExpUWTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpUWTStd`. -/
theorem isExpUWTStd_def :
    IsExpUWTStd 𝕜 F D μ ↔
      IsExpUWTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential uniform weak tractability for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
def IsExpUWTStdLin : Prop :=
  IsExpUWTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpUWTStdLin`. -/
theorem isExpUWTStdLin_def :
    IsExpUWTStdLin 𝕜 F D μ ↔
      IsExpUWTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential weak tractability for $\Lambda^{\mathrm{all}}$. -/
def IsExpWTAll : Prop :=
  IsExpWTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpWTAll`. -/
theorem isExpWTAll_def :
    IsExpWTAll 𝕜 F D μ ↔
      IsExpWTComplexity (fun ε d ↦ allComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential weak tractability for $\Lambda^{\mathrm{std}}$. -/
def IsExpWTStd : Prop :=
  IsExpWTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpWTStd`. -/
theorem isExpWTStd_def :
    IsExpWTStd 𝕜 F D μ ↔
      IsExpWTComplexity (fun ε d ↦ stdComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

/-- Exponential weak tractability for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
def IsExpWTStdLin : Prop :=
  IsExpWTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)

/-- Definitional unfolding of `IsExpWTStdLin`. -/
theorem isExpWTStdLin_def :
    IsExpWTStdLin 𝕜 F D μ ↔
      IsExpWTComplexity (fun ε d ↦ stdLinComplexity 𝕜 (F d) (D d) (μ d) ε) :=
  (Iff.rfl)

end MultivariateDefinitions

section MultivariateHierarchyAndComparison

variable {𝕜 : Type*} {F : ℕ → Type*} {D : ℕ → Type*} [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, MeasurableSpace (D d)] {μ : ∀ d, Measure (D d)}
  [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]

/-- EXP-SPT implies EXP-PT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpSPTAll.isExpPTAll (h : IsExpSPTAll 𝕜 F D μ) : IsExpPTAll 𝕜 F D μ :=
  IsExpSPTComplexity.isExpPTComplexity h

/-- EXP-PT implies EXP-QPT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpPTAll.isExpQPTAll (h : IsExpPTAll 𝕜 F D μ) : IsExpQPTAll 𝕜 F D μ :=
  IsExpPTComplexity.isExpQPTComplexity h

/-- EXP-QPT implies EXP-UWT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpQPTAll.isExpUWTAll (h : IsExpQPTAll 𝕜 F D μ) : IsExpUWTAll 𝕜 F D μ :=
  IsExpQPTComplexity.isExpUWTComplexity h

/-- EXP-UWT implies EXP-WT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpUWTAll.isExpWTAll (h : IsExpUWTAll 𝕜 F D μ) : IsExpWTAll 𝕜 F D μ :=
  IsExpUWTComplexity.isExpWTComplexity h

/-- EXP-SPT implies EXP-PT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpSPTStd.isExpPTStd (h : IsExpSPTStd 𝕜 F D μ) : IsExpPTStd 𝕜 F D μ :=
  IsExpSPTComplexity.isExpPTComplexity h

/-- EXP-PT implies EXP-QPT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpPTStd.isExpQPTStd (h : IsExpPTStd 𝕜 F D μ) : IsExpQPTStd 𝕜 F D μ :=
  IsExpPTComplexity.isExpQPTComplexity h

/-- EXP-QPT implies EXP-UWT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpQPTStd.isExpUWTStd (h : IsExpQPTStd 𝕜 F D μ) : IsExpUWTStd 𝕜 F D μ :=
  IsExpQPTComplexity.isExpUWTComplexity h

/-- EXP-UWT implies EXP-WT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpUWTStd.isExpWTStd (h : IsExpUWTStd 𝕜 F D μ) : IsExpWTStd 𝕜 F D μ :=
  IsExpUWTComplexity.isExpWTComplexity h

/-- EXP-SPT implies EXP-PT for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem IsExpSPTStdLin.isExpPTStdLin (h : IsExpSPTStdLin 𝕜 F D μ) : IsExpPTStdLin 𝕜 F D μ :=
  IsExpSPTComplexity.isExpPTComplexity h

/-- EXP-PT implies EXP-QPT for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem IsExpPTStdLin.isExpQPTStdLin (h : IsExpPTStdLin 𝕜 F D μ) : IsExpQPTStdLin 𝕜 F D μ :=
  IsExpPTComplexity.isExpQPTComplexity h

/-- EXP-QPT implies EXP-UWT for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem IsExpQPTStdLin.isExpUWTStdLin (h : IsExpQPTStdLin 𝕜 F D μ) : IsExpUWTStdLin 𝕜 F D μ :=
  IsExpQPTComplexity.isExpUWTComplexity h

/-- EXP-UWT implies EXP-WT for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem IsExpUWTStdLin.isExpWTStdLin (h : IsExpUWTStdLin 𝕜 F D μ) : IsExpWTStdLin 𝕜 F D μ :=
  IsExpUWTComplexity.isExpWTComplexity h

/-- EXP-SPT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-SPT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpSPTStdLin.isExpSPTStd (h : IsExpSPTStdLin 𝕜 F D μ) : IsExpSPTStd 𝕜 F D μ :=
  IsExpSPTComplexity.mono h fun _ _ ε _ ↦ stdComplexity_le_stdLinComplexity ε

/-- EXP-SPT for $\Lambda^{\mathrm{std}}$ implies EXP-SPT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpSPTStd.isExpSPTAll (h : IsExpSPTStd 𝕜 F D μ) : IsExpSPTAll 𝕜 F D μ :=
  IsExpSPTComplexity.mono h fun _ _ ε _ ↦ allComplexity_le_stdComplexity ε

/-- EXP-SPT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-SPT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpSPTStdLin.isExpSPTAll (h : IsExpSPTStdLin 𝕜 F D μ) : IsExpSPTAll 𝕜 F D μ :=
  h.isExpSPTStd.isExpSPTAll

/-- EXP-PT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-PT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpPTStdLin.isExpPTStd (h : IsExpPTStdLin 𝕜 F D μ) : IsExpPTStd 𝕜 F D μ :=
  IsExpPTComplexity.mono h fun _ _ ε _ ↦ stdComplexity_le_stdLinComplexity ε

/-- EXP-PT for $\Lambda^{\mathrm{std}}$ implies EXP-PT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpPTStd.isExpPTAll (h : IsExpPTStd 𝕜 F D μ) : IsExpPTAll 𝕜 F D μ :=
  IsExpPTComplexity.mono h fun _ _ ε _ ↦ allComplexity_le_stdComplexity ε

/-- EXP-PT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-PT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpPTStdLin.isExpPTAll (h : IsExpPTStdLin 𝕜 F D μ) : IsExpPTAll 𝕜 F D μ :=
  h.isExpPTStd.isExpPTAll

/-- EXP-QPT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-QPT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpQPTStdLin.isExpQPTStd (h : IsExpQPTStdLin 𝕜 F D μ) : IsExpQPTStd 𝕜 F D μ :=
  IsExpQPTComplexity.mono h fun _ _ ε _ ↦ stdComplexity_le_stdLinComplexity ε

/-- EXP-QPT for $\Lambda^{\mathrm{std}}$ implies EXP-QPT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpQPTStd.isExpQPTAll (h : IsExpQPTStd 𝕜 F D μ) : IsExpQPTAll 𝕜 F D μ :=
  IsExpQPTComplexity.mono h fun _ _ ε _ ↦ allComplexity_le_stdComplexity ε

/-- EXP-QPT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-QPT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpQPTStdLin.isExpQPTAll (h : IsExpQPTStdLin 𝕜 F D μ) : IsExpQPTAll 𝕜 F D μ :=
  h.isExpQPTStd.isExpQPTAll

/-- EXP-UWT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-UWT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpUWTStdLin.isExpUWTStd (h : IsExpUWTStdLin 𝕜 F D μ) : IsExpUWTStd 𝕜 F D μ :=
  IsExpUWTComplexity.mono h fun _ _ ε _ ↦ stdComplexity_le_stdLinComplexity ε

/-- EXP-UWT for $\Lambda^{\mathrm{std}}$ implies EXP-UWT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpUWTStd.isExpUWTAll (h : IsExpUWTStd 𝕜 F D μ) : IsExpUWTAll 𝕜 F D μ :=
  IsExpUWTComplexity.mono h fun _ _ ε _ ↦ allComplexity_le_stdComplexity ε

/-- EXP-UWT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-UWT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpUWTStdLin.isExpUWTAll (h : IsExpUWTStdLin 𝕜 F D μ) : IsExpUWTAll 𝕜 F D μ :=
  h.isExpUWTStd.isExpUWTAll

/-- EXP-WT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-WT for $\Lambda^{\mathrm{std}}$. -/
theorem IsExpWTStdLin.isExpWTStd (h : IsExpWTStdLin 𝕜 F D μ) : IsExpWTStd 𝕜 F D μ :=
  IsExpWTComplexity.mono h fun _ _ ε _ ↦ stdComplexity_le_stdLinComplexity ε

/-- EXP-WT for $\Lambda^{\mathrm{std}}$ implies EXP-WT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpWTStd.isExpWTAll (h : IsExpWTStd 𝕜 F D μ) : IsExpWTAll 𝕜 F D μ :=
  IsExpWTComplexity.mono h fun _ _ ε _ ↦ allComplexity_le_stdComplexity ε

/-- EXP-WT for $\Lambda^{\mathrm{std\text{-}lin}}$ implies EXP-WT for $\Lambda^{\mathrm{all}}$. -/
theorem IsExpWTStdLin.isExpWTAll (h : IsExpWTStdLin 𝕜 F D μ) : IsExpWTAll 𝕜 F D μ :=
  h.isExpWTStd.isExpWTAll

end MultivariateHierarchyAndComparison

/-! ### 5. Euclidean Multivariate Benchmarks -/

section ConcreteBenchmarks

/-- The family `d ↦ EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)` is exponentially
polynomially tractable for linear standard information (`IsExpPTStdLin`). -/
theorem isExpPTStdLin_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] :
    IsExpPTStdLin 𝕜 (fun d ↦ EuclideanSpace 𝕜 (Fin d)) (fun d ↦ Fin d)
      (fun _ ↦ Measure.count) := by
  rw [isExpPTStdLin_def, isExpPTComplexity_def]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun d _ ε hε ↦ ?_⟩
  rw [stdLinComplexity_euclideanSpace_of_lt_one 𝕜 d hε.1.le hε.2, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_mul, Real.rpow_one, Real.rpow_one]
  exact le_mul_of_one_le_right (Nat.cast_nonneg d) (one_lt_one_add_log_inv hε).le

/-- The family `d ↦ EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)` is **not**
exponentially strongly polynomially tractable even under arbitrary continuous linear information
(`¬ IsExpSPTAll`), witnessing strictness of `EXP-SPT ⟹ EXP-PT`. -/
theorem not_isExpSPTAll_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsExpSPTAll 𝕜 (fun d ↦ EuclideanSpace 𝕜 (Fin d)) (fun d ↦ Fin d)
      (fun _ ↦ Measure.count) := by
  rw [isExpSPTAll_def, isExpSPTComplexity_def]
  rintro ⟨C, _, p, _, hb⟩
  set B : ℝ := C * (1 + Real.log (1 / 2 : ℝ)⁻¹) ^ p
  set d : ℕ := max 1 (⌊B⌋₊ + 1)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle := hb d hd1 (1 / 2) hmem
  rw [allComplexity_euclideanSpace_of_lt_one 𝕜 d (by norm_num) (by norm_num),
    ENat.toENNReal_coe] at hle
  have hB_pos : 0 < B := by
    dsimp [B]
    have hlog : 1 < 1 + Real.log (1 / 2 : ℝ)⁻¹ := one_lt_one_add_log_inv hmem
    positivity
  have hd_le_B : (d : ℝ) ≤ B := by
    rw [← ENNReal.ofReal_natCast] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp hle
  have hgt_B : B < (d : ℝ) :=
    (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast le_max_right 1 (⌊B⌋₊ + 1))
  exact hgt_B.not_ge hd_le_B

end ConcreteBenchmarks

end Papers.arxiv_2205_04141
