module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_01516.ConditionalPermutation
public import Papers.arxiv_2210_01516.CovarianceOrdering
public import Papers.arxiv_2210_01516.EmpiricalSample
public import Papers.arxiv_2210_01516.ExchangeableRank
public import Papers.arxiv_2210_01516.Preliminaries
public import Papers.arxiv_2210_01516.TableHypergeometricCLT
public import Papers.arxiv_2210_01516.TableHypergeometricMeasure
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bivariate Contingency-Table Convergence, Theorem 3 Discrepancy, and Remark 1

This module develops, under standard Lean axioms, the sharp repair and discrepancy counterexample
for the bivariate contingency-table central limit theorem (`\label{table_convergence}`,
`\eqref{tabhyp_covmatrix}`) and its Remark 1 specialization to unconditional permutation in
`arXiv:2210.01516v2`.

## Main declarations

* `Papers.arxiv_2210_01516.rowMarginal`, `Papers.arxiv_2210_01516.colMarginal`,
  `Papers.arxiv_2210_01516.tableCount`, `Papers.arxiv_2210_01516.rowCount`,
  `Papers.arxiv_2210_01516.colCount`: bivariate marginals and sample cell/marginal counts.
* `Papers.arxiv_2210_01516.literalTableConvergenceCov`,
  `Papers.arxiv_2210_01516.exists_literalTableConvergenceCov_ne_true_cov`: disproof of the
  literal covariance formula printed at `Resampling_CMI_revised.tex:279` on a positive
  `Fin 2 × Fin 2` product PMF.
* `Papers.arxiv_2210_01516.cond_pi_map_tableCount_eq`,
  `Papers.arxiv_2210_01516.cond_map_tableCount_eq_of_iid`,
  `Papers.arxiv_2210_01516.ae_tendstoInDistribution_tableHypergeom_of_iid`,
  `Papers.arxiv_2210_01516.ae_tendstoInDistribution_cond_tableCount_of_iid`: sharp repair of
  Theorem 3.
* `Papers.arxiv_2210_01516.liftBivariatePMF`, `Papers.arxiv_2210_01516.liftBivariateSample`,
  `Papers.arxiv_2210_01516.map_tableCount_cpResampleMeasure_lift`,
  `Papers.arxiv_2210_01516.cpCovMatrix_liftBivariatePMF`,
  `Papers.arxiv_2210_01516.ae_tendstoInDistribution_uncondPerm_of_iid`: Remark 1
  specialization to unconditional permutation of $X$ holding $Y$ fixed.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 3.1.2, Theorem 3 (`\label{table_convergence}`, lines 270–280) and Remark 1
  (lines 282–291): `literalTableConvergenceCov`, `exists_literalTableConvergenceCov_ne_true_cov`,
  `cond_pi_map_tableCount_eq`, `cond_map_tableCount_eq_of_iid`,
  `ae_tendstoInDistribution_tableHypergeom_of_iid`,
  `ae_tendstoInDistribution_cond_tableCount_of_iid`,
  `map_tableCount_cpResampleMeasure_lift`, `cpCovMatrix_liftBivariatePMF`,
  `ae_tendstoInDistribution_uncondPerm_of_iid`.

## Formalization notes

In `arXiv:2210.01516v2`, line 279 (`Theorem \ref{table_convergence}`, `\eqref{tabhyp_covmatrix}`)
prints $\Sigma_{i,j}^{k,l} = p_{i.}(\delta_{ik} - p_{.k}) p_{.j}(\delta_{jl} - p_{l.})$ with
swapped marginal subscripts $p_{.k}$ and $p_{l.}$ instead of $p_{k.}$ and $p_{.l}$ (cf.
`Resampling_CMI_revised.tex:290` and `\eqref{eq:cov}` at `Resampling_CMI_revised.tex:330`). This
literal formula is neither symmetric nor equal to the true limiting covariance
`tableHypergeomCov (rowMarginal p) (colMarginal p)`
(`exists_literalTableConvergenceCov_ne_true_cov`).
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_01516
open scoped Papers.arxiv_2210_01516

/-! ### 1. Bivariate Contingency Marginals, Theorem 3 Discrepancy, and Sharp Repair -/

section Theorem3AndErratum

private lemma card_fiber_of_sigma_equiv {I α : Type*} [Fintype I] [DecidableEq α]
    {c : α → ℕ} (e : I ≃ Σ u : α, Fin (c u)) (u : α) :
    (Finset.univ.filter fun i : I ↦ (e i).1 = u).card = c u := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin (c u))
  exact
    { toFun := fun ⟨i, hi⟩ ↦ Fin.cast (congrArg c hi) (e i).2
      invFun := fun m ↦ ⟨e.symm ⟨u, m⟩, congrArg Sigma.fst (e.apply_symm_apply ⟨u, m⟩)⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        change e.symm ⟨u, Fin.cast (congrArg c hi) (e i).2⟩ = i
        apply e.injective
        rw [e.apply_symm_apply]
        have hcast : ∀ (q : Σ u', Fin (c u')) (hq : q.1 = u),
            (⟨u, Fin.cast (congrArg c hq) q.2⟩ : Σ u', Fin (c u')) = q := by
          rintro ⟨_, _⟩ rfl; rfl
        exact hcast (e i) hi
      right_inv := fun m ↦ Fin.ext <| by
        have hp : e (e.symm ⟨u, m⟩) = ⟨u, m⟩ := e.apply_symm_apply ⟨u, m⟩
        simpa using congrArg (fun q : Σ u', Fin (c u') ↦ (q.2 : ℕ)) hp }

private lemma subtype_val_equiv_congr {I α : Type*} {f g : I → α}
    (e : ∀ a, {i : I // f i = a} ≃ {j : I // g j = a})
    {a b : α} (hab : a = b) (i : I) (hfa : f i = a) (hfb : f i = b) :
    (e a ⟨i, hfa⟩).1 = (e b ⟨i, hfb⟩).1 := by
  subst hab; rfl

private lemma subtype_val_equiv_symm_congr {I α : Type*} {f g : I → α}
    (e : ∀ a, {i : I // f i = a} ≃ {j : I // g j = a})
    {a b : α} (hab : a = b) (j : I) (hga : g j = a) (hgb : g j = b) :
    ((e a).symm ⟨j, hga⟩).1 = ((e b).symm ⟨j, hgb⟩).1 := by
  subst hab; rfl

/-- Row marginal probability $p_{x.} = \sum_{y \in \mathcal{Y}} p(x, y)$ of a bivariate PMF
`p : PMF (𝒳 × 𝒴)`. -/
def rowMarginal {𝒳 𝒴 : Type*} [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (x : 𝒳) : ℝ :=
  ∑ y : 𝒴, (p (x, y)).toReal

/-- Definitional unfolding of `rowMarginal`. -/
theorem rowMarginal_def {𝒳 𝒴 : Type*} [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (x : 𝒳) :
    rowMarginal p x = ∑ y : 𝒴, (p (x, y)).toReal := by rfl

/-- Column marginal probability $p_{.y} = \sum_{x \in \mathcal{X}} p(x, y)$ of a bivariate PMF
`p : PMF (𝒳 × 𝒴)`. -/
def colMarginal {𝒳 𝒴 : Type*} [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) (y : 𝒴) : ℝ :=
  ∑ x : 𝒳, (p (x, y)).toReal

/-- Definitional unfolding of `colMarginal`. -/
theorem colMarginal_def {𝒳 𝒴 : Type*} [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) (y : 𝒴) :
    colMarginal p y = ∑ x : 𝒳, (p (x, y)).toReal := by rfl

theorem rowMarginal_nonneg {𝒳 𝒴 : Type*} [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) (x : 𝒳) :
    0 ≤ rowMarginal p x :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem colMarginal_nonneg {𝒳 𝒴 : Type*} [Fintype 𝒳] (p : PMF (𝒳 × 𝒴)) (y : 𝒴) :
    0 ≤ colMarginal p y :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp]
theorem sum_rowMarginal {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    ∑ x : 𝒳, rowMarginal p x = 1 := by
  have h := PMF.sum_toReal_eq_one p
  rw [Fintype.sum_prod_type] at h
  simpa only [rowMarginal_def] using h

@[simp]
theorem sum_colMarginal {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) :
    ∑ y : 𝒴, colMarginal p y = 1 := by
  have h := PMF.sum_toReal_eq_one p
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h
  simpa only [colMarginal_def] using h

theorem rowMarginal_pos {𝒳 𝒴 : Type*} [Fintype 𝒴] {p : PMF (𝒳 × 𝒴)}
    (hp : ∀ xy, 0 < p xy) (x : 𝒳) : 0 < rowMarginal p x := by
  obtain ⟨⟨_, y₀⟩, _⟩ := p.support_nonempty
  have hxy : 0 < (p (x, y₀)).toReal := ENNReal.toReal_pos (hp (x, y₀)).ne' (p.apply_ne_top _)
  rw [rowMarginal_def]
  exact hxy.trans_le
    (Finset.single_le_sum (f := fun y ↦ (p (x, y)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y₀))

theorem colMarginal_pos {𝒳 𝒴 : Type*} [Fintype 𝒳] {p : PMF (𝒳 × 𝒴)}
    (hp : ∀ xy, 0 < p xy) (y : 𝒴) : 0 < colMarginal p y := by
  obtain ⟨⟨x₀, _⟩, _⟩ := p.support_nonempty
  have hxy : 0 < (p (x₀, y)).toReal := ENNReal.toReal_pos (hp (x₀, y)).ne' (p.apply_ne_top _)
  rw [colMarginal_def]
  exact hxy.trans_le
    (Finset.single_le_sum (f := fun x ↦ (p (x, y)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x₀))

theorem rowMarginal_mem_posSimplex {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy) : rowMarginal p ∈ posSimplex 𝒳 :=
  mem_posSimplex_iff.mpr ⟨rowMarginal_pos hp, sum_rowMarginal p⟩

theorem colMarginal_mem_posSimplex {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy) : colMarginal p ∈ posSimplex 𝒴 :=
  mem_posSimplex_iff.mpr ⟨colMarginal_pos hp, sum_colMarginal p⟩

/-- Contingency-table cell counts $n_{xy}$ of a bivariate sample `s : Fin n → 𝒳 × 𝒴`. -/
def tableCount {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) : 𝒳 × 𝒴 → ℕ :=
  fun xy ↦ Nat.card {r : Fin n // s r = xy}

/-- Definitional unfolding of `tableCount`. -/
theorem tableCount_def {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) :
    tableCount s = fun xy ↦ Nat.card {r : Fin n // s r = xy} := by rfl

/-- Coordinate evaluation of `tableCount`. -/
@[simp, grind =]
theorem tableCount_apply {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) (xy : 𝒳 × 𝒴) :
    tableCount s xy = Nat.card {r : Fin n // s r = xy} := by rfl

theorem tableCount_eq_card_filter {n : ℕ} {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (s : Fin n → 𝒳 × 𝒴) (xy : 𝒳 × 𝒴) :
    tableCount s xy = (Finset.univ.filter fun r : Fin n ↦ s r = xy).card := by
  rw [tableCount_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Row marginal sample counts $n_{x.}$ of a bivariate sample `s : Fin n → 𝒳 × 𝒴`. -/
def rowCount {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) : 𝒳 → ℕ :=
  fun x ↦ Nat.card {r : Fin n // (s r).1 = x}

/-- Definitional unfolding of `rowCount`. -/
theorem rowCount_def {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) :
    rowCount s = fun x ↦ Nat.card {r : Fin n // (s r).1 = x} := by rfl

/-- Coordinate evaluation of `rowCount`. -/
@[simp, grind =]
theorem rowCount_apply {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    rowCount s x = Nat.card {r : Fin n // (s r).1 = x} := by rfl

theorem rowCount_eq_card_filter {n : ℕ} {𝒳 𝒴 : Type*} [DecidableEq 𝒳]
    (s : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    rowCount s x = (Finset.univ.filter fun r : Fin n ↦ (s r).1 = x).card := by
  rw [rowCount_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Column marginal sample counts $n_{.y}$ of a bivariate sample `s : Fin n → 𝒳 × 𝒴`. -/
def colCount {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) : 𝒴 → ℕ :=
  fun y ↦ Nat.card {r : Fin n // (s r).2 = y}

/-- Definitional unfolding of `colCount`. -/
theorem colCount_def {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) :
    colCount s = fun y ↦ Nat.card {r : Fin n // (s r).2 = y} := by rfl

/-- Coordinate evaluation of `colCount`. -/
@[simp, grind =]
theorem colCount_apply {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) (y : 𝒴) :
    colCount s y = Nat.card {r : Fin n // (s r).2 = y} := by rfl

theorem colCount_eq_card_filter {n : ℕ} {𝒳 𝒴 : Type*} [DecidableEq 𝒴]
    (s : Fin n → 𝒳 × 𝒴) (y : 𝒴) :
    colCount s y = (Finset.univ.filter fun r : Fin n ↦ (s r).2 = y).card := by
  rw [colCount_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_rowCount {n : ℕ} {𝒳 𝒴 : Type*} [Fintype 𝒳] (s : Fin n → 𝒳 × 𝒴) :
    ∑ x : 𝒳, rowCount s x = n := by
  classical
  simp_rw [rowCount_eq_card_filter]
  simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ) (f := fun r ↦ (s r).1) (fun _ _ ↦ Finset.mem_univ _)).symm

theorem sum_colCount {n : ℕ} {𝒳 𝒴 : Type*} [Fintype 𝒴] (s : Fin n → 𝒳 × 𝒴) :
    ∑ y : 𝒴, colCount s y = n := by
  classical
  simp_rw [colCount_eq_card_filter]
  simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ) (f := fun r ↦ (s r).2) (fun _ _ ↦ Finset.mem_univ _)).symm

theorem sum_tableCount_right {n : ℕ} {𝒳 𝒴 : Type*} [Fintype 𝒴]
    (s : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ∑ y : 𝒴, tableCount s (x, y) = rowCount s x := by
  classical
  simp_rw [tableCount_eq_card_filter, rowCount_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun r : Fin n ↦ (s r).1 = x) (t := Finset.univ)
    (f := fun r ↦ (s r).2) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg Finset.card ?_
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]

theorem sum_tableCount_left {n : ℕ} {𝒳 𝒴 : Type*} [Fintype 𝒳]
    (s : Fin n → 𝒳 × 𝒴) (y : 𝒴) :
    ∑ x : 𝒳, tableCount s (x, y) = colCount s y := by
  classical
  simp_rw [tableCount_eq_card_filter, colCount_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun r : Fin n ↦ (s r).2 = y) (t := Finset.univ)
    (f := fun r ↦ (s r).1) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, and_comm]

theorem validTable_tableCount {n : ℕ} {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (s : Fin n → 𝒳 × 𝒴) :
    validTable (rowCount s) (colCount s) (tableCount s) :=
  (validTable_iff _ _ _).mpr ⟨fun x ↦ sum_tableCount_right s x, fun y ↦ sum_tableCount_left s y⟩

/-- Verbatim formula for the covariance matrix printed in `arXiv:2210.01516v2`,
`Resampling_CMI_revised.tex`, line 279:
`p_{i.} * (δ_{ik} - p_{.k}) * p_{.j} * (δ_{jl} - p_{l.})`. -/
def literalTableConvergenceCov {d : ℕ} (p : PMF (Fin d × Fin d)) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun a b ↦
    rowMarginal p a.1 * ((if a.1 = b.1 then 1 else 0) - colMarginal p b.1) *
      colMarginal p a.2 * ((if a.2 = b.2 then 1 else 0) - rowMarginal p b.2)

/-- Definitional unfolding of `literalTableConvergenceCov`. -/
theorem literalTableConvergenceCov_def {d : ℕ} (p : PMF (Fin d × Fin d)) :
    literalTableConvergenceCov p = Matrix.of fun a b ↦
      rowMarginal p a.1 * ((if a.1 = b.1 then 1 else 0) - colMarginal p b.1) *
        colMarginal p a.2 * ((if a.2 = b.2 then 1 else 0) - rowMarginal p b.2) := by rfl

/-- Entrywise evaluation of `literalTableConvergenceCov`. -/
@[simp, grind =]
theorem literalTableConvergenceCov_apply {d : ℕ} (p : PMF (Fin d × Fin d))
    (a b : Fin d × Fin d) :
    literalTableConvergenceCov p a b =
      rowMarginal p a.1 * ((if a.1 = b.1 then 1 else 0) - colMarginal p b.1) *
        colMarginal p a.2 * ((if a.2 = b.2 then 1 else 0) - rowMarginal p b.2) := by rfl

/-- **Discrepancy disproof (`Resampling_CMI_revised.tex:279`)**: on `Fin 2 × Fin 2`, the strictly
positive independent product distribution with marginals `α = (1/4, 3/4)` and `β = (1/3, 2/3)`
satisfies all hypotheses of Theorem 3, yet
`literalTableConvergenceCov p` fails to be symmetric (entries `((1, 0), (0, 0)) = -1/16` vs
`((0, 0), (1, 0)) = -1/24`) and differs at `((0, 1), (0, 1))` from the true limiting covariance
`tableHypergeomCov (rowMarginal p) (colMarginal p)` (`1/36 ≠ 1/24`). -/
theorem exists_literalTableConvergenceCov_ne_true_cov :
    ∃ p : PMF (Fin 2 × Fin 2),
      (∀ xy, 0 < p xy) ∧
      (∀ x y, (p (x, y)).toReal = rowMarginal p x * colMarginal p y) ∧
      ¬ (literalTableConvergenceCov p).IsSymm ∧
      literalTableConvergenceCov p (0, 1) (0, 1) ≠
        tableHypergeomCov (rowMarginal p) (colMarginal p) (0, 1) (0, 1) := by
  let α : Fin 2 → ℝ≥0∞ := ![ENNReal.ofReal (1 / 4), ENNReal.ofReal (3 / 4)]
  let β : Fin 2 → ℝ≥0∞ := ![ENNReal.ofReal (1 / 3), ENNReal.ofReal (2 / 3)]
  let p : PMF (Fin 2 × Fin 2) :=
    PMF.ofFintype (fun xy : Fin 2 × Fin 2 ↦ α xy.1 * β xy.2) (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Fin.sum_univ_two, α, β]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, ENNReal.ofReal_one, mul_one, mul_one,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, ENNReal.ofReal_one])
  have hp_pos : ∀ xy : Fin 2 × Fin 2, 0 < p xy := fun ⟨x, y⟩ ↦ by
    fin_cases x <;> fin_cases y <;>
      simp [p, α, β]
  have hp_real : ∀ x y : Fin 2, (p (x, y)).toReal = (α x).toReal * (β y).toReal := fun x y ↦ by
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_mul]
  have hrow0 : rowMarginal p 0 = 1 / 4 := by
    simp [rowMarginal_def, Fin.sum_univ_two, hp_real, α, β]; norm_num
  have hrow1 : rowMarginal p 1 = 3 / 4 := by
    simp [rowMarginal_def, Fin.sum_univ_two, hp_real, α, β]; norm_num
  have hcol0 : colMarginal p 0 = 1 / 3 := by
    simp [colMarginal_def, Fin.sum_univ_two, hp_real, α, β]; norm_num
  have hcol1 : colMarginal p 1 = 2 / 3 := by
    simp [colMarginal_def, Fin.sum_univ_two, hp_real, α, β]; norm_num
  have hp_ind : ∀ x y : Fin 2, (p (x, y)).toReal = rowMarginal p x * colMarginal p y :=
    fun x y ↦ by
      fin_cases x <;> fin_cases y <;>
        simp [hp_real, hrow0, hrow1, hcol0, hcol1, α, β] <;> norm_num
  have hnsymm : ¬ (literalTableConvergenceCov p).IsSymm := by
    intro hsym
    have h1 := congrFun (congrFun hsym.eq (0, 0)) (1, 0)
    simp only [Matrix.transpose_apply, literalTableConvergenceCov_apply, hrow0, hrow1, hcol0,
      hcol1] at h1
    norm_num at h1
  have hne : literalTableConvergenceCov p (0, 1) (0, 1) ≠
      tableHypergeomCov (rowMarginal p) (colMarginal p) (0, 1) (0, 1) := by
    simp only [literalTableConvergenceCov_apply, tableHypergeomCov_apply, hrow0, hrow1, hcol0,
      hcol1]
    norm_num
  exact ⟨p, hp_pos, hp_ind, hnsymm, hne⟩

private lemma exists_fun_of_counts {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (hc : ∑ u : α, c u = n) :
    ∃ f : Fin n → α, (fun u ↦ (Finset.univ.filter fun i : Fin n ↦ f i = u).card) = c := by
  have he : Fin n ≃ Σ u : α, Fin (c u) :=
    Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_sigma]; simp_rw [Fintype.card_fin, hc])
  exact ⟨fun i ↦ (he i).1, funext fun u ↦ card_fiber_of_sigma_equiv he u⟩

private lemma card_filter_fun_eq_factorial_div {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (hc : ∑ u : α, c u = n) :
    (Finset.univ.filter fun f : Fin n → α ↦
        (fun u ↦ (Finset.univ.filter fun i : Fin n ↦ f i = u).card) = c).card *
      ∏ u : α, (c u).factorial = n.factorial := by
  classical
  obtain ⟨f₀, hf₀_cnt⟩ := exists_fun_of_counts c hc
  let S : Finset (Fin n → α) :=
    Finset.univ.filter fun f ↦ (fun u ↦ (Finset.univ.filter fun i : Fin n ↦ f i = u).card) = c
  let Φ : Equiv.Perm (Fin n) → Fin n → α := fun g i ↦ f₀ (g i)
  have hΦ_mem : ∀ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), Φ g ∈ S := fun g _ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hf₀_cnt]
    funext u
    exact Finset.card_bij (fun i _ ↦ g i)
      (fun i hi ↦ by simpa [Φ] using hi)
      (fun _ _ _ _ h ↦ g.injective h)
      (fun j hj ↦ ⟨g.symm j, by simpa [Φ] using hj, g.apply_symm_apply j⟩)
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := S) (f := Φ) hΦ_mem
  have hcard_fib : ∀ f ∈ S,
      (Finset.univ.filter fun g : Equiv.Perm (Fin n) ↦ Φ g = f).card =
        ∏ u : α, (c u).factorial := by
    intro f hf
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have heq_card (u : α) :
        Fintype.card {i : Fin n // f i = u} = Fintype.card {i : Fin n // f₀ i = u} := by
      simp only [Fintype.card_subtype]
      exact (congrFun hf u).trans (congrFun hf₀_cnt u).symm
    let eu (u : α) : {i : Fin n // f i = u} ≃ {i : Fin n // f₀ i = u} :=
      Fintype.equivOfCardEq (heq_card u)
    let g₀ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ (eu (f i) ⟨i, rfl⟩).1
        invFun := fun j ↦ ((eu (f₀ j)).symm ⟨j, rfl⟩).1
        left_inv := fun i ↦ by
          dsimp only
          have hprop : f₀ (eu (f i) ⟨i, rfl⟩).1 = f i := (eu (f i) ⟨i, rfl⟩).2
          rw [subtype_val_equiv_symm_congr eu hprop (eu (f i) ⟨i, rfl⟩).1 rfl hprop]
          exact congrArg Subtype.val ((eu (f i)).symm_apply_apply ⟨i, rfl⟩)
        right_inv := fun j ↦ by
          dsimp only
          have hprop : f ((eu (f₀ j)).symm ⟨j, rfl⟩).1 = f₀ j := ((eu (f₀ j)).symm ⟨j, rfl⟩).2
          rw [subtype_val_equiv_congr eu hprop ((eu (f₀ j)).symm ⟨j, rfl⟩).1 rfl hprop]
          exact congrArg Subtype.val ((eu (f₀ j)).apply_symm_apply ⟨j, rfl⟩) }
    have hg₀ : Φ g₀ = f := funext fun i ↦ (eu (f i) ⟨i, rfl⟩).2
    have hcard_H : Fintype.card (stratumPerms f₀) = ∏ u : α, (c u).factorial := by
      rw [card_stratumPerms f₀]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [congrFun hf₀_cnt u]
    rw [← hcard_H, ← Finset.card_univ]
    refine Finset.card_bij
      (fun g hg ↦ ⟨g * g₀⁻¹, mem_stratumPerms_iff.mpr fun j ↦ ?_⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_right_cancel (congrArg Subtype.val heq))
      (fun τ _ ↦ ⟨τ.1 * g₀, ?_, Subtype.ext (by group)⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have h1 := congrFun hg (g₀⁻¹ j)
      have h2 := congrFun hg₀ (g₀⁻¹ j)
      simpa [Φ, Equiv.Perm.mul_apply] using h1.trans h2.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i
      simpa [Φ, Equiv.Perm.mul_apply] using
        (mem_stratumPerms_iff.mp τ.2 (g₀ i)).trans (congrFun hg₀ i)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  rw [Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul] at hfib
  exact hfib.symm

private lemma pi_toMeasure_marginals_ne_zero {n : ℕ} {𝒳 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy) {a : 𝒳 → ℕ} {b : 𝒴 → ℕ}
    (ha : ∑ x : 𝒳, a x = n) (hb : ∑ y : 𝒴, b y = n) :
    (Measure.pi fun _ : Fin n ↦ p.toMeasure)
        {s : Fin n → 𝒳 × 𝒴 | rowCount s = a ∧ colCount s = b} ≠ 0 := by
  classical
  obtain ⟨sx, hsx⟩ := exists_fun_of_counts a ha
  obtain ⟨sy, hsy⟩ := exists_fun_of_counts b hb
  let s₀ : Fin n → 𝒳 × 𝒴 := fun r ↦ (sx r, sy r)
  have hs₀_row : rowCount s₀ = a := by
    funext x; rw [rowCount_eq_card_filter]; exact congrFun hsx x
  have hs₀_col : colCount s₀ = b := by
    funext y; rw [colCount_eq_card_filter]; exact congrFun hsy y
  have hs₀_pos : 0 < (Measure.pi fun _ : Fin n ↦ p.toMeasure) {s₀} := by
    rw [Measure.pi_singleton]
    simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun r _ ↦ (hp (s₀ r)).ne'
  have hsub : ({s₀} : Set (Fin n → 𝒳 × 𝒴)) ⊆ {s | rowCount s = a ∧ colCount s = b} :=
    Set.singleton_subset_iff.mpr ⟨hs₀_row, hs₀_col⟩
  exact (hs₀_pos.trans_le (measure_mono hsub)).ne'

private lemma prod_comp_eq_prod_pow {n : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (g : Fin n → γ) (q : γ → ℝ≥0∞) (c₀ : γ → ℕ)
    (hc₀ : ∀ u, (Finset.univ.filter fun r : Fin n ↦ g r = u).card = c₀ u) :
    ∏ r : Fin n, q (g r) = ∏ u : γ, (q u) ^ (c₀ u) := by
  refine (Finset.prod_fiberwise Finset.univ g (fun r ↦ q (g r))).symm.trans
    (Finset.prod_congr rfl fun u _ ↦ ?_)
  have hconst := Finset.prod_congr (s₁ := Finset.univ.filter fun r : Fin n ↦ g r = u)
    rfl fun r hr ↦ congrArg q (Finset.mem_filter.mp hr).2
  rw [hconst, Finset.prod_const, hc₀ u]

/-- **Exact finite-sample conditional law for Theorem 3**: for an
i.i.d. sample of size `n` from an independent bivariate PMF `p`, the conditional distribution of
the contingency table `tableCount` given row and column marginals `(a, b)` equals
`tableHypergeomMeasure a b` whenever the marginal event has nonzero probability. -/
theorem cond_pi_map_tableCount_eq {n : ℕ} {𝒳 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hind : ∀ x y, (p (x, y)).toReal = rowMarginal p x * colMarginal p y)
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ)
    (hpos : (Measure.pi fun _ : Fin n ↦ p.toMeasure)
      {s : Fin n → 𝒳 × 𝒴 | rowCount s = a ∧ colCount s = b} ≠ 0) :
    (((Measure.pi fun _ : Fin n ↦ p.toMeasure)[|
        {s : Fin n → 𝒳 × 𝒴 | rowCount s = a ∧ colCount s = b}]).map tableCount) =
      tableHypergeomMeasure a b := by
  classical
  let μ := Measure.pi fun _ : Fin n ↦ p.toMeasure
  let E : Set (Fin n → 𝒳 × 𝒴) := {s | rowCount s = a ∧ colCount s = b}
  have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
  let pX : 𝒳 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (rowMarginal p x)
  let pY : 𝒴 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (colMarginal p y)
  let c : ℝ≥0∞ := (∏ x : 𝒳, (pX x) ^ (a x)) * (∏ y : 𝒴, (pY y) ^ (b y))
  have hp_fac (x : 𝒳) (y : 𝒴) : p (x, y) = pX x * pY y := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top (x, y)), hind x y,
      ENNReal.ofReal_mul (rowMarginal_nonneg p x)]
  have hsing_c : ∀ s ∈ E, μ {s} = c := fun s hs ↦ by
    rcases hs with ⟨hrow, hcol⟩
    rw [Measure.pi_singleton]
    simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), hp_fac,
      Finset.prod_mul_distrib]
    congr 1
    · exact prod_comp_eq_prod_pow (fun r ↦ (s r).1) pX a fun x ↦ by
        rw [← rowCount_eq_card_filter]; exact congrFun hrow x
    · exact prod_comp_eq_prod_pow (fun r ↦ (s r).2) pY b fun y ↦ by
        rw [← colCount_eq_card_filter]; exact congrFun hcol y
  have hsum_fin (S : Finset (Fin n → 𝒳 × 𝒴)) (hS : ∀ s ∈ S, μ {s} = c) :
      μ (S : Set (Fin n → 𝒳 × 𝒴)) = (S.card : ℝ≥0∞) * c := by
    have hU : (S : Set (Fin n → 𝒳 × 𝒴)) = ⋃ s ∈ S, {s} := by ext; simp
    rw [hU,
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _),
      Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]
  let SE : Finset (Fin n → 𝒳 × 𝒴) := Finset.univ.filter fun s ↦ rowCount s = a ∧ colCount s = b
  have hE_eq : E = (SE : Set (Fin n → 𝒳 × 𝒴)) := by ext s; simp [E, SE]
  have hμE : μ E = (SE.card : ℝ≥0∞) * c :=
    hE_eq ▸ hsum_fin SE fun s hs ↦ hsing_c s (by simpa [E, SE] using hs)
  have hSE_ne : SE.card ≠ 0 := fun hc0 ↦ hpos (by rw [hμE, hc0]; simp)
  have hc_ne_zero : c ≠ 0 := fun hc0 ↦ hpos (by rw [hμE, hc0]; simp)
  have hc_ne_top : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  obtain ⟨s_wit, hs_wit⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hSE_ne)
  have ha_sum : ∑ x : 𝒳, a x = n := (Finset.mem_filter.mp hs_wit).2.1 ▸ sum_rowCount s_wit
  have hb_sum : ∑ y : 𝒴, b y = n := (Finset.mem_filter.mp hs_wit).2.2 ▸ sum_colCount s_wit
  have hSE_mul : SE.card * ((∏ x : 𝒳, (a x).factorial) * (∏ y : 𝒴, (b y).factorial)) =
      n.factorial * n.factorial := by
    have hbij : SE.card =
        (Finset.univ.filter fun sx : Fin n → 𝒳 ↦
            (fun x ↦ (Finset.univ.filter fun r : Fin n ↦ sx r = x).card) = a).card *
          (Finset.univ.filter fun sy : Fin n → 𝒴 ↦
            (fun y ↦ (Finset.univ.filter fun r : Fin n ↦ sy r = y).card) = b).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun s _ ↦ (fun r ↦ (s r).1, fun r ↦ (s r).2))
        (fun s hs ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun q hq ↦ ?_)
      · simp only [SE, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · funext x; rw [← rowCount_eq_card_filter]; exact congrFun hs.1 x
        · funext y; rw [← colCount_eq_card_filter]; exact congrFun hs.2 y
      · ext r <;> [exact congrFun (congrArg Prod.fst heq) r;
          exact congrFun (congrArg Prod.snd heq) r]
      · rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        refine ⟨fun r ↦ (q.1 r, q.2 r), ?_, rfl⟩
        simp only [SE, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨funext fun x ↦ by rw [rowCount_eq_card_filter]; exact congrFun hq1 x,
          funext fun y ↦ by rw [colCount_eq_card_filter]; exact congrFun hq2 y⟩
    rw [hbij, mul_mul_mul_comm, card_filter_fun_eq_factorial_div a ha_sum,
      card_filter_fun_eq_factorial_div b hb_sum]
  apply Measure.ext_of_singleton; intro k
  rw [Measure.map_apply (measurable_of_countable tableCount) (measurableSet_singleton k),
    ProbabilityTheory.cond_apply hE_meas, tableHypergeomMeasure_singleton]
  by_cases hk : validTable a b k
  · have hk' := (validTable_iff a b k).mp hk
    let Sk : Finset (Fin n → 𝒳 × 𝒴) := Finset.univ.filter fun s ↦ tableCount s = k
    have hinter_eq : E ∩ tableCount ⁻¹' {k} = (Sk : Set (Fin n → 𝒳 × 𝒴)) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_coe, Sk, Finset.mem_filter, Finset.mem_univ, true_and, E]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨funext fun x ↦ ?_, funext fun y ↦ ?_⟩, h⟩⟩
      · rw [← sum_tableCount_right s x, h]; exact hk'.1 x
      · rw [← sum_tableCount_left s y, h]; exact hk'.2 y
    have hμ_inter : μ (E ∩ tableCount ⁻¹' {k}) = (Sk.card : ℝ≥0∞) * c :=
      hinter_eq ▸ hsum_fin Sk fun s hs ↦ hsing_c s ((Set.ext_iff.mp hinter_eq s).mpr hs).1
    rw [hμ_inter, hμE, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hSE_ne))
      (Or.inl (ENNReal.natCast_ne_top _))]
    have hcancel : ((SE.card : ℝ≥0∞)⁻¹ * c⁻¹) * ((Sk.card : ℝ≥0∞) * c) =
        (Sk.card : ℝ≥0∞) / (SE.card : ℝ≥0∞) := by
      rw [div_eq_mul_inv, mul_mul_mul_comm, mul_comm c⁻¹ c,
        ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, mul_one, mul_comm]
    rw [hcancel, tableHypergeomWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hk' h, ha_sum]
    have hk_sum : ∑ p : 𝒳 × 𝒴, k p = n := by
      rw [Fintype.sum_prod_type]; simp_rw [hk'.1]; exact ha_sum
    have hSk_mul := card_filter_fun_eq_factorial_div k hk_sum
    have hSk_eq : Sk.card = (Finset.univ.filter fun s : Fin n → 𝒳 × 𝒴 ↦
        (fun xy ↦ (Finset.univ.filter fun r : Fin n ↦ s r = xy).card) = k).card :=
      congrArg Finset.card (Finset.filter_congr fun s _ ↦ by
        simp only [funext_iff, tableCount_eq_card_filter])
    rw [← hSk_eq] at hSk_mul
    have hprod_k : ∏ x : 𝒳, ∏ y : 𝒴, ((k (x, y)).factorial : ℝ≥0∞) =
        ((∏ p : 𝒳 × 𝒴, (k p).factorial : ℕ) : ℝ≥0∞) := by
      push_cast; exact (Fintype.prod_prod_type fun p : 𝒳 × 𝒴 ↦ ((k p).factorial : ℝ≥0∞)).symm
    rw [hprod_k]
    rw [ENNReal.div_eq_div_iff
      (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos n).ne')
        (by exact_mod_cast (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
      (by exact_mod_cast hSE_ne) (ENNReal.natCast_ne_top _)]
    norm_cast
    calc
      (n.factorial * ∏ p : 𝒳 × 𝒴, (k p).factorial) * Sk.card
          = (Sk.card * ∏ p : 𝒳 × 𝒴, (k p).factorial) * n.factorial := by ring
      _ = n.factorial * n.factorial := by rw [hSk_mul]
      _ = SE.card * ((∏ x : 𝒳, (a x).factorial) * (∏ y : 𝒴, (b y).factorial)) := hSE_mul.symm
  · have hemp : E ∩ tableCount ⁻¹' {k} = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, E]
      intro ⟨⟨hrow, hcol⟩, htab⟩
      exact hk (hrow ▸ hcol ▸ htab ▸ validTable_tableCount s)
    rw [hemp, measure_empty, mul_zero, tableHypergeomWeight_def,
      ite_eq_right_iff.mpr fun h ↦ absurd ((validTable_iff a b k).mpr h) hk]

/-- **Theorem 3 (`\label{table_convergence}`, finite-sample conditional law for i.i.d.
observations)**: for an i.i.d. sample `(seq i)_{i=0}^{n-1}` from a strictly positive independent
bivariate PMF `p`, the conditional law of the contingency table `tableCount (seq|_n)` given row
marginals `a` and column marginals `b` (with `∑ x, a x = n = ∑ y, b y`) equals
`tableHypergeomMeasure a b`. -/
theorem cond_map_tableCount_eq_of_iid {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy)
    (hind : ∀ x y, (p (x, y)).toReal = rowMarginal p x * colMarginal p y)
    {seq : ℕ → Ω → 𝒳 × 𝒴} (hmeas : ∀ i, Measurable (seq i))
    (hindep : iIndepFun seq P) (hlaw : ∀ i, P.map (seq i) = p.toMeasure)
    (n : ℕ) (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (ha : ∑ x : 𝒳, a x = n) (hb : ∑ y : 𝒴, b y = n) :
    ((P[| {ω | rowCount (fun i : Fin n ↦ seq i ω) = a ∧
        colCount (fun i : Fin n ↦ seq i ω) = b}]).map
      (fun ω ↦ tableCount (fun i : Fin n ↦ seq i ω))) = tableHypergeomMeasure a b := by
  classical
  let S : Ω → Fin n → 𝒳 × 𝒴 := fun ω i ↦ seq i.1 ω
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun i ↦ hmeas i.1
  have hS_law : P.map S = Measure.pi fun _ : Fin n ↦ p.toMeasure := by
    have hind_fin : iIndepFun (fun i : Fin n ↦ seq i.1) P := hindep.precomp Fin.val_injective
    change P.map (fun ω (i : Fin n) ↦ seq i.1 ω) = _
    rw [hind_fin.map_fun_eq_pi_map fun i : Fin n ↦ (hmeas i.1).aemeasurable]
    congr 1; funext i; exact hlaw i.1
  let E : Set (Fin n → 𝒳 × 𝒴) := {s | rowCount s = a ∧ colCount s = b}
  have hpos : (Measure.pi fun _ : Fin n ↦ p.toMeasure) E ≠ 0 :=
    pi_toMeasure_marginals_ne_zero hp ha hb
  have hcond_map :
      ((P[| S ⁻¹' E]).map (tableCount ∘ S)) = ((P.map S)[| E]).map tableCount := by
    apply Measure.ext_of_singleton; intro k
    rw [Measure.map_apply ((measurable_of_countable tableCount).comp hS_meas)
        (measurableSet_singleton k),
      Measure.map_apply (measurable_of_countable tableCount) (measurableSet_singleton k),
      ProbabilityTheory.cond_apply (MeasurableSet.of_discrete.preimage hS_meas),
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      Measure.map_apply hS_meas MeasurableSet.of_discrete,
      Measure.map_apply hS_meas (MeasurableSet.of_discrete.inter
        ((measurableSet_singleton k).preimage (measurable_of_countable tableCount)))]
    rfl
  change ((P[| S ⁻¹' E]).map (tableCount ∘ S)) = _
  rw [hcond_map, hS_law]
  exact cond_pi_map_tableCount_eq hind a b hpos

end Theorem3AndErratum

/-! ### 2. Remark 1 and Almost-Sure Convergence in Theorem 3 -/

section Remark1AndTheorem3Asymptotics

/-- Lifting a bivariate distribution `p : PMF (𝒳 × 𝒴)` to `PMF (𝒳 × 𝒴 × Unit)` via
`(x, y) ↦ (x, y, ())`. -/
def liftBivariatePMF {𝒳 𝒴 : Type*} (p : PMF (𝒳 × 𝒴)) : PMF (𝒳 × 𝒴 × Unit) :=
  p.map fun xy ↦ (xy.1, xy.2, ())

/-- Definitional unfolding of `liftBivariatePMF`. -/
theorem liftBivariatePMF_def {𝒳 𝒴 : Type*} (p : PMF (𝒳 × 𝒴)) :
    liftBivariatePMF p = p.map fun xy ↦ (xy.1, xy.2, ()) := by rfl

/-- Pointwise evaluation of `liftBivariatePMF`. -/
@[simp, grind =]
theorem liftBivariatePMF_apply {𝒳 𝒴 : Type*} (p : PMF (𝒳 × 𝒴)) (w : 𝒳 × 𝒴 × Unit) :
    liftBivariatePMF p w = p (w.1, w.2.1) := by
  rw [liftBivariatePMF_def, PMF.map_apply]
  refine (tsum_eq_single (w.1, w.2.1) fun xy hxy ↦ ?_).trans ?_
  · have hne : w ≠ (xy.1, xy.2, ()) := fun h ↦ hxy (by cases xy; cases w; simp_all)
    simp [hne]
  · have hw : w = (w.1, w.2.1, ()) := by rcases w with ⟨x, y, ⟨⟩⟩; rfl
    simp [← hw]

/-- Lifting a bivariate sample `s : Fin n → 𝒳 × 𝒴` to `Fin n → 𝒳 × 𝒴 × Unit` with trivial
stratum coordinate `()`. -/
def liftBivariateSample {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) :
    Fin n → 𝒳 × 𝒴 × Unit :=
  fun i ↦ ((s i).1, (s i).2, ())

/-- Definitional unfolding of `liftBivariateSample`. -/
theorem liftBivariateSample_def {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) :
    liftBivariateSample s = fun i ↦ ((s i).1, (s i).2, ()) := by rfl

/-- Coordinatewise evaluation of `liftBivariateSample`. -/
@[simp, grind =]
theorem liftBivariateSample_apply {n : ℕ} {𝒳 𝒴 : Type*} (s : Fin n → 𝒳 × 𝒴) (i : Fin n) :
    liftBivariateSample s i = ((s i).1, (s i).2, ()) := by rfl

private lemma liftBivariatePMF_pos {𝒳 𝒴 : Type*} {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy)
    (w : 𝒳 × 𝒴 × Unit) : 0 < liftBivariatePMF p w := by
  rw [liftBivariatePMF_apply]; exact hp (w.1, w.2.1)

private lemma marginalXZ_liftBivariatePMF {𝒳 𝒴 : Type*} [Fintype 𝒴] (p : PMF (𝒳 × 𝒴))
    (x : 𝒳) : marginalXZ (liftBivariatePMF p) x () = rowMarginal p x := by
  simp [marginalXZ_def, jointProb_def, rowMarginal_def]

private lemma marginalYZ_liftBivariatePMF {𝒳 𝒴 : Type*} [Fintype 𝒳] (p : PMF (𝒳 × 𝒴))
    (y : 𝒴) : marginalYZ (liftBivariatePMF p) y () = colMarginal p y := by
  simp [marginalYZ_def, jointProb_def, colMarginal_def]

private lemma marginalZ_liftBivariatePMF {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) : marginalZ (liftBivariatePMF p) () = 1 := by
  simp only [marginalZ_def, jointProb_def, liftBivariatePMF_apply]
  have h := PMF.sum_toReal_eq_one p
  rw [Fintype.sum_prod_type] at h
  exact h

private lemma condProbXGivenZ_liftBivariatePMF {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (x : 𝒳) :
    condProbXGivenZ (liftBivariatePMF p) x () = rowMarginal p x := by
  rw [condProbXGivenZ_def, marginalXZ_liftBivariatePMF, marginalZ_liftBivariatePMF, div_one]

private lemma condProbYGivenZ_liftBivariatePMF {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (y : 𝒴) :
    condProbYGivenZ (liftBivariatePMF p) y () = colMarginal p y := by
  rw [condProbYGivenZ_def, marginalYZ_liftBivariatePMF, marginalZ_liftBivariatePMF, div_one]

private lemma sampleCountXZ_liftBivariateSample {n : ℕ} {𝒳 𝒴 : Type*}
    (s : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    sampleCountXZ (liftBivariateSample s) x () = rowCount s x := by
  classical
  rw [sampleCountXZ_eq_card_filter, rowCount_eq_card_filter]
  congr 1; ext r; simp

private lemma sampleCountYZ_liftBivariateSample {n : ℕ} {𝒳 𝒴 : Type*}
    (s : Fin n → 𝒳 × 𝒴) (y : 𝒴) :
    sampleCountYZ (liftBivariateSample s) y () = colCount s y := by
  classical
  rw [sampleCountYZ_eq_card_filter, colCount_eq_card_filter]
  congr 1; ext r; simp

private lemma sampleCountZ_liftBivariateSample {n : ℕ} {𝒳 𝒴 : Type*}
    (s : Fin n → 𝒳 × 𝒴) : sampleCountZ (liftBivariateSample s) () = n := by
  classical
  rw [sampleCountZ_eq_card_filter]
  simp

/-- **Remark 1 (`Resampling_CMI_revised.tex:282–291`, finite-sample cell-count law)**: under
unconditional permutation of `X` holding `Y` fixed
(`cpResampleMeasure (liftBivariateSample sample)`), the joint cell counts follow
`tableHypergeomMeasure (rowCount sample) (colCount sample)`. -/
theorem map_tableCount_cpResampleMeasure_lift {n : ℕ} {𝒳 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (sample : Fin n → 𝒳 × 𝒴) :
    (cpResampleMeasure (liftBivariateSample sample)).map
        (fun s (xy : 𝒳 × 𝒴) ↦ sampleCountXYZ s xy.1 xy.2 ()) =
      tableHypergeomMeasure (rowCount sample) (colCount sample) := by
  let _ : IsProbabilityMeasure
      (tableHypergeomMeasure (rowCount sample) (colCount sample)) :=
    isProbabilityMeasure_tableHypergeomMeasure _ _ (by rw [sum_rowCount, sum_colCount])
  have hpi := congrArg (Measure.map fun f : Unit → 𝒳 × 𝒴 → ℕ ↦ f ())
    (map_stratumCounts_cpResampleMeasure (liftBivariateSample sample))
  have hmeas : Measurable fun (s : Fin n → 𝒳 × 𝒴 × Unit) (z : Unit) (xy : 𝒳 × 𝒴) ↦
      sampleCountXYZ s xy.1 xy.2 z :=
    measurable_of_countable _
  have heval_meas : Measurable fun f : Unit → 𝒳 × 𝒴 → ℕ ↦ f () := measurable_pi_apply ()
  rw [Measure.map_map heval_meas hmeas] at hpi
  have ha : (fun x ↦ sampleCountXZ (liftBivariateSample sample) x ()) = rowCount sample :=
    funext (sampleCountXZ_liftBivariateSample sample)
  have hb : (fun y ↦ sampleCountYZ (liftBivariateSample sample) y ()) = colCount sample :=
    funext (sampleCountYZ_liftBivariateSample sample)
  have hrhs : (Measure.pi fun _ : Unit ↦
      tableHypergeomMeasure (fun x ↦ sampleCountXZ (liftBivariateSample sample) x ())
        (fun y ↦ sampleCountYZ (liftBivariateSample sample) y ())).map
      (fun f : Unit → 𝒳 × 𝒴 → ℕ ↦ f ()) =
      tableHypergeomMeasure (rowCount sample) (colCount sample) := by
    simp_rw [ha, hb]
    exact (measurePreserving_eval (fun _ : Unit ↦
      tableHypergeomMeasure (rowCount sample) (colCount sample)) ()).map_eq
  simpa [Function.comp_def] using hpi.trans hrhs

/-- **Remark 1 (`Resampling_CMI_revised.tex:288–290`, covariance specialization)**: restricting
`cpCovMatrix` of `liftBivariatePMF p` to the single stratum `Unit` reproduces
`tableHypergeomCov (rowMarginal p) (colMarginal p)` on `𝒳 × 𝒴`. -/
theorem cpCovMatrix_liftBivariatePMF {𝒳 𝒴 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (p : PMF (𝒳 × 𝒴)) (x x' : 𝒳) (y y' : 𝒴) :
    cpCovMatrix (liftBivariatePMF p) (x, y, ()) (x', y', ()) =
      tableHypergeomCov (rowMarginal p) (colMarginal p) (x, y) (x', y') := by
  rw [cpCovMatrix_eq_block, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    marginalZ_liftBivariatePMF, one_mul]
  congr 1
  · funext u; exact condProbXGivenZ_liftBivariatePMF p u
  · funext v; exact condProbYGivenZ_liftBivariatePMF p v

/-- **Theorem 3 (`\label{table_convergence}`, `\eqref{tabhyp_covmatrix}`, almost-sure conditional
hypergeometric weak convergence)**: for i.i.d. observations `(seq n)` from a strictly positive
bivariate PMF `p`, for `P`-almost every `ω`, the centered and $\sqrt{n}$-scaled contingency table
under `tableHypergeomMeasure (rowCount (seq|_n ω)) (colCount (seq|_n ω))` converges in
distribution to `multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p))`. -/
theorem ae_tendstoInDistribution_tableHypergeom_of_iid {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy)
    {seq : ℕ → Ω → 𝒳 × 𝒴} (hmeas : ∀ i, Measurable (seq i))
    (hindep : iIndepFun seq P) (hlaw : ∀ i, P.map (seq i) = p.toMeasure) :
    ∀ᵐ ω ∂P,
      let _ : ∀ n, IsProbabilityMeasure
          (tableHypergeomMeasure (rowCount (fun i : Fin n ↦ seq i ω))
            (colCount (fun i : Fin n ↦ seq i ω))) :=
        fun n ↦ isProbabilityMeasure_tableHypergeomMeasure _ _
          (by rw [sum_rowCount, sum_colCount])
      TendstoInDistribution
        (fun n ↦ tableHypergeomResidual (rowCount (fun i : Fin n ↦ seq i ω))
          (colCount (fun i : Fin n ↦ seq i ω)))
        atTop
        (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
        (fun n ↦ tableHypergeomMeasure (rowCount (fun i : Fin n ↦ seq i ω))
          (colCount (fun i : Fin n ↦ seq i ω)))
        (multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p))) := by
  let liftSeq : ℕ → Ω → 𝒳 × 𝒴 × Unit := fun n ω ↦ ((seq n ω).1, (seq n ω).2, ())
  have hlift_meas : ∀ n, Measurable (liftSeq n) := fun n ↦
    measurable_of_countable (fun xy : 𝒳 × 𝒴 ↦ (xy.1, xy.2, ())) |>.comp (hmeas n)
  have hlift_indep : iIndepFun liftSeq P :=
    hindep.comp (fun _ xy ↦ (xy.1, xy.2, ())) fun _ ↦ measurable_of_countable _
  have hlift_law : ∀ n, P.map (liftSeq n) = (liftBivariatePMF p).toMeasure := fun n ↦ by
    change P.map ((fun xy : 𝒳 × 𝒴 ↦ (xy.1, xy.2, ())) ∘ seq n) = _
    rw [← Measure.map_map (measurable_of_countable _) (hmeas n), hlaw n,
      PMF.toMeasure_map _ p (measurable_of_countable _)]
    rfl
  filter_upwards [ae_isGoodSamplePath_of_iid hlift_meas hlift_indep hlift_law] with ω hω
  let a_n (n : ℕ) : 𝒳 → ℕ := rowCount (fun i : Fin n ↦ seq i ω)
  let b_n (n : ℕ) : 𝒴 → ℕ := colCount (fun i : Fin n ↦ seq i ω)
  have hab (n : ℕ) : ∑ x : 𝒳, a_n n x = ∑ y : 𝒴, b_n n y :=
    (sum_rowCount _).trans (sum_colCount _).symm
  have hm_top : Tendsto (fun n ↦ ((∑ x : 𝒳, a_n n x : ℕ) : ℝ)) atTop atTop := by
    simp_rw [a_n, sum_rowCount]; exact tendsto_natCast_atTop_atTop
  have hlift_s (n : ℕ) : (fun i : Fin n ↦ liftSeq i ω) =
      liftBivariateSample (fun i : Fin n ↦ seq i ω) := rfl
  have hα_lim (x : 𝒳) :
      Tendsto (fun n ↦ (a_n n x : ℝ) / ((∑ x' : 𝒳, a_n n x' : ℕ) : ℝ)) atTop
        (𝓝 (rowMarginal p x)) := by
    have h1 := hω.tendsto_sampleCountXZ_div x ()
    rw [marginalXZ_liftBivariatePMF] at h1
    refine h1.congr fun n ↦ ?_
    simp_rw [a_n, sum_rowCount, hlift_s, sampleCountXZ_liftBivariateSample]
  have hβ_lim (y : 𝒴) :
      Tendsto (fun n ↦ (b_n n y : ℝ) / ((∑ x' : 𝒳, a_n n x' : ℕ) : ℝ)) atTop
        (𝓝 (colMarginal p y)) := by
    have h1 := hω.tendsto_sampleCountYZ_div y ()
    rw [marginalYZ_liftBivariatePMF] at h1
    refine h1.congr fun n ↦ ?_
    simp_rw [a_n, b_n, sum_rowCount, hlift_s, sampleCountYZ_liftBivariateSample]
  exact tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond hab hm_top
    (rowMarginal_mem_posSimplex hp) (colMarginal_mem_posSimplex hp) hα_lim hβ_lim

/-- **Theorem 3 (`\label{table_convergence}`, `\eqref{tabhyp_covmatrix}`, regular conditional law
formulation)**: for i.i.d. observations `(seq n)` from a strictly positive independent bivariate
product PMF `p`, for `P`-almost every `ω`, the centered contingency table under the actual
conditional law `P[| rowCount = rowCount (seq|_n ω), colCount = colCount (seq|_n ω)].map
tableCount` converges in distribution to
`multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p))`. -/
theorem ae_tendstoInDistribution_cond_tableCount_of_iid {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy)
    (hind : ∀ x y, (p (x, y)).toReal = rowMarginal p x * colMarginal p y)
    {seq : ℕ → Ω → 𝒳 × 𝒴} (hmeas : ∀ i, Measurable (seq i))
    (hindep : iIndepFun seq P) (hlaw : ∀ i, P.map (seq i) = p.toMeasure) :
    ∀ᵐ ω ∂P,
      let Q : ℕ → Measure (𝒳 × 𝒴 → ℕ) := fun n ↦
        (P[| {ω' | rowCount (fun i : Fin n ↦ seq i ω') =
            rowCount (fun i : Fin n ↦ seq i ω) ∧
          colCount (fun i : Fin n ↦ seq i ω') =
            colCount (fun i : Fin n ↦ seq i ω)}]).map
          (fun ω' ↦ tableCount (fun i : Fin n ↦ seq i ω'))
      let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by
        have hcond := cond_map_tableCount_eq_of_iid hp hind hmeas hindep hlaw n
          (rowCount (fun i : Fin n ↦ seq i ω)) (colCount (fun i : Fin n ↦ seq i ω))
          (sum_rowCount _) (sum_colCount _)
        dsimp only [Q]
        rw [hcond]
        exact isProbabilityMeasure_tableHypergeomMeasure _ _ (by rw [sum_rowCount, sum_colCount])
      TendstoInDistribution
        (fun n ↦ tableHypergeomResidual (rowCount (fun i : Fin n ↦ seq i ω))
          (colCount (fun i : Fin n ↦ seq i ω)))
        atTop
        (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
        Q
        (multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p))) := by
  filter_upwards [ae_tendstoInDistribution_tableHypergeom_of_iid hp hmeas hindep hlaw] with ω hω
  let _ : ∀ n, IsProbabilityMeasure
      (tableHypergeomMeasure (rowCount (fun i : Fin n ↦ seq i ω))
        (colCount (fun i : Fin n ↦ seq i ω))) :=
    fun n ↦ isProbabilityMeasure_tableHypergeomMeasure _ _ (by rw [sum_rowCount, sum_colCount])
  intro Q instQ
  have hQ_eq (n : ℕ) :
      Q n = tableHypergeomMeasure (rowCount (fun i : Fin n ↦ seq i ω))
        (colCount (fun i : Fin n ↦ seq i ω)) :=
    cond_map_tableCount_eq_of_iid hp hind hmeas hindep hlaw n
      (rowCount (fun i : Fin n ↦ seq i ω)) (colCount (fun i : Fin n ↦ seq i ω))
      (sum_rowCount _) (sum_colCount _)
  exact
    { forall_aemeasurable := fun n ↦ (measurable_of_countable _).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := hω.tendsto.congr fun n ↦
        Subtype.ext (congrArg (Measure.map _) (hQ_eq n).symm) }

/-- **Remark 1 (`Resampling_CMI_revised.tex:282–291`, almost-sure conditional weak convergence)**:
for i.i.d. observations `(seq n)` from a strictly positive bivariate PMF `p`, conditionally on
`(seq i ω)_{i ∈ ℕ}`, the unconditional permutation empirical proportions
`√n • (p̂*(x, y) - p̂(x) p̂(y))` under `cpResampleMeasure (liftBivariateSample (seq|_n ω))`
converge almost surely in distribution to
`multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p))`. -/
theorem ae_tendstoInDistribution_uncondPerm_of_iid {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {p : PMF (𝒳 × 𝒴)} (hp : ∀ xy, 0 < p xy)
    {seq : ℕ → Ω → 𝒳 × 𝒴} (hmeas : ∀ i, Measurable (seq i))
    (hindep : iIndepFun seq P) (hlaw : ∀ i, P.map (seq i) = p.toMeasure) :
    ∀ᵐ ω ∂P,
      TendstoInDistribution
        (fun (n : ℕ) (s : Fin n → 𝒳 × 𝒴 × Unit) ↦
          Real.sqrt (n : ℝ) • WithLp.toLp 2 fun xy : 𝒳 × 𝒴 ↦
            empiricalProb s (xy.1, xy.2, ()) -
              ((rowCount (fun i : Fin n ↦ seq i ω) xy.1 : ℝ) / (n : ℝ)) *
                ((colCount (fun i : Fin n ↦ seq i ω) xy.2 : ℝ) / (n : ℝ)))
        atTop
        (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
        (fun n ↦ cpResampleMeasure (liftBivariateSample (fun i : Fin n ↦ seq i ω)))
        (multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p))) := by
  let liftSeq : ℕ → Ω → 𝒳 × 𝒴 × Unit := fun n ω ↦ ((seq n ω).1, (seq n ω).2, ())
  have hlift_meas : ∀ n, Measurable (liftSeq n) := fun n ↦
    measurable_of_countable (fun xy : 𝒳 × 𝒴 ↦ (xy.1, xy.2, ())) |>.comp (hmeas n)
  have hlift_indep : iIndepFun liftSeq P :=
    hindep.comp (fun _ xy ↦ (xy.1, xy.2, ())) fun _ ↦ measurable_of_countable _
  have hlift_law : ∀ n, P.map (liftSeq n) = (liftBivariatePMF p).toMeasure := fun n ↦ by
    change P.map ((fun xy : 𝒳 × 𝒴 ↦ (xy.1, xy.2, ())) ∘ seq n) = _
    rw [← Measure.map_map (measurable_of_countable _) (hmeas n), hlaw n,
      PMF.toMeasure_map _ p (measurable_of_countable _)]
    rfl
  let proj : EuclideanSpace ℝ (𝒳 × 𝒴 × Unit) → EuclideanSpace ℝ (𝒳 × 𝒴) :=
    fun v ↦ WithLp.toLp 2 fun xy ↦ v (xy.1, xy.2, ())
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun xy ↦
      PiLp.continuous_apply 2 (fun _ : 𝒳 × 𝒴 × Unit ↦ ℝ) (xy.1, xy.2, ()))
  have hlim_map :
      (multivariateGaussian 0 (cpCovMatrix (liftBivariatePMF p))).map proj =
        multivariateGaussian 0 (tableHypergeomCov (rowMarginal p) (colMarginal p)) := by
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0
      (posSemidef_cpCovMatrix (liftBivariatePMF p))
      (fun xy : 𝒳 × 𝒴 ↦ (xy.1, xy.2, ()))]
    congr 1; ext ⟨x, y⟩ ⟨x', y'⟩; exact cpCovMatrix_liftBivariatePMF p x x' y y'
  filter_upwards
    [ae_tendstoInDistribution_cpResample_of_iid (liftBivariatePMF_pos hp) hlift_meas hlift_indep
      hlift_law] with ω hω
  have hcomp := hω.continuous_comp hproj_cont
  have hlift_s (n : ℕ) : (fun i : Fin n ↦ liftSeq i ω) =
      liftBivariateSample (fun i : Fin n ↦ seq i ω) := rfl
  have hres_eq (n : ℕ) (s : Fin n → 𝒳 × 𝒴 × Unit) :
      proj (Real.sqrt (n : ℝ) •
          (empiricalProb s - empiricalCIProb (fun i : Fin n ↦ liftSeq i ω))) =
        Real.sqrt (n : ℝ) • WithLp.toLp 2 fun xy : 𝒳 × 𝒴 ↦
          empiricalProb s (xy.1, xy.2, ()) -
            ((rowCount (fun i : Fin n ↦ seq i ω) xy.1 : ℝ) / (n : ℝ)) *
              ((colCount (fun i : Fin n ↦ seq i ω) xy.2 : ℝ) / (n : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext ⟨x, y⟩; simp [proj]
    · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      ext ⟨x, y⟩
      simp only [proj, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, empiricalCIProb_apply,
        empiricalCondXGivenZ_def, empiricalCondYGivenZ_def, empiricalMarginalZ_def,
        hlift_s, sampleCountXZ_liftBivariateSample, sampleCountYZ_liftBivariateSample,
        sampleCountZ_liftBivariateSample]
      rw [div_self hn_ne, mul_one]
  exact
    { forall_aemeasurable := fun n ↦ (measurable_of_countable _).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hcomp.tendsto.congr fun n ↦ Subtype.ext ?_).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
        · simp_rw [Function.comp_def, hres_eq n, hlift_s]
        · dsimp only
          rw [show proj ∘ (fun x ↦ x) = proj from rfl, Measure.map_id', hlim_map] }

end Remark1AndTheorem3Asymptotics

end Papers.arxiv_2210_01516

end
