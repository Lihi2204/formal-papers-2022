module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nafy Ngom, Aladji Babacar Niang, Soumaila
   Dembele, Gane Samb Lo, "Elements of Randoms Analysis about the Gamma Generalized Hyperbolic
   Distribution Levy Stochastic Process", arXiv:2212.06268 (v1), https://arxiv.org/abs/2212.06268.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Order.Cadlag
public import Papers.arxiv_2212_06268.Distributions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Empirical Step-Process Construction and Finite-Dimensional Weak Convergence

This module formalizes Section 4 of Nafy Ngom, Aladji Babacar Niang, Soumaila Dembelé, and
Gane Samb Lo, *Elements of Random Analysis about the Gamma Generalized Hyperbolic Distribution Lévy
Stochastic Process* (`arXiv:2212.06268v1`), under standard Lean axioms.

Starting from a row-independent triangular array $(X_{j, n})_{1 \le j \le n}$ of random variables on
$[0, T]$ ($T > 0$) with common law $\mathrm{gamma\text{-}gh}(a T / n, b, 0, \mu T / n, \sigma)$, we
construct the empirical step process $Y^*_n(t)$ and its centered counterpart $Y_n(t)$, establish
càdlàg sample paths on $\mathbb{R}_{\ge 0}$, mutual independence of increments, exact finite-$n$
characteristic functions and pointwise convergence as $n \to \infty$, univariate and
finite-dimensional weak convergence to the gamma generalized hyperbolic Lévy marginals, canonical
infinite-product realizations (including the simulation parameter benchmark), and the companion
empirical Brownian motion construction and finite-dimensional convergence.

## Main declarations

* **Empirical gamma-GH rows and row-sum laws**: `IsEmpiricalGammaGHRow`,
  `IsEmpiricalGammaGHRow.a_pos`, `IsEmpiricalGammaGHRow.b_pos`, `IsEmpiricalGammaGHRow.sigma_pos`,
  `IsEmpiricalGammaGHRow.hasLaw_sum_subset`, `IsEmpiricalGammaGHRow.hasLaw_sum`,
  `IsEmpiricalGammaGHRow.sub_drift`.
* **Empirical step process and centered approximation**: `empiricalGammaGHProcess`,
  `empiricalGammaGHProcess_eq_sum_Icc`, `empiricalGammaGHProcess_of_nonpos`,
  `empiricalGammaGHProcess_self`, `isCadlag_empiricalGammaGHProcess`,
  `empiricalCenteredGammaGHProcess`, `empiricalCenteredGammaGHProcess_eq_sub_drift`,
  `isCadlag_empiricalCenteredGammaGHProcess`.
* **Increment decomposition, mutual independence, and characteristic-function limits**:
  `empiricalGammaGHProcess_sub_eq_sum_Icc`, `IsEmpiricalGammaGHRow.iIndepFun_increments`,
  `IsEmpiricalGammaGHRow.iIndepFun_increments_of_strictMono`,
  `IsEmpiricalGammaGHRow.charFun_increment`, `tendsto_charFun_empiricalIncrement`.
* **Univariate and finite-dimensional weak convergence**: `cumSumVec`, `continuous_cumSumVec`,
  `cumSumVec_sub_eq`, `empiricalIncrementProbMeasure`, `tendsto_empiricalIncrementProbMeasure`,
  `empiricalJointIncrementProbMeasure`, `tendsto_empiricalJointIncrementProbMeasure`,
  `empiricalFDDProbMeasure`, `tendsto_empiricalFDDProbMeasure`.
* **Canonical product-space realizations, graphical parameter family, and empirical Brownian
  motion**: `canonicalEmpiricalSpace`, `canonicalEmpiricalLaw`, `canonicalEmpiricalRow`,
  `isEmpiricalGammaGHRow_canonical`, `isEmpiricalGammaGHRow_simulation_params`,
  `IsEmpiricalBrownianRow`, `empiricalBrownianProcess`, `IsEmpiricalBrownianRow.hasLaw_increment`,
  `IsEmpiricalBrownianRow.iIndepFun_increments`, `canonicalBrownianLaw`,
  `isEmpiricalBrownianRow_canonical`, `empiricalBrownianJointIncrementProbMeasure`,
  `tendsto_empiricalBrownianJointIncrementProbMeasure`, `empiricalBrownianFDDProbMeasure`,
  `tendsto_empiricalBrownianFDDProbMeasure`.

## Source correspondence

* `2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`:
  Section 4 (lines 818–870 and 917–951):
  - Empirical row and full-row sum law (lines 820–825): `IsEmpiricalGammaGHRow`,
    `IsEmpiricalGammaGHRow.hasLaw_sum`.
  - Empirical step process (`\label{levyEmp}`, lines 827–832) and centered process (line 861):
    `empiricalGammaGHProcess`, `isCadlag_empiricalGammaGHProcess`,
    `empiricalCenteredGammaGHProcess`, `empiricalCenteredGammaGHProcess_eq_sub_drift`.
  - Increment independence and characteristic-function limit (lines 834–846):
    `empiricalGammaGHProcess_sub_eq_sum_Icc`, `IsEmpiricalGammaGHRow.iIndepFun_increments`,
    `IsEmpiricalGammaGHRow.charFun_increment`, `tendsto_charFun_empiricalIncrement`.
  - Univariate and finite-dimensional weak convergence (lines 849–854):
    `tendsto_empiricalIncrementProbMeasure`, `tendsto_empiricalJointIncrementProbMeasure`,
    `tendsto_empiricalFDDProbMeasure`.
  - Canonical array, graphical parameter family, and empirical Brownian motion
    (`\label{figbrownian}`, lines 861–870,
    917–951): `isEmpiricalGammaGHRow_canonical`, `isEmpiricalGammaGHRow_simulation_params`,
    `IsEmpiricalBrownianRow`, `empiricalBrownianProcess`, `IsEmpiricalBrownianRow.hasLaw_increment`,
    `tendsto_empiricalBrownianFDDProbMeasure`.

## Formalization Notes

None for Section 4 (aside from a minor typographical omission of $Y^*_n$ before $(t_{j - 1})$ in the
middle display of line 837, where the right-hand side $\sum_{[n t_{j - 1} / T] + 1}^{[n t_j / T]}
X_{j, n}$ makes $Y^*_n(t_j) - Y^*_n(t_{j - 1})$ unambiguous).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2212_06268

/-! ### 1. Empirical gamma-GH row condition, automatic positivity, and row-sum laws -/

/-- Row condition for an empirical gamma-GH array at level `n ≥ 1` on `[0, T]` (`T > 0`):
`P` is a probability measure under which `X 1, …, X n` are mutually independent with common law
`gammaGHMeasure (a * T / n) b (μ * T / n) σ`. -/
def IsEmpiricalGammaGHRow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b μ σ T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧ 0 < T ∧ iIndepFun (fun i : Fin n ↦ X (i.val + 1)) P ∧
    ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) (gammaGHMeasure (a * T / n) b (μ * T / n) σ) P

theorem isEmpiricalGammaGHRow_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b μ σ T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) :
    IsEmpiricalGammaGHRow P a b μ σ T n X ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧ 0 < T ∧ iIndepFun (fun i : Fin n ↦ X (i.val + 1)) P ∧
        ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) (gammaGHMeasure (a * T / n) b (μ * T / n) σ) P :=
  Iff.rfl

@[simp, grind =]
theorem isEmpiricalGammaGHRow_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b μ σ T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) :
    IsEmpiricalGammaGHRow P a b μ σ T n X ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧ 0 < T ∧ iIndepFun (fun i : Fin n ↦ X (i.val + 1)) P ∧
        ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) (gammaGHMeasure (a * T / n) b (μ * T / n) σ) P :=
  Iff.rfl

namespace IsEmpiricalGammaGHRow

section Accessors

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}

/-- The ambient measure `P` of an empirical gamma-GH row is a probability measure. -/
theorem isProbabilityMeasure (h : IsEmpiricalGammaGHRow P a b μ σ T n X) :
    IsProbabilityMeasure P := h.1

/-- An empirical gamma-GH row has positive row length `1 ≤ n`. -/
theorem one_le (h : IsEmpiricalGammaGHRow P a b μ σ T n X) : 1 ≤ n := h.2.1

/-- An empirical gamma-GH row has positive time horizon `0 < T`. -/
theorem T_pos (h : IsEmpiricalGammaGHRow P a b μ σ T n X) : 0 < T := h.2.2.1

/-- Mutual independence of `(X 1, …, X n)` indexed by `Fin n`. -/
theorem iIndepFun (h : IsEmpiricalGammaGHRow P a b μ σ T n X) :
    ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (i.val + 1)) P := h.2.2.2.1

/-- Marginal gamma-GH law of `X j` for `j ∈ Finset.Icc 1 n`. -/
theorem hasLaw (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    HasLaw (X j) (gammaGHMeasure (a * T / n) b (μ * T / n) σ) P := h.2.2.2.2 j hj

private theorem step_params_pos (h : IsEmpiricalGammaGHRow P a b μ σ T n X) :
    0 < a * T / n ∧ 0 < b ∧ 0 < σ := by
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, h.one_le⟩
  exact (isProbabilityMeasure_gammaGHMeasure_iff _ _ _ _).mp
    ((h.hasLaw h1).isProbabilityMeasure_iff.mp h.isProbabilityMeasure)

/-- Automatic positivity `0 < a` extracted from the non-degenerate probability row condition. -/
theorem a_pos (h : IsEmpiricalGammaGHRow P a b μ σ T n X) : 0 < a := by
  have haT : 0 < a * T :=
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr h.one_le)).mp h.step_params_pos.1
  exact (mul_pos_iff_of_pos_right h.T_pos).mp haT

/-- Automatic positivity `0 < b` extracted from the non-degenerate probability row condition. -/
theorem b_pos (h : IsEmpiricalGammaGHRow P a b μ σ T n X) : 0 < b := h.step_params_pos.2.1

/-- Automatic positivity `0 < σ` extracted from the non-degenerate probability row condition. -/
theorem sigma_pos (h : IsEmpiricalGammaGHRow P a b μ σ T n X) : 0 < σ := h.step_params_pos.2.2

/-- Almost-everywhere measurability of `X j` for every `j ∈ Finset.Icc 1 n`. -/
theorem aemeasurable (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) : AEMeasurable (X j) P := (h.hasLaw hj).aemeasurable

end Accessors

end IsEmpiricalGammaGHRow

private theorem convolutionPower_gammaGHMeasure_of_one_le {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    ∀ k : ℕ, 1 ≤ k →
      (gammaGHMeasure a b μ σ).convolutionPower k = gammaGHMeasure (k * a) b (k * μ) σ
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    let := isProbabilityMeasure_gammaGHMeasure μ ha hb hσ
    rw [Nat.cast_one, one_mul, one_mul, Measure.convolutionPower_one]
  | k + 2, _ => by
    have ih := convolutionPower_gammaGHMeasure_of_one_le μ ha hb hσ (k + 1) (by omega)
    have hka : 0 < ((k + 1 : ℕ) : ℝ) * a := mul_pos (Nat.cast_pos.mpr (by omega)) ha
    rw [Measure.convolutionPower_succ, ih, gammaGHMeasure_conv_gammaGHMeasure _ _ hka ha hb hσ]
    congr 1 <;> (push_cast; ring)

private def finPreimageBlock (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val + 1 ∈ S

private theorem card_finPreimageBlock {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    (finPreimageBlock n S).card = S.card := by
  refine Finset.card_bij (fun (i : Fin n) _ ↦ i.val + 1)
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) fun j hj ↦ ?_
  have hjIcc := Finset.mem_Icc.mp (hS hj)
  have hi_eq : (⟨j - 1, by omega⟩ : Fin n).val + 1 = j := by dsimp only; omega
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ hj⟩, hi_eq⟩

private theorem sum_finPreimageBlock {M : Type*} [AddCommMonoid M] {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (f : ℕ → M) :
    ∑ i ∈ finPreimageBlock n S, f (i.val + 1) = ∑ j ∈ S, f j := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val + 1)
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  have hjIcc := Finset.mem_Icc.mp (hS hj)
  have hi_eq : (⟨j - 1, by omega⟩ : Fin n).val + 1 = j := by dsimp only; omega
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ hj⟩, hi_eq⟩

private theorem hasLaw_sum_subset_convolutionPower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : Fin n ↦ X (i.val + 1)) P)
    (hlaw : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) ν P)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    HasLaw (fun ω ↦ ∑ j ∈ S, X j ω) (ν.convolutionPower S.card) P := by
  have hfin : ∀ i : Fin n, HasLaw (X (i.val + 1)) ν P := fun i ↦
    hlaw (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hconv := hindep.hasLaw_finset_sum_convolutionPower hfin (finPreimageBlock n S)
  rw [card_finPreimageBlock hS] at hconv
  refine hconv.congr (ae_of_all _ fun ω ↦ ?_)
  rw [Finset.sum_apply, sum_finPreimageBlock hS (fun j ↦ X j ω)]

/-- Partial-sum law over any nonempty index subset `S ⊆ Finset.Icc 1 n` of an empirical gamma-GH
row. -/
theorem IsEmpiricalGammaGHRow.hasLaw_sum_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hcard : 1 ≤ S.card) :
    HasLaw (fun ω ↦ ∑ j ∈ S, X j ω)
      (gammaGHMeasure (S.card * (a * T / n)) b (S.card * (μ * T / n)) σ) P := by
  have hconv := hasLaw_sum_subset_convolutionPower h.iIndepFun (fun _ hj ↦ h.hasLaw hj) hS
  have ha_step : 0 < a * T / n := div_pos (mul_pos h.a_pos h.T_pos) (Nat.cast_pos.mpr h.one_le)
  rwa [convolutionPower_gammaGHMeasure_of_one_le (μ * T / n) ha_step h.b_pos h.sigma_pos
    S.card hcard] at hconv

/-- **Full-row sum law**: under `IsEmpiricalGammaGHRow P a b μ σ T n X`, the row sum
`∑ j ∈ Finset.Icc 1 n, X j ω` has law `gammaGHMeasure (a * T) b (μ * T) σ`. -/
theorem IsEmpiricalGammaGHRow.hasLaw_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.Icc 1 n, X j ω) (gammaGHMeasure (a * T) b (μ * T) σ) P := by
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hsub := h.hasLaw_sum_subset Subset.rfl (by rw [hcard]; exact h.one_le)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.one_le).ne'
  rwa [hcard, mul_div_cancel₀ _ hn0, mul_div_cancel₀ _ hn0] at hsub

/-- Subtracting the step drift `μ * T / n` from each variable of an empirical gamma-GH row yields
an empirical gamma-GH row with zero drift parameter. -/
theorem IsEmpiricalGammaGHRow.sub_drift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) :
    IsEmpiricalGammaGHRow P a b 0 σ T n (fun j ω ↦ X j ω - μ * T / n) := by
  refine ⟨h.isProbabilityMeasure, h.one_le, h.T_pos,
    h.iIndepFun.comp (fun _ x ↦ x - μ * T / n) (fun _ ↦ by fun_prop), fun j hj ↦ ?_⟩
  have hmap := (hasLaw_map (X := fun x : ℝ ↦ x - μ * T / n) (by fun_prop)).comp (h.hasLaw hj)
  rw [gammaGHMeasure_map_sub_const, sub_self] at hmap
  rw [zero_mul, zero_div]
  exact hmap

/-! ### 2. Empirical step process `Y^*_n(t)` and centered approximation `Y_n(t)` -/

/-- Empirical gamma-GH step process
`Y^*_n(t) = (∑_{1 ≤ j ≤ ⌊n t / T⌋₊} X_j) · 1_{⌊n t / T⌋₊ ≥ 1}`. -/
def empiricalGammaGHProcess {Ω : Type*} (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if 1 ≤ ⌊(n : ℝ) * t / T⌋₊ then ∑ j ∈ Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊, X j ω else 0

theorem empiricalGammaGHProcess_def {Ω : Type*} (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    empiricalGammaGHProcess T n X t ω =
      if 1 ≤ ⌊(n : ℝ) * t / T⌋₊ then ∑ j ∈ Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊, X j ω else 0 := by
  rfl

@[simp, grind =]
theorem empiricalGammaGHProcess_eq_sum_Icc {Ω : Type*} (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    empiricalGammaGHProcess T n X t ω = ∑ j ∈ Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊, X j ω := by
  rw [empiricalGammaGHProcess_def]
  split_ifs with h
  · rfl
  · have h0 : ⌊(n : ℝ) * t / T⌋₊ = 0 := by omega
    simp [h0]

/-- At `t = 0`, `empiricalGammaGHProcess` vanishes identically for every `T` and `n`. -/
theorem empiricalGammaGHProcess_zero {Ω : Type*} (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalGammaGHProcess T n X 0 ω = 0 := by simp

/-- For `0 ≤ T` and `t ≤ 0`, `empiricalGammaGHProcess T n X t ω = 0`. -/
theorem empiricalGammaGHProcess_of_nonpos {Ω : Type*} {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (X : ℕ → Ω → ℝ) {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    empiricalGammaGHProcess T n X t ω = 0 := by
  have hle : (n : ℝ) * t / T ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht) hT
  simp [Nat.floor_of_nonpos hle]

/-- At the right endpoint `t = T` (`0 < T`), `empiricalGammaGHProcess` equals the full-row sum. -/
theorem empiricalGammaGHProcess_self {Ω : Type*} {T : ℝ} (hT : 0 < T) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalGammaGHProcess T n X T ω = ∑ j ∈ Finset.Icc 1 n, X j ω := by
  rw [empiricalGammaGHProcess_eq_sum_Icc, mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]

private theorem natFloor_mul_div_le {T t : ℝ} (hT : 0 < T) (n : ℕ) (htT : t ≤ T) :
    ⌊(n : ℝ) * t / T⌋₊ ≤ n := by
  have hle : (n : ℝ) * t / T ≤ n :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htT (Nat.cast_nonneg n)) hT.le).trans_eq
      (mul_div_cancel_right₀ _ hT.ne')
  exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast n)

/-- Fixed-time measurability of `empiricalGammaGHProcess` when the summands are measurable. -/
theorem measurable_empiricalGammaGHProcess {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (n : ℕ)
    {X : ℕ → Ω → ℝ} {t : ℝ} (hX : ∀ j ∈ Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊, Measurable (X j)) :
    Measurable (empiricalGammaGHProcess T n X t) := by
  rw [funext (empiricalGammaGHProcess_eq_sum_Icc T n X t)]
  exact Finset.measurable_sum _ hX

/-- Joint measurability of `(t, ω) ↦ empiricalGammaGHProcess T n X t ω` when every `X j` is
measurable. -/
theorem measurable_uncurry_empiricalGammaGHProcess {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (n : ℕ) {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) :
    Measurable (Function.uncurry (empiricalGammaGHProcess T n X)) := by
  have hstep : Measurable fun mω : ℕ × Ω ↦ ∑ j ∈ Finset.Icc 1 mω.1, X j mω.2 :=
    measurable_from_prod_countable_right fun m ↦
      Finset.measurable_sum (Finset.Icc 1 m) fun j _ ↦ hX j
  have hidx : Measurable fun p : ℝ × Ω ↦ (⌊(n : ℝ) * p.1 / T⌋₊, p.2) :=
    (Nat.measurable_floor.comp (by fun_prop)).prodMk measurable_snd
  have heq : Function.uncurry (empiricalGammaGHProcess T n X) =
      (fun mω : ℕ × Ω ↦ ∑ j ∈ Finset.Icc 1 mω.1, X j mω.2) ∘
        fun p : ℝ × Ω ↦ (⌊(n : ℝ) * p.1 / T⌋₊, p.2) := by
    ext ⟨t, ω⟩; exact empiricalGammaGHProcess_eq_sum_Icc T n X t ω
  rw [heq]
  exact hstep.comp hidx

/-- Under `IsEmpiricalGammaGHRow P a b μ σ T n X`, `empiricalGammaGHProcess T n X t` is
`P`-almost-everywhere measurable for every `t ≤ T`. -/
theorem IsEmpiricalGammaGHRow.aemeasurable_empiricalGammaGHProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {t : ℝ} (htT : t ≤ T) :
    AEMeasurable (empiricalGammaGHProcess T n X t) P := by
  have hm_le := natFloor_mul_div_le h.T_pos n htT
  have hsum := Finset.aemeasurable_sum (Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊) fun j hj ↦
    h.aemeasurable (Finset.Icc_subset_Icc_right hm_le hj)
  refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
  rw [Finset.sum_apply, empiricalGammaGHProcess_eq_sum_Icc]

private theorem isCadlag_natFloor_mul {c : ℝ} (hc : 0 ≤ c) :
    IsCadlag (fun t : ℝ≥0 ↦ ⌊c * (t : ℝ)⌋₊) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · convert IsCadlag.const (X := ℝ≥0) (c := (0 : ℕ)) with t; simp
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · set m : ℕ := ⌊c * (t₀ : ℝ)⌋₊
    have hlt_real : (t₀ : ℝ) < ((m : ℝ) + 1) / c :=
      (lt_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _)
    set t₁ : ℝ≥0 := Real.toNNReal (((m : ℝ) + 1) / c)
    have ht₁_coe : (t₁ : ℝ) = ((m : ℝ) + 1) / c := Real.coe_toNNReal _ (by positivity)
    have ht₀_lt : t₀ < t₁ := by exact_mod_cast hlt_real.trans_eq ht₁_coe.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
    have hge : m ≤ ⌊c * (t : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.1.le) hc_pos.le)
    have hlt_top : c * (t : ℝ) < (m : ℝ) + 1 := by
      have hct : (t : ℝ) < ((m : ℝ) + 1) / c := (NNReal.coe_lt_coe.mpr ht.2).trans_eq ht₁_coe
      linarith [(lt_div_iff₀ hc_pos).mp hct]
    have hle : ⌊c * (t : ℝ)⌋₊ < m + 1 :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt_top)
    omega
  · rcases eq_or_ne t₀ 0 with rfl | ht₀_ne
    · refine ⟨0, ?_⟩
      have hempty : Iio (0 : ℝ≥0) = ∅ := by ext x; simp
      rw [nhdsWithin, hempty, principal_empty, inf_bot_eq]
      exact tendsto_bot
    · have ht₀_real : 0 < (t₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht₀_ne)
      have hleft : ∀ k : ℕ, (k : ℝ) < c * (t₀ : ℝ) → c * (t₀ : ℝ) ≤ (k : ℝ) + 1 →
          ∃ l, Tendsto (fun t : ℝ≥0 ↦ ⌊c * (t : ℝ)⌋₊) (𝓝[<] t₀) (𝓝 l) := by
        intro k hk_lt hk_hi
        set s₀ : ℝ≥0 := Real.toNNReal ((k : ℝ) / c)
        have hs₀_coe : (s₀ : ℝ) = (k : ℝ) / c := Real.coe_toNNReal _ (by positivity)
        have hs₀_lt : s₀ < t₀ := by
          have hdiv : (k : ℝ) / c < (t₀ : ℝ) := (div_lt_iff₀ hc_pos).mpr (by linarith)
          exact_mod_cast hs₀_coe.trans_lt hdiv
        refine ⟨k, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with t ht
        have hlow : (k : ℝ) ≤ c * (t : ℝ) := by
          have h1 : (k : ℝ) / c < (t : ℝ) := hs₀_coe ▸ NNReal.coe_lt_coe.mpr ht.1
          linarith [(div_lt_iff₀ hc_pos).mp h1]
        have hhigh : c * (t : ℝ) < (k : ℝ) + 1 :=
          (mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr ht.2) hc_pos).trans_le hk_hi
        exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlow, hhigh⟩ |>.symm
      set m : ℕ := ⌊c * (t₀ : ℝ)⌋₊
      rcases (Nat.floor_le (by positivity) : (m : ℝ) ≤ c * (t₀ : ℝ)).lt_or_eq with hm_lt | hm_eq
      · exact hleft m hm_lt (Nat.lt_floor_add_one _).le
      · have hm_pos : 0 < m :=
          Nat.cast_pos.mp (hm_eq.trans_gt (mul_pos hc_pos ht₀_real))
        have hl_succ : ((m - 1 : ℕ) : ℝ) + 1 = c * (t₀ : ℝ) := by
          rw [Nat.cast_sub hm_pos]; push_cast; linarith
        exact hleft (m - 1) (by linarith) hl_succ.symm.le

/-- Every sample path `t ↦ empiricalGammaGHProcess T n X t ω` is càdlàg on `ℝ≥0` when `0 < T`. -/
theorem isCadlag_empiricalGammaGHProcess {Ω : Type*} {T : ℝ} (hT : 0 < T) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ empiricalGammaGHProcess T n X (t : ℝ) ω) := by
  have hc : 0 ≤ (n : ℝ) / T := div_nonneg (Nat.cast_nonneg n) hT.le
  have hcomp := (isCadlag_natFloor_mul hc).continuous_comp
    (g := fun m : ℕ ↦ ∑ j ∈ Finset.Icc 1 m, X j ω) continuous_of_discreteTopology
  convert hcomp using 1
  ext t
  rw [Function.comp_apply, empiricalGammaGHProcess_eq_sum_Icc, div_mul_eq_mul_div]

/-- Centered empirical gamma-GH step process
`Y_n(t) = Y^*_n(t) - μ * ⌊n * t / T⌋₊ * T / n`. -/
def empiricalCenteredGammaGHProcess {Ω : Type*} (T μ : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  empiricalGammaGHProcess T n X t ω - μ * (⌊(n : ℝ) * t / T⌋₊ : ℝ) * T / n

theorem empiricalCenteredGammaGHProcess_def {Ω : Type*} (T μ : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    empiricalCenteredGammaGHProcess T μ n X t ω =
      empiricalGammaGHProcess T n X t ω - μ * (⌊(n : ℝ) * t / T⌋₊ : ℝ) * T / n := by
  rfl

/-- `empiricalCenteredGammaGHProcess` agrees identically with `empiricalGammaGHProcess` applied to
the drift-centered row `X_j - μ * T / n` (for all `t : ℝ`, and in particular for `0 ≤ t`). -/
theorem empiricalCenteredGammaGHProcess_eq_sub_drift {Ω : Type*} (T μ : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    empiricalCenteredGammaGHProcess T μ n X t ω =
      empiricalGammaGHProcess T n (fun j ω' ↦ X j ω' - μ * T / n) t ω := by
  rw [empiricalCenteredGammaGHProcess_def, empiricalGammaGHProcess_eq_sum_Icc,
    empiricalGammaGHProcess_eq_sum_Icc, Finset.sum_sub_distrib, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Every sample path `t ↦ empiricalCenteredGammaGHProcess T μ n X t ω` is càdlàg on `ℝ≥0` when
`0 < T`. -/
theorem isCadlag_empiricalCenteredGammaGHProcess {Ω : Type*} {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ empiricalCenteredGammaGHProcess T μ n X (t : ℝ) ω) := by
  simp_rw [empiricalCenteredGammaGHProcess_eq_sub_drift]
  exact isCadlag_empiricalGammaGHProcess hT n _ ω

/-! ### 3. Increment decomposition, mutual independence, and characteristic-function limits -/

/-- **Increment block-sum identity**: for `0 < T` and `s ≤ t`,
`empiricalGammaGHProcess T n X t ω - empiricalGammaGHProcess T n X s ω` equals the block sum of
`X j ω` over `Finset.Icc (⌊n * s / T⌋₊ + 1) ⌊n * t / T⌋₊`. -/
theorem empiricalGammaGHProcess_sub_eq_sum_Icc {Ω : Type*} {T : ℝ} (hT : 0 < T) (n : ℕ)
    (X : ℕ → Ω → ℝ) {s t : ℝ} (hst : s ≤ t) (ω : Ω) :
    empiricalGammaGHProcess T n X t ω - empiricalGammaGHProcess T n X s ω =
      ∑ j ∈ Finset.Icc (⌊(n : ℝ) * s / T⌋₊ + 1) ⌊(n : ℝ) * t / T⌋₊, X j ω := by
  set a : ℕ := ⌊(n : ℝ) * s / T⌋₊
  set b : ℕ := ⌊(n : ℝ) * t / T⌋₊
  have hab : a ≤ b := Nat.floor_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) hT.le)
  have hunion : Finset.Icc 1 a ∪ Finset.Icc (a + 1) b = Finset.Icc 1 b := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
  rw [empiricalGammaGHProcess_eq_sum_Icc, empiricalGammaGHProcess_eq_sum_Icc, ← hunion,
    Finset.sum_union hdisj, add_sub_cancel_left]

private theorem iIndepFun_finsets_comp {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : (k : κ) → Ω → β k} (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (S : ι → Finset κ) (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun (j : ι) ω (k : S j) ↦ Z k.1 ω) P := by
  classical
  let W' (j : ι) (ω : Ω) (k : S j) : β k.1 := (hZ k.1).mk (Z k.1) ω
  have hWW' (j : ι) : (fun ω (k : S j) ↦ Z k.1 ω) =ᵐ[P] W' j :=
    (Filter.eventually_all.2 fun k : S j ↦ (hZ k.1).ae_eq_mk).mono fun _ hω ↦ funext hω
  have hindep' := hindep.congr fun k ↦ (hZ k).ae_eq_mk
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F sets hsets ↦ ?_).congr
    fun j ↦ (hWW' j).symm
  induction F using Finset.induction with
  | empty => simp
  | insert j₀ F' hj₀ ih =>
    have hdisj_union : Disjoint (S j₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj fun h ↦ hj₀ (h ▸ hj)
    have hind_two := hindep'.indepFun_finset (S j₀) (F'.biUnion S) hdisj_union
      fun k ↦ (hZ k).measurable_mk
    let Φ : ((k : F'.biUnion S) → β k.1) → ((j : F') → (k : S j.1) → β k.1) :=
      fun u j k ↦ u ⟨k.1, Finset.mem_biUnion.2 ⟨j.1, j.2, k.2⟩⟩
    have hΦ : Measurable Φ :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    let E : Set ((j : F') → (k : S j.1) → β k.1) := Set.univ.pi fun j : F' ↦ sets j.1
    have hmul := (hind_two.comp measurable_id hΦ).measure_inter_preimage_eq_mul (sets j₀) E
      (hsets j₀ (Finset.mem_insert_self j₀ F'))
      (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    rw [Function.id_comp, show (Φ ∘ _) ⁻¹' E = ⋂ j ∈ F', W' j ⁻¹' sets j by ext; simp [E, Φ, W']]
      at hmul
    rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hj₀,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

private theorem iIndepFun_step_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T) {n : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i : Fin n ↦ X (i.val + 1)) P)
    (hmeas : ∀ j ∈ Finset.Icc 1 n, AEMeasurable (X j) P)
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : Monotone t) (htT : t (Fin.last k) ≤ T) :
    iIndepFun (fun r : Fin k ↦ fun ω ↦
      empiricalGammaGHProcess T n X (t r.succ) ω -
        empiricalGammaGHProcess T n X (t r.castSucc) ω) P := by
  let m (i : Fin (k + 1)) : ℕ := ⌊(n : ℝ) * t i / T⌋₊
  have hm_mono : Monotone m := fun i j hij ↦ Nat.floor_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ht hij) (Nat.cast_nonneg n)) hT.le)
  have hm_le_n : ∀ i : Fin (k + 1), m i ≤ n := fun i ↦
    natFloor_mul_div_le hT n ((ht (Fin.le_last i)).trans htT)
  let B (r : Fin k) : Finset ℕ := Finset.Icc (m r.castSucc + 1) (m r.succ)
  let S (r : Fin k) : Finset (Fin n) := finPreimageBlock n (B r)
  have hB_sub : ∀ r : Fin k, B r ⊆ Finset.Icc 1 n := fun r j hj ↦ by
    have hjIcc := Finset.mem_Icc.mp hj
    have hle := hm_le_n r.succ
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Pairwise (Disjoint on S) := by
    intro r₁ r₂ hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have hsucc : m r₁.succ ≤ m r₂.castSucc := hm_mono (Fin.succ_le_castSucc_iff.mpr hlt)
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    have h₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).2
    have h₂ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).2
    omega
  have hZ : ∀ i : Fin n, AEMeasurable (X (i.val + 1)) P := fun i ↦
    hmeas (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hblocks := (iIndepFun_finsets_comp hZ hindep S hdisj).comp
    (fun r (u : S r → ℝ) ↦ ∑ p : S r, u p) (fun _ ↦ by fun_prop)
  refine hblocks.congr fun r ↦ ae_of_all _ fun ω ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.sum_coe_sort (S r) (fun i ↦ X (i.val + 1) ω),
    sum_finPreimageBlock (hB_sub r) (fun j ↦ X j ω),
    ← empiricalGammaGHProcess_sub_eq_sum_Icc hT n X (ht (Fin.castSucc_le_succ r)) ω]

/-- **Mutual independence of empirical gamma-GH increments** along any monotone grid in `(-∞, T]`
(in particular on `[0, T]`). -/
theorem IsEmpiricalGammaGHRow.iIndepFun_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht : Monotone t) (htT : t (Fin.last k) ≤ T) :
    ProbabilityTheory.iIndepFun (fun r : Fin k ↦ fun ω ↦
      empiricalGammaGHProcess T n X (t r.succ) ω -
        empiricalGammaGHProcess T n X (t r.castSucc) ω) P := by
  let := h.isProbabilityMeasure
  exact iIndepFun_step_increments h.T_pos h.iIndepFun (fun _ hj ↦ h.aemeasurable hj) ht htT

/-- Specialization of `IsEmpiricalGammaGHRow.iIndepFun_increments` to strictly increasing grids. -/
theorem IsEmpiricalGammaGHRow.iIndepFun_increments_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht : StrictMono t) (htT : t (Fin.last k) ≤ T) :
    ProbabilityTheory.iIndepFun (fun r : Fin k ↦ fun ω ↦
      empiricalGammaGHProcess T n X (t r.succ) ω -
        empiricalGammaGHProcess T n X (t r.castSucc) ω) P :=
  h.iIndepFun_increments ht.monotone htT

/-- Exact gamma-GH law of an empirical increment when `⌊n * s / T⌋₊ < ⌊n * t / T⌋₊` and `t ≤ T`. -/
theorem IsEmpiricalGammaGHRow.hasLaw_increment_of_floor_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {s t : ℝ} (htT : t ≤ T)
    (hlt : ⌊(n : ℝ) * s / T⌋₊ < ⌊(n : ℝ) * t / T⌋₊) :
    HasLaw (fun ω ↦ empiricalGammaGHProcess T n X t ω - empiricalGammaGHProcess T n X s ω)
      (gammaGHMeasure
        (a * T * ((⌊(n : ℝ) * t / T⌋₊ : ℝ) - (⌊(n : ℝ) * s / T⌋₊ : ℝ)) / n) b
        (μ * T * ((⌊(n : ℝ) * t / T⌋₊ : ℝ) - (⌊(n : ℝ) * s / T⌋₊ : ℝ)) / n) σ) P := by
  have hst : s ≤ t := by
    by_contra hgt
    have hle := Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (not_le.mp hgt).le (Nat.cast_nonneg n)) h.T_pos.le)
    omega
  set ms : ℕ := ⌊(n : ℝ) * s / T⌋₊
  set mt : ℕ := ⌊(n : ℝ) * t / T⌋₊
  have hmt_le : mt ≤ n := natFloor_mul_div_le h.T_pos n htT
  set S : Finset ℕ := Finset.Icc (ms + 1) mt
  have hS_sub : S ⊆ Finset.Icc 1 n := fun j hj ↦ by
    have hjIcc := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_card : S.card = mt - ms := by simp [S, Nat.card_Icc]
  have hlaw := h.hasLaw_sum_subset hS_sub (by omega : 1 ≤ S.card)
  have hcast : (S.card : ℝ) = (mt : ℝ) - (ms : ℝ) := by rw [hS_card, Nat.cast_sub hlt.le]
  rw [hcast, show ((mt : ℝ) - (ms : ℝ)) * (a * T / n) = a * T * ((mt : ℝ) - (ms : ℝ)) / n by ring,
    show ((mt : ℝ) - (ms : ℝ)) * (μ * T / n) = μ * T * ((mt : ℝ) - (ms : ℝ)) / n by ring] at hlaw
  refine hlaw.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [S, ms, mt]
  exact empiricalGammaGHProcess_sub_eq_sum_Icc h.T_pos n X hst ω

/-- **Exact finite-`n` characteristic function of an empirical gamma-GH increment** for `s ≤ t ≤ T`.
-/
theorem IsEmpiricalGammaGHRow.charFun_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) (u : ℝ) :
    charFun (P.map (fun ω ↦
      empiricalGammaGHProcess T n X t ω - empiricalGammaGHProcess T n X s ω)) u =
      Complex.exp (Complex.I * u * μ * T *
        ((⌊(n : ℝ) * t / T⌋₊ : ℝ) - (⌊(n : ℝ) * s / T⌋₊ : ℝ)) / n) *
        ((1 + σ ^ 2 * u ^ 2 / (2 * b) : ℝ) : ℂ) ^
          (-((a * T * ((⌊(n : ℝ) * t / T⌋₊ : ℝ) - (⌊(n : ℝ) * s / T⌋₊ : ℝ)) / n : ℝ) : ℂ)) := by
  let := h.isProbabilityMeasure
  set ms : ℕ := ⌊(n : ℝ) * s / T⌋₊
  set mt : ℕ := ⌊(n : ℝ) * t / T⌋₊
  have hle : ms ≤ mt := Nat.floor_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) h.T_pos.le)
  rcases hle.eq_or_lt with heq | hlt
  · have hzero : (fun ω ↦ empiricalGammaGHProcess T n X t ω -
        empiricalGammaGHProcess T n X s ω) = fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [empiricalGammaGHProcess_sub_eq_sum_Icc h.T_pos n X hst ω]
      change ∑ j ∈ Finset.Icc (ms + 1) mt, X j ω = 0
      rw [heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [hzero, Measure.map_const, measure_univ, one_smul, charFun_dirac]
    simp [heq]
  · have hlaw := h.hasLaw_increment_of_floor_lt htT hlt
    have hdiff_pos : 0 < (mt : ℝ) - (ms : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have ha_inc : 0 < a * T * ((mt : ℝ) - (ms : ℝ)) / n :=
      div_pos (mul_pos (mul_pos h.a_pos h.T_pos) hdiff_pos) (Nat.cast_pos.mpr h.one_le)
    rw [hlaw.map_eq, charFun_gammaGHMeasure _ ha_inc h.b_pos h.sigma_pos u]
    congr 2; push_cast; ring

private theorem tendsto_natFloor_mul_div_div {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * t / T⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 (t / T)) := by
  have hlim_sub : Tendsto (fun n : ℕ ↦ t / T - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (t / T)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt := (Nat.lt_floor_add_one ((n : ℝ) * t / T)).le
    calc t / T - 1 / (n : ℝ) = ((n : ℝ) * t / T - 1) / (n : ℝ) := by field_simp [hnpos.ne']
      _ ≤ (⌊(n : ℝ) * t / T⌋₊ : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hnpos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnn : 0 ≤ (n : ℝ) * t / T := div_nonneg (mul_nonneg (Nat.cast_nonneg n) ht) hT.le
    calc (⌊(n : ℝ) * t / T⌋₊ : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * t / T) / (n : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hnn) hnpos.le
      _ = t / T := by field_simp [hnpos.ne']

private theorem tendsto_step_time_diff {T s t : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ T * ((⌊(n : ℝ) * t / T⌋₊ : ℝ) - (⌊(n : ℝ) * s / T⌋₊ : ℝ)) / (n : ℝ))
      atTop (𝓝 (t - s)) := by
  have hsub := (tendsto_natFloor_mul_div_div hT ht).sub (tendsto_natFloor_mul_div_div hT hs)
  have hmul := tendsto_const_nhds (x := T).mul hsub
  have hlim : T * (t / T - s / T) = t - s := by field_simp [hT.ne']
  rw [hlim] at hmul
  exact hmul.congr fun _ ↦ by ring

/-- **Pointwise convergence of the empirical increment characteristic function** as `n → ∞` for
`0 ≤ s ≤ t ≤ T`. -/
theorem tendsto_charFun_empiricalIncrement
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {a b μ σ T : ℝ} {X : ∀ n, ℕ → Ω n → ℝ}
    (hrow : ∀ᶠ n in atTop, IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (u : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦
      empiricalGammaGHProcess T n (X n) t ω - empiricalGammaGHProcess T n (X n) s ω)) u)
      atTop (𝓝 (Complex.exp (Complex.I * ((μ * (t - s) : ℝ) : ℂ) * u) *
        ((1 + σ ^ 2 * u ^ 2 / (2 * b) : ℝ) : ℂ) ^ (-((a * (t - s) : ℝ) : ℂ)))) := by
  obtain ⟨n₀, hn₀⟩ := hrow.exists
  have hb : 0 < b := hn₀.b_pos
  have hT : 0 < T := hn₀.T_pos
  set B : ℂ := ((1 + σ ^ 2 * u ^ 2 / (2 * b) : ℝ) : ℂ)
  have hB_pos : 0 < 1 + σ ^ 2 * u ^ 2 / (2 * b) := by positivity
  have hB_ne : B ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
  let φ : ℝ → ℂ := fun δ ↦
    Complex.exp (Complex.I * ((μ * δ : ℝ) : ℂ) * u) *
      Complex.exp (Complex.log B * (-((a * δ : ℝ) : ℂ)))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_eq : ∀ δ : ℝ, φ δ =
      Complex.exp (Complex.I * ((μ * δ : ℝ) : ℂ) * u) * B ^ (-((a * δ : ℝ) : ℂ)) := fun δ ↦ by
    dsimp only [φ]; rw [Complex.cpow_def_of_ne_zero hB_ne]
  have hlim := (hφ_cont.tendsto (t - s)).comp (tendsto_step_time_diff hT hs (hs.trans hst))
  rw [hφ_eq (t - s)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hrow] with n hn
  dsimp only [Function.comp_apply]
  rw [hφ_eq, hn.charFun_increment hst htT u]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-! ### 4. Univariate and finite-dimensional weak convergence -/

/-- Cumulative-sum linear map `(δ_0, …, δ_{k-1}) ↦ (∑_{r ≤ j} δ_r)_{j : Fin k}` sending increment
vectors to marginal vectors. -/
def cumSumVec {k : ℕ} (δ : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ r : Fin k, if r ≤ j then δ r else 0

theorem cumSumVec_def {k : ℕ} (δ : Fin k → ℝ) (j : Fin k) :
    cumSumVec δ j = ∑ r : Fin k, if r ≤ j then δ r else 0 := by rfl

@[simp, grind =]
theorem cumSumVec_apply {k : ℕ} (δ : Fin k → ℝ) (j : Fin k) :
    cumSumVec δ j = ∑ r : Fin k, if r ≤ j then δ r else 0 := by rfl

@[simp]
theorem cumSumVec_zero {k : ℕ} : cumSumVec (0 : Fin k → ℝ) = 0 := by ext j; simp

/-- `cumSumVec` is continuous on `Fin k → ℝ`. -/
@[fun_prop]
theorem continuous_cumSumVec {k : ℕ} : Continuous (cumSumVec (k := k)) :=
  continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun r _ ↦ by
    by_cases h : r ≤ j <;> simp [h, continuous_apply, continuous_const]

/-- Deterministic telescoping identity: `cumSumVec` applied to adjacent differences
`f r.succ - f r.castSucc` recovers `f j.succ - f 0` at every index `j : Fin k`. -/
theorem cumSumVec_sub_eq {k : ℕ} (f : Fin (k + 1) → ℝ) (j : Fin k) :
    cumSumVec (fun r : Fin k ↦ f r.succ - f r.castSucc) j = f j.succ - f 0 := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero =>
    rw [cumSumVec_apply]
    have hfilter : (Finset.univ.filter fun r : Fin k ↦ r ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]; rfl
  | succ m ih =>
    have hm' : m < k := by omega
    have hsplit : ∀ δ : Fin k → ℝ,
        cumSumVec δ ⟨m + 1, hm⟩ = cumSumVec δ ⟨m, hm'⟩ + δ ⟨m + 1, hm⟩ := fun δ ↦ by
      simp only [cumSumVec_apply, ← Finset.sum_filter]
      have hunion : (Finset.univ.filter fun r : Fin k ↦ r ≤ ⟨m + 1, hm⟩) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter fun r : Fin k ↦ r ≤ ⟨m, hm'⟩) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]
        omega
      have hnotmem : (⟨m + 1, hm⟩ : Fin k) ∉
          Finset.univ.filter (fun r : Fin k ↦ r ≤ ⟨m, hm'⟩) := by simp [Fin.le_def]
      rw [hunion, Finset.sum_insert hnotmem, add_comm]
    rw [hsplit, ih hm']
    have hcast : (⟨m + 1, hm⟩ : Fin k).castSucc = (⟨m, hm'⟩ : Fin k).succ := by ext; simp
    rw [hcast]; ring

/-- Total `ProbabilityMeasure ℝ` wrapper for the law of `Y^*_n(t) - Y^*_n(s)` under `P`,
defaulting to `Measure.dirac 0` when `n = 0` or `P` is not a probability measure. -/
def empiricalIncrementProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) (s t : ℝ) : ProbabilityMeasure ℝ := by
  classical
  exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
    let := h.2
    (P.map (fun ω ↦ empiricalGammaGHProcess T n X t ω -
      empiricalGammaGHProcess T n X s ω)).toProbabilityMeasure
  else
    (Measure.dirac 0).toProbabilityMeasure

theorem empiricalIncrementProbMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) (s t : ℝ) :
    empiricalIncrementProbMeasure P T n X s t = by
      classical
      exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
        let := h.2
        (P.map (fun ω ↦ empiricalGammaGHProcess T n X t ω -
          empiricalGammaGHProcess T n X s ω)).toProbabilityMeasure
      else
        (Measure.dirac 0).toProbabilityMeasure := by
  rfl

@[simp]
theorem empiricalIncrementProbMeasure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (X : ℕ → Ω → ℝ) (s t : ℝ) :
    (empiricalIncrementProbMeasure P T 0 X s t : Measure ℝ) = Measure.dirac 0 := by
  classical simp [empiricalIncrementProbMeasure_def]

theorem IsEmpiricalGammaGHRow.coe_empiricalIncrementProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) (s t : ℝ) :
    (empiricalIncrementProbMeasure P T n X s t : Measure ℝ) =
      P.map (fun ω ↦ empiricalGammaGHProcess T n X t ω -
        empiricalGammaGHProcess T n X s ω) := by
  classical
  rw [empiricalIncrementProbMeasure_def, dite_eq_left ⟨h.one_le, h.isProbabilityMeasure⟩]
  rfl

/-- **Univariate weak convergence of empirical gamma-GH increments** as `n → ∞` (`0 ≤ s < t ≤ T`).
-/
theorem tendsto_empiricalIncrementProbMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {a b μ σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) {X : ∀ n, ℕ → Ω n → ℝ}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (htT : t ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n)) :
    Tendsto (fun n ↦ empiricalIncrementProbMeasure (P n) T n (X n) s t) atTop
      (𝓝 ⟨gammaGHMeasure (a * (t - s)) b (μ * (t - s)) σ,
        isProbabilityMeasure_gammaGHMeasure (μ * (t - s))
          (mul_pos ha (sub_pos.mpr hst)) hb hσ⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
  have hev : ∀ᶠ n in atTop, IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn using hrow n hn
  have hcf := tendsto_charFun_empiricalIncrement hev hs hst.le htT u
  rw [ProbabilityMeasure.coe_mk,
    charFun_gammaGHMeasure (μ * (t - s)) (mul_pos ha (sub_pos.mpr hst)) hb hσ u]
  refine hcf.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(hrow n hn).coe_empiricalIncrementProbMeasure s t]

/-- Total `ProbabilityMeasure (Fin k → ℝ)` wrapper for the joint increment vector
`j ↦ Y^*_n(t j.succ) - Y^*_n(t j.castSucc)`, defaulting to `Measure.dirac 0` when `n = 0` or `P`
is not a probability measure. -/
def empiricalJointIncrementProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    ProbabilityMeasure (Fin k → ℝ) := by
  classical
  exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
    let := h.2
    (P.map (fun ω (j : Fin k) ↦ empiricalGammaGHProcess T n X (t j.succ) ω -
      empiricalGammaGHProcess T n X (t j.castSucc) ω)).toProbabilityMeasure
  else
    (Measure.dirac 0).toProbabilityMeasure

theorem empiricalJointIncrementProbMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    empiricalJointIncrementProbMeasure P T n X t = by
      classical
      exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
        let := h.2
        (P.map (fun ω (j : Fin k) ↦ empiricalGammaGHProcess T n X (t j.succ) ω -
          empiricalGammaGHProcess T n X (t j.castSucc) ω)).toProbabilityMeasure
      else
        (Measure.dirac 0).toProbabilityMeasure := by
  rfl

@[simp]
theorem empiricalJointIncrementProbMeasure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (X : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    (empiricalJointIncrementProbMeasure P T 0 X t : Measure (Fin k → ℝ)) = Measure.dirac 0 := by
  classical simp [empiricalJointIncrementProbMeasure_def]

theorem IsEmpiricalGammaGHRow.coe_empiricalJointIncrementProbMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    (empiricalJointIncrementProbMeasure P T n X t : Measure (Fin k → ℝ)) =
      P.map (fun ω (j : Fin k) ↦ empiricalGammaGHProcess T n X (t j.succ) ω -
        empiricalGammaGHProcess T n X (t j.castSucc) ω) := by
  classical
  rw [empiricalJointIncrementProbMeasure_def, dite_eq_left ⟨h.one_le, h.isProbabilityMeasure⟩]
  rfl

/-- Total `ProbabilityMeasure (Fin k → ℝ)` wrapper for the finite-dimensional marginal law
`j ↦ Y^*_n(t j.succ)`, defaulting to `Measure.dirac 0` when `n = 0` or `P` is not a probability
measure. -/
def empiricalFDDProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    ProbabilityMeasure (Fin k → ℝ) := by
  classical
  exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
    let := h.2
    (P.map (fun ω (j : Fin k) ↦ empiricalGammaGHProcess T n X (t j.succ) ω)).toProbabilityMeasure
  else
    (Measure.dirac 0).toProbabilityMeasure

theorem empiricalFDDProbMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    empiricalFDDProbMeasure P T n X t = by
      classical
      exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
        let := h.2
        (P.map (fun ω (j : Fin k) ↦
          empiricalGammaGHProcess T n X (t j.succ) ω)).toProbabilityMeasure
      else
        (Measure.dirac 0).toProbabilityMeasure := by
  rfl

@[simp]
theorem empiricalFDDProbMeasure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (X : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    (empiricalFDDProbMeasure P T 0 X t : Measure (Fin k → ℝ)) = Measure.dirac 0 := by
  classical simp [empiricalFDDProbMeasure_def]

theorem IsEmpiricalGammaGHRow.coe_empiricalFDDProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    (empiricalFDDProbMeasure P T n X t : Measure (Fin k → ℝ)) =
      P.map (fun ω (j : Fin k) ↦ empiricalGammaGHProcess T n X (t j.succ) ω) := by
  classical
  rw [empiricalFDDProbMeasure_def, dite_eq_left ⟨h.one_le, h.isProbabilityMeasure⟩]
  rfl

/-- The finite product of gamma-GH increment laws along a strictly increasing grid is a
probability measure. -/
theorem isProbabilityMeasure_pi_gammaGHMeasure {a b : ℝ} (μ : ℝ) {σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : StrictMono t) :
    IsProbabilityMeasure (Measure.pi fun j : Fin k ↦
      gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ) := by
  let _ : ∀ j : Fin k, IsProbabilityMeasure
      (gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ) :=
    fun j ↦ isProbabilityMeasure_gammaGHMeasure _
      (mul_pos ha (sub_pos.mpr (ht Fin.castSucc_lt_succ))) hb hσ
  infer_instance

private theorem tendsto_pi_of_iIndepFun_tendsto_charFun {k : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {Δ : ∀ n, Fin k → Ω n → ℝ} {μseq : ℕ → ProbabilityMeasure (Fin k → ℝ)}
    {ν : Fin k → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    (hprob : ∀ n, 1 ≤ n → IsProbabilityMeasure (P n))
    (hmeas : ∀ n, 1 ≤ n → ∀ j : Fin k, AEMeasurable (Δ n j) (P n))
    (hindep : ∀ n, 1 ≤ n → iIndepFun (Δ n) (P n))
    (hμseq : ∀ n, 1 ≤ n → (μseq n : Measure (Fin k → ℝ)) = (P n).map (fun ω j ↦ Δ n j ω))
    (hcf : ∀ (j : Fin k) (u : ℝ),
      Tendsto (fun n ↦ charFun ((P n).map (Δ n j)) u) atTop (𝓝 (charFun (ν j) u))) :
    Tendsto μseq atTop (𝓝 ⟨Measure.pi ν, inferInstance⟩) := by
  let toEuc : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
  let fromEuc : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  have hto_cont : Continuous toEuc := (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous
  have hfrom_cont : Continuous fromEuc := (PiLp.continuousLinearEquiv 2 ℝ _).continuous
  let μlim : ProbabilityMeasure (Fin k → ℝ) := ⟨Measure.pi ν, inferInstance⟩
  have hEuc : Tendsto (fun n ↦ (μseq n).map toEuc) atTop (𝓝 (μlim.map toEuc)) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
    have htarget : charFun ((μlim.map toEuc : ProbabilityMeasure _) :
        Measure (EuclideanSpace ℝ (Fin k))) u = ∏ j : Fin k, charFun (ν j) (u j) := by
      change charFun ((Measure.pi ν).map (WithLp.toLp 2)) u = _
      exact charFun_pi u
    rw [htarget]
    have hprod : Tendsto (fun n ↦ ∏ j : Fin k, charFun ((P n).map (Δ n j)) (u j))
        atTop (𝓝 (∏ j : Fin k, charFun (ν j) (u j))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ hcf j (u j)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let := hprob n hn
    change _ = charFun (((μseq n : Measure (Fin k → ℝ))).map (WithLp.toLp 2)) u
    rw [hμseq n hn, (hindep n hn).map_fun_eq_pi_map (hmeas n hn), charFun_pi]
  have hback := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hEuc hfrom_cont
  have hid : ∀ ρ : ProbabilityMeasure (Fin k → ℝ), (ρ.map toEuc).map fromEuc = ρ := fun ρ ↦ by
    apply Subtype.ext
    change ((ρ : Measure (Fin k → ℝ)).map toEuc).map fromEuc = (ρ : Measure (Fin k → ℝ))
    rw [Measure.map_map hfrom_cont.measurable hto_cont.measurable]
    exact Measure.map_id
  simpa only [hid] using hback

/-- **Joint increment weak convergence**: for `t 0 = 0`, `StrictMono t`, and `t (Fin.last k) ≤ T`,
the joint increment vector `(Y^*_n(t j.succ) - Y^*_n(t j.castSucc))_{j : Fin k}` converges weakly
in `ProbabilityMeasure (Fin k → ℝ)` to the product of gamma-GH increment laws. -/
theorem tendsto_empiricalJointIncrementProbMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {a b μ σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) {X : ∀ n, ℕ → Ω n → ℝ}
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n)) :
    Tendsto (fun n ↦ empiricalJointIncrementProbMeasure (P n) T n (X n) t) atTop
      (𝓝 ⟨Measure.pi fun j : Fin k ↦
          gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ,
        isProbabilityMeasure_pi_gammaGHMeasure μ ha hb hσ ht⟩) := by
  let _ : ∀ j : Fin k, IsProbabilityMeasure
      (gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ) :=
    fun j ↦ isProbabilityMeasure_gammaGHMeasure _
      (mul_pos ha (sub_pos.mpr (ht Fin.castSucc_lt_succ))) hb hσ
  refine tendsto_pi_of_iIndepFun_tendsto_charFun
    (Δ := fun n j ω ↦ empiricalGammaGHProcess T n (X n) (t j.succ) ω -
      empiricalGammaGHProcess T n (X n) (t j.castSucc) ω)
    (fun n hn ↦ (hrow n hn).isProbabilityMeasure)
    (fun n hn j ↦ ?_)
    (fun n hn ↦ (hrow n hn).iIndepFun_increments_of_strictMono ht htT)
    (fun n hn ↦ (hrow n hn).coe_empiricalJointIncrementProbMeasure t)
    (fun j u ↦ ?_)
  · exact ((hrow n hn).aemeasurable_empiricalGammaGHProcess
        ((ht.monotone (Fin.le_last j.succ)).trans htT)).sub
      ((hrow n hn).aemeasurable_empiricalGammaGHProcess
        ((ht.monotone (Fin.le_last j.castSucc)).trans htT))
  · have hev : ∀ᶠ n in atTop, IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn using hrow n hn
    have hs : 0 ≤ t j.castSucc := ht0 ▸ ht.monotone (Fin.zero_le j.castSucc)
    have hst : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hsuccT : t j.succ ≤ T := (ht.monotone (Fin.le_last j.succ)).trans htT
    have hlim := tendsto_charFun_empiricalIncrement hev hs hst.le hsuccT u
    rwa [← charFun_gammaGHMeasure (μ * (t j.succ - t j.castSucc))
      (mul_pos ha (sub_pos.mpr hst)) hb hσ u] at hlim

/-- Pushforward relation connecting `empiricalFDDProbMeasure` and
`empiricalJointIncrementProbMeasure` via `cumSumVec` when `t 0 = 0`. -/
theorem empiricalFDDProbMeasure_eq_map_cumSumVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b μ σ T : ℝ} {n : ℕ} {X : ℕ → Ω → ℝ}
    (h : IsEmpiricalGammaGHRow P a b μ σ T n X) {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : Monotone t) (htT : t (Fin.last k) ≤ T) :
    empiricalFDDProbMeasure P T n X t =
      (empiricalJointIncrementProbMeasure P T n X t).map cumSumVec := by
  apply Subtype.ext
  change (empiricalFDDProbMeasure P T n X t : Measure (Fin k → ℝ)) =
    (empiricalJointIncrementProbMeasure P T n X t : Measure (Fin k → ℝ)).map cumSumVec
  rw [h.coe_empiricalFDDProbMeasure, h.coe_empiricalJointIncrementProbMeasure]
  have hmeas_inc : AEMeasurable (fun ω (j : Fin k) ↦
      empiricalGammaGHProcess T n X (t j.succ) ω -
        empiricalGammaGHProcess T n X (t j.castSucc) ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦
      (h.aemeasurable_empiricalGammaGHProcess ((ht (Fin.le_last j.succ)).trans htT)).sub
        (h.aemeasurable_empiricalGammaGHProcess ((ht (Fin.le_last j.castSucc)).trans htT))
  rw [AEMeasurable.map_map_of_aemeasurable continuous_cumSumVec.measurable.aemeasurable hmeas_inc]
  congr 1; ext ω j
  rw [Function.comp_apply, cumSumVec_sub_eq (fun i ↦ empiricalGammaGHProcess T n X (t i) ω) j,
    ht0, empiricalGammaGHProcess_zero, sub_zero]

/-- **Finite-dimensional marginal weak convergence** of `empiricalGammaGHProcess` to the
cumulative-sum pushforward of independent gamma-GH increment laws (`t 0 = 0`, `StrictMono t`,
`t (Fin.last k) ≤ T`). -/
theorem tendsto_empiricalFDDProbMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {a b μ σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) {X : ∀ n, ℕ → Ω n → ℝ}
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n)) :
    Tendsto (fun n ↦ empiricalFDDProbMeasure (P n) T n (X n) t) atTop
      (𝓝 ⟨(Measure.pi fun j : Fin k ↦
          gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ).map
          cumSumVec,
        by let := isProbabilityMeasure_pi_gammaGHMeasure μ ha hb hσ ht; infer_instance⟩) := by
  have hjoint := tendsto_empiricalJointIncrementProbMeasure ha hb hσ ht0 ht htT hrow
  have hmapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hjoint continuous_cumSumVec
  refine hmapped.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (empiricalFDDProbMeasure_eq_map_cumSumVec (hrow n hn) ht0 ht.monotone htT).symm

/-! ### 5. Canonical product-space realizations, graphical parameter family, and empirical Brownian
motion -/

/-- Canonical sequence sample space `ℕ → ℝ` for the empirical step-process constructions. -/
abbrev canonicalEmpiricalSpace : Type := ℕ → ℝ

/-- Canonical infinite-product probability law on `ℕ → ℝ` with i.i.d. coordinates of law
`gammaGHMeasure (a * T / n) b (μ * T / n) σ` when `0 < a, 0 < b, 0 < σ, 0 < T, 1 ≤ n`, totalized
to `0` outside the valid parameter domain. -/
def canonicalEmpiricalLaw (a b μ σ T : ℝ) (n : ℕ) : Measure (ℕ → ℝ) :=
  if 0 < a ∧ 0 < b ∧ 0 < σ ∧ 0 < T ∧ 1 ≤ n then
    Measure.infinitePi (fun _ : ℕ ↦ gammaGHMeasure (a * T / n) b (μ * T / n) σ)
  else 0

theorem canonicalEmpiricalLaw_def (a b μ σ T : ℝ) (n : ℕ) :
    canonicalEmpiricalLaw a b μ σ T n =
      if 0 < a ∧ 0 < b ∧ 0 < σ ∧ 0 < T ∧ 1 ≤ n then
        Measure.infinitePi (fun _ : ℕ ↦ gammaGHMeasure (a * T / n) b (μ * T / n) σ)
      else 0 := by rfl

theorem canonicalEmpiricalLaw_of_pos {a b : ℝ} (μ : ℝ) {σ T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T) (hn : 1 ≤ n) :
    canonicalEmpiricalLaw a b μ σ T n =
      Measure.infinitePi (fun _ : ℕ ↦ gammaGHMeasure (a * T / n) b (μ * T / n) σ) :=
  ite_eq_left ⟨ha, hb, hσ, hT, hn⟩

@[simp]
theorem canonicalEmpiricalLaw_of_not_pos {a b : ℝ} (μ : ℝ) {σ T : ℝ} {n : ℕ}
    (h : ¬ (0 < a ∧ 0 < b ∧ 0 < σ ∧ 0 < T ∧ 1 ≤ n)) :
    canonicalEmpiricalLaw a b μ σ T n = 0 := ite_eq_right h

theorem isProbabilityMeasure_canonicalEmpiricalLaw {a b : ℝ} (μ : ℝ) {σ T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T) (hn : 1 ≤ n) :
    IsProbabilityMeasure (canonicalEmpiricalLaw a b μ σ T n) := by
  have ha_step : 0 < a * T / n := div_pos (mul_pos ha hT) (Nat.cast_pos.mpr hn)
  let := isProbabilityMeasure_gammaGHMeasure (μ * T / n) ha_step hb hσ
  rw [canonicalEmpiricalLaw_of_pos μ ha hb hσ hT hn]
  infer_instance

/-- Canonical coordinate projections `canonicalEmpiricalRow j ω = ω j` on `ℕ → ℝ`. -/
def canonicalEmpiricalRow (j : ℕ) (ω : ℕ → ℝ) : ℝ := ω j

theorem canonicalEmpiricalRow_def (j : ℕ) (ω : ℕ → ℝ) :
    canonicalEmpiricalRow j ω = ω j := by rfl

@[simp, grind =]
theorem canonicalEmpiricalRow_apply (j : ℕ) (ω : ℕ → ℝ) :
    canonicalEmpiricalRow j ω = ω j := by rfl

/-- **Canonical empirical gamma-GH row**: for every `0 < a`, `0 < b`, `0 < σ`, `0 < T`, `1 ≤ n`,
and `μ : ℝ`, `(canonicalEmpiricalLaw a b μ σ T n, canonicalEmpiricalRow)` satisfies
`IsEmpiricalGammaGHRow`. -/
theorem isEmpiricalGammaGHRow_canonical {a b : ℝ} (μ : ℝ) {σ T : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T) (hn : 1 ≤ n) :
    IsEmpiricalGammaGHRow (canonicalEmpiricalLaw a b μ σ T n) a b μ σ T n
      canonicalEmpiricalRow := by
  have ha_step : 0 < a * T / n := div_pos (mul_pos ha hT) (Nat.cast_pos.mpr hn)
  let ν : Measure ℝ := gammaGHMeasure (a * T / n) b (μ * T / n) σ
  let := isProbabilityMeasure_gammaGHMeasure (μ * T / n) ha_step hb hσ
  rw [canonicalEmpiricalLaw_of_pos μ ha hb hσ hT hn]
  refine ⟨inferInstance, hn, hT, ?_, fun j _ ↦ ?_⟩
  · have hall := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ (id : ℝ → ℝ))
      (fun _ ↦ measurable_id)
    exact hall.precomp (g := fun i : Fin n ↦ i.val + 1)
      fun i₁ i₂ (h : i₁.val + 1 = i₂.val + 1) ↦ Fin.ext (by omega)
  · exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).hasLaw

/-- Unconditional finite-dimensional marginal convergence on the canonical product space
`canonicalEmpiricalLaw a b μ σ T n`. -/
theorem tendsto_empiricalFDDProbMeasure_canonical {a b : ℝ} (μ : ℝ) {σ T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hT : 0 < T)
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (htT : t (Fin.last k) ≤ T) :
    Tendsto (fun n ↦ empiricalFDDProbMeasure (canonicalEmpiricalLaw a b μ σ T n) T n
      canonicalEmpiricalRow t) atTop
      (𝓝 ⟨(Measure.pi fun j : Fin k ↦
          gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ).map
          cumSumVec,
        by let := isProbabilityMeasure_pi_gammaGHMeasure μ ha hb hσ ht; infer_instance⟩) :=
  tendsto_empiricalFDDProbMeasure ha hb hσ ht0 ht htT fun _ hn ↦
    isEmpiricalGammaGHRow_canonical μ ha hb hσ hT hn

/-- **Graphical approximation benchmark**: for `0 < T`, `n = 500`, `b = 1`, `μ = 1`, `σ = 1 / 2`,
and every shape parameter `a ∈ ({1 / 2, 1, 3, 10} : Set ℝ)`, the canonical empirical row and its
drift-centered counterpart inhabit `IsEmpiricalGammaGHRow` with terminal centered law
`gammaGHMeasure (a * T) 1 0 (1 / 2)` at `t = T`. -/
theorem isEmpiricalGammaGHRow_simulation_params {T a : ℝ} (hT : 0 < T)
    (ha : a ∈ ({(1 / 2 : ℝ), 1, 3, 10} : Set ℝ)) :
    IsEmpiricalGammaGHRow (canonicalEmpiricalLaw a 1 1 (1 / 2) T 500) a 1 1 (1 / 2) T 500
      canonicalEmpiricalRow ∧
    IsEmpiricalGammaGHRow (canonicalEmpiricalLaw a 1 1 (1 / 2) T 500) a 1 0 (1 / 2) T 500
      (fun j ω ↦ canonicalEmpiricalRow j ω - 1 * T / (500 : ℕ)) ∧
    HasLaw (empiricalCenteredGammaGHProcess T 1 500 canonicalEmpiricalRow T)
      (gammaGHMeasure (a * T) 1 0 (1 / 2)) (canonicalEmpiricalLaw a 1 1 (1 / 2) T 500) := by
  have ha_pos : 0 < a := by rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  have hrow := isEmpiricalGammaGHRow_canonical 1 (σ := 1 / 2) (n := 500)
    ha_pos one_pos (by norm_num) hT (by omega)
  have hcent := hrow.sub_drift
  refine ⟨hrow, hcent, ?_⟩
  have hsum := hcent.hasLaw_sum
  rw [zero_mul] at hsum
  refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
  rw [empiricalCenteredGammaGHProcess_eq_sub_drift, empiricalGammaGHProcess_self hT]

/-- Row condition for the empirical Brownian motion construction at level `n ≥ 1` on `[0, T]`
(`T > 0`): `P` is a probability measure under which `Z 1, …, Z n` are mutually independent with
common Gaussian law `gaussianReal 0 T.toNNReal`. -/
def IsEmpiricalBrownianRow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧ 0 < T ∧ iIndepFun (fun i : Fin n ↦ Z (i.val + 1)) P ∧
    ∀ j ∈ Finset.Icc 1 n, HasLaw (Z j) (ProbabilityTheory.gaussianReal 0 T.toNNReal) P

theorem isEmpiricalBrownianRow_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) :
    IsEmpiricalBrownianRow P T n Z ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧ 0 < T ∧ iIndepFun (fun i : Fin n ↦ Z (i.val + 1)) P ∧
        ∀ j ∈ Finset.Icc 1 n, HasLaw (Z j) (ProbabilityTheory.gaussianReal 0 T.toNNReal) P :=
  Iff.rfl

@[simp, grind =]
theorem isEmpiricalBrownianRow_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) :
    IsEmpiricalBrownianRow P T n Z ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧ 0 < T ∧ iIndepFun (fun i : Fin n ↦ Z (i.val + 1)) P ∧
        ∀ j ∈ Finset.Icc 1 n, HasLaw (Z j) (ProbabilityTheory.gaussianReal 0 T.toNNReal) P :=
  Iff.rfl

namespace IsEmpiricalBrownianRow

section Accessors

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {n : ℕ} {Z : ℕ → Ω → ℝ}

/-- The ambient measure `P` of an empirical Brownian row is a probability measure. -/
theorem isProbabilityMeasure (h : IsEmpiricalBrownianRow P T n Z) : IsProbabilityMeasure P := h.1

/-- An empirical Brownian row has positive row length `1 ≤ n`. -/
theorem one_le (h : IsEmpiricalBrownianRow P T n Z) : 1 ≤ n := h.2.1

/-- An empirical Brownian row has positive time horizon `0 < T`. -/
theorem T_pos (h : IsEmpiricalBrownianRow P T n Z) : 0 < T := h.2.2.1

/-- Mutual independence of `(Z 1, …, Z n)` indexed by `Fin n`. -/
theorem iIndepFun (h : IsEmpiricalBrownianRow P T n Z) :
    ProbabilityTheory.iIndepFun (fun i : Fin n ↦ Z (i.val + 1)) P := h.2.2.2.1

/-- Marginal `N(0, T)` law of `Z j` for `j ∈ Finset.Icc 1 n`. -/
theorem hasLaw (h : IsEmpiricalBrownianRow P T n Z) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    HasLaw (Z j) (ProbabilityTheory.gaussianReal 0 T.toNNReal) P := h.2.2.2.2 j hj

/-- Almost-everywhere measurability of `Z j` for every `j ∈ Finset.Icc 1 n`. -/
theorem aemeasurable (h : IsEmpiricalBrownianRow P T n Z) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    AEMeasurable (Z j) P := (h.hasLaw hj).aemeasurable

end Accessors

end IsEmpiricalBrownianRow

/-- Empirical Brownian motion process
`Z^{(n)}(t) = (√n)⁻¹ * ∑_{1 ≤ j ≤ ⌊n * t / T⌋₊} Z_j`. -/
def empiricalBrownianProcess {Ω : Type*} (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊, Z j ω

theorem empiricalBrownianProcess_def {Ω : Type*} (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    empiricalBrownianProcess T n Z t ω =
      (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.Icc 1 ⌊(n : ℝ) * t / T⌋₊, Z j ω := by rfl

/-- `empiricalBrownianProcess` is `(√n)⁻¹` times `empiricalGammaGHProcess`. -/
theorem empiricalBrownianProcess_eq_mul_empiricalGammaGHProcess {Ω : Type*} (T : ℝ) (n : ℕ)
    (Z : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    empiricalBrownianProcess T n Z t ω = (Real.sqrt n)⁻¹ * empiricalGammaGHProcess T n Z t ω := by
  rw [empiricalBrownianProcess_def, empiricalGammaGHProcess_eq_sum_Icc]

/-- At `t = 0`, `empiricalBrownianProcess` vanishes identically. -/
@[simp]
theorem empiricalBrownianProcess_zero {Ω : Type*} (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalBrownianProcess T n Z 0 ω = 0 := by simp [empiricalBrownianProcess_def]

/-- Every sample path `t ↦ empiricalBrownianProcess T n Z t ω` is càdlàg on `ℝ≥0` when `0 < T`. -/
theorem isCadlag_empiricalBrownianProcess {Ω : Type*} {T : ℝ} (hT : 0 < T) (n : ℕ)
    (Z : ℕ → Ω → ℝ) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ empiricalBrownianProcess T n Z (t : ℝ) ω) := by
  simp_rw [empiricalBrownianProcess_eq_mul_empiricalGammaGHProcess]
  exact (isCadlag_empiricalGammaGHProcess hT n Z ω).const_smul (Real.sqrt n)⁻¹

private theorem convolutionPower_gaussianReal_zero (v : ℝ≥0) :
    ∀ m : ℕ, (ProbabilityTheory.gaussianReal 0 v).convolutionPower m =
      ProbabilityTheory.gaussianReal 0 ((m : ℝ≥0) * v)
  | 0 => by simp
  | m + 1 => by
    rw [Measure.convolutionPower_succ, convolutionPower_gaussianReal_zero v m,
      ProbabilityTheory.gaussianReal_conv_gaussianReal, zero_add]
    congr 1; push_cast; ring

/-- **Exact Gaussian law of an empirical Brownian increment** at level `n` for `s ≤ t ≤ T`. -/
theorem IsEmpiricalBrownianRow.hasLaw_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} {n : ℕ} {Z : ℕ → Ω → ℝ}
    (h : IsEmpiricalBrownianRow P T n Z) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) :
    HasLaw (empiricalBrownianProcess T n Z t - empiricalBrownianProcess T n Z s)
      (ProbabilityTheory.gaussianReal 0
        (((⌊(n : ℝ) * t / T⌋₊ - ⌊(n : ℝ) * s / T⌋₊ : ℕ) : ℝ≥0) * T.toNNReal / n)) P := by
  set ms : ℕ := ⌊(n : ℝ) * s / T⌋₊
  set mt : ℕ := ⌊(n : ℝ) * t / T⌋₊
  have hmt_le : mt ≤ n := natFloor_mul_div_le h.T_pos n htT
  set S : Finset ℕ := Finset.Icc (ms + 1) mt
  have hS_sub : S ⊆ Finset.Icc 1 n := fun j hj ↦ by
    have hjIcc := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_card : S.card = mt - ms := by simp [S, Nat.card_Icc]
  have hconv := hasLaw_sum_subset_convolutionPower h.iIndepFun (fun _ hj ↦ h.hasLaw hj) hS_sub
  rw [hS_card, convolutionPower_gaussianReal_zero T.toNNReal (mt - ms)] at hconv
  have hscaled := ProbabilityTheory.gaussianReal_const_mul hconv (Real.sqrt n)⁻¹
  have hvar : NNReal.mk (((Real.sqrt n)⁻¹) ^ 2) (sq_nonneg _) *
      (((mt - ms : ℕ) : ℝ≥0) * T.toNNReal) =
      (((mt - ms : ℕ) : ℝ≥0) * T.toNNReal / n) := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_natCast, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [mul_zero, hvar] at hscaled
  refine hscaled.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.sub_apply, S, ms, mt]
  rw [empiricalBrownianProcess_eq_mul_empiricalGammaGHProcess,
    empiricalBrownianProcess_eq_mul_empiricalGammaGHProcess, ← mul_sub,
    empiricalGammaGHProcess_sub_eq_sum_Icc h.T_pos n Z hst ω]

/-- **Mutual independence of empirical Brownian increments** along any monotone grid in `(-∞, T]`.
-/
theorem IsEmpiricalBrownianRow.iIndepFun_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} {n : ℕ} {Z : ℕ → Ω → ℝ}
    (h : IsEmpiricalBrownianRow P T n Z) {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht : Monotone t) (htT : t (Fin.last k) ≤ T) :
    ProbabilityTheory.iIndepFun (fun r : Fin k ↦ fun ω ↦
      empiricalBrownianProcess T n Z (t r.succ) ω -
        empiricalBrownianProcess T n Z (t r.castSucc) ω) P := by
  let := h.isProbabilityMeasure
  have hstep := iIndepFun_step_increments h.T_pos h.iIndepFun
    (fun _ hj ↦ h.aemeasurable hj) ht htT
  have hmul := hstep.comp (fun _ x ↦ (Real.sqrt n)⁻¹ * x) (fun _ ↦ by fun_prop)
  refine hmul.congr fun r ↦ ae_of_all _ fun ω ↦ ?_
  dsimp only [Function.comp_apply]
  simp only [empiricalBrownianProcess_eq_mul_empiricalGammaGHProcess, mul_sub]

/-- Canonical infinite-product probability law on `ℕ → ℝ` for `IsEmpiricalBrownianRow`, with i.i.d.
`gaussianReal 0 T.toNNReal` coordinates when `0 < T` and `1 ≤ n`, totalized to `0` otherwise. -/
def canonicalBrownianLaw (T : ℝ) (n : ℕ) : Measure (ℕ → ℝ) :=
  if 0 < T ∧ 1 ≤ n then
    Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 T.toNNReal)
  else 0

theorem canonicalBrownianLaw_def (T : ℝ) (n : ℕ) :
    canonicalBrownianLaw T n =
      if 0 < T ∧ 1 ≤ n then
        Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 T.toNNReal)
      else 0 := by rfl

theorem canonicalBrownianLaw_of_pos {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : 1 ≤ n) :
    canonicalBrownianLaw T n =
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 T.toNNReal) :=
  ite_eq_left ⟨hT, hn⟩

@[simp]
theorem canonicalBrownianLaw_of_not_pos {T : ℝ} {n : ℕ} (h : ¬ (0 < T ∧ 1 ≤ n)) :
    canonicalBrownianLaw T n = 0 := ite_eq_right h

/-- **Canonical empirical Brownian row**: for all `0 < T` and `1 ≤ n`,
`(canonicalBrownianLaw T n, canonicalEmpiricalRow)` satisfies `IsEmpiricalBrownianRow`. -/
theorem isEmpiricalBrownianRow_canonical {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : 1 ≤ n) :
    IsEmpiricalBrownianRow (canonicalBrownianLaw T n) T n canonicalEmpiricalRow := by
  rw [canonicalBrownianLaw_of_pos hT hn]
  refine ⟨inferInstance, hn, hT, ?_, fun j _ ↦ ?_⟩
  · have hall := iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 T.toNNReal)
      (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
    exact hall.precomp (g := fun i : Fin n ↦ i.val + 1)
      fun i₁ i₂ (h : i₁.val + 1 = i₂.val + 1) ↦ Fin.ext (by omega)
  · exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 T.toNNReal) j).hasLaw

/-- Total `ProbabilityMeasure (Fin k → ℝ)` wrapper for the empirical Brownian joint increment
vector `j ↦ Z^{(n)}(t j.succ) - Z^{(n)}(t j.castSucc)`. -/
def empiricalBrownianJointIncrementProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    ProbabilityMeasure (Fin k → ℝ) := by
  classical
  exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
    let := h.2
    (P.map (fun ω (j : Fin k) ↦ empiricalBrownianProcess T n Z (t j.succ) ω -
      empiricalBrownianProcess T n Z (t j.castSucc) ω)).toProbabilityMeasure
  else
    (Measure.dirac 0).toProbabilityMeasure

theorem empiricalBrownianJointIncrementProbMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    empiricalBrownianJointIncrementProbMeasure P T n Z t = by
      classical
      exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
        let := h.2
        (P.map (fun ω (j : Fin k) ↦ empiricalBrownianProcess T n Z (t j.succ) ω -
          empiricalBrownianProcess T n Z (t j.castSucc) ω)).toProbabilityMeasure
      else
        (Measure.dirac 0).toProbabilityMeasure := by
  rfl

/-- Total `ProbabilityMeasure (Fin k → ℝ)` wrapper for the empirical Brownian finite-dimensional
marginal distribution `j ↦ Z^{(n)}(t j.succ)`. -/
def empiricalBrownianFDDProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    ProbabilityMeasure (Fin k → ℝ) := by
  classical
  exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
    let := h.2
    (P.map (fun ω (j : Fin k) ↦ empiricalBrownianProcess T n Z (t j.succ) ω)).toProbabilityMeasure
  else
    (Measure.dirac 0).toProbabilityMeasure

theorem empiricalBrownianFDDProbMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (n : ℕ) (Z : ℕ → Ω → ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) :
    empiricalBrownianFDDProbMeasure P T n Z t = by
      classical
      exact if h : 1 ≤ n ∧ IsProbabilityMeasure P then
        let := h.2
        (P.map (fun ω (j : Fin k) ↦
          empiricalBrownianProcess T n Z (t j.succ) ω)).toProbabilityMeasure
      else
        (Measure.dirac 0).toProbabilityMeasure := by
  rfl

/-- **Joint increment weak convergence for empirical Brownian motion**: for `t 0 = 0`,
`StrictMono t`, and `t (Fin.last k) ≤ T`, the joint increment distribution of
`empiricalBrownianProcess` converges weakly in `ProbabilityMeasure (Fin k → ℝ)` to the product of
centered Gaussian laws `gaussianReal 0 (t j.succ - t j.castSucc).toNNReal`. -/
theorem tendsto_empiricalBrownianJointIncrementProbMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {T : ℝ} {Z : ∀ n, ℕ → Ω n → ℝ} {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalBrownianRow (P n) T n (Z n)) :
    Tendsto (fun n ↦ empiricalBrownianJointIncrementProbMeasure (P n) T n (Z n) t) atTop
      (𝓝 ⟨Measure.pi (fun j : Fin k ↦
        ProbabilityTheory.gaussianReal 0 (t j.succ - t j.castSucc).toNNReal), inferInstance⟩) := by
  have hT : 0 < T := (hrow 1 le_rfl).T_pos
  refine tendsto_pi_of_iIndepFun_tendsto_charFun
    (Δ := fun n j ω ↦ empiricalBrownianProcess T n (Z n) (t j.succ) ω -
      empiricalBrownianProcess T n (Z n) (t j.castSucc) ω)
    (fun n hn ↦ (hrow n hn).isProbabilityMeasure)
    (fun n hn j ↦ ((hrow n hn).hasLaw_increment (ht.monotone (Fin.castSucc_le_succ j))
      ((ht.monotone (Fin.le_last j.succ)).trans htT)).aemeasurable)
    (fun n hn ↦ (hrow n hn).iIndepFun_increments ht.monotone htT)
    (fun n hn ↦ by
      classical
      rw [empiricalBrownianJointIncrementProbMeasure_def,
        dite_eq_left ⟨hn, (hrow n hn).isProbabilityMeasure⟩]
      rfl)
    (fun j u ↦ ?_)
  have hs : 0 ≤ t j.castSucc := ht0 ▸ ht.monotone (Fin.zero_le j.castSucc)
  have hst : t j.castSucc ≤ t j.succ := ht.monotone (Fin.castSucc_le_succ j)
  have hsuccT : t j.succ ≤ T := (ht.monotone (Fin.le_last j.succ)).trans htT
  let φ : ℝ → ℂ := fun v ↦ Complex.exp (-((v : ℂ) * (u : ℂ) ^ 2 / 2))
  have hφ_cont : Continuous φ := by fun_prop
  have hv_lim := (hφ_cont.tendsto (t j.succ - t j.castSucc)).comp
    (tendsto_step_time_diff hT hs (hs.trans hst))
  have htarget : φ (t j.succ - t j.castSucc) =
      charFun (ProbabilityTheory.gaussianReal 0 (t j.succ - t j.castSucc).toNNReal) u := by
    dsimp only [φ]
    rw [charFun_gaussianReal_eq, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  rw [htarget] at hv_lim
  refine hv_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_apply, φ]
  have hlaw := (hrow n hn).hasLaw_increment hst hsuccT
  change _ = charFun ((P n).map (empiricalBrownianProcess T n (Z n) (t j.succ) -
    empiricalBrownianProcess T n (Z n) (t j.castSucc))) u
  rw [hlaw.map_eq, charFun_gaussianReal_eq, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hle_fl : ⌊(n : ℝ) * t j.castSucc / T⌋₊ ≤ ⌊(n : ℝ) * t j.succ / T⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) hT.le)
  congr 1
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hle_fl,
    Real.coe_toNNReal T hT.le]
  push_cast; ring

/-- **Finite-dimensional marginal weak convergence of empirical Brownian motion** to Brownian
motion marginals `(Measure.pi (fun j ↦ gaussianReal 0 (t j.succ - t j.castSucc).toNNReal)).map
cumSumVec`. -/
theorem tendsto_empiricalBrownianFDDProbMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {T : ℝ} {Z : ∀ n, ℕ → Ω n → ℝ} {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalBrownianRow (P n) T n (Z n)) :
    Tendsto (fun n ↦ empiricalBrownianFDDProbMeasure (P n) T n (Z n) t) atTop
      (𝓝 ⟨(Measure.pi (fun j : Fin k ↦
        ProbabilityTheory.gaussianReal 0 (t j.succ - t j.castSucc).toNNReal)).map cumSumVec,
        inferInstance⟩) := by
  have hjoint := tendsto_empiricalBrownianJointIncrementProbMeasure ht0 ht htT hrow
  have hmapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hjoint continuous_cumSumVec
  refine hmapped.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply Subtype.ext
  classical
  change ((empiricalBrownianJointIncrementProbMeasure (P n) T n (Z n) t :
      Measure (Fin k → ℝ))).map cumSumVec =
    (empiricalBrownianFDDProbMeasure (P n) T n (Z n) t : Measure (Fin k → ℝ))
  rw [empiricalBrownianJointIncrementProbMeasure_def, empiricalBrownianFDDProbMeasure_def,
    dite_eq_left ⟨hn, (hrow n hn).isProbabilityMeasure⟩,
    dite_eq_left ⟨hn, (hrow n hn).isProbabilityMeasure⟩]
  change ((P n).map (fun ω (j : Fin k) ↦ empiricalBrownianProcess T n (Z n) (t j.succ) ω -
      empiricalBrownianProcess T n (Z n) (t j.castSucc) ω)).map cumSumVec =
    (P n).map (fun ω (j : Fin k) ↦ empiricalBrownianProcess T n (Z n) (t j.succ) ω)
  have hmeas_inc : AEMeasurable (fun ω (j : Fin k) ↦
      empiricalBrownianProcess T n (Z n) (t j.succ) ω -
        empiricalBrownianProcess T n (Z n) (t j.castSucc) ω) (P n) :=
    aemeasurable_pi_iff.mpr fun j ↦
      ((hrow n hn).hasLaw_increment (ht.monotone (Fin.castSucc_le_succ j))
        ((ht.monotone (Fin.le_last j.succ)).trans htT)).aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable continuous_cumSumVec.measurable.aemeasurable hmeas_inc]
  congr 1; ext ω j
  rw [Function.comp_apply, cumSumVec_sub_eq (fun i ↦ empiricalBrownianProcess T n (Z n) (t i) ω) j,
    ht0, empiricalBrownianProcess_zero, sub_zero]

/-- Unconditional finite-dimensional marginal convergence of empirical Brownian motion on the
canonical product space `canonicalBrownianLaw T n`. -/
theorem tendsto_empiricalBrownianFDDProbMeasure_canonical {T : ℝ} (hT : 0 < T)
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (htT : t (Fin.last k) ≤ T) :
    Tendsto (fun n ↦ empiricalBrownianFDDProbMeasure (canonicalBrownianLaw T n) T n
      canonicalEmpiricalRow t) atTop
      (𝓝 ⟨(Measure.pi (fun j : Fin k ↦
        ProbabilityTheory.gaussianReal 0 (t j.succ - t j.castSucc).toNNReal)).map cumSumVec,
        inferInstance⟩) :=
  tendsto_empiricalBrownianFDDProbMeasure ht0 ht htT fun _ hn ↦
    isEmpiricalBrownianRow_canonical hT hn

end Papers.arxiv_2212_06268

end
