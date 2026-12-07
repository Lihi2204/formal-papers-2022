module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.MeasurableSelectors

import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complementary-Sketching Changepoint Statistics, Algorithms, and Regime Conditions

This module defines the unprimed and primed sketched correlation statistics, the CUSUM signal
profile, Algorithms 1, 1', 2, and 3 (`charcoal` projection, Lasso-BIC, and
Narrowest-Over-Threshold), and the asymptotic regime Conditions 1–3 from Sections 2–3 of Gao and
Wang (`arXiv:2208.06326v2`).

## Main declarations

* `Papers.arxiv_2208_06326.correlStat`, `Papers.arxiv_2208_06326.primedStat`,
  `Papers.arxiv_2208_06326.burnInGrid`, `Papers.arxiv_2208_06326.expectedGramScale`,
  `Papers.arxiv_2208_06326.cusumFactor`,
  `Papers.arxiv_2208_06326.cusumFactor_eq_expectedGramScale_mul_sqrt`: sketched correlation
  vectors, burn-in grid, expected Gram factor `g(t; z)`, and CUSUM profile `γ_t` (`Eq:gamma_t`).
* `Papers.arxiv_2208_06326.singleChangeTest`,
  `Papers.arxiv_2208_06326.singleChangeTestPrime`,
  `Papers.arxiv_2208_06326.charcoalProj`, `Papers.arxiv_2208_06326.charcoalProjPrime`,
  `Papers.arxiv_2208_06326.sampleSplitEstimator`,
  `Papers.arxiv_2208_06326.sampleSplitBurnInEstimator`,
  `Papers.arxiv_2208_06326.lassoObjective`, `Papers.arxiv_2208_06326.bicScore`,
  `Papers.arxiv_2208_06326.charcoalLassoBic`,
  `Papers.arxiv_2208_06326.notSearch`, `Papers.arxiv_2208_06326.narrowestOverThreshold`:
  single- and multiple-changepoint tests and estimators (`eq:test`, Algorithms 1, 1', 2, and 3).
* `Papers.arxiv_2208_06326.IsGaussianDesign`,
  `Papers.arxiv_2208_06326.IsSingleChangepointRegime`,
  `Papers.arxiv_2208_06326.IsMultipleChangepointRegime`,
  `Papers.arxiv_2208_06326.coupledInterval`: Conditions 1, 2, 3 and interval coupling
  (`Eq:IntervalCoupling`).

## Source correspondence

* `cpreg.tex`:
  * Lines 245–297: `correlStat`, `burnInGrid`,
    `singleChangeTest`, `charcoalProj`.
  * Lines 305–321: `lassoObjective`, `IsLassoMinimizer`, `bicScore`,
    `charcoalLassoBic`.
  * Lines 331–356: `notSearch`, `narrowestOverThreshold`.
  * Lines 363–416:
    `IsGaussianDesign`, `IsSingleChangepointRegime`, `primedStat`, `expectedGramScale`,
    `cusumFactor`, `singleChangeTestPrime`, `charcoalProjPrime`.
  * Lines 476–482: `sampleSplitEstimator`,
    `sampleSplitBurnInEstimator`.
  * Lines 516–533:
    `IsMultipleChangepointRegime`, `coupledInterval`.

## Formalization Notes

None in this module (in `Eq:gamma_t` at line 412, `g(t;t)` on the left-hand side is a typographical
slip for `g(t;z)` while the explicit piecewise formula on lines 413–416 is used throughout; in
`Cor:Multiple` at line 533, `\varpi = \tau / 6` is a typographical slip for
`\varpi = \Delta_\tau / 6` matching `Thm:Multiple` at line 502).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Sketched Correlation Statistics and CUSUM Signal Profile -/

/-- Unprimed sketched correlation vector `Q_t = {diag(W_t^\top W_t)}^{-1/2} W_t^\top Z`
(`cpreg.tex:246, 288`). -/
def correlStat {m p : ℕ} (W : Matrix (Fin m) (Fin p) ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦
    (√(∑ k : Fin m, (W k j) ^ 2))⁻¹ * (Wᵀ.toEuclideanLin Z) j

theorem correlStat_def {m p : ℕ} (W : Matrix (Fin m) (Fin p) ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) :
    correlStat W Z =
      WithLp.toLp 2 fun j : Fin p ↦
        (√(∑ k : Fin m, (W k j) ^ 2))⁻¹ * (Wᵀ.toEuclideanLin Z) j := by rfl

@[simp]
theorem correlStat_apply {m p : ℕ} (W : Matrix (Fin m) (Fin p) ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (j : Fin p) :
    correlStat W Z j = (√(∑ k : Fin m, (W k j) ^ 2))⁻¹ * (Wᵀ.toEuclideanLin Z) j := by rfl

/-- Primed sketched correlation vector `Q'_t = √(n / (t (n - t))) W_t^\top Z`
(`cpreg.tex:394`). -/
def primedStat {m p : ℕ} (n : ℕ) (W : Matrix (Fin m) (Fin p) ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) • (Wᵀ.toEuclideanLin Z)

theorem primedStat_def {m p : ℕ} (n : ℕ) (W : Matrix (Fin m) (Fin p) ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    primedStat n W Z t =
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) • (Wᵀ.toEuclideanLin Z) := by rfl

/-- Burn-in candidate grid `{t ∈ {1, …, n - 1} | α n ≤ t ≤ (1 - α) n}` (`cpreg.tex:275, 294`). -/
def burnInGrid (n : ℕ) (α : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun t ↦ α * (n : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 - α) * (n : ℝ)

theorem burnInGrid_def (n : ℕ) (α : ℝ) :
    burnInGrid n α =
      (Finset.Icc 1 (n - 1)).filter fun t : ℕ ↦
        α * (n : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 - α) * (n : ℝ) := by rfl

@[simp]
theorem mem_burnInGrid_iff {n : ℕ} {α : ℝ} {t : ℕ} :
    t ∈ burnInGrid n α ↔
      (1 ≤ t ∧ t ≤ n - 1) ∧ α * (n : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 - α) * (n : ℝ) := by
  simp [burnInGrid]

/-- Unprimed correlation matrix `Q = (Q_t)_{t ∈ burnInGrid n α} ∈ ℝ^{p × |burnInGrid n α|}`
(`cpreg.tex:291`). -/
def correlMatrix {n p m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Matrix (Fin p) (burnInGrid n α) ℝ :=
  Matrix.of fun j t ↦ correlStat (sketchedDesign A X t.1) (sketchedResponse A Y) j

@[simp]
theorem correlMatrix_apply {n p m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (j : Fin p) (t : burnInGrid n α) :
    correlMatrix A X Y α j t = correlStat (sketchedDesign A X t.1) (sketchedResponse A Y) j := by
  rfl

/-- Primed correlation matrix `Q' = (Q'_t)_{t ∈ burnInGrid n α} ∈ ℝ^{p × |burnInGrid n α|}`
(`cpreg.tex:394, 452`). -/
def primedMatrix {n p m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Matrix (Fin p) (burnInGrid n α) ℝ :=
  Matrix.of fun j t ↦ primedStat n (sketchedDesign A X t.1) (sketchedResponse A Y) t.1 j

@[simp]
theorem primedMatrix_apply {n p m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (j : Fin p) (t : burnInGrid n α) :
    primedMatrix A X Y α j t =
      primedStat n (sketchedDesign A X t.1) (sketchedResponse A Y) t.1 j := by rfl

/-- Expected sketched Gram scaling `g(t; z)` from Proposition 1 (`cpreg.tex:379-382`). -/
def expectedGramScale (n p z t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ z then
    4 * (t : ℝ) * ((n : ℝ) - (z : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2
  else if z < t ∧ t ≤ n - 1 then
    4 * (z : ℝ) * ((n : ℝ) - (t : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2
  else 0

theorem expectedGramScale_def (n p z t : ℕ) :
    expectedGramScale n p z t =
      if 1 ≤ t ∧ t ≤ z then
        4 * (t : ℝ) * ((n : ℝ) - (z : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2
      else if z < t ∧ t ≤ n - 1 then
        4 * (z : ℝ) * ((n : ℝ) - (t : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2
      else 0 := by rfl

/-- CUSUM signal profile `γ_t` from `(\ref{Eq:gamma_t})` (`cpreg.tex:412-416`). -/
def cusumFactor (n p z t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ z then
    (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
      √((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ)))) * ((n : ℝ) - (z : ℝ))
  else if z < t ∧ t ≤ n - 1 then
    (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
      √(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ))) * (z : ℝ)
  else 0

theorem cusumFactor_def (n p z t : ℕ) :
    cusumFactor n p z t =
      if 1 ≤ t ∧ t ≤ z then
        (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
          √((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ)))) * ((n : ℝ) - (z : ℝ))
      else if z < t ∧ t ≤ n - 1 then
        (4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
          √(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ))) * (z : ℝ)
      else 0 := by rfl

theorem cusumFactor_eq_expectedGramScale_mul_sqrt {n p z t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n - 1) (hn : 1 < n) :
    cusumFactor n p z t =
      expectedGramScale n p z t * √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
    have hlt : t < n := by omega
    have : (t : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [cusumFactor_def, expectedGramScale_def]
  by_cases htz : t ≤ z
  · simp only [ht1, htz, and_self, ↓reduceIte]
    have hsq : (t : ℝ) * √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) =
        (n : ℝ) * √((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ)))) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    calc 4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ) *
          √((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ)))) * ((n : ℝ) - (z : ℝ))
        = 4 * ((n : ℝ) * √((t : ℝ) / ((n : ℝ) * ((n : ℝ) - (t : ℝ))))) *
            ((n : ℝ) - (z : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 := by field_simp
      _ = 4 * ((t : ℝ) * √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))) *
            ((n : ℝ) - (z : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 := by rw [hsq]
      _ = 4 * (t : ℝ) * ((n : ℝ) - (z : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 *
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) := by ring
  · have hzt : z < t := Nat.lt_of_not_le htz
    simp only [htz, hzt, htn, and_false, and_self, ↓reduceIte]
    have hsq : ((n : ℝ) - (t : ℝ)) * √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) =
        (n : ℝ) * √(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ))) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    calc 4 * ((n : ℝ) - (p : ℝ)) / (n : ℝ) *
          √(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ))) * (z : ℝ)
        = 4 * (z : ℝ) * ((n : ℝ) * √(((n : ℝ) - (t : ℝ)) / ((n : ℝ) * (t : ℝ)))) *
            ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 := by field_simp
      _ = 4 * (z : ℝ) * (((n : ℝ) - (t : ℝ)) * √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))) *
            ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 := by rw [hsq]
      _ = 4 * (z : ℝ) * ((n : ℝ) - (t : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 *
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) := by ring

/-! ### 2. Changepoint Tests and Estimators (Algorithms 1, 1', 2, and 3) -/

private def argmaxListAux (f : ℕ → ℝ) : ℕ → List ℕ → ℕ
  | best, [] => best
  | best, t :: rest => if f best < f t then argmaxListAux f t rest else argmaxListAux f best rest

/-- Deterministic tie-breaking maximizer on a finite set `S : Finset ℕ`, returning the smallest
element of `S` attaining `max_{t ∈ S} f t` (and `0` if `S = ∅`). -/
def argmaxFinset (S : Finset ℕ) (f : ℕ → ℝ) : ℕ :=
  match S.sort (· ≤ ·) with
  | [] => 0
  | t₀ :: rest => argmaxListAux f t₀ rest

theorem argmaxFinset_mem_and_ge {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    argmaxFinset S f ∈ S ∧ ∀ t ∈ S, f t ≤ f (argmaxFinset S f) := by
  have haux : ∀ (L : List ℕ) (best : ℕ),
      argmaxListAux f best L ∈ best :: L ∧
        f best ≤ f (argmaxListAux f best L) ∧
        ∀ t ∈ L, f t ≤ f (argmaxListAux f best L) := by
    intro L
    induction L with
    | nil =>
      intro best
      exact ⟨List.mem_cons_self, le_rfl, fun _ h ↦ nomatch h⟩
    | cons a rest ih =>
      intro best
      simp only [argmaxListAux]
      by_cases hlt : f best < f a
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hmem, hle_a, hrest⟩ := ih a
        refine ⟨List.mem_cons_of_mem _ hmem, hlt.le.trans hle_a, fun t ht ↦ ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht_rest
        · exact hle_a
        · exact hrest t ht_rest
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hmem, hle_b, hrest⟩ := ih best
        refine ⟨?_, hle_b, fun t ht ↦ ?_⟩
        · rcases List.mem_cons.mp hmem with heq | hm_rest
          · rw [heq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm_rest)
        · rcases List.mem_cons.mp ht with rfl | ht_rest
          · exact (not_lt.mp hlt).trans hle_b
          · exact hrest t ht_rest
  unfold argmaxFinset
  cases hsort : S.sort (· ≤ ·) with
  | nil =>
    obtain ⟨x, hx⟩ := hS
    have hx_mem : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
    rw [hsort] at hx_mem
    nomatch hx_mem
  | cons t₀ rest =>
    obtain ⟨hmem, hle0, hrest⟩ := haux rest t₀
    have hmem_sort : argmaxListAux f t₀ rest ∈ S.sort (· ≤ ·) := by rw [hsort]; exact hmem
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp hmem_sort, fun t ht ↦ ?_⟩
    have ht_sort : t ∈ t₀ :: rest := by rw [← hsort]; exact (Finset.mem_sort (· ≤ ·)).mpr ht
    rcases List.mem_cons.mp ht_sort with rfl | ht_rest
    · exact hle0
    · exact hrest t ht_rest

theorem measurable_argmaxFinset {α : Type*} [MeasurableSpace α] (S : Finset ℕ)
    {f : α → ℕ → ℝ} (hf : ∀ t ∈ S, Measurable (fun x ↦ f x t)) :
    Measurable (fun x ↦ argmaxFinset S (f x)) := by
  have haux : ∀ (L : List ℕ), (∀ t ∈ L, Measurable (fun x ↦ f x t)) →
      ∀ (best : ℕ), Measurable (fun x ↦ f x best) →
        Measurable (fun x ↦ argmaxListAux (f x) best L) := by
    intro L
    induction L with
    | nil => intro _ _ _; exact measurable_const
    | cons a rest ih =>
      intro hL best hbest
      have ha : Measurable (fun x ↦ f x a) := hL a List.mem_cons_self
      have hset : MeasurableSet {x : α | f x best < f x a} :=
        measurableSet_lt hbest ha
      exact Measurable.ite hset
        (ih (fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)) a ha)
        (ih (fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)) best hbest)
  unfold argmaxFinset
  cases hsort : S.sort (· ≤ ·) with
  | nil => exact measurable_const
  | cons t₀ rest =>
    have hsub : ∀ t ∈ t₀ :: rest, Measurable (fun x ↦ f x t) := fun t ht ↦ by
      have htS : t ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hsort ▸ ht)
      exact hf t htS
    exact haux rest (fun t ht ↦ hsub t (List.mem_cons_of_mem _ ht)) t₀ (hsub t₀ List.mem_cons_self)

/-- Single-changepoint test `ψ_{α, λ, T}` (`\label{eq:test}`, `cpreg.tex:275, 327`) using the
unprimed correlation vectors `Q_t`. Returns `0` when `n ≤ p` or the burn-in grid is empty. -/
def singleChangeTest {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (α lam T : ℝ) : ℕ :=
  if p < n then
    let A := canonicalSketch X
    let Z := sketchedResponse A Y
    if ∃ t ∈ burnInGrid n α,
        T ≤ ‖EuclideanSpace.softThreshold lam (correlStat (sketchedDesign A X t) Z)‖
    then 1 else 0
  else 0

theorem singleChangeTest_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (α lam T : ℝ) :
    singleChangeTest X Y α lam T =
      if p < n then
        let A := canonicalSketch X
        let Z := sketchedResponse A Y
        if ∃ t ∈ burnInGrid n α,
            T ≤ ‖EuclideanSpace.softThreshold lam (correlStat (sketchedDesign A X t) Z)‖
        then 1 else 0
      else 0 := by rfl

/-- Primed single-changepoint test `ψ'_{α, λ, T}` (`cpreg.tex:275, 394, 444`) analyzed in
Theorem 2 and Corollary 7. -/
def singleChangeTestPrime {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (α lam T : ℝ) : ℕ :=
  if p < n then
    let A := canonicalSketch X
    let Z := sketchedResponse A Y
    if ∃ t ∈ burnInGrid n α,
        T ≤ ‖EuclideanSpace.softThreshold lam (primedStat n (sketchedDesign A X t) Z t)‖
    then 1 else 0
  else 0

theorem singleChangeTestPrime_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (α lam T : ℝ) :
    singleChangeTestPrime X Y α lam T =
      if p < n then
        let A := canonicalSketch X
        let Z := sketchedResponse A Y
        if ∃ t ∈ burnInGrid n α,
            T ≤ ‖EuclideanSpace.softThreshold lam (primedStat n (sketchedDesign A X t) Z t)‖
        then 1 else 0
      else 0 := by rfl

/-- **Algorithm 1 (`charcoalProj`, `cpreg.tex:279-297`)**: returns the
pair `(zHat, Hmax)` using the unprimed correlation vectors `Q_t` (and `(0, 0)` if `n ≤ p` or the
burn-in grid is empty, following `cpreg.tex:327`). -/
def charcoalProj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (lam α : ℝ) : ℕ × ℝ :=
  if p < n then
    if hgrid : (burnInGrid n α).Nonempty then
      let A := canonicalSketch X
      let Z := sketchedResponse A Y
      let Q := correlMatrix A X Y α
      let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q)
      let zHat := argmaxFinset (burnInGrid n α) fun t ↦
        |⟪vHat, correlStat (sketchedDesign A X t) Z⟫_ℝ|
      let Hmax := (burnInGrid n α).sup' hgrid fun t ↦
        ‖EuclideanSpace.softThreshold lam (correlStat (sketchedDesign A X t) Z)‖
      (zHat, Hmax)
    else (0, 0)
  else (0, 0)

theorem charcoalProj_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (lam α : ℝ) :
    charcoalProj X Y lam α =
      if p < n then
        if hgrid : (burnInGrid n α).Nonempty then
          let A := canonicalSketch X
          let Z := sketchedResponse A Y
          let Q := correlMatrix A X Y α
          let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q)
          let zHat := argmaxFinset (burnInGrid n α) fun t ↦
            |⟪vHat, correlStat (sketchedDesign A X t) Z⟫_ℝ|
          let Hmax := (burnInGrid n α).sup' hgrid fun t ↦
            ‖EuclideanSpace.softThreshold lam (correlStat (sketchedDesign A X t) Z)‖
          (zHat, Hmax)
        else (0, 0)
      else (0, 0) := by rfl

/-- **Algorithm 1' (`charcoalProjPrime`, `cpreg.tex:391-396`)**: theoretical variant of Algorithm 1
replacing `Q_t` with `Q'_t = √(n / (t (n - t))) W_t^\top Z`. -/
def charcoalProjPrime {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (lam α : ℝ) : ℕ × ℝ :=
  if p < n then
    if hgrid : (burnInGrid n α).Nonempty then
      let A := canonicalSketch X
      let Z := sketchedResponse A Y
      let Q := primedMatrix A X Y α
      let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q)
      let zHat := argmaxFinset (burnInGrid n α) fun t ↦
        |⟪vHat, primedStat n (sketchedDesign A X t) Z t⟫_ℝ|
      let Hmax := (burnInGrid n α).sup' hgrid fun t ↦
        ‖EuclideanSpace.softThreshold lam (primedStat n (sketchedDesign A X t) Z t)‖
      (zHat, Hmax)
    else (0, 0)
  else (0, 0)

theorem charcoalProjPrime_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (lam α : ℝ) :
    charcoalProjPrime X Y lam α =
      if p < n then
        if hgrid : (burnInGrid n α).Nonempty then
          let A := canonicalSketch X
          let Z := sketchedResponse A Y
          let Q := primedMatrix A X Y α
          let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q)
          let zHat := argmaxFinset (burnInGrid n α) fun t ↦
            |⟪vHat, primedStat n (sketchedDesign A X t) Z t⟫_ℝ|
          let Hmax := (burnInGrid n α).sup' hgrid fun t ↦
            ‖EuclideanSpace.softThreshold lam (primedStat n (sketchedDesign A X t) Z t)‖
          (zHat, Hmax)
        else (0, 0)
      else (0, 0) := by rfl

/-- Sample-split single-changepoint estimator `argmax_{t ∈ [n-1]} |vHat^\top Q'_t|` of Theorem 5
(`\label{Thm:LocalisationRate3}`, `cpreg.tex:478`), computing `vHat` on `(X_aux, Y_aux)` and
maximizing over `[1, n - 1]` on `(X, Y)`. -/
def sampleSplitEstimator {n p : ℕ} (X X_aux : Matrix (Fin n) (Fin p) ℝ)
    (Y Y_aux : EuclideanSpace ℝ (Fin n)) (lam α : ℝ) : ℕ :=
  if p < n ∧ 1 < n then
    let A_aux := canonicalSketch X_aux
    let Q_aux := primedMatrix A_aux X_aux Y_aux α
    let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q_aux)
    let A := canonicalSketch X
    let Z := sketchedResponse A Y
    argmaxFinset (Finset.Icc 1 (n - 1)) fun t ↦
      |⟪vHat, primedStat n (sketchedDesign A X t) Z t⟫_ℝ|
  else 0

theorem sampleSplitEstimator_def {n p : ℕ} (X X_aux : Matrix (Fin n) (Fin p) ℝ)
    (Y Y_aux : EuclideanSpace ℝ (Fin n)) (lam α : ℝ) :
    sampleSplitEstimator X X_aux Y Y_aux lam α =
      if p < n ∧ 1 < n then
        let A_aux := canonicalSketch X_aux
        let Q_aux := primedMatrix A_aux X_aux Y_aux α
        let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q_aux)
        let A := canonicalSketch X
        let Z := sketchedResponse A Y
        argmaxFinset (Finset.Icc 1 (n - 1)) fun t ↦
          |⟪vHat, primedStat n (sketchedDesign A X t) Z t⟫_ℝ|
      else 0 := by rfl

/-- Burn-in sample-split single-changepoint estimator `ẑ_{α, λ} = argmax_{t ∈ burnInGrid n α}
|vHat^\top Q'_t|` (`cpreg.tex:533, 1100-1128`). -/
def sampleSplitBurnInEstimator {n p : ℕ} (X X_aux : Matrix (Fin n) (Fin p) ℝ)
    (Y Y_aux : EuclideanSpace ℝ (Fin n)) (lam α : ℝ) : ℕ :=
  if p < n ∧ (burnInGrid n α).Nonempty then
    let A_aux := canonicalSketch X_aux
    let Q_aux := primedMatrix A_aux X_aux Y_aux α
    let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q_aux)
    let A := canonicalSketch X
    let Z := sketchedResponse A Y
    argmaxFinset (burnInGrid n α) fun t ↦
      |⟪vHat, primedStat n (sketchedDesign A X t) Z t⟫_ℝ|
  else 0

theorem sampleSplitBurnInEstimator_def {n p : ℕ} (X X_aux : Matrix (Fin n) (Fin p) ℝ)
    (Y Y_aux : EuclideanSpace ℝ (Fin n)) (lam α : ℝ) :
    sampleSplitBurnInEstimator X X_aux Y Y_aux lam α =
      if p < n ∧ (burnInGrid n α).Nonempty then
        let A_aux := canonicalSketch X_aux
        let Q_aux := primedMatrix A_aux X_aux Y_aux α
        let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam Q_aux)
        let A := canonicalSketch X
        let Z := sketchedResponse A Y
        argmaxFinset (burnInGrid n α) fun t ↦
          |⟪vHat, primedStat n (sketchedDesign A X t) Z t⟫_ℝ|
      else 0 := by rfl

/-- Sketched Lasso objective `(2 m)⁻¹ ‖Z - W_t v‖_2^2 + λ_t ‖v‖_1` in Step 4 of Algorithm 2
(`\label{alg:step:glmnet}`, `cpreg.tex:313`). -/
def lassoObjective {m p : ℕ} (Z : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin p) ℝ)
    (lam : ℝ) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (2 * (m : ℝ))) * ‖Z - W.toEuclideanLin v‖ ^ 2 + lam * ∑ j : Fin p, |v j|

theorem lassoObjective_def {m p : ℕ} (Z : EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    lassoObjective Z W lam v =
      (1 / (2 * (m : ℝ))) * ‖Z - W.toEuclideanLin v‖ ^ 2 + lam * ∑ j : Fin p, |v j| := by rfl

/-- Predicate characterizing a global minimizer `θHat_t` of `lassoObjective Z W lam`. -/
def IsLassoMinimizer {m p : ℕ} (Z : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin p) ℝ)
    (lam : ℝ) (θHat : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin p), lassoObjective Z W lam θHat ≤ lassoObjective Z W lam v

@[simp]
theorem isLassoMinimizer_iff {m p : ℕ} {Z : EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin m) (Fin p) ℝ} {lam : ℝ} {θHat : EuclideanSpace ℝ (Fin p)} :
    IsLassoMinimizer Z W lam θHat ↔
      ∀ v : EuclideanSpace ℝ (Fin p), lassoObjective Z W lam θHat ≤ lassoObjective Z W lam v := by
  rfl

/-- Bayesian Information Criterion score `H_t = -(‖Z - W_t θHat_t‖_2^2 + ‖θHat_t‖_0 log m)` in
Step 5 of Algorithm 2 (`\label{alg:step:bic}`, `cpreg.tex:316`). -/
def bicScore {m p : ℕ} (Z : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin p) ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  -(‖Z - W.toEuclideanLin θHat‖ ^ 2 + (l0Norm θHat : ℝ) * Real.log (m : ℝ))

theorem bicScore_def {m p : ℕ} (Z : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin p) ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) :
    bicScore Z W θHat =
      -(‖Z - W.toEuclideanLin θHat‖ ^ 2 + (l0Norm θHat : ℝ) * Real.log (m : ℝ)) := by rfl

/-- **Algorithm 2 (`charcoalLassoBic`, `cpreg.tex:305-321`)**: selects
`t ∈ burnInGrid n α` maximizing `bicScore Z W_t (θHat t)` given a family of Lasso solutions
`θHat`. -/
def charcoalLassoBic {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (θHat : ℕ → EuclideanSpace ℝ (Fin p)) : ℕ :=
  if p < n ∧ (burnInGrid n α).Nonempty then
    let A := canonicalSketch X
    let Z := sketchedResponse A Y
    argmaxFinset (burnInGrid n α) fun t ↦ bicScore Z (sketchedDesign A X t) (θHat t)
  else 0

theorem charcoalLassoBic_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (α : ℝ) (θHat : ℕ → EuclideanSpace ℝ (Fin p)) :
    charcoalLassoBic X Y α θHat =
      if p < n ∧ (burnInGrid n α).Nonempty then
        let A := canonicalSketch X
        let Z := sketchedResponse A Y
        argmaxFinset (burnInGrid n α) fun t ↦ bicScore Z (sketchedDesign A X t) (θHat t)
      else 0 := by rfl

/-! ### 3. Narrowest-Over-Threshold Multiple-Changepoint Algorithm (Algorithm 3) -/

/-- Rejecting candidate interval indices `ℛ^{(s,e]} = {m | s ≤ s_m < e_m ≤ e ∧ ψ_m = 1}` in Line 5
of Algorithm 3 (`\label{Line5}`, `cpreg.tex:346`). -/
def notRejectSet {M : ℕ} (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ)
    (s e : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦
    s ≤ (intervals m).1 ∧ (intervals m).1 < (intervals m).2 ∧ (intervals m).2 ≤ e ∧
      psiOnTrimmed m = 1

theorem notRejectSet_def {M : ℕ} (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ)
    (s e : ℕ) :
    notRejectSet intervals psiOnTrimmed s e =
      Finset.univ.filter fun m ↦
        s ≤ (intervals m).1 ∧ (intervals m).1 < (intervals m).2 ∧ (intervals m).2 ≤ e ∧
          psiOnTrimmed m = 1 := by rfl

@[simp]
theorem mem_notRejectSet_iff {M : ℕ} {intervals : Fin M → ℕ × ℕ} {psiOnTrimmed : Fin M → ℕ}
    {s e : ℕ} {m : Fin M} :
    m ∈ notRejectSet intervals psiOnTrimmed s e ↔
      s ≤ (intervals m).1 ∧ (intervals m).1 < (intervals m).2 ∧ (intervals m).2 ≤ e ∧
        psiOnTrimmed m = 1 := by
  simp [notRejectSet]

private def selectNarrowestAux {M : ℕ} (intervals : Fin M → ℕ × ℕ) :
    Fin M → List (Fin M) → Fin M
  | best, [] => best
  | best, m :: rest =>
    if (intervals m).2 - (intervals m).1 < (intervals best).2 - (intervals best).1 then
      selectNarrowestAux intervals m rest
    else
      selectNarrowestAux intervals best rest

/-- Deterministic tie-breaking selector `m_0 ∈ argmin_{m ∈ R} (e_m - s_m)` in Line 7 of
Algorithm 3 (`\label{Line7}`, `cpreg.tex:348`). -/
def selectNarrowest {M : ℕ} (intervals : Fin M → ℕ × ℕ) (R : Finset (Fin M))
    (hR : R.Nonempty) : Fin M :=
  match R.sort (· ≤ ·) with
  | [] => hR.choose
  | m₀ :: rest => selectNarrowestAux intervals m₀ rest

theorem selectNarrowest_mem_and_le {M : ℕ} (intervals : Fin M → ℕ × ℕ) (R : Finset (Fin M))
    (hR : R.Nonempty) :
    selectNarrowest intervals R hR ∈ R ∧
      ∀ m ∈ R, (intervals (selectNarrowest intervals R hR)).2 -
        (intervals (selectNarrowest intervals R hR)).1 ≤ (intervals m).2 - (intervals m).1 := by
  let width : Fin M → ℕ := fun m ↦ (intervals m).2 - (intervals m).1
  have haux : ∀ (L : List (Fin M)) (best : Fin M),
      selectNarrowestAux intervals best L ∈ best :: L ∧
        width (selectNarrowestAux intervals best L) ≤ width best ∧
        ∀ m ∈ L, width (selectNarrowestAux intervals best L) ≤ width m := by
    intro L
    induction L with
    | nil => intro best; exact ⟨List.mem_cons_self, le_rfl, fun _ h ↦ nomatch h⟩
    | cons a rest ih =>
      intro best
      simp only [selectNarrowestAux]
      by_cases hlt : width a < width best
      · simp only [show (intervals a).2 - (intervals a).1 < (intervals best).2 - (intervals best).1
            from hlt, ↓reduceIte]
        obtain ⟨hmem, hle_a, hrest⟩ := ih a
        refine ⟨List.mem_cons_of_mem _ hmem, hle_a.trans hlt.le, fun m hm ↦ ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm_rest
        · exact hle_a
        · exact hrest m hm_rest
      · simp only [show ¬ ((intervals a).2 - (intervals a).1 <
            (intervals best).2 - (intervals best).1) from hlt, ↓reduceIte]
        obtain ⟨hmem, hle_b, hrest⟩ := ih best
        refine ⟨?_, hle_b, fun m hm ↦ ?_⟩
        · rcases List.mem_cons.mp hmem with heq | hm_rest
          · rw [heq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm_rest)
        · rcases List.mem_cons.mp hm with rfl | hm_rest
          · exact hle_b.trans (not_lt.mp hlt)
          · exact hrest m hm_rest
  unfold selectNarrowest
  cases hsort : R.sort (· ≤ ·) with
  | nil =>
    obtain ⟨x, hx⟩ := hR
    have hx_mem := (Finset.mem_sort (· ≤ ·)).mpr hx
    rw [hsort] at hx_mem
    nomatch hx_mem
  | cons m₀ rest =>
    simp only
    obtain ⟨hmem, hle0, hrest⟩ := haux rest m₀
    have hmem_sort : selectNarrowestAux intervals m₀ rest ∈ R.sort (· ≤ ·) := by
      rw [hsort]; exact hmem
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp hmem_sort, fun m hm ↦ ?_⟩
    have hm_sort : m ∈ m₀ :: rest := by rw [← hsort]; exact (Finset.mem_sort (· ≤ ·)).mpr hm
    rcases List.mem_cons.mp hm_sort with rfl | hm_rest
    · exact hle0
    · exact hrest m hm_rest

/-- Recursive Narrowest-Over-Threshold search `NOT(s, e)` (`\label{Algo:Multiple}`,
`cpreg.tex:341-353`). Terminates unconditionally when `b ∉ (s, e)` so that the recursion on
`(s, b)` and `(b, e)` is well-founded on `e - s` (on the high-probability event of Theorem 6,
every selected split `b` satisfies `s < b < e`). -/
def notSearch {M : ℕ} (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ)
    (zHatOnInterval : Fin M → ℕ) (s e : ℕ) : Finset ℕ :=
  let R := notRejectSet intervals psiOnTrimmed s e
  if hR : R.Nonempty then
    let m₀ := selectNarrowest intervals R hR
    let b := (intervals m₀).1 + zHatOnInterval m₀
    if _hb : s < b ∧ b < e then
      insert b (notSearch intervals psiOnTrimmed zHatOnInterval s b ∪
        notSearch intervals psiOnTrimmed zHatOnInterval b e)
    else
      {b}
  else
    ∅
termination_by e - s
decreasing_by
  · dsimp only [R, m₀, b] at *; omega
  · dsimp only [R, m₀, b] at *; omega

theorem notSearch_eq {M : ℕ} (intervals : Fin M → ℕ × ℕ) (psiOnTrimmed : Fin M → ℕ)
    (zHatOnInterval : Fin M → ℕ) (s e : ℕ) :
    notSearch intervals psiOnTrimmed zHatOnInterval s e =
      let R := notRejectSet intervals psiOnTrimmed s e
      if hR : R.Nonempty then
        let m₀ := selectNarrowest intervals R hR
        let b := (intervals m₀).1 + zHatOnInterval m₀
        if s < b ∧ b < e then
          insert b (notSearch intervals psiOnTrimmed zHatOnInterval s b ∪
            notSearch intervals psiOnTrimmed zHatOnInterval b e)
        else
          {b}
      else
        ∅ := by
  rw [notSearch]
  dsimp only
  split_ifs <;> rfl

/-- Sorted output `ẑ_1 < ⋯ < ẑ_{ν̂}` of **Algorithm 3 (`narrowestOverThreshold`,
`cpreg.tex:331-356`)** invoked on `(0, n)`. -/
def narrowestOverThreshold {M : ℕ} (n : ℕ) (intervals : Fin M → ℕ × ℕ)
    (psiOnTrimmed : Fin M → ℕ) (zHatOnInterval : Fin M → ℕ) : List ℕ :=
  (notSearch intervals psiOnTrimmed zHatOnInterval 0 n).sort (· ≤ ·)

theorem narrowestOverThreshold_def {M : ℕ} (n : ℕ) (intervals : Fin M → ℕ × ℕ)
    (psiOnTrimmed : Fin M → ℕ) (zHatOnInterval : Fin M → ℕ) :
    narrowestOverThreshold n intervals psiOnTrimmed zHatOnInterval =
      (notSearch intervals psiOnTrimmed zHatOnInterval 0 n).sort (· ≤ ·) := by rfl

/-- Integer interval endpoints `(⌊s + n ϖ⌋₊, ⌊e - n ϖ⌋₊)` representing the `1`-indexed observations
`t ∈ {1, …, n}` satisfying `t ∈ (s + n ϖ, e - n ϖ]` (`cpreg.tex:210, 346, 492`). -/
def trimmedEndpoints (n : ℕ) (ϖ : ℝ) (s e : ℕ) : ℕ × ℕ :=
  if (s : ℝ) + (n : ℝ) * ϖ ≤ (e : ℝ) - (n : ℝ) * ϖ ∧ 0 ≤ (s : ℝ) + (n : ℝ) * ϖ then
    (Nat.floor ((s : ℝ) + (n : ℝ) * ϖ), Nat.floor ((e : ℝ) - (n : ℝ) * ϖ))
  else
    (0, 0)

theorem trimmedEndpoints_def (n : ℕ) (ϖ : ℝ) (s e : ℕ) :
    trimmedEndpoints n ϖ s e =
      if (s : ℝ) + (n : ℝ) * ϖ ≤ (e : ℝ) - (n : ℝ) * ϖ ∧ 0 ≤ (s : ℝ) + (n : ℝ) * ϖ then
        (Nat.floor ((s : ℝ) + (n : ℝ) * ϖ), Nat.floor ((e : ℝ) - (n : ℝ) * ϖ))
      else
        (0, 0) := by rfl

/-- Row submatrix `X_{(a, b]} ∈ ℝ^{(b - a) × p}` on `0`-based rows `a ≤ i < b` (for `b ≤ n`). -/
def sliceDesign {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) (hb : b ≤ n) :
    Matrix (Fin (b - a)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ X ⟨a + i.val, by omega⟩ j

@[simp]
theorem sliceDesign_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) (hb : b ≤ n)
    (i : Fin (b - a)) (j : Fin p) :
    sliceDesign X a b hb i j = X ⟨a + i.val, by omega⟩ j := by rfl

/-- Subvector `Y_{(a, b]} ∈ ℝ^{b - a}` on `0`-based indices `a ≤ i < b` (for `b ≤ n`). -/
def sliceResponse {n : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (a b : ℕ) (hb : b ≤ n) :
    EuclideanSpace ℝ (Fin (b - a)) :=
  WithLp.toLp 2 fun i : Fin (b - a) ↦ Y ⟨a + i.val, by omega⟩

@[simp]
theorem sliceResponse_apply {n : ℕ} (Y : EuclideanSpace ℝ (Fin n)) (a b : ℕ) (hb : b ≤ n)
    (i : Fin (b - a)) :
    sliceResponse Y a b hb i = Y ⟨a + i.val, by omega⟩ := by rfl

/-! ### 4. Statistical Regime Conditions and Interval Coupling -/

/-- **Condition 1 (`\label{cond:design}`, `cpreg.tex:363-366`)**: all entries of `X ∈ ℝ^{n × p}` are
independent standard Gaussian random variables (`HasLaw X (stdGaussianMatrix n p)`). -/
def IsGaussianDesign {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (μ : Measure Ω) : Prop :=
  HasLaw X (stdGaussianMatrix n p) μ

@[simp]
theorem isGaussianDesign_iff {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {μ : Measure Ω} :
    IsGaussianDesign X μ ↔ HasLaw X (stdGaussianMatrix n p) μ := by rfl

/-- **Condition 2 (`\label{cond:regime}`, `cpreg.tex:367-370`)** indexed along `p → ∞`:
`n(p) > p`, `z(p)/n(p) → τ ∈ (0, 1)`, and `(n(p) - p)/n(p) → η ∈ (0, 1)` (with `min(z, n, p) → ∞`
automatically implied since `p → ∞`, `n(p) > p`, and `z(p)/n(p) → τ > 0`). -/
def IsSingleChangepointRegime (n z : ℕ → ℕ) (τ η : ℝ) : Prop :=
  0 < τ ∧ τ < 1 ∧ 0 < η ∧ η < 1 ∧
    (∀ᶠ p in atTop, p < n p ∧ 0 < z p ∧ z p < n p) ∧
    Tendsto (fun p : ℕ ↦ (z p : ℝ) / (n p : ℝ)) atTop (𝓝 τ) ∧
    Tendsto (fun p : ℕ ↦ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ)) atTop (𝓝 η)

theorem isSingleChangepointRegime_iff {n z : ℕ → ℕ} {τ η : ℝ} :
    IsSingleChangepointRegime n z τ η ↔
      0 < τ ∧ τ < 1 ∧ 0 < η ∧ η < 1 ∧
        (∀ᶠ p in atTop, p < n p ∧ 0 < z p ∧ z p < n p) ∧
        Tendsto (fun p : ℕ ↦ (z p : ℝ) / (n p : ℝ)) atTop (𝓝 τ) ∧
        Tendsto (fun p : ℕ ↦ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ)) atTop (𝓝 η) := by rfl

/-- **Condition 3 (`\label{cond:regime-M}`, `cpreg.tex:516-519`)** indexed along `p → ∞`:
`n(p) > p`, `(n(p) - p)/n(p) → η ∈ (0, 1)`, `0 = z_0 < z_1 < ⋯ < z_ν < z_{ν+1} = n(p)`,
`z_i(p) - z_{i-1}(p) > n(p) Δτ`, and `z_i(p) / n(p) → τ_i`. -/
def IsMultipleChangepointRegime {ν : ℕ} (n : ℕ → ℕ) (z : ℕ → Fin (ν + 2) → ℕ)
    (τ : Fin (ν + 2) → ℝ) (η Δτ : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧ 0 < Δτ ∧
    (∀ᶠ p in atTop, p < n p ∧ IsChangepointGrid (n p) (z p) ∧
      ∀ r : Fin (ν + 1),
        (n p : ℝ) * Δτ < ((z p r.succ : ℝ) - (z p r.castSucc : ℝ))) ∧
    Tendsto (fun p : ℕ ↦ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ)) atTop (𝓝 η) ∧
    ∀ i : Fin (ν + 2), Tendsto (fun p : ℕ ↦ (z p i : ℝ) / (n p : ℝ)) atTop (𝓝 (τ i))

theorem isMultipleChangepointRegime_iff {ν : ℕ} {n : ℕ → ℕ} {z : ℕ → Fin (ν + 2) → ℕ}
    {τ : Fin (ν + 2) → ℝ} {η Δτ : ℝ} :
    IsMultipleChangepointRegime n z τ η Δτ ↔
      0 < η ∧ η < 1 ∧ 0 < Δτ ∧
        (∀ᶠ p in atTop, p < n p ∧ IsChangepointGrid (n p) (z p) ∧
          ∀ r : Fin (ν + 1),
            (n p : ℝ) * Δτ < ((z p r.succ : ℝ) - (z p r.castSucc : ℝ))) ∧
        Tendsto (fun p : ℕ ↦ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ)) atTop (𝓝 η) ∧
        ∀ i : Fin (ν + 2), Tendsto (fun p : ℕ ↦ (z p i : ℝ) / (n p : ℝ)) atTop (𝓝 (τ i)) := by rfl

/-- Coupled discrete interval `(⌊n s̃⌋₊, ⌈n ẽ⌉₊)` from `(\ref{Eq:IntervalCoupling})`
(`cpreg.tex:522-527`). -/
def coupledInterval (n : ℕ) (se : ℝ × ℝ) : ℕ × ℕ :=
  (Nat.floor ((n : ℝ) * se.1), Nat.ceil ((n : ℝ) * se.2))

theorem coupledInterval_def (n : ℕ) (se : ℝ × ℝ) :
    coupledInterval n se = (Nat.floor ((n : ℝ) * se.1), Nat.ceil ((n : ℝ) * se.2)) := by rfl

@[simp]
theorem coupledInterval_fst (n : ℕ) (se : ℝ × ℝ) :
    (coupledInterval n se).1 = Nat.floor ((n : ℝ) * se.1) := by rfl

@[simp]
theorem coupledInterval_snd (n : ℕ) (se : ℝ × ℝ) :
    (coupledInterval n se).2 = Nat.ceil ((n : ℝ) * se.2) := by rfl

end Papers.arxiv_2208_06326

end
