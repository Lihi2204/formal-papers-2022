module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2203_10405.Defs

/-!
# Appendix: Fourth Cumulants and Independent Bivariate Arrangements (`arXiv:2203.10405v1`)

This module formalizes the Appendix (`testing.tex:510-543`) and the lag-product fourth-cumulant
and covariance calculations used in the proof of Theorem 1 (`testing.tex:165-171`) of
Andrey Sarantsev, *"IID Time Series Testing"* (`arXiv:2203.10405v1`):

1. **Centered Random Variable Properties**:
   * `integral_centeredRV`, `memLp_centeredRV`, `integral_centeredRV_mul_eq_cov`, and
     `indepFun_centeredRV_pair`.
2. **Permutation Invariance and Lemma 9** (`\label{lemma:cumulant}`, `testing.tex:521-534`):
   * `fourCumulant_perm`: full $S_4$ permutation invariance of the fourth cumulant.
   * `fourCumulant_eq_zero_of_indepFun_pair` and
     `fourCumulant_eq_zero_of_canArrangeIntoIndepBivariate`: if four random variables in $L^4(P)$
     can be arranged into two independent bivariate random vectors, their fourth cumulant vanishes.
3. **Lemma 10 and Shifted-Lag Fourth Cumulants / Covariances** (`\label{lemma:independent}`,
   `testing.tex:536-543`, and `\label{eq:four}`, `testing.tex:165-171`):
   * `disjoint_shifted_lags_of_ne`, `disjoint_shifted_lags_of_eq`, and
     `exists_perm_fin4_disjoint_shifted_lags`: the two-case index-disjointness decomposition of
     $\{t, t + k, t + v, t + v + k'\}$ for $k, k' \ge 1$.
   * `canArrangeIntoIndepBivariate_shifted_lags_int` and
     `canArrangeIntoIndepBivariate_shifted_lags`: Lemma 10 (`\label{lemma:independent}`).
   * `fourCumulant_shifted_lags_eq_zero`, `integral_centeredRV_lag_four_prod_eq`, and
     `cov_centeredRV_lag_prod_eq`: vanishing of the fourth cumulant of shifted-lag test
     functions and the exact covariance formula $\delta_{t, s} \delta_{k, k'} Q(f_i, f_{i'})
     Q(f_j, f_{j'})$ in Theorem 1's proof.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_10405

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Properties of Centered Random Variables -/

/-- The expectation of a centered random variable $Y' = Y - \mathbb{E}[Y]$ under a probability
measure is zero (`testing.tex:517`). -/
lemma integral_centeredRV [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∫ ω, centeredRV Y P ω ∂P = 0 := by
  simp only [centeredRV_apply]
  rw [integral_sub hY (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Centering preserves membership in $L^p(P)$ under a probability measure. -/
lemma memLp_centeredRV [IsProbabilityMeasure P] {Y : Ω → ℝ} {p : ℝ≥0∞} (hY : MemLp Y p P) :
    MemLp (centeredRV Y P) p P := by
  rw [centeredRV_def]
  exact hY.sub (memLp_const _)

/-- Centering preserves integrability under a probability measure. -/
lemma integrable_centeredRV [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) :
    Integrable (centeredRV Y P) P := by
  rw [centeredRV_def]
  exact hY.sub (integrable_const _)

/-- The expectation of the product of two centered random variables in $L^2(P)$ equals their
covariance (`testing.tex:515-517`). -/
lemma integral_centeredRV_mul_eq_cov [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    ∫ ω, centeredRV Y P ω * centeredRV Z P ω ∂P = cov[Y, Z; P] := by
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hZi : Integrable Z P := hZ.integrable one_le_two
  have hcov : cov[centeredRV Y P, centeredRV Z P; P] = cov[Y, Z; P] := by
    rw [centeredRV_def Y P, centeredRV_def Z P,
      covariance_sub_const_left hYi, covariance_sub_const_right hZi]
  rw [← hcov, covariance_eq_sub (memLp_centeredRV hY) (memLp_centeredRV hZ),
    integral_centeredRV hYi, zero_mul, sub_zero]
  rfl

/-- If $(X, Y)$ is independent of $(Z, W)$, then the centered bivariate vector $(X', Y')$ is
independent of $(Z', W')$ (`testing.tex:527`). -/
lemma indepFun_centeredRV_pair {X Y Z W : Ω → ℝ}
    (h : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Z ω, W ω)) P) :
    IndepFun (fun ω ↦ (centeredRV X P ω, centeredRV Y P ω))
      (fun ω ↦ (centeredRV Z P ω, centeredRV W P ω)) P := by
  have hφ₁ : Measurable (fun p : ℝ × ℝ ↦ (p.1 - ∫ ω', X ω' ∂P, p.2 - ∫ ω', Y ω' ∂P)) :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)
  have hφ₂ : Measurable (fun p : ℝ × ℝ ↦ (p.1 - ∫ ω', Z ω' ∂P, p.2 - ∫ ω', W ω' ∂P)) :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)
  simpa only [Function.comp_def, centeredRV_apply] using h.comp hφ₁ hφ₂

/-! ### 2. Permutation Invariance and Lemma 9 (`\label{lemma:cumulant}`) -/

private lemma integral_centeredRV_mul_comm (A B : Ω → ℝ) (P : Measure Ω) :
    (∫ ω, centeredRV A P ω * centeredRV B P ω ∂P) =
      ∫ ω, centeredRV B P ω * centeredRV A P ω ∂P := by
  congr 1; ext ω; ring

private lemma fourCumulant_swap_01 (A B C D : Ω → ℝ) (P : Measure Ω) :
    fourCumulant B A C D P = fourCumulant A B C D P := by
  rw [fourCumulant_def, fourCumulant_def]
  have h4 : (∫ ω, centeredRV B P ω * centeredRV A P ω * centeredRV C P ω * centeredRV D P ω ∂P) =
      ∫ ω, centeredRV A P ω * centeredRV B P ω * centeredRV C P ω * centeredRV D P ω ∂P := by
    congr 1; ext ω; ring
  rw [h4, integral_centeredRV_mul_comm B A P]
  ring

private lemma fourCumulant_swap_12 (A B C D : Ω → ℝ) (P : Measure Ω) :
    fourCumulant A C B D P = fourCumulant A B C D P := by
  rw [fourCumulant_def, fourCumulant_def]
  have h4 : (∫ ω, centeredRV A P ω * centeredRV C P ω * centeredRV B P ω * centeredRV D P ω ∂P) =
      ∫ ω, centeredRV A P ω * centeredRV B P ω * centeredRV C P ω * centeredRV D P ω ∂P := by
    congr 1; ext ω; ring
  rw [h4, integral_centeredRV_mul_comm C B P]
  ring

private lemma fourCumulant_swap_23 (A B C D : Ω → ℝ) (P : Measure Ω) :
    fourCumulant A B D C P = fourCumulant A B C D P := by
  rw [fourCumulant_def, fourCumulant_def]
  have h4 : (∫ ω, centeredRV A P ω * centeredRV B P ω * centeredRV D P ω * centeredRV C P ω ∂P) =
      ∫ ω, centeredRV A P ω * centeredRV B P ω * centeredRV C P ω * centeredRV D P ω ∂P := by
    congr 1; ext ω; ring
  rw [h4, integral_centeredRV_mul_comm D C P]
  ring

private lemma fourCumulant_comp_swap (V : Fin 4 → Ω → ℝ) (P : Measure Ω) (x y : Fin 4) :
    fourCumulant (V (Equiv.swap x y 0)) (V (Equiv.swap x y 1))
      (V (Equiv.swap x y 2)) (V (Equiv.swap x y 3)) P =
      fourCumulant (V 0) (V 1) (V 2) (V 3) P := by
  fin_cases x <;> fin_cases y
  · rfl
  · exact fourCumulant_swap_01 (V 0) (V 1) (V 2) (V 3) P
  · change fourCumulant (V 2) (V 1) (V 0) (V 3) P = fourCumulant (V 0) (V 1) (V 2) (V 3) P
    rw [fourCumulant_swap_01, fourCumulant_swap_12, fourCumulant_swap_01]
  · change fourCumulant (V 3) (V 1) (V 2) (V 0) P = fourCumulant (V 0) (V 1) (V 2) (V 3) P
    rw [fourCumulant_swap_01, fourCumulant_swap_12, fourCumulant_swap_23,
      fourCumulant_swap_12, fourCumulant_swap_01]
  · exact fourCumulant_swap_01 (V 0) (V 1) (V 2) (V 3) P
  · rfl
  · exact fourCumulant_swap_12 (V 0) (V 1) (V 2) (V 3) P
  · change fourCumulant (V 0) (V 3) (V 2) (V 1) P = fourCumulant (V 0) (V 1) (V 2) (V 3) P
    rw [fourCumulant_swap_12, fourCumulant_swap_23, fourCumulant_swap_12]
  · change fourCumulant (V 2) (V 1) (V 0) (V 3) P = fourCumulant (V 0) (V 1) (V 2) (V 3) P
    rw [fourCumulant_swap_01, fourCumulant_swap_12, fourCumulant_swap_01]
  · exact fourCumulant_swap_12 (V 0) (V 1) (V 2) (V 3) P
  · rfl
  · exact fourCumulant_swap_23 (V 0) (V 1) (V 2) (V 3) P
  · change fourCumulant (V 3) (V 1) (V 2) (V 0) P = fourCumulant (V 0) (V 1) (V 2) (V 3) P
    rw [fourCumulant_swap_01, fourCumulant_swap_12, fourCumulant_swap_23,
      fourCumulant_swap_12, fourCumulant_swap_01]
  · change fourCumulant (V 0) (V 3) (V 2) (V 1) P = fourCumulant (V 0) (V 1) (V 2) (V 3) P
    rw [fourCumulant_swap_12, fourCumulant_swap_23, fourCumulant_swap_12]
  · exact fourCumulant_swap_23 (V 0) (V 1) (V 2) (V 3) P
  · rfl

/-- The fourth cumulant `fourCumulant` is invariant under arbitrary permutations of its four
arguments (`testing.tex:513-527`). -/
theorem fourCumulant_perm (V : Fin 4 → Ω → ℝ) (P : Measure Ω) (ρ : Equiv.Perm (Fin 4)) :
    fourCumulant (V (ρ 0)) (V (ρ 1)) (V (ρ 2)) (V (ρ 3)) P =
      fourCumulant (V 0) (V 1) (V 2) (V 3) P := by
  induction ρ using Equiv.Perm.swap_induction_on' generalizing V with
  | one => rfl
  | mul_swap σ x y _ hσ =>
    have hcomp := fourCumulant_comp_swap (fun i ↦ V (σ i)) P x y
    simpa only [Equiv.Perm.mul_apply] using hcomp.trans (hσ V)

/-- Base case of **Lemma 9** (`\label{lemma:cumulant}`, `testing.tex:526-534`): if $(X, Y)$ is
independent of $(Z, W)$ and $X, Y, Z, W \in L^4(P)$, then the fourth cumulant of $(X, Y, Z, W)$
is zero. -/
theorem fourCumulant_eq_zero_of_indepFun_pair [IsProbabilityMeasure P] {X Y Z W : Ω → ℝ}
    (hX : MemLp X 4 P) (hY : MemLp Y 4 P) (hZ : MemLp Z 4 P) (hW : MemLp W 4 P)
    (hindep : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Z ω, W ω)) P) :
    fourCumulant X Y Z W P = 0 := by
  have h_indep' := indepFun_centeredRV_pair hindep
  have hX'i : Integrable (centeredRV X P) P :=
    (memLp_centeredRV hX).integrable (by norm_num)
  have hZ'i : Integrable (centeredRV Z P) P :=
    (memLp_centeredRV hZ).integrable (by norm_num)
  have hW'i : Integrable (centeredRV W P) P :=
    (memLp_centeredRV hW).integrable (by norm_num)
  have hX'm : AEStronglyMeasurable (centeredRV X P) P :=
    (memLp_centeredRV hX).aestronglyMeasurable
  have hY'm : AEStronglyMeasurable (centeredRV Y P) P :=
    (memLp_centeredRV hY).aestronglyMeasurable
  have hZ'm : AEStronglyMeasurable (centeredRV Z P) P :=
    (memLp_centeredRV hZ).aestronglyMeasurable
  have hW'm : AEStronglyMeasurable (centeredRV W P) P :=
    (memLp_centeredRV hW).aestronglyMeasurable
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    measurable_fst.mul measurable_snd
  have h_indep_prod :
      IndepFun (fun ω ↦ centeredRV X P ω * centeredRV Y P ω)
        (fun ω ↦ centeredRV Z P ω * centeredRV W P ω) P := by
    simpa only [Function.comp_def] using h_indep'.comp hmul hmul
  have h_indep_XZ : IndepFun (centeredRV X P) (centeredRV Z P) P := by
    simpa only [Function.comp_def] using h_indep'.comp measurable_fst measurable_fst
  have h_indep_XW : IndepFun (centeredRV X P) (centeredRV W P) P := by
    simpa only [Function.comp_def] using h_indep'.comp measurable_fst measurable_snd
  have h_quad :
      (∫ ω, centeredRV X P ω * centeredRV Y P ω * centeredRV Z P ω * centeredRV W P ω ∂P) =
        (∫ ω, centeredRV X P ω * centeredRV Y P ω ∂P) *
          (∫ ω, centeredRV Z P ω * centeredRV W P ω ∂P) := by
    have h1 := h_indep_prod.integral_mul_eq_mul_integral (hX'm.mul hY'm) (hZ'm.mul hW'm)
    simpa only [Pi.mul_apply, ← mul_assoc] using h1
  have h_XZ : (∫ ω, centeredRV X P ω * centeredRV Z P ω ∂P) = 0 := by
    have h1 := h_indep_XZ.integral_mul_eq_mul_integral hX'm hZ'm
    change (∫ ω, centeredRV X P ω * centeredRV Z P ω ∂P) =
      (∫ ω, centeredRV X P ω ∂P) * (∫ ω, centeredRV Z P ω ∂P) at h1
    rw [h1, integral_centeredRV (hX.integrable (by norm_num)), zero_mul]
  have h_XW : (∫ ω, centeredRV X P ω * centeredRV W P ω ∂P) = 0 := by
    have h1 := h_indep_XW.integral_mul_eq_mul_integral hX'm hW'm
    change (∫ ω, centeredRV X P ω * centeredRV W P ω ∂P) =
      (∫ ω, centeredRV X P ω ∂P) * (∫ ω, centeredRV W P ω ∂P) at h1
    rw [h1, integral_centeredRV (hX.integrable (by norm_num)), zero_mul]
  rw [fourCumulant_def, h_quad, h_XW, h_XZ]
  ring

/-- **Lemma 9** (`\label{lemma:cumulant}`, `testing.tex:521-524`): if four random variables
$V_0, V_1, V_2, V_3 \in L^4(P)$ can be arranged into two independent bivariate random vectors,
then their fourth cumulant is zero. -/
theorem fourCumulant_eq_zero_of_canArrangeIntoIndepBivariate [IsProbabilityMeasure P]
    {V : Fin 4 → Ω → ℝ} (hV : ∀ l : Fin 4, MemLp (V l) 4 P)
    (harr : CanArrangeIntoIndepBivariate V P) :
    fourCumulant (V 0) (V 1) (V 2) (V 3) P = 0 := by
  rcases canArrangeIntoIndepBivariate_iff.mp harr with ⟨ρ, hρ⟩
  rw [← fourCumulant_perm V P ρ]
  exact fourCumulant_eq_zero_of_indepFun_pair (hV (ρ 0)) (hV (ρ 1)) (hV (ρ 2)) (hV (ρ 3)) hρ

/-! ### 3. Lemma 10 (`\label{lemma:independent}`) and Shifted-Lag Fourth Cumulants -/

/-- Case (a) of Lemma 10's proof (`testing.tex:542`): for $k, k' \ge 1$, if $v \ne k$ and
$v \ne -k'$, then $\{t, t + v\} \cap \{t + k, t + v + k'\} = \varnothing$. -/
lemma disjoint_shifted_lags_of_ne {t k k' v : ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hvk : v ≠ k) (hvk' : v ≠ -k') :
    Disjoint ({t, t + v} : Set ℤ) {t + k, t + v + k'} := by
  simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  omega

/-- Case (b) of Lemma 10's proof (`testing.tex:542`): for $k, k' \ge 1$, if $v = k$ or
$v = -k'$, then $\{t, t + v + k'\} \cap \{t + k, t + v\} = \varnothing$. -/
lemma disjoint_shifted_lags_of_eq {t k k' v : ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hv : v = k ∨ v = -k') :
    Disjoint ({t, t + v + k'} : Set ℤ) {t + k, t + v} := by
  simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  omega

/-- Index-partition theorem from Lemma 10's proof (`testing.tex:542`): for any
$t, k, k', v \in \mathbb{Z}$ with $k, k' \ge 1$, there exists a permutation $\rho \in S_4$ of
$a = (t, t + k, t + v, t + v + k')$ such that
$\{a_{\rho(0)}, a_{\rho(1)}\} \cap \{a_{\rho(2)}, a_{\rho(3)}\} = \varnothing$. -/
theorem exists_perm_fin4_disjoint_shifted_lags {t k k' v : ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    ∃ ρ : Equiv.Perm (Fin 4),
      Disjoint
        ({![t, t + k, t + v, t + v + k'] (ρ 0),
          ![t, t + k, t + v, t + v + k'] (ρ 1)} : Set ℤ)
        {![t, t + k, t + v, t + v + k'] (ρ 2),
          ![t, t + k, t + v, t + v + k'] (ρ 3)} := by
  by_cases hv : v = k ∨ v = -k'
  · refine ⟨Equiv.swap 1 3, ?_⟩
    change Disjoint ({t, t + v + k'} : Set ℤ) {t + v, t + k}
    rw [Set.pair_comm (t + v) (t + k)]
    exact disjoint_shifted_lags_of_eq hk hk' hv
  · push Not at hv
    refine ⟨Equiv.swap 1 2, ?_⟩
    change Disjoint ({t, t + v} : Set ℤ) {t + k, t + v + k'}
    exact disjoint_shifted_lags_of_ne hk hk' hv.1 hv.2

/-- If $Y : \iota \to \Omega \to \mathbb{R}$ is a family of mutually independent a.e.-measurable
random variables and $\{a, b\} \cap \{c, d\} = \varnothing$, then for any measurable functions
$g_0, g_1, g_2, g_3 : \mathbb{R} \to \mathbb{R}$, the bivariate vectors
$(g_0(Y_a), g_1(Y_b))$ and $(g_2(Y_c), g_3(Y_d))$ are independent. -/
lemma indepFun_pair_comp_of_disjoint {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : iIndepFun Y P) (hYm : ∀ u : ι, AEMeasurable (Y u) P)
    {g : Fin 4 → ℝ → ℝ} (hg : ∀ l : Fin 4, Measurable (g l))
    {idx : Fin 4 → ι} {ρ : Equiv.Perm (Fin 4)}
    (hdisj : Disjoint ({idx (ρ 0), idx (ρ 1)} : Set ι) {idx (ρ 2), idx (ρ 3)}) :
    IndepFun
      (fun ω ↦ (g (ρ 0) (Y (idx (ρ 0)) ω), g (ρ 1) (Y (idx (ρ 1)) ω)))
      (fun ω ↦ (g (ρ 2) (Y (idx (ρ 2)) ω), g (ρ 3) (Y (idx (ρ 3)) ω))) P := by
  simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hdisj
  have hind := hY.indepFun_prodMk_prodMk₀ hYm
    (idx (ρ 0)) (idx (ρ 1)) (idx (ρ 2)) (idx (ρ 3))
    hdisj.1.1 hdisj.1.2 hdisj.2.1 hdisj.2.2
  have hφ₁ : Measurable (fun p : ℝ × ℝ ↦ (g (ρ 0) p.1, g (ρ 1) p.2)) :=
    ((hg (ρ 0)).comp measurable_fst).prodMk ((hg (ρ 1)).comp measurable_snd)
  have hφ₂ : Measurable (fun p : ℝ × ℝ ↦ (g (ρ 2) p.1, g (ρ 3) p.2)) :=
    ((hg (ρ 2)).comp measurable_fst).prodMk ((hg (ρ 3)).comp measurable_snd)
  simpa only [Function.comp_def] using hind.comp hφ₁ hφ₂

/-- **Lemma 10 ($\mathbb{Z}$-indexed formulation)** (`\label{lemma:independent}`,
`testing.tex:536-543`): for any mutually independent family $(X_u)_{u \in \mathbb{Z}}$, measurable
functions $g_0, g_1, g_2, g_3 : \mathbb{R} \to \mathbb{R}$, and integers
$t, k, k', v \in \mathbb{Z}$ with $k, k' \ge 1$, the four random variables
$g_0(X_t), g_1(X_{t+k}), g_2(X_{t+v}), g_3(X_{t+v+k'})$ can be arranged into two independent
bivariate random vectors. -/
theorem canArrangeIntoIndepBivariate_shifted_lags_int {XZ : ℤ → Ω → ℝ}
    (hXZ : iIndepFun XZ P) (hXZm : ∀ u : ℤ, AEMeasurable (XZ u) P)
    {g : Fin 4 → ℝ → ℝ} (hg : ∀ l : Fin 4, Measurable (g l))
    (t : ℤ) {k k' : ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k') (v : ℤ) :
    CanArrangeIntoIndepBivariate
      ![fun ω ↦ g 0 (XZ t ω), fun ω ↦ g 1 (XZ (t + k) ω),
        fun ω ↦ g 2 (XZ (t + v) ω), fun ω ↦ g 3 (XZ (t + v + k') ω)] P := by
  let idx : Fin 4 → ℤ := ![t, t + k, t + v, t + v + k']
  rcases exists_perm_fin4_disjoint_shifted_lags (t := t) (v := v) hk hk' with ⟨ρ, hρ⟩
  rw [canArrangeIntoIndepBivariate_iff]
  refine ⟨ρ, ?_⟩
  have hV : ∀ l : Fin 4,
      (![fun ω ↦ g 0 (XZ t ω), fun ω ↦ g 1 (XZ (t + k) ω),
        fun ω ↦ g 2 (XZ (t + v) ω), fun ω ↦ g 3 (XZ (t + v + k') ω)] :
          Fin 4 → Ω → ℝ) l = fun ω ↦ g l (XZ (idx l) ω) := by
    intro l
    fin_cases l <;> rfl
  simp_rw [hV]
  exact indepFun_pair_comp_of_disjoint hXZ hXZm hg hρ

/-- **Lemma 10 ($\mathbb{N}$-indexed time series formulation)** (`\label{lemma:independent}`,
`testing.tex:536-543`, and `\label{eq:four}`, `testing.tex:166-169`): under the null hypothesis
`IsIIDTimeSeries X P` and Assumption 1 `HasFiniteFourthMoments X P f`, for any time indices
$t, s \in \mathbb{N}$ (representing $s = t + v$) and positive lags $k, k' \ge 1$, the four random
variables $f_i(X_t), f_j(X_{t+k}), f_{i'}(X_s), f_{j'}(X_{s+k'})$ can be arranged into two
independent bivariate random vectors. -/
theorem canArrangeIntoIndepBivariate_shifted_lags
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j i' j' : Fin m) (t s : ℕ) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    CanArrangeIntoIndepBivariate
      ![fun ω ↦ f i (X t ω), fun ω ↦ f j (X (t + k) ω),
        fun ω ↦ f i' (X s ω), fun ω ↦ f j' (X (s + k') ω)] P := by
  let idx : Fin 4 → ℕ := ![t, t + k, s, s + k']
  let idxZ : Fin 4 → ℤ := ![(t : ℤ), (t : ℤ) + (k : ℤ), (t : ℤ) + ((s : ℤ) - (t : ℤ)),
    (t : ℤ) + ((s : ℤ) - (t : ℤ)) + (k' : ℤ)]
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hk'Z : (1 : ℤ) ≤ (k' : ℤ) := by exact_mod_cast hk'
  rcases exists_perm_fin4_disjoint_shifted_lags
      (t := (t : ℤ)) (v := (s : ℤ) - (t : ℤ)) hkZ hk'Z with ⟨ρ, hρ⟩
  have hidxZ : ∀ l : Fin 4, idxZ l = (idx l : ℤ) := by
    intro l
    fin_cases l <;> simp [idx, idxZ]
  have hdisj : Disjoint ({idx (ρ 0), idx (ρ 1)} : Set ℕ) {idx (ρ 2), idx (ρ 3)} := by
    change Disjoint ({idxZ (ρ 0), idxZ (ρ 1)} : Set ℤ) {idxZ (ρ 2), idxZ (ρ 3)} at hρ
    simp only [hidxZ, Set.disjoint_insert_left, Set.disjoint_singleton_left,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Nat.cast_inj] at hρ ⊢
    exact hρ
  let g : Fin 4 → ℝ → ℝ := ![f i, f j, f i', f j']
  have hg : ∀ l : Fin 4, Measurable (g l) := by
    intro l
    fin_cases l <;> exact hf.measurable _
  rw [canArrangeIntoIndepBivariate_iff]
  refine ⟨ρ, ?_⟩
  have hV : ∀ l : Fin 4,
      (![fun ω ↦ f i (X t ω), fun ω ↦ f j (X (t + k) ω),
        fun ω ↦ f i' (X s ω), fun ω ↦ f j' (X (s + k') ω)] :
          Fin 4 → Ω → ℝ) l = fun ω ↦ g l (X (idx l) ω) := by
    intro l
    fin_cases l <;> rfl
  simp_rw [hV]
  exact indepFun_pair_comp_of_disjoint hX.iIndepFun hX.aemeasurable hg hdisj

/-- **Vanishing of the fourth cumulant of shifted-lag variables** (`\label{eq:four}`,
`testing.tex:166-170`): under the null hypothesis `IsIIDTimeSeries X P` and Assumption 1
`HasFiniteFourthMoments X P f`, for any $t, s \in \mathbb{N}$ and lags $k, k' \ge 1$, the fourth
cumulant of $f_i(X_t), f_j(X_{t+k}), f_{i'}(X_s), f_{j'}(X_{s+k'})$ vanishes. -/
theorem fourCumulant_shifted_lags_eq_zero [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j i' j' : Fin m) (t s : ℕ) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    fourCumulant (fun ω ↦ f i (X t ω)) (fun ω ↦ f j (X (t + k) ω))
      (fun ω ↦ f i' (X s ω)) (fun ω ↦ f j' (X (s + k') ω)) P = 0 := by
  let V : Fin 4 → Ω → ℝ :=
    ![fun ω ↦ f i (X t ω), fun ω ↦ f j (X (t + k) ω),
      fun ω ↦ f i' (X s ω), fun ω ↦ f j' (X (s + k') ω)]
  have hV : ∀ l : Fin 4, MemLp (V l) 4 P := by
    intro l
    fin_cases l <;> exact hf.memLp_four_time hX _ _
  exact fourCumulant_eq_zero_of_canArrangeIntoIndepBivariate hV
    (canArrangeIntoIndepBivariate_shifted_lags hX hf i j i' j' t s hk hk')

/-! ### 4. Two-Product and Four-Product Lag Expectations and Covariances (`testing.tex:165-171`) -/

/-- Under the null hypothesis and Assumption 1, the covariance of $f_i(X_u)$ and $f_j(X_v)$ is
$Q(f_i, f_j)$ when $u = v$ and $0$ when $u \ne v$ (`testing.tex:165`). -/
lemma cov_time_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) (u v : ℕ) :
    cov[fun ω ↦ f i (X u ω), fun ω ↦ f j (X v ω); P] =
      if u = v then theoreticalCov X P (f i) (f j) else 0 := by
  split_ifs with huv
  · subst huv
    rw [theoreticalCov_def,
      covariance_eq_sub (hf.memLp_two_time hX i u) (hf.memLp_two_time hX j u),
      covariance_eq_sub (hf.memLp_two_time hX i 0) (hf.memLp_two_time hX j 0)]
    have h_prod : IdentDistrib (fun ω ↦ f i (X u ω) * f j (X u ω))
        (fun ω ↦ f i (X 0 ω) * f j (X 0 ω)) P P :=
      (hX.identDistrib u).comp ((hf.measurable i).mul (hf.measurable j))
    have h_i : IdentDistrib (fun ω ↦ f i (X u ω)) (fun ω ↦ f i (X 0 ω)) P P :=
      hf.identDistrib_comp hX i u
    have h_j : IdentDistrib (fun ω ↦ f j (X u ω)) (fun ω ↦ f j (X 0 ω)) P P :=
      hf.identDistrib_comp hX j u
    change (∫ ω, f i (X u ω) * f j (X u ω) ∂P) -
        (∫ ω, f i (X u ω) ∂P) * (∫ ω, f j (X u ω) ∂P) =
      (∫ ω, f i (X 0 ω) * f j (X 0 ω) ∂P) -
        (∫ ω, f i (X 0 ω) ∂P) * (∫ ω, f j (X 0 ω) ∂P)
    rw [h_prod.integral_eq, h_i.integral_eq, h_j.integral_eq]
  · have hind : IndepFun (fun ω ↦ f i (X u ω)) (fun ω ↦ f j (X v ω)) P := by
      simpa only [Function.comp_def] using
        (hX.indepFun huv).comp (hf.measurable i) (hf.measurable j)
    exact hind.covariance_eq_zero (hf.memLp_two_time hX i u) (hf.memLp_two_time hX j v)

/-- Under the null hypothesis and Assumption 1, the expectation of the product of centered
variables $Y_{u, i} = f_i(X_u)'$ and $Y_{v, j} = f_j(X_v)'$ is $Q(f_i, f_j)$ when $u = v$ and $0$
when $u \ne v$ (`testing.tex:165`). -/
lemma integral_centeredRV_time_mul_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) (u v : ℕ) :
    (∫ ω, centeredRV (fun ω' ↦ f i (X u ω')) P ω *
        centeredRV (fun ω' ↦ f j (X v ω')) P ω ∂P) =
      if u = v then theoreticalCov X P (f i) (f j) else 0 := by
  rw [integral_centeredRV_mul_eq_cov (hf.memLp_two_time hX i u) (hf.memLp_two_time hX j v),
    cov_time_eq hX hf i j u v]

/-- For any positive lag $k \ge 1$, the centered lag product $Y_{t, i} Y_{t+k, j}$ has zero
expectation (`testing.tex:165`). -/
lemma integral_centeredRV_lag_prod_eq_zero [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω ∂P) = 0 := by
  rw [integral_centeredRV_time_mul_eq hX hf i j t (t + k),
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← ENNReal.div_eq_inv_mul, ENNReal.add_halves]

/-- Under the null hypothesis and Assumption 1, any product of two centered test functions
$Y_{u, i} Y_{v, j}$ belongs to $L^2(P)$ by Cauchy-Schwarz / Hölder's inequality with exponents
$(4, 4, 2)$. -/
lemma memLp_two_centeredRV_mul [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) (u v : ℕ) :
    MemLp (fun ω ↦ centeredRV (fun ω' ↦ f i (X u ω')) P ω *
      centeredRV (fun ω' ↦ f j (X v ω')) P ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact (memLp_centeredRV (hf.memLp_four_time hX i u)).mul
    (memLp_centeredRV (hf.memLp_four_time hX j v))

/-- **Exact four-product expectation of centered shifted-lag variables** (`testing.tex:165-171`):
under the null hypothesis `IsIIDTimeSeries X P` and Assumption 1 `HasFiniteFourthMoments X P f`,
for $Y_{u, l} := f_l(X_u) - \mathbb{E}[f_l(X_u)]$ and positive lags $k, k' \ge 1$,
$$\mathbb{E}[Y_{t, i} Y_{t+k, j} Y_{s, i'} Y_{s+k', j'}] =
  \begin{cases} Q(f_i, f_{i'}) Q(f_j, f_{j'}) & \text{if } t = s \text{ and } k = k', \\
  0 & \text{otherwise.} \end{cases}$$ -/
theorem integral_centeredRV_lag_four_prod_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j i' j' : Fin m) (t s : ℕ) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω *
        centeredRV (fun ω' ↦ f i' (X s ω')) P ω *
        centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω ∂P) =
      if t = s ∧ k = k' then
        theoreticalCov X P (f i) (f i') * theoreticalCov X P (f j) (f j')
      else 0 := by
  have hcum := fourCumulant_shifted_lags_eq_zero hX hf i j i' j' t s hk hk'
  rw [fourCumulant_def] at hcum
  have h4 :
      (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
          centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω *
          centeredRV (fun ω' ↦ f i' (X s ω')) P ω *
          centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω ∂P) =
        (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω ∂P) *
          (∫ ω, centeredRV (fun ω' ↦ f i' (X s ω')) P ω *
            centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω ∂P) +
        (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
            centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω ∂P) *
          (∫ ω, centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω *
            centeredRV (fun ω' ↦ f i' (X s ω')) P ω ∂P) +
        (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
            centeredRV (fun ω' ↦ f i' (X s ω')) P ω ∂P) *
          (∫ ω, centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω *
            centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω ∂P) := by
    linarith
  rw [h4,
    integral_centeredRV_lag_prod_eq_zero hX hf i j t hk, zero_mul, zero_add,
    integral_centeredRV_time_mul_eq hX hf i j' t (s + k'),
    integral_centeredRV_time_mul_eq hX hf j i' (t + k) s,
    integral_centeredRV_time_mul_eq hX hf i i' t s,
    integral_centeredRV_time_mul_eq hX hf j j' (t + k) (s + k')]
  have hcross :
      (if t = s + k' then theoreticalCov X P (f i) (f j') else 0) *
        (if t + k = s then theoreticalCov X P (f j) (f i') else 0) = 0 := by
    split_ifs <;> first | omega | ring
  rw [hcross, zero_add]
  split_ifs <;> first | omega | ring

/-- **Exact covariance of centered shifted-lag products** (`testing.tex:165-171`):
under the null hypothesis `IsIIDTimeSeries X P` and Assumption 1 `HasFiniteFourthMoments X P f`,
for $Y_{u, l} := f_l(X_u) - \mathbb{E}[f_l(X_u)]$ and positive lags $k, k' \ge 1$,
$$\mathrm{Cov}(Y_{t, i} Y_{t+k, j}, Y_{s, i'} Y_{s+k', j'}) =
  \begin{cases} Q(f_i, f_{i'}) Q(f_j, f_{j'}) & \text{if } t = s \text{ and } k = k', \\
  0 & \text{otherwise.} \end{cases}$$ -/
theorem cov_centeredRV_lag_prod_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j i' j' : Fin m) (t s : ℕ) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    cov[fun ω ↦ centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω,
      fun ω ↦ centeredRV (fun ω' ↦ f i' (X s ω')) P ω *
        centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω; P] =
      if t = s ∧ k = k' then
        theoreticalCov X P (f i) (f i') * theoreticalCov X P (f j) (f j')
      else 0 := by
  rw [covariance_eq_sub (memLp_two_centeredRV_mul hX hf i j t (t + k))
      (memLp_two_centeredRV_mul hX hf i' j' s (s + k'))]
  change (∫ ω, (centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω) *
      (centeredRV (fun ω' ↦ f i' (X s ω')) P ω *
        centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω) ∂P) -
    (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω ∂P) *
      (∫ ω, centeredRV (fun ω' ↦ f i' (X s ω')) P ω *
        centeredRV (fun ω' ↦ f j' (X (s + k') ω')) P ω ∂P) = _
  rw [integral_centeredRV_lag_prod_eq_zero hX hf i j t hk, zero_mul, sub_zero]
  simp only [← mul_assoc]
  exact integral_centeredRV_lag_four_prod_eq hX hf i j i' j' t s hk hk'

end Papers.arxiv_2203_10405
