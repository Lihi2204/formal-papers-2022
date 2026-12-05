/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Partial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_11869.Defs
import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Empirical Dual Objective, ICNN Min-Max Reformulation, and Bimodal Example

This module formalizes the computational algorithms and numerical example of Taghvaei and
Hosseini (`arXiv:2203.11869v2`, Sections 3, 3.2, and 5):

1. **Empirical dual objective and U-statistic (`sec:computational`, lines 348–353)**:
   Exact expectation of `empiricalDualObj` (exhibiting the `O(1 / N)` diagonal coupling bias),
   asymptotic unbiasedness (`tendsto_integral_empiricalDualObj`), and exact unbiasedness for all
   `N ≥ 2` of the off-diagonal U-statistic `uStatDualObj` (`integral_uStatDualObj`).
2. **Partially input convex neural networks (`sec:ICNN`, `[AmoXuKol17]`)**:
   Joint continuity (`continuous_picnnGated_evalScalar`, `continuous_picnnAdditive_evalScalar`),
   dual potential admissibility (`isDualPotential_picnnGated_evalScalar`,
   `isDualPotential_picnnAdditive_evalScalar`) bridging `Optimization.PicnnGated` and
   `Optimization.PicnnAdditive` directly to `IsDualPotential` on Euclidean spaces, and
   non-degenerate ReLU witnesses (`picnnGated_isDualPotential_witness`,
   `picnnAdditive_isDualPotential_witness`).
3. **Min-max Fenchel conjugate reformulation (`sec:ICNN`, `eq:J-ICNN`, lines 512–516)**:
   `icnnMinMaxObj`, weak lower bound `icnnMinMaxObj_le_mkDualObj`, and exact attainment at
   subgradient transport maps (`icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential` and
   `icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential_conjugate`).
4. **Quadratic-ReLU ICNN and bimodal Gaussian mixture Bayes posterior (`sec:numerics`)**:
   `quadReluIcnn` convexity (`convexOn_quadReluIcnn`) and the closed-form two-component Gaussian
   mixture posterior density identity (`bimodalPosteriorDensity_eq`,
   `bimodalPosteriorWeight_add_eq_one`, `integral_bimodalPosteriorDensity_eq_one`).

## Source correspondence

Read against `main.tex` (`arXiv:2203.11869v2`):

* Section 3 (, lines 337–373):
  `hasLaw_prodMk_of_iIndepFun`, `integral_eval_offDiag_eq`, `integral_empiricalDualObj`,
  `tendsto_integral_empiricalDualObj`, `integral_uStatDualObj`.
* Section 3.2 (, lines 473–474, `[AmoXuKol17]`):
  `continuous_picnnGated_evalScalar`, `continuous_picnnAdditive_evalScalar`,
  `isDualPotential_picnnGated_evalScalar`, `isDualPotential_picnnAdditive_evalScalar`,
  `picnnGated_isDualPotential_witness`, `picnnAdditive_isDualPotential_witness`
  (reusing `Optimization.PicnnGated` and `Optimization.PicnnAdditive`).
* Section 3.2 (, lines 503–517):
  `icnnMinMaxObj`, `icnnMinMaxObj_le_mkDualObj`,
  `icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential`,
  `icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential_conjugate`.
* Section 5 (, lines 642–657):
  `quadReluIcnn`, `convexOn_quadReluIcnn`, `bimodalPriorDensity`, `bimodalMarginalYDensity`,
  `bimodalPostVar`, `bimodalPostMean`, `bimodalPosteriorWeight`, `bimodalPosteriorDensity`,
  `bimodalPosteriorWeight_add_eq_one`, `bimodalPosteriorDensity_eq`,
  `integral_bimodalPosteriorDensity_eq_one`.

## Formalization notes

* In Section 3 (, lines 348–353), the V-statistic estimator
  `empiricalDualObj` includes the `N` diagonal pairs `(X^i_0, Y^i_0) ~ P_XY` in the double sum,
  incurring an explicit `(1 / N) (𝔼_{P_{XY}}[f] - 𝔼_{P_X ⊗ P_Y}[f])` bias
  (`integral_empiricalDualObj`); removing the diagonal yields the strictly unbiased U-statistic
  `uStatDualObj` for `N ≥ 2` (`integral_uStatDualObj`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Empirical Dual Objective and Unbiased U-Statistic -/

section EmpiricalBiasAndUStat

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

private lemma integrable_sum {ι : Type*} (s : Finset ι) {P : Measure Ω} {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {ι : Type*} (s : Finset ι) {P : Measure Ω} {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [h1, integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma hasLaw_fst_of_hasLaw {P : Measure Ω} {P_XY : Measure (E × F)} {P_X : Measure E}
    {Z : Ω → E × F} (hZ : HasLaw Z P_XY P) (hX : P_XY.fst = P_X) :
    HasLaw (fun ω ↦ (Z ω).1) P_X P := by
  have h1 : HasLaw (fun ω ↦ (Z ω).1) P_XY.fst P :=
    (hasLaw_map measurable_fst.aemeasurable).fun_comp hZ
  rwa [hX] at h1

private lemma hasLaw_snd_of_hasLaw {P : Measure Ω} {P_XY : Measure (E × F)} {P_Y : Measure F}
    {Z : Ω → E × F} (hZ : HasLaw Z P_XY P) (hY : P_XY.snd = P_Y) :
    HasLaw (fun ω ↦ (Z ω).2) P_Y P := by
  have h1 : HasLaw (fun ω ↦ (Z ω).2) P_XY.snd P :=
    (hasLaw_map measurable_snd.aemeasurable).fun_comp hZ
  rwa [hY] at h1

/-- For distinct indices `i ≠ j` in an i.i.d. sample `Z : Fin N → Ω → E × F` with joint law `P_XY`
and marginals `P_X`, `P_Y`, the cross-pair `(Z i ω).1, (Z j ω).2` has independent product law
`P_X.prod P_Y`. -/
theorem hasLaw_prodMk_of_iIndepFun {N : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {P_XY : Measure (E × F)} {P_X : Measure E} {P_Y : Measure F}
    {Z : Fin N → Ω → E × F} (hIndep : iIndepFun Z P) (hLaw : ∀ i, HasLaw (Z i) P_XY P)
    (hX : P_XY.fst = P_X) (hY : P_XY.snd = P_Y) {i j : Fin N} (hij : i ≠ j) :
    HasLaw (fun ω ↦ ((Z i ω).1, (Z j ω).2)) (P_X.prod P_Y) P := by
  have hXi : HasLaw (fun ω ↦ (Z i ω).1) P_X P := hasLaw_fst_of_hasLaw (hLaw i) hX
  have hYj : HasLaw (fun ω ↦ (Z j ω).2) P_Y P := hasLaw_snd_of_hasLaw (hLaw j) hY
  have hIndep_ij : (fun ω ↦ (Z i ω).1) ⟂ᵢ[P] (fun ω ↦ (Z j ω).2) :=
    (hIndep.indepFun hij).comp measurable_fst measurable_snd
  exact (indepFun_iff_hasLaw_prodMk_prod hXi hYj).mp hIndep_ij

/-- Off-diagonal expectation identity: for `i ≠ j`, the expectation of `f (Z i ω).1 (Z j ω).2`
equals the expectation under the independent product coupling `P_X.prod P_Y`. -/
theorem integral_eval_offDiag_eq {N : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {P_XY : Measure (E × F)} {P_X : Measure E} {P_Y : Measure F}
    {Z : Fin N → Ω → E × F} (hIndep : iIndepFun Z P) (hLaw : ∀ i, HasLaw (Z i) P_XY P)
    (hX : P_XY.fst = P_X) (hY : P_XY.snd = P_Y) {f : E → F → ℝ}
    (hf_prod : Integrable (fun p : E × F ↦ f p.1 p.2) (P_X.prod P_Y))
    {i j : Fin N} (hij : i ≠ j) :
    ∫ ω, f (Z i ω).1 (Z j ω).2 ∂P = ∫ p, f p.1 p.2 ∂(P_X.prod P_Y) :=
  (hasLaw_prodMk_of_iIndepFun hIndep hLaw hX hY hij).integral_comp hf_prod.aestronglyMeasurable

private lemma integral_eval_diag_eq {N : ℕ} {P : Measure Ω}
    {P_XY : Measure (E × F)} {Z : Fin N → Ω → E × F} (hLaw : ∀ i, HasLaw (Z i) P_XY P)
    {f : E → F → ℝ} (hf_xy : Integrable (fun p : E × F ↦ f p.1 p.2) P_XY) (i : Fin N) :
    ∫ ω, f (Z i ω).1 (Z i ω).2 ∂P = ∫ p, f p.1 p.2 ∂P_XY :=
  (hLaw i).integral_comp hf_xy.aestronglyMeasurable

section DualExpectation

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_conj_diag_eq {N : ℕ} {P : Measure Ω}
    {P_XY : Measure (E × F)} {Z : Fin N → Ω → E × F} (hLaw : ∀ i, HasLaw (Z i) P_XY P)
    {f : E → F → ℝ}
    (hf_conj : Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) P_XY)
    (i : Fin N) :
    ∫ ω, (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal ∂P =
      ∫ p, (realPartialFenchelConjugate f p.1 p.2).toReal ∂P_XY :=
  (hLaw i).integral_comp hf_conj.aestronglyMeasurable

/-- Exact expectation of the V-statistic empirical dual objective `empiricalDualObj` (`line 348`),
exhibiting the `O(1 / N)` diagonal coupling bias. -/
theorem integral_empiricalDualObj {N : ℕ} (hN : 1 ≤ N) {P : Measure Ω} [IsFiniteMeasure P]
    {P_XY : Measure (E × F)} {P_X : Measure E} {P_Y : Measure F}
    {Z : Fin N → Ω → E × F} (hIndep : iIndepFun Z P) (hLaw : ∀ i, HasLaw (Z i) P_XY P)
    (hX : P_XY.fst = P_X) (hY : P_XY.snd = P_Y) {f : E → F → ℝ}
    (hf_prod : Integrable (fun p : E × F ↦ f p.1 p.2) (P_X.prod P_Y))
    (hf_xy : Integrable (fun p : E × F ↦ f p.1 p.2) P_XY)
    (hf_conj : Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) P_XY) :
    ∫ ω, empiricalDualObj N f (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) ∂P =
      mkDualObj P_X P_Y P_XY f +
        (1 / (N : ℝ)) * ((∫ p, f p.1 p.2 ∂P_XY) - (∫ p, f p.1 p.2 ∂(P_X.prod P_Y))) := by
  have hint_pair : ∀ i j : Fin N, Integrable (fun ω ↦ f (Z i ω).1 (Z j ω).2) P := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact (hLaw i).integrable_comp hf_xy
    · exact (hasLaw_prodMk_of_iIndepFun hIndep hLaw hX hY hij).integrable_comp hf_prod
  have hint_conj : ∀ i : Fin N,
      Integrable (fun ω ↦ (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal) P :=
    fun i ↦ (hLaw i).integrable_comp hf_conj
  have hint_double : Integrable
      (fun ω ↦ (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, f (Z i ω).1 (Z j ω).2) P :=
    (integrable_sum _ fun i _ ↦ integrable_sum _ fun j _ ↦ hint_pair i j).const_mul _
  have hint_single : Integrable
      (fun ω ↦ (1 / (N : ℝ)) *
        ∑ i : Fin N, (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal) P :=
    (integrable_sum _ fun i _ ↦ hint_conj i).const_mul _
  simp only [empiricalDualObj_def]
  rw [integral_add hint_double hint_single, integral_const_mul, integral_const_mul,
    integral_sum _ fun i _ ↦ integrable_sum _ fun j _ ↦ hint_pair i j,
    integral_sum _ fun i _ ↦ hint_conj i]
  have hsum_ij : ∑ i : Fin N, ∫ ω, ∑ j : Fin N, f (Z i ω).1 (Z j ω).2 ∂P =
      (N : ℝ) * (∫ p, f p.1 p.2 ∂P_XY) +
        (N : ℝ) * ((N : ℝ) - 1) * (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) := by
    have hrow : ∀ i : Fin N, ∫ ω, ∑ j : Fin N, f (Z i ω).1 (Z j ω).2 ∂P =
        (∫ p, f p.1 p.2 ∂P_XY) + ((N : ℝ) - 1) * (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) := by
      intro i
      rw [integral_sum _ fun j _ ↦ hint_pair i j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        integral_eval_diag_eq hLaw hf_xy i]
      have hoff : ∑ j ∈ Finset.univ.erase i, ∫ ω, f (Z i ω).1 (Z j ω).2 ∂P =
          ((N : ℝ) - 1) * (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) := by
        rw [Finset.sum_congr rfl fun j hj ↦
          integral_eval_offDiag_eq hIndep hLaw hX hY hf_prod (Finset.ne_of_mem_erase hj).symm]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [hoff]
    simp [hrow, mul_assoc]
  have hsum_conj : ∑ i : Fin N, ∫ ω,
      (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal ∂P =
      (N : ℝ) * (∫ p, (realPartialFenchelConjugate f p.1 p.2).toReal ∂P_XY) := by
    simp [integral_conj_diag_eq hLaw hf_conj]
  rw [hsum_ij, hsum_conj, mkDualObj_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]
  ring

/-- Asymptotic unbiasedness: as the sample size `N → ∞`, the expectation of `empiricalDualObj`
converges to the true Monge–Kantorovich dual objective `mkDualObj P_X P_Y P_XY f`. -/
theorem tendsto_integral_empiricalDualObj {P : Measure Ω} [IsFiniteMeasure P]
    {P_XY : Measure (E × F)} {P_X : Measure E} {P_Y : Measure F}
    {Z : ∀ N : ℕ, Fin N → Ω → E × F} (hIndep : ∀ N, iIndepFun (Z N) P)
    (hLaw : ∀ N (i : Fin N), HasLaw (Z N i) P_XY P)
    (hX : P_XY.fst = P_X) (hY : P_XY.snd = P_Y) {f : E → F → ℝ}
    (hf_prod : Integrable (fun p : E × F ↦ f p.1 p.2) (P_X.prod P_Y))
    (hf_xy : Integrable (fun p : E × F ↦ f p.1 p.2) P_XY)
    (hf_conj : Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) P_XY) :
    Tendsto
      (fun N ↦ ∫ ω, empiricalDualObj N f (fun i ↦ (Z N i ω).1) (fun i ↦ (Z N i ω).2) ∂P)
      atTop (𝓝 (mkDualObj P_X P_Y P_XY f)) := by
  let bias := (∫ p, f p.1 p.2 ∂P_XY) - (∫ p, f p.1 p.2 ∂(P_X.prod P_Y))
  have hlim : Tendsto (fun N : ℕ ↦ mkDualObj P_X P_Y P_XY f + (1 / (N : ℝ)) * bias)
      atTop (𝓝 (mkDualObj P_X P_Y P_XY f + 0 * bias)) := by
    refine tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul
      tendsto_const_nhds)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (integral_empiricalDualObj hN (hIndep N) (hLaw N) hX hY hf_prod hf_xy hf_conj).symm

/-- Exact unbiasedness of the off-diagonal U-statistic estimator `uStatDualObj` for all sample
sizes `N ≥ 2`. -/
theorem integral_uStatDualObj {N : ℕ} (hN : 2 ≤ N) {P : Measure Ω} [IsFiniteMeasure P]
    {P_XY : Measure (E × F)} {P_X : Measure E} {P_Y : Measure F}
    {Z : Fin N → Ω → E × F} (hIndep : iIndepFun Z P) (hLaw : ∀ i, HasLaw (Z i) P_XY P)
    (hX : P_XY.fst = P_X) (hY : P_XY.snd = P_Y) {f : E → F → ℝ}
    (hf_prod : Integrable (fun p : E × F ↦ f p.1 p.2) (P_X.prod P_Y))
    (hf_conj : Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) P_XY) :
    ∫ ω, uStatDualObj N f (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) ∂P =
      mkDualObj P_X P_Y P_XY f := by
  have hint_off : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ f (Z i ω).1 (Z j ω).2) P := fun i j hj ↦
    (hasLaw_prodMk_of_iIndepFun hIndep hLaw hX hY
      (Finset.ne_of_mem_erase hj).symm).integrable_comp hf_prod
  have hint_conj : ∀ i : Fin N,
      Integrable (fun ω ↦ (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal) P :=
    fun i ↦ (hLaw i).integrable_comp hf_conj
  have hint_double : Integrable
      (fun ω ↦ (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (Z i ω).1 (Z j ω).2) P :=
    (integrable_sum _ fun i _ ↦ integrable_sum _ (hint_off i)).const_mul _
  have hint_single : Integrable
      (fun ω ↦ (1 / (N : ℝ)) *
        ∑ i : Fin N, (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal) P :=
    (integrable_sum _ fun i _ ↦ hint_conj i).const_mul _
  simp only [uStatDualObj_def]
  rw [integral_add hint_double hint_single, integral_const_mul, integral_const_mul,
    integral_sum _ fun i _ ↦ integrable_sum _ (hint_off i),
    integral_sum _ fun i _ ↦ hint_conj i]
  have h1 : 1 ≤ N := by omega
  have hsum_off : ∑ i : Fin N, ∫ ω, ∑ j ∈ Finset.univ.erase i, f (Z i ω).1 (Z j ω).2 ∂P =
      (N : ℝ) * ((N : ℝ) - 1) * (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) := by
    have hrow : ∀ i : Fin N, ∫ ω, ∑ j ∈ Finset.univ.erase i, f (Z i ω).1 (Z j ω).2 ∂P =
        ((N : ℝ) - 1) * (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) := by
      intro i
      rw [integral_sum _ (hint_off i),
        Finset.sum_congr rfl fun j hj ↦
          integral_eval_offDiag_eq hIndep hLaw hX hY hf_prod (Finset.ne_of_mem_erase hj).symm]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub h1, Nat.cast_one]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc]
  have hsum_conj : ∑ i : Fin N, ∫ ω,
      (realPartialFenchelConjugate f (Z i ω).1 (Z i ω).2).toReal ∂P =
      (N : ℝ) * (∫ p, (realPartialFenchelConjugate f p.1 p.2).toReal ∂P_XY) := by
    simp [integral_conj_diag_eq hLaw hf_conj]
  rw [hsum_off, hsum_conj, mkDualObj_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  field_simp [hN_ne, hNm1_ne]

end DualExpectation

end EmpiricalBiasAndUStat

/-! ### 2. Partially Input Convex Neural Networks (`sec:ICNN`, `[AmoXuKol17]`) -/

section PICNNDualPotential

private lemma continuous_mulVec_coord {m n X : Type*} [TopologicalSpace X] [Fintype n]
    (W : Matrix m n ℝ) {g : X → n → ℝ} (hg : ∀ j, Continuous (fun x ↦ g x j)) (i : m) :
    Continuous (fun x ↦ (W *ᵥ g x) i) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∀ s : Finset n, Continuous (fun x ↦ ∑ j ∈ s, W i j * g x j) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s ha ih =>
      have h1 : (fun x ↦ ∑ j ∈ insert a s, W i j * g x j) =
          fun x ↦ W i a * g x a + ∑ j ∈ s, W i j * g x j := by
        funext x
        exact Finset.sum_insert ha
      rw [h1]
      exact (continuous_const.mul (hg a)).add ih
  exact hsum Finset.univ

private lemma continuous_picnnGated_evalAux {k nIn nOut : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn nOut hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fy : X → Fin (vWidth 0) → ℝ}
    (hfy : ∀ j, Continuous (fun p ↦ fy p j))
    {σ₁ : ℝ → ℝ} (hσ₁ : Continuous σ₁)
    (l : Fin (k + 2)) (i : Fin (vWidth l)) :
    Continuous (fun p : X ↦ net.evalAux σ₁ (fy p) l i) := by
  induction l using Fin.induction with
  | zero =>
    simp only [Optimization.PicnnGated.evalAux_zero]
    exact hfy i
  | succ l ih =>
    simp only [Optimization.PicnnGated.evalAux_succ, Pi.add_apply]
    exact hσ₁.comp ((continuous_mulVec_coord (net.auxWeight l) ih i).add continuous_const)

private lemma continuous_picnnGated_evalFirstXGate {k nIn nOut : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn nOut hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fy : X → Fin (vWidth 0) → ℝ}
    (hfy : ∀ r, Continuous (fun p ↦ fy p r)) (j : Fin nIn) :
    Continuous (fun p : X ↦ net.evalFirstXGate (fy p) j) := by
  simp only [Optimization.PicnnGated.evalFirstXGate_apply, Pi.add_apply]
  exact (continuous_mulVec_coord net.firstXGateWeight hfy j).add continuous_const

private lemma continuous_picnnGated_evalInterHGate {k nIn nOut : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn nOut hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fy : X → Fin (vWidth 0) → ℝ}
    (hfy : ∀ r, Continuous (fun p ↦ fy p r))
    {σ₁ σ₃ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₃ : Continuous σ₃)
    (l : Fin k) (i : Fin (hWidth l.castSucc)) :
    Continuous (fun p : X ↦ net.evalInterHGate σ₁ σ₃ (fy p) l i) := by
  simp only [Optimization.PicnnGated.evalInterHGate_apply, Pi.add_apply]
  exact hσ₃.comp ((continuous_mulVec_coord (net.interHGateWeight l)
    (continuous_picnnGated_evalAux net hfy hσ₁ l.castSucc.succ) i).add continuous_const)

private lemma continuous_picnnGated_evalInterXGate {k nIn nOut : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn nOut hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fy : X → Fin (vWidth 0) → ℝ}
    (hfy : ∀ r, Continuous (fun p ↦ fy p r))
    {σ₁ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (l : Fin k) (j : Fin nIn) :
    Continuous (fun p : X ↦ net.evalInterXGate σ₁ (fy p) l j) := by
  simp only [Optimization.PicnnGated.evalInterXGate_apply, Pi.add_apply]
  exact (continuous_mulVec_coord (net.interXGateWeight l)
    (continuous_picnnGated_evalAux net hfy hσ₁ l.castSucc.succ) j).add continuous_const

private lemma continuous_picnnGated_evalHidden {k nIn nOut : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn nOut hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fx : X → Fin nIn → ℝ} {fy : X → Fin (vWidth 0) → ℝ}
    (hfx : ∀ j, Continuous (fun p ↦ fx p j)) (hfy : ∀ j, Continuous (fun p ↦ fy p j))
    {σ₁ σ₂ σ₃ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) (hσ₃ : Continuous σ₃)
    (l : Fin (k + 1)) (i : Fin (hWidth l)) :
    Continuous (fun p : X ↦ net.evalHidden σ₁ σ₂ σ₃ (fx p) (fy p) l i) := by
  induction l using Fin.induction with
  | zero =>
    simp only [Optimization.PicnnGated.evalHidden_zero, Pi.add_apply]
    have hgate : Continuous (fun p : X ↦
        (net.firstSkip *ᵥ Optimization.hadamard (fx p) (net.evalFirstXGate (fy p))) i) :=
      continuous_mulVec_coord net.firstSkip (fun r ↦ by
        simp only [Optimization.hadamard_apply]
        exact (hfx r).mul (continuous_picnnGated_evalFirstXGate net hfy r)) i
    have haux : Continuous (fun p : X ↦ (net.firstAuxToHid *ᵥ fy p) i) :=
      continuous_mulVec_coord net.firstAuxToHid hfy i
    exact hσ₂.comp ((hgate.add haux).add continuous_const)
  | succ l ih =>
    simp only [Optimization.PicnnGated.evalHidden_succ, Pi.add_apply]
    have hhid : Continuous (fun p : X ↦
        (net.interWeight l *ᵥ Optimization.hadamard
          (net.evalHidden σ₁ σ₂ σ₃ (fx p) (fy p) l.castSucc)
          (net.evalInterHGate σ₁ σ₃ (fy p) l)) i) :=
      continuous_mulVec_coord (net.interWeight l) (fun r ↦ by
        simp only [Optimization.hadamard_apply]
        exact (ih r).mul (continuous_picnnGated_evalInterHGate net hfy hσ₁ hσ₃ l r)) i
    have hskip : Continuous (fun p : X ↦
        (net.interSkip l *ᵥ Optimization.hadamard (fx p)
          (net.evalInterXGate σ₁ (fy p) l)) i) :=
      continuous_mulVec_coord (net.interSkip l) (fun r ↦ by
        simp only [Optimization.hadamard_apply]
        exact (hfx r).mul (continuous_picnnGated_evalInterXGate net hfy hσ₁ l r)) i
    have haux : Continuous (fun p : X ↦
        (net.interAuxToHid l *ᵥ net.evalAux σ₁ (fy p) l.castSucc.succ) i) :=
      continuous_mulVec_coord (net.interAuxToHid l)
        (continuous_picnnGated_evalAux net hfy hσ₁ l.castSucc.succ) i
    exact hσ₂.comp (((hhid.add hskip).add haux).add continuous_const)

private lemma continuous_picnnGated_evalScalar_comp {k nIn : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn 1 hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fx : X → Fin nIn → ℝ} {fy : X → Fin (vWidth 0) → ℝ}
    (hfx : ∀ j, Continuous (fun p ↦ fx p j)) (hfy : ∀ j, Continuous (fun p ↦ fy p j))
    {σ₁ σ₂ σ₃ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) (hσ₃ : Continuous σ₃) :
    Continuous (fun p : X ↦ net.evalScalar σ₁ σ₂ σ₃ (fx p) (fy p)) := by
  simp only [Optimization.PicnnGated.evalScalar_def, Optimization.PicnnGated.eval_apply,
    Pi.add_apply]
  have hhid : Continuous (fun p : X ↦
      (net.outWeight *ᵥ net.evalHidden σ₁ σ₂ σ₃ (fx p) (fy p) (Fin.last k)) 0) :=
    continuous_mulVec_coord net.outWeight
      (continuous_picnnGated_evalHidden net hfx hfy hσ₁ hσ₂ hσ₃ (Fin.last k)) 0
  have hskip : Continuous (fun p : X ↦ (net.outSkip *ᵥ fx p) 0) :=
    continuous_mulVec_coord net.outSkip hfx 0
  have haux : Continuous (fun p : X ↦
      (net.outAuxToHid *ᵥ net.evalAux σ₁ (fy p) (Fin.last (k + 1))) 0) :=
    continuous_mulVec_coord net.outAuxToHid
      (continuous_picnnGated_evalAux net hfy hσ₁ (Fin.last (k + 1))) 0
  exact ((hhid.add hskip).add haux).add continuous_const

private lemma continuous_picnnAdditive_evalScalar_comp {k nIn : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnAdditive nIn 1 hWidth vWidth)
    {X : Type*} [TopologicalSpace X] {fx : X → Fin nIn → ℝ} {fy : X → Fin (vWidth 0) → ℝ}
    (hfx : ∀ j, Continuous (fun p ↦ fx p j)) (hfy : ∀ j, Continuous (fun p ↦ fy p j))
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) :
    Continuous (fun p : X ↦ net.evalScalar σ₁ σ₂ (fx p) (fy p)) := by
  have heq : (fun p : X ↦ net.evalScalar σ₁ σ₂ (fx p) (fy p)) =
      fun p ↦ net.toPicnnGated.evalScalar σ₁ σ₂ id (fx p) (fy p) := by
    funext p
    rw [Optimization.PicnnAdditive.evalScalar_def,
      Optimization.PicnnAdditive.eval_eq_toPicnnGated,
      Optimization.PicnnGated.evalScalar_def]
  rw [heq]
  exact continuous_picnnGated_evalScalar_comp net.toPicnnGated hfx hfy hσ₁ hσ₂ continuous_id

/-- Joint continuity of `Optimization.PicnnGated.evalScalar` in `(x, y)` whenever the activation
functions `σ₁`, `σ₂`, `σ₃` are continuous (`sec:ICNN`, `[AmoXuKol17]`). -/
theorem continuous_picnnGated_evalScalar {k nIn : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn 1 hWidth vWidth)
    {σ₁ σ₂ σ₃ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) (hσ₃ : Continuous σ₃) :
    Continuous (fun p : (Fin nIn → ℝ) × (Fin (vWidth 0) → ℝ) ↦
      net.evalScalar σ₁ σ₂ σ₃ p.1 p.2) :=
  continuous_picnnGated_evalScalar_comp net
    (fun j ↦ (continuous_apply j).comp
      (continuous_fst : Continuous
        (fun p : (Fin nIn → ℝ) × (Fin (vWidth 0) → ℝ) ↦ p.1)))
    (fun j ↦ (continuous_apply j).comp
      (continuous_snd : Continuous
        (fun p : (Fin nIn → ℝ) × (Fin (vWidth 0) → ℝ) ↦ p.2)))
    hσ₁ hσ₂ hσ₃

/-- Joint continuity of `Optimization.PicnnAdditive.evalScalar` in `(x, y)` whenever the
activation functions `σ₁`, `σ₂` are continuous (`sec:ICNN`, `[AmoXuKol17]`). -/
theorem continuous_picnnAdditive_evalScalar {k nIn : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnAdditive nIn 1 hWidth vWidth)
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) :
    Continuous (fun p : (Fin nIn → ℝ) × (Fin (vWidth 0) → ℝ) ↦
      net.evalScalar σ₁ σ₂ p.1 p.2) :=
  continuous_picnnAdditive_evalScalar_comp net
    (fun j ↦ (continuous_apply j).comp
      (continuous_fst : Continuous
        (fun p : (Fin nIn → ℝ) × (Fin (vWidth 0) → ℝ) ↦ p.1)))
    (fun j ↦ (continuous_apply j).comp
      (continuous_snd : Continuous
        (fun p : (Fin nIn → ℝ) × (Fin (vWidth 0) → ℝ) ↦ p.2)))
    hσ₁ hσ₂

/-- A gated PICNN `Optimization.PicnnGated` with continuous activations `σ₁`, `σ₂`, `σ₃`, convex
nondecreasing `σ₂`, nonnegative `σ₃`, nonnegative convex weights, and `μ`-integrable slices defines
an admissible dual potential `IsDualPotential` on Euclidean spaces (`sec:ICNN`, `[AmoXuKol17]`). -/
theorem isDualPotential_picnnGated_evalScalar {k nIn : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnGated nIn 1 hWidth vWidth)
    (μ : Measure (EuclideanSpace ℝ (Fin nIn)))
    {σ₁ σ₂ σ₃ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) (hσ₃ : Continuous σ₃)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (hσ₃_nonneg : ∀ t, 0 ≤ σ₃ t)
    (hint : ∀ y : EuclideanSpace ℝ (Fin (vWidth 0)),
      Integrable (fun x : EuclideanSpace ℝ (Fin nIn) ↦
        net.evalScalar σ₁ σ₂ σ₃ x.ofLp y.ofLp) μ) :
    IsDualPotential μ (fun x : EuclideanSpace ℝ (Fin nIn) ↦
      fun y : EuclideanSpace ℝ (Fin (vWidth 0)) ↦ net.evalScalar σ₁ σ₂ σ₃ x.ofLp y.ofLp) := by
  rw [isDualPotential_iff]
  refine ⟨?_, fun y ↦ ?_, hint⟩
  · have hfx : ∀ j : Fin nIn, Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
        EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.1.ofLp j) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin nIn ↦ ℝ) j).comp
        (continuous_fst : Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.1))
    have hfy : ∀ j : Fin (vWidth 0), Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
        EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.2.ofLp j) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (vWidth 0) ↦ ℝ) j).comp
        (continuous_snd : Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.2))
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
        EuclideanSpace ℝ (Fin (vWidth 0)) ↦ net.evalScalar σ₁ σ₂ σ₃ p.1.ofLp p.2.ofLp) :=
      continuous_picnnGated_evalScalar_comp net hfx hfy hσ₁ hσ₂ hσ₃
    change Measurable (fun p : EuclideanSpace ℝ (Fin nIn) ×
      EuclideanSpace ℝ (Fin (vWidth 0)) ↦ net.evalScalar σ₁ σ₂ σ₃ p.1.ofLp p.2.ofLp)
    exact hcont.measurable
  · have hconv := (net.convexOn_evalScalar (σ₁ := σ₁) y.ofLp hW hσ₂_conv hσ₂_mono
      hσ₃_nonneg).comp_linearMap (WithLp.linearEquiv 2 ℝ (Fin nIn → ℝ)).toLinearMap
    rw [Set.preimage_univ] at hconv
    have heq :
        ((fun x' ↦ net.evalScalar σ₁ σ₂ σ₃ x' y.ofLp) ∘
          (WithLp.linearEquiv 2 ℝ (Fin nIn → ℝ)).toLinearMap) =
          fun x : EuclideanSpace ℝ (Fin nIn) ↦ net.evalScalar σ₁ σ₂ σ₃ x.ofLp y.ofLp := by
      funext x
      rw [Function.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv]
    rwa [heq] at hconv

/-- An additive PICNN `Optimization.PicnnAdditive` with continuous activations `σ₁`, `σ₂`, convex
nondecreasing `σ₂`, nonnegative convex weights, and `μ`-integrable slices defines an admissible
dual potential `IsDualPotential` on Euclidean spaces (`sec:ICNN`, `[AmoXuKol17]`). -/
theorem isDualPotential_picnnAdditive_evalScalar {k nIn : ℕ}
    {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
    (net : Optimization.PicnnAdditive nIn 1 hWidth vWidth)
    (μ : Measure (EuclideanSpace ℝ (Fin nIn)))
    {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (hint : ∀ y : EuclideanSpace ℝ (Fin (vWidth 0)),
      Integrable (fun x : EuclideanSpace ℝ (Fin nIn) ↦
        net.evalScalar σ₁ σ₂ x.ofLp y.ofLp) μ) :
    IsDualPotential μ (fun x : EuclideanSpace ℝ (Fin nIn) ↦
      fun y : EuclideanSpace ℝ (Fin (vWidth 0)) ↦ net.evalScalar σ₁ σ₂ x.ofLp y.ofLp) := by
  rw [isDualPotential_iff]
  refine ⟨?_, fun y ↦ ?_, hint⟩
  · have hfx : ∀ j : Fin nIn, Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
        EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.1.ofLp j) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin nIn ↦ ℝ) j).comp
        (continuous_fst : Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.1))
    have hfy : ∀ j : Fin (vWidth 0), Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
        EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.2.ofLp j) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (vWidth 0) ↦ ℝ) j).comp
        (continuous_snd : Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (vWidth 0)) ↦ p.2))
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin nIn) ×
        EuclideanSpace ℝ (Fin (vWidth 0)) ↦ net.evalScalar σ₁ σ₂ p.1.ofLp p.2.ofLp) :=
      continuous_picnnAdditive_evalScalar_comp net hfx hfy hσ₁ hσ₂
    change Measurable (fun p : EuclideanSpace ℝ (Fin nIn) ×
      EuclideanSpace ℝ (Fin (vWidth 0)) ↦ net.evalScalar σ₁ σ₂ p.1.ofLp p.2.ofLp)
    exact hcont.measurable
  · have hconv := (net.convexOn_evalScalar (σ₁ := σ₁) y.ofLp hW hσ₂_conv hσ₂_mono).comp_linearMap
      (WithLp.linearEquiv 2 ℝ (Fin nIn → ℝ)).toLinearMap
    rw [Set.preimage_univ] at hconv
    have heq :
        ((fun x' ↦ net.evalScalar σ₁ σ₂ x' y.ofLp) ∘
          (WithLp.linearEquiv 2 ℝ (Fin nIn → ℝ)).toLinearMap) =
          fun x : EuclideanSpace ℝ (Fin nIn) ↦ net.evalScalar σ₁ σ₂ x.ofLp y.ofLp := by
      funext x
      rw [Function.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv]
    rwa [heq] at hconv

/-- Non-degenerate joint-hypothesis witness for `isDualPotential_picnnGated_evalScalar`
(`sec:ICNN`, `[AmoXuKol17]`): on a concrete gated 2-layer ReLU `PicnnGated` on `ℝ²` with
nontrivial nonnegative convex weights and the non-zero finite Lebesgue measure restricted to the
closed unit ball, the network defines an admissible dual potential `IsDualPotential` that is
non-constant in `x`. -/
theorem picnnGated_isDualPotential_witness :
    let net : Optimization.PicnnGated (k := 1) 2 1 (fun _ ↦ 2) (fun _ ↦ 2) :=
      { auxWeight := fun _ ↦ 1
        auxBias := fun _ ↦ 0
        firstSkip := 1
        firstAuxToHid := 1
        firstBias := 0
        firstXGateWeight := 0
        firstXGateBias := 1
        interWeight := fun _ ↦ 1
        interSkip := fun _ ↦ 0
        interAuxToHid := fun _ ↦ 0
        interBias := fun _ ↦ 0
        interHGateWeight := fun _ ↦ 0
        interHGateBias := fun _ ↦ 1
        interXGateWeight := fun _ ↦ 0
        interXGateBias := 1
        outWeight := Matrix.of fun _ _ ↦ (1 : ℝ)
        outSkip := 0
        outAuxToHid := 0
        outBias := 0 }
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ net.evalScalar Real.relu Real.relu Real.relu x.ofLp y.ofLp
    net.IsNonnegWeights ∧
    net.interWeight 0 ≠ 0 ∧
    IsFiniteMeasure μ ∧
    μ Set.univ ≠ 0 ∧
    IsDualPotential μ f ∧
    f (WithLp.toLp 2 (fun _ ↦ 1)) 0 ≠ f 0 0 := by
  intro net μ f
  have hW : net.IsNonnegWeights := by
    rw [Optimization.PicnnGated.isNonnegWeights_iff]
    refine ⟨fun _ i j ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp only [net]
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · dsimp only [net]
      rw [Matrix.of_apply]
      norm_num
  have hinter_ne : net.interWeight 0 ≠ 0 := by
    intro h0
    have h00 : net.interWeight 0 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      congrFun (congrFun h0 0) 0
    dsimp only [net] at h00
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hfin : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_restrict]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_ne_top
  have hne_zero : μ Set.univ ≠ 0 := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact (Metric.measure_closedBall_pos
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 zero_lt_one).ne'
  have hint : ∀ y : EuclideanSpace ℝ (Fin 2), Integrable (fun x ↦ f x y) μ := fun y ↦ by
    have hfx : ∀ j : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j) :=
      fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j
    have hfy : ∀ j : Fin 2, Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp j) :=
      fun _ ↦ continuous_const
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x y) := by
      dsimp only [f]
      exact continuous_picnnGated_evalScalar_comp net hfx hfy
        Real.continuous_relu Real.continuous_relu Real.continuous_relu
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hdual : IsDualPotential μ f :=
    isDualPotential_picnnGated_evalScalar net μ
      Real.continuous_relu Real.continuous_relu Real.continuous_relu hW
      Optimization.convexOn_relu Real.relu_mono Real.relu_nonneg hint
  have hgate1 : net.evalFirstXGate 0 = 1 := by
    rw [Optimization.PicnnGated.evalFirstXGate_def]
    simp only [net, Matrix.zero_mulVec, zero_add]
  have hhgate : net.evalInterHGate Real.relu Real.relu 0 0 = 1 := by
    funext i
    rw [Optimization.PicnnGated.evalInterHGate_apply]
    simp only [net, Matrix.zero_mulVec, zero_add, Pi.one_apply]
    exact Real.relu_of_nonneg zero_le_one
  have hval : ∀ x : Fin 2 → ℝ,
      net.evalScalar Real.relu Real.relu Real.relu x 0 = Real.relu (x 0) + Real.relu (x 1) :=
    fun x ↦ by
      rw [Optimization.PicnnGated.evalScalar_def, Optimization.PicnnGated.eval_apply,
        show Fin.last 1 = (0 : Fin 1).succ from rfl, Optimization.PicnnGated.evalHidden_succ,
        show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Optimization.PicnnGated.evalHidden_zero,
        hgate1, hhgate]
      simp only [net, Optimization.hadamard_one_right, Matrix.one_mulVec, Matrix.zero_mulVec,
        Pi.add_apply, Pi.zero_apply, add_zero]
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp only [Matrix.of_apply, one_mul]
      rw [Real.relu_of_nonneg (Real.relu_nonneg (x 0)),
        Real.relu_of_nonneg (Real.relu_nonneg (x 1))]
  have hne : f (WithLp.toLp 2 (fun _ ↦ 1)) 0 ≠ f 0 0 := by
    dsimp only [f]
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, hval, hval]
    simp only [Pi.zero_apply, Real.relu_def]
    norm_num
  exact ⟨hW, hinter_ne, hfin, hne_zero, hdual, hne⟩

/-- Non-degenerate joint-hypothesis witness for `isDualPotential_picnnAdditive_evalScalar`
(`sec:ICNN`, `[AmoXuKol17]`): on a concrete 2-layer ReLU `PicnnAdditive` on `ℝ²` with nontrivial
nonnegative convex weights and the non-zero finite Lebesgue measure restricted to the closed unit
ball, the network defines an admissible dual potential `IsDualPotential` that is non-constant in
`x`. -/
theorem picnnAdditive_isDualPotential_witness :
    let net : Optimization.PicnnAdditive (k := 1) 2 1 (fun _ ↦ 2) (fun _ ↦ 2) :=
      { auxWeight := fun _ ↦ 1
        auxBias := fun _ ↦ 0
        firstSkip := 1
        firstAuxToHid := 1
        firstBias := 0
        interWeight := fun _ ↦ 1
        interSkip := fun _ ↦ 0
        interAuxToHid := fun _ ↦ 0
        interBias := fun _ ↦ 0
        outWeight := Matrix.of fun _ _ ↦ (1 : ℝ)
        outSkip := 0
        outAuxToHid := 0
        outBias := 0 }
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ net.evalScalar Real.relu Real.relu x.ofLp y.ofLp
    net.IsNonnegWeights ∧
    net.interWeight 0 ≠ 0 ∧
    IsFiniteMeasure μ ∧
    μ Set.univ ≠ 0 ∧
    IsDualPotential μ f ∧
    f (WithLp.toLp 2 (fun _ ↦ 1)) 0 ≠ f 0 0 := by
  intro net μ f
  have hW : net.IsNonnegWeights := by
    rw [Optimization.PicnnAdditive.isNonnegWeights_iff]
    refine ⟨fun _ i j ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp only [net]
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · dsimp only [net]
      rw [Matrix.of_apply]
      norm_num
  have hinter_ne : net.interWeight 0 ≠ 0 := by
    intro h0
    have h00 : net.interWeight 0 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      congrFun (congrFun h0 0) 0
    dsimp only [net] at h00
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hfin : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_restrict]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_ne_top
  have hne_zero : μ Set.univ ≠ 0 := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact (Metric.measure_closedBall_pos
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 zero_lt_one).ne'
  have hint : ∀ y : EuclideanSpace ℝ (Fin 2), Integrable (fun x ↦ f x y) μ := fun y ↦ by
    have hfx : ∀ j : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j) :=
      fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j
    have hfy : ∀ j : Fin 2, Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp j) :=
      fun _ ↦ continuous_const
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x y) := by
      dsimp only [f]
      exact continuous_picnnAdditive_evalScalar_comp net hfx hfy
        Real.continuous_relu Real.continuous_relu
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hdual : IsDualPotential μ f :=
    isDualPotential_picnnAdditive_evalScalar net μ
      Real.continuous_relu Real.continuous_relu hW
      Optimization.convexOn_relu Real.relu_mono hint
  have hval : ∀ x : Fin 2 → ℝ,
      net.evalScalar Real.relu Real.relu x 0 = Real.relu (x 0) + Real.relu (x 1) := fun x ↦ by
    rw [Optimization.PicnnAdditive.evalScalar_def, Optimization.PicnnAdditive.eval_apply,
      show Fin.last 1 = (0 : Fin 1).succ from rfl, Optimization.PicnnAdditive.evalHidden_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Optimization.PicnnAdditive.evalHidden_zero]
    simp only [net, Matrix.one_mulVec, Matrix.zero_mulVec,
      Pi.add_apply, Pi.zero_apply, add_zero]
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.of_apply, one_mul]
    rw [Real.relu_of_nonneg (Real.relu_nonneg (x 0)),
      Real.relu_of_nonneg (Real.relu_nonneg (x 1))]
  have hne : f (WithLp.toLp 2 (fun _ ↦ 1)) 0 ≠ f 0 0 := by
    dsimp only [f]
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, hval, hval]
    simp only [Pi.zero_apply, Real.relu_def]
    norm_num
  exact ⟨hW, hinter_ne, hfin, hne_zero, hdual, hne⟩

end PICNNDualPotential

/-! ### 3. Min-Max Fenchel Conjugate Reformulation (`eq:J-ICNN`) -/

section MinMaxConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [MeasurableSpace F]

/-- Min-max ICNN dual objective (`eq:J-ICNN`, lines 512–516):
`𝔼_{(X,Y) ∼ P_X ⊗ P_Y}[f(X, Y)] + 𝔼_{(X,Y) ∼ P_{XY}}[⟪∇_x g(X, Y), X⟫ - f(∇_x g(X, Y), Y)]`. -/
def icnnMinMaxObj (P_X : Measure E) (P_Y : Measure F) (P_XY : Measure (E × F))
    (f g : E → F → ℝ) : ℝ :=
  (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) +
    (∫ p, (⟪gradient (fun x ↦ g x p.2) p.1, p.1⟫ - f (gradient (fun x ↦ g x p.2) p.1) p.2) ∂P_XY)

/-- Definitional unfolding of `icnnMinMaxObj`. -/
theorem icnnMinMaxObj_def (P_X : Measure E) (P_Y : Measure F) (P_XY : Measure (E × F))
    (f g : E → F → ℝ) :
    icnnMinMaxObj P_X P_Y P_XY f g =
      (∫ p, f p.1 p.2 ∂(P_X.prod P_Y)) +
        (∫ p, (⟪gradient (fun x ↦ g x p.2) p.1, p.1⟫ -
          f (gradient (fun x ↦ g x p.2) p.1) p.2) ∂P_XY) := by rw [icnnMinMaxObj]

/-- Weak lower bound (`eq:J-ICNN`): for every candidate potential `g`, `icnnMinMaxObj` is bounded
above by the Monge–Kantorovich dual objective `mkDualObj P_X P_Y P_XY f`. -/
theorem icnnMinMaxObj_le_mkDualObj {P_X : Measure E} {P_Y : Measure F} {P_XY : Measure (E × F)}
    {f g : E → F → ℝ}
    (hg_int : Integrable
      (fun p : E × F ↦ ⟪gradient (fun x ↦ g x p.2) p.1, p.1⟫ -
        f (gradient (fun x ↦ g x p.2) p.1) p.2) P_XY)
    (hf_conj_int :
      Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) P_XY)
    (h_fin : ∀ᵐ p ∂P_XY, realPartialFenchelConjugate f p.1 p.2 ≠ ⊤) :
    icnnMinMaxObj P_X P_Y P_XY f g ≤ mkDualObj P_X P_Y P_XY f := by
  rw [icnnMinMaxObj_def, mkDualObj_def]
  refine add_le_add le_rfl (integral_mono_ae hg_int hf_conj_int ?_)
  filter_upwards [h_fin] with p hp
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate
    (B := innerₗ E) (f := fun z ↦ (f z p.2 : EReal))
    (x := gradient (fun x ↦ g x p.2) p.1) (y := p.1) (EReal.coe_ne_top _) hp
  rw [innerₗ_apply_apply, EReal.toReal_coe, ← realPartialFenchelConjugate_def] at hfy
  linarith

/-- Exact attainment of the inner supremum in `eq:J-ICNN`: whenever `P_XY`-almost surely
`p.1 ∈ ∂_x f(∇_x g(p.1, p.2), p.2)`, `icnnMinMaxObj P_X P_Y P_XY f g` equals
`mkDualObj P_X P_Y P_XY f`. -/
theorem icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential
    {P_X : Measure E} {P_Y : Measure F} {P_XY : Measure (E × F)} {f g : E → F → ℝ}
    (hsub : ∀ᵐ p ∂P_XY,
      p.1 ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z p.2 : EReal))
        (gradient (fun x ↦ g x p.2) p.1)) :
    icnnMinMaxObj P_X P_Y P_XY f g = mkDualObj P_X P_Y P_XY f := by
  rw [icnnMinMaxObj_def, mkDualObj_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hsub] with p hp
  have heq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hp
  rw [innerₗ_apply_apply, EReal.toReal_coe, ← realPartialFenchelConjugate_def] at heq
  linarith

/-- Dual-subgradient attainment of `eq:J-ICNN` (`main.tex` lines 512–516): for a continuous convex
potential `f(·, y)`, if `∇_x g(p.1, p.2) ∈ ∂_x f^*(p.1, p.2)` `P_XY`-almost surely, then
`icnnMinMaxObj P_X P_Y P_XY f g = mkDualObj P_X P_Y P_XY f`. -/
theorem icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential_conjugate
    {P_X : Measure E} {P_Y : Measure F} {P_XY : Measure (E × F)} {f g : E → F → ℝ}
    (hf_conv : ∀ y, ConvexOn ℝ Set.univ (fun z ↦ f z y))
    (hf_cont : ∀ y, Continuous (fun z ↦ f z y))
    (hsub : ∀ᵐ p ∂P_XY,
      gradient (fun x ↦ g x p.2) p.1 ∈
        TauCeti.subdifferential (innerₗ E).flip
          (fun x ↦ realPartialFenchelConjugate f x p.2) p.1) :
    icnnMinMaxObj P_X P_Y P_XY f g = mkDualObj P_X P_Y P_XY f := by
  refine icnnMinMaxObj_eq_mkDualObj_of_mem_subdifferential ?_
  filter_upwards [hsub] with p hp
  have hepi : Convex ℝ {q : E × ℝ | ((f q.1 p.2 : ℝ) : EReal) ≤ (q.2 : EReal)} := by
    have h0 := (hf_conv p.2).convex_epigraph
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using h0
  have hlsc : LowerSemicontinuous (fun z : E ↦ (f z p.2 : EReal)) :=
    (continuous_coe_real_ereal.comp (hf_cont p.2)).lowerSemicontinuous
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ E).flip.flip
        (TauCeti.fenchelConjugate (innerₗ E).flip (fun z ↦ (f z p.2 : EReal)))
        (gradient (fun x ↦ g x p.2) p.1) =
        (f (gradient (fun x ↦ g x p.2) p.1) p.2 : EReal) := by
    conv_lhs => rw [flip_innerₗ, flip_innerₗ]
    exact congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hepi hlsc
        (fun _ ↦ EReal.coe_ne_bot _)) (gradient (fun x ↦ g x p.2) p.1)
  have hp' :
      gradient (fun x ↦ g x p.2) p.1 ∈
        TauCeti.subdifferential (innerₗ E).flip.flip
          (TauCeti.fenchelConjugate (innerₗ E).flip (fun z ↦ (f z p.2 : EReal))) p.1 := by
    have hp1 :
        gradient (fun x ↦ g x p.2) p.1 ∈
          TauCeti.subdifferential (innerₗ E).flip
            (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z p.2 : EReal))) p.1 := by
      simpa only [realPartialFenchelConjugate_def] using hp
    conv_lhs => rw [flip_innerₗ]
    exact hp1
  have hmem :=
    (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E).flip hbiconj).mp hp'
  rwa [flip_innerₗ] at hmem

end MinMaxConjugate

/-! ### 4. Quadratic-ReLU ICNN and Bimodal Gaussian Mixture Posterior (`sec:numerics`) -/

section NumericalExample

/-- Single-layer quadratic-ReLU ICNN `f(x, y) = ∑_{k=1}^K W_k (W^x_k x + W^y_k y + b_k)_+^2`
(`main.tex` line 649). -/
def quadReluIcnn {K : ℕ} (W Wx Wy b : Fin K → ℝ) (x y : ℝ) : ℝ :=
  ∑ k : Fin K, W k * (max (Wx k * x + Wy k * y + b k) 0) ^ 2

/-- Definitional unfolding of `quadReluIcnn`. -/
theorem quadReluIcnn_def {K : ℕ} (W Wx Wy b : Fin K → ℝ) (x y : ℝ) :
    quadReluIcnn W Wx Wy b x y =
      ∑ k : Fin K, W k * (max (Wx k * x + Wy k * y + b k) 0) ^ 2 := by rw [quadReluIcnn]

private lemma convexOn_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ k ∈ s, ConvexOn ℝ Set.univ (g k)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ k ∈ s, g k x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ k ∈ insert a s, g k x) = fun x ↦ g a x + ∑ k ∈ s, g k x := by
      funext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private lemma convexOn_sq_relu_affine (wx wy b y : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (max (wx * x + wy * y + b) 0) ^ 2) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
  set u := max (wx * x₁ + wy * y + b) 0
  set v := max (wx * x₂ + wy * y + b) 0
  set w := max (wx * (a • x₁ + c • x₂) + wy * y + b) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hw0 : 0 ≤ w := le_max_right _ _
  have hlin : wx * (a • x₁ + c • x₂) + wy * y + b =
      a * (wx * x₁ + wy * y + b) + c * (wx * x₂ + wy * y + b) := by
    simp only [smul_eq_mul]
    have hb : b = a * b + c * b := by rw [← add_mul, hac, one_mul]
    have hwy : wy * y = a * (wy * y) + c * (wy * y) := by rw [← add_mul, hac, one_mul]
    calc wx * (a * x₁ + c * x₂) + wy * y + b
        = wx * (a * x₁ + c * x₂) + (a * (wy * y) + c * (wy * y)) + (a * b + c * b) := by
          rw [← hwy, ← hb]
      _ = a * (wx * x₁ + wy * y + b) + c * (wx * x₂ + wy * y + b) := by ring
  have hw_le : w ≤ a * u + c * v := by
    refine max_le ?_ (by positivity)
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
  have hsq1 : w ^ 2 ≤ (a * u + c * v) ^ 2 := by nlinarith
  have hsq2 : (a * u + c * v) ^ 2 ≤ a * u ^ 2 + c * v ^ 2 := by
    have hdiff : a * u ^ 2 + c * v ^ 2 - (a * u + c * v) ^ 2 = a * c * (u - v) ^ 2 := by
      calc a * u ^ 2 + c * v ^ 2 - (a * u + c * v) ^ 2
          = (a * 1) * u ^ 2 + (c * 1) * v ^ 2 - (a * u + c * v) ^ 2 := by ring
        _ = (a * (a + c)) * u ^ 2 + (c * (a + c)) * v ^ 2 - (a * u + c * v) ^ 2 := by rw [hac]
        _ = a * c * (u - v) ^ 2 := by ring
    have hnonneg : 0 ≤ a * c * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hc) (sq_nonneg _)
    linarith
  dsimp only [smul_eq_mul]
  exact hsq1.trans hsq2

/-- Global convexity of the single-layer quadratic-ReLU ICNN `quadReluIcnn` in `x` whenever
all outer weights `W_k ≥ 0` (`main.tex` line 651). -/
theorem convexOn_quadReluIcnn {K : ℕ} {W : Fin K → ℝ} (hW : ∀ k, 0 ≤ W k)
    (Wx Wy b : Fin K → ℝ) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ quadReluIcnn W Wx Wy b x y) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ConvexOn ℝ Set.univ (fun x ↦ W k * (max (Wx k * x + Wy k * y + b k) 0) ^ 2) :=
    fun k _ ↦ (convexOn_sq_relu_affine (Wx k) (Wy k) (b k) y).smul (hW k)
  simpa only [quadReluIcnn_def] using convexOn_sum Finset.univ hterm

/-- Symmetric bimodal Gaussian mixture prior density
`p_X(x) = (1/2) N(x | -1, σ^2) + (1/2) N(x | +1, σ^2)` (`main.tex` line 643). -/
def bimodalPriorDensity (σsq : ℝ≥0) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianPDFReal (-1) σsq x + (1 / 2 : ℝ) * gaussianPDFReal 1 σsq x

/-- Definitional unfolding of `bimodalPriorDensity`. -/
theorem bimodalPriorDensity_def (σsq : ℝ≥0) (x : ℝ) :
    bimodalPriorDensity σsq x =
      (1 / 2 : ℝ) * gaussianPDFReal (-1) σsq x +
        (1 / 2 : ℝ) * gaussianPDFReal 1 σsq x := by rw [bimodalPriorDensity]

/-- Marginal observation density
`p_Y(y) = (1/2) N(y | -1, σ^2 + σ_w^2) + (1/2) N(y | +1, σ^2 + σ_w^2)`
under `Y = X + σ_w W`. -/
def bimodalMarginalYDensity (σsq σwsq : ℝ≥0) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianPDFReal (-1) (σsq + σwsq) y +
    (1 / 2 : ℝ) * gaussianPDFReal 1 (σsq + σwsq) y

/-- Definitional unfolding of `bimodalMarginalYDensity`. -/
theorem bimodalMarginalYDensity_def (σsq σwsq : ℝ≥0) (y : ℝ) :
    bimodalMarginalYDensity σsq σwsq y =
      (1 / 2 : ℝ) * gaussianPDFReal (-1) (σsq + σwsq) y +
        (1 / 2 : ℝ) * gaussianPDFReal 1 (σsq + σwsq) y := by rw [bimodalMarginalYDensity]

/-- Conjugate Gaussian posterior variance `σ_post^2 = σ^2 σ_w^2 / (σ^2 + σ_w^2)`. -/
def bimodalPostVar (σsq σwsq : ℝ≥0) : ℝ≥0 :=
  (σsq * σwsq) / (σsq + σwsq)

/-- Definitional unfolding of `bimodalPostVar`. -/
theorem bimodalPostVar_def (σsq σwsq : ℝ≥0) :
    bimodalPostVar σsq σwsq = (σsq * σwsq) / (σsq + σwsq) := by rw [bimodalPostVar]

/-- Conjugate Gaussian posterior component mean `(σ_w^2 μ + σ^2 y) / (σ^2 + σ_w^2)`. -/
def bimodalPostMean (μ : ℝ) (σsq σwsq : ℝ≥0) (y : ℝ) : ℝ :=
  ((σwsq : ℝ) * μ + (σsq : ℝ) * y) / ((σsq : ℝ) + (σwsq : ℝ))

/-- Definitional unfolding of `bimodalPostMean`. -/
theorem bimodalPostMean_def (μ : ℝ) (σsq σwsq : ℝ≥0) (y : ℝ) :
    bimodalPostMean μ σsq σwsq y =
      ((σwsq : ℝ) * μ + (σsq : ℝ) * y) / ((σsq : ℝ) + (σwsq : ℝ)) := by rw [bimodalPostMean]

/-- Posterior mixture weight `w_μ(y) = ((1/2) N(y | μ, σ^2 + σ_w^2)) / p_Y(y)` for
component `μ`. -/
def bimodalPosteriorWeight (σsq σwsq : ℝ≥0) (μ y : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * gaussianPDFReal μ (σsq + σwsq) y) / bimodalMarginalYDensity σsq σwsq y

/-- Definitional unfolding of `bimodalPosteriorWeight`. -/
theorem bimodalPosteriorWeight_def (σsq σwsq : ℝ≥0) (μ y : ℝ) :
    bimodalPosteriorWeight σsq σwsq μ y =
      ((1 / 2 : ℝ) * gaussianPDFReal μ (σsq + σwsq) y) /
        bimodalMarginalYDensity σsq σwsq y := by rw [bimodalPosteriorWeight]

/-- Exact Bayes posterior density `p_{X|Y}(x | y) = p_X(x) N(y | x, σ_w^2) / p_Y(y)` for the
bimodal Gaussian mixture model (`main.tex` lines 87, 643–646). -/
def bimodalPosteriorDensity (σsq σwsq : ℝ≥0) (x y : ℝ) : ℝ :=
  (bimodalPriorDensity σsq x * gaussianPDFReal x σwsq y) / bimodalMarginalYDensity σsq σwsq y

/-- Definitional unfolding of `bimodalPosteriorDensity`. -/
theorem bimodalPosteriorDensity_def (σsq σwsq : ℝ≥0) (x y : ℝ) :
    bimodalPosteriorDensity σsq σwsq x y =
      (bimodalPriorDensity σsq x * gaussianPDFReal x σwsq y) /
        bimodalMarginalYDensity σsq σwsq y := by rw [bimodalPosteriorDensity]

private lemma gaussianPDFReal_mul_gaussianPDFReal (μ x y : ℝ) {σsq σwsq : ℝ≥0}
    (hσ : σsq ≠ 0) (hσw : σwsq ≠ 0) :
    gaussianPDFReal μ σsq x * gaussianPDFReal x σwsq y =
      gaussianPDFReal μ (σsq + σwsq) y *
        gaussianPDFReal (bimodalPostMean μ σsq σwsq y) (bimodalPostVar σsq σwsq) x := by
  have ha : (0 : ℝ) < σsq := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hb : (0 : ℝ) < σwsq := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσw)
  have hab : (0 : ℝ) < (σsq : ℝ) + (σwsq : ℝ) := by positivity
  simp only [gaussianPDFReal_def, bimodalPostMean_def, bimodalPostVar_def,
    NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
  have hnorm : (√(2 * Real.pi * (σsq : ℝ)))⁻¹ * (√(2 * Real.pi * (σwsq : ℝ)))⁻¹ =
      (√(2 * Real.pi * ((σsq : ℝ) + (σwsq : ℝ))))⁻¹ *
        (√(2 * Real.pi * ((σsq : ℝ) * (σwsq : ℝ) / ((σsq : ℝ) + (σwsq : ℝ)))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp [hab.ne']
  have hexp : -(x - μ) ^ 2 / (2 * (σsq : ℝ)) + -(y - x) ^ 2 / (2 * (σwsq : ℝ)) =
      -(y - μ) ^ 2 / (2 * ((σsq : ℝ) + (σwsq : ℝ))) +
        -(x - ((σwsq : ℝ) * μ + (σsq : ℝ) * y) / ((σsq : ℝ) + (σwsq : ℝ))) ^ 2 /
          (2 * ((σsq : ℝ) * (σwsq : ℝ) / ((σsq : ℝ) + (σwsq : ℝ)))) := by
    field_simp [ha.ne', hb.ne', hab.ne']
    ring
  calc (√(2 * Real.pi * (σsq : ℝ)))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * (σsq : ℝ))) *
        ((√(2 * Real.pi * (σwsq : ℝ)))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * (σwsq : ℝ))))
      = ((√(2 * Real.pi * (σsq : ℝ)))⁻¹ * (√(2 * Real.pi * (σwsq : ℝ)))⁻¹) *
          (Real.exp (-(x - μ) ^ 2 / (2 * (σsq : ℝ))) *
            Real.exp (-(y - x) ^ 2 / (2 * (σwsq : ℝ)))) := by ring
    _ = ((√(2 * Real.pi * ((σsq : ℝ) + (σwsq : ℝ))))⁻¹ *
          (√(2 * Real.pi * ((σsq : ℝ) * (σwsq : ℝ) / ((σsq : ℝ) + (σwsq : ℝ)))))⁻¹) *
          Real.exp (-(x - μ) ^ 2 / (2 * (σsq : ℝ)) + -(y - x) ^ 2 / (2 * (σwsq : ℝ))) := by
        rw [hnorm, ← Real.exp_add]
    _ = (√(2 * Real.pi * ((σsq : ℝ) + (σwsq : ℝ))))⁻¹ *
          Real.exp (-(y - μ) ^ 2 / (2 * ((σsq : ℝ) + (σwsq : ℝ)))) *
          ((√(2 * Real.pi * ((σsq : ℝ) * (σwsq : ℝ) / ((σsq : ℝ) + (σwsq : ℝ)))))⁻¹ *
            Real.exp (-(x - ((σwsq : ℝ) * μ + (σsq : ℝ) * y) / ((σsq : ℝ) + (σwsq : ℝ))) ^ 2 /
              (2 * ((σsq : ℝ) * (σwsq : ℝ) / ((σsq : ℝ) + (σwsq : ℝ)))))) := by
        rw [hexp, Real.exp_add]
        ring

private lemma bimodalMarginalYDensity_pos {σsq σwsq : ℝ≥0} (hσ : σsq ≠ 0) (y : ℝ) :
    0 < bimodalMarginalYDensity σsq σwsq y := by
  have hsum_ne : σsq + σwsq ≠ 0 := by
    intro h
    exact hσ (add_eq_zero.mp h).1
  rw [bimodalMarginalYDensity_def]
  have h1 := gaussianPDFReal_pos (-1) (σsq + σwsq) y hsum_ne
  have h2 := gaussianPDFReal_pos 1 (σsq + σwsq) y hsum_ne
  linarith

/-- The two posterior mixture weights `bimodalPosteriorWeight σsq σwsq (-1) y` and
`bimodalPosteriorWeight σsq σwsq 1 y` sum to `1` for every observation `y`. -/
theorem bimodalPosteriorWeight_add_eq_one {σsq σwsq : ℝ≥0} (hσ : σsq ≠ 0) (y : ℝ) :
    bimodalPosteriorWeight σsq σwsq (-1) y + bimodalPosteriorWeight σsq σwsq 1 y = 1 := by
  have hpos := bimodalMarginalYDensity_pos (σwsq := σwsq) hσ y
  rw [bimodalPosteriorWeight_def, bimodalPosteriorWeight_def, ← add_div,
    ← bimodalMarginalYDensity_def, div_self hpos.ne']

/-- Exact closed-form Bayes posterior density formula for the bimodal Gaussian mixture prior
`0.5 N(-1, σ^2) + 0.5 N(+1, σ^2)` with additive Gaussian observation `Y = X + σ_w W`
(`main.tex` lines 87, 643–646). -/
theorem bimodalPosteriorDensity_eq {σsq σwsq : ℝ≥0} (hσ : σsq ≠ 0) (hσw : σwsq ≠ 0) (x y : ℝ) :
    bimodalPosteriorDensity σsq σwsq x y =
      bimodalPosteriorWeight σsq σwsq (-1) y *
        gaussianPDFReal (bimodalPostMean (-1) σsq σwsq y) (bimodalPostVar σsq σwsq) x +
      bimodalPosteriorWeight σsq σwsq 1 y *
        gaussianPDFReal (bimodalPostMean 1 σsq σwsq y) (bimodalPostVar σsq σwsq) x := by
  rw [bimodalPosteriorDensity_def, bimodalPriorDensity_def, add_mul, mul_assoc, mul_assoc,
    gaussianPDFReal_mul_gaussianPDFReal (-1) x y hσ hσw,
    gaussianPDFReal_mul_gaussianPDFReal 1 x y hσ hσw,
    add_div, bimodalPosteriorWeight_def, bimodalPosteriorWeight_def]
  ring

/-- The bimodal Bayes posterior density `bimodalPosteriorDensity σsq σwsq · y` integrates to `1`
with respect to Lebesgue measure on `ℝ` for every observation `y`. -/
theorem integral_bimodalPosteriorDensity_eq_one {σsq σwsq : ℝ≥0}
    (hσ : σsq ≠ 0) (hσw : σwsq ≠ 0) (y : ℝ) :
    ∫ x, bimodalPosteriorDensity σsq σwsq x y = 1 := by
  have hvar_ne : bimodalPostVar σsq σwsq ≠ 0 := by
    rw [bimodalPostVar_def]
    exact div_ne_zero (mul_ne_zero hσ hσw) (by intro h; exact hσ (add_eq_zero.mp h).1)
  have hfun : (fun x ↦ bimodalPosteriorDensity σsq σwsq x y) =
      fun x ↦ bimodalPosteriorWeight σsq σwsq (-1) y *
          gaussianPDFReal (bimodalPostMean (-1) σsq σwsq y) (bimodalPostVar σsq σwsq) x +
        bimodalPosteriorWeight σsq σwsq 1 y *
          gaussianPDFReal (bimodalPostMean 1 σsq σwsq y) (bimodalPostVar σsq σwsq) x :=
    funext fun x ↦ bimodalPosteriorDensity_eq hσ hσw x y
  rw [hfun,
    integral_add ((integrable_gaussianPDFReal _ _).const_mul _)
      ((integrable_gaussianPDFReal _ _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ hvar_ne, integral_gaussianPDFReal_eq_one _ hvar_ne,
    mul_one, mul_one, bimodalPosteriorWeight_add_eq_one hσ y]

end NumericalExample

end Papers.arxiv_2203_11869
