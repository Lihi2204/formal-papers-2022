module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.DensityRegularity.CameronMartin
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2208_14987.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Infinite-Dimensional Product Gaussian Space and Cameron–Martin Shift

Constructs the concrete infinite-dimensional product Gaussian space
$(\Omega, P) = (\mathbb{R}^{\mathbb{N}}, \gamma^{\otimes \mathbb{N}})$ with
$\gamma = \mathcal{N}(0, 1)$, a linear isonormal Gaussian process `piLpIsonormal` over
$L^2(\mathbb{R})$, Cameron–Martin quasi-invariance for shifts along $L^2(\mathbb{R})$, and an
exact `IsCameronMartinShift` witness `exists_isCameronMartinShift_lpReal` on the cylindrical
linear dual.

## Main declarations

* `piGaussianMeasure`, `exists_hilbertBasis_lpReal`, `piGaussianShift`, `piLpIsonormal`,
  `isIsonormalProcess_piLpIsonormal`, `measurable_piGaussianShift`,
  `piLpIsonormal_piGaussianShift_ae`: infinite-dimensional product Gaussian space and linear
  isonormal process over $L^2(\mathbb{R})$.
* `map_piGaussianShift_eq_withDensity`, `integrable_piGaussianShift_iff`,
  `integral_piGaussianShift`, `exists_isCameronMartinShift_lpReal`: infinite-dimensional
  Cameron–Martin quasi-invariance and non-vacuity witness for `IsCameronMartinShift`.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Infinite-dimensional Gaussian Hilbert-space foundation for `IsCameronMartinShift` and
    `IsSheGreenKernel` (Sections 1–2, Eqs. `(1.2)`, `(2.1)`–`(2.3)`).
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Product Gaussian Space and Linear Isonormal Process over `L²(ℝ)` -/

section ProductGaussianIsonormal

/-- Infinite product standard Gaussian probability measure $\gamma^{\otimes \mathbb{N}}$ on
$\mathbb{R}^{\mathbb{N}}$, where $\gamma = \mathcal{N}(0, 1)$. -/
@[expose] noncomputable def piGaussianMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))

/-- Definitional expansion of `piGaussianMeasure`. -/
lemma piGaussianMeasure_def :
    piGaussianMeasure = Measure.infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) := rfl

instance instIsProbabilityMeasure_piGaussianMeasure : IsProbabilityMeasure piGaussianMeasure := by
  rw [piGaussianMeasure_def]; infer_instance

/-- Existence of a countable orthonormal Hilbert basis of $L^2(\mathbb{R})$. -/
theorem exists_hilbertBasis_lpReal :
    Nonempty (HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) :=
  ⟨TauCeti.hermiteHilbertBasis ℝ⟩

/-- Cameron–Martin translation $\tau_h(\omega)_n = \omega_n + \langle b_n, h \rangle_{L^2}$ on
$\mathbb{R}^{\mathbb{N}}$ associated with an orthonormal basis $b$ of $L^2(\mathbb{R})$. -/
@[expose] noncomputable def piGaussianShift (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ ω n + b.repr h n

/-- Definitional expansion of `piGaussianShift`. -/
lemma piGaussianShift_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℕ → ℝ) :
    piGaussianShift b h ω = fun n ↦ ω n + b.repr h n := rfl

/-- Coordinatewise evaluation of `piGaussianShift`. -/
@[simp] lemma piGaussianShift_apply (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℕ → ℝ) (n : ℕ) :
    piGaussianShift b h ω n = ω n + b.repr h n := rfl

/-- Measurability of the Cameron–Martin translation `piGaussianShift b h`. -/
theorem measurable_piGaussianShift (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (piGaussianShift b h) := by
  rw [measurable_pi_iff]
  exact fun n ↦ (measurable_pi_apply n).add measurable_const

/-- Shift by `0` is the identity map. -/
@[simp] lemma piGaussianShift_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (ω : ℕ → ℝ) :
    piGaussianShift b 0 ω = ω := by
  ext n; simp

/-- Additivity of `piGaussianShift` in the Cameron–Martin direction. -/
lemma piGaussianShift_add (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h₁ h₂ : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℕ → ℝ) :
    piGaussianShift b (h₁ + h₂) ω = piGaussianShift b h₁ (piGaussianShift b h₂ ω) := by
  ext n; simp only [piGaussianShift_apply, map_add, lp.coeFn_add, Pi.add_apply]; ring

private noncomputable def partialSumIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, b.repr h n * ω n

private lemma measurable_partialSumIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) :
    Measurable (partialSumIsonormal b h N) := by
  unfold partialSumIsonormal; fun_prop

private lemma hasLaw_partialSumIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) :
    HasLaw (partialSumIsonormal b h N)
      (gaussianReal 0 (∑ n ∈ Finset.range N, ‖b.repr h n‖₊ ^ 2)) piGaussianMeasure := by
  let I : Finset ℕ := Finset.range N
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i : I ↦ b.repr h i.1)
  have hfin := (isIsonormalProcess_pi_gaussianReal I).hasLaw v
  have hproj : HasLaw I.restrict (Measure.pi fun _ : I ↦ (gaussianReal 0 1 : Measure ℝ))
      piGaussianMeasure :=
    ⟨(Finset.measurable_restrict I).aemeasurable,
      Measure.infinitePi_map_restrict (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))⟩
  have hnorm : ‖v‖₊ ^ 2 = ∑ n ∈ Finset.range N, ‖b.repr h n‖₊ ^ 2 := by
    apply NNReal.coe_injective; push_cast
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_coe_sort I (fun n ↦ ‖b.repr h n‖ ^ 2)]
  rw [← hnorm]
  refine (hfin.fun_comp hproj).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def, partialSumIsonormal]
  rw [piGaussianLinearObservable_apply, ← Finset.sum_coe_sort I (fun n ↦ b.repr h n * ω n)]
  rfl

private noncomputable def isonormalBasisElem
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (g : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℕ → ℝ) : ℝ := by
  classical
  exact if ∃ L : ℝ, Tendsto (fun N : ℕ ↦ partialSumIsonormal b g N ω) atTop (𝓝 L) then
    (Filter.liminf (fun N : ℕ ↦ (partialSumIsonormal b g N ω : EReal)) atTop).toReal
  else 0

private lemma measurable_isonormalBasisElem
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (isonormalBasisElem b g) := by
  classical
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ partialSumIsonormal b g N ω
  have hS : ∀ N, Measurable (S N) := fun N ↦ measurable_partialSumIsonormal b g N
  have hset : {ω : ℕ → ℝ | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ S N ω) atTop (𝓝 L)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ (m ≥ M) (n ≥ M),
        {ω : ℕ → ℝ | |S m ω - S n ω| ≤ 1 / ((k : ℝ) + 1)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine ⟨fun ⟨L, hL⟩ k ↦ ?_, fun hcauchy ↦ cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)⟩
    · obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL _
        (by positivity : (0 : ℝ) < 1 / (2 * (k + 1)))
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hm' := Real.dist_eq (S m ω) L ▸ hM m hm
      have hn' := Real.dist_eq (S n ω) L ▸ hM n hn
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      calc |S m ω - S n ω| ≤ |S m ω - L| + |S n ω - L| := by
            simpa [abs_sub_comm L] using abs_sub_le (S m ω) L (S n ω)
        _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_le_add hm'.le hn'.le
        _ = 1 / ((k : ℝ) + 1) := by field_simp [hne]; ring
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      obtain ⟨M, hM⟩ := hcauchy k
      refine ⟨M, fun m hm n hn ↦ (Real.dist_eq _ _ ▸ hM m hm n hn).trans_lt ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
  have hmeas_set : MeasurableSet
      {ω : ℕ → ℝ | ∃ L : ℝ, Tendsto (fun N : ℕ ↦ S N ω) atTop (𝓝 L)} := by
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((hS m).sub (hS n)).norm measurable_const
  have hmeas_lim : Measurable
      (fun ω ↦ (Filter.liminf (fun N : ℕ ↦ (S N ω : EReal)) atTop).toReal) :=
    Measurable.ereal_toReal (Measurable.liminf fun N ↦ measurable_coe_real_ereal.comp (hS N))
  exact hmeas_lim.ite hmeas_set measurable_const

private lemma isonormalBasisElem_eq_of_tendsto
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (g : Lp ℝ 2 (volume : Measure ℝ)) {ω : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto (fun N : ℕ ↦ partialSumIsonormal b g N ω) atTop (𝓝 L)) :
    isonormalBasisElem b g ω = L := by
  classical
  unfold isonormalBasisElem
  rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨L, hL⟩).elim)]
  have hL' : Tendsto (fun N : ℕ ↦ (partialSumIsonormal b g N ω : EReal)) atTop (𝓝 (L : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto L |>.comp hL
  rw [hL'.liminf_eq, EReal.toReal_coe]

private noncomputable def finPrefixProj (N : ℕ) (ω : ℕ → ℝ) (i : Fin N) : ℝ := ω i.1

private lemma measurable_finPrefixProj (N : ℕ) : Measurable (finPrefixProj N) := by
  rw [measurable_pi_iff]; exact fun i ↦ measurable_pi_apply i.1

private noncomputable def finPrefixFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq N := MeasurableSpace.comap (finPrefixProj (N + 1))
    (inferInstance : MeasurableSpace (Fin (N + 1) → ℝ))
  mono' m n hmn := by
    rintro s ⟨A, hA, rfl⟩
    let res : (Fin (n + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
      fun x i ↦ x (Fin.castLE (Nat.succ_le_succ hmn) i)
    have hres : Measurable res := by rw [measurable_pi_iff]; exact fun i ↦ measurable_pi_apply _
    exact ⟨res ⁻¹' A, hres hA, rfl⟩
  le' N := (measurable_finPrefixProj (N + 1)).comap_le

private lemma integrable_partialSumIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (g : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) :
    Integrable (partialSumIsonormal b g N) piGaussianMeasure :=
  (hasLaw_partialSumIsonormal b g N).integrable_fun_comp (f := id)
    ((TauCeti.integrable_pow_gaussianReal 0 _ 1).congr (Eventually.of_forall fun x ↦ by simp))

private lemma martingale_partialSumIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    Martingale (fun N ω ↦ partialSumIsonormal b g (N + 1) ω)
      finPrefixFiltration piGaussianMeasure := by
  refine martingale_of_setIntegral_eq_succ (fun N ↦ ?_)
    (fun N ↦ integrable_partialSumIsonormal b g (N + 1)) (fun N s ⟨B, hB, hs⟩ ↦ ?_)
  · have hcomp : (fun ω ↦ partialSumIsonormal b g (N + 1) ω) =
        (fun x : Fin (N + 1) → ℝ ↦ ∑ i : Fin (N + 1), b.repr g i.1 * x i) ∘
          finPrefixProj (N + 1) := by
      ext ω; dsimp only [Function.comp_def, partialSumIsonormal, finPrefixProj]
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ b.repr g n * ω n)]
    rw [hcomp]; exact (Measurable.comp (by fun_prop) (comap_measurable _)).stronglyMeasurable
  · subst hs
    let S_le : Set ℕ := {k : ℕ | k < N + 1}
    let S_gt : Set ℕ := {k : ℕ | ¬ k < N + 1}
    have hpre : MeasurableSet (finPrefixProj (N + 1) ⁻¹' B) :=
      (measurable_finPrefixProj (N + 1)) hB
    have hmap_pair : Measure.map (fun ω : ℕ → ℝ ↦ (S_le.domRestrict ω, S_gt.domRestrict ω))
        piGaussianMeasure =
        (Measure.infinitePi fun _ : S_le ↦ (gaussianReal 0 1 : Measure ℝ)).prod
          (Measure.infinitePi fun _ : S_gt ↦ (gaussianReal 0 1 : Measure ℝ)) :=
      TauCeti.Probability.infinitePi_map_pair_domRestrict
        (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) (disjoint_compl_right : Disjoint S_le S_gt)
    have hm_pair : Measurable (fun ω : ℕ → ℝ ↦ (S_le.domRestrict ω, S_gt.domRestrict ω)) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
    let f_prod : (S_le → ℝ) × (S_gt → ℝ) → ℝ :=
      fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun i : Fin (N + 1) ↦ p.1 ⟨i.1, i.2⟩) *
        (b.repr g (N + 1) * p.2 ⟨N + 1, not_lt.mpr le_rfl⟩)
    have hf_prod : Measurable f_prod := by
      have hm1 : Measurable (fun p : (S_le → ℝ) × (S_gt → ℝ) ↦
          fun i : Fin (N + 1) ↦ p.1 ⟨i.1, i.2⟩) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_fst
      have hm2 : Measurable (fun p : (S_le → ℝ) × (S_gt → ℝ) ↦
          p.2 ⟨N + 1, not_lt.mpr le_rfl⟩) :=
        (measurable_pi_apply _).comp measurable_snd
      exact ((measurable_const.indicator hB).comp hm1).mul (measurable_const.mul hm2)
    have hzero : ∫ ω in finPrefixProj (N + 1) ⁻¹' B,
        (partialSumIsonormal b g (N + 2) ω - partialSumIsonormal b g (N + 1) ω)
        ∂piGaussianMeasure = 0 := by
      have hdiff : ∀ ω, partialSumIsonormal b g (N + 2) ω - partialSumIsonormal b g (N + 1) ω =
          b.repr g (N + 1) * ω (N + 1) := fun ω ↦ by
        simp [partialSumIsonormal, Finset.sum_range_succ]
      rw [setIntegral_congr_fun hpre (fun ω _ ↦ hdiff ω), ← integral_indicator hpre]
      have hpull : ∀ ω : ℕ → ℝ, (finPrefixProj (N + 1) ⁻¹' B).indicator
          (fun ω' ↦ b.repr g (N + 1) * ω' (N + 1)) ω =
          f_prod (S_le.domRestrict ω, S_gt.domRestrict ω) := by
        intro ω
        change (finPrefixProj (N + 1) ⁻¹' B).indicator
          (fun ω' ↦ b.repr g (N + 1) * ω' (N + 1)) ω =
          (B.indicator (fun _ ↦ (1 : ℝ)) (finPrefixProj (N + 1) ω)) *
            (b.repr g (N + 1) * ω (N + 1))
        by_cases hω : finPrefixProj (N + 1) ω ∈ B <;> simp [hω]
      simp_rw [hpull]
      rw [← integral_map hm_pair.aemeasurable hf_prod.aestronglyMeasurable, hmap_pair]
      dsimp only [f_prod]
      rw [integral_prod_mul (f := fun p1 : S_le → ℝ ↦
          B.indicator (fun _ ↦ (1 : ℝ)) (fun i : Fin (N + 1) ↦ p1 ⟨i.1, i.2⟩))
        (g := fun p2 : S_gt → ℝ ↦ b.repr g (N + 1) * p2 ⟨N + 1, not_lt.mpr le_rfl⟩),
        integral_const_mul]
      have heval : ∫ z : S_gt → ℝ, z ⟨N + 1, not_lt.mpr le_rfl⟩
          ∂(Measure.infinitePi fun _ : S_gt ↦ (gaussianReal 0 1 : Measure ℝ)) = 0 := by
        have h1 := integral_map
          (μ := Measure.infinitePi fun _ : S_gt ↦ (gaussianReal 0 1 : Measure ℝ))
          (φ := fun z : S_gt → ℝ ↦ z ⟨N + 1, not_lt.mpr le_rfl⟩) (f := id)
          (measurable_pi_apply (⟨N + 1, not_lt.mpr le_rfl⟩ : S_gt)).aemeasurable
          aestronglyMeasurable_id
        rw [Measure.infinitePi_map_eval] at h1
        simpa [integral_id_gaussianReal] using h1.symm
      rw [heval, mul_zero, mul_zero]
    have hsub := integral_sub (μ := piGaussianMeasure.restrict (finPrefixProj (N + 1) ⁻¹' B))
      (integrable_partialSumIsonormal b g (N + 2)).integrableOn
      (integrable_partialSumIsonormal b g (N + 1)).integrableOn
    rw [hzero] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm

private lemma ae_tendsto_partialSumIsonormal_basisElem
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ ω ∂piGaussianMeasure,
      Tendsto (fun N : ℕ ↦ partialSumIsonormal b g N ω) atTop
        (𝓝 (isonormalBasisElem b g ω)) := by
  have hmart := martingale_partialSumIsonormal b g
  have hbdd : ∀ N, eLpNorm (fun ω ↦ partialSumIsonormal b g (N + 1) ω) 1 piGaussianMeasure ≤
      ENNReal.ofReal ‖g‖ := by
    intro N
    have hint := integrable_partialSumIsonormal b g (N + 1)
    have h12 : eLpNorm (fun ω ↦ partialSumIsonormal b g (N + 1) ω) 1 piGaussianMeasure ≤
        eLpNorm (fun ω ↦ partialSumIsonormal b g (N + 1) ω) 2 piGaussianMeasure :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hint_sq : Integrable (fun ω ↦ partialSumIsonormal b g (N + 1) ω ^ 2) piGaussianMeasure :=
      (hasLaw_partialSumIsonormal b g (N + 1)).integrable_fun_comp
        (TauCeti.integrable_pow_gaussianReal 0 _ 2)
    let v : ℝ := ∑ n ∈ Finset.range (N + 1), (b.repr g n) ^ 2
    have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : ∫ ω, partialSumIsonormal b g (N + 1) ω ^ 2 ∂piGaussianMeasure = v := by
      have h1 := (hasLaw_partialSumIsonormal b g (N + 1)).integral_comp
        (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      have hv := variance_id_gaussianReal (μ := 0)
        (v := ∑ n ∈ Finset.range (N + 1), ‖b.repr g n‖₊ ^ 2)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
      simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero] at hv
      simpa [v, Function.comp_def, NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm] using h1.trans hv
    have h2 : eLpNorm (fun ω ↦ partialSumIsonormal b g (N + 1) ω) 2 piGaussianMeasure ≤
        ENNReal.ofReal ‖g‖ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hint.aestronglyMeasurable]
      have hlint : (∫⁻ ω, ‖partialSumIsonormal b g (N + 1) ω‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂piGaussianMeasure) =
          ENNReal.ofReal (∫ ω, partialSumIsonormal b g (N + 1) ω ^ 2 ∂piGaussianMeasure) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun ω ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        norm_cast
        rw [sq_abs]
      rw [hlint, hsq]
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_rpow_of_nonneg hv_nonneg (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htsum : ∑' n : ℕ, (b.repr g n) ^ 2 = ‖g‖ ^ 2 := by
        rw [← b.repr.norm_map g, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
        exact tsum_congr fun n ↦ by simp [sq]
      have hsum_le : v ≤ ‖g‖ ^ 2 :=
        htsum ▸ Summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ sq_nonneg _)
          (by simpa [sq] using lp.summable_inner (𝕜 := ℝ) (b.repr g) (b.repr g))
      calc v ^ (1 / (2 : ℝ))
        _ ≤ (‖g‖ ^ 2) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow hv_nonneg hsum_le (by norm_num)
        _ = ‖g‖ := by
            rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg g)]
            norm_num
    exact h12.trans h2
  have hsubmart : Submartingale (fun N ω ↦ partialSumIsonormal b g (N + 1) ω)
      finPrefixFiltration piGaussianMeasure := hmart.submartingale
  filter_upwards [hsubmart.exists_ae_tendsto_of_bdd
    ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)] with ω ⟨c, hc⟩
  have ht : Tendsto (fun N : ℕ ↦ partialSumIsonormal b g N ω) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mp hc
  rwa [isonormalBasisElem_eq_of_tendsto b g ht]

/-- Linear isonormal Gaussian process $W : L^2(\mathbb{R}) \to_{\mathbb{R}} (\mathbb{R}^{\mathbb{N}}
\to \mathbb{R})$ constructed by expanding each vector along a fixed Hamel basis of
$L^2(\mathbb{R})$ and evaluating the partial-sum limit along `b` on the convergence set. -/
noncomputable def piLpIsonormal (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] ((ℕ → ℝ) → ℝ) :=
  let e := Module.Free.chooseBasis ℝ (Lp ℝ 2 (volume : Measure ℝ))
  (Finsupp.linearCombination ℝ (fun i ↦ isonormalBasisElem b (e i))).comp e.repr.toLinearMap

/-- Measurability of `piLpIsonormal b h` for every $h \in L^2(\mathbb{R})$. -/
theorem measurable_piLpIsonormal (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (piLpIsonormal b h) := by
  let e := Module.Free.chooseBasis ℝ (Lp ℝ 2 (volume : Measure ℝ))
  have heq : piLpIsonormal b h = fun ω ↦
      ∑ i ∈ (e.repr h).support, e.repr h i * isonormalBasisElem b (e i) ω := by
    ext ω; simp [piLpIsonormal, e, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_isonormalBasisElem b _)

/-- Almost-everywhere convergence of partial sums along `b` to `piLpIsonormal b h`. -/
theorem ae_tendsto_partialSum_piLpIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ ω ∂piGaussianMeasure,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b.repr h n * ω n) atTop
        (𝓝 (piLpIsonormal b h ω)) := by
  let e := Module.Free.chooseBasis ℝ (Lp ℝ 2 (volume : Measure ℝ))
  have hall : ∀ᵐ ω ∂piGaussianMeasure, ∀ i ∈ (e.repr h).support,
      Tendsto (fun N : ℕ ↦ partialSumIsonormal b (e i) N ω) atTop
        (𝓝 (isonormalBasisElem b (e i) ω)) :=
    (ae_ball_iff (e.repr h).support.countable_toSet).mpr fun i _ ↦
      ae_tendsto_partialSumIsonormal_basisElem b (e i)
  filter_upwards [hall] with ω hω
  have hrepr : ∀ n : ℕ, b.repr h n = ∑ i ∈ (e.repr h).support, e.repr h i * b.repr (e i) n := by
    intro n
    have hh : e.repr.symm (e.repr h) = h := e.repr.symm_apply_apply h
    conv_lhs => rw [← hh]
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hsum_eq : ∀ N : ℕ, (∑ n ∈ Finset.range N, b.repr h n * ω n) =
      ∑ i ∈ (e.repr h).support, e.repr h i * partialSumIsonormal b (e i) N ω := by
    intro N
    calc ∑ n ∈ Finset.range N, b.repr h n * ω n
      _ = ∑ n ∈ Finset.range N,
            ∑ i ∈ (e.repr h).support, e.repr h i * (b.repr (e i) n * ω n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hrepr n, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ (e.repr h).support, e.repr h i * partialSumIsonormal b (e i) N ω := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [partialSumIsonormal, Finset.mul_sum]
  simp_rw [hsum_eq]
  have hrhs : piLpIsonormal b h ω =
      ∑ i ∈ (e.repr h).support, e.repr h i * isonormalBasisElem b (e i) ω := by
    simp [piLpIsonormal, e, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  rw [hrhs]
  have hsum_tendsto : ∀ s : Finset (Module.Free.ChooseBasisIndex ℝ (Lp ℝ 2 volume)),
      (∀ i ∈ s, Tendsto (fun N : ℕ ↦ partialSumIsonormal b (e i) N ω) atTop
        (𝓝 (isonormalBasisElem b (e i) ω))) →
      Tendsto (fun N : ℕ ↦ ∑ i ∈ s, e.repr h i * partialSumIsonormal b (e i) N ω) atTop
        (𝓝 (∑ i ∈ s, e.repr h i * isonormalBasisElem b (e i) ω)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hs a (Finset.mem_insert_self a s')).const_mul (e.repr h a)).add
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact hsum_tendsto _ hω

/-- `piLpIsonormal b` is an isonormal Gaussian process over $L^2(\mathbb{R})$ under
`piGaussianMeasure`. -/
theorem isIsonormalProcess_piLpIsonormal
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    IsIsonormalProcess (piLpIsonormal b) piGaussianMeasure := by
  refine ⟨inferInstance, fun h ↦ ⟨measurable_piLpIsonormal b h,
    (measurable_piLpIsonormal b h).aemeasurable, ?_⟩⟩
  apply Measure.ext_of_charFunDual
  ext L
  let t : ℝ := L 1
  have hL : ∀ x : ℝ, L x = t * x := fun x ↦ by
    simpa [t, smul_eq_mul, mul_comm] using map_smul L x (1 : ℝ)
  rw [charFunDual_apply, integral_map (measurable_piLpIsonormal b h).aemeasurable (by fun_prop),
    charFunDual_apply]
  have hlhs_congr : (fun x : ℕ → ℝ ↦ Complex.exp (↑(L (piLpIsonormal b h x)) * Complex.I)) =
      fun x : ℕ → ℝ ↦ Complex.exp (↑(t * piLpIsonormal b h x) * Complex.I) :=
    funext fun x ↦ by rw [hL]
  have hrhs_congr : (fun v : ℝ ↦ Complex.exp (↑(L v) * Complex.I)) =
      fun v : ℝ ↦ Complex.exp (↑(t * v) * Complex.I) :=
    funext fun v ↦ by rw [hL]
  rw [hlhs_congr, hrhs_congr]
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ partialSumIsonormal b h N ω
  have hlim_int : Tendsto
      (fun N : ℕ ↦ ∫ ω, Complex.exp (↑(t * S N ω) * Complex.I) ∂piGaussianMeasure)
      atTop (𝓝 (∫ ω, Complex.exp (↑(t * piLpIsonormal b h ω) * Complex.I) ∂piGaussianMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ by
        have hm := measurable_partialSumIsonormal b h N
        exact (by fun_prop : Measurable fun ω ↦
          Complex.exp (↑(t * S N ω) * Complex.I)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun N ↦ Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I (t * S N ω)).le) ?_
    filter_upwards [ae_tendsto_partialSum_piLpIsonormal b h] with ω hω
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (↑(t * x) * Complex.I)) := by fun_prop
    exact (hcont.tendsto _).comp hω
  have hseq_eq : ∀ N : ℕ,
      (∫ ω, Complex.exp (↑(t * S N ω) * Complex.I) ∂piGaussianMeasure) =
        Complex.exp (-((∑ n ∈ Finset.range N, (b.repr h n) ^ 2 : ℝ) * t ^ 2 / 2)) := by
    intro N
    have h1 := (hasLaw_partialSumIsonormal b h N).integral_comp
      (f := fun x : ℝ ↦ Complex.exp (↑(t * x) * Complex.I)) (by fun_prop)
    have hcf := charFun_gaussianReal (μ := 0) (v := ∑ n ∈ Finset.range N, ‖b.repr h n‖₊ ^ 2) t
    rw [charFun_apply_real] at hcf
    have hcongr : (fun x : ℝ ↦ Complex.exp (↑(t * x) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I) := funext fun x ↦ by push_cast; rfl
    rw [hcongr, hcf] at h1
    simpa [Function.comp_def, S, NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm] using h1
  have hvar_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (b.repr h n) ^ 2)
      atTop (𝓝 (‖h‖ ^ 2)) := by
    have hinner := lp.hasSum_inner (𝕜 := ℝ) (b.repr h) (b.repr h)
    rw [real_inner_self_eq_norm_sq, b.repr.norm_map] at hinner
    exact (by simpa [sq] using hinner : HasSum _ (‖h‖ ^ 2)).tendsto_sum_nat
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ Complex.exp (-((∑ n ∈ Finset.range N, (b.repr h n) ^ 2 : ℝ) * t ^ 2 / 2)))
      atTop (𝓝 (Complex.exp (-((‖h‖ ^ 2 : ℝ) * t ^ 2 / 2)))) :=
    ((by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (-((v : ℂ) * ↑t ^ 2 / 2))).tendsto _).comp hvar_lim
  simp_rw [hseq_eq] at hlim_int
  have heq_char := tendsto_nhds_unique hlim_int hrhs_lim
  have hcf_rhs := charFun_gaussianReal (μ := 0) (v := ‖h‖₊ ^ 2) t
  rw [charFun_apply_real] at hcf_rhs
  have hrhs_eval : (∫ x : ℝ, Complex.exp (↑(t * x) * Complex.I) ∂gaussianReal 0 (‖h‖₊ ^ 2)) =
      Complex.exp (-((‖h‖ ^ 2 : ℝ) * t ^ 2 / 2)) := by
    have hcongr : (fun x : ℝ ↦ Complex.exp (↑(t * x) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I) := funext fun x ↦ by push_cast; rfl
    rw [hcongr, hcf_rhs]
    simp [NNReal.coe_pow, coe_nnNorm]
  rw [heq_char, hrhs_eval]

end ProductGaussianIsonormal

/-! ### 2. Infinite-Dimensional Cameron–Martin Quasi-Invariance -/

section CameronMartinQuasiInvariance

private noncomputable def cameronMartinRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (piLpIsonormal b h ω - ‖h‖ ^ 2 / 2)

private lemma measurable_cameronMartinRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (cameronMartinRN b h) :=
  ((measurable_piLpIsonormal b h).sub measurable_const).exp

private lemma integrable_cameronMartinRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (cameronMartinRN b h) piGaussianMeasure := by
  have h1 : Integrable (fun ω ↦ Real.exp (1 * piLpIsonormal b h ω)) piGaussianMeasure :=
    ((isIsonormalProcess_piLpIsonormal b).hasLaw h).integrable_fun_comp
      (integrable_exp_mul_gaussianReal 1)
  have heq : cameronMartinRN b h =
      fun ω ↦ Real.exp (-(‖h‖ ^ 2 / 2)) * Real.exp (1 * piLpIsonormal b h ω) := by
    ext ω; simp [cameronMartinRN, sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [heq]
  exact h1.const_mul _

private lemma integral_cameronMartinRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ ω, cameronMartinRN b h ω ∂piGaussianMeasure) = 1 := by
  have hmgf := mgf_gaussianReal ((isIsonormalProcess_piLpIsonormal b).hasLaw h) 1
  rw [mgf] at hmgf
  have heq : cameronMartinRN b h =
      fun ω ↦ Real.exp (-(‖h‖ ^ 2 / 2)) * Real.exp (1 * piLpIsonormal b h ω) := by
    ext ω; simp [cameronMartinRN, sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [heq, integral_const_mul, hmgf]
  simp [NNReal.coe_pow, coe_nnNorm, ← Real.exp_add]

private noncomputable def approxRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (M : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (partialSumIsonormal b h M ω - (∑ n ∈ Finset.range M, (b.repr h n) ^ 2) / 2)

private lemma measurable_approxRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (M : ℕ) :
    Measurable (approxRN b h M) :=
  ((measurable_partialSumIsonormal b h M).sub measurable_const).exp

private lemma integral_indicator_shift_eq_approxRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) {N M : ℕ} (hNM : N ≤ M)
    {B : Set (Fin N → ℝ)} (hB : MeasurableSet B) :
    (∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) (piGaussianShift b h ω)
        ∂piGaussianMeasure) =
      ∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * approxRN b h M ω
        ∂piGaussianMeasure := by
  let I : Finset ℕ := Finset.range M
  let hI : I → ℝ := fun i ↦ b.repr h i.1
  let proj : (I → ℝ) → (Fin N → ℝ) :=
    fun x i ↦ x ⟨i.1, Finset.mem_range.mpr (lt_of_lt_of_le i.2 hNM)⟩
  let F : (I → ℝ) → ℝ := fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (proj x)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hF_meas : Measurable F := (measurable_const.indicator hB).comp hproj_meas
  have hshift_eq : (fun ω ↦ (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
      (piGaussianShift b h ω)) = fun ω ↦ F (I.restrict ω + hI) := by
    ext ω
    dsimp only [F, proj, hI]
    have hmem : piGaussianShift b h ω ∈ finPrefixProj N ⁻¹' B ↔
        (fun i : Fin N ↦ ω i.1 + b.repr h i.1) ∈ B := Iff.rfl
    by_cases hω : (fun i : Fin N ↦ ω i.1 + b.repr h i.1) ∈ B
    · simp [hmem.mpr hω, hω]
    · have hω' : piGaussianShift b h ω ∉ finPrefixProj N ⁻¹' B := fun h1 ↦ hω (hmem.mp h1)
      simp [hω', hω]
  have hrhs_eq : (fun ω ↦ (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω *
      approxRN b h M ω) = fun ω ↦ F (I.restrict ω) * cameronMartinDensity hI (I.restrict ω) := by
    ext ω
    dsimp only [approxRN, partialSumIsonormal, F, proj, hI]
    rw [cameronMartinDensity_def, ← Finset.sum_coe_sort I (fun n ↦ b.repr h n * ω n),
      ← Finset.sum_coe_sort I (fun n ↦ (b.repr h n) ^ 2)]
    have hmem : ω ∈ finPrefixProj N ⁻¹' B ↔ (fun i : Fin N ↦ ω i.1) ∈ B := Iff.rfl
    by_cases hω : (fun i : Fin N ↦ ω i.1) ∈ B
    · simp [hmem.mpr hω, hω]
    · have hω' : ω ∉ finPrefixProj N ⁻¹' B := fun h1 ↦ hω (hmem.mp h1)
      simp [hω', hω]
  have hcm_meas : Measurable (cameronMartinDensity hI) := by
    rw [cameronMartinDensity_def]; fun_prop
  have hF_shift_meas : Measurable (fun x : I → ℝ ↦ F (x + hI)) :=
    hF_meas.comp (measurable_id.add_const hI)
  have hF_mul_meas : Measurable (fun x : I → ℝ ↦ F x * cameronMartinDensity hI x) :=
    hF_meas.mul hcm_meas
  have hmap_lhs := integral_map (μ := piGaussianMeasure) (φ := I.restrict)
    (Finset.measurable_restrict I).aemeasurable hF_shift_meas.aestronglyMeasurable
  have hmap_rhs := integral_map (μ := piGaussianMeasure) (φ := I.restrict)
    (Finset.measurable_restrict I).aemeasurable hF_mul_meas.aestronglyMeasurable
  rw [hshift_eq, hrhs_eq, ← hmap_lhs, ← hmap_rhs, piGaussianMeasure_def,
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)),
    integral_add_right_pi_gaussianReal]

private lemma integrable_approxRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (M : ℕ) :
    Integrable (approxRN b h M) piGaussianMeasure := by
  have h1 : Integrable (fun ω ↦ Real.exp (1 * partialSumIsonormal b h M ω)) piGaussianMeasure :=
    (hasLaw_partialSumIsonormal b h M).integrable_fun_comp (integrable_exp_mul_gaussianReal 1)
  have heq : approxRN b h M = fun ω ↦
      Real.exp (-((∑ n ∈ Finset.range M, (b.repr h n) ^ 2) / 2)) *
        Real.exp (1 * partialSumIsonormal b h M ω) := by
    ext ω; simp [approxRN, sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [heq]
  exact h1.const_mul _

private lemma integral_approxRN
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) (M : ℕ) :
    (∫ ω, approxRN b h M ω ∂piGaussianMeasure) = 1 := by
  have hid := integral_indicator_shift_eq_approxRN b h (Nat.zero_le M) MeasurableSet.univ
  simpa using hid.symm

private lemma tendsto_integral_abs_approxRN_sub
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun M : ℕ ↦ ∫ ω, |approxRN b h M ω - cameronMartinRN b h ω| ∂piGaussianMeasure)
      atTop (𝓝 0) := by
  have hvar : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, (b.repr h n) ^ 2) atTop (𝓝 (‖h‖ ^ 2)) := by
    have hinner := lp.hasSum_inner (𝕜 := ℝ) (b.repr h) (b.repr h)
    rw [real_inner_self_eq_norm_sq, b.repr.norm_map] at hinner
    exact (by simpa [sq] using hinner : HasSum _ (‖h‖ ^ 2)).tendsto_sum_nat
  have hae : ∀ᵐ ω ∂piGaussianMeasure,
      Tendsto (fun M : ℕ ↦ max 0 (cameronMartinRN b h ω - approxRN b h M ω)) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_partialSum_piLpIsonormal b h] with ω hω
    have hlim : Tendsto (fun M : ℕ ↦ approxRN b h M ω) atTop (𝓝 (cameronMartinRN b h ω)) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (hω.sub (hvar.div_const 2))
    have hsub : Tendsto (fun M : ℕ ↦ max 0 (cameronMartinRN b h ω - approxRN b h M ω))
        atTop (𝓝 (max 0 (cameronMartinRN b h ω - cameronMartinRN b h ω))) :=
      (continuous_const.max (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hlim
    simpa using hsub
  have hdom : Tendsto (fun M : ℕ ↦
      ∫ ω, max 0 (cameronMartinRN b h ω - approxRN b h M ω) ∂piGaussianMeasure) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (cameronMartinRN b h)
      (fun M ↦ (measurable_const.max
        ((measurable_cameronMartinRN b h).sub (measurable_approxRN b h M))).aestronglyMeasurable)
      (integrable_cameronMartinRN b h)
      (fun M ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le))
      hae
  have heq : ∀ M : ℕ, (∫ ω, |approxRN b h M ω - cameronMartinRN b h ω| ∂piGaussianMeasure) =
      2 * ∫ ω, max 0 (cameronMartinRN b h ω - approxRN b h M ω) ∂piGaussianMeasure := by
    intro M
    have hpt : (fun ω ↦ |approxRN b h M ω - cameronMartinRN b h ω|) =
        (fun ω ↦ (approxRN b h M ω - cameronMartinRN b h ω) +
          2 * max 0 (cameronMartinRN b h ω - approxRN b h M ω)) := by
      ext ω
      rcases le_total (approxRN b h M ω) (cameronMartinRN b h ω) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    have hint_pos : Integrable (fun ω ↦ max 0 (cameronMartinRN b h ω - approxRN b h M ω))
        piGaussianMeasure :=
      (integrable_const (0 : ℝ)).sup
        ((integrable_cameronMartinRN b h).sub (integrable_approxRN b h M))
    rw [hpt, integral_add (f := fun ω ↦ approxRN b h M ω - cameronMartinRN b h ω)
      (g := fun ω ↦ 2 * max 0 (cameronMartinRN b h ω - approxRN b h M ω))
      ((integrable_approxRN b h M).sub (integrable_cameronMartinRN b h))
      (hint_pos.const_mul 2), integral_sub (integrable_approxRN b h M)
      (integrable_cameronMartinRN b h), integral_approxRN, integral_cameronMartinRN, sub_self,
      zero_add, integral_const_mul]
  simp_rw [heq]
  simpa using hdom.const_mul 2

/-- Cameron–Martin quasi-invariance law on $(\mathbb{R}^{\mathbb{N}}, \gamma^{\otimes \mathbb{N}})$:
the pushforward of `piGaussianMeasure` under `piGaussianShift b h` has Radon–Nikodym derivative
$\exp(W(h) - \tfrac{1}{2}\|h\|_{L^2}^2)$. -/
theorem map_piGaussianShift_eq_withDensity
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    piGaussianMeasure.map (piGaussianShift b h) =
      piGaussianMeasure.withDensity
        (fun ω ↦ ENNReal.ofReal (Real.exp (piLpIsonormal b h ω - ‖h‖ ^ 2 / 2))) := by
  let μ₁ : Measure (ℕ → ℝ) := piGaussianMeasure.map (piGaussianShift b h)
  let μ₂ : Measure (ℕ → ℝ) :=
    piGaussianMeasure.withDensity (fun ω ↦ ENNReal.ofReal (cameronMartinRN b h ω))
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    rw [Measure.map_apply (measurable_piGaussianShift b h) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.one_lt_top⟩
  have hμ₂_univ : μ₂ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_cameronMartinRN b h)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_cameronMartinRN,
      ENNReal.ofReal_one]
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by rw [hμ₂_univ]; exact ENNReal.one_lt_top⟩
  let C : Set (Set (ℕ → ℝ)) :=
    {s | ∃ (N : ℕ) (B : Set (Fin N → ℝ)), MeasurableSet B ∧ s = finPrefixProj N ⁻¹' B}
  have hgen : (inferInstance : MeasurableSpace (ℕ → ℝ)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi, iSup_le_iff]
      intro n s ⟨A, hA, hs⟩
      subst hs
      refine MeasurableSpace.measurableSet_generateFrom ⟨n + 1,
        {x : Fin (n + 1) → ℝ | x ⟨n, Nat.lt_succ_self n⟩ ∈ A},
        (measurable_pi_apply _ hA), ?_⟩
      ext ω; rfl
    · rintro s ⟨N, B, hB, rfl⟩
      exact measurable_finPrefixProj N hB
  have hpi : IsPiSystem C := by
    rintro _ ⟨N₁, B₁, hB₁, rfl⟩ _ ⟨N₂, B₂, hB₂, rfl⟩ -
    let N := max N₁ N₂
    let B₁' : Set (Fin N → ℝ) := (fun x : Fin N → ℝ ↦ fun i : Fin N₁ ↦
      x (Fin.castLE (Nat.le_max_left N₁ N₂) i)) ⁻¹' B₁
    let B₂' : Set (Fin N → ℝ) := (fun x : Fin N → ℝ ↦ fun i : Fin N₂ ↦
      x (Fin.castLE (Nat.le_max_right N₁ N₂) i)) ⁻¹' B₂
    refine ⟨N, B₁' ∩ B₂', ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₁).inter
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₂), ?_⟩
    ext ω; rfl
  change μ₁ = μ₂
  refine ext_of_generate_finite C hgen hpi (fun s ⟨N, B, hB, hs⟩ ↦ ?_)
    (by rw [hμ₁_univ, hμ₂_univ])
  subst hs
  have hpre : MeasurableSet (finPrefixProj N ⁻¹' B) := measurable_finPrefixProj N hB
  have hμ₁_val : μ₁ (finPrefixProj N ⁻¹' B) = ENNReal.ofReal
      (∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) (piGaussianShift b h ω)
        ∂piGaussianMeasure) := by
    have hpre' : MeasurableSet (piGaussianShift b h ⁻¹' finPrefixProj N ⁻¹' B) :=
      (measurable_piGaussianShift b h) hpre
    rw [Measure.map_apply (measurable_piGaussianShift b h) hpre,
      ← ENNReal.ofReal_toReal (measure_ne_top piGaussianMeasure _)]
    congr 1
    have hind : (fun ω ↦ (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
        (piGaussianShift b h ω)) =
        (piGaussianShift b h ⁻¹' finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : piGaussianShift b h ω ∈ finPrefixProj N ⁻¹' B <;> simp [hω]
    rw [hind, integral_indicator_const 1 hpre']
    simp [Measure.real]
  have hμ₂_val : μ₂ (finPrefixProj N ⁻¹' B) = ENNReal.ofReal
      (∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * cameronMartinRN b h ω
        ∂piGaussianMeasure) := by
    rw [withDensity_apply _ hpre, ← lintegral_indicator hpre]
    have hlcongr : (∫⁻ ω, (finPrefixProj N ⁻¹' B).indicator
        (fun a ↦ ENNReal.ofReal (cameronMartinRN b h a)) ω ∂piGaussianMeasure) =
        ∫⁻ ω, ENNReal.ofReal ((finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω *
          cameronMartinRN b h ω) ∂piGaussianMeasure := by
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ finPrefixProj N ⁻¹' B <;> simp [hω]
    rw [hlcongr, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_cameronMartinRN b h).bdd_mul (c := 1)
        ((measurable_const.indicator hpre).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ finPrefixProj N ⁻¹' B <;> simp [hω]))
      (Eventually.of_forall fun ω ↦ mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (Real.exp_pos _).le)]
  rw [hμ₁_val, hμ₂_val]
  congr 1
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      ∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * approxRN b h M ω
        ∂piGaussianMeasure) atTop
      (𝓝 (∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * cameronMartinRN b h ω
        ∂piGaussianMeasure)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_integral_abs_approxRN_sub b h) ε hε
    refine ⟨M₀, fun M hM ↦ ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub
      ((integrable_approxRN b h M).bdd_mul (c := 1)
        ((measurable_const.indicator hpre).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ finPrefixProj N ⁻¹' B <;> simp [hω]))
      ((integrable_cameronMartinRN b h).bdd_mul (c := 1)
        ((measurable_const.indicator hpre).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ finPrefixProj N ⁻¹' B <;> simp [hω]))]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hle : (∫ ω, ‖(finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * approxRN b h M ω -
        (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * cameronMartinRN b h ω‖
        ∂piGaussianMeasure) ≤
        ∫ ω, |approxRN b h M ω - cameronMartinRN b h ω| ∂piGaussianMeasure := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_approxRN b h M).sub (integrable_cameronMartinRN b h)).norm
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have hb : |(finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
        by_cases hω : ω ∈ finPrefixProj N ⁻¹' B <;> simp [hω]
      exact mul_le_of_le_one_left (abs_nonneg _) hb
    have hM₀' := hM₀ M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hM₀'
    exact hle.trans_lt hM₀'
  have hconst : Tendsto (fun M : ℕ ↦
      ∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω * approxRN b h M ω
        ∂piGaussianMeasure) atTop
      (𝓝 (∫ ω, (finPrefixProj N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) (piGaussianShift b h ω)
        ∂piGaussianMeasure)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨N, fun M hNM ↦ ?_⟩
    rw [← integral_indicator_shift_eq_approxRN b h hNM hB, dist_self]
    exact hε
  exact tendsto_nhds_unique hconst hlim_rhs

private noncomputable def piGaussianShiftEquiv
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) : (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) where
  toFun := piGaussianShift b h
  invFun := piGaussianShift b (-h)
  left_inv ω := by ext n; simp [piGaussianShift_apply]
  right_inv ω := by ext n; simp [piGaussianShift_apply]
  measurable_toFun := measurable_piGaussianShift b h
  measurable_invFun := measurable_piGaussianShift b (-h)

/-- Integrability equivalence under Cameron–Martin shifts on `piGaussianMeasure`. -/
theorem integrable_piGaussianShift_iff
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) {F : (ℕ → ℝ) → ℝ} :
    Integrable (fun ω ↦ F (piGaussianShift b h ω)) piGaussianMeasure ↔
      Integrable (fun ω ↦ F ω * Real.exp (piLpIsonormal b h ω - ‖h‖ ^ 2 / 2))
        piGaussianMeasure := by
  have heq : (fun ω ↦ F (piGaussianShift b h ω)) = F ∘ piGaussianShiftEquiv b h := rfl
  rw [heq, (piGaussianShiftEquiv b h).measurableEmbedding.integrable_map_iff.symm]
  change Integrable F (piGaussianMeasure.map (piGaussianShift b h)) ↔ _
  rw [map_piGaussianShift_eq_withDensity]
  change Integrable F (piGaussianMeasure.withDensity
    (fun ω ↦ ENNReal.ofReal (cameronMartinRN b h ω))) ↔ _
  rw [integrable_withDensity_iff
      ((measurable_cameronMartinRN b h).ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [cameronMartinRN, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Cameron–Martin integration-by-parts / quasi-invariance formula on `piGaussianMeasure`. -/
theorem integral_piGaussianShift
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : Lp ℝ 2 (volume : Measure ℝ)) {F : (ℕ → ℝ) → ℝ}
    (hF : Integrable (fun ω ↦ F (piGaussianShift b h ω)) piGaussianMeasure) :
    (∫ ω, F (piGaussianShift b h ω) ∂piGaussianMeasure) =
      ∫ ω, F ω * Real.exp (piLpIsonormal b h ω - ‖h‖ ^ 2 / 2) ∂piGaussianMeasure := by
  have hF_map : Integrable F (piGaussianMeasure.map (piGaussianShift b h)) :=
    (piGaussianShiftEquiv b h).measurableEmbedding.integrable_map_iff.mpr hF
  rw [← integral_map (measurable_piGaussianShift b h).aemeasurable hF_map.aestronglyMeasurable,
    map_piGaussianShift_eq_withDensity]
  change (∫ ω, F ω ∂piGaussianMeasure.withDensity
    (fun ω ↦ ENNReal.ofReal (cameronMartinRN b h ω))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      ((measurable_cameronMartinRN b h).ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp [cameronMartinRN, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- Almost-everywhere Cameron–Martin shift covariance of `piLpIsonormal b k`. -/
theorem piLpIsonormal_piGaussianShift_ae
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h k : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ ω ∂piGaussianMeasure,
      piLpIsonormal b k (piGaussianShift b h ω) = piLpIsonormal b k ω + inner ℝ k h := by
  have hac : (piGaussianMeasure.map (piGaussianShift b h)).AbsolutelyContinuous
      piGaussianMeasure := by
    rw [map_piGaussianShift_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, b.repr k n * ω n
  have hS : ∀ N, Measurable (S N) := fun N ↦ by unfold S; fun_prop
  have hset_meas : MeasurableSet
      {ω : ℕ → ℝ | Tendsto (fun N : ℕ ↦ S N ω) atTop (𝓝 (piLpIsonormal b k ω))} := by
    have hset : {ω : ℕ → ℝ | Tendsto (fun N : ℕ ↦ S N ω) atTop (𝓝 (piLpIsonormal b k ω))} =
        ⋂ m : ℕ, ⋃ M : ℕ, ⋂ n ≥ M,
          {ω : ℕ → ℝ | |S n ω - piLpIsonormal b k ω| ≤ 1 / ((m : ℝ) + 1)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [Metric.tendsto_atTop]
      refine ⟨fun hL m ↦ ?_, fun hc ε hε ↦ ?_⟩
      · obtain ⟨M, hM⟩ := hL _ (by positivity : (0 : ℝ) < 1 / (m + 1))
        exact ⟨M, fun n hn ↦ (Real.dist_eq _ _ ▸ hM n hn).le⟩
      · obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
        obtain ⟨M, hM⟩ := hc r
        refine ⟨M, fun n hn ↦ (Real.dist_eq _ _ ▸ hM n hn).trans_lt ?_⟩
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
        have hr' : 1 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr
        linarith
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((hS n).sub (measurable_piLpIsonormal b k)).norm measurable_const
  have hshift_tendsto : ∀ᵐ ω ∂piGaussianMeasure,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b.repr k n * (ω n + b.repr h n)) atTop
        (𝓝 (piLpIsonormal b k (piGaussianShift b h ω))) :=
    (ae_map_iff (measurable_piGaussianShift b h).aemeasurable hset_meas).mp
      (hac (ae_tendsto_partialSum_piLpIsonormal b k))
  have hinner_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b.repr k n * b.repr h n)
      atTop (𝓝 (inner ℝ k h)) := by
    have hs := lp.hasSum_inner (𝕜 := ℝ) (b.repr k) (b.repr h)
    rw [LinearIsometryEquiv.inner_map_map] at hs
    exact (by simpa [mul_comm] using hs : HasSum _ (inner ℝ k h)).tendsto_sum_nat
  filter_upwards [ae_tendsto_partialSum_piLpIsonormal b k, hshift_tendsto] with ω hω₁ hω₂
  have hsplit : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b.repr k n * (ω n + b.repr h n)) =
      fun N : ℕ ↦ (∑ n ∈ Finset.range N, b.repr k n * ω n) +
        (∑ n ∈ Finset.range N, b.repr k n * b.repr h n) := by
    ext N; simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit] at hω₂
  exact tendsto_nhds_unique hω₂ (hω₁.add hinner_sum)

/-- Existence of an infinite-dimensional Cameron–Martin shift structure over $L^2(\mathbb{R})$ on
the cylindrical linear dual space `(Lp ℝ 2 volume →ₗ[ℝ] ℝ)`. -/
theorem exists_isCameronMartinShift_lpReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ))
      (P : Measure Ω)
      (τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω),
      IsProbabilityMeasure P ∧ IsCameronMartinShift I P τ := by
  let H := Lp ℝ 2 (volume : Measure ℝ)
  let Ω₀ := H →ₗ[ℝ] ℝ
  let m₀ : MeasurableSpace Ω₀ :=
    MeasurableSpace.comap (fun (ℓ : Ω₀) (k : H) ↦ ℓ k) inferInstance
  let b := TauCeti.hermiteHilbertBasis ℝ
  let Φ : (ℕ → ℝ) → Ω₀ := fun ω ↦
    { toFun := fun k ↦ piLpIsonormal b k ω
      map_add' := fun k₁ k₂ ↦ congrFun (map_add (piLpIsonormal b) k₁ k₂) ω
      map_smul' := fun c k ↦ congrFun (map_smul (piLpIsonormal b) c k) ω }
  have hΦ : @Measurable (ℕ → ℝ) Ω₀ inferInstance m₀ Φ := by
    rw [measurable_comap_iff]
    exact measurable_pi_iff.mpr fun k ↦ measurable_piLpIsonormal b k
  let P₀ : @Measure Ω₀ m₀ := piGaussianMeasure.map Φ
  have hP₀_univ : P₀ Set.univ = 1 := by
    rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hP₀_prob : @IsProbabilityMeasure Ω₀ m₀ P₀ := ⟨hP₀_univ⟩
  let I₀ : H →ₗ[ℝ] (Ω₀ → ℝ) :=
    { toFun := fun k ℓ ↦ ℓ k
      map_add' := fun k₁ k₂ ↦ by ext ℓ; exact ℓ.map_add k₁ k₂
      map_smul' := fun c k ↦ by ext ℓ; exact ℓ.map_smul c k }
  let τ₀ : H → Ω₀ → Ω₀ := fun h ℓ ↦ ℓ + (InnerProductSpace.toDual ℝ H h).toLinearMap
  have hev_meas : ∀ k : H, @Measurable Ω₀ ℝ m₀ inferInstance (fun ℓ : Ω₀ ↦ ℓ k) := fun k ↦
    (measurable_pi_apply k).comp (Measurable.of_comap_le le_rfl)
  have hτ₀_meas : ∀ h : H, @Measurable Ω₀ Ω₀ m₀ m₀ (τ₀ h) := by
    intro h
    rw [measurable_comap_iff]
    refine measurable_pi_iff.mpr fun k ↦ (hev_meas k).add measurable_const
  have hP₀_shift : ∀ h : H, P₀.map (τ₀ h) =
      P₀.withDensity (fun ℓ ↦ ENNReal.ofReal (Real.exp (I₀ h ℓ - ‖h‖ ^ 2 / 2))) := by
    intro h
    let μ₁ : @Measure Ω₀ m₀ := P₀.map (τ₀ h)
    let μ₂ : @Measure Ω₀ m₀ :=
      P₀.withDensity (fun ℓ ↦ ENNReal.ofReal (Real.exp (I₀ h ℓ - ‖h‖ ^ 2 / 2)))
    have hμ₁_univ : μ₁ Set.univ = 1 := by
      rw [Measure.map_apply (hτ₀_meas h) MeasurableSet.univ, Set.preimage_univ, hP₀_univ]
    have hμ₁_fin : @IsFiniteMeasure Ω₀ m₀ μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.one_lt_top⟩
    have hI₀_meas : ∀ k : H, @Measurable Ω₀ ℝ m₀ inferInstance (I₀ k) := hev_meas
    have hexp_meas : @Measurable Ω₀ ℝ m₀ inferInstance
        (fun ℓ ↦ Real.exp (I₀ h ℓ - ‖h‖ ^ 2 / 2)) :=
      ((hI₀_meas h).sub_const _).exp
    have hRN_int : @Integrable ℝ inferInstance inferInstance Ω₀ m₀
        (fun ℓ ↦ Real.exp (I₀ h ℓ - ‖h‖ ^ 2 / 2)) P₀ := by
      dsimp only [P₀]
      rw [integrable_map_measure hexp_meas.aestronglyMeasurable hΦ.aemeasurable]
      exact integrable_cameronMartinRN b h
    have hμ₂_univ : μ₂ Set.univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hRN_int
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      dsimp only [P₀]
      rw [integral_map hΦ.aemeasurable hexp_meas.aestronglyMeasurable]
      change ENNReal.ofReal (∫ ω, cameronMartinRN b h ω ∂piGaussianMeasure) = 1
      rw [integral_cameronMartinRN, ENNReal.ofReal_one]
    have hμ₂_fin : @IsFiniteMeasure Ω₀ m₀ μ₂ := ⟨by rw [hμ₂_univ]; exact ENNReal.one_lt_top⟩
    let C : Set (Set Ω₀) :=
      {S | ∃ (N : ℕ) (ks : Fin N → H) (B : Set (Fin N → ℝ)),
        MeasurableSet B ∧ S = (fun ℓ : Ω₀ ↦ fun i : Fin N ↦ ℓ (ks i)) ⁻¹' B}
    have hgen : m₀ = MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rw [← @measurable_iff_comap_le Ω₀ (H → ℝ) (MeasurableSpace.generateFrom C) inferInstance
          (fun (ℓ : Ω₀) (k : H) ↦ ℓ k)]
        refine (@measurable_pi_iff Ω₀ H (fun _ ↦ ℝ) (MeasurableSpace.generateFrom C)
          (fun _ ↦ inferInstance) (fun (ℓ : Ω₀) (k : H) ↦ ℓ k)).mpr ?_
        intro k A hA
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨1, fun _ ↦ k, (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' A, measurable_pi_apply 0 hA, ?_⟩
        ext ℓ; rfl
      · rintro _ ⟨N, ks, B, hB, rfl⟩
        exact (measurable_pi_iff.mpr fun i ↦ hI₀_meas (ks i)) hB
    have hpi : IsPiSystem C := by
      rintro _ ⟨N₁, ks₁, B₁, hB₁, rfl⟩ _ ⟨N₂, ks₂, B₂, hB₂, rfl⟩ -
      let ks : Fin (N₁ + N₂) → H := Fin.append ks₁ ks₂
      let B₁' : Set (Fin (N₁ + N₂) → ℝ) :=
        (fun x : Fin (N₁ + N₂) → ℝ ↦ fun i : Fin N₁ ↦ x (Fin.castAdd N₂ i)) ⁻¹' B₁
      let B₂' : Set (Fin (N₁ + N₂) → ℝ) :=
        (fun x : Fin (N₁ + N₂) → ℝ ↦ fun i : Fin N₂ ↦ x (Fin.natAdd N₁ i)) ⁻¹' B₂
      refine ⟨N₁ + N₂, ks, B₁' ∩ B₂',
        ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₁).inter
          ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₂), ?_⟩
      ext ℓ
      simp only [Set.mem_preimage, Set.mem_inter_iff, B₁', B₂', ks,
        Fin.append_left, Fin.append_right]
    refine ext_of_generate_finite C hgen hpi (fun S ⟨N, ks, B, hB, hS⟩ ↦ ?_)
      (by rw [hμ₁_univ, hμ₂_univ])
    subst hS
    let proj : Ω₀ → (Fin N → ℝ) := fun ℓ i ↦ ℓ (ks i)
    have hproj_meas : @Measurable Ω₀ (Fin N → ℝ) m₀ inferInstance proj :=
      measurable_pi_iff.mpr fun i ↦ hI₀_meas (ks i)
    have hpre : MeasurableSet[m₀] (proj ⁻¹' B) := hproj_meas hB
    have hae_coord : ∀ᵐ ω ∂piGaussianMeasure,
        (fun i : Fin N ↦ piLpIsonormal b (ks i) (piGaussianShift b h ω)) =
          (fun i : Fin N ↦ piLpIsonormal b (ks i) ω + inner ℝ (ks i) h) := by
      have hall : ∀ᵐ ω ∂piGaussianMeasure, ∀ i : Fin N,
          piLpIsonormal b (ks i) (piGaussianShift b h ω) =
            piLpIsonormal b (ks i) ω + inner ℝ (ks i) h :=
        ae_all_iff.mpr fun i ↦ piLpIsonormal_piGaussianShift_ae b h (ks i)
      filter_upwards [hall] with ω hω
      ext i; exact hω i
    have hμ₁_eq : μ₁ (proj ⁻¹' B) =
        (piGaussianMeasure.map (piGaussianShift b h))
          ((fun ω i ↦ piLpIsonormal b (ks i) ω) ⁻¹' B) := by
      rw [Measure.map_apply (hτ₀_meas h) hpre,
        Measure.map_apply hΦ ((hτ₀_meas h) hpre),
        Measure.map_apply (measurable_piGaussianShift b h)
          ((measurable_pi_iff.mpr fun i ↦ measurable_piLpIsonormal b (ks i)) hB)]
      refine measure_congr (Filter.EventuallyEq.preimage ?_ B)
      filter_upwards [hae_coord] with ω hω
      ext i
      change piLpIsonormal b (ks i) ω + inner ℝ h (ks i) =
        piLpIsonormal b (ks i) (piGaussianShift b h ω)
      rw [real_inner_comm]
      exact (congrFun hω i).symm
    rw [hμ₁_eq, map_piGaussianShift_eq_withDensity,
      withDensity_apply _ ((measurable_pi_iff.mpr fun i ↦ measurable_piLpIsonormal b (ks i)) hB),
      withDensity_apply _ hpre, ← lintegral_indicator hpre]
    have hlint_map : (∫⁻ a, (proj ⁻¹' B).indicator
          (fun a ↦ ENNReal.ofReal (Real.exp (I₀ h a - ‖h‖ ^ 2 / 2))) a ∂(piGaussianMeasure.map Φ)) =
        ∫⁻ ω, (proj ⁻¹' B).indicator
          (fun a ↦ ENNReal.ofReal (Real.exp (I₀ h a - ‖h‖ ^ 2 / 2))) (Φ ω) ∂piGaussianMeasure :=
      lintegral_map (Measurable.indicator
        ((hI₀_meas h).sub measurable_const).exp.ennreal_ofReal hpre) hΦ
    rw [show P₀ = piGaussianMeasure.map Φ from rfl, hlint_map, ← lintegral_indicator
      ((measurable_pi_iff.mpr fun i ↦ measurable_piLpIsonormal b (ks i)) hB)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : (fun i : Fin N ↦ piLpIsonormal b (ks i) ω) ∈ B
    · have hΦω : Φ ω ∈ proj ⁻¹' B := hω
      rw [Set.indicator_of_mem (s := (fun ω i ↦ piLpIsonormal b (ks i) ω) ⁻¹' B) hω,
        Set.indicator_of_mem (s := proj ⁻¹' B) hΦω]
      rfl
    · have hΦω : Φ ω ∉ proj ⁻¹' B := hω
      rw [Set.indicator_of_notMem (s := (fun ω i ↦ piLpIsonormal b (ks i) ω) ⁻¹' B) hω,
        Set.indicator_of_notMem (s := proj ⁻¹' B) hΦω]
  refine ⟨Ω₀, m₀, I₀, P₀, τ₀, hP₀_prob, ?_⟩
  refine
    { isonormal :=
        ⟨hP₀_prob, fun k ↦ by
          have hIk_meas : @Measurable Ω₀ ℝ m₀ inferInstance (I₀ k) := hev_meas k
          have heq : I₀ k ∘ Φ = piLpIsonormal b k := rfl
          refine ⟨hIk_meas, ⟨hIk_meas.aemeasurable, ?_⟩⟩
          change (P₀.map (I₀ k)) = gaussianReal 0 (‖k‖₊ ^ 2)
          rw [show P₀ = piGaussianMeasure.map Φ from rfl,
            Measure.map_map hIk_meas hΦ, heq]
          exact ((isIsonormalProcess_piLpIsonormal b).hasLaw k).map_eq⟩
      measurable_shift := hτ₀_meas
      shift_isonormal := fun h k ℓ ↦ by
        change ℓ k + inner ℝ h k = ℓ k + inner ℝ k h
        rw [real_inner_comm]
      integrable_shift_iff := fun h {F} ↦ by
        let eτ : @MeasurableEquiv Ω₀ Ω₀ m₀ m₀ :=
          { toFun := τ₀ h
            invFun := τ₀ (-h)
            left_inv := fun ℓ ↦ by ext k; simp [τ₀]
            right_inv := fun ℓ ↦ by ext k; simp [τ₀]
            measurable_toFun := hτ₀_meas h
            measurable_invFun := hτ₀_meas (-h) }
        have heq : (fun ℓ ↦ F (τ₀ h ℓ)) = F ∘ eτ := rfl
        rw [heq, eτ.measurableEmbedding.integrable_map_iff.symm]
        have hiff : @Integrable ℝ inferInstance inferInstance Ω₀ m₀ F (P₀.map (τ₀ h)) ↔
            @Integrable ℝ inferInstance inferInstance Ω₀ m₀
              (fun ω ↦ F ω * Real.exp (I₀ h ω - ‖h‖ ^ 2 / 2)) P₀ := by
          have hIh_meas : @Measurable Ω₀ ENNReal m₀ inferInstance
              (fun ℓ ↦ ENNReal.ofReal (Real.exp (I₀ h ℓ - ‖h‖ ^ 2 / 2))) :=
            ((hev_meas h).sub_const _).exp.ennreal_ofReal
          rw [hP₀_shift h, integrable_withDensity_iff hIh_meas
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          simp [I₀, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        exact hiff
      integral_shift := fun h {F} hF ↦ by
        let eτ : @MeasurableEquiv Ω₀ Ω₀ m₀ m₀ :=
          { toFun := τ₀ h
            invFun := τ₀ (-h)
            left_inv := fun ℓ ↦ by ext k; simp [τ₀]
            right_inv := fun ℓ ↦ by ext k; simp [τ₀]
            measurable_toFun := hτ₀_meas h
            measurable_invFun := hτ₀_meas (-h) }
        have hF_map : @Integrable ℝ inferInstance inferInstance Ω₀ m₀ F (P₀.map (τ₀ h)) :=
          eτ.measurableEmbedding.integrable_map_iff.mpr hF
        change (∫ ω, F (τ₀ h ω) ∂P₀) = _
        have hmap_int : (∫ ω, F (τ₀ h ω) ∂P₀) = ∫ x, F x ∂(P₀.map (τ₀ h)) :=
          (integral_map (hτ₀_meas h).aemeasurable hF_map.aestronglyMeasurable).symm
        rw [hmap_int, hP₀_shift h,
          @integral_withDensity_eq_integral_toReal_smul Ω₀ ℝ m₀ P₀ _ _
            (fun ℓ ↦ ENNReal.ofReal (Real.exp (I₀ h ℓ - ‖h‖ ^ 2 / 2)))
            ((hev_meas h).sub measurable_const).exp.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) F]
        refine integral_congr_ae (Eventually.of_forall fun ℓ ↦ ?_)
        simp [I₀, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm] }

end CameronMartinQuasiInvariance

end Papers.arxiv_2208_14987
