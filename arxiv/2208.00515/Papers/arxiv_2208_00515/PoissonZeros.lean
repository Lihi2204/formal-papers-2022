module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kondratiev, "Random zeros entire
   functions", arXiv:2208.00515, https://arxiv.org/abs/2208.00515. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00515.ElementaryFactors
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Poisson Zeros and Entire Random Weierstrass Products

This module formalizes Section 2 (Laplace transform, Campbell linear functional identity,
ball decomposition, Theorem 2.3, and Remarks 2.4–2.6) of Yuri Kondratiev,
*Random zeros entire functions* (`arXiv:2208.00515`), using the canonical configuration space
`ProbabilityTheory.PointConfig ℂ`, the Poisson configuration measure
`ProbabilityTheory.poissonConfigMeasure 1 σ`, and the canonical genus-`p` Weierstrass product
`Complex.divisorCanonicalProduct`. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_00515.liftedFun`, `Papers.arxiv_2208_00515.liftedFunENN`: lifted linear
  functionals `⟨f, γ⟩ = ∑' x : γ.pts, f x` and their bridge lemmas to `γ.toMeasure`.
- `Papers.arxiv_2208_00515.laplaceFunctional_poissonConfigMeasure`,
  `Papers.arxiv_2208_00515.integral_exp_liftedFun_poissonConfigMeasure`: Laplace transform of the
  Poisson configuration measure (`main.tex:237`).
- `Papers.arxiv_2208_00515.lintegral_liftedFunENN_poissonConfigMeasure`,
  `Papers.arxiv_2208_00515.integral_liftedFun_poissonConfigMeasure`: Campbell identity
  (Equation (2), `main.tex:242–245`).
- `Papers.arxiv_2208_00515.finite_inter_closedBall`,
  `Papers.arxiv_2208_00515.measure_restrict_closedBall_add_compl`,
  `Papers.arxiv_2208_00515.map_window_closedBall_compl_poissonConfigMeasure`: ball decomposition
  of configurations, intensity measures, and Poisson laws (`main.tex:249–262`).
- `Papers.arxiv_2208_00515.simpleDivisor`,
  `Papers.arxiv_2208_00515.poissonWeierstrassProduct`,
  `Papers.arxiv_2208_00515.poissonWeierstrassProduct_ball_decomp`: canonical genus-`p`
  Weierstrass product `Π_p(z, γ)` and its ball/tail factorization (`main.tex:289–298`).
- `Papers.arxiv_2208_00515.lintegral_inv_norm_pow_compl_closedBall_eq`,
  `Papers.arxiv_2208_00515.lintegral_inv_norm_pow_compl_closedBall_lt_top`: polar-coordinate tail
  integral (`main.tex:320–323`).
- `Papers.arxiv_2208_00515.lintegral_tail_one_sub_weierstrassFactor_le`,
  `Papers.arxiv_2208_00515.ae_summable_inv_norm_pow_poissonConfigMeasure`,
  `Papers.arxiv_2208_00515.theorem_poisson_zeros_entire`: Theorem 2.3 (`main.tex:300–335`).
- `Papers.arxiv_2208_00515.remark_log_series_tail_converges`,
  `Papers.arxiv_2208_00515.remark_general_intensity_entire`,
  `Papers.arxiv_2208_00515.remark_simple_zeros_ae`: Remarks 2.4, 2.5, and 2.6
  (`main.tex:340–363`).
-/

public section

namespace Papers.arxiv_2208_00515

open Complex Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Lifted functionals, Laplace transform, and Campbell identity (`main.tex:225–245`) -/

/-- The real-valued lifted linear functional `⟨f, γ⟩ = ∑' x : γ.pts, f x` (`main.tex:233`). -/
noncomputable def liftedFun (f : ℂ → ℝ) (γ : PointConfig ℂ) : ℝ :=
  ∑' x : γ.pts, f x.1

/-- Defining equation for `liftedFun`. -/
theorem liftedFun_def (f : ℂ → ℝ) (γ : PointConfig ℂ) :
    liftedFun f γ = ∑' x : γ.pts, f x.1 := (rfl)

/-- The `ℝ≥0∞`-valued lifted linear functional `∑' x : γ.pts, f x`. -/
noncomputable def liftedFunENN (f : ℂ → ℝ≥0∞) (γ : PointConfig ℂ) : ℝ≥0∞ :=
  ∑' x : γ.pts, f x.1

/-- Defining equation for `liftedFunENN`. -/
theorem liftedFunENN_def (f : ℂ → ℝ≥0∞) (γ : PointConfig ℂ) :
    liftedFunENN f γ = ∑' x : γ.pts, f x.1 := (rfl)

/-- Bridge from `liftedFunENN` to Lebesgue integration against `γ.toMeasure`. -/
theorem liftedFunENN_eq_lintegral (γ : PointConfig ℂ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    liftedFunENN f γ = ∫⁻ x, f x ∂γ.toMeasure := by
  rw [liftedFunENN_def, γ.lintegral_toMeasure hf]

/-- Bridge from `liftedFun` to Bochner integration against `γ.toMeasure`. -/
theorem liftedFun_eq_integral (γ : PointConfig ℂ) {f : ℂ → ℝ} (hf_meas : Measurable f)
    (hf : Integrable f γ.toMeasure) :
    liftedFun f γ = ∫ x, f x ∂γ.toMeasure := by
  rw [liftedFun_def, γ.integral_toMeasure hf_meas hf]

/-- Nonnegative `ℝ≥0∞`-valued Laplace functional of `poissonConfigMeasure 1 σ` (`main.tex:237`). -/
theorem laplaceFunctional_poissonConfigMeasure (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ γ, (ENNReal.expNeg (liftedFunENN f γ) : ℝ≥0∞) ∂(poissonConfigMeasure 1 σ) =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂σ) : ℝ≥0∞) := by
  have hP := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (S := ℂ) 1 σ
  have hlap := hP.laplaceFunctional_eq_expNeg hf
  rw [Measure.laplaceFunctional_def, one_smul] at hlap
  rw [← hlap]
  refine lintegral_congr fun γ ↦ ?_
  rw [liftedFunENN_eq_lintegral γ hf]

private lemma lintegral_exp_mul_natCast_poissonMeasure (r : ℝ≥0) (c : ℝ) :
    ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (c * (k : ℝ))) ∂(poissonMeasure r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp c - 1))) := by
  have hsum := hasSum_pow_poissonMeasure r (Real.exp c)
  have hlin := lintegral_ofReal_poissonMeasure (fun k : ℕ ↦ (Real.exp_pos (c * k)).le) r
    (by
      convert hsum using 1
      ext k
      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) c])
  simpa [mul_comm] using hlin

private lemma ncard_eq_natFloor_toMeasure (γ : PointConfig ℂ) {A : Set ℂ}
    (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) :
    (γ.pts ∩ A).ncard = ⌊(γ.toMeasure A).toNNReal⌋₊ := by
  have hfin : (γ.pts ∩ A).Finite := γ.finite_inter hAb
  rw [γ.toMeasure_apply hAm, hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
    ENNReal.toNNReal_natCast, Nat.floor_natCast, Set.ncard_eq_toFinset_card _ hfin]

private lemma lintegral_exp_mul_ncard_poissonConfigMeasure (σ : Measure ℂ)
    [IsLocallyFiniteMeasure σ] [NullSingletonClass σ] {A : Set ℂ}
    (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) (hAσ : σ A < ∞) (c : ℝ) :
    ∫⁻ γ, ENNReal.ofReal (Real.exp (c * ((γ.pts ∩ A).ncard : ℝ)))
      ∂(poissonConfigMeasure 1 σ) =
      ENNReal.ofReal (Real.exp ((σ A).toReal * (Real.exp c - 1))) := by
  have hP := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (S := ℂ) 1 σ
  rw [one_smul] at hP
  have hlaw := hP.hasLaw_natFloor hAm hAσ
  have heq : (fun γ : PointConfig ℂ ↦ (γ.pts ∩ A).ncard) =
      fun γ : PointConfig ℂ ↦ ⌊(γ.toMeasure A).toNNReal⌋₊ :=
    funext fun γ ↦ ncard_eq_natFloor_toMeasure γ hAb hAm
  have hmeas_phi : Measurable (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (c * (k : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_from_top))
  have hmeas_N : Measurable (fun γ : PointConfig ℂ ↦ ⌊(γ.toMeasure A).toNNReal⌋₊) := by
    rw [← heq]
    exact measurable_ncard_inter_of_isBounded hAb hAm
  calc
    ∫⁻ γ, ENNReal.ofReal (Real.exp (c * ((γ.pts ∩ A).ncard : ℝ)))
        ∂(poissonConfigMeasure 1 σ)
      = ∫⁻ γ, ENNReal.ofReal (Real.exp (c * (⌊(γ.toMeasure A).toNNReal⌋₊ : ℝ)))
          ∂(poissonConfigMeasure 1 σ) :=
          lintegral_congr fun γ ↦ by rw [ncard_eq_natFloor_toMeasure γ hAb hAm]
    _ = ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (c * (k : ℝ)))
          ∂((poissonConfigMeasure 1 σ).map fun γ ↦ ⌊(γ.toMeasure A).toNNReal⌋₊) :=
          (lintegral_map hmeas_phi hmeas_N).symm
    _ = ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (c * (k : ℝ)))
          ∂(poissonMeasure (σ A).toNNReal) := by
          rw [hlaw.map_eq]
    _ = ENNReal.ofReal (Real.exp ((σ A).toReal * (Real.exp c - 1))) :=
          lintegral_exp_mul_natCast_poissonMeasure (σ A).toNNReal c

private lemma liftedFun_eq_sum_toFinset (γ : PointConfig ℂ) {K : Set ℂ}
    (hKb : Bornology.IsBounded K) {f : ℂ → ℝ} (hsupp : Function.support f ⊆ K) :
    liftedFun f γ = ∑ x ∈ (γ.finite_inter hKb).toFinset, f x := by
  rw [liftedFun_def]
  have hfin : (γ.pts ∩ K).Finite := γ.finite_inter hKb
  let emb : {y : ℂ // y ∈ hfin.toFinset} ↪ γ.pts :=
    ⟨fun x ↦ ⟨x.1, (hfin.mem_toFinset.mp x.2).1⟩, fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : γ.pts → ℂ) h)⟩
  let s : Finset γ.pts := hfin.toFinset.attach.map emb
  have hzero : ∀ x : γ.pts, x ∉ s → f x.1 = 0 := by
    intro x hx
    by_contra hfx
    apply hx
    have hxK : x.1 ∈ γ.pts ∩ K := ⟨x.2, hsupp hfx⟩
    exact Finset.mem_map.mpr ⟨⟨x.1, hfin.mem_toFinset.mpr hxK⟩, Finset.mem_attach _ _, rfl⟩
  rw [tsum_eq_sum hzero, Finset.sum_map]
  change ∑ x ∈ hfin.toFinset.attach, f x.1 = ∑ x ∈ hfin.toFinset, f x
  exact Finset.sum_attach hfin.toFinset (fun x ↦ f x)

private lemma liftedFun_sum_indicator_eq (γ : PointConfig ℂ) {m : ℕ}
    {A : Fin m → Set ℂ} {c : Fin m → ℝ} (hAb : ∀ i, Bornology.IsBounded (A i)) :
    liftedFun (fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ c i) x) γ =
      ∑ i : Fin m, c i * ((γ.pts ∩ A i).ncard : ℝ) := by
  have hKb : Bornology.IsBounded (⋃ i : Fin m, A i) :=
    Bornology.isBounded_iUnion.mpr hAb
  have hsupp : Function.support (fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ c i) x) ⊆
      ⋃ i : Fin m, A i := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact Set.indicator_of_notMem (fun hi ↦ hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)) _
  rw [liftedFun_eq_sum_toFinset γ hKb hsupp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfinA : (γ.pts ∩ A i).Finite := γ.finite_inter (hAb i)
  have hfinU : (γ.pts ∩ ⋃ j : Fin m, A j).Finite := γ.finite_inter hKb
  have hsub : hfinA.toFinset ⊆ hfinU.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨hx.1, Set.mem_iUnion.mpr ⟨i, hx.2⟩⟩
  rw [← Finset.sum_subset hsub]
  · calc
      ∑ x ∈ hfinA.toFinset, (A i).indicator (fun _ ↦ c i) x
        = ∑ _x ∈ hfinA.toFinset, c i := Finset.sum_congr rfl fun x hx ↦
            Set.indicator_of_mem (hfinA.mem_toFinset.mp hx).2 _
      _ = (hfinA.toFinset.card : ℝ) * c i := by simp [nsmul_eq_mul]
      _ = c i * ((γ.pts ∩ A i).ncard : ℝ) := by
            rw [mul_comm, Set.ncard_eq_toFinset_card _ hfinA]
  · intro x hxU hxA
    have hx_not : x ∉ A i := fun hxi ↦ hxA (hfinA.mem_toFinset.mpr
      ⟨(hfinU.mem_toFinset.mp hxU).1, hxi⟩)
    exact Set.indicator_of_notMem hx_not _

private lemma integral_exp_liftedFun_simple (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] {m : ℕ} {A : Fin m → Set ℂ} {c : Fin m → ℝ}
    (hAb : ∀ i, Bornology.IsBounded (A i)) (hAm : ∀ i, MeasurableSet (A i))
    (hAσ : ∀ i, σ (A i) < ∞) (hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∫ γ, Real.exp (liftedFun (fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ c i) x) γ)
      ∂(poissonConfigMeasure 1 σ) =
      Real.exp (∫ x, (Real.exp (∑ i : Fin m, (A i).indicator (fun _ ↦ c i) x) - 1) ∂σ) := by
  let P := poissonConfigMeasure 1 σ
  let g : ℂ → ℝ := fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ c i) x
  have hP := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (S := ℂ) 1 σ
  rw [one_smul] at hP
  have hind : iIndepFun (fun (i : Fin m) (γ : PointConfig ℂ) ↦
      ENNReal.ofReal (Real.exp (c i * ((γ.pts ∩ A i).ncard : ℝ)))) P := by
    have hind0 := hP.iIndepFun hAm hAσ hdisj
    have hcomp := hind0.comp (fun (i : Fin m) (t : ℝ≥0∞) ↦
      ENNReal.ofReal (Real.exp (c i * (⌊t.toNNReal⌋₊ : ℝ)))) fun i ↦ by
        refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
        exact measurable_const.mul
          (measurable_from_top.comp (Nat.measurable_floor.comp ENNReal.measurable_toNNReal))
    have hfun_eq : (fun (i : Fin m) (γ : PointConfig ℂ) ↦
        ENNReal.ofReal (Real.exp (c i * ((γ.pts ∩ A i).ncard : ℝ)))) =
        fun i ↦ (fun t : ℝ≥0∞ ↦ ENNReal.ofReal (Real.exp (c i * (⌊t.toNNReal⌋₊ : ℝ)))) ∘
          (fun γ : PointConfig ℂ ↦ γ.toMeasure (A i)) := by
      ext i γ
      simp only [Function.comp_apply, ncard_eq_natFloor_toMeasure γ (hAb i) (hAm i)]
    rw [hfun_eq]
    exact hcomp
  have hmeas_fac : ∀ i : Fin m, Measurable (fun γ : PointConfig ℂ ↦
      ENNReal.ofReal (Real.exp (c i * ((γ.pts ∩ A i).ncard : ℝ)))) := fun i ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_from_top.comp
        (measurable_ncard_inter_of_isBounded (hAb i) (hAm i)))))
  have hlin : ∫⁻ γ, ENNReal.ofReal (Real.exp (liftedFun g γ)) ∂P =
      ENNReal.ofReal (Real.exp (∑ i : Fin m, (σ (A i)).toReal * (Real.exp (c i) - 1))) := by
    calc
      ∫⁻ γ, ENNReal.ofReal (Real.exp (liftedFun g γ)) ∂P
        = ∫⁻ γ, ∏ i ∈ Finset.univ,
            ENNReal.ofReal (Real.exp (c i * ((γ.pts ∩ A i).ncard : ℝ))) ∂P := by
            refine lintegral_congr fun γ ↦ ?_
            rw [liftedFun_sum_indicator_eq γ hAb, Real.exp_sum,
              ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
      _ = ∏ i ∈ Finset.univ, ∫⁻ γ,
            ENNReal.ofReal (Real.exp (c i * ((γ.pts ∩ A i).ncard : ℝ))) ∂P :=
            lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind hmeas_fac
      _ = ∏ i ∈ Finset.univ,
            ENNReal.ofReal (Real.exp ((σ (A i)).toReal * (Real.exp (c i) - 1))) :=
            Finset.prod_congr rfl fun i _ ↦
              lintegral_exp_mul_ncard_poissonConfigMeasure σ (hAb i) (hAm i) (hAσ i) (c i)
      _ = ENNReal.ofReal (Real.exp (∑ i : Fin m, (σ (A i)).toReal * (Real.exp (c i) - 1))) := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), Real.exp_sum]
  have hmeas_lhs : Measurable (fun γ : PointConfig ℂ ↦ Real.exp (liftedFun g γ)) := by
    have hfun : (fun γ : PointConfig ℂ ↦ Real.exp (liftedFun g γ)) =
        fun γ ↦ Real.exp (∑ i : Fin m, c i * ((γ.pts ∩ A i).ncard : ℝ)) :=
      funext fun γ ↦ congrArg Real.exp (liftedFun_sum_indicator_eq γ hAb)
    rw [hfun]
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact measurable_const.mul
      (measurable_from_top.comp (measurable_ncard_inter_of_isBounded (hAb i) (hAm i)))
  have hInt_lhs : Integrable (fun γ : PointConfig ℂ ↦ Real.exp (liftedFun g γ)) P := by
    refine ⟨hmeas_lhs.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun γ : PointConfig ℂ ↦ ‖Real.exp (liftedFun g γ)‖ₑ) =
        fun γ ↦ ENNReal.ofReal (Real.exp (liftedFun g γ)) := by
      ext γ
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [hnorm, hlin]
    exact ENNReal.ofReal_lt_top
  have hlhs_eq : ∫ γ, Real.exp (liftedFun g γ) ∂P =
      Real.exp (∑ i : Fin m, (σ (A i)).toReal * (Real.exp (c i) - 1)) := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun γ ↦ (Real.exp_pos (liftedFun g γ)).le)
      hInt_lhs.aestronglyMeasurable
    rw [h1, hlin, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hrhs_eq : ∫ x, (Real.exp (g x) - 1) ∂σ =
      ∑ i : Fin m, (σ (A i)).toReal * (Real.exp (c i) - 1) := by
    have hpt : (fun x : ℂ ↦ Real.exp (g x) - 1) =
        fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ Real.exp (c i) - 1) x := by
      ext x
      by_cases hx : ∃ i : Fin m, x ∈ A i
      · rcases hx with ⟨i, hi⟩
        have hgi : g x = c i := by
          dsimp only [g]
          rw [Finset.sum_eq_single i]
          · exact Set.indicator_of_mem hi _
          · intro j _ hji
            exact Set.indicator_of_notMem (fun hj ↦ (hdisj hji).le_bot ⟨hj, hi⟩) _
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        rw [hgi, Finset.sum_eq_single i]
        · exact (Set.indicator_of_mem hi (fun _ ↦ Real.exp (c i) - 1)).symm
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj ↦ (hdisj hji).le_bot ⟨hj, hi⟩) _
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · push Not at hx
        have hg0 : g x = 0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _
        have hs0 : ∑ i : Fin m, (A i).indicator (fun _ ↦ Real.exp (c i) - 1) x = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _
        rw [hg0, hs0, Real.exp_zero, sub_self]
    have hint_term : ∀ i : Fin m,
        Integrable ((A i).indicator (fun _ : ℂ ↦ Real.exp (c i) - 1)) σ := fun i ↦
      (integrableOn_const (hAσ i).ne).integrable_indicator (hAm i)
    have hsum_int : ∀ s : Finset (Fin m),
        Integrable (fun x ↦ ∑ i ∈ s, (A i).indicator (fun _ : ℂ ↦ Real.exp (c i) - 1) x) σ ∧
        ∫ x, (∑ i ∈ s, (A i).indicator (fun _ : ℂ ↦ Real.exp (c i) - 1) x) ∂σ =
          ∑ i ∈ s, ∫ x, (A i).indicator (fun _ : ℂ ↦ Real.exp (c i) - 1) x ∂σ := by
      intro s
      classical
      refine Finset.induction_on s ⟨by simp, by simp⟩
        fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_term a).add ih.1, by rw [integral_add (hint_term a) ih.1, ih.2]⟩
    rw [hpt, (hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ (hAm i), smul_eq_mul, Measure.real]
  rw [hlhs_eq, hrhs_eq]

/-- Real-valued exponential Laplace transform of `poissonConfigMeasure 1 σ` (`main.tex:237`):
for every continuous compactly supported `f : ℂ → ℝ`,
`∫ γ, exp ⟨f, γ⟩ dπ_σ(γ) = exp (∫ x, (exp (f x) - 1) dσ(x))`. -/
theorem integral_exp_liftedFun_poissonConfigMeasure (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] {f : ℂ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∫ γ, Real.exp (liftedFun f γ) ∂(poissonConfigMeasure 1 σ) =
      Real.exp (∫ x, (Real.exp (f x) - 1) ∂σ) := by
  let P := poissonConfigMeasure 1 σ
  let K : Set ℂ := tsupport f
  have hKc : IsCompact K := hf_supp
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKb : Bornology.IsBounded K := hKc.isBounded
  have hKσ : σ K < ∞ := hKc.measure_lt_top
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn hf_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hf_bound : ∀ x : ℂ, |f x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact hM_nonneg
  let m : ℕ → ℕ := fun n ↦ ⌊((n : ℝ) + 1) * (2 * M)⌋₊ + 1
  let A : ∀ n : ℕ, Fin (m n) → Set ℂ := fun n i ↦
    K ∩ {x : ℂ | ⌊((n : ℝ) + 1) * (f x + M)⌋₊ = i.val}
  let c : ∀ n : ℕ, Fin (m n) → ℝ := fun n i ↦ (i.val : ℝ) / ((n : ℝ) + 1) - M
  let g : ℕ → ℂ → ℝ := fun n x ↦ ∑ i : Fin (m n), (A n i).indicator (fun _ ↦ c n i) x
  have hAb : ∀ n i, Bornology.IsBounded (A n i) := fun n i ↦ hKb.subset Set.inter_subset_left
  have hAm : ∀ n i, MeasurableSet (A n i) := fun n i ↦ by
    refine hKm.inter ?_
    have hm_floor : Measurable (fun x : ℂ ↦ ⌊((n : ℝ) + 1) * (f x + M)⌋₊) :=
      (measurable_const.mul (hf_cont.measurable.add measurable_const)).nat_floor
    exact hm_floor (measurableSet_singleton i.val)
  have hAσ : ∀ n i, σ (A n i) < ∞ := fun n i ↦
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) hKσ
  have hdisj : ∀ n, Pairwise (Function.onFun Disjoint (A n)) := fun n i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij (Fin.ext (hxi.2.symm.trans hxj.2))
  have hg_supp : ∀ n, Function.support (g n) ⊆ K := fun n x hx ↦ by
    by_contra hxK
    apply hx
    exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun (hi : x ∈ A n i) ↦ hxK hi.1) _
  have hg_approx : ∀ n x, |g n x - f x| ≤ 1 / ((n : ℝ) + 1) ∧ |g n x| ≤ M := by
    intro n x
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_cases hx : x ∈ K
    · have hfxM_nonneg : 0 ≤ f x + M := by linarith [(abs_le.mp (hf_bound x)).1]
      have hfxM_le : f x + M ≤ 2 * M := by linarith [(abs_le.mp (hf_bound x)).2]
      set k : ℕ := ⌊((n : ℝ) + 1) * (f x + M)⌋₊
      have hk_lt : k < m n := by
        have hle : k ≤ ⌊((n : ℝ) + 1) * (2 * M)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left hfxM_le hn_pos.le)
        exact Nat.lt_succ_of_le hle
      let i0 : Fin (m n) := ⟨k, hk_lt⟩
      have hxi0 : x ∈ A n i0 := ⟨hx, rfl⟩
      have hgx : g n x = c n i0 := by
        dsimp only [g]
        rw [Finset.sum_eq_single i0]
        · exact Set.indicator_of_mem hxi0 _
        · intro j _ hji
          exact Set.indicator_of_notMem (fun hj ↦ (hdisj n hji).le_bot ⟨hj, hxi0⟩) _
        · intro hi; exact absurd (Finset.mem_univ i0) hi
      have hfloor_le : (k : ℝ) ≤ ((n : ℝ) + 1) * (f x + M) :=
        Nat.floor_le (mul_nonneg hn_pos.le hfxM_nonneg)
      have hlt_floor : ((n : ℝ) + 1) * (f x + M) < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hci_le : c n i0 ≤ f x := by
        dsimp only [c, i0]
        have hdiv : (k : ℝ) / ((n : ℝ) + 1) ≤ f x + M := (div_le_iff₀ hn_pos).mpr (by linarith)
        linarith
      have hci_ge : f x - 1 / ((n : ℝ) + 1) < c n i0 := by
        dsimp only [c, i0]
        have hdiv : f x + M < ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
          (lt_div_iff₀ hn_pos).mpr (by linarith)
        rw [add_div] at hdiv
        linarith
      have hci_lb : -M ≤ c n i0 := by
        dsimp only [c, i0]
        have : (0 : ℝ) ≤ (k : ℝ) / ((n : ℝ) + 1) := by positivity
        linarith
      rw [hgx]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨hci_lb, ?_⟩⟩
      exact hci_le.trans (abs_le.mp (hf_bound x)).2
    · have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hgx0 : g n x = 0 := by
        by_contra hne
        exact hx (hg_supp n hne)
      rw [hgx0, hfx0, sub_zero, abs_zero]
      exact ⟨by positivity, hM_nonneg⟩
  have hlifted_tendsto : ∀ γ : PointConfig ℂ,
      Tendsto (fun n ↦ liftedFun (g n) γ) atTop (𝓝 (liftedFun f γ)) := by
    intro γ
    have hfin := γ.finite_inter hKb
    have hdiff : ∀ n, |liftedFun (g n) γ - liftedFun f γ| ≤
        (hfin.toFinset.card : ℝ) / ((n : ℝ) + 1) := by
      intro n
      rw [liftedFun_eq_sum_toFinset γ hKb (hg_supp n),
        liftedFun_eq_sum_toFinset γ hKb (subset_tsupport f), ← Finset.sum_sub_distrib]
      calc
        |∑ x ∈ hfin.toFinset, (g n x - f x)|
          ≤ ∑ x ∈ hfin.toFinset, |g n x - f x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ hfin.toFinset, (1 / ((n : ℝ) + 1)) :=
            Finset.sum_le_sum fun x _ ↦ (hg_approx n x).1
        _ = (hfin.toFinset.card : ℝ) / ((n : ℝ) + 1) := by
            simp [nsmul_eq_mul, div_eq_mul_inv]
    have hzero : Tendsto (fun n : ℕ ↦ (hfin.toFinset.card : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hdiff n)
      hzero
  have hmeas_g : ∀ n, Measurable (fun γ : PointConfig ℂ ↦ Real.exp (liftedFun (g n) γ)) := by
    intro n
    have hfun : (fun γ : PointConfig ℂ ↦ Real.exp (liftedFun (g n) γ)) =
        fun γ ↦ Real.exp (∑ i : Fin (m n), c n i * ((γ.pts ∩ A n i).ncard : ℝ)) :=
      funext fun γ ↦ congrArg Real.exp (liftedFun_sum_indicator_eq γ (hAb n))
    rw [hfun]
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact measurable_const.mul
      (measurable_from_top.comp (measurable_ncard_inter_of_isBounded (hAb n i) (hAm n i)))
  let dom : PointConfig ℂ → ℝ := fun γ ↦ Real.exp (M * ((γ.pts ∩ K).ncard : ℝ))
  have hdom_int : Integrable dom P := by
    have hmeas_dom : Measurable dom :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (measurable_from_top.comp (measurable_ncard_inter_of_isBounded hKb hKm)))
    refine ⟨hmeas_dom.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun γ ↦ ‖dom γ‖ₑ) = fun γ ↦ ENNReal.ofReal (dom γ) := by
      ext γ; exact Real.eNorm_eq_ofReal (Real.exp_pos _).le
    rw [hnorm, lintegral_exp_mul_ncard_poissonConfigMeasure σ hKb hKm hKσ M]
    exact ENNReal.ofReal_lt_top
  have hlhs_tendsto : Tendsto (fun n ↦ ∫ γ, Real.exp (liftedFun (g n) γ) ∂P) atTop
      (𝓝 (∫ γ, Real.exp (liftedFun f γ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (hmeas_g n).aestronglyMeasurable) hdom_int ?_ ?_
    · intro n
      refine Eventually.of_forall fun γ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hfin := γ.finite_inter hKb
      rw [liftedFun_eq_sum_toFinset γ hKb (hg_supp n)]
      calc
        ∑ x ∈ hfin.toFinset, g n x
          ≤ ∑ _x ∈ hfin.toFinset, M :=
            Finset.sum_le_sum fun x _ ↦ (abs_le.mp (hg_approx n x).2).2
        _ = M * ((γ.pts ∩ K).ncard : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hfin]
    · exact Eventually.of_forall fun γ ↦ (Real.continuous_exp.tendsto _).comp (hlifted_tendsto γ)
  have hrhs_tendsto : Tendsto
      (fun n ↦ Real.exp (∫ x, (Real.exp (g n x) - 1) ∂σ)) atTop
      (𝓝 (Real.exp (∫ x, (Real.exp (f x) - 1) ∂σ))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    let domR : ℂ → ℝ := K.indicator (fun _ ↦ Real.exp M + 1)
    have hdomR_int : Integrable domR σ :=
      (integrableOn_const hKσ.ne).integrable_indicator hKm
    refine tendsto_integral_of_dominated_convergence domR ?_ hdomR_int ?_ ?_
    · intro n
      have hmg : Measurable (g n) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hAm n i)
      exact ((Real.continuous_exp.measurable.comp hmg).sub measurable_const).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      dsimp only [domR]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
        have hle : Real.exp (g n x) ≤ Real.exp M :=
          Real.exp_le_exp.mpr (abs_le.mp (hg_approx n x).2).2
        have hpos : 0 < Real.exp (g n x) := Real.exp_pos _
        exact abs_le.mpr ⟨by linarith [Real.exp_pos M], by linarith⟩
      · have hgx0 : g n x = 0 := by
          by_contra hne
          exact hx (hg_supp n hne)
        rw [Set.indicator_of_notMem hx, hgx0, Real.exp_zero, sub_self, norm_zero]
    · refine Eventually.of_forall fun x ↦ ?_
      have hg_tend : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact squeeze_zero (fun n ↦ norm_nonneg _)
          (fun n ↦ by simpa [Real.norm_eq_abs] using (hg_approx n x).1) hzero
      exact ((Real.continuous_exp.tendsto _).comp hg_tend).sub tendsto_const_nhds
  have heq_n : ∀ n, ∫ γ, Real.exp (liftedFun (g n) γ) ∂P =
      Real.exp (∫ x, (Real.exp (g n x) - 1) ∂σ) := fun n ↦
    integral_exp_liftedFun_simple σ (hAb n) (hAm n) (hAσ n) (hdisj n)
  exact tendsto_nhds_unique (hlhs_tendsto.congr fun n ↦ heq_n n) hrhs_tendsto

/-- Equation (2) (`\label{linear}`, `main.tex:242–245`) in `ℝ≥0∞`:
`∫⁻ γ, ∑' x : γ.pts, f x dπ_σ(γ) = ∫⁻ z, f z dσ(z)`. -/
theorem lintegral_liftedFunENN_poissonConfigMeasure (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ γ, liftedFunENN f γ ∂(poissonConfigMeasure 1 σ) = ∫⁻ z, f z ∂σ := by
  have hP := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (S := ℂ) 1 σ
  rw [one_smul] at hP
  calc
    ∫⁻ γ, liftedFunENN f γ ∂(poissonConfigMeasure 1 σ)
      = ∫⁻ γ, ∫⁻ z, f z ∂γ.toMeasure ∂(poissonConfigMeasure 1 σ) :=
          lintegral_congr fun γ ↦ liftedFunENN_eq_lintegral γ hf
    _ = ∫⁻ z, f z ∂σ := hP.lintegral_lintegral_eq hf

/-- Equation (2) (`\label{linear}`, `main.tex:242–245`) for `f ∈ L¹(ℂ, σ)`:
`∫ γ, ⟨f, γ⟩ dπ_σ(γ) = ∫ z, f z dσ(z)`. -/
theorem integral_liftedFun_poissonConfigMeasure (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] {f : ℂ → ℝ} (hf : Measurable f) (hint : Integrable f σ) :
    ∫ γ, liftedFun f γ ∂(poissonConfigMeasure 1 σ) = ∫ z, f z ∂σ := by
  have hP := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (S := ℂ) 1 σ
  rw [one_smul] at hP
  have hae : ∀ᵐ γ ∂(poissonConfigMeasure 1 σ), liftedFun f γ = ∫ z, f z ∂γ.toMeasure :=
    (hP.ae_integrable hf hint).mono fun γ hγ ↦ liftedFun_eq_integral γ hf hγ
  rw [integral_congr_ae hae, hP.integral_integral_eq hf hint]

/-! ### 2. Ball decomposition (`main.tex:249–262`) -/

/-- Every configuration `γ ∈ Γ(ℂ)` has finitely many points in the closed ball `B_R`
(`main.tex:254`). -/
theorem finite_inter_closedBall (γ : PointConfig ℂ) (R : ℝ) :
    (γ.pts ∩ Metric.closedBall 0 R).Finite :=
  γ.finite_inter Metric.isBounded_closedBall

/-- Intensity measure decomposition `σ = σ_R + σ_R^c` (`main.tex:257`). -/
theorem measure_restrict_closedBall_add_compl (σ : Measure ℂ) (R : ℝ) :
    σ.restrict (Metric.closedBall 0 R) + σ.restrict (Metric.closedBall 0 R)ᶜ = σ :=
  Measure.restrict_add_restrict_compl measurableSet_closedBall

/-- Product decomposition of the Poisson measure `π_σ = π_{σ_R} ⊗ π_{σ_R^c}` under the
ball/complement window map (`main.tex:261`). -/
theorem map_window_closedBall_compl_poissonConfigMeasure (σ : Measure ℂ)
    [IsLocallyFiniteMeasure σ] [NullSingletonClass σ] (R : ℝ) :
    (poissonConfigMeasure 1 σ).map
        (fun γ : PointConfig ℂ ↦
          (γ.window (Metric.closedBall 0 R), γ.window (Metric.closedBall 0 R)ᶜ)) =
      (poissonConfigMeasure 1 (σ.restrict (Metric.closedBall 0 R))).prod
        (poissonConfigMeasure 1 (σ.restrict (Metric.closedBall 0 R)ᶜ)) := by
  have hB : MeasurableSet (Metric.closedBall (0 : ℂ) R) := measurableSet_closedBall
  have hm1 := measurable_window_of_measurableSet (S := ℂ) hB
  have hm2 := measurable_window_of_measurableSet (S := ℂ) hB.compl
  have hind := indepFun_window_compl_poissonConfigMeasure (S := ℂ) 1 σ hB
  rw [hind.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    ← windowPoissonConfigMeasure_of_measurableSet 1 σ hB,
    ← windowPoissonConfigMeasure_of_measurableSet 1 σ hB.compl,
    windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict 1 σ hB,
    windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict 1 σ hB.compl]

/-! ### 3. Random Weierstrass product (`main.tex:289–298`) -/

/-- Simple nonzero zero-divisor associated to a point configuration `γ ∈ Γ(ℂ)`: multiplicity `1`
at every `w ∈ γ.pts` with `w ≠ 0`, and `0` elsewhere. -/
noncomputable def simpleDivisor (γ : PointConfig ℂ) (w : ℂ) : ℕ := by
  classical
  exact if w ∈ γ.pts ∧ w ≠ 0 then 1 else 0

/-- Defining equation for `simpleDivisor`. -/
theorem simpleDivisor_def (γ : PointConfig ℂ) (w : ℂ) :
    simpleDivisor γ w = by
      classical
      exact if w ∈ γ.pts ∧ w ≠ 0 then 1 else 0 := (rfl)

/-- `simpleDivisor γ` vanishes at the origin `0`. -/
@[simp]
theorem simpleDivisor_zero (γ : PointConfig ℂ) : simpleDivisor γ 0 = 0 := by
  classical
  rw [simpleDivisor_def]
  simp

/-- Membership in `Function.support (simpleDivisor γ)`. -/
theorem mem_support_simpleDivisor_iff (γ : PointConfig ℂ) {w : ℂ} :
    w ∈ Function.support (simpleDivisor γ) ↔ w ∈ γ.pts ∧ w ≠ 0 := by
  classical
  rw [Function.mem_support, simpleDivisor_def]
  split_ifs with h <;> simp [h]

/-- On its support, `simpleDivisor γ` takes the value `1`. -/
theorem simpleDivisor_of_mem_support (γ : PointConfig ℂ) {w : ℂ}
    (hw : w ∈ Function.support (simpleDivisor γ)) :
    simpleDivisor γ w = 1 := by
  classical
  rw [mem_support_simpleDivisor_iff] at hw
  rw [simpleDivisor_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

/-- Every configuration `γ ∈ Γ(ℂ)` defines a canonical divisor `simpleDivisor γ`. -/
theorem isCanonicalDivisor_simpleDivisor (γ : PointConfig ℂ) :
    Complex.IsCanonicalDivisor (simpleDivisor γ) := by
  rw [Complex.isCanonicalDivisor_iff]
  refine ⟨simpleDivisor_zero γ, fun R ↦ ?_⟩
  refine (finite_inter_closedBall γ R).subset fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq, mem_support_simpleDivisor_iff] at hw
  exact ⟨hw.1.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2⟩

/-- The canonical genus-`p` random Weierstrass product `Π_p(z, γ)` (`main.tex:291`). -/
noncomputable def poissonWeierstrassProduct (p : ℕ) (γ : PointConfig ℂ) (z : ℂ) : ℂ :=
  Complex.divisorCanonicalProduct p (simpleDivisor γ) z

/-- Defining equation for `poissonWeierstrassProduct`. -/
theorem poissonWeierstrassProduct_def (p : ℕ) (γ : PointConfig ℂ) (z : ℂ) :
    poissonWeierstrassProduct p γ z = Complex.divisorCanonicalProduct p (simpleDivisor γ) z := (rfl)

/-- Function-level defining equation for `poissonWeierstrassProduct`. -/
theorem poissonWeierstrassProduct_eq_divisorCanonicalProduct (p : ℕ) (γ : PointConfig ℂ) :
    poissonWeierstrassProduct p γ = Complex.divisorCanonicalProduct p (simpleDivisor γ) := (rfl)

/-- Explicit infinite-product formula `Π_p(z, γ) = ∏' x : {x // x ∈ γ.pts ∧ x ≠ 0}, E_p(z / x)`
(`main.tex:291`). -/
theorem poissonWeierstrassProduct_eq_tprod (p : ℕ) (γ : PointConfig ℂ) (z : ℂ) :
    poissonWeierstrassProduct p γ z =
      ∏' x : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0},
        Complex.weierstrassFactorWeierstrassFactor p (z / x.1) := by
  rw [poissonWeierstrassProduct_def, Complex.divisorCanonicalProduct_def]
  let e : Function.support (simpleDivisor γ) ≃ {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_support_simpleDivisor_iff γ
  rw [← e.tprod_eq (fun x ↦ Complex.weierstrassFactorWeierstrassFactor p (z / x.1))]
  refine tprod_congr fun ρ ↦ ?_
  rw [simpleDivisor_of_mem_support γ ρ.2, pow_one]
  rfl

private lemma summable_divisor_mul_iff (p : ℕ) (γ : PointConfig ℂ) :
    Summable (fun ρ : Function.support (simpleDivisor γ) ↦
        (simpleDivisor γ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))) ↔
      Summable (fun x : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} ↦ ‖x.1‖ ^ (-(p + 1 : ℝ))) := by
  let e : Function.support (simpleDivisor γ) ≃ {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_support_simpleDivisor_iff γ
  rw [← e.summable_iff]
  refine summable_congr fun ρ ↦ ?_
  rw [simpleDivisor_of_mem_support γ ρ.2]
  simp [e]

/-- Ball/tail factorization of `Π_p(z, γ)` (`main.tex:295–297`): for `R ≥ 0` and any configuration
satisfying the convergence exponent condition `∑ ‖x‖^{-(p+1)} < ∞`,
`Π_p(z, γ) = (∏_{x ∈ γ_R, x ≠ 0} E_p(z/x)) * (∏_{x ∈ γ_R^c} E_p(z/x))`. -/
theorem poissonWeierstrassProduct_ball_decomp (p : ℕ) (γ : PointConfig ℂ) {R : ℝ} (hR : 0 ≤ R)
    (z : ℂ)
    (hsum : Summable (fun x : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} ↦ ‖x.1‖ ^ (-(p + 1 : ℝ)))) :
    poissonWeierstrassProduct p γ z =
      (∏' x : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0 ∧ ‖x‖ ≤ R},
          Complex.weierstrassFactorWeierstrassFactor p (z / x.1)) *
        (∏' x : {x : ℂ // x ∈ γ.pts ∧ R < ‖x‖},
          Complex.weierstrassFactorWeierstrassFactor p (z / x.1)) := by
  classical
  let D₁ : ℂ → ℕ := fun w ↦ if w ∈ γ.pts ∧ w ≠ 0 ∧ ‖w‖ ≤ R then 1 else 0
  let D₂ : ℂ → ℕ := fun w ↦ if w ∈ γ.pts ∧ R < ‖w‖ then 1 else 0
  have hD_add : simpleDivisor γ = fun w ↦ D₁ w + D₂ w := by
    ext w
    rw [simpleDivisor_def]
    dsimp only [D₁, D₂]
    by_cases hw : w ∈ γ.pts
    · by_cases hle : ‖w‖ ≤ R
      · have hnot : ¬ (R < ‖w‖) := not_lt.mpr hle
        by_cases h0 : w ≠ 0 <;> simp [hw, hle, hnot, h0]
      · have hgt : R < ‖w‖ := lt_of_not_ge hle
        have h0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hR hgt)
        simp [hw, hle, hgt, h0]
    · simp [hw]
  have hsupp₁ : ∀ w, w ∈ Function.support D₁ ↔ w ∈ γ.pts ∧ w ≠ 0 ∧ ‖w‖ ≤ R := fun w ↦ by
    dsimp only [D₁]; rw [Function.mem_support]; split_ifs with h <;> simp [h]
  have hsupp₂ : ∀ w, w ∈ Function.support D₂ ↔ w ∈ γ.pts ∧ R < ‖w‖ := fun w ↦ by
    dsimp only [D₂]; rw [Function.mem_support]; split_ifs with h <;> simp [h]
  have hD₁ : Complex.IsCanonicalDivisor D₁ := by
    rw [Complex.isCanonicalDivisor_iff]
    refine ⟨by simp [D₁], fun r ↦ (finite_inter_closedBall γ r).subset fun w hw ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hsupp₁] at hw
    exact ⟨hw.1.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2⟩
  have hD₂ : Complex.IsCanonicalDivisor D₂ := by
    rw [Complex.isCanonicalDivisor_iff]
    refine ⟨by simp [D₂, not_lt.mpr hR], fun r ↦ (finite_inter_closedBall γ r).subset fun w hw ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hsupp₂] at hw
    exact ⟨hw.1.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hw.2⟩
  have hsum₁ : Summable (fun ρ : Function.support D₁ ↦
      (D₁ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))) := by
    let f : Function.support D₁ → {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} :=
      fun ρ ↦ ⟨ρ.1, (hsupp₁ ρ.1).mp ρ.2 |>.1, (hsupp₁ ρ.1).mp ρ.2 |>.2.1⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} → ℂ) h)
    refine (hsum.comp_injective hf_inj).congr fun ρ ↦ ?_
    have hρ : D₁ ρ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ((hsupp₁ ρ.1).mp ρ.2) h
    simp [f, hρ]
  have hsum₂ : Summable (fun ρ : Function.support D₂ ↦
      (D₂ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))) := by
    let f : Function.support D₂ → {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} :=
      fun ρ ↦ ⟨ρ.1, ((hsupp₂ ρ.1).mp ρ.2).1,
        norm_pos_iff.mp (lt_of_le_of_lt hR ((hsupp₂ ρ.1).mp ρ.2).2)⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} → ℂ) h)
    refine (hsum.comp_injective hf_inj).congr fun ρ ↦ ?_
    have hρ : D₂ ρ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ((hsupp₂ ρ.1).mp ρ.2) h
    simp [f, hρ]
  rw [poissonWeierstrassProduct_def, hD_add,
    Complex.divisorCanonicalProduct_add hD₁ hD₂ hsum₁ hsum₂ z,
    Complex.divisorCanonicalProduct_def, Complex.divisorCanonicalProduct_def]
  congr 1
  · let e₁ : Function.support D₁ ≃ {x : ℂ // x ∈ γ.pts ∧ x ≠ 0 ∧ ‖x‖ ≤ R} :=
      Equiv.subtypeEquivRight hsupp₁
    rw [← e₁.tprod_eq (fun x ↦ Complex.weierstrassFactorWeierstrassFactor p (z / x.1))]
    refine tprod_congr fun ρ ↦ ?_
    have hρ : D₁ ρ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ((hsupp₁ ρ.1).mp ρ.2) h
    simp [e₁, hρ]
  · let e₂ : Function.support D₂ ≃ {x : ℂ // x ∈ γ.pts ∧ R < ‖x‖} :=
      Equiv.subtypeEquivRight hsupp₂
    rw [← e₂.tprod_eq (fun x ↦ Complex.weierstrassFactorWeierstrassFactor p (z / x.1))]
    refine tprod_congr fun ρ ↦ ?_
    have hρ : D₂ ρ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ((hsupp₂ ρ.1).mp ρ.2) h
    simp [e₂, hρ]

/-! ### 4. Polar-coordinate tail integral (`main.tex:320–323`) -/

/-- Exact polar-coordinate evaluation of the tail integral
`∫⁻ x in (closedBall 0 R)ᶜ, ‖x‖^{-(p+1)} dx = 2π / ((p - 1) * R^(p - 1))`
for `p ≥ 2` and `R > 0` (`main.tex:320–323`). -/
theorem lintegral_inv_norm_pow_compl_closedBall_eq {p : ℕ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in (Metric.closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂volume =
      ENNReal.ofReal (2 * Real.pi / (((p : ℝ) - 1) * R ^ ((p : ℝ) - 1))) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hnegp : -(p : ℝ) < -1 := by linarith
  rw [← lintegral_indicator measurableSet_closedBall.compl,
    ← Complex.lintegral_comp_polarCoord_symm, _root_.polarCoord_target]
  have hcongr : ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal q.1 •
        ((Metric.closedBall (0 : ℂ) R)ᶜ).indicator
          (fun x : ℂ ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ)))) (Complex.polarCoord.symm q) ∂volume =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ((Set.Ioi R).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(p : ℝ)))) q.1) *
          (1 : ℝ≥0∞) ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ ?_
    have hq1 : 0 < q.1 := hq.1
    have hnorm : ‖Complex.polarCoord.symm q‖ = q.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hq1]
    have hmem : Complex.polarCoord.symm q ∈ (Metric.closedBall (0 : ℂ) R)ᶜ ↔ q.1 ∈ Set.Ioi R := by
      simp [Metric.mem_closedBall, dist_zero_right, abs_of_pos hq1]
    rw [smul_eq_mul, mul_one]
    by_cases hr : q.1 ∈ Set.Ioi R
    · rw [Set.indicator_of_mem (hmem.mpr hr), Set.indicator_of_mem hr, hnorm,
        ← ENNReal.ofReal_mul hq1.le]
      congr 1
      calc
        q.1 * q.1 ^ (-(p + 1 : ℝ))
          = q.1 ^ (1 : ℝ) * q.1 ^ (-(p + 1 : ℝ)) := by rw [Real.rpow_one]
        _ = q.1 ^ ((1 : ℝ) + -(p + 1 : ℝ)) := (Real.rpow_add hq1 _ _).symm
        _ = q.1 ^ (-(p : ℝ)) := by congr 1; ring
    · rw [Set.indicator_of_notMem (mt hmem.mp hr), Set.indicator_of_notMem hr, mul_zero]
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_r : Measurable ((Set.Ioi R).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(p : ℝ))))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioi
  rw [lintegral_prod_mul hmeas_r.aemeasurable measurable_const.aemeasurable,
    lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  have hrad_sub : Set.Ioi R ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ lt_trans hR hr
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr hrad_sub]
  have hint_rad : IntegrableOn (fun r : ℝ ↦ r ^ (-(p : ℝ))) (Set.Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hnegp hR
  have hrad_nonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioi R)), 0 ≤ r ^ (-(p : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
      Real.rpow_nonneg (lt_trans hR hr).le _
  have hrad_eq : ∫⁻ r in Set.Ioi R, ENNReal.ofReal (r ^ (-(p : ℝ))) ∂volume =
      ENNReal.ofReal (∫ r in Set.Ioi R, r ^ (-(p : ℝ))) :=
    (ofReal_integral_eq_lintegral_ofReal hint_rad hrad_nonneg).symm
  rw [hrad_eq, integral_Ioi_rpow_of_lt hnegp hR,
    ← ENNReal.ofReal_mul (by
      have hden : -(p : ℝ) + 1 < 0 := by linarith
      have hnum : 0 ≤ R ^ (-(p : ℝ) + 1) := Real.rpow_nonneg hR.le _
      exact div_nonneg_of_nonpos (by linarith) hden.le)]
  congr 1
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1p_ne : -(p : ℝ) + 1 ≠ 0 := by linarith
  have hRpow_ne : R ^ ((p : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hrpow_inv : R ^ (-(p : ℝ) + 1) = (R ^ ((p : ℝ) - 1))⁻¹ := by
    rw [← Real.rpow_neg hR.le]
    congr 1
    ring
  rw [hrpow_inv]
  field_simp [hp1_ne, h1p_ne, hRpow_ne]
  ring

/-- Finiteness of the polar-coordinate tail integral for `p ≥ 2` and `R > 0` (`main.tex:323`). -/
theorem lintegral_inv_norm_pow_compl_closedBall_lt_top {p : ℕ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in (Metric.closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂volume < ⊤ := by
  rw [lintegral_inv_norm_pow_compl_closedBall_eq hp hR]
  exact ENNReal.ofReal_lt_top

/-! ### 5. Theorem 2.3 (`main.tex:300–335`) and paper-proof intermediate estimates -/

private lemma tsum_window_eq_liftedFunENN (γ : PointConfig ℂ) (W : Set ℂ) (F : ℂ → ℝ≥0∞) :
    (∑' x : (γ.window W).pts, F x.1) = liftedFunENN (W.indicator F) γ := by
  classical
  rw [liftedFunENN_def]
  let S : Set γ.pts := {x : γ.pts | x.1 ∈ W}
  have h1 : (∑' x : (γ.window W).pts, F x.1) = ∑' x : S, F x.1.1 := by
    let e : (γ.window W).pts ≃ S :=
      { toFun := fun x ↦
          have hx : x.1 ∈ γ.pts ∩ W := γ.pts_window W ▸ x.2
          ⟨⟨x.1, hx.1⟩, hx.2⟩
        invFun := fun x ↦ ⟨x.1.1, (γ.pts_window W).symm ▸ ⟨x.1.2, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun x : S ↦ F x.1.1)
  rw [h1, tsum_subtype (s := S) (f := fun x : γ.pts ↦ F x.1)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x.1 ∈ W <;> simp [S, Set.indicator, hx]

/-- Intermediate estimate from the proof of Theorem 2.3 (`main.tex:316–325`): combining the
Campbell identity (Equation (2)) with Rudin's bound (Lemma 2.1), for any `p : ℕ`, `R > 0`, and
`z ∈ closedBall 0 R`, the expected tail sum of `‖1 - E_p(z/x)‖` over `γ ∩ B_R^c` is bounded by
`‖z‖^(p+1) * ∫_{B_R^c} ‖x‖^{-(p+1)} dx`. -/
theorem lintegral_tail_one_sub_weierstrassFactor_le (p : ℕ) {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ∫⁻ γ, (∑' x : (γ.window (Metric.closedBall 0 R)ᶜ).pts,
        ENNReal.ofReal ‖1 - Complex.weierstrassFactorWeierstrassFactor p (z / x.1)‖)
      ∂(poissonConfigMeasure 1 volume) ≤
      ENNReal.ofReal (‖z‖ ^ (p + 1)) *
        ∫⁻ x in (Metric.closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂volume := by
  let Bc : Set ℂ := (Metric.closedBall (0 : ℂ) R)ᶜ
  have hBc : MeasurableSet Bc := measurableSet_closedBall.compl
  let F : ℂ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ‖1 - Complex.weierstrassFactorWeierstrassFactor p (z / x)‖
  have hF_meas : Measurable F := by
    refine ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp ?_)
    have hdiv : Measurable (fun x : ℂ ↦ z / x) := measurable_const.div measurable_id
    exact measurable_const.sub
      ((Complex.differentiable_weierstrassFactor_weierstrass_factor p).continuous.measurable.comp
        hdiv)
  have hcongr : ∀ γ : PointConfig ℂ,
      (∑' x : (γ.window Bc).pts, F x.1) = liftedFunENN (Bc.indicator F) γ :=
    fun γ ↦ tsum_window_eq_liftedFunENN γ Bc F
  calc
    ∫⁻ γ, (∑' x : (γ.window Bc).pts, F x.1) ∂(poissonConfigMeasure 1 volume)
      = ∫⁻ γ, liftedFunENN (Bc.indicator F) γ ∂(poissonConfigMeasure 1 volume) :=
          lintegral_congr hcongr
    _ = ∫⁻ x, Bc.indicator F x ∂volume :=
          lintegral_liftedFunENN_poissonConfigMeasure volume (hF_meas.indicator hBc)
    _ = ∫⁻ x in Bc, F x ∂volume := lintegral_indicator hBc F
    _ ≤ ∫⁻ x in Bc, ENNReal.ofReal (‖z‖ ^ (p + 1)) *
          ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂volume := by
          refine setLIntegral_mono' hBc fun x hx ↦ ?_
          have hxR : R < ‖x‖ := by simpa [Bc, Metric.mem_closedBall, dist_zero_right] using hx
          have hx0 : 0 < ‖x‖ := lt_trans hR hxR
          have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          have hzx : ‖z / x‖ < 1 := by
            rw [norm_div, div_lt_one hx0]
            exact lt_of_le_of_lt hzR hxR
          have hrud := lemma_rudin_bound p hzx
          rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg z) _)]
          refine ENNReal.ofReal_le_ofReal (hrud.trans_eq ?_)
          rw [norm_div, div_pow, div_eq_mul_inv, ← Real.rpow_natCast ‖x‖ (p + 1),
            ← Real.rpow_neg (norm_nonneg x)]
          push_cast
          rfl
    _ = ENNReal.ofReal (‖z‖ ^ (p + 1)) *
          ∫⁻ x in Bc, ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂volume :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (continuous_norm.measurable.pow_const _))

/-- Finiteness of the expected tail sum of `‖1 - E_p(z/x)‖` (`main.tex:323–325`). -/
theorem lintegral_tail_one_sub_weierstrassFactor_lt_top {p : ℕ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ∫⁻ γ, (∑' x : (γ.window (Metric.closedBall 0 R)ᶜ).pts,
        ENNReal.ofReal ‖1 - Complex.weierstrassFactorWeierstrassFactor p (z / x.1)‖)
      ∂(poissonConfigMeasure 1 volume) < ⊤ :=
  lt_of_le_of_lt (lintegral_tail_one_sub_weierstrassFactor_le p hR hz)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_inv_norm_pow_compl_closedBall_lt_top hp hR))

/-- Almost-sure convergence of the exponent series `∑_{x ∈ γ, x ≠ 0} ‖x‖^{-(p+1)}` under any
locally finite atomless intensity measure `σ` with finite tail integral
`∫_{B_{R₀}^c} ‖x‖^{-(p+1)} dσ < ∞`. -/
theorem ae_summable_inv_norm_pow_poissonConfigMeasure (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] (p : ℕ) {R₀ : ℝ}
    (htail : ∫⁻ x in (Metric.closedBall (0 : ℂ) R₀)ᶜ,
        ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂σ < ⊤) :
    ∀ᵐ γ ∂(poissonConfigMeasure 1 σ),
      Summable (fun x : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} ↦ ‖x.1‖ ^ (-(p + 1 : ℝ))) := by
  let Bc : Set ℂ := (Metric.closedBall (0 : ℂ) R₀)ᶜ
  have hBc : MeasurableSet Bc := measurableSet_closedBall.compl
  let f : ℂ → ℝ≥0∞ := Bc.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator hBc
  have hmeas_lifted : Measurable (liftedFunENN f) := by
    have hfun : liftedFunENN f = fun γ : PointConfig ℂ ↦ ∫⁻ x, f x ∂γ.toMeasure :=
      funext fun γ ↦ liftedFunENN_eq_lintegral γ hf_meas
    rw [hfun]
    exact (Measure.measurable_lintegral hf_meas).comp PointConfig.measurable_toMeasure
  have hlin_lt : ∫⁻ γ, liftedFunENN f γ ∂(poissonConfigMeasure 1 σ) < ⊤ := by
    rw [lintegral_liftedFunENN_poissonConfigMeasure σ hf_meas, lintegral_indicator hBc]
    exact htail
  filter_upwards [ae_lt_top hmeas_lifted hlin_lt.ne] with γ hγ
  rw [liftedFunENN_def] at hγ
  let S : Type := {x : ℂ // x ∈ γ.pts ∧ x ≠ 0}
  let s : Set S := {x : S | ‖x.1‖ ≤ R₀}
  have hs_fin : s.Finite := by
    have hinj : Set.InjOn (fun x : S ↦ x.1) s := fun a _ b _ h ↦ Subtype.ext h
    refine Set.Finite.of_finite_image ?_ hinj
    refine (finite_inter_closedBall γ R₀).subset ?_
    rintro w ⟨x, hx, rfl⟩
    have hx' : ‖x.1‖ ≤ R₀ := hx
    exact ⟨x.2.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hx'⟩
  have hsum_in : Summable (fun x : s ↦ ‖x.1.1‖ ^ (-(p + 1 : ℝ))) := by
    have : Finite s := hs_fin.to_subtype
    exact Summable.of_finite
  have hsum_out : Summable (fun x : (sᶜ : Set S) ↦ ‖x.1.1‖ ^ (-(p + 1 : ℝ))) := by
    have htsum_lt : (∑' x : (sᶜ : Set S), ENNReal.ofReal (‖x.1.1‖ ^ (-(p + 1 : ℝ)))) < ⊤ := by
      let ι : (sᶜ : Set S) → γ.pts := fun x ↦ ⟨x.1.1, x.1.2.1⟩
      have hι_inj : Function.Injective ι := fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : γ.pts → ℂ) h))
      calc
        ∑' x : (sᶜ : Set S), ENNReal.ofReal (‖x.1.1‖ ^ (-(p + 1 : ℝ)))
          = ∑' x : (sᶜ : Set S), f (ι x).1 := by
              refine tsum_congr fun x ↦ ?_
              have hx : (ι x).1 ∈ Bc := by
                have hnot : ¬ (‖x.1.1‖ ≤ R₀) := x.2
                simpa [Bc, ι, Metric.mem_closedBall, dist_zero_right] using lt_of_not_ge hnot
              exact (Set.indicator_of_mem hx
                (fun y : ℂ ↦ ENNReal.ofReal (‖y‖ ^ (-(p + 1 : ℝ))))).symm
        _ ≤ ∑' y : γ.pts, f y.1 := tsum_comp_le_tsum_of_injective hι_inj (fun y ↦ f y.1)
        _ < ⊤ := hγ
    have hnn : Summable (fun x : (sᶜ : Set S) ↦ (‖x.1.1‖ ^ (-(p + 1 : ℝ))).toNNReal) := by
      have hne : (∑' x : (sᶜ : Set S), ((‖x.1.1‖ ^ (-(p + 1 : ℝ))).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
        simpa [ENNReal.ofReal] using htsum_lt.ne
      exact ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    refine (NNReal.summable_coe.mpr hnn).congr fun x ↦ ?_
    exact Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : Summable (s.indicator (fun x : S ↦ ‖x.1‖ ^ (-(p + 1 : ℝ)))) :=
    (summable_subtype_iff_indicator (s := s)).mp hsum_in
  have h2 : Summable (sᶜ.indicator (fun x : S ↦ ‖x.1‖ ^ (-(p + 1 : ℝ)))) :=
    (summable_subtype_iff_indicator (s := sᶜ)).mp hsum_out
  rw [← Set.indicator_self_add_compl s (fun x : S ↦ ‖x.1‖ ^ (-(p + 1 : ℝ)))]
  exact h1.add h2

/-- **Theorem 2.3** (`main.tex:300–303`): for every `p ≥ 2`, for `π_m`-almost every configuration
`γ ∈ Γ(ℂ)`, the random Weierstrass product `Π_p(z, γ)` defines an entire function of `z ∈ ℂ`,
converges at every `z ∈ ℂ`, and converges locally uniformly on every open disc `B(0, R)`. -/
theorem theorem_poisson_zeros_entire {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ γ ∂(poissonConfigMeasure 1 (volume : Measure ℂ)),
      Differentiable ℂ (poissonWeierstrassProduct p γ) ∧
        (∀ z : ℂ, Multipliable (fun x : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} ↦
          Complex.weierstrassFactorWeierstrassFactor p (z / x.1))) ∧
        (∀ R : ℝ, HasProdLocallyUniformlyOn
          (fun (ρ : Function.support (simpleDivisor γ)) (z : ℂ) ↦
            Complex.weierstrassFactorWeierstrassFactor p (z / (ρ : ℂ)) ^ simpleDivisor γ ρ)
          (poissonWeierstrassProduct p γ) (Metric.ball 0 R)) := by
  have htail := lintegral_inv_norm_pow_compl_closedBall_lt_top hp zero_lt_one
  filter_upwards [ae_summable_inv_norm_pow_poissonConfigMeasure volume p htail]
    with γ hsum
  have hD := isCanonicalDivisor_simpleDivisor γ
  have hsumD := (summable_divisor_mul_iff p γ).mpr hsum
  refine ⟨Complex.differentiable_divisorCanonicalProduct hD hsumD, fun z ↦ ?_, fun R ↦ ?_⟩
  · have hm := Complex.multipliable_divisorCanonicalProduct hD hsumD z
    let e : Function.support (simpleDivisor γ) ≃ {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} :=
      Equiv.subtypeEquivRight fun _ ↦ mem_support_simpleDivisor_iff γ
    refine e.multipliable_iff.mp (hm.congr fun ρ ↦ ?_)
    rw [simpleDivisor_of_mem_support γ ρ.2, pow_one]
    rfl
  · exact Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct hD hsumD R

/-! ### 6. Remarks 2.4, 2.5, and 2.6 (`main.tex:340–363`) -/

/-- **Remark 2.4** (`main.tex:340–350`): for `p ≥ 2` and `π_m`-almost every `γ ∈ Γ(ℂ)`, on every
closed disc `closedBall 0 R` (`R > 0`), the logarithmic tail series
`∑_{x ∈ γ, ‖x‖ > 2R} log E_p(z / x)` converges absolutely and uniformly, and its exponential
equals the tail Weierstrass product `∏_{x ∈ γ, ‖x‖ > 2R} E_p(z / x)`. -/
theorem remark_log_series_tail_converges {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ γ ∂(poissonConfigMeasure 1 (volume : Measure ℂ)),
      ∀ R : ℝ, 0 < R →
        (∀ z ∈ Metric.closedBall (0 : ℂ) R,
          Summable (fun x : {x : ℂ // x ∈ γ.pts ∧ 2 * R < ‖x‖} ↦
            ‖Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1))‖)) ∧
        HasSumUniformlyOn
          (fun (x : {x : ℂ // x ∈ γ.pts ∧ 2 * R < ‖x‖}) (z : ℂ) ↦
            Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))
          (fun z ↦ ∑' x : {x : ℂ // x ∈ γ.pts ∧ 2 * R < ‖x‖},
            Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))
          (Metric.closedBall 0 R) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) R,
          Complex.exp (∑' x : {x : ℂ // x ∈ γ.pts ∧ 2 * R < ‖x‖},
              Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1))) =
            ∏' x : {x : ℂ // x ∈ γ.pts ∧ 2 * R < ‖x‖},
              Complex.weierstrassFactorWeierstrassFactor p (z / x.1)) := by
  have htail := lintegral_inv_norm_pow_compl_closedBall_lt_top hp zero_lt_one
  filter_upwards [ae_summable_inv_norm_pow_poissonConfigMeasure volume p htail]
    with γ hsum R hR
  let T : Type := {x : ℂ // x ∈ γ.pts ∧ 2 * R < ‖x‖}
  let ι : T → {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} :=
    fun x ↦ ⟨x.1, x.2.1, norm_pos_iff.mp (by linarith [x.2.2])⟩
  have hι_inj : Function.Injective ι := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : {x : ℂ // x ∈ γ.pts ∧ x ≠ 0} → ℂ) h)
  have hu : Summable (fun x : T ↦ 2 * R ^ (p + 1) * ‖x.1‖ ^ (-(p + 1 : ℝ))) :=
    (hsum.comp_injective hι_inj).mul_left (2 * R ^ (p + 1))
  have hbound : ∀ (x : T) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) R →
      ‖Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1))‖ ≤
        2 * R ^ (p + 1) * ‖x.1‖ ^ (-(p + 1 : ℝ)) := by
    intro x z hz
    have hx_pos : 0 < ‖x.1‖ := by linarith [x.2.2]
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzx_half : ‖z / x.1‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hx_pos]
      linarith [x.2.2]
    have hlog := norm_clog_weierstrassFactor_le p hzx_half
    refine hlog.trans ?_
    rw [norm_div, div_pow, div_eq_mul_inv, ← Real.rpow_natCast ‖x.1‖ (p + 1),
      ← Real.rpow_neg (norm_nonneg x.1)]
    have hpow : ‖z‖ ^ (p + 1) ≤ R ^ (p + 1) := pow_le_pow_left₀ (norm_nonneg z) hzR _
    have hrpow_nonneg : 0 ≤ ‖x.1‖ ^ (-(p + 1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hcast : (-((p + 1 : ℕ) : ℝ)) = -(p + 1 : ℝ) := by push_cast; rfl
    rw [hcast, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow hrpow_nonneg) (by norm_num)
  have hunif : HasSumUniformlyOn
      (fun (x : T) (z : ℂ) ↦
        Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))
      (fun z ↦ ∑' x : T, Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))
      (Metric.closedBall 0 R) :=
    HasSumUniformlyOn.of_norm_le_summable hu hbound
  refine ⟨fun z hz ↦ hu.of_nonneg_of_le (fun x ↦ norm_nonneg _) (fun x ↦ hbound x z hz),
    hunif, fun z hz ↦ ?_⟩
  have hsum_z : HasSum
      (fun x : T ↦ Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))
      (∑' x : T, Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1))) :=
    hunif.hasSum hz
  have hprod : HasProd (fun x : T ↦ Complex.weierstrassFactorWeierstrassFactor p (z / x.1))
      (Complex.exp
        (∑' x : T, Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))) := by
    rw [HasProd]
    have hexp_tend : Tendsto (fun s : Finset T ↦
        Complex.exp
          (∑ x ∈ s, Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1)))) atTop
        (𝓝 (Complex.exp
          (∑' x : T, Complex.log (Complex.weierstrassFactorWeierstrassFactor p (z / x.1))))) :=
      (Complex.continuous_exp.tendsto _).comp hsum_z
    refine hexp_tend.congr fun s ↦ ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hx_pos : 0 < ‖x.1‖ := by linarith [x.2.2]
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzx_lt : ‖z / x.1‖ < 1 := by
      rw [norm_div, div_lt_one hx_pos]
      linarith [x.2.2]
    have hne : Complex.weierstrassFactorWeierstrassFactor p (z / x.1) ≠ 0 := by
      rw [ne_eq, Complex.weierstrassFactor_eq_zero_iff_weierstrass_factor]
      intro h1
      rw [h1, norm_one] at hzx_lt
      exact lt_irrefl _ hzx_lt
    exact Complex.exp_log hne
  exact hprod.tprod_eq.symm

/-- **Remark 2.5** (`main.tex:354–358`): generalization of Theorem 2.3 and Remark 2.6 to any
locally finite atomless intensity measure `σ` satisfying `∫_{B_{R₀}^c} ‖x‖^{-(p+1)} dσ < ∞`. -/
theorem remark_general_intensity_entire (σ : Measure ℂ) [IsLocallyFiniteMeasure σ]
    [NullSingletonClass σ] (p : ℕ) {R₀ : ℝ}
    (htail : ∫⁻ x in (Metric.closedBall (0 : ℂ) R₀)ᶜ,
        ENNReal.ofReal (‖x‖ ^ (-(p + 1 : ℝ))) ∂σ < ⊤) :
    ∀ᵐ γ ∂(poissonConfigMeasure 1 σ),
      Differentiable ℂ (poissonWeierstrassProduct p γ) ∧
        (∀ R : ℝ, HasProdLocallyUniformlyOn
          (fun (ρ : Function.support (simpleDivisor γ)) (z : ℂ) ↦
            Complex.weierstrassFactorWeierstrassFactor p (z / (ρ : ℂ)) ^ simpleDivisor γ ρ)
          (poissonWeierstrassProduct p γ) (Metric.ball 0 R)) ∧
        {z : ℂ | poissonWeierstrassProduct p γ z = 0} = γ.pts ∧
        (∀ z ∈ γ.pts, analyticOrderNatAt (poissonWeierstrassProduct p γ) z = 1) := by
  have hzero_ae : ∀ᵐ γ ∂(poissonConfigMeasure 1 σ), (0 : ℂ) ∉ γ.pts := by
    rw [ae_iff]
    simpa [not_not] using poissonConfigMeasure_mem_pts (S := ℂ) 1 σ 0
  filter_upwards [ae_summable_inv_norm_pow_poissonConfigMeasure σ p htail, hzero_ae]
    with γ hsum hzero
  have hD := isCanonicalDivisor_simpleDivisor γ
  have hsumD := (summable_divisor_mul_iff p γ).mpr hsum
  refine ⟨Complex.differentiable_divisorCanonicalProduct hD hsumD,
    fun R ↦ Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct hD hsumD R, ?_, ?_⟩
  · ext z
    rw [Set.mem_ofPred_eq, poissonWeierstrassProduct_def,
      Complex.divisorCanonicalProduct_eq_zero_iff hD hsumD, ← Function.mem_support,
      mem_support_simpleDivisor_iff]
    exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun h0 ↦ hzero (h0 ▸ hz)⟩⟩
  · intro z hz
    rw [poissonWeierstrassProduct_eq_divisorCanonicalProduct,
      Complex.analyticOrderNatAt_divisorCanonicalProduct hD hsumD z]
    exact simpleDivisor_of_mem_support γ
      ((mem_support_simpleDivisor_iff γ).mpr ⟨hz, fun h0 ↦ hzero (h0 ▸ hz)⟩)

/-- **Remark 2.6** (`main.tex:361–363`): for every `p ≥ 2` and `π_m`-almost every `γ ∈ Γ(ℂ)`,
the zero set of `Π_p(z, γ)` equals `γ.pts` and every zero is simple (analytic order `1`). -/
theorem remark_simple_zeros_ae {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ γ ∂(poissonConfigMeasure 1 (volume : Measure ℂ)),
      {z : ℂ | poissonWeierstrassProduct p γ z = 0} = γ.pts ∧
        ∀ z ∈ γ.pts, analyticOrderNatAt (poissonWeierstrassProduct p γ) z = 1 := by
  have htail := lintegral_inv_norm_pow_compl_closedBall_lt_top hp zero_lt_one
  filter_upwards [remark_general_intensity_entire volume p htail] with γ hγ
  exact ⟨hγ.2.2.1, hγ.2.2.2⟩

end Papers.arxiv_2208_00515
