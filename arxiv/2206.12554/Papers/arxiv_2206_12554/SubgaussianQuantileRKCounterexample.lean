module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12554.SubgaussianQuantileRK

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Counterexample to Quadratic Corruption Tolerance in Subgaussian QuantileRK

Formalizes the counterexample showing that the printed `β ≤ min(c₁ * q ^ 2, 1 - q)` and `m ≥ C * n`
hypotheses of Theorem 1.6 (`\label{thm:qrkconv}`, `arxiv_new.tex:483`) do not suffice for
`QuantileRK` convergence over general `IsSubgaussianType` random matrices (`n = 3, K = 3, D = 4`),
under standard Lean axioms (`arXiv:2206.12554`).

## Main declarations

* `Papers.«arxiv-2206.12554».weightedSphereDensity`: symmetric density on `[-1, 1]` concentrating
  mass `p₀ = q - β / 20` near `0`, `p₁` on `±[9/25, 9/20]`, and `p₂` on `±[19/25, 24/25]`.
* `Papers.«arxiv-2206.12554».weightedSphereMeasure3`: weighted spherical row law on `S² ⊂ ℝ³`.
* `Papers.«arxiv-2206.12554».weightedSphereProductMeasure3`: i.i.d. product law on
  `uniformSphereSampleSpace3 m`.
* `Papers.«arxiv-2206.12554».not_qrkconv_of_quad_beta_subgaussianType`: for every `c₁, C, η > 0`,
  produces `q, β, m`, an `IsSubgaussianType (·) (uniformSphereRandomMatrix3 m) 3 4` law, and
  fixed `(b, x_star, x₀)` (`x₀ ≠ x_star`) where `corruptionRate ≤ β` and both
  `quantileRKBlockIterPMF` and `quantileRKRejectIterPMF` fail every `(1 - C_q / 3)` step-1
  contraction bound with probability `≥ 1 - η`.

## Source correspondence

`arxiv_new.tex` (`arXiv:2206.12554`): refutes the printed
`β ≤ min(c_1 q^2, 1 - q)` threshold in `\label{thm:qrkconv}` (`arxiv_new.tex:483`).
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal
  ProbabilityTheory

/-! ### 1. Weighted-Sphere Row Density and Product Measure -/

section WeightedSphere

private noncomputable def wsP0 (q β : ℝ) : ℝ := q - β / 20
private noncomputable def wsDelta : ℝ := (1393 / 1875 : ℝ) - (1647 / 10000 : ℝ)
private noncomputable def wsP2 (q β : ℝ) : ℝ :=
  let p₀ := wsP0 q β
  (1 / 3 - p₀ * (p₀ ^ 2 / 12) - (1647 / 10000 : ℝ) * (1 - p₀)) / wsDelta
private noncomputable def wsP1 (q β : ℝ) : ℝ := (1 - wsP0 q β) - wsP2 q β
private noncomputable def wsD1 (q β : ℝ) : ℝ := (100 / 9 : ℝ) * wsP1 q β
private noncomputable def wsD2 (q β : ℝ) : ℝ := 5 * wsP2 q β

private lemma ws_params_bounds {q β : ℝ} (hq1 : q ≤ 1 / 100) (hβ0 : 0 < β) (hβq : β ≤ q / 8) :
    0 < wsP0 q β ∧ wsP0 q β ≤ 1 / 100 ∧ 0 < wsP1 q β ∧ wsP1 q β < 1 ∧
      69 / 100 ≤ wsP1 q β ∧ 0 < wsP2 q β ∧ wsP2 q β < 1 ∧
      wsP0 q β + wsP1 q β + wsP2 q β = 1 ∧ 0 ≤ wsD1 q β ∧ wsD1 q β ≤ 8 ∧
      0 ≤ wsD2 q β ∧ wsD2 q β ≤ 2 := by
  have hp0_pos : 0 < wsP0 q β := by dsimp [wsP0]; linarith
  have hp0_le : wsP0 q β ≤ 1 / 100 := by dsimp [wsP0]; linarith
  have hΔ_pos : (0 : ℝ) < wsDelta := by dsimp [wsDelta]; norm_num
  have hp0_cube : wsP0 q β * (wsP0 q β ^ 2 / 12) ≤ (1 / 100 : ℝ) ^ 3 / 12 := by
    have h1 : wsP0 q β ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
    have h2 : wsP0 q β ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := by nlinarith
    linarith
  have hnum_lo : (1685 / 10000 : ℝ) ≤
      1 / 3 - wsP0 q β * (wsP0 q β ^ 2 / 12) - (1647 / 10000 : ℝ) * (1 - wsP0 q β) := by
    nlinarith
  have hnum_hi : 1 / 3 - wsP0 q β * (wsP0 q β ^ 2 / 12) - (1647 / 10000 : ℝ) * (1 - wsP0 q β) ≤
      (1704 / 10000 : ℝ) := by
    have hp03_nn : 0 ≤ wsP0 q β * (wsP0 q β ^ 2 / 12) := by positivity
    nlinarith
  have hp2_lo : (29 / 100 : ℝ) ≤ wsP2 q β := by
    dsimp [wsP2]; rw [le_div_iff₀ hΔ_pos]
    calc (29 / 100 : ℝ) * wsDelta ≤ (1685 / 10000 : ℝ) := by dsimp [wsDelta]; norm_num
      _ ≤ _ := hnum_lo
  have hp2_hi : wsP2 q β ≤ (3 / 10 : ℝ) := by
    dsimp [wsP2]; rw [div_le_iff₀ hΔ_pos]
    calc _ ≤ (1704 / 10000 : ℝ) := hnum_hi
      _ ≤ (3 / 10 : ℝ) * wsDelta := by dsimp [wsDelta]; norm_num
  have hp1_lo : (69 / 100 : ℝ) ≤ wsP1 q β := by dsimp [wsP1]; linarith
  have hp1_le : wsP1 q β ≤ (71 / 100 : ℝ) := by dsimp [wsP1]; linarith
  have hsum : wsP0 q β + wsP1 q β + wsP2 q β = 1 := by dsimp [wsP1]; ring
  refine ⟨hp0_pos, hp0_le, by linarith, by linarith, hp1_lo, by linarith, by linarith,
    hsum, ?_, ?_, ?_, ?_⟩
  · dsimp [wsD1]; linarith
  · dsimp [wsD1]; linarith
  · dsimp [wsD2]; linarith
  · dsimp [wsD2]; linarith

/-- Symmetric piecewise-constant density on `[-1, 1]` used to weight the first coordinate of a
3D uniform spherical row (`0 ≤ weightedSphereDensity q β t ≤ 8`). -/
noncomputable def weightedSphereDensity (q β t : ℝ) : ℝ :=
  let p₀ := q - β / 20
  let Δ := (1393 / 1875 : ℝ) - (1647 / 10000 : ℝ)
  let p₂ := (1 / 3 - p₀ * (p₀ ^ 2 / 12) - (1647 / 10000 : ℝ) * (1 - p₀)) / Δ
  let p₁ := (1 - p₀) - p₂
  let d₁ := (100 / 9 : ℝ) * p₁
  let d₂ := 5 * p₂
  2 * (Icc (-p₀ / 2) (p₀ / 2)).indicator 1 t +
    d₁ * (Icc (-9 / 20 : ℝ) (-9 / 25)).indicator 1 t +
    d₁ * (Icc (9 / 25 : ℝ) (9 / 20)).indicator 1 t +
    d₂ * (Icc (-24 / 25 : ℝ) (-19 / 25)).indicator 1 t +
    d₂ * (Icc (19 / 25 : ℝ) (24 / 25)).indicator 1 t

theorem weightedSphereDensity_def (q β t : ℝ) :
    weightedSphereDensity q β t =
      let p₀ := q - β / 20
      let Δ := (1393 / 1875 : ℝ) - (1647 / 10000 : ℝ)
      let p₂ := (1 / 3 - p₀ * (p₀ ^ 2 / 12) - (1647 / 10000 : ℝ) * (1 - p₀)) / Δ
      let p₁ := (1 - p₀) - p₂
      let d₁ := (100 / 9 : ℝ) * p₁
      let d₂ := 5 * p₂
      2 * (Icc (-p₀ / 2) (p₀ / 2)).indicator 1 t +
        d₁ * (Icc (-9 / 20 : ℝ) (-9 / 25)).indicator 1 t +
        d₁ * (Icc (9 / 25 : ℝ) (9 / 20)).indicator 1 t +
        d₂ * (Icc (-24 / 25 : ℝ) (-19 / 25)).indicator 1 t +
        d₂ * (Icc (19 / 25 : ℝ) (24 / 25)).indicator 1 t := by rfl

private lemma weightedSphereDensity_eq_ws (q β t : ℝ) :
    weightedSphereDensity q β t =
      2 * (Icc (-wsP0 q β / 2) (wsP0 q β / 2)).indicator 1 t +
        wsD1 q β * (Icc (-9 / 20 : ℝ) (-9 / 25)).indicator 1 t +
        wsD1 q β * (Icc (9 / 25 : ℝ) (9 / 20)).indicator 1 t +
        wsD2 q β * (Icc (-24 / 25 : ℝ) (-19 / 25)).indicator 1 t +
        wsD2 q β * (Icc (19 / 25 : ℝ) (24 / 25)).indicator 1 t := by rfl

private lemma weightedSphereDensity_even (q β t : ℝ) :
    weightedSphereDensity q β (-t) = weightedSphereDensity q β t := by
  have hsym (a b : ℝ) :
      (Icc a b).indicator (1 : ℝ → ℝ) (-t) = (Icc (-b) (-a)).indicator 1 t := by
    by_cases ht : -t ∈ Icc a b
    · have ht' : t ∈ Icc (-b) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [ht, ht']
    · have ht' : t ∉ Icc (-b) (-a) := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [ht, ht']
  rw [weightedSphereDensity_eq_ws, weightedSphereDensity_eq_ws, hsym, hsym, hsym, hsym, hsym,
    show -(-wsP0 q β / 2) = wsP0 q β / 2 by ring,
    show -(wsP0 q β / 2) = -wsP0 q β / 2 by ring]
  norm_num; ring

private lemma measurable_weightedSphereDensity (q β : ℝ) :
    Measurable (weightedSphereDensity q β) := by
  have hI (a b : ℝ) : Measurable ((Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Icc
  have hfun : weightedSphereDensity q β = fun t ↦
      2 * (Icc (-wsP0 q β / 2) (wsP0 q β / 2)).indicator 1 t +
        wsD1 q β * (Icc (-9 / 20 : ℝ) (-9 / 25)).indicator 1 t +
        wsD1 q β * (Icc (9 / 25 : ℝ) (9 / 20)).indicator 1 t +
        wsD2 q β * (Icc (-24 / 25 : ℝ) (-19 / 25)).indicator 1 t +
        wsD2 q β * (Icc (19 / 25 : ℝ) (24 / 25)).indicator 1 t :=
    funext (weightedSphereDensity_eq_ws q β)
  rw [hfun]
  exact (((((hI _ _).const_mul _).add ((hI _ _).const_mul _)).add
    ((hI _ _).const_mul _)).add ((hI _ _).const_mul _)).add ((hI _ _).const_mul _)

private lemma weightedSphereDensity_bounds {q β : ℝ} (hq1 : q ≤ 1 / 100) (hβ0 : 0 < β)
    (hβq : β ≤ q / 8) (t : ℝ) :
    0 ≤ weightedSphereDensity q β t ∧ weightedSphereDensity q β t ≤ 8 := by
  obtain ⟨_, hp0_le, _, _, _, _, _, _, hd1_nn, hd1_le, hd2_nn, hd2_le⟩ :=
    ws_params_bounds hq1 hβ0 hβq
  rw [weightedSphereDensity_eq_ws]
  set p₀ := wsP0 q β
  have hterm {c a b : ℝ} (hc : 0 ≤ c) : 0 ≤ c * (Icc a b).indicator 1 t :=
    mul_nonneg hc ((Set.indicator_nonneg fun _ _ ↦ zero_le_one) t)
  refine ⟨add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (hterm (by norm_num)) (hterm hd1_nn)) (hterm hd1_nn)) (hterm hd2_nn)) (hterm hd2_nn), ?_⟩
  have hm1 {a b : ℝ} (h : t ∈ Icc a b) : (Icc a b).indicator (1 : ℝ → ℝ) t = 1 :=
    Set.indicator_of_mem h (1 : ℝ → ℝ)
  have hm0 {a b : ℝ} (h : t ∉ Icc a b) : (Icc a b).indicator (1 : ℝ → ℝ) t = 0 :=
    Set.indicator_of_notMem h (1 : ℝ → ℝ)
  by_cases h1 : t ∈ Icc (-p₀ / 2) (p₀ / 2)
  · have h2 : t ∉ Icc (-9 / 20 : ℝ) (-9 / 25) := fun h ↦ by linarith [h.2, h1.1]
    have h3 : t ∉ Icc (9 / 25 : ℝ) (9 / 20) := fun h ↦ by linarith [h.1, h1.2]
    have h4 : t ∉ Icc (-24 / 25 : ℝ) (-19 / 25) := fun h ↦ by linarith [h.2, h1.1]
    have h5 : t ∉ Icc (19 / 25 : ℝ) (24 / 25) := fun h ↦ by linarith [h.1, h1.2]
    rw [hm1 h1, hm0 h2, hm0 h3, hm0 h4, hm0 h5]; norm_num
  · by_cases h2 : t ∈ Icc (-9 / 20 : ℝ) (-9 / 25)
    · have h3 : t ∉ Icc (9 / 25 : ℝ) (9 / 20) := fun h ↦ by linarith [h.1, h2.2]
      have h4 : t ∉ Icc (-24 / 25 : ℝ) (-19 / 25) := fun h ↦ by linarith [h.2, h2.1]
      have h5 : t ∉ Icc (19 / 25 : ℝ) (24 / 25) := fun h ↦ by linarith [h.1, h2.2]
      rw [hm0 h1, hm1 h2, hm0 h3, hm0 h4, hm0 h5]; linarith
    · by_cases h3 : t ∈ Icc (9 / 25 : ℝ) (9 / 20)
      · have h4 : t ∉ Icc (-24 / 25 : ℝ) (-19 / 25) := fun h ↦ by linarith [h.2, h3.1]
        have h5 : t ∉ Icc (19 / 25 : ℝ) (24 / 25) := fun h ↦ by linarith [h.1, h3.2]
        rw [hm0 h1, hm0 h2, hm1 h3, hm0 h4, hm0 h5]; linarith
      · by_cases h4 : t ∈ Icc (-24 / 25 : ℝ) (-19 / 25)
        · have h5 : t ∉ Icc (19 / 25 : ℝ) (24 / 25) := fun h ↦ by linarith [h.1, h4.2]
          rw [hm0 h1, hm0 h2, hm0 h3, hm1 h4, hm0 h5]; linarith
        · by_cases h5 : t ∈ Icc (19 / 25 : ℝ) (24 / 25)
          · rw [hm0 h1, hm0 h2, hm0 h3, hm0 h4, hm1 h5]; linarith
          · rw [hm0 h1, hm0 h2, hm0 h3, hm0 h4, hm0 h5]; norm_num

/-- Weighted spherical row probability measure on `S² ⊂ ℝ³` concentrating mass near `u₀ = 0` and
around `u₀ = ±0.405` and `u₀ = ±0.86`. -/
noncomputable def weightedSphereMeasure3 (q β : ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ProbabilityTheory.unitSphereUniformMeasure3.withDensity
    fun u ↦ ENNReal.ofReal (weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0))

theorem weightedSphereMeasure3_def (q β : ℝ) :
    weightedSphereMeasure3 q β =
      ProbabilityTheory.unitSphereUniformMeasure3.withDensity
        fun u ↦ ENNReal.ofReal (weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0)) :=
  by rfl

/-- Product probability measure on `uniformSphereSampleSpace3 m` with independent
`weightedSphereMeasure3 q β` rows. -/
noncomputable def weightedSphereProductMeasure3 (m : ℕ) (q β : ℝ) :
    Measure (uniformSphereSampleSpace3 m) :=
  Measure.pi fun _ ↦ weightedSphereMeasure3 q β

theorem weightedSphereProductMeasure3_def (m : ℕ) (q β : ℝ) :
    weightedSphereProductMeasure3 m q β = Measure.pi fun _ ↦ weightedSphereMeasure3 q β := by rfl

private lemma integral_unitSphereUniformMeasure3_comp {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u, g ((u : EuclideanSpace ℝ (Fin 3)) 0) ∂ProbabilityTheory.unitSphereUniformMeasure3 =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, g t := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun u ↦ ⟪e₀, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  have hφ_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      φ u = (u : EuclideanSpace ℝ (Fin 3)) 0 := by
    simp [φ, e₀, EuclideanSpace.inner_single_left]
  have hφ_meas : Measurable φ :=
    (continuous_const.inner continuous_id).measurable.comp measurable_subtype_coe
  have hmap : ProbabilityTheory.unitSphereUniformMeasure3.map φ =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
    rw [ProbabilityTheory.unitSphereUniformMeasure3_def]
    exact ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) he₀
  have hcomp := integral_map (μ := ProbabilityTheory.unitSphereUniformMeasure3)
    hφ_meas.aemeasurable hg.aestronglyMeasurable
  simp_rw [hφ_eq] at hcomp
  rw [← hcomp, hmap, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num

private lemma integral_Ioc_neg_one_one_indicator_Icc {a b : ℝ} (ha : -1 < a) (hab : a ≤ b)
    (hb : b ≤ 1) (f : ℝ → ℝ) :
    ∫ t in Set.Ioc (-1 : ℝ) 1, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t * f t =
      ∫ t in a..b, f t := by
  have hinter : Set.Ioc (-1 : ℝ) 1 ∩ Icc a b = Icc a b := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ha.trans_le h.1, h.2.trans hb⟩, h⟩⟩
  have hpt : (fun t ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t * f t) =
      (Icc a b).indicator f := by
    ext t; by_cases ht : t ∈ Icc a b <;> simp [ht]
  rw [hpt, MeasureTheory.setIntegral_indicator measurableSet_Icc, hinter,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma integrableOn_indicator_Icc_Ioc {a b : ℝ} (f : ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn (fun t ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t * f t)
      (Set.Ioc (-1 : ℝ) 1) volume := by
  have hpt : (fun t ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t * f t) =
      (Icc a b).indicator f := by
    ext t; by_cases ht : t ∈ Icc a b <;> simp [ht]
  rw [hpt]
  exact ((hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Icc)

private lemma integral_weightedSphereDensity_and_sq {q β : ℝ} (hq1 : q ≤ 1 / 100) (hβ0 : 0 < β)
    (hβq : β ≤ q / 8) :
    ∫ u, weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0)
        ∂ProbabilityTheory.unitSphereUniformMeasure3 = 1 ∧
      ∫ u, ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 *
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0)
        ∂ProbabilityTheory.unitSphereUniformMeasure3 = 1 / 3 := by
  obtain ⟨hp0_pos, hp0_le, _, _, _, _, _, hsum, _, _, _, _⟩ := ws_params_bounds hq1 hβ0 hβq
  have hcomp1 := integral_unitSphereUniformMeasure3_comp (measurable_weightedSphereDensity q β)
  have hcomp2 := integral_unitSphereUniformMeasure3_comp
    (g := fun t ↦ weightedSphereDensity q β t * t ^ 2)
    ((measurable_weightedSphereDensity q β).mul (continuous_pow 2).measurable)
  have hsplit_int (f : ℝ → ℝ) (hf : Continuous f) :
      ∫ t in (-1 : ℝ)..1, weightedSphereDensity q β t * f t =
        2 * (∫ t in (-wsP0 q β / 2)..(wsP0 q β / 2), f t) +
          wsD1 q β * (∫ t in (-9 / 20 : ℝ)..(-9 / 25), f t) +
          wsD1 q β * (∫ t in (9 / 25 : ℝ)..(9 / 20), f t) +
          wsD2 q β * (∫ t in (-24 / 25 : ℝ)..(-19 / 25), f t) +
          wsD2 q β * (∫ t in (19 / 25 : ℝ)..(24 / 25), f t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpt : (fun t ↦ weightedSphereDensity q β t * f t) = fun t ↦
        2 * ((Icc (-wsP0 q β / 2) (wsP0 q β / 2)).indicator (fun _ ↦ (1 : ℝ)) t * f t) +
        wsD1 q β * ((Icc (-9 / 20 : ℝ) (-9 / 25)).indicator (fun _ ↦ (1 : ℝ)) t * f t) +
        wsD1 q β * ((Icc (9 / 25 : ℝ) (9 / 20)).indicator (fun _ ↦ (1 : ℝ)) t * f t) +
        wsD2 q β * ((Icc (-24 / 25 : ℝ) (-19 / 25)).indicator (fun _ ↦ (1 : ℝ)) t * f t) +
        wsD2 q β * ((Icc (19 / 25 : ℝ) (24 / 25)).indicator (fun _ ↦ (1 : ℝ)) t * f t) := by
      ext t; rw [weightedSphereDensity_eq_ws]; simp only [add_mul, mul_assoc]; rfl
    rw [hpt]
    have ht (c a b : ℝ) :
        IntegrableOn (fun t ↦ c * ((Icc a b).indicator (fun _ ↦ (1 : ℝ)) t * f t))
          (Set.Ioc (-1 : ℝ) 1) volume :=
      (integrableOn_indicator_Icc_Ioc f hf).const_mul c
    rw [integral_add (((((ht _ _ _).fun_add (ht _ _ _)).fun_add (ht _ _ _)).fun_add
          (ht _ _ _))) (ht _ _ _),
      integral_add (((ht _ _ _).fun_add (ht _ _ _)).fun_add (ht _ _ _)) (ht _ _ _),
      integral_add ((ht _ _ _).fun_add (ht _ _ _)) (ht _ _ _),
      integral_add (ht _ _ _) (ht _ _ _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      integral_Ioc_neg_one_one_indicator_Icc (by linarith) (by linarith) (by linarith),
      integral_Ioc_neg_one_one_indicator_Icc (by norm_num) (by norm_num) (by norm_num),
      integral_Ioc_neg_one_one_indicator_Icc (by norm_num) (by norm_num) (by norm_num),
      integral_Ioc_neg_one_one_indicator_Icc (by norm_num) (by norm_num) (by norm_num),
      integral_Ioc_neg_one_one_indicator_Icc (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h1 := hsplit_int (fun _ ↦ (1 : ℝ)) continuous_const
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [hcomp1, h1]; dsimp only [wsD1, wsD2]; linarith [hsum]
  · have h2 := hsplit_int (fun t : ℝ ↦ t ^ 2) (continuous_pow 2)
    simp only [integral_pow] at h2
    have hmul_eq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 *
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0)) =
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 := by ext u; ring
    rw [hmul_eq, hcomp2, h2]
    have hΔ_ne : wsDelta ≠ 0 := by dsimp [wsDelta]; norm_num
    dsimp only [wsD1, wsD2, wsP1, wsP2]
    field_simp [hΔ_ne]; dsimp only [wsDelta]; ring

private lemma isProbabilityMeasure_weightedSphereMeasure3 {q β : ℝ} (hq1 : q ≤ 1 / 100)
    (hβ0 : 0 < β) (hβq : β ≤ q / 8) : IsProbabilityMeasure (weightedSphereMeasure3 q β) := by
  have hmeas : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) :=
    (measurable_weightedSphereDensity q β).comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable
  have hint : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0))
      ProbabilityTheory.unitSphereUniformMeasure3 :=
    Integrable.of_bound hmeas.aestronglyMeasurable 8 <| ae_of_all _ fun u ↦ by
      have hb := weightedSphereDensity_bounds hq1 hβ0 hβq ((u : EuclideanSpace ℝ (Fin 3)) 0)
      rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hnn : (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) ≤ᵐ[
      ProbabilityTheory.unitSphereUniformMeasure3]
      fun u ↦ weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) :=
    ae_of_all _ fun u ↦ (weightedSphereDensity_bounds hq1 hβ0 hβq _).1
  refine ⟨?_⟩
  rw [weightedSphereMeasure3_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    (integral_weightedSphereDensity_and_sq hq1 hβ0 hβq).1, ENNReal.ofReal_one]

private lemma weightedSphereMeasure3_set_prob {q β : ℝ} (hq1 : q ≤ 1 / 100) (hβ0 : 0 < β)
    (hβq : β ≤ q / 8) {T : Set ℝ} (hT : MeasurableSet T) :
    (weightedSphereMeasure3 q β).real {u | (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ T} =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, T.indicator (weightedSphereDensity q β) t := by
  have hcoord : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)) 0 :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable
  let s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {u | (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ T}
  have hs_meas : MeasurableSet s := hT.preimage hcoord
  have hdens_meas : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) :=
    (measurable_weightedSphereDensity q β).comp hcoord
  have hnn : (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) ≤ᵐ[
      ProbabilityTheory.unitSphereUniformMeasure3.restrict s]
      fun u ↦ weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) :=
    ae_of_all _ fun u ↦ (weightedSphereDensity_bounds hq1 hβ0 hβq _).1
  rw [weightedSphereMeasure3_def,
    TauCeti.Probability.measureReal_withDensity_ofReal hnn hs_meas hdens_meas.aemeasurable,
    ← MeasureTheory.integral_indicator (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      ↦ weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0)) hs_meas]
  have hpt : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      s.indicator (fun u ↦ weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0)) u) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        T.indicator (weightedSphereDensity q β) ((u : EuclideanSpace ℝ (Fin 3)) 0) := by
    ext u; by_cases hu : (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ T <;> simp [s, hu]
  rw [hpt]
  exact integral_unitSphereUniformMeasure3_comp
    ((measurable_weightedSphereDensity q β).indicator hT)

private lemma weightedSphereMeasure3_Icc_prob {q β a b c : ℝ} (hq1 : q ≤ 1 / 100) (hβ0 : 0 < β)
    (hβq : β ≤ q / 8) (ha : -1 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : ∀ t ∈ Icc a b, weightedSphereDensity q β t = c) :
    (weightedSphereMeasure3 q β).real {u | (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc a b} =
      (1 / 2 : ℝ) * c * (b - a) := by
  rw [weightedSphereMeasure3_set_prob hq1 hβ0 hβq measurableSet_Icc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hpt : (Icc a b).indicator (weightedSphereDensity q β) =
      fun t ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t * c := by
    ext t; by_cases ht : t ∈ Icc a b
    · simp [ht, hc t ht]
    · simp [ht]
  rw [hpt, integral_Ioc_neg_one_one_indicator_Icc ha hab hb,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

end WeightedSphere

/-! ### 2. `IsSubgaussianType` Verification for `weightedSphereProductMeasure3` -/

section SubgaussianCheck

private noncomputable def coordFlip (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2
    fun j ↦ if j = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma coordFlip_apply (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    coordFlip k x j = if j = k then -x j else x j := by
  dsimp [coordFlip]; split_ifs <;> rfl

private noncomputable def coordSwap12 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

private lemma coordSwap12_apply (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    coordSwap12 x j = x (Equiv.swap (1 : Fin 3) 2 j) := by
  dsimp [coordSwap12]; simp [Equiv.piCongrLeft'_apply]

private lemma integral_unitSphereUniformMeasure3_lie
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Measurable g) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g (f (u : EuclideanSpace ℝ (Fin 3)))
        ∂ProbabilityTheory.unitSphereUniformMeasure3 =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g (u : EuclideanSpace ℝ (Fin 3))
        ∂ProbabilityTheory.unitSphereUniformMeasure3 := by
  let h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hh : Measurable h := f.continuous.measurable.subtype_map _
  have hmap : ProbabilityTheory.unitSphereUniformMeasure3.map h =
      ProbabilityTheory.unitSphereUniformMeasure3 := by
    rw [ProbabilityTheory.unitSphereUniformMeasure3_def]
    exact LinearIsometryEquiv.map_uniformSphereMeasure f
  have hcomp := integral_map (μ := ProbabilityTheory.unitSphereUniformMeasure3)
    hh.aemeasurable (hg.comp measurable_subtype_coe).aestronglyMeasurable
  rw [hmap] at hcomp
  exact hcomp.symm

private lemma isSubgaussianType_weightedSphereProductMeasure3 (m : ℕ) {q β : ℝ}
    [IsProbabilityMeasure (weightedSphereMeasure3 q β)]
    [IsProbabilityMeasure (weightedSphereProductMeasure3 m q β)]
    (hq1 : q ≤ 1 / 100) (hβ0 : 0 < β) (hβq : β ≤ q / 8) :
    IsSubgaussianType (weightedSphereProductMeasure3 m q β) (uniformSphereRandomMatrix3 m) 3 4 := by
  let ν := weightedSphereMeasure3 q β
  let μ := weightedSphereProductMeasure3 m q β
  have hmp (i : Fin m) : MeasurePreserving (Function.eval i) μ ν := by
    dsimp only [μ]; rw [weightedSphereProductMeasure3_def]
    exact MeasureTheory.measurePreserving_eval (fun _ ↦ ν) i
  have hmeas (i : Fin m) (j : Fin 3) :
      Measurable fun ω : uniformSphereSampleSpace3 m ↦ uniformSphereRandomMatrix3 m ω i j := by
    simp_rw [uniformSphereRandomMatrix3_apply]
    exact ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).measurable.comp
      (hmp i).measurable
  have hnorm (ω : uniformSphereSampleSpace3 m) (i : Fin m) :
      ‖(uniformSphereRandomMatrix3 m ω).rowLp i‖ = 1 := by
    rw [rowLp_uniformSphereRandomMatrix3]; exact norm_eq_of_mem_sphere (ω i)
  have hdens_meas : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) :=
    (measurable_weightedSphereDensity q β).comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable
  have hdens_nn : (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) ≤ᵐ[
      ProbabilityTheory.unitSphereUniformMeasure3]
      fun u ↦ weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) :=
    ae_of_all _ fun u ↦ (weightedSphereDensity_bounds hq1 hβ0 hβq _).1
  have hmean (i : Fin m) (j : Fin 3) : ∫ ω, uniformSphereRandomMatrix3 m ω i j ∂μ = 0 := by
    have hc : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 3)) j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    simp_rw [uniformSphereRandomMatrix3_apply]
    change ∫ ω, ((Function.eval i ω : EuclideanSpace ℝ (Fin 3)) j) ∂μ = 0
    rw [← integral_map (hmp i).measurable.aemeasurable hc.aestronglyMeasurable, (hmp i).map_eq]
    dsimp only [ν]; rw [weightedSphereMeasure3_def,
      TauCeti.Probability.integral_withDensity_ofReal hdens_meas.aemeasurable hdens_nn]
    simp_rw [smul_eq_mul]
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ weightedSphereDensity q β (x 0) * x j
    have hg_meas : Measurable g :=
      ((measurable_weightedSphereDensity q β).comp (PiLp.continuous_apply 2 _ 0).measurable).mul
        (PiLp.continuous_apply 2 _ j).measurable
    have hneg := integral_unitSphereUniformMeasure3_lie (LinearIsometryEquiv.neg ℝ) hg_meas
    have hpt (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        g ((LinearIsometryEquiv.neg ℝ) (u : EuclideanSpace ℝ (Fin 3))) =
          -(weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            (u : EuclideanSpace ℝ (Fin 3)) j) := by simp [g, weightedSphereDensity_even]
    simp_rw [hpt, integral_neg] at hneg
    have hI : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (u : EuclideanSpace ℝ (Fin 3)) ∂ProbabilityTheory.unitSphereUniformMeasure3 =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            (u : EuclideanSpace ℝ (Fin 3)) j ∂ProbabilityTheory.unitSphereUniformMeasure3 := rfl
    linarith
  have hiso : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin 3)),
      ∫ ω, ⟪Real.sqrt (3 : ℕ) • (uniformSphereRandomMatrix3 m ω).rowLp i, x⟫_ℝ ^ 2 ∂μ =
        ‖x‖ ^ 2 := by
    refine (isotropic_rowLp_iff_integral_mul_entry μ hmeas hnorm).mpr fun i j k ↦ ?_
    let hprod (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
      (Real.sqrt 3 * (u : EuclideanSpace ℝ (Fin 3)) j) *
        (Real.sqrt 3 * (u : EuclideanSpace ℝ (Fin 3)) k)
    have hprod_cont : Continuous hprod :=
      (continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)).mul
        (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val))
    simp_rw [uniformSphereRandomMatrix3_apply, Nat.cast_ofNat]
    change ∫ ω, hprod (Function.eval i ω) ∂μ = if j = k then 1 else 0
    rw [← integral_map (hmp i).measurable.aemeasurable hprod_cont.aestronglyMeasurable,
      (hmp i).map_eq]
    have hν_eq (r s : Fin 3) : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (Real.sqrt 3 * (u : EuclideanSpace ℝ (Fin 3)) r) *
          (Real.sqrt 3 * (u : EuclideanSpace ℝ (Fin 3)) s) ∂ν =
        3 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) r * (u : EuclideanSpace ℝ (Fin 3)) s)
          ∂ProbabilityTheory.unitSphereUniformMeasure3 := by
      dsimp only [ν]; rw [weightedSphereMeasure3_def,
        TauCeti.Probability.integral_withDensity_ofReal hdens_meas.aemeasurable hdens_nn,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [smul_eq_mul]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination (weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
        ((u : EuclideanSpace ℝ (Fin 3)) r * (u : EuclideanSpace ℝ (Fin 3)) s)) * hsq
    dsimp only [hprod]; rw [hν_eq j k]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have h0 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) 0 * (u : EuclideanSpace ℝ (Fin 3)) 0)
          ∂ProbabilityTheory.unitSphereUniformMeasure3 = 1 / 3 := by
        have hsq_eq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) 0 * (u : EuclideanSpace ℝ (Fin 3)) 0)) =
            fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 *
                weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) := by ext u; ring
        rw [hsq_eq]; exact (integral_weightedSphereDensity_and_sq hq1 hβ0 hβq).2
      have h12 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) 1 * (u : EuclideanSpace ℝ (Fin 3)) 1)
          ∂ProbabilityTheory.unitSphereUniformMeasure3 =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) 2 * (u : EuclideanSpace ℝ (Fin 3)) 2)
            ∂ProbabilityTheory.unitSphereUniformMeasure3 := by
        let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
          fun x ↦ weightedSphereDensity q β (x 0) * (x 2 * x 2)
        have hg_meas : Measurable g :=
          ((measurable_weightedSphereDensity q β).comp (PiLp.continuous_apply 2 _ 0).measurable).mul
            ((PiLp.continuous_apply 2 _ 2).measurable.mul (PiLp.continuous_apply 2 _ 2).measurable)
        have hsw := integral_unitSphereUniformMeasure3_lie coordSwap12 hg_meas
        have hpt (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            g (coordSwap12 (u : EuclideanSpace ℝ (Fin 3))) =
              weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
                ((u : EuclideanSpace ℝ (Fin 3)) 1 * (u : EuclideanSpace ℝ (Fin 3)) 1) := by
          simp [g, coordSwap12_apply, Equiv.swap_apply_of_ne_of_ne]
        simp_rw [hpt] at hsw; exact hsw
      have htot : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) 0 * (u : EuclideanSpace ℝ (Fin 3)) 0) +
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) 1 * (u : EuclideanSpace ℝ (Fin 3)) 1) +
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) 2 * (u : EuclideanSpace ℝ (Fin 3)) 2))
          ∂ProbabilityTheory.unitSphereUniformMeasure3 = 1 := by
        have hpt (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) 0 * (u : EuclideanSpace ℝ (Fin 3)) 0) +
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) 1 * (u : EuclideanSpace ℝ (Fin 3)) 1) +
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) 2 * (u : EuclideanSpace ℝ (Fin 3)) 2) =
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) := by
          have hnsq : ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
              ((u : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
              ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
            have hn1 : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
              rw [norm_eq_of_mem_sphere u, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn1
            simpa [Real.norm_eq_abs, sq_abs] using hn1
          linear_combination weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) * hnsq
        simp_rw [hpt]; exact (integral_weightedSphereDensity_and_sq hq1 hβ0 hβq).1
      have hi_bd (r : Fin 3) : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
            ((u : EuclideanSpace ℝ (Fin 3)) r * (u : EuclideanSpace ℝ (Fin 3)) r))
          ProbabilityTheory.unitSphereUniformMeasure3 := by
        have hcr_meas :
            Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (u : EuclideanSpace ℝ (Fin 3)) r :=
          ((PiLp.continuous_apply 2 _ r).comp continuous_subtype_val).measurable
        refine Integrable.of_bound
          ((hdens_meas.mul (hcr_meas.mul hcr_meas)).aestronglyMeasurable)
          8 (ae_of_all _ fun u ↦ ?_)
        have hb := weightedSphereDensity_bounds hq1 hβ0 hβq ((u : EuclideanSpace ℝ (Fin 3)) 0)
        have hcr : |(u : EuclideanSpace ℝ (Fin 3)) r| ≤ 1 := by
          simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere u] using
            PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 3)) r
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb.1]
        have hsq : |(u : EuclideanSpace ℝ (Fin 3)) r| * |(u : EuclideanSpace ℝ (Fin 3)) r| ≤ 1 := by
          nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 3)) r)]
        nlinarith
      rw [integral_add ((hi_bd 0).fun_add (hi_bd 1)) (hi_bd 2),
        integral_add (hi_bd 0) (hi_bd 1), h0, ← h12] at htot
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
      let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ weightedSphereDensity q β (x 0) * (x j * x k)
      have hg_meas : Measurable g :=
        ((measurable_weightedSphereDensity q β).comp (PiLp.continuous_apply 2 _ 0).measurable).mul
          ((PiLp.continuous_apply 2 _ j).measurable.mul (PiLp.continuous_apply 2 _ k).measurable)
      have hfl := integral_unitSphereUniformMeasure3_lie (coordFlip k) hg_meas
      have hpt (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          g (coordFlip k (u : EuclideanSpace ℝ (Fin 3))) =
            -(weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) j * (u : EuclideanSpace ℝ (Fin 3)) k)) := by
        dsimp only [g]
        rw [coordFlip_apply k _ 0, coordFlip_apply k _ j, coordFlip_apply k _ k,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
        have hdens_eq : weightedSphereDensity q β
            (if (0 : Fin 3) = k then -(u : EuclideanSpace ℝ (Fin 3)) 0 else
              (u : EuclideanSpace ℝ (Fin 3)) 0) =
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) := by
          split_ifs
          · exact weightedSphereDensity_even _ _ _
          · rfl
        rw [hdens_eq]; ring
      simp_rw [hpt, integral_neg] at hfl
      have hI : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          g (u : EuclideanSpace ℝ (Fin 3)) ∂ProbabilityTheory.unitSphereUniformMeasure3 =
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            weightedSphereDensity q β ((u : EuclideanSpace ℝ (Fin 3)) 0) *
              ((u : EuclideanSpace ℝ (Fin 3)) j * (u : EuclideanSpace ℝ (Fin 3)) k)
            ∂ProbabilityTheory.unitSphereUniformMeasure3 := rfl
      linarith
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 2 := by
    have h23 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have hlog := Real.log_le_log (Real.exp_pos 2) hexp2.le
      rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith
    exact (Real.exp_le_exp.mpr (by linarith : (1 / 3 : ℝ) ≤ Real.log 2)).trans_eq
      (Real.exp_log two_pos)
  have hsubg (i : Fin m) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
      MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
        (fun ω ↦ ⟪Real.sqrt (3 : ℕ) • (uniformSphereRandomMatrix3 m ω).rowLp i, x⟫_ℝ) μ ≤
        ENNReal.ofReal 3 := by
    set Z : uniformSphereSampleSpace3 m → ℝ :=
      fun ω ↦ ⟪Real.sqrt (3 : ℝ) • (uniformSphereRandomMatrix3 m ω).rowLp i, x⟫_ℝ
    have hrow_meas : Measurable fun ω ↦ (uniformSphereRandomMatrix3 m ω).rowLp i := by
      simp_rw [Matrix.rowLp_def]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.measurable.comp
        (Measurable.of_eval fun j ↦ hmeas i j)
    have hZ_meas : Measurable Z :=
      (continuous_id.inner continuous_const).measurable.comp
        ((continuous_const_smul (Real.sqrt (3 : ℝ))).measurable.comp hrow_meas)
    rw [Nat.cast_ofNat, show ENNReal.ofReal (3 : ℝ) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num,
      MeasureTheory.eLuxemburgNorm_le_coe_iff
        (ProbabilityTheory.isYoungFunction_expPowerYoung one_le_two) hZ_meas.aestronglyMeasurable
        (by norm_num)]
    refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun ω ↦ ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    have hZ_le : |Z ω| ≤ Real.sqrt 3 := by
      simpa [Z, real_inner_smul_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hnorm ω i, hx]
        using mul_le_mul_of_nonneg_left
          (abs_real_inner_le_norm ((uniformSphereRandomMatrix3 m ω).rowLp i) x) (Real.sqrt_nonneg 3)
    have hdiv_sq : (|Z ω| / 3) ^ (2 : ℝ) ≤ 1 / 3 := by
      rw [Real.rpow_two, div_pow]
      linarith [(pow_le_pow_left₀ (abs_nonneg _) hZ_le 2).trans_eq (Real.sq_sqrt (by norm_num))]
    rw [ProbabilityTheory.expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_exp.mpr hdiv_sq, hexp13])
  have hindep : ProbabilityTheory.iIndepFun
      (fun (i : Fin m) (ω : uniformSphereSampleSpace3 m) ↦
        (uniformSphereRandomMatrix3 m ω).rowLp i) μ := by
    rw [show (fun (i : Fin m) (ω : uniformSphereSampleSpace3 m) ↦
      (uniformSphereRandomMatrix3 m ω).rowLp i) = fun i ω ↦ (ω i : EuclideanSpace ℝ (Fin 3)) by
        ext i ω j; simp]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_subtype_coe.aemeasurable
  have hmap_le (i : Fin m) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
      Measure.map (fun ω ↦ ⟪(uniformSphereRandomMatrix3 m ω).rowLp i, x⟫_ℝ) μ ≤
        ENNReal.ofReal (4 * Real.sqrt (3 : ℕ)) • volume := by
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun u ↦ ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
    have hφ : Measurable φ :=
      (continuous_const.inner continuous_id).measurable.comp measurable_subtype_coe
    have hfn : (fun ω ↦ ⟪(uniformSphereRandomMatrix3 m ω).rowLp i, x⟫_ℝ) =
        φ ∘ Function.eval i := by
      ext ω; simp [φ, rowLp_uniformSphereRandomMatrix3, real_inner_comm]
    rw [hfn, ← Measure.map_map hφ (hmp i).measurable, (hmp i).map_eq]
    have hν_le : ν ≤ (8 : ℝ≥0∞) • ProbabilityTheory.unitSphereUniformMeasure3 := by
      rw [show ν = weightedSphereMeasure3 q β from rfl, weightedSphereMeasure3_def,
        ← withDensity_const (8 : ℝ≥0∞)]
      refine withDensity_mono (ae_of_all _ fun u ↦ ?_)
      have hb := weightedSphereDensity_bounds hq1 hβ0 hβq ((u : EuclideanSpace ℝ (Fin 3)) 0)
      simpa [show ENNReal.ofReal 8 = (8 : ℝ≥0∞) by norm_num] using ENNReal.ofReal_le_ofReal hb.2
    have hmap_unif : ProbabilityTheory.unitSphereUniformMeasure3.map φ =
        ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) := by
      rw [ProbabilityTheory.unitSphereUniformMeasure3_def,
        ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) hx,
        ProbabilityTheory.uniformMeasure_eq_cond_Icc]
    have h8_le : ((8 : ℝ≥0∞) • ProbabilityTheory.unitSphereUniformMeasure3).map φ ≤
        ENNReal.ofReal 4 • volume := by
      rw [Measure.map_smul _ hφ.aemeasurable, hmap_unif, ProbabilityTheory.cond, Real.volume_Icc]
      intro s; simp only [smul_apply, smul_eq_mul, ← mul_assoc]
      have hcoef : (8 : ℝ≥0∞) * (ENNReal.ofReal (1 - (-1 : ℝ)))⁻¹ = ENNReal.ofReal 4 := by
        rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
          show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [hcoef]; exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) zero_le
    refine ((Measure.map_mono hν_le hφ).trans h8_le).trans fun s ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    have h13 : (1 : ℝ) ≤ Real.sqrt (3 : ℕ) := by
      rw [Nat.cast_ofNat]; exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
  exact ⟨by norm_num, by norm_num, hmeas, hnorm, hmean, hiso, hsubg, hindep, hmap_le⟩

end SubgaussianCheck

/-! ### 3. Concentration and Step-1 Counterexample (`not_qrkconv_of_quad_beta_subgaussianType`) -/

section CounterexampleProof

private lemma chebyshev_sum_pi_dev_le {m : ℕ}
    {ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} [IsProbabilityMeasure ν]
    (X : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_bd : ∀ i u, X i u ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) :
    let μ := Measure.pi fun _ : Fin m ↦ ν
    MeasurableSet {ω : uniformSphereSampleSpace3 m |
        c ≤ |(∑ i : Fin m, X i (ω i)) - ∑ i : Fin m, ∫ u, X i u ∂ν|} ∧
      μ.real {ω : uniformSphereSampleSpace3 m |
          c ≤ |(∑ i : Fin m, X i (ω i)) - ∑ i : Fin m, ∫ u, X i u ∂ν|} ≤
        (m : ℝ) / (4 * c ^ 2) := by
  intro μ
  have hmp (i : Fin m) : MeasurePreserving (Function.eval i) μ ν :=
    MeasureTheory.measurePreserving_eval (fun _ ↦ ν) i
  have hX_lp (i : Fin m) : MemLp (X i) 2 ν :=
    memLp_of_bounded (ae_of_all _ fun u ↦ hX_bd i u) (hX_meas i).aestronglyMeasurable 2
  have hX_var (i : Fin m) : Var[X i; ν] ≤ 1 / 4 := by
    have h := variance_le_sq_of_bounded (μ := ν) (a := 0) (b := 1)
      (ae_of_all _ fun u ↦ hX_bd i u) (hX_meas i).aemeasurable
    linarith
  let sumX : uniformSphereSampleSpace3 m → ℝ := ∑ i : Fin m, fun ω ↦ X i (ω i)
  have hsumX_eq (ω : uniformSphereSampleSpace3 m) : sumX ω = ∑ i : Fin m, X i (ω i) := by
    simp [sumX]
  have hsumX_meas : Measurable sumX := by
    rw [show sumX = fun ω ↦ ∑ i : Fin m, X i (ω i) from funext hsumX_eq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hX_meas i).comp (hmp i).measurable
  have hsumX_lp : MemLp sumX 2 μ :=
    memLp_of_bounded (a := 0) (b := (m : ℝ)) (ae_of_all _ fun ω ↦ by
      rw [hsumX_eq]
      exact ⟨Finset.sum_nonneg fun i _ ↦ (hX_bd i _).1,
        (Finset.sum_le_sum fun i _ ↦ (hX_bd i _).2).trans_eq (by simp)⟩)
      hsumX_meas.aestronglyMeasurable 2
  have hsumX_var : Var[sumX; μ] ≤ (m : ℝ) / 4 := by
    dsimp [sumX]; rw [show μ = Measure.pi (fun _ : Fin m ↦ ν) from rfl,
      ProbabilityTheory.variance_sum_pi hX_lp]
    calc ∑ i : Fin m, Var[X i; ν] ≤ ∑ _i : Fin m, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hX_var i
      _ = (m : ℝ) / 4 := by simp; ring
  have hEX : μ[sumX] = ∑ i : Fin m, ∫ u, X i u ∂ν := by
    simp_rw [hsumX_eq]
    have hX_int (i : Fin m) : Integrable (fun ω : uniformSphereSampleSpace3 m ↦ X i (ω i)) μ :=
      ((hX_lp i).comp_measurePreserving (hmp i)).integrable one_le_two
    rw [integral_finsetSum Finset.univ fun i _ ↦ hX_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∫ ω, X i (Function.eval i ω) ∂μ = ∫ u, X i u ∂ν
    rw [← integral_map (hmp i).measurable.aemeasurable (hX_meas i).aestronglyMeasurable,
      (hmp i).map_eq]
  have hset_eq : {ω : uniformSphereSampleSpace3 m |
      c ≤ |(∑ i : Fin m, X i (ω i)) - ∑ i : Fin m, ∫ u, X i u ∂ν|} =
      {ω | c ≤ |sumX ω - μ[sumX]|} := by
    ext ω
    change (c ≤ |(∑ i : Fin m, X i (ω i)) - ∑ i : Fin m, ∫ u, X i u ∂ν|) ↔
      (c ≤ |sumX ω - μ[sumX]|)
    rw [hsumX_eq ω, hEX]
  rw [hset_eq]
  refine ⟨measurableSet_Ici.preimage
    (continuous_abs.measurable.comp (hsumX_meas.sub measurable_const)), ?_⟩
  have hch := ProbabilityTheory.meas_ge_le_variance_div_sq hsumX_lp hc
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hch).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    show (m : ℝ) / (4 * c ^ 2) = ((m : ℝ) / 4) / c ^ 2 by ring]
  exact div_le_div_of_nonneg_right hsumX_var (sq_nonneg _)

private lemma sum_step_sub_one_pos_of_subset {m : ℕ} {A : Matrix (Fin m) (Fin 3) ℝ}
    {b : Fin m → ℝ} {q β : ℝ} (hq0 : 0 < q) (hβ0 : 0 < β) (hqβ : 1000 * q ^ 3 ≤ β)
    (hm : 1 ≤ m) {SmallUncorrupt GoodCorrupt S : Finset (Fin m)}
    (hdisj : Disjoint SmallUncorrupt GoodCorrupt)
    (hSmall_card : (SmallUncorrupt.card : ℝ) ≤ (q - 3 / 100 * β) * (m : ℝ))
    (hS_sub : S ⊆ SmallUncorrupt ∪ GoodCorrupt) (hS_card : q * (m : ℝ) ≤ (S.card : ℝ))
    (hx₀ : EuclideanSpace ℝ (Fin 3))
    (hSmall_err : ∀ i ∈ SmallUncorrupt, 1 - q ^ 2 / 4 ≤ ‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2)
    (hGood_err : ∀ i ∈ GoodCorrupt, 1 + 1 / 10 ≤ ‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2) :
    0 < ∑ i ∈ S, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) := by
  classical
  let S₁ := S ∩ SmallUncorrupt
  let S₂ := S ∩ GoodCorrupt
  have hS_eq : S₁ ∪ S₂ = S := by
    ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
      (Finset.mem_union.mp (hS_sub hi)).imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩)⟩
  have hS_disj : Disjoint S₁ S₂ := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_split : ∑ i ∈ S, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) =
      (∑ i ∈ S₁, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1)) +
        ∑ i ∈ S₂, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) := by
    rw [← hS_eq, Finset.sum_union hS_disj]
  have hcard_split : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (by rw [← hS_eq, Finset.card_union_of_disjoint hS_disj] : S.card = _)
  have hS₁_le : (S₁.card : ℝ) ≤ (SmallUncorrupt.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS₁_qm : (S₁.card : ℝ) ≤ q * (m : ℝ) := hS₁_le.trans (hSmall_card.trans (by nlinarith))
  have hS₂_ge : (3 / 100 : ℝ) * β * (m : ℝ) ≤ (S₂.card : ℝ) := by linarith
  have hsum₁ : (q * (m : ℝ)) * (-q ^ 2 / 4) ≤
      ∑ i ∈ S₁, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) := by
    have h1 : ∑ _i ∈ S₁, (-q ^ 2 / 4 : ℝ) ≤
        ∑ i ∈ S₁, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) :=
      Finset.sum_le_sum fun i hi ↦ by linarith [hSmall_err i (Finset.mem_inter.mp hi).2]
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hq2_nn : 0 ≤ q ^ 2 / 4 := by positivity
    nlinarith
  have hsum₂ : ((3 / 100 : ℝ) * β * (m : ℝ)) * (1 / 10) ≤
      ∑ i ∈ S₂, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) := by
    have h2 : ∑ _i ∈ S₂, (1 / 10 : ℝ) ≤
        ∑ i ∈ S₂, (‖A.kaczmarzRowStep b i hx₀ - 0‖ ^ 2 - 1) :=
      Finset.sum_le_sum fun i hi ↦ by linarith [hGood_err i (Finset.mem_inter.mp hi).2]
    rw [Finset.sum_const, nsmul_eq_mul] at h2; nlinarith
  have hdiff_pos : 0 < (m : ℝ) * ((3 / 1000 : ℝ) * β - (1 / 4 : ℝ) * q ^ 3) := by
    have hq3_pos : 0 < q ^ 3 := pow_pos hq0 3
    exact mul_pos hm_pos (sub_pos.mpr (by linarith))
  linarith [show (q * (m : ℝ)) * (-q ^ 2 / 4) + ((3 / 100 : ℝ) * β * (m : ℝ)) * (1 / 10) =
    (m : ℝ) * ((3 / 1000 : ℝ) * β - (1 / 4 : ℝ) * q ^ 3) by ring]

private lemma weightedSphere_step1_lower_bounds {m : ℕ} [NeZero m] {q β : ℝ}
    (hq0 : 0 < q) (hq_le : q ≤ 1 / 100) (hβ0 : 0 < β) (hβq : β ≤ q / 8)
    (hq3_le_β : 1000 * q ^ 3 ≤ β)
    (hm1 : 1 ≤ m) (B_fin : Finset (Fin m)) (ω : uniformSphereSampleSpace3 m)
    (hS₀_all : ∀ i : Fin m, ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈
      Icc (-wsP0 q β / 2) (wsP0 q β / 2) ∪ Icc (-9 / 20 : ℝ) (-9 / 25) ∪
        Icc (9 / 25 : ℝ) (9 / 20) ∪ Icc (-24 / 25 : ℝ) (-19 / 25) ∪
        Icc (19 / 25 : ℝ) (24 / 25))
    (hSmall_lo : (q - 14 / 100 * β) * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m ↦
        i ∉ B_fin ∧ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ wsP0 q β / 2).card : ℝ))
    (hSmall_hi : ((Finset.univ.filter fun i : Fin m ↦
        i ∉ B_fin ∧ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ wsP0 q β / 2).card : ℝ) ≤
      (q - 3 / 100 * β) * (m : ℝ))
    (hGood_lo : (24 / 100 : ℝ) * β * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m ↦
        i ∈ B_fin ∧ ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ Icc (9 / 25 : ℝ) (9 / 20)).card : ℝ)) :
    let b : Fin m → ℝ := fun i ↦ if i ∈ B_fin then (11 / 20 : ℝ) else 0
    let x_star : EuclideanSpace ℝ (Fin 3) := 0
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    ∀ C_q : ℝ, 0 < C_q →
      (1 - C_q / 3) * ‖x₀ - x_star‖ ^ 2 <
        ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF
          (uniformSphereRandomMatrix3 m ω) b q x₀ 1).toMeasure ∧
      (1 - C_q / 3) * ‖x₀ - x_star‖ ^ 2 <
        ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF
          (uniformSphereRandomMatrix3 m ω) b q x₀ 1).toMeasure := by
  intro b x_star x₀ C_q hCq
  have hq1 : q < 1 := hq_le.trans_lt (by norm_num)
  have hp0_pos : 0 < wsP0 q β := by dsimp [wsP0]; linarith
  have hp0_le : wsP0 q β ≤ 1 / 100 := by dsimp [wsP0]; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hx₀_norm_sq : ‖x₀ - x_star‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x₀]
  have hlt1 : (1 - C_q / 3) * ‖x₀ - x_star‖ ^ 2 < 1 := by
    rw [hx₀_norm_sq, mul_one]; linarith [div_pos hCq (by norm_num : (0 : ℝ) < 3)]
  let SmallUncorrupt := Finset.univ.filter fun i : Fin m ↦
    i ∉ B_fin ∧ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ wsP0 q β / 2
  let GoodCorrupt := Finset.univ.filter fun i : Fin m ↦
    i ∈ B_fin ∧ ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ Icc (9 / 25 : ℝ) (9 / 20)
  have hdisj_sg : Disjoint SmallUncorrupt GoodCorrupt :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi1).2.1 (Finset.mem_filter.mp hi2).2.1
  have hSG_gt : q * (m : ℝ) < ((SmallUncorrupt ∪ GoodCorrupt).card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj_sg, Nat.cast_add]; nlinarith [mul_pos hβ0 hm_pos]
  let A := uniformSphereRandomMatrix3 m ω
  have hunit : A.HasUnitNormRows := hasUnitNormRows_uniformSphereRandomMatrix3 m ω
  have hres_eq (i : Fin m) :
      absResidual A b x₀ i = |((ω i : EuclideanSpace ℝ (Fin 3)) 0) - b i| := by
    rw [absResidual_apply, rowLp_uniformSphereRandomMatrix3]
    congr 1; simp [x₀, PiLp.inner_apply, Fin.sum_univ_three]
  have hres_small (i : Fin m) (hi : i ∈ SmallUncorrupt) : absResidual A b x₀ i ≤ 1 / 100 := by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hres_eq i]; simp only [b, hi'.1, ↓reduceIte, sub_zero]; linarith [hi'.2]
  have hres_good (i : Fin m) (hi : i ∈ GoodCorrupt) : absResidual A b x₀ i ≤ 19 / 100 := by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hres_eq i]; simp only [b, hi'.1, ↓reduceIte]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hi'.2.2])]; linarith [hi'.2.1]
  have hres_out (i : Fin m) (hi : i ∉ SmallUncorrupt ∪ GoodCorrupt) :
      21 / 100 ≤ absResidual A b x₀ i := by
    have hnot1 : i ∉ SmallUncorrupt := fun h ↦ hi (Finset.mem_union_left _ h)
    have hnot2 : i ∉ GoodCorrupt := fun h ↦ hi (Finset.mem_union_right _ h)
    have hS0 := hS₀_all i; rw [hres_eq i]
    by_cases hiB : i ∈ B_fin
    · simp only [b, hiB, ↓reduceIte]
      have ha_not : ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∉ Icc (9 / 25 : ℝ) (9 / 20) :=
        fun h ↦ hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB, h⟩)
      rcases hS0 with (((h1 | h2) | h3) | h4) | h5
      · rw [abs_sub_comm, abs_of_nonneg (by linarith [h1.2])]; linarith [h1.2]
      · rw [abs_sub_comm, abs_of_nonneg (by linarith [h2.2])]; linarith [h2.2]
      · exact absurd h3 ha_not
      · rw [abs_sub_comm, abs_of_nonneg (by linarith [h4.2])]; linarith [h4.2]
      · rw [abs_of_nonneg (by linarith [h5.1])]; linarith [h5.1]
    · simp only [b, hiB, ↓reduceIte, sub_zero]
      have ha_not : ¬ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ wsP0 q β / 2 :=
        fun h ↦ hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB, h⟩)
      rcases hS0 with (((h1 | h2) | h3) | h4) | h5
      · exact absurd (abs_le.mpr ⟨by linarith [h1.1], h1.2⟩) ha_not
      · rw [abs_of_nonpos (by linarith [h2.2])]; linarith [h2.2]
      · rw [abs_of_nonneg (by linarith [h3.1])]; linarith [h3.1]
      · rw [abs_of_nonpos (by linarith [h4.2])]; linarith [h4.2]
      · rw [abs_of_nonneg (by linarith [h5.1])]; linarith [h5.1]
  have hQ_le : residualQuantile A b q x₀ ≤ 19 / 100 := by
    by_contra! hgt
    have hsub : SmallUncorrupt ∪ GoodCorrupt ⊆
        Finset.univ.filter fun i : Fin m ↦ absResidual A b x₀ i < residualQuantile A b q x₀ := by
      intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact (hres_small i hi1).trans_lt (by linarith)
      · exact (hres_good i hi2).trans_lt hgt
    have hcard_lt := card_lt_residualQuantile_lt A b hq0 hq1.le x₀
    rw [Fintype.card_fin] at hcard_lt
    have hcard_le : ((SmallUncorrupt ∪ GoodCorrupt).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m ↦
          absResidual A b x₀ i < residualQuantile A b q x₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hstep_sq (i : Fin m) :
      ‖A.kaczmarzRowStep b i x₀ - x_star‖ ^ 2 =
        1 - ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + b i ^ 2 := by
    have hb_eq : b i = ⟪A.rowLp i, x_star⟫_ℝ + b i := by simp [x_star]
    have hid := A.norm_kaczmarzRowStep_sub_sq_of_add (hunit.rowLp_ne_zero i) hb_eq x₀
    rw [hid, hx₀_norm_sq, Matrix.hasUnitNormRows_iff.mp hunit i, one_pow, div_one, div_one]
    have hinn : ⟪A.rowLp i, x₀ - x_star⟫_ℝ = (ω i : EuclideanSpace ℝ (Fin 3)) 0 := by
      simp [A, x₀, x_star, rowLp_uniformSphereRandomMatrix3, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hinn]
  have hSmall_err (i : Fin m) (hi : i ∈ SmallUncorrupt) :
      1 - q ^ 2 / 4 ≤ ‖A.kaczmarzRowStep b i x₀ - 0‖ ^ 2 := by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [show (0 : EuclideanSpace ℝ (Fin 3)) = x_star from rfl, hstep_sq i]
    simp only [b, hi'.1, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    have ha2 : ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ≤ (wsP0 q β / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi'.2 2
    have hp2 : (wsP0 q β / 2) ^ 2 ≤ q ^ 2 / 4 := by
      rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hp0_pos.le (by dsimp [wsP0]; linarith) 2) (by norm_num)
    linarith
  have hGood_err (i : Fin m) (hi : i ∈ GoodCorrupt) :
      1 + 1 / 10 ≤ ‖A.kaczmarzRowStep b i x₀ - 0‖ ^ 2 := by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [show (0 : EuclideanSpace ℝ (Fin 3)) = x_star from rfl, hstep_sq i]
    simp only [b, hi'.1, ↓reduceIte]
    have ha2 : ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
      nlinarith [hi'.2.1, hi'.2.2]
    linarith
  let τ := quantileBlock A b q x₀
  have hτ_blk : IsQuantileBlock A b q x₀ τ := isQuantileBlock_quantileBlock A b ⟨hq0, hq1.le⟩ x₀
  have hτ_ne : τ.Nonempty := hτ_blk.nonempty hq0
  have hτ_sub : τ ⊆ SmallUncorrupt ∪ GoodCorrupt := by
    intro i hi; by_contra hnot
    linarith [hres_out i hnot, (isQuantileBlock_iff.mp hτ_blk).2.1 i hi, hQ_le]
  have hτ_card : q * (m : ℝ) ≤ (τ.card : ℝ) := by
    simpa [Fintype.card_fin] using hτ_blk.card_ge
  have hsum_blk : 0 < ∑ i ∈ τ, (‖A.kaczmarzRowStep b i x₀ - 0‖ ^ 2 - 1) :=
    sum_step_sub_one_pos_of_subset hq0 hβ0 hq3_le_β hm1 hdisj_sg hSmall_hi hτ_sub hτ_card x₀
      hSmall_err hGood_err
  have hblk_gt1 : 1 < ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF A b q x₀ 1).toMeasure := by
    rw [quantileRKBlockIterPMF_succ, quantileRKBlockIterPMF_zero, PMF.pure_bind,
      quantileRKBlockStepPMF_def, integral_quantileRKStepOfBlockPMF A b hτ_ne x₀]
    have hsplit : ∑ i ∈ τ, ‖A.kaczmarzRowStep b i x₀ - x_star‖ ^ 2 =
        (τ.card : ℝ) * 1 + ∑ i ∈ τ, (‖A.kaczmarzRowStep b i x₀ - 0‖ ^ 2 - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; simp [x_star]
    have hτ_pos : (0 : ℝ) < τ.card := Nat.cast_pos.mpr hτ_ne.card_pos
    rw [hsplit, mul_add, inv_mul_cancel_left₀ hτ_pos.ne']
    linarith [mul_pos (inv_pos.mpr hτ_pos) hsum_blk]
  let B_rej : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ absResidual A b x₀ i ≤ residualQuantile A b q x₀
  have hBrej_sub : B_rej ⊆ SmallUncorrupt ∪ GoodCorrupt := by
    intro i hi; by_contra hnot; linarith [hres_out i hnot, (Finset.mem_filter.mp hi).2, hQ_le]
  have hBrej_card : q * (m : ℝ) ≤ (B_rej.card : ℝ) := by
    simpa [B_rej, Fintype.card_fin] using le_card_le_residualQuantile A b hq0 hq1.le x₀
  have hsum_rej : 0 < ∑ i ∈ B_rej, (‖A.kaczmarzRowStep b i x₀ - 0‖ ^ 2 - 1) :=
    sum_step_sub_one_pos_of_subset hq0 hβ0 hq3_le_β hm1 hdisj_sg hSmall_hi hBrej_sub hBrej_card x₀
      hSmall_err hGood_err
  have hrej_gt1 : 1 < ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF A b q x₀ 1).toMeasure := by
    rw [quantileRKRejectIterPMF_succ, quantileRKRejectIterPMF_zero, PMF.pure_bind,
      integral_quantileRKRejectStepPMF A b q x₀, Fintype.card_fin]
    have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by simpa [x_star] using hx₀_norm_sq
    have hpt (i : Fin m) :
        ‖(if absResidual A b x₀ i ≤ residualQuantile A b q x₀ then A.kaczmarzRowStep b i x₀
          else x₀) - x_star‖ ^ 2 =
        1 + if i ∈ B_rej then ‖A.kaczmarzRowStep b i x₀ - 0‖ ^ 2 - 1 else 0 := by
      simp only [B_rej, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs
      · simp [x_star]
      · simp [x_star, hx₀_sq]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    have hfilt_eq : Finset.univ.filter (· ∈ B_rej) = B_rej := by ext i; simp
    rw [hfilt_eq, mul_add, inv_mul_cancel₀ hm_pos.ne']
    linarith [mul_pos (inv_pos.mpr hm_pos) hsum_rej]
  exact ⟨hlt1.trans hblk_gt1, hlt1.trans hrej_gt1⟩

/-- **Counterexample to quadratic corruption tolerance in Theorem 1.6** (`\label{thm:qrkconv}`,
`arxiv_new.tex:483`): for every `c₁ > 0`, `C > 0`, and `η > 0`, there exist `q, β ∈ (0, 1)` with
`β ≤ min (c₁ * q ^ 2) (1 - q)`, row count `m ≥ max 1 ⌈C * 3⌉`, an `IsSubgaussianType` law
`μ` on `uniformSphereSampleSpace3 m` (`n = 3, K = 3, D = 4`), and fixed `(b, x_star, x₀)`
(`x₀ ≠ x_star`) such that with `μ`-probability `≥ 1 - η`, `corruptionRate ≤ β` and both
`quantileRKBlockIterPMF` and `quantileRKRejectIterPMF` at `k = 1` strictly exceed
`(1 - C_q / 3) * ‖x₀ - x_star‖ ^ 2` for every `C_q > 0`. -/
theorem not_qrkconv_of_quad_beta_subgaussianType
    {c₁ C η : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) (hη : 0 < η) :
    ∃ (q β : ℝ) (m : ℕ), 0 < q ∧ q < 1 ∧ 0 < β ∧ β ≤ min (c₁ * q ^ 2) (1 - q) ∧
      1 ≤ m ∧ C * 3 ≤ (m : ℝ) ∧
      ∃ (_ : NeZero m) (μ : Measure (uniformSphereSampleSpace3 m)) (_ : IsProbabilityMeasure μ),
        IsSubgaussianType μ (uniformSphereRandomMatrix3 m) 3 4 ∧
        ∃ (b : Fin m → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin 3)),
          x₀ ≠ x_star ∧
          1 - η ≤ μ.real {ω |
            corruptionRate (uniformSphereRandomMatrix3 m ω) b x_star ≤ β ∧
            ∀ C_q : ℝ, 0 < C_q →
              (1 - C_q / 3) * ‖x₀ - x_star‖ ^ 2 <
                ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKBlockIterPMF
                  (uniformSphereRandomMatrix3 m ω) b q x₀ 1).toMeasure ∧
              (1 - C_q / 3) * ‖x₀ - x_star‖ ^ 2 <
                ∫ x, ‖x - x_star‖ ^ 2 ∂(quantileRKRejectIterPMF
                  (uniformSphereRandomMatrix3 m ω) b q x₀ 1).toMeasure} := by
  let q : ℝ := min (1 / 100 : ℝ) (c₁ / 1000)
  have hq0 : 0 < q := lt_min (by norm_num) (by positivity)
  have hq_le : q ≤ 1 / 100 := min_le_left _ _
  have hq1 : q < 1 := hq_le.trans_lt (by norm_num)
  have hqc1 : 1000 * q ≤ c₁ := by linarith [min_le_right (1 / 100 : ℝ) (c₁ / 1000)]
  let β : ℝ := min (c₁ * q ^ 2) (q / 8)
  have hβ0 : 0 < β := lt_min (mul_pos hc₁ (sq_pos_of_pos hq0)) (by linarith)
  have hβ_c1 : β ≤ c₁ * q ^ 2 := min_le_left _ _
  have hβ_q8 : β ≤ q / 8 := min_le_right _ _
  have hβ_1q : β ≤ 1 - q := by linarith
  have hq3_le_β : 1000 * q ^ 3 ≤ β := by
    refine le_min ?_ ?_
    · calc 1000 * q ^ 3 = (1000 * q) * q ^ 2 := by ring
        _ ≤ c₁ * q ^ 2 := mul_le_mul_of_nonneg_right hqc1 (sq_nonneg q)
    · have hq2 : q ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
      calc 1000 * q ^ 3 = (1000 * q ^ 2) * q := by ring
        _ ≤ (1000 * (1 / 100 : ℝ) ^ 2) * q := mul_le_mul_of_nonneg_right (by linarith) hq0.le
        _ ≤ q / 8 := by linarith
  let m : ℕ := max (Nat.ceil (C * 3))
    (max (Nat.ceil (10000 / (β ^ 2 * η))) (Nat.ceil (100 / β)))
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt
    ((Nat.ceil_pos.mpr (mul_pos hC (by norm_num : (0 : ℝ) < 3))).trans_le (le_max_left _ _))
  have hm_ne : NeZero m := ⟨Nat.ne_of_gt hm1⟩
  have hmC : C * 3 ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hm_eta : 10000 / (β ^ 2 * η) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hm_beta : 100 / β ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hβm_ge : 100 ≤ β * (m : ℝ) := (div_le_iff₀' hβ0).mp hm_beta
  let ν := weightedSphereMeasure3 q β
  let μ := weightedSphereProductMeasure3 m q β
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_weightedSphereMeasure3 hq_le hβ0 hβ_q8
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp [μ]; rw [weightedSphereProductMeasure3_def]
    exact @MeasureTheory.Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun _ ↦ ν) (fun _ ↦ hν_prob)
  have hsubg :=
    @isSubgaussianType_weightedSphereProductMeasure3 m q β hν_prob hμ_prob hq_le hβ0 hβ_q8
  let B_fin : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < Nat.floor (β * m)
  let b : Fin m → ℝ := fun i ↦ if i ∈ B_fin then (11 / 20 : ℝ) else 0
  let x_star : EuclideanSpace ℝ (Fin 3) := 0
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hx₀_ne : x₀ ≠ x_star := fun h0 ↦ by
    have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) h0
    simp [x₀, x_star] at h1
  have hB_card_eq : B_fin.card = Nat.floor (β * (m : ℝ)) := by
    have hfl_le : Nat.floor (β * (m : ℝ)) ≤ m :=
      Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans (by nlinarith))
    have hbij := Finset.card_bij (s := B_fin) (t := Finset.range (Nat.floor (β * (m : ℝ))))
      (fun i _ ↦ (i : ℕ)) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hfl_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    simpa using hbij
  have hB_le : (B_fin.card : ℝ) ≤ β * (m : ℝ) := by
    rw [hB_card_eq]; exact Nat.floor_le (by positivity)
  have hB_ge : (99 / 100 : ℝ) * β * (m : ℝ) ≤ (B_fin.card : ℝ) := by
    rw [hB_card_eq]; linarith [Nat.lt_floor_add_one (β * (m : ℝ))]
  have hcorr (ω : uniformSphereSampleSpace3 m) :
      corruptionRate (uniformSphereRandomMatrix3 m ω) b x_star ≤ β := by
    have hsub : corruptedRows (uniformSphereRandomMatrix3 m ω) b x_star ⊆ B_fin := by
      intro i hi; rw [mem_corruptedRows_iff] at hi; by_contra hnot
      exact hi (by simp [b, hnot, x_star])
    rw [corruptionRate_def, Fintype.card_fin]
    exact (div_le_iff₀ hm_pos).mpr ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hB_le)
  let p₀ := wsP0 q β
  obtain ⟨hp0_pos, hp0_le, _, _, hp1_lo, _, _, _, _, _, _, _⟩ :=
    ws_params_bounds hq_le hβ0 hβ_q8
  let S₀ : Set ℝ :=
    Icc (-p₀ / 2) (p₀ / 2) ∪ Icc (-9 / 20) (-9 / 25) ∪ Icc (9 / 25) (9 / 20) ∪
      Icc (-24 / 25) (-19 / 25) ∪ Icc (19 / 25) (24 / 25)
  have hS₀_meas : MeasurableSet S₀ :=
    (((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union
      measurableSet_Icc).union measurableSet_Icc
  have hν_compl : ν {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ S₀ᶜ} = 0 := by
    have hfin : IsFiniteMeasure ν := ⟨by rw [hν_prob.measure_univ]; exact ENNReal.one_lt_top⟩
    rw [← @measureReal_eq_zero_iff _ _ ν _ (@measure_ne_top _ _ ν hfin _),
      weightedSphereMeasure3_set_prob hq_le hβ0 hβ_q8 hS₀_meas.compl]
    have hzero : S₀ᶜ.indicator (weightedSphereDensity q β) = 0 := by
      ext t; by_cases ht : t ∈ S₀
      · simp [ht]
      · have hnot : t ∉ S₀ := ht
        simp only [S₀, Set.mem_union, not_or] at ht
        rw [Set.indicator_of_mem (Set.mem_compl hnot), weightedSphereDensity_eq_ws]
        simp [p₀, ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2]
    simp [hzero]
  have hmp (i : Fin m) : MeasurePreserving (Function.eval i) μ ν := by
    dsimp [μ]; rw [weightedSphereProductMeasure3_def]
    exact @MeasureTheory.measurePreserving_eval _ _ _ _ (fun _ ↦ ν) (fun _ ↦ hν_prob) i
  have hν_coord : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)) 0 :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable
  let Bad₀ : Set (uniformSphereSampleSpace3 m) :=
    ⋃ i : Fin m, {ω | ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ S₀ᶜ}
  have hBad₀_meas : MeasurableSet Bad₀ :=
    MeasurableSet.iUnion fun i ↦ (hS₀_meas.compl.preimage hν_coord).preimage (hmp i).measurable
  have hBad₀_real : μ.real Bad₀ = 0 := by
    have hμ0 : μ Bad₀ = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ Bad₀ ≤ ∑ i : Fin m, μ {ω | ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ S₀ᶜ} :=
            measure_iUnion_fintype_le μ _
        _ = ∑ i : Fin m, ν {u | (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ S₀ᶜ} :=
            Finset.sum_congr rfl fun i _ ↦
              (hmp i).measure_preimage (hS₀_meas.compl.preimage hν_coord).nullMeasurableSet
        _ = 0 := Finset.sum_eq_zero fun _ _ ↦ hν_compl
    simp [Measure.real, hμ0]
  have hSmall_prob : ν.real {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc (-p₀ / 2) (p₀ / 2)} = p₀ := by
    have hc : ∀ t ∈ Icc (-p₀ / 2) (p₀ / 2), weightedSphereDensity q β t = 2 := fun t ht ↦ by
      have h2 : t ∉ Icc (-9 / 20 : ℝ) (-9 / 25) := fun h ↦ by linarith [h.2, ht.1]
      have h3 : t ∉ Icc (9 / 25 : ℝ) (9 / 20) := fun h ↦ by linarith [h.1, ht.2]
      have h4 : t ∉ Icc (-24 / 25 : ℝ) (-19 / 25) := fun h ↦ by linarith [h.2, ht.1]
      have h5 : t ∉ Icc (19 / 25 : ℝ) (24 / 25) := fun h ↦ by linarith [h.1, ht.2]
      rw [weightedSphereDensity_eq_ws]; dsimp only [p₀] at ht; simp [ht, h2, h3, h4, h5]
    rw [weightedSphereMeasure3_Icc_prob hq_le hβ0 hβ_q8
      (by linarith) (by linarith) (by linarith) hc]
    ring
  have hGood_prob : ν.real {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc (9 / 25 : ℝ) (9 / 20)} = wsP1 q β / 2 := by
    have hc : ∀ t ∈ Icc (9 / 25 : ℝ) (9 / 20),
        weightedSphereDensity q β t = wsD1 q β := fun t ht ↦ by
      have h1 : t ∉ Icc (-wsP0 q β / 2) (wsP0 q β / 2) := fun h ↦ by
        dsimp only [p₀] at *; linarith [h.2, ht.1]
      have h2 : t ∉ Icc (-9 / 20 : ℝ) (-9 / 25) := fun h ↦ by linarith [h.2, ht.1]
      have h4 : t ∉ Icc (-24 / 25 : ℝ) (-19 / 25) := fun h ↦ by linarith [h.2, ht.1]
      have h5 : t ∉ Icc (19 / 25 : ℝ) (24 / 25) := fun h ↦ by linarith [h.1, ht.2]
      rw [weightedSphereDensity_eq_ws]; simp [ht, h1, h2, h4, h5]
    rw [weightedSphereMeasure3_Icc_prob hq_le hβ0 hβ_q8
      (by norm_num) (by norm_num) (by norm_num) hc]
    dsimp only [wsD1]; ring
  let X : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun i u ↦
    if i ∉ B_fin ∧ |((u : EuclideanSpace ℝ (Fin 3)) 0)| ≤ p₀ / 2 then 1 else 0
  let Y : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun i u ↦
    if i ∈ B_fin ∧ ((u : EuclideanSpace ℝ (Fin 3)) 0) ∈ Icc (9 / 25 : ℝ) (9 / 20) then 1 else 0
  have hX_meas (i : Fin m) : Measurable (X i) := by
    by_cases hi : i ∈ B_fin
    · simp only [X, hi, not_true_eq_false, false_and, ↓reduceIte]; exact measurable_const
    · simp only [X, hi, not_false_eq_true, true_and]
      exact Measurable.ite (measurableSet_Iic.preimage (continuous_abs.measurable.comp hν_coord))
        measurable_const measurable_const
  have hY_meas (i : Fin m) : Measurable (Y i) := by
    by_cases hi : i ∈ B_fin
    · simp only [Y, hi, true_and]
      exact Measurable.ite (measurableSet_Icc.preimage hν_coord) measurable_const measurable_const
    · simp only [Y, hi, false_and, ↓reduceIte]; exact measurable_const
  have hX_bd (i : Fin m) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      X i u ∈ Icc (0 : ℝ) 1 := by dsimp [X]; split_ifs <;> simp
  have hY_bd (i : Fin m) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      Y i u ∈ Icc (0 : ℝ) 1 := by dsimp [Y]; split_ifs <;> simp
  have hsumX_eq (ω : uniformSphereSampleSpace3 m) :
      (∑ i : Fin m, X i (ω i)) = ((Finset.univ.filter fun i : Fin m ↦
        i ∉ B_fin ∧ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ p₀ / 2).card : ℝ) := by
    simp only [X, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  have hsumY_eq (ω : uniformSphereSampleSpace3 m) :
      (∑ i : Fin m, Y i (ω i)) = ((Finset.univ.filter fun i : Fin m ↦ i ∈ B_fin ∧
        ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ Icc (9 / 25 : ℝ) (9 / 20)).card : ℝ) := by
    simp only [Y, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  have hEX : (∑ i : Fin m, ∫ u, X i u ∂ν) = ((m - B_fin.card : ℕ) : ℝ) * p₀ := by
    have hXi (i : Fin m) : ∫ u, X i u ∂ν = if i ∉ B_fin then p₀ else 0 := by
      by_cases hi : i ∈ B_fin
      · simp [X, hi]
      · have heq : X i = ({u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc (-p₀ / 2) (p₀ / 2)}).indicator 1 := by
          ext u; simp [X, hi, abs_le, Set.indicator_apply, neg_div]
        rw [heq, integral_indicator_one (s := {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc (-p₀ / 2) (p₀ / 2)})
          (measurableSet_Icc.preimage hν_coord)]
        simp only [hi, not_false_eq_true, ↓reduceIte]
        exact hSmall_prob
    simp only [hXi, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, smul_zero, add_zero]
    have hcompl : (Finset.univ.filter fun i : Fin m ↦ i ∉ B_fin).card = m - B_fin.card := by
      have hp := (Finset.univ : Finset (Fin m)).card_filter_add_card_filter_not (· ∈ B_fin)
      have h1 : (Finset.univ.filter fun i : Fin m ↦ i ∈ B_fin) = B_fin := by ext i; simp
      rw [h1, Finset.card_univ, Fintype.card_fin] at hp; omega
    rw [hcompl]
  have hEY : (∑ i : Fin m, ∫ u, Y i u ∂ν) = (B_fin.card : ℝ) * (wsP1 q β / 2) := by
    have hYi (i : Fin m) : ∫ u, Y i u ∂ν = if i ∈ B_fin then wsP1 q β / 2 else 0 := by
      by_cases hi : i ∈ B_fin
      · have heq : Y i = ({u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc (9 / 25 : ℝ) (9 / 20)}).indicator 1 := by
          ext u; simp [Y, hi, Set.indicator_apply]
        rw [heq, integral_indicator_one (s := {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (u : EuclideanSpace ℝ (Fin 3)) 0 ∈ Icc (9 / 25 : ℝ) (9 / 20)})
          (measurableSet_Icc.preimage hν_coord)]
        simp only [hi, ↓reduceIte]
        exact hGood_prob
      · simp [Y, hi]
    simp only [hYi, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, smul_zero, add_zero]
    have heqB : (Finset.univ.filter fun i : Fin m ↦ i ∈ B_fin) = B_fin := by ext i; simp
    rw [heqB]
  let c₁_dev : ℝ := (1 / 100 : ℝ) * β * (m : ℝ)
  let c₂_dev : ℝ := (1 / 10 : ℝ) * β * (m : ℝ)
  obtain ⟨hBad1_meas, hBad1_le⟩ :=
    @chebyshev_sum_pi_dev_le m ν hν_prob X hX_meas hX_bd c₁_dev (by positivity)
  obtain ⟨hBad2_meas, hBad2_le⟩ :=
    @chebyshev_sum_pi_dev_le m ν hν_prob Y hY_meas hY_bd c₂_dev (by positivity)
  let Bad₁ : Set (uniformSphereSampleSpace3 m) :=
    {ω | c₁_dev ≤ |(∑ i : Fin m, X i (ω i)) - ∑ i : Fin m, ∫ u, X i u ∂ν|}
  let Bad₂ : Set (uniformSphereSampleSpace3 m) :=
    {ω | c₂_dev ≤ |(∑ i : Fin m, Y i (ω i)) - ∑ i : Fin m, ∫ u, Y i u ∂ν|}
  have heta_mul : 10000 ≤ β ^ 2 * (m : ℝ) * η := by
    have h' := (div_le_iff₀ (mul_pos (sq_pos_of_pos hβ0) hη)).mp hm_eta
    linarith only [h']
  have hBad1_prob : μ.real Bad₁ ≤ η / 4 := by
    have h1 : (m : ℝ) / (4 * c₁_dev ^ 2) = 2500 / (β ^ 2 * (m : ℝ)) := by
      dsimp only [c₁_dev]; field_simp [hβ0.ne', hm_pos.ne']; ring
    have h2 : 2500 / (β ^ 2 * (m : ℝ)) ≤ η / 4 := by
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hβ0) hm_pos) (by norm_num)]
      linarith only [heta_mul]
    exact hBad1_le.trans (h1.le.trans h2)
  have hBad2_prob : μ.real Bad₂ ≤ η / 4 := by
    have h1 : (m : ℝ) / (4 * c₂_dev ^ 2) = 25 / (β ^ 2 * (m : ℝ)) := by
      dsimp only [c₂_dev]; field_simp [hβ0.ne', hm_pos.ne']; ring
    have h2 : 25 / (β ^ 2 * (m : ℝ)) ≤ η / 4 := by
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hβ0) hm_pos) (by norm_num)]
      linarith only [heta_mul, show (0 : ℝ) ≤ β ^ 2 * (m : ℝ) * η by positivity]
    exact hBad2_le.trans (h1.le.trans h2)
  let Good : Set (uniformSphereSampleSpace3 m) := (Bad₀ ∪ Bad₁ ∪ Bad₂)ᶜ
  have hBad_meas : MeasurableSet (Bad₀ ∪ Bad₁ ∪ Bad₂) :=
    (hBad₀_meas.union hBad1_meas).union hBad2_meas
  have hGood_prob : 1 - η ≤ μ.real Good := by
    have hU : μ.real (Bad₀ ∪ Bad₁ ∪ Bad₂) ≤ η := calc
      μ.real (Bad₀ ∪ Bad₁ ∪ Bad₂) ≤ μ.real (Bad₀ ∪ Bad₁) + μ.real Bad₂ :=
        measureReal_union_le _ _
      _ ≤ μ.real Bad₀ + μ.real Bad₁ + μ.real Bad₂ := by
        linarith only [measureReal_union_le (μ := μ) Bad₀ Bad₁]
      _ ≤ 0 + η / 4 + η / 4 := by linarith only [hBad₀_real, hBad1_prob, hBad2_prob]
      _ ≤ η := by linarith only [hη]
    rw [show Good = (Bad₀ ∪ Bad₁ ∪ Bad₂)ᶜ from rfl,
      @probReal_compl_eq_one_sub _ _ μ _ hμ_prob hBad_meas]
    linarith only [hU]
  have hEX_lo : (q - 6 / 100 * β) * (m : ℝ) ≤ ∑ i : Fin m, ∫ u, X i u ∂ν := by
    rw [hEX, Nat.cast_sub (B_fin.card_le_univ.trans_eq (Fintype.card_fin m))]
    have h1 : (1 - β) * (m : ℝ) ≤ (m : ℝ) - (B_fin.card : ℝ) := by linarith only [hB_le]
    have h2 : (q - 6 / 100 * β) * (m : ℝ) ≤ ((1 - β) * (m : ℝ)) * p₀ := by
      have hmul : (1 - β) * (m : ℝ) * p₀ = (m : ℝ) * (q - β / 20 - β * q + β ^ 2 / 20) := by
        dsimp [p₀, wsP0]; ring
      rw [hmul]
      have hβq_le : β * q ≤ (1 / 100 : ℝ) * β := by nlinarith only [hβ0, hq_le]
      have hβ2_nn : 0 ≤ β ^ 2 / 20 := by positivity
      nlinarith only [hm_pos, hβq_le, hβ2_nn]
    exact h2.trans (mul_le_mul_of_nonneg_right h1 hp0_pos.le)
  have hEX_hi : (∑ i : Fin m, ∫ u, X i u ∂ν) ≤ (q - 499 / 10000 * β) * (m : ℝ) := by
    rw [hEX, Nat.cast_sub (B_fin.card_le_univ.trans_eq (Fintype.card_fin m))]
    have h1 : (m : ℝ) - (B_fin.card : ℝ) ≤ (1 - β) * (m : ℝ) + 1 := by
      rw [hB_card_eq]; linarith only [Nat.lt_floor_add_one (β * (m : ℝ))]
    have h2 : ((1 - β) * (m : ℝ) + 1) * p₀ ≤ (q - 499 / 10000 * β) * (m : ℝ) := by
      have hp0_lt : p₀ ≤ (1 / 10000 : ℝ) * β * (m : ℝ) := by nlinarith only [hp0_le, hβm_ge]
      have hterm1 : (1 - β) * (m : ℝ) * p₀ ≤ (q - 500 / 10000 * β) * (m : ℝ) := by
        have hsub : (1 - β) * (m : ℝ) * p₀ = (m : ℝ) * ((1 - β) * (q - β / 20)) := by
          dsimp [p₀, wsP0]; ring
        rw [hsub]
        have hqβ0 : (1 - β) * (q - β / 20) ≤ q - β / 20 := by
          have : 0 ≤ β * (q - β / 20) := mul_nonneg hβ0.le hp0_pos.le
          linarith only [this]
        nlinarith only [hm_pos, hqβ0]
      linarith only [hterm1, hp0_lt]
    exact (mul_le_mul_of_nonneg_right h1 hp0_pos.le).trans h2
  have hEY_lo : (34 / 100 : ℝ) * β * (m : ℝ) ≤ ∑ i : Fin m, ∫ u, Y i u ∂ν := by
    rw [hEY]
    calc (34 / 100 : ℝ) * β * (m : ℝ)
        ≤ ((99 / 100 : ℝ) * β * (m : ℝ)) * (69 / 200 : ℝ) := by nlinarith only [hβ0, hm_pos]
      _ ≤ (B_fin.card : ℝ) * (wsP1 q β / 2) :=
          mul_le_mul hB_ge (by linarith only [hp1_lo]) (by norm_num) (by positivity)
  refine ⟨q, β, m, hq0, hq1, hβ0, le_min hβ_c1 hβ_1q, hm1, hmC, hm_ne, μ, hμ_prob, hsubg,
    b, x_star, x₀, hx₀_ne, hGood_prob.trans (measureReal_mono fun ω hω ↦ ?_)⟩
  have hω₀ : ω ∉ Bad₀ := fun h ↦ hω (Or.inl (Or.inl h))
  have hω₁ : ω ∉ Bad₁ := fun h ↦ hω (Or.inl (Or.inr h))
  have hω₂ : ω ∉ Bad₂ := fun h ↦ hω (Or.inr h)
  have hS₀_all (i : Fin m) : ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ S₀ := by
    by_contra hnot; exact hω₀ (Set.mem_iUnion.mpr ⟨i, hnot⟩)
  change ¬ c₁_dev ≤ |(∑ i : Fin m, X i (ω i)) - ∑ i : Fin m, ∫ u, X i u ∂ν| at hω₁
  change ¬ c₂_dev ≤ |(∑ i : Fin m, Y i (ω i)) - ∑ i : Fin m, ∫ u, Y i u ∂ν| at hω₂
  have hlt1 := abs_lt.mp (not_le.mp hω₁)
  have hlt2 := abs_lt.mp (not_le.mp hω₂)
  dsimp only [c₁_dev] at hlt1
  dsimp only [c₂_dev] at hlt2
  have hSmall_lo : (q - 14 / 100 * β) * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m ↦
        i ∉ B_fin ∧ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ wsP0 q β / 2).card : ℝ) := by
    rw [← hsumX_eq ω]
    have hstep : (q - 14 / 100 * β) * (m : ℝ) ≤
        (q - 6 / 100 * β) * (m : ℝ) - 1 / 100 * β * (m : ℝ) := by nlinarith only [hβ0, hm_pos]
    linarith only [hlt1.1, hEX_lo, hstep]
  have hSmall_hi : ((Finset.univ.filter fun i : Fin m ↦
        i ∉ B_fin ∧ |((ω i : EuclideanSpace ℝ (Fin 3)) 0)| ≤ wsP0 q β / 2).card : ℝ) ≤
      (q - 3 / 100 * β) * (m : ℝ) := by
    rw [← hsumX_eq ω]
    have hstep : (q - 499 / 10000 * β) * (m : ℝ) + 1 / 100 * β * (m : ℝ) ≤
        (q - 3 / 100 * β) * (m : ℝ) := by nlinarith only [hβ0, hm_pos]
    linarith only [hlt1.2, hEX_hi, hstep]
  have hGood_lo : (24 / 100 : ℝ) * β * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m ↦ i ∈ B_fin ∧
        ((ω i : EuclideanSpace ℝ (Fin 3)) 0) ∈ Icc (9 / 25 : ℝ) (9 / 20)).card : ℝ) := by
    rw [← hsumY_eq ω]
    have hstep : (24 / 100 : ℝ) * β * (m : ℝ) =
        (34 / 100 : ℝ) * β * (m : ℝ) - 1 / 10 * β * (m : ℝ) := by ring
    linarith only [hlt2.1, hEY_lo, hstep]
  exact ⟨hcorr ω, @weightedSphere_step1_lower_bounds m hm_ne q β hq0 hq_le hβ0 hβ_q8 hq3_le_β hm1
    B_fin ω hS₀_all hSmall_lo hSmall_hi hGood_lo⟩

end CounterexampleProof

end Papers.arxiv_2206_12554
