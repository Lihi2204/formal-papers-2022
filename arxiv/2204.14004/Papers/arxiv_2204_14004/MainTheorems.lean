module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Schnabel, Wolfhard Janke, "A simple
   algorithm for uniform sampling on the surface of a hypersphere", arXiv:2204.14004v2,
   https://arxiv.org/abs/2204.14004v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2204_14004.Algorithm
public import Papers.arxiv_2204_14004.Basic
public import Papers.arxiv_2204_14004.OrderStatistics
public import Papers.arxiv_2204_14004.SphereGeometry

import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Spacing

/-!
# Main Distributional Theorems for Sibuya and Schnabel–Janke Samplers

This module establishes the main distributional correctness theorems for Sibuya's method (§2.1,
Eqs. (12)–(13)), the modified Sibuya method (§2.2, Eq. (14)), the Schnabel–Janke even-dimensional
hypersphere and hyperball samplers via both derivations (§2.2 and §2.3, Eqs. (8)–(11)), the
odd-dimensional hypersphere samplers (§2, Appendix A), general-dimensional ball sampling via
`(n + 2)`-sphere projection (§2), and the exact disk rejection-sampling analysis on `[-1, 1)²`
with acceptance probability `π / 4` and random-number ratio `4 / π` (§1, §3), all under standard
Lean axioms.

## Main declarations

- `map_dirichletSphere_uniform`, `map_sibuyaPoint_uniform`: Sibuya's even-sphere sampler (§2.1).
- `modifiedSibuyaVec`, `modifiedSibuyaPoint`, `map_modifiedSibuyaPoint_prod_max`,
  `map_modifiedSibuyaPoint_uniform`: modified Sibuya sampler and max-radius independence (§2.2).
- `map_schnabelJankeEvenSpherePoint_via_sibuya`, `map_schnabelJankeEvenSpherePoint_prod_maxRadius`,
  `map_schnabelJankeEvenSpherePoint_from_scratch`, `map_schnabelJankeEvenSpherePoint`: both
  derivations of the Schnabel–Janke even-sphere sampler (§2.2–§2.3).
- `map_schnabelJankeEvenBall_uniformBallMeasure`, `map_schnabelJankeOddSpherePoint`,
  `map_schnabelJankeOddSphereDropFirst`, `map_projFirst_schnabelJankeEvenSpherePoint`,
  `map_projFirst_schnabelJankeOddSpherePoint`: even-ball, odd-sphere, and ball-projection samplers.
- `unitSquareMeasure`, `unitSquareMeasure_ball_eq`, `unitSquareMeasure_real_ball_eq`,
  `cond_unitSquareMeasure_ball_eq_uniformBallMeasure`,
  `expected_random_numbers_ratio_disk_rejection`: disk rejection-sampling analysis (§1, §3).
-/

namespace Papers.arxiv_2204_14004

open Metric Real MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

public section

/-! ### Private Auxiliary Lemmas -/

private theorem sphereDirection_smul_of_pos_vec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (x : E) :
    TauCeti.sphereDirection e (c • x) = TauCeti.sphereDirection e x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact Subtype.ext <| by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e (smul_ne_zero hc.ne' hx),
        TauCeti.coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize_smul_of_pos hc x]

private theorem ae_ne_zero_stdGaussian_two :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)), x ≠ 0 := by
  have hpos : ∀ᵐ r ∂chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1, 0 < r := by
    rw [finrank_euclideanSpace_fin]; exact ae_pos_chiMeasure (by norm_num)
  rw [← stdGaussian_map_norm] at hpos
  filter_upwards [ae_of_ae_map continuous_norm.measurable.aemeasurable hpos] with x hx
  exact norm_pos_iff.mp hx

private theorem ae_ne_zero_uniformBallMeasure_two :
    ∀ᵐ x ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1, x ≠ 0 := by
  have hIoo : ∀ᵐ r ∂betaMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1,
      r ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_betaMeasure _ _
  have hmap : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map (fun x ↦ ‖x‖) =
      betaMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 1 := by
    simpa using map_norm_sub_div_uniformBallMeasure (E := EuclideanSpace ℝ (Fin 2)) 0 one_pos
  rw [← hmap] at hIoo
  filter_upwards [ae_of_ae_map continuous_norm.measurable.aemeasurable hIoo] with x hx
  exact norm_pos_iff.mp hx.1

private theorem ae_forall_ne_zero_pi_uniformBallMeasure_two (n : ℕ) :
    ∀ᵐ p ∂(Measure.pi fun _ : Fin n ↦ uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ∀ j : Fin n, p j ≠ 0 := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  refine ae_all_iff.mpr fun j ↦ ?_
  have hmp := measurePreserving_eval
    (fun _ : Fin n ↦ uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) j
  exact hmp.quasiMeasurePreserving.ae ae_ne_zero_uniformBallMeasure_two

private theorem map_pi_prod_unzip {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {n : ℕ} {μ : Measure α} {ν₁ : Measure β} {ν₂ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f : α → β × γ} (hf : Measurable f) (hmap : μ.map f = ν₁.prod ν₂) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ (fun i ↦ (f (x i)).1, fun i ↦ (f (x i)).2)) =
      (Measure.pi fun _ : Fin n ↦ ν₁).prod (Measure.pi fun _ : Fin n ↦ ν₂) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow β γ (Fin n)
  let g : (Fin n → α) → (Fin n → β × γ) := fun x i ↦ f (x i)
  have hg : Measurable g := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : Fin n ↦ μ).map g = Measure.pi fun _ : Fin n ↦ ν₁.prod ν₂ := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ) (f := fun _ ↦ f)
      (fun _ ↦ hf.aemeasurable)
    dsimp only [g]; rw [h]; simp_rw [hmap]
  have hmp := measurePreserving_arrowProdEquivProdArrow β γ (Fin n) (fun _ ↦ ν₁) (fun _ ↦ ν₂)
  have hcomp : (fun x : Fin n → α ↦ (fun i ↦ (f (x i)).1, fun i ↦ (f (x i)).2)) = ⇑e ∘ g := rfl
  rw [hcomp, ← Measure.map_map e.measurable hg, hpi, hmp.map_eq]

private theorem map_pi_split_last {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin (k + 1) → Measure α) [∀ i, SigmaFinite (μ i)] :
    (Measure.pi μ).map (fun x : Fin (k + 1) → α ↦ (Fin.init x, x (Fin.last k))) =
      (Measure.pi fun i : Fin k ↦ μ i.castSucc).prod (μ (Fin.last k)) := by
  have h2 := congrArg (Measure.map Prod.swap)
    (measurePreserving_piFinSuccAbove μ (Fin.last k)).map_eq
  have hm := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) (Fin.last k)).measurable
  rw [Measure.prod_swap, Measure.map_map measurable_swap hm] at h2
  have hfun : (Prod.swap ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α)
      (Fin.last k))) = fun x : Fin (k + 1) → α ↦ (Fin.init x, x (Fin.last k)) := by
    funext x; ext i
    · change x ((Fin.last k).succAbove i) = x i.castSucc; simp [Fin.succAbove_last]
    · rfl
  have hpi : (Measure.pi fun i : Fin k ↦ μ ((Fin.last k).succAbove i)) =
      Measure.pi fun i : Fin k ↦ μ i.castSucc := by
    congr 1; funext i; simp [Fin.succAbove_last]
  rw [hfun, hpi] at h2; exact h2

private theorem map_pairBlock_pi_stdGaussian (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))).map pairBlock =
      stdGaussian (EuclideanSpace ℝ (Fin (2 * m))) := by
  induction m with
  | zero =>
    have _ : IsProbabilityMeasure
        ((Measure.pi fun _ : Fin 0 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))).map pairBlock) :=
      (Measure.isProbabilityMeasure_map_iff measurable_pairBlock.aemeasurable).mpr inferInstance
    refine Measure.ext fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦
        (show y = x by ext i; exact Fin.elim0 i) ▸ hx
      rw [hs, measure_univ, measure_univ]
  | succ m ih =>
    let split : (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) →
        (Fin m → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (Fin.init p, p (Fin.last m))
    have hsplit_m : Measurable split :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply (Fin.last m))
    have hcomp : pairBlock (m := m + 1) =
        (fun q : EuclideanSpace ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) ↦
          appendVec q.1 q.2) ∘ Prod.map pairBlock id ∘ split :=
      funext fun p ↦ pairBlock_succ p
    rw [hcomp, ← Measure.map_map measurable_appendVec
        ((measurable_pairBlock.prodMap measurable_id).comp hsplit_m),
      ← Measure.map_map (measurable_pairBlock.prodMap measurable_id) hsplit_m,
      map_pi_split_last (fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))),
      ← Measure.map_prod_map _ _ measurable_pairBlock measurable_id,
      Measure.map_id, ih, map_appendVec_stdGaussian (2 * m) 2]
    rfl

private theorem stdGaussian_map_sphereDirection_prod_norm_sq_two :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun x ↦ (TauCeti.sphereDirection (defaultSpherePoint 2) x, ‖x‖ ^ 2)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod (gammaMeasure 1 (1 / 2)) := by
  have _ : IsProbabilityMeasure (chiMeasure 2 1) :=
    isProbabilityMeasure_chiMeasure (by norm_num) one_pos
  have hpol : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x ↦ (TauCeti.sphereDirection (defaultSpherePoint 2) x, ‖x‖)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod (chiMeasure 2 1) := by
    simpa [finrank_euclideanSpace_fin] using
      stdGaussian_map_sphereDirection_prod_norm (defaultSpherePoint 2)
  have hsq : (chiMeasure 2 1).map (fun r : ℝ ↦ r ^ 2) = gammaMeasure 1 (1 / 2) := by
    rw [chiMeasure_map_sq one_pos]
    simp [chiSquaredMeasure_eq_gammaMeasure (by norm_num : (0 : ℝ) < 2)]
  have hmap := congrArg (Measure.map (Prod.map id (fun r : ℝ ↦ r ^ 2))) hpol
  rw [Measure.map_map (measurable_id.prodMap (continuous_pow 2).measurable)
      ((TauCeti.measurable_sphereDirection _).prodMk continuous_norm.measurable),
    ← Measure.map_prod_map _ _ measurable_id (continuous_pow 2).measurable,
    Measure.map_id, hsq] at hmap
  exact hmap

private theorem tuple_sort_sq_norm_eq_norm {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    Tuple.sort (fun j ↦ ‖p j‖ ^ 2) = Tuple.sort (fun j ↦ ‖p j‖) := by
  symm
  rw [Tuple.eq_sort_iff, Tuple.isStable_iff]
  refine ⟨fun a b hab ↦ ?_, fun x y hxy ↦ ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (Tuple.monotone_sort (fun j ↦ ‖p j‖) hab)
  · have hnorm : ‖p x‖ = ‖p y‖ := by nlinarith [norm_nonneg (p x), norm_nonneg (p y)]
    have hst := Tuple.isStable_sort (fun j ↦ ‖p j‖)
    rw [Tuple.isStable_iff] at hst
    exact hst hnorm

private theorem measurable_dirichletSphere (m : ℕ) :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
      TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1)))
        (pairBlock fun i ↦ √(q.2 i) • (q.1 i : EuclideanSpace ℝ (Fin 2)))) :=
  (TauCeti.measurable_sphereDirection _).comp
    (measurable_pairBlock.comp (Measurable.of_eval fun i ↦
      (Real.continuous_sqrt.measurable.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).measurable.comp
          measurable_snd)).smul
        (continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp measurable_fst))))

/-! ### 1. Section 2.1: Sibuya's Method for Even Dimensions (Eqs. (12)–(13)) -/

/-- Combining `m + 1` independent uniform circle points with an independent
`Dirichlet(1, …, 1)` weight vector via `(√w_i • u_i)` yields a uniform point on
`S^(2m + 1) ⊂ ℝ^(2(m + 1))`. -/
theorem map_dirichletSphere_uniform (m : ℕ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦
          uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
        (dirichletMeasure (fun _ : Fin (m + 1) ↦ 1))).map
        (fun q ↦ TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1)))
          (pairBlock fun i ↦ √(q.2 i) • (q.1 i : EuclideanSpace ℝ (Fin 2)))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := by
  have _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure one_pos (by norm_num)
  have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)
  let e2 := defaultSpherePoint 2
  let e2m := defaultSpherePoint (2 * (m + 1))
  let G_map : (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) →
      (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) :=
    fun G ↦ (fun i ↦ TauCeti.sphereDirection e2 (G i), fun i ↦ ‖G i‖ ^ 2)
  have hG_meas : Measurable G_map :=
    (Measurable.of_eval fun i ↦
      (TauCeti.measurable_sphereDirection e2).comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ (continuous_norm.pow 2).measurable.comp (measurable_pi_apply i))
  have hstep1 :
      (Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))).map G_map =
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure 1 (1 / 2)) :=
    map_pi_prod_unzip
      ((TauCeti.measurable_sphereDirection e2).prodMk (continuous_norm.pow 2).measurable)
      stdGaussian_map_sphereDirection_prod_norm_sq_two
  have hstep2 :
      ((Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure (1 : ℝ) (1 / 2))).map
          (Prod.map id dirichletNormalize) =
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_dirichletNormalize, Measure.map_id,
      map_dirichletNormalize_pi_gammaMeasure (fun _ ↦ one_pos) (by norm_num)]
  have hdn_m : Measurable (Prod.map (id : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (dirichletNormalize (ι := Fin (m + 1)))) :=
    measurable_id.prodMap measurable_dirichletNormalize
  rw [← hstep2, ← hstep1, Measure.map_map (measurable_dirichletSphere m) hdn_m,
    Measure.map_map ((measurable_dirichletSphere m).comp hdn_m) hG_meas]
  have hae_G : ∀ᵐ G ∂(Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))),
      ∀ i : Fin (m + 1), G i ≠ 0 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval
        (fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) i).quasiMeasurePreserving.ae
        ae_ne_zero_stdGaussian_two
  have hcongr :
      (((fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
            EuclideanSpace ℝ (Fin (m + 1)) ↦
          TauCeti.sphereDirection e2m
            (pairBlock fun i ↦ √(q.2 i) • (q.1 i : EuclideanSpace ℝ (Fin 2)))) ∘
        Prod.map id dirichletNormalize) ∘ G_map)
        =ᵐ[Measure.pi fun _ : Fin (m + 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))]
      (TauCeti.sphereDirection e2m ∘ pairBlock) := by
    filter_upwards [hae_G] with G hG
    have hsum_pos : 0 < ∑ j : Fin (m + 1), ‖G j‖ ^ 2 :=
      Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hG j))) Finset.univ_nonempty
    let R : ℝ := √(∑ j : Fin (m + 1), ‖G j‖ ^ 2)
    have hvec :
        pairBlock (fun i ↦
          √(dirichletNormalize (fun j ↦ ‖G j‖ ^ 2) i) •
            (TauCeti.sphereDirection e2 (G i) : EuclideanSpace ℝ (Fin 2))) =
        R⁻¹ • pairBlock G := by
      rw [pairBlock_smul]; congr 1; funext i
      rw [dirichletNormalize_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        div_eq_inv_mul, mul_smul, TauCeti.norm_smul_sphereDirection]
    simp only [Function.comp_apply, Prod.map_apply, id_eq, G_map]
    rw [hvec, sphereDirection_smul_of_pos_vec e2m (inv_pos.mpr (Real.sqrt_pos.mpr hsum_pos))]
  rw [Measure.map_congr hcongr,
    ← Measure.map_map (TauCeti.measurable_sphereDirection e2m) measurable_pairBlock,
    map_pairBlock_pi_stdGaussian (m + 1), stdGaussian_map_sphereDirection]

/-- Sibuya's method for even dimensions: combining `m + 1` independent uniform circle points with
the spacings of `m` independent `Uniform(0, 1)` order statistics yields the uniform distribution
on `S^(2m + 1) ⊂ ℝ^(2(m + 1))`. -/
theorem map_sibuyaPoint_uniform (m : ℕ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦
          uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
        (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map
        (fun q ↦ sibuyaPoint q.1 q.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := by
  let ψ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun v ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v))
  have hψ_meas : Measurable ψ :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.measurable.comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp
        (Measurable.of_eval fun k ↦ TauCeti.measurable_orderStatistic k))
  have hprod :
      ((Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).map (Prod.map id ψ) =
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hψ_meas, Measure.map_id,
      map_tupleSpacings_orderStatistics_pi_uniformMeasure m]
  have hcomp :
      (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ) ↦
        sibuyaPoint q.1 q.2) =
      (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
          EuclideanSpace ℝ (Fin (m + 1)) ↦
        TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1)))
          (pairBlock fun i ↦ √(q.2 i) • (q.1 i : EuclideanSpace ℝ (Fin 2)))) ∘ Prod.map id ψ := by
    funext q; rw [sibuyaPoint_def, sibuyaVec_def]; rfl
  rw [hcomp, ← Measure.map_map (measurable_dirichletSphere m) (measurable_id.prodMap hψ_meas),
    hprod]
  exact map_dirichletSphere_uniform m

/-! ### 2. Section 2.2: Modified Sibuya's Method (Eq. (14)) -/

/-- Modified Sibuya vector in `ℝ^(2(m+1))` formed from `m + 1` circle points and the rescaled
spacings of `m + 1` real variables divided by their maximum. -/
noncomputable def modifiedSibuyaVec {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (2 * (m + 1))) :=
  pairBlock (fun i ↦ √(rescaledSpacings v i) • (u i : EuclideanSpace ℝ (Fin 2)))

theorem modifiedSibuyaVec_def {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin (m + 1) → ℝ) :
    modifiedSibuyaVec u v =
      pairBlock (fun i ↦ √(rescaledSpacings v i) • (u i : EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Sphere-valued modified Sibuya map. -/
noncomputable def modifiedSibuyaPoint {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin (m + 1) → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1))) (modifiedSibuyaVec u v)

theorem modifiedSibuyaPoint_def {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin (m + 1) → ℝ) :
    modifiedSibuyaPoint u v =
      TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1))) (modifiedSibuyaVec u v) := by rfl

theorem measurable_modifiedSibuyaVec {m : ℕ} :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin (m + 1) → ℝ) ↦ modifiedSibuyaVec q.1 q.2) :=
  measurable_pairBlock.comp <| Measurable.of_eval fun i ↦
    (Real.continuous_sqrt.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).measurable.comp
        (measurable_rescaledSpacings.comp measurable_snd))).smul
      (continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp measurable_fst))

theorem measurable_modifiedSibuyaPoint {m : ℕ} :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin (m + 1) → ℝ) ↦ modifiedSibuyaPoint q.1 q.2) :=
  (TauCeti.measurable_sphereDirection _).comp measurable_modifiedSibuyaVec

/-- Joint distribution for the modified Sibuya method: the output point is uniform on
`S^(2m + 1)` and independent of the square-root maximum `√v_(m) ~ Beta(2(m + 1), 1)`. -/
theorem map_modifiedSibuyaPoint_prod_max (m : ℕ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦
          uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1)).map
        (fun q ↦ (modifiedSibuyaPoint q.1 q.2, √(TauCeti.orderStatistic (Fin.last m) q.2))) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1))))).prod
        (betaMeasure (2 * ((m : ℝ) + 1)) 1) := by
  have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)
  have _ : IsProbabilityMeasure (betaMeasure ((m : ℝ) + 1) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  let μu := Measure.pi (fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
  let μv := Measure.pi (fun _ : Fin (m + 1) ↦ uniformMeasure 0 1)
  let g : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) × ℝ :=
    fun v ↦ (rescaledSpacings v, TauCeti.orderStatistic (Fin.last m) v)
  have hg_meas : Measurable g :=
    measurable_rescaledSpacings.prodMk (TauCeti.measurable_orderStatistic (Fin.last m))
  let F : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
      EuclideanSpace ℝ (Fin (m + 1)) → sphere (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 :=
    fun q ↦ TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1)))
      (pairBlock fun i ↦ √(q.2 i) • (q.1 i : EuclideanSpace ℝ (Fin 2)))
  have hstep1 :
      (μu.prod μv).map (Prod.map id g) =
        μu.prod ((dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)).prod
          (betaMeasure ((m : ℝ) + 1) 1)) := by
    rw [← Measure.map_prod_map μu μv measurable_id hg_meas, Measure.map_id,
      map_rescaledSpacings_prod_max_uniformMeasure m]
  have hstep2 :=
    (measurePreserving_prodAssoc μu (dirichletMeasure (fun _ : Fin (m + 1) ↦ 1))
      (betaMeasure ((m : ℝ) + 1) 1)).symm.map_eq
  have hsqrt :
      (betaMeasure ((m : ℝ) + 1) 1).map Real.sqrt = betaMeasure (2 * ((m : ℝ) + 1)) 1 := by
    have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have hhalf : 2 * ((m : ℝ) + 1) / 2 = (m : ℝ) + 1 := by ring
    conv_lhs => rw [← hhalf]
    exact map_sqrt_betaMeasure_half_one hpos
  have hstep3 :
      ((μu.prod (dirichletMeasure (fun _ : Fin (m + 1) ↦ 1))).prod
          (betaMeasure ((m : ℝ) + 1) 1)).map (Prod.map F Real.sqrt) =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1))))).prod
          (betaMeasure (2 * ((m : ℝ) + 1)) 1) := by
    rw [← Measure.map_prod_map _ _ (measurable_dirichletSphere m) Real.continuous_sqrt.measurable,
      map_dirichletSphere_uniform m, hsqrt]
  have hcomp :
      (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) ↦
        (modifiedSibuyaPoint q.1 q.2, √(TauCeti.orderStatistic (Fin.last m) q.2))) =
      Prod.map F Real.sqrt ∘ MeasurableEquiv.prodAssoc.symm ∘ Prod.map id g := by
    funext q; rfl
  have hFsq := (measurable_dirichletSphere m).prodMap Real.continuous_sqrt.measurable
  rw [hcomp, ← Measure.map_map hFsq
      (MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap hg_meas)),
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hg_meas),
    hstep1, hstep2, hstep3]

/-- Marginal correctness of the modified Sibuya method: `modifiedSibuyaPoint` is uniformly
distributed on `S^(2m + 1) ⊂ ℝ^(2(m + 1))`. -/
theorem map_modifiedSibuyaPoint_uniform (m : ℕ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦
          uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1)).map
        (fun q ↦ modifiedSibuyaPoint q.1 q.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := by
  have _ : IsProbabilityMeasure (betaMeasure (2 * ((m : ℝ) + 1)) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  have hpair : Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
      (Fin (m + 1) → ℝ) ↦
      (modifiedSibuyaPoint q.1 q.2, √(TauCeti.orderStatistic (Fin.last m) q.2))) :=
    measurable_modifiedSibuyaPoint.prodMk
      (Real.continuous_sqrt.measurable.comp
        ((TauCeti.measurable_orderStatistic (Fin.last m)).comp measurable_snd))
  have hcomp :
      (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) ↦
        modifiedSibuyaPoint q.1 q.2) =
      Prod.fst ∘ fun q ↦
        (modifiedSibuyaPoint q.1 q.2, √(TauCeti.orderStatistic (Fin.last m) q.2)) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hpair, map_modifiedSibuyaPoint_prod_max m,
    Measure.map_fst_prod, measure_univ, one_smul]

/-! ### 3. Section 2 & 2.2: Schnabel–Janke Even-Sphere — Derivation 1 (via Modified Sibuya) -/

/-- First proof of the Schnabel–Janke even-dimensional sphere sampler: polar decomposition of
`m + 1` i.i.d. unit-disk points into directions and squared norms, sorting-permutation invariance,
and reduction to the modified Sibuya method. -/
theorem map_schnabelJankeEvenSpherePoint_via_sibuya (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (schnabelJankeEvenSpherePoint (Nat.succ_pos m)) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  let μ := Measure.pi (fun _ : Fin (m + 1) ↦ uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let e2 := defaultSpherePoint 2
  let φ : (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) →
      (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) :=
    fun p ↦ (fun i ↦ TauCeti.sphereDirection e2 (p i), fun i ↦ ‖p i‖ ^ 2)
  have hφ_meas : Measurable φ :=
    (Measurable.of_eval fun i ↦
      (TauCeti.measurable_sphereDirection e2).comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ (continuous_norm.pow 2).measurable.comp (measurable_pi_apply i))
  let perm : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) →
      (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) :=
    fun q ↦ (fun i ↦ q.1 (Tuple.sort q.2 i), q.2)
  have hstep1 :
      μ.map φ =
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1) :=
    map_pi_prod_unzip
      ((TauCeti.measurable_sphereDirection e2).prodMk (continuous_norm.pow 2).measurable)
      map_sphereDirection_prod_sq_norm_uniformBallMeasure_two
  have hstep2 :
      μ.map (perm ∘ φ) =
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
          (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1) := by
    rw [← Measure.map_map measurable_permuteBySort_prod hφ_meas, hstep1]
    exact map_permuteBySort_prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1)
  have hcongr :
      schnabelJankeEvenSpherePoint (Nat.succ_pos m) =ᵐ[μ]
        (fun q ↦ modifiedSibuyaPoint q.1 q.2) ∘ (perm ∘ φ) := by
    filter_upwards [ae_forall_ne_zero_pi_uniformBallMeasure_two (m + 1)] with p hp
    have hlast_ne : TauCeti.orderStatistic (Fin.last m) (fun j ↦ ‖p j‖ ^ 2) ≠ 0 := by
      rw [← sortedSqNorm_eq_orderStatistic, sortedSqNorm_def, sortedDiskPairs_def]
      exact (sq_pos_of_pos (norm_pos_iff.mpr (hp _))).ne'
    have hvec :
        schnabelJankeEvenSphere (Nat.succ_pos m) p =
          modifiedSibuyaVec (fun i ↦ TauCeti.sphereDirection e2 (sortedDiskPairs p i))
            (fun j ↦ ‖p j‖ ^ 2) := by
      rw [schnabelJankeEvenSphere_eq_polar (Nat.succ_pos m) hp, modifiedSibuyaVec_def]
      congr 1; funext i; congr 1
      rw [rescaledSpacings_apply_eq hlast_ne i]
      have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]
      have hprev : prevSortedSqNorm p i = prevOrderStat (fun j ↦ ‖p j‖ ^ 2) i := by
        rw [prevSortedSqNorm_def, prevOrderStat_def]
        split_ifs with h
        · exact sortedSqNorm_eq_orderStatistic p ⟨i.1 - 1, by omega⟩
        · rfl
      rw [hlast_idx, hprev, sortedSqNorm_eq_orderStatistic p i,
        sortedSqNorm_eq_orderStatistic p (Fin.last m)]
    simp only [Function.comp_apply, perm, φ, schnabelJankeEvenSpherePoint_def,
      modifiedSibuyaPoint_def]
    rw [hvec]; simp_rw [sortedDiskPairs_def]
  rw [Measure.map_congr hcongr,
    ← Measure.map_map measurable_modifiedSibuyaPoint (measurable_permuteBySort_prod.comp hφ_meas),
    hstep2, map_modifiedSibuyaPoint_uniform m]

/-! ### 4. Section 2 & 2.3: Schnabel–Janke Even-Sphere + Max-Radius Joint Theorem (Derivation 2) -/

/-- Second proof of the Schnabel–Janke even-dimensional sphere sampler from scratch: the output
point on `S^(2m + 1)` is uniformly distributed and independent of the maximum disk radius
`√S_m ~ Beta(2(m + 1), 1)`. -/
theorem map_schnabelJankeEvenSpherePoint_prod_maxRadius (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun p ↦ (schnabelJankeEvenSpherePoint (Nat.succ_pos m) p,
          √(sortedSqNorm p (Fin.last m)))) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1))))).prod
        (betaMeasure (2 * ((m : ℝ) + 1)) 1) := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have _ : IsProbabilityMeasure (betaMeasure (2 : ℝ) 1) :=
    isProbabilityMeasureBeta (by norm_num) one_pos
  have _ : ∀ i : Fin (m + 1), IsProbabilityMeasure (betaMeasure (((i : ℕ) + 1 : ℝ) * 2) 1) :=
    fun _ ↦ isProbabilityMeasureBeta (by positivity) one_pos
  have _ : ∀ j : Fin m, IsProbabilityMeasure (betaMeasure (2 * ((j : ℕ) + 1 : ℝ)) 1) :=
    fun _ ↦ isProbabilityMeasureBeta (by positivity) one_pos
  have _ : IsProbabilityMeasure (betaMeasure (2 * ((m : ℝ) + 1)) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  let μ := Measure.pi (fun _ : Fin (m + 1) ↦ uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let μu := Measure.pi (fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
  let μβ := Measure.pi (fun j : Fin m ↦ betaMeasure (2 * ((j : ℕ) + 1 : ℝ)) 1)
  let e2 := defaultSpherePoint 2
  let φ : (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) →
      (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) :=
    fun p ↦ (fun i ↦ TauCeti.sphereDirection e2 (p i), fun i ↦ ‖p i‖)
  have hφ_meas : Measurable φ :=
    (Measurable.of_eval fun i ↦
      (TauCeti.measurable_sphereDirection e2).comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ continuous_norm.measurable.comp (measurable_pi_apply i))
  let perm : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) →
      (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) :=
    fun q ↦ (fun i ↦ q.1 (Tuple.sort q.2 i), q.2)
  let split : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ := fun r ↦ (Fin.init r, r (Fin.last m))
  have hsplit_meas : Measurable split :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))
  have hstep1 := map_pi_prod_unzip (n := m + 1)
    ((TauCeti.measurable_sphereDirection e2).prodMk continuous_norm.measurable)
    map_sphereDirection_prod_norm_uniformBallMeasure_two
  have hstep2 :
      μ.map (perm ∘ φ) = μu.prod (Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure (2 : ℝ) 1) := by
    rw [← Measure.map_map measurable_permuteBySort_prod hφ_meas, hstep1]
    exact map_permuteBySort_prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure (2 : ℝ) 1)
  have hstep3 :
      (μu.prod (Measure.pi fun _ : Fin (m + 1) ↦ betaMeasure (2 : ℝ) 1)).map
          (Prod.map id orderStatRatioMax) =
        μu.prod (Measure.pi fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * 2) 1) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_orderStatRatioMax, Measure.map_id,
      map_orderStatRatioMax_pi_betaMeasure m (by norm_num : (0 : ℝ) < 2)]
  have hsplit_law :
      (Measure.pi fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * 2) 1).map split =
        μβ.prod (betaMeasure (2 * ((m : ℝ) + 1)) 1) := by
    rw [map_pi_split_last (fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * 2) 1)]
    congr 1
    · congr 1; funext j; simp only [Fin.val_castSucc]; ring_nf
    · simp only [Fin.val_last]; ring_nf
  have hstep4 :
      (μu.prod (Measure.pi fun i : Fin (m + 1) ↦ betaMeasure (((i : ℕ) + 1 : ℝ) * 2) 1)).map
          (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id split) =
        (μu.prod μβ).prod (betaMeasure (2 * ((m : ℝ) + 1)) 1) := by
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (measurable_id.prodMap hsplit_meas),
      ← Measure.map_prod_map _ _ measurable_id hsplit_meas, Measure.map_id, hsplit_law,
      (measurePreserving_prodAssoc μu μβ (betaMeasure (2 * ((m : ℝ) + 1)) 1)).symm.map_eq]
  let Ψ :=
    (Prod.map (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ) ↦
        sphereRecursionPoint q.1 q.2) id) ∘
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id split) ∘
      Prod.map id orderStatRatioMax ∘
      (perm ∘ φ)
  have hΨ_law :
      μ.map Ψ =
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1))))).prod
          (betaMeasure (2 * ((m : ℝ) + 1)) 1) := by
    dsimp only [Ψ]
    have hm1 := measurable_permuteBySort_prod.comp hφ_meas
    have hm2 := (measurable_id.prodMap measurable_orderStatRatioMax).comp hm1
    rw [← Measure.map_map (measurable_sphereRecursionPoint.prodMap measurable_id)
        ((MeasurableEquiv.prodAssoc.symm.measurable.comp
          (measurable_id.prodMap hsplit_meas)).comp hm2),
      ← Measure.map_map
        (MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap hsplit_meas)) hm2,
      ← Measure.map_map (measurable_id.prodMap measurable_orderStatRatioMax) hm1,
      hstep2, hstep3, hstep4,
      ← Measure.map_prod_map _ _ measurable_sphereRecursionPoint measurable_id,
      Measure.map_id, map_sphereRecursionPoint m]
  rw [← hΨ_law]
  refine Measure.map_congr ?_
  filter_upwards [ae_forall_ne_zero_pi_uniformBallMeasure_two (m + 1)] with p hp
  have hsort : Tuple.sort (fun j ↦ ‖p j‖ ^ 2) = Tuple.sort (fun j ↦ ‖p j‖) :=
    tuple_sort_sq_norm_eq_norm p
  have hdirs :
      (fun i : Fin (m + 1) ↦ TauCeti.sphereDirection e2 (p (Tuple.sort (fun j ↦ ‖p j‖) i))) =
        fun i : Fin (m + 1) ↦ TauCeti.sphereDirection e2 (sortedDiskPairs p i) := by
    funext i; rw [sortedDiskPairs_def, hsort]
  have hmax :
      √(sortedSqNorm p (Fin.last m)) = orderStatRatioMax (fun j ↦ ‖p j‖) (Fin.last m) := by
    rw [orderStatRatioMax_last, TauCeti.orderStatistic_def, sortedSqNorm_def, sortedDiskPairs_def,
      hsort, Real.sqrt_sq (norm_nonneg _)]
  refine Prod.ext ?_ hmax
  change schnabelJankeEvenSpherePoint (Nat.succ_pos m) p =
    sphereRecursionPoint
      (fun i ↦ TauCeti.sphereDirection e2 (p (Tuple.sort (fun j ↦ ‖p j‖) i)))
      (Fin.init (orderStatRatioMax fun j ↦ ‖p j‖))
  rw [hdirs, schnabelJankeEvenSpherePoint_def, sphereRecursionPoint_def,
    schnabelJankeEvenSphere_eq_recursion hp]
  rfl

/-- Second proof of the Schnabel–Janke even-dimensional sphere sampler (marginal corollary of
`map_schnabelJankeEvenSpherePoint_prod_maxRadius`). -/
theorem map_schnabelJankeEvenSpherePoint_from_scratch (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (schnabelJankeEvenSpherePoint (Nat.succ_pos m)) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := by
  have _ : IsProbabilityMeasure (betaMeasure (2 * ((m : ℝ) + 1)) 1) :=
    isProbabilityMeasureBeta (by positivity) one_pos
  have hpair : Measurable (fun p : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) ↦
      (schnabelJankeEvenSpherePoint (Nat.succ_pos m) p, √(sortedSqNorm p (Fin.last m)))) :=
    (measurable_schnabelJankeEvenSpherePoint (Nat.succ_pos m)).prodMk
      (Real.continuous_sqrt.measurable.comp (measurable_sortedSqNorm (Fin.last m)))
  have hcomp :
      schnabelJankeEvenSpherePoint (Nat.succ_pos m) =
        Prod.fst ∘ fun p ↦ (schnabelJankeEvenSpherePoint (Nat.succ_pos m) p,
          √(sortedSqNorm p (Fin.last m))) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hpair,
    map_schnabelJankeEvenSpherePoint_prod_maxRadius m, Measure.map_fst_prod, measure_univ, one_smul]

/-- Correctness of the Schnabel–Janke even-dimensional sphere sampler for any positive `m`. -/
theorem map_schnabelJankeEvenSpherePoint {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (schnabelJankeEvenSpherePoint hm) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * m))) := by
  cases m with
  | zero => omega
  | succ k => exact map_schnabelJankeEvenSpherePoint_from_scratch k

/-! ### 5. Section 2 & 2.3: Even-Ball Variant (Eq. (11)) -/

/-- Correctness of the Schnabel–Janke even-dimensional unit-ball sampler: mapping `m` independent
unit-disk points via `schnabelJankeEvenBall` yields the uniform distribution on the
`2m`-dimensional unit ball `B_(2m)`. -/
theorem map_schnabelJankeEvenBall_uniformBallMeasure {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map schnabelJankeEvenBall =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 := by
  cases m with
  | zero => omega
  | succ k =>
    let μ := Measure.pi (fun _ : Fin (k + 1) ↦ uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let smulMap : sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1)))) 1 × ℝ →
        EuclideanSpace ℝ (Fin (2 * (k + 1))) :=
      fun q ↦ q.2 • (q.1 : EuclideanSpace ℝ (Fin (2 * (k + 1))))
    have hsmul_m : Measurable smulMap :=
      measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)
    have hpair : Measurable (fun p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) ↦
        (schnabelJankeEvenSpherePoint (Nat.succ_pos k) p, √(sortedSqNorm p (Fin.last k)))) :=
      (measurable_schnabelJankeEvenSpherePoint (Nat.succ_pos k)).prodMk
        (Real.continuous_sqrt.measurable.comp (measurable_sortedSqNorm (Fin.last k)))
    have hcongr :
        schnabelJankeEvenBall =ᵐ[μ]
          smulMap ∘ fun p ↦ (schnabelJankeEvenSpherePoint (Nat.succ_pos k) p,
            √(sortedSqNorm p (Fin.last k))) := by
      filter_upwards [ae_forall_ne_zero_pi_uniformBallMeasure_two (k + 1)] with p hp
      have hlast_idx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp [Fin.last]
      simp only [Function.comp_apply, smulMap, schnabelJankeEvenSpherePoint_def]
      rw [coe_sphereDirection_of_norm_eq_one _
          (norm_schnabelJankeEvenSphere_eq_one (Nat.succ_pos k) hp),
        schnabelJankeEvenBall_eq_smul_sphere (Nat.succ_pos k) hp, hlast_idx]
    have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rw [Measure.map_congr hcongr, ← Measure.map_map hsmul_m hpair,
      map_schnabelJankeEvenSpherePoint_prod_maxRadius k, ← hcast]
    exact map_smul_uniformSphereMeasure_prod_betaMeasure (2 * (k + 1))

/-! ### 6. Section 2 & Appendix A: Odd-Dimensional Sphere Samplers -/

private theorem map_dropCoord_schnabelJankeEvenSphere (k : ℕ) (idx : Fin (2 * k + 2))
    (f : (Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) →
      sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1)
    (hf : ∀ p, (∀ j, p j ≠ 0) →
      f p = TauCeti.sphereDirection (defaultSpherePoint (2 * k + 1))
        (dropCoord idx (schnabelJankeEvenSphere (Nat.succ_pos k) p))) :
    (Measure.pi fun _ : Fin (k + 1) ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map f =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * k + 1))) := by
  let dropIdx : sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1)))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1 :=
    fun u ↦ TauCeti.sphereDirection (defaultSpherePoint (2 * k + 1))
      (dropCoord idx (u : EuclideanSpace ℝ (Fin (2 * (k + 1)))))
  have hdrop_m : Measurable dropIdx :=
    (TauCeti.measurable_sphereDirection _).comp
      ((measurable_dropCoord idx).comp continuous_subtype_val.measurable)
  have hcongr :
      f =ᵐ[Measure.pi fun _ : Fin (k + 1) ↦ uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1]
        dropIdx ∘ schnabelJankeEvenSpherePoint (Nat.succ_pos k) := by
    filter_upwards [ae_forall_ne_zero_pi_uniformBallMeasure_two (k + 1)] with p hp
    simp only [Function.comp_apply, dropIdx, schnabelJankeEvenSpherePoint_def]
    rw [coe_sphereDirection_of_norm_eq_one _
        (norm_schnabelJankeEvenSphere_eq_one (Nat.succ_pos k) hp),
      hf p hp]
  rw [Measure.map_congr hcongr,
    ← Measure.map_map hdrop_m (measurable_schnabelJankeEvenSpherePoint (Nat.succ_pos k)),
    map_schnabelJankeEvenSpherePoint (Nat.succ_pos k)]
  exact map_sphereDirection_dropCoord_uniformSphereMeasure idx

/-- Correctness of the Schnabel–Janke odd-dimensional sphere sampler obtained by dropping the
last coordinate of the `2m`-dimensional sphere sample and renormalizing. -/
theorem map_schnabelJankeOddSpherePoint {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (schnabelJankeOddSpherePoint hm) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * m - 1))) := by
  cases m with
  | zero => omega
  | succ k =>
    refine map_dropCoord_schnabelJankeEvenSphere k (Fin.last (2 * k + 1)) _ fun p _ ↦ ?_
    rw [schnabelJankeOddSpherePoint_def]
    congr 1; ext i; simp [dropCoord_apply, Fin.succAbove_last]; rfl

/-- Correctness of the odd-dimensional sphere sampler obtained by dropping the first coordinate
of the `2m`-dimensional sphere sample and renormalizing. -/
theorem map_schnabelJankeOddSphereDropFirst {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (schnabelJankeOddSphereDropFirst hm) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * m - 1))) := by
  cases m with
  | zero => omega
  | succ k =>
    refine map_dropCoord_schnabelJankeEvenSphere k 0 _ fun p _ ↦ ?_
    rw [schnabelJankeOddSphereDropFirst_def]
    congr 1; ext i; simp [dropCoord_apply]; rfl

/-! ### 7. Section 2: General-`n` Ball Sampling via `(n + 2)`-Sphere Projection -/

/-- Projecting a `2(m + 1)`-dimensional Schnabel–Janke sphere sample onto its first `2m`
coordinates produces the uniform distribution on the `2m`-dimensional unit ball. -/
theorem map_projFirst_schnabelJankeEvenSpherePoint {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin (m + 1) ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun p ↦ projFirst (2 * m) 2
          (schnabelJankeEvenSpherePoint (Nat.succ_pos m) p :
            EuclideanSpace ℝ (Fin (2 * (m + 1))))) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have hproj_m : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 ↦
      projFirst (2 * m) 2 (u : EuclideanSpace ℝ (Fin (2 * m + 2)))) :=
    (measurable_projFirst (2 * m) 2).comp continuous_subtype_val.measurable
  change (Measure.pi fun _ : Fin (m + 1) ↦
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
      ((fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 ↦
        projFirst (2 * m) 2 (u : EuclideanSpace ℝ (Fin (2 * m + 2)))) ∘
        schnabelJankeEvenSpherePoint (Nat.succ_pos m)) = _
  rw [← Measure.map_map hproj_m (measurable_schnabelJankeEvenSpherePoint (Nat.succ_pos m)),
    map_schnabelJankeEvenSpherePoint (Nat.succ_pos m)]
  exact map_projFirst_uniformSphereMeasure_eq_uniformBallMeasure (2 * m)

/-- Projecting a `(2m + 1)`-dimensional Schnabel–Janke odd-sphere sample onto its first
`2m - 1` coordinates produces the uniform distribution on the `(2m - 1)`-dimensional unit ball. -/
theorem map_projFirst_schnabelJankeOddSpherePoint {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin (m + 1) ↦
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun p ↦ projFirst (2 * m - 1) 2
          (WithLp.toLp 2 fun i : Fin ((2 * m - 1) + 2) ↦
            (schnabelJankeOddSpherePoint (Nat.succ_pos m) p :
              EuclideanSpace ℝ (Fin (2 * (m + 1) - 1))) ⟨i.1, by omega⟩)) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin (2 * m - 1))) 1 := by
  cases m with
  | zero => omega
  | succ k =>
    have hproj_m : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 2))) 1 ↦
        projFirst (2 * k + 1) 2 (u : EuclideanSpace ℝ (Fin (2 * k + 1 + 2)))) :=
      (measurable_projFirst (2 * k + 1) 2).comp continuous_subtype_val.measurable
    have hfun :
        (fun p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2) ↦
          projFirst (2 * (k + 1) - 1) 2
            (WithLp.toLp 2 fun i : Fin ((2 * (k + 1) - 1) + 2) ↦
              (schnabelJankeOddSpherePoint (Nat.succ_pos (k + 1)) p :
                EuclideanSpace ℝ (Fin (2 * (k + 1 + 1) - 1))) ⟨i.1, by omega⟩)) =
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 2))) 1 ↦
          projFirst (2 * k + 1) 2 (u : EuclideanSpace ℝ (Fin (2 * k + 1 + 2)))) ∘
          schnabelJankeOddSpherePoint (Nat.succ_pos (k + 1)) := by
      funext p; ext i; rfl
    rw [hfun,
      ← Measure.map_map hproj_m (measurable_schnabelJankeOddSpherePoint (Nat.succ_pos (k + 1))),
      map_schnabelJankeOddSpherePoint (Nat.succ_pos (k + 1))]
    exact map_projFirst_uniformSphereMeasure_eq_uniformBallMeasure (2 * k + 1)

/-! ### 8. Section 1 & Section 3: Disk Rejection Sampling, Acceptance `π / 4`, and Ratio `4 / π` -/

/-- Uniform distribution on the square `[-1, 1)² ⊂ ℝ²` used in disk rejection sampling. -/
noncomputable def unitSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.pi fun _ : Fin 2 ↦ uniformMeasure (-1) 1).map (WithLp.toLp 2)

theorem unitSquareMeasure_def :
    unitSquareMeasure = (Measure.pi fun _ : Fin 2 ↦ uniformMeasure (-1) 1).map (WithLp.toLp 2) := by
  rfl

private theorem pi_smul_const_fin2 (μ : Fin 2 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun i ↦ c • μ i) = c ^ 2 • Measure.pi μ := by
  have _ : ∀ i, IsFiniteMeasure (c • μ i) := fun i ↦
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top (μ i) Set.univ)]⟩
  refine Measure.pi_eq (μ := fun i ↦ c • μ i) fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem measurableSet_unitSquare :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 : ℝ) 1} := by
  rw [show {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 : ℝ) 1} =
      ⋂ i : Fin 2, {x | x i ∈ Set.Ioc (-1 : ℝ) 1} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable

private theorem unitSquareMeasure_eq_smul_restrict :
    unitSquareMeasure =
      (ENNReal.ofReal 4)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
          {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 : ℝ) 1} := by
  have h1 : uniformMeasure (-1 : ℝ) 1 =
      (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Ioc (-1) 1) := by
    rw [uniformMeasure_eq_smul]; norm_num
  have h4inv : ((ENNReal.ofReal (2 : ℝ))⁻¹) ^ 2 = (ENNReal.ofReal 4)⁻¹ := by
    rw [sq, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hpi : (Measure.pi fun _ : Fin 2 ↦ uniformMeasure (-1) 1) =
      (ENNReal.ofReal 4)⁻¹ • (volume : Measure (Fin 2 → ℝ)).restrict
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-1 : ℝ) 1) := by
    simp_rw [h1]; rw [pi_smul_const_fin2 _ (by simp), h4inv, ← Measure.restrict_pi_pi]; rfl
  have htoLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 : ℝ) 1} =
      Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-1 : ℝ) 1 := by ext x; simp
  refine Measure.ext fun s hs ↦ ?_
  rw [unitSquareMeasure_def, Measure.map_apply htoLp hs, hpi, smul_apply,
    Measure.restrict_apply (htoLp hs), ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply htoLp (hs.inter measurableSet_unitSquare),
    (PiLp.volume_preserving_toLp (Fin 2)).map_eq, smul_apply, Measure.restrict_apply hs]

private theorem ball_subset_unitSquare :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc (-1 : ℝ) 1} := by
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hi : |x i| < 1 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le x i) hx
  rw [abs_lt] at hi; exact ⟨hi.1, hi.2.le⟩

private theorem unitSquareMeasure_ball_inter (s : Set (EuclideanSpace ℝ (Fin 2))) :
    unitSquareMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ s) =
      (ENNReal.ofReal 4)⁻¹ * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ s) := by
  rw [unitSquareMeasure_eq_smul_restrict, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_unitSquare,
    Set.inter_eq_left.mpr (Set.inter_subset_left.trans ball_subset_unitSquare)]

/-- Acceptance probability of disk rejection sampling from `[-1, 1)²` is `π / 4`. -/
theorem unitSquareMeasure_ball_eq :
    unitSquareMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ENNReal.ofReal (Real.pi / 4) := by
  have h := unitSquareMeasure_ball_inter Set.univ
  rw [Set.inter_univ, EuclideanSpace.volume_ball_fin_two 0 1, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)] at h
  simpa [div_eq_inv_mul] using h

/-- Real-valued acceptance probability of disk rejection sampling from `[-1, 1)²` is `π / 4`. -/
theorem unitSquareMeasure_real_ball_eq :
    unitSquareMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi / 4 := by
  rw [measureReal_def, unitSquareMeasure_ball_eq, ENNReal.toReal_ofReal (by positivity)]

/-- Conditioning a uniform sample from `[-1, 1)²` on the unit disk `a² + b² < 1` yields the
uniform distribution on the unit disk `B_2`. -/
theorem cond_unitSquareMeasure_ball_eq_uniformBallMeasure :
    ProbabilityTheory.cond unitSquareMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Measure.ext fun s _ ↦ ?_
  rw [ProbabilityTheory.cond_apply measurableSet_ball, uniformBallMeasure_apply one_ne_zero s,
    unitSquareMeasure_ball_inter s]
  have hball : unitSquareMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      (ENNReal.ofReal 4)⁻¹ * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    simpa using unitSquareMeasure_ball_inter Set.univ
  have h4ne : (ENNReal.ofReal (4 : ℝ))⁻¹ ≠ 0 := by simp
  have h4top : (ENNReal.ofReal (4 : ℝ))⁻¹ ≠ ∞ := by simp
  rw [hball, ENNReal.mul_inv (Or.inl h4ne) (Or.inl h4top),
    mul_comm ((ENNReal.ofReal 4)⁻¹)⁻¹, mul_assoc,
    ← mul_assoc ((ENNReal.ofReal 4)⁻¹)⁻¹ (ENNReal.ofReal 4)⁻¹,
    ENNReal.inv_mul_cancel h4ne h4top, one_mul, ENNReal.div_eq_inv_mul]

/-- Average factor of uniform random numbers required by disk rejection sampling relative to
Muller's method is `(π / 4)⁻¹ = 4 / π`. -/
theorem expected_random_numbers_ratio_disk_rejection :
    (unitSquareMeasure.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ = 4 / Real.pi := by
  rw [unitSquareMeasure_real_ball_eq, inv_div]

end

end Papers.arxiv_2204_14004
