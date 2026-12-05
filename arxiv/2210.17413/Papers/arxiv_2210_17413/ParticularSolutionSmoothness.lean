module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ParticularSolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smoothness Regularity for the Particular Solution

Formalizes $C^\infty$ regularity (`contDiff_particularSolution`) and inhomogeneous ultrahyperbolic
PDE solvability $(\Delta_t - \Delta_x + m^2) u^f = f$ (`\label{eqn}`,
`ultrahyperbolicOp_particularSolution`) for $f \in \mathcal{S}(\mathbb{R}^{d+n})$ from
Sections 2–3 of M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic
equation* (`arXiv:2210.17413`).

## Main declarations

- `contDiff_particularNear`, `contDiff_particularSolution`: $u^f \in C^\infty(\mathbb{R}^d \times
  \mathbb{R}^n)$.
- `iteratedFDeriv_particularNear`: iterated Fréchet derivative representation of
  `particularNear`.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 172–192 and 439–457.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section ParticularSolutionSmoothness

private instance instIsFiniteMeasureUnitSphereMeasurePDE (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by
  rw [unitSphereMeasure_def]; infer_instance

lemma continuous_pvIntegral_nearKernelDeriv {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (k : ℕ) (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n) :
    Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
      pvIntegral (nearKernelDerivSchwartz hm f σ k p v)) := by
  let D : sphere (0 : TimeVec n) 1 → 𝓢(SpaceVec d × ℝ, ℂ) :=
    fun σ ↦ nearKernelDerivSchwartz hm f σ k p v
  change Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (D σ))
  obtain ⟨C, _, hC⟩ := schwartzFunctional_nearKernelDeriv_le hm f k (d + 3)
  let B : ℝ := C * (1 + ‖p‖) * ∏ i : Fin k, ‖v i‖
  have hD_sf : ∀ σ : sphere (0 : TimeVec n) 1, schwartzFunctional 1 (d + 3) (D σ) ≤ B :=
    fun σ ↦ hC p v σ
  have hprod_cont : Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
      D q.1 q.2) := by
    have heq : (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦ D q.1 q.2) =
        fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
          (∏ i : Fin k, Complex.I * ((nearPhaseForm m q.1 q.2 (v i) : ℝ) : ℂ)) *
            nearKernelSchwartz hm f p q.1 q.2 := by
      ext q
      dsimp only [D]
      rw [nearKernelDerivSchwartz_apply, nearKernelSchwartz_apply]
      ring
    rw [heq]
    have hfin_cont : Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
        ∏ i : Fin k, Complex.I * ((nearPhaseForm m q.1 q.2 (v i) : ℝ) : ℂ)) := by
      have hterm : ∀ i : Fin k, Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
          Complex.I * ((nearPhaseForm m q.1 q.2 (v i) : ℝ) : ℂ)) := by
        intro i
        simp_rw [nearPhaseForm_apply]
        have hrb := continuous_radialBridge_ps
        have he : Continuous (energyFactor (d := d) m) :=
          ((continuous_norm).pow 2 |>.add continuous_const).sqrt
        fun_prop
      fun_prop
    exact hfin_cont.mul (continuous_nearKernel_sphere hm f p)
  have hcont_trunc : ∀ {ε : ℝ}, 0 < ε →
      Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ pvTruncated (D σ) ε) := by
    intro ε hε
    let dom : SpaceVec d × ℝ → ℝ := fun w ↦
      (ε⁻¹ * B) *
        ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
          (1 + ‖w.2‖) ^ (-2 : ℝ))
    have h1d : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    have hdom_int : Integrable dom volume := by
      dsimp only [dom]
      exact ((integrable_one_add_norm_rpow_neg (SpaceVec d)).mul_prod h1d).const_mul _
    have hmeas_set : MeasurableSet {w : SpaceVec d × ℝ | ε < |w.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have heq : (fun σ : sphere (0 : TimeVec n) 1 ↦ pvTruncated (D σ) ε) =
        fun σ : sphere (0 : TimeVec n) 1 ↦
          ∫ w : SpaceVec d × ℝ,
            {q : SpaceVec d × ℝ | ε < |q.2|}.indicator
              (fun q : SpaceVec d × ℝ ↦ ((q.2 : ℂ))⁻¹ * D σ q) w := by
      ext σ; rw [pvTruncated_def, integral_indicator hmeas_set]
    rw [heq]
    refine continuous_of_dominated (bound := dom)
      (fun σ ↦ (((Complex.continuous_ofReal.comp
        continuous_snd).measurable.inv.aestronglyMeasurable).mul
        (hprod_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).indicator
        hmeas_set)
      (fun σ ↦ ae_of_all _ fun w ↦ ?_)
      hdom_int
      (ae_of_all _ fun w ↦ ?_)
    · by_cases hw : ε < |w.2|
      · simp only [mem_ofPred_eq, hw, indicator_of_mem, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs]
        have hinv : |w.2|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hw.le
        have hsf0 : schwartzFunctional 0 (d + 3) (D σ) ≤ B :=
          (ciSup_le fun j ↦ ciSup_le fun x ↦
            norm_iteratedFDeriv_le_schwartzFunctional _ (by omega) (d + 3) x).trans (hD_sf σ)
        have hnk : ‖D σ w‖ ≤ B * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) := by
          rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
            Real.rpow_natCast]
          exact (norm_apply_le_schwartzFunctional _ 0 (d + 3) w).trans (by gcongr)
        have hprod : (1 + ‖w.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w.2‖) ^ 2 ≤
            (1 + ‖w‖) ^ (d + 3) := by
          have ha : 1 + ‖w.1‖ ≤ 1 + ‖w‖ := by gcongr; exact le_max_left _ _
          have hb : 1 + ‖w.2‖ ≤ 1 + ‖w‖ := by gcongr; exact le_max_right _ _
          calc (1 + ‖w.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w.2‖) ^ 2
              ≤ (1 + ‖w‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w‖) ^ 2 := by gcongr
            _ = (1 + ‖w‖) ^ (d + 3) := by rw [← pow_add]; congr 1; simp
        have hrpow : (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) ≤
            (1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
              (1 + ‖w.2‖) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity),
            Real.rpow_natCast, Real.rpow_natCast, Real.rpow_two]
          exact hprod
        have hB0 : 0 ≤ B := by positivity
        dsimp only [dom]
        calc |w.2|⁻¹ * ‖D σ w‖
            ≤ ε⁻¹ * (B * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ))) := by gcongr
          _ ≤ ε⁻¹ * (B *
                ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                  (1 + ‖w.2‖) ^ (-2 : ℝ))) := by gcongr
          _ = ε⁻¹ * B *
                ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                  (1 + ‖w.2‖) ^ (-2 : ℝ)) := by ring
      · simp only [mem_ofPred_eq, hw, not_false_eq_true, indicator_of_notMem, norm_zero]
        positivity
    · by_cases hw : ε < |w.2|
      · simp only [mem_ofPred_eq, hw, indicator_of_mem]
        have hDw : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ D σ w) :=
          hprod_cont.comp (f := fun σ : sphere (0 : TimeVec n) 1 ↦ (σ, w))
            (continuous_id.prodMk continuous_const)
        exact continuous_const.mul hDw
      · simp only [mem_ofPred_eq, hw, not_false_eq_true, indicator_of_notMem]
        exact continuous_const
  let C_conv : ℝ := 2 * ∫ x' : SpaceVec d,
    (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))
  have hC_conv : ∀ (F : 𝓢(SpaceVec d × ℝ, ℂ)) {ε : ℝ}, 0 < ε →
      ‖pvTruncated F ε - pvIntegral F‖ ≤
        C_conv * ε * schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 1) F :=
    fun F {_} hε ↦ norm_pvTruncated_sub_pvIntegral_le F hε
  have hunif : TendstoUniformly
      (fun (ε : ℝ) (σ : sphere (0 : TimeVec n) 1) ↦ pvTruncated (D σ) ε)
      (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (D σ))
      (𝓝[>] (0 : ℝ)) := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have hC_conv_nn : 0 ≤ C_conv := by
      dsimp only [C_conv]
      have : 0 ≤ ∫ x' : SpaceVec d,
          (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) :=
        integral_nonneg fun _ ↦ by positivity
      positivity
    have hB_pos : 0 < C_conv * (B + 1) + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hB_pos)] with ε ⟨hε0, _⟩ σ
    rw [dist_eq_norm]
    have h1 := hC_conv (D σ) hε0
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
    have h1_sf : schwartzFunctional 1 (d + 1) (D σ) ≤ B + 1 := by
      refine (ciSup_le fun j ↦ ciSup_le fun x ↦ ?_).trans ((hD_sf σ).trans (by linarith))
      have hpow : (1 + ‖x‖) ^ (d + 1) ≤ (1 + ‖x‖) ^ (d + 3) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega)
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
        (norm_iteratedFDeriv_le_schwartzFunctional (D σ) (Nat.lt_succ_iff.mp j.2) (d + 3) x)
    calc ‖pvIntegral (D σ) - pvTruncated (D σ) ε‖
        = ‖pvTruncated (D σ) ε - pvIntegral (D σ)‖ := norm_sub_rev _ _
      _ ≤ C_conv * ε * schwartzFunctional 1 (d + 1) (D σ) := h1
      _ ≤ C_conv * ε * (B + 1) := by gcongr
      _ ≤ ε * (C_conv * (B + 1) + 1) := by nlinarith
      _ < (δ / (C_conv * (B + 1) + 1)) * (C_conv * (B + 1) + 1) := by gcongr
      _ = δ := div_mul_cancel₀ _ hB_pos.ne'
  exact hunif.continuous (eventually_nhdsWithin_of_forall fun _ hε ↦ hcont_trunc hε).frequently

lemma integral_finset_sum_sphere {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → sphere (0 : TimeVec n) 1 → ℂ)
    (hg : ∀ i ∈ s, Integrable (g i) (unitSphereMeasure n)) :
    (∫ σ : sphere (0 : TimeVec n) 1, ∑ i ∈ s, g i σ ∂(unitSphereMeasure n)) =
      ∑ i ∈ s, ∫ σ : sphere (0 : TimeVec n) 1, g i σ ∂(unitSphereMeasure n) := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (g i) (unitSphereMeasure n)) →
      Integrable (fun σ ↦ ∑ i ∈ t, g i σ) (unitSphereMeasure n) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha iht =>
      intro hgt; simp_rw [Finset.sum_insert ha]
      exact (hgt a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ hgt i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (hint s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma contDiffOn_nat_integral_sphere_pvIntegral {d n : ℕ} (p₀ : SpacetimeVec d n)
    (F : sphere (0 : TimeVec n) 1 → SpacetimeVec d n → 𝓢(SpaceVec d × ℝ, ℂ))
    (DF : ∀ k : ℕ, sphere (0 : TimeVec n) 1 → SpacetimeVec d n → (Fin k → SpacetimeVec d n) →
      𝓢(SpaceVec d × ℝ, ℂ))
    (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hdiff : ∀ (k : ℕ) (σ : sphere (0 : TimeVec n) 1) (q : SpaceVec d × ℝ),
      ContDiff ℝ ∞ (fun x : SpacetimeVec d n ↦ iteratedFDeriv ℝ k (fun y ↦ F σ y q) x))
    (hDF_eq : ∀ (k : ℕ) (σ : sphere (0 : TimeVec n) 1) (p : SpacetimeVec d n)
      (v : Fin k → SpacetimeVec d n) (q : SpaceVec d × ℝ),
      DF k σ p v q = iteratedFDeriv ℝ k (fun y ↦ F σ y q) p v)
    (hbdd : ∀ (k : ℕ) (σ : sphere (0 : TimeVec n) 1) (p : SpacetimeVec d n)
      (v : Fin k → SpacetimeVec d n),
      p ∈ Metric.ball p₀ 1 → schwartzFunctional 1 (d + 3) (DF k σ p v) ≤ B k * ∏ i, ‖v i‖)
    (hcont_σ : ∀ (k : ℕ) (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n),
      Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (DF k σ p v))) :
    ∀ (N : ℕ), ContDiffOn ℝ N
      (fun p : SpacetimeVec d n ↦
        ∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (F σ p) ∂(unitSphereMeasure n))
      (Metric.ball p₀ 1) := by
  let C_pv : ℝ := (2 * ∫ x' : SpaceVec d,
      (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) +
    (∫ x' : SpaceVec d, (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) *
      (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))
  have hC_pv_nn : 0 ≤ C_pv := by
    dsimp only [C_pv]
    have hi1 : 0 ≤ ∫ x' : SpaceVec d,
        (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) :=
      integral_nonneg fun _ ↦ by positivity
    have hi2 : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    positivity
  have mk_hfd : ∀
      (F' : sphere (0 : TimeVec n) 1 → SpacetimeVec d n → 𝓢(SpaceVec d × ℝ, ℂ))
      (DF' : ∀ k : ℕ, sphere (0 : TimeVec n) 1 → SpacetimeVec d n → (Fin k → SpacetimeVec d n) →
        𝓢(SpaceVec d × ℝ, ℂ))
      (B' : ℕ → ℝ), (∀ k, 0 < B' k) →
      (∀ (k : ℕ) (σ : sphere (0 : TimeVec n) 1) (q : SpaceVec d × ℝ),
        ContDiff ℝ ∞ (fun x : SpacetimeVec d n ↦ iteratedFDeriv ℝ k (fun y ↦ F' σ y q) x)) →
      (∀ (k : ℕ) (σ : sphere (0 : TimeVec n) 1) (p : SpacetimeVec d n)
        (v : Fin k → SpacetimeVec d n) (q : SpaceVec d × ℝ),
        DF' k σ p v q = iteratedFDeriv ℝ k (fun y ↦ F' σ y q) p v) →
      (∀ (k : ℕ) (σ : sphere (0 : TimeVec n) 1) (p : SpacetimeVec d n)
        (v : Fin k → SpacetimeVec d n),
        p ∈ Metric.ball p₀ 1 → schwartzFunctional 1 (d + 3) (DF' k σ p v) ≤ B' k * ∏ i, ‖v i‖) →
      ∀ (σ : sphere (0 : TimeVec n) 1) {p : SpacetimeVec d n},
        p ∈ Metric.ball p₀ 1 →
        ∃ L : SpacetimeVec d n →L[ℝ] ℂ,
          HasFDerivAt (fun y : SpacetimeVec d n ↦ pvIntegral (F' σ y)) L p ∧
          ∀ v : SpacetimeVec d n, L v = pvIntegral (DF' 1 σ p ![v]) := by
    intro F' DF' B' hB' hdiff' hDF_eq' hbdd' σ p hp
    have hr : 0 < (1 - dist p p₀) / 2 := by rw [Metric.mem_ball] at hp; linarith
    refine hasFDerivAt_pvIntegral (F' σ)
      (fun lam q ↦ fderiv ℝ (fun x ↦ F' σ x q) lam)
      (fun lam w ↦ DF' 1 σ lam ![w]) (lam₀ := p) hr (hB' 1)
      (fun lam _ q ↦ ?_)
      (fun lam _ w q ↦ by rw [hDF_eq' 1, iteratedFDeriv_one_apply]; rfl)
      (fun lam hlam w ↦ ?_)
    · have h0 := (hdiff' 0 σ q).differentiable (by decide) lam
      have hcurry : (fun x : SpacetimeVec d n ↦ F' σ x q) =
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpacetimeVec d n) ℂ Fin.elim0) ∘
            fun x : SpacetimeVec d n ↦ iteratedFDeriv ℝ 0 (fun y ↦ F' σ y q) x := by
        ext x; simp
      rw [hcurry]
      exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpacetimeVec d n) ℂ
        Fin.elim0).contDiff (n := (1 : WithTop ℕ∞)).differentiable one_ne_zero _).comp
          lam h0).hasFDerivAt
    · have hlam0 : lam ∈ Metric.ball p₀ 1 := by
        rw [Metric.mem_ball] at hp hlam ⊢
        calc dist lam p₀ ≤ dist lam p + dist p p₀ := dist_triangle _ _ _
          _ < (1 - dist p p₀) / 2 + dist p p₀ := by linarith
          _ < 1 := by linarith
      simpa [finrank_euclideanSpace, Fintype.card_fin] using hbdd' 1 σ lam ![w] hlam0
  intro N
  induction N generalizing F DF B with
  | zero =>
      have hfd_σ := mk_hfd F DF B hB hdiff hDF_eq hbdd
      rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from Nat.cast_zero, contDiffOn_zero]
      have hcont_val : ∀ y : SpacetimeVec d n,
          Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (F σ y)) := by
        intro y
        have heq_y : (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (F σ y)) =
            fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (DF 0 σ y Fin.elim0) := by
          ext σ; refine congr_arg pvIntegral ?_; ext q; rw [hDF_eq 0]; simp
        rw [heq_y]; exact hcont_σ 0 y Fin.elim0
      refine continuousOn_of_dominated
        (bound := fun _ : sphere (0 : TimeVec n) 1 ↦ C_pv * B 0)
        (fun p _ ↦ (hcont_val p).aestronglyMeasurable)
        (fun p hp ↦ ae_of_all _ fun σ ↦ ?_)
        (integrable_const _)
        (ae_of_all _ fun σ p hp ↦ ?_)
      · have heq_σ : pvIntegral (F σ p) = pvIntegral (DF 0 σ p Fin.elim0) := by
          refine congr_arg pvIntegral ?_; ext q; rw [hDF_eq 0]; simp
        rw [heq_σ]
        have h1 := hbdd 0 σ p Fin.elim0 hp
        simp only [Fin.prod_univ_zero, mul_one] at h1
        have h1' : schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3)
            (DF 0 σ p Fin.elim0) ≤ B 0 := by
          simpa only [finrank_euclideanSpace, Fintype.card_fin] using h1
        exact (norm_pvIntegral_le (DF 0 σ p Fin.elim0)).trans
          (mul_le_mul_of_nonneg_left h1' hC_pv_nn)
      · obtain ⟨L, hL, _⟩ := hfd_σ σ hp
        exact hL.continuousAt.continuousWithinAt
  | succ N ih =>
      have hfd_σ := mk_hfd F DF B hB hdiff hDF_eq hbdd
      let b := Module.finBasis ℝ (SpacetimeVec d n)
      have hhas : ∀ p ∈ Metric.ball p₀ 1,
          HasFDerivAt
            (fun y : SpacetimeVec d n ↦
              ∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (F σ y) ∂(unitSphereMeasure n))
            (∑ i, (b.coord i).toContinuousLinearMap.smulRight
              (∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (DF 1 σ p ![b i]) ∂(unitSphereMeasure n)))
            p := by
        intro p hp
        let L_int : sphere (0 : TimeVec n) 1 → SpacetimeVec d n →L[ℝ] ℂ := fun σ ↦
          ∑ i, (b.coord i).toContinuousLinearMap.smulRight (pvIntegral (DF 1 σ p ![b i]))
        have hL_eq : ∀ (σ : sphere (0 : TimeVec n) 1) {y : SpacetimeVec d n},
            y ∈ Metric.ball p₀ 1 →
            HasFDerivAt (fun z : SpacetimeVec d n ↦ pvIntegral (F σ z))
              (∑ i, (b.coord i).toContinuousLinearMap.smulRight
                (pvIntegral (DF 1 σ y ![b i]))) y := by
          intro σ y hy
          obtain ⟨L, hL, hLv⟩ := hfd_σ σ hy
          convert hL using 1
          refine ContinuousLinearMap.ext fun v ↦ ?_
          rw [FunLike.coe_sum]
          simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
            LinearMap.coe_toContinuousLinearMap', b.coord_apply]
          calc ∑ i, b.repr v i • pvIntegral (DF 1 σ y ![b i])
              = ∑ i, b.repr v i • L (b i) :=
                  Finset.sum_congr rfl fun i _ ↦ by rw [← hLv (b i)]
            _ = ∑ i, L (b.repr v i • b i) :=
                  Finset.sum_congr rfl fun i _ ↦ (map_smul L _ _).symm
            _ = L (∑ i, b.repr v i • b i) := (map_sum L _ _).symm
            _ = L v := by rw [b.sum_repr v]
        have hcont_fd : Continuous L_int := by
          dsimp only [L_int]
          have hterm : ∀ i, Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
              (b.coord i).toContinuousLinearMap.smulRight (pvIntegral (DF 1 σ p ![b i]))) :=
            fun i ↦ (ContinuousLinearMap.smulRightL ℝ (SpacetimeVec d n) ℂ
              (b.coord i).toContinuousLinearMap).continuous.comp (hcont_σ 1 p ![b i])
          fun_prop
        have hcont_val : ∀ y : SpacetimeVec d n,
            Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (F σ y)) := by
          intro y
          have heq_y : (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (F σ y)) =
              fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (DF 0 σ y Fin.elim0) := by
            ext σ; refine congr_arg pvIntegral ?_; ext q; rw [hDF_eq 0]; simp
          rw [heq_y]; exact hcont_σ 0 y Fin.elim0
        have hparam : HasFDerivAt
            (fun y : SpacetimeVec d n ↦
              ∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (F σ y) ∂(unitSphereMeasure n))
            (∫ σ : sphere (0 : TimeVec n) 1, L_int σ ∂(unitSphereMeasure n)) p :=
          hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := unitSphereMeasure n)
            (s := Metric.ball p₀ 1) (x₀ := p)
            (F := fun (y : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) ↦ pvIntegral (F σ y))
            (F' := fun (y : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) ↦
              ∑ i, (b.coord i).toContinuousLinearMap.smulRight (pvIntegral (DF 1 σ y ![b i])))
            (bound := fun _ : sphere (0 : TimeVec n) 1 ↦ C_pv * B 1)
            (Metric.isOpen_ball.mem_nhds hp)
            (Eventually.of_forall fun y ↦ (hcont_val y).aestronglyMeasurable)
            ((hcont_val p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            hcont_fd.aestronglyMeasurable
            (ae_of_all _ fun σ y hy ↦ ?_)
            (integrable_const _)
            (ae_of_all _ fun σ y hy ↦ hL_eq σ hy)
        · convert hparam using 1
          refine ContinuousLinearMap.ext fun v ↦ ?_
          have hint_fd : Integrable
              (fun σ : sphere (0 : TimeVec n) 1 ↦
                ∑ i, (b.coord i).toContinuousLinearMap.smulRight
                  (pvIntegral (DF 1 σ p ![b i])))
              (unitSphereMeasure n) :=
            hcont_fd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [ContinuousLinearMap.integral_apply hint_fd v]
          simp_rw [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
            LinearMap.coe_toContinuousLinearMap']
          have hint_v : ∀ i, Integrable
              (fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (DF 1 σ p ![b i]))
              (unitSphereMeasure n) := fun i ↦
            (hcont_σ 1 p ![b i]).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          exact (Finset.sum_congr rfl fun i _ ↦ (integral_smul _ _).symm).trans
            (integral_finset_sum_sphere Finset.univ
              (fun i σ ↦ (b.coord i v) • pvIntegral (DF 1 σ p ![b i]))
              fun i _ ↦ (hint_v i).smul (b.coord i v)).symm
        · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pv_nn (hB 1).le) fun v ↦ ?_
          have hsum_eq : (∑ i, (b.coord i).toContinuousLinearMap.smulRight
              (pvIntegral (DF 1 σ y ![b i]))) v = pvIntegral (DF 1 σ y ![v]) := by
            obtain ⟨L, _, hLv⟩ := hfd_σ σ hy
            rw [← hLv, FunLike.coe_sum]
            simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
              LinearMap.coe_toContinuousLinearMap', b.coord_apply]
            calc ∑ i, b.repr v i • pvIntegral (DF 1 σ y ![b i])
                = ∑ i, b.repr v i • L (b i) :=
                    Finset.sum_congr rfl fun i _ ↦ by rw [← hLv (b i)]
              _ = ∑ i, L (b.repr v i • b i) :=
                    Finset.sum_congr rfl fun i _ ↦ (map_smul L _ _).symm
              _ = L (∑ i, b.repr v i • b i) := (map_sum L _ _).symm
              _ = L v := by rw [b.sum_repr v]
          rw [hsum_eq]
          have h1 := hbdd 1 σ y ![v] hy
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h1
          have h1' : schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3)
              (DF 1 σ y ![v]) ≤ B 1 * ‖v‖ := by
            simpa only [finrank_euclideanSpace, Fintype.card_fin] using h1
          exact (norm_pvIntegral_le (DF 1 σ y ![v])).trans (by
            calc C_pv * schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3) (DF 1 σ y ![v])
                ≤ C_pv * (B 1 * ‖v‖) := mul_le_mul_of_nonneg_left h1' hC_pv_nn
              _ = (C_pv * B 1) * ‖v‖ := by ring)
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
      refine ⟨fun p hp ↦ (hhas p hp).differentiableAt.differentiableWithinAt,
        fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
      have hfderiv_congr : EqOn
          (fderiv ℝ
            (fun y : SpacetimeVec d n ↦
              ∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (F σ y) ∂(unitSphereMeasure n)))
          (fun p : SpacetimeVec d n ↦
            ∑ i, (b.coord i).toContinuousLinearMap.smulRight
              (∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (DF 1 σ p ![b i]) ∂(unitSphereMeasure n)))
          (Metric.ball p₀ 1) :=
        fun p hp ↦ (hhas p hp).fderiv
      refine ContDiffOn.congr ?_ hfderiv_congr
      refine ContDiffOn.sum fun i _ ↦ ?_
      refine (ContinuousLinearMap.smulRightL ℝ (SpacetimeVec d n) ℂ
        (b.coord i).toContinuousLinearMap).contDiff.comp_contDiffOn ?_
      refine ih
        (fun σ p ↦ DF 1 σ p ![b i])
        (fun k σ p v ↦ DF (k + 1) σ p (Fin.snoc v (b i)))
        (fun k ↦ B (k + 1) * (‖b i‖ + 1))
        (fun k ↦ by have := hB (k + 1); positivity)
        (fun k σ q ↦ ?_)
        (fun k σ p v q ↦ ?_)
        (fun k σ p v hp ↦ ?_)
        (fun k p v ↦ hcont_σ (k + 1) p (Fin.snoc v (b i)))
      · let evalBi :=
          (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
            (fun _ : Fin k ↦ SpacetimeVec d n) (SpacetimeVec d n →L[ℝ] ℂ) ℂ
            (ContinuousLinearMap.apply ℝ ℂ (b i))).comp
          (continuousMultilinearCurryRightEquiv' ℝ k
            (SpacetimeVec d n) ℂ).toLinearIsometry.toContinuousLinearMap
        have h0_fn : ContDiff ℝ ∞ (fun y : SpacetimeVec d n ↦ F σ y q) := by
          have hcurry : (fun x : SpacetimeVec d n ↦ F σ x q) =
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpacetimeVec d n) ℂ Fin.elim0) ∘
                fun x : SpacetimeVec d n ↦ iteratedFDeriv ℝ 0 (fun y ↦ F σ y q) x := by
            ext x; simp
          rw [hcurry]
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpacetimeVec d n) ℂ
            Fin.elim0).contDiff.comp (hdiff 0 σ q)
        have heq_fn : (fun x : SpacetimeVec d n ↦
            iteratedFDeriv ℝ k (fun y ↦ DF 1 σ y ![b i] q) x) =
            fun x : SpacetimeVec d n ↦ evalBi (iteratedFDeriv ℝ (k + 1) (fun y ↦ F σ y q) x) := by
          ext x v
          have hfn_eq : (fun y ↦ DF 1 σ y ![b i] q) =
              (ContinuousLinearMap.apply ℝ ℂ (b i)) ∘ fderiv ℝ (fun z ↦ F σ z q) := by
            ext y; rw [hDF_eq 1, iteratedFDeriv_one_apply]; rfl
          have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ (fun z ↦ F σ z q)) :=
            h0_fn.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
          rw [hfn_eq, (ContinuousLinearMap.apply ℝ ℂ (b i)).iteratedFDeriv_comp_left
            hfd_cd.contDiffAt (by simp)]
          have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := fun y ↦ F σ y q) (x := x)
            (Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v (b i))
          rw [Fin.snoc_last, Fin.init_snoc] at hsucc
          exact hsucc.symm
        rw [heq_fn]
        exact evalBi.contDiff.comp (hdiff (k + 1) σ q)
      · have h0_fn : ContDiff ℝ ∞ (fun y : SpacetimeVec d n ↦ F σ y q) := by
          have hcurry : (fun x : SpacetimeVec d n ↦ F σ x q) =
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpacetimeVec d n) ℂ Fin.elim0) ∘
                fun x : SpacetimeVec d n ↦ iteratedFDeriv ℝ 0 (fun y ↦ F σ y q) x := by
            ext x; simp
          rw [hcurry]
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpacetimeVec d n) ℂ
            Fin.elim0).contDiff.comp (hdiff 0 σ q)
        have hfn_eq : (fun y ↦ DF 1 σ y ![b i] q) =
            (ContinuousLinearMap.apply ℝ ℂ (b i)) ∘ fderiv ℝ (fun z ↦ F σ z q) := by
          ext y; rw [hDF_eq 1, iteratedFDeriv_one_apply]; rfl
        have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ (fun z ↦ F σ z q)) :=
          h0_fn.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
        have h1 := hDF_eq (k + 1) σ p
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v (b i)) q
        rw [h1, iteratedFDeriv_succ_apply_right, hfn_eq,
          (ContinuousLinearMap.apply ℝ ℂ (b i)).iteratedFDeriv_comp_left
            hfd_cd.contDiffAt (by simp)]
        simp [Fin.snoc_last, Fin.init_snoc]
      · have hsnoc : (∏ j : Fin (k + 1),
            ‖Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v (b i) j‖) =
            (∏ j : Fin k, ‖v j‖) * ‖b i‖ := by
          let w : Fin (k + 1) → SpacetimeVec d n :=
            Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v (b i)
          change (∏ j : Fin (k + 1), ‖w j‖) = (∏ j : Fin k, ‖v j‖) * ‖b i‖
          rw [Fin.prod_univ_castSucc]
          simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
        have hbd := hbdd (k + 1) σ p (Fin.snoc v (b i)) hp
        rw [hsnoc] at hbd
        have := hB (k + 1)
        have hprod : 0 ≤ ∏ j : Fin k, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        exact hbd.trans (by
          calc B (k + 1) * ((∏ j : Fin k, ‖v j‖) * ‖b i‖)
              ≤ B (k + 1) * ((∏ j : Fin k, ‖v j‖) * (‖b i‖ + 1)) := by gcongr; linarith
            _ = (B (k + 1) * (‖b i‖ + 1)) * ∏ j : Fin k, ‖v j‖ := by ring)

private lemma nearKernel_contDiff_param {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (q : SpaceVec d × ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (fun x : SpacetimeVec d n ↦
      iteratedFDeriv ℝ k (fun y ↦ nearKernelSchwartz hm f y σ q) x) := by
  have hfun : (fun y : SpacetimeVec d n ↦ nearKernelSchwartz hm f y σ q) =
      fun y : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ)) *
          nearCoeffSchwartz hm f σ q := by
    ext y; exact nearKernelSchwartz_apply hm f y σ q
  rw [hfun]
  have hbase : ContDiff ℝ ∞ (fun y : SpacetimeVec d n ↦
      Complex.exp (Complex.I * ((nearPhaseForm m σ q y : ℝ) : ℂ)) *
        nearCoeffSchwartz hm f σ q) :=
    (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (nearPhaseForm m σ q).contDiff))).mul
      contDiff_const
  exact hbase.iteratedFDeriv_right (by simp : (∞ : WithTop ℕ∞) + k ≤ ∞)

/-- Smoothness (`ContDiff ℝ ∞`) of the near-shell principal-value contribution. -/
theorem contDiff_particularNear {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) : ContDiff ℝ ∞ (particularNear hm f) := by
  rw [contDiff_iff_contDiffAt]; intro p₀
  have hcd_on : ContDiffOn ℝ ∞ (particularNear hm f) (Metric.ball p₀ 1) := by
    rw [contDiffOn_infty]
    intro N
    classical
    choose C hC_pos hC using fun k ↦ schwartzFunctional_nearKernelDeriv_le hm f k (d + 3)
    refine contDiffOn_nat_integral_sphere_pvIntegral p₀
      (fun σ p ↦ nearKernelSchwartz hm f p σ)
      (fun k σ p v ↦ nearKernelDerivSchwartz hm f σ k p v)
      (fun k ↦ C k * (2 + ‖p₀‖))
      (fun k ↦ by have := hC_pos k; positivity)
      (fun k σ q ↦ nearKernel_contDiff_param hm f σ q k)
      (fun k σ p v q ↦ (iteratedFDeriv_nearKernelSchwartz hm f σ k p v q).symm)
      (fun k σ p v hp ↦ ?_)
      (fun k p v ↦ continuous_pvIntegral_nearKernelDeriv hm f k p v)
      N
    have hp_le : 1 + ‖p‖ ≤ 2 + ‖p₀‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have htri := norm_le_insert' p p₀
      linarith
    have hprod : 0 ≤ ∏ i : Fin k, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hCk := hC_pos k
    exact (hC k p v σ).trans (by
      calc C k * (1 + ‖p‖) * ∏ i : Fin k, ‖v i‖
          ≤ C k * (2 + ‖p₀‖) * ∏ i : Fin k, ‖v i‖ := by gcongr
        _ = (C k * (2 + ‖p₀‖)) * ∏ i : Fin k, ‖v i‖ := by ring)
  exact hcd_on.contDiffAt (Metric.ball_mem_nhds p₀ zero_lt_one)

/-- Smoothness (`ContDiff ℝ ∞`) of the particular inhomogeneous solution $u^f$. -/
theorem contDiff_particularSolution {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) : ContDiff ℝ ∞ (particularSolution m f) := by
  rw [show particularSolution m f = _ from funext (particularSolution_eq_far_add_near hn hm f)]
  exact contDiff_const.mul ((contDiff_particularFar hm f).add (contDiff_particularNear hm f))

section ParticularSolutionPDE

private lemma hasFDerivAt_nearKernelDerivSchwartz_aux {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (k : ℕ)
    (v : Fin k → SpacetimeVec d n) (p : SpacetimeVec d n) (q : SpaceVec d × ℝ) :
    DifferentiableAt ℝ (fun x ↦ nearKernelDerivSchwartz hm f σ k x v q) p ∧
      ∀ w : SpacetimeVec d n,
        fderiv ℝ (fun x ↦ nearKernelDerivSchwartz hm f σ k x v q) p w =
          nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v w) q := by
  let c : ℂ :=
    (∏ i : Fin k, Complex.I * ((nearPhaseForm m σ q (v i) : ℝ) : ℂ)) *
      nearCoeffSchwartz hm f σ q
  have hfn : (fun x ↦ nearKernelDerivSchwartz hm f σ k x v q) =
      fun x ↦ c * Complex.exp (Complex.I * ((nearPhaseForm m σ q x : ℝ) : ℂ)) := by
    ext x
    rw [nearKernelDerivSchwartz_apply]
    dsimp only [c]
    ring
  have hphase : HasFDerivAt
      (fun x : SpacetimeVec d n ↦ Complex.I * ((nearPhaseForm m σ q x : ℝ) : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (nearPhaseForm m σ q))) p := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp p
      (nearPhaseForm m σ q).hasFDerivAt).const_smul Complex.I
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  have hexp : HasFDerivAt
      (fun x ↦ c * Complex.exp (Complex.I * ((nearPhaseForm m σ q x : ℝ) : ℂ)))
      (c • (Complex.exp (Complex.I * ((nearPhaseForm m σ q p : ℝ) : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (nearPhaseForm m σ q))))) p :=
    hphase.cexp.const_mul c
  rw [hfn]
  refine ⟨hexp.differentiableAt, fun w ↦ ?_⟩
  rw [hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [nearKernelDerivSchwartz_apply, Fin.prod_univ_castSucc]
  simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma pvIntegral_nearKernelDeriv_snoc_linear {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (k : ℕ)
    (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n) (w : SpacetimeVec d n) :
    pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v w)) =
      let b := Module.finBasis ℝ (SpacetimeVec d n)
      ∑ i, ((b.repr w i : ℂ) *
        pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i)))) := by
  obtain ⟨C, _, hC⟩ := schwartzFunctional_nearKernelDeriv_le hm f (k + 1) (d + 3)
  let B : ℝ := C * (2 + ‖p‖) * ∏ j : Fin k, ‖v j‖ + 1
  have hfd := hasFDerivAt_pvIntegral
    (fun z ↦ nearKernelDerivSchwartz hm f σ k z v)
    (fun lam q ↦ fderiv ℝ (fun x ↦ nearKernelDerivSchwartz hm f σ k x v q) lam)
    (fun lam u ↦ nearKernelDerivSchwartz hm f σ (k + 1) lam (Fin.snoc v u))
    (lam₀ := p) zero_lt_one (by positivity : 0 < B)
    (fun lam _ q ↦ (hasFDerivAt_nearKernelDerivSchwartz_aux hm f σ k v lam q).1.hasFDerivAt)
    (fun lam _ u q ↦
      ((hasFDerivAt_nearKernelDerivSchwartz_aux hm f σ k v lam q).2 u).symm)
    (fun lam hlam u ↦ ?_)
  · obtain ⟨L, _, hLv⟩ := hfd
    rw [← hLv]
    let b := Module.finBasis ℝ (SpacetimeVec d n)
    calc L w = L (∑ i, b.repr w i • b i) := by rw [b.sum_repr w]
      _ = ∑ i, L (b.repr w i • b i) := map_sum L _ _
      _ = ∑ i, b.repr w i • L (b i) := Finset.sum_congr rfl fun i _ ↦ map_smul L _ _
      _ = ∑ i, ((b.repr w i : ℂ) *
            pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i)))) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hLv (b i), Complex.real_smul]
  · have hlam_le : 1 + ‖lam‖ ≤ 2 + ‖p‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hlam
      have htri := norm_le_insert' lam p
      linarith
    have hsnoc :
        (∏ j : Fin (k + 1),
          ‖Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v u j‖) =
          (∏ j : Fin k, ‖v j‖) * ‖u‖ := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    have h1 := hC lam (Fin.snoc v u) σ
    rw [hsnoc] at h1
    have hv_nn : 0 ≤ ∏ j : Fin k, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
    calc schwartzFunctional 1 (d + 3) (nearKernelDerivSchwartz hm f σ (k + 1) lam (Fin.snoc v u))
        ≤ C * (1 + ‖lam‖) * ((∏ j : Fin k, ‖v j‖) * ‖u‖) := h1
      _ ≤ C * (2 + ‖p‖) * ((∏ j : Fin k, ‖v j‖) * ‖u‖) := by gcongr
      _ ≤ B * ‖u‖ := by dsimp only [B]; nlinarith

private lemma hasFDerivAt_particularNear_slice {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (k : ℕ) (v : Fin k → SpacetimeVec d n)
    (p : SpacetimeVec d n) :
    HasFDerivAt
      (fun y : SpacetimeVec d n ↦
        ∫ σ : sphere (0 : TimeVec n) 1,
          pvIntegral (nearKernelDerivSchwartz hm f σ k y v) ∂(unitSphereMeasure n))
      (let b := Module.finBasis ℝ (SpacetimeVec d n)
       ∑ i, (b.coord i).toContinuousLinearMap.smulRight
         (∫ σ : sphere (0 : TimeVec n) 1,
           pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i)))
             ∂(unitSphereMeasure n)))
      p := by
  obtain ⟨C, _, hC⟩ := schwartzFunctional_nearKernelDeriv_le hm f (k + 1) (d + 3)
  let C_pv : ℝ := (2 * ∫ x' : SpaceVec d,
      (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) +
    (∫ x' : SpaceVec d, (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) *
      (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))
  have hC_pv_nn : 0 ≤ C_pv := by
    dsimp only [C_pv]
    have hi1 : 0 ≤ ∫ x' : SpaceVec d,
        (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) :=
      integral_nonneg fun _ ↦ by positivity
    have hi2 : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    positivity
  let B : ℝ := C * (2 + ‖p‖) * ∏ j : Fin k, ‖v j‖ + 1
  have hB_pos : 0 < B := by positivity
  have hfd_σ : ∀ (σ : sphere (0 : TimeVec n) 1) {y : SpacetimeVec d n},
      y ∈ Metric.ball p 1 →
      HasFDerivAt (fun z : SpacetimeVec d n ↦ pvIntegral (nearKernelDerivSchwartz hm f σ k z v))
        (let b := Module.finBasis ℝ (SpacetimeVec d n)
         ∑ i, (b.coord i).toContinuousLinearMap.smulRight
           (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v (b i))))) y := by
    intro σ y hy
    have hr : 0 < (1 - dist y p) / 2 := by rw [Metric.mem_ball] at hy; linarith
    have hfd := hasFDerivAt_pvIntegral (fun z ↦ nearKernelDerivSchwartz hm f σ k z v)
      (fun lam q ↦ fderiv ℝ (fun x ↦ nearKernelDerivSchwartz hm f σ k x v q) lam)
      (fun lam w ↦ nearKernelDerivSchwartz hm f σ (k + 1) lam (Fin.snoc v w))
      (lam₀ := y) hr hB_pos
      (fun lam _ q ↦ (hasFDerivAt_nearKernelDerivSchwartz_aux hm f σ k v lam q).1.hasFDerivAt)
      (fun lam _ w q ↦
        ((hasFDerivAt_nearKernelDerivSchwartz_aux hm f σ k v lam q).2 w).symm)
      (fun lam hlam w ↦ ?_)
    · obtain ⟨L, hL, hLv⟩ := hfd
      convert hL using 1
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [FunLike.coe_sum]
      simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
      let b := Module.finBasis ℝ (SpacetimeVec d n)
      calc ∑ i, b.repr w i •
            pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v (b i)))
          = ∑ i, b.repr w i • L (b i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← hLv (b i)]
        _ = ∑ i, L (b.repr w i • b i) :=
              Finset.sum_congr rfl fun i _ ↦ (map_smul L _ _).symm
        _ = L (∑ i, b.repr w i • b i) := (map_sum L _ _).symm
        _ = L w := by rw [b.sum_repr w]
    · have hlam0 : lam ∈ Metric.ball p 1 := by
        rw [Metric.mem_ball] at hy hlam ⊢
        calc dist lam p ≤ dist lam y + dist y p := dist_triangle _ _ _
          _ < (1 - dist y p) / 2 + dist y p := by linarith
          _ < 1 := by linarith
      have hlam_le : 1 + ‖lam‖ ≤ 2 + ‖p‖ := by
        rw [Metric.mem_ball, dist_eq_norm] at hlam0
        have htri := norm_le_insert' lam p
        linarith
      have hsnoc :
          (∏ j : Fin (k + 1),
            ‖Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v w j‖) =
            (∏ j : Fin k, ‖v j‖) * ‖w‖ := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      have h1 := hC lam (Fin.snoc v w) σ
      rw [hsnoc] at h1
      have hv_nn : 0 ≤ ∏ j : Fin k, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
      calc schwartzFunctional 1 (d + 3) (nearKernelDerivSchwartz hm f σ (k + 1) lam (Fin.snoc v w))
          ≤ C * (1 + ‖lam‖) * ((∏ j : Fin k, ‖v j‖) * ‖w‖) := h1
        _ ≤ C * (2 + ‖p‖) * ((∏ j : Fin k, ‖v j‖) * ‖w‖) := by gcongr
        _ ≤ B * ‖w‖ := by dsimp only [B]; nlinarith
  let b := Module.finBasis ℝ (SpacetimeVec d n)
  have hcont_fd : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight
        (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i))))) := by
    have hterm : ∀ i, Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
        (b.coord i).toContinuousLinearMap.smulRight
          (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i))))) :=
      fun i ↦ (ContinuousLinearMap.smulRightL ℝ (SpacetimeVec d n) ℂ
        (b.coord i).toContinuousLinearMap).continuous.comp
        (continuous_pvIntegral_nearKernelDeriv hm f (k + 1) p (Fin.snoc v (b i)))
    fun_prop
  have hparam : HasFDerivAt
      (fun y : SpacetimeVec d n ↦
        ∫ σ : sphere (0 : TimeVec n) 1,
          pvIntegral (nearKernelDerivSchwartz hm f σ k y v) ∂(unitSphereMeasure n))
      (∫ σ : sphere (0 : TimeVec n) 1,
        ∑ i, (b.coord i).toContinuousLinearMap.smulRight
          (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i))))
        ∂(unitSphereMeasure n)) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := unitSphereMeasure n)
      (s := Metric.ball p 1) (x₀ := p)
      (F := fun (y : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) ↦
        pvIntegral (nearKernelDerivSchwartz hm f σ k y v))
      (F' := fun (y : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) ↦
        ∑ i, (b.coord i).toContinuousLinearMap.smulRight
          (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v (b i)))))
      (bound := fun _ : sphere (0 : TimeVec n) 1 ↦ C_pv * B)
      (Metric.ball_mem_nhds p zero_lt_one)
      (Eventually.of_forall fun y ↦
        (continuous_pvIntegral_nearKernelDeriv hm f k y v).aestronglyMeasurable)
      ((continuous_pvIntegral_nearKernelDeriv hm f k p v).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hcont_fd.aestronglyMeasurable
      (ae_of_all _ fun σ y hy ↦ ?_)
      (integrable_const _)
      (ae_of_all _ fun σ y hy ↦ hfd_σ σ hy)
  · convert hparam using 1
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hint_fd : Integrable
        (fun σ : sphere (0 : TimeVec n) 1 ↦
          ∑ i, (b.coord i).toContinuousLinearMap.smulRight
            (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i)))))
        (unitSphereMeasure n) :=
      hcont_fd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hint_fd w]
    simp_rw [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap']
    have hint_v : ∀ i, Integrable
        (fun σ : sphere (0 : TimeVec n) 1 ↦
          pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i))))
        (unitSphereMeasure n) := fun i ↦
      (continuous_pvIntegral_nearKernelDeriv hm f (k + 1) p
        (Fin.snoc v (b i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (Finset.sum_congr rfl fun i _ ↦ (integral_smul _ _).symm).trans
      (integral_finset_sum_sphere Finset.univ
        (fun i σ ↦ (b.coord i w) •
          pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p (Fin.snoc v (b i))))
        fun i _ ↦ (hint_v i).smul (b.coord i w)).symm
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pv_nn hB_pos.le) fun w ↦ ?_
    have hsum_eq : (∑ i, (b.coord i).toContinuousLinearMap.smulRight
        (pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v (b i))))) w =
        pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w)) := by
      rw [FunLike.coe_sum, pvIntegral_nearKernelDeriv_snoc_linear hm f σ k y v w]
      simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Complex.real_smul]
      dsimp only [b]
    rw [hsum_eq]
    have hy_le : 1 + ‖y‖ ≤ 2 + ‖p‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have htri := norm_le_insert' y p
      linarith
    have hsnoc :
        (∏ j : Fin (k + 1),
          ‖Fin.snoc (α := fun _ : Fin (k + 1) ↦ SpacetimeVec d n) v w j‖) =
          (∏ j : Fin k, ‖v j‖) * ‖w‖ := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h1 := hC y (Fin.snoc v w) σ
    rw [hsnoc] at h1
    have hv_nn : 0 ≤ ∏ j : Fin k, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    have hsf_le : schwartzFunctional 1 (d + 3)
        (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w)) ≤ B * ‖w‖ := by
      have h1' : schwartzFunctional 1 (d + 3)
          (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w)) ≤
          C * (1 + ‖y‖) * ((∏ j : Fin k, ‖v j‖) * ‖w‖) := by
        simpa only [finrank_euclideanSpace, Fintype.card_fin] using h1
      calc schwartzFunctional 1 (d + 3)
            (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w))
          ≤ C * (1 + ‖y‖) * ((∏ j : Fin k, ‖v j‖) * ‖w‖) := h1'
        _ ≤ C * (2 + ‖p‖) * ((∏ j : Fin k, ‖v j‖) * ‖w‖) := by gcongr
        _ ≤ B * ‖w‖ := by dsimp only [B]; nlinarith
    have hsf_le' : schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3)
        (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w)) ≤ B * ‖w‖ := by
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using hsf_le
    have hpv := norm_pvIntegral_le (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w))
    exact hpv.trans (by
      calc C_pv * schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3)
              (nearKernelDerivSchwartz hm f σ (k + 1) y (Fin.snoc v w))
          ≤ C_pv * (B * ‖w‖) := mul_le_mul_of_nonneg_left hsf_le' hC_pv_nn
        _ = (C_pv * B) * ‖w‖ := by ring)

lemma iteratedFDeriv_particularNear {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) :
    ∀ (k : ℕ) (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n),
      iteratedFDeriv ℝ k (particularNear hm f) p v =
        ∫ σ : sphere (0 : TimeVec n) 1,
          pvIntegral (nearKernelDerivSchwartz hm f σ k p v) ∂(unitSphereMeasure n)
  | 0, p, _ => by
      simp only [iteratedFDeriv_zero_apply]
      dsimp only [particularNear]
      refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
      refine congr_arg pvIntegral ?_; ext q; rw [← iteratedFDeriv_nearKernelSchwartz hm]; simp
  | k + 1, p, v => by
      have hcd := contDiff_particularNear hm f
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k (particularNear hm f)) p :=
        ((hcd.iteratedFDeriv_right (by simp : (1 : WithTop ℕ∞) + k ≤ ∞)).differentiable
          one_ne_zero p)
      rw [hdiff_k.iteratedFDeriv_succ_apply_left']
      have hslice : (fun y : SpacetimeVec d n ↦
          iteratedFDeriv ℝ k (particularNear hm f) y (Fin.tail v)) =
          fun y : SpacetimeVec d n ↦
            ∫ σ : sphere (0 : TimeVec n) 1,
              pvIntegral (nearKernelDerivSchwartz hm f σ k y (Fin.tail v))
                ∂(unitSphereMeasure n) := by
        ext y; exact iteratedFDeriv_particularNear hm f k y (Fin.tail v)
      rw [hslice, (hasFDerivAt_particularNear_slice hm f k (Fin.tail v) p).fderiv, FunLike.coe_sum]
      simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Complex.real_smul]
      let b := Module.finBasis ℝ (SpacetimeVec d n)
      have hint_v : ∀ i, Integrable
          (fun σ : sphere (0 : TimeVec n) 1 ↦
            pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p
              (Fin.snoc (Fin.tail v) (b i))))
          (unitSphereMeasure n) := fun i ↦
        (continuous_pvIntegral_nearKernelDeriv hm f (k + 1) p
          (Fin.snoc (Fin.tail v) (b i))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsum_eq : (∑ c, ((b.repr (v 0) c : ℂ) *
            ∫ σ : sphere (0 : TimeVec n) 1,
              pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p
                (Fin.snoc (Fin.tail v) (b c))) ∂(unitSphereMeasure n))) =
          ∫ σ : sphere (0 : TimeVec n) 1,
            ∑ c, ((b.repr (v 0) c : ℂ) *
              pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p
                (Fin.snoc (Fin.tail v) (b c)))) ∂(unitSphereMeasure n) := by
        simp_rw [← integral_const_mul]
        exact (integral_finset_sum_sphere Finset.univ _ fun i _ ↦ (hint_v i).const_mul _).symm
      change (∑ c, ((b.repr (v 0) c : ℂ) *
            ∫ σ : sphere (0 : TimeVec n) 1,
              pvIntegral (nearKernelDerivSchwartz hm f σ (k + 1) p
                (Fin.snoc (Fin.tail v) (b c))) ∂(unitSphereMeasure n))) = _
      rw [hsum_eq]
      refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
      dsimp only
      rw [← pvIntegral_nearKernelDeriv_snoc_linear hm f σ k p (Fin.tail v) (v 0)]
      refine congr_arg pvIntegral ?_
      ext q
      rw [nearKernelDerivSchwartz_apply, nearKernelDerivSchwartz_apply]
      congr 2
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.tail]
      ring

end ParticularSolutionPDE

end ParticularSolutionSmoothness

end Papers.arxiv_2210_17413
