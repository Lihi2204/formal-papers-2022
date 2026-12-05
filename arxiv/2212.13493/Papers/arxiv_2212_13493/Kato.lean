module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.KatoApprox

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Kato-Type Positive Extension for $\varphi$-Laplacian Supersolutions

Formalization of Lemma 3.2 (`\label{l3.2}`, `main.tex:1062-1305`) from Section 3 of
A. A. Kon'kov's *On Blow-up Conditions for Solutions of Differential Inequalities with
$\varphi$-Laplacian* (`arXiv:2212.13493`):

* `Papers.«arxiv-2212.13493».lemma_3_2`: Kato-type positive extension of a weak supersolution
  of $\mathcal{L}_\varphi u \ge a(x)$ in $\omega$ with $u \le 0$ on $\partial\omega$ to
  $\mathcal{L}_\varphi \tilde{u} \ge \tilde{a}(x)$ in $\mathbb{R}^n$.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2212_13493

open TauCeti

public section

noncomputable section KatoExtension

variable {n : ℕ}
private noncomputable def katoEps (m : ℕ) : ℝ := ((m + 1 : ℝ))⁻¹

private theorem katoEps_pos (m : ℕ) : 0 < katoEps m := by dsimp [katoEps]; positivity

private noncomputable def katoZeta (m : ℕ) (t : ℝ) : ℝ := smoothStep (t / katoEps m)

private theorem contDiff_katoZeta (m : ℕ) : ContDiff ℝ 1 (katoZeta m) :=
  (contDiff_smoothStep.of_le (by simp)).comp (by fun_prop)

private theorem katoZeta_nonneg (m : ℕ) (t : ℝ) : 0 ≤ katoZeta m t :=
  smoothStep_nonneg _

private theorem katoZeta_le_one (m : ℕ) (t : ℝ) : katoZeta m t ≤ 1 :=
  smoothStep_le_one _

private theorem katoZeta_zero (m : ℕ) : katoZeta m 0 = 0 := by
  dsimp [katoZeta]; rw [zero_div]; exact smoothStep_of_le (by norm_num)

private theorem katoZeta_of_nonpos (m : ℕ) {t : ℝ} (ht : t ≤ 0) : katoZeta m t = 0 :=
  smoothStep_of_le ((div_nonpos_of_nonpos_of_nonneg ht (katoEps_pos m).le).trans (by norm_num))

private theorem deriv_katoZeta (m : ℕ) (t : ℝ) :
    deriv (katoZeta m) t = deriv smoothStep (t / katoEps m) * (katoEps m)⁻¹ := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s / katoEps m) (1 / katoEps m) t :=
    (hasDerivAt_id t).div_const (katoEps m)
  have hd2 : HasDerivAt smoothStep (deriv smoothStep (t / katoEps m)) (t / katoEps m) :=
    ((contDiff_smoothStep.differentiable (by simp)).differentiableAt).hasDerivAt
  have hd : HasDerivAt (smoothStep ∘ fun s : ℝ ↦ s / katoEps m)
      (deriv smoothStep (t / katoEps m) * (1 / katoEps m)) t :=
    HasDerivAt.comp t hd2 hd1
  change deriv (smoothStep ∘ fun s : ℝ ↦ s / katoEps m) t = _
  rw [hd.deriv, one_div]

private theorem deriv_katoZeta_nonneg (m : ℕ) (t : ℝ) : 0 ≤ deriv (katoZeta m) t := by
  rw [deriv_katoZeta]
  exact mul_nonneg (deriv_smoothStep_nonneg _) (inv_nonneg.mpr (katoEps_pos m).le)

private theorem deriv_katoZeta_of_nonpos (m : ℕ) {t : ℝ} (ht : t ≤ 0) :
    deriv (katoZeta m) t = 0 := by
  have hlt : t / katoEps m < 1 / 4 :=
    (div_nonpos_of_nonpos_of_nonneg ht (katoEps_pos m).le).trans_lt (by norm_num)
  have h0 : deriv smoothStep (t / katoEps m) = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact smoothStep_of_le hs.le
  rw [deriv_katoZeta, h0, zero_mul]

private noncomputable def katoZetaBound (m : ℕ) : ℝ≥0 :=
  exists_bound_deriv_smoothStep.choose * (katoEps m)⁻¹.toNNReal

private theorem deriv_katoZeta_nnnorm_le (m : ℕ) (t : ℝ) :
    ‖deriv (katoZeta m) t‖₊ ≤ katoZetaBound m := by
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  dsimp [katoZetaBound]
  rw [max_eq_left (inv_nonneg.mpr (katoEps_pos m).le),
    deriv_katoZeta, abs_mul, abs_of_nonneg (inv_nonneg.mpr (katoEps_pos m).le)]
  exact mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (exists_bound_deriv_smoothStep.choose_spec (t / katoEps m)))
    (inv_nonneg.mpr (katoEps_pos m).le)

private noncomputable def katoCutoffW1p0 {ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w₀ : W1p0 volume ω 1) (m : ℕ) : W1p0 volume ω 1 :=
  ⟨W1p.contDiffComp (by norm_num) (contDiff_katoZeta m) (deriv_katoZeta_nnnorm_le m)
      (katoZeta_zero m) (w₀ : W1p volume ω 1),
    contDiffComp_mem_w1p0Submodule (contDiff_katoZeta m) (deriv_katoZeta_nnnorm_le m)
      (katoZeta_zero m) w₀.2⟩

private theorem value_katoCutoffW1p0_ae {ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w₀ : W1p0 volume ω 1) (m : ℕ) :
    W1p.value (katoCutoffW1p0 w₀ m : W1p volume ω 1) =ᵐ[volume.restrict ω]
      fun x ↦ katoZeta m (W1p.value (w₀ : W1p volume ω 1) x) :=
  W1p.value_contDiffComp_ae (by norm_num) (contDiff_katoZeta m) (deriv_katoZeta_nnnorm_le m)
    (katoZeta_zero m) (w₀ : W1p volume ω 1)

private theorem gradient_katoCutoffW1p0_ae {ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w₀ : W1p0 volume ω 1) (m : ℕ) :
    W1p.gradient (katoCutoffW1p0 w₀ m : W1p volume ω 1) =ᵐ[volume.restrict ω]
      fun x ↦ deriv (katoZeta m) (W1p.value (w₀ : W1p volume ω 1) x) •
        W1p.gradient (w₀ : W1p volume ω 1) x :=
  W1p.gradient_contDiffComp_ae (by norm_num) (contDiff_katoZeta m) (deriv_katoZeta_nnnorm_le m)
    (katoZeta_zero m) (w₀ : W1p volume ω 1)

private theorem aestronglyMeasurable_univ_of_ball {α : Type*} [NormedAddCommGroup α]
    {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → α}
    (hball : AEStronglyMeasurable f (volume.restrict (omegaBall (n := n) ⊤ R : Set _)))
    (hsupp : ∀ᵐ x ∂volume, x ∉ (omegaBall (n := n) ⊤ R : Set _) → f x = 0) :
    AEStronglyMeasurable f (volume.restrict Set.univ) := by
  have hind : AEStronglyMeasurable ((omegaBall (n := n) ⊤ R : Set _).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff
      (omegaBall (n := n) ⊤ R).isOpen.measurableSet).mpr hball
  refine hind.restrict.congr ?_
  filter_upwards [ae_restrict_of_ae hsupp] with x hx
  by_cases hxR : x ∈ (omegaBall (n := n) ⊤ R : Set _)
  · exact Set.indicator_of_mem hxR _
  · rw [Set.indicator_of_notMem hxR, hx hxR]

private theorem integrableOn_univ_of_ball {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hball : IntegrableOn f (omegaBall (n := n) ⊤ R : Set _) volume)
    (hsupp : ∀ᵐ x ∂volume, x ∉ (omegaBall (n := n) ⊤ R : Set _) → f x = 0) :
    IntegrableOn f Set.univ volume := by
  refine (hball.integrable_indicator
    (omegaBall (n := n) ⊤ R).isOpen.measurableSet).integrableOn.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae hsupp] with x hx
  by_cases hxR : x ∈ (omegaBall (n := n) ⊤ R : Set _)
  · exact Set.indicator_of_mem hxR _
  · rw [Set.indicator_of_notMem hxR, hx hxR]

private theorem kato_tendsto_zeta_mul {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u G : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hG0 : x ∉ posSupport ω u → G x = 0) :
    Tendsto (fun m ↦ katoZeta m (katoExtVal ω u x) * G x) atTop (𝓝 (G x)) := by
  by_cases hx : x ∈ posSupport ω u
  · have hpos : 0 < katoExtVal ω u x := by
      rw [katoExtVal_of_mem hx]; exact (mem_posSupport_iff.mp hx).2
    have htend : Tendsto (fun m : ℕ ↦ katoExtVal ω u x / katoEps m) atTop atTop := by
      have heq : (fun m : ℕ ↦ katoExtVal ω u x / katoEps m) =
          fun m : ℕ ↦ katoExtVal ω u x * ((m : ℝ) + 1) := by
        ext m; dsimp [katoEps]; rw [div_inv_eq_mul]
      rw [heq]
      exact Tendsto.const_mul_atTop hpos
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine (tendsto_const_nhds (x := G x)).congr' ?_
    filter_upwards [htend.eventually (Filter.mem_atTop (3 / 4 : ℝ))] with m hm
    dsimp [katoZeta]
    rw [smoothStep_of_ge hm, one_mul]
  · simp_rw [hG0 hx, mul_zero]
    exact tendsto_const_nhds

private theorem katoExt_memLploc_one {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u f fExt : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hMem : MemW11loc ω u gradU)
    (hf : MemLploc ω 1 f)
    (hfExt_mem : ∀ x, x ∈ posSupport ω u → fExt x = f x)
    (hfExt_not : ∀ x, x ∉ posSupport ω u → fExt x = 0) :
    MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 fExt := by
  intro R hR
  have hf_int : IntegrableOn f (omegaBall ω R) volume :=
    memLp_one_iff_integrable.mp (hf R hR)
  obtain ⟨w_u, hwu_val, _⟩ := hMem R hR
  obtain ⟨g, hg_meas, hg_ae⟩ := (Lp.aestronglyMeasurable (W1p.value w_u))
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < g x} :=
    isOpen_Ioi.measurableSet.preimage hg_meas.measurable
  let f_loc : EuclideanSpace ℝ (Fin n) → ℝ :=
    {x : EuclideanSpace ℝ (Fin n) | 0 < g x}.indicator f
  have hcongr : fExt =ᵐ[volume.restrict (omegaBall (n := n) ⊤ R : Set _)]
      (omegaBall ω R : Set (EuclideanSpace ℝ (Fin n))).indicator f_loc := by
    have h1 : ∀ᵐ x ∂volume, x ∈ (omegaBall ω R : Set _) → g x = u x :=
      (ae_restrict_iff' (omegaBall (n := n) ω R).isOpen.measurableSet).mp
        (hg_ae.symm.trans hwu_val).eventually
    rw [EventuallyEq, ae_restrict_iff' (omegaBall (n := n) ⊤ R).isOpen.measurableSet]
    filter_upwards [h1] with x hx1 hxR
    by_cases hxω : x ∈ (ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hxωR : x ∈ (omegaBall ω R : Set (EuclideanSpace ℝ (Fin n))) := ⟨hxω, hxR.2⟩
      rw [Set.indicator_of_mem hxωR]
      dsimp [f_loc]
      by_cases hu0 : 0 < u x
      · have hmem : x ∈ {y | 0 < g y} := by change 0 < g x; rwa [hx1 hxωR]
        rw [hfExt_mem x ((mem_posSupport_iff.mpr ⟨hxω, hu0⟩)), Set.indicator_of_mem hmem]
      · have hmem : x ∉ {y | 0 < g y} := by change ¬ 0 < g x; rwa [hx1 hxωR]
        rw [hfExt_not x (fun h ↦ hu0 (mem_posSupport_iff.mp h).2), Set.indicator_of_notMem hmem]
    · have hxωR : x ∉ (omegaBall ω R : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ hxω h.1
      rw [Set.indicator_of_notMem hxωR, hfExt_not x (fun h ↦ hxω (mem_posSupport_iff.mp h).1)]
  rw [memLp_one_iff_integrable, ← coe_omegaBall]
  exact ((hf_int.indicator hset).integrable_indicator
    (omegaBall (n := n) ω R).isOpen.measurableSet).restrict.congr hcongr.symm

private theorem kato_top_testFun_bounds
    (ψ : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1)
    {R : ℝ}
    (hψ_inf : MemLp (W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1))
      (⊤ : ENNReal) (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)))
    (hψ_supp : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
      x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R →
        W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0)
    (hψ_nn : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
      0 ≤ W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x) :
    (∀ᵐ x ∂volume, ‖W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x‖ ≤
      (eLpNormEssSup (W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1))
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))).toReal) ∧
    (∀ᵐ x ∂volume, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0) ∧
    (∀ᵐ x ∂volume,
      0 ≤ W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x) ∧
    (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.gradient (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0) := by
  let ψ_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 :=
    (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1)
  have htop_ne : eLpNormEssSup (W1p.value ψ_top)
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact hψ_inf.eLpNorm_lt_top.ne
  have h1 : ∀ᵐ x ∂volume.restrict Set.univ, ‖W1p.value ψ_top x‖ ≤
      (eLpNormEssSup (W1p.value ψ_top)
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := W1p.value ψ_top)
      (μ := volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))] with x hx
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono htop_ne hx
  have h4 : ∀ᵐ x ∂volume.restrict Set.univ,
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R → W1p.gradient ψ_top x = 0 := by
    refine W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed Metric.isClosed_closedBall ?_
    filter_upwards [hψ_supp] with x hx hxcl
    exact hx fun hb ↦ hxcl (Metric.ball_subset_closedBall hb)
  have h2 : ∀ᵐ x ∂volume.restrict Set.univ,
      x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R → W1p.value ψ_top x = 0 := hψ_supp
  have h3 : ∀ᵐ x ∂volume.restrict Set.univ, 0 ≤ W1p.value ψ_top x := hψ_nn
  rw [Measure.restrict_univ] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private theorem kato_posPart_cutoff_ae {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hMem : MemW11loc ω u gradU)
    (hbdry : LeOnBoundary ω u 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ w₀ : W1p0 volume ω 1,
      (∀ᵐ x ∂volume, x ∈ (omegaBall ω (R + 1) : Set _) →
        W1p.value (w₀ : W1p volume ω 1) x = max (u x) 0) ∧
      (∀ᵐ x ∂volume, x ∈ (omegaBall ω (R + 1) : Set _) →
        W1p.gradient (w₀ : W1p volume ω 1) x = if 0 < u x then gradU x else 0) := by
  obtain ⟨γ, _, hγ, _, hγ1, hcpt, _, _, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)).exists_contDiff_cutoff_with_bounds
      isOpen_univ (subset_univ _)
  obtain ⟨w₀, hw₀⟩ := hbdry γ hγ hcpt
  obtain ⟨w_u, hwu_val, hwu_grad⟩ := hMem (R + 1) (by positivity)
  have hsub_ωR : omegaBall ω (R + 1) ≤ ω := inf_le_left
  have hpos_ae :
      W1p.value (W1p.posPart (by norm_num) w_u) =ᵐ[volume.restrict (omegaBall ω (R + 1))]
        fun x ↦ max (u x) 0 := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value w_u), hwu_val] with x hx1 hx2
    rw [hx1, hx2]
  have hpos_eq : W1p.restrictL hsub_ωR (w₀ : W1p volume ω 1) =
      W1p.posPart (by norm_num) w_u := by
    refine W1p.ext_value (Lp.ext ?_)
    have h1 : ∀ᵐ x ∂volume, x ∈ (ω : Set _) →
        W1p.value (w₀ : W1p volume ω 1) x = γ x * max (u x - 0) 0 :=
      (ae_restrict_iff' ω.isOpen.measurableSet).mp hw₀.eventually
    filter_upwards [W1p.value_restrictL_ae hsub_ωR (w₀ : W1p volume ω 1),
      ae_restrict_of_ae h1, hpos_ae,
      ae_restrict_mem (omegaBall (n := n) ω (R + 1)).isOpen.measurableSet]
      with x hxr hx1 hxp hxωR
    have hγx : γ x = 1 :=
      mem_singleton_iff.mp (mem_preimage.mp
        (interior_subset (hγ1 (Metric.ball_subset_closedBall hxωR.2))))
    rw [hxr, hx1 hxωR.1, hγx, one_mul, sub_zero, hxp]
  refine ⟨w₀, ?_, ?_⟩
  · rw [← hpos_eq] at hpos_ae
    refine (ae_restrict_iff' (omegaBall (n := n) ω (R + 1)).isOpen.measurableSet).mp ?_
    filter_upwards [W1p.value_restrictL_ae hsub_ωR (w₀ : W1p volume ω 1), hpos_ae] with x hxr hxp
    rw [← hxr, hxp]
  · have hg_pos :
        W1p.gradient (W1p.posPart (by norm_num) w_u) =ᵐ[volume.restrict (omegaBall ω (R + 1))]
          fun x ↦ if 0 < u x then gradU x else 0 := by
      filter_upwards [W1p.gradient_posPart_ae (by norm_num) w_u, hwu_val, hwu_grad]
        with x hgx hvx hgu
      rw [hgx]
      by_cases hu0 : 0 < u x
      · have hmem : x ∈ {y | 0 < W1p.value w_u y} := by change 0 < W1p.value w_u x; rwa [hvx]
        rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hu0 h, hgu]
      · have hmem : x ∉ {y | 0 < W1p.value w_u y} := by change ¬ 0 < W1p.value w_u x; rwa [hvx]
        rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
    rw [← hpos_eq] at hg_pos
    refine (ae_restrict_iff' (omegaBall (n := n) ω (R + 1)).isOpen.measurableSet).mp ?_
    filter_upwards [W1p.gradient_restrictL_ae hsub_ωR (w₀ : W1p volume ω 1), hg_pos] with x hxr hxp
    rw [← hxr, hxp]

private theorem kato_test_seq_approx {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hMem : MemW11loc ω u gradU)
    (hbdry : LeOnBoundary ω u 0)
    (ψ : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1)
    {R M_ψ : ℝ} (hR : 0 < R) (hM_ψ : 0 ≤ M_ψ)
    (hψ_top_bdd : ∀ᵐ x ∂volume,
      ‖W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x‖ ≤ M_ψ)
    (hψ_top_supp : ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0)
    (hψ_top_nn : ∀ᵐ x ∂volume,
      0 ≤ W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x)
    (hgradψ_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.gradient (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x = 0) :
    ∃ test_m : ℕ → W1p0 volume ω 1,
      (∀ m, IsNonnegCompactTestFun ω (test_m m)) ∧
      (∀ m, W1p.value (test_m m : W1p volume ω 1) =ᵐ[volume.restrict ω]
        fun x ↦ katoZeta m (u x) *
          W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x) ∧
      (∀ m, W1p.gradient (test_m m : W1p volume ω 1) =ᵐ[volume.restrict ω]
        fun x ↦ katoZeta m (u x) •
            W1p.gradient (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x +
          (W1p.value (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1) x *
            deriv (katoZeta m) (u x)) • gradU x) := by
  let ψ_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 :=
    (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1)
  obtain ⟨w₀, hw₀_val_ball, hw₀_grad_ball⟩ := kato_posPart_cutoff_ae hMem hbdry R hR
  let ψ_ω : W1p volume ω 1 := W1p.restrictL (le_top : ω ≤ ⊤) ψ_top
  have hψ_ω_bdd : ∀ᵐ x ∂volume.restrict ω, ‖W1p.value ψ_ω x‖ ≤ M_ψ := by
    filter_upwards [W1p.value_restrictL_ae (le_top : ω ≤ ⊤) ψ_top,
      ae_restrict_of_ae hψ_top_bdd] with x hxr hx1
    rw [hxr]; exact hx1
  have hprod_m : ∀ m, ∃ test_m : W1p0 volume ω 1,
      W1p.value (test_m : W1p volume ω 1) =ᵐ[volume.restrict ω]
        (fun x ↦ W1p.value (katoCutoffW1p0 w₀ m : W1p volume ω 1) x * W1p.value ψ_ω x) ∧
      W1p.gradient (test_m : W1p volume ω 1) =ᵐ[volume.restrict ω]
        fun x ↦ W1p.value (katoCutoffW1p0 w₀ m : W1p volume ω 1) x • W1p.gradient ψ_ω x +
          W1p.value ψ_ω x • W1p.gradient (katoCutoffW1p0 w₀ m : W1p volume ω 1) x := by
    intro m
    refine w1p0_mul_w1p_of_memLp_top zero_le_one ?_ hM_ψ hψ_ω_bdd
    filter_upwards [value_katoCutoffW1p0_ae w₀ m] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (katoZeta_nonneg m _)]
    exact katoZeta_le_one m _
  choose test_m htest_val htest_grad using hprod_m
  have htest_val_explicit : ∀ m, W1p.value (test_m m : W1p volume ω 1) =ᵐ[volume.restrict ω]
      fun x ↦ katoZeta m (u x) * W1p.value ψ_top x := by
    intro m
    filter_upwards [htest_val m, value_katoCutoffW1p0_ae w₀ m,
      W1p.value_restrictL_ae (le_top : ω ≤ ⊤) ψ_top, ae_restrict_of_ae hψ_top_supp,
      ae_restrict_of_ae hw₀_val_ball, ae_restrict_mem ω.isOpen.measurableSet]
      with x htv hvc hvr hsupp hwv hxω
    rw [htv, hvc, hvr]
    by_cases hxR : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hxωR : x ∈ (omegaBall ω (R + 1) : Set _) :=
        ⟨hxω, Metric.ball_subset_ball (by linarith) hxR⟩
      rw [hwv hxωR]
      by_cases hu0 : 0 < u x
      · rw [max_eq_left hu0.le]
      · rw [max_eq_right (not_lt.mp hu0), katoZeta_zero m, katoZeta_of_nonpos m (not_lt.mp hu0)]
    · rw [hsupp hxR, mul_zero, mul_zero]
  have htest_grad_explicit : ∀ m, W1p.gradient (test_m m : W1p volume ω 1) =ᵐ[volume.restrict ω]
      fun x ↦ katoZeta m (u x) • W1p.gradient ψ_top x +
        (W1p.value ψ_top x * deriv (katoZeta m) (u x)) • gradU x := by
    intro m
    filter_upwards [htest_grad m, value_katoCutoffW1p0_ae w₀ m, gradient_katoCutoffW1p0_ae w₀ m,
      W1p.value_restrictL_ae (le_top : ω ≤ ⊤) ψ_top,
      W1p.gradient_restrictL_ae (le_top : ω ≤ ⊤) ψ_top,
      ae_restrict_of_ae hψ_top_supp, ae_restrict_of_ae hgradψ_supp,
      ae_restrict_of_ae hw₀_val_ball, ae_restrict_of_ae hw₀_grad_ball,
      ae_restrict_mem ω.isOpen.measurableSet]
      with x htg hvc hgc hvr hgr hsupp hgsupp hwv hwg hxω
    rw [htg, hvc, hgc, hvr, hgr]
    by_cases hxcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · have hxωR : x ∈ (omegaBall ω (R + 1) : Set _) :=
        ⟨hxω, Metric.closedBall_subset_ball (by linarith) hxcl⟩
      rw [hwv hxωR, hwg hxωR]
      by_cases hu0 : 0 < u x
      · rw [max_eq_left hu0.le, ite_eq_left_iff.mpr fun h ↦ absurd hu0 h, smul_smul]
      · have hle : u x ≤ 0 := not_lt.mp hu0
        rw [max_eq_right hle, ite_eq_right_iff.mpr fun h ↦ absurd h hu0,
          katoZeta_zero m, katoZeta_of_nonpos m hle, deriv_katoZeta_of_nonpos m hle]
        simp
    · have hxR : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
        fun hb ↦ hxcl (Metric.ball_subset_closedBall hb)
      rw [show W1p.value ψ_top x = 0 from hsupp hxR,
        show W1p.gradient ψ_top x = 0 from hgsupp hxcl]
      simp
  have htest_nonneg_cpt : ∀ m, IsNonnegCompactTestFun ω (test_m m) := by
    intro m
    refine ⟨⟨?_, R, hR, ?_⟩, ?_⟩
    · refine memLp_top_of_bound
        (Lp.aestronglyMeasurable (W1p.value (test_m m : W1p volume ω 1))) M_ψ ?_
      filter_upwards [htest_val_explicit m, ae_restrict_of_ae hψ_top_bdd] with x htv hbdd
      rw [htv, norm_mul, Real.norm_of_nonneg (katoZeta_nonneg m _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (katoZeta_le_one m _)).trans hbdd
    · filter_upwards [htest_val_explicit m, ae_restrict_of_ae hψ_top_supp] with x htv hsupp hxR
      rw [htv, hsupp hxR, mul_zero]
    · filter_upwards [htest_val_explicit m, ae_restrict_of_ae hψ_top_nn] with x htv hnn
      rw [htv]; exact mul_nonneg (katoZeta_nonneg m _) hnn
  exact ⟨test_m, htest_nonneg_cpt, htest_val_explicit, htest_grad_explicit⟩

private theorem kato_weak_ineq_step {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {a u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol ω φ (fun x _ ↦ a x) u gradU)
    (ψ_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1)
    {R M_ψ : ℝ} (hR : 0 < R) (hM_ψ_nn : 0 ≤ M_ψ)
    (hψ_top_bdd : ∀ᵐ x ∂volume, ‖W1p.value ψ_top x‖ ≤ M_ψ)
    (hψ_top_supp : ∀ᵐ x ∂volume, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.value ψ_top x = 0)
    (hψ_top_nn : ∀ᵐ x ∂volume, 0 ≤ W1p.value ψ_top x)
    (hgradψ_supp : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.gradient ψ_top x = 0)
    (hint_ψ : IntegrableOn
      (fun x ↦ φ ‖katoExtGrad ω u gradU x‖ * ‖W1p.gradient ψ_top x‖)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) volume)
    (m : ℕ) (test : W1p0 volume ω 1)
    (htest_cpt : IsNonnegCompactTestFun ω test)
    (htest_val : W1p.value (test : W1p volume ω 1) =ᵐ[volume.restrict ω]
      fun x ↦ katoZeta m (u x) * W1p.value ψ_top x)
    (htest_grad : W1p.gradient (test : W1p volume ω 1) =ᵐ[volume.restrict ω]
      fun x ↦ katoZeta m (u x) • W1p.gradient ψ_top x +
        (W1p.value ψ_top x * deriv (katoZeta m) (u x)) • gradU x)
    (hint_zeta_flux_top : IntegrableOn
      (fun x ↦ katoZeta m (katoExtVal ω u x) *
        inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))
      Set.univ volume) :
    ∫ x in Set.univ,
      katoZeta m (katoExtVal ω u x) * (katoExtSource ω u a x * W1p.value ψ_top x) ≤
    -∫ x in Set.univ,
      katoZeta m (katoExtVal ω u x) *
        inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x) := by
  have hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun _ ht ↦ IsPhiProfile.map_nonneg hφ ht
  have hφ0 : φ 0 = 0 := IsPhiProfile.map_zero hφ
  obtain ⟨w_u, _, hwu_grad⟩ := hsol.1 (R + 1) (by positivity)
  have hsub_ωR : omegaBall ω (R + 1) ≤ ω := inf_le_left
  have hφExt_cont : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
    hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ mem_Ici.mpr (le_max_right t 0)
  have hmeas_gradU_ball : AEStronglyMeasurable gradU
      (volume.restrict (omegaBall ω (R + 1))) :=
    (Lp.aestronglyMeasurable (W1p.gradient w_u)).congr hwu_grad
  have hmeas_phi_ball : AEStronglyMeasurable (fun x ↦ φ ‖gradU x‖)
      (volume.restrict (omegaBall ω (R + 1))) := by
    have heq : (fun x ↦ φ ‖gradU x‖) = fun x ↦ φ (max ‖gradU x‖ 0) := by
      ext x; rw [max_eq_left (norm_nonneg _)]
    rw [heq]; exact hφExt_cont.comp_aestronglyMeasurable hmeas_gradU_ball.norm
  have hint_test_flux : IntegrableOn
      (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (test : W1p volume ω 1) x‖) ω volume := by
    have hdom_ball : IntegrableOn
        (fun x ↦ φ ‖katoExtGrad ω u gradU x‖ * ‖W1p.gradient ψ_top x‖ +
          M_ψ * (katoZetaBound m : ℝ) * (φ ‖gradU x‖ * ‖gradU x‖))
        (omegaBall ω (R + 1)) volume :=
      (hint_ψ.mono_set (subset_univ _)).add
        ((memLp_one_iff_integrable.mp (hsol.2.2.2.1 (R + 1) (by positivity))).const_mul
          (M_ψ * (katoZetaBound m : ℝ)))
    have hint_ball : IntegrableOn
        (fun x ↦ φ ‖gradU x‖ * ‖W1p.gradient (test : W1p volume ω 1) x‖)
        (omegaBall ω (R + 1)) volume := by
      refine hdom_ball.mono'
        (hmeas_phi_ball.mul
          ((Lp.aestronglyMeasurable (W1p.gradient (test : W1p volume ω 1))).norm.mono_measure
            (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub_ωR) le_rfl))) ?_
      filter_upwards [htest_grad.filter_mono
          (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub_ωR) le_rfl)),
        ae_restrict_of_ae hψ_top_bdd,
        ae_restrict_mem (omegaBall (n := n) ω (R + 1)).isOpen.measurableSet]
        with x htg hbdd hxωR
      have hφg_nn : 0 ≤ φ ‖gradU x‖ := hφ_nn _ (norm_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hφg_nn (norm_nonneg _)), htg]
      by_cases hu0 : 0 < u x
      · have hxpos : x ∈ posSupport ω u := mem_posSupport_iff.mpr ⟨hxωR.1, hu0⟩
        have htri : ‖katoZeta m (u x) • W1p.gradient ψ_top x +
            (W1p.value ψ_top x * deriv (katoZeta m) (u x)) • gradU x‖ ≤
            ‖W1p.gradient ψ_top x‖ + M_ψ * (katoZetaBound m : ℝ) * ‖gradU x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (katoZeta_nonneg m _)]
            exact mul_le_of_le_one_left (norm_nonneg _) (katoZeta_le_one m _)
          · rw [norm_smul, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hbdd (NNReal.coe_le_coe.mpr (deriv_katoZeta_nnnorm_le m (u x)))
                (norm_nonneg _) hM_ψ_nn)
              (norm_nonneg _)
        calc φ ‖gradU x‖ * ‖katoZeta m (u x) • W1p.gradient ψ_top x +
              (W1p.value ψ_top x * deriv (katoZeta m) (u x)) • gradU x‖
            ≤ φ ‖gradU x‖ *
                (‖W1p.gradient ψ_top x‖ + M_ψ * (katoZetaBound m : ℝ) * ‖gradU x‖) :=
              mul_le_mul_of_nonneg_left htri hφg_nn
          _ = φ ‖katoExtGrad ω u gradU x‖ * ‖W1p.gradient ψ_top x‖ +
              M_ψ * (katoZetaBound m : ℝ) * (φ ‖gradU x‖ * ‖gradU x‖) := by
              rw [katoExtGrad_of_mem hxpos]; ring
      · have hle : u x ≤ 0 := not_lt.mp hu0
        have hzero_vec : katoZeta m (u x) • W1p.gradient ψ_top x +
            (W1p.value ψ_top x * deriv (katoZeta m) (u x)) • gradU x = 0 := by
          rw [katoZeta_of_nonpos m hle, deriv_katoZeta_of_nonpos m hle,
            zero_smul, mul_zero, zero_smul, add_zero]
        rw [hzero_vec, norm_zero, mul_zero]
        exact add_nonneg (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))
          (mul_nonneg (mul_nonneg hM_ψ_nn (NNReal.coe_nonneg (r := katoZetaBound m)))
            (mul_nonneg hφg_nn (norm_nonneg _)))
    refine (hint_ball.integrable_indicator
      (omegaBall (n := n) ω (R + 1)).isOpen.measurableSet).integrableOn.congr_fun_ae ?_
    filter_upwards [htest_grad, ae_restrict_of_ae hψ_top_supp,
      ae_restrict_of_ae hgradψ_supp, ae_restrict_mem ω.isOpen.measurableSet]
      with x htg hsupp hgsupp hxω
    by_cases hxωR : x ∈ (omegaBall ω (R + 1) : Set _)
    · exact Set.indicator_of_mem hxωR _
    · have hxcl : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun hc ↦
        hxωR ⟨hxω, Metric.closedBall_subset_ball (by linarith) hc⟩
      have hxR : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
        fun hb ↦ hxcl (Metric.ball_subset_closedBall hb)
      rw [Set.indicator_of_notMem hxωR, htg, hsupp hxR, hgsupp hxcl,
        smul_zero, zero_mul, zero_smul, add_zero, norm_zero, mul_zero]
  have hstep := hsol.2.2.2.2 test htest_cpt hint_test_flux
  have hlhs_eq : ∫ x in (ω : Set _), a x * W1p.value (test : W1p volume ω 1) x =
      ∫ x in Set.univ,
        katoZeta m (katoExtVal ω u x) * (katoExtSource ω u a x * W1p.value ψ_top x) := by
    have hcongr_ω : (fun x ↦ a x * W1p.value (test : W1p volume ω 1) x)
        =ᵐ[volume.restrict ω]
        fun x ↦ katoZeta m (katoExtVal ω u x) *
          (katoExtSource ω u a x * W1p.value ψ_top x) := by
      filter_upwards [htest_val, ae_restrict_mem ω.isOpen.measurableSet] with x htv hxω
      rw [htv]
      by_cases hu0 : 0 < u x
      · have hxpos : x ∈ posSupport ω u := mem_posSupport_iff.mpr ⟨hxω, hu0⟩
        rw [katoExtVal_of_mem hxpos, katoExtSource_of_mem hxpos]; ring
      · have hxnot : x ∉ posSupport ω u := fun h ↦ hu0 (mem_posSupport_iff.mp h).2
        rw [katoZeta_of_nonpos m (not_lt.mp hu0), katoExtVal_of_notMem hxnot,
          katoZeta_zero m, zero_mul, mul_zero, zero_mul]
    rw [integral_congr_ae hcongr_ω, ← integral_indicator ω.isOpen.measurableSet,
      Measure.restrict_univ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hxω : x ∈ (ω : Set (EuclideanSpace ℝ (Fin n)))
    · exact Set.indicator_of_mem hxω _
    · have hxnot : x ∉ posSupport ω u := fun h ↦ hxω (mem_posSupport_iff.mp h).1
      rw [Set.indicator_of_notMem hxω, katoExtVal_of_notMem hxnot, katoZeta_zero m, zero_mul]
  have hint_full_ω : IntegrableOn
      (fun x ↦ inner ℝ (phiLaplaceVec φ (gradU x))
        (W1p.gradient (test : W1p volume ω 1) x)) ω volume := by
    have hmeas_full_ball : AEStronglyMeasurable
        (fun x ↦ inner ℝ (phiLaplaceVec φ (gradU x))
          (W1p.gradient (test : W1p volume ω 1) x))
        (volume.restrict (omegaBall ω (R + 1))) := by
      have hinvg : AEStronglyMeasurable (fun x ↦ (‖gradU x‖)⁻¹)
          (volume.restrict (omegaBall ω (R + 1))) :=
        (measurable_inv.comp_aemeasurable hmeas_gradU_ball.norm.aemeasurable).aestronglyMeasurable
      exact ((hmeas_phi_ball.mul hinvg).smul hmeas_gradU_ball).inner
        ((Lp.aestronglyMeasurable (W1p.gradient (test : W1p volume ω 1))).mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub_ωR) le_rfl))
    have hmeas_full_ω : AEStronglyMeasurable
        (fun x ↦ inner ℝ (phiLaplaceVec φ (gradU x))
          (W1p.gradient (test : W1p volume ω 1) x))
        (volume.restrict ω) := by
      have hind_m : AEStronglyMeasurable
          ((omegaBall ω (R + 1) : Set _).indicator
            (fun x ↦ inner ℝ (phiLaplaceVec φ (gradU x))
              (W1p.gradient (test : W1p volume ω 1) x))) volume :=
        (aestronglyMeasurable_indicator_iff
          (omegaBall (n := n) ω (R + 1)).isOpen.measurableSet).mpr hmeas_full_ball
      refine hind_m.restrict.congr ?_
      filter_upwards [htest_grad, ae_restrict_of_ae hψ_top_supp,
        ae_restrict_of_ae hgradψ_supp, ae_restrict_mem ω.isOpen.measurableSet]
        with x htg hsupp hgsupp hxω
      by_cases hxωR : x ∈ (omegaBall ω (R + 1) : Set _)
      · exact Set.indicator_of_mem hxωR _
      · have hxcl : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun hc ↦
          hxωR ⟨hxω, Metric.closedBall_subset_ball (by linarith) hc⟩
        have hxR : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
          fun hb ↦ hxcl (Metric.ball_subset_closedBall hb)
        rw [Set.indicator_of_notMem hxωR, htg, hsupp hxR, hgsupp hxcl,
          smul_zero, zero_mul, zero_smul, add_zero, inner_zero_right]
    refine (hint_test_flux).mono' hmeas_full_ω (.of_forall fun x ↦ ?_)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_phiLaplaceVec hφ0 hφ_nn])
  have hrhs_le :
      ∫ x in Set.univ,
        katoZeta m (katoExtVal ω u x) *
          inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x) ≤
      ∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
        (W1p.gradient (test : W1p volume ω 1) x) := by
    have htop_to_ω :
        ∫ x in Set.univ,
          katoZeta m (katoExtVal ω u x) *
            inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x) =
        ∫ x in (ω : Set _),
          katoZeta m (katoExtVal ω u x) *
            inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x) := by
      rw [← integral_indicator ω.isOpen.measurableSet, Measure.restrict_univ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hxω : x ∈ (ω : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxω]
      · have hxnot : x ∉ posSupport ω u := fun h ↦ hxω (mem_posSupport_iff.mp h).1
        rw [Set.indicator_of_notMem hxω, katoExtVal_of_notMem hxnot, katoZeta_zero m, zero_mul]
    rw [htop_to_ω]
    refine integral_mono_ae (hint_zeta_flux_top.mono_set (subset_univ _)) hint_full_ω ?_
    filter_upwards [htest_grad, ae_restrict_of_ae hψ_top_nn,
      ae_restrict_mem ω.isOpen.measurableSet] with x htg hnn hxω
    rw [htg, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_phiLaplaceVec_self]
    by_cases hu0 : 0 < u x
    · have hxpos : x ∈ posSupport ω u := mem_posSupport_iff.mpr ⟨hxω, hu0⟩
      rw [katoExtVal_of_mem hxpos, katoExtGrad_of_mem hxpos]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hnn (deriv_katoZeta_nonneg m (u x)))
          (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _)))
    · have hle : u x ≤ 0 := not_lt.mp hu0
      have hxnot : x ∉ posSupport ω u := fun h ↦ hu0 (mem_posSupport_iff.mp h).2
      rw [katoExtVal_of_notMem hxnot, katoZeta_zero m, katoZeta_of_nonpos m hle,
        deriv_katoZeta_of_nonpos m hle, zero_mul, zero_mul, mul_zero, zero_mul, add_zero]
  calc ∫ x in Set.univ,
        katoZeta m (katoExtVal ω u x) * (katoExtSource ω u a x * W1p.value ψ_top x)
      = ∫ x in (ω : Set _), a x * W1p.value (test : W1p volume ω 1) x := hlhs_eq.symm
    _ ≤ -∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU x))
          (W1p.gradient (test : W1p volume ω 1) x) := hstep
    _ ≤ -∫ x in Set.univ,
          katoZeta m (katoExtVal ω u x) *
            inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x) :=
        neg_le_neg hrhs_le

/-- Lemma 3.2 (`\label{l3.2}`, `main.tex:1062-1305`): Kato-type positive extension of a weak
supersolution of $\mathcal{L}_\varphi u \ge a(x)$ in $\omega$ with $u \le 0$ on $\partial\omega$
to $\mathcal{L}_\varphi \tilde{u} \ge \tilde{a}(x)$ in $\mathbb{R}^n$. -/
theorem lemma_3_2 {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {a u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol ω φ (fun x _ ↦ a x) u gradU)
    (hbdry : LeOnBoundary ω u 0) :
    IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x _ ↦ katoExtSource ω u a x) (katoExtVal ω u) (katoExtGrad ω u gradU) := by
  have hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun _ ht ↦ IsPhiProfile.map_nonneg hφ ht
  have hφ0 : φ 0 = 0 := IsPhiProfile.map_zero hφ
  have hW11 : MemW11loc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (katoExtVal ω u)
      (katoExtGrad ω u gradU) := by
    intro R hR
    obtain ⟨γ, _, hγ, _, hγ1, hcpt, _, _, _⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_contDiff_cutoff_with_bounds
        isOpen_univ (subset_univ _)
    obtain ⟨w₀, hw₀⟩ := hbdry γ hγ hcpt
    let w_ext : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 :=
      (W1p0.extendByZeroL le_top w₀ : W1p volume ⊤ 1)
    let wR : W1p volume (omegaBall ⊤ R) 1 :=
      W1p.restrictL (le_top : omegaBall ⊤ R ≤ ⊤) w_ext
    have hsub_ball : omegaBall ω R ≤ omegaBall (n := n) ⊤ R := inf_le_inf_right _ le_top
    have hw_ext_val : W1p.value w_ext =ᵐ[volume]
        (ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (w₀ : W1p volume ω 1)) := by
      have h' : W1p.value w_ext =ᵐ[volume.restrict Set.univ]
          (ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (w₀ : W1p volume ω 1)) := by
        change W1p.value w_ext =ᵐ[volume.restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] _
        rw [W1p0.value_extendByZeroL]
        exact coeFn_extendByZeroLpₗᵢ ℝ ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) _
      rwa [Measure.restrict_univ] at h'
    have hwR_val_eq : ∀ᵐ x ∂volume, x ∈ (omegaBall (n := n) ⊤ R : Set _) →
        W1p.value wR x = W1p.value w_ext x :=
      (ae_restrict_iff' (omegaBall (n := n) ⊤ R).isOpen.measurableSet).mp
        (W1p.value_restrictL_ae (le_top : omegaBall ⊤ R ≤ ⊤) w_ext).eventually
    have hw₀_val_eq : ∀ᵐ x ∂volume, x ∈ (ω : Set _) →
        W1p.value (w₀ : W1p volume ω 1) x = γ x * max (u x - 0) 0 :=
      (ae_restrict_iff' ω.isOpen.measurableSet).mp hw₀.eventually
    refine ⟨wR, ?_, ?_⟩
    · rw [EventuallyEq, ae_restrict_iff' (omegaBall (n := n) ⊤ R).isOpen.measurableSet]
      filter_upwards [hw₀_val_eq, hwR_val_eq, hw_ext_val] with x hx1 hx2 hx3 hxR
      rw [hx2 hxR, hx3]
      by_cases hxω : x ∈ (ω : Set (EuclideanSpace ℝ (Fin n)))
      · have hγx : γ x = 1 :=
          mem_singleton_iff.mp (mem_preimage.mp
            (interior_subset (hγ1 (Metric.ball_subset_closedBall hxR.2))))
        rw [Set.indicator_of_mem hxω, hx1 hxω, hγx, one_mul, sub_zero]
        by_cases hu0 : 0 < u x
        · rw [katoExtVal_of_mem (mem_posSupport_iff.mpr ⟨hxω, hu0⟩), max_eq_left hu0.le]
        · rw [katoExtVal_of_notMem (fun h ↦ hu0 (mem_posSupport_iff.mp h).2),
            max_eq_right (not_lt.mp hu0)]
      · rw [Set.indicator_of_notMem hxω,
          katoExtVal_of_notMem (fun h ↦ hxω (mem_posSupport_iff.mp h).1)]
    · obtain ⟨w_u, hwu_val, hwu_grad⟩ := hsol.1 R hR
      let w_u_pos : W1p volume (omegaBall ω R) 1 := W1p.posPart (by norm_num) w_u
      have hpos_ae : W1p.value w_u_pos =ᵐ[volume.restrict (omegaBall ω R)]
          fun x ↦ max (u x) 0 := by
        rw [W1p.value_posPart]
        filter_upwards [Lp.coeFn_posPart (W1p.value w_u), hwu_val] with x hx1 hx2
        rw [hx1, hx2]
      have heq_sub : W1p.restrictL hsub_ball wR = w_u_pos := by
        refine W1p.ext_value (Lp.ext ?_)
        filter_upwards [W1p.value_restrictL_ae hsub_ball wR,
          ae_restrict_of_ae hwR_val_eq, ae_restrict_of_ae hw₀_val_eq,
          ae_restrict_of_ae hw_ext_val, hpos_ae,
          ae_restrict_mem (omegaBall (n := n) ω R).isOpen.measurableSet]
          with x hxr1 hxr2 hx1 hx2 hxp hxωR
        have hxR : x ∈ (omegaBall (n := n) ⊤ R : Set (EuclideanSpace ℝ (Fin n))) :=
          ⟨Set.mem_univ _, hxωR.2⟩
        have hγx : γ x = 1 :=
          mem_singleton_iff.mp (mem_preimage.mp
            (interior_subset (hγ1 (Metric.ball_subset_closedBall hxωR.2))))
        rw [hxr1, hxr2 hxR, hx2, Set.indicator_of_mem hxωR.1, hx1 hxωR.1, hγx, one_mul, sub_zero,
          hxp]
      have hg_pos : W1p.gradient w_u_pos =ᵐ[volume.restrict (omegaBall ω R)]
          fun x ↦ if 0 < u x then gradU x else 0 := by
        filter_upwards [W1p.gradient_posPart_ae (by norm_num) w_u, hwu_val, hwu_grad]
          with x hgx hvx hgu
        rw [hgx]
        by_cases hu0 : 0 < u x
        · have hmem : x ∈ {y | 0 < W1p.value w_u y} := by change 0 < W1p.value w_u x; rwa [hvx]
          rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hu0 h, hgu]
        · have hmem : x ∉ {y | 0 < W1p.value w_u y} := by change ¬ 0 < W1p.value w_u x; rwa [hvx]
          rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
      rw [← heq_sub] at hg_pos
      have h_in : ∀ᵐ x ∂volume, x ∈ (omegaBall ω R : Set _) →
          W1p.gradient wR x = if 0 < u x then gradU x else 0 := by
        refine (ae_restrict_iff' (omegaBall (n := n) ω R).isOpen.measurableSet).mp ?_
        filter_upwards [W1p.gradient_restrictL_ae hsub_ball wR, hg_pos] with x hxr hxp
        rw [← hxr, hxp]
      have hwR_grad_eq : ∀ᵐ x ∂volume, x ∈ (omegaBall (n := n) ⊤ R : Set _) →
          W1p.gradient wR x = W1p.gradient w_ext x :=
        (ae_restrict_iff' (omegaBall (n := n) ⊤ R).isOpen.measurableSet).mp
          (W1p.gradient_restrictL_ae (le_top : omegaBall ⊤ R ≤ ⊤) w_ext).eventually
      have hw_ext_grad : W1p.gradient w_ext =ᵐ[volume]
          (ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.gradient (w₀ : W1p volume ω 1)) := by
        have h' : W1p.gradient w_ext =ᵐ[volume.restrict Set.univ]
            (ω : Set (EuclideanSpace ℝ (Fin n))).indicator
              (W1p.gradient (w₀ : W1p volume ω 1)) := by
          change W1p.gradient w_ext =ᵐ[volume.restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] _
          rw [W1p0.gradient_extendByZeroL]
          exact coeFn_extendByZeroLpₗᵢ ℝ ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) _
        rwa [Measure.restrict_univ] at h'
      rw [EventuallyEq, ae_restrict_iff' (omegaBall (n := n) ⊤ R).isOpen.measurableSet]
      filter_upwards [h_in, hwR_grad_eq, hw_ext_grad] with x hx1 hx2 hx3 hxR
      by_cases hxω : x ∈ (ω : Set (EuclideanSpace ℝ (Fin n)))
      · rw [hx1 ⟨hxω, hxR.2⟩]
        by_cases hu0 : 0 < u x
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h,
            katoExtGrad_of_mem (mem_posSupport_iff.mpr ⟨hxω, hu0⟩)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0,
            katoExtGrad_of_notMem (fun h ↦ hu0 (mem_posSupport_iff.mp h).2)]
      · rw [hx2 hxR, hx3, Set.indicator_of_notMem hxω,
          katoExtGrad_of_notMem (fun h ↦ hxω (mem_posSupport_iff.mp h).1)]
  have hSrcLoc : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1
      (fun x ↦ katoExtSource ω u a x) :=
    katoExt_memLploc_one hsol.1 hsol.2.2.1 (fun _ ↦ katoExtSource_of_mem)
      (fun _ ↦ katoExtSource_of_notMem)
  refine ⟨hW11, ?_, hSrcLoc, ?_, ?_⟩
  · -- `MemLploc ⊤ ∞ (katoExtVal ω u)`
    intro R hR
    have hmem_u := hsol.2.1 R hR
    have hne : eLpNormEssSup u (volume.restrict (omegaBall ω R)) ≠ ⊤ := by
      rw [coe_omegaBall, ← eLpNorm_exponent_top hmem_u.aestronglyMeasurable]
      exact hmem_u.eLpNorm_lt_top.ne
    let M := (eLpNormEssSup u (volume.restrict (omegaBall ω R))).toReal
    obtain ⟨wR, hwR_val, _⟩ := hW11 R hR
    refine memLp_top_of_bound ((Lp.aestronglyMeasurable (W1p.value wR)).congr hwR_val) M ?_
    have h1 : ∀ᵐ x ∂volume, x ∈ (omegaBall ω R : Set _) → ‖u x‖ ≤ M := by
      refine (ae_restrict_iff' (omegaBall (n := n) ω R).isOpen.measurableSet).mp ?_
      filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (omegaBall ω R))] with x hx
      rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      exact ENNReal.toReal_mono hne hx
    have h2 : ∀ᵐ x ∂volume.restrict (omegaBall (n := n) ⊤ R : Set _),
        ‖katoExtVal ω u x‖ ≤ M := by
      rw [ae_restrict_iff' (omegaBall (n := n) ⊤ R).isOpen.measurableSet]
      filter_upwards [h1] with x hx1 hxR
      by_cases hx : x ∈ posSupport ω u
      · rw [katoExtVal_of_mem hx]; exact hx1 ⟨(mem_posSupport_iff.mp hx).1, hxR.2⟩
      · rw [katoExtVal_of_notMem hx, norm_zero]; exact ENNReal.toReal_nonneg
    rwa [coe_omegaBall] at h2
  · -- `MemLploc ⊤ 1 (fun x ↦ φ ‖katoExtGrad ω u gradU x‖ * ‖katoExtGrad ω u gradU x‖)`
    exact katoExt_memLploc_one hsol.1 hsol.2.2.2.1
      (fun x hx ↦ by rw [katoExtGrad_of_mem hx])
      (fun x hx ↦ by rw [katoExtGrad_of_notMem hx, norm_zero, hφ0, mul_zero])
  · -- Weak supersolution inequality on `⊤`
    intro ψ hψ hint_ψ
    obtain ⟨hψ_inf, R, hR, hψ_supp⟩ := hψ.1
    have hψ_nn := hψ.2
    let ψ_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 :=
      (ψ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1)
    let M_ψ := (eLpNormEssSup (W1p.value ψ_top)
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))).toReal
    have hM_ψ_nn : 0 ≤ M_ψ := ENNReal.toReal_nonneg
    obtain ⟨hψ_top_bdd, hψ_top_supp, hψ_top_nn, hgradψ_supp⟩ :=
      kato_top_testFun_bounds ψ hψ_inf hψ_supp hψ_nn
    obtain ⟨test_m, htest_nonneg_cpt, htest_val_explicit, htest_grad_explicit⟩ :=
      kato_test_seq_approx hsol.1 hbdry ψ hR hM_ψ_nn hψ_top_bdd hψ_top_supp hψ_top_nn hgradψ_supp
    obtain ⟨wR1, hwR1_val, hwR1_grad⟩ := hW11 (R + 1) (by positivity)
    have hmeas_extVal_ball : AEStronglyMeasurable (katoExtVal ω u)
        (volume.restrict (omegaBall (n := n) ⊤ (R + 1) : Set _)) :=
      (Lp.aestronglyMeasurable (W1p.value wR1)).congr hwR1_val
    have hmeas_extGrad_ball : AEStronglyMeasurable (katoExtGrad ω u gradU)
        (volume.restrict (omegaBall (n := n) ⊤ (R + 1) : Set _)) :=
      (Lp.aestronglyMeasurable (W1p.gradient wR1)).congr hwR1_grad
    have hφExt_cont : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
      hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
        fun t ↦ mem_Ici.mpr (le_max_right t 0)
    have hmeas_extVal_univ : ∀ m, AEStronglyMeasurable
        (fun x ↦ katoZeta m (katoExtVal ω u x) * (katoExtSource ω u a x * W1p.value ψ_top x))
        (volume.restrict Set.univ) := by
      intro m
      have hsrc_ball : IntegrableOn (katoExtSource ω u a)
          (omegaBall (n := n) ⊤ (R + 1) : Set _) volume := by
        rw [coe_omegaBall]; exact hSrcLoc.integrableOn_ball (by positivity)
      refine aestronglyMeasurable_univ_of_ball
        (((contDiff_katoZeta m).continuous.comp_aestronglyMeasurable hmeas_extVal_ball).mul
          (hsrc_ball.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable (W1p.value ψ_top)).mono_measure
              (Measure.restrict_mono (subset_univ _) le_rfl)))) ?_
      filter_upwards [hψ_top_supp] with x hsupp hxR1
      have hxR : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun hb ↦
        hxR1 ⟨Set.mem_univ _, Metric.ball_subset_ball (by linarith) hb⟩
      rw [hsupp hxR, mul_zero, mul_zero]
    have hmeas_phiVec_ball : AEStronglyMeasurable
        (fun x ↦ phiLaplaceVec φ (katoExtGrad ω u gradU x))
        (volume.restrict (omegaBall (n := n) ⊤ (R + 1) : Set _)) := by
      have hnorm_meas : AEStronglyMeasurable (fun x ↦ ‖katoExtGrad ω u gradU x‖)
          (volume.restrict (omegaBall (n := n) ⊤ (R + 1) : Set _)) :=
        hmeas_extGrad_ball.norm
      have hphi_meas : AEStronglyMeasurable (fun x ↦ φ ‖katoExtGrad ω u gradU x‖)
          (volume.restrict (omegaBall (n := n) ⊤ (R + 1) : Set _)) := by
        have heq : (fun x ↦ φ ‖katoExtGrad ω u gradU x‖) =
            fun x ↦ φ (max ‖katoExtGrad ω u gradU x‖ 0) := by
          ext x; rw [max_eq_left (norm_nonneg _)]
        rw [heq]; exact hφExt_cont.comp_aestronglyMeasurable hnorm_meas
      have hinv_meas : AEStronglyMeasurable (fun x ↦ (‖katoExtGrad ω u gradU x‖)⁻¹)
          (volume.restrict (omegaBall (n := n) ⊤ (R + 1) : Set _)) :=
        (measurable_inv.comp_aemeasurable hnorm_meas.aemeasurable).aestronglyMeasurable
      exact (hphi_meas.mul hinv_meas).smul hmeas_extGrad_ball
    have hmeas_flux_univ : AEStronglyMeasurable
        (fun x ↦ inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))
        (volume.restrict Set.univ) := by
      refine aestronglyMeasurable_univ_of_ball
        (hmeas_phiVec_ball.inner ((Lp.aestronglyMeasurable (W1p.gradient ψ_top)).mono_measure
          (Measure.restrict_mono (subset_univ _) le_rfl))) ?_
      filter_upwards [hgradψ_supp] with x hgsupp hxR1
      have hxcl : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun hc ↦
        hxR1 ⟨Set.mem_univ _, Metric.closedBall_subset_ball (by linarith) hc⟩
      rw [hgsupp hxcl, inner_zero_right]
    have hmeas_zeta_univ : ∀ m, AEStronglyMeasurable
        (fun x ↦ katoZeta m (katoExtVal ω u x) *
          inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))
        (volume.restrict Set.univ) := by
      intro m
      refine aestronglyMeasurable_univ_of_ball
        (((contDiff_katoZeta m).continuous.comp_aestronglyMeasurable hmeas_extVal_ball).mul
          (hmeas_flux_univ.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))) ?_
      filter_upwards [hgradψ_supp] with x hgsupp hxR1
      have hxcl : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun hc ↦
        hxR1 ⟨Set.mem_univ _, Metric.closedBall_subset_ball (by linarith) hc⟩
      rw [hgsupp hxcl, inner_zero_right, mul_zero]
    have hint_src_top : IntegrableOn
        (fun x ↦ katoExtSource ω u a x * W1p.value ψ_top x) Set.univ volume := by
      have hsrc_ball : IntegrableOn (katoExtSource ω u a)
          (omegaBall (n := n) ⊤ R : Set _) volume := by
        rw [coe_omegaBall]; exact hSrcLoc.integrableOn_ball hR
      have hprod_ball : IntegrableOn
          (fun x ↦ katoExtSource ω u a x * W1p.value ψ_top x)
          (omegaBall (n := n) ⊤ R : Set _) volume := by
        refine (hsrc_ball.norm.const_mul M_ψ).mono'
          (hsrc_ball.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable (W1p.value ψ_top)).mono_measure
              (Measure.restrict_mono (subset_univ _) le_rfl))) ?_
        filter_upwards [ae_restrict_of_ae hψ_top_bdd] with x hbdd
        rw [norm_mul, mul_comm M_ψ]
        exact mul_le_mul_of_nonneg_left hbdd (norm_nonneg _)
      refine integrableOn_univ_of_ball hprod_ball ?_
      filter_upwards [hψ_top_supp] with x hsupp hxR
      rw [hsupp fun hb ↦ hxR ⟨Set.mem_univ _, hb⟩, mul_zero]
    have hint_zeta_flux_top : ∀ m, IntegrableOn
        (fun x ↦ katoZeta m (katoExtVal ω u x) *
          inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))
        Set.univ volume := by
      intro m
      refine hint_ψ.mono' (hmeas_zeta_univ m) (.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (katoZeta_nonneg m _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (katoZeta_le_one m _)).trans
        ((norm_inner_le_norm _ _).trans_eq (by rw [norm_phiLaplaceVec hφ0 hφ_nn]))
    have hlim_lhs : Tendsto
        (fun m ↦ ∫ x in Set.univ,
          katoZeta m (katoExtVal ω u x) * (katoExtSource ω u a x * W1p.value ψ_top x))
        atTop
        (𝓝 (∫ x in Set.univ, katoExtSource ω u a x * W1p.value ψ_top x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖katoExtSource ω u a x * W1p.value ψ_top x‖)
        hmeas_extVal_univ hint_src_top.norm (fun m ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ kato_tendsto_zeta_mul (ω := ω) (u := u)
          (G := fun x ↦ katoExtSource ω u a x * W1p.value ψ_top x) x fun hx ↦ by
          rw [katoExtSource_of_notMem hx, zero_mul])
      rw [norm_mul, Real.norm_of_nonneg (katoZeta_nonneg m _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (katoZeta_le_one m _)
    have hlim_rhs : Tendsto
        (fun m ↦ -∫ x in Set.univ,
          katoZeta m (katoExtVal ω u x) *
            inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))
        atTop
        (𝓝 (-∫ x in Set.univ,
          inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))) := by
      refine Filter.Tendsto.neg ?_
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ φ ‖katoExtGrad ω u gradU x‖ * ‖W1p.gradient ψ_top x‖)
        hmeas_zeta_univ hint_ψ (fun m ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ kato_tendsto_zeta_mul (ω := ω) (u := u)
          (G := fun x ↦ inner ℝ (phiLaplaceVec φ (katoExtGrad ω u gradU x)) (W1p.gradient ψ_top x))
          x fun hx ↦ by
          rw [katoExtGrad_of_notMem hx, phiLaplaceVec_zero, inner_zero_left])
      rw [norm_mul, Real.norm_of_nonneg (katoZeta_nonneg m _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (katoZeta_le_one m _)).trans
        ((norm_inner_le_norm _ _).trans_eq (by rw [norm_phiLaplaceVec hφ0 hφ_nn]))
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall fun m ↦
      kato_weak_ineq_step hφ hsol ψ_top hR hM_ψ_nn hψ_top_bdd hψ_top_supp hψ_top_nn hgradψ_supp
        hint_ψ m (test_m m) (htest_nonneg_cpt m) (htest_val_explicit m) (htest_grad_explicit m)
        (hint_zeta_flux_top m))

end KatoExtension

end

end Papers.arxiv_2212_13493
