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

public import PaperLib.Analysis.NonlinearPotentialPDE.LiaoSemicontinuity
public import Papers.arxiv_2212_13493.Defs
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Weak Comparison Principle and Radial Essential Supremum

Formalization of Lemma 3.1 and the radial essential supremum $M(r)$ from Section 3 of
A. A. Kon'kov's *On Blow-up Conditions for Solutions of Differential Inequalities with
$\varphi$-Laplacian* (`arXiv:2212.13493`):

* `Papers.«arxiv-2212.13493».leOnBoundary_iff_posPart_mem_of_isBounded`: characterization of
  $u_1 \le u_2$ on $\partial\omega$ via $(u_1 - u_2)^+ \in \mathring{W}_1^1(\omega)$ on bounded
  domains.
* `Papers.«arxiv-2212.13493».lemma_3_1`: weak comparison principle (`\label{l3.1}`, eqs.
  `(l3.1.1)`–`(l3.1.3)`).
* `Papers.«arxiv-2212.13493».essSupBall`, `Papers.«arxiv-2212.13493».essSupBall_nonneg`,
  `Papers.«arxiv-2212.13493».essSupBall_mono`, `Papers.«arxiv-2212.13493».ae_le_essSupBall`,
  `Papers.«arxiv-2212.13493».essSupBall_leftContinuous`,
  `Papers.«arxiv-2212.13493».ae_eq_zero_of_essSupBall_eq_zero`: radial essential supremum
  $M(r) = \mathrm{ess\,sup}_{\Omega \cap B_r} u$ and its left-continuity.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Lemma 3.1 (`\label{l3.1}`, lines 945–1057): `lemma_3_1`.
* Radial essential supremum $M(r)$ (lines 1308–1324): `essSupBall`,
  `essSupBall_leftContinuous`, `ae_eq_zero_of_essSupBall_eq_zero`.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2212_13493

open TauCeti

@[expose] public section

/-! ### 1. Boundary ordering on bounded domains and Lemma 3.1 -/

section Comparison

variable {n : ℕ}

private theorem leOnBoundary_congr_ae {ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₁ u₁' u₂ u₂' : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : u₁ =ᵐ[volume.restrict ω] u₁') (h₂ : u₂ =ᵐ[volume.restrict ω] u₂') :
    LeOnBoundary ω u₁ u₂ ↔ LeOnBoundary ω u₁' u₂' := by
  constructor <;> intro h γ hγ hcpt <;> obtain ⟨w, hw⟩ := h γ hγ hcpt <;> refine ⟨w, ?_⟩
  · filter_upwards [hw, h₁, h₂] with x hx hx₁ hx₂
    rw [hx, hx₁, hx₂]
  · filter_upwards [hw, h₁, h₂] with x hx hx₁ hx₂
    rw [hx, ← hx₁, ← hx₂]

/-- On a bounded open set $\omega \subset \mathbb{R}^n$, $u_1 \le u_2$ on $\partial\omega$ holds
if and only if $(u_1 - u_2)^+ \in \mathring{W}_1^1(\omega)$. -/
theorem leOnBoundary_iff_posPart_mem_of_isBounded
    {ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hω : Bornology.IsBounded (ω : Set (EuclideanSpace ℝ (Fin n))))
    (w₁ w₂ : W1p volume ω 1) :
    LeOnBoundary ω (W1p.value w₁) (W1p.value w₂) ↔
      W1p.posPart (by norm_num) (w₁ - w₂) ∈ w1p0Submodule volume ω 1 := by
  have hpos_val : W1p.value (W1p.posPart (by norm_num) (w₁ - w₂)) =ᵐ[volume.restrict ω]
      fun x ↦ max (W1p.value w₁ x - W1p.value w₂ x) 0 := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (w₁ - w₂)), W1p.value_sub_ae w₁ w₂] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply]
  constructor
  · intro hbdry
    obtain ⟨R, hωR⟩ := hω.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨γ, _, hγ, _, hγ1, hcpt, _, _, _⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_contDiff_cutoff_with_bounds
        isOpen_univ (subset_univ _)
    obtain ⟨v, hv⟩ := hbdry γ hγ hcpt
    have heq_val : W1p.value (v : W1p volume ω 1) =
        W1p.value (W1p.posPart (by norm_num) (w₁ - w₂)) := by
      refine Lp.ext ?_
      filter_upwards [hv, hpos_val, ae_restrict_mem ω.isOpen.measurableSet] with x hxv hxp hxω
      have hγx : γ x = 1 :=
        mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hγ1 (hωR hxω))))
      rw [hxv, hxp, hγx, one_mul]
    rw [← W1p.ext_value heq_val]
    exact v.2
  · intro hmem γ hγ hcpt
    obtain ⟨M, hM_nn, hγM, hgradM⟩ :=
      (hγ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
    let prod : W1p volume ω 1 :=
      W1p.contDiffSMul γ hγ hM_nn (fun x _ ↦ hγM x) (fun x _ ↦ hgradM x)
        (W1p.posPart (by norm_num) (w₁ - w₂))
    refine ⟨⟨prod, W1p.contDiffSMul_mem_w1p0Submodule hγ hM_nn
      (fun x _ ↦ hγM x) (fun x _ ↦ hgradM x) hmem⟩, ?_⟩
    filter_upwards [W1p.value_contDiffSMul_ae hγ hM_nn (fun x _ ↦ hγM x) (fun x _ ↦ hgradM x)
      (W1p.posPart (by norm_num) (w₁ - w₂)), hpos_val] with x hxp hxv
    rw [hxp, smul_eq_mul, hxv]

private theorem w1p0_eq_zero_of_gradient_eq_zero_of_isBounded [NeZero n]
    {ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hω : Bornology.IsBounded (ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume ω 1} (hu : u ∈ w1p0Submodule volume ω 1)
    (hg : W1p.gradient u = 0) : u = 0 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    obtain ⟨R, hωR⟩ := hω.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
    have hP := TauCeti.PDE.supportsPPoincare_of_subset_ball (p := (1 : ENNReal))
      (c := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (R := max R 0) (le_max_right R 0)
      (hωR.trans (Metric.ball_subset_ball (le_max_left R 0)))
    exact hP.eq_zero_of_gradient_eq_zero hu hg

/-- Lemma 3.1 (`\label{l3.1}`, `main.tex:945-1057`): weak comparison principle on a bounded
open set $\omega \subset \mathbb{R}^n$ for $\mathcal{L}_\varphi u_1 \ge \rho(x, u_1)$ and
$\mathcal{L}_\varphi u_2 \le \rho(x, u_2)$ with $u_1 \le u_2$ on $\partial\omega$. -/
theorem lemma_3_1 [NeZero n] {ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hω : Bornology.IsBounded (ω : Set (EuclideanSpace ℝ (Fin n))))
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hρ_mono : ∀ x ∈ (ω : Set (EuclideanSpace ℝ (Fin n))), Monotone (ρ x))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU₁ gradU₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (w₁ w₂ : W1p volume ω 1)
    (hw₁ : W1p.value w₁ =ᵐ[volume.restrict ω] u₁)
    (hw₂ : W1p.value w₂ =ᵐ[volume.restrict ω] u₂)
    (hg₁ : W1p.gradient w₁ =ᵐ[volume.restrict ω] gradU₁)
    (hg₂ : W1p.gradient w₂ =ᵐ[volume.restrict ω] gradU₂)
    (hsub : IsWeakPhiSuperSol ω φ ρ u₁ gradU₁)
    (hsup : IsWeakPhiSubSol ω φ ρ u₂ gradU₂)
    (hbdry : LeOnBoundary ω u₁ u₂)
    (hφ_int : ∀ i j : Fin 2,
      IntegrableOn (fun x ↦ φ ‖(if i = 0 then gradU₁ else gradU₂) x‖ *
        ‖(if j = 0 then gradU₁ else gradU₂) x‖) ω volume)
    (hρ_int : ∀ i j : Fin 2,
      IntegrableOn (fun x ↦ ρ x ((if i = 0 then u₁ else u₂) x) *
        (if j = 0 then u₁ else u₂) x) ω volume) :
    ∀ᵐ x ∂volume.restrict ω, u₁ x ≤ u₂ x := by
  have hbdry' : LeOnBoundary ω (W1p.value w₁) (W1p.value w₂) :=
    (leOnBoundary_congr_ae hw₁ hw₂).mpr hbdry
  have hψ_mem : W1p.posPart (by norm_num) (w₁ - w₂) ∈ w1p0Submodule volume ω 1 :=
    (leOnBoundary_iff_posPart_mem_of_isBounded hω w₁ w₂).mp hbdry'
  let ψw : W1p volume ω 1 := W1p.posPart (by norm_num) (w₁ - w₂)
  let ψ : W1p0 volume ω 1 := ⟨ψw, hψ_mem⟩
  have hψ_val : W1p.value ψw =ᵐ[volume.restrict ω] fun x ↦ max (u₁ x - u₂ x) 0 := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (w₁ - w₂)), W1p.value_sub_ae w₁ w₂,
      hw₁, hw₂] with x hx1 hx2 hxu1 hxu2
    rw [hx1, hx2, Pi.sub_apply, hxu1, hxu2]
  have hgsub_ae : W1p.gradient (w₁ - w₂) =ᵐ[volume.restrict ω] fun x ↦ gradU₁ x - gradU₂ x := by
    rw [W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (W1p.gradient w₁) (W1p.gradient w₂), hg₁, hg₂] with x hx h1 h2
    rw [hx, Pi.sub_apply, h1, h2]
  have hψ_grad : W1p.gradient ψw =ᵐ[volume.restrict ω]
      fun x ↦ if u₂ x < u₁ x then gradU₁ x - gradU₂ x else 0 := by
    filter_upwards [W1p.gradient_posPart_ae (by norm_num) (w₁ - w₂),
      W1p.value_sub_ae w₁ w₂, hgsub_ae, hw₁, hw₂]
      with x hgx hvx hgsub hxu1 hxu2
    rw [hgx]
    have hlt : (0 < W1p.value (w₁ - w₂) x) ↔ (u₂ x < u₁ x) := by
      rw [hvx, Pi.sub_apply, hxu1, hxu2]; exact sub_pos
    by_cases h : u₂ x < u₁ x
    · have h' : x ∈ {x | 0 < W1p.value (w₁ - w₂) x} := hlt.mpr h
      rw [Set.indicator_of_mem h']
      simp only [h, ↓reduceIte]
      exact hgsub
    · have h' : x ∉ {x | 0 < W1p.value (w₁ - w₂) x} := fun hm ↦ h (hlt.mp hm)
      rw [Set.indicator_of_notMem h']
      simp only [h, ↓reduceIte]
  obtain ⟨R, hωR⟩ := hω.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hψ_test : IsNonnegCompactTestFun ω ψ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hm1 := hsub.2.1 R' hR'
      have hm2 := hsup.2.1 R' hR'
      have hne1 : eLpNormEssSup u₁ (volume.restrict (omegaBall ω R')) ≠ ⊤ := by
        rw [coe_omegaBall, ← eLpNorm_exponent_top hm1.aestronglyMeasurable]
        exact hm1.eLpNorm_lt_top.ne
      have hne2 : eLpNormEssSup u₂ (volume.restrict (omegaBall ω R')) ≠ ⊤ := by
        rw [coe_omegaBall, ← eLpNorm_exponent_top hm2.aestronglyMeasurable]
        exact hm2.eLpNorm_lt_top.ne
      set M₁ := (eLpNormEssSup u₁ (volume.restrict (omegaBall ω R'))).toReal
      set M₂ := (eLpNormEssSup u₂ (volume.restrict (omegaBall ω R'))).toReal
      refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (M₁ + M₂) ?_
      have hae_sub : ∀ᵐ x ∂volume.restrict (ω : Set (EuclideanSpace ℝ (Fin n))),
          x ∈ (omegaBall ω R' : Set (EuclideanSpace ℝ (Fin n))) →
            ‖u₁ x‖ ≤ M₁ ∧ ‖u₂ x‖ ≤ M₂ := by
        have h1 : ∀ᵐ x ∂volume, x ∈ (omegaBall ω R' : Set _) → ‖u₁ x‖ ≤ M₁ := by
          refine (ae_restrict_iff' (omegaBall (n := n) ω R').isOpen.measurableSet).mp ?_
          filter_upwards [ae_le_eLpNormEssSup (f := u₁) (μ := volume.restrict (omegaBall ω R'))]
            with x hx
          rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono hne1 hx
        have h2 : ∀ᵐ x ∂volume, x ∈ (omegaBall ω R' : Set _) → ‖u₂ x‖ ≤ M₂ := by
          refine (ae_restrict_iff' (omegaBall (n := n) ω R').isOpen.measurableSet).mp ?_
          filter_upwards [ae_le_eLpNormEssSup (f := u₂) (μ := volume.restrict (omegaBall ω R'))]
            with x hx
          rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono hne2 hx
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hx1 hx2 hxb
        exact ⟨hx1 hxb, hx2 hxb⟩
      filter_upwards [hψ_val, hae_sub, ae_restrict_mem ω.isOpen.measurableSet]
        with x hxv hxb hxω
      have hxb' : x ∈ (omegaBall ω R' : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨hxω, Metric.ball_subset_ball (by linarith [le_max_left R 0]) (hωR hxω)⟩
      obtain ⟨hb1, hb2⟩ := hxb hxb'
      rw [hxv, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      have h1' : u₁ x ≤ M₁ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb1)
      have h2' : -u₂ x ≤ M₂ := (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hb2)
      exact max_le (by linarith) (by positivity)
    · refine ⟨R', hR', ?_⟩
      filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with x hxω hxR'
      exact False.elim (hxR' (Metric.ball_subset_ball (by linarith [le_max_left R 0]) (hωR hxω)))
    · filter_upwards [hψ_val] with x hxv
      rw [hxv]; exact le_max_right _ _
  have hω_sub : (ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (omegaBall ω R' : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    ⟨hx, Metric.ball_subset_ball (by linarith [le_max_left R 0]) (hωR hx)⟩
  have hφ_ext_cont : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
    (IsPhiProfile.continuousOn_Ici hφ).comp_continuous (continuous_id.max continuous_const)
      fun t ↦ le_max_right t 0
  have haesm_g1 : AEStronglyMeasurable gradU₁ (volume.restrict ω) :=
    (Lp.aestronglyMeasurable (W1p.gradient w₁)).congr hg₁
  have haesm_g2 : AEStronglyMeasurable gradU₂ (volume.restrict ω) :=
    (Lp.aestronglyMeasurable (W1p.gradient w₂)).congr hg₂
  have haesm_φg1 : AEStronglyMeasurable (fun x ↦ φ ‖gradU₁ x‖) (volume.restrict ω) := by
    have heq : (fun x ↦ φ ‖gradU₁ x‖) = fun x ↦ φ (max ‖gradU₁ x‖ 0) := by
      ext x; rw [max_eq_left (norm_nonneg _)]
    rw [heq]; exact hφ_ext_cont.comp_aestronglyMeasurable haesm_g1.norm
  have haesm_φg2 : AEStronglyMeasurable (fun x ↦ φ ‖gradU₂ x‖) (volume.restrict ω) := by
    have heq : (fun x ↦ φ ‖gradU₂ x‖) = fun x ↦ φ (max ‖gradU₂ x‖ 0) := by
      ext x; rw [max_eq_left (norm_nonneg _)]
    rw [heq]; exact hφ_ext_cont.comp_aestronglyMeasurable haesm_g2.norm
  have hint_g1_self : IntegrableOn (fun x ↦ φ ‖gradU₁ x‖ * ‖gradU₁ x‖) ω volume := by
    simpa using hφ_int 0 0
  have hint_g1_g2 : IntegrableOn (fun x ↦ φ ‖gradU₁ x‖ * ‖gradU₂ x‖) ω volume := by
    simpa using hφ_int 0 1
  have hint_g2_g1 : IntegrableOn (fun x ↦ φ ‖gradU₂ x‖ * ‖gradU₁ x‖) ω volume := by
    simpa using hφ_int 1 0
  have hint_g2_self : IntegrableOn (fun x ↦ φ ‖gradU₂ x‖ * ‖gradU₂ x‖) ω volume := by
    simpa using hφ_int 1 1
  have hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun t ht ↦ IsPhiProfile.map_nonneg hφ ht
  have hint_grad1 : IntegrableOn (fun x ↦ φ ‖gradU₁ x‖ * ‖W1p.gradient ψw x‖) ω volume := by
    refine (hint_g1_self.add hint_g1_g2).mono'
      (haesm_φg1.mul (Lp.aestronglyMeasurable _).norm) ?_
    filter_upwards [hψ_grad] with x hgx
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _)), hgx]
    split_ifs with hlt
    · calc φ ‖gradU₁ x‖ * ‖gradU₁ x - gradU₂ x‖
          ≤ φ ‖gradU₁ x‖ * (‖gradU₁ x‖ + ‖gradU₂ x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hφ_nn _ (norm_nonneg _))
        _ = φ ‖gradU₁ x‖ * ‖gradU₁ x‖ + φ ‖gradU₁ x‖ * ‖gradU₂ x‖ := by ring
    · simp only [norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))
  have hint_grad2 : IntegrableOn (fun x ↦ φ ‖gradU₂ x‖ * ‖W1p.gradient ψw x‖) ω volume := by
    refine (hint_g2_g1.add hint_g2_self).mono'
      (haesm_φg2.mul (Lp.aestronglyMeasurable _).norm) ?_
    filter_upwards [hψ_grad] with x hgx
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _)), hgx]
    split_ifs with hlt
    · calc φ ‖gradU₂ x‖ * ‖gradU₁ x - gradU₂ x‖
          ≤ φ ‖gradU₂ x‖ * (‖gradU₁ x‖ + ‖gradU₂ x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hφ_nn _ (norm_nonneg _))
        _ = φ ‖gradU₂ x‖ * ‖gradU₁ x‖ + φ ‖gradU₂ x‖ * ‖gradU₂ x‖ := by ring
    · simp only [norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))
        (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))
  have h1 := hsub.2.2.2.2 ψ hψ_test hint_grad1
  have h2 := hsup.2.2.2.2 ψ hψ_test hint_grad2
  have hint_lhs1 : IntegrableOn
      (fun x ↦ inner ℝ (phiLaplaceVec φ (gradU₁ x)) (W1p.gradient ψw x)) ω volume := by
    refine hint_grad1.mono' ?_ ?_
    · refine AEStronglyMeasurable.inner ?_ (Lp.aestronglyMeasurable _)
      rw [show (fun x ↦ phiLaplaceVec φ (gradU₁ x)) =
          fun x ↦ (φ ‖gradU₁ x‖ * ‖gradU₁ x‖⁻¹) • gradU₁ x by
        ext x; rw [phiLaplaceVec_def, div_eq_mul_inv]]
      exact (haesm_φg1.mul (AEStronglyMeasurable.inv₀ haesm_g1.norm)).smul haesm_g1
    · filter_upwards with x
      calc ‖inner ℝ (phiLaplaceVec φ (gradU₁ x)) (W1p.gradient ψw x)‖
          ≤ ‖phiLaplaceVec φ (gradU₁ x)‖ * ‖W1p.gradient ψw x‖ := abs_real_inner_le_norm _ _
        _ = φ ‖gradU₁ x‖ * ‖W1p.gradient ψw x‖ := by
            rw [norm_phiLaplaceVec (IsPhiProfile.map_zero hφ) hφ_nn]
  have hint_lhs2 : IntegrableOn
      (fun x ↦ inner ℝ (phiLaplaceVec φ (gradU₂ x)) (W1p.gradient ψw x)) ω volume := by
    refine hint_grad2.mono' ?_ ?_
    · refine AEStronglyMeasurable.inner ?_ (Lp.aestronglyMeasurable _)
      rw [show (fun x ↦ phiLaplaceVec φ (gradU₂ x)) =
          fun x ↦ (φ ‖gradU₂ x‖ * ‖gradU₂ x‖⁻¹) • gradU₂ x by
        ext x; rw [phiLaplaceVec_def, div_eq_mul_inv]]
      exact (haesm_φg2.mul (AEStronglyMeasurable.inv₀ haesm_g2.norm)).smul haesm_g2
    · filter_upwards with x
      calc ‖inner ℝ (phiLaplaceVec φ (gradU₂ x)) (W1p.gradient ψw x)‖
          ≤ ‖phiLaplaceVec φ (gradU₂ x)‖ * ‖W1p.gradient ψw x‖ := abs_real_inner_le_norm _ _
        _ = φ ‖gradU₂ x‖ * ‖W1p.gradient ψw x‖ := by
            rw [norm_phiLaplaceVec (IsPhiProfile.map_zero hφ) hφ_nn]
  have hint_rhs1 : IntegrableOn (fun x ↦ ρ x (u₁ x) * W1p.value ψw x) ω volume := by
    have h00 : IntegrableOn (fun x ↦ ρ x (u₁ x) * u₁ x) ω volume := by simpa using hρ_int 0 0
    have h01 : IntegrableOn (fun x ↦ ρ x (u₁ x) * u₂ x) ω volume := by simpa using hρ_int 0 1
    refine (h00.norm.add h01.norm).mono'
      (((hsub.2.2.1 R' hR').aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hω_sub le_rfl)).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hψ_val] with x hxv
    rw [hxv, norm_mul]
    by_cases hlt : u₂ x < u₁ x
    · rw [max_eq_left (by linarith)]
      simp only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), mul_sub, Pi.add_apply, abs_mul]
      linarith [le_abs_self (ρ x (u₁ x)), le_abs_self (u₁ x), neg_le_abs (u₂ x),
        mul_nonneg (abs_nonneg (ρ x (u₁ x))) (sub_nonneg.mpr (le_abs_self (u₁ x))),
        mul_nonneg (abs_nonneg (ρ x (u₁ x))) (sub_nonneg.mpr (neg_le_abs (u₂ x)))]
    · rw [max_eq_right (by linarith), norm_zero, mul_zero]
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hint_rhs2 : IntegrableOn (fun x ↦ ρ x (u₂ x) * W1p.value ψw x) ω volume := by
    have h10 : IntegrableOn (fun x ↦ ρ x (u₂ x) * u₁ x) ω volume := by simpa using hρ_int 1 0
    have h11 : IntegrableOn (fun x ↦ ρ x (u₂ x) * u₂ x) ω volume := by simpa using hρ_int 1 1
    refine (h10.norm.add h11.norm).mono'
      (((hsup.2.2.1 R' hR').aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hω_sub le_rfl)).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hψ_val] with x hxv
    rw [hxv, norm_mul]
    by_cases hlt : u₂ x < u₁ x
    · rw [max_eq_left (by linarith)]
      simp only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), mul_sub, Pi.add_apply, abs_mul]
      linarith [mul_nonneg (abs_nonneg (ρ x (u₂ x))) (sub_nonneg.mpr (le_abs_self (u₁ x))),
        mul_nonneg (abs_nonneg (ρ x (u₂ x))) (sub_nonneg.mpr (neg_le_abs (u₂ x)))]
    · rw [max_eq_right (by linarith), norm_zero, mul_zero]
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmono_int :
      ∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU₁ x) - phiLaplaceVec φ (gradU₂ x))
        (W1p.gradient ψw x) ≤
      ∫ x in (ω : Set _), (ρ x (u₂ x) - ρ x (u₁ x)) * W1p.value ψw x := by
    have hsub_lhs :
        ∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU₁ x) - phiLaplaceVec φ (gradU₂ x))
          (W1p.gradient ψw x) =
        (∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU₁ x)) (W1p.gradient ψw x)) -
        (∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU₂ x)) (W1p.gradient ψw x)) := by
      rw [← integral_sub hint_lhs1 hint_lhs2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact inner_sub_left _ _ _
    have hsub_rhs :
        ∫ x in (ω : Set _), (ρ x (u₂ x) - ρ x (u₁ x)) * W1p.value ψw x =
        (∫ x in (ω : Set _), ρ x (u₂ x) * W1p.value ψw x) -
        (∫ x in (ω : Set _), ρ x (u₁ x) * W1p.value ψw x) := by
      rw [← integral_sub hint_rhs2 hint_rhs1]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    linarith
  have hrhs_nonpos :
      ∫ x in (ω : Set _), (ρ x (u₂ x) - ρ x (u₁ x)) * W1p.value ψw x ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hψ_val, ae_restrict_mem ω.isOpen.measurableSet] with x hxv hxω
    simp only [Pi.zero_apply, hxv]
    by_cases hlt : u₂ x < u₁ x
    · have hρle : ρ x (u₂ x) ≤ ρ x (u₁ x) := hρ_mono x hxω hlt.le
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hρle) (le_max_right _ _)
    · rw [max_eq_right (by linarith), mul_zero]
  have hlhs_nonneg : ∀ᵐ x ∂volume.restrict ω,
      0 ≤ inner ℝ (phiLaplaceVec φ (gradU₁ x) - phiLaplaceVec φ (gradU₂ x))
        (W1p.gradient ψw x) := by
    filter_upwards [hψ_grad] with x hgx
    rw [hgx]
    split_ifs with hlt
    · exact IsPhiProfile.nonneg_vec hφ _ _
    · simp
  have hlhs_zero :
      ∫ x in (ω : Set _), inner ℝ (phiLaplaceVec φ (gradU₁ x) - phiLaplaceVec φ (gradU₂ x))
        (W1p.gradient ψw x) = 0 :=
    le_antisymm (hmono_int.trans hrhs_nonpos) (integral_nonneg_of_ae hlhs_nonneg)
  have hae_inner_zero : ∀ᵐ x ∂volume.restrict ω,
      inner ℝ (phiLaplaceVec φ (gradU₁ x) - phiLaplaceVec φ (gradU₂ x))
        (W1p.gradient ψw x) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hlhs_nonneg ((hint_lhs1.sub hint_lhs2).congr
      (.of_forall fun x ↦ (inner_sub_left _ _ _).symm))).mp hlhs_zero
  have hgrad_zero : W1p.gradient ψw = 0 := by
    refine Lp.ext ?_
    filter_upwards [hψ_grad, hae_inner_zero, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n))
      1 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin n))))] with x hgx hix hz0
    rw [hgx, hz0]
    split_ifs with hlt
    · rw [hgx] at hix
      simp only [hlt, ↓reduceIte] at hix
      by_contra hne
      exact (IsPhiProfile.strictMono_vec hφ (sub_ne_zero.mp hne)).ne' hix
    · rfl
  have hψw_zero : ψw = 0 := w1p0_eq_zero_of_gradient_eq_zero_of_isBounded hω hψ_mem hgrad_zero
  have hψ_val_zero : W1p.value ψw =ᵐ[volume.restrict ω] 0 := by
    rw [hψw_zero]
    have h0 : W1p.value (0 : W1p volume ω 1) = 0 := by rw [← W1p.valueL_apply, map_zero]
    rw [h0]
    exact Lp.coeFn_zero ℝ 1 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin n))))
  filter_upwards [hψ_val, hψ_val_zero] with x hxv hxz
  rw [hxv, Pi.zero_apply, max_eq_right_iff] at hxz
  linarith

end Comparison

/-! ### 2. Radial essential supremum $M(r)$ (`main.tex:1310-1324`) -/

section EssSupBall

variable {n : ℕ}

/-- Radial essential supremum $M(r) = \mathrm{ess\,sup}_{\Omega \cap B_r} u$
(`main.tex:1310-1319`), defined via `TauCeti.PDE.essSupOnReal` of $\max(u, 0)$. -/
noncomputable def essSupBall (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  TauCeti.PDE.essSupOnReal (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n)))
    (fun x ↦ max (u x) 0)

theorem essSupBall_def (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    essSupBall Ω u r =
      TauCeti.PDE.essSupOnReal (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ max (u x) 0) := rfl

theorem essSupBall_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℝ}
    (hne : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 ≤ essSupBall Ω u r := by
  have hvol : volume (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    (omegaBall Ω r).isOpen.measure_ne_zero volume hne
  rw [essSupBall_def, TauCeti.PDE.essSupOnReal_def]
  by_cases hne_set :
      {c : ℝ | ∀ᵐ x ∂volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))),
        max (u x) 0 ≤ c}.Nonempty
  · refine le_csInf hne_set fun c hc ↦ ?_
    have hres : volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
      simpa [Measure.restrict_eq_zero] using hvol
    have : NeZero (volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n)))) := ⟨hres⟩
    have hc' : ∀ᵐ x ∂volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))),
        max (u x) 0 ≤ c := hc
    obtain ⟨x, hx⟩ := hc'.exists
    exact (le_max_right (u x) 0).trans hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne_set
    rw [hne_set, Real.sInf_empty]

theorem ae_le_essSupBall {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))),
      u x ≤ essSupBall Ω u r := by
  have hm := hu r hr
  have hne : eLpNormEssSup u (volume.restrict (omegaBall Ω r)) ≠ ⊤ := by
    rw [coe_omegaBall, ← eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact hm.eLpNorm_lt_top.ne
  set M := (eLpNormEssSup u (volume.restrict (omegaBall Ω r))).toReal
  have hup : ∃ M' : ℝ, ∀ᵐ x ∂volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))),
      max (u x) 0 ≤ M' := by
    refine ⟨max M 0, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (omegaBall Ω r))] with x hx
    have hxb : ‖u x‖ ≤ M := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      exact ENNReal.toReal_mono hne hx
    exact max_le_max ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hxb)) le_rfl
  filter_upwards [TauCeti.PDE.ae_le_essSupOnReal hup] with x hx
  exact (le_max_left _ _).trans hx

theorem essSupBall_mono {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₁₂ : r₁ ≤ r₂)
    (hne : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ := by
  have hm := hu r₂ hr₂
  have hne2 : eLpNormEssSup u (volume.restrict (omegaBall Ω r₂)) ≠ ⊤ := by
    rw [coe_omegaBall, ← eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact hm.eLpNorm_lt_top.ne
  set M := (eLpNormEssSup u (volume.restrict (omegaBall Ω r₂))).toReal
  have hup : ∃ M' : ℝ, ∀ᵐ x ∂volume.restrict (omegaBall Ω r₂ : Set (EuclideanSpace ℝ (Fin n))),
      max (u x) 0 ≤ M' := by
    refine ⟨max M 0, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (omegaBall Ω r₂))] with x hx
    have hxb : ‖u x‖ ≤ M := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      exact ENNReal.toReal_mono hne2 hx
    exact max_le_max ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hxb)) le_rfl
  have hsub : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (omegaBall Ω r₂ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ ⟨hx.1, Metric.ball_subset_ball hr₁₂ hx.2⟩
  exact TauCeti.PDE.essSupOnReal_mono_subset hsub
    ((omegaBall Ω r₁).isOpen.measure_pos volume hne) hup

private theorem essSupBall_lt_of_not_ae_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {r M' : ℝ} (hne : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hlt : M' < essSupBall Ω u r) :
    volume ((omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | M' < max (u x) 0}) ≠ 0 := by
  intro hnull
  have hvol : volume (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    (omegaBall Ω r).isOpen.measure_ne_zero volume hne
  have hae : ∀ᵐ x ∂volume.restrict (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))),
      max (u x) 0 ≤ M' := by
    rw [ae_restrict_iff' (omegaBall (n := n) Ω r).isOpen.measurableSet]
    have hcomp : ((omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | M' < max (u x) 0})ᶜ ∈
        ae volume := compl_mem_ae_iff.mpr hnull
    filter_upwards [hcomp] with x hx hxω
    by_contra hgt
    exact hx ⟨hxω, not_le.mp hgt⟩
  exact not_le_of_gt hlt (TauCeti.PDE.essSupOnReal_le_of_ae_le hvol hae)

theorem essSupBall_leftContinuous {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    {r : ℝ} (hr : 0 < r)
    (hne : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Filter.Tendsto (essSupBall Ω u) (𝓝[<] r) (𝓝 (essSupBall Ω u r)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_lt : ‖x₀‖ < r := by
    rw [coe_omegaBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right] at hx₀
    exact hx₀.2
  set r_base := (‖x₀‖ + r) / 2
  have hr_base_lt : r_base < r := by dsimp [r_base]; linarith
  have hr_base_pos : 0 < r_base := by dsimp [r_base]; linarith [norm_nonneg x₀]
  have hne_ge : ∀ ρ : ℝ, r_base ≤ ρ →
      (omegaBall Ω ρ : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    intro ρ hρ
    refine ⟨x₀, ?_⟩
    rw [coe_omegaBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨hx₀.1, ?_⟩
    dsimp [r_base] at hρ
    linarith
  rw [tendsto_order]
  refine ⟨fun M' hM' ↦ ?_, fun M' hM' ↦ ?_⟩
  · set M'' := (M' + essSupBall Ω u r) / 2
    have hM'_lt : M' < M'' := by dsimp [M'']; linarith
    have hM''_lt : M'' < essSupBall Ω u r := by dsimp [M'']; linarith
    have hpos := essSupBall_lt_of_not_ae_le ⟨x₀, hx₀⟩ hM''_lt
    let ρseq : ℕ → ℝ := fun k ↦ r * (1 - 1 / (k + 2 : ℝ))
    have hρseq_lt : ∀ k, ρseq k < r := by
      intro k
      have hposk : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
      dsimp [ρseq]; nlinarith
    have hρseq_pos : ∀ k, 0 < ρseq k := by
      intro k
      have hk : 1 / (k + 2 : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp [ρseq]; nlinarith
    have hunion : ((omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | M'' < max (u x) 0}) ⊆
        ⋃ k : ℕ, ((omegaBall Ω (ρseq k) : Set (EuclideanSpace ℝ (Fin n))) ∩
          {x | M'' < max (u x) 0}) := by
      intro x ⟨hxωr, hxM⟩
      have hx_norm : ‖x‖ < r := by
        rw [coe_omegaBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right] at hxωr
        exact hxωr.2
      obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - ‖x‖))
      refine Set.mem_iUnion.mpr ⟨k, ?_, hxM⟩
      rw [coe_omegaBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      refine ⟨hxωr.1, ?_⟩
      have hsub_pos : 0 < r - ‖x‖ := sub_pos.mpr hx_norm
      have hk1 : r < (k + 2 : ℝ) * (r - ‖x‖) := by
        have hk' : r / (r - ‖x‖) < k + 2 := hk.trans (by linarith)
        exact (div_lt_iff₀ hsub_pos).mp hk'
      dsimp [ρseq]
      have hk2 : 1 / (k + 2 : ℝ) * r < r - ‖x‖ := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hex_k : ∃ k : ℕ, volume ((omegaBall Ω (ρseq k) : Set (EuclideanSpace ℝ (Fin n))) ∩
        {x | M'' < max (u x) 0}) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpos (measure_mono_null hunion (measure_iUnion_null hall))
    obtain ⟨k, hk_ne⟩ := hex_k
    set r_low := max (ρseq k) r_base
    have hr_low_lt : r_low < r := max_lt (hρseq_lt k) hr_base_lt
    filter_upwards [Ioo_mem_nhdsLT hr_low_lt] with ρ hρ
    have hρ_ge_k : ρseq k ≤ ρ := (le_max_left _ _).trans hρ.1.le
    have hρ_ge_base : r_base ≤ ρ := (le_max_right _ _).trans hρ.1.le
    have hM''_le_k : M'' ≤ essSupBall Ω u (ρseq k) := by
      by_contra hlt_k
      push Not at hlt_k
      have hm := hu (ρseq k) (hρseq_pos k)
      have hne_top : eLpNormEssSup u (volume.restrict (omegaBall Ω (ρseq k))) ≠ ⊤ := by
        rw [coe_omegaBall, ← eLpNorm_exponent_top hm.aestronglyMeasurable]
        exact hm.eLpNorm_lt_top.ne
      set M := (eLpNormEssSup u (volume.restrict (omegaBall Ω (ρseq k)))).toReal
      have hae : ∀ᵐ x ∂volume.restrict (omegaBall Ω (ρseq k) : Set (EuclideanSpace ℝ (Fin n))),
          max (u x) 0 ≤ essSupBall Ω u (ρseq k) := by
        refine TauCeti.PDE.ae_le_essSupOnReal ⟨max M 0, ?_⟩
        filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (omegaBall Ω (ρseq k)))]
          with x hx
        have hxb : ‖u x‖ ≤ M := by
          rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono hne_top hx
        exact max_le_max ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hxb)) le_rfl
      rw [ae_restrict_iff' (omegaBall (n := n) Ω (ρseq k)).isOpen.measurableSet] at hae
      have hsub_null : ((omegaBall Ω (ρseq k) : Set (EuclideanSpace ℝ (Fin n))) ∩
          {x | M'' < max (u x) 0}) ⊆
          {x | ¬ (x ∈ (omegaBall Ω (ρseq k) : Set _) →
            max (u x) 0 ≤ essSupBall Ω u (ρseq k))} := by
        intro x ⟨hx1, hx2⟩ hx_imp
        exact not_le_of_gt (hlt_k.trans hx2) (hx_imp hx1)
      exact hk_ne (measure_mono_null hsub_null (ae_iff.mp hae))
    have hne_k : (omegaBall Ω (ρseq k) : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hk_ne
    exact hM'_lt.trans_le
      (hM''_le_k.trans (essSupBall_mono hu (hr_base_pos.trans_le hρ_ge_base) hρ_ge_k hne_k))
  · filter_upwards [Ioo_mem_nhdsLT hr_base_lt] with ρ hρ
    exact (essSupBall_mono hu hr hρ.2.le (hne_ge ρ hρ.1.le)).trans_lt hM'

theorem ae_eq_zero_of_essSupBall_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLploc Ω (⊤ : ENNReal) u)
    (hu_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x)
    {r₀ : ℝ} (hzero : ∀ r : ℝ, r₀ < r → essSupBall Ω u r = 0) :
    ∀ᵐ x ∂volume.restrict Ω, u x = 0 := by
  let Rseq : ℕ → ℝ := fun k ↦ max r₀ 0 + k + 1
  have hR_gt : ∀ k, r₀ < Rseq k := fun k ↦ by
    dsimp [Rseq]; linarith [le_max_left r₀ 0, Nat.cast_nonneg (α := ℝ) k]
  have hR_pos : ∀ k, 0 < Rseq k := fun k ↦ by
    dsimp [Rseq]; linarith [le_max_right r₀ 0, Nat.cast_nonneg (α := ℝ) k]
  have hae_k : ∀ k : ℕ, ∀ᵐ x ∂volume,
      x ∈ (omegaBall Ω (Rseq k) : Set (EuclideanSpace ℝ (Fin n))) → u x ≤ 0 := by
    intro k
    have h1 := ae_le_essSupBall hu (hR_pos k)
    rw [hzero (Rseq k) (hR_gt k)] at h1
    exact (ae_restrict_iff' (omegaBall (n := n) Ω (Rseq k)).isOpen.measurableSet).mp h1
  rw [← ae_all_iff] at hae_k
  have hu_nn' : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) → 0 ≤ u x :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp hu_nn
  change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), u x = 0
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hae_k, hu_nn'] with x hx_le hx_ge hxΩ
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  have hxR : x ∈ (omegaBall Ω (Rseq k) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_omegaBall, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨hxΩ, ?_⟩
    dsimp [Rseq]
    linarith [le_max_right r₀ 0]
  exact le_antisymm (hx_le k hxR) (hx_ge hxΩ)

end EssSupBall

end

end Papers.arxiv_2212_13493
