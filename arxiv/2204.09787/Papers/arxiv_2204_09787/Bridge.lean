module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v2), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Model
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Function Approximations, Emission/Bridge Operators, and Bridge Property

This module formalizes the $L^1$ emission and bridge integral operators $\mathbb{O}^\theta_h$ and
$\mathbb{Z}^\theta_h$, Assumptions 2.1 (`HasLinearApprox`) and 2.2 (`HasInvertibleEmission`), and
the Bridge Property (Lemma F.1) from Cai, Yang, and Wang (`arXiv:2204.09787v2`).

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.emissionOp`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.bridgeOp`: continuous $L^1$ emission and bridge
  operators $\mathbb{O}^\theta_h : L^1(\mu_{\mathcal{S}}) \to L^1(\mu_{\mathcal{O}})$ and
  $\mathbb{Z}^\theta_h : L^1(\mu_{\mathcal{O}}) \to L^1(\mu_{\mathcal{S}})$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.HasLinearApprox`: Assumption 2.1.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.HasInvertibleEmission`: Assumption 2.2.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.bridge_property`: Bridge Property
  (Lemma F.1).

## Source correspondence

* `body.tex` §2.2 (Assumptions 2.1 and 2.2).
* `appendix.tex` Lemma F.1.

## Formalization notes

* `HasLinearApprox.backward_mem_hull` formalizes $\mathcal{F}'_{\rm s} \subset \mathrm{conh}(\psi)$
  as $\mu_{\mathcal{S}}$-almost-everywhere agreement (`f =ᵐ[M.μS] g`), matching
  $L^1(\mu_{\mathcal{S}})$ densities on arbitrary measurable state spaces.
* `HasInvertibleEmission` states the bridge operator via an integral kernel $\mathcal{Z}^\theta_h$
  satisfying the pointwise column $L^1$ bound `l1_Z_le`
  ($\int_{\mathcal{S}} |\mathcal{Z}^\theta_h(s, o)|\,d\mu_{\mathcal{S}}(s) \le \gamma$, matching
  `appendix.tex:781, 1690`) and pointwise left-inversion `left_inv_on_span` on $\mathrm{span}(\psi)$
  (`appendix.tex:1482-1484`), yielding both $L^1$ operator bounds (`bridgeOp_norm_le`,
  `bridgeOp_comp_emissionOp`) and pointwise value and bridge properties.
* `bridge_property` carries the pointwise prefix-transition integrability guard `hint` for
  arbitrary individual histories $\sigma$ (discharged unconditionally at `h = 0` in
  `bridge_property_zero` and $\mu_{\mathcal{O}}$-a.e. in `Trajectory.bridge_property_ae`).
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ)

/-! ### Emission and Bridge Integral Operators -/

private lemma integrable_emit_mul {θ : Θ} {h : ℕ} {f : S → ℝ} (hf : Integrable f M.μS) :
    Integrable (fun p : S × O ↦ M.emitDensity θ h p.2 p.1 * f p.1) (M.μS.prod M.μO) := by
  have hm : AEStronglyMeasurable (fun p : S × O ↦ M.emitDensity θ h p.2 p.1 * f p.1)
      (M.μS.prod M.μO) :=
    (((M.measurable_emit θ h).comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_fst)
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
  · have he : Integrable (fun o ↦ M.emitDensity θ h o s) M.μO :=
      integrable_of_integral_eq_one (M.emit_integral θ h s)
    simpa [mul_comm] using he.const_mul (f s)
  · have hint_s : ∀ s, ∫ o : O, ‖M.emitDensity θ h o s * f s‖ ∂M.μO = ‖f s‖ := fun s ↦ by
      have heq : (fun o : O ↦ ‖M.emitDensity θ h o s * f s‖) =
          fun o : O ↦ M.emitDensity θ h o s * ‖f s‖ := funext fun o ↦ by
        rw [norm_mul, Real.norm_of_nonneg (M.emit_nonneg θ h o s)]
      rw [heq, integral_mul_const, M.emit_integral θ h s, one_mul]
    simpa only [hint_s] using hf.norm

lemma integrable_emissionFun {θ : Θ} {h : ℕ} {f : S → ℝ} (hf : Integrable f M.μS) :
    Integrable (M.emissionFun θ h f) M.μO := by
  have hp := (M.integrable_emit_mul (θ := θ) (h := h) hf).swap
  have hint := hp.integral_prod_left
  refine hint.congr (ae_of_all _ fun o ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap]
  exact (M.emissionFun_apply θ h f o).symm

lemma l1_norm_emissionFun_le {θ : Θ} {h : ℕ} {f : S → ℝ} (hf : Integrable f M.μS) :
    ∫ o, ‖M.emissionFun θ h f o‖ ∂M.μO ≤ ∫ s, ‖f s‖ ∂M.μS := by
  have hp := M.integrable_emit_mul (θ := θ) (h := h) hf
  have hswap := hp.swap
  calc ∫ o, ‖M.emissionFun θ h f o‖ ∂M.μO
      ≤ ∫ o, ∫ s, ‖M.emitDensity θ h o s * f s‖ ∂M.μS ∂M.μO := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hswap.norm.integral_prod_left) (ae_of_all _ fun o ↦ ?_)
        dsimp only
        rw [M.emissionFun_apply θ h f o]
        exact norm_integral_le_integral_norm _
    _ = ∫ s, ∫ o, ‖M.emitDensity θ h o s * f s‖ ∂M.μO ∂M.μS := by
        simpa [Function.comp] using
          integral_integral_swap (f := fun o s ↦ ‖M.emitDensity θ h o s * f s‖) hswap.norm
    _ = ∫ s, ‖f s‖ ∂M.μS := by
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        have heq : (fun o : O ↦ ‖M.emitDensity θ h o s * f s‖) =
            fun o : O ↦ M.emitDensity θ h o s * ‖f s‖ := funext fun o ↦ by
          rw [norm_mul, Real.norm_of_nonneg (M.emit_nonneg θ h o s)]
        change (∫ o : O, ‖M.emitDensity θ h o s * f s‖ ∂M.μO) = ‖f s‖
        rw [heq, integral_mul_const, M.emit_integral θ h s, one_mul]

/-- The emission operator $\mathbb{O}^\theta_h : L^1(\mu_{\mathcal{S}}) \to L^1(\mu_{\mathcal{O}})$
as a continuous linear map of norm $\le 1$. -/
def emissionOp (θ : Θ) (h : ℕ) : Lp ℝ 1 M.μS →L[ℝ] Lp ℝ 1 M.μO :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (MemLp.toLp (M.emissionFun θ h f)
          (memLp_one_iff_integrable.mpr
            (M.integrable_emissionFun (memLp_one_iff_integrable.mp (Lp.memLp f)))))
      map_add' := fun f g ↦ by
        ext1
        have hf_int : Integrable (f : S → ℝ) M.μS := memLp_one_iff_integrable.mp (Lp.memLp f)
        have hg_int : Integrable (g : S → ℝ) M.μS := memLp_one_iff_integrable.mp (Lp.memLp g)
        have hfg_int : Integrable ((f + g : Lp ℝ 1 M.μS) : S → ℝ) M.μS :=
          memLp_one_iff_integrable.mp (Lp.memLp _)
        have hmem_fg : MemLp (M.emissionFun θ h (f + g : Lp ℝ 1 M.μS)) 1 M.μO :=
          memLp_one_iff_integrable.mpr (M.integrable_emissionFun hfg_int)
        have hmem_f : MemLp (M.emissionFun θ h f) 1 M.μO :=
          memLp_one_iff_integrable.mpr (M.integrable_emissionFun hf_int)
        have hmem_g : MemLp (M.emissionFun θ h g) 1 M.μO :=
          memLp_one_iff_integrable.mpr (M.integrable_emissionFun hg_int)
        have h1 : (MemLp.toLp (M.emissionFun θ h (f + g : Lp ℝ 1 M.μS)) hmem_fg : O → ℝ) =ᵐ[M.μO]
            M.emissionFun θ h (f + g : Lp ℝ 1 M.μS) := MemLp.coeFn_toLp hmem_fg
        have h2 : (MemLp.toLp (M.emissionFun θ h f) hmem_f : O → ℝ) =ᵐ[M.μO]
            M.emissionFun θ h f := MemLp.coeFn_toLp hmem_f
        have h3 : (MemLp.toLp (M.emissionFun θ h g) hmem_g : O → ℝ) =ᵐ[M.μO]
            M.emissionFun θ h g := MemLp.coeFn_toLp hmem_g
        have hadd := Lp.coeFn_add (MemLp.toLp (M.emissionFun θ h f) hmem_f)
          (MemLp.toLp (M.emissionFun θ h g) hmem_g)
        have hfg_lp : ((f + g : Lp ℝ 1 M.μS) : S → ℝ) =ᵐ[M.μS] fun s ↦ f s + g s :=
          Lp.coeFn_add f g
        have hf_ae : ∀ᵐ o ∂M.μO, Integrable (fun s ↦ M.emitDensity θ h o s * f s) M.μS :=
          (M.integrable_emit_mul (θ := θ) (h := h) hf_int).prod_left_ae
        have hg_ae : ∀ᵐ o ∂M.μO, Integrable (fun s ↦ M.emitDensity θ h o s * g s) M.μS :=
          (M.integrable_emit_mul (θ := θ) (h := h) hg_int).prod_left_ae
        filter_upwards [h1, h2, h3, hadd, hf_ae, hg_ae] with o ho1 ho2 ho3 hoadd hfo hgo
        rw [ho1, hoadd, Pi.add_apply, ho2, ho3]
        have heq_f : (fun s ↦ M.emitDensity θ h o s * ((f + g : Lp ℝ 1 M.μS) s)) =ᵐ[M.μS]
            fun s ↦ M.emitDensity θ h o s * (f s + g s) := by
          filter_upwards [hfg_lp] with s hs; rw [hs]
        calc M.emissionFun θ h (f + g : Lp ℝ 1 M.μS) o
            = ∫ s, M.emitDensity θ h o s * ((f + g : Lp ℝ 1 M.μS) s) ∂M.μS :=
              M.emissionFun_apply θ h _ o
          _ = ∫ s, M.emitDensity θ h o s * (f s + g s) ∂M.μS := integral_congr_ae heq_f
          _ = ∫ s, (M.emitDensity θ h o s * f s + M.emitDensity θ h o s * g s) ∂M.μS := by
              congr 1; ext s; ring
          _ = M.emissionFun θ h f o + M.emissionFun θ h g o := by
              rw [integral_add hfo hgo, ← M.emissionFun_apply, ← M.emissionFun_apply]
      map_smul' := fun c f ↦ by
        ext1
        have hf_int : Integrable (f : S → ℝ) M.μS := memLp_one_iff_integrable.mp (Lp.memLp f)
        have hcf_int : Integrable ((c • f : Lp ℝ 1 M.μS) : S → ℝ) M.μS :=
          memLp_one_iff_integrable.mp (Lp.memLp _)
        have hmem_cf : MemLp (M.emissionFun θ h (c • f : Lp ℝ 1 M.μS)) 1 M.μO :=
          memLp_one_iff_integrable.mpr (M.integrable_emissionFun hcf_int)
        have hmem_f : MemLp (M.emissionFun θ h f) 1 M.μO :=
          memLp_one_iff_integrable.mpr (M.integrable_emissionFun hf_int)
        have h1 : (MemLp.toLp (M.emissionFun θ h (c • f : Lp ℝ 1 M.μS)) hmem_cf : O → ℝ) =ᵐ[M.μO]
            M.emissionFun θ h (c • f : Lp ℝ 1 M.μS) := MemLp.coeFn_toLp hmem_cf
        have h2 : (MemLp.toLp (M.emissionFun θ h f) hmem_f : O → ℝ) =ᵐ[M.μO]
            M.emissionFun θ h f := MemLp.coeFn_toLp hmem_f
        have hsm := Lp.coeFn_smul c (MemLp.toLp (M.emissionFun θ h f) hmem_f)
        have hcf_lp : ((c • f : Lp ℝ 1 M.μS) : S → ℝ) =ᵐ[M.μS] fun s ↦ c * f s := by
          filter_upwards [Lp.coeFn_smul c f] with s hs
          simpa [smul_eq_mul] using hs
        filter_upwards [h1, h2, hsm] with o ho1 ho2 hosm
        rw [ho1, RingHom.id_apply, hosm, Pi.smul_apply, smul_eq_mul, ho2]
        have heq : (fun s ↦ M.emitDensity θ h o s * ((c • f : Lp ℝ 1 M.μS) s)) =ᵐ[M.μS]
            fun s ↦ c * (M.emitDensity θ h o s * f s) := by
          filter_upwards [hcf_lp] with s hs; rw [hs]; ring
        calc M.emissionFun θ h (c • f : Lp ℝ 1 M.μS) o
            = ∫ s, M.emitDensity θ h o s * ((c • f : Lp ℝ 1 M.μS) s) ∂M.μS :=
              M.emissionFun_apply θ h _ o
          _ = ∫ s, c * (M.emitDensity θ h o s * f s) ∂M.μS := integral_congr_ae heq
          _ = c * M.emissionFun θ h f o := by
              rw [integral_const_mul, ← M.emissionFun_apply] }
    1 (fun f ↦ by
      rw [one_mul]
      have hf_int : Integrable (f : S → ℝ) M.μS := memLp_one_iff_integrable.mp (Lp.memLp f)
      have he_int : Integrable (M.emissionFun θ h f) M.μO := M.integrable_emissionFun hf_int
      have hl := M.l1_norm_emissionFun_le (θ := θ) (h := h) hf_int
      have hmem_e : MemLp (M.emissionFun θ h f) 1 M.μO :=
        memLp_one_iff_integrable.mpr he_int
      have hnorm_lhs : ‖MemLp.toLp (M.emissionFun θ h f) hmem_e‖ =
          ∫ o, ‖M.emissionFun θ h f o‖ ∂M.μO := by
        rw [Lp.norm_toLp _ hmem_e,
          eLpNorm_one_eq_lintegral_eNorm he_int.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm he_int,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_rhs : ‖f‖ = ∫ s, ‖f s‖ ∂M.μS := by
        rw [Lp.norm_def,
          eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hf_int,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      change ‖MemLp.toLp (M.emissionFun θ h f) hmem_e‖ ≤ ‖f‖
      rw [hnorm_lhs, hnorm_rhs]
      exact hl)

lemma emissionOp_coe_ae {θ : Θ} {h : ℕ} (f : Lp ℝ 1 M.μS) :
    (M.emissionOp θ h f : O → ℝ) =ᵐ[M.μO] M.emissionFun θ h f := by
  have hmem : MemLp (M.emissionFun θ h f) 1 M.μO :=
    memLp_one_iff_integrable.mpr
      (M.integrable_emissionFun (memLp_one_iff_integrable.mp (Lp.memLp f)))
  exact MemLp.coeFn_toLp hmem

private lemma integrable_bridge_mul {Z : Θ → ℕ → S → O → ℝ}
    (hZm : ∀ θ h, Measurable (fun p : S × O ↦ Z θ h p.1 p.2))
    {γ : ℝ} (hZ_bdd : ∀ θ h o, ∫ s, ‖Z θ h s o‖ ∂M.μS ≤ γ)
    (hZ_int : ∀ θ h o, Integrable (fun s ↦ Z θ h s o) M.μS)
    {θ : Θ} {h : ℕ} {g : O → ℝ} (hg : Integrable g M.μO) :
    Integrable (fun p : S × O ↦ Z θ h p.1 p.2 * g p.2) (M.μS.prod M.μO) := by
  have hm : AEStronglyMeasurable (fun p : S × O ↦ Z θ h p.1 p.2 * g p.2) (M.μS.prod M.μO) :=
    ((hZm θ h).aestronglyMeasurable).mul (hg.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun o ↦ (hZ_int θ h o).mul_const (g o), ?_⟩
  have hbound : ∀ o : O, ∫ s, ‖Z θ h s o * g o‖ ∂M.μS ≤ max γ 0 * ‖g o‖ := fun o ↦ by
    have heq : (fun s ↦ ‖Z θ h s o * g o‖) = fun s ↦ ‖Z θ h s o‖ * ‖g o‖ :=
      funext fun s ↦ norm_mul _ _
    rw [heq, integral_mul_const]
    exact mul_le_mul_of_nonneg_right ((hZ_bdd θ h o).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_norm : Integrable (fun o ↦ ∫ s, ‖Z θ h s o * g o‖ ∂M.μS) M.μO := by
    refine Integrable.mono' (hg.norm.const_mul (max γ 0)) ?_ ?_
    · exact hm.norm.prod_swap.integral_prod_right'
    · filter_upwards with o
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hbound o
  exact hint_norm

lemma integrable_bridgeFun {Z : Θ → ℕ → S → O → ℝ}
    (hZm : ∀ θ h, Measurable (fun p : S × O ↦ Z θ h p.1 p.2))
    {γ : ℝ} (hZ_bdd : ∀ θ h o, ∫ s, ‖Z θ h s o‖ ∂M.μS ≤ γ)
    (hZ_int : ∀ θ h o, Integrable (fun s ↦ Z θ h s o) M.μS)
    {θ : Θ} {h : ℕ} {g : O → ℝ} (hg : Integrable g M.μO) :
    Integrable (M.bridgeFun Z θ h g) M.μS := by
  have hint := (M.integrable_bridge_mul hZm hZ_bdd hZ_int (θ := θ) (h := h) hg).integral_prod_left
  refine hint.congr (ae_of_all _ fun s ↦ ?_)
  exact (M.bridgeFun_apply Z θ h g s).symm

lemma l1_norm_bridgeFun_le {Z : Θ → ℕ → S → O → ℝ}
    (hZm : ∀ θ h, Measurable (fun p : S × O ↦ Z θ h p.1 p.2))
    {γ : ℝ} (hZ_bdd : ∀ θ h o, ∫ s, ‖Z θ h s o‖ ∂M.μS ≤ γ)
    (hZ_int : ∀ θ h o, Integrable (fun s ↦ Z θ h s o) M.μS)
    {θ : Θ} {h : ℕ} {g : O → ℝ} (hg : Integrable g M.μO) :
    ∫ s, ‖M.bridgeFun Z θ h g s‖ ∂M.μS ≤ γ * ∫ o, ‖g o‖ ∂M.μO := by
  have hp := M.integrable_bridge_mul (θ := θ) (h := h) hZm hZ_bdd hZ_int hg
  calc ∫ s, ‖M.bridgeFun Z θ h g s‖ ∂M.μS
      ≤ ∫ s, ∫ o, ‖Z θ h s o * g o‖ ∂M.μO ∂M.μS := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hp.norm.integral_prod_left) (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [M.bridgeFun_apply Z θ h g s]
        exact norm_integral_le_integral_norm _
    _ = ∫ o, ∫ s, ‖Z θ h s o * g o‖ ∂M.μS ∂M.μO := by
        simpa [Function.comp] using
          integral_integral_swap (f := fun s o ↦ ‖Z θ h s o * g o‖) hp.norm
    _ ≤ ∫ o, γ * ‖g o‖ ∂M.μO := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (hg.norm.const_mul γ) (ae_of_all _ fun o ↦ ?_)
        have heq : (fun s ↦ ‖Z θ h s o * g o‖) = fun s ↦ ‖Z θ h s o‖ * ‖g o‖ :=
          funext fun s ↦ norm_mul _ _
        change (∫ s, ‖Z θ h s o * g o‖ ∂M.μS) ≤ γ * ‖g o‖
        rw [heq, integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hZ_bdd θ h o) (norm_nonneg _)
    _ = γ * ∫ o, ‖g o‖ ∂M.μO := integral_const_mul _ _

/-- Continuous bridge integral operator $\mathbb{Z}^\theta_h : L^1(\mu_{\mathcal{O}}) \to
L^1(\mu_{\mathcal{S}})$ with norm $\le \gamma$. -/
def bridgeOp (Z : Θ → ℕ → S → O → ℝ)
    (hZm : ∀ θ h, Measurable (fun p : S × O ↦ Z θ h p.1 p.2))
    {γ : ℝ} (_hγ : 0 ≤ γ) (hZ_bdd : ∀ θ h o, ∫ s, ‖Z θ h s o‖ ∂M.μS ≤ γ)
    (hZ_int : ∀ θ h o, Integrable (fun s ↦ Z θ h s o) M.μS)
    (θ : Θ) (h : ℕ) : Lp ℝ 1 M.μO →L[ℝ] Lp ℝ 1 M.μS :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (MemLp.toLp (M.bridgeFun Z θ h g)
          (memLp_one_iff_integrable.mpr
            (M.integrable_bridgeFun hZm hZ_bdd hZ_int
              (memLp_one_iff_integrable.mp (Lp.memLp g)))))
      map_add' := fun g₁ g₂ ↦ by
        ext1
        have hg1 : Integrable (g₁ : O → ℝ) M.μO := memLp_one_iff_integrable.mp (Lp.memLp g₁)
        have hg2 : Integrable (g₂ : O → ℝ) M.μO := memLp_one_iff_integrable.mp (Lp.memLp g₂)
        have hg12 : Integrable ((g₁ + g₂ : Lp ℝ 1 M.μO) : O → ℝ) M.μO :=
          memLp_one_iff_integrable.mp (Lp.memLp _)
        have hmem12 : MemLp (M.bridgeFun Z θ h (g₁ + g₂ : Lp ℝ 1 M.μO)) 1 M.μS :=
          memLp_one_iff_integrable.mpr (M.integrable_bridgeFun hZm hZ_bdd hZ_int hg12)
        have hmem1 : MemLp (M.bridgeFun Z θ h g₁) 1 M.μS :=
          memLp_one_iff_integrable.mpr (M.integrable_bridgeFun hZm hZ_bdd hZ_int hg1)
        have hmem2 : MemLp (M.bridgeFun Z θ h g₂) 1 M.μS :=
          memLp_one_iff_integrable.mpr (M.integrable_bridgeFun hZm hZ_bdd hZ_int hg2)
        have h12_ae : ((g₁ + g₂ : Lp ℝ 1 M.μO) : O → ℝ) =ᵐ[M.μO] fun o ↦ g₁ o + g₂ o :=
          Lp.coeFn_add g₁ g₂
        have hg1_ae : ∀ᵐ s ∂M.μS, Integrable (fun o ↦ Z θ h s o * g₁ o) M.μO :=
          (M.integrable_bridge_mul hZm hZ_bdd hZ_int hg1).prod_right_ae
        have hg2_ae : ∀ᵐ s ∂M.μS, Integrable (fun o ↦ Z θ h s o * g₂ o) M.μO :=
          (M.integrable_bridge_mul hZm hZ_bdd hZ_int hg2).prod_right_ae
        filter_upwards [MemLp.coeFn_toLp hmem12, MemLp.coeFn_toLp hmem1, MemLp.coeFn_toLp hmem2,
          Lp.coeFn_add (MemLp.toLp (M.bridgeFun Z θ h g₁) hmem1)
            (MemLp.toLp (M.bridgeFun Z θ h g₂) hmem2), hg1_ae, hg2_ae] with s hs12 hs1 hs2 hsadd
          hsf1 hsf2
        rw [hs12, hsadd, Pi.add_apply, hs1, hs2]
        have heq : (fun o ↦ Z θ h s o * ((g₁ + g₂ : Lp ℝ 1 M.μO) o)) =ᵐ[M.μO]
            fun o ↦ Z θ h s o * (g₁ o + g₂ o) := by
          filter_upwards [h12_ae] with o ho; rw [ho]
        calc M.bridgeFun Z θ h (g₁ + g₂ : Lp ℝ 1 M.μO) s
            = ∫ o, Z θ h s o * ((g₁ + g₂ : Lp ℝ 1 M.μO) o) ∂M.μO :=
              M.bridgeFun_apply Z θ h _ s
          _ = ∫ o, Z θ h s o * (g₁ o + g₂ o) ∂M.μO := integral_congr_ae heq
          _ = ∫ o, (Z θ h s o * g₁ o + Z θ h s o * g₂ o) ∂M.μO := by congr 1; ext o; ring
          _ = M.bridgeFun Z θ h g₁ s + M.bridgeFun Z θ h g₂ s := by
              rw [integral_add hsf1 hsf2, ← M.bridgeFun_apply, ← M.bridgeFun_apply]
      map_smul' := fun c g ↦ by
        ext1
        have hg : Integrable (g : O → ℝ) M.μO := memLp_one_iff_integrable.mp (Lp.memLp g)
        have hcg : Integrable ((c • g : Lp ℝ 1 M.μO) : O → ℝ) M.μO :=
          memLp_one_iff_integrable.mp (Lp.memLp _)
        have hmem_cg : MemLp (M.bridgeFun Z θ h (c • g : Lp ℝ 1 M.μO)) 1 M.μS :=
          memLp_one_iff_integrable.mpr (M.integrable_bridgeFun hZm hZ_bdd hZ_int hcg)
        have hmem_g : MemLp (M.bridgeFun Z θ h g) 1 M.μS :=
          memLp_one_iff_integrable.mpr (M.integrable_bridgeFun hZm hZ_bdd hZ_int hg)
        have hcg_ae : ((c • g : Lp ℝ 1 M.μO) : O → ℝ) =ᵐ[M.μO] fun o ↦ c * g o := by
          filter_upwards [Lp.coeFn_smul c g] with o ho; simpa [smul_eq_mul] using ho
        filter_upwards [MemLp.coeFn_toLp hmem_cg, MemLp.coeFn_toLp hmem_g,
          Lp.coeFn_smul c (MemLp.toLp (M.bridgeFun Z θ h g) hmem_g)] with s hscg hsg hssm
        rw [hscg, RingHom.id_apply, hssm, Pi.smul_apply, smul_eq_mul, hsg]
        have heq : (fun o ↦ Z θ h s o * ((c • g : Lp ℝ 1 M.μO) o)) =ᵐ[M.μO]
            fun o ↦ c * (Z θ h s o * g o) := by
          filter_upwards [hcg_ae] with o ho; rw [ho]; ring
        calc M.bridgeFun Z θ h (c • g : Lp ℝ 1 M.μO) s
            = ∫ o, Z θ h s o * ((c • g : Lp ℝ 1 M.μO) o) ∂M.μO :=
              M.bridgeFun_apply Z θ h _ s
          _ = ∫ o, c * (Z θ h s o * g o) ∂M.μO := integral_congr_ae heq
          _ = c * M.bridgeFun Z θ h g s := by
              rw [integral_const_mul, ← M.bridgeFun_apply] }
    γ (fun g ↦ by
      have hg : Integrable (g : O → ℝ) M.μO := memLp_one_iff_integrable.mp (Lp.memLp g)
      have hbg : Integrable (M.bridgeFun Z θ h g) M.μS :=
        M.integrable_bridgeFun hZm hZ_bdd hZ_int hg
      have hl := M.l1_norm_bridgeFun_le (θ := θ) (h := h) hZm hZ_bdd hZ_int hg
      have hmem_bg : MemLp (M.bridgeFun Z θ h g) 1 M.μS := memLp_one_iff_integrable.mpr hbg
      have hnorm_lhs : ‖MemLp.toLp (M.bridgeFun Z θ h g) hmem_bg‖ =
          ∫ s, ‖M.bridgeFun Z θ h g s‖ ∂M.μS := by
        rw [Lp.norm_toLp _ hmem_bg, eLpNorm_one_eq_lintegral_eNorm hbg.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hbg,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_rhs : ‖g‖ = ∫ o, ‖g o‖ ∂M.μO := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hg,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      change ‖MemLp.toLp (M.bridgeFun Z θ h g) hmem_bg‖ ≤ γ * ‖g‖
      rw [hnorm_lhs, hnorm_rhs]
      exact hl)

/-! ### Assumptions 2.1 & 2.2 -/

/-- **Assumption 2.1** (`body.tex:110-115`): existence of state basis
distributions $\{\psi_i\}_{i=1}^{d_{\rm s}} \subset \Delta(\mathcal{S})$ and observation
triple basis distributions $\{\phi_i\}_{i=1}^{d_{\rm o}} \subset \Delta(\mathcal{O}^3)$ such
that $\mathcal{F}_{\rm s}, \mathcal{F}'_{\rm s} \subset \mathrm{conh}(\psi)$ and
$\mathcal{F}_{\rm o} \subset \mathrm{conh}(\phi)$. -/
structure HasLinearApprox (M : EpisodicPOMDP S O A Θ) (ds do_ : ℕ) where
  /-- State basis dimension positivity $0 < d_{\rm s}$. -/
  ds_pos : 0 < ds
  /-- Observation triple basis dimension positivity $0 < d_{\rm o}$. -/
  do_pos : 0 < do_
  /-- State basis density functions $\{\psi_i\}_{i=1}^{d_{\rm s}}$. -/
  ψ : Fin ds → S → ℝ
  /-- Measurability of each $\psi_i$. -/
  measurable_ψ : ∀ i, Measurable (ψ i)
  /-- Nonnegativity of each $\psi_i$. -/
  ψ_nonneg : ∀ i s, 0 ≤ ψ i s
  /-- Normalization $\int_{\mathcal{S}} \psi_i(s)\,d\mu_{\mathcal{S}}(s) = 1$. -/
  ψ_integral : ∀ i, ∫ s, ψ i s ∂M.μS = 1
  /-- Observation-triple basis density functions $\{\phi_i\}_{i=1}^{d_{\rm o}}$. -/
  φ : Fin do_ → O × O × O → ℝ
  /-- Measurability of each $\phi_i$. -/
  measurable_φ : ∀ i, Measurable (φ i)
  /-- Nonnegativity of each $\phi_i$. -/
  φ_nonneg : ∀ i x, 0 ≤ φ i x
  /-- Normalization $\int_{\mathcal{O}^3} \phi_i(x)\,d\mu_{\mathcal{O}}^3(x) = 1$. -/
  φ_integral : ∀ i, ∫ x, φ i x ∂(M.μO.prod (M.μO.prod M.μO)) = 1
  /-- Forward state conditionals belong to $\mathrm{conh}(\psi)$. -/
  forward_mem_hull : M.forwardStateDensitySet ⊆ convexHull ℝ (Set.range ψ)
  /-- Backward state conditionals agree $\mu_{\mathcal{S}}$-almost everywhere with an element of
  $\mathrm{conh}(\psi)$. -/
  backward_mem_hull :
    ∀ f ∈ M.backwardStateDensitySet, ∃ g ∈ convexHull ℝ (Set.range ψ), f =ᵐ[M.μS] g
  /-- Three-step observation densities belong to $\mathrm{conh}(\phi)$. -/
  obsTriple_mem_hull : M.obsTripleDensitySet ⊆ convexHull ℝ (Set.range φ)

/-- **Assumption 2.2** (`body.tex:127-138`): existence of bridge kernels
$\mathcal{Z}^\theta_h : \mathcal{S} \times \mathcal{O} \to \mathbb{R}$ and parameter
$\gamma > 0$ such that $\mathbb{Z}^\theta_h \mathbb{O}^\theta_h f = f$ on
$\mathrm{span}(\psi)$ and $\|\mathbb{Z}^\theta_h\|_{1 \to 1} \le \gamma$. -/
structure HasInvertibleEmission {ds do_ : ℕ} (M : EpisodicPOMDP S O A Θ)
    (A1 : M.HasLinearApprox ds do_) where
  /-- Bridge kernel $\mathcal{Z}^\theta_h(s, o)$. -/
  Z : Θ → ℕ → S → O → ℝ
  /-- Operator norm constant $\gamma > 0$. -/
  γ : ℝ
  /-- Positivity $\gamma > 0$. -/
  γ_pos : 0 < γ
  /-- Joint measurability of $\mathcal{Z}^\theta_h(s, o)$ for each $(\theta, h)$. -/
  measurable_Z : ∀ θ h, Measurable (fun p : S × O ↦ Z θ h p.1 p.2)
  /-- Integrability of $\mathcal{Z}^\theta_h(\cdot, o)$ for each $(\theta, h, o)$. -/
  integrable_Z_left : ∀ θ h o, Integrable (fun s ↦ Z θ h s o) M.μS
  /-- Uniform $L^1$ bound $\int_{\mathcal{S}} |\mathcal{Z}^\theta_h(s, o)|\,d\mu_{\mathcal{S}}(s)
  \le \gamma$ (`appendix.tex:1690` / `781`). -/
  l1_Z_le : ∀ θ h o, ∫ s, |Z θ h s o| ∂M.μS ≤ γ
  /-- Left-inversion on the linear span $\mathrm{span}(\psi)$:
  $\int_{\mathcal{O}} \mathcal{Z}^\theta_h(s, o)(\mathbb{O}^\theta_h f)(o)\,d\mu_{\mathcal{O}}(o)
  = f(s)$ pointwise (giving both $L^1$ operator equality $\mathbb{Z}^\theta_h \mathbb{O}^\theta_h f
  = f$ and pointwise Bridge Property in Lemma F.1). -/
  left_inv_on_span : ∀ θ h, 1 ≤ h → h ≤ M.H → ∀ f : S → ℝ,
    f ∈ Submodule.span ℝ (Set.range A1.ψ) →
      ∀ s, ∫ o, Z θ h s o * M.emissionFun θ h f o ∂M.μO = f s

lemma HasInvertibleEmission.bridgeOp_comp_emissionOp {ds do_ : ℕ}
    {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    {θ : Θ} {h : ℕ} (hpos : 1 ≤ h) (hle : h ≤ M.H)
    {f : S → ℝ} (hf_mem : f ∈ Submodule.span ℝ (Set.range A1.ψ)) :
    M.bridgeFun A2.Z θ h (M.emissionFun θ h f) = f := by
  ext s
  rw [M.bridgeFun_apply]
  exact A2.left_inv_on_span θ h hpos hle f hf_mem s

lemma HasInvertibleEmission.bridgeOp_norm_le {ds do_ : ℕ}
    {A1 : M.HasLinearApprox ds do_} (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) :
    ‖M.bridgeOp A2.Z A2.measurable_Z A2.γ_pos.le
      (fun θ h o ↦ by simpa [Real.norm_eq_abs] using A2.l1_Z_le θ h o)
      A2.integrable_Z_left θ h‖ ≤ A2.γ :=
  LinearMap.mkContinuous_norm_le _ A2.γ_pos.le _

/-! ### Conditional State Mixtures and Bridge Property (Lemma F.1) -/

lemma initDensity_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) :
    M.initDensity ∈ Submodule.span ℝ (Set.range A1.ψ) := by
  have hmem := A1.forward_mem_hull
  rw [M.forwardStateDensitySet_def] at hmem
  exact convexHull_min (s := Set.range A1.ψ)
    (t := (Submodule.span ℝ (Set.range A1.ψ) : Set (S → ℝ)))
    (fun _ hx ↦ Submodule.subset_span hx)
    (Submodule.span ℝ (Set.range A1.ψ)).convex
    (hmem (Or.inl rfl))

lemma transDensity_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    {h : ℕ} (hpos : 1 ≤ h) (hle : h ≤ M.H) (θ : Θ) (s : S) (a : A) :
    (fun s' ↦ M.transDensity θ h s' s a) ∈ Submodule.span ℝ (Set.range A1.ψ) := by
  have hmem := A1.forward_mem_hull
  rw [M.forwardStateDensitySet_def] at hmem
  exact convexHull_min (s := Set.range A1.ψ)
    (t := (Submodule.span ℝ (Set.range A1.ψ) : Set (S → ℝ)))
    (fun _ hx ↦ Submodule.subset_span hx)
    (Submodule.span ℝ (Set.range A1.ψ)).convex
    (hmem (Or.inr ⟨h, θ, s, a, hpos, hle, rfl⟩))

/-- Any density in $\mathrm{span}(\psi)$ is integrable on $\mathcal{S}$. -/
lemma integrable_of_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    {f : S → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range A1.ψ)) :
    Integrable f M.μS := by
  refine Submodule.span_induction ?_ (integrable_zero S ℝ M.μS)
    (fun _ _ _ _ hx hy ↦ hx.add hy) (fun c _ _ hx ↦ hx.smul c) hf
  rintro _ ⟨i, rfl⟩
  exact integrable_of_integral_eq_one (A1.ψ_integral i)

/-- Every function in `Submodule.span ℝ (Set.range A1.ψ)` is `Measurable`. -/
lemma measurable_of_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    {f : S → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range A1.ψ)) :
    Measurable f := by
  refine Submodule.span_induction ?_ measurable_zero
    (fun _ _ _ _ hx hy ↦ hx.add hy) (fun c _ _ hx ↦ hx.const_mul c) hf
  rintro _ ⟨i, rfl⟩
  exact A1.measurable_ψ i

/-- Any finite-dimensional subspace `V ≤ (ι → ℝ)` admits a finite subset `t : Finset ι` on which
coordinate evaluation `V →ₗ[ℝ] (t → ℝ)` is injective. -/
private lemma exists_finset_injOn_subspace {ι : Type*} (V : Submodule ℝ (ι → ℝ))
    [FiniteDimensional ℝ V] :
    ∃ t : Finset ι, LinearMap.ker
      ((LinearMap.funLeft ℝ ℝ ((↑) : t → ι)).comp V.subtype) = ⊥ := by
  classical
  let ev : ι → V →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun v ↦ v.1 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_step : ∀ (U : Submodule ℝ V), U ≠ ⊥ → ∃ i : ι, (U ⊓ LinearMap.ker (ev i)) ≠ U := by
    intro U hU
    by_contra hnone
    push Not at hnone
    obtain ⟨v, hvU, hvne⟩ := (Submodule.ne_bot_iff U).mp hU
    apply hvne
    ext i
    have hle : U ≤ LinearMap.ker (ev i) := inf_eq_left.mp (hnone i)
    exact hle hvU
  suffices h : ∀ (n : ℕ) (U : Submodule ℝ V), Module.finrank ℝ U ≤ n →
      ∃ t : Finset ι, (U ⊓ ⨅ i ∈ t, LinearMap.ker (ev i)) = ⊥ by
    obtain ⟨t, ht⟩ := h (Module.finrank ℝ V) ⊤ (le_of_eq (finrank_top ℝ V))
    refine ⟨t, eq_bot_iff.mpr fun v hv ↦ ?_⟩
    have hv_mem : v ∈ (⊤ : Submodule ℝ V) ⊓ ⨅ i ∈ t, LinearMap.ker (ev i) := by
      refine ⟨trivial, ?_⟩
      change v ∈ ⨅ i ∈ t, LinearMap.ker (ev i)
      rw [Submodule.mem_iInf]
      intro i
      rw [Submodule.mem_iInf]
      intro hi
      exact congrFun hv ⟨i, hi⟩
    rwa [ht] at hv_mem
  intro n
  induction n with
  | zero =>
    intro U hU
    refine ⟨∅, ?_⟩
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    simp [hbot]
  | succ m ih =>
    intro U hU
    by_cases hbot : U = ⊥
    · exact ⟨∅, by simp [hbot]⟩
    · obtain ⟨i, hi⟩ := hker_step U hbot
      have hlt : U ⊓ LinearMap.ker (ev i) < U := lt_of_le_of_ne inf_le_left hi
      have hfin : Module.finrank ℝ ↥(U ⊓ LinearMap.ker (ev i)) ≤ m := by
        have hstr : Module.finrank ℝ ↥(U ⊓ LinearMap.ker (ev i)) < Module.finrank ℝ ↥U :=
          Submodule.finrank_strictMono hlt
        omega
      obtain ⟨t, ht⟩ := ih (U ⊓ LinearMap.ker (ev i)) hfin
      refine ⟨insert i t, ?_⟩
      have heq_inf : (U ⊓ ⨅ j ∈ insert i t, LinearMap.ker (ev j)) =
          (U ⊓ LinearMap.ker (ev i)) ⊓ ⨅ j ∈ t, LinearMap.ker (ev j) := by
        rw [Finset.iInf_insert, inf_assoc]
      rw [heq_inf, ht]

/-- Integrating a kernel `K : ι → X → ℝ` whose slices `K · x` lie in a finite-dimensional
subspace `V ≤ (ι → ℝ)` yields a function back in `V` whenever each slice integral
`∫ x, w x * K i x ∂μ` is integrable. -/
private lemma integral_mul_mem_span {X ι : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    (V : Submodule ℝ (ι → ℝ)) [FiniteDimensional ℝ V]
    {w : X → ℝ} {K : ι → X → ℝ} (hKV : ∀ x, (fun i ↦ K i x) ∈ V)
    (hint : ∀ i, Integrable (fun x ↦ w x * K i x) μ) :
    (fun i ↦ ∫ x, w x * K i x ∂μ) ∈ V := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_injOn_subspace V
  let Rmap : V →ₗ[ℝ] (t → ℝ) := (LinearMap.funLeft ℝ ℝ ((↑) : t → ι)).comp V.subtype
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Rmap ht
  have hL_eq : ∀ (v : V), L (Rmap v) = v := LinearMap.ext_iff.mp hL
  let c : t → V := fun j ↦ L (Pi.single j 1)
  have hK_repr : ∀ (i : ι) (x : X), K i x = ∑ j : t, (c j).1 i * K j.1 x := by
    intro i x
    have hv : L (Rmap ⟨fun k ↦ K k x, hKV x⟩) = ⟨fun k ↦ K k x, hKV x⟩ :=
      hL_eq ⟨fun k ↦ K k x, hKV x⟩
    have hR : Rmap ⟨fun k ↦ K k x, hKV x⟩ = ∑ j : t, K j.1 x • Pi.single j (1 : ℝ) := by
      ext j
      simp [Rmap, Finset.sum_apply, Pi.single_apply]
    have hcomb := congrArg (fun u : V ↦ u.1 i) (hR ▸ hv)
    simpa [c, map_sum, map_smul, Finset.sum_apply, mul_comm] using hcomb.symm
  let wVec : V := ∑ j : t, (∫ x, w x * K j.1 x ∂μ) • c j
  have hwVec : wVec.1 = fun i ↦ ∫ x, w x * K i x ∂μ := by
    ext i
    have hint_term : ∀ j : t, Integrable (fun x ↦ (c j).1 i * (w x * K j.1 x)) μ := fun j ↦
      (hint j.1).const_mul _
    have hfun : (fun x ↦ w x * K i x) = fun x ↦ ∑ j : t, (c j).1 i * (w x * K j.1 x) := by
      ext x
      rw [hK_repr i x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun, integral_finsetSum]
    · simp only [wVec, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, integral_const_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · exact fun j _ ↦ hint_term j
  rw [← hwVec]
  exact wVec.2

private lemma trans_integral_mul_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    {w : S → ℝ} {h : ℕ} (hpos : 1 ≤ h) (hle : h ≤ M.H) (θ : Θ) (a : A)
    (hint : ∀ s', Integrable (fun s ↦ w s * M.transDensity θ h s' s a) M.μS) :
    (fun s' ↦ ∫ s, w s * M.transDensity θ h s' s a ∂M.μS) ∈
      Submodule.span ℝ (Set.range A1.ψ) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range A1.ψ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range A1.ψ)
  exact integral_mul_mem_span M.μS (Submodule.span ℝ (Set.range A1.ψ))
    (fun s ↦ M.transDensity_mem_span A1 hpos hle θ s a) hint

lemma condStateGivenSigma_mem_span {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (hle : h + 1 ≤ M.H) (σ : PreActionHist O A h)
    (hint : ∀ (m : ℕ) (hm : h = m + 1) (s' : S), Integrable (fun s ↦
      M.prefixJointDensity θ (m + 1) ⟨(hm ▸ σ).obs, fun i ↦ (hm ▸ σ).acts i.castSucc⟩ s *
        M.transDensity θ (m + 1) s' s ((hm ▸ σ).acts (Fin.last m))) M.μS) :
    M.condStateGivenSigma θ h σ ∈ Submodule.span ℝ (Set.range A1.ψ) := by
  cases h with
  | zero =>
    have heq : M.condStateGivenSigma θ 0 σ = M.initDensity :=
      funext (M.condStateGivenSigma_zero θ σ)
    rw [heq]
    exact M.initDensity_mem_span A1
  | succ m =>
    by_cases h0 : M.sigmaMarginalDensity θ (m + 1) σ = 0
    · have heq : M.condStateGivenSigma θ (m + 1) σ = M.initDensity := by
        ext s; rw [M.condStateGivenSigma_def, h0]; simp
      rw [heq]
      exact M.initDensity_mem_span A1
    · have hmem : (fun s' ↦ ∫ s, M.prefixJointDensity θ (m + 1)
          ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ s *
          M.transDensity θ (m + 1) s' s (σ.acts (Fin.last m)) ∂M.μS) ∈
          Submodule.span ℝ (Set.range A1.ψ) :=
        M.trans_integral_mul_mem_span A1 (by omega) (by omega) θ (σ.acts (Fin.last m))
          (hint m rfl)
      have heq : M.condStateGivenSigma θ (m + 1) σ =
          (M.sigmaMarginalDensity θ (m + 1) σ)⁻¹ •
            (fun s' ↦ ∫ s, M.prefixJointDensity θ (m + 1)
              ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ s *
              M.transDensity θ (m + 1) s' s (σ.acts (Fin.last m)) ∂M.μS) := by
        ext s'
        rw [M.condStateGivenSigma_def]
        simp only [h0, ↓reduceIte, M.sigmaStateJointDensity_succ, Pi.smul_apply, smul_eq_mul,
          div_eq_inv_mul]
      rw [heq]
      exact Submodule.smul_mem _ _ hmem

/-- **Bridge Property** (Lemma F.1, `appendix.tex:1448-1505`):
for every $(h, \theta, \sigma_{h-1})$, conditioning $\mathcal{Z}^\theta_h(s_h, \mathbf{o}_h)$
given $\sigma_{h-1}$ recovers the conditional state density $p_\theta(\mathbf{s}_h = s_h \mid
\sigma_{h-1})$. Note `h` here corresponds to step $h + 1$ in the 1-indexed paper. -/
theorem bridge_property {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1)
    {θ : Θ} {h : ℕ} (hle : h + 1 ≤ M.H) (σ : PreActionHist O A h)
    (hint : ∀ (m : ℕ) (hm : h = m + 1) (s' : S), Integrable (fun s ↦
      M.prefixJointDensity θ (m + 1) ⟨(hm ▸ σ).obs, fun i ↦ (hm ▸ σ).acts i.castSucc⟩ s *
        M.transDensity θ (m + 1) s' s ((hm ▸ σ).acts (Fin.last m))) M.μS)
    (s : S) :
    ∫ o, A2.Z θ (h + 1) s o * M.condObsGivenSigma θ h σ o ∂M.μO =
      M.condStateGivenSigma θ h σ s := by
  have heq : M.condObsGivenSigma θ h σ = M.emissionFun θ (h + 1) (M.condStateGivenSigma θ h σ) := by
    ext o
    rw [M.condObsGivenSigma_apply, M.emissionFun_apply]
  rw [heq]
  exact A2.left_inv_on_span θ (h + 1) (by omega) hle (M.condStateGivenSigma θ h σ)
    (M.condStateGivenSigma_mem_span A1 θ h hle σ hint) s

/-- Unconditional $h = 0$ (step $1$) version of `bridge_property` with zero side conditions. -/
theorem bridge_property_zero {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (σ : PreActionHist O A 0) (s : S) :
    ∫ o, A2.Z θ 1 s o * M.condObsGivenSigma θ 0 σ o ∂M.μO =
      M.condStateGivenSigma θ 0 σ s :=
  M.bridge_property A2 M.H_pos σ (fun _ hm ↦ by omega) s

/-- Known initialization (`body.tex:73`): for `h = 0` (step 1 in 1-indexed notation), the
conditional observation density given $\sigma_0$ coincides for every $\theta$ and $\theta'$. -/
lemma condObsGivenSigma_zero_eq (θ θ' : Θ) (σ : PreActionHist O A 0) :
    M.condObsGivenSigma θ 0 σ = M.condObsGivenSigma θ' 0 σ := by
  ext o
  simp [M.emit_one_eq θ, M.emit_one_eq θ']

end EpisodicPOMDP

end Papers.arxiv_2204_09787
