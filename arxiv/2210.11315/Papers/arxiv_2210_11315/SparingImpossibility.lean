module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.MultiSwitch
public import Papers.arxiv_2210_11315.PontryaginAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Repaired Lemma 3, Sparing-First Multi-Switch Impossibility, Proposition A, and Killing Lemma

This module formalizes the analytical impossibility of sparing-first multi-switching ($n \ge 2$)
under constant pay-for-performance parameters, together with the repaired Lemma 3, repaired
Proposition A, and Lemma 5 (Lemma on killing) from Section 6 and Appendix B of the paper under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_11315.lemma3_repaired`,
  `Papers.arxiv_2210_11315.sparingFirst_two_switch_impossible`,
  `Papers.arxiv_2210_11315.sparingFirst_multi_switch_impossible`: sharp repaired Lemma 3
  ($\lambda < \eta(\theta_1)$) and unconditional analytical impossibility of optimal
  sparing-first alternating policies with $n \ge 2$ switches.
- `Papers.arxiv_2210_11315.propositionA_repaired`,
  `Papers.arxiv_2210_11315.existsUnique_killingThreshold`,
  `Papers.arxiv_2210_11315.lemma5_killing`: repaired Proposition A on $[0, \theta_0]$, unique
  killing threshold $\bar\theta_1$, and Lemma 5 (Lemma on killing).

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 6 Lemma 3 (`lines 1480–1526`) and Appendix B (`lines 2571–2625`):
  `lemma3_repaired`, `sparingFirst_two_switch_impossible`, `sparingFirst_multi_switch_impossible`.
- Section 6 Proposition A (`lines 1563–1577`) and Appendix B (`lines 2441–2569, 2626–2674`):
  `propositionA_repaired`, `existsUnique_killingThreshold`, `lemma5_killing`.

## Formalization Notes

- **Lemma 3** (`lines 1482–1488, 2571–2624`): $h(t) e^{\lambda g(t)} > h(\theta_1)
  e^{\lambda g(\theta_1)}$ on $[0, \theta_1)$ implies $\lambda < \eta(\theta_1)$ rather than
  $\lambda < \eta(0)$; we prove the sharp bound $\lambda < \eta(\theta_1)$ and derive
  unconditional analytical impossibility of sparing-first multi-switching ($n \ge 2$).
- **Proposition A** (`lines 1565–1576, 2626–2674`): $\lambda > (\kappa^{-1} - 1)|h'(1)| /
  h(\bar\theta)^2$ cannot hold at $\bar\theta = T_{\kappa, \lambda}^{-1}(1)$ since strict concavity
  of $h$ forces $h(\bar\theta) < (1 - \bar\theta)|h'(1)|$; we formalize the valid bound on any
  cutoff $\theta_0 < T_{\kappa, \lambda}^{-1}(1)$ alongside Lemma 5.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Repaired Lemma 3 and analytical impossibility of sparing-first multi-switching -/

/-- **Repaired Lemma 3** (`lines 1480–1488, 2571–2624`):
if $\pi = 1$ on $(0, \theta_1)$ and $\pi = 0$ on $(\theta_1, \theta_2)$ with
$\gamma^*_t \le \gamma_t$ on $[0, \theta_1)$ and $\gamma_{\theta_1} = \gamma^*_{\theta_1}$,
then $\lambda < \eta(\theta_1) = -h'(\theta_1)/h(\theta_1)^2$. -/
theorem lemma3_repaired {α β σ lam θ₁ θ₂ : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hαβ : α < β) (hβ : 0 < β)
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ ≤ 1)
    (hpi : IsAdmissibleControl pi)
    (hpi_sp : ∀ t ∈ Ioo 0 θ₁, pi t = 1)
    (hpi_ca : ∀ t ∈ Ioo θ₁ θ₂, pi t = 0)
    (hge : ∀ t ∈ Ico 0 θ₁,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ controlState σ lam pi t)
    (hcross : controlState σ lam pi θ₁ =
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁) :
    lam < etaRatio σ θ₁ := by
  obtain ⟨hpi_rng, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hpi
  have hγ_θ₁ : controlState σ lam pi θ₁ = sparingState σ lam θ₁ := by
    rw [controlState_def, sparingState_def, discountG_def]; congr 2
    rw [intervalIntegral.integral_of_le hθ₁.le, intervalIntegral.integral_of_le hθ₁.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hpi_sp u hu, one_mul]
  have hden0 := (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
    (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) ⟨le_rfl, zero_le_one⟩).1
  have hden1 := (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
    (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) ⟨hθ₁.le, hθ₁₂.le.trans hθ₂⟩).1
  have hge0 := hge 0 ⟨le_rfl, hθ₁⟩
  rw [controlState_zero, switchingCurve_def, sparingState_zero, div_le_one hden0] at hge0
  rw [hγ_θ₁, switchingCurve_def] at hcross
  have hcross' : (1 - α / β) - lam * discountH σ θ₁ *
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ / β = 1 :=
    mul_left_cancel₀ (sparingState_pos σ lam θ₁).ne' (by linarith [(eq_div_iff hden1.ne').1 hcross])
  have hμ_le : discountH σ 0 * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi 0 ≤
      discountH σ θ₁ * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ := by
    have h2' := (div_le_div_iff_of_pos_right hβ).1 (by linarith :
      lam * discountH σ 0 * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi 0 / β ≤
        lam * discountH σ θ₁ * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ / β)
    exact le_of_mul_le_mul_left (by linarith) hlam
  have hμ0 := proposition2_sparing_eq (α := fun _ ↦ α) (β := fun _ ↦ β) (σ := σ) (lam := lam)
    continuousOn_const continuousOn_const hpi_int le_rfl (hθ₁₂.le.trans hθ₂) hpi_sp
    (left_mem_Icc.2 hθ₁.le)
  have hμ1_neg : costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ < 0 := by
    have hca := proposition2_candid_const_eq (α := α) (β := β) (σ := σ) (lam := lam)
      hpi_int hθ₁.le hθ₂ hpi_ca (left_mem_Icc.2 hθ₁₂.le)
    have hμ2 := proposition3_costate_nonpos (α := fun _ ↦ α) (β := fun _ ↦ β) (σ := σ) (lam := lam)
      (fun _ _ ↦ hαβ.le) (fun s hs ↦ (hpi_rng s hs).2) ⟨(hθ₁.trans hθ₁₂).le, hθ₂⟩
    nlinarith [sub_pos.2 hαβ, sub_pos.2 hθ₁₂]
  rw [hμ0, discountG_zero, sub_zero] at hμ_le
  have hle1 : discountH σ θ₁ ≤ discountH σ 0 * Real.exp (-lam * discountG σ θ₁) := by nlinarith
  have hhe_le : discountH σ θ₁ * Real.exp (lam * discountG σ θ₁) ≤
      discountH σ 0 * Real.exp (lam * discountG σ 0) := by
    rw [discountG_zero, mul_zero, Real.exp_zero, mul_one]
    calc discountH σ θ₁ * Real.exp (lam * discountG σ θ₁)
        ≤ (discountH σ 0 * Real.exp (-lam * discountG σ θ₁)) * Real.exp (lam * discountG σ θ₁) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
      _ = discountH σ 0 := by rw [mul_assoc, ← Real.exp_add]; simp
  exact lt_etaRatio_of_discountH_mul_exp_le hσ hθ₁ (hθ₁₂.trans_le hθ₂) hhe_le

private lemma alternatingPolicy_optimal_crossing {α β σ lam : ℝ} {n : ℕ}
    {θ : Fin (n + 2) → ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hαβ : α < β) (hβ : 0 < β)
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    {initVal : ℝ} (hinit : initVal = 0 ∨ initVal = 1)
    (hopt : ∀ w, IsAdmissibleControl w →
      objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam w ≤
        objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam (alternatingPolicy n θ initVal)) :
    let pi := alternatingPolicy n θ initVal
    (∀ j : Fin (n + 1),
      ((if j.val % 2 = 0 then initVal else 1 - initVal) = 1 →
        ∀ t ∈ Icc (θ j.castSucc) (θ j.succ),
          switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ controlState σ lam pi t) ∧
      ((if j.val % 2 = 0 then initVal else 1 - initVal) = 0 →
        ∀ t ∈ Icc (θ j.castSucc) (θ j.succ),
          controlState σ lam pi t ≤ switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t)) ∧
    (∀ j : Fin (n + 2), 0 < j.val → j.val < n + 1 →
      controlState σ lam pi (θ j) = switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi (θ j)) := by
  intro pi
  have hinit_mem : initVal ∈ Icc (0 : ℝ) 1 := by rcases hinit with rfl | rfl <;> norm_num
  have hadm := isAdmissibleControl_alternatingPolicy hθ h0 h1 hinit_mem
  obtain ⟨hpi_rng, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hadm
  have hγ_cont := continuousOn_controlState (σ := σ) (lam := lam) hpi_int
  have hsw_cont : ContinuousOn (switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi) (Icc 0 1) := by
    have hsp : ContinuousOn (sparingState σ lam) (Icc 0 1) :=
      (continuousOn_controlState intervalIntegrable_const).congr fun t _ ↦
        sparingState_eq_controlState_one σ lam t
    have hμ := continuousOn_costate (α := fun _ ↦ α) (β := fun _ ↦ β) (σ := σ) (lam := lam)
      continuousOn_const continuousOn_const hpi_int
    rw [show switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi = _ from
      funext (switchingCurve_def (fun _ ↦ α) (fun _ ↦ β) σ lam pi)]
    exact hsp.div (continuousOn_const.sub
      (((continuousOn_const.mul (continuous_discountH σ).continuousOn).mul hμ).div_const β))
      fun t ht ↦ (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
        (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) ht).1.ne'
  have hmem : ∀ j : Fin (n + 2), θ j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨h0 ▸ hθ.monotone (Fin.zero_le j), h1 ▸ hθ.monotone (Fin.le_last j)⟩
  have hcell : ∀ j : Fin (n + 1),
      ((if j.val % 2 = 0 then initVal else 1 - initVal) = 1 →
        ∀ t ∈ Icc (θ j.castSucc) (θ j.succ),
          switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ controlState σ lam pi t) ∧
      ((if j.val % 2 = 0 then initVal else 1 - initVal) = 0 →
        ∀ t ∈ Icc (θ j.castSucc) (θ j.succ),
          controlState σ lam pi t ≤ switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t) := by
    intro j
    have hlt : θ j.castSucc < θ j.succ := hθ (Fin.castSucc_lt_succ (i := j))
    have hsub01 : Icc (θ j.castSucc) (θ j.succ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (hmem j.castSucc).1 (hmem j.succ).2
    have hopen_cont : ∀ t ∈ Ioo (θ j.castSucc) (θ j.succ), ContinuousAt pi t := fun t ht ↦
      (continuousAt_const (y := if j.val % 2 = 0 then initVal else 1 - initVal)).congr
        (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          (alternatingPolicy_apply_of_mem_Ioo hθ initVal hs).symm)
    have hcl_ge : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc (θ j.castSucc) (θ j.succ)) →
        ContinuousOn g (Icc (θ j.castSucc) (θ j.succ)) →
        (∀ t ∈ Ioo (θ j.castSucc) (θ j.succ), g t ≤ f t) →
        ∀ t ∈ Icc (θ j.castSucc) (θ j.succ), g t ≤ f t := fun {f g} hf hg hopen t ht ↦ by
      have hcont : ContinuousOn (fun s ↦ f s - g s) (closure (Ioo (θ j.castSucc) (θ j.succ))) := by
        rw [closure_Ioo hlt.ne]; exact hf.sub hg
      have him : f t - g t ∈ (fun s ↦ f s - g s) '' closure (Ioo (θ j.castSucc) (θ j.succ)) :=
        ⟨t, by rw [closure_Ioo hlt.ne]; exact ht, rfl⟩
      have hsub_im : (fun s ↦ f s - g s) '' Ioo (θ j.castSucc) (θ j.succ) ⊆ Ici (0 : ℝ) := by
        rintro _ ⟨s, hs, rfl⟩; exact sub_nonneg.2 (hopen s hs)
      have hmem_Ici : f t - g t ∈ Ici (0 : ℝ) :=
        closure_minimal hsub_im isClosed_Ici (hcont.image_closure him)
      linarith [mem_Ici.1 hmem_Ici]
    constructor
    · intro hval
      refine hcl_ge (hγ_cont.mono hsub01) (hsw_cont.mono hsub01) fun t ht ↦ ?_
      by_contra hlt_sw; push Not at hlt_sw
      have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hmem j.castSucc).1.trans_lt ht.1, ht.2.trans_le (hmem j.succ).2⟩
      have hp := proposition1_necessary hσ.le hlam.le continuousOn_const continuousOn_const
        (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) (fun _ _ ↦ rfl) hadm hopt ht01 (hopen_cont t ht)
      linarith [hp.2.1 hlt_sw, (alternatingPolicy_apply_of_mem_Ioo hθ initVal ht).trans hval]
    · intro hval
      refine hcl_ge (hsw_cont.mono hsub01) (hγ_cont.mono hsub01) fun t ht ↦ ?_
      by_contra hlt_sw; push Not at hlt_sw
      have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hmem j.castSucc).1.trans_lt ht.1, ht.2.trans_le (hmem j.succ).2⟩
      have hp := proposition1_necessary hσ.le hlam.le continuousOn_const continuousOn_const
        (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) (fun _ _ ↦ rfl) hadm hopt ht01 (hopen_cont t ht)
      linarith [hp.1 hlt_sw, (alternatingPolicy_apply_of_mem_Ioo hθ initVal ht).trans hval]
  refine ⟨hcell, fun j hj0 hjn ↦ ?_⟩
  let jL : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  let jR : Fin (n + 1) := ⟨j.val, by omega⟩
  have hL_succ : jL.succ = j := Fin.ext (by dsimp [jL]; omega)
  have hL_mem : θ j ∈ Icc (θ jL.castSucc) (θ jL.succ) := by
    rw [hL_succ]; exact ⟨(hθ (hL_succ ▸ Fin.castSucc_lt_succ (i := jL))).le, le_rfl⟩
  have hR_mem : θ j ∈ Icc (θ jR.castSucc) (θ jR.succ) := by
    rw [show jR.castSucc = j from Fin.ext rfl]
    exact left_mem_Icc.2 (hθ (Fin.castSucc_lt_succ (i := jR))).le
  set cL := if jL.val % 2 = 0 then initVal else 1 - initVal
  set cR := if jR.val % 2 = 0 then initVal else 1 - initVal
  have hc_opp : cL + cR = 1 := by
    dsimp [cL, cR, jL, jR]
    by_cases h : j.val % 2 = 0
    · rw [ite_eq_left_iff.2 fun h' ↦ absurd h h', ite_eq_right_iff.2 fun h' ↦ by omega]; ring
    · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h, ite_eq_left_iff.2 fun h' ↦ by omega]; ring
  have hcL_bin : cL = 0 ∨ cL = 1 := by
    dsimp [cL]; split_ifs <;> rcases hinit with rfl | rfl <;> norm_num
  rcases hcL_bin with h0' | h1'
  · exact le_antisymm ((hcell jL).2 h0' (θ j) hL_mem) ((hcell jR).1 (by linarith) (θ j) hR_mem)
  · exact le_antisymm ((hcell jR).2 (by linarith) (θ j) hR_mem) ((hcell jL).1 h1' (θ j) hL_mem)

/-- **Analytical non-existence of sparing-first 2-switch optimal policies** ($n = 2$,
`1 -> 0 -> 1`): for constant parameters $0 < \alpha < \beta$, $\sigma > 0$, $\lambda > 0$, no
sparing-first alternating policy with 2 switches $0 = \theta_0 < \theta_1 < \theta_2 < \theta_3 = 1$
maximizes `objective2` over `IsAdmissibleControl`. -/
theorem sparingFirst_two_switch_impossible {α β σ lam : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hσ : 0 < σ) (hlam : 0 < lam)
    {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ 3 = 1) :
    ¬ (∀ w, IsAdmissibleControl w →
      objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam w ≤
        objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam (alternatingPolicy 2 θ 1)) := by
  intro hopt
  have hβ : 0 < β := hα.trans hαβ
  set pi := alternatingPolicy 2 θ 1
  have hadm := isAdmissibleControl_alternatingPolicy hθ h0 h1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hadm
  have hθ01 : 0 < θ 1 := h0 ▸ hθ (by decide : (0 : Fin 4) < 1)
  have hθ12 : θ 1 < θ 2 := hθ (by decide : (1 : Fin 4) < 2)
  have hθ23 : θ 2 < 1 := h1 ▸ hθ (by decide : (2 : Fin 4) < 3)
  have hcross := alternatingPolicy_optimal_crossing hσ hlam hαβ hβ hθ h0 h1 (Or.inr rfl) hopt
  have hpi_01 : ∀ t ∈ Ioo 0 (θ 1), pi t = 1 := fun t ht ↦ by
    simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := (0 : Fin 3))
      (by simpa [h0] using ht)
  have hpi_12 : ∀ t ∈ Ioo (θ 1) (θ 2), pi t = 0 := fun t ht ↦ by
    simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := (1 : Fin 3)) ht
  have hpi_23 : ∀ t ∈ Ioo (θ 2) 1, pi t = 1 := fun t ht ↦ by
    simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := (2 : Fin 3))
      (by simpa [h1] using ht)
  have hge01 : ∀ t ∈ Ico 0 (θ 1),
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ controlState σ lam pi t :=
    fun t ht ↦ (hcross.1 0).1 (by norm_num) t (by simpa [h0] using Ico_subset_Icc_self ht)
  have hc1 := hcross.2 1 (by decide) (by decide)
  have hc2 := hcross.2 2 (by decide) (by decide)
  have hlam_lt : lam < etaRatio σ (θ 1) :=
    lemma3_repaired hσ hlam hαβ hβ hθ01 hθ12 hθ23.le hadm hpi_01 hpi_12 hge01 hc1
  have hcor1 := corollary1_final_candid_to_sparing (α := α) (β := β) (σ := σ) (lam := lam)
    hpi_int hθ01.le hθ12.le hθ23.le hpi_12 hpi_23
  have hγ1 : controlState σ lam pi (θ 1) = Real.exp (-lam * discountG σ (θ 1)) := by
    have h4 := (lemma4_sparingFirst (σ := σ) (lam := lam) hθ h0 h1 0 (by omega)).2.1
    rw [Fin.sum_univ_two] at h4; simpa [pi, h0] using h4
  have hγ2 : controlState σ lam pi (θ 2) = Real.exp (-lam * discountG σ (θ 1)) :=
    ((lemma4_sparingFirst (σ := σ) (lam := lam) hθ h0 h1 0 (by omega)).2.2 (by omega)).trans hγ1
  have hκ_pos : 0 < 1 - α / β := sub_pos.2 ((div_lt_one hβ).2 hαβ)
  have hden1 : 0 < (1 - α / β) * (1 + lam * discountH σ (θ 1) * (θ 2 - θ 1)) :=
    mul_pos hκ_pos (by
      nlinarith [mul_pos hlam (discountH_pos hσ (hθ12.trans hθ23)), sub_pos.2 hθ12])
  have hκ1 : (1 - α / β) * (1 + lam * discountH σ (θ 1) * (θ 2 - θ 1)) = 1 := by
    rw [hγ1, switchingCurve_def, sparingState_def, hcor1.2 (θ 1) (left_mem_Icc.2 hθ12.le)] at hc1
    rw [show (1 - α / β) - lam * discountH σ (θ 1) * ((β - α) * (θ 1 - θ 2)) / β =
        (1 - α / β) * (1 + lam * discountH σ (θ 1) * (θ 2 - θ 1)) by
      field_simp [hβ.ne']; ring] at hc1
    exact mul_left_cancel₀ (Real.exp_pos (-lam * discountG σ (θ 1))).ne'
      (((eq_div_iff hden1.ne').1 hc1).trans (mul_one _).symm)
  have hκ2 : Real.exp (-lam * discountG σ (θ 1)) * (1 - α / β) =
      Real.exp (-lam * discountG σ (θ 2)) := by
    rw [hγ2, switchingCurve_def, sparingState_def, hcor1.1 (θ 2) (left_mem_Icc.2 hθ23.le)] at hc2
    simp only [mul_zero, zero_div, sub_zero] at hc2
    exact (eq_div_iff hκ_pos.ne').1 hc2
  have hkey : 1 + lam * discountH σ (θ 1) * (θ 2 - θ 1) =
      Real.exp (lam * (discountG σ (θ 2) - discountG σ (θ 1))) := by
    have hdiv : 1 - α / β = Real.exp (-lam * discountG σ (θ 2)) /
        Real.exp (-lam * discountG σ (θ 1)) :=
      (eq_div_iff (Real.exp_pos _).ne').2 (by rw [mul_comm, hκ2])
    refine (eq_inv_of_mul_eq_one_right hκ1).trans ?_
    rw [hdiv, inv_div, ← Real.exp_sub]; congr 1; ring
  let F : ℝ → ℝ := fun s ↦ 1 + lam * discountH σ (θ 1) * (s - θ 1) -
      Real.exp (lam * (discountG σ s - discountG σ (θ 1)))
  have hF_mono : StrictMonoOn F (Icc (θ 1) (θ 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).sub
        (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_discountG σ).sub continuous_const)))).continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have h1' : HasDerivAt (fun x ↦ 1 + lam * discountH σ (θ 1) * (x - θ 1))
        (lam * discountH σ (θ 1)) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add
        (((hasDerivAt_id s).sub_const (θ 1)).const_mul (lam * discountH σ (θ 1)))
    have h2' := (((hasDerivAt_discountG σ s).sub_const (discountG σ (θ 1))).const_mul lam).exp
    have hexp_s : Real.exp (lam * (discountG σ s - discountG σ (θ 1))) =
        Real.exp (-lam * discountG σ (θ 1)) * Real.exp (lam * discountG σ s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_1 : Real.exp (-lam * discountG σ (θ 1)) * Real.exp (lam * discountG σ (θ 1)) = 1 := by
      rw [← Real.exp_add]; simp
    have hdF : HasDerivAt F (lam * Real.exp (-lam * discountG σ (θ 1)) *
        (discountH σ (θ 1) * Real.exp (lam * discountG σ (θ 1)) -
          discountH σ s * Real.exp (lam * discountG σ s))) s := by
      refine (h1'.fun_sub h2').congr_deriv ?_
      rw [hexp_s]
      calc lam * discountH σ (θ 1) - Real.exp (-lam * discountG σ (θ 1)) *
              Real.exp (lam * discountG σ s) * (lam * discountH σ s)
          = lam * discountH σ (θ 1) * (Real.exp (-lam * discountG σ (θ 1)) *
              Real.exp (lam * discountG σ (θ 1))) - Real.exp (-lam * discountG σ (θ 1)) *
              Real.exp (lam * discountG σ s) * (lam * discountH σ s) := by rw [hexp_1, mul_one]
        _ = _ := by ring
    rw [hdF.deriv]
    have hanti := strictAntiOn_discountH_mul_exp_of_le_etaRatio hσ (hθ12.trans hθ23)
      hθ23.le hlam_lt.le
    exact mul_pos (mul_pos hlam (Real.exp_pos _))
      (sub_pos.2 (hanti (left_mem_Icc.2 hθ12.le) (Ioo_subset_Icc_self hs) hs.1))
  have hF_lt := hF_mono (left_mem_Icc.2 hθ12.le) (right_mem_Icc.2 hθ12.le) hθ12
  have hF1 : F (θ 1) = 0 := by dsimp [F]; simp
  have hF2 : F (θ 2) = 0 := by dsimp [F]; rw [← hkey]; ring
  linarith

/-- **Analytical non-existence of sparing-first multi-switching** ($n \ge 2$):
for constant parameters $0 < \alpha < \beta$, $\sigma > 0$, $\lambda > 0$, no sparing-first
alternating policy with $n \ge 2$ switches ($0 = \theta_0 < \theta_1 < \dots < \theta_{n+1} = 1$)
maximizes `objective2` over `IsAdmissibleControl`. -/
theorem sparingFirst_multi_switch_impossible {α β σ lam : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hσ : 0 < σ) (hlam : 0 < lam)
    {n : ℕ} (hn : 2 ≤ n) {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) :
    ¬ (∀ w, IsAdmissibleControl w →
      objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam w ≤
        objective2 (fun _ ↦ β) (fun _ ↦ 1 - α / β) σ lam (alternatingPolicy n θ 1)) := by
  by_cases hn2 : n = 2
  · subst hn2; exact sparingFirst_two_switch_impossible hα hαβ hσ hlam hθ h0 h1
  · intro hopt
    have hn3 : 3 ≤ n := by omega
    have hβ : 0 < β := hα.trans hαβ
    set pi := alternatingPolicy n θ 1
    have hadm := isAdmissibleControl_alternatingPolicy hθ h0 h1 ⟨zero_le_one, le_rfl⟩
    have hcross := alternatingPolicy_optimal_crossing hσ hlam hαβ hβ hθ h0 h1 (Or.inr rfl) hopt
    let i1 : Fin (n + 2) := ⟨1, by omega⟩
    let i2 : Fin (n + 2) := ⟨2, by omega⟩
    let i3 : Fin (n + 2) := ⟨3, by omega⟩
    let i4 : Fin (n + 2) := ⟨4, by omega⟩
    have h01 : 0 < θ i1 := h0 ▸ hθ (Fin.mk_lt_mk.2 (by decide : (0 : ℕ) < 1))
    have h12 : θ i1 < θ i2 := hθ (Fin.mk_lt_mk.2 (by decide : (1 : ℕ) < 2))
    have h23 : θ i2 < θ i3 := hθ (Fin.mk_lt_mk.2 (by decide : (2 : ℕ) < 3))
    have h34 : θ i3 < θ i4 := hθ (Fin.mk_lt_mk.2 (by decide : (3 : ℕ) < 4))
    have h41 : θ i4 ≤ 1 := h1 ▸ hθ.monotone (Fin.le_last i4)
    have hpi_01 : ∀ t ∈ Ioo 0 (θ i1), pi t = 1 := fun t ht ↦ by
      simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := ⟨0, by omega⟩)
        (by simpa [h0, i1] using ht)
    have hpi_12 : ∀ t ∈ Ioo (θ i1) (θ i2), pi t = 0 := fun t ht ↦ by
      simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := ⟨1, by omega⟩) ht
    have hpi_23 : ∀ t ∈ Ioo (θ i2) (θ i3), pi t = 1 := fun t ht ↦ by
      simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := ⟨2, by omega⟩) ht
    have hpi_34 : ∀ t ∈ Ioo (θ i3) (θ i4), pi t = 0 := fun t ht ↦ by
      simpa [pi] using alternatingPolicy_apply_of_mem_Ioo hθ 1 (i := ⟨3, by omega⟩) ht
    have hge01 : ∀ t ∈ Ico 0 (θ i1),
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ controlState σ lam pi t :=
      fun t ht ↦ (hcross.1 ⟨0, by omega⟩).1 (by norm_num) t
        (by simpa [h0, i1] using Ico_subset_Icc_self ht)
    have hlam_lt : lam < etaRatio σ (θ i1) :=
      lemma3_repaired hσ hlam hαβ hβ h01 h12 ((h23.trans h34).le.trans h41) hadm
        hpi_01 hpi_12 hge01 (hcross.2 i1 (by change 0 < 1; omega) (by change 1 < n + 1; omega))
    have hequil := propositionB_equil hσ hlam hαβ hβ hadm
      (h01.trans h12).le h23 h34 h41 hpi_23 hpi_34
      (hcross.2 i2 (by change 0 < 2; omega) (by change 2 < n + 1; omega))
      (hcross.2 i3 (by change 0 < 3; omega) (by change 3 < n + 1; omega))
    have hanti := strictAntiOn_discountH_mul_exp_of_le_etaRatio hσ
      (((h12.trans h23).trans h34).trans_le h41) (h34.le.trans h41) hlam_lt.le
    linarith [hanti ⟨h12.le, h23.le⟩ ⟨(h12.trans h23).le, le_rfl⟩ h23]

/-! ### Repaired Proposition A and Lemma 5 (Lemma on killing) -/

private lemma strictAntiOn_discountHDeriv_Iic {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (discountHDeriv σ) (Iic 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 1) (continuous_discountHDeriv σ).continuousOn
    fun t ht ↦ ?_
  rw [interior_Iic] at ht; rw [(hasDerivAt_discountHDeriv σ t).deriv]
  exact discountHSecondDeriv_neg hσ ht

private lemma discountG_second_order_gt {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (hb1 : b ≤ 1) :
    (b - a) * discountH σ a + (b - a) ^ 2 / 2 * discountHDeriv σ 1 <
      discountG σ b - discountG σ a := by
  rw [discountG_def, discountG_def, intervalIntegral.integral_interval_sub_left
    ((continuous_discountH σ).intervalIntegrable 0 b)
    ((continuous_discountH σ).intervalIntegrable 0 a)]
  let q : ℝ → ℝ := fun u ↦ discountH σ a + discountHDeriv σ 1 * (u - a)
  have hq_int : ∫ u in a..b, q u =
      (b - a) * discountH σ a + (b - a) ^ 2 / 2 * discountHDeriv σ 1 := by
    have hprim : ∀ u ∈ uIcc a b,
        HasDerivAt (fun x ↦ discountH σ a * (x - a) + discountHDeriv σ 1 * (x - a) ^ 2 / 2)
          (q u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x ↦ x - a) 1 u := by simpa using (hasDerivAt_id u).sub_const a
      convert (h1.const_mul (discountH σ a)).fun_add
        (((h1.pow 2).const_mul (discountHDeriv σ 1)).div_const 2) using 1
      dsimp [q]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by dsimp [q]; fun_prop : Continuous q).intervalIntegrable a b)]; ring
  have hpt : ∀ u ∈ Ioc a b, q u < discountH σ u := fun u hu ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (discountH σ) (discountHDeriv σ) hu.1
      (continuous_discountH σ).continuousOn fun x _ ↦ hasDerivAt_discountH σ x
    have hhd := strictAntiOn_discountHDeriv_Iic hσ (hc.2.le.trans (hu.2.trans hb1)) le_rfl
      (hc.2.trans_le (hu.2.trans hb1))
    have hsub : discountH σ u - discountH σ a = discountHDeriv σ c * (u - a) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hu.1).ne']
    dsimp [q]; nlinarith [sub_pos.2 hu.1]
  rw [← hq_int]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (by dsimp [q]; fun_prop : Continuous q).continuousOn (continuous_discountH σ).continuousOn
    (fun u hu ↦ (hpt u hu).le) ⟨(a + b) / 2,
      Ioo_subset_Icc_self ⟨by linarith, by linarith⟩, hpt _ ⟨by linarith, by linarith⟩⟩

/-- **Repaired Proposition A** (`lines 1565–1576, 2626–2674`):
on any cutoff $\theta_0 \in (0, 1)$ satisfying $\log \kappa^{-1}/(\kappa^{-1}-1) \le 1/2$,
$(\kappa^{-1}-1)/((1-\theta_0)h(\theta_0)) \le \lambda$, and
$(\kappa^{-1}-1)|h'(1)|/h(\theta_0)^2 < \lambda$, every $\theta \in [0, \theta_0]$ satisfies
$T_{\kappa, \lambda}(\theta) \le 1$ and $g(\theta) + (\log \kappa^{-1})/\lambda <
g(\theta + (\kappa^{-1}-1)/(\lambda h(\theta)))$. -/
theorem propositionA_repaired {σ κ lam θ₀ : ℝ}
    (hσ : 0 < σ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hlam : 0 < lam)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1)
    (hlog : Real.log κ⁻¹ / (κ⁻¹ - 1) ≤ 1 / 2)
    (hdom : (κ⁻¹ - 1) / ((1 - θ₀) * discountH σ θ₀) ≤ lam)
    (hcurv : (κ⁻¹ - 1) * |discountHDeriv σ 1| / (discountH σ θ₀) ^ 2 < lam) :
    ∀ θ ∈ Icc (0 : ℝ) θ₀,
      θ + (κ⁻¹ - 1) / (lam * discountH σ θ) ≤ 1 ∧
        discountG σ θ + Real.log κ⁻¹ / lam <
          discountG σ (θ + (κ⁻¹ - 1) / (lam * discountH σ θ)) := by
  intro θ hθ
  have hκsub : 0 < κ⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hκ0).2 hκ1)
  have hθ_lt1 : θ < 1 := hθ.2.trans_lt hθ₀.2
  have hh0_pos : 0 < discountH σ θ₀ := discountH_pos hσ hθ₀.2
  have hh_pos : 0 < discountH σ θ := discountH_pos hσ hθ_lt1
  have hh_ge : discountH σ θ₀ ≤ discountH σ θ := (strictAnti_discountH hσ).antitone hθ.2
  set η : ℝ := (κ⁻¹ - 1) / lam
  have hη_pos : 0 < η := div_pos hκsub hlam
  have hη_le : η ≤ (1 - θ₀) * discountH σ θ₀ :=
    (div_le_iff₀ hlam).2 (by linarith [(div_le_iff₀ (mul_pos (sub_pos.2 hθ₀.2) hh0_pos)).1 hdom])
  have hanti_1h := (strictAntiOn_one_sub_mul_discountH hσ).antitoneOn hθ_lt1.le hθ₀.2.le hθ.2
  have hstep_eq : (κ⁻¹ - 1) / (lam * discountH σ θ) = η / discountH σ θ := by
    dsimp [η]; rw [div_div]
  have hT_le : θ + (κ⁻¹ - 1) / (lam * discountH σ θ) ≤ 1 := by
    rw [hstep_eq]; linarith [(div_le_iff₀ hh_pos).2 (hη_le.trans hanti_1h)]
  refine ⟨hT_le, ?_⟩
  rw [hstep_eq]
  have h2nd := discountG_second_order_gt hσ (a := θ) (b := θ + η / discountH σ θ)
    (by linarith [div_pos hη_pos hh_pos]) (by rwa [← hstep_eq])
  rw [show θ + η / discountH σ θ - θ = η / discountH σ θ by ring] at h2nd
  have hlog_bound : Real.log κ⁻¹ / lam ≤ η / 2 := by
    have h2' := (div_le_div_iff_of_pos_right hlam).2 ((div_le_iff₀ hκsub).1 hlog)
    have h3' : ((1 / 2) * (κ⁻¹ - 1)) / lam = η / 2 := by dsimp [η]; ring
    linarith
  have habs_hd : |discountHDeriv σ 1| = -discountHDeriv σ 1 := abs_of_neg (discountHDeriv_neg hσ 1)
  have hcurv_θ : η * (-discountHDeriv σ 1) / (discountH σ θ) ^ 2 < 1 := by
    have hsq_le : (discountH σ θ₀) ^ 2 ≤ (discountH σ θ) ^ 2 := by nlinarith
    have h1' : (κ⁻¹ - 1) * (-discountHDeriv σ 1) < lam * (discountH σ θ₀) ^ 2 := by
      rw [← habs_hd]; exact (div_lt_iff₀ (pow_pos hh0_pos 2)).1 hcurv
    have h2' := h1'.trans_le (mul_le_mul_of_nonneg_left hsq_le hlam.le)
    rw [div_lt_one (pow_pos hh_pos 2)]; dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlam]; linarith
  have hfirst : (η / discountH σ θ) * discountH σ θ = η := div_mul_cancel₀ _ hh_pos.ne'
  have hsec : (η / discountH σ θ) ^ 2 / 2 * discountHDeriv σ 1 =
      -(η / 2) * (η * (-discountHDeriv σ 1) / (discountH σ θ) ^ 2) := by field_simp [hh_pos.ne']
  nlinarith

/-- Existence and uniqueness of the killing threshold $\bar\theta_1 \in (0, 1)$ solving
$T(\bar\theta_1) = \bar\theta_1 + \eta / h(\bar\theta_1) = 1$ (equivalently
$(1 - \bar\theta_1) h(\bar\theta_1) = \eta$) for $0 < \eta < h(0)$ (`lines 2443–2481`). -/
theorem existsUnique_killingThreshold {σ η : ℝ} (hσ : 0 < σ) (hη0 : 0 < η)
    (hη1 : η < discountH σ 0) :
    ∃! θbar₁ ∈ Ioo (0 : ℝ) 1,
      θbar₁ + η / discountH σ θbar₁ = 1 ∧ (1 - θbar₁) * discountH σ θbar₁ = η := by
  let f : ℝ → ℝ := fun θ ↦ (1 - θ) * discountH σ θ
  have hf_cont : Continuous f := (continuous_const.sub continuous_id).mul (continuous_discountH σ)
  have hf0 : f 0 = discountH σ 0 := by dsimp [f]; ring
  have hf1 : f 1 = 0 := by dsimp [f]; simp
  obtain ⟨θbar₁, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn
    (show η ∈ Icc (f 1) (f 0) from ⟨by rw [hf1]; exact hη0.le, by rw [hf0]; exact hη1.le⟩)
  have hθ_pos : 0 < θbar₁ := (eq_or_lt_of_le hθ_Icc.1).resolve_left fun h0' ↦ by
    subst h0'; rw [hf0] at hθ_eq; linarith
  have hθ_lt1 : θbar₁ < 1 := (eq_or_lt_of_le hθ_Icc.2).resolve_left fun h1' ↦ by
    subst h1'; rw [hf1] at hθ_eq; linarith
  refine ⟨θbar₁, ⟨⟨hθ_pos, hθ_lt1⟩, by
    linarith [(div_eq_iff (discountH_pos hσ hθ_lt1).ne').2 hθ_eq.symm], hθ_eq⟩, fun y hy ↦ ?_⟩
  exact (strictAntiOn_one_sub_mul_discountH hσ).injOn hy.1.2.le hθ_lt1.le (hy.2.2.trans hθ_eq.symm)

/-- **Lemma 5 (Lemma on killing)** (`lines 2443–2569`):
for $\sigma > 0$ and $0 < \eta < h(0)$, at the unique threshold $\bar\theta_1 \in (0, 1)$ solving
$\bar\theta_1 + \eta / h(\bar\theta_1) = 1$, there exist $\kappa_c \in (0, 1)$ and equivalently
$\lambda_c > 0$ such that the linking equation is strictly broken across all
$\theta \in [0, \bar\theta_1]$. -/
theorem lemma5_killing {σ η : ℝ} (hσ : 0 < σ) (hη0 : 0 < η) (hη1 : η < discountH σ 0) :
    ∃ θbar₁ ∈ Ioo (0 : ℝ) 1,
      θbar₁ + η / discountH σ θbar₁ = 1 ∧
      (∃ κ_c ∈ Ioo (0 : ℝ) 1, ∀ κ ∈ Ioc (0 : ℝ) κ_c,
        let lam_κ := (κ⁻¹ - 1) / η
        ∀ θ ∈ Icc (0 : ℝ) θbar₁,
          discountG σ θ + Real.log κ⁻¹ / lam_κ <
            discountG σ (θ + (κ⁻¹ - 1) / (lam_κ * discountH σ θ))) ∧
      (∃ lam_c > 0, ∀ lam ≥ lam_c,
        let κ_lam := (1 + η * lam)⁻¹
        ∀ θ ∈ Icc (0 : ℝ) θbar₁,
          discountG σ θ + Real.log κ_lam⁻¹ / lam <
            discountG σ (θ + (κ_lam⁻¹ - 1) / (lam * discountH σ θ))) := by
  obtain ⟨θbar₁, ⟨hθ_Ioo, hθ_T, hθ_eq⟩, -⟩ := existsUnique_killingThreshold hσ hη0 hη1
  let Δ : ℝ → ℝ := fun θ ↦ discountG σ (θ + η / discountH σ θ) - discountG σ θ
  have hΔ_cont : ContinuousOn Δ (Icc 0 θbar₁) :=
    ((continuous_discountG σ).comp_continuousOn (continuousOn_id.add
      (continuousOn_const.div (continuous_discountH σ).continuousOn fun θ (hθ : θ ∈ Icc 0 θbar₁) ↦
        (discountH_pos hσ (hθ.2.trans_lt hθ_Ioo.2)).ne'))).sub
      (continuous_discountG σ).continuousOn
  obtain ⟨θmin, hθmin_mem, hθmin_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hθ_Ioo.1.le) hΔ_cont
  have hT_le_one : ∀ θ ∈ Icc (0 : ℝ) θbar₁, θ + η / discountH σ θ ≤ 1 := fun θ hθ ↦ by
    have hh_pos := discountH_pos hσ (hθ.2.trans_lt hθ_Ioo.2)
    have hanti := (strictAntiOn_one_sub_mul_discountH hσ).antitoneOn
      (hθ.2.trans_lt hθ_Ioo.2).le hθ_Ioo.2.le hθ.2
    linarith [(div_le_iff₀ hh_pos).2 (hθ_eq ▸ hanti)]
  have hm_pos : 0 < Δ θmin := sub_pos.2 (strictMonoOn_discountG_Iic hσ
    (hθmin_mem.2.trans_lt hθ_Ioo.2).le (hT_le_one θmin hθmin_mem)
    (by linarith [div_pos hη0 (discountH_pos hσ (hθmin_mem.2.trans_lt hθ_Ioo.2))]))
  set δ : ℝ := Δ θmin / η
  have hδ_pos : 0 < δ := div_pos hm_pos hη0
  set R : ℝ := max 2 ((2 / δ + 1) ^ 2)
  have hR_gt1 : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set κ_c : ℝ := R⁻¹
  have hκc_pos : 0 < κ_c := inv_pos.2 (zero_lt_one.trans hR_gt1)
  have hκc_lt1 : κ_c < 1 := inv_lt_one_of_one_lt₀ hR_gt1
  have hlog_small : ∀ κ ∈ Ioc (0 : ℝ) κ_c, Real.log κ⁻¹ / (κ⁻¹ - 1) < δ := by
    intro κ hκ; set u : ℝ := κ⁻¹
    have hu_ge : R ≤ u := (le_inv_comm₀ hκ.1 (zero_lt_one.trans hR_gt1)).1 hκ.2
    have hu_gt1 : 1 < u := hR_gt1.trans_le hu_ge
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
    have hsq_gt1 : 1 < √u := by simpa using Real.sqrt_lt_sqrt zero_le_one hu_gt1
    have hlog_le : Real.log u ≤ 2 * (√u - 1) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu_pos), Real.log_sqrt hu_pos.le]
    have hfac : u - 1 = (√u - 1) * (√u + 1) := by nlinarith [Real.sq_sqrt hu_pos.le]
    have hbound : Real.log u / (u - 1) ≤ 2 / (√u + 1) := by
      rw [div_le_div_iff₀ (sub_pos.2 hu_gt1) (by linarith), hfac]; nlinarith [sub_pos.2 hsq_gt1]
    have hsq_ge : 2 / δ + 1 ≤ √u := by
      have hsqrt := Real.sqrt_le_sqrt ((le_max_right _ _).trans hu_ge)
      rwa [Real.sqrt_sq (by positivity)] at hsqrt
    have hstrict : 2 / (√u + 1) < δ := by
      rw [div_lt_iff₀ (by linarith)]
      have h1' : 2 / δ * δ < (√u + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
      rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1'; linarith
    exact hbound.trans_lt hstrict
  have hmain_κ : ∀ κ ∈ Ioc (0 : ℝ) κ_c,
      let lam_κ := (κ⁻¹ - 1) / η
      ∀ θ ∈ Icc (0 : ℝ) θbar₁,
        discountG σ θ + Real.log κ⁻¹ / lam_κ <
          discountG σ (θ + (κ⁻¹ - 1) / (lam_κ * discountH σ θ)) := by
    intro κ hκ lam_κ θ hθ
    have hκsub : 0 < κ⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hκ.1).2 (hκ.2.trans_lt hκc_lt1))
    have hstep : (κ⁻¹ - 1) / (lam_κ * discountH σ θ) = η / discountH σ θ := by
      dsimp [lam_κ]
      field_simp [hη0.ne', hκsub.ne', (discountH_pos hσ (hθ.2.trans_lt hθ_Ioo.2)).ne']
    have hlog_eq : Real.log κ⁻¹ / lam_κ = η * (Real.log κ⁻¹ / (κ⁻¹ - 1)) := by
      dsimp [lam_κ]; field_simp [hη0.ne', hκsub.ne']
    rw [hstep, hlog_eq]
    have hlt1 := mul_lt_mul_of_pos_left (hlog_small κ hκ) hη0
    have hηδ : η * δ = Δ θmin := mul_div_cancel₀ _ hη0.ne'
    have hmin_le : Δ θmin ≤ Δ θ := hθmin_min hθ
    dsimp only [Δ] at hmin_le; linarith
  set lam_c : ℝ := (κ_c⁻¹ - 1) / η
  have hlam_c_pos : 0 < lam_c := div_pos (sub_pos.2 (by rwa [inv_inv])) hη0
  refine ⟨θbar₁, hθ_Ioo, hθ_T, ⟨κ_c, ⟨hκc_pos, hκc_lt1⟩, hmain_κ⟩, ⟨lam_c, hlam_c_pos, ?_⟩⟩
  intro lam hlam κ_lam θ hθ
  have hden_pos : 0 < 1 + η * lam := by nlinarith [hlam_c_pos.trans_le hlam]
  have hκ_le : κ_lam ≤ κ_c := by
    dsimp [κ_lam]; rw [inv_le_iff_one_le_mul₀ hden_pos]
    have h2' : κ_c⁻¹ ≤ 1 + η * lam := by linarith [(div_le_iff₀ hη0).1 hlam]
    linarith [mul_le_mul_of_nonneg_left h2' hκc_pos.le, mul_inv_cancel₀ hκc_pos.ne']
  have hlam_eq : (κ_lam⁻¹ - 1) / η = lam := by
    dsimp [κ_lam]; rw [inv_inv]; field_simp [hη0.ne']; ring
  simpa only [hlam_eq] using hmain_κ κ_lam ⟨inv_pos.2 hden_pos, hκ_le⟩ θ hθ

end Papers.arxiv_2210_11315
