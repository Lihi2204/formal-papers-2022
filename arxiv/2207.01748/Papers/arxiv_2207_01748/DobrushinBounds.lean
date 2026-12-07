module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2207_01748.EmpiricalFlow
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Flow Profile Derivatives, Potential Variations, and Spatial Quadratic Kernel

Analytic kernel and Lipschitz estimates from Appendix A.1 (`schneider_article.tex`,
lines 1406–1656) and Section 3.3 of Della Noce and Cournède (`arXiv:2207.01748`):

## Main declarations

* `Papers.arxiv_2207_01748.thetaDist`, `Papers.arxiv_2207_01748.phaseDist`, and
  `Papers.arxiv_2207_01748.wassersteinPhaseCost` — the weighted metrics `m_Θ` and `m_𝒵` on
  `ℝ₊* × Θ` (Eq. (45)) and the `W₁` optimal transport cost over `TauCeti.IsCoupling`.
* `Papers.arxiv_2207_01748.flowProfile`, `Papers.arxiv_2207_01748.flowProfile_gamma_lip`,
  `Papers.arxiv_2207_01748.flowProfile_s_lip`, `Papers.arxiv_2207_01748.flowProfile_S_lip`,
  and `Papers.arxiv_2207_01748.flowProfile_C_lip` — partial Lipschitz bounds for
  `𝒮(t, s, γ, S, C) = sₘ (s / sₘ)^{e^{-γ t}} (S / sₘ)^C`.
* `Papers.arxiv_2207_01748.competitionPotential_variation_bound` — partial variation estimates
  (Eq. (84)) for `C(s, s', d)` in `s`, `s'`, and `d²`.
* `Papers.arxiv_2207_01748.spatialQuadKernel` and
  `Papers.arxiv_2207_01748.integral_norm_add_sub_two_sq_le` — the quadratic spatial kernel
  `k^x(x₁, μ₁, μ₂)` (Eq. (87), repaired with `+ 4 ‖x₁‖²`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-! ### Weighted metrics `m_Θ`, `m_𝒵` and coupling transport cost (Section 3.3, Eq. (45)) -/

/-- Weighted trait metric `m_Θ((x₁, S₁, γ₁), (x₂, S₂, γ₂))` (`schneider_article.tex`, Eq. (45)). -/
@[expose, nolint defsWithUnderscore]
def thetaDist (sₘ ℓ τᵣ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  ‖θ₁.1 - θ₂.1‖ / ℓ + |θ₁.2.1 - θ₂.2.1| / sₘ + τᵣ * |θ₁.2.2 - θ₂.2.2|

lemma thetaDist_def (sₘ ℓ τᵣ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    thetaDist sₘ ℓ τᵣ θ₁ θ₂ =
      ‖θ₁.1 - θ₂.1‖ / ℓ + |θ₁.2.1 - θ₂.2.1| / sₘ + τᵣ * |θ₁.2.2 - θ₂.2.2| :=
  rfl

/-- Weighted phase-space metric `m_𝒵((s₁, θ₁), (s₂, θ₂))` (`schneider_article.tex`, Eq. (45)). -/
@[expose, nolint defsWithUnderscore]
def phaseDist (sₘ ℓ τᵣ : ℝ) (z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  |z₁.1 - z₂.1| / sₘ + thetaDist sₘ ℓ τᵣ z₁.2 z₂.2

lemma phaseDist_def (sₘ ℓ τᵣ : ℝ) (z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    phaseDist sₘ ℓ τᵣ z₁ z₂ = |z₁.1 - z₂.1| / sₘ + thetaDist sₘ ℓ τᵣ z₁.2 z₂.2 :=
  rfl

lemma thetaDist_nonneg {sₘ ℓ τᵣ : ℝ} (hsₘ : 0 < sₘ) (hℓ : 0 < ℓ) (hτᵣ : 0 < τᵣ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    0 ≤ thetaDist sₘ ℓ τᵣ θ₁ θ₂ := by
  dsimp [thetaDist]
  positivity

lemma phaseDist_nonneg {sₘ ℓ τᵣ : ℝ} (hsₘ : 0 < sₘ) (hℓ : 0 < ℓ) (hτᵣ : 0 < τᵣ)
    (z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    0 ≤ phaseDist sₘ ℓ τᵣ z₁ z₂ := by
  have := thetaDist_nonneg hsₘ hℓ hτᵣ z₁.2 z₂.2
  dsimp [phaseDist]
  positivity

/-- Optimal transport `W₁` cost with respect to the weighted phase-space metric `m_𝒵` over all
couplings `π` of `μ` and `ν` (`TauCeti.IsCoupling π μ ν`). -/
@[nolint defsWithUnderscore]
noncomputable def wassersteinPhaseCost (sₘ ℓ τᵣ : ℝ)
    (μ ν : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) : ℝ≥0∞ :=
  ⨅ (π : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
      (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))) (_ : TauCeti.IsCoupling π μ ν),
    ∫⁻ w, ENNReal.ofReal (phaseDist sₘ ℓ τᵣ w.1 w.2) ∂π

theorem wassersteinPhaseCost_le_of_isCoupling {sₘ ℓ τᵣ : ℝ}
    {μ ν : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {π : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
      (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))}
    (hπ : TauCeti.IsCoupling π μ ν) :
    wassersteinPhaseCost sₘ ℓ τᵣ μ ν ≤ ∫⁻ w, ENNReal.ofReal (phaseDist sₘ ℓ τᵣ w.1 w.2) ∂π :=
  iInf₂_le π hπ

/-! ### Flow profile `𝒮(t, s, γ, S, C)` and partial-derivative bounds (Appendix A.1) -/

/-- Smooth flow profile `𝒮(t, s, γ, S, C) = sₘ (s / sₘ)^{e^{-γ t}} (S / sₘ)^C`
(`schneider_article.tex`, Appendix A.1, line 1433). -/
@[expose, nolint defsWithUnderscore]
noncomputable def flowProfile (sₘ t s γ S C : ℝ) : ℝ :=
  sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C

lemma flowProfile_def (sₘ t s γ S C : ℝ) :
    flowProfile sₘ t s γ S C = sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C :=
  rfl

lemma flowProfile_pos {sₘ t s γ S C : ℝ} (hsₘ : 0 < sₘ) (hs : 0 < s) (hS : 0 < S) :
    0 < flowProfile sₘ t s γ S C := by
  dsimp [flowProfile]
  exact mul_pos (mul_pos hsₘ (Real.rpow_pos_of_pos (div_pos hs hsₘ) _))
    (Real.rpow_pos_of_pos (div_pos hS hsₘ) _)

private lemma base_rpow_exp_le {sₘ s s₀Max γ t : ℝ} (hsₘ : 0 < sₘ)
    (hs1 : sₘ ≤ s) (hs2 : s ≤ s₀Max) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    sₘ * (s / sₘ) ^ Real.exp (-γ * t) ≤ s₀Max := by
  have hge1 : 1 ≤ s / sₘ := (one_le_div hsₘ).mpr hs1
  have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) ht)
  have hrpow : (s / sₘ) ^ Real.exp (-γ * t) ≤ (s / sₘ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hge1 hexp_le1
  rw [Real.rpow_one] at hrpow
  calc sₘ * (s / sₘ) ^ Real.exp (-γ * t) ≤ sₘ * (s / sₘ) :=
        mul_le_mul_of_nonneg_left hrpow hsₘ.le
    _ = s := mul_div_cancel₀ _ hsₘ.ne'
    _ ≤ s₀Max := hs2

private lemma S_rpow_C_le_exp {sₘ Rₘ S C : ℝ} (hsₘ : 0 < sₘ)
    (hS1 : sₘ ≤ S) (hS2 : S ≤ sₘ * Real.exp Rₘ) (hC : C ≤ 1) :
    (S / sₘ) ^ C ≤ Real.exp Rₘ := by
  have hge1 : 1 ≤ S / sₘ := (one_le_div hsₘ).mpr hS1
  have hrpow : (S / sₘ) ^ C ≤ (S / sₘ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hge1 hC
  rw [Real.rpow_one] at hrpow
  exact hrpow.trans ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS2))

private lemma log_S_div_le {sₘ Rₘ S : ℝ} (hsₘ : 0 < sₘ)
    (hS1 : sₘ ≤ S) (hS2 : S ≤ sₘ * Real.exp Rₘ) :
    0 ≤ Real.log (S / sₘ) ∧ Real.log (S / sₘ) ≤ Rₘ := by
  refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr hS1), ?_⟩
  rw [← Real.log_exp Rₘ]
  exact Real.log_le_log (div_pos (hsₘ.trans_le hS1) hsₘ)
    ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS2))

/-- Lipschitz bound of `𝒮(t, s, γ, S, C)` in `γ` (`schneider_article.tex`, lines 1465–1475). -/
theorem flowProfile_gamma_lip {sₘ Rₘ s₀Max t s S C γ₁ γ₂ : ℝ}
    (hsₘ : 0 < sₘ) (hs1 : sₘ ≤ s) (hs2 : s ≤ s₀Max)
    (hS1 : sₘ ≤ S) (hS2 : S ≤ sₘ * Real.exp Rₘ)
    (hC : C ≤ 1) (ht : 0 ≤ t) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    |flowProfile sₘ t s γ₁ S C - flowProfile sₘ t s γ₂ S C| ≤
      t * s₀Max * Real.log (s / sₘ) * Real.exp Rₘ * |γ₁ - γ₂| := by
  let a : ℝ := min γ₁ γ₂
  let b : ℝ := max γ₁ γ₂
  have ha0 : 0 ≤ a := le_min hγ₁ hγ₂
  let g : ℝ → ℝ := fun γ ↦ flowProfile sₘ t s γ S C
  let g' : ℝ → ℝ := fun γ ↦
    -t * Real.exp (-γ * t) * Real.log (s / sₘ) * flowProfile sₘ t s γ S C
  have hderiv : ∀ γ ∈ Icc a b, HasDerivAt g (g' γ) γ := by
    intro γ _
    have hs_pos : 0 < s / sₘ := div_pos (hsₘ.trans_le hs1) hsₘ
    have hfun : g = fun u ↦ (sₘ * (S / sₘ) ^ C) *
        Real.exp (Real.log (s / sₘ) * Real.exp (-u * t)) := by
      ext u
      dsimp [g, flowProfile]
      rw [Real.rpow_def_of_pos hs_pos]
      ring
    rw [hfun]
    have hlin : HasDerivAt (fun u ↦ -u * t) (-t) γ := by
      simpa using ((hasDerivAt_id γ).neg.mul_const t)
    have hexp1 : HasDerivAt (fun u ↦ Real.exp (-u * t)) (Real.exp (-γ * t) * (-t)) γ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-γ * t)).comp γ hlin
    have hexp2 : HasDerivAt (fun u ↦ (sₘ * (S / sₘ) ^ C) *
        Real.exp (Real.log (s / sₘ) * Real.exp (-u * t)))
        ((sₘ * (S / sₘ) ^ C) * (Real.exp (Real.log (s / sₘ) * Real.exp (-γ * t)) *
          (Real.log (s / sₘ) * (Real.exp (-γ * t) * (-t))))) γ := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp _).comp γ (hexp1.const_mul (Real.log (s / sₘ)))).const_mul
          (sₘ * (S / sₘ) ^ C)
    convert hexp2 using 1
    dsimp [g', flowProfile]
    rw [Real.rpow_def_of_pos hs_pos]
    ring
  let M : ℝ := t * s₀Max * Real.log (s / sₘ) * Real.exp Rₘ
  have hbound : ∀ γ ∈ Icc a b, ‖g' γ‖ ≤ M := by
    intro γ hγ
    rw [Real.norm_eq_abs]
    dsimp [g', flowProfile]
    have hγ0 : 0 ≤ γ := ha0.trans hγ.1
    have hlog := Real.log_nonneg ((one_le_div hsₘ).mpr hs1)
    have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0) ht)
    have hs₀_pos : 0 < s₀Max := (hsₘ.trans_le hs1).trans_le hs2
    have hb1 := base_rpow_exp_le hsₘ hs1 hs2 hγ0 ht
    have hb2 := S_rpow_C_le_exp hsₘ hS1 hS2 hC
    have hb2_nonneg : 0 ≤ (S / sₘ) ^ C :=
      Real.rpow_nonneg (div_nonneg (hsₘ.trans_le hS1).le hsₘ.le) _
    have hprod_nonneg : 0 ≤ sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C := by
      have := Real.rpow_nonneg (div_nonneg (hsₘ.trans_le hs1).le hsₘ.le) (Real.exp (-γ * t))
      positivity
    have habs : |-t * Real.exp (-γ * t) * Real.log (s / sₘ) *
        (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C)| =
        t * Real.exp (-γ * t) * Real.log (s / sₘ) *
        (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C) := by
      have hpos_prod : 0 ≤ t * Real.exp (-γ * t) * Real.log (s / sₘ) *
          (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C) := by
        positivity
      rw [show -t * Real.exp (-γ * t) * Real.log (s / sₘ) *
          (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C) =
          -(t * Real.exp (-γ * t) * Real.log (s / sₘ) *
            (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C)) by ring,
        abs_neg, abs_of_nonneg hpos_prod]
    rw [habs]
    calc t * Real.exp (-γ * t) * Real.log (s / sₘ) *
          (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C)
        ≤ t * 1 * Real.log (s / sₘ) * (s₀Max * Real.exp Rₘ) := by gcongr
      _ = M := by dsimp [M]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun γ hγ ↦ (hderiv γ hγ).hasDerivWithinAt) hbound (convex_Icc a b)
    (⟨min_le_left _ _, le_max_left _ _⟩ : γ₁ ∈ Icc a b)
    (⟨min_le_right _ _, le_max_right _ _⟩ : γ₂ ∈ Icc a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm γ₂] at hmvt
  exact hmvt

/-- Lipschitz bound of `𝒮(t, s, γ, S, C)` in `s` (`schneider_article.tex`, lines 1482–1484). -/
theorem flowProfile_s_lip {sₘ Rₘ t γ S C s₁ s₂ : ℝ}
    (hsₘ : 0 < sₘ) (hS1 : sₘ ≤ S) (hS2 : S ≤ sₘ * Real.exp Rₘ)
    (hC : C ≤ 1) (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hs₁ : sₘ ≤ s₁) (hs₂ : sₘ ≤ s₂) :
    |flowProfile sₘ t s₁ γ S C - flowProfile sₘ t s₂ γ S C| ≤ Real.exp Rₘ * |s₁ - s₂| := by
  let a : ℝ := min s₁ s₂
  let b : ℝ := max s₁ s₂
  have ha_ge : sₘ ≤ a := le_min hs₁ hs₂
  let g : ℝ → ℝ := fun s ↦ flowProfile sₘ t s γ S C
  let g' : ℝ → ℝ := fun s ↦
    Real.exp (-γ * t) * (S / sₘ) ^ C * (s / sₘ) ^ (Real.exp (-γ * t) - 1)
  have hderiv : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s := by
    intro s hs
    have hs_pos : 0 < s := hsₘ.trans_le (ha_ge.trans hs.1)
    have hdiv : HasDerivAt (fun u ↦ u / sₘ) (1 / sₘ) s := by
      simpa using (hasDerivAt_id s).div_const sₘ
    have hrpow : HasDerivAt (fun u ↦ (u / sₘ) ^ Real.exp (-γ * t))
        ((1 / sₘ) * Real.exp (-γ * t) * (s / sₘ) ^ (Real.exp (-γ * t) - 1)) s :=
      hdiv.rpow_const (Or.inl (div_pos hs_pos hsₘ).ne')
    have hmul := (hrpow.const_mul sₘ).mul_const ((S / sₘ) ^ C)
    convert hmul using 1
    · rfl
    · dsimp [g']
      field_simp [hsₘ.ne']
  have hbound : ∀ s ∈ Icc a b, ‖g' s‖ ≤ Real.exp Rₘ := by
    intro s hs
    rw [Real.norm_eq_abs]
    have hs_ge1 : 1 ≤ s / sₘ := (one_le_div hsₘ).mpr (ha_ge.trans hs.1)
    have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) ht)
    have hrpow_le1 : (s / sₘ) ^ (Real.exp (-γ * t) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs_ge1 (by linarith)
    have hS_le := S_rpow_C_le_exp hsₘ hS1 hS2 hC
    have hS_nonneg : 0 ≤ (S / sₘ) ^ C :=
      Real.rpow_nonneg (div_nonneg (hsₘ.trans_le hS1).le hsₘ.le) C
    have hnonneg : 0 ≤ Real.exp (-γ * t) * (S / sₘ) ^ C * (s / sₘ) ^ (Real.exp (-γ * t) - 1) := by
      have := Real.rpow_nonneg (zero_le_one.trans hs_ge1) (Real.exp (-γ * t) - 1)
      positivity
    rw [abs_of_nonneg hnonneg]
    calc Real.exp (-γ * t) * (S / sₘ) ^ C * (s / sₘ) ^ (Real.exp (-γ * t) - 1)
        ≤ 1 * Real.exp Rₘ * 1 := by gcongr
      _ = Real.exp Rₘ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc a b)
    (⟨min_le_left _ _, le_max_left _ _⟩ : s₁ ∈ Icc a b)
    (⟨min_le_right _ _, le_max_right _ _⟩ : s₂ ∈ Icc a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm s₂] at hmvt
  exact hmvt

/-- Lipschitz bound of `𝒮(t, s, γ, S, C)` in `S` (`schneider_article.tex`, lines 1485–1488). -/
theorem flowProfile_S_lip {sₘ s₀Max t s γ C S₁ S₂ : ℝ}
    (hsₘ : 0 < sₘ) (hs1 : sₘ ≤ s) (hs2 : s ≤ s₀Max)
    (hC1 : -1 ≤ C) (hC2 : C ≤ 1) (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hS₁ : sₘ ≤ S₁) (hS₂ : sₘ ≤ S₂) :
    |flowProfile sₘ t s γ S₁ C - flowProfile sₘ t s γ S₂ C| ≤ (s₀Max / sₘ) * |S₁ - S₂| := by
  let a : ℝ := min S₁ S₂
  let b : ℝ := max S₁ S₂
  have ha_ge : sₘ ≤ a := le_min hS₁ hS₂
  let g : ℝ → ℝ := fun S ↦ flowProfile sₘ t s γ S C
  let g' : ℝ → ℝ := fun S ↦
    C * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ (C - 1)
  have hderiv : ∀ S ∈ Icc a b, HasDerivAt g (g' S) S := by
    intro S hS
    have hS_pos : 0 < S := hsₘ.trans_le (ha_ge.trans hS.1)
    have hdiv : HasDerivAt (fun u ↦ u / sₘ) (1 / sₘ) S := by
      simpa using (hasDerivAt_id S).div_const sₘ
    have hrpow : HasDerivAt (fun u ↦ (u / sₘ) ^ C) ((1 / sₘ) * C * (S / sₘ) ^ (C - 1)) S :=
      hdiv.rpow_const (Or.inl (div_pos hS_pos hsₘ).ne')
    have hmul := hrpow.const_mul (sₘ * (s / sₘ) ^ Real.exp (-γ * t))
    convert hmul using 1
    · rfl
    · dsimp [g']
      field_simp [hsₘ.ne']
  have hbound : ∀ S ∈ Icc a b, ‖g' S‖ ≤ s₀Max / sₘ := by
    intro S hS
    rw [Real.norm_eq_abs]
    have hS_ge1 : 1 ≤ S / sₘ := (one_le_div hsₘ).mpr (ha_ge.trans hS.1)
    have hrpow_le1 : (S / sₘ) ^ (C - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS_ge1 (by linarith)
    have hC_abs : |C| ≤ 1 := abs_le.mpr ⟨hC1, hC2⟩
    have hs₀_pos : 0 < s₀Max := (hsₘ.trans_le hs1).trans_le hs2
    have hs_base := base_rpow_exp_le hsₘ hs1 hs2 hγ ht
    have hs_rpow_le : (s / sₘ) ^ Real.exp (-γ * t) ≤ s₀Max / sₘ := by
      rw [le_div_iff₀ hsₘ, mul_comm]
      exact hs_base
    have hnonneg1 : 0 ≤ (s / sₘ) ^ Real.exp (-γ * t) :=
      Real.rpow_nonneg (div_nonneg (hsₘ.trans_le hs1).le hsₘ.le) _
    have hnonneg2 : 0 ≤ (S / sₘ) ^ (C - 1) :=
      Real.rpow_nonneg (zero_le_one.trans hS_ge1) _
    rw [abs_mul, abs_mul, abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2]
    calc |C| * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ (C - 1)
        ≤ 1 * (s₀Max / sₘ) * 1 := by gcongr
      _ = s₀Max / sₘ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun S hS ↦ (hderiv S hS).hasDerivWithinAt) hbound (convex_Icc a b)
    (⟨min_le_left _ _, le_max_left _ _⟩ : S₁ ∈ Icc a b)
    (⟨min_le_right _ _, le_max_right _ _⟩ : S₂ ∈ Icc a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm S₂] at hmvt
  exact hmvt

/-- Lipschitz bound of `𝒮(t, s, γ, S, C)` in `C` (`schneider_article.tex`, lines 1496–1504). -/
theorem flowProfile_C_lip {sₘ Rₘ s₀Max t s γ S C₁ C₂ : ℝ}
    (hsₘ : 0 < sₘ) (hs1 : sₘ ≤ s) (hs2 : s ≤ s₀Max)
    (hS1 : sₘ ≤ S) (hS2 : S ≤ sₘ * Real.exp Rₘ)
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hC₁ : C₁ ≤ 1) (hC₂ : C₂ ≤ 1) :
    |flowProfile sₘ t s γ S C₁ - flowProfile sₘ t s γ S C₂| ≤
      s₀Max * Real.exp Rₘ * Rₘ * |C₁ - C₂| := by
  let a : ℝ := min C₁ C₂
  let b : ℝ := max C₁ C₂
  have hb_le1 : b ≤ 1 := max_le hC₁ hC₂
  let g : ℝ → ℝ := fun C ↦ flowProfile sₘ t s γ S C
  let g' : ℝ → ℝ := fun C ↦ Real.log (S / sₘ) * flowProfile sₘ t s γ S C
  have hderiv : ∀ C ∈ Icc a b, HasDerivAt g (g' C) C := by
    intro C _
    have hS_pos : 0 < S / sₘ := div_pos (hsₘ.trans_le hS1) hsₘ
    have hfun : g = fun u ↦ (sₘ * (s / sₘ) ^ Real.exp (-γ * t)) *
        Real.exp (Real.log (S / sₘ) * u) := by
      ext u
      dsimp [g, flowProfile]
      rw [Real.rpow_def_of_pos hS_pos]
    rw [hfun]
    have hexp : HasDerivAt (fun u ↦ (sₘ * (s / sₘ) ^ Real.exp (-γ * t)) *
        Real.exp (Real.log (S / sₘ) * u))
        ((sₘ * (s / sₘ) ^ Real.exp (-γ * t)) *
          (Real.exp (Real.log (S / sₘ) * C) * Real.log (S / sₘ))) C := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp _).comp C
          (by simpa using (hasDerivAt_id C).const_mul (Real.log (S / sₘ)))).const_mul
          (sₘ * (s / sₘ) ^ Real.exp (-γ * t))
    convert hexp using 1
    dsimp [g', flowProfile]
    rw [Real.rpow_def_of_pos hS_pos]
    ring
  have hbound : ∀ C ∈ Icc a b, ‖g' C‖ ≤ s₀Max * Real.exp Rₘ * Rₘ := by
    intro C hC
    rw [Real.norm_eq_abs]
    dsimp [g', flowProfile]
    have hlog := log_S_div_le hsₘ hS1 hS2
    have hlog0 : 0 ≤ Real.log (S / sₘ) := hlog.1
    have hlog_le : Real.log (S / sₘ) ≤ Rₘ := hlog.2
    have hRₘ_nonneg : 0 ≤ Rₘ := hlog0.trans hlog_le
    have hs₀_pos : 0 < s₀Max := (hsₘ.trans_le hs1).trans_le hs2
    have hb1 := base_rpow_exp_le hsₘ hs1 hs2 hγ ht
    have hb2 := S_rpow_C_le_exp hsₘ hS1 hS2 (hC.2.trans hb_le1)
    have hb2_nonneg : 0 ≤ (S / sₘ) ^ C :=
      Real.rpow_nonneg (div_nonneg (hsₘ.trans_le hS1).le hsₘ.le) _
    have hprod_nonneg : 0 ≤ sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C := by
      have := Real.rpow_nonneg (div_nonneg (hsₘ.trans_le hs1).le hsₘ.le) (Real.exp (-γ * t))
      positivity
    have hnonneg : 0 ≤ Real.log (S / sₘ) *
        (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C) := by
      positivity
    rw [abs_of_nonneg hnonneg]
    calc Real.log (S / sₘ) * (sₘ * (s / sₘ) ^ Real.exp (-γ * t) * (S / sₘ) ^ C)
        ≤ Rₘ * (s₀Max * Real.exp Rₘ) := by gcongr
      _ = s₀Max * Real.exp Rₘ * Rₘ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun C hC ↦ (hderiv C hC).hasDerivWithinAt) hbound (convex_Icc a b)
    (⟨min_le_left _ _, le_max_left _ _⟩ : C₁ ∈ Icc a b)
    (⟨min_le_right _ _, le_max_right _ _⟩ : C₂ ∈ Icc a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm C₂] at hmvt
  exact hmvt

/-! ### Variation bounds for `C(s, s', d)` (Eq. (84)) and spatial kernel `k^x` (Eq. (87)) -/

private lemma log_sub_log_abs_le {sMin s₁ s₂ : ℝ} (hsMin : 0 < sMin)
    (hs₁ : sMin ≤ s₁) (hs₂ : sMin ≤ s₂) :
    |Real.log s₁ - Real.log s₂| ≤ |s₁ - s₂| / sMin := by
  have hlog_eq : Real.log s₁ - Real.log s₂ = Real.log (s₁ / s₂) :=
    (Real.log_div (hsMin.trans_le hs₁).ne' (hsMin.trans_le hs₂).ne').symm
  rcases le_total s₁ s₂ with h12 | h21
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hsMin.trans_le hs₁) h12)),
      abs_of_nonpos (sub_nonpos.mpr h12)]
    have hlog_neg : -Real.log (s₁ / s₂) = Real.log (s₂ / s₁) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_eq, hlog_neg]
    have hle := Real.log_le_sub_one_of_pos (div_pos (hsMin.trans_le hs₂) (hsMin.trans_le hs₁))
    have hdiv_le : s₂ / s₁ - 1 ≤ (s₂ - s₁) / sMin := by
      rw [div_sub_one (hsMin.trans_le hs₁).ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr h12) hsMin hs₁
    have hneg_eq : -(s₁ - s₂) / sMin = (s₂ - s₁) / sMin := by ring
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hsMin.trans_le hs₂) h21)),
      abs_of_nonneg (sub_nonneg.mpr h21), hlog_eq]
    have hle := Real.log_le_sub_one_of_pos (div_pos (hsMin.trans_le hs₁) (hsMin.trans_le hs₂))
    have hdiv_le : s₁ / s₂ - 1 ≤ (s₁ - s₂) / sMin := by
      rw [div_sub_one (hsMin.trans_le hs₂).ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr h21) hsMin hs₂
    linarith

/-- Variation bound of `C(s, s', d)` with respect to `s`, `s'`, and `d²`
(`schneider_article.tex`, Appendix A.1, Eq. (84), lines 1574–1596). -/
theorem competitionPotential_variation_bound {sₘ Rₘ σᵣ σₓ sMinN s₁ s₂ s₁' s₂' d₁ d₂ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hσₓ : 0 < σₓ)
    (hsMinN_pos : 0 < sMinN)
    (hs₁ : sMinN ≤ s₁) (hs₂ : sMinN ≤ s₂)
    (hs₁'_low : sₘ ≤ s₁') (hs₁'_high : s₁' ≤ sₘ * Real.exp Rₘ)
    (hs₂'_low : sₘ ≤ s₂') (hs₂'_high : s₂' ≤ sₘ * Real.exp Rₘ) :
    |competitionPotential sₘ Rₘ σᵣ σₓ s₁ s₁' d₁ - competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₂| ≤
      (1 / (2 * sMinN * σᵣ)) * |s₁ - s₂| +
        ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * |s₁' - s₂'| +
        (1 / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| := by
  let r₁ : ℝ := Real.log (s₁ / sₘ)
  let r₂ : ℝ := Real.log (s₂ / sₘ)
  let r₁' : ℝ := Real.log (s₁' / sₘ)
  let r₂' : ℝ := Real.log (s₂' / sₘ)
  have hr₁_eq : s₁ = sₘ * Real.exp r₁ := by
    dsimp [r₁]; rw [Real.exp_log (div_pos (hsMinN_pos.trans_le hs₁) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  have hr₂_eq : s₂ = sₘ * Real.exp r₂ := by
    dsimp [r₂]; rw [Real.exp_log (div_pos (hsMinN_pos.trans_le hs₂) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  have hr₁'_eq : s₁' = sₘ * Real.exp r₁' := by
    dsimp [r₁']; rw [Real.exp_log (div_pos (hsₘ.trans_le hs₁'_low) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  have hr₂'_eq : s₂' = sₘ * Real.exp r₂' := by
    dsimp [r₂']; rw [Real.exp_log (div_pos (hsₘ.trans_le hs₂'_low) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  have hr₁'_mem : r₁' ∈ Icc 0 Rₘ := log_S_div_le hsₘ hs₁'_low hs₁'_high
  have hr₂'_mem : r₂' ∈ Icc 0 Rₘ := log_S_div_le hsₘ hs₂'_low hs₂'_high
  have hr₁_diff : |r₁ - r₂| ≤ |s₁ - s₂| / sMinN := by
    have hdiff : r₁ - r₂ = Real.log s₁ - Real.log s₂ := by
      dsimp [r₁, r₂]
      rw [Real.log_div (hsMinN_pos.trans_le hs₁).ne' hsₘ.ne',
        Real.log_div (hsMinN_pos.trans_le hs₂).ne' hsₘ.ne']
      ring
    rw [hdiff]
    exact log_sub_log_abs_le hsMinN_pos hs₁ hs₂
  have hr₁'_diff : |r₁' - r₂'| ≤ |s₁' - s₂'| / sₘ := by
    have hdiff : r₁' - r₂' = Real.log s₁' - Real.log s₂' := by
      dsimp [r₁', r₂']
      rw [Real.log_div (hsₘ.trans_le hs₁'_low).ne' hsₘ.ne',
        Real.log_div (hsₘ.trans_le hs₂'_low).ne' hsₘ.ne']
      ring
    rw [hdiff]
    exact log_sub_log_abs_le hsₘ hs₁'_low hs₂'_low
  have hstep1 :
      |competitionPotential sₘ Rₘ σᵣ σₓ s₁ s₁' d₁ - competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₁' d₁| ≤
        (1 / (2 * sMinN * σᵣ)) * |s₁ - s₂| := by
    conv_lhs =>
      rw [hr₁_eq, hr₂_eq, hr₁'_eq,
        competitionPotential_eq_logCompetitionPotential hsₘ,
        competitionPotential_eq_logCompetitionPotential hsₘ]
    rw [logCompetitionPotential_def, logCompetitionPotential_def]
    let den : ℝ := 2 * Rₘ * (1 + d₁ ^ 2 / σₓ ^ 2)
    have hden_ge : 2 * Rₘ ≤ den := by
      have : 0 ≤ d₁ ^ 2 / σₓ ^ 2 := by positivity
      dsimp [den]; nlinarith
    have hden_pos : 0 < den := by linarith
    have hfac : |r₁' / den| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg hr₁'_mem.1 hden_pos.le),
        div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith [hr₁'_mem.2]
    have htan : |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₁' - r₂) / σᵣ)| ≤
        |r₁ - r₂| / σᵣ := by
      calc |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₁' - r₂) / σᵣ)|
          ≤ |(r₁' - r₁) / σᵣ - (r₁' - r₂) / σᵣ| := abs_tanh_sub_tanh_le _ _
        _ = |r₁ - r₂| / σᵣ := by
            rw [← sub_div, abs_div, abs_of_pos hσᵣ, show r₁' - r₁ - (r₁' - r₂) = -(r₁ - r₂) by ring,
              abs_neg]
    rw [← mul_sub, abs_mul, show (1 + Real.tanh ((r₁' - r₁) / σᵣ)) -
        (1 + Real.tanh ((r₁' - r₂) / σᵣ)) =
        Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₁' - r₂) / σᵣ) by ring]
    calc |r₁' / den| * |Real.tanh ((r₁' - r₁) / σᵣ) - Real.tanh ((r₁' - r₂) / σᵣ)|
        ≤ (1 / 2) * (|r₁ - r₂| / σᵣ) := by gcongr
      _ ≤ (1 / 2) * ((|s₁ - s₂| / sMinN) / σᵣ) := by gcongr
      _ = (1 / (2 * sMinN * σᵣ)) * |s₁ - s₂| := by ring
  have hstep2 :
      |competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₁' d₁ - competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₁| ≤
        ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * |s₁' - s₂'| := by
    conv_lhs =>
      rw [hr₂_eq, hr₁'_eq, hr₂'_eq,
        competitionPotential_eq_logCompetitionPotential hsₘ,
        competitionPotential_eq_logCompetitionPotential hsₘ]
    have hbox := logCompetitionPotential_lipschitz_in_box (σₓ := σₓ) (r₁ := r₂) (r₂ := r₂)
      hRₘ hσᵣ d₁ hr₁'_mem hr₂'_mem
    rw [sub_self, abs_zero, zero_add] at hbox
    calc |logCompetitionPotential Rₘ σᵣ σₓ r₂ r₁' d₁ -
            logCompetitionPotential Rₘ σᵣ σₓ r₂ r₂' d₁|
        ≤ (1 / Rₘ + 1 / (2 * σᵣ)) * |r₁' - r₂'| := hbox
      _ ≤ (1 / Rₘ + 1 / (2 * σᵣ)) * (|s₁' - s₂'| / sₘ) := by gcongr
      _ = ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * |s₁' - s₂'| := by
          field_simp [hRₘ.ne', hσᵣ.ne', hsₘ.ne']
  have hstep3 :
      |competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₁ - competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₂| ≤
        (1 / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| := by
    rw [competitionPotential_def, competitionPotential_def]
    let num : ℝ := Real.log (s₂' / sₘ) * (1 + Real.tanh (Real.log (s₂' / s₂) / σᵣ))
    let q₁ : ℝ := 2 * Rₘ * (1 + d₁ ^ 2 / σₓ ^ 2)
    let q₂ : ℝ := 2 * Rₘ * (1 + d₂ ^ 2 / σₓ ^ 2)
    have hq₁_ge : 2 * Rₘ ≤ q₁ := by
      have : 0 ≤ d₁ ^ 2 / σₓ ^ 2 := by positivity
      dsimp [q₁]; nlinarith
    have hq₂_ge : 2 * Rₘ ≤ q₂ := by
      have : 0 ≤ d₂ ^ 2 / σₓ ^ 2 := by positivity
      dsimp [q₂]; nlinarith
    have hq₁_pos : 0 < q₁ := by linarith
    have hq₂_pos : 0 < q₂ := by linarith
    have hnum_nonneg : 0 ≤ num :=
      mul_nonneg hr₂'_mem.1 (one_add_tanh_nonneg _)
    have hnum_le : num ≤ 2 * Rₘ := by
      have htan := one_add_tanh_le_two (Real.log (s₂' / s₂) / σᵣ)
      dsimp [num]; nlinarith [hr₂'_mem.1, hr₂'_mem.2]
    have hrew : Real.log (s₂' / sₘ) / q₁ * (1 + Real.tanh (Real.log (s₂' / s₂) / σᵣ)) -
        Real.log (s₂' / sₘ) / q₂ * (1 + Real.tanh (Real.log (s₂' / s₂) / σᵣ)) =
        num * ((q₂ - q₁) / (q₁ * q₂)) := by
      dsimp [num]; field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hrew, abs_mul, abs_of_nonneg hnum_nonneg, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    have hq_diff : |q₂ - q₁| = (2 * Rₘ / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| := by
      dsimp [q₁, q₂]
      rw [show 2 * Rₘ * (1 + d₂ ^ 2 / σₓ ^ 2) - 2 * Rₘ * (1 + d₁ ^ 2 / σₓ ^ 2) =
          -(2 * Rₘ / σₓ ^ 2) * (d₁ ^ 2 - d₂ ^ 2) by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity)]
    rw [hq_diff]
    calc num * ((2 * Rₘ / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| / (q₁ * q₂))
        ≤ (2 * Rₘ) * ((2 * Rₘ / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| / ((2 * Rₘ) * (2 * Rₘ))) := by
          gcongr
      _ = (1 / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| := by field_simp [hRₘ.ne', hσₓ.ne']
  calc |competitionPotential sₘ Rₘ σᵣ σₓ s₁ s₁' d₁ - competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₂|
      ≤ |competitionPotential sₘ Rₘ σᵣ σₓ s₁ s₁' d₁ -
          competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₁' d₁| +
        |competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₁' d₁ -
          competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₁| +
        |competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₁ -
          competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₂| := by
        have h12 := abs_sub_le
          (competitionPotential sₘ Rₘ σᵣ σₓ s₁ s₁' d₁)
          (competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₁' d₁)
          (competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₂)
        have h23 := abs_sub_le
          (competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₁' d₁)
          (competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₁)
          (competitionPotential sₘ Rₘ σᵣ σₓ s₂ s₂' d₂)
        linarith
    _ ≤ (1 / (2 * sMinN * σᵣ)) * |s₁ - s₂| +
          ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * |s₁' - s₂'| +
          (1 / σₓ ^ 2) * |d₁ ^ 2 - d₂ ^ 2| := by linarith

/-- Quadratic spatial kernel `k^x(x₁, μ₁, μ₂)` (`schneider_article.tex`, Eq. (87),
lines 954–956 and 1626–1630, with the `+ 4 ‖x₁‖²` term required by expanding
`‖x₁' + x₂' - 2 x₁‖²`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def spatialQuadKernel (x₁ : EuclideanSpace ℝ (Fin 2))
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Real.sqrt (2 * ∫ x, ‖x‖ ^ 2 ∂μ₁ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₂ + 4 * ‖x₁‖ ^ 2 -
    4 * inner ℝ x₁ ((∫ x, x ∂μ₁) + ∫ x, x ∂μ₂))

lemma spatialQuadKernel_def (x₁ : EuclideanSpace ℝ (Fin 2))
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) :
    spatialQuadKernel x₁ μ₁ μ₂ =
      Real.sqrt (2 * ∫ x, ‖x‖ ^ 2 ∂μ₁ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₂ + 4 * ‖x₁‖ ^ 2 -
        4 * inner ℝ x₁ ((∫ x, x ∂μ₁) + ∫ x, x ∂μ₂)) :=
  rfl

/-- Pointwise quadratic identity
`‖x₁' + x₂' - 2 x₁‖² + ‖x₁' - x₂'‖² = 2 ‖x₁'‖² + 2 ‖x₂'‖² + 4 ‖x₁‖² - 4 ⟪x₁, x₁' + x₂'⟫`. -/
lemma norm_add_sub_two_sq_add_norm_sub_sq (x₁ x₁' x₂' : EuclideanSpace ℝ (Fin 2)) :
    ‖x₁' + x₂' - (2 : ℝ) • x₁‖ ^ 2 + ‖x₁' - x₂'‖ ^ 2 =
      2 * ‖x₁'‖ ^ 2 + 2 * ‖x₂'‖ ^ 2 + 4 * ‖x₁‖ ^ 2 - 4 * inner ℝ x₁ (x₁' + x₂') := by
  have h1 : ‖x₁' + x₂' - (2 : ℝ) • x₁‖ ^ 2 =
      ‖x₁' + x₂'‖ ^ 2 - 2 * inner ℝ (x₁' + x₂') ((2 : ℝ) • x₁) + ‖(2 : ℝ) • x₁‖ ^ 2 :=
    norm_sub_sq_real (x₁' + x₂') ((2 : ℝ) • x₁)
  have h2 : ‖x₁' + x₂'‖ ^ 2 + ‖x₁' - x₂'‖ ^ 2 = 2 * (‖x₁'‖ ^ 2 + ‖x₂'‖ ^ 2) := by
    linarith [norm_add_sq_real x₁' x₂', norm_sub_sq_real x₁' x₂']
  have h3 : inner ℝ (x₁' + x₂') ((2 : ℝ) • x₁) = 2 * inner ℝ x₁ (x₁' + x₂') := by
    rw [inner_smul_right, real_inner_comm]
  have h4 : ‖(2 : ℝ) • x₁‖ ^ 2 = 4 * ‖x₁‖ ^ 2 := by
    rw [norm_smul, Real.norm_ofNat]
    ring
  linarith

/-- Integrated spatial quadratic bound (`schneider_article.tex`, Appendix A.1, Eq. (87)):
for any coupling `πₓ` of probability measures `μ₁` and `μ₂` on `ℝ²` with finite second moments,
`∫ ‖x₁' + x₂' - 2 x₁‖² dπₓ ≤ k^x(x₁, μ₁, μ₂)²`. -/
theorem integral_norm_add_sub_two_sq_le
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₁]
    (hμ₁_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₁)
    (hμ₂_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₂)
    (hμ₁_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) μ₁)
    (hμ₂_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) μ₂)
    {πₓ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hπₓ : TauCeti.IsCoupling πₓ μ₁ μ₂)
    (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖p.1 + p.2 - (2 : ℝ) • x₁‖ ^ 2 ∂πₓ ≤ (spatialQuadKernel x₁ μ₁ μ₂) ^ 2 := by
  have hπₓ_prob : IsProbabilityMeasure πₓ := by
    refine ⟨?_⟩
    have := congrArg (fun m ↦ m univ) hπₓ.fst_eq
    simpa [Measure.fst_apply] using this
  have h1_sq : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1‖ ^ 2) πₓ := by
    rw [← hπₓ.fst_eq] at hμ₁_sq
    exact hμ₁_sq.comp_measurable measurable_fst
  have h2_sq : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.2‖ ^ 2) πₓ := by
    rw [← hπₓ.snd_eq] at hμ₂_sq
    exact hμ₂_sq.comp_measurable measurable_snd
  have h1_id : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1) πₓ := by
    rw [← hπₓ.fst_eq] at hμ₁_id
    exact hμ₁_id.comp_measurable measurable_fst
  have h2_id : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2) πₓ := by
    rw [← hπₓ.snd_eq] at hμ₂_id
    exact hμ₂_id.comp_measurable measurable_snd
  have h_inner : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      inner ℝ x₁ (p.1 + p.2)) πₓ :=
    ((innerSL ℝ x₁).integrable_comp (h1_id.add h2_id)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [innerSL_apply_apply])
  have h_rhs_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 + 4 * ‖x₁‖ ^ 2 - 4 * inner ℝ x₁ (p.1 + p.2)) πₓ :=
    (((h1_sq.const_mul 2).add (h2_sq.const_mul 2)).add (integrable_const _)).sub
      (h_inner.const_mul 4)
  have h_lhs_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 + p.2 - (2 : ℝ) • x₁‖ ^ 2) πₓ := by
    refine h_rhs_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hid := norm_add_sub_two_sq_add_norm_sub_sq x₁ p.1 p.2
    have hsq0 : 0 ≤ ‖p.1 - p.2‖ ^ 2 := sq_nonneg _
    linarith
  have h_le_rhs :
      ∫ p, ‖p.1 + p.2 - (2 : ℝ) • x₁‖ ^ 2 ∂πₓ ≤
        ∫ p, (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 + 4 * ‖x₁‖ ^ 2 - 4 * inner ℝ x₁ (p.1 + p.2)) ∂πₓ := by
    refine integral_mono h_lhs_int h_rhs_int fun p ↦ ?_
    have hid := norm_add_sub_two_sq_add_norm_sub_sq x₁ p.1 p.2
    have hsq0 : 0 ≤ ‖p.1 - p.2‖ ^ 2 := sq_nonneg _
    linarith
  have h_rhs_eval :
      ∫ p, (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 + 4 * ‖x₁‖ ^ 2 - 4 * inner ℝ x₁ (p.1 + p.2)) ∂πₓ =
        2 * ∫ x, ‖x‖ ^ 2 ∂μ₁ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₂ + 4 * ‖x₁‖ ^ 2 -
          4 * inner ℝ x₁ ((∫ x, x ∂μ₁) + ∫ x, x ∂μ₂) := by
    have h_f1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) πₓ :=
      (h1_sq.const_mul 2).add (h2_sq.const_mul 2)
    have h_f12 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 + 4 * ‖x₁‖ ^ 2) πₓ :=
      h_f1.add (integrable_const (4 * ‖x₁‖ ^ 2))
    have h_f3 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        4 * inner ℝ x₁ (p.1 + p.2)) πₓ :=
      h_inner.const_mul 4
    have h4_inner : ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        4 * inner ℝ x₁ (p.1 + p.2) ∂πₓ =
        4 * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          inner ℝ x₁ (p.1 + p.2) ∂πₓ := by
      simpa only [smul_eq_mul] using
        integral_smul (4 : ℝ) (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          inner ℝ x₁ (p.1 + p.2))
    rw [integral_sub h_f12 h_f3, integral_add h_f1 (integrable_const (4 * ‖x₁‖ ^ 2)),
      integral_add (h1_sq.const_mul 2) (h2_sq.const_mul 2),
      integral_const_mul, integral_const_mul, h4_inner, integral_const,
      probReal_univ, one_smul]
    have h1_eval : ∫ p, ‖p.1‖ ^ 2 ∂πₓ = ∫ x, ‖x‖ ^ 2 ∂μ₁ := by
      rw [← hπₓ.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
    have h2_eval : ∫ p, ‖p.2‖ ^ 2 ∂πₓ = ∫ x, ‖x‖ ^ 2 ∂μ₂ := by
      rw [← hπₓ.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
    have h_inner_eval : ∫ p, inner ℝ x₁ (p.1 + p.2) ∂πₓ =
        inner ℝ x₁ ((∫ x, x ∂μ₁) + ∫ x, x ∂μ₂) := by
      have hcomm : (∫ p, inner ℝ x₁ (p.1 + p.2) ∂πₓ) =
          ((innerSL ℝ x₁) (∫ p, (p.1 + p.2) ∂πₓ)) := by
        simpa [innerSL_apply_apply] using
          ((innerSL ℝ x₁).integral_comp_comm (h1_id.add h2_id))
      rw [hcomm, integral_add h1_id h2_id]
      have hid1 : ∫ p, p.1 ∂πₓ = ∫ x, x ∂μ₁ := by
        rw [← hπₓ.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
      have hid2 : ∫ p, p.2 ∂πₓ = ∫ x, x ∂μ₂ := by
        rw [← hπₓ.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
      rw [hid1, hid2, innerSL_apply_apply]
    rw [h1_eval, h2_eval, h_inner_eval]
  have h_nonneg : 0 ≤ 2 * ∫ x, ‖x‖ ^ 2 ∂μ₁ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₂ + 4 * ‖x₁‖ ^ 2 -
      4 * inner ℝ x₁ ((∫ x, x ∂μ₁) + ∫ x, x ∂μ₂) := by
    rw [← h_rhs_eval]
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans h_le_rhs
  dsimp [spatialQuadKernel]
  rw [Real.sq_sqrt h_nonneg, ← h_rhs_eval]
  exact h_le_rhs

end

end Papers.arxiv_2207_01748
