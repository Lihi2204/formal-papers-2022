module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.UniformBoundedness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Local Lipschitz Continuity of the Value Function

Section 5 value function $V(t, x) = \inf (\mathrm{P}_{t,x})$ for the calculus-of-variations
Bolza problem ($b \equiv \mathrm{id}$) and its local Lipschitz continuity on
$[t_0, T) \times \mathbb{R}^n$ in P. Bettiol and C. Mariconda, *Uniform boundedness for the
optimal controls of a discontinuous, non--convex Bolza problem* (`arXiv:2201.06158v1`), plus
a joint two-dimensional quadratic Bolza verification under standard Lean axioms.

## Main declarations

* `valueFunction`: value function $V(t, x) = \inf (\mathrm{P}_{t,x})$ ($b \equiv \mathrm{id}$).
* `valueFunction_lt_top_of_finite`, `coe_le_valueFunction`, `valueFunction_ne_bot`: finiteness
  and finite lower bound for $V(t, x)$ under standard Lean axioms.
* `locallyLipschitzOn_valueFunction`, `locallyLipschitzOn_valueFunction_literal`: local
  Lipschitz continuity of $(t, x) \mapsto (V(t, x)).\mathrm{toReal}$ on
  $[t_0, T) \times \mathbb{R}^n$ (via `coro_uniform_boundedness_case1`, using
  `OptimalControl.duBoisReymond_bolza_of_finite`).
* `intended_domain_dim2_quadratic_bolza_hypotheses`,
  `intended_domain_dim2_valueFunction_locallyLipschitz`: joint two-dimensional quadratic Bolza
  verification under standard Lean axioms and end-to-end instantiation.

## Source correspondence

* Section 5 (definition of the value function): `valueFunction`, `valueFunction_lt_top_of_finite`,
  `coe_le_valueFunction`, `valueFunction_ne_bot`.
* Section 5, Corollary 5.1: `locallyLipschitzOn_valueFunction`,
  `locallyLipschitzOn_valueFunction_literal`.

## Formalization notes

* Section 5, Corollary 5.1: `locallyLipschitzOn_valueFunction` and
  `locallyLipschitzOn_valueFunction_literal` restrict to $\mathcal{U} = \mathbb{R}^n$ (`univ`)
  and inherit the sharp lower-boundedness hypothesis on $g$ over $\mathcal{S}$ from Case (1) of
  Corollary 4.5 (Case (2) proper control cones $\mathcal{U} \subsetneq \mathbb{R}^n$ are
  refuted by `errata_coro51_case2_not_locally_lipschitz` in `ControlErrataWitnesses.lean`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section ValueFunctionDef

variable {n : ℕ}

/-- Value function $V(t, x) = \inf (\mathrm{P}_{t,x})$ of the calculus-of-variations Bolza
problem ($b \equiv \mathrm{id}$). -/
def valueFunction (t T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (U S : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  infBolza t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) U S g x

theorem valueFunction_def (t T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (U S : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    valueFunction t T Λ U S g x =
      infBolza t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) U S g x := by
  rfl

@[simp, grind =]
theorem valueFunction_apply (t T : ℝ)
    (Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (U S : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    valueFunction t T Λ U S g x =
      infBolza t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) U S g x := by
  rfl

end ValueFunctionDef

section ValueFunctionBounds

variable {n : ℕ}

private lemma erealSetIntegral_eq_coe_of_integrableOn {t₀ T t : ℝ} (ht₀t : t₀ ≤ t)
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    {y u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn (fun s ↦ (Λ s (y s) (u s)).toReal) (Icc t T) volume) :
    erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T =
      ((∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume : ℝ) : EReal) := by
  have hae : ∀ᵐ s ∂volume.restrict (Icc t T),
      Λ s (y s) (u s) = ((Λ s (y s) (u s)).toReal : EReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (EReal.coe_toReal (hfin s (Icc_subset_Icc_left ht₀t hs) (y s) (u s)).ne
      (hnb s (y s) (u s))).symm
  have hcongr : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T =
      erealSetIntegral (fun s ↦ ((Λ s (y s) (u s)).toReal : EReal)) t T := by
    simp only [erealSetIntegral_def]
    congr 2 <;>
      exact lintegral_congr_ae (hae.mono fun _ h ↦ by dsimp only; rw [h, EReal.toReal_coe])
  rw [hcongr, erealSetIntegral_coe_eq_integral hint]

private lemma integrableOn_real_cost_of_bound {a b : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    (hmeas : LebesgueBorelMeasurable Λ)
    {y u : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y (Icc a b))
    (hu_meas : AEMeasurable u (volume.restrict (Icc a b)))
    {M : ℝ} (hM : ∀ᵐ s ∂volume.restrict (Icc a b), |(Λ s (y s) (u s)).toReal| ≤ M) :
    IntegrableOn (fun s ↦ (Λ s (y s) (u s)).toReal) (Icc a b) volume := by
  refine (integrableOn_const (C := max 0 M) (hs := measure_Icc_lt_top.ne)).mono'
    (aeMeasurable_comp_pair hmeas hy_cont hu_meas).ereal_toReal.aestronglyMeasurable ?_
  filter_upwards [hM] with s hs
  rw [Real.norm_eq_abs]; exact hs.trans (le_max_right 0 M)

/-- Finiteness $V(t, x) < +\infty$ for $t \in [t_0, T)$ and $x \in \mathcal{S}$ when
$\Lambda$ is finite-valued and bounded on bounded sets, $\mathcal{S}$ is convex, and $g$ is
not identically $+\infty$ on $\mathcal{S}$. -/
theorem valueFunction_lt_top_of_finite {t₀ T t : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Ico t₀ T)
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y u : EuclideanSpace ℝ (Fin n)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS_conv : Convex ℝ S) (hg_bot : ∀ z, g z ≠ ⊥)
    (hz₀ : ∃ z₀ ∈ S, g z₀ < ⊤) (hx : x ∈ S) :
    valueFunction t T Λ univ S g x < ⊤ := by
  obtain ⟨z₀, hz₀S, hz₀_top⟩ := hz₀
  have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
  set v₀ : EuclideanSpace ℝ (Fin n) := (T - t)⁻¹ • (z₀ - x)
  let y₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + (s - t) • v₀
  let u₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ v₀
  have hseg : ∀ s ∈ Icc t T, ∃ lam ∈ Icc (0 : ℝ) 1, y₀ s = (1 - lam) • x + lam • z₀ := fun s hs ↦
    ⟨(s - t) / (T - t), ⟨div_nonneg (sub_nonneg.mpr hs.1) hTt_pos.le,
      (div_le_one hTt_pos).mpr (sub_le_sub_right hs.2 t)⟩, by
      dsimp only [y₀, v₀]; rw [smul_smul, div_eq_mul_inv, sub_smul, one_smul, smul_sub]; abel⟩
  have hy₀_mem : ∀ s ∈ Icc t T, y₀ s ∈ S := fun s hs ↦ by
    obtain ⟨lam, hlam, heq⟩ := hseg s hs
    exact heq ▸ hS_conv hx hz₀S (by linarith [hlam.2]) hlam.1 (by linarith)
  have hy₀_norm : ∀ s ∈ Icc t T, ‖y₀ s‖ ≤ max ‖x‖ ‖z₀‖ := fun s hs ↦ by
    obtain ⟨lam, hlam, heq⟩ := hseg s hs; rw [heq]
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hadd := (norm_add_le ((1 - lam) • x) (lam • z₀)).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hlam.1])
    nlinarith [h1, hlam.1, le_max_left ‖x‖ ‖z₀‖, le_max_right ‖x‖ ‖z₀‖]
  obtain ⟨M, _, hM_spec⟩ := hbnd (max ‖x‖ ‖z₀‖ + ‖v₀‖) (by positivity)
  have hy₀_deriv : ∀ s, HasDerivAt y₀ v₀ s := fun s ↦ by
    simpa [y₀, one_smul] using (((hasDerivAt_id s).sub_const t).smul_const v₀).const_add x
  have hy₀_w11 : MemW11 t T y₀ := (memW11_iff ..).mpr
    ⟨(TauCeti.absolutelyContinuousOnInterval_add_smul (x - t • v₀) v₀ t T).congr
      fun s _ ↦ by dsimp only [y₀]; rw [sub_smul]; abel, by
        rw [show deriv y₀ = fun _ ↦ v₀ from funext fun s ↦ (hy₀_deriv s).deriv]
        have : IsFiniteMeasure (volume.restrict (Icc t T)) := ⟨by simp⟩; exact memLp_const v₀⟩
  have hint_real : IntegrableOn (fun s ↦ (Λ s (y₀ s) (u₀ s)).toReal) (Icc t T) volume :=
    integrableOn_real_cost_of_bound hmeas hy₀_w11.continuousOn measurable_const.aemeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact hM_spec s (Icc_subset_Icc_left ht.1 hs) (y₀ s) (u₀ s)
            (add_le_add (hy₀_norm s hs) le_rfl))
  have hy₀_T : y₀ T = z₀ := by
    dsimp only [y₀, v₀]; rw [← mul_smul, mul_inv_cancel₀ hTt_pos.ne', one_smul]; abel
  have hcost_lt : bolzaCost t T Λ g y₀ u₀ < ⊤ := by
    rw [bolzaCost_def, erealSetIntegral_eq_coe_of_integrableOn ht.1 hnb hfin hint_real, hy₀_T,
      ← EReal.coe_toReal hz₀_top.ne (hg_bot z₀), ← EReal.coe_add]
    exact EReal.coe_lt_top _
  have hadm₀ : IsBolzaAdmissible t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y₀ u₀ :=
    (isBolzaAdmissible_iff ..).mpr ⟨hy₀_w11, measurable_const.aemeasurable,
      Eventually.of_forall fun s ↦ by simp [(hy₀_deriv s).deriv, u₀], by simp [y₀],
      Eventually.of_forall fun _ ↦ mem_univ _, hy₀_mem, hcost_lt⟩
  rw [valueFunction_apply, infBolza_apply]
  exact lt_of_le_of_lt (sInf_le ⟨y₀, u₀, hadm₀, rfl⟩) hcost_lt

/-- Explicit finite lower bound on $V(t, x)$ under `BasicAssumptions` when $g$ is bounded from
below on $\mathcal{S}$. -/
theorem coe_le_valueFunction {t₀ T t θ α d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {U S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} {m_g : ℝ}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) U S g θ α d)
    (ht : t ∈ Icc t₀ T) (hg_lb : ∀ z ∈ S, (m_g : EReal) ≤ g z) :
    ((min 0 (-d * (T - t₀)) + m_g : ℝ) : EReal) ≤ valueFunction t T Λ U S g x := by
  rcases (basicAssumptions_iff ..).mp hb with ⟨_, _, _, _, _, _, _, _, _, _, hlg, _⟩
  rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, _, hlg_ae0⟩
  rw [valueFunction_apply, infBolza_apply]
  refine le_sInf ?_; rintro J ⟨y, u, hadm, rfl⟩
  rcases (isBolzaAdmissible_iff ..).mp hadm with ⟨_, _, _, _, hu_U, hy_S, _⟩
  have hbd_ae : ∀ᵐ s ∂volume.restrict (Icc t T), ((-d : ℝ) : EReal) ≤ Λ s (y s) (u s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) hlg_ae0,
      hu_U] with s hs hu
    exact (EReal.coe_le_coe_iff.mpr
      (by linarith [mul_nonneg hα.le (norm_nonneg (u s))])).trans (hs (y s) (u s) hu)
  have hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_ae (hbd_ae.mono fun _ hs ↦ by
      simpa [EReal.real_coe_toENNReal] using
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hs)))
      (by rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hint_le :
      ((-d * (T - t) : ℝ) : EReal) ≤ erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T := by
    have h1 := erealSetIntegral_mono_ae hbd_ae (by
      simp only [← EReal.coe_neg, EReal.real_coe_toENNReal, setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hneg_lt
    rw [erealSetIntegral_coe_eq_integral (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      setIntegral_const, Real.volume_real_Icc_of_le ht.2, smul_eq_mul] at h1
    simpa [mul_comm (T - t) (-d)] using h1
  rw [bolzaCost_def, EReal.coe_add]
  exact add_le_add ((EReal.coe_le_coe_iff.mpr ((min_le_right 0 _).trans
    (by nlinarith [ht.1]))).trans hint_le) (hg_lb (y T) (hy_S T ⟨ht.2, le_rfl⟩))

/-- Non-$-\infty$ property $V(t, x) \neq \bot$ under `BasicAssumptions` when $g$ is bounded from
below on $\mathcal{S}$. -/
theorem valueFunction_ne_bot {t₀ T t θ α d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {U S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) U S g θ α d)
    (ht : t ∈ Icc t₀ T) (hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z) :
    valueFunction t T Λ U S g x ≠ ⊥ := by
  obtain ⟨_, hm_g⟩ := hg_lb
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (coe_le_valueFunction hb ht hm_g))

end ValueFunctionBounds

section ValueFunctionLipschitz

variable {n : ℕ}

private lemma memW11_glued_affine_tail {t₁ t₂ c T : ℝ}
    (ht₁c : t₁ ≤ c) (hcT : c ≤ T) (ht₂c : t₂ ≤ c)
    {x₁ v : EuclideanSpace ℝ (Fin n)} {y₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₂_w11 : MemW11 t₂ T y₂) (hglue : y₂ c = x₁ + (c - t₁) • v) :
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s ≤ c then x₁ + (s - t₁) • v else y₂ s
    MemW11 t₁ T z := by
  intro z; rw [memW11_iff]
  have hz_left : AbsolutelyContinuousOnInterval z t₁ c := by
    refine (TauCeti.absolutelyContinuousOnInterval_add_smul (x₁ - t₁ • v) v t₁ c).congr
      fun s hs ↦ ?_
    rw [uIcc_of_le ht₁c] at hs; dsimp only [z]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, sub_smul]; abel
  have hz_right : AbsolutelyContinuousOnInterval z c T := by
    have hsub : uIcc c T ⊆ uIcc t₂ T := by
      rw [uIcc_of_le hcT, uIcc_of_le (ht₂c.trans hcT)]; exact Icc_subset_Icc_left ht₂c
    refine (((memW11_iff ..).mp hy₂_w11).1.mono hsub).congr fun s hs ↦ ?_
    rw [uIcc_of_le hcT] at hs; dsimp only [z]
    split_ifs with hsc
    · rw [le_antisymm hsc hs.1, hglue]
    · rfl
  have hz_ac := hz_left.trans hz_right
  exact ⟨hz_ac, memLp_one_iff_integrable.mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (ht₁c.trans hcT)).mp
      hz_ac.intervalIntegrable_deriv_of_finiteDimensional)⟩

private lemma aemeasurable_glued_tail {t₁ t₂ c T : ℝ} (ht₂c : t₂ ≤ c)
    {v : EuclideanSpace ℝ (Fin n)} {u₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu₂_meas : AEMeasurable u₂ (volume.restrict (Icc t₂ T))) :
    AEMeasurable (fun s ↦ if s ≤ c then v else u₂ s) (volume.restrict (Icc t₁ T)) := by
  obtain ⟨g, hg_meas, hg_ae⟩ := hu₂_meas
  refine ⟨fun s ↦ if s ≤ c then v else g s,
    Measurable.ite measurableSet_Iic measurable_const hg_meas, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_ae] with s hs_eq hsI
  by_cases hsc : s ≤ c
  · simp [hsc]
  · simp only [hsc, ↓reduceIte]; exact hs_eq ⟨ht₂c.trans (lt_of_not_ge hsc).le, hsI.2⟩

private lemma ae_deriv_glued_affine_tail {t₁ t₂ c T : ℝ} (ht₂c : t₂ ≤ c)
    {x₁ v : EuclideanSpace ℝ (Fin n)} {y₂ u₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy₂_deriv : ∀ᵐ s ∂volume.restrict (Icc t₂ T), deriv y₂ s = u₂ s) :
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s ≤ c then x₁ + (s - t₁) • v else y₂ s
    let w : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s ≤ c then v else u₂ s
    ∀ᵐ s ∂volume.restrict (Icc t₁ T), deriv z s = w s := by
  intro z w
  have hnull_pts : ∀ᵐ s ∂volume, s ∉ ({t₁, c, T} : Set ℝ) := by
    rw [ae_iff]; simp only [not_not]
    exact (Set.toFinite ({t₁, c, T} : Set ℝ)).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hnull_pts, (ae_restrict_iff' measurableSet_Icc).mp hy₂_deriv]
    with s hs_pts hy₂_s hsI
  have hne1 : s ≠ t₁ := fun h ↦ hs_pts (by simp [h])
  have hne3 : s ≠ T := fun h ↦ hs_pts (by simp [h])
  rcases lt_or_gt_of_ne (fun h ↦ hs_pts (by simp [h]) : s ≠ c) with hsc | hcs
  · have hev : z =ᶠ[𝓝 s] fun r ↦ x₁ + (r - t₁) • v := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hsI.1 hne1.symm, hsc⟩] with r hr
      exact ite_eq_left_iff.mpr fun h ↦ absurd hr.2.le h
    have hd : HasDerivAt (fun r ↦ x₁ + (r - t₁) • v) v s := by
      simpa [one_smul] using (((hasDerivAt_id s).sub_const t₁).smul_const v).const_add x₁
    rw [hev.deriv_eq, hd.deriv]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hsc.le h).symm
  · have hev : z =ᶠ[𝓝 s] y₂ := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hcs, lt_of_le_of_ne hsI.2 hne3⟩] with r hr
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hr.1)
    rw [hev.deriv_eq, hy₂_s ⟨ht₂c.trans hcs.le, hsI.2⟩]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hcs)).symm

private lemma one_sided_valueFunction_diff_le {t₀ T θ α d m_g K ε M_Λ : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {t_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hm_g : ∀ z ∈ S, (m_g : EReal) ≤ g z) (hS_univ : S = univ)
    (hsol : ∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ y_star u_star,
        IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star)
    (hK_pos : 0 < K) (hM_nn : 0 ≤ M_Λ)
    (hbound_K : ∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin n),
      |t - t_star| < ε / 5 → ‖x - x_star‖ < ε / 5 → ∀ y_star u_star,
        IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star →
        (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ K) ∧ (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K) ∧
          ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ‖y_star s₂ - y_star s₁‖ ≤ K * |s₂ - s₁|)
    (hM_spec : ∀ s ∈ Icc t₀ T, ∀ y u : EuclideanSpace ℝ (Fin n),
      ‖y‖ + ‖u‖ ≤ max (‖x_star‖ + ε / 5 + 4 * ε / 5 * (2 * K + 1) + (2 * K + 1)) (2 * K) →
      |(Λ s y u).toReal| ≤ M_Λ)
    {t₁ t₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (ht₁ : t₁ ∈ Ico t₀ T) (ht₂ : t₂ ∈ Ico t₀ T)
    (hΔ_le : |t₂ - t₁| + ‖x₂ - x₁‖ ≤ 4 * ε / 5) (ht₂_eps : |t₂ - t_star| < ε / 5)
    (hx₁_eps : ‖x₁ - x_star‖ < ε / 5) (hx₂_eps : ‖x₂ - x_star‖ < ε / 5)
    (ht_top : t₁ + (|t₂ - t₁| + ‖x₂ - x₁‖) < T) (hne : (t₁, x₁) ≠ (t₂, x₂)) :
    (valueFunction t₁ T Λ univ S g x₁).toReal -
        (valueFunction t₂ T Λ univ S g x₂).toReal ≤
      6 * M_Λ * dist (t₁, x₁) (t₂, x₂) := by
  rcases (basicAssumptions_iff ..).mp hb with ⟨_, hnb, hmeas, _, _, _, _, _, hg_bot, _, hlg, _⟩
  rcases (hasLinearGrowthBelow_iff t₀ T Λ univ α d).mp hlg with ⟨hα, _, hlg_ae0⟩
  set Δ : ℝ := |t₂ - t₁| + ‖x₂ - x₁‖
  have hΔ_pos : 0 < Δ := lt_of_le_of_ne (by positivity) fun h0 ↦ by
    dsimp only [Δ] at h0
    have ht0 : |t₂ - t₁| = 0 := by linarith [abs_nonneg (t₂ - t₁), norm_nonneg (x₂ - x₁)]
    have hx0 : ‖x₂ - x₁‖ = 0 := by linarith [abs_nonneg (t₂ - t₁), norm_nonneg (x₂ - x₁)]
    exact hne (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp ht0)).symm
      (sub_eq_zero.mp (norm_eq_zero.mp hx0)).symm)
  set c : ℝ := t₁ + Δ
  have ht₁c : t₁ < c := by dsimp only [c]; linarith
  have ht₂c : t₂ ≤ c := by
    dsimp only [c, Δ]; linarith [le_abs_self (t₂ - t₁), norm_nonneg (x₂ - x₁)]
  obtain ⟨y₂, u₂, hmin₂⟩ := hsol t₂ ⟨ht₂.1, ht₂.2.le⟩ x₂
  obtain ⟨hu₂_K, hy₂_K, hy₂_lip⟩ := hbound_K t₂ ⟨ht₂.1, ht₂.2.le⟩ x₂ ht₂_eps hx₂_eps y₂ u₂ hmin₂
  rcases (isBolzaAdmissible_iff ..).mp ((isBolzaMin_iff ..).mp hmin₂).1 with
    ⟨hy₂_w11, hu₂_meas, hy₂_deriv, hy₂_t₂, _, _, hcost₂_lt⟩
  set v : EuclideanSpace ℝ (Fin n) := Δ⁻¹ • (y₂ c - x₁)
  have hv_norm : ‖v‖ ≤ 2 * K + 1 := by
    have hct2 : |c - t₂| ≤ 2 * Δ := by
      have h1 : |t₁ - t₂| ≤ Δ := by
        dsimp only [Δ]; rw [abs_sub_comm]; linarith [norm_nonneg (x₂ - x₁)]
      rw [show c - t₂ = Δ + (t₁ - t₂) by dsimp only [c]; ring]
      exact (abs_add_le Δ (t₁ - t₂)).trans (by rw [abs_of_pos hΔ_pos]; linarith)
    have hnum : ‖y₂ c - x₁‖ ≤ (2 * K + 1) * Δ := by
      have h1 := (hy₂_lip t₂ ⟨le_rfl, ht₂.2.le⟩ c ⟨ht₂c, ht_top.le⟩).trans
        (mul_le_mul_of_nonneg_left hct2 hK_pos.le)
      have htri : ‖y₂ c - x₁‖ ≤ ‖y₂ c - y₂ t₂‖ + ‖x₂ - x₁‖ := by
        rw [hy₂_t₂]; exact norm_sub_le_norm_sub_add_norm_sub (y₂ c) x₂ x₁
      have h2 : ‖x₂ - x₁‖ ≤ Δ := by dsimp only [Δ]; linarith [abs_nonneg (t₂ - t₁)]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le)]
    exact (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hΔ_pos.le)).trans_eq
      (by rw [← mul_assoc, mul_comm Δ⁻¹ _, mul_assoc, inv_mul_cancel₀ hΔ_pos.ne', mul_one])
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s ≤ c then x₁ + (s - t₁) • v else y₂ s
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s ≤ c then v else u₂ s
  have hglue : y₂ c = x₁ + (c - t₁) • v := by
    dsimp only [v]
    rw [show c - t₁ = Δ by dsimp only [c]; ring, ← mul_smul, mul_inv_cancel₀ hΔ_pos.ne', one_smul]
    abel
  have hz_w11 : MemW11 t₁ T z := memW11_glued_affine_tail ht₁c.le ht_top.le ht₂c hy₂_w11 hglue
  have hw_meas : AEMeasurable w (volume.restrict (Icc t₁ T)) :=
    aemeasurable_glued_tail ht₂c hu₂_meas
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc t₁ T),
      deriv z s = (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (z s) (w s) :=
    (ae_deriv_glued_affine_tail ht₂c (hy₂_deriv.mono fun s hs ↦ by simpa using hs)).mono
      fun s hs ↦ by simpa using hs
  have hz_left_bd : ∀ s ∈ Icc t₁ c, |(Λ s (z s) (w s)).toReal| ≤ M_Λ := fun s hs ↦ by
    have hx₁_norm : ‖x₁‖ < ‖x_star‖ + ε / 5 := by
      have h1 := norm_add_le (x₁ - x_star) x_star; rw [sub_add_cancel] at h1; linarith
    have hs_abs : |s - t₁| ≤ Δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; dsimp only [c] at hs; linarith [hs.2]
    have hzs : ‖z s‖ ≤ ‖x_star‖ + ε / 5 + 4 * ε / 5 * (2 * K + 1) := by
      dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      have h1 := (norm_add_le x₁ ((s - t₁) • v)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      nlinarith [hv_norm, hΔ_le, abs_nonneg (s - t₁)]
    have hws : ‖w s‖ ≤ 2 * K + 1 := by
      dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]; exact hv_norm
    exact hM_spec s (Icc_subset_Icc ht₁.1 ht_top.le hs) (z s) (w s)
      ((add_le_add hzs hws).trans (le_max_left _ _))
  have hy₂_neg_lt : ∫⁻ s in Icc t₂ T, (-Λ s (y₂ s) (u₂ s)).toENNReal ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_left ht₂.1) hlg_ae0).mono fun s hs ↦ by
        have hbd : ((-d : ℝ) : EReal) ≤ Λ s (y₂ s) (u₂ s) :=
          (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonneg hα.le (norm_nonneg (u₂ s))])).trans
            (hs (y₂ s) (u₂ s) (mem_univ _))
        simpa [EReal.real_coe_toENNReal] using
          EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hbd)))
      (by rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hy₂_hint_lt : erealSetIntegral (fun s ↦ Λ s (y₂ s) (u₂ s)) t₂ T < ⊤ := by
    rw [bolzaCost_def] at hcost₂_lt; by_contra! htop
    rw [top_le_iff.mp htop, EReal.top_add_of_ne_bot (hg_bot (y₂ T))] at hcost₂_lt
    exact lt_irrefl ⊤ hcost₂_lt
  obtain ⟨_, hy₂_int_real, hy₂_int_eq⟩ := erealSetIntegral_lt_top_implies_integrableOn
    (aeMeasurable_comp_pair hmeas hy₂_w11.continuousOn hu₂_meas)
    (Filter.Eventually.of_forall fun s ↦ hnb s (y₂ s) (u₂ s)) hy₂_neg_lt hy₂_hint_lt
  have hzw_tail : ∀ s ∈ Ioc c T, (Λ s (z s) (w s)).toReal = (Λ s (y₂ s) (u₂ s)).toReal :=
      fun s hs ↦ by
    have hnot : ¬ s ≤ c := not_le_of_gt hs.1; dsimp only [z, w]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hz_int_left : IntegrableOn (fun s ↦ (Λ s (z s) (w s)).toReal) (Icc t₁ c) volume :=
    integrableOn_real_cost_of_bound hmeas
      (hz_w11.continuousOn.mono (Icc_subset_Icc_right ht_top.le))
      (hw_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht_top.le) le_rfl))
      (M := M_Λ) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hz_left_bd s hs)
  have hz_int_right : IntegrableOn (fun s ↦ (Λ s (z s) (w s)).toReal) (Ioc c T) volume :=
    (hy₂_int_real.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₂c))).congr_fun
      (fun s hs ↦ (hzw_tail s hs).symm) measurableSet_Ioc
  have hz_int_full : IntegrableOn (fun s ↦ (Λ s (z s) (w s)).toReal) (Icc t₁ T) volume := by
    rw [← Icc_union_Ioc_eq_Icc ht₁c.le ht_top.le]; exact hz_int_left.union hz_int_right
  have hg_y2_lt_top : g (y₂ T) < ⊤ := by
    have hne_bot := erealSetIntegral_ne_bot hy₂_neg_lt; by_contra! htop
    rw [bolzaCost_def, top_le_iff.mp htop, EReal.add_top_of_ne_bot hne_bot] at hcost₂_lt
    exact lt_irrefl ⊤ hcost₂_lt
  have hz_cost_eq : bolzaCost t₁ T Λ g z w =
      ((∫ s in Icc t₁ T, (Λ s (z s) (w s)).toReal ∂volume + (g (y₂ T)).toReal : ℝ) : EReal) := by
    have hzT : z T = y₂ T := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht_top)
    rw [bolzaCost_def, erealSetIntegral_eq_coe_of_integrableOn ht₁.1 hnb hfin hz_int_full, hzT,
      EReal.coe_add, EReal.coe_toReal hg_y2_lt_top.ne (hg_bot (y₂ T))]
  have hadm_z : IsBolzaAdmissible t₁ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x₁ z w :=
    (isBolzaAdmissible_iff ..).mpr ⟨hz_w11, hw_meas, hz_deriv,
      by dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht₁c.le h]; simp,
      Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ hS_univ ▸ mem_univ _,
      by rw [hz_cost_eq]; exact EReal.coe_lt_top _⟩
  have hV1_real_le : (valueFunction t₁ T Λ univ S g x₁).toReal ≤
      ∫ s in Icc t₁ T, (Λ s (z s) (w s)).toReal ∂volume + (g (y₂ T)).toReal := by
    have h1 := EReal.toReal_le_toReal
      (show valueFunction t₁ T Λ univ S g x₁ ≤ bolzaCost t₁ T Λ g z w by
        rw [valueFunction_apply, infBolza_apply]; exact sInf_le ⟨z, w, hadm_z, rfl⟩)
      (valueFunction_ne_bot hb ⟨ht₁.1, ht₁.2.le⟩ ⟨m_g, hm_g⟩)
      (by rw [hz_cost_eq]; exact EReal.coe_ne_top _)
    rwa [hz_cost_eq, EReal.toReal_coe] at h1
  have hV2_real_eq : (valueFunction t₂ T Λ univ S g x₂).toReal =
      ∫ s in Icc t₂ T, (Λ s (y₂ s) (u₂ s)).toReal ∂volume + (g (y₂ T)).toReal := by
    have hy₂_cost_eq : bolzaCost t₂ T Λ g y₂ u₂ = ((∫ s in Icc t₂ T,
        (Λ s (y₂ s) (u₂ s)).toReal ∂volume + (g (y₂ T)).toReal : ℝ) : EReal) := by
      symm; rw [EReal.coe_add, EReal.coe_toReal hg_y2_lt_top.ne (hg_bot (y₂ T)), bolzaCost_def,
        ← hy₂_int_eq, EReal.coe_toReal hy₂_hint_lt.ne (erealSetIntegral_ne_bot hy₂_neg_lt)]
    rw [valueFunction_apply, ← hmin₂.bolzaCost_eq_infBolza, hy₂_cost_eq, EReal.toReal_coe]
  have hz_split : ∫ s in Icc t₁ T, (Λ s (z s) (w s)).toReal ∂volume =
      (∫ s in Ioc t₁ c, (Λ s (z s) (w s)).toReal ∂volume) +
        ∫ s in Ioc c T, (Λ s (y₂ s) (u₂ s)).toReal ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc ht₁c.le ht_top.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hz_int_left.mono_set Ioc_subset_Icc_self) hz_int_right,
      setIntegral_congr_fun measurableSet_Ioc hzw_tail]
  have hy₂_split : ∫ s in Icc t₂ T, (Λ s (y₂ s) (u₂ s)).toReal ∂volume =
      (∫ s in Ioc t₂ c, (Λ s (y₂ s) (u₂ s)).toReal ∂volume) +
        ∫ s in Ioc c T, (Λ s (y₂ s) (u₂ s)).toReal ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc ht₂c ht_top.le]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hy₂_int_real.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_top.le)))
      (hy₂_int_real.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₂c)))
  have hleft_le : ∫ s in Ioc t₁ c, (Λ s (z s) (w s)).toReal ∂volume ≤ M_Λ * Δ := by
    have h1 := integral_mono_ae (hz_int_left.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (C := M_Λ) (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        (le_abs_self _).trans (hz_left_bd s (Ioc_subset_Icc_self hs)))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht₁c.le, smul_eq_mul,
      show c - t₁ = Δ by dsimp only [c]; ring, mul_comm] at h1; exact h1
  have hy₂_neg_le : -(∫ s in Ioc t₂ c, (Λ s (y₂ s) (u₂ s)).toReal ∂volume) ≤ 2 * M_Λ * Δ := by
    have hsub : Ioc t₂ c ⊆ Icc t₂ T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_top.le)
    have h1 := (integral_neg _).symm.le.trans (integral_mono_ae (hy₂_int_real.mono_set hsub).neg
      (integrableOn_const (C := M_Λ) (hs := measure_Ioc_lt_top.ne)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset hsub hu₂_K] with s hs hu
        exact (neg_le_abs _).trans (hM_spec s (Icc_subset_Icc_left ht₂.1 (hsub hs)) (y₂ s) (u₂ s)
          ((by linarith [hy₂_K s (hsub hs)] : ‖y₂ s‖ + ‖u₂ s‖ ≤ 2 * K).trans
            (le_max_right _ (2 * K))))))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht₂c, smul_eq_mul] at h1
    have hct2 : c - t₂ ≤ 2 * Δ := by
      dsimp only [c, Δ]
      linarith [le_abs_self (t₁ - t₂), abs_sub_comm t₁ t₂, norm_nonneg (x₂ - x₁)]
    exact h1.trans ((mul_le_mul_of_nonneg_right hct2 hM_nn).trans_eq (by ring))
  have hΔ_dist : Δ ≤ 2 * dist (t₁, x₁) (t₂, x₂) := by
    rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm t₁ t₂, dist_eq_norm, norm_sub_rev x₁ x₂]
    dsimp only [Δ]; linarith [le_max_left |t₂ - t₁| ‖x₂ - x₁‖, le_max_right |t₂ - t₁| ‖x₂ - x₁‖]
  have hMΔ : 3 * M_Λ * Δ ≤ 6 * M_Λ * dist (t₁, x₁) (t₂, x₂) := by nlinarith
  linarith

/-- **Local Lipschitz continuity of the value function**: under `BasicAssumptions` with
$b \equiv \mathrm{id}$, $\mathcal{U} = \mathbb{R}^n$, finite locally bounded $\Lambda$, $g$
bounded from below on $\mathcal{S}$, `ConditionH` for every $B \ge 0$ and $\delta \in [t_0, T)$,
and existence of a global minimizer for every $(t, x) \in [t_0, T] \times \mathbb{R}^n$,
the real-valued value function $(t, x) \mapsto (V(t, x)).\mathrm{toReal}$ is locally Lipschitz on
$[t_0, T) \times \mathbb{R}^n$. -/
theorem locallyLipschitzOn_valueFunction {t₀ T θ α d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y u : EuclideanSpace ℝ (Fin n)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z)
    (hH : ∀ (B δ : ℝ), 0 ≤ B → δ ∈ Ico t₀ T → ConditionH t₀ T Λ univ α d B δ χ)
    (hsol : ∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ y_star u_star,
        IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star) :
    LocallyLipschitzOn (Ico t₀ T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p ↦ (valueFunction p.1 T Λ univ S g p.2).toReal) := by
  have ht₀T : t₀ < T := ((basicAssumptions_iff ..).mp hb).1
  have hS_univ : S = univ := by
    ext x; refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨y_star, u_star, hmin⟩ := hsol t₀ ⟨le_rfl, ht₀T.le⟩ x
    rcases (isBolzaAdmissible_iff ..).mp ((isBolzaMin_iff ..).mp hmin).1 with
      ⟨_, _, _, hyt, _, hyS, _⟩
    exact hyt ▸ hyS t₀ ⟨le_rfl, ht₀T.le⟩
  obtain ⟨m_g, hm_g⟩ := hg_lb
  intro ⟨t_star, x_star⟩ hp_star
  have ht_star : t_star ∈ Ico t₀ T := (mem_prod.mp hp_star).1
  set δ : ℝ := (t_star + T) / 2
  have hδ : δ ∈ Ico t₀ T :=
    ⟨by dsimp only [δ]; linarith [ht_star.1, ht_star.2], by dsimp only [δ]; linarith [ht_star.2]⟩
  set ε : ℝ := (T - δ) / 2
  set r_nbhd : ℝ := min (ε / 5) ((δ - t_star) / 2)
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hδ.2]
  have hr_pos : 0 < r_nbhd := lt_min (by linarith) (by dsimp only [δ]; linarith [ht_star.2])
  obtain ⟨νbar, K_y, L_y, hν_pos, _, hLy_nn, hbound⟩ :=
    coro_uniform_boundedness_case1 (x_star := x_star) (δ_star := ε / 5) hb hfin hbnd
      (hS_univ ▸ convex_univ) ⟨m_g, hm_g⟩ hδ (by linarith) (fun B hB ↦ hH B δ hB hδ)
  set K : ℝ := max νbar (max K_y L_y)
  have hK_pos : 0 < K := lt_of_lt_of_le hν_pos (le_max_left _ _)
  have hbound_K : ∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin n),
      |t - t_star| < ε / 5 → ‖x - x_star‖ < ε / 5 → ∀ y_star u_star,
        IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star →
        (∀ᵐ s ∂volume.restrict (Icc t T), ‖u_star s‖ ≤ K) ∧ (∀ s ∈ Icc t T, ‖y_star s‖ ≤ K) ∧
          ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ‖y_star s₂ - y_star s₁‖ ≤ K * |s₂ - s₁| :=
      fun t ht x ht_eps hx_eps y_star u_star hmin ↦ by
    have htδ : t ∈ Icc t₀ δ := ⟨ht.1, by
      have := (abs_lt.mp ht_eps).2; dsimp only [δ, ε] at *; linarith [ht_star.2]⟩
    obtain ⟨hu_bd, hy_bd, hy_lip⟩ := hbound t htδ x
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx_eps.le) y_star u_star hmin
    refine ⟨hu_bd.mono fun s hs ↦ hs.trans (le_max_left _ _),
      fun s hs ↦ (hy_bd s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have h1 := ((lipschitzOnWith_iff_dist_le_mul.mp hy_lip) s₂ hs₂ s₁ hs₁).trans_eq
      (by rw [Real.coe_toNNReal _ hLy_nn])
    rw [dist_eq_norm, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (abs_nonneg _))
  set C_bound : ℝ := max (‖x_star‖ + ε / 5 + 4 * ε / 5 * (2 * K + 1) + (2 * K + 1)) (2 * K)
  obtain ⟨M_Λ, hM_nn, hM_spec⟩ := hbnd C_bound (le_trans (by positivity) (le_max_right _ _))
  set W : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (Ico t₀ T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) ∩ Metric.ball (t_star, x_star) r_nbhd
  refine ⟨Real.toNNReal (6 * M_Λ), W,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr_pos)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro ⟨t₁, x₁⟩ hp₁ ⟨t₂, x₂⟩ hp₂
  rw [Real.coe_toNNReal _ (by positivity)]
  by_cases heq : (t₁, x₁) = (t₂, x₂)
  · rw [heq, dist_self, dist_self, mul_zero]
  · have hball_eps : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
        p ∈ Metric.ball (t_star, x_star) r_nbhd →
        |p.1 - t_star| < ε / 5 ∧ ‖p.2 - x_star‖ < ε / 5 := fun p hp ↦ by
      have hb' : max (dist p.1 t_star) (dist p.2 x_star) < r_nbhd := by
        simpa [Prod.dist_eq] using Metric.mem_ball.mp hp
      exact ⟨Real.dist_eq p.1 t_star ▸
          ((le_max_left _ _).trans_lt hb').trans_le (min_le_left _ _),
        dist_eq_norm p.2 x_star ▸ ((le_max_right _ _).trans_lt hb').trans_le (min_le_left _ _)⟩
    obtain ⟨ht₁_eps, hx₁_eps⟩ := hball_eps (t₁, x₁) hp₁.2
    obtain ⟨ht₂_eps, hx₂_eps⟩ := hball_eps (t₂, x₂) hp₂.2
    have hΔ_lt : |t₂ - t₁| + ‖x₂ - x₁‖ < 4 * ε / 5 := by
      have ht12 := abs_sub_le t₂ t_star t₁; rw [abs_sub_comm t_star t₁] at ht12
      have hx12 := norm_sub_le_norm_sub_add_norm_sub x₂ x_star x₁
      rw [norm_sub_rev x_star x₁] at hx12; linarith
    have ht1_top : t₁ + (|t₂ - t₁| + ‖x₂ - x₁‖) < T := by
      have := (abs_lt.mp ht₁_eps).2; dsimp only [δ, ε] at *; linarith [ht_star.2]
    have ht2_top : t₂ + (|t₁ - t₂| + ‖x₁ - x₂‖) < T := by
      have := (abs_lt.mp ht₂_eps).2
      rw [abs_sub_comm t₁ t₂, norm_sub_rev x₁ x₂]; dsimp only [δ, ε] at *; linarith [ht_star.2]
    have h12 := one_sided_valueFunction_diff_le hb hfin hm_g hS_univ hsol hK_pos hM_nn hbound_K
      hM_spec hp₁.1.1 hp₂.1.1 hΔ_lt.le ht₂_eps hx₁_eps hx₂_eps ht1_top heq
    have h21 := one_sided_valueFunction_diff_le hb hfin hm_g hS_univ hsol hK_pos hM_nn hbound_K
      hM_spec hp₂.1.1 hp₁.1.1
      (by rw [abs_sub_comm t₁ t₂, norm_sub_rev x₁ x₂]; exact hΔ_lt.le)
      ht₁_eps hx₂_eps hx₁_eps ht2_top (Ne.symm heq)
    rw [dist_comm (t₂, x₂) (t₁, x₁)] at h21
    rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨h12, h21⟩

/-- Literal-`(S)` variant of `locallyLipschitzOn_valueFunction` under `ConditionHLiteral`
directly (without domain propagation in Condition `(S)`). -/
theorem locallyLipschitzOn_valueFunction_literal {t₀ T θ α d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {χ : DistKind}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y u : EuclideanSpace ℝ (Fin n)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z)
    (hH : ∀ (B δ : ℝ), 0 ≤ B → δ ∈ Ico t₀ T → ConditionHLiteral t₀ T Λ univ α d B δ χ)
    (hsol : ∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ y_star u_star,
        IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star) :
    LocallyLipschitzOn (Ico t₀ T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p ↦ (valueFunction p.1 T Λ univ S g p.2).toReal) :=
  locallyLipschitzOn_valueFunction hb hfin hbnd hg_lb
    (fun B δ hB hδ ↦ (conditionH_iff_literal_of_finite hfin univ α d B δ χ).mpr (hH B δ hB hδ))
    hsol

end ValueFunctionLipschitz

section Dim2QuadraticBolzaExample

private lemma quad_radial_mu_subdiff_eq {s : ℝ} (hs : 0 ≤ s)
    {y u : EuclideanSpace ℝ (Fin 2)} {p : ℝ}
    (hp : p ∈ radialMuSubdiff
      (fun t _ (v : EuclideanSpace ℝ (Fin 2)) ↦ (((1 + t) * ‖v‖ ^ 2 : ℝ) : EReal)) s y u) :
    p = -(1 + s) * ‖u‖ ^ 2 := by
  let Λ₀ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EReal :=
    fun t _ v ↦ (((1 + t) * ‖v‖ ^ 2 : ℝ) : EReal)
  set a : ℝ := (1 + s) * ‖u‖ ^ 2
  have ha_nn : 0 ≤ a := mul_nonneg (by linarith) (sq_nonneg _)
  set q : ℝ := a - p
  have hq := (mem_radialRSubdiff_iff ..).mp (by
    have h1 := (mem_radialMuSubdiff_iff_mem_radialRSubdiff (Λ := Λ₀)
      (fun _ ↦ EReal.coe_ne_bot _)).mp hp
    rwa [show (Λ₀ s y u).toReal = a from EReal.toReal_coe _] at h1)
  have hineq : ∀ r : ℝ, 0 < r → 0 ≤ (r - 1) ^ 2 * a + (r - 1) * (2 * a - q) := fun r hr ↦ by
    have hsub := hq.2.2 r hr; dsimp only [Λ₀] at hsub
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
      at hsub
    change a + (r - 1) * q ≤ (1 + s) * (r ^ 2 * ‖u‖ ^ 2) at hsub
    rw [show (1 + s) * (r ^ 2 * ‖u‖ ^ 2) = r ^ 2 * a by dsimp only [a]; ring] at hsub
    linarith [show r ^ 2 * a - a - (r - 1) * q = (r - 1) ^ 2 * a + (r - 1) * (2 * a - q) by ring]
  set d₀ : ℝ := 2 * a - q
  have hd₀_zero : d₀ = 0 := by
    rcases lt_trichotomy d₀ 0 with hneg | hzero | hpos
    · set t : ℝ := (-d₀) / (2 * (a + 1))
      have ht_pos : 0 < t := div_pos (neg_pos.mpr hneg) (by linarith)
      have hcontra := hineq (1 + t) (by linarith)
      have hta : t * a ≤ (-d₀) / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith : a ≤ a + 1) ht_pos.le).trans_eq
          (by dsimp only [t]; field_simp [show a + 1 ≠ 0 by linarith])
      have hmul := mul_le_mul_of_nonneg_left hta ht_pos.le
      rw [add_sub_cancel_left] at hcontra; nlinarith
    · exact hzero
    · set t : ℝ := min (1 / 2) (d₀ / (2 * (a + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos (by linarith))
      have hcontra := hineq (1 - t) (by linarith [min_le_left (1 / 2) (d₀ / (2 * (a + 1)))])
      have hta : t * a ≤ d₀ / 2 :=
        (mul_le_mul (min_le_right _ _) (by linarith : a ≤ a + 1) ha_nn (by positivity)).trans_eq
          (by field_simp [show a + 1 ≠ 0 by linarith])
      have hmul := mul_le_mul_of_nonneg_left hta ht_pos.le
      rw [show (1 - t) - 1 = -t by ring, neg_sq] at hcontra; nlinarith
  have hq_eq : q = 2 * a := by linarith
  dsimp only [q, a] at hq_eq; linarith

/-- Joint non-vacuity check in dimension $n = 2$ under standard Lean axioms only: the
non-autonomous quadratic Bolza problem $\Lambda(s, y, u) = (1 + s)\|u\|^2$,
$b \equiv \mathrm{id}$, $\mathcal{U} = \mathcal{S} = \mathbb{R}^2$, $g \equiv 0$ on $[0, 1]$
satisfies all standing, finiteness, boundedness, lower-bound, `ConditionH`, and
global-minimizer-existence hypotheses jointly. -/
theorem intended_domain_dim2_quadratic_bolza_hypotheses :
    (let Λ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EReal :=
      fun s _ u ↦ (((1 + s) * ‖u‖ ^ 2 : ℝ) : EReal)
    let b : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ (0 : EReal)
    BasicAssumptions 0 1 Λ b univ univ g 1 1 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y u, Λ s y u < ⊤) ∧
      (∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ (y u : EuclideanSpace ℝ (Fin 2)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M) ∧
      (∃ m_g : ℝ, ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), (m_g : EReal) ≤ g z) ∧
      (∀ (B δ : ℝ), 0 ≤ B → δ ∈ Ico (0 : ℝ) 1 → ConditionH 0 1 Λ univ 1 1 B δ .euclid) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
        IsBolzaMin t 1 Λ b univ univ g x (fun _ ↦ x) (fun _ ↦ 0))) := by
  intro Λ b g
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ EReal.coe_ne_bot _
  have hfin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y u, Λ s y u < ⊤ := fun _ _ _ _ ↦ EReal.coe_lt_top _
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (measurable_coe_real_ereal.comp
      ((continuous_const.add continuous_fst).mul
        ((continuous_norm.comp continuous_snd.snd).pow 2)).measurable)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 1 := (hasLinearGrowthBelow_iff ..).mpr
    ⟨zero_lt_one, zero_le_one, (ae_restrict_mem measurableSet_Icc).mono fun s hs y u _ ↦
      EReal.coe_le_coe_iff.mpr
        ((by nlinarith [sq_nonneg (‖u‖ - 1 / 2)] : 1 * ‖u‖ - 1 ≤ ‖u‖ ^ 2).trans
          (le_mul_of_one_le_left (sq_nonneg _) (by linarith [hs.1])))⟩
  have hcost0 : ∀ t (x : EuclideanSpace ℝ (Fin 2)),
      bolzaCost t 1 Λ g (fun _ ↦ x) (fun _ ↦ 0) = (0 : EReal) := fun t x ↦ by
    rw [bolzaCost_def, show (fun s : ℝ ↦ Λ s x (0 : EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ ((0 : ℝ) : EReal) from funext fun s ↦ by simp [Λ],
      erealSetIntegral_coe_eq_integral integrableOn_zero]; simp [g]
  have hadm_const : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
      IsBolzaAdmissible t 1 Λ b univ univ g x (fun _ ↦ x) (fun _ ↦ 0) := fun t _ x ↦ by
    have hw11 : MemW11 t 1 (fun _ : ℝ ↦ x) := (memW11_iff ..).mpr
      ⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval,
        by simp only [deriv_const']; exact MemLp.zero⟩
    exact (isBolzaAdmissible_iff ..).mpr ⟨hw11, measurable_const.aemeasurable,
      Eventually.of_forall fun _ ↦ by simp [b], rfl, Eventually.of_forall fun _ ↦ mem_univ _,
      fun _ _ ↦ mem_univ _, by rw [hcost0 t x]; exact EReal.coe_lt_top _⟩
  have hb : BasicAssumptions 0 1 Λ b univ univ g 1 1 1 := (basicAssumptions_iff ..).mpr
    ⟨zero_lt_one, hnb, hmeas, measurable_const, zero_le_one,
      fun y ↦ ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg y]),
      univ_nonempty, (isControlCone_iff _).mpr fun _ _ _ _ ↦ mem_univ _,
      fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩, hlg,
      fun t ht x _ ↦ ⟨_, _, hadm_const t ht x⟩⟩
  have hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (y u : EuclideanSpace ℝ (Fin 2)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M := fun C _ ↦
    ⟨2 * C ^ 2, by positivity, fun s hs y u hyu ↦ by
      rw [EReal.toReal_coe, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg u])
          (by linarith [norm_nonneg y])) (by norm_num))⟩
  have hS_wit : ConditionSWitness 0 1 Λ 1 0 (fun _ ↦ 0) 1 := (conditionSWitness_iff ..).mpr
    ⟨zero_le_one, le_rfl, zero_lt_one, integrableOn_zero,
      (ae_restrict_mem measurableSet_Icc).mono fun s hs s₁ _ s₂ _ y u _ ↦
        ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, by
          dsimp only [Λ]; rw [EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
            show (1 + s₂) * ‖u‖ ^ 2 - (1 + s₁) * ‖u‖ ^ 2 = (s₂ - s₁) * ‖u‖ ^ 2 by ring,
            abs_mul, abs_of_nonneg (sq_nonneg ‖u‖), mul_comm |s₂ - s₁|]
          exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1, sq_nonneg ‖u‖]) (abs_nonneg _)⟩⟩
  have hG : ConditionG 0 1 Λ univ := (conditionG_iff ..).mpr fun K _ M ↦
    ⟨Real.sqrt (max (-M) 0) + 1, by positivity, fun s hs y _ u _ huR _ p hp ↦ by
      have hp_eq := quad_radial_mu_subdiff_eq hs.1 hp
      have hM_le_sq : -M ≤ ‖u‖ ^ 2 := (le_max_left (-M) 0).trans
        ((Real.sq_sqrt (le_max_right _ _)).symm.le.trans (sq_le_sq'
          (by linarith [Real.sqrt_nonneg (max (-M) 0)]) (by linarith [huR])))
      nlinarith [hs.1, sq_nonneg ‖u‖]⟩
  refine ⟨hb, hfin, hbnd, ⟨0, fun _ _ ↦ le_rfl⟩, fun B δ _ _ ↦ ?_, fun t ht x ↦ ?_⟩
  · exact (conditionH_iff ..).mpr ⟨1, 0, fun _ ↦ 0, 1,
      conditionH_of_conditionG_of_finite (Or.inl rfl) hnb hfin hbnd hS_wit hG⟩
  · refine (isBolzaMin_iff ..).mpr ⟨hadm_const t ht x, fun y u _ ↦ ?_⟩
    rw [hcost0 t x, bolzaCost_def]
    have h0_le_ae : ∀ᵐ s ∂volume.restrict (Icc t 1), (0 : EReal) ≤ Λ s (y s) (u s) :=
      (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ EReal.coe_le_coe_iff.mpr
        (mul_nonneg (by linarith [ht.1, hs.1]) (sq_nonneg _))
    have hneg_lt : ∫⁻ s in Icc t 1, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_ae (h0_le_ae.mono fun _ hs ↦
        (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hs)).trans_eq
          (by simp : (-(0 : EReal)).toENNReal = 0))) (by simp)
    simpa [g, erealSetIntegral_coe_eq_integral integrableOn_zero] using
      add_le_add (erealSetIntegral_mono_ae h0_le_ae (by simp) hneg_lt)
        (le_rfl : (0 : EReal) ≤ (0 : EReal))

/-- Instantiation of `locallyLipschitzOn_valueFunction` on the non-autonomous two-dimensional
quadratic Bolza problem on $[0, 1] \times \mathbb{R}^2$. -/
theorem intended_domain_dim2_valueFunction_locallyLipschitz :
    (let Λ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EReal :=
      fun s _ u ↦ (((1 + s) * ‖u‖ ^ 2 : ℝ) : EReal)
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ (0 : EReal)
    LocallyLipschitzOn (Ico (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))))
      (fun p ↦ (valueFunction p.1 1 Λ univ univ g p.2).toReal)) := by
  intro Λ g
  rcases intended_domain_dim2_quadratic_bolza_hypotheses with ⟨hb, hfin, hbnd, hg_lb, hH, hmin⟩
  exact locallyLipschitzOn_valueFunction hb hfin hbnd hg_lb hH fun t ht x ↦ ⟨_, _, hmin t ht x⟩

end Dim2QuadraticBolzaExample

end Papers.arxiv_2201_06158

end
