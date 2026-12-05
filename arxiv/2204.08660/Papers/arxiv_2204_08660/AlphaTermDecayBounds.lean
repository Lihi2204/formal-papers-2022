module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08660.FiniteVolumeDerivativeLift

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Per-Tuple Exponential Decay Bound for Difference Integrals

Per-index-tuple exponential `L`-decay estimate `norm_diff_alpha_integral_le` comparing the
`(L + 1)`-level and lifted `L`-level resolvent integrals weighted by site derivatives of `g`, via
measure replacement and Proposition 2.4 (`norm_integral_finiteGreen_diff_mul_le`), for
`arXiv:2204.08660` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08660.norm_diff_alpha_integral_le`: exponential decay bound in `L` for a
  single derivative index tuple `α : Fin ℓ → ballVertices G origin (L + 1)`.

## Source correspondence

* Section 2 of `main.tex` (Proposition 2.6 ,
  single-term fractional-moment estimate ).

## Formalization Notes

* Proposition 2.6 requires $L \ge 1$ and, for $\ell = m$, additional
  regularity beyond $g \in C^m_c(\mathbb{R})$ at the origin site $0$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

section AlphaTermDecay

/-- Exponential `L`-decay of the `(L + 1)` vs lifted-`L` difference integral for a fixed index
tuple `α : Fin ℓ → ballVertices G origin (L + 1)`, assuming the rank-one comparison bound at
`origin` for multiplicity `siteDerivCount α origin`. -/
theorem norm_diff_alpha_integral_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) {lam : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    {R₀ : ℝ} (hR1 : 1 ≤ R₀) (hsupp_g : tsupport g ⊆ Set.Icc (-R₀) R₀)
    {Ξ_max C_norm : ℝ} (hΞ_pos : 0 ≤ Ξ_max) (hC_norm_ge_one : 1 ≤ C_norm)
    (hC_norm_bump : (∫ t : ℝ, smoothBump R₀ t) ≤ C_norm)
    (hC_norm_abs : ∀ k ≤ m, ∫ t : ℝ, |iteratedDeriv k g t| ≤ C_norm)
    (hg_int_eq_one : ∫ t : ℝ, g t = 1)
    (hg_absv_int : ∀ k ≤ m, Integrable (fun t : ℝ ↦ |iteratedDeriv k g t|) volume)
    (hI_bump_int : Integrable (smoothBump R₀) volume)
    (hρ_bump_prob : IsProbabilityMeasure (densityMeasure (normalizedDensity (smoothBump R₀))))
    {L ℓ : ℕ} (hL : 0 < L) (hℓ_le : ℓ ≤ m) {z : ℂ} (hzJ : z.re ∈ Set.Icc a b) (hzim : 0 < z.im)
    (α : Fin ℓ → ↥(ballVertices G origin (L + 1)))
    (hΞ_alpha : ∀ ω : B → ℝ,
      ‖∫ t : ℝ,
          (finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z origin origin -
            finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin) *
            ((iteratedDeriv (siteDerivCount α ⟨origin, self_mem_ballVertices G origin (L + 1)⟩)
              g t : ℝ) : ℂ)‖ ≤
        Ξ_max * ∫ t : ℝ,
          ‖finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z origin origin -
            finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin‖ ^ (s / 2) *
            smoothBump R₀ t) :
    ‖∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
        (⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
              (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ -
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L
              (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ) *
          ∏ v : ↥(ballVertices G origin (L + 1)),
            ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)‖ ≤
      Ξ_max * C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
        (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1))))) := by
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  let G_L : (ιL → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  let G_L1 : (ιL1 → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
        (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ
  have hg_smooth := hHyp.contDiff_density
  have hg_supp := hHyp.compactSupport_density
  have hg_nn := hHyp.nonneg_density
  have hμ := hHyp.mu_eq
  have hR0 : 0 < R₀ := by linarith
  have hI_bump_pos : 0 < ∫ t : ℝ, smoothBump R₀ t := integral_smoothBump_pos hR0.le
  let ρ_bump : ℝ → ℝ := normalizedDensity (smoothBump R₀)
  let v₀ : ιL1 := ⟨origin, self_mem_ballVertices G origin (L + 1)⟩
  let ι' := {v : ιL1 // v ≠ v₀}
  let e_homeo := Homeomorph.piSplitAt (ι := ιL1) v₀ (fun _ : ιL1 ↦ ℝ)
  let e_eqv := Equiv.piSplitAt v₀ (fun _ : ιL1 ↦ ℝ)
  let e : (ιL1 → ℝ) ≃ᵐ ℝ × (ι' → ℝ) :=
    { toEquiv := e_eqv
      measurable_toFun := e_homeo.continuous.measurable
      measurable_invFun := e_homeo.symm.continuous.measurable }
  have he_symm_v₀ : ∀ q : ℝ × (ι' → ℝ), e.symm q v₀ = q.1 := fun q ↦ by
    change e_eqv.symm q v₀ = q.1; simp [e_eqv]
  have he_symm_ne : ∀ (q : ℝ × (ι' → ℝ)) (v : ιL1) (hv : v ≠ v₀),
      e.symm q v = q.2 ⟨v, hv⟩ := fun q v hv ↦ by
    change e_eqv.symm q v = q.2 ⟨v, hv⟩; simp [e_eqv, hv]
  have hmp : MeasurePreserving e (Measure.pi fun _ : ιL1 ↦ (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ (volume : Measure ℝ))) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ιL1 ↦ (volume : Measure ℝ)) v₀
  let k₀ : ℕ := siteDerivCount α v₀
  let h₀ : ℝ → ℝ := iteratedDeriv k₀ g
  let w_prod : (ι' → ℝ) → ℝ := fun y ↦ ∏ v : ι', |iteratedDeriv (siteDerivCount α v.1) g (y v)|
  let g_abs : ι' → ℝ → ℝ := fun v t ↦ |iteratedDeriv (siteDerivCount α v.1) g t|
  let norm_fac : ι' → ℝ := fun v ↦ ∫ t : ℝ, g_abs v t
  have hfac_abs_int : ∀ v : ι', Integrable (g_abs v) volume := fun v ↦
    hg_absv_int _ ((siteDerivCount_le α v.1).trans hℓ_le)
  let w₀ : (ιL1 → ℝ) → ℂ := fun x ↦
    (G_L1 x - G_L (fun v ↦ x (incl v))) *
      ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
  have hw₀_int : Integrable w₀ (Measure.pi fun _ : ιL1 ↦ volume) := by
    refine integrable_expected_diff_factor G hd origin lam L hzim _ fun v ↦ ?_
    exact (hg_smooth.continuous_iteratedDeriv _ (by
      exact_mod_cast (siteDerivCount_le α v).trans hℓ_le)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hg_supp _)
  have he_int : Integrable (fun q : ℝ × (ι' → ℝ) ↦ w₀ (e.symm q))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) :=
    hmp.symm.integrable_comp_of_integrable hw₀_int
  have hsplit_prod : ∀ q : ℝ × (ι' → ℝ),
      ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (e.symm q v) : ℝ) : ℂ) =
        (h₀ q.1 : ℂ) * ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (q.2 v) : ℝ) : ℂ) :=
    fun q ↦ by
      have heq_sub : ∏ v ∈ Finset.univ.erase v₀,
          ((iteratedDeriv (siteDerivCount α v) g (e.symm q v) : ℝ) : ℂ) =
          ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (q.2 v) : ℝ) : ℂ) := by
        rw [← Finset.prod_coe_sort (Finset.univ.erase v₀)]
        refine Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun v ↦
            Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
          _ _ fun v ↦ ?_
        rw [he_symm_ne q v.1 (Finset.mem_erase.mp v.2).1]
        rfl
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), he_symm_v₀ q, heq_sub]
  have hsplit_eq : ∫ x : ιL1 → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume) =
      ∫ y : ι' → ℝ, (∫ t : ℝ, (G_L1 (e.symm (t, y)) -
        G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)) *
        ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ : ι' ↦ volume) := by
    have hcomp := (hmp.symm.integral_comp' (g := w₀)).symm
    rw [hcomp, integral_prod_symm _ he_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let c : ℂ := ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ)
    have hfn : (fun t : ℝ ↦ w₀ (e.symm (t, y))) =
        fun t ↦ ((G_L1 (e.symm (t, y)) -
          G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)) * c := by
      ext t
      dsimp only [w₀, c]
      rw [hsplit_prod (t, y)]
      ring
    change (∫ t : ℝ, w₀ (e.symm (t, y))) = _
    rw [hfn, integral_mul_const]
  have houter_int : Integrable (fun y : ι' → ℝ ↦
      (∫ t : ℝ, (G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)) *
        ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ))
      (Measure.pi fun _ : ι' ↦ volume) := by
    refine he_int.integral_prod_right.congr (ae_of_all _ fun y ↦ ?_)
    let c : ℂ := ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ)
    have hfn : (fun t : ℝ ↦ w₀ (e.symm (t, y))) =
        fun t ↦ ((G_L1 (e.symm (t, y)) -
          G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)) * c := by
      ext t
      dsimp only [w₀, c]
      rw [hsplit_prod (t, y)]
      ring
    change (∫ t : ℝ, w₀ (e.symm (t, y))) = _
    rw [hfn, integral_mul_const]
  have hy_inner : ∀ y : ι' → ℝ,
      ‖∫ t : ℝ, (G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)‖ ≤
        Ξ_max * ∫ t : ℝ,
          ‖G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))‖ ^ (s / 2) *
            smoothBump R₀ t := fun y ↦ by
    let ω_y : B → ℝ := fun b ↦
      if hb : b ∈ ballVertices G origin (L + 1) then e.symm (0, y) ⟨b, hb⟩ else 0
    have hfg_eq : ∀ t : ℝ,
        G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v)) =
          finiteGreen G hd origin lam (L + 1) (Function.update ω_y origin t) z origin origin -
            finiteGreen G hd origin lam L (Function.update ω_y origin t) z origin origin :=
      fun t ↦ by
        have hr1 : (ballVertices G origin (L + 1)).restrict (Function.update ω_y origin t) =
            e.symm (t, y) := by
          ext ⟨b, hb⟩
          by_cases hbo : b = origin
          · subst hbo
            change Function.update ω_y b t b = e.symm (t, y) v₀
            rw [Function.update_self, he_symm_v₀ (t, y)]
          · have hne : (⟨b, hb⟩ : ιL1) ≠ v₀ := fun h ↦ hbo (congrArg Subtype.val h)
            change Function.update ω_y origin t b = e.symm (t, y) ⟨b, hb⟩
            rw [Function.update_of_ne hbo]
            dsimp only [ω_y]
            simp only [hb, ↓reduceDIte]
            rw [he_symm_ne (0, y) _ hne, he_symm_ne (t, y) _ hne]
        have hr0 : (ballVertices G origin L).restrict (Function.update ω_y origin t) =
            fun v ↦ e.symm (t, y) (incl v) := by
          ext v
          change Function.update ω_y origin t v.1 = e.symm (t, y) (incl v)
          rw [← hr1]
          rfl
        rw [finiteGreen_eq_ofTuple G hd origin lam (L + 1) _ z origin origin, hr1,
          finiteGreen_eq_ofTuple G hd origin lam L _ z origin origin, hr0]
    simp_rw [hfg_eq]
    exact hΞ_alpha ω_y
  have hprod_int : Integrable (fun q : ℝ × (ι' → ℝ) ↦
      (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) *
        w_prod q.2)
      ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) := by
    have hinner_meas : Measurable (fun q : ℝ × (ι' → ℝ) ↦
        ‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) := by
      have hc1 : Continuous (fun q : ℝ × (ι' → ℝ) ↦ G_L1 (e.symm q)) :=
        (continuous_finiteGreen_ofTuple G hd origin lam (L + 1) hzim.ne' origin origin).comp
          e_homeo.symm.continuous
      have hc0 : Continuous (fun q : ℝ × (ι' → ℝ) ↦ G_L (fun v ↦ e.symm q (incl v))) :=
        (continuous_finiteGreen_ofTuple G hd origin lam L hzim.ne' origin origin).comp
          ((continuous_pi fun v ↦ continuous_apply (incl v)).comp e_homeo.symm.continuous)
      have hcb : Continuous (fun q : ℝ × (ι' → ℝ) ↦ smoothBump R₀ q.1) :=
        (contDiff_smoothBump R₀).continuous.comp continuous_fst
      exact ((((hc1.sub hc0).norm.rpow_const fun _ ↦
        Or.inr (by linarith [hHyp.s_pos])).mul hcb)).measurable
    have hinner_bdd : ∀ q : ℝ × (ι' → ℝ),
        ‖‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1‖ ≤
          (2 * |z.im|⁻¹) ^ (s / 2) * smoothBump R₀ q.1 := fun q ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (smoothBump_nonneg R₀ q.1))]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) ?_
        (by linarith [hHyp.s_pos])) (smoothBump_nonneg R₀ q.1)
      exact (norm_sub_le _ _).trans (by
        linarith [norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam (L + 1) (e.symm q)
          hzim.ne', norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam L
          (fun v ↦ e.symm q (incl v)) hzim.ne'])
    have hbase : Integrable (fun q : ℝ × (ι' → ℝ) ↦
        ((2 * |z.im|⁻¹) ^ (s / 2) * smoothBump R₀ q.1) * w_prod q.2)
        ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) :=
      (hI_bump_int.const_mul _).mul_prod (Integrable.fintype_prod hfac_abs_int)
    refine hbase.mono' ((hinner_meas.mul (Finset.measurable_prod _ fun v _ ↦
      ((hg_smooth.continuous_iteratedDeriv _ (by
        exact_mod_cast (siteDerivCount_le α v.1).trans hℓ_le)).abs.measurable.comp
        ((measurable_pi_apply v).comp measurable_snd)))).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hinner_bdd q)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hw_prod_int : Integrable (fun y : ι' → ℝ ↦
      (∫ t : ℝ, ‖G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))‖ ^ (s / 2) *
          smoothBump R₀ t) * w_prod y)
      (Measure.pi fun _ : ι' ↦ volume) := by
    refine hprod_int.integral_prod_right.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    exact integral_mul_const (μ := volume) (w_prod y) (fun t : ℝ ↦
      ‖G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))‖ ^ (s / 2) *
        smoothBump R₀ t)
  have hnorm_step :
      ‖∫ x : ιL1 → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume)‖ ≤
        Ξ_max * ∫ q : ℝ × (ι' → ℝ),
          (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) *
            w_prod q.2 ∂((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) := by
    rw [hsplit_eq]
    calc ‖∫ y : ι' → ℝ, (∫ t : ℝ, (G_L1 (e.symm (t, y)) -
            G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)) *
            ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ : ι' ↦ volume)‖
        ≤ ∫ y : ι' → ℝ, ‖(∫ t : ℝ, (G_L1 (e.symm (t, y)) -
            G_L (fun v ↦ e.symm (t, y) (incl v))) * (h₀ t : ℂ)) *
            ∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ)‖
          ∂(Measure.pi fun _ : ι' ↦ volume) := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ι' → ℝ, Ξ_max * ((∫ t : ℝ,
            ‖G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))‖ ^ (s / 2) *
              smoothBump R₀ t) * w_prod y) ∂(Measure.pi fun _ : ι' ↦ volume) := by
          refine integral_mono houter_int.norm (hw_prod_int.const_mul Ξ_max) fun y ↦ ?_
          rw [norm_mul]
          have hwy' : ‖∏ v : ι', ((iteratedDeriv (siteDerivCount α v.1) g (y v) : ℝ) : ℂ)‖ =
              w_prod y := by
            rw [norm_prod]
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
          rw [hwy', ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hy_inner y)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = Ξ_max * ∫ y : ι' → ℝ, (∫ t : ℝ,
            ‖G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))‖ ^ (s / 2) *
              smoothBump R₀ t) * w_prod y ∂(Measure.pi fun _ : ι' ↦ volume) :=
          integral_const_mul _ _
      _ = Ξ_max * ∫ q : ℝ × (ι' → ℝ),
            (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) *
              w_prod q.2 ∂((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) := by
          congr 1
          rw [integral_prod_symm _ hprod_int]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          exact (integral_mul_const (μ := volume) (w_prod y) (fun t : ℝ ↦
            ‖G_L1 (e.symm (t, y)) - G_L (fun v ↦ e.symm (t, y) (incl v))‖ ^ (s / 2) *
              smoothBump R₀ t)).symm
  by_cases hzero_fac : ∃ v : ι', norm_fac v = 0
  · obtain ⟨v_z, hv_z⟩ := hzero_fac
    have hzero_int : ∫ x : ιL1 → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume) = 0 := by
      have hprod0 : ∫ q : ℝ × (ι' → ℝ),
          (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) *
            w_prod q.2 ∂((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) = 0 := by
        have hae0 : ∀ᵐ t ∂(volume : Measure ℝ), g_abs v_z t = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun t ↦ abs_nonneg _) (hfac_abs_int v_z)).mp hv_z
        have hae_pi0 : ∀ᵐ (y : ι' → ℝ) ∂(Measure.pi fun _ : ι' ↦ (volume : Measure ℝ)),
            g_abs v_z (y v_z) = 0 :=
          (Measure.quasiMeasurePreserving_eval (fun _ : ι' ↦ (volume : Measure ℝ)) v_z).ae hae0
        have hae_w0 : ∀ᵐ (y : ι' → ℝ) ∂(Measure.pi fun _ : ι' ↦ (volume : Measure ℝ)),
            w_prod y = 0 :=
          hae_pi0.mono fun y hy ↦ Finset.prod_eq_zero (Finset.mem_univ v_z) hy
        have hae_q0 : ∀ᵐ q ∂((volume : Measure ℝ).prod
            (Measure.pi fun _ : ι' ↦ (volume : Measure ℝ))),
            (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) *
              w_prod q.2 = 0 :=
          (Measure.quasiMeasurePreserving_snd.ae hae_w0).mono fun q hq ↦ by simp [hq]
        exact integral_eq_zero_of_ae hae_q0
      rw [hprod0, mul_zero, norm_le_zero_iff] at hnorm_step
      exact hnorm_step
    change ‖∫ x : ιL1 → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume)‖ ≤ _
    rw [hzero_int, norm_zero]
    have hCs := hHyp.Cs_pos
    have hCnorm0 : 0 ≤ C_norm := by linarith
    positivity
  · push Not at hzero_fac
    have hfac_pos : ∀ v : ι', 0 < norm_fac v := fun v ↦
      lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (Ne.symm (hzero_fac v))
    let μs : B → Measure ℝ := fun b ↦
      if hb : b = origin then densityMeasure ρ_bump
      else if hbv : b ∈ ballVertices G origin (L + 1) then
        let v : ιL1 := ⟨b, hbv⟩
        if hv_pos : siteDerivCount α v = 0 then μ
        else densityMeasure (normalizedDensity fun t ↦ |iteratedDeriv (siteDerivCount α v) g t|)
      else μ
    have hμs_prob : ∀ b : B, IsProbabilityMeasure (μs b) := fun b ↦ by
      dsimp only [μs]
      split_ifs with h1 h2 h3
      · exact hρ_bump_prob
      · infer_instance
      · have hv_ne : (⟨b, h2⟩ : ιL1) ≠ v₀ := fun h ↦ h1 (congrArg Subtype.val h)
        exact isProbabilityMeasure_densityMeasure_normalizedDensity
          (hg_absv_int _ ((siteDerivCount_le α ⟨b, h2⟩).trans hℓ_le))
          (fun _ ↦ abs_nonneg _) (hfac_pos ⟨⟨b, h2⟩, hv_ne⟩)
      · infer_instance
    have hadm : IsAdmissibleReplacementMeasure μ g m origin R₀ μs := by
      rw [isAdmissibleReplacementMeasure_def]
      refine ⟨((ballVertices G origin (L + 1)).finite_toSet).subset fun b hb ↦ ?_, fun b ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hb ⊢
        by_contra hnot
        have hne0 : b ≠ origin := fun h ↦ hnot (h ▸ self_mem_ballVertices G origin (L + 1))
        simp [μs, hne0, hnot] at hb
      · dsimp only [μs]
        split_ifs with h1 h2 h3
        · exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · exact Or.inl rfl
        · right; right
          refine ⟨siteDerivCount α ⟨b, h2⟩, Finset.mem_Icc.mpr ?_, rfl⟩
          exact ⟨Nat.pos_of_ne_zero h3, (siteDerivCount_le α ⟨b, h2⟩).trans hℓ_le⟩
        · exact Or.inl rfl
    let ρ_site : ιL1 → ℝ → ℝ := fun v t ↦
      if hv : v = v₀ then smoothBump R₀ t else g_abs ⟨v, hv⟩ t
    let norm_site : ιL1 → ℝ := fun v ↦
      if hv : v = v₀ then ∫ t : ℝ, smoothBump R₀ t else norm_fac ⟨v, hv⟩
    have hμs_v : ∀ v : ιL1, μs v.1 = densityMeasure (normalizedDensity (ρ_site v)) := fun v ↦ by
      dsimp only [μs, ρ_site]
      by_cases hv : v = v₀
      · subst hv
        dsimp only [v₀]
        simp only [↓reduceDIte, ρ_bump]
      · have hb : v.1 ≠ origin := fun h ↦ hv (Subtype.ext h)
        simp only [hb, ↓reduceDIte, v.2, hv, Subtype.eta]
        by_cases h0 : siteDerivCount α v = 0
        · simp only [h0, ↓reduceDIte]
          rw [hμ]
          congr 1
          ext t
          simp only [normalizedDensity_def, g_abs, h0, iteratedDeriv_zero]
          simp_rw [abs_of_nonneg (hg_nn _)]
          rw [hg_int_eq_one, div_one]
        · simp only [h0, ↓reduceDIte]
          rfl
    have hnorm_site_pos : ∀ v : ιL1, 0 < norm_site v := fun v ↦ by
      dsimp only [norm_site]
      split_ifs with hv
      · exact hI_bump_pos
      · exact hfac_pos ⟨v, hv⟩
    have hρ_site_meas : ∀ v : ιL1, Measurable (ρ_site v) := fun v ↦ by
      dsimp only [ρ_site]
      split_ifs with hv
      · exact (contDiff_smoothBump R₀).continuous.measurable
      · exact ((hg_smooth.continuous_iteratedDeriv _ (by
          exact_mod_cast (siteDerivCount_le α v).trans hℓ_le)).abs).measurable
    have hρ_site_nn : ∀ v : ιL1, ∀ t, 0 ≤ ρ_site v t := fun v t ↦ by
      dsimp only [ρ_site]
      split_ifs
      · exact smoothBump_nonneg R₀ t
      · exact abs_nonneg _
    have hprod_norm_le : (∏ v : ιL1, norm_site v) ≤ C_norm ^ (ℓ + 1) := by
      let T_mod : Finset ιL1 := Finset.univ.filter fun v ↦ v = v₀ ∨ 0 < siteDerivCount α v
      have hT_card : T_mod.card ≤ ℓ + 1 := by
        let S_alpha : Finset ιL1 := Finset.univ.image α
        have hsub : T_mod ⊆ insert v₀ S_alpha := fun v hv ↦ by
          rw [Finset.mem_filter] at hv
          rcases hv.2 with rfl | hpos
          · exact Finset.mem_insert_self _ _
          · rw [siteDerivCount_def, Finset.card_pos] at hpos
            obtain ⟨i, hi⟩ := hpos
            rw [Finset.mem_filter] at hi
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩)
        calc T_mod.card ≤ (insert v₀ S_alpha).card := Finset.card_le_card hsub
          _ ≤ S_alpha.card + 1 := Finset.card_insert_le v₀ S_alpha
          _ ≤ (Finset.univ : Finset (Fin ℓ)).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = ℓ + 1 := by simp [Fintype.card_fin]
      have hout : ∀ v ∈ Finset.univ \ T_mod, norm_site v = 1 := fun v hv ↦ by
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_or] at hv
        have hne : v ≠ v₀ := (hv.2 (Finset.mem_univ v)).1
        have h0 : siteDerivCount α v = 0 := Nat.eq_zero_of_not_pos (hv.2 (Finset.mem_univ v)).2
        dsimp only [norm_site]
        simp only [hne, ↓reduceDIte]
        dsimp only [norm_fac, g_abs]
        simp_rw [h0, iteratedDeriv_zero, abs_of_nonneg (hg_nn _)]
        exact hg_int_eq_one
      have hmem_le : ∀ v ∈ T_mod, norm_site v ≤ C_norm := fun v _ ↦ by
        dsimp only [norm_site]
        split_ifs with hv
        · exact hC_norm_bump
        · exact hC_norm_abs _ ((siteDerivCount_le α v).trans hℓ_le)
      calc ∏ v : ιL1, norm_site v
          = (∏ v ∈ T_mod, norm_site v) * ∏ v ∈ Finset.univ \ T_mod, norm_site v := by
            rw [← Finset.prod_sdiff (Finset.subset_univ T_mod), mul_comm]
        _ = ∏ v ∈ T_mod, norm_site v := by rw [Finset.prod_eq_one hout, mul_one]
        _ ≤ ∏ _v ∈ T_mod, C_norm := Finset.prod_le_prod₀ (fun v _ ↦ (hnorm_site_pos v).le) hmem_le
        _ = C_norm ^ T_mod.card := by simp
        _ ≤ C_norm ^ (ℓ + 1) := pow_le_pow_right₀ hC_norm_ge_one hT_card
    have h_rhs_eq :
        ∫ q : ℝ × (ι' → ℝ),
            (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) * smoothBump R₀ q.1) *
              w_prod q.2 ∂((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) =
          (∏ v : ιL1, norm_site v) *
            ∫ ω : andersonSpace B,
              ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
                finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)
              ∂(Measure.infinitePi μs) := by
      let F_x : (ιL1 → ℝ) → ℝ := fun x ↦
        ‖G_L1 x - G_L (fun v ↦ x (incl v))‖ ^ (s / 2)
      have hF_x_meas : Measurable F_x := by
        have hc1 : Continuous G_L1 :=
          continuous_finiteGreen_ofTuple G hd origin lam (L + 1) hzim.ne' origin origin
        have hc0 : Continuous (fun x : ιL1 → ℝ ↦ G_L (fun v ↦ x (incl v))) :=
          (continuous_finiteGreen_ofTuple G hd origin lam L hzim.ne' origin origin).comp
            (continuous_pi fun v ↦ continuous_apply (incl v))
        exact ((hc1.sub hc0).norm.rpow_const fun _ ↦
          Or.inr (by linarith [hHyp.s_pos])).measurable
      have hpi_eq :
          ∫ x : ιL1 → ℝ, F_x x ∂(Measure.pi fun v : ιL1 ↦ μs v.1) =
            ∫ ω : andersonSpace B,
              ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
                finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)
              ∂(Measure.infinitePi μs) := by
        have hfn : (fun ω : andersonSpace B ↦
            ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
              finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)) =
            F_x ∘ (ballVertices G origin (L + 1)).restrict := by
          ext ω
          dsimp only [Function.comp_def, F_x, G_L1, G_L]
          rw [finiteGreen_eq_ofTuple G hd origin lam (L + 1) ω z origin origin,
            finiteGreen_eq_ofTuple G hd origin lam L ω z origin origin]
          rfl
        calc ∫ x : ιL1 → ℝ, F_x x ∂(Measure.pi fun v : ιL1 ↦ μs v.1)
            = ∫ x : ιL1 → ℝ, F_x x
                ∂(finiteBallMeasure B (ballVertices G origin (L + 1)) fun v ↦ μs v.1) := by
              rw [finiteBallMeasure_def]
          _ = ∫ ω : andersonSpace B, (F_x ∘ (ballVertices G origin (L + 1)).restrict) ω
                ∂(Measure.infinitePi μs) :=
              (integral_comp_restrict_infinitePi (ballVertices G origin (L + 1)) μs
                hF_x_meas.aestronglyMeasurable).symm
          _ = ∫ ω : andersonSpace B,
                ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
                  finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)
                ∂(Measure.infinitePi μs) := by
              rw [← hfn]
      have h_pi_dens :
          (Measure.pi fun v : ιL1 ↦ μs v.1) =
            (Measure.pi fun _ : ιL1 ↦ (volume : Measure ℝ)).withDensity
              fun x : ιL1 → ℝ ↦
                ∏ v : ιL1, ENNReal.ofReal (normalizedDensity (ρ_site v) (x v)) := by
        have heq_m : (fun v : ιL1 ↦ μs v.1) =
            fun v : ιL1 ↦ (volume : Measure ℝ).withDensity
              fun t ↦ ENNReal.ofReal (normalizedDensity (ρ_site v) t) :=
          funext fun v ↦ by rw [hμs_v v, densityMeasure_def]
        rw [heq_m]
        exact TauCeti.pi_withDensity (fun _ : ιL1 ↦ volume) fun v ↦ by
          simp_rw [normalizedDensity_def]
          exact ((hρ_site_meas v).div_const _).ennreal_ofReal
      have h_pi_int :
          ∫ x : ιL1 → ℝ, F_x x ∂(Measure.pi fun v : ιL1 ↦ μs v.1) =
            ∫ x : ιL1 → ℝ, (∏ v : ιL1, normalizedDensity (ρ_site v) (x v)) * F_x x
              ∂(Measure.pi fun _ : ιL1 ↦ volume) := by
        rw [h_pi_dens, integral_withDensity_eq_integral_toReal_smul]
        · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have htoR : (∏ v : ιL1, ENNReal.ofReal (normalizedDensity (ρ_site v) (x v))).toReal =
              ∏ v : ιL1, normalizedDensity (ρ_site v) (x v) := by
            rw [ENNReal.toReal_prod]
            refine Finset.prod_congr rfl fun v _ ↦ ENNReal.toReal_ofReal ?_
            rw [normalizedDensity_def]
            exact div_nonneg (hρ_site_nn v (x v))
              (integral_nonneg fun _ ↦ hρ_site_nn v _)
          dsimp only
          rw [htoR, smul_eq_mul]
        · exact Finset.measurable_prod _ fun v _ ↦ by
            simp_rw [normalizedDensity_def]
            exact (((hρ_site_meas v).div_const _).ennreal_ofReal).comp (measurable_pi_apply v)
        · exact ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
      have h_scale :
          (∏ v : ιL1, norm_site v) *
            ∫ x : ιL1 → ℝ, (∏ v : ιL1, normalizedDensity (ρ_site v) (x v)) * F_x x
              ∂(Measure.pi fun _ : ιL1 ↦ volume) =
            ∫ x : ιL1 → ℝ, F_x x * ∏ v : ιL1, ρ_site v (x v)
              ∂(Measure.pi fun _ : ιL1 ↦ volume) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hnorm_eq : ∀ v : ιL1, ∫ t : ℝ, ρ_site v t = norm_site v := fun v ↦ by
          dsimp only [ρ_site, norm_site]
          split_ifs <;> rfl
        have hprod_mul : (∏ v : ιL1, norm_site v) *
            (∏ v : ιL1, normalizedDensity (ρ_site v) (x v)) =
            ∏ v : ιL1, ρ_site v (x v) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [normalizedDensity_def, hnorm_eq v, mul_div_cancel₀ _ (hnorm_site_pos v).ne']
        dsimp only
        rw [← mul_assoc, hprod_mul, mul_comm]
      have h_unsplit :
          ∫ x : ιL1 → ℝ, F_x x * ∏ v : ιL1, ρ_site v (x v) ∂(Measure.pi fun _ : ιL1 ↦ volume) =
            ∫ q : ℝ × (ι' → ℝ),
              (‖G_L1 (e.symm q) - G_L (fun v ↦ e.symm q (incl v))‖ ^ (s / 2) *
                smoothBump R₀ q.1) * w_prod q.2
              ∂((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) := by
        have hcomp := (hmp.symm.integral_comp'
          (g := fun x : ιL1 → ℝ ↦ F_x x * ∏ v : ιL1, ρ_site v (x v))).symm
        rw [hcomp]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        have hsplit_site : ∏ v : ιL1, ρ_site v (e.symm q v) =
            smoothBump R₀ q.1 * w_prod q.2 := by
          have hv0_fac : ρ_site v₀ (e.symm q v₀) = smoothBump R₀ q.1 := by
            rw [he_symm_v₀ q]
            dsimp only [ρ_site]
            simp only [↓reduceDIte]
          have hother : ∏ v ∈ Finset.univ.erase v₀, ρ_site v (e.symm q v) = w_prod q.2 := by
            rw [← Finset.prod_coe_sort (Finset.univ.erase v₀)]
            refine Fintype.prod_equiv
              (Equiv.subtypeEquivRight fun v ↦
                Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
              _ _ fun v ↦ ?_
            have hv_ne : v.1 ≠ v₀ := (Finset.mem_erase.mp v.2).1
            rw [he_symm_ne q v.1 hv_ne]
            dsimp only [ρ_site, g_abs]
            simp only [hv_ne, ↓reduceDIte]
            rfl
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), hv0_fac, hother]
        dsimp only [F_x]
        rw [hsplit_site]
        ring
      rw [← hpi_eq, h_pi_int, h_scale, h_unsplit]
    have hdiff_exp :
        ∫ ω : andersonSpace B,
            ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
              finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)
            ∂(Measure.infinitePi μs) ≤
          C_s * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1)))) :=
      integral_norm_finiteGreen_succ_sub_rpow_le G hd hconn origin lam (Measure.infinitePi μs)
        hzim.ne' hHyp.s_pos (by linarith [hHyp.s_lt_one]) hHyp.Cs_pos.le
        (by
          have hK0 : 0 ≤ Real.log ((K : ℝ) + 1) :=
            Real.log_nonneg (by exact_mod_cast Nat.succ_pos K)
          have h1 : 0 ≤ 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) := by positivity
          linarith [hHyp.xi_gt])
        hL (hHyp.localization_bound R₀ hR1 hsupp_g μs hadm z hzJ hzim)
    have hint_nn : 0 ≤ ∫ ω : andersonSpace B,
        ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
          finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)
        ∂(Measure.infinitePi μs) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    change ‖∫ x : ιL1 → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume)‖ ≤ _
    calc ‖∫ x : ιL1 → ℝ, w₀ x ∂(Measure.pi fun _ ↦ volume)‖
        ≤ Ξ_max * ((∏ v : ιL1, norm_site v) *
            ∫ ω : andersonSpace B,
              ‖finiteGreen G hd origin lam (L + 1) ω z origin origin -
                finiteGreen G hd origin lam L ω z origin origin‖ ^ (s / 2)
              ∂(Measure.infinitePi μs)) := by
          rwa [← h_rhs_eq]
      _ ≤ Ξ_max * (C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1)))))) := by
          gcongr
      _ = Ξ_max * C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1))))) := by
          ring

end AlphaTermDecay

end Papers.arxiv_2204_08660
