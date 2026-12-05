module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.DampedSecondOrder
public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Optimization.FirstOrder.ContinuousOpial
public import Papers.arxiv_2202_08980.CauchyEnergy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Global Well-Posedness and Appendix Auxiliary Lemmas

This module formalizes Appendix A.1 and Appendix B of `arXiv:2202.08980v1`, establishing global
existence and uniqueness of classical $C^2([t_0, \infty), H)$ solutions to the Cauchy problem on
any complete real Hilbert space `H` together with the three continuous-time auxiliary convergence
principles used in Sections 2–3.

## Main declarations

* `Papers.arxiv_2202_08980.exists_isTikhonovDynSysSolution`: global existence of a classical
  solution on `[t₀, ∞)` via Picard–Lindelöf stepping and a priori `cauchyEnergy` bounds.
* `Papers.arxiv_2202_08980.tikhonovTrajectory`: canonical globally $C^2$ trajectory on `ℝ`
  solving the Cauchy problem on `[t₀, ∞)`, together with `contDiff_tikhonovTrajectory`,
  `isTikhonovDynSysSolution_tikhonovTrajectory`, `tikhonovTrajectory_init_pos`,
  `deriv_tikhonovTrajectory_init`, and `eqOn_tikhonovTrajectory_of_isTikhonovDynSysSolution`.
* `Papers.arxiv_2202_08980.exists_unique_isTikhonovDynSysSolution`: combined global existence and
  uniqueness theorem.
* `Papers.arxiv_2202_08980.exists_tendsto_of_ae_deriv_le_integrable`,
  `Papers.arxiv_2202_08980.existsUnique_weakLimit_of_opial`,
  `Papers.arxiv_2202_08980.integrableOn_posPart_and_exists_tendsto_of_damped_ineq`,
  `Papers.arxiv_2202_08980.integrableOn_posPart_and_exists_tendsto_of_contDiffOn_one`,
  `integrableOn_posPart_and_exists_tendsto_of_contDiffOn_two`, and
  `damped_ineq_contDiff_one_counterexample`.

## Source correspondence

* Global existence and uniqueness (`arXiv:2202.08980v1`, Appendix A.1, ,
  `strconv1.tex` L912–941): `exists_isTikhonovDynSysSolution`, `tikhonovTrajectory`,
  `exists_unique_isTikhonovDynSysSolution`.
* Continuous quasi-Fejér monotonicity (, `strconv1.tex` L959–963):
  `exists_tendsto_of_ae_deriv_le_integrable`.
* Continuous Opial weak convergence (, `strconv1.tex` L969–976):
  `existsUnique_weakLimit_of_opial`.
* Damped second-order differential inequality limit lemma (, `strconv1.tex` L981–1018):
  `integrableOn_posPart_and_exists_tendsto_of_damped_ineq`,
  `integrableOn_posPart_and_exists_tendsto_of_contDiffOn_one`,
  `integrableOn_posPart_and_exists_tendsto_of_contDiffOn_two`, and
  `damped_ineq_contDiff_one_counterexample`.

## Formalization Notes

* Appendix B, Lemma 13 (, `strconv1.tex` L981–1018): the statement assumes only that
  $w : [t_0, +\infty[ \to \mathbb{R}$ is continuously differentiable and bounded below, whereas
  integrating $\frac{d}{dt}\bigl[\exp(\int_{t_0}^t \frac{q(s)}{p(s)}\,ds)\dot{w}(t)\bigr]$ on
  $[t_0, T]$ at L994–997 requires $\dot{w}$ to be locally absolutely continuous on $[t_0, \infty)$
  (matching Attouch and Peypouquet, *Mathematical Programming* 174, 2019, Lemma A.6). We formalize
  the sharp locally absolutely continuous versions in
  `integrableOn_posPart_and_exists_tendsto_of_damped_ineq` and
  `integrableOn_posPart_and_exists_tendsto_of_contDiffOn_one` (alongside the $C^2$ specialization
  `integrableOn_posPart_and_exists_tendsto_of_contDiffOn_two` used in Lemma 6, ),
  and prove a Cantor-function $C^1$ counterexample in `damped_ineq_contDiff_one_counterexample`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_08980

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Gradient NNReal Topology

section Aux

private lemma continuousOn_div_rpow (c r : ℝ) {S : Set ℝ} (hS : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t : ℝ ↦ c / t ^ r) S := by
  refine continuousOn_const.div ?_ fun t ht ↦ (Real.rpow_pos_of_pos (hS t ht) r).ne'
  exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hS t ht).ne'

private lemma contDiff_two_quadratic_fallback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u₀ v₀ a₀ : E) (t₀ : ℝ) :
    let q_ext : ℝ → E := fun t ↦ u₀ + (t - t₀) • v₀ + ((t - t₀) ^ 2 / 2) • a₀
    ContDiff ℝ 2 q_ext ∧ q_ext t₀ = u₀ ∧ deriv q_ext t₀ = v₀ ∧
      (∀ t : ℝ, HasDerivAt q_ext (v₀ + (t - t₀) • a₀) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ v₀ + (s - t₀) • a₀) a₀ t) := by
  intro q_ext
  have hd1 : ∀ t : ℝ, HasDerivAt q_ext (v₀ + (t - t₀) • a₀) t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - t₀) • v₀) ((1 : ℝ) • v₀) t := hsub.smul_const v₀
    have hsq :
        HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 / 2) ((2 : ℝ) * (t - t₀) ^ (2 - 1) * 1 / 2) t :=
      (hsub.pow 2).div_const 2
    have hquad : HasDerivAt (fun s : ℝ ↦ ((s - t₀) ^ 2 / 2) • a₀) ((t - t₀) • a₀) t := by
      refine (hsq.smul_const a₀).congr_deriv ?_
      congr 1
      ring
    have hsum1 : HasDerivAt q_ext ((0 + (1 : ℝ) • v₀) + (t - t₀) • a₀) t :=
      (((hasDerivAt_const t u₀).add hlin).add hquad).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    simpa only [one_smul, zero_add] using hsum1
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ v₀ + (s - t₀) • a₀) a₀ t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hsum2 : HasDerivAt (fun s ↦ v₀ + (s - t₀) • a₀) (0 + (1 : ℝ) • a₀) t :=
      ((hasDerivAt_const t v₀).add (hsub.smul_const a₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    simpa only [one_smul, zero_add] using hsum2
  have hderiv1_eq : deriv q_ext = fun s ↦ v₀ + (s - t₀) • a₀ :=
    funext fun t ↦ (hd1 t).deriv
  have hderiv2_eq : deriv (deriv q_ext) = fun _ ↦ a₀ := by
    rw [hderiv1_eq]
    exact funext fun t ↦ (hd2 t).deriv
  have hC1 : ContDiff ℝ 1 (deriv q_ext) := by
    refine contDiff_one_iff_deriv.mpr ⟨?_, ?_⟩
    · rw [hderiv1_eq]
      exact fun t ↦ (hd2 t).differentiableAt
    · rw [hderiv2_eq]
      exact continuous_const
  have hC2 : ContDiff ℝ 2 q_ext :=
    contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hd1 t).differentiableAt, by simp, hC1⟩
  refine ⟨hC2, ?_, ?_, hd1, hd2⟩
  · simp [q_ext]
  · rw [hderiv1_eq]
    simp

end Aux

section WellPosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Global existence via multi-step Picard–Lindelöf and energy bounds -/

private lemma glue_hamiltonian_Icc {g : H → ℝ} {α q a p t₀ A B : ℝ} {z₀ : H × H}
    {z₁ z₂ : ℝ → H × H} (ht₀A : t₀ ≤ A) (hAB : A < B)
    (hz₁₀ : z₁ t₀ = z₀)
    (hz₁ : ∀ t ∈ Set.Icc t₀ A,
      HasDerivWithinAt z₁ (hamiltonianField g α q a p t (z₁ t)) (Set.Icc t₀ A) t)
    (hz₂₀ : z₂ A = z₁ A)
    (hz₂ : ∀ t ∈ Set.Icc A B,
      HasDerivWithinAt z₂ (hamiltonianField g α q a p t (z₂ t)) (Set.Icc A B) t) :
    let z := fun t ↦ if t ≤ A then z₁ t else z₂ t
    z t₀ = z₀ ∧ ∀ t ∈ Set.Icc t₀ B,
      HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ B) t := by
  intro z
  have heq₁ : ∀ t ∈ Set.Icc t₀ A, z t = z₁ t := fun t ht ↦ ite_eq_left ht.2
  have heq₂ : ∀ t ∈ Set.Icc A B, z t = z₂ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [z, le_rfl, ↓reduceIte, hz₂₀]
    · exact ite_eq_right hlt.not_ge
  refine ⟨(ite_eq_left ht₀A).trans hz₁₀, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t A with hlt | rfl | hgt
  · have ht₁ : t ∈ Set.Icc t₀ A := ⟨ht.1, hlt.le⟩
    have hd₁ : HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ A) t := by
      rw [heq₁ t ht₁]
      exact (hz₁ t ht₁).congr heq₁ (heq₁ t ht₁)
    refine hd₁.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio A, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  · have ht₁ : t ∈ Set.Icc t₀ t := ⟨ht₀A, le_rfl⟩
    have ht₂ : t ∈ Set.Icc t B := ⟨le_rfl, hAB.le⟩
    have hd₁ : HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ t) t := by
      rw [heq₁ t ht₁]
      exact (hz₁ t ht₁).congr heq₁ (heq₁ t ht₁)
    have hd₂ : HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t B) t := by
      rw [heq₂ t ht₂]
      exact (hz₂ t ht₂).congr heq₂ (heq₂ t ht₂)
    rw [← Icc_union_Icc_eq_Icc ht₀A hAB.le]
    exact hd₁.union hd₂
  · have ht₂ : t ∈ Set.Icc A B := ⟨hgt.le, ht.2⟩
    have hd₂ : HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc A B) t := by
      rw [heq₂ t ht₂]
      exact (hz₂ t ht₂).congr heq₂ (heq₂ t ht₂)
    refine hd₂.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi A, isOpen_Ioi, hgt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩

private lemma picard_bounds_hamiltonianField {g : H → ℝ} {α q a p t₀ T : ℝ}
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p) (a_rad : ℝ≥0) :
    ∃ K L : ℝ≥0, (1 : ℝ) ≤ L ∧
      (∀ t ∈ Set.Icc t₀ T,
        LipschitzOnWith K (hamiltonianField g α q a p t) (closedBall (0 : H × H) a_rad)) ∧
      (∀ z ∈ closedBall (0 : H × H) a_rad,
        ContinuousOn (hamiltonianField g α q a p · z) (Set.Icc t₀ T)) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ z ∈ closedBall (0 : H × H) a_rad,
        ‖hamiltonianField g α q a p t z‖ ≤ L) := by
  obtain ⟨Kg, hKg⟩ := hg_lip (closedBall (0 : H) a_rad) isBounded_closedBall
  let Cα : ℝ := α / t₀ ^ q
  let Ca : ℝ := a / t₀ ^ p
  have hCα_pos : 0 < Cα := div_pos hα (Real.rpow_pos_of_pos ht₀ q)
  have hCa_pos : 0 < Ca := div_pos ha (Real.rpow_pos_of_pos ht₀ p)
  let M_val : ℝ := max (a_rad : ℝ) (Cα * a_rad + ‖gradient g 0‖ + Kg * a_rad + Ca * a_rad) + 1
  have hM_nonneg : 0 ≤ M_val := by
    have : 0 ≤ max (a_rad : ℝ) (Cα * a_rad + ‖gradient g 0‖ + Kg * a_rad + Ca * a_rad) :=
      a_rad.coe_nonneg.trans (le_max_left _ _)
    linarith
  let K : ℝ≥0 := (max 1 (Cα + Kg + Ca)).toNNReal
  let L : ℝ≥0 := M_val.toNNReal
  refine ⟨K, L, ?_, ?_, ?_, ?_⟩
  · simp only [L, Real.coe_toNNReal M_val hM_nonneg, M_val]
    have hmax_nonneg :
        0 ≤ max (a_rad : ℝ) (Cα * a_rad + ‖gradient g 0‖ + Kg * a_rad + Ca * a_rad) :=
      a_rad.coe_nonneg.trans (le_max_left _ _)
    linarith
  · intro t ht
    have hα_le : |α / t ^ q| ≤ Cα := by
      have ht_pos : 0 < t := ht₀.trans_le ht.1
      have hdiv_pos : 0 < α / t ^ q := div_pos hα (Real.rpow_pos_of_pos ht_pos q)
      rw [abs_of_pos hdiv_pos]
      exact div_le_div_of_nonneg_left hα.le (Real.rpow_pos_of_pos ht₀ q)
        (Real.rpow_le_rpow ht₀.le ht.1 hq.le)
    have ha_le : |a / t ^ p| ≤ Ca := by
      have ht_pos : 0 < t := ht₀.trans_le ht.1
      have hdiv_pos : 0 < a / t ^ p := div_pos ha (Real.rpow_pos_of_pos ht_pos p)
      rw [abs_of_pos hdiv_pos]
      exact div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos ht₀ p)
        (Real.rpow_le_rpow ht₀.le ht.1 hp.le)
    exact lipschitzOnWith_hamiltonianField_of_bounds hKg hCα_pos.le hCa_pos.le hα_le ha_le
  · intro z _
    have hpos : ∀ t ∈ Set.Icc t₀ T, 0 < t := fun t ht ↦ ht₀.trans_le ht.1
    have hc1 := ((continuousOn_div_rpow α q hpos).smul (continuousOn_const (c := z.2))).neg
    have hc2 := (continuousOn_div_rpow a p hpos).smul (continuousOn_const (c := z.1))
    exact ((continuousOn_const (c := z.2)).prodMk
      ((hc1.sub (continuousOn_const (c := gradient g z.1))).sub hc2)).congr fun t _ ↦ by
      simp [hamiltonianField_apply, neg_smul]
  · intro t ht z hz
    have hz_norm : ‖z‖ ≤ a_rad := mem_closedBall_zero_iff.mp hz
    have hz1 : ‖z.1‖ ≤ a_rad := (le_max_left ‖z.1‖ ‖z.2‖).trans hz_norm
    have hz2 : ‖z.2‖ ≤ a_rad := (le_max_right ‖z.1‖ ‖z.2‖).trans hz_norm
    have hz1_mem : z.1 ∈ closedBall (0 : H) a_rad := mem_closedBall_zero_iff.mpr hz1
    have h0_mem : (0 : H) ∈ closedBall (0 : H) a_rad := mem_closedBall_self a_rad.coe_nonneg
    have hgrad_sub : ‖gradient g z.1 - gradient g 0‖ ≤ Kg * a_rad := by
      have hd := hKg.dist_le_mul z.1 hz1_mem 0 h0_mem
      rw [dist_eq_norm, dist_zero_right] at hd
      exact hd.trans (by gcongr)
    have hgrad_norm : ‖gradient g z.1‖ ≤ ‖gradient g 0‖ + Kg * a_rad := by
      have htri : ‖gradient g z.1‖ ≤ ‖gradient g 0‖ + ‖gradient g z.1 - gradient g 0‖ := by
        simpa only [add_comm ‖gradient g 0‖] using norm_le_insert' (gradient g z.1) (gradient g 0)
      linarith
    have ht_pos : 0 < t := ht₀.trans_le ht.1
    have hα_le : |α / t ^ q| ≤ Cα := by
      rw [abs_of_pos (div_pos hα (Real.rpow_pos_of_pos ht_pos q))]
      exact div_le_div_of_nonneg_left hα.le (Real.rpow_pos_of_pos ht₀ q)
        (Real.rpow_le_rpow ht₀.le ht.1 hq.le)
    have ha_le : |a / t ^ p| ≤ Ca := by
      rw [abs_of_pos (div_pos ha (Real.rpow_pos_of_pos ht_pos p))]
      exact div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos ht₀ p)
        (Real.rpow_le_rpow ht₀.le ht.1 hp.le)
    have hsnd :
        ‖-(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1‖ ≤
          Cα * a_rad + ‖gradient g 0‖ + Kg * a_rad + Ca * a_rad := by
      calc
        ‖-(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1‖
          ≤ ‖-(α / t ^ q) • z.2‖ + ‖gradient g z.1‖ + ‖(a / t ^ p) • z.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ = |α / t ^ q| * ‖z.2‖ + ‖gradient g z.1‖ + |a / t ^ p| * ‖z.1‖ := by
          simp only [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ Cα * a_rad + (‖gradient g 0‖ + Kg * a_rad) + Ca * a_rad := by gcongr
        _ = Cα * a_rad + ‖gradient g 0‖ + Kg * a_rad + Ca * a_rad := by ring
    simp only [L, Real.coe_toNNReal M_val hM_nonneg, M_val, hamiltonianField_apply, Prod.norm_def]
    have hmax :
        max ‖z.2‖ ‖-(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1‖ ≤
          max (a_rad : ℝ) (Cα * a_rad + ‖gradient g 0‖ + Kg * a_rad + Ca * a_rad) :=
      max_le_max hz2 hsnd
    linarith

private lemma a_priori_mem_closedBall_Icc {g : H → ℝ} {α q a p t₀ τ T : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    {x_star : H} (hx_star : x_star ∈ argminSet g)
    (ht₀ : 0 < t₀) (hα : 0 < α) (ha : 0 < a) (hp : 0 < p)
    (ht₀τ : t₀ ≤ τ) (hτT : τ ≤ T)
    {u₀ v₀ : H} {z : ℝ → H × H}
    (hz₀ : z t₀ = (u₀, v₀))
    (hz : ∀ t ∈ Set.Icc t₀ τ,
      HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ τ) t) :
    let V₀ := Real.sqrt (2 * (cauchyEnergy g a p t₀ u₀ v₀ - g x_star))
    z τ ∈ closedBall (0 : H × H) (max (‖u₀‖ + V₀ * (T - t₀)) (max ‖v₀‖ V₀)).toNNReal := by
  intro V₀
  have hd : Differentiable ℝ g := hg_smooth.differentiable one_ne_zero
  have hgrad0 : gradient g x_star = 0 := gradient_eq_zero_of_mem_argminSet (hd x_star) hx_star
  have hg_ge : ∀ y : H, 0 ≤ g y - g x_star := fun y ↦ by
    have hsub := sub_ge_inner_gradient hg_conv hd x_star y
    rwa [hgrad0, inner_zero_left] at hsub
  have hx' : ∀ t ∈ Set.Icc t₀ τ,
      HasDerivWithinAt (fun s ↦ (z s).1) ((z t).2) (Set.Icc t₀ τ) t := fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', hamiltonianField_fst] using
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hy' : ∀ t ∈ Set.Icc t₀ τ,
      HasDerivWithinAt (fun s ↦ (z s).2)
        (-(α / t ^ q) • (z t).2 - gradient g (z t).1 - (a / t ^ p) • (z t).1)
        (Set.Icc t₀ τ) t := fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', hamiltonianField_snd] using
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hant := antitoneOn_cauchyEnergy_Icc hd ht₀ hα.le ha.le hp.le hx' hy'
  have hvel : ∀ t ∈ Set.Icc t₀ τ, ‖(z t).2‖ ≤ V₀ := by
    intro t ht
    have hWle : cauchyEnergy g a p t (z t).1 (z t).2 ≤ cauchyEnergy g a p t₀ u₀ v₀ := by
      simpa only [hz₀] using hant ⟨le_rfl, ht₀τ⟩ ht ht.1
    have ht_pos : 0 < t := ht₀.trans_le ht.1
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have hreg : 0 ≤ a / (2 * t ^ p) * ‖(z t).1‖ ^ 2 := by positivity
    have hg_t : 0 ≤ g (z t).1 - g x_star := hg_ge (z t).1
    have hsq : ‖(z t).2‖ ^ 2 ≤ 2 * (cauchyEnergy g a p t₀ u₀ v₀ - g x_star) := by
      simp only [cauchyEnergy_apply] at hWle ⊢
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (z t).2)]
    exact Real.sqrt_le_sqrt hsq
  have hsub_pos : ‖(z τ).1 - (z t₀).1‖ ≤ V₀ * ‖τ - t₀‖ :=
    (convex_Icc t₀ τ).norm_image_sub_le_of_norm_hasDerivWithin_le hx' hvel
      ⟨le_rfl, ht₀τ⟩ ⟨ht₀τ, le_rfl⟩
  rw [hz₀, Real.norm_of_nonneg (sub_nonneg.mpr ht₀τ)] at hsub_pos
  have htri : ‖(z τ).1‖ ≤ ‖u₀‖ + ‖(z τ).1 - u₀‖ := by
    simpa only [add_comm ‖u₀‖] using norm_le_insert' (z τ).1 u₀
  have hV₀_nonneg : 0 ≤ V₀ := Real.sqrt_nonneg _
  have hpos_τ : ‖(z τ).1‖ ≤ ‖u₀‖ + V₀ * (T - t₀) := by
    have hmul : V₀ * (τ - t₀) ≤ V₀ * (T - t₀) := by gcongr
    linarith
  have hvel_τ : ‖(z τ).2‖ ≤ max ‖v₀‖ V₀ :=
    (hvel τ ⟨ht₀τ, le_rfl⟩).trans (le_max_right _ _)
  have hr_nonneg : 0 ≤ max (‖u₀‖ + V₀ * (T - t₀)) (max ‖v₀‖ V₀) := by
    have : 0 ≤ ‖u₀‖ + V₀ * (T - t₀) :=
      add_nonneg (norm_nonneg _) (mul_nonneg hV₀_nonneg (sub_nonneg.mpr (ht₀τ.trans hτT)))
    exact this.trans (le_max_left _ _)
  rw [mem_closedBall_zero_iff, Real.coe_toNNReal _ hr_nonneg, Prod.norm_def]
  exact max_le (hpos_τ.trans (le_max_left _ _)) (hvel_τ.trans (le_max_right _ _))

private lemma exists_hamiltonian_Icc {g : H → ℝ} {α q a p t₀ T : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p)
    (hT : t₀ < T) (u₀ v₀ : H) :
    ∃ z : ℝ → H × H, z t₀ = (u₀, v₀) ∧
      ∀ t ∈ Set.Icc t₀ T,
        HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ T) t := by
  obtain ⟨x_star, hx_star⟩ := hg_argmin
  let V₀ : ℝ := Real.sqrt (2 * (cauchyEnergy g a p t₀ u₀ v₀ - g x_star))
  have hT_sub : 0 < T - t₀ := sub_pos.mpr hT
  have hr_nonneg : 0 ≤ max (‖u₀‖ + V₀ * (T - t₀)) (max ‖v₀‖ V₀) := by
    have : 0 ≤ ‖u₀‖ + V₀ * (T - t₀) :=
      add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hT_sub.le)
    exact this.trans (le_max_left _ _)
  let r : ℝ≥0 := (max (‖u₀‖ + V₀ * (T - t₀)) (max ‖v₀‖ V₀)).toNNReal
  let a_rad : ℝ≥0 := r + 1
  obtain ⟨K, L, _, hlip, hcont, hnorm⟩ :=
    picard_bounds_hamiltonianField (T := T) hg_lip ht₀ hα hq ha hp a_rad
  let N : ℕ := Nat.ceil ((L : ℝ) * (T - t₀)) + 2
  have hN_pos : 0 < (N : ℝ) := by positivity
  let δ : ℝ := (T - t₀) / N
  have hδ_pos : 0 < δ := div_pos hT_sub hN_pos
  let τ : ℕ → ℝ := fun k ↦ t₀ + k * δ
  have hτ_zero : τ 0 = t₀ := by simp [τ]
  have hτ_succ : ∀ k : ℕ, τ (k + 1) = τ k + δ := fun k ↦ by
    simp only [τ, Nat.cast_add, Nat.cast_one]
    ring
  have hτ_lt : ∀ k : ℕ, τ k < τ (k + 1) := fun k ↦ by linarith [hτ_succ k]
  have hτ_ge : ∀ k : ℕ, t₀ ≤ τ k := fun k ↦ by
    have : 0 ≤ (k : ℝ) * δ := by positivity
    linarith
  have hτ_N : τ N = T := by
    simp only [τ, δ]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hτ_le_T : ∀ k ≤ N, τ k ≤ T := fun k hk ↦ by
    rw [← hτ_N]
    simp only [τ]
    gcongr
  have hstep_pl : ∀ k < N,
      IsPicardLindelof (hamiltonianField g α q a p)
        (⟨τ k, le_rfl, (hτ_lt k).le⟩ : Set.Icc (τ k) (τ (k + 1)))
        (0 : H × H) a_rad r L K := by
    intro k hk
    have hsub_Icc : Set.Icc (τ k) (τ (k + 1)) ⊆ Set.Icc t₀ T :=
      Icc_subset_Icc (hτ_ge k) (hτ_le_T (k + 1) hk)
    refine ⟨fun t ht ↦ hlip t (hsub_Icc ht),
      fun z hz ↦ (hcont z hz).mono hsub_Icc,
      fun t ht z hz ↦ hnorm t (hsub_Icc ht) z hz, ?_⟩
    have hmax_eq : max (τ (k + 1) - τ k) (τ k - τ k) = δ := by
      rw [hτ_succ k, add_sub_cancel_left, sub_self, max_eq_left hδ_pos.le]
    have ha_sub_r : (a_rad : ℝ) - (r : ℝ) = 1 := by
      simp [a_rad]
    rw [hmax_eq, ha_sub_r]
    have hceil : (L : ℝ) * (T - t₀) ≤ N := by
      have hc : (L : ℝ) * (T - t₀) ≤ Nat.ceil ((L : ℝ) * (T - t₀)) := Nat.le_ceil _
      simp only [N, Nat.cast_add, Nat.cast_ofNat]
      linarith
    calc
      (L : ℝ) * δ = (L : ℝ) * (T - t₀) / N := (mul_div_assoc (L : ℝ) (T - t₀) N).symm
      _ ≤ N / N := by gcongr
      _ = 1 := div_self hN_pos.ne'
  have hind : ∀ k : ℕ, k < N →
      ∃ z : ℝ → H × H, z t₀ = (u₀, v₀) ∧
        ∀ t ∈ Set.Icc t₀ (τ (k + 1)),
          HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ (τ (k + 1))) t := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hinit_mem : (u₀, v₀) ∈ closedBall (0 : H × H) r := by
        rw [mem_closedBall_zero_iff, Real.coe_toNNReal _ hr_nonneg, Prod.norm_def]
        have hu : ‖u₀‖ ≤ ‖u₀‖ + V₀ * (T - t₀) :=
          le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hT_sub.le)
        have hv : ‖v₀‖ ≤ max ‖v₀‖ V₀ := le_max_left _ _
        exact max_le (hu.trans (le_max_left _ _)) (hv.trans (le_max_right _ _))
      obtain ⟨w, hw₀, hw⟩ := (hstep_pl 0 hk).exists_eq_forall_mem_Icc_hasDerivWithinAt hinit_mem
      simp only [hτ_zero] at hw₀ hw ⊢
      exact ⟨w, hw₀, hw⟩
    | succ k ih =>
      intro hk
      obtain ⟨z_k, hz_k₀, hz_k⟩ := ih (Nat.lt_of_succ_lt hk)
      have hmem_k : z_k (τ (k + 1)) ∈ closedBall (0 : H × H) r :=
        a_priori_mem_closedBall_Icc hg_conv hg_smooth hx_star ht₀ hα ha hp
          (hτ_ge (k + 1)) (hτ_le_T (k + 1) hk.le) hz_k₀ hz_k
      obtain ⟨w, hw₀, hw⟩ :=
        (hstep_pl (k + 1) hk).exists_eq_forall_mem_Icc_hasDerivWithinAt hmem_k
      exact ⟨fun t ↦ if t ≤ τ (k + 1) then z_k t else w t,
        glue_hamiltonian_Icc (hτ_ge (k + 1)) (hτ_lt (k + 1)) hz_k₀ hz_k hw₀ hw⟩
  have hN_pred_lt : Nat.ceil ((L : ℝ) * (T - t₀)) + 1 < N := Nat.lt_succ_self _
  obtain ⟨z_final, hz_final₀, hz_final⟩ := hind (Nat.ceil ((L : ℝ) * (T - t₀)) + 1) hN_pred_lt
  have hτ_eq : τ (Nat.ceil ((L : ℝ) * (T - t₀)) + 1 + 1) = T := hτ_N
  rw [hτ_eq] at hz_final
  exact ⟨z_final, hz_final₀, hz_final⟩

private lemma extend_contDiff_two_of_hamiltonian_Ici {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_smooth : ContDiff ℝ 1 g) (ht₀ : 0 < t₀) {u₀ v₀ : H} {z : ℝ → H × H}
    (hz₀ : z t₀ = (u₀, v₀))
    (hz : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Ici t₀) t) :
    ∃ x : ℝ → H, ContDiff ℝ 2 x ∧ IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x := by
  let a₀ : H := -(a / t₀ ^ p) • u₀ - (α / t₀ ^ q) • v₀ - gradient g u₀
  let q_ext : ℝ → H := fun t ↦ u₀ + (t - t₀) • v₀ + ((t - t₀) ^ 2 / 2) • a₀
  obtain ⟨_, hq_init, _, hq_d1, hq_d2⟩ := contDiff_two_quadratic_fallback u₀ v₀ a₀ t₀
  let x_full : ℝ → H := fun t ↦ if t < t₀ then q_ext t else (z t).1
  let v_full : ℝ → H := fun t ↦ if t < t₀ then v₀ + (t - t₀) • a₀ else (z t).2
  let w_full : ℝ → H := fun t ↦
    if t < t₀ then a₀ else -(α / t ^ q) • (z t).2 - gradient g (z t).1 - (a / t ^ p) • (z t).1
  have hz_fst₀ : (z t₀).1 = u₀ := congrArg Prod.fst hz₀
  have hz_snd₀ : (z t₀).2 = v₀ := congrArg Prod.snd hz₀
  have hx_iic : ∀ t ∈ Set.Iic t₀, x_full t = q_ext t := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact ite_eq_left hlt
    · simp only [x_full, lt_irrefl, ↓reduceIte, hz_fst₀]
      exact hq_init.symm
  have hx_ici : ∀ t ∈ Set.Ici t₀, x_full t = (z t).1 :=
    fun t ht ↦ ite_eq_right ht.not_gt
  have hv_iic : ∀ t ∈ Set.Iic t₀, v_full t = v₀ + (t - t₀) • a₀ := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact ite_eq_left hlt
    · simp [v_full, hz_snd₀]
  have hv_ici : ∀ t ∈ Set.Ici t₀, v_full t = (z t).2 :=
    fun t ht ↦ ite_eq_right ht.not_gt
  have hw_iic : ∀ t ∈ Set.Iic t₀, w_full t = a₀ := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact ite_eq_left hlt
    · simp only [w_full, lt_irrefl, ↓reduceIte, hz_fst₀, hz_snd₀, a₀, neg_smul]
      abel
  have hw_ici : ∀ t ∈ Set.Ici t₀,
      w_full t = -(α / t ^ q) • (z t).2 - gradient g (z t).1 - (a / t ^ p) • (z t).1 :=
    fun t ht ↦ ite_eq_right ht.not_gt
  have hz_fst_d : ∀ s ∈ Set.Ici t₀,
      HasDerivWithinAt (fun u ↦ (z u).1) ((z s).2) (Set.Ici t₀) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', hamiltonianField_fst] using
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
  have hz_snd_d : ∀ s ∈ Set.Ici t₀,
      HasDerivWithinAt (fun u ↦ (z u).2)
        (-(α / s ^ q) • (z s).2 - gradient g (z s).1 - (a / s ^ p) • (z s).1)
        (Set.Ici t₀) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', hamiltonianField_snd] using
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
  have hd_x : ∀ t : ℝ, HasDerivAt x_full (v_full t) t := by
    intro t
    have h_left : ∀ s ∈ Set.Iic t₀, HasDerivWithinAt x_full (v_full s) (Set.Iic t₀) s := by
      intro s hs
      rw [hv_iic s hs]
      exact (hq_d1 s).hasDerivWithinAt.congr hx_iic (hx_iic s hs)
    have h_right : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt x_full (v_full s) (Set.Ici t₀) s := by
      intro s hs
      rw [hv_ici s hs]
      exact (hz_fst_d s hs).congr hx_ici (hx_ici s hs)
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (h_left t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
      exact (h_left t le_rfl).union (h_right t le_rfl)
    · exact (h_right t hgt.le).hasDerivAt (Ici_mem_nhds hgt)
  have hd_v : ∀ t : ℝ, HasDerivAt v_full (w_full t) t := by
    intro t
    have h_left : ∀ s ∈ Set.Iic t₀, HasDerivWithinAt v_full (w_full s) (Set.Iic t₀) s := by
      intro s hs
      rw [hw_iic s hs]
      exact (hq_d2 s).hasDerivWithinAt.congr hv_iic (hv_iic s hs)
    have h_right : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt v_full (w_full s) (Set.Ici t₀) s := by
      intro s hs
      rw [hw_ici s hs]
      exact (hz_snd_d s hs).congr hv_ici (hv_ici s hs)
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (h_left t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
      exact (h_left t le_rfl).union (h_right t le_rfl)
    · exact (h_right t hgt.le).hasDerivAt (Ici_mem_nhds hgt)
  have hcont_w : Continuous w_full := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcont_left : ContinuousOn w_full (Set.Iic t₀) :=
      continuousOn_const.congr fun s hs ↦ hw_iic s hs
    have hpos : ∀ s ∈ Set.Ici t₀, 0 < s := fun s hs ↦ ht₀.trans_le hs
    have hz1_cont : ContinuousOn (fun s ↦ (z s).1) (Set.Ici t₀) :=
      fun s hs ↦ (hz_fst_d s hs).continuousWithinAt
    have hz2_cont : ContinuousOn (fun s ↦ (z s).2) (Set.Ici t₀) :=
      fun s hs ↦ (hz_snd_d s hs).continuousWithinAt
    have hgrad_cont : Continuous (gradient g) := hg_smooth.continuous_gradient one_ne_zero
    have hcont_right : ContinuousOn w_full (Set.Ici t₀) := by
      refine ((((continuousOn_div_rpow α q hpos).smul hz2_cont).neg.sub
        (hgrad_cont.comp_continuousOn hz1_cont)).sub
        ((continuousOn_div_rpow a p hpos).smul hz1_cont)).congr fun s hs ↦ ?_
      rw [hw_ici s hs]
      simp [neg_smul]
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (hcont_left t hlt.le).continuousAt (Iic_mem_nhds hlt)
    · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := t), continuousWithinAt_union]
      exact ⟨hcont_left t le_rfl, hcont_right t le_rfl⟩
    · exact (hcont_right t hgt.le).continuousAt (Ici_mem_nhds hgt)
  have hderiv1_eq : deriv x_full = v_full := funext fun t ↦ (hd_x t).deriv
  have hderiv2_eq : deriv v_full = w_full := funext fun t ↦ (hd_v t).deriv
  have hC1_v : ContDiff ℝ 1 (deriv x_full) := by
    rw [hderiv1_eq]
    exact contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd_v t).differentiableAt, hderiv2_eq ▸ hcont_w⟩
  have hC2_x : ContDiff ℝ 2 x_full :=
    contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hd_x t).differentiableAt, by simp, hC1_v⟩
  have hsol_z : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ (fun s ↦ (z s).1) := by
    rw [isTikhonovDynSysSolution_iff_exists_hamiltonian_Ici hg_smooth ht₀]
    exact ⟨hz_fst₀, fun s ↦ (z s).2, hz_snd₀, hz⟩
  exact ⟨x_full, hC2_x, hsol_z.congr_on_Ici fun s hs ↦ (hx_ici s hs).symm⟩

private lemma exists_contDiff_and_isTikhonovDynSysSolution {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p)
    (u₀ v₀ : H) :
    ∃ x : ℝ → H, ContDiff ℝ 2 x ∧ IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x := by
  have hex_m : ∀ m : ℕ, ∃ z : ℝ → H × H, z t₀ = (u₀, v₀) ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + m + 1),
        HasDerivWithinAt z (hamiltonianField g α q a p t (z t)) (Set.Icc t₀ (t₀ + m + 1)) t :=
    fun m ↦ exists_hamiltonian_Icc hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq ha hp
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) u₀ v₀
  choose z_seq hz_seq₀ hz_seq using hex_m
  have hcompat : ∀ {m n : ℕ}, m ≤ n →
      Set.EqOn (z_seq m) (z_seq n) (Set.Icc t₀ (t₀ + m + 1)) := by
    intro m n hmn
    have hsub : Set.Icc t₀ (t₀ + m + 1) ⊆ Set.Icc t₀ (t₀ + n + 1) := by
      refine Icc_subset_Icc_right ?_
      gcongr
    exact eqOn_hamiltonian_Icc hg_lip ht₀ ((hz_seq₀ m).trans (hz_seq₀ n).symm) (hz_seq m)
      fun t ht ↦ (hz_seq n t (hsub ht)).mono hsub
  let z_pos : ℝ → H × H := fun t ↦ z_seq (Nat.floor (t - t₀) + 1) t
  have hz_pos_eq : ∀ (m : ℕ), Set.EqOn z_pos (z_seq m) (Set.Icc t₀ (t₀ + m + 1)) := by
    intro m s hs
    let k : ℕ := Nat.floor (s - t₀) + 1
    have hs_k : s ∈ Set.Icc t₀ (t₀ + k + 1) := by
      refine ⟨hs.1, ?_⟩
      have hlt : s - t₀ < Nat.floor (s - t₀) + 1 := Nat.lt_floor_add_one (s - t₀)
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
    rcases le_total k m with hkm | hmk
    · exact hcompat hkm hs_k
    · exact (hcompat hmk hs).symm
  have hz_pos₀ : z_pos t₀ = (u₀, v₀) :=
    (hz_pos_eq 0 ⟨le_rfl, by linarith⟩).trans (hz_seq₀ 0)
  have hz_pos_deriv : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt z_pos (hamiltonianField g α q a p t (z_pos t)) (Set.Ici t₀) t := by
    intro t ht
    let m : ℕ := Nat.floor (t - t₀) + 1
    have ht_lt : t < t₀ + m + 1 := by
      have hlt : t - t₀ < Nat.floor (t - t₀) + 1 := Nat.lt_floor_add_one (t - t₀)
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    have ht_mem : t ∈ Set.Icc t₀ (t₀ + m + 1) := ⟨ht, ht_lt.le⟩
    have hd_m : HasDerivWithinAt z_pos (hamiltonianField g α q a p t (z_pos t))
        (Set.Icc t₀ (t₀ + m + 1)) t := by
      rw [hz_pos_eq m ht_mem]
      exact (hz_seq m t ht_mem).congr (hz_pos_eq m) (hz_pos_eq m ht_mem)
    refine hd_m.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (t₀ + m + 1), isOpen_Iio, ht_lt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact extend_contDiff_two_of_hamiltonian_Ici hg_smooth ht₀ hz_pos₀ hz_pos_deriv

/-- **Global existence on `[t₀, ∞)`**: under the standing assumptions of the paper, the Cauchy
problem admits a global classical $C^2([t_0, \infty), H)$ solution. -/
theorem exists_isTikhonovDynSysSolution {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p) (u₀ v₀ : H) :
    ∃ x : ℝ → H, IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x := by
  obtain ⟨x, _, hx⟩ := exists_contDiff_and_isTikhonovDynSysSolution
    hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq ha hp u₀ v₀
  exact ⟨x, hx⟩

/-! ### Canonical trajectory `tikhonovTrajectory` and combined well-posedness -/

/-- Canonical globally $C^2$ curve `ℝ → H` solving the Tikhonov dynamical system on `[t₀, ∞)`
with initial position `u₀` and initial velocity `v₀` at `t₀` whenever a global classical solution
exists, and falling back to the second-order Taylor polynomial at `t₀` otherwise. -/
noncomputable def tikhonovTrajectory (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) : ℝ → H := by
  classical
  exact if h : ∃ x : ℝ → H, ContDiff ℝ 2 x ∧ IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x then
    h.choose
  else
    fun t ↦ u₀ + (t - t₀) • v₀ +
      ((t - t₀) ^ 2 / 2) • (-(a / t₀ ^ p) • u₀ - (α / t₀ ^ q) • v₀ - gradient g u₀)

/-- Defining formula for `tikhonovTrajectory`. -/
theorem tikhonovTrajectory_def (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) :
    tikhonovTrajectory g α q a p t₀ u₀ v₀ =
      @dite (ℝ → H)
        (∃ x : ℝ → H, ContDiff ℝ 2 x ∧ IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
        (Classical.propDecidable _)
        (fun h ↦ h.choose)
        (fun _ t ↦ u₀ + (t - t₀) • v₀ +
          ((t - t₀) ^ 2 / 2) • (-(a / t₀ ^ p) • u₀ - (α / t₀ ^ q) • v₀ - gradient g u₀)) := by
  rfl

/-- The canonical curve `tikhonovTrajectory` is globally $C^2$ on all of `ℝ`. -/
theorem contDiff_tikhonovTrajectory (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) :
    ContDiff ℝ 2 (tikhonovTrajectory g α q a p t₀ u₀ v₀) := by
  classical
  rw [tikhonovTrajectory]
  split_ifs with h
  · exact h.choose_spec.1
  · exact (contDiff_two_quadratic_fallback u₀ v₀ _ t₀).1

/-- Initial position of `tikhonovTrajectory` at `t₀`. -/
@[simp, grind =]
theorem tikhonovTrajectory_init_pos (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) :
    tikhonovTrajectory g α q a p t₀ u₀ v₀ t₀ = u₀ := by
  classical
  rw [tikhonovTrajectory]
  split_ifs with h
  · exact h.choose_spec.2.init_pos
  · simp

/-- Initial velocity `deriv (tikhonovTrajectory ...) t₀ = v₀`. -/
@[simp, grind =]
theorem deriv_tikhonovTrajectory_init (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) :
    deriv (tikhonovTrajectory g α q a p t₀ u₀ v₀) t₀ = v₀ := by
  classical
  rw [tikhonovTrajectory]
  split_ifs with h
  · obtain ⟨hC2, hsol⟩ := h.choose_spec
    have hd : HasDerivWithinAt h.choose (deriv h.choose t₀) (Set.Ici t₀) t₀ :=
      ((hC2.differentiable (by norm_num)) t₀).hasDerivAt.hasDerivWithinAt
    rw [← hd.derivWithin (uniqueDiffOn_Ici t₀ t₀ self_mem_Ici)]
    exact hsol.init_vel
  · exact (contDiff_two_quadratic_fallback u₀ v₀ _ t₀).2.2.1

/-- Initial right-derivative `derivWithin (tikhonovTrajectory ...) (Set.Ici t₀) t₀ = v₀`. -/
@[simp, grind =]
theorem derivWithin_tikhonovTrajectory_init (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) :
    derivWithin (tikhonovTrajectory g α q a p t₀ u₀ v₀) (Set.Ici t₀) t₀ = v₀ := by
  have hC2 := contDiff_tikhonovTrajectory g α q a p t₀ u₀ v₀
  have hd := ((hC2.differentiable (by norm_num)) t₀).hasDerivAt.hasDerivWithinAt (s := Set.Ici t₀)
  rw [hd.derivWithin (uniqueDiffOn_Ici t₀ t₀ self_mem_Ici)]
  exact deriv_tikhonovTrajectory_init g α q a p t₀ u₀ v₀

/-- Under the standing assumptions of the paper, `tikhonovTrajectory` solves the Tikhonov dynamical
system on `[t₀, ∞)`. -/
theorem isTikhonovDynSysSolution_tikhonovTrajectory {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p) (u₀ v₀ : H) :
    IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ (tikhonovTrajectory g α q a p t₀ u₀ v₀) := by
  classical
  have hex := exists_contDiff_and_isTikhonovDynSysSolution
    hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq ha hp u₀ v₀
  rw [tikhonovTrajectory, dite_eq_left hex]
  exact hex.choose_spec.2

/-- Any classical solution `y` agrees on `[t₀, ∞)` with the canonical `tikhonovTrajectory`. -/
theorem eqOn_tikhonovTrajectory_of_isTikhonovDynSysSolution {g : H → ℝ} {α q a p t₀ : ℝ}
    {u₀ v₀ : H} {y : ℝ → H} (hg_smooth : ContDiff ℝ 1 g)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hy : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ y) :
    Set.EqOn y (tikhonovTrajectory g α q a p t₀ u₀ v₀) (Set.Ici t₀) := by
  classical
  obtain ⟨_, z_vel, hz₀, hz⟩ :=
    (isTikhonovDynSysSolution_iff_exists_hamiltonian_Ici hg_smooth ht₀).mp hy
  have hex : ∃ x : ℝ → H, ContDiff ℝ 2 x ∧ IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x :=
    extend_contDiff_two_of_hamiltonian_Ici hg_smooth ht₀ (Prod.ext hy.init_pos hz₀) hz
  have hsol_traj :
      IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ (tikhonovTrajectory g α q a p t₀ u₀ v₀) := by
    rw [tikhonovTrajectory, dite_eq_left hex]
    exact hex.choose_spec.2
  exact (eqOn_of_isTikhonovDynSysSolution hg_lip ht₀ hy hsol_traj).1

/-- **Global existence and uniqueness for the Cauchy problem**:
under the standing assumptions of the paper, for every initial state `(u₀, v₀) ∈ H × H` there
exists a classical solution `x` on `[t₀, ∞)` that is unique up to equality on `Set.Ici t₀`. -/
theorem exists_unique_isTikhonovDynSysSolution {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_smooth : ContDiff ℝ 1 g)
    (hg_argmin : (argminSet g).Nonempty)
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hq : 0 < q) (ha : 0 < a) (hp : 0 < p) (u₀ v₀ : H) :
    ∃ x : ℝ → H, IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x ∧
      ∀ y : ℝ → H, IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ y →
        Set.EqOn y x (Set.Ici t₀) :=
  ⟨tikhonovTrajectory g α q a p t₀ u₀ v₀,
    isTikhonovDynSysSolution_tikhonovTrajectory
      hg_conv hg_smooth hg_argmin hg_lip ht₀ hα hq ha hp u₀ v₀,
    fun _ hy ↦ eqOn_tikhonovTrajectory_of_isTikhonovDynSysSolution hg_smooth hg_lip ht₀ hy⟩

end WellPosedness

/-! ### Appendix B: Auxiliary Convergence Lemmas -/

section AuxiliaryLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Continuous quasi-Fejér convergence lemma**: if `F : ℝ → ℝ` is locally
absolutely continuous and bounded below on `[t₀, ∞)` and `deriv F t ≤ G t` almost everywhere on
`[t₀, ∞)` for some `G` integrable on `[t₀, ∞)`, then `F t` converges to a finite real limit as
`t → ∞`. -/
theorem exists_tendsto_of_ae_deriv_le_integrable {F G : ℝ → ℝ} {t₀ : ℝ}
    (hF : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF_bdd : BddBelow (F '' Set.Ici t₀))
    (hG : IntegrableOn G (Set.Ici t₀) MeasureTheory.volume)
    (hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀), deriv F t ≤ G t) :
    ∃ L : ℝ, Filter.Tendsto F Filter.atTop (nhds L) :=
  ODE.exists_tendsto_of_ae_deriv_le_integrableOn hF hF_bdd hG hderiv

/-- **Continuous Opial weak convergence lemma**: if `S ⊆ H` is nonempty, the
anchor distance `‖x t - z‖` converges as `t → ∞` for every `z ∈ S`, and every weak sequential
cluster point of `x` as `t → ∞` belongs to `S`, then `x t` converges weakly as `t → ∞` to a unique
element of `S`. -/
theorem existsUnique_weakLimit_of_opial {S : Set H} {x : ℝ → H}
    (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ x_bar : H, InnerProductSpace.IsWeakSeqClusterPt x x_bar → x_bar ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Filter.Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) Filter.atTop
        (nhds (toWeakSpace ℝ H x_star)) :=
  InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_opial hS hlim hcluster

/-- **Damped second-order differential inequality limit lemma (locally AC form)**:
if `w : ℝ → ℝ` is locally absolutely continuous and bounded below on `[t₀, ∞)` with locally
absolutely continuous right-ray derivative `v := derivWithin w (Set.Ici t₀)`, `p > 0` and `k ≥ 0`
on `[t₀, ∞)`, `q / p` and `k / p` are locally integrable, `(exp (∫_{t₀}^t q / p))⁻¹` and the
integrated forcing kernel are integrable on `[t₀, ∞)`, and `p t * v' t + q t * v t ≤ k t` almost
everywhere on `(t₀, ∞)`, then `max (deriv w t) 0` is integrable on `[t₀, ∞)` and `lim_{t → ∞} w t`
exists in `ℝ`. -/
theorem integrableOn_posPart_and_exists_tendsto_of_damped_ineq
    {t₀ : ℝ} {w p q k : ℝ → ℝ}
    (hw_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval w a b)
    (hw_bdd : BddBelow (w '' Set.Ici t₀))
    (hdw_ac : ∀ a b, t₀ ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (derivWithin w (Set.Ici t₀)) a b)
    (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hk_nn : ∀ t ≥ t₀, 0 ≤ k t)
    (hqp_loc : LocallyIntegrableOn (fun s ↦ q s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hkp_loc : LocallyIntegrableOn (fun s ↦ k s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ s in t₀..t, q s / p s))⁻¹)
      (Set.Ici t₀) MeasureTheory.volume)
    (hker_int : IntegrableOn
      (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q s / p s))⁻¹) *
        (Real.exp (∫ s in t₀..t, q s / p s) / p t) * k t)
      (Set.Ici t₀) MeasureTheory.volume)
    (hdiff : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi t₀),
      p t * deriv (derivWithin w (Set.Ici t₀)) t + q t * derivWithin w (Set.Ici t₀) t ≤ k t) :
    IntegrableOn (fun t ↦ max (deriv w t) 0) (Set.Ici t₀) MeasureTheory.volume ∧
      ∃ L : ℝ, Filter.Tendsto w Filter.atTop (nhds L) :=
  ODE.integrableOn_posPart_deriv_and_exists_tendsto_of_damped_second_order
    hw_ac hw_bdd hdw_ac hp_pos hk_nn hqp_loc hkp_loc hexp_int hker_int hdiff

/-- **$C^2$ specialization of the damped second-order limit lemma**: used directly on
$w(t) = \frac{1}{2}\|x(t) - x^*\|^2$ in Lemma . -/
theorem integrableOn_posPart_and_exists_tendsto_of_contDiffOn_two
    {t₀ : ℝ} {w p q k : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Ici t₀))
    (hw_bdd : BddBelow (w '' Set.Ici t₀))
    (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hk_nn : ∀ t ≥ t₀, 0 ≤ k t)
    (hqp_loc : LocallyIntegrableOn (fun s ↦ q s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hkp_loc : LocallyIntegrableOn (fun s ↦ k s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ s in t₀..t, q s / p s))⁻¹)
      (Set.Ici t₀) MeasureTheory.volume)
    (hker_int : IntegrableOn
      (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q s / p s))⁻¹) *
        (Real.exp (∫ s in t₀..t, q s / p s) / p t) * k t)
      (Set.Ici t₀) MeasureTheory.volume)
    (hdiff : ∀ t > t₀, p t * deriv (deriv w) t + q t * deriv w t ≤ k t) :
    IntegrableOn (fun t ↦ max (deriv w t) 0) (Set.Ici t₀) MeasureTheory.volume ∧
      ∃ L : ℝ, Filter.Tendsto w Filter.atTop (nhds L) :=
  ODE.integrableOn_posPart_deriv_and_exists_tendsto_of_contDiffOn_two
    hw hw_bdd hp_pos hk_nn hqp_loc hkp_loc hexp_int hker_int hdiff

/-- **$C^1$ specialization of the damped second-order limit lemma with locally absolutely
continuous derivative**: if `w : ℝ → ℝ` is continuously differentiable and bounded below on
`[t₀, ∞)` with locally absolutely continuous right-ray derivative `derivWithin w (Set.Ici t₀)`,
and satisfies the damped second-order differential inequality almost everywhere on `(t₀, ∞)` under
the integrability hypotheses on `p`, `q`, and `k`, then `max (deriv w t) 0` is integrable on
`[t₀, ∞)` and `w t` converges to a finite real limit as `t → ∞`. -/
theorem integrableOn_posPart_and_exists_tendsto_of_contDiffOn_one
    {t₀ : ℝ} {w p q k : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Set.Ici t₀))
    (hw_bdd : BddBelow (w '' Set.Ici t₀))
    (hdw_ac : ∀ a b, t₀ ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (derivWithin w (Set.Ici t₀)) a b)
    (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hk_nn : ∀ t ≥ t₀, 0 ≤ k t)
    (hqp_loc : LocallyIntegrableOn (fun s ↦ q s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hkp_loc : LocallyIntegrableOn (fun s ↦ k s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ s in t₀..t, q s / p s))⁻¹)
      (Set.Ici t₀) MeasureTheory.volume)
    (hker_int : IntegrableOn
      (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q s / p s))⁻¹) *
        (Real.exp (∫ s in t₀..t, q s / p s) / p t) * k t)
      (Set.Ici t₀) MeasureTheory.volume)
    (hdiff : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi t₀),
      p t * deriv (derivWithin w (Set.Ici t₀)) t + q t * derivWithin w (Set.Ici t₀) t ≤ k t) :
    IntegrableOn (fun t ↦ max (deriv w t) 0) (Set.Ici t₀) MeasureTheory.volume ∧
      ∃ L : ℝ, Filter.Tendsto w Filter.atTop (nhds L) := by
  have hw_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval w a b := fun a b ha hab ↦
    (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (hw.mono fun _ hs ↦ ha.trans (uIcc_of_le hab ▸ hs).1)).absolutelyContinuousOnInterval
  exact integrableOn_posPart_and_exists_tendsto_of_damped_ineq
    hw_ac hw_bdd hdw_ac hp_pos hk_nn hqp_loc hkp_loc hexp_int hker_int hdiff

private noncomputable def cantorRampPiece (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp k - 1 + (Real.exp ((k : ℝ) + 1) - Real.exp k) * TauCeti.cantorFunction (t - 1 - k)

private noncomputable def cantorRamp (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else cantorRampPiece (Nat.floor (t - 1)) t

private lemma continuous_cantorRampPiece (k : ℕ) : Continuous (cantorRampPiece k) :=
  continuous_const.add <| continuous_const.mul <|
    TauCeti.continuous_cantorFunction.comp <|
      (continuous_id.sub continuous_const).sub continuous_const

private lemma cantorRampPiece_left (k : ℕ) :
    cantorRampPiece k ((k : ℝ) + 1) = Real.exp k - 1 := by
  have hsub : (k : ℝ) + 1 - 1 - k = 0 := by ring
  rw [cantorRampPiece, hsub, TauCeti.cantorFunction_zero, mul_zero, add_zero]

private lemma cantorRampPiece_right (k : ℕ) :
    cantorRampPiece k ((k : ℝ) + 2) = Real.exp ((k : ℝ) + 1) - 1 := by
  have hsub : (k : ℝ) + 2 - 1 - k = 1 := by ring
  simp only [cantorRampPiece, hsub, TauCeti.cantorFunction_one]
  ring

private lemma cantorRamp_eq_piece_on_Icc (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :
    cantorRamp t = cantorRampPiece k t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [cantorRampPiece_left 0]
      simp [cantorRamp]
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hnot_le : ¬ ((k : ℝ) + 1 ≤ 1) := by linarith
      have hfl : Nat.floor ((k : ℝ) + 1 - 1) = k := by
        rw [add_sub_cancel_right]
        exact Nat.floor_natCast k
      rw [cantorRamp, ite_eq_right_iff.mpr fun h ↦ (hnot_le h).elim, hfl]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hnot_le : ¬ ((k : ℝ) + 2 ≤ 1) := by linarith
      have hsub_eq : (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hfl : Nat.floor ((k : ℝ) + 2 - 1) = k + 1 := by
        rw [hsub_eq]
        exact Nat.floor_natCast (k + 1)
      have hleft_succ : cantorRampPiece (k + 1) ((k : ℝ) + 2) = Real.exp ((k : ℝ) + 1) - 1 := by
        have harg : (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        rw [harg, cantorRampPiece_left (k + 1)]
        push_cast
        rfl
      rw [cantorRamp, ite_eq_right_iff.mpr fun h ↦ (hnot_le h).elim, hfl, hleft_succ,
        cantorRampPiece_right]
    · have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hnot_le : ¬ (t ≤ 1) := by linarith
      have hfl : Nat.floor (t - 1) = k :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
      simp [cantorRamp, hnot_le, hfl]

private lemma continuous_cantorRamp : Continuous cantorRamp := by
  rw [continuous_iff_continuousAt]
  intro t
  have hcont_iic : ContinuousOn cantorRamp (Set.Iic 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ by
      have hs' : s ≤ 1 := hs
      simp [cantorRamp, hs']
  have hcont_icc : ∀ k : ℕ, ContinuousOn cantorRamp (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
    fun k ↦ (continuous_cantorRampPiece k).continuousOn.congr fun s hs ↦
      cantorRamp_eq_piece_on_Icc k hs
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · exact (hcont_iic t hlt.le).continuousAt (Iic_mem_nhds hlt)
  · have hmem0 : (1 : ℝ) ∈ Set.Icc ((0 : ℕ) + 1 : ℝ) ((0 : ℕ) + 2 : ℝ) := by norm_num
    have hunion : ContinuousWithinAt cantorRamp
        (Set.Iic 1 ∪ Set.Icc ((0 : ℕ) + 1 : ℝ) ((0 : ℕ) + 2 : ℝ)) 1 :=
      continuousWithinAt_union.mpr ⟨hcont_iic 1 le_rfl, hcont_icc 0 1 hmem0⟩
    refine hunion.continuousAt (Filter.mem_of_superset (Iio_mem_nhds one_lt_two) fun s hs ↦ ?_)
    have hs2 : s < 2 := hs
    rcases le_or_gt s 1 with hs1 | hs1
    · exact Or.inl hs1
    · refine Or.inr ⟨?_, ?_⟩ <;> norm_num <;> linarith
  · let k : ℕ := Nat.floor (t - 1)
    have ht_lo : (k : ℝ) + 1 ≤ t := by
      have hfl : (k : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
      linarith
    have ht_hi : t < (k : ℝ) + 2 := by
      have hfl : t - 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (t - 1)
      linarith
    rcases eq_or_lt_of_le ht_lo with heq | hgt_k
    · have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0] at heq
        norm_num at heq
        linarith
      obtain ⟨m, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have ht_eq : t = (m : ℝ) + 2 := by
        rw [hkm] at heq
        push_cast at heq
        linarith
      have ht_hi' : t < (((m + 1 : ℕ) : ℝ) + 2) := by
        push_cast
        linarith
      have hmem_l : t ∈ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) := ⟨by linarith, by linarith⟩
      have hmem_r : t ∈ Set.Icc (((m + 1 : ℕ) : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 2) :=
        ⟨by push_cast; linarith, ht_hi'.le⟩
      have hunion : ContinuousWithinAt cantorRamp
          (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) ∪
            Set.Icc (((m + 1 : ℕ) : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 2)) t :=
        continuousWithinAt_union.mpr ⟨hcont_icc m t hmem_l, hcont_icc (m + 1) t hmem_r⟩
      have hnhds : Set.Ioo ((m : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 2) ∈ nhds t :=
        Ioo_mem_nhds (by linarith) ht_hi'
      refine hunion.continuousAt (Filter.mem_of_superset hnhds fun s hs ↦ ?_)
      rcases le_or_gt s ((m : ℝ) + 2) with hsm | hsm
      · exact Or.inl ⟨hs.1.le, hsm⟩
      · refine Or.inr ⟨?_, hs.2.le⟩
        push_cast
        linarith
    · exact (hcont_icc k t ⟨hgt_k.le, ht_hi.le⟩).continuousAt (Icc_mem_nhds hgt_k ht_hi)

private lemma cantorRamp_nonneg (t : ℝ) : 0 ≤ cantorRamp t := by
  rw [cantorRamp]
  split_ifs with ht
  · exact le_rfl
  · dsimp only [cantorRampPiece]
    have hm_nn : (0 : ℝ) ≤ Nat.floor (t - 1) := Nat.cast_nonneg _
    have hexp1 : 1 ≤ Real.exp (Nat.floor (t - 1)) := Real.one_le_exp hm_nn
    have hexp_mono :
        Real.exp (Nat.floor (t - 1)) ≤ Real.exp ((Nat.floor (t - 1) : ℝ) + 1) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul : 0 ≤
        (Real.exp ((Nat.floor (t - 1) : ℝ) + 1) - Real.exp (Nat.floor (t - 1))) *
          TauCeti.cantorFunction (t - 1 - Nat.floor (t - 1)) :=
      mul_nonneg (sub_nonneg.mpr hexp_mono) (TauCeti.cantorFunction_nonneg _)
    linarith

private lemma cantorRamp_ge_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    Real.exp (Nat.floor (t - 1)) / 2 ≤ cantorRamp t := by
  have hnot_le : ¬ (t ≤ 1) := by linarith
  rw [cantorRamp, ite_eq_right_iff.mpr fun h ↦ (hnot_le h).elim]
  dsimp only [cantorRampPiece]
  let m : ℕ := Nat.floor (t - 1)
  have hm1 : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ t - 1 by norm_num; linarith)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hexp_two : (2 : ℝ) ≤ Real.exp m := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact h2.trans (Real.exp_le_exp.mpr hm_real)
  have hexp_mono : Real.exp m ≤ Real.exp ((m : ℝ) + 1) := Real.exp_le_exp.mpr (by linarith)
  have hmul : 0 ≤ (Real.exp ((m : ℝ) + 1) - Real.exp m) * TauCeti.cantorFunction (t - 1 - m) :=
    mul_nonneg (sub_nonneg.mpr hexp_mono) (TauCeti.cantorFunction_nonneg _)
  linarith

private lemma ae_eventuallyEq_const_cantorRamp :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)),
      cantorRamp =ᶠ[nhds t] fun _ ↦ cantorRamp t := by
  let E : Set ℝ :=
    (Set.range fun k : ℕ ↦ (k : ℝ) + 1) ∪
      ⋃ k : ℕ, (fun s : ℝ ↦ s + (-(1 : ℝ) - k)) ⁻¹' cantorSet
  have hE1 : MeasureTheory.volume (Set.range fun k : ℕ ↦ (k : ℝ) + 1) = 0 :=
    (Set.countable_range _).measure_zero MeasureTheory.volume
  have hE2 : MeasureTheory.volume
      (⋃ k : ℕ, (fun s : ℝ ↦ s + (-(1 : ℝ) - k)) ⁻¹' cantorSet) = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    rw [measure_preimage_add_right, TauCeti.volume_cantorSet]
  have hE : MeasureTheory.volume E = 0 := measure_union_null hE1 hE2
  have haeE : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)), t ∉ E :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hE)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, haeE] with t ht htE
  have ht1 : 1 < t := ht
  let m : ℕ := Nat.floor (t - 1)
  have hm_le : (m : ℝ) + 1 ≤ t := by
    have hfl : (m : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
    linarith
  have hm_ne : (m : ℝ) + 1 ≠ t := fun heq ↦ htE (Or.inl ⟨m, heq⟩)
  have hm_lt : (m : ℝ) + 1 < t := lt_of_le_of_ne hm_le hm_ne
  have ht_lt : t < (m : ℝ) + 2 := by
    have hfl : t - 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one (t - 1)
    linarith
  have hnot_cantor : t - 1 - m ∉ cantorSet := by
    intro hmem
    refine htE (Or.inr (Set.mem_iUnion.mpr ⟨m, ?_⟩))
    change t + (-(1 : ℝ) - m) ∈ cantorSet
    convert hmem using 1
    ring
  have hcf_ev : (fun s : ℝ ↦ TauCeti.cantorFunction (s - 1 - m)) =ᶠ[nhds t]
      fun _ ↦ TauCeti.cantorFunction (t - 1 - m) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s - 1 - (m : ℝ)) t :=
      ((continuous_id.sub continuous_const).sub continuous_const).continuousAt
    exact (TauCeti.cantorFunction_eventuallyEq_of_notMem hnot_cantor).comp_tendsto hcont
  filter_upwards [Ioo_mem_nhds hm_lt ht_lt, hcf_ev] with s hs hcf
  have hs_piece : cantorRamp s = cantorRampPiece m s :=
    cantorRamp_eq_piece_on_Icc m ⟨hs.1.le, hs.2.le⟩
  have ht_piece : cantorRamp t = cantorRampPiece m t :=
    cantorRamp_eq_piece_on_Icc m ⟨hm_lt.le, ht_lt.le⟩
  rw [hs_piece, ht_piece, cantorRampPiece, cantorRampPiece]
  exact congrArg (fun u ↦ Real.exp m - 1 + (Real.exp ((m : ℝ) + 1) - Real.exp m) * u) hcf

private noncomputable def cantorVel (t : ℝ) : ℝ :=
  Real.exp (-(t - 1)) * cantorRamp t

private noncomputable def cantorCounterexample (t : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..t, cantorVel s

private lemma continuous_cantorVel : Continuous cantorVel :=
  (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).mul continuous_cantorRamp

private lemma cantorVel_nonneg (t : ℝ) : 0 ≤ cantorVel t :=
  mul_nonneg (Real.exp_pos _).le (cantorRamp_nonneg t)

private lemma cantorVel_ge_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    Real.exp (-1) / 2 ≤ cantorVel t := by
  let m : ℕ := Nat.floor (t - 1)
  have hlt : t - 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one (t - 1)
  have hexp_le : Real.exp (-((m : ℝ) + 1)) ≤ Real.exp (-(t - 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hramp_le : Real.exp m / 2 ≤ cantorRamp t := cantorRamp_ge_of_two_le ht
  have hprod : Real.exp (-((m : ℝ) + 1)) * (Real.exp m / 2) ≤ cantorVel t :=
    mul_le_mul hexp_le hramp_le (by positivity) (Real.exp_pos _).le
  have hident : Real.exp (-((m : ℝ) + 1)) * (Real.exp m / 2) = Real.exp (-1) / 2 := by
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

private lemma hasDerivAt_cantorCounterexample (t : ℝ) :
    HasDerivAt cantorCounterexample (cantorVel t) t :=
  (continuous_cantorVel.integral_hasStrictDerivAt 1 t).hasDerivAt

private lemma deriv_cantorCounterexample : deriv cantorCounterexample = cantorVel :=
  funext fun t ↦ (hasDerivAt_cantorCounterexample t).deriv

/-- **Cantor-function $C^1$ counterexample to the damped second-order limit lemma without local
absolute continuity of the derivative**: on `[1, ∞)` with constant coefficients `p = 1`, `q = 1`,
and `k = 0`, there exists a globally continuously differentiable nonnegative function `w : ℝ → ℝ`
such that `deriv w` is differentiable almost everywhere on `(1, ∞)` with
`1 * deriv (deriv w) t + 1 * deriv w t ≤ 0` almost everywhere on `(1, ∞)`, while all coefficient
integrability hypotheses hold, yet `max (deriv w t) 0` is not integrable on `[1, ∞)` and `w t`
fails to converge to a finite real limit as `t → ∞`. -/
theorem damped_ineq_contDiff_one_counterexample :
    ∃ w : ℝ → ℝ,
      ContDiff ℝ 1 w ∧
      ContDiffOn ℝ 1 w (Set.Ici 1) ∧
      (∀ t ≥ (1 : ℝ), 0 ≤ w t) ∧
      BddBelow (w '' Set.Ici 1) ∧
      IntegrableOn (fun t ↦ (Real.exp (∫ _ in (1 : ℝ)..t, (1 : ℝ) / 1))⁻¹)
        (Set.Ici 1) MeasureTheory.volume ∧
      IntegrableOn
        (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ _ in (1 : ℝ)..T, (1 : ℝ) / 1))⁻¹) *
          (Real.exp (∫ _ in (1 : ℝ)..t, (1 : ℝ) / 1) / 1) * (0 : ℝ))
        (Set.Ici 1) MeasureTheory.volume ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 1),
        DifferentiableAt ℝ (deriv w) t ∧ 1 * deriv (deriv w) t + 1 * deriv w t ≤ 0) ∧
      ¬ IntegrableOn (fun t ↦ max (deriv w t) 0) (Set.Ici 1) MeasureTheory.volume ∧
      ¬ ∃ L : ℝ, Filter.Tendsto w Filter.atTop (nhds L) := by
  refine ⟨cantorCounterexample, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_cantorCounterexample t).differentiableAt,
        deriv_cantorCounterexample ▸ continuous_cantorVel⟩
  · exact (contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_cantorCounterexample t).differentiableAt,
        deriv_cantorCounterexample ▸ continuous_cantorVel⟩).contDiffOn
  · intro t ht
    exact intervalIntegral.integral_nonneg ht fun s _ ↦ cantorVel_nonneg s
  · refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact intervalIntegral.integral_nonneg ht fun s _ ↦ cantorVel_nonneg s
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * Real.exp (-1 * t)) (Set.Ioi 1)
        MeasureTheory.volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).const_mul (Real.exp 1)
    refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [div_one, intervalIntegral.integral_const, smul_eq_mul, mul_one, ← Real.exp_neg,
      ← Real.exp_add]
    congr 1
    ring
  · simp only [mul_zero]
    exact integrableOn_zero
  · filter_upwards [ae_eventuallyEq_const_cantorRamp] with t htev
    rw [deriv_cantorCounterexample]
    have hv_ev : cantorVel =ᶠ[nhds t] fun s ↦ Real.exp (-(s - 1)) * cantorRamp t :=
      htev.mono fun s hs ↦ by simp [cantorVel, hs]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - 1))) (-Real.exp (-(t - 1))) t :=
      ((((hasDerivAt_id t).sub_const 1).fun_neg).exp).congr_deriv (by dsimp; ring)
    have hd_vel : HasDerivAt cantorVel (-cantorVel t) t := by
      refine ((hd_exp.mul_const (cantorRamp t)).congr_of_eventuallyEq hv_ev).congr_deriv ?_
      simp [cantorVel]
    refine ⟨hd_vel.differentiableAt, ?_⟩
    rw [hd_vel.deriv]
    linarith
  · intro hint
    let ε : ℝ := Real.exp (-1) / 2
    have hε : 0 < ε := by positivity
    have hlt_top := hint.measure_ge_lt_top hε
    have hsub : Set.Ici (2 : ℝ) ⊆ {t : ℝ | ε ≤ max (deriv cantorCounterexample t) 0} := by
      intro t ht
      rw [Set.mem_ofPred_eq, deriv_cantorCounterexample, max_eq_left (cantorVel_nonneg t)]
      exact cantorVel_ge_of_two_le ht
    have hvol_two :
        (MeasureTheory.volume.restrict (Set.Ici (1 : ℝ))) (Set.Ici (2 : ℝ)) = ⊤ := by
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ici,
        Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr one_le_two), Real.volume_Ici]
    have htop_le : ⊤ ≤
        (MeasureTheory.volume.restrict (Set.Ici (1 : ℝ)))
          {t : ℝ | ε ≤ max (deriv cantorCounterexample t) 0} :=
      hvol_two ▸ MeasureTheory.measure_mono hsub
    exact lt_irrefl ⊤ (htop_le.trans_lt hlt_top)
  · rintro ⟨L, hL⟩
    let ε : ℝ := Real.exp (-1) / 2
    have hε : 0 < ε := by positivity
    have hev : ∀ᶠ t : ℝ in Filter.atTop, cantorCounterexample t < L + 1 :=
      hL.eventually (Iio_mem_nhds (lt_add_one L))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    let B : ℝ := max 0 (L + 1)
    let t : ℝ := max T (2 + B / ε + 1)
    have ht_T : T ≤ t := le_max_left _ _
    have ht_B : 2 + B / ε + 1 ≤ t := le_max_right _ _
    have hB_nn : 0 ≤ B := le_max_left _ _
    have hdiv_nn : 0 ≤ B / ε := div_nonneg hB_nn hε.le
    have ht2 : 2 ≤ t := by linarith
    have hsplit : cantorCounterexample t =
        (∫ s in (1 : ℝ)..2, cantorVel s) + ∫ s in (2 : ℝ)..t, cantorVel s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_cantorVel.intervalIntegrable 1 2)
        (continuous_cantorVel.intervalIntegrable 2 t)).symm
    have hint1 : 0 ≤ ∫ s in (1 : ℝ)..2, cantorVel s :=
      intervalIntegral.integral_nonneg one_le_two fun s _ ↦ cantorVel_nonneg s
    have hint2 : (t - 2) * ε ≤ ∫ s in (2 : ℝ)..t, cantorVel s := by
      have hmono := intervalIntegral.integral_mono_on ht2
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (continuous_cantorVel.intervalIntegrable 2 t) fun s hs ↦ cantorVel_ge_of_two_le hs.1
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hw_lo : (t - 2) * ε ≤ cantorCounterexample t := by linarith
    have hsub_ge : B / ε + 1 ≤ t - 2 := by linarith
    have hmul_ge : (B / ε + 1) * ε ≤ (t - 2) * ε := mul_le_mul_of_nonneg_right hsub_ge hε.le
    have hcalc : (B / ε + 1) * ε = B + ε := by
      rw [add_mul, div_mul_cancel₀ B hε.ne', one_mul]
    have hBL : L + 1 ≤ B := le_max_right _ _
    have hw_lt : cantorCounterexample t < L + 1 := hT t ht_T
    linarith

end AuxiliaryLemmas

end Papers.arxiv_2202_08980
