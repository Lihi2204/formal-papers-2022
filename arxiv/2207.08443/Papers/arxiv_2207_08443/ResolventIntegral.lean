module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.Defs
public import PaperLib.Analysis.Semigroups.ComplexDual
public import PaperLib.MeasureTheory.Function.Lp.Dual

import PaperLib.Analysis.LaplaceTransform.LandauPringsheim
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Module.Dual.Complexification
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Resolvent-to-Integral and Resolvent-to-Sum Estimates via Landau–Pringsheim

This module establishes continuous-time and discrete-time resolvent-to-Cesàro estimates via the
Landau–Pringsheim theorem for individually eventually positive $C_0$-semigroups and bounded
operators on Banach lattice complexifications (`arXiv:2207.08443`), proved under standard Lean
axioms:

1. **Continuous-time resolvent-to-integral estimates**
   (`norm_integral_realOperator_le_of_resolvent_bound`,
   `IsAbelBounded.isCesaroBounded_of_individuallyEventuallyPositive`,
   `IsKreissBounded.isCesaroBounded_of_individuallyEventuallyPositive`,
   `IsAlphaKreissBounded.norm_integral_realOperator_le`).
2. **Shifted uniform integral bounds** (`IsAlphaKreissBounded.exists_expShift_norm_integral_le`)
   for $\alpha$-Kreiss bounded semigroups with $0 \le \alpha < 1$ via Neumann perturbation of the
   generator resolvent across $0$.
3. **Discrete-time resolvent-to-Cesàro estimate**
   (`IsDiscreteKreissBounded.isDiscreteCesaroBounded_of_individuallyEventuallyPositive`).

## Main declarations

- `Papers.arxiv_2207_08443.norm_integral_realOperator_le_of_resolvent_bound`
- `Papers.arxiv_2207_08443.IsAbelBounded.isCesaroBounded_of_individuallyEventuallyPositive`
- `Papers.arxiv_2207_08443.IsKreissBounded.isCesaroBounded_of_individuallyEventuallyPositive`
- `Papers.arxiv_2207_08443.IsAlphaKreissBounded.norm_integral_realOperator_le`
- `Papers.arxiv_2207_08443.IsAlphaKreissBounded.exists_expShift_norm_integral_le`
- `IsDiscreteKreissBounded.isDiscreteCesaroBounded_of_individuallyEventuallyPositive`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
-  (`main.tex:350-379`): `(v) ⇒ (i)` and `(iv) ⇒ (i)` via
  `IsAbelBounded.isCesaroBounded_of_individuallyEventuallyPositive` and
  `IsKreissBounded.isCesaroBounded_of_individuallyEventuallyPositive`.
-  (`main.tex:527-540`): `IsAlphaKreissBounded.norm_integral_realOperator_le`,
  `IsAlphaKreissBounded.exists_expShift_norm_integral_le`.
- Discrete Kreiss-to-Cesàro (`main.tex:543-548`, `688-694`):
  `IsDiscreteKreissBounded.isDiscreteCesaroBounded_of_individuallyEventuallyPositive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Resolvent-to-Integral Growth via Landau–Pringsheim -/

section ResolventToIntegral

private lemma exists_growthBound_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    ∃ (ω M : ℝ), 0 ≤ ω ∧ 0 < M ∧ S.HasGrowthBound ω M := by
  obtain ⟨ω₀, M₀, hb⟩ := S.existsGrowthBound
  exact ⟨max ω₀ 0, max M₀ 1, le_max_right _ _, zero_lt_one.trans_le (le_max_right _ _),
    hb.mono (le_max_left _ _) (le_max_left _ _)⟩

private lemma integrableOn_exp_mul_Ici_of_neg {a : ℝ} (ha : a < 0) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (a * x)) (Set.Ici c) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi ha c)

private lemma differentiable_integral_exp_neg_mul_Ico_complex {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Differentiable ℂ (fun w : ℂ ↦
      ∫ s in Set.Ico (0 : ℝ) t₀, Complex.exp (-w * (s : ℂ)) * g s) := by
  intro z₀
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_bound_of_continuousOn hg.continuousOn
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  let dom : ℝ → ℝ := fun _ ↦ t₀ * Real.exp ((|z₀.re| + 1) * t₀) * B₀
  have hdom_int : IntegrableOn dom (Set.Ico (0 : ℝ) t₀) :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (F' := fun z (s : ℝ) ↦ -(s : ℂ) * Complex.exp (-z * (s : ℂ)) * g s)
    (Eventually.of_forall fun _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
    (((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self))
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
    ?_ hdom_int ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs z hz
    have hgs : ‖g s‖ ≤ B₀ := (hB s (Set.Ico_subset_Icc_self hs)).trans (le_max_left _ _)
    have hz_dist : |z.re| ≤ |z₀.re| + 1 := by
      have h1 : |z.re - z₀.re| ≤ 1 :=
        (Complex.abs_re_le_norm (z - z₀)).trans
          (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le)
      have h2 : |z.re| = |(z.re - z₀.re) + z₀.re| := by ring_nf
      linarith [h2, abs_add_le (z.re - z₀.re) z₀.re]
    have hexp : Real.exp (-z.re * s) ≤ Real.exp ((|z₀.re| + 1) * t₀) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg, abs_of_nonneg hs.1]
      exact mul_le_mul hz_dist hs.2.le hs.1 (by positivity)
    have hre_eq : (-z * (s : ℂ)).re = -z.re * s := by simp
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_exp, hre_eq,
      Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_mul (mul_le_mul hs.2.le hexp (Real.exp_pos _).le ht₀) hgs
      (norm_nonneg _) (by positivity)
  · refine ae_of_all _ fun s z _ ↦ ?_
    have hd : HasDerivAt (fun w : ℂ ↦ -w * (s : ℂ)) (-(s : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (s : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hd.cexp.mul_const (g s))

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    rw [← inv_inv (Real.exp (1 / 2 : ℝ))]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma norm_integral_ofReal_le_of_pos_resolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} (hS : S.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive S)
    (hmem : ∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    {x : E} (hx : 0 ≤ x) :
    ∃ Cx : ℝ, 0 < Cx ∧ ∀ {μ₀ K₀ : ℝ}, 0 < μ₀ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) (μ₀ : ℂ)‖ ≤ K₀ →
      ∀ (t : ℝ), 0 < t → μ₀ * t ≤ 1 →
        ‖∫ s in (0 : ℝ)..t, S.realOperator s (TauCeti.Complexification.ofReal x)‖ ≤
          (Cx + 32 * K₀) * ‖x‖ := by
  let z₀ : TauCeti.Complexification E := TauCeti.Complexification.ofReal x
  obtain ⟨t₀, ht₀⟩ := isIndividuallyEventuallyPositive_iff.mp hpos z₀
    ((BanachLattice.ofReal_mem_nonnegCone_iff).mpr hx)
  obtain ⟨ω, M, _hω, _hM, hb⟩ := exists_growthBound_nonneg S
  have hreal_bound : ∀ (s : ℝ), 0 ≤ s → ‖S.realOperator s z₀‖ ≤ M * Real.exp (ω * s) * ‖x‖ :=
    fun s hs ↦ ((S.realOperator s).le_opNorm z₀).trans <| by
      rw [TauCeti.Complexification.norm_ofReal]
      exact (mul_le_mul_of_nonneg_right (hb.bound s hs) (norm_nonneg x)).trans_eq (by ring)
  let B₀ : ℝ := (t₀ : ℝ) * M * Real.exp (ω * (t₀ : ℝ))
  refine ⟨max 1 (36 * B₀), zero_lt_one.trans_le (le_max_left _ _),
    fun {μ₀ K₀} hμ₀ hres_le t ht_pos hμt ↦ ?_⟩
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hres_le
  have hint_z : IntervalIntegrable (fun s : ℝ ↦ S.realOperator s z₀) volume 0 t :=
    (S.continuous_realOperator_apply z₀).intervalIntegrable 0 t
  have hdual_bound : ∀ (L : TauCeti.Complexification E →L[ℝ] E) (ψ : OrderedDual E),
      0 ≤ ψ → ‖ψ‖ ≤ 1 → (∀ w : TauCeti.Complexification E, ‖L w‖ ≤ ‖w‖) →
      (∀ s : ℝ, (t₀ : ℝ) ≤ s → L (S.realOperator s z₀) = 0 ∨
        L (S.realOperator s z₀) = (S.realOperator s z₀).re) →
      |OrderedDual.ofOrderedDual ψ (∫ s in (0 : ℝ)..t, L (S.realOperator s z₀))| ≤
        (9 * B₀ + 8 * K₀) * ‖x‖ := by
    intro L ψ hψ0 hψ1 hLnorm hLeq
    let g : ℝ → ℝ := fun s ↦ OrderedDual.ofOrderedDual ψ (L (S.realOperator s z₀))
    have hg_cont : Continuous g :=
      (OrderedDual.ofOrderedDual ψ).continuous.comp
        (L.continuous.comp (S.continuous_realOperator_apply z₀))
    have hcomm : OrderedDual.ofOrderedDual ψ (∫ s in (0 : ℝ)..t, L (S.realOperator s z₀)) =
        ∫ s in (0 : ℝ)..t, g s :=
      ((OrderedDual.ofOrderedDual ψ).intervalIntegral_comp_comm
        ((L.continuous.comp (S.continuous_realOperator_apply z₀)).intervalIntegrable 0 t)).symm
    rw [hcomm]
    let g_tail : ℝ → ℝ := fun s ↦ OrderedDual.ofOrderedDual ψ ((S.realOperator s z₀).re)
    have hg_tail_cont : Continuous g_tail :=
      (OrderedDual.ofOrderedDual ψ).continuous.comp <|
        ((TauCeti.Complexification.reCLM E).continuous.comp
          (S.continuous_realOperator_apply z₀)).congr fun _ ↦
          TauCeti.Complexification.reCLM_apply _
    have hg_tail_nn : ∀ᵐ s ∂(volume.restrict (Set.Ici (t₀ : ℝ))), 0 ≤ g_tail s := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      have hs0 : 0 ≤ s := t₀.coe_nonneg.trans hs
      have hs_nn : S.realOperator s z₀ ∈ BanachLattice.nonnegCone E := by
        rw [S.realOperator_def]
        exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le hs0).mpr hs)
      exact hψ0 _ (BanachLattice.mem_nonnegCone_iff.mp hs_nn).2
    let φ_real : StrongDual ℝ E := OrderedDual.ofOrderedDual ψ
    let Φ : StrongDual ℂ (TauCeti.Complexification E) :=
      TauCeti.Complexification.strongDualEquiv E (TauCeti.Complexification.ofReal φ_real)
    have hΦ_norm : ‖Φ‖ ≤ 2 := by
      have h1 := TauCeti.Complexification.norm_strongDualEquiv_apply_le E
        (TauCeti.Complexification.ofReal φ_real)
      rw [TauCeti.Complexification.norm_ofReal, OrderedDual.norm_ofOrderedDual] at h1
      linarith
    let F : ℂ → ℂ := fun w ↦ Φ (LinearPMap.resolvent (S.complexGenerator hS) w z₀)
    have hF_anal : AnalyticOnNhd ℂ F (LinearPMap.resolventSet (S.complexGenerator hS)) := by
      let L_eval : (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) →L[ℂ] ℂ :=
        Φ.comp (ContinuousLinearMap.apply ℂ (TauCeti.Complexification E) z₀)
      exact fun w hw ↦ (L_eval.analyticAt _).comp
        (LinearPMap.analyticOnNhd_resolvent (S.complexGenerator hS) w hw)
    have hconv : ∀ lam : ℝ, max ω 0 < lam →
        IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * g_tail s) (Set.Ici (t₀ : ℝ)) := by
      intro lam hlam
      have hlam_gt : ω < lam := (le_max_left ω 0).trans_lt hlam
      have hint_exp : IntegrableOn (fun s : ℝ ↦ (M * ‖x‖) * Real.exp (-(lam - ω) * s))
          (Set.Ici (t₀ : ℝ)) :=
        (integrableOn_exp_mul_Ici_of_neg (by linarith) (t₀ : ℝ)).const_mul _
      refine hint_exp.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        hg_tail_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hgt : |g_tail s| ≤ M * Real.exp (ω * s) * ‖x‖ :=
        ((OrderedDual.ofOrderedDual ψ).le_opNorm _).trans <|
          (mul_le_mul hψ1 (TauCeti.Complexification.norm_re_le _) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact hreal_bound s (t₀.coe_nonneg.trans hs))
      calc Real.exp (-lam * s) * |g_tail s|
          ≤ Real.exp (-lam * s) * (M * Real.exp (ω * s) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
        _ = (M * ‖x‖) * Real.exp (-(lam - ω) * s) := by
            calc Real.exp (-lam * s) * (M * Real.exp (ω * s) * ‖x‖)
                = (M * ‖x‖) * (Real.exp (-lam * s) * Real.exp (ω * s)) := by ring
              _ = (M * ‖x‖) * Real.exp (-(lam - ω) * s) := by rw [← Real.exp_add]; congr 2; ring
    let Φ_orbit : ℝ → ℂ := fun s ↦ Φ (S.realOperator s z₀)
    have hΦ_orbit_cont : Continuous Φ_orbit :=
      Φ.continuous.comp (S.continuous_realOperator_apply z₀)
    let F_shifted : ℂ → ℂ := fun w ↦
      F w - ∫ s in Set.Ico (0 : ℝ) (t₀ : ℝ), Complex.exp (-w * (s : ℂ)) * Φ_orbit s
    have hF_shifted_anal :
        AnalyticOnNhd ℂ F_shifted (LinearPMap.resolventSet (S.complexGenerator hS)) := fun w hw ↦
      (hF_anal w hw).sub <| (differentiable_integral_exp_neg_mul_Ico_complex t₀.coe_nonneg
        hΦ_orbit_cont).differentiableOn.analyticOnNhd isOpen_univ w trivial
    have heq_shifted : ∀ lam : ℝ, max ω 0 < lam →
        ((∫ s in Set.Ici (t₀ : ℝ), Real.exp (-lam * s) * g_tail s : ℝ) : ℂ) = F_shifted lam := by
      intro lam hlam
      have hlam_gt : ω < lam := (le_max_left ω 0).trans_lt hlam
      have hres := S.resolvent_complexGenerator_apply hS hb (lambda := (lam : ℂ))
        (by simpa using hlam_gt) z₀
      have hint_ioi : IntegrableOn
          (fun s : ℝ ↦ Complex.exp (-((lam : ℂ) * (s : ℂ))) • S.realOperator s z₀)
          (Set.Ioi (0 : ℝ)) := by
        have hint_norm : IntegrableOn (fun s : ℝ ↦ (M * ‖x‖) * Real.exp (-(lam - ω) * s))
            (Set.Ioi (0 : ℝ)) :=
          ((integrableOn_exp_mul_Ici_of_neg (by linarith) (0 : ℝ)).mono_set
            Set.Ioi_subset_Ici_self).const_mul _
        have hcexp_cont : Continuous (fun s : ℝ ↦ Complex.exp (-((lam : ℂ) * (s : ℂ)))) :=
          Complex.continuous_exp.comp
            (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal))
        refine hint_norm.mono' (hcexp_cont.aestronglyMeasurable.smul
          (S.continuous_realOperator_apply z₀).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [norm_smul, Complex.norm_exp, show (-((lam : ℂ) * (s : ℂ))).re = -lam * s by simp]
        calc Real.exp (-lam * s) * ‖S.realOperator s z₀‖
            ≤ Real.exp (-lam * s) * (M * Real.exp (ω * s) * ‖x‖) :=
              mul_le_mul_of_nonneg_left (hreal_bound s hs.le) (Real.exp_pos _).le
          _ = (M * ‖x‖) * Real.exp (-(lam - ω) * s) := by
              calc Real.exp (-lam * s) * (M * Real.exp (ω * s) * ‖x‖)
                  = (M * ‖x‖) * (Real.exp (-lam * s) * Real.exp (ω * s)) := by ring
                _ = (M * ‖x‖) * Real.exp (-(lam - ω) * s) := by rw [← Real.exp_add]; congr 2; ring
      have hΦ_int : F (lam : ℂ) =
          ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(lam : ℂ) * (s : ℂ)) * Φ_orbit s := by
        dsimp [F]; rw [hres, ← Φ.integral_comp_comm hint_ioi]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          dsimp [Φ_orbit]; rw [map_smul, smul_eq_mul, neg_mul]
      have hint_ici0 : IntegrableOn
          (fun s : ℝ ↦ Complex.exp (-(lam : ℂ) * (s : ℂ)) * Φ_orbit s) (Set.Ici (0 : ℝ)) := by
        refine ((integrableOn_exp_mul_Ici_of_neg (by linarith : -(lam - ω) < 0) (0 : ℝ)).const_mul
          (2 * M * ‖x‖)).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            hΦ_orbit_cont.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        rw [norm_mul, Complex.norm_exp, show (-(lam : ℂ) * (s : ℂ)).re = -lam * s by simp]
        calc Real.exp (-lam * s) * ‖Φ_orbit s‖
            ≤ Real.exp (-lam * s) * (2 * (M * Real.exp (ω * s) * ‖x‖)) :=
              mul_le_mul_of_nonneg_left ((Φ.le_opNorm _).trans
                (mul_le_mul hΦ_norm (hreal_bound s hs) (norm_nonneg _) zero_le_two))
                (Real.exp_pos _).le
          _ = (2 * M * ‖x‖) * Real.exp (-(lam - ω) * s) := by
              calc Real.exp (-lam * s) * (2 * (M * Real.exp (ω * s) * ‖x‖))
                  = (2 * M * ‖x‖) * (Real.exp (-lam * s) * Real.exp (ω * s)) := by ring
                _ = (2 * M * ‖x‖) * Real.exp (-(lam - ω) * s) := by
                    rw [← Real.exp_add]; congr 2; ring
      have hdisj : Disjoint (Set.Ico (0 : ℝ) (t₀ : ℝ)) (Set.Ici (t₀ : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
      have hsplit0 : F (lam : ℂ) =
          (∫ s in Set.Ico (0 : ℝ) (t₀ : ℝ), Complex.exp (-(lam : ℂ) * (s : ℂ)) * Φ_orbit s) +
            (∫ s in Set.Ici (t₀ : ℝ), Complex.exp (-(lam : ℂ) * (s : ℂ)) * (g_tail s : ℂ)) := by
        rw [hΦ_int, ← integral_Ici_eq_integral_Ioi, ← Set.Ico_union_Ici_eq_Ici t₀.coe_nonneg,
          setIntegral_union hdisj measurableSet_Ici (hint_ici0.mono_set Set.Ico_subset_Ici_self)
            (hint_ici0.mono_set (Set.Ici_subset_Ici.mpr t₀.coe_nonneg))]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
        have hs0 : 0 ≤ s := t₀.coe_nonneg.trans hs
        have hs_nn : S.realOperator s z₀ ∈ BanachLattice.nonnegCone E := by
          rw [S.realOperator_def]; exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le hs0).mpr hs)
        simp [Φ_orbit, Φ, TauCeti.Complexification.strongDualEquiv_apply, φ_real, g_tail,
          (BanachLattice.mem_nonnegCone_iff.mp hs_nn).1]
      have hcast_ici : ((∫ s in Set.Ici (t₀ : ℝ), Real.exp (-lam * s) * g_tail s : ℝ) : ℂ) =
          ∫ s in Set.Ici (t₀ : ℝ), Complex.exp (-(lam : ℂ) * (s : ℂ)) * (g_tail s : ℂ) := by
        calc ((∫ s in Set.Ici (t₀ : ℝ), Real.exp (-lam * s) * g_tail s : ℝ) : ℂ)
            = ∫ s in Set.Ici (t₀ : ℝ), Complex.ofRealCLM (Real.exp (-lam * s) * g_tail s) :=
              (Complex.ofRealCLM.integral_comp_comm (hconv lam hlam)).symm
          _ = ∫ s in Set.Ici (t₀ : ℝ), Complex.exp (-(lam : ℂ) * (s : ℂ)) * (g_tail s : ℂ) :=
              setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by
                simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp,
                  Complex.ofReal_neg]
      rw [hcast_ici]; dsimp [F_shifted]; rw [hsplit0]; ring
    obtain ⟨hμ_int, hμ_eq⟩ := LaplaceTransform.integrableOn_exp_neg_mul_of_analyticOnNhd
      hg_tail_cont.aestronglyMeasurable hg_tail_nn
      (LinearPMap.isOpen_resolventSet (S.complexGenerator hS)) hmem
      hF_shifted_anal hconv heq_shifted (μ := μ₀) hμ₀
    have hF_bound : (F (μ₀ : ℂ)).re ≤ 2 * K₀ * ‖x‖ := by
      have hz₀_norm : ‖z₀‖ = ‖x‖ := TauCeti.Complexification.norm_ofReal x
      calc (F (μ₀ : ℂ)).re ≤ ‖F (μ₀ : ℂ)‖ := Complex.re_le_norm _
        _ ≤ ‖Φ‖ * (‖LinearPMap.resolvent (S.complexGenerator hS) (μ₀ : ℂ)‖ * ‖z₀‖) :=
            (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _))
        _ ≤ 2 * (K₀ * ‖x‖) := by
            rw [hz₀_norm]
            exact mul_le_mul hΦ_norm (mul_le_mul_of_nonneg_right hres_le (norm_nonneg x))
              (by positivity) zero_le_two
        _ = 2 * K₀ * ‖x‖ := by ring
    have hico_bound : |((∫ s in Set.Ico (0 : ℝ) (t₀ : ℝ),
        Complex.exp (-(μ₀ : ℂ) * (s : ℂ)) * Φ_orbit s)).re| ≤ 2 * B₀ * ‖x‖ := by
      calc |((∫ s in Set.Ico (0 : ℝ) (t₀ : ℝ),
              Complex.exp (-(μ₀ : ℂ) * (s : ℂ)) * Φ_orbit s)).re|
          ≤ ∫ s in Set.Ico (0 : ℝ) (t₀ : ℝ),
              ‖Complex.exp (-(μ₀ : ℂ) * (s : ℂ)) * Φ_orbit s‖ :=
            (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
        _ ≤ ∫ _ in Set.Ico (0 : ℝ) (t₀ : ℝ), 2 * (M * Real.exp (ω * (t₀ : ℝ)) * ‖x‖) := by
            refine setIntegral_mono_on
              (((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self).norm)
              (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun s hs ↦ ?_
            rw [norm_mul, Complex.norm_exp]
            have hexp1 : Real.exp (-(μ₀ : ℂ) * (s : ℂ)).re ≤ 1 := by
              rw [show (-(μ₀ : ℂ) * (s : ℂ)).re = -(μ₀ * s) by simp]
              exact Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (mul_nonneg hμ₀.le hs.1))
            have hΦs_le : ‖Φ_orbit s‖ ≤ 2 * (M * Real.exp (ω * (t₀ : ℝ)) * ‖x‖) :=
              ((Φ.le_opNorm _).trans (mul_le_mul hΦ_norm (hreal_bound s hs.1) (norm_nonneg _)
                zero_le_two)).trans (by gcongr; exact hs.2.le)
            exact (mul_le_mul hexp1 hΦs_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = 2 * B₀ * ‖x‖ := by
            rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
              ENNReal.toReal_ofReal t₀.coe_nonneg, smul_eq_mul]; dsimp [B₀]; ring
    have htail_int_le : ∫ s in Set.Ici (t₀ : ℝ), Real.exp (-μ₀ * s) * g_tail s ≤
        (2 * B₀ + 2 * K₀) * ‖x‖ := by
      have hre_eq := congrArg Complex.re hμ_eq
      simp only [Complex.ofReal_re, F_shifted, Complex.sub_re] at hre_eq
      rw [hre_eq]
      linarith [hF_bound, hico_bound, neg_le_abs ((∫ s in Set.Ico (0 : ℝ) (t₀ : ℝ),
        Complex.exp (-(μ₀ : ℂ) * (s : ℂ)) * Φ_orbit s)).re]
    let m₀ : ℝ := min t (t₀ : ℝ)
    have hm₀_nonneg : 0 ≤ m₀ := le_min ht_pos.le t₀.coe_nonneg
    have hsplit_t : ∫ s in (0 : ℝ)..t, g s =
        (∫ s in (0 : ℝ)..m₀, g s) + (∫ s in m₀..t, g s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 m₀) (hg_cont.intervalIntegrable m₀ t)).symm
    have hpart1 : |∫ s in (0 : ℝ)..m₀, g s| ≤ B₀ * ‖x‖ := by
      calc |∫ s in (0 : ℝ)..m₀, g s|
          ≤ ∫ s in (0 : ℝ)..m₀, |g s| := intervalIntegral.abs_integral_le_integral_abs hm₀_nonneg
        _ ≤ ∫ _ in (0 : ℝ)..m₀, M * Real.exp (ω * (t₀ : ℝ)) * ‖x‖ := by
            refine intervalIntegral.integral_mono_on hm₀_nonneg
              (hg_cont.abs.intervalIntegrable 0 m₀) intervalIntegrable_const fun s hs ↦ ?_
            exact (((OrderedDual.ofOrderedDual ψ).le_opNorm _).trans
              (mul_le_mul hψ1 (hLnorm _) (norm_nonneg _) zero_le_one)).trans <| by
                rw [one_mul]; exact (hreal_bound s hs.1).trans (by
                  gcongr; exact hs.2.trans (min_le_right t (t₀ : ℝ)))
        _ = m₀ * (M * Real.exp (ω * (t₀ : ℝ)) * ‖x‖) := by simp; ring
        _ ≤ (t₀ : ℝ) * (M * Real.exp (ω * (t₀ : ℝ)) * ‖x‖) := by
            gcongr; exact min_le_right t (t₀ : ℝ)
        _ = B₀ * ‖x‖ := by dsimp [B₀]; ring
    have hpart2 : |∫ s in m₀..t, g s| ≤ 4 * ((2 * B₀ + 2 * K₀) * ‖x‖) := by
      rcases le_or_gt t (t₀ : ℝ) with hle | hlt
      · rw [show m₀ = t from min_eq_left hle, intervalIntegral.integral_same, abs_zero]; positivity
      · rw [show m₀ = (t₀ : ℝ) from min_eq_right hlt.le]
        have hg_nn_on : ∀ s ∈ Set.Icc (t₀ : ℝ) t, 0 ≤ g s ∧ g s ≤ g_tail s := fun s hs ↦ by
          have hs0 : 0 ≤ s := t₀.coe_nonneg.trans hs.1
          have hs_cone : S.realOperator s z₀ ∈ BanachLattice.nonnegCone E := by
            rw [S.realOperator_def]
            exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le hs0).mpr hs.1)
          have hs_nn := BanachLattice.mem_nonnegCone_iff.mp hs_cone
          rcases hLeq s hs.1 with h0 | hre
          · have hgs0 : g s = 0 := by simp [g, h0]
            exact ⟨hgs0.ge, hgs0.le.trans (hψ0 _ hs_nn.2)⟩
          · have hgs_eq : g s = g_tail s := by simp [g, g_tail, hre]
            exact ⟨hgs_eq ▸ hψ0 _ hs_nn.2, hgs_eq.le⟩
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hlt.le fun s hs ↦ (hg_nn_on s hs).1)]
        calc ∫ s in (t₀ : ℝ)..t, g s
            ≤ ∫ s in (t₀ : ℝ)..t, Real.exp 1 * (Real.exp (-μ₀ * s) * g_tail s) := by
              refine intervalIntegral.integral_mono_on hlt.le (hg_cont.intervalIntegrable _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
              have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-μ₀ * s) := by
                rw [← Real.exp_add]; refine Real.one_le_exp ?_
                have : μ₀ * s ≤ 1 := (mul_le_mul_of_nonneg_left hs.2 hμ₀.le).trans hμt
                linarith
              calc g s ≤ g_tail s := (hg_nn_on s hs).2
                _ ≤ (Real.exp 1 * Real.exp (-μ₀ * s)) * g_tail s :=
                    le_mul_of_one_le_left ((hg_nn_on s hs).1.trans (hg_nn_on s hs).2) hexp_ge
                _ = Real.exp 1 * (Real.exp (-μ₀ * s) * g_tail s) := by ring
          _ = Real.exp 1 * ∫ s in (t₀ : ℝ)..t, Real.exp (-μ₀ * s) * g_tail s :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ Real.exp 1 * ∫ s in Set.Ici (t₀ : ℝ), Real.exp (-μ₀ * s) * g_tail s := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              rw [intervalIntegral.integral_of_le hlt.le]
              refine setIntegral_mono_set hμ_int ?_ (ae_of_all _ fun _ hs ↦ hs.1.le)
              filter_upwards [hg_tail_nn] with s hs; exact mul_nonneg (Real.exp_pos _).le hs
          _ ≤ 4 * ((2 * B₀ + 2 * K₀) * ‖x‖) :=
              (mul_le_mul exp_one_le_four htail_int_le
                (setIntegral_nonneg_of_ae_restrict (by
                  filter_upwards [hg_tail_nn] with s hs; exact mul_nonneg (Real.exp_pos _).le hs))
                (by positivity))
    calc |∫ s in (0 : ℝ)..t, g s|
        ≤ |∫ s in (0 : ℝ)..m₀, g s| + |∫ s in m₀..t, g s| := by rw [hsplit_t]; exact abs_add_le _ _
      _ ≤ B₀ * ‖x‖ + 4 * ((2 * B₀ + 2 * K₀) * ‖x‖) := add_le_add hpart1 hpart2
      _ = (9 * B₀ + 8 * K₀) * ‖x‖ := by ring
  have hnorm_re : ‖(∫ s in (0 : ℝ)..t, S.realOperator s z₀).re‖ ≤
      2 * ((9 * B₀ + 8 * K₀) * ‖x‖) := by
    rw [← TauCeti.Complexification.reCLM_apply,
      ← (TauCeti.Complexification.reCLM E).intervalIntegral_comp_comm hint_z]
    refine BanachLattice.norm_le_two_mul_of_forall_nonneg_orderedDual_le fun ψ hψ0 hψ1 ↦ ?_
    exact hdual_bound (TauCeti.Complexification.reCLM E) ψ hψ0 hψ1
      (fun w ↦ by
        rw [TauCeti.Complexification.reCLM_apply]
        exact TauCeti.Complexification.norm_re_le w)
      (fun _ _ ↦ Or.inr (TauCeti.Complexification.reCLM_apply _))
  have hnorm_im : ‖(∫ s in (0 : ℝ)..t, S.realOperator s z₀).im‖ ≤
      2 * ((9 * B₀ + 8 * K₀) * ‖x‖) := by
    rw [← TauCeti.Complexification.imCLM_apply,
      ← (TauCeti.Complexification.imCLM E).intervalIntegral_comp_comm hint_z]
    refine BanachLattice.norm_le_two_mul_of_forall_nonneg_orderedDual_le fun ψ hψ0 hψ1 ↦ ?_
    refine hdual_bound (TauCeti.Complexification.imCLM E) ψ hψ0 hψ1
      (fun w ↦ by
        rw [TauCeti.Complexification.imCLM_apply]
        exact TauCeti.Complexification.norm_im_le w) fun s hs ↦ ?_
    left
    have hs0 : 0 ≤ s := t₀.coe_nonneg.trans hs
    have hs_nn : S.realOperator s z₀ ∈ BanachLattice.nonnegCone E := by
      rw [S.realOperator_def]; exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le hs0).mpr hs)
    rw [TauCeti.Complexification.imCLM_apply]
    exact (BanachLattice.mem_nonnegCone_iff.mp hs_nn).1
  calc ‖∫ s in (0 : ℝ)..t, S.realOperator s z₀‖
      ≤ ‖(∫ s in (0 : ℝ)..t, S.realOperator s z₀).re‖ +
          ‖(∫ s in (0 : ℝ)..t, S.realOperator s z₀).im‖ :=
        TauCeti.Complexification.norm_le_norm_re_add_norm_im _
    _ ≤ (36 * B₀ + 32 * K₀) * ‖x‖ := by linarith
    _ ≤ (max 1 (36 * B₀) + 32 * K₀) * ‖x‖ := by
        gcongr; exact le_max_right _ _

private lemma banach_steinhaus_integral_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} (hS : S.IsComplexLinear)
    {φ : ℝ → ℝ} (hφ : ∀ t : ℝ, 1 ≤ t → 0 < φ t)
    (hcone : ∀ {x : E}, 0 ≤ x → ∃ Cx : ℝ, 0 < Cx ∧ ∀ (t : ℝ), 1 ≤ t →
      ‖∫ s in (0 : ℝ)..t, S.realOperator s (TauCeti.Complexification.ofReal x)‖ ≤
        Cx * φ t * ‖x‖) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (z : TauCeti.Complexification E) (t : ℝ), 1 ≤ t →
      ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖ ≤ C' * φ t * ‖z‖ := by
  obtain ⟨ω, M, hω, _hM, hb⟩ := exists_growthBound_nonneg S
  let I_idx := {t : ℝ // 1 ≤ t}
  let intOp : I_idx → (TauCeti.Complexification E →L[ℝ] TauCeti.Complexification E) := fun t ↦
    LinearMap.mkContinuous
      { toFun := fun z ↦ ∫ s in (0 : ℝ)..t.1, S.realOperator s z ∂volume
        map_add' := fun z w ↦ by
          have hint_z := (S.continuous_realOperator_apply z).intervalIntegrable (μ := volume) 0 t.1
          have hint_w := (S.continuous_realOperator_apply w).intervalIntegrable (μ := volume) 0 t.1
          rw [show (fun s : ℝ ↦ S.realOperator s (z + w)) =
              fun s : ℝ ↦ S.realOperator s z + S.realOperator s w from
              funext fun s ↦ (S.realOperator s).map_add z w,
            intervalIntegral.integral_add hint_z hint_w]
        map_smul' := fun c z ↦ by
          rw [show (fun s : ℝ ↦ S.realOperator s (c • z)) =
              fun s : ℝ ↦ c • S.realOperator s z from
              funext fun s ↦ (S.realOperator s).map_smul c z,
            intervalIntegral.integral_smul, RingHom.id_apply] }
      (t.1 * M * Real.exp (ω * t.1)) fun z ↦ by
        have ht0 : 0 ≤ t.1 := zero_le_one.trans t.2
        change ‖∫ s in (0 : ℝ)..t.1, S.realOperator s z‖ ≤ _
        calc ‖∫ s in (0 : ℝ)..t.1, S.realOperator s z‖
            ≤ ∫ s in (0 : ℝ)..t.1, ‖S.realOperator s z‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht0
          _ ≤ ∫ _ in (0 : ℝ)..t.1, M * Real.exp (ω * t.1) * ‖z‖ := by
              refine intervalIntegral.integral_mono_on ht0
                ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 t.1)
                intervalIntegrable_const fun s hs ↦ ?_
              calc ‖S.realOperator s z‖ ≤ ‖S.realOperator s‖ * ‖z‖ := (S.realOperator s).le_opNorm z
                _ ≤ (M * Real.exp (ω * s)) * ‖z‖ :=
                    mul_le_mul_of_nonneg_right (hb.bound s hs.1) (norm_nonneg z)
                _ ≤ M * Real.exp (ω * t.1) * ‖z‖ := by gcongr; exact hs.2
          _ = t.1 * M * Real.exp (ω * t.1) * ‖z‖ := by simp; ring
  have intOp_apply : ∀ (t : I_idx) (z : TauCeti.Complexification E),
      intOp t z = ∫ s in (0 : ℝ)..t.1, S.realOperator s z := fun _ _ ↦ rfl
  let F_op : I_idx → (TauCeti.Complexification E →L[ℝ] TauCeti.Complexification E) :=
    fun t ↦ (φ t.1)⁻¹ • intOp t
  have hF_apply : ∀ (t : I_idx) (z : TauCeti.Complexification E),
      F_op t z = (φ t.1)⁻¹ • ∫ s in (0 : ℝ)..t.1, S.realOperator s z := fun t z ↦ by
    change ((φ t.1)⁻¹ • intOp t) z = _
    rw [FunLike.coe_smul, Pi.smul_apply, intOp_apply]
  have hpoint : ∀ z : TauCeti.Complexification E, ∃ Mz : ℝ, ∀ t : I_idx, ‖F_op t z‖ ≤ Mz := by
    intro z
    obtain ⟨a, b, c, d, ha, hb_nn, hc, hd, hz_eq⟩ := BanachLattice.nonnegCone_spans z
    obtain ⟨Ca, _, hba⟩ := hcone ha
    obtain ⟨Cb, _, hbb⟩ := hcone hb_nn
    obtain ⟨Cc, _, hbc⟩ := hcone hc
    obtain ⟨Cd, _, hbd⟩ := hcone hd
    refine ⟨Ca * ‖a‖ + Cb * ‖b‖ + Cc * ‖c‖ + Cd * ‖d‖, fun t ↦ ?_⟩
    have ht_pos : 0 < φ t.1 := hφ t.1 t.2
    rw [hF_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
      inv_mul_le_iff₀ ht_pos]
    have hint_of : ∀ y : E, IntervalIntegrable
        (fun s : ℝ ↦ S.realOperator s (TauCeti.Complexification.ofReal y)) volume 0 t.1 :=
      fun _ ↦ (S.continuous_realOperator_apply _).intervalIntegrable 0 t.1
    have hcont_I : Continuous (fun s : ℝ ↦ Complex.I •
        (S.realOperator s (TauCeti.Complexification.ofReal c) -
         S.realOperator s (TauCeti.Complexification.ofReal d))) :=
      Continuous.const_smul ((S.continuous_realOperator_apply _).sub
        (S.continuous_realOperator_apply _)) Complex.I
    have hsplit_int : ∫ s in (0 : ℝ)..t.1, S.realOperator s z =
        ((∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal a)) -
         (∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal b))) +
        Complex.I •
          ((∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal c)) -
           (∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal d))) := by
      have hcongr : (fun s : ℝ ↦ S.realOperator s z) = fun s : ℝ ↦
          (S.realOperator s (TauCeti.Complexification.ofReal a) -
           S.realOperator s (TauCeti.Complexification.ofReal b)) +
          Complex.I • (S.realOperator s (TauCeti.Complexification.ofReal c) -
           S.realOperator s (TauCeti.Complexification.ofReal d)) := funext fun s ↦ by
        conv_lhs => rw [hz_eq]
        rw [(S.realOperator s).map_add, (S.realOperator s).map_sub,
          hS.realOperator_map_smul s Complex.I, (S.realOperator s).map_sub]
      rw [hcongr, intervalIntegral.integral_add ((hint_of a).sub (hint_of b))
        (hcont_I.intervalIntegrable 0 t.1),
        intervalIntegral.integral_sub (hint_of a) (hint_of b), intervalIntegral.integral_smul,
        intervalIntegral.integral_sub (hint_of c) (hint_of d)]
    rw [hsplit_int]
    calc ‖((∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal a)) -
            (∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal b))) +
           Complex.I •
             ((∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal c)) -
              (∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal d)))‖
        ≤ (‖∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal a)‖ +
           ‖∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal b)‖) +
          (‖∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal c)‖ +
           ‖∫ s in (0 : ℝ)..t.1, S.realOperator s (TauCeti.Complexification.ofReal d)‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_smul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
      _ ≤ (Ca * φ t.1 * ‖a‖ + Cb * φ t.1 * ‖b‖) +
          (Cc * φ t.1 * ‖c‖ + Cd * φ t.1 * ‖d‖) :=
          add_le_add (add_le_add (hba t.1 t.2) (hbb t.1 t.2))
            (add_le_add (hbc t.1 t.2) (hbd t.1 t.2))
      _ = φ t.1 * (Ca * ‖a‖ + Cb * ‖b‖ + Cc * ‖c‖ + Cd * ‖d‖) := by ring
  obtain ⟨K, hK⟩ := banach_steinhaus hpoint
  refine ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), fun z t ht1 ↦ ?_⟩
  have ht_pos : 0 < φ t := hφ t ht1
  have happly : ‖F_op ⟨t, ht1⟩ z‖ ≤ max K 1 * ‖z‖ :=
    (ContinuousLinearMap.le_opNorm _ z).trans
      (mul_le_mul_of_nonneg_right ((hK ⟨t, ht1⟩).trans (le_max_left K 1)) (norm_nonneg z))
  rw [hF_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
    inv_mul_le_iff₀ ht_pos] at happly
  exact happly.trans_eq (by ring)

/-- **Resolvent-to-integral growth on Banach lattice complexifications**: if $S$ is an
individually eventually positive complex-linear $C_0$-semigroup on `TauCeti.Complexification E`
whose complex generator $B$ has $(0, \infty) \subseteq \rho(B)$ and
$\|R(\mu, B)\| \le C (\mu^{-\alpha} + 1)$ for all $\mu > 0$ ($\alpha \ge 0$), then
$\left\|\int_0^t S_s z\,\mathrm{d}s\right\| \le C' t^{\max\{\alpha, 1\}} \|z\|$ for all
$t \ge 1$ and $z \in E_{\mathbb{C}}$. -/
theorem norm_integral_realOperator_le_of_resolvent_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} (hS : S.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive S) {α C : ℝ} (_hα : 0 ≤ α) (hC : 0 < C)
    (hmem : ∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ μ : ℝ, 0 < μ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ C * (1 / μ ^ α + 1)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (z : TauCeti.Complexification E) (t : ℝ), 1 ≤ t →
      ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖ ≤ C' * t ^ max α 1 * ‖z‖ := by
  refine banach_steinhaus_integral_scale hS
    (fun t ht1 ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le ht1) _) fun {x} hx ↦ ?_
  obtain ⟨Cx, hCx, hpos_res⟩ := norm_integral_ofReal_le_of_pos_resolvent hS hpos hmem hx
  refine ⟨Cx + 64 * C, by positivity, fun t ht1 ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have ht_pow_ge1 : 1 ≤ t ^ max α 1 := Real.one_le_rpow ht1 (zero_le_one.trans (le_max_right α 1))
  have htα_le : t ^ α ≤ t ^ max α 1 := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left α 1)
  have hres_t : ‖LinearPMap.resolvent (S.complexGenerator hS) ((t⁻¹ : ℝ) : ℂ)‖ ≤
      C * (t ^ α + 1) := by
    have h := hbound t⁻¹ (inv_pos.mpr ht_pos)
    rwa [Real.inv_rpow ht_pos.le, one_div, inv_inv] at h
  have h := hpos_res (inv_pos.mpr ht_pos) hres_t t ht_pos (inv_mul_cancel₀ ht_pos.ne').le
  calc ‖∫ s in (0 : ℝ)..t, S.realOperator s (TauCeti.Complexification.ofReal x)‖
      ≤ (Cx + 32 * (C * (t ^ α + 1))) * ‖x‖ := h
    _ ≤ (Cx + 64 * C) * t ^ max α 1 * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        have h1 : Cx ≤ Cx * t ^ max α 1 := le_mul_of_one_le_right hCx.le ht_pow_ge1
        have h2 : t ^ α + 1 ≤ 2 * t ^ max α 1 := by linarith
        nlinarith [hC]

private lemma norm_integral_le_of_lt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hω : 0 ≤ ω) (hM : 0 < M)
    (hb : S.HasGrowthBound ω M) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (z : X) :
    ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖ ≤ t * (M * Real.exp ω * ‖z‖) := by
  calc ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖
      ≤ ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ _ in (0 : ℝ)..t, M * Real.exp ω * ‖z‖ := by
        refine intervalIntegral.integral_mono_on ht.le
          ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 t)
          intervalIntegrable_const fun s hs ↦ ?_
        calc ‖S.realOperator s z‖ ≤ ‖S.realOperator s‖ * ‖z‖ := (S.realOperator s).le_opNorm z
          _ ≤ (M * Real.exp (ω * s)) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (hb.bound s hs.1) (norm_nonneg z)
          _ ≤ M * Real.exp ω * ‖z‖ := by gcongr; nlinarith [hs.2, ht1]
    _ = t * (M * Real.exp ω * ‖z‖) := by simp; ring

/-- Every Abel-bounded individually eventually positive $C_0$-semigroup on a Banach lattice
complexification is Cesàro bounded (`Proposition 2.6`, `(v) ⇒ (i)`, of `arXiv:2207.08443`). -/
theorem IsAbelBounded.isCesaroBounded_of_individuallyEventuallyPositive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} {hS : S.IsComplexLinear}
    (habel : IsAbelBounded S hS) (hpos : IsIndividuallyEventuallyPositive S) :
    IsCesaroBounded S := by
  rcases isAbelBounded_iff.mp habel with ⟨C, hC, hmem, hbound⟩
  obtain ⟨C₁, hC₁, hlarge⟩ := norm_integral_realOperator_le_of_resolvent_bound hS hpos
    (α := 1) (C := C) zero_le_one hC hmem fun μ hμ ↦ (hbound μ hμ).trans <| by
      rw [Real.rpow_one]; linarith [div_pos hC hμ, show C / μ = C * (1 / μ) by ring]
  obtain ⟨ω, M, hω, hM, hb⟩ := exists_growthBound_nonneg S
  let C₀ : ℝ := max C₁ (M * Real.exp ω)
  rw [isCesaroBounded_iff_norm_integral_le]
  refine ⟨C₀, hC₁.trans_le (le_max_left _ _), fun t ht z ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht_lt1
  · have h := hlarge z t ht1
    rw [max_self, Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le) (norm_nonneg z))
  · calc ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖
        ≤ t * (M * Real.exp ω * ‖z‖) := norm_integral_le_of_lt_one hω hM hb ht ht_lt1 z
      _ = (M * Real.exp ω) * t * ‖z‖ := by ring
      _ ≤ C₀ * t * ‖z‖ := by gcongr; exact le_max_right _ _

/-- Every Kreiss-bounded individually eventually positive $C_0$-semigroup on a Banach lattice
complexification is Cesàro bounded (`Proposition 2.6`, `(iv) ⇒ (i)`, of `arXiv:2207.08443`). -/
theorem IsKreissBounded.isCesaroBounded_of_individuallyEventuallyPositive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} {hS : S.IsComplexLinear}
    (hkreiss : IsKreissBounded S hS) (hpos : IsIndividuallyEventuallyPositive S) :
    IsCesaroBounded S :=
  hkreiss.isAbelBounded.isCesaroBounded_of_individuallyEventuallyPositive hpos

/-- For an $\alpha$-Kreiss bounded ($\alpha \ge 0$) individually eventually positive
$C_0$-semigroup on a Banach lattice complexification,
$\left\|\int_0^t S_s z\,\mathrm{d}s\right\| \le C' t^{\max\{\alpha, 1\}} \|z\|$ for all $t \ge 1$.
-/
theorem IsAlphaKreissBounded.norm_integral_realOperator_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    {α : ℝ} (hα : 0 ≤ α) {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    {hS : S.IsComplexLinear} (hkreiss : IsAlphaKreissBounded α S hS)
    (hpos : IsIndividuallyEventuallyPositive S) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (z : TauCeti.Complexification E) (t : ℝ), 1 ≤ t →
      ‖∫ s in (0 : ℝ)..t, S.realOperator s z‖ ≤ C' * t ^ max α 1 * ‖z‖ := by
  rcases isAlphaKreissBounded_iff.mp hkreiss with ⟨C, hC, hmem, hbound⟩
  exact norm_integral_realOperator_le_of_resolvent_bound hS hpos hα hC
    (fun μ hμ ↦ hmem (μ : ℂ) (by simpa using hμ))
    (fun μ hμ ↦ by simpa using hbound (μ : ℂ) (by simpa using hμ))

/-- **Uniform integral bound for shifted $\alpha$-Kreiss semigroups (`0 ≤ α < 1`)**: if $S$ is
$\alpha$-Kreiss bounded with $0 \le \alpha < 1$ and individually eventually positive on
`TauCeti.Complexification E`, there exists $\eta > 0$ and $C' > 0$ such that the shifted semigroup
`S.expShift (-η)` satisfies $\left\|\int_0^t \mathrm{e}^{\eta s} S_s z\,\mathrm{d}s\right\| \le
C' \|z\|$ for all $t > 0$. -/
theorem IsAlphaKreissBounded.exists_expShift_norm_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1)
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} {hS : S.IsComplexLinear}
    (hkreiss : IsAlphaKreissBounded α S hS) (hpos : IsIndividuallyEventuallyPositive S) :
    ∃ η C' : ℝ, 0 < η ∧ 0 < C' ∧ ∀ (z : TauCeti.Complexification E) (t : ℝ), 0 < t →
      ‖∫ s in (0 : ℝ)..t, (S.expShift (-η)).realOperator s z‖ ≤ C' * ‖z‖ := by
  rcases isAlphaKreissBounded_iff.mp hkreiss with ⟨C, hC, hmem, hbound⟩
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  let σ₀ : ℝ := min (1 / 2) ((1 / (4 * C)) ^ (1 / (1 - α)))
  have hσ₀_pos : 0 < σ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hσ₀_le_half : σ₀ ≤ 1 / 2 := min_le_left _ _
  have hσ₀_pow : σ₀ ^ (1 - α) ≤ 1 / (4 * C) := by
    calc σ₀ ^ (1 - α) ≤ ((1 / (4 * C)) ^ (1 / (1 - α))) ^ (1 - α) :=
          Real.rpow_le_rpow hσ₀_pos.le (min_le_right _ _) h1mα.le
      _ = 1 / (4 * C) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mα.ne', Real.rpow_one]
  have hσ₀_le_14C : σ₀ ≤ 1 / (4 * C) := by
    calc σ₀ = σ₀ ^ (1 : ℝ) := (Real.rpow_one σ₀).symm
      _ ≤ σ₀ ^ (1 - α) :=
          Real.rpow_le_rpow_of_exponent_ge hσ₀_pos (by linarith) (by linarith)
      _ ≤ 1 / (4 * C) := hσ₀_pow
  have hR_σ₀ : ‖LinearPMap.resolvent (S.complexGenerator hS) (σ₀ : ℂ)‖ ≤ 1 / (2 * σ₀) := by
    have hb0 := hbound (σ₀ : ℂ) (by simpa using hσ₀_pos)
    simp only [Complex.ofReal_re] at hb0
    have hmul : C * (1 / σ₀ ^ α + 1) * σ₀ ≤ 1 / 2 := by
      have hdiv : (1 / σ₀ ^ α) * σ₀ = σ₀ ^ (1 - α) := by
        rw [one_div_mul_eq_div, Real.rpow_sub hσ₀_pos, Real.rpow_one]
      calc C * (1 / σ₀ ^ α + 1) * σ₀ = C * ((1 / σ₀ ^ α) * σ₀ + σ₀) := by ring
        _ = C * (σ₀ ^ (1 - α) + σ₀) := by rw [hdiv]
        _ ≤ C * (1 / (4 * C) + 1 / (4 * C)) :=
            mul_le_mul_of_nonneg_left (add_le_add hσ₀_pow hσ₀_le_14C) hC.le
        _ = 1 / 2 := by field_simp; ring
    exact hb0.trans ((le_div_iff₀ (by positivity : 0 < 2 * σ₀)).mpr (by linarith))
  let η : ℝ := σ₀ / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let S' := S.expShift (-η)
  have hS' : S'.IsComplexLinear := by
    rw [StronglyContinuousSemigroup.isComplexLinear_iff]
    intro t z x
    rw [S.expShift_apply_apply, S.expShift_apply_apply, hS.map_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]
  have hpos' : IsIndividuallyEventuallyPositive S' := by
    rw [isIndividuallyEventuallyPositive_iff] at hpos ⊢
    intro z hz
    obtain ⟨t₀, ht₀⟩ := hpos z hz
    refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [S.expShift_apply_apply]
    exact BanachLattice.nonnegCone_smul_mem (Real.exp_pos _).le (ht₀ t ht)
  have hgen_eq : S'.complexGenerator hS' =
      LinearPMap.subScalar (S.complexGenerator hS) ((-η : ℝ) : ℂ) := by
    refine S'.complexGenerator_eq_of_generator_eq_restrictScalars hS' ?_
    rw [S.generator_expShift (-η), ← S.complexGenerator_restrictScalars hS]
    refine LinearPMap.ext ?_ fun x _ _ ↦ ?_
    · ext v; simp
    · rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply,
        LinearPMap.restrictScalars_apply, LinearPMap.subScalar_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
  have hmem_neumann : ∀ r : ℝ, -σ₀ / 2 ≤ r → r ≤ σ₀ →
      (r : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS) ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) (r : ℂ)‖ ≤ 2 / σ₀ := by
    intro r hr_lo hr_hi
    have hdist : ‖(r : ℂ) - (σ₀ : ℂ)‖ ≤ 3 * σ₀ / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hlt_34 : ‖(r : ℂ) - (σ₀ : ℂ)‖ *
        ‖LinearPMap.resolvent (S.complexGenerator hS) (σ₀ : ℂ)‖ ≤ 3 / 4 :=
      (mul_le_mul hdist hR_σ₀ (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp [hσ₀_pos.ne']; ring)
    have hlt1 := hlt_34.trans_lt (by norm_num : (3 : ℝ) / 4 < 1)
    refine ⟨TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one
      (hmem (σ₀ : ℂ) (by simpa using hσ₀_pos)) hlt1, ?_⟩
    rw [TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub
      (hmem (σ₀ : ℂ) (by simpa using hσ₀_pos)) hlt1]
    set u := ((σ₀ : ℂ) - (r : ℂ)) • LinearPMap.resolvent (S.complexGenerator hS) (σ₀ : ℂ)
    have hu_le : ‖u‖ ≤ 3 / 4 := by simpa [u, norm_smul, norm_sub_rev] using hlt_34
    have hinv_le : ‖Ring.inverse (1 - u)‖ ≤ 4 := by
      have h1 := NormedRing.norm_inverse_one_sub_le (hu_le.trans_lt (by norm_num))
      have hnorm1 : ‖(1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ (one_mul ‖v‖).ge
      have hinv4 : (1 - ‖u‖)⁻¹ ≤ 4 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    exact ((norm_mul_le _ _).trans
      (mul_le_mul hR_σ₀ hinv_le (norm_nonneg _) (by positivity))).trans_eq
      (by field_simp [hσ₀_pos.ne']; ring)
  have hmem' : ∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S'.complexGenerator hS') := by
    intro μ hμ
    rw [hgen_eq, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff,
      show (μ : ℂ) + ((-η : ℝ) : ℂ) = ((μ - η : ℝ) : ℂ) by push_cast; ring]
    rcases le_or_gt (μ - η) σ₀ with hle | hgt
    · exact (hmem_neumann (μ - η) (by dsimp [η]; linarith) hle).1
    · exact hmem ((μ - η : ℝ) : ℂ) (by simp; linarith)
  have hcone' : ∀ {x : E}, 0 ≤ x → ∃ Cx : ℝ, 0 < Cx ∧ ∀ (t : ℝ), 1 ≤ t →
      ‖∫ s in (0 : ℝ)..t, S'.realOperator s (TauCeti.Complexification.ofReal x)‖ ≤
        Cx * 1 * ‖x‖ := by
    intro x hx
    obtain ⟨Cx, hCx, hpos_res⟩ := norm_integral_ofReal_le_of_pos_resolvent hS' hpos' hmem' hx
    refine ⟨Cx + 64 / σ₀, by positivity, fun t ht1 ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    let μ₀ : ℝ := min t⁻¹ η
    have hμ₀_pos : 0 < μ₀ := lt_min (inv_pos.mpr ht_pos) hη_pos
    have hμ₀_le_η : μ₀ ≤ η := min_le_right _ _
    have hμ₀_t : μ₀ * t ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ht_pos.le).trans_eq (inv_mul_cancel₀ ht_pos.ne')
    have hlo : -σ₀ / 2 ≤ μ₀ - η := by dsimp [η]; linarith [hμ₀_pos]
    have hhi : μ₀ - η ≤ σ₀ := by linarith [hμ₀_le_η, hσ₀_pos]
    have hres_μ₀ : ‖LinearPMap.resolvent (S'.complexGenerator hS') (μ₀ : ℂ)‖ ≤ 2 / σ₀ := by
      have hmem_add : (μ₀ : ℂ) + ((-η : ℝ) : ℂ) ∈
          LinearPMap.resolventSet (S.complexGenerator hS) := by
        rw [show (μ₀ : ℂ) + ((-η : ℝ) : ℂ) = ((μ₀ - η : ℝ) : ℂ) by push_cast; ring]
        exact (hmem_neumann (μ₀ - η) hlo hhi).1
      rw [hgen_eq, TauCeti.LinearPMap.resolvent_subScalar hmem_add,
        show (μ₀ : ℂ) + ((-η : ℝ) : ℂ) = ((μ₀ - η : ℝ) : ℂ) by push_cast; ring]
      exact (hmem_neumann (μ₀ - η) hlo hhi).2
    simpa [mul_one, show Cx + 32 * (2 / σ₀) = Cx + 64 / σ₀ by ring] using
      hpos_res hμ₀_pos hres_μ₀ t ht_pos hμ₀_t
  obtain ⟨C₁, hC₁, hlarge⟩ := banach_steinhaus_integral_scale hS' (fun _ _ ↦ zero_lt_one) hcone'
  obtain ⟨ω', M', hω', hM', hb'⟩ := exists_growthBound_nonneg S'
  let C₀ : ℝ := max C₁ (M' * Real.exp ω')
  refine ⟨η, C₀, hη_pos, hC₁.trans_le (le_max_left _ _), fun z t ht ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht_lt1
  · have h := hlarge z t ht1
    rw [mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  · calc ‖∫ s in (0 : ℝ)..t, S'.realOperator s z‖
        ≤ t * (M' * Real.exp ω' * ‖z‖) := norm_integral_le_of_lt_one hω' hM' hb' ht ht_lt1 z
      _ ≤ 1 * (M' * Real.exp ω' * ‖z‖) :=
          mul_le_mul_of_nonneg_right ht_lt1.le (by positivity)
      _ ≤ C₀ * ‖z‖ := by rw [one_mul]; gcongr; exact le_max_right _ _

end ResolventToIntegral

/-! ### 2. Discrete Resolvent-to-Cesàro Growth via Landau–Pringsheim -/

section DiscreteResolventToCesaro

private lemma discrete_inv_resolvent_helper {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) {C : ℝ} (_hC : 0 < C)
    (hmem : ∀ lam : ℂ, 1 < ‖lam‖ → lam ∈ resolventSet ℂ T)
    (hbound : ∀ lam : ℂ, 1 < ‖lam‖ → ‖resolvent T lam‖ ≤ C / (‖lam‖ - 1)) :
    IsOpen {w : ℂ | IsUnit (1 - w • T)} ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → ((r : ℂ) ∈ {w : ℂ | IsUnit (1 - w • T)})) ∧
      AnalyticOnNhd ℂ (fun w : ℂ ↦ Ring.inverse (1 - w • T)) {w : ℂ | IsUnit (1 - w • T)} ∧
      (∀ r : ℝ, 0 < r → r < 1 → ‖Ring.inverse (1 - (r : ℂ) • T)‖ ≤ C / (1 - r)) := by
  let U : Set ℂ := {w : ℂ | IsUnit (1 - w • T)}
  have hU_open : IsOpen U :=
    Units.isOpen.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  have hfac : ∀ r : ℝ, (r : ℂ) ≠ 0 →
      (1 : A) - (r : ℂ) • T = (r : ℂ) • (algebraMap ℂ A (r : ℂ)⁻¹ - T) := fun r hr_ne ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  have hIco : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) ∈ U := fun r hr0 hr1 ↦ by
    rcases hr0.eq_or_lt with rfl | hr_pos
    · change IsUnit ((1 : A) - ((0 : ℝ) : ℂ) • T); simp
    · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hnorm_gt : 1 < ‖(r : ℂ)⁻¹‖ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact (one_lt_inv₀ hr_pos).mpr hr1
      have hu : IsUnit (algebraMap ℂ A (r : ℂ)⁻¹ - T) := hmem (r : ℂ)⁻¹ hnorm_gt
      change IsUnit ((1 : A) - (r : ℂ) • T)
      rw [hfac r hr_ne, Algebra.smul_def]
      exact ((IsUnit.mk0 (r : ℂ) hr_ne).map (algebraMap ℂ A)).mul hu
  have hanal : AnalyticOnNhd ℂ (fun w : ℂ ↦ Ring.inverse (1 - w • T)) U := fun w hw ↦ by
    obtain ⟨u, hu⟩ := hw
    have h1 : AnalyticAt ℂ (Ring.inverse : A → A) (1 - w • T) := by
      rw [← hu]; exact analyticAt_inverse u
    have h2 : AnalyticAt ℂ (fun ξ : ℂ ↦ (1 : A) - ξ • T) w :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    exact AnalyticAt.comp_of_eq h1 h2 rfl
  have hb_op : ∀ r : ℝ, 0 < r → r < 1 → ‖Ring.inverse (1 - (r : ℂ) • T)‖ ≤ C / (1 - r) :=
      fun r hr0 hr1 ↦ by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hnorm_gt : 1 < ‖(r : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (one_lt_inv₀ hr0).mpr hr1
    have hres_mem : (r : ℂ)⁻¹ ∈ resolventSet ℂ T := hmem (r : ℂ)⁻¹ hnorm_gt
    have hisu : IsUnit (algebraMap ℂ A (r : ℂ)⁻¹ - T) := hres_mem
    have hmul_l : ((1 : A) - (r : ℂ) • T) * ((r : ℂ)⁻¹ • resolvent T (r : ℂ)⁻¹) = 1 := by
      rw [hfac r hr_ne, smul_mul_smul_comm, mul_inv_cancel₀ hr_ne, one_smul,
        spectrum.resolvent_eq hres_mem]
      exact hisu.mul_val_inv
    have hmul_r : ((r : ℂ)⁻¹ • resolvent T (r : ℂ)⁻¹) * ((1 : A) - (r : ℂ) • T) = 1 := by
      rw [hfac r hr_ne, smul_mul_smul_comm, inv_mul_cancel₀ hr_ne, one_smul,
        spectrum.resolvent_eq hres_mem]
      exact hisu.val_inv_mul
    let u : Aˣ := ⟨(1 : A) - (r : ℂ) • T, (r : ℂ)⁻¹ • resolvent T (r : ℂ)⁻¹, hmul_l, hmul_r⟩
    have hinv_eq : Ring.inverse ((1 : A) - (r : ℂ) • T) = (r : ℂ)⁻¹ • resolvent T (r : ℂ)⁻¹ :=
      Ring.inverse_unit u
    rw [hinv_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hb_res := hbound (r : ℂ)⁻¹ hnorm_gt
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hb_res
    calc r⁻¹ * ‖resolvent T (r : ℂ)⁻¹‖ ≤ r⁻¹ * (C / (r⁻¹ - 1)) :=
          mul_le_mul_of_nonneg_left hb_res (inv_nonneg.mpr hr0.le)
      _ = C / (1 - r) := by
          have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
          rw [show r⁻¹ - 1 = (1 - r) / r by field_simp]; field_simp
  exact ⟨hU_open, hIco, hanal, hb_op⟩

private lemma neumann_eval_analytic_and_tsum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) {C : ℝ} (hC : 0 < C)
    (hmem : ∀ lam : ℂ, 1 < ‖lam‖ → lam ∈ resolventSet ℂ T)
    (hbound : ∀ lam : ℂ, 1 < ‖lam‖ → ‖resolvent T lam‖ ≤ C / (‖lam‖ - 1))
    (z : X) (Φ : StrongDual ℂ X) (hΦ_norm : ‖Φ‖ ≤ 2) :
    ∃ (U : Set ℂ) (G : ℂ → ℂ),
      IsOpen U ∧ (∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) ∈ U) ∧ AnalyticOnNhd ℂ G U ∧
      (∀ r : ℝ, 0 < r → r < 1 → ‖G (r : ℂ)‖ ≤ 2 * (C / (1 - r)) * ‖z‖) ∧
      ∀ s : ℝ, 0 ≤ s → s < min (1 / 2) ((‖T‖ + 1)⁻¹) →
        Summable (fun k : ℕ ↦ Φ ((T ^ k) z) * (s : ℂ) ^ k) ∧
        G (s : ℂ) = ∑' k : ℕ, Φ ((T ^ k) z) * (s : ℂ) ^ k := by
  obtain ⟨hU_open, hIco, hR_op_anal, hR_op_bound⟩ :=
    discrete_inv_resolvent_helper T hC hmem hbound
  let U : Set ℂ := {w : ℂ | IsUnit (1 - w • T)}
  let R_op : ℂ → X →L[ℂ] X := fun w ↦ Ring.inverse (1 - w • T)
  let eval_z : (X →L[ℂ] X) →L[ℂ] ℂ := Φ.comp (ContinuousLinearMap.apply ℂ X z)
  let G : ℂ → ℂ := fun w ↦ eval_z (R_op w)
  have hG_anal : AnalyticOnNhd ℂ G U := fun w hw ↦
    (eval_z.analyticAt (R_op w)).comp (hR_op_anal w hw)
  have hG_bound : ∀ r : ℝ, 0 < r → r < 1 → ‖G (r : ℂ)‖ ≤ 2 * (C / (1 - r)) * ‖z‖ :=
      fun r hr0 hr1 ↦ by
    change ‖Φ (R_op (r : ℂ) z)‖ ≤ _
    calc ‖Φ (R_op (r : ℂ) z)‖ ≤ ‖Φ‖ * (‖R_op (r : ℂ)‖ * ‖z‖) :=
          (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((R_op (r : ℂ)).le_opNorm z)
            (norm_nonneg Φ))
      _ ≤ 2 * ((C / (1 - r)) * ‖z‖) := mul_le_mul hΦ_norm
          (mul_le_mul_of_nonneg_right (hR_op_bound r hr0 hr1) (norm_nonneg z))
          (by positivity) zero_le_two
      _ = 2 * (C / (1 - r)) * ‖z‖ := by ring
  refine ⟨U, G, hU_open, hIco, hG_anal, hG_bound, fun s hs0 hs_lt ↦ ?_⟩
  have hsT : ‖(s : ℂ) • T‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    have hs_inv : s < (‖T‖ + 1)⁻¹ := lt_of_lt_of_le hs_lt (min_le_right _ _)
    calc s * ‖T‖ ≤ s * (‖T‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0
      _ < (‖T‖ + 1)⁻¹ * (‖T‖ + 1) := mul_lt_mul_of_pos_right hs_inv (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hsum_op : Summable (fun k : ℕ ↦ ((s : ℂ) • T) ^ k) := summable_geometric_of_norm_lt_one hsT
  have hinv_eq : R_op (s : ℂ) = ∑' k : ℕ, ((s : ℂ) • T) ^ k :=
    (geom_series_eq_inverse ((s : ℂ) • T) hsT).symm
  have hterm : ∀ k : ℕ, eval_z (((s : ℂ) • T) ^ k) = Φ ((T ^ k) z) * (s : ℂ) ^ k := fun k ↦ by
    change Φ ((((s : ℂ) • T) ^ k) z) = Φ ((T ^ k) z) * (s : ℂ) ^ k
    rw [smul_pow, FunLike.coe_smul, Pi.smul_apply, Φ.map_smul, smul_eq_mul, mul_comm]
  exact ⟨(eval_z.summable hsum_op).congr hterm, by
    dsimp [G]; rw [hinv_eq, eval_z.map_tsum hsum_op]; exact tsum_congr hterm⟩

private lemma discrete_cesaro_scalar_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) {C : ℝ} (hC : 0 < C)
    (hmem : ∀ lam : ℂ, 1 < ‖lam‖ → lam ∈ resolventSet ℂ T)
    (hbound : ∀ lam : ℂ, 1 < ‖lam‖ → ‖resolvent T lam‖ ≤ C / (‖lam‖ - 1))
    (z : X) (Φ : StrongDual ℂ X) (hΦ_norm : ‖Φ‖ ≤ 2) (n₀ : ℕ) {a : ℕ → ℝ}
    (ha_nn : ∀ k, n₀ ≤ k → 0 ≤ a k) (ha_eq : ∀ k, n₀ ≤ k → (a k : ℂ) = Φ ((T ^ k) z))
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico n₀ n, a k ≤
      Real.exp 1 * (4 * C + 2 * ∑ k ∈ Finset.range n₀, ‖T ^ k‖) * (n : ℝ) * ‖z‖ := by
  obtain ⟨U, G, hU_open, hIco, hG_anal, hG_bound, hG_series⟩ :=
    neumann_eval_analytic_and_tsum T hC hmem hbound z Φ hΦ_norm
  let M_z : ℝ := ∑ k ∈ Finset.range n₀, ‖T ^ k‖
  let r₀ : ℝ := min (1 / 2) ((‖T‖ + 1)⁻¹)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hr₀_le : r₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let a_seq : ℕ → ℝ := fun k ↦ if n₀ ≤ k then a k else 0
  have ha_seq_nn : ∀ k, n₀ ≤ k → 0 ≤ a_seq k := fun k hk ↦ by simp [a_seq, hk, ha_nn k hk]
  let P_head : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range n₀, Φ ((T ^ k) z) * w ^ k
  let F : ℂ → ℂ := fun w ↦ G w - P_head w
  have hP_anal : AnalyticOnNhd ℂ P_head U := fun w _ ↦
    Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)
  have hF_anal : AnalyticOnNhd ℂ F U := hG_anal.sub hP_anal
  have hconv : ∀ s : ℝ, 0 ≤ s → s < r₀ → Summable (fun k : ℕ ↦ a_seq k * s ^ k) :=
      fun s hs0 hs_lt ↦ by
    obtain ⟨hsum_Φ, _⟩ := hG_series s hs0 hs_lt
    refine Summable.of_norm_bounded hsum_Φ.norm fun k ↦ ?_
    dsimp [a_seq]; split_ifs with hk
    · have heq_norm : ‖a k * s ^ k‖ = ‖Φ ((T ^ k) z) * (s : ℂ) ^ k‖ := by
        rw [← Complex.norm_real, Complex.ofReal_mul, ha_eq k hk, Complex.ofReal_pow]
      exact heq_norm.le
    · simp only [zero_mul, abs_zero]; exact norm_nonneg _
  have heq : ∀ s : ℝ, 0 ≤ s → s < r₀ → ((∑' k : ℕ, a_seq k * s ^ k : ℝ) : ℂ) = F s :=
      fun s hs0 hs_lt ↦ by
    obtain ⟨hsum_Φ, hGs⟩ := hG_series s hs0 hs_lt
    have hsplit_Φ := (hsum_Φ.sum_add_tsum_nat_add n₀).symm
    have hsplit_a := ((hconv s hs0 hs_lt).sum_add_tsum_nat_add n₀).symm
    have hhead_a : ∑ k ∈ Finset.range n₀, a_seq k * s ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [a_seq, not_le.mpr (Finset.mem_range.mp hk)]
    rw [hhead_a, zero_add] at hsplit_a
    have htail_eq : ((∑' k : ℕ, a_seq (k + n₀) * s ^ (k + n₀) : ℝ) : ℂ) =
        ∑' k : ℕ, Φ ((T ^ (k + n₀)) z) * (s : ℂ) ^ (k + n₀) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      have hk : n₀ ≤ k + n₀ := Nat.le_add_left n₀ k
      simp [a_seq, hk, ha_eq (k + n₀) hk]
    dsimp [F, P_head]
    rw [hGs, hsplit_Φ, hsplit_a, htail_eq]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := Real.exp (-(n : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hn_pos))
  obtain ⟨hr_sum, hr_eq⟩ := LaplaceTransform.summable_mul_pow_of_analyticOnNhd
    ha_seq_nn hU_open hIco hF_anal hr₀_pos hr₀_le hconv heq hr_pos.le hr_lt1
  have hFr_le : ‖F (r : ℂ)‖ ≤ (4 * C * (n : ℝ) + 2 * M_z) * ‖z‖ := by
    have h1_sub_r : (n : ℝ)⁻¹ / 2 ≤ 1 - r := by
      have hexp_inv : r = (Real.exp (n : ℝ)⁻¹)⁻¹ := Real.exp_neg _
      have h1u : 1 + (n : ℝ)⁻¹ ≤ Real.exp (n : ℝ)⁻¹ := by
        linarith [Real.add_one_le_exp (n : ℝ)⁻¹]
      have hr_up : r ≤ (1 + (n : ℝ)⁻¹)⁻¹ := by
        rw [hexp_inv]; exact inv_anti₀ (by positivity) h1u
      have hhalf : (1 + (n : ℝ)⁻¹)⁻¹ ≤ 1 - (n : ℝ)⁻¹ / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have hle1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
        have h0_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
        nlinarith
      linarith
    have hRr : ‖G (r : ℂ)‖ ≤ 4 * C * (n : ℝ) * ‖z‖ := by
      have hdiv : C / (1 - r) ≤ 2 * C * (n : ℝ) := by
        calc C / (1 - r) ≤ C / ((n : ℝ)⁻¹ / 2) :=
              div_le_div_of_nonneg_left hC.le (by positivity) h1_sub_r
          _ = 2 * C * (n : ℝ) := by field_simp
      calc ‖G (r : ℂ)‖ ≤ 2 * (C / (1 - r)) * ‖z‖ := hG_bound r hr_pos hr_lt1
        _ ≤ 2 * (2 * C * (n : ℝ)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv zero_le_two) (norm_nonneg z)
        _ = 4 * C * (n : ℝ) * ‖z‖ := by ring
    have hP_le : ‖P_head (r : ℂ)‖ ≤ 2 * M_z * ‖z‖ := by
      dsimp [P_head]
      calc ‖∑ k ∈ Finset.range n₀, Φ ((T ^ k) z) * (r : ℂ) ^ k‖
          ≤ ∑ k ∈ Finset.range n₀, ‖Φ ((T ^ k) z) * (r : ℂ) ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n₀, 2 * ‖T ^ k‖ * ‖z‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
            have hrk : r ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
            have hΦk : ‖Φ ((T ^ k) z)‖ ≤ 2 * ‖T ^ k‖ * ‖z‖ := by
              calc ‖Φ ((T ^ k) z)‖ ≤ ‖Φ‖ * (‖T ^ k‖ * ‖z‖) :=
                    (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((T ^ k).le_opNorm z)
                      (norm_nonneg Φ))
                _ ≤ 2 * (‖T ^ k‖ * ‖z‖) := mul_le_mul_of_nonneg_right hΦ_norm (by positivity)
                _ = 2 * ‖T ^ k‖ * ‖z‖ := by ring
            exact (mul_le_of_le_one_right (norm_nonneg _) hrk).trans hΦk
        _ = 2 * M_z * ‖z‖ := by
            dsimp [M_z]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (norm_sub_le _ _).trans ((add_le_add hRr hP_le).trans_eq (by ring))
  have hlow : Real.exp (-1) * ∑ k ∈ Finset.Ico n₀ n, a k ≤ ∑' k : ℕ, a_seq k * r ^ k := by
    have hfu : ∑ k ∈ Finset.Ico n₀ n, a k = ∑ k ∈ Finset.Ico n₀ n, a_seq k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [a_seq, (Finset.mem_Ico.mp hk).1]
    rw [hfu, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (hr_sum.sum_le_tsum (Finset.Ico n₀ n) fun k _ ↦ by
        dsimp [a_seq]; split_ifs with h
        · exact mul_nonneg (ha_nn k h) (pow_nonneg hr_pos.le k)
        · simp)
    have hk_mem := Finset.mem_Ico.mp hk
    have hrk : Real.exp (-1) ≤ r ^ k := by
      dsimp [r]; rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_mem.2.le
      rw [show (k : ℝ) * (-(n : ℝ)⁻¹) = -((k : ℝ) * (n : ℝ)⁻¹) by ring, neg_le_neg_iff]
      calc (k : ℝ) * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hkn (inv_nonneg.mpr hn_pos.le)
        _ = 1 := mul_inv_cancel₀ hn_pos.ne'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hrk (ha_seq_nn k hk_mem.1)
  have htsum_le : ∑' k : ℕ, a_seq k * r ^ k ≤ (4 * C * (n : ℝ) + 2 * M_z) * ‖z‖ := by
    have h1 : |∑' k : ℕ, a_seq k * r ^ k| = ‖F (r : ℂ)‖ := by
      rw [← hr_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (le_abs_self _).trans (h1.trans_le hFr_le)
  have hcomb := hlow.trans htsum_le
  have hexp_mul : ∑ k ∈ Finset.Ico n₀ n, a k ≤
      Real.exp 1 * ((4 * C * (n : ℝ) + 2 * M_z) * ‖z‖) := by
    have h2 := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos 1).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  refine hexp_mul.trans ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_n : (4 * C * (n : ℝ) + 2 * M_z) * ‖z‖ ≤ (4 * C + 2 * M_z) * (n : ℝ) * ‖z‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg z)
  exact (mul_le_mul_of_nonneg_left hsum_n (Real.exp_pos 1).le).trans_eq (by ring)

private lemma isDiscreteCesaroBounded_of_pointwise {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X}
    (hpt : ∀ z : X, ∃ Kz : ℝ, 0 ≤ Kz ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (T ^ k) z‖ ≤ Kz) :
    IsDiscreteCesaroBounded T := by
  let A_op : {n : ℕ // 1 ≤ n} → X →L[ℂ] X :=
    fun n ↦ (n.1 : ℝ)⁻¹ • ∑ k ∈ Finset.range n.1, T ^ k
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := A_op) fun z ↦ by
    obtain ⟨Kz, _, hKz⟩ := hpt z
    refine ⟨Kz, fun n ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    change ‖((n.1 : ℝ)⁻¹ • ∑ k ∈ Finset.range n.1, T ^ k) z‖ ≤ Kz
    rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact hKz n.1 n.2
  refine isDiscreteCesaroBounded_iff.mpr ⟨max C' 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_A : ‖A_op ⟨n, hn⟩‖ = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖ := by
    dsimp [A_op]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  rw [← hnorm_A]
  exact (hC' ⟨n, hn⟩).trans (le_max_left _ _)

/-- Every discrete Kreiss-bounded individually eventually positive operator on a Banach lattice
complexification is discrete Cesàro bounded (`main.tex:543-548`, `688-694`). -/
theorem IsDiscreteKreissBounded.isDiscreteCesaroBounded_of_individuallyEventuallyPositive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E}
    (hkreiss : IsDiscreteKreissBounded T) (hpos : IsDiscreteIndividuallyEventuallyPositive T) :
    IsDiscreteCesaroBounded T := by
  obtain ⟨C, hC, hmem, hbound⟩ := isDiscreteKreissBounded_iff.mp hkreiss
  refine isDiscreteCesaroBounded_of_pointwise fun z ↦ ?_
  have hcone : ∀ x : E, 0 ≤ x → ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (T ^ k) (TauCeti.Complexification.ofReal x)‖ ≤ Kx := by
    intro x hx
    let z := TauCeti.Complexification.ofReal x
    obtain ⟨n₀, hn₀⟩ := isDiscreteIndividuallyEventuallyPositive_iff.mp hpos z
      (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx)
    let M_z : ℝ := ∑ k ∈ Finset.range n₀, ‖T ^ k‖
    have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨M_z * ‖z‖ + Real.exp 1 * (4 * C + 2 * M_z) * ‖z‖, by positivity, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hnn₀ : n ≤ n₀
    · have hle : ‖∑ k ∈ Finset.range n, (T ^ k) z‖ ≤ M_z * ‖z‖ := by
        calc ‖∑ k ∈ Finset.range n, (T ^ k) z‖
            ≤ ∑ k ∈ Finset.range n, ‖(T ^ k) z‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n, ‖T ^ k‖ * ‖z‖ :=
              Finset.sum_le_sum fun k _ ↦ (T ^ k).le_opNorm z
          _ ≤ ∑ k ∈ Finset.range n₀, ‖T ^ k‖ * ‖z‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnn₀)
                fun _ _ _ ↦ by positivity
          _ = M_z * ‖z‖ := (Finset.sum_mul _ _ _).symm
      calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (T ^ k) z‖
          ≤ 1 * (M_z * ‖z‖) :=
            mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hle
              (norm_nonneg _) zero_le_one
        _ ≤ M_z * ‖z‖ + Real.exp 1 * (4 * C + 2 * M_z) * ‖z‖ := by
            linarith [show 0 ≤ Real.exp 1 * (4 * C + 2 * M_z) * ‖z‖ by positivity]
    · push Not at hnn₀
      let u_sum : E := ∑ k ∈ Finset.Ico n₀ n, ((T ^ k) z).re
      have hu_nn : 0 ≤ u_sum := Finset.sum_nonneg fun k hk ↦
        (BanachLattice.mem_nonnegCone_iff.mp (hn₀ k (Finset.mem_Ico.mp hk).1)).2
      have h_ofReal_sum : ∑ k ∈ Finset.Ico n₀ n, (T ^ k) z =
          TauCeti.Complexification.ofReal u_sum := by
        dsimp [u_sum]
        rw [← TauCeti.Complexification.ofRealLI_apply, map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [TauCeti.Complexification.ofRealLI_apply]
        ext <;> simp [(BanachLattice.mem_nonnegCone_iff.mp (hn₀ k (Finset.mem_Ico.mp hk).1)).1]
      have hnorm_tail : ‖u_sum‖ ≤ Real.exp 1 * (4 * C + 2 * M_z) * (n : ℝ) * ‖z‖ := by
        refine BanachLattice.norm_le_of_nonneg_of_forall_nonneg_orderedDual_le hu_nn
          fun ψ hψ hψ1 ↦ ?_
        let f_ψ : StrongDual ℝ E := OrderedDual.ofOrderedDual ψ
        have hf_nn : ∀ w : E, 0 ≤ w → 0 ≤ f_ψ w := fun w hw ↦ OrderedDual.nonneg_iff.mp hψ w hw
        have _hf_norm : ‖f_ψ‖ ≤ 1 := (OrderedDual.norm_ofOrderedDual ψ).trans_le hψ1
        let Φ : StrongDual ℂ (TauCeti.Complexification E) :=
          TauCeti.Complexification.strongDualEquiv E (TauCeti.Complexification.ofReal f_ψ)
        have hΦ_norm : ‖Φ‖ ≤ 2 :=
          (TauCeti.Complexification.norm_strongDualEquiv_apply_le E _).trans
            (by rw [TauCeti.Complexification.norm_ofReal]; linarith)
        have hΦ_ofReal : ∀ w : E, Φ (TauCeti.Complexification.ofReal w) = (f_ψ w : ℂ) :=
          fun w ↦ by simp [Φ, TauCeti.Complexification.strongDualEquiv_apply]
        rw [abs_of_nonneg (hf_nn u_sum hu_nn), show f_ψ u_sum =
            ∑ k ∈ Finset.Ico n₀ n, f_ψ (((T ^ k) z).re) by dsimp [u_sum]; exact map_sum f_ψ _ _]
        exact discrete_cesaro_scalar_bound T hC hmem hbound z Φ hΦ_norm n₀
          (fun k hk ↦ hf_nn _ (BanachLattice.mem_nonnegCone_iff.mp (hn₀ k hk)).2)
          (fun k hk ↦ by
            have hre_eq : (T ^ k) z = TauCeti.Complexification.ofReal (((T ^ k) z).re) := by
              ext <;> simp [(BanachLattice.mem_nonnegCone_iff.mp (hn₀ k hk)).1]
            rw [← hΦ_ofReal, ← hre_eq]) hn
      have hsplit : ∑ k ∈ Finset.range n, (T ^ k) z =
          (∑ k ∈ Finset.range n₀, (T ^ k) z) + (∑ k ∈ Finset.Ico n₀ n, (T ^ k) z) :=
        (Finset.sum_range_add_sum_Ico _ hnn₀.le).symm
      have hhead_le : ‖∑ k ∈ Finset.range n₀, (T ^ k) z‖ ≤ M_z * ‖z‖ := by
        calc ‖∑ k ∈ Finset.range n₀, (T ^ k) z‖
            ≤ ∑ k ∈ Finset.range n₀, ‖(T ^ k) z‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n₀, ‖T ^ k‖ * ‖z‖ :=
              Finset.sum_le_sum fun k _ ↦ (T ^ k).le_opNorm z
          _ = M_z * ‖z‖ := (Finset.sum_mul _ _ _).symm
      rw [hsplit, h_ofReal_sum]
      have htot : ‖(∑ k ∈ Finset.range n₀, (T ^ k) z) +
          TauCeti.Complexification.ofReal u_sum‖ ≤
          M_z * (n : ℝ) * ‖z‖ + Real.exp 1 * (4 * C + 2 * M_z) * (n : ℝ) * ‖z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc ‖∑ k ∈ Finset.range n₀, (T ^ k) z‖ ≤ M_z * ‖z‖ := hhead_le
            _ = M_z * 1 * ‖z‖ := by ring
            _ ≤ M_z * (n : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hn1 hMz_nn) (norm_nonneg z)
        · rwa [TauCeti.Complexification.norm_ofReal]
      calc (n : ℝ)⁻¹ * ‖(∑ k ∈ Finset.range n₀, (T ^ k) z) +
            TauCeti.Complexification.ofReal u_sum‖
          ≤ (n : ℝ)⁻¹ * (M_z * (n : ℝ) * ‖z‖ +
              Real.exp 1 * (4 * C + 2 * M_z) * (n : ℝ) * ‖z‖) :=
            mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
        _ = M_z * ‖z‖ + Real.exp 1 * (4 * C + 2 * M_z) * ‖z‖ := by field_simp
  obtain ⟨a, b, c, d, ha, hb0, hc, hd, rfl⟩ := BanachLattice.nonnegCone_spans z
  obtain ⟨Ka, hKa0, hKa⟩ := hcone a ha
  obtain ⟨Kb, hKb0, hKb⟩ := hcone b hb0
  obtain ⟨Kc, hKc0, hKc⟩ := hcone c hc
  obtain ⟨Kd, hKd0, hKd⟩ := hcone d hd
  refine ⟨Ka + Kb + Kc + Kd, by positivity, fun n hn ↦ ?_⟩
  set za := TauCeti.Complexification.ofReal a
  set zb := TauCeti.Complexification.ofReal b
  set zc := TauCeti.Complexification.ofReal c
  set zd := TauCeti.Complexification.ofReal d
  have hlin : ∑ k ∈ Finset.range n, (T ^ k) ((za - zb) + Complex.I • (zc - zd)) =
      (∑ k ∈ Finset.range n, (T ^ k) za) - (∑ k ∈ Finset.range n, (T ^ k) zb) +
        Complex.I • ((∑ k ∈ Finset.range n, (T ^ k) zc) -
          (∑ k ∈ Finset.range n, (T ^ k) zd)) := by
    simp only [map_add, map_sub, map_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum]
  rw [hlin]
  have htri : ‖(∑ k ∈ Finset.range n, (T ^ k) za) - (∑ k ∈ Finset.range n, (T ^ k) zb) +
        Complex.I • ((∑ k ∈ Finset.range n, (T ^ k) zc) -
          (∑ k ∈ Finset.range n, (T ^ k) zd))‖ ≤
      ‖∑ k ∈ Finset.range n, (T ^ k) za‖ + ‖∑ k ∈ Finset.range n, (T ^ k) zb‖ +
      ‖∑ k ∈ Finset.range n, (T ^ k) zc‖ + ‖∑ k ∈ Finset.range n, (T ^ k) zd‖ := by
    have h1 := norm_add_le
      ((∑ k ∈ Finset.range n, (T ^ k) za) - (∑ k ∈ Finset.range n, (T ^ k) zb))
      (Complex.I • ((∑ k ∈ Finset.range n, (T ^ k) zc) -
        (∑ k ∈ Finset.range n, (T ^ k) zd)))
    rw [norm_smul, Complex.norm_I, one_mul] at h1
    linarith [norm_sub_le (∑ k ∈ Finset.range n, (T ^ k) za) (∑ k ∈ Finset.range n, (T ^ k) zb),
      norm_sub_le (∑ k ∈ Finset.range n, (T ^ k) zc) (∑ k ∈ Finset.range n, (T ^ k) zd)]
  have hn_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ‖(∑ k ∈ Finset.range n, (T ^ k) za) - (∑ k ∈ Finset.range n, (T ^ k) zb) +
        Complex.I • ((∑ k ∈ Finset.range n, (T ^ k) zc) -
          (∑ k ∈ Finset.range n, (T ^ k) zd))‖
      ≤ (n : ℝ)⁻¹ * (‖∑ k ∈ Finset.range n, (T ^ k) za‖ +
          ‖∑ k ∈ Finset.range n, (T ^ k) zb‖ +
          ‖∑ k ∈ Finset.range n, (T ^ k) zc‖ +
          ‖∑ k ∈ Finset.range n, (T ^ k) zd‖) := mul_le_mul_of_nonneg_left htri hn_nn
    _ ≤ Ka + Kb + Kc + Kd := by linarith [hKa n hn, hKb n hn, hKc n hn, hKd n hn]

end DiscreteResolventToCesaro

end Papers.arxiv_2207_08443

end
