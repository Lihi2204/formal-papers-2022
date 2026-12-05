module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05281.Defs

import Papers.arxiv_2208_05281.SecondOrder
import Papers.arxiv_2208_05281.WeakL2Compactness
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Smallness-Regime Bounds and Optimal Control Existence for the Second-Order Model

A priori Bernoulli–Grönwall speed bounds under the smallness hypothesis (`Theorem 2.1`), direct
method existence of an optimal control–trajectory pair (`Theorem 2.2`), and a concrete
non-vacuity witness on $T\mathbb{S}^1$ for the controlled second-order swarm sphere model from
Hui Huang and Hansol Park, *Optimal consensus control models on the sphere* (`arXiv:2208.05281`).

## Main declarations

* `secondOrder_existence_uniqueness_and_bounds`: **Theorem 2.1**, establishing pathwise-unique
  global solutions, tangent-bundle
  invariance `\eqref{Xbd}`, and the explicit Bernoulli–Grönwall speed bound `\eqref{Vbd}`.
* `secondOrder_exists_optimal_control`: **Theorem 2.2**, proving existence of a minimizing
  admissible control `u* ∈ L²([0, T]; ℝ^d)^N`
  and trajectory `(x*, v*)` for `(2.1)`–`(2.2)`.
* `Papers.arxiv_2208_05281.secondOrder_nonvacuity_witness`: explicit `N = 2, d = 2` witness on
  $T\mathbb{S}^1$ jointly satisfying tangent initial conditions, the smallness hypothesis, and
  Theorems 2.1–2.2.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Section 2.1):
  - Eq. `(2.1)`, `(2.2)`, `(2.3)`,
    `(2.4)`.
  - Theorem 2.1: `secondOrder_existence_uniqueness_and_bounds`.
  - Theorem 2.2: `secondOrder_exists_optimal_control`
    (repairing the $L^\infty$-control slip in line 234 via $L^2$ Cauchy–Schwarz equicontinuity;
    see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Auxiliary integrability, integral-solution, and convergence helpers -/

section Helpers

private abbrev CoordFn (N d : ℕ) := Fin N → EuclideanSpace ℝ (Fin d)

private lemma intervalIntegrable_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {μ : Measure ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) μ a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by funext t; exact Finset.sum_apply t s f
  rwa [heq] at h

private lemma eval_intervalIntegral_fin {N d : ℕ} {t : ℝ} {g : ℝ → CoordFn N d}
    (hii : IntervalIntegrable g volume 0 t) (i : Fin N) :
    (∫ s in (0 : ℝ)..t, g s) i = ∫ s in (0 : ℝ)..t, g s i :=
  ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).intervalIntegral_comp_comm hii).symm

private lemma memLp_sphereProj {N d : ℕ} {T : ℝ} (i : Fin N)
    {x : ℝ → CoordFn N d} {w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ContinuousOn x (Icc 0 T)) (hsphere : ∀ t ∈ Icc 0 T, IsOnSphereConfig (x t))
    (hw : IsAdmissibleControl T w) :
    MemLp (fun t ↦ w i t - ⟪w i t, x t i⟫_ℝ • x t i) 2 (volume.restrict (Icc 0 T)) := by
  have hwi := (isAdmissibleControl_iff T w).mp hw i
  have hxi : ContinuousOn (fun t ↦ x t i) (Icc 0 T) := (continuous_apply i).comp_continuousOn hx
  have hmeas : AEStronglyMeasurable (fun t ↦ w i t - ⟪w i t, x t i⟫_ℝ • x t i)
      (volume.restrict (Icc 0 T)) :=
    hwi.aestronglyMeasurable.sub
      (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂ hwi.aestronglyMeasurable
        (hxi.aestronglyMeasurable measurableSet_Icc)).smul
        (hxi.aestronglyMeasurable measurableSet_Icc))
  refine (hwi.norm.const_mul 2).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hxi1 : ‖x t i‖ = 1 := (isOnSphereConfig_iff _).mp (hsphere t ht) i
  calc ‖w i t - ⟪w i t, x t i⟫_ℝ • x t i‖
    _ ≤ ‖w i t‖ + |⟪w i t, x t i⟫_ℝ| * 1 := by
        simpa [norm_smul, Real.norm_eq_abs, hxi1] using
          norm_sub_le (w i t) (⟪w i t, x t i⟫_ℝ • x t i)
    _ ≤ ‖w i t‖ + ‖w i t‖ * 1 * 1 := by
        gcongr; exact (abs_real_inner_le_norm _ _).trans (by rw [hxi1])
    _ = 2 * ‖w i t‖ := by ring

private lemma integrableOn_secondOrderVelRHS_of_sphere {N d : ℕ} {m γ κ T : ℝ}
    (hT : 0 ≤ T) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u)
    {x v : ℝ → CoordFn N d} (hx_cont : ContinuousOn x (Icc 0 T))
    (hv_cont : ContinuousOn v (Icc 0 T)) (hsphere : ∀ t ∈ Icc 0 T, IsOnSphereConfig (x t)) :
    IntegrableOn (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t)) (Icc 0 T) := by
  have hpi : (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t)) = ∑ i : Fin N, fun t ↦
      (ContinuousLinearMap.single (R := ℝ)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)
        (secondOrderVelRHS m γ κ u t (x t) (v t) i) := by
    ext t j
    rw [Finset.sum_apply, Finset.sum_apply]
    have hterm : ∀ i : Fin N, ((ContinuousLinearMap.single (R := ℝ)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)
        (secondOrderVelRHS m γ κ u t (x t) (v t) i)) j =
        if j = i then secondOrderVelRHS m γ κ u t (x t) (v t) i else 0 := fun i ↦ by
      simp [Pi.single_apply]
    simp_rw [hterm]; simp
  rw [hpi]
  have hsum_int : ∀ i : Fin N,
      IntegrableOn (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t) i) (Icc 0 T) := by
    intro i
    have hxi_cont : ContinuousOn (fun t ↦ x t i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn hx_cont
    have hvi_cont : ContinuousOn (fun t ↦ v t i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn hv_cont
    have h1 : ContinuousOn (fun t ↦ -(‖v t i‖ ^ 2) • x t i - (γ / m) • v t i) (Icc 0 T) :=
      ((hvi_cont.norm.pow 2).neg.smul hxi_cont).sub
        ((continuousOn_const (c := γ / m)).smul hvi_cont)
    have h2 : ContinuousOn
        (fun t ↦ (κ / (m * N)) • ∑ j : Fin N, (x t j - ⟪x t i, x t j⟫_ℝ • x t i)) (Icc 0 T) :=
      (continuousOn_const (c := κ / (m * N))).smul
        (continuousOn_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp_continuousOn hx_cont).sub
            ((hxi_cont.inner (𝕜 := ℝ) ((continuous_apply j).comp_continuousOn hx_cont)).smul
              hxi_cont))
    have h3 : IntegrableOn (fun t ↦ u i t - ⟪u i t, x t i⟫_ℝ • x t i) (Icc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
        (intervalIntegrable_of_memLp_two hT (memLp_sphereProj i hx_cont hsphere hu))
    refine ((h1.integrableOn_Icc.add h2.integrableOn_Icc).add h3).congr_fun (fun t ht ↦ ?_)
      measurableSet_Icc
    have hxi1 : ‖x t i‖ = 1 := (isOnSphereConfig_iff _).mp (hsphere t ht) i
    simp [secondOrderVelRHS_apply, hxi1]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact integrableOn_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((ContinuousLinearMap.single (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) a).integrable_comp (hsum_int a)).add ih

private lemma isSecondOrderSol_iff_integral_of_sphere {N d : ℕ} {m γ κ T : ℝ}
    (hT : 0 ≤ T) {x₀ v₀ : CoordFn N d} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) {x v : ℝ → CoordFn N d}
    (hsphere : ∀ t ∈ Icc 0 T, IsOnSphereConfig (x t)) :
    IsSecondOrderSol m γ κ T x₀ v₀ u x v ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc 0 T,
        v t = v₀ + ∫ s in (0 : ℝ)..t, secondOrderVelRHS m γ κ u s (x s) (v s)) := by
  rw [isSecondOrderSol_iff]
  have hne : ∀ t ∈ Icc 0 T, ∀ i : Fin N, x t i ≠ 0 := fun t ht i ↦
    norm_ne_zero_iff.mp (by rw [(isOnSphereConfig_iff _).mp (hsphere t ht) i]; exact one_ne_zero)
  constructor
  · rintro ⟨hx_ac, hv_ac, hx0, hv0, _, hderiv⟩
    have hx_cont : ContinuousOn x (Icc 0 T) := by
      have h := AbsolutelyContinuousOnInterval.continuousOn hx_ac; rwa [uIcc_of_le hT] at h
    have hv_cont : ContinuousOn v (Icc 0 T) := by
      have h := AbsolutelyContinuousOnInterval.continuousOn hv_ac; rwa [uIcc_of_le hT] at h
    have hrhs_int := integrableOn_secondOrderVelRHS_of_sphere (m := m) (γ := γ) (κ := κ)
      hT hu hx_cont hv_cont hsphere
    have hxeq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) hT hv_cont.integrableOn_Icc).mp ⟨hx_ac, hderiv.mono fun _ ht ↦ ht.1⟩
    have hveq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := v) hT hrhs_int).mp ⟨hv_ac, hderiv.mono fun _ ht ↦ ht.2⟩
    exact ⟨hx_cont, hv_cont, fun t ht ↦ hx0 ▸ hxeq t ht, fun t ht ↦ hv0 ▸ hveq t ht⟩
  · rintro ⟨hx_cont, hv_cont, hxeq, hveq⟩
    have hrhs_int := integrableOn_secondOrderVelRHS_of_sphere (m := m) (γ := γ) (κ := κ)
      hT hu hx_cont hv_cont hsphere
    have hx0 : x 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hxeq 0 (left_mem_Icc.mpr hT)
    have hv0 : v 0 = v₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hveq 0 (left_mem_Icc.mpr hT)
    have hx_pair :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x) hT hv_cont.integrableOn_Icc).mpr
        fun t ht ↦ by rw [hx0]; exact hxeq t ht
    have hv_pair :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := v) hT hrhs_int).mpr
        fun t ht ↦ by rw [hv0]; exact hveq t ht
    refine ⟨hx_pair.1, hv_pair.1, hx0, hv0, hne, ?_⟩
    filter_upwards [hx_pair.2, hv_pair.2] with t htx htv
    exact ⟨htx, htv⟩

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {f_seq : ℕ → ℝ → E} {f_lim : ℝ → E}
    (hf_cont : ∀ r, ContinuousOn (f_seq r) (Icc 0 T))
    (hf_lim_cont : ContinuousOn f_lim (Icc 0 T))
    (hf_unif : TendstoUniformlyOn f_seq f_lim atTop (Icc 0 T)) :
    Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, f_seq r s) atTop (𝓝 (∫ s in (0 : ℝ)..t, f_lim s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hf_unif (ε / (t + 1)) (div_pos hε (by positivity)))
  refine ⟨M₀, fun r hr ↦ ?_⟩
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hii_r : IntervalIntegrable (f_seq r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      ((hf_cont r).mono hsub_t).integrableOn_Icc
  have hii_lim : IntervalIntegrable f_lim volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hf_lim_cont.mono hsub_t).integrableOn_Icc
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hii_r hii_lim]
  have hle : ‖∫ s in (0 : ℝ)..t, (f_seq r s - f_lim s)‖ ≤ ∫ _ in (0 : ℝ)..t, (ε / (t + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht0 ?_ intervalIntegrable_const
    refine Eventually.of_forall fun s hs ↦ ?_
    have hd := hM₀ r hr s (hsub_t ⟨hs.1.le, hs.2⟩)
    rw [dist_eq_norm, norm_sub_rev] at hd
    exact hd.le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
  calc ‖∫ s in (0 : ℝ)..t, (f_seq r s - f_lim s)‖
    _ ≤ (ε / (t + 1)) * t := hle
    _ < (ε / (t + 1)) * (t + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma tendsto_comp_of_tendstoUniformlyOn_closed {Y E : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup E] {T : ℝ}
    {S : Set Y} (hS_closed : IsClosed S) {Φ : Y → E} (hΦ : ContinuousOn Φ S)
    {y_seq : ℕ → ℝ → Y} {y_lim : ℝ → Y}
    (hy_lim_cont : ContinuousOn y_lim (Icc 0 T))
    (hy_unif : TendstoUniformlyOn y_seq y_lim atTop (Icc 0 T))
    (hy_mem : ∀ r, ∀ s ∈ Icc 0 T, y_seq r s ∈ S) :
    TendstoUniformlyOn (fun r s ↦ Φ (y_seq r s)) (fun s ↦ Φ (y_lim s)) atTop (Icc 0 T) := by
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_lim_cont
  set K : Set Y := Metric.closedBall 0 (max Ry 0 + 1) ∩ S
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).inter_right hS_closed
  have hΦ_uc : UniformContinuousOn Φ K :=
    hK_comp.uniformContinuousOn_of_continuous (hΦ.mono inter_subset_right)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hy_unif (min 1 δ) (lt_min zero_lt_one hδ_pos))
  refine eventually_atTop.mpr ⟨M₁, fun r hr s hs ↦ ?_⟩
  have hy_dist := hM₁ r hr s hs
  have h_lim_K : y_lim s ∈ K := ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRy s hs).trans (by linarith [le_max_left Ry 0]),
    hS_closed.mem_of_tendsto (hy_unif.tendsto_at hs) (Eventually.of_forall fun k ↦ hy_mem k s hs)⟩
  have h_r_K : y_seq r s ∈ K := ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_le : ‖y_seq r s - y_lim s‖ ≤ 1 := by
      rw [dist_eq_norm, norm_sub_rev] at hy_dist
      exact hy_dist.le.trans (min_le_left _ _)
    calc ‖y_seq r s‖ ≤ ‖y_lim s‖ + ‖y_seq r s - y_lim s‖ := by
          simpa only [add_sub_cancel] using norm_add_le (y_lim s) (y_seq r s - y_lim s)
      _ ≤ max Ry 0 + 1 := add_le_add ((hRy s hs).trans (le_max_left Ry 0)) hy_le,
    hy_mem r s hs⟩
  exact hδ (y_lim s) h_lim_K (y_seq r s) h_r_K (hy_dist.trans_le (min_le_right _ _))

private lemma dist_le_of_ordered_bound {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {f : ℝ → E} {ω : ℝ → ℝ}
    (hord : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖f t - f s‖ ≤ ω (t - s)) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ ω |t - s| := by
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s hs t ht hst
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]; exact hord t ht s hs hts

end Helpers

/-! ### Theorem 2.1: Bernoulli–Grönwall speed bound under smallness -/

section Theorem21

private lemma bernoulli_ode_upper_bound {m γ T α : ℝ}
    (hm : 0 < m) (hγ : 0 < γ) (hT : 0 < T) (hα : 0 ≤ α)
    (hsmall : (m / γ) * α * (Real.exp (γ * T / m) - 1) < 1)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_nn : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hy_le : ∀ t ∈ Icc 0 T, y t ≤ α + ∫ s in (0 : ℝ)..t, (y s ^ 2 + (γ / m) * y s)) :
    ∀ t ∈ Icc 0 T,
      y t ≤ Real.exp (γ * T / m) * α / (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) := by
  let yExt : ℝ → ℝ := IccExtend hT.le (fun r : Icc 0 T ↦ y r.1)
  have hyExt_cont : Continuous yExt :=
    Continuous.Icc_extend' (hy_cont.comp_continuous continuous_subtype_val Subtype.prop)
  let f : ℝ → ℝ := fun s ↦ yExt s ^ 2 + (γ / m) * yExt s
  have hf_cont : Continuous f := (hyExt_cont.pow 2).add (continuous_const.mul hyExt_cont)
  let z : ℝ → ℝ := fun t ↦ α + ∫ s in (0 : ℝ)..t, f s
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (f t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add α
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hz_0 : z 0 = α := by simp [z]
  have hf_eq : ∀ t ∈ Icc 0 T, f t = y t ^ 2 + (γ / m) * y t := fun t ht ↦ by
    dsimp only [f, yExt]; rw [IccExtend_of_mem hT.le (fun r : Icc 0 T ↦ y r.1) ht]
  have hz_eq : ∀ t ∈ Icc 0 T, z t = α + ∫ s in (0 : ℝ)..t, (y s ^ 2 + (γ / m) * y s) :=
    fun t ht ↦ by
      dsimp only [z]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; exact hf_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hy_le_z : ∀ t ∈ Icc 0 T, y t ≤ z t := fun t ht ↦ (hy_le t ht).trans_eq (hz_eq t ht).symm
  have hz_ge_α : ∀ t ∈ Icc 0 T, α ≤ z t := fun t ht ↦ by
    rw [hz_eq t ht]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (y s ^ 2 + (γ / m) * y s) :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦ by
        have hy_s := hy_nn s ⟨hs.1, hs.2.trans ht.2⟩; positivity
    linarith
  have hz_deriv_le : ∀ t ∈ Icc 0 T, f t ≤ z t ^ 2 + (γ / m) * z t := fun t ht ↦ by
    rw [hf_eq t ht]
    have hy0 := hy_nn t ht; have hyz := hy_le_z t ht
    have hgm : 0 ≤ γ / m := div_nonneg hγ.le hm.le
    nlinarith
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hz_nonpos : ∀ t ∈ Icc 0 T, z t ≤ 0 := by
      have hk_cont : ContinuousOn (fun s ↦ z s + γ / m) (Icc 0 T) :=
        hz_cont.continuousOn.add continuousOn_const
      have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hz_cont.continuousOn
        hk_cont.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs_mem ↦ by
          have hgm : 0 ≤ γ / m := div_nonneg hγ.le hm.le; linarith [hz_ge_α s hs_mem])
        (C := 0) fun t ht ↦ by
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hz_deriv s) (hf_cont.intervalIntegrable 0 t)
          have heq_int : z t = 0 + ∫ s in (0 : ℝ)..t, f s := by linarith [hz_0]
          rw [heq_int]; gcongr
          refine intervalIntegral.integral_mono_on ht.1 (hf_cont.intervalIntegrable 0 t)
            ((hk_cont.mul hz_cont.continuousOn).mono
              (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
            fun s hs ↦ ?_
          have hle := hz_deriv_le s ⟨hs.1, hs.2.trans ht.2⟩
          linarith [show (z s + γ / m) * z s = z s ^ 2 + (γ / m) * z s by ring]
      intro t ht; simpa using hgron t ht
    intro t ht
    have hconst0 :
        Real.exp (γ * T / m) * 0 / (1 - (m / γ) * 0 * (Real.exp (γ * T / m) - 1)) = 0 := by simp
    rw [hconst0]; exact (hy_le_z t ht).trans (hz_nonpos t ht)
  · intro t ht
    let g : ℝ → ℝ := fun s ↦ Real.exp ((γ / m) * s) / z s
    let g' : ℝ → ℝ := fun s ↦
      ((γ / m) * Real.exp ((γ / m) * s) * z s - Real.exp ((γ / m) * s) * f s) / (z s ^ 2)
    have hg_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt g (g' s) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hzs_ne : z s ≠ 0 := (lt_of_lt_of_le hα_pos (hz_ge_α s hsT)).ne'
      have hexp_d : HasDerivAt (fun r ↦ Real.exp ((γ / m) * r))
          ((γ / m) * Real.exp ((γ / m) * s)) s := by
        simpa only [id, mul_one, mul_comm] using ((hasDerivAt_id s).const_mul (γ / m)).exp
      exact HasDerivAt.div hexp_d (hz_deriv s) hzs_ne
    have hg'_cont : ContinuousOn g' (Icc 0 T) := by
      have hnum : Continuous (fun s ↦
          (γ / m) * Real.exp ((γ / m) * s) * z s - Real.exp ((γ / m) * s) * f s) :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          hz_cont).sub
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf_cont)
      exact hnum.continuousOn.div (hz_cont.pow 2).continuousOn fun s hs ↦
        pow_ne_zero 2 (lt_of_lt_of_le hα_pos (hz_ge_α s hs)).ne'
    have hg'_lo : ∀ s ∈ Icc 0 t, -Real.exp ((γ / m) * s) ≤ g' s := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hzs_pos : 0 < z s := lt_of_lt_of_le hα_pos (hz_ge_α s hsT)
      have hexp_pos : 0 < Real.exp ((γ / m) * s) := Real.exp_pos _
      have hf_bound := hz_deriv_le s hsT
      dsimp only [g']; rw [le_div_iff₀ (sq_pos_of_pos hzs_pos)]; nlinarith
    have hexp_anti : ∀ s : ℝ,
        HasDerivAt (fun r ↦ -(m / γ) * Real.exp ((γ / m) * r)) (-Real.exp ((γ / m) * s)) s :=
      fun s ↦ by
        have hd : HasDerivAt (fun r ↦ Real.exp ((γ / m) * r))
            ((γ / m) * Real.exp ((γ / m) * s)) s := by
          simpa only [id, mul_one, mul_comm] using ((hasDerivAt_id s).const_mul (γ / m)).exp
        refine (hd.const_mul (-(m / γ))).congr_deriv ?_; field_simp [hm.ne', hγ.ne']
    have hint_exp : (∫ s in (0 : ℝ)..t, -Real.exp ((γ / m) * s)) =
        -(m / γ) * (Real.exp ((γ / m) * t) - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hexp_anti s)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.intervalIntegrable
          0 t)]
      simp only [mul_zero, Real.exp_zero]; ring
    have hg'_ii : IntervalIntegrable g' volume 0 t :=
      (hg'_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hgt_ge : 1 / α - (m / γ) * (Real.exp (γ * T / m) - 1) ≤ g t := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_ii
      have hmono := intervalIntegral.integral_mono_on ht.1
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.intervalIntegrable 0 t)
        hg'_ii hg'_lo
      change (∫ s in (0 : ℝ)..t, -Real.exp ((γ / m) * s)) ≤ ∫ s in (0 : ℝ)..t, g' s at hmono
      have hg0 : g 0 = 1 / α := by simp [g, hz_0]
      have hexp_t_le : Real.exp ((γ / m) * t) ≤ Real.exp (γ * T / m) := by
        rw [show γ * T / m = (γ / m) * T by ring]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      have hmg_nn : 0 ≤ m / γ := div_nonneg hm.le hγ.le
      nlinarith
    have hden_pos : 0 < 1 - (m / γ) * α * (Real.exp (γ * T / m) - 1) := by linarith
    have hgt_ge' : (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) / α ≤
        Real.exp ((γ / m) * t) / z t := by
      have heq : 1 / α - (m / γ) * (Real.exp (γ * T / m) - 1) =
          (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) / α := by field_simp [hα_pos.ne']
      rwa [← heq]
    have hzt_pos : 0 < z t := lt_of_lt_of_le hα_pos (hz_ge_α t ht)
    have hzt_le : z t ≤ Real.exp ((γ / m) * t) * α /
        (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) / α * z t ≤
          Real.exp ((γ / m) * t) := (le_div_iff₀ hzt_pos).mp hgt_ge'
      have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
      have hcancel : α * ((1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) / α * z t) =
          z t * (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) := by field_simp [hα_pos.ne']
      linarith
    have hexp_t_le : Real.exp ((γ / m) * t) ≤ Real.exp (γ * T / m) := by
      rw [show γ * T / m = (γ / m) * T by ring]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    calc y t ≤ z t := hy_le_z t ht
      _ ≤ Real.exp ((γ / m) * t) * α / (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) := hzt_le
      _ ≤ Real.exp (γ * T / m) * α / (1 - (m / γ) * α * (Real.exp (γ * T / m) - 1)) := by
          gcongr

/-- **Theorem 2.1**: Under the smallness condition
`(m / γ) (V(0) + 2κT/m + 2M T^{1/2}) (exp(γT/m) - 1) < 1`, there exists a pathwise-unique
global Carathéodory solution `(x, v)` to `(2.1)` on `[0, T]` satisfying the tangent-bundle
invariant `(2.3)` and the explicit Bernoulli–Grönwall velocity bound `(2.4)`. -/
theorem secondOrder_existence_uniqueness_and_bounds {N d : ℕ} [NeZero N] {m γ κ T : ℝ}
    (hm : 0 < m) (hγ : 0 < γ) (hκ : 0 ≤ κ) (hT : 0 < T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hinit : IsTangentConfig x₀ v₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u)
    (hsmall : smallnessLHS m γ κ T v₀ u < 1) :
    ∃ x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsSecondOrderSol m γ κ T x₀ v₀ u x v ∧
      (∀ t ∈ Icc (0 : ℝ) T, IsTangentConfig (x t) (v t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, maxVelNorm (v t) ≤ velocityBoundConst m γ κ T v₀ u) ∧
      ∀ x' v' : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
        IsSecondOrderSol m γ κ T x₀ v₀ u x' v' →
        EqOn x' x (Icc (0 : ℝ) T) ∧ EqOn v' v (Icc (0 : ℝ) T) := by
  obtain ⟨x, v, hsol, htan, hvel_global, huniq⟩ :=
    secondOrder_existsUnique_global hm hγ.le hT hinit hu
  refine ⟨x, v, hsol, htan, fun t ht ↦ maxVelNorm_le fun i ↦ ?_, huniq⟩
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn
      ((isSecondOrderSol_iff m γ κ T x₀ v₀ u x v).mp hsol).2.1
    rwa [uIcc_of_le hT.le] at h
  have hy_cont : ContinuousOn (fun s ↦ ‖v s i‖) (Icc 0 T) :=
    ((continuous_apply i).comp_continuousOn hv_cont).norm
  have hy_le : ∀ s ∈ Icc 0 T, ‖v s i‖ ≤
      bernoulliAlpha m κ T v₀ u + ∫ r in (0 : ℝ)..s, (‖v r i‖ ^ 2 + (γ / m) * ‖v r i‖) := by
    intro s hs
    have h1 := hvel_global s hs i
    rw [abs_of_nonneg hκ, show (κ / m) * T = κ * T / m by ring] at h1
    have hv0_le : ‖v₀ i‖ ≤ maxVelNorm v₀ := norm_le_maxVelNorm v₀ i
    have hκ_le : κ * T / m ≤ 2 * κ * T / m := by
      have hκ_nn : 0 ≤ κ * T / m := by positivity
      calc κ * T / m = 1 * (κ * T / m) := (one_mul _).symm
        _ ≤ 2 * (κ * T / m) := mul_le_mul_of_nonneg_right (by norm_num) hκ_nn
        _ = 2 * κ * T / m := by ring
    have hu_le : Real.sqrt T * Real.sqrt (∫ r in (0 : ℝ)..T, ‖u i r‖ ^ 2) ≤
        2 * controlL2Max T u * Real.sqrt T := by
      have hM := sqrt_integral_norm_sq_le_controlL2Max T u i
      have hM_nn := controlL2Max_nonneg T u
      nlinarith [Real.sqrt_nonneg T]
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..s, (‖v r i‖ ^ 2 + (γ / m) * ‖v r i‖) :=
      intervalIntegral.integral_nonneg hs.1 fun r _ ↦ by positivity
    rw [bernoulliAlpha_def]; linarith
  rw [velocityBoundConst_def, smallnessLHS_def]
  exact bernoulli_ode_upper_bound hm hγ hT (bernoulliAlpha_nonneg hm.le hκ hT.le v₀ u)
    (by simpa only [smallnessLHS_def] using hsmall) hy_cont
    (fun s _ ↦ norm_nonneg _) hy_le t ht

end Theorem21

/-! ### Theorem 2.2: Direct-method existence of second-order optimal control -/

section Theorem22

private lemma norm_secondOrderVelRHS_le_of_sphere {N d : ℕ} {m γ κ B_v : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hBv : 0 ≤ B_v)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {x v : CoordFn N d} (hx : IsOnSphereConfig x) (hv : ∀ j, ‖v j‖ ≤ B_v) (i : Fin N) :
    ‖secondOrderVelRHS m γ κ u s x v i‖ ≤
      B_v ^ 2 + (γ / m) * B_v + 2 * (|κ| / m) + 2 * ∑ j : Fin N, ‖u j s‖ := by
  have hx' := (isOnSphereConfig_iff x).mp hx
  have h1 : ‖-(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i‖ ≤ B_v ^ 2 := by
    rw [hx' i, one_pow, div_one, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (sq_nonneg _), hx' i, mul_one]
    exact sq_le_sq' (by linarith [norm_nonneg (v i)]) (hv i)
  have h2 : ‖(γ / m) • v i‖ ≤ (γ / m) * B_v := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hγ hm.le)]
    exact mul_le_mul_of_nonneg_left (hv i) (div_nonneg hγ hm.le)
  have h3 : ‖(κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i)‖ ≤
      2 * (|κ| / m) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ / (m * N)| * ‖∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i)‖
      _ ≤ |κ / (m * N)| * ∑ j : Fin N, ‖x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |κ / (m * N)| * ∑ _j : Fin N, (2 : ℝ) := by
          gcongr with j _
          rw [hx' i, one_pow, div_one]
          calc ‖x j - ⟪x i, x j⟫_ℝ • x i‖
            _ ≤ ‖x j‖ + |⟪x i, x j⟫_ℝ| * 1 := by
                simpa [norm_smul, Real.norm_eq_abs, hx' i] using
                  norm_sub_le (x j) (⟪x i, x j⟫_ℝ • x i)
            _ ≤ 1 + (1 * 1) * 1 := by
                gcongr
                · exact (hx' j).le
                · exact (abs_real_inner_le_norm _ _).trans (by rw [hx' i, hx' j])
            _ = 2 := by norm_num
      _ ≤ 2 * (|κ| / m) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          by_cases hN : (N : ℝ) = 0
          · simp only [hN, mul_zero, zero_mul]
            exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg (abs_nonneg κ) hm.le)
          · rw [abs_div, abs_mul, abs_of_pos hm, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
            exact le_of_eq (by field_simp [hm.ne', hN])
  have h4 : ‖u i s - (⟪u i s, x i⟫_ℝ / ‖x i‖ ^ 2) • x i‖ ≤ 2 * ∑ j : Fin N, ‖u j s‖ := by
    rw [hx' i, one_pow, div_one]
    calc ‖u i s - ⟪u i s, x i⟫_ℝ • x i‖
      _ ≤ ‖u i s‖ + |⟪u i s, x i⟫_ℝ| * 1 := by
          simpa [norm_smul, Real.norm_eq_abs, hx' i] using
            norm_sub_le (u i s) (⟪u i s, x i⟫_ℝ • x i)
      _ ≤ ‖u i s‖ + (‖u i s‖ * 1) * 1 := by
          gcongr; exact (abs_real_inner_le_norm _ _).trans (by rw [hx' i])
      _ = 2 * ‖u i s‖ := by ring
      _ ≤ 2 * ∑ j : Fin N, ‖u j s‖ := by
          gcongr; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j s)) (Finset.mem_univ i)
  rw [secondOrderVelRHS_apply]
  calc ‖-(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i - (γ / m) • v i +
        (κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i) +
        (u i s - (⟪u i s, x i⟫_ℝ / ‖x i‖ ^ 2) • x i)‖
    _ ≤ ‖-(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i‖ + ‖(γ / m) • v i‖ +
        ‖(κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i)‖ +
        ‖u i s - (⟪u i s, x i⟫_ℝ / ‖x i‖ ^ 2) • x i‖ := by
        linarith [norm_add_le
          (-(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i - (γ / m) • v i +
            (κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i))
          (u i s - (⟪u i s, x i⟫_ℝ / ‖x i‖ ^ 2) • x i),
          norm_add_le (-(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i - (γ / m) • v i)
            ((κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i)),
          norm_sub_le (-(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i) ((γ / m) • v i)]
    _ ≤ B_v ^ 2 + (γ / m) * B_v + 2 * (|κ| / m) + 2 * ∑ j : Fin N, ‖u j s‖ := by linarith

private lemma secondOrderCost_eq_split {N d : ℕ} {T lam : ℝ} (hT : 0 ≤ T)
    {x : ℝ → CoordFn N d} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) :
    secondOrderCost T lam x u =
      (∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x t j - meanPos (x t)‖ ^ 2) +
        lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u i t‖ ^ 2) := by
  have hu' := (isAdmissibleControl_iff T u).mp hu
  rw [secondOrderCost_def, intervalIntegral.integral_const_mul ((N : ℝ)⁻¹),
    intervalIntegral.integral_const_mul ((N : ℝ)⁻¹),
    intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_norm_sq_of_memLp_two hT (hu' i)]

/-- **Theorem 2.2** (`\label{thmcon}`, unconditional global form): For `m > 0`, `γ ≥ 0`, `T > 0`,
`λ > 0`, and initial tangent-bundle configuration `(x₀, v₀) ∈ (T S^{d-1})^N`, there exists an
admissible control `u* ∈ L²([0, T]; ℝ^d)^N` and corresponding trajectory `(x*, v*)` solving `(2.1)`
that minimizes the second-order cost `(2.2)`. -/
theorem secondOrder_exists_optimal_control {N d : ℕ} {m γ κ T lam : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T) (hlam : 0 < lam)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hinit : IsTangentConfig x₀ v₀) :
    ∃ (u_star : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
      (x_star v_star : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleControl T u_star ∧
      IsSecondOrderSol m γ κ T x₀ v₀ u_star x_star v_star ∧
      ∀ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
        (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
        IsAdmissibleControl T u →
        IsSecondOrderSol m γ κ T x₀ v₀ u x v →
        secondOrderCost T lam x_star u_star ≤ secondOrderCost T lam x u := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · let u₀ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin d) := fun i ↦ Fin.elim0 i
    have hu₀ : IsAdmissibleControl T u₀ := (isAdmissibleControl_iff T u₀).mpr fun i ↦ Fin.elim0 i
    obtain ⟨x₀_sol, v₀_sol, hsol₀, _, _, _⟩ :=
      secondOrder_existsUnique_global (κ := κ) hm hγ hT hinit hu₀
    refine ⟨u₀, x₀_sol, v₀_sol, hu₀, hsol₀, fun u x _ _ _ ↦ ?_⟩
    simp [secondOrderCost_def]
  · have : NeZero N := ⟨hN_pos.ne'⟩
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let u₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    have hu₀ : IsAdmissibleControl T u₀ := (isAdmissibleControl_iff T u₀).mpr fun _ ↦ MemLp.zero
    obtain ⟨x₀_sol, v₀_sol, hsol₀, _, _, _⟩ :=
      secondOrder_existsUnique_global (κ := κ) hm hγ hT hinit hu₀
    let costs : Set ℝ :=
      {c : ℝ | ∃ (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (x v : ℝ → CoordFn N d),
        IsAdmissibleControl T u ∧ IsSecondOrderSol m γ κ T x₀ v₀ u x v ∧
        c = secondOrderCost T lam x u}
    have hcosts_ne : costs.Nonempty :=
      ⟨secondOrderCost T lam x₀_sol u₀, u₀, x₀_sol, v₀_sol, hu₀, hsol₀, rfl⟩
    have hcosts_bdd : BddBelow costs := ⟨0, by
      rintro _ ⟨u, x, _, _, _, rfl⟩; exact secondOrderCost_nonneg hT.le hlam.le x u⟩
    let J_star : ℝ := sInf costs
    have hJ_le : ∀ u x v, IsAdmissibleControl T u → IsSecondOrderSol m γ κ T x₀ v₀ u x v →
        J_star ≤ secondOrderCost T lam x u := fun u x v hu hx ↦
      csInf_le hcosts_bdd ⟨u, x, v, hu, hx, rfl⟩
    have hmin_seq : ∀ k : ℕ, ∃ (uk : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
        (xk vk : ℝ → CoordFn N d),
        IsAdmissibleControl T uk ∧ IsSecondOrderSol m γ κ T x₀ v₀ uk xk vk ∧
        secondOrderCost T lam xk uk < J_star + 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨c, ⟨uk, xk, vk, huk, hxk, rfl⟩, hc_lt⟩ :=
        exists_lt_of_csInf_lt hcosts_ne
          (lt_add_of_pos_right J_star (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨uk, xk, vk, huk, hxk, hc_lt⟩
    choose u_seq x_seq v_seq hu_adm hsol_seq hcost_lt using hmin_seq
    have htan_seq : ∀ k : ℕ, ∀ t ∈ Icc 0 T, IsTangentConfig (x_seq k t) (v_seq k t) := by
      intro k
      obtain ⟨_, _, _, htan, _, huniq⟩ :=
        secondOrder_existsUnique_global (κ := κ) hm hγ hT hinit (hu_adm k)
      intro t ht
      obtain ⟨hx_eq, hv_eq⟩ := huniq (x_seq k) (v_seq k) (hsol_seq k)
      rw [hx_eq ht, hv_eq ht]; exact htan t ht
    have hvel_seq_raw : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ i : Fin N,
        ‖v_seq k t i‖ ≤ ‖v₀ i‖ + (|κ| / m) * T +
          Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u_seq k i s‖ ^ 2) := by
      intro k
      obtain ⟨_, _, _, _, hvel, huniq⟩ :=
        secondOrder_existsUnique_global (κ := κ) hm hγ hT hinit (hu_adm k)
      intro t ht i
      obtain ⟨_, hv_eq⟩ := huniq (x_seq k) (v_seq k) (hsol_seq k)
      rw [hv_eq ht]; exact hvel t ht i
    let B : ℝ := (N : ℝ) / lam * (J_star + 1)
    have hu_bdd : ∀ k : ℕ, ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤ B := by
      intro k
      have hcost_k : secondOrderCost T lam (x_seq k) (u_seq k) ≤ J_star + 1 := by
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith [hcost_lt k]
      have hcost_eq := secondOrderCost_eq_split (lam := lam) hT.le (x := x_seq k) (hu_adm k)
      have hx_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_seq k t j - meanPos (x_seq k t)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hmul : lam * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤
          (N : ℝ) * (J_star + 1) := by
        have h1 : (N : ℝ)⁻¹ * (lam * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2) ≤
            J_star + 1 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hN.le
        rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h2
      dsimp only [B]; rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; exact hmul
    have hu_bdd_i : ∀ k : ℕ, ∀ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq k i t‖ ^ 2 ≤ max B 0 :=
      fun k i ↦ (Finset.single_le_sum
        (f := fun j : Fin N ↦ ∫ t in (0 : ℝ)..T, ‖u_seq k j t‖ ^ 2)
        (fun j _ ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans ((hu_bdd k).trans (le_max_left B 0))
    let B_v : ℝ := maxVelNorm v₀ + (|κ| / m) * T + Real.sqrt T * Real.sqrt (max B 0)
    have hBv_nn : 0 ≤ B_v := by have hv0 := maxVelNorm_nonneg v₀; positivity
    have hx_bdd_R : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖x_seq k t‖ ≤ 1 := fun k t ht ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
        (((isTangentConfig_iff _ _).mp (htan_seq k t ht)) i).1.le
    have hv_bdd_R : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖v_seq k t‖ ≤ B_v := fun k t ht ↦
      (pi_norm_le_iff_of_nonneg hBv_nn).mpr fun i ↦ by
        have h1 := hvel_seq_raw k t ht i; have h2 := norm_le_maxVelNorm v₀ i
        have h3 := Real.sqrt_le_sqrt (hu_bdd_i k i); nlinarith [Real.sqrt_nonneg T]
    have hsol_int : ∀ k : ℕ,
        ContinuousOn (x_seq k) (Icc 0 T) ∧ ContinuousOn (v_seq k) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x_seq k t = x₀ + ∫ s in (0 : ℝ)..t, v_seq k s) ∧
        (∀ t ∈ Icc 0 T, v_seq k t = v₀ + ∫ s in (0 : ℝ)..t,
          secondOrderVelRHS m γ κ (u_seq k) s (x_seq k s) (v_seq k s)) := fun k ↦
      (isSecondOrderSol_iff_integral_of_sphere hT.le (hu_adm k)
        (fun t ht ↦ (isOnSphereConfig_iff _).mpr fun i ↦
          (((isTangentConfig_iff _ _).mp (htan_seq k t ht)) i).1)).mp (hsol_seq k)
    let ω_x : ℝ → ℝ := fun r ↦ B_v * r
    have hx_mod : ∀ k : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖x_seq k t - x_seq k s‖ ≤ ω_x |t - s| :=
      fun k ↦ dist_le_of_ordered_bound fun s hs t ht hst ↦ by
        obtain ⟨_, hv_cont_k, hxeq_k, _⟩ := hsol_int k
        have hii1 : IntervalIntegrable (v_seq k) volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hv_cont_k.mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc
        have hii2 : IntervalIntegrable (v_seq k) volume s t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
            (hv_cont_k.mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
        have hdiff : x_seq k t - x_seq k s = ∫ τ in s..t, v_seq k τ := by
          rw [hxeq_k t ht, hxeq_k s hs, ← hsplit]; abel
        rw [hdiff]
        have hle := intervalIntegral.norm_integral_le_of_norm_le hst
          (Eventually.of_forall fun τ hτ ↦ hv_bdd_R k τ (Icc_subset_Icc hs.1 ht.2 ⟨hτ.1.le, hτ.2⟩))
          (intervalIntegrable_const (μ := volume))
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
        exact hle
    let C_v1 : ℝ := B_v ^ 2 + (γ / m) * B_v + 2 * (|κ| / m)
    let C_v2 : ℝ := 2 * (N : ℝ) * Real.sqrt (max B 0)
    let ω_v : ℝ → ℝ := fun r ↦ C_v1 * r + C_v2 * Real.sqrt r
    have hv_mod : ∀ k : ℕ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖v_seq k t - v_seq k s‖ ≤ ω_v |t - s| :=
      fun k ↦ dist_le_of_ordered_bound fun s hs t ht hst ↦ by
        obtain ⟨hx_cont_k, hv_cont_k, _, hveq_k⟩ := hsol_int k
        have hrhs_int := integrableOn_secondOrderVelRHS_of_sphere (m := m) (γ := γ) (κ := κ)
          hT.le (hu_adm k) hx_cont_k hv_cont_k
          (fun τ hτ ↦ (isOnSphereConfig_iff _).mpr fun i ↦
            (((isTangentConfig_iff _ _).mp (htan_seq k τ hτ)) i).1)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hrhs_int.mono_set (Icc_subset_Icc_right hs.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
            (hrhs_int.mono_set (Icc_subset_Icc hs.1 ht.2)))
        have hdiff : v_seq k t - v_seq k s =
            ∫ τ in s..t, secondOrderVelRHS m γ κ (u_seq k) τ (x_seq k τ) (v_seq k τ) := by
          rw [hveq_k t ht, hveq_k s hs, ← hsplit]; abel
        have hu_k := (isAdmissibleControl_iff T (u_seq k)).mp (hu_adm k)
        have hu_st : ∀ j : Fin N, IntervalIntegrable (fun τ ↦ ‖u_seq k j τ‖) volume s t :=
          fun j ↦ ((intervalIntegrable_of_memLp_two hT.le (hu_k j)).mono_set
            (by rw [uIcc_of_le hT.le, uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2)).norm
        have hsum_cs : (∫ τ in s..t, ∑ j : Fin N, ‖u_seq k j τ‖) ≤
            (N : ℝ) * Real.sqrt (max B 0) * Real.sqrt (t - s) := by
          rw [intervalIntegral.integral_finsetSum fun j _ ↦ hu_st j]
          calc ∑ j : Fin N, ∫ τ in s..t, ‖u_seq k j τ‖
            _ ≤ ∑ _j : Fin N, (Real.sqrt (t - s) * Real.sqrt (max B 0)) := by
                gcongr with j _
                exact (intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq
                  hs.1 hst ht.2 (hu_k j)).trans
                  (mul_le_mul_of_nonneg_left
                    (Real.sqrt_le_sqrt (hu_bdd_i k j)) (Real.sqrt_nonneg _))
            _ = (N : ℝ) * Real.sqrt (max B 0) * Real.sqrt (t - s) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [hdiff]
        calc ‖∫ τ in s..t, secondOrderVelRHS m γ κ (u_seq k) τ (x_seq k τ) (v_seq k τ)‖
          _ ≤ ∫ τ in s..t, (C_v1 + 2 * ∑ j : Fin N, ‖u_seq k j τ‖) :=
              intervalIntegral.norm_integral_le_of_norm_le hst
                (Eventually.of_forall fun τ hτ ↦
                  (pi_norm_le_iff_of_nonneg (by
                    have : 0 ≤ ∑ j : Fin N, ‖u_seq k j τ‖ :=
                      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
                    have : 0 ≤ C_v1 := by dsimp only [C_v1]; positivity
                    linarith)).mpr fun i ↦
                    norm_secondOrderVelRHS_le_of_sphere hm hγ hBv_nn (u_seq k) τ
                      ((isOnSphereConfig_iff _).mpr fun j ↦
                        (((isTangentConfig_iff _ _).mp
                          (htan_seq k τ (Icc_subset_Icc hs.1 ht.2 ⟨hτ.1.le, hτ.2⟩))) j).1)
                      (fun j ↦ (pi_norm_le_iff_of_nonneg hBv_nn).mp
                        (hv_bdd_R k τ (Icc_subset_Icc hs.1 ht.2 ⟨hτ.1.le, hτ.2⟩)) j) i)
                (intervalIntegrable_const.add
                  ((intervalIntegrable_finset_sum_fun fun j _ ↦ hu_st j).const_mul 2))
          _ = C_v1 * (t - s) + 2 * ∫ τ in s..t, ∑ j : Fin N, ‖u_seq k j τ‖ := by
              rw [intervalIntegral.integral_add intervalIntegrable_const
                ((intervalIntegrable_finset_sum_fun fun j _ ↦ hu_st j).const_mul 2),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
                mul_comm (t - s)]
          _ ≤ C_v1 * (t - s) + 2 * ((N : ℝ) * Real.sqrt (max B 0) * Real.sqrt (t - s)) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hsum_cs (by norm_num)) _
          _ = ω_v (t - s) := by dsimp only [ω_v, C_v2]; ring
    obtain ⟨φ, u_star, hφ_mono, hu_star_adm, hweak, hlsc⟩ :=
      exists_subseq_weak_tendsto_L2 hT.le hu_adm hu_bdd
    obtain ⟨ψ₁, x_star, hψ₁_mono, hx_star_cont, hx_unif₁⟩ :=
      exists_subseq_tendstoUniformlyOn_of_equicontinuous hT
        (continuous_const.mul continuous_id).continuousAt (by simp)
        (fun r ↦ (hsol_int (φ r)).1) (fun r t ht ↦ hx_bdd_R (φ r) t ht)
        (fun r s hs t ht ↦ hx_mod (φ r) s hs t ht)
    obtain ⟨ψ₂, v_star, hψ₂_mono, hv_star_cont, hv_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_of_equicontinuous hT
        ((continuous_const.mul continuous_id).add
          (continuous_const.mul Real.continuous_sqrt)).continuousAt (by simp)
        (fun r ↦ (hsol_int (φ (ψ₁ r))).2.1) (fun r t ht ↦ hv_bdd_R (φ (ψ₁ r)) t ht)
        (fun r s hs t ht ↦ hv_mod (φ (ψ₁ r)) s hs t ht)
    let χ : ℕ → ℕ := φ ∘ ψ₁ ∘ ψ₂
    have hχ_mono : StrictMono χ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
    have hx_unif : TendstoUniformlyOn (fun r ↦ x_seq (χ r)) x_star atTop (Icc 0 T) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        hψ₂_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hx_unif₁ ε hε)
    have hx_star_sphere : ∀ t ∈ Icc 0 T, IsOnSphereConfig (x_star t) := fun t ht ↦
      (isOnSphereConfig_iff _).mpr fun i ↦ by
        have hlim := (((continuous_apply i).tendsto (x_star t)).comp (hx_unif.tendsto_at ht)).norm
        dsimp only [Function.comp_apply] at hlim
        have hconst : (fun r ↦ ‖x_seq (χ r) t i‖) = fun _ ↦ (1 : ℝ) := by
          ext r; exact (((isTangentConfig_iff _ _).mp (htan_seq (χ r) t ht)) i).1
        rw [hconst] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hx_star_int : ∀ t ∈ Icc 0 T, x_star t = x₀ + ∫ s in (0 : ℝ)..t, v_star s := fun t ht ↦ by
      have heq_seq : (fun r ↦ x_seq (χ r) t) = fun r ↦ x₀ + ∫ s in (0 : ℝ)..t, v_seq (χ r) s := by
        funext r; exact (hsol_int (χ r)).2.2.1 t ht
      exact tendsto_nhds_unique (heq_seq ▸ hx_unif.tendsto_at ht)
        (tendsto_const_nhds.add (tendsto_intervalIntegral_of_tendstoUniformlyOn ht.1 ht.2
          (fun r ↦ (hsol_int (χ r)).2.1) hv_star_cont hv_unif))
    let S : Set (CoordFn N d × CoordFn N d) := {z | ∀ j : Fin N, (1 / 2 : ℝ) ≤ ‖z.1 j‖}
    have hS_closed : IsClosed S := by
      have heq : S = ⋂ j ∈ (Finset.univ : Finset (Fin N)),
          {z : CoordFn N d × CoordFn N d | (1 / 2 : ℝ) ≤ ‖z.1 j‖} := by ext z; simp [S]
      rw [heq]
      exact isClosed_biInter fun j _ ↦ isClosed_le continuous_const
        (continuous_norm.comp ((continuous_apply j).comp continuous_fst))
    have hzv_unif : TendstoUniformlyOn (fun r s ↦ (x_seq (χ r) s, v_seq (χ r) s))
        (fun s ↦ (x_star s, v_star s)) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff] at hx_unif hv_unif ⊢
      intro ε hε
      filter_upwards [hx_unif ε hε, hv_unif ε hε] with r hrx hrv s hs
      rw [Prod.dist_eq]; exact max_lt (hrx s hs) (hrv s hs)
    have hv_star_int : ∀ t ∈ Icc 0 T, v_star t =
        v₀ + ∫ s in (0 : ℝ)..t, secondOrderVelRHS m γ κ u_star s (x_star s) (v_star s) := by
      intro t ht
      have hlim_rhs : Tendsto
          (fun r ↦ v₀ + ∫ s in (0 : ℝ)..t,
            secondOrderVelRHS m γ κ (u_seq (χ r)) s (x_seq (χ r) s) (v_seq (χ r) s)) atTop
          (𝓝 (v₀ + ∫ s in (0 : ℝ)..t, secondOrderVelRHS m γ κ u_star s (x_star s) (v_star s))) := by
        refine tendsto_const_nhds.add (tendsto_pi_nhds.mpr fun i ↦ ?_)
        let Φ : CoordFn N d × CoordFn N d → EuclideanSpace ℝ (Fin d) := fun z ↦
          -(‖z.2 i‖ ^ 2 / ‖z.1 i‖ ^ 2) • z.1 i - (γ / m) • z.2 i +
            (κ / (m * N)) • ∑ j : Fin N, (z.1 j - (⟪z.1 i, z.1 j⟫_ℝ / ‖z.1 i‖ ^ 2) • z.1 i)
        have hΦ_cont : ContinuousOn Φ S := by
          have hne : ∀ z ∈ S, ‖z.1 i‖ ^ 2 ≠ 0 := fun z hz ↦ pow_ne_zero 2 (by linarith [hz i])
          have hx1i : ContinuousOn (fun z : CoordFn N d × CoordFn N d ↦ z.1 i) S :=
            ((continuous_apply i).comp continuous_fst).continuousOn
          have hv2i : ContinuousOn (fun z : CoordFn N d × CoordFn N d ↦ z.2 i) S :=
            ((continuous_apply i).comp continuous_snd).continuousOn
          refine (((hv2i.norm.pow 2).div (hx1i.norm.pow 2) hne).neg.smul hx1i).sub
            ((continuousOn_const (c := γ / m)).smul hv2i) |>.add
            ((continuousOn_const (c := κ / (m * N))).smul
              (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_))
          have hx1j : ContinuousOn (fun z : CoordFn N d × CoordFn N d ↦ z.1 j) S :=
            ((continuous_apply j).comp continuous_fst).continuousOn
          exact hx1j.sub (((hx1i.inner (𝕜 := ℝ) hx1j).div (hx1i.norm.pow 2) hne).smul hx1i)
        have hΦ_unif := tendsto_comp_of_tendstoUniformlyOn_closed hS_closed hΦ_cont
          (hx_star_cont.prodMk hv_star_cont) hzv_unif fun r s hs j ↦ by
            rw [(((isTangentConfig_iff _ _).mp (htan_seq (χ r) s hs)) j).1]; norm_num
        have hrew : ∀ (w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (x v : ℝ → CoordFn N d),
            ContinuousOn x (Icc 0 T) → ContinuousOn v (Icc 0 T) →
            (∀ s ∈ Icc 0 T, IsOnSphereConfig (x s)) → IsAdmissibleControl T w →
            (∫ s in (0 : ℝ)..t, secondOrderVelRHS m γ κ w s (x s) (v s)) i =
              (∫ s in (0 : ℝ)..t, Φ (x s, v s)) +
                ∫ s in (0 : ℝ)..t, (w i s - ⟪w i s, x s i⟫_ℝ • x s i) := by
          intro w x v hxc hvc hsp hw
          have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
          have hii_vec : IntervalIntegrable (fun s ↦ secondOrderVelRHS m γ κ w s (x s) (v s))
              volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((integrableOn_secondOrderVelRHS_of_sphere (m := m) (γ := γ) (κ := κ)
                hT.le hw hxc hvc hsp).mono_set hsub_t)
          have hii_Φ : IntervalIntegrable (fun s ↦ Φ (x s, v s)) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((hΦ_cont.comp (hxc.prodMk hvc) fun s hs j ↦ by
                rw [(isOnSphereConfig_iff _).mp (hsp s hs) j]; norm_num).mono
                hsub_t).integrableOn_Icc
          have hii_u : IntervalIntegrable (fun s ↦ w i s - ⟪w i s, x s i⟫_ℝ • x s i) volume 0 t :=
            (intervalIntegrable_of_memLp_two hT.le (memLp_sphereProj i hxc hsp hw)).mono_set
              (by rw [uIcc_of_le hT.le, uIcc_of_le ht.1]; exact hsub_t)
          rw [eval_intervalIntegral_fin hii_vec i, ← intervalIntegral.integral_add hii_Φ hii_u]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs
          have hxi1 : ‖x s i‖ = 1 := (isOnSphereConfig_iff _).mp (hsp s ⟨hs.1, hs.2.trans ht.2⟩) i
          simp [Φ, secondOrderVelRHS_apply, hxi1]
        simp_rw [hrew _ _ _ (hsol_int (χ _)).1 (hsol_int (χ _)).2.1
          (fun s hs ↦ (isOnSphereConfig_iff _).mpr fun j ↦
            (((isTangentConfig_iff _ _).mp (htan_seq (χ _) s hs)) j).1) (hu_adm (χ _))]
        rw [hrew u_star x_star v_star hx_star_cont hv_star_cont hx_star_sphere hu_star_adm]
        exact (tendsto_intervalIntegral_of_tendstoUniformlyOn ht.1 ht.2
          (fun r ↦ hΦ_cont.comp ((hsol_int (χ r)).1.prodMk (hsol_int (χ r)).2.1) fun s hs j ↦ by
            rw [(((isTangentConfig_iff _ _).mp (htan_seq (χ r) s hs)) j).1]; norm_num)
          (hΦ_cont.comp (hx_star_cont.prodMk hv_star_cont) fun s hs j ↦ by
            rw [(isOnSphereConfig_iff _).mp (hx_star_sphere s hs) j]; norm_num)
          hΦ_unif).add (tendsto_intervalIntegral_sphereProj_of_weak_tendsto hT.le
            (fun r ↦ (hsol_int (χ r)).1) hx_star_cont hx_unif
            (fun r ↦ hu_adm (χ r)) (fun r j ↦ hu_bdd_i (χ r) j) hu_star_adm
            (fun g hg ↦ (hweak g hg).comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop) i ht)
      have heq_seq : (fun r ↦ v_seq (χ r) t) = fun r ↦ v₀ + ∫ s in (0 : ℝ)..t,
          secondOrderVelRHS m γ κ (u_seq (χ r)) s (x_seq (χ r) s) (v_seq (χ r) s) := by
        funext r; exact (hsol_int (χ r)).2.2.2 t ht
      exact tendsto_nhds_unique (heq_seq ▸ hv_unif.tendsto_at ht) hlim_rhs
    have hstar_sol : IsSecondOrderSol m γ κ T x₀ v₀ u_star x_star v_star :=
      (isSecondOrderSol_iff_integral_of_sphere hT.le hu_star_adm hx_star_sphere).mpr
        ⟨hx_star_cont, hv_star_cont, hx_star_int, hv_star_int⟩
    refine ⟨u_star, x_star, v_star, hu_star_adm, hstar_sol, fun u x v hu hx ↦ ?_⟩
    suffices hle_star : secondOrderCost T lam x_star u_star ≤ J_star from
      hle_star.trans (hJ_le u x v hu hx)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcons_lim := tendsto_integral_consensus_cost_of_tendstoUniformlyOn hT.le
      (fun r ↦ (hsol_int (χ r)).1) hx_star_cont hx_unif
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hcons_lim (ε / 3) (by positivity)
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
      ((hψ₁_mono.comp hψ₂_mono).tendsto_atTop.eventually
        (hlsc (ε * (N : ℝ) / (3 * lam)) (by positivity)))
    obtain ⟨R₃, hR₃⟩ := Filter.eventually_atTop.mp
      (hχ_mono.tendsto_atTop.eventually (eventually_atTop.mpr ⟨Nat.ceil (3 / ε), fun _ hk ↦ hk⟩))
    let r : ℕ := max R₁ (max R₂ R₃)
    have hcost_star_eq := secondOrderCost_eq_split (lam := lam) hT.le (x := x_star) hu_star_adm
    have hcost_r_eq := secondOrderCost_eq_split (lam := lam) hT.le (x := x_seq (χ r)) (hu_adm (χ r))
    have hcost_r_lt := hcost_lt (χ r)
    have hcons_r :
        (∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_star t j - meanPos (x_star t)‖ ^ 2) ≤
        (∫ t in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_seq (χ r) t j - meanPos (x_seq (χ r) t)‖ ^ 2) + ε / 3 := by
      have hd := hR₁ r (le_max_left _ _)
      rw [Real.dist_eq, abs_sub_lt_iff] at hd; linarith
    have hu_lsc_r :
        lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_star i t‖ ^ 2) ≤
        lam * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_seq (χ r) i t‖ ^ 2) + ε / 3 := by
      have h1 := hR₂ r ((le_max_left _ _).trans (le_max_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam * (N : ℝ)⁻¹)
      have hcancel : lam * (N : ℝ)⁻¹ * (ε * (N : ℝ) / (3 * lam)) = ε / 3 := by
        field_simp [hlam.ne', hN.ne']
      have hidx : φ ((ψ₁ ∘ ψ₂) r) = χ r := rfl
      rw [hidx] at h2; linarith
    have hinv_le : 1 / ((χ r : ℝ) + 1) ≤ ε / 3 := by
      have hceil : 3 / ε ≤ (χ r : ℝ) :=
        Nat.ceil_le.mp (hR₃ r ((le_max_right _ _).trans (le_max_right _ _)))
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith [div_mul_cancel₀ (3 : ℝ) hε.ne']
    linarith

end Theorem22

/-! ### Non-vacuity witness for Theorems 2.1 and 2.2 -/

section NonVacuity

/-- Concrete non-vacuity witness on `T S¹` (`N = 2, d = 2`, `m = γ = κ = λ = 1`, `T = 1 / 4`),
verifying that `(x₀, v₀) = ((e₀, e₁), (e₁, -e₀))` and `u = 0` jointly satisfy `IsTangentConfig`,
`IsAdmissibleControl`, the smallness condition `smallnessLHS < 1`, and the conclusions of
Theorems 2.1 and 2.2. -/
theorem secondOrder_nonvacuity_witness :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
    let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 1 (1 : ℝ), -EuclideanSpace.single 0 (1 : ℝ)]
    let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    IsTangentConfig x₀ v₀ ∧
      IsAdmissibleControl (1 / 4) u ∧
      smallnessLHS 1 1 1 (1 / 4) v₀ u < 1 ∧
      (∃ x v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2),
        IsSecondOrderSol 1 1 1 (1 / 4) x₀ v₀ u x v ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 4), IsTangentConfig (x t) (v t)) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 4), maxVelNorm (v t) ≤ velocityBoundConst 1 1 1 (1 / 4) v₀ u) ∧
        ∀ x' v' : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2),
          IsSecondOrderSol 1 1 1 (1 / 4) x₀ v₀ u x' v' →
          EqOn x' x (Icc (0 : ℝ) (1 / 4)) ∧ EqOn v' v (Icc (0 : ℝ) (1 / 4))) ∧
      ∃ (u_star : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
        (x_star v_star : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
        IsAdmissibleControl (1 / 4) u_star ∧
        IsSecondOrderSol 1 1 1 (1 / 4) x₀ v₀ u_star x_star v_star ∧
        ∀ (u' : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
          (x' v' : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
          IsAdmissibleControl (1 / 4) u' →
          IsSecondOrderSol 1 1 1 (1 / 4) x₀ v₀ u' x' v' →
          secondOrderCost (1 / 4) 1 x_star u_star ≤ secondOrderCost (1 / 4) 1 x' u' := by
  dsimp only
  have htan : IsTangentConfig
      (![EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)])
      (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]) := by
    rw [isTangentConfig_iff]
    intro i
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  have hadm : IsAdmissibleControl (1 / 4)
      (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 2))) :=
    (isAdmissibleControl_iff _ _).mpr fun _ ↦ MemLp.zero
  have hsmall : smallnessLHS 1 1 1 (1 / 4)
      (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ), -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)])
      (fun _ _ ↦ 0) < 1 := by
    have hv0_norm :
        maxVelNorm (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]) = 1 := by
      apply le_antisymm
      · refine maxVelNorm_le fun i ↦ ?_; fin_cases i <;> simp
      · simpa using norm_le_maxVelNorm
          (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
            -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]) (0 : Fin 2)
    have hM0 : controlL2Max (1 / 4)
        (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 2))) = 0 := by
      apply le_antisymm
      · rw [controlL2Max_def]
        refine Finset.sup'_le _ _ fun i _ ↦ ?_; simp
      · exact controlL2Max_nonneg _ _
    have hexp_lo : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hexp_hi : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hexp_lo
      rw [inv_inv] at h
      linarith
    rw [smallnessLHS_def, bernoulliAlpha_def, hv0_norm, hM0]
    nlinarith
  exact ⟨htan, hadm, hsmall,
    secondOrder_existence_uniqueness_and_bounds zero_lt_one zero_lt_one zero_le_one
      (by norm_num) htan hadm hsmall,
    secondOrder_exists_optimal_control zero_lt_one zero_le_one (by norm_num) zero_lt_one htan⟩

end NonVacuity

end Papers.arxiv_2208_05281
