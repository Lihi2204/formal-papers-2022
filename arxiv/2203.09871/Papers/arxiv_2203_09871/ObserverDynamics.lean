module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.WeissRegularity
public import Papers.arxiv_2203_09871.ClosedLoopWellPosed

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Output-Injection Regularity and Semigroup Construction for the Observer Controller

First half of the operator-theoretic construction for the observer-based dynamic error feedback
controller (`\eqref{eq:maincontroller}`, Theorem 3.2) of Paunonen and Humaloja (2022),
*On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v1`):

- Output-injection regularity on `FeedbackStabilizable`: continuity and multi-step $L^2$ bounds
  for `outputInjectionInputMap`, closed-graph boundedness of $C_\Lambda$ on $D(A_L)$,
  admissibility of $C_\Lambda|_{D(A_L)}$ for $(T_L, -L, 0)$, homogeneous weak PDE equation, and
  uniqueness of weak solutions of $\dot{d} = (A + L C_\Lambda) d$.
- `generalObserverController`: concrete construction of `AbstractController (WithLp 2 (Z0 × X)) U Y`
  via `exists_volterraFixedPoint` from any bounded internal model `(G_1, G_2)` and gains
  `(K_1, K_2, L)`, together with Volterra output regularity and unforced unit-interval $L^2$ bounds.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Hilbert Direct-Sum Norm, Duhamel, and Right-Hand Integral Average Helpers -/

section BasicHelpers

theorem ofReal_smul_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (x : E) : (c : ℂ) • x = c • x :=
  algebraMap_smul ℂ c x

theorem tendsto_nhdsWithin_Ioi_unique {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} {a b : E}
    (ha : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds a))
    (hb : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds b)) : a = b :=
  @tendsto_nhds_unique E ℝ _ _ f (nhdsWithin 0 (Ioi 0)) a b (nhdsWithin_Ioi_neBot le_rfl) ha hb

theorem integral_add3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f g h : ℝ → E}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ s, (f s + g s + h s) ∂μ) = (∫ s, f s ∂μ) + (∫ s, g s ∂μ) + ∫ s, h s ∂μ := by
  have hfg : Integrable (fun s ↦ f s + g s) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

theorem integral_sub3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f g h : ℝ → E}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ s, (f s - g s - h s) ∂μ) = (∫ s, f s ∂μ) - (∫ s, g s ∂μ) - ∫ s, h s ∂μ := by
  have hfg : Integrable (fun s ↦ f s - g s) μ := hf.sub hg
  rw [integral_sub hfg hh, integral_sub hf hg]

theorem integral_sub4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f g h k : ℝ → E}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ) :
    (∫ s, (f s - g s - h s - k s) ∂μ) =
      (∫ s, f s ∂μ) - (∫ s, g s ∂μ) - (∫ s, h s ∂μ) - ∫ s, k s ∂μ := by
  have hfgh : Integrable (fun s ↦ f s - g s - h s) μ :=
    (show Integrable (fun s ↦ f s - g s) μ from hf.sub hg).sub hh
  rw [integral_sub hfgh hk, integral_sub3 hf hg hh]

section WithLp2Helpers

variable {A B : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

theorem withLp2_prod_norm_sq (w : WithLp 2 (A × B)) :
    ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 := by
  have h := congrArg RCLike.re (WithLp.prod_inner_apply (𝕜 := ℂ) w w)
  simpa only [map_add, inner_self_eq_norm_sq] using h

theorem withLp2_norm_fst_le (w : WithLp 2 (A × B)) : ‖(WithLp.ofLp w).1‖ ≤ ‖w‖ := by
  have hsq := withLp2_prod_norm_sq w
  nlinarith [norm_nonneg w, norm_nonneg (WithLp.ofLp w).1, sq_nonneg ‖(WithLp.ofLp w).2‖]

theorem withLp2_norm_snd_le (w : WithLp 2 (A × B)) : ‖(WithLp.ofLp w).2‖ ≤ ‖w‖ := by
  have hsq := withLp2_prod_norm_sq w
  nlinarith [norm_nonneg w, norm_nonneg (WithLp.ofLp w).2, sq_nonneg ‖(WithLp.ofLp w).1‖]

theorem withLp2_norm_toLp_le (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq := withLp2_prod_norm_sq (WithLp.toLp 2 (a, b))
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, b)), norm_nonneg a, norm_nonneg b]

theorem withLp2_norm_zero_snd (b : B) : ‖(WithLp.toLp 2 ((0 : A), b))‖ = ‖b‖ := by
  have hsq := withLp2_prod_norm_sq (WithLp.toLp 2 ((0 : A), b))
  simp only [norm_zero, sq] at hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : A), b)), norm_nonneg b]

end WithLp2Helpers

theorem duhamelIntegral_zero_fun {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear) (t : ℝ) :
    duhamelIntegral S (fun _ ↦ (0 : Z)) t = 0 := by
  simpa only [zero_smul] using duhamelIntegral_smul S hS t 0 (fun _ ↦ (0 : Z))

theorem linearPMap_apply_of_eq {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {P Q : Z →ₗ.[ℂ] Z} (h : P = Q) (x : P.domain) (hxQ : (x : Z) ∈ Q.domain) :
    P x = Q ⟨(x : Z), hxQ⟩ := by
  subst h; rfl

theorem ofBounded_complexGenerator_apply {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] [CompleteSpace Z] (G1 : Z →L[ℂ] Z)
    (hcl : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (G1.restrictScalars ℝ)).IsComplexLinear)
    (x : ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (G1.restrictScalars ℝ)).complexGenerator hcl).domain) :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (G1.restrictScalars ℝ)).complexGenerator hcl x = G1 (x : Z) :=
  linearPMap_apply_of_eq ((ofBounded_complexLinear_and_generator G1).2 hcl) x trivial

section MildStateHelpers

variable {Z U Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (ctrl : AbstractController Z U Y)

@[simp]
theorem mildState_zero_time (z0 : Z) (e : ℝ → Y) : ctrl.mildState z0 e 0 = z0 := by
  rw [ctrl.mildState_eq_duhamel, duhamelIntegral_zero_time, add_zero,
    ctrl.semigroup.realOperator_zero, ContinuousLinearMap.id_apply]

theorem mildState_zero_input (z0 : Z) (t : ℝ) :
    ctrl.mildState z0 0 t = ctrl.semigroup.realOperator t z0 := by
  rw [ctrl.mildState_eq_duhamel]
  simp only [Pi.zero_apply, map_zero, duhamelIntegral_zero_fun _ ctrl.isComplexLinear, add_zero]

theorem mildState_zero_state (e : ℝ → Y) (t : ℝ) :
    ctrl.mildState 0 e t = duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t := by
  rw [ctrl.mildState_eq_duhamel, map_zero, zero_add]

theorem mildState_add_zero_state (z0 : Z) (e : ℝ → Y) (t : ℝ) :
    ctrl.mildState z0 e t = ctrl.semigroup.realOperator t z0 + ctrl.mildState 0 e t := by
  rw [ctrl.mildState_eq_duhamel, mildState_zero_state]

end MildStateHelpers

/-- Right-hand integral average limit at $0$: if $f : \mathbb{R} \to E$ is continuous on
$[0, \infty)$, then $\lim_{h \to 0^+} \frac{1}{h} \int_{Ioc\ 0\ h} f(s)\,ds = f(0)$. -/
theorem tendsto_average_right_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) :
    Tendsto (fun h : ℝ ↦ (1 / h) • ∫ s in Ioc 0 h, f s) (nhdsWithin 0 (Ioi 0)) (nhds (f 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc0 : ContinuousWithinAt f (Ici 0) 0 := hf 0 self_mem_Ici
  have hev := (Metric.tendsto_nhds.mp hc0.tendsto) (ε / 2) (by positivity)
  obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := min (δ0 / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with h hh_pos hh_lt
  have hh_gt : 0 < h := hh_pos
  have hint_f : IntegrableOn f (Ioc 0 h) volume :=
    ((hf.mono (Icc_subset_Ici_self : Icc 0 h ⊆ Ici 0)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_c : IntegrableOn (fun _ ↦ f 0) (Ioc 0 h) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hconst_int : (1 / h) • ∫ _ in Ioc 0 h, f 0 = f 0 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hh_gt.le, smul_smul, one_div_mul_cancel hh_gt.ne', one_smul]
  rw [dist_eq_norm, ← hconst_int, ← smul_sub, ← integral_sub hint_f hint_c, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hm : (∫ s in Ioc 0 h, ‖f s - f 0‖) ≤ ∫ _ in Ioc 0 h, (ε / 2) := by
    refine integral_mono_ae (hint_f.sub hint_c).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem : s ∈ Metric.ball (0 : ℝ) δ0 ∩ Ici 0 := by
      refine ⟨?_, hs.1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      have : δ ≤ δ0 / 2 := min_le_left _ _
      have : h < δ := hh_lt
      linarith [hs.2]
    have hd := hδ0_sub hs_mem
    simp only [Set.mem_ofPred_eq, dist_eq_norm] at hd
    exact hd.le
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hh_gt.le, smul_eq_mul] at hm
  calc (1 / h) * ‖∫ s in Ioc 0 h, (f s - f 0)‖
      ≤ (1 / h) * ∫ s in Ioc 0 h, ‖f s - f 0‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / h) * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε / 2 := by field_simp [hh_gt.ne']
    _ < ε := half_lt_self hε

/-- If $f : \mathbb{R} \to E$ is continuous on $[0, \infty)$ and $\int_{Ioc\ 0\ t} f(s)\,ds = 0$
for all $t \ge 0$, then $f(t) = 0$ for all $t \ge 0$. -/
theorem eqOn_zero_of_integral_Ioc_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0))
    (hint0 : ∀ t : ℝ, 0 ≤ t → ∫ s in Ioc 0 t, f s = 0) :
    EqOn f 0 (Ici 0) := by
  intro t0 ht0
  have ht0_nn : 0 ≤ t0 := ht0
  have hf_sh : ContinuousOn (fun s ↦ f (t0 + s)) (Ici 0) :=
    hf.comp ((continuous_const.add continuous_id : Continuous fun s : ℝ ↦ t0 + s).continuousOn)
      (fun s (hs : 0 ≤ s) ↦ add_nonneg ht0_nn hs)
  have hlim1 := tendsto_average_right_zero hf_sh
  simp only [add_zero] at hlim1
  have hlim0 : Tendsto (fun h : ℝ ↦ (1 / h) • ∫ s in Ioc 0 h, f (t0 + s))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh_pos
    have hh_gt : 0 < h := hh_pos
    have hi1 : IntervalIntegrable f volume 0 t0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_nn).mpr
        (((hf.mono (Icc_subset_Ici_self : Icc 0 t0 ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
    have hi2 : IntervalIntegrable f volume t0 (t0 + h) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (((hf.mono (Icc_subset_Ici_self : Icc 0 (t0 + h) ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht0_nn le_rfl)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [intervalIntegral.integral_of_le ht0_nn,
      intervalIntegral.integral_of_le (add_nonneg ht0_nn hh_gt.le),
      hint0 t0 ht0_nn, hint0 (t0 + h) (add_nonneg ht0_nn hh_gt.le), zero_add] at hsplit
    have hsh := intervalIntegral.integral_comp_add_right f t0 (a := 0) (b := h)
    have hcomm : (fun s ↦ f (s + t0)) = fun s ↦ f (t0 + s) := funext fun s ↦ add_comm s t0 ▸ rfl
    rw [zero_add, add_comm h t0, hcomm] at hsh
    rw [← intervalIntegral.integral_of_le hh_gt.le, hsh, hsplit, smul_zero]
  exact tendsto_nhdsWithin_Ioi_unique hlim1 hlim0

end BasicHelpers

/-! ### 2. Output-Injection Regularity and Uniqueness on `FeedbackStabilizable` -/

namespace FeedbackStabilizable

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

@[simp]
theorem outputInjectionInputMap_zero_time (u : ℝ → U) :
    stab.outputInjectionInputMap 0 u = 0 :=
  stab.outputInjectionInputMap_nonpos u le_rfl

theorem outputInjectionInputMap_zero_fun (t : ℝ) :
    stab.outputInjectionInputMap t (fun _ ↦ 0) = 0 := by
  simpa only [zero_smul] using stab.outputInjectionInputMap_smul t 0 MemL2Loc.zero

theorem outputInjectionInputMap_sub (t : ℝ) {u1 u2 : ℝ → U}
    (hu1 : MemL2Loc u1) (hu2 : MemL2Loc u2) :
    stab.outputInjectionInputMap t (fun s ↦ u1 s - u2 s) =
      stab.outputInjectionInputMap t u1 - stab.outputInjectionInputMap t u2 := by
  have hneg : stab.outputInjectionInputMap t (fun s ↦ -u2 s) =
      -stab.outputInjectionInputMap t u2 := by
    simpa only [neg_one_smul] using stab.outputInjectionInputMap_smul t (-1) hu2
  have hadd := stab.outputInjectionInputMap_add t hu1 hu2.neg
  simpa only [sub_eq_add_neg, hneg] using hadd

/-- Continuity of $t \mapsto \Phi_{L, t} u$ on $[0, \infty)$ for $u \in L^2_{\mathrm{loc}}$. -/
theorem outputInjectionInputMap_continuousOn {u : ℝ → U} (hu : MemL2Loc u) :
    ContinuousOn (fun t ↦ stab.outputInjectionInputMap t u) (Ici 0) := by
  obtain ⟨C_in, _, hbound⟩ := stab.outputInjectionInputMap_bound_unit
  intro t0 ht0
  have ht0_nn : 0 ≤ t0 := Set.mem_Ici.mp ht0
  have hint_big : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 (t0 + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hu.2 (t0 + 1) (by linarith))
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) (Icc 0 (t0 + 1)) := by
    have hi_on : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (uIcc 0 (t0 + 1)) volume := by
      rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
      exact hu.2 (t0 + 1) (by linarith)
    rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
    exact intervalIntegral.continuousOn_primitive_interval hi_on
  rcases ht0_nn.eq_or_lt with rfl | ht0_pos
  · rw [ContinuousWithinAt, stab.outputInjectionInputMap_zero_time, Metric.tendsto_nhds]
    intro ε hε
    have hc0 : ContinuousWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) (Icc 0 1) 0 := by
      have hmem0 : (0 : ℝ) ∈ Icc 0 (0 + 1) := ⟨le_rfl, by norm_num⟩
      simpa only [zero_add] using hprim_cont 0 hmem0
    have hc0' : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have h1 : nhdsWithin (0 : ℝ) (Ici 0) ≤ nhdsWithin 0 (Icc 0 1) :=
        nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
          ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)
      simpa only [intervalIntegral.integral_same] using hc0.tendsto.mono_left h1
    have hε2 : 0 < (ε / (C_in + 1)) ^ 2 := by positivity
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      Metric.tendsto_nhds.mp hc0' ((ε / (C_in + 1)) ^ 2) hε2] with t ht_nn ht_lt1 ht_int
    rw [dist_zero_right]
    rw [intervalIntegral.integral_of_le ht_nn, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at ht_int
    have hb := hbound ht_nn ht_lt1.le hu
    have hsq : ‖stab.outputInjectionInputMap t u‖ ^ 2 < ε ^ 2 := by
      calc ‖stab.outputInjectionInputMap t u‖ ^ 2
          ≤ C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := hb
        _ ≤ (C_in + 1) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
        _ < (C_in + 1) ^ 2 * (ε / (C_in + 1)) ^ 2 :=
            mul_lt_mul_of_pos_left ht_int (by positivity)
        _ = ε ^ 2 := by field_simp [(by positivity : C_in + 1 ≠ 0)]
    nlinarith [norm_nonneg (stab.outputInjectionInputMap t u)]
  · apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_at_t0 : ContinuousAt (fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) t0 :=
      (hprim_cont t0 ⟨ht0_pos.le, by linarith⟩).continuousAt
        (Icc_mem_nhds ht0_pos (by linarith))
    let η : ℝ := (ε / (3 * (C_in + 1))) ^ 2 / 2
    have hη : 0 < η := by positivity
    obtain ⟨r0, hr0_pos, hr0_int⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcont_at_t0.tendsto η hη)
    let δ : ℝ := min (min (t0 / 2) (1 / 3)) (r0 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    have hδ_le_t0 : δ ≤ t0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_third : δ ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_lt_r0 : δ < r0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let a : ℝ := t0 - δ
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith
    have ha_dist : dist a t0 < r0 := by
      rw [Real.dist_eq]; dsimp [a]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_r0
    have htail_small : ∀ {t : ℝ}, a ≤ t → t ≤ t0 + δ →
        ‖stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a))‖ < ε / 3 := by
      intro t hta htt0
      have ht_dist : dist t t0 < r0 := by
        rw [Real.dist_eq, abs_lt]; constructor <;> dsimp [a] at hta <;> linarith
      have hsh : (∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2) = ∫ s in a..t, ‖u s‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hta)]
        simpa only [zero_add, sub_add_cancel] using
          intervalIntegral.integral_comp_add_right (fun s ↦ ‖u s‖ ^ 2) a (a := 0) (b := t - a)
      have ha_sub : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 a := by
        refine hint_big.mono_set ?_
        rw [uIcc_of_le ha_nn, uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
        exact Icc_subset_Icc le_rfl (by dsimp [a]; linarith)
      have hat_sub : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume a t := by
        refine hint_big.mono_set ?_
        rw [uIcc_of_le hta, uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
        exact Icc_subset_Icc ha_nn (by linarith)
      have hdiff : (∫ s in a..t, ‖u s‖ ^ 2) =
          (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) - (∫ s in (0 : ℝ)..a, ‖u s‖ ^ 2) := by
        linarith [intervalIntegral.integral_add_adjacent_intervals ha_sub hat_sub]
      have h1 := hr0_int ht_dist
      have h2 := hr0_int ha_dist
      rw [Real.dist_eq] at h1 h2
      have habs1 := le_abs_self ((∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) - ∫ s in (0 : ℝ)..t0, ‖u s‖ ^ 2)
      have habs2 := neg_le_abs ((∫ s in (0 : ℝ)..a, ‖u s‖ ^ 2) - ∫ s in (0 : ℝ)..t0, ‖u s‖ ^ 2)
      have hi : ∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2 < (ε / (3 * (C_in + 1))) ^ 2 := by
        rw [hsh]; dsimp [η] at h1 h2; linarith
      have hb := hbound (sub_nonneg.mpr hta) (by dsimp [a]; linarith) (hu.shift ha_nn)
      have hsq : ‖stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a))‖ ^ 2 < (ε / 3) ^ 2 := by
        calc ‖stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a))‖ ^ 2
            ≤ C_in ^ 2 * ∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2 := hb
          _ ≤ (C_in + 1) ^ 2 * ∫ s in Ioc 0 (t - a), ‖u (s + a)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _)
          _ < (C_in + 1) ^ 2 * (ε / (3 * (C_in + 1))) ^ 2 :=
              mul_lt_mul_of_pos_left hi (by positivity)
          _ = (ε / 3) ^ 2 := by field_simp [(by positivity : C_in + 1 ≠ 0)]
      nlinarith [norm_nonneg (stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a)))]
    let xa : X := stab.outputInjectionInputMap a u
    have horb_cont : ContinuousAt
        (fun t : ℝ ↦ stab.outputInjectionSemigroup.realOperator (t - a) xa) t0 :=
      ((stab.outputInjectionSemigroup.continuous_realOperator_apply xa).comp
        (continuous_id.sub continuous_const)).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp horb_cont.tendsto (ε / 3) (by positivity),
      Ioo_mem_nhds (by dsimp [a]; linarith : a < t0) (by linarith : t0 < t0 + δ)] with t horb ht_m
    have hta : a ≤ t := ht_m.1.le
    have htt0 : t ≤ t0 + δ := ht_m.2.le
    have hcoc_t : stab.outputInjectionInputMap t u =
        stab.outputInjectionSemigroup.realOperator (t - a) xa +
          stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a)) := by
      conv_lhs => rw [(sub_add_cancel t a).symm]
      exact stab.outputInjectionInputMap_cocycle (sub_nonneg.mpr hta) ha_nn hu
    have hcoc_t0 : stab.outputInjectionInputMap t0 u =
        stab.outputInjectionSemigroup.realOperator (t0 - a) xa +
          stab.outputInjectionInputMap (t0 - a) (fun r ↦ u (r + a)) := by
      conv_lhs => rw [(sub_add_cancel t0 a).symm]
      exact stab.outputInjectionInputMap_cocycle (by dsimp [a]; linarith) ha_nn hu
    rw [dist_eq_norm, hcoc_t, hcoc_t0]
    rw [dist_eq_norm] at horb
    have hd1 := htail_small hta htt0
    have hd2 := htail_small (by dsimp [a]; linarith : a ≤ t0) (by linarith : t0 ≤ t0 + δ)
    calc ‖(stab.outputInjectionSemigroup.realOperator (t - a) xa +
              stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a))) -
            (stab.outputInjectionSemigroup.realOperator (t0 - a) xa +
              stab.outputInjectionInputMap (t0 - a) (fun r ↦ u (r + a)))‖
        = ‖(stab.outputInjectionSemigroup.realOperator (t - a) xa -
              stab.outputInjectionSemigroup.realOperator (t0 - a) xa) +
            (stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a)) -
              stab.outputInjectionInputMap (t0 - a) (fun r ↦ u (r + a)))‖ := by abel_nf
      _ ≤ ‖stab.outputInjectionSemigroup.realOperator (t - a) xa -
              stab.outputInjectionSemigroup.realOperator (t0 - a) xa‖ +
            (‖stab.outputInjectionInputMap (t - a) (fun r ↦ u (r + a))‖ +
              ‖stab.outputInjectionInputMap (t0 - a) (fun r ↦ u (r + a))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

/-- Multi-step $L^2$ norm bound on $[0, N]$ for `stab.outputInjectionInputMap`. -/
theorem outputInjectionInputMap_bound_nat (N : ℕ) :
    ∃ B_N : ℝ, 0 ≤ B_N ∧ ∀ {t : ℝ} {u : ℝ → U},
      0 ≤ t → t ≤ (N : ℝ) → MemL2Loc u →
      ‖stab.outputInjectionInputMap t u‖ ^ 2 ≤ B_N ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
  obtain ⟨C_in, _, hunit⟩ := stab.outputInjectionInputMap_bound_unit
  obtain ⟨ω, M, hb⟩ := stab.outputInjectionSemigroup.existsGrowthBound
  let M1 : ℝ := M * Real.exp (max ω 0 * 1)
  induction N with
  | zero =>
    refine ⟨0, le_rfl, fun {t u} ht ht0 _ ↦ ?_⟩
    have htz : t = 0 := le_antisymm (by simpa using ht0) ht
    subst htz; simp
  | succ n ih =>
    obtain ⟨Bn, _, hbound_n⟩ := ih
    let B_next : ℝ := Real.sqrt (2 * (M1 * Bn) ^ 2 + 2 * C_in ^ 2)
    refine ⟨B_next, Real.sqrt_nonneg _, fun {t u} ht htn1 hu ↦ ?_⟩
    have hB_sq : B_next ^ 2 = 2 * (M1 * Bn) ^ 2 + 2 * C_in ^ 2 := Real.sq_sqrt (by positivity)
    by_cases htn : t ≤ (n : ℝ)
    · calc ‖stab.outputInjectionInputMap t u‖ ^ 2
          ≤ Bn ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := hbound_n ht htn hu
        _ ≤ B_next ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
            rw [hB_sq]
            have hM1_ge1 : 1 ≤ M1 := by
              calc (1 : ℝ) = 1 * 1 := by ring
                _ ≤ M * Real.exp (max ω 0 * 1) :=
                  mul_le_mul hb.one_le (Real.one_le_exp (by positivity)) zero_le_one
                    (zero_le_one.trans hb.one_le)
            have h1 : Bn ^ 2 ≤ (M1 * Bn) ^ 2 := by
              rw [mul_pow]; nlinarith [sq_nonneg Bn, sq_nonneg (M1 - 1)]
            linarith [sq_nonneg C_in, sq_nonneg (M1 * Bn)]
    · have htn_lt : (n : ℝ) < t := not_le.mp htn
      have hsub_nn : 0 ≤ t - (n : ℝ) := sub_nonneg.mpr htn_lt.le
      have hsub_le1 : t - (n : ℝ) ≤ 1 := by push_cast at htn1; linarith
      have hc := stab.outputInjectionInputMap_cocycle hsub_nn (Nat.cast_nonneg n) hu
      rw [sub_add_cancel] at hc
      rw [hc]
      let a1 := stab.outputInjectionSemigroup.realOperator (t - (n : ℝ))
        (stab.outputInjectionInputMap (n : ℝ) u)
      let a2 := stab.outputInjectionInputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))
      have hsq_sum : ‖a1 + a2‖ ^ 2 ≤ 2 * ‖a1‖ ^ 2 + 2 * ‖a2‖ ^ 2 := by
        have htri := norm_add_le a1 a2
        nlinarith [norm_nonneg (a1 + a2), norm_nonneg a1, norm_nonneg a2,
          sq_nonneg (‖a1‖ - ‖a2‖)]
      have horb_le : ‖a1‖ ^ 2 ≤ (M1 * Bn) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
        have hop : ‖a1‖ ≤ M1 * ‖stab.outputInjectionInputMap (n : ℝ) u‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le hsub_nn hsub_le1) (norm_nonneg _))
        have hop_sq : ‖a1‖ ^ 2 ≤ M1 ^ 2 * ‖stab.outputInjectionInputMap (n : ℝ) u‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2
        have hn_int : (∫ s in Ioc 0 (n : ℝ), ‖u s‖ ^ 2) ≤ ∫ s in Ioc 0 t, ‖u s‖ ^ 2 :=
          setIntegral_mono_set (hu.integrableOn_norm_sq ht)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans htn_lt.le⟩)
        calc ‖a1‖ ^ 2
            ≤ M1 ^ 2 * (Bn ^ 2 * ∫ s in Ioc 0 (n : ℝ), ‖u s‖ ^ 2) :=
              hop_sq.trans (mul_le_mul_of_nonneg_left
                (hbound_n (Nat.cast_nonneg n) le_rfl hu) (sq_nonneg M1))
          _ ≤ M1 ^ 2 * (Bn ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_int (sq_nonneg Bn))
                (sq_nonneg M1)
          _ = (M1 * Bn) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by ring
      have htail_le : ‖a2‖ ^ 2 ≤ C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
        have hb1 := hunit hsub_nn hsub_le1 (hu.shift (Nat.cast_nonneg n))
        have hsh : (∫ r in Ioc 0 (t - (n : ℝ)), ‖u (r + (n : ℝ))‖ ^ 2) ≤
            ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
          rw [← intervalIntegral.integral_of_le hsub_nn]
          have hc_sh := intervalIntegral.integral_comp_add_right (fun s ↦ ‖u s‖ ^ 2) (n : ℝ)
            (a := 0) (b := t - (n : ℝ))
          rw [zero_add, sub_add_cancel] at hc_sh
          rw [hc_sh, intervalIntegral.integral_of_le htn_lt.le]
          exact setIntegral_mono_set (hu.integrableOn_norm_sq ht)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hs ↦ ⟨lt_of_le_of_lt (Nat.cast_nonneg n) hs.1, hs.2⟩)
        exact hb1.trans (mul_le_mul_of_nonneg_left hsh (sq_nonneg C_in))
      rw [hB_sq]
      linarith

/-- Closed-graph boundedness of $C_\Lambda$ wrt the $A_L$-graph norm on $D(A_L)$. -/
theorem obsLambda_graph_bound_on_outputInjectionDomain :
    ∃ C_gr : ℝ, 0 ≤ C_gr ∧ ∀ x : stab.outputInjectionGenerator.domain,
      ‖sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩‖ ≤
        C_gr * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by
  have h0_mem : (0 : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := by
    simpa using stab.imaginary_mem_resolventSet_outputInjection 0
  let R0 : X →L[ℂ] X := LinearPMap.resolvent stab.outputInjectionGenerator 0
  have hR0_domA : ∀ w : X, R0 w ∈ sys.generator.domain := fun w ↦
    stab.outputInjection_domain_le_generator (LinearPMap.resolvent_mem_domain h0_mem w)
  let g_lin : X →ₗ[ℂ] X :=
    { toFun := fun w ↦ sys.generator ⟨R0 w, hR0_domA w⟩
      map_add' := fun w1 w2 ↦ by
        have h : (⟨R0 (w1 + w2), hR0_domA (w1 + w2)⟩ : sys.generator.domain) =
            ⟨R0 w1, hR0_domA w1⟩ + ⟨R0 w2, hR0_domA w2⟩ := Subtype.ext (map_add R0 w1 w2)
        rw [h, sys.generator.map_add]
      map_smul' := fun c w ↦ by
        have h : (⟨R0 (c • w), hR0_domA (c • w)⟩ : sys.generator.domain) =
            c • ⟨R0 w, hR0_domA w⟩ := Subtype.ext (map_smul R0 c w)
        rw [h, sys.generator.map_smul]; rfl }
  have hg_closed : IsClosed (g_lin.graph : Set (X × X)) := by
    have hpre : (g_lin.graph : Set (X × X)) =
        (fun p : X × X ↦ (R0 p.1, p.2)) ⁻¹' (sys.generator.graph : Set (X × X)) := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      constructor
      · intro hp
        exact ⟨⟨R0 p.1, hR0_domA p.1⟩, rfl, hp.symm⟩
      · rintro ⟨y, hy1, hy2⟩
        have hyeq : y = ⟨R0 p.1, hR0_domA p.1⟩ := Subtype.ext hy1
        rw [← hy2, hyeq]
        rfl
    rw [hpre]
    exact sys.isClosed_generator.preimage
      ((R0.continuous.comp continuous_fst).prodMk continuous_snd)
  let AR0 : X →L[ℂ] X := ContinuousLinearMap.ofIsClosedGraph hg_closed
  obtain ⟨ωA, MA, hbA⟩ := sys.semigroup.existsGrowthBound
  let lam0 : ℝ := max ωA 0 + 1
  have hlam0_re : ωA < ((lam0 : ℂ)).re := by simp [lam0]; linarith [le_max_left ωA 0]
  have hlam0_res : (lam0 : ℂ) ∈ LinearPMap.resolventSet sys.generator :=
    sys.semigroup.mem_resolventSet_complexGenerator sys.isComplexLinear hbA hlam0_re
  let C_Rlam : X →L[ℂ] Y := sys.obsResolvent (lam0 : ℂ)
  let C_gr : ℝ := ‖C_Rlam‖ * max (‖(lam0 : ℂ)‖) ‖AR0‖
  refine ⟨C_gr, by positivity, fun x ↦ ?_⟩
  have hxA : (x : X) ∈ sys.generator.domain := stab.outputInjection_domain_le_generator x.2
  have hR0_eq : R0 (-stab.outputInjectionGenerator x) = (x : X) := by
    simpa only [zero_smul, zero_sub] using LinearPMap.resolvent_smul_sub_apply h0_mem x
  have hAx_eq : sys.generator ⟨(x : X), hxA⟩ = -AR0 (stab.outputInjectionGenerator x) := by
    have hsub : (⟨(x : X), hxA⟩ : sys.generator.domain) =
        ⟨R0 (-stab.outputInjectionGenerator x), hR0_domA _⟩ := Subtype.ext hR0_eq.symm
    rw [hsub]
    change g_lin (-stab.outputInjectionGenerator x) = _
    rw [map_neg]
    rfl
  have hRlam_eq : LinearPMap.resolvent sys.generator (lam0 : ℂ)
      ((lam0 : ℂ) • (x : X) - sys.generator ⟨(x : X), hxA⟩) = (x : X) :=
    LinearPMap.resolvent_smul_sub_apply hlam0_res ⟨(x : X), hxA⟩
  have hobs_eq : sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩ =
      C_Rlam ((lam0 : ℂ) • (x : X) - sys.generator ⟨(x : X), hxA⟩) := by
    dsimp [C_Rlam]
    rw [sys.obsResolvent_spec hlam0_res]
    exact congrArg sys.obsLambda (Subtype.ext hRlam_eq.symm)
  rw [hobs_eq]
  have hnorm_arg : ‖(lam0 : ℂ) • (x : X) - sys.generator ⟨(x : X), hxA⟩‖ ≤
      max (‖(lam0 : ℂ)‖) ‖AR0‖ * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by
    rw [hAx_eq, sub_neg_eq_add]
    calc ‖(lam0 : ℂ) • (x : X) + AR0 (stab.outputInjectionGenerator x)‖
        ≤ ‖(lam0 : ℂ) • (x : X)‖ + ‖AR0 (stab.outputInjectionGenerator x)‖ := norm_add_le _ _
      _ ≤ ‖(lam0 : ℂ)‖ * ‖(x : X)‖ + ‖AR0‖ * ‖stab.outputInjectionGenerator x‖ := by
          rw [norm_smul]
          exact add_le_add le_rfl (AR0.le_opNorm _)
      _ ≤ max (‖(lam0 : ℂ)‖) ‖AR0‖ * ‖(x : X)‖ +
            max (‖(lam0 : ℂ)‖) ‖AR0‖ * ‖stab.outputInjectionGenerator x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max (‖(lam0 : ℂ)‖) ‖AR0‖ * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by ring
  calc ‖C_Rlam ((lam0 : ℂ) • (x : X) - sys.generator ⟨(x : X), hxA⟩)‖
      ≤ ‖C_Rlam‖ * ‖(lam0 : ℂ) • (x : X) - sys.generator ⟨(x : X), hxA⟩‖ := C_Rlam.le_opNorm _
    _ ≤ ‖C_Rlam‖ *
          (max (‖(lam0 : ℂ)‖) ‖AR0‖ * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖)) :=
        mul_le_mul_of_nonneg_left hnorm_arg (norm_nonneg _)
    _ = C_gr * (‖(x : X)‖ + ‖stab.outputInjectionGenerator x‖) := by dsimp [C_gr]; ring

/-- Auxiliary abstract controller $(T_L, -L, 0)$ representing the homogeneous output-injection
dynamics $\dot{x}_{\mathrm{hom}} = A_L x_{\mathrm{hom}} - L e$. -/
def outputInjectionController : AbstractController X U Y where
  semigroup := stab.outputInjectionSemigroup
  isComplexLinear := stab.outputInjection_isComplexLinear
  inputOp := -stab.L
  outputOp := 0

@[simp]
theorem outputInjectionController_semigroup :
    stab.outputInjectionController.semigroup = stab.outputInjectionSemigroup := rfl

@[simp]
theorem outputInjectionController_inputOp :
    stab.outputInjectionController.inputOp = -stab.L := rfl

@[simp]
theorem outputInjectionController_outputOp :
    stab.outputInjectionController.outputOp = 0 := rfl

@[simp]
theorem outputInjectionController_generator :
    stab.outputInjectionController.generator = stab.outputInjectionGenerator := rfl

/-- $C_\Lambda|_{D(A_L)}$ is an admissible output operator for $(T_L, -L, 0)$. -/
def outputInjectionAdmissibleOutput :
    AdmissibleControllerOutput stab.outputInjectionController Y where
  obsOp :=
    { toFun := fun x ↦ sys.obsLambda ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩
      map_add' := fun x y ↦ sys.obsLambda.map_add
        ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩
        ⟨(y : X), stab.outputInjection_domain_le_obsLambda y.2⟩
      map_smul' := fun c x ↦ sys.obsLambda.map_smul c
        ⟨(x : X), stab.outputInjection_domain_le_obsLambda x.2⟩ }
  graph_bound := stab.obsLambda_graph_bound_on_outputInjectionDomain
  admissible_unit := by
    obtain ⟨C_Lobs, hC_nn, hunf⟩ := stab.outputInjection_unforced_obs_l2
    refine ⟨C_Lobs, hC_nn, fun x0 ↦ ?_⟩
    obtain ⟨y, _, hy_ae, hy_b⟩ := hunf (x0 : X)
    have hcongr : (∫ t in Ioc 0 1,
          ‖sys.obsLambda ⟨stab.outputInjectionSemigroup.realOperator t (x0 : X),
            stab.outputInjection_domain_le_obsLambda
              (stab.outputInjectionController.domain_invariant t x0)⟩‖ ^ 2) =
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_imp_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy_ae)] with t ht ht_mem
      obtain ⟨_, hyt⟩ := ht ht_mem
      rw [hyt]
    exact hcongr.le.trans hy_b

/-- Compatibility `sys.obsLambda ≤ stab.outputInjectionAdmissibleOutput.obsLambda`: on
$D(C_\Lambda)$, the $\Lambda$-extension wrt $A_L$ coincides with $C_\Lambda$. -/
theorem obsLambda_le_outputInjectionAdmissibleOutput (x : sys.obsLambda.domain) :
    ∃ hx : (x : X) ∈ stab.outputInjectionAdmissibleOutput.obsLambda.domain,
      stab.outputInjectionAdmissibleOutput.obsLambda ⟨(x : X), hx⟩ = sys.obsLambda x := by
  obtain ⟨ωL, ML, hbL⟩ := stab.outputInjectionSemigroup.existsGrowthBound
  have htend : Tendsto (fun r : ℝ ↦ stab.outputInjectionAdmissibleOutput.yosidaApprox r (x : X))
      atTop (nhds (sys.obsLambda x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R0, hR0⟩ := stab.outputInjection_obsLambda_tendsto x hε
    filter_upwards [eventually_ge_atTop (max R0 (2 * (max ωL 0 + 1)))] with r hr
    obtain ⟨hmem_r, _⟩ :=
      stab.outputInjectionController.norm_yosidaId_le_of_growthBound hbL
        ((le_max_right _ _).trans hr)
    rw [dist_eq_norm, stab.outputInjectionAdmissibleOutput.yosidaApprox_apply_of_mem hmem_r (x : X)]
    exact hR0 r ((le_max_left _ _).trans hr) hmem_r
  exact stab.outputInjectionAdmissibleOutput.obsLambda_spec htend

/-- Homogeneous output-injection weak PDE identity: for $x_{\mathrm{hom}}(t) = T_L(t) \hat{x}_0 -
\int_0^t T_L(t - s) L e(s)\,ds$, there exists $y_{\mathrm{hom}} \in L^2_{\mathrm{loc}}(0, \infty;
Y)$ with $y_{\mathrm{hom}}(t) = C_\Lambda x_{\mathrm{hom}}(t)$ a.e. and weak PDE integral equation
against all $\phi \in D(A^*)$. -/
theorem outputInjection_hom_weak (xhat_0 : X) {e : ℝ → Y} (he : MemL2Loc e) :
    let x_hom : ℝ → X := stab.outputInjectionController.mildState xhat_0 e
    ∃ y_hom : ℝ → Y, MemL2Loc y_hom ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : x_hom t ∈ sys.obsLambda.domain, y_hom t = sys.obsLambda ⟨x_hom t, hx⟩) ∧
      (e = 0 → ∃ C_Lobs : ℝ, 0 ≤ C_Lobs ∧
        ∫ t in Ioc 0 1, ‖y_hom t‖ ^ 2 ≤ C_Lobs ^ 2 * ‖xhat_0‖ ^ 2) ∧
      ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
        ⟪x_hom t - xhat_0, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t,
            (⟪x_hom s, sys.generator.adjoint phi⟫_ℂ +
              ⟪stab.L (y_hom s - e s), (phi : X)⟫_ℂ) := by
  intro x_hom
  have hctrl_hom := stab.outputInjectionController.isControllerTrajectory_mildState xhat_0 he
  obtain ⟨v_hom, hv_l2, hv_ae, hv_int⟩ :=
    stab.outputInjectionAdmissibleOutput.trajectory_obs_regular_with_integral hctrl_hom
  obtain ⟨C_Lobs, hCL_nn, hunf⟩ := stab.outputInjection_unforced_obs_l2
  obtain ⟨y_u, _, hyu_ae, hyu_b⟩ := hunf xhat_0
  obtain ⟨_, _, hsio⟩ := stab.outputInjection_stateInput_obs_l2
  obtain ⟨y_s, _, hys_ae, _⟩ := hsio (he.comp_clm (-stab.L))
  have hx_dom_ae : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : x_hom t ∈ sys.obsLambda.domain, v_hom t = sys.obsLambda ⟨x_hom t, hx⟩ := by
    filter_upwards [hv_ae, hyu_ae, hys_ae] with t ⟨hq, hvq⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    have hxhom_eq : x_hom t = stab.outputInjectionSemigroup.realOperator t xhat_0 +
        duhamelIntegral stab.outputInjectionSemigroup (fun s ↦ (-stab.L) (e s)) t :=
      stab.outputInjectionController.mildState_eq_duhamel xhat_0 e t
    have hx : x_hom t ∈ sys.obsLambda.domain :=
      hxhom_eq ▸ sys.obsLambda.domain.add_mem hx1 hx2
    obtain ⟨_, hcompat⟩ := stab.obsLambda_le_outputInjectionAdmissibleOutput ⟨x_hom t, hx⟩
    exact ⟨hx, hvq.trans hcompat⟩
  refine ⟨v_hom, hv_l2, hx_dom_ae, fun he0 ↦ ⟨C_Lobs, hCL_nn, ?_⟩, fun t phi ht ↦ ?_⟩
  · subst he0
    have hcongr : (∫ t in Ioc 0 1, ‖v_hom t‖ ^ 2) = ∫ t in Ioc 0 1, ‖y_u t‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_imp_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hx_dom_ae),
        ae_imp_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyu_ae)] with t ht1 ht2 ht_mem
      obtain ⟨hx1, hv1⟩ := ht1 ht_mem
      obtain ⟨hx2, hy2⟩ := ht2 ht_mem
      have hxhom0 : x_hom t = stab.outputInjectionSemigroup.realOperator t xhat_0 :=
        mildState_zero_input stab.outputInjectionController xhat_0 t
      have hsub : (⟨x_hom t, hx1⟩ : sys.obsLambda.domain) =
          ⟨stab.outputInjectionSemigroup.realOperator t xhat_0, hx2⟩ := Subtype.ext hxhom0
      rw [hv1, hy2, hsub]
    exact hcongr.le.trans hyu_b
  · obtain ⟨hZ, hgenZ, hQZ⟩ := hv_int ht
    have hweak_AL := stab.outputInjection_generator_weak ⟨∫ s in Ioc 0 t, x_hom s, hZ⟩ phi
    change ⟪stab.outputInjectionController.generator ⟨∫ s in Ioc 0 t, x_hom s, hZ⟩,
        (phi : X)⟫_ℂ =
      ⟪∫ s in Ioc 0 t, x_hom s, sys.generator.adjoint phi⟫_ℂ +
        ⟪stab.L (stab.outputInjectionAdmissibleOutput.obsOp ⟨∫ s in Ioc 0 t, x_hom s, hZ⟩),
          (phi : X)⟫_ℂ at hweak_AL
    rw [hgenZ, hQZ] at hweak_AL
    have hint_xhom : IntegrableOn x_hom (Ioc 0 t) volume :=
      ((hctrl_hom.2.1.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_e : IntegrableOn e (Ioc 0 t) volume := he.integrableOn ht
    have hint_v : IntegrableOn v_hom (Ioc 0 t) volume := hv_l2.integrableOn ht
    have hin_op : (∫ s in Ioc 0 t, stab.outputInjectionController.inputOp (e s)) =
        -stab.L (∫ s in Ioc 0 t, e s) := by
      simp only [outputInjectionController_inputOp]
      rw [ContinuousLinearMap.integral_comp_comm (-stab.L) hint_e, neg_apply]
    rw [hin_op, sub_neg_eq_add, inner_add_left] at hweak_AL
    have hcomm_L : ∀ {w : ℝ → Y}, IntegrableOn w (Ioc 0 t) volume →
        ⟪stab.L (∫ s in Ioc 0 t, w s), (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t, ⟪stab.L (w s), (phi : X)⟫_ℂ := fun {w} hw ↦ by
      rw [← stab.L.integral_comp_comm hw, inner_integral_left (stab.L.integrable_comp hw)]
    rw [inner_integral_left hint_xhom, hcomm_L hint_e, hcomm_L hint_v] at hweak_AL
    have hiA := integrable_inner_left hint_xhom (sys.generator.adjoint phi)
    have hiV := integrable_inner_left (stab.L.integrable_comp hint_v) (phi : X)
    have hiE := integrable_inner_left (stab.L.integrable_comp hint_e) (phi : X)
    have hcongr : (∫ s in Ioc 0 t,
          (⟪x_hom s, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (v_hom s - e s), (phi : X)⟫_ℂ)) =
        (∫ s in Ioc 0 t, ⟪x_hom s, sys.generator.adjoint phi⟫_ℂ) +
          (∫ s in Ioc 0 t, ⟪stab.L (v_hom s), (phi : X)⟫_ℂ) -
          ∫ s in Ioc 0 t, ⟪stab.L (e s), (phi : X)⟫_ℂ := by
      have hiAV : IntegrableOn
          (fun s ↦ ⟪x_hom s, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (v_hom s), (phi : X)⟫_ℂ)
          (Ioc 0 t) volume := hiA.add hiV
      have h1 : (fun s ↦ ⟪x_hom s, sys.generator.adjoint phi⟫_ℂ +
            ⟪stab.L (v_hom s - e s), (phi : X)⟫_ℂ) =
          fun s ↦ (⟪x_hom s, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (v_hom s), (phi : X)⟫_ℂ) -
            ⟪stab.L (e s), (phi : X)⟫_ℂ :=
        funext fun s ↦ by rw [map_sub, inner_sub_left]; ring
      rw [h1, integral_sub hiAV hiE, integral_add hiA hiV]
    rw [hcongr]
    linear_combination hweak_AL

/-- **Uniqueness of weak solutions of $\dot{d} = (A + L C_\Lambda) d$**: any continuous curve $d$
on $[0, \infty)$ with $d(0) = d_0$ and $L^2_{\mathrm{loc}}$ observation $\Delta y = C_\Lambda d$
a.e. satisfying $\langle d(t) - d_0, \phi \rangle = \int_0^t (\langle d(s), A^* \phi \rangle +
\langle L \Delta y(s), \phi \rangle)\,ds$ for all $\phi \in D(A^*)$ coincides with $T_L(t) d_0$. -/
theorem outputInjection_weak_unique {d0 : X} {d : ℝ → X} {dy : ℝ → Y}
    (hd_cont : ContinuousOn d (Ici 0)) (hd0 : d 0 = d0) (hdy_l2 : MemL2Loc dy)
    (hdy_ae : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      ∃ hx : d s ∈ sys.obsLambda.domain, dy s = sys.obsLambda ⟨d s, hx⟩)
    (hweak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪d t - d0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪d s, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (dy s), (phi : X)⟫_ℂ)) :
    ∀ {t : ℝ}, 0 ≤ t → d t = stab.outputInjectionSemigroup.realOperator t d0 := by
  have hf_L : MemL2Loc (fun s ↦ stab.L (dy s)) := hdy_l2.comp_clm stab.L
  have hd_duh : ∀ {s : ℝ}, 0 ≤ s →
      d s = sys.semigroup.realOperator s d0 +
        ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)) := fun {s} hs ↦
    weak_solution_eq_duhamel sys.semigroup sys.isComplexLinear hd_cont hd0 hf_L hweak hs
  have hTL_weak : ∀ (t : ℝ) (psi : stab.outputInjectionGenerator.adjoint.domain), 0 ≤ t →
      ⟪d t - d0, (psi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪d s, stab.outputInjectionGenerator.adjoint psi⟫_ℂ + ⟪(0 : X), (psi : X)⟫_ℂ) := by
    intro t psi ht
    obtain ⟨hDA, hgenA⟩ :=
      integral_mem_domain_of_weak (z0 := d0) sys.semigroup sys.isComplexLinear hd_cont hf_L
        hweak ht
    have hDA' : (∫ s in Ioc 0 t, d s) ∈ sys.generator.domain := hDA
    have hgenA' : sys.generator ⟨∫ s in Ioc 0 t, d s, hDA'⟩ =
        d t - d0 - ∫ s in Ioc 0 t, stab.L (dy s) := hgenA
    have hDC : (∫ s in Ioc 0 t, d s) ∈ sys.obsLambda.domain := sys.domain_le_obsLambda hDA'
    have hd_mild_eq : ∀ {s : ℝ}, 0 ≤ s →
        d s = sys.semigroup.realOperator s d0 +
          sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)) := fun {s} hs ↦ by
      rw [sys.controlChannel.inputMap_zero_fun, add_zero]
      exact hd_duh hs
    have hcongr_int : (∫ s in Ioc 0 t,
          (sys.semigroup.realOperator s d0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)))) =
        ∫ s in Ioc 0 t, d s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hd_mild_eq hs.1.le).symm
    have hDC' : (∫ s in Ioc 0 t,
        (sys.semigroup.realOperator s d0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r)))) ∈
        sys.obsLambda.domain := by
      rwa [hcongr_int]
    have hobs_int := sys.traj_obs_integral ht MemL2Loc.zero hf_L hdy_l2
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hdy_ae] with s hs_pos ⟨hx, hdys⟩
        have hms := hd_mild_eq hs_pos.le
        have hx' : (sys.semigroup.realOperator s d0 +
            sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (dy r))) ∈
            sys.obsLambda.domain := hms ▸ hx
        refine ⟨hx', ?_⟩
        simp only [map_zero, add_zero]
        exact hdys.trans (congrArg sys.obsLambda (Subtype.ext hms)))
      hDC'
    simp only [integral_zero, map_zero, add_zero] at hobs_int
    have hCD_eq : sys.obsLambda ⟨∫ s in Ioc 0 t, d s, hDC⟩ = ∫ s in Ioc 0 t, dy s :=
      (congrArg sys.obsLambda (Subtype.ext hcongr_int.symm)).trans hobs_int
    obtain ⟨hDAL, hgenAL⟩ := stab.outputInjection_generator_apply ⟨∫ s in Ioc 0 t, d s, hDA'⟩
    have hAL_val : stab.outputInjectionGenerator ⟨∫ s in Ioc 0 t, d s, hDAL⟩ = d t - d0 := by
      change stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear
          ⟨∫ s in Ioc 0 t, d s, hDAL⟩ = d t - d0
      rw [hgenAL]
      change sys.generator ⟨∫ s in Ioc 0 t, d s, hDA'⟩ +
          stab.L (sys.obsLambda ⟨∫ s in Ioc 0 t, d s, hDC⟩) = d t - d0
      rw [hgenA', hCD_eq, ← stab.L.integral_comp_comm (hdy_l2.integrableOn ht)]
      abel
    have hdense_AL : Dense (stab.outputInjectionGenerator.domain : Set X) := by
      rw [stab.outputInjectionGenerator_def,
        stab.outputInjectionSemigroup.complexGenerator_domain]
      exact stab.outputInjectionSemigroup.dense_complexDomain stab.outputInjection_isComplexLinear
    have hadj := congrArg (starRingEnd ℂ)
      (LinearPMap.adjoint_isFormalAdjoint hdense_AL psi ⟨∫ s in Ioc 0 t, d s, hDAL⟩)
    simp only [inner_conj_symm] at hadj
    rw [← hAL_val, ← hadj]
    have hint_d : IntegrableOn d (Ioc 0 t) volume :=
      ((hd_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [inner_zero_left, add_zero]
    exact inner_integral_left hint_d _
  intro t ht
  have hduh_L := weak_solution_eq_duhamel stab.outputInjectionSemigroup
    stab.outputInjection_isComplexLinear hd_cont hd0 MemL2Loc.zero hTL_weak ht
  simpa only [duhamelIntegral_zero_fun _ stab.outputInjection_isComplexLinear, add_zero]
    using hduh_L

end FeedbackStabilizable

/-! ### 3. General Observer Semigroup and Controller Construction -/

/-- Hilbert direct sum $Z_0 \oplus_2 X$ (`WithLp 2 (Z0 × X)`) for observer state spaces. -/
abbrev GeneralObserverSpace (Z0 X : Type*) := WithLp 2 (Z0 × X)

section GeneralObserver

variable {Z0 X U Y : Type*}
  [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y}

/-- Error-injection operator $\mathcal{G}_2 = [G_2; -L] \in \mathcal{L}(Y, Z_0 \oplus_2 X)$. -/
def generalObserverInputOp (stab : FeedbackStabilizable sys) (G2 : Y →L[ℂ] Z0) :
    Y →L[ℂ] GeneralObserverSpace Z0 X :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Z0 X).symm.toContinuousLinearMap.comp (G2.prod (-stab.L))

omit [CompleteSpace Z0] in
@[simp] theorem generalObserverInputOp_apply (stab : FeedbackStabilizable sys) (G2 : Y →L[ℂ] Z0)
    (e : Y) : generalObserverInputOp stab G2 e = WithLp.toLp 2 (G2 e, -stab.L e) := rfl

/-- Controller output operator $K = [K_1, K_2] \in \mathcal{L}(Z_0 \oplus_2 X, U)$. -/
def generalObserverOutputOp (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) :
    GeneralObserverSpace Z0 X →L[ℂ] U :=
  K1.comp (WithLp.fstL 2 ℂ Z0 X) + K2.comp (WithLp.sndL 2 ℂ Z0 X)

omit [CompleteSpace Z0] [CompleteSpace X] [CompleteSpace U] in
@[simp] theorem generalObserverOutputOp_apply (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    (z : GeneralObserverSpace Z0 X) :
    generalObserverOutputOp K1 K2 z = K1 (WithLp.ofLp z).1 + K2 (WithLp.ofLp z).2 := rfl

/-- Submodule $Z_0 \oplus_2 D(C_\Lambda) \subseteq Z_0 \oplus_2 X$. -/
def generalObserverObsDomain (sys : RegularLinearSystem X U Y) :
    Submodule ℂ (GeneralObserverSpace Z0 X) where
  carrier := {z | (WithLp.ofLp z).2 ∈ sys.obsLambda.domain}
  zero_mem' := sys.obsLambda.domain.zero_mem
  add_mem' {_ _} hz hw := sys.obsLambda.domain.add_mem hz hw
  smul_mem' c {_} hz := sys.obsLambda.domain.smul_mem c hz

/-- Auxiliary operator $Q_{\mathrm{obs}} = [K_1, K_2; 0, C_\Lambda]$ on
$Z_0 \oplus_2 D(C_\Lambda)$. -/
def generalObserverQOp (sys : RegularLinearSystem X U Y) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) :
    GeneralObserverSpace Z0 X →ₗ.[ℂ] WithLp 2 (U × Y) where
  domain := generalObserverObsDomain sys
  toFun :=
    { toFun := fun z ↦ WithLp.toLp 2 (K1 (WithLp.ofLp z.1).1 + K2 (WithLp.ofLp z.1).2,
        sys.obsLambda ⟨(WithLp.ofLp z.1).2, z.2⟩)
      map_add' := fun z w ↦ by
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp [map_add]; abel) ?_
        exact sys.obsLambda.map_add ⟨(WithLp.ofLp z.1).2, z.2⟩ ⟨(WithLp.ofLp w.1).2, w.2⟩
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective
        refine Prod.ext (by simp [map_smul]) ?_
        exact sys.obsLambda.map_smul c ⟨(WithLp.ofLp z.1).2, z.2⟩ }

omit [CompleteSpace Z0] in
@[simp]
theorem generalObserverQOp_apply (sys : RegularLinearSystem X U Y)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) (z : (generalObserverQOp sys K1 K2).domain) :
    generalObserverQOp sys K1 K2 z =
      WithLp.toLp 2 (K1 (WithLp.ofLp z.1).1 + K2 (WithLp.ofLp z.1).2,
        sys.obsLambda ⟨(WithLp.ofLp z.1).2, z.2⟩) :=
  rfl

/-- Volterra integral operator $\Psi_{\mathrm{obs}}(t)(z) = (0, \Phi_{L, t}(K_1 z_1 + K_2 \hat{x}))$
coupling the observer state to the stabilizing output-injection input map. -/
def observerVolterraPsi (stab : FeedbackStabilizable sys)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) (t : ℝ) (z : ℝ → GeneralObserverSpace Z0 X) :
    GeneralObserverSpace Z0 X :=
  WithLp.toLp 2 (0,
    stab.outputInjectionInputMap t (fun s ↦ generalObserverOutputOp K1 K2 (z s)))

/-- Open-loop forcing $g_0(z_0, e)(t) = (S_{G_1}(t) z_{1, 0} + \int_0^t S_{G_1}(t - s) G_2 e(s)\,ds,
T_L(t) \hat{x}_0 - \int_0^t T_L(t - s) L e(s)\,ds)$. -/
def observerForcing (stab : FeedbackStabilizable sys)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0)
    (z0 : GeneralObserverSpace Z0 X) (e : ℝ → Y) (t : ℝ) :
    GeneralObserverSpace Z0 X :=
  let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
  WithLp.toLp 2
    (S_G1.realOperator t (WithLp.ofLp z0).1 +
      duhamelIntegral S_G1 (fun s ↦ G2 (e s)) t,
      stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t)

/-- Existence, uniqueness, and semigroup properties of the Volterra observer map. -/
theorem exists_observerVolterraMap (stab : FeedbackStabilizable sys)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) :
    ∃ z_vol : GeneralObserverSpace Z0 X → (ℝ → Y) → ℝ → GeneralObserverSpace Z0 X,
      (∀ (z0 : GeneralObserverSpace Z0 X) {e : ℝ → Y}, MemL2Loc e →
        ContinuousOn (z_vol z0 e) (Ici 0) ∧
        z_vol z0 e 0 = z0 ∧
        (∀ t : ℝ, 0 ≤ t →
          z_vol z0 e t = observerForcing stab G1 G2 z0 e t +
            observerVolterraPsi stab K1 K2 t (z_vol z0 e)) ∧
        ∀ z' : ℝ → GeneralObserverSpace Z0 X, ContinuousOn z' (Ici 0) →
          (∀ t : ℝ, 0 ≤ t →
            z' t = observerForcing stab G1 G2 z0 e t + observerVolterraPsi stab K1 K2 t z') →
          EqOn z' (z_vol z0 e) (Ici 0)) ∧
      (∀ (z0 w0 : GeneralObserverSpace Z0 X) {t : ℝ}, 0 ≤ t →
        z_vol (z0 + w0) 0 t = z_vol z0 0 t + z_vol w0 0 t) ∧
      (∀ (c : ℂ) (z0 : GeneralObserverSpace Z0 X) {t : ℝ}, 0 ≤ t →
        z_vol (c • z0) 0 t = c • z_vol z0 0 t) ∧
      (∀ (s t : ℝ≥0) (z0 : GeneralObserverSpace Z0 X),
        z_vol z0 0 ((s + t : ℝ≥0) : ℝ) = z_vol (z_vol z0 0 (t : ℝ)) 0 (s : ℝ)) ∧
      (∀ t : ℝ≥0, ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ z0 : GeneralObserverSpace Z0 X,
        ‖z_vol z0 0 (t : ℝ)‖ ≤ Ct * ‖z0‖) := by
  let K_op := generalObserverOutputOp K1 K2
  let Ψ := observerVolterraPsi stab K1 K2
  have hΨ_zero : ∀ z : ℝ → GeneralObserverSpace Z0 X, Ψ 0 z = 0 := fun z ↦ by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (stab.outputInjectionInputMap_zero_time _)
  have hΨ_congr : ∀ {t : ℝ} {z1 z2 : ℝ → GeneralObserverSpace Z0 X}, 0 ≤ t →
      ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
      EqOn z1 z2 (Icc 0 t) → Ψ t z1 = Ψ t z2 := by
    intro t z1 z2 ht _ _ heq
    apply WithLp.ofLp_injective
    refine Prod.ext rfl (stab.outputInjectionInputMap_congr ht ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact congrArg K_op (heq ⟨hs.1.le, hs.2⟩)
  have hΨ_sub : ∀ {t : ℝ} {z1 z2 : ℝ → GeneralObserverSpace Z0 X}, 0 ≤ t →
      ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
      Ψ t (fun s ↦ z1 s - z2 s) = Ψ t z1 - Ψ t z2 := by
    intro t z1 z2 _ hz1 hz2
    have hu1 : MemL2Loc (fun s ↦ K_op (z1 s)) :=
      (MemL2Loc.of_continuousOn hz1).comp_clm K_op
    have hu2 : MemL2Loc (fun s ↦ K_op (z2 s)) :=
      (MemL2Loc.of_continuousOn hz2).comp_clm K_op
    have hsub_u : (fun s ↦ K_op (z1 s - z2 s)) = fun s ↦ K_op (z1 s) - K_op (z2 s) :=
      funext fun s ↦ map_sub K_op (z1 s) (z2 s)
    apply WithLp.ofLp_injective
    refine Prod.ext (sub_zero 0).symm ?_
    change stab.outputInjectionInputMap t (fun s ↦ K_op (z1 s - z2 s)) =
      stab.outputInjectionInputMap t (fun s ↦ K_op (z1 s)) -
        stab.outputInjectionInputMap t (fun s ↦ K_op (z2 s))
    rw [hsub_u, stab.outputInjectionInputMap_sub t hu1 hu2]
  have hΨ_cont : ∀ {z : ℝ → GeneralObserverSpace Z0 X}, ContinuousOn z (Ici 0) →
      ContinuousOn (fun t ↦ Ψ t z) (Ici 0) := fun {z} hz ↦
    (WithLp.prodContinuousLinearEquiv 2 ℂ Z0 X).symm.continuous.comp_continuousOn
      (continuousOn_const.prodMk
        (stab.outputInjectionInputMap_continuousOn
          ((MemL2Loc.of_continuousOn hz).comp_clm K_op)))
  have hΨ_bound : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ {t : ℝ} {z : ℝ → GeneralObserverSpace Z0 X},
        0 ≤ t → t ≤ (N : ℝ) → ContinuousOn z (Ici 0) →
        ‖Ψ t z‖ ^ 2 ≤ C_N ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by
    intro N
    obtain ⟨B_N, hBN_nn, hbN⟩ := stab.outputInjectionInputMap_bound_nat N
    refine ⟨B_N * ‖K_op‖, mul_nonneg hBN_nn (norm_nonneg _), fun {t z} ht htN hz ↦ ?_⟩
    have hu : MemL2Loc (fun s ↦ K_op (z s)) := (MemL2Loc.of_continuousOn hz).comp_clm K_op
    dsimp [Ψ, observerVolterraPsi]
    rw [withLp2_norm_zero_snd]
    have h1 := hbN ht htN hu
    have h2 : (∫ s in Ioc 0 t, ‖K_op (z s)‖ ^ 2) ≤ ‖K_op‖ ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hu.integrableOn_norm_sq ht)
        (((MemL2Loc.of_continuousOn hz).integrableOn_norm_sq ht).const_mul _) ?_
      filter_upwards with s
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (K_op.le_opNorm (z s)) 2
    calc ‖stab.outputInjectionInputMap t (fun s ↦ K_op (z s))‖ ^ 2
        ≤ B_N ^ 2 * (‖K_op‖ ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg B_N))
      _ = (B_N * ‖K_op‖) ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by ring
  obtain ⟨hapriori, hsolve⟩ :=
    exists_volterraFixedPoint Ψ hΨ_zero hΨ_congr hΨ_sub hΨ_cont hΨ_bound
  let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
  have hSG1_cl := (ofBounded_complexLinear_and_generator G1).1
  have hforcing_cont : ∀ (z0 : GeneralObserverSpace Z0 X) {e : ℝ → Y}, MemL2Loc e →
      ContinuousOn (observerForcing stab G1 G2 z0 e) (Ici 0) := by
    intro z0 e he
    have hc1 : ContinuousOn (fun t ↦ S_G1.realOperator t (WithLp.ofLp z0).1 +
        duhamelIntegral S_G1 (fun s ↦ G2 (e s)) t) (Ici 0) :=
      (S_G1.realOperator_continuousOn_Ici _).add
        (duhamelIntegral_continuousOn S_G1 (he.comp_clm G2))
    have hc2 : ContinuousOn
        (stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e) (Ici 0) :=
      stab.outputInjectionController.continuousOn_mildState (WithLp.ofLp z0).2 he
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ Z0 X).symm.continuous.comp_continuousOn
      (hc1.prodMk hc2)
  have hforcing_zero_time : ∀ (z0 : GeneralObserverSpace Z0 X) (e : ℝ → Y),
      observerForcing stab G1 G2 z0 e 0 = z0 := by
    intro z0 e
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ (mildState_zero_time stab.outputInjectionController (WithLp.ofLp z0).2 e)
    change S_G1.realOperator 0 (WithLp.ofLp z0).1 +
      duhamelIntegral S_G1 (fun s ↦ G2 (e s)) 0 = (WithLp.ofLp z0).1
    rw [S_G1.realOperator_zero, ContinuousLinearMap.id_apply, duhamelIntegral_zero_time, add_zero]
  have hforcing_zero_input : ∀ (z0 : GeneralObserverSpace Z0 X) (s : ℝ),
      observerForcing stab G1 G2 z0 0 s =
        WithLp.toLp 2 (S_G1.realOperator s (WithLp.ofLp z0).1,
          stab.outputInjectionSemigroup.realOperator s (WithLp.ofLp z0).2) := by
    intro z0 s
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ (mildState_zero_input stab.outputInjectionController (WithLp.ofLp z0).2 s)
    change S_G1.realOperator s (WithLp.ofLp z0).1 +
      duhamelIntegral S_G1 (fun r ↦ G2 ((0 : ℝ → Y) r)) s = S_G1.realOperator s (WithLp.ofLp z0).1
    have hg0 : (fun r : ℝ ↦ G2 ((0 : ℝ → Y) r)) = fun _ ↦ (0 : Z0) :=
      funext fun _ ↦ map_zero G2
    rw [hg0, duhamelIntegral_zero_fun S_G1 hSG1_cl s, add_zero]
  let z_vol : GeneralObserverSpace Z0 X → (ℝ → Y) → ℝ → GeneralObserverSpace Z0 X :=
    fun z0 e ↦
      @dite _ (MemL2Loc e) (Classical.propDecidable _)
        (fun he ↦ (hsolve (hforcing_cont z0 he)).choose) (fun _ _ ↦ z0)
  have hz_spec : ∀ (z0 : GeneralObserverSpace Z0 X) {e : ℝ → Y}, MemL2Loc e →
      ContinuousOn (z_vol z0 e) (Ici 0) ∧
      z_vol z0 e 0 = z0 ∧
      (∀ t : ℝ, 0 ≤ t → z_vol z0 e t = observerForcing stab G1 G2 z0 e t + Ψ t (z_vol z0 e)) ∧
      ∀ z' : ℝ → GeneralObserverSpace Z0 X, ContinuousOn z' (Ici 0) →
        (∀ t : ℝ, 0 ≤ t → z' t = observerForcing stab G1 G2 z0 e t + Ψ t z') →
        EqOn z' (z_vol z0 e) (Ici 0) := by
    intro z0 e he
    have hspec := (hsolve (hforcing_cont z0 he)).choose_spec
    have hz_eq : z_vol z0 e = (hsolve (hforcing_cont z0 he)).choose :=
      dite_eq_left_of_eq_true (eq_true he)
    rw [hz_eq]
    exact ⟨hspec.1, (hspec.2.1 0 le_rfl).trans (hforcing_zero_time z0 e), hspec.2.2.1,
      hspec.2.2.2⟩
  have h0_l2 : MemL2Loc (0 : ℝ → Y) := MemL2Loc.zero
  refine ⟨z_vol, hz_spec, ?_, ?_, ?_, ?_⟩
  · -- Additivity on `e = 0`:
    intro z0 w0 t ht
    have hz := hz_spec z0 h0_l2
    have hw := hz_spec w0 h0_l2
    have hzw := hz_spec (z0 + w0) h0_l2
    have hsum_eq := hzw.2.2.2 (fun s ↦ z_vol z0 0 s + z_vol w0 0 s) (hz.1.add hw.1) (fun s hs ↦ by
      have h1 := hz.2.2.1 s hs
      have h2 := hw.2.2.1 s hs
      have hf_add : observerForcing stab G1 G2 (z0 + w0) 0 s =
          observerForcing stab G1 G2 z0 0 s + observerForcing stab G1 G2 w0 0 s := by
        rw [hforcing_zero_input, hforcing_zero_input, hforcing_zero_input]
        apply WithLp.ofLp_injective
        exact Prod.ext (map_add _ _ _) (map_add _ _ _)
      have hΨ_add : Ψ s (fun r ↦ z_vol z0 0 r + z_vol w0 0 r) =
          Ψ s (z_vol z0 0) + Ψ s (z_vol w0 0) := by
        have hu1 := (MemL2Loc.of_continuousOn hz.1).comp_clm K_op
        have hu2 := (MemL2Loc.of_continuousOn hw.1).comp_clm K_op
        have hu_sum : (fun r ↦ K_op (z_vol z0 0 r + z_vol w0 0 r)) =
            fun r ↦ K_op (z_vol z0 0 r) + K_op (z_vol w0 0 r) :=
          funext fun r ↦ map_add K_op _ _
        apply WithLp.ofLp_injective
        refine Prod.ext (add_zero 0).symm ?_
        change stab.outputInjectionInputMap s (fun r ↦ K_op (z_vol z0 0 r + z_vol w0 0 r)) =
          stab.outputInjectionInputMap s (fun r ↦ K_op (z_vol z0 0 r)) +
            stab.outputInjectionInputMap s (fun r ↦ K_op (z_vol w0 0 r))
        rw [hu_sum, stab.outputInjectionInputMap_add s hu1 hu2]
      rw [h1, h2, hf_add, hΨ_add]; abel)
    exact (hsum_eq ht).symm
  · -- Complex homogeneity on `e = 0`:
    intro c z0 t ht
    have hz := hz_spec z0 h0_l2
    have hcz := hz_spec (c • z0) h0_l2
    have hsm_eq := hcz.2.2.2 (fun s ↦ c • z_vol z0 0 s) (hz.1.const_smul c) (fun s hs ↦ by
      have h1 := hz.2.2.1 s hs
      have hf_sm : observerForcing stab G1 G2 (c • z0) 0 s =
          c • observerForcing stab G1 G2 z0 0 s := by
        rw [hforcing_zero_input, hforcing_zero_input]
        apply WithLp.ofLp_injective
        exact Prod.ext (hSG1_cl.realOperator_map_smul s c _)
          (stab.outputInjection_isComplexLinear.realOperator_map_smul s c _)
      have hΨ_sm : Ψ s (fun r ↦ c • z_vol z0 0 r) = c • Ψ s (z_vol z0 0) := by
        have hu1 := (MemL2Loc.of_continuousOn hz.1).comp_clm K_op
        have hu_sm : (fun r ↦ K_op (c • z_vol z0 0 r)) = fun r ↦ c • K_op (z_vol z0 0 r) :=
          funext fun r ↦ map_smul K_op c _
        apply WithLp.ofLp_injective
        refine Prod.ext (smul_zero c).symm ?_
        change stab.outputInjectionInputMap s (fun r ↦ K_op (c • z_vol z0 0 r)) =
          c • stab.outputInjectionInputMap s (fun r ↦ K_op (z_vol z0 0 r))
        rw [hu_sm, stab.outputInjectionInputMap_smul s c hu1]
      rw [h1, smul_add, hf_sm, hΨ_sm])
    exact (hsm_eq ht).symm
  · -- Semigroup law on `e = 0`:
    intro s t z0
    have hz := hz_spec z0 h0_l2
    let zt := z_vol z0 0 (t : ℝ)
    have hzt := hz_spec zt h0_l2
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have hsh_cont : ContinuousOn (fun r ↦ z_vol z0 0 (r + (t : ℝ))) (Ici 0) :=
      hz.1.comp ((continuous_id.add continuous_const : Continuous fun r : ℝ ↦ r + (t : ℝ)
        ).continuousOn) (fun r (hr : 0 ≤ r) ↦ add_nonneg hr ht_nn)
    have hsh_eq := hzt.2.2.2 (fun r ↦ z_vol z0 0 (r + (t : ℝ))) hsh_cont (fun r hr ↦ by
      have hu := (MemL2Loc.of_continuousOn hz.1).comp_clm K_op
      have hcomp : ∀ {τ : ℝ}, 0 ≤ τ →
          (WithLp.ofLp (z_vol z0 0 τ)).1 = S_G1.realOperator τ (WithLp.ofLp z0).1 ∧
          (WithLp.ofLp (z_vol z0 0 τ)).2 =
            stab.outputInjectionSemigroup.realOperator τ (WithLp.ofLp z0).2 +
              stab.outputInjectionInputMap τ (fun q ↦ K_op (z_vol z0 0 q)) := fun {τ} hτ ↦ by
        have hv := hz.2.2.1 τ hτ
        rw [hforcing_zero_input] at hv
        exact ⟨(congrArg (fun w ↦ (WithLp.ofLp w).1) hv).trans (add_zero _),
          congrArg (fun w ↦ (WithLp.ofLp w).2) hv⟩
      rw [hforcing_zero_input]
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · change (WithLp.ofLp (z_vol z0 0 (r + (t : ℝ)))).1 =
          S_G1.realOperator r (WithLp.ofLp zt).1 + 0
        rw [add_zero, (hcomp (add_nonneg hr ht_nn)).1, (hcomp ht_nn).1,
          S_G1.realOperator_add_apply r (t : ℝ) hr ht_nn]
      · change (WithLp.ofLp (z_vol z0 0 (r + (t : ℝ)))).2 =
          stab.outputInjectionSemigroup.realOperator r (WithLp.ofLp zt).2 +
            stab.outputInjectionInputMap r (fun q ↦ K_op (z_vol z0 0 (q + (t : ℝ))))
        rw [(hcomp (add_nonneg hr ht_nn)).2, (hcomp ht_nn).2, map_add,
          stab.outputInjectionSemigroup.realOperator_add_apply r (t : ℝ) hr ht_nn,
          stab.outputInjectionInputMap_cocycle hr ht_nn hu]
        abel)
    rw [NNReal.coe_add]
    exact hsh_eq s.coe_nonneg
  · -- Operator-norm bound on `e = 0`:
    intro t
    let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
    let T : ℝ := (N : ℝ) + 1
    obtain ⟨K_N, hKN_nn, hapN⟩ := hapriori N
    obtain ⟨ω1, M1, hb1⟩ := S_G1.existsGrowthBound
    obtain ⟨ωL, ML, hbL⟩ := stab.outputInjectionSemigroup.existsGrowthBound
    let Bg : ℝ := M1 * Real.exp (max ω1 0 * T) + ML * Real.exp (max ωL 0 * T)
    have hBg_nn : 0 ≤ Bg :=
      add_nonneg (mul_nonneg (zero_le_one.trans hb1.one_le) (Real.exp_nonneg _))
        (mul_nonneg (zero_le_one.trans hbL.one_le) (Real.exp_nonneg _))
    refine ⟨K_N * Bg, mul_nonneg hKN_nn hBg_nn, fun z0 ↦ ?_⟩
    have hz := hz_spec z0 h0_l2
    have hg0_le : ∀ s ∈ Icc (0 : ℝ) T, ‖observerForcing stab G1 G2 z0 0 s‖ ≤ Bg * ‖z0‖ := by
      intro s hs
      rw [hforcing_zero_input]
      refine (withLp2_norm_toLp_le _ _).trans ?_
      have h1 : ‖S_G1.realOperator s (WithLp.ofLp z0).1‖ ≤
          (M1 * Real.exp (max ω1 0 * T)) * ‖z0‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
          (hb1.norm_le_mul_exp_max_zero_mul_of_le hs.1 hs.2) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (withLp2_norm_fst_le z0)
            (mul_nonneg (zero_le_one.trans hb1.one_le) (Real.exp_nonneg _))))
      have h2 : ‖stab.outputInjectionSemigroup.realOperator s (WithLp.ofLp z0).2‖ ≤
          (ML * Real.exp (max ωL 0 * T)) * ‖z0‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
          (hbL.norm_le_mul_exp_max_zero_mul_of_le hs.1 hs.2) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (withLp2_norm_snd_le z0)
            (mul_nonneg (zero_le_one.trans hbL.one_le) (Real.exp_nonneg _))))
      linarith [h1, h2]
    have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨t.coe_nonneg, by dsimp [T, N]; push_cast; linarith [Nat.lt_floor_add_one (t : ℝ)]⟩
    have hb := hapN (hforcing_cont z0 h0_l2) hz.1 hz.2.2.1
      (mul_nonneg hBg_nn (norm_nonneg z0)) hg0_le (t : ℝ) ht_mem
    simpa only [mul_assoc] using hb

variable (stab : FeedbackStabilizable sys)
  (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)

/-- Concrete Volterra trajectory map $(z_0, e) \mapsto z_{\mathrm{vol}}(z_0, e)$ of the observer. -/
def observerVolterraMap (stab : FeedbackStabilizable sys)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    (z0 : GeneralObserverSpace Z0 X) (e : ℝ → Y) : ℝ → GeneralObserverSpace Z0 X :=
  (exists_observerVolterraMap stab G1 G2 K1 K2).choose z0 e

/-- Specification of `observerVolterraMap`: continuity, initial condition, fixed-point equation,
and Volterra uniqueness. -/
theorem observerVolterraMap_spec (z0 : GeneralObserverSpace Z0 X) {e : ℝ → Y} (he : MemL2Loc e) :
    let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
    ContinuousOn (observerVolterraMap stab G1 G2 K1 K2 z0 e) (Ici 0) ∧
    observerVolterraMap stab G1 G2 K1 K2 z0 e 0 = z0 ∧
    (∀ t : ℝ, 0 ≤ t → observerVolterraMap stab G1 G2 K1 K2 z0 e t = WithLp.toLp 2
      (S_G1.realOperator t (WithLp.ofLp z0).1 + duhamelIntegral S_G1 (fun s ↦ G2 (e s)) t,
        stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t +
          stab.outputInjectionInputMap t (fun s ↦ generalObserverOutputOp K1 K2
            (observerVolterraMap stab G1 G2 K1 K2 z0 e s)))) ∧
    ∀ z' : ℝ → GeneralObserverSpace Z0 X, ContinuousOn z' (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → z' t = WithLp.toLp 2
        (S_G1.realOperator t (WithLp.ofLp z0).1 + duhamelIntegral S_G1 (fun s ↦ G2 (e s)) t,
          stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t +
            stab.outputInjectionInputMap t (fun s ↦ generalObserverOutputOp K1 K2 (z' s)))) →
      EqOn z' (observerVolterraMap stab G1 G2 K1 K2 z0 e) (Ici 0) := by
  have h := (exists_observerVolterraMap stab G1 G2 K1 K2).choose_spec.1 z0 he
  have hrhs : ∀ (z' : ℝ → GeneralObserverSpace Z0 X) (t : ℝ),
      observerForcing stab G1 G2 z0 e t + observerVolterraPsi stab K1 K2 t z' = WithLp.toLp 2
        ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
            ).realOperator t (WithLp.ofLp z0).1 +
          duhamelIntegral
            (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ))
            (fun s ↦ G2 (e s)) t,
          stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t +
            stab.outputInjectionInputMap t (fun s ↦ generalObserverOutputOp K1 K2 (z' s))) :=
    fun z' t ↦ by apply WithLp.ofLp_injective; exact Prod.ext (add_zero _) rfl
  exact ⟨h.1, h.2.1, fun t ht ↦ (h.2.2.1 t ht).trans (hrhs _ t),
    fun z' hc heq ↦ h.2.2.2 z' hc fun t ht ↦ (heq t ht).trans (hrhs z' t).symm⟩

/-- Strongly continuous semigroup $\mathcal{T}_1(t)$ generated by the coupled observer dynamics. -/
def generalObserverSemigroup (stab : FeedbackStabilizable sys)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (GeneralObserverSpace Z0 X) :=
  let h := (exists_observerVolterraMap stab G1 G2 K1 K2).choose_spec
  let z_vol := observerVolterraMap stab G1 G2 K1 K2
  let T_op : ℝ≥0 → GeneralObserverSpace Z0 X →L[ℂ] GeneralObserverSpace Z0 X := fun t ↦
    LinearMap.mkContinuous
      { toFun := fun z0 ↦ z_vol z0 0 (t : ℝ)
        map_add' := fun z0 w0 ↦ h.2.1 z0 w0 t.coe_nonneg
        map_smul' := fun c z0 ↦ h.2.2.1 c z0 t.coe_nonneg }
      (h.2.2.2.2 t).choose (fun z0 ↦ (h.2.2.2.2 t).choose_spec.2 z0)
  { toFun := fun t ↦ (T_op t).restrictScalars ℝ
    map_zero' := ContinuousLinearMap.ext fun z0 ↦ (h.1 z0 (MemL2Loc.zero : MemL2Loc 0)).2.1
    map_add' := fun s t ↦ ContinuousLinearMap.ext fun z0 ↦ h.2.2.2.1 s t z0
    continuousAt_zero' := fun z0 ↦ by
      have hz0 : ContinuousWithinAt (z_vol z0 0) (Ici 0) 0 :=
        (h.1 z0 (MemL2Loc.zero : MemL2Loc 0)).1 0 self_mem_Ici
      have h1 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (nhds 0) (nhdsWithin 0 (Ici 0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousAt,
          Eventually.of_forall fun t ↦ t.coe_nonneg⟩
      rw [ContinuousAt]
      change Tendsto (z_vol z0 0 ∘ fun t : ℝ≥0 ↦ (t : ℝ)) (nhds 0) (nhds (z_vol z0 0 0))
      exact hz0.tendsto.comp h1 }

theorem generalObserver_isComplexLinear :
    (generalObserverSemigroup stab G1 G2 K1 K2).IsComplexLinear :=
  (generalObserverSemigroup stab G1 G2 K1 K2).isComplexLinear_iff.mpr fun t c z0 ↦
    (exists_observerVolterraMap stab G1 G2 K1 K2).choose_spec.2.2.1 c z0 t.coe_nonneg

theorem generalObserverSemigroup_realOperator_apply {t : ℝ} (ht : 0 ≤ t)
    (z0 : GeneralObserverSpace Z0 X) :
    (generalObserverSemigroup stab G1 G2 K1 K2).realOperator t z0 =
      observerVolterraMap stab G1 G2 K1 K2 z0 0 t := by
  rw [(generalObserverSemigroup stab G1 G2 K1 K2).realOperator_def t]
  change observerVolterraMap stab G1 G2 K1 K2 z0 0 (t.toNNReal : ℝ) = _
  rw [Real.coe_toNNReal t ht]

/-- Concrete observer-based dynamic error feedback controller on $Z_0 \oplus_2 X$. -/
def generalObserverController (stab : FeedbackStabilizable sys)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U) :
    AbstractController (GeneralObserverSpace Z0 X) U Y where
  semigroup := generalObserverSemigroup stab G1 G2 K1 K2
  isComplexLinear := generalObserver_isComplexLinear stab G1 G2 K1 K2
  inputOp := generalObserverInputOp stab G2
  outputOp := generalObserverOutputOp K1 K2

@[simp] theorem generalObserverController_semigroup :
    (generalObserverController stab G1 G2 K1 K2).semigroup =
      generalObserverSemigroup stab G1 G2 K1 K2 := rfl

@[simp] theorem generalObserverController_inputOp :
    (generalObserverController stab G1 G2 K1 K2).inputOp = generalObserverInputOp stab G2 := rfl

@[simp] theorem generalObserverController_outputOp :
    (generalObserverController stab G1 G2 K1 K2).outputOp = generalObserverOutputOp K1 K2 := rfl

/-- Output regularity, ODE integral equation, and weak PDE observer equation along every Volterra
trajectory `observerVolterraMap stab G1 G2 K1 K2 z0 e`. -/
theorem observerVolterra_obs_weak (z0 : GeneralObserverSpace Z0 X) {e : ℝ → Y} (he : MemL2Loc e) :
    let z := observerVolterraMap stab G1 G2 K1 K2 z0 e
    let z1 := fun t ↦ (WithLp.ofLp (z t)).1
    let xhat := fun t ↦ (WithLp.ofLp (z t)).2
    let u := fun t ↦ K1 (z1 t) + K2 (xhat t)
    ContinuousOn z (Ici 0) ∧ z 0 = z0 ∧ MemL2Loc u ∧
      (∀ t : ℝ, 0 ≤ t →
        z1 t - (WithLp.ofLp z0).1 = ∫ s in Ioc 0 t, (G1 (z1 s) + G2 (e s))) ∧
      ∃ yhat : ℝ → Y, MemL2Loc yhat ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : xhat t ∈ sys.obsLambda.domain,
            yhat t = sys.obsLambda ⟨xhat t, hx⟩ + sys.feedthrough (u t)) ∧
        (∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
          ⟪xhat t - (WithLp.ofLp z0).2, (phi : X)⟫_ℂ =
            ∫ s in Ioc 0 t,
              (⟪xhat s, sys.generator.adjoint phi⟫_ℂ +
                ⟪u s, sys.controlAdj phi⟫_ℂ +
                ⟪stab.L (yhat s - e s), (phi : X)⟫_ℂ)) := by
  intro z z1 xhat u
  have hz_spec := observerVolterraMap_spec stab G1 G2 K1 K2 z0 he
  have hz_cont : ContinuousOn z (Ici 0) := hz_spec.1
  have hz0_eq : z 0 = z0 := hz_spec.2.1
  have hu_l2 : MemL2Loc u :=
    (MemL2Loc.of_continuousOn hz_cont).comp_clm (generalObserverOutputOp K1 K2)
  let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
  have hSG1_cl := (ofBounded_complexLinear_and_generator G1).1
  let ctrl_G1 : AbstractController Z0 U Y :=
    { semigroup := S_G1
      isComplexLinear := hSG1_cl
      inputOp := G2
      outputOp := 0 }
  have hz1_mild : ∀ {t : ℝ}, 0 ≤ t → z1 t = ctrl_G1.mildState (WithLp.ofLp z0).1 e t := by
    intro t ht
    have hv := congrArg (fun w ↦ (WithLp.ofLp w).1) (hz_spec.2.2.1 t ht)
    rw [ctrl_G1.mildState_eq_duhamel]
    exact hv
  have hz1_ode : ∀ t : ℝ, 0 ≤ t →
      z1 t - (WithLp.ofLp z0).1 = ∫ s in Ioc 0 t, (G1 (z1 s) + G2 (e s)) := by
    intro t ht
    have htr_m := ctrl_G1.isControllerTrajectory_mildState (WithLp.ofLp z0).1 he
    obtain ⟨hZ1, hgenZ1⟩ := integral_mem_domain_of_weak (z0 := (WithLp.ofLp z0).1)
      S_G1 hSG1_cl htr_m.2.1 (he.comp_clm G2) (fun s psi hs ↦ htr_m.2.2.2 s psi hs) ht
    have hg1_val : S_G1.complexGenerator hSG1_cl
        ⟨∫ s in Ioc 0 t, ctrl_G1.mildState (WithLp.ofLp z0).1 e s, hZ1⟩ =
        G1 (∫ s in Ioc 0 t, z1 s) := by
      rw [ofBounded_complexGenerator_apply G1 hSG1_cl]
      exact congrArg G1
        (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hz1_mild hs.1.le).symm)
    rw [hg1_val, ← hz1_mild ht] at hgenZ1
    have hint_z1 : IntegrableOn z1 (Ioc 0 t) volume :=
      ((((WithLp.fstL 2 ℂ Z0 X).continuous.comp_continuousOn hz_cont).mono
        (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_g1 : IntegrableOn (fun s ↦ G1 (z1 s)) (Ioc 0 t) volume := G1.integrable_comp hint_z1
    have hint_g2 : IntegrableOn (fun s ↦ G2 (e s)) (Ioc 0 t) volume :=
      (he.comp_clm G2).integrableOn ht
    rw [← G1.integral_comp_comm hint_z1] at hgenZ1
    rw [integral_add hint_g1 hint_g2]
    exact eq_add_of_sub_eq hgenZ1.symm
  have hxhat_split : ∀ {t : ℝ}, 0 ≤ t →
      xhat t = stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t +
        stab.outputInjectionInputMap t u :=
    fun {t} ht ↦ congrArg (fun w ↦ (WithLp.ofLp w).2) (hz_spec.2.2.1 t ht)
  obtain ⟨y_hom, hyhom_l2, hyhom_ae, _, hyhom_weak⟩ :=
    stab.outputInjection_hom_weak (WithLp.ofLp z0).2 he
  obtain ⟨_, _, hLio⟩ := stab.outputInjectionInputMap_obs_weak
  obtain ⟨y_L, hyL_l2, hyL_ae, _, hyL_weak⟩ := hLio hu_l2
  refine ⟨hz_cont, hz0_eq, hu_l2, hz1_ode, fun s ↦ y_hom s + y_L s, hyhom_l2.add hyL_l2, ?_,
    fun t phi ht ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hyhom_ae, hyL_ae]
      with t ht_pos ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hxt := hxhat_split ht_pos.le
    have hx : xhat t ∈ sys.obsLambda.domain := hxt ▸ sys.obsLambda.domain.add_mem hx1 hx2
    refine ⟨hx, ?_⟩
    have hsub : (⟨xhat t, hx⟩ : sys.obsLambda.domain) =
        ⟨stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t, hx1⟩ +
          ⟨stab.outputInjectionInputMap t u, hx2⟩ := Subtype.ext hxt
    rw [hy1, hy2, hsub, sys.obsLambda.map_add]
    abel
  · have hw1 := hyhom_weak t phi ht
    have hw2 := hyL_weak t phi ht
    have hlhs : xhat t - (WithLp.ofLp z0).2 =
        (stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e t - (WithLp.ofLp z0).2) +
          stab.outputInjectionInputMap t u := by
      rw [hxhat_split ht]; abel
    rw [hlhs, inner_add_left, hw1, hw2]
    have hxhom_cont :=
      stab.outputInjectionController.continuousOn_mildState (WithLp.ofLp z0).2 he
    have hi1 : IntegrableOn
        (fun s ↦ ⟪stab.outputInjectionController.mildState (WithLp.ofLp z0).2 e s,
            sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.L (y_hom s - e s), (phi : X)⟫_ℂ) (Ioc 0 t) volume :=
      (integrable_inner_left
        (((hxhom_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self) _).add
        (integrable_inner_left ((hyhom_l2.sub he).comp_clm stab.L |>.integrableOn ht) _)
    have hi2 : IntegrableOn
        (fun s ↦ ⟪stab.outputInjectionInputMap s u, sys.generator.adjoint phi⟫_ℂ +
          ⟪u s, sys.controlAdj phi⟫_ℂ + ⟪stab.L (y_L s), (phi : X)⟫_ℂ) (Ioc 0 t) volume :=
      ((integrable_inner_left
        ((((stab.outputInjectionInputMap_continuousOn hu_l2).mono
          (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self) _).add
        (integrable_inner_left (hu_l2.integrableOn ht) _)).add
        (integrable_inner_left ((hyL_l2.comp_clm stab.L).integrableOn ht) _)
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hL_split : y_hom s + y_L s - e s = (y_hom s - e s) + y_L s := by abel
    simp only [hxhat_split hs.1.le, hL_split, map_add, inner_add_left]
    ring

/-- Unforced unit-interval $L^2$ output bound for `observerVolterraMap stab G1 G2 K1 K2 z0 0`. -/
theorem observerVolterra_unforced_l2_unit :
    ∃ C_obs1 : ℝ, 0 ≤ C_obs1 ∧ ∀ (z0 : GeneralObserverSpace Z0 X) {yhat : ℝ → Y},
      MemL2Loc yhat →
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : (WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 0 t)).2 ∈
          sys.obsLambda.domain,
          yhat t = sys.obsLambda ⟨(WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 0 t)).2,
            hx⟩ + sys.feedthrough (generalObserverOutputOp K1 K2
              (observerVolterraMap stab G1 G2 K1 K2 z0 0 t))) →
      ∫ t in Ioc 0 1, ‖yhat t‖ ^ 2 ≤ C_obs1 ^ 2 * ‖z0‖ ^ 2 := by
  let ctrl := generalObserverController stab G1 G2 K1 K2
  obtain ⟨ωc, Mc, hbc⟩ := ctrl.semigroup.existsGrowthBound
  obtain ⟨C_Lobs, _, hunf_L⟩ := stab.outputInjection_unforced_obs_l2
  obtain ⟨C_Lio, _, hLio⟩ := stab.outputInjectionInputMap_obs_weak
  let B1 : ℝ := Mc * Real.exp (max ωc 0 * 1)
  let C_tot : ℝ := Real.sqrt (2 * C_Lobs ^ 2 + 2 * (C_Lio * ‖ctrl.outputOp‖ * B1) ^ 2)
  refine ⟨C_tot, Real.sqrt_nonneg _, fun z0 {yhat} hyhat hyhat_ae ↦ ?_⟩
  have hC_sq : C_tot ^ 2 = 2 * C_Lobs ^ 2 + 2 * (C_Lio * ‖ctrl.outputOp‖ * B1) ^ 2 :=
    Real.sq_sqrt (by positivity)
  let z := observerVolterraMap stab G1 G2 K1 K2 z0 0
  let u := fun s ↦ ctrl.outputOp (z s)
  have hz_spec0 := observerVolterraMap_spec stab G1 G2 K1 K2 z0 MemL2Loc.zero
  have hu_l2 : MemL2Loc u := (MemL2Loc.of_continuousOn hz_spec0.1).comp_clm ctrl.outputOp
  obtain ⟨y_u, hyu_l2, hyu_ae, hyu_b⟩ := hunf_L (WithLp.ofLp z0).2
  obtain ⟨y_L, hyL_l2, hyL_ae, hyL_b, _⟩ := hLio hu_l2
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), yhat t = y_u t + y_L t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyhat_ae,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyu_ae,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyL_ae]
      with t ht ⟨hx, hyh⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hv := congrArg (fun w ↦ (WithLp.ofLp w).2) (hz_spec0.2.2.1 t ht.1.le)
    change (WithLp.ofLp (z t)).2 =
      stab.outputInjectionController.mildState (WithLp.ofLp z0).2 0 t +
        stab.outputInjectionInputMap t u at hv
    rw [mildState_zero_input, FeedbackStabilizable.outputInjectionController_semigroup] at hv
    have hsub : (⟨(WithLp.ofLp (z t)).2, hx⟩ : sys.obsLambda.domain) =
        ⟨stab.outputInjectionSemigroup.realOperator t (WithLp.ofLp z0).2, hx1⟩ +
          ⟨stab.outputInjectionInputMap t u, hx2⟩ := Subtype.ext hv
    rw [hyh, hy1, hy2, hsub, sys.obsLambda.map_add]
    abel
  have hsum_int : (∫ t in Ioc 0 1, ‖yhat t‖ ^ 2) ≤
      2 * (∫ t in Ioc 0 1, ‖y_u t‖ ^ 2) + 2 * ∫ t in Ioc 0 1, ‖y_L t‖ ^ 2 := by
    have hi1 := (hyu_l2.integrableOn_norm_sq zero_le_one).const_mul 2
    have hi2 := (hyL_l2.integrableOn_norm_sq zero_le_one).const_mul 2
    have hi12 : IntegrableOn (fun x ↦ 2 * ‖y_u x‖ ^ 2 + 2 * ‖y_L x‖ ^ 2) (Ioc 0 1) volume :=
      hi1.add hi2
    have hm := integral_mono_ae (hyhat.integrableOn_norm_sq zero_le_one) hi12 (by
      filter_upwards [hae_eq] with t ht_eq
      rw [ht_eq]
      have htri := norm_add_le (y_u t) (y_L t)
      nlinarith [norm_nonneg (y_u t + y_L t), norm_nonneg (y_u t), norm_nonneg (y_L t),
        sq_nonneg (‖y_u t‖ - ‖y_L t‖)])
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hm
    exact hm
  have hu_b : (∫ t in Ioc 0 1, ‖u t‖ ^ 2) ≤ (‖ctrl.outputOp‖ * B1) ^ 2 * ‖z0‖ ^ 2 := by
    have hm : (∫ t in Ioc 0 1, ‖u t‖ ^ 2) ≤
        ∫ (_ : ℝ) in Ioc 0 1, (‖ctrl.outputOp‖ * B1 * ‖z0‖) ^ 2 := by
      refine integral_mono_ae (hu_l2.integrableOn_norm_sq zero_le_one)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hzt : z t = ctrl.semigroup.realOperator t z0 :=
        (generalObserverSemigroup_realOperator_apply stab G1 G2 K1 K2 ht.1.le z0).symm
      have hop : ‖u t‖ ≤ ‖ctrl.outputOp‖ * B1 * ‖z0‖ := by
        dsimp [u]; rw [hzt]
        calc ‖ctrl.outputOp (ctrl.semigroup.realOperator t z0)‖
            ≤ ‖ctrl.outputOp‖ * ‖ctrl.semigroup.realOperator t z0‖ := ctrl.outputOp.le_opNorm _
          _ ≤ ‖ctrl.outputOp‖ * (B1 * ‖z0‖) :=
              mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right
                    (hbc.norm_le_mul_exp_max_zero_mul_of_le ht.1.le ht.2) (norm_nonneg _)))
                (norm_nonneg _)
          _ = ‖ctrl.outputOp‖ * B1 * ‖z0‖ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul, mul_pow] at hm
    exact hm
  have hp1 : (∫ t in Ioc 0 1, ‖y_u t‖ ^ 2) ≤ C_Lobs ^ 2 * ‖z0‖ ^ 2 :=
    hyu_b.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (withLp2_norm_snd_le z0) 2) (sq_nonneg C_Lobs))
  have hp2 : (∫ t in Ioc 0 1, ‖y_L t‖ ^ 2) ≤ (C_Lio * ‖ctrl.outputOp‖ * B1) ^ 2 * ‖z0‖ ^ 2 := by
    calc ∫ t in Ioc 0 1, ‖y_L t‖ ^ 2
        ≤ C_Lio ^ 2 * ((‖ctrl.outputOp‖ * B1) ^ 2 * ‖z0‖ ^ 2) :=
          hyL_b.trans (mul_le_mul_of_nonneg_left hu_b (sq_nonneg C_Lio))
      _ = (C_Lio * ‖ctrl.outputOp‖ * B1) ^ 2 * ‖z0‖ ^ 2 := by ring
  rw [hC_sq]
  linarith

end GeneralObserver

end Papers.arxiv_2203_09871
