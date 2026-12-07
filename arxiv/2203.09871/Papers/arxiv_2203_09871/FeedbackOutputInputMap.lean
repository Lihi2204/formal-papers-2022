module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.FeedbackOutputVolterra

/-!
# Output-Injection Input-to-State Map $\Phi_t^L$ and Admissibility

Constructs `FeedbackStabilizable.outputInjectionInputMap` ($\Phi_t^L$) solving the closed-loop
Duhamel feedback equation
$\Phi_t^L u = \Phi_t u + \int_0^t T(t - s) L (C_\Lambda \Phi_s^L u + D u(s))\,ds$
and derives its nonpositivity, causality, linearity, cocycle identity, unit-interval $L^2$-to-state
bound, and $L^2_{\mathrm{loc}}$ observation / weak PDE characterization.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

namespace FeedbackStabilizable

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

private noncomputable def inputForcing (sys : RegularLinearSystem X U Y) {u : ℝ → U}
    (hu : MemL2Loc u) : ℝ → Y :=
  (sys.controlChannel.traj_obs_l2.choose_spec.2 hu).choose

private noncomputable def inputObsTuple {u : ℝ → U} (hu : MemL2Loc u) :
    Σ' y : ℝ → Y, MemL2Loc y ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain,
          y t = inputForcing sys hu t +
            sys.obsLambda ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx⟩) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : (sys.controlChannel.inputMap t u +
            duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t) ∈ sys.obsLambda.domain,
          y t = sys.obsLambda ⟨sys.controlChannel.inputMap t u +
            duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx⟩ +
            sys.feedthrough (u t)) ∧
      ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤
        ((exists_l2_duhamel_feedback_sol stab).choose *
          sys.controlChannel.traj_obs_l2.choose) ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2 :=
  have hy0 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu).choose_spec
  have hfb := (exists_l2_duhamel_feedback_sol stab).choose_spec.2 (inputForcing sys hu) hy0.1
  have hy := hfb.choose_spec
  ⟨hfb.choose, hy.1, hy.2.1, by
    filter_upwards [hy0.2.1, hy.2.1] with t ⟨hx0, hy0t⟩ ⟨hxd, hyd⟩
    have hx : sys.controlChannel.inputMap t u +
        duhamelIntegral sys.semigroup (fun s ↦ stab.L (hfb.choose s)) t ∈ sys.obsLambda.domain :=
      sys.obsLambda.domain.add_mem hx0 hxd
    refine ⟨hx, ?_⟩
    have hsub : (⟨sys.controlChannel.inputMap t u +
          duhamelIntegral sys.semigroup (fun s ↦ stab.L (hfb.choose s)) t, hx⟩ :
          sys.obsLambda.domain) =
        ⟨sys.controlChannel.inputMap t u, hx0⟩ +
          ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (hfb.choose s)) t, hxd⟩ := rfl
    have hy0t' : inputForcing sys hu t =
        sys.obsLambda ⟨sys.controlChannel.inputMap t u, hx0⟩ +
          sys.controlChannel.feedthrough (u t) := hy0t
    rw [hyd, hy0t', hsub, sys.obsLambda.map_add, sys.controlChannel_feedthrough_eq]
    abel,
    by
      calc ∫ t in Ioc 0 1, ‖hfb.choose t‖ ^ 2
          ≤ (exists_l2_duhamel_feedback_sol stab).choose ^ 2 *
              ∫ t in Ioc 0 1, ‖inputForcing sys hu t‖ ^ 2 := hy.2.2
        _ ≤ (exists_l2_duhamel_feedback_sol stab).choose ^ 2 *
              (sys.controlChannel.traj_obs_l2.choose ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy0.2.2 (sq_nonneg _)
        _ = ((exists_l2_duhamel_feedback_sol stab).choose *
              sys.controlChannel.traj_obs_l2.choose) ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2 := by ring⟩

private theorem inputObsTuple_unique {u1 u2 : ℝ → U} (hu1 : MemL2Loc u1) (hu2 : MemL2Loc u2)
    {T : ℝ} (hT : 0 ≤ T) (hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), u1 s = u2 s) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      (inputObsTuple stab hu1).1 t = (inputObsTuple stab hu2).1 t := by
  have hy0_1 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu1).choose_spec
  have hy0_2 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu2).choose_spec
  refine l2_duhamel_feedback_unique_Ioc stab hT (inputObsTuple stab hu1).2.1
    (inputObsTuple stab hu2).2.1 ?_
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (inputObsTuple stab hu1).2.2.1)
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (inputObsTuple stab hu2).2.2.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0_1.2.1,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0_2.2.1]
    with t ht hut ⟨hx1, ho1⟩ ⟨hx2, ho2⟩
  have hphi : sys.controlChannel.inputMap t u1 = sys.controlChannel.inputMap t u2 :=
    sys.controlChannel.inputMap_congr ht.1.le
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae)
  have hsub : (⟨sys.controlChannel.inputMap t u1, hx1⟩ : sys.obsLambda.domain) =
      ⟨sys.controlChannel.inputMap t u2, hx2⟩ := Subtype.ext hphi
  dsimp only [inputForcing]
  rw [ho1, ho2, hsub, hut]

private noncomputable def inputStateOfL2 {u : ℝ → U} (hu : MemL2Loc u) (t : ℝ) : X :=
  sys.controlChannel.inputMap t u +
    duhamelIntegral sys.semigroup (fun s ↦ stab.L ((inputObsTuple stab hu).1 s)) t

private theorem inputStateOfL2_congr {u1 u2 : ℝ → U} (hu1 : MemL2Loc u1) (hu2 : MemL2Loc u2)
    {t : ℝ} (ht : 0 ≤ t) (hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), u1 s = u2 s) :
    inputStateOfL2 stab hu1 t = inputStateOfL2 stab hu2 t := by
  dsimp only [inputStateOfL2]
  rw [sys.controlChannel.inputMap_congr ht hae, duhamelIntegral_congr sys.semigroup (by
    filter_upwards [inputObsTuple_unique stab hu1 hu2 ht hae] with s hs; rw [hs])]

/-- Output-injection input-to-state map $\Phi_t^L u$ solving
$\Phi_t^L u = \Phi_t u + \int_0^t T(t - s) L (C_\Lambda \Phi_s^L u + D u(s))\,ds$ for
locally square-integrable inputs $u$ (and $0$ for $t \le 0$). -/
def outputInjectionInputMap (t : ℝ) (u : ℝ → U) : X :=
  let := Classical.propDecidable
  if _ht : 0 < t then
    if hu : MemL2Loc ((Ioc 0 t).indicator u) then inputStateOfL2 stab hu t else 0
  else 0

private theorem outputInjectionInputMap_eq_inputStateOfL2 {u : ℝ → U} (hu : MemL2Loc u)
    {t : ℝ} (ht : 0 ≤ t) :
    stab.outputInjectionInputMap t u = inputStateOfL2 stab hu t := by
  let := Classical.propDecidable
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [outputInjectionInputMap, inputStateOfL2, sys.controlChannel.inputMap_zero_time,
      duhamelIntegral_zero_time]
  · have hu_ind : MemL2Loc ((Ioc 0 t).indicator u) := memL2Loc_indicator_Ioc hu 0 t
    simp only [outputInjectionInputMap, ht_pos, ↓reduceDIte, hu_ind]
    refine inputStateOfL2_congr stab hu_ind hu ht_pos.le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Set.indicator_of_mem hs _

/-- $\Phi_t^L u = 0$ for $t \le 0$. -/
theorem outputInjectionInputMap_nonpos {t : ℝ} (u : ℝ → U) (ht : t ≤ 0) :
    stab.outputInjectionInputMap t u = 0 := by
  let := Classical.propDecidable
  simp only [outputInjectionInputMap, not_lt.mpr ht, ↓reduceDIte]

/-- Causality: $\Phi_t^L u$ depends only on the a.e. restriction of $u$ to $(0, t]$. -/
theorem outputInjectionInputMap_congr {t : ℝ} {u1 u2 : ℝ → U} (ht : 0 ≤ t)
    (h : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), u1 s = u2 s) :
    stab.outputInjectionInputMap t u1 = stab.outputInjectionInputMap t u2 := by
  let := Classical.propDecidable
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [stab.outputInjectionInputMap_nonpos]
  · have hind_ae : (Ioc 0 t).indicator u1 =ᵐ[volume.restrict (Ioi 0)]
        (Ioc 0 t).indicator u2 := by
      have h0 : volume {s : ℝ | s ∈ Ioc 0 t ∧ u1 s ≠ u2 s} = 0 := by
        have h' : volume.restrict (Ioc 0 t) {s : ℝ | u1 s ≠ u2 s} = 0 := h
        rwa [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet, inter_comm] at h'
      refine ae_restrict_of_ae (ae_iff.mpr (measure_mono_null (fun s hs ↦ ?_) h0))
      by_cases hmem : s ∈ Ioc 0 t
      · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hmem] at hs; exact ⟨hmem, hs⟩
      · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hmem, not_true_eq_false] at hs
    by_cases hu1 : MemL2Loc ((Ioc 0 t).indicator u1)
    · have hu2 : MemL2Loc ((Ioc 0 t).indicator u2) := hu1.congr_ae hind_ae
      simp only [outputInjectionInputMap, ht_pos, ↓reduceDIte, hu1, hu2]
      refine inputStateOfL2_congr stab hu1 hu2 ht_pos.le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h] with s hs hsu
      simp [Set.indicator_of_mem hs, hsu]
    · have hu2 : ¬ MemL2Loc ((Ioc 0 t).indicator u2) := fun hm ↦ hu1 (hm.congr_ae hind_ae.symm)
      simp only [outputInjectionInputMap, ht_pos, ↓reduceDIte, hu1, hu2]

/-- Additivity of $\Phi_t^L$ on $L^2_{\mathrm{loc}}(0, \infty; U)$. -/
theorem outputInjectionInputMap_add (t : ℝ) {u1 u2 : ℝ → U}
    (hu1 : MemL2Loc u1) (hu2 : MemL2Loc u2) :
    stab.outputInjectionInputMap t (fun s ↦ u1 s + u2 s) =
      stab.outputInjectionInputMap t u1 + stab.outputInjectionInputMap t u2 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [stab.outputInjectionInputMap_nonpos _ ht]
  · have hu12 : MemL2Loc (fun s ↦ u1 s + u2 s) := hu1.add hu2
    rw [outputInjectionInputMap_eq_inputStateOfL2 stab hu12 ht.le,
      outputInjectionInputMap_eq_inputStateOfL2 stab hu1 ht.le,
      outputInjectionInputMap_eq_inputStateOfL2 stab hu2 ht.le]
    let y1 := (inputObsTuple stab hu1).1; let y2 := (inputObsTuple stab hu2).1
    let y12 := (inputObsTuple stab hu12).1
    have hy0_1 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu1).choose_spec
    have hy0_2 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu2).choose_spec
    have hy0_12 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu12).choose_spec
    have hae_y : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), y12 s = y1 s + y2 s := by
      refine l2_duhamel_feedback_unique_Ioc stab ht.le (y0_1 := inputForcing sys hu12)
        (y0_2 := fun s ↦ inputForcing sys hu1 s + inputForcing sys hu2 s)
        (inputObsTuple stab hu12).2.1
        ((inputObsTuple stab hu1).2.1.add (inputObsTuple stab hu2).2.1) ?_
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
          (inputObsTuple stab hu12).2.2.1) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0_12.2.1,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0_1.2.1,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0_2.2.1]
          with s _ ⟨hx12, ho12⟩ ⟨hx1, ho1⟩ ⟨hx2, ho2⟩
        have hadd := sys.controlChannel.inputMap_add s hu1 hu2
        have hx_s : (⟨sys.controlChannel.inputMap s (fun r ↦ u1 r + u2 r), hx12⟩ :
            sys.obsLambda.domain) = ⟨sys.controlChannel.inputMap s u1, hx1⟩ +
              ⟨sys.controlChannel.inputMap s u2, hx2⟩ := Subtype.ext hadd
        dsimp only [inputForcing]
        rw [ho12, ho1, ho2, hx_s, sys.obsLambda.map_add, sys.controlChannel.feedthrough.map_add]
        abel
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
            (inputObsTuple stab hu1).2.2.1,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
            (inputObsTuple stab hu2).2.2.1] with s ⟨hx1, ho1⟩ ⟨hx2, ho2⟩
        have hadd := duhamelIntegral_add sys.semigroup s ((inputObsTuple stab hu1).2.1.comp_clm
          stab.L) ((inputObsTuple stab hu2).2.1.comp_clm stab.L)
        have hcon : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y1 r + y2 r)) s =
            duhamelIntegral sys.semigroup (fun r ↦ stab.L (y1 r) + stab.L (y2 r)) s :=
          duhamelIntegral_congr sys.semigroup (Eventually.of_forall fun r ↦ map_add _ _ _)
        have hx : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y1 r + y2 r)) s ∈
            sys.obsLambda.domain := (hcon.trans hadd) ▸ sys.obsLambda.domain.add_mem hx1 hx2
        refine ⟨hx, ?_⟩
        have hsub : (⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (y1 r + y2 r)) s, hx⟩ :
            sys.obsLambda.domain) = ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (y1 r)) s,
              hx1⟩ + ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (y2 r)) s, hx2⟩ :=
          Subtype.ext (hcon.trans hadd)
        dsimp only [y1, y2]
        rw [hsub, sys.obsLambda.map_add, ho1, ho2]; abel
    have hdu : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y12 s)) t =
        duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s)) t +
          duhamelIntegral sys.semigroup (fun s ↦ stab.L (y2 s)) t := by
      have h1 : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y12 s)) t =
          duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s) + stab.L (y2 s)) t :=
        duhamelIntegral_congr sys.semigroup (by
          filter_upwards [hae_y] with s hs; rw [hs, map_add])
      rw [h1]
      exact duhamelIntegral_add sys.semigroup t ((inputObsTuple stab hu1).2.1.comp_clm stab.L)
        ((inputObsTuple stab hu2).2.1.comp_clm stab.L)
    dsimp only [inputStateOfL2]
    rw [sys.controlChannel.inputMap_add t hu1 hu2, hdu]; abel

/-- Complex homogeneity of $\Phi_t^L$ on $L^2_{\mathrm{loc}}(0, \infty; U)$. -/
theorem outputInjectionInputMap_smul (t : ℝ) (c : ℂ) {u : ℝ → U} (hu : MemL2Loc u) :
    stab.outputInjectionInputMap t (fun s ↦ c • u s) = c • stab.outputInjectionInputMap t u := by
  rcases le_or_gt t 0 with ht | ht
  · simp [stab.outputInjectionInputMap_nonpos _ ht]
  · have hcu : MemL2Loc (fun s ↦ c • u s) := hu.const_smul c
    rw [outputInjectionInputMap_eq_inputStateOfL2 stab hcu ht.le,
      outputInjectionInputMap_eq_inputStateOfL2 stab hu ht.le]
    let y := (inputObsTuple stab hu).1; let yc := (inputObsTuple stab hcu).1
    have hy0 := (sys.controlChannel.traj_obs_l2.choose_spec.2 hu).choose_spec
    have hy0c := (sys.controlChannel.traj_obs_l2.choose_spec.2 hcu).choose_spec
    have hae_y : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), yc s = c • y s := by
      refine l2_duhamel_feedback_unique_Ioc stab ht.le
        (y0_1 := inputForcing sys hcu) (y0_2 := fun s ↦ c • inputForcing sys hu s)
        (inputObsTuple stab hcu).2.1
        ((inputObsTuple stab hu).2.1.const_smul c) ?_
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
          (inputObsTuple stab hcu).2.2.1) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0c.2.1,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy0.2.1]
          with s _ ⟨hxc, hoc⟩ ⟨hx, ho⟩
        have hsm := sys.controlChannel.inputMap_smul s c hu
        have hx_s : (⟨sys.controlChannel.inputMap s (fun r ↦ c • u r), hxc⟩ :
            sys.obsLambda.domain) = c • ⟨sys.controlChannel.inputMap s u, hx⟩ :=
          Subtype.ext hsm
        dsimp only [inputForcing]
        rw [hoc, ho, hx_s, sys.obsLambda.map_smul, sys.controlChannel.feedthrough.map_smul,
          smul_add]
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
            (inputObsTuple stab hu).2.2.1] with s ⟨hx, ho⟩
        have hsm := duhamelIntegral_smul sys.semigroup sys.isComplexLinear s c
          (fun r ↦ stab.L ((inputObsTuple stab hu).1 r))
        have hcon : duhamelIntegral sys.semigroup (fun r ↦ stab.L (c • y r)) s =
            duhamelIntegral sys.semigroup (fun r ↦ c • stab.L (y r)) s :=
          duhamelIntegral_congr sys.semigroup (Eventually.of_forall fun r ↦ map_smul _ _ _)
        have hxc : duhamelIntegral sys.semigroup (fun r ↦ stab.L (c • y r)) s ∈
            sys.obsLambda.domain := (hcon.trans hsm) ▸ sys.obsLambda.domain.smul_mem c hx
        refine ⟨hxc, ?_⟩
        have hsub : (⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (c • y r)) s, hxc⟩ :
            sys.obsLambda.domain) = c • ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (y r)) s,
              hx⟩ := Subtype.ext (hcon.trans hsm)
        dsimp only [y]
        rw [hsub, sys.obsLambda.map_smul, ho, smul_add]
    have hdu : duhamelIntegral sys.semigroup (fun s ↦ stab.L (yc s)) t =
        c • duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t := by
      have h1 : duhamelIntegral sys.semigroup (fun s ↦ stab.L (yc s)) t =
          duhamelIntegral sys.semigroup (fun s ↦ c • stab.L (y s)) t :=
        duhamelIntegral_congr sys.semigroup (by
          filter_upwards [hae_y] with s hs; rw [hs, map_smul])
      rw [h1]
      exact duhamelIntegral_smul sys.semigroup sys.isComplexLinear t c
        (fun s ↦ stab.L ((inputObsTuple stab hu).1 s))
    dsimp only [inputStateOfL2]
    rw [sys.controlChannel.inputMap_smul t c hu, hdu, smul_add]

/-- Cocycle identity: $\Phi_{s+t}^L u = T_L(s) \Phi_t^L u + \Phi_s^L u(\cdot + t)$ for
$s, t \ge 0$ and $u \in L^2_{\mathrm{loc}}(0, \infty; U)$. -/
theorem outputInjectionInputMap_cocycle {s t : ℝ} {u : ℝ → U}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : MemL2Loc u) :
    stab.outputInjectionInputMap (s + t) u =
      stab.outputInjectionSemigroup.realOperator s (stab.outputInjectionInputMap t u) +
        stab.outputInjectionInputMap s (fun r ↦ u (r + t)) := by
  let x_t : X := stab.outputInjectionInputMap t u
  let u_sh : ℝ → U := fun r ↦ u (r + t)
  have hu_sh : MemL2Loc u_sh := hu.shift ht
  let y := (inputObsTuple stab hu).1
  let y_sh : ℝ → Y := fun r ↦ y (r + t)
  let y_ush := (inputObsTuple stab hu_sh).1
  have hy_sh_l2 : MemL2Loc y_sh := (inputObsTuple stab hu).2.1.shift ht
  let dy : ℝ → Y := fun r ↦ y_sh r - y_ush r
  have hdy_l2 : MemL2Loc dy := hy_sh_l2.sub (inputObsTuple stab hu_sh).2.1
  let d : ℝ → X := fun τ ↦
    sys.semigroup.realOperator τ x_t + duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)) τ
  have hd_eq : ∀ {τ : ℝ}, 0 ≤ τ →
      d τ = stab.outputInjectionInputMap (τ + t) u - stab.outputInjectionInputMap τ u_sh := by
    intro τ hτ
    rw [outputInjectionInputMap_eq_inputStateOfL2 stab hu (add_nonneg hτ ht),
      outputInjectionInputMap_eq_inputStateOfL2 stab hu_sh hτ]
    have hxt_eq : x_t = inputStateOfL2 stab hu t :=
      outputInjectionInputMap_eq_inputStateOfL2 stab hu ht
    dsimp only [d]; rw [hxt_eq]; dsimp only [inputStateOfL2]
    rw [map_add, sys.controlChannel.inputMap_cocycle hτ ht hu,
      duhamelIntegral_cocycle sys.semigroup hτ ht ((inputObsTuple stab hu).2.1.comp_clm stab.L)]
    have hdu_sub : duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)) τ =
        duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_sh r)) τ -
          duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_ush r)) τ := by
      have hc : duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)) τ =
          duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_sh r) - stab.L (y_ush r)) τ :=
        duhamelIntegral_congr sys.semigroup (Eventually.of_forall fun r ↦ map_sub _ _ _)
      rw [hc]
      exact duhamelIntegral_sub sys.semigroup sys.isComplexLinear τ (hy_sh_l2.comp_clm stab.L)
        ((inputObsTuple stab hu_sh).2.1.comp_clm stab.L)
    rw [hdu_sub]; change _ = _; abel
  have hd_cont : ContinuousOn d (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici x_t).add
      (duhamelIntegral_continuousOn sys.semigroup (hdy_l2.comp_clm stab.L))
  have hd0 : d 0 = x_t := by simp [d, sys.semigroup.realOperator_zero, duhamelIntegral_zero_time]
  have hy_sh_ae : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∃ hx : inputStateOfL2 stab hu (τ + t) ∈ sys.obsLambda.domain,
        y_sh τ = sys.obsLambda ⟨inputStateOfL2 stab hu (τ + t), hx⟩ + sys.feedthrough (u_sh τ) :=
    ae_restrict_Ioi_add_shift ht (inputObsTuple stab hu).2.2.2.1
  have hdy_ae : ∀ᵐ τ ∂(volume.restrict (Ioi 0)),
      ∃ hx : d τ ∈ sys.obsLambda.domain, dy τ = sys.obsLambda ⟨d τ, hx⟩ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hy_sh_ae,
      (inputObsTuple stab hu_sh).2.2.2.1] with τ hτ ⟨hx1, ho1⟩ ⟨hx2, ho2⟩
    have hdt : d τ = inputStateOfL2 stab hu (τ + t) - inputStateOfL2 stab hu_sh τ := by
      rw [hd_eq hτ.le, outputInjectionInputMap_eq_inputStateOfL2 stab hu (add_nonneg hτ.le ht),
        outputInjectionInputMap_eq_inputStateOfL2 stab hu_sh hτ.le]
    have hx : d τ ∈ sys.obsLambda.domain := hdt ▸ sys.obsLambda.domain.sub_mem hx1 hx2
    refine ⟨hx, ?_⟩
    have hsub : (⟨d τ, hx⟩ : sys.obsLambda.domain) =
        ⟨inputStateOfL2 stab hu (τ + t), hx1⟩ - ⟨inputStateOfL2 stab hu_sh τ, hx2⟩ :=
      Subtype.ext hdt
    change y_sh τ - y_ush τ = sys.obsLambda ⟨d τ, hx⟩
    dsimp only [y_ush]
    rw [ho1, ho2, hsub, sys.obsLambda.map_sub]
    dsimp only [u_sh]; abel
  have hd_weak : ∀ (τ : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ τ →
      ⟪d τ - x_t, (phi : X)⟫_ℂ =
        ∫ r in Ioc 0 τ, (⟪d r, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (dy r), (phi : X)⟫_ℂ) := by
    intro τ phi hτ
    have h1 := realOperator_weak sys.semigroup sys.isComplexLinear x_t τ phi hτ
    change ⟪sys.semigroup.realOperator τ x_t - x_t, (phi : X)⟫_ℂ =
      ∫ r in Ioc 0 τ, ⟪sys.semigroup.realOperator r x_t, sys.generator.adjoint phi⟫_ℂ at h1
    have h2 := duhamelIntegral_weak sys.semigroup sys.isComplexLinear (hdy_l2.comp_clm stab.L)
      τ phi hτ
    change ⟪duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)) τ, (phi : X)⟫_ℂ =
      ∫ r in Ioc 0 τ, (⟪duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)) r,
        sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (dy r), (phi : X)⟫_ℂ) at h2
    have hsub : d τ - x_t = (sys.semigroup.realOperator τ x_t - x_t) +
        duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)) τ := by dsimp [d]; abel
    rw [hsub, inner_add_left, h1, h2]
    have hiT : IntegrableOn (fun r ↦ sys.semigroup.realOperator r x_t) (Ioc 0 τ) volume :=
      ((sys.semigroup.realOperator_continuousOn_Ici x_t |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hiD : IntegrableOn (duhamelIntegral sys.semigroup (fun r ↦ stab.L (dy r)))
        (Ioc 0 τ) volume :=
      ((duhamelIntegral_continuousOn sys.semigroup (hdy_l2.comp_clm stab.L) |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hiL : IntegrableOn (fun r ↦ stab.L (dy r)) (Ioc 0 τ) volume :=
      (hdy_l2.comp_clm stab.L).integrableOn hτ
    have hadd := (integral_add (integrable_inner_left hiT (sys.generator.adjoint phi))
      ((integrable_inner_left hiD (sys.generator.adjoint phi)).add
        (integrable_inner_left hiL (phi : X)))).symm
    dsimp only [Pi.add_apply] at hadd
    rw [hadd]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    simp only [d, inner_add_left]; ring
  have hd_TL := stab.outputInjection_weak_unique hd_cont hd0 hdy_l2 hdy_ae hd_weak hs
  rw [hd_eq hs] at hd_TL
  exact eq_add_of_sub_eq hd_TL

/-- Unit-interval $L^2$-admissibility bound
$\|\Phi_t^L u\|_X^2 \le C_{\mathrm{in}}^L{}^2 \int_0^t \|u(s)\|_U^2\,ds$ for $0 \le t \le 1$. -/
theorem outputInjectionInputMap_bound_unit :
    ∃ C_Lin : ℝ, 0 ≤ C_Lin ∧ ∀ {t : ℝ} {u : ℝ → U},
      0 ≤ t → t ≤ 1 → MemL2Loc u →
      ‖stab.outputInjectionInputMap t u‖ ^ 2 ≤ C_Lin ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
  obtain ⟨C_in, _, hCin⟩ := sys.controlChannel.inputMap_bound_unit
  obtain ⟨C_du, _, hCdu⟩ := duhamelIntegral_bound_of_le sys.semigroup zero_le_one
  let C_fb : ℝ := (exists_l2_duhamel_feedback_sol stab).choose
  let C_io : ℝ := sys.controlChannel.traj_obs_l2.choose
  let C_Lin : ℝ := Real.sqrt (2 * C_in ^ 2 + 2 * (C_du * ‖stab.L‖ * (C_fb * C_io)) ^ 2)
  refine ⟨C_Lin, Real.sqrt_nonneg _, fun {t u} ht ht1 hu ↦ ?_⟩
  have hC_sq : C_Lin ^ 2 = 2 * C_in ^ 2 + 2 * (C_du * ‖stab.L‖ * (C_fb * C_io)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  let u_t : ℝ → U := (Ioc 0 t).indicator u
  have hu_t : MemL2Loc u_t := memL2Loc_indicator_Ioc hu 0 t
  have hcon_in : stab.outputInjectionInputMap t u = inputStateOfL2 stab hu_t t := by
    rw [← outputInjectionInputMap_eq_inputStateOfL2 stab hu_t ht]
    refine stab.outputInjectionInputMap_congr ht ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (Set.indicator_of_mem hs _).symm
  have h1 : ‖sys.controlChannel.inputMap t u_t‖ ^ 2 ≤
      C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
    have hcon_phi : sys.controlChannel.inputMap t u_t = sys.controlChannel.inputMap t u :=
      sys.controlChannel.inputMap_congr ht (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact Set.indicator_of_mem hs _)
    rw [hcon_phi]
    exact hCin ht ht1 hu
  have hut_int : (∫ s in Ioc 0 1, ‖u_t s‖ ^ 2) = ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
    have hu_int1 : IntegrableOn (fun s ↦ ‖u_t s‖ ^ 2) (Ioc 0 1) volume :=
      hu_t.integrableOn_norm_sq zero_le_one
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hu_int1.mono_set (Ioc_subset_Ioc_right ht1)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht1).mpr
        (hu_int1.mono_set (Ioc_subset_Ioc_left ht)))
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht1,
      intervalIntegral.integral_of_le zero_le_one] at hsplit
    have htail : (∫ s in Ioc t 1, ‖u_t s‖ ^ 2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : s ∉ Ioc 0 t := fun hm ↦ by linarith [hs.1, hm.2]
      simp [u_t, hnot]
    have hhead : (∫ s in Ioc 0 t, ‖u_t s‖ ^ 2) = ∫ s in Ioc 0 t, ‖u s‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [u_t, hs]
    rw [← hsplit, htail, add_zero, hhead]
  let y_t := (inputObsTuple stab hu_t).1
  have hy_t_l2 : MemL2Loc y_t := (inputObsTuple stab hu_t).2.1
  have h2 : ‖duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t‖ ^ 2 ≤
      (C_du * ‖stab.L‖ * (C_fb * C_io)) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
    have hdu := hCdu ht ht1 (hy_t_l2.comp_clm stab.L)
    have hL_pt : (∫ s in Ioc 0 t, ‖stab.L (y_t s)‖ ^ 2) ≤
        ‖stab.L‖ ^ 2 * ∫ s in Ioc 0 t, ‖y_t s‖ ^ 2 := by
      have hpt : (∫ s in Ioc 0 t, ‖stab.L (y_t s)‖ ^ 2) ≤
          ∫ s in Ioc 0 t, ‖stab.L‖ ^ 2 * ‖y_t s‖ ^ 2 := by
        refine integral_mono ((hy_t_l2.comp_clm stab.L).integrableOn_norm_sq ht)
          ((hy_t_l2.integrableOn_norm_sq ht).const_mul _) fun s ↦ ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (stab.L.le_opNorm _) 2).trans_eq (mul_pow _ _ _)
      rwa [integral_const_mul] at hpt
    have hy_mono : (∫ s in Ioc 0 t, ‖y_t s‖ ^ 2) ≤ ∫ s in Ioc 0 1, ‖y_t s‖ ^ 2 :=
      setIntegral_mono_set (hy_t_l2.integrableOn_norm_sq zero_le_one)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun s (hs : s ∈ Ioc 0 t) ↦ ⟨hs.1, hs.2.trans ht1⟩)
    have hy_bd := ((inputObsTuple stab hu_t).2.2.2.2).trans_eq (by rw [hut_int])
    calc ‖duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t‖ ^ 2
        ≤ C_du ^ 2 * ∫ s in Ioc 0 t, ‖stab.L (y_t s)‖ ^ 2 := hdu
      _ ≤ C_du ^ 2 * (‖stab.L‖ ^ 2 * ∫ s in Ioc 0 t, ‖y_t s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hL_pt (sq_nonneg _)
      _ ≤ C_du ^ 2 * (‖stab.L‖ ^ 2 * ∫ s in Ioc 0 1, ‖y_t s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_mono (sq_nonneg _)) (sq_nonneg _)
      _ ≤ C_du ^ 2 * (‖stab.L‖ ^ 2 * ((C_fb * C_io) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_bd (sq_nonneg _)) (sq_nonneg _)
      _ = (C_du * ‖stab.L‖ * (C_fb * C_io)) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by ring
  have htri := norm_add_le (sys.controlChannel.inputMap t u_t)
    (duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t)
  have hsq : ‖stab.outputInjectionInputMap t u‖ ^ 2 ≤
      2 * ‖sys.controlChannel.inputMap t u_t‖ ^ 2 +
        2 * ‖duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t‖ ^ 2 := by
    rw [hcon_in]; dsimp only [inputStateOfL2]
    nlinarith [norm_nonneg (sys.controlChannel.inputMap t u_t +
      duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t),
      norm_nonneg (sys.controlChannel.inputMap t u_t),
      norm_nonneg (duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t),
      sq_nonneg (‖sys.controlChannel.inputMap t u_t‖ -
        ‖duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t‖)]
  calc ‖stab.outputInjectionInputMap t u‖ ^ 2
      ≤ 2 * ‖sys.controlChannel.inputMap t u_t‖ ^ 2 +
          2 * ‖duhamelIntegral sys.semigroup (fun s ↦ stab.L (y_t s)) t‖ ^ 2 := hsq
    _ ≤ 2 * (C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) +
          2 * ((C_du * ‖stab.L‖ * (C_fb * C_io)) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) := by
        gcongr
    _ = C_Lin ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by rw [hC_sq]; ring

/-- Input-output $L^2_{\mathrm{loc}}$ regularity, unit-interval $L^2$ gain bound, and weak PDE
characterization of $\Phi_t^L u$. -/
theorem outputInjectionInputMap_obs_weak :
    ∃ C_Lio : ℝ, 0 ≤ C_Lio ∧ ∀ {u : ℝ → U}, MemL2Loc u →
      ∃ y : ℝ → Y, MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : stab.outputInjectionInputMap t u ∈ sys.obsLambda.domain,
            y t = sys.obsLambda ⟨stab.outputInjectionInputMap t u, hx⟩ + sys.feedthrough (u t)) ∧
        (∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_Lio ^ 2 * ∫ t in Ioc 0 1, ‖u t‖ ^ 2) ∧
        ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
          ⟪stab.outputInjectionInputMap t u, (phi : X)⟫_ℂ =
            ∫ s in Ioc 0 t,
              (⟪stab.outputInjectionInputMap s u, sys.generator.adjoint phi⟫_ℂ +
                ⟪u s, sys.controlAdj phi⟫_ℂ + ⟪stab.L (y s), (phi : X)⟫_ℂ) := by
  let C_fb := (exists_l2_duhamel_feedback_sol stab).choose
  let C_io := sys.controlChannel.traj_obs_l2.choose
  have hCfb := (exists_l2_duhamel_feedback_sol stab).choose_spec.1
  have hCio := sys.controlChannel.traj_obs_l2.choose_spec.1
  refine ⟨C_fb * C_io, mul_nonneg hCfb hCio, fun {u} hu ↦ ?_⟩
  let y := (inputObsTuple stab hu).1
  refine ⟨y, (inputObsTuple stab hu).2.1, ?_, (inputObsTuple stab hu).2.2.2.2,
    fun t phi ht ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (inputObsTuple stab hu).2.2.2.1] with t ht_pos ⟨hx, hyt⟩
    have hphi := outputInjectionInputMap_eq_inputStateOfL2 stab hu ht_pos.le
    have hx' : stab.outputInjectionInputMap t u ∈ sys.obsLambda.domain := hphi.symm ▸ hx
    refine ⟨hx', ?_⟩
    have hsub : (⟨sys.controlChannel.inputMap t u +
          duhamelIntegral sys.semigroup (fun s ↦ stab.L ((inputObsTuple stab hu).1 s)) t, hx⟩ :
          sys.obsLambda.domain) = ⟨stab.outputInjectionInputMap t u, hx'⟩ := Subtype.ext hphi.symm
    exact hyt.trans (by rw [hsub])
  · have hw1 := sys.controlChannel.inputMap_weak hu t phi ht
    have hphi_adj : ∀ {T1 T2 : X →ₗ.[ℂ] X} (hT : T1 = T2)
        (x1 : T1.adjoint.domain) (x2 : T2.adjoint.domain),
        (x1 : X) = x2 → (T1.adjoint x1 : X) = (T2.adjoint x2 : X) := by
      intro T1 T2 hT x1 x2 hx; subst hT; cases x1; cases x2; cases hx; rfl
    simp_rw [hphi_adj sys.generator_def.symm phi phi rfl, sys.controlChannel_adj_eq] at hw1
    have hw2 := duhamelIntegral_weak sys.semigroup sys.isComplexLinear
      ((inputObsTuple stab hu).2.1.comp_clm stab.L) t phi ht
    change ⟪duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) s,
        sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (y s), (phi : X)⟫_ℂ) at hw2
    rw [outputInjectionInputMap_eq_inputStateOfL2 stab hu ht]
    change ⟪sys.controlChannel.inputMap t u +
        duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, (phi : X)⟫_ℂ = _
    rw [inner_add_left, hw1, hw2]
    have hiPhi : IntegrableOn (fun s ↦ sys.controlChannel.inputMap s u) (Ioc 0 t) volume :=
      ((sys.controlChannel.inputMap_continuousOn hu |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hiD : IntegrableOn (duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)))
        (Ioc 0 t) volume :=
      ((duhamelIntegral_continuousOn sys.semigroup ((inputObsTuple stab hu).2.1.comp_clm
        stab.L) |>.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hiU : IntegrableOn u (Ioc 0 t) volume := hu.integrableOn ht
    have hiL : IntegrableOn (fun s ↦ stab.L (y s)) (Ioc 0 t) volume :=
      ((inputObsTuple stab hu).2.1.comp_clm stab.L).integrableOn ht
    have hadd := (integral_add ((integrable_inner_left hiPhi (sys.generator.adjoint phi)).add
        (integrable_inner_left hiU (sys.controlAdj phi)))
      ((integrable_inner_left hiD (sys.generator.adjoint phi)).add
        (integrable_inner_left hiL (phi : X)))).symm
    dsimp only [Pi.add_apply] at hadd
    rw [hadd]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [outputInjectionInputMap_eq_inputStateOfL2 stab hu hs.1.le]
    dsimp only [inputStateOfL2]
    rw [inner_add_left]
    ring

end FeedbackStabilizable

end Papers.arxiv_2203_09871
