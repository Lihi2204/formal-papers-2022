module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v2, https://arxiv.org/abs/2207.06645v2, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.DuhamelOperator
public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.PullbackConnection

/-!
# Local Well-Posedness, Non-Vacuity Witness, and Duhamel `(1, 1)` Bound Erratum

This module completes the formalization of `arXiv:2207.06645`:

1. `local_existence_viscoelastic_wave` (**Theorem 1.4**, `\label{thm22}`, `main.tex:258–260`):
   local existence and uniqueness of mild solutions in $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$
   for $n = \dim G \ge 3$ and $1 < p \le \frac{n}{n-2}$.
2. `exists_compact_connected_lieGroup_dim_ge_three`: concrete non-vacuity witness on the
   3-torus $\mathbb{T}^3 = \mathrm{Multiplicative}(\mathrm{UnitAddTorus}(\mathrm{Fin}\ 3))$ showing
   that the hypotheses of Theorem 1.1 and Theorem 1.4 are jointly inhabited.
3. `erratum_duhamel_L2_bound_fails_at_one_one`: counterexample demonstrating that the paper's
   claimed uniform $L^2$ operator bound $\|\partial_t (-\mathcal{L})^{1/2} E_1(\tau)\|_{L^2 \to L^2}
   \lesssim (1 + \tau)^{-3/2}$ in `\eqref{f}` fails near $\tau \to 0^+$ when $u_1 \in L^2 \setminus
   H_{\mathcal{L}}^1$ (consistent with Remark 1.2).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold

namespace Papers.arxiv_2207_06645

section LocalWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma intervalIntegrable_duhamelIntegrand (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {F : ℝ → Lp ℂ 2 (TauCeti.haarProb G)} {T t : ℝ} (hF : ContinuousOn F (Set.Icc 0 T))
    (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable
      (fun s ↦ wavePropOneSobolev hbi h (max (t - s) 0) (le_max_right _ 0) (F s))
      volume 0 t :=
  ((continuous_wavePropOneSobolev_pair hbi h).comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk
      (hF.mono (Set.Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1

private lemma duhamelIntegral_sub_of_continuousOn (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {F₁ F₂ : ℝ → Lp ℂ 2 (TauCeti.haarProb G)} {T t : ℝ}
    (hF₁ : ContinuousOn F₁ (Set.Icc 0 T)) (hF₂ : ContinuousOn F₂ (Set.Icc 0 T))
    (ht : t ∈ Set.Icc 0 T) :
    duhamelIntegral hbi h F₁ t - duhamelIntegral hbi h F₂ t =
      duhamelIntegral hbi h (fun s ↦ F₁ s - F₂ s) t := by
  rw [duhamelIntegral_def, duhamelIntegral_def, duhamelIntegral_def,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_duhamelIntegrand hbi h hF₁ ht)
      (intervalIntegrable_duhamelIntegrand hbi h hF₂ ht)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_sub]

private lemma wave_nonlinearity_constants (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
    let CLip := (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose
    let CDF := (exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top).choose
    0 < CE ∧ 0 < CLip ∧ 0 < CDF ∧
      (∀ f g : SpectralSobolevH hbi models 1,
        ‖powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g‖ ≤
          CLip * ‖f - g‖ * (‖f‖ ^ (p - 1) + ‖g‖ ^ (p - 1))) ∧
      (∀ f w : SpectralSobolevH hbi models 1,
        ‖powerNonlinearityDeriv h hn hp1 hp_top f w‖ ≤ CDF * ‖f‖ ^ (p - 1) * ‖w‖) :=
  ⟨(exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1,
    (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose_spec.1,
    (exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top).choose_spec.1,
    (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose_spec.2,
    (exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top).choose_spec.2⟩

private lemma duhamelNonlinearOp_val_sub_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 ≤ T) (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1)
    {R_b : ℝ} (_hRb : 0 ≤ R_b) (u v : EvolutionC1Space hbi models T)
    (hu_le : let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT; ‖u‖ ≤ R_b)
    (hv_le : let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT; ‖v‖ ≤ R_b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u).val t -
      (duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ v).val t‖ ≤
    (exists_wavePropOne_memSpectralSobolev hbi h).choose *
      (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose *
      (2 * R_b ^ (p - 1)) * ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖ := by
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  let CLip := (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose
  have h_consts := wave_nonlinearity_constants hbi h hn hp1 hp_top
  have hCE_pos : 0 < CE := h_consts.1
  have hCLip_pos : 0 < CLip := h_consts.2.1
  have hLip := h_consts.2.2.2.1
  rw [duhamelNonlinearOp_val_of_mem hbi h hn hp1 hp_top hT ε u₀ u₁ u ht,
    duhamelNonlinearOp_val_of_mem hbi h hn hp1 hp_top hT ε u₀ u₁ v ht,
    add_sub_add_left_eq_sub]
  let Fu : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦ powerNonlinearity h hn hp1 hp_top (u.val s)
  let Fv : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦ powerNonlinearity h hn hp1 hp_top (v.val s)
  have hFu_cont : ContinuousOn Fu (Set.Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_powerNonlinearity h hn hp1 hp_top u hs).continuousWithinAt
  have hFv_cont : ContinuousOn Fv (Set.Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_powerNonlinearity h hn hp1 hp_top v hs).continuousWithinAt
  rw [duhamelIntegral_sub_of_continuousOn hbi h hFu_cont hFv_cont ht]
  have h1 := norm_duhamelIntegral_le hbi h (hFu_cont.sub hFv_cont) ht
  have h_int_le : ∫ s in (0 : ℝ)..t, ‖Fu s - Fv s‖ ≤
      (CLip * (2 * R_b ^ (p - 1))) * ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      ((hFu_cont.sub hFv_cont).norm.mono (Set.Icc_subset_Icc_right ht.2)
        |>.intervalIntegrable_of_Icc ht.1)
      (((u.continuous_val.sub v.continuous_val).norm.mono (Set.Icc_subset_Icc_right ht.2)
        |>.intervalIntegrable_of_Icc ht.1).const_mul _)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hu_s : ‖u.val s‖ ≤ R_b :=
      (EvolutionC1Space.norm_val_le_normOfSkeleton h u hs_mem).trans hu_le
    have hv_s : ‖v.val s‖ ≤ R_b :=
      (EvolutionC1Space.norm_val_le_normOfSkeleton h v hs_mem).trans hv_le
    calc ‖Fu s - Fv s‖
        ≤ CLip * ‖u.val s - v.val s‖ * (‖u.val s‖ ^ (p - 1) + ‖v.val s‖ ^ (p - 1)) :=
          hLip (u.val s) (v.val s)
      _ ≤ CLip * ‖u.val s - v.val s‖ * (R_b ^ (p - 1) + R_b ^ (p - 1)) := by gcongr
      _ = (CLip * (2 * R_b ^ (p - 1))) * ‖u.val s - v.val s‖ := by ring
  calc ‖duhamelIntegral hbi h (fun s ↦ Fu s - Fv s) t‖
      ≤ CE * ∫ s in (0 : ℝ)..t, ‖Fu s - Fv s‖ := h1
    _ ≤ CE * ((CLip * (2 * R_b ^ (p - 1))) * ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖) :=
        mul_le_mul_of_nonneg_left h_int_le hCE_pos.le
    _ = CE * CLip * (2 * R_b ^ (p - 1)) * ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖ := by ring

private theorem mildSolution_unique (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (hT : 0 < T) (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1)
    (u v : EvolutionC1Space hbi models T)
    (hu : IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ u)
    (hv : IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ v) :
    u = v := by
  have hC := wave_nonlinearity_constants hbi h hn hp1 hp_top
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  let CLip := (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose
  let CDF := (exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top).choose
  have hCE_pos : 0 < CE := hC.1
  have hCLip_pos : 0 < CLip := hC.2.1
  have hCDF_pos : 0 < CDF := hC.2.2.1
  have hDF_le := hC.2.2.2.2
  let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT.le
  let R_st := max ‖u‖ ‖v‖
  have hR_st_nn : 0 ≤ R_st := le_max_of_le_left (norm_nonneg u)
  have hu_Rst : ‖u‖ ≤ R_st := le_max_left _ _
  have hv_Rst : ‖v‖ ≤ R_st := le_max_right _ _
  let L_v := CE * CLip * (2 * R_st ^ (p - 1)) + 1
  let L_d := CE * CDF * R_st ^ (p - 1) + 1
  have hLv_pos : 0 < L_v := by positivity
  have hLd_pos : 0 < L_d := by positivity
  let δ := 1 / (2 * (L_v + L_d))
  have hδ_pos : 0 < δ := by positivity
  have h_step : ∀ m : ℕ, ∀ t ∈ Set.Icc 0 (min T ((m : ℝ) * δ)),
      u.val t = v.val t ∧ u.deriv t = v.deriv t := by
    intro m
    induction m with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT.le, Set.Icc_self,
        Set.mem_singleton_iff] at ht
      subst ht
      refine ⟨?_, ?_⟩
      · rw [isMildSolution_val_zero hu, isMildSolution_val_zero hv]
      · rw [← hu, ← hv,
          duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT.le ε u₀ u₁ u ⟨le_rfl, hT.le⟩,
          duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT.le ε u₀ u₁ v ⟨le_rfl, hT.le⟩,
          isMildSolution_val_zero hu, isMildSolution_val_zero hv,
          duhamelIntegral_zero, duhamelIntegral_zero]
    | succ m ih =>
      let t₀ := min T ((m : ℝ) * δ)
      let τ := min T (((m + 1 : ℕ) : ℝ) * δ)
      have ht₀_ge0 : 0 ≤ t₀ := le_min hT.le (by positivity)
      have hτ_le_T : τ ≤ T := min_le_left _ _
      have ht₀_le_τ : t₀ ≤ τ := min_le_min le_rfl (by push_cast; nlinarith)
      have hτ_sub_t₀ : τ - t₀ ≤ δ := by
        dsimp only [t₀, τ]
        push_cast
        rcases le_total T ((m : ℝ) * δ) with hTm | hTm
        · rw [min_eq_left hTm, min_eq_left (by nlinarith)]
          linarith
        · rw [min_eq_right hTm]
          have : min T (((m : ℝ) + 1) * δ) ≤ ((m : ℝ) + 1) * δ := min_le_right _ _
          linarith
      have hne_seg : ((fun t ↦ ‖u.val t - v.val t‖) '' Set.Icc t₀ τ).Nonempty :=
        ⟨‖u.val t₀ - v.val t₀‖, ⟨t₀, ⟨le_rfl, ht₀_le_τ⟩, rfl⟩⟩
      have hbdd_seg : BddAbove ((fun t ↦ ‖u.val t - v.val t‖) '' Set.Icc t₀ τ) :=
        isCompact_Icc.bddAbove_image
          ((u.continuous_val.sub v.continuous_val).norm.mono
            (Set.Icc_subset_Icc ht₀_ge0 hτ_le_T))
      let M_v := sSup ((fun t ↦ ‖u.val t - v.val t‖) '' Set.Icc t₀ τ)
      have hMv_nn : 0 ≤ M_v :=
        le_trans (norm_nonneg _) (le_csSup hbdd_seg ⟨t₀, ⟨le_rfl, ht₀_le_τ⟩, rfl⟩)
      have hMv_le : M_v ≤ (1 / 2 : ℝ) * M_v := by
        refine csSup_le hne_seg ?_
        rintro _ ⟨t, ht_seg, rfl⟩
        dsimp only
        have ht_T : t ∈ Set.Icc 0 T := ⟨ht₀_ge0.trans ht_seg.1, ht_seg.2.trans hτ_le_T⟩
        have h_eq_N : ‖u.val t - v.val t‖ =
            ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT.le ε u₀ u₁ u).val t -
              (duhamelNonlinearOp hbi h hn hp1 hp_top hT.le ε u₀ u₁ v).val t‖ := by
          rw [hu, hv]
        rw [h_eq_N]
        have h_vd := duhamelNonlinearOp_val_sub_le hbi h hn hp1 hp_top hT.le ε u₀ u₁
          hR_st_nn u v hu_Rst hv_Rst ht_T
        have hint_cont := ((u.continuous_val.sub v.continuous_val).norm.mono
          (Set.Icc_subset_Icc_right ht_T.2)).intervalIntegrable_of_Icc (μ := volume) ht_T.1
        have h_uicc1 : Set.uIcc 0 t₀ ⊆ Set.uIcc 0 t := by
          rw [Set.uIcc_of_le ht₀_ge0, Set.uIcc_of_le ht_T.1]
          exact Set.Icc_subset_Icc_right ht_seg.1
        have h_uicc2 : Set.uIcc t₀ t ⊆ Set.uIcc 0 t := by
          rw [Set.uIcc_of_le ht_seg.1, Set.uIcc_of_le ht_T.1]
          exact Set.Icc_subset_Icc_left ht₀_ge0
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.mono_set h_uicc1) (hint_cont.mono_set h_uicc2)
        dsimp only [Pi.sub_apply] at hadj
        have h_int_zero : ∫ s in (0 : ℝ)..t₀, ‖u.val s - v.val s‖ = 0 := by
          have : ∀ s ∈ Set.uIcc 0 t₀, ‖u.val s - v.val s‖ = 0 := by
            intro s hs
            rw [Set.uIcc_of_le ht₀_ge0] at hs
            rw [(ih s hs).1, sub_self, norm_zero]
          rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
        have h_int_seg : ∫ s in t₀..t, ‖u.val s - v.val s‖ ≤ M_v * |t - t₀| :=
          (Real.le_norm_self _).trans
            (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              rw [Set.uIoc_of_le ht_seg.1] at hs
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact le_csSup hbdd_seg ⟨s, ⟨hs.1.le, hs.2.trans ht_seg.2⟩, rfl⟩)
        have h_int_tot : ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖ ≤ δ * M_v := by
          rw [← hadj, h_int_zero, zero_add]
          rw [abs_of_nonneg (sub_nonneg.mpr ht_seg.1)] at h_int_seg
          have : t - t₀ ≤ δ := by linarith [ht_seg.2]
          calc ∫ s in t₀..t, ‖u.val s - v.val s‖ ≤ M_v * (t - t₀) := h_int_seg
            _ ≤ M_v * δ := mul_le_mul_of_nonneg_left this hMv_nn
            _ = δ * M_v := by ring
        calc ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT.le ε u₀ u₁ u).val t -
              (duhamelNonlinearOp hbi h hn hp1 hp_top hT.le ε u₀ u₁ v).val t‖
            ≤ CE * CLip * (2 * R_st ^ (p - 1)) * ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖ := h_vd
          _ ≤ L_v * (δ * M_v) := by
              have : CE * CLip * (2 * R_st ^ (p - 1)) ≤ L_v := by dsimp only [L_v]; linarith
              exact mul_le_mul this h_int_tot
                (intervalIntegral.integral_nonneg ht_T.1 fun _ _ ↦ norm_nonneg _) hLv_pos.le
          _ ≤ (1 / 2 : ℝ) * M_v := by
              have hLδ : L_v * δ ≤ 1 / 2 := by
                dsimp only [δ]
                rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
                linarith
              calc L_v * (δ * M_v) = (L_v * δ) * M_v := by ring
                _ ≤ (1 / 2 : ℝ) * M_v := mul_le_mul_of_nonneg_right hLδ hMv_nn
      have h_val_tau : ∀ t ∈ Set.Icc 0 τ, u.val t = v.val t := by
        intro t ht
        rcases le_total t t₀ with hle | hge
        · exact (ih t ⟨ht.1, hle⟩).1
        · have hle_Mv : ‖u.val t - v.val t‖ ≤ M_v :=
            le_csSup hbdd_seg ⟨t, ⟨hge, ht.2⟩, rfl⟩
          exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
      have hne_d : ((fun t ↦ ‖u.deriv t - v.deriv t‖) '' Set.Icc t₀ τ).Nonempty :=
        ⟨‖u.deriv t₀ - v.deriv t₀‖, ⟨t₀, ⟨le_rfl, ht₀_le_τ⟩, rfl⟩⟩
      have hbdd_d : BddAbove ((fun t ↦ ‖u.deriv t - v.deriv t‖) '' Set.Icc t₀ τ) :=
        isCompact_Icc.bddAbove_image
          ((u.continuous_deriv.sub v.continuous_deriv).norm.mono
            (Set.Icc_subset_Icc ht₀_ge0 hτ_le_T))
      let M_d := sSup ((fun t ↦ ‖u.deriv t - v.deriv t‖) '' Set.Icc t₀ τ)
      have hMd_nn : 0 ≤ M_d :=
        le_trans (norm_nonneg _) (le_csSup hbdd_d ⟨t₀, ⟨le_rfl, ht₀_le_τ⟩, rfl⟩)
      let F'u : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
        powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (u.deriv s)
      let F'v : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
        powerNonlinearityDeriv h hn hp1 hp_top (v.val s) (v.deriv s)
      have hF'u_cont : ContinuousOn F'u (Set.Icc 0 T) :=
        continuousOn_powerNonlinearityDeriv h hn hp1 hp_top u
      have hF'v_cont : ContinuousOn F'v (Set.Icc 0 T) :=
        continuousOn_powerNonlinearityDeriv h hn hp1 hp_top v
      have hMd_le : M_d ≤ (1 / 2 : ℝ) * M_d := by
        refine csSup_le hne_d ?_
        rintro _ ⟨t, ht_seg, rfl⟩
        dsimp only
        have ht_T : t ∈ Set.Icc 0 T := ⟨ht₀_ge0.trans ht_seg.1, ht_seg.2.trans hτ_le_T⟩
        have h_eq_Nd : ‖u.deriv t - v.deriv t‖ =
            ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT.le ε u₀ u₁ u).deriv t -
              (duhamelNonlinearOp hbi h hn hp1 hp_top hT.le ε u₀ u₁ v).deriv t‖ := by
          rw [hu, hv]
        rw [h_eq_Nd]
        rw [duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT.le ε u₀ u₁ u ht_T,
          duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT.le ε u₀ u₁ v ht_T,
          h_val_tau 0 ⟨le_rfl, ht₀_ge0.trans ht₀_le_τ⟩,
          add_sub_add_left_eq_sub,
          duhamelIntegral_sub_of_continuousOn hbi h hF'u_cont hF'v_cont ht_T]
        have h1 := norm_duhamelIntegral_le hbi h (hF'u_cont.sub hF'v_cont) ht_T
        have hint_cont := ((u.continuous_deriv.sub v.continuous_deriv).norm.mono
          (Set.Icc_subset_Icc_right ht_T.2)).intervalIntegrable_of_Icc (μ := volume) ht_T.1
        have h_uicc1 : Set.uIcc 0 t₀ ⊆ Set.uIcc 0 t := by
          rw [Set.uIcc_of_le ht₀_ge0, Set.uIcc_of_le ht_T.1]
          exact Set.Icc_subset_Icc_right ht_seg.1
        have h_uicc2 : Set.uIcc t₀ t ⊆ Set.uIcc 0 t := by
          rw [Set.uIcc_of_le ht_seg.1, Set.uIcc_of_le ht_T.1]
          exact Set.Icc_subset_Icc_left ht₀_ge0
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.mono_set h_uicc1) (hint_cont.mono_set h_uicc2)
        dsimp only [Pi.sub_apply] at hadj
        have h_int_zero : ∫ s in (0 : ℝ)..t₀, ‖u.deriv s - v.deriv s‖ = 0 := by
          have : ∀ s ∈ Set.uIcc 0 t₀, ‖u.deriv s - v.deriv s‖ = 0 := by
            intro s hs
            rw [Set.uIcc_of_le ht₀_ge0] at hs
            rw [(ih s hs).2, sub_self, norm_zero]
          rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
        have h_int_seg : ∫ s in t₀..t, ‖u.deriv s - v.deriv s‖ ≤ M_d * |t - t₀| :=
          (Real.le_norm_self _).trans
            (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              rw [Set.uIoc_of_le ht_seg.1] at hs
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact le_csSup hbdd_d ⟨s, ⟨hs.1.le, hs.2.trans ht_seg.2⟩, rfl⟩)
        have h_int_tot : ∫ s in (0 : ℝ)..t, ‖u.deriv s - v.deriv s‖ ≤ δ * M_d := by
          rw [← hadj, h_int_zero, zero_add]
          rw [abs_of_nonneg (sub_nonneg.mpr ht_seg.1)] at h_int_seg
          have : t - t₀ ≤ δ := by linarith [ht_seg.2]
          calc ∫ s in t₀..t, ‖u.deriv s - v.deriv s‖ ≤ M_d * (t - t₀) := h_int_seg
            _ ≤ M_d * δ := mul_le_mul_of_nonneg_left this hMd_nn
            _ = δ * M_d := by ring
        have h_int_F' : ∫ s in (0 : ℝ)..t, ‖F'u s - F'v s‖ ≤
            (CDF * R_st ^ (p - 1)) * ∫ s in (0 : ℝ)..t, ‖u.deriv s - v.deriv s‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on ht_T.1
            ((hF'u_cont.sub hF'v_cont).norm.mono (Set.Icc_subset_Icc_right ht_T.2)
              |>.intervalIntegrable_of_Icc ht_T.1)
            (hint_cont.const_mul _) fun s hs ↦ ?_
          have hs_tau : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht_seg.2⟩
          have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht_T.2⟩
          have hu_s : ‖u.val s‖ ≤ R_st :=
            (EvolutionC1Space.norm_val_le_normOfSkeleton h u hs_T).trans hu_Rst
          dsimp only [F'u, F'v]
          rw [h_val_tau s hs_tau, powerNonlinearityDeriv_sub_right h hn hp1 hp_top]
          calc ‖powerNonlinearityDeriv h hn hp1 hp_top (v.val s) (u.deriv s - v.deriv s)‖
              ≤ CDF * ‖v.val s‖ ^ (p - 1) * ‖u.deriv s - v.deriv s‖ :=
                hDF_le (v.val s) (u.deriv s - v.deriv s)
            _ = CDF * ‖u.val s‖ ^ (p - 1) * ‖u.deriv s - v.deriv s‖ := by
                rw [h_val_tau s hs_tau]
            _ ≤ CDF * R_st ^ (p - 1) * ‖u.deriv s - v.deriv s‖ := by gcongr
        calc ‖duhamelIntegral hbi h (fun s ↦ F'u s - F'v s) t‖
            ≤ CE * ∫ s in (0 : ℝ)..t, ‖F'u s - F'v s‖ := h1
          _ ≤ CE * ((CDF * R_st ^ (p - 1)) * ∫ s in (0 : ℝ)..t, ‖u.deriv s - v.deriv s‖) :=
              mul_le_mul_of_nonneg_left h_int_F' hCE_pos.le
          _ ≤ L_d * (δ * M_d) := by
              have : CE * (CDF * R_st ^ (p - 1)) ≤ L_d := by dsimp only [L_d]; linarith
              calc CE * ((CDF * R_st ^ (p - 1)) * ∫ s in (0 : ℝ)..t, ‖u.deriv s - v.deriv s‖)
                  = (CE * (CDF * R_st ^ (p - 1))) * ∫ s in (0 : ℝ)..t, ‖u.deriv s - v.deriv s‖ :=
                    by ring
                _ ≤ L_d * (δ * M_d) := mul_le_mul this h_int_tot
                    (intervalIntegral.integral_nonneg ht_T.1 fun _ _ ↦ norm_nonneg _) hLd_pos.le
          _ ≤ (1 / 2 : ℝ) * M_d := by
              have hLδ : L_d * δ ≤ 1 / 2 := by
                dsimp only [δ]
                rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
                linarith
              calc L_d * (δ * M_d) = (L_d * δ) * M_d := by ring
                _ ≤ (1 / 2 : ℝ) * M_d := mul_le_mul_of_nonneg_right hLδ hMd_nn
      intro t ht
      refine ⟨h_val_tau t ht, ?_⟩
      rcases le_total t t₀ with hle | hge
      · exact (ih t ⟨ht.1, hle⟩).2
      · have hle_Md : ‖u.deriv t - v.deriv t‖ ≤ M_d :=
          le_csSup hbdd_d ⟨t, ⟨hge, ht.2⟩, rfl⟩
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_ge (T / δ)
  have hTm : T ≤ (m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hm
  refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · by_cases ht : t ∈ Set.Icc 0 T
    · exact (h_step m t ⟨ht.1, ht.2.trans (le_min le_rfl hTm)⟩).1
    · rw [u.val_eq_zero_of_notMem t ht, v.val_eq_zero_of_notMem t ht]
  · by_cases ht : t ∈ Set.Icc 0 T
    · exact (h_step m t ⟨ht.1, ht.2.trans (le_min le_rfl hTm)⟩).2
    · rw [u.deriv_eq_zero_of_notMem t ht, v.deriv_eq_zero_of_notMem t ht]

private lemma inv_ball_and_init_curve (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    let D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose
    let D₁ := max D 1
    let R := 2 * D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) + 2 * D₁ * (|ε| * ‖u₀‖) ^ p + 1
    0 < R ∧
    (∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 → D * T * R ^ p ≤ 1 / 2 →
      ∀ u : EvolutionC1Space hbi models T,
        let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
        ‖u‖ ≤ R → u.val 0 = ε • u₀ →
        ‖duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u‖ ≤ R ∧
          (duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u).val 0 = ε • u₀) ∧
    (∀ {T : ℝ} (hT : 0 ≤ T),
      ∃ u_init : EvolutionC1Space hbi models T,
        let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
        ‖u_init‖ ≤ R ∧ u_init.val 0 = ε • u₀) := by
  let D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose
  have hD_pos : 0 < D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose_spec.1
  have hN_le : ∀ {T : ℝ} (hT : 0 ≤ T) (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1)
      (u : EvolutionC1Space hbi models T),
      let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
      ‖duhamelNonlinearOp hbi h hn hp1 hp_top hT ε u₀ u₁ u‖ ≤
        D * (1 + T) * |ε| * (‖u₀‖ + ‖u₁‖) + D * T * ‖u‖ ^ p + D * ‖u.val 0‖ ^ p :=
    (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose_spec.2
  let D₁ := max D 1
  have hD_le_D₁ : D ≤ D₁ := le_max_left D 1
  have h1_le_D₁ : 1 ≤ D₁ := le_max_right D 1
  let R : ℝ := 2 * D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) + 2 * D₁ * (|ε| * ‖u₀‖) ^ p + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨hR_pos, ?_, ?_⟩
  · intro T hT hT1 hDTR u _ hu_le hu0
    refine ⟨?_, duhamelNonlinearOp_val_zero hbi h hn hp1 hp_top hT ε u₀ u₁ u⟩
    have h1 := hN_le hT ε u₀ u₁ u
    have hu0_norm : ‖u.val 0‖ = |ε| * ‖u₀‖ := by
      rw [hu0, norm_smul, Real.norm_eq_abs]
    have h_lin_term : D * (1 + T) * |ε| * (‖u₀‖ + ‖u₁‖) ≤
        D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) := by
      have : 1 + T ≤ 2 := by linarith
      gcongr
    have h_pow_term : D * T * ‖u‖ ^ p ≤ D * T * R ^ p := by gcongr
    have h_init_term : D * (|ε| * ‖u₀‖) ^ p ≤ D₁ * (|ε| * ‖u₀‖) ^ p := by gcongr
    rw [hu0_norm] at h1
    linarith [show 0 ≤ D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) by positivity,
      show 0 ≤ D₁ * (|ε| * ‖u₀‖) ^ p by positivity]
  · intro T hT
    let u_init := EvolutionC1Space.mkOfContinuous hT (ε • u₀) 0 continuousOn_const
    let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT
    refine ⟨u_init, ?_, ?_⟩
    · rw [EvolutionC1Space.norm_def_of_normedAddCommGroup]
      refine EvolutionC1Space.normOfSkeleton_le_of_forall h hT fun t ht ↦ ?_
      rw [EvolutionC1Space.mkOfContinuous_val_of_mem hT (ε • u₀) 0 continuousOn_const ht,
        EvolutionC1Space.mkOfContinuous_deriv_of_mem hT (ε • u₀) 0 continuousOn_const ht]
      simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero, norm_zero,
        norm_smul, Real.norm_eq_abs]
      rcases le_total (|ε| * ‖u₀‖) 1 with hle1 | hge1
      · linarith [show 0 ≤ 2 * D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) by positivity,
          show 0 ≤ 2 * D₁ * (|ε| * ‖u₀‖) ^ p by positivity]
      · have hp_ge : |ε| * ‖u₀‖ ≤ (|ε| * ‖u₀‖) ^ p := by
          conv_lhs => rw [← Real.rpow_one (|ε| * ‖u₀‖)]
          exact Real.rpow_le_rpow_of_exponent_le hge1 hp1.le
        have hD₁_ge1 : (1 : ℝ) ≤ 2 * D₁ := by linarith
        calc |ε| * ‖u₀‖ ≤ 1 * (|ε| * ‖u₀‖) ^ p := by linarith
          _ ≤ (2 * D₁) * (|ε| * ‖u₀‖) ^ p :=
              mul_le_mul_of_nonneg_right hD₁_ge1 (Real.rpow_nonneg (by positivity) _)
          _ ≤ R := by
              dsimp only [R]
              linarith [show 0 ≤ 2 * D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) by positivity]
    · rw [EvolutionC1Space.mkOfContinuous_val_of_mem hT (ε • u₀) 0 continuousOn_const
        ⟨le_rfl, hT⟩]
      simp

private theorem exists_mildSolution_superquad (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p) (hp2 : 2 ≤ p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    ∃ (T : ℝ) (hT : 0 < T), ∃ u : EvolutionC1Space hbi models T,
      IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ u := by
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  let CLip := (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose
  let CDF := (exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top).choose
  obtain ⟨hCE_pos, hCLip_pos, hCDF_pos, _, hDF_le⟩ :=
    wave_nonlinearity_constants hbi h hn hp1 hp_top
  let D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose
  have hD_pos : 0 < D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose_spec.1
  obtain ⟨hR_pos, h_inv_ball, h_init_curve⟩ :=
    inv_ball_and_init_curve hbi h hn hp1 hp_top ε u₀ u₁
  let D₁ := max D 1
  let R : ℝ := 2 * D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) + 2 * D₁ * (|ε| * ‖u₀‖) ^ p + 1
  obtain ⟨CD2, hCD2_pos, hDF_lip2⟩ :=
    exists_norm_powerNonlinearityDeriv_sub_left_superquad hbi h hn hp2 hp_top
  let M_den := 4 * (D * R ^ p + CE * CLip * (2 * R ^ (p - 1)) +
    CE * CDF * R ^ (p - 1) + CE * CD2 * (2 * R ^ (p - 2)) * R + 1)
  have hM_pos : 0 < M_den := by positivity
  let T := min 1 (1 / M_den)
  have hT_pos : 0 < T := lt_min zero_lt_one (by positivity)
  have hT1 : T ≤ 1 := min_le_left _ _
  have hT_inv : T ≤ 1 / M_den := min_le_right _ _
  have hDTR : D * T * R ^ p ≤ 1 / 2 := by
    have h1 : D * R ^ p ≤ M_den / 4 := by
      dsimp only [M_den]
      linarith [show 0 ≤ CE * CLip * (2 * R ^ (p - 1)) by positivity,
        show 0 ≤ CE * CDF * R ^ (p - 1) by positivity,
        show 0 ≤ CE * CD2 * (2 * R ^ (p - 2)) * R by positivity]
    calc D * T * R ^ p = (D * R ^ p) * T := by ring
      _ ≤ (M_den / 4) * (1 / M_den) := mul_le_mul h1 hT_inv hT_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hL_val : CE * T * (CLip * (2 * R ^ (p - 1))) ≤ 1 / 4 := by
    have h1 : CE * CLip * (2 * R ^ (p - 1)) ≤ M_den / 4 := by
      dsimp only [M_den]
      linarith [show 0 ≤ D * R ^ p by positivity,
        show 0 ≤ CE * CDF * R ^ (p - 1) by positivity,
        show 0 ≤ CE * CD2 * (2 * R ^ (p - 2)) * R by positivity]
    calc CE * T * (CLip * (2 * R ^ (p - 1)))
        = (CE * CLip * (2 * R ^ (p - 1))) * T := by ring
      _ ≤ (M_den / 4) * (1 / M_den) := mul_le_mul h1 hT_inv hT_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  have hL_der : CE * T * (CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R) ≤ 1 / 4 := by
    have h1 : CE * CDF * R ^ (p - 1) + CE * CD2 * (2 * R ^ (p - 2)) * R ≤ M_den / 4 := by
      dsimp only [M_den]
      linarith [show 0 ≤ D * R ^ p by positivity,
        show 0 ≤ CE * CLip * (2 * R ^ (p - 1)) by positivity]
    calc CE * T * (CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R)
        = (CE * CDF * R ^ (p - 1) + CE * CD2 * (2 * R ^ (p - 2)) * R) * T := by ring
      _ ≤ (M_den / 4) * (1 / M_den) := mul_le_mul h1 hT_inv hT_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT_pos.le
  let _ := EvolutionC1Space.normedSpace (hbi := hbi) h hT_pos.le
  have _ := EvolutionC1Space.completeSpace (hbi := hbi) h hT_pos.le
  let K_set : Set (EvolutionC1Space hbi models T) := {u | ‖u‖ ≤ R ∧ u.val 0 = ε • u₀}
  have hK_closed : IsClosed K_set := by
    have hev0 : Continuous fun u : EvolutionC1Space hbi models T ↦ u.val 0 := by
      rw [continuous_iff_seqContinuous]
      intro u_n u_lim hu_lim
      rw [tendsto_iff_norm_sub_tendsto_zero] at hu_lim ⊢
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hu_lim
      exact EvolutionC1Space.norm_val_le_normOfSkeleton h (u_n k - u_lim) ⟨le_rfl, hT_pos.le⟩
    exact IsClosed.inter (isClosed_le continuous_norm continuous_const)
      (isClosed_singleton.preimage hev0)
  have _ : CompleteSpace K_set := hK_closed.completeSpace_coe
  obtain ⟨u_init, hu_init_norm, hu_init_zero⟩ := h_init_curve hT_pos.le
  have _ : Nonempty K_set := ⟨⟨u_init, hu_init_norm, hu_init_zero⟩⟩
  let Φ : K_set → K_set := fun u ↦
    ⟨duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u.1,
      h_inv_ball hT_pos.le hT1 hDTR u.1 u.2.1 u.2.2⟩
  have hΦ_contr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u.1 -
      duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ v.1‖ ≤
      (1 / 2 : ℝ) * ‖u.1 - v.1‖
    rw [EvolutionC1Space.norm_def_of_normedAddCommGroup]
    refine EvolutionC1Space.normOfSkeleton_le_of_forall h hT_pos.le fun t ht ↦ ?_
    have h_v_est : ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u.1).val t -
        (duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ v.1).val t‖ ≤
        (1 / 4 : ℝ) * ‖u.1 - v.1‖ := by
      have h1 := duhamelNonlinearOp_val_sub_le hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁
        hR_pos.le u.1 v.1 u.2.1 v.2.1 ht
      have h_int : ∫ s in (0 : ℝ)..t, ‖u.1.val s - v.1.val s‖ ≤ T * ‖u.1 - v.1‖ := by
        calc ∫ s in (0 : ℝ)..t, ‖u.1.val s - v.1.val s‖
            ≤ ‖u.1 - v.1‖ * |t - 0| :=
              (Real.le_norm_self _).trans
                (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                  rw [Set.uIoc_of_le ht.1] at hs
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  exact EvolutionC1Space.norm_val_le_normOfSkeleton h (u.1 - v.1)
                    ⟨hs.1.le, hs.2.trans ht.2⟩)
          _ ≤ ‖u.1 - v.1‖ * T := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
          _ = T * ‖u.1 - v.1‖ := by ring
      calc ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u.1).val t -
            (duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ v.1).val t‖
          ≤ CE * CLip * (2 * R ^ (p - 1)) * (T * ‖u.1 - v.1‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h_int (by positivity))
        _ = (CE * T * (CLip * (2 * R ^ (p - 1)))) * ‖u.1 - v.1‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖u.1 - v.1‖ := mul_le_mul_of_nonneg_right hL_val (norm_nonneg _)
    let F'u : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
      powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s) (u.1.deriv s)
    let F'v : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
      powerNonlinearityDeriv h hn hp1 hp_top (v.1.val s) (v.1.deriv s)
    have hF'u_cont : ContinuousOn F'u (Set.Icc 0 T) :=
      continuousOn_powerNonlinearityDeriv h hn hp1 hp_top u.1
    have hF'v_cont : ContinuousOn F'v (Set.Icc 0 T) :=
      continuousOn_powerNonlinearityDeriv h hn hp1 hp_top v.1
    have h_d_est : ‖(duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u.1).deriv t -
        (duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ v.1).deriv t‖ ≤
        (1 / 4 : ℝ) * ‖u.1 - v.1‖ := by
      rw [duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u.1 ht,
        duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ v.1 ht,
        u.2.2, v.2.2, add_sub_add_left_eq_sub,
        duhamelIntegral_sub_of_continuousOn hbi h hF'u_cont hF'v_cont ht]
      have h1 := norm_duhamelIntegral_le hbi h (hF'u_cont.sub hF'v_cont) ht
      have h_int_F' : ∫ s in (0 : ℝ)..t, ‖F'u s - F'v s‖ ≤
          T * ((CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R) * ‖u.1 - v.1‖) := by
        calc ∫ s in (0 : ℝ)..t, ‖F'u s - F'v s‖
            ≤ ((CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R) * ‖u.1 - v.1‖) * |t - 0| :=
              (Real.le_norm_self _).trans
                (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                  rw [Set.uIoc_of_le ht.1] at hs
                  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  have hsplit : F'u s - F'v s =
                      powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s)
                        (u.1.deriv s - v.1.deriv s) +
                      (powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s) (v.1.deriv s) -
                        powerNonlinearityDeriv h hn hp1 hp_top (v.1.val s) (v.1.deriv s)) := by
                    dsimp only [F'u, F'v]
                    rw [← powerNonlinearityDeriv_sub_right h hn hp1 hp_top]
                    abel
                  rw [hsplit]
                  have hu_vs :=
                    (EvolutionC1Space.norm_val_le_normOfSkeleton h u.1 hs_mem).trans u.2.1
                  have hv_vs :=
                    (EvolutionC1Space.norm_val_le_normOfSkeleton h v.1 hs_mem).trans v.2.1
                  have hv_ds :=
                    (EvolutionC1Space.norm_deriv_le_normOfSkeleton h v.1 hs_mem).trans v.2.1
                  have hdiff_vs := EvolutionC1Space.norm_val_le_normOfSkeleton h (u.1 - v.1) hs_mem
                  have hdiff_ds :=
                    EvolutionC1Space.norm_deriv_le_normOfSkeleton h (u.1 - v.1) hs_mem
                  have ht1 : ‖powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s)
                      (u.1.deriv s - v.1.deriv s)‖ ≤
                      CDF * R ^ (p - 1) * ‖u.1 - v.1‖ := by
                    calc ‖powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s)
                          (u.1.deriv s - v.1.deriv s)‖
                        ≤ CDF * ‖u.1.val s‖ ^ (p - 1) * ‖u.1.deriv s - v.1.deriv s‖ :=
                          hDF_le (u.1.val s) (u.1.deriv s - v.1.deriv s)
                      _ ≤ CDF * R ^ (p - 1) * ‖u.1 - v.1‖ := by
                          gcongr
                          simpa [EvolutionC1Space.norm_def_of_normedAddCommGroup] using hdiff_ds
                  have ht2 : ‖powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s) (v.1.deriv s) -
                      powerNonlinearityDeriv h hn hp1 hp_top (v.1.val s) (v.1.deriv s)‖ ≤
                      CD2 * (2 * R ^ (p - 2)) * R * ‖u.1 - v.1‖ := by
                    calc ‖powerNonlinearityDeriv h hn hp1 hp_top (u.1.val s) (v.1.deriv s) -
                          powerNonlinearityDeriv h hn hp1 hp_top (v.1.val s) (v.1.deriv s)‖
                        ≤ CD2 * ‖u.1.val s - v.1.val s‖ *
                            (‖u.1.val s‖ ^ (p - 2) + ‖v.1.val s‖ ^ (p - 2)) * ‖v.1.deriv s‖ :=
                          hDF_lip2 (u.1.val s) (v.1.val s) (v.1.deriv s)
                      _ ≤ CD2 * ‖u.1 - v.1‖ * (R ^ (p - 2) + R ^ (p - 2)) * R := by
                          gcongr
                          simpa [EvolutionC1Space.norm_def_of_normedAddCommGroup] using hdiff_vs
                      _ = CD2 * (2 * R ^ (p - 2)) * R * ‖u.1 - v.1‖ := by ring
                  exact (norm_add_le _ _).trans (by linarith))
          _ ≤ ((CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R) * ‖u.1 - v.1‖) * T := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = T * ((CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R) * ‖u.1 - v.1‖) := by ring
      calc ‖duhamelIntegral hbi h (fun s ↦ F'u s - F'v s) t‖
          ≤ CE * (T * ((CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R) * ‖u.1 - v.1‖)) :=
            h1.trans (mul_le_mul_of_nonneg_left h_int_F' hCE_pos.le)
        _ = (CE * T * (CDF * R ^ (p - 1) + CD2 * (2 * R ^ (p - 2)) * R)) * ‖u.1 - v.1‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖u.1 - v.1‖ := mul_le_mul_of_nonneg_right hL_der (norm_nonneg _)
    rw [EvolutionC1Space.sub_val, EvolutionC1Space.sub_deriv]
    linarith
  obtain ⟨u_fix, hu_fix, _⟩ :=
    hΦ_contr.exists_fixedPoint ⟨u_init, hu_init_norm, hu_init_zero⟩ (edist_ne_top _ _)
  exact ⟨T, hT_pos, u_fix.1, congrArg Subtype.val hu_fix⟩

private theorem exists_mildSolution_subquad (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    ∃ (T : ℝ) (hT : 0 < T), ∃ u : EvolutionC1Space hbi models T,
      IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ u := by
  obtain ⟨CD1, hCD1_pos, hDF_lip1⟩ :=
    exists_norm_powerNonlinearityDeriv_sub_left_subquad hbi h hn hp1 hp2 hp_top
  let D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose
  have hD_pos : 0 < D := (exists_norm_duhamelNonlinearOp_le hbi h hn hp1 hp_top).choose_spec.1
  obtain ⟨hR_pos, h_inv_ball, h_init_curve⟩ :=
    inv_ball_and_init_curve hbi h hn hp1 hp_top ε u₀ u₁
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  let CLip := (exists_norm_powerNonlinearity_sub_le hbi h hn hp1 hp_top).choose
  let CDF := (exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top).choose
  obtain ⟨hCE_pos, hCLip_pos, hCDF_pos, _, hDF_le⟩ :=
    wave_nonlinearity_constants hbi h hn hp1 hp_top
  let D₁ := max D 1
  let R : ℝ := 2 * D₁ * 2 * |ε| * (‖u₀‖ + ‖u₁‖) + 2 * D₁ * (|ε| * ‖u₀‖) ^ p + 1
  let M_den := 4 * (D * R ^ p + CE * CLip * (2 * R ^ (p - 1)) + CE * CDF * R ^ (p - 1) + 1)
  have hM_pos : 0 < M_den := by positivity
  let T := min 1 (1 / M_den)
  have hT_pos : 0 < T := lt_min zero_lt_one (by positivity)
  have hT1 : T ≤ 1 := min_le_left _ _
  have hT_inv : T ≤ 1 / M_den := min_le_right _ _
  have hDTR : D * T * R ^ p ≤ 1 / 2 := by
    have h1 : D * R ^ p ≤ M_den / 4 := by
      dsimp only [M_den]
      linarith [show 0 ≤ CE * CLip * (2 * R ^ (p - 1)) by positivity,
        show 0 ≤ CE * CDF * R ^ (p - 1) by positivity]
    calc D * T * R ^ p = (D * R ^ p) * T := by ring
      _ ≤ (M_den / 4) * (1 / M_den) := mul_le_mul h1 hT_inv hT_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hL_val : CE * T * (CLip * (2 * R ^ (p - 1))) ≤ 1 / 4 := by
    have h1 : CE * CLip * (2 * R ^ (p - 1)) ≤ M_den / 4 := by
      dsimp only [M_den]
      linarith [show 0 ≤ D * R ^ p by positivity,
        show 0 ≤ CE * CDF * R ^ (p - 1) by positivity]
    calc CE * T * (CLip * (2 * R ^ (p - 1)))
        = (CE * CLip * (2 * R ^ (p - 1))) * T := by ring
      _ ≤ (M_den / 4) * (1 / M_den) := mul_le_mul h1 hT_inv hT_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  have hL_der : CE * T * (CDF * R ^ (p - 1)) ≤ 1 / 4 := by
    have h1 : CE * CDF * R ^ (p - 1) ≤ M_den / 4 := by
      dsimp only [M_den]
      linarith [show 0 ≤ D * R ^ p by positivity,
        show 0 ≤ CE * CLip * (2 * R ^ (p - 1)) by positivity]
    calc CE * T * (CDF * R ^ (p - 1)) = (CE * CDF * R ^ (p - 1)) * T := by ring
      _ ≤ (M_den / 4) * (1 / M_den) := mul_le_mul h1 hT_inv hT_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  let _ := EvolutionC1Space.normedAddCommGroup (hbi := hbi) h hT_pos.le
  let _ := EvolutionC1Space.normedSpace (hbi := hbi) h hT_pos.le
  have _ := EvolutionC1Space.completeSpace (hbi := hbi) h hT_pos.le
  obtain ⟨u_init, hu_init_norm, hu_init_zero⟩ := h_init_curve hT_pos.le
  let N_op := duhamelNonlinearOp hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁
  let A_holder := CE * T * CD1 * R
  have hA_pos : 0 < A_holder := by positivity
  have hN_holder : ∀ u v : EvolutionC1Space hbi models T,
      ‖u‖ ≤ R → u.val 0 = ε • u₀ → ‖v‖ ≤ R → v.val 0 = ε • u₀ →
      (∀ t ∈ Set.Icc 0 T,
        ‖(N_op u).val t - (N_op v).val t‖ ≤
          (1 / 4 : ℝ) * sSup ((fun s ↦ ‖u.val s - v.val s‖) '' Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T,
        ‖(N_op u).deriv t - (N_op v).deriv t‖ ≤
          (1 / 4 : ℝ) * sSup ((fun s ↦ ‖u.deriv s - v.deriv s‖) '' Set.Icc 0 T) +
            A_holder * (sSup ((fun s ↦ ‖u.val s - v.val s‖) '' Set.Icc 0 T)) ^ (p - 1)) := by
    intro u v hu_le hu0 hv_le hv0
    let Sv := sSup ((fun s ↦ ‖u.val s - v.val s‖) '' Set.Icc 0 T)
    let Sd := sSup ((fun s ↦ ‖u.deriv s - v.deriv s‖) '' Set.Icc 0 T)
    have hbdd_v : BddAbove ((fun s ↦ ‖u.val s - v.val s‖) '' Set.Icc 0 T) :=
      isCompact_Icc.bddAbove_image (u.continuous_val.sub v.continuous_val).norm
    have hbdd_d : BddAbove ((fun s ↦ ‖u.deriv s - v.deriv s‖) '' Set.Icc 0 T) :=
      isCompact_Icc.bddAbove_image (u.continuous_deriv.sub v.continuous_deriv).norm
    have hSv_nn : 0 ≤ Sv :=
      le_trans (norm_nonneg _) (le_csSup hbdd_v ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩)
    have hSd_nn : 0 ≤ Sd :=
      le_trans (norm_nonneg _) (le_csSup hbdd_d ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩)
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 := duhamelNonlinearOp_val_sub_le hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁
        hR_pos.le u v hu_le hv_le ht
      have h_int : ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖ ≤ T * Sv := by
        calc ∫ s in (0 : ℝ)..t, ‖u.val s - v.val s‖
            ≤ Sv * |t - 0| :=
              (Real.le_norm_self _).trans
                (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                  rw [Set.uIoc_of_le ht.1] at hs
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  exact le_csSup hbdd_v ⟨s, ⟨hs.1.le, hs.2.trans ht.2⟩, rfl⟩)
          _ ≤ Sv * T := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 hSv_nn
          _ = T * Sv := by ring
      calc ‖(N_op u).val t - (N_op v).val t‖
          ≤ CE * CLip * (2 * R ^ (p - 1)) * (T * Sv) :=
            h1.trans (mul_le_mul_of_nonneg_left h_int (by positivity))
        _ = (CE * T * (CLip * (2 * R ^ (p - 1)))) * Sv := by ring
        _ ≤ (1 / 4 : ℝ) * Sv := mul_le_mul_of_nonneg_right hL_val hSv_nn
    · dsimp only [N_op]
      rw [duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ u ht,
        duhamelNonlinearOp_deriv_of_mem hbi h hn hp1 hp_top hT_pos.le ε u₀ u₁ v ht,
        hu0, hv0, add_sub_add_left_eq_sub]
      let F'u : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
        powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (u.deriv s)
      let F'v : ℝ → Lp ℂ 2 (TauCeti.haarProb G) := fun s ↦
        powerNonlinearityDeriv h hn hp1 hp_top (v.val s) (v.deriv s)
      have hF'u_cont : ContinuousOn F'u (Set.Icc 0 T) :=
        continuousOn_powerNonlinearityDeriv h hn hp1 hp_top u
      have hF'v_cont : ContinuousOn F'v (Set.Icc 0 T) :=
        continuousOn_powerNonlinearityDeriv h hn hp1 hp_top v
      rw [duhamelIntegral_sub_of_continuousOn hbi h hF'u_cont hF'v_cont ht]
      have h1 := norm_duhamelIntegral_le hbi h (hF'u_cont.sub hF'v_cont) ht
      have h_int_F' : ∫ s in (0 : ℝ)..t, ‖F'u s - F'v s‖ ≤
          T * (CDF * R ^ (p - 1) * Sd + CD1 * Sv ^ (p - 1) * R) := by
        calc ∫ s in (0 : ℝ)..t, ‖F'u s - F'v s‖
            ≤ (CDF * R ^ (p - 1) * Sd + CD1 * Sv ^ (p - 1) * R) * |t - 0| :=
              (Real.le_norm_self _).trans
                (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
                  rw [Set.uIoc_of_le ht.1] at hs
                  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
                  rw [Real.norm_of_nonneg (norm_nonneg _)]
                  have hsplit : F'u s - F'v s =
                      powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (u.deriv s - v.deriv s) +
                      (powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (v.deriv s) -
                        powerNonlinearityDeriv h hn hp1 hp_top (v.val s) (v.deriv s)) := by
                    dsimp only [F'u, F'v]
                    rw [← powerNonlinearityDeriv_sub_right h hn hp1 hp_top]
                    abel
                  rw [hsplit]
                  have hu_vs := (EvolutionC1Space.norm_val_le_normOfSkeleton h u hs_mem).trans hu_le
                  have hv_ds :=
                    (EvolutionC1Space.norm_deriv_le_normOfSkeleton h v hs_mem).trans hv_le
                  have hdiff_vs : ‖u.val s - v.val s‖ ≤ Sv :=
                    le_csSup hbdd_v ⟨s, hs_mem, rfl⟩
                  have hdiff_ds : ‖u.deriv s - v.deriv s‖ ≤ Sd :=
                    le_csSup hbdd_d ⟨s, hs_mem, rfl⟩
                  have ht1 : ‖powerNonlinearityDeriv h hn hp1 hp_top (u.val s)
                      (u.deriv s - v.deriv s)‖ ≤ CDF * R ^ (p - 1) * Sd := by
                    calc ‖powerNonlinearityDeriv h hn hp1 hp_top (u.val s)
                          (u.deriv s - v.deriv s)‖
                        ≤ CDF * ‖u.val s‖ ^ (p - 1) * ‖u.deriv s - v.deriv s‖ :=
                          hDF_le (u.val s) (u.deriv s - v.deriv s)
                      _ ≤ CDF * R ^ (p - 1) * Sd := by gcongr
                  have ht2 : ‖powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (v.deriv s) -
                      powerNonlinearityDeriv h hn hp1 hp_top (v.val s) (v.deriv s)‖ ≤
                      CD1 * Sv ^ (p - 1) * R := by
                    calc ‖powerNonlinearityDeriv h hn hp1 hp_top (u.val s) (v.deriv s) -
                          powerNonlinearityDeriv h hn hp1 hp_top (v.val s) (v.deriv s)‖
                        ≤ CD1 * ‖u.val s - v.val s‖ ^ (p - 1) * ‖v.deriv s‖ :=
                          hDF_lip1 (u.val s) (v.val s) (v.deriv s)
                      _ ≤ CD1 * Sv ^ (p - 1) * R := by gcongr
                  exact (norm_add_le _ _).trans (add_le_add ht1 ht2))
          _ ≤ (CDF * R ^ (p - 1) * Sd + CD1 * Sv ^ (p - 1) * R) * T := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = T * (CDF * R ^ (p - 1) * Sd + CD1 * Sv ^ (p - 1) * R) := by ring
      calc ‖duhamelIntegral hbi h (fun s ↦ F'u s - F'v s) t‖
          ≤ CE * (T * (CDF * R ^ (p - 1) * Sd + CD1 * Sv ^ (p - 1) * R)) :=
            h1.trans (mul_le_mul_of_nonneg_left h_int_F' hCE_pos.le)
        _ = (CE * T * (CDF * R ^ (p - 1))) * Sd + A_holder * Sv ^ (p - 1) := by
            dsimp only [A_holder]; ring
        _ ≤ (1 / 4 : ℝ) * Sd + A_holder * Sv ^ (p - 1) := by gcongr
  let u_seq : ℕ → EvolutionC1Space hbi models T :=
    Nat.rec u_init fun _ prev ↦ N_op prev
  have hu_seq_ball : ∀ k : ℕ, ‖u_seq k‖ ≤ R ∧ (u_seq k).val 0 = ε • u₀ := by
    intro k
    induction k with
    | zero => exact ⟨hu_init_norm, hu_init_zero⟩
    | succ k ih => exact h_inv_ball hT_pos.le hT1 hDTR (u_seq k) ih.1 ih.2
  let α : ℕ → ℝ := fun k ↦
    sSup ((fun t ↦ ‖(u_seq (k + 1)).val t - (u_seq k).val t‖) '' Set.Icc 0 T)
  let δ_seq : ℕ → ℝ := fun k ↦
    sSup ((fun t ↦ ‖(u_seq (k + 1)).deriv t - (u_seq k).deriv t‖) '' Set.Icc 0 T)
  have hα_nn : ∀ k : ℕ, 0 ≤ α k := fun k ↦ by
    have hbdd : BddAbove ((fun t ↦ ‖(u_seq (k + 1)).val t - (u_seq k).val t‖) '' Set.Icc 0 T) :=
      isCompact_Icc.bddAbove_image
        ((u_seq (k + 1)).continuous_val.sub (u_seq k).continuous_val).norm
    exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩)
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ_seq k := fun k ↦ by
    have hbdd : BddAbove ((fun t ↦ ‖(u_seq (k + 1)).deriv t - (u_seq k).deriv t‖) '' Set.Icc 0 T) :=
      isCompact_Icc.bddAbove_image
        ((u_seq (k + 1)).continuous_deriv.sub (u_seq k).continuous_deriv).norm
    exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩)
  have hα_0 : α 0 ≤ 2 * R := by
    refine csSup_le ⟨‖(u_seq 1).val 0 - (u_seq 0).val 0‖, ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (EvolutionC1Space.norm_val_le_normOfSkeleton h (u_seq 1) ht).trans (hu_seq_ball 1).1
    have h0 := (EvolutionC1Space.norm_val_le_normOfSkeleton h (u_seq 0) ht).trans (hu_seq_ball 0).1
    simpa only [Nat.zero_add] using (norm_sub_le _ _).trans (by linarith)
  have hα_rec : ∀ k : ℕ, α (k + 1) ≤ (1 / 2 : ℝ) * α k := by
    intro k
    refine csSup_le ⟨‖(u_seq (k + 2)).val 0 - (u_seq (k + 1)).val 0‖,
      ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (hN_holder (u_seq (k + 1)) (u_seq k) (hu_seq_ball (k + 1)).1
      (hu_seq_ball (k + 1)).2 (hu_seq_ball k).1 (hu_seq_ball k).2).1 t ht
    change ‖(N_op (u_seq (k + 1))).val t - (N_op (u_seq k)).val t‖ ≤ (1 / 2 : ℝ) * α k
    linarith [hα_nn k]
  have hα_geom : ∀ k : ℕ, α k ≤ (2 * R) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simpa using hα_0
    | succ k ih =>
      calc α (k + 1) ≤ (1 / 2 : ℝ) * α k := hα_rec k
        _ ≤ (1 / 2 : ℝ) * ((2 * R) * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 * R) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hδ_rec : ∀ k : ℕ,
      δ_seq (k + 1) ≤ (1 / 2 : ℝ) * δ_seq k +
        A_holder * (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k := by
    intro k
    refine csSup_le ⟨‖(u_seq (k + 2)).deriv 0 - (u_seq (k + 1)).deriv 0‖,
      ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (hN_holder (u_seq (k + 1)) (u_seq k) (hu_seq_ball (k + 1)).1
      (hu_seq_ball (k + 1)).2 (hu_seq_ball k).1 (hu_seq_ball k).2).2 t ht
    have hα_pow : (α k) ^ (p - 1) ≤ (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k := by
      calc (α k) ^ (p - 1) ≤ ((2 * R) * (1 / 2 : ℝ) ^ k) ^ (p - 1) :=
            Real.rpow_le_rpow (hα_nn k) (hα_geom k) (by linarith)
        _ = (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (k : ℝ)) ^ (p - 1) := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
        _ = (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) (p - 1)]
    change ‖(N_op (u_seq (k + 1))).deriv t - (N_op (u_seq k)).deriv t‖ ≤
      (1 / 2 : ℝ) * δ_seq k + A_holder * (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k
    have h2 : A_holder * (α k) ^ (p - 1) ≤
        A_holder * (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k := by
      calc A_holder * (α k) ^ (p - 1)
          ≤ A_holder * ((2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k) :=
            mul_le_mul_of_nonneg_left hα_pow hA_pos.le
        _ = A_holder * (2 * R) ^ (p - 1) * ((1 / 2 : ℝ) ^ (p - 1)) ^ k := by ring
    linarith [hδ_nn k]
  let q : ℝ := max (3 / 4 : ℝ) ((1 / 2 : ℝ) ^ (p - 1))
  have hq_ge : 3 / 4 ≤ q := le_max_left _ _
  have hq_ge_r : (1 / 2 : ℝ) ^ (p - 1) ≤ q := le_max_right _ _
  have hq_pos : 0 < q := by linarith
  have hq_lt1 : q < 1 := max_lt (by norm_num)
    (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))
  let B_const := A_holder * (2 * R) ^ (p - 1)
  let M_pic := max (δ_seq 0) (4 * B_const)
  have hM_pic_nn : 0 ≤ M_pic := le_trans (hδ_nn 0) (le_max_left _ _)
  have hδ_geom : ∀ k : ℕ, δ_seq k ≤ M_pic * q ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_max_left (δ_seq 0) (4 * B_const)
    | succ k ih =>
      have hr_pow : ((1 / 2 : ℝ) ^ (p - 1)) ^ k ≤ q ^ k :=
        pow_le_pow_left₀ (by positivity) hq_ge_r k
      have hB_le : B_const ≤ (1 / 4 : ℝ) * M_pic := by
        have := le_max_right (δ_seq 0) (4 * B_const)
        dsimp only [M_pic]; linarith
      calc δ_seq (k + 1)
          ≤ (1 / 2 : ℝ) * δ_seq k + B_const * ((1 / 2 : ℝ) ^ (p - 1)) ^ k := hδ_rec k
        _ ≤ (1 / 2 : ℝ) * (M_pic * q ^ k) + ((1 / 4 : ℝ) * M_pic) * q ^ k := by
            gcongr
        _ = (3 / 4 : ℝ) * (M_pic * q ^ k) := by ring
        _ ≤ q * (M_pic * q ^ k) :=
            mul_le_mul_of_nonneg_right hq_ge (mul_nonneg hM_pic_nn (pow_nonneg hq_pos.le k))
        _ = M_pic * q ^ (k + 1) := by rw [pow_succ]; ring
  have h_step_norm : ∀ k : ℕ, ‖u_seq (k + 1) - u_seq k‖ ≤ (2 * R + M_pic) * q ^ k := by
    intro k
    rw [EvolutionC1Space.norm_def_of_normedAddCommGroup]
    refine EvolutionC1Space.normOfSkeleton_le_of_forall h hT_pos.le fun t ht ↦ ?_
    have hbdd_v : BddAbove ((fun s ↦ ‖(u_seq (k + 1)).val s - (u_seq k).val s‖) '' Set.Icc 0 T) :=
      isCompact_Icc.bddAbove_image
        ((u_seq (k + 1)).continuous_val.sub (u_seq k).continuous_val).norm
    have hbdd_d :
        BddAbove ((fun s ↦ ‖(u_seq (k + 1)).deriv s - (u_seq k).deriv s‖) '' Set.Icc 0 T) :=
      isCompact_Icc.bddAbove_image
        ((u_seq (k + 1)).continuous_deriv.sub (u_seq k).continuous_deriv).norm
    have hv_le : ‖(u_seq (k + 1)).val t - (u_seq k).val t‖ ≤ α k :=
      le_csSup hbdd_v ⟨t, ht, rfl⟩
    have hd_le : ‖(u_seq (k + 1)).deriv t - (u_seq k).deriv t‖ ≤ δ_seq k :=
      le_csSup hbdd_d ⟨t, ht, rfl⟩
    have hhalf_pow : (1 / 2 : ℝ) ^ k ≤ q ^ k :=
      pow_le_pow_left₀ (by norm_num) (by linarith) k
    have hα_k : α k ≤ (2 * R) * q ^ k :=
      (hα_geom k).trans (mul_le_mul_of_nonneg_left hhalf_pow (by positivity))
    calc ‖(u_seq (k + 1) - u_seq k).val t‖ + ‖(u_seq (k + 1) - u_seq k).deriv t‖
        ≤ α k + δ_seq k := add_le_add hv_le hd_le
      _ ≤ (2 * R) * q ^ k + M_pic * q ^ k := add_le_add hα_k (hδ_geom k)
      _ = (2 * R + M_pic) * q ^ k := by ring
  have h_cauchy : CauchySeq u_seq :=
    cauchySeq_of_le_geometric q (2 * R + M_pic) hq_lt1 fun k ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact h_step_norm k
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hu_lim_ball : ‖u_lim‖ ≤ R ∧ u_lim.val 0 = ε • u₀ := by
    refine ⟨?_, ?_⟩
    · exact le_of_tendsto' ((continuous_norm.tendsto u_lim).comp hu_lim)
        fun k ↦ (hu_seq_ball k).1
    · have hev0 : Continuous fun u : EvolutionC1Space hbi models T ↦ u.val 0 := by
        rw [continuous_iff_seqContinuous]
        intro w_n w_lim hw_lim
        rw [tendsto_iff_norm_sub_tendsto_zero] at hw_lim ⊢
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hw_lim
        exact EvolutionC1Space.norm_val_le_normOfSkeleton h (w_n k - w_lim) ⟨le_rfl, hT_pos.le⟩
      have h_lim0 : Tendsto (fun k ↦ (u_seq k).val 0) atTop (𝓝 (u_lim.val 0)) :=
        (hev0.tendsto u_lim).comp hu_lim
      have h_const0 : Tendsto (fun k ↦ (u_seq k).val 0) atTop (𝓝 (ε • u₀)) := by
        have h0_seq : (fun k ↦ (u_seq k).val 0) = fun _ ↦ ε • u₀ :=
          funext fun k ↦ (hu_seq_ball k).2
        rw [h0_seq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique h_lim0 h_const0
  have hN_lim : Tendsto (fun k ↦ N_op (u_seq k)) atTop (𝓝 (N_op u_lim)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_norm0 : Tendsto (fun k ↦ ‖u_seq k - u_lim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
    have h_rhs0 : Tendsto (fun k ↦
        (1 / 4 : ℝ) * ‖u_seq k - u_lim‖ +
          ((1 / 4 : ℝ) * ‖u_seq k - u_lim‖ + A_holder * ‖u_seq k - u_lim‖ ^ (p - 1)))
        atTop (𝓝 0) := by
      have h_rpow0 : Tendsto (fun k ↦ ‖u_seq k - u_lim‖ ^ (p - 1)) atTop (𝓝 0) := by
        have hr1 := ((Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).tendsto 0).comp h_norm0
        rwa [Real.zero_rpow (sub_pos.mpr hp1).ne'] at hr1
      have h0_eq : (1 / 4 : ℝ) * 0 + ((1 / 4 : ℝ) * 0 + A_holder * 0) = (0 : ℝ) := by ring
      rw [← h0_eq]
      exact (tendsto_const_nhds.mul h_norm0).add
        ((tendsto_const_nhds.mul h_norm0).add (tendsto_const_nhds.mul h_rpow0))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h_rhs0
    rw [EvolutionC1Space.norm_def_of_normedAddCommGroup]
    refine EvolutionC1Space.normOfSkeleton_le_of_forall h hT_pos.le fun t ht ↦ ?_
    have hholder_k := hN_holder (u_seq k) u_lim (hu_seq_ball k).1 (hu_seq_ball k).2
      hu_lim_ball.1 hu_lim_ball.2
    have hSv_le : sSup ((fun s ↦ ‖(u_seq k).val s - u_lim.val s‖) '' Set.Icc 0 T) ≤
        ‖u_seq k - u_lim‖ := by
      refine csSup_le ⟨‖(u_seq k).val 0 - u_lim.val 0‖, ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact EvolutionC1Space.norm_val_le_normOfSkeleton h (u_seq k - u_lim) hs
    have hSd_le : sSup ((fun s ↦ ‖(u_seq k).deriv s - u_lim.deriv s‖) '' Set.Icc 0 T) ≤
        ‖u_seq k - u_lim‖ := by
      refine csSup_le ⟨‖(u_seq k).deriv 0 - u_lim.deriv 0‖, ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact EvolutionC1Space.norm_deriv_le_normOfSkeleton h (u_seq k - u_lim) hs
    have h_v_k := hholder_k.1 t ht
    have h_d_k := hholder_k.2 t ht
    have h_pow_k : (sSup ((fun s ↦ ‖(u_seq k).val s - u_lim.val s‖) '' Set.Icc 0 T)) ^ (p - 1) ≤
        ‖u_seq k - u_lim‖ ^ (p - 1) := by
      have hbdd_v : BddAbove ((fun s ↦ ‖(u_seq k).val s - u_lim.val s‖) '' Set.Icc 0 T) :=
        isCompact_Icc.bddAbove_image ((u_seq k).continuous_val.sub u_lim.continuous_val).norm
      have hnn : 0 ≤ sSup ((fun s ↦ ‖(u_seq k).val s - u_lim.val s‖) '' Set.Icc 0 T) :=
        le_trans (norm_nonneg _) (le_csSup hbdd_v ⟨0, ⟨le_rfl, hT_pos.le⟩, rfl⟩)
      exact Real.rpow_le_rpow hnn hSv_le (by linarith)
    have hA_pow_k : A_holder *
        (sSup ((fun s ↦ ‖(u_seq k).val s - u_lim.val s‖) '' Set.Icc 0 T)) ^ (p - 1) ≤
        A_holder * ‖u_seq k - u_lim‖ ^ (p - 1) :=
      mul_le_mul_of_nonneg_left h_pow_k hA_pos.le
    rw [EvolutionC1Space.sub_val, EvolutionC1Space.sub_deriv]
    linarith
  have h_shift : Tendsto (fun k ↦ N_op (u_seq k)) atTop (𝓝 u_lim) := by
    have h_eq : (fun k ↦ N_op (u_seq k)) = fun k ↦ u_seq (k + 1) := funext fun _ ↦ rfl
    rw [h_eq]
    exact hu_lim.comp (tendsto_add_atTop_nat 1)
  exact ⟨T, hT_pos, u_lim, tendsto_nhds_unique hN_lim h_shift⟩

/-- Let $G$ be a compact Lie group of dimension $n \ge 3$ equipped with a bi-invariant Riemannian
metric, $u_0, u_1 \in H_{\mathcal{L}}^1(G)$, $1 < p \le \frac{n}{n-2}$, and $\varepsilon \in
\mathbb{R}$. Then there exists $T > 0$ such that the nonlinear viscoelastic damped wave Cauchy
problem admits a uniquely determined mild solution $u \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$.
-/
theorem local_existence_viscoelastic_wave (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (ε : ℝ) (u₀ u₁ : SpectralSobolevH hbi models 1) :
    ∃ (T : ℝ) (hT : 0 < T),
      (∃ u : EvolutionC1Space hbi models T,
        IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ u) ∧
      (∀ u v : EvolutionC1Space hbi models T,
        IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ u →
        IsMildSolution hbi h hn hp1 hp_top hT.le ε u₀ u₁ v → u = v) := by
  by_cases hp2 : 2 ≤ p
  · obtain ⟨T, hT, hex⟩ := exists_mildSolution_superquad hbi h hn hp1 hp2 hp_top ε u₀ u₁
    exact ⟨T, hT, hex, fun u v ↦ mildSolution_unique hbi h hn hp1 hp_top hT ε u₀ u₁ u v⟩
  · push Not at hp2
    obtain ⟨T, hT, hex⟩ := exists_mildSolution_subquad hbi h hn hp1 hp2 hp_top ε u₀ u₁
    exact ⟨T, hT, hex, fun u v ↦ mildSolution_unique hbi h hn hp1 hp_top hT ε u₀ u₁ u v⟩

/-- Non-vacuity witness for the homogeneous decay and local well-posedness results: the compact
connected $3$-dimensional torus
$G = \mathrm{Multiplicative}(\mathrm{UnitAddTorus}(\mathrm{Fin}\ 3))$ equipped with a bi-invariant
Riemannian metric admits a smooth Lie group structure, an irreducible Peter–Weyl skeleton, and
dimension $\dim G = 3 \ge 3$, so all hypotheses are jointly inhabited. -/
theorem exists_compact_connected_lieGroup_dim_ge_three :
    ∃ (G : Type) (_ : TopologicalSpace G)
      (_ : ChartedSpace (ModelPi fun _ : Fin 3 ↦ ℝ) G) (_ : Group G) (_ : IsTopologicalGroup G)
      (_ : LieGroup (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) ∞ G)
      (_ : CompactSpace G) (_ : ConnectedSpace G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (_ : RiemannianBundle (fun x : G ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x))
      (_ : IsContinuousRiemannianBundle (Fin 3 → ℝ) (fun x : G ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x))
      (_ : IsContMDiffRiemannianBundle (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 1
        (Fin 3 → ℝ) (fun x : G ↦
          TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x))
      (_ : IsBiInvariantMetric (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) G)
      (ι : Type) (models : ι → TauCeti.IrrepModel ℂ G),
      TauCeti.IsIrrepSkeleton models ∧ 3 ≤ Module.finrank ℝ (Fin 3 → ℝ) := by
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let A := UnitAddTorus (Fin 3)
  let G := Multiplicative A
  let e : G ≃ₜ A :=
    { toEquiv := Multiplicative.toAdd
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  let _ : ChartedSpace (ModelPi fun _ : Fin 3 ↦ ℝ) G :=
    e.pullbackChartedSpace (H := ModelPi fun _ : Fin 3 ↦ ℝ)
  let _ : IsManifold I3 ∞ G := e.pullback_isManifold I3 ∞
  let φ : G ≃ₘ^∞⟮I3, I3⟯ A := e.pullbackDiffeomorph I3 ∞
  have hlie : LieGroup I3 ∞ G :=
    { contMDiff_mul := by
        have hmul_eq : (fun p : G × G ↦ p.1 * p.2) =
            fun p ↦ φ.symm (φ p.1 + φ p.2) := by
          funext p
          rw [Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.coe_pullbackDiffeomorph]
          rfl
        rw [hmul_eq]
        exact φ.symm.contMDiff.comp (contMDiff_pi_iff.2 fun i ↦
          ((contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓘(ℝ))
            (Mi := fun _ : Fin 3 ↦ AddCircle (1 : ℝ))).comp
            (φ.contMDiff.comp contMDiff_fst)).add
            ((contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓘(ℝ))
              (Mi := fun _ : Fin 3 ↦ AddCircle (1 : ℝ))).comp
              (φ.contMDiff.comp contMDiff_snd)))
      contMDiff_inv := by
        have hinv_eq : (fun x : G ↦ x⁻¹) = fun x ↦ φ.symm (-φ x) := by
          funext x
          rw [Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.coe_pullbackDiffeomorph]
          rfl
        rw [hinv_eq]
        exact φ.symm.contMDiff.comp (contMDiff_pi_iff.2 fun i ↦
          ((contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓘(ℝ))
            (Mi := fun _ : Fin 3 ↦ AddCircle (1 : ℝ))).comp φ.contMDiff).neg) }
  have hconn : ConnectedSpace G := e.connectedSpace_iff.mpr inferInstance
  obtain ⟨g_bi, hg_bi⟩ := exists_biInvariantMetric (I := I3) (G := G)
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I3 x) := ⟨g_bi.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I3 ∞ (Fin 3 → ℝ) (fun x : G ↦ TangentSpace I3 x) :=
    Bundle.instIsContMDiffRiemannianBundle g_bi
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ) (fun x : G ↦ TangentSpace I3 x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I3) (n := ∞)
  have hbi : IsBiInvariantMetric I3 G := hg_bi
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, hlie, inferInstance,
    hconn, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hbi,
    TauCeti.IrrepClass ℂ G, TauCeti.IrrepClass.model,
    TauCeti.isIrrepSkeleton_model ℂ G, by simp⟩

/-- Counterexample demonstrating that the uniform symbol bound
$\lambda |\partial_\tau \mathcal{K}_1(\tau, \lambda^2)| \le C (1 + \tau)^{-3/2}$ fails near
$\tau \to 0^+$ along $\lambda = \tau^{-1/2}$, where $\lambda |\partial_\tau \mathcal{K}_1(\tau,
\lambda^2)| \sim e^{-1} \tau^{-1/2} \to +\infty$. -/
theorem erratum_duhamel_L2_bound_fails_at_one_one :
    ¬ ∃ C > 0, ∀ (τ lam : ℝ), 0 < τ → 0 ≤ lam →
      lam * |derivKernelOne τ (lam ^ 2)| ≤ C * (1 + τ) ^ (-(3 / 2 : ℝ)) := by
  rintro ⟨C, hC_pos, hbound⟩
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  let τ : ℝ := min (1 / 6) (1 / (36 * C ^ 2 * Real.exp 2))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le_sixth : τ ≤ 1 / 6 := min_le_left _ _
  have hτ_le_C : τ ≤ 1 / (36 * C ^ 2 * Real.exp 2) := min_le_right _ _
  let lam : ℝ := 1 / Real.sqrt τ
  have hlam_pos : 0 < lam := by positivity
  have hlam_sq : lam ^ 2 = 1 / τ := by
    dsimp only [lam]
    rw [div_pow, one_pow, Real.sq_sqrt hτ_pos.le]
  have hlam_sq_ne1 : lam ^ 2 ≠ 1 := by
    rw [hlam_sq, ne_eq, div_eq_one_iff_eq hτ_pos.ne']
    linarith
  have hK : derivKernelOne τ (lam ^ 2) = (e1 - τ * Real.exp (-τ)) / (1 - τ) := by
    rw [derivKernelOne_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hlam_sq_ne1), hlam_sq]
    have hmul : (1 / τ) * Real.exp (-(1 / τ) * τ) = (1 / τ) * e1 := by
      congr 2
      field_simp [hτ_pos.ne']
    rw [hmul]
    have h1τ : 1 - 1 / τ ≠ 0 := by
      intro h0
      have : 1 / τ = 1 := by linarith
      rw [div_eq_one_iff_eq hτ_pos.ne'] at this
      linarith
    have hden_pos : 0 < 1 - τ := by linarith
    rw [div_eq_div_iff h1τ hden_pos.ne']
    field_simp [hτ_pos.ne']
    ring
  have hexp_neg_τ_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1_ge_third : (1 / 3 : ℝ) ≤ e1 := by
    have h1 := Real.exp_bound (x := 1) (n := 3) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one, Nat.cast_ofNat, pow_zero, pow_one] at h1
    rw [abs_le] at h1
    have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [h1.2]
    have hmul : Real.exp 1 * e1 = 1 := by dsimp only [e1]; rw [← Real.exp_add]; simp
    nlinarith
  have hnum_ge : (1 / 2 : ℝ) * e1 ≤ e1 - τ * Real.exp (-τ) := by
    have : τ * Real.exp (-τ) ≤ (1 / 6 : ℝ) * 1 :=
      mul_le_mul hτ_le_sixth hexp_neg_τ_le (Real.exp_pos _).le (by norm_num)
    linarith
  have hden_pos : 0 < 1 - τ := by linarith
  have hden_le1 : 1 - τ ≤ 1 := by linarith
  have hK_ge : (1 / 2 : ℝ) * e1 ≤ derivKernelOne τ (lam ^ 2) := by
    rw [hK, le_div_iff₀ hden_pos]
    nlinarith
  have h_lhs_ge : lam * ((1 / 2 : ℝ) * e1) ≤ lam * |derivKernelOne τ (lam ^ 2)| := by
    refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
    exact hK_ge.trans (le_abs_self _)
  have h_rpow_le1 : (1 + τ) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_rhs_le : C * (1 + τ) ^ (-(3 / 2 : ℝ)) ≤ C :=
    (mul_le_mul_of_nonneg_left h_rpow_le1 hC_pos.le).trans_eq (mul_one C)
  have h_sq_ge : (3 * C) ^ 2 ≤ (lam * ((1 / 2 : ℝ) * e1)) ^ 2 := by
    have h_eq : (lam * ((1 / 2 : ℝ) * e1)) ^ 2 = (1 / 4 : ℝ) * (1 / τ) * e1 ^ 2 := by
      dsimp only [lam]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hτ_pos.le]
      ring
    have he1_sq : e1 ^ 2 * Real.exp 2 = 1 := by
      dsimp only [e1]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    have hτ_inv : 36 * C ^ 2 * Real.exp 2 ≤ 1 / τ := by
      rw [le_div_iff₀ hτ_pos]
      have hmul_τ := mul_le_mul_of_nonneg_left hτ_le_C (by positivity : 0 ≤ 36 * C ^ 2 * Real.exp 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul_τ
    rw [h_eq]
    have hmul_e : (36 * C ^ 2 * Real.exp 2) * e1 ^ 2 ≤ (1 / τ) * e1 ^ 2 :=
      mul_le_mul_of_nonneg_right hτ_inv (sq_nonneg e1)
    have hident : (36 * C ^ 2 * Real.exp 2) * e1 ^ 2 =
        36 * C ^ 2 * (e1 ^ 2 * Real.exp 2) := by ring
    rw [hident, he1_sq] at hmul_e
    nlinarith
  have h_lin_ge : 3 * C ≤ lam * ((1 / 2 : ℝ) * e1) := by
    have hprod_pos : 0 < lam * ((1 / 2 : ℝ) * e1) := by positivity
    nlinarith [sq_nonneg (lam * ((1 / 2 : ℝ) * e1) - 3 * C)]
  have h_all := hbound τ lam hτ_pos hlam_pos.le
  linarith

end LocalWellPosedness

end Papers.arxiv_2207_06645
