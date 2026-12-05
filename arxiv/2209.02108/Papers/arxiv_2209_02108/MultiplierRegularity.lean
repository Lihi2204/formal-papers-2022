module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02108.ClassicalRegularity
public import Papers.arxiv_2209_02108.WeakSolutions

/-!
# Hidden Regularity and Boundary-Neighborhood Estimates for Weak Solutions

This module extends the classical hidden-regularity and boundary-layer multiplier estimates from
`ClassicalRegularity.lean` to all weak solutions of the 1D degenerate wave equation
`u_{tt} - (x^\alpha u_x)_x = f` on `(0, T) × (0, 1)` with `α ∈ (0, 2)` by density of
`ClassicalWaveData` (`arXiv:2209.02108`, Section 1 Theorems 2.1 & 2.3, Section 2 Proposition 2.2,
and Section 3, lines 411-426, 549-557, 642-849):

- `weakBoundaryDerivL` and `weakBoundaryDeriv`: the canonical continuous linear trace map
  `(f, u₀, u₁) ↦ u_x(·, 1)` from `L^1(0, T; L^2(0, 1)) × H^1_\alpha × L^2(0, 1)` into
  `L^2(0, T)`, agreeing a.e. with `classicalBoundaryDeriv` on every classical trajectory.
- `prop_trace`: Proposition 2.2 (`\label{prop-trace}`, hidden regularity `u_x(·, 1) ∈ L^2(0, T)`).
- `thm_2_3` and `thm_2_3_deriv_rep`: Theorem 2.3 (`\label{th2.3}`, uniform `(1/ε)` weighted
  gradient estimate on `(0, T) × (1 - ε, 1)`).
- `thm_2_1`: Theorem 2.1 (`\label{th2.1}`, uniform `(1/ε^3)` `L^2` estimate on
  `(0, T) × (1 - ε, 1)`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Private Measure, Energy, and Classical-Solution Helpers -/

private lemma waveEnergy_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) (t : ℝ) :
    waveEnergy u u_t t = (1 / 2 : ℝ) * (‖u_t t‖ ^ 2 + ‖(u t).wDeriv‖ ^ 2) := by
  rw [waveEnergy_eq_half_norm_sq hα0 hα2, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(WithLp.toLp 2 (⟨u t⟩, u_t t) : WaveState α hα0 hα2).fst‖ = ‖(u t).wDeriv‖ := by
    rw [EnergyH1.norm_eq]; rfl
  have h2 : ‖(WithLp.toLp 2 (⟨u t⟩, u_t t) : WaveState α hα0 hα2).snd‖ = ‖u_t t‖ := rfl
  rw [h1, h2]; ring

private lemma l2Time_norm_sq_eq_integral {T : ℝ} (g : L2Time T) :
    ‖g‖ ^ 2 = ∫ t in timeIoo T, (g t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change ⟪g t, g t⟫_ℝ = (g t) ^ 2; rw [RCLike.inner_apply, conj_trivial, sq]

private lemma setIntegral_const_timeIoo' {T : ℝ} (hT : 0 < T) (c : ℝ) :
    ∫ _t in timeIoo T, c = T * c := by
  change ∫ _t in Set.Ioo (0 : ℝ) T, c = T * c
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hT.le]

private lemma continuousOn_toLp_val {α : ℝ} (fw : ℝ → WeightedH1 α) (hfw : Continuous fw) :
    Continuous (fun t => (fw t).val) :=
  (WeightedH1.valL.continuous.comp hfw).congr fun _ => WeightedH1.valL_apply _

private lemma integral_norm_fw_eq_norm {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (d : ClassicalWaveData α hα0 hα2 T) :
    ∫ t in timeIoo T, ‖(d.fw t).val‖ = ‖d.f‖ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [d.hf_ae] with t ht
  rw [ht]

/-- The semigroup Duhamel trajectory of `ClassicalWaveData` viewed as a classical solution with
initial state written explicitly as `U 0`. -/
theorem classicalWaveData_classicalSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (d : ClassicalWaveData α hα0 hα2 T) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution (waveGenerator α hα0 hα2)
      (fun s => WithLp.toLp 2 (0, (d.fw s).val))
      ((waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁)) 0)
      ((waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))) := by
  have h := classicalWaveData_isClassicalSolution hα0 hα2 d
  have h0 := (TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp h).1
  rwa [h0]

private lemma classicalBoundaryDeriv_continuousOn {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    ContinuousOn (classicalBoundaryDeriv hsol) (Set.Icc 0 T) := by
  obtain ⟨_, U', hU'_cont, hU'_spec⟩ :=
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol
  have hU'_T : ContinuousOn U' (Set.Icc 0 T) := hU'_cont.mono fun _ h => h.1
  have heq : Set.EqOn (classicalBoundaryDeriv hsol)
      (fun t => boundaryDerivOfL2 α (f t - WithLp.snd (U' t))) (Set.Icc 0 T) := by
    intro t ht
    obtain ⟨hUt_dom, _, hUt_eq⟩ := hU'_spec t ht.1
    obtain ⟨hu_dom, _, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
    have hop : f t - WithLp.snd (U' t) = opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ := by
      rw [hUt_eq, waveGenerator_apply ⟨U t, hUt_dom⟩ hw_val]; simp
    dsimp only
    rw [classicalBoundaryDeriv_eq_of_mem hsol ht.1 hu_dom, boundaryDeriv_eq_ofL2, hop]
  exact ((boundaryDerivOfL2 α).continuous.comp_continuousOn
    (hf_cont.sub ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU'_T))).congr heq

private lemma classicalBoundaryDeriv_memLp {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    MemLp (classicalBoundaryDeriv hsol) 2 (volume.restrict (timeIoo T)) := by
  have hc := classicalBoundaryDeriv_continuousOn hf_cont hsol
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound
    ((hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Set.Ioo_subset_Icc_self ht)

private def classicalBoundaryDerivL2 {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) : L2Time T :=
  (classicalBoundaryDeriv_memLp hf_cont hsol).toLp (classicalBoundaryDeriv hsol)

private lemma classicalBoundaryDerivL2_ae {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    ∀ᵐ t ∂volume.restrict (timeIoo T),
      classicalBoundaryDerivL2 hf_cont hsol t = classicalBoundaryDeriv hsol t :=
  (classicalBoundaryDeriv_memLp hf_cont hsol).coeFn_toLp

private lemma classicalBoundaryDerivL2_norm_sq {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    ‖classicalBoundaryDerivL2 hf_cont hsol‖ ^ 2 =
      ∫ t in timeIoo T, (classicalBoundaryDeriv hsol t) ^ 2 := by
  rw [l2Time_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [classicalBoundaryDerivL2_ae hf_cont hsol] with t ht
  rw [ht]

private lemma isClassicalSolution_sub {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U₁ U₂ : ℝ → WaveState α hα0 hα2} {f₁ f₂ : ℝ → L2Unit}
    (hsol₁ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₁ t)) (U₁ 0) U₁)
    (hsol₂ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₂ t)) (U₂ 0) U₂) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution (waveGenerator α hα0 hα2)
      (fun t => WithLp.toLp 2 (0, f₁ t - f₂ t)) ((U₁ - U₂) 0) (U₁ - U₂) := by
  have h := hsol₁.sub hsol₂
  have hf : ((fun t => (WithLp.toLp 2 (0, f₁ t) : WaveState α hα0 hα2)) -
      (fun t => (WithLp.toLp 2 (0, f₂ t) : WaveState α hα0 hα2))) =
      fun t => (WithLp.toLp 2 (0, f₁ t - f₂ t) : WaveState α hα0 hα2) := by
    funext t
    exact (WithLp.ofLp_injective 2) (Prod.ext (by simp) rfl)
  rwa [hf] at h

private lemma classicalBoundaryDeriv_sub {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U₁ U₂ : ℝ → WaveState α hα0 hα2} {f₁ f₂ : ℝ → L2Unit}
    (hsol₁ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₁ t)) (U₁ 0) U₁)
    (hsol₂ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₂ t)) (U₂ 0) U₂)
    {t : ℝ} (ht : 0 ≤ t) :
    classicalBoundaryDeriv (isClassicalSolution_sub hsol₁ hsol₂) t =
      classicalBoundaryDeriv hsol₁ t - classicalBoundaryDeriv hsol₂ t := by
  have h1 := (mem_waveGenerator_domain_iff.mp (hsol₁.mem_domain ht)).1
  have h2 := (mem_waveGenerator_domain_iff.mp (hsol₂.mem_domain ht)).1
  have h12 :=
    (mem_waveGenerator_domain_iff.mp ((isClassicalSolution_sub hsol₁ hsol₂).mem_domain ht)).1
  rw [classicalBoundaryDeriv_eq_of_mem (isClassicalSolution_sub hsol₁ hsol₂) ht h12,
    classicalBoundaryDeriv_eq_of_mem hsol₁ ht h1, classicalBoundaryDeriv_eq_of_mem hsol₂ ht h2]
  have hsub : (⟨(WithLp.fst ((U₁ - U₂) t)).toH1, h12⟩ : opDomain α) =
      ⟨(WithLp.fst (U₁ t)).toH1, h1⟩ + (-1 : ℝ) • ⟨(WithLp.fst (U₂ t)).toH1, h2⟩ := by
    apply Subtype.ext
    change (WithLp.fst (U₁ t - U₂ t)).toH1 =
      (WithLp.fst (U₁ t)).toH1 + (-1 : ℝ) • (WithLp.fst (U₂ t)).toH1
    simp only [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [hsub, boundaryDeriv_add, boundaryDeriv_smul]; ring

private lemma classicalBoundaryDerivL2_sub_eq {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {U₁ U₂ : ℝ → WaveState α hα0 hα2} {f₁ f₂ : ℝ → L2Unit}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 T)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 T))
    (hsol₁ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₁ t)) (U₁ 0) U₁)
    (hsol₂ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₂ t)) (U₂ 0) U₂) :
    classicalBoundaryDerivL2 (hf₁.sub hf₂) (isClassicalSolution_sub hsol₁ hsol₂) =
      classicalBoundaryDerivL2 hf₁ hsol₁ - classicalBoundaryDerivL2 hf₂ hsol₂ := by
  apply Lp.ext
  filter_upwards [classicalBoundaryDerivL2_ae (hf₁.sub hf₂) (isClassicalSolution_sub hsol₁ hsol₂),
    Lp.coeFn_sub (classicalBoundaryDerivL2 hf₁ hsol₁) (classicalBoundaryDerivL2 hf₂ hsol₂),
    classicalBoundaryDerivL2_ae hf₁ hsol₁, classicalBoundaryDerivL2_ae hf₂ hsol₂,
    ae_restrict_mem measurableSet_Ioo] with t h12 hsub h1 h2 ht
  rw [h12, hsub, Pi.sub_apply, h1, h2]
  exact classicalBoundaryDeriv_sub hsol₁ hsol₂ ht.1.le

private def classicalWaveData_add {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (d₁ d₂ : ClassicalWaveData α hα0 hα2 T) : ClassicalWaveData α hα0 hα2 T where
  u₀ := d₁.u₀ + d₂.u₀
  u₁ := d₁.u₁ + d₂.u₁
  hinit := by
    have heq : (WithLp.toLp 2 (⟨d₁.u₀ + d₂.u₀⟩, d₁.u₁ + d₂.u₁) : WaveState α hα0 hα2) =
        WithLp.toLp 2 (⟨d₁.u₀⟩, d₁.u₁) + WithLp.toLp 2 (⟨d₂.u₀⟩, d₂.u₁) :=
      (WithLp.ofLp_injective 2) (Prod.ext (EnergyH1.ext rfl) rfl)
    rw [heq]; exact (waveGenerator α hα0 hα2).domain.add_mem d₁.hinit d₂.hinit
  fw := fun t => d₁.fw t + d₂.fw t
  hfw_cont := d₁.hfw_cont.add d₂.hfw_cont
  f := d₁.f + d₂.f
  hf_ae := by
    filter_upwards [Lp.coeFn_add d₁.f d₂.f, d₁.hf_ae, d₂.hf_ae] with t hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, WeightedH1.val_add]

private def classicalWaveData_smul {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (c : ℝ) (d : ClassicalWaveData α hα0 hα2 T) : ClassicalWaveData α hα0 hα2 T where
  u₀ := c • d.u₀
  u₁ := c • d.u₁
  hinit := by
    have heq : (WithLp.toLp 2 (⟨c • d.u₀⟩, c • d.u₁) : WaveState α hα0 hα2) =
        c • WithLp.toLp 2 (⟨d.u₀⟩, d.u₁) :=
      (WithLp.ofLp_injective 2) (Prod.ext (EnergyH1.ext rfl) rfl)
    rw [heq]; exact (waveGenerator α hα0 hα2).domain.smul_mem c d.hinit
  fw := fun t => c • d.fw t
  hfw_cont := (continuous_const (y := c)).smul d.hfw_cont
  f := c • d.f
  hf_ae := by
    filter_upwards [Lp.coeFn_smul c d.f, d.hf_ae] with t hsm h1
    rw [hsm, Pi.smul_apply, h1, WeightedH1.val_smul]

private def dataBoundaryDerivL2 {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (d : ClassicalWaveData α hα0 hα2 T) : L2Time T :=
  classicalBoundaryDerivL2 (continuousOn_toLp_val d.fw d.hfw_cont).continuousOn
    (classicalWaveData_classicalSolution hα0 hα2 d)

private lemma dataBoundaryDerivL2_ae {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (d : ClassicalWaveData α hα0 hα2 T) :
    ∀ᵐ t ∂volume.restrict (timeIoo T),
      dataBoundaryDerivL2 d t =
        classicalBoundaryDeriv (classicalWaveData_classicalSolution hα0 hα2 d) t :=
  classicalBoundaryDerivL2_ae _ _

private lemma dataBoundaryDerivL2_add {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (d₁ d₂ : ClassicalWaveData α hα0 hα2 T) :
    dataBoundaryDerivL2 (classicalWaveData_add d₁ d₂) =
      dataBoundaryDerivL2 d₁ + dataBoundaryDerivL2 d₂ := by
  apply Lp.ext
  filter_upwards [dataBoundaryDerivL2_ae (classicalWaveData_add d₁ d₂),
    Lp.coeFn_add (dataBoundaryDerivL2 d₁) (dataBoundaryDerivL2 d₂),
    dataBoundaryDerivL2_ae d₁, dataBoundaryDerivL2_ae d₂,
    ae_restrict_mem measurableSet_Ioo] with t h12 hadd h1 h2 ht
  rw [h12, hadd, Pi.add_apply, h1, h2]
  have hsol12 := classicalWaveData_classicalSolution hα0 hα2 (classicalWaveData_add d₁ d₂)
  have hsol1 := classicalWaveData_classicalSolution hα0 hα2 d₁
  have hsol2 := classicalWaveData_classicalSolution hα0 hα2 d₂
  have hm12 := (mem_waveGenerator_domain_iff.mp (hsol12.mem_domain ht.1.le)).1
  have hm1 := (mem_waveGenerator_domain_iff.mp (hsol1.mem_domain ht.1.le)).1
  have hm2 := (mem_waveGenerator_domain_iff.mp (hsol2.mem_domain ht.1.le)).1
  rw [classicalBoundaryDeriv_eq_of_mem hsol12 ht.1.le hm12,
    classicalBoundaryDeriv_eq_of_mem hsol1 ht.1.le hm1,
    classicalBoundaryDeriv_eq_of_mem hsol2 ht.1.le hm2]
  have hduhamel : (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
      (fun s => WithLp.toLp 2 (0, ((classicalWaveData_add d₁ d₂).fw s).val))
      (WithLp.toLp 2 (⟨(classicalWaveData_add d₁ d₂).u₀⟩, (classicalWaveData_add d₁ d₂).u₁)) t =
      (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d₁.fw s).val)) (WithLp.toLp 2 (⟨d₁.u₀⟩, d₁.u₁)) t +
      (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d₂.fw s).val)) (WithLp.toLp 2 (⟨d₂.u₀⟩, d₂.u₁)) t := by
    rw [← waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 (classicalWaveData_add d₁ d₂)
        (Set.Ioo_subset_Icc_self ht),
      ← waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d₁ (Set.Ioo_subset_Icc_self ht),
      ← waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d₂ (Set.Ioo_subset_Icc_self ht)]
    exact waveDuhamel_add hα0 hα2 d₁.f d₂.f d₁.u₀ d₂.u₀ d₁.u₁ d₂.u₁ ht.2.le
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  let u12 : opDomain α := ⟨(WithLp.fst (S.duhamel
      (fun s => WithLp.toLp 2 (0, ((classicalWaveData_add d₁ d₂).fw s).val))
      (WithLp.toLp 2 (⟨(classicalWaveData_add d₁ d₂).u₀⟩,
        (classicalWaveData_add d₁ d₂).u₁)) t)).toH1, hm12⟩
  let u1 : opDomain α := ⟨(WithLp.fst (S.duhamel (fun s => WithLp.toLp 2 (0, (d₁.fw s).val))
      (WithLp.toLp 2 (⟨d₁.u₀⟩, d₁.u₁)) t)).toH1, hm1⟩
  let u2 : opDomain α := ⟨(WithLp.fst (S.duhamel (fun s => WithLp.toLp 2 (0, (d₂.fw s).val))
      (WithLp.toLp 2 (⟨d₂.u₀⟩, d₂.u₁)) t)).toH1, hm2⟩
  have hsub : u12 = u1 + u2 := Subtype.ext (by dsimp only [u12, u1, u2, S]; rw [hduhamel]; rfl)
  change boundaryDeriv hα0 u12 = boundaryDeriv hα0 u1 + boundaryDeriv hα0 u2
  rw [hsub, boundaryDeriv_add]

private lemma dataBoundaryDerivL2_smul {α T : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    (c : ℝ) (d : ClassicalWaveData α hα0 hα2 T) :
    dataBoundaryDerivL2 (classicalWaveData_smul c d) = c • dataBoundaryDerivL2 d := by
  apply Lp.ext
  filter_upwards [dataBoundaryDerivL2_ae (classicalWaveData_smul c d),
    Lp.coeFn_smul c (dataBoundaryDerivL2 d), dataBoundaryDerivL2_ae d,
    ae_restrict_mem measurableSet_Ioo] with t hcd hsm hd ht
  rw [hcd, hsm, Pi.smul_apply, smul_eq_mul, hd]
  have hsolc := classicalWaveData_classicalSolution hα0 hα2 (classicalWaveData_smul c d)
  have hsold := classicalWaveData_classicalSolution hα0 hα2 d
  have hmc := (mem_waveGenerator_domain_iff.mp (hsolc.mem_domain ht.1.le)).1
  have hmd := (mem_waveGenerator_domain_iff.mp (hsold.mem_domain ht.1.le)).1
  rw [classicalBoundaryDeriv_eq_of_mem hsolc ht.1.le hmc,
    classicalBoundaryDeriv_eq_of_mem hsold ht.1.le hmd]
  have hduhamel : (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
      (fun s => WithLp.toLp 2 (0, ((classicalWaveData_smul c d).fw s).val))
      (WithLp.toLp 2 (⟨(classicalWaveData_smul c d).u₀⟩, (classicalWaveData_smul c d).u₁)) t =
      c • (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁)) t := by
    rw [← waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 (classicalWaveData_smul c d)
        (Set.Ioo_subset_Icc_self ht),
      ← waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d (Set.Ioo_subset_Icc_self ht)]
    exact waveDuhamel_smul hα0 hα2 c d.f d.u₀ d.u₁ ht.2.le
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  let uc : opDomain α := ⟨(WithLp.fst (S.duhamel
      (fun s => WithLp.toLp 2 (0, ((classicalWaveData_smul c d).fw s).val))
      (WithLp.toLp 2 (⟨(classicalWaveData_smul c d).u₀⟩,
        (classicalWaveData_smul c d).u₁)) t)).toH1, hmc⟩
  let ud : opDomain α := ⟨(WithLp.fst (S.duhamel (fun s => WithLp.toLp 2 (0, (d.fw s).val))
      (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁)) t)).toH1, hmd⟩
  have hsub : uc = c • ud := Subtype.ext (by dsimp only [uc, ud, S]; rw [hduhamel]; rfl)
  change boundaryDeriv hα0 uc = c * boundaryDeriv hα0 ud
  rw [hsub, boundaryDeriv_smul]

private lemma norm_classicalBoundaryDerivL2_sub_sq_le {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ {U₁ U₂ : ℝ → WaveState α hα0 hα2} {f₁ f₂ : ℝ → L2Unit}
      (hf₁ : ContinuousOn f₁ (Set.Icc 0 T)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 T))
      (hsol₁ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
        (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₁ t)) (U₁ 0) U₁)
      (hsol₂ : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
        (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f₂ t)) (U₂ 0) U₂),
      ‖classicalBoundaryDerivL2 hf₁ hsol₁ - classicalBoundaryDerivL2 hf₂ hsol₂‖ ^ 2 ≤
        C * ((∫ t in timeIoo T, ‖f₁ t - f₂ t‖) ^ 2 +
          (1 / 2) * (‖WithLp.snd (U₁ 0) - WithLp.snd (U₂ 0)‖ ^ 2 +
            ‖(WithLp.fst (U₁ 0)).toH1.wDeriv - (WithLp.fst (U₂ 0)).toH1.wDeriv‖ ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := classical_boundaryDeriv_L2_le hα0 hα2 hT
  refine ⟨C, hC, fun {U₁ U₂ f₁ f₂} hf₁ hf₂ hsol₁ hsol₂ => ?_⟩
  rw [← classicalBoundaryDerivL2_sub_eq hf₁ hf₂ hsol₁ hsol₂, classicalBoundaryDerivL2_norm_sq]
  have h1 := hbd (hf₁.sub hf₂) (isClassicalSolution_sub hsol₁ hsol₂)
  have hsnd : WithLp.snd ((U₁ - U₂) 0) = WithLp.snd (U₁ 0) - WithLp.snd (U₂ 0) := rfl
  have hfst : (WithLp.fst ((U₁ - U₂) 0)).toH1.wDeriv =
      (WithLp.fst (U₁ 0)).toH1.wDeriv - (WithLp.fst (U₂ 0)).toH1.wDeriv := by
    change ((WithLp.fst (U₁ 0)).toH1 - (WithLp.fst (U₂ 0)).toH1).wDeriv = _
    exact WeightedH1.wDeriv_sub _ _
  rwa [hsnd, hfst] at h1

private lemma norm_dataBoundaryDerivL2_sq_le {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ d : ClassicalWaveData α hα0 hα2 T,
      ‖dataBoundaryDerivL2 d‖ ^ 2 ≤
        C * (‖d.f‖ ^ 2 + (1 / 2 : ℝ) * (‖d.u₁‖ ^ 2 + ‖d.u₀.wDeriv‖ ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := classical_boundaryDeriv_L2_le hα0 hα2 hT
  refine ⟨C, hC, fun d => ?_⟩
  have hsol := classicalWaveData_classicalSolution hα0 hα2 d
  have h0 : (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
      (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁)) 0 =
      WithLp.toLp 2 (⟨d.u₀⟩, d.u₁) :=
    (TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp
      (classicalWaveData_isClassicalSolution hα0 hα2 d)).1
  have h1 := hbd (continuousOn_toLp_val d.fw d.hfw_cont).continuousOn hsol
  rw [← classicalBoundaryDerivL2_norm_sq, integral_norm_fw_eq_norm d, h0] at h1
  exact h1

private lemma norm_dataBoundaryDerivL2_sub_sq_le {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ d₁ d₂ : ClassicalWaveData α hα0 hα2 T,
      ‖dataBoundaryDerivL2 d₁ - dataBoundaryDerivL2 d₂‖ ^ 2 ≤
        C * (‖d₁.f - d₂.f‖ ^ 2 +
          (1 / 2 : ℝ) * (‖d₁.u₁ - d₂.u₁‖ ^ 2 + ‖d₁.u₀.wDeriv - d₂.u₀.wDeriv‖ ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := norm_dataBoundaryDerivL2_sq_le hα0 hα2 hT
  refine ⟨C, hC, fun d₁ d₂ => ?_⟩
  let d := classicalWaveData_add d₁ (classicalWaveData_smul (-1 : ℝ) d₂)
  have hdiff : dataBoundaryDerivL2 d = dataBoundaryDerivL2 d₁ - dataBoundaryDerivL2 d₂ := by
    dsimp only [d]
    rw [dataBoundaryDerivL2_add, dataBoundaryDerivL2_smul, neg_one_smul, sub_eq_add_neg]
  have hf : d.f = d₁.f - d₂.f := by
    simp only [d, classicalWaveData_add, classicalWaveData_smul, neg_one_smul, sub_eq_add_neg]
  have hu₀ : d.u₀.wDeriv = d₁.u₀.wDeriv - d₂.u₀.wDeriv := by
    simp only [d, classicalWaveData_add, classicalWaveData_smul, neg_one_smul, ← sub_eq_add_neg,
      WeightedH1.wDeriv_sub]
  have hu₁ : d.u₁ = d₁.u₁ - d₂.u₁ := by
    simp only [d, classicalWaveData_add, classicalWaveData_smul, neg_one_smul, sub_eq_add_neg]
  rw [← hdiff, ← hf, ← hu₁, ← hu₀]
  exact hbd d

/-! ### Part 1: Canonical Weak Boundary Normal Derivative `weakBoundaryDerivL` -/

private lemma exists_unique_weakBoundaryDeriv {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hT : 0 < T) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    ∃! y : L2Time T, ∀ d : ℕ → ClassicalWaveData α hα0 hα2 T,
      Tendsto (fun n => (d n).f) atTop (𝓝 f) →
      Tendsto (fun n => (d n).u₀) atTop (𝓝 u₀) →
      Tendsto (fun n => (d n).u₁) atTop (𝓝 u₁) →
      Tendsto (fun n => dataBoundaryDerivL2 (d n)) atTop (𝓝 y) := by
  obtain ⟨C, hC, hsub⟩ := norm_dataBoundaryDerivL2_sub_sq_le hα0 hα2 hT
  obtain ⟨d₀, hf₀, hu₀0, hu₁0⟩ := exists_classicalWaveData_approx hα0 hα2 hT f u₀ u₁
  have hpair : ∀ (d₁ d₂ : ℕ → ClassicalWaveData α hα0 hα2 T),
      Tendsto (fun n => (d₁ n).f) atTop (𝓝 f) → Tendsto (fun n => (d₁ n).u₀) atTop (𝓝 u₀) →
      Tendsto (fun n => (d₁ n).u₁) atTop (𝓝 u₁) →
      Tendsto (fun n => (d₂ n).f) atTop (𝓝 f) → Tendsto (fun n => (d₂ n).u₀) atTop (𝓝 u₀) →
      Tendsto (fun n => (d₂ n).u₁) atTop (𝓝 u₁) →
      Tendsto (fun n => ‖dataBoundaryDerivL2 (d₁ n) - dataBoundaryDerivL2 (d₂ n)‖)
        atTop (𝓝 0) := fun d₁ d₂ hf1 hu01 hu11 hf2 hu02 hu12 => by
    have hsq : Tendsto (fun n => ‖dataBoundaryDerivL2 (d₁ n) - dataBoundaryDerivL2 (d₂ n)‖ ^ 2)
        atTop (𝓝 0) := by
      have hrhs : Tendsto (fun n => C * (‖(d₁ n).f - (d₂ n).f‖ ^ 2 +
          (1 / 2 : ℝ) * (‖(d₁ n).u₁ - (d₂ n).u₁‖ ^ 2 +
            ‖(d₁ n).u₀.wDeriv - (d₂ n).u₀.wDeriv‖ ^ 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (d₁ n).f - (d₂ n).f) atTop (𝓝 0) := by
          simpa [sub_self] using hf1.sub hf2
        have h2 : Tendsto (fun n => (d₁ n).u₁ - (d₂ n).u₁) atTop (𝓝 0) := by
          simpa [sub_self] using hu11.sub hu12
        have h3 : Tendsto (fun n => (d₁ n).u₀.wDeriv - (d₂ n).u₀.wDeriv) atTop (𝓝 0) := by
          have hw1 : Tendsto (fun n => (d₁ n).u₀.wDeriv) atTop (𝓝 u₀.wDeriv) := by
            simpa only [Function.comp_def, WeightedH1.wDerivL_apply] using
              WeightedH1.wDerivL.continuous.continuousAt.tendsto.comp hu01
          have hw2 : Tendsto (fun n => (d₂ n).u₀.wDeriv) atTop (𝓝 u₀.wDeriv) := by
            simpa only [Function.comp_def, WeightedH1.wDerivL_apply] using
              WeightedH1.wDerivL.continuous.continuousAt.tendsto.comp hu02
          simpa [sub_self] using hw1.sub hw2
        simpa using ((h1.norm.pow 2).add
          (((h2.norm.pow 2).add (h3.norm.pow 2)).const_mul (1 / 2 : ℝ))).const_mul C
      exact squeeze_zero (fun _ => sq_nonneg _) (fun n => hsub (d₁ n) (d₂ n)) hrhs
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  have hcauchy : CauchySeq (fun n => dataBoundaryDerivL2 (d₀ n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hf_c : CauchySeq (fun n => (d₀ n).f) := hf₀.cauchySeq
    have hu₀_c : CauchySeq (fun n => (d₀ n).u₀.wDeriv) := by
      have hw : Tendsto (fun n => (d₀ n).u₀.wDeriv) atTop (𝓝 u₀.wDeriv) := by
        simpa only [Function.comp_def, WeightedH1.wDerivL_apply] using
          WeightedH1.wDerivL.continuous.continuousAt.tendsto.comp hu₀0
      exact hw.cauchySeq
    have hu₁_c : CauchySeq (fun n => (d₀ n).u₁) := hu₁0.cauchySeq
    set δ := ε / Real.sqrt (2 * C)
    have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hf_c δ hδ
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu₀_c δ hδ
    obtain ⟨N₃, hN₃⟩ := Metric.cauchySeq_iff.mp hu₁_c δ hδ
    refine ⟨max N₁ (max N₂ N₃), fun m hm n hn => ?_⟩
    have hm1 : N₁ ≤ m := (le_max_left _ _).trans hm
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hm2 : N₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hm3 : N₃ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hd1 : ‖(d₀ m).f - (d₀ n).f‖ < δ := by simpa [dist_eq_norm] using hN₁ m hm1 n hn1
    have hd2 : ‖(d₀ m).u₀.wDeriv - (d₀ n).u₀.wDeriv‖ < δ := by
      simpa [dist_eq_norm, WeightedH1.wDerivL_apply] using hN₂ m hm2 n hn2
    have hd3 : ‖(d₀ m).u₁ - (d₀ n).u₁‖ < δ := by simpa [dist_eq_norm] using hN₃ m hm3 n hn3
    rw [dist_eq_norm]
    have hsq_lt : ‖dataBoundaryDerivL2 (d₀ m) - dataBoundaryDerivL2 (d₀ n)‖ ^ 2 < ε ^ 2 := by
      have h1 := hsub (d₀ m) (d₀ n)
      have h2 : ‖(d₀ m).f - (d₀ n).f‖ ^ 2 +
          (1 / 2 : ℝ) * (‖(d₀ m).u₁ - (d₀ n).u₁‖ ^ 2 +
            ‖(d₀ m).u₀.wDeriv - (d₀ n).u₀.wDeriv‖ ^ 2) < 2 * δ ^ 2 := by
        have hs1 : ‖(d₀ m).f - (d₀ n).f‖ ^ 2 < δ ^ 2 :=
          pow_lt_pow_left₀ hd1 (norm_nonneg _) two_ne_zero
        have hs2 : ‖(d₀ m).u₁ - (d₀ n).u₁‖ ^ 2 < δ ^ 2 :=
          pow_lt_pow_left₀ hd3 (norm_nonneg _) two_ne_zero
        have hs3 : ‖(d₀ m).u₀.wDeriv - (d₀ n).u₀.wDeriv‖ ^ 2 < δ ^ 2 :=
          pow_lt_pow_left₀ hd2 (norm_nonneg _) two_ne_zero
        linarith
      have h3 : C * (2 * δ ^ 2) = ε ^ 2 := by
        dsimp only [δ]
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hC.ne']
      linarith [mul_lt_mul_of_pos_left h2 hC]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, fun d hf hu₀ hu₁ => ?_, fun y' hy' => tendsto_nhds_unique (hy' d₀ hf₀ hu₀0 hu₁0) hy⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using (hpair d d₀ hf hu₀ hu₁ hf₀ hu₀0 hu₁0).add hy)
  simpa [sub_add_sub_cancel] using
    norm_add_le (dataBoundaryDerivL2 (d n) - dataBoundaryDerivL2 (d₀ n))
      (dataBoundaryDerivL2 (d₀ n) - y)

private def weakBoundaryDerivFun {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (p : L1L2Space T × WeightedH1 α × L2Unit) : L2Time T :=
  (exists_unique_weakBoundaryDeriv hα0 hα2 hT p.1 p.2.1 p.2.2).choose

private lemma tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) {f : L1L2Space T} {u₀ : WeightedH1 α} {u₁ : L2Unit}
    {d : ℕ → ClassicalWaveData α hα0 hα2 T}
    (hf : Tendsto (fun n => (d n).f) atTop (𝓝 f))
    (hu₀ : Tendsto (fun n => (d n).u₀) atTop (𝓝 u₀))
    (hu₁ : Tendsto (fun n => (d n).u₁) atTop (𝓝 u₁)) :
    Tendsto (fun n => dataBoundaryDerivL2 (d n)) atTop
      (𝓝 (weakBoundaryDerivFun hα0 hα2 hT (f, u₀, u₁))) :=
  (exists_unique_weakBoundaryDeriv hα0 hα2 hT f u₀ u₁).choose_spec.1 d hf hu₀ hu₁

private lemma weakBoundaryDerivFun_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (p q : L1L2Space T × WeightedH1 α × L2Unit) :
    weakBoundaryDerivFun hα0 hα2 hT (p + q) =
      weakBoundaryDerivFun hα0 hα2 hT p + weakBoundaryDerivFun hα0 hα2 hT q := by
  obtain ⟨dp, hfp, hu₀p, hu₁p⟩ := exists_classicalWaveData_approx hα0 hα2 hT p.1 p.2.1 p.2.2
  obtain ⟨dq, hfq, hu₀q, hu₁q⟩ := exists_classicalWaveData_approx hα0 hα2 hT q.1 q.2.1 q.2.2
  have h1 := tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT
    (d := fun n => classicalWaveData_add (dp n) (dq n))
    (hfp.add hfq) (hu₀p.add hu₀q) (hu₁p.add hu₁q)
  have h2 := (tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT hfp hu₀p hu₁p).add
    (tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT hfq hu₀q hu₁q)
  simp_rw [dataBoundaryDerivL2_add] at h1
  exact tendsto_nhds_unique h1 h2

private lemma weakBoundaryDerivFun_smul {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (c : ℝ) (p : L1L2Space T × WeightedH1 α × L2Unit) :
    weakBoundaryDerivFun hα0 hα2 hT (c • p) = c • weakBoundaryDerivFun hα0 hα2 hT p := by
  obtain ⟨dp, hfp, hu₀p, hu₁p⟩ := exists_classicalWaveData_approx hα0 hα2 hT p.1 p.2.1 p.2.2
  have h1 := tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT
    (d := fun n => classicalWaveData_smul c (dp n))
    ((tendsto_const_nhds (x := c)).smul hfp) ((tendsto_const_nhds (x := c)).smul hu₀p)
    ((tendsto_const_nhds (x := c)).smul hu₁p)
  have h2 := (tendsto_const_nhds (x := c)).smul
    (tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT hfp hu₀p hu₁p)
  simp_rw [dataBoundaryDerivL2_smul] at h1
  exact tendsto_nhds_unique h1 h2

private lemma norm_weakBoundaryDerivFun_sq_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (hT : 0 < T) :
    ∃ C > 0, ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit),
      ‖weakBoundaryDerivFun hα0 hα2 hT (f, u₀, u₁)‖ ^ 2 ≤
        C * (‖f‖ ^ 2 + (1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖u₀.wDeriv‖ ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := norm_dataBoundaryDerivL2_sq_le hα0 hα2 hT
  refine ⟨C, hC, fun f u₀ u₁ => ?_⟩
  obtain ⟨d, hf, hu₀, hu₁⟩ := exists_classicalWaveData_approx hα0 hα2 hT f u₀ u₁
  have hlhs : Tendsto (fun n => ‖dataBoundaryDerivL2 (d n)‖ ^ 2) atTop
      (𝓝 (‖weakBoundaryDerivFun hα0 hα2 hT (f, u₀, u₁)‖ ^ 2)) :=
    ((tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT hf hu₀ hu₁).norm).pow 2
  have hw₀ : Tendsto (fun n => (d n).u₀.wDeriv) atTop (𝓝 u₀.wDeriv) := by
    simpa only [Function.comp_def, WeightedH1.wDerivL_apply] using
      WeightedH1.wDerivL.continuous.continuousAt.tendsto.comp hu₀
  have hrhs : Tendsto (fun n => C * (‖(d n).f‖ ^ 2 +
      (1 / 2 : ℝ) * (‖(d n).u₁‖ ^ 2 + ‖(d n).u₀.wDeriv‖ ^ 2))) atTop
      (𝓝 (C * (‖f‖ ^ 2 + (1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖u₀.wDeriv‖ ^ 2)))) :=
    ((hf.norm.pow 2).add (((hu₁.norm.pow 2).add (hw₀.norm.pow 2)).const_mul (1 / 2 : ℝ))).const_mul
      C
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hbd (d n))

/-- The canonical continuous linear boundary normal derivative map `(f, u₀, u₁) ↦ u_x(·, 1)` from
`L^1(0, T; L^2(0, 1)) × H^1_\alpha × L^2(0, 1)` into `L^2(0, T)` (Proposition 2.2 carrier). -/
def weakBoundaryDerivL (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T) :
    (L1L2Space T × WeightedH1 α × L2Unit) →L[ℝ] L2Time T :=
  let L : (L1L2Space T × WeightedH1 α × L2Unit) →ₗ[ℝ] L2Time T :=
    { toFun := weakBoundaryDerivFun hα0 hα2 hT
      map_add' := weakBoundaryDerivFun_add hα0 hα2 hT
      map_smul' := weakBoundaryDerivFun_smul hα0 hα2 hT }
  let C := (norm_weakBoundaryDerivFun_sq_le hα0 hα2 hT).choose
  L.mkContinuous (Real.sqrt (2 * C)) fun p => by
    have hC := (norm_weakBoundaryDerivFun_sq_le hα0 hα2 hT).choose_spec.1
    have hbd := (norm_weakBoundaryDerivFun_sq_le hα0 hα2 hT).choose_spec.2 p.1 p.2.1 p.2.2
    have hf : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hu₀ : ‖p.2.1.wDeriv‖ ≤ ‖p‖ :=
      p.2.1.norm_wDeriv_le.trans ((norm_fst_le p.2).trans (norm_snd_le p))
    have hu₁ : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
    have hsq : ‖L p‖ ^ 2 ≤ (Real.sqrt (2 * C) * ‖p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
      have h2 : ‖p.2.2‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu₁ 2
      have h3 : ‖p.2.1.wDeriv‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu₀ 2
      change ‖weakBoundaryDerivFun hα0 hα2 hT (p.1, p.2.1, p.2.2)‖ ^ 2 ≤ _
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Weak boundary normal derivative `u_x(·, 1) ∈ L^2(0, T)` associated to initial and forcing data
`(f, u₀, u₁)`. -/
def weakBoundaryDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) : L2Time T :=
  weakBoundaryDerivL α hα0 hα2 hT (f, u₀, u₁)

theorem weakBoundaryDeriv_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ = weakBoundaryDerivL α hα0 hα2 hT (f, u₀, u₁) := by rfl

@[simp]
theorem weakBoundaryDerivL_apply {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    weakBoundaryDerivL α hα0 hα2 hT (f, u₀, u₁) = weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ := by rfl

@[simp]
theorem weakBoundaryDeriv_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T) :
    weakBoundaryDeriv hα0 hα2 hT (0 : L1L2Space T) 0 0 = 0 := by
  rw [weakBoundaryDeriv_def]
  exact map_zero (weakBoundaryDerivL α hα0 hα2 hT)

theorem weakBoundaryDeriv_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) :
    weakBoundaryDeriv hα0 hα2 hT (f + g) (u₀ + v₀) (u₁ + v₁) =
      weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ + weakBoundaryDeriv hα0 hα2 hT g v₀ v₁ := by
  rw [weakBoundaryDeriv_def, weakBoundaryDeriv_def, weakBoundaryDeriv_def, ← map_add]; rfl

theorem weakBoundaryDeriv_smul {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (c : ℝ) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    weakBoundaryDeriv hα0 hα2 hT (c • f) (c • u₀) (c • u₁) =
      c • weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ := by
  rw [weakBoundaryDeriv_def, weakBoundaryDeriv_def, ← map_smul]; rfl

theorem weakBoundaryDeriv_sub {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) :
    weakBoundaryDeriv hα0 hα2 hT (f - g) (u₀ - v₀) (u₁ - v₁) =
      weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ - weakBoundaryDeriv hα0 hα2 hT g v₀ v₁ := by
  rw [weakBoundaryDeriv_def, weakBoundaryDeriv_def, weakBoundaryDeriv_def, ← map_sub]; rfl

/-- On every classical datum `d`, `weakBoundaryDeriv` agrees almost everywhere on `(0, T)` with the
classical boundary normal derivative `classicalBoundaryDeriv`. -/
theorem weakBoundaryDeriv_eq_classical_ae {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (hT : 0 < T) (d : ClassicalWaveData α hα0 hα2 T) :
    ∀ᵐ t ∂volume.restrict (timeIoo T),
      weakBoundaryDeriv hα0 hα2 hT d.f d.u₀ d.u₁ t =
        classicalBoundaryDeriv (classicalWaveData_classicalSolution hα0 hα2 d) t := by
  have heq : weakBoundaryDeriv hα0 hα2 hT d.f d.u₀ d.u₁ = dataBoundaryDerivL2 d := by
    change weakBoundaryDerivFun hα0 hα2 hT (d.f, d.u₀, d.u₁) = dataBoundaryDerivL2 d
    exact tendsto_nhds_unique
      (tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT (d := fun _ => d)
        tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds)
      tendsto_const_nhds
  rw [heq]
  exact dataBoundaryDerivL2_ae d

/-- Agreement of `weakBoundaryDeriv` with `classicalBoundaryDeriv` for any inhomogeneous classical
solution with continuous forcing representing `fLp` a.e. on `(0, T)`. -/
theorem weakBoundaryDeriv_eq_classicalBoundaryDeriv_ae {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hT : 0 < T) {U : ℝ → WaveState α hα0 hα2} {f : ℝ → L2Unit} {fLp : L1L2Space T}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_ae : ∀ᵐ t ∂volume.restrict (timeIoo T), fLp t = f t)
    (hsol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      (waveGenerator α hα0 hα2) (fun t => WithLp.toLp 2 (0, f t)) (U 0) U) :
    ∀ᵐ t ∂volume.restrict (timeIoo T),
      weakBoundaryDeriv hα0 hα2 hT fLp (WithLp.fst (U 0)).toH1 (WithLp.snd (U 0)) t =
        classicalBoundaryDeriv hsol t := by
  obtain ⟨C, hC, hsub⟩ := norm_classicalBoundaryDerivL2_sub_sq_le hα0 hα2 hT
  obtain ⟨d, hfd, hu₀d, hu₁d⟩ :=
    exists_classicalWaveData_approx hα0 hα2 hT fLp (WithLp.fst (U 0)).toH1 (WithLp.snd (U 0))
  have h1 : Tendsto (fun n => dataBoundaryDerivL2 (d n)) atTop
      (𝓝 (weakBoundaryDeriv hα0 hα2 hT fLp (WithLp.fst (U 0)).toH1 (WithLp.snd (U 0)))) :=
    tendsto_dataBoundaryDerivL2_weakBoundaryDerivFun hα0 hα2 hT hfd hu₀d hu₁d
  have h2 : Tendsto (fun n => dataBoundaryDerivL2 (d n)) atTop
      (𝓝 (classicalBoundaryDerivL2 hf_cont hsol)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n =>
        ‖dataBoundaryDerivL2 (d n) - classicalBoundaryDerivL2 hf_cont hsol‖ ^ 2) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun n => C * (‖(d n).f - fLp‖ ^ 2 +
          (1 / 2 : ℝ) * (‖(d n).u₁ - WithLp.snd (U 0)‖ ^ 2 +
            ‖(d n).u₀.wDeriv - (WithLp.fst (U 0)).toH1.wDeriv‖ ^ 2))) atTop (𝓝 0) := by
        have hrf : Tendsto (fun n => (d n).f - fLp) atTop (𝓝 0) := by
          simpa [sub_self] using hfd.sub (tendsto_const_nhds (x := fLp))
        have hru₁ : Tendsto (fun n => (d n).u₁ - WithLp.snd (U 0)) atTop (𝓝 0) := by
          simpa [sub_self] using hu₁d.sub (tendsto_const_nhds (x := WithLp.snd (U 0)))
        have hru₀ : Tendsto (fun n => (d n).u₀.wDeriv - (WithLp.fst (U 0)).toH1.wDeriv)
            atTop (𝓝 0) := by
          have hw : Tendsto (fun n => (d n).u₀.wDeriv) atTop
              (𝓝 (WithLp.fst (U 0)).toH1.wDeriv) := by
            simpa only [Function.comp_def, WeightedH1.wDerivL_apply] using
              WeightedH1.wDerivL.continuous.continuousAt.tendsto.comp hu₀d
          simpa [sub_self] using hw.sub (tendsto_const_nhds (x := (WithLp.fst (U 0)).toH1.wDeriv))
        simpa using ((hrf.norm.pow 2).add
          (((hru₁.norm.pow 2).add (hru₀.norm.pow 2)).const_mul (1 / 2 : ℝ))).const_mul C
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hrhs
      have hle := hsub (continuousOn_toLp_val (d n).fw (d n).hfw_cont).continuousOn hf_cont
        (classicalWaveData_classicalSolution hα0 hα2 (d n)) hsol
      have h0n : (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
          (fun s => WithLp.toLp 2 (0, ((d n).fw s).val)) (WithLp.toLp 2 (⟨(d n).u₀⟩, (d n).u₁)) 0 =
          WithLp.toLp 2 (⟨(d n).u₀⟩, (d n).u₁) :=
        (TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp
          (classicalWaveData_isClassicalSolution hα0 hα2 (d n))).1
      have hint_eq : ∫ t in timeIoo T, ‖((d n).fw t).val - f t‖ = ‖(d n).f - fLp‖ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (d n).f fLp, (d n).hf_ae, hf_ae] with t hsubt hd_t hf_t
        rw [hsubt, Pi.sub_apply, hd_t, hf_t]
      rw [h0n, hint_eq] at hle
      exact hle
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  rw [tendsto_nhds_unique h1 h2]
  exact classicalBoundaryDerivL2_ae hf_cont hsol

/-! ### Part 2: Proposition 2.2 (Hidden Regularity) -/

/-- `L^2(0, T)` norm bound for the weak boundary normal derivative (`arXiv:2209.02108`,
Proposition 2.2). -/
theorem norm_weakBoundaryDeriv_sq_le {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit),
      ‖weakBoundaryDeriv hα0 hα2 hT f u₀ u₁‖ ^ 2 ≤
        C * (‖f‖ ^ 2 + waveEnergy (weakSol hα0 hα2 f u₀ u₁) (weakSolDeriv hα0 hα2 f u₀ u₁) 0) := by
  obtain ⟨C, hC, hbd⟩ := norm_weakBoundaryDerivFun_sq_le hα0 hα2 hT
  refine ⟨C, hC, fun f u₀ u₁ => ?_⟩
  rw [waveEnergy_eq hα0 hα2, weakSol_zero_time, weakSolDeriv_zero_time]
  exact hbd f u₀ u₁

/-- Proposition 2.2 (`\label{prop-trace}`, `arXiv:2209.02108`, lines 549-557):
for every weak solution `u` of the degenerate wave equation, the boundary normal derivative
`u_x(·, 1)` belongs to `L^2(0, T)` with `∫_0^T |u_x(t, 1)|^2 dt ≤ C (‖f‖_{L^1(0,T;L^2)}^2 + E(0))`.
-/
theorem prop_trace {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
      (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit),
      IsWeakSolution hα0 hα2 f u₀ u₁ u u_t →
      ∫ t in timeIoo T, (weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ t) ^ 2 ≤
        C * (‖f‖ ^ 2 + waveEnergy u u_t 0) := by
  obtain ⟨C, hC, hbd⟩ := norm_weakBoundaryDeriv_sq_le hα0 hα2 hT
  refine ⟨C, hC, fun f u₀ u₁ u u_t hu => ?_⟩
  obtain ⟨hu_eq, hut_eq⟩ :=
    isWeakSolution_unique hα0 hα2 hT hu (weakSol_isWeakSolution hα0 hα2 hT f u₀ u₁)
  have hE0 : waveEnergy u u_t 0 =
      waveEnergy (weakSol hα0 hα2 f u₀ u₁) (weakSolDeriv hα0 hα2 f u₀ u₁) 0 := by
    rw [waveEnergy_eq hα0 hα2, waveEnergy_eq hα0 hα2, hu_eq ⟨le_rfl, hT.le⟩,
      hut_eq ⟨le_rfl, hT.le⟩]
  rw [← l2Time_norm_sq_eq_integral, hE0]
  exact hbd f u₀ u₁

/-! ### Part 3: Theorem 2.3 and Theorem 2.1 -/

private lemma integral_Ioo_wDeriv_sq_tendsto {α ε T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (_hε0 : 0 < ε) (hε1 : ε < 1) {f : L1L2Space T} {u₀ : WeightedH1 α} {u₁ : L2Unit}
    {d : ℕ → ClassicalWaveData α hα0 hα2 T}
    (hfd : Tendsto (fun n => (d n).f) atTop (𝓝 f))
    (hu₀d : Tendsto (fun n => (d n).u₀) atTop (𝓝 u₀))
    (hu₁d : Tendsto (fun n => (d n).u₁) atTop (𝓝 u₁)) :
    Tendsto (fun n => ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
        ((weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t).wDeriv x) ^ 2)
      atTop
      (𝓝 (∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
        ((weakSol hα0 hα2 f u₀ u₁ t).wDeriv x) ^ 2)) := by
  have ha0 : 0 < 1 - ε := by linarith
  have hsub : Set.Ioo (1 - ε) 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  let u := weakSol hα0 hα2 f u₀ u₁
  let un : ℕ → ℝ → WeightedH1 α := fun n => weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁
  have hw_cont : ∀ (g : L1L2Space T) (v₀ : WeightedH1 α) (v₁ : L2Unit),
      ContinuousOn (fun t => (weakSol hα0 hα2 g v₀ v₁ t).wDeriv) (Set.Icc 0 T) := fun g v₀ v₁ =>
    (WeightedH1.wDerivL.continuous.comp_continuousOn
      (continuousOn_weakSol hα0 hα2 hT g v₀ v₁)).congr
      fun _ _ => (WeightedH1.wDerivL_apply _).symm
  have hint_t : ∀ (g : L1L2Space T) (v₀ : WeightedH1 α) (v₁ : L2Unit),
      IntegrableOn (fun t => ∫ x in Set.Ioo (1 - ε) 1,
        ((weakSol hα0 hα2 g v₀ v₁ t).wDeriv x) ^ 2) (timeIoo T) volume := fun g v₀ v₁ =>
    (integrableOn_time_mulCont ha0 (continuousOn_const (c := (1 : ℝ)))
      (hw_cont g v₀ v₁) (hw_cont g v₀ v₁)).congr_fun
      (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont f u₀ u₁)
  set M := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hu_le : ∀ t ∈ Set.Icc 0 T, ‖(u t).wDeriv‖ ≤ M :=
    fun t ht => (hM₀ t ht).trans (le_max_left _ _)
  let δ : ℕ → ℝ := fun n =>
    ‖(WithLp.toLp 2 (⟨(d n).u₀ - u₀⟩, (d n).u₁ - u₁) : WaveState α hα0 hα2)‖ + ‖(d n).f - f‖
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (d n).u₀ - u₀) atTop (𝓝 0) := by
      simpa [sub_self] using hu₀d.sub (tendsto_const_nhds (x := u₀))
    have h2 : Tendsto (fun n => (d n).u₁ - u₁) atTop (𝓝 0) := by
      simpa [sub_self] using hu₁d.sub (tendsto_const_nhds (x := u₁))
    have h3 : Tendsto (fun n => (d n).f - f) atTop (𝓝 0) := by
      simpa [sub_self] using hfd.sub (tendsto_const_nhds (x := f))
    have hstate : Tendsto
        (fun n => (WithLp.toLp 2 (⟨(d n).u₀ - u₀⟩, (d n).u₁ - u₁) : WaveState α hα0 hα2))
        atTop (𝓝 0) := by
      have hc : Continuous (fun p : WeightedH1 α × L2Unit =>
          (WithLp.toLp 2 (⟨p.1⟩, p.2) : WaveState α hα0 hα2)) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).symm.continuous.comp
          ((EnergyH1.toWeightedH1CLE.symm.continuous.comp continuous_fst).prodMk
            continuous_snd)).congr fun p => by simp [EnergyH1.toWeightedH1CLE_symm_apply]
      have h0 : (WithLp.toLp 2 (⟨(0 : WeightedH1 α)⟩, (0 : L2Unit)) : WaveState α hα0 hα2) = 0 :=
        rfl
      simpa only [Function.comp_def, h0] using hc.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
    simpa [δ] using hstate.norm.add h3.norm
  have hw_diff : ∀ n, ∀ t ∈ Set.Icc 0 T, ‖(un n t).wDeriv - (u t).wDeriv‖ ≤ δ n := fun n t ht => by
    set dU := waveDuhamel hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t - waveDuhamel hα0 hα2 f u₀ u₁ t
    have hle : ‖dU‖ ≤ δ n := by
      have h := norm_waveDuhamel_le hα0 hα2 ((d n).f - f) ((d n).u₀ - u₀) ((d n).u₁ - u₁) ht.1 ht.2
      rwa [waveDuhamel_sub hα0 hα2 (d n).f f (d n).u₀ u₀ (d n).u₁ u₁ ht.2] at h
    have hsq : ‖(un n t).wDeriv - (u t).wDeriv‖ ^ 2 ≤ ‖dU‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖WithLp.fst dU‖ = ‖(un n t).wDeriv - (u t).wDeriv‖ := by
        rw [EnergyH1.norm_eq, show (WithLp.fst dU).toH1 = un n t - u t by
          dsimp only [dU, un, u]
          rw [waveDuhamel_eq_mk_weakSol, waveDuhamel_eq_mk_weakSol]; rfl, WeightedH1.wDeriv_sub]
      rw [h1]; nlinarith [sq_nonneg ‖WithLp.snd dU‖]
    exact (le_of_sq_le_sq hsq (norm_nonneg dU)).trans hle
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun n => T * (δ n * (δ n + 2 * M))) atTop (𝓝 0) := by
    simpa using (hδ.mul (hδ.add tendsto_const_nhds)).const_mul T
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim0
  rw [Real.norm_eq_abs, ← integral_sub (hint_t (d n).f (d n).u₀ (d n).u₁) (hint_t f u₀ u₁)]
  rw [show T * (δ n * (δ n + 2 * M)) = ∫ _t in timeIoo T, (δ n * (δ n + 2 * M)) by
    rw [setIntegral_const_timeIoo' hT]]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
    ((hint_t (d n).f (d n).u₀ (d n).u₁).sub (hint_t f u₀ u₁)).norm
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    measurableSet_Ioo fun t ht => ?_)
  set wn := (un n t).wDeriv
  set w := (u t).wDeriv
  rw [← integral_sub (IntegrableOn.mono_set (Lp.memLp wn).integrable_sq hsub)
    (IntegrableOn.mono_set (Lp.memLp w).integrable_sq hsub)]
  have hcs := abs_integral_mul_bdd_Ioo_le ha0 (φ := fun _ : ℝ => (1 : ℝ))
    aestronglyMeasurable_const zero_le_one (ae_of_all _ fun _ => by norm_num) (wn - w) (wn + w)
  rw [show (∫ x in Set.Ioo (1 - ε) 1, (wn x ^ 2 - w x ^ 2)) =
      ∫ x in Set.Ioo (1 - ε) 1, (wn - w) x * (1 * (wn + w) x) by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub wn w),
      ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add wn w)] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply, Pi.add_apply]; ring]
  rw [one_mul] at hcs
  have hdiff_le : ‖wn - w‖ ≤ δ n := hw_diff n t (Set.Ioo_subset_Icc_self ht)
  have hsum_le : ‖wn + w‖ ≤ δ n + 2 * M := by
    have htri : ‖wn + w‖ ≤ ‖wn - w‖ + ‖(2 : ℝ) • w‖ := by
      simpa [two_smul, sub_add_add_cancel] using norm_add_le (wn - w) (w + w)
    rw [norm_smul, Real.norm_of_nonneg zero_le_two] at htri
    linarith [hu_le t (Set.Ioo_subset_Icc_self ht)]
  exact hcs.trans
    (mul_le_mul hdiff_le hsum_le (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Theorem 2.3 (`\label{th2.3}`, `arXiv:2209.02108`, lines 420-426):
given `0 < ε₀ < 1`, there exists `C > 0` depending only on `α, ε₀, T` such that every weak
solution `u` satisfies
`(1 / ε) ∫_0^T ∫_{1-ε}^1 (x^{\alpha/2} u_x)^2 dx dt ≤ C (‖f‖^2 + ‖u₀‖^2 + ‖u₁‖^2)`
for all `ε ∈ (0, ε₀]`. -/
theorem thm_2_3 {α ε₀ T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hT : 0 < T) :
    ∃ C > 0, ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
      (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit),
      IsWeakSolution hα0 hα2 f u₀ u₁ u u_t →
      ∀ ε ∈ Set.Ioc 0 ε₀,
        (1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, ((u t).wDeriv x) ^ 2 ≤
          C * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
  obtain ⟨C, hC, hcl⟩ := classical_thm2_3 hα0 hα2 hε₀0 hε₀1 hT
  refine ⟨C, hC, fun f u₀ u₁ u u_t hu ε hε => ?_⟩
  obtain ⟨hu_eq, _⟩ :=
    isWeakSolution_unique hα0 hα2 hT hu (weakSol_isWeakSolution hα0 hα2 hT f u₀ u₁)
  have hInt_eq : ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, ((u t).wDeriv x) ^ 2 =
      ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
        ((weakSol hα0 hα2 f u₀ u₁ t).wDeriv x) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [hu_eq (Set.Ioo_subset_Icc_self ht)]
  rw [hInt_eq]
  obtain ⟨d, hfd, hu₀d, hu₁d⟩ := exists_classicalWaveData_approx hα0 hα2 hT f u₀ u₁
  have hε1 : ε < 1 := lt_of_le_of_lt hε.2 hε₀1
  have hlhs : Tendsto (fun n => (1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
      ((weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t).wDeriv x) ^ 2) atTop
      (𝓝 ((1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
        ((weakSol hα0 hα2 f u₀ u₁ t).wDeriv x) ^ 2)) :=
    (integral_Ioo_wDeriv_sq_tendsto hα0 hα2 hT hε.1 hε1 hfd hu₀d hu₁d).const_mul (1 / ε)
  have hrhs : Tendsto (fun n => C * (‖(d n).f‖ ^ 2 + ‖(d n).u₀‖ ^ 2 + ‖(d n).u₁‖ ^ 2)) atTop
      (𝓝 (C * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2))) :=
    (((hfd.norm.pow 2).add (hu₀d.norm.pow 2)).add (hu₁d.norm.pow 2)).const_mul C
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => ?_)
  have hsol := classicalWaveData_classicalSolution hα0 hα2 (d n)
  have h0 : (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
      (fun s => WithLp.toLp 2 (0, ((d n).fw s).val)) (WithLp.toLp 2 (⟨(d n).u₀⟩, (d n).u₁)) 0 =
      WithLp.toLp 2 (⟨(d n).u₀⟩, (d n).u₁) :=
    (TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp
      (classicalWaveData_isClassicalSolution hα0 hα2 (d n))).1
  have hbn := hcl (continuousOn_toLp_val (d n).fw (d n).hfw_cont).continuousOn hsol ε hε
  rw [integral_norm_fw_eq_norm (d n), h0] at hbn
  have hlhs_eq : ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
      ((weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t).wDeriv x) ^ 2 =
      ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
        ((WithLp.fst ((waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
          (fun s => WithLp.toLp 2 (0, ((d n).fw s).val))
          (WithLp.toLp 2 (⟨(d n).u₀⟩, (d n).u₁)) t)).toH1.wDeriv x) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have heq := waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 (d n)
      (Set.Ioo_subset_Icc_self ht)
    rw [waveDuhamel_eq_mk_weakSol] at heq
    rw [← heq]; rfl
  dsimp only
  rw [hlhs_eq]
  have hw0 : ‖(d n).u₀.wDeriv‖ ^ 2 ≤ ‖(d n).u₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (d n).u₀.norm_wDeriv_le 2
  change _ ≤ C * (‖(d n).f‖ ^ 2 + ‖(d n).u₀.wDeriv‖ ^ 2 + ‖(d n).u₁‖ ^ 2) at hbn
  exact hbn.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

/-- Theorem 2.3 written directly in terms of the pointwise spatial derivative `deriv (u t).rep`
weighted by `x ^ α`:
`(1 / ε) ∫_0^T ∫_{1-ε}^1 x^\alpha (u_x(t, x))^2 dx dt ≤ C (‖f‖^2 + ‖u₀‖^2 + ‖u₁‖^2)`. -/
theorem thm_2_3_deriv_rep {α ε₀ T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hT : 0 < T) :
    ∃ C > 0, ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
      (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit),
      IsWeakSolution hα0 hα2 f u₀ u₁ u u_t →
      ∀ ε ∈ Set.Ioc 0 ε₀,
        (1 / ε) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
            x ^ α * (deriv (u t).rep x) ^ 2 ≤
          C * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
  obtain ⟨C, hC, h23⟩ := thm_2_3 hα0 hα2 hε₀0 hε₀1 hT
  refine ⟨C, hC, fun f u₀ u₁ u u_t hu ε hε => ?_⟩
  have ha0 : 0 < 1 - ε := by linarith [hε.2]
  have ha1 : 1 - ε < 1 := by linarith [hε.1]
  have heq : ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, x ^ α * (deriv (u t).rep x) ^ 2 =
      ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, ((u t).wDeriv x) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => integral_congr_ae ?_
    filter_upwards [ae_deriv_rep_eq ha0 ha1 (u t), ae_restrict_mem measurableSet_Ioo]
      with x hx hxIoo
    have hx0 : 0 < x := lt_trans ha0 hxIoo.1
    rw [hx, mul_pow, ← mul_assoc, sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      show α + (-(α / 2) + -(α / 2)) = 0 by ring, Real.rpow_zero, one_mul]
  rw [heq]
  exact h23 f u₀ u₁ u u_t hu ε hε

/-- Theorem 2.1 (`\label{th2.1}`, `arXiv:2209.02108`, lines 411-417 & 839-849):
given `0 < ε₀ < 1`, there exists `C > 0` depending only on `α, ε₀, T` such that every weak
solution `u` satisfies
`(1 / ε^3) ∫_0^T ∫_{1-ε}^1 |u(t, x)|^2 dx dt ≤ C (‖f‖^2 + ‖u₀‖^2 + ‖u₁‖^2)`
for all `ε ∈ (0, ε₀]`. -/
theorem thm_2_1 {α ε₀ T : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1) (hT : 0 < T) :
    ∃ C > 0, ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
      (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit),
      IsWeakSolution hα0 hα2 f u₀ u₁ u u_t →
      ∀ ε ∈ Set.Ioc 0 ε₀,
        (1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, ((u t).val x) ^ 2 ≤
          C * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
  obtain ⟨C, hC, h23⟩ := thm_2_3 hα0 hα2 hε₀0 hε₀1 hT
  have h1ε₀ : 0 < 1 - ε₀ := by linarith
  have h1ε₀α : 0 < (1 - ε₀) ^ α := Real.rpow_pos_of_pos h1ε₀ α
  refine ⟨C / (2 * (1 - ε₀) ^ α), by positivity, fun f u₀ u₁ u u_t hu ε hε => ?_⟩
  have ha0 : 0 < 1 - ε := by linarith [hε.2]
  have hsub : Set.Ioo (1 - ε) 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left ha0.le
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := (isWeakSolution_iff.mp hu).1
  have hval_cont : ContinuousOn (fun t => (u t).val) (Set.Icc 0 T) :=
    (WeightedH1.valL.continuous.comp_continuousOn hu_cont).congr
      fun _ _ => (WeightedH1.valL_apply _).symm
  have hw_cont : ContinuousOn (fun t => (u t).wDeriv) (Set.Icc 0 T) :=
    (WeightedH1.wDerivL.continuous.comp_continuousOn hu_cont).congr
      fun _ _ => (WeightedH1.wDerivL_apply _).symm
  have hint_val : IntegrableOn (fun t => ∫ x in Set.Ioo (1 - ε) 1, ((u t).val x) ^ 2)
      (timeIoo T) volume :=
    (integrableOn_time_mulCont ha0 (continuousOn_const (c := (1 : ℝ))) hval_cont
      hval_cont).congr_fun
      (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
  have hint_w : IntegrableOn (fun t => ∫ x in Set.Ioo (1 - ε) 1, ((u t).wDeriv x) ^ 2)
      (timeIoo T) volume :=
    (integrableOn_time_mulCont ha0 (continuousOn_const (c := (1 : ℝ))) hw_cont hw_cont).congr_fun
      (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
  have hpt : ∀ t ∈ timeIoo T,
      ∫ x in Set.Ioo (1 - ε) 1, ((u t).val x) ^ 2 ≤
        (ε ^ 2 / (2 * (1 - ε₀) ^ α)) * ∫ s in Set.Ioo (1 - ε) 1, ((u t).wDeriv s) ^ 2 :=
    fun t _ => by
    have hval_eq : ∫ x in Set.Ioo (1 - ε) 1, ((u t).val x) ^ 2 =
        ∫ x in Set.Ioo (1 - ε) 1, ((u t).rep x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (u t).rep_ae_eq_val] with x hx
      rw [hx]
    rw [hval_eq]
    have hint_rep : IntegrableOn (fun x => ((u t).rep x) ^ 2) (Set.Ioo (1 - ε) 1) volume :=
      (IntegrableOn.mono_set (Lp.memLp (u t).val).integrable_sq hsub).congr_fun_ae (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (u t).rep_ae_eq_val] with x hx
        rw [hx])
    set W := ∫ s in Set.Ioo (1 - ε) 1, ((u t).wDeriv s) ^ 2
    have hW_nn : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
    have hint_rhs : IntegrableOn (fun x => ((1 - x) / (1 - ε₀) ^ α) * W)
        (Set.Ioo (1 - ε) 1) volume :=
      ((((continuous_const.sub continuous_id).div_const _).mul_const _).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hle : ∫ x in Set.Ioo (1 - ε) 1, ((u t).rep x) ^ 2 ≤
        ∫ x in Set.Ioo (1 - ε) 1, ((1 - x) / (1 - ε₀) ^ α) * W := by
      refine setIntegral_mono_on hint_rep hint_rhs measurableSet_Ioo fun x hx => ?_
      have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := hsub hx
      have h1 := rep_sq_le_one_sub_div_rpow hα0 (u t) hxIoo
      have h2 : ∫ s in Set.Ioo x 1, ((u t).wDeriv s) ^ 2 ≤ W :=
        setIntegral_mono_set (IntegrableOn.mono_set (Lp.memLp (u t).wDeriv).integrable_sq hsub)
          (ae_of_all _ fun _ => sq_nonneg _)
          (Eventually.of_forall (Set.Ioo_subset_Ioo_left hx.1.le))
      exact h1.trans (mul_le_mul
        (div_le_div_of_nonneg_left (by linarith [hx.2]) h1ε₀α
          (Real.rpow_le_rpow h1ε₀.le (by linarith [hx.1, hε.2]) hα0.le))
        h2 (integral_nonneg fun _ => sq_nonneg _) (div_nonneg (by linarith [hx.2]) h1ε₀α.le))
    have hlin : ∫ x in Set.Ioo (1 - ε) 1, (1 - x) = ε ^ 2 / 2 := by
      have hid : IntervalIntegrable (fun x : ℝ => x) volume (1 - ε) 1 :=
        continuous_id.intervalIntegrable _ _
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hε.1] : 1 - ε ≤ 1),
        intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
    have heval : ∫ x in Set.Ioo (1 - ε) 1, ((1 - x) / (1 - ε₀) ^ α) * W =
        (ε ^ 2 / (2 * (1 - ε₀) ^ α)) * W := by
      rw [show ∫ x in Set.Ioo (1 - ε) 1, ((1 - x) / (1 - ε₀) ^ α) * W =
          ((1 / (1 - ε₀) ^ α) * W) * ∫ x in Set.Ioo (1 - ε) 1, (1 - x) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring, hlin]; ring
    rwa [heval] at hle
  have htot := setIntegral_mono_on hint_val (hint_w.const_mul _) measurableSet_Ioo hpt
  rw [integral_const_mul] at htot
  have hε0 : 0 < ε := hε.1
  calc (1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, ((u t).val x) ^ 2
      ≤ (1 / ε ^ 3) * ((ε ^ 2 / (2 * (1 - ε₀) ^ α)) *
          ∫ t in timeIoo T, ∫ s in Set.Ioo (1 - ε) 1, ((u t).wDeriv s) ^ 2) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (1 / (2 * (1 - ε₀) ^ α)) * ((1 / ε) *
          ∫ t in timeIoo T, ∫ s in Set.Ioo (1 - ε) 1, ((u t).wDeriv s) ^ 2) := by
        field_simp [hε0.ne', h1ε₀α.ne']
    _ ≤ (1 / (2 * (1 - ε₀) ^ α)) * (C * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h23 f u₀ u₁ u u_t hu ε hε) (by positivity)
    _ = (C / (2 * (1 - ε₀) ^ α)) * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by ring

end Papers.arxiv_2209_02108
