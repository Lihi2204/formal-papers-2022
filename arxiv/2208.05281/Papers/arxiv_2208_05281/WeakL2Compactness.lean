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

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak `L²` Compactness and Arzelà–Ascoli Bridges

Reusable `L²([0, T])` integrability, Cauchy–Schwarz, weak sequential compactness with weak
lower-semicontinuity of the squared `L²` norm, Arzelà–Ascoli sequential compactness under a modulus
of continuity, and weak-strong limit passage for sphere-projected controls used in the existence
proofs for optimal consensus controls on the sphere (`arXiv:2208.05281`).

## Main declarations

* `Papers.arxiv_2208_05281.intervalIntegrable_of_memLp_two`,
  `intervalIntegrable_norm_sq_of_memLp_two`, `intervalIntegrable_inner_of_memLp_two`,
  `intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq`: basic `L²` integrability and `L²`-`L¹`
  Cauchy–Schwarz bridges on `[0, T]`.
* `Papers.arxiv_2208_05281.exists_subseq_weak_tendsto_L2`: simultaneous weak `L²` sequential
  compactness across `N` particle controls with weak lower-semicontinuity of the `L²` energy.
* `Papers.arxiv_2208_05281.exists_subseq_tendstoUniformlyOn_of_equicontinuous`: Arzelà–Ascoli
  uniform convergence extraction for uniformly bounded families sharing a modulus of continuity.
* `Papers.arxiv_2208_05281.tendsto_intervalIntegral_sphereProj_of_weak_tendsto`,
  `tendsto_integral_consensus_cost_of_tendstoUniformlyOn`: limit passage for the sphere-projected
  control integral and quadratic consensus running cost.
-/

public section

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2208_05281

/-! ### Basic `L²([0, T])` integrability and Cauchy–Schwarz bridges -/

section L2Bridges

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma memLp_two_zero {E : Type*} [NormedAddCommGroup E] (T : ℝ) :
    MemLp (fun _ : ℝ ↦ (0 : E)) 2 (volume.restrict (Icc 0 T)) :=
  MemLp.zero

lemma intervalIntegrable_of_memLp_two {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable f volume 0 T := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf.integrable one_le_two)

lemma intervalIntegrable_norm_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

lemma intervalIntegrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t ↦ ⟪f t, g t⟫_ℝ) volume 0 T := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine hint.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t htf htg
  rw [htf, htg]

private lemma memLp_two_continuousOn {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (volume.restrict (Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hM t ht

lemma intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq {E : Type*} [NormedAddCommGroup E]
    {T s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    ∫ τ in s..t, ‖f τ‖ ≤ Real.sqrt (t - s) * Real.sqrt (∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2) := by
  have hT : 0 ≤ T := hs0.trans (hst.trans htT)
  have hsub_ioc : Ioc s t ⊆ Icc 0 T := fun τ hτ ↦ ⟨hs0.trans hτ.1.le, hτ.2.trans htT⟩
  have hsub_icc : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs0 htT
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hfn_norm : MemLp (fun τ ↦ ‖f τ‖) 2 ν :=
    hf.norm.mono_measure (Measure.restrict_mono hsub_ioc le_rfl)
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 ν := memLp_const (1 : ℝ)
  let F1 : Lp ℝ 2 ν := h1_mem.toLp (fun _ ↦ (1 : ℝ))
  let F2 : Lp ℝ 2 ν := hfn_norm.toLp (fun τ ↦ ‖f τ‖)
  have hcs : ⟪F1, F2⟫_ℝ ≤ ‖F1‖ * ‖F2‖ := real_inner_le_norm F1 F2
  have hinner : ⟪F1, F2⟫_ℝ = ∫ τ in s..t, ‖f τ‖ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hst]
    refine integral_congr_ae ?_
    filter_upwards [h1_mem.coeFn_toLp, hfn_norm.coeFn_toLp] with τ h1 h2
    dsimp only [F1, F2]
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  have hF1_sq : ‖F1‖ ^ 2 = t - s := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ τ in Ioc s t, ⟪F1 τ, F1 τ⟫_ℝ) = ∫ _ in Ioc s t, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp] with τ h1
      dsimp only [F1]
      rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
    rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  have hF2_sq : ‖F2‖ ^ 2 = ∫ τ in s..t, ‖f τ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hst]
    refine integral_congr_ae ?_
    filter_upwards [hfn_norm.coeFn_toLp] with τ h2
    dsimp only [F2]
    rw [h2, RCLike.inner_apply, conj_trivial, sq]
  have hF1 : ‖F1‖ = Real.sqrt (t - s) := by
    rw [← hF1_sq, Real.sqrt_sq (norm_nonneg F1)]
  have hF2 : ‖F2‖ = Real.sqrt (∫ τ in s..t, ‖f τ‖ ^ 2) := by
    rw [← hF2_sq, Real.sqrt_sq (norm_nonneg F2)]
  have hmono : (∫ τ in s..t, ‖f τ‖ ^ 2) ≤ ∫ τ in (0 : ℝ)..T, ‖f τ‖ ^ 2 := by
    rw [← integral_Icc_eq_intervalIntegral hT, intervalIntegral.integral_of_le hst]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hsub_icc (Ioc_subset_Icc_self hx))
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [← hinner]
  exact hcs.trans (by
    rw [hF1, hF2]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _))

end L2Bridges

/-! ### Weak `L²` sequential compactness and weak lower-semicontinuity -/

section WeakL2

private abbrev ParticleTuple (N d : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

private noncomputable def packControls {N d : ℕ}
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ParticleTuple N d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm fun i ↦ u i t

private lemma packControls_apply {N d : ℕ} (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) : packControls u t i = u i t :=
  rfl

private noncomputable def singleControlCLM {N d : ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ParticleTuple N d :=
  ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)).toContinuousLinearMap

private lemma memLp_packControls {N d : ℕ} {T : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    MemLp (packControls u) 2 (volume.restrict (Icc 0 T)) := by
  have heq : packControls u = ∑ i : Fin N, fun t ↦ singleControlCLM i (u i t) := by
    funext t
    apply PiLp.ext
    intro j
    rw [packControls_apply, Finset.sum_apply]
    change u j t = (∑ i : Fin N, singleControlCLM i (u i t)) j
    have hsum : (∑ i : Fin N, singleControlCLM i (u i t)) j =
        ∑ i : Fin N, (singleControlCLM i (u i t)) j := by
      rw [← PiLp.proj_apply (𝕜 := ℝ) (p := 2) (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j,
        map_sum]
      rfl
    rw [hsum]
    have hterm : ∀ i : Fin N, (singleControlCLM i (u i t)) j = if j = i then u i t else 0 := by
      intro i
      dsimp only [singleControlCLM]
      simp
    simp_rw [hterm]
    simp
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun i _ ↦
    (singleControlCLM i).comp_memLp' ((isAdmissibleControl_iff T u).mp hu i)

private lemma norm_sq_packControls {N d : ℕ} (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ‖packControls u t‖ ^ 2 = ∑ i : Fin N, ‖u i t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [packControls_apply, real_inner_self_eq_norm_sq]

private lemma inner_packControls {N d : ℕ}
    (g u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⟪packControls g t, packControls u t⟫_ℝ = ∑ i : Fin N, ⟪g i t, u i t⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

private lemma norm_toLp_packControls_sq {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    ‖(memLp_packControls hu).toLp (packControls u)‖ ^ 2 =
      ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u i t‖ ^ 2 := by
  have hm := memLp_packControls hu
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hint : ∀ i : Fin N, Integrable (fun t ↦ ‖u i t‖ ^ 2) (volume.restrict (Icc 0 T)) := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hu' i).aestronglyMeasurable).mp (hu' i)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (∫ t in Icc 0 T, ⟪hm.toLp (packControls u) t, hm.toLp (packControls u) t⟫_ℝ) =
      ∫ t in Icc 0 T, ∑ i : Fin N, ‖u i t‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq, norm_sq_packControls]
  rw [hcongr, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_Icc_eq_intervalIntegral hT _

private lemma inner_toLp_packControls {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : IsAdmissibleControl T g) (hu : IsAdmissibleControl T u) :
    ⟪(memLp_packControls hg).toLp (packControls g),
        (memLp_packControls hu).toLp (packControls u)⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u i t⟫_ℝ := by
  have hmg := memLp_packControls hg
  have hmu := memLp_packControls hu
  rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral hT]
  refine integral_congr_ae ?_
  filter_upwards [hmg.coeFn_toLp, hmu.coeFn_toLp] with t htg htu
  rw [htg, htu, inner_packControls]

/-- Simultaneous weak `L²([0, T])` sequential compactness for uniformly `L²`-bounded particle
controls `u k : Fin N → ℝ → EuclideanSpace ℝ (Fin d)`, together with weak convergence against
all `L²` test functions and weak lower-semicontinuity of the total `L²` energy. -/
theorem exists_subseq_weak_tendsto_L2 {N d : ℕ} {T B : ℝ} (hT : 0 ≤ T)
    {u : ℕ → Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_adm : ∀ k, IsAdmissibleControl T (u k))
    (hu_bdd : ∀ k, ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u k i t‖ ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (u_lim : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      StrictMono φ ∧
      IsAdmissibleControl T u_lim ∧
      (∀ (g : Fin N → ℝ → EuclideanSpace ℝ (Fin d)), IsAdmissibleControl T g →
        Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u (φ r) i t⟫_ℝ) atTop
          (𝓝 (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u_lim i t⟫_ℝ))) ∧
      (∀ ε > 0, ∀ᶠ r in atTop,
        (∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_lim i t‖ ^ 2) ≤
          (∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u (φ r) i t‖ ^ 2) + ε) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let H := Lp (ParticleTuple N d) 2 μ
  let V : ℕ → H := fun k ↦ (memLp_packControls (hu_adm k)).toLp (packControls (u k))
  let R₂ : ℝ := Real.sqrt B
  have hV_ball : ∀ k, V k ∈ Metric.closedBall (0 : H) R₂ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖V k‖ ^ 2 ≤ B := by
      change ‖(memLp_packControls (hu_adm k)).toLp (packControls (u k))‖ ^ 2 ≤ B
      rw [norm_toLp_packControls_sq hT (hu_adm k)]
      exact hu_bdd k
    calc ‖V k‖ = Real.sqrt (‖V k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq
  have h_comp := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := H)) 0 R₂
  obtain ⟨_, ⟨w, _, hw_eq⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact h_comp
      (x := fun k ↦ toWeakSpace ℝ H (V k))
      (fun k ↦ mem_image_of_mem _ (hV_ball k))
  rw [← hw_eq] at hφ_lim
  let u_lim : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun i t ↦ (w t) i
  have hu_lim_adm : IsAdmissibleControl T u_lim := (isAdmissibleControl_iff T u_lim).mpr fun i ↦
    (PiLp.proj (𝕜 := ℝ) (p := 2)
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).comp_memLp' (Lp.memLp w)
  have hw_eq_toLp : (memLp_packControls hu_lim_adm).toLp (packControls u_lim) = w := by
    ext1
    filter_upwards [(memLp_packControls hu_lim_adm).coeFn_toLp] with t ht
    rw [ht]
    rfl
  have hweak_all : ∀ g : Fin N → ℝ → EuclideanSpace ℝ (Fin d), IsAdmissibleControl T g →
      Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u (φ r) i t⟫_ℝ) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u_lim i t⟫_ℝ)) := fun g hg ↦ by
    let G : H := (memLp_packControls hg).toLp (packControls g)
    let f : StrongDual ℝ H := InnerProductSpace.toDual ℝ H G
    have hf_lim : Tendsto (fun r ↦ f (V (φ r))) atTop (𝓝 (f w)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip f).tendsto _).comp hφ_lim
    have hfv : ∀ k, f (V k) = ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u k i t⟫_ℝ := fun k ↦
      inner_toLp_packControls hT hg (hu_adm k)
    have hfw : f w = ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i t, u_lim i t⟫_ℝ := by
      rw [← hw_eq_toLp]
      exact inner_toLp_packControls hT hg hu_lim_adm
    simpa only [hfv, hfw] using hf_lim
  refine ⟨φ, u_lim, hφ_mono, hu_lim_adm, hweak_all, fun ε hε ↦ ?_⟩
  have hinner_lim := hweak_all u_lim hu_lim_adm
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hinner_lim (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨K, fun r hr ↦ ?_⟩
  have hdist := hK r hr
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  have hdiff_nn : 0 ≤ ‖V (φ r) - w‖ ^ 2 := sq_nonneg _
  have hexpand : ‖V (φ r) - w‖ ^ 2 =
      ‖V (φ r)‖ ^ 2 - 2 * ⟪w, V (φ r)⟫_ℝ + ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (V (φ r)) w]
    ring
  have hV_sq : ‖V (φ r)‖ ^ 2 = ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u (φ r) i t‖ ^ 2 :=
    norm_toLp_packControls_sq hT (hu_adm (φ r))
  have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin N, ∫ t in (0 : ℝ)..T, ‖u_lim i t‖ ^ 2 := by
    rw [← hw_eq_toLp]
    exact norm_toLp_packControls_sq hT hu_lim_adm
  have hwV_eq : ⟪w, V (φ r)⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪u_lim i t, u (φ r) i t⟫_ℝ := by
    rw [← hw_eq_toLp]
    exact inner_toLp_packControls hT hu_lim_adm (hu_adm (φ r))
  have hw_self : ‖w‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪u_lim i t, u_lim i t⟫_ℝ := by
    rw [← hw_eq_toLp, ← real_inner_self_eq_norm_sq]
    exact inner_toLp_packControls hT hu_lim_adm hu_lim_adm
  linarith

end WeakL2

/-! ### Arzelà–Ascoli uniform compactness and integral limit passage -/

section TrajectoryLimits

/-- Arzelà–Ascoli sequential compactness on `[0, T]` (`0 < T`) for uniformly bounded curves
sharing a modulus of continuity `ω` with `ContinuousAt ω 0` and `ω 0 = 0`. -/
theorem exists_subseq_tendstoUniformlyOn_of_equicontinuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T R : ℝ} (hT : 0 < T) {ω : ℝ → ℝ}
    (hω_cont : ContinuousAt ω 0) (hω_zero : ω 0 = 0) {y : ℕ → ℝ → E}
    (hy_cont : ∀ j, ContinuousOn (y j) (Icc 0 T))
    (hy_bdd : ∀ j, ∀ t ∈ Icc 0 T, ‖y j t‖ ≤ R)
    (hy_mod : ∀ j, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖y j t - y j s‖ ≤ ω |t - s|) :
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → E), StrictMono φ ∧
      ContinuousOn y_lim (Icc 0 T) ∧
      TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc 0 T) := by
  let Y (j : ℕ) : BoundedContinuousFunction (Icc (0 : ℝ) T) E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) T ↦ y j t.1,
        (hy_cont j).comp_continuous continuous_subtype_val Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) R)
      (isCompact_closedBall 0 R) (range Y) ?_ ?_
    · rintro _ t ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy_bdd j t.1 t.2
    · rw [Equicontinuous]
      intro t₀
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      have hω_ball : ∀ᶠ h in 𝓝 (0 : ℝ), ω h < ε :=
        hω_cont.tendsto (Iio_mem_nhds (by rwa [hω_zero]))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hω_ball
      refine ⟨Metric.ball t₀ (δ / 2), Metric.ball_mem_nhds t₀ (half_pos hδ_pos),
        fun t₁ ht₁ t₂ ht₂ ⟨_, j, rfl⟩ ↦ ?_⟩
      change dist (y j t₁.1) (y j t₂.1) < ε
      rw [dist_eq_norm]
      have h1 : |t₁.1 - t₀.1| < δ / 2 := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₁
      have h2 : |t₂.1 - t₀.1| < δ / 2 := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₂
      have htri : |t₁.1 - t₂.1| < δ := by
        calc |t₁.1 - t₂.1|
          _ = |(t₁.1 - t₀.1) - (t₂.1 - t₀.1)| := by ring_nf
          _ ≤ |t₁.1 - t₀.1| + |t₂.1 - t₀.1| := abs_sub _ _
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := add_halves δ
      have hω_lt : ω |t₁.1 - t₂.1| < ε := hδ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_abs]
        exact htri)
      exact (hy_mod j t₂.1 t₂.2 t₁.1 t₁.2).trans_lt hω_lt
  obtain ⟨Y_lim, _, φ, hψ_mono, hψ_lim⟩ := hY_compact.isSeqCompact fun j ↦
    subset_closure (mem_range_self j)
  let y_lim : ℝ → E := IccExtend hT.le Y_lim.toContinuousMap
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 T) :=
    (Continuous.Icc_extend' Y_lim.toContinuousMap.continuous).continuousOn
  refine ⟨φ, y_lim, hψ_mono, hy_lim_cont, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩
  rw [dist_comm]
  calc dist (y (φ r) t) (y_lim t)
    _ = dist (Y (φ r) ⟨t, ht⟩) (Y_lim ⟨t, ht⟩) := by
        simp [Y, y_lim, IccExtend_of_mem hT.le _ ht]
    _ ≤ dist (Y (φ r)) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
    _ < ε := hN r hr

private noncomputable def sphereProjTerm {N d : ℕ} (i : Fin N)
    (z : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  w i s - ⟪w i s, z s i⟫_ℝ • z s i

private lemma memLp_sphereProjTerm {N d : ℕ} {T : ℝ} (i : Fin N)
    {z : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : ContinuousOn z (Icc 0 T)) (hw : IsAdmissibleControl T w) :
    MemLp (sphereProjTerm i z w) 2 (volume.restrict (Icc 0 T)) := by
  have hwi : MemLp (w i) 2 (volume.restrict (Icc 0 T)) := (isAdmissibleControl_iff T w).mp hw i
  obtain ⟨Rz, hRz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  set Mz : ℝ := max Rz 0
  have hz_bdd : ∀ s ∈ Icc 0 T, ‖z s i‖ ≤ Mz := fun s hs ↦
    (norm_le_pi_norm (z s) i).trans ((hRz s hs).trans (le_max_left _ _))
  have hzm : AEStronglyMeasurable (fun s ↦ z s i) (volume.restrict (Icc 0 T)) :=
    ((continuous_apply i).comp_continuousOn hz).aestronglyMeasurable measurableSet_Icc
  have hproj_meas : AEStronglyMeasurable (fun s ↦ ⟪w i s, z s i⟫_ℝ • z s i)
      (volume.restrict (Icc 0 T)) :=
    (hwi.aestronglyMeasurable.inner (𝕜 := ℝ) hzm).smul hzm
  have hsub_memLp : MemLp (fun s ↦ ⟪w i s, z s i⟫_ℝ • z s i) 2
      (volume.restrict (Icc 0 T)) := by
    refine MemLp.mono' (hwi.norm.const_mul (Mz * Mz)) hproj_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪w i s, z s i⟫_ℝ| * ‖z s i‖
      _ ≤ (‖w i s‖ * ‖z s i‖) * ‖z s i‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (‖w i s‖ * Mz) * Mz := by
          gcongr
          · exact hz_bdd s hs
          · exact hz_bdd s hs
      _ = Mz * Mz * ‖w i s‖ := by ring
  exact hwi.sub hsub_memLp

private lemma sphereProjTerm_coord_integral {N d : ℕ} {T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) (i : Fin N) (k : Fin d)
    {z : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : ContinuousOn z (Icc 0 T)) (hw : IsAdmissibleControl T w) :
    (∫ s in (0 : ℝ)..t, sphereProjTerm i z w s) k =
      ∫ s in (0 : ℝ)..t,
        ⟪EuclideanSpace.single k (1 : ℝ) -
          ⟪EuclideanSpace.single k (1 : ℝ), z s i⟫_ℝ • z s i, w i s⟫_ℝ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have hii : IntervalIntegrable (sphereProjTerm i z w) volume 0 t :=
    (intervalIntegrable_of_memLp_two hT (memLp_sphereProjTerm i hz hw)).mono_set
      (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hk : (∫ s in (0 : ℝ)..t, sphereProjTerm i z w s) k =
      ⟪e, ∫ s in (0 : ℝ)..t, sphereProjTerm i z w s⟫_ℝ := by
    simp [e, EuclideanSpace.inner_single_left]
  rw [hk, intervalIntegral.integral_of_le ht.1,
    ← integral_inner ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hii),
    ← intervalIntegral.integral_of_le ht.1]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [sphereProjTerm]
  rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, conj_trivial,
    real_inner_comm (w i s) (z s i)]
  ring

private lemma tendsto_sphereProj_coord_diff_zero {N d : ℕ} {T B t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) (i : Fin N) (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    {x_seq : ℕ → ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {x_lim : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_lim_cont : ContinuousOn x_lim (Icc 0 T))
    (hx_unif : TendstoUniformlyOn x_seq x_lim atTop (Icc 0 T))
    {u_seq : ℕ → Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_adm : ∀ r, IsAdmissibleControl T (u_seq r))
    (hu_bdd : ∀ r, ∫ s in (0 : ℝ)..T, ‖u_seq r i s‖ ^ 2 ≤ B) :
    Tendsto
      (fun r ↦ ∫ s in (0 : ℝ)..t,
        ⟪(e - ⟪e, x_seq r s i⟫_ℝ • x_seq r s i) -
          (e - ⟪e, x_lim s i⟫_ℝ • x_lim s i), u_seq r i s⟫_ℝ)
      atTop (𝓝 0) := by
  let ψ (z : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
    e - ⟪e, z s i⟫_ℝ • z s i
  have hψ_unif : TendstoUniformlyOn (fun r s ↦ ψ (x_seq r) s - ψ x_lim s) 0 atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_lim_cont
    set Mx : ℝ := max Rx 0 + 1
    have hMx_pos : 0 < Mx := by positivity
    have hδ_pos : 0 < min 1 (ε / (2 * (Mx + 1))) :=
      lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hx_unif (min 1 (ε / (2 * (Mx + 1)))) hδ_pos)
    refine eventually_atTop.mpr ⟨K, fun r hr s hs ↦ ?_⟩
    have hxs := hK r hr s hs
    have hxi_diff : ‖x_seq r s i - x_lim s i‖ < min 1 (ε / (2 * (Mx + 1))) := by
      rw [dist_eq_norm, norm_sub_rev] at hxs
      exact (norm_le_pi_norm (x_seq r s - x_lim s) i).trans_lt hxs
    have hx_lim_i : ‖x_lim s i‖ ≤ Mx - 1 := by
      dsimp only [Mx]
      linarith [(norm_le_pi_norm (x_lim s) i).trans ((hRx s hs).trans (le_max_left Rx 0))]
    have hx_r_i : ‖x_seq r s i‖ ≤ Mx := by
      calc ‖x_seq r s i‖ ≤ ‖x_lim s i‖ + ‖x_seq r s i - x_lim s i‖ := by
            simpa only [add_sub_cancel] using norm_add_le (x_lim s i) (x_seq r s i - x_lim s i)
        _ ≤ (Mx - 1) + 1 := add_le_add hx_lim_i (hxi_diff.le.trans (min_le_left _ _))
        _ = Mx := by ring
    have hdiff_eq : ψ (x_seq r) s - ψ x_lim s =
        ⟪e, x_lim s i - x_seq r s i⟫_ℝ • x_lim s i -
          ⟪e, x_seq r s i⟫_ℝ • (x_seq r s i - x_lim s i) := by
      dsimp only [ψ]; rw [inner_sub_right]; module
    rw [Pi.zero_apply, dist_zero_left, hdiff_eq]
    calc ‖⟪e, x_lim s i - x_seq r s i⟫_ℝ • x_lim s i -
            ⟪e, x_seq r s i⟫_ℝ • (x_seq r s i - x_lim s i)‖
      _ ≤ ‖⟪e, x_lim s i - x_seq r s i⟫_ℝ • x_lim s i‖ +
            ‖⟪e, x_seq r s i⟫_ℝ • (x_seq r s i - x_lim s i)‖ := norm_sub_le _ _
      _ = |⟪e, x_lim s i - x_seq r s i⟫_ℝ| * ‖x_lim s i‖ +
            |⟪e, x_seq r s i⟫_ℝ| * ‖x_seq r s i - x_lim s i‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖e‖ * ‖x_lim s i - x_seq r s i‖) * Mx +
            (‖e‖ * ‖x_seq r s i‖) * ‖x_seq r s i - x_lim s i‖ := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · linarith
          · exact abs_real_inner_le_norm _ _
      _ ≤ 2 * Mx * ‖x_seq r s i - x_lim s i‖ := by
          rw [he, one_mul, one_mul, norm_sub_rev (x_lim s i) (x_seq r s i)]
          nlinarith [hx_r_i, norm_nonneg (x_seq r s i - x_lim s i)]
      _ < 2 * Mx * (ε / (2 * (Mx + 1))) := by
          gcongr; exact hxi_diff.trans_le (min_le_right _ _)
      _ ≤ ε := by
          have : 2 * Mx * (ε / (2 * (Mx + 1))) ≤ 2 * (Mx + 1) * (ε / (2 * (Mx + 1))) := by
            gcongr; linarith
          exact this.trans_eq (by field_simp)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D : ℝ := Real.sqrt T * Real.sqrt B + 1
  have hD_pos : 0 < D := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hψ_unif (ε / D) (div_pos hε hD_pos))
  refine ⟨K, fun r hr ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have huri : MemLp (u_seq r i) 2 (volume.restrict (Icc 0 T)) :=
    (isAdmissibleControl_iff T (u_seq r)).mp (hu_adm r) i
  have hii_norm : IntervalIntegrable (fun s ↦ (ε / D) * ‖u_seq r i s‖) volume 0 t :=
    ((intervalIntegrable_of_memLp_two hT huri).mono_set
      (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact hsub_icc)).norm.const_mul (ε / D)
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, ⟪ψ (x_seq r) s - ψ x_lim s, u_seq r i s⟫_ℝ‖ ≤
      ∫ s in (0 : ℝ)..t, (ε / D) * ‖u_seq r i s‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hii_norm
    refine Eventually.of_forall fun s hs ↦ ?_
    have hbound := hK r hr s (hsub_icc ⟨hs.1.le, hs.2⟩)
    rw [Pi.zero_apply, dist_zero_left] at hbound
    calc ‖⟪ψ (x_seq r) s - ψ x_lim s, u_seq r i s⟫_ℝ‖
      _ = |⟪ψ (x_seq r) s - ψ x_lim s, u_seq r i s⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖ψ (x_seq r) s - ψ x_lim s‖ * ‖u_seq r i s‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε / D) * ‖u_seq r i s‖ := mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _)
  have hcs : ∫ s in (0 : ℝ)..t, ‖u_seq r i s‖ ≤ Real.sqrt T * Real.sqrt B := by
    have h1 := intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq (le_refl 0) ht.1 ht.2 huri
    rw [sub_zero] at h1
    calc ∫ s in (0 : ℝ)..t, ‖u_seq r i s‖
      _ ≤ Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u_seq r i s‖ ^ 2) := h1
      _ ≤ Real.sqrt T * Real.sqrt B :=
          mul_le_mul (Real.sqrt_le_sqrt ht.2) (Real.sqrt_le_sqrt (hu_bdd r))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc |∫ s in (0 : ℝ)..t, ⟪ψ (x_seq r) s - ψ x_lim s, u_seq r i s⟫_ℝ|
    _ = ‖∫ s in (0 : ℝ)..t, ⟪ψ (x_seq r) s - ψ x_lim s, u_seq r i s⟫_ℝ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..t, (ε / D) * ‖u_seq r i s‖ := hnorm_le
    _ = (ε / D) * ∫ s in (0 : ℝ)..t, ‖u_seq r i s‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ (ε / D) * (Real.sqrt T * Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hcs (div_pos hε hD_pos).le
    _ < (ε / D) * D := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hD_pos)
    _ = ε := div_mul_cancel₀ ε hD_pos.ne'

/-- Limit passage for the sphere-projected control integral
`∫ s in 0..t, (u_seq r i s - ⟪u_seq r i s, x_seq r s i⟫ x_seq r s i)` under uniform convergence of
`x_seq` and weak `L²` convergence of `u_seq`. -/
theorem tendsto_intervalIntegral_sphereProj_of_weak_tendsto {N d : ℕ} {T B : ℝ}
    (hT : 0 ≤ T)
    {x_seq : ℕ → ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {x_lim : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ r, ContinuousOn (x_seq r) (Icc 0 T))
    (hx_lim_cont : ContinuousOn x_lim (Icc 0 T))
    (hx_unif : TendstoUniformlyOn x_seq x_lim atTop (Icc 0 T))
    {u_seq : ℕ → Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {u_lim : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_adm : ∀ r, IsAdmissibleControl T (u_seq r))
    (hu_bdd : ∀ r, ∀ i : Fin N, ∫ s in (0 : ℝ)..T, ‖u_seq r i s‖ ^ 2 ≤ B)
    (hu_lim_adm : IsAdmissibleControl T u_lim)
    (hweak : ∀ g : Fin N → ℝ → EuclideanSpace ℝ (Fin d), IsAdmissibleControl T g →
      Tendsto (fun r ↦ ∫ s in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i s, u_seq r i s⟫_ℝ) atTop
        (𝓝 (∫ s in (0 : ℝ)..T, ∑ i : Fin N, ⟪g i s, u_lim i s⟫_ℝ)))
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto
      (fun r ↦ ∫ s in (0 : ℝ)..t,
        (u_seq r i s - ⟪u_seq r i s, x_seq r s i⟫_ℝ • x_seq r s i)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t,
        (u_lim i s - ⟪u_lim i s, x_lim s i⟫_ℝ • x_lim s i))) := by
  let eqE := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have heq_r : ∀ r, eqE (fun k ↦ (∫ s in (0 : ℝ)..t, sphereProjTerm i (x_seq r) (u_seq r) s) k) =
      ∫ s in (0 : ℝ)..t, (u_seq r i s - ⟪u_seq r i s, x_seq r s i⟫_ℝ • x_seq r s i) :=
    fun _ ↦ rfl
  have heq_lim : eqE (fun k ↦ (∫ s in (0 : ℝ)..t, sphereProjTerm i x_lim u_lim s) k) =
      ∫ s in (0 : ℝ)..t, (u_lim i s - ⟪u_lim i s, x_lim s i⟫_ℝ • x_lim s i) := rfl
  rw [← heq_lim]
  refine ((eqE.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun k ↦ ?_)).congr heq_r
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let ψ (z : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
    e - ⟪e, z s i⟫_ℝ • z s i
  simp_rw [sphereProjTerm_coord_integral hT ht i k (hx_cont _) (hu_adm _)]
  rw [sphereProjTerm_coord_integral hT ht i k hx_lim_cont hu_lim_adm]
  have hψ_cont : ∀ z, ContinuousOn z (Icc 0 T) → ContinuousOn (ψ z) (Icc 0 T) := fun z hz ↦
    continuousOn_const.sub ((ContinuousOn.inner (𝕜 := ℝ) (continuousOn_const (c := e))
      ((continuous_apply i).comp_continuousOn hz)).smul ((continuous_apply i).comp_continuousOn hz))
  have hweak_part : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, ⟪ψ x_lim s, u_seq r i s⟫_ℝ) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ⟪ψ x_lim s, u_lim i s⟫_ℝ)) := by
    let g : Fin N → ℝ → EuclideanSpace ℝ (Fin d) := fun j s ↦
      if j = i ∧ s ∈ Icc 0 t then ψ x_lim s else 0
    have hg_adm : IsAdmissibleControl T g := (isAdmissibleControl_iff T g).mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have hg_eq : g j = (Icc 0 t).indicator (ψ x_lim) := by
          funext s
          rw [Set.indicator_apply]
          dsimp only [g]
          split_ifs with h1 h2 h3 <;> simp_all
        rw [hg_eq]
        exact MemLp.indicator measurableSet_Icc.nullMeasurableSet
          (memLp_two_continuousOn T (hψ_cont x_lim hx_lim_cont))
      · simp only [g, hj, false_and, ↓reduceIte]
        exact memLp_two_zero T
    have h_g_eq : ∀ (w : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
        (∫ s in (0 : ℝ)..T, ∑ j : Fin N, ⟪g j s, w j s⟫_ℝ) =
          ∫ s in (0 : ℝ)..t, ⟪ψ x_lim s, w i s⟫_ℝ := fun w ↦ by
      rw [← integral_Icc_eq_intervalIntegral hT, ← integral_Icc_eq_intervalIntegral ht.1]
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hsum_eq : (fun s ↦ ∑ j : Fin N, ⟪g j s, w j s⟫_ℝ) =
          (Icc 0 t).indicator (fun s ↦ ⟪ψ x_lim s, w i s⟫_ℝ) := by
        funext s
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [g, hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        by_cases hs : s ∈ Icc 0 t
        · simp only [Set.indicator_of_mem hs]
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hs⟩ h]
        · simp only [Set.indicator_of_notMem hs]
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs, inner_zero_left]
      rw [hsum_eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
    simpa only [h_g_eq (u_seq _), h_g_eq u_lim] using hweak g hg_adm
  have hdiff_zero := tendsto_sphereProj_coord_diff_zero hT ht i e he_norm hx_lim_cont
    hx_unif hu_adm (fun r ↦ hu_bdd r i)
  have hcomb := hdiff_zero.add hweak_part
  rw [zero_add] at hcomb
  refine hcomb.congr fun r ↦ ?_
  have huri : MemLp (u_seq r i) 2 (volume.restrict (Icc 0 T)) :=
    (isAdmissibleControl_iff T (u_seq r)).mp (hu_adm r) i
  have hii_of_cont : ∀ {f : ℝ → EuclideanSpace ℝ (Fin d)}, ContinuousOn f (Icc 0 T) →
      IntervalIntegrable (fun s ↦ ⟪f s, u_seq r i s⟫_ℝ) volume 0 t := fun {f} hf ↦ by
    have hii := intervalIntegrable_inner_of_memLp_two hT (memLp_two_continuousOn T hf) huri
    exact hii.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hsub_cont : ContinuousOn (fun s ↦ ψ (x_seq r) s - ψ x_lim s) (Icc 0 T) :=
    (hψ_cont (x_seq r) (hx_cont r)).sub (hψ_cont x_lim hx_lim_cont)
  have hii1 := hii_of_cont hsub_cont
  have hii2 := hii_of_cont (hψ_cont x_lim hx_lim_cont)
  change (∫ s in (0 : ℝ)..t, ⟪ψ (x_seq r) s - ψ x_lim s, u_seq r i s⟫_ℝ) +
      ∫ s in (0 : ℝ)..t, ⟪ψ x_lim s, u_seq r i s⟫_ℝ =
    ∫ s in (0 : ℝ)..t, ⟪ψ (x_seq r) s, u_seq r i s⟫_ℝ
  refine (intervalIntegral.integral_add hii1 hii2).symm.trans ?_
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← inner_add_left, sub_add_cancel]

/-- Uniform convergence of trajectories on `[0, T]` implies convergence of the quadratic
consensus running cost `∫ t in 0..T, N⁻¹ * ∑ j, ‖x_seq r t j - meanPos (x_seq r t)‖ ^ 2`. -/
theorem tendsto_integral_consensus_cost_of_tendstoUniformlyOn {N d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x_seq : ℕ → ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {x_lim : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ∀ r, ContinuousOn (x_seq r) (Icc 0 T))
    (hx_lim_cont : ContinuousOn x_lim (Icc 0 T))
    (hx_unif : TendstoUniformlyOn x_seq x_lim atTop (Icc 0 T)) :
    Tendsto
      (fun r ↦ ∫ t in (0 : ℝ)..T,
        (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_seq r t j - meanPos (x_seq r t)‖ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..T,
        (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x_lim t j - meanPos (x_lim t)‖ ^ 2)) := by
  let F (y : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
    (N : ℝ)⁻¹ * ∑ j : Fin N, ‖y j - meanPos y‖ ^ 2
  have hF_cont : Continuous F := by
    let c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun _ ↦ (N : ℝ)⁻¹
    have hc : Continuous c := continuous_const
    have hmean_cont : Continuous (meanPos (N := N) (d := d)) := by
      rw [show (meanPos (N := N) (d := d)) = fun y ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, y j by
        ext y; rw [meanPos_def]]
      exact hc.smul (continuous_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
        continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j)
    exact hc.mul (continuous_finsetSum (Finset.univ : Finset (Fin N)) fun j _ ↦
      (((continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j).sub
        hmean_cont).norm).pow 2)
  have hF_unif : TendstoUniformlyOn (fun r t ↦ F (x_seq r t)) (fun t ↦ F (x_lim t)) atTop
      (Icc 0 T) := by
    obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_lim_cont
    set K : Set (Fin N → EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max Rx 0 + 1)
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hF_uc : UniformContinuousOn F K :=
      hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hF_uc ε hε
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hx_unif (min 1 δ) (lt_min zero_lt_one hδ_pos))
    refine eventually_atTop.mpr ⟨M₁, fun r hr t ht ↦ ?_⟩
    have hx_dist := hM₁ r hr t ht
    have h_lim_K : x_lim t ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRx t ht).trans (by linarith [le_max_left Rx 0])
    have h_r_K : x_seq r t ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_le : ‖x_seq r t - x_lim t‖ ≤ 1 := by
        rw [dist_eq_norm, norm_sub_rev] at hx_dist
        exact hx_dist.le.trans (min_le_left _ _)
      calc ‖x_seq r t‖ ≤ ‖x_lim t‖ + ‖x_seq r t - x_lim t‖ := by
            simpa only [add_sub_cancel] using norm_add_le (x_lim t) (x_seq r t - x_lim t)
        _ ≤ max Rx 0 + 1 := add_le_add ((hRx t ht).trans (le_max_left Rx 0)) hx_le
    exact hδ (x_lim t) h_lim_K (x_seq r t) h_r_K (hx_dist.trans_le (min_le_right _ _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hF_unif (ε / (T + 1)) (div_pos hε (by positivity)))
  refine ⟨M₀, fun r hr ↦ ?_⟩
  have hii_r : IntervalIntegrable (fun t ↦ F (x_seq r t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hF_cont.comp_continuousOn (hx_cont r)).integrableOn_Icc
  have hii_lim : IntervalIntegrable (fun t ↦ F (x_lim t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hF_cont.comp_continuousOn hx_lim_cont).integrableOn_Icc
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hii_r hii_lim]
  have hle : ‖∫ t in (0 : ℝ)..T, (F (x_seq r t) - F (x_lim t))‖ ≤
      ∫ _ in (0 : ℝ)..T, (ε / (T + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT ?_ intervalIntegrable_const
    refine Eventually.of_forall fun t ht ↦ ?_
    have hd := hM₀ r hr t ⟨ht.1.le, ht.2⟩
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd.le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
  calc |∫ t in (0 : ℝ)..T, (F (x_seq r t) - F (x_lim t))|
    _ = ‖∫ t in (0 : ℝ)..T, (F (x_seq r t) - F (x_lim t))‖ := (Real.norm_eq_abs _).symm
    _ ≤ (ε / (T + 1)) * T := hle
    _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

end TrajectoryLimits

end Papers.arxiv_2208_05281
