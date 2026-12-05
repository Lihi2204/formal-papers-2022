module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.FourierDecay
public import Papers.arxiv_2204_11347.RestrictionNecessary
public import Papers.arxiv_2204_11347.RestrictionTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2204_11347.TypeSetConvexity
import Papers.arxiv_2204_11347.TypeSetKernel

/-!
# Necessary Conditions and $L^p$-Improving Type Set (Section 4)

This module formalizes the remaining results of Section 4 of Godoy and Rocha
(`arXiv:2204.11347`) while publicly re-exporting `RestrictionNecessary` and `RestrictionTheorem`:
- Proposition 1 (`\ref{prop restrict mu}`, `prop_restrict_mu`): for $(1/p, 1/q) \in E_\mu$,
  $\frac{1}{q} \ge \frac{1}{p} - \frac{\alpha_1 + \alpha_2}{\alpha_1 + \alpha_2 + 2m}$;
- elementary type-set bounds `typeSetE_invQ_le_invP` ($1/q \le 1/p$) and
  `typeSetE_two_mul_invP_sub_one_le_invQ` ($1/q \ge 2/p - 1$), proved directly on $\mathbb{R}^4$;
- convexity `convex_typeSetE` of $E_\mu$ via Riesz–Thorin interpolation;
- Theorem 3 (`\ref{Type set thm}`, `type_set_theorem`): for
  $p_0 = \frac{\alpha_1 + \alpha_2 + 2m}{\alpha_1 + \alpha_2 + m}$, the closed triangle with
  vertices $(0, 0)$, $(1, 1)$, and $(1/p_0, 1 - 1/p_0)$ is contained in $E_\mu$ and
  $(1/p_0, 1 - 1/p_0) \in \partial E_\mu$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal Topology InnerProductSpace SchwartzMap Real

/-! ### Geometric volume, scaling, and convolution lower-bound helpers -/

private noncomputable def eR4ProdT : R2 × R2 ≃ᵐ R4 :=
  (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ)
        (finSumFinEquiv (m := 2) (n := 2))).trans
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)))

private lemma eR4ProdT_apply (p : R2 × R2) : eR4ProdT p = joinR2 p.1 p.2 := by
  ext i
  fin_cases i
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0)) = joinR2 p.1 p.2 0
    rw [Equiv.piCongrLeft_sumInl]; simp
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1)) = joinR2 p.1 p.2 1
    rw [Equiv.piCongrLeft_sumInl]; simp
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0)) = joinR2 p.1 p.2 2
    rw [Equiv.piCongrLeft_sumInr]; simp
  · change Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2))
      ((Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (fun i ↦ p.1 i, fun j ↦ p.2 j))
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1)) = joinR2 p.1 p.2 3
    rw [Equiv.piCongrLeft_sumInr]; simp

private lemma volume_preserving_eR4ProdT :
    MeasurePreserving eR4ProdT (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  have h2 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) := h1.prod h1
  have h3 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have h4 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) (finSumFinEquiv (m := 2) (n := 2)))
      volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  have h5 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  exact h5.comp (h4.comp (h3.comp h2))

private lemma measurableSet_fiber_closedBall_R4 {E : Set R2} (hE : MeasurableSet E)
    {φ : R2 → R2} (hφ : ContinuousOn φ E) (r : ℝ) :
    MeasurableSet {x : R4 | fstR2 x ∈ E ∧ sndR2 x ∈ Metric.closedBall (φ (fstR2 x)) r} := by
  let S₁ : Set R4 := {x : R4 | fstR2 x ∈ E}
  have h1 : MeasurableSet S₁ := hE.preimage continuous_fstR2.measurable
  let f_diff : R4 → ℝ := fun x ↦ ‖sndR2 x - φ (fstR2 x)‖
  have hf_cont : ContinuousOn f_diff S₁ :=
    (continuous_sndR2.continuousOn.sub (hφ.comp continuous_fstR2.continuousOn fun _ hx ↦
      hx)).norm
  have hsub : MeasurableSet (Subtype.val '' ((S₁.domRestrict f_diff) ⁻¹' Iic r)) :=
    (MeasurableEmbedding.subtype_coe h1).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf_cont).measurable measurableSet_Iic)
  convert hsub using 1
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨⟨x, hx1⟩, ?_, rfl⟩
    simpa [f_diff, Set.domRestrict, Metric.mem_closedBall, dist_eq_norm] using hx2
  · rintro ⟨⟨y, hy⟩, hle, rfl⟩
    exact ⟨hy, by simpa [f_diff, Set.domRestrict, Metric.mem_closedBall, dist_eq_norm] using hle⟩

private lemma volume_fiber_closedBall_R4 {E : Set R2} (hE : MeasurableSet E)
    {φ : R2 → R2} (hφ : ContinuousOn φ E) {r : ℝ} :
    volume {x : R4 | fstR2 x ∈ E ∧ sndR2 x ∈ Metric.closedBall (φ (fstR2 x)) r} =
      volume E * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal π) := by
  let S : Set R4 := {x : R4 | fstR2 x ∈ E ∧ sndR2 x ∈ Metric.closedBall (φ (fstR2 x)) r}
  have hS_meas : MeasurableSet S := measurableSet_fiber_closedBall_R4 hE hφ r
  have hS_pre : eR4ProdT ⁻¹' S =
      {p : R2 × R2 | p.1 ∈ E ∧ p.2 ∈ Metric.closedBall (φ p.1) r} := by
    ext p; simp [S, eR4ProdT_apply]
  rw [← volume_preserving_eR4ProdT.measure_preimage hS_meas.nullMeasurableSet, hS_pre]
  have hpre_meas : MeasurableSet {p : R2 × R2 | p.1 ∈ E ∧ p.2 ∈ Metric.closedBall (φ p.1) r} := by
    rw [← hS_pre]
    exact eR4ProdT.measurable hS_meas
  rw [Measure.prod_apply hpre_meas]
  have heq_fn : (fun x' : R2 ↦ volume (Prod.mk x' ⁻¹'
      {p : R2 × R2 | p.1 ∈ E ∧ p.2 ∈ Metric.closedBall (φ p.1) r})) =
      E.indicator (fun _ ↦ ENNReal.ofReal r ^ 2 * ENNReal.ofReal π) := by
    ext x'
    by_cases hx' : x' ∈ E
    · rw [Set.indicator_of_mem hx']
      have hsec : Prod.mk x' ⁻¹'
          {p : R2 × R2 | p.1 ∈ E ∧ p.2 ∈ Metric.closedBall (φ p.1) r} =
          Metric.closedBall (φ x') r := by ext x''; simp [hx']
      rw [hsec, EuclideanSpace.volume_closedBall_fin_two]
    · rw [Set.indicator_of_notMem hx']
      have hsec : Prod.mk x' ⁻¹'
          {p : R2 × R2 | p.1 ∈ E ∧ p.2 ∈ Metric.closedBall (φ p.1) r} = ∅ := by
        ext x''; simp [hx']
      rw [hsec, measure_empty]
  rw [heq_fn, lintegral_indicator hE, setLIntegral_const, mul_comm]

private lemma volume_closedBall_R4 {r : ℝ} :
    volume (Metric.closedBall (0 : R4) r) =
      ENNReal.ofReal r ^ 4 * ENNReal.ofReal (π ^ 2 / 2) := by
  have h := InnerProductSpace.volume_closedBall_of_dim_even (E := R4) (k := 2)
    (by simp only [finrank_euclideanSpace_fin]) 0 r
  simpa [Nat.factorial] using h

private lemma le_of_rpow_le_rpow_smallT {c₀ C A B : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → c₀ * ε ^ A ≤ C * ε ^ B) : B ≤ A := by
  by_contra hlt
  push Not at hlt
  have hd : 0 < B - A := sub_pos.mpr hlt
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * (((n : ℝ) + 1) * (B - A))))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hd
        ).const_mul_atTop (Real.log_pos (by norm_num)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (C / c₀ + 1))
  let ε : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have h1 : c₀ * ε ^ A ≤ C * ε ^ B := h ε hε_pos hε_lt
  have hdiv : ε ^ (A - B) ≤ C / c₀ := by
    rw [Real.rpow_sub hε_pos, div_le_div_iff₀ (Real.rpow_pos_of_pos hε_pos B) hc₀]
    linarith
  have hpow2 : ε ^ (A - B) = Real.exp (Real.log 2 * (((N : ℝ) + 1) * (B - A))) := by
    dsimp only [ε]
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos two_pos, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  linarith [hN N le_rfl]

private noncomputable def rectBoxR4 (L : Fin 4 → ℝ) : Set R4 :=
  {ξ : R4 | ∀ i : Fin 4, ξ i ∈ Icc (-(L i)) (L i)}

private lemma measurableSet_rectBoxR4 (L : Fin 4 → ℝ) : MeasurableSet (rectBoxR4 L) := by
  have heq : rectBoxR4 L = ⋂ i : Fin 4, (fun ξ : R4 ↦ ξ i) ⁻¹' Icc (-(L i)) (L i) := by
    ext ξ; simp [rectBoxR4]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma volume_rectBoxR4 {L : Fin 4 → ℝ} (hL : ∀ i : Fin 4, 0 ≤ L i) :
    volume (rectBoxR4 L) = ENNReal.ofReal (∏ i : Fin 4, 2 * L i) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  have hbm := measurableSet_rectBoxR4 L
  have hpre : (WithLp.toLp 2) ⁻¹' rectBoxR4 L =
      Set.univ.pi (fun i : Fin 4 ↦ Icc (-(L i)) (L i)) := by
    ext v
    simp only [rectBoxR4, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [← hmp.measure_preimage hbm.nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Fin.prod_univ_four]
  have hpos : ∀ i : Fin 4, 0 ≤ 2 * L i := fun i ↦ mul_nonneg zero_le_two (hL i)
  rw [← ENNReal.ofReal_mul (hpos 0), ← ENNReal.ofReal_mul (mul_nonneg (hpos 0) (hpos 1)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hpos 0) (hpos 1)) (hpos 2))]

private lemma sectorV1_subset_sectorV_T {α₁ α₂ a b c d : ℝ} (hac : a < c) (hdb : d < b) :
    sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := by
  intro x hx
  rcases mem_sectorV1_iff.mp hx with ⟨s, hs, t, ht, rfl⟩
  exact mem_sectorV_iff.mpr ⟨s, ⟨lt_trans hac hs.1, lt_trans hs.2 hdb⟩, t, ht.1, rfl⟩

private lemma volume_sectorV1_eq_singularMeasure {φ : R2 → R2} {α₁ α₂ a b c d : ℝ}
    (hα₁ : 0 < α₁) (hac : a < c) (hdb : d < b)
    (hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b)) :
    singularMeasure φ α₁ α₂ c d univ = volume (sectorV1 α₁ α₂ c d) := by
  have hjoin : ContinuousOn (fun u : R2 ↦ joinR2 u (φ u)) (sectorV1 α₁ α₂ c d) :=
    continuous_joinR2.comp_continuousOn
      (continuousOn_id.prodMk (hφ_cont.mono (sectorV1_subset_sectorV_T hac hdb)))
  rw [singularMeasure_def, singularMeasureU_def,
    Measure.map_apply_of_aemeasurable
      (hjoin.aemeasurable (isOpen_sectorV1 hα₁.ne').measurableSet) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

private lemma re_measureConvolution_indicator_ge {φ : R2 → R2} {α₁ α₂ a b c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hac : a < c) (hdb : d < b)
    (hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b))
    {B : Set R4} (hB : MeasurableSet B) {U_x : Set R2} (hU_meas : MeasurableSet U_x)
    (hU_sub : U_x ⊆ sectorV1 α₁ α₂ c d) {x : R4}
    (hmem : ∀ u ∈ U_x, x - joinR2 u (φ u) ∈ B) :
    volume.real U_x ≤
      ‖measureConvolution (singularMeasure φ α₁ α₂ c d) (B.indicator (fun _ ↦ (1 : ℂ))) x‖ := by
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := sectorV1_subset_sectorV_T hac hdb
  have hV1_meas : MeasurableSet (sectorV1 α₁ α₂ c d) :=
    (isOpen_sectorV1 (α₂ := α₂) (c := c) (d := d) hα₁.ne').measurableSet
  let f : R4 → ℂ := B.indicator (fun _ ↦ (1 : ℂ))
  have hf_meas : StronglyMeasurable f := stronglyMeasurable_const.indicator hB
  have hconv_eq : measureConvolution μ f x = ∫ y in sectorV1 α₁ α₂ c d, f (x - joinR2 y (φ y)) := by
    rw [measureConvolution_apply]
    dsimp only [μ]
    rw [singularMeasure_def, integral_singularMeasureU (g := fun y : R4 ↦ f (x - y)) hV1_meas
      (hφ_cont.mono hV1_sub_V)
      (hf_meas.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable]
  have hV1_fin : volume (sectorV1 α₁ α₂ c d) < (∞ : ℝ≥0∞) := by
    rw [← volume_sectorV1_eq_singularMeasure hα₁ hac hdb hφ_cont]
    exact measure_lt_top _ _
  have : IsFiniteMeasure (volume.restrict (sectorV1 α₁ α₂ c d)) := ⟨by simpa⟩
  let g_real : R2 → ℝ := fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x - joinR2 y (φ y))
  have hjoin : ContinuousOn (fun y : R2 ↦ x - joinR2 y (φ y)) (sectorV1 α₁ α₂ c d) :=
    continuousOn_const.sub
      (continuous_joinR2.comp_continuousOn (continuousOn_id.prodMk (hφ_cont.mono hV1_sub_V)))
  have hg_int : IntegrableOn g_real (sectorV1 α₁ α₂ c d) volume := by
    have hg_meas : AEStronglyMeasurable g_real (volume.restrict (sectorV1 α₁ α₂ c d)) :=
      ((stronglyMeasurable_const.indicator hB).measurable.comp_aemeasurable
        (hjoin.aemeasurable hV1_meas)).aestronglyMeasurable
    exact (integrable_const (1 : ℝ)).mono' hg_meas (Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : x - joinR2 y (φ y) ∈ B <;> simp [g_real, hy])
  have hre_eq : (measureConvolution μ f x).re = ∫ y in sectorV1 α₁ α₂ c d, g_real y := by
    rw [hconv_eq]
    have hf_int_V1 : IntegrableOn (fun y : R2 ↦ f (x - joinR2 y (φ y)))
        (sectorV1 α₁ α₂ c d) volume := by
      refine hg_int.norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : x - joinR2 y (φ y) ∈ B <;> simp [f, g_real, hy])
      exact (hf_meas.measurable.comp_aemeasurable
        (hjoin.aemeasurable hV1_meas)).aestronglyMeasurable
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hf_int_V1]
    refine MeasureTheory.setIntegral_congr_fun hV1_meas fun y _ ↦ ?_
    by_cases hy : x - joinR2 y (φ y) ∈ B <;> simp [f, g_real, hy]
  have hint_ge : ∫ _ in U_x, (1 : ℝ) ≤ ∫ y in sectorV1 α₁ α₂ c d, g_real y := by
    calc ∫ _ in U_x, (1 : ℝ) = ∫ y in U_x, g_real y := by
          refine MeasureTheory.setIntegral_congr_fun hU_meas fun y hy ↦ ?_
          simp [g_real, hmem y hy]
      _ ≤ ∫ y in sectorV1 α₁ α₂ c d, g_real y :=
          MeasureTheory.setIntegral_mono_set hg_int
            (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Eventually.of_forall fun _ hy ↦ hU_sub hy)
  have hU_vol : ∫ _ in U_x, (1 : ℝ) = volume.real U_x := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  exact (hU_vol ▸ hint_ge).trans (hre_eq ▸ Complex.re_le_norm (measureConvolution μ f x))

private lemma convBound_of_mem_typeSetE {ν : Measure R4} {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ typeSetE ν) :
    ∃ C : ℝ, 0 < C ∧
      let p : ℝ≥0∞ := (ENNReal.ofReal invP)⁻¹
      let q : ℝ≥0∞ := (ENNReal.ofReal invQ)⁻¹
      1 ≤ p ∧ 1 ≤ q ∧ (p⁻¹).toReal = invP ∧ (q⁻¹).toReal = invQ ∧
        ∀ f : 𝓢(R4, ℂ),
          eLpNorm (measureConvolution ν (fun x ↦ f x)) q volume ≤
            ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume := by
  rw [mem_typeSetE_iff, hasConvBound_iff] at hmem
  rcases hmem with ⟨hinvP, hinvQ, C, hC, hconv_bd⟩
  exact ⟨C, hC, ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinvP.2),
    ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinvQ.2),
    by simp [inv_inv, ENNReal.toReal_ofReal hinvP.1],
    by simp [inv_inv, ENNReal.toReal_ofReal hinvQ.1], hconv_bd⟩

private lemma indicator_closedBall_props_R4 (r : ℝ) :
    StronglyMeasurable ((Metric.closedBall (0 : R4) r).indicator (fun _ ↦ (1 : ℂ))) ∧
      Integrable ((Metric.closedBall (0 : R4) r).indicator (fun _ ↦ (1 : ℂ))) volume ∧
      HasCompactSupport ((Metric.closedBall (0 : R4) r).indicator (fun _ ↦ (1 : ℂ))) :=
  ⟨stronglyMeasurable_const.indicator measurableSet_closedBall,
   (integrable_indicator_iff measurableSet_closedBall).mpr
     (integrableOn_const measure_closedBall_lt_top.ne),
   HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) r)
     fun _ hx ↦ by by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)⟩

/-! ### Proposition 1 (`\ref{prop restrict mu}`) and elementary $E_\mu$ bounds -/

/-- **Proposition 1 (`\ref{prop restrict mu}`)**: under hypotheses H1 and H2 on
$\varphi : V^{a,b} \to \mathbb{R}^2$ with $a < c < d < b$, if $(1/p, 1/q) \in E_\mu$, then
$$\frac{1}{q} \ge \frac{1}{p} - \frac{\alpha_1 + \alpha_2}{\alpha_1 + \alpha_2 + 2m}.$$ -/
theorem prop_restrict_mu {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ typeSetE (singularMeasure φ α₁ α₂ c d)) :
    invP - (α₁ + α₂) / (α₁ + α₂ + 2 * m) ≤ invQ := by
  obtain ⟨hα₁, hα₂, _, hm_le, hhom⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hm : 0 < m := by linarith
  have hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn
  obtain ⟨C, hC, hp1, hq1, hp_inv, hq_inv, hconv_bd⟩ := convBound_of_mem_typeSetE hmem
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure (singularMeasure φ α₁ α₂ c d) :=
    isFiniteMeasure_singularMeasure hα₁ hα₂
  let p : ℝ≥0∞ := (ENNReal.ofReal invP)⁻¹
  let q : ℝ≥0∞ := (ENNReal.ofReal invQ)⁻¹
  let s₁ : ℝ := c + (d - c) / 3
  let s₂ : ℝ := c + 2 * (d - c) / 3
  have hs₁_gt : c < s₁ := by dsimp [s₁]; linarith
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_lt : s₂ < d := by dsimp [s₂]; linarith
  let Q : Set R2 := {x : R2 | ∃ s ∈ Icc s₁ s₂, ∃ t ∈ Icc (1 / 2 : ℝ) 1,
    x = anisoDil α₁ α₂ t (vec2 1 s)}
  have hQ_sub_V : Q ⊆ sectorV α₁ α₂ a b := by
    intro x hx
    rcases hx with ⟨s, hs, t, ht, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_of_lt_of_le (lt_trans hac hs₁_gt) hs.1,
      lt_of_le_of_lt hs.2 (lt_trans hs₂_lt hdb)⟩, t, by linarith [ht.1], rfl⟩
  have hQ_compact : IsCompact Q := by
    have heq : Q = (fun p : ℝ × ℝ ↦ anisoDil α₁ α₂ p.2 (vec2 1 p.1)) ''
        (Icc s₁ s₂ ×ˢ Icc (1 / 2 : ℝ) 1) := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_image, mem_prod]
      exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨(s, t), ⟨hs, ht⟩, h.symm⟩,
        fun ⟨⟨s, t⟩, ⟨hs, ht⟩, h⟩ ↦ ⟨s, hs, t, ht, h.symm⟩⟩
    rw [heq]
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun p hp ↦ ?_
    have ht_pos : 0 < p.2 := by linarith [hp.2.1]
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ α₁ * 1) p :=
      ((Real.continuousAt_rpow_const p.2 α₁ (Or.inl ht_pos.ne')).comp
        continuous_snd.continuousAt).mul continuousAt_const
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ α₂ * q.1) p :=
      ((Real.continuousAt_rpow_const p.2 α₂ (Or.inl ht_pos.ne')).comp
        continuous_snd.continuousAt).mul continuous_fst.continuousAt
    have hfn : (fun q : ℝ × ℝ ↦ anisoDil α₁ α₂ q.2 (vec2 1 q.1)) =
        fun q : ℝ × ℝ ↦ vec2 (q.2 ^ α₁ * 1) (q.2 ^ α₂ * q.1) := by
      ext q; simp [anisoDil_def]
    rw [hfn]
    exact (continuous_vec2.continuousAt.comp (h1.prodMk h2)).continuousWithinAt
  obtain ⟨M', hM'⟩ := hQ_compact.exists_bound_of_continuousOn (hφ_cont.mono hQ_sub_V)
  let M : ℝ := max 1 M'
  let S_max : ℝ := max |s₁| |s₂| + 1
  have hQ_fin : volume Q ≠ (∞ : ℝ≥0∞) := hQ_compact.measure_lt_top.ne
  have hQ_pos : 0 < volume.real Q := by
    refine lt_of_lt_of_le
      (volume_real_sectorV1_subbox_pos hα₁ hα₂ hs₁_lt_s₂ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) ?_
    refine ENNReal.toReal_mono hQ_fin (measure_mono fun x ⟨s, hs, t, ht, hx⟩ ↦
      ⟨s, Ioo_subset_Icc_self hs, t, Ioo_subset_Icc_self ht, hx⟩)
  have hQ_coords : ∀ u ∈ Q, |u 0| ≤ 1 ∧ |u 1| ≤ S_max ∧ ‖φ u‖ ≤ M := by
    intro u hu
    rcases hu with ⟨s, hs, t, ht, hu_eq⟩
    subst hu_eq
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht1 : t ^ α₁ ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 hα₁.le
    have ht2 : t ^ α₂ ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 hα₂.le
    have hs_abs : |s| ≤ S_max := abs_le.mpr
      ⟨by linarith [hs.1, neg_abs_le s₁, le_max_left |s₁| |s₂|],
       by linarith [hs.2, le_abs_self s₂, le_max_right |s₁| |s₂|]⟩
    refine ⟨?_, ?_, (hM' _ ⟨s, hs, t, ht, rfl⟩).trans (le_max_right 1 M')⟩
    · simp only [anisoDil_apply_zero, vec2_apply_zero, mul_one,
        abs_of_pos (Real.rpow_pos_of_pos ht_pos α₁)]
      exact ht1
    · simp only [anisoDil_apply_one, vec2_apply_one, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ht_pos α₂)]
      nlinarith [abs_nonneg s, Real.rpow_pos_of_pos ht_pos α₂]
  have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := sectorV1_subset_sectorV_T hac hdb
  let K_vol : ℝ := 64 * S_max * (2 * M + 1) ^ 2
  have hK_vol_pos : 0 < K_vol := by dsimp [K_vol, S_max, M]; positivity
  let c₀ : ℝ := volume.real Q * (π * volume.real Q) ^ invQ
  have hc₀ : 0 < c₀ := mul_pos hQ_pos (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hQ_pos) _)
  have hstep_eps : ∀ δ : ℝ, 0 < δ → δ < 1 →
      c₀ * δ ^ (α₁ + α₂ + (α₁ + α₂ + 2 * m) * invQ) ≤
        (C * K_vol ^ invP) * δ ^ ((α₁ + α₂ + 2 * m) * invP) := by
    intro δ hδ _hδ1
    let L : Fin 4 → ℝ := ![2 * δ ^ α₁, 2 * S_max * δ ^ α₂,
      (2 * M + 1) * δ ^ m, (2 * M + 1) * δ ^ m]
    have hL_pos : ∀ i : Fin 4, 0 < L i := fun i ↦ by
      fin_cases i <;> dsimp [L, S_max, M] <;> positivity
    let R_δ : Set R4 := rectBoxR4 L
    let f_δ : R4 → ℂ := R_δ.indicator (fun _ ↦ (1 : ℂ))
    have hR_meas : MeasurableSet R_δ := measurableSet_rectBoxR4 L
    have hR_vol : volume R_δ = ENNReal.ofReal (K_vol * δ ^ (α₁ + α₂ + 2 * m)) := by
      rw [volume_rectBoxR4 (fun i ↦ (hL_pos i).le)]
      congr 1
      rw [Fin.prod_univ_four]
      simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hpow : δ ^ α₁ * δ ^ α₂ * δ ^ m * δ ^ m = δ ^ (α₁ + α₂ + 2 * m) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1; ring
      calc 2 * (2 * δ ^ α₁) * (2 * (2 * S_max * δ ^ α₂)) *
              (2 * ((2 * M + 1) * δ ^ m)) * (2 * ((2 * M + 1) * δ ^ m))
          = 64 * S_max * (2 * M + 1) ^ 2 * (δ ^ α₁ * δ ^ α₂ * δ ^ m * δ ^ m) := by ring
        _ = K_vol * δ ^ (α₁ + α₂ + 2 * m) := by rw [hpow]
    have hf_meas : StronglyMeasurable f_δ := stronglyMeasurable_const.indicator hR_meas
    have hf_int : Integrable f_δ volume :=
      (integrable_indicator_iff hR_meas).mpr (integrableOn_const (by
        rw [hR_vol]; exact ENNReal.ofReal_ne_top))
    have hf_cs : HasCompactSupport f_δ := by
      have hsub : Function.support f_δ ⊆
          Metric.closedBall (0 : R4) (L 0 + L 1 + L 2 + L 3 + 1) := by
        intro ξ hξ
        have hmem : ξ ∈ R_δ := by
          by_contra hnot; exact hξ (Set.indicator_of_notMem hnot _)
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsum : ‖ξ‖ ≤ |ξ 0| + |ξ 1| + |ξ 2| + |ξ 3| := by
          have hsq : ‖ξ‖ ^ 2 ≤ (|ξ 0| + |ξ 1| + |ξ 2| + |ξ 3|) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [Real.norm_eq_abs]
            nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg (ξ 2), abs_nonneg (ξ 3)]
          nlinarith [norm_nonneg ξ, abs_nonneg (ξ 0), abs_nonneg (ξ 1),
            abs_nonneg (ξ 2), abs_nonneg (ξ 3)]
        have h0 : |ξ 0| ≤ L 0 := abs_le.mpr ⟨by linarith [(hmem 0).1, hL_pos 0], (hmem 0).2⟩
        have h1 : |ξ 1| ≤ L 1 := abs_le.mpr ⟨by linarith [(hmem 1).1, hL_pos 1], (hmem 1).2⟩
        have h2 : |ξ 2| ≤ L 2 := abs_le.mpr ⟨by linarith [(hmem 2).1, hL_pos 2], (hmem 2).2⟩
        have h3 : |ξ 3| ≤ L 3 := abs_le.mpr ⟨by linarith [(hmem 3).1, hL_pos 3], (hmem 3).2⟩
        linarith
      exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _) hsub
    have hf_p : eLpNorm f_δ p volume =
        ENNReal.ofReal ((K_vol * δ ^ (α₁ + α₂ + 2 * m)) ^ invP) := by
      have hR_pos : 0 < volume R_δ := by
        rw [hR_vol]; exact ENNReal.ofReal_pos.mpr (mul_pos hK_vol_pos (Real.rpow_pos_of_pos hδ _))
      rw [eLpNorm_indicator_one_eq_R4 hR_meas hR_pos hp1, hp_inv, hR_vol,
        ENNReal.ofReal_rpow_of_pos (mul_pos hK_vol_pos (Real.rpow_pos_of_pos hδ _))]
    let E_δ : Set R2 := (anisoDil α₁ α₂ δ) '' Q
    have haniso_cont : Continuous (anisoDil α₁ α₂ δ) := by
      have heq : anisoDil α₁ α₂ δ = fun y : R2 ↦ vec2 (δ ^ α₁ * y 0) (δ ^ α₂ * y 1) := by
        ext y; rw [anisoDil_def]
      rw [heq]
      exact continuous_vec2.comp
        ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous))
    have hE_meas : MeasurableSet E_δ := (hQ_compact.image haniso_cont).measurableSet
    have hE_sub : E_δ ⊆ sectorV1 α₁ α₂ c d := by
      intro x ⟨y, ⟨s, hs, t, ht, hy⟩, hx⟩
      rw [← hx, hy, anisoDil_mul α₁ α₂ hδ (by linarith [ht.1])]
      exact mem_sectorV1_iff.mpr ⟨s, ⟨lt_of_lt_of_le hs₁_gt hs.1, lt_of_le_of_lt hs.2 hs₂_lt⟩,
        δ * t, ⟨mul_pos hδ (by linarith [ht.1]), by nlinarith [ht.2]⟩, rfl⟩
    have hE_vol : volume E_δ = ENNReal.ofReal (δ ^ (α₁ + α₂)) * volume Q :=
      volume_anisoDil_image hδ Q
    have hE_real : volume.real E_δ = volume.real Q * δ ^ (α₁ + α₂) := by
      have hQ_eq : volume Q = ENNReal.ofReal (volume.real Q) := (ENNReal.ofReal_toReal hQ_fin).symm
      rw [Measure.real, hE_vol, hQ_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
        ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hδ.le _) hQ_pos.le)]
      ring
    let A_δ : Set R4 := {x : R4 | fstR2 x ∈ E_δ ∧ sndR2 x ∈ Metric.closedBall (φ (fstR2 x)) (δ ^ m)}
    have hA_vol : volume A_δ = ENNReal.ofReal (π * volume.real Q * δ ^ (α₁ + α₂ + 2 * m)) := by
      rw [volume_fiber_closedBall_R4 hE_meas (hφ_cont.mono (hE_sub.trans hV1_sub_V)), hE_vol,
        show volume Q = ENNReal.ofReal (volume.real Q) from (ENNReal.ofReal_toReal hQ_fin).symm,
        ← ENNReal.ofReal_pow (Real.rpow_pos_of_pos hδ m).le,
        ← Real.rpow_natCast (δ ^ m) 2, ← Real.rpow_mul hδ.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδ.le _) hQ_pos.le)]
      congr 1
      rw [show (δ ^ (m * (2 : ℕ)) : ℝ) = δ ^ (2 * m) by congr 1; ring]
      calc δ ^ (α₁ + α₂) * volume.real Q * (δ ^ (2 * m) * π)
          = π * volume.real Q * (δ ^ (α₁ + α₂) * δ ^ (2 * m)) := by ring
        _ = π * volume.real Q * δ ^ (α₁ + α₂ + 2 * m) := by rw [← Real.rpow_add hδ]
    have hA_meas : MeasurableSet A_δ :=
      measurableSet_fiber_closedBall_R4 hE_meas (hφ_cont.mono (hE_sub.trans hV1_sub_V)) (δ ^ m)
    have hA_pos : 0 < volume A_δ := by
      rw [hA_vol]
      exact ENNReal.ofReal_pos.mpr (mul_pos (mul_pos Real.pi_pos hQ_pos)
        (Real.rpow_pos_of_pos hδ _))
    have hconv_ge : ∀ x ∈ A_δ, volume.real Q * δ ^ (α₁ + α₂) ≤ ‖measureConvolution μ f_δ x‖ := by
      intro x hx
      rcases hx with ⟨⟨u, huQ, hu_eq⟩, hx_ball⟩
      have hsub_R : ∀ y ∈ E_δ, x - joinR2 y (φ y) ∈ R_δ := by
        rintro y ⟨v, hvQ, rfl⟩
        have huc := hQ_coords u huQ
        have hvc := hQ_coords v hvQ
        have hφu : φ (fstR2 x) = δ ^ m • φ u := by
          rw [← hu_eq]; exact hhom u (hQ_sub_V huQ) δ hδ
        have hφy : φ (anisoDil α₁ α₂ δ v) = δ ^ m • φ v := hhom v (hQ_sub_V hvQ) δ hδ
        have h_snd_bd : ‖sndR2 x - φ (anisoDil α₁ α₂ δ v)‖ ≤ (2 * M + 1) * δ ^ m := by
          have htri : ‖sndR2 x - φ (anisoDil α₁ α₂ δ v)‖ ≤
              ‖sndR2 x - φ (fstR2 x)‖ + (‖φ (fstR2 x)‖ + ‖φ (anisoDil α₁ α₂ δ v)‖) := by
            have h1 := norm_sub_le (sndR2 x - φ (fstR2 x)) (φ (anisoDil α₁ α₂ δ v) - φ (fstR2 x))
            have h2 := norm_sub_le (φ (anisoDil α₁ α₂ δ v)) (φ (fstR2 x))
            have heq : sndR2 x - φ (anisoDil α₁ α₂ δ v) =
                (sndR2 x - φ (fstR2 x)) - (φ (anisoDil α₁ α₂ δ v) - φ (fstR2 x)) := by abel
            rw [heq]; linarith
          have h1 : ‖sndR2 x - φ (fstR2 x)‖ ≤ δ ^ m := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
          have h2 : ‖φ (fstR2 x)‖ ≤ M * δ ^ m := by
            rw [hφu, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hδ m).le, mul_comm]
            exact mul_le_mul_of_nonneg_right huc.2.2 (Real.rpow_pos_of_pos hδ m).le
          have h3 : ‖φ (anisoDil α₁ α₂ δ v)‖ ≤ M * δ ^ m := by
            rw [hφy, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hδ m).le, mul_comm]
            exact mul_le_mul_of_nonneg_right hvc.2.2 (Real.rpow_pos_of_pos hδ m).le
          linarith
        intro i
        fin_cases i
        · have hd : |(x - joinR2 (anisoDil α₁ α₂ δ v) (φ (anisoDil α₁ α₂ δ v))) 0| ≤
              2 * δ ^ α₁ := by
            rw [PiLp.sub_apply, joinR2_apply_zero,
              show x 0 = fstR2 x 0 by rw [fstR2_def, vec2_apply_zero],
              ← hu_eq, anisoDil_apply_zero, anisoDil_apply_zero, ← mul_sub, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hδ α₁)]
            have hdiff : |u 0 - v 0| ≤ 2 :=
              (abs_sub (u 0) (v 0)).trans (by linarith [huc.1, hvc.1])
            nlinarith [Real.rpow_pos_of_pos hδ α₁]
          exact abs_le.mp hd
        · have hd : |(x - joinR2 (anisoDil α₁ α₂ δ v) (φ (anisoDil α₁ α₂ δ v))) 1| ≤
              2 * S_max * δ ^ α₂ := by
            rw [PiLp.sub_apply, joinR2_apply_one,
              show x 1 = fstR2 x 1 by rw [fstR2_def, vec2_apply_one],
              ← hu_eq, anisoDil_apply_one, anisoDil_apply_one, ← mul_sub, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos hδ α₂)]
            have hdiff : |u 1 - v 1| ≤ 2 * S_max :=
              (abs_sub (u 1) (v 1)).trans (by linarith [huc.2.1, hvc.2.1])
            nlinarith [Real.rpow_pos_of_pos hδ α₂]
          exact abs_le.mp hd
        · have h2le : |(x - joinR2 (anisoDil α₁ α₂ δ v) (φ (anisoDil α₁ α₂ δ v))) 2| ≤
              (2 * M + 1) * δ ^ m := by
            rw [PiLp.sub_apply, joinR2_apply_two,
              show x 2 = sndR2 x 0 by rw [sndR2_def, vec2_apply_zero],
              ← PiLp.sub_apply]
            exact (PiLp.norm_apply_le (sndR2 x - φ (anisoDil α₁ α₂ δ v)) 0).trans h_snd_bd
          exact abs_le.mp h2le
        · have h3le : |(x - joinR2 (anisoDil α₁ α₂ δ v) (φ (anisoDil α₁ α₂ δ v))) 3| ≤
              (2 * M + 1) * δ ^ m := by
            rw [PiLp.sub_apply, joinR2_apply_three,
              show x 3 = sndR2 x 1 by rw [sndR2_def, vec2_apply_one],
              ← PiLp.sub_apply]
            exact (PiLp.norm_apply_le (sndR2 x - φ (anisoDil α₁ α₂ δ v)) 1).trans h_snd_bd
          exact abs_le.mp h3le
      exact hE_real ▸ re_measureConvolution_indicator_ge hα₁ hα₂ hac hdb hφ_cont
        hR_meas hE_meas hE_sub hsub_R
    have hupper := eLpNorm_measureConvolution_le_of_hasConvBound hp1
      (by simpa [μ] using hconv_bd) hf_meas hf_int hf_cs
    have hlower : ENNReal.ofReal (volume.real Q * δ ^ (α₁ + α₂)) *
        (volume A_δ) ^ (q⁻¹).toReal ≤ eLpNorm (measureConvolution μ f_δ) q volume := by
      refine eLpNorm_ge_of_ae_on_set_R4 hq1 hA_meas hA_pos (by positivity) ?_
      rw [ae_restrict_iff' hA_meas]
      exact Filter.Eventually.of_forall hconv_ge
    have hcomb := hlower.trans (hupper.trans_eq (by rw [hf_p]))
    have hpos1 : 0 < volume.real Q * δ ^ (α₁ + α₂) :=
      mul_pos hQ_pos (Real.rpow_pos_of_pos hδ _)
    have hpos2 : 0 < π * volume.real Q * δ ^ (α₁ + α₂ + 2 * m) :=
      mul_pos (mul_pos Real.pi_pos hQ_pos) (Real.rpow_pos_of_pos hδ _)
    have hpos3 : 0 < K_vol * δ ^ (α₁ + α₂ + 2 * m) :=
      mul_pos hK_vol_pos (Real.rpow_pos_of_pos hδ _)
    rw [hq_inv, hA_vol, ENNReal.ofReal_rpow_of_pos hpos2, ← ENNReal.ofReal_mul hpos1.le,
      ← ENNReal.ofReal_mul hC.le] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.rpow_nonneg hpos3.le _))).mp
      hcomb
    have hlhs : volume.real Q * δ ^ (α₁ + α₂) *
          (π * volume.real Q * δ ^ (α₁ + α₂ + 2 * m)) ^ invQ =
        c₀ * δ ^ (α₁ + α₂ + (α₁ + α₂ + 2 * m) * invQ) := by
      rw [Real.mul_rpow (mul_pos Real.pi_pos hQ_pos).le (Real.rpow_pos_of_pos hδ _).le,
        ← Real.rpow_mul hδ.le, ← mul_assoc, mul_assoc (volume.real Q),
        Real.rpow_add hδ (α₁ + α₂) ((α₁ + α₂ + 2 * m) * invQ)]
      dsimp only [c₀]; ring
    have hrhs : C * (K_vol * δ ^ (α₁ + α₂ + 2 * m)) ^ invP =
        (C * K_vol ^ invP) * δ ^ ((α₁ + α₂ + 2 * m) * invP) := by
      rw [Real.mul_rpow hK_vol_pos.le (Real.rpow_pos_of_pos hδ _).le, ← Real.rpow_mul hδ.le]
      ring
    rwa [hlhs, hrhs] at hreal
  have hAB := le_of_rpow_le_rpow_smallT hc₀ hstep_eps
  rw [sub_le_iff_le_add]
  have hden : 0 < α₁ + α₂ + 2 * m := by linarith
  rw [← mul_le_mul_iff_right₀ hden, mul_add, mul_div_cancel₀ _ hden.ne']
  linarith

/-- Counterexample refuting the misprinted radius $\delta$ (in place of $\delta^m$) in the
definition of $A_\delta$ in the proof of Proposition 1 (`main.tex` lines 996, 1005, and 1011):
when $m > 1$, for every sufficiently small $\delta > 0$ there exists $(x', x'') \in E_\delta \times
\mathbb{R}^2$ with $\|x'' - \varphi(x')\| \le \delta$ such that $(x' - y, x'' - \varphi(y)) \notin
R_\delta$ for every $y \in E_\delta$ (refuting line 1005), and the volume of the misprinted set
$A_\delta^{\mathrm{misprint}}$ equals $\pi |Q| \delta^{\alpha_1 + \alpha_2 + 2}$ rather than
$C \delta^{\alpha_1 + \alpha_2 + 2m}$ (refuting line 1011). -/
theorem prop_restrict_mu_A_delta_counterexample {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) (hm1 : 1 < m) :
    let s₁ : ℝ := c + (d - c) / 3
    let s₂ : ℝ := c + 2 * (d - c) / 3
    let Q : Set R2 :=
      {x : R2 | ∃ s ∈ Icc s₁ s₂, ∃ t ∈ Icc (1 / 2 : ℝ) 1, x = anisoDil α₁ α₂ t (vec2 1 s)}
    let M : ℝ := sSup ((fun x : R2 ↦ ‖φ x‖) '' Q)
    let R_δ : ℝ → Set R4 := fun δ ↦
      {ξ : R4 | |ξ 0| < 2 * δ ^ α₁ ∧ |ξ 1| < 2 * δ ^ α₂ ∧
        |ξ 2| < (2 * M + 1) * δ ^ m ∧ |ξ 3| < (2 * M + 1) * δ ^ m}
    let E_δ : ℝ → Set R2 := fun δ ↦ (anisoDil α₁ α₂ δ) '' Q
    let A_δ_misprint : ℝ → Set R4 := fun δ ↦
      {x : R4 | fstR2 x ∈ E_δ δ ∧ sndR2 x ∈ Metric.closedBall (φ (fstR2 x)) δ}
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      (∃ x' ∈ E_δ δ, ∃ x'' : R2,
        joinR2 x' x'' ∈ A_δ_misprint δ ∧
          ∀ y ∈ E_δ δ, joinR2 x' x'' - joinR2 y (φ y) ∉ R_δ δ) ∧
        volume.real (A_δ_misprint δ) = π * volume.real Q * δ ^ (α₁ + α₂ + 2) := by
  obtain ⟨hα₁, hα₂, _, _, hhom⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn
  dsimp only
  let s₁ : ℝ := c + (d - c) / 3
  let s₂ : ℝ := c + 2 * (d - c) / 3
  let Q : Set R2 :=
    {x : R2 | ∃ s ∈ Icc s₁ s₂, ∃ t ∈ Icc (1 / 2 : ℝ) 1, x = anisoDil α₁ α₂ t (vec2 1 s)}
  have hs₁_gt : c < s₁ := by dsimp [s₁]; linarith
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_lt : s₂ < d := by dsimp [s₂]; linarith
  have hQ_sub_V : Q ⊆ sectorV α₁ α₂ a b := by
    rintro x ⟨s, hs, t, ht, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_of_lt_of_le (lt_trans hac hs₁_gt) hs.1,
      lt_of_le_of_lt hs.2 (lt_trans hs₂_lt hdb)⟩, t, by linarith [ht.1], rfl⟩
  have hQ_compact : IsCompact Q := by
    have heq : Q = (fun p : ℝ × ℝ ↦ anisoDil α₁ α₂ p.2 (vec2 1 p.1)) ''
        (Icc s₁ s₂ ×ˢ Icc (1 / 2 : ℝ) 1) := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_image, mem_prod]
      exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨(s, t), ⟨hs, ht⟩, h.symm⟩,
        fun ⟨⟨s, t⟩, ⟨hs, ht⟩, h⟩ ↦ ⟨s, hs, t, ht, h.symm⟩⟩
    rw [heq]
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun p hp ↦ ?_
    have ht_pos : 0 < p.2 := by linarith [hp.2.1]
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ α₁ * 1) p :=
      ((Real.continuousAt_rpow_const p.2 α₁ (Or.inl ht_pos.ne')).comp
        continuous_snd.continuousAt).mul continuousAt_const
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ α₂ * q.1) p :=
      ((Real.continuousAt_rpow_const p.2 α₂ (Or.inl ht_pos.ne')).comp
        continuous_snd.continuousAt).mul continuous_fst.continuousAt
    have hfn : (fun q : ℝ × ℝ ↦ anisoDil α₁ α₂ q.2 (vec2 1 q.1)) =
        fun q : ℝ × ℝ ↦ vec2 (q.2 ^ α₁ * 1) (q.2 ^ α₂ * q.1) := by
      ext q; simp [anisoDil_def]
    rw [hfn]
    exact (continuous_vec2.continuousAt.comp (h1.prodMk h2)).continuousWithinAt
  have hu₀_mem : vec2 1 s₁ ∈ Q :=
    ⟨s₁, ⟨le_rfl, hs₁_lt_s₂.le⟩, 1, ⟨by norm_num, le_rfl⟩, (anisoDil_one α₁ α₂ _).symm⟩
  let S_img : Set ℝ := (fun x : R2 ↦ ‖φ x‖) '' Q
  have hS_comp : IsCompact S_img := hQ_compact.image_of_continuousOn (hφ_cont.mono hQ_sub_V).norm
  have hS_bdd : BddAbove S_img := hS_comp.bddAbove
  let M : ℝ := sSup S_img
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg (φ (vec2 1 s₁))) (le_csSup hS_bdd ⟨vec2 1 s₁, hu₀_mem, rfl⟩)
  have hM_ge : ∀ u ∈ Q, ‖φ u‖ ≤ M := fun u hu ↦ le_csSup hS_bdd ⟨u, hu, rfl⟩
  have hQ_fin : volume Q ≠ (∞ : ℝ≥0∞) := hQ_compact.measure_lt_top.ne
  let δ₀ : ℝ := (4 * M + 2) ^ (-(1 / (m - 1)))
  have hbase_pos : 0 < 4 * M + 2 := by linarith
  have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos hbase_pos _
  refine ⟨δ₀, hδ₀, fun δ ⟨hδ, hδ_lt⟩ ↦ ?_⟩
  have hm_sub : 0 < m - 1 := sub_pos.mpr hm1
  have hpow_lt : δ ^ (m - 1) < (4 * M + 2)⁻¹ := by
    calc δ ^ (m - 1) < δ₀ ^ (m - 1) := Real.rpow_lt_rpow hδ.le hδ_lt hm_sub
      _ = (4 * M + 2) ^ (-(1 / (m - 1)) * (m - 1)) := by
          dsimp [δ₀]; rw [← Real.rpow_mul hbase_pos.le]
      _ = (4 * M + 2) ^ (-1 : ℝ) := by congr 1; field_simp [hm_sub.ne']
      _ = (4 * M + 2)⁻¹ := Real.rpow_neg_one _
  have hmul_lt : (4 * M + 2) * δ ^ m < δ := by
    have hpow_m : δ ^ m = δ * δ ^ (m - 1) := by
      conv_lhs => rw [show m = 1 + (m - 1) by ring]
      rw [Real.rpow_add hδ, Real.rpow_one]
    rw [hpow_m]
    calc (4 * M + 2) * (δ * δ ^ (m - 1))
        = δ * ((4 * M + 2) * δ ^ (m - 1)) := by ring
      _ < δ * ((4 * M + 2) * (4 * M + 2)⁻¹) := by
          gcongr
      _ = δ := by rw [mul_inv_cancel₀ hbase_pos.ne', mul_one]
  refine ⟨?_, ?_⟩
  · let x' : R2 := anisoDil α₁ α₂ δ (vec2 1 s₁)
    let x'' : R2 := φ x' + vec2 δ 0
    refine ⟨x', ⟨vec2 1 s₁, hu₀_mem, rfl⟩, x'', ⟨?_, ?_⟩, ?_⟩
    · rw [fstR2_joinR2]
      exact ⟨vec2 1 s₁, hu₀_mem, rfl⟩
    · rw [fstR2_joinR2, sndR2_joinR2, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖vec2 δ 0‖ ^ 2 = δ ^ 2 := by rw [norm_sq_vec2]; ring
      nlinarith [norm_nonneg (vec2 δ 0)]
    · intro y ⟨v, hvQ, hy_eq⟩ hR
      have hφx' : φ x' = δ ^ m • φ (vec2 1 s₁) := hhom (vec2 1 s₁) (hQ_sub_V hu₀_mem) δ hδ
      have hφy : φ y = δ ^ m • φ v := by rw [← hy_eq]; exact hhom v (hQ_sub_V hvQ) δ hδ
      have h2_lt := hR.2.2.1
      have hcoord2 : (joinR2 x' x'' - joinR2 y (φ y)) 2 =
          δ + δ ^ m * (φ (vec2 1 s₁) 0 - φ v 0) := by
        rw [PiLp.sub_apply, joinR2_apply_two, joinR2_apply_two]
        simp only [x'', hφx', hφy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          vec2_apply_zero]
        ring
      have hbd_u : |φ (vec2 1 s₁) 0| ≤ M :=
        (PiLp.norm_apply_le (φ (vec2 1 s₁)) 0).trans (hM_ge _ hu₀_mem)
      have hbd_v : |φ v 0| ≤ M :=
        (PiLp.norm_apply_le (φ v) 0).trans (hM_ge _ hvQ)
      have hdiff_bd : |φ (vec2 1 s₁) 0 - φ v 0| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith)
      have hterm_bd : |δ ^ m * (φ (vec2 1 s₁) 0 - φ v 0)| ≤ 2 * M * δ ^ m := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ m)]
        nlinarith [Real.rpow_pos_of_pos hδ m]
      rw [hcoord2] at h2_lt
      have htri : δ - 2 * M * δ ^ m ≤ |δ + δ ^ m * (φ (vec2 1 s₁) 0 - φ v 0)| := by
        have h1 := abs_sub_abs_le_abs_sub δ (-(δ ^ m * (φ (vec2 1 s₁) 0 - φ v 0)))
        rw [sub_neg_eq_add, abs_neg, abs_of_pos hδ] at h1
        linarith
      have hδm_pos : 0 < δ ^ m := Real.rpow_pos_of_pos hδ m
      linarith
  · have haniso_cont : Continuous (anisoDil α₁ α₂ δ) := by
      have heq : anisoDil α₁ α₂ δ = fun y : R2 ↦ vec2 (δ ^ α₁ * y 0) (δ ^ α₂ * y 1) := by
        ext y; rw [anisoDil_def]
      rw [heq]
      exact continuous_vec2.comp
        ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous))
    have hE_meas : MeasurableSet ((anisoDil α₁ α₂ δ) '' Q) :=
      (hQ_compact.image haniso_cont).measurableSet
    have hE_sub : (anisoDil α₁ α₂ δ) '' Q ⊆ sectorV α₁ α₂ a b := by
      rintro x ⟨y, hyQ, rfl⟩
      exact (anisoDil_mem_sectorV_iff hδ y).mpr (hQ_sub_V hyQ)
    have hE_vol : volume ((anisoDil α₁ α₂ δ) '' Q) = ENNReal.ofReal (δ ^ (α₁ + α₂)) * volume Q :=
      volume_anisoDil_image hδ Q
    have hA_vol := volume_fiber_closedBall_R4 hE_meas (hφ_cont.mono hE_sub) (r := δ)
    have hQ_eq : volume Q = ENNReal.ofReal (volume.real Q) :=
      (ENNReal.ofReal_toReal hQ_fin).symm
    rw [hE_vol, hQ_eq, ← ENNReal.ofReal_pow hδ.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
      ← ENNReal.ofReal_mul (pow_nonneg hδ.le 2),
      ← ENNReal.ofReal_mul (by dsimp [Measure.real]; positivity)] at hA_vol
    rw [Measure.real, hA_vol, ENNReal.toReal_ofReal (by positivity)]
    have hpow2 : δ ^ (α₁ + α₂) * δ ^ (2 : ℕ) = δ ^ (α₁ + α₂ + 2) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
      norm_cast
    calc (δ ^ (α₁ + α₂) * volume.real Q) * (δ ^ 2 * π)
        = π * volume.real Q * (δ ^ (α₁ + α₂) * δ ^ (2 : ℕ)) := by ring
      _ = π * volume.real Q * δ ^ (α₁ + α₂ + 2) := by rw [hpow2]

theorem typeSetE_invQ_le_invP {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ typeSetE (singularMeasure φ α₁ α₂ c d)) :
    invQ ≤ invP := by
  obtain ⟨hα₁, hα₂, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn
  obtain ⟨R_u, M_φ, hRu, hMφ, hbd_V1⟩ := exists_bound_norm_on_sectorV1 hac hcd.le hdb hH1 hH2
  let R₀ : ℝ := R_u + M_φ + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  obtain ⟨C, hC, hp1, hq1, hp_inv, hq_inv, hconv_bd⟩ := convBound_of_mem_typeSetE hmem
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  have hvol_eq : μ univ = volume (sectorV1 α₁ α₂ c d) :=
    volume_sectorV1_eq_singularMeasure hα₁ hac hdb hφ_cont
  have hμ_pos : 0 < μ.real univ := by
    have hsub_pos := volume_real_sectorV1_subbox_pos hα₁ hα₂ hcd (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hsub_le : volume {x : R2 | ∃ s ∈ Ioo c d, ∃ t ∈ Ioo (1 / 2 : ℝ) 1,
        x = anisoDil α₁ α₂ t (vec2 1 s)} ≤ volume (sectorV1 α₁ α₂ c d) :=
      measure_mono fun x ⟨s, hs, t, ht, hx⟩ ↦
        mem_sectorV1_iff.mpr ⟨s, hs, t, ⟨by linarith [ht.1], ht.2⟩, hx⟩
    have hV1_fin : volume (sectorV1 α₁ α₂ c d) ≠ ∞ := by
      rw [← hvol_eq]; exact measure_ne_top μ univ
    exact lt_of_lt_of_le hsub_pos (by
      simpa [Measure.real, hvol_eq] using ENNReal.toReal_mono hV1_fin hsub_le)
  have hV1_real_eq : volume.real (sectorV1 α₁ α₂ c d) = μ.real univ := by
    simp [Measure.real, hvol_eq]
  let p : ℝ≥0∞ := (ENNReal.ofReal invP)⁻¹
  let q : ℝ≥0∞ := (ENNReal.ofReal invQ)⁻¹
  let c₄ : ℝ := π ^ 2 / 2
  have hc₄ : 0 < c₄ := by dsimp [c₄]; positivity
  let c₀ : ℝ := μ.real univ * (c₄ * R₀ ^ 4) ^ invQ
  have hc₀ : 0 < c₀ := mul_pos hμ_pos (Real.rpow_pos_of_pos (mul_pos hc₄ (by positivity)) _)
  let C' : ℝ := C * (c₄ * (2 * R₀) ^ 4) ^ invP
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      c₀ * ε ^ (-4 * invQ) ≤ C' * ε ^ (-4 * invP) := by
    intro ε hε hε1
    let R : ℝ := 2 * R₀ * ε⁻¹
    have hR : 2 * R₀ ≤ R := by
      dsimp only [R]; exact le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hε).mpr hε1.le)
    let B_R : Set R4 := Metric.closedBall 0 R
    let f_R : R4 → ℂ := B_R.indicator (fun _ ↦ (1 : ℂ))
    obtain ⟨hf_meas, hf_int, hf_cs⟩ := indicator_closedBall_props_R4 R
    have hBR_vol : volume B_R = ENNReal.ofReal (c₄ * R ^ 4) := by
      rw [volume_closedBall_R4, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hf_p : eLpNorm f_R p volume = ENNReal.ofReal ((c₄ * R ^ 4) ^ invP) := by
      have hpos : 0 < volume B_R := by rw [hBR_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
      rw [eLpNorm_indicator_one_eq_R4 measurableSet_closedBall hpos hp1, hp_inv, hBR_vol,
        ENNReal.ofReal_rpow_of_pos (by positivity)]
    let S_R : Set R4 := Metric.closedBall 0 (R / 2)
    have hSR_vol : volume S_R = ENNReal.ofReal (c₄ * (R / 2) ^ 4) := by
      rw [volume_closedBall_R4, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hSR_pos : 0 < volume S_R := by rw [hSR_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hconv_ge : ∀ x ∈ S_R, μ.real univ ≤ ‖measureConvolution μ f_R x‖ := fun x hx ↦ by
      have hx_norm : ‖x‖ ≤ R / 2 := by simpa [S_R, Metric.mem_closedBall, dist_zero_right] using hx
      have hmem_BR : ∀ u ∈ sectorV1 α₁ α₂ c d, x - joinR2 u (φ u) ∈ B_R := fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hu_bd := hbd_V1 u hu
        have hj_le : ‖joinR2 u (φ u)‖ ≤ R₀ := by
          have hsq : ‖joinR2 u (φ u)‖ ^ 2 ≤ (R_u + M_φ) ^ 2 := by
            rw [norm_sq_joinR2]
            have h1 : ‖u‖ ^ 2 ≤ R_u ^ 2 := by nlinarith [norm_nonneg u]
            have h2 : ‖φ u‖ ^ 2 ≤ M_φ ^ 2 := by nlinarith [norm_nonneg (φ u)]
            nlinarith
          nlinarith [norm_nonneg (joinR2 u (φ u))]
        have htri : ‖x - joinR2 u (φ u)‖ ≤ ‖x‖ + ‖joinR2 u (φ u)‖ := norm_sub_le _ _
        linarith
      exact hV1_real_eq ▸ re_measureConvolution_indicator_ge hα₁ hα₂ hac hdb hφ_cont
        measurableSet_closedBall
        (isOpen_sectorV1 (α₂ := α₂) (c := c) (d := d) hα₁.ne').measurableSet
        Subset.rfl hmem_BR
    have hupper := eLpNorm_measureConvolution_le_of_hasConvBound hp1
      (by simpa [μ] using hconv_bd) hf_meas hf_int hf_cs
    have hlower : ENNReal.ofReal (μ.real univ) * (volume S_R) ^ (q⁻¹).toReal ≤
        eLpNorm (measureConvolution μ f_R) q volume := by
      refine eLpNorm_ge_of_ae_on_set_R4 hq1 measurableSet_closedBall hSR_pos hμ_pos.le ?_
      rw [ae_restrict_iff' measurableSet_closedBall]
      exact Filter.Eventually.of_forall hconv_ge
    have hcomb := hlower.trans (hupper.trans_eq (by rw [hf_p]))
    rw [hq_inv, hSR_vol, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul hμ_pos.le, ← ENNReal.ofReal_mul hC.le] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (by positivity))).mp hcomb
    have hR2 : R / 2 = R₀ * ε⁻¹ := by dsimp only [R]; ring
    have hpow_m4 : ∀ a : ℝ, (ε⁻¹ ^ 4) ^ a = ε ^ (-4 * a) := fun a ↦ by
      rw [← Real.rpow_natCast (ε⁻¹) 4, ← Real.rpow_mul (inv_nonneg.mpr hε.le),
        ← Real.rpow_neg_one ε, ← Real.rpow_mul hε.le]
      congr 1; simp
    have hlhs : μ.real univ * (c₄ * (R / 2) ^ 4) ^ invQ = c₀ * ε ^ (-4 * invQ) := by
      rw [hR2, mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), hpow_m4]
      dsimp only [c₀]; ring
    have hrhs : C * (c₄ * R ^ 4) ^ invP = C' * ε ^ (-4 * invP) := by
      dsimp only [R]
      rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), hpow_m4]
      dsimp only [C']; ring
    rwa [hlhs, hrhs] at hreal
  have hAB := le_of_rpow_le_rpow_smallT hc₀ hstep
  linarith

theorem typeSetE_two_mul_invP_sub_one_le_invQ {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ typeSetE (singularMeasure φ α₁ α₂ c d)) :
    2 * invP - 1 ≤ invQ := by
  obtain ⟨hα₁, hα₂, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hφ_cd1 : ContDiffOn ℝ 1 φ (sectorV α₁ α₂ a b) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).of_le (by simp)
  have hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b) := hφ_cd1.continuousOn
  have hV1_sub_V : sectorV1 α₁ α₂ c d ⊆ sectorV α₁ α₂ a b := sectorV1_subset_sectorV_T hac hdb
  obtain ⟨C, hC, hp1, hq1, hp_inv, hq_inv, hconv_bd⟩ := convBound_of_mem_typeSetE hmem
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure (singularMeasure φ α₁ α₂ c d) :=
    isFiniteMeasure_singularMeasure hα₁ hα₂
  let p : ℝ≥0∞ := (ENNReal.ofReal invP)⁻¹
  let q : ℝ≥0∞ := (ENNReal.ofReal invQ)⁻¹
  let x₀ : R2 := anisoDil α₁ α₂ (1 / 2) (vec2 1 ((c + d) / 2))
  have hx₀ : x₀ ∈ sectorV1 α₁ α₂ c d :=
    mem_sectorV1_iff.mpr ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, 1 / 2,
      ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨r₁, hr₁, hball_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_sectorV1 (α₂ := α₂) (c := c) (d := d) hα₁.ne') x₀ hx₀
  let r₀ : ℝ := min 1 (r₁ / 2)
  have hr₀ : 0 < r₀ := lt_min one_pos (half_pos hr₁)
  have hcb_sub : Metric.closedBall x₀ r₀ ⊆ sectorV1 α₁ α₂ c d :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))).trans
      hball_sub
  have hfderiv_cont : ContinuousOn (fderiv ℝ φ) (sectorV α₁ α₂ a b) :=
    hφ_cd1.continuousOn_fderiv_of_isOpen (isOpen_sectorV hα₁.ne') le_rfl
  obtain ⟨L', hL'⟩ := (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn
    (hfderiv_cont.mono (hcb_sub.trans hV1_sub_V))
  let L : ℝ := max 1 L'
  have hL1 : 1 ≤ L := le_max_left 1 L'
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hφ_lip : ∀ u ∈ Metric.closedBall x₀ r₀, ∀ v ∈ Metric.closedBall x₀ r₀,
      ‖φ v - φ u‖ ≤ L * ‖v - u‖ := by
    intro u hu v hv
    refine (convex_closedBall x₀ r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fderiv ℝ φ) (fun w hw ↦ ?_) (fun w hw ↦ ?_) hu hv
    · have hwV : w ∈ sectorV α₁ α₂ a b := hV1_sub_V (hcb_sub hw)
      exact ((hφ_cd1.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_sectorV hα₁.ne').mem_nhds hwV)).hasFDerivAt.hasFDerivWithinAt
    · exact (hL' w hw).trans (le_max_right 1 L')
  let c₄ : ℝ := π ^ 2 / 2
  let c₀ : ℝ := (π / (16 * L ^ 2)) * (π ^ 2 * (r₀ / 2) ^ 2 / 16) ^ invQ
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let c_lhs : ℝ := c₀ * r₀ ^ (2 + 2 * invQ)
  have hc_lhs : 0 < c_lhs := by dsimp [c_lhs]; positivity
  let C' : ℝ := C * c₄ ^ invP * r₀ ^ (4 * invP)
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      c_lhs * ε ^ (2 + 2 * invQ) ≤ C' * ε ^ (4 * invP) := by
    intro ε hε hε1
    let δ : ℝ := r₀ * ε
    have hδ : 0 < δ := mul_pos hr₀ hε
    have hδ_lt : δ < r₀ := by simpa [δ] using mul_lt_of_lt_one_right hr₀ hε1
    let B_δ : Set R4 := Metric.closedBall 0 δ
    let f_δ : R4 → ℂ := B_δ.indicator (fun _ ↦ (1 : ℂ))
    obtain ⟨hf_meas, hf_int, hf_cs⟩ := indicator_closedBall_props_R4 δ
    have hBδ_vol : volume B_δ = ENNReal.ofReal (c₄ * δ ^ 4) := by
      rw [volume_closedBall_R4, ← ENNReal.ofReal_pow hδ.le,
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hf_p : eLpNorm f_δ p volume = ENNReal.ofReal ((c₄ * δ ^ 4) ^ invP) := by
      have hpos : 0 < volume B_δ := by rw [hBδ_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
      rw [eLpNorm_indicator_one_eq_R4 measurableSet_closedBall hpos hp1, hp_inv, hBδ_vol,
        ENNReal.ofReal_rpow_of_pos (by positivity)]
    let S_δ : Set R4 := {x : R4 | fstR2 x ∈ Metric.ball x₀ (r₀ / 2) ∧
      sndR2 x ∈ Metric.closedBall (φ (fstR2 x)) (δ / 4)}
    have hball_sub_V : Metric.ball x₀ (r₀ / 2) ⊆ sectorV α₁ α₂ a b :=
      (Metric.ball_subset_ball (by linarith)).trans
        ((Metric.ball_subset_closedBall).trans (hcb_sub.trans hV1_sub_V))
    have hS_vol : volume S_δ = ENNReal.ofReal ((π ^ 2 * (r₀ / 2) ^ 2 / 16) * δ ^ 2) := by
      rw [volume_fiber_closedBall_R4 Metric.isOpen_ball.measurableSet (hφ_cont.mono hball_sub_V),
        EuclideanSpace.volume_ball_fin_two,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hS_meas : MeasurableSet S_δ :=
      measurableSet_fiber_closedBall_R4 Metric.isOpen_ball.measurableSet
        (hφ_cont.mono hball_sub_V) (δ / 4)
    have hS_pos : 0 < volume S_δ := by rw [hS_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hconv_ge : ∀ x ∈ S_δ, (π / (16 * L ^ 2)) * δ ^ 2 ≤ ‖measureConvolution μ f_δ x‖ := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩
      have hx1_norm : ‖fstR2 x - x₀‖ < r₀ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx1
      have hx1_cb : fstR2 x ∈ Metric.closedBall x₀ r₀ :=
        Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
      have hx2_norm : ‖sndR2 x - φ (fstR2 x)‖ ≤ δ / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx2
      let U_x : Set R2 := Metric.ball (fstR2 x) (δ / (4 * L))
      have hU_sub_cb : U_x ⊆ Metric.closedBall x₀ r₀ := fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hu1 : ‖u - fstR2 x‖ < δ / (4 * L) := by
          simpa [U_x, Metric.mem_ball, dist_eq_norm] using hu
        have htri : ‖u - x₀‖ ≤ ‖u - fstR2 x‖ + ‖fstR2 x - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (u - fstR2 x) (fstR2 x - x₀)
        have hdiv : δ / (4 * L) ≤ r₀ / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          nlinarith [hδ_lt, hL1]
        linarith
      have hU_sub_V1 : U_x ⊆ sectorV1 α₁ α₂ c d := hU_sub_cb.trans hcb_sub
      have hmem_B : ∀ u ∈ U_x, x - joinR2 u (φ u) ∈ B_δ := fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hu1 : ‖u - fstR2 x‖ < δ / (4 * L) := by
          simpa [U_x, Metric.mem_ball, dist_eq_norm] using hu
        have hu_le4 : ‖fstR2 x - u‖ ≤ δ / 4 := by
          rw [norm_sub_rev]
          have hdiv : δ / (4 * L) ≤ δ / 4 :=
            div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
          linarith
        have hlip := hφ_lip u (hU_sub_cb hu) (fstR2 x) hx1_cb
        have hφ_le : ‖φ (fstR2 x) - φ u‖ ≤ δ / 4 := by
          have h1 : L * ‖fstR2 x - u‖ < L * (δ / (4 * L)) :=
            mul_lt_mul_of_pos_left (by rwa [norm_sub_rev]) hL_pos
          have h2 : L * (δ / (4 * L)) = δ / 4 := by field_simp [hL_pos.ne']
          linarith
        have hx2_u : ‖sndR2 x - φ u‖ ≤ δ / 2 := by
          have htri : ‖sndR2 x - φ u‖ ≤ ‖sndR2 x - φ (fstR2 x)‖ + ‖φ (fstR2 x) - φ u‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (sndR2 x - φ (fstR2 x)) (φ (fstR2 x) - φ u)
          linarith
        have hsq : ‖x - joinR2 u (φ u)‖ ^ 2 ≤ δ ^ 2 := by
          have heq : x - joinR2 u (φ u) = joinR2 (fstR2 x - u) (sndR2 x - φ u) := by
            ext i; fin_cases i <;> simp [fstR2_def, sndR2_def]
          rw [heq, norm_sq_joinR2]
          have h1 : ‖fstR2 x - u‖ ^ 2 ≤ (δ / 4) ^ 2 := by nlinarith [norm_nonneg (fstR2 x - u)]
          have h2 : ‖sndR2 x - φ u‖ ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [norm_nonneg (sndR2 x - φ u)]
          nlinarith
        nlinarith [norm_nonneg (x - joinR2 u (φ u))]
      have hU_vol : volume.real U_x = (π / (16 * L ^ 2)) * δ ^ 2 := by
        rw [Measure.real, EuclideanSpace.volume_ball_fin_two,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
        field_simp [hL_pos.ne']; ring
      exact hU_vol ▸ re_measureConvolution_indicator_ge hα₁ hα₂ hac hdb hφ_cont
        measurableSet_closedBall Metric.isOpen_ball.measurableSet hU_sub_V1 hmem_B
    have hupper := eLpNorm_measureConvolution_le_of_hasConvBound hp1
      (by simpa [μ] using hconv_bd) hf_meas hf_int hf_cs
    have hlower : ENNReal.ofReal ((π / (16 * L ^ 2)) * δ ^ 2) * (volume S_δ) ^ (q⁻¹).toReal ≤
        eLpNorm (measureConvolution μ f_δ) q volume := by
      refine eLpNorm_ge_of_ae_on_set_R4 hq1 hS_meas hS_pos (by positivity) ?_
      rw [ae_restrict_iff' hS_meas]
      exact Filter.Eventually.of_forall hconv_ge
    have hcomb := hlower.trans (hupper.trans_eq (by rw [hf_p]))
    rw [hq_inv, hS_vol, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (by positivity))).mp hcomb
    have hpow2 : ∀ {t : ℝ}, 0 ≤ t → (t ^ 2) ^ invQ = t ^ (2 * invQ) := fun {t} ht ↦ by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]; norm_cast
    have hpow4 : (δ ^ 4) ^ invP = δ ^ (4 * invP) := by
      rw [← Real.rpow_natCast δ 4, ← Real.rpow_mul hδ.le]; norm_cast
    have hlhs : (π / (16 * L ^ 2)) * δ ^ 2 * ((π ^ 2 * (r₀ / 2) ^ 2 / 16) * δ ^ 2) ^ invQ =
        c_lhs * ε ^ (2 + 2 * invQ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hpow2 hδ.le]
      have hδ_pow : δ ^ 2 * δ ^ (2 * invQ) = δ ^ (2 + 2 * invQ) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]; norm_cast
      rw [← mul_assoc, mul_assoc (π / (16 * L ^ 2)), mul_comm (δ ^ 2), ← mul_assoc,
        mul_assoc _ (δ ^ 2), hδ_pow]
      dsimp only [δ]
      rw [Real.mul_rpow hr₀.le hε.le]
      dsimp only [c_lhs, c₀]; ring
    have hrhs : C * (c₄ * δ ^ 4) ^ invP = C' * ε ^ (4 * invP) := by
      rw [Real.mul_rpow (by dsimp [c₄]; positivity) (by positivity), hpow4]
      dsimp only [δ]
      rw [Real.mul_rpow hr₀.le hε.le]
      dsimp only [C']; ring
    rwa [hlhs, hrhs] at hreal
  have hAB := le_of_rpow_le_rpow_smallT hc_lhs hstep
  linarith

/-! ### Convexity of $E_\mu$ and Theorem 3 (`\ref{Type set thm}`) -/

/-- **Convexity of $E_\mu$**: under hypotheses H1 and H2 on $\varphi : V^{a,b} \to \mathbb{R}^2$
with $a < c < d < b$, the type set $E_\mu$ is convex. -/
theorem convex_typeSetE {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) :
    Convex ℝ (typeSetE (singularMeasure φ α₁ α₂ c d)) := by
  obtain ⟨hα₁, hα₂, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  intro pt₀ hpt₀ pt₁ hpt₁ w₀ w₁ hw₀ hw₁ hsum
  rcases eq_or_lt_of_le hw₀ with rfl | hw₀_pos
  · have hw₁_1 : w₁ = 1 := by linarith
    subst hw₁_1; simpa using hpt₁
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
  · have hw₀_1 : w₀ = 1 := by linarith
    subst hw₀_1; simpa using hpt₀
  have hw₀_eq : w₀ = 1 - w₁ := by linarith
  have hw₁_ioo : w₁ ∈ Ioo (0 : ℝ) 1 := ⟨hw₁_pos, by linarith⟩
  have hpt₀' := (mem_typeSetE_iff μ pt₀).mp hpt₀
  have hpt₁' := (mem_typeSetE_iff μ pt₁).mp hpt₁
  have hinvQ0_le := typeSetE_invQ_le_invP hac hcd hdb hH1 hH2 hpt₀
  have hinvQ1_le := typeSetE_invQ_le_invP hac hcd hdb hH1 hH2 hpt₁
  have hu1 : (w₀ • pt₀ + w₁ • pt₁).1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp; nlinarith [hpt₀'.1.1, hpt₁'.1.1],
     by dsimp; nlinarith [hpt₀'.1.2, hpt₁'.1.2]⟩
  have hu2 : (w₀ • pt₀ + w₁ • pt₁).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp; nlinarith [hpt₀'.2.1.1, hpt₁'.2.1.1],
     by dsimp; nlinarith [hpt₀'.2.1.2, hpt₁'.2.1.2]⟩
  refine (mem_typeSetE_iff μ _).mpr ⟨hu1, hu2, ?_⟩
  let p₀ := (ENNReal.ofReal pt₀.1)⁻¹
  let p₁ := (ENNReal.ofReal pt₁.1)⁻¹
  let q₀ := (ENNReal.ofReal pt₀.2)⁻¹
  let q₁ := (ENNReal.ofReal pt₁.2)⁻¹
  let p := (ENNReal.ofReal (w₀ • pt₀ + w₁ • pt₁).1)⁻¹
  let q := (ENNReal.ofReal (w₀ • pt₀ + w₁ • pt₁).2)⁻¹
  have hp₀_ge1 : 1 ≤ p₀ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₀'.1.2)
  have hp₁_ge1 : 1 ≤ p₁ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₁'.1.2)
  have hq₀_ge1 : 1 ≤ q₀ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₀'.2.1.2)
  have hq₁_ge1 : 1 ≤ q₁ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₁'.2.1.2)
  have hp₀_top : p₀ ≠ ∞ ∨ (p₀ = ∞ ∧ q₀ = ∞) := by
    rcases eq_or_lt_of_le hpt₀'.1.1 with h0 | hpos
    · right
      have hq0 : pt₀.2 = 0 := le_antisymm (by linarith) hpt₀'.2.1.1
      simp [p₀, q₀, ← h0, hq0]
    · left; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
  have hp₁_top : p₁ ≠ ∞ ∨ (p₁ = ∞ ∧ q₁ = ∞) := by
    rcases eq_or_lt_of_le hpt₁'.1.1 with h0 | hpos
    · right
      have hq0 : pt₁.2 = 0 := le_antisymm (by linarith) hpt₁'.2.1.1
      simp [p₁, q₁, ← h0, hq0]
    · left; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
  have hp_inv : p⁻¹ = ENNReal.ofReal (1 - w₁) * p₀⁻¹ + ENNReal.ofReal w₁ * p₁⁻¹ := by
    simp only [p, p₀, p₁, inv_inv, Prod.smul_fst, smul_eq_mul, Prod.fst_add, hw₀_eq]
    rw [← ENNReal.ofReal_mul (by linarith [hw₁_ioo.2]), ← ENNReal.ofReal_mul hw₁,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hw₁_ioo.2]) hpt₀'.1.1)
        (mul_nonneg hw₁ hpt₁'.1.1)]
  have hq_inv : q⁻¹ = ENNReal.ofReal (1 - w₁) * q₀⁻¹ + ENNReal.ofReal w₁ * q₁⁻¹ := by
    simp only [q, q₀, q₁, inv_inv, Prod.smul_snd, smul_eq_mul, Prod.snd_add, hw₀_eq]
    rw [← ENNReal.ofReal_mul (by linarith [hw₁_ioo.2]), ← ENNReal.ofReal_mul hw₁,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hw₁_ioo.2]) hpt₀'.2.1.1)
        (mul_nonneg hw₁ hpt₁'.2.1.1)]
  exact hasConvBound_interp hp₀_ge1 hp₁_ge1 hq₀_ge1 hq₁_ge1 hp₀_top hp₁_top hw₁_ioo hp_inv hq_inv
    hpt₀'.2.2 hpt₁'.2.2

/-- **Theorem 3 (`\ref{Type set thm}`)**: under hypotheses H1--H4 on
$\varphi : V^{a,b} \to \mathbb{R}^2$ with $\sigma \in [c, d] \subset (a, b)$ and $c < d$, for
$p_0 = \frac{\alpha_1 + \alpha_2 + 2m}{\alpha_1 + \alpha_2 + m}$, the closed triangle with
vertices $(0, 0)$, $(1, 1)$, and $(1/p_0, 1 - 1/p_0)$ is contained in $E_\mu$, and
$(1/p_0, 1 - 1/p_0) \in \partial E_\mu$. -/
theorem type_set_theorem {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hcd : c < d)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    let invP0 : ℝ := (α₁ + α₂ + m) / (α₁ + α₂ + 2 * m)
    convexHull ℝ ({(0, 0), (1, 1), (invP0, 1 - invP0)} : Set (ℝ × ℝ)) ⊆
        typeSetE (singularMeasure φ α₁ α₂ c d) ∧
      (invP0, 1 - invP0) ∈ frontier (typeSetE (singularMeasure φ α₁ α₂ c d)) := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, _, _, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hs_pos : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  have hden_pos : 0 < α₁ + α₂ + 2 * m := by positivity
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  let invP0 : ℝ := (α₁ + α₂ + m) / (α₁ + α₂ + 2 * m)
  have hinvQ0_eq : 1 - invP0 = m / (α₁ + α₂ + 2 * m) := by
    dsimp only [invP0]; field_simp [hden_pos.ne']; ring
  have hinvP0_mem : invP0 ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [invP0]; positivity,
     by dsimp [invP0]; rw [div_le_one hden_pos]; linarith⟩
  have hinvQ0_mem : 1 - invP0 ∈ Icc (0 : ℝ) 1 := by
    rw [hinvQ0_eq]
    exact ⟨by positivity, by rw [div_le_one hden_pos]; linarith⟩
  have h00_mem : (0, 0) ∈ typeSetE μ := by
    refine (mem_typeSetE_iff μ (0, 0)).mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa using hasConvBound_diag_zero (ν := μ)
  have h11_mem : (1, 1) ∈ typeSetE μ := by
    refine (mem_typeSetE_iff μ (1, 1)).mpr ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa using hasConvBound_diag_one (ν := μ)
  have hcrit_mem : (invP0, 1 - invP0) ∈ typeSetE μ := by
    refine (mem_typeSetE_iff μ (invP0, 1 - invP0)).mpr ⟨hinvP0_mem, hinvQ0_mem, ?_⟩
    rw [hinvQ0_eq]
    exact hasConvBound_critical hH1 hH2 hH3 hdeg hH4
  have htri : convexHull ℝ ({(0, 0), (1, 1), (invP0, 1 - invP0)} : Set (ℝ × ℝ)) ⊆ typeSetE μ := by
    refine (convex_typeSetE hac hcd hdb hH1 hH2).convexHull_subset_iff.mpr ?_
    intro pt hpt
    rcases hpt with rfl | rfl | rfl
    · exact h00_mem
    · exact h11_mem
    · exact hcrit_mem
  refine ⟨htri, subset_closure hcrit_mem, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rintro ⟨r, hr, hball⟩
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hpt_ball : (invP0 + δ, 1 - invP0) ∈ Metric.ball (invP0, 1 - invP0) r := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simpa [abs_of_pos hδ, δ] using lt_of_lt_of_le (half_lt_self hr) le_rfl
  have hprop := prop_restrict_mu hac hcd hdb hH1 hH2 (hball hpt_ball)
  have hdiff : invP0 - (α₁ + α₂) / (α₁ + α₂ + 2 * m) = 1 - invP0 := by
    rw [hinvQ0_eq]
    dsimp only [invP0]
    field_simp [hden_pos.ne']
    ring
  linarith

end Papers.arxiv_2204_11347

end
