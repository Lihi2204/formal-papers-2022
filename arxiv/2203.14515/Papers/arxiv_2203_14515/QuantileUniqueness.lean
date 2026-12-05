module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.BarycenterExample
public import Papers.arxiv_2203_14515.CoupledBounds
public import Papers.arxiv_2203_14515.CoupledExistence
public import Papers.arxiv_2203_14515.CoupledUniqueness
public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.QuantileExample
public import Papers.arxiv_2203_14515.QuantileLipschitz

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Uniqueness and Full-Sequence Euler-LAS Convergence for Quantile PVF Systems

Proves short-time `O(h²)` Euler-LAS comparison, semigroup uniqueness, and full-sequence uniform
Cauchy convergence of Euler-LAS approximations for any coupled ODE-MDE system `(g, V_φ, s)` with
monotone, Lipschitz, bounded, measurable quantile velocity profile `φ` on `(0, 1)`, complementing
Sections 2–3 of Xiaoqian Gong and Benedetto Piccoli, *A measure model for the spread of viral
infections with mutations* (`arXiv:2203.14515`). All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Quantile Flow Definition and Exact Step Property -/

/-- One-dimensional quantile transport flow
`Φ_t(I) = |I| · (u ↦ (|I|⁻¹ • I).quantile u + t * φ u)_# λ|_{(0,1)}`. -/
def quantileFlow1D (φ : ℝ → ℝ) (t : ℝ) (I : Measure ℝ) : Measure ℝ :=
  if I univ = 0 then 0 else I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
    (fun u ↦ ((I univ)⁻¹ • I).quantile u + t * φ u)

theorem quantileFlow1D_def (φ : ℝ → ℝ) (t : ℝ) (I : Measure ℝ) :
    quantileFlow1D φ t I = if I univ = 0 then 0 else I univ •
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ ((I univ)⁻¹ • I).quantile u + t * φ u) := by
  rfl

/-- Lifted quantile transport flow on `Euc 1`. -/
def quantileFlow (φ : ℝ → ℝ) (t : ℝ) (μ : Measure (Euc 1)) : Measure (Euc 1) :=
  (quantileFlow1D φ t (μ.map euc1ToReal)).map euc1ToReal.symm

theorem quantileFlow_def (φ : ℝ → ℝ) (t : ℝ) (μ : Measure (Euc 1)) :
    quantileFlow φ t μ = (quantileFlow1D φ t (μ.map euc1ToReal)).map euc1ToReal.symm := by rfl

@[simp]
theorem quantileFlow1D_zero (φ : ℝ → ℝ) (I : Measure ℝ) [IsFiniteMeasure I] :
    quantileFlow1D φ 0 I = I := by
  rw [quantileFlow1D_def]; split_ifs with h0
  · exact (Measure.measure_univ_eq_zero.mp h0).symm
  · have : IsProbabilityMeasure ((I univ)⁻¹ • I) :=
      ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top I univ)]⟩
    simp only [zero_mul, add_zero, Measure.map_quantile_volume_Ioo, smul_smul,
      ENNReal.mul_inv_cancel h0 (measure_ne_top I univ), one_smul]

@[simp]
theorem quantileFlow_zero (φ : ℝ → ℝ) (μ : Measure (Euc 1)) [IsFiniteMeasure μ] :
    quantileFlow φ 0 μ = μ := by
  have := Measure.isFiniteMeasure_map μ (⇑euc1ToReal)
  rw [quantileFlow_def, quantileFlow1D_zero,
    Measure.map_map euc1ToReal.symm.continuous.measurable euc1ToReal.continuous.measurable]; simp

/-- Almost-everywhere quantile recovery for pushforwards of Lebesgue measure on `(0, 1)` by a
monotone function. -/
theorem quantile_map_monotone_ae {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((volume.restrict (Ioo (0 : ℝ) 1)).map f).quantile u = f u :=
  Measure.quantile_map_volume_Ioo_ae hf_mono

private theorem gWassDist_map_pair_le {α X : Type*} [MeasurableSpace α] [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {ρ : Measure α}
    [IsFiniteMeasure ρ] {f₁ f₂ : α → X} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {c : ℝ}
    (hc : 0 ≤ c) (hdist : ∀ᵐ a ∂ρ, dist (f₁ a) (f₂ a) ≤ c) :
    gWassDist (ρ.map f₁) (ρ.map f₂) ≤ c * ρ.real univ := by
  have := Measure.isFiniteMeasure_map ρ f₁; have := Measure.isFiniteMeasure_map ρ f₂
  have hgw := genWassersteinEDist_le_of_isSubCoupling (a := 1) (b := 1) (p := 1)
    (μ := ρ.map f₁) (ν := ρ.map f₂) (π := ρ.map (fun a ↦ (f₁ a, f₂ a)))
    (isSubCoupling_iff.mpr ⟨by rw [Measure.fst,
      Measure.map_map measurable_fst (hf₁.prodMk hf₂)]; exact le_rfl,
      by rw [Measure.snd, Measure.map_map measurable_snd (hf₁.prodMk hf₂)]; exact le_rfl⟩)
  simp only [one_mul, Measure.map_apply hf₁ .univ, Measure.map_apply hf₂ .univ,
    Measure.map_apply (hf₁.prodMk hf₂) .univ, preimage_univ, tsub_self, zero_add,
    eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable, eNorm_eq_self,
    lintegral_map continuous_edist.measurable (hf₁.prodMk hf₂)] at hgw
  have htot := hgw.trans <| (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal c) <|
    hdist.mono fun a ha ↦ by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal ha).trans
    (by rw [lintegral_const])
  rwa [← ofReal_gWassDist (ρ.map f₁) (ρ.map f₂), ← ENNReal.ofReal_toReal (measure_ne_top ρ univ),
    ← ENNReal.ofReal_mul hc,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc ENNReal.toReal_nonneg)] at htot

/-- Compactness and finiteness of `quantileFlow φ t μ` for bounded measurable `φ`. -/
theorem isCompactFiniteMeasure_quantileFlow {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {Mφ : ℝ}
    (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ) (t : ℝ) {μ : Measure (Euc 1)}
    (hμ : IsCompactFiniteMeasure μ) : IsCompactFiniteMeasure (quantileFlow φ t μ) := by
  have := hμ.isFiniteMeasure; let I := μ.map euc1ToReal
  have : IsFiniteMeasure I := Measure.isFiniteMeasure_map μ (⇑euc1ToReal)
  have hI_cf : IsCompactFiniteMeasure I := isCompactFiniteMeasure_iff.mpr ⟨inferInstance, by
    change IsCompact (μ.map euc1ToReal.toHomeomorph).support
    rw [Measure.support_map_homeomorph]; exact hμ.isCompact_support.image euc1ToReal.continuous⟩
  rw [quantileFlow_def, quantileFlow1D_def]
  change IsCompactFiniteMeasure ((if I univ = 0 then 0 else I univ •
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ ((I univ)⁻¹ • I).quantile u + t * φ u)).map
      euc1ToReal.symm)
  split_ifs with h0
  · simpa using isCompactFiniteMeasure_zero
  · let P := (I univ)⁻¹ • I
    have : IsProbabilityMeasure P := ⟨by
      change (I univ)⁻¹ * I univ = 1; exact ENNReal.inv_mul_cancel h0 (measure_ne_top I univ)⟩
    have hf : Measurable fun u ↦ P.quantile u + t * φ u :=
      (Measure.measurable_quantile P).add (hφ_meas.const_mul t)
    have : IsFiniteMeasure (I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u ↦ P.quantile u + t * φ u)) := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.map_apply hf .univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo]; simp [measure_lt_top]⟩
    obtain ⟨R, _, hR⟩ := hI_cf.exists_support_subset_ball
    have hK_sub : (I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u ↦ P.quantile u + t * φ u)).support ⊆ Icc (-(R + |t| * Mφ)) (R + |t| * Mφ) := by
      rw [Measure.support_smul_measure _ _ h0]; intro y hy; by_contra hnot
      refine ((Measure.mem_support_iff_forall y).mp hy _
        (isCompact_Icc.isClosed.isOpen_compl.mem_nhds hnot)).ne' ?_
      rw [Measure.map_apply hf isCompact_Icc.isClosed.measurableSet.compl,
        Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null (fun u ⟨hno, hu0, hu1⟩ ↦ hno ?_) measure_empty
      have hPs := Measure.support_smul_measure (I univ)⁻¹ I
        (ENNReal.inv_ne_zero.mpr (measure_ne_top I univ))
      have hq := (Set.ordConnected_Icc (a := -R) (b := R)).quantile_mem (μ := P)
        (by filter_upwards [ae_iff.mpr P.measure_compl_support] with x hx
            exact abs_le.mp (le_of_lt (by simpa [Metric.mem_ball] using hR (hPs ▸ hx)))) hu0 hu1
      have htf : |t * φ u| ≤ |t| * Mφ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ_bdd u ⟨hu0, hu1⟩) (abs_nonneg t)
      exact ⟨by linarith [hq.1, neg_abs_le (t * φ u)], by linarith [hq.2, le_abs_self (t * φ u)]⟩
    refine isCompactFiniteMeasure_iff.mpr ⟨Measure.isFiniteMeasure_map _ _, ?_⟩
    rw [show (⇑euc1ToReal.symm : ℝ → Euc 1) = ⇑euc1ToReal.symm.toHomeomorph from rfl,
      Measure.support_map_homeomorph]
    exact (isCompact_Icc.of_isClosed_subset Measure.isClosed_support hK_sub).image
      euc1ToReal.symm.continuous

/-- Exact step identity for the quantile PVF along the quantile flow: pushing forward
`V_φ[Φ_t(μ)]` by `(x, v) ↦ x + Δ • v` produces `Φ_{t + Δ}(μ)` for all `t ≥ 0`. -/
theorem map_add_smul_quantilePVF_quantileFlow {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Ioo (0 : ℝ) 1))
    (hφ_meas : Measurable φ) {t Δ : ℝ} (ht : 0 ≤ t) {μ : Measure (Euc 1)} [IsFiniteMeasure μ] :
    (liftPVF1D (quantilePVF φ) (quantileFlow φ t μ)).map (fun p : TangentEuc 1 ↦ p.1 + Δ • p.2) =
      quantileFlow φ (t + Δ) μ := by
  let I := μ.map euc1ToReal; have : IsFiniteMeasure I := Measure.isFiniteMeasure_map μ (⇑euc1ToReal)
  have hΦ : Measurable fun p : TangentEuc 1 ↦ p.1 + Δ • p.2 :=
    measurable_fst.add (measurable_snd.const_smul Δ)
  have he2 := euc1ToReal.symm.continuous.measurable.prodMap euc1ToReal.symm.continuous.measurable
  rw [liftPVF1D_def, quantileFlow_def, quantileFlow_def,
    Measure.map_map euc1ToReal.continuous.measurable euc1ToReal.symm.continuous.measurable]
  simp only [LinearIsometryEquiv.self_comp_symm, Measure.map_id, quantileFlow1D_def]
  change (Measure.map (Prod.map ⇑euc1ToReal.symm ⇑euc1ToReal.symm)
    (quantilePVF φ (if I univ = 0 then 0 else I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u ↦ ((I univ)⁻¹ • I).quantile u + t * φ u)))).map (fun p ↦ p.1 + Δ • p.2) =
    (if I univ = 0 then 0 else I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u ↦ ((I univ)⁻¹ • I).quantile u + (t + Δ) * φ u)).map euc1ToReal.symm
  split_ifs with h0
  · simp [quantilePVF_def]
  · let P := (I univ)⁻¹ • I; let f : ℝ → ℝ := fun u ↦ P.quantile u + t * φ u
    have : IsProbabilityMeasure P := ⟨by
      change (I univ)⁻¹ * I univ = 1; exact ENNReal.inv_mul_cancel h0 (measure_ne_top I univ)⟩
    have hf_meas : Measurable f := (Measure.measurable_quantile P).add (hφ_meas.const_mul t)
    have hf_mono : MonotoneOn f (Ioo (0 : ℝ) 1) := fun a ha b hb hab ↦
      add_le_add (Measure.monotoneOn_quantile P ha hb hab)
        (mul_le_mul_of_nonneg_left (hφ_mono ha hb hab) ht)
    let ρ := (volume.restrict (Ioo (0 : ℝ) 1)).map f
    have hρ_u : ρ univ = 1 := by
      rw [Measure.map_apply hf_meas .univ, preimage_univ, Measure.restrict_apply_univ,
        Real.volume_Ioo]; simp
    have hIρ_u : (I univ • ρ) univ = I univ := by simp [hρ_u]
    have hnorm : ((I univ • ρ) univ)⁻¹ • (I univ • ρ) = ρ := by
      rw [hIρ_u, smul_smul, ENNReal.inv_mul_cancel h0 (measure_ne_top I univ), one_smul]
    change (Measure.map (Prod.map ⇑euc1ToReal.symm ⇑euc1ToReal.symm)
        (quantilePVF φ (I univ • ρ))).map (fun p ↦ p.1 + Δ • p.2) = _
    have hm_rhs : Measurable fun u ↦ ((I univ)⁻¹ • I).quantile u + (t + Δ) * φ u :=
      (Measure.measurable_quantile _).add (hφ_meas.const_mul (t + Δ))
    rw [quantilePVF_def, ite_eq_right_iff.mpr fun h ↦ absurd (hIρ_u.symm.trans h) h0,
      hnorm, hIρ_u, Measure.map_smul _ he2.aemeasurable, Measure.map_smul _ hΦ.aemeasurable,
      Measure.map_smul _ euc1ToReal.symm.continuous.measurable.aemeasurable, Measure.map_map hΦ he2,
      Measure.map_map (hΦ.comp he2) ((Measure.measurable_quantile ρ).prodMk hφ_meas),
      Measure.map_map euc1ToReal.symm.continuous.measurable hm_rhs]
    congr 1; refine Measure.map_congr ?_
    filter_upwards [quantile_map_monotone_ae hf_mono] with u hu
    change euc1ToReal.symm (ρ.quantile u) + Δ • euc1ToReal.symm (φ u) =
      euc1ToReal.symm (P.quantile u + (t + Δ) * φ u)
    rw [hu, ← map_smul, ← map_add, smul_eq_mul]; congr 1; dsimp only [f]; ring

private theorem gWassDist_quantileFlow_time_le {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {Mφ : ℝ}
    (hMφ : 0 ≤ Mφ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ) (t₁ t₂ : ℝ)
    {μ : Measure (Euc 1)} [IsFiniteMeasure μ] :
    gWassDist (quantileFlow φ t₁ μ) (quantileFlow φ t₂ μ) ≤ |t₁ - t₂| * Mφ * μ.real univ := by
  let I := μ.map euc1ToReal; have : IsFiniteMeasure I := Measure.isFiniteMeasure_map μ (⇑euc1ToReal)
  have hIu : I univ = μ univ := by
    rw [Measure.map_apply euc1ToReal.continuous.measurable .univ, preimage_univ]
  rw [quantileFlow_def, quantileFlow_def, quantileFlow1D_def, quantileFlow1D_def]
  change gWassDist ((if I univ = 0 then 0 else I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u ↦ ((I univ)⁻¹ • I).quantile u + t₁ * φ u)).map euc1ToReal.symm)
    ((if I univ = 0 then 0 else I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u ↦ ((I univ)⁻¹ • I).quantile u + t₂ * φ u)).map euc1ToReal.symm) ≤ _
  split_ifs with h0
  · simp [Measure.real, hIu.symm.trans h0]
  · let ρ : Measure ℝ := I univ • volume.restrict (Ioo (0 : ℝ) 1)
    have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Ioo, measure_lt_top]⟩
    have hm1 : Measurable fun u ↦ ((I univ)⁻¹ • I).quantile u + t₁ * φ u :=
      (Measure.measurable_quantile _).add (hφ_meas.const_mul t₁)
    have hm2 : Measurable fun u ↦ ((I univ)⁻¹ • I).quantile u + t₂ * φ u :=
      (Measure.measurable_quantile _).add (hφ_meas.const_mul t₂)
    have hsm := euc1ToReal.symm.continuous.measurable
    rw [Measure.map_smul _ hsm.aemeasurable, Measure.map_smul _ hsm.aemeasurable,
      Measure.map_map hsm hm1, Measure.map_map hsm hm2,
      ← Measure.map_smul _ (hsm.comp hm1).aemeasurable,
      ← Measure.map_smul _ (hsm.comp hm2).aemeasurable]
    simpa [ρ, Measure.real, hIu] using gWassDist_map_pair_le (ρ := ρ) (hsm.comp hm1) (hsm.comp hm2)
      (mul_nonneg (abs_nonneg (t₁ - t₂)) hMφ) (Measure.ae_smul_measure (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        change dist (euc1ToReal.symm _) (euc1ToReal.symm _) ≤ _
        rw [euc1ToReal.symm.isometry.dist_eq, Real.dist_eq,
          show (((I univ)⁻¹ • I).quantile u + t₁ * φ u) -
            (((I univ)⁻¹ • I).quantile u + t₂ * φ u) = (t₁ - t₂) * φ u by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left (hφ_bdd u hu) (abs_nonneg _)) (I univ))

/-! ### 2. Transport Stability and Additive Perturbation Bounds for `quantilePVF` -/

private theorem genWassersteinEDist_map_add_le_of_sub {n : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {V₁ V₂ V₁' V₂' : Measure (TangentEuc n)} {T : Measure (TangentEuc n × TangentEuc n)}
    [IsFiniteMeasure V₁] [IsFiniteMeasure V₂] (h1 : V₁' ≤ V₁) (h2 : V₂' ≤ V₂)
    (hT : TauCeti.IsCoupling T V₁' V₂')
    (hopt : TauCeti.IsOptimalCoupling (fun z : Euc n × Euc n ↦ edist z.1 z.2)
      (T.map projBasePair) V₁'.fst V₂'.fst) :
    genWassersteinEDist 1 1 1 (V₁.map (fun p : TangentEuc n ↦ p.1 + Δ • p.2))
        (V₂.map (fun p : TangentEuc n ↦ p.1 + Δ • p.2)) ≤
      (V₁ univ - T univ) + (V₂ univ - T univ) +
        (TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst +
          ENNReal.ofReal Δ * ∫⁻ r, edist r.1.2 r.2.2 ∂T) := by
  let Φ : TangentEuc n → Euc n := fun p ↦ p.1 + Δ • p.2
  have hΦ : Measurable Φ := measurable_fst.add (measurable_snd.const_smul Δ)
  let ψ : TangentEuc n × TangentEuc n → Euc n × Euc n := fun r ↦ (Φ r.1, Φ r.2)
  have hψ : Measurable ψ := (hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd)
  have := Measure.isFiniteMeasure_map V₁ Φ; have := Measure.isFiniteMeasure_map V₂ Φ
  have hgw := genWassersteinEDist_le_of_isSubCoupling (a := 1) (b := 1) (p := 1)
    (μ := V₁.map Φ) (ν := V₂.map Φ) (π := T.map ψ)
    (isSubCoupling_iff.mpr ⟨by
      rw [Measure.fst, Measure.map_map measurable_fst hψ]; change T.map (Φ ∘ Prod.fst) ≤ V₁.map Φ
      rw [← Measure.map_map hΦ measurable_fst, ← Measure.fst, hT.fst_eq]
      exact Measure.le_iff.mpr fun s hs ↦ by
        rw [Measure.map_apply hΦ hs, Measure.map_apply hΦ hs]; exact h1 _, by
      rw [Measure.snd, Measure.map_map measurable_snd hψ]; change T.map (Φ ∘ Prod.snd) ≤ V₂.map Φ
      rw [← Measure.map_map hΦ measurable_snd, ← Measure.snd, hT.snd_eq]
      exact Measure.le_iff.mpr fun s hs ↦ by
        rw [Measure.map_apply hΦ hs, Measure.map_apply hΦ hs]; exact h2 _⟩)
  simp only [one_mul,
    eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable,
    eNorm_eq_self, lintegral_map continuous_edist.measurable hψ, Measure.map_apply hΦ .univ,
    Measure.map_apply hψ .univ, preimage_univ] at hgw
  have hbase : ∫⁻ r, edist r.1.1 r.2.1 ∂T = TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst := by
    rw [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable,
      ← hopt.lintegral_eq, lintegral_map continuous_edist.measurable measurable_projBasePair]
    exact lintegral_congr fun r ↦ by simp [projBasePair_apply]
  have hm_b : Measurable fun r : TangentEuc n × TangentEuc n ↦ edist r.1.1 r.2.1 :=
    continuous_edist.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hm_v : Measurable fun r : TangentEuc n × TangentEuc n ↦ edist r.1.2 r.2.2 :=
    continuous_edist.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine hgw.trans (add_le_add le_rfl <| (lintegral_mono
    (g := fun r ↦ edist r.1.1 r.2.1 + ENNReal.ofReal Δ * edist r.1.2 r.2.2) fun r ↦ ?_).trans
    (by rw [lintegral_add_left hm_b, lintegral_const_mul _ hm_v, hbase]))
  rw [edist_dist, dist_eq_norm, show Φ r.1 - Φ r.2 =
    (r.1.1 - r.2.1) + Δ • (r.1.2 - r.2.2) by dsimp only [Φ]; rw [smul_sub]; abel]
  refine (ENNReal.ofReal_le_ofReal (by
    simpa [norm_smul, Real.norm_of_nonneg hΔ] using
      norm_add_le (r.1.1 - r.2.1) (Δ • (r.1.2 - r.2.2)))).trans_eq ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hΔ (norm_nonneg _)),
    ENNReal.ofReal_mul hΔ, ← dist_eq_norm, ← dist_eq_norm, ← edist_dist, ← edist_dist]

/-- General one-step pushforward stability controlled directly by `velocityGWassOp`. -/
theorem gWassDist_map_add_le_of_velocityGWassOp {n : ℕ} {Δ B : ℝ} (hΔ : 0 ≤ Δ) (hB : 0 ≤ B)
    {V₁ V₂ : Measure (TangentEuc n)} {μ₁ μ₂ : Measure (Euc n)}
    [IsFiniteMeasure V₁] [IsFiniteMeasure V₂] (hV₁_fst : V₁.fst = μ₁) (hV₂_fst : V₂.fst = μ₂)
    (hW : velocityGWassOp V₁ V₂ ≤ ENNReal.ofReal B) :
    gWassDist (V₁.map (fun p : TangentEuc n ↦ p.1 + Δ • p.2))
        (V₂.map (fun p : TangentEuc n ↦ p.1 + Δ • p.2)) ≤ gWassDist μ₁ μ₂ + Δ * B := by
  have : IsFiniteMeasure μ₁ := hV₁_fst ▸ inferInstance
  have : IsFiniteMeasure μ₂ := hV₂_fst ▸ inferInstance
  have := Measure.isFiniteMeasure_map V₁ (fun p : TangentEuc n ↦ p.1 + Δ • p.2)
  have := Measure.isFiniteMeasure_map V₂ (fun p : TangentEuc n ↦ p.1 + Δ • p.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (Δ + 1); have hδ : 0 < δ := div_pos hε (by linarith)
  have hlt : velocityGWassOp V₁ V₂ < ENNReal.ofReal (B + δ) := by
    rw [ENNReal.ofReal_add hB hδ.le]
    exact hW.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hδ).ne')
  rw [velocityGWassOp_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨V₁', V₂', T, h1, h2, hT, hmin, hopt, hT_vel⟩ := hlt
  have hmin_eq := (isGWassMinimizer_iff.mp hmin).2.2.2; rw [hV₁_fst, hV₂_fst] at hmin_eq
  have htot : genWassersteinEDist 1 1 1 (V₁.map fun p ↦ p.1 + Δ • p.2)
      (V₂.map fun p ↦ p.1 + Δ • p.2) ≤ ENNReal.ofReal (gWassDist μ₁ μ₂ + Δ * (B + δ)) := by
    rw [ENNReal.ofReal_add (gWassDist_nonneg μ₁ μ₂) (mul_nonneg hΔ (by linarith)),
      ofReal_gWassDist μ₁ μ₂, ← hmin_eq, add_assoc]
    refine (genWassersteinEDist_map_add_le_of_sub hΔ h1 h2 hT hopt).trans ?_
    rw [show V₁ univ = μ₁ univ by rw [← hV₁_fst, Measure.fst_univ],
      show V₂ univ = μ₂ univ by rw [← hV₂_fst, Measure.fst_univ],
      show T univ = V₁'.fst univ by rw [Measure.fst_univ, ← hT.fst_eq, Measure.fst_univ],
      show V₁'.fst univ = V₂'.fst univ by
        rw [Measure.fst_univ, Measure.fst_univ, ← hT.fst_eq, ← hT.snd_eq,
          Measure.fst_univ, Measure.snd_univ]]
    exact add_le_add le_rfl (add_le_add le_rfl
      ((mul_le_mul_right hT_vel.le _).trans_eq (ENNReal.ofReal_mul hΔ).symm))
  rw [← ofReal_gWassDist, ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (gWassDist_nonneg μ₁ μ₂) (mul_nonneg hΔ (by linarith)))] at htot
  have : Δ * δ ≤ ε := by dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- One-step transport stability of `liftPVF1D (quantilePVF φ)` with factor `1 + Δ * L_φ`. -/
theorem gWassDist_map_add_quantilePVF_le {φ : ℝ → ℝ} {Lφ Mφ Δ : ℝ} (hLφ : 0 ≤ Lφ) (hΔ : 0 ≤ Δ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    {μ₁ μ₂ : Measure (Euc 1)} (hμ₁ : IsCompactFiniteMeasure μ₁) (hμ₂ : IsCompactFiniteMeasure μ₂) :
    gWassDist ((liftPVF1D (quantilePVF φ) μ₁).map (fun p : TangentEuc 1 ↦ p.1 + Δ • p.2))
        ((liftPVF1D (quantilePVF φ) μ₂).map (fun p : TangentEuc 1 ↦ p.1 + Δ • p.2)) ≤
      (1 + Δ * Lφ) * gWassDist μ₁ μ₂ := by
  have hpvf := isPVF_iff.mp (isPVF_quantilePVF hφ_meas hφ_bdd)
  have := (hpvf μ₁ hμ₁).1.isFiniteMeasure; have := (hpvf μ₂ hμ₂).1.isFiniteMeasure
  exact (gWassDist_map_add_le_of_velocityGWassOp hΔ (mul_nonneg hLφ (gWassDist_nonneg μ₁ μ₂))
    (hpvf μ₁ hμ₁).2 (hpvf μ₂ hμ₂).2
    (velocityGWassOp_quantilePVF_le hLφ hφ_lip hφ_meas hφ_bdd hμ₁ hμ₂)).trans_eq (by ring)

/-- Additive perturbation estimate for the quantile PVF pushforward: adding a source measure `E`
to `Q` perturbs the transport step `T_Δ(V_φ[Q]) + E` by at most `Δ (L_φ + M_φ) |E|`. -/
theorem gWassDist_map_add_quantilePVF_add_le {φ : ℝ → ℝ} {Lφ Mφ Δ : ℝ}
    (hLφ : 0 ≤ Lφ) (hMφ : 0 ≤ Mφ) (hΔ : 0 ≤ Δ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    {Q E : Measure (Euc 1)} (hQ : IsCompactFiniteMeasure Q) (hE : IsCompactFiniteMeasure E) :
    gWassDist ((liftPVF1D (quantilePVF φ) (Q + E)).map (fun p : TangentEuc 1 ↦ p.1 + Δ • p.2))
        ((liftPVF1D (quantilePVF φ) Q).map (fun p : TangentEuc 1 ↦ p.1 + Δ • p.2) + E) ≤
      Δ * (Lφ + Mφ) * E.real univ := by
  let V := liftPVF1D (quantilePVF φ); let Φ : TangentEuc 1 → Euc 1 := fun p ↦ p.1 + Δ • p.2
  have hΦ : Measurable Φ := measurable_fst.add (measurable_snd.const_smul Δ)
  have hpvf := isPVF_iff.mp (isPVF_quantilePVF hφ_meas hφ_bdd)
  have hQE := isCompactFiniteMeasure_add hQ hE
  have := hQ.isFiniteMeasure; have := hE.isFiniteMeasure
  have := (hpvf (Q + E) hQE).1.isFiniteMeasure; have := (hpvf Q hQ).1.isFiniteMeasure
  have hvel : ∀ᵐ p ∂(V (Q + E)), ‖p.2‖ ≤ Mφ := by
    have he2 := euc1ToReal.symm.continuous.measurable.prodMap euc1ToReal.symm.continuous.measurable
    have hm : MeasurableSet {p : TangentEuc 1 | ¬ ‖p.2‖ ≤ Mφ} :=
      (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const).compl
    rw [ae_iff]; dsimp only [V]
    rw [liftPVF1D_def, Measure.map_apply he2 hm, quantilePVF_def]; split_ifs with h0
    · simp
    · rw [smul_apply, smul_eq_mul,
        Measure.map_apply ((Measure.measurable_quantile _).prodMk hφ_meas) (hm.preimage he2),
        Measure.restrict_apply' measurableSet_Ioo]
      refine mul_eq_zero_of_right _ (measure_mono_null (fun u ⟨hno, hu⟩ ↦ hno ?_) measure_empty)
      change ‖euc1ToReal.symm (φ u)‖ ≤ Mφ
      rw [euc1ToReal.symm.norm_map, Real.norm_eq_abs]; exact hφ_bdd u hu
  have hQE_gw : gWassDist (Q + E) Q ≤ E.real univ := by simpa using gWassDist_add_le Q E Q 0
  have hQE_ed : genWassersteinEDist 1 1 1 (Q + E) Q ≤ E univ := by
    rw [← ofReal_gWassDist (Q + E) Q, ← ENNReal.ofReal_toReal (measure_ne_top E univ)]
    exact ENNReal.ofReal_le_ofReal hQE_gw
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (Δ + 1); have hδ : 0 < δ := div_pos hε (by linarith)
  have hW : velocityGWassOp (V (Q + E)) (V Q) < ENNReal.ofReal (Lφ * E.real univ + δ) := by
    rw [ENNReal.ofReal_add (mul_nonneg hLφ measureReal_nonneg) hδ.le]
    exact ((velocityGWassOp_quantilePVF_le hLφ hφ_lip hφ_meas hφ_bdd hQE hQ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQE_gw hLφ))).trans_lt
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hδ).ne')
  rw [velocityGWassOp_def] at hW; simp only [iInf_lt_iff] at hW
  obtain ⟨V₁', V₂', T, h1, h2, hT, hmin, hopt, hT_vel⟩ := hW
  have := isFiniteMeasure_of_le (V (Q + E)) h1; have := isFiniteMeasure_of_le (V Q) h2
  rw [(hpvf (Q + E) hQE).2, (hpvf Q hQ).2, isGWassMinimizer_iff] at hmin
  rcases hmin with ⟨h1f, h2f, hmf, hmin_eq⟩
  have hsub_add : (Q + E) univ - V₁'.fst univ = E univ + (Q univ - V₂'.fst univ) :=
    (ENNReal.eq_sub_of_add_eq (hmf ▸ ne_top_of_le_ne_top (measure_ne_top Q univ) (h2f univ)) (by
      rw [hmf, add_assoc, tsub_add_cancel_of_le (h2f univ), add_comm, add_apply])).symm
  have hsum0 : (Q univ - V₂'.fst univ) + (Q univ - V₂'.fst univ) +
      TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top E univ)).mp (by
      rw [add_zero]; calc _ = ((Q + E) univ - V₁'.fst univ) + (Q univ - V₂'.fst univ) +
            TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst := by rw [hsub_add]; ring
        _ ≤ E univ := hmin_eq ▸ hQE_ed)) bot_le
  have hW1_zero : TauCeti.wassersteinEDist 1 V₁'.fst V₂'.fst = 0 := (add_eq_zero.mp hsum0).2
  have hV2_eq : V₂' = V Q := by
    have hu : V₂' univ = (V Q) univ := by
      rw [← Measure.fst_univ, ← Measure.fst_univ, (hpvf Q hQ).2]
      exact le_antisymm (h2f univ)
        (tsub_eq_zero_iff_le.mp (add_eq_zero.mp (add_eq_zero.mp hsum0).1).1)
    have hsub0 : (V Q - V₂') univ = 0 := (ENNReal.eq_sub_of_add_eq (measure_ne_top V₂' univ) (by
      simpa [add_apply, hu] using congrArg (· univ) (Measure.sub_add_cancel_of_le h2))).trans
      (tsub_self _)
    rw [← Measure.sub_add_cancel_of_le h2, Measure.measure_univ_eq_zero.mp hsub0, zero_add]
  have hV1_fst : V₁'.fst = Q := by
    have := isFiniteMeasure_of_le (Q + E) h1f
    have h := TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero V₁'.fst V₂'.fst hW1_zero
    rwa [hV2_eq, (hpvf Q hQ).2] at h
  have hbd1 : gWassDist (V₁'.map Φ) ((V Q).map Φ) ≤ Δ * Lφ * E.real univ + ε := by
    have := Measure.isFiniteMeasure_map V₁' Φ; have := Measure.isFiniteMeasure_map (V Q) Φ
    have hgw := genWassersteinEDist_map_add_le_of_sub hΔ (le_rfl : V₁' ≤ V₁') h2 hT hopt
    rw [show V₁' univ = T univ by rw [← hT.fst_eq, Measure.fst_univ],
      show (V Q) univ = T univ by rw [← hV2_eq, ← hT.snd_eq, Measure.snd_univ],
      tsub_self, zero_add, zero_add, hW1_zero, zero_add] at hgw
    have htot := hgw.trans ((mul_le_mul_right hT_vel.le _).trans_eq (ENNReal.ofReal_mul hΔ).symm)
    rw [← ofReal_gWassDist (V₁'.map Φ) ((V Q).map Φ), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hΔ (add_nonneg (mul_nonneg hLφ measureReal_nonneg) hδ.le))] at htot
    have : Δ * δ ≤ ε := by dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  let W_E := V (Q + E) - V₁'
  have := isFiniteMeasure_of_le (V (Q + E)) (Measure.sub_le : W_E ≤ V (Q + E))
  have hsplit : V (Q + E) = V₁' + W_E := by rw [add_comm V₁' W_E, Measure.sub_add_cancel_of_le h1]
  have hWE_fst : W_E.fst = E := by
    have hsum : Q + W_E.fst = Q + E := by
      calc Q + W_E.fst = V₁'.fst + W_E.fst := by rw [hV1_fst]
        _ = (V₁' + W_E).fst := Measure.fst_add.symm
        _ = (V (Q + E)).fst := by rw [← hsplit]
        _ = Q + E := (hpvf (Q + E) hQE).2
    ext s _; have := congrArg (· s) hsum; simp only [add_apply] at this
    exact (ENNReal.add_right_inj (measure_ne_top Q s)).mp this
  have hbd2 : gWassDist (W_E.map Φ) E ≤ Δ * Mφ * E.real univ := by
    have h := gWassDist_map_pair_le hΦ measurable_fst (mul_nonneg hΔ hMφ) <|
      ae_mono (Measure.sub_le : W_E ≤ V (Q + E)) <| hvel.mono fun p hp ↦ by
        rw [dist_eq_norm, show Φ p - p.1 = Δ • p.2 by dsimp only [Φ]; abel, norm_smul,
          Real.norm_of_nonneg hΔ]; exact mul_le_mul_of_nonneg_left hp hΔ
    rwa [show W_E.map Prod.fst = E from hWE_fst, show W_E.real univ = E.real univ by
      rw [Measure.real, Measure.real, ← Measure.fst_univ, hWE_fst]] at h
  have := Measure.isFiniteMeasure_map V₁' Φ; have := Measure.isFiniteMeasure_map W_E Φ
  have := Measure.isFiniteMeasure_map (V Q) Φ
  rw [show (V (Q + E)).map Φ = V₁'.map Φ + W_E.map Φ by rw [hsplit, Measure.map_add _ _ hΦ]]
  linarith [gWassDist_add_le (V₁'.map Φ) (W_E.map Φ) ((V Q).map Φ) E]

/-! ### 3. Short-Time `O(h²)` Euler-LAS Comparison -/

private theorem gWassDist_spaceApprox_bound {N : ℕ} (hN : 1 ≤ N) {R M : ℝ}
    {μ : Measure (Euc 1)} (hμ : IsCompactFiniteMeasure μ)
    (hsupp : μ.support ⊆ Metric.ball 0 R) (hRN : R ≤ (N : ℝ)) (hm : μ.real univ ≤ M) :
    gWassDist (spaceApprox N μ) μ ≤ M / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsp := gWassDist_spaceApprox_le hN hμ (hsupp.trans (Metric.ball_subset_ball hRN))
  have hstep : spaceStep N ≤ 1 / (N : ℝ) := by
    rw [spaceStep_def]; exact one_div_le_one_div_of_le hNr (by nlinarith)
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hsp
  exact hsp.trans ((mul_le_mul hstep hm ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))

private theorem div_lt_of_gt_div {C δ : ℝ} {N : ℕ} (hC : 0 < C) (hδ : 0 < δ)
    (hN : C / δ < (N : ℝ)) : C / (N : ℝ) < δ :=
  (div_lt_iff₀ ((div_pos hC hδ).trans hN)).mpr (by linarith [(div_lt_iff₀ hδ).mp hN])

private theorem gWassDist_map_velApprox_sub_le {n N : ℕ} (hN : 1 ≤ N) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {Vμ : Measure (TangentEuc n)} [IsFiniteMeasure Vμ]
    (hfst : Vμ.fst.support ⊆ spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ Vμ.support, p.2 ∈ Metric.ball 0 (N : ℝ)) :
    gWassDist ((velApprox N Vμ).map (fun p : TangentEuc n ↦ p.1 + Δ • p.2))
        (Vμ.map (fun p : TangentEuc n ↦ p.1 + Δ • p.2)) ≤
      Δ * (Real.sqrt n * velStep N) * Vμ.real univ := by
  have hΦ : Measurable fun p : TangentEuc n ↦ p.1 + Δ • p.2 :=
    measurable_fst.add (measurable_snd.const_smul Δ)
  have hq : Measurable fun p : TangentEuc n ↦ (p.1, velQuantizer N p.2) :=
    measurable_fst.prodMk ((measurable_velQuantizer N).comp measurable_snd)
  rw [velApprox_eq_map_velQuantizer hN hfst fun p hp ↦ Metric.ball_subset_closedBall (hvel p hp),
    Measure.map_map hΦ hq]
  exact gWassDist_map_pair_le (hΦ.comp hq) hΦ (by rw [velStep_def]; positivity) <|
    (ae_iff.mpr Vμ.measure_compl_support).mono fun p hp ↦ by
      obtain ⟨j, _, hvj⟩ := mem_iUnion₂.mp (ball_subset_biUnion_velCell hN (hvel p hp))
      have hqd : ‖velQuantizer N p.2 - p.2‖ ≤ Real.sqrt n * velStep N := by
        rw [velQuantizer_eq_of_mem hN hvj, norm_sub_rev]; exact norm_sub_velGridPoint_le hN hvj
      change dist (p.1 + Δ • velQuantizer N p.2) (p.1 + Δ • p.2) ≤ _
      rw [dist_eq_norm, show (p.1 + Δ • velQuantizer N p.2) - (p.1 + Δ • p.2) =
        Δ • (velQuantizer N p.2 - p.2) by rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg hΔ]
      exact mul_le_mul_of_nonneg_left hqd hΔ

private theorem discrete_gronwall_loc {d : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) :
    ∀ k : ℕ, (∀ j < k, d (j + 1) ≤ (1 + a) * d j + b) →
      d k ≤ (1 + a) ^ k * d 0 + ((1 + a) ^ k - 1) / a * b := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hstep
    have hmul := mul_le_mul_of_nonneg_left (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      (by linarith : (0 : ℝ) ≤ 1 + a)
    have hnext := hstep k (Nat.lt_succ_self k)
    have halg : (1 + a) * ((1 + a) ^ k * d 0 + ((1 + a) ^ k - 1) / a * b) + b =
        (1 + a) ^ (k + 1) * d 0 + ((1 + a) ^ (k + 1) - 1) / a * b := by field_simp [ha.ne']; ring
    linarith only [hmul, hnext, halg]

private theorem exp_sub_one_le_mul_exp {u U : ℝ} (hu : 0 ≤ u) (hU : u ≤ U) :
    Real.exp u - 1 ≤ u * Real.exp U := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * (1 - u) ≤ 1 := (mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  exact (by nlinarith : Real.exp u - 1 ≤ u * Real.exp u).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) hu)

private theorem floor_grid_props {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ t ∧
    t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ∈ Icc 0 (timeStep N) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ t := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg ht hNr.le)
  have h2 : t < ((Nat.floor (t * (N : ℝ)) : ℝ) + 1) * timeStep N := by
    rw [timeStep_def, mul_one_div, lt_div_iff₀ hNr]; exact Nat.lt_floor_add_one (t * (N : ℝ))
  exact ⟨h1, sub_nonneg.mpr h1, by linarith⟩

private theorem eulerLASCurve_grid_eq {m n N : ℕ} (hN : 1 ≤ N)
    {g : Euc m → Measure (Euc n) → Euc m} {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)} (hV : IsPVF V) (x₀ : Euc m)
    (μ₀ : Measure (Euc n)) (j : ℕ)
    (hcf : IsCompactFiniteMeasure (eulerLASStep N g V s x₀ μ₀ j).2)
    (hgrid : (eulerLASStep N g V s x₀ μ₀ j).2.support ⊆
      spaceGridPoint N '' (spaceGridIndices n N : Set (Fin n → ℤ)))
    (hvel : ∀ p ∈ (V (eulerLASStep N g V s x₀ μ₀ j).2).support, p.2 ∈ Metric.ball 0 (N : ℝ)) :
    eulerLASCurve N g V s x₀ μ₀ ((j : ℝ) * timeStep N) = eulerLASStep N g V s x₀ μ₀ j := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  rw [eulerLASCurve_def, show (j : ℝ) * timeStep N * (N : ℝ) = (j : ℝ) by
    rw [timeStep_def]; field_simp [hNr.ne'], Nat.floor_natCast, sub_self]
  exact eulerLASInterp_zero_eq hN hV x₀ μ₀ j hcf hgrid hvel

section QuantileCoupled

variable {m : ℕ} {g : Euc m → Measure (Euc 1) → Euc m} {φ : ℝ → ℝ}
  {s : Measure (Euc 1) → Euc m → Measure (Euc 1)}
  (hA : ODEMDEAssumptions g (liftPVF1D (quantilePVF φ)) s)
  {Rbar T Lφ Mφ : ℝ} (hRbar_pos : 0 < Rbar)
  (hRbar : ∀ μ x, IsCompactFiniteMeasure μ →
    IsCompactFiniteMeasure (s μ x) ∧ (s μ x).support ⊆ Metric.ball 0 Rbar ∧
      (s μ x).real univ ≤ Rbar)
  (hT : 0 < T) (hLφ : 0 ≤ Lφ) (hMφ : 0 ≤ Mφ)
  (hφ_mono : MonotoneOn φ (Ioo (0 : ℝ) 1)) (hφ_meas : Measurable φ)
  (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
  (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)

include hA hRbar_pos hRbar hT hLφ hMφ hφ_mono hφ_meas hφ_lip hφ_bdd

/-- Uniform short-time `O(h² + 1 / N)` approximation of the full Euler-LAS curve by the explicit
first-order quantile germ `(x + h • g(x, μ), Φ_h(μ) + h • s[μ, x])`. -/
theorem eulerLASCurve_short_time_close {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
        ‖x‖ ≤ M → μ.support ⊆ Metric.ball 0 R → μ.real univ ≤ M → ∀ h ∈ Icc 0 T,
          stateDist (eulerLASCurve N g (liftPVF1D (quantilePVF φ)) s x μ h)
            (x + h • g x μ, quantileFlow φ h μ + ENNReal.ofReal h • s μ x) ≤
              C₁ * h ^ 2 + C₂ / (N : ℝ) := by
  let V := liftPVF1D (quantilePVF φ)
  obtain ⟨_, _, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₁, hN₁_1, _, hCV_N₁, hbd⟩ :=
    lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR hM
  obtain ⟨L_t, hLt_pos, N₂, _, hlip⟩ := eulerLASCurve_lipschitz_time hA hT hR hM
  obtain ⟨M_s, hMs_pos, hMs⟩ := hA.lip_s; obtain ⟨Cg, hCg_pos, hCg⟩ := hA.growth_g
  let Rg : ℝ := max (max X_tot M) (max R_tot R) + 1
  obtain ⟨L_g, hLg_pos, hLg⟩ := hA.lip_g Rg (by positivity)
  let N₀ : ℕ := max (max N₁ N₂) (max (Nat.ceil R) (Nat.ceil Rbar))
  let aL : ℝ := Lφ + 1; let E_T : ℝ := Real.exp (aL * T)
  let A₁ : ℝ := (Lφ + Mφ) * Rbar + M_s * L_t; let A₂ : ℝ := M_tot + Rbar + M_s * M
  let C₁ : ℝ := E_T * A₁ + L_g * L_t + 1
  let C₂ : ℝ := E_T * M + E_T * A₂ * T + L_t + Mφ * M + Rbar + L_g * M * T + Cg * (1 + M + M) + 1
  refine ⟨C₁, by positivity, C₂, by positivity, N₀, by omega,
    fun N hN x μ hμ hx hμ_supp hμ_mass h hh ↦ ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN_1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hR_N : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (by omega))
  have hRbar_N : Rbar ≤ (N : ℝ) := (Nat.le_ceil Rbar).trans (Nat.cast_le.mpr (by omega))
  let Δ := timeStep N; have hΔ_pos : 0 < Δ := by dsimp only [Δ]; rw [timeStep_def]; positivity
  let ℓ := Nat.floor (h * (N : ℝ)); let τ := h - (ℓ : ℝ) * Δ
  obtain ⟨hℓ_le_h, hτ_mem⟩ := floor_grid_props hN_1 hh.1
  have hℓ_T : (ℓ : ℝ) * Δ ≤ T := hℓ_le_h.trans hh.2
  have := hμ.isFiniteMeasure; obtain ⟨hs₀_cf, _, hs₀_mass⟩ := hRbar μ x hμ
  have := hs₀_cf.isFiniteMeasure
  have hstep_at : ∀ j : ℕ, (j : ℝ) * Δ ≤ T →
      eulerLASCurve N g V s x μ ((j : ℝ) * Δ) = eulerLASStep N g V s x μ j := fun j hj ↦ by
    have h0 := hbd N hN1 x μ hμ hx hμ_supp hμ_mass j hj 0 ⟨le_rfl, hΔ_pos.le⟩
    exact eulerLASCurve_grid_eq hN_1 hA.isPVF x μ j h0.1 h0.2.2.1 fun r hr ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [h0.2.2.2.2.2.2.2.1 r hr, hCV_N₁.trans (Nat.cast_le.mpr hN1)]
  have hsp0 : gWassDist (spaceApprox N μ) μ ≤ M / (N : ℝ) :=
    gWassDist_spaceApprox_bound hN_1 hμ hμ_supp hR_N hμ_mass
  have hp_dist : ∀ j : ℕ, (j : ℝ) * Δ ≤ h →
      stateDist (eulerLASStep N g V s x μ j) (x, μ) ≤ L_t * h + M / (N : ℝ) := fun j hj ↦ by
    have h0 := hbd N hN1 x μ hμ hx hμ_supp hμ_mass j (hj.trans hh.2) 0 ⟨le_rfl, hΔ_pos.le⟩
    have := h0.1.isFiniteMeasure
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := μ)).isFiniteMeasure
    have hl := hlip N hN2 x μ hμ hx hμ_supp hμ_mass ((j : ℝ) * Δ) ⟨by positivity, hj.trans hh.2⟩
      0 ⟨le_rfl, hT.le⟩
    rw [hstep_at j (hj.trans hh.2), show eulerLASCurve N g V s x μ 0 = (x, spaceApprox N μ) by
      simpa [eulerLASStep_zero] using hstep_at 0 (by simp [hT.le]), sub_zero,
      abs_of_nonneg (by positivity)] at hl
    linarith [stateDist_triangle (eulerLASStep N g V s x μ j) (x, spaceApprox N μ) (x, μ),
      show stateDist (x, spaceApprox N μ) (x, μ) ≤ M / (N : ℝ) by simpa [stateDist_def] using hsp0,
      mul_le_mul_of_nonneg_left hj hLt_pos.le]
  let νref : ℝ → Measure (Euc 1) := fun t ↦ quantileFlow φ t μ + ENNReal.ofReal t • s μ x
  have hνref_cf : ∀ t : ℝ, IsCompactFiniteMeasure (νref t) := fun t ↦
    isCompactFiniteMeasure_add (isCompactFiniteMeasure_quantileFlow hφ_meas hφ_bdd t hμ)
      (isCompactFiniteMeasure_smul hs₀_cf (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top)
  let d : ℕ → ℝ := fun j ↦ gWassDist (eulerLASStep N g V s x μ j).2 (νref ((j : ℝ) * Δ))
  have hd_step : ∀ j < ℓ, d (j + 1) ≤ (1 + aL * Δ) * d j + Δ * (A₁ * h + A₂ / (N : ℝ)) := by
    intro j hj
    have hj_le : (j : ℝ) * Δ ≤ h :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hΔ_pos.le).trans hℓ_le_h
    have h0 := hbd N hN1 x μ hμ hx hμ_supp hμ_mass j (hj_le.trans hh.2) 0 ⟨le_rfl, hΔ_pos.le⟩
    let p := eulerLASStep N g V s x μ j
    have hp_vel : ∀ r ∈ (V p.2).support, r.2 ∈ Metric.ball 0 (N : ℝ) := fun r hr ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [h0.2.2.2.2.2.2.2.1 r hr, hCV_N₁.trans (Nat.cast_le.mpr hN1)]
    have hp_z := eulerLASInterp_zero_eq hN_1 hA.isPVF x μ j h0.1 h0.2.2.1 hp_vel
    have hp_mass : p.2.real univ ≤ M_tot := by
      have := h0.2.2.2.1.trans h0.2.2.2.2.1; rwa [hp_z] at this
    obtain ⟨hVp_cf, hVp_fst⟩ := isPVF_iff.mp hA.isPVF p.2 h0.1
    obtain ⟨hsp_cf, hsp_supp, hsp_mass⟩ := hRbar p.2 p.1 h0.1
    let tj := (j : ℝ) * Δ; have htj_nn : 0 ≤ tj := by positivity
    let Qj := quantileFlow φ tj μ; let Ej := ENNReal.ofReal tj • s μ x
    have hQj_cf := isCompactFiniteMeasure_quantileFlow hφ_meas hφ_bdd tj hμ
    have hEj_cf := isCompactFiniteMeasure_smul hs₀_cf (c := ENNReal.ofReal tj) ENNReal.ofReal_ne_top
    have hνj_cf := isCompactFiniteMeasure_add hQj_cf hEj_cf
    have := h0.1.isFiniteMeasure; have := hVp_cf.isFiniteMeasure; have := hsp_cf.isFiniteMeasure
    have := hQj_cf.isFiniteMeasure; have := hEj_cf.isFiniteMeasure; have := hνj_cf.isFiniteMeasure
    have := (isPVF_iff.mp hA.isPVF _ hQj_cf).1.isFiniteMeasure
    have := (isPVF_iff.mp hA.isPVF _ hνj_cf).1.isFiniteMeasure
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := s p.2 p.1)).isFiniteMeasure
    have : IsFiniteMeasure (velApprox N (V p.2)) := by
      rw [velApprox_eq_map_velQuantizer hN_1 (hVp_fst.symm ▸ h0.2.2.1)
        fun r hr ↦ Metric.ball_subset_closedBall (hp_vel r hr)]
      exact Measure.isFiniteMeasure_map _ _
    let Φ : TangentEuc 1 → Euc 1 := fun q ↦ q.1 + Δ • q.2
    have := Measure.isFiniteMeasure_map (velApprox N (V p.2)) Φ
    have := Measure.isFiniteMeasure_map (V p.2) Φ
    have := Measure.isFiniteMeasure_map (V (Qj + Ej)) Φ; have :=
      Measure.isFiniteMeasure_map (V Qj) Φ
    have := (isCompactFiniteMeasure_smul (isCompactFiniteMeasure_spaceApprox (N := N)
      (μ := s p.2 p.1)) (c := ENNReal.ofReal Δ) ENNReal.ofReal_ne_top).isFiniteMeasure
    have := (isCompactFiniteMeasure_smul hs₀_cf (c := ENNReal.ofReal Δ)
      ENNReal.ofReal_ne_top).isFiniteMeasure
    have hA1 : gWassDist ((velApprox N (V p.2)).map Φ) ((V p.2).map Φ) ≤ Δ * (M_tot / (N : ℝ)) := by
      have h1 := gWassDist_map_velApprox_sub_le hN_1 hΔ_pos.le (hVp_fst.symm ▸ h0.2.2.1) hp_vel
      simp only [Nat.cast_one, Real.sqrt_one, one_mul, velStep_def] at h1
      rw [show (V p.2).real univ = p.2.real univ by
        rw [Measure.real, Measure.real, ← Measure.fst_univ, hVp_fst]] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hp_mass (by positivity)).trans_eq (by ring))
    have hB1 : gWassDist ((V p.2).map Φ) ((V (Qj + Ej)).map Φ) ≤ (1 + aL * Δ) * d j :=
      (show gWassDist ((V p.2).map Φ) ((V (Qj + Ej)).map Φ) ≤ (1 + Lφ * Δ) * d j by
        simpa [d, νref, Qj, Ej, tj, mul_comm Δ Lφ] using
          gWassDist_map_add_quantilePVF_le hLφ hΔ_pos.le hφ_lip hφ_meas hφ_bdd h0.1 hνj_cf).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [aL]; linarith) (gWassDist_nonneg _ _))
    have hC1 : gWassDist ((V (Qj + Ej)).map Φ) ((V Qj).map Φ + Ej) ≤
        Δ * ((Lφ + Mφ) * Rbar * h) := by
      have hEm : Ej.real univ ≤ Rbar * h := by
        rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal htj_nn]
        exact (mul_le_mul hj_le hs₀_mass ENNReal.toReal_nonneg hh.1).trans_eq (mul_comm _ _)
      exact (gWassDist_map_add_quantilePVF_add_le hLφ hMφ hΔ_pos.le hφ_lip hφ_meas hφ_bdd
        hQj_cf hEj_cf).trans ((mul_le_mul_of_nonneg_left hEm (by positivity)).trans_eq (by ring))
    have hD1 : gWassDist (ENNReal.ofReal Δ • spaceApprox N (s p.2 p.1))
        (ENNReal.ofReal Δ • s μ x) ≤ Δ * (Rbar / (N : ℝ) + M_s * (L_t * h + M / (N : ℝ))) := by
      rw [gWassDist_smul_ofReal hΔ_pos.le]; refine mul_le_mul_of_nonneg_left ?_ hΔ_pos.le
      linarith [gWassDist_triangle continuous_edist.measurable
          (spaceApprox N (s p.2 p.1)) (s p.2 p.1) (s μ x),
        gWassDist_spaceApprox_bound hN_1 hsp_cf hsp_supp hRbar_N hsp_mass,
        (hMs p.1 x p.2 μ h0.1 hμ).trans
          (mul_le_mul_of_nonneg_left (by simpa [stateDist_def] using hp_dist j hj_le) hMs_pos.le)]
    dsimp only [d, νref]
    rw [eulerLASStep_succ_eq_interp, eulerLASInterp_snd_eq_map_add,
      show ((j + 1 : ℕ) : ℝ) * Δ = tj + Δ by dsimp only [tj]; push_cast; ring,
      ← map_add_smul_quantilePVF_quantileFlow hφ_mono hφ_meas htj_nn,
      ENNReal.ofReal_add htj_nn hΔ_pos.le, add_smul, ← add_assoc]
    linarith [gWassDist_add_le ((velApprox N (V p.2)).map Φ)
        (ENNReal.ofReal Δ • spaceApprox N (s p.2 p.1)) ((V Qj).map Φ + Ej)
        (ENNReal.ofReal Δ • s μ x),
      gWassDist_triangle continuous_edist.measurable ((velApprox N (V p.2)).map Φ)
        ((V p.2).map Φ) ((V Qj).map Φ + Ej),
      gWassDist_triangle continuous_edist.measurable ((V p.2).map Φ)
        ((V (Qj + Ej)).map Φ) ((V Qj).map Φ + Ej),
      show Δ * (M_tot / (N : ℝ)) + Δ * ((Lφ + Mφ) * Rbar * h) +
        Δ * (Rbar / (N : ℝ) + M_s * (L_t * h + M / (N : ℝ))) =
        Δ * (A₁ * h + A₂ / (N : ℝ)) by dsimp only [A₁, A₂]; ring]
  have haL_pos : 0 < aL := by dsimp only [aL]; positivity
  have hgron := discrete_gronwall_loc (a := aL * Δ) (b := Δ * (A₁ * h + A₂ / (N : ℝ)))
    (mul_pos haL_pos hΔ_pos) ℓ hd_step
  have hd0 : d 0 ≤ M / (N : ℝ) := by simpa [d, νref, eulerLASStep_zero] using hsp0
  have hpow_le : (1 + aL * Δ) ^ ℓ ≤ Real.exp (aL * ((ℓ : ℝ) * Δ)) :=
    (pow_le_pow_left₀ (by positivity)
      (show 1 + aL * Δ ≤ Real.exp (aL * Δ) by linarith [Real.add_one_le_exp (aL * Δ)]) ℓ).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hd_ℓ : d ℓ ≤ E_T * A₁ * h ^ 2 + (E_T * M + E_T * A₂ * T) / (N : ℝ) := by
    have hdiv : ((1 + aL * Δ) ^ ℓ - 1) / aL ≤ E_T * h := (div_le_iff₀ haL_pos).mpr <| by
      have := (sub_le_sub_right hpow_le 1).trans
        ((exp_sub_one_le_mul_exp (by positivity) (mul_le_mul_of_nonneg_left hℓ_T haL_pos.le)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le_h haL_pos.le)
            (Real.exp_pos _).le))
      linarith
    have hterm1 : (1 + aL * Δ) ^ ℓ * d 0 ≤ E_T * M / (N : ℝ) :=
      (mul_le_mul (hpow_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hℓ_T haL_pos.le)))
        hd0 (gWassDist_nonneg _ _) (Real.exp_pos _).le).trans_eq (by ring)
    have hA1_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
    have hA2_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
    have hterm2 : ((1 + aL * Δ) ^ ℓ - 1) / (aL * Δ) * (Δ * (A₁ * h + A₂ / (N : ℝ))) ≤
        E_T * A₁ * h ^ 2 + E_T * A₂ * T / (N : ℝ) := by
      rw [show ((1 + aL * Δ) ^ ℓ - 1) / (aL * Δ) * (Δ * (A₁ * h + A₂ / (N : ℝ))) =
        ((1 + aL * Δ) ^ ℓ - 1) / aL * (A₁ * h + A₂ / (N : ℝ)) by
          field_simp [hΔ_pos.ne', haL_pos.ne']]
      have hmul := mul_le_mul_of_nonneg_right hdiv
        (add_nonneg (mul_nonneg hA1_nn hh.1) (div_nonneg hA2_nn hNr.le))
      have hT_bd : E_T * h * (A₂ / (N : ℝ)) ≤ E_T * A₂ * T / (N : ℝ) := by
        rw [show E_T * h * (A₂ / (N : ℝ)) = E_T * A₂ * h / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh.2 (mul_nonneg (Real.exp_pos _).le hA2_nn)) hNr.le
      linarith [show E_T * h * (A₁ * h + A₂ / (N : ℝ)) =
        E_T * A₁ * h ^ 2 + E_T * h * (A₂ / (N : ℝ)) by ring]
    linarith [show E_T * M / (N : ℝ) + E_T * A₂ * T / (N : ℝ) =
      (E_T * M + E_T * A₂ * T) / (N : ℝ) by ring]
  have hode_ind : ∀ j : ℕ, (j : ℝ) * Δ ≤ h →
      ‖(eulerLASStep N g V s x μ j).1 - (x + ((j : ℝ) * Δ) • g x μ)‖ ≤
        ((j : ℝ) * Δ) * (L_g * (L_t * h + M / (N : ℝ))) := by
    intro j; induction j with
    | zero => intro _; simp [eulerLASStep_zero]
    | succ j ih =>
      intro hj1
      have hj : (j : ℝ) * Δ ≤ h := (by push_cast; nlinarith : (j : ℝ) * Δ ≤ _).trans hj1
      have h0 := hbd N hN1 x μ hμ hx hμ_supp hμ_mass j (hj.trans hh.2) 0 ⟨le_rfl, hΔ_pos.le⟩
      have hp_z := eulerLASInterp_zero_eq hN_1 hA.isPVF x μ j h0.1 h0.2.2.1 fun r hr ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [h0.2.2.2.2.2.2.2.1 r hr, hCV_N₁.trans (Nat.cast_le.mpr hN1)]
      have hgd : ‖g (eulerLASStep N g V s x μ j).1 (eulerLASStep N g V s x μ j).2 - g x μ‖ ≤
          L_g * (L_t * h + M / (N : ℝ)) :=
        (hLg _ x _ μ h0.1 hμ
          (by have := h0.2.2.2.2.2.2.2.2.1; rw [hp_z] at this; dsimp only [Rg]
              linarith [le_max_left (max X_tot M) (max R_tot R), le_max_left X_tot M])
          (by dsimp only [Rg]
              linarith [le_max_left (max X_tot M) (max R_tot R), le_max_right X_tot M])
          (by have := h0.2.2.2.2.2.2.1; rw [hp_z] at this
              exact this.trans (Metric.ball_subset_ball (by
                dsimp only [Rg]
                linarith [le_max_right (max X_tot M) (max R_tot R), le_max_left R_tot R])))
          (hμ_supp.trans (Metric.ball_subset_ball (by
            dsimp only [Rg]
            linarith [le_max_right (max X_tot M) (max R_tot R), le_max_right R_tot R])))).trans
          (mul_le_mul_of_nonneg_left (by simpa [stateDist_def] using hp_dist j hj) hLg_pos.le)
      rw [show (eulerLASStep N g V s x μ (j + 1)).1 - (x + (((j + 1 : ℕ) : ℝ) * Δ) • g x μ) =
        ((eulerLASStep N g V s x μ j).1 - (x + ((j : ℝ) * Δ) • g x μ)) +
        Δ • (g (eulerLASStep N g V s x μ j).1 (eulerLASStep N g V s x μ j).2 - g x μ) by
          rw [eulerLASStep_succ]; dsimp only; push_cast; rw [add_mul, one_mul, add_smul, smul_sub]
          abel]
      have htri := norm_add_le ((eulerLASStep N g V s x μ j).1 - (x + ((j : ℝ) * Δ) • g x μ))
        (Δ • (g (eulerLASStep N g V s x μ j).1 (eulerLASStep N g V s x μ j).2 - g x μ))
      rw [norm_smul, Real.norm_of_nonneg hΔ_pos.le] at htri
      linarith [ih hj, mul_le_mul_of_nonneg_left hgd hΔ_pos.le,
        show ((j : ℝ) * Δ) * (L_g * (L_t * h + M / (N : ℝ))) +
          Δ * (L_g * (L_t * h + M / (N : ℝ))) =
          (((j + 1 : ℕ) : ℝ) * Δ) * (L_g * (L_t * h + M / (N : ℝ))) by push_cast; ring]
  have hode_ℓ : ‖(eulerLASStep N g V s x μ ℓ).1 - (x + ((ℓ : ℝ) * Δ) • g x μ)‖ ≤
      L_g * L_t * h ^ 2 + L_g * M * T / (N : ℝ) := by
    have h1 := (hode_ind ℓ hℓ_le_h).trans (mul_le_mul_of_nonneg_right hℓ_le_h
      (mul_nonneg hLg_pos.le (add_nonneg (mul_nonneg hLt_pos.le hh.1) (div_nonneg hM.le hNr.le))))
    have h2 : h * (L_g * (M / (N : ℝ))) ≤ L_g * M * T / (N : ℝ) := by
      rw [show h * (L_g * (M / (N : ℝ))) = L_g * M * h / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 (by positivity)) hNr.le
    linarith [show h * (L_g * (L_t * h + M / (N : ℝ))) =
      L_g * L_t * h ^ 2 + h * (L_g * (M / (N : ℝ))) by ring]
  have hbd_h := hbd N hN1 x μ hμ hx hμ_supp hμ_mass ℓ hℓ_T τ hτ_mem
  have := hbd_h.1.isFiniteMeasure
  have : IsFiniteMeasure (eulerLASCurve N g V s x μ h).2 := by
    rw [eulerLASCurve_def]; exact hbd_h.2.1.isFiniteMeasure
  have := (hνref_cf ((ℓ : ℝ) * Δ)).isFiniteMeasure; have := (hνref_cf h).isFiniteMeasure
  have hlip_frac : stateDist (eulerLASCurve N g V s x μ h) (eulerLASStep N g V s x μ ℓ) ≤
      L_t / (N : ℝ) := by
    rw [← hstep_at ℓ hℓ_T]
    have hl := hlip N hN2 x μ hμ hx hμ_supp hμ_mass h hh ((ℓ : ℝ) * Δ) ⟨by positivity, hℓ_T⟩
    rw [abs_of_nonneg hτ_mem.1] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left (by simpa [Δ, timeStep_def] using hτ_mem.2)
      hLt_pos.le).trans_eq (by ring))
  have href_frac : gWassDist (νref ((ℓ : ℝ) * Δ)) (νref h) ≤ (Mφ * M + Rbar) / (N : ℝ) := by
    have := (isCompactFiniteMeasure_quantileFlow hφ_meas hφ_bdd ((ℓ : ℝ) * Δ) hμ).isFiniteMeasure
    have := (isCompactFiniteMeasure_quantileFlow hφ_meas hφ_bdd h hμ).isFiniteMeasure
    have := (isCompactFiniteMeasure_smul hs₀_cf (c := ENNReal.ofReal ((ℓ : ℝ) * Δ))
      ENNReal.ofReal_ne_top).isFiniteMeasure
    have := (isCompactFiniteMeasure_smul hs₀_cf (c := ENNReal.ofReal h)
      ENNReal.ofReal_ne_top).isFiniteMeasure
    have habs : |(ℓ : ℝ) * Δ - h| ≤ 1 / (N : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg hτ_mem.1]; simpa [Δ, timeStep_def] using hτ_mem.2
    calc gWassDist (νref ((ℓ : ℝ) * Δ)) (νref h)
        ≤ gWassDist (quantileFlow φ ((ℓ : ℝ) * Δ) μ) (quantileFlow φ h μ) +
            gWassDist (ENNReal.ofReal ((ℓ : ℝ) * Δ) • s μ x) (ENNReal.ofReal h • s μ x) :=
          gWassDist_add_le _ _ _ _
      _ ≤ |(ℓ : ℝ) * Δ - h| * Mφ * μ.real univ + |(ℓ : ℝ) * Δ - h| * (s μ x).real univ :=
          add_le_add (gWassDist_quantileFlow_time_le hφ_meas hMφ hφ_bdd ((ℓ : ℝ) * Δ) h (μ := μ))
            (gWassDist_smul_ofReal_self_le (by positivity) hh.1 (s μ x))
      _ ≤ (1 / (N : ℝ)) * Mφ * M + (1 / (N : ℝ)) * Rbar :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right habs hMφ) hμ_mass measureReal_nonneg
            (by positivity))
            (mul_le_mul habs hs₀_mass measureReal_nonneg (by positivity))
      _ = (Mφ * M + Rbar) / (N : ℝ) := by ring
  have hode_frac : ‖(x + ((ℓ : ℝ) * Δ) • g x μ) - (x + h • g x μ)‖ ≤
      Cg * (1 + M + M) / (N : ℝ) := by
    rw [show (x + ((ℓ : ℝ) * Δ) • g x μ) - (x + h • g x μ) = (-τ) • g x μ by
      dsimp only [τ]; rw [neg_sub, sub_smul]; abel, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hτ_mem.1]
    exact (mul_le_mul (by simpa [Δ, timeStep_def] using hτ_mem.2)
      ((hCg x μ hμ).trans (mul_le_mul_of_nonneg_left
        (show 1 + ‖x‖ + μ.real univ ≤ 1 + M + M by linarith) hCg_pos.le))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htri_all := stateDist_triangle (eulerLASCurve N g V s x μ h) (eulerLASStep N g V s x μ ℓ)
    (x + h • g x μ, νref h)
  have hmid : stateDist (eulerLASStep N g V s x μ ℓ) (x + h • g x μ, νref h) ≤
      (E_T * A₁ + L_g * L_t) * h ^ 2 +
        (E_T * M + E_T * A₂ * T + Mφ * M + Rbar + L_g * M * T + Cg * (1 + M + M)) / (N : ℝ) := by
    rw [stateDist_def]
    linarith [norm_sub_le_norm_sub_add_norm_sub (eulerLASStep N g V s x μ ℓ).1
        (x + ((ℓ : ℝ) * Δ) • g x μ) (x + h • g x μ),
      gWassDist_triangle continuous_edist.measurable
        (eulerLASStep N g V s x μ ℓ).2 (νref ((ℓ : ℝ) * Δ)) (νref h),
      show (E_T * M + E_T * A₂ * T) / (N : ℝ) + (Mφ * M + Rbar) / (N : ℝ) +
        L_g * M * T / (N : ℝ) + Cg * (1 + M + M) / (N : ℝ) =
        (E_T * M + E_T * A₂ * T + Mφ * M + Rbar + L_g * M * T + Cg * (1 + M + M)) / (N : ℝ)
      by ring]
  linarith [mul_le_mul_of_nonneg_right (show E_T * A₁ + L_g * L_t ≤ C₁ by dsimp only [C₁]; linarith)
      (sq_nonneg h),
    (show (E_T * M + E_T * A₂ * T + Mφ * M + Rbar + L_g * M * T + Cg * (1 + M + M)) / (N : ℝ) +
        L_t / (N : ℝ) ≤ C₂ / (N : ℝ) by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by dsimp only [C₂]; linarith) hNr.le)]

private theorem stateDist_subseq_short_time_close {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {S : ℝ → Euc m → Measure (Euc 1) → Euc m × Measure (Euc 1)}
    (hS_cf : ∀ x μ, IsCompactFiniteMeasure μ → ∀ h ∈ Icc 0 T, IsCompactFiniteMeasure (S h x μ).2)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hψ_unif : ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
        stateDist (eulerLASCurve (ψ k) g (liftPVF1D (quantilePVF φ)) s x μ t) (S t x μ) < ε) :
    ∃ C > (0 : ℝ), ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
      ‖x‖ ≤ M → μ.support ⊆ Metric.ball 0 R → μ.real univ ≤ M → ∀ h ∈ Icc 0 T,
        stateDist (S h x μ) (x + h • g x μ, quantileFlow φ h μ + ENNReal.ofReal h • s μ x) ≤
          C * h ^ 2 := by
  obtain ⟨C₁, hC₁, C₂, hC₂, N₁, _, hclose⟩ := eulerLASCurve_short_time_close hA hRbar_pos hRbar hT
    hLφ hMφ hφ_mono hφ_meas hφ_lip hφ_bdd hR hM
  obtain ⟨_, _, _, _, _, _, _, _, N₂, _, _, _, hbd⟩ :=
    eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR hM
  refine ⟨C₁, hC₁, fun x μ hμ hx hμ_supp hμ_mass h hh ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := hψ_unif x μ hμ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C₂ / (ε / 2))
  let k := max (max K₁ K₂) (max N₁ N₂); have hψk : k ≤ ψ k := hψ.id_le k
  have := (hS_cf x μ hμ h hh).isFiniteMeasure
  have := (hbd (ψ k) (by omega) x μ hμ hx hμ_supp hμ_mass h hh).1.isFiniteMeasure
  have : IsFiniteMeasure (quantileFlow φ h μ + ENNReal.ofReal h • s μ x) :=
    (isCompactFiniteMeasure_add (isCompactFiniteMeasure_quantileFlow hφ_meas hφ_bdd h hμ)
      (isCompactFiniteMeasure_smul (hRbar μ x hμ).1 (c := ENNReal.ofReal h)
        ENNReal.ofReal_ne_top)).isFiniteMeasure
  have herr : C₂ / (ψ k : ℝ) < ε / 2 :=
    div_lt_of_gt_div hC₂ (half_pos hε) (hK₂.trans_le (Nat.cast_le.mpr (by omega)))
  have htri := stateDist_triangle (S h x μ)
    (eulerLASCurve (ψ k) g (liftPVF1D (quantilePVF φ)) s x μ h)
    (x + h • g x μ, quantileFlow φ h μ + ENNReal.ofReal h • s μ x)
  rw [stateDist_comm (S h x μ) (eulerLASCurve (ψ k) g (liftPVF1D (quantilePVF φ)) s x μ h)] at htri
  linarith [hK₁ k (by omega) h hh, hclose (ψ k) (by omega) x μ hμ hx hμ_supp hμ_mass h hh]

/-- Uniform short-time `O(h²)` comparison between any subsequential Euler-LAS limit `S` and
`Φ_h(μ) + h • s[μ, x]` on bounded balls `(R, M)`. -/
theorem eulerLAS_subseq_short_time_close {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {S : ℝ → Euc m → Measure (Euc 1) → Euc m × Measure (Euc 1)}
    (hS_cf : ∀ x μ, IsCompactFiniteMeasure μ → ∀ h ∈ Icc 0 T, IsCompactFiniteMeasure (S h x μ).2)
    (hS_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
          stateDist (eulerLASCurve (ψ k) g (liftPVF1D (quantilePVF φ)) s x μ t) (S t x μ) < ε) :
    ∃ C > (0 : ℝ), ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
      ‖x‖ ≤ M → μ.support ⊆ Metric.ball 0 R → μ.real univ ≤ M → ∀ h ∈ Icc 0 T,
        gWassDist (S h x μ).2 (quantileFlow φ h μ + ENNReal.ofReal h • s μ x) ≤ C * h ^ 2 := by
  obtain ⟨ψ, hψ, hψ_unif⟩ := hS_sub
  obtain ⟨C, hC, hcl⟩ := stateDist_subseq_short_time_close hA hRbar_pos hRbar hT hLφ hMφ hφ_mono
    hφ_meas hφ_lip hφ_bdd hR hM hS_cf hψ hψ_unif
  exact ⟨C, hC, fun x μ hμ hx hs hm h hh ↦ by
    have h1 := hcl x μ hμ hx hs hm h hh; rw [stateDist_def] at h1
    linarith [norm_nonneg ((S h x μ).1 - (x + h • g x μ))]⟩

/-! ### 4. Main Uniqueness and Full-Sequence Convergence Theorem -/

private theorem eulerLAS_subseq_limit_eq_semigroup
    {S : ℝ → Euc m → Measure (Euc 1) → Euc m × Measure (Euc 1)} {φS : ℕ → ℕ} (hφS : StrictMono φS)
    (hS : IsLipschitzSemigroupWith g (liftPVF1D (quantilePVF φ)) s T Rbar S)
    (hS_unif : ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
        stateDist (eulerLASCurve (φS k) g (liftPVF1D (quantilePVF φ)) s x μ t) (S t x μ) < ε)
    {x₀ : Euc m} {μ₀ : Measure (Euc 1)} (hμ₀ : IsCompactFiniteMeasure μ₀)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {v : ℝ → Euc m × Measure (Euc 1)}
    {Rv Mv Lv : ℝ} (hRv : 0 < Rv) (hMv : 0 < Mv) (hLv : 0 ≤ Lv)
    (hv_bd : ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (v t).2 ∧ ‖(v t).1‖ ≤ Mv ∧
      (v t).2.support ⊆ Metric.ball 0 Rv ∧ (v t).2.real univ ≤ Mv / 2)
    (hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, stateDist (v t₁) (v t₂) ≤ Lv * |t₁ - t₂|)
    (hv_unif : ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
      stateDist (eulerLASCurve (ψ k) g (liftPVF1D (quantilePVF φ)) s x₀ μ₀ t) (v t) < ε) :
    ∀ t ∈ Icc 0 T, S t x₀ μ₀ = v t := by
  let V := liftPVF1D (quantilePVF φ)
  obtain ⟨R₀, hR₀, hμ₀_supp⟩ := hμ₀.exists_support_subset_ball
  let M₀ : ℝ := max ‖x₀‖ (μ₀.real univ) + 1
  have hx₀_le : ‖x₀‖ ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left ‖x₀‖ (μ₀.real univ)]
  have hm₀_le : μ₀.real univ ≤ M₀ := by dsimp only [M₀]; linarith [le_max_right ‖x₀‖ (μ₀.real univ)]
  obtain ⟨_, _, R_tot0, _, M_tot0, _, X_tot0, _, N_bd0, hNbd0_1, hRtot0_N, hCV0_N, hbd0⟩ :=
    lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR₀ (by positivity : 0 < M₀)
  let R₁ : ℝ := max (max R₀ R_tot0) Rv + 1; let M₁ : ℝ := max (max M₀ (max X_tot0 M_tot0)) Mv + 1
  obtain ⟨_, _, _, _, _, _, _, _, N_bd1, _, _, _, hbd1⟩ :=
    eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT (by positivity : 0 < R₁)
      (by positivity : 0 < M₁)
  obtain ⟨L_t1, hLt1_pos, N_lip1, _, hlip1⟩ :=
    eulerLASCurve_lipschitz_time hA hT (by positivity : 0 < R₁) (by positivity : 0 < M₁)
  obtain ⟨C_lip, hClip_pos, C_err, hCerr_pos, N_st1, _, hstab1⟩ :=
    eulerLASCurve_stability hA hT (by positivity : 0 < R₁) (by positivity : 0 < M₁)
  obtain ⟨C₁, hC₁, C₂, hC₂, N_cl1, _, hclose1⟩ := eulerLASCurve_short_time_close hA hRbar_pos hRbar
    hT hLφ hMφ hφ_mono hφ_meas hφ_lip hφ_bdd (by positivity : 0 < R₁) (by positivity : 0 < M₁)
  have hS_cf_all : ∀ x μ, IsCompactFiniteMeasure μ → ∀ h ∈ Icc 0 T,
      IsCompactFiniteMeasure (S h x μ).2 := fun x μ hμ h hh ↦
    ((isODEMDESolution_iff.mp
      ((isLipschitzSemigroupWith_iff.mp hS).2.2.1 x μ hμ)).2.2.2.1.choose_spec.2 h hh).1
  obtain ⟨C_S, _, hS_close⟩ := stateDist_subseq_short_time_close hA hRbar_pos hRbar hT hLφ hMφ
    hφ_mono hφ_meas hφ_lip hφ_bdd (by positivity : 0 < R₁) (by positivity : 0 < M₁)
    hS_cf_all hφS hS_unif
  have hv0 : v 0 = (x₀, μ₀) := by
    have := hμ₀.isFiniteMeasure; have := (hv_bd 0 ⟨le_rfl, hT.le⟩).1.isFiniteMeasure
    refine (stateDist_eq_zero_iff (v 0) (x₀, μ₀)).mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ ?_) (stateDist_nonneg _ _))
    obtain ⟨K₁, hK₁⟩ := hv_unif (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (M₀ / (ε / 2))
    let k := max (max K₁ K₂) (max N_bd0 (Nat.ceil R₀)); let N := ψ k
    have hψk : k ≤ N := hψ.id_le k
    have hN1 : 1 ≤ N := by omega
    have hN_bd0 : N_bd0 ≤ N := by omega
    have h0 := hbd0 N hN_bd0 x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hm₀_le 0 (by simp [hT.le]) 0
      ⟨le_rfl, by rw [timeStep_def]; positivity⟩
    have hcur0 : eulerLASCurve N g V s x₀ μ₀ 0 = (x₀, spaceApprox N μ₀) := by
      simpa [eulerLASStep_zero] using eulerLASCurve_grid_eq hN1 hA.isPVF x₀ μ₀ 0 h0.1 h0.2.2.1
        fun r hr ↦ by
          rw [Metric.mem_ball, dist_zero_right]
          linarith [h0.2.2.2.2.2.2.2.1 r hr, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)]
    have := (isCompactFiniteMeasure_spaceApprox (N := N) (μ := μ₀)).isFiniteMeasure
    have hsp' : stateDist (x₀, spaceApprox N μ₀) (x₀, μ₀) ≤ M₀ / (N : ℝ) := by
      rw [stateDist_def, sub_self, norm_zero, zero_add]
      exact gWassDist_spaceApprox_bound hN1 hμ₀ hμ₀_supp
        ((Nat.le_ceil R₀).trans (Nat.cast_le.mpr (by omega))) hm₀_le
    have herr : M₀ / (N : ℝ) < ε / 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))).mpr <| by
      have hK2N : M₀ / (ε / 2) < (N : ℝ) := hK₂.trans_le (Nat.cast_le.mpr (by omega))
      have := (div_lt_iff₀ (half_pos hε)).mp hK2N; linarith
    have h1 := hK₁ k (by omega) 0 ⟨le_rfl, hT.le⟩; dsimp only [V, N] at hcur0; rw [hcur0] at h1
    have htri := stateDist_triangle (v 0) (x₀, spaceApprox N μ₀) (x₀, μ₀)
    rw [stateDist_comm (v 0) (x₀, spaceApprox N μ₀)] at htri
    dsimp only [N] at htri hsp' herr; linarith
  have hquad : ∀ τ ∈ Icc 0 T, ∀ h ∈ Icc 0 T, τ + h ≤ T →
      stateDist (S h (v τ).1 (v τ).2) (v (τ + h)) ≤ (C_S + C₁) * h ^ 2 := by
    intro τ hτ h hh hτh
    have hτh_mem : τ + h ∈ Icc 0 T := ⟨by linarith [hτ.1, hh.1], hτh⟩
    obtain ⟨hvτ_cf, hvτ_x, hvτ_supp, hvτ_mass⟩ := hv_bd τ hτ
    have hvτ_x1 : ‖(v τ).1‖ ≤ M₁ := by
      dsimp only [M₁]; linarith [le_max_right (max M₀ (max X_tot0 M_tot0)) Mv]
    have hvτ_m1 : (v τ).2.real univ ≤ M₁ := by
      dsimp only [M₁]; linarith [le_max_right (max M₀ (max X_tot0 M_tot0)) Mv]
    have hvτ_s1 : (v τ).2.support ⊆ Metric.ball 0 R₁ := hvτ_supp.trans (Metric.ball_subset_ball (by
      dsimp only [R₁]; linarith [le_max_right (max R₀ R_tot0) Rv]))
    let ref := ((v τ).1 + h • g (v τ).1 (v τ).2,
      quantileFlow φ h (v τ).2 + ENNReal.ofReal h • s (v τ).2 (v τ).1)
    have : IsFiniteMeasure ref.2 :=
      (isCompactFiniteMeasure_add (isCompactFiniteMeasure_quantileFlow hφ_meas hφ_bdd h hvτ_cf)
        (isCompactFiniteMeasure_smul (hRbar _ _ hvτ_cf).1 (c := ENNReal.ofReal h)
          ENNReal.ofReal_ne_top)).isFiniteMeasure
    have := (hv_bd (τ + h) hτh_mem).1.isFiniteMeasure
    have := (hS_cf_all (v τ).1 (v τ).2 hvτ_cf h hh).isFiniteMeasure
    have hv_ref : stateDist (v (τ + h)) ref ≤ C₁ * h ^ 2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let η : ℝ := ε / (2 * (1 + Real.exp (C_lip * T)))
      let C_N : ℝ := (3 + Real.exp (C_lip * T)) * L_t1 + C_err + C₂ + 1
      obtain ⟨K₁, hK₁⟩ := hv_unif η (div_pos hε (by positivity))
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C_N / (ε / 2))
      let k := max (max K₁ K₂) (max (max N_bd0 N_bd1) (max N_lip1 (max N_st1 N_cl1)))
      let N := ψ k; have hψk : k ≤ N := hψ.id_le k; have hN1 : 1 ≤ N := by omega
      have hNr : (0 : ℝ) < (N : ℝ) := by positivity
      have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
      let ℓ₁ := Nat.floor (τ * (N : ℝ)); let t₁ := (ℓ₁ : ℝ) * timeStep N
      let ℓ₂ := Nat.floor (h * (N : ℝ)); let t₂ := (ℓ₂ : ℝ) * timeStep N
      obtain ⟨ht1_le, hτ_t1_mem⟩ := floor_grid_props hN1 hτ.1
      obtain ⟨ht2_le, hh_t2_mem⟩ := floor_grid_props hN1 hh.1
      have ht1_mem : t₁ ∈ Icc 0 T := ⟨by positivity, ht1_le.trans hτ.2⟩
      have ht2_mem : t₂ ∈ Icc 0 T := ⟨by positivity, ht2_le.trans hh.2⟩
      have ht12_mem : t₁ + t₂ ∈ Icc 0 T := ⟨add_nonneg ht1_mem.1 ht2_mem.1, by linarith⟩
      have hN_bd0 : N_bd0 ≤ N := by omega
      have hstep_at : ∀ j : ℕ, (j : ℝ) * timeStep N ≤ T →
          eulerLASCurve N g V s x₀ μ₀ ((j : ℝ) * timeStep N) = eulerLASStep N g V s x₀ μ₀ j :=
        fun j hj ↦ by
          have h0 := hbd0 N hN_bd0 x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hm₀_le j hj 0 ⟨le_rfl, hΔ_pos.le⟩
          exact eulerLASCurve_grid_eq hN1 hA.isPVF x₀ μ₀ j h0.1 h0.2.2.1 fun r hr ↦ by
            rw [Metric.mem_ball, dist_zero_right]
            linarith [h0.2.2.2.2.2.2.2.1 r hr, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)]
      let qN := eulerLASStep N g V s x₀ μ₀ ℓ₁
      have hbd_qN := hbd0 N hN_bd0 x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hm₀_le ℓ₁ ht1_mem.2 0
        ⟨le_rfl, hΔ_pos.le⟩
      have hqN_z := eulerLASInterp_zero_eq hN1 hA.isPVF x₀ μ₀ ℓ₁ hbd_qN.1 hbd_qN.2.2.1 fun r hr ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hbd_qN.2.2.2.2.2.2.2.1 r hr, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)]
      have hqN_ball : qN.2.support ⊆ Metric.ball 0 R_tot0 := by
        have := hbd_qN.2.2.2.2.2.2.1; rwa [hqN_z] at this
      have hqN_x : ‖qN.1‖ ≤ M₁ := by
        have := hbd_qN.2.2.2.2.2.2.2.2.1; rw [hqN_z] at this; dsimp only [M₁]
        linarith [le_max_left (max M₀ (max X_tot0 M_tot0)) Mv, le_max_right M₀ (max X_tot0 M_tot0),
          le_max_left X_tot0 M_tot0]
      have hqN_m : qN.2.real univ ≤ M₁ := by
        have := hbd_qN.2.2.2.1.trans hbd_qN.2.2.2.2.1; rw [hqN_z] at this; dsimp only [M₁]
        linarith [le_max_left (max M₀ (max X_tot0 M_tot0)) Mv, le_max_right M₀ (max X_tot0 M_tot0),
          le_max_right X_tot0 M_tot0]
      have hqN_s : qN.2.support ⊆ Metric.ball 0 R₁ := hqN_ball.trans (Metric.ball_subset_ball (by
        dsimp only [R₁]; linarith [le_max_left (max R₀ R_tot0) Rv, le_max_right R₀ R_tot0]))
      have hx₀_1 : ‖x₀‖ ≤ M₁ := by
        dsimp only [M₁]; linarith [le_max_left (max M₀ (max X_tot0 M_tot0)) Mv,
          le_max_left M₀ (max X_tot0 M_tot0)]
      have hm₀_1 : μ₀.real univ ≤ M₁ := by
        dsimp only [M₁]; linarith [le_max_left (max M₀ (max X_tot0 M_tot0)) Mv,
          le_max_left M₀ (max X_tot0 M_tot0)]
      have hμ₀_1 : μ₀.support ⊆ Metric.ball 0 R₁ := hμ₀_supp.trans (Metric.ball_subset_ball (by
        dsimp only [R₁]; linarith [le_max_left (max R₀ R_tot0) Rv, le_max_left R₀ R_tot0]))
      have hshift : eulerLASStep N g V s qN.1 qN.2 ℓ₂ = eulerLASStep N g V s x₀ μ₀ (ℓ₁ + ℓ₂) :=
        eulerLASStep_add N g V s x₀ μ₀ ℓ₁ ℓ₂ (spaceApprox_eulerLASStep_eq hN1 x₀ μ₀ ℓ₁
          (hqN_ball.trans ((Metric.ball_subset_ball
            (hRtot0_N.trans (Nat.cast_le.mpr hN_bd0))).trans Metric.ball_subset_closedBall)))
      have hbd_12 := hbd0 N hN_bd0 x₀ μ₀ hμ₀ hx₀_le hμ₀_supp hm₀_le (ℓ₁ + ℓ₂)
        (by push_cast; linarith [ht12_mem.2]) 0 ⟨le_rfl, hΔ_pos.le⟩
      have hsemi : eulerLASCurve N g V s qN.1 qN.2 t₂ = eulerLASCurve N g V s x₀ μ₀ (t₁ + t₂) := by
        rw [eulerLASCurve_grid_eq hN1 hA.isPVF qN.1 qN.2 ℓ₂ (hshift ▸ hbd_12.1)
            (hshift ▸ hbd_12.2.2.1) fun r hr ↦ by
              rw [hshift] at hr; rw [Metric.mem_ball, dist_zero_right]
              linarith [hbd_12.2.2.2.2.2.2.2.1 r hr, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)],
          hshift, show t₁ + t₂ = ((ℓ₁ + ℓ₂ : ℕ) : ℝ) * timeStep N by
            dsimp only [t₁, t₂]; push_cast; ring,
          hstep_at (ℓ₁ + ℓ₂) (by push_cast; linarith [ht12_mem.2])]
      have := (hbd1 N (by omega) x₀ μ₀ hμ₀ hx₀_1 hμ₀_1 hm₀_1 (τ + h) hτh_mem).1.isFiniteMeasure
      have := (hbd1 N (by omega) x₀ μ₀ hμ₀ hx₀_1 hμ₀_1 hm₀_1 (t₁ + t₂) ht12_mem).1.isFiniteMeasure
      have := (hbd1 N (by omega) x₀ μ₀ hμ₀ hx₀_1 hμ₀_1 hm₀_1 τ hτ).1.isFiniteMeasure
      have := (hbd1 N (by omega) (v τ).1 (v τ).2 hvτ_cf hvτ_x1 hvτ_s1 hvτ_m1 t₂
        ht2_mem).1.isFiniteMeasure
      have := (hbd1 N (by omega) (v τ).1 (v τ).2 hvτ_cf hvτ_x1 hvτ_s1 hvτ_m1 h hh).1.isFiniteMeasure
      have := hbd_qN.1.isFiniteMeasure; have := hvτ_cf.isFiniteMeasure
      have hτ_t1 : τ - t₁ ≤ 1 / (N : ℝ) := by simpa [t₁, ℓ₁, timeStep_def] using hτ_t1_mem.2
      have hh_t2 : h - t₂ ≤ 1 / (N : ℝ) := by simpa [t₂, ℓ₂, timeStep_def] using hh_t2_mem.2
      have hd1 : stateDist (v (τ + h)) (eulerLASCurve N g V s x₀ μ₀ (τ + h)) < η := by
        rw [stateDist_comm]; exact hK₁ k (by omega) (τ + h) hτh_mem
      have hd2 : stateDist (eulerLASCurve N g V s x₀ μ₀ (τ + h))
          (eulerLASCurve N g V s x₀ μ₀ (t₁ + t₂)) ≤ 2 * L_t1 / (N : ℝ) := by
        have habs : |(τ + h) - (t₁ + t₂)| ≤ 2 / (N : ℝ) := by
          rw [abs_of_nonneg (by linarith)]
          linarith [show 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
        exact (hlip1 N (by omega) x₀ μ₀ hμ₀ hx₀_1 hμ₀_1 hm₀_1 (τ + h) hτh_mem (t₁ + t₂)
          ht12_mem).trans ((mul_le_mul_of_nonneg_left habs hLt1_pos.le).trans_eq (by ring))
      have hqN_vτ : stateDist qN (v τ) ≤ η + L_t1 / (N : ℝ) := by
        have hl := hlip1 N (by omega) x₀ μ₀ hμ₀ hx₀_1 hμ₀_1 hm₀_1 t₁ ht1_mem τ hτ
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht1_le), hstep_at ℓ₁ ht1_mem.2] at hl
        have hτ_t1' : τ - (ℓ₁ : ℝ) * timeStep N ≤ 1 / (N : ℝ) := hτ_t1
        linarith [stateDist_triangle qN (eulerLASCurve N g V s x₀ μ₀ τ) (v τ),
          hK₁ k (by omega) τ hτ,
          hl.trans ((mul_le_mul_of_nonneg_left hτ_t1' hLt1_pos.le).trans_eq
            (by ring : L_t1 * (1 / (N : ℝ)) = L_t1 / (N : ℝ)))]
      have hd3 : stateDist (eulerLASCurve N g V s x₀ μ₀ (t₁ + t₂))
          (eulerLASCurve N g V s (v τ).1 (v τ).2 t₂) ≤
          Real.exp (C_lip * T) * (η + L_t1 / (N : ℝ)) + C_err / (N : ℝ) := by
        rw [← hsemi]
        linarith [hstab1 N (by omega) qN.1 (v τ).1 qN.2 (v τ).2 hbd_qN.1 hvτ_cf hqN_x hvτ_x1
            hqN_s hvτ_s1 hqN_m hvτ_m1 t₂ ht2_mem,
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2_mem.2 hClip_pos.le))
            hqN_vτ (stateDist_nonneg _ _) (Real.exp_pos _).le]
      have hd4 : stateDist (eulerLASCurve N g V s (v τ).1 (v τ).2 t₂)
          (eulerLASCurve N g V s (v τ).1 (v τ).2 h) ≤ L_t1 / (N : ℝ) := by
        have hl := hlip1 N (by omega) (v τ).1 (v τ).2 hvτ_cf hvτ_x1 hvτ_s1 hvτ_m1 t₂ ht2_mem h hh
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht2_le)] at hl
        exact hl.trans ((mul_le_mul_of_nonneg_left hh_t2 hLt1_pos.le).trans_eq (by ring))
      have hd5 := hclose1 N (by omega) (v τ).1 (v τ).2 hvτ_cf hvτ_x1 hvτ_s1 hvτ_m1 h hh
      have hCN_lt : C_N / (N : ℝ) < ε / 2 := (div_lt_iff₀ hNr).mpr <| by
        have hK2N : C_N / (ε / 2) < (N : ℝ) := hK₂.trans_le (Nat.cast_le.mpr (by omega))
        have := (div_lt_iff₀ (half_pos hε)).mp hK2N; linarith
      have hη_eq : (1 + Real.exp (C_lip * T)) * η = ε / 2 := by
        dsimp only [η]; field_simp [show 1 + Real.exp (C_lip * T) ≠ 0 by positivity]
      have hN_part : 2 * L_t1 / (N : ℝ) + (Real.exp (C_lip * T) * (L_t1 / (N : ℝ)) +
          C_err / (N : ℝ)) + L_t1 / (N : ℝ) + C₂ / (N : ℝ) ≤ C_N / (N : ℝ) := by
        rw [show 2 * L_t1 / (N : ℝ) + (Real.exp (C_lip * T) * (L_t1 / (N : ℝ)) + C_err / (N : ℝ)) +
            L_t1 / (N : ℝ) + C₂ / (N : ℝ) =
            ((3 + Real.exp (C_lip * T)) * L_t1 + C_err + C₂) / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by dsimp only [C_N]; linarith) hNr.le
      linarith [stateDist_triangle (v (τ + h)) (eulerLASCurve N g V s x₀ μ₀ (τ + h)) ref,
        stateDist_triangle (eulerLASCurve N g V s x₀ μ₀ (τ + h))
          (eulerLASCurve N g V s x₀ μ₀ (t₁ + t₂)) ref,
        stateDist_triangle (eulerLASCurve N g V s x₀ μ₀ (t₁ + t₂))
          (eulerLASCurve N g V s (v τ).1 (v τ).2 t₂) ref,
        stateDist_triangle (eulerLASCurve N g V s (v τ).1 (v τ).2 t₂)
          (eulerLASCurve N g V s (v τ).1 (v τ).2 h) ref,
        show η + 2 * L_t1 / (N : ℝ) +
          (Real.exp (C_lip * T) * (η + L_t1 / (N : ℝ)) + C_err / (N : ℝ)) +
          L_t1 / (N : ℝ) + (C₁ * h ^ 2 + C₂ / (N : ℝ)) =
          C₁ * h ^ 2 + (1 + Real.exp (C_lip * T)) * η +
          (2 * L_t1 / (N : ℝ) + (Real.exp (C_lip * T) * (L_t1 / (N : ℝ)) + C_err / (N : ℝ)) +
            L_t1 / (N : ℝ) + C₂ / (N : ℝ)) by ring]
    have htri := stateDist_triangle (S h (v τ).1 (v τ).2) ref (v (τ + h))
    rw [stateDist_comm ref (v (τ + h))] at htri
    linarith [hS_close (v τ).1 (v τ).2 hvτ_cf hvτ_x1 hvτ_s1 hvτ_m1 h hh]
  intro t ht
  simpa [hv0] using eq_of_liminf_stateDist_eq_zero hT.le hS hRv hMv hLv
    (fun τ hτ ↦ (hv_bd τ hτ).1) (fun τ hτ ↦ (hv_bd τ hτ).2.1)
    (fun τ hτ ↦ (hv_bd τ hτ).2.2.1) (fun τ hτ ↦ (hv_bd τ hτ).2.2.2) hv_lip ht fun τ hτ ↦ by
      have hsq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          0 ≤ (1 / h) * stateDist (S h (v τ).1 (v τ).2) (v (τ + h)) ∧
          (1 / h) * stateDist (S h (v τ).1 (v τ).2) (v (τ + h)) ≤ (C_S + C₁) * h := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)] with h hh
        exact ⟨mul_nonneg (one_div_nonneg.mpr hh.1.le) (stateDist_nonneg _ _),
          (mul_le_mul_of_nonneg_left
            (hquad τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ h ⟨hh.1.le, by linarith [hh.2, hτ.1, ht.2]⟩
              (by linarith [hh.2, ht.2])) (one_div_nonneg.mpr hh.1.le)).trans_eq
            (by field_simp [hh.1.ne'])⟩
      have hCh : Tendsto (fun h : ℝ ↦ (C_S + C₁) * h) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
          ((continuous_const_mul (C_S + C₁)).continuousAt (x := (0 : ℝ)))
      exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCh
        (hsq.mono fun _ h ↦ h.1) (hsq.mono fun _ h ↦ h.2)).liminf_eq

/-- Full-sequence uniform Cauchy convergence and semigroup uniqueness for coupled ODE-MDE systems
with monotone, Lipschitz, bounded, measurable quantile PVF `V = liftPVF1D (quantilePVF φ)`. -/
theorem eulerLAS_unique_semigroup_quantilePVF :
    ∃ S : ℝ → Euc m → Measure (Euc 1) → Euc m × Measure (Euc 1),
      IsLipschitzSemigroupWith g (liftPVF1D (quantilePVF φ)) s T Rbar S ∧
      (∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
        ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
          stateDist (eulerLASCurve N g (liftPVF1D (quantilePVF φ)) s x μ t) (S t x μ) < ε) ∧
      (∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
        ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N₁ ≥ N₀, ∀ N₂ ≥ N₀, ∀ t ∈ Icc 0 T,
          stateDist (eulerLASCurve N₁ g (liftPVF1D (quantilePVF φ)) s x μ t)
            (eulerLASCurve N₂ g (liftPVF1D (quantilePVF φ)) s x μ t) < ε) ∧
      (∀ S' : ℝ → Euc m → Measure (Euc 1) → Euc m × Measure (Euc 1),
        IsLipschitzSemigroupWith g (liftPVF1D (quantilePVF φ)) s T Rbar S' →
        (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
            ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
              stateDist (eulerLASCurve (ψ k) g (liftPVF1D (quantilePVF φ)) s x μ t)
                (S' t x μ) < ε) →
        ∀ t ∈ Icc 0 T, ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
          S' t x μ = S t x μ) := by
  let V := liftPVF1D (quantilePVF φ)
  obtain ⟨S, φS, hφS, hS, hS_unif⟩ := theorem_3_4_repaired hA hRbar_pos hRbar hT
  have hfin_eul : ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
      ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ t ∈ Icc 0 T, IsFiniteMeasure (eulerLASCurve N g V s x μ t).2 := by
    intro x μ hμ; obtain ⟨R, hR, hμ_supp⟩ := hμ.exists_support_subset_ball
    let M : ℝ := max ‖x‖ (μ.real univ) + 1
    obtain ⟨_, _, _, _, _, _, _, _, N₁, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR (by positivity : 0 < M)
    exact ⟨N₁, fun N hN t ht ↦ (hbd N hN x μ hμ
      (by dsimp only [M]; linarith [le_max_left ‖x‖ (μ.real univ)]) hμ_supp
      (by dsimp only [M]; linarith [le_max_right ‖x‖ (μ.real univ)]) t ht).1.isFiniteMeasure⟩
  have hfull : ∀ x : Euc m, ∀ μ : Measure (Euc 1), IsCompactFiniteMeasure μ →
      ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        stateDist (eulerLASCurve N g V s x μ t) (S t x μ) < ε := by
    intro x μ hμ ε hε; by_contra hnot; push Not at hnot
    obtain ⟨R, hR, hμ_supp⟩ := hμ.exists_support_subset_ball
    let M : ℝ := max ‖x‖ (μ.real univ) + 1
    have hx_le : ‖x‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖x‖ (μ.real univ)]
    have hm_le : μ.real univ ≤ M := by dsimp only [M]; linarith [le_max_right ‖x‖ (μ.real univ)]
    obtain ⟨_, _, R_tot, hRtot_pos, M_tot, hMtot_pos, X_tot, hXtot_pos, N₁, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR (by positivity : 0 < M)
    obtain ⟨L_t, hLt_pos, N₂, _, hlip⟩ :=
      eulerLASCurve_lipschitz_time hA hT hR (by positivity : 0 < M)
    choose next hnext_ge hnext_ex using fun n : ℕ ↦ hnot n
    let ψ : ℕ → ℕ := Nat.rec (next (max N₁ N₂)) fun _ prev ↦ next (prev + 1)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
    have hψ_ge : ∀ k, max N₁ N₂ ≤ ψ k := fun k ↦ by
      induction k with
      | zero => exact hnext_ge (max N₁ N₂)
      | succ k ih => exact ih.trans (Nat.le_of_lt (hψ_mono (Nat.lt_succ_self k)))
    have hψ_bad : ∀ k, ∃ t ∈ Icc 0 T,
        ε ≤ stateDist (eulerLASCurve (ψ k) g V s x μ t) (S t x μ) := fun k ↦ by
      cases k with | zero => exact hnext_ex (max N₁ N₂) | succ k => exact hnext_ex (ψ k + 1)
    let M_all : ℝ := max X_tot M_tot
    obtain ⟨θ, v, hθ, hv_bd, hv_lip, hv_unif⟩ := exists_subseq_tendsto_uniformly_stateDist
      (u := fun k t ↦ eulerLASCurve (ψ k) g V s x μ t) hT.le (by positivity : 0 ≤ M_all) hLt_pos.le
      (fun k t ht ↦ by
        have h := hbd (ψ k) ((le_max_left N₁ N₂).trans (hψ_ge k)) x μ hμ hx_le hμ_supp hm_le t ht
        exact ⟨h.1, h.2.2.2.2.2.1.trans (le_max_left _ _),
          h.2.2.2.2.1.trans Metric.ball_subset_closedBall,
          (h.2.1.trans h.2.2.1).trans (le_max_right _ _)⟩)
      (fun k t₁ ht₁ t₂ ht₂ ↦
        hlip (ψ k) ((le_max_right N₁ N₂).trans (hψ_ge k)) x μ hμ hx_le hμ_supp hm_le t₁ ht₁ t₂ ht₂)
    have hv_eq := eulerLAS_subseq_limit_eq_semigroup hA hRbar_pos hRbar hT hLφ hMφ hφ_mono hφ_meas
      hφ_lip hφ_bdd hφS hS hS_unif hμ (hψ_mono.comp hθ) (by positivity : 0 < R_tot + 1)
      (by positivity : 0 < 2 * M_all + 1) hLt_pos.le
      (fun t ht ↦ ⟨(hv_bd t ht).1, by linarith [(hv_bd t ht).2.1, show 0 ≤ M_all by positivity],
        (hv_bd t ht).2.2.1.trans (Metric.closedBall_subset_ball (by linarith)),
        by linarith [(hv_bd t ht).2.2.2]⟩)
      hv_lip hv_unif
    obtain ⟨K, hK⟩ := hv_unif ε hε; obtain ⟨t, ht, hbad⟩ := hψ_bad (θ K)
    have hgood := hK K le_rfl t ht; rw [← hv_eq t ht] at hgood; linarith
  refine ⟨S, hS, hfull, fun x μ hμ ε hε ↦ ?_, fun S' hS' ⟨ψ, hψ, hψ_unif⟩ t ht x μ hμ ↦ ?_⟩
  · obtain ⟨N₁, hN₁⟩ := hfin_eul x μ hμ; obtain ⟨N₂, hN₂⟩ := hfull x μ hμ (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n₁ hn₁ n₂ hn₂ t ht ↦ ?_⟩
    have := hN₁ n₁ (by omega) t ht; have := hN₁ n₂ (by omega) t ht
    have := ((isODEMDESolution_iff.mp
      ((isLipschitzSemigroupWith_iff.mp hS).2.2.1 x μ hμ)).2.2.2.1.choose_spec.2
      t ht).1.isFiniteMeasure
    have htri := stateDist_triangle (eulerLASCurve n₁ g V s x μ t) (S t x μ)
      (eulerLASCurve n₂ g V s x μ t)
    rw [stateDist_comm (S t x μ) (eulerLASCurve n₂ g V s x μ t)] at htri
    linarith [hN₂ n₁ (by omega) t ht, hN₂ n₂ (by omega) t ht]
  · have := ((isODEMDESolution_iff.mp
      ((isLipschitzSemigroupWith_iff.mp hS).2.2.1 x μ hμ)).2.2.2.1.choose_spec.2
      t ht).1.isFiniteMeasure
    have := ((isODEMDESolution_iff.mp
      ((isLipschitzSemigroupWith_iff.mp hS').2.2.1 x μ hμ)).2.2.2.1.choose_spec.2
      t ht).1.isFiniteMeasure
    refine (stateDist_eq_zero_iff (S' t x μ) (S t x μ)).mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ ?_) (stateDist_nonneg _ _))
    obtain ⟨N₁, hN₁⟩ := hfin_eul x μ hμ; obtain ⟨N₂, hN₂⟩ := hfull x μ hμ (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := hψ_unif x μ hμ (ε / 2) (half_pos hε)
    let k := max K (max N₁ N₂); have hψk : k ≤ ψ k := hψ.id_le k
    have := hN₁ (ψ k) (by omega) t ht
    have htri := stateDist_triangle (S' t x μ) (eulerLASCurve (ψ k) g V s x μ t) (S t x μ)
    rw [stateDist_comm (S' t x μ) (eulerLASCurve (ψ k) g V s x μ t)] at htri
    have h1 := hK k (by omega) t ht; have h2 := hN₂ (ψ k) (by omega) t ht
    dsimp only [V] at htri h2; linarith

end QuantileCoupled

end

end

end Papers.arxiv_2203_14515
