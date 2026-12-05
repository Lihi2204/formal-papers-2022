module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11390.Defs
public import Papers.arxiv_2209_11390.SystemModel
public import Papers.arxiv_2209_11390.GaussianLaplace

/-!
# End-to-End Conditional Outage Integral Representations (Sections III.A.1 & III.B.1)

This module composes the Kronecker imperfect-CSI Gaussian law and planar Poisson shot-noise
Laplace functional (`SystemModel.lean`) with the SINR reductions and Bromwich/bivariate Laplace
transforms (`GaussianLaplace.lean`) directly on the actual MIMO-NOMA system carriers:

1. `farSuccessProb_ppp_eq_bromwich` & `farOutageProb_ppp_eq_one_sub_bromwich` (eqs. (13), (21)):
   exact 1D Bromwich inversion of `farSuccessProb` / `farOutageProb` for `sinrFarMessage` under
   Kronecker CSCG channel estimation error and homogeneous planar PPP inter-cell interference.
2. `nearSuccessProb_ppp_bivariate_laplace` (eqs. (33)–(34), (47)): exact 2D Laplace transform of
   the near-user joint conditional success probability under Kronecker CSCG error and planar PPP
   inter-cell interference.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder Matrix ENNReal

private theorem measurable_interferenceKernel_local {N : ℕ} (ρI α : ℝ) (u : Fin N → ℂ) (o : ℂ) :
    Measurable (fun x : ℂ ↦ interferenceKernel ρI α u x o) := by
  simp_rw [interferenceKernel_apply, pathLoss_apply]
  have h1 : Measurable (fun x : ℂ ↦ ‖x - o‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (h1.pow_const (-α)))

private theorem measurable_interCellInterference_local {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {Φ : Ω → Measure ℂ} (hΦ : Measurable Φ) (ρI α : ℝ) (u : Fin N → ℂ) (o : ℂ) :
    Measurable (fun ω ↦ interCellInterference Φ ρI α u ω o) := by
  simp_rw [interCellInterference_def, interCellInterferenceENNReal_def]
  exact ENNReal.measurable_toReal.comp
    (ProbabilityTheory.measurable_ennrealShotNoise hΦ
      (measurable_interferenceKernel_local ρI α u o))

private theorem effNoiseVar_pos_of_ne_zero {N : ℕ} {σSq : ℝ} {u : Fin N → ℂ}
    (hσSq : 0 < σSq) (hu : u ≠ 0) : 0 < effNoiseVar σSq u := by
  rw [effNoiseVar_apply]
  have hex : ∃ j : Fin N, u j ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hsum : 0 < ∑ i : Fin N, ‖u i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, by positivity⟩
  exact mul_pos hσSq hsum

private theorem omegaCoeff_nonneg {N : ℕ} {α ρI P : ℝ} (hα : 2 < α) (hρ : 0 ≤ ρI) (hP : 0 < P)
    (u : Fin N → ℂ) : 0 ≤ omegaCoeff α ρI P u := by
  rw [omegaCoeff_def]
  have hgam : 0 < Real.Gamma (1 - 2 / α) :=
    Real.Gamma_pos_of_pos (by have : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα; linarith)
  have hbase : 0 ≤ interferenceCoupling ρI u / P :=
    div_nonneg (by rw [interferenceCoupling_apply]; positivity) hP.le
  exact mul_nonneg hgam.le (Real.rpow_nonneg hbase _)

/-- End-to-end Bromwich inversion of the conditional far-user success probability `q_{k̃|H}`
(eq. (21), `eqn:p_inte_out2_simdef`) directly on the Kronecker CSCG error channel and planar
homogeneous PPP inter-cell interference carriers. -/
theorem farSuccessProb_ppp_eq_bromwich {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σSq σhSq Rtk lamB ρI cTilde : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {o : ℂ}
    {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {Φ : Ω → Measure ℂ} {Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hRtk : 0 < Rtk) (hσ : 0 < σhSq) (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI)
    (hu : u ≠ 0) (hRr : R_r.PosDef) (hRt : R_t.PosDef) (hV : Function.Injective V.mulVec)
    (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : projCov σhSq u R_r R_t V = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (hc : 0 < cTilde)
    (hτ : 0 < tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k))
    (hE : HasLaw (fun ω ↦ matVec (E ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (kroneckerCov σhSq R_r R_t)) Pmeas)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hindep : IndepFun (fun ω ↦ projError u (E ω) V)
      (fun ω ↦ interCellInterference Φ ρI α u ω o) Pmeas) :
    farSuccessProb Pmeas
        (fun ω ↦ sinrFarMessage P α d βk βtk (interCellInterference Φ ρI α u ω o)
          σSq k u Hhat (E ω) V) Rtk =
      bromwichHalfPlaneReal cTilde
        (laplaceFar δ (Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) lamB
          (omegaCoeff α ρI P u) d α)
        (tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k)) := by
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
  have hC : (projCov σhSq u R_r R_t V).PosDef := projCov_posDef hσ hRr hRt hu hV
  have hχ_law := projError_hasLaw_properComplexGaussian (u := u) (V := V) hσ.le hRr.posSemidef
    hRt.posSemidef hE
  have hpl_pos : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have heff_pos : 0 < effNoiseVar σSq u := effNoiseVar_pos_of_ne_zero hσSq hu
  let Y : Ω → ℝ := fun ω ↦ interCellInterference Φ ρI α u ω o / (P * pathLoss α d)
  have hY_meas : Measurable Y :=
    (measurable_interCellInterference_local hΦ.measurable ρI α u o).div_const _
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
    dsimp only [Y]; rw [interCellInterference_def]
    exact div_nonneg ENNReal.toReal_nonneg hpl_pos.le
  have hindepY : IndepFun (fun ω ↦ projError u (E ω) V) Y Pmeas :=
    hindep.comp measurable_id (measurable_id.div_const _)
  have hset : {ω | Rtk ≤ Real.logb 2 (1 + sinrFarMessage P α d βk βtk
        (interCellInterference Φ ρI α u ω o) σSq k u Hhat (E ω) V)} =
      {ω | (∑ i : Fin K, ‖projError u (E ω) V i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2) +
          Y ω ≤ tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k)} := by
    ext ω
    have hI_nn : 0 ≤ interCellInterference Φ ρI α u ω o := by
      rw [interCellInterference_def]; exact ENNReal.toReal_nonneg
    have hdenom : 0 < P * pathLoss α d *
        (‖projError u (E ω) V k‖ ^ 2 * βtk ^ 2 +
          ‖projMean u (Hhat + E ω) V k‖ ^ 2 * βk ^ 2 +
          ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E ω) V i‖ ^ 2) +
        interCellInterference Φ ρI α u ω o + effNoiseVar σSq u := by
      have hintra : 0 ≤ ‖projError u (E ω) V k‖ ^ 2 * βtk ^ 2 +
          ‖projMean u (Hhat + E ω) V k‖ ^ 2 * βk ^ 2 +
          ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E ω) V i‖ ^ 2 := by
        positivity
      linarith [mul_nonneg hpl_pos.le hintra]
    simp only [Set.mem_ofPred_eq,
      sinrFarMessage_ge_iff hβ hP hd hRtk k u Hhat (E ω) V hdenom, le_sub_iff_add_le, Y]
  rw [farSuccessProb_def, hset]
  exact farSuccessProb_eq_bromwich Pmeas hK hC hδ hΨ hspec
    (nuShift1 k βk (projMean u Hhat V)) hlam (omegaCoeff_nonneg hα hρ hP u) hα hc hτ
    hχ_law hY_meas hY_nn hindepY
    (fun s hs ↦ integral_cexp_neg_interCellInterference hΦ hlam hα hρ hP hd hs)

/-- End-to-end conditional far-user outage probability `p_{k̃|H} = 1 - q_{k̃|H}` via Bromwich
inversion (eqs. (13), (21)). -/
theorem farOutageProb_ppp_eq_one_sub_bromwich {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σSq σhSq Rtk lamB ρI cTilde : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {o : ℂ}
    {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {Φ : Ω → Measure ℂ} {Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hRtk : 0 < Rtk) (hσ : 0 < σhSq) (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI)
    (hu : u ≠ 0) (hRr : R_r.PosDef) (hRt : R_t.PosDef) (hV : Function.Injective V.mulVec)
    (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : projCov σhSq u R_r R_t V = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (hc : 0 < cTilde)
    (hτ : 0 < tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k))
    (hE_meas : Measurable E)
    (hE : HasLaw (fun ω ↦ matVec (E ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (kroneckerCov σhSq R_r R_t)) Pmeas)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hindep : IndepFun (fun ω ↦ projError u (E ω) V)
      (fun ω ↦ interCellInterference Φ ρI α u ω o) Pmeas) :
    farOutageProb Pmeas
        (fun ω ↦ sinrFarMessage P α d βk βtk (interCellInterference Φ ρI α u ω o)
          σSq k u Hhat (E ω) V) Rtk =
      1 - bromwichHalfPlaneReal cTilde
        (laplaceFar δ (Ψᴴ *ᵥ nuShift1 k βk (projMean u Hhat V)) lamB
          (omegaCoeff α ρI P u) d α)
        (tauFar Rtk βk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k)) := by
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hI_meas := measurable_interCellInterference_local hΦ.measurable ρI α u o
  have hsinr_meas : Measurable (fun ω ↦ sinrFarMessage P α d βk βtk
      (interCellInterference Φ ρI α u ω o) σSq k u Hhat (E ω) V) := by
    simp_rw [sinrFarMessage_def, projError_apply, projMean_apply]
    have hproj : ∀ i : Fin K, Measurable (fun ω ↦ star u ⬝ᵥ E ω *ᵥ fun m ↦ V m i) := fun i ↦ by
      have hc0 : Continuous (fun A : Matrix (Fin N) (Fin M) ℂ ↦
          star u ⬝ᵥ A *ᵥ fun m ↦ V m i) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      exact hc0.measurable.comp hE_meas
    have hprojSum : ∀ i : Fin K,
        Measurable (fun ω ↦ star u ⬝ᵥ (Hhat + E ω) *ᵥ fun m ↦ V m i) := fun i ↦ by
      have hc0 : Continuous (fun A : Matrix (Fin N) (Fin M) ℂ ↦
          star u ⬝ᵥ (Hhat + A) *ᵥ fun m ↦ V m i) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      exact hc0.measurable.comp hE_meas
    exact measurable_const.div
      (((measurable_const.mul
        (((hproj k).norm.pow_const 2).mul measurable_const |>.add
          (((hprojSum k).norm.pow_const 2).mul measurable_const) |>.add
          (Finset.measurable_sum _ fun i _ ↦ (hprojSum i).norm.pow_const 2))).add hI_meas).add
        measurable_const)
  rw [farOutageProb_eq_one_sub Pmeas hsinr_meas Rtk,
    farSuccessProb_ppp_eq_bromwich hβ hP hd hσSq hRtk hσ hlam hα hρ hu hRr hRt hV hδ hΨ hspec
      hc hτ hE hΦ hindep]

/-- Reduction of `nearSuccessProb` on `(sinrFarMessage, sinrNearOwn)` with planar PPP inter-cell
interference to the joint quadratic-form event integrated in `nearSuccessProb_ppp_bivariate_laplace`
(eqs. (33)–(34), `eqn:out_m`, `eqn:out_m_subs`). -/
theorem nearSuccessProb_ppp_eq_quadForm_event {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σSq Rtk Rk ρI : ℝ}
    {k : Fin K} {u : Fin N → ℂ} {o : ℂ}
    {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {Φ : Ω → Measure ℂ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσSq : 0 < σSq)
    (hRtk : 0 < Rtk) (hRk : 0 < Rk) (hu : u ≠ 0) :
    nearSuccessProb Pmeas
        (fun ω ↦ sinrFarMessage P α d βk βtk (interCellInterference Φ ρI α u ω o)
          σSq k u Hhat (E ω) V)
        (fun ω ↦ sinrNearOwn P α d βk (interCellInterference Φ ρI α u ω o)
          σSq k u Hhat (E ω) V) Rtk Rk =
      Pmeas.real {ω |
        (βtk ^ 2 * ‖projError u (E ω) V k‖ ^ 2 +
            βk ^ 2 * ‖projMean u Hhat V k + projError u (E ω) V k‖ ^ 2 +
            ∑ i ∈ Finset.univ.erase k,
              ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2) +
          interCellInterference Φ ρI α u ω o / (P * pathLoss α d) ≤
            thetaCond Rtk βtk P α d (effNoiseVar σSq u) (projMean u Hhat V k) ∧
        (‖projError u (E ω) V k‖ ^ 2 +
            ∑ i ∈ Finset.univ.erase k,
              ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2) +
          interCellInterference Φ ρI α u ω o / (P * pathLoss α d) ≤
            thetaCond Rk βk P α d (effNoiseVar σSq u) (projMean u Hhat V k)} := by
  have hpl_pos : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have heff_pos : 0 < effNoiseVar σSq u := effNoiseVar_pos_of_ne_zero hσSq hu
  rw [nearSuccessProb_def]
  congr 1; ext ω
  have hI_nn : 0 ≤ interCellInterference Φ ρI α u ω o := by
    rw [interCellInterference_def]; exact ENNReal.toReal_nonneg
  have hdenom1 : 0 < P * pathLoss α d *
      (‖projError u (E ω) V k‖ ^ 2 * βtk ^ 2 +
        ‖projMean u (Hhat + E ω) V k‖ ^ 2 * βk ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E ω) V i‖ ^ 2) +
      interCellInterference Φ ρI α u ω o + effNoiseVar σSq u := by
    have h0 : 0 ≤ ‖projError u (E ω) V k‖ ^ 2 * βtk ^ 2 +
        ‖projMean u (Hhat + E ω) V k‖ ^ 2 * βk ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E ω) V i‖ ^ 2 := by positivity
    linarith [mul_nonneg hpl_pos.le h0]
  have hdenom2 : 0 < P * pathLoss α d *
      (‖projError u (E ω) V k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E ω) V i‖ ^ 2) +
      interCellInterference Φ ρI α u ω o + effNoiseVar σSq u := by
    have h0 : 0 ≤ ‖projError u (E ω) V k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E ω) V i‖ ^ 2 := by positivity
    linarith [mul_nonneg hpl_pos.le h0]
  have hq1 : ∑ i : Fin K, ‖projError u (E ω) V i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2 +
        βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 =
      βtk ^ 2 * ‖projError u (E ω) V k‖ ^ 2 +
        βk ^ 2 * ‖projMean u Hhat V k + projError u (E ω) V k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hterm_k : ‖projError u (E ω) V k + nuShift1 k βk (projMean u Hhat V) k‖ ^ 2 +
          βk ^ 2 * βtk ^ 2 * ‖projMean u Hhat V k‖ ^ 2 =
        βtk ^ 2 * ‖projError u (E ω) V k‖ ^ 2 +
          βk ^ 2 * ‖projMean u Hhat V k + projError u (E ω) V k‖ ^ 2 := by
      simp only [nuShift1_apply, ↓reduceIte]
      rw [add_comm (projError u (E ω) V k), ← noma_scalar_sq_identity hβ]
    have hsum_er : ∑ i ∈ Finset.univ.erase k,
          ‖projError u (E ω) V i + nuShift1 k βk (projMean u Hhat V) i‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase k, ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp only [nuShift1_apply, hne, ↓reduceIte, add_comm]
    linarith
  have hq2 : ∑ i : Fin K, ‖projError u (E ω) V i + nuShift2 k (projMean u Hhat V) i‖ ^ 2 =
      ‖projError u (E ω) V k‖ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp [nuShift2_apply]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp only [nuShift2_apply, hne, ↓reduceIte, add_comm]
  simp only [Set.mem_ofPred_eq,
    sinrFarMessage_ge_iff_theta hβ hP hd hRtk k u Hhat (E ω) V hdenom1,
    sinrNearOwn_ge_iff hP hd hRk k u Hhat (E ω) V hdenom2, hq2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- End-to-end 2D Laplace transform of the near-user joint conditional success probability
(eqs. (33)–(34), (47), `eqn:q_k_fin`) directly on the Kronecker CSCG error channel and planar
homogeneous PPP inter-cell interference carriers. -/
theorem nearSuccessProb_ppp_bivariate_laplace {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {N M K : ℕ} {P α d βk βtk σhSq lamB ρI : ℝ} {s t : ℂ}
    {k : Fin K} {u : Fin N → ℂ} {o : ℂ}
    {Hhat : Matrix (Fin N) (Fin M) ℂ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ} {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    {Φ : Ω → Measure ℂ} {Ψ : Matrix (Fin K) (Fin K) ℂ} {δ : Fin K → ℝ}
    (hβ : βk ^ 2 + βtk ^ 2 = 1) (hP : 0 < P) (hd : 0 < d) (hσ : 0 < σhSq)
    (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI) (hu : u ≠ 0)
    (hRr : R_r.PosDef) (hRt : R_t.PosDef) (hV : Function.Injective V.mulVec)
    (hδ : ∀ i, 0 < δ i) (hΨ : Ψᴴ * Ψ = 1)
    (hspec : projCov σhSq u R_r R_t V = Ψ * Matrix.diagonal (fun i ↦ (δ i : ℂ)) * Ψᴴ)
    (hs : 0 < s.re) (ht : 0 < t.re)
    (hE : HasLaw (fun ω ↦ matVec (E ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (kroneckerCov σhSq R_r R_t)) Pmeas)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hindep : IndepFun (fun ω ↦ projError u (E ω) V)
      (fun ω ↦ interCellInterference Φ ρI α u ω o) Pmeas) :
    ∫ θ1 in Set.Ioi (0 : ℝ), ∫ θ2 in Set.Ioi (0 : ℝ),
        Complex.exp (-s * (θ1 : ℂ) - t * (θ2 : ℂ)) *
          ((Pmeas.real {ω |
            (βtk ^ 2 * ‖projError u (E ω) V k‖ ^ 2 +
                βk ^ 2 * ‖projMean u Hhat V k + projError u (E ω) V k‖ ^ 2 +
                ∑ i ∈ Finset.univ.erase k,
                  ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2) +
              interCellInterference Φ ρI α u ω o / (P * pathLoss α d) ≤ θ1 ∧
            (‖projError u (E ω) V k‖ ^ 2 +
                ∑ i ∈ Finset.univ.erase k,
                  ‖projMean u Hhat V i + projError u (E ω) V i‖ ^ 2) +
              interCellInterference Φ ρI α u ω o / (P * pathLoss α d) ≤ θ2} : ℝ) : ℂ) =
      laplaceNear k βk βtk (projMean u Hhat V) Ψ δ lamB (omegaCoeff α ρI P u) d α s t := by
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hC : (projCov σhSq u R_r R_t V).PosDef := projCov_posDef hσ hRr hRt hu hV
  have hχ_law := projError_hasLaw_properComplexGaussian (u := u) (V := V) hσ.le hRr.posSemidef
    hRt.posSemidef hE
  have hpl_pos : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]; exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  let Y : Ω → ℝ := fun ω ↦ interCellInterference Φ ρI α u ω o / (P * pathLoss α d)
  have hY_meas : Measurable Y :=
    (measurable_interCellInterference_local hΦ.measurable ρI α u o).div_const _
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
    dsimp only [Y]; rw [interCellInterference_def]
    exact div_nonneg ENNReal.toReal_nonneg hpl_pos.le
  have hindepY : IndepFun (fun ω ↦ projError u (E ω) V) Y Pmeas :=
    hindep.comp measurable_id (measurable_id.div_const _)
  exact nearSuccessProb_bivariate_laplace Pmeas k hβ (projMean u Hhat V) hC hδ hΨ hspec hs ht
    hχ_law hY_meas hY_nn hindepY
    (fun z hz ↦ integral_cexp_neg_interCellInterference hΦ hlam hα hρ hP hd hz)

end Papers.arxiv_2209_11390
