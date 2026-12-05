module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, Carlo Cattani,
   "Linear canonical wavelet transform and the associated uncertainty principles",
   arXiv:2202.12244 (v1), https://arxiv.org/abs/2202.12244. Original paper copyright (c) 2022
   Bivek Gupta, Amit K. Verma, Carlo Cattani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2202_12244.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Reconstruction Formula and Reproducing Kernel Hilbert Space Range of the LCWT

This module formalizes Sections 3.3–3.4 (Theorems 3.3 and 3.4) of
*Linear canonical wavelet transform and the associated uncertainty principles*
by Bivek Gupta, Amit K. Verma, and Carlo Cattani (`arXiv:2202.12244`):
- Weak and strong `L²(ℝ)` reconstruction of a signal `f ∈ L²(ℝ)` from its LCWT
  `W^M_ψ f` via an admissible pair `{ψ, φ}` (Theorem 3.3);
- Characterization of the range `W^M_ψ(L²(ℝ)) ⊂ L²(ℝ⁺ × ℝ, dadb)` as a closed
  reproducing kernel Hilbert space with bounded reproducing kernel `K^M_ψ`
  (Theorem 3.4) and explicit integral formula for the orthogonal projection
  `P_ψ : L²(ℝ⁺ × ℝ, dadb) →L[ℂ] L²(ℝ⁺ × ℝ, dadb)`.
-/

public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Topology ENNReal MatrixGroups

namespace Papers.arxiv_2202_12244

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Theorem 3.3: Weak and Strong `L²` Reconstruction -/

section Reconstruction

/-- Weak reconstruction identity (Theorem 3.3): for an admissible wavelet pair `{ψ, φ}` with
`ψ, φ` admissible and `f, g ∈ L²(ℝ)`,
`⟪f, g⟫_ℂ = (2π |B| conj(C_{ψ, φ, M}))⁻¹ ∫ (W^M_φ g)(a, b) conj((W^M_ψ f)(a, b)) dadb`. -/
theorem lcwt_reconstruct_weak {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ φ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (hφ : IsAdmissibleLCWavelet M φ)
    (hpair : IsAdmissibleLCWaveletPair M ψ φ) (f g : L2R) :
    ⟪f, g⟫_ℂ =
      (((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ))⁻¹ *
        ∫ p : ℝ × ℝ, lcwt M φ g p.1 p.2 * star (lcwt M ψ f p.1 p.2) ∂lcwtMeasure := by
  have hc_ne : ((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (star_ne_zero.mpr hpair.admissibilityConst_ne_zero)
  have hinner := inner_lcwtLp_pair hB hψ hφ hpair f g
  have hL2 : ⟪lcwtLp M ψ f, lcwtLp M φ g⟫_ℂ =
      ∫ p : ℝ × ℝ, lcwt M φ g p.1 p.2 * star (lcwt M ψ f p.1 p.2) ∂lcwtMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lcwtLp hB hψ f, coeFn_lcwtLp hB hφ g] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, Complex.star_def]
  rw [hL2] at hinner
  rw [hinner, inv_mul_cancel_left₀ hc_ne]

/-- Self-wavelet weak reconstruction identity (Corollary of Theorem 3.3). -/
theorem lcwt_reconstruct_weak_self {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f g : L2R) :
    ⟪f, g⟫_ℂ =
      ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹ *
        ∫ p : ℝ × ℝ, lcwt M ψ g p.1 p.2 * star (lcwt M ψ f p.1 p.2) ∂lcwtMeasure := by
  rw [lcwt_reconstruct_weak hB hψ hψ (isAdmissibleLCWavelet_iff_pair_self.mp hψ) f g,
    lcwtAdmissibilityConst_self, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.ofReal_mul]

/-- Exhausting compact rectangles `K_n = [1/(n+1), n+1] × [-(n+1), n+1] ⊂ ℝ⁺ × ℝ`. -/
def lcwtExhaustion (n : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)

theorem measurableSet_lcwtExhaustion (n : ℕ) : MeasurableSet (lcwtExhaustion n) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem lcwtExhaustion_subset_Ioi_prod (n : ℕ) :
    lcwtExhaustion n ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
  rintro ⟨a, b⟩ ⟨ha, _⟩
  refine ⟨lt_of_lt_of_le (by positivity) ha.1, trivial⟩

theorem lcwtExhaustion_mono {m n : ℕ} (hmn : m ≤ n) :
    lcwtExhaustion m ⊆ lcwtExhaustion n := by
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  refine ⟨⟨le_trans ?_ ha1, le_trans ha2 hmn'⟩, ⟨le_trans ?_ hb1, le_trans hb2 hmn'⟩⟩
  · exact one_div_le_one_div_of_le (by positivity) hmn'
  · linarith

theorem iUnion_lcwtExhaustion_eq_Ioi_prod :
    (⋃ n : ℕ, lcwtExhaustion n) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
  ext ⟨a, b⟩
  simp only [mem_iUnion, lcwtExhaustion, mem_prod, mem_Icc, mem_Ioi, mem_univ, and_true]
  refine ⟨fun ⟨n, ⟨ha1, _⟩, _⟩ ↦ lt_of_lt_of_le (by positivity) ha1, fun ha ↦ ?_⟩
  obtain ⟨n1, hn1⟩ := exists_nat_gt a⁻¹
  obtain ⟨n2, hn2⟩ := exists_nat_gt (max a |b|)
  refine ⟨max n1 n2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [one_div_le (by positivity) ha, one_div]
    have h1 : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
    linarith
  · have h2 : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
    have ha_le : a ≤ max a |b| := le_max_left _ _
    linarith
  · have h2 : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
    have hb_le : -b ≤ max a |b| := le_trans (neg_le_abs b) (le_max_right _ _)
    linarith
  · have h2 : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
    have hb_le : b ≤ max a |b| := le_trans (le_abs_self b) (le_max_right _ _)
    linarith

theorem lcwtMeasure_lcwtExhaustion_lt_top (n : ℕ) : lcwtMeasure (lcwtExhaustion n) < ⊤ := by
  rw [lcwtMeasure_eq_volume_of_subset (lcwtExhaustion_subset_Ioi_prod n), lcwtExhaustion,
    Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

private lemma norm_lcwtAtom_le (M : SL(2, ℝ)) (φ : L2R) (a b : ℝ) :
    ‖lcwtAtom M φ a b‖ ≤ ‖φ‖ := by
  by_cases ha : 0 < a
  · exact (norm_lcwtAtom M φ ha b).le
  · simp [lcwtAtom_def, ha]

/-- Bochner integrability of `(a, b) ↦ (W^M_ψ f)(a, b) • φ^M_{a,b}` on any finite-measure subset
`s ⊆ ℝ⁺ × ℝ`. -/
theorem integrableOn_lcwt_smul_lcwtAtom {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (φ f : L2R) {s : Set (ℝ × ℝ)}
    (_hs_meas : MeasurableSet s) (hs_fin : lcwtMeasure s < ⊤) :
    IntegrableOn (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2 • lcwtAtom M φ p.1 p.2) s lcwtMeasure := by
  have hatom_asm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ lcwtAtom M φ p.1 p.2)
      (lcwtMeasure.restrict s) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ lcwtAtom M φ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
      continuousOn_lcwtAtom M φ
    have hmeas_dom : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have hasm0 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ lcwtAtom M φ p.1 p.2) lcwtMeasure := by
      rw [lcwtMeasure_eq_restrict_volume]
      exact hcont.aestronglyMeasurable hmeas_dom
    exact hasm0.mono_measure Measure.restrict_le_self
  have hw_int : IntegrableOn (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) s lcwtMeasure := by
    have : IsFiniteMeasure (lcwtMeasure.restrict s) := ⟨by simp [hs_fin]⟩
    exact ((memLp_lcwt hB hψ f).restrict s).integrable one_le_two
  refine (hw_int.norm.const_mul ‖φ‖).mono'
    (hw_int.aestronglyMeasurable.smul hatom_asm) ?_
  filter_upwards with p
  rw [norm_smul, mul_comm]
  gcongr
  exact norm_lcwtAtom_le M φ p.1 p.2

/-- Truncated Bochner reconstruction approximant on `K_n = [1/(n+1), n+1] × [-(n+1), n+1]`. -/
def lcwtApproxReconstruct (M : SL(2, ℝ)) (ψ φ f : L2R) (n : ℕ) : L2R :=
  (((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * lcwtAdmissibilityConst M ψ φ)⁻¹ •
    ∫ p in lcwtExhaustion n, lcwt M ψ f p.1 p.2 • lcwtAtom M φ p.1 p.2 ∂lcwtMeasure

theorem inner_lcwtApproxReconstruct {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ φ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f g : L2R) (n : ℕ) :
    ⟪lcwtApproxReconstruct M ψ φ f n, g⟫_ℂ =
      (((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ))⁻¹ *
        ∫ p in lcwtExhaustion n, lcwt M φ g p.1 p.2 * star (lcwt M ψ f p.1 p.2) ∂lcwtMeasure := by
  have hint := integrableOn_lcwt_smul_lcwtAtom hB hψ φ f (measurableSet_lcwtExhaustion n)
    (lcwtMeasure_lcwtExhaustion_lt_top n)
  rw [lcwtApproxReconstruct, inner_smul_left, Complex.star_def, map_inv₀, map_mul,
    Complex.conj_ofReal, ← Complex.star_def]
  congr 1
  have hinner_comm :
      ⟪∫ p in lcwtExhaustion n, lcwt M ψ f p.1 p.2 • lcwtAtom M φ p.1 p.2 ∂lcwtMeasure, g⟫_ℂ =
        ∫ p in lcwtExhaustion n, ⟪lcwt M ψ f p.1 p.2 • lcwtAtom M φ p.1 p.2, g⟫_ℂ ∂lcwtMeasure := by
    have h1 := (InnerProductSpace.toDual ℂ L2R g).integral_comp_comm hint
    have h2 := congrArg star h1
    simp only [InnerProductSpace.toDual_apply_apply] at h2
    rw [← inner_conj_symm _ g, ← RCLike.star_def, h2.symm, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    exact inner_conj_symm _ _
  rw [hinner_comm]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [inner_smul_left, mul_comm, lcwt_def, lcwt_def, RCLike.star_def]

/-- Strong `L²(ℝ)` convergence of the truncated Bochner reconstruction integrals to `f`
(Theorem 3.3). -/
theorem tendsto_lcwtApproxReconstruct_L2 {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ φ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (hφ : IsAdmissibleLCWavelet M φ)
    (hpair : IsAdmissibleLCWaveletPair M ψ φ) (f : L2R) :
    Tendsto (lcwtApproxReconstruct M ψ φ f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c : ℝ := 2 * Real.pi * |M 0 1| * ‖lcwtAdmissibilityConst M ψ φ‖
  have hc_pos : 0 < c := by
    have h1 : 0 < 2 * Real.pi * |M 0 1| := by positivity
    have h2 : 0 < ‖lcwtAdmissibilityConst M ψ φ‖ :=
      norm_pos_iff.mpr hpair.admissibilityConst_ne_zero
    exact mul_pos h1 h2
  set C0 : ℝ := c⁻¹ * Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M φ)
  have hC0_nonneg : 0 ≤ C0 := by positivity
  set tailSq : ℕ → ℝ := fun n ↦
    ∫ p in (lcwtExhaustion n)ᶜ, ‖lcwt M ψ f p.1 p.2‖ ^ 2 ∂lcwtMeasure
  have hwf_sq_int : Integrable (fun p : ℝ × ℝ ↦ ‖lcwt M ψ f p.1 p.2‖ ^ 2) lcwtMeasure :=
    (memLp_lcwt hB hψ f).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      |>.congr (.of_forall fun p ↦ by simp)
  have hbound : ∀ n : ℕ, ‖lcwtApproxReconstruct M ψ φ f n - f‖ ≤ C0 * Real.sqrt (tailSq n) := by
    intro n
    set err : L2R := lcwtApproxReconstruct M ψ φ f n - f
    by_cases herr : err = 0
    · rw [herr, norm_zero]
      exact mul_nonneg hC0_nonneg (Real.sqrt_nonneg _)
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ lcwt M φ err p.1 p.2 * star (lcwt M ψ f p.1 p.2))
        lcwtMeasure := by
      have h0 := (Lp.memLp (lcwtLp M φ err)).integrable_mul (Lp.memLp (lcwtLp M ψ f)).star
      refine h0.congr ?_
      filter_upwards [coeFn_lcwtLp hB hφ err, coeFn_lcwtLp hB hψ f] with p hp1 hp2
      rw [Pi.mul_apply, Pi.star_apply, hp1, hp2]
    have hsplit := integral_add_compl (measurableSet_lcwtExhaustion n) hprod_int
    have hdiff : ⟪err, err⟫_ℂ =
        -((((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ))⁻¹ *
          ∫ p in (lcwtExhaustion n)ᶜ, lcwt M φ err p.1 p.2 * star (lcwt M ψ f p.1 p.2)
            ∂lcwtMeasure) := by
      rw [inner_sub_left, inner_lcwtApproxReconstruct hB hψ f err n,
        lcwt_reconstruct_weak hB hψ hφ hpair f err, ← hsplit, mul_add]
      ring
    have hsq : ‖err‖ ^ 2 ≤ C0 * Real.sqrt (tailSq n) * ‖err‖ := by
      have hre : ‖err‖ ^ 2 = RCLike.re ⟪err, err⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hre, hdiff]
      calc
        RCLike.re (-((((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ))⁻¹ *
            ∫ p in (lcwtExhaustion n)ᶜ, lcwt M φ err p.1 p.2 * star (lcwt M ψ f p.1 p.2)
              ∂lcwtMeasure))
          ≤ ‖-((((2 * Real.pi * |M 0 1| : ℝ) : ℂ) * star (lcwtAdmissibilityConst M ψ φ))⁻¹ *
              ∫ p in (lcwtExhaustion n)ᶜ, lcwt M φ err p.1 p.2 * star (lcwt M ψ f p.1 p.2)
                ∂lcwtMeasure)‖ := RCLike.re_le_norm _
        _ = c⁻¹ * ‖∫ p in (lcwtExhaustion n)ᶜ,
              lcwt M φ err p.1 p.2 * star (lcwt M ψ f p.1 p.2) ∂lcwtMeasure‖ := by
            rw [norm_neg, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (by positivity), norm_star]
        _ ≤ c⁻¹ * ∫ p in (lcwtExhaustion n)ᶜ,
              ‖lcwt M φ err p.1 p.2‖ * ‖lcwt M ψ f p.1 p.2‖ ∂lcwtMeasure := by
            gcongr
            refine (norm_integral_le_integral_norm _).trans_eq
              (integral_congr_ae (.of_forall fun p ↦ ?_))
            dsimp only; rw [norm_mul, norm_star]
        _ ≤ c⁻¹ * ((∫ p in (lcwtExhaustion n)ᶜ,
              ‖lcwt M φ err p.1 p.2‖ ^ 2 ∂lcwtMeasure) ^ (1 / 2 : ℝ) *
              (∫ p in (lcwtExhaustion n)ᶜ,
                ‖lcwt M ψ f p.1 p.2‖ ^ 2 ∂lcwtMeasure) ^ (1 / 2 : ℝ)) := by
            gcongr
            have h1 : MemLp (fun p : ℝ × ℝ ↦ lcwt M φ err p.1 p.2) (ENNReal.ofReal 2)
                (lcwtMeasure.restrict (lcwtExhaustion n)ᶜ) := by
              simpa using (memLp_lcwt hB hφ err).restrict (lcwtExhaustion n)ᶜ
            have h2 : MemLp (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) (ENNReal.ofReal 2)
                (lcwtMeasure.restrict (lcwtExhaustion n)ᶜ) := by
              simpa using (memLp_lcwt hB hψ f).restrict (lcwtExhaustion n)ᶜ
            simpa only [Real.rpow_two] using
              MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
        _ ≤ c⁻¹ * ((∫ p : ℝ × ℝ, ‖lcwt M φ err p.1 p.2‖ ^ 2 ∂lcwtMeasure) ^ (1 / 2 : ℝ) *
              Real.sqrt (tailSq n)) := by
            rw [Real.sqrt_eq_rpow]
            have herr_sq_int :
                Integrable (fun p : ℝ × ℝ ↦ ‖lcwt M φ err p.1 p.2‖ ^ 2) lcwtMeasure := by
              have h0 := (memLp_lcwt hB hφ err).integrable_norm_rpow (by norm_num)
                ENNReal.ofNat_ne_top
              simpa using h0
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (inv_nonneg.mpr hc_pos.le)
            exact Real.rpow_le_rpow
              (setIntegral_nonneg (measurableSet_lcwtExhaustion n).compl fun _ _ ↦ sq_nonneg _)
              (setIntegral_le_integral herr_sq_int (.of_forall fun _ ↦ sq_nonneg _))
              (by norm_num)
        _ = C0 * Real.sqrt (tailSq n) * ‖err‖ := by
            have hnorm_sq : ∫ p : ℝ × ℝ, ‖lcwt M φ err p.1 p.2‖ ^ 2 ∂lcwtMeasure =
                ‖lcwtLp M φ err‖ ^ 2 := by
              have hre2 : ‖lcwtLp M φ err‖ ^ 2 =
                  RCLike.re ⟪lcwtLp M φ err, lcwtLp M φ err⟫_ℂ := by
                rw [inner_self_eq_norm_sq_to_K]; norm_cast
              rw [hre2, L2.inner_def, ← integral_re]
              · refine integral_congr_ae ?_
                filter_upwards [coeFn_lcwtLp hB hφ err] with p hp
                rw [hp, RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
                  Complex.normSq_eq_norm_sq]
                rfl
              · exact L2.integrable_inner (lcwtLp M φ err) (lcwtLp M φ err)
            have hnorm_phi :
                (∫ p : ℝ × ℝ, ‖lcwt M φ err p.1 p.2‖ ^ 2 ∂lcwtMeasure) ^ (1 / 2 : ℝ) =
                  Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M φ) * ‖err‖ := by
              rw [hnorm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
                norm_lcwtLp hB hφ err]
            rw [hnorm_phi]; dsimp only [C0]; ring
    have herr_pos : 0 < ‖err‖ := norm_pos_iff.mpr herr
    nlinarith
  have htail_tendsto : Tendsto tailSq atTop (𝓝 0) := by
    have h_eq : tailSq = fun n : ℕ ↦
        ∫ p : ℝ × ℝ, (lcwtExhaustion n)ᶜ.indicator
          (fun q : ℝ × ℝ ↦ ‖lcwt M ψ f q.1 q.2‖ ^ 2) p ∂lcwtMeasure := by
      ext n; exact (integral_indicator (measurableSet_lcwtExhaustion n).compl).symm
    rw [h_eq]
    have h0 : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂lcwtMeasure := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ ‖lcwt M ψ f p.1 p.2‖ ^ 2)
      (.of_forall fun n ↦ hwf_sq_int.aestronglyMeasurable.indicator
        (measurableSet_lcwtExhaustion n).compl)
      (.of_forall fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)]
        by_cases hp : p ∈ (lcwtExhaustion n)ᶜ <;> simp [hp])
      hwf_sq_int ?_
    have hae_dom : ∀ᵐ p : ℝ × ℝ ∂lcwtMeasure, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
      have hcompl : lcwtMeasure (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))ᶜ = 0 := by
        rw [lcwtMeasure_eq_restrict_volume,
          Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ),
          compl_inter_self, measure_empty]
      filter_upwards [ae_iff.mpr hcompl] with p hp
      exact hp
    filter_upwards [hae_dom] with p hp
    rw [← iUnion_lcwtExhaustion_eq_Ioi_prod, mem_iUnion] at hp
    obtain ⟨N, hN⟩ := hp
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [indicator_of_notMem]
    exact fun hmem ↦ hmem (lcwtExhaustion_mono hn hN)
  have hlim : Tendsto (fun n : ℕ ↦ C0 * Real.sqrt (tailSq n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp htail_tendsto
    simpa [Real.sqrt_zero] using this.const_mul C0
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end Reconstruction

/-! ### Theorem 3.4: Reproducing Kernel and RKHS Structure of `W^M_ψ(L²(ℝ))` -/

section ReproducingKernel

/-- Reproducing kernel of `W^M_ψ(L²(ℝ))` (Theorem 3.4):
`K^M_ψ(x, y; a, b) = (2π |B| C_{ψ, M})⁻¹ ⟪ψ^M_{x,y}, ψ^M_{a,b}⟫_{L²(ℝ)}`. -/
def lcwtKernel (M : SL(2, ℝ)) (ψ : L2R) (p q : ℝ × ℝ) : ℂ :=
  ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹ *
    ⟪lcwtAtom M ψ p.1 p.2, lcwtAtom M ψ q.1 q.2⟫_ℂ

theorem lcwtKernel_eq_lcwt_atom (M : SL(2, ℝ)) (ψ : L2R) (p q : ℝ × ℝ) :
    lcwtKernel M ψ p q =
      ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹ *
        lcwt M ψ (lcwtAtom M ψ q.1 q.2) p.1 p.2 := by
  rw [lcwtKernel, lcwt_def]

theorem lcwtKernel_conj_symm (M : SL(2, ℝ)) (ψ : L2R) (p q : ℝ × ℝ) :
    star (lcwtKernel M ψ p q) = lcwtKernel M ψ q p := by
  rw [lcwtKernel, lcwtKernel, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    inner_conj_symm, mul_comm]

/-- Pointwise upper bound on the reproducing kernel (Theorem 3.4):
`‖K^M_ψ(x, y; a, b)‖ ≤ ‖ψ‖² / (2π |B| C_{ψ, M})`. -/
theorem norm_lcwtKernel_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (p q : ℝ × ℝ) :
    ‖lcwtKernel M ψ p q‖ ≤ ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  rw [lcwtKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
    inv_mul_eq_div, div_le_div_iff_of_pos_right hc_pos]
  calc
    ‖⟪lcwtAtom M ψ p.1 p.2, lcwtAtom M ψ q.1 q.2⟫_ℂ‖
      ≤ ‖lcwtAtom M ψ p.1 p.2‖ * ‖lcwtAtom M ψ q.1 q.2‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * ‖ψ‖ := by gcongr <;> exact norm_lcwtAtom_le _ _ _ _
    _ = ‖ψ‖ ^ 2 := (sq ‖ψ‖).symm

/-- For each `(a, b) ∈ ℝ⁺ × ℝ`, `(x, y) ↦ K^M_ψ(x, y; a, b)` lies in `L²(ℝ⁺ × ℝ, dadb)`. -/
theorem memLp_lcwtKernel {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (q : ℝ × ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ lcwtKernel M ψ p q) 2 lcwtMeasure := by
  simp_rw [lcwtKernel_eq_lcwt_atom]
  exact (memLp_lcwt hB hψ (lcwtAtom M ψ q.1 q.2)).const_mul _

/-- `K^M_ψ(·, ·; a, b)` as an element of `L²(ℝ⁺ × ℝ, dadb)`. -/
def lcwtKernelLp (M : SL(2, ℝ)) (ψ : L2R) (q : ℝ × ℝ) : Lp ℂ 2 lcwtMeasure := by
  classical
  exact if h : MemLp (fun p : ℝ × ℝ ↦ lcwtKernel M ψ p q) 2 lcwtMeasure then h.toLp _ else 0

theorem coeFn_lcwtKernelLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (q : ℝ × ℝ) :
    (lcwtKernelLp M ψ q : ℝ × ℝ → ℂ) =ᵐ[lcwtMeasure] fun p : ℝ × ℝ ↦ lcwtKernel M ψ p q := by
  classical
  have hm := memLp_lcwtKernel hB hψ q
  have hdef : lcwtKernelLp M ψ q = hm.toLp _ := by unfold lcwtKernelLp; exact dite_eq_left hm
  rw [hdef]; exact MemLp.coeFn_toLp hm

theorem lcwtKernelLp_eq_smul_lcwtLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (q : ℝ × ℝ) :
    lcwtKernelLp M ψ q =
      ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹ •
        lcwtLp M ψ (lcwtAtom M ψ q.1 q.2) := by
  apply Lp.ext
  filter_upwards [coeFn_lcwtKernelLp hB hψ q,
    Lp.coeFn_smul (((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹)
      (lcwtLp M ψ (lcwtAtom M ψ q.1 q.2)),
    coeFn_lcwtLp hB hψ (lcwtAtom M ψ q.1 q.2)] with p h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3, lcwtKernel_eq_lcwt_atom]

/-- Squared `L²` norm of `K^M_ψ(·, ·; a, b)` for `0 < a` (Theorem 3.4, equation after (3.11)):
`‖K^M_ψ(·, ·; a, b)‖²_{L²(ℝ⁺ × ℝ)} = ‖ψ‖² / (2π |B| C_{ψ, M})`. -/
theorem norm_sq_lcwtKernelLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {q : ℝ × ℝ} (hq : 0 < q.1) :
    ‖lcwtKernelLp M ψ q‖ ^ 2 = ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  rw [lcwtKernelLp_eq_smul_lcwtLp hB hψ q, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le, norm_lcwtLp hB hψ, norm_lcwtAtom _ _ hq]
  calc
    ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ)⁻¹ *
        (Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖ψ‖)) ^ 2
      = (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ)⁻¹ ^ 2 *
          (Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) ^ 2 * ‖ψ‖ ^ 2) := by ring
    _ = ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
          rw [Real.sq_sqrt hc_pos.le]
          field_simp [hc_pos.ne']

/-- Reproducing identity (Theorem 3.4): for every `f ∈ L²(ℝ)` and `(a, b) ∈ ℝ × ℝ`,
`⟪K^M_ψ(·, ·; a, b), W^M_ψ f⟫_{L²(ℝ⁺ × ℝ)} = (W^M_ψ f)(a, b)`. -/
theorem inner_lcwtKernelLp_lcwtLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) (q : ℝ × ℝ) :
    ⟪lcwtKernelLp M ψ q, lcwtLp M ψ f⟫_ℂ = lcwt M ψ f q.1 q.2 := by
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  rw [lcwtKernelLp_eq_smul_lcwtLp hB hψ q, inner_smul_left, inner_lcwtLp_self hB hψ,
    map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_mul, lcwt_def]

/-- The range subspace `W^M_ψ(L²(ℝ)) ⊆ L²(ℝ⁺ × ℝ, dadb)`. -/
def lcwtRange (M : SL(2, ℝ)) (ψ : L2R) : Submodule ℂ (Lp ℂ 2 lcwtMeasure) :=
  LinearMap.range (lcwtCLM M ψ).toLinearMap

theorem mem_lcwtRange_iff {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F : Lp ℂ 2 lcwtMeasure) :
    F ∈ lcwtRange M ψ ↔ ∃ f : L2R, lcwtLp M ψ f = F := by
  simp [lcwtRange, lcwtCLM_apply hB hψ]

theorem lcwtLp_mem_lcwtRange {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    lcwtLp M ψ f ∈ lcwtRange M ψ :=
  (mem_lcwtRange_iff hB hψ _).mpr ⟨f, rfl⟩

/-- `W^M_ψ(L²(ℝ))` is closed in `L²(ℝ⁺ × ℝ, dadb)`. -/
theorem isClosed_lcwtRange {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) :
    IsClosed (lcwtRange M ψ : Set (Lp ℂ 2 lcwtMeasure)) := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
    have := hψ.waveletConst_pos; positivity
  refine isSeqClosed_iff_isClosed.mp fun u F hu hlim ↦ ?_
  choose f hf using fun n ↦ (mem_lcwtRange_iff hB hψ (u n)).mp (hu n)
  have hf_cauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * Real.sqrt
      (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ)) (mul_pos hε hc_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm, ← hf m, ← hf n, ← lcwtCLM_apply hB hψ, ← lcwtCLM_apply hB hψ,
      ← map_sub, lcwtCLM_apply hB hψ, norm_lcwtLp hB hψ, mul_comm,
      ← lt_div_iff₀ hc_pos, mul_div_cancel_right₀ _ hc_pos.ne'] at hd
    rwa [dist_eq_norm]
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hf_cauchy
  have hlim' : Tendsto u atTop (𝓝 (lcwtLp M ψ f₀)) := by
    have hc : Tendsto (fun n ↦ lcwtCLM M ψ (f n)) atTop (𝓝 (lcwtCLM M ψ f₀)) :=
      ((lcwtCLM M ψ).continuous.tendsto f₀).comp hf₀
    rw [lcwtCLM_apply hB hψ] at hc
    refine hc.congr fun n ↦ ?_
    rw [lcwtCLM_apply hB hψ, hf n]
  rw [tendsto_nhds_unique hlim hlim']
  exact lcwtLp_mem_lcwtRange hB hψ f₀

/-- `W^M_ψ(L²(ℝ))` is a complete inner product space (Hilbert space). -/
theorem completeSpace_lcwtRange {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) :
    CompleteSpace (lcwtRange M ψ) :=
  (isClosed_lcwtRange hB hψ).completeSpace_coe

/-- Continuous inverse `W^M_ψ(L²(ℝ)) →L[ℂ] L²(ℝ)` of the LCWT on its range. -/
def lcwtRangeInvCLM {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) : lcwtRange M ψ →L[ℂ] L2R :=
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
    have := hψ.waveletConst_pos; positivity
  let e : L2R ≃ₗ[ℂ] lcwtRange M ψ :=
    LinearEquiv.ofInjective (lcwtCLM M ψ).toLinearMap fun f g hfg ↦ by
      have h0 : ‖lcwtCLM M ψ (f - g)‖ = 0 := by
        rw [map_sub]
        exact norm_sub_eq_zero_iff.mpr hfg
      rw [lcwtCLM_apply hB hψ, norm_lcwtLp hB hψ, mul_eq_zero, or_iff_right hc_pos.ne',
        norm_eq_zero, sub_eq_zero] at h0
      exact h0
  have he_coe : ∀ x : L2R, ((e x : lcwtRange M ψ) : Lp ℂ 2 lcwtMeasure) = lcwtLp M ψ x :=
    fun x ↦ lcwtCLM_apply hB hψ x
  LinearMap.mkContinuous e.symm.toLinearMap
    (Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ))⁻¹ fun F ↦ by
      have hF : e (e.symm F) = F := e.apply_symm_apply F
      have hnorm : ‖(F : Lp ℂ 2 lcwtMeasure)‖ =
          Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖e.symm F‖ := by
        have := congrArg (fun x : lcwtRange M ψ ↦ ‖(x : Lp ℂ 2 lcwtMeasure)‖) hF
        change ‖((e (e.symm F) : lcwtRange M ψ) : Lp ℂ 2 lcwtMeasure)‖ =
          ‖(F : Lp ℂ 2 lcwtMeasure)‖ at this
        rw [he_coe, norm_lcwtLp hB hψ] at this
        exact this.symm
      rw [LinearEquiv.coe_coe, inv_mul_eq_div, le_div_iff₀' hc_pos]
      exact hnorm.ge

theorem lcwtLp_lcwtRangeInvCLM {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F : lcwtRange M ψ) :
    lcwtLp M ψ (lcwtRangeInvCLM hB hψ F) = (F : Lp ℂ 2 lcwtMeasure) := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
    have := hψ.waveletConst_pos; positivity
  let e : L2R ≃ₗ[ℂ] lcwtRange M ψ :=
    LinearEquiv.ofInjective (lcwtCLM M ψ).toLinearMap fun f g hfg ↦ by
      have h0 : ‖lcwtCLM M ψ (f - g)‖ = 0 := by
        rw [map_sub]
        exact norm_sub_eq_zero_iff.mpr hfg
      rw [lcwtCLM_apply hB hψ, norm_lcwtLp hB hψ, mul_eq_zero, or_iff_right hc_pos.ne',
        norm_eq_zero, sub_eq_zero] at h0
      exact h0
  have he_coe : ∀ x : L2R, ((e x : lcwtRange M ψ) : Lp ℂ 2 lcwtMeasure) = lcwtLp M ψ x :=
    fun x ↦ lcwtCLM_apply hB hψ x
  have hF : e (e.symm F) = F := e.apply_symm_apply F
  have hcoe := congrArg Subtype.val hF
  dsimp only [lcwtRangeInvCLM, LinearMap.mkContinuous_apply, LinearEquiv.coe_coe]
  rw [← he_coe (e.symm F), hcoe]

theorem lcwtRangeInvCLM_lcwtLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    lcwtRangeInvCLM hB hψ ⟨lcwtLp M ψ f, lcwtLp_mem_lcwtRange hB hψ f⟩ = f := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
    have := hψ.waveletConst_pos; positivity
  have h0 :
      ‖lcwtLp M ψ (lcwtRangeInvCLM hB hψ ⟨lcwtLp M ψ f, lcwtLp_mem_lcwtRange hB hψ f⟩ - f)‖ =
        0 := by
    have hlin :
        lcwtLp M ψ (lcwtRangeInvCLM hB hψ ⟨lcwtLp M ψ f, lcwtLp_mem_lcwtRange hB hψ f⟩ - f) =
          0 := by
      rw [← lcwtCLM_apply hB hψ, map_sub, lcwtCLM_apply hB hψ, lcwtCLM_apply hB hψ,
        lcwtLp_lcwtRangeInvCLM, sub_self]
    rw [hlin, norm_zero]
  rw [norm_lcwtLp hB hψ, mul_eq_zero, or_iff_right hc_pos.ne', norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Canonical `RKHS ℂ (lcwtRange M ψ) (ℝ × ℝ) ℂ` structure on `W^M_ψ(L²(ℝ))` (Theorem 3.4),
with pointwise evaluation `(W^M_ψ f)(a, b) = ⟪ψ^M_{a,b}, f⟫_{L²(ℝ)}`. -/
@[instance_reducible]
def rkhsLcwtRange {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) : RKHS ℂ (lcwtRange M ψ) (ℝ × ℝ) ℂ where
  coeCLM :=
    { toFun := fun F p ↦ lcwt M ψ (lcwtRangeInvCLM hB hψ F) p.1 p.2
      map_add' := fun F G ↦ by
        ext p; simp [map_add, inner_add_right]
      map_smul' := fun c F ↦ by
        ext p; simp [map_smul, inner_smul_right]
      cont := by
        refine continuous_pi fun p ↦ ?_
        have heq : (fun F : lcwtRange M ψ ↦ lcwt M ψ (lcwtRangeInvCLM hB hψ F) p.1 p.2) =
            fun F ↦ ⟪lcwtAtom M ψ p.1 p.2, lcwtRangeInvCLM hB hψ F⟫_ℂ := by
          ext F; exact lcwt_def _ _ _ _ _
        rw [heq]
        exact (continuous_const.inner (lcwtRangeInvCLM hB hψ).continuous) }
  coeCLM_injective := fun F G hFG ↦ by
    apply Subtype.ext
    rw [← lcwtLp_lcwtRangeInvCLM hB hψ F, ← lcwtLp_lcwtRangeInvCLM hB hψ G]
    apply Lp.ext
    filter_upwards [coeFn_lcwtLp hB hψ (lcwtRangeInvCLM hB hψ F),
      coeFn_lcwtLp hB hψ (lcwtRangeInvCLM hB hψ G)] with p h1 h2
    rw [h1, h2]
    exact congrFun hFG p

private def rkhs_kernel_lcwtRange_aux {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (p q : ℝ × ℝ) :
    PLift (let : RKHS ℂ (lcwtRange M ψ) (ℝ × ℝ) ℂ := rkhsLcwtRange hB hψ
           have : CompleteSpace (lcwtRange M ψ) := completeSpace_lcwtRange hB hψ
           RKHS.kernel (lcwtRange M ψ) p q 1 = lcwtKernel M ψ p q) := by
  let : RKHS ℂ (lcwtRange M ψ) (ℝ × ℝ) ℂ := rkhsLcwtRange hB hψ
  have : CompleteSpace (lcwtRange M ψ) := completeSpace_lcwtRange hB hψ
  refine ⟨?_⟩
  dsimp only
  let kq : lcwtRange M ψ :=
    ⟨lcwtKernelLp M ψ q, by
      rw [lcwtKernelLp_eq_smul_lcwtLp hB hψ q]
      exact Submodule.smul_mem _ _ (lcwtLp_mem_lcwtRange hB hψ _)⟩
  have hkerFun : RKHS.kerFun (lcwtRange M ψ) q 1 = kq := by
    refine ext_inner_right ℂ fun F ↦ ?_
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
    have hF_eval : (F : (ℝ × ℝ) → ℂ) q = lcwt M ψ (lcwtRangeInvCLM hB hψ F) q.1 q.2 := rfl
    have hF_val : (F : Lp ℂ 2 lcwtMeasure) = lcwtLp M ψ (lcwtRangeInvCLM hB hψ F) :=
      (lcwtLp_lcwtRangeInvCLM hB hψ F).symm
    symm
    change ⟪(kq : Lp ℂ 2 lcwtMeasure), (F : Lp ℂ 2 lcwtMeasure)⟫_ℂ = (F : (ℝ × ℝ) → ℂ) q
    rw [hF_eval, hF_val]
    exact inner_lcwtKernelLp_lcwtLp hB hψ (lcwtRangeInvCLM hB hψ F) q
  have h_apply : RKHS.kernel (lcwtRange M ψ) p q 1 =
      (RKHS.kerFun (lcwtRange M ψ) q 1 : (ℝ × ℝ) → ℂ) p :=
    (RKHS.kerFun_apply (lcwtRange M ψ) q 1 p).symm
  rw [h_apply, hkerFun]
  change lcwt M ψ (lcwtRangeInvCLM hB hψ kq) p.1 p.2 = lcwtKernel M ψ p q
  have hkq_inv : lcwtRangeInvCLM hB hψ kq =
      ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹ • lcwtAtom M ψ q.1 q.2 := by
    have hkq_eq : kq =
        ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ : ℝ) : ℂ)⁻¹ •
          ⟨lcwtLp M ψ (lcwtAtom M ψ q.1 q.2), lcwtLp_mem_lcwtRange hB hψ _⟩ := by
      apply Subtype.ext
      exact lcwtKernelLp_eq_smul_lcwtLp hB hψ q
    rw [hkq_eq, map_smul, lcwtRangeInvCLM_lcwtLp]
  rw [hkq_inv, lcwt_smul_right, lcwtKernel_eq_lcwt_atom]

/-- The reproducing kernel `RKHS.kernel (lcwtRange M ψ)` agrees with `lcwtKernel M ψ`
(Theorem 3.4). -/
theorem rkhs_kernel_lcwtRange {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (p q : ℝ × ℝ) :
    let : RKHS ℂ (lcwtRange M ψ) (ℝ × ℝ) ℂ := rkhsLcwtRange hB hψ
    have : CompleteSpace (lcwtRange M ψ) := completeSpace_lcwtRange hB hψ
    RKHS.kernel (lcwtRange M ψ) p q 1 = lcwtKernel M ψ p q :=
  (rkhs_kernel_lcwtRange_aux hB hψ p q).down

/-! ### Orthogonal Projection onto `W^M_ψ(L²(ℝ))` -/

/-- Orthogonal projection `P_ψ : L²(ℝ⁺ × ℝ, dadb) →L[ℂ] L²(ℝ⁺ × ℝ, dadb)` onto the closed
range `W^M_ψ(L²(ℝ))`. -/
def lcwtRangeProj (M : SL(2, ℝ)) (ψ : L2R) : Lp ℂ 2 lcwtMeasure →L[ℂ] Lp ℂ 2 lcwtMeasure := by
  classical
  exact if h : CompleteSpace (lcwtRange M ψ) then
    have : CompleteSpace (lcwtRange M ψ) := h
    (lcwtRange M ψ).starProjection
  else 0

theorem lcwtRangeProj_of_mem {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {F : Lp ℂ 2 lcwtMeasure} (hF : F ∈ lcwtRange M ψ) :
    lcwtRangeProj M ψ F = F := by
  classical
  have hc : CompleteSpace (lcwtRange M ψ) := completeSpace_lcwtRange hB hψ
  dsimp only [lcwtRangeProj]
  rw [dite_eq_left hc]
  have : CompleteSpace (lcwtRange M ψ) := hc
  exact Submodule.starProjection_eq_self_iff.mpr hF

theorem lcwtRangeProj_lcwtLp {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    lcwtRangeProj M ψ (lcwtLp M ψ f) = lcwtLp M ψ f :=
  lcwtRangeProj_of_mem hB hψ (lcwtLp_mem_lcwtRange hB hψ f)

theorem lcwtRangeProj_mem_lcwtRange {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F : Lp ℂ 2 lcwtMeasure) :
    lcwtRangeProj M ψ F ∈ lcwtRange M ψ := by
  classical
  have hc : CompleteSpace (lcwtRange M ψ) := completeSpace_lcwtRange hB hψ
  dsimp only [lcwtRangeProj]
  rw [dite_eq_left hc]
  have : CompleteSpace (lcwtRange M ψ) := hc
  exact Submodule.starProjection_apply_mem (lcwtRange M ψ) F

theorem lcwtRangeProj_inner_left_eq_right {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F G : Lp ℂ 2 lcwtMeasure) :
    ⟪lcwtRangeProj M ψ F, G⟫_ℂ = ⟪F, lcwtRangeProj M ψ G⟫_ℂ := by
  classical
  have hc : CompleteSpace (lcwtRange M ψ) := completeSpace_lcwtRange hB hψ
  dsimp only [lcwtRangeProj]
  rw [dite_eq_left hc]
  have : CompleteSpace (lcwtRange M ψ) := hc
  exact Submodule.inner_starProjection_left_eq_right (lcwtRange M ψ) F G

theorem lcwtRangeProj_isSelfAdjoint {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) :
    IsSelfAdjoint (lcwtRangeProj M ψ) := by
  rw [IsSelfAdjoint]
  refine ContinuousLinearMap.ext fun F ↦ ext_inner_right ℂ fun G ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    lcwtRangeProj_inner_left_eq_right hB hψ]

theorem lcwtRangeProj_idem {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F : Lp ℂ 2 lcwtMeasure) :
    lcwtRangeProj M ψ (lcwtRangeProj M ψ F) = lcwtRangeProj M ψ F :=
  lcwtRangeProj_of_mem hB hψ (lcwtRangeProj_mem_lcwtRange hB hψ F)

/-- Integral representation of the orthogonal projection `P_ψ F` (used in Theorem 5.1):
`(P_ψ F)(a, b) = ∫ F(x, y) conj(K^M_ψ(x, y; a, b)) dx dy` a.e. -/
theorem lcwtRangeProj_apply_ae {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F : Lp ℂ 2 lcwtMeasure) :
    (lcwtRangeProj M ψ F : ℝ × ℝ → ℂ) =ᵐ[lcwtMeasure]
      fun p : ℝ × ℝ ↦ ∫ q : ℝ × ℝ, (F : ℝ × ℝ → ℂ) q * star (lcwtKernel M ψ q p) ∂lcwtMeasure := by
  let PF : lcwtRange M ψ := ⟨lcwtRangeProj M ψ F, lcwtRangeProj_mem_lcwtRange hB hψ F⟩
  let g : L2R := lcwtRangeInvCLM hB hψ PF
  have hPF_eq : lcwtRangeProj M ψ F = lcwtLp M ψ g :=
    (lcwtLp_lcwtRangeInvCLM hB hψ PF).symm
  filter_upwards [coeFn_lcwtLp hB hψ g] with p hp
  rw [hPF_eq, hp]
  have hker_inner : lcwt M ψ g p.1 p.2 = ⟪lcwtKernelLp M ψ p, lcwtLp M ψ g⟫_ℂ :=
    (inner_lcwtKernelLp_lcwtLp hB hψ g p).symm
  rw [hker_inner, ← hPF_eq]
  have hproj_inner : ⟪lcwtKernelLp M ψ p, lcwtRangeProj M ψ F⟫_ℂ = ⟪lcwtKernelLp M ψ p, F⟫_ℂ := by
    have hk_mem : lcwtKernelLp M ψ p ∈ lcwtRange M ψ := by
      rw [lcwtKernelLp_eq_smul_lcwtLp hB hψ p]
      exact Submodule.smul_mem _ _ (lcwtLp_mem_lcwtRange hB hψ _)
    rw [← lcwtRangeProj_inner_left_eq_right hB hψ, lcwtRangeProj_of_mem hB hψ hk_mem]
  rw [hproj_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lcwtKernelLp hB hψ p] with q hq
  rw [hq, RCLike.inner_apply, Complex.star_def]

end ReproducingKernel

end Papers.arxiv_2202_12244

end
