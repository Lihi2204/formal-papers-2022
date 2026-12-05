module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.SurrogateModel

import PaperLib.Analysis.Bochner.KolmogorovInversion
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# CLT Gaussian-Surrogate Gil-Pelaez Outage Inversion and Non-Vacuity

This module establishes atomlessness (`NullSingletonClass`), high-frequency characteristic-function
decay, and closed-form Gil-Pelaez cumulative distribution function (CDF) outage probability
inversion formulas (`Eq. (10)`) on the Central Limit Theorem (CLT) Gaussian-surrogate probability
space `surrogateMeasure`, together with strict `(0, 1)` outage bounds, joint verification on the
default simulation configuration (`defaultHybridRISSystem`, `defaultChannelVariances`), and coupling
to the minimax active-RIS power-allocation feasible set `p1Feasible` (`Eqs. (12)–(13)`) for Arslan
et al. (`arXiv:2208.03582v1`) under standard Lean axioms.

## Main declarations

* `nullSingletonClass_map_surrG1`, `nullSingletonClass_map_surrG2`: atomlessness of the pushforward
  laws of `surrG1` and `surrG2` under `surrogateMeasure`.
* `integrableOn_charFun_surrG1_sub_gaussian`, `integrableOn_charFun_surrG2_sub_gaussian`:
  logarithmic characteristic-function difference integrability on `(0, ∞)` against `𝒩(0, 1)`.
* `surrogateOutageProbOne_eq_gilPelaez`, `surrogateOutageProbTwo_eq_gilPelaez`: end-to-end Eq. (10)
  Gil-Pelaez Fourier-inversion outage probability formulas for user 1 and user 2.
* `surrogateOutageProbOne_mem_Ioo`, `defaultSystem_surrogateOutageProbOne_gilPelaez`,
  `defaultSystem_surrogateOutageProbTwo_gilPelaez`, `defaultSystem_surrogateOutageProbOne_mem_Ioo`,
  `surrogateOutage_max_mem_p1Feasible`: strict `(0, 1)` outage bounds, joint verification on the
  default simulation configuration, and coupling to the P1 optimization feasible set.

## Source correspondence

Corresponds to `main.tex`, Section III ("Theoretical Outage
Probability Analysis") and Section IV-A ("Problem Formulation"):
* Eq.: `surrogateOutageProbOne_eq_gilPelaez`,
  `surrogateOutageProbTwo_eq_gilPelaez`.
* Section IV Table II and Section V Table III joint instantiation:
  `defaultSystem_surrogateOutageProbOne_gilPelaez`,
  `defaultSystem_surrogateOutageProbTwo_gilPelaez`,
  `defaultSystem_surrogateOutageProbOne_mem_Ioo`.
* Eqs.–: `surrogateOutage_max_mem_p1Feasible`.

## Formalization Notes

* Evaluates Eq. using the repaired noncentral/central chi-squared characteristic
  functions `surrG1CF` and `surrG2CF` (including the `-(1 / 2)` exponent in Eq.) on
  the canonical CLT independent-Gaussian surrogate measure `surrogateMeasure`.
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Atomlessness, High-Frequency CF Integrability, and Gil-Pelaez Outage Theorems -/

private lemma sum_norm_sq_surrE {M : ℕ} (ω : SurrogateOmega M) :
    (∑ m : Fin M, ‖surrE ω m‖ ^ 2) = ∑ m : Fin M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) :=
  Finset.sum_congr rfl fun m _ ↦ norm_sq_surrE ω m

private lemma nullSingletonClass_map_const_mul_sq (ν : Measure ℝ) [NullSingletonClass ν]
    {c : ℝ} (hc : c ≠ 0) :
    NullSingletonClass (ν.map (fun x : ℝ ↦ c * x ^ 2)) := by
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  have hsub : (fun x : ℝ ↦ c * x ^ 2) ⁻¹' {y} ⊆ {Real.sqrt (y / c), -Real.sqrt (y / c)} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hsq : x ^ 2 = y / c := by rw [← hx, mul_div_cancel_left₀ _ hc]
    have hnn : 0 ≤ y / c := hsq ▸ sq_nonneg x
    have hfac : (x - Real.sqrt (y / c)) * (x + Real.sqrt (y / c)) = 0 := by
      calc (x - Real.sqrt (y / c)) * (x + Real.sqrt (y / c))
        _ = x ^ 2 - Real.sqrt (y / c) ^ 2 := by ring
        _ = y / c - y / c := by rw [hsq, Real.sq_sqrt hnn]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  refine measure_mono_null hsub ?_
  have hle := measure_union_le ({Real.sqrt (y / c)} : Set ℝ) {-Real.sqrt (y / c)} (μ := ν)
  rw [measure_singleton, measure_singleton, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma nullSingletonClass_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hUV : IndepFun U V P) (hU : Measurable U) (hV : Measurable V)
    (hNull : NullSingletonClass (P.map U)) :
    NullSingletonClass (P.map (fun ω ↦ U ω + V ω)) := by
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
  have _ : IsProbabilityMeasure (P.map V) :=
    ⟨by rw [Measure.map_apply hV MeasurableSet.univ]; simp⟩
  have hconv : P.map (U + V) = (P.map U) ∗ (P.map V) :=
    hUV.map_add_eq_map_conv_map₀' hU.aemeasurable hV.aemeasurable inferInstance inferInstance
  change NullSingletonClass (P.map (U + V))
  rw [hconv]
  exact MeasureTheory.nullSingletonClass_conv_left (P.map U) (P.map V)

/-- Atomlessness (`NullSingletonClass`) of the pushforward law of `surrG1` under
`surrogateMeasure sys v` whenever `0 < sys.Pt` and `0 < tableIVarA sys v + tableIVarB sys v / 2`. -/
theorem nullSingletonClass_map_surrG1 (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hs1 : 0 < tableIVarA sys v + tableIVarB sys v / 2) (thresh : ℝ) :
    NullSingletonClass ((surrogateMeasure sys v).map (fun ω ↦ surrG1 sys ω thresh)) := by
  let U : SurrogateOmega sys.M → ℝ := fun ω ↦ sys.Pt * (ω .reA + ω .reB) ^ 2
  let V : SurrogateOmega sys.M → ℝ := fun ω ↦
    sys.Pt * (ω .imB) ^ 2 - sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) * thresh -
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh
  have hG : (fun ω ↦ surrG1 sys ω thresh) = fun ω ↦ U ω + V ω := by
    ext ω; dsimp only [U, V]
    rw [surrG1_def, norm_sq_surrA_add_surrB, norm_sq_surrC_add_surrD]; ring
  have hU_meas : Measurable U := by fun_prop
  have hV_meas : Measurable V := by
    have hpt : V = fun ω ↦ sys.Pt * (ω .imB) ^ 2 -
        sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) * thresh -
        sys.sigmaZSq * sys.alpha *
          (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
      ext ω; dsimp only [V]; rw [sum_norm_sq_surrE]
    rw [hpt]; fun_prop
  have hUV : IndepFun U V (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reA, .reB} {idx | idx ≠ .reA ∧ idx ≠ .reB}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl) ⟨h1, h2⟩
          · exact h1 rfl
          · exact h2 rfl)
      hU_meas hV_meas
      (fun _ _ h ↦ by dsimp only [U]; rw [h .reA (by simp), h .reB (by simp)])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [V]
        have hE : (∑ m : Fin sys.M, ‖surrE ω₁ m‖ ^ 2) = ∑ m : Fin sys.M, ‖surrE ω₂ m‖ ^ 2 := by
          rw [sum_norm_sq_surrE, sum_norm_sq_surrE]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [h (.reE m) (by simp), h (.imE m) (by simp)]
        rw [h .imB (by simp), h .reC (by simp), h .reD (by simp), h .imC (by simp), hE])
  have hU_null : NullSingletonClass ((surrogateMeasure sys v).map U) := by
    have hcomp : U = (fun x : ℝ ↦ sys.Pt * x ^ 2) ∘
        fun ω : SurrogateOmega sys.M ↦ ω .reA + ω .reB :=
      rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), (hasLaw_reA_add_reB sys v).map_eq]
    have hne : (tableIVarA sys v + tableIVarB sys v / 2).toNNReal ≠ 0 := by
      intro h0
      have hle := Real.toNNReal_eq_zero.mp h0
      linarith
    have _ : NullSingletonClass
        (gaussianReal (tableIMeanA sys v) (tableIVarA sys v + tableIVarB sys v / 2).toNNReal) :=
      nullSingletonClass_gaussianReal hne
    exact nullSingletonClass_map_const_mul_sq _ hPt.ne'
  rw [hG]
  exact nullSingletonClass_map_add_of_indepFun hUV hU_meas hV_meas hU_null

/-- Atomlessness (`NullSingletonClass`) of the pushforward law of `surrG2` under
`surrogateMeasure sys v` whenever `0 < sys.Pt` and `0 < tableIVarC sys v / 2 + tableIVarD sys v`. -/
theorem nullSingletonClass_map_surrG2 (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hs1 : 0 < tableIVarC sys v / 2 + tableIVarD sys v) (thresh : ℝ) :
    NullSingletonClass ((surrogateMeasure sys v).map (fun ω ↦ surrG2 sys ω thresh)) := by
  let U : SurrogateOmega sys.M → ℝ := fun ω ↦ sys.Pt * (ω .reC + ω .reD) ^ 2
  let V : SurrogateOmega sys.M → ℝ := fun ω ↦
    sys.Pt * (ω .imC) ^ 2 -
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh
  have hG : (fun ω ↦ surrG2 sys ω thresh) = fun ω ↦ U ω + V ω := by
    ext ω; dsimp only [U, V]; rw [surrG2_def, norm_sq_surrC_add_surrD]; ring
  have hU_meas : Measurable U := by fun_prop
  have hV_meas : Measurable V := by
    have hpt : V = fun ω ↦ sys.Pt * (ω .imC) ^ 2 -
        sys.sigmaZSq * sys.alpha *
          (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
      ext ω; dsimp only [V]; rw [sum_norm_sq_surrE]
    rw [hpt]; fun_prop
  have hUV : IndepFun U V (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reC, .reD} {idx | idx ≠ .reC ∧ idx ≠ .reD}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl) ⟨h1, h2⟩
          · exact h1 rfl
          · exact h2 rfl)
      hU_meas hV_meas
      (fun _ _ h ↦ by dsimp only [U]; rw [h .reC (by simp), h .reD (by simp)])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [V]
        have hE : (∑ m : Fin sys.M, ‖surrE ω₁ m‖ ^ 2) = ∑ m : Fin sys.M, ‖surrE ω₂ m‖ ^ 2 := by
          rw [sum_norm_sq_surrE, sum_norm_sq_surrE]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [h (.reE m) (by simp), h (.imE m) (by simp)]
        rw [h .imC (by simp), hE])
  have hU_null : NullSingletonClass ((surrogateMeasure sys v).map U) := by
    have hcomp : U = (fun x : ℝ ↦ sys.Pt * x ^ 2) ∘
        fun ω : SurrogateOmega sys.M ↦ ω .reC + ω .reD :=
      rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), (hasLaw_reC_add_reD sys v).map_eq]
    have hne : (tableIVarC sys v / 2 + tableIVarD sys v).toNNReal ≠ 0 := by
      intro h0
      have hle := Real.toNNReal_eq_zero.mp h0
      linarith
    have _ : NullSingletonClass
        (gaussianReal (tableIMeanD sys v) (tableIVarC sys v / 2 + tableIVarD sys v).toNNReal) :=
      nullSingletonClass_gaussianReal hne
    exact nullSingletonClass_map_const_mul_sq _ hPt.ne'
  rw [hG]
  exact nullSingletonClass_map_add_of_indepFun hUV hU_meas hV_meas hU_null

private lemma measureReal_lt_eq_cdf_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    [NullSingletonClass (P.map X)] (g : ℝ) :
    P.real {ω | X ω < g} = ProbabilityTheory.cdf (P.map X) g := by
  rw [Measure.cdf_map P X hX.aemeasurable g]
  have hnull : P (X ⁻¹' {g}) = 0 := by
    rw [← Measure.map_apply hX (measurableSet_singleton g), measure_singleton]
  have hmeas_eq : P (X ⁻¹' Set.Iic g) = P {ω | X ω < g} := by
    have hunion : X ⁻¹' Set.Iic g = {ω | X ω < g} ∪ X ⁻¹' {g} := by
      ext ω; simp [le_iff_lt_or_eq]
    rw [hunion]
    refine le_antisymm ?_ (measure_mono Set.subset_union_left)
    calc P ({ω | X ω < g} ∪ X ⁻¹' {g})
      _ ≤ P {ω | X ω < g} + P (X ⁻¹' {g}) := measure_union_le _ _
      _ = P {ω | X ω < g} := by rw [hnull, add_zero]
  rw [Measure.real, Measure.real, hmeas_eq]

private lemma norm_noncentralCentralSumCF_one_le (μ1 : ℝ) {s1 s2 Pt ω : ℝ}
    (hPt : 0 < Pt) (hs1 : 0 < s1) (hs2 : 0 < s2) (hω : 1 < ω) :
    ‖noncentralCentralSumCF μ1 s1 s2 1 (Pt * ω)‖ / ω ≤
      (Pt * Real.sqrt (s1 * s2))⁻¹ * (1 + ω ^ 2)⁻¹ := by
  have hω0 : 0 < ω := zero_lt_one.trans hω
  let u1 : ℝ := 2 * (Pt * ω) * s1
  let u2 : ℝ := 2 * (Pt * ω) * s2
  have hu1 : 0 < u1 := by positivity
  have hu2 : 0 < u2 := by positivity
  let z1 : ℂ := 1 - 2 * Complex.I * ((Pt * ω : ℝ) : ℂ) * (s1 : ℂ)
  let z2 : ℂ := 1 - 2 * Complex.I * ((Pt * ω : ℝ) : ℂ) * (s2 : ℂ)
  have hz1_eq : z1 = 1 - Complex.I * (u1 : ℂ) := by dsimp only [z1, u1]; push_cast; ring
  have hz2_eq : z2 = 1 - Complex.I * (u2 : ℂ) := by dsimp only [z2, u2]; push_cast; ring
  have hz1_norm_ge : u1 ≤ ‖z1‖ := by
    have hsq : u1 ^ 2 ≤ ‖z1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hz1_eq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
        Complex.one_im, Complex.mul_im, one_mul, zero_add, zero_sub]
      nlinarith
    exact (abs_of_pos hu1) ▸ (abs_of_nonneg (norm_nonneg z1)) ▸ sq_le_sq.mp hsq
  have hz2_norm_ge : u2 ≤ ‖z2‖ := by
    have hsq : u2 ^ 2 ≤ ‖z2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hz2_eq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
        Complex.one_im, Complex.mul_im, one_mul, zero_add, zero_sub]
      nlinarith
    exact (abs_of_pos hu2) ▸ (abs_of_nonneg (norm_nonneg z2)) ▸ sq_le_sq.mp hsq
  have hcpow : ∀ {z : ℂ}, 0 < ‖z‖ → ‖z ^ (-(1 / 2 : ℂ))‖ ^ 2 = ‖z‖⁻¹ := by
    intro z hz
    have hexp : -(1 / 2 : ℂ) = -((2 : ℂ)⁻¹) := by ring
    rw [hexp, Complex.cpow_neg, norm_inv, inv_pow, ← norm_pow,
      Complex.cpow_ofNat_inv_pow z 2]
  have hz1_pos : 0 < ‖z1‖ := lt_of_lt_of_le hu1 hz1_norm_ge
  have hz2_pos : 0 < ‖z2‖ := lt_of_lt_of_le hu2 hz2_norm_ge
  have hprod_le : ‖z1 ^ (-(1 / 2 : ℂ)) * z2 ^ (-(1 : ℂ) / 2)‖ ≤
      (2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹ := by
    have he2 : (-(1 : ℂ) / 2) = -(1 / 2 : ℂ) := by ring
    rw [he2, norm_mul]
    have hsq1 : (‖z1 ^ (-(1 / 2 : ℂ))‖ * ‖z2 ^ (-(1 / 2 : ℂ))‖) ^ 2 = (‖z1‖ * ‖z2‖)⁻¹ := by
      rw [mul_pow, hcpow hz1_pos, hcpow hz2_pos, mul_inv]
    have hlow : (2 * Pt * Real.sqrt (s1 * s2) * ω) ^ 2 ≤ ‖z1‖ * ‖z2‖ := by
      calc (2 * Pt * Real.sqrt (s1 * s2) * ω) ^ 2
        _ = 4 * Pt ^ 2 * ω ^ 2 * (Real.sqrt (s1 * s2)) ^ 2 := by ring
        _ = 4 * Pt ^ 2 * ω ^ 2 * (s1 * s2) := by rw [Real.sq_sqrt (by positivity)]
        _ = u1 * u2 := by dsimp only [u1, u2]; ring
        _ ≤ ‖z1‖ * ‖z2‖ := mul_le_mul hz1_norm_ge hz2_norm_ge hu2.le hz1_pos.le
    have hsq_le : (‖z1 ^ (-(1 / 2 : ℂ))‖ * ‖z2 ^ (-(1 / 2 : ℂ))‖) ^ 2 ≤
        ((2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹) ^ 2 := by
      rw [hsq1, inv_pow]
      exact inv_anti₀ (by positivity) hlow
    have hnn1 : 0 ≤ ‖z1 ^ (-(1 / 2 : ℂ))‖ * ‖z2 ^ (-(1 / 2 : ℂ))‖ := by positivity
    have hnn2 : 0 ≤ (2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹ := by positivity
    exact (abs_of_nonneg hnn1) ▸ (abs_of_nonneg hnn2) ▸ sq_le_sq.mp hsq_le
  have hexp_le : ‖Complex.exp (Complex.I * ((Pt * ω : ℝ) : ℂ) * (μ1 ^ 2 : ℂ) / z1)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    let vnum : ℝ := (Pt * ω) * μ1 ^ 2
    have hvnum : 0 ≤ vnum := by positivity
    have hnum_eq : Complex.I * ((Pt * ω : ℝ) : ℂ) * (μ1 ^ 2 : ℂ) = Complex.I * (vnum : ℂ) := by
      dsimp only [vnum]; push_cast; ring
    rw [hnum_eq, hz1_eq, Complex.div_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.sub_re, Complex.one_re, sub_zero,
      Complex.mul_im, one_mul, zero_add, Complex.sub_im, Complex.one_im, zero_sub,
      zero_div, mul_neg]
    have hnp : -(vnum * u1) ≤ 0 := neg_nonpos.mpr (mul_nonneg hvnum hu1.le)
    exact div_nonpos_of_nonpos_of_nonneg hnp (Complex.normSq_nonneg _)
  rw [noncentralCentralSumCF_def]
  simp only [Nat.cast_one]
  change ‖(z1 ^ (-(1 / 2 : ℂ)) * z2 ^ (-(1 : ℂ) / 2)) *
      Complex.exp (Complex.I * ((Pt * ω : ℝ) : ℂ) * (μ1 ^ 2 : ℂ) / z1)‖ / ω ≤ _
  have hnum_le : ‖(z1 ^ (-(1 / 2 : ℂ)) * z2 ^ (-(1 : ℂ) / 2)) *
      Complex.exp (Complex.I * ((Pt * ω : ℝ) : ℂ) * (μ1 ^ 2 : ℂ) / z1)‖ ≤
      (2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹ := by
    rw [norm_mul]
    calc ‖z1 ^ (-(1 / 2 : ℂ)) * z2 ^ (-(1 : ℂ) / 2)‖ *
          ‖Complex.exp (Complex.I * ((Pt * ω : ℝ) : ℂ) * (μ1 ^ 2 : ℂ) / z1)‖
      _ ≤ (2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹ * 1 :=
          mul_le_mul hprod_le hexp_le (norm_nonneg _) (by positivity)
      _ = (2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹ := mul_one _
  have h1ω : 1 + ω ^ 2 ≤ 2 * ω ^ 2 := by nlinarith
  have hω_inv : (2 * ω ^ 2)⁻¹ ≤ (1 + ω ^ 2)⁻¹ := inv_anti₀ (by positivity) h1ω
  calc ‖(z1 ^ (-(1 / 2 : ℂ)) * z2 ^ (-(1 : ℂ) / 2)) *
        Complex.exp (Complex.I * ((Pt * ω : ℝ) : ℂ) * (μ1 ^ 2 : ℂ) / z1)‖ / ω
    _ ≤ (2 * Pt * Real.sqrt (s1 * s2) * ω)⁻¹ / ω :=
        div_le_div_of_nonneg_right hnum_le hω0.le
    _ = (Pt * Real.sqrt (s1 * s2))⁻¹ * (2 * ω ^ 2)⁻¹ := by
        field_simp [hPt.ne', (Real.sqrt_pos.mpr (mul_pos hs1 hs2)).ne', hω0.ne']
    _ ≤ (Pt * Real.sqrt (s1 * s2))⁻¹ * (1 + ω ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hω_inv (by positivity)

private lemma memLp_coord_surrogate (sys : HybridRISSystem) (v : ChannelVariances)
    (idx : SurrogateIndex sys.M) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω : SurrogateOmega sys.M ↦ ω idx) p (surrogateMeasure sys v) :=
  (memLp_id_gaussianReal' p hp).comp_measurePreserving (measurePreserving_eval _ idx)

private lemma integrable_id_map_surrG1 (sys : HybridRISSystem) (v : ChannelVariances)
    (thresh : ℝ) :
    Integrable (id : ℝ → ℝ) ((surrogateMeasure sys v).map (fun ω ↦ surrG1 sys ω thresh)) := by
  let P := surrogateMeasure sys v
  have h1 : MemLp (fun ω : SurrogateOmega sys.M ↦
      sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2)) 1 P :=
    (((memLp_pow_of_forall
      (fun q hq ↦ (memLp_coord_surrogate sys v .reA q hq).add
        (memLp_coord_surrogate sys v .reB q hq)) 2 1 (by simp)).add
      (memLp_pow_of_forall (memLp_coord_surrogate sys v .imB) 2 1 (by simp))).const_mul sys.Pt)
  have h2 : MemLp (fun ω : SurrogateOmega sys.M ↦
      (sys.Pt * thresh) * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2)) 1 P :=
    (((memLp_pow_of_forall
      (fun q hq ↦ (memLp_coord_surrogate sys v .reC q hq).add
        (memLp_coord_surrogate sys v .reD q hq)) 2 1 (by simp)).add
      (memLp_pow_of_forall (memLp_coord_surrogate sys v .imC) 2 1 (by simp))).const_mul _)
  have h3_sum : MemLp (fun ω : SurrogateOmega sys.M ↦
      ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) 1 P := by
    have hsum : (fun ω : SurrogateOmega sys.M ↦
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) =
        ∑ m : Fin sys.M, fun ω : SurrogateOmega sys.M ↦ ω (.reE m) ^ 2 + ω (.imE m) ^ 2 := by
      ext ω; simp
    rw [hsum]
    exact memLp_finsetSum' Finset.univ fun m _ ↦
      (memLp_pow_of_forall (memLp_coord_surrogate sys v (.reE m)) 2 1 (by simp)).add
        (memLp_pow_of_forall (memLp_coord_surrogate sys v (.imE m)) 2 1 (by simp))
  have h3 : MemLp (fun ω : SurrogateOmega sys.M ↦
      (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) 1 P :=
    h3_sum.const_mul (sys.sigmaZSq * sys.alpha * thresh)
  have hpt : (fun ω ↦ surrG1 sys ω thresh) = fun ω ↦
      sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2) -
      (sys.Pt * thresh) * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) -
      (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) := by
    ext ω
    rw [surrG1_def, norm_sq_surrA_add_surrB, norm_sq_surrC_add_surrD, sum_norm_sq_surrE]
    ring
  have hG_Lp : MemLp (fun ω ↦ surrG1 sys ω thresh) 1 P := by
    rw [hpt]
    exact (h1.sub h2).sub h3
  exact (integrable_map_measure aestronglyMeasurable_id hG_Lp.aemeasurable).mpr
    (hG_Lp.integrable le_rfl)

private lemma integrable_id_map_surrG2 (sys : HybridRISSystem) (v : ChannelVariances)
    (thresh : ℝ) :
    Integrable (id : ℝ → ℝ) ((surrogateMeasure sys v).map (fun ω ↦ surrG2 sys ω thresh)) := by
  let P := surrogateMeasure sys v
  have h1 : MemLp (fun ω : SurrogateOmega sys.M ↦
      sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2)) 1 P :=
    (((memLp_pow_of_forall
      (fun q hq ↦ (memLp_coord_surrogate sys v .reC q hq).add
        (memLp_coord_surrogate sys v .reD q hq)) 2 1 (by simp)).add
      (memLp_pow_of_forall (memLp_coord_surrogate sys v .imC) 2 1 (by simp))).const_mul sys.Pt)
  have h3_sum : MemLp (fun ω : SurrogateOmega sys.M ↦
      ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) 1 P := by
    have hsum : (fun ω : SurrogateOmega sys.M ↦
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) =
        ∑ m : Fin sys.M, fun ω : SurrogateOmega sys.M ↦ ω (.reE m) ^ 2 + ω (.imE m) ^ 2 := by
      ext ω; simp
    rw [hsum]
    exact memLp_finsetSum' Finset.univ fun m _ ↦
      (memLp_pow_of_forall (memLp_coord_surrogate sys v (.reE m)) 2 1 (by simp)).add
        (memLp_pow_of_forall (memLp_coord_surrogate sys v (.imE m)) 2 1 (by simp))
  have h3 : MemLp (fun ω : SurrogateOmega sys.M ↦
      (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) 1 P :=
    h3_sum.const_mul (sys.sigmaZSq * sys.alpha * thresh)
  have hpt : (fun ω ↦ surrG2 sys ω thresh) = fun ω ↦
      sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) -
      (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2) := by
    ext ω
    rw [surrG2_def, norm_sq_surrC_add_surrD, sum_norm_sq_surrE]
    ring
  have hG_Lp : MemLp (fun ω ↦ surrG2 sys ω thresh) 1 P := by
    rw [hpt]
    exact h1.sub h3
  exact (integrable_map_measure aestronglyMeasurable_id hG_Lp.aemeasurable).mpr
    (hG_Lp.integrable le_rfl)

/-- Logarithmic characteristic-function difference integrability on `(0, ∞)` for `surrG1`. -/
theorem integrableOn_charFun_surrG1_sub_gaussian (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hB : 0 < tableIVarB sys v) (thresh : ℝ) :
    let μ := (surrogateMeasure sys v).map (fun ω ↦ surrG1 sys ω thresh)
    IntegrableOn (fun ω : ℝ ↦ ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω) (Set.Ioi 0) := by
  intro μ
  let T1 : SurrogateOmega sys.M → ℝ := fun ω ↦ sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2
  let Rest : SurrogateOmega sys.M → ℝ := fun ω ↦
    sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 * thresh +
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh
  have hG : (fun x ↦ surrG1 sys x thresh) = fun x ↦ T1 x - Rest x := by
    ext x; dsimp only [T1, Rest]; rw [surrG1_def]; ring
  have h1_meas : Measurable T1 := by
    have hpt : T1 = fun ω ↦ sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2) := by
      ext ω; dsimp only [T1]; rw [norm_sq_surrA_add_surrB]
    rw [hpt]; fun_prop
  have hR_meas : Measurable Rest := by
    have hpt : Rest = fun ω ↦ sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) * thresh +
        sys.sigmaZSq * sys.alpha *
          (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
      ext ω; dsimp only [Rest]; rw [norm_sq_surrC_add_surrD, sum_norm_sq_surrE]
    rw [hpt]; fun_prop
  have _ : IsProbabilityMeasure μ :=
    ⟨by dsimp only [μ]; rw [hG, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  refine integrableOn_charFun_sub_gaussian_of_integrable μ
    (integrable_id_map_surrG1 sys v thresh) ?_
  have hind : IndepFun T1 Rest (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reA, .reB, .imB}
      {idx | idx ≠ .reA ∧ idx ≠ .reB ∧ idx ≠ .imB}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl | rfl) ⟨h1, h2, h3⟩
          · exact h1 rfl
          · exact h2 rfl
          · exact h3 rfl)
      h1_meas hR_meas
      (fun _ _ h ↦ by
        dsimp only [T1]; rw [norm_sq_surrA_add_surrB, norm_sq_surrA_add_surrB,
          h .reA (by simp), h .reB (by simp), h .imB (by simp)])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [Rest]; rw [norm_sq_surrC_add_surrD, norm_sq_surrC_add_surrD]
        have hE : (∑ m : Fin sys.M, ‖surrE ω₁ m‖ ^ 2) = ∑ m : Fin sys.M, ‖surrE ω₂ m‖ ^ 2 := by
          rw [sum_norm_sq_surrE, sum_norm_sq_surrE]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [h (.reE m) (by simp), h (.imE m) (by simp)]
        rw [h .reC (by simp), h .reD (by simp), h .imC (by simp), hE])
  let s1 : ℝ := tableIVarA sys v + tableIVarB sys v / 2
  let s2 : ℝ := tableIVarB sys v / 2
  have hs1 : 0 < s1 := add_pos_of_nonneg_of_pos (tableIVarA_nonneg sys v) (half_pos hB)
  have hs2 : 0 < s2 := half_pos hB
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ ‖charFun μ ω‖ / ω) volume :=
    (stronglyMeasurable_charFun.norm.div stronglyMeasurable_id).aestronglyMeasurable
  refine ((integrable_inv_one_add_sq.const_mul
    (sys.Pt * Real.sqrt (s1 * s2))⁻¹).integrableOn).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
  have hω1 : (1 : ℝ) < ω := hω
  have hω0 : 0 < ω := zero_lt_one.trans hω1
  have hcf_sub : charFun μ ω =
      charFun ((surrogateMeasure sys v).map T1) ω *
        charFun ((surrogateMeasure sys v).map Rest) (-ω) := by
    dsimp only [μ]; rw [hG]
    exact charFun_sub_indepFun hind h1_meas.aemeasurable hR_meas.aemeasurable ω
  have _ : IsProbabilityMeasure ((surrogateMeasure sys v).map Rest) :=
    ⟨by rw [Measure.map_apply hR_meas MeasurableSet.univ]; simp⟩
  have hle1 : ‖charFun μ ω‖ ≤
      ‖noncentralCentralSumCF (tableIMeanA sys v) s1 s2 1 (sys.Pt * ω)‖ := by
    rw [hcf_sub, norm_mul, charFun_surrSignalOne sys v hB sys.Pt ω]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one (-ω))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hω0.le)]
  exact (div_le_div_of_nonneg_right hle1 hω0.le).trans
    (norm_noncentralCentralSumCF_one_le (tableIMeanA sys v) hPt hs1 hs2 hω1)

/-- Logarithmic characteristic-function difference integrability on `(0, ∞)` for `surrG2`. -/
theorem integrableOn_charFun_surrG2_sub_gaussian (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hC : 0 < tableIVarC sys v) (thresh : ℝ) :
    let μ := (surrogateMeasure sys v).map (fun ω ↦ surrG2 sys ω thresh)
    IntegrableOn (fun ω : ℝ ↦ ‖charFun μ ω - charFun (gaussianReal 0 1) ω‖ / ω) (Set.Ioi 0) := by
  intro μ
  let T1 : SurrogateOmega sys.M → ℝ := fun ω ↦ sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2
  let T3 : SurrogateOmega sys.M → ℝ :=
    fun ω ↦ sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh
  have hG : (fun x ↦ surrG2 sys x thresh) = fun x ↦ T1 x - T3 x := by
    ext x; dsimp only [T1, T3]; rw [surrG2_def]
  have h1_meas : Measurable T1 := by
    have hpt : T1 = fun ω ↦ sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) := by
      ext ω; dsimp only [T1]; rw [norm_sq_surrC_add_surrD]
    rw [hpt]; fun_prop
  have h3_meas : Measurable T3 := by
    have hpt : T3 = fun ω ↦ sys.sigmaZSq * sys.alpha *
        (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
      ext ω; dsimp only [T3]; rw [sum_norm_sq_surrE]
    rw [hpt]; fun_prop
  have _ : IsProbabilityMeasure μ :=
    ⟨by dsimp only [μ]; rw [hG, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  refine integrableOn_charFun_sub_gaussian_of_integrable μ
    (integrable_id_map_surrG2 sys v thresh) ?_
  have hind : IndepFun T1 T3 (surrogateMeasure sys v) :=
    indepFun_surrogate_of_support {.reC, .imC, .reD} {idx | ∃ m, idx = .reE m ∨ idx = .imE m}
      (by rw [Set.disjoint_left]; rintro x (rfl | rfl | rfl) ⟨m, h | h⟩ <;> cases h)
      h1_meas h3_meas
      (fun _ _ h ↦ by
        dsimp only [T1]; rw [norm_sq_surrC_add_surrD, norm_sq_surrC_add_surrD,
          h .reC (by simp), h .imC (by simp), h .reD (by simp)])
      (fun ω₁ ω₂ h ↦ by
        dsimp only [T3]
        have hE : (∑ m : Fin sys.M, ‖surrE ω₁ m‖ ^ 2) = ∑ m : Fin sys.M, ‖surrE ω₂ m‖ ^ 2 := by
          rw [sum_norm_sq_surrE, sum_norm_sq_surrE]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [h (.reE m) ⟨m, Or.inl rfl⟩, h (.imE m) ⟨m, Or.inr rfl⟩]
        rw [hE])
  let s1 : ℝ := tableIVarC sys v / 2 + tableIVarD sys v
  let s2 : ℝ := tableIVarC sys v / 2
  have hs1 : 0 < s1 := add_pos_of_pos_of_nonneg (half_pos hC) (tableIVarD_nonneg sys v)
  have hs2 : 0 < s2 := half_pos hC
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ ‖charFun μ ω‖ / ω) volume :=
    (stronglyMeasurable_charFun.norm.div stronglyMeasurable_id).aestronglyMeasurable
  refine ((integrable_inv_one_add_sq.const_mul
    (sys.Pt * Real.sqrt (s1 * s2))⁻¹).integrableOn).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
  have hω1 : (1 : ℝ) < ω := hω
  have hω0 : 0 < ω := zero_lt_one.trans hω1
  have hcf_sub : charFun μ ω =
      charFun ((surrogateMeasure sys v).map T1) ω *
        charFun ((surrogateMeasure sys v).map T3) (-ω) := by
    dsimp only [μ]; rw [hG]
    exact charFun_sub_indepFun hind h1_meas.aemeasurable h3_meas.aemeasurable ω
  have _ : IsProbabilityMeasure ((surrogateMeasure sys v).map T3) :=
    ⟨by rw [Measure.map_apply h3_meas MeasurableSet.univ]; simp⟩
  have hle1 : ‖charFun μ ω‖ ≤
      ‖noncentralCentralSumCF (tableIMeanD sys v) s1 s2 1 (sys.Pt * ω)‖ := by
    rw [hcf_sub, norm_mul, charFun_surrSignalTwo sys v hC sys.Pt ω]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one (-ω))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hω0.le)]
  exact (div_le_div_of_nonneg_right hle1 hω0.le).trans
    (norm_noncentralCentralSumCF_one_le (tableIMeanD sys v) hPt hs1 hs2 hω1)

/-- **End-to-End Gil-Pelaez Outage Probability Formula for User 1**: on the CLT
Gaussian-surrogate probability space `surrogateMeasure sys v` with positive transmit power, AWGN
variance, and non-degenerate channel variances, user 1's outage probability equals the closed-form
Gil-Pelaez integral evaluated at `g = sys.W0 * rateThresholdToSINR r1` with characteristic function
`surrG1CF`. -/
theorem surrogateOutageProbOne_eq_gilPelaez (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hW0 : 0 < sys.W0)
    (hB : 0 < tableIVarB sys v) (hC : 0 < tableIVarC sys v) (hHBS : 0 < v.sigmaSqHBS)
    (r1 : ℝ) :
    let thresh := rateThresholdToSINR r1
    let g := sys.W0 * thresh
    surrogateOutageProbOne sys v r1 =
      1 / 2 - ∫ w in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (w : ℂ) * (g : ℂ)) * surrG1CF sys v thresh w).im /
          (w * Real.pi) := by
  intro thresh g
  let X : SurrogateOmega sys.M → ℝ := fun ω ↦ surrG1 sys ω thresh
  have hX_meas : Measurable X := by
    have hpt : X = fun ω ↦ sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2) -
        sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) * thresh -
        sys.sigmaZSq * sys.alpha *
          (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
      ext ω; dsimp only [X]
      rw [surrG1_def, norm_sq_surrA_add_surrB, norm_sq_surrC_add_surrD, sum_norm_sq_surrE]
    rw [hpt]; fun_prop
  let μ : Measure ℝ := (surrogateMeasure sys v).map X
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ]; simp⟩
  have hs1 : 0 < tableIVarA sys v + tableIVarB sys v / 2 :=
    add_pos_of_nonneg_of_pos (tableIVarA_nonneg sys v) (half_pos hB)
  have _ : NullSingletonClass μ := nullSingletonClass_map_surrG1 sys v hPt hs1 thresh
  rw [surrogateOutageProbOne_eq_measureReal_surrG1_lt sys v hW0 r1]
  change (surrogateMeasure sys v).real {ω | X ω < g} = _
  rw [measureReal_lt_eq_cdf_map hX_meas g,
    gilPelaez_cdf_inversion μ (integrableOn_charFun_surrG1_sub_gaussian sys v hPt hB thresh) g]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  dsimp only [μ, X]
  rw [charFun_surrG1 sys v hB hC hHBS thresh w]

/-- **End-to-End Gil-Pelaez Outage Probability Formula for User 2**: on the CLT
Gaussian-surrogate probability space `surrogateMeasure sys v` under perfect SIC, user 2's outage
probability equals the closed-form Gil-Pelaez integral evaluated at
`g = sys.W0 * rateThresholdToSINR r2` with characteristic function `surrG2CF`. -/
theorem surrogateOutageProbTwo_eq_gilPelaez (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hW0 : 0 < sys.W0)
    (hC : 0 < tableIVarC sys v) (hHBS : 0 < v.sigmaSqHBS) (r2 : ℝ) :
    let thresh := rateThresholdToSINR r2
    let g := sys.W0 * thresh
    surrogateOutageProbTwo sys v r2 =
      1 / 2 - ∫ w in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (w : ℂ) * (g : ℂ)) * surrG2CF sys v thresh w).im /
          (w * Real.pi) := by
  intro thresh g
  let X : SurrogateOmega sys.M → ℝ := fun ω ↦ surrG2 sys ω thresh
  have hX_meas : Measurable X := by
    have hpt : X = fun ω ↦ sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) -
        sys.sigmaZSq * sys.alpha *
          (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
      ext ω; dsimp only [X]
      rw [surrG2_def, norm_sq_surrC_add_surrD, sum_norm_sq_surrE]
    rw [hpt]; fun_prop
  let μ : Measure ℝ := (surrogateMeasure sys v).map X
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ]; simp⟩
  have hs1 : 0 < tableIVarC sys v / 2 + tableIVarD sys v :=
    add_pos_of_pos_of_nonneg (half_pos hC) (tableIVarD_nonneg sys v)
  have _ : NullSingletonClass μ := nullSingletonClass_map_surrG2 sys v hPt hs1 thresh
  rw [surrogateOutageProbTwo_eq_measureReal_surrG2_lt sys v hW0 r2]
  change (surrogateMeasure sys v).real {ω | X ω < g} = _
  rw [measureReal_lt_eq_cdf_map hX_meas g,
    gilPelaez_cdf_inversion μ (integrableOn_charFun_surrG2_sub_gaussian sys v hPt hC thresh) g]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  dsimp only [μ, X]
  rw [charFun_surrG2 sys v hC hHBS thresh w]

/-! ### Non-Vacuity Bounds, Default-System Verification, and P1 Coupling -/

private lemma measure_pi_Ioo_pos {sys : HybridRISSystem} {v : ChannelVariances}
    (hVar : ∀ i : SurrogateIndex sys.M, 0 < surrogateVar sys v i)
    (a b : SurrogateIndex sys.M → ℝ) (hab : ∀ i, a i < b i) :
    0 < (surrogateMeasure sys v).real (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
  have hm : (surrogateMeasure sys v) (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) =
      ∏ i : SurrogateIndex sys.M,
        gaussianReal (surrogateMean sys v i) (surrogateVar sys v i).toNNReal
          (Set.Ioo (a i) (b i)) := by
    rw [surrogateMeasure_def, Measure.pi_pi]
  have hpos_each : ∀ i : SurrogateIndex sys.M,
      0 < gaussianReal (surrogateMean sys v i) (surrogateVar sys v i).toNNReal
        (Set.Ioo (a i) (b i)) := fun i ↦ by
    have hv : (surrogateVar sys v i).toNNReal ≠ 0 := by
      intro h0; linarith [Real.toNNReal_eq_zero.mp h0, hVar i]
    have hpre : Real.toEReal ⁻¹' Set.Ioo (a i : EReal) (b i : EReal) = Set.Ioo (a i) (b i) := by
      ext x; simp
    rw [← hpre]
    exact gaussianReal_preimage_Ioo_pos (surrogateMean sys v i) hv
      (EReal.coe_lt_coe_iff.mpr (hab i))
  have hfin : (surrogateMeasure sys v) (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) ≠ ⊤ :=
    measure_ne_top _ _
  have hpos_prod : 0 < (surrogateMeasure sys v) (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
    rw [hm]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos_each i).ne')
  exact ENNReal.toReal_pos hpos_prod.ne' hfin

/-- Strict `(0, 1)` bounds for `surrogateOutageProbOne` at any positive target rate `0 < r1` under
strictly positive coordinate variances, `0 < sys.Pt`, and `0 < sys.W0`. -/
theorem surrogateOutageProbOne_mem_Ioo (sys : HybridRISSystem) (v : ChannelVariances)
    (hPt : 0 < sys.Pt) (hW0 : 0 < sys.W0)
    (hA : 0 < tableIVarA sys v) (hB : 0 < tableIVarB sys v)
    (hC : 0 < tableIVarC sys v) (hD : 0 < tableIVarD sys v) (hHBS : 0 < v.sigmaSqHBS)
    {r1 : ℝ} (hr1 : 0 < r1) :
    surrogateOutageProbOne sys v r1 ∈ Set.Ioo 0 1 := by
  have hVar : ∀ i : SurrogateIndex sys.M, 0 < surrogateVar sys v i := fun i ↦ by
    cases i with
    | reA => exact hA
    | reB => exact half_pos hB
    | imB => exact half_pos hB
    | reC => exact half_pos hC
    | imC => exact half_pos hC
    | reD => exact hD
    | reE _ => exact half_pos hHBS
    | imE _ => exact half_pos hHBS
  let thresh := rateThresholdToSINR r1
  have hthresh : 0 < thresh := rateThresholdToSINR_pos hr1
  let g := sys.W0 * thresh
  have hg : 0 < g := mul_pos hW0 hthresh
  rw [surrogateOutageProbOne_eq_measureReal_surrG1_lt sys v hW0 r1]
  change (surrogateMeasure sys v).real {ω | surrG1 sys ω thresh < g} ∈ Set.Ioo 0 1
  refine ⟨?_, ?_⟩
  · let δ : ℝ := Real.sqrt (g / (6 * sys.Pt))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hsub : (Set.univ.pi fun _ : SurrogateIndex sys.M ↦ Set.Ioo (-δ) δ) ⊆
        {ω | surrG1 sys ω thresh < g} := by
      intro ω hω
      have hreA : ω .reA ∈ Set.Ioo (-δ) δ := hω .reA (Set.mem_univ _)
      have hreB : ω .reB ∈ Set.Ioo (-δ) δ := hω .reB (Set.mem_univ _)
      have himB : ω .imB ∈ Set.Ioo (-δ) δ := hω .imB (Set.mem_univ _)
      simp only [Set.mem_Ioo] at hreA hreB himB
      have hsq1 : (ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2 ≤ 5 * δ ^ 2 := by nlinarith
      have hsqδ : δ ^ 2 = g / (6 * sys.Pt) := Real.sq_sqrt (by positivity)
      have hsig : sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 < g := by
        rw [norm_sq_surrA_add_surrB]
        have hle : sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2) ≤ 5 * g / 6 := by
          calc sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2)
            _ ≤ sys.Pt * (5 * δ ^ 2) := mul_le_mul_of_nonneg_left hsq1 sys.hPt
            _ = sys.Pt * (5 * (g / (6 * sys.Pt))) := by rw [hsqδ]
            _ = 5 * g / 6 := by field_simp [hPt.ne']
        linarith
      have hnonneg2 : 0 ≤ sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 * thresh :=
        mul_nonneg (mul_nonneg sys.hPt (sq_nonneg _)) hthresh.le
      have hnonneg3 : 0 ≤ sys.sigmaZSq * sys.alpha *
          (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh :=
        mul_nonneg (mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hthresh.le
      change surrG1 sys ω thresh < g
      rw [surrG1_def]
      linarith
    exact lt_of_lt_of_le (measure_pi_Ioo_pos hVar _ _ fun _ ↦ by linarith) (measureReal_mono hsub)
  · let B_int : ℝ := 5 * sys.Pt * thresh + 2 * sys.sigmaZSq * sys.alpha * sys.M * thresh + g + 1
    have hB_pos : 0 < B_int := by
      have := sys.hPt; have := sys.hSigmaZSq; have := sys.hAlpha; positivity
    let R : ℝ := Real.sqrt (B_int / sys.Pt) + 1
    have hR : 0 < R := by positivity
    let a : SurrogateIndex sys.M → ℝ := fun i ↦ if i = .reA then R else 0
    let b : SurrogateIndex sys.M → ℝ := fun i ↦ if i = .reA then R + 1 else 1
    have hsub : (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) ⊆
        {ω | surrG1 sys ω thresh < g}ᶜ := by
      intro ω hω hlt
      have hA_in : ω .reA ∈ Set.Ioo R (R + 1) := by simpa [a, b] using hω .reA (Set.mem_univ _)
      have hB_in : ω .reB ∈ Set.Ioo 0 1 := by simpa [a, b] using hω .reB (Set.mem_univ _)
      have hC_in : ω .reC ∈ Set.Ioo 0 1 := by simpa [a, b] using hω .reC (Set.mem_univ _)
      have hCi_in : ω .imC ∈ Set.Ioo 0 1 := by simpa [a, b] using hω .imC (Set.mem_univ _)
      have hD_in : ω .reD ∈ Set.Ioo 0 1 := by simpa [a, b] using hω .reD (Set.mem_univ _)
      simp only [Set.mem_Ioo] at hA_in hB_in hC_in hCi_in hD_in
      have hsig_ge : B_int ≤ sys.Pt * ‖(surrA ω : ℂ) + surrB ω‖ ^ 2 := by
        rw [norm_sq_surrA_add_surrB]
        have hR2 : B_int / sys.Pt ≤ (ω .reA + ω .reB) ^ 2 := by
          have h1 : Real.sqrt (B_int / sys.Pt) ≤ ω .reA + ω .reB := by
            have := Real.sqrt_nonneg (B_int / sys.Pt); dsimp only [R] at hA_in; linarith
          calc B_int / sys.Pt
            _ = (Real.sqrt (B_int / sys.Pt)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ (ω .reA + ω .reB) ^ 2 :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        have hm := mul_le_mul_of_nonneg_left hR2 sys.hPt
        rw [mul_div_cancel₀ B_int hPt.ne'] at hm
        have him : 0 ≤ sys.Pt * (ω .imB) ^ 2 := mul_nonneg sys.hPt (sq_nonneg _)
        linarith
      have hint2 : sys.Pt * ‖surrC ω + (surrD ω : ℂ)‖ ^ 2 * thresh ≤ 5 * sys.Pt * thresh := by
        rw [norm_sq_surrC_add_surrD]
        have h5 : (ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2 ≤ 5 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 sys.hPt) hthresh.le
        linarith
      have hint3 : sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) * thresh ≤
          2 * sys.sigmaZSq * sys.alpha * sys.M * thresh := by
        have hsum_le : (∑ m : Fin sys.M, ‖surrE ω m‖ ^ 2) ≤ ∑ _ : Fin sys.M, (2 : ℝ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hreE : ω (.reE m) ∈ Set.Ioo 0 1 := by
            simpa [a, b] using hω (.reE m) (Set.mem_univ _)
          have himE : ω (.imE m) ∈ Set.Ioo 0 1 := by
            simpa [a, b] using hω (.imE m) (Set.mem_univ _)
          simp only [Set.mem_Ioo] at hreE himE
          rw [norm_sq_surrE]; nlinarith
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg sys.hSigmaZSq sys.hAlpha)) hthresh.le
        linarith
      change surrG1 sys ω thresh < g at hlt
      rw [surrG1_def] at hlt
      dsimp only [B_int] at hsig_ge
      linarith
    have hmeasE : MeasurableSet {ω : SurrogateOmega sys.M | surrG1 sys ω thresh < g} := by
      have hpt : (fun ω ↦ surrG1 sys ω thresh) = fun ω ↦
          sys.Pt * ((ω .reA + ω .reB) ^ 2 + (ω .imB) ^ 2) -
          sys.Pt * ((ω .reC + ω .reD) ^ 2 + (ω .imC) ^ 2) * thresh -
          sys.sigmaZSq * sys.alpha *
            (∑ m : Fin sys.M, (ω (.reE m) ^ 2 + ω (.imE m) ^ 2)) * thresh := by
        ext ω
        rw [surrG1_def, norm_sq_surrA_add_surrB, norm_sq_surrC_add_surrD, sum_norm_sq_surrE]
      change MeasurableSet ((fun ω ↦ surrG1 sys ω thresh) ⁻¹' Set.Iio g)
      rw [hpt]
      exact measurableSet_Iio.preimage (by fun_prop)
    have hpos_compl : 0 < (surrogateMeasure sys v).real {ω | surrG1 sys ω thresh < g}ᶜ :=
      lt_of_lt_of_le
        (measure_pi_Ioo_pos hVar a b fun i ↦ by dsimp only [a, b]; split_ifs <;> linarith)
        (measureReal_mono hsub)
    rw [probReal_compl_eq_one_sub hmeasE] at hpos_compl
    linarith

/-- Joint default-system verification for user 1: `defaultHybridRISSystem` and
`defaultChannelVariances` satisfy all hypotheses of `surrogateOutageProbOne_eq_gilPelaez`. -/
theorem defaultSystem_surrogateOutageProbOne_gilPelaez (r1 : ℝ) :
    let sys := defaultHybridRISSystem
    let v := defaultChannelVariances
    let thresh := rateThresholdToSINR r1
    let g := sys.W0 * thresh
    surrogateOutageProbOne sys v r1 =
      1 / 2 - ∫ w in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (w : ℂ) * (g : ℂ)) * surrG1CF sys v thresh w).im /
          (w * Real.pi) :=
  surrogateOutageProbOne_eq_gilPelaez defaultHybridRISSystem defaultChannelVariances
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (tableIVarB_pos _ _ (by decide) defaultChannelVariances_sigmaSqG1_pos
      defaultChannelVariances_sigmaSqGBS_pos)
    (tableIVarC_pos _ _ (by decide) (by change (0 : ℝ) < 8.5; norm_num)
      defaultChannelVariances_sigmaSqH2_pos defaultChannelVariances_sigmaSqHBS_pos)
    defaultChannelVariances_sigmaSqHBS_pos r1

/-- Joint default-system verification for user 2: `defaultHybridRISSystem` and
`defaultChannelVariances` satisfy all hypotheses of `surrogateOutageProbTwo_eq_gilPelaez`. -/
theorem defaultSystem_surrogateOutageProbTwo_gilPelaez (r2 : ℝ) :
    let sys := defaultHybridRISSystem
    let v := defaultChannelVariances
    let thresh := rateThresholdToSINR r2
    let g := sys.W0 * thresh
    surrogateOutageProbTwo sys v r2 =
      1 / 2 - ∫ w in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * (w : ℂ) * (g : ℂ)) * surrG2CF sys v thresh w).im /
          (w * Real.pi) :=
  surrogateOutageProbTwo_eq_gilPelaez defaultHybridRISSystem defaultChannelVariances
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (tableIVarC_pos _ _ (by decide) (by change (0 : ℝ) < 8.5; norm_num)
      defaultChannelVariances_sigmaSqH2_pos defaultChannelVariances_sigmaSqHBS_pos)
    defaultChannelVariances_sigmaSqHBS_pos r2

/-- Non-vacuity witness on `defaultHybridRISSystem` and `defaultChannelVariances`: for every
`0 < r1`, `surrogateOutageProbOne` lies strictly in `(0, 1)`. -/
theorem defaultSystem_surrogateOutageProbOne_mem_Ioo {r1 : ℝ} (hr1 : 0 < r1) :
    surrogateOutageProbOne defaultHybridRISSystem defaultChannelVariances r1 ∈ Set.Ioo 0 1 :=
  surrogateOutageProbOne_mem_Ioo defaultHybridRISSystem defaultChannelVariances
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (tableIVarA_pos _ _ (by decide) (by change (0 : ℝ) < 8.5; norm_num)
      defaultChannelVariances_sigmaSqH1_pos defaultChannelVariances_sigmaSqHBS_pos)
    (tableIVarB_pos _ _ (by decide) defaultChannelVariances_sigmaSqG1_pos
      defaultChannelVariances_sigmaSqGBS_pos)
    (tableIVarC_pos _ _ (by decide) (by change (0 : ℝ) < 8.5; norm_num)
      defaultChannelVariances_sigmaSqH2_pos defaultChannelVariances_sigmaSqHBS_pos)
    (tableIVarD_pos _ _ (by decide) defaultChannelVariances_sigmaSqG2_pos
      defaultChannelVariances_sigmaSqGBS_pos)
    defaultChannelVariances_sigmaSqHBS_pos hr1

/-- Coupling between the active-RIS power budget `PtRIS`, uniform amplification factor
`uniformActiveAlpha`, surrogate outage probabilities, and the epigraph feasible set `p1Feasible`
of minimax outage optimization. -/
theorem surrogateOutage_max_mem_p1Feasible (sys : HybridRISSystem) (v : ChannelVariances)
    (chPow alphaMax r1 r2 : ℝ) (S : Set ℝ) {PtRIS : ℝ} (hPtRIS : PtRIS ∈ S) :
    let pOut1 : ℝ → ℝ := fun p ↦
      surrogateOutageProbOne
        (sys.withAlpha (uniformActiveAlpha p sys.Pt chPow alphaMax sys.M)) v r1
    let pOut2 : ℝ → ℝ := fun p ↦
      surrogateOutageProbTwo
        (sys.withAlpha (uniformActiveAlpha p sys.Pt chPow alphaMax sys.M)) v r2
    (PtRIS, max (pOut1 PtRIS) (pOut2 PtRIS)) ∈ p1Feasible pOut1 pOut2 S := by
  intro pOut1 pOut2
  rw [mem_p1Feasible_iff]
  exact ⟨hPtRIS, le_rfl⟩

end

end

end Papers.arxiv_2208_03582
