module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter L. Bartlett, Philip M. Long, Olivier
   Bousquet, "The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting
   Towards Wide Minima", arXiv:2210.01513 (v2), https://arxiv.org/abs/2210.01513. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01513.OscillationConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Uniform

/-!
# Quantitative Quadratic Convergence Theorem for Sharpness-Aware Minimization

This module formalizes Subsection 3.5 (`paper.tex:1438-1574`) and Theorem `\label{t:quadratic}`
(`paper.tex:280-344`) of Bartlett, Long, and Bousquet (`arXiv:2210.01513v2`), together with a
counterexample documenting the small-eigenvalue sign bug in the literal convergence time and a
joint non-vacuity witness. Theorems `\label{t:medium}` and `\label{t:simple}` are derived in
`Papers.«arxiv-2210.01513».QuadraticMainTheorems`. All proofs rely only on standard Lean axioms.

## Main declarations

* Oscillation predicate and diagonal pushforward density:
  `Papers.«arxiv-2210.01513».samOscillatesNear`,
  `Papers.«arxiv-2210.01513».samOscillatesNear_of_norm_samGradIter_sub_alt`,
  `Papers.«arxiv-2210.01513».hasPDF_diagCLM_comp`,
  `Papers.«arxiv-2210.01513».pdf_diagCLM_comp_le`.
* Theorem `\label{t:quadratic}` (`paper.tex:280-344, 1438-1574`):
  `Papers.«arxiv-2210.01513».samQuadConvTime`,
  `Papers.«arxiv-2210.01513».sam_quadratic_convergence`,
  `Papers.«arxiv-2210.01513».samQuadConvTimeLiteral`,
  `Papers.«arxiv-2210.01513».t_quadratic_small_lambda_counterexample`.
* Joint non-vacuity witness:
  `Papers.«arxiv-2210.01513».exists_sam_quadratic_witness`.

## Formalization notes

* Theorem `\label{t:quadratic}` (`paper.tex:280-344`): the literal 4-term time formula
  `samQuadConvTimeLiteral` drops the Jacobian factor `(∏_i λ_i)⁻¹` from the pushforward density,
  omits `[·]_+` on `log(2 λ_1 R) + log(1 / Δ)` and `log(R² / q)`, omits the `T_0 + 1` rounding
  term and `R_v = max (λ_1 R) γ_1` floor, and carries the un-repaired constant `6` instead of
  `32 / 3`; for small eigenvalues it becomes strictly negative while `t = 0` fails with high
  probability (`t_quadratic_small_lambda_counterexample`). The repaired formula `samQuadConvTime`
  and `sam_quadratic_convergence` hold for all parameter values satisfying the stated `ε` bounds.
-/

public section

namespace Papers.arxiv_2210_01513

open MeasureTheory
open scoped ENNReal

/-! ### Oscillation Predicate and Linear Density Pushforward -/

section OscillationAndDensity

variable {d : ℕ}

/-- Period-2 oscillation predicate for the quadratic SAM iterates `w_t`: consecutive iterates
`w_t, w_{t+1}` lie within `ε` of opposite poles `±(η ρ λ_1 / (2 - η λ_1)) e_1`. -/
noncomputable def samOscillatesNear [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (t : ℕ) : Prop :=
  let c : ℝ := η * ρ * lam 0 / (2 - η * lam 0)
  (‖samIter (quadLoss lam) η ρ w₀ t - EuclideanSpace.single 0 c‖ ≤ ε ∧
    ‖samIter (quadLoss lam) η ρ w₀ (t + 1) + EuclideanSpace.single 0 c‖ ≤ ε) ∨
  (‖samIter (quadLoss lam) η ρ w₀ t + EuclideanSpace.single 0 c‖ ≤ ε ∧
    ‖samIter (quadLoss lam) η ρ w₀ (t + 1) - EuclideanSpace.single 0 c‖ ≤ ε)

/-- Definitional expansion of `samOscillatesNear`. -/
theorem samOscillatesNear_def [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (t : ℕ) :
    samOscillatesNear lam η ρ w₀ ε t =
      let c : ℝ := η * ρ * lam 0 / (2 - η * lam 0)
      ((‖samIter (quadLoss lam) η ρ w₀ t - EuclideanSpace.single 0 c‖ ≤ ε ∧
        ‖samIter (quadLoss lam) η ρ w₀ (t + 1) + EuclideanSpace.single 0 c‖ ≤ ε) ∨
      (‖samIter (quadLoss lam) η ρ w₀ t + EuclideanSpace.single 0 c‖ ≤ ε ∧
        ‖samIter (quadLoss lam) η ρ w₀ (t + 1) - EuclideanSpace.single 0 c‖ ≤ ε)) := by
  rw [samOscillatesNear]

private lemma samOscillatesNear_mono [NeZero d] {lam : Fin d → ℝ} {η ρ ε₁ ε₂ : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ} (hε : ε₁ ≤ ε₂)
    (h : samOscillatesNear lam η ρ w₀ ε₁ t) :
    samOscillatesNear lam η ρ w₀ ε₂ t := by
  rw [samOscillatesNear_def] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.trans hε, h2.trans hε⟩
  · exact Or.inr ⟨h1.trans hε, h2.trans hε⟩

private lemma euclideanSpace_single_neg [NeZero d] (x : ℝ) :
    EuclideanSpace.single (0 : Fin d) (-x) = -EuclideanSpace.single (0 : Fin d) x := by
  ext i; by_cases h : i = 0 <;> simp [EuclideanSpace.single, h]

/-- Gradient-space closeness at steps `t` and `t + 1` with opposite signs `±s` (`s ∈ {1, -1}`)
and tolerance `λ_d ε` implies `samOscillatesNear lam η ρ w₀ ε t`. -/
theorem samOscillatesNear_of_norm_samGradIter_sub_alt [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d)} {ε s : ℝ} {t : ℕ} (hs : s = 1 ∨ s = -1)
    (ht : ‖samGradIter lam η ρ (diagCLM lam w₀) t -
        EuclideanSpace.single 0 (s * samBeta lam η ρ 0)‖ ≤
      lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε)
    (ht1 : ‖samGradIter lam η ρ (diagCLM lam w₀) (t + 1) -
        EuclideanSpace.single 0 (-s * samBeta lam η ρ 0)‖ ≤
      lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε) :
    samOscillatesNear lam η ρ w₀ ε t := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hlast_pos : 0 < lam last := hlam_pos last
  have h0 := (norm_samIter_sub_single_samBeta_div_le hlam_anti hlam_pos η ρ w₀ t s).trans
    ((div_le_div_of_nonneg_right ht hlast_pos.le).trans_eq (mul_div_cancel_left₀ ε hlast_pos.ne'))
  have h1 := (norm_samIter_sub_single_samBeta_div_le hlam_anti hlam_pos η ρ w₀ (t + 1) (-s)).trans
    ((div_le_div_of_nonneg_right ht1 hlast_pos.le).trans_eq (mul_div_cancel_left₀ ε hlast_pos.ne'))
  have hamp : samBeta lam η ρ 0 / lam 0 = η * ρ * lam 0 / (2 - η * lam 0) :=
    samBeta_div_lam_eq lam η ρ (hlam_pos 0).ne'
  rw [samOscillatesNear_def]
  rcases hs with rfl | rfl
  · refine Or.inl ⟨by simpa [one_mul, hamp] using h0, ?_⟩
    simpa [neg_one_mul, neg_div, hamp, euclideanSpace_single_neg, sub_neg_eq_add] using h1
  · refine Or.inr ⟨?_, by simpa [neg_neg, one_mul, hamp] using h1⟩
    simpa [neg_one_mul, neg_div, hamp, euclideanSpace_single_neg, sub_neg_eq_add] using h0

private noncomputable def diagCLE {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse (diagCLM lam) (diagCLM (fun i ↦ (lam i)⁻¹))
    (fun x ↦ by ext i; simp [inv_mul_cancel_left₀ (hlam i).ne'])
    (fun y ↦ by ext i; simp [mul_inv_cancel_left₀ (hlam i).ne'])

private lemma det_diagCLE {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    LinearMap.det (diagCLE hlam).toLinearMap = ∏ i : Fin d, lam i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (diagCLE hlam).toLinearMap = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (diagCLM lam (EuclideanSpace.single j 1)) i = if i = j then lam i else 0
    rw [diagCLM_single]
    simp only [EuclideanSpace.single, PiLp.single_apply, mul_one]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [hmat, Matrix.det_diagonal]

private lemma map_diagCLE_volume {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    Measure.map (diagCLE hlam) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (∏ i : Fin d, lam i)⁻¹ • volume := by
  have hprod_pos : 0 < ∏ i : Fin d, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hdet := det_diagCLE hlam
  ext s hs
  rw [Measure.map_apply (diagCLE hlam).continuous.measurable hs, smul_apply, smul_eq_mul]
  have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (f := (diagCLE hlam).toLinearMap) (by rw [hdet]; exact hprod_pos.ne') s
  rw [hdet, abs_of_pos (inv_pos.mpr hprod_pos)] at hpre
  exact hpre

private lemma map_diagCLM_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {w₀ : Ω → EuclideanSpace ℝ (Fin d)} [HasPDF w₀ ℙ] {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    Measure.map (fun ω ↦ diagCLM lam (w₀ ω)) ℙ =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i : Fin d, lam i)⁻¹ *
          pdf w₀ ℙ volume ((diagCLE hlam).symm y)) := by
  have hae : AEMeasurable w₀ ℙ := HasPDF.aemeasurable w₀ ℙ volume
  have hmap : Measure.map (fun ω ↦ diagCLM lam (w₀ ω)) ℙ =
      Measure.map (diagCLE hlam) (Measure.map w₀ ℙ) := by
    change Measure.map ((diagCLE hlam) ∘ w₀) ℙ = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (diagCLE hlam).continuous.measurable.aemeasurable hae]
  have hmeas_p : Measurable (pdf w₀ ℙ volume) := measurable_pdf w₀ ℙ volume
  have hmeas_comp : Measurable (fun y ↦ pdf w₀ ℙ volume ((diagCLE hlam).symm y)) :=
    hmeas_p.comp (diagCLE hlam).symm.continuous.measurable
  ext s hs
  rw [hmap, Measure.map_apply (diagCLE hlam).continuous.measurable hs,
    MeasureTheory.map_eq_setLIntegral_pdf w₀ ℙ volume
      ((diagCLE hlam).continuous.measurable hs),
    withDensity_apply _ hs]
  have hrewrite :
      ∫⁻ x in (diagCLE hlam) ⁻¹' s, pdf w₀ ℙ volume x ∂volume =
        ∫⁻ x in (diagCLE hlam) ⁻¹' s,
          (fun y ↦ pdf w₀ ℙ volume ((diagCLE hlam).symm y)) (diagCLE hlam x) ∂volume := by
    refine setLIntegral_congr_fun ((diagCLE hlam).continuous.measurable hs) fun x _ ↦ ?_
    simp
  rw [hrewrite, ← setLIntegral_map hs hmeas_comp (diagCLE hlam).continuous.measurable,
    map_diagCLE_volume hlam, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hmeas_comp]

/-- Linear pushforward of a continuous random vector by an invertible positive diagonal matrix
`diagCLM lam` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_diagCLM_comp {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {w₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF w₀ ℙ) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    HasPDF (fun ω ↦ diagCLM lam (w₀ ω)) ℙ := by
  have := hHasPDF
  have hae : AEMeasurable (fun ω ↦ diagCLM lam (w₀ ω)) ℙ :=
    (diagCLM lam).continuous.measurable.comp_aemeasurable (HasPDF.aemeasurable w₀ ℙ volume)
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (∏ i : Fin d, lam i)⁻¹ *
      pdf w₀ ℙ volume ((diagCLE hlam).symm y)) :=
    measurable_const.mul
      ((measurable_pdf w₀ ℙ volume).comp (diagCLE hlam).symm.continuous.measurable)
  exact hasPDF_of_map_eq_withDensity hae _ hmeas.aemeasurable (map_diagCLM_eq_withDensity hlam)

/-- Density upper bound under diagonal scaling: if `pdf w₀ ≤ A` a.e., then
`pdf (diagCLM lam ∘ w₀) ≤ A / ∏_i λ_i` a.e. -/
theorem pdf_diagCLM_comp_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {w₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF w₀ ℙ) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {A : ℝ}
    (hpdf : ∀ᵐ x ∂volume, pdf w₀ ℙ volume x ≤ ENNReal.ofReal A) :
    ∀ᵐ y ∂volume,
      pdf (fun ω ↦ diagCLM lam (w₀ ω)) ℙ volume y ≤ ENNReal.ofReal (A / ∏ i : Fin d, lam i) := by
  have := hHasPDF
  have hprod_pos : 0 < ∏ i : Fin d, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have : HasPDF (fun ω ↦ diagCLM lam (w₀ ω)) ℙ := hasPDF_diagCLM_comp hHasPDF hlam
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (∏ i : Fin d, lam i)⁻¹ *
      pdf w₀ ℙ volume ((diagCLE hlam).symm y)) :=
    measurable_const.mul
      ((measurable_pdf w₀ ℙ volume).comp (diagCLE hlam).symm.continuous.measurable)
  have hpdf_eq := (pdf.eq_of_map_eq_withDensity' _ hmeas.aemeasurable).mp
    (map_diagCLM_eq_withDensity (w₀ := w₀) (ℙ := ℙ) hlam)
  have hae_comp : ∀ᵐ y ∂volume, pdf w₀ ℙ volume ((diagCLE hlam).symm y) ≤ ENNReal.ofReal A := by
    have hmap_symm :
        Measure.map (diagCLE hlam).symm (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪
          volume := by
      have hdet : LinearMap.det (diagCLE hlam).symm.toLinearMap = (∏ i : Fin d, lam i)⁻¹ := by
        have h1 : (diagCLE hlam).toLinearMap.comp (diagCLE hlam).symm.toLinearMap = LinearMap.id :=
          by ext x; simp
        have h2 := congr_arg LinearMap.det h1
        rw [LinearMap.det_comp, LinearMap.det_id, det_diagCLE hlam] at h2
        exact eq_inv_of_mul_eq_one_right h2
      have hmap : Measure.map (diagCLE hlam).symm (volume : Measure (EuclideanSpace ℝ (Fin d))) =
          ENNReal.ofReal (∏ i : Fin d, lam i) • volume := by
        ext s hs
        rw [Measure.map_apply (diagCLE hlam).symm.continuous.measurable hs, smul_apply, smul_eq_mul]
        have hpre := Measure.addHaar_preimage_linearMap
          (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (f := (diagCLE hlam).symm.toLinearMap) (by rw [hdet]; positivity) s
        rw [hdet, inv_inv, abs_of_pos hprod_pos] at hpre
        exact hpre
      rw [hmap]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact ae_of_ae_map (diagCLE hlam).symm.continuous.measurable.aemeasurable (hmap_symm hpdf)
  filter_upwards [hpdf_eq, hae_comp] with y hy hpy
  rw [hy]
  refine (mul_le_mul_of_nonneg_left hpy zero_le).trans_eq ?_
  by_cases hA : 0 ≤ A
  · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le), inv_mul_eq_div]
  · push Not at hA
    rw [ENNReal.ofReal_of_nonpos hA.le, mul_zero,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hA.le hprod_pos.le)]

end OscillationAndDensity

/-! ### Explicit Convergence Time Bound and Counterexample -/

section QuadraticMainTheorem

variable {d : ℕ}

/-- Repaired explicit convergence time bound for SAM on a diagonal quadratic objective,
accounting for the absorbing-ball hitting time `T_ceil + 1`, the Jacobian density factor
`A_v = A / ∏_i λ_i`, the radius floor `R_v = max (λ_1 R) γ_1`, positive parts `[·]_+`, and the
repaired bad-step coefficient `32 / 3`. -/
noncomputable def samQuadConvTime (d : ℕ) [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ R A q δ ε : ℝ) : ℝ :=
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  let μ := samMu lam hd η
  let R_v := max (lam 0 * R) (samGamma lam η ρ 0)
  let A_v := A / ∏ i : Fin d, lam i
  let b := samBallRadius lam η ρ
  let T_ceil := Nat.ceil (posPart (Real.log (R_v / b)) / (η * lam last))
  let B_invΔ :=
    posPart (Real.log (R_v / b)) *
        Real.log (9 * 6 ^ (d + 3) * R_v ^ 3 /
          ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
      Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
        posPart (Real.log (R_v / b)) * A_v /
          (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last)))
  (T_ceil : ℝ) + 1 +
    (32 / 3 : ℝ) * (lam 0) ^ 5 / (η * (lam last) ^ 6 * μ) * Real.log (4 / (η * lam 0)) +
    (1 / μ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
      posPart (Real.log ((R_v / lam 0) ^ 2 / q))) +
    (2 / μ) * (T_ceil : ℝ) * posPart (Real.log (2 * R_v) + B_invΔ) +
    (6 / (η * lam 0)) * Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε))

/-- Definitional expansion of `samQuadConvTime`. -/
theorem samQuadConvTime_def (d : ℕ) [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ R A q δ ε : ℝ) :
    samQuadConvTime d lam hd η ρ R A q δ ε =
      let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
      let μ := samMu lam hd η
      let R_v := max (lam 0 * R) (samGamma lam η ρ 0)
      let A_v := A / ∏ i : Fin d, lam i
      let b := samBallRadius lam η ρ
      let T_ceil := Nat.ceil (posPart (Real.log (R_v / b)) / (η * lam last))
      let B_invΔ :=
        posPart (Real.log (R_v / b)) *
            Real.log (9 * 6 ^ (d + 3) * R_v ^ 3 /
              ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
          Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
            posPart (Real.log (R_v / b)) * A_v /
              (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last)))
      (T_ceil : ℝ) + 1 +
        (32 / 3 : ℝ) * (lam 0) ^ 5 / (η * (lam last) ^ 6 * μ) * Real.log (4 / (η * lam 0)) +
        (1 / μ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
          posPart (Real.log ((R_v / lam 0) ^ 2 / q))) +
        (2 / μ) * (T_ceil : ℝ) * posPart (Real.log (2 * R_v) + B_invΔ) +
        (6 / (η * lam 0)) * Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε)) := by
  rw [samQuadConvTime]

private lemma norm_diagCLM_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) (w : EuclideanSpace ℝ (Fin d)) :
    ‖diagCLM lam w‖ ≤ lam 0 * ‖w‖ := by
  have hsq : ‖diagCLM lam w‖ ^ 2 ≤ (lam 0 * ‖w‖) ^ 2 := by
    rw [norm_diagCLM_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hlam_pos i).le (hlam_anti (Fin.zero_le i)) 2) (sq_nonneg _)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (hlam_pos 0).le (norm_nonneg w))] at habs

private lemma samBadStepBound_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) :
    let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
    samBadStepBound lam η ρ ≤ (16 / 3 : ℝ) * (lam 0) ^ 5 / (η * (lam last) ^ 6) := by
  intro last
  have hl0 := hlam_pos 0; have hll := hlam_pos last
  have hη0 := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0 0
  have hηl := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0 last
  have h2l : 0 < 2 - η * lam last := by linarith
  have hratio : (2 - η * lam last) / (2 - η * lam 0) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hrew :
      samBadStepBound lam η ρ =
        4 * ((2 - η * lam last) / (2 - η * lam 0)) * ((lam 0) ^ 5 / (η * (lam last) ^ 6)) := by
    rw [samBadStepBound_def]
    change 4 * samBeta lam η ρ 0 * (lam 0) ^ 3 / (η * samBeta lam η ρ last * (lam last) ^ 4) = _
    rw [samBeta_def, samBeta_def]
    field_simp [hη_pos.ne', hρ.ne', hl0.ne', hll.ne', (by linarith : 2 - η * lam 0 ≠ 0), h2l.ne']
  rw [hrew]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (by norm_num)) (by positivity)).trans_eq (by ring)

private lemma eps_bounds_for_grad_conv [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) (hε_pos : 0 < ε)
    (hε_rho : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε < 1 / (4 * ρ * lam 0))
    (hε_beta : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε <
      η * ρ * (lam 0) ^ 2 / 2) :
    let ε_v := lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε
    0 < ε_v ∧ ε_v < η * lam 0 / (2 * samGamma lam η ρ 0) ∧
      ε_v < 2 / samBallRadius lam η ρ ∧ ε_v < samBeta lam η ρ 0 := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hl0 := hlam_pos 0; have hll := hlam_pos last
  have hηl0_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0 0
  have h2_pos : 0 < 2 - η * lam 0 := by linarith
  have hρl0 : 0 < ρ * lam 0 := mul_pos hρ hl0
  refine ⟨mul_pos hll hε_pos, ?_, ?_, ?_⟩
  · have hγ_eq : η * lam 0 / (2 * samGamma lam η ρ 0) = (1 - η * lam 0) / (2 * ρ * lam 0) := by
      rw [samGamma_def]
      field_simp [hη_pos.ne', hρ.ne', hl0.ne', (by linarith : 1 - η * lam 0 ≠ 0)]
    rw [hγ_eq]
    refine hε_rho.trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine hε_rho.trans ?_
    rw [samBallRadius_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hρ hl0]
  · refine hε_beta.trans ?_
    rw [samBeta_def]
    exact div_lt_div_of_pos_left (by positivity) h2_pos (by nlinarith)

/-- Quantitative high-probability convergence of SAM iterates on a diagonal quadratic objective
to the alternating period-2 orbit `±(η ρ λ_1 / (2 - η λ_1)) e_1` (repaired Theorem
`\label{t:quadratic}`). -/
theorem sam_quadratic_convergence {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {w₀ : Ω → EuclideanSpace ℝ (Fin d)} [HasPDF w₀ ℙ]
    {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ R A q δ ε : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hq : 0 < q) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) (hδ : 0 < δ) (hε_pos : 0 < ε)
    (hε_rho : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε < 1 / (4 * ρ * lam 0))
    (hε_beta : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε <
      η * ρ * (lam 0) ^ 2 / 2)
    (hε_one : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε < 1)
    (hpdf : ∀ᵐ x ∂volume, pdf w₀ ℙ volume x ≤ ENNReal.ofReal A)
    (hinit : 1 - δ ≤ (ℙ {ω | ‖w₀ ω‖ ≤ R ∧ q ≤ (w₀ ω 0) ^ 2}).toReal) :
    1 - 2 * δ ≤ (ℙ {ω | ∀ t : ℕ,
      samQuadConvTime d lam hd η ρ R A q δ ε ≤ (t : ℝ) →
        samOscillatesNear lam η ρ (w₀ ω) ε t}).toReal := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  let v₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ diagCLM lam (w₀ ω)
  have hpdf_v₀ : HasPDF v₀ ℙ := hasPDF_diagCLM_comp inferInstance hlam_pos
  have hpdf_v₀_le := pdf_diagCLM_comp_le inferInstance hlam_pos hpdf
  let E : Set Ω := {ω | ‖w₀ ω‖ ≤ R ∧ q ≤ (w₀ ω 0) ^ 2}
  have hae_w₀ : AEMeasurable w₀ ℙ := HasPDF.aemeasurable w₀ ℙ volume
  have hE_nm : NullMeasurableSet E ℙ := by
    have hset : E = w₀ ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (w 0) ^ 2) ⁻¹' Set.Ici q) := by
      ext ω; simp [E, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact hae_w₀.nullMeasurable (measurableSet_closedBall.inter
      (measurableSet_Ici.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).measurable)))
  have hE_ball : ∀ ω ∈ E, ‖v₀ ω‖ ≤ lam 0 * R := fun ω hω ↦
    (norm_diagCLM_le hlam_anti hlam_pos (w₀ ω)).trans
      (mul_le_mul_of_nonneg_left hω.1 (hlam_pos 0).le)
  have hE_compl : (ℙ Eᶜ).toReal ≤ δ := by
    have hsum : (ℙ E).toReal + (ℙ Eᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ℙ _) (measure_ne_top ℙ _),
        measure_add_measure_compl₀ hE_nm, measure_univ, ENNReal.toReal_one]
    linarith
  rcases prob_mem_and_forall_abs_norm_sub_gamma_ge_max (v₀ := v₀) (R := lam 0 * R)
      (A := A / ∏ i : Fin d, lam i) hpdf_v₀ hlam_anti hlam_pos hρ hη_pos hη_lt hδ
      hE_nm hE_ball hE_compl hpdf_v₀_le with
    ⟨T_av, _, _, hΔ_pos, hprob, hlog_invΔ⟩
  set R_v := max (lam 0 * R) (samGamma lam η ρ 0)
  set A_v := A / ∏ i : Fin d, lam i
  set Δ := samAvoidDelta d lam η ρ R_v A_v δ T_av
  set b := samBallRadius lam η ρ
  set μ := samMu lam hd η
  set T_ceil := Nat.ceil (posPart (Real.log (R_v / b)) / (η * lam last))
  set B_invΔ :=
    posPart (Real.log (R_v / b)) *
        Real.log (9 * 6 ^ (d + 3) * R_v ^ 3 /
          ((η * lam last) ^ (d + 3) * (samGamma lam η ρ 0) ^ 3)) / (η * lam last) +
      Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (2 * samGamma lam η ρ 0) ^ (d - 1) *
        posPart (Real.log (R_v / b)) * A_v /
          (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last)))
  have hμ_pos : 0 < μ := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hl0_pos := hlam_pos 0; have hll_pos := hlam_pos last
  have hηl0_pos : 0 < η * lam 0 := mul_pos hη_pos hl0_pos
  have hηl0_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0_pos 0
  have hRv_pos : 0 < R_v := (mul_pos hl0_pos hR).trans_le (le_max_left _ _)
  have hβ_pos : 0 < samBeta lam η ρ 0 := samBeta_pos hlam_anti hρ hη_pos hη_lt hl0_pos
  have hβ_le : samBeta lam η ρ 0 ≤ η * ρ * (lam 0) ^ 2 := by
    rw [samBeta_def]; exact div_le_self (by positivity) (by linarith)
  have hεv := eps_bounds_for_grad_conv hlam_anti hlam_pos hρ hη_pos hη_lt hε_pos hε_rho hε_beta
  set ε_v := lam last * ε
  refine hprob.trans (ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono ?_))
  intro ω ⟨hωE, hωΔ⟩ t ht
  have hv₀_le : ‖v₀ ω‖ ≤ R_v := (hE_ball ω hωE).trans (le_max_left _ _)
  have hv₀_sq : (lam 0) ^ 2 * q ≤ (v₀ ω 0) ^ 2 := by
    change (lam 0) ^ 2 * q ≤ (diagCLM lam (w₀ ω) 0) ^ 2
    rw [diagCLM_apply, mul_pow]
    exact mul_le_mul_of_nonneg_left hωE.2 (sq_nonneg _)
  have hv₀_0 : v₀ ω 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hv₀_sq; linarith [mul_pos (sq_pos_of_pos hl0_pos) hq]
  rcases exists_first_ball_le_ceil_and_ratio_le hlam_anti hlam_pos hρ hη_pos hη_lt hRv_pos hΔ_pos
      hv₀_le hωΔ hv₀_0 with
    ⟨T₀, hT₀_le, hvT₀_ball, _, hvT₀_0, _, hlog_ratio⟩
  have hstep_le : (samVecConvStep lam hd η ρ ε_v (v₀ ω) T₀ : ℝ) ≤
      samQuadConvTime d lam hd η ρ R A q δ ε := by
    rw [samQuadConvTime_def, samVecConvStep_def, samLeadConvStep_def, Nat.cast_add,
      ← samVecConvTime_def]
    dsimp only
    have htime_eq := samVecConvTime_eq lam hd η ρ ε_v (samGradIter lam η ρ (v₀ ω) T₀)
    have htime_nn : 0 ≤ samVecConvTime lam hd η ρ ε_v (samGradIter lam η ρ (v₀ ω) T₀) := by
      rw [htime_eq]
      exact add_nonneg (mul_nonneg (by positivity) (posPart_nonneg _))
        (mul_nonneg (by positivity)
          (Real.log_pos ((one_lt_div hεv.1).mpr (by linarith))).le)
    have hceil_le : (Nat.ceil (samVecConvTime lam hd η ρ ε_v
        (samGradIter lam η ρ (v₀ ω) T₀)) : ℝ) ≤
        samVecConvTime lam hd η ρ ε_v (samGradIter lam η ρ (v₀ ω) T₀) + 1 :=
      (Nat.ceil_lt_add_one htime_nn).le
    rw [htime_eq] at hceil_le
    have hlog4_pos : 0 ≤ Real.log (4 / (η * lam 0)) :=
      Real.log_nonneg ((one_le_div hηl0_pos).mpr (by linarith))
    have hbad_bnd :
        (2 / μ) * (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0))) ≤
          (32 / 3 : ℝ) * (lam 0) ^ 5 / (η * (lam last) ^ 6 * μ) * Real.log (4 / (η * lam 0)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (samBadStepBound_le hlam_anti hlam_pos hρ hη_pos hη_lt) hlog4_pos)
        (by positivity : 0 ≤ 2 / μ)).trans_eq (by ring)
    have hlog_eps_pos :
        0 ≤ Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) := by
      refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
      have hsq : (lam last) ^ 2 * ε ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hεv.1.le hε_one.le 2
        dsimp only [ε_v] at this; rw [mul_pow, one_pow] at this; exact this
      have hge1 : (1 : ℝ) ≤ (1 + η * ρ * (lam 0) ^ 2) ^ 2 :=
        one_le_pow₀ (by linarith [show 0 ≤ η * ρ * (lam 0) ^ 2 by positivity])
      linarith
    have htail_bnd :
        (6 / (η * lam 0)) * Real.log (2 * (1 + samBeta lam η ρ 0) / ε_v) ≤
          (6 / (η * lam 0)) * Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε)) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hεv.1.le))
        (by positivity)
    have hpos_bnd :
        (2 / μ) * posPart (samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) +
            (1 / 2 : ℝ) * Real.log (2 * (1 + samBeta lam η ρ 0) ^ 2 *
              transverseSqSum (samGradIter lam η ρ (v₀ ω) T₀) /
                (ε_v ^ 2 * (samGradIter lam η ρ (v₀ ω) T₀ 0) ^ 2))) ≤
          (32 / 3 : ℝ) * (lam 0) ^ 5 / (η * (lam last) ^ 6 * μ) * Real.log (4 / (η * lam 0)) +
            (1 / μ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
              posPart (Real.log ((R_v / lam 0) ^ 2 / q))) +
            (2 / μ) * (T_ceil : ℝ) * posPart (Real.log (2 * R_v) + B_invΔ) := by
      have hterm2_le :
          (1 / 2 : ℝ) * Real.log (2 * (1 + samBeta lam η ρ 0) ^ 2 *
              transverseSqSum (samGradIter lam η ρ (v₀ ω) T₀) /
                (ε_v ^ 2 * (samGradIter lam η ρ (v₀ ω) T₀ 0) ^ 2)) ≤
            (1 / 2 : ℝ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 /
                ((lam last) ^ 2 * ε ^ 2)) + posPart (Real.log ((R_v / lam 0) ^ 2 / q))) +
              (T_ceil : ℝ) * posPart (Real.log (2 * R_v) + B_invΔ) := by
        rcases eq_or_lt_of_le (transverseSqSum_nonneg (samGradIter lam η ρ (v₀ ω) T₀)) with
            ht0 | ht_pos
        · rw [← ht0, mul_zero, zero_div, Real.log_zero, mul_zero]
          have := posPart_nonneg (Real.log ((R_v / lam 0) ^ 2 / q))
          have := posPart_nonneg (Real.log (2 * R_v) + B_invΔ)
          positivity
        · have hsplit :
              2 * (1 + samBeta lam η ρ 0) ^ 2 *
                  transverseSqSum (samGradIter lam η ρ (v₀ ω) T₀) /
                    (ε_v ^ 2 * (samGradIter lam η ρ (v₀ ω) T₀ 0) ^ 2) =
                (2 * (1 + samBeta lam η ρ 0) ^ 2 / ε_v ^ 2) *
                  (transverseSqSum (samGradIter lam η ρ (v₀ ω) T₀) /
                    (samGradIter lam η ρ (v₀ ω) T₀ 0) ^ 2) := by ring
          have hpos_a : 0 < 2 * (1 + samBeta lam η ρ 0) ^ 2 / ε_v ^ 2 := by positivity
          have hpos_b : 0 < transverseSqSum (samGradIter lam η ρ (v₀ ω) T₀) /
              (samGradIter lam η ρ (v₀ ω) T₀ 0) ^ 2 := div_pos ht_pos (sq_pos_of_ne_zero hvT₀_0)
          rw [hsplit, Real.log_mul hpos_a.ne' hpos_b.ne']
          have hfirst :
              Real.log (2 * (1 + samBeta lam η ρ 0) ^ 2 / ε_v ^ 2) ≤
                Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) := by
            refine Real.log_le_log hpos_a ?_
            rw [show ε_v ^ 2 = (lam last) ^ 2 * ε ^ 2 by dsimp only [ε_v]; ring]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h1 : (1 + samBeta lam η ρ 0) ^ 2 ≤ (1 + η * ρ * (lam 0) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith [sq_nonneg (1 + samBeta lam η ρ 0)]
          have hlog_2R : Real.log (2 * R_v / Δ) ≤ posPart (Real.log (2 * R_v) + B_invΔ) := by
            have h1 : Real.log (2 * R_v / Δ) = Real.log (2 * R_v) + Real.log (1 / Δ) := by
              rw [show 2 * R_v / Δ = (2 * R_v) * (1 / Δ) by ring,
                Real.log_mul (by positivity) (by positivity)]
            exact (h1.le.trans (add_le_add le_rfl hlog_invΔ)).trans (le_posPart _)
          have hlog_q : Real.log (R_v ^ 2 / (v₀ ω 0) ^ 2) ≤
              posPart (Real.log ((R_v / lam 0) ^ 2 / q)) := by
            have hdiv : R_v ^ 2 / (v₀ ω 0) ^ 2 ≤ (R_v / lam 0) ^ 2 / q := by
              rw [show (R_v / lam 0) ^ 2 / q = R_v ^ 2 / ((lam 0) ^ 2 * q) by ring]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hv₀_sq
            exact (Real.log_le_log (div_pos (sq_pos_of_pos hRv_pos) (sq_pos_of_ne_zero hv₀_0))
              hdiv).trans (le_posPart _)
          have h2 := hlog_ratio.trans (add_le_add
            (mul_le_mul_of_nonneg_left hlog_2R (by positivity)) hlog_q)
          linarith
      rw [posPart_def]
      refine (mul_le_mul_of_nonneg_left (max_le (add_le_add le_rfl hterm2_le) ?_)
        (by positivity : 0 ≤ 2 / μ)).trans ?_
      · have hbad_nn : 0 ≤ samBadStepBound lam η ρ * Real.log (4 / (η * lam 0)) := by
          rw [samBadStepBound_def]
          have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt hl0_pos
          have hbl := samBeta_pos hlam_anti hρ hη_pos hη_lt hll_pos
          positivity
        have := posPart_nonneg (Real.log ((R_v / lam 0) ^ 2 / q))
        have := posPart_nonneg (Real.log (2 * R_v) + B_invΔ)
        positivity
      · linarith [show (2 / μ) * ((1 / 2 : ℝ) *
            (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
              posPart (Real.log ((R_v / lam 0) ^ 2 / q))) +
            (T_ceil : ℝ) * posPart (Real.log (2 * R_v) + B_invΔ)) =
          (1 / μ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
            posPart (Real.log ((R_v / lam 0) ^ 2 / q))) +
          (2 / μ) * (T_ceil : ℝ) * posPart (Real.log (2 * R_v) + B_invΔ) by ring]
    have hT₀_cast : (T₀ : ℝ) ≤ (T_ceil : ℝ) := Nat.cast_le.mpr hT₀_le
    rw [htime_eq]
    linarith
  have ht_step : samVecConvStep lam hd η ρ ε_v (v₀ ω) T₀ ≤ t :=
    Nat.cast_le.mp (hstep_le.trans ht)
  have hT₀_le_t : T₀ ≤ t :=
    (by rw [samVecConvStep_def, samLeadConvStep_def]; exact Nat.le_add_right T₀ _ :
      T₀ ≤ samVecConvStep lam hd η ρ ε_v (v₀ ω) T₀).trans ht_step
  have hv_t := norm_samGradIter_sub_alt_T₀_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hvT₀_ball hvT₀_0 hεv.1 hεv.2.1 hεv.2.2.1 hεv.2.2.2 hε_one ht_step
  have hv_t1 := norm_samGradIter_sub_alt_T₀_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hvT₀_ball hvT₀_0 hεv.1 hεv.2.1 hεv.2.2.1 hεv.2.2.2 hε_one (ht_step.trans (Nat.le_succ t))
  set s := (-1 : ℝ) ^ (t - T₀) * samLeadSign (samGradIter lam η ρ (v₀ ω) T₀)
  have hs_pm : s = 1 ∨ s = -1 := by
    have hst : samLeadSign (samGradIter lam η ρ (v₀ ω) T₀) = 1 ∨
        samLeadSign (samGradIter lam η ρ (v₀ ω) T₀) = -1 := by
      rw [samLeadSign_def]
      rcases lt_or_gt_of_ne hvT₀_0 with h | h
      · exact Or.inr (Real.sign_of_neg h)
      · exact Or.inl (Real.sign_of_pos h)
    rcases neg_one_pow_eq_or ℝ (t - T₀) with hp | hp <;> rcases hst with hq | hq <;>
      simp [s, hp, hq]
  have hv_t1' : ‖samGradIter lam η ρ (v₀ ω) (t + 1) -
      EuclideanSpace.single 0 (-s * samBeta lam η ρ 0)‖ ≤ lam last * ε := by
    have hexp : (-1 : ℝ) ^ (t + 1 - T₀) * samLeadSign (samGradIter lam η ρ (v₀ ω) T₀) = -s := by
      dsimp only [s]; rw [show t + 1 - T₀ = (t - T₀) + 1 by omega, pow_succ]; ring
    rwa [hexp] at hv_t1
  exact samOscillatesNear_of_norm_samGradIter_sub_alt hlam_anti hlam_pos hs_pm hv_t hv_t1'

/-- Literal 4-term convergence-time expression from `paper.tex:305-336` (without the density
Jacobian factor, without positive parts on the inner logs, and without the `T_0 + 1` term). -/
noncomputable def samQuadConvTimeLiteral (d : ℕ) [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ R A q δ ε : ℝ) : ℝ :=
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  let μ := samMu lam hd η
  6 * (lam 0) ^ 5 / (η * (lam last) ^ 6 * μ) * Real.log (4 / (η * lam 0)) +
    (1 / μ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
      Real.log (R ^ 2 / q)) +
    2 * posPart (Real.log (R / (η * ρ * lam 0))) / (η * lam last * μ) *
      (Real.log (2 * lam 0 * R) +
        posPart (Real.log (R / (η * ρ * lam 0))) *
          Real.log (9 * 6 ^ (d + 3) * R ^ 3 /
            ((η * lam last) ^ (d + 3) * (η * ρ * lam 0) ^ 3)) / (η * lam last) +
        Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (4 * η * ρ * (lam 0) ^ 2) ^ (d - 1) *
          posPart (Real.log (R / (η * ρ * lam 0))) * A /
            (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last)))) +
    (6 / (η * lam 0)) * Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε))

/-- Definitional expansion of `samQuadConvTimeLiteral`. -/
theorem samQuadConvTimeLiteral_def (d : ℕ) [NeZero d] (lam : Fin d → ℝ) (hd : 2 ≤ d)
    (η ρ R A q δ ε : ℝ) :
    samQuadConvTimeLiteral d lam hd η ρ R A q δ ε =
      let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
      let μ := samMu lam hd η
      6 * (lam 0) ^ 5 / (η * (lam last) ^ 6 * μ) * Real.log (4 / (η * lam 0)) +
        (1 / μ) * (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) +
          Real.log (R ^ 2 / q)) +
        2 * posPart (Real.log (R / (η * ρ * lam 0))) / (η * lam last * μ) *
          (Real.log (2 * lam 0 * R) +
            posPart (Real.log (R / (η * ρ * lam 0))) *
              Real.log (9 * 6 ^ (d + 3) * R ^ 3 /
                ((η * lam last) ^ (d + 3) * (η * ρ * lam 0) ^ 3)) / (η * lam last) +
            Real.log (4 * Real.pi ^ ((d : ℝ) / 2) * (4 * η * ρ * (lam 0) ^ 2) ^ (d - 1) *
              posPart (Real.log (R / (η * ρ * lam 0))) * A /
                (Real.Gamma ((d : ℝ) / 2) * δ * (η * lam last)))) +
        (6 / (η * lam 0)) * Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε)) := by
  rw [samQuadConvTimeLiteral]

private lemma volume_closedBall_fin2 (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma uniform_closedBall_fin2_init_prob {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hsmall : 4 * a / (Real.pi * R) ≤ 1 / 4) :
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    let ℙ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.cond volume B
    IsProbabilityMeasure ℙ ∧ HasPDF (id : EuclideanSpace ℝ (Fin 2) → _) ℙ ∧
      (∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤
        ENNReal.ofReal (1 / (Real.pi * R ^ 2))) ∧
      3 / 4 ≤ (ℙ {w | ‖w‖ ≤ R ∧ a ^ 2 ≤ (w 0) ^ 2}).toReal := by
  intro B ℙ
  have hvol_B : volume B = ENNReal.ofReal (Real.pi * R ^ 2) := volume_closedBall_fin2 0 hR.le
  have hpiR : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hR)
  have hvol_ne0 : volume B ≠ 0 := hvol_B ▸ (ENNReal.ofReal_pos.mpr hpiR).ne'
  have hvol_top : volume B ≠ ⊤ := hvol_B ▸ ENNReal.ofReal_ne_top
  have hunif : MeasureTheory.pdf.IsUniform (id : EuclideanSpace ℝ (Fin 2) → _) B ℙ volume :=
    MeasureTheory.pdf.IsUniform.cond
  have hprob : IsProbabilityMeasure ℙ := hunif.isProbabilityMeasure hvol_ne0 hvol_top
  have hpdf_inst : HasPDF (id : EuclideanSpace ℝ (Fin 2) → _) ℙ := hunif.hasPDF hvol_top
  have hpdf_le : ∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤
      ENNReal.ofReal (1 / (Real.pi * R ^ 2)) := by
    filter_upwards [hunif.pdf_eq measurableSet_closedBall] with x hx
    rw [hx]; change B.indicator ((volume B)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) x ≤ _
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hvol_B,
        ← ENNReal.ofReal_inv_of_pos hpiR, one_div]
    · rw [Set.indicator_of_notMem hxB]; exact zero_le
  refine ⟨hprob, hpdf_inst, hpdf_le, ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | ‖w‖ ≤ R ∧ a ^ 2 ≤ (w 0) ^ 2}
  have hS_meas : MeasurableSet S :=
    (show S = B ∩ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2) ⁻¹' Set.Ici (a ^ 2) by
      ext w; simp [S, B, Metric.mem_closedBall, dist_zero_right]) ▸
    measurableSet_closedBall.inter
      (measurableSet_Ici.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).measurable))
  let Box : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc (-a) a, Set.Icc (-R) R]
  have hbox_meas : MeasurableSet Box :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  have hbox_vol : volume Box = ENNReal.ofReal (4 * a * R) := by
    dsimp only [Box]
    rw [volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hsub : B ∩ Sᶜ ⊆ WithLp.ofLp ⁻¹' Box := by
    intro w ⟨hwB, hwSc⟩
    simp only [B, Metric.mem_closedBall, dist_zero_right] at hwB
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hwSc
    have hw0_abs : |w 0| ≤ a := by
      have := sq_le_sq.mp (hwSc hwB).le; rwa [abs_of_pos ha] at this
    have hw1_abs : |w 1| ≤ R := by
      have hsq : (w 1) ^ 2 ≤ R ^ 2 := by
        have hsum : (w 0) ^ 2 + (w 1) ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [pow_le_pow_left₀ (norm_nonneg w) hwB 2]
      have := sq_le_sq.mp hsq; rwa [abs_of_pos hR] at this
    intro i _; fin_cases i
    · simpa [abs_le] using hw0_abs
    · simpa [abs_le] using hw1_abs
  have hvol_compl : volume (B ∩ Sᶜ) ≤ ENNReal.ofReal (4 * a * R) :=
    (measure_mono hsub).trans_eq
      (((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hbox_meas.nullMeasurableSet).trans
        hbox_vol)
  have hP_compl : (ℙ Sᶜ).toReal ≤ 1 / 4 := by
    have hpre := hunif.measure_preimage hS_meas.compl
    rw [Set.preimage_id] at hpre
    have hle : ℙ Sᶜ ≤ ENNReal.ofReal (4 * a / (Real.pi * R)) := by
      rw [hpre, hvol_B]
      refine (ENNReal.div_le_div_right hvol_compl _).trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos hpiR]
      congr 1; field_simp [Real.pi_pos.ne', hR.ne']
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      ((ENNReal.toReal_ofReal (by positivity)).le.trans hsmall)
  have hsum : (ℙ S).toReal + (ℙ Sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top ℙ _) (measure_ne_top ℙ _),
      measure_add_measure_compl hS_meas, measure_univ, ENNReal.toReal_one]
  linarith

/-- Counterexample showing that the literal 4-term convergence time `samQuadConvTimeLiteral`
from `paper.tex:305-336` becomes strictly negative for small eigenvalues under all standing and
local hypotheses of Theorem `\label{t:quadratic}`, so `t = 0` satisfies the literal threshold
while oscillating near `±(η ρ λ_1 / (2 - η λ_1)) e_1` fails with probability exceeding `2 δ`. -/
theorem t_quadratic_small_lambda_counterexample :
    ∃ (lam : Fin 2 → ℝ) (η ρ R A q δ ε : ℝ) (ℙ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ℙ ∧
        HasPDF (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ℙ ∧
        Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧
        0 < ρ ∧ 0 < R ∧ η * ρ * lam 0 < R ∧ 0 < A ∧ 0 < q ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < δ ∧ 0 < ε ∧
        ε < Real.sqrt (η * lam 0 / 2) ∧ ε < 1 / (2 * ρ * lam 0) ∧
        ε < η * ρ * (lam 0) ^ 2 / 2 ∧
        (∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal A) ∧
        1 - δ ≤ (ℙ {w | ‖w‖ ≤ R ∧ q ≤ (w 0) ^ 2}).toReal ∧
        samQuadConvTimeLiteral 2 lam (le_refl 2) η ρ R A q δ ε < 0 ∧
        (ℙ {w | ∀ t : ℕ, samQuadConvTimeLiteral 2 lam (le_refl 2) η ρ R A q δ ε ≤ (t : ℝ) →
          samOscillatesNear lam η ρ w ε t}).toReal < 1 - 2 * δ := by
  let s : ℝ := Real.exp (-2000)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_lt_one : s < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let lam : Fin 2 → ℝ := ![2 * s, s]
  let η : ℝ := 1 / (8 * s); let ρ : ℝ := 1; let R : ℝ := 1; let A : ℝ := 1 / Real.pi
  let q : ℝ := (1 / 100 : ℝ) ^ 2; let δ : ℝ := 1 / 4; let ε : ℝ := s / 8
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let ℙ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.cond volume B
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hball := uniform_closedBall_fin2_init_prob (R := 1) (a := 1 / 100) one_pos (by norm_num)
    (by rw [mul_one, div_le_iff₀ Real.pi_pos]; linarith)
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢; linarith
  have hpos : ∀ i, 0 < lam i := fun i ↦ by
    fin_cases i; · exact mul_pos two_pos hs_pos
    · exact hs_pos
  have hηl0 : η * lam 0 = 1 / 4 := by simp [lam, η]; field_simp [hs_pos.ne']; ring
  have hηl1 : η * lam 1 = 1 / 8 := by simp [lam, η]; field_simp [hs_pos.ne']
  have hμ : samMu lam (le_refl 2) η = 1 / 8 := by
    rw [samMu_def]
    change min (η * lam 1) ((lam 0 / lam 1) ^ 2 - 1) = 1 / 8
    rw [hηl1, show lam 0 / lam 1 = 2 by simp [lam]; field_simp [hs_pos.ne']]
    norm_num
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog4_gt : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
  have hT_neg : samQuadConvTimeLiteral 2 lam (le_refl 2) η ρ R A q δ ε < 0 := by
    rw [samQuadConvTimeLiteral_def]
    change 6 * (lam 0) ^ 5 / (η * (lam 1) ^ 6 * samMu lam (le_refl 2) η) *
          Real.log (4 / (η * lam 0)) +
        (1 / samMu lam (le_refl 2) η) *
          (Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam 1) ^ 2 * ε ^ 2)) +
            Real.log (R ^ 2 / q)) +
        2 * posPart (Real.log (R / (η * ρ * lam 0))) /
            (η * lam 1 * samMu lam (le_refl 2) η) *
          (Real.log (2 * lam 0 * R) +
            posPart (Real.log (R / (η * ρ * lam 0))) *
              Real.log (9 * 6 ^ (2 + 3) * R ^ 3 /
                ((η * lam 1) ^ (2 + 3) * (η * ρ * lam 0) ^ 3)) / (η * lam 1) +
            Real.log (4 * Real.pi ^ ((2 : ℝ) / 2) * (4 * η * ρ * (lam 0) ^ 2) ^ (2 - 1) *
              posPart (Real.log (R / (η * ρ * lam 0))) * A /
                (Real.Gamma ((2 : ℝ) / 2) * δ * (η * lam 1)))) +
        (6 / (η * lam 0)) * Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam 1 * ε)) < 0
    have hfac1 : 6 * (lam 0) ^ 5 / (η * (lam 1) ^ 6 * samMu lam (le_refl 2) η) = 12288 := by
      rw [hμ]; simp [lam, η]; field_simp [hs_pos.ne']; ring
    have hlog16 : Real.log (4 / (η * lam 0)) ≤ 4 := by
      rw [hηl0, show (4 : ℝ) / (1 / 4) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
    have ht1 : 6 * (lam 0) ^ 5 / (η * (lam 1) ^ 6 * samMu lam (le_refl 2) η) *
        Real.log (4 / (η * lam 0)) ≤ 49152 := by rw [hfac1]; linarith
    have hηρl0sq : η * ρ * (lam 0) ^ 2 = s / 2 := by
      simp [lam, η, ρ]; field_simp [hs_pos.ne']; ring
    have hlog_t2a : Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam 1) ^ 2 * ε ^ 2)) ≤
        8010 := by
      have harg_pos : 0 < 4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam 1) ^ 2 * ε ^ 2) := by
        rw [hηρl0sq, show lam 1 = s from rfl]; positivity
      have harg_le : 4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam 1) ^ 2 * ε ^ 2) ≤
          (2 : ℝ) ^ 10 * Real.exp 8000 := by
        rw [hηρl0sq, show lam 1 = s from rfl]
        have hs4 : s ^ 4 = (Real.exp 8000)⁻¹ := by
          dsimp only [s]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
        have hrew : 4 * (1 + s / 2) ^ 2 / (s ^ 2 * ε ^ 2) =
            256 * (1 + s / 2) ^ 2 * Real.exp 8000 := by
          dsimp only [ε]; rw [show s ^ 2 * (s / 8) ^ 2 = s ^ 4 / 64 by ring, hs4]
          field_simp [(Real.exp_pos 8000).ne']; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      calc
        Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam 1) ^ 2 * ε ^ 2))
            ≤ Real.log ((2 : ℝ) ^ 10 * Real.exp 8000) := Real.log_le_log harg_pos harg_le
        _ = 10 * Real.log 2 + 8000 := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
                Nat.cast_ofNat, Real.log_exp]
        _ ≤ 8010 := by linarith
    have hlog_t2b : Real.log (R ^ 2 / q) ≤ 14 := by
      calc
        Real.log (R ^ 2 / q) ≤ Real.log ((2 : ℝ) ^ 14) :=
          Real.log_le_log (by positivity) (by dsimp only [R, q]; norm_num)
        _ = 14 * Real.log 2 := by rw [Real.log_pow, Nat.cast_ofNat]
        _ ≤ 14 := by linarith
    have hlog_t4 : Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam 1 * ε)) ≤ 4005 := by
      have harg_pos : 0 < 2 * (1 + η * ρ * (lam 0) ^ 2) / (lam 1 * ε) := by
        rw [hηρl0sq, show lam 1 = s from rfl]; positivity
      have harg_le : 2 * (1 + η * ρ * (lam 0) ^ 2) / (lam 1 * ε) ≤
          (2 : ℝ) ^ 5 * Real.exp 4000 := by
        rw [hηρl0sq, show lam 1 = s from rfl]
        have hs2 : s ^ 2 = (Real.exp 4000)⁻¹ := by
          dsimp only [s]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
        have hrew : 2 * (1 + s / 2) / (s * ε) = 16 * (1 + s / 2) * Real.exp 4000 := by
          dsimp only [ε]; rw [show s * (s / 8) = s ^ 2 / 8 by ring, hs2]
          field_simp [(Real.exp_pos 4000).ne']; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      calc
        Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam 1 * ε))
            ≤ Real.log ((2 : ℝ) ^ 5 * Real.exp 4000) := Real.log_le_log harg_pos harg_le
        _ = 5 * Real.log 2 + 4000 := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
                Nat.cast_ofNat, Real.log_exp]
        _ ≤ 4005 := by linarith
    have hpos4 : posPart (Real.log (R / (η * ρ * lam 0))) = Real.log 4 := by
      have harg : R / (η * ρ * lam 0) = 4 := by
        rw [show η * ρ * lam 0 = η * lam 0 by dsimp only [ρ]; ring, hηl0]; dsimp only [R]; norm_num
      rw [harg, posPart_of_nonneg (by linarith)]
    have hsub3a : Real.log (2 * lam 0 * R) ≤ -1998 := by
      rw [show 2 * lam 0 * R = 4 * Real.exp (-2000) by simp [lam, R, s]; ring,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; linarith
    have hsub3b :
        posPart (Real.log (R / (η * ρ * lam 0))) *
            Real.log (9 * 6 ^ (2 + 3) * R ^ 3 /
              ((η * lam 1) ^ (2 + 3) * (η * ρ * lam 0) ^ 3)) / (η * lam 1) ≤ 608 := by
      rw [hpos4, hηl1, show η * ρ * lam 0 = 1 / 4 by dsimp only [ρ]; linarith]
      have harg_le : 9 * 6 ^ (2 + 3) * R ^ 3 / ((1 / 8 : ℝ) ^ (2 + 3) * (1 / 4 : ℝ) ^ 3) ≤
          (2 : ℝ) ^ 38 := by dsimp only [R]; norm_num
      have hlog_le : Real.log (9 * 6 ^ (2 + 3) * R ^ 3 /
          ((1 / 8 : ℝ) ^ (2 + 3) * (1 / 4 : ℝ) ^ 3)) ≤ 38 := by
        calc
          Real.log _ ≤ Real.log ((2 : ℝ) ^ 38) :=
            Real.log_le_log (by dsimp only [R]; positivity) harg_le
          _ = 38 * Real.log 2 := by rw [Real.log_pow, Nat.cast_ofNat]
          _ ≤ 38 := by linarith
      have hlog_nn : 0 ≤ Real.log (9 * 6 ^ (2 + 3) * R ^ 3 /
          ((1 / 8 : ℝ) ^ (2 + 3) * (1 / 4 : ℝ) ^ 3)) :=
        Real.log_nonneg (by dsimp only [R]; norm_num)
      nlinarith
    have hsub3c :
        Real.log (4 * Real.pi ^ ((2 : ℝ) / 2) * (4 * η * ρ * (lam 0) ^ 2) ^ (2 - 1) *
          posPart (Real.log (R / (η * ρ * lam 0))) * A /
            (Real.Gamma ((2 : ℝ) / 2) * δ * (η * lam 1))) ≤ -1991 := by
      rw [hpos4, hηl1, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_one,
        show (2 - 1 : ℕ) = 1 by rfl, pow_one, show 4 * η * ρ * (lam 0) ^ 2 = 2 * s by linarith]
      have hsimp :
          4 * Real.pi * (2 * s) * Real.log 4 * A / (1 * δ * (1 / 8 : ℝ)) =
            256 * Real.log 4 * Real.exp (-2000) := by
        dsimp only [A, δ, s]; field_simp [Real.pi_pos.ne']; ring
      rw [hsimp]
      have harg_le : 256 * Real.log 4 * Real.exp (-2000) ≤ (2 : ℝ) ^ 9 * Real.exp (-2000) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      calc
        Real.log (256 * Real.log 4 * Real.exp (-2000))
            ≤ Real.log ((2 : ℝ) ^ 9 * Real.exp (-2000)) :=
              Real.log_le_log (by positivity) harg_le
        _ = 9 * Real.log 2 + (-2000) := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
                Nat.cast_ofNat, Real.log_exp]
        _ ≤ -1991 := by linarith
    have hinner3 :
        Real.log (2 * lam 0 * R) +
          posPart (Real.log (R / (η * ρ * lam 0))) *
            Real.log (9 * 6 ^ (2 + 3) * R ^ 3 /
              ((η * lam 1) ^ (2 + 3) * (η * ρ * lam 0) ^ 3)) / (η * lam 1) +
          Real.log (4 * Real.pi ^ ((2 : ℝ) / 2) * (4 * η * ρ * (lam 0) ^ 2) ^ (2 - 1) *
            posPart (Real.log (R / (η * ρ * lam 0))) * A /
              (Real.Gamma ((2 : ℝ) / 2) * δ * (η * lam 1))) ≤ -3381 := by linarith
    have hfac3 :
        2 * posPart (Real.log (R / (η * ρ * lam 0))) /
            (η * lam 1 * samMu lam (le_refl 2) η) = 128 * Real.log 4 := by
      rw [hpos4, hηl1, hμ]; ring
    have ht3 :
        2 * posPart (Real.log (R / (η * ρ * lam 0))) /
            (η * lam 1 * samMu lam (le_refl 2) η) *
          (Real.log (2 * lam 0 * R) +
            posPart (Real.log (R / (η * ρ * lam 0))) *
              Real.log (9 * 6 ^ (2 + 3) * R ^ 3 /
                ((η * lam 1) ^ (2 + 3) * (η * ρ * lam 0) ^ 3)) / (η * lam 1) +
            Real.log (4 * Real.pi ^ ((2 : ℝ) / 2) * (4 * η * ρ * (lam 0) ^ 2) ^ (2 - 1) *
              posPart (Real.log (R / (η * ρ * lam 0))) * A /
                (Real.Gamma ((2 : ℝ) / 2) * δ * (η * lam 1)))) < -432000 := by
      rw [hfac3]; nlinarith
    rw [hμ, hηl0] at *
    linarith
  have hprob_lt :
      (ℙ {w | ∀ t : ℕ, samQuadConvTimeLiteral 2 lam (le_refl 2) η ρ R A q δ ε ≤ (t : ℝ) →
        samOscillatesNear lam η ρ w ε t}).toReal < 1 - 2 * δ := by
    let c : ℝ := η * ρ * lam 0 / (2 - η * lam 0)
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (EuclideanSpace.single (0 : Fin 2) c) ε ∪
        Metric.closedBall (-EuclideanSpace.single (0 : Fin 2) c) ε
    have hsub :
        {w | ∀ t : ℕ, samQuadConvTimeLiteral 2 lam (le_refl 2) η ρ R A q δ ε ≤ (t : ℝ) →
          samOscillatesNear lam η ρ w ε t} ⊆ U := by
      intro w hw
      have h0 := hw 0 (by exact_mod_cast hT_neg.le)
      rw [samOscillatesNear_def] at h0
      simp only [samIter_zero] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (by simpa [Metric.mem_closedBall, dist_eq_norm] using h1)
      · exact Or.inr (by simpa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using h1)
    have hvol_B : volume B = ENNReal.ofReal Real.pi := by simp [B]
    have hunif : MeasureTheory.pdf.IsUniform (id : EuclideanSpace ℝ (Fin 2) → _) B ℙ volume :=
      MeasureTheory.pdf.IsUniform.cond
    have hU_meas : MeasurableSet U := measurableSet_closedBall.union measurableSet_closedBall
    have hvol_U : volume U ≤ ENNReal.ofReal (2 * Real.pi * ε ^ 2) := by
      refine (measure_union_le _ _).trans_eq ?_
      rw [volume_closedBall_fin2 _ (by positivity), volume_closedBall_fin2 _ (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hP_le : ℙ U ≤ ENNReal.ofReal (2 * ε ^ 2) := by
      have hpre := hunif.measure_preimage hU_meas
      rw [Set.preimage_id, hvol_B] at hpre
      rw [hpre]
      have hBU : volume (B ∩ U) ≤ ENNReal.ofReal (2 * Real.pi * ε ^ 2) :=
        (measure_mono Set.inter_subset_right).trans hvol_U
      refine (ENNReal.div_le_div_right hBU _).trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos Real.pi_pos]
      congr 1; field_simp [Real.pi_pos.ne']
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hP_le)
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    have hε_le : ε ≤ 1 / 8 := by dsimp only [ε]; linarith
    have hε_sq : ε ^ 2 ≤ 1 / 64 :=
      (pow_le_pow_left₀ (by dsimp only [ε]; positivity) hε_le 2).trans_eq (by norm_num)
    exact hle.trans_lt ((mul_le_mul_of_nonneg_left hε_sq zero_le_two).trans_lt
      (by dsimp only [δ]; norm_num))
  have hpdf_A : ∀ᵐ x ∂volume,
      pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal A := by
    simpa [A] using hball.2.2.1
  have hinit_q : 1 - δ ≤ (ℙ {w | ‖w‖ ≤ R ∧ q ≤ (w 0) ^ 2}).toReal := by
    dsimp only [R, q, δ]; linarith [hball.2.2.2]
  refine ⟨lam, η, ρ, R, A, q, δ, ε, ℙ, hball.1, hball.2.1, hanti, by simp [lam]; linarith, hpos,
    one_pos, one_pos, by dsimp only [ρ, R]; linarith, by dsimp only [A]; positivity,
    by dsimp only [q]; positivity, by dsimp only [η]; positivity, ?_, by norm_num,
    by dsimp only [ε]; positivity, ?_, ?_, ?_, hpdf_A, hinit_q, hT_neg, hprob_lt⟩
  · simp [lam, η]; field_simp [hs_pos.ne']; norm_num
  · rw [hηl0, Real.lt_sqrt (by dsimp only [ε]; positivity)]; dsimp only [ε]; nlinarith
  · rw [show lam 0 = 2 * s from rfl, lt_div_iff₀ (by dsimp only [ρ]; positivity)]
    dsimp only [ρ, ε]; nlinarith
  · rw [show η * ρ * (lam 0) ^ 2 / 2 = s / 4 by simp [lam, η, ρ]; field_simp [hs_pos.ne']; ring]
    dsimp only [ε]; linarith

end QuadraticMainTheorem

/-! ### Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `d = 2` witness simultaneously satisfying all hypotheses of
`sam_quadratic_convergence`, `sam_quadratic_medium`, and `sam_quadratic_almost_sure`
(including `η ρ λ_1 < R`). -/
theorem exists_sam_quadratic_witness :
    ∃ (lam : Fin 2 → ℝ) (η ρ R A q δ ε : ℝ) (ℙ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure ℙ ∧
        HasPDF (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ℙ ∧
        Antitone lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧
        0 < ρ ∧ 0 < R ∧ η * ρ * lam 0 < R ∧ 0 < A ∧ 0 < q ∧ 0 < η ∧
        η < 1 / (2 * lam 0) ∧ 0 < δ ∧ 0 < ε ∧
        lam 1 * ε < 1 / (4 * ρ * lam 0) ∧
        lam 1 * ε < η * ρ * (lam 0) ^ 2 / 2 ∧
        lam 1 * ε < 1 ∧
        (∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal A) ∧
        1 - δ ≤ (ℙ {w | ‖w‖ ≤ R ∧ q ≤ (w 0) ^ 2}).toReal := by
  let lam : Fin 2 → ℝ := ![2, 1]
  let η : ℝ := 1 / 8; let ρ : ℝ := 1; let R : ℝ := 2; let A : ℝ := 1 / (4 * Real.pi)
  let q : ℝ := (1 / 100 : ℝ) ^ 2; let δ : ℝ := 1 / 4; let ε : ℝ := 1 / 100
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  let ℙ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.cond volume B
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hball := uniform_closedBall_fin2_init_prob (R := 2) (a := 1 / 100) (by norm_num)
    (by norm_num) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hpos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hpdf_A : ∀ᵐ x ∂volume,
      pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal A := by
    have hA : 1 / (Real.pi * (2 : ℝ) ^ 2) = A := by dsimp only [A]; ring
    simpa [hA] using hball.2.2.1
  have hinit_q : 1 - δ ≤ (ℙ {w | ‖w‖ ≤ R ∧ q ≤ (w 0) ^ 2}).toReal := by
    dsimp only [R, q, δ]; linarith [hball.2.2.2]
  refine ⟨lam, η, ρ, R, A, q, δ, ε, ℙ, hball.1, hball.2.1, hanti, by simp [lam], hpos,
    one_pos, by norm_num, by simp [lam, η, ρ, R]; norm_num, by dsimp only [A]; positivity,
    by dsimp only [q]; positivity, by norm_num, by simp [lam, η]; norm_num, by norm_num,
    by norm_num, by simp [lam, ρ, ε]; norm_num, by simp [lam, η, ρ, ε]; norm_num,
    by simp [lam, ε]; norm_num, hpdf_A, hinit_q⟩

end NonVacuityWitness

end Papers.arxiv_2210_01513
