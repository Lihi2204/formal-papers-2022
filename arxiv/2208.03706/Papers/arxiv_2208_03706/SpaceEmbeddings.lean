module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.BasicProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Embeddings, Identifications, and Derivative Estimates for $F(p, p-2, s)$ and $N_{p, s}$

Space inclusions, triviality regimes, Bloch and $\mathrm{BMOA}$ identifications, $H^\infty$
embeddings, and Cauchy–Tonelli second-derivative bounds from $F(q, q-2, s)$ into $N_{q, s}$ under
standard Lean axioms for Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of
Möbius invariant function spaces"* (`arXiv:2208.03706v2`).

## Main declarations
- **$F(p, p-2, s)$ embeddings and identifications**:
  `memBlochSpace_of_memFSpace`, `blochSeminorm_le_mul_fSpaceSeminorm`, `memFSpace_mono`,
  `fSpaceSeminorm_mono_le`, `memFSpace_iff_exists_const_of_add_le_one`,
  `fSpaceSeminorm_le_of_one_lt`, `memFSpace_iff_memBlochSpace_of_one_lt`,
  `lintegral_norm_deriv_sq_mul_one_sub_sq_eq_tsum`, `memFSpace_two_one_iff_satisfiesBMOABound`,
  `fSpaceEnergy_two_one_le_of_memDiskHInfty`, `fSpaceSeminorm_two_one_le_diskHInftyNorm`,
  `memFSpace_of_memDiskHInfty`.
- **$N_{p, s}$ structural properties and second-derivative bounds**:
  `memNSpace_iff_isSCarlesonMeasure_nSpaceMeasure`, `memDiskGrowthSpace_two_of_memNSpace`,
  `memNSpace_mono`, `memNSpace_iff_eq_zero_of_two_mul_add_le_one`,
  `not_memNSpace_const_one_of_two_mul_add_le_one`, `memNSpace_iff_memBlochTypeThree_of_one_lt`,
  `nSpaceEnergy_deriv_deriv_le`, `memNSpace_deriv_deriv_of_memFSpace`,
  `nSpaceEnergy_mul_deriv_le`, `memNSpace_mul_deriv_of_memFSpace`.

## Source correspondence
`main.tex`, Sections 1–2 and 4 (lines 95–106, 216–220, 670–680,
718–735).

## Formalization notes
In `main.tex` (`arXiv:2208.03706v2`, Section 4, p. 16, line 675),
the text remarks that for $0 < p < \infty$ and $0 < s < \infty$ with $2p + s \le 1$, the space
$N_{p, s}$ contains only constant functions. Because the defining integral of $N_{p, s}$ weights
$|A(z)|^p$ directly (rather than $|A'(z)|^p$), nonzero constant functions diverge; $N_{p, s}$
contains only the identically zero function on $\mathbb{D}$
(`memNSpace_iff_eq_zero_of_two_mul_add_le_one`, with nonzero constant counterexample
`not_memNSpace_const_one_of_two_mul_add_le_one`).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. $F(p, p-2, s)$ Embeddings, Triviality, Bloch, $\mathrm{BMOA}$, and $H^\infty$ -/

section FSpaceEmbeddings

private lemma one_sub_norm_sq_pos_emb {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

private lemma diskArea_ae_mem_ball_emb : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

/-- Explicit Bloch seminorm bound for $f \in F(p, p-2, s)$ (`0 < p`, `0 < s`). -/
theorem blochSeminorm_le_const_mul_fSpaceSeminorm {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    {f : ℂ → ℂ} (hf : MemFSpace p s f) :
    blochSeminorm f ≤
      (((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) * (3 : ℝ) ^ |p - 2| * (4 / 3 : ℝ) ^ s) ^ (1 / p) *
        fSpaceSeminorm p s f := by
  have hd : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (hf.1.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hfin : weightedMobiusEnergy 1 p s (deriv f) < ⊤ :=
    (weightedMobiusEnergy_one_deriv p s f).trans_lt hf.2
  have hbd := (memDiskGrowthSpace_of_weightedMobiusEnergy_lt_top 1 hp hs hd hfin).2
  simpa only [blochSeminorm_eq_diskGrowthNorm_one_deriv, one_mul, weightedMobiusEnergy_one_deriv,
    fSpaceSeminorm_def] using hbd

/-- Every function in $F(p, p-2, s)$ (`0 < p`, `0 < s`) belongs to the Bloch space $\mathcal{B}$. -/
theorem memBlochSpace_of_memFSpace {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {f : ℂ → ℂ}
    (hf : MemFSpace p s f) : MemBlochSpace f := by
  have hd : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (hf.1.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hfin : weightedMobiusEnergy 1 p s (deriv f) < ⊤ :=
    (weightedMobiusEnergy_one_deriv p s f).trans_lt hf.2
  exact memBlochSpace_iff_memDiskGrowthSpace_one_deriv.mpr
    ⟨hf.1, (memDiskGrowthSpace_of_weightedMobiusEnergy_lt_top 1 hp hs hd hfin).1⟩

/-- Dot-notation alias for `memBlochSpace_of_memFSpace`. -/
theorem MemFSpace.memBlochSpace {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {f : ℂ → ℂ}
    (hf : MemFSpace p s f) : MemBlochSpace f :=
  memBlochSpace_of_memFSpace hp hs hf

/-- Bounded seminorm embedding of $F(p, p-2, s)$ into the Bloch space $\mathcal{B}$ for `0 < p` and
`0 < s`. -/
theorem blochSeminorm_le_mul_fSpaceSeminorm {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∃ C > 0, ∀ f : ℂ → ℂ, MemFSpace p s f →
      blochSeminorm f ≤ C * fSpaceSeminorm p s f :=
  ⟨(((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) * (3 : ℝ) ^ |p - 2| * (4 / 3 : ℝ) ^ s) ^ (1 / p),
    by positivity, fun _ hf ↦ blochSeminorm_le_const_mul_fSpaceSeminorm hp hs hf⟩

/-- Monotonicity of $F(p, p-2, s)$ spaces: if `0 < p₁ ≤ p₂` and `0 < s₁ ≤ s₂`, then
$F(p_1, p_1 - 2, s_1) \subseteq F(p_2, p_2 - 2, s_2)$. -/
theorem memFSpace_mono {p₁ p₂ s₁ s₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) {f : ℂ → ℂ} (hf : MemFSpace p₁ s₁ f) :
    MemFSpace p₂ s₂ f := by
  have hB : MemBlochSpace f := memBlochSpace_of_memFSpace hp₁ hs₁ hf
  have hM_nn : 0 ≤ blochSeminorm f := ENNReal.toReal_nonneg
  have hmono := weightedMobiusEnergy_mono_le 1 hp₁ hp₁₂ hs₁₂ hM_nn
    (fun z hz ↦ by simpa only [Real.rpow_one] using hB.one_sub_norm_sq_mul_norm_deriv_le hz)
  rw [weightedMobiusEnergy_one_deriv, weightedMobiusEnergy_one_deriv] at hmono
  exact ⟨hf.1, hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- Quantitative seminorm bound for the inclusion
$F(p_1, p_1 - 2, s_1) \hookrightarrow F(p_2, p_2 - 2, s_2)$ (`0 < p₁ ≤ p₂`, `0 < s₁ ≤ s₂`), with
constant depending only on `(p₁, p₂, s₁)`. -/
theorem fSpaceSeminorm_mono_le {p₁ p₂ s₁ s₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    ∃ C > 0, ∀ f : ℂ → ℂ, MemFSpace p₁ s₁ f →
      fSpaceSeminorm p₂ s₂ f ≤ C * fSpaceSeminorm p₁ s₁ f := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  set K : ℝ :=
    (((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) * (3 : ℝ) ^ |p₁ - 2| * (4 / 3 : ℝ) ^ s₁) ^ (1 / p₁)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ ((p₂ - p₁) / p₂), Real.rpow_pos_of_pos hK _, fun f hf ↦ ?_⟩
  have hB : MemBlochSpace f := memBlochSpace_of_memFSpace hp₁ hs₁ hf
  have hM_nn : 0 ≤ blochSeminorm f := ENNReal.toReal_nonneg
  have hM_le : blochSeminorm f ≤ K * fSpaceSeminorm p₁ s₁ f :=
    blochSeminorm_le_const_mul_fSpaceSeminorm hp₁ hs₁ hf
  have hmono := weightedMobiusEnergy_mono_le 1 hp₁ hp₁₂ hs₁₂ hM_nn
    (fun z hz ↦ by simpa only [Real.rpow_one] using hB.one_sub_norm_sq_mul_norm_deriv_le hz)
  rw [weightedMobiusEnergy_one_deriv, weightedMobiusEnergy_one_deriv] at hmono
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne) hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hM_nn _)] at hreal
  set S₁ : ℝ := fSpaceSeminorm p₁ s₁ f
  have hS₁_nn : 0 ≤ S₁ := fSpaceSeminorm_nonneg p₁ s₁ f
  have hE₁ : (fSpaceEnergy p₁ s₁ f).toReal = S₁ ^ p₁ := by
    dsimp [S₁]; rw [fSpaceSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp₁.ne', Real.rpow_one]
  have hprod_le : (fSpaceEnergy p₂ s₂ f).toReal ≤ K ^ (p₂ - p₁) * S₁ ^ p₂ := by
    calc (fSpaceEnergy p₂ s₂ f).toReal
        ≤ blochSeminorm f ^ (p₂ - p₁) * S₁ ^ p₁ := hE₁ ▸ hreal
      _ ≤ (K * S₁) ^ (p₂ - p₁) * S₁ ^ p₁ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hM_nn hM_le (sub_nonneg.mpr hp₁₂)) (Real.rpow_nonneg hS₁_nn p₁)
      _ = K ^ (p₂ - p₁) * (S₁ ^ (p₂ - p₁) * S₁ ^ p₁) := by
          rw [Real.mul_rpow hK.le hS₁_nn, mul_assoc]
      _ = K ^ (p₂ - p₁) * S₁ ^ p₂ := by
          rcases eq_or_lt_of_le hS₁_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow hp₁.ne', Real.zero_rpow hp₂.ne', mul_zero, mul_zero]
          · rw [← Real.rpow_add hpos, sub_add_cancel]
  calc fSpaceSeminorm p₂ s₂ f
      = (fSpaceEnergy p₂ s₂ f).toReal ^ (1 / p₂) := fSpaceSeminorm_def p₂ s₂ f
    _ ≤ (K ^ (p₂ - p₁) * S₁ ^ p₂) ^ (1 / p₂) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hprod_le (by positivity)
    _ = K ^ ((p₂ - p₁) / p₂) * S₁ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hS₁_nn _),
          ← Real.rpow_mul hK.le, mul_one_div, ← Real.rpow_mul hS₁_nn,
          mul_one_div_cancel hp₂.ne', Real.rpow_one]

/-- Triviality of $F(p, p-2, s)$ when `0 < p` and `p + s ≤ 1`: the space consists precisely of
functions holomorphic and constant on $\mathbb{D}$. -/
theorem memFSpace_iff_exists_const_of_add_le_one {p s : ℝ} (hp : 0 < p) (hps : p + s ≤ 1)
    {f : ℂ → ℂ} :
    MemFSpace p s f ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1,
      f z = c := by
  constructor
  · intro hf
    have hderiv0 : ∀ b ∈ ball (0 : ℂ) 1, deriv f b = 0 := fun b hb ↦ by
      let g : ℂ → ℂ := f ∘ Complex.mobiusInvolution b
      have hg_mem : MemFSpace p s g := hf.comp_aut (isDiskAutomorphism_mobiusInvolution hb)
      have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
        (hg_mem.1.analyticOnNhd isOpen_ball).deriv.differentiableOn
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hfin0 : ∫⁻ w, ENNReal.ofReal
          (‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea < ⊤ := by
        refine lt_of_le_of_lt ?_ hg_mem.2
        have hcongr : ∫⁻ w, ENNReal.ofReal
              (‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea =
            ∫⁻ w, ENNReal.ofReal (‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2) *
              (1 - ‖Complex.mobiusInvolution 0 w‖ ^ 2) ^ s) ∂Complex.diskArea := by
          refine lintegral_congr_ae (diskArea_ae_mem_ball_emb.mono fun w hw ↦ ?_)
          dsimp only
          rw [Complex.mobiusInvolution_zero_left, norm_neg,
            Real.rpow_add (one_sub_norm_sq_pos_emb hw) (p - 2) s, ← mul_assoc]
        rw [hcongr, fSpaceEnergy_def]
        exact le_biSup (fun a ↦ ∫⁻ w, ENNReal.ofReal
          (‖deriv g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2) *
            (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea) h0
      have hdg0 : deriv g 0 = 0 :=
        eq_zero_of_lintegral_norm_rpow_mul_one_sub_sq_lt_top (by linarith) hp hdg hfin0
      have hchain : deriv g 0 = deriv f b * -(1 - (‖b‖ : ℂ) ^ 2) := by
        have h1 : DifferentiableAt ℂ f (Complex.mobiusInvolution b 0) := by
          rw [Complex.mobiusInvolution_zero_right]
          exact hf.1.differentiableAt (isOpen_ball.mem_nhds hb)
        have h2 : DifferentiableAt ℂ (Complex.mobiusInvolution b) 0 :=
          (Complex.differentiableOn_mobiusInvolution
            (mem_ball_zero_iff.mp hb)).differentiableAt (isOpen_ball.mem_nhds h0)
        simpa only [g, Complex.mobiusInvolution_zero_right, Complex.deriv_mobiusInvolution_zero]
          using deriv_comp (0 : ℂ) h1 h2
      have hne : -(1 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by
        rw [neg_ne_zero, show (1 : ℂ) - (‖b‖ : ℂ) ^ 2 = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos_emb hb).ne'
      exact (mul_eq_zero.mp (hchain ▸ hdg0)).resolve_right hne
    refine ⟨hf.1, f 0, fun z hz ↦ ?_⟩
    exact (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hf.1
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        have hd0 : HasDerivAt f 0 w :=
          hderiv0 w hw ▸ (hf.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
        simpa using hd0.hasFDerivAt.fderiv)
      hz (mem_ball_self zero_lt_one)
  · rintro ⟨_, c, hc⟩
    exact (memFSpace_const hp s c).congr_ball fun z hz ↦ (hc z hz).symm

/-- Energy bound `fSpaceEnergy p s f ≤ ENNReal.ofReal (blochSeminorm f ^ p * (s - 1)⁻¹)` for
`0 < p`, `1 < s`, and $f \in \mathcal{B}$. -/
theorem fSpaceEnergy_le_of_one_lt {p s : ℝ} (hp : 0 < p) (hs : 1 < s) {f : ℂ → ℂ}
    (hf : MemBlochSpace f) :
    fSpaceEnergy p s f ≤ ENNReal.ofReal (blochSeminorm f ^ p * (s - 1)⁻¹) := by
  have hM_nn : 0 ≤ blochSeminorm f := ENNReal.toReal_nonneg
  rw [← weightedMobiusEnergy_one_deriv]
  exact weightedMobiusEnergy_le_of_one_lt 1 hp hs hM_nn
    fun z hz ↦ by simpa only [Real.rpow_one] using hf.one_sub_norm_sq_mul_norm_deriv_le hz

/-- Quantitative seminorm bound `fSpaceSeminorm p s f ≤ (s - 1) ^ (-(1 / p)) * blochSeminorm f`
for `0 < p`, `1 < s`, and $f \in \mathcal{B}$. -/
theorem fSpaceSeminorm_le_of_one_lt {p s : ℝ} (hp : 0 < p) (hs : 1 < s) {f : ℂ → ℂ}
    (hf : MemBlochSpace f) :
    fSpaceSeminorm p s f ≤ (s - 1) ^ (-(1 / p)) * blochSeminorm f := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hM : 0 ≤ blochSeminorm f := ENNReal.toReal_nonneg
  have hle := fSpaceEnergy_le_of_one_lt hp hs hf
  have hreal : (fSpaceEnergy p s f).toReal ≤ blochSeminorm f ^ p * (s - 1)⁻¹ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hM p) (inv_nonneg.mpr hs1.le)))
  calc fSpaceSeminorm p s f
      = (fSpaceEnergy p s f).toReal ^ (1 / p) := fSpaceSeminorm_def p s f
    _ ≤ (blochSeminorm f ^ p * (s - 1)⁻¹) ^ (1 / p) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)
    _ = (s - 1) ^ (-(1 / p)) * blochSeminorm f := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM p) (inv_nonneg.mpr hs1.le),
          ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one,
          Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le, mul_comm]

/-- Identification $F(p, p-2, s) = \mathcal{B}$ for all `0 < p` and `1 < s`. -/
theorem memFSpace_iff_memBlochSpace_of_one_lt {p s : ℝ} (hp : 0 < p) (hs : 1 < s) {f : ℂ → ℂ} :
    MemFSpace p s f ↔ MemBlochSpace f :=
  ⟨memBlochSpace_of_memFSpace hp (zero_lt_one.trans hs),
    fun hf ↦ ⟨hf.1, (fSpaceEnergy_le_of_one_lt hp hs hf).trans_lt ENNReal.ofReal_lt_top⟩⟩

private lemma summable_taylor_sq_mul_pow {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * n)) := by
  let R : ℝ := (ρ + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_lt1 : R < 1 := by dsimp [R]; linarith
  have hρR : ρ / R < 1 := (div_lt_one hR_pos).mpr (by dsimp [R]; linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hh.continuousOn.mono (closedBall_subset_ball hR_lt1))
  have hdiff : DiffContOnCl ℂ h (ball (0 : ℂ) R) :=
    (hh.mono (closedBall_subset_ball hR_lt1)).diffContOnCl_ball subset_rfl
  have hgeom : Summable (fun n : ℕ ↦ M ^ 2 * ((ρ / R) ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (sq_nonneg _)
      (by nlinarith [div_nonneg hρ0 hR_pos.le])).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _)) fun n ↦ ?_
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff
    fun w hw ↦ hM w (sphere_subset_closedBall hw)
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcoeff : ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ≤ M / R ^ n := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right hcauchy hfac_pos.le).trans_eq
      (by field_simp [hfac_pos.ne'])
  calc ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * n)
      ≤ (M / R ^ n) ^ 2 * ρ ^ (2 * n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcoeff 2) (pow_nonneg hρ0 _)
    _ = M ^ 2 * ((ρ / R) ^ 2) ^ n := by
        rw [div_pow M (R ^ n) 2, div_pow ρ R 2, div_pow (ρ ^ 2) (R ^ 2) n,
          ← pow_mul R n 2, ← pow_mul R 2 n, ← pow_mul ρ 2 n, mul_comm n 2]; ring

private lemma circleAverage_norm_sq_eq_radialL2MeanSq (h : ℂ → ℂ) (ρ : ℝ) :
    Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 ρ = Complex.radialL2MeanSq h ρ := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 ρ,
    Complex.radialL2MeanSq_def]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [fourier_apply])

private lemma norm_sq_taylor_deriv_eq (g : ℂ → ℂ) (n : ℕ) :
    ‖iteratedDeriv n (deriv g) 0 / (n.factorial : ℂ)‖ ^ 2 =
      (n + 1 : ℝ) ^ 2 * ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 := by
  have hsucc : iteratedDeriv n (deriv g) 0 = iteratedDeriv (n + 1) g 0 :=
    (congrFun (iteratedDeriv_succ' (n := n) (f := g)) 0).symm
  have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℂ)) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hdiv : iteratedDeriv n (deriv g) 0 / (n.factorial : ℂ) =
      (n + 1 : ℂ) * (iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)) := by
    rw [hsucc, hfac]; field_simp [hne]
  rw [hdiv, norm_mul, mul_pow]
  have hnorm : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    simpa using Complex.norm_natCast (n + 1)
  rw [hnorm]

/-- Exact Taylor series Parseval formula for the Littlewood–Paley / $\mathrm{BMOA}$ area integral
$\int_{\mathbb{D}} \|g'(w)\|^2 (1 - \|w\|^2)\,dm(w)$ of any holomorphic function $g$ on
$\mathbb{D}$. -/
theorem lintegral_norm_deriv_sq_mul_one_sub_sq_eq_tsum {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∫⁻ w, ENNReal.ofReal (‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2)) ∂Complex.diskArea =
      ∑' n : ℕ, ENNReal.ofReal
        (((n + 1 : ℝ) / (n + 2 : ℝ)) *
          ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) := by
  have hh : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn
  let c : ℕ → ℝ := fun n ↦ ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2
  have hc_nn : ∀ n, 0 ≤ c n := fun _ ↦ sq_nonneg _
  have hpolar := setLIntegral_ball_diskArea_eq_lintegral_circleAverage le_rfl
    (F := fun w : ℂ ↦ ‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2))
    ((hh.continuousOn.norm.pow 2).mul (continuousOn_const.sub (continuous_norm.pow 2).continuousOn))
    (fun w hw ↦ mul_nonneg (sq_nonneg _) (one_sub_norm_sq_pos_emb hw).le)
  rw [Measure.restrict_eq_self_of_ae_mem diskArea_ae_mem_ball_emb] at hpolar
  rw [hpolar]
  have hrad_eq : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * ρ *
          Real.circleAverage (fun w : ℂ ↦ ‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2)) 0 ρ) =
        ∑' n : ℕ, ENNReal.ofReal
          (((n + 1 : ℝ) ^ 2 * c n) * (2 * ρ * (1 - ρ ^ 2) * ρ ^ (2 * n))) := fun ρ hρ ↦ by
    have hca : Real.circleAverage (fun w : ℂ ↦ ‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2)) 0 ρ =
        (1 - ρ ^ 2) * Complex.radialL2MeanSq (deriv g) ρ := by
      rw [← circleAverage_norm_sq_eq_radialL2MeanSq, Real.circleAverage_def, Real.circleAverage_def,
        smul_eq_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_circleMap_zero, abs_of_pos hρ.1]; ring
    have hsum := summable_taylor_sq_mul_pow hh hρ.1.le hρ.2
    have h1ρ : 0 ≤ 2 * ρ * (1 - ρ ^ 2) :=
      mul_nonneg (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2])
    rw [hca, ← mul_assoc, Complex.radialL2MeanSq_eq_tsum_taylor hh hρ.1.le hρ.2,
      ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg h1ρ (mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)))
        (hsum.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    congr 1; rw [norm_sq_taylor_deriv_eq g n]; dsimp [c]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hrad_eq,
    lintegral_tsum fun n : ℕ ↦ (by fun_prop : Measurable fun ρ : ℝ ↦
      ENNReal.ofReal (((n + 1 : ℝ) ^ 2 * c n) * (2 * ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)))).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  let P : ℝ → ℝ := fun ρ ↦ 2 * ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)
  have hP_cont : ContinuousOn (fun ρ : ℝ ↦ ((n + 1 : ℝ) ^ 2 * c n) * P ρ) (Icc (0 : ℝ) 1) := by
    dsimp [P]; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hP_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hc_nn n))
          (mul_nonneg (mul_nonneg (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2]))
            (pow_nonneg hρ.1.le _))),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  congr 1
  let Q : ℝ → ℝ := fun x ↦ x ^ (2 * n + 2) / (n + 1 : ℝ) - x ^ (2 * n + 4) / (n + 2 : ℝ)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  have hdQ : ∀ ρ ∈ uIcc (0 : ℝ) 1, HasDerivAt Q (P ρ) ρ := fun ρ _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * n + 2) / (n + 1 : ℝ))
        (((2 * n + 2 : ℕ) : ℝ) * ρ ^ (2 * n + 1) / (n + 1 : ℝ)) ρ :=
      (hasDerivAt_pow (2 * n + 2) ρ).div_const (n + 1 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * n + 4) / (n + 2 : ℝ))
        (((2 * n + 4 : ℕ) : ℝ) * ρ ^ (2 * n + 3) / (n + 2 : ℝ)) ρ :=
      (hasDerivAt_pow (2 * n + 4) ρ).div_const (n + 2 : ℝ)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [P]; push_cast
    have h1 : (2 * (n : ℝ) + 2) * ρ ^ (2 * n + 1) / ((n : ℝ) + 1) = 2 * ρ ^ (2 * n + 1) := by
      field_simp [hn1]
    have h2 : (2 * (n : ℝ) + 4) * ρ ^ (2 * n + 3) / ((n : ℝ) + 2) = 2 * ρ ^ (2 * n + 3) := by
      field_simp [hn2]; ring
    rw [h1, h2]; ring
  have hP_int : IntervalIntegrable P volume 0 1 := (by dsimp [P]; fun_prop : Continuous P)
    |>.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ hP_int]
  have hfrac : (1 : ℝ) / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) =
      1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
    rw [div_sub_div _ _ hn1 hn2]; congr 1; ring
  have hmul : (n + 1 : ℝ) ^ 2 * (1 / ((n + 1 : ℝ) * (n + 2 : ℝ))) =
      (n + 1 : ℝ) / (n + 2 : ℝ) := by
    rw [mul_one_div, sq, mul_div_mul_left _ _ hn1]
  simp only [Q, one_pow, zero_pow (by omega : 2 * n + 2 ≠ 0),
    zero_pow (by omega : 2 * n + 4 ≠ 0), zero_div, sub_zero]
  rw [hfrac]; dsimp [c]
  linear_combination ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * hmul

private lemma lintegral_fSpaceEnergy_two_one_term_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ (2 : ℝ) * (1 - ‖z‖ ^ 2) ^ ((2 : ℝ) - 2) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ (1 : ℝ)) ∂Complex.diskArea =
      ∫⁻ w, ENNReal.ofReal
        (‖deriv (fun u ↦ f (Complex.mobiusInvolution a u) - f a) w‖ ^ 2 * (1 - ‖w‖ ^ 2))
        ∂Complex.diskArea := by
  have hφ : IsDiskAutomorphism (Complex.mobiusInvolution a) :=
    isDiskAutomorphism_mobiusInvolution ha
  rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]; congr 1
  have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun w hw ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hw)) measurableSet_ball hφ.injOn
    (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ (2 : ℝ) * (1 - ‖z‖ ^ 2) ^ ((2 : ℝ) - 2) *
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ (1 : ℝ)))
  rw [hφ.bijOn.image_eq] at hcov; rw [hcov]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have hchain : deriv (fun u ↦ f (Complex.mobiusInvolution a u) - f a) w =
      deriv f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w := by
    rw [deriv_sub_const]
    exact deriv_comp w (hf.differentiableAt (isOpen_ball.mem_nhds (hφ.mapsTo hw)))
      (hφ.1.differentiableAt (isOpen_ball.mem_nhds hw))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hw).le,
    sub_self, Real.rpow_zero, mul_one, Real.rpow_one, Real.rpow_two, hchain, norm_mul, mul_pow]
  congr 1; ring

/-- Exact equivalence $F(2, 0, 1) = \mathrm{BMOA}$ on the open unit disc $\mathbb{D}$. -/
theorem memFSpace_two_one_iff_satisfiesBMOABound {f : ℂ → ℂ} :
    MemFSpace 2 1 f ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ Complex.SatisfiesBMOABound f := by
  constructor
  · rintro ⟨hf, hfin⟩
    set M : ℝ := (fSpaceEnergy 2 1 f).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hM_eq : ENNReal.ofReal M = fSpaceEnergy 2 1 f := ENNReal.ofReal_toReal hfin.ne
    refine ⟨hf, hf, √(2 * M), Real.sqrt_nonneg _, fun a ha r hr ↦ ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    let g : ℂ → ℂ := fun u ↦ f (Complex.mobiusInvolution a u) - f a
    have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (hf.comp (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
        (Complex.mapsTo_mobiusInvolution_ball ha)).sub (differentiableOn_const _)
    have hg0 : g 0 = 0 := by simp [g]
    have hsum_r := summable_taylor_sq_mul_pow hg hr.1 hr.2
    have hrad_shift : Complex.radialL2MeanSq g r =
        ∑' n : ℕ, ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 *
          r ^ (2 * (n + 1)) := by
      rw [Complex.radialL2MeanSq_eq_tsum_taylor hg hr.1 hr.2, hsum_r.tsum_eq_zero_add]
      simp [hg0]
    have hhalf_le : ENNReal.ofReal ((1 / 2 : ℝ) * Complex.radialL2MeanSq g r) ≤
        ENNReal.ofReal M := by
      have hsum_shift := (summable_nat_add_iff 1).mpr hsum_r
      rw [hrad_shift, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
          positivity [hr.1]) (hsum_shift.mul_left _)]
      have hterm_le : ∀ n : ℕ,
          ENNReal.ofReal ((1 / 2 : ℝ) *
              (‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * r ^ (2 * (n + 1)))) ≤
            ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) *
              ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) := fun n ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_le1 : r ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hr.1 hr.2.le
        have hfrac : (1 / 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
          rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
        calc (1 / 2 : ℝ) *
              (‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * r ^ (2 * (n + 1)))
            ≤ (1 / 2 : ℝ) * (‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hr_le1 (sq_nonneg _)) (by positivity)
          _ ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) *
              ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      refine (tsum_le_tsum hterm_le).trans ?_
      rw [← lintegral_norm_deriv_sq_mul_one_sub_sq_eq_tsum hg,
        ← lintegral_fSpaceEnergy_two_one_term_eq hf ha, hM_eq, fSpaceEnergy_def]
      exact le_biSup (fun b ↦ ∫⁻ z, ENNReal.ofReal
        (‖deriv f z‖ ^ (2 : ℝ) * (1 - ‖z‖ ^ 2) ^ ((2 : ℝ) - 2) *
          (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ (1 : ℝ)) ∂Complex.diskArea) ha
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hhalf_le
    linarith
  · rintro ⟨hf, _, C, hC, hbound⟩
    refine ⟨hf, lt_of_le_of_lt (b := ENNReal.ofReal (C ^ 2)) ?_ ENNReal.ofReal_lt_top⟩
    rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
    let g : ℂ → ℂ := fun u ↦ f (Complex.mobiusInvolution a u) - f a
    have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (hf.comp (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
        (Complex.mapsTo_mobiusInvolution_ball ha)).sub (differentiableOn_const _)
    have hbdd : BddAbove (range fun r : Ico (0 : ℝ) 1 ↦ Complex.radialL2MeanSq g r.1) :=
      ⟨C ^ 2, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hbound a ha r hr⟩
    have hsum := (Complex.bddAbove_radialL2MeanSq_iff_summable_taylor hg).mp hbdd
    have hsum_shift : Summable (fun n : ℕ ↦
        ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
      (summable_nat_add_iff 1).mpr hsum
    have htsum_le : (∑' n : ℕ,
        ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) ≤ C ^ 2 := by
      have h1 : (∑' k : ℕ, ‖iteratedDeriv k g 0 / (k.factorial : ℂ)‖ ^ 2) =
          Complex.hardyTwoNorm g ^ 2 := by
        rw [Complex.hardyTwoNorm_eq_sqrt_tsum_taylor hg hsum, ← Real.rpow_natCast,
          ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]; norm_num
      have h2 : Complex.hardyTwoNorm g ^ 2 ≤ C ^ 2 := by
        rw [Complex.hardyTwoNorm_sq]; exact ciSup_le fun ⟨r, hr⟩ ↦ hbound a ha r hr
      rw [hsum.tsum_eq_zero_add] at h1
      linarith [sq_nonneg ‖iteratedDeriv 0 g 0 / ((0 : ℕ).factorial : ℂ)‖]
    rw [lintegral_fSpaceEnergy_two_one_term_eq hf ha,
      lintegral_norm_deriv_sq_mul_one_sub_sq_eq_tsum hg]
    calc ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) *
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2)
        ≤ ∑' n : ℕ, ENNReal.ofReal
            (‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
          tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal
            (mul_le_of_le_one_left (sq_nonneg _)
              ((div_le_one (by positivity)).mpr (by linarith)))
      _ = ENNReal.ofReal (∑' n : ℕ,
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_shift).symm
      _ ≤ ENNReal.ofReal (C ^ 2) := ENNReal.ofReal_le_ofReal htsum_le

/-- Sharp quantitative bound `fSpaceEnergy 2 1 f ≤ ENNReal.ofReal (diskHInftyNorm f ^ 2)` for every
bounded holomorphic function $f \in H^\infty(\mathbb{D})$. -/
theorem fSpaceEnergy_two_one_le_of_memDiskHInfty {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    fSpaceEnergy 2 1 f ≤ ENNReal.ofReal (diskHInftyNorm f ^ 2) := by
  set M : ℝ := diskHInftyNorm f
  rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  let h : ℂ → ℂ := fun u ↦ f (Complex.mobiusInvolution a u)
  let g : ℂ → ℂ := fun u ↦ h u - f a
  have hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    hf.1.comp (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
      (Complex.mapsTo_mobiusInvolution_ball ha)
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hh.sub (differentiableOn_const _)
  have hrad_h : ∀ r ∈ Ico (0 : ℝ) 1, Complex.radialL2MeanSq h r ≤ M ^ 2 := fun r hr ↦ by
    rw [Complex.radialL2MeanSq_def]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const (M ^ 2)) (Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp)
    have hmem : (r : ℂ) * fourier (1 : ℤ) θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        fourier_apply, one_zsmul, Circle.norm_coe, mul_one]; exact hr.2
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hf.norm_le (Complex.mapsTo_mobiusInvolution_ball ha hmem)) 2
  have hbdd_h : BddAbove (range fun r : Ico (0 : ℝ) 1 ↦ Complex.radialL2MeanSq h r.1) :=
    ⟨M ^ 2, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hrad_h r hr⟩
  have hsum_h := (Complex.bddAbove_radialL2MeanSq_iff_summable_taylor hh).mp hbdd_h
  have hder_eq : ∀ n : ℕ, iteratedDeriv (n + 1) g 0 = iteratedDeriv (n + 1) h 0 := fun n ↦ by
    rw [iteratedDeriv_succ' (f := g), iteratedDeriv_succ' (f := h)]
    have heq : deriv g = deriv h := funext fun z ↦ deriv_sub_const (f := h) (f a)
    rw [heq]
  have hsum_shift : Summable (fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
    ((summable_nat_add_iff 1).mpr hsum_h).congr fun n ↦ by rw [hder_eq n]
  have htsum_le : (∑' n : ℕ,
      ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) ≤ M ^ 2 := by
    have h1 : (∑' k : ℕ, ‖iteratedDeriv k h 0 / (k.factorial : ℂ)‖ ^ 2) =
        Complex.hardyTwoNorm h ^ 2 := by
      rw [Complex.hardyTwoNorm_eq_sqrt_tsum_taylor hh hsum_h, ← Real.rpow_natCast,
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]; norm_num
    have h2 : Complex.hardyTwoNorm h ^ 2 ≤ M ^ 2 := by
      rw [Complex.hardyTwoNorm_sq]; exact ciSup_le fun ⟨r, hr⟩ ↦ hrad_h r hr
    rw [hsum_h.tsum_eq_zero_add] at h1
    have hcongr : (∑' n : ℕ, ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) =
        ∑' n : ℕ, ‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ ^ 2 :=
      tsum_congr fun n ↦ by rw [hder_eq n]
    rw [hcongr]; linarith [sq_nonneg ‖iteratedDeriv 0 h 0 / ((0 : ℕ).factorial : ℂ)‖]
  rw [lintegral_fSpaceEnergy_two_one_term_eq hf.1 ha,
    lintegral_norm_deriv_sq_mul_one_sub_sq_eq_tsum hg]
  calc ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) *
          ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2)
      ≤ ∑' n : ℕ, ENNReal.ofReal
          (‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
        tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (sq_nonneg _)
            ((div_le_one (by positivity)).mpr (by linarith)))
    _ = ENNReal.ofReal (∑' n : ℕ,
          ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_shift).symm
    _ ≤ ENNReal.ofReal (M ^ 2) := ENNReal.ofReal_le_ofReal htsum_le

/-- Contractive seminorm bound `fSpaceSeminorm 2 1 f ≤ diskHInftyNorm f` for $f \in H^\infty$. -/
theorem fSpaceSeminorm_two_one_le_diskHInftyNorm {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    fSpaceSeminorm 2 1 f ≤ diskHInftyNorm f := by
  have hM : 0 ≤ diskHInftyNorm f := diskHInftyNorm_nonneg f
  have hreal : (fSpaceEnergy 2 1 f).toReal ≤ diskHInftyNorm f ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (fSpaceEnergy_two_one_le_of_memDiskHInfty hf)).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  calc fSpaceSeminorm 2 1 f
      = (fSpaceEnergy 2 1 f).toReal ^ (1 / (2 : ℝ)) := fSpaceSeminorm_def 2 1 f
    _ ≤ (diskHInftyNorm f ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)
    _ = diskHInftyNorm f := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num

/-- Every $f \in H^\infty(\mathbb{D})$ belongs to $F(2, 0, 1) = \mathrm{BMOA}(\mathbb{D})$. -/
theorem MemDiskHInfty.memFSpace_two_one {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    MemFSpace 2 1 f :=
  ⟨hf.1, (fSpaceEnergy_two_one_le_of_memDiskHInfty hf).trans_lt ENNReal.ofReal_lt_top⟩

/-- Schwarz–Pick Bloch seminorm bound `blochSeminorm f ≤ diskHInftyNorm f` for $f \in H^\infty$. -/
theorem blochSeminorm_le_diskHInftyNorm {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    blochSeminorm f ≤ diskHInftyNorm f := by
  set M : ℝ := diskHInftyNorm f
  have hM : 0 ≤ M := diskHInftyNorm_nonneg f
  have hpt : ∀ a ∈ ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ M := fun a ha ↦ by
    let h : ℂ → ℂ := f ∘ Complex.mobiusInvolution a
    have hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      hf.1.comp (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
        (Complex.mapsTo_mobiusInvolution_ball ha)
    have hrad_h : ∀ r ∈ Ico (0 : ℝ) 1, Complex.radialL2MeanSq h r ≤ M ^ 2 := fun r hr ↦ by
      rw [Complex.radialL2MeanSq_def]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (M ^ 2)) (Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp)
      have hmem : (r : ℂ) * fourier (1 : ℤ) θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          fourier_apply, one_zsmul, Circle.norm_coe, mul_one]; exact hr.2
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hf.norm_le (Complex.mapsTo_mobiusInvolution_ball ha hmem)) 2
    have hbdd_h : BddAbove (range fun r : Ico (0 : ℝ) 1 ↦ Complex.radialL2MeanSq h r.1) :=
      ⟨M ^ 2, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hrad_h r hr⟩
    have hchain : deriv h 0 = deriv f a * -(1 - (‖a‖ : ℂ) ^ 2) := by
      have h1 : DifferentiableAt ℂ f (Complex.mobiusInvolution a 0) := by
        rw [Complex.mobiusInvolution_zero_right]
        exact hf.1.differentiableAt (isOpen_ball.mem_nhds ha)
      have h2 : DifferentiableAt ℂ (Complex.mobiusInvolution a) 0 :=
        (Complex.differentiableOn_mobiusInvolution
          (mem_ball_zero_iff.mp ha)).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      simpa only [h, Complex.mobiusInvolution_zero_right, Complex.deriv_mobiusInvolution_zero]
        using deriv_comp (0 : ℂ) h1 h2
    have hnorm0 : ‖deriv h 0‖ = (1 - ‖a‖ ^ 2) * ‖deriv f a‖ := by
      rw [hchain, norm_mul, norm_neg,
        show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (one_sub_norm_sq_pos_emb ha).le, mul_comm]
    have hle1 := Complex.norm_deriv_zero_le_hardyTwoNorm hh hbdd_h
    have hsq : Complex.hardyTwoNorm h ^ 2 ≤ M ^ 2 := by
      rw [Complex.hardyTwoNorm_sq]; exact ciSup_le fun ⟨r, hr⟩ ↦ hrad_h r hr
    rw [← hnorm0]
    exact hle1.trans (by nlinarith [Complex.hardyTwoNorm_nonneg h])
  rw [blochSeminorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iSup₂_le fun a ha ↦ ENNReal.ofReal_le_ofReal (hpt a ha))).trans_eq (ENNReal.toReal_ofReal hM)

/-- Bounded embedding $H^\infty(\mathbb{D}) \hookrightarrow F(p, p-2, s)$ whenever `0 < p` and
either `1 < s` or `s = 1 ∧ 2 ≤ p`. -/
theorem memFSpace_of_memDiskHInfty {p s : ℝ} (hp : 0 < p) (h : 1 < s ∨ (s = 1 ∧ 2 ≤ p)) :
    ∃ C > 0, ∀ f : ℂ → ℂ, MemDiskHInfty f →
      MemFSpace p s f ∧ fSpaceSeminorm p s f ≤ C * diskHInftyNorm f := by
  rcases h with hs1 | ⟨rfl, hp2⟩
  · refine ⟨(s - 1) ^ (-(1 / p)), Real.rpow_pos_of_pos (sub_pos.mpr hs1) _, fun f hf ↦ ?_⟩
    have hB : MemBlochSpace f := hf.memBlochSpace
    exact ⟨(memFSpace_iff_memBlochSpace_of_one_lt hp hs1).mpr hB,
      (fSpaceSeminorm_le_of_one_lt hp hs1 hB).trans
        (mul_le_mul_of_nonneg_left (blochSeminorm_le_diskHInftyNorm hf)
          (Real.rpow_nonneg (sub_pos.mpr hs1).le _))⟩
  · obtain ⟨C, hC0, hC⟩ :=
      fSpaceSeminorm_mono_le (by norm_num : (0 : ℝ) < 2) hp2 zero_lt_one le_rfl (s₂ := 1)
    refine ⟨C, hC0, fun f hf ↦ ?_⟩
    have hf21 : MemFSpace 2 1 f := hf.memFSpace_two_one
    exact ⟨memFSpace_mono (by norm_num) hp2 zero_lt_one le_rfl hf21,
      (hC f hf21).trans (mul_le_mul_of_nonneg_left
        (fSpaceSeminorm_two_one_le_diskHInftyNorm hf) hC0.le)⟩

end FSpaceEmbeddings

/-! ### 2. $N_{p, s}$ Structural Properties and Second-Derivative $F(q, q-2, s) \to N_{q, s}$ -/

section NSpaceAndSecondDeriv

private lemma measurable_mobiusInvolution_emb (w : ℂ) :
    Measurable (Complex.mobiusInvolution w) := by
  rw [funext (Complex.mobiusInvolution_def w)]; fun_prop

/-- Congruence of `nSpaceEnergy` under equality on `ball 0 1`. -/
theorem nSpaceEnergy_congr_ball {p s : ℝ} {A₁ A₂ : ℂ → ℂ}
    (heq : Set.EqOn A₁ A₂ (ball (0 : ℂ) 1)) :
    nSpaceEnergy p s A₁ = nSpaceEnergy p s A₂ := by
  rw [nSpaceEnergy_def, nSpaceEnergy_def]
  refine iSup_congr fun w ↦ iSup_congr fun _ ↦ lintegral_congr_ae ?_
  filter_upwards [diskArea_ae_mem_ball_emb] with z hz
  rw [heq hz]

/-- Congruence of `MemNSpace` under equality on `ball 0 1`. -/
theorem MemNSpace.congr_ball {p s : ℝ} {A₁ A₂ : ℂ → ℂ} (hA : MemNSpace p s A₁)
    (heq : Set.EqOn A₁ A₂ (ball (0 : ℂ) 1)) : MemNSpace p s A₂ :=
  ⟨hA.1.congr (fun _ hz ↦ (heq hz).symm), nSpaceEnergy_congr_ball heq ▸ hA.2⟩

@[simp] theorem nSpaceEnergy_zero {p : ℝ} (hp : 0 < p) (s : ℝ) :
    nSpaceEnergy p s (fun _ ↦ (0 : ℂ)) = 0 := by
  rw [nSpaceEnergy_def]; simp [Real.zero_rpow hp.ne']

/-- The zero function belongs to $N_{p, s}$ for all `0 < p` and `s : ℝ`. -/
theorem memNSpace_zero {p : ℝ} (hp : 0 < p) (s : ℝ) : MemNSpace p s (fun _ ↦ (0 : ℂ)) :=
  ⟨differentiableOn_const 0, by rw [nSpaceEnergy_zero hp]; exact ENNReal.zero_lt_top⟩

/-- Scalar homogeneity of `nSpaceEnergy` for `0 < p`. -/
theorem nSpaceEnergy_const_mul {p : ℝ} (hp : 0 < p) (s : ℝ) (c : ℂ) (A : ℂ → ℂ) :
    nSpaceEnergy p s (fun z ↦ c * A z) = ENNReal.ofReal (‖c‖ ^ p) * nSpaceEnergy p s A := by
  by_cases hc : c = 0
  · subst hc; simp [nSpaceEnergy_zero hp, Real.zero_rpow hp.ne']
  · rw [nSpaceEnergy_def, nSpaceEnergy_def, ENNReal.mul_iSup]; refine iSup_congr fun w ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr_ae ?_
    filter_upwards [diskArea_ae_mem_ball_emb] with z _
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) p)]; congr 1; ring

/-- Scalar multiplication closure of $N_{p, s}$ (`0 < p`). -/
theorem MemNSpace.const_mul {p s : ℝ} (hp : 0 < p) (c : ℂ) {A : ℂ → ℂ} (hA : MemNSpace p s A) :
    MemNSpace p s (fun z ↦ c * A z) :=
  ⟨hA.1.const_mul c, nSpaceEnergy_const_mul hp s c A ▸
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.2⟩

/-- Negation closure of $N_{p, s}$ (`0 < p`). -/
theorem MemNSpace.neg {p s : ℝ} (hp : 0 < p) {A : ℂ → ℂ} (hA : MemNSpace p s A) :
    MemNSpace p s (fun z ↦ -A z) := by
  simpa using hA.const_mul hp (-1)

/-- Quasi-subadditivity of `nSpaceEnergy` for `0 < p`. -/
theorem nSpaceEnergy_add_le {p s : ℝ} (hp : 0 < p) {A : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) 1)) (B : ℂ → ℂ) :
    nSpaceEnergy p s (fun z ↦ A z + B z) ≤
      ENNReal.ofReal (2 ^ p) * (nSpaceEnergy p s A + nSpaceEnergy p s B) := by
  let E (H : ℂ → ℂ) (w z : ℂ) : ℝ≥0∞ := ENNReal.ofReal
    (‖H z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2) * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s)
  have hm (w : ℂ) : AEMeasurable (E A w) Complex.diskArea := by
    have hA_ae : AEMeasurable A Complex.diskArea :=
      (hA.continuousOn.aemeasurable measurableSet_ball).smul_measure _
    exact (((hA_ae.norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
        (2 * p - 2)).aemeasurable).mul
      ((measurable_const.sub ((measurable_mobiusInvolution_emb w).norm.pow_const 2)).pow_const
        s).aemeasurable).ennreal_ofReal
  rw [nSpaceEnergy_def]; refine iSup₂_le fun w hw ↦ ?_
  have hle_w : (∫⁻ z, E (fun u ↦ A u + B u) w z ∂Complex.diskArea) ≤
      ENNReal.ofReal (2 ^ p) *
        ((∫⁻ z, E A w z ∂Complex.diskArea) + (∫⁻ z, E B w z ∂Complex.diskArea)) := by
    rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((hm w).const_mul _)]
    refine lintegral_mono_ae (diskArea_ae_mem_ball_emb.mono fun z hz ↦ ?_)
    set x : ℝ := ‖A z‖; set y : ℝ := ‖B z‖
    have htri : ‖A z + B z‖ ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
      have h1 : ‖A z + B z‖ ≤ 2 * max x y :=
        (norm_add_le _ _).trans (by linarith [le_max_left x y, le_max_right x y])
      have h2 : (max x y) ^ p ≤ x ^ p + y ^ p := by
        rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
        · linarith [Real.rpow_nonneg (norm_nonneg (B z)) p]
        · linarith [Real.rpow_nonneg (norm_nonneg (A z)) p]
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp.le).trans
        ((Real.mul_rpow zero_le_two ((norm_nonneg _).trans (le_max_left x y))).trans_le
          (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two p)))
    set wt : ℝ := (1 - ‖z‖ ^ 2) ^ (2 * p - 2) * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s
    have hwt : 0 ≤ wt := mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos_emb hz).le _)
      (Real.rpow_nonneg
        (one_sub_norm_sq_pos_emb (Complex.mapsTo_mobiusInvolution_ball hw hz)).le _)
    dsimp only [E]
    rw [mul_assoc (‖A z + B z‖ ^ p), mul_assoc (x ^ p), mul_assoc (y ^ p), ← mul_add,
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hwt)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hwt),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right htri hwt).trans_eq (by ring))
  exact hle_w.trans (mul_le_mul_right (add_le_add
    (le_biSup (fun b ↦ ∫⁻ z, E A b z ∂Complex.diskArea) hw)
    (le_biSup (fun b ↦ ∫⁻ z, E B b z ∂Complex.diskArea) hw)) _)

/-- Additive closure of $N_{p, s}$ (`0 < p`). -/
theorem MemNSpace.add {p s : ℝ} (hp : 0 < p) {A B : ℂ → ℂ} (hA : MemNSpace p s A)
    (hB : MemNSpace p s B) : MemNSpace p s (fun z ↦ A z + B z) :=
  ⟨hA.1.add hB.1, (nSpaceEnergy_add_le hp hA.1 B).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hA.2, hB.2⟩))⟩

/-- Subtractive closure of $N_{p, s}$ (`0 < p`). -/
theorem MemNSpace.sub {p s : ℝ} (hp : 0 < p) {A B : ℂ → ℂ} (hA : MemNSpace p s A)
    (hB : MemNSpace p s B) : MemNSpace p s (fun z ↦ A z - B z) := by
  simpa [sub_eq_add_neg] using hA.add hp (hB.neg hp)

/-- Characterization of $N_{p, s}$ via the $s$-Carleson property of `nSpaceMeasure p s A` for
`0 < s` and holomorphic $A$ on $\mathbb{D}$. -/
theorem memNSpace_iff_isSCarlesonMeasure_nSpaceMeasure {p s : ℝ} (hs : 0 < s) {A : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) 1)) :
    MemNSpace p s A ↔ IsSCarlesonMeasure s (nSpaceMeasure p s A) := by
  rw [memNSpace_iff, and_iff_right hA, isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs,
    sCarlesonSup_nSpaceMeasure_eq_nSpaceEnergy hA]

/-- Subharmonic embedding $N_{q, s} \subseteq H^\infty_2$ for all `0 < q` and `0 < s`. -/
theorem memDiskGrowthSpace_two_of_memNSpace {q s : ℝ} (hq : 0 < q) (hs : 0 < s) {A : ℂ → ℂ}
    (hA : MemNSpace q s A) : MemDiskGrowthSpace 2 A :=
  (memDiskGrowthSpace_of_weightedMobiusEnergy_lt_top 2 hq hs hA.1
    ((weightedMobiusEnergy_two q s A).trans_lt hA.2)).1

/-- Monotonicity of $N_{p, s}$ spaces: if `0 < p₁ ≤ p₂` and `0 < s₁ ≤ s₂`, then
$N_{p_1, s_1} \subseteq N_{p_2, s_2}$. -/
theorem memNSpace_mono {p₁ p₂ s₁ s₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) {A : ℂ → ℂ} (hA : MemNSpace p₁ s₁ A) :
    MemNSpace p₂ s₂ A := by
  have hG : MemDiskGrowthSpace 2 A := memDiskGrowthSpace_two_of_memNSpace hp₁ hs₁ hA
  have hmono := weightedMobiusEnergy_mono_le 2 hp₁ hp₁₂ hs₁₂ ENNReal.toReal_nonneg
    (fun z hz ↦ hG.weighted_norm_le hz)
  rw [weightedMobiusEnergy_two, weightedMobiusEnergy_two] at hmono
  exact ⟨hA.1, hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.2)⟩

/-- Sharp triviality of $N_{p, s}$ when `0 < p` and `2 * p + s ≤ 1`: $A \in N_{p, s}$ if and only
if $A$ is holomorphic on $\mathbb{D}$ and vanishes identically on $\mathbb{D}$. -/
theorem memNSpace_iff_eq_zero_of_two_mul_add_le_one {p s : ℝ} (hp : 0 < p)
    (hps : 2 * p + s ≤ 1) {A : ℂ → ℂ} :
    MemNSpace p s A ↔ DifferentiableOn ℂ A (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, A z = 0 := by
  constructor
  · intro hA
    refine ⟨hA.1, fun b hb ↦ ?_⟩
    have hφ : IsDiskAutomorphism (Complex.mobiusInvolution b) :=
      isDiskAutomorphism_mobiusInvolution hb
    let G : ℂ → ℂ := fun u ↦ A (Complex.mobiusInvolution b u) *
      deriv (Complex.mobiusInvolution b) u ^ 2
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      (hA.1.comp hφ.1 hφ.mapsTo).mul ((hφ.1.analyticOnNhd isOpen_ball).deriv.differentiableOn.pow 2)
    have hcov : ∫⁻ u, ENNReal.ofReal
          (‖G u‖ ^ p * (1 - ‖u‖ ^ 2) ^ (2 * p - 2 + s)) ∂Complex.diskArea =
        ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2) *
          (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s) ∂Complex.diskArea := by
      rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]; congr 1
      have hc := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
        (fun u hu ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hu)) measurableSet_ball hφ.injOn
        (fun z ↦ ENNReal.ofReal (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2) *
          (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s))
      rw [hφ.bijOn.image_eq] at hc; rw [hc]
      refine setLIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
      have hu_pos := one_sub_norm_sq_pos_emb hu
      have hsp := norm_deriv_aut_mul_one_sub_sq hφ hu
      have hd_pos : 0 < ‖deriv (Complex.mobiusInvolution b) u‖ :=
        pos_of_mul_pos_left (hsp.symm ▸ one_sub_norm_sq_pos_emb (hφ.mapsTo hu)) hu_pos.le
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp hb) (mem_ball_zero_iff.mp hu).le]
      congr 1; dsimp [G]
      rw [norm_mul, norm_pow, Real.mul_rpow (norm_nonneg _) (sq_nonneg _),
        ← Real.rpow_natCast ‖deriv (Complex.mobiusInvolution b) u‖ 2,
        ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat, ← hsp,
        Real.mul_rpow hd_pos.le hu_pos.le,
        Real.rpow_add hu_pos (2 * p - 2) s]
      have hd_cancel : ‖deriv (Complex.mobiusInvolution b) u‖ ^ (2 * p) =
          ‖deriv (Complex.mobiusInvolution b) u‖ ^ (2 : ℝ) *
            ‖deriv (Complex.mobiusInvolution b) u‖ ^ (2 * p - 2) := by
        rw [← Real.rpow_add hd_pos, show (2 : ℝ) + (2 * p - 2) = 2 * p by ring]
      rw [hd_cancel, Real.rpow_two]; ring
    have hfinG : ∫⁻ u, ENNReal.ofReal
        (‖G u‖ ^ p * (1 - ‖u‖ ^ 2) ^ (2 * p - 2 + s)) ∂Complex.diskArea < ⊤ := by
      rw [hcov]
      refine lt_of_le_of_lt ?_ hA.2
      rw [nSpaceEnergy_def]
      exact le_biSup (fun w ↦ ∫⁻ z, ENNReal.ofReal
        (‖A z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (2 * p - 2) *
          (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ∂Complex.diskArea) hb
    have hG0 : G 0 = 0 :=
      eq_zero_of_lintegral_norm_rpow_mul_one_sub_sq_lt_top (by linarith) hp hG_diff hfinG
    dsimp [G] at hG0
    rw [Complex.mobiusInvolution_zero_right, Complex.deriv_mobiusInvolution_zero] at hG0
    have hne : (-(1 - (‖b‖ : ℂ) ^ 2)) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 ?_
      rw [neg_ne_zero, show (1 : ℂ) - (‖b‖ : ℂ) ^ 2 = ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (one_sub_norm_sq_pos_emb hb).ne'
    exact (mul_eq_zero.mp hG0).resolve_right hne
  · rintro ⟨_, hzero⟩
    exact (memNSpace_zero hp s).congr_ball fun z hz ↦ (hzero z hz).symm

/-- Nonzero constant counterexample: when `0 < p` and `2 * p + s ≤ 1`, the constant function `1`
does not belong to $N_{p, s}$. -/
theorem not_memNSpace_const_one_of_two_mul_add_le_one {p s : ℝ} (hp : 0 < p)
    (hps : 2 * p + s ≤ 1) : ¬ MemNSpace p s (fun _ ↦ (1 : ℂ)) := fun h ↦ by
  have h0 := (memNSpace_iff_eq_zero_of_two_mul_add_le_one hp hps).mp h |>.2 0
    (mem_ball_self zero_lt_one)
  exact one_ne_zero h0

/-- Concrete counterexample at `(p, s) = (1 / 4, 1 / 4)` (`0 < p`, `0 < s`, `2 * p + s = 3 / 4 ≤ 1`)
witnessing that the holomorphic constant `1` does not belong to $N_{1/4, 1/4}$. -/
theorem not_memNSpace_quarter_quarter_const_one :
    (0 : ℝ) < 1 / 4 ∧ 2 * (1 / 4 : ℝ) + 1 / 4 ≤ 1 ∧
      DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) ∧
      ¬ MemNSpace (1 / 4) (1 / 4) (fun _ ↦ (1 : ℂ)) :=
  ⟨by norm_num, by norm_num, differentiableOn_const 1,
    not_memNSpace_const_one_of_two_mul_add_le_one (by norm_num) (by norm_num)⟩

/-- Identification $N_{p, s} = \mathcal{B}^3$ for all `0 < p` and `1 < s`. -/
theorem memNSpace_iff_memBlochTypeThree_of_one_lt {p s : ℝ} (hp : 0 < p) (hs : 1 < s)
    {A : ℂ → ℂ} : MemNSpace p s A ↔ MemBlochTypeThree A := by
  rw [← memDiskGrowthSpace_two_iff_memBlochTypeThree]
  refine ⟨memDiskGrowthSpace_two_of_memNSpace hp (zero_lt_one.trans hs), fun hG ↦ ?_⟩
  have hle := weightedMobiusEnergy_le_of_one_lt 2 hp hs ENNReal.toReal_nonneg
    (fun z hz ↦ hG.weighted_norm_le hz)
  rw [weightedMobiusEnergy_two] at hle
  exact ⟨hG.1, hle.trans_lt ENNReal.ofReal_lt_top⟩

private lemma norm_deriv_zero_rpow_le_setLIntegral_ball_half {q : ℝ} (hq : 0 < q) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1)) :
    ENNReal.ofReal (‖deriv G 0‖ ^ q) ≤
      ENNReal.ofReal (4 ^ q * 16) *
        ∫⁻ u in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (‖G u‖ ^ q) ∂Complex.diskArea := by
  have hsph_sub : sphere (0 : ℂ) (1 / 4) ⊆ ball (0 : ℂ) 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨u₀, hu₀_sph, hu₀_max⟩ := (isCompact_sphere (0 : ℂ) (1 / 4)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) (hG.continuousOn.norm.mono hsph_sub)
  have hu₀_norm : ‖u₀‖ = 1 / 4 := by simpa [mem_sphere_zero_iff_norm] using hu₀_sph
  have hcauchy : ‖deriv G 0‖ ≤ 4 * ‖G u₀‖ := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      ((hG.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball subset_rfl)
      (fun u hu ↦ hu₀_max hu)
    linarith
  let φ : ℂ → ℂ := fun v ↦ u₀ + ((1 / 4 : ℝ) : ℂ) * v
  have hφ_maps_half : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) (1 / 2)) := fun v hv ↦ by
    rw [mem_ball_zero_iff]
    have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    calc ‖u₀ + ((1 / 4 : ℝ) : ℂ) * v‖
        ≤ ‖u₀‖ + ‖((1 / 4 : ℝ) : ℂ) * v‖ := norm_add_le _ _
      _ = 1 / 4 + (1 / 4) * ‖v‖ := by
          rw [hu₀_norm, norm_mul, Complex.norm_of_nonneg (by norm_num)]
      _ < 1 / 2 := by linarith
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiableOn_const u₀).add (differentiableOn_id.const_mul _)
  let H : ℂ → ℂ := G ∘ φ
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
    hG.comp hφ_diff (hφ_maps_half.mono_right (ball_subset_ball (by norm_num)))
  have hmean := norm_rpow_le_setLIntegral_ball_of_differentiableOn hq zero_lt_one le_rfl hH_diff
  have hH0 : H 0 = G u₀ := by simp [H, φ]
  rw [hH0, one_pow, div_one, ENNReal.ofReal_one, one_mul] at hmean
  have hφ_inj : InjOn φ (ball (0 : ℂ) 1) := fun _ _ _ _ heq ↦
    mul_left_cancel₀ (by norm_num : ((1 / 4 : ℝ) : ℂ) ≠ 0) (add_left_cancel heq)
  have hφ_img : φ '' ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 / 2) := image_subset_iff.mpr hφ_maps_half
  have hcov : ENNReal.ofReal (1 / 16 : ℝ) *
        (∫⁻ v in ball (0 : ℂ) 1, ENNReal.ofReal (‖H v‖ ^ q) ∂Complex.diskArea) ≤
      ∫⁻ u in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (‖G u‖ ^ q) ∂Complex.diskArea := by
    rw [Complex.diskArea_def, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict measurableSet_ball, Set.inter_self,
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)),
      lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (ENNReal.ofReal (1 / 16 : ℝ)), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hc := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun v _ ↦ ((differentiableAt_id.const_mul _).const_add u₀))
      measurableSet_ball hφ_inj (fun u ↦ ENNReal.ofReal (‖G u‖ ^ q))
    have hjac : ∀ v ∈ ball (0 : ℂ) 1,
        ENNReal.ofReal (1 / 16 : ℝ) * ENNReal.ofReal (‖H v‖ ^ q) =
          ‖deriv φ v‖ₑ ^ 2 * ENNReal.ofReal (‖G (φ v)‖ ^ q) := fun v _ ↦ by
      have hdφ : deriv φ v = ((1 / 4 : ℝ) : ℂ) := by
        change deriv (fun w ↦ u₀ + ((1 / 4 : ℝ) : ℂ) * w) v = _
        rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hdφ,
        Complex.norm_of_nonneg (by norm_num)]
      congr 2; norm_num
    rw [setLIntegral_congr_fun measurableSet_ball hjac, ← hc]
    exact lintegral_mono_set hφ_img
  have h16 := mul_le_mul_right hcov (ENNReal.ofReal 16)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    show (16 : ℝ) * (1 / 16) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at h16
  have hrpow : ‖deriv G 0‖ ^ q ≤ 4 ^ q * ‖G u₀‖ ^ q :=
    (Real.rpow_le_rpow (norm_nonneg _) hcauchy hq.le).trans_eq
      (Real.mul_rpow (by norm_num) (norm_nonneg _))
  calc ENNReal.ofReal (‖deriv G 0‖ ^ q)
      ≤ ENNReal.ofReal (4 ^ q) * ENNReal.ofReal (‖G u₀‖ ^ q) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hrpow
    _ ≤ ENNReal.ofReal (4 ^ q) *
          (ENNReal.ofReal 16 *
            ∫⁻ u in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (‖G u‖ ^ q) ∂Complex.diskArea) :=
        mul_le_mul_right (hmean.trans h16) _
    _ = ENNReal.ofReal (4 ^ q * 16) *
          ∫⁻ u in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (‖G u‖ ^ q) ∂Complex.diskArea := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma norm_deriv_deriv_rpow_le_pseudoHyperbolicDisk {q : ℝ} (hq : 0 < q) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (((1 - ‖z‖ ^ 2) * ‖deriv g z‖) ^ q) ≤
      ENNReal.ofReal ((4 ^ q * 81) / (1 - ‖z‖ ^ 2) ^ 2) *
        ∫⁻ ζ in pseudoHyperbolicDisk z (1 / 2), ENNReal.ofReal (‖g ζ‖ ^ q) ∂Complex.diskArea := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_emb hz
  let G : ℂ → ℂ := g ∘ Complex.mobiusInvolution z
  have hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    hg.comp (Complex.differentiableOn_mobiusInvolution hz1)
      (Complex.mapsTo_mobiusInvolution_ball hz)
  have hchain : deriv G 0 = deriv g z * -(1 - (‖z‖ : ℂ) ^ 2) := by
    have h1 : DifferentiableAt ℂ g (Complex.mobiusInvolution z 0) := by
      rw [Complex.mobiusInvolution_zero_right]
      exact hg.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 : DifferentiableAt ℂ (Complex.mobiusInvolution z) 0 :=
      (Complex.differentiableOn_mobiusInvolution hz1).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    simpa only [G, Complex.mobiusInvolution_zero_right, Complex.deriv_mobiusInvolution_zero]
      using deriv_comp (0 : ℂ) h1 h2
  have hnorm0 : ‖deriv G 0‖ = (1 - ‖z‖ ^ 2) * ‖deriv g z‖ := by
    rw [hchain, norm_mul, norm_neg,
      show (1 : ℂ) - (‖z‖ : ℂ) ^ 2 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg hz_pos.le, mul_comm]
  have hball := hnorm0 ▸ norm_deriv_zero_rpow_le_setLIntegral_ball_half hq hG
  have hinj : InjOn (Complex.mobiusInvolution z) (ball (0 : ℂ) (1 / 2)) :=
    (isDiskAutomorphism_mobiusInvolution hz).injOn.mono (ball_subset_ball (by norm_num))
  have hdiff : ∀ u ∈ ball (0 : ℂ) (1 / 2), DifferentiableAt ℂ (Complex.mobiusInvolution z) u :=
    fun u hu ↦ (Complex.differentiableOn_mobiusInvolution hz1).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hu))
  have hm_disk : MeasurableSet (pseudoHyperbolicDisk z (1 / 2)) := by
    have hm_mob : Measurable (fun ζ : ℂ ↦ ‖Complex.mobiusInvolution z ζ‖) :=
      (measurable_mobiusInvolution_emb z).norm
    simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    exact measurableSet_ball.inter (measurableSet_lt hm_mob measurable_const)
  have hcov : ∫⁻ ζ in pseudoHyperbolicDisk z (1 / 2),
        ENNReal.ofReal (‖g ζ‖ ^ q) ∂Complex.diskArea =
      ∫⁻ u in ball (0 : ℂ) (1 / 2),
        ‖deriv (Complex.mobiusInvolution z) u‖ₑ ^ 2 * ENNReal.ofReal (‖G u‖ ^ q)
          ∂Complex.diskArea := by
    rw [Complex.diskArea_def, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hm_disk,
      Set.inter_eq_left.mpr (pseudoHyperbolicDisk_subset_ball z (1 / 2)),
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)),
      lintegral_smul_measure, lintegral_smul_measure,
      ← image_mobiusInvolution_ball_eq_pseudoHyperbolicDisk hz (by norm_num),
      TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff measurableSet_ball hinj]
    rfl
  have hint_cmp : ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2 / (81 / 16 : ℝ)) *
        ∫⁻ u in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (‖G u‖ ^ q) ∂Complex.diskArea ≤
      ∫⁻ ζ in pseudoHyperbolicDisk z (1 / 2), ENNReal.ofReal (‖g ζ‖ ^ q) ∂Complex.diskArea := by
    rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun u hu ↦ mul_le_mul_left ?_ _
    have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hu
    have hden_pos : 0 < ‖1 - star z * u‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero hz1 (mem_ball_zero_iff.mp hu1).le)
    have hden_le : ‖1 - star z * u‖ ≤ 3 / 2 := by
      have h := norm_sub_le (1 : ℂ) (star z * u); rw [norm_one, norm_mul, norm_star] at h
      nlinarith [norm_nonneg z, norm_nonneg u, mem_ball_zero_iff.mp hu]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_deriv_mobiusInvolution hz hu1,
      div_pow, ← pow_mul, show (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
      (pow_pos hden_pos 4) (pow_le_pow_left₀ hden_pos.le hden_le 4))
  set c : ℝ := (1 - ‖z‖ ^ 2) ^ 2 / (81 / 16 : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hstep := mul_le_mul_right hint_cmp (ENNReal.ofReal ((4 ^ q * 16) / c))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ hc_pos.ne'] at hstep
  refine hball.trans (hstep.trans_eq ?_)
  congr 2; dsimp [c]; field_simp [hz_pos.ne']

private lemma measurable_indicator_ball_emb {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {R : ℝ} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) R)) :
    Measurable ((ball (0 : ℂ) R).indicator g) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  rw [Set.indicator_preimage]
  have h1 : MeasurableSet (g ⁻¹' V ∩ ball (0 : ℂ) R) := by
    rw [Set.inter_comm]
    exact (hg.isOpen_inter_preimage isOpen_ball hV).measurableSet
  by_cases h0 : (0 : E) ∈ V
  · rw [Set.ite, show ((0 : ℂ → E) ⁻¹' V) = Set.univ from
      Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ h0⟩, Set.sdiff_eq, Set.univ_inter]
    exact h1.union (measurableSet_ball (x := (0 : ℂ)) (ε := R)).compl
  · rw [Set.ite, show ((0 : ℂ → E) ⁻¹' V) = ∅ from
      Set.ext fun _ ↦ ⟨fun h ↦ h0 h, False.elim⟩, Set.empty_sdiff, Set.union_empty]
    exact h1

/-- Quantitative Cauchy–Tonelli bound bounding `nSpaceEnergy q s (deriv (deriv f))` by a constant
multiple (depending only on `q, s`) of `fSpaceEnergy q s f` for all `0 < q` and `0 < s`. -/
theorem nSpaceEnergy_deriv_deriv_le {q s : ℝ} (hq : 0 < q) (hs : 0 < s) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    nSpaceEnergy q s (deriv (deriv f)) ≤
      ENNReal.ofReal (4 ^ q * 324 * (3 : ℝ) ^ |q - 4| * (27 : ℝ) ^ s) * fSpaceEnergy q s f := by
  let g : ℂ → ℂ := deriv f
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  let U : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧
    ‖(p.1 - p.2) / (1 - star p.1 * p.2)‖ < 1 / 2}
  have hU_meas : MeasurableSet U :=
    (measurableSet_ball.preimage measurable_fst).inter
      ((measurableSet_ball.preimage measurable_snd).inter
        (measurableSet_lt
          (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖(p.1 - p.2) / (1 - star p.1 * p.2)‖)
          measurable_const))
  rw [nSpaceEnergy_def]; refine iSup₂_le fun w hw ↦ ?_
  let K : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦
    U.indicator (fun p : ℂ × ℂ ↦
      ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖p.1‖ ^ 2) ^ (q - 4) *
        (1 - ‖Complex.mobiusInvolution w p.1‖ ^ 2) ^ s) *
      (ball (0 : ℂ) 1).indicator (fun u ↦ ENNReal.ofReal (‖g u‖ ^ q)) p.2) (z, ζ)
  have hK_meas : Measurable (Function.uncurry K) := by
    have hm1 : Measurable (fun p : ℂ × ℂ ↦
        ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖p.1‖ ^ 2) ^ (q - 4) *
          (1 - ‖Complex.mobiusInvolution w p.1‖ ^ 2) ^ s)) := by
      have hm_z : Measurable (fun z : ℂ ↦
          ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖z‖ ^ 2) ^ (q - 4) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s)) := by
        have hm_mob := measurable_mobiusInvolution_emb w
        fun_prop
      exact hm_z.comp measurable_fst
    have hm2 : Measurable (fun p : ℂ × ℂ ↦
        (ball (0 : ℂ) 1).indicator (fun u ↦ ENNReal.ofReal (‖g u‖ ^ q)) p.2) :=
      (measurable_indicator_ball_emb
        (ENNReal.continuous_ofReal.comp_continuousOn
          (hg.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq.le))).comp measurable_snd
    exact (hm1.mul hm2).indicator hU_meas
  have hpt_z : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv g z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (2 * q - 2) *
          (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ≤
        ∫⁻ ζ, K z ζ ∂Complex.diskArea := fun z hz ↦ by
    have hz_pos := one_sub_norm_sq_pos_emb hz
    have hmob_pos := one_sub_norm_sq_pos_emb (Complex.mapsTo_mobiusInvolution_ball hw hz)
    have h1 := mul_le_mul_left (norm_deriv_deriv_rpow_le_pseudoHyperbolicDisk hq hg hz)
      (ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (q - 2) *
        (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s))
    have hlhs : ENNReal.ofReal (((1 - ‖z‖ ^ 2) * ‖deriv g z‖) ^ q) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) =
        ENNReal.ofReal (‖deriv g z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (2 * q - 2) *
          (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hz_pos.le (norm_nonneg _)) q)]
      congr 1
      rw [Real.mul_rpow hz_pos.le (norm_nonneg _),
        show (1 - ‖z‖ ^ 2) ^ q * ‖deriv g z‖ ^ q *
            ((1 - ‖z‖ ^ 2) ^ (q - 2) * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) =
          ‖deriv g z‖ ^ q * ((1 - ‖z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2)) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s by ring,
        ← Real.rpow_add hz_pos, show q + (q - 2) = 2 * q - 2 by ring]
    have hrhs_coeff : ENNReal.ofReal ((4 ^ q * 81) / (1 - ‖z‖ ^ 2) ^ 2) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) =
        ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖z‖ ^ 2) ^ (q - 4) *
          (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [div_eq_mul_inv, ← Real.rpow_natCast (1 - ‖z‖ ^ 2) 2, Nat.cast_ofNat,
        ← Real.rpow_neg hz_pos.le,
        show 4 ^ q * 81 * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
            ((1 - ‖z‖ ^ 2) ^ (q - 2) * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) =
          4 ^ q * 81 * ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (q - 2)) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s by ring,
        ← Real.rpow_add hz_pos, show (-2 : ℝ) + (q - 2) = q - 4 by ring]
    rw [hlhs, mul_right_comm (ENNReal.ofReal ((4 ^ q * 81) / (1 - ‖z‖ ^ 2) ^ 2)),
      hrhs_coeff] at h1
    refine h1.trans_eq ?_
    have hm_disk : MeasurableSet (pseudoHyperbolicDisk z (1 / 2)) := by
      simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
      exact measurableSet_ball.inter (measurableSet_lt (measurable_mobiusInvolution_emb z).norm
        measurable_const)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hm_disk]
    refine lintegral_congr fun ζ ↦ ?_
    by_cases hζ : ζ ∈ pseudoHyperbolicDisk z (1 / 2)
    · have hU_mem : (z, ζ) ∈ U := ⟨hz, hζ.1, by
        simpa [pseudoHyperbolicExpr_eq_norm_mobiusInvolution, Complex.mobiusInvolution_def]
          using hζ.2⟩
      simp only [K, Set.indicator_of_mem hζ, Set.indicator_of_mem hU_mem,
        Set.indicator_of_mem hζ.1]
    · have hU_not : (z, ζ) ∉ U := fun h ↦ hζ ⟨h.2.1, by
        simpa [pseudoHyperbolicExpr_eq_norm_mobiusInvolution, Complex.mobiusInvolution_def]
          using h.2.2⟩
      simp only [K, Set.indicator_of_notMem hζ, Set.indicator_of_notMem hU_not]
  calc ∫⁻ z, ENNReal.ofReal (‖deriv g z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (2 * q - 2) *
          (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ∂Complex.diskArea
      ≤ ∫⁻ z, (∫⁻ ζ, K z ζ ∂Complex.diskArea) ∂Complex.diskArea :=
        lintegral_mono_ae (diskArea_ae_mem_ball_emb.mono hpt_z)
    _ = ∫⁻ ζ, (∫⁻ z, K z ζ ∂Complex.diskArea) ∂Complex.diskArea :=
        lintegral_lintegral_swap hK_meas.aemeasurable
    _ ≤ ENNReal.ofReal (4 ^ q * 324 * (3 : ℝ) ^ |q - 4| * (27 : ℝ) ^ s) *
          ∫⁻ ζ, ENNReal.ofReal (‖g ζ‖ ^ q * (1 - ‖ζ‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution w ζ‖ ^ 2) ^ s) ∂Complex.diskArea := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (diskArea_ae_mem_ball_emb.mono fun ζ hζ ↦ ?_)
        have hζ_pos := one_sub_norm_sq_pos_emb hζ
        have hm_diskζ : MeasurableSet (pseudoHyperbolicDisk ζ (1 / 2)) := by
          simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
          exact measurableSet_ball.inter (measurableSet_lt (measurable_mobiusInvolution_emb ζ).norm
            measurable_const)
        have hind_eq : ∀ z : ℂ, K z ζ =
            (pseudoHyperbolicDisk ζ (1 / 2)).indicator
              (fun z ↦ ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖z‖ ^ 2) ^ (q - 4) *
                (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) *
                ENNReal.ofReal (‖g ζ‖ ^ q)) z := fun z ↦ by
          by_cases hz_d : z ∈ pseudoHyperbolicDisk ζ (1 / 2)
          · have hsymm : TauCeti.pseudoHyperbolicExpr z ζ < 1 / 2 := by
              rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hz_d.2
            have hU_mem : (z, ζ) ∈ U := ⟨hz_d.1, hζ, by
              simpa [pseudoHyperbolicExpr_eq_norm_mobiusInvolution, Complex.mobiusInvolution_def]
                using hsymm⟩
            simp only [K, Set.indicator_of_mem hz_d, Set.indicator_of_mem hU_mem,
              Set.indicator_of_mem hζ]
          · have hU_not : (z, ζ) ∉ U := fun h ↦ hz_d ⟨h.1, by
              rw [TauCeti.pseudoHyperbolicExpr_comm]
              simpa [pseudoHyperbolicExpr_eq_norm_mobiusInvolution, Complex.mobiusInvolution_def]
                using h.2.2⟩
            simp only [K, Set.indicator_of_notMem hz_d, Set.indicator_of_notMem hU_not]
        simp_rw [hind_eq]
        rw [lintegral_indicator hm_diskζ]
        set Bζ : ℝ := (4 ^ q * 81) * ((3 : ℝ) ^ |q - 4| * (1 - ‖ζ‖ ^ 2) ^ (q - 4)) *
          ((27 : ℝ) ^ s * (1 - ‖Complex.mobiusInvolution w ζ‖ ^ 2) ^ s) * ‖g ζ‖ ^ q
        have hpt_inner : ∀ z ∈ pseudoHyperbolicDisk ζ (1 / 2),
            ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖z‖ ^ 2) ^ (q - 4) *
                (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) *
              ENNReal.ofReal (‖g ζ‖ ^ q) ≤ ENNReal.ofReal Bζ := fun z hz_d ↦ by
          obtain ⟨hlo, hhi, _, _⟩ := pseudoHyperbolicDisk_radial_bounds hζ (by norm_num) hz_d
          rw [show (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) = 1 / 3 by norm_num] at hlo
          rw [show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num] at hhi
          have hz_pos := one_sub_norm_sq_pos_emb hz_d.1
          have hrad := rpow_ratio_three_bound hz_pos hζ_pos
            (by linarith) (by linarith) (q - 4)
          obtain ⟨_, _, _, hker_hi⟩ := pseudoHyperbolicDisk_kernel_bounds hw hζ (by norm_num) hz_d
          rw [show ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ 3 = (27 : ℝ) by norm_num] at hker_hi
          have hmob_z_pos := one_sub_norm_sq_pos_emb
            (Complex.mapsTo_mobiusInvolution_ball hw hz_d.1)
          have hmob_ζ_pos := one_sub_norm_sq_pos_emb (Complex.mapsTo_mobiusInvolution_ball hw hζ)
          have hker_rpow : (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s ≤
              (27 : ℝ) ^ s * (1 - ‖Complex.mobiusInvolution w ζ‖ ^ 2) ^ s :=
            (Real.rpow_le_rpow hmob_z_pos.le hker_hi hs.le).trans_eq
              (Real.mul_rpow (by norm_num) hmob_ζ_pos.le)
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [Bζ]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hrad (by positivity)) hker_rpow
              (Real.rpow_nonneg hmob_z_pos.le s) (by positivity))
            (Real.rpow_nonneg (norm_nonneg _) q)
        have harea :=
          (diskArea_pseudoHyperbolicDisk_bounds (r := 1 / 2) hζ (by norm_num) (by norm_num)).2
        rw [show (1 / 2 : ℝ) ^ 2 * (1 - ‖ζ‖ ^ 2) ^ 2 / (1 - 1 / 2) ^ 4 =
          4 * (1 - ‖ζ‖ ^ 2) ^ 2 by ring] at harea
        calc ∫⁻ z in pseudoHyperbolicDisk ζ (1 / 2),
              ENNReal.ofReal ((4 ^ q * 81) * (1 - ‖z‖ ^ 2) ^ (q - 4) *
                  (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) *
                ENNReal.ofReal (‖g ζ‖ ^ q) ∂Complex.diskArea
            ≤ ENNReal.ofReal Bζ * Complex.diskArea (pseudoHyperbolicDisk ζ (1 / 2)) := by
              rw [← setLIntegral_const]; exact setLIntegral_mono' hm_diskζ hpt_inner
          _ ≤ ENNReal.ofReal Bζ * ENNReal.ofReal (4 * (1 - ‖ζ‖ ^ 2) ^ 2) :=
              mul_le_mul_right harea _
          _ = ENNReal.ofReal (4 ^ q * 324 * (3 : ℝ) ^ |q - 4| * (27 : ℝ) ^ s) *
                ENNReal.ofReal (‖g ζ‖ ^ q * (1 - ‖ζ‖ ^ 2) ^ (q - 2) *
                  (1 - ‖Complex.mobiusInvolution w ζ‖ ^ 2) ^ s) := by
              have hBζ_nn : 0 ≤ Bζ := by
                dsimp [Bζ]
                positivity [one_sub_norm_sq_pos_emb hζ,
                  one_sub_norm_sq_pos_emb (Complex.mapsTo_mobiusInvolution_ball hw hζ)]
              rw [← ENNReal.ofReal_mul hBζ_nn, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [Bζ]
              have hexp : (1 - ‖ζ‖ ^ 2) ^ (q - 4) * (1 - ‖ζ‖ ^ 2) ^ 2 =
                  (1 - ‖ζ‖ ^ 2) ^ (q - 2) := by
                rw [← Real.rpow_natCast (1 - ‖ζ‖ ^ 2) 2, Nat.cast_ofNat,
                  ← Real.rpow_add hζ_pos]; congr 1; ring
              linear_combination (4 ^ q * 324 * (3 : ℝ) ^ |q - 4| * (27 : ℝ) ^ s *
                ‖g ζ‖ ^ q * (1 - ‖Complex.mobiusInvolution w ζ‖ ^ 2) ^ s) * hexp
    _ ≤ ENNReal.ofReal (4 ^ q * 324 * (3 : ℝ) ^ |q - 4| * (27 : ℝ) ^ s) *
          fSpaceEnergy q s f := by
        refine mul_le_mul_right ?_ _
        rw [fSpaceEnergy_def]
        exact le_biSup (fun a ↦ ∫⁻ ζ, ENNReal.ofReal
          (‖deriv f ζ‖ ^ q * (1 - ‖ζ‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution a ζ‖ ^ 2) ^ s) ∂Complex.diskArea) hw

/-- Second-derivative mapping property: for all `0 < q` and `0 < s`, if $f \in F(q, q-2, s)$, then
$f'' \in N_{q, s}$. -/
theorem memNSpace_deriv_deriv_of_memFSpace {q s : ℝ} (hq : 0 < q) (hs : 0 < s) {f : ℂ → ℂ}
    (hf : MemFSpace q s f) : MemNSpace q s (deriv (deriv f)) := by
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (ball (0 : ℂ) 1) :=
    (((hf.1.analyticOnNhd isOpen_ball).deriv.differentiableOn).analyticOnNhd
      isOpen_ball).deriv.differentiableOn
  exact ⟨hd2, (nSpaceEnergy_deriv_deriv_le hq hs hf.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- Quantitative derivative-product energy bound
`nSpaceEnergy q s (fun z ↦ deriv f z * deriv h z) ≤ ENNReal.ofReal (blochSeminorm h ^ q) *`
`fSpaceEnergy q s f` for `0 < q` and $h \in \mathcal{B}$. -/
theorem nSpaceEnergy_mul_deriv_le {q s : ℝ} (hq : 0 < q) {f h : ℂ → ℂ} (hh : MemBlochSpace h) :
    nSpaceEnergy q s (fun z ↦ deriv f z * deriv h z) ≤
      ENNReal.ofReal (blochSeminorm h ^ q) * fSpaceEnergy q s f := by
  have hM : 0 ≤ blochSeminorm h := ENNReal.toReal_nonneg
  rw [nSpaceEnergy_def]; refine iSup₂_le fun w hw ↦ ?_
  calc ∫⁻ z, ENNReal.ofReal (‖deriv f z * deriv h z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (2 * q - 2) *
          (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ∂Complex.diskArea
      ≤ ∫⁻ z, ENNReal.ofReal (blochSeminorm h ^ q) * ENNReal.ofReal (‖deriv f z‖ ^ q *
          (1 - ‖z‖ ^ 2) ^ (q - 2) * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s)
            ∂Complex.diskArea := by
        refine lintegral_mono_ae (diskArea_ae_mem_ball_emb.mono fun z hz ↦ ?_)
        have hz_pos := one_sub_norm_sq_pos_emb hz
        have hmob_pos := one_sub_norm_sq_pos_emb (Complex.mapsTo_mobiusInvolution_ball hw hz)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM q)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbloch_q : ((1 - ‖z‖ ^ 2) * ‖deriv h z‖) ^ q ≤ blochSeminorm h ^ q :=
          Real.rpow_le_rpow (mul_nonneg hz_pos.le (norm_nonneg _))
            (hh.one_sub_norm_sq_mul_norm_deriv_le hz) hq.le
        have hsplit : ‖deriv f z * deriv h z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (2 * q - 2) =
            ((1 - ‖z‖ ^ 2) * ‖deriv h z‖) ^ q * (‖deriv f z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2)) := by
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            Real.mul_rpow hz_pos.le (norm_nonneg _),
            show (1 - ‖z‖ ^ 2) ^ q * ‖deriv h z‖ ^ q *
                (‖deriv f z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2)) =
              ‖deriv f z‖ ^ q * ‖deriv h z‖ ^ q *
                ((1 - ‖z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2)) by ring,
            ← Real.rpow_add hz_pos]
          congr 2; ring
        rw [hsplit, mul_assoc]
        exact mul_le_mul_of_nonneg_right hbloch_q
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
            (Real.rpow_nonneg hz_pos.le _)) (Real.rpow_nonneg hmob_pos.le s))
    _ ≤ ENNReal.ofReal (blochSeminorm h ^ q) * fSpaceEnergy q s f := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fSpaceEnergy_def]
        exact mul_le_mul_right (le_biSup (fun a ↦ ∫⁻ z, ENNReal.ofReal
          (‖deriv f z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea) hw) _

/-- Derivative-product mapping property: for `0 < q`, if $f \in F(q, q-2, s)$ and
$h \in \mathcal{B}$, then $f' h' \in N_{q, s}$. -/
theorem memNSpace_mul_deriv_of_memFSpace {q s : ℝ} (hq : 0 < q) {f h : ℂ → ℂ}
    (hf : MemFSpace q s f) (hh : MemBlochSpace h) :
    MemNSpace q s (fun z ↦ deriv f z * deriv h z) :=
  ⟨((hf.1.analyticOnNhd isOpen_ball).deriv.differentiableOn).mul
      ((hh.1.analyticOnNhd isOpen_ball).deriv.differentiableOn),
    (nSpaceEnergy_mul_deriv_le hq hh).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

end NSpaceAndSecondDeriv

end Papers.arxiv_2208_03706
