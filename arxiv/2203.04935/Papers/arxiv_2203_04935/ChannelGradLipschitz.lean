module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mirzaei, Shahram ShahbazPanahi,
   Raviraj Adve, Navaneetha Gopal, "Deep Generative Models for Downlink Channel Estimation in
   FDD Massive MIMO Systems", arXiv:2203.04935 (v1), https://arxiv.org/abs/2203.04935, DOI:
   https://doi.org/10.1109/TSP.2022.3163671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04935.AppendixA
public import Papers.arxiv_2203_04935.SystemModel
public import Papers.arxiv_2203_04935.ChannelGradient

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Coordinatewise and Joint Lipschitz Continuity of the Uplink Channel Gradient

This module formalizes the coordinatewise Lipschitz estimates (`T_α`, `T_τ`, `T_θ`, `T_φ`) and
joint global Lipschitz continuity of `antennaGrad` and `uplinkLSGrad` over bounded-gain uplink
parameters `{xp | ∀ l, |α_l| ≤ B_α}` for arbitrary finite subcarrier sets `K_up` (Appendix B of
*Deep Generative Models for Downlink Channel Estimation in FDD Massive MIMO Systems*,
`arXiv:2203.04935v1`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

namespace Papers.arxiv_2203_04935

public section

/-- Product-difference inequality for complex residual-times-partial-derivative blocks:
`|(c₁ * g₁).re - (c₂ * g₂).re| ≤ ‖c₁ - c₂‖ * ‖g₁‖ + ‖c₂‖ * ‖g₁ - g₂‖`. -/
private theorem abs_re_mul_sub_mul_le (c₁ c₂ g₁ g₂ : ℂ) :
    |(c₁ * g₁).re - (c₂ * g₂).re| ≤ ‖c₁ - c₂‖ * ‖g₁‖ + ‖c₂‖ * ‖g₁ - g₂‖ := by
  have h1 : (c₁ * g₁).re - (c₂ * g₂).re = (c₁ * g₁ - c₂ * g₂).re := by simp
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h2 : c₁ * g₁ - c₂ * g₂ = (c₁ - c₂) * g₁ + c₂ * (g₁ - g₂) := by ring
  rw [h2]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])

private theorem norm_antennaGrad_sub_master {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα₁ : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α) :
    let b := max B_α 0
    let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
    let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) *
        ‖uplinkChannelEntry B lam dBar k m.1 xp₁ - uplinkChannelEntry B lam dBar k m.1 xp₂‖ +
      C_res * chanGradDiffSum B lam dBar k m.1 xp₁ xp₂ := by
  intro b W C_res
  have hb : 0 ≤ b := le_max_right B_α 0
  have hα₁' : ∀ l : Fin L, |xp₁.fst 0 l| ≤ b := fun l ↦ (hα₁ l).trans (le_max_left B_α 0)
  have hα₂' : ∀ l : Fin L, |xp₂.fst 0 l| ≤ b := fun l ↦ (hα₂ l).trans (le_max_left B_α 0)
  set c₁ : ℂ := 2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp₁ - y m) * s k
  set c₂ : ℂ := 2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp₂ - y m) * s k
  have hc₂ : ‖c₂‖ ≤ C_res := norm_resFactor_le B lam dBar s y k m hα₂'
  have hcsub : ‖c₁ - c₂‖ = 2 * ‖s k‖ ^ 2 *
      ‖uplinkChannelEntry B lam dBar k m.1 xp₁ - uplinkChannelEntry B lam dBar k m.1 xp₂‖ :=
    norm_resFactor_sub B lam dBar s y k m xp₁ xp₂
  refine (norm_uplinkParam_le_sum_abs _).trans ?_
  have hterm : ∀ l : Fin L,
      |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).fst 0 l| +
      |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).fst 1 l| +
      |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).fst 2 l| +
      |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).snd l| ≤
      ‖c₁ - c₂‖ * W + C_res * chanGradDiffPath B lam dBar k m.1 xp₁ xp₂ l := by
    intro l
    have h0 := abs_re_mul_sub_mul_le c₁ c₂
      (uplinkChannelGrad B lam dBar k m.1 xp₁ 0 l) (uplinkChannelGrad B lam dBar k m.1 xp₂ 0 l)
    have h1 := abs_re_mul_sub_mul_le c₁ c₂
      (uplinkChannelGrad B lam dBar k m.1 xp₁ 1 l) (uplinkChannelGrad B lam dBar k m.1 xp₂ 1 l)
    have h2 := abs_re_mul_sub_mul_le c₁ c₂
      (uplinkChannelGrad B lam dBar k m.1 xp₁ 2 l) (uplinkChannelGrad B lam dBar k m.1 xp₂ 2 l)
    have h3 := abs_re_mul_sub_mul_le c₁ c₂
      (uplinkChannelGrad B lam dBar k m.1 xp₁ 3 l) (uplinkChannelGrad B lam dBar k m.1 xp₂ 3 l)
    have hW := sum_norm_uplinkChannelGrad_le B lam dBar k m.1 hα₁' l
    have hmul1 : ‖c₁ - c₂‖ *
        (‖uplinkChannelGrad B lam dBar k m.1 xp₁ 0 l‖ +
         ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 1 l‖ +
         ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 2 l‖ +
         ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 3 l‖) ≤ ‖c₁ - c₂‖ * W :=
      mul_le_mul_of_nonneg_left hW (norm_nonneg _)
    have hd_nonneg : 0 ≤ chanGradDiffPath B lam dBar k m.1 xp₁ xp₂ l :=
      chanGradDiffPath_nonneg B lam dBar k m.1 xp₁ xp₂ l
    have hmul2 : ‖c₂‖ * chanGradDiffPath B lam dBar k m.1 xp₁ xp₂ l ≤
        C_res * chanGradDiffPath B lam dBar k m.1 xp₁ xp₂ l :=
      mul_le_mul_of_nonneg_right hc₂ hd_nonneg
    simp only [WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply, antennaGrad_fst_zero_apply,
      antennaGrad_fst_one_apply, antennaGrad_fst_two_apply, antennaGrad_snd_apply,
      chanGradDiffPath_apply] at hmul2 ⊢
    linarith
  calc
    ∑ l : Fin L,
        (|(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).fst 0 l| +
         |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).fst 1 l| +
         |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).fst 2 l| +
         |(antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂).snd l|)
        ≤ ∑ l : Fin L, (‖c₁ - c₂‖ * W + C_res * chanGradDiffPath B lam dBar k m.1 xp₁ xp₂ l) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) *
          ‖uplinkChannelEntry B lam dBar k m.1 xp₁ - uplinkChannelEntry B lam dBar k m.1 xp₂‖ +
        C_res * chanGradDiffSum B lam dBar k m.1 xp₁ xp₂ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, ← chanGradDiffSum_apply, hcsub]
          ring

private theorem norm_antennaGrad_sub_of_scale {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα₁ : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α)
    (v : EuclideanSpace ℝ (Fin L)) (c_h c_g : ℝ) (hc_h : 0 ≤ c_h) (hc_g : 0 ≤ c_g)
    (hh : ‖uplinkChannelEntry B lam dBar k m.1 xp₁ -
        uplinkChannelEntry B lam dBar k m.1 xp₂‖ ≤ c_h * ∑ l : Fin L, |v l|)
    (hg : chanGradDiffSum B lam dBar k m.1 xp₁ xp₂ ≤ c_g * ∑ l : Fin L, |v l|) :
    let b := max B_α 0
    let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
    let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * c_h + C_res * c_g) * Real.sqrt L * ‖v‖ := by
  intro b W C_res
  have hb : 0 ≤ b := le_max_right B_α 0
  have hm := norm_antennaGrad_sub_master dBar B lam s y k m hα₁ hα₂
  dsimp only at hm
  have hsum_le : ∑ l : Fin L, |v l| ≤ Real.sqrt L * ‖v‖ := sum_abs_le_sqrt_card_mul_norm v
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ C_res by positivity)
  have hstep :
      ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
        (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * c_h + C_res * c_g) * ∑ l : Fin L, |v l| := by
    linarith
  calc
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖
        ≤ (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * c_h + C_res * c_g) * ∑ l : Fin L, |v l| := hstep
    _ ≤ (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * c_h + C_res * c_g) * (Real.sqrt L * ‖v‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * c_h + C_res * c_g) * Real.sqrt L * ‖v‖ := by ring

/-! ### Coordinatewise Lipschitz Constants and Bounds (`T_α`, `T_τ`, `T_θ`, `T_φ`) -/

/-- Explicit Lipschitz constant of `antennaGrad` with respect to path gains `α` (`T_α`). -/
def antennaGradAlphaLipConst (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) : ℝ :=
  let b := max B_α 0
  let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
  let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
  (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) +
    C_res * (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1)) * Real.sqrt L

/-- Definitional unfolding of `antennaGradAlphaLipConst`. -/
theorem antennaGradAlphaLipConst_def (L : ℕ) {M K : ℕ} :
    (antennaGradAlphaLipConst L (M := M) (K := K)) = fun dBar B lam s y k m B_α ↦
      let b := max B_α 0
      let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) +
        C_res * (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1)) * Real.sqrt L := by
  rfl

/-- Evaluation of `antennaGradAlphaLipConst`. -/
@[simp, grind =]
theorem antennaGradAlphaLipConst_apply (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    antennaGradAlphaLipConst L dBar B lam s y k m B_α =
      let b := max B_α 0
      let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) +
        C_res * (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1)) * Real.sqrt L := by
  rfl

/-- `antennaGradAlphaLipConst` is nonnegative. -/
theorem antennaGradAlphaLipConst_nonneg (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    0 ≤ antennaGradAlphaLipConst L dBar B lam s y k m B_α := by
  rw [antennaGradAlphaLipConst_apply]
  have hb : 0 ≤ max B_α 0 := le_max_right _ _
  positivity

/-- Coordinatewise Lipschitz bound (`T_α`) for `antennaGrad` varying path gains `α` with
`τ`, `θ`, `φ` fixed. -/
theorem norm_antennaGrad_sub_alpha_le {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα₁ : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α)
    (hτ : xp₁.fst 1 = xp₂.fst 1) (hθ : xp₁.fst 2 = xp₂.fst 2) (hφ : xp₁.snd = xp₂.snd) :
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      antennaGradAlphaLipConst L dBar B lam s y k m B_α * ‖xp₁.fst 0 - xp₂.fst 0‖ := by
  have hphase : ∀ l : Fin L,
      channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1 =
      channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1 := fun l ↦ by
    rw [hτ, hθ, hφ]
  have hh :
      ‖uplinkChannelEntry B lam dBar k m.1 xp₁ - uplinkChannelEntry B lam dBar k m.1 xp₂‖ ≤
        ∑ l : Fin L, |xp₁.fst 0 l - xp₂.fst 0 l| := by
    rw [uplinkChannelEntry_apply, uplinkChannelEntry_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [hphase l, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hg : ∀ l : Fin L, chanGradDiffPath B lam dBar k m.1 xp₁ xp₂ l ≤
      (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) *
        |xp₁.fst 0 l - xp₂.fst 0 l| := by
    intro l
    rw [chanGradDiffPath_apply]
    have h0 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 0 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 0 l‖ = 0 := by
      simp only [uplinkChannelGrad_apply, Fin.val_zero, hτ, hθ, hφ, sub_self, norm_zero]
    have h1 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 1 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 1 l‖ =
        |betaSubcarrier B k| * |xp₁.fst 0 l - xp₂.fst 0 l| := by
      simp only [uplinkChannelGrad_apply, Fin.val_one, hτ, hθ, hφ]
      have hfac : Complex.I * ↑(betaSubcarrier B k) * ↑(xp₁.fst 0 l) *
            Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) -
          Complex.I * ↑(betaSubcarrier B k) * ↑(xp₂.fst 0 l) *
            Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
          Complex.I * ↑(betaSubcarrier B k) * ↑(xp₁.fst 0 l - xp₂.fst 0 l) *
            Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) := by
        push_cast; ring
      rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
        mul_one]
    have h2 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 2 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 2 l‖ ≤
        |gammaAntenna dBar (lam k) m.1| * |xp₁.fst 0 l - xp₂.fst 0 l| := by
      simp only [uplinkChannelGrad_apply, Fin.val_two, hτ, hθ, hφ]
      have hfac : Complex.I * ↑(gammaAntenna dBar (lam k) m.1) * ↑(xp₁.fst 0 l) *
            ↑(Real.cos (xp₂.fst 2 l)) * Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) -
          Complex.I * ↑(gammaAntenna dBar (lam k) m.1) * ↑(xp₂.fst 0 l) *
            ↑(Real.cos (xp₂.fst 2 l)) * Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
          Complex.I * ↑(gammaAntenna dBar (lam k) m.1) * ↑(xp₁.fst 0 l - xp₂.fst 0 l) *
            ↑(Real.cos (xp₂.fst 2 l)) * Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) := by
        push_cast; ring
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
      calc
        |gammaAntenna dBar (lam k) m.1| * |xp₁.fst 0 l - xp₂.fst 0 l| * |Real.cos (xp₂.fst 2 l)|
            ≤ |gammaAntenna dBar (lam k) m.1| * |xp₁.fst 0 l - xp₂.fst 0 l| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = |gammaAntenna dBar (lam k) m.1| * |xp₁.fst 0 l - xp₂.fst 0 l| := mul_one _
    have h3 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 3 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 3 l‖ = |xp₁.fst 0 l - xp₂.fst 0 l| := by
      have hv : (3 : Fin 4).1 = 3 := rfl
      simp only [uplinkChannelGrad_apply, hv, hτ, hθ, hφ]
      have hfac : Complex.I * ↑(xp₁.fst 0 l) * Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) -
          Complex.I * ↑(xp₂.fst 0 l) * Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
          Complex.I * ↑(xp₁.fst 0 l - xp₂.fst 0 l) * Complex.exp (Complex.I *
              ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) := by
        push_cast; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    linarith
  have hsum_g : chanGradDiffSum B lam dBar k m.1 xp₁ xp₂ ≤
      (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) *
        ∑ l : Fin L, |xp₁.fst 0 l - xp₂.fst 0 l| := by
    rw [chanGradDiffSum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ hg l
  have hres := norm_antennaGrad_sub_of_scale dBar B lam s y k m hα₁ hα₂
    (xp₁.fst 0 - xp₂.fst 0) 1 (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1)
    zero_le_one (by positivity)
    (by simpa only [one_mul, PiLp.sub_apply] using hh)
    (by simpa only [PiLp.sub_apply] using hsum_g)
  dsimp only at hres
  refine hres.trans_eq ?_
  rw [antennaGradAlphaLipConst_apply]; dsimp only; ring

private theorem norm_grad_diff_same_alpha_theta {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (k : Fin K) (m : ℕ) {B_α : ℝ} (_hB : 0 ≤ B_α) {xp₁ xp₂ : UplinkParam L}
    (hα : xp₁.fst 0 = xp₂.fst 0) (hθ : xp₁.fst 2 = xp₂.fst 2)
    (hα_bd : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (l : Fin L) :
    let e₁ := Complex.exp (Complex.I *
      ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m))
    let e₂ := Complex.exp (Complex.I *
      ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m))
    chanGradDiffPath B lam dBar k m xp₁ xp₂ l ≤
      (1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m| + 1) * B_α) * ‖e₁ - e₂‖ := by
  intro e₁ e₂
  rw [chanGradDiffPath_apply]
  have h0 : ‖uplinkChannelGrad B lam dBar k m xp₁ 0 l -
      uplinkChannelGrad B lam dBar k m xp₂ 0 l‖ = ‖e₁ - e₂‖ := by
    simp [uplinkChannelGrad_apply, e₁, e₂]
  have h1 : ‖uplinkChannelGrad B lam dBar k m xp₁ 1 l -
      uplinkChannelGrad B lam dBar k m xp₂ 1 l‖ ≤ |betaSubcarrier B k| * B_α * ‖e₁ - e₂‖ := by
    simp only [uplinkChannelGrad_apply, Fin.val_one, ← hα]
    rw [← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_bd l) (abs_nonneg _))
      (norm_nonneg _)
  have h2 : ‖uplinkChannelGrad B lam dBar k m xp₁ 2 l -
      uplinkChannelGrad B lam dBar k m xp₂ 2 l‖ ≤
      |gammaAntenna dBar (lam k) m| * B_α * ‖e₁ - e₂‖ := by
    have hcos_eq : Real.cos (xp₂.fst 2 l) = Real.cos (xp₁.fst 2 l) := by rw [hθ]
    simp only [uplinkChannelGrad_apply, Fin.val_two, ← hα, hcos_eq]
    rw [← mul_sub, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hc : |gammaAntenna dBar (lam k) m| * |xp₁.fst 0 l| * |Real.cos (xp₁.fst 2 l)| ≤
        |gammaAntenna dBar (lam k) m| * B_α := by
      calc
        |gammaAntenna dBar (lam k) m| * |xp₁.fst 0 l| * |Real.cos (xp₁.fst 2 l)|
            ≤ |gammaAntenna dBar (lam k) m| * |xp₁.fst 0 l| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = |gammaAntenna dBar (lam k) m| * |xp₁.fst 0 l| := mul_one _
        _ ≤ |gammaAntenna dBar (lam k) m| * B_α :=
              mul_le_mul_of_nonneg_left (hα_bd l) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg (e₁ - e₂))
  have h3 : ‖uplinkChannelGrad B lam dBar k m xp₁ 3 l -
      uplinkChannelGrad B lam dBar k m xp₂ 3 l‖ ≤ B_α * ‖e₁ - e₂‖ := by
    have hv : (3 : Fin 4).1 = 3 := rfl
    simp only [uplinkChannelGrad_apply, hv, ← hα]
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hα_bd l) (norm_nonneg _)
  linarith

private theorem norm_uplinkChannelEntry_sub_of_exp_bound {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ)
    (dBar : ℝ) (k : Fin K) (m : ℕ) {B_α : ℝ} {xp₁ xp₂ : UplinkParam L}
    (hα_bd : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (hα : xp₁.fst 0 = xp₂.fst 0)
    (diff : EuclideanSpace ℝ (Fin L)) (c : ℝ)
    (hexp : ∀ l : Fin L,
      ‖Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m)) -
        Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m))‖ ≤
        c * |diff l|) :
    ‖uplinkChannelEntry B lam dBar k m xp₁ - uplinkChannelEntry B lam dBar k m xp₂‖ ≤
      max B_α 0 * c * ∑ l : Fin L, |diff l| := by
  have hb : 0 ≤ max B_α 0 := le_max_right _ _
  rw [uplinkChannelEntry_apply, uplinkChannelEntry_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← hα, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul ((hα_bd l).trans (le_max_left _ _)) (hexp l) (norm_nonneg _) hb

private theorem norm_antennaGrad_sub_of_exp_bound {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L} (hα_bd : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α)
    (hα : xp₁.fst 0 = xp₂.fst 0) (hθ : xp₁.fst 2 = xp₂.fst 2)
    (diff : EuclideanSpace ℝ (Fin L)) (c : ℝ) (hc : 0 ≤ c)
    (hexp : ∀ l : Fin L,
      ‖Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
        Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1))‖ ≤
        c * |diff l|) :
    let b := max B_α 0
    let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
    let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * (b * c) + C_res * (W * c)) * Real.sqrt L * ‖diff‖ := by
  have hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α := fun l ↦ hα ▸ hα_bd l
  set b := max B_α 0
  set W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
  have hb : 0 ≤ b := le_max_right _ _
  have hα' : ∀ l : Fin L, |xp₁.fst 0 l| ≤ b := fun l ↦ (hα_bd l).trans (le_max_left _ _)
  have hh := norm_uplinkChannelEntry_sub_of_exp_bound B lam dBar k m.1 hα_bd hα diff c hexp
  have hg : chanGradDiffSum B lam dBar k m.1 xp₁ xp₂ ≤ W * c * ∑ l : Fin L, |diff l| := by
    rw [chanGradDiffSum_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    refine (norm_grad_diff_same_alpha_theta B lam dBar k m.1 hb hα hθ hα' l).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp l) (by positivity)
  exact norm_antennaGrad_sub_of_scale dBar B lam s y k m hα_bd hα₂ diff (b * c) (W * c)
    (by positivity) (by positivity) hh hg

/-- Explicit Lipschitz constant of `antennaGrad` with respect to path delays `τ` (`T_τ`). -/
def antennaGradTauLipConst (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) : ℝ :=
  let b := max B_α 0
  let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
  let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
  (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b + C_res * W) * |betaSubcarrier B k| * Real.sqrt L

/-- Definitional unfolding of `antennaGradTauLipConst`. -/
theorem antennaGradTauLipConst_def (L : ℕ) {M K : ℕ} :
    (antennaGradTauLipConst L (M := M) (K := K)) = fun dBar B lam s y k m B_α ↦
      let b := max B_α 0
      let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b + C_res * W) * |betaSubcarrier B k| * Real.sqrt L := by
  rfl

/-- Evaluation of `antennaGradTauLipConst`. -/
@[simp, grind =]
theorem antennaGradTauLipConst_apply (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    antennaGradTauLipConst L dBar B lam s y k m B_α =
      let b := max B_α 0
      let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b + C_res * W) * |betaSubcarrier B k| * Real.sqrt L := by
  rfl

/-- `antennaGradTauLipConst` is nonnegative. -/
theorem antennaGradTauLipConst_nonneg (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    0 ≤ antennaGradTauLipConst L dBar B lam s y k m B_α := by
  rw [antennaGradTauLipConst_apply]
  have hb : 0 ≤ max B_α 0 := le_max_right _ _
  positivity

/-- Coordinatewise Lipschitz bound (`T_τ`) for `antennaGrad` varying path delays `τ` with
`α`, `θ`, `φ` fixed. -/
theorem norm_antennaGrad_sub_tau_le {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα_bd : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α)
    (hα : xp₁.fst 0 = xp₂.fst 0) (hθ : xp₁.fst 2 = xp₂.fst 2) (hφ : xp₁.snd = xp₂.snd) :
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      antennaGradTauLipConst L dBar B lam s y k m B_α * ‖xp₁.fst 1 - xp₂.fst 1‖ := by
  have hexp : ∀ l : Fin L,
      ‖Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
        Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1))‖ ≤
        |betaSubcarrier B k| * |(xp₁.fst 1 - xp₂.fst 1) l| := fun l ↦ by
    have hfac :
        Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
          Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
        Complex.exp (Complex.I *
            ↑(xp₁.snd l + gammaAntenna dBar (lam k) m.1 * Real.sin (xp₁.fst 2 l))) *
          (Complex.exp (Complex.I * ↑(betaSubcarrier B k * xp₁.fst 1 l)) -
           Complex.exp (Complex.I * ↑(betaSubcarrier B k * xp₂.fst 1 l))) := by
      rw [channelPhase_eq_beta_gamma, channelPhase_eq_beta_gamma, ← hφ, ← hθ, mul_sub,
        ← Complex.exp_add, ← Complex.exp_add]
      push_cast; ring_nf
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, PiLp.sub_apply]
    exact norm_cexp_I_mul_sub_le (betaSubcarrier B k) (xp₁.fst 1 l) (xp₂.fst 1 l)
  have hres := norm_antennaGrad_sub_of_exp_bound dBar B lam s y k m hα_bd hα hθ
    (xp₁.fst 1 - xp₂.fst 1) |betaSubcarrier B k| (abs_nonneg _) hexp
  dsimp only at hres
  refine hres.trans_eq ?_
  rw [antennaGradTauLipConst_apply]; dsimp only; ring

/-- Explicit Lipschitz constant of `antennaGrad` with respect to azimuth angles `θ` (`T_θ`). -/
def antennaGradThetaLipConst (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) : ℝ :=
  let b := max B_α 0
  let γ := gammaAntenna dBar (lam k) m.1
  let W := 1 + (|betaSubcarrier B k| + |γ| + 1) * b
  let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
  (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b * |γ| + C_res * W * max |γ| 1) * Real.sqrt L

/-- Definitional unfolding of `antennaGradThetaLipConst`. -/
theorem antennaGradThetaLipConst_def (L : ℕ) {M K : ℕ} :
    (antennaGradThetaLipConst L (M := M) (K := K)) = fun dBar B lam s y k m B_α ↦
      let b := max B_α 0
      let γ := gammaAntenna dBar (lam k) m.1
      let W := 1 + (|betaSubcarrier B k| + |γ| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b * |γ| + C_res * W * max |γ| 1) * Real.sqrt L := by
  rfl

/-- Evaluation of `antennaGradThetaLipConst`. -/
@[simp, grind =]
theorem antennaGradThetaLipConst_apply (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    antennaGradThetaLipConst L dBar B lam s y k m B_α =
      let b := max B_α 0
      let γ := gammaAntenna dBar (lam k) m.1
      let W := 1 + (|betaSubcarrier B k| + |γ| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b * |γ| + C_res * W * max |γ| 1) * Real.sqrt L := by
  rfl

/-- `antennaGradThetaLipConst` is nonnegative. -/
theorem antennaGradThetaLipConst_nonneg (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    0 ≤ antennaGradThetaLipConst L dBar B lam s y k m B_α := by
  rw [antennaGradThetaLipConst_apply]
  have hb : 0 ≤ max B_α 0 := le_max_right _ _
  have hm : 0 ≤ max |gammaAntenna dBar (lam k) m.1| 1 :=
    le_trans zero_le_one (le_max_right _ _)
  positivity

/-- Coordinatewise Lipschitz bound (`T_θ`) for `antennaGrad` varying azimuth angles `θ` with
`α`, `τ`, `φ` fixed. -/
theorem norm_antennaGrad_sub_theta_le {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα_bd : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α)
    (hα : xp₁.fst 0 = xp₂.fst 0) (hτ : xp₁.fst 1 = xp₂.fst 1) (hφ : xp₁.snd = xp₂.snd) :
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      antennaGradThetaLipConst L dBar B lam s y k m B_α * ‖xp₁.fst 2 - xp₂.fst 2‖ := by
  have hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α := fun l ↦ hα ▸ hα_bd l
  set b := max B_α 0
  set γ := gammaAntenna dBar (lam k) m.1
  set W := 1 + (|betaSubcarrier B k| + |γ| + 1) * b
  have hb : 0 ≤ b := le_max_right _ _
  have hγ_le : |γ| ≤ max |γ| 1 := le_max_left _ _
  have hmax_nonneg : 0 ≤ max |γ| 1 := le_trans zero_le_one (le_max_right _ _)
  have hα' : ∀ l : Fin L, |xp₁.fst 0 l| ≤ b := fun l ↦ (hα_bd l).trans (le_max_left _ _)
  have hexp_diff : ∀ l : Fin L,
      ‖Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
        Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1))‖ ≤
        |γ| * |(xp₁.fst 2 - xp₂.fst 2) l| := fun l ↦ by
    have hfac :
        Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
          Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
        Complex.exp (Complex.I * ↑(xp₁.snd l + betaSubcarrier B k * xp₁.fst 1 l)) *
          (Complex.exp (Complex.I * ↑(γ * Real.sin (xp₁.fst 2 l))) -
           Complex.exp (Complex.I * ↑(γ * Real.sin (xp₂.fst 2 l)))) := by
      rw [channelPhase_eq_beta_gamma, channelPhase_eq_beta_gamma, ← hφ, ← hτ, mul_sub,
        ← Complex.exp_add, ← Complex.exp_add]
      rw [show gammaAntenna dBar (lam k) m.1 = γ from rfl]
      push_cast; ring_nf
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, PiLp.sub_apply]
    exact norm_cexp_I_mul_sin_sub_le γ (xp₁.fst 2 l) (xp₂.fst 2 l)
  have hcos_diff : ∀ l : Fin L,
      ‖(Real.cos (xp₁.fst 2 l) : ℂ) * Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
        (Real.cos (xp₂.fst 2 l) : ℂ) * Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1))‖ ≤
        max |γ| 1 * |(xp₁.fst 2 - xp₂.fst 2) l| := fun l ↦ by
    have hfac :
        (Real.cos (xp₁.fst 2 l) : ℂ) * Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
          (Real.cos (xp₂.fst 2 l) : ℂ) * Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
        Complex.exp (Complex.I * ↑(xp₁.snd l + betaSubcarrier B k * xp₁.fst 1 l)) *
          ((Real.cos (xp₁.fst 2 l) : ℂ) *
              Complex.exp (Complex.I * ↑(γ * Real.sin (xp₁.fst 2 l))) -
           (Real.cos (xp₂.fst 2 l) : ℂ) *
              Complex.exp (Complex.I * ↑(γ * Real.sin (xp₂.fst 2 l)))) := by
      rw [channelPhase_eq_beta_gamma, channelPhase_eq_beta_gamma, ← hφ, ← hτ]
      have h1 : Complex.exp (Complex.I * ↑(xp₁.snd l + betaSubcarrier B k * xp₁.fst 1 l)) *
          Complex.exp (Complex.I * ↑(γ * Real.sin (xp₁.fst 2 l))) =
          Complex.exp (Complex.I *
            ↑(xp₁.snd l + betaSubcarrier B k * xp₁.fst 1 l + γ * Real.sin (xp₁.fst 2 l))) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      have h2 : Complex.exp (Complex.I * ↑(xp₁.snd l + betaSubcarrier B k * xp₁.fst 1 l)) *
          Complex.exp (Complex.I * ↑(γ * Real.sin (xp₂.fst 2 l))) =
          Complex.exp (Complex.I *
            ↑(xp₁.snd l + betaSubcarrier B k * xp₁.fst 1 l + γ * Real.sin (xp₂.fst 2 l))) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      rw [mul_sub, ← mul_assoc, mul_comm (Complex.exp _) (Real.cos _ : ℂ), mul_assoc, h1,
        ← mul_assoc, mul_comm (Complex.exp _) (Real.cos _ : ℂ), mul_assoc, h2]
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, PiLp.sub_apply]
    exact norm_cos_mul_cexp_I_mul_sin_sub_le γ (xp₁.fst 2 l) (xp₂.fst 2 l)
  have hh := norm_uplinkChannelEntry_sub_of_exp_bound B lam dBar k m.1 hα_bd hα
    (xp₁.fst 2 - xp₂.fst 2) |γ| hexp_diff
  have hg : chanGradDiffSum B lam dBar k m.1 xp₁ xp₂ ≤
      W * max |γ| 1 * ∑ l : Fin L, |(xp₁.fst 2 - xp₂.fst 2) l| := by
    rw [chanGradDiffSum_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [chanGradDiffPath_apply]
    have he := (hexp_diff l).trans (mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _))
    have h0 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 0 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 0 l‖ ≤
        max |γ| 1 * |(xp₁.fst 2 - xp₂.fst 2) l| := by
      simpa [uplinkChannelGrad_apply] using he
    have h1 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 1 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 1 l‖ ≤
        |betaSubcarrier B k| * b * (max |γ| 1 * |(xp₁.fst 2 - xp₂.fst 2) l|) := by
      simp only [uplinkChannelGrad_apply, Fin.val_one, ← hα]
      rw [← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hα' l) (abs_nonneg _)) he (norm_nonneg _)
        (by positivity)
    have h2 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 2 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 2 l‖ ≤
        |γ| * b * (max |γ| 1 * |(xp₁.fst 2 - xp₂.fst 2) l|) := by
      simp only [uplinkChannelGrad_apply, Fin.val_two, ← hα]
      have hfac :
          Complex.I * ↑γ * ↑(xp₁.fst 0 l) * ↑(Real.cos (xp₁.fst 2 l)) *
              Complex.exp (Complex.I *
                ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
            Complex.I * ↑γ * ↑(xp₁.fst 0 l) * ↑(Real.cos (xp₂.fst 2 l)) *
              Complex.exp (Complex.I *
                ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
          (Complex.I * ↑γ * ↑(xp₁.fst 0 l)) *
            (↑(Real.cos (xp₁.fst 2 l)) * Complex.exp (Complex.I *
                ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
             ↑(Real.cos (xp₂.fst 2 l)) * Complex.exp (Complex.I *
                ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1))) := by
        ring
      rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hα' l) (abs_nonneg _)) (hcos_diff l)
        (norm_nonneg _) (by positivity)
    have h3 : ‖uplinkChannelGrad B lam dBar k m.1 xp₁ 3 l -
        uplinkChannelGrad B lam dBar k m.1 xp₂ 3 l‖ ≤
        b * (max |γ| 1 * |(xp₁.fst 2 - xp₂.fst 2) l|) := by
      have hv : (3 : Fin 4).1 = 3 := rfl
      simp only [uplinkChannelGrad_apply, hv, ← hα]
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul (hα' l) he (norm_nonneg _) hb
    linarith
  have hres := norm_antennaGrad_sub_of_scale dBar B lam s y k m hα_bd hα₂
    (xp₁.fst 2 - xp₂.fst 2) (b * |γ|) (W * max |γ| 1)
    (by positivity) (by positivity) hh hg
  dsimp only at hres
  refine hres.trans_eq ?_
  rw [antennaGradThetaLipConst_apply]; dsimp only; ring

/-- Explicit Lipschitz constant of `antennaGrad` with respect to path phases `φ` (`T_φ`). -/
def antennaGradPhiLipConst (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) : ℝ :=
  let b := max B_α 0
  let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
  let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
  (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b + C_res * W) * Real.sqrt L

/-- Definitional unfolding of `antennaGradPhiLipConst`. -/
theorem antennaGradPhiLipConst_def (L : ℕ) {M K : ℕ} :
    (antennaGradPhiLipConst L (M := M) (K := K)) = fun dBar B lam s y k m B_α ↦
      let b := max B_α 0
      let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b + C_res * W) * Real.sqrt L := by
  rfl

/-- Evaluation of `antennaGradPhiLipConst`. -/
@[simp, grind =]
theorem antennaGradPhiLipConst_apply (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    antennaGradPhiLipConst L dBar B lam s y k m B_α =
      let b := max B_α 0
      let W := 1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m.1| + 1) * b
      let C_res := 2 * (‖s k‖ * ((L : ℝ) * b) + ‖y m‖) * ‖s k‖
      (2 * ‖s k‖ ^ 2 * ((L : ℝ) * W) * b + C_res * W) * Real.sqrt L := by
  rfl

/-- `antennaGradPhiLipConst` is nonnegative. -/
theorem antennaGradPhiLipConst_nonneg (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    0 ≤ antennaGradPhiLipConst L dBar B lam s y k m B_α := by
  rw [antennaGradPhiLipConst_apply]
  have hb : 0 ≤ max B_α 0 := le_max_right _ _
  positivity

/-- Coordinatewise Lipschitz bound (`T_φ`) for `antennaGrad` varying path phases `φ` with
`α`, `τ`, `θ` fixed. -/
theorem norm_antennaGrad_sub_phi_le {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα_bd : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α)
    (hα : xp₁.fst 0 = xp₂.fst 0) (hτ : xp₁.fst 1 = xp₂.fst 1) (hθ : xp₁.fst 2 = xp₂.fst 2) :
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      antennaGradPhiLipConst L dBar B lam s y k m B_α * ‖xp₁.snd - xp₂.snd‖ := by
  have hexp : ∀ l : Fin L,
      ‖Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
        Complex.exp (Complex.I *
          ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1))‖ ≤
        1 * |(xp₁.snd - xp₂.snd) l| := fun l ↦ by
    have hfac :
        Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₁.fst 1 l) (xp₁.snd l) (xp₁.fst 2 l) (lam k) dBar m.1)) -
          Complex.exp (Complex.I *
            ↑(channelPhase B k (xp₂.fst 1 l) (xp₂.snd l) (xp₂.fst 2 l) (lam k) dBar m.1)) =
        Complex.exp (Complex.I *
            ↑(betaSubcarrier B k * xp₁.fst 1 l +
              gammaAntenna dBar (lam k) m.1 * Real.sin (xp₁.fst 2 l))) *
          (Complex.exp (Complex.I * ↑((1 : ℝ) * xp₁.snd l)) -
           Complex.exp (Complex.I * ↑((1 : ℝ) * xp₂.snd l))) := by
      rw [channelPhase_eq_beta_gamma, channelPhase_eq_beta_gamma, ← hτ, ← hθ, mul_sub,
        ← Complex.exp_add, ← Complex.exp_add]
      push_cast; ring_nf
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, PiLp.sub_apply]
    simpa using norm_cexp_I_mul_sub_le 1 (xp₁.snd l) (xp₂.snd l)
  have hres := norm_antennaGrad_sub_of_exp_bound dBar B lam s y k m hα_bd hα hθ
    (xp₁.snd - xp₂.snd) 1 zero_le_one hexp
  dsimp only at hres
  refine hres.trans_eq ?_
  rw [antennaGradPhiLipConst_apply]; dsimp only; ring

/-! ### Joint Lipschitz Continuity of `antennaGrad` and `uplinkLSGrad` -/

/-- Explicit joint Lipschitz constant of `antennaGrad` on gain-bounded uplink parameters. -/
def antennaGradLipConst (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) : ℝ :=
  antennaGradAlphaLipConst L dBar B lam s y k m B_α +
    antennaGradTauLipConst L dBar B lam s y k m B_α +
    antennaGradThetaLipConst L dBar B lam s y k m B_α +
    antennaGradPhiLipConst L dBar B lam s y k m B_α

/-- Definitional unfolding of `antennaGradLipConst`. -/
theorem antennaGradLipConst_def (L : ℕ) {M K : ℕ} :
    (antennaGradLipConst L (M := M) (K := K)) = fun dBar B lam s y k m B_α ↦
      antennaGradAlphaLipConst L dBar B lam s y k m B_α +
        antennaGradTauLipConst L dBar B lam s y k m B_α +
        antennaGradThetaLipConst L dBar B lam s y k m B_α +
        antennaGradPhiLipConst L dBar B lam s y k m B_α := by rfl

/-- Evaluation of `antennaGradLipConst`. -/
@[simp, grind =]
theorem antennaGradLipConst_apply (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    antennaGradLipConst L dBar B lam s y k m B_α =
      antennaGradAlphaLipConst L dBar B lam s y k m B_α +
        antennaGradTauLipConst L dBar B lam s y k m B_α +
        antennaGradThetaLipConst L dBar B lam s y k m B_α +
        antennaGradPhiLipConst L dBar B lam s y k m B_α := by rfl

/-- `antennaGradLipConst` is nonnegative. -/
theorem antennaGradLipConst_nonneg (L : ℕ) {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (B_α : ℝ) :
    0 ≤ antennaGradLipConst L dBar B lam s y k m B_α := by
  rw [antennaGradLipConst_apply]
  have := antennaGradAlphaLipConst_nonneg L dBar B lam s y k m B_α
  have := antennaGradTauLipConst_nonneg L dBar B lam s y k m B_α
  have := antennaGradThetaLipConst_nonneg L dBar B lam s y k m B_α
  have := antennaGradPhiLipConst_nonneg L dBar B lam s y k m B_α
  linarith

/-- Joint Lipschitz bound for `antennaGrad` on gain-bounded uplink parameters
`{xp | ∀ l, |xp.fst 0 l| ≤ B_α}`. -/
theorem norm_antennaGrad_sub_le {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) {B_α : ℝ}
    {xp₁ xp₂ : UplinkParam L}
    (hα₁ : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α) :
    ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
      antennaGradLipConst L dBar B lam s y k m B_α * ‖xp₁ - xp₂‖ := by
  let p₁ : UplinkParam L :=
    WithLp.toLp 2 (WithLp.toLp 2 ![xp₂.fst 0, xp₁.fst 1, xp₁.fst 2], xp₁.snd)
  let p₂ : UplinkParam L :=
    WithLp.toLp 2 (WithLp.toLp 2 ![xp₂.fst 0, xp₂.fst 1, xp₁.fst 2], xp₁.snd)
  let p₃ : UplinkParam L :=
    WithLp.toLp 2 (WithLp.toLp 2 ![xp₂.fst 0, xp₂.fst 1, xp₂.fst 2], xp₁.snd)
  have h1 := norm_antennaGrad_sub_alpha_le dBar B lam s y k m hα₁
    (xp₂ := p₁) hα₂ rfl rfl rfl
  have h2 := norm_antennaGrad_sub_tau_le dBar B lam s y k m
    (xp₁ := p₁) (xp₂ := p₂) hα₂ rfl rfl rfl
  have h3 := norm_antennaGrad_sub_theta_le dBar B lam s y k m
    (xp₁ := p₂) (xp₂ := p₃) hα₂ rfl rfl rfl
  have h4 := norm_antennaGrad_sub_phi_le dBar B lam s y k m
    (xp₁ := p₃) (xp₂ := xp₂) hα₂ rfl rfl rfl
  have htri :
      ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖ ≤
        ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m p₁‖ +
        ‖antennaGrad dBar B lam s y k m p₁ - antennaGrad dBar B lam s y k m p₂‖ +
        ‖antennaGrad dBar B lam s y k m p₂ - antennaGrad dBar B lam s y k m p₃‖ +
        ‖antennaGrad dBar B lam s y k m p₃ - antennaGrad dBar B lam s y k m xp₂‖ := by
    calc
      ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m xp₂‖
          ≤ ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m p₁‖ +
            ‖antennaGrad dBar B lam s y k m p₁ - antennaGrad dBar B lam s y k m xp₂‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m p₁‖ +
          (‖antennaGrad dBar B lam s y k m p₁ - antennaGrad dBar B lam s y k m p₂‖ +
            ‖antennaGrad dBar B lam s y k m p₂ - antennaGrad dBar B lam s y k m xp₂‖) :=
            add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ ‖antennaGrad dBar B lam s y k m xp₁ - antennaGrad dBar B lam s y k m p₁‖ +
          (‖antennaGrad dBar B lam s y k m p₁ - antennaGrad dBar B lam s y k m p₂‖ +
            (‖antennaGrad dBar B lam s y k m p₂ - antennaGrad dBar B lam s y k m p₃‖ +
              ‖antennaGrad dBar B lam s y k m p₃ - antennaGrad dBar B lam s y k m xp₂‖)) :=
            add_le_add le_rfl (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ = _ := by ring
  have hn0 : ‖xp₁.fst 0 - xp₂.fst 0‖ ≤ ‖xp₁ - xp₂‖ :=
    (norm_freq_coord_le (xp₁ - xp₂).fst 0).trans (norm_fst_le (xp₁ - xp₂))
  have hn1 : ‖xp₁.fst 1 - xp₂.fst 1‖ ≤ ‖xp₁ - xp₂‖ :=
    (norm_freq_coord_le (xp₁ - xp₂).fst 1).trans (norm_fst_le (xp₁ - xp₂))
  have hn2 : ‖xp₁.fst 2 - xp₂.fst 2‖ ≤ ‖xp₁ - xp₂‖ :=
    (norm_freq_coord_le (xp₁ - xp₂).fst 2).trans (norm_fst_le (xp₁ - xp₂))
  have hn3 : ‖xp₁.snd - xp₂.snd‖ ≤ ‖xp₁ - xp₂‖ := norm_snd_le (xp₁ - xp₂)
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hn0
    (antennaGradAlphaLipConst_nonneg L dBar B lam s y k m B_α))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hn1
    (antennaGradTauLipConst_nonneg L dBar B lam s y k m B_α))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left hn2
    (antennaGradThetaLipConst_nonneg L dBar B lam s y k m B_α))
  have h4' := h4.trans (mul_le_mul_of_nonneg_left hn3
    (antennaGradPhiLipConst_nonneg L dBar B lam s y k m B_α))
  rw [antennaGradLipConst_apply]
  linarith

/-- Explicit global Lipschitz constant of `uplinkLSGrad` on gain-bounded uplink parameters
across an arbitrary finite subcarrier subset `K_up`. -/
def uplinkLSGradLipConst (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ) : ℝ :=
  ∑ k : K_up, ∑ m : Fin M, antennaGradLipConst L dBar B lam s (y k) k.1 m B_α

/-- Definitional unfolding of `uplinkLSGradLipConst`. -/
theorem uplinkLSGradLipConst_def (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLSGradLipConst L (M := M) K_up) = fun dBar B lam s y B_α ↦
      ∑ k : K_up, ∑ m : Fin M, antennaGradLipConst L dBar B lam s (y k) k.1 m B_α := by rfl

/-- Evaluation of `uplinkLSGradLipConst`. -/
@[simp, grind =]
theorem uplinkLSGradLipConst_apply (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ) :
    uplinkLSGradLipConst L K_up dBar B lam s y B_α =
      ∑ k : K_up, ∑ m : Fin M, antennaGradLipConst L dBar B lam s (y k) k.1 m B_α := by rfl

/-- `uplinkLSGradLipConst` is nonnegative. -/
theorem uplinkLSGradLipConst_nonneg (L : ℕ) {M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ) :
    0 ≤ uplinkLSGradLipConst L K_up dBar B lam s y B_α := by
  rw [uplinkLSGradLipConst_apply]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦
    antennaGradLipConst_nonneg L dBar B lam s (y k) k.1 m B_α

/-- Explicit Lipschitz continuity bound for `uplinkLSGrad` on `{xp | ∀ l, |xp.fst 0 l| ≤ B_α}`
with constant `uplinkLSGradLipConst`. -/
theorem norm_uplinkLSGrad_sub_le_const {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ)
    (xp₁ xp₂ : UplinkParam L)
    (hα₁ : ∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) (hα₂ : ∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α) :
    ‖uplinkLSGrad K_up dBar B lam s y xp₁ - uplinkLSGrad K_up dBar B lam s y xp₂‖ ≤
      uplinkLSGradLipConst L K_up dBar B lam s y B_α * ‖xp₁ - xp₂‖ := by
  simp_rw [uplinkLSGrad_apply, uplinkLSGradLipConst_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    norm_antennaGrad_sub_le dBar B lam s (y k) k.1 m hα₁ hα₂)

/-- Existence of a nonnegative Lipschitz constant for `uplinkLSGrad` on gain-bounded uplink
parameters `{xp | ∀ l, |xp.fst 0 l| ≤ B_α}` for arbitrary finite subcarrier sets `K_up`. -/
theorem norm_uplinkLSGrad_sub_le {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ) :
    ∃ lamJ ≥ 0, ∀ xp₁ xp₂ : UplinkParam L,
      (∀ l : Fin L, |xp₁.fst 0 l| ≤ B_α) → (∀ l : Fin L, |xp₂.fst 0 l| ≤ B_α) →
      ‖uplinkLSGrad K_up dBar B lam s y xp₁ - uplinkLSGrad K_up dBar B lam s y xp₂‖ ≤
        lamJ * ‖xp₁ - xp₂‖ :=
  ⟨uplinkLSGradLipConst L K_up dBar B lam s y B_α,
    uplinkLSGradLipConst_nonneg L K_up dBar B lam s y B_α,
    fun xp₁ xp₂ hα₁ hα₂ ↦
      norm_uplinkLSGrad_sub_le_const K_up dBar B lam s y B_α xp₁ xp₂ hα₁ hα₂⟩

end

end Papers.arxiv_2203_04935
