module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.AuxiliaryH
public import Papers.arxiv_2207_00926.Moments

import Papers.arxiv_2207_00926.CovarianceSigns
import Papers.arxiv_2207_00926.BivariateExpansions
import Papers.arxiv_2207_00926.CumulantMoments
import Papers.arxiv_2207_00926.CovarianceBounds
import Papers.arxiv_2207_00926.FourthMomentsVariance
import Papers.arxiv_2207_00926.FourthMomentsDegree
import Papers.arxiv_2207_00926.FourthMomentsSums
import Papers.arxiv_2207_00926.FourthMomentsBounds
import PaperLib.Probability.Concentration.GaussianHolder
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-!
# Unscaled Moment and Tail Concentration Bounds for Theorem 1 (`arXiv:2207.00926v1`)

This module establishes the fourth-moment, mixed-product, and tail-concentration estimates needed
to prove Theorem 1 and Corollary 1 (`FDP-JASA.tex:191-240`, `Supp.tex:835-896`) without any
lower-fraction assumption on `p0 / p`:

1. **`scaled_RBar_fourth_isLittleO`**: proves
   `((p0 / p)^2 * E[(RBar - expRBar)^4]) =o[atTop] Var[mTerm]` under the hypotheses of Theorem 1.
2. **`cross_VBar_RBar_sq_isLittleO`**: proves
   `E[(VBar - expVBar)^2 * (RBar - expRBar)^2] =o[atTop] Var[mTerm]` by combining the sharp `H0`
   fourth-moment bound `E[(VBar - expVBar)^4] ≤ O((p0 / p)^2 * (S0 + p0) / p^2)` with Young's
   inequality and `scaled_RBar_fourth_isLittleO`.
3. **`measureReal_RBar_lt_half_mul_p_sq_tendsto_zero`**: proves
   `p^2 * P(RBar < t / 2) → 0` via the Chen–Goldstein–Shao correlated Gaussian Hoeffding–Chernoff
   bound (`HasLaw.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian`) under weak
   dependence `∑ |σ_{ij}| = O(p^{2 - δ})`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Matrix Finset NNReal

namespace Papers.arxiv_2207_00926

/-! ### Scaled Fourth-Moment and Cross-Moment Asymptotics -/

section ScaledFourthMomentBounds

private lemma isLittleO_sq_of_cond0_unscaled {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hcond0 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ)) :
    (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =o[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 : ℕ) := by
  have hrpow : (fun p : ℕ => (p : ℝ) ^ (2 - δ)) =o[atTop] fun p : ℕ => (p : ℝ) ^ (2 : ℕ) := by
    refine isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with p hp h0
      exact absurd h0 (pow_ne_zero 2 (Nat.cast_pos.mpr (by omega)).ne')
    · have htend : Tendsto (fun p : ℕ => (p : ℝ) ^ (-δ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp_pos]
      ring_nf
  exact hcond0.trans_isLittleO hrpow

private lemma isBigO_of_nonneg_le_unscaled {f g : ℕ → ℝ} (C : ℝ)
    (hf : ∀ᶠ p in atTop, 0 ≤ f p) (hg : ∀ᶠ p in atTop, 0 ≤ g p)
    (hle : ∀ᶠ p in atTop, f p ≤ C * g p) :
    f =O[atTop] g := by
  refine IsBigO.of_bound C ?_
  filter_upwards [hf, hg, hle] with p hfp hgp hle'
  rw [Real.norm_of_nonneg hfp, Real.norm_of_nonneg hgp]
  exact hle'

private lemma isLittleO_of_nonneg_le_unscaled {f g h : ℕ → ℝ}
    (hf : ∀ᶠ p in atTop, 0 ≤ f p) (hg : ∀ᶠ p in atTop, 0 ≤ g p)
    (hle : ∀ᶠ p in atTop, f p ≤ g p) (ho : g =o[atTop] h) :
    f =o[atTop] h :=
  (isBigO_of_nonneg_le_unscaled 1 hf hg (hle.mono fun _ h => by linarith)).trans_isLittleO ho

private lemma sum_offDiag_subset_le_unscaled {p : ℕ} (S : Finset (Fin p))
    (f : Fin p → Fin p → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then f i j else 0) ≤
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then f i j else 0 := by
  have hinner : ∀ i : Fin p, (∑ j ∈ S, if i ≠ j then f i j else 0) ≤
      ∑ j : Fin p, if i ≠ j then f i j else 0 := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      split_ifs <;> [exact hf _ _; exact le_rfl]
  exact (Finset.sum_le_sum fun i _ => hinner i).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hf _ _; exact le_rfl])

private lemma abs_I11_le_H1_unscaled {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    |∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0| ≤
      dCoef1Bound ^ 2 * ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then |Sigma i j| else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, abs_mul]
    have h1 := abs_dCoef1_le t (μ i)
    have h2 := abs_dCoef1_le t (μ j)
    have hb := dCoef1Bound_nonneg
    have hs := abs_nonneg (Sigma i j)
    calc |dCoef1 t (μ i)| * |dCoef1 t (μ j)| * |Sigma i j|
        ≤ dCoef1Bound * dCoef1Bound * |Sigma i j| := by gcongr
      _ = dCoef1Bound ^ 2 * |Sigma i j| := by ring

private lemma fourth_moment_VCount_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ ω, (VCount t μ (Z ω) - ∫ ω', VCount t μ (Z ω') ∂P) ^ 4 ∂P ≤
      3 * fourthMomentConst * (p0 μ : ℝ) ^ 2 *
        ((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) := by
  have h4 := abs_fourth_moment_sum_le hZ hSigma hdiag ht (H0 μ)
  have hV_eq : ∀ ω, VCount t μ (Z ω) = ∑ i ∈ H0 μ, testInd t (Z ω) i :=
    fun ω => VCount_def t μ (Z ω)
  have hemp : H0 μ ∩ H1 μ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_H0_H1 μ)
  simp_rw [hV_eq]
  rw [hemp, ← p0_def] at h4
  simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, add_zero, zero_add] at h4
  set S0 : ℝ := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
  set S4_0 : ℝ := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0
  set D3_0 : ℝ := ∑ i ∈ H0 μ, (∑ j ∈ (H0 μ).erase i, |Sigma i j|) ^ 3
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hD3_nn : 0 ≤ D3_0 := Finset.sum_nonneg fun _ _ => by positivity
  have hS4_le_S0 : S4_0 ≤ S0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hs := abs_sigma_le_one hSigma hdiag i j
      have hsq : Sigma i j ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (Sigma i j)]
      nlinarith [sq_nonneg (Sigma i j)]
  have hD3_le : D3_0 ≤ (p0 μ : ℝ) ^ 2 * S0 := by
    have hcs := sum_cube_abs_offDiag_sq_le (H0 μ) Sigma
    rw [← p0_def] at hcs
    have hsq_le : D3_0 ^ 2 ≤ ((p0 μ : ℝ) ^ 2 * S0) ^ 2 := by
      calc D3_0 ^ 2 ≤ (p0 μ : ℝ) ^ 4 * S0 * S4_0 := hcs
        _ ≤ (p0 μ : ℝ) ^ 4 * S0 * S0 :=
            mul_le_mul_of_nonneg_left hS4_le_S0 (mul_nonneg (by positivity) hS0_nn)
        _ = ((p0 μ : ℝ) ^ 2 * S0) ^ 2 := by ring
    have hrhs_nn : 0 ≤ (p0 μ : ℝ) ^ 2 * S0 := mul_nonneg (sq_nonneg _) hS0_nn
    nlinarith [Real.sqrt_le_sqrt hsq_le, Real.sqrt_sq hD3_nn, Real.sqrt_sq hrhs_nn]
  have hp0_S0_le : (p0 μ : ℝ) * S0 ≤ (p0 μ : ℝ) ^ 2 * S0 ∧
      (p0 μ : ℝ) ^ 2 ≤ (p0 μ : ℝ) ^ 2 * (p0 μ : ℝ) := by
    by_cases hp0 : p0 μ = 0
    · simp [hp0]
    · have hp0_ge : (1 : ℝ) ≤ p0 μ := by exact_mod_cast Nat.pos_of_ne_zero hp0
      have hp0_sq : (p0 μ : ℝ) ≤ (p0 μ : ℝ) ^ 2 := by nlinarith
      exact ⟨mul_le_mul_of_nonneg_right hp0_sq hS0_nn,
        le_mul_of_one_le_right (sq_nonneg _) hp0_ge⟩
  have hp0_S4_le : (p0 μ : ℝ) ^ 2 * S4_0 ≤ (p0 μ : ℝ) ^ 2 * S0 :=
    mul_le_mul_of_nonneg_left hS4_le_S0 (sq_nonneg _)
  have hsum_le : D3_0 + (p0 μ : ℝ) ^ 2 * S4_0 + (p0 μ : ℝ) * S0 + (p0 μ : ℝ) ^ 2 ≤
      3 * (p0 μ : ℝ) ^ 2 * (S0 + (p0 μ : ℝ)) := by
    nlinarith [hD3_le, hp0_S4_le, hp0_S0_le.1, hp0_S0_le.2, sq_nonneg (p0 μ : ℝ)]
  exact h4.trans ((mul_le_mul_of_nonneg_left hsum_le fourthMomentConst_pos.le).trans_eq (by ring))

private lemma fourth_moment_VBar_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 0 < p) {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ ω, (VBar t μ (Z ω) - expVBar t μ) ^ 4 ∂P ≤
      3 * fourthMomentConst * ((p0 μ : ℝ) / (p : ℝ)) ^ 2 *
        (((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) /
          (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [expVBar_eq_integral hZ hSigma hdiag ht]
  have hpt : ∀ ω, (VBar t μ (Z ω) - ∫ ω', VBar t μ (Z ω') ∂P) ^ 4 =
      ((p : ℝ) ^ 4)⁻¹ * (VCount t μ (Z ω) - ∫ ω', VCount t μ (Z ω') ∂P) ^ 4 := fun ω => by
    simp_rw [VBar_def, integral_div]
    rw [← sub_div, div_pow, div_eq_inv_mul]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hV := mul_le_mul_of_nonneg_left (fourth_moment_VCount_le hZ hSigma hdiag ht)
    (inv_nonneg.mpr (pow_nonneg hp_pos.le 4))
  refine hV.trans_eq ?_
  field_simp [hp_pos.ne']

/-- Without any lower-fraction assumption on `p0 / p`,
`((p0 / p)^2 * E[(RBar - expRBar)^4]) =o[atTop] Var[mTerm]` under the hypotheses of Theorem 1. -/
theorem scaled_RBar_fourth_isLittleO {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)} {μ : ∀ p, EuclideanSpace ℝ (Fin p)}
    {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ))
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond2 : ∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ))
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ))) :
    (fun p : ℕ => ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 *
        ∫ ω, (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 ∂P p) =o[atTop]
      fun p : ℕ => Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  obtain ⟨δ, hδ, hcond0_b⟩ := hcond0
  obtain ⟨C, hC, hcond2_ev⟩ := hcond2
  obtain ⟨c_low, hc_low, hvar_m⟩ :=
    var_mTerm_lower_unscaled ht hZ hSigma hdiag hp1_pos h_ratio hcond1 hcond3
  set Target : ℕ → ℝ := fun p => Var[fun ω => mTerm t (μ p) (Z p ω); P p]
  set S0 : ℕ → ℝ := fun p =>
    ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0
  set Q0 : ℕ → ℝ := fun p => (S0 p + (p0 (μ p) : ℝ)) / (p : ℝ) ^ 2
  set QS : ℕ → ℝ := fun p =>
    (p0 (μ p) : ℝ) ^ 2 * Var[fun ω => SCount t (μ p) (Z p ω); P p] / (p : ℝ) ^ 4
  set D3 : ℕ → ℝ := fun p => ∑ i : Fin p, (∑ j ∈ Finset.univ.erase i, |Sigma p i j|) ^ 3
  set S4 : ℕ → ℝ := fun p => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0
  set S2 : ℕ → ℝ := fun p => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 2 else 0
  set H1abs : ℕ → ℝ := fun p =>
    ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then |Sigma p i j| else 0
  set I11 : ℕ → ℝ := fun p => ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p),
    if i ≠ j then dCoef1 t (μ p i) * dCoef1 t (μ p j) * Sigma p i j else 0
  set I22 : ℕ → ℝ := fun p => ∑ k : Fin p, ∑ l : Fin p,
    if k ≠ l then dCoef2 t (μ p k) * dCoef2 t (μ p l) * Sigma p k l ^ 2 else 0
  set I23 : ℕ → ℝ := fun p => (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
    if i ≠ j then dCoef3 t (μ p i) * dCoef3 t (μ p j) * Sigma p i j ^ 3 else 0
  have hS0_nn : ∀ p, 0 ≤ S0 p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hQ0_nn : ∀ p, 0 ≤ Q0 p := fun p =>
    div_nonneg (add_nonneg (hS0_nn p) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hQS_nn : ∀ p, 0 ≤ QS p := fun p =>
    div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (by positivity)
  have hTarget_nn : ∀ᶠ p in atTop, 0 ≤ Target p :=
    Eventually.of_forall fun _ => variance_nonneg _ _
  have hQ_O_Target : (fun p => Q0 p + QS p) =O[atTop] Target :=
    isBigO_of_nonneg_le_unscaled c_low⁻¹
      (Eventually.of_forall fun p => add_nonneg (hQ0_nn p) (hQS_nn p)) hTarget_nn (by
        filter_upwards [hvar_m] with p hvm
        calc Q0 p + QS p = c_low⁻¹ * (c_low * (Q0 p + QS p)) := by field_simp [hc_low.ne']
          _ ≤ c_low⁻¹ * Target p := mul_le_mul_of_nonneg_left hvm (inv_nonneg.mpr hc_low.le))
  have hQ0_O_Target : Q0 =O[atTop] Target :=
    (isBigO_of_nonneg_le_unscaled 1 (Eventually.of_forall hQ0_nn)
      (Eventually.of_forall fun p => add_nonneg (hQ0_nn p) (hQS_nn p))
      (Eventually.of_forall fun p => by linarith [hQS_nn p])).trans hQ_O_Target
  have hS4_nn : ∀ p, 0 ≤ S4 p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hS2_nn : ∀ p, 0 ≤ S2 p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hH1_nn : ∀ p, 0 ≤ H1abs p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hD3_nn : ∀ p, 0 ≤ D3 p := fun p => Finset.sum_nonneg fun _ _ => by positivity
  have hp0_le_p : ∀ p, (p0 (μ p) : ℝ) ≤ (p : ℝ) := fun p => by
    have hsum : (p0 (μ p) : ℝ) + (p1 (μ p) : ℝ) = (p : ℝ) := by
      exact_mod_cast p0_add_p1 (μ p)
    linarith [Nat.cast_nonneg (α := ℝ) (p1 (μ p))]
  have hS4_div_p2_o : (fun p : ℕ => S4 p / (p : ℝ) ^ 2) =o[atTop] Target := by
    have h1 : (fun p : ℕ => S4 p / (p : ℝ) ^ 2) =o[atTop] Q0 := by
      have hid := (isBigO_refl (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) atTop).mul_isLittleO hcond3
      exact hid.congr' (Eventually.of_forall fun p => by ring)
        (Eventually.of_forall fun p => by dsimp only [Q0]; ring)
    exact h1.trans_isBigO hQ0_O_Target
  have hcond0_sq := isLittleO_sq_of_cond0_unscaled hδ hcond0_b
  have hA_div_p2_o :
      ((fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| / (p : ℝ) ^ 2) =o[atTop]
        fun _ : ℕ => (1 : ℝ)) := by
    have hid := (isBigO_refl (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) atTop).mul_isLittleO hcond0_sq
    refine hid.congr' ?_ ?_
    · exact Eventually.of_forall fun p => by
        simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
    · filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      field_simp [hp_ne]
  have hI11_div_p2_o : (fun p : ℕ => |I11 p| / (p : ℝ) ^ 2) =o[atTop] fun _ : ℕ => (1 : ℝ) := by
    refine isLittleO_of_nonneg_le_unscaled
      (Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) (sq_nonneg _))
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          div_nonneg (abs_nonneg _) (sq_nonneg _)))
      (Eventually.of_forall fun p => by
        have h1 := abs_I11_le_H1_unscaled t (μ p) (Sigma p)
        have h2 : H1abs p ≤ ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| :=
          (sum_offDiag_subset_le_unscaled (H1 (μ p)) (fun i j => |Sigma p i j|)
            (fun _ _ => abs_nonneg _)).trans
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              split_ifs <;> [exact le_rfl; exact abs_nonneg _])
        have h3 : |I11 p| / (p : ℝ) ^ 2 ≤
            dCoef1Bound ^ 2 * ((∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) / (p : ℝ) ^ 2) := by
          calc |I11 p| / (p : ℝ) ^ 2
              ≤ (dCoef1Bound ^ 2 * ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) / (p : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right
                  (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (sq_nonneg _)
            _ = dCoef1Bound ^ 2 *
                  ((∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) / (p : ℝ) ^ 2) := by ring
        refine h3.trans_eq ?_
        congr 1
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _)
      (hA_div_p2_o.const_mul_left _)
  have hterm_I11_I23 :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (3 * |I11 p| * |I23 p|)) =o[atTop]
        Target := by
    refine isLittleO_of_nonneg_le_unscaled
      (g := fun p : ℕ => ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2) *
        (S4 p / (p : ℝ) ^ 2))
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun p => mul_nonneg (by positivity)
        (div_nonneg (hS4_nn p) (sq_nonneg _)))
      (by
        filter_upwards [eventually_ge_atTop 1] with p hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hcheb := abs_I11_mul_I23_le (t := t) (μ p) (Sigma p)
        have hp0_sq : (p0 (μ p) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hp0_le_p p) 2
        calc ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (3 * |I11 p| * |I23 p|)
            ≤ ((p : ℝ) ^ 2 / (p : ℝ) ^ 6) *
                ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2 * (p : ℝ) ^ 2 * S4 p) :=
              mul_le_mul (div_le_div_of_nonneg_right hp0_sq (by positivity)) hcheb
                (by positivity) (by positivity)
          _ = ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2) * (S4 p / (p : ℝ) ^ 2) := by
              field_simp [hp_pos.ne'])
      (hS4_div_p2_o.const_mul_left ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2))
  have hterm_I11_rhs :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) *
        (|I11 p| * (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]))) =o[atTop]
        Target := by
    have hmul : (fun p : ℕ => (|I11 p| / (p : ℝ) ^ 2) * (2 * Q0 p + QS p)) =o[atTop] Target := by
      have h2Q : (fun p : ℕ => 2 * Q0 p + QS p) =O[atTop] Target :=
        (isBigO_of_nonneg_le_unscaled 2
          (Eventually.of_forall fun p => add_nonneg (mul_nonneg zero_le_two (hQ0_nn p)) (hQS_nn p))
          (Eventually.of_forall fun p => add_nonneg (hQ0_nn p) (hQS_nn p))
          (Eventually.of_forall fun p => by linarith [hQS_nn p])).trans hQ_O_Target
      exact (hI11_div_p2_o.mul_isBigO h2Q).congr' (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun p => one_mul _)
    refine isLittleO_of_nonneg_le_unscaled
      (Eventually.of_forall fun p => mul_nonneg (by positivity)
        (mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg (hS0_nn p) (Nat.cast_nonneg _))
          (variance_nonneg _ _))))
      (Eventually.of_forall fun p => mul_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))
        (add_nonneg (mul_nonneg zero_le_two (hQ0_nn p)) (hQS_nn p)))
      (by
        filter_upwards [eventually_ge_atTop 1] with p hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hp0_sq : (p0 (μ p) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hp0_le_p p) 2
        have hp0_mul : (p0 (μ p) : ℝ) ^ 2 * (p : ℝ) ≤ (p0 (μ p) : ℝ) * (p : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left (hp0_le_p p)
            (mul_nonneg (Nat.cast_nonneg (p0 (μ p))) hp_pos.le)
          linarith
        have hinner : ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 4) *
              (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]) ≤
            2 * Q0 p + QS p := by
          have hs0 : (p0 (μ p) : ℝ) ^ 2 * S0 p / (p : ℝ) ^ 4 ≤ S0 p / (p : ℝ) ^ 2 := by
            calc (p0 (μ p) : ℝ) ^ 2 * S0 p / (p : ℝ) ^ 4
                ≤ ((p : ℝ) ^ 2 * S0 p) / (p : ℝ) ^ 4 :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hp0_sq (hS0_nn p)) (by positivity)
              _ = S0 p / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
          have hp_part : (p0 (μ p) : ℝ) ^ 2 * (p : ℝ) / (p : ℝ) ^ 4 ≤
              (p0 (μ p) : ℝ) / (p : ℝ) ^ 2 := by
            calc (p0 (μ p) : ℝ) ^ 2 * (p : ℝ) / (p : ℝ) ^ 4
                ≤ ((p0 (μ p) : ℝ) * (p : ℝ) ^ 2) / (p : ℝ) ^ 4 :=
                  div_le_div_of_nonneg_right hp0_mul (by positivity)
              _ = (p0 (μ p) : ℝ) / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
          have hsplit : ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 4) *
                (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]) =
              (p0 (μ p) : ℝ) ^ 2 * S0 p / (p : ℝ) ^ 4 +
                (p0 (μ p) : ℝ) ^ 2 * (p : ℝ) / (p : ℝ) ^ 4 + QS p := by
            dsimp only [QS]; ring
          have hQ0_split : Q0 p = S0 p / (p : ℝ) ^ 2 + (p0 (μ p) : ℝ) / (p : ℝ) ^ 2 :=
            add_div _ _ _
          have hp0_nn : (0 : ℝ) ≤ (p0 (μ p) : ℝ) / (p : ℝ) ^ 2 := by positivity
          have hs0_nn : 0 ≤ S0 p / (p : ℝ) ^ 2 := div_nonneg (hS0_nn p) (sq_nonneg _)
          linarith
        calc ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) *
              (|I11 p| * (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]))
            = (|I11 p| / (p : ℝ) ^ 2) * (((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 4) *
                (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p])) := by
              field_simp [hp_pos.ne']
          _ ≤ (|I11 p| / (p : ℝ) ^ 2) * (2 * Q0 p + QS p) :=
              mul_le_mul_of_nonneg_left hinner (div_nonneg (abs_nonneg _) (sq_nonneg _)))
      hmul
  have hI11_le_p2 : ∀ p, |I11 p| ≤ dCoef1Bound ^ 2 * (p : ℝ) ^ 2 := fun p => by
    refine (abs_I11_le_H1_unscaled t (μ p) (Sigma p)).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    calc H1abs p ≤ ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma p i j| else 0 :=
          sum_offDiag_subset_le_unscaled (H1 (μ p)) (fun i j => |Sigma p i j|)
            (fun _ _ => abs_nonneg _)
      _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            split_ifs <;> [exact abs_sigma_le_one (hSigma p) (hdiag p) i j; exact zero_le_one]
      _ = (p : ℝ) ^ 2 := by simp [sq]
  have hterm_I11_S4 :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (|I11 p| * S4 p)) =o[atTop] Target := by
    refine isLittleO_of_nonneg_le_unscaled (Eventually.of_forall fun p =>
        mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hS4_nn p)))
      (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _)
        (div_nonneg (hS4_nn p) (sq_nonneg _)))
      (by
        filter_upwards [eventually_ge_atTop 1] with p hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hp0_sq : (p0 (μ p) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hp0_le_p p) 2
        calc ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (|I11 p| * S4 p)
            ≤ ((p : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((dCoef1Bound ^ 2 * (p : ℝ) ^ 2) * S4 p) :=
              mul_le_mul (div_le_div_of_nonneg_right hp0_sq (by positivity))
                (mul_le_mul_of_nonneg_right (hI11_le_p2 p) (hS4_nn p))
                (mul_nonneg (abs_nonneg _) (hS4_nn p)) (by positivity)
          _ = dCoef1Bound ^ 2 * (S4 p / (p : ℝ) ^ 2) := by field_simp [hp_pos.ne'])
      (hS4_div_p2_o.const_mul_left _)
  set Ku : ℝ := 7 * (1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) +
    7 + (1 / 2 : ℝ) * dCoef2Bound ^ 2 / C
  have hKu_nn : 0 ≤ Ku := by
    dsimp only [Ku]
    have hb := bivariateExpandConst_pos.le
    positivity
  have hlead_o :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) *
        |3 * I11 p ^ 2 + 3 * I11 p * I22 p|) =o[atTop] Target := by
    set g_lead : ℕ → ℝ := fun p =>
      ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (3 * |I11 p| * |I23 p|) +
        (3 * Ku) * (((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) *
          (|I11 p| * (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]))) +
        (6 * bivariateExpandConst) * (((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (|I11 p| * S4 p))
    refine isLittleO_of_nonneg_le_unscaled (g := g_lead)
      (Eventually.of_forall fun _ => mul_nonneg (by positivity) (abs_nonneg _))
      (Eventually.of_forall fun p => by
        dsimp only [g_lead]
        have hs0 := hS0_nn p
        have hs4 := hS4_nn p
        have hvs := variance_nonneg (fun ω => SCount t (μ p) (Z p ω)) (P p)
        have hb := bivariateExpandConst_pos.le
        positivity)
      (by
        filter_upwards [hcond2_ev] with p hc2
        have hbd := abs_I11_add_I22_le_unscaled ht hC (hZ p) (hSigma p) (hdiag p) hc2
        change ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * |3 * I11 p ^ 2 + 3 * I11 p * I22 p| ≤
          g_lead p
        have hbd' : |I11 p + I22 p| ≤
            |I23 p| + Ku * (S0 p + (p : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]) +
              2 * bivariateExpandConst * S4 p := hbd
        have heq : |3 * I11 p ^ 2 + 3 * I11 p * I22 p| = 3 * |I11 p| * |I11 p + I22 p| := by
          rw [show 3 * I11 p ^ 2 + 3 * I11 p * I22 p = 3 * I11 p * (I11 p + I22 p) by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbd' (by positivity : 0 ≤ 3 * |I11 p|))
          (by positivity : 0 ≤ (p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6)
        refine hmul.trans_eq ?_
        dsimp only [g_lead]
        ring)
      ((hterm_I11_I23.add (hterm_I11_rhs.const_mul_left (3 * Ku))).add
        (hterm_I11_S4.const_mul_left (6 * bivariateExpandConst)))
  have hterm_D3 :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * D3 p) =o[atTop] Target := by
    have hsq_o :
        (fun p : ℕ => (((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * D3 p) ^ 2) =o[atTop]
          fun p : ℕ => Target p ^ 2 := by
      have hprod_o : (fun p : ℕ => (2 + 2 / C) * (Q0 p * (S4 p / (p : ℝ) ^ 2))) =o[atTop]
          fun p : ℕ => Target p ^ 2 :=
        ((hQ0_O_Target.mul_isLittleO hS4_div_p2_o).const_mul_left (2 + 2 / C)).congr'
          (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun p => (sq (Target p)).symm)
      refine isLittleO_of_nonneg_le_unscaled
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun p => mul_nonneg (by positivity)
          (mul_nonneg (hQ0_nn p) (div_nonneg (hS4_nn p) (sq_nonneg _))))
        (by
          filter_upwards [eventually_ge_atTop 1, hcond2_ev] with p hp hc2
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
          have hcs := sum_cube_abs_offDiag_sq_le Finset.univ (Sigma p)
          rw [Finset.card_univ, Fintype.card_fin] at hcs
          set S1 := ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0
          have hsplit := sum_offDiag_all_eq_split (μ p) (hSigma p)
          have hcross := sum_offDiag_H0_H1_sq_le (μ p) (hSigma p) (hdiag p)
          have hS1_le : S1 ≤ (S0 p + (p : ℝ)) / C := (le_div_iff₀ hC).mpr (by linarith)
          have hS2_le : S2 p ≤ (2 + 2 / C) * (S0 p + (p : ℝ)) := by
            have h1 : S2 p ≤ 2 * S0 p + 2 * S1 + (p : ℝ) := by linarith
            have h2 : 2 * S0 p + 2 * ((S0 p + (p : ℝ)) / C) + (p : ℝ) ≤
                (2 + 2 / C) * (S0 p + (p : ℝ)) := by
              have heq : (2 + 2 / C) * (S0 p + (p : ℝ)) =
                  2 * S0 p + 2 * ((S0 p + (p : ℝ)) / C) + (p : ℝ) + (p : ℝ) := by
                field_simp [hC.ne']; ring
              linarith
            linarith [mul_le_mul_of_nonneg_left hS1_le zero_le_two]
          have hp0_4_S0 : (p0 (μ p) : ℝ) ^ 4 * S0 p ≤ (p : ℝ) ^ 4 * S0 p :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (hp0_le_p p) 4) (hS0_nn p)
          have hp0_4_p : (p0 (μ p) : ℝ) ^ 4 * (p : ℝ) ≤ (p : ℝ) ^ 4 * (p0 (μ p) : ℝ) := by
            have hpow3 : (p0 (μ p) : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hp0_le_p p) 3
            calc (p0 (μ p) : ℝ) ^ 4 * (p : ℝ)
                = ((p0 (μ p) : ℝ) * (p : ℝ)) * (p0 (μ p) : ℝ) ^ 3 := by ring
              _ ≤ ((p0 (μ p) : ℝ) * (p : ℝ)) * (p : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_left hpow3 (by positivity)
              _ = (p : ℝ) ^ 4 * (p0 (μ p) : ℝ) := by ring
          have hp0_4_sum : (p0 (μ p) : ℝ) ^ 4 * (S0 p + (p : ℝ)) ≤
              (p : ℝ) ^ 4 * (S0 p + (p0 (μ p) : ℝ)) := by linarith
          calc (((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * D3 p) ^ 2
              = ((p0 (μ p) : ℝ) ^ 4 / (p : ℝ) ^ 12) * D3 p ^ 2 := by ring
            _ ≤ ((p0 (μ p) : ℝ) ^ 4 / (p : ℝ) ^ 12) * ((p : ℝ) ^ 4 * S2 p * S4 p) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
            _ = ((p0 (μ p) : ℝ) ^ 4 / (p : ℝ) ^ 8) * S2 p * S4 p := by
                field_simp [hp_pos.ne']
            _ ≤ ((p0 (μ p) : ℝ) ^ 4 / (p : ℝ) ^ 8) *
                  ((2 + 2 / C) * (S0 p + (p : ℝ))) * S4 p :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hS2_le (by positivity)) (hS4_nn p)
            _ = (2 + 2 / C) * (((p0 (μ p) : ℝ) ^ 4 * (S0 p + (p : ℝ))) / (p : ℝ) ^ 6) *
                  (S4 p / (p : ℝ) ^ 2) := by field_simp [hp_pos.ne']
            _ ≤ (2 + 2 / C) * (((p : ℝ) ^ 4 * (S0 p + (p0 (μ p) : ℝ))) / (p : ℝ) ^ 6) *
                  (S4 p / (p : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right hp0_4_sum (by positivity)) (by positivity))
                  (div_nonneg (hS4_nn p) (sq_nonneg _))
            _ = (2 + 2 / C) * (Q0 p * (S4 p / (p : ℝ) ^ 2)) := by
                dsimp only [Q0]; field_simp [hp_pos.ne'])
        hprod_o
    have hsqrt := hsq_o.sqrt (hTarget_nn.mono fun _ _ => sq_nonneg _)
    exact hsqrt.congr'
      (Eventually.of_forall fun p =>
        Real.sqrt_sq (mul_nonneg (by positivity) (hD3_nn p)))
      (hTarget_nn.mono fun p hp => Real.sqrt_sq hp)
  have hterm_p2S4 :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) ^ 2 * S4 p)) =o[atTop]
        Target := by
    refine isLittleO_of_nonneg_le_unscaled
      (Eventually.of_forall fun p => mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (hS4_nn p)))
      (Eventually.of_forall fun p => div_nonneg (hS4_nn p) (sq_nonneg _))
      (by
        filter_upwards [eventually_ge_atTop 1] with p hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hp0_sq : (p0 (μ p) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hp0_le_p p) 2
        calc ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) ^ 2 * S4 p)
            ≤ ((p : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) ^ 2 * S4 p) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hp0_sq (by positivity))
                (mul_nonneg (sq_nonneg _) (hS4_nn p))
          _ = S4 p / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne'])
      hS4_div_p2_o
  have hterm_pA :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) * (S2 p + H1abs p))) =o[atTop]
        Target := by
    have hAQ : (fun p : ℕ => 2 *
        (∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| / (p : ℝ) ^ 2) * Q0 p) =o[atTop] Target :=
      (((hA_div_p2_o.const_mul_left 2).mul_isBigO hQ0_O_Target).congr'
        (Eventually.of_forall fun p => by ring) (Eventually.of_forall fun p => one_mul _))
    refine isLittleO_of_nonneg_le_unscaled
      (Eventually.of_forall fun p => mul_nonneg (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hS2_nn p) (hH1_nn p))))
      (Eventually.of_forall fun p => mul_nonneg (mul_nonneg zero_le_two
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          div_nonneg (abs_nonneg _) (sq_nonneg _))) (hQ0_nn p))
      (by
        filter_upwards [eventually_ge_atTop 1] with p hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hS2_le : S2 p ≤ ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
            have hle := abs_sigma_le_one (hSigma p) (hdiag p) i j
            calc Sigma p i j ^ 2 = |Sigma p i j| * |Sigma p i j| := by rw [← sq_abs, sq]
              _ ≤ 1 * |Sigma p i j| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
              _ = |Sigma p i j| := one_mul _
        have hH1_le : H1abs p ≤ ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| :=
          (sum_offDiag_subset_le_unscaled (H1 (μ p)) (fun i j => |Sigma p i j|)
            (fun _ _ => abs_nonneg _)).trans
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              split_ifs <;> [exact le_rfl; exact abs_nonneg _])
        set A := ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|
        have hsum_le : S2 p + H1abs p ≤ 2 * A := by linarith
        have hp0_Q0 : (p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 3 ≤ Q0 p := by
          have hp0_mul : (p0 (μ p) : ℝ) ^ 2 ≤ (p0 (μ p) : ℝ) * (p : ℝ) := by
            have := mul_le_mul_of_nonneg_left (hp0_le_p p) (Nat.cast_nonneg (p0 (μ p)))
            linarith
          calc (p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 3
              ≤ ((p0 (μ p) : ℝ) * (p : ℝ)) / (p : ℝ) ^ 3 :=
                div_le_div_of_nonneg_right hp0_mul (by positivity)
            _ = (p0 (μ p) : ℝ) / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
            _ ≤ Q0 p := by
                dsimp only [Q0]
                exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (hS0_nn p)) (sq_nonneg _)
        have hA_eq : ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| / (p : ℝ) ^ 2 =
            A / (p : ℝ) ^ 2 := by
          dsimp only [A]
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => (Finset.sum_div _ _ _).symm
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) * (S2 p + H1abs p))
            ≤ ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) * (2 * A)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le hp_pos.le) (by positivity)
          _ = 2 * (A / (p : ℝ) ^ 2) * ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 3) := by
              field_simp [hp_pos.ne']
          _ ≤ 2 * (A / (p : ℝ) ^ 2) * Q0 p :=
              mul_le_mul_of_nonneg_left hp0_Q0 (by positivity)
          _ = 2 * (∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| / (p : ℝ) ^ 2) * Q0 p := by
              rw [hA_eq])
      hAQ
  have hterm_p2 :
      (fun p : ℕ => ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (p : ℝ) ^ 2) =o[atTop] Target := by
    have hinv_o : (fun p : ℕ => (p : ℝ)⁻¹) =o[atTop] fun _ : ℕ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinvQ : (fun p : ℕ => (p : ℝ)⁻¹ * Q0 p) =o[atTop] Target :=
      (hinv_o.mul_isBigO hQ0_O_Target).congr' (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => one_mul _)
    refine isLittleO_of_nonneg_le_unscaled
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun p => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hQ0_nn p))
      (by
        filter_upwards [eventually_ge_atTop 1] with p hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hp0_mul : (p0 (μ p) : ℝ) ^ 2 ≤ (p0 (μ p) : ℝ) * (p : ℝ) := by
          have := mul_le_mul_of_nonneg_left (hp0_le_p p) (Nat.cast_nonneg (p0 (μ p)))
          linarith
        calc ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (p : ℝ) ^ 2
            = (p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 4 := by field_simp [hp_pos.ne']
          _ ≤ ((p0 (μ p) : ℝ) * (p : ℝ)) / (p : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right hp0_mul (by positivity)
          _ = (p : ℝ)⁻¹ * ((p0 (μ p) : ℝ) / (p : ℝ) ^ 2) := by field_simp [hp_pos.ne']
          _ ≤ (p : ℝ)⁻¹ * Q0 p := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_add_of_nonneg_left (hS0_nn p)) (sq_nonneg _))
              (inv_nonneg.mpr hp_pos.le))
      hinvQ
  set g_all : ℕ → ℝ := fun p =>
    ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * |3 * I11 p ^ 2 + 3 * I11 p * I22 p| +
      fourthMomentConst * ((((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * D3 p +
        ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) ^ 2 * S4 p)) +
        ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * ((p : ℝ) * (S2 p + H1abs p)) +
        ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) * (p : ℝ) ^ 2)
  have hrem_all : g_all =o[atTop] Target := hlead_o.add
    ((((hterm_D3.add hterm_p2S4).add hterm_pA).add hterm_p2).const_mul_left fourthMomentConst)
  refine isLittleO_of_nonneg_le_unscaled (g := g_all)
    (Eventually.of_forall fun p =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity))
    (Eventually.of_forall fun p => by
      dsimp only [g_all]
      have hfc := fourthMomentConst_pos.le
      have hd3 := hD3_nn p
      have hs4 := hS4_nn p
      have hs2 := hS2_nn p
      have hh1 := hH1_nn p
      positivity)
    (by
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      rw [expRBar_eq_integral (hZ p) (hSigma p) (hdiag p) ht]
      have hpt : ∀ ω, (RBar t (Z p ω) - ∫ ω', RBar t (Z p ω') ∂P p) ^ 4 =
          ((p : ℝ) ^ 4)⁻¹ * (RCount t (Z p ω) - ∫ ω', RCount t (Z p ω') ∂P p) ^ 4 := fun ω => by
        simp_rw [RBar_def, integral_div]
        rw [← sub_div, div_pow, div_eq_inv_mul]
      simp_rw [hpt]
      rw [integral_const_mul]
      have h4 := abs_fourth_moment_sum_le (hZ p) (hSigma p) (hdiag p) ht Finset.univ
      have hR_eq : ∀ ω,
          RCount t (Z p ω) = ∑ i ∈ (Finset.univ : Finset (Fin p)), testInd t (Z p ω) i :=
        fun ω => RCount_def t (Z p ω)
      simp_rw [hR_eq]
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h4
      have h4' := h4.trans (add_le_add (le_abs_self (3 * I11 p ^ 2 + 3 * I11 p * I22 p)) le_rfl)
      have hscale : ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 *
          (((p : ℝ) ^ 4)⁻¹ * ∫ ω,
            ((∑ i : Fin p, testInd t (Z p ω) i) -
              ∫ ω', (∑ i : Fin p, testInd t (Z p ω') i) ∂P p) ^ 4 ∂P p) ≤
          ((p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6) *
            (|3 * I11 p ^ 2 + 3 * I11 p * I22 p| + fourthMomentConst *
              (D3 p + (p : ℝ) ^ 2 * S4 p + (p : ℝ) * S2 p +
                (p : ℝ) * H1abs p + (p : ℝ) ^ 2)) := by
        have hcoef : ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * ((p : ℝ) ^ 4)⁻¹ =
            (p0 (μ p) : ℝ) ^ 2 / (p : ℝ) ^ 6 := by field_simp [hp_pos.ne']
        rw [← mul_assoc, hcoef]
        exact mul_le_mul_of_nonneg_left h4' (by positivity)
      refine hscale.trans_eq ?_
      dsimp only [g_all]
      ring)
    hrem_all

/-- Without any lower-fraction assumption on `p0 / p`,
`E[(VBar - expVBar)^2 * (RBar - expRBar)^2] =o[atTop] Var[mTerm]` under the hypotheses of
Theorem 1. -/
theorem cross_VBar_RBar_sq_isLittleO {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)} {μ : ∀ p, EuclideanSpace ℝ (Fin p)}
    {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ))
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond2 : ∃ C > 0, ∀ᶠ (p : ℕ) in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ))
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ))) :
    (fun p : ℕ => ∫ ω, (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 2 *
        (RBar t (Z p ω) - expRBar t (μ p)) ^ 2 ∂P p) =o[atTop]
      fun p : ℕ => Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  have hR_o := scaled_RBar_fourth_isLittleO ht hZ hSigma hdiag hp1_pos h_ratio hcond0 hcond1
    hcond2 hcond3
  obtain ⟨c_low, hc_low, hvar_m⟩ :=
    var_mTerm_lower_unscaled ht hZ hSigma hdiag hp1_pos h_ratio hcond1 hcond3
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set K_V : ℝ := 3 * fourthMomentConst / c_low
  have hKV_pos : 0 < K_V := div_pos (mul_pos (by norm_num) fourthMomentConst_pos) hc_low
  set η : ℝ := ε / K_V
  have hη_pos : 0 < η := div_pos hε hKV_pos
  have hR_ev := hR_o.bound (mul_pos hε hη_pos)
  filter_upwards [eventually_ge_atTop 1, hvar_m, hR_ev] with p hp hvm hR_bd
  have _instP : IsProbabilityMeasure (P p) := (hZ p).isProbabilityMeasure
  have hTarget_nn : 0 ≤ Var[fun ω => mTerm t (μ p) (Z p ω); P p] := variance_nonneg _ _
  have hlhs_nn : 0 ≤ ∫ ω, (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 2 *
      (RBar t (Z p ω) - expRBar t (μ p)) ^ 2 ∂P p :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hTarget_nn]
  by_cases hp0_zero : p0 (μ p) = 0
  · have hH0 : H0 (μ p) = ∅ := Finset.card_eq_zero.mp (p0_def (μ p) ▸ hp0_zero)
    have hV0 : ∀ ω, VBar t (μ p) (Z p ω) = 0 := fun ω => by
      simp [VBar_def, VCount_def, hH0]
    have hev0 : expVBar t (μ p) = 0 := by simp [expVBar_def, hp0_zero]
    simp_rw [hV0, hev0]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      integral_zero]
    positivity
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp0_pos : (0 : ℝ) < p0 (μ p) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0_zero)
    have hv_m : AEMeasurable (fun ω => VBar t (μ p) (Z p ω) - expVBar t (μ p)) (P p) :=
      ((measurable_VBar t (μ p)).comp_aemeasurable (hZ p).aemeasurable).sub_const _
    have hr_m : AEMeasurable (fun ω => RBar t (Z p ω) - expRBar t (μ p)) (P p) :=
      ((measurable_RBar t).comp_aemeasurable (hZ p).aemeasurable).sub_const _
    have hv_bdd : ∀ ω, |VBar t (μ p) (Z p ω) - expVBar t (μ p)| ≤ 1 := fun ω => by
      have hv0 : 0 ≤ VBar t (μ p) (Z p ω) := div_nonneg (VCount_nonneg _ _ _) hp_pos.le
      have hv1 : VBar t (μ p) (Z p ω) ≤ 1 :=
        (div_le_one hp_pos).mpr ((VCount_le_RCount _ _ _).trans (RCount_le_card _ _))
      have hev0 : 0 ≤ expVBar t (μ p) := by
        rw [expVBar_def]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1.le) (Nat.cast_nonneg _)
      have hev1 : expVBar t (μ p) ≤ 1 := by
        rw [expVBar_def, div_le_one hp_pos]
        have hp0_le : (p0 (μ p) : ℝ) ≤ (p : ℝ) := by
          have hs : (p0 (μ p) : ℝ) + (p1 (μ p) : ℝ) = (p : ℝ) := by
            exact_mod_cast p0_add_p1 (μ p)
          linarith [Nat.cast_nonneg (α := ℝ) (p1 (μ p))]
        nlinarith [ht.2]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hr_bdd : ∀ ω, |RBar t (Z p ω) - expRBar t (μ p)| ≤ 1 := fun ω => by
      have hr0 : 0 ≤ RBar t (Z p ω) := div_nonneg (RCount_nonneg _ _) hp_pos.le
      have hr1 : RBar t (Z p ω) ≤ 1 := (div_le_one hp_pos).mpr (RCount_le_card _ _)
      have her0 : 0 ≤ expRBar t (μ p) := (ht.1.le).trans (expRBar_ge_t (by omega) ht (μ p))
      have her1 : expRBar t (μ p) ≤ 1 := by
        rw [expRBar_def, div_le_one hp_pos]
        have hs : (p0 (μ p) : ℝ) + (p1 (μ p) : ℝ) = (p : ℝ) := by
          exact_mod_cast p0_add_p1 (μ p)
        have hxi : xiBar t (μ p) ≤ 1 := by
          by_cases hp1z : p1 (μ p) = 0
          · simp [xiBar_def, hp1z]
          · exact (xiBar_lt_one ht (Nat.pos_of_ne_zero hp1z)).le
        calc (p0 (μ p) : ℝ) * t + (p1 (μ p) : ℝ) * xiBar t (μ p)
            ≤ (p0 (μ p) : ℝ) * 1 + (p1 (μ p) : ℝ) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_left hxi (Nat.cast_nonneg _))
          _ = (p : ℝ) := by linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hint_v4 : Integrable (fun ω => (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 4) (P p) :=
      Integrable.of_bound (hv_m.pow_const 4).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hv_bdd ω) 4).trans_eq (by norm_num))
    have hint_r4 : Integrable (fun ω => (RBar t (Z p ω) - expRBar t (μ p)) ^ 4) (P p) :=
      Integrable.of_bound (hr_m.pow_const 4).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hr_bdd ω) 4).trans_eq (by norm_num))
    have hint_cross : Integrable (fun ω => (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 2 *
        (RBar t (Z p ω) - expRBar t (μ p)) ^ 2) (P p) :=
      Integrable.of_bound ((hv_m.pow_const 2).mul (hr_m.pow_const 2)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hv_bdd ω) 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hr_bdd ω) 2
          exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq (by norm_num))
    have hyoung : ∀ ω,
        (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 2 *
            (RBar t (Z p ω) - expRBar t (μ p)) ^ 2 ≤
          ((η / 2) * ((p : ℝ) / (p0 (μ p) : ℝ)) ^ 2) *
              (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 4 +
            ((1 / (2 * η)) * ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2) *
              (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 := fun ω => by
      set u : ℝ := ((p : ℝ) / (p0 (μ p) : ℝ)) * (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 2
      set w : ℝ := ((p0 (μ p) : ℝ) / (p : ℝ)) * (RBar t (Z p ω) - expRBar t (μ p)) ^ 2
      have huw : u * w = (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 2 *
          (RBar t (Z p ω) - expRBar t (μ p)) ^ 2 := by
        dsimp only [u, w]
        field_simp [hp_pos.ne', hp0_pos.ne']
      have hsq : 0 ≤ (η * u - w) ^ 2 := sq_nonneg _
      have hy : u * w ≤ (η / 2) * u ^ 2 + (1 / (2 * η)) * w ^ 2 := by
        have hdiv : 2 * u * w ≤ η * u ^ 2 + w ^ 2 / η := by
          have h1 : 0 ≤ η ^ 2 * u ^ 2 - 2 * η * u * w + w ^ 2 := by linarith
          have h2 := div_nonneg h1 hη_pos.le
          have h3 : (η ^ 2 * u ^ 2 - 2 * η * u * w + w ^ 2) / η =
              η * u ^ 2 + w ^ 2 / η - 2 * u * w := by field_simp [hη_pos.ne']; ring
          linarith
        have h4 : (1 / (2 * η)) * w ^ 2 = (w ^ 2 / η) / 2 := by field_simp [hη_pos.ne']
        linarith
      rw [← huw]
      refine hy.trans_eq ?_
      dsimp only [u, w]
      ring
    have hint_rhs : Integrable (fun ω =>
        ((η / 2) * ((p : ℝ) / (p0 (μ p) : ℝ)) ^ 2) *
          (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 4 +
        ((1 / (2 * η)) * ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2) *
          (RBar t (Z p ω) - expRBar t (μ p)) ^ 4) (P p) :=
      (hint_v4.const_mul _).add (hint_r4.const_mul _)
    have hint_le := integral_mono hint_cross hint_rhs hyoung
    rw [integral_add (hint_v4.const_mul _) (hint_r4.const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    set Q0p : ℝ := ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
      (p0 (μ p) : ℝ)) / (p : ℝ) ^ 2
    have hQ0_le : Q0p ≤ Var[fun ω => mTerm t (μ p) (Z p ω); P p] / c_low := by
      have hqs_nn : 0 ≤ (p0 (μ p) : ℝ) ^ 2 *
          Var[fun ω => SCount t (μ p) (Z p ω); P p] / (p : ℝ) ^ 4 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (by positivity)
      rw [le_div_iff₀ hc_low, mul_comm]
      have h1 : c_low * Q0p ≤ c_low * (Q0p + (p0 (μ p) : ℝ) ^ 2 *
          Var[fun ω => SCount t (μ p) (Z p ω); P p] / (p : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hqs_nn) hc_low.le
      exact h1.trans hvm
    have hV4_bd := fourth_moment_VBar_le hp (hZ p) (hSigma p) (hdiag p) ht
    have hpart1 : ((η / 2) * ((p : ℝ) / (p0 (μ p) : ℝ)) ^ 2) *
        (∫ ω, (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 4 ∂P p) ≤
        (ε / 2) * Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
      have hfc_pos : 0 < fourthMomentConst := fourthMomentConst_pos
      calc ((η / 2) * ((p : ℝ) / (p0 (μ p) : ℝ)) ^ 2) *
              (∫ ω, (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 4 ∂P p)
          ≤ ((η / 2) * ((p : ℝ) / (p0 (μ p) : ℝ)) ^ 2) *
              (3 * fourthMomentConst * ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 * Q0p) :=
            mul_le_mul_of_nonneg_left hV4_bd (by positivity)
        _ = (η / 2) * (3 * fourthMomentConst * Q0p) := by
            field_simp [hp_pos.ne', hp0_pos.ne']
        _ ≤ (η / 2) * (3 * fourthMomentConst *
              (Var[fun ω => mTerm t (μ p) (Z p ω); P p] / c_low)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hQ0_le (by positivity))
              (by positivity)
        _ = (ε / 2) * Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
            dsimp only [η, K_V]
            field_simp [hc_low.ne', hfc_pos.ne']
    have hR4_nn : 0 ≤ ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 *
        ∫ ω, (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 ∂P p :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)
    rw [Real.norm_of_nonneg hR4_nn, Real.norm_of_nonneg hTarget_nn] at hR_bd
    have hpart2 : ((1 / (2 * η)) * ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2) *
        (∫ ω, (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 ∂P p) ≤
        (ε / 2) * Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
      calc ((1 / (2 * η)) * ((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2) *
              (∫ ω, (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 ∂P p)
          = (1 / (2 * η)) * (((p0 (μ p) : ℝ) / (p : ℝ)) ^ 2 *
              ∫ ω, (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 ∂P p) := by ring
        _ ≤ (1 / (2 * η)) * ((ε * η) * Var[fun ω => mTerm t (μ p) (Z p ω); P p]) :=
            mul_le_mul_of_nonneg_left hR_bd (by positivity)
        _ = (ε / 2) * Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
            field_simp [hη_pos.ne']
    linarith

end ScaledFourthMomentBounds

/-! ### Correlated Gaussian Tail Concentration for `RBar < t / 2` -/

section TailConcentrationBound

private lemma posSemidef_diagonal_frobNorm_sub {p : ℕ} (hp : 0 < p)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdiag : ∀ k, S k k = 1) :
    let c : ℝ := Real.sqrt (∑ i : Fin p, ∑ j : Fin p, S i j ^ 2)
    1 ≤ c ∧ (Matrix.diagonal (fun i : Fin p => c * S i i) - S).PosSemidef := by
  intro c
  have hc_ge_one : 1 ≤ c := by
    let i0 : Fin p := ⟨0, hp⟩
    have h1 : (1 : ℝ) ≤ ∑ i : Fin p, ∑ j : Fin p, S i j ^ 2 := by
      have hinner : (1 : ℝ) ≤ ∑ j : Fin p, S i0 j ^ 2 := by
        have h0 : S i0 i0 ^ 2 = 1 := by rw [hdiag i0]; norm_num
        rw [← h0]
        exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
      exact hinner.trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i0))
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  refine ⟨hc_ge_one, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).sub hS.isHermitian,
    fun v => ?_⟩
  have hquad : star v ⬝ᵥ (Matrix.diagonal (fun i : Fin p => c * S i i) - S) *ᵥ v =
      c * (∑ i : Fin p, v i ^ 2) - ∑ i : Fin p, ∑ j : Fin p, S i j * (v i * v j) := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [Matrix.diagonal_apply, hdiag i]; ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad, sub_nonneg]
  set lhs : ℝ := ∑ i : Fin p, ∑ j : Fin p, S i j * (v i * v j)
  set rhs : ℝ := c * ∑ i : Fin p, v i ^ 2
  have hrhs_nn : 0 ≤ rhs :=
    mul_nonneg (zero_le_one.trans hc_ge_one) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases le_or_gt lhs 0 with hlhs | hlhs
  · exact hlhs.trans hrhs_nn
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
      (fun x => S x.1 x.2) (fun x => v x.1 * v x.2)
    have hlhs_prod : (∑ x : Fin p × Fin p, S x.1 x.2 * (v x.1 * v x.2)) = lhs := by
      rw [Fintype.sum_prod_type]
    have hS_prod : (∑ x : Fin p × Fin p, S x.1 x.2 ^ 2) = c ^ 2 := by
      have hc_sq : c ^ 2 = ∑ i : Fin p, ∑ j : Fin p, S i j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Fintype.sum_prod_type, hc_sq]
    have hv_prod : (∑ x : Fin p × Fin p, (v x.1 * v x.2) ^ 2) = (∑ i : Fin p, v i ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs_prod, hS_prod, hv_prod, ← mul_pow] at hcs
    nlinarith [Real.sqrt_le_sqrt hcs, Real.sqrt_sq hlhs.le, Real.sqrt_sq hrhs_nn]

private lemma measureReal_RBar_lt_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) :
    P.real {ω | RBar t (Z ω) < t / 2} ≤
      Real.exp (-(p : ℝ) * t ^ 2 /
        (2 * Real.sqrt (∑ i : Fin p, ∑ j : Fin p, Sigma i j ^ 2))) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set c : ℝ := Real.sqrt (∑ i : Fin p, ∑ j : Fin p, Sigma i j ^ 2)
  obtain ⟨hc1, hdom⟩ := posSemidef_diagonal_frobNorm_sub hp hSigma hdiag
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  let g : Fin p → ℝ → ℝ := fun _ y => if |zQuantile t| < |y| then 1 else 0
  have hg_meas : ∀ i : Fin p, Measurable (g i) := fun _ =>
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const
  have hg_Icc : ∀ (i : Fin p) (y : ℝ), 0 ≤ g i y ∧ g i y ≤ 1 := fun _ y => by
    dsimp only [g]; split_ifs <;> constructor <;> norm_num
  have hmean : ∀ i : Fin p,
      ∫ y, g i y ∂gaussianReal (μ i) (Sigma i i).toNNReal = xiFun t (μ i) := fun i => by
    have hnn : (Sigma i i).toNNReal = 1 := by simp [hdiag i]
    rw [hnn]
    have heval : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin p) => x i)
        (multivariateGaussian μ Sigma) (gaussianReal (μ i) 1) := by
      simpa [hdiag i] using measurePreserving_eval_multivariateGaussian (μ := μ) hSigma (i := i)
    have hcoord : HasLaw (fun ω => Z ω i) (gaussianReal (μ i) 1) P :=
      heval.fun_comp_hasLaw hZ
    rw [← hcoord.integral_comp (hg_meas i).aestronglyMeasurable]
    exact integral_testInd_eq_xiFun hZ hSigma hdiag ht i
  have hsub : {ω | RBar t (Z ω) < t / 2} ⊆
      {ω | ∑ i : Fin p, (g i (Z ω i) - ∫ y, g i y ∂gaussianReal (μ i) (Sigma i i).toNNReal) ≤
        -(Fintype.card (Fin p) : ℝ) * (t / 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simp_rw [hmean]
    have hg_eq : ∑ i : Fin p, (g i (Z ω i) - xiFun t (μ i)) =
        RCount t (Z ω) - ∑ i : Fin p, xiFun t (μ i) := by
      rw [Finset.sum_sub_distrib, RCount_def]
      rfl
    rw [hg_eq, Fintype.card_fin]
    have hR_lt : RCount t (Z ω) < (p : ℝ) * (t / 2) := by
      rw [RBar_def, div_lt_iff₀ hp_pos] at hω
      linarith
    have hxi_ge : (p : ℝ) * t ≤ ∑ i : Fin p, xiFun t (μ i) := by
      calc (p : ℝ) * t = ∑ _i : Fin p, t := by simp [mul_comm]
        _ ≤ ∑ i : Fin p, xiFun t (μ i) := Finset.sum_le_sum fun i _ => xiFun_ge_t ht (μ i)
    linarith
  have hconc := hZ.measureReal_sum_sub_mean_le_neg_le_of_multivariateGaussian
    hSigma hc_pos hdom hg_meas hg_Icc (half_pos ht.1).le
  refine (measureReal_mono hsub).trans (hconc.trans_eq ?_)
  congr 1
  rw [Fintype.card_fin]
  field_simp [hc_pos.ne']

/-- Under weak dependence `∑_{i, j} |Sigma p i j| = O(p^{2 - δ})` (`δ > 0`),
`(p : ℝ)^2 * (P p).real {ω | RBar t (Z p ω) < t / 2} → 0` as `p → ∞`. -/
theorem measureReal_RBar_lt_half_mul_p_sq_tendsto_zero
    {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ)) :
    Tendsto (fun p : ℕ => (p : ℝ) ^ 2 * (P p).real {ω | RBar t (Z p ω) < t / 2}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hcond0_b⟩ := hcond0
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hcond0' : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ') := by
    refine hcond0_b.trans (isBigO_of_nonneg_le_unscaled 1
      (Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_)
    filter_upwards [eventually_ge_atTop 1] with p hp
    rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)
  obtain ⟨M, hM_pos, hM_ev⟩ := hcond0'.exists_pos
  set α0 : ℝ := t ^ 2 / (2 * Real.sqrt M)
  have hα0_pos : 0 < α0 :=
    div_pos (sq_pos_of_pos ht.1) (mul_pos zero_lt_two (Real.sqrt_pos.mpr hM_pos))
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / δ')
  have hk_exp : (3 : ℝ) ≤ (k : ℝ) * (δ' / 2) := by
    have hmul := mul_lt_mul_of_pos_right hk (half_pos hδ'_pos)
    have hlhs : (6 / δ') * (δ' / 2) = 3 := by field_simp [hδ'_pos.ne']; ring
    linarith
  set Ck : ℝ := (Nat.factorial k : ℝ) / α0 ^ k
  have hCk_pos : 0 < Ck := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hα0_pos k)
  have htend_rhs : Tendsto (fun p : ℕ => Ck * (p : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hM_ev.bound] with p hp hM_p
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have htail := measureReal_RBar_lt_half_le (by omega) ht (hZ p) (hSigma p) (hdiag p)
  set c_p : ℝ := Real.sqrt (∑ i : Fin p, ∑ j : Fin p, Sigma p i j ^ 2)
  have hc_ge1 : 1 ≤ c_p := (posSemidef_diagonal_frobNorm_sub (by omega) (hSigma p) (hdiag p)).1
  have hc_pos : 0 < c_p := lt_of_lt_of_le zero_lt_one hc_ge1
  have hA_nn : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.norm_of_nonneg hA_nn,
    Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _)] at hM_p
  have hsq_le_abs : (∑ i : Fin p, ∑ j : Fin p, Sigma p i j ^ 2) ≤
      ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hle := abs_sigma_le_one (hSigma p) (hdiag p) i j
    calc Sigma p i j ^ 2 = |Sigma p i j| * |Sigma p i j| := by rw [← sq_abs, sq]
      _ ≤ 1 * |Sigma p i j| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = |Sigma p i j| := one_mul _
  have hc_le : c_p ≤ Real.sqrt M * (p : ℝ) ^ (1 - δ' / 2) := by
    have h1 : c_p ^ 2 ≤ (Real.sqrt M * (p : ℝ) ^ (1 - δ' / 2)) ^ 2 := by
      have hc_sq : c_p ^ 2 = ∑ i : Fin p, ∑ j : Fin p, Sigma p i j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hc_sq, mul_pow, Real.sq_sqrt hM_pos.le,
        ← Real.rpow_natCast ((p : ℝ) ^ (1 - δ' / 2)) 2, ← Real.rpow_mul hp_pos.le]
      rw [show (1 - δ' / 2) * ((2 : ℕ) : ℝ) = 2 - δ' by push_cast; ring]
      exact hsq_le_abs.trans hM_p
    have hrhs_nn : 0 ≤ Real.sqrt M * (p : ℝ) ^ (1 - δ' / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hp_pos.le _)
    nlinarith [Real.sqrt_le_sqrt h1, Real.sqrt_sq hc_pos.le, Real.sqrt_sq hrhs_nn]
  set u_p : ℝ := α0 * (p : ℝ) ^ (δ' / 2)
  have hu_pos : 0 < u_p := mul_pos hα0_pos (Real.rpow_pos_of_pos hp_pos _)
  have hexp_arg : u_p ≤ (p : ℝ) * t ^ 2 / (2 * c_p) := by
    have hden_pos : 0 < 2 * (Real.sqrt M * (p : ℝ) ^ (1 - δ' / 2)) :=
      mul_pos zero_lt_two (mul_pos (Real.sqrt_pos.mpr hM_pos) (Real.rpow_pos_of_pos hp_pos _))
    calc u_p = α0 * ((p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (1 - δ' / 2)) := by
          dsimp only [u_p]
          rw [← Real.rpow_sub hp_pos]
          congr 2; ring
      _ = (p : ℝ) * t ^ 2 / (2 * (Real.sqrt M * (p : ℝ) ^ (1 - δ' / 2))) := by
          rw [Real.rpow_one]
          dsimp only [α0]
          field_simp [(Real.sqrt_pos.mpr hM_pos).ne', (Real.rpow_pos_of_pos hp_pos _).ne']
      _ ≤ (p : ℝ) * t ^ 2 / (2 * c_p) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hc_le zero_le_two)
  have hexp_le : Real.exp (-(p : ℝ) * t ^ 2 / (2 * c_p)) ≤ Real.exp (-u_p) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div]
    exact neg_le_neg hexp_arg
  have hpow_fac : u_p ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u_p :=
    Real.pow_div_factorial_le_exp u_p hu_pos.le k
  have hexp_inv : Real.exp (-u_p) ≤ Ck / ((p : ℝ) ^ (δ' / 2)) ^ k := by
    rw [Real.exp_neg]
    have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : (Real.exp u_p)⁻¹ ≤ (Nat.factorial k : ℝ) / u_p ^ k := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu_pos k)]
      have hm := ( div_le_iff₀ hfac_pos ).mp hpow_fac
      linarith
    refine h1.trans_eq ?_
    dsimp only [u_p, Ck]
    rw [mul_pow]
    field_simp [hα0_pos.ne', (Real.rpow_pos_of_pos hp_pos (δ' / 2)).ne']
  have hrpow_p3 : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ (δ' / 2)) ^ k := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (δ' / 2)) k, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast (p : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by push_cast; linarith)
  have hexp_p3 : Real.exp (-u_p) ≤ Ck / (p : ℝ) ^ 3 :=
    hexp_inv.trans (div_le_div_of_nonneg_left hCk_pos.le (pow_pos hp_pos 3) hrpow_p3)
  calc (p : ℝ) ^ 2 * (P p).real {ω | RBar t (Z p ω) < t / 2}
      ≤ (p : ℝ) ^ 2 * Real.exp (-u_p) :=
        mul_le_mul_of_nonneg_left (htail.trans hexp_le) (sq_nonneg _)
    _ ≤ (p : ℝ) ^ 2 * (Ck / (p : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hexp_p3 (sq_nonneg _)
    _ = Ck * (p : ℝ)⁻¹ := by field_simp [hp_pos.ne']

end TailConcentrationBound

end Papers.arxiv_2207_00926

end
