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
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.BivariateExpansions
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.CovarianceBounds
public import Papers.arxiv_2207_00926.FourthMomentsVariance
public import Papers.arxiv_2207_00926.FourthMomentsDegree
public import Papers.arxiv_2207_00926.FourthMomentsSums
public import Papers.arxiv_2207_00926.FourthMomentsBounds

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-!
# Lemma 5 (`lem-7`): Fourth-Moment Asymptotics for `R`, `V`, `RBar`, `VBar` (`arXiv:2207.00926v1`)

This module completes the formalization of Lemma 5 (`\label{lem-7}` of `Supp.tex:580-802`):

1. **Main Lemma 5 asymptotics** (`lem7_R`, `lem7_V`, `lem7_RBar`, `lem7_VBar`): proves
   $\mathbb{E}[(R - \mathbb{E}R)^4] = o(p^4 \mathrm{Var}(m))$ and
   $\mathbb{E}[(V - \mathbb{E}V)^4] = o(p^4 \mathrm{Var}(m))$ (along with their `/ p` bar forms)
   under the repaired hypothesis `∃ c0 > 0, ∀ᶠ p, c0 * p ≤ p0`.
2. **Source erratum** (`erratum_lem7_R_counterexample`): proves that without the lower-fraction
   condition `p0 ≥ c0 * p`, `\label{eq-lem7-0-1}` fails for independent tests (`Sigma = 1`) with
   `p0 = 1`, `p1 = p - 1`, `μ = 2` on `H1`, and `t = 1 / 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Asymptotic Helpers and Lemma 5 (`lem-7`) for `R`, `V`, `RBar`, `VBar` -/

section Lemma7Asymptotics

private lemma isLittleO_sq_of_cond0 {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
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

private lemma isBigO_of_nonneg_le {f g : ℕ → ℝ} (C : ℝ)
    (hf : ∀ᶠ p in atTop, 0 ≤ f p) (hg : ∀ᶠ p in atTop, 0 ≤ g p)
    (hle : ∀ᶠ p in atTop, f p ≤ C * g p) :
    f =O[atTop] g := by
  refine IsBigO.of_bound C ?_
  filter_upwards [hf, hg, hle] with p hfp hgp hle'
  rw [Real.norm_of_nonneg hfp, Real.norm_of_nonneg hgp]
  exact hle'

private lemma isLittleO_of_nonneg_le {f g h : ℕ → ℝ}
    (hf : ∀ᶠ p in atTop, 0 ≤ f p) (hg : ∀ᶠ p in atTop, 0 ≤ g p)
    (hle : ∀ᶠ p in atTop, f p ≤ g p) (ho : g =o[atTop] h) :
    f =o[atTop] h :=
  (isBigO_of_nonneg_le 1 hf hg (hle.mono fun _ h => by linarith)).trans_isLittleO ho

private lemma sum_offDiag_subset_le {p : ℕ} (S : Finset (Fin p)) (f : Fin p → Fin p → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then f i j else 0) ≤
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then f i j else 0 := by
  have hinner : ∀ i : Fin p, (∑ j ∈ S, if i ≠ j then f i j else 0) ≤
      ∑ j : Fin p, if i ≠ j then f i j else 0 := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      split_ifs <;> [exact hf _ _; exact le_rfl]
  exact (Finset.sum_le_sum fun i _ => hinner i).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hf _ _; exact le_rfl])

private lemma abs_I11_le_H1 {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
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

private lemma fourth_moment_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) : 0 ≤ ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 4 ∂P :=
  integral_nonneg fun _ => by positivity

private lemma isLittleO_fourthMoment_rem_terms {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)} {μ : ∀ p, EuclideanSpace ℝ (Fin p)}
    {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_frac : ∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ))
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
    let Target := fun p : ℕ => (p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p]
    let D3 := fun p : ℕ => ∑ i : Fin p, (∑ j ∈ Finset.univ.erase i, |Sigma p i j|) ^ 3
    let S4 := fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0
    let S2 := fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 2 else 0
    let H1abs := fun p : ℕ => ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then |Sigma p i j| else 0
    (∀ᶠ (p : ℕ) in atTop, 0 ≤ Target p) ∧
    (∃ c_low > 0, ∀ᶠ (p : ℕ) in atTop,
      c_low * (p : ℝ) ^ 2 *
          ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
            (p0 (μ p) : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]) ≤
        Target p) ∧
    (D3 =o[atTop] Target) ∧
    ((fun p : ℕ => (p : ℝ) ^ 2 * S4 p) =o[atTop] Target) ∧
    ((fun p : ℕ => (p : ℝ) * S2 p) =o[atTop] Target) ∧
    ((fun p : ℕ => (p : ℝ) * H1abs p) =o[atTop] Target) ∧
    ((fun p : ℕ => (p : ℝ) ^ 2) =o[atTop] Target) := by
  intro Target D3 S4 S2 H1abs
  obtain ⟨c0, hc0, hp0_ev⟩ := hp0_frac
  obtain ⟨δ, hδ, hcond0_b⟩ := hcond0
  obtain ⟨C, hC, hcond2_ev⟩ := hcond2
  obtain ⟨c_low, hc_low, hvar_m⟩ :=
    lem7_var_m_lower ht hZ hSigma hdiag ⟨c0, hc0, hp0_ev⟩ hp1_pos h_ratio hcond1 hcond3
  set S0 : ℕ → ℝ := fun p =>
    ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0
  set rhs : ℕ → ℝ := fun p => S0 p + (p0 (μ p) : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]
  have hS0_nn : ∀ p, 0 ≤ S0 p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hS4_nn : ∀ p, 0 ≤ S4 p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hS2_nn : ∀ p, 0 ≤ S2 p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hH1_nn : ∀ p, 0 ≤ H1abs p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hD3_nn : ∀ p, 0 ≤ D3 p := fun p => Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nn : ∀ p, 0 ≤ rhs p := fun p =>
    add_nonneg (add_nonneg (hS0_nn p) (Nat.cast_nonneg _)) (variance_nonneg _ _)
  have hTarget_nn : ∀ᶠ (p : ℕ) in atTop, 0 ≤ Target p := Eventually.of_forall fun p =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (variance_nonneg _ _)
  have hTarget_rhs : ∀ᶠ (p : ℕ) in atTop, c_low * (p : ℝ) ^ 2 * rhs p ≤ Target p := by
    filter_upwards [eventually_ge_atTop 1, hvar_m] with p hp hvm
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hvm (pow_nonneg hp_pos.le 4)
    have hlhs : (p : ℝ) ^ 4 * (c_low * rhs p / (p : ℝ) ^ 2) = c_low * (p : ℝ) ^ 2 * rhs p := by
      field_simp [hp_pos.ne']
    exact hlhs ▸ hmul
  have hTarget_p3 : ∀ᶠ (p : ℕ) in atTop, c_low * c0 * (p : ℝ) ^ 3 ≤ Target p := by
    filter_upwards [hp0_ev, hTarget_rhs] with p hp0 htr
    have h1 : c0 * (p : ℝ) ≤ rhs p := by
      have hp0_le : c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ) := hp0
      linarith [hS0_nn p, variance_nonneg (fun ω => SCount t (μ p) (Z p ω)) (P p)]
    have h2 : c_low * c0 * (p : ℝ) ^ 3 ≤ c_low * (p : ℝ) ^ 2 * rhs p := by
      calc c_low * c0 * (p : ℝ) ^ 3 = (c_low * (p : ℝ) ^ 2) * (c0 * (p : ℝ)) := by ring
        _ ≤ (c_low * (p : ℝ) ^ 2) * rhs p := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c_low * (p : ℝ) ^ 2 * rhs p := by ring
    exact h2.trans htr
  have hp3_O : (fun p : ℕ => (p : ℝ) ^ 3) =O[atTop] Target :=
    isBigO_of_nonneg_le (c_low * c0)⁻¹
      (Eventually.of_forall fun p => by positivity) hTarget_nn (by
        filter_upwards [hTarget_p3] with p hp3
        calc (p : ℝ) ^ 3 = (c_low * c0)⁻¹ * (c_low * c0 * (p : ℝ) ^ 3) := by
              field_simp [(mul_pos hc_low hc0).ne']
          _ ≤ (c_low * c0)⁻¹ * Target p :=
              mul_le_mul_of_nonneg_left hp3 (inv_nonneg.mpr (mul_pos hc_low hc0).le))
  have hp2_rhs_O : (fun p : ℕ => (p : ℝ) ^ 2 * rhs p) =O[atTop] Target :=
    isBigO_of_nonneg_le c_low⁻¹
      (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hrhs_nn p)) hTarget_nn (by
        filter_upwards [hTarget_rhs] with p htr
        calc (p : ℝ) ^ 2 * rhs p = c_low⁻¹ * (c_low * (p : ℝ) ^ 2 * rhs p) := by
              field_simp [hc_low.ne']
          _ ≤ c_low⁻¹ * Target p := mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hc_low.le))
  have hS0p0_O : (fun p : ℕ => (p : ℝ) ^ 2 * (S0 p + (p0 (μ p) : ℝ))) =O[atTop] Target :=
    (isBigO_of_nonneg_le 1
      (Eventually.of_forall fun p =>
        mul_nonneg (sq_nonneg _) (add_nonneg (hS0_nn p) (Nat.cast_nonneg _)))
      (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hrhs_nn p))
      (Eventually.of_forall fun p => by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (variance_nonneg _ _)) (sq_nonneg _))).trans hp2_rhs_O
  have hcond0_sq := isLittleO_sq_of_cond0 hδ hcond0_b
  have hp2_o_p3 : (fun p : ℕ => (p : ℝ) ^ 2) =o[atTop] fun p : ℕ => (p : ℝ) ^ 3 := by
    refine isLittleO_iff_tendsto' ?_ |>.mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with p hp h0
      exact absurd h0 (pow_ne_zero 3 (Nat.cast_pos.mpr (by omega)).ne')
    · have htend : Tendsto (fun p : ℕ => ((p : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      field_simp [hp_ne]
  have hp2_o : (fun p : ℕ => (p : ℝ) ^ 2) =o[atTop] Target := hp2_o_p3.trans_isBigO hp3_O
  have hH1_o : (fun p : ℕ => (p : ℝ) * H1abs p) =o[atTop] Target := by
    have hH1_le : H1abs =O[atTop] fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| :=
      isBigO_of_nonneg_le 1 (Eventually.of_forall hH1_nn)
        (Eventually.of_forall fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _)
        (Eventually.of_forall fun p => by
          rw [one_mul]
          have h1 : H1abs p ≤ ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma p i j| else 0 :=
            sum_offDiag_subset_le (H1 (μ p)) (fun i j => |Sigma p i j|) (fun _ _ => abs_nonneg _)
          refine h1.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
          split_ifs <;> [exact le_rfl; exact abs_nonneg _])
    have hp_id : (fun p : ℕ => (p : ℝ)) =O[atTop] fun p : ℕ => (p : ℝ) := isBigO_refl _ _
    exact ((hp_id.mul_isLittleO (hH1_le.trans_isLittleO hcond0_sq)).congr'
      (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun p => by ring)).trans_isBigO hp3_O
  have hS2_o : (fun p : ℕ => (p : ℝ) * S2 p) =o[atTop] Target := by
    have hS2_le : S2 =O[atTop] fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| :=
      isBigO_of_nonneg_le 1 (Eventually.of_forall hS2_nn)
        (Eventually.of_forall fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _)
        (Eventually.of_forall fun p => by
          rw [one_mul]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
            have hle := abs_sigma_le_one (hSigma p) (hdiag p) i j
            calc Sigma p i j ^ 2 = |Sigma p i j| * |Sigma p i j| := by rw [← sq_abs, sq]
              _ ≤ 1 * |Sigma p i j| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
              _ = |Sigma p i j| := one_mul _)
    have hp_id : (fun p : ℕ => (p : ℝ)) =O[atTop] fun p : ℕ => (p : ℝ) := isBigO_refl _ _
    exact ((hp_id.mul_isLittleO (hS2_le.trans_isLittleO hcond0_sq)).congr'
      (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun p => by ring)).trans_isBigO hp3_O
  have hp2_S4_o : (fun p : ℕ => (p : ℝ) ^ 2 * S4 p) =o[atTop] Target := by
    have hp2_id : (fun p : ℕ => (p : ℝ) ^ 2) =O[atTop] fun p : ℕ => (p : ℝ) ^ 2 :=
      isBigO_refl _ _
    exact (hp2_id.mul_isLittleO hcond3).trans_isBigO hS0p0_O
  have hD3_o : D3 =o[atTop] Target := by
    set CS2 : ℝ := 2 + 2 / C + (1 + 2 / C) / c0
    have hS2_O : S2 =O[atTop] fun p => S0 p + (p0 (μ p) : ℝ) :=
      isBigO_of_nonneg_le CS2 (Eventually.of_forall hS2_nn)
        (Eventually.of_forall fun p => add_nonneg (hS0_nn p) (Nat.cast_nonneg _)) (by
          filter_upwards [hp0_ev, hcond2_ev] with p hp0 hc2
          exact sum_offDiag_all_sq_le_of_cond2 (μ p) (hSigma p) (hdiag p) hC hc0 hp0 hc2)
    have hD3_sq_le : (fun p : ℕ => D3 p ^ 2) =O[atTop] fun p : ℕ => (p : ℝ) ^ 4 * (S2 p * S4 p) :=
      isBigO_of_nonneg_le 1 (Eventually.of_forall fun p => sq_nonneg _)
        (Eventually.of_forall fun p =>
          mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (mul_nonneg (hS2_nn p) (hS4_nn p)))
        (Eventually.of_forall fun p => by
          rw [one_mul, ← mul_assoc]
          have h := sum_cube_abs_offDiag_sq_le Finset.univ (Sigma p)
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact h)
    have hS2S4_o : (fun p : ℕ => (p : ℝ) ^ 4 * (S2 p * S4 p)) =o[atTop]
        fun p : ℕ => ((p : ℝ) ^ 2 * (S0 p + (p0 (μ p) : ℝ))) ^ 2 := by
      have hp4_id : (fun p : ℕ => (p : ℝ) ^ 4) =O[atTop] fun p : ℕ => (p : ℝ) ^ 4 :=
        isBigO_refl _ _
      exact (hp4_id.mul_isLittleO (hS2_O.mul_isLittleO hcond3)).congr'
        (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun p => by ring)
    have hTarget_sq : (fun p : ℕ => ((p : ℝ) ^ 2 * (S0 p + (p0 (μ p) : ℝ))) ^ 2) =O[atTop]
        fun p : ℕ => Target p ^ 2 :=
      hS0p0_O.pow 2
    have hD3_sq_o : (fun p : ℕ => D3 p ^ 2) =o[atTop] fun p : ℕ => Target p ^ 2 :=
      (hD3_sq_le.trans_isLittleO hS2S4_o).trans_isBigO hTarget_sq
    have hsqrt := hD3_sq_o.sqrt (hTarget_nn.mono fun p hp => sq_nonneg _)
    refine hsqrt.congr' ?_ ?_
    · exact Eventually.of_forall fun p => Real.sqrt_sq (hD3_nn p)
    · exact hTarget_nn.mono fun p hp => Real.sqrt_sq hp
  exact ⟨hTarget_nn, ⟨c_low, hc_low, hTarget_rhs⟩, hD3_o, hp2_S4_o, hS2_o, hH1_o, hp2_o⟩

/-- **Lemma 5 (`lem-7`, `\label{eq-lem7-0-1}` of `Supp.tex:595`)**: under the hypotheses of
Theorem 1 together with the lower-fraction condition `∃ c0 > 0, ∀ᶠ p, c0 * p ≤ p0`,
$\mathbb{E}[(R - \mathbb{E}R)^4] = o(p^4 \mathrm{Var}(m(\bar{V}, \bar{R})))$. -/
theorem lem7_R {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_frac : ∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ))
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
    (fun p : ℕ => ∫ ω, (RCount t (Z p ω) - ∫ ω', RCount t (Z p ω') ∂P p) ^ 4 ∂P p) =o[atTop]
      fun p : ℕ => (p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  obtain ⟨c0, hc0, hp0_ev⟩ := hp0_frac
  obtain ⟨δ, hδ, hcond0_b⟩ := hcond0
  obtain ⟨C, hC, hcond2_ev⟩ := hcond2
  obtain ⟨hTarget_nn, ⟨c_low, hc_low, hTarget_rhs⟩, hD3_o, hp2_S4_o, hS2_o, hH1_o, hp2_o⟩ :=
    isLittleO_fourthMoment_rem_terms ht hZ hSigma hdiag ⟨c0, hc0, hp0_ev⟩ hp1_pos h_ratio
      ⟨δ, hδ, hcond0_b⟩ hcond1 ⟨C, hC, hcond2_ev⟩ hcond3
  set Target : ℕ → ℝ := fun p => (p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p]
  set S0 : ℕ → ℝ := fun p =>
    ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0
  set rhs : ℕ → ℝ := fun p => S0 p + (p0 (μ p) : ℝ) + Var[fun ω => SCount t (μ p) (Z p ω); P p]
  set D3 : ℕ → ℝ := fun p => ∑ i : Fin p, (∑ j ∈ Finset.univ.erase i, |Sigma p i j|) ^ 3
  set S4 : ℕ → ℝ := fun p => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0
  set S2 : ℕ → ℝ := fun p => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 2 else 0
  set H1abs : ℕ → ℝ := fun p => ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then |Sigma p i j| else 0
  set I11 : ℕ → ℝ := fun p => ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p),
    if i ≠ j then dCoef1 t (μ p i) * dCoef1 t (μ p j) * Sigma p i j else 0
  set I22 : ℕ → ℝ := fun p => ∑ k : Fin p, ∑ l : Fin p,
    if k ≠ l then dCoef2 t (μ p k) * dCoef2 t (μ p l) * Sigma p k l ^ 2 else 0
  set I23 : ℕ → ℝ := fun p => (1 / 6 : ℝ) * ∑ i : Fin p, ∑ j : Fin p,
    if i ≠ j then dCoef3 t (μ p i) * dCoef3 t (μ p j) * Sigma p i j ^ 3 else 0
  have hI11_le_H1 : ∀ p, |I11 p| ≤ dCoef1Bound ^ 2 * H1abs p := fun p =>
    abs_I11_le_H1 t (μ p) (Sigma p)
  have hI11_le_p2 : ∀ p, |I11 p| ≤ dCoef1Bound ^ 2 * (p : ℝ) ^ 2 := fun p => by
    refine (hI11_le_H1 p).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hsub := sum_offDiag_subset_le (H1 (μ p)) (fun i j => |Sigma p i j|)
      (fun _ _ => abs_nonneg _)
    calc H1abs p ≤ ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then |Sigma p i j| else 0 := hsub
      _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            split_ifs <;> [exact abs_sigma_le_one (hSigma p) (hdiag p) i j; exact zero_le_one]
      _ = (p : ℝ) ^ 2 := by simp [sq]
  have hcond0_sq := isLittleO_sq_of_cond0 hδ hcond0_b
  have hI11_o_p2 : I11 =o[atTop] fun p : ℕ => (p : ℝ) ^ 2 := by
    have hH1_O : H1abs =O[atTop] fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| :=
      isBigO_of_nonneg_le 1
        (Eventually.of_forall fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          by split_ifs <;> positivity)
        (Eventually.of_forall fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _)
        (Eventually.of_forall fun p => by
          rw [one_mul]
          refine (sum_offDiag_subset_le (H1 (μ p)) (fun i j => |Sigma p i j|)
            (fun _ _ => abs_nonneg _)).trans ?_
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs <;> [exact le_rfl; exact abs_nonneg _])
    have hI11_O : I11 =O[atTop] H1abs :=
      IsBigO.of_bound (dCoef1Bound ^ 2) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)]
        exact hI11_le_H1 p)
    exact (hI11_O.trans hH1_O).trans_isLittleO hcond0_sq
  have hrhs_nn : ∀ p, 0 ≤ rhs p := fun p =>
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      by split_ifs <;> positivity) (Nat.cast_nonneg _)) (variance_nonneg _ _)
  have hp2_rhs_O : (fun p : ℕ => (p : ℝ) ^ 2 * rhs p) =O[atTop] Target :=
    isBigO_of_nonneg_le c_low⁻¹
      (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hrhs_nn p)) hTarget_nn (by
        filter_upwards [hTarget_rhs] with p htr
        calc (p : ℝ) ^ 2 * rhs p = c_low⁻¹ * (c_low * (p : ℝ) ^ 2 * rhs p) := by
              field_simp [hc_low.ne']
          _ ≤ c_low⁻¹ * Target p := mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hc_low.le))
  have hI11_rhs_o : (fun p : ℕ => |I11 p| * rhs p) =o[atTop] Target := by
    have hmul : (fun p : ℕ => |I11 p| * rhs p) =o[atTop] fun p : ℕ => (p : ℝ) ^ 2 * rhs p :=
      hI11_o_p2.norm_left.mul_isBigO (isBigO_refl rhs atTop)
    exact hmul.trans_isBigO hp2_rhs_O
  have hI11_I23_o : (fun p : ℕ => 3 * |I11 p| * |I23 p|) =o[atTop] Target :=
    isLittleO_of_nonneg_le (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun p => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)))
      (Eventually.of_forall fun p =>
        (abs_I11_mul_I23_le (t := t) (μ p) (Sigma p)).trans_eq (by ring))
      (hp2_S4_o.const_mul_left ((1 / 2 : ℝ) * dCoef1Bound ^ 2 * dCoef3Bound ^ 2))
  have hI11_S4_o : (fun p : ℕ => |I11 p| * S4 p) =o[atTop] Target :=
    isLittleO_of_nonneg_le (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          by split_ifs <;> positivity)))
      (Eventually.of_forall fun p => by
        have hS4_nn : 0 ≤ S4 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          by split_ifs <;> positivity
        calc |I11 p| * S4 p ≤ (dCoef1Bound ^ 2 * (p : ℝ) ^ 2) * S4 p :=
              mul_le_mul_of_nonneg_right (hI11_le_p2 p) hS4_nn
          _ = dCoef1Bound ^ 2 * ((p : ℝ) ^ 2 * S4 p) := by ring)
      (hp2_S4_o.const_mul_left _)
  set K1 : ℝ := 7 * (1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 + bivariateExpandConst) +
    5 + 2 + 1 / c0 + (1 / 2 : ℝ) * dCoef2Bound ^ 2 * (1 / C + 1 / (C * c0))
  have hlead_o : (fun p : ℕ => 3 * I11 p ^ 2 + 3 * I11 p * I22 p) =o[atTop] Target := by
    refine (isLittleO_of_nonneg_le
      (g := fun p : ℕ => 3 * |I11 p| * |I23 p| + (3 * K1) * (|I11 p| * rhs p) +
        (6 * bivariateExpandConst) * (|I11 p| * S4 p))
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun p => by
        have hS4_nn : 0 ≤ S4 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          by split_ifs <;> positivity
        have hb := bivariateExpandConst_pos.le
        have hK1_nn : 0 ≤ K1 := by
          dsimp only [K1]
          have hcV : 0 ≤ 1 + 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 +
              bivariateExpandConst := by positivity
          positivity
        have := hrhs_nn p
        positivity)
      (by
        filter_upwards [hp0_ev, hcond2_ev] with p hp0 hc2
        have hbd := abs_I11_add_I22_le ht hc0 hC (hZ p) (hSigma p) (hdiag p) hp0 hc2
        have heq : |3 * I11 p ^ 2 + 3 * I11 p * I22 p| = 3 * |I11 p| * |I11 p + I22 p| := by
          rw [show 3 * I11 p ^ 2 + 3 * I11 p * I22 p = 3 * I11 p * (I11 p + I22 p) by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        rw [Real.norm_eq_abs, heq]
        have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 3 * |I11 p|)
        calc 3 * |I11 p| * |I11 p + I22 p|
            ≤ 3 * |I11 p| * (|I23 p| + K1 * rhs p + 2 * bivariateExpandConst * S4 p) := hmul
          _ = 3 * |I11 p| * |I23 p| + (3 * K1) * (|I11 p| * rhs p) +
                (6 * bivariateExpandConst) * (|I11 p| * S4 p) := by ring)
      ((hI11_I23_o.add (hI11_rhs_o.const_mul_left (3 * K1))).add
        (hI11_S4_o.const_mul_left (6 * bivariateExpandConst)))).of_norm_left
  have hrem_all : (fun p : ℕ => fourthMomentConst *
      (D3 p + (p : ℝ) ^ 2 * S4 p + (p : ℝ) * S2 p + (p : ℝ) * H1abs p + (p : ℝ) ^ 2)) =o[atTop]
      Target :=
    ((((hD3_o.add hp2_S4_o).add hS2_o).add hH1_o).add hp2_o).const_mul_left _
  refine isLittleO_of_nonneg_le
    (g := fun p : ℕ => ‖3 * I11 p ^ 2 + 3 * I11 p * I22 p‖ + fourthMomentConst *
      (D3 p + (p : ℝ) ^ 2 * S4 p + (p : ℝ) * S2 p + (p : ℝ) * H1abs p + (p : ℝ) ^ 2))
    (Eventually.of_forall fun p => fourth_moment_nonneg (P p) (fun ω => RCount t (Z p ω)))
    (Eventually.of_forall fun p => by
      have hS4_nn : 0 ≤ S4 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hS2_nn : 0 ≤ S2 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hH1_nn : 0 ≤ H1abs p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hD3_nn : 0 ≤ D3 p := Finset.sum_nonneg fun _ _ => by positivity
      have hfc := fourthMomentConst_pos.le
      exact add_nonneg (norm_nonneg _) (by positivity))
    (Eventually.of_forall fun p => by
      have h4 := abs_fourth_moment_sum_le (hZ p) (hSigma p) (hdiag p) ht Finset.univ
      have hR_eq : ∀ ω,
          RCount t (Z p ω) = ∑ i ∈ (Finset.univ : Finset (Fin p)), testInd t (Z p ω) i :=
        fun ω => RCount_def t (Z p ω)
      simp_rw [hR_eq]
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h4
      rw [Real.norm_eq_abs]
      exact h4.trans (add_le_add (le_abs_self (3 * I11 p ^ 2 + 3 * I11 p * I22 p)) le_rfl))
    (hlead_o.norm_left.add hrem_all)

/-- **Lemma 5 (`lem-7`, `\label{eq-lem7-0-2}` of `Supp.tex:596`)**: under the same repaired
hypotheses as `lem7_R`, $\mathbb{E}[(V - \mathbb{E}V)^4] =
o(p^4 \mathrm{Var}(m(\bar{V}, \bar{R})))$. -/
theorem lem7_V {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_frac : ∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ))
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
    (fun p : ℕ => ∫ ω, (VCount t (μ p) (Z p ω) - ∫ ω', VCount t (μ p) (Z p ω') ∂P p) ^ 4 ∂P p)
      =o[atTop] fun p : ℕ => (p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  obtain ⟨_, _, hD3_o, hp2_S4_o, hS2_o, _, hp2_o⟩ :=
    isLittleO_fourthMoment_rem_terms ht hZ hSigma hdiag hp0_frac hp1_pos h_ratio hcond0 hcond1
      hcond2 hcond3
  set Target : ℕ → ℝ := fun p => (p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p]
  set D3 : ℕ → ℝ := fun p => ∑ i : Fin p, (∑ j ∈ Finset.univ.erase i, |Sigma p i j|) ^ 3
  set S4 : ℕ → ℝ := fun p => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0
  set S2 : ℕ → ℝ := fun p => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 2 else 0
  have hrem_V : (fun p : ℕ => fourthMomentConst *
      (D3 p + (p : ℝ) ^ 2 * S4 p + (p : ℝ) * S2 p + (p : ℝ) ^ 2)) =o[atTop] Target :=
    (((hD3_o.add hp2_S4_o).add hS2_o).add hp2_o).const_mul_left _
  refine isLittleO_of_nonneg_le
    (Eventually.of_forall fun p => fourth_moment_nonneg (P p) (fun ω => VCount t (μ p) (Z p ω)))
    (Eventually.of_forall fun p => by
      have hS4_nn : 0 ≤ S4 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hS2_nn : 0 ≤ S2 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hD3_nn : 0 ≤ D3 p := Finset.sum_nonneg fun _ _ => by positivity
      have hfc := fourthMomentConst_pos.le
      positivity)
    (Eventually.of_forall fun p => by
      have h4 := abs_fourth_moment_sum_le (hZ p) (hSigma p) (hdiag p) ht (H0 (μ p))
      have hV_eq : ∀ ω, VCount t (μ p) (Z p ω) = ∑ i ∈ H0 (μ p), testInd t (Z p ω) i :=
        fun ω => VCount_def t (μ p) (Z p ω)
      have hemp : H0 (μ p) ∩ H1 (μ p) = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (disjoint_H0_H1 (μ p))
      simp_rw [hV_eq]
      rw [hemp] at h4
      simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, add_zero, zero_add] at h4
      have hcard : (#(H0 (μ p)) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (H0 (μ p))).trans_eq (Fintype.card_fin p)
      have hD3_le : (∑ i ∈ H0 (μ p), (∑ j ∈ (H0 (μ p)).erase i, |Sigma p i j|) ^ 3) ≤ D3 p := by
        have hpt : ∀ i : Fin p, (∑ j ∈ (H0 (μ p)).erase i, |Sigma p i j|) ^ 3 ≤
            (∑ j ∈ Finset.univ.erase i, |Sigma p i j|) ^ 3 := fun i =>
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset_erase i (Finset.subset_univ _)) fun _ _ _ => abs_nonneg _) 3
        exact (Finset.sum_le_sum fun i _ => hpt i).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
      have hS4_le : (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 4 else 0) ≤
          S4 p :=
        sum_offDiag_subset_le (H0 (μ p)) (fun i j => Sigma p i j ^ 4) (fun _ _ => by positivity)
      have hS2_le : (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
          S2 p :=
        sum_offDiag_subset_le (H0 (μ p)) (fun i j => Sigma p i j ^ 2) (fun _ _ => by positivity)
      have hS4_nn : 0 ≤ S4 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hS2_nn : 0 ≤ S2 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split_ifs <;> positivity
      have hb1 : (#(H0 (μ p)) : ℝ) ^ 2 *
            (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 4 else 0) ≤
          (p : ℝ) ^ 2 * S4 p :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hS4_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (sq_nonneg _)
      have hb2 : (#(H0 (μ p)) : ℝ) *
            (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
          (p : ℝ) * S2 p :=
        mul_le_mul hcard hS2_le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (Nat.cast_nonneg _)
      have hb3 : (#(H0 (μ p)) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      have hfc := fourthMomentConst_pos.le
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hfc)
      linarith only [hD3_le, hb1, hb2, hb3])
    hrem_V

/-- Scaled version of `lem7_R`:
$\mathbb{E}[(\bar{R} - \mathbb{E}\bar{R})^4] = o(\mathrm{Var}(m(\bar{V}, \bar{R})))$. -/
theorem lem7_RBar {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_frac : ∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ))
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
    (fun p : ℕ => ∫ ω, (RBar t (Z p ω) - expRBar t (μ p)) ^ 4 ∂P p) =o[atTop]
      fun p : ℕ => Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  have hR := lem7_R ht hZ hSigma hdiag hp0_frac hp1_pos h_ratio hcond0 hcond1 hcond2 hcond3
  have hinv := (isBigO_refl (fun p : ℕ => ((p : ℝ) ^ 4)⁻¹) atTop).mul_isLittleO hR
  refine hinv.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    rw [expRBar_eq_integral (hZ p) (hSigma p) (hdiag p) ht]
    have hpt : ∀ ω, (RBar t (Z p ω) - ∫ ω', RBar t (Z p ω') ∂P p) ^ 4 =
        ((p : ℝ) ^ 4)⁻¹ * (RCount t (Z p ω) - ∫ ω', RCount t (Z p ω') ∂P p) ^ 4 := fun ω => by
      simp_rw [RBar_def, integral_div]
      rw [← sub_div, div_pow, div_eq_inv_mul]
    simp_rw [hpt]
    exact (integral_const_mul (((p : ℝ) ^ 4)⁻¹) _).symm
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    change ((p : ℝ) ^ 4)⁻¹ * ((p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p]) = _
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hp_ne), one_mul]

/-- Scaled version of `lem7_V`:
$\mathbb{E}[(\bar{V} - \mathbb{E}\bar{V})^4] = o(\mathrm{Var}(m(\bar{V}, \bar{R})))$. -/
theorem lem7_VBar {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_frac : ∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ))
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
    (fun p : ℕ => ∫ ω, (VBar t (μ p) (Z p ω) - expVBar t (μ p)) ^ 4 ∂P p) =o[atTop]
      fun p : ℕ => Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  have hV := lem7_V ht hZ hSigma hdiag hp0_frac hp1_pos h_ratio hcond0 hcond1 hcond2 hcond3
  have hinv := (isBigO_refl (fun p : ℕ => ((p : ℝ) ^ 4)⁻¹) atTop).mul_isLittleO hV
  refine hinv.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    rw [expVBar_eq_integral (hZ p) (hSigma p) (hdiag p) ht]
    have hpt : ∀ ω, (VBar t (μ p) (Z p ω) - ∫ ω', VBar t (μ p) (Z p ω') ∂P p) ^ 4 =
        ((p : ℝ) ^ 4)⁻¹ * (VCount t (μ p) (Z p ω) - ∫ ω', VCount t (μ p) (Z p ω') ∂P p) ^ 4 :=
      fun ω => by
      simp_rw [VBar_def, integral_div]
      rw [← sub_div, div_pow, div_eq_inv_mul]
    simp_rw [hpt]
    exact (integral_const_mul (((p : ℝ) ^ 4)⁻¹) _).symm
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    change ((p : ℝ) ^ 4)⁻¹ * ((p : ℝ) ^ 4 * Var[fun ω => mTerm t (μ p) (Z p ω); P p]) = _
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hp_ne), one_mul]

end Lemma7Asymptotics

/-! ### Source Erratum Counterexample for Unrepaired Lemma 5 (`lem-7`) -/

section Lemma7Erratum

private lemma sq_integral_sq_le_integral_pow_four {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hXm : AEMeasurable X P)
    (hX_bd : ∃ B : ℝ, ∀ ω, |X ω| ≤ B) :
    (∫ ω, X ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, X ω ^ 4 ∂P := by
  obtain ⟨B, hB⟩ := hX_bd
  have hint2 : Integrable (fun ω => X ω ^ 2) P :=
    Integrable.of_bound (hXm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2)
  have hint4 : Integrable (fun ω => X ω ^ 4) P :=
    Integrable.of_bound (hXm.pow_const 4).aestronglyMeasurable (B ^ 4)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 4)
  set c : ℝ := ∫ ω, X ω ^ 2 ∂P
  have h0 : 0 ≤ ∫ ω, (X ω ^ 2 - c) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hid : (fun ω => (X ω ^ 2 - c) ^ 2) =
      fun ω => X ω ^ 4 + (-2 * c) * X ω ^ 2 + c ^ 2 := by
    ext ω; ring
  have hint_lhs : Integrable (fun ω => X ω ^ 4 + (-2 * c) * X ω ^ 2) P :=
    (hint4.add (hint2.const_mul (-2 * c))).congr (ae_of_all _ fun _ => rfl)
  rw [hid, integral_add hint_lhs (integrable_const (c ^ 2)),
    integral_add (f := fun ω => X ω ^ 4) (g := fun ω => (-2 * c) * X ω ^ 2)
      hint4 (hint2.const_mul (-2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ (∫ ω, X ω ^ 4 ∂P) + (-2 * c) * c + c ^ 2 at h0
  linarith only [h0]

/-- **Source erratum witness for Lemma 5 (`lem-7`, `Supp.tex:585-597`)**: without the lower
fraction assumption `p0 ≥ c0 * p`, `\label{eq-lem7-0-1}` fails for independent tests (`Sigma = 1`)
with `p0 = 1`, `p1 = p - 1`, `μ = 2` on `H1`, and `t = 1 / 2`. All literal hypotheses of `lem-7`
(`limsup < 1`, `(Cond-0)`–`(Cond-3)`) hold, yet `E[(R - ER)^4] ≥ c * p^2` while
`p^4 * Var[mTerm] ≤ C * p^2`, refuting `E[(R - ER)^4] = o(p^4 * Var[mTerm])`. -/
theorem erratum_lem7_R_counterexample :
    let t : ℝ := 1 / 2
    let μ : ∀ p : ℕ, EuclideanSpace ℝ (Fin p) := fun _ =>
      WithLp.toLp 2 fun k => if k.val = 0 then (0 : ℝ) else 2
    let Sigma : ∀ p : ℕ, Matrix (Fin p) (Fin p) ℝ := fun _ => 1
    let P : ∀ p : ℕ, Measure (EuclideanSpace ℝ (Fin p)) := fun p =>
      multivariateGaussian (μ p) (Sigma p)
    t ∈ Set.Ioo 0 1 ∧
    (∀ p, (Sigma p).PosSemidef) ∧
    (∀ p k, Sigma p k k = 1) ∧
    (∀ᶠ p in atTop, 0 < p1 (μ p)) ∧
    (Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1) ∧
    (∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ)) ∧
    (∀ᶠ p in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ∧
    (∃ C > 0, ∀ᶠ p in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ)) ∧
    ((fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0) =o[atTop]
      fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ)) ∧
    ¬ ((fun p : ℕ => ∫ z, (RCount t z - ∫ z', RCount t z' ∂P p) ^ 4 ∂P p) =o[atTop]
      fun p : ℕ => (p : ℝ) ^ 4 * Var[fun z => mTerm t (μ p) z; P p]) := by
  intro t μ Sigma P
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSigma : ∀ p, (Sigma p).PosSemidef := fun _ => Matrix.PosSemidef.one
  have hdiag : ∀ p k, Sigma p k k = 1 := fun _ k => by simp [Sigma]
  have hp0_eq : ∀ p : ℕ, 1 ≤ p → p0 (μ p) = 1 := fun p hp => by
    let z0 : Fin p := ⟨0, hp⟩
    have hH0 : H0 (μ p) = {z0} := by
      ext k
      rw [mem_H0_iff, Finset.mem_singleton]
      change (if k.val = 0 then (0 : ℝ) else 2) = 0 ↔ k = z0
      constructor
      · intro h
        by_cases hk : k.val = 0
        · exact Fin.ext hk
        · simp [hk] at h
      · rintro rfl; simp [z0]
    rw [p0_def, hH0, Finset.card_singleton]
  have hp1_eq : ∀ p : ℕ, 1 ≤ p → p1 (μ p) = p - 1 := fun p hp => by
    have hsum := p0_add_p1 (μ p)
    rw [hp0_eq p hp] at hsum
    omega
  have hp1_ev : ∀ᶠ p in atTop, 0 < p1 (μ p) := by
    filter_upwards [eventually_ge_atTop 2] with p hp
    rw [hp1_eq p (by omega)]
    omega
  have h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1 := by
    have hev : ∀ᶠ p in atTop,
        ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal) ≤
          ((1 / 2 : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 3] with p hp
      have hp0_1 : (p0 (μ p) : ℝ) = 1 := by exact_mod_cast hp0_eq p (by omega)
      have hp1_pos' : 0 < p1 (μ p) := by rw [hp1_eq p (by omega)]; omega
      have hp1_ge : (2 : ℝ) ≤ (p1 (μ p) : ℝ) := by
        rw [hp1_eq p (by omega)]; exact_mod_cast (by omega : 2 ≤ p - 1)
      have hxi : (1 / 2 : ℝ) ≤ xiBar t (μ p) := xiBar_ge_t ht hp1_pos'
      have hden : 1 ≤ (p1 (μ p) : ℝ) * xiBar t (μ p) := by nlinarith
      have hreal : ((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) ≤ 1 / 2 := by
        rw [hp0_1]
        change 1 * (1 / 2 : ℝ) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) ≤ 1 / 2
        rw [one_mul, div_le_iff₀ (by positivity)]
        nlinarith
      exact_mod_cast hreal
    have hls : Filter.limsup (fun p =>
        ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop ≤
        ((1 / 2 : ℝ) : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) hev
    exact hls.trans_lt (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1))
  have hcond0 : ∃ δ : ℝ, 0 < δ ∧ (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j|) =O[atTop]
      fun p : ℕ => (p : ℝ) ^ (2 - δ) := by
    refine ⟨1, one_pos, IsBigO.of_bound 1 ?_⟩
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hsum : ∑ i : Fin p, ∑ j : Fin p, |Sigma p i j| = (p : ℝ) := by
      have hpt : ∀ i : Fin p, ∑ j : Fin p, |Sigma p i j| = 1 := fun i => by
        have h2 : ∑ j : Fin p, |Sigma p i j| = ∑ j : Fin p, if j = i then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases h : i = j
            · subst h; simp [Sigma]
            · simp [Sigma, h, Ne.symm h]
        simp [h2]
      rw [Finset.sum_congr rfl fun i _ => hpt i]
      simp
    rw [hsum, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcond1 : ∀ᶠ p in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
      (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
        if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0 := by
    refine Eventually.of_forall fun p => ?_
    have hlhs : ∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
        (if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        have hne : i ≠ j := fun h => (Finset.disjoint_right.mp (disjoint_H0_H1 (μ p)) hi) (h ▸ hj)
        simp [Sigma, hne]
    rw [hlhs, mul_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcond2 : ∃ C > 0, ∀ᶠ p in atTop,
      C * (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) ≤
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) + (p : ℝ) := by
    refine ⟨1, one_pos, Eventually.of_forall fun p => ?_⟩
    have hlhs : (∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p),
        if i ≠ j then Sigma p i j ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        by_cases h : i = j <;> simp [Sigma, h]
    rw [hlhs, mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      by split_ifs <;> positivity) (Nat.cast_nonneg _)
  have hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ) := by
    have hzero : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0) =
        0 := by
      ext p
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        by_cases h : i = j <;> simp [Sigma, h]
    rw [hzero]
    exact isLittleO_zero _ _
  refine ⟨ht, hSigma, hdiag, hp1_ev, h_ratio, hcond0, hcond1, hcond2, hcond3, ?_⟩
  intro ho
  have hcov_zero : ∀ p : ℕ, ∀ i j : Fin p, i ≠ j → covTest t (μ p) (Sigma p) i j = 0 :=
    fun p i j hij => by
    rw [covTest_eq_bivariateRejectCov t (μ p) (hSigma p) (hdiag p) i j]
    have h0 : Sigma p i j = 0 := by simp [Sigma, hij]
    rw [h0, bivariateRejectCov_zero]
  have hV2_zero : ∀ p : ℕ, V2 t (μ p) (Sigma p) = 0 := fun p => by
    rw [V2_def]
    have s00 : ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p),
        (if i < j then covTest t (μ p) (Sigma p) i j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        split_ifs with h
        · exact hcov_zero p i j h.ne
        · rfl
    have s01 : ∑ i ∈ H0 (μ p), ∑ j ∈ H1 (μ p), covTest t (μ p) (Sigma p) i j = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
        hcov_zero p i j (fun h => Finset.disjoint_left.mp (disjoint_H0_H1 (μ p)) hi (h ▸ hj))
    have s11 : ∑ i ∈ H1 (μ p), ∑ j ∈ H1 (μ p),
        (if i < j then covTest t (μ p) (Sigma p) i j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        split_ifs with h
        · exact hcov_zero p i j h.ne
        · rfl
    rw [s00, s01, s11]
    ring
  have hvar_m_up : ∀ p : ℕ, 2 ≤ p →
      (p : ℝ) ^ 4 * Var[fun z => mTerm t (μ p) z; P p] ≤ 68 * (p : ℝ) ^ 2 := fun p hp => by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp0_1 : (p0 (μ p) : ℝ) = 1 := by exact_mod_cast hp0_eq p (by omega)
    have hp1_pos' : 0 < p1 (μ p) := by rw [hp1_eq p (by omega)]; omega
    have hxi_ge : (1 / 2 : ℝ) ≤ xiBar t (μ p) := xiBar_ge_t ht hp1_pos'
    have hxi_lt : xiBar t (μ p) < 1 := xiBar_lt_one ht hp1_pos'
    have hp1_ge : (p : ℝ) / 2 ≤ (p1 (μ p) : ℝ) := by
      rw [hp1_eq p (by omega)]
      have h1 : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p ≤ 2 * (p - 1))
      linarith
    set D : ℝ := (p0 (μ p) : ℝ) * t + (p1 (μ p) : ℝ) * xiBar t (μ p)
    have hD_ge : (p : ℝ) / 4 ≤ D := by
      have hp0_nn : (0 : ℝ) ≤ p0 (μ p) := Nat.cast_nonneg _
      have h1 : (p : ℝ) / 4 ≤ (p1 (μ p) : ℝ) * xiBar t (μ p) := by nlinarith
      dsimp only [D]
      linarith [mul_nonneg hp0_nn ht.1.le]
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
    have hP1_le_D : (p1 (μ p) : ℝ) * xiBar t (μ p) ≤ D := by
      dsimp only [D]; linarith [mul_nonneg (Nat.cast_nonneg (p0 (μ p))) ht.1.le]
    have hvm : Var[fun z => mTerm t (μ p) z; P p] = V1Exact t (μ p) := by
      change Var[fun z => mTerm t (μ p) (id z); P p] = _
      rw [variance_mTerm_eq_V1Exact_add_V2 (by omega) ht (HasLaw.id) (hSigma p) (hdiag p),
        hV2_zero p, add_zero]
    rw [hvm, V1Exact_def]
    change (p : ℝ) ^ 4 * (((p1 (μ p) : ℝ) ^ 2 * xiBar t (μ p) ^ 2 / D ^ 4) *
        ((p0 (μ p) : ℝ) * t * (1 - t)) + ((p0 (μ p) : ℝ) ^ 2 * t ^ 2 / D ^ 4) *
        ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j))) ≤ 68 * (p : ℝ) ^ 2
    have hterm1 : (p1 (μ p) : ℝ) ^ 2 * xiBar t (μ p) ^ 2 / D ^ 4 *
        ((p0 (μ p) : ℝ) * t * (1 - t)) ≤ 4 / (p : ℝ) ^ 2 := by
      have hsq : ((p1 (μ p) : ℝ) * xiBar t (μ p)) ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hP1_le_D 2
      have hD2 : (p : ℝ) ^ 2 / 16 ≤ D ^ 2 := by nlinarith
      have hinv : (D ^ 2)⁻¹ ≤ 16 / (p : ℝ) ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hD_pos) (sq_pos_of_pos hp_pos)]
        linarith
      have h1 : (p1 (μ p) : ℝ) ^ 2 * xiBar t (μ p) ^ 2 / D ^ 4 ≤ (D ^ 2)⁻¹ := by
        rw [show (p1 (μ p) : ℝ) ^ 2 * xiBar t (μ p) ^ 2 =
            ((p1 (μ p) : ℝ) * xiBar t (μ p)) ^ 2 by ring, div_le_iff₀ (pow_pos hD_pos 4)]
        calc ((p1 (μ p) : ℝ) * xiBar t (μ p)) ^ 2 ≤ D ^ 2 := hsq
          _ = (D ^ 2)⁻¹ * D ^ 4 := by field_simp [hD_pos.ne']
      have hpt : (p0 (μ p) : ℝ) * t * (1 - t) = 1 / 4 := by rw [hp0_1]; dsimp only [t]; norm_num
      rw [hpt]
      calc (p1 (μ p) : ℝ) ^ 2 * xiBar t (μ p) ^ 2 / D ^ 4 * (1 / 4)
          ≤ (16 / (p : ℝ) ^ 2) * (1 / 4) :=
              mul_le_mul_of_nonneg_right (h1.trans hinv) (by norm_num)
        _ = 4 / (p : ℝ) ^ 2 := by ring
    have hterm2 : (p0 (μ p) : ℝ) ^ 2 * t ^ 2 / D ^ 4 *
        ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j)) ≤ 64 / (p : ℝ) ^ 2 := by
      have hsum_le : ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j)) ≤ (p : ℝ) := by
        calc ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j))
            ≤ ∑ _j ∈ H1 (μ p), (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                have h1 := xiFun_pos t (μ p j)
                have h2 := xiFun_lt_one ht (μ p j)
                nlinarith
          _ = (p1 (μ p) : ℝ) := by simp [p1_def]
          _ ≤ (p : ℝ) := by exact_mod_cast (p0_add_p1 (μ p) ▸ Nat.le_add_left _ _)
      have hD4 : (p : ℝ) ^ 4 / 256 ≤ D ^ 4 := by
        have h1 : (p : ℝ) ^ 2 / 16 ≤ D ^ 2 := by nlinarith
        nlinarith [sq_nonneg (p : ℝ), sq_nonneg D]
      have hnum : (p0 (μ p) : ℝ) ^ 2 * t ^ 2 = 1 / 4 := by rw [hp0_1]; dsimp only [t]; norm_num
      have hinv4 : (D ^ 4)⁻¹ ≤ 256 / (p : ℝ) ^ 4 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hD_pos 4) (pow_pos hp_pos 4)]
        linarith
      have hsum_nn : 0 ≤ ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j)) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (xiFun_pos t (μ p j)).le (sub_nonneg.mpr (xiFun_lt_one ht (μ p j)).le)
      rw [hnum, div_eq_mul_inv]
      calc (1 / 4 : ℝ) * (D ^ 4)⁻¹ * ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j))
          ≤ (1 / 4 : ℝ) * (256 / (p : ℝ) ^ 4) * (p : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv4 (by norm_num)) hsum_le hsum_nn
                (by positivity)
        _ = 64 / (p : ℝ) ^ 3 := by field_simp [hp_pos.ne']; ring
        _ ≤ 64 / (p : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (pow_pos hp_pos 3) (pow_pos hp_pos 2)]
              have hp2_le_p3 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
                have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
                nlinarith
              nlinarith [sq_nonneg (p : ℝ)]
    have hsum_bd : ((p1 (μ p) : ℝ) ^ 2 * xiBar t (μ p) ^ 2 / D ^ 4 *
          ((p0 (μ p) : ℝ) * t * (1 - t)) + (p0 (μ p) : ℝ) ^ 2 * t ^ 2 / D ^ 4 *
          ∑ j ∈ H1 (μ p), xiFun t (μ p j) * (1 - xiFun t (μ p j))) ≤ 68 / (p : ℝ) ^ 2 :=
      calc _ ≤ 4 / (p : ℝ) ^ 2 + 64 / (p : ℝ) ^ 2 := add_le_add hterm1 hterm2
        _ = 68 / (p : ℝ) ^ 2 := by ring
    calc (p : ℝ) ^ 4 * _ ≤ (p : ℝ) ^ 4 * (68 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (pow_nonneg hp_pos.le 4)
      _ = 68 * (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
  set c_xi : ℝ := xiFun t 2 * (1 - xiFun t 2)
  have hc_xi_pos : 0 < c_xi := mul_pos (xiFun_pos t 2) (sub_pos.mpr (xiFun_lt_one ht 2))
  have hR4_low : ∀ p : ℕ, 2 ≤ p →
      (c_xi / 2) ^ 2 * (p : ℝ) ^ 2 ≤
        ∫ z, (RCount t z - ∫ z', RCount t z' ∂P p) ^ 4 ∂P p := fun p hp => by
    have _instP : IsProbabilityMeasure (P p) := (HasLaw.id : HasLaw id _ (P p)).isProbabilityMeasure
    have hcs := sq_integral_sq_le_integral_pow_four (P p)
      (fun z => RCount t z - ∫ z', RCount t z' ∂P p)
      ((measurable_RCount t).aemeasurable.sub_const _)
      ⟨2 * (p : ℝ), fun z => by
        have h0 := RCount_nonneg t z
        have h1 := RCount_le_card t z
        have hm0 : 0 ≤ ∫ z', RCount t z' ∂P p := integral_nonneg fun z' => RCount_nonneg t z'
        have hm1 : ∫ z', RCount t z' ∂P p ≤ (p : ℝ) := by
          have hp_pos_nat : 0 < p := by omega
          have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp_pos_nat).ne'
          have hintR : Integrable (fun z' => RCount t z') (P p) :=
            ((memLp_RBar aemeasurable_id t 1).integrable le_rfl |>.const_mul p).congr
              (ae_of_all _ fun z' => by
                change (p : ℝ) * RBar t z' = RCount t z'
                rw [RBar_def]; field_simp [hp_ne])
          simpa using integral_mono hintR (integrable_const (p : ℝ)) fun z' => RCount_le_card t z'
        rw [abs_le]; constructor <;> linarith⟩
    have hvarR_eq : (∫ z, (RCount t z - ∫ z', RCount t z' ∂P p) ^ 2 ∂P p) =
        Var[RCount t; P p] := (variance_eq_integral (measurable_RCount t).aemeasurable).symm
    have hmem_ind : ∀ j : Fin p,
        MemLp (fun z : EuclideanSpace ℝ (Fin p) => testInd t z j) 2 (P p) :=
      fun j => memLp_testInd aemeasurable_id t j 2
    have hvarR_ge : (c_xi / 2) * (p : ℝ) ≤ Var[RCount t; P p] := by
      have hR : RCount t = ∑ j : Fin p, fun z => testInd t z j := by ext z; simp [RCount_def]
      rw [hR, variance_sum hmem_ind]
      have hcov_eq : ∀ i j : Fin p,
          cov[fun z => testInd t z i, fun z => testInd t z j; P p] =
            if i = j then xiFun t (μ p i) * (1 - xiFun t (μ p i)) else 0 := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
            covariance_self (hmem_ind i).aemeasurable]
          exact variance_testInd_eq (HasLaw.id) (hSigma p) (hdiag p) ht i
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
          exact hcov_zero p i j hij
      simp_rw [hcov_eq]
      have hdiag_sum : (∑ i : Fin p, ∑ j : Fin p,
          if i = j then xiFun t (μ p i) * (1 - xiFun t (μ p i)) else 0) =
          ∑ i : Fin p, xiFun t (μ p i) * (1 - xiFun t (μ p i)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [show (∑ j : Fin p, if i = j then xiFun t (μ p i) * (1 - xiFun t (μ p i)) else 0) =
              ∑ j : Fin p, if j = i then xiFun t (μ p i) * (1 - xiFun t (μ p i)) else 0 by
                refine Finset.sum_congr rfl fun j _ => by simp only [eq_comm]]
          simp
      rw [hdiag_sum, ← H0_union_H1 (μ p), Finset.sum_union (disjoint_H0_H1 (μ p))]
      have h0_nn : 0 ≤ ∑ i ∈ H0 (μ p), xiFun t (μ p i) * (1 - xiFun t (μ p i)) :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (xiFun_pos t (μ p i)).le (sub_nonneg.mpr (xiFun_lt_one ht (μ p i)).le)
      have h1_eq : ∑ i ∈ H1 (μ p), xiFun t (μ p i) * (1 - xiFun t (μ p i)) =
          (p1 (μ p) : ℝ) * c_xi := by
        have hpt : ∀ i ∈ H1 (μ p), xiFun t (μ p i) * (1 - xiFun t (μ p i)) = c_xi := fun i hi => by
          have hne : μ p i ≠ 0 := (mem_H1_iff (μ p) i).mp hi
          have hval : μ p i = 2 := by
            change (if i.val = 0 then (0 : ℝ) else 2) = 2
            change (if i.val = 0 then (0 : ℝ) else 2) ≠ 0 at hne
            split_ifs at hne ⊢ with h0 <;> [exact absurd rfl hne; rfl]
          rw [hval]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, ← p1_def]
      have hp1_ge : (p : ℝ) / 2 ≤ (p1 (μ p) : ℝ) := by
        rw [hp1_eq p (by omega)]
        have h1 : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : p ≤ 2 * (p - 1))
        linarith
      have h1 : (c_xi / 2) * (p : ℝ) ≤ (p1 (μ p) : ℝ) * c_xi := by nlinarith
      linarith
    have hsq : ((c_xi / 2) * (p : ℝ)) ^ 2 ≤ Var[RCount t; P p] ^ 2 :=
      pow_le_pow_left₀ (by positivity) hvarR_ge 2
    rw [hvarR_eq] at hcs
    linarith [hsq, hcs]
  have heps_pos : 0 < (c_xi / 2) ^ 2 / (2 * 68) := by positivity
  obtain ⟨p, hbd, hp2⟩ := ((ho.bound heps_pos).and (eventually_ge_atTop 2)).exists
  have h1 := hR4_low p hp2
  have h2 := hvar_m_up p hp2
  have hnn_lhs : 0 ≤ ∫ z, (RCount t z - ∫ z', RCount t z' ∂P p) ^ 4 ∂P p :=
    fourth_moment_nonneg (P p) (RCount t)
  have hnn_rhs : 0 ≤ (p : ℝ) ^ 4 * Var[fun z => mTerm t (μ p) z; P p] :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (variance_nonneg _ _)
  rw [Real.norm_of_nonneg hnn_lhs, Real.norm_of_nonneg hnn_rhs] at hbd
  have h3 : (c_xi / 2) ^ 2 * (p : ℝ) ^ 2 ≤ ((c_xi / 2) ^ 2 / (2 * 68)) * (68 * (p : ℝ) ^ 2) := by
    calc (c_xi / 2) ^ 2 * (p : ℝ) ^ 2
        ≤ ∫ z, (RCount t z - ∫ z', RCount t z' ∂P p) ^ 4 ∂P p := h1
      _ ≤ ((c_xi / 2) ^ 2 / (2 * 68)) * ((p : ℝ) ^ 4 * Var[fun z => mTerm t (μ p) z; P p]) := hbd
      _ ≤ ((c_xi / 2) ^ 2 / (2 * 68)) * (68 * (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 heps_pos.le
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have h4 : (c_xi / 2) ^ 2 * (p : ℝ) ^ 2 =
      2 * (((c_xi / 2) ^ 2 / (2 * 68)) * (68 * (p : ℝ) ^ 2)) := by
    ring
  have hpos_half : 0 < ((c_xi / 2) ^ 2 / (2 * 68)) * (68 * (p : ℝ) ^ 2) := by positivity
  linarith

end Lemma7Erratum

end Papers.arxiv_2207_00926

end
