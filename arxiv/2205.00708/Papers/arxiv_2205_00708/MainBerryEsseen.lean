module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Papers.arxiv_2205_00708.PreliminaryBerryEsseen
public import Papers.arxiv_2205_00708.TensorSigmaApprox
public import Papers.arxiv_2205_00708.VarianceFormula

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2205_00708.BerryEsseenVarianceBridge

/-!
# Section 1.3 & Section 11.3: Main Berry–Esseen Estimate (Theorem `t1.4`)

Formalizes the main Berry–Esseen normal-approximation theorem (Theorem `t1.4`,
`\label{e1.11}`–`\label{e1.15}`) and its scale-invariant formulation (Remark `r1.6`) from
`arXiv:2205.00708v3`, using standard Lean axioms only.

The proof combines the sharpened preliminary Berry–Esseen estimate
(`preliminary_berry_esseen_tight`), a tight `2 / 3` centered Gaussian variance-difference
Kolmogorov bound, a refined decomposition of `tensorB` into overlap sizes `s = 0`, `s = 1`,
and `s ≥ 2`, the contraction variance formula (`variance_tensorInner_eq`), the lower bound
`neg_le_tensorSigma`, the sharp cubic centering inequality (`sum_abs_sub_avg_cube_le`), and
the factorial Hoeffding seminorm bound (`tensorSeminorm_hoeffding_sumPrefix_sq_le_factorial`).

## Main declarations

- `main_berry_esseen`: Theorem `t1.4` (`\label{e1.11}`–`\label{e1.15}`), the Berry–Esseen bound
  `d_K(⟨θ, X⟩, N(0, σ²)) ≤ E₁ + E₂ + E₃` under `‖θ‖₁ = 1`.
- `main_berry_esseen_of_seminorm_pos`: Remark `r1.6`, the rescaled version for any `θ` with
  `0 < ‖θ‖₁`.
- `exists_main_berry_esseen_witness`: concrete nontrivial witness (`d = 1`, `n = 720`, `α = 1 / 2`,
  i.i.d. Rademacher variables on `Fin 720 → Bool`) jointly satisfying all hypotheses of
  `main_berry_esseen` with strictly positive variance.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{subsec1.3}`, `\label{t1.4}` (`\label{e1.11}`–`\label{e1.15}`), `\label{r1.6}`,
  `\label{subsec11.3}` (`\label{e11.33}`–`\label{e11.37}`).

## Formalization notes

None.
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Theorem `t1.4` and Rescaled Form (Remark `r1.6`) -/

section MainTheorem

private lemma variance_sub_sq_mul_delta_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) (hθ1 : tensorSeminorm 1 hd θ = 1) :
    variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P -
        (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X =
      tensorDelta h2d 0 (Nat.zero_le d) P X * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1) -
        ((d : ℝ) ^ 2 - 1) * tensorDelta h2d 0 (Nat.zero_le d) P X +
        ∑ s ∈ Finset.Icc 2 d,
          if hsd : s ≤ d then
            (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
              tensorSigma h2d s hsd P X * tensorSeminorm s hsd θ ^ 2
          else 0 := by
  rw [variance_tensorInner_eq h2d hA1 hA2 hA3]
  have hsplit : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0d : (0 : ℕ) ≤ d := Nat.zero_le d
  have hsig0 : tensorSigma h2d 0 h0d P X = tensorDelta h2d 0 h0d P X := by
    rw [tensorSigma_def, Fin.sum_univ_one]; simp
  have hsig1 : tensorSigma h2d 1 hd P X =
      tensorDelta h2d 1 hd P X - tensorDelta h2d 0 h0d P X := by
    rw [tensorSigma_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Fin.val_one, Nat.sub_self, Nat.choose_self, pow_zero]
    ring
  simp only [h0d, hd, ↓reduceDIte, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one,
    one_pow, one_mul, Nat.choose_one_right, Nat.factorial_one, mul_one, hsig0, hsig1, hθ1]
  ring

private lemma sqrt_two_pi_exp_one_gt_four : (4 : ℝ) < Real.sqrt (2 * Real.pi * Real.exp 1) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

private lemma main_berry_esseen_E2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} {θ : (Fin d → Fin n) → ℝ}
    {σ₁sq : ℝ} (hδ1_pos : 0 < tensorDelta h2d 1 hd P X)
    (hσ₁_low : (3 / 4 : ℝ) * (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X ≤ σ₁sq) :
    (2 : ℝ) ^ 22 * 451 * (d : ℝ) ^ 3 *
        ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / Real.sqrt σ₁sq ^ 3) *
        ∑ j : Fin n, |(∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i) -
          (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 ≤
      (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
        tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) *
        ∑ j : Fin n,
          |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3 := by
  have hn_pos_nat : 0 < n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ₁_pos : 0 < σ₁sq := lt_of_lt_of_le (by positivity) hσ₁_low
  let z : Fin n → ℝ := fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i
  have hsum_z : ∑ j : Fin n, z j = ∑ i : Fin d → Fin n, θ i :=
    Finset.sum_fiberwise_of_maps_to (g := fun i : Fin d → Fin n ↦ i ⟨0, hd⟩)
      (fun _ _ ↦ Finset.mem_univ _) θ
  have hcube : (∑ j : Fin n, |z j - (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3) ≤
      (3 / 2 : ℝ) * ∑ j : Fin n, |z j| ^ 3 := by
    rw [← hsum_z]; exact sum_abs_sub_avg_cube_le hn_pos_nat z
  have hsqrt_low :
      (1 / 2 : ℝ) * (d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X) ≤ Real.sqrt σ₁sq := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hδ1_pos.le]; nlinarith [sq_nonneg (d : ℝ)]
  have hpow3_low : (1 / 8 : ℝ) * (d : ℝ) ^ 3 * tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ) ≤
      Real.sqrt σ₁sq ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hsqrt_low 3
    have hrpow : Real.sqrt (tensorDelta h2d 1 hd P X) ^ 3 =
        tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ1_pos.le]; norm_num
    rw [mul_pow, mul_pow, hrpow] at hpow
    linarith [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]
  have hinv_le : (d : ℝ) ^ 3 / Real.sqrt σ₁sq ^ 3 ≤
      8 / tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr hσ₁_pos) 3) (Real.rpow_pos_of_pos hδ1_pos _)]
    linarith
  have hI3_nn : 0 ≤ ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hz3_nn : 0 ≤ ∑ j : Fin n, |z j| ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
  change (2 : ℝ) ^ 22 * 451 * (d : ℝ) ^ 3 *
      ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) / Real.sqrt σ₁sq ^ 3) *
      (∑ j : Fin n, |z j - (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3) ≤
    (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
      tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) * (∑ j : Fin n, |z j| ^ 3)
  calc _ = ((2 : ℝ) ^ 22 * 451) * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) *
            ((d : ℝ) ^ 3 / Real.sqrt σ₁sq ^ 3) *
            (∑ j : Fin n, |z j - (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3) := by ring
    _ ≤ ((2 : ℝ) ^ 22 * 451) * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) *
          (8 / tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) * ((3 / 2 : ℝ) * ∑ j : Fin n,
            |z j| ^ 3) := by
        have h1 : 0 ≤ ((2 : ℝ) ^ 22 * 451) * (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) := by positivity
        have h2 : 0 ≤ (d : ℝ) ^ 3 / Real.sqrt σ₁sq ^ 3 := by positivity
        have h3 : 0 ≤ ∑ j : Fin n, |z j - (∑ i : Fin d → Fin n, θ i) / (n : ℝ)| ^ 3 :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
        gcongr
    _ = ((2 : ℝ) ^ 22 * 5412) * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
          tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) * (∑ j : Fin n, |z j| ^ 3) := by ring
    _ ≤ (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
          tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) * (∑ j : Fin n, |z j| ^ 3) := by
        have hf : 0 ≤ ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
            tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) * (∑ j : Fin n, |z j| ^ 3) := by positivity
        have hnum : (2 : ℝ) ^ 22 * 5412 ≤ (2 : ℝ) ^ 36 := by norm_num
        nlinarith

private lemma main_berry_esseen_E3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} {σ₁sq : ℝ}
    (hδ1_pos : 0 < tensorDelta h2d 1 hd P X)
    (hσ₁_low : (3 / 4 : ℝ) * (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X ≤ σ₁sq)
    (hE3_lt : 3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
      (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s hsd θ else 0) < 1) :
    (2 * Real.sqrt 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ)) /
        Real.sqrt σ₁sq) *
      (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) else 0) +
    (2 / 3 : ℝ) * (1 / ((d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X)) *
      (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
          |tensorSigma h2d s hsd P X| * tensorSeminorm s hsd θ ^ 2 else 0) ≤
    3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
      (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s hsd θ else 0) := by
  have hn_pos_nat : 0 < n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_ge : (720 : ℝ) ≤ tensorKappa d := tensorKappa_ge_720 hd
  have hκ_pos : 0 < tensorKappa d := tensorKappa_pos hd
  set c₈ : ℝ := 8 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)
  set pref : ℝ := 2 * Real.sqrt 2 * (5 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ))
  have hc₈_nn : 0 ≤ c₈ := by positivity
  have h16_eq : 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) = 2 * c₈ := by dsimp only [c₈]; ring
  let a : ℕ → ℝ := fun s ↦ if hsd : s ≤ d then
      (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
        ((Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) * tensorSeminorm s hsd θ)
    else 0
  set S : ℝ := ∑ s ∈ Finset.Icc 2 d, a s
  have ha_nn : ∀ s ∈ Finset.Icc 2 d, 0 ≤ a s := fun s _ ↦ by
    dsimp only [a]; split_ifs
    · have := tensorSeminorm_nonneg s ‹s ≤ d› θ; positivity
    · exact le_rfl
  have hS_nn : 0 ≤ S := Finset.sum_nonneg ha_nn
  have hE3_eq :
      3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
        (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            tensorSeminorm s hsd θ else 0) = 3 * tensorKappa d * S := by
    rw [mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [a]; split_ifs
    · rw [h16_eq]
    · ring
  rw [hE3_eq] at hE3_lt ⊢
  have hsqrt_σ₁ : (Real.sqrt 3 / 2) * ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X)) ≤
      Real.sqrt σ₁sq := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
      Real.sq_sqrt hδ1_pos.le]; linarith
  have hinv_σ₁ : 1 / Real.sqrt σ₁sq ≤
      (2 / Real.sqrt 3) * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) :=
    (one_div_le_one_div_of_le (by positivity) hsqrt_σ₁).trans_eq (by
      field_simp [show Real.sqrt 3 ≠ 0 by positivity, hd_pos.ne',
        show Real.sqrt (tensorDelta h2d 1 hd P X) ≠ 0 by positivity])
  have hpart1 : (pref / Real.sqrt σ₁sq) *
      (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (tensorSigma h2d s hsd P X + c₈) *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) else 0) ≤
      (2 / 3 : ℝ) * (tensorKappa d * S) := by
    have hsum_le :
        (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (tensorSigma h2d s hsd P X + c₈) *
            tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) else 0) ≤
          Real.sqrt 12 * ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
            (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) * tensorSeminorm s hsd θ else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have h2s : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2
      simp only [hsd, ↓reduceDIte]
      have hsqrt_sig : Real.sqrt (tensorSigma h2d s hsd P X + c₈) ≤
          Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) := Real.sqrt_le_sqrt (by linarith)
      have hsem_le : tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) ≤
          Real.sqrt 12 * Real.sqrt (s.factorial : ℝ) * tensorSeminorm s hsd θ := by
        have hsq := tensorSeminorm_hoeffding_sumPrefix_sq_le_factorial hn_pos_nat h2s hsd θ
        have hrhs : (Real.sqrt 12 * Real.sqrt (s.factorial : ℝ) * tensorSeminorm s hsd θ) ^ 2 =
            12 * (s.factorial : ℝ) * tensorSeminorm s hsd θ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
        exact le_of_sq_le_sq (hsq.trans_eq hrhs.symm)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (tensorSeminorm_nonneg s hsd θ))
      have h1 : 0 ≤ (Nat.choose d s : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ Real.sqrt (tensorSigma h2d s hsd P X + c₈) := Real.sqrt_nonneg _
      have h3 : 0 ≤ tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) :=
        tensorSeminorm_nonneg _ _ _
      calc (Nat.choose d s : ℝ) * Real.sqrt (tensorSigma h2d s hsd P X + c₈) *
              tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ))
          ≤ (Nat.choose d s : ℝ) * Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) *
              (Real.sqrt 12 * Real.sqrt (s.factorial : ℝ) * tensorSeminorm s hsd θ) := by gcongr
        _ = Real.sqrt 12 * ((Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
              Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) * tensorSeminorm s hsd θ) := by ring
    have hcoeff_le : pref * (2 / Real.sqrt 3) * Real.sqrt 12 ≤ (2 / 3 : ℝ) * tensorKappa d := by
      have h12 : Real.sqrt 12 / Real.sqrt 3 = 2 := by
        rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 12), show (12 : ℝ) / 3 = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hsimp : pref * (2 / Real.sqrt 3) * Real.sqrt 12 =
          40 * Real.sqrt 2 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) := by
        calc _ = 20 * Real.sqrt 2 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) *
                (Real.sqrt 12 / Real.sqrt 3) := by dsimp only [pref]; ring
          _ = 40 * Real.sqrt 2 * (d : ℝ) ^ 2 * Real.exp d * ((2 * d).factorial : ℝ) := by
              rw [h12]; ring
      rw [hsimp, tensorKappa_def]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hexp : Real.exp d ≤ (3 : ℝ) ^ d := by
        rw [show (d : ℝ) = (d : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) d
      have hpow18 : 6 * (3 : ℝ) ^ d ≤ (18 : ℝ) ^ d := by
        have h6 : (6 : ℝ) ≤ (6 : ℝ) ^ d := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) hd
        calc 6 * (3 : ℝ) ^ d ≤ (6 : ℝ) ^ d * (3 : ℝ) ^ d :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = (18 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have h1 : 40 * Real.sqrt 2 * (d : ℝ) ^ 2 * Real.exp d ≤ 80 * (d : ℝ) ^ 3 * (3 : ℝ) ^ d := by
        have := mul_le_mul (show 40 * Real.sqrt 2 ≤ 80 by linarith) hd3 (sq_nonneg _) (by norm_num)
        linarith [mul_le_mul this hexp (Real.exp_pos _).le (by positivity)]
      have h2 : 80 * (d : ℝ) ^ 3 * (3 : ℝ) ^ d ≤ (40 / 3 : ℝ) * (d : ℝ) ^ 3 * (18 : ℝ) ^ d := by
        linarith [mul_le_mul_of_nonneg_left hpow18
          (show 0 ≤ (40 / 3 : ℝ) * (d : ℝ) ^ 3 by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (h1.trans h2)
        (Nat.cast_nonneg (α := ℝ) (2 * d).factorial)]
    have hS_eq : (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
        (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) * tensorSeminorm s hsd θ else 0) =
              S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [a]; split_ifs <;> ring
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (tensorSigma h2d s hsd P X + c₈) *
          tensorSeminorm s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ)) else 0 :=
      Finset.sum_nonneg fun s _ ↦ by
        split_ifs with hsd
        · have := tensorSeminorm_nonneg s le_rfl (tensorHoeffdingOp (tensorSumPrefix hsd θ))
          positivity
        · exact le_rfl
    calc (pref / Real.sqrt σ₁sq) * _
        ≤ (pref * ((2 / Real.sqrt 3) * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))))) *
            (Real.sqrt 12 * ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
              (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
                Real.sqrt (tensorSigma h2d s hsd P X +
                  2 * c₈) * tensorSeminorm s hsd θ else 0) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_σ₁ (by positivity))
            hsum_le hsum_nn (by positivity)
      _ = (pref * (2 / Real.sqrt 3) * Real.sqrt 12) * S := by rw [← hS_eq]; ring
      _ ≤ ((2 / 3 : ℝ) * tensorKappa d) * S := mul_le_mul_of_nonneg_right hcoeff_le hS_nn
      _ = (2 / 3 : ℝ) * (tensorKappa d * S) := by ring
  have hpart2 : (2 / 3 : ℝ) * (1 / ((d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X)) *
      (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
          |tensorSigma h2d s hsd P X| * tensorSeminorm s hsd θ ^ 2 else 0) ≤
      (2 / 3 : ℝ) * S ^ 2 := by
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_le_sum fun s hs ↦ ?_).trans (sum_sq_le_sq_sum_of_nonneg _ a ha_nn)
    have hsd : s ≤ d := (Finset.mem_Icc.mp hs).2; simp only [a, hsd, ↓reduceDIte]
    have hlow : -c₈ ≤ tensorSigma h2d s hsd P X := neg_le_tensorSigma hd h2d hsd hA1 hA2
    have habs_le : |tensorSigma h2d s hsd P X| ≤ tensorSigma h2d s hsd P X + 2 * c₈ := by
      rw [abs_le]; constructor <;> linarith
    have hrad_nn : 0 ≤ tensorSigma h2d s hsd P X + 2 * c₈ := (abs_nonneg _).trans habs_le
    have hsq_eq :
        ((1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
          ((Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 2 * c₈) * tensorSeminorm s hsd θ)) ^ 2 =
        (1 / ((d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X)) *
          ((Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
            (tensorSigma h2d s hsd P X + 2 * c₈) * tensorSeminorm s hsd θ ^ 2) := by
      rw [mul_pow, one_div, inv_pow, mul_pow, Real.sq_sqrt hδ1_pos.le,
        mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hrad_nn]; ring
    rw [hsq_eq]
    have h1 : 0 ≤ (1 / ((d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X)) := by positivity
    have h2 : 0 ≤ (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) := by positivity
    have h3 : 0 ≤ tensorSeminorm s hsd θ ^ 2 := sq_nonneg _
    gcongr
  have h23 : (2 / 3 : ℝ) * S ^ 2 ≤ (2 / 3 : ℝ) * (tensorKappa d * S) := by
    have : S ≤ 1 := by nlinarith
    have : S ^ 2 ≤ tensorKappa d * S := by nlinarith
    linarith
  have hκS_nn : 0 ≤ tensorKappa d * S := mul_nonneg hκ_pos.le hS_nn
  linarith [hpart1, hpart2, h23, show 3 * tensorKappa d * S = 3 * (tensorKappa d * S) by ring]

private lemma main_berry_esseen_E1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} {α σ₁sq : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
      ((tensorKappa d / (n : ℝ)) ^ α) ≤ tensorDelta h2d 1 hd P X)
    (hθ0_sq_div : tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ) ≤ 1 / 4)
    (hσ₁_low : (3 / 4 : ℝ) * (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X ≤ σ₁sq) :
    let δ₀ : ℝ := tensorDelta h2d 0 (Nat.zero_le d) P X
    let δ₁ : ℝ := tensorDelta h2d 1 hd P X
    let θ₀ : ℝ := tensorSeminorm 0 (Nat.zero_le d) θ
    ((11 / 3 : ℝ) * tensorOsc hd h2d P X ^ (1 - α) + (11 / 3 : ℝ) * tensorB P X ^ (1 - α) +
      (11 / 3 : ℝ) * (tensorKappa d / (n : ℝ)) ^ (1 - α) +
      θ₀ ^ 2 * tensorB P X / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq)) +
    (2 / 3 : ℝ) * (θ₀ ^ 2 / (n : ℝ)) +
    ((2 / 3 : ℝ) * |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| + (2 / 3 : ℝ) * (|δ₀| / δ₁)) ≤
      5 * tensorOsc hd h2d P X ^ (1 - α) + 5 * |δ₀| ^ (1 - α) +
      |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| +
      6 * tensorKappa d / (n : ℝ) ^ (1 - α) + 4 * (θ₀ ^ 2 / (n : ℝ)) := by
  intro δ₀ δ₁ θ₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hκ_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hκ_ge_720 : (720 : ℝ) ≤ tensorKappa d := tensorKappa_ge_720 hd
  have hκ_d2 : 720 * (d : ℝ) ^ 2 ≤ tensorKappa d := seven_twenty_mul_sq_le_tensorKappa hd
  have hδ1_pos : 0 < δ₁ :=
    (Real.rpow_pos_of_pos (div_pos hκ_pos hn_pos) α).trans_le ((le_max_right _ _).trans hnondeg)
  have hκ_rpow_le : (tensorKappa d / (n : ℝ)) ^ (1 - α) ≤ tensorKappa d / (n : ℝ) ^ (1 - α) := by
    rw [Real.div_rpow hκ_pos.le hn_pos.le]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - α ≤ 1)
  have hB_div_δ : tensorB P X / δ₁ ≤ tensorB P X ^ (1 - α) :=
    div_le_rpow_one_sub_of_rpow_le (tensorB_nonneg P X) hδ1_pos hα
      (((le_max_right _ _).trans (le_max_left _ _)).trans hnondeg)
  have hκn_div_δ : (tensorKappa d / (n : ℝ)) / δ₁ ≤ (tensorKappa d / (n : ℝ)) ^ (1 - α) :=
    div_le_rpow_one_sub_of_rpow_le (div_nonneg hκ_pos.le hn_pos.le) hδ1_pos hα
      ((le_max_right _ _).trans hnondeg)
  have hB_rpow_le : tensorB P X ^ (1 - α) ≤
      |δ₀| ^ (1 - α) + (1 / 180 : ℝ) * (tensorKappa d / (n : ℝ) ^ (1 - α)) := by
    have h1 := Real.rpow_le_rpow (tensorB_nonneg P X)
      (tensorB_le_abs_tensorDelta_zero_add hd h2d hA1 hA2) (by linarith : 0 ≤ 1 - α)
    have h2 := rpow_add_le_add_rpow (p := 1 - α) (abs_nonneg δ₀)
      (by positivity : 0 ≤ 4 * (d : ℝ) ^ 2 / (n : ℝ)) (by linarith) (by linarith)
    have h3 : (4 * (d : ℝ) ^ 2 / (n : ℝ)) ^ (1 - α) ≤
        (1 / 180 : ℝ) * (tensorKappa d / (n : ℝ) ^ (1 - α)) := by
      rw [Real.div_rpow (by positivity) hn_pos.le]
      have h4d2_rpow : (4 * (d : ℝ) ^ 2) ^ (1 - α) ≤ 4 * (d : ℝ) ^ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith : 1 - α ≤ 1)
      rw [show (1 / 180 : ℝ) * (tensorKappa d / (n : ℝ) ^ (1 - α)) =
        ((1 / 180 : ℝ) * tensorKappa d) / (n : ℝ) ^ (1 - α) by ring]
      exact div_le_div_of_nonneg_right (h4d2_rpow.trans (by linarith))
        (Real.rpow_nonneg hn_pos.le _)
    linarith
  have hδ0_div_δ1 : |δ₀| / δ₁ ≤
      tensorB P X ^ (1 - α) + (1 / 90 : ℝ) * (tensorKappa d / (n : ℝ) ^ (1 - α)) := by
    have h1 := div_le_div_of_nonneg_right (abs_tensorDelta_zero_le_tensorB_add hd h2d hA1 hA2)
      hδ1_pos.le
    rw [add_div] at h1
    have h2 : (8 * (d : ℝ) ^ 2 / (n : ℝ)) / δ₁ ≤
      (1 / 90 : ℝ) * ((tensorKappa d / (n : ℝ)) / δ₁) := by
      have hnum : 8 * (d : ℝ) ^ 2 / (n : ℝ) ≤ (1 / 90 : ℝ) * (tensorKappa d / (n : ℝ)) := by
        rw [show (1 / 90 : ℝ) * (tensorKappa d / (n : ℝ)) =
          ((1 / 90 : ℝ) * tensorKappa d) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum hδ1_pos.le
    linarith [hB_div_δ, hκn_div_δ, hκ_rpow_le]
  have hmix_le : θ₀ ^ 2 * tensorB P X / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq) ≤
      (1 / 3 : ℝ) * |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| +
      (1 / 3 : ℝ) * (|δ₀| / δ₁) + (1 / 3 : ℝ) * (θ₀ ^ 2 / (n : ℝ)) +
      (1 / 12 : ℝ) * (tensorKappa d / (n : ℝ) ^ (1 - α)) := by
    have hden : 3 * ((d : ℝ) ^ 2 * δ₁) ≤ Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq := by
      nlinarith [sqrt_two_pi_exp_one_gt_four, hσ₁_low, show 0 < (d : ℝ) ^ 2 * δ₁ by positivity]
    have hstep1 : θ₀ ^ 2 * tensorB P X / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ₁sq) ≤
        (1 / 3 : ℝ) * (θ₀ ^ 2 * tensorB P X / ((d : ℝ) ^ 2 * δ₁)) := by
      rw [show (1 / 3 : ℝ) * (θ₀ ^ 2 * tensorB P X / ((d : ℝ) ^ 2 * δ₁)) =
        θ₀ ^ 2 * tensorB P X / (3 * ((d : ℝ) ^ 2 * δ₁)) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (tensorB_nonneg P X))
        (by positivity) hden
    have hBref : tensorB P X ≤ |δ₀| + (d : ℝ) ^ 2 * δ₁ / (n : ℝ) + (d : ℝ) ^ 4 / (n : ℝ) ^ 2 :=
      tensorB_le_refined hd h2d hA1 hA2 hδ1_pos.le
    have hstep2 : θ₀ ^ 2 * tensorB P X / ((d : ℝ) ^ 2 * δ₁) ≤
        θ₀ ^ 2 * |δ₀| / ((d : ℝ) ^ 2 * δ₁) + θ₀ ^ 2 / (n : ℝ) +
        (θ₀ ^ 2 / (n : ℝ)) * ((d : ℝ) ^ 2 / (n : ℝ) / δ₁) := by
      have hmul := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBref (sq_nonneg θ₀))
        (show 0 ≤ (d : ℝ) ^ 2 * δ₁ by positivity)
      refine hmul.trans_eq ?_; field_simp [hd_pos.ne', hδ1_pos.ne', hn_pos.ne']
    have hterm_a : θ₀ ^ 2 * |δ₀| / ((d : ℝ) ^ 2 * δ₁) ≤
        |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| + |δ₀| / δ₁ := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show θ₀ ^ 2 ≤ |θ₀ ^ 2 - 1| + 1 by
          linarith [le_abs_self (θ₀ ^ 2 - 1)]) (abs_nonneg δ₀))
        (show 0 ≤ (d : ℝ) ^ 2 * δ₁ by positivity)
      rw [add_mul, one_mul, add_div] at h1
      have hEq1 : |θ₀ ^ 2 - 1| * |δ₀| / ((d : ℝ) ^ 2 * δ₁) =
          |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| := by
        rw [abs_mul, abs_div, abs_of_pos (show 0 < (d : ℝ) ^ 2 * δ₁ by positivity)]; ring
      have hle2 : |δ₀| / ((d : ℝ) ^ 2 * δ₁) ≤ |δ₀| / δ₁ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hδ1_pos (by
          have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          nlinarith)
      linarith
    have hterm_c : (θ₀ ^ 2 / (n : ℝ)) * ((d : ℝ) ^ 2 / (n : ℝ) / δ₁) ≤
        (1 / 4 : ℝ) * (tensorKappa d / (n : ℝ) ^ (1 - α)) := by
      have hd2_le : (d : ℝ) ^ 2 / (n : ℝ) / δ₁ ≤ tensorKappa d / (n : ℝ) ^ (1 - α) :=
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
          hδ1_pos.le).trans (hκn_div_δ.trans hκ_rpow_le)
      exact mul_le_mul hθ0_sq_div hd2_le (by positivity) (by norm_num)
    linarith
  have hosc_nn : 0 ≤ tensorOsc hd h2d P X ^ (1 - α) :=
    Real.rpow_nonneg (tensorOsc_nonneg hd h2d P X) _
  have hδ0_nn : 0 ≤ |δ₀| ^ (1 - α) := Real.rpow_nonneg (abs_nonneg _) _
  have hκn_nn : 0 ≤ tensorKappa d / (n : ℝ) ^ (1 - α) := by positivity
  have hθ0_nn : 0 ≤ θ₀ ^ 2 / (n : ℝ) := by positivity
  have h6eq : 6 * tensorKappa d / (n : ℝ) ^ (1 - α) = 6 * (tensorKappa d / (n : ℝ) ^ (1 - α)) := by
    ring
  linarith

/-- **Theorem `t1.4` (`\label{e1.11}`–`\label{e1.15}`)**: Main Berry–Esseen estimate for linear
functions `⟨θ, X⟩` of an exchangeable symmetric vanishing-diagonal random tensor `X` under
`IsTensorA1`, `IsTensorA2`, `IsTensorA3`, normalization `‖θ‖₁ = 1`, and the non-degeneracy
condition `max (osc(X)^α) (B(X)^α) ((κ(d)/n)^α) ≤ δ₁(X)` (`α ∈ (0, 1)`). -/
theorem main_berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) (hθ1 : tensorSeminorm 1 hd θ = 1)
    {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
      ((tensorKappa d / (n : ℝ)) ^ α) ≤ tensorDelta h2d 1 hd P X) :
    let σSq : ℝ := variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P
    let E₁ : ℝ :=
      5 * tensorOsc hd h2d P X ^ (1 - α) +
      5 * |tensorDelta h2d 0 (Nat.zero_le d) P X| ^ (1 - α) +
      |tensorDelta h2d 0 (Nat.zero_le d) P X / ((d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X) *
        (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 - 1)| +
      6 * tensorKappa d / (n : ℝ) ^ (1 - α) +
      4 * (tensorSeminorm 0 (Nat.zero_le d) θ ^ 2 / (n : ℝ))
    let E₂ : ℝ :=
      (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
        tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) *
      ∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3
    let E₃ : ℝ :=
      3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
      ∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            tensorSeminorm s hsd θ
        else 0
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      E₁ + E₂ + E₃ := by
  intro σSq E₁ E₂ E₃
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hκ_pos : 0 < tensorKappa d := tensorKappa_pos hd
  set δ₀ : ℝ := tensorDelta h2d 0 (Nat.zero_le d) P X
  set δ₁ : ℝ := tensorDelta h2d 1 hd P X
  set θ₀ : ℝ := tensorSeminorm 0 (Nat.zero_le d) θ
  have hδ1_pos : 0 < δ₁ :=
    (Real.rpow_pos_of_pos (div_pos hκ_pos hn_pos) α).trans_le ((le_max_right _ _).trans hnondeg)
  have hE1_t1 : 0 ≤ 5 * tensorOsc hd h2d P X ^ (1 - α) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (tensorOsc_nonneg hd h2d P X) _)
  have hE1_t2 : 0 ≤ 5 * |δ₀| ^ (1 - α) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  have hE1_t3 : 0 ≤ |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| := abs_nonneg _
  have hE1_t4 : 0 ≤ 6 * tensorKappa d / (n : ℝ) ^ (1 - α) := by positivity
  have hE1_t5 : 0 ≤ 4 * (θ₀ ^ 2 / (n : ℝ)) := by positivity
  have hE1_nn : 0 ≤ E₁ := by dsimp only [E₁]; linarith
  have hE2_nn : 0 ≤ E₂ := by
    dsimp only [E₂]
    have hI : 0 ≤ ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P :=
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    have hS : 0 ≤ ∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
    positivity
  have hE3_nn : 0 ≤ E₃ := by
    dsimp only [E₃]
    have hS : 0 ≤ ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
        (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
          tensorSeminorm s hsd θ else 0 :=
      Finset.sum_nonneg fun s _ ↦ by
        split_ifs; · have := tensorSeminorm_nonneg s ‹s ≤ d› θ; positivity
        · exact le_rfl
    positivity
  by_cases hκn : tensorKappa d ≤ (n : ℝ)
  swap
  · push Not at hκn
    have hn_rpow_le : (n : ℝ) ^ (1 - α) ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith : 1 - α ≤ 1)
    have h1_le : 1 ≤ 6 * tensorKappa d / (n : ℝ) ^ (1 - α) := by
      rw [one_le_div (Real.rpow_pos_of_pos hn_pos _)]; linarith
    exact (kolmogorovSmirnovDist_le_one _ _).trans (by dsimp only [E₁] at hE1_nn ⊢; linarith)
  by_cases hθ0_half : θ₀ ≤ Real.sqrt (n : ℝ) / 2
  swap
  · push Not at hθ0_half
    have hsq : (n : ℝ) / 4 < θ₀ ^ 2 := by
      nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg (n : ℝ)]
    have h1_le : 1 ≤ 4 * (θ₀ ^ 2 / (n : ℝ)) := by
      rw [show 4 * (θ₀ ^ 2 / (n : ℝ)) = (4 * θ₀ ^ 2) / (n : ℝ) by ring, one_le_div hn_pos]; linarith
    exact (kolmogorovSmirnovDist_le_one _ _).trans (by dsimp only [E₁] at hE1_nn ⊢; linarith)
  by_cases hE3_lt : E₃ < 1
  swap
  · push Not at hE3_lt; exact (kolmogorovSmirnovDist_le_one _ _).trans (by linarith)
  have hθ0_lt : θ₀ < Real.sqrt (n : ℝ) := hθ0_half.trans_lt (by linarith [Real.sqrt_pos.mpr hn_pos])
  have hθ0_sq_div : θ₀ ^ 2 / (n : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hn_pos]
    have h := pow_le_pow_left₀ (tensorSeminorm_nonneg 0 (Nat.zero_le d) θ) hθ0_half 2
    rw [div_pow, Real.sq_sqrt hn_pos.le] at h; linarith
  set σ₁sq : ℝ := (d : ℝ) ^ 2 * (1 - θ₀ ^ 2 / (n : ℝ)) * δ₁
  have hσ₁sq_pos : 0 < σ₁sq := sec11Sigma1Sq_pos hd h2d hκn hθ0_lt hnondeg
  have hσ₁_low : (3 / 4 : ℝ) * (d : ℝ) ^ 2 * δ₁ ≤ σ₁sq := by
    dsimp only [σ₁sq]; nlinarith [show 0 ≤ (d : ℝ) ^ 2 * δ₁ by positivity]
  have hσ₁_le : σ₁sq ≤ (d : ℝ) ^ 2 * δ₁ := by
    dsimp only [σ₁sq]
    nlinarith [show 0 ≤ θ₀ ^ 2 / (n : ℝ) by positivity, show 0 ≤ (d : ℝ) ^ 2 * δ₁ by positivity]
  have hprelim := preliminary_berry_esseen_tight hd h2d hκn hA1 hA2 hA3 hθ1 hθ0_lt hα hnondeg
  dsimp only at hprelim
  let v₁ : ℝ≥0 := ⟨σ₁sq, hσ₁sq_pos.le⟩
  let vd : ℝ≥0 := ⟨(d : ℝ) ^ 2 * δ₁, by positivity⟩
  let vσ : ℝ≥0 := ⟨σSq, variance_nonneg _ _⟩
  have htri1 := kolmogorovSmirnovDist_triangle
    (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) (gaussianReal 0 v₁) (gaussianReal 0 vσ)
  have htri2 := kolmogorovSmirnovDist_triangle
    (gaussianReal 0 v₁) (gaussianReal 0 vd) (gaussianReal 0 vσ)
  have hG1 : kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 0 vd) ≤
      (2 / 3 : ℝ) * (θ₀ ^ 2 / (n : ℝ)) := by
    have h := ks_gaussianReal_zero_le_two_thirds_variance_diff hσ₁sq_pos.le
      (show 0 ≤ (d : ℝ) ^ 2 * δ₁ by positivity) (lt_max_of_lt_right (by positivity))
    rw [max_eq_right hσ₁_le] at h
    refine h.trans_eq ?_
    have hdiff : |σ₁sq - (d : ℝ) ^ 2 * δ₁| = (d : ℝ) ^ 2 * δ₁ * (θ₀ ^ 2 / (n : ℝ)) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hσ₁_le)]; dsimp only [σ₁sq]; ring
    rw [hdiff]; field_simp [hd_pos.ne', hδ1_pos.ne']
  have hG2 : kolmogorovSmirnovDist (gaussianReal 0 vd) (gaussianReal 0 vσ) ≤
      (2 / 3 : ℝ) * |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| + (2 / 3 : ℝ) * (|δ₀| / δ₁) +
      (2 / 3 : ℝ) * (1 / ((d : ℝ) ^ 2 * δ₁)) *
        ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
            |tensorSigma h2d s hsd P X| * tensorSeminorm s hsd θ ^ 2 else 0 := by
    have hd2δ_pos : 0 < (d : ℝ) ^ 2 * δ₁ := by positivity
    have h := ks_gaussianReal_zero_le_two_thirds_variance_diff hd2δ_pos.le vσ.2
      (lt_max_of_lt_left hd2δ_pos)
    have hdiv_le : (2 / 3 : ℝ) * |(d : ℝ) ^ 2 * δ₁ - σSq| / max ((d : ℝ) ^ 2 * δ₁) σSq ≤
        (2 / 3 : ℝ) * |σSq - (d : ℝ) ^ 2 * δ₁| / ((d : ℝ) ^ 2 * δ₁) := by
      rw [abs_sub_comm]; exact div_le_div_of_nonneg_left (by positivity) hd2δ_pos (le_max_left _ _)
    refine (h.trans hdiv_le).trans ?_
    have hexp : σSq - (d : ℝ) ^ 2 * δ₁ = _ := variance_sub_sq_mul_delta_one hd h2d hA1 hA2 hA3 hθ1
    set Rabs : ℝ := ∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
      (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
        |tensorSigma h2d s hsd P X| * tensorSeminorm s hsd θ ^ 2 else 0
    have habs_exp : |σSq - (d : ℝ) ^ 2 * δ₁| ≤
        |δ₀ * (θ₀ ^ 2 - 1)| + ((d : ℝ) ^ 2 - 1) * |δ₀| + Rabs := by
      rw [hexp]
      have h1 := abs_add_le (δ₀ * (θ₀ ^ 2 - 1) - ((d : ℝ) ^ 2 - 1) * δ₀)
        (∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
          (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
            tensorSigma h2d s hsd P X * tensorSeminorm s hsd θ ^ 2 else 0)
      have h2 := abs_sub (δ₀ * (θ₀ ^ 2 - 1)) (((d : ℝ) ^ 2 - 1) * δ₀)
      rw [abs_mul ((d : ℝ) ^ 2 - 1), abs_of_nonneg (show 0 ≤ (d : ℝ) ^ 2 - 1 by nlinarith)] at h2
      have h3 : |∑ s ∈ Finset.Icc 2 d, if hsd : s ≤ d then
            (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
              tensorSigma h2d s hsd P X * tensorSeminorm s hsd θ ^ 2 else 0| ≤ Rabs := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
        split_ifs with hsd
        · rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg ((Nat.choose d s : ℝ))),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.factorial),
            abs_of_nonneg (sq_nonneg (tensorSeminorm s hsd θ))]
        · exact abs_zero
      linarith
    have hterm_mid : ((d : ℝ) ^ 2 - 1) * |δ₀| / ((d : ℝ) ^ 2 * δ₁) ≤ |δ₀| / δ₁ := by
      rw [show ((d : ℝ) ^ 2 - 1) * |δ₀| / ((d : ℝ) ^ 2 * δ₁) =
        (((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2) * (|δ₀| / δ₁) by ring]
      exact (mul_le_mul_of_nonneg_right
        ((div_le_one (sq_pos_of_pos hd_pos)).mpr (by linarith))
          (by positivity)).trans_eq (one_mul _)
    have hterm_left : |δ₀ * (θ₀ ^ 2 - 1)| / ((d : ℝ) ^ 2 * δ₁) =
        |δ₀ / ((d : ℝ) ^ 2 * δ₁) * (θ₀ ^ 2 - 1)| := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hd2δ_pos]; ring
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs_exp (by norm_num : (0 : ℝ) ≤ 2 / 3)) hd2δ_pos.le
    refine hmul.trans ?_
    rw [mul_add, mul_add, add_div, add_div, mul_div_assoc, mul_div_assoc, hterm_left,
      show (2 / 3 : ℝ) * Rabs / ((d : ℝ) ^ 2 * δ₁) =
        (2 / 3 : ℝ) * (1 / ((d : ℝ) ^ 2 * δ₁)) * Rabs by ring]
    linarith
  have hE1_comb := main_berry_esseen_E1_le hd h2d hA1 hA2 hα hnondeg hθ0_sq_div hσ₁_low
  have hE2_comb := main_berry_esseen_E2_le hd h2d hδ1_pos hσ₁_low (X := X) (θ := θ)
  have hE3_comb := main_berry_esseen_E3_le hd h2d hA1 hA2 hδ1_pos hσ₁_low hE3_lt
  linarith

/-- **Remark `r1.6` (Rescaled Theorem `t1.4`)**: Berry–Esseen estimate for any tensor `θ`
satisfying `IsTensorA3 θ` and `0 < tensorSeminorm 1 hd θ`, obtained from `main_berry_esseen` by
rescaling `θ` by `1 / ‖θ‖₁`. -/
theorem main_berry_esseen_of_seminorm_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    {θ : (Fin d → Fin n) → ℝ} (hA3 : IsTensorA3 θ) (hθ1_pos : 0 < tensorSeminorm 1 hd θ)
    {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hnondeg : max (max (tensorOsc hd h2d P X ^ α) (tensorB P X ^ α))
      ((tensorKappa d / (n : ℝ)) ^ α) ≤ tensorDelta h2d 1 hd P X) :
    let c : ℝ := tensorSeminorm 1 hd θ
    let σSq : ℝ := variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P
    let E₁ : ℝ :=
      5 * tensorOsc hd h2d P X ^ (1 - α) +
      5 * |tensorDelta h2d 0 (Nat.zero_le d) P X| ^ (1 - α) +
      |tensorDelta h2d 0 (Nat.zero_le d) P X / ((d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X) *
        ((tensorSeminorm 0 (Nat.zero_le d) θ / c) ^ 2 - 1)| +
      6 * tensorKappa d / (n : ℝ) ^ (1 - α) +
      4 * ((tensorSeminorm 0 (Nat.zero_le d) θ / c) ^ 2 / (n : ℝ))
    let E₂ : ℝ :=
      (2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂P) /
        tensorDelta h2d 1 hd P X ^ (3 / 2 : ℝ)) *
      ((∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) / c ^ 3)
    let E₃ : ℝ :=
      3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt (tensorDelta h2d 1 hd P X))) *
      ∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd P X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            (tensorSeminorm s hsd θ / c)
        else 0
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
        (gaussianReal 0 ⟨σSq, variance_nonneg _ _⟩) ≤
      E₁ + E₂ + E₃ := by
  intro c σSq E₁ E₂ E₃
  have hc_pos : 0 < c := hθ1_pos
  let θ' : (Fin d → Fin n) → ℝ := fun i ↦ c⁻¹ * θ i
  have hA3' : IsTensorA3 θ' := by
    rw [isTensorA3_iff] at hA3 ⊢
    exact ⟨fun i τ ↦ by dsimp only [θ']; rw [hA3.1 i τ],
      fun i hi ↦ by dsimp only [θ']; rw [hA3.2 i hi, mul_zero]⟩
  have hsem' : ∀ (s : ℕ) (hs : s ≤ d), tensorSeminorm s hs θ' = tensorSeminorm s hs θ / c := by
    intro s hs; rw [tensorSeminorm_def, tensorSeminorm_def]
    have hsum : (∑ j : Fin s → Fin n, (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ' i) ^ 2) =
        (c⁻¹) ^ 2 * ∑ j : Fin s → Fin n,
          (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), θ i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [θ']; rw [← Finset.mul_sum, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc_pos.le), div_eq_inv_mul]
  have hθ1' : tensorSeminorm 1 hd θ' = 1 := by rw [hsem' 1 hd]; exact div_self hc_pos.ne'
  have hmain := main_berry_esseen hd h2d hA1 hA2 hA3' hθ1' hα hnondeg
  dsimp only at hmain
  have hinner' : (fun ω ↦ tensorInner θ' (fun i ↦ X i ω)) =
      fun ω ↦ c⁻¹ * tensorInner θ (fun i ↦ X i ω) := by
    funext ω; simp only [tensorInner_apply, θ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvar' : variance (fun ω ↦ tensorInner θ' (fun i ↦ X i ω)) P = (c⁻¹) ^ 2 * σSq := by
    rw [hinner', variance_const_mul]
  let v : ℝ≥0 := ⟨σSq, variance_nonneg _ _⟩
  let v' : ℝ≥0 := ⟨variance (fun ω ↦ tensorInner θ' (fun i ↦ X i ω)) P, variance_nonneg _ _⟩
  have hks_eq :
      kolmogorovSmirnovDist (P.map (fun ω ↦ tensorInner θ' (fun i ↦ X i ω))) (gaussianReal 0 v') =
      kolmogorovSmirnovDist (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) (gaussianReal 0 v) := by
    have hmeas_inner : AEMeasurable (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
      rw [show (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) = fun ω ↦ ∑ i, θ i * X i ω from
        funext fun _ ↦ tensorInner_apply _ _]
      exact (memLp_finsetSum Finset.univ fun i _ ↦
        (hA1.memLp_two i).const_mul (θ i)).aestronglyMeasurable.aemeasurable
    have _ : IsProbabilityMeasure (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_inner).mpr inferInstance
    symm
    rw [← kolmogorovSmirnovDist_map_affine (P.map (fun ω ↦ tensorInner θ (fun i ↦ X i ω)))
      (gaussianReal 0 v) (inv_pos.mpr hc_pos) 0]
    congr 1
    · rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas_inner]
      congr 1; funext ω; simp only [Function.comp_apply, add_zero]; exact (congrFun hinner' ω).symm
    · simp only [add_zero]; rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (c⁻¹) ^ 2 * σSq = _; exact hvar'.symm
  change kolmogorovSmirnovDist _ (gaussianReal 0 v) ≤ _; rw [← hks_eq]; refine hmain.trans_eq ?_
  have hcube' :
      (∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ' i| ^ 3) =
        (∑ j : Fin n, |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) /
          c ^ 3 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [θ']
    rw [← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), mul_pow, inv_pow,
      div_eq_inv_mul]
  dsimp only [E₁, E₂, E₃]; rw [hsem' 0 (Nat.zero_le d), hcube']; congr 1; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs with hsd; · rw [hsem' s hsd]
  · rfl

end MainTheorem

/-! ## Concrete Nontrivial Non-Vacuity Witness -/

section Witness

private lemma exists_rademacher_witness_for (n : ℕ) (h2 : 2 * 1 ≤ n) (h720 : 720 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin 1 → Fin n) → Ω → ℝ) (θ : (Fin 1 → Fin n) → ℝ) (α : ℝ),
      Nontrivial Ω ∧ IsTensorA1 P X ∧ IsTensorA2 P X ∧ IsTensorA3 θ ∧
      tensorSeminorm 1 (le_refl 1) θ = 1 ∧ (0 < α ∧ α < 1) ∧
      max (max (tensorOsc (le_refl 1) h2 P X ^ α) (tensorB P X ^ α))
        ((tensorKappa 1 / (n : ℝ)) ^ α) ≤ tensorDelta h2 1 (le_refl 1) P X ∧
      0 < variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  let z0 : Fin n := ⟨0, hn_pos_nat⟩
  let μ₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    rw [← two_mul]; simp [ENNReal.mul_inv_cancel]⟩
  let P : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin 1 → Fin n) → (Fin n → Bool) → ℝ := fun i ω ↦ sign (ω (i 0))
  let θ : (Fin 1 → Fin n) → ℝ := fun i ↦ if i 0 = z0 then 1 else 0
  have hsign_sq : ∀ b : Bool, sign b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [sign]
  have hsign_abs : ∀ b : Bool, |sign b| = 1 := fun b ↦ by cases b <;> norm_num [sign]
  have hsign_enorm : ∀ b : Bool, ‖sign b‖ₑ = 1 := fun b ↦ by cases b <;> simp [sign]
  have hint_μ₀ (f : Bool → ℝ) : ∫ b, f b ∂μ₀ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    rw [integral_add_measure ((integrable_dirac (by norm_num)).smul_measure (by simp))
      ((integrable_dirac (by norm_num)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
  have hmeas_X : ∀ i : Fin 1 → Fin n, Measurable (X i) := fun i ↦
    (Measurable.of_discrete (f := sign)).comp (measurable_pi_apply (i 0))
  have hX_mean : ∀ i : Fin 1 → Fin n, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ₀) (i 0)
    dsimp only [X]
    rw [← integral_map (measurable_pi_apply (i 0)).aemeasurable
      (Measurable.of_discrete (f := sign)).aestronglyMeasurable, hmp.map_eq, hint_μ₀]
    norm_num [sign]
  have hA1 : IsTensorA1 P X := by
    rw [isTensorA1_iff]; intro i
    refine ⟨(hmeas_X i).aemeasurable, hX_mean i, ?_, ?_⟩
    · simp only [X, hsign_sq, integral_const, probReal_univ, one_smul, le_refl]
    · simp only [X, hsign_enorm, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]
      exact ENNReal.one_lt_top
  have hA2 : IsTensorA2 P X := by
    rw [isTensorA2_iff]
    refine ⟨fun _ i τ ↦ by simp [X, Function.comp_apply, Fin.eq_zero (τ 0)], ?_,
      fun _ _ hi ↦ absurd (fun a b _ ↦ Subsingleton.elim a b) hi⟩
    rw [isExchangeableFinTensor_iff]; intro π
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ₀) π.symm
    have hcomp : (fun ω (i : Fin 1 → Fin n) ↦ X (π ∘ i) ω) =
        (fun ω (i : Fin 1 → Fin n) ↦ X i ω) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) π.symm) := by
      funext ω i; simp [X, Function.comp_apply, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft_apply]
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun i ↦ hmeas_X i)
      (MeasurableEquiv.measurable _), hmp.map_eq]
  have hA3 : IsTensorA3 θ := by
    rw [isTensorA3_iff]
    exact ⟨fun i τ ↦ by simp [θ, Function.comp_apply, Fin.eq_zero (τ 0)],
      fun _ hi ↦ absurd (fun a b _ ↦ Subsingleton.elim a b) hi⟩
  have hθ1 : tensorSeminorm 1 (le_refl 1) θ = 1 := by
    rw [tensorSeminorm_self, Finset.sum_eq_single (fun _ : Fin 1 ↦ z0)]
    · simp [θ]
    · intro i _ hne
      simp [θ, show i 0 ≠ z0 from fun h ↦ hne (funext fun r ↦ by rw [Fin.eq_zero r]; exact h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hδ1 : tensorDelta h2 1 (le_refl 1) P X = 1 := by
    rw [tensorDelta_def, show canonOverlapIdx h2 1 (le_refl 1) = canonIdx₀ h2 from
      funext fun r ↦ by fin_cases r; rfl]
    simp only [X, ← sq, hsign_sq, integral_const, probReal_univ, one_smul]
  have hosc : tensorOsc (le_refl 1) h2 P X = 0 := by
    rw [tensorOsc_def, hδ1]
    have hpw : ∀ ω : Fin n → Bool,
        |(1 / (n : ℝ)) * ∑ j : Fin n, ((1 / (n : ℝ) ^ (1 - 1)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin 1 → Fin n ↦ i ⟨0, le_refl 1⟩ = j), X i ω) ^ 2 -
          1| = 0 := fun ω ↦ by
      have hterm : ∀ j : Fin n, ((1 / (n : ℝ) ^ (1 - 1)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin 1 → Fin n ↦ i ⟨0, le_refl 1⟩ = j),
            X i ω) ^ 2 = 1 := fun j ↦ by
        have hfilt : Finset.univ.filter (fun i : Fin 1 → Fin n ↦ i ⟨0, le_refl 1⟩ = j) =
            {fun _ ↦ j} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ funext fun r ↦ by rw [Fin.eq_zero r]; exact h, fun h ↦ by rw [h]⟩
        rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, div_one, one_mul]
        exact hsign_sq (ω j)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        one_div_mul_cancel hn_pos.ne', sub_self, abs_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpw), integral_zero]
  have hB_le : tensorB P X ≤ 1 := by
    rw [tensorB_def]
    have hpw : ∀ ω : Fin n → Bool, ((1 / (n : ℝ) ^ 1) * ∑ i : Fin 1 → Fin n, X i ω) ^ 2 ≤ 1 :=
      fun ω ↦ by
      have habs : |(1 / (n : ℝ) ^ 1) * ∑ i : Fin 1 → Fin n, X i ω| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / (n : ℝ) ^ 1) * |∑ i : Fin 1 → Fin n, X i ω|
            ≤ (1 / (n : ℝ) ^ 1) * ∑ i : Fin 1 → Fin n, |X i ω| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = (1 / (n : ℝ) ^ 1) * ∑ _i : Fin 1 → Fin n, (1 : ℝ) := by
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ hsign_abs (ω (i 0))
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one,
                pow_one, pow_one, one_div_mul_cancel hn_pos.ne']
      simpa using sq_le_sq.mpr (habs.trans_eq abs_one.symm)
    calc ∫ ω, ((1 / (n : ℝ) ^ 1) * ∑ i : Fin 1 → Fin n, X i ω) ^ 2 ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono
          (((memLp_finsetSum Finset.univ fun i _ ↦ hA1.memLp_two i).const_mul _)).integrable_sq
          (integrable_const 1) hpw
      _ = 1 := by simp
  have hnondeg :
      max (max (tensorOsc (le_refl 1) h2 P X ^ (1 / 2 : ℝ)) (tensorB P X ^ (1 / 2 : ℝ)))
        ((tensorKappa 1 / (n : ℝ)) ^ (1 / 2 : ℝ)) ≤ tensorDelta h2 1 (le_refl 1) P X := by
    rw [hδ1, hosc, Real.zero_rpow (by norm_num)]
    have hκ_rpow : (tensorKappa 1 / (n : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow
        (div_nonneg (tensorKappa_pos (le_refl 1)).le hn_pos.le)
        (by rw [div_le_one hn_pos, tensorKappa_def]; norm_num [Nat.factorial]; exact h720)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (Real.one_rpow (1 / 2))
    have hB_rpow : tensorB P X ^ (1 / 2 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (tensorB_nonneg P X) hB_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact max_le (max_le (by norm_num) hB_rpow) hκ_rpow
  have hvar_pos : 0 < variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P := by
    have hfn : (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) = X (fun _ ↦ z0) := by
      funext ω; rw [tensorInner_apply, Finset.sum_eq_single (fun _ : Fin 1 ↦ z0)]
      · simp [θ]
      · intro i _ hne
        simp [θ, show i 0 ≠ z0 from fun h ↦ hne (funext fun r ↦ by rw [Fin.eq_zero r]; exact h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hfn, variance_eq_sub (hA1.memLp_two (fun _ ↦ z0)), hX_mean (fun _ ↦ z0),
      zero_pow two_ne_zero, sub_zero]
    simp only [Pi.pow_apply, X, hsign_sq, integral_const, probReal_univ, one_smul]; norm_num
  exact ⟨Fin n → Bool, inferInstance, P, inferInstance, X, θ, 1 / 2,
    ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h z0⟩⟩,
    hA1, hA2, hA3, hθ1, by norm_num, hnondeg, hvar_pos⟩

/-- Concrete nontrivial witness (`d = 1`, `n = 720`, `α = 1 / 2`, i.i.d. Rademacher variables on
`Fin 720 → Bool`, coordinate vector `θ = e₀`) jointly satisfying every hypothesis of
`main_berry_esseen` with strictly positive contraction variance `σSq = 1`. -/
theorem exists_main_berry_esseen_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin 1 → Fin 720) → Ω → ℝ) (θ : (Fin 1 → Fin 720) → ℝ) (α : ℝ),
      Nontrivial Ω ∧ IsTensorA1 P X ∧ IsTensorA2 P X ∧ IsTensorA3 θ ∧
      tensorSeminorm 1 (le_refl 1) θ = 1 ∧ (0 < α ∧ α < 1) ∧
      max (max (tensorOsc (le_refl 1) (by decide : 2 * 1 ≤ 720) P X ^ α) (tensorB P X ^ α))
        ((tensorKappa 1 / (720 : ℝ)) ^ α) ≤
        tensorDelta (by decide : 2 * 1 ≤ 720) 1 (le_refl 1) P X ∧
      0 < variance (fun ω ↦ tensorInner θ (fun i ↦ X i ω)) P :=
  exists_rademacher_witness_for 720 (by decide) (le_refl 720)

end Witness

end Papers.arxiv_2205_00708
