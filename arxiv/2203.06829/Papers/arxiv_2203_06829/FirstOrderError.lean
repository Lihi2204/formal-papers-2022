module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.FirstOrderTruncation

/-!
# Error Estimates for the First-Order Stabilized Exponential-SAV Scheme (`sESAV1`)

Convergence analysis of the first-order stabilized exponential scalar auxiliary variable (`sESAV1`)
scheme for the two-dimensional periodic Allen–Cahn equation on $\Omega = (0, L)^2$, following
Section 3.1.2 of Ju–Li–Qiao (`arXiv:2203.06829v2`).

Both convex open-domain formulations (`U ⊆ ℝ` convex and open with `[-β, β] ⊆ U`, covering
singular potentials such as the Flory–Huggins logarithmic potential on `(-1, 1)`) and global `C^2`
formulations are proved directly from smoothness and regularity hypotheses under standard Lean
axioms.

## Main declarations

* **Discrete Gronwall and error-energy inequality**:
  `discrete_gronwall_le`.
* **Fully discrete `sESAV1` global $O(\tau + h^2)$ convergence (Theorem 3.3)**:
  `sESAV1_error_estimate_on_open`,
  `sESAV1_error_estimate`.
* **Semidiscrete `sESAV1` $O(\tau)$ convergence (Remark 4)**:
  `sESAV1_semidiscrete_error_estimate_on_open`,
  `sESAV1_semidiscrete_error_estimate`.
* **Non-degenerate intended-domain joint witness**:
  `exists_decayingMode_sESAV1_error_witness`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Theorem 3.3 (lines 1010–1178): `sESAV1_error_estimate_on_open`,
    `sESAV1_error_estimate`.
  * Remark 4 (lines 1180–1191): `sESAV1_semidiscrete_error_estimate_on_open`,
    `sESAV1_semidiscrete_error_estimate`.

## Formalization Notes

Theorem 3.3 (`sESAV_MBP_rev1.tex:1011`) states qualitatively that the exact solution is *"smooth
enough on $[0, T] \times \overline{\Omega}$"*; `sESAV1_error_estimate_on_open` and
`sESAV1_error_estimate` instantiate this explicitly as `ContDiff ℝ 4 uInit`,
`ContDiff ℝ 4 (Function.uncurry uExact)`, and `ContDiffOn ℝ 2 f U` on convex open
`U ⊇ [-β, β]` (or global `ContDiff ℝ 2 f`), see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

/-! ### 1. Discrete Gronwall Inequality and Global Error Energy Step -/

section DiscreteGronwall

/-- Discrete Gronwall inequality on `[0, n]`: if `0 ≤ W k` and
`W (k + 1) ≤ (1 + α * τ) * W k + τ * B` for all `k < n` with `0 ≤ α`, `0 ≤ B`, `0 < τ`, and
`(n : ℝ) * τ ≤ T`, then `W n ≤ Real.exp (α * T) * (W 0 + T * B)`. -/
theorem discrete_gronwall_le {W : ℕ → ℝ} {α τ B T : ℝ} {n : ℕ}
    (hW_nn : ∀ k ≤ n, 0 ≤ W k) (hα : 0 ≤ α) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hnτ : (n : ℝ) * τ ≤ T)
    (hrec : ∀ k < n, W (k + 1) ≤ (1 + α * τ) * W k + τ * B) :
    W n ≤ Real.exp (α * T) * (W 0 + T * B) := by
  have h1α : 1 ≤ 1 + α * τ := by linarith [mul_nonneg hα hτ.le]
  have h1α0 : 0 ≤ 1 + α * τ := by linarith
  have hbound : ∀ m ≤ n, W m ≤ (1 + α * τ) ^ m * (W 0 + (m : ℝ) * τ * B) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le hm)
      have hmul := mul_le_mul_of_nonneg_left ihm h1α0
      have hpow1 : (1 + α * τ) ^ (m + 1) = (1 + α * τ) * (1 + α * τ) ^ m := pow_succ' _ _
      have hB_mono : τ * B ≤ (1 + α * τ) ^ (m + 1) * (τ * B) :=
        le_mul_of_one_le_left (mul_nonneg hτ.le hB) (one_le_pow₀ h1α)
      calc W (m + 1) ≤ (1 + α * τ) * W m + τ * B := hrec m hm
        _ ≤ (1 + α * τ) * ((1 + α * τ) ^ m * (W 0 + (m : ℝ) * τ * B)) + τ * B :=
            add_le_add_left hmul _
        _ = (1 + α * τ) ^ (m + 1) * (W 0 + (m : ℝ) * τ * B) + τ * B := by rw [hpow1]; ring
        _ ≤ (1 + α * τ) ^ (m + 1) * (W 0 + (m : ℝ) * τ * B) +
              (1 + α * τ) ^ (m + 1) * (τ * B) := add_le_add_right hB_mono _
        _ = (1 + α * τ) ^ (m + 1) * (W 0 + ((m + 1 : ℕ) : ℝ) * τ * B) := by push_cast; ring
  have hpow_exp : (1 + α * τ) ^ n ≤ Real.exp (α * T) := by
    have h1 : (1 + α * τ) ^ n ≤ (Real.exp (α * τ)) ^ n :=
      pow_le_pow_left₀ h1α0 (by linarith [Real.add_one_le_exp (α * τ)]) n
    rw [← Real.exp_nat_mul] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [hnτ, hα]))
  have hrhs_nn : 0 ≤ W 0 + (n : ℝ) * τ * B :=
    add_nonneg (hW_nn 0 (Nat.zero_le n)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hτ.le) hB)
  calc W n ≤ (1 + α * τ) ^ n * (W 0 + (n : ℝ) * τ * B) := hbound n le_rfl
    _ ≤ Real.exp (α * T) * (W 0 + T * B) :=
        mul_le_mul hpow_exp (by gcongr) hrhs_nn (Real.exp_pos _).le
private lemma two_mul_inner_le_four_sq {L : ℝ} {M : ℕ} [NeZero M] (τ : ℝ) (hτ : 0 ≤ τ)
    (v w : ZMod M × ZMod M → ℝ) :
    2 * τ * |discreteInner L M v w| ≤
      4 * τ * (discreteL2Norm L M v) ^ 2 + (τ / 4) * (discreteL2Norm L M w) ^ 2 := by
  have hy : 2 * |discreteInner L M v w| ≤
      4 * (discreteL2Norm L M v) ^ 2 + (1 / 4) * (discreteL2Norm L M w) ^ 2 := by
    have hcs := abs_discreteInner_le L M v w
    nlinarith [sq_nonneg (2 * discreteL2Norm L M v - (1 / 2) * discreteL2Norm L M w)]
  nlinarith [mul_le_mul_of_nonneg_left hy hτ]
private lemma two_mul_inner_le_sq {L : ℝ} {M : ℕ} [NeZero M] (τ : ℝ) (hτ : 0 ≤ τ)
    (v w : ZMod M × ZMod M → ℝ) :
    2 * τ * |discreteInner L M v w| ≤
      τ * ((discreteL2Norm L M v) ^ 2 + (discreteL2Norm L M w) ^ 2) := by
  have hy : 2 * |discreteInner L M v w| ≤
      (discreteL2Norm L M v) ^ 2 + (discreteL2Norm L M w) ^ 2 := by
    have hcs := abs_discreteInner_le L M v w
    nlinarith [sq_nonneg (discreteL2Norm L M v - discreteL2Norm L M w)]
  nlinarith [mul_le_mul_of_nonneg_left hy hτ]
private lemma oneStep_partA_bound
    {L ε κ τ gLower gUpper : ℝ} {M : ℕ} [NeZero M]
    {eU0 eU1 rU nF duRef : ZMod M × ZMod M → ℝ} {nG gCurr : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hgL : 0 ≤ gLower) (hg_lo : gLower ≤ gCurr) (hg_hi : gCurr ≤ gUpper)
    (heqU : discreteTimeDiff τ eU1 eU0 =
      ε ^ 2 • discreteLaplacian L M eU1 + nF -
        (κ * gCurr) • (eU1 - eU0) + (κ * nG) • (τ • duRef) - rU) :
    let dU := discreteTimeDiff τ eU1 eU0
    2 * gLower * κ * ((discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2) +
      ε ^ 2 * ((discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2) +
      τ * (discreteL2Norm L M dU) ^ 2 ≤
      4 * τ * (discreteL2Norm L M nF) ^ 2 +
      4 * τ ^ 3 * κ ^ 2 * nG ^ 2 * (discreteL2Norm L M duRef) ^ 2 +
      16 * τ * gUpper ^ 2 * κ ^ 2 * (discreteL2Norm L M eU0) ^ 2 +
      4 * τ * (discreteL2Norm L M rU) ^ 2 := by
  dsimp only
  let dU := discreteTimeDiff τ eU1 eU0
  have heU_sub : eU1 - eU0 = τ • dU := by
    ext p; simp only [dU, Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
      mul_div_cancel₀ _ hτ.ne']
  have hpair := congrArg (fun v ↦ 2 * τ * discreteInner L M v dU) heqU
  rw [discreteInner_self_eq_sq, discreteInner_sub_left, discreteInner_add_left,
    discreteInner_sub_left, discreteInner_add_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left, discreteInner_smul_left] at hpair
  have hlap : τ * discreteInner L M (discreteLaplacian L M eU1) dU =
      -(1 / 2) * (discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 +
        (1 / 2) * (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2 -
        (1 / 2) * (discreteVecL2Norm L M (discreteGrad L M (eU1 - eU0))) ^ 2 := by
    have hpol := discreteInner_discreteLaplacian_sub L M eU1 eU0
    rw [heU_sub, discreteInner_smul_right] at hpol
    rwa [← heU_sub] at hpol
  have hstab_eq : τ * discreteInner L M (eU1 - eU0) dU =
      (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by
    rw [heU_sub, discreteInner_smul_left, discreteInner_self_eq_sq,
      discreteL2Norm_smul, abs_of_pos hτ, mul_pow]
    ring
  have hpol_u : (discreteL2Norm L M (eU1 - eU0)) ^ 2 =
      (discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 -
        2 * τ * discreteInner L M eU0 dU := by
    have hpol := two_mul_discreteInner_sub_left L M eU1 eU0
    have hsub1 : discreteInner L M (eU1 - eU0) eU1 =
        (discreteL2Norm L M (eU1 - eU0)) ^ 2 + discreteInner L M (eU1 - eU0) eU0 := by
      rw [← discreteInner_self_eq_sq, ← discreteInner_add_right, sub_add_cancel]
    have hcomm : discreteInner L M (eU1 - eU0) eU0 = τ * discreteInner L M eU0 dU := by
      rw [heU_sub, discreteInner_smul_left, discreteInner_comm]
    rw [hcomm] at hsub1
    linarith
  have hlow_stab : 2 * gLower * κ * ((discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 -
        2 * τ * discreteInner L M eU0 dU) ≤
      2 * κ * gCurr * (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by
    rw [← hpol_u]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hg_lo hκ])
      (sq_nonneg _)
  have hlap' : 2 * τ * (ε ^ 2 * discreteInner L M (discreteLaplacian L M eU1) dU) =
      -ε ^ 2 * ((discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2 +
        (discreteVecL2Norm L M (discreteGrad L M (eU1 - eU0))) ^ 2) := by
    have : 2 * τ * (ε ^ 2 * discreteInner L M (discreteLaplacian L M eU1) dU) =
        2 * ε ^ 2 * (τ * discreteInner L M (discreteLaplacian L M eU1) dU) := by ring
    rw [this, hlap]; ring
  have hstab' : 2 * τ * (κ * gCurr * discreteInner L M (eU1 - eU0) dU) =
      2 * κ * gCurr * (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by
    calc 2 * τ * (κ * gCurr * discreteInner L M (eU1 - eU0) dU)
        = 2 * κ * gCurr * (τ * discreteInner L M (eU1 - eU0) dU) := by ring
      _ = 2 * κ * gCurr * (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by rw [hstab_eq]
  rw [mul_sub (2 * τ), mul_add (2 * τ), mul_sub (2 * τ), mul_add (2 * τ), hlap', hstab'] at hpair
  have hgrad_nn : 0 ≤ ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M (eU1 - eU0))) ^ 2 :=
    by positivity
  have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (discreteInner L M nF dU))
    (by positivity : 0 ≤ 2 * τ)).trans (two_mul_inner_le_four_sq (L := L) τ hτ.le nF dU)
  have h2 : 2 * τ * (κ * nG * discreteInner L M (τ • duRef) dU) ≤
      4 * τ ^ 3 * κ ^ 2 * nG ^ 2 * (discreteL2Norm L M duRef) ^ 2 +
        (τ / 4) * (discreteL2Norm L M dU) ^ 2 := by
    have hsm := two_mul_inner_le_four_sq (L := L) τ hτ.le ((τ * κ * nG) • duRef) dU
    rw [discreteInner_smul_left, discreteL2Norm_smul] at hsm
    have habs : 2 * τ * (κ * nG * discreteInner L M (τ • duRef) dU) ≤
        2 * τ * |τ * κ * nG * discreteInner L M duRef dU| := by
      rw [discreteInner_smul_left]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2 * τ)).trans_eq'
        (by ring)
    have hsq : |τ * κ * nG| ^ 2 = τ ^ 2 * κ ^ 2 * nG ^ 2 := by rw [sq_abs]; ring
    rw [mul_pow, hsq] at hsm; linarith
  have h3 : 4 * gLower * κ * τ * discreteInner L M eU0 dU ≤
      16 * τ * gUpper ^ 2 * κ ^ 2 * (discreteL2Norm L M eU0) ^ 2 +
        (τ / 4) * (discreteL2Norm L M dU) ^ 2 := by
    have hsm := two_mul_inner_le_four_sq (L := L) τ hτ.le ((2 * gLower * κ) • eU0) dU
    rw [discreteInner_smul_left, discreteL2Norm_smul] at hsm
    have hsq : |2 * gLower * κ| ^ 2 ≤ 4 * gUpper ^ 2 * κ ^ 2 := by
      rw [sq_abs, show (2 * gLower * κ) ^ 2 = 4 * (gLower * κ) ^ 2 by ring,
        show 4 * gUpper ^ 2 * κ ^ 2 = 4 * (gUpper * κ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hgL hκ)
        (mul_le_mul_of_nonneg_right (hg_lo.trans hg_hi) hκ) 2) (by norm_num)
    have habs : 4 * gLower * κ * τ * discreteInner L M eU0 dU ≤
        2 * τ * |(2 * gLower * κ) * discreteInner L M eU0 dU| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2 * τ)).trans_eq' (by ring)
    rw [mul_pow] at hsm
    have h4_mul : 4 * τ * (|2 * gLower * κ| ^ 2 * discreteL2Norm L M eU0 ^ 2) ≤
        4 * τ * (4 * gUpper ^ 2 * κ ^ 2 * discreteL2Norm L M eU0 ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (by positivity)
    linarith
  have h4 : -2 * τ * discreteInner L M rU dU ≤
      4 * τ * (discreteL2Norm L M rU) ^ 2 + (τ / 4) * (discreteL2Norm L M dU) ^ 2 := by
    have h := (mul_le_mul_of_nonneg_left (neg_le_abs (discreteInner L M rU dU))
      (by positivity : 0 ≤ 2 * τ)).trans (two_mul_inner_le_four_sq (L := L) τ hτ.le rU dU)
    linarith
  rw [discreteInner_smul_left] at h2; linarith
private lemma oneStep_partB_bound
    {L ε κ τ gUpper : ℝ} {M : ℕ} [NeZero M]
    {eU0 eU1 rU nF duRef : ZMod M × ZMod M → ℝ} {nG gCurr : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hg_nn : 0 ≤ gCurr) (hg_hi : gCurr ≤ gUpper)
    (heqU : discreteTimeDiff τ eU1 eU0 =
      ε ^ 2 • discreteLaplacian L M eU1 + nF -
        (κ * gCurr) • (eU1 - eU0) + (κ * nG) • (τ • duRef) - rU) :
    (discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 ≤
      τ * ((discreteL2Norm L M nF) ^ 2 + κ ^ 2 * τ ^ 2 * nG ^ 2 * (discreteL2Norm L M duRef) ^ 2 +
        (discreteL2Norm L M rU) ^ 2 + 3 * (discreteL2Norm L M eU1) ^ 2 +
        κ * gUpper * (discreteL2Norm L M eU0) ^ 2) := by
  let dU := discreteTimeDiff τ eU1 eU0
  have heU_sub : eU1 - eU0 = τ • dU := by
    ext p; simp only [dU, Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
      mul_div_cancel₀ _ hτ.ne']
  have hpair := congrArg (fun v ↦ 2 * τ * discreteInner L M v eU1) heqU
  rw [discreteInner_sub_left, discreteInner_add_left, discreteInner_sub_left,
    discreteInner_add_left, discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left] at hpair
  have hB_lhs : 2 * τ * discreteInner L M dU eU1 =
      (discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 +
        (discreteL2Norm L M (eU1 - eU0)) ^ 2 := by
    have hpol := two_mul_discreteInner_sub_left L M eU1 eU0
    have hleft : discreteInner L M (eU1 - eU0) eU1 = τ * discreteInner L M dU eU1 := by
      rw [heU_sub, discreteInner_smul_left]
    rw [hleft] at hpol; linarith
  have hB_lap : 2 * τ * (ε ^ 2 * discreteInner L M (discreteLaplacian L M eU1) eU1) =
      -2 * τ * ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 := by
    rw [discreteInner_comm, discreteInner_discreteLaplacian_self]; ring
  have hB_stab : 2 * τ * (κ * gCurr * discreteInner L M (eU1 - eU0) eU1) =
      τ * κ * gCurr * ((discreteL2Norm L M eU1) ^ 2 - (discreteL2Norm L M eU0) ^ 2 +
        (discreteL2Norm L M (eU1 - eU0)) ^ 2) := by
    have hpol := two_mul_discreteInner_sub_left L M eU1 eU0
    calc 2 * τ * (κ * gCurr * discreteInner L M (eU1 - eU0) eU1)
        = τ * κ * gCurr * (2 * discreteInner L M (eU1 - eU0) eU1) := by ring
      _ = _ := by rw [hpol]
  rw [mul_sub (2 * τ), mul_add (2 * τ), mul_sub (2 * τ), mul_add (2 * τ),
    hB_lhs, hB_lap, hB_stab] at hpair
  have h1_nn : 0 ≤ (discreteL2Norm L M (eU1 - eU0)) ^ 2 := sq_nonneg _
  have h2_nn : 0 ≤ 2 * τ * ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 :=
    by positivity
  have h3_nn : 0 ≤ τ * κ * gCurr * ((discreteL2Norm L M eU1) ^ 2 +
      (discreteL2Norm L M (eU1 - eU0)) ^ 2) := by positivity
  have hb0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_hi
    (mul_nonneg hτ.le hκ)) (sq_nonneg (discreteL2Norm L M eU0))
  have hb1 := (mul_le_mul_of_nonneg_left (le_abs_self (discreteInner L M nF eU1))
    (by positivity : 0 ≤ 2 * τ)).trans (two_mul_inner_le_sq (L := L) τ hτ.le nF eU1)
  have hb2 : 2 * τ * (κ * nG * discreteInner L M (τ • duRef) eU1) ≤
      τ * (κ ^ 2 * τ ^ 2 * nG ^ 2 * (discreteL2Norm L M duRef) ^ 2 +
        (discreteL2Norm L M eU1) ^ 2) := by
    have hsm := two_mul_inner_le_sq (L := L) τ hτ.le ((κ * nG * τ) • duRef) eU1
    rw [discreteInner_smul_left, discreteL2Norm_smul, mul_pow, sq_abs] at hsm
    have habs : 2 * τ * (κ * nG * discreteInner L M (τ • duRef) eU1) ≤
        2 * τ * |(κ * nG * τ) * discreteInner L M duRef eU1| := by
      rw [discreteInner_smul_left]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2 * τ)).trans_eq'
        (by ring)
    have hsq_eq : (κ * nG * τ) ^ 2 = κ ^ 2 * τ ^ 2 * nG ^ 2 := by ring
    linarith
  have hb3 : -2 * τ * discreteInner L M rU eU1 ≤
      τ * ((discreteL2Norm L M rU) ^ 2 + (discreteL2Norm L M eU1) ^ 2) := by
    have h := (mul_le_mul_of_nonneg_left (neg_le_abs (discreteInner L M rU eU1))
      (by positivity : 0 ≤ 2 * τ)).trans (two_mul_inner_le_sq (L := L) τ hτ.le rU eU1)
    linarith
  rw [discreteInner_smul_left] at hb2; linarith
private lemma oneStep_partC_bound
    {L τ gUpper Cg Mf uDiffBound : ℝ} {M : ℕ} [NeZero M]
    {eU0 eU1 fCurr fRef uRef0 uRef1 : ZMod M × ZMod M → ℝ} {eS0 eS1 rS gCurr gRef : ℝ}
    (hL : 0 ≤ L) (hτ : 0 < τ) (hg_nn : 0 ≤ gCurr) (hg_hi : gCurr ≤ gUpper)
    (hCg : 0 ≤ Cg) (hMf : 0 ≤ Mf) (_huD : 0 ≤ uDiffBound)
    (hfCurr_l2 : discreteL2Norm L M fCurr ≤ L * Mf)
    (huDiff_l2 : discreteL2Norm L M (discreteTimeDiff τ uRef1 uRef0) ≤ uDiffBound)
    (hLipF : discreteL2Norm L M (gCurr • fCurr - gRef • fRef) ≤
      Cg * (discreteL2Norm L M eU0 + |eS0|))
    (heqS : (eS1 - eS0) / τ =
      discreteInner L M (gRef • fRef - gCurr • fCurr) (discreteTimeDiff τ uRef1 uRef0) -
        gCurr * discreteInner L M fCurr (discreteTimeDiff τ eU1 eU0) - rS) :
    eS1 ^ 2 - eS0 ^ 2 ≤
      2 * τ * Cg * uDiffBound * (discreteL2Norm L M eU0 + |eS0|) * |eS1| +
      (4 * τ * (gUpper * L * Mf) ^ 2 * eS1 ^ 2 +
        τ * (discreteL2Norm L M (discreteTimeDiff τ eU1 eU0)) ^ 2) +
      (τ * rS ^ 2 + τ * eS1 ^ 2) := by
  let dU := discreteTimeDiff τ eU1 eU0
  let duRef := discreteTimeDiff τ uRef1 uRef0
  have hpair := congrArg (fun x ↦ 2 * τ * eS1 * x) heqS
  have hC_lhs : 2 * τ * eS1 * ((eS1 - eS0) / τ) = eS1 ^ 2 - eS0 ^ 2 + (eS1 - eS0) ^ 2 := by
    field_simp [hτ.ne']; ring
  have hc1 : 2 * τ * eS1 * discreteInner L M (gRef • fRef - gCurr • fCurr) duRef ≤
      2 * τ * Cg * uDiffBound * (discreteL2Norm L M eU0 + |eS0|) * |eS1| := by
    have hnorm_neg : discreteL2Norm L M (gRef • fRef - gCurr • fCurr) =
        discreteL2Norm L M (gCurr • fCurr - gRef • fRef) := by
      rw [← neg_sub (gCurr • fCurr), discreteL2Norm_neg]
    have hcs : |discreteInner L M (gRef • fRef - gCurr • fCurr) duRef| ≤
        Cg * (discreteL2Norm L M eU0 + |eS0|) * uDiffBound := by
      refine (abs_discreteInner_le L M _ _).trans ?_
      rw [hnorm_neg]
      exact mul_le_mul hLipF huDiff_l2 (discreteL2Norm_nonneg L M _)
        (mul_nonneg hCg (add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _)))
    have h1 := le_abs_self (2 * τ * eS1 * discreteInner L M (gRef • fRef - gCurr • fCurr) duRef)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * τ)] at h1
    linarith [mul_le_mul_of_nonneg_left hcs
      (mul_nonneg (by positivity : 0 ≤ 2 * τ) (abs_nonneg eS1))]
  have hc2 : -(2 * τ * eS1 * (gCurr * discreteInner L M fCurr dU)) ≤
      4 * τ * (gUpper * L * Mf) ^ 2 * eS1 ^ 2 + τ * (discreteL2Norm L M dU) ^ 2 := by
    have hcs : |gCurr * discreteInner L M fCurr dU| ≤
        (gUpper * L * Mf) * discreteL2Norm L M dU := by
      rw [abs_mul, abs_of_nonneg hg_nn]
      have h1 := mul_le_mul_of_nonneg_left (abs_discreteInner_le L M fCurr dU) hg_nn
      have h2 := mul_le_mul (mul_le_mul hg_hi hfCurr_l2 (discreteL2Norm_nonneg L M _)
        (hg_nn.trans hg_hi)) (le_refl (discreteL2Norm L M dU)) (discreteL2Norm_nonneg L M dU)
        (mul_nonneg (hg_nn.trans hg_hi) (mul_nonneg hL hMf))
      calc gCurr * |discreteInner L M fCurr dU|
          ≤ gCurr * (discreteL2Norm L M fCurr * discreteL2Norm L M dU) := h1
        _ = (gCurr * discreteL2Norm L M fCurr) * discreteL2Norm L M dU := by ring
        _ ≤ gUpper * (L * Mf) * discreteL2Norm L M dU := h2
        _ = (gUpper * L * Mf) * discreteL2Norm L M dU := by ring
    have h1 := le_abs_self (-(2 * τ * eS1 * (gCurr * discreteInner L M fCurr dU)))
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * τ)] at h1
    have hy : 2 * |eS1| * ((gUpper * L * Mf) * discreteL2Norm L M dU) ≤
        4 * (gUpper * L * Mf) ^ 2 * eS1 ^ 2 + (discreteL2Norm L M dU) ^ 2 := by
      nlinarith [sq_nonneg (2 * (gUpper * L * Mf) * |eS1| - discreteL2Norm L M dU), sq_abs eS1]
    linarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * τ * |eS1|),
      mul_le_mul_of_nonneg_left hy hτ.le]
  have hc3 : -(2 * τ * eS1 * rS) ≤ τ * rS ^ 2 + τ * eS1 ^ 2 := by
    nlinarith [sq_nonneg (eS1 + rS), hτ.le]
  rw [hC_lhs, mul_sub, mul_sub] at hpair
  linarith [sq_nonneg (eS1 - eS0)]
private lemma oneStep_combine_real {τ cMax a0 a1 g0 g1 s0 s1 dUsq nFsq nGduSq rUsq rSsq
    gLower gUpper κ Cg uD MfL sum01 : ℝ}
    (hτ : 0 ≤ τ) (hcMax : 0 < cMax) (hτ_small : τ ≤ 1 / (2 * cMax))
    (haCoeff : 1 ≤ 2 * gLower * κ + 1) (_hg0 : 0 ≤ g0) (_hg1 : 0 ≤ g1)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hrU : 0 ≤ rUsq) (hrS : 0 ≤ rSsq)
    (hA : 2 * gLower * κ * (a1 - a0) + (g1 - g0) + τ * dUsq ≤
      4 * τ * nFsq + 4 * τ ^ 3 * κ ^ 2 * nGduSq + 16 * τ * gUpper ^ 2 * κ ^ 2 * a0 + 4 * τ * rUsq)
    (hB : a1 - a0 ≤ τ * (nFsq + κ ^ 2 * τ ^ 2 * nGduSq + rUsq + 3 * a1 + κ * gUpper * a0))
    (hC : s1 - s0 ≤ 2 * τ * Cg * uD * sum01 + (4 * τ * MfL ^ 2 * s1 + τ * dUsq) +
      (τ * rSsq + τ * s1))
    (hnF : 5 * τ * nFsq ≤ τ * (10 * Cg ^ 2 * (a0 + s0)))
    (hnG : 5 * τ ^ 3 * κ ^ 2 * nGduSq ≤ τ * (10 * κ ^ 2 * Cg ^ 2 * uD ^ 2 * (a0 + s0)))
    (hsum : 2 * τ * Cg * uD * sum01 ≤ τ * (Cg * uD * (a0 + s0) + 2 * Cg * uD * s1))
    (hc0_a : 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uD ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
      κ * gUpper + Cg * uD ≤ cMax)
    (hc0_s : 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uD ^ 2 + Cg * uD ≤ cMax)
    (hc1_a : 3 ≤ cMax)
    (hc1_s : 2 * Cg * uD + 4 * MfL ^ 2 + 1 ≤ cMax) :
    let aCoeff := 2 * gLower * κ + 1
    let w0 := aCoeff * a0 + g0 + s0
    let w1 := aCoeff * a1 + g1 + s1
    w1 ≤ (1 + 4 * cMax * τ) * w0 + τ * (10 * (rUsq + rSsq)) := by
  dsimp only
  let aCoeff := 2 * gLower * κ + 1
  let w0 := aCoeff * a0 + g0 + s0
  let w1 := aCoeff * a1 + g1 + s1
  have h0_bound : (10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uD ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
        κ * gUpper + Cg * uD) * a0 +
      (10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uD ^ 2 + Cg * uD) * s0 ≤ cMax * w0 := by
    have hw_ge : a0 + s0 ≤ w0 := by
      have ha : a0 ≤ aCoeff * a0 := le_mul_of_one_le_left ha0 haCoeff
      dsimp only [w0]; linarith
    linarith [mul_le_mul_of_nonneg_right hc0_a ha0, mul_le_mul_of_nonneg_right hc0_s hs0,
      mul_le_mul_of_nonneg_left hw_ge hcMax.le]
  have h1_bound : 3 * a1 + (2 * Cg * uD + 4 * MfL ^ 2 + 1) * s1 ≤ cMax * w1 := by
    have hw_ge : a1 + s1 ≤ w1 := by
      have ha : a1 ≤ aCoeff * a1 := le_mul_of_one_le_left ha1 haCoeff
      dsimp only [w1]; linarith
    linarith [mul_le_mul_of_nonneg_right hc1_a ha1, mul_le_mul_of_nonneg_right hc1_s hs1,
      mul_le_mul_of_nonneg_left hw_ge hcMax.le]
  have h0' := mul_le_mul_of_nonneg_left h0_bound hτ
  have h1' := mul_le_mul_of_nonneg_left h1_bound hτ
  have hw_diff : w1 - w0 ≤ cMax * τ * w0 + cMax * τ * w1 + τ * (5 * (rUsq + rSsq)) := by
    have hsum_abc := add_le_add (add_le_add hA hB) hC
    have hrS_nn : 0 ≤ 4 * τ * rSsq := mul_nonneg (mul_nonneg (by norm_num) hτ) hrS
    have htot := add_le_add (add_le_add hnF hnG) hsum
    have hlhs : (2 * gLower * κ * (a1 - a0) + (g1 - g0) + τ * dUsq) + (a1 - a0) + (s1 - s0) =
        w1 - w0 + τ * dUsq := by dsimp only [w0, w1, aCoeff]; ring
    linarith [hlhs, hsum_abc, htot, h0', h1', hrS_nn]
  have hle_half : cMax * τ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hτ_small hcMax.le).trans_eq (by field_simp [hcMax.ne'])
  have h1sub_pos : 0 < 1 - cMax * τ := by linarith
  have hw0_nn : 0 ≤ w0 := by
    dsimp only [w0]; have : 0 ≤ aCoeff * a0 := mul_nonneg (by linarith) ha0; linarith
  have h1p_le : 1 + cMax * τ ≤ (1 + 4 * cMax * τ) * (1 - cMax * τ) := by
    have hsq : 0 ≤ cMax * τ * (1 - 2 * (cMax * τ)) :=
      mul_nonneg (mul_nonneg hcMax.le hτ) (by linarith)
    linarith [show (1 + 4 * cMax * τ) * (1 - cMax * τ) - (1 + cMax * τ) =
      2 * (cMax * τ * (1 - 2 * (cMax * τ))) by ring]
  have hr_le : 5 * (rUsq + rSsq) ≤ (1 - cMax * τ) * (10 * (rUsq + rSsq)) := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - cMax * τ := by linarith
    calc 5 * (rUsq + rSsq) = (1 / 2 : ℝ) * (10 * (rUsq + rSsq)) := by ring
      _ ≤ (1 - cMax * τ) * (10 * (rUsq + rSsq)) :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
  have h1m := mul_le_mul_of_nonneg_right h1p_le hw0_nn
  have h2m := mul_le_mul_of_nonneg_left hr_le hτ
  exact le_of_mul_le_mul_left (by linarith : (1 - cMax * τ) * w1 ≤
    (1 - cMax * τ) * ((1 + 4 * cMax * τ) * w0 + τ * (10 * (rUsq + rSsq)))) h1sub_pos

/-- Abstract one-step error energy inequality covering both fully discrete `sESAV1` convergence
against the PDE (`sESAV1_error_estimate_on_open`) and semidiscrete `O(τ)` convergence. -/
private lemma oneStep_error_energy_ineq
    {L ε κ τ gLower gUpper Cg Mf uDiffBound : ℝ} {M : ℕ} [NeZero M]
    {eU0 eU1 rU fCurr fRef uRef0 uRef1 : ZMod M × ZMod M → ℝ}
    {eS0 eS1 rS gCurr gRef : ℝ}
    (hL : 0 ≤ L) (_hε : 0 < ε) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hgL_pos : 0 < gLower) (hg_lo : gLower ≤ gCurr) (hg_hi : gCurr ≤ gUpper)
    (hCg : 0 ≤ Cg) (hMf : 0 ≤ Mf) (huD : 0 ≤ uDiffBound)
    (hfCurr_l2 : discreteL2Norm L M fCurr ≤ L * Mf)
    (huDiff_l2 : discreteL2Norm L M (discreteTimeDiff τ uRef1 uRef0) ≤ uDiffBound)
    (hLipG : |gCurr - gRef| ≤ Cg * (discreteL2Norm L M eU0 + |eS0|))
    (hLipF : discreteL2Norm L M (gCurr • fCurr - gRef • fRef) ≤
      Cg * (discreteL2Norm L M eU0 + |eS0|))
    (heqU : discreteTimeDiff τ eU1 eU0 =
      ε ^ 2 • discreteLaplacian L M eU1 + (gCurr • fCurr - gRef • fRef) -
        (κ * gCurr) • (eU1 - eU0) + (κ * (gRef - gCurr)) • (uRef1 - uRef0) - rU)
    (heqS : (eS1 - eS0) / τ =
      discreteInner L M (gRef • fRef - gCurr • fCurr) (discreteTimeDiff τ uRef1 uRef0) -
        gCurr * discreteInner L M fCurr (discreteTimeDiff τ eU1 eU0) - rS) :
    let aCoeff := 2 * gLower * κ + 1
    let W := fun (v : ZMod M × ZMod M → ℝ) (sv : ℝ) ↦
      aCoeff * (discreteL2Norm L M v) ^ 2 +
        ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 + sv ^ 2
    let C1 := 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
      κ * gUpper + 2 * Cg * uDiffBound + 3
    let C2 := 2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1
    let cMax := max (max C1 C2) 1
    τ ≤ 1 / (2 * cMax) →
      W eU1 eS1 ≤ (1 + 4 * cMax * τ) * W eU0 eS0 +
        τ * (10 * ((discreteL2Norm L M rU) ^ 2 + rS ^ 2)) := by
  dsimp only
  intro hτ_small
  let dU := discreteTimeDiff τ eU1 eU0
  let duRef := discreteTimeDiff τ uRef1 uRef0
  let nF := gCurr • fCurr - gRef • fRef
  let nG := gRef - gCurr
  have haCoeff_ge : 1 ≤ 2 * gLower * κ + 1 := by linarith [mul_nonneg hgL_pos.le hκ]
  have huRef_sub : uRef1 - uRef0 = τ • duRef := by
    ext p; simp only [duRef, Pi.sub_apply, Pi.smul_apply, discreteTimeDiff_apply, smul_eq_mul,
      mul_div_cancel₀ _ hτ.ne']
  have heqU' : discreteTimeDiff τ eU1 eU0 =
      ε ^ 2 • discreteLaplacian L M eU1 + nF - (κ * gCurr) • (eU1 - eU0) +
        (κ * nG) • (τ • duRef) - rU := by
    simpa only [nF, nG, ← huRef_sub] using heqU
  have hgc_nn : 0 ≤ gCurr := hgL_pos.le.trans hg_lo
  have hA := oneStep_partA_bound hκ hτ hgL_pos.le hg_lo hg_hi heqU'
  have hB := oneStep_partB_bound hκ hτ hgc_nn hg_hi heqU'
  have hC := oneStep_partC_bound hL hτ hgc_nn hg_hi hCg hMf huD hfCurr_l2 huDiff_l2 hLipF heqS
  let a0 : ℝ := (discreteL2Norm L M eU0) ^ 2; let a1 : ℝ := (discreteL2Norm L M eU1) ^ 2
  let g0 : ℝ := ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2
  let g1 : ℝ := ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2
  let s0 : ℝ := eS0 ^ 2; let s1 : ℝ := eS1 ^ 2
  let dUsq : ℝ := (discreteL2Norm L M dU) ^ 2; let nFsq : ℝ := (discreteL2Norm L M nF) ^ 2
  let nGduSq : ℝ := nG ^ 2 * (discreteL2Norm L M duRef) ^ 2
  let rUsq : ℝ := (discreteL2Norm L M rU) ^ 2; let rSsq : ℝ := rS ^ 2
  have hnorm_sum_sq : (discreteL2Norm L M eU0 + |eS0|) ^ 2 ≤ 2 * (a0 + s0) := by
    have h := sq_nonneg (discreteL2Norm L M eU0 - |eS0|)
    have hsq : |eS0| ^ 2 = s0 := sq_abs eS0
    dsimp only [a0]; nlinarith only [h, hsq]
  have hnF_sq : nFsq ≤ 2 * Cg ^ 2 * (a0 + s0) := by
    have h1 := pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) hLipF 2
    rw [mul_pow] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hnorm_sum_sq (sq_nonneg Cg)).trans_eq (by ring))
  have hnG_du_sq : nGduSq ≤ 2 * Cg ^ 2 * uDiffBound ^ 2 * (a0 + s0) := by
    have hLipG' : |nG| ≤ Cg * (discreteL2Norm L M eU0 + |eS0|) := by
      simpa only [nG, abs_sub_comm] using hLipG
    have hnG_sq : nG ^ 2 ≤ 2 * Cg ^ 2 * (a0 + s0) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hLipG' 2
      rw [mul_pow, sq_abs] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hnorm_sum_sq (sq_nonneg Cg)).trans_eq (by ring))
    have hdu := pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) huDiff_l2 2
    calc nGduSq ≤ nG ^ 2 * uDiffBound ^ 2 := mul_le_mul_of_nonneg_left hdu (sq_nonneg _)
      _ ≤ (2 * Cg ^ 2 * (a0 + s0)) * uDiffBound ^ 2 :=
          mul_le_mul_of_nonneg_right hnG_sq (sq_nonneg _)
      _ = 2 * Cg ^ 2 * uDiffBound ^ 2 * (a0 + s0) := by ring
  let C1 := 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
    κ * gUpper + 2 * Cg * uDiffBound + 3
  let C2 := 2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1
  let cMax := max (max C1 C2) 1
  have hcMax_pos : 0 < cMax := by positivity
  have hC1_le : C1 ≤ cMax := (le_max_left C1 C2).trans (le_max_left _ 1)
  have hC2_le : C2 ≤ cMax := (le_max_right C1 C2).trans (le_max_left _ 1)
  have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have h1_rhs : 5 * τ * nFsq ≤ τ * (10 * Cg ^ 2 * (a0 + s0)) :=
    (mul_le_mul_of_nonneg_left hnF_sq (by positivity : 0 ≤ 5 * τ)).trans_eq (by ring)
  have h2_rhs : 5 * τ ^ 3 * κ ^ 2 * nGduSq ≤
      τ * (10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 * (a0 + s0)) := by
    have h5k : 5 * τ ^ 2 * κ ^ 2 ≤ 5 * κ ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hτ2] : 5 * τ ^ 2 ≤ 5)
        (sq_nonneg κ)).trans_eq (by ring)
    have hcomb := (mul_le_mul_of_nonneg_right h5k (by dsimp only [nGduSq]; positivity)).trans
      (mul_le_mul_of_nonneg_left hnG_du_sq (mul_nonneg (by norm_num) (sq_nonneg κ)))
    calc 5 * τ ^ 3 * κ ^ 2 * nGduSq = τ * (5 * τ ^ 2 * κ ^ 2 * nGduSq) := by ring
      _ ≤ τ * (5 * κ ^ 2 * (2 * Cg ^ 2 * uDiffBound ^ 2 * (a0 + s0))) :=
          mul_le_mul_of_nonneg_left hcomb hτ.le
      _ = τ * (10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 * (a0 + s0)) := by ring
  have h3_rhs : 2 * τ * Cg * uDiffBound * ((discreteL2Norm L M eU0 + |eS0|) * |eS1|) ≤
      τ * (Cg * uDiffBound * (a0 + s0) + 2 * Cg * uDiffBound * s1) := by
    have hy1 : 2 * discreteL2Norm L M eU0 * |eS1| ≤ a0 + s1 := by
      have h := sq_nonneg (discreteL2Norm L M eU0 - |eS1|)
      have hsq : |eS1| ^ 2 = s1 := sq_abs eS1
      dsimp only [a0]; nlinarith only [h, hsq]
    have hy2 : 2 * |eS0| * |eS1| ≤ s0 + s1 := by
      have h := sq_nonneg (|eS0| - |eS1|)
      have h0 : |eS0| ^ 2 = s0 := sq_abs eS0
      have h1 : |eS1| ^ 2 = s1 := sq_abs eS1
      nlinarith only [h, h0, h1]
    have hm := mul_le_mul_of_nonneg_left (add_le_add hy1 hy2)
      (mul_nonneg hτ.le (mul_nonneg hCg huD))
    linarith only [hm, show 2 * τ * Cg * uDiffBound * ((discreteL2Norm L M eU0 + |eS0|) * |eS1|) =
        τ * (Cg * uDiffBound) * (2 * discreteL2Norm L M eU0 * |eS1| + 2 * |eS0| * |eS1|) by ring,
      show τ * (Cg * uDiffBound) * (a0 + s1 + (s0 + s1)) =
        τ * (Cg * uDiffBound * (a0 + s0) + 2 * Cg * uDiffBound * s1) by ring]
  have hc0_a : 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
      κ * gUpper + Cg * uDiffBound ≤ cMax :=
    le_trans (by have : 0 ≤ Cg * uDiffBound := mul_nonneg hCg huD; dsimp only [C1]; linarith) hC1_le
  have hc0_s : 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + Cg * uDiffBound ≤ cMax :=
    le_trans (by
      have : 0 ≤ 16 * gUpper ^ 2 * κ ^ 2 := by positivity
      have : 0 ≤ κ * gUpper := mul_nonneg hκ (hgc_nn.trans hg_hi)
      have : 0 ≤ Cg * uDiffBound := mul_nonneg hCg huD; dsimp only [C1]; linarith) hC1_le
  have hc1_a : (3 : ℝ) ≤ cMax :=
    le_trans (by
      have : 0 ≤ 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 +
          16 * gUpper ^ 2 * κ ^ 2 := by positivity
      have : 0 ≤ κ * gUpper := mul_nonneg hκ (hgc_nn.trans hg_hi)
      have : 0 ≤ Cg * uDiffBound := mul_nonneg hCg huD; dsimp only [C1]; linarith) hC1_le
  have hA' : 2 * gLower * κ * (a1 - a0) + (g1 - g0) + τ * dUsq ≤
      4 * τ * nFsq + 4 * τ ^ 3 * κ ^ 2 * nGduSq + 16 * τ * gUpper ^ 2 * κ ^ 2 * a0 +
        4 * τ * rUsq := by
    change 2 * gLower * κ * (a1 - a0) +
      (ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU1)) ^ 2 -
        ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M eU0)) ^ 2) + τ * dUsq ≤ _
    rw [← mul_sub (ε ^ 2)]
    convert hA using 2; simp only [nGduSq]; ring
  have hB' : a1 - a0 ≤ τ * (nFsq + κ ^ 2 * τ ^ 2 * nGduSq + rUsq + 3 * a1 + κ * gUpper * a0) := by
    convert hB using 2; simp only [nGduSq]; ring
  have hC' : s1 - s0 ≤ 2 * τ * Cg * uDiffBound * ((discreteL2Norm L M eU0 + |eS0|) * |eS1|) +
      (4 * τ * (gUpper * L * Mf) ^ 2 * s1 + τ * dUsq) + (τ * rSsq + τ * s1) := by
    rw [← mul_assoc (2 * τ * Cg * uDiffBound)]; exact hC
  exact oneStep_combine_real (gLower := gLower) (gUpper := gUpper) (κ := κ) (Cg := Cg)
    (uD := uDiffBound) (MfL := gUpper * L * Mf) (sum01 := (discreteL2Norm L M eU0 + |eS0|) * |eS1|)
    hτ.le hcMax_pos hτ_small haCoeff_ge
    (mul_nonneg (sq_nonneg ε) (sq_nonneg _)) (mul_nonneg (sq_nonneg ε) (sq_nonneg _))
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    hA' hB' hC' h1_rhs h2_rhs h3_rhs hc0_a hc0_s hc1_a hC2_le

end DiscreteGronwall

/-! ### 2. Global $O(\tau + h^2)$ Convergence of `sESAV1` (Theorem 3.3) -/

section TheoremThree
private lemma sum_three_nonneg_le_sqrt {a b c aCoeff ε R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (haC : 1 ≤ aCoeff) (hε : 0 < ε)
    (hbound : aCoeff * a ^ 2 + ε ^ 2 * b ^ 2 + c ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    a + b + c ≤ (1 / min 1 ε) * Real.sqrt 3 * R := by
  let m := min 1 ε
  have hm_pos : 0 < m := lt_min zero_lt_one hε
  have hm1 : m ^ 2 ≤ 1 := pow_le_one₀ hm_pos.le (min_le_left 1 ε)
  have hmε : m ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hm_pos.le (min_le_right 1 ε) 2
  have hsq_sum : (m * (a + b + c)) ^ 2 ≤ (Real.sqrt 3 * R) ^ 2 := by
    have hsum3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have h1 := mul_le_mul_of_nonneg_right (hm1.trans haC) (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right hmε (sq_nonneg b)
    have h3 := (mul_le_mul_of_nonneg_right hm1 (sq_nonneg c)).trans_eq (one_mul _)
    calc (m * (a + b + c)) ^ 2 = m ^ 2 * (a + b + c) ^ 2 := by ring
      _ ≤ m ^ 2 * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := mul_le_mul_of_nonneg_left hsum3 (sq_nonneg m)
      _ = 3 * (m ^ 2 * a ^ 2 + m ^ 2 * b ^ 2 + m ^ 2 * c ^ 2) := by ring
      _ ≤ 3 * (aCoeff * a ^ 2 + ε ^ 2 * b ^ 2 + c ^ 2) := by linarith
      _ ≤ 3 * R ^ 2 := by linarith
      _ = (Real.sqrt 3 * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlin : m * (a + b + c) ≤ Real.sqrt 3 * R := by
    have hle := Real.sqrt_le_sqrt hsq_sum
    rwa [Real.sqrt_sq (mul_nonneg hm_pos.le (by linarith)),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) hR)] at hle
  calc a + b + c = (1 / m) * (m * (a + b + c)) := by field_simp [hm_pos.ne']
    _ ≤ (1 / m) * (Real.sqrt 3 * R) := mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (1 / min 1 ε) * Real.sqrt 3 * R := by ring

/-- Shared abstract global convergence driver covering both fully discrete PDE convergence
(`sESAV1_error_estimate_on_open`, `δh = h^2`) and semidiscrete ODE convergence
(`sESAV1_semidiscrete_error_estimate_on_open`, `δh = 0`). -/
private theorem sESAV1_abstract_error_estimate
    {L T ε κ τ gLower gUpper Cg Mf uDiffBound Ce C0 δh : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uRef : ℝ → ZMod M × ZMod M → ℝ} {sRef : ℝ → ℝ}
    {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hε : 0 < ε) (hκ0 : 0 ≤ κ) (hτ : 0 < τ)
    (hgL_pos : 0 < gLower) (hCg : 0 ≤ Cg) (hMf : 0 ≤ Mf) (huD : 0 ≤ uDiffBound)
    (hδh : 0 ≤ δh) (hτ1 : τ ≤ 1)
    (hτ_small : τ ≤ 1 / (2 * max (max
      (10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
        κ * gUpper + 2 * Cg * uDiffBound + 3)
      (2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1)) 1))
    (hu0 : u 0 = uRef 0)
    (hs0 : |s 0 - sRef 0| ≤ C0 * δh)
    (hstep : ∀ k : ℕ, k < Nat.floor (T / τ) →
      let tk := (k : ℝ) * τ
      let tk1 := ((k + 1 : ℕ) : ℝ) * τ
      let gCurr := savWeight L M F (u k) (s k)
      let gRef := savWeight L M F (uRef tk) (sRef tk)
      gLower ≤ gCurr ∧ gCurr ≤ gUpper ∧
      discreteL2Norm L M (fun p ↦ f (u k p)) ≤ L * Mf ∧
      discreteL2Norm L M (discreteTimeDiff τ (uRef tk1) (uRef tk)) ≤ uDiffBound ∧
      |gCurr - gRef| ≤ Cg * (discreteL2Norm L M (u k - uRef tk) + |s k - sRef tk|) ∧
      discreteL2Norm L M
        (gCurr • (fun p ↦ f (u k p)) - gRef • (fun p ↦ f (uRef tk p))) ≤
        Cg * (discreteL2Norm L M (u k - uRef tk) + |s k - sRef tk|) ∧
      ∃ rU rS,
        discreteL2Norm L M rU ≤ Ce * (τ + δh) ∧ |rS| ≤ Ce * (τ + δh) ∧
        discreteTimeDiff τ (uRef tk1) (uRef tk) =
          ε ^ 2 • discreteLaplacian L M (uRef tk1) + gRef • (fun p ↦ f (uRef tk p)) -
            (κ * gRef) • (uRef tk1 - uRef tk) + rU ∧
        (sRef tk1 - sRef tk) / τ =
          -gRef * discreteInner L M (fun p ↦ f (uRef tk p))
            (discreteTimeDiff τ (uRef tk1) (uRef tk)) + rS)
    (hroll : IsSESAV1Rollout L ε κ τ M F f (u 0) u s)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    let tn := (n : ℝ) * τ
    let C1 := 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
      κ * gUpper + 2 * Cg * uDiffBound + 3
    let C2 := 2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1
    let cMax := max (max C1 C2) 1
    let Rconst := Real.sqrt (Real.exp (4 * cMax * T) * (C0 ^ 2 + 20 * T * Ce ^ 2) + 1)
    discreteL2Norm L M (u n - uRef tn) +
        discreteVecL2Norm L M (discreteGrad L M (u n - uRef tn)) + |s n - sRef tn| ≤
      (1 / min 1 ε) * Real.sqrt 3 * Rconst * (τ + δh) := by
  dsimp only
  let C1 := 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
    κ * gUpper + 2 * Cg * uDiffBound + 3
  let C2 := 2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1
  let cMax := max (max C1 C2) 1
  let Rconst := Real.sqrt (Real.exp (4 * cMax * T) * (C0 ^ 2 + 20 * T * Ce ^ 2) + 1)
  have hR_pos : 0 < Rconst := Real.sqrt_pos.mpr (by positivity)
  let aCoeff := 2 * gLower * κ + 1
  let W : ℕ → ℝ := fun k ↦
    let ek := u k - uRef ((k : ℝ) * τ)
    let es := s k - sRef ((k : ℝ) * τ)
    aCoeff * (discreteL2Norm L M ek) ^ 2 +
      ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M ek)) ^ 2 + es ^ 2
  have hW_nn : ∀ k ≤ n, 0 ≤ W k := fun k _ ↦ by dsimp only [W]; positivity
  have hW0 : W 0 ≤ (C0 * δh) ^ 2 := by
    dsimp only [W]
    rw [Nat.cast_zero, zero_mul, hu0, sub_self, discreteL2Norm_zero, discreteGrad_zero,
      discreteVecL2Norm_zero]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs0 2
    rw [sq_abs] at hsq
    simpa only [sq, zero_mul, mul_zero, add_zero, zero_add] using hsq
  have hrec : ∀ k < n, W (k + 1) ≤ (1 + 4 * cMax * τ) * W k +
      τ * (20 * Ce ^ 2 * (τ + δh) ^ 2) := by
    intro k hk
    let tk := (k : ℝ) * τ; let tk1 := ((k + 1 : ℕ) : ℝ) * τ
    obtain ⟨hg_lo, hg_hi, hfCurr_l2, huDiff_l2, hLipG, hLipF, rU, rS, hrU, hrS, hexactU,
      hexactS⟩ := hstep k (hk.trans_le hn)
    have hstepU := (hroll.step k).eqU
    have hstepS := ((isSESAV1Step_iff_var hτ).mp (hroll.step k)).2
    have heqU : discreteTimeDiff τ (u (k + 1) - uRef tk1) (u k - uRef tk) =
        ε ^ 2 • discreteLaplacian L M (u (k + 1) - uRef tk1) +
          (savWeight L M F (u k) (s k) • (fun p ↦ f (u k p)) -
            savWeight L M F (uRef tk) (sRef tk) • (fun p ↦ f (uRef tk p))) -
          (κ * savWeight L M F (u k) (s k)) • ((u (k + 1) - uRef tk1) - (u k - uRef tk)) +
          (κ * (savWeight L M F (uRef tk) (sRef tk) - savWeight L M F (u k) (s k))) •
            (uRef tk1 - uRef tk) - rU := by
      ext p
      have h1 := congrFun hstepU p; have h2 := congrFun hexactU p
      have hlap_p := congrFun (discreteLaplacian_sub L M (u (k + 1)) (uRef tk1)) p
      simp only [discreteTimeDiff_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at h1 h2 hlap_p ⊢
      have hcomb : (u (k + 1) p - uRef tk1 p - (u k p - uRef tk p)) / τ =
          (u (k + 1) p - u k p) / τ - (uRef tk1 p - uRef tk p) / τ := by ring
      rw [hcomb, h1, h2, hlap_p]; ring
    have heqS : ((s (k + 1) - sRef tk1) - (s k - sRef tk)) / τ =
        discreteInner L M
            (savWeight L M F (uRef tk) (sRef tk) • (fun p ↦ f (uRef tk p)) -
              savWeight L M F (u k) (s k) • (fun p ↦ f (u k p)))
            (discreteTimeDiff τ (uRef tk1) (uRef tk)) -
          savWeight L M F (u k) (s k) *
            discreteInner L M (fun p ↦ f (u k p))
              (discreteTimeDiff τ (u (k + 1) - uRef tk1) (u k - uRef tk)) - rS := by
      have hs_div : (s (k + 1) - s k) / τ = -savWeight L M F (u k) (s k) *
          discreteInner L M (fun p ↦ f (u k p)) (discreteTimeDiff τ (u (k + 1)) (u k)) := by
        have hsub_t : u (k + 1) - u k = τ • discreteTimeDiff τ (u (k + 1)) (u k) := by
          ext p; simp [discreteTimeDiff_apply, mul_div_cancel₀ _ hτ.ne']
        rw [hsub_t, discreteInner_smul_right] at hstepS
        have : s (k + 1) - s k = τ * (-savWeight L M F (u k) (s k) *
            discreteInner L M (fun p ↦ f (u k p)) (discreteTimeDiff τ (u (k + 1)) (u k))) := by
          linarith
        rw [this, mul_div_cancel_left₀ _ hτ.ne']
      have hin1 : discreteInner L M (fun p ↦ f (u k p)) (discreteTimeDiff τ (u (k + 1)) (u k)) =
          discreteInner L M (fun p ↦ f (u k p))
            (discreteTimeDiff τ (u (k + 1) - uRef tk1) (u k - uRef tk)) +
          discreteInner L M (fun p ↦ f (u k p)) (discreteTimeDiff τ (uRef tk1) (uRef tk)) := by
        rw [← discreteInner_add_right]; congr 1; ext p; simp [discreteTimeDiff_apply]; ring
      have hin2 : discreteInner L M
            (savWeight L M F (uRef tk) (sRef tk) • (fun p ↦ f (uRef tk p)) -
              savWeight L M F (u k) (s k) • (fun p ↦ f (u k p)))
            (discreteTimeDiff τ (uRef tk1) (uRef tk)) =
          savWeight L M F (uRef tk) (sRef tk) *
            discreteInner L M (fun p ↦ f (uRef tk p)) (discreteTimeDiff τ (uRef tk1) (uRef tk)) -
          savWeight L M F (u k) (s k) *
            discreteInner L M (fun p ↦ f (u k p)) (discreteTimeDiff τ (uRef tk1) (uRef tk)) := by
        rw [discreteInner_sub_left, discreteInner_smul_left, discreteInner_smul_left]
      have hcomb_s : ((s (k + 1) - sRef tk1) - (s k - sRef tk)) / τ =
          (s (k + 1) - s k) / τ - (sRef tk1 - sRef tk) / τ := by ring
      rw [hcomb_s, hs_div, hin1, hin2, hexactS]; ring
    have hineq := oneStep_error_energy_ineq hL hε hκ0 hτ hτ1 hgL_pos hg_lo hg_hi
      hCg hMf huD hfCurr_l2 huDiff_l2 hLipG hLipF heqU heqS hτ_small
    have hr_sq : (discreteL2Norm L M rU) ^ 2 + rS ^ 2 ≤ 2 * Ce ^ 2 * (τ + δh) ^ 2 := by
      have h1 := pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) hrU 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hrS 2
      rw [sq_abs] at h2
      linarith [show (Ce * (τ + δh)) ^ 2 = Ce ^ 2 * (τ + δh) ^ 2 by ring]
    have hm10 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr_sq (by norm_num : (0 : ℝ) ≤ 10)) hτ.le
    dsimp only [W, tk1, tk] at hineq hm10 ⊢; linarith
  have hnτ : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp
    ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have hgron := discrete_gronwall_le hW_nn (by positivity)
    (by positivity : 0 ≤ 20 * Ce ^ 2 * (τ + δh) ^ 2) hτ hnτ hrec
  have hWn_bound : W n ≤ (Rconst * (τ + δh)) ^ 2 := by
    have hδ_le : δh ≤ τ + δh := by linarith
    have h0_le : W 0 ≤ C0 ^ 2 * (τ + δh) ^ 2 :=
      hW0.trans ((by ring : (C0 * δh) ^ 2 = C0 ^ 2 * δh ^ 2) ▸
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδh hδ_le 2) (sq_nonneg _))
    have hsum_le : W 0 + T * (20 * Ce ^ 2 * (τ + δh) ^ 2) ≤
        (C0 ^ 2 + 20 * T * Ce ^ 2) * (τ + δh) ^ 2 := by linarith [h0_le]
    have hexp_le := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (4 * cMax * T)).le
    have hR_sq : Rconst ^ 2 = Real.exp (4 * cMax * T) * (C0 ^ 2 + 20 * T * Ce ^ 2) + 1 :=
      Real.sq_sqrt (by positivity)
    have hR_le : Real.exp (4 * cMax * T) * (C0 ^ 2 + 20 * T * Ce ^ 2) ≤ Rconst ^ 2 := by linarith
    calc W n ≤ Real.exp (4 * cMax * T) * (W 0 + T * (20 * Ce ^ 2 * (τ + δh) ^ 2)) := hgron
      _ ≤ Real.exp (4 * cMax * T) * ((C0 ^ 2 + 20 * T * Ce ^ 2) * (τ + δh) ^ 2) := hexp_le
      _ = (Real.exp (4 * cMax * T) * (C0 ^ 2 + 20 * T * Ce ^ 2)) * (τ + δh) ^ 2 := by ring
      _ ≤ Rconst ^ 2 * (τ + δh) ^ 2 := mul_le_mul_of_nonneg_right hR_le (sq_nonneg _)
      _ = (Rconst * (τ + δh)) ^ 2 := by ring
  have haCoeff_ge : 1 ≤ aCoeff := by dsimp only [aCoeff]; linarith [mul_nonneg hgL_pos.le hκ0]
  have hWn_bound' :
      aCoeff * (discreteL2Norm L M (u n - uRef ((n : ℝ) * τ))) ^ 2 +
        ε ^ 2 * (discreteVecL2Norm L M (discreteGrad L M (u n - uRef ((n : ℝ) * τ)))) ^ 2 +
        (|s n - sRef ((n : ℝ) * τ)|) ^ 2 ≤ (Rconst * (τ + δh)) ^ 2 := by
    dsimp only [W] at hWn_bound; rwa [sq_abs]
  have hret := sum_three_nonneg_le_sqrt
    (discreteL2Norm_nonneg L M (u n - uRef ((n : ℝ) * τ)))
    (discreteVecL2Norm_nonneg L M (discreteGrad L M (u n - uRef ((n : ℝ) * τ))))
    (abs_nonneg (s n - sRef ((n : ℝ) * τ)))
    haCoeff_ge hε hWn_bound' (mul_nonneg hR_pos.le (add_nonneg hτ.le hδh))
  exact hret.trans_eq (by dsimp only [Rconst, cMax, C1, C2]; ring)
private lemma abs_sub_le_of_hasDerivAt_Icc' {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r) (hC : ∀ r ∈ Set.Icc a b, |g' r| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hC r hr)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- **Global $O(\tau + h^2)$ error estimate for `sESAV1` (Theorem 3.3, convex
open-domain version)**: given fixed $0 < T$, $0 < L$, $0 < \varepsilon$, convex open
$U \subseteq \mathbb{R}$ with $[-\beta, \beta] \subseteq U$, $f \in C^2(U)$ with $F' = -f$ on $U$,
$f(\beta) \le 0 \le f(-\beta)$, $\kappa \ge \|f'\|_{C[-\beta, \beta]}$, smooth $L$-periodic
initial datum $u_{\mathrm{init}} \in C^4$ with $|u_{\mathrm{init}}| \le \beta$, and $C^4$ classical
Allen–Cahn solution $u_e$ taking values in $U$ on $[0, T]$, there exist constants $\tau_0 > 0$,
$h_0 > 0$, and $C > 0$ (independent of $\tau$, $h$, and $M$) such that whenever
$0 < \tau \le \tau_0$ and $\mathrm{meshStep}(L, M) \le h_0$, every `sESAV1` rollout $(u^n, s^n)$
satisfies
$$\|u^n - I_h u_e(t_n)\| + \|\nabla_h (u^n - I_h u_e(t_n))\| + |s^n - E_1(u_e(t_n))|
  \le C (\tau + h^2), \qquad 0 \le n \le \lfloor T / \tau \rfloor.$$ -/
theorem sESAV1_error_estimate_on_open
    {L T ε β κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ,
      0 < τ → τ ≤ τ₀ → meshStep L M ≤ h₀ →
        ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
          IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s →
            ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
              let tn := (n : ℝ) * τ
              let se := allenCahnPotentialEnergy L F (uExact tn)
              let eu := u n - gridRestrict L M (uExact tn)
              discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) + |s n - se| ≤
                C * (τ + (meshStep L M) ^ 2) := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hper_init : IsPeriodic2D L uInit := by
    simpa only [funext hsol.init] using hsol.periodic 0 h0_mem
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open (hf.of_le (by norm_num)) hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ (hf.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  obtain ⟨Ce, hCe_pos, htrunc_step⟩ :=
    exists_firstOrderStep_truncation_bound_on_open (κ := κ) hL hT hU_open hf hFf hsol hu_reg hu_mem
  let Ufn : ℝ × (ℝ × ℝ) → ℝ := Function.uncurry uExact
  have hut_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ Ufn q (1, (0, 0))) := by
    change Continuous (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))) (fderiv ℝ Ufn q))
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).contDiff.comp
      (hu_reg.fderiv_right (m := (3 : ℕ)) le_rfl)).continuous
  have hderiv_Ufn : ∀ r : ℝ, ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ Ufn (s, q))
      (fderiv ℝ Ufn (r, q) (1, (0, 0))) r := fun r q ↦ by
    have hdiff : DifferentiableAt ℝ Ufn (r, q) :=
      (hu_reg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiable (by simp) (r, q)
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, q)) (1, (0, 0)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r q)
    exact hdiff.hasFDerivAt.comp_hasDerivAt r hpair
  have hper_ut : ∀ t ∈ Set.Icc 0 T, IsPeriodic2D L
      (fun p ↦ fderiv ℝ Ufn (t, p) (1, (0, 0))) := by
    intro t ht x y
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t := uniqueDiffOn_Icc hT t ht
    have hderiv : ∀ q : ℝ × ℝ, HasDerivWithinAt (fun τ ↦ Ufn (τ, q))
        (fderiv ℝ Ufn (t, q) (1, (0, 0))) (Set.Icc 0 T) t := fun q ↦
      (hderiv_Ufn t q).hasDerivWithinAt
    exact ⟨by dsimp only
              rw [← (hderiv (x + L, y)).derivWithin huniq, ← (hderiv (x, y)).derivWithin huniq]
              exact derivWithin_congr (fun τ hτ ↦ (hsol.periodic τ hτ x y).1)
                (hsol.periodic t ht x y).1,
      by dsimp only
         rw [← (hderiv (x, y + L)).derivWithin huniq, ← (hderiv (x, y)).derivWithin huniq]
         exact derivWithin_congr (fun τ hτ ↦ (hsol.periodic τ hτ x y).2)
           (hsol.periodic t ht x y).2⟩
  obtain ⟨B_ut, hB_ut0, hB_ut⟩ :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ,
        |fderiv ℝ Ufn (t, p) (1, (0, 0))| ≤ B := by
    let K := Set.Icc 0 T ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L)
    obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
      ⟨(0, (0, 0)), ⟨le_rfl, hT.le⟩, ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩
      hut_cont.abs.continuousOn
    refine ⟨|fderiv ℝ Ufn q₀ (1, (0, 0))|, abs_nonneg _, fun t ht p ↦ ?_⟩
    obtain ⟨p', hp', heq⟩ := (hper_ut t ht).exists_mem_Icc hL p
    exact heq ▸ hq₀ ⟨ht, hp'⟩
  have hFu_c2 : ContDiff ℝ 2 (fun p ↦ F (uInit p)) :=
    contDiff_comp_of_contDiffAt_Icc (huInit_c4.of_le (by norm_cast)) hInit_bound hF_reg
  obtain ⟨C_F0, hC_F0_nn, hC_F0⟩ :=
    exists_periodic_trapezoidal_bound hL hFu_c2 (fun x y ↦ hper_init.comp F x y)
  let gLower := savWeightLowerBound L T ε β κ F f uInit
  let gUpper := savWeightUpperBound L ε β F uInit
  let Cg := savNonlinearLipschitzConst L β F f
    (allenCahnEnergy L ε F uInit + 1) (savWeightUpperBound L ε β F uInit)
  let Mf := supNormIcc β f
  let uDiffBound := L * B_ut
  let C1 := 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
    κ * gUpper + 2 * Cg * uDiffBound + 3
  let C2 := 2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1
  let cMax := max (max C1 C2) 1
  let h₀ := initMeshThreshold L ε F uInit
  have hh₀_pos : 0 < h₀ :=
    initMeshThreshold_pos_of_contDiffAt_Icc hL huInit_c4 hper_init hInit_bound hF_reg
  have hcMax_pos : 0 < cMax := by positivity
  let τ₀ := min 1 (1 / (2 * cMax))
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  have hgL_pos : 0 < gLower := savWeightLowerBound_pos L T ε β κ F f uInit
  let Rconst := Real.sqrt (Real.exp (4 * cMax * T) * (C_F0 ^ 2 + 20 * T * Ce ^ 2) + 1)
  have hR_pos : 0 < Rconst := Real.sqrt_pos.mpr (by positivity)
  let C := (1 / min 1 ε) * Real.sqrt 3 * Rconst
  have hW_step : ∀ M : ℕ, [NeZero M] → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → meshStep L M ≤ h₀ →
      ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
        IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s →
          ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
            discreteL2Norm L M (u n - gridRestrict L M (uExact ((n : ℝ) * τ))) +
              discreteVecL2Norm L M
                (discreteGrad L M (u n - gridRestrict L M (uExact ((n : ℝ) * τ)))) +
              |s n - allenCahnPotentialEnergy L F (uExact ((n : ℝ) * τ))| ≤
              C * (τ + (meshStep L M) ^ 2) := by
    intro M _ τ hτ hτ_le hM_le u s hroll n hn
    have hτ1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
    have hτ_small : τ ≤ 1 / (2 * cMax) := hτ_le.trans (min_le_right _ _)
    have hu0_norm : ‖gridRestrict L M uInit‖ ≤ β :=
      norm_gridRestrict_le fun p ↦ hInit_bound (gridPoint L M p)
    have hroll' : IsSESAV1Rollout L ε κ τ M F f (u 0) u s := by
      simpa only [hroll.initU] using hroll
    refine sESAV1_abstract_error_estimate (gLower := gLower) (gUpper := gUpper)
      (Cg := Cg) (Mf := Mf) (uDiffBound := uDiffBound) (Ce := Ce) (C0 := C_F0)
      (δh := (meshStep L M) ^ 2) (uRef := fun t ↦ gridRestrict L M (uExact t))
      (sRef := fun t ↦ allenCahnPotentialEnergy L F (uExact t))
      hL.le hT hε hκ0 hτ hgL_pos
      (savNonlinearLipschitzConst_pos _ _ _ _ _ _).le (supNormIcc_nonneg β f)
      (mul_nonneg hL.le hB_ut0) (sq_nonneg (meshStep L M)) hτ1 hτ_small ?_ ?_ (fun k hk ↦ ?_)
      hroll' hn
    · rw [hroll.initU, show uExact 0 = uInit from funext hsol.init]
    · rw [hroll.initS, show uExact 0 = uInit from funext hsol.init,
        discretePotentialEnergy_def, allenCahnPotentialEnergy_def, boxIntegral_def,
        gridRestrict_comp L M F uInit]
      exact hC_F0 M
    · let tk := (k : ℝ) * τ; let tk1 := ((k + 1 : ℕ) : ℝ) * τ
      have htk1_eq : tk1 = tk + τ := by dsimp only [tk, tk1]; push_cast; ring
      have htk1_leT : tk + τ ≤ T := by
        rw [← htk1_eq]
        exact (le_div_iff₀ hτ).mp
          ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
      have hu_k : ‖u k‖ ≤ β := norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0_norm hroll k
      have hg_lo : gLower ≤ savWeight L M F (u k) (s k) :=
        savWeightLowerBound_le_savWeight hL hT hε hτ huInit_c4 hper_init hF_reg hmbp hf_reg hκ
          hInit_bound hM_le hroll hk.le
      have hg_hi : savWeight L M F (u k) (s k) ≤ gUpper :=
        (savWeight_le_savWeightUpperBound hL hτ huInit_c4 hper_init hF_reg hmbp hf_reg hκ
          hInit_bound hM_le hroll k).2
      have hLip := sESAV1_nonlinear_lipschitz_on_open hL hκ0 hτ hU_conv hU_open hU_sub
        (hf.of_le (by norm_num)) hFf hmbp huInit_c4 hInit_bound hsol hu_mem hM_le hroll
        ((by linarith : tk ≤ tk + τ).trans htk1_leT) hu_k
      have hfCurr_l2 : discreteL2Norm L M (fun p ↦ f (u k p)) ≤ L * Mf :=
        (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
          (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
            (abs_le.mp ((abs_apply_le_norm (u k) p).trans hu_k))) hL.le)
      have huDiff_l2 : discreteL2Norm L M
          (discreteTimeDiff τ (gridRestrict L M (uExact tk1)) (gridRestrict L M (uExact tk))) ≤
          uDiffBound := by
        refine (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
          (norm_grid_le_iff.mpr fun p ↦ ?_) hL.le)
        rw [discreteTimeDiff_apply, gridRestrict_apply, gridRestrict_apply, htk1_eq]
        have hd_sub := abs_sub_le_of_hasDerivAt_Icc' (by linarith : tk ≤ tk + τ)
          (fun r _ ↦ hderiv_Ufn r (gridPoint L M p))
          (fun r hr ↦ hB_ut r ⟨by linarith [hr.1, show (0 : ℝ) ≤ tk from by positivity],
            hr.2.trans htk1_leT⟩ (gridPoint L M p))
        rw [add_sub_cancel_left] at hd_sub
        rw [abs_div, abs_of_pos hτ]; exact (div_le_iff₀ hτ).mpr hd_sub
      obtain ⟨hrU, hrS⟩ := htrunc_step M tk τ (by positivity) hτ htk1_leT
      refine ⟨hg_lo, hg_hi, hfCurr_l2, huDiff_l2, hLip.1, hLip.2,
        firstOrderStepTruncU L ε κ M F f uExact tk τ,
        firstOrderStepTruncS L M F f uExact tk τ, hrU, hrS, ?_, ?_⟩
      · have hex := firstOrderStep_exact_eqU L ε κ M F f uExact tk τ
        rw [← htk1_eq] at hex; ext p
        simpa only [discreteTimeDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          gridRestrict_apply, smul_eq_mul] using congrFun hex p
      · have hex := firstOrderStep_exact_eqS L M F f uExact tk τ
        rw [← htk1_eq] at hex; exact hex
  exact ⟨τ₀, hτ₀_pos, h₀, hh₀_pos, C, by positivity, hW_step⟩

/-- **Global $O(\tau + h^2)$ error estimate for `sESAV1` (Theorem 3.3)** for globally $C^2$
reactions $f$ with $F' = -f$ on $\mathbb{R}$. -/
theorem sESAV1_error_estimate
    {L T ε β κ : ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ,
      0 < τ → τ ≤ τ₀ → meshStep L M ≤ h₀ →
        ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
          IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s →
            ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
              let tn := (n : ℝ) * τ
              let se := allenCahnPotentialEnergy L F (uExact tn)
              let eu := u n - gridRestrict L M (uExact tn)
              discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) + |s n - se| ≤
                C * (τ + (meshStep L M) ^ 2) :=
  sESAV1_error_estimate_on_open hL hT hε convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp hκ huInit_c4 hInit_bound hsol hu_reg
    (fun _ _ _ ↦ trivial)

end TheoremThree

/-! ### 3. Semidiscrete $O(\tau)$ Error Estimate (Remark 4) -/

section SemidiscreteConvergence
private lemma abs_discreteLaplacian_le {L B : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L)
    {v : ZMod M × ZMod M → ℝ} (hv : ∀ q : ZMod M × ZMod M, |v q| ≤ B)
    (p : ZMod M × ZMod M) : |discreteLaplacian L M v p| ≤ 8 * B / (meshStep L M) ^ 2 := by
  rcases p with ⟨i, j⟩
  have hh2 : 0 < (meshStep L M) ^ 2 := sq_pos_of_pos (meshStep_pos hL)
  rw [discreteLaplacian_apply, abs_div, abs_of_pos hh2]
  refine div_le_div_of_nonneg_right ?_ hh2.le
  have h1 := abs_add_le (v (i + 1, j) + v (i - 1, j) + v (i, j + 1) + v (i, j - 1))
    (-(4 * v (i, j)))
  have h2 := abs_add_le (v (i + 1, j) + v (i - 1, j) + v (i, j + 1)) (v (i, j - 1))
  have h3 := abs_add_le (v (i + 1, j) + v (i - 1, j)) (v (i, j + 1))
  have h4 := abs_add_le (v (i + 1, j)) (v (i - 1, j))
  have h5 : |-(4 * v (i, j))| ≤ 4 * B := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hv (i, j)]
  rw [sub_eq_add_neg]; linarith [hv (i + 1, j), hv (i - 1, j), hv (i, j + 1), hv (i, j - 1)]
private lemma abs_slope_sub_left_and_right_le {g g₁ g₂ : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hgc : ContinuousOn g (Set.Icc a b)) (hg1c : ContinuousOn g₁ (Set.Icc a b))
    (hd1 : ∀ r ∈ Set.Ioo a b, HasDerivAt g (g₁ r) r)
    (hd2 : ∀ r ∈ Set.Ioo a b, HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Ioo a b, |g₂ r| ≤ B) :
    |(g b - g a) / (b - a) - g₁ a| ≤ B * (b - a) ∧
      |(g b - g a) / (b - a) - g₁ b| ≤ B * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g₁ hab hgc hd1
  obtain ⟨d1, hd1_mem, hslope1⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc.1
    (hg1c.mono (Set.Icc_subset_Icc le_rfl hc.2.le))
    (fun r hr ↦ hd2 r ⟨hr.1, hr.2.trans hc.2⟩)
  obtain ⟨d2, hd2_mem, hslope2⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc.2
    (hg1c.mono (Set.Icc_subset_Icc hc.1.le le_rfl))
    (fun r hr ↦ hd2 r ⟨hc.1.trans hr.1, hr.2⟩)
  have hd1_in : d1 ∈ Set.Ioo a b := ⟨hd1_mem.1, hd1_mem.2.trans hc.2⟩
  have hd2_in : d2 ∈ Set.Ioo a b := ⟨hc.1.trans hd2_mem.1, hd2_mem.2⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB d1 hd1_in)
  refine ⟨?_, ?_⟩
  · have hdiff : g₁ c - g₁ a = g₂ d1 * (c - a) := by
      rw [hslope1, div_mul_cancel₀ _ (sub_ne_zero.mpr hc.1.ne')]
    rw [← hslope, hdiff, abs_mul, abs_of_pos (sub_pos.mpr hc.1)]
    exact mul_le_mul (hB d1 hd1_in) (by linarith [hc.2]) (sub_nonneg.mpr hc.1.le) hB0
  · have hdiff : g₁ c - g₁ b = -(g₂ d2 * (b - c)) := by
      have := congrArg (· * (b - c)) hslope2
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hc.2.ne')] at this; linarith
    rw [← hslope, hdiff, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hc.2)]
    exact mul_le_mul (hB d2 hd2_in) (by linarith [hc.1]) (sub_nonneg.mpr hc.2.le) hB0
private lemma hasDerivAt_discreteLaplacian_semidiscrete
    {L : ℝ} {M : ℕ} [NeZero M] {u : ℝ → ZMod M × ZMod M → ℝ}
    {u' : ZMod M × ZMod M → ℝ} {t : ℝ}
    (hd : ∀ q : ZMod M × ZMod M, HasDerivAt (fun s ↦ u s q) (u' q) t)
    (p : ZMod M × ZMod M) :
    HasDerivAt (fun s ↦ discreteLaplacian L M (u s) p) (discreteLaplacian L M u' p) t := by
  rcases p with ⟨i, j⟩
  have hsum := (((((hd (i + 1, j)).add (hd (i - 1, j))).add (hd (i, j + 1))).add
    (hd (i, j - 1))).sub ((hd (i, j)).const_mul 4)).div_const ((meshStep L M) ^ 2)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_ <;>
    simp [discreteLaplacian_apply]
private lemma continuousOn_discreteLaplacian_semidiscrete
    {L : ℝ} {M : ℕ} [NeZero M] {u : ℝ → ZMod M × ZMod M → ℝ} {S : Set ℝ}
    (hc : ∀ q : ZMod M × ZMod M, ContinuousOn (fun s ↦ u s q) S) (p : ZMod M × ZMod M) :
    ContinuousOn (fun s ↦ discreteLaplacian L M (u s) p) S := by
  rcases p with ⟨i, j⟩
  have h := (((((hc (i + 1, j)).add (hc (i - 1, j))).add (hc (i, j + 1))).add
    (hc (i, j - 1))).sub ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (4 : ℝ)) S).mul
      (hc (i, j)))).mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ((meshStep L M) ^ 2)⁻¹) S)
  exact h.congr fun s _ ↦ by simp [discreteLaplacian_apply, div_eq_mul_inv]
private lemma continuousOn_sum_finset {α : Type*} (s : Finset α) {S : Set ℝ}
    {g : α → ℝ → ℝ} (hg : ∀ a ∈ s, ContinuousOn (g a) S) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, g a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert a s' ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s', g b t) = fun t ↦ g a t + ∑ b ∈ s', g b t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]; exact (hg a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- **Semidiscrete $O(\tau)$ error estimate for `sESAV1` (convex open-domain version)**:
for any fixed spatial mesh `M` (`[NeZero M]`) and discrete initial datum `u0` with `‖u0‖ ≤ β`,
if $u_{h,e}(t)$ solves the space-discrete Allen–Cahn ODE (`IsSemidiscreteAllenCahnSolution`) with
initial datum $u_0$ and takes values in $U$ on $[0, T]$, then there exist constants $\tau_0 > 0$
and $C_h > 0$ (independent of $\tau$) such that whenever $0 < \tau \le \tau_0$,
$$\|u^n - u_{h,e}(t_n)\| + \|\nabla_h (u^n - u_{h,e}(t_n))\| + |s^n - E_{1h}(u_{h,e}(t_n))|
  \le C_h \tau, \qquad 0 \le n \le \lfloor T / \tau \rfloor.$$ -/
theorem sESAV1_semidiscrete_error_estimate_on_open
    {L T ε β κ : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {uSemi : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (hu0_norm : ‖u0‖ ≤ β)
    (hsemi : IsSemidiscreteAllenCahnSolution L T ε M f u0 uSemi)
    (huSemi_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, uSemi t p ∈ U) :
    ∃ τ₀ > 0, ∃ Ch > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
        IsSESAV1Rollout L ε κ τ M F f u0 u s →
          ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
            let tn := (n : ℝ) * τ
            let se := discretePotentialEnergy L M F (uSemi tn)
            let eu := u n - uSemi tn
            discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) + |s n - se| ≤
              Ch * τ := by
  have hκ0 : 0 ≤ κ := (derivSupNorm_nonneg β f).trans hκ
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open (hf.of_le (by norm_num)) hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ (hf.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  have huSemi_mbp : ∀ t ∈ Set.Icc 0 T, ‖uSemi t‖ ≤ β :=
    semidiscrete_allenCahn_mbp_on_interval hL hU_conv hU_open hU_sub (hf.of_le (by norm_num))
      hmbp hsemi huSemi_mem hu0_norm
  have huSemi_pt : ∀ t ∈ Set.Icc 0 T, ∀ p, |uSemi t p| ≤ β := fun t ht p ↦
    (abs_apply_le_norm (uSemi t) p).trans (huSemi_mbp t ht)
  let hh := meshStep L M; have hh_pos : 0 < hh := meshStep_pos hL
  let Mf := supNormIcc β f; let Mf1 := derivSupNorm β f
  have hMf_nn : 0 ≤ Mf := supNormIcc_nonneg β f; have hMf1_nn : 0 ≤ Mf1 := derivSupNorm_nonneg β f
  let g1 : ℝ → ZMod M × ZMod M → ℝ :=
    fun t p ↦ ε ^ 2 * discreteLaplacian L M (uSemi t) p + f (uSemi t p)
  let g2 : ℝ → ZMod M × ZMod M → ℝ :=
    fun t p ↦ ε ^ 2 * discreteLaplacian L M (g1 t) p + deriv f (uSemi t p) * g1 t p
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans ((abs_apply_le_norm u0 0).trans hu0_norm)
  let B_ut_h : ℝ := ε ^ 2 * (8 * β / hh ^ 2) + Mf
  let B_utt_h : ℝ := (ε ^ 2 * 8 / hh ^ 2 + Mf1) * B_ut_h
  have hB_ut_nn : 0 ≤ B_ut_h := by positivity
  have hg1_bound : ∀ t ∈ Set.Icc 0 T, ∀ p, |g1 t p| ≤ B_ut_h := fun t ht p ↦ by
    have h1 := abs_discreteLaplacian_le hL (huSemi_pt t ht) p
    have h2 : |f (uSemi t p)| ≤ Mf := abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt t ht p))
    have htri := abs_add_le (ε ^ 2 * discreteLaplacian L M (uSemi t) p) (f (uSemi t p))
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)] at htri
    dsimp only [g1, B_ut_h]; linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)]
  have hg2_bound : ∀ t ∈ Set.Icc 0 T, ∀ p, |g2 t p| ≤ B_utt_h := fun t ht p ↦ by
    have h1 := abs_discreteLaplacian_le hL (hg1_bound t ht) p
    have h2 : |deriv f (uSemi t p)| ≤ Mf1 :=
      abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht p))
    have htri := abs_add_le (ε ^ 2 * discreteLaplacian L M (g1 t) p) (deriv f (uSemi t p) * g1 t p)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)] at htri
    have hm1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have hm2 := mul_le_mul h2 (hg1_bound t ht p) (abs_nonneg _) hMf1_nn
    dsimp only [g2, B_utt_h]
    linarith [show ε ^ 2 * (8 * B_ut_h / hh ^ 2) + Mf1 * B_ut_h =
      (ε ^ 2 * 8 / hh ^ 2 + Mf1) * B_ut_h by ring]
  have hg1_cont : ∀ p, ContinuousOn (fun t ↦ g1 t p) (Set.Icc 0 T) := fun p ↦
    (continuousOn_const.mul (continuousOn_discreteLaplacian_semidiscrete hsemi.continuousOn p)).add
      (hf.continuousOn.comp (hsemi.continuousOn p) fun t ht ↦ huSemi_mem t ht p)
  have hg1_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ p, HasDerivAt (fun s ↦ g1 s p) (g2 t p) t := fun t ht p ↦ by
    have hf_d : HasDerivAt f (deriv f (uSemi t p)) (uSemi t p) :=
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hU_open.mem_nhds (huSemi_mem t (Set.Ioc_subset_Icc_self ht) p))).differentiableAt
        (by simp) |>.hasDerivAt
    exact ((hasDerivAt_discreteLaplacian_semidiscrete (hsemi.ode t ht) p).const_mul (ε ^ 2)).add
      (hf_d.comp t (hsemi.ode t ht p))
  let eBound := discreteAllenCahnEnergy L M ε F u0
  let gLower := savWeightLowerBoundFixedMesh L T ε β κ M F f u0
  let gUpper := savWeightUpperBoundFixedMesh L ε β M F u0
  let Cg := savNonlinearLipschitzConst L β F f eBound gUpper
  let uDiffBound := L * B_ut_h
  let C1 := 10 * Cg ^ 2 + 10 * κ ^ 2 * Cg ^ 2 * uDiffBound ^ 2 + 16 * gUpper ^ 2 * κ ^ 2 +
    κ * gUpper + 2 * Cg * uDiffBound + 3
  let C2 := 2 * Cg * uDiffBound + 4 * (gUpper * L * Mf) ^ 2 + 1
  let cMax := max (max C1 C2) 1
  have hcMax_pos : 0 < cMax := by positivity
  let τ₀ := min 1 (1 / (2 * cMax))
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  have hgL_pos : 0 < gLower := savWeightLowerBoundFixedMesh_pos L T ε β κ M F f u0
  let CeU_h := L * (B_utt_h + (Mf1 + κ) * B_ut_h)
  let CeS_h := L ^ 2 * (Mf1 * B_ut_h ^ 2 + Mf * B_utt_h + Mf * B_utt_h)
  let Ce_h := max CeU_h CeS_h + 1
  let Rconst := Real.sqrt (Real.exp (4 * cMax * T) * (20 * T * Ce_h ^ 2) + 1)
  have hR_pos : 0 < Rconst := Real.sqrt_pos.mpr (by positivity)
  let Ch := (1 / min 1 ε) * Real.sqrt 3 * Rconst
  refine ⟨τ₀, hτ₀_pos, Ch, by positivity, fun τ hτ hτ_le u s hroll n hn ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hτ_small : τ ≤ 1 / (2 * cMax) := hτ_le.trans (min_le_right _ _)
  have hroll' : IsSESAV1Rollout L ε κ τ M F f (u 0) u s := by
    simpa only [hroll.initU] using hroll
  have hret := sESAV1_abstract_error_estimate (gLower := gLower) (gUpper := gUpper)
    (Cg := Cg) (Mf := Mf) (uDiffBound := uDiffBound) (Ce := Ce_h) (C0 := 0) (δh := 0)
    (uRef := uSemi) (sRef := fun t ↦ discretePotentialEnergy L M F (uSemi t))
    hL.le hT hε hκ0 hτ hgL_pos (savNonlinearLipschitzConst_pos _ _ _ _ _ _).le hMf_nn
    (mul_nonneg hL.le hB_ut_nn) le_rfl hτ1 hτ_small
    (by rw [hroll.initU, hsemi.init])
    (by rw [hroll.initS, hsemi.init, sub_self, abs_zero, zero_mul])
    (fun k hk ↦ ?_) hroll' hn
  · convert hret using 1
    dsimp only [Ch, Rconst, cMax, C1, C2]
    rw [add_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add]
  let tk := (k : ℝ) * τ
  let tk1 := ((k + 1 : ℕ) : ℝ) * τ
  have htk1_eq : tk1 = tk + τ := by dsimp only [tk, tk1]; push_cast; ring
  have htk1_leT : tk1 ≤ T :=
    (le_div_iff₀ hτ).mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hτ.le)))
  have htk_nn : 0 ≤ tk := by positivity
  have htk_mem : tk ∈ Set.Icc 0 T := ⟨htk_nn, (by linarith [htk1_eq] : tk ≤ tk1).trans htk1_leT⟩
  have htk1_mem : tk1 ∈ Set.Icc 0 T := ⟨by linarith [htk1_eq], htk1_leT⟩
  have hlt_tk : tk < tk1 := by linarith [htk1_eq]
  have hu_k : ‖u k‖ ≤ β := norm_le_of_isSESAV1Rollout hL hτ hmbp hf_reg hκ hu0_norm hroll k
  have hg_lo : gLower ≤ savWeight L M F (u k) (s k) :=
    savWeightLowerBoundFixedMesh_le_savWeight hL hT hε hτ hF_cont hmbp hf_reg hκ hu0_norm hroll
      hk.le
  have hg_hi : savWeight L M F (u k) (s k) ≤ gUpper :=
    savWeight_le_exp_discreteAllenCahnEnergy hL hτ hF_cont hmbp hf_reg hκ hu0_norm hroll k
  have hs_k_le : s k ≤ eBound := s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout hκ0 hτ hroll k
  have hse_k_le : discretePotentialEnergy L M F (uSemi tk) ≤ eBound := by
    have he_anti := discreteAllenCahnEnergy_antitone_on_open hL hF_cont
      (fun x hx ↦ hFf x (hU_sub hx)) hsemi
      (fun t ht p ↦ abs_le.mp (huSemi_pt t ht p)) ⟨le_rfl, hT.le⟩ htk_mem htk_nn
    rw [hsemi.init, discreteAllenCahnEnergy_def] at he_anti
    dsimp only [eBound]
    linarith [mul_nonneg (div_nonneg (sq_nonneg ε) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg (discreteVecL2Norm L M (discreteGrad L M (uSemi tk))))]
  have hLip := savWeight_and_reaction_lipschitz_grid hL hF_cont
    (fun x hx ↦ hFf x (hU_sub hx)) hf_reg hu_k (huSemi_mbp tk htk_mem) hs_k_le hse_k_le hg_hi
  have hg_ref_one : savWeight L M F (uSemi tk) (discretePotentialEnergy L M F (uSemi tk)) = 1 :=
    savWeight_discretePotentialEnergy L M F (uSemi tk)
  have hl2_pt : ∀ (φ : ZMod M × ZMod M → ℝ) (B : ℝ), 0 ≤ B → (∀ p, |φ p| ≤ B) →
      discreteL2Norm L M φ ≤ L * B := fun φ B _ hφ ↦
    (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr hφ) hL.le)
  have hfCurr_l2 : discreteL2Norm L M (fun p ↦ f (u k p)) ≤ L * Mf :=
    hl2_pt _ Mf hMf_nn fun p ↦ abs_le_supNormIcc hf_cont
      (abs_le.mp ((abs_apply_le_norm (u k) p).trans hu_k))
  have hsub_pt : ∀ p : ZMod M × ZMod M,
      |(uSemi tk1 p - uSemi tk p) / τ - g1 tk p| ≤ B_utt_h * τ ∧
        |(uSemi tk1 p - uSemi tk p) / τ - g1 tk1 p| ≤ B_utt_h * τ := fun p ↦ by
    have hm := abs_slope_sub_left_and_right_le hlt_tk
      ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
      ((hg1_cont p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
      (fun r hr ↦ hsemi.ode r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg1_deriv r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      (fun r hr ↦ hg2_bound r ⟨htk_nn.trans hr.1.le, hr.2.le.trans htk1_leT⟩ p)
    rwa [show tk1 - tk = τ by linarith] at hm
  have huDiff_pt : ∀ p : ZMod M × ZMod M, |uSemi tk1 p - uSemi tk p| ≤ B_ut_h * τ := fun p ↦ by
    have hdiv : |(uSemi tk1 p - uSemi tk p) / τ| ≤ B_ut_h := by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ uSemi s p) (fun s ↦ g1 s p)
        hlt_tk ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
        (fun r hr ↦ hsemi.ode r ⟨htk_nn.trans_lt hr.1, hr.2.le.trans htk1_leT⟩ p)
      rw [show tk1 - tk = τ by linarith] at hslope
      rw [← hslope]
      exact hg1_bound c ⟨htk_nn.trans hc.1.le, hc.2.le.trans htk1_leT⟩ p
    rw [abs_div, abs_of_pos hτ] at hdiv
    exact (div_le_iff₀ hτ).mp hdiv
  have huDiff_l2 : discreteL2Norm L M (discreteTimeDiff τ (uSemi tk1) (uSemi tk)) ≤ uDiffBound :=
    hl2_pt _ B_ut_h hB_ut_nn fun p ↦ by
      rw [discreteTimeDiff_apply, abs_div, abs_of_pos hτ]; exact (div_le_iff₀ hτ).mpr (huDiff_pt p)
  let rU : ZMod M × ZMod M → ℝ :=
    discreteTimeDiff τ (uSemi tk1) (uSemi tk) -
      (ε ^ 2 • discreteLaplacian L M (uSemi tk1) + (fun p ↦ f (uSemi tk p)) -
        κ • (uSemi tk1 - uSemi tk))
  let rS : ℝ :=
    (discretePotentialEnergy L M F (uSemi tk1) - discretePotentialEnergy L M F (uSemi tk)) / τ +
      discreteInner L M (fun p ↦ f (uSemi tk p)) (discreteTimeDiff τ (uSemi tk1) (uSemi tk))
  have hrU_le : discreteL2Norm L M rU ≤ Ce_h * (τ + 0) := by
    rw [add_zero]
    have hpt : ∀ p, |rU p| ≤ B_utt_h * τ + Mf1 * (B_ut_h * τ) + κ * (B_ut_h * τ) := fun p ↦ by
      have h1 := (hsub_pt p).2
      have h2 : |f (uSemi tk1 p) - f (uSemi tk p)| ≤ Mf1 * (B_ut_h * τ) :=
        (abs_sub_le_derivSupNorm_mul hf_reg (abs_le.mp (huSemi_pt tk1 htk1_mem p))
          (abs_le.mp (huSemi_pt tk htk_mem p))).trans
          (mul_le_mul_of_nonneg_left (huDiff_pt p) hMf1_nn)
      have h3 : |κ * (uSemi tk1 p - uSemi tk p)| ≤ κ * (B_ut_h * τ) := by
        rw [abs_mul, abs_of_nonneg hκ0]; exact mul_le_mul_of_nonneg_left (huDiff_pt p) hκ0
      have hrU_eq : rU p = ((uSemi tk1 p - uSemi tk p) / τ - g1 tk1 p) +
          (f (uSemi tk1 p) - f (uSemi tk p)) + κ * (uSemi tk1 p - uSemi tk p) := by
        simp only [rU, g1, discreteTimeDiff_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      rw [hrU_eq]
      linarith [abs_add_le ((uSemi tk1 p - uSemi tk p) / τ - g1 tk1 p +
          (f (uSemi tk1 p) - f (uSemi tk p))) (κ * (uSemi tk1 p - uSemi tk p)),
        abs_add_le ((uSemi tk1 p - uSemi tk p) / τ - g1 tk1 p) (f (uSemi tk1 p) - f (uSemi tk p))]
    have hCe1 : CeU_h ≤ Ce_h := (le_max_left _ _).trans (by dsimp only [Ce_h]; linarith)
    exact (hl2_pt rU _ (by positivity) hpt).trans (by
      calc L * (B_utt_h * τ + Mf1 * (B_ut_h * τ) + κ * (B_ut_h * τ)) = CeU_h * τ := by
            dsimp only [CeU_h]; ring
        _ ≤ Ce_h * τ := mul_le_mul_of_nonneg_right hCe1 hτ.le)
  have hrS_le : |rS| ≤ Ce_h * (τ + 0) := by
    rw [add_zero]
    let s1 : ℝ → ℝ := fun t ↦ -discreteInner L M (fun p ↦ f (uSemi t p)) (g1 t)
    let s2 : ℝ → ℝ := fun t ↦
      -(discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g1 t) +
        discreteInner L M (fun p ↦ f (uSemi t p)) (g2 t))
    have hse_cont : ContinuousOn (fun t ↦ discretePotentialEnergy L M F (uSemi t))
        (Set.Icc tk tk1) := by
      have heq : (fun t ↦ discretePotentialEnergy L M F (uSemi t)) =
          fun t ↦ hh ^ 2 * ∑ p : ZMod M × ZMod M, F (uSemi t p) := by
        ext t; simp [discretePotentialEnergy_def, discreteInner_def, hh]
      rw [heq]
      exact continuousOn_const.mul (continuousOn_sum_finset _ fun p _ ↦
        hF_cont.comp ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
          fun t ht ↦ abs_le.mp (huSemi_pt t ⟨htk_nn.trans ht.1, ht.2.trans htk1_leT⟩ p))
    have hs1_cont : ContinuousOn s1 (Set.Icc tk tk1) := by
      have heq : s1 = fun t ↦ -hh ^ 2 * ∑ p : ZMod M × ZMod M, f (uSemi t p) * g1 t p := by
        ext t; simp [s1, discreteInner_def, hh]
      rw [heq]
      exact continuousOn_const.mul (continuousOn_sum_finset _ fun p _ ↦
        (hf_cont.comp ((hsemi.continuousOn p).mono (Set.Icc_subset_Icc htk_nn htk1_leT))
          fun t ht ↦ abs_le.mp (huSemi_pt t ⟨htk_nn.trans ht.1, ht.2.trans htk1_leT⟩ p)).mul
          ((hg1_cont p).mono (Set.Icc_subset_Icc htk_nn htk1_leT)))
    have hse_d : ∀ t ∈ Set.Ioo tk tk1,
        HasDerivAt (fun r ↦ discretePotentialEnergy L M F (uSemi r)) (s1 t) t := fun t ht ↦ by
      have ht_ioc : t ∈ Set.Ioc 0 T := ⟨htk_nn.trans_lt ht.1, ht.2.le.trans htk1_leT⟩
      have heq : (fun r ↦ discretePotentialEnergy L M F (uSemi r)) =
          fun r ↦ hh ^ 2 * ∑ p : ZMod M × ZMod M, F (uSemi r p) := by
        ext r; simp [discretePotentialEnergy_def, discreteInner_def, hh]
      rw [heq]
      have hsum : HasDerivAt (fun r ↦ ∑ p : ZMod M × ZMod M, F (uSemi r p))
          (∑ p : ZMod M × ZMod M, -f (uSemi t p) * g1 t p) t :=
        HasDerivAt.fun_sum fun p _ ↦
          (hFf (uSemi t p) (huSemi_mem t (Set.Ioc_subset_Icc_self ht_ioc) p)).comp t
            (hsemi.ode t ht_ioc p)
      exact (hsum.const_mul (hh ^ 2)).congr_deriv (by
        simp only [s1, discreteInner_def, hh, neg_mul, Finset.sum_neg_distrib, mul_neg])
    have hs1_d : ∀ t ∈ Set.Ioo tk tk1, HasDerivAt s1 (s2 t) t := fun t ht ↦ by
      have ht_ioc : t ∈ Set.Ioc 0 T := ⟨htk_nn.trans_lt ht.1, ht.2.le.trans htk1_leT⟩
      have heq : s1 = fun r ↦ -hh ^ 2 * ∑ p : ZMod M × ZMod M, f (uSemi r p) * g1 r p := by
        ext r; simp [s1, discreteInner_def, hh]
      rw [heq]
      have hsum : HasDerivAt (fun r ↦ ∑ p : ZMod M × ZMod M, f (uSemi r p) * g1 r p)
          (∑ p : ZMod M × ZMod M,
            ((deriv f (uSemi t p) * g1 t p) * g1 t p + f (uSemi t p) * g2 t p)) t :=
        HasDerivAt.fun_sum fun p _ ↦ by
          have hf_d : HasDerivAt f (deriv f (uSemi t p)) (uSemi t p) :=
            ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (hU_open.mem_nhds
              (huSemi_mem t (Set.Ioc_subset_Icc_self ht_ioc) p))).differentiableAt
              (by simp) |>.hasDerivAt
          exact (hf_d.comp t (hsemi.ode t ht_ioc p)).mul (hg1_deriv t ht_ioc p)
      exact (hsum.const_mul (-hh ^ 2)).congr_deriv (by
        simp only [s2, discreteInner_def, hh, Finset.sum_add_distrib]; ring)
    have hs2_bd : ∀ t ∈ Set.Ioo tk tk1, |s2 t| ≤ L ^ 2 * (Mf1 * B_ut_h ^ 2 + Mf * B_utt_h) := by
      intro t ht; have ht_mem : t ∈ Set.Icc 0 T := ⟨htk_nn.trans ht.1.le, ht.2.le.trans htk1_leT⟩
      have h1 : |discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g1 t)| ≤
          L ^ 2 * (Mf1 * B_ut_h ^ 2) := by
        have hl := hl2_pt (fun p ↦ deriv f (uSemi t p) * g1 t p) (Mf1 * B_ut_h) (by positivity)
          fun p ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_deriv_le_derivSupNorm hf_reg (abs_le.mp (huSemi_pt t ht_mem p)))
              (hg1_bound t ht_mem p) (abs_nonneg _) hMf1_nn
        have hr := hl2_pt (g1 t) B_ut_h hB_ut_nn (hg1_bound t ht_mem)
        exact ((abs_discreteInner_le L M _ _).trans
          (mul_le_mul hl hr (discreteL2Norm_nonneg L M _) (by positivity))).trans_eq (by ring)
      have h2 : |discreteInner L M (fun p ↦ f (uSemi t p)) (g2 t)| ≤ L ^ 2 * (Mf * B_utt_h) := by
        have hl := hl2_pt (fun p ↦ f (uSemi t p)) Mf hMf_nn fun p ↦
          abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt t ht_mem p))
        have hr := hl2_pt (g2 t) B_utt_h (by positivity) (hg2_bound t ht_mem)
        exact ((abs_discreteInner_le L M _ _).trans
          (mul_le_mul hl hr (discreteL2Norm_nonneg L M _) (by positivity))).trans_eq (by ring)
      dsimp only [s2]; rw [abs_neg]
      linarith [abs_add_le (discreteInner L M (fun p ↦ deriv f (uSemi t p) * g1 t p) (g1 t))
        (discreteInner L M (fun p ↦ f (uSemi t p)) (g2 t))]
    have hm_s := (abs_slope_sub_left_and_right_le hlt_tk hse_cont hs1_cont hse_d hs1_d hs2_bd).1
    rw [show tk1 - tk = τ by linarith] at hm_s
    have hin_err : |discreteInner L M (fun p ↦ f (uSemi tk p))
          (discreteTimeDiff τ (uSemi tk1) (uSemi tk) - g1 tk)| ≤ L ^ 2 * (Mf * B_utt_h) * τ := by
      have hl := hl2_pt (fun p ↦ f (uSemi tk p)) Mf hMf_nn fun p ↦
        abs_le_supNormIcc hf_cont (abs_le.mp (huSemi_pt tk htk_mem p))
      have hr := hl2_pt (discreteTimeDiff τ (uSemi tk1) (uSemi tk) - g1 tk) (B_utt_h * τ)
        (by positivity) fun p ↦ by
          simpa only [Pi.sub_apply, discreteTimeDiff_apply] using (hsub_pt p).1
      exact ((abs_discreteInner_le L M _ _).trans
        (mul_le_mul hl hr (discreteL2Norm_nonneg L M _) (by positivity))).trans_eq (by ring)
    have hrS_eq : rS = ((discretePotentialEnergy L M F (uSemi tk1) -
          discretePotentialEnergy L M F (uSemi tk)) / τ - s1 tk) +
        discreteInner L M (fun p ↦ f (uSemi tk p))
          (discreteTimeDiff τ (uSemi tk1) (uSemi tk) - g1 tk) := by
      dsimp only [rS, s1]; rw [discreteInner_sub_right]; ring
    have hCe2 : CeS_h ≤ Ce_h := (le_max_right _ _).trans (by dsimp only [Ce_h]; linarith)
    rw [hrS_eq]
    exact ((abs_add_le _ _).trans (add_le_add hm_s hin_err)).trans (by
      calc L ^ 2 * (Mf1 * B_ut_h ^ 2 + Mf * B_utt_h) * τ + L ^ 2 * (Mf * B_utt_h) * τ
          = CeS_h * τ := by dsimp only [CeS_h]; ring
        _ ≤ Ce_h * τ := mul_le_mul_of_nonneg_right hCe2 hτ.le)
  refine ⟨hg_lo, hg_hi, hfCurr_l2, huDiff_l2, hLip.1, hLip.2, rU, rS, hrU_le, hrS_le, ?_, ?_⟩
  · dsimp only [rU, tk, tk1]; rw [hg_ref_one, one_smul, mul_one]; ext p; simp
  · dsimp only [rS, tk, tk1]; rw [hg_ref_one]; ring

/-- **Semidiscrete $O(\tau)$ error estimate for `sESAV1`** for globally $C^2$ reactions $f$
with $F' = -f$ on $\mathbb{R}$, holding for every fixed mesh `M` (`[NeZero M]`) and discrete
initial datum `u0` with `‖u0‖ ≤ β`. -/
theorem sESAV1_semidiscrete_error_estimate
    {L T ε β κ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {u0 : ZMod M × ZMod M → ℝ} {uSemi : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f) (hκ : derivSupNorm β f ≤ κ)
    (hu0_norm : ‖u0‖ ≤ β)
    (hsemi : IsSemidiscreteAllenCahnSolution L T ε M f u0 uSemi) :
    ∃ τ₀ > 0, ∃ Ch > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ u : ℕ → ZMod M × ZMod M → ℝ, ∀ s : ℕ → ℝ,
        IsSESAV1Rollout L ε κ τ M F f u0 u s →
          ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
            let tn := (n : ℝ) * τ
            let se := discretePotentialEnergy L M F (uSemi tn)
            let eu := u n - uSemi tn
            discreteL2Norm L M eu + discreteVecL2Norm L M (discreteGrad L M eu) +
              |s n - se| ≤ Ch * τ :=
  sESAV1_semidiscrete_error_estimate_on_open hL hT hε convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp hκ hu0_norm hsemi (fun _ _ _ ↦ trivial)

end SemidiscreteConvergence

/-! ### 4. Non-Degenerate Intended-Domain Joint Witnesses -/

section JointWitnesses

/-- **Non-degenerate joint witness for `sESAV1_error_estimate`**: on the exact
spatially non-constant 2D periodic solution `decayingMode2D 1 1` ($L = 1$, $T = 1$,
$\varepsilon = 1$, $\beta = 1$, $\kappa = 2$, $f \equiv 0$, $F \equiv 0$), the hypotheses of
`sESAV1_error_estimate` are jointly satisfied and yield explicit $\tau_0 > 0$, $h_0 > 0$, $C > 0$,
a mesh `M ≥ 4` with non-constant nodal initial values, and an admissible $\tau > 0$ along
`sESAV1Seq`. -/
theorem exists_decayingMode_sESAV1_error_witness :
    let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
    let uExact : ℝ → ℝ × ℝ → ℝ := decayingMode2D 1 1
    uInit (0, 0) ≠ uInit (1 / 2, 0) ∧
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∃ (M : ℕ) (_ : NeZero M), ∃ τ : ℝ,
      4 ≤ M ∧ 0 < τ ∧ τ ≤ τ₀ ∧ meshStep 1 M ≤ h₀ ∧
      let u : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV1Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).1
      let s : ℕ → ℝ :=
        fun n ↦ (sESAV1Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).2
      IsSESAV1Rollout 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) u s ∧
      ∀ n : ℕ, n ≤ Nat.floor (1 / τ) →
        discreteL2Norm 1 M (u n - gridRestrict 1 M (uExact ((n : ℝ) * τ))) +
          discreteVecL2Norm 1 M
            (discreteGrad 1 M (u n - gridRestrict 1 M (uExact ((n : ℝ) * τ)))) +
          |s n - allenCahnPotentialEnergy 1 (fun _ ↦ 0) (uExact ((n : ℝ) * τ))| ≤
          C * (τ + (meshStep 1 M) ^ 2) := by
  dsimp only
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
  let uExact : ℝ → ℝ × ℝ → ℝ := decayingMode2D 1 1
  have hsol : IsClassicalAllenCahnSolution 1 1 1 (fun _ ↦ 0) uInit uExact :=
    isClassicalAllenCahnSolution_decayingMode2D hL 1 1
  have hu_reg : ContDiff ℝ 4 (Function.uncurry uExact) := by
    have heq : Function.uncurry uExact = fun q : ℝ × (ℝ × ℝ) ↦
        (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * q.1) *
          Real.cos (2 * Real.pi * q.2.1) * Real.cos (2 * Real.pi * q.2.2) := by
      ext ⟨t, x, y⟩; simp [uExact, decayingMode2D_def]
    rw [heq]; fun_prop
  have huInit_c4 : ContDiff ℝ 4 uInit := hu_reg.comp (contDiff_const.prodMk contDiff_id)
  have hmbp : SatisfiesMBPCondition 1 (fun _ ↦ 0) := by
    rw [satisfiesMBPCondition_def]; exact ⟨le_rfl, le_rfl⟩
  have hκ : derivSupNorm 1 (fun _ ↦ 0) ≤ 2 := by
    rw [derivSupNorm_def]
    have h0 : (fun x : ℝ ↦ |deriv (fun _ : ℝ ↦ (0 : ℝ)) x|) '' Set.Icc (-1 : ℝ) 1 = {0} := by
      ext y; simp only [deriv_const', abs_zero, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
    rw [h0, csSup_singleton]; norm_num
  have hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ 1 :=
    (decayingMode2D_energy_and_mbp hL zero_le_one).2.2 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨τ₀, hτ₀, h₀, hh₀, C, hC, herr⟩ := sESAV1_error_estimate hL hL hL contDiff_const
    (fun _ ↦ (hasDerivAt_const _ (0 : ℝ)).congr_deriv (by ring))
    hmbp hκ huInit_c4 hInit_bound hsol hu_reg
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / h₀)
  let M : ℕ := max 4 K₀; let instM : NeZero M := ⟨by omega⟩
  have hM_le : meshStep 1 M ≤ h₀ := by
    rw [meshStep_def]
    have hgt : 1 / h₀ < (M : ℝ) := hK₀.trans_le (Nat.cast_le.mpr (le_max_right 4 K₀))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr ((div_lt_iff₀' hh₀).mp hgt).le
  let τ : ℝ := τ₀ / 2; have hτ : 0 < τ := half_pos hτ₀
  let u : ℕ → ZMod M × ZMod M → ℝ :=
    fun n ↦ (sESAV1Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).1
  let s : ℕ → ℝ :=
    fun n ↦ (sESAV1Seq 1 1 2 τ M (fun _ ↦ 0) (fun _ ↦ 0) (gridRestrict 1 M uInit) n).2
  have hroll := isSESAV1Rollout_sESAV1Seq (ε := 1) (κ := 2) (fun _ ↦ 0) (fun _ ↦ 0)
    (gridRestrict 1 M uInit) hL (by norm_num) hτ
  exact ⟨(decayingMode2D_energy_and_mbp hL zero_le_one).1, τ₀, hτ₀, h₀, hh₀, C, hC, M, instM, τ,
    le_max_left 4 K₀, hτ, half_le_self hτ₀.le, hM_le, hroll,
    fun n hn ↦ herr M τ hτ (half_le_self hτ₀.le) hM_le u s hroll n hn⟩

end JointWitnesses

end Papers.arxiv_2203_06829
