module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.Autocovariance
public import Papers.arxiv_2211_03385.Companion

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Scalar `AR(p)` Companion Dynamics, Closed-Form Autocovariance Memory, and Memory Asymptotics

Scalar triangular-array `AR(p)` recursion, companion state representation, stationary companion
autocovariance, exact spectral-zero memory identity, and asymptotic memory scaling from Sections 1,
2.1, and 3.2 of Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class
of nearly unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `arStateArray`, `arScalarObs`,
  `arStateArray_apply_eq_arScalarObs`,
  `arScalarObs_eq_sum_add_noise`: companion state `Φ_{n, k}`, scalar observations
  `X_{n, k}`, coordinate reconstruction, and scalar `AR(p)` recursion.
* `arAutocov`,
  `exists_frobenius_pow_le_of_realSpectralRadius_lt_one`,
  `summable_norm_varAutocov_arCompanion`,
  `integral_vecMulVec_causalVarProcess_arCompanion`,
  `one_sub_mul_tsum_varAutocov_mul_one_sub_transpose`,
  `tsum_varAutocov_arCompanion`,
  `norm_tsum_varAutocov_arCompanion`,
  `tsum_varAutocov_arCompanion_fin_one`: companion autocovariance `Γ_n(h)`,
  Gelfand geometric bound, Lyapunov-sum identity, exact `AR(p)` memory formula, and `p = 1` case.
* `summable_norm_arAutocov_of_isHypH3`,
  `tendsto_one_sub_realSpectralRadius_sq_smul_tsum_arAutocov`,
  `isTheta_norm_tsum_arAutocov_of_isHypH21_one`,
  `tendsto_tsum_arAutocov_of_isHypH21_neg_one`,
  `isTheta_norm_tsum_arAutocov_of_isHypH21_neg_one`,
  `isTheta_norm_tsum_arAutocov_of_isHypH22`,
  `isTheta_norm_tsum_arAutocov_realSpectralRadius_iff_of_isHypH22`: fixed-`n`
  short memory, `(H₂₁)` matrix limits and `Θ`-rates (`λ₁ = ±1`), and sharp `(H₂₂)` rate.

## Source correspondence

* Section 1 (`\label{Intro_NearlyUnstableAR}`, `\label{Intro_ModVAR}`):
  `arStateArray`, `arScalarObs`,
  `arStateArray_apply_eq_arScalarObs`,
  `arScalarObs_eq_sum_add_noise`.
* Sections 2.1 & 3.2 (`\label{ACV}`, `\label{Prop_Mem}`, `\label{CvgSumP}`, `\label{CvgSumM}`):
  `arAutocov`, `tsum_varAutocov_arCompanion`,
  `tsum_varAutocov_arCompanion_fin_one`,
  `summable_norm_arAutocov_of_isHypH3`,
  `tendsto_one_sub_realSpectralRadius_sq_smul_tsum_arAutocov`,
  `isTheta_norm_tsum_arAutocov_of_isHypH21_one`,
  `tendsto_tsum_arAutocov_of_isHypH21_neg_one`,
  `isTheta_norm_tsum_arAutocov_of_isHypH21_neg_one`,
  `isTheta_norm_tsum_arAutocov_of_isHypH22`.

## Formalization notes

* Under `(H₂₂)` (`λ₁ = 1`, `λ₂ = -1`), `∑_{h ∈ ℤ} Γ_n(h)` is governed solely by the positive
  near-unit root `λ_{n, 1} → 1` via `1 - ∑_i θ_{n, i} = ∏_j (1 - λ_{n, j})`, whereas `ρ(A_n)` can
  be determined by `|λ_{n, 2}|` when `λ_{n, 2} → -1` faster than `λ_{n, 1} → 1` (see
  `Papers.arxiv_2211_03385.Errata`, where `(1 - ρ(A_n))² ‖∑_h Γ_n(h)‖ → 0`). The sharp rate under
  `(H₁)`, `(H₂₂)`, `(H₃)` is `‖1 - λ_{n, 1}‖⁻²` (`isTheta_norm_tsum_arAutocov_of_isHypH22`),
  matching `(1 - ρ(A_n))⁻²` iff `‖1 - λ_{n, 1}‖ =Θ[atTop] (1 - ρ(A_n))`
  (`isTheta_norm_tsum_arAutocov_realSpectralRadius_iff_of_isHypH22`).
-/

public section

open Asymptotics Filter Finset Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2211_03385

/-! ### 1. Scalar `AR(p)` Recursion and Companion State Specialization -/

/-- Companion triangular-array state process `Φ_{n, k}(ω)` for an `AR(p)` model with parameter
sequence `θSeq`, initial state `Φ₀`, and scalar innovations `ε`. -/
def arStateArray {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : Fin p → ℝ :=
  varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω
theorem arStateArray_def {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    arStateArray θSeq Φ₀ ε n k ω =
      varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω := by rfl
@[simp, grind =] theorem arStateArray_zero {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arStateArray θSeq Φ₀ ε n 0 ω = Φ₀ n ω := by rw [arStateArray_def, varStateArray_zero]
@[simp, grind =] theorem arStateArray_succ {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    arStateArray θSeq Φ₀ ε n (k + 1) ω =
      (arCompanion (θSeq n)).mulVec (arStateArray θSeq Φ₀ ε n k ω) +
        arNoiseVec p ε (k + 1) ω := by
  rw [arStateArray_def, varStateArray_succ, ← arStateArray_def]

/-- Scalar triangular-array `AR(p)` observation process `X_{n, k}(ω)` indexed by `k : ℤ`: equal to
`arStateArray θSeq Φ₀ ε n k.toNat ω 0` for `k ≥ 0`, `Φ₀ n ω ⟨(-k).toNat, _⟩` for `-p < k < 0`,
and `0` for `k ≤ -p`. -/
def arScalarObs {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (k : ℤ) (ω : Ω) : ℝ :=
  if 0 ≤ k then arStateArray θSeq Φ₀ ε n k.toNat ω 0
  else if hk : -(p : ℤ) < k ∧ k < 0 then Φ₀ n ω ⟨(-k).toNat, by omega⟩
  else 0
theorem arScalarObs_def {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (k : ℤ) (ω : Ω) :
    arScalarObs θSeq Φ₀ ε n k ω =
      if 0 ≤ k then arStateArray θSeq Φ₀ ε n k.toNat ω 0
      else if hk : -(p : ℤ) < k ∧ k < 0 then Φ₀ n ω ⟨(-k).toNat, by omega⟩
      else 0 := by rfl
@[simp, grind =] theorem arScalarObs_natCast {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    arScalarObs θSeq Φ₀ ε n (k : ℤ) ω = arStateArray θSeq Φ₀ ε n k ω 0 := by
  rw [arScalarObs_def, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]

/-- Evaluation of `arScalarObs` at nonnegative integer times `k ≥ 0`. -/
theorem arScalarObs_of_nonneg {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) {k : ℤ} (hk : 0 ≤ k) (ω : Ω) :
    arScalarObs θSeq Φ₀ ε n k ω = arStateArray θSeq Φ₀ ε n k.toNat ω 0 := by
  rw [arScalarObs_def, ite_eq_left hk]

/-- Evaluation of `arScalarObs` on initial pre-sample lags `-p < k < 0`. -/
theorem arScalarObs_of_neg_of_gt {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) {k : ℤ} (hkp : -(p : ℤ) < k)
    (hk0 : k < 0) (ω : Ω) :
    arScalarObs θSeq Φ₀ ε n k ω = Φ₀ n ω ⟨(-k).toNat, by omega⟩ := by
  rw [arScalarObs_def, ite_eq_right (by omega), dite_eq_left_of_eq_true (eq_true ⟨hkp, hk0⟩)]

/-- Evaluation of `arScalarObs` for `k ≤ -p`. -/
theorem arScalarObs_of_le_neg_natCast {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) {k : ℤ} (hkp : k ≤ -(p : ℤ)) (ω : Ω) :
    arScalarObs θSeq Φ₀ ε n k ω = 0 := by
  have hp : 0 < p := NeZero.pos p
  rw [arScalarObs_def, ite_eq_right (by omega), dite_eq_right_of_eq_false (eq_false (by omega))]

/-- **Companion state coordinate reconstruction**: for all `n k : ℕ`, `ω : Ω`, and `j : Fin p`,
`Φ_{n, k}(ω)(j) = X_{n, k - j}(ω)`. -/
theorem arStateArray_apply_eq_arScalarObs {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n k : ℕ) (ω : Ω) (j : Fin p) :
    arStateArray θSeq Φ₀ ε n k ω j = arScalarObs θSeq Φ₀ ε n ((k : ℤ) - j.val) ω := by
  induction k generalizing j with
  | zero =>
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0; subst hj
      simpa using (arScalarObs_natCast θSeq Φ₀ ε n 0 ω).symm
    · simp only [Nat.cast_zero, zero_sub, arStateArray_zero]
      rw [arScalarObs_of_neg_of_gt θSeq Φ₀ ε n (by omega) (by omega) ω]
      congr 1; apply Fin.ext; simp
  | succ m ih =>
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0; subst hj
      rw [Fin.val_zero, Nat.cast_zero, sub_zero, arScalarObs_natCast]
    · have hj_ne : j ≠ 0 := fun h ↦ hj0 (by simp [h])
      let j' : Fin p := ⟨j.val - 1, by omega⟩
      have hmul : ((arCompanion (θSeq n)).mulVec (arStateArray θSeq Φ₀ ε n m ω)) j =
          arStateArray θSeq Φ₀ ε n m ω j' := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single j']
        · simp [arCompanion_apply, hj0, show j'.val + 1 = j.val by dsimp [j']; omega]
        · intro l _ hl
          simp [arCompanion_apply, hj0,
            show l.val + 1 ≠ j.val from fun h ↦ hl (Fin.ext (by dsimp [j']; omega))]
        · intro h; exact (h (Finset.mem_univ j')).elim
      rw [arStateArray_succ, Pi.add_apply, hmul, arNoiseVec_apply, ite_eq_right hj_ne, add_zero,
        ih j', show (m : ℤ) - (j'.val : ℤ) = ((m + 1 : ℕ) : ℤ) - (j.val : ℤ) by dsimp [j']; omega]

/-- **Scalar triangular-array `AR(p)` equation**: for every row `n : ℕ`, time `k ≥ 1`, and `ω`,
`X_{n, k}(ω) = ∑_{i=0}^{p-1} θ_{n, i} X_{n, k - (i + 1)}(ω) + ε_k(ω)`. -/
theorem arScalarObs_eq_sum_add_noise {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    arScalarObs θSeq Φ₀ ε n (k : ℤ) ω =
      ∑ i : Fin p, θSeq n i * arScalarObs θSeq Φ₀ ε n ((k : ℤ) - (i.val + 1)) ω + ε k ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [arScalarObs_natCast, arStateArray_succ, Pi.add_apply, arNoiseVec_apply, ite_eq_left rfl]
  congr 1; simp only [Matrix.mulVec, dotProduct, arCompanion_apply_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [arStateArray_apply_eq_arScalarObs,
    show (m : ℤ) - (i.val : ℤ) = ((m + 1 : ℕ) : ℤ) - ((i.val : ℤ) + 1) by omega]

/-! ### 2. Gelfand Geometric Bound, Lyapunov Sum, and Exact `AR(p)` Memory Formula -/

/-- Stationary matrix autocovariance `Γ_n(h)` for `arCompanion (θSeq n)` and `σSq`. -/
noncomputable def arAutocov {p : ℕ} [NeZero p] (θSeq : ℕ → Fin p → ℝ) (σSq : ℝ)
    (n : ℕ) (h : ℤ) : Matrix (Fin p) (Fin p) ℝ :=
  varAutocov (arCompanion (θSeq n)) σSq h
theorem arAutocov_def {p : ℕ} [NeZero p] (θSeq : ℕ → Fin p → ℝ) (σSq : ℝ) (n : ℕ) (h : ℤ) :
    arAutocov θSeq σSq n h = varAutocov (arCompanion (θSeq n)) σSq h := by rfl
@[simp, grind =] theorem arAutocov_neg {p : ℕ} [NeZero p] (θSeq : ℕ → Fin p → ℝ) (σSq : ℝ)
    (n : ℕ) (h : ℤ) : arAutocov θSeq σSq n (-h) = (arAutocov θSeq σSq n h)ᵀ := by
  rw [arAutocov_def, arAutocov_def, varAutocov_neg]
@[simp, grind =] theorem arAutocov_natCast {p : ℕ} [NeZero p] (θSeq : ℕ → Fin p → ℝ) (σSq : ℝ)
    (n h : ℕ) : arAutocov θSeq σSq n (h : ℤ) =
      σSq • (arCompanion (θSeq n) ^ h *
        ∑' ℓ : ℕ, arCompanion (θSeq n) ^ ℓ * Matrix.single 0 0 (1 : ℝ) *
          ((arCompanion (θSeq n))ᵀ) ^ ℓ) := by
  rw [arAutocov_def, varAutocov_natCast]

/-- **Gelfand geometric Frobenius-norm bound**: for any real `p × p` matrix `M` (`p ≥ 1`) with
`realSpectralRadius M < 1`, there exist `C > 0` and `r ∈ Set.Ico (0 : ℝ) 1` such that
`‖M ^ k‖ ≤ C * r ^ k` for all `k : ℕ`. -/
theorem exists_frobenius_pow_le_of_realSpectralRadius_lt_one {p : ℕ} [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℝ) (hM : realSpectralRadius M < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k := by
  let A : Matrix (Fin p) (Fin p) ℂ := M.map Complex.ofReal
  let r : ℝ := (realSpectralRadius M + 1) / 2
  have hρ0 : 0 ≤ realSpectralRadius M := realSpectralRadius_nonneg M
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hsr_lt : spectralRadius ℂ A < ENNReal.ofReal r := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt (spectralRadius_map_ofReal_ne_top M),
      ← realSpectralRadius_def]; dsimp [r]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually (gt_mem_nhds hsr_lt))
  let N₁ : ℕ := max N 1
  let C : ℝ := max 1 ((Finset.range N₁).sup' (by simp [N₁]) fun k ↦ ‖M ^ k‖ / r ^ k)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), r, ⟨hr_pos.le, hr_lt⟩, fun k ↦ ?_⟩
  by_cases hk : k < N₁
  · have hsup := Finset.le_sup' (fun m ↦ ‖M ^ m‖ / r ^ m) (Finset.mem_range.mpr hk)
    exact (div_le_iff₀ (pow_pos hr_pos k)).mp (hsup.trans (le_max_right _ _))
  · have hkN : N ≤ k := (le_max_left N 1).trans (not_lt.mp hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans (not_lt.mp hk))
    have hmp : (M ^ k).map Complex.ofReal = A ^ k := (Complex.ofRealHom.mapMatrix).map_pow M k
    have hnorm_map : ‖M ^ k‖ = ‖A ^ k‖ := by
      rw [← Matrix.frobenius_norm_map_eq (M ^ k) Complex.ofReal Complex.norm_real, hmp]
    have hroot_lt : ‖A ^ k‖ ^ (1 / (k : ℝ)) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hN k hkN)
    have hpow_le : ‖A ^ k‖ ≤ r ^ k := by
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot_lt.le hk_pos.le
      rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow
    calc ‖M ^ k‖ = ‖A ^ k‖ := hnorm_map
      _ ≤ 1 * r ^ k := by rwa [one_mul]
      _ ≤ C * r ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le k)

/-- Bi-infinite summability of `‖varAutocov (arCompanion θ) σSq h‖` when `ρ(A(θ)) < 1`. -/
theorem summable_norm_varAutocov_arCompanion {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) (σSq : ℝ) :
    Summable fun h : ℤ ↦ ‖varAutocov (arCompanion θ) σSq h‖ := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ :=
    exists_frobenius_pow_le_of_realSpectralRadius_lt_one (arCompanion θ) hρ
  exact summable_norm_varAutocov (arCompanion θ) σSq hC hr0 hr1 hbound

/-- Bi-infinite summability of `varAutocov (arCompanion θ) σSq` when `ρ(A(θ)) < 1`. -/
theorem summable_varAutocov_arCompanion {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) (σSq : ℝ) :
    Summable fun h : ℤ ↦ varAutocov (arCompanion θ) σSq h :=
  (summable_norm_varAutocov_arCompanion hρ σSq).of_norm

/-- Almost-sure causal companion recursion `Φ_k = A(θ) Φ_{k-1} + E_k` when `ρ(A(θ)) < 1`. -/
theorem causalVarProcess_arCompanion_ae_eq_mulVec_add {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) (εZ : ℤ → Ω → ℝ)
    (hident : ∀ k : ℤ, IdentDistrib (εZ k) (εZ 0) P P) (hmemLp : MemLp (εZ 0) 2 P) (k : ℤ) :
    causalVarProcess (arCompanion θ) εZ k =ᵐ[P]
      fun ω ↦ (arCompanion θ).mulVec (causalVarProcess (arCompanion θ) εZ (k - 1) ω) +
        Pi.single 0 (εZ k ω) := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ :=
    exists_frobenius_pow_le_of_realSpectralRadius_lt_one (arCompanion θ) hρ
  exact causalVarProcess_ae_eq_mulVec_add (arCompanion θ) εZ hident hmemLp hC hr0 hr1
    hbound k

/-- Exact Bochner autocovariance identity `𝔼[Φ_{k+h} Φ_kᵀ] = Γ_θ(h)` when `ρ(A(θ)) < 1`. -/
theorem integral_vecMulVec_causalVarProcess_arCompanion {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) (εZ : ℤ → Ω → ℝ) (σSq : ℝ)
    (hmeas : ∀ k : ℤ, Measurable (εZ k)) (hindep : iIndepFun εZ P)
    (hident : ∀ k : ℤ, IdentDistrib (εZ k) (εZ 0) P P) (hmemLp : MemLp (εZ 0) 2 P)
    (hmean : ∫ ω, εZ 0 ω ∂P = 0) (hvar : ∫ ω, (εZ 0 ω) ^ 2 ∂P = σSq) (k h : ℤ) :
    ∫ ω, Matrix.vecMulVec (causalVarProcess (arCompanion θ) εZ (k + h) ω)
        (causalVarProcess (arCompanion θ) εZ k ω) ∂P =
      varAutocov (arCompanion θ) σSq h := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ :=
    exists_frobenius_pow_le_of_realSpectralRadius_lt_one (arCompanion θ) hρ
  exact integral_vecMulVec_causalVarProcess (arCompanion θ) εZ σSq hmeas hindep hident
    hmemLp hmean hvar hC hr0 hr1 hbound k h

private lemma summable_pow_and_one_sub_mul {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hbound : ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k) :
    Summable (fun k : ℕ ↦ M ^ k) ∧
      (1 - M) * (∑' k : ℕ, M ^ k) = 1 ∧ (∑' k : ℕ, M ^ k) * (1 - M) = 1 := by
  have hs : Summable (fun k : ℕ ↦ M ^ k) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) hbound
  refine ⟨hs, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, ← hs.tsum_mul_left M, hs.tsum_eq_zero_add, pow_zero,
      tsum_congr fun k ↦ pow_succ' M k, add_sub_cancel_right]
  · rw [Matrix.mul_sub, Matrix.mul_one, ← hs.tsum_mul_right M, hs.tsum_eq_zero_add, pow_zero,
      tsum_congr fun k ↦ pow_succ M k, add_sub_cancel_right]

/-- Invertibility of `1 - M` whenever `realSpectralRadius M < 1`. -/
theorem isUnit_one_sub_of_realSpectralRadius_lt_one {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : realSpectralRadius M < 1) :
    IsUnit (1 - M) := by
  obtain ⟨_, _, r, ⟨hr0, hr1⟩, hbound⟩ := exists_frobenius_pow_le_of_realSpectralRadius_lt_one M hM
  obtain ⟨_, hleft, hright⟩ := summable_pow_and_one_sub_mul M hr0 hr1 hbound
  exact ⟨⟨1 - M, ∑' k : ℕ, M ^ k, hleft, hright⟩, rfl⟩

/-- Invertibility of `1 - arCompanion θ` whenever `ρ(A(θ)) < 1`. -/
theorem isUnit_one_sub_arCompanion {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) :
    IsUnit (1 - arCompanion θ) :=
  isUnit_one_sub_of_realSpectralRadius_lt_one hρ

/-- Non-vanishing of `1 - ∑ i, θ i` whenever `realSpectralRadius (arCompanion θ) < 1`.
-/
theorem one_sub_sum_ne_zero_of_realSpectralRadius_lt_one {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) :
    1 - ∑ i : Fin p, θ i ≠ 0 := by
  have hrev := (realSpectralRadius_arCompanion_lt_one_iff θ).mp hρ 1 (by simp)
  intro hzero; apply hrev; rw [arRevPoly_def]; simp only [one_pow, mul_one]
  exact_mod_cast hzero

private lemma one_sub_arCompanion_mulVec_ones {p : ℕ} [NeZero p] (θ : Fin p → ℝ) :
    (1 - arCompanion θ).mulVec (fun _ : Fin p ↦ (1 : ℝ)) =
      Pi.single 0 (1 - ∑ i : Fin p, θ i) := by
  ext i; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  by_cases hi0 : i = 0
  · subst hi0; simp [Matrix.mulVec, dotProduct]
  · have hival : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    let j' : Fin p := ⟨i.val - 1, by omega⟩
    have hrow : (arCompanion θ).mulVec (fun _ : Fin p ↦ (1 : ℝ)) i = 1 := by
      simp only [Matrix.mulVec, dotProduct, mul_one]; rw [Finset.sum_eq_single j']
      · simp [arCompanion_apply, hival, show j'.val + 1 = i.val by dsimp [j']; omega]
      · intro l _ hl
        simp [arCompanion_apply, hival,
          show l.val + 1 ≠ i.val from fun h ↦ hl (Fin.ext (by dsimp [j']; omega))]
      · intro h; exact (h (Finset.mem_univ j')).elim
    rw [hrow, sub_self, Pi.single_eq_of_ne hi0]

/-- Action of `1 - arCompanion θ` on `(fun _ ↦ (1 - ∑ i, θ i)⁻¹)` when `1 - ∑ i, θ i ≠ 0`.
-/
theorem one_sub_arCompanion_mulVec_const_inv {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hne : 1 - ∑ i : Fin p, θ i ≠ 0) :
    (1 - arCompanion θ).mulVec (fun _ : Fin p ↦ (1 - ∑ i : Fin p, θ i)⁻¹) =
      Pi.single 0 1 := by
  rw [show (fun _ : Fin p ↦ (1 - ∑ i : Fin p, θ i)⁻¹) =
      (1 - ∑ i : Fin p, θ i)⁻¹ • (fun _ : Fin p ↦ (1 : ℝ)) by ext; simp,
    Matrix.mulVec_smul, one_sub_arCompanion_mulVec_ones]
  ext i; by_cases hi : i = 0
  · subst hi; simp [inv_mul_cancel₀ hne]
  · simp [Pi.single_eq_of_ne hi]

/-- **Exact Lyapunov-sum identity**: for any `M : Matrix (Fin p) (Fin p) ℝ` (`p ≥ 1`) with
`realSpectralRadius M < 1`,
`(1 - M) * (∑' h : ℤ, varAutocov M σSq h) * (1 - Mᵀ) = σSq • Matrix.single 0 0 1`. -/
theorem one_sub_mul_tsum_varAutocov_mul_one_sub_transpose {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : realSpectralRadius M < 1) (σSq : ℝ) :
    (1 - M) * (∑' h : ℤ, varAutocov M σSq h) * (1 - Mᵀ) = σSq • Matrix.single 0 0 1 := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ := exists_frobenius_pow_le_of_realSpectralRadius_lt_one M hM
  obtain ⟨hsM, hleft, -⟩ := summable_pow_and_one_sub_mul M hr0 hr1 hbound
  let P_M : Matrix (Fin p) (Fin p) ℝ := ∑' m : ℕ, M ^ m
  let Γ₀ : Matrix (Fin p) (Fin p) ℝ := varAutocov M σSq 0
  have hΓ₀_symm : Γ₀ᵀ = Γ₀ := by simpa [Γ₀] using (varAutocov_neg M σSq 0).symm
  have hnat_eq (m : ℕ) : varAutocov M σSq (m : ℤ) = M ^ m * Γ₀ := by
    dsimp [Γ₀]; rw [varAutocov_natCast, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, varAutocov_natCast,
      pow_zero, Matrix.one_mul, Matrix.mul_smul]
  have hneg_eq (m : ℕ) : varAutocov M σSq (-(m + 1 : ℤ)) = (Γ₀ * Mᵀ) * (Mᵀ) ^ m := by
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, varAutocov_neg,
      hnat_eq (m + 1), Matrix.transpose_mul, hΓ₀_symm, Matrix.transpose_pow, pow_succ',
      ← Matrix.mul_assoc]
  have hs_int : Summable (fun h : ℤ ↦ varAutocov M σSq h) :=
    (summable_norm_varAutocov M σSq hC hr0 hr1 hbound).of_norm
  have hs_nat : Summable (fun m : ℕ ↦ varAutocov M σSq (m : ℤ)) :=
    hs_int.comp_injective Nat.cast_injective
  have hs_neg : Summable (fun m : ℕ ↦ varAutocov M σSq (-(m + 1 : ℤ))) :=
    hs_int.comp_injective fun _ _ hab ↦ by omega
  have hs_MT : Summable (fun m : ℕ ↦ (Mᵀ) ^ m) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) fun m ↦ by
      rw [← Matrix.transpose_pow, Matrix.frobenius_norm_transpose]; exact hbound m
  have hPM_T : P_Mᵀ = ∑' m : ℕ, (Mᵀ) ^ m := by
    dsimp [P_M]; rw [Matrix.transpose_tsum]; exact tsum_congr fun m ↦ Matrix.transpose_pow M m
  have hright_T : P_Mᵀ * (1 - Mᵀ) = 1 := by
    have ht := congrArg Matrix.transpose hleft
    rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] at ht
  rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg,
    show (∑' m : ℕ, varAutocov M σSq (m : ℤ)) = P_M * Γ₀ by
      simp_rw [hnat_eq]; exact hsM.tsum_mul_right Γ₀,
    show (∑' m : ℕ, varAutocov M σSq (-(m + 1 : ℤ))) = Γ₀ * Mᵀ * P_Mᵀ by
      simp_rw [hneg_eq]; rw [hs_MT.tsum_mul_left (Γ₀ * Mᵀ), hPM_T]]
  calc (1 - M) * (P_M * Γ₀ + Γ₀ * Mᵀ * P_Mᵀ) * (1 - Mᵀ)
      = ((1 - M) * P_M) * Γ₀ * (1 - Mᵀ) + (1 - M) * Γ₀ * Mᵀ * (P_Mᵀ * (1 - Mᵀ)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 * Γ₀ * (1 - Mᵀ) + (1 - M) * Γ₀ * Mᵀ * 1 := by
          rw [show (1 - M) * P_M = 1 from hleft, hright_T]
    _ = Γ₀ - M * Γ₀ * Mᵀ := by
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]; abel
    _ = σSq • Matrix.single 0 0 1 := varAutocov_zero_sub_mul_transpose M σSq hr0 hr1 hbound

private lemma frobenius_norm_ones (p : ℕ) :
    ‖Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ))‖ = (p : ℝ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Matrix.of_apply, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← sq, Real.sqrt_sq (Nat.cast_nonneg p)]

private lemma mul_vecMulVec_mul_transpose {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin p → ℝ) :
    B * Matrix.vecMulVec u u * Bᵀ = Matrix.vecMulVec (B.mulVec u) (B.mulVec u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact closed-form `AR(p)` memory identity**: whenever `ρ(A(θ)) < 1`, every entry of
`∑' h : ℤ, varAutocov (arCompanion θ) σSq h` equals `σSq / (1 - ∑ i, θ i) ^ 2`. -/
theorem tsum_varAutocov_arCompanion {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) (σSq : ℝ) :
    ∑' h : ℤ, varAutocov (arCompanion θ) σSq h =
      (σSq / (1 - ∑ i : Fin p, θ i) ^ 2) • Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ)) := by
  let A := arCompanion θ
  obtain ⟨_, _, r, ⟨hr0, hr1⟩, hbound⟩ := exists_frobenius_pow_le_of_realSpectralRadius_lt_one A hρ
  obtain ⟨_, _, hright⟩ := summable_pow_and_one_sub_mul A hr0 hr1 hbound
  let P_A : Matrix (Fin p) (Fin p) ℝ := ∑' k : ℕ, A ^ k
  have hright_T : (1 - Aᵀ) * P_Aᵀ = 1 := by
    have ht := congrArg Matrix.transpose hright
    rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] at ht
  have hne := one_sub_sum_ne_zero_of_realSpectralRadius_lt_one hρ
  let u : Fin p → ℝ := fun _ ↦ (1 - ∑ i : Fin p, θ i)⁻¹
  let R : Matrix (Fin p) (Fin p) ℝ :=
    (σSq / (1 - ∑ i : Fin p, θ i) ^ 2) • Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ))
  have hR_eq : R = σSq • Matrix.vecMulVec u u := by
    ext i j; simp only [R, u, Matrix.smul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_one]; rw [div_eq_mul_inv, ← inv_pow]; ring
  have hconj_R : (1 - A) * R * (1 - Aᵀ) = σSq • Matrix.single 0 0 1 := by
    have htr : (1 - Aᵀ) = (1 - A)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
    have hsingle : Matrix.vecMulVec (Pi.single (M := fun _ : Fin p ↦ ℝ) 0 1)
        (Pi.single (M := fun _ : Fin p ↦ ℝ) 0 1) = Matrix.single 0 0 (1 : ℝ) := by
      ext i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [Matrix.vecMulVec_apply, hi, hj, Ne.symm]
    rw [hR_eq, Matrix.mul_smul, Matrix.smul_mul, htr, mul_vecMulVec_mul_transpose (1 - A) u]
    dsimp [A, u]; rw [one_sub_arCompanion_mulVec_const_inv hne, hsingle]
  have heq_conj : (1 - A) * (∑' h : ℤ, varAutocov A σSq h) * (1 - Aᵀ) = (1 - A) * R * (1 - Aᵀ) :=
    (one_sub_mul_tsum_varAutocov_mul_one_sub_transpose hρ σSq).trans hconj_R.symm
  have hcancel := congrArg (fun X ↦ P_A * X * P_Aᵀ) heq_conj
  have hsimp (X : Matrix (Fin p) (Fin p) ℝ) : P_A * ((1 - A) * X * (1 - Aᵀ)) * P_Aᵀ = X := by
    calc P_A * ((1 - A) * X * (1 - Aᵀ)) * P_Aᵀ
        = (P_A * (1 - A)) * X * ((1 - Aᵀ) * P_Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [show P_A * (1 - A) = 1 from hright, hright_T]
      _ = X := by simp
  rwa [hsimp, hsimp] at hcancel

/-- Frobenius norm of `∑' h : ℤ, varAutocov (arCompanion θ) σSq h` when `ρ(A(θ)) < 1`. -/
theorem norm_tsum_varAutocov_arCompanion {p : ℕ} [NeZero p] {θ : Fin p → ℝ}
    (hρ : realSpectralRadius (arCompanion θ) < 1) (σSq : ℝ) :
    ‖∑' h : ℤ, varAutocov (arCompanion θ) σSq h‖ =
      (p : ℝ) * |σSq| / (1 - ∑ i : Fin p, θ i) ^ 2 := by
  have hpos := sq_pos_of_ne_zero (one_sub_sum_ne_zero_of_realSpectralRadius_lt_one hρ)
  rw [tsum_varAutocov_arCompanion hρ σSq, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hpos, frobenius_norm_ones]; ring

/-- Univariate (`p = 1`) stationary autocovariance sum `∑_{h ∈ ℤ} γ(h) = σ² / (1 - θ₀)²` for
`|θ 0| < 1`. -/
theorem tsum_varAutocov_arCompanion_fin_one {θ : Fin 1 → ℝ} (hθ : |θ 0| < 1) (σSq : ℝ) :
    ∑' h : ℤ, varAutocov (arCompanion θ) σSq h 0 0 = σSq / (1 - θ 0) ^ 2 := by
  have hρ : realSpectralRadius (arCompanion θ) < 1 := by
    rw [realSpectralRadius_lt_iff_forall_isRoot_charpoly zero_lt_one]; intro z hz
    rw [Polynomial.IsRoot.def, charpoly_map_ofReal_arCompanion, Fin.sum_univ_one] at hz
    simp only [Fin.val_zero, Nat.sub_self, pow_one, pow_zero, mul_one, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hz
    rwa [hz, Complex.norm_real, Real.norm_eq_abs]
  let ev00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply 0).comp (continuous_apply 0) }
  refine (ev00.hasSum (summable_varAutocov_arCompanion hρ σSq).hasSum).tsum_eq.trans ?_
  change (∑' h : ℤ, varAutocov (arCompanion θ) σSq h) 0 0 = σSq / (1 - θ 0) ^ 2
  rw [tsum_varAutocov_arCompanion hρ σSq]; simp

/-! ### 3. Fixed-`n` Short Memory, Asymptotic Memory Regimes, and Sharp `(H₂₂)` Rate -/

private lemma ofReal_one_sub_sum_eq_prod_of_charpoly {p : ℕ} {θ : Fin p → ℝ} {μ : Fin p → ℂ}
    (hchar : ((arCompanion θ).map Complex.ofReal).charpoly =
      ∏ j : Fin p, (Polynomial.X - Polynomial.C (μ j))) :
    ((1 - ∑ i : Fin p, θ i : ℝ) : ℂ) = ∏ j : Fin p, (1 - μ j) := by
  have hev : ((1 - ∑ i : Fin p, θ i : ℝ) : ℂ) =
      ((arCompanion θ).map Complex.ofReal).charpoly.eval 1 := by
    rw [charpoly_map_ofReal_arCompanion]
    simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, one_pow, mul_one]
    push_cast; rfl
  rw [hev, hchar, eval_prod]; simp

/-- Under `IsHypH3 θSeq c v`, `∑_{h ∈ ℤ} ‖arAutocov θSeq σSq n h‖` is summable for `n ≥ 1`.
-/
theorem summable_norm_arAutocov_of_isHypH3 {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {c : ℝ} {v : ℕ → ℝ} (hH3 : IsHypH3 θSeq c v) (σSq : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun h : ℤ ↦ ‖arAutocov θSeq σSq n h‖ := by
  simp_rw [arAutocov_def]
  exact summable_norm_varAutocov_arCompanion ((isHypH3_iff.mp hH3).2.1 n hn) σSq

/-- Under `IsHypH3 θSeq c v`, `arAutocov θSeq σSq n` is summable over `ℤ` for all `n ≥ 1`.
-/
theorem summable_arAutocov_of_isHypH3 {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {c : ℝ} {v : ℕ → ℝ} (hH3 : IsHypH3 θSeq c v) (σSq : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun h : ℤ ↦ arAutocov θSeq σSq n h :=
  (summable_norm_arAutocov_of_isHypH3 hH3 σSq hn).of_norm

/-- Positivity of the top-left entry `σSq * ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2` of the
renormalized long-memory limit matrix under `(H₁)`, `(H₂₁)`, and `σSq > 0`. -/
theorem mul_re_arEigenMatrix_inv_zero_zero_sq_pos {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hσ : 0 < σSq) :
    0 < (((σSq * ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2) •
      Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) 0 0) := by
  obtain ⟨_, _, hinj, hroot, _, _⟩ := isHypH1_iff.mp hH1
  obtain ⟨h0, hsub⟩ := isHypH21_iff.mp hH21
  have hpi := re_arEigenMatrix_inv_zero_zero_pos hinj hH1.lam_ne_zero hroot h0 hsub
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  exact mul_pos hσ (sq_pos_of_pos hpi)

/-- **Renormalized long-memory matrix convergence (`λ₁ = 1`)**: under `(H₁)`, `(H₂₁)` with
`lam 0 = 1`, and `(H₃)`, `(1 - ρ(A_n))² ∑_{h ∈ ℤ} Γ_n(h) → (σSq * π₁₁²) • 𝟏_{p × p}`. -/
theorem tendsto_one_sub_realSpectralRadius_sq_smul_tsum_arAutocov {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (h0 : lam 0 = 1)
    (hH3 : IsHypH3 θSeq c v) (σSq : ℝ) :
    Tendsto (fun n ↦
        (1 - realSpectralRadius (arCompanion (θSeq n))) ^ 2 •
          ∑' h : ℤ, arAutocov θSeq σSq n h)
      atTop (𝓝 ((σSq * ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2) •
        Matrix.of fun _ _ : Fin p ↦ (1 : ℝ))) := by
  classical
  obtain ⟨_, _, hinj, hroot, _, _⟩ := isHypH1_iff.mp hH1
  obtain ⟨h0_or, hsub⟩ := isHypH21_iff.mp hH21
  have hH3_lt := (isHypH3_iff.mp hH3).2.1
  obtain ⟨n₁, hn₁, _, _, _, _, hdiag⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  obtain ⟨n₂, _, hbranch21⟩ := exists_arEigenBranch_of_isHypH21 hH1 hH21 hH3
  let π00 : ℝ := ((arEigenMatrix lam)⁻¹ 0 0).re
  have him_pi : ((arEigenMatrix lam)⁻¹ 0 0).im = 0 :=
    im_arEigenMatrix_inv_zero_eq_zero hinj hH1.lam_ne_zero hroot (by simp [h0]) 0
  have hre_pi_pos : 0 < π00 :=
    re_arEigenMatrix_inv_zero_zero_pos hinj hH1.lam_ne_zero hroot h0_or hsub
  have hpi_inv_prod : (∏ j ∈ Finset.univ.erase (0 : Fin p), (1 - lam j)) = ((π00⁻¹ : ℝ) : ℂ) := by
    have hpi_coe : (arEigenMatrix lam)⁻¹ 0 0 = (π00 : ℂ) :=
      Complex.ext rfl (by simpa using him_pi)
    have hcard : (Finset.univ.erase (0 : Fin p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    have hprod_neg : (∏ j ∈ Finset.univ.erase (0 : Fin p), (lam j - 1)) =
        (-1 : ℂ) ^ (p - 1) * ∏ j ∈ Finset.univ.erase (0 : Fin p), (1 - lam j) := by
      rw [← hcard, ← Finset.prod_const (-1 : ℂ), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hformula := arEigenMatrix_inv_apply_zero hinj hH1.lam_ne_zero 0
    rw [h0, hprod_neg, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num)),
      one_div] at hformula
    rw [Complex.ofReal_inv, ← hpi_coe, hformula, inv_inv]
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (arCompanion (θSeq n))
  have hprod_tendsto : Tendsto (fun n ↦ ∏ j ∈ Finset.univ.erase (0 : Fin p),
      (1 - arEigenBranch θSeq lam n j)) atTop (𝓝 ((π00⁻¹ : ℝ) : ℂ)) := by
    rw [← hpi_inv_prod]
    exact tendsto_finsetProd _ fun j _ ↦
      tendsto_const_nhds.sub (tendsto_arEigenBranch hH1 j)
  have hre_tendsto : Tendsto (fun n ↦ (∏ j ∈ Finset.univ.erase (0 : Fin p),
      (1 - arEigenBranch θSeq lam n j)).re) atTop (𝓝 (π00⁻¹)) := by
    have ht := (Complex.continuous_re.tendsto ((π00⁻¹ : ℝ) : ℂ)).comp hprod_tendsto
    rw [Complex.ofReal_re] at ht; exact ht.congr fun _ ↦ rfl
  have hratio_ev : (fun n ↦ (1 - ∑ i : Fin p, θSeq n i) / (1 - ρ n)) =ᶠ[atTop]
      fun n ↦ (∏ j ∈ Finset.univ.erase (0 : Fin p),
        (1 - arEigenBranch θSeq lam n j)).re := by
    filter_upwards [eventually_gt_atTop (max n₁ n₂)] with n hn
    have h1_sub_real_ne : 1 - ρ n ≠ 0 :=
      (sub_pos.mpr (hH3_lt n (hn₁.trans ((le_max_left n₁ n₂).trans hn.le)))).ne'
    have h1_sub_ne : ((1 - ρ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1_sub_real_ne
    have hprod_eq := ofReal_one_sub_sum_eq_prod_of_charpoly
      (hdiag n ((le_max_left n₁ n₂).trans_lt hn)).2.2.1
    have h1ρ : (1 : ℂ) - (realSpectralRadius (arCompanion (θSeq n)) : ℂ) =
        ((1 - ρ n : ℝ) : ℂ) := by dsimp [ρ]; push_cast; rfl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0),
      (hbranch21 n ((le_max_right n₁ n₂).trans_lt hn)).1, h0, one_mul, h1ρ] at hprod_eq
    have hdiv_c : (((1 - ∑ i : Fin p, θSeq n i) / (1 - ρ n) : ℝ) : ℂ) =
        ∏ j ∈ Finset.univ.erase (0 : Fin p), (1 - arEigenBranch θSeq lam n j) :=
      mul_left_cancel₀ h1_sub_ne (by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h1_sub_real_ne, hprod_eq])
    have hre_eq := congrArg Complex.re hdiv_c; rwa [Complex.ofReal_re] at hre_eq
  have hscalar_tendsto : Tendsto (fun n ↦ σSq / ((1 - ∑ i : Fin p, θSeq n i) / (1 - ρ n)) ^ 2)
      atTop (𝓝 (σSq * π00 ^ 2)) := by
    have hlim := (tendsto_const_nhds (x := σSq)).div
      ((hre_tendsto.congr' hratio_ev.symm).pow 2) (pow_ne_zero 2 (inv_ne_zero hre_pi_pos.ne'))
    rwa [inv_pow, div_inv_eq_mul] at hlim
  refine (((continuous_id'.smul continuous_const).tendsto _).comp hscalar_tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hρ_lt : ρ n < 1 := hH3_lt n hn
  have h1_sub_ne : 1 - ρ n ≠ 0 := (sub_pos.mpr hρ_lt).ne'
  simp_rw [arAutocov_def]; rw [tsum_varAutocov_arCompanion hρ_lt σSq, smul_smul]
  refine congrArg (fun x : ℝ ↦ x • Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) ?_
  dsimp [ρ] at h1_sub_ne ⊢; rw [div_pow]; field_simp

/-- **Exact `Θ((1 - ρ(A_n))⁻²)` memory rate under `(H₂₁)` with `λ₁ = 1`**: under `(H₁)`, `(H₂₁)`
with `lam 0 = 1`, `(H₃)`, and `σSq > 0`,
`(fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖) =Θ[atTop] (fun n ↦ (1 - ρ(A_n)) ^ (-2 : ℤ))`. -/
theorem isTheta_norm_tsum_arAutocov_of_isHypH21_one {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (h0 : lam 0 = 1)
    (hH3 : IsHypH3 θSeq c v) (hσ : 0 < σSq) :
    (fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖) =Θ[atTop]
      (fun n ↦ (1 - realSpectralRadius (arCompanion (θSeq n))) ^ (-2 : ℤ)) := by
  have ht := (tendsto_one_sub_realSpectralRadius_sq_smul_tsum_arAutocov hH1 hH21 h0 hH3 σSq).norm
  let M_lim := (σSq * ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2) •
    Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ))
  have hpos_lim : ‖M_lim‖ ≠ 0 := fun hzero ↦ by
    have h00_pos : 0 < M_lim 0 0 := mul_re_arEigenMatrix_inv_zero_zero_sq_pos hH1 hH21 hσ
    have hle := Matrix.norm_apply_le_frobenius_norm M_lim 0 0
    rw [hzero, Real.norm_eq_abs] at hle; linarith [le_abs_self (M_lim 0 0)]
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (arCompanion (θSeq n))
  have hdiv_tendsto : Tendsto (fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖ / (1 - ρ n) ^ (-2 : ℤ))
      atTop (𝓝 ‖M_lim‖) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1_pos : 0 < 1 - ρ n := sub_pos.mpr ((isHypH3_iff.mp hH3).2.1 n hn)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos h1_pos), _root_.zpow_neg,
      zpow_ofNat, div_inv_eq_mul, mul_comm]
  exact (isTheta_of_div_tendsto_nhds_ne_zero hdiv_tendsto hpos_lim).symm

/-- Non-vanishing of `1 - ∑ i, θ i` under `(H₁)` and `(H₂₁)` with `lam 0 = -1`. -/
theorem one_sub_sum_ne_zero_of_isHypH21_neg_one {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (h0 : lam 0 = -1) :
    1 - ∑ i : Fin p, θ i ≠ 0 := by
  obtain ⟨_, hsub⟩ := isHypH21_iff.mp hH21
  intro hzero
  have hprod := ofReal_one_sub_sum_eq_prod_of_charpoly hH1.charpoly_eq_prod
  rw [hzero, Complex.ofReal_zero, eq_comm, Finset.prod_eq_zero_iff] at hprod
  obtain ⟨j, -, hj⟩ := hprod
  have h1 : lam j = 1 := (sub_eq_zero.mp hj).symm
  by_cases hj0 : j = 0
  · subst hj0; rw [h0] at h1; norm_num at h1
  · have hlt := hsub j hj0; rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- **Short-memory matrix convergence (`λ₁ = -1`)**: under `(H₁)`, `(H₂₁)` with `lam 0 = -1`, and
`(H₃)`, `∑_{h ∈ ℤ} Γ_n(h) → (σSq / (1 - ∑ i, θ i) ^ 2) • 𝟏_{p × p}`. -/
theorem tendsto_tsum_arAutocov_of_isHypH21_neg_one {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (h0 : lam 0 = -1)
    (hH3 : IsHypH3 θSeq c v) (σSq : ℝ) :
    Tendsto (fun n ↦ ∑' h : ℤ, arAutocov θSeq σSq n h)
      atTop (𝓝 ((σSq / (1 - ∑ i : Fin p, θ i) ^ 2) •
        Matrix.of fun _ _ : Fin p ↦ (1 : ℝ))) := by
  have hne := one_sub_sum_ne_zero_of_isHypH21_neg_one hH1 hH21 h0
  have hsum_t : Tendsto (fun n ↦ 1 - ∑ i : Fin p, θSeq n i) atTop (𝓝 (1 - ∑ i : Fin p, θ i)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_finsetSum _ fun i _ ↦
      (tendsto_pi_nhds.mp hH1.tendsto_θSeq) i)
  have hscalar_t := (tendsto_const_nhds (x := σSq)).div (hsum_t.pow 2) (pow_ne_zero 2 hne)
  refine (((continuous_id'.smul continuous_const).tendsto _).comp hscalar_t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp_rw [arAutocov_def]
  exact (tsum_varAutocov_arCompanion ((isHypH3_iff.mp hH3).2.1 n hn) σSq).symm

/-- Non-vanishing of the short-memory limit matrix `(σSq / (1 - ∑ i, θ i) ^ 2) • 𝟏_{p × p}` under
`(H₁)`, `(H₂₁)` with `lam 0 = -1`, and `σSq > 0`. -/
theorem limit_tsum_arAutocov_ne_zero_of_isHypH21_neg_one {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (h0 : lam 0 = -1)
    (hσ : 0 < σSq) :
    ((σSq / (1 - ∑ i : Fin p, θ i) ^ 2) • Matrix.of fun _ _ : Fin p ↦ (1 : ℝ)) ≠ 0 := by
  have hne := one_sub_sum_ne_zero_of_isHypH21_neg_one hH1 hH21 h0
  intro hzero; have h00 := congrArg (fun M ↦ M 0 0) hzero
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul, mul_one] at h00
  exact (div_pos hσ (sq_pos_of_ne_zero hne)).ne' h00

/-- **Exact `Θ(1)` memory rate under `(H₂₁)` with `λ₁ = -1`**: under `(H₁)`, `(H₂₁)` with
`lam 0 = -1`, `(H₃)`, and `σSq > 0`,
`(fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ))`. -/
theorem isTheta_norm_tsum_arAutocov_of_isHypH21_neg_one {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (h0 : lam 0 = -1)
    (hH3 : IsHypH3 θSeq c v) (hσ : 0 < σSq) :
    (fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have ht := (tendsto_tsum_arAutocov_of_isHypH21_neg_one hH1 hH21 h0 hH3 σSq).norm
  have hlim_ne :
      ‖(σSq / (1 - ∑ i : Fin p, θ i) ^ 2) • Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (limit_tsum_arAutocov_ne_zero_of_isHypH21_neg_one hH1 hH21 h0 hσ)
  have hdiv : Tendsto (fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖ / (1 : ℝ)) atTop
      (𝓝 ‖(σSq / (1 - ∑ i : Fin p, θ i) ^ 2) • Matrix.of (fun _ _ : Fin p ↦ (1 : ℝ))‖) := by
    simpa using ht
  exact (isTheta_of_div_tendsto_nhds_ne_zero hdiv hlim_ne).symm

/-- **Sharp `(H₂₂)` memory rate**: under `(H₁)`, `(H₂₂)`, `(H₃)`, and `σSq > 0`,
`‖∑_{h ∈ ℤ} Γ_n(h)‖ =Θ[atTop] ‖1 - arEigenBranch θSeq lam n 0‖ ^ (-2 : ℤ)`. -/
theorem isTheta_norm_tsum_arAutocov_of_isHypH22 {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH22 : IsHypH22 lam)
    (hH3 : IsHypH3 θSeq c v) (hσ : 0 < σSq) :
    (fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖) =Θ[atTop]
      (fun n ↦ ‖1 - arEigenBranch θSeq lam n 0‖ ^ (-2 : ℤ)) := by
  classical
  obtain ⟨hp2, _, hlam1, hsub2⟩ := isHypH22_iff.mp hH22
  obtain ⟨n₁, hn₁, _, _, _, _, hdiag⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  let L : ℝ := ∏ j ∈ Finset.univ.erase (0 : Fin p), ‖1 - lam j‖
  have hL_pos : 0 < L := by
    refine Finset.prod_pos fun j hj ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦ ?_)
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    by_cases hj1 : j.val = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hlam1] at h1; norm_num at h1
    · have hj2 : 2 ≤ j.val := by have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
      have hlt := hsub2 j hj2; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hprod_t : Tendsto (fun n ↦ ∏ j ∈ Finset.univ.erase (0 : Fin p),
      ‖1 - arEigenBranch θSeq lam n j‖) atTop (𝓝 L) :=
    tendsto_finsetProd _ fun j _ ↦
      (tendsto_const_nhds.sub (tendsto_arEigenBranch hH1 j)).norm
  have hlim_pos : 0 < (p : ℝ) * σSq / L ^ 2 :=
    div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos p)) hσ) (sq_pos_of_pos hL_pos)
  have hdiv_t : Tendsto (fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖ /
      ‖1 - arEigenBranch θSeq lam n 0‖ ^ (-2 : ℤ)) atTop (𝓝 ((p : ℝ) * σSq / L ^ 2)) := by
    refine ((tendsto_const_nhds (x := (p : ℝ) * σSq)).div
      (hprod_t.pow 2) (pow_ne_zero 2 hL_pos.ne')).congr' ?_
    filter_upwards [eventually_gt_atTop n₁] with n hn
    have hρ_lt := (isHypH3_iff.mp hH3).2.1 n (hn₁.trans hn.le)
    obtain ⟨_, hbounds, hchar, _, _, _, _, _⟩ := hdiag n hn
    have hnorm0_ne : ‖1 - arEigenBranch θSeq lam n 0‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h1 ↦
        (lt_irrefl (1 : ℝ)) (by have h := (hbounds 0).2; rwa [← h1, norm_one] at h))
    have hprod_norm : |1 - ∑ i : Fin p, θSeq n i| =
        ‖1 - arEigenBranch θSeq lam n 0‖ *
          ∏ j ∈ Finset.univ.erase (0 : Fin p), ‖1 - arEigenBranch θSeq lam n j‖ := by
      have hc := congrArg norm (ofReal_one_sub_sum_eq_prod_of_charpoly hchar)
      rwa [Complex.norm_real, Real.norm_eq_abs, norm_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)] at hc
    have hsq_eq : (1 - ∑ i : Fin p, θSeq n i) ^ 2 =
        ‖1 - arEigenBranch θSeq lam n 0‖ ^ 2 *
          (∏ j ∈ Finset.univ.erase (0 : Fin p), ‖1 - arEigenBranch θSeq lam n j‖) ^ 2 := by
      rw [← sq_abs (1 - ∑ i : Fin p, θSeq n i), hprod_norm, mul_pow]
    dsimp only [Pi.div_apply]; simp_rw [arAutocov_def]
    rw [norm_tsum_varAutocov_arCompanion hρ_lt σSq, abs_of_pos hσ, _root_.zpow_neg, zpow_ofNat,
      div_inv_eq_mul, hsq_eq, div_mul_eq_mul_div,
      mul_comm (‖1 - arEigenBranch θSeq lam n 0‖ ^ 2),
      mul_div_mul_right _ _ (pow_ne_zero 2 hnorm0_ne)]
  exact (isTheta_of_div_tendsto_nhds_ne_zero hdiv_t hlim_pos.ne').symm

private lemma isBigO_of_sq_nonneg {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n) (hsq : (fun n ↦ a n ^ 2) =O[atTop] (fun n ↦ b n ^ 2)) :
    a =O[atTop] b := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hsq
  refine IsBigO.of_bound (Real.sqrt C) ?_
  filter_upwards [ha, hb, hC] with n han hbn hn
  rw [Real.norm_of_nonneg (sq_nonneg (a n)), Real.norm_of_nonneg (sq_nonneg (b n)),
    show C * b n ^ 2 = (Real.sqrt C * b n) ^ 2 by rw [mul_pow, Real.sq_sqrt hC_pos.le]] at hn
  rw [Real.norm_of_nonneg han, Real.norm_of_nonneg hbn]
  exact le_of_sq_le_sq hn (mul_nonneg (Real.sqrt_nonneg C) hbn)

/-- **Necessary and sufficient criterion for `(1 - ρ(A_n))⁻²` memory scaling under `(H₂₂)`**:
under `(H₁)`, `(H₂₂)`, `(H₃)`, and `σSq > 0`, `‖∑_{h ∈ ℤ} Γ_n(h)‖ =Θ[atTop] (1 - ρ(A_n))⁻²` holds
if and only if `‖1 - arEigenBranch θSeq lam n 0‖ =Θ[atTop] (1 - ρ(A_n))`. -/
theorem isTheta_norm_tsum_arAutocov_realSpectralRadius_iff_of_isHypH22 {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH22 : IsHypH22 lam)
    (hH3 : IsHypH3 θSeq c v) (hσ : 0 < σSq) :
    ((fun n ↦ ‖∑' h : ℤ, arAutocov θSeq σSq n h‖) =Θ[atTop]
        (fun n ↦ (1 - realSpectralRadius (arCompanion (θSeq n))) ^ (-2 : ℤ))) ↔
      ((fun n ↦ ‖1 - arEigenBranch θSeq lam n 0‖) =Θ[atTop]
        (fun n ↦ 1 - realSpectralRadius (arCompanion (θSeq n)))) := by
  rw [(isTheta_norm_tsum_arAutocov_of_isHypH22 hH1 hH22 hH3 hσ).isTheta_congr_left]
  refine ⟨fun h ↦ ?_, fun h ↦ h.zpow (-2)⟩
  have heq_l : (fun n ↦ ‖1 - arEigenBranch θSeq lam n 0‖ ^ 2) =ᶠ[atTop]
      fun n ↦ (‖1 - arEigenBranch θSeq lam n 0‖ ^ (-2 : ℤ))⁻¹ :=
    Eventually.of_forall fun _ ↦ by dsimp only; rw [_root_.zpow_neg, zpow_ofNat, inv_inv]
  have heq_r : (fun n ↦ ((1 - realSpectralRadius
      (arCompanion (θSeq n))) ^ (-2 : ℤ))⁻¹) =ᶠ[atTop]
      fun n ↦ (1 - realSpectralRadius (arCompanion (θSeq n))) ^ 2 :=
    Eventually.of_forall fun _ ↦ by dsimp only; rw [_root_.zpow_neg, zpow_ofNat, inv_inv]
  have hsq := heq_l.trans_isTheta (h.inv.trans_eventuallyEq heq_r)
  have ha : ∀ᶠ n in atTop, 0 ≤ ‖1 - arEigenBranch θSeq lam n 0‖ :=
    Eventually.of_forall fun _ ↦ norm_nonneg _
  have hb : ∀ᶠ n in atTop, 0 ≤ 1 - realSpectralRadius (arCompanion (θSeq n)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (sub_pos.mpr ((isHypH3_iff.mp hH3).2.1 n hn)).le
  exact ⟨isBigO_of_sq_nonneg ha hb hsq.1, isBigO_of_sq_nonneg hb ha hsq.2⟩

end Papers.arxiv_2211_03385
