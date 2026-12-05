module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.Equivalences

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Spectral Galerkin Approximation for `(2.2.1)` in $H^3(\mathbb{S})$ for arXiv:2202.07110

This module proves (under standard Lean axioms):
1. Spectral projection operators `projMode N m : H^m →L[ℝ] H^m` and smoothing truncation maps
   `projModeUp N m₁ m₂ : H^{m₁} →L[ℝ] H^{m₂}` onto the symmetric frequency band `modeSet N`,
   with contraction, self-adjointness, spectral commutation, tail error bounds, and convergence.
2. Properties of the `(2.2.1)` nonlocal vector field `zeroEqRhs c : H^3 → H^2`: Helmholtz
   identity, equivalence to `nonlocalFlux 0 c 1` at `s = 2`, quadratic norm bound, local
   Lipschitz continuity on $H^3$ balls, and sign reversal.
3. Smooth ($H^5$) energy identity without mollifiers and uniform $H^3$ cubic energy bound
   `|2 * ⟪u, projModeUp N 2 3 (zeroEqRhs c u)⟫_ℝ| ≤ |c| * C_E * ‖u‖ ^ 3` on `projMode N 3` modes.
4. Uniform-time existence of Galerkin approximants `galerkinSol c u₀ N` on
   `[0, galerkinTime c u₀]` via radial ball clamping, Picard–Lindelöf, and a first-exit
   Grönwall contradiction argument.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff InnerProductSpace Interval NNReal Real

/-! ### 1. Spectral Projections `projMode` and `projModeUp` -/

section SpectralProjections

private lemma periodicFreqSq_one (k : Fin 1 → ℤ) :
    periodicFreqSq 1 k = (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by
  rw [periodicFreqSq_def]; simp

/-- Symmetric finite wavevector band `[-N, N]` on `Fin 1 → ℤ`. -/
def modeSet (N : ℕ) : Finset (Fin 1 → ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun n _ ↦ n)

/-- Definitional unfolding of `modeSet`. -/
theorem modeSet_def (N : ℕ) :
    modeSet N = (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun n _ ↦ n) := by rfl

/-- Membership characterization for `modeSet N`. -/
theorem mem_modeSet_iff (N : ℕ) (k : Fin 1 → ℤ) : k ∈ modeSet N ↔ |k 0| ≤ (N : ℤ) := by
  rw [modeSet_def, Finset.mem_image]
  refine ⟨fun ⟨n, hn, hnk⟩ ↦ by subst hnk; exact abs_le.2 (Finset.mem_Icc.1 hn), fun hk ↦ ?_⟩
  refine ⟨k 0, Finset.mem_Icc.2 (abs_le.1 hk), funext fun i ↦ by rw [Subsingleton.elim i 0]⟩

/-- `modeSet N` is closed under negation. -/
theorem modeSet_neg (N : ℕ) (k : Fin 1 → ℤ) : -k ∈ modeSet N ↔ k ∈ modeSet N := by
  simp only [mem_modeSet_iff, Pi.neg_apply, abs_neg]

private lemma modeSet_mono {N M : ℕ} (h : N ≤ M) : modeSet N ⊆ modeSet M := fun k hk ↦ by
  rw [mem_modeSet_iff] at hk ⊢; exact hk.trans (Int.ofNat_le.2 h)

private lemma mem_modeSet_union_neg (N : ℕ) (k : Fin 1 → ℤ) :
    k ∈ modeSet N ∪ (modeSet N).image Neg.neg ↔ k ∈ modeSet N := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨?_, Or.inl⟩
  rintro (hk | ⟨j, hj, hjk⟩)
  · exact hk
  · have hkj : -k = j := by rw [← hjk, neg_neg]
    rwa [← modeSet_neg N k, hkj]

private lemma eq_of_coeff_eq {m : ℕ} {u v : PeriodicSobolev 1 1 m}
    (hc : ∀ k, torusCosCoeff u.val k = torusCosCoeff v.val k)
    (hs : ∀ k, torusSinCoeff u.val k = torusSinCoeff v.val k) : u = v :=
  PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic one_pos hc hs)

private lemma freqTrunc_modeSet_add (N m : ℕ) (u v : PeriodicSobolev 1 1 m) :
    PeriodicSobolev.freqTrunc (modeSet N) (u + v) =
      PeriodicSobolev.freqTrunc (modeSet N) u + PeriodicSobolev.freqTrunc (modeSet N) v := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc,
        PeriodicSobolev.val_add, torusCosCoeff_add_periodic one_pos,
        torusSinCoeff_add_periodic one_pos]
      split_ifs <;> ring

private lemma freqTrunc_modeSet_smul (N m : ℕ) (c : ℝ) (u : PeriodicSobolev 1 1 m) :
    PeriodicSobolev.freqTrunc (modeSet N) (c • u) =
      c • PeriodicSobolev.freqTrunc (modeSet N) u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc,
        PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic one_pos,
        torusSinCoeff_smul_periodic one_pos]
      split_ifs <;> ring

private lemma norm_freqTrunc_modeSet_le (N m : ℕ) (u : PeriodicSobolev 1 1 m) :
    ‖PeriodicSobolev.freqTrunc (modeSet N) u‖ ≤ ‖u‖ := by
  have hsq : ‖PeriodicSobolev.freqTrunc (modeSet N) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_)
      (PeriodicSobolev.hasSum_norm_sq (PeriodicSobolev.freqTrunc (modeSet N) u))
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]
    split_ifs
    · exact le_rfl
    · simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (one_add_periodicFreqSq_pow_pos 1 m k).le)
        (by positivity)
  nlinarith [norm_nonneg (PeriodicSobolev.freqTrunc (modeSet N) u), norm_nonneg u]

/-- Orthogonal spectral projection onto frequencies `|k| ≤ N` on `PeriodicSobolev 1 1 m`. -/
def projMode (N m : ℕ) : PeriodicSobolev 1 1 m →L[ℝ] PeriodicSobolev 1 1 m :=
  LinearMap.mkContinuous
    { toFun := PeriodicSobolev.freqTrunc (modeSet N)
      map_add' := freqTrunc_modeSet_add N m
      map_smul' := freqTrunc_modeSet_smul N m }
    1 (fun u ↦ by rw [one_mul]; exact norm_freqTrunc_modeSet_le N m u)

/-- Definitional unfolding of `projMode`. -/
theorem projMode_def (N m : ℕ) (u : PeriodicSobolev 1 1 m) :
    projMode N m u = PeriodicSobolev.freqTrunc (modeSet N) u := by rfl

/-- Cosine Fourier coefficients of `projMode N m u`. -/
@[simp]
theorem torusCosCoeff_projMode (N m : ℕ) (u : PeriodicSobolev 1 1 m) (k : Fin 1 → ℤ) :
    torusCosCoeff (projMode N m u).val k =
      if k ∈ modeSet N then torusCosCoeff u.val k else 0 := by
  simp only [projMode_def, PeriodicSobolev.torusCosCoeff_freqTrunc, mem_modeSet_union_neg]

/-- Sine Fourier coefficients of `projMode N m u`. -/
@[simp]
theorem torusSinCoeff_projMode (N m : ℕ) (u : PeriodicSobolev 1 1 m) (k : Fin 1 → ℤ) :
    torusSinCoeff (projMode N m u).val k =
      if k ∈ modeSet N then torusSinCoeff u.val k else 0 := by
  simp only [projMode_def, PeriodicSobolev.torusSinCoeff_freqTrunc, mem_modeSet_union_neg]

/-- Contraction bound `‖projMode N m u‖ ≤ ‖u‖`. -/
theorem norm_projMode_le (N m : ℕ) (u : PeriodicSobolev 1 1 m) : ‖projMode N m u‖ ≤ ‖u‖ :=
  norm_freqTrunc_modeSet_le N m u

/-- Idempotence of `projMode N m`. -/
@[simp]
theorem projMode_idem (N m : ℕ) (u : PeriodicSobolev 1 1 m) :
    projMode N m (projMode N m u) = projMode N m u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [torusCosCoeff_projMode, torusSinCoeff_projMode]; split_ifs <;> rfl

/-- Monotonicity nesting: `N ≤ M` implies `projMode M m (projMode N m u) = projMode N m u`. -/
theorem projMode_mono {N M : ℕ} (h : N ≤ M) (m : ℕ) (u : PeriodicSobolev 1 1 m) :
    projMode M m (projMode N m u) = projMode N m u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [torusCosCoeff_projMode, torusSinCoeff_projMode]
      by_cases hk : k ∈ modeSet N <;> simp [hk, fun h' ↦ modeSet_mono h h']

/-- Self-adjointness of `projMode N m` on `PeriodicSobolev 1 1 m`. -/
theorem inner_projMode_self (N m : ℕ) (u v : PeriodicSobolev 1 1 m) :
    ⟪projMode N m u, v⟫_ℝ = ⟪u, projMode N m v⟫_ℝ := by
  rw [PeriodicSobolev.inner_eq_tsum, PeriodicSobolev.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [torusCosCoeff_projMode, torusSinCoeff_projMode]; split_ifs <;> ring

/-- `projMode` commutes with `PeriodicSobolev.toLower`. -/
theorem toLower_projMode {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (N : ℕ) (u : PeriodicSobolev 1 1 m₂) :
    PeriodicSobolev.toLower h (projMode N m₂ u) =
      projMode N m₁ (PeriodicSobolev.toLower h u) := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp only [PeriodicSobolev.val_toLower, torusCosCoeff_projMode, torusSinCoeff_projMode]

/-- `projMode` commutes with `PeriodicSobolev.derivL`. -/
theorem projMode_derivL (N m : ℕ) (u : PeriodicSobolev 1 1 (m + 1)) :
    PeriodicSobolev.derivL m (projMode N (m + 1) u) =
      projMode N m (PeriodicSobolev.derivL m u) := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_derivL, PeriodicSobolev.torusSinCoeff_derivL,
        torusCosCoeff_projMode, torusSinCoeff_projMode]
      split_ifs <;> ring

/-- `projMode` commutes with `PeriodicSobolev.helmholtzL`. -/
theorem projMode_helmholtzL (N m : ℕ) (u : PeriodicSobolev 1 1 (m + 2)) :
    PeriodicSobolev.helmholtzL m (projMode N (m + 2) u) =
      projMode N m (PeriodicSobolev.helmholtzL m u) := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_helmholtzL,
        PeriodicSobolev.torusSinCoeff_helmholtzL, torusCosCoeff_projMode, torusSinCoeff_projMode]
      split_ifs <;> ring

/-- `projMode` commutes with `PeriodicSobolev.helmholtzInvL`. -/
theorem projMode_helmholtzInvL (N m : ℕ) (u : PeriodicSobolev 1 1 m) :
    PeriodicSobolev.helmholtzInvL m (projMode N m u) =
      projMode N (m + 2) (PeriodicSobolev.helmholtzInvL m u) := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [PeriodicSobolev.torusCosCoeff_helmholtzInvL,
        PeriodicSobolev.torusSinCoeff_helmholtzInvL, torusCosCoeff_projMode,
        torusSinCoeff_projMode]
      split_ifs <;> ring

/-- Spectral tail approximation bound in $H^{m₁}$ for an $H^{m₂}$ function (`m₁ ≤ m₂`). -/
theorem norm_sub_projMode_le_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (N : ℕ)
    (u : PeriodicSobolev 1 1 m₂) :
    ‖PeriodicSobolev.toLower h u - projMode N m₁ (PeriodicSobolev.toLower h u)‖ ^ 2 ≤
      ((1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2) ^ (m₂ - m₁))⁻¹ * ‖u‖ ^ 2 := by
  let b : ℝ := 1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2
  have hb_pos : 0 < b := by positivity
  have hb_pow_pos : 0 < b ^ (m₂ - m₁) := pow_pos hb_pos _
  refine hasSum_le (fun k ↦ ?_)
    (PeriodicSobolev.hasSum_norm_sq
      (PeriodicSobolev.toLower h u - projMode N m₁ (PeriodicSobolev.toLower h u)))
    ((PeriodicSobolev.hasSum_norm_sq u).mul_left (b ^ (m₂ - m₁))⁻¹)
  simp only [one_pow, one_mul, PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic one_pos,
    torusSinCoeff_sub_periodic one_pos, torusCosCoeff_projMode, torusSinCoeff_projMode,
    PeriodicSobolev.val_toLower]
  by_cases hk : k ∈ modeSet N
  · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (one_add_periodicFreqSq_pow_pos 1 m₂ k).le
      (by positivity))
  · simp only [hk, ↓reduceIte, sub_zero]
    have hk_gt : (N : ℤ) < |k 0| := by rwa [mem_modeSet_iff, not_le] at hk
    have hk_sq : ((N : ℝ) + 1) ^ 2 ≤ (k 0 : ℝ) ^ 2 := by
      rw [← sq_abs (k 0 : ℝ)]
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show (N : ℤ) + 1 ≤ |k 0| by omega)) 2
    have hfreq : b ≤ 1 + periodicFreqSq 1 k := by
      dsimp only [b]; rw [periodicFreqSq_one, mul_pow, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hk_sq (sq_nonneg (2 * Real.pi))]
    have hwt : b ^ (m₂ - m₁) * (1 + periodicFreqSq 1 k) ^ m₁ ≤ (1 + periodicFreqSq 1 k) ^ m₂ := by
      calc _ ≤ (1 + periodicFreqSq 1 k) ^ (m₂ - m₁) * (1 + periodicFreqSq 1 k) ^ m₁ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_pos.le hfreq _)
              (one_add_periodicFreqSq_pow_pos 1 m₁ k).le
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel h]
    nlinarith [(le_inv_mul_iff₀ hb_pow_pos).2 hwt,
      show 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 by positivity]

/-- Specialized $H^1$ spectral tail estimate for an $H^3$ function. -/
theorem norm_sub_projMode_one_three_le (N : ℕ) (u : PeriodicSobolev 1 1 3) :
    ‖PeriodicSobolev.toLower (by omega : 1 ≤ 3) u -
        projMode N 1 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u)‖ ≤
      (1 + (2 * Real.pi * ((N : ℝ) + 1)) ^ 2)⁻¹ * ‖u‖ := by
  have hsq := norm_sub_projMode_le_of_le (by omega : 1 ≤ 3) N u
  rw [show (3 - 1 : ℕ) = 2 by rfl, ← inv_pow, ← mul_pow] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Strong convergence `projMode N m u → u` as `N → ∞`. -/
theorem tendsto_projMode (m : ℕ) (u : PeriodicSobolev 1 1 m) :
    Tendsto (fun N ↦ projMode N m u) atTop (𝓝 u) := by
  refine (PeriodicSobolev.tendsto_freqTrunc u).comp (tendsto_atTop_atTop.2 fun S ↦ ?_)
  refine ⟨S.sup (fun k ↦ (k 0).natAbs), fun N hN k hk ↦ ?_⟩
  rw [mem_modeSet_iff, abs_le]
  have hle : (k 0).natAbs ≤ N :=
    (Finset.le_sup (f := fun j : Fin 1 → ℤ ↦ (j 0).natAbs) hk).trans hN
  constructor <;> omega

private def projModeUpFun (N m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    PeriodicSobolev 1 1 m₂ :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k ∈ modeSet N then torusCosCoeff u.val k else 0)
    (fun k ↦ if k ∈ modeSet N then torusSinCoeff u.val k else 0)
    (fun k ↦ by by_cases hk : k ∈ modeSet N <;> simp [hk, modeSet_neg, torusCosCoeff_neg])
    (fun k ↦ by by_cases hk : k ∈ modeSet N <;> simp [hk, modeSet_neg, torusSinCoeff_neg])
    (summable_of_ne_finset_zero (s := modeSet N) fun k hk ↦ by simp [hk])

private lemma projModeUpFun_add (N m₁ m₂ : ℕ) (u v : PeriodicSobolev 1 1 m₁) :
    projModeUpFun N m₁ m₂ (u + v) = projModeUpFun N m₁ m₂ u + projModeUpFun N m₁ m₂ v := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [projModeUpFun, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, PeriodicSobolev.val_add,
        torusCosCoeff_add_periodic one_pos, torusSinCoeff_add_periodic one_pos]
      split_ifs <;> ring

private lemma projModeUpFun_smul (N m₁ m₂ : ℕ) (c : ℝ) (u : PeriodicSobolev 1 1 m₁) :
    projModeUpFun N m₁ m₂ (c • u) = c • projModeUpFun N m₁ m₂ u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [projModeUpFun, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, PeriodicSobolev.val_smul,
        torusCosCoeff_smul_periodic one_pos, torusSinCoeff_smul_periodic one_pos]
      split_ifs <;> ring

private lemma norm_projModeUpFun_le (N m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    ‖projModeUpFun N m₁ m₂ u‖ ≤ (1 + (2 * Real.pi * (N : ℝ)) ^ 2) ^ m₂ * ‖u‖ := by
  let B : ℝ := (1 + (2 * Real.pi * (N : ℝ)) ^ 2) ^ m₂
  have hB_ge : 1 ≤ B := one_le_pow₀ (by linarith [sq_nonneg (2 * Real.pi * (N : ℝ))])
  have h1 : ‖projModeUpFun N m₁ m₂ u‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (projModeUpFun N m₁ m₂ u))
      ((PeriodicSobolev.hasSum_norm_sq u).mul_left B)
    simp only [projModeUpFun, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, one_pow, one_mul]
    by_cases hk : k ∈ modeSet N
    · simp only [hk, ↓reduceIte]
      have hk_sq : (k 0 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [← sq_abs (k 0 : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast (mem_modeSet_iff N k).1 hk) 2
      have hfreq : 1 + periodicFreqSq 1 k ≤ 1 + (2 * Real.pi * (N : ℝ)) ^ 2 := by
        rw [periodicFreqSq_one, mul_pow, mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left hk_sq (sq_nonneg (2 * Real.pi))]
      have hpow_B : (1 + periodicFreqSq 1 k) ^ m₂ ≤ B :=
        pow_le_pow_left₀ (le_trans zero_le_one (one_le_one_add_periodicFreqSq 1 k)) hfreq m₂
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_right hpow_B hcs).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hcs (one_le_one_add_periodicFreqSq_pow 1 m₁ k)) (by positivity))
    · simp only [hk, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (one_add_periodicFreqSq_pow_pos 1 m₁ k).le (by positivity))
  nlinarith [norm_nonneg (projModeUpFun N m₁ m₂ u),
    mul_nonneg (by positivity : 0 ≤ B) (norm_nonneg u), h1, hB_ge]

/-- Continuous linear spectral projection and smoothing operator
`PeriodicSobolev 1 1 m₁ →L[ℝ] PeriodicSobolev 1 1 m₂` onto frequencies `modeSet N`. -/
def projModeUp (N m₁ m₂ : ℕ) : PeriodicSobolev 1 1 m₁ →L[ℝ] PeriodicSobolev 1 1 m₂ :=
  LinearMap.mkContinuous
    { toFun := projModeUpFun N m₁ m₂
      map_add' := projModeUpFun_add N m₁ m₂
      map_smul' := projModeUpFun_smul N m₁ m₂ }
    ((1 + (2 * Real.pi * (N : ℝ)) ^ 2) ^ m₂) (norm_projModeUpFun_le N m₁ m₂)

/-- Cosine Fourier coefficients of `projModeUp N m₁ m₂ u`. -/
@[simp]
theorem torusCosCoeff_projModeUp (N m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) (k : Fin 1 → ℤ) :
    torusCosCoeff (projModeUp N m₁ m₂ u).val k =
      if k ∈ modeSet N then torusCosCoeff u.val k else 0 := by
  change torusCosCoeff (projModeUpFun N m₁ m₂ u).val k = _
  simp only [projModeUpFun, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]

/-- Sine Fourier coefficients of `projModeUp N m₁ m₂ u`. -/
@[simp]
theorem torusSinCoeff_projModeUp (N m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) (k : Fin 1 → ℤ) :
    torusSinCoeff (projModeUp N m₁ m₂ u).val k =
      if k ∈ modeSet N then torusSinCoeff u.val k else 0 := by
  change torusSinCoeff (projModeUpFun N m₁ m₂ u).val k = _
  simp only [projModeUpFun, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]

/-- Explicit operator norm bound for `projModeUp N m₁ m₂`. -/
theorem norm_projModeUp_le (N m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    ‖projModeUp N m₁ m₂ u‖ ≤ (1 + (2 * Real.pi * (N : ℝ)) ^ 2) ^ m₂ * ‖u‖ :=
  norm_projModeUpFun_le N m₁ m₂ u

/-- Lowering `projModeUp N m₁ m₂ u` recovers `projMode N m₁ u` when `m₁ ≤ m₂`. -/
theorem toLower_projModeUp {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (N : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    PeriodicSobolev.toLower h (projModeUp N m₁ m₂ u) = projMode N m₁ u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp only [PeriodicSobolev.val_toLower, torusCosCoeff_projModeUp, torusSinCoeff_projModeUp,
      torusCosCoeff_projMode, torusSinCoeff_projMode]

/-- Lifting a mode-truncated element via `projModeUp N m₁ m₂` recovers it when `m₁ ≤ m₂`. -/
theorem projModeUp_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (N : ℕ)
    {u : PeriodicSobolev 1 1 m₂} (hu : projMode N m₂ u = u) :
    projModeUp N m₁ m₂ (PeriodicSobolev.toLower h u) = u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_projModeUp, PeriodicSobolev.val_toLower]
    conv_rhs => rw [← hu, torusCosCoeff_projMode]
  · rw [torusSinCoeff_projModeUp, PeriodicSobolev.val_toLower]
    conv_rhs => rw [← hu, torusSinCoeff_projMode]

/-- Range of `projModeUp N m₁ m₂` is invariant under `projMode N m₂`. -/
@[simp]
theorem projMode_projModeUp (N m₁ m₂ : ℕ) (u : PeriodicSobolev 1 1 m₁) :
    projMode N m₂ (projModeUp N m₁ m₂ u) = projModeUp N m₁ m₂ u := by
  refine eq_of_coeff_eq (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [torusCosCoeff_projMode, torusSinCoeff_projMode,
        torusCosCoeff_projModeUp, torusSinCoeff_projModeUp]; split_ifs <;> rfl

/-- $H^3$ pairing against `projModeUp N 2 3 w` rewritten as an $L^2$ pairing of Helmholtz
derivatives when `projMode N 3 u = u`. -/
theorem inner_projModeUp_of_eq {N : ℕ} {u : PeriodicSobolev 1 1 3}
    (hu : projMode N 3 u = u) (w : PeriodicSobolev 1 1 2) :
    ⟪u, projModeUp N 2 3 w⟫_ℝ =
      ⟪PeriodicSobolev.toL2
          (PeriodicSobolev.helmholtzL 0
            (PeriodicSobolev.helmholtzL 2
              (PeriodicSobolev.toLower (by omega : 4 ≤ 5) (projModeUp N 3 5 u)))),
        PeriodicSobolev.toL2 (PeriodicSobolev.helmholtzL 0 w)⟫_ℝ := by
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  refine (PeriodicSobolev.hasSum_inner u (projModeUp N 2 3 w)).unique
    ((hasSum_inner_periodicBoxMeasure one_pos _ _).congr_fun fun k ↦ ?_)
  simp only [PeriodicSobolev.torusCosCoeff_helmholtzL, PeriodicSobolev.torusSinCoeff_helmholtzL,
    PeriodicSobolev.val_toLower, torusCosCoeff_projModeUp, torusSinCoeff_projModeUp]
  conv_lhs => rw [periodicFreqSq_one k, ← hu, torusCosCoeff_projMode, torusSinCoeff_projMode]
  split_ifs <;> ring

end SpectralProjections

/-! ### 2. The `(2.2.1)` Nonlocal Vector Field `zeroEqRhs` -/

section ZeroEqVectorField

/-- Nonlocal quadratic density $\frac{3c}{2} u_x^2 \in H^1(\mathbb{S})$ for `(2.2.1)`. -/
def zeroEqDensity (c : ℝ) (u : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 1 :=
  ((3 * c) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))

/-- Definitional unfolding of `zeroEqDensity`. -/
theorem zeroEqDensity_def (c : ℝ) (u : PeriodicSobolev 1 1 3) :
    zeroEqDensity c u =
      ((3 * c) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)) := by rfl

/-- Nonlocal ODE vector field on $H^3(\mathbb{S}) \to H^2(\mathbb{S})$ for `(2.2.1)`:
$-c u u_x - \partial_x (1 - \partial_x^2)^{-1}(\frac{3c}{2} u_x^2)$. -/
def zeroEqRhs (c : ℝ) (u : PeriodicSobolev 1 1 3) : PeriodicSobolev 1 1 2 :=
  -(c • convTerm 1 u) -
    PeriodicSobolev.derivL 2 (PeriodicSobolev.helmholtzInvL 1 (zeroEqDensity c u))

/-- Definitional unfolding of `zeroEqRhs`. -/
theorem zeroEqRhs_def (c : ℝ) (u : PeriodicSobolev 1 1 3) :
    zeroEqRhs c u =
      -(c • convTerm 1 u) -
        PeriodicSobolev.derivL 2 (PeriodicSobolev.helmholtzInvL 1 (zeroEqDensity c u)) := by rfl

private lemma mulPow_one {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    PeriodicSobolev.mulPow hm u 1 = u := by
  apply PeriodicSobolev.evalLift_injective hm; ext x; simp

private lemma zeroOrderMulCont_const_mul (c : ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hper : Function.Periodic a 1) (v : PeriodicSobolev 1 1 0) :
    c • zeroOrderMulCont a ha hper v =
      zeroOrderMulCont (fun x ↦ c * a x) (continuous_const.mul ha)
        (fun x ↦ by dsimp only; rw [hper x]) v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  let hper_mul : Function.Periodic (fun x ↦ c * a x) 1 := fun x ↦ by dsimp only; rw [hper x]
  have hsm := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_smul c (zeroOrderMulCont a ha hper v).val)
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper v,
    zeroOrderMulCont_ae_eq (fun x ↦ c * a x) (continuous_const.mul ha) hper_mul v,
    hsm] with z hv hcv hs
  rw [PeriodicSobolev.val_smul, hs, Pi.smul_apply, smul_eq_mul, hv, hcv]
  have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
  rw [hz0, Fourier.unitCircleLift_coe hper, Fourier.unitCircleLift_coe hper_mul]; ring

/-- Helmholtz image of `zeroEqRhs c u` equals `-c u u_x + c u u_{xxx}` in $H^0(\mathbb{S})$. -/
theorem helmholtzL_zeroEqRhs (c : ℝ) (u : PeriodicSobolev 1 1 3) :
    PeriodicSobolev.helmholtzL 0 (zeroEqRhs c u) =
      -(c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 u)) + dispTerm c 1 u := by
  let u₂ := PeriodicSobolev.toLower (by omega : 2 ≤ 3) u
  let ux := PeriodicSobolev.derivL 2 u
  let ux₁ := PeriodicSobolev.toLower (by omega : 1 ≤ 2) ux
  let uxx := PeriodicSobolev.derivL 1 ux
  let uxxx := PeriodicSobolev.derivL 0 uxx
  have hQ_deriv : PeriodicSobolev.derivL 1 (PeriodicSobolev.mul (by omega : 1 ≤ 2) ux ux) =
      (2 : ℝ) • PeriodicSobolev.mul (by omega : 1 ≤ 1) ux₁ uxx := by
    rw [PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) ux ux, PeriodicSobolev.mul_comm _ uxx ux₁,
      ← two_smul ℝ]
  have hden : PeriodicSobolev.derivL 0 (zeroEqDensity c u) =
      (3 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) ux₁ uxx) := by
    rw [zeroEqDensity_def,
      PeriodicSobolev.mul_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) ux ux,
      map_smul, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), hQ_deriv, map_smul,
      smul_smul, show (3 * c) / 2 * 2 = 3 * c by ring]
  have hconv_deriv : PeriodicSobolev.derivL 1 (convTerm 1 u) =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.mul (by omega : 1 ≤ 2) ux ux) +
        PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u)
          uxx := by
    rw [convTerm_def, mulPow_one, PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) u₂ ux,
      show PeriodicSobolev.derivL 1 u₂ = ux₁ from
        (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm,
      PeriodicSobolev.toLower_toLower, PeriodicSobolev.mul_toLower]
  have hdconv : PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (convTerm 1 u)) =
      (3 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) ux₁ uxx) +
        zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u)
          (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
          uxxx := by
    rw [hconv_deriv, map_add, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), hQ_deriv,
      map_smul, ← PeriodicSobolev.toLower_toLower (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) u,
      derivL_mul_eq_zeroOrderMulCont u₂ uxx,
      zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 1),
      PeriodicSobolev.toLower_refl, PeriodicSobolev.toLower_refl,
      show PeriodicSobolev.derivL 1 u₂ = ux₁ from
        (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm,
      zeroOrderMulCont_congr _ _ (PeriodicSobolev.continuous_evalLift _ _)
        (PeriodicSobolev.periodic_evalLift _ _)
        (fun x ↦ PeriodicSobolev.evalLift_toLower _ _ u x) uxxx]
    apply PeriodicSobolev.val_injective
    simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_smul]; module
  have hdisp_eq :
      c • zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u)
          (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _) uxxx =
        dispTerm c 1 u := by
    rw [zeroOrderMulCont_const_mul, dispTerm_def]
    exact zeroOrderMulCont_congr _ _ _ _ (fun x ↦ by rw [pow_one]) uxxx
  rw [zeroEqRhs_def, map_sub, map_neg, map_smul, ← derivL_helmholtzL 0,
    PeriodicSobolev.helmholtzL_helmholtzInvL, PeriodicSobolev.helmholtzL_eq_sub_derivL_comp,
    hdconv, hden, ← hdisp_eq]
  apply PeriodicSobolev.val_injective
  simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_neg, PeriodicSobolev.val_add,
    PeriodicSobolev.val_smul]; module

/-- Pointwise evaluation of `zeroEqRhs c u` agrees with the `s = 2` nonlocal `(2.2.1)` flux. -/
theorem evalLift_zeroEqRhs_eq_nonlocal (c : ℝ) (u : PeriodicSobolev 1 1 3) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (zeroEqRhs c u) x +
        c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x =
      -nonlocalFlux 0 c 1 (by norm_num : (3 / 2 : ℝ) < (2 : ℕ))
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev x := by
  have hs2 : (3 / 2 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  rw [zeroEqRhs_def, PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_neg,
    PeriodicSobolev.evalLift_smul, convTerm_def, mulPow_one, PeriodicSobolev.evalLift_mul,
    PeriodicSobolev.evalLift_toLower,
    PeriodicSobolev.evalLift_derivL_helmholtzInvL (by omega : 1 ≤ 1),
    show Fourier.unitHelmholtzDerivConv
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (zeroEqDensity c u)) x =
      nonlocalFlux 0 c 1 hs2
        (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev x by
      rw [nonlocalFlux_apply]; congr 1; ext y
      rw [zeroEqDensity_def, PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mul,
        PeriodicSobolev.evalLift_toLower, nonlocalDensity_apply,
        fracDeriv_toRealFracSobolev (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u),
        fracEval_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 1)
          (PeriodicSobolev.derivL 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u)) y,
        ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u, PeriodicSobolev.evalLift_toLower]
      simp only [Nat.cast_one, mul_one, sub_zero, Nat.sub_self, pow_zero, zero_div, zero_mul,
        add_zero]; ring]
  ring

/-- At `p = 1`, the nonlocal remainder `nonlocalRemainder b c 1 hs u x` vanishes identically. -/
theorem nonlocalRemainder_p_one (b c : ℝ) {s : ℝ} (hs : 3 / 2 < s)
    (u : RealFracSobolev (Fin 1) s) (x : ℝ) :
    nonlocalRemainder b c 1 hs u x = 0 := by simp [nonlocalRemainder_apply]

/-- `toLower (by omega : 1 ≤ 2) (zeroEqRhs c u)` satisfies the pointwise nonlocal `(6.0.5)` PDE
identity at `s = 2` for `(b, p) = (0, 1)`. -/
theorem hpde_zeroEqRhs (c : ℝ) (u : PeriodicSobolev 1 1 3) (x : ℝ) :
    fracEval ((2 : ℕ) - 1)
        (RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ (1 : ℕ))
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (zeroEqRhs c u)).toRealFracSobolev) x +
      c * (fracEval (2 : ℕ)
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev x) ^ 1 *
        fracEval ((2 : ℕ) - 1)
          (fracDeriv (by norm_num : (3 / 2 : ℝ) < (2 : ℕ))
            (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev) x =
      -nonlocalFlux 0 c 1 (by norm_num : (3 / 2 : ℝ) < (2 : ℕ))
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev x -
        nonlocalRemainder 0 c 1 (by norm_num : (3 / 2 : ℝ) < (2 : ℕ))
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u).toRealFracSobolev x := by
  rw [fracEval_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 1),
    PeriodicSobolev.evalLift_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 2),
    PeriodicSobolev.evalLift_toLower, pow_one,
    fracDeriv_toRealFracSobolev (by omega : 1 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u),
    fracEval_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 1),
    ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u,
    PeriodicSobolev.evalLift_toLower, nonlocalRemainder_p_one, sub_zero]
  exact evalLift_zeroEqRhs_eq_nonlocal c u x

/-- Quadratic $H^2$ norm bound for `zeroEqRhs c u`. -/
theorem exists_const_norm_zeroEqRhs_le :
    ∃ C ≥ 0, ∀ c (u : PeriodicSobolev 1 1 3), ‖zeroEqRhs c u‖ ≤ |c| * C * ‖u‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hmul₁⟩ := PeriodicSobolev.norm_mul_le (by omega : 1 ≤ 1)
  obtain ⟨C₂, hC₂, hmul₂⟩ := PeriodicSobolev.norm_mul_le (by omega : 1 ≤ 2)
  refine ⟨C₂ + (3 / 2 : ℝ) * C₁, by positivity, fun c u ↦ ?_⟩
  have h2 := PeriodicSobolev.norm_toLower_le (by omega : 2 ≤ 3) u
  have h3 := PeriodicSobolev.norm_derivL_le 2 u
  have h1 := (PeriodicSobolev.norm_toLower_le (by omega : 1 ≤ 2) _).trans h3
  have hconv : ‖convTerm 1 u‖ ≤ C₂ * ‖u‖ ^ 2 := by
    rw [convTerm_def, mulPow_one]
    exact ((hmul₂ _ _).trans (by gcongr : _ ≤ C₂ * ‖u‖ * ‖u‖)).trans_eq (by ring)
  have hden : ‖zeroEqDensity c u‖ ≤ |c| * ((3 / 2 : ℝ) * C₁) * ‖u‖ ^ 2 := by
    rw [zeroEqDensity_def, norm_smul, Real.norm_eq_abs,
      show (3 * c) / 2 = (3 / 2 : ℝ) * c by ring, abs_mul, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left ((hmul₁ _ _).trans (by gcongr : _ ≤ C₁ * ‖u‖ * ‖u‖))
      (by positivity)).trans_eq (by ring)
  have hinv := (PeriodicSobolev.norm_derivL_le 2 _).trans
    (PeriodicSobolev.norm_helmholtzInvL 1 (zeroEqDensity c u)).le
  rw [zeroEqRhs_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left hconv (abs_nonneg _)) (hinv.trans hden)).trans_eq
    (by ring)

/-- Local Lipschitz bound for `zeroEqRhs c` on closed balls in $H^3(\mathbb{S})$. -/
theorem exists_const_zeroEqRhs_lipschitzOn (R : ℝ) (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∀ c (u v : PeriodicSobolev 1 1 3), ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖zeroEqRhs c u - zeroEqRhs c v‖ ≤ |c| * L * ‖u - v‖ := by
  obtain ⟨C₁, hC₁, hmul₁⟩ := PeriodicSobolev.norm_mul_le (by omega : 1 ≤ 1)
  obtain ⟨C₂, hC₂, hmul₂⟩ := PeriodicSobolev.norm_mul_le (by omega : 1 ≤ 2)
  refine ⟨(2 * C₂ + 3 * C₁) * R, by positivity, fun c u v hu hv ↦ ?_⟩
  have hconv_sub : convTerm 1 u - convTerm 1 v =
      PeriodicSobolev.mul (by omega : 1 ≤ 2)
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u - v)) (PeriodicSobolev.derivL 2 u) +
        PeriodicSobolev.mul (by omega : 1 ≤ 2)
          (PeriodicSobolev.toLower (by omega : 2 ≤ 3) v) (PeriodicSobolev.derivL 2 (u - v)) := by
    simp only [convTerm_def, mulPow_one, map_sub]
    rw [PeriodicSobolev.sub_mul, PeriodicSobolev.mul_sub]
    apply PeriodicSobolev.val_injective
    simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_sub]; abel
  have hlow_uv := PeriodicSobolev.norm_toLower_le (by omega : 2 ≤ 3) (u - v)
  have hdu := (PeriodicSobolev.norm_derivL_le 2 u).trans hu
  have hv_low := (PeriodicSobolev.norm_toLower_le (by omega : 2 ≤ 3) v).trans hv
  have hduv := PeriodicSobolev.norm_derivL_le 2 (u - v)
  have hconv : ‖convTerm 1 u - convTerm 1 v‖ ≤ 2 * C₂ * R * ‖u - v‖ := by
    rw [hconv_sub]
    exact ((norm_add_le _ _).trans (add_le_add
      ((hmul₂ _ _).trans (by gcongr : _ ≤ C₂ * ‖u - v‖ * R))
      ((hmul₂ _ _).trans (by gcongr : _ ≤ C₂ * R * ‖u - v‖)))).trans_eq (by ring)
  let ux := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)
  let vx := PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 v)
  have hden_sub : zeroEqDensity c u - zeroEqDensity c v =
      ((3 * c) / 2) • PeriodicSobolev.mul (by omega : 1 ≤ 1) (ux - vx) (ux + vx) := by
    have hmul_sub : PeriodicSobolev.mul (by omega : 1 ≤ 1) ux ux -
        PeriodicSobolev.mul (by omega : 1 ≤ 1) vx vx =
        PeriodicSobolev.mul (by omega : 1 ≤ 1) (ux - vx) (ux + vx) := by
      rw [PeriodicSobolev.sub_mul, PeriodicSobolev.mul_add, PeriodicSobolev.mul_add,
        PeriodicSobolev.mul_comm _ ux vx]
      apply PeriodicSobolev.val_injective
      simp only [PeriodicSobolev.val_add, PeriodicSobolev.val_sub]; abel
    apply PeriodicSobolev.val_injective
    simp only [zeroEqDensity_def, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul]
    rw [← hmul_sub, PeriodicSobolev.val_sub]; module
  have hdiff : ‖ux - vx‖ ≤ ‖u - v‖ := by
    dsimp only [ux, vx]; rw [← map_sub, ← map_sub]
    exact (PeriodicSobolev.norm_toLower_le _ _).trans (PeriodicSobolev.norm_derivL_le 2 _)
  have hsum : ‖ux + vx‖ ≤ 2 * R := by
    have hu1 := (PeriodicSobolev.norm_toLower_le (by omega : 1 ≤ 2) _).trans hdu
    have hv1 := (PeriodicSobolev.norm_toLower_le (by omega : 1 ≤ 2) _).trans
      ((PeriodicSobolev.norm_derivL_le 2 v).trans hv)
    linarith [norm_add_le ux vx]
  have hden : ‖zeroEqDensity c u - zeroEqDensity c v‖ ≤ |c| * (3 * C₁ * R) * ‖u - v‖ := by
    rw [hden_sub, norm_smul, Real.norm_eq_abs,
      show (3 * c) / 2 = (3 / 2 : ℝ) * c by ring, abs_mul, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left
      ((hmul₁ _ _).trans (by gcongr : _ ≤ C₁ * ‖u - v‖ * (2 * R))) (by positivity)).trans_eq
      (by ring)
  let J := fun w ↦ PeriodicSobolev.derivL 2 (PeriodicSobolev.helmholtzInvL 1 (zeroEqDensity c w))
  have hinv : ‖J u - J v‖ ≤ ‖zeroEqDensity c u - zeroEqDensity c v‖ := by
    dsimp only [J]; rw [← map_sub, ← map_sub]
    exact (PeriodicSobolev.norm_derivL_le 2 _).trans (PeriodicSobolev.norm_helmholtzInvL 1 _).le
  rw [show zeroEqRhs c u - zeroEqRhs c v = -(c • (convTerm 1 u - convTerm 1 v)) - (J u - J v) from
    PeriodicSobolev.val_injective (by
      simp only [zeroEqRhs_def, J, PeriodicSobolev.val_sub, PeriodicSobolev.val_neg,
        PeriodicSobolev.val_smul]; module)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left hconv (abs_nonneg _)) (hinv.trans hden)).trans_eq
    (by ring)

/-- Sign negation symmetry of `zeroEqRhs`. -/
theorem zeroEqRhs_neg (c : ℝ) (u : PeriodicSobolev 1 1 3) :
    zeroEqRhs (-c) u = -zeroEqRhs c u := by
  have hden : zeroEqDensity (-c) u = -zeroEqDensity c u := PeriodicSobolev.val_injective (by
    simp only [zeroEqDensity_def, PeriodicSobolev.val_neg, PeriodicSobolev.val_smul]; module)
  rw [zeroEqRhs_def, zeroEqRhs_def, hden, map_neg, map_neg]
  apply PeriodicSobolev.val_injective
  simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_neg, PeriodicSobolev.val_smul]; module

end ZeroEqVectorField

/-! ### 3. Smooth ($H^5$) Energy Identity Without Mollifiers -/

section EnergyIdentity

private lemma integral_evalLift_sq_eq_norm_toL2_sq {k : ℕ} (hk : 1 ≤ k)
    (v : PeriodicSobolev 1 1 k) :
    ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift hk v x ^ 2 =
      ‖PeriodicSobolev.toL2 v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PeriodicSobolev.inner_toL2_eq_integral_evalLift hk hk]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring

private lemma integral_evalLift_mul_sq_deriv {k : ℕ} (hk : 1 ≤ k)
    (u : PeriodicSobolev 1 1 3) (v : PeriodicSobolev 1 1 (k + 1)) :
    ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x *
        (2 * PeriodicSobolev.evalLift (by omega : 1 ≤ k + 1) v x *
          PeriodicSobolev.evalLift hk (PeriodicSobolev.derivL k v) x) =
      -∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ k + 1) v x ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ k + 1) v x ^ 2
  have hg_deriv : ∀ x : ℝ, deriv g x =
      2 * PeriodicSobolev.evalLift (by omega : 1 ≤ k + 1) v x *
        PeriodicSobolev.evalLift hk (PeriodicSobolev.derivL k v) x := fun x ↦ by
    have hd : HasDerivAt g
        (↑2 * PeriodicSobolev.evalLift (by omega : 1 ≤ k + 1) v x ^ (2 - 1) *
          PeriodicSobolev.evalLift hk (PeriodicSobolev.derivL k v) x) x :=
      (PeriodicSobolev.hasDerivAt_evalLift hk v x).pow 2
    rw [hd.deriv]; norm_num
  have hcd_g : ContDiff ℝ 1 g :=
    ((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ k + 1) v).of_le
      (by exact_mod_cast (by omega : 1 ≤ (k + 1) - 1))).pow 2
  have hibp := periodic_integral_mul_deriv_eq_neg
    (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u)
    (fun x ↦ congrArg (· ^ 2) (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ k + 1) v x))
    ((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) u).of_le
      (by exact_mod_cast (by omega : 1 ≤ 3 - 1)))
    hcd_g
  rw [intervalIntegral.integral_congr fun x _ ↦
    congrArg (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x * ·) (hg_deriv x).symm, hibp]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 2) u x]

/-- Exact $H^3$ energy pairing identity on smooth (`H^5`) spectral elements without mollifiers. -/
theorem inner_h3_zeroEqRhs_eq (N : ℕ) (c : ℝ) (U : PeriodicSobolev 1 1 5)
    (hu : projMode N 3 (PeriodicSobolev.toLower (by omega : 3 ≤ 5) U) =
      PeriodicSobolev.toLower (by omega : 3 ≤ 5) U) :
    2 * ⟪PeriodicSobolev.toLower (by omega : 3 ≤ 5) U,
        projModeUp N 2 3 (zeroEqRhs c (PeriodicSobolev.toLower (by omega : 3 ≤ 5) U))⟫_ℝ =
      c * (∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
              (PeriodicSobolev.derivL 2 (PeriodicSobolev.toLower (by omega : 3 ≤ 5) U)) x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
              (momentum (PeriodicSobolev.toLower (by omega : 3 ≤ 5) U)) x ^ 2) -
        c * ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
              (PeriodicSobolev.derivL 2 (PeriodicSobolev.toLower (by omega : 3 ≤ 5) U)) x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
              (PeriodicSobolev.derivL 2 (PeriodicSobolev.helmholtzL 3 U)) x ^ 2 := by
  let u := PeriodicSobolev.toLower (by omega : 3 ≤ 5) U
  have hU_proj : projMode N 5 U = U :=
    PeriodicSobolev.toLower_injective (by omega : 3 ≤ 5) (by rwa [toLower_projMode])
  have hpair := inner_projModeUp_of_eq hu (zeroEqRhs c u)
  rw [projModeUp_toLower (by omega : 3 ≤ 5) N hU_proj] at hpair
  let M := PeriodicSobolev.helmholtzL 3 U
  let M₂ := PeriodicSobolev.toLower (by omega : 2 ≤ 3) M
  let Mx := PeriodicSobolev.derivL 2 M
  let Mxx := PeriodicSobolev.derivL 1 Mx
  have hM₂_eq : PeriodicSobolev.helmholtzL 2 (PeriodicSobolev.toLower (by omega : 4 ≤ 5) U) =
      M₂ := (toLower_helmholtzL (by omega : 2 ≤ 3) U).symm
  have hM_low : PeriodicSobolev.toLower (by omega : 1 ≤ 3) M = momentum u := by
    dsimp only [M, u]; rw [toLower_helmholtzL (by omega : 1 ≤ 3), momentum_def]
  have hMx_low : PeriodicSobolev.toLower (by omega : 0 ≤ 2) Mx =
      PeriodicSobolev.derivL 0 (momentum u) := by
    dsimp only [Mx]; rw [PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 2) M, hM_low]
  let a : ℝ → ℝ := fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x
  have ha_cont : Continuous a :=
    continuous_const.mul (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u)
  have ha_per : Function.Periodic a 1 := fun x ↦ by
    dsimp only [a]; rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x]
  let Z := zeroOrderMulCont a ha_cont ha_per (PeriodicSobolev.derivL 0 (momentum u))
  have hrhs_helm : PeriodicSobolev.helmholtzL 0 (zeroEqRhs c u) = -Z := by
    have hmv := congrArg PeriodicSobolev.val (momentum_terms_eq 0 c (le_refl 1) u)
    simp only [zero_add, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, zero_smul, add_zero,
      sub_zero] at hmv
    have hZ_val : Z.val = (c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 u)).val -
        (dispTerm c 1 u).val :=
      (congrArg PeriodicSobolev.val
        (zeroOrderMulCont_congr _ _ _ _ (fun x ↦ by dsimp only [a]; rw [pow_one]) _)).trans hmv
    apply PeriodicSobolev.val_injective
    rw [helmholtzL_zeroEqRhs, PeriodicSobolev.val_add, PeriodicSobolev.val_neg,
      PeriodicSobolev.val_neg, hZ_val]; abel
  have hLHS_decomp : ⟪u, projModeUp N 2 3 (zeroEqRhs c u)⟫_ℝ =
      -⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) M₂),
          PeriodicSobolev.toL2 Z⟫_ℝ +
        ⟪PeriodicSobolev.toL2 (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 M₂)),
          PeriodicSobolev.toL2 Z⟫_ℝ := by
    rw [hpair, hM₂_eq, PeriodicSobolev.helmholtzL_eq_sub_derivL_comp, hrhs_helm,
      map_sub, map_neg, inner_neg_right, inner_sub_left]; ring
  have hterm1 : -2 * ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) M₂),
      PeriodicSobolev.toL2 Z⟫_ℝ =
      c * ∫ x in (0 : ℝ)..1,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u) x ^ 2 := by
    rw [PeriodicSobolev.toLower_toLower _ _ M, real_inner_comm]
    change -2 * ⟪PeriodicSobolev.toL2
        (zeroOrderMulCont a ha_cont ha_per (PeriodicSobolev.derivL 0 (momentum u))),
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 3) M)⟫_ℝ = _
    rw [← hMx_low, inner_toL2_zeroOrderMulCont_evalLift (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)
      a ha_cont ha_per Mx M]
    rw [(show -2 * ∫ x in (0 : ℝ)..1, a x * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 3) M x =
        -c * ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x *
          (2 * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) M x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x) by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [a]; ring)]
    rw [integral_evalLift_mul_sq_deriv (by omega : 1 ≤ 2) u M, mul_neg, neg_mul, neg_neg]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← hM_low, PeriodicSobolev.evalLift_toLower]
  have hterm2 :
      2 * ⟪PeriodicSobolev.toL2 (PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 M₂)),
          PeriodicSobolev.toL2 Z⟫_ℝ =
        -(c * ∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x ^ 2) := by
    let u₂ := PeriodicSobolev.toLower (by omega : 2 ≤ 3) u
    let P := PeriodicSobolev.mul (by omega : 1 ≤ 2) u₂ Mx
    let R := PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) Mx) +
      PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂) Mxx
    have hmul_eq : Z = PeriodicSobolev.toLower (by omega : 0 ≤ 2) (c • P) := by
      have hcongr : Z = zeroOrderMulCont (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (c • u₂))
          (PeriodicSobolev.continuous_evalLift _ _) (PeriodicSobolev.periodic_evalLift _ _)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) Mx) := by
        dsimp only [Z]; rw [hMx_low]
        refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) _
        dsimp only [a, u₂]
        conv_rhs => rw [PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_toLower]
      rw [hcongr, zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 2) (by omega : 1 ≤ 2),
        map_smul, PeriodicSobolev.smul_mul, PeriodicSobolev.mul_toLower, ← map_smul,
        PeriodicSobolev.toLower_toLower]
    have hd0 : PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 M₂) =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) Mxx := by
      rw [(PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) M).symm]
      exact (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) Mx).symm
    have hdP : PeriodicSobolev.derivL 1 (c • P) = c • R := by
      dsimp only [P, R]
      rw [map_smul, PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) u₂ Mx,
        (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm]
    rw [hmul_eq, hd0, PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
      PeriodicSobolev.inner_toL2_derivL_eq Mx (c • P), hdP, map_smul, inner_smul_right,
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)]
    have hsplit :
        2 * ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1) R x =
          (∫ x in (0 : ℝ)..1,
              2 * (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
                PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x ^ 2)) +
            ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x *
              (2 * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x *
                PeriodicSobolev.evalLift (by omega : 1 ≤ 1) Mxx x) := by
      have hc1 : Continuous fun x : ℝ ↦
          2 * (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x ^ 2) :=
        continuous_const.mul ((PeriodicSobolev.continuous_evalLift _ _).mul
          ((PeriodicSobolev.continuous_evalLift _ _).pow 2))
      have hc2 : Continuous fun x : ℝ ↦
          PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x *
            (2 * PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x *
              PeriodicSobolev.evalLift (by omega : 1 ≤ 1) Mxx x) :=
        (PeriodicSobolev.continuous_evalLift _ _).mul
          ((continuous_const.mul (PeriodicSobolev.continuous_evalLift _ _)).mul
            (PeriodicSobolev.continuous_evalLift _ _))
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [R]
      rw [PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_mul,
        PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_toLower,
        PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_toLower,
        PeriodicSobolev.evalLift_toLower]
      ring
    rw [(show 2 * -(c * ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) R x) =
        -(c * (2 * ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) Mx x *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) R x)) by ring),
      hsplit, intervalIntegral.integral_const_mul,
      integral_evalLift_mul_sq_deriv (by omega : 1 ≤ 1) u Mx]
    ring
  rw [hLHS_decomp, mul_add, mul_neg, ← neg_mul, hterm1, hterm2, ← sub_eq_add_neg]

/-- Uniform cubic $H^3$ energy bound for `projModeUp N 2 3 (zeroEqRhs c u)` on finite-mode
elements `u : PeriodicSobolev 1 1 3` (`projMode N 3 u = u`). -/
theorem abs_inner_h3_projModeUp_zeroEqRhs_le :
    ∃ C_E > 0, ∀ (N : ℕ) (c : ℝ) (u : PeriodicSobolev 1 1 3), projMode N 3 u = u →
      |2 * ⟪u, projModeUp N 2 3 (zeroEqRhs c u)⟫_ℝ| ≤ |c| * C_E * ‖u‖ ^ 3 := by
  obtain ⟨C_S, hC_S, hsup⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
  refine ⟨2 * C_S, by positivity, fun N c u hu ↦ ?_⟩
  let U := projModeUp N 3 5 u
  have hU_low : PeriodicSobolev.toLower (by omega : 3 ≤ 5) U = u :=
    (toLower_projModeUp (by omega : 3 ≤ 5) N u).trans hu
  have hid := inner_h3_zeroEqRhs_eq N c U (by rw [hU_low]; exact hu)
  rw [hU_low] at hid
  let Mx := PeriodicSobolev.derivL 2 (PeriodicSobolev.helmholtzL 3 U)
  have hux_bound : ∀ x : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x| ≤
        C_S * ‖u‖ := fun x ↦
    (hsup (PeriodicSobolev.derivL 2 u) x).trans
      (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_derivL_le 2 u) hC_S.le)
  have hm_norm : ‖PeriodicSobolev.toL2 (momentum u)‖ ≤ ‖u‖ :=
    (PeriodicSobolev.norm_toL2_le _).trans
      (by rw [momentum_def, PeriodicSobolev.norm_helmholtzL 1 u])
  have hMx_norm : ‖PeriodicSobolev.toL2 Mx‖ ≤ ‖u‖ := by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2), PeriodicSobolev.toLower_derivL
      (by omega : 0 ≤ 2), toLower_helmholtzL (by omega : 1 ≤ 3) U, hU_low, ← momentum_def]
    exact (PeriodicSobolev.norm_toL2_le _).trans ((PeriodicSobolev.norm_derivL_le 0 _).trans
      (by rw [momentum_def, PeriodicSobolev.norm_helmholtzL 1 u]))
  have hI_bound {k : ℕ} (hk : 1 ≤ k) (v : PeriodicSobolev 1 1 k)
      (hv : ‖PeriodicSobolev.toL2 v‖ ≤ ‖u‖) :
      |∫ x in (0 : ℝ)..1,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
            PeriodicSobolev.evalLift hk v x ^ 2| ≤ C_S * ‖u‖ ^ 3 := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hcf : Continuous fun x : ℝ ↦
        |PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x *
          PeriodicSobolev.evalLift hk v x ^ 2| :=
      ((PeriodicSobolev.continuous_evalLift _ _).mul
        ((PeriodicSobolev.continuous_evalLift _ _).pow 2)).abs
    have hcg : Continuous fun x : ℝ ↦ C_S * ‖u‖ * PeriodicSobolev.evalLift hk v x ^ 2 :=
      continuous_const.mul ((PeriodicSobolev.continuous_evalLift _ _).pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hcf.intervalIntegrable 0 1) (hcg.intervalIntegrable 0 1) fun x _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (PeriodicSobolev.evalLift hk v x))]
        exact mul_le_mul_of_nonneg_right (hux_bound x) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul, integral_evalLift_sq_eq_norm_toL2_sq] at hmono
    exact (hmono.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (mul_nonneg hC_S.le (norm_nonneg u)))).trans_eq (by ring)
  rw [hid]
  refine (abs_sub _ _).trans (by
    rw [abs_mul, abs_mul]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hI_bound (by omega : 1 ≤ 1) (momentum u) hm_norm)
        (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hI_bound (by omega : 1 ≤ 2) Mx hMx_norm)
        (abs_nonneg _))).trans_eq (by ring))

end EnergyIdentity

/-! ### 4. Uniform-Time Galerkin Solutions via Radial-Clamped Picard–Lindelöf -/

section GalerkinExistence

/-- Radial retraction onto the closed ball of radius `R` in a real normed vector space. -/
def ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (v : E) : E :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

/-- Definitional unfolding of `ballRetract`. -/
theorem ballRetract_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (v : E) :
    ballRetract R v = if ‖v‖ ≤ R then v else (R / ‖v‖) • v := by rfl

/-- `ballRetract R` fixes every vector with `‖v‖ ≤ R`. -/
theorem ballRetract_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {v : E} (hv : ‖v‖ ≤ R) : ballRetract R v = v := by
  simp only [ballRetract_def, hv, ↓reduceIte]

/-- `ballRetract R` maps every vector into the closed ball of radius `R` when `0 ≤ R`. -/
theorem norm_ballRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : E) : ‖ballRetract R v‖ ≤ R := by
  rw [ballRetract_def]
  split_ifs with hv
  · exact hv
  · have hv_pos : 0 < ‖v‖ := hR.trans_lt (not_le.1 hv)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

private lemma norm_ballRetract_sub_le_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x y : E} (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
    ‖x - (R / ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
  have hy_pos : 0 < ‖y‖ := hR.trans_lt hy
  have h1R : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.2 ((div_le_one hy_pos).2 hy.le)
  have htail : ‖(1 - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg h1R, sub_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne']
    calc ‖y‖ - R ≤ ‖y‖ - ‖x‖ := sub_le_sub_left hx _
      _ ≤ |‖y‖ - ‖x‖| := le_abs_self _
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev y x
  rw [show x - (R / ‖y‖) • y = (x - y) + (1 - R / ‖y‖) • y by rw [sub_smul, one_smul]; abel]
  exact (norm_add_le _ _).trans (by linarith)

/-- `ballRetract R` is `2`-Lipschitz on the whole normed space for `0 < R`. -/
theorem lipschitzWith_ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (ballRetract (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, ballRetract_def, ballRetract_def]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · exact norm_ballRetract_sub_le_aux hR.le hx (not_le.1 hy)
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_ballRetract_sub_le_aux hR.le hy (not_le.1 hx)
  · have hx_pos : 0 < ‖x‖ := hR.trans (not_le.1 hx)
    have hy_pos : 0 < ‖y‖ := hR.trans (not_le.1 hy)
    have hR_le : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).2 (not_le.1 hx).le
    have hterm1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) hR_le
    have hterm2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        (show R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by
          field_simp [hx_pos.ne', hy_pos.ne']),
        abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hx_pos hy_pos),
        (show R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| by
          field_simp [hx_pos.ne', hy_pos.ne'])]
      exact (mul_le_mul_of_nonneg_right hR_le (abs_nonneg _)).trans
        (by rw [one_mul, ← norm_sub_rev y x]; exact abs_norm_sub_norm_le y x)
    rw [show (R / ‖x‖) • x - (R / ‖y‖) • y = (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y by
      rw [smul_sub, sub_smul]; abel]
    exact (norm_add_le _ _).trans (by linarith)

/-- Canonical energy constant `C_E > 0` witnessing `abs_inner_h3_projModeUp_zeroEqRhs_le`. -/
def galerkinEnergyConst : ℝ := Classical.choose abs_inner_h3_projModeUp_zeroEqRhs_le

/-- Positivity of `galerkinEnergyConst`. -/
theorem galerkinEnergyConst_pos : 0 < galerkinEnergyConst :=
  (Classical.choose_spec abs_inner_h3_projModeUp_zeroEqRhs_le).1

/-- Energy pairing bound instantiated at `galerkinEnergyConst`. -/
theorem abs_inner_h3_projModeUp_zeroEqRhs_le_const (N : ℕ) (c : ℝ)
    (u : PeriodicSobolev 1 1 3) (hu : projMode N 3 u = u) :
    |2 * ⟪u, projModeUp N 2 3 (zeroEqRhs c u)⟫_ℝ| ≤ |c| * galerkinEnergyConst * ‖u‖ ^ 3 :=
  (Classical.choose_spec abs_inner_h3_projModeUp_zeroEqRhs_le).2 N c u hu

/-- Uniform Galerkin existence time $T^*(c, u_0) > 0$ independent of the truncation `N`. -/
def galerkinTime (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) : ℝ :=
  1 / (4 * (|c| + 1) * galerkinEnergyConst * (‖u₀‖ + 1))

/-- Definitional unfolding of `galerkinTime`. -/
theorem galerkinTime_def (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    galerkinTime c u₀ = 1 / (4 * (|c| + 1) * galerkinEnergyConst * (‖u₀‖ + 1)) := by rfl

/-- `galerkinTime c u₀` is strictly positive for all `c` and `u₀`. -/
theorem galerkinTime_pos (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) : 0 < galerkinTime c u₀ := by
  rw [galerkinTime_def]; have hE := galerkinEnergyConst_pos; positivity

/-- Time-reversal symmetry of `galerkinTime`: `galerkinTime (-c) u₀ = galerkinTime c u₀`. -/
theorem galerkinTime_neg (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    galerkinTime (-c) u₀ = galerkinTime c u₀ := by
  simp only [galerkinTime_def, abs_neg]

private lemma mul_galerkinEnergyConst_galerkinTime_le (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) :
    |c| * galerkinEnergyConst * (2 * (‖u₀‖ + 1)) * galerkinTime c u₀ ≤ 1 / 2 := by
  have hE := galerkinEnergyConst_pos
  rw [galerkinTime_def, show |c| * galerkinEnergyConst * (2 * (‖u₀‖ + 1)) *
      (1 / (4 * (|c| + 1) * galerkinEnergyConst * (‖u₀‖ + 1))) = (|c| / (|c| + 1)) * (1 / 2)
    by field_simp [hE.ne', (by positivity : 0 < ‖u₀‖ + 1).ne',
      (by positivity : 0 < |c| + 1).ne']; ring]
  linarith [(div_le_one (by positivity : 0 < |c| + 1)).2 (by linarith [abs_nonneg c])]

private lemma exp_half_lt_four : Real.exp (1 / 2 : ℝ) < 4 := by
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  linarith [(mul_le_mul_of_nonneg_right h1 hexp_pos.le).trans (inv_mul_cancel₀ hexp_pos.ne').le]

/-- Uniform-time existence of Galerkin ODE solutions `u_N` on `[0, galerkinTime c u₀]`
satisfying `u_N 0 = projMode N 3 u₀`, `projMode N 3 (u_N t) = u_N t`, and the uniform bound
`‖u_N t‖ ≤ 2 * (‖u₀‖ + 1)`. -/
theorem exists_galerkin_sol (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ) :
    ∃ uN : ℝ → PeriodicSobolev 1 1 3,
      uN 0 = projMode N 3 u₀ ∧
      (∀ t ∈ Icc 0 (galerkinTime c u₀),
        HasDerivWithinAt uN (projModeUp N 2 3 (zeroEqRhs c (uN t)))
          (Icc 0 (galerkinTime c u₀)) t) ∧
      (∀ t ∈ Icc 0 (galerkinTime c u₀), projMode N 3 (uN t) = uN t) ∧
      (∀ t ∈ Icc 0 (galerkinTime c u₀), ‖uN t‖ ≤ 2 * (‖u₀‖ + 1)) := by
  let R : ℝ := 2 * (‖u₀‖ + 1)
  let T : ℝ := galerkinTime c u₀
  have hR : 0 < R := by positivity
  have hT : 0 < T := galerkinTime_pos c u₀
  let F : PeriodicSobolev 1 1 3 → PeriodicSobolev 1 1 3 :=
    fun v ↦ projModeUp N 2 3 (zeroEqRhs c (ballRetract R v))
  let C_N : ℝ := (1 + (2 * Real.pi * (N : ℝ)) ^ 2) ^ 3
  have hC_N : 0 ≤ C_N := by positivity
  obtain ⟨C₀, hC₀, hnorm_rhs⟩ := exists_const_norm_zeroEqRhs_le
  obtain ⟨L_R, hL_R, hlip_rhs⟩ := exists_const_zeroEqRhs_lipschitzOn R hR.le
  let M_F : ℝ := C_N * (|c| * C₀ * R ^ 2)
  have hM_F : 0 ≤ M_F := by positivity
  let K_F : ℝ := C_N * (|c| * L_R * 2)
  have hK_F : 0 ≤ K_F := by positivity
  have hF_bd : ∀ v : PeriodicSobolev 1 1 3, ‖F v‖ ≤ M_F := fun v ↦
    (norm_projModeUp_le N 2 3 _).trans (mul_le_mul_of_nonneg_left ((hnorm_rhs c _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_ballRetract_le hR.le v) 2) (by positivity))) hC_N)
  have hF_lip : LipschitzWith ⟨K_F, hK_F⟩ F := LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hlip_rhs c (ballRetract R v₁) (ballRetract R v₂)
      (norm_ballRetract_le hR.le v₁) (norm_ballRetract_le hR.le v₂)
    have h2 : ‖ballRetract R v₁ - ballRetract R v₂‖ ≤ 2 * ‖v₁ - v₂‖ := by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using
        (lipschitzWith_ballRetract hR).dist_le_mul v₁ v₂
    dsimp only [F]; rw [← map_sub]
    exact (norm_projModeUp_le N 2 3 _).trans ((mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC_N).trans_eq
      (by change _ = K_F * ‖v₁ - v₂‖; dsimp only [K_F]; ring))
  have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := 0) (tmax := T)
      ⟨0, ⟨le_rfl, hT.le⟩⟩ (projMode N 3 u₀) ⟨M_F * T, mul_nonneg hM_F hT.le⟩ 0
      ⟨M_F, hM_F⟩ ⟨K_F, hK_F⟩ := by
    refine IsPicardLindelof.of_time_independent (fun v _ ↦ hF_bd v) hF_lip.lipschitzOnWith ?_
    simp only [NNReal.coe_zero, sub_zero, max_eq_left hT.le]; exact le_rfl
  obtain ⟨α, hα0, hα_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_cont : ContinuousOn α (Icc 0 T) := HasDerivWithinAt.continuousOn hα_deriv
  have hproj_inv : ∀ t ∈ Icc 0 T, projMode N 3 (α t) = α t := by
    have hα_r : ∀ t ∈ Ico 0 T, HasDerivWithinAt α (F (α t)) (Ici t) t := fun t ht ↦
      (hα_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ico_mem_nhdsGE ht.2) fun x hx ↦ ⟨ht.1.trans hx.1, hx.2.le⟩)
    have hp_r : ∀ t ∈ Ico 0 T,
        HasDerivWithinAt (fun τ ↦ projMode N 3 (α τ)) (F (α t)) (Ici t) t := fun t ht ↦ by
      have hp := (projMode N 3).hasFDerivAt.comp_hasDerivWithinAt t (hα_r t ht)
      simpa only [Function.comp_def, show projMode N 3 (F (α t)) = F (α t) from
        projMode_projModeUp N 2 3 _] using hp
    exact ODE_solution_unique (K := 0) (v := fun t _ ↦ F (α t))
      (fun t ↦ LipschitzWith.const (F (α t)))
      ((projMode N 3).continuous.comp_continuousOn hα_cont) hp_r hα_cont hα_r
      (by simp only [hα0, projMode_idem])
  have hlt_R : ∀ t ∈ Icc 0 T, ‖α t‖ < R := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T | R ≤ ‖α t‖}
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S :=
      (hα_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem hnot hS_bdd
    have ht₁_Icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have ht₁_R : R ≤ ‖α t₁‖ := ht₁_mem.2
    have h0_lt_R : ‖α 0‖ < R := by
      rw [hα0]
      exact (norm_projMode_le N 3 u₀).trans_lt (by dsimp only [R]; linarith [norm_nonneg u₀])
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦ by rw [← h0] at ht₁_R; linarith
    have hlt_before : ∀ s ∈ Ico 0 t₁, ‖α s‖ < R := fun s hs ↦ by
      by_contra hge
      exact (notMem_of_lt_csInf hs.2 hS_bdd) ⟨⟨hs.1, hs.2.le.trans ht₁_Icc.2⟩, not_lt.1 hge⟩
    have hle_until : ∀ s ∈ Icc 0 t₁, ‖α s‖ ≤ R := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hslt
      · have hnhds : 𝓝[<] t₁ ≤ 𝓝[Icc 0 T] t₁ := nhdsWithin_le_iff.2
          (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans ht₁_Icc.2⟩)
        exact le_of_tendsto ((hα_cont.norm t₁ ht₁_Icc).tendsto.mono_left hnhds)
          (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun _ hx ↦ (hlt_before _ ⟨hx.1.le, hx.2⟩).le)
      · exact (hlt_before s ⟨hs.1, hslt⟩).le
    let φ : ℝ → ℝ := fun s ↦ ‖α s‖ ^ 2
    let K_G : ℝ := |c| * galerkinEnergyConst * R
    have hK_G : 0 ≤ K_G := mul_nonneg (mul_nonneg (abs_nonneg c) galerkinEnergyConst_pos.le) hR.le
    have hsub_t₁ : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁_Icc.2
    have hφ_cont : ContinuousOn φ (Icc 0 t₁) := (hα_cont.mono hsub_t₁).norm.pow 2
    have hφ'_cont : ContinuousOn (fun s ↦ 2 * ⟪α s, F (α s)⟫_ℝ) (Icc 0 t₁) :=
      continuousOn_const.mul ((hα_cont.mono hsub_t₁).inner
        (hF_lip.continuous.comp_continuousOn (hα_cont.mono hsub_t₁)))
    have hφ_ineq : ∀ s ∈ Icc 0 t₁, 2 * ⟪α s, F (α s)⟫_ℝ ≤ K_G * φ s := fun s hs ↦ by
      rw [(show F (α s) = projModeUp N 2 3 (zeroEqRhs c (α s)) from by
        dsimp only [F]; rw [ballRetract_of_norm_le (hle_until s hs)])]
      refine (le_abs_self _).trans ((abs_inner_h3_projModeUp_zeroEqRhs_le_const N c (α s)
        (hproj_inv s (hsub_t₁ hs))).trans ?_)
      rw [show |c| * galerkinEnergyConst * ‖α s‖ ^ 3 = |c| * galerkinEnergyConst * ‖α s‖ * φ s by
        dsimp only [φ]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle_until s hs)
        (mul_nonneg (abs_nonneg c) galerkinEnergyConst_pos.le)) (sq_nonneg _)
    have hgr_hyp : ∀ t ∈ Icc 0 t₁, φ t ≤ φ 0 + K_G * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
      have hsub_t : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
      have hftc : ∫ s in (0 : ℝ)..t, 2 * ⟪α s, F (α s)⟫_ℝ = φ t - φ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hφ_cont.mono hsub_t)
          (fun x hx ↦ ((((hα_deriv x (hsub_t₁ (hsub_t (Ioo_subset_Icc_self hx)))).mono
            hsub_t₁).norm_sq).hasDerivAt
            (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt)
          ((hφ'_cont.mono hsub_t).intervalIntegrable_of_Icc ht.1)
      have hmono :
          ∫ s in (0 : ℝ)..t, 2 * ⟪α s, F (α s)⟫_ℝ ≤ ∫ s in (0 : ℝ)..t, K_G * φ s :=
        intervalIntegral.integral_mono_on ht.1
          ((hφ'_cont.mono hsub_t).intervalIntegrable_of_Icc ht.1)
          ((continuousOn_const.mul (hφ_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1)
          fun s hs ↦ hφ_ineq s (hsub_t hs)
      rw [hftc, intervalIntegral.integral_const_mul] at hmono; linarith
    have hpow_le : K_G * (t₁ - 0) ≤ 1 / 2 := by
      rw [show K_G * (t₁ - 0) = |c| * galerkinEnergyConst * R * t₁ by dsimp only [K_G]; ring]
      exact (mul_le_mul_of_nonneg_left ht₁_Icc.2 hK_G).trans
        (mul_galerkinEnergyConst_galerkinTime_le c u₀)
    have hφ0_le : φ 0 ≤ (‖u₀‖ + 1) ^ 2 := by
      dsimp only [φ]; rw [hα0]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_projMode_le N 3 u₀).trans (by linarith)) 2
    have h1 : R ^ 2 ≤ φ 0 * Real.exp (K_G * (t₁ - 0)) := (pow_le_pow_left₀ hR.le ht₁_R 2).trans
      (TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_G hgr_hyp t₁ ⟨ht₁_pos.le, le_rfl⟩)
    exact lt_irrefl (R ^ 2) (((h1.trans (mul_le_mul hφ0_le (Real.exp_le_exp.2 hpow_le)
      (Real.exp_pos _).le (by positivity))).trans_lt
      (mul_lt_mul_of_pos_left exp_half_lt_four (by positivity))).trans_eq
      (by dsimp only [R]; ring))
  refine ⟨α, hα0, fun t ht ↦ ?_, hproj_inv, fun t ht ↦ (hlt_R t ht).le⟩
  rw [← (show F (α t) = projModeUp N 2 3 (zeroEqRhs c (α t)) from by
    dsimp only [F]; rw [ballRetract_of_norm_le (hlt_R t ht).le])]
  exact hα_deriv t ht

/-- Canonical Galerkin approximant $u_N : \mathbb{R} \to H^3(\mathbb{S})$ for `(2.2.1)` on
`[0, galerkinTime c u₀]`. -/
def galerkinSol (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ) : ℝ → PeriodicSobolev 1 1 3 :=
  Classical.choose (exists_galerkin_sol c u₀ N)

/-- Initial condition `galerkinSol c u₀ N 0 = projMode N 3 u₀`. -/
@[simp]
theorem galerkinSol_zero (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ) :
    galerkinSol c u₀ N 0 = projMode N 3 u₀ :=
  (Classical.choose_spec (exists_galerkin_sol c u₀ N)).1

/-- Differential equation satisfied by `galerkinSol c u₀ N` on `[0, galerkinTime c u₀]`. -/
theorem hasDerivWithinAt_galerkinSol (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 (galerkinTime c u₀)) :
    HasDerivWithinAt (galerkinSol c u₀ N)
      (projModeUp N 2 3 (zeroEqRhs c (galerkinSol c u₀ N t)))
      (Icc 0 (galerkinTime c u₀)) t :=
  (Classical.choose_spec (exists_galerkin_sol c u₀ N)).2.1 t ht

/-- Spectral invariance `projMode N 3 (galerkinSol c u₀ N t) = galerkinSol c u₀ N t` on
`[0, galerkinTime c u₀]`. -/
theorem projMode_galerkinSol (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 (galerkinTime c u₀)) :
    projMode N 3 (galerkinSol c u₀ N t) = galerkinSol c u₀ N t :=
  (Classical.choose_spec (exists_galerkin_sol c u₀ N)).2.2.1 t ht

/-- Uniform $H^3$ ball bound `‖galerkinSol c u₀ N t‖ ≤ 2 * (‖u₀‖ + 1)` on
`[0, galerkinTime c u₀]`. -/
theorem norm_galerkinSol_le (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 (galerkinTime c u₀)) :
    ‖galerkinSol c u₀ N t‖ ≤ 2 * (‖u₀‖ + 1) :=
  (Classical.choose_spec (exists_galerkin_sol c u₀ N)).2.2.2 t ht

/-- Continuity of `galerkinSol c u₀ N` on `[0, galerkinTime c u₀]`. -/
theorem continuousOn_galerkinSol (c : ℝ) (u₀ : PeriodicSobolev 1 1 3) (N : ℕ) :
    ContinuousOn (galerkinSol c u₀ N) (Icc 0 (galerkinTime c u₀)) :=
  HasDerivWithinAt.continuousOn fun _ ht ↦ hasDerivWithinAt_galerkinSol c u₀ N ht

end GalerkinExistence

end Papers.arxiv_2202_07110
