module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12267.ChannelModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scenario 3 IRC-SIC NOMA Multi-Access Scheme

Formalizes the multi-sensor multi-channel NOMA scheme with interference rejection combining (IRC)
and multi-round successive interference cancellation (SIC), under standard Lean axioms.

## Main declarations

* `Noma3Action`: continuous per-sensor multi-channel transmit power allocation under sum budget
  $P_{\max}$.
* `noma3SignalVec`, `ircInterfCov`, `isHermitian_ircInterfCov`, `posDef_ircInterfCov`,
  `isUnit_ircInterfCov`: effective channel-signal vectors and colored interference covariance.
* `ircCombiner`, `ircSinr`, `ircSinr_nonneg`, `ircSinr_le_sq_norm_div`,
  `ircSinr_le_bestChannelGain`, `ircSinr_empty_of_others_zero`: linear IRC combiner, post-IRC
  SINR, noise-floor bound, and single-sensor best-channel benchmark bound.
* `ircSicGreedyPick`, `ircSicRemSet`, `ircSicRoundData`, `ircSicRoundSinr`, `ircSicRoundOf`,
  `noma3FailProb`, `psiEntry_le_noma3FailProb`, `noma3SingleAction`,
  `noma3FailProb_noma3SingleAction`: multi-round greedy IRC-SIC schedule, decoding failure
  probability, domination by `psiEntry`, and achievability by `noma3SingleAction`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12267

open scoped ComplexOrder Matrix

/-! ### 1. Scenario 3 power allocation -/

/-- Continuous power allocation action for `N` sensors across `M` channels under a per-sensor sum
power budget `Pmax`. -/
@[ext]
structure Noma3Action (N M : ℕ) (Pmax : ℝ) where
  /-- Transmit power `power n m` of sensor `n` on channel `m`. -/
  power : Fin N → Fin M → ℝ
  /-- Every allocated transmit power is nonnegative. -/
  power_nonneg : ∀ n m, 0 ≤ power n m
  /-- Each sensor's total transmit power across all channels is at most `Pmax`. -/
  power_sum_le : ∀ n, ∑ m : Fin M, power n m ≤ Pmax

namespace Noma3Action

/-- Every per-channel transmit power entry is bounded above by `Pmax`. -/
@[simp]
theorem power_le {N M : ℕ} {Pmax : ℝ} (a : Noma3Action N M Pmax) (n : Fin N) (m : Fin M) :
    a.power n m ≤ Pmax :=
  (Finset.single_le_sum (fun k _ ↦ a.power_nonneg n k) (Finset.mem_univ m)).trans
    (a.power_sum_le n)

end Noma3Action

/-! ### 2. Signal vector and colored interference covariance matrix -/

section InterferenceCovariance

variable {N M : ℕ} {Pmax : ℝ} {G : Type*}

/-- Effective complex signal vector $\sqrt{\mathbf{p}_n^{\mathrm{tx}}} \odot \mathbf{g}_n$. -/
def noma3SignalVec (a : Noma3Action N M Pmax) (coeff : G → ℂ) (g : Fin N → Fin M → G)
    (n : Fin N) (m : Fin M) : ℂ :=
  ((Real.sqrt (a.power n m) : ℝ) : ℂ) * coeff (g n m)

/-- Definitional equality for `noma3SignalVec`. -/
theorem noma3SignalVec_def (a : Noma3Action N M Pmax) (coeff : G → ℂ) (g : Fin N → Fin M → G)
    (n : Fin N) : noma3SignalVec a coeff g n =
      fun m ↦ ((Real.sqrt (a.power n m) : ℝ) : ℂ) * coeff (g n m) := by rfl

/-- Coordinatewise evaluation of `noma3SignalVec`. -/
@[simp]
theorem noma3SignalVec_apply (a : Noma3Action N M Pmax) (coeff : G → ℂ) (g : Fin N → Fin M → G)
    (n : Fin N) (m : Fin M) :
    noma3SignalVec a coeff g n m = ((Real.sqrt (a.power n m) : ℝ) : ℂ) * coeff (g n m) := by rfl

/-- Squared Euclidean magnitude of an entry of `noma3SignalVec`. -/
theorem norm_sq_noma3SignalVec (a : Noma3Action N M Pmax) (coeff : G → ℂ) (g : Fin N → Fin M → G)
    (n : Fin N) (m : Fin M) :
    ‖noma3SignalVec a coeff g n m‖ ^ 2 = a.power n m * ‖coeff (g n m)‖ ^ 2 := by
  rw [noma3SignalVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (a.power_nonneg n m)]

/-- A sensor with zero allocated power on every channel produces the zero signal vector. -/
theorem noma3SignalVec_eq_zero_of_power_eq_zero (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) (hzero : ∀ m, a.power n m = 0) :
    noma3SignalVec a coeff g n = 0 := by ext m; simp [noma3SignalVec_apply, hzero m]

section Cov

variable (σSq : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
  (g : Fin N → Fin M → G) (I : Finset (Fin N))

/-- Colored interference-plus-noise covariance matrix
$\sigma^2 \mathbf{I}_M + \sum_{i \in I} \mathbf{h}_i \mathbf{h}_i^{\mathrm{H}}$. -/
def ircInterfCov : Matrix (Fin M) (Fin M) ℂ :=
  ((σSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
    ∑ i ∈ I, Matrix.vecMulVec (noma3SignalVec a coeff g i) (star (noma3SignalVec a coeff g i))

/-- Definitional equality for `ircInterfCov`. -/
theorem ircInterfCov_def : ircInterfCov σSq a coeff g I =
    ((σSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
      ∑ i ∈ I, Matrix.vecMulVec (noma3SignalVec a coeff g i)
        (star (noma3SignalVec a coeff g i)) := by rfl

/-- Entrywise evaluation of `ircInterfCov`. -/
@[simp]
theorem ircInterfCov_apply (i j : Fin M) : ircInterfCov σSq a coeff g I i j =
    (if i = j then ((σSq : ℝ) : ℂ) else 0) +
      ∑ k ∈ I, noma3SignalVec a coeff g k i * star (noma3SignalVec a coeff g k j) := by
  rw [ircInterfCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.vecMulVec_apply, Pi.star_apply]

/-- The interference-plus-noise covariance matrix `ircInterfCov` is always Hermitian. -/
theorem isHermitian_ircInterfCov : (ircInterfCov σSq a coeff g I).IsHermitian := by
  rw [ircInterfCov_def]
  refine Matrix.IsHermitian.add ?_ (Matrix.posSemidef_sum I fun i _ ↦
    Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  change IsSelfAdjoint (((σSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) Matrix.isHermitian_one

private lemma dotProduct_mulVec_vecMulVec_self_star {m : Type*} [Fintype m] (v x : m → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1, Matrix.star_dotProduct x v, Complex.star_def, mul_comm, Complex.mul_conj',
    Complex.ofReal_pow]

/-- Real-part quadratic form identity for `ircInterfCov`. -/
theorem re_dotProduct_mulVec_ircInterfCov (x : Fin M → ℂ) :
    (star x ⬝ᵥ (ircInterfCov σSq a coeff g I *ᵥ x)).re = σSq * (∑ m : Fin M, ‖x m‖ ^ 2) +
      ∑ i ∈ I, ‖star (noma3SignalVec a coeff g i) ⬝ᵥ x‖ ^ 2 := by
  have hdot : star x ⬝ᵥ x = ((∑ m : Fin M, ‖x m‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hnoise : (star x ⬝ᵥ ((((σSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ x)).re =
      σSq * (∑ m : Fin M, ‖x m‖ ^ 2) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [ircInterfCov_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hnoise]
  congr 1; rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dotProduct_mulVec_vecMulVec_self_star, Complex.ofReal_re]

end Cov

/-- When noise power `σSq > 0`, `ircInterfCov` is positive definite. -/
theorem posDef_ircInterfCov {σSq : ℝ} (hσ : 0 < σSq) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (I : Finset (Fin N)) : (ircInterfCov σSq a coeff g I).PosDef := by
  rw [ircInterfCov_def, Matrix.smul_one_eq_diagonal]
  exact (Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hσ).add_posSemidef
    (Matrix.posSemidef_sum I fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star _)

/-- When noise power `σSq > 0`, `ircInterfCov` is invertible. -/
theorem isUnit_ircInterfCov {σSq : ℝ} (hσ : 0 < σSq) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (I : Finset (Fin N)) : IsUnit (ircInterfCov σSq a coeff g I) :=
  (posDef_ircInterfCov hσ a coeff g I).isUnit

end InterferenceCovariance

/-! ### 3. IRC combiner and SINR bounds -/

section IrcSinr

variable {N M : ℕ} {Pmax : ℝ} {G : Type*}

section SinrDefs

variable (σSq : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
  (g : Fin N → Fin M → G) (n : Fin N) (I : Finset (Fin N))

/-- Optimal linear IRC combining vector $\mathbf{h}_n^{\mathrm{H}} \mathbf{R}_n^{-1}$. -/
def ircCombiner : Fin M → ℂ :=
  star (noma3SignalVec a coeff g n) ᵥ* (ircInterfCov σSq a coeff g I)⁻¹

/-- Definitional equality for `ircCombiner`. -/
theorem ircCombiner_def : ircCombiner σSq a coeff g n I =
    star (noma3SignalVec a coeff g n) ᵥ* (ircInterfCov σSq a coeff g I)⁻¹ := by rfl

/-- Coordinatewise evaluation of `ircCombiner`. -/
@[simp]
theorem ircCombiner_apply (m : Fin M) : ircCombiner σSq a coeff g n I m =
    (star (noma3SignalVec a coeff g n) ᵥ* (ircInterfCov σSq a coeff g I)⁻¹) m := by rfl

/-- Post-IRC SINR $\mathbf{h}_n^{\mathrm{H}} \mathbf{R}_n^{-1} \mathbf{h}_n$. -/
def ircSinr : ℝ :=
  (star (noma3SignalVec a coeff g n) ⬝ᵥ
    ((ircInterfCov σSq a coeff g I)⁻¹ *ᵥ noma3SignalVec a coeff g n)).re

/-- Definitional equality for `ircSinr`. -/
theorem ircSinr_def : ircSinr σSq a coeff g n I = (star (noma3SignalVec a coeff g n) ⬝ᵥ
    ((ircInterfCov σSq a coeff g I)⁻¹ *ᵥ noma3SignalVec a coeff g n)).re := by rfl

/-- Evaluation lemma for `ircSinr`. -/
@[simp]
theorem ircSinr_apply : ircSinr σSq a coeff g n I = (star (noma3SignalVec a coeff g n) ⬝ᵥ
    ((ircInterfCov σSq a coeff g I)⁻¹ *ᵥ noma3SignalVec a coeff g n)).re := by rfl

/-- Combining the signal vector with `ircCombiner` yields `ircSinr`. -/
theorem ircCombiner_dotProduct_signalVec :
    (ircCombiner σSq a coeff g n I ⬝ᵥ noma3SignalVec a coeff g n).re =
      ircSinr σSq a coeff g n I := by
  rw [ircCombiner_def, ← Matrix.dotProduct_mulVec, ircSinr_def]

/-- A sensor with zero transmit power on all channels has zero post-IRC SINR. -/
theorem ircSinr_zero_of_zero_power (hzero : ∀ m, a.power n m = 0) :
    ircSinr σSq a coeff g n I = 0 := by
  rw [ircSinr_def, noma3SignalVec_eq_zero_of_power_eq_zero a coeff g n hzero]; simp

end SinrDefs

/-- Post-IRC SINR is nonnegative when `σSq > 0`. -/
theorem ircSinr_nonneg {σSq : ℝ} (hσ : 0 < σSq) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) (I : Finset (Fin N)) : 0 ≤ ircSinr σSq a coeff g n I := by
  rw [ircSinr_def]
  exact (posDef_ircInterfCov hσ a coeff g I).inv.posSemidef.re_dotProduct_nonneg _

/-- Noise-floor upper bound on post-IRC SINR: `ircSinr ≤ (∑ m, ‖h_n m‖^2) / σ^2`. -/
theorem ircSinr_le_sq_norm_div {σSq : ℝ} (hσ : 0 < σSq) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) (I : Finset (Fin N)) :
    ircSinr σSq a coeff g n I ≤ (∑ m : Fin M, ‖noma3SignalVec a coeff g n m‖ ^ 2) / σSq := by
  let R := ircInterfCov σSq a coeff g I; let h := noma3SignalVec a coeff g n
  let v := R⁻¹ *ᵥ h; let S_h : ℝ := ∑ m : Fin M, ‖h m‖ ^ 2
  let S_v : ℝ := ∑ m : Fin M, ‖v m‖ ^ 2; let val : ℝ := ircSinr σSq a coeff g n I
  change val ≤ S_h / σSq
  have hRv : R *ᵥ v = h := by
    let _ := (isUnit_ircInterfCov hσ a coeff g I).invertible
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hval_eq : val = (star v ⬝ᵥ (R *ᵥ v)).re := by
    have hdot : star h ⬝ᵥ v = star v ⬝ᵥ (R *ᵥ v) := by
      rw [← hRv, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        (isHermitian_ircInterfCov σSq a coeff g I).eq]
    dsimp [val]; rw [ircSinr_def]; exact congrArg Complex.re hdot
  have hlower : σSq * S_v ≤ val := by
    rw [hval_eq, re_dotProduct_mulVec_ircInterfCov]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hval_nn : 0 ≤ val := ircSinr_nonneg hσ a coeff g n I
  have hS_h_nn : 0 ≤ S_h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hre : val ≤ ‖star h ⬝ᵥ v‖ := by dsimp [val]; rw [ircSinr_def]; exact Complex.re_le_norm _
  have hcs_sum : val ≤ ∑ m : Fin M, ‖h m‖ * ‖v m‖ := hre.trans <|
    (norm_sum_le Finset.univ fun m ↦ star (h m) * v m).trans_eq <|
      Finset.sum_congr rfl fun m _ ↦ by rw [norm_mul, Complex.star_def, Complex.norm_conj]
  have hcs_sq : val ^ 2 ≤ S_h * S_v := (pow_le_pow_left₀ hval_nn hcs_sum 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖h m‖) (fun m ↦ ‖v m‖))
  have hquad : σSq * val ^ 2 ≤ S_h * val := (mul_le_mul_of_nonneg_left hcs_sq hσ.le).trans
    ((by ring : σSq * (S_h * S_v) = S_h * (σSq * S_v)).le.trans
      (mul_le_mul_of_nonneg_left hlower hS_h_nn))
  rcases eq_or_lt_of_le hval_nn with hzero | hpos
  · rw [← hzero]; exact div_nonneg hS_h_nn hσ.le
  · have hmul : (σSq * val) * val ≤ S_h * val := by
      linarith [show (σSq * val) * val = σSq * val ^ 2 by ring]
    exact (le_div_iff₀ hσ).mpr ((mul_comm val σSq).symm ▸ le_of_mul_le_mul_right hmul hpos)

/-- Post-IRC SINR is bounded above by the single-sensor best-channel SNR. -/
theorem ircSinr_le_bestChannelGain [NeZero M] {σSq : ℝ} (hσ : 0 < σSq) {coeff : G → ℂ}
    {gain : G → ℝ} (hcoeff : ∀ s, ‖coeff s‖ ^ 2 = gain s) (hgain : ∀ s, 0 ≤ gain s)
    (a : Noma3Action N M Pmax) (g : Fin N → Fin M → G) (n : Fin N) (I : Finset (Fin N)) :
    ircSinr σSq a coeff g n I ≤ bestChannelGain gain (g n) * Pmax / σSq := by
  have hsum : ∑ m : Fin M, ‖noma3SignalVec a coeff g n m‖ ^ 2 ≤
      bestChannelGain gain (g n) * Pmax := by
    simp_rw [norm_sq_noma3SignalVec, hcoeff]
    calc ∑ m : Fin M, a.power n m * gain (g n m)
        ≤ ∑ m : Fin M, a.power n m * bestChannelGain gain (g n) := Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (le_bestChannelGain gain (g n) m) (a.power_nonneg n m)
      _ = (∑ m : Fin M, a.power n m) * bestChannelGain gain (g n) := by rw [Finset.sum_mul]
      _ ≤ bestChannelGain gain (g n) * Pmax := mul_comm Pmax _ ▸
          mul_le_mul_of_nonneg_right (a.power_sum_le n) (bestChannelGain_nonneg hgain (g n))
  exact (ircSinr_le_sq_norm_div hσ a coeff g n I).trans (div_le_div_of_nonneg_right hsum hσ.le)

/-- When every interfering sensor in `I` has zero transmit power, `ircInterfCov` collapses to
`σ² I_M`. -/
theorem ircInterfCov_eq_smul_one_of_zero (σSq : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (I : Finset (Fin N)) (hI : ∀ i ∈ I, a.power i = 0) :
    ircInterfCov σSq a coeff g I = ((σSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [ircInterfCov_def, Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
  simp [noma3SignalVec_eq_zero_of_power_eq_zero a coeff g i fun m ↦ congrFun (hI i hi) m]

/-- When all sensors in `I` are inactive, `ircSinr` equals the matched-filter AWGN SNR. -/
theorem ircSinr_empty_of_others_zero {σSq : ℝ} (hσ : 0 < σSq) {coeff : G → ℂ} {gain : G → ℝ}
    (hcoeff : ∀ s, ‖coeff s‖ ^ 2 = gain s) (a : Noma3Action N M Pmax) (g : Fin N → Fin M → G)
    (n : Fin N) (I : Finset (Fin N)) (hI : ∀ i ∈ I, a.power i = 0) :
    ircSinr σSq a coeff g n I = (∑ m : Fin M, a.power n m * gain (g n m)) / σSq := by
  have hcov : ircInterfCov σSq a coeff g I = Matrix.diagonal (fun _ : Fin M ↦ ((σSq : ℝ) : ℂ)) :=
    (ircInterfCov_eq_smul_one_of_zero σSq a coeff g I hI).trans (Matrix.smul_one_eq_diagonal _)
  have hinv : (ircInterfCov σSq a coeff g I)⁻¹ =
      Matrix.diagonal (fun _ : Fin M ↦ ((σSq⁻¹ : ℝ) : ℂ)) := by
    rw [hcov]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; simp [hσ.ne']
  have hmul : Matrix.diagonal (fun _ : Fin M ↦ ((σSq⁻¹ : ℝ) : ℂ)) *ᵥ
      noma3SignalVec a coeff g n = ((σSq⁻¹ : ℝ) : ℂ) • noma3SignalVec a coeff g n := by
    ext m; simp [Matrix.mulVec_diagonal]
  have hdot : star (noma3SignalVec a coeff g n) ⬝ᵥ noma3SignalVec a coeff g n =
      ((∑ m : Fin M, a.power n m * gain (g n m) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, norm_sq_noma3SignalVec, hcoeff]
  rw [ircSinr_def, hinv, hmul, dotProduct_smul, smul_eq_mul, hdot, ← Complex.ofReal_mul,
    Complex.ofReal_re, inv_mul_eq_div]

/-- With no interfering sensors (`I = ∅`), `ircSinr` equals the matched-filter AWGN SNR. -/
theorem ircSinr_empty {σSq : ℝ} (hσ : 0 < σSq) {coeff : G → ℂ} {gain : G → ℝ}
    (hcoeff : ∀ s, ‖coeff s‖ ^ 2 = gain s) (a : Noma3Action N M Pmax) (g : Fin N → Fin M → G)
    (n : Fin N) : ircSinr σSq a coeff g n ∅ = (∑ m : Fin M, a.power n m * gain (g n m)) / σSq :=
  ircSinr_empty_of_others_zero hσ hcoeff a g n ∅ (by simp)

end IrcSinr

/-! ### 4. Multi-round greedy IRC-SIC decoding and failure probability -/

section Schedule

variable {N M : ℕ} {Pmax : ℝ} {G : Type*}
  (σSq : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ) (g : Fin N → Fin M → G)

/-- Greedy per-round IRC-SIC sensor selection on a nonempty undecoded set `S`. -/
def ircSicGreedyPick (S : Finset (Fin N)) (hS : S.Nonempty) : Fin N :=
  Classical.choose
    (Finset.exists_max_image S (fun n ↦ ircSinr σSq a coeff g n (S.erase n)) hS)

/-- Definitional equality for `ircSicGreedyPick`. -/
theorem ircSicGreedyPick_def (S : Finset (Fin N)) (hS : S.Nonempty) :
    ircSicGreedyPick σSq a coeff g S hS = Classical.choose
      (Finset.exists_max_image S (fun n ↦ ircSinr σSq a coeff g n (S.erase n)) hS) := by rfl

/-- The sensor selected by `ircSicGreedyPick` belongs to `S`. -/
theorem ircSicGreedyPick_mem (S : Finset (Fin N)) (hS : S.Nonempty) :
    ircSicGreedyPick σSq a coeff g S hS ∈ S :=
  (Classical.choose_spec
    (Finset.exists_max_image S (fun n ↦ ircSinr σSq a coeff g n (S.erase n)) hS)).1

/-- Every sensor in `S` has post-IRC SINR at most that of `ircSicGreedyPick`. -/
theorem le_ircSicGreedyPick (S : Finset (Fin N)) (hS : S.Nonempty) {n : Fin N} (hn : n ∈ S) :
    ircSinr σSq a coeff g n (S.erase n) ≤ ircSinr σSq a coeff g
      (ircSicGreedyPick σSq a coeff g S hS) (S.erase (ircSicGreedyPick σSq a coeff g S hS)) :=
  (Classical.choose_spec
    (Finset.exists_max_image S (fun k ↦ ircSinr σSq a coeff g k (S.erase k)) hS)).2 n hn

/-- If `n₀ ∈ S` strictly beats every other `i ∈ S`, then `ircSicGreedyPick` equals `n₀`. -/
theorem ircSicGreedyPick_eq_of_strict_max (S : Finset (Fin N)) (hS : S.Nonempty) {n₀ : Fin N}
    (hn₀ : n₀ ∈ S) (hmax : ∀ i ∈ S, i ≠ n₀ →
      ircSinr σSq a coeff g i (S.erase i) < ircSinr σSq a coeff g n₀ (S.erase n₀)) :
    ircSicGreedyPick σSq a coeff g S hS = n₀ := by
  by_contra hne
  exact (hmax _ (ircSicGreedyPick_mem σSq a coeff g S hS) hne).not_ge
    (le_ircSicGreedyPick σSq a coeff g S hS hn₀)

/-- Remaining undecoded sensor index set at the beginning of greedy IRC-SIC round `k`. -/
def ircSicRemSet : ℕ → Finset (Fin N)
  | 0 => Finset.univ
  | k + 1 => if h : (ircSicRemSet k).Nonempty then
      (ircSicRemSet k).erase (ircSicGreedyPick σSq a coeff g _ h) else ∅

/-- At round `0`, all sensors remain undecoded. -/
@[simp]
theorem ircSicRemSet_zero : ircSicRemSet σSq a coeff g 0 = Finset.univ := by rfl

/-- Successor transition of `ircSicRemSet`. -/
@[simp]
theorem ircSicRemSet_succ (k : ℕ) : ircSicRemSet σSq a coeff g (k + 1) =
    if h : (ircSicRemSet σSq a coeff g k).Nonempty then
      (ircSicRemSet σSq a coeff g k).erase (ircSicGreedyPick σSq a coeff g _ h) else ∅ := by rfl

/-- `ircSicRemSet` is antitone in the round index. -/
theorem ircSicRemSet_antitone : Antitone (ircSicRemSet σSq a coeff g) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [ircSicRemSet_succ]; split_ifs with h
    exacts [Finset.erase_subset _ _, Finset.empty_subset _]

/-- Cardinality of `ircSicRemSet` at round `k`. -/
theorem ircSicRemSet_card (k : ℕ) : (ircSicRemSet σSq a coeff g k).card = N - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ircSicRemSet_succ]; split_ifs with h
    · rw [Finset.card_erase_of_mem (ircSicGreedyPick_mem _ _ _ _ _ h), ih]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty] at ih
      rw [Finset.card_empty]; omega

/-- Round-`k` decoded sensor and its post-IRC SINR, or `none` once all sensors are decoded. -/
def ircSicRoundData (k : ℕ) : Option (Fin N × ℝ) :=
  if h : (ircSicRemSet σSq a coeff g k).Nonempty then
    let p := ircSicGreedyPick σSq a coeff g (ircSicRemSet σSq a coeff g k) h
    some (p, ircSinr σSq a coeff g p ((ircSicRemSet σSq a coeff g k).erase p))
  else none

/-- Definitional equality for `ircSicRoundData`. -/
theorem ircSicRoundData_def (k : ℕ) : ircSicRoundData σSq a coeff g k =
    if h : (ircSicRemSet σSq a coeff g k).Nonempty then
      let p := ircSicGreedyPick σSq a coeff g (ircSicRemSet σSq a coeff g k) h
      some (p, ircSinr σSq a coeff g p ((ircSicRemSet σSq a coeff g k).erase p))
    else none := by rfl

/-- For `k < N`, `ircSicRoundData` returns `some (p, γ)` for the greedy sensor `p`. -/
theorem ircSicRoundData_eq_some {k : ℕ} (hk : k < N) :
    ∃ h : (ircSicRemSet σSq a coeff g k).Nonempty,
      let p := ircSicGreedyPick σSq a coeff g (ircSicRemSet σSq a coeff g k) h
      ircSicRoundData σSq a coeff g k =
        some (p, ircSinr σSq a coeff g p ((ircSicRemSet σSq a coeff g k).erase p)) :=
  ⟨by rw [← Finset.card_pos, ircSicRemSet_card]; omega,
    by rw [ircSicRoundData_def, dite_eq_left]⟩

/-- For `N ≤ k`, `ircSicRoundData` returns `none`. -/
theorem ircSicRoundData_eq_none {k : ℕ} (hk : N ≤ k) :
    ircSicRoundData σSq a coeff g k = none := by
  rw [ircSicRoundData_def, dite_eq_right]
  rw [← Finset.card_pos, ircSicRemSet_card]; omega

/-- Post-IRC SINR $\tilde{\gamma}_{r+1}$ at decoding round `r` (guarded to `0` for `r ≥ N`). -/
def ircSicRoundSinr (r : ℕ) : ℝ := (ircSicRoundData σSq a coeff g r).elim 0 Prod.snd

/-- Definitional equality for `ircSicRoundSinr`. -/
theorem ircSicRoundSinr_def : ircSicRoundSinr σSq a coeff g =
    fun r ↦ (ircSicRoundData σSq a coeff g r).elim 0 Prod.snd := by rfl

/-- Evaluation lemma for `ircSicRoundSinr`. -/
@[simp]
theorem ircSicRoundSinr_apply (r : ℕ) :
    ircSicRoundSinr σSq a coeff g r = (ircSicRoundData σSq a coeff g r).elim 0 Prod.snd := by rfl

/-- Every round SINR is nonnegative when `σSq > 0`. -/
theorem ircSicRoundSinr_nonneg {σSq : ℝ} (hσ : 0 < σSq) (a : Noma3Action N M Pmax)
    (coeff : G → ℂ) (g : Fin N → Fin M → G) (r : ℕ) : 0 ≤ ircSicRoundSinr σSq a coeff g r := by
  rw [ircSicRoundSinr_apply, ircSicRoundData_def]; split_ifs with h
  exacts [ircSinr_nonneg hσ a coeff g _ _, le_rfl]

/-- Every sensor `n : Fin N` is selected in some greedy IRC-SIC decoding round. -/
theorem exists_ircSicRoundData_fst_eq (n : Fin N) :
    ∃ r : ℕ, (ircSicRoundData σSq a coeff g r).map Prod.fst = some n := by
  classical
  have hnotN : n ∉ ircSicRemSet σSq a coeff g N := by
    rw [Finset.card_eq_zero.mp ((ircSicRemSet_card σSq a coeff g N).trans (Nat.sub_self N))]
    simp
  have hex : ∃ m : ℕ, n ∉ ircSicRemSet σSq a coeff g m := ⟨N, hnotN⟩
  have hm_spec : n ∉ ircSicRemSet σSq a coeff g (Nat.find hex) := Nat.find_spec hex
  have hm_pos : 0 < Nat.find hex := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, ircSicRemSet_zero] at hm_spec
    exact hm_spec (Finset.mem_univ n)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.mpr hm_pos
  have hmem_r : n ∈ ircSicRemSet σSq a coeff g r := by
    by_contra hnot; exact (Nat.find_min' hex hnot).not_gt (by omega)
  have hne : (ircSicRemSet σSq a coeff g r).Nonempty := ⟨n, hmem_r⟩
  have hnot_succ : n ∉ ircSicRemSet σSq a coeff g (r + 1) := hr ▸ hm_spec
  rw [ircSicRemSet_succ, dite_eq_left hne] at hnot_succ
  have hp : ircSicGreedyPick σSq a coeff g (ircSicRemSet σSq a coeff g r) hne = n := by
    by_contra hpne; exact hnot_succ (Finset.mem_erase.mpr ⟨Ne.symm hpne, hmem_r⟩)
  exact ⟨r, by rw [ircSicRoundData_def, dite_eq_left hne]; simp [hp]⟩

private lemma ircSicRoundData_fst_inj {n : Fin N} {r₁ r₂ : ℕ}
    (h₁ : (ircSicRoundData σSq a coeff g r₁).map Prod.fst = some n)
    (h₂ : (ircSicRoundData σSq a coeff g r₂).map Prod.fst = some n) : r₁ = r₂ := by
  have hmem : ∀ r, (ircSicRoundData σSq a coeff g r).map Prod.fst = some n →
      n ∈ ircSicRemSet σSq a coeff g r ∧ n ∉ ircSicRemSet σSq a coeff g (r + 1) := fun r hr ↦ by
    rw [ircSicRoundData_def] at hr; split_ifs at hr with hne
    · simp only [Option.map_some, Option.some.injEq] at hr
      refine ⟨hr ▸ ircSicGreedyPick_mem _ _ _ _ _ hne, ?_⟩
      rw [ircSicRemSet_succ, dite_eq_left hne, hr]; exact Finset.notMem_erase n _
    · simp at hr
  obtain ⟨hn₁, hnot₁⟩ := hmem r₁ h₁; obtain ⟨hn₂, hnot₂⟩ := hmem r₂ h₂
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  exacts [hnot₁ (ircSicRemSet_antitone σSq a coeff g hlt hn₂),
    hnot₂ (ircSicRemSet_antitone σSq a coeff g hgt hn₁)]

/-- Zero-indexed decoding round `r < N` in which sensor `n` is selected. -/
def ircSicRoundOf (n : Fin N) : ℕ := Nat.find (exists_ircSicRoundData_fst_eq σSq a coeff g n)

/-- Definitional equality for `ircSicRoundOf`. -/
theorem ircSicRoundOf_def (n : Fin N) : ircSicRoundOf σSq a coeff g n =
    Nat.find (exists_ircSicRoundData_fst_eq σSq a coeff g n) := by rfl

/-- Characterization of `ircSicRoundOf σSq a coeff g n = r`. -/
theorem ircSicRoundOf_eq_iff (n : Fin N) (r : ℕ) :
    ircSicRoundOf σSq a coeff g n = r ↔ (ircSicRoundData σSq a coeff g r).map Prod.fst = some n :=
  have hspec := Nat.find_spec (exists_ircSicRoundData_fst_eq σSq a coeff g n)
  ⟨fun hr ↦ hr ▸ hspec, fun hr ↦ ircSicRoundData_fst_inj σSq a coeff g hspec hr⟩

/-- Every sensor's decoding round index is strictly less than `N`. -/
theorem ircSicRoundOf_lt (n : Fin N) : ircSicRoundOf σSq a coeff g n < N := by
  by_contra hge
  have hspec := (ircSicRoundOf_eq_iff σSq a coeff g n _).mp rfl
  rw [ircSicRoundData_eq_none σSq a coeff g (Nat.le_of_not_lt hge)] at hspec; simp at hspec

/-- At sensor `n`'s own decoding round, its round SINR equals `ircSinr` against the remaining
undecoded interferers `(ircSicRemSet ... r).erase n`. -/
theorem ircSicRoundSinr_ircSicRoundOf_eq (n : Fin N) :
    ircSicRoundSinr σSq a coeff g (ircSicRoundOf σSq a coeff g n) = ircSinr σSq a coeff g n
      ((ircSicRemSet σSq a coeff g (ircSicRoundOf σSq a coeff g n)).erase n) := by
  have hspec := (ircSicRoundOf_eq_iff σSq a coeff g n _).mp rfl
  rw [ircSicRoundData_def] at hspec; rw [ircSicRoundSinr_apply, ircSicRoundData_def]
  split_ifs at hspec ⊢ with hne
  · simp only [Option.map_some, Option.some.injEq] at hspec; simp only [Option.elim_some, hspec]
  · simp at hspec

/-- Sensor `n` is decoded in round `0` iff `ircSicGreedyPick` picks `n` on `Finset.univ`. -/
theorem ircSicRoundOf_zero_iff (n : Fin N) : ircSicRoundOf σSq a coeff g n = 0 ↔
    ircSicGreedyPick σSq a coeff g Finset.univ ⟨n, Finset.mem_univ n⟩ = n := by
  rw [ircSicRoundOf_eq_iff, ircSicRoundData_def]; split_ifs with hne
  · simp only [Option.map_some, Option.some.injEq, ircSicRemSet_zero]
  · exact (hne ⟨n, Finset.mem_univ n⟩).elim

end Schedule

variable {N M : ℕ} {Pmax : ℝ} {G : Type*}

/-- At sensor `n`'s decoding round, its round SINR is at most the best-channel SNR. -/
theorem ircSicRoundSinr_ircSicRoundOf_le_bestChannelGain [NeZero M] {σSq : ℝ} (hσ : 0 < σSq)
    {coeff : G → ℂ} {gain : G → ℝ} (hcoeff : ∀ s, ‖coeff s‖ ^ 2 = gain s)
    (hgain : ∀ s, 0 ≤ gain s) (a : Noma3Action N M Pmax) (g : Fin N → Fin M → G) (n : Fin N) :
    ircSicRoundSinr σSq a coeff g (ircSicRoundOf σSq a coeff g n) ≤
      bestChannelGain gain (g n) * Pmax / σSq := by
  rw [ircSicRoundSinr_ircSicRoundOf_eq]; exact ircSinr_le_bestChannelGain hσ hcoeff hgain a g n _

/-- Scenario 3 cumulative multi-round IRC-SIC decoding failure probability $\hat{\varepsilon}_n$
for sensor `n`. -/
def noma3FailProb (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : ℝ :=
  ∑ k ∈ Finset.range (ircSicRoundOf σSq a coeff g n + 1),
    (∏ j ∈ Finset.range k, (1 - shortPacketBler b l (ircSicRoundSinr σSq a coeff g j))) *
      shortPacketBler b l (ircSicRoundSinr σSq a coeff g k)

/-- Definitional equality for `noma3FailProb`. -/
theorem noma3FailProb_def (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : noma3FailProb σSq b l a coeff g n =
    ∑ k ∈ Finset.range (ircSicRoundOf σSq a coeff g n + 1),
      (∏ j ∈ Finset.range k, (1 - shortPacketBler b l (ircSicRoundSinr σSq a coeff g j))) *
        shortPacketBler b l (ircSicRoundSinr σSq a coeff g k) := by rfl

/-- Evaluation lemma for `noma3FailProb`. -/
@[simp]
theorem noma3FailProb_apply (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : noma3FailProb σSq b l a coeff g n =
    ∑ k ∈ Finset.range (ircSicRoundOf σSq a coeff g n + 1),
      (∏ j ∈ Finset.range k, (1 - shortPacketBler b l (ircSicRoundSinr σSq a coeff g j))) *
        shortPacketBler b l (ircSicRoundSinr σSq a coeff g k) := by rfl

private lemma sum_prod_one_sub_eq_one_sub_prod (p : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (∏ j ∈ Finset.range k, (1 - p j)) * p k =
      1 - ∏ j ∈ Finset.range m, (1 - p j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]; ring

/-- Complementary product identity for `noma3FailProb`. -/
theorem noma3FailProb_eq_one_sub_prod (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : noma3FailProb σSq b l a coeff g n =
    1 - ∏ j ∈ Finset.range (ircSicRoundOf σSq a coeff g n + 1),
      (1 - shortPacketBler b l (ircSicRoundSinr σSq a coeff g j)) := by
  rw [noma3FailProb_apply]
  exact sum_prod_one_sub_eq_one_sub_prod _ (ircSicRoundOf σSq a coeff g n + 1)

private lemma prod_one_sub_shortPacketBler_le_one (b l : ℝ) (γ : ℕ → ℝ) (r : ℕ) :
    ∏ j ∈ Finset.range r, (1 - shortPacketBler b l (γ j)) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (shortPacketBler_le_one _ _ _))
    (fun _ _ ↦ sub_le_self _ (shortPacketBler_nonneg _ _ _))

/-- The Scenario 3 decoding failure probability is strictly positive. -/
theorem noma3FailProb_pos (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : 0 < noma3FailProb σSq b l a coeff g n := by
  rw [noma3FailProb_eq_one_sub_prod, Finset.prod_range_succ]
  set r := ircSicRoundOf σSq a coeff g n
  have hp := prod_one_sub_shortPacketBler_le_one b l (ircSicRoundSinr σSq a coeff g) r
  linarith [lt_of_le_of_lt (mul_le_of_le_one_left
    (sub_nonneg.mpr (shortPacketBler_le_one b l (ircSicRoundSinr σSq a coeff g r))) hp)
    (sub_lt_self (1 : ℝ) (shortPacketBler_pos b l (ircSicRoundSinr σSq a coeff g r)))]

/-- The Scenario 3 decoding failure probability is nonnegative. -/
theorem noma3FailProb_nonneg (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : 0 ≤ noma3FailProb σSq b l a coeff g n :=
  (noma3FailProb_pos σSq b l a coeff g n).le

/-- The Scenario 3 decoding failure probability is at most `1`. -/
theorem noma3FailProb_le_one (σSq b l : ℝ) (a : Noma3Action N M Pmax) (coeff : G → ℂ)
    (g : Fin N → Fin M → G) (n : Fin N) : noma3FailProb σSq b l a coeff g n ≤ 1 := by
  rw [noma3FailProb_eq_one_sub_prod]
  linarith [Finset.prod_nonneg fun j (_ : j ∈ Finset.range (ircSicRoundOf σSq a coeff g n + 1)) ↦
    sub_nonneg.mpr (shortPacketBler_le_one b l (ircSicRoundSinr σSq a coeff g j))]

/-- Under any Scenario 3 power allocation, each sensor's decoding failure probability is bounded
below by its single-sensor best-channel error `psiEntry`. -/
theorem psiEntry_le_noma3FailProb [NeZero M] {σSq b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l)
    (hP : 0 ≤ Pmax) (hσ : 0 < σSq) {coeff : G → ℂ} {gain : G → ℝ}
    (hcoeff : ∀ s, ‖coeff s‖ ^ 2 = gain s) (hgain : ∀ s, 0 ≤ gain s)
    (a : Noma3Action N M Pmax) (g : Fin N → Fin M → G) (n : Fin N) :
    psiEntry gain Pmax σSq b l (g n) ≤ noma3FailProb σSq b l a coeff g n := by
  set r := ircSicRoundOf σSq a coeff g n
  have hbler : psiEntry gain Pmax σSq b l (g n) ≤
      shortPacketBler b l (ircSicRoundSinr σSq a coeff g r) := by
    rw [psiEntry_apply]
    exact antitoneOn_shortPacketBler hb hl (ircSicRoundSinr_nonneg hσ a coeff g r)
      (div_nonneg (mul_nonneg (bestChannelGain_nonneg hgain (g n)) hP) hσ.le)
      (ircSicRoundSinr_ircSicRoundOf_le_bestChannelGain hσ hcoeff hgain a g n)
  have hp := prod_one_sub_shortPacketBler_le_one b l (ircSicRoundSinr σSq a coeff g) r
  rw [noma3FailProb_eq_one_sub_prod, Finset.prod_range_succ]
  linarith [mul_le_of_le_one_left
    (sub_nonneg.mpr (shortPacketBler_le_one b l (ircSicRoundSinr σSq a coeff g r))) hp]

/-- Channel index maximizing `gain (g m)` for a sensor's channel state vector. -/
def noma3BestChannel [NeZero M] (gain : G → ℝ) (g : Fin M → G) : Fin M :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun m ↦ gain (g m)) Finset.univ_nonempty)

/-- Definitional equality for `noma3BestChannel`. -/
theorem noma3BestChannel_def [NeZero M] (gain : G → ℝ) (g : Fin M → G) : noma3BestChannel gain g =
    Classical.choose
      (Finset.exists_max_image Finset.univ (fun m ↦ gain (g m)) Finset.univ_nonempty) := by rfl

/-- `noma3BestChannel` achieves `bestChannelGain`. -/
theorem gain_noma3BestChannel [NeZero M] (gain : G → ℝ) (g : Fin M → G) :
    gain (g (noma3BestChannel gain g)) = bestChannelGain gain g := by
  have hspec := Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun m ↦ gain (g m)) Finset.univ_nonempty)
  refine le_antisymm (le_bestChannelGain gain g _) ?_
  rw [bestChannelGain_apply]; exact Finset.sup'_le _ _ fun m hm ↦ hspec.2 m hm

/-- Single-sensor full-power Scenario 3 action allocating `Pmax` on sensor `n₀`'s best channel
and `0` everywhere else. -/
def noma3SingleAction [NeZero M] (gain : G → ℝ) (hP : 0 ≤ Pmax) (n₀ : Fin N)
    (g : Fin N → Fin M → G) : Noma3Action N M Pmax where
  power n m := if n = n₀ ∧ m = noma3BestChannel gain (g n₀) then Pmax else 0
  power_nonneg n m := by split_ifs <;> linarith
  power_sum_le n := by by_cases hn : n = n₀ <;> simp [hn, Finset.sum_ite_eq', hP]

/-- Definitional equality for `noma3SingleAction`. -/
theorem noma3SingleAction_def [NeZero M] (gain : G → ℝ) (hP : 0 ≤ Pmax) (n₀ : Fin N)
    (g : Fin N → Fin M → G) : (noma3SingleAction gain hP n₀ g).power =
      fun n m ↦ if n = n₀ ∧ m = noma3BestChannel gain (g n₀) then Pmax else 0 := by rfl

/-- Entrywise power evaluation of `noma3SingleAction`. -/
@[simp]
theorem noma3SingleAction_power_apply [NeZero M] (gain : G → ℝ) (hP : 0 ≤ Pmax) (n₀ : Fin N)
    (g : Fin N → Fin M → G) (n : Fin N) (m : Fin M) :
    (noma3SingleAction gain hP n₀ g).power n m =
      if n = n₀ ∧ m = noma3BestChannel gain (g n₀) then Pmax else 0 := by rfl

/-- Under `noma3SingleAction`, sensor `n₀` is decoded in round `0` with no interference and
achieves `noma3FailProb = psiEntry`. -/
theorem noma3FailProb_noma3SingleAction [NeZero M] {gain : G → ℝ} (hgain : ∀ s, 0 < gain s)
    {σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq) (b l : ℝ) {coeff : G → ℂ}
    (hcoeff : ∀ s, ‖coeff s‖ ^ 2 = gain s) (n₀ : Fin N) (g : Fin N → Fin M → G) :
    noma3FailProb σSq b l (noma3SingleAction gain hP.le n₀ g) coeff g n₀ =
      psiEntry gain Pmax σSq b l (g n₀) := by
  let a := noma3SingleAction gain hP.le n₀ g
  have hother : ∀ i : Fin N, i ≠ n₀ → a.power i = 0 := fun i hi ↦ by ext m; simp [a, hi]
  have hsinr_n0 : ircSinr σSq a coeff g n₀ (Finset.univ.erase n₀) =
      bestChannelGain gain (g n₀) * Pmax / σSq := by
    rw [ircSinr_empty_of_others_zero hσ hcoeff a g n₀ _
      (fun i hi ↦ hother i (Finset.mem_erase.mp hi).1)]
    rw [Finset.sum_eq_single (noma3BestChannel gain (g n₀))
      (fun m _ hm ↦ by simp [a, hm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [a, gain_noma3BestChannel gain (g n₀), mul_comm]
  have hpick0 : ircSicGreedyPick σSq a coeff g Finset.univ ⟨n₀, Finset.mem_univ n₀⟩ = n₀ :=
    ircSicGreedyPick_eq_of_strict_max σSq a coeff g Finset.univ ⟨n₀, Finset.mem_univ n₀⟩
      (Finset.mem_univ n₀) fun i _ hi ↦ by
        rw [ircSinr_zero_of_zero_power σSq a coeff g i _ fun m ↦ congrFun (hother i hi) m,
          hsinr_n0]
        exact div_pos (mul_pos (bestChannelGain_pos hgain (g n₀)) hP) hσ
  have hround0 : ircSicRoundOf σSq a coeff g n₀ = 0 :=
    (ircSicRoundOf_zero_iff σSq a coeff g n₀).mpr hpick0
  have hsinr0 : ircSicRoundSinr σSq a coeff g 0 = bestChannelGain gain (g n₀) * Pmax / σSq := by
    have h := ircSicRoundSinr_ircSicRoundOf_eq σSq a coeff g n₀
    rwa [hround0, ircSicRemSet_zero, hsinr_n0] at h
  rw [noma3FailProb_apply, hround0, zero_add, Finset.range_one, Finset.sum_singleton,
    Finset.range_zero, Finset.prod_empty, one_mul, hsinr0, psiEntry_apply]

end Papers.arxiv_2205_12267

end

end
