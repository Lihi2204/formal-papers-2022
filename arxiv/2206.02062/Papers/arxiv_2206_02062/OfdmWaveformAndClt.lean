module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02062.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

/-!
# DCO-OFDM Time-Domain Waveform, Hermitian Symmetry, and Lyapunov CLT (`arXiv:2206.02062v1`)

Formalization of Section 2.1 (Eqs. (1) and (19): DCO-OFDM IFFT/FFT transforms, Hermitian symmetry
real-valuedness, zero-DC sum, subcarrier power allocation $\sigma_X^2 = K / (K - 2)$, unit
time-domain sample variance, and Lyapunov central limit theorem convergence to `gaussianReal 0 1`)
for *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*
(`arXiv:2206.02062v1`) under standard Lean axioms.

## Source correspondence

`SPAD_OFDM.tex` (Section 2.1, lines 45–58, Eq. (1);
Section 2.3, line 154, Eq. (19)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. DCO-OFDM IFFT, FFT, Hermitian Symmetry, Power Allocation, and CLT -/

section OfdmTransform

/-- Pointwise evaluation formula for the OFDM IFFT in terms of `ZMod.stdAddChar` (Eq. (1)). -/
@[simp, grind =]
theorem ofdmIFFT_apply (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) (n : ZMod K) :
    ofdmIFFT K X n = (Real.sqrt K : ℂ)⁻¹ * ∑ k : ZMod K, X k * ZMod.stdAddChar (n * k) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hsqrt : (Real.sqrt K : ℝ) * (K : ℝ)⁻¹ = (Real.sqrt K)⁻¹ := by
    have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
    conv_lhs => rhs; rw [← hsq]
    rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hKpos).ne']
  have hsqrtC : (Real.sqrt K : ℂ) * (K : ℂ)⁻¹ = (Real.sqrt K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, hsqrt]
  rw [ofdmIFFT_def, ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply]
  simp only [smul_eq_mul, ← mul_assoc, hsqrtC]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    change ZMod.stdAddChar (k * n) * X k = X k * ZMod.stdAddChar (n * k)
    rw [mul_comm, mul_comm k n])

/-- Pointwise evaluation formula for the OFDM FFT in terms of `ZMod.stdAddChar` (Eq. (19)). -/
@[simp, grind =]
theorem ofdmFFT_apply (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) (k : ZMod K) :
    ofdmFFT K y k = (Real.sqrt K : ℂ)⁻¹ * ∑ n : ZMod K, y n * ZMod.stdAddChar (-(n * k)) := by
  rw [ofdmFFT_def, ZMod.unitaryDFT_apply, ZMod.dft_apply]
  exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by
    change ZMod.stdAddChar (-(n * k)) * y n = y n * ZMod.stdAddChar (-(n * k))
    rw [mul_comm])

/-- Applying the OFDM FFT after the OFDM IFFT recovers the frequency-domain frame. -/
@[simp]
theorem ofdmFFT_ofdmIFFT (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) :
    ofdmFFT K (ofdmIFFT K X) = X := by
  rw [ofdmFFT_def, ofdmIFFT_def, (ZMod.unitaryDFT K).apply_symm_apply]

/-- Applying the OFDM IFFT after the OFDM FFT recovers the time-domain frame. -/
@[simp]
theorem ofdmIFFT_ofdmFFT (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) :
    ofdmIFFT K (ofdmFFT K y) = y := by
  rw [ofdmIFFT_def, ofdmFFT_def, (ZMod.unitaryDFT K).symm_apply_apply]

/-- Plancherel norm preservation for the OFDM FFT. -/
@[simp]
theorem norm_ofdmFFT (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) :
    ‖ofdmFFT K y‖ = ‖y‖ := by rw [ofdmFFT_def, (ZMod.unitaryDFT K).norm_map]

/-- Plancherel norm preservation for the OFDM IFFT. -/
@[simp]
theorem norm_ofdmIFFT (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) :
    ‖ofdmIFFT K X‖ = ‖X‖ := by rw [ofdmIFFT_def, (ZMod.unitaryDFT K).symm.norm_map]

/-- Parseval–Plancherel energy identity for the OFDM FFT. -/
theorem sum_norm_sq_ofdmFFT (K : ℕ) [NeZero K] (y : EuclideanSpace ℂ (ZMod K)) :
    ∑ k : ZMod K, ‖ofdmFFT K y k‖ ^ 2 = ∑ n : ZMod K, ‖y n‖ ^ 2 := by
  have hsq : ‖ofdmFFT K y‖ ^ 2 = ‖y‖ ^ 2 := by rw [norm_ofdmFFT]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- Parseval–Plancherel energy identity for the OFDM IFFT. -/
theorem sum_norm_sq_ofdmIFFT (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) :
    ∑ n : ZMod K, ‖ofdmIFFT K X n‖ ^ 2 = ∑ k : ZMod K, ‖X k‖ ^ 2 := by
  have hsq : ‖ofdmIFFT K X‖ ^ 2 = ‖X‖ ^ 2 := by rw [norm_ofdmIFFT]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private lemma stdAddChar_natCast_mul {K : ℕ} [NeZero K] (n k : ℕ) :
    ZMod.stdAddChar ((n : ZMod K) * (k : ZMod K)) =
      Complex.exp (2 * Real.pi * Complex.I * n * k / K) := by
  rw [show ((n : ZMod K) * (k : ZMod K)) = (((n * k : ℕ) : ℤ) : ZMod K) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  push_cast; ring_nf

private lemma conj_stdAddChar {K : ℕ} [NeZero K] (x : ZMod K) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : ((x.val : ℤ) : ZMod K) = x := by simp
  have hneg : ((-((x.val : ℤ)) : ℤ) : ZMod K) = -x := by rw [Int.cast_neg, hx]
  conv_lhs => rw [← hx]
  rw [ZMod.stdAddChar_coe, ← Complex.exp_conj, ← hneg, ZMod.stdAddChar_coe]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_intCast, map_natCast, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast; ring

/-- Explicit exponential-sum evaluation of the OFDM IFFT at natural-number indices (Eq. (1)). -/
theorem ofdmIFFT_apply_nat (K : ℕ) [NeZero K] (X : EuclideanSpace ℂ (ZMod K)) (n : ℕ) :
    ofdmIFFT K X (n : ZMod K) = (Real.sqrt K : ℂ)⁻¹ *
      ∑ k ∈ Finset.range K,
        X (k : ZMod K) * Complex.exp (2 * Real.pi * Complex.I * n * k / K) := by
  rw [ofdmIFFT_apply]; congr 1; symm
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ZMod K)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ ?_) (fun y _ ↦ ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), by simp⟩)
    (fun k _ ↦ by rw [stdAddChar_natCast_mul])
  rw [Finset.mem_range] at ha hb
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- Under Hermitian symmetry of the frequency frame, every time-domain IFFT sample is real-valued.
-/
theorem ofdmIFFT_im_eq_zero_of_hermitian {K : ℕ} [NeZero K]
    {X : EuclideanSpace ℂ (ZMod K)} (hX : IsHermitianSymmetric X) (n : ZMod K) :
    (ofdmIFFT K X n).im = 0 := by
  rw [isHermitianSymmetric_iff] at hX
  refine Complex.conj_eq_iff_im.mp ?_
  rw [ofdmIFFT_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]; congr 1
  calc
    ∑ k : ZMod K, starRingEnd ℂ (X k * ZMod.stdAddChar (n * k))
        = ∑ k : ZMod K, X (-k) * ZMod.stdAddChar (n * (-k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, ← hX k, conj_stdAddChar, mul_neg]
    _ = ∑ k : ZMod K, X k * ZMod.stdAddChar (n * k) :=
          Fintype.sum_equiv (Equiv.neg (ZMod K)) _ _ fun k ↦ by simp

/-- If the DC subcarrier vanishes ($X[0] = 0$), the time-domain IFFT samples sum to zero. -/
theorem ofdmIFFT_dc_sum_eq_zero {K : ℕ} [NeZero K]
    {X : EuclideanSpace ℂ (ZMod K)} (h0 : X 0 = 0) :
    ∑ n : ZMod K, ofdmIFFT K X n = 0 := by
  have hfft := congrArg (fun Y : EuclideanSpace ℂ (ZMod K) ↦ Y 0) (ofdmFFT_ofdmIFFT K X)
  rw [ofdmFFT_apply, h0] at hfft
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one] at hfft
  have hsqrt : (Real.sqrt K : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne')
  exact (mul_eq_zero.mp hfft).resolve_left hsqrt

/-- Real-part folded representation of a DCO-OFDM time-domain sample for frame size
$K = 2m + 4$ over the $m + 1$ information-carrying subcarriers $1 \le k \le m + 1$. -/
theorem ofdmIFFT_re_eq_sum_Icc (m n : ℕ)
    {X : EuclideanSpace ℂ (ZMod (2 * m + 4))} (hDCO : IsDcoOfdmFrame X) :
    (ofdmIFFT (2 * m + 4) X (n : ZMod (2 * m + 4))).re =
      (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (X (k : ZMod (2 * m + 4)) *
            Complex.exp (2 * Real.pi * Complex.I * n * k / ((2 * m + 4 : ℕ) : ℂ))).re := by
  rcases (isDcoOfdmFrame_iff X).mp hDCO with ⟨_, hX0, hXmid, hHerm⟩
  let K : ℕ := 2 * m + 4
  let g : ℕ → ℂ := fun k ↦
    X (k : ZMod K) * Complex.exp (2 * Real.pi * Complex.I * n * k / (K : ℂ))
  have hmid : g (m + 2) = 0 := by
    have hxm : X ((m + 2 : ℕ) : ZMod K) = 0 := (show K / 2 = m + 2 by dsimp [K]; omega) ▸ hXmid
    dsimp only [g]; rw [hxm, zero_mul]
  have hsplit : ∑ k ∈ Finset.range K, g k =
      ∑ k ∈ Finset.range (m + 1), (g (k + 1) + starRingEnd ℂ (g (k + 1))) := by
    rw [show K = (2 * m + 3) + 1 from rfl, Finset.sum_range_succ' g (2 * m + 3),
      show g 0 = 0 by simp [g, hX0], add_zero,
      show 2 * m + 3 = (m + 1) + (1 + (m + 1)) from by omega,
      Finset.sum_range_add (fun k ↦ g (k + 1)) (m + 1) (1 + (m + 1)),
      Finset.sum_range_add (fun k ↦ g (m + 1 + k + 1)) 1 (m + 1), Finset.sum_range_one,
      show g (m + 1 + 0 + 1) = 0 by simpa only [add_zero] using hmid, zero_add,
      ← Finset.sum_range_reflect (fun k ↦ g (m + 1 + (1 + k) + 1)) (m + 1),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m + 1 := Finset.mem_range.mp hj
    have hsub : m + 1 + (1 + (m + 1 - 1 - j)) + 1 = K - (j + 1) := by dsimp [K]; omega
    have hcast : ((K - (j + 1) : ℕ) : ZMod K) = -((j + 1 : ℕ) : ZMod K) := by
      rw [Nat.cast_sub (by dsimp [K]; omega), ZMod.natCast_self, zero_sub]
    have hg_eq (k : ℕ) :
        g k = X (k : ZMod K) * ZMod.stdAddChar ((n : ZMod K) * (k : ZMod K)) := by
      dsimp only [g]; rw [stdAddChar_natCast_mul]
    rw [hsub, hg_eq (K - (j + 1)), hg_eq (j + 1), hcast, mul_neg,
      ← conj_stdAddChar ((n : ZMod K) * ((j + 1 : ℕ) : ZMod K)),
      (isHermitianSymmetric_iff X).mp hHerm ((j + 1 : ℕ) : ZMod K), map_mul (starRingEnd ℂ)]
  rw [ofdmIFFT_apply_nat]
  change (((Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K, g k).re) = _
  have hbij : ∑ j ∈ Finset.range (m + 1), (g (j + 1)).re =
      ∑ k ∈ Finset.Icc 1 (m + 1), (g k).re :=
    Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
  rw [hsplit, show (∑ j ∈ Finset.range (m + 1), (g (j + 1) + starRingEnd ℂ (g (j + 1)))) =
      ((2 * ∑ j ∈ Finset.range (m + 1), (g (j + 1)).re : ℝ) : ℂ) by
    simp_rw [Complex.add_conj]; push_cast; rw [← Finset.mul_sum],
    show ((Real.sqrt (K : ℝ) : ℂ)⁻¹) = (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re, hbij]
  dsimp only [K, g]
  ring

/-- Average time-domain power equals `1` whenever the total frequency-domain energy equals `K`. -/
theorem ofdmIFFT_sq_mean_eq_one {K : ℕ} [NeZero K] {X : EuclideanSpace ℂ (ZMod K)}
    (hpow : ∑ k : ZMod K, ‖X k‖ ^ 2 = (K : ℝ)) :
    (K : ℝ)⁻¹ * ∑ n : ZMod K, ‖ofdmIFFT K X n‖ ^ 2 = 1 := by
  rw [sum_norm_sq_ofdmIFFT, hpow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))]

/-- Under uniform power allocation $\sigma_X^2 = K / (K - 2)$ on the $K - 2$ active subcarriers
of a DCO-OFDM frame ($4 \le K$), the time-domain average power equals `1`. -/
theorem ofdmIFFT_sq_mean_eq_one_of_uniform_dco {K : ℕ} [NeZero K]
    {X : EuclideanSpace ℂ (ZMod K)} (hK : 4 ≤ K) (hDCO : IsDcoOfdmFrame X)
    (hU : ∀ k : ZMod K, k ≠ 0 → k ≠ ((K / 2 : ℕ) : ZMod K) →
      ‖X k‖ ^ 2 = (K : ℝ) / ((K : ℝ) - 2)) :
    (K : ℝ)⁻¹ * ∑ n : ZMod K, ‖ofdmIFFT K X n‖ ^ 2 = 1 := by
  rcases (isDcoOfdmFrame_iff X).mp hDCO with ⟨_, hX0, hXmid, _⟩
  let h : ZMod K := ((K / 2 : ℕ) : ZMod K)
  have hh0 : h ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hK2 : (K : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : K ≠ 2))
  refine ofdmIFFT_sq_mean_eq_one ?_
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖X k‖ ^ 2) (Finset.mem_univ 0),
    ← Finset.add_sum_erase (Finset.univ.erase 0) (fun k ↦ ‖X k‖ ^ 2)
      (Finset.mem_erase.mpr ⟨hh0, Finset.mem_univ h⟩),
    hX0, hXmid, norm_zero, zero_pow two_ne_zero, zero_add, zero_add,
    Finset.sum_congr rfl (fun k hk ↦
      hU k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1),
    Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hh0, Finset.mem_univ h⟩),
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; field_simp [hK2]; ring

/-- Concrete witness showing that for every even FFT size $K \ge 4$, there exists a
Hermitian-symmetric DCO-OFDM frame `X` satisfying uniform power allocation
$\|X[k]\|^2 = K / (K - 2)$ on all active subcarriers and unit average time-domain power. -/
theorem exists_dcoOfdmFrame_unit_power {K : ℕ} [NeZero K] (hK : 4 ≤ K) (heven : 2 ∣ K) :
    ∃ X : EuclideanSpace ℂ (ZMod K), IsDcoOfdmFrame X ∧
      (∀ k : ZMod K, k ≠ 0 → k ≠ ((K / 2 : ℕ) : ZMod K) →
        ‖X k‖ ^ 2 = (K : ℝ) / ((K : ℝ) - 2)) ∧
      (K : ℝ)⁻¹ * ∑ n : ZMod K, ‖ofdmIFFT K X n‖ ^ 2 = 1 := by
  let c : ℝ := Real.sqrt ((K : ℝ) / ((K : ℝ) - 2))
  let mid : ZMod K := ((K / 2 : ℕ) : ZMod K)
  let X : EuclideanSpace ℂ (ZMod K) :=
    WithLp.toLp 2 fun k : ZMod K ↦ if k = 0 ∨ k = mid then 0 else (c : ℂ)
  have hmid_neg : -mid = mid := by
    rw [neg_eq_iff_add_eq_zero]
    dsimp [mid]
    rcases heven with ⟨q, rfl⟩
    rw [← Nat.cast_add, show 2 * q / 2 + 2 * q / 2 = 2 * q by omega, ZMod.natCast_self]
  have hDCO : IsDcoOfdmFrame X := by
    rw [isDcoOfdmFrame_iff]
    refine ⟨heven, ?_, ?_, ?_⟩
    · dsimp [X]; simp
    · dsimp [X, mid]; simp
    · rw [isHermitianSymmetric_iff]
      intro k
      change (if -k = 0 ∨ -k = mid then (0 : ℂ) else (c : ℂ)) =
        starRingEnd ℂ (if k = 0 ∨ k = mid then (0 : ℂ) else (c : ℂ))
      by_cases hk : k = 0 ∨ k = mid
      · have hnk : -k = 0 ∨ -k = mid :=
          hk.imp (fun h ↦ by simp [h]) (fun h ↦ by rw [h, hmid_neg])
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk h), map_zero]
      · have hnk : ¬(-k = 0 ∨ -k = mid) := fun h ↦ hk <| h.imp
          (fun h0 ↦ neg_eq_zero.mp h0) (fun hm ↦ by rw [neg_eq_iff_eq_neg.mp hm, hmid_neg])
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Complex.conj_ofReal]
  have hU : ∀ k : ZMod K, k ≠ 0 → k ≠ mid → ‖X k‖ ^ 2 = (K : ℝ) / ((K : ℝ) - 2) := by
    intro k hk0 hkmid
    have hnot : ¬(k = 0 ∨ k = mid) := not_or.mpr ⟨hk0, hkmid⟩
    have hXk : X k = (c : ℂ) := by
      change (if k = 0 ∨ k = mid then (0 : ℂ) else (c : ℂ)) = (c : ℂ)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
    rw [hXk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [c]
    have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hden : (0 : ℝ) < (K : ℝ) - 2 := by linarith
    exact Real.sq_sqrt (by positivity)
  exact ⟨X, hDCO, hU, ofdmIFFT_sq_mean_eq_one_of_uniform_dco hK hDCO hU⟩

private def ofdmSummand {Ω : Type*} (X : ℕ → Ω → ℂ) (m n j : ℕ) (ω : Ω) : ℝ :=
  (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
    (X (j + 1) ω *
      Complex.exp (2 * Real.pi * Complex.I * n * (j + 1 : ℕ) / ((2 * m + 4 : ℕ) : ℂ))).re

private lemma ofdmSummand_eq_angle {Ω : Type*} (X : ℕ → Ω → ℂ) (m n j : ℕ) (ω : Ω) :
    ofdmSummand X m n j ω = (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
      (X (j + 1) ω * Complex.exp
        (((2 * Real.pi * n * (j + 1 : ℕ) / ((2 * m + 4 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)).re := by
  dsimp [ofdmSummand]
  rw [show (2 * Real.pi * Complex.I * n * (j + 1 : ℕ) / ((2 * m + 4 : ℕ) : ℂ)) =
      (((2 * Real.pi * n * (j + 1 : ℕ) / ((2 * m + 4 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by
    push_cast; ring]

private lemma ofdmSample_eq_sum_range {Ω : Type*} (X : ℕ → Ω → ℂ) (m n : ℕ) :
    (fun ω ↦ (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        (X k ω *
          Complex.exp (2 * Real.pi * Complex.I * n * k / ((2 * m + 4 : ℕ) : ℂ))).re) =
      fun ω ↦ ∑ j ∈ Finset.range (m + 1), ofdmSummand X m n j ω := by
  ext ω; rw [Finset.mul_sum]
  exact (Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)).symm

private lemma qam_term_moments {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : Ω₀ → ℂ} {v B : ℝ}
    (hZ : AEStronglyMeasurable Z P₀) (hZ0 : ∫ ω, Z ω ∂P₀ = 0)
    (hZre : ∫ ω, (Z ω).re ^ 2 ∂P₀ = v / 2) (hZim : ∫ ω, (Z ω).im ^ 2 ∂P₀ = v / 2)
    (hZcr : ∫ ω, (Z ω).re * (Z ω).im ∂P₀ = 0) (hZb : ∀ ω, ‖Z ω‖ ≤ B) (θ : ℝ) :
    AEStronglyMeasurable (fun ω ↦ (Z ω * Complex.exp ((θ : ℂ) * Complex.I)).re) P₀ ∧
      (∀ ω, |(Z ω * Complex.exp ((θ : ℂ) * Complex.I)).re| ≤ B) ∧
      (∫ ω, (Z ω * Complex.exp ((θ : ℂ) * Complex.I)).re ∂P₀ = 0) ∧
      (∫ ω, (Z ω * Complex.exp ((θ : ℂ) * Complex.I)).re ^ 2 ∂P₀ = v / 2) := by
  have hZint := Integrable.of_bound hZ B (Eventually.of_forall hZb)
  have hre_m : AEStronglyMeasurable (fun ω ↦ (Z ω).re) P₀ :=
    Complex.continuous_re.comp_aestronglyMeasurable hZ
  have him_m : AEStronglyMeasurable (fun ω ↦ (Z ω).im) P₀ :=
    Complex.continuous_im.comp_aestronglyMeasurable hZ
  have hre_le : ∀ ω, |(Z ω).re| ≤ B := fun ω ↦ (Complex.abs_re_le_norm (Z ω)).trans (hZb ω)
  have him_le : ∀ ω, |(Z ω).im| ≤ B := fun ω ↦ (Complex.abs_im_le_norm (Z ω)).trans (hZb ω)
  have hint_mul : ∀ {f g : Ω₀ → ℝ}, AEStronglyMeasurable f P₀ → AEStronglyMeasurable g P₀ →
      (∀ ω, |f ω| ≤ B) → (∀ ω, |g ω| ≤ B) → Integrable (fun ω ↦ f ω * g ω) P₀ :=
    fun hf hg hfB hgB ↦ Integrable.of_bound (hf.mul hg) (B ^ 2) (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs, abs_mul, sq] using
        mul_le_mul (hfB ω) (hgB ω) (abs_nonneg _) ((norm_nonneg (Z ω)).trans (hZb ω)))
  have hre_sq : Integrable (fun ω ↦ (Z ω).re ^ 2) P₀ := by
    simpa [sq] using hint_mul hre_m hre_m hre_le hre_le
  have him_sq : Integrable (fun ω ↦ (Z ω).im ^ 2) P₀ := by
    simpa [sq] using hint_mul him_m him_m him_le him_le
  have hmul_re : ∀ ω, (Z ω * Complex.exp ((θ : ℂ) * Complex.I)).re =
      Real.cos θ * (Z ω).re - Real.sin θ * (Z ω).im := fun ω ↦ by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  refine ⟨(Complex.continuous_re.comp
      (continuous_id.mul continuous_const)).comp_aestronglyMeasurable hZ,
    fun ω ↦ (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hZb ω, ?_, ?_⟩
  · simp_rw [hmul_re]
    rw [integral_sub ((Integrable.of_bound hre_m B (Eventually.of_forall hre_le)).const_mul _)
      ((Integrable.of_bound him_m B (Eventually.of_forall him_le)).const_mul _),
      integral_const_mul, integral_const_mul,
      show ∫ ω, (Z ω).re ∂P₀ = 0 from by simpa [hZ0] using Complex.reCLM.integral_comp_comm hZint,
      show ∫ ω, (Z ω).im ∂P₀ = 0 from by simpa [hZ0] using Complex.imCLM.integral_comp_comm hZint]
    ring
  · have hcr_int := hint_mul hre_m him_m hre_le him_le
    simp_rw [show ∀ ω, (Z ω * Complex.exp ((θ : ℂ) * Complex.I)).re ^ 2 =
      (Real.cos θ ^ 2 * (Z ω).re ^ 2 - 2 * Real.cos θ * Real.sin θ * ((Z ω).re * (Z ω).im)) +
        Real.sin θ ^ 2 * (Z ω).im ^ 2 from fun ω ↦ by rw [hmul_re]; ring]
    rw [integral_add (f := fun ω ↦ Real.cos θ ^ 2 * (Z ω).re ^ 2 -
          2 * Real.cos θ * Real.sin θ * ((Z ω).re * (Z ω).im))
        (g := fun ω ↦ Real.sin θ ^ 2 * (Z ω).im ^ 2)
        ((hre_sq.const_mul _).sub (hcr_int.const_mul _)) (him_sq.const_mul _),
      integral_sub (f := fun ω ↦ Real.cos θ ^ 2 * (Z ω).re ^ 2)
        (g := fun ω ↦ 2 * Real.cos θ * Real.sin θ * ((Z ω).re * (Z ω).im))
        (hre_sq.const_mul _) (hcr_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hZre, hZim, hZcr]
    linear_combination (v / 2) * Real.cos_sq_add_sin_sq θ

private lemma ofdm_summand_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : ℕ → Ω → ℂ) (m n : ℕ)
    (hindep : ProbabilityTheory.iIndepFun ((Finset.Icc 1 (m + 1)).restrict X) P) :
    ProbabilityTheory.iIndepFun ((Finset.range (m + 1)).restrict (ofdmSummand X m n)) P := by
  let fIdx : Finset.range (m + 1) → Finset.Icc 1 (m + 1) := fun j ↦
    ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp j.2; omega⟩⟩
  have hfInj : Function.Injective fIdx := fun _ _ h ↦
    Subtype.ext (by have := congrArg Subtype.val h; dsimp [fIdx] at this; omega)
  let g : Finset.range (m + 1) → ℂ → ℝ := fun j z ↦
    (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
      (z * Complex.exp (2 * Real.pi * Complex.I * n * (j.1 + 1 : ℕ) / ((2 * m + 4 : ℕ) : ℂ))).re
  convert (hindep.precomp hfInj).comp g (fun _ ↦ by fun_prop)
  ext ω; rfl

private lemma ofdm_summand_row {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ} {B : ℝ} (m n : ℕ)
    (hmeas : ∀ k ∈ Finset.Icc 1 (m + 1), AEStronglyMeasurable (X k) P)
    (hmean : ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, X k ω ∂P = 0)
    (hre : ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X k ω).re ^ 2 ∂P = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
    (him : ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X k ω).im ^ 2 ∂P = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
    (hcross : ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, (X k ω).re * (X k ω).im ∂P = 0)
    (hbound : ∀ k ∈ Finset.Icc 1 (m + 1), ∀ ω, ‖X k ω‖ ≤ B) :
    (∀ j < m + 1, MemLp (ofdmSummand X m n j) 2 P) ∧
      (∀ j < m + 1, ∀ ω, |ofdmSummand X m n j ω| ≤ 2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ∧
      (∀ j < m + 1, ∫ ω, ofdmSummand X m n j ω ∂P = 0) ∧
      (∑ j ∈ Finset.range (m + 1), ∫ ω, ofdmSummand X m n j ω ^ 2 ∂P = 1) := by
  have hterm : ∀ j < m + 1, MemLp (ofdmSummand X m n j) 2 P ∧
      (∀ ω, |ofdmSummand X m n j ω| ≤ 2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ∧
      ∫ ω, ofdmSummand X m n j ω ∂P = 0 ∧
      ∫ ω, ofdmSummand X m n j ω ^ 2 ∂P = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro j hj
    have hjIcc : j + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let θ : ℝ := 2 * Real.pi * n * (j + 1 : ℕ) / ((2 * m + 4 : ℕ) : ℝ)
    have hm := qam_term_moments (hmeas (j + 1) hjIcc) (hmean (j + 1) hjIcc)
      (hre (j + 1) hjIcc) (him (j + 1) hjIcc) (hcross (j + 1) hjIcc) (hbound (j + 1) hjIcc) θ
    have hY_eq : ofdmSummand X m n j = fun ω ↦ (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
        (X (j + 1) ω * Complex.exp ((θ : ℂ) * Complex.I)).re :=
      funext (ofdmSummand_eq_angle X m n j)
    have hY_meas : AEStronglyMeasurable (ofdmSummand X m n j) P := hY_eq ▸ hm.1.const_mul _
    have hY_bd : ∀ ω, |ofdmSummand X m n j ω| ≤ 2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ) := fun ω ↦
      by rw [hY_eq, abs_mul, abs_of_nonneg (by positivity)]
         exact (mul_le_mul_of_nonneg_left (hm.2.1 ω) (by positivity)).trans_eq (by ring)
    have hY_mem : MemLp (ofdmSummand X m n j) 2 P := (memLp_two_iff_integrable_sq hY_meas).mpr <|
      Integrable.of_bound (hY_meas.pow 2) ((2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hY_bd ω) 2)
    have hY_sq : ∫ ω, ofdmSummand X m n j ω ^ 2 ∂P = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show (fun ω ↦ ofdmSummand X m n j ω ^ 2) = fun ω ↦
          (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ^ 2 *
            (X (j + 1) ω * Complex.exp ((θ : ℂ) * Complex.I)).re ^ 2 from
        funext fun ω ↦ by rw [hY_eq]; ring, integral_const_mul, hm.2.2.2]
      have hKpos : (0 : ℝ) < ((2 * m + 4 : ℕ) : ℝ) := by positivity
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [div_pow, Real.sq_sqrt hKpos.le,
        show ((2 * m + 4 : ℕ) : ℝ) - 2 = 2 * ((m : ℝ) + 1) by push_cast; ring]
      push_cast; field_simp [hm1, hKpos.ne']
    exact ⟨hY_mem, hY_bd, by rw [hY_eq, integral_const_mul, hm.2.2.1, mul_zero], hY_sq⟩
  refine ⟨fun j hj ↦ (hterm j hj).1, fun j hj ↦ (hterm j hj).2.1,
    fun j hj ↦ (hterm j hj).2.2.1, ?_⟩
  rw [Finset.sum_congr rfl fun j hj ↦ (hterm j (Finset.mem_range.mp hj)).2.2.2,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

/-- Exact unit variance of the real-valued DCO-OFDM time-domain sample under independent
circularly symmetric QAM symbols with subcarrier variance $\sigma_X^2 = K / (K - 2)$. -/
theorem ofdmTimeSampleVariance_eq_one
    {Ω : ℕ → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {X : (m : ℕ) → ℕ → Ω m → ℂ} {B : ℝ} (n : ℕ)
    (hmeas : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), AEStronglyMeasurable (X m k) (P m))
    (hindep : ∀ m, ProbabilityTheory.iIndepFun ((Finset.Icc 1 (m + 1)).restrict (X m)) (P m))
    (hmean : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, X m k ω ∂P m = 0)
    (hre : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).re ^ 2 ∂P m = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
    (him : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).im ^ 2 ∂P m = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
    (hcross : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, (X m k ω).re * (X m k ω).im ∂P m = 0)
    (hbound : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∀ ω, ‖X m k ω‖ ≤ B) (m : ℕ) :
    ProbabilityTheory.variance
      (fun ω ↦ (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (X m k ω *
            Complex.exp (2 * Real.pi * Complex.I * n * k / ((2 * m + 4 : ℕ) : ℂ))).re)
      (P m) = 1 := by
  have hm := ofdm_summand_row m n (hmeas m) (hmean m) (hre m) (him m) (hcross m) (hbound m)
  have hindepY := ofdm_summand_indep (X m) m n (hindep m)
  rw [ofdmSample_eq_sum_range,
    show (fun ω ↦ ∑ j ∈ Finset.range (m + 1), ofdmSummand (X m) m n j ω) =
      ∑ j ∈ Finset.range (m + 1), ofdmSummand (X m) m n j from by ext; simp,
    ProbabilityTheory.IndepFun.variance_sum (fun j hj ↦ hm.1 j (Finset.mem_range.mp hj))]
  · rw [Finset.sum_congr rfl fun j hj ↦ ProbabilityTheory.variance_of_integral_eq_zero
      (hm.1 j (Finset.mem_range.mp hj)).aemeasurable (hm.2.2.1 j (Finset.mem_range.mp hj)),
      hm.2.2.2]
  · exact fun i hi j hj hij ↦
      hindepY.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h ↦ hij (congrArg Subtype.val h))

/-- Gaussian asymptotic normality of the DCO-OFDM time-domain sample as the FFT size grows,
proved via Lyapunov's central limit theorem
(`ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov`). -/
theorem ofdmTimeSample_tendstoInDistribution_gaussianReal
    {Ω : ℕ → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {X : (m : ℕ) → ℕ → Ω m → ℂ} {B : ℝ} (n : ℕ)
    (hmeas : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), AEStronglyMeasurable (X m k) (P m))
    (hindep : ∀ m, ProbabilityTheory.iIndepFun ((Finset.Icc 1 (m + 1)).restrict (X m)) (P m))
    (hmean : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, X m k ω ∂P m = 0)
    (hre : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).re ^ 2 ∂P m = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
    (him : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, (X m k ω).im ^ 2 ∂P m = (((2 * m + 4 : ℕ) : ℝ) / (((2 * m + 4 : ℕ) : ℝ) - 2)) / 2)
    (hcross : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∫ ω, (X m k ω).re * (X m k ω).im ∂P m = 0)
    (hbound : ∀ m, ∀ k ∈ Finset.Icc 1 (m + 1), ∀ ω, ‖X m k ω‖ ≤ B)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P') :
    MeasureTheory.TendstoInDistribution
      (fun m ω ↦ (2 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (X m k ω *
            Complex.exp (2 * Real.pi * Complex.I * n * k / ((2 * m + 4 : ℕ) : ℂ))).re)
      atTop Z P P' := by
  have hrow := fun m ↦
    ofdm_summand_row m n (hmeas m) (hmean m) (hre m) (him m) (hcross m) (hbound m)
  have hB0 : 0 ≤ B :=
    let ⟨ω₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (P 0)
    (norm_nonneg _).trans (hbound 0 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ω₀)
  have hY_int : ∀ m, ∀ j < m + 1,
      Integrable (fun ω ↦ |ofdmSummand (X m) m n j ω| ^ (2 + (1 : ℝ))) (P m) := fun m j hj ↦ by
    refine Integrable.of_bound ((continuous_abs.rpow_const (fun _ ↦ Or.inr
      (by norm_num : (0 : ℝ) ≤ 2 + 1))).comp_aestronglyMeasurable
      ((hrow m).1 j hj).aestronglyMeasurable)
      ((2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ^ 3) (Eventually.of_forall fun ω ↦ ?_)
    rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hrow m).2.1 j hj ω) 3
  have hlyap : Tendsto (fun m ↦ ∑ j ∈ Finset.range (m + 1),
      ∫ ω, |ofdmSummand (X m) m n j ω| ^ (2 + (1 : ℝ)) ∂P m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun m ↦ ?_)
      (Tendsto.div_atTop (a := (2 * B) ^ 3) tendsto_const_nhds <|
        Real.tendsto_sqrt_atTop.comp <| tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * m + 4 by omega) tendsto_id))
    have hKpos : (0 : ℝ) < ((2 * m + 4 : ℕ) : ℝ) := by positivity
    have hpow_eq : ((m + 1 : ℕ) : ℝ) * (2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ^ 3 =
        (((m + 1 : ℕ) : ℝ) / ((2 * m + 4 : ℕ) : ℝ)) *
          ((2 * B) ^ 3 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) := by
      rw [div_pow, show Real.sqrt ((2 * m + 4 : ℕ) : ℝ) ^ 3 = ((2 * m + 4 : ℕ) : ℝ) *
        Real.sqrt ((2 * m + 4 : ℕ) : ℝ) by rw [pow_succ, Real.sq_sqrt hKpos.le]]; ring
    refine ((Finset.sum_le_sum (g := fun _ ↦ (2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ^ 3)
      fun j hj ↦ ?_).trans_eq <| by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]).trans
      (hpow_eq ▸ mul_le_of_le_one_left (by positivity)
        ((div_le_one hKpos).mpr (by norm_cast; omega)))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_const ((2 * B / Real.sqrt ((2 * m + 4 : ℕ) : ℝ)) ^ 3))
      (Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hrow m).2.1 j (Finset.mem_range.mp hj) ω) 3
  have hvar : Tendsto (fun m ↦ ∑ j ∈ Finset.range (m + 1),
      ∫ ω, ofdmSummand (X m) m n j ω ^ 2 ∂P m) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    simpa using (tendsto_const_nhds (f := atTop) (x := (1 : ℝ))).congr
      fun m ↦ ((hrow m).2.2.2).symm
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov (δ := 1) one_pos
    (fun m j hj ↦ ((hrow m).1 j hj).aestronglyMeasurable) hY_int hlyap
    (fun m ↦ ofdm_summand_indep (X m) m n (hindep m))
    (fun m j hj ↦ (hrow m).2.2.1 j hj) hvar hZ
  rwa [show _ = fun m ω ↦ ∑ j ∈ Finset.range (m + 1), ofdmSummand (X m) m n j ω from
    funext fun m ↦ ofdmSample_eq_sum_range (X m) m n]

end OfdmTransform

end Papers.arxiv_2206_02062
