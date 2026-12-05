module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# PSLET Scaled Harmonic Oscillator Basis and Fock Ladder Matrix Elements

Formalizes the scaled Hermite orthonormal basis `psletBasis`, `ℤ`-indexed Fock ket representations,
position ladder identities, `L²(ℝ)` matrix elements `∫ w_m(x) x^p w_k(x) dx`, and support/inner-
product lemmas used by the fourth-order Rayleigh–Schrödinger expansion in `PSLETPerturbation.lean`.
-/

public section
noncomputable section
open MeasureTheory
namespace Papers.arxiv_2208_00171

/-- Scaled harmonic oscillator basis function `w_n(x)` for frequency `ω > 0`. -/
def psletBasis (ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) n x

theorem psletBasis_def (ω : ℝ) (n : ℕ) (x : ℝ) :
    psletBasis ω n x = Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) n x := psletBasis.eq_1 ω n x

/-- Schrödinger eigenvalue equation `-w_n'' + (ω² / 4) x² w_n = (n + 1/2) ω w_n`. -/
theorem psletBasis_ode {ω : ℝ} (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    -deriv (deriv (psletBasis ω n)) x + (1 / 4) * ω ^ 2 * x ^ 2 * psletBasis ω n x =
      ((n : ℝ) + 1 / 2) * ω * psletBasis ω n x := by
  have heig : Real.harmonicOscillatorEigenvalue (ω ^ 2 / 4) n = ((n : ℝ) + 1 / 2) * ω := by
    rw [Real.harmonicOscillatorEigenvalue_def, show ω ^ 2 / 4 = (ω / 2) ^ 2 by ring,
      ← Real.rpow_natCast (ω / 2) 2, ← Real.rpow_mul (by positivity)]; norm_num; ring
  have h := Real.harmonicOscillatorEigenfun_ode (by positivity : 0 < ω ^ 2 / 4) n x
  rw [show psletBasis ω n = Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) n from
    funext (psletBasis_def ω n), ← heig]; linear_combination h

/-- Position ladder identity `(√ω · x) w_n(x) = √(n + 1) w_{n + 1}(x) + √n w_{n - 1}(x)`. -/
theorem psletBasis_mul_x {ω : ℝ} (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    Real.sqrt ω * x * psletBasis ω n x =
      Real.sqrt ((n : ℝ) + 1) * psletBasis ω (n + 1) x +
        Real.sqrt (n : ℝ) * psletBasis ω (n - 1) x := by
  have hquart : (ω ^ 2 / 4) ^ (1 / 4 : ℝ) = Real.sqrt (ω / 2) := by
    rw [show ω ^ 2 / 4 = (ω / 2) ^ 2 by ring, ← Real.rpow_natCast (ω / 2) 2,
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  have hmul (u : ℝ) : Real.sqrt 2 * Real.sqrt (u / 2) = Real.sqrt u := by
    rw [← Real.sqrt_mul (by norm_num)]; ring_nf
  simp only [psletBasis_def, Real.harmonicOscillatorEigenfun_def, hquart]
  set a : ℝ := (ω ^ 2 / 4) ^ (1 / 8 : ℝ); set s := Real.sqrt (ω / 2) * x
  linear_combination a * Real.sqrt 2 * TauCeti.mul_hermiteFunction n s -
    (a * x * TauCeti.hermiteFunction n s) * hmul ω +
    (a * TauCeti.hermiteFunction (n + 1) s) * hmul ((n : ℝ) + 1) +
    (a * TauCeti.hermiteFunction (n - 1) s) * hmul (n : ℝ)

/-- `L²(ℝ)` orthonormality of the scaled basis `psletBasis ω`. -/
theorem integral_psletBasis_mul {ω : ℝ} (hω : 0 < ω) (m n : ℕ) :
    ∫ x : ℝ, psletBasis ω m x * psletBasis ω n x = if m = n then 1 else 0 := by
  simpa only [psletBasis_def] using Real.integral_harmonicOscillatorEigenfun_mul (by positivity) m n

/-- Polynomial-weighted integrability of `x^p · w_m(x) · w_n(x)`. -/
theorem integrable_pow_mul_psletBasis_mul {ω : ℝ} (hω : 0 < ω) (p m n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * (psletBasis ω m x * psletBasis ω n x)) := by
  refine (Real.integrable_abs_pow_mul_harmonicOscillatorEigenfun_mul
    (by positivity : 0 < ω ^ 2 / 4) p m n).norm.mono' (((continuous_id.pow p).mul
      ((Real.continuous_harmonicOscillatorEigenfun (ω ^ 2 / 4) m).mul
        (Real.continuous_harmonicOscillatorEigenfun (ω ^ 2 / 4) n))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by simp [psletBasis_def, Real.norm_eq_abs])

/-- Ground-state Fock coefficient `δ_{z, 0}` on `ℤ`. -/
def psletKet0 (z : ℤ) : ℝ := if z = 0 then 1 else 0
theorem psletKet0_def (z : ℤ) : psletKet0 z = if z = 0 then 1 else 0 := psletKet0.eq_1 z

/-- Fock ladder normalization factor around index `k`. -/
def psletKetScale (k : ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z then ∏ r ∈ Finset.range z.toNat, Real.sqrt ((k : ℝ) + r + 1)
  else ∏ r ∈ Finset.range (-z).toNat, Real.sqrt ((k : ℝ) - r)
theorem psletKetScale_def (k : ℕ) (z : ℤ) : psletKetScale k z =
    if 0 ≤ z then ∏ r ∈ Finset.range z.toNat, Real.sqrt ((k : ℝ) + r + 1)
    else ∏ r ∈ Finset.range (-z).toNat, Real.sqrt ((k : ℝ) - r) := psletKetScale.eq_1 k z

/-- Position ladder operator `(√ω · x)` on `ℤ`-indexed Fock ket coefficients around `k`. -/
def psletKetX (k : ℕ) (u : ℤ → ℝ) (z : ℤ) : ℝ :=
  (if 0 ≤ z - 1 then (1 : ℝ) else (k : ℝ) + (z - 1) + 1) * u (z - 1) +
    (if 0 < z + 1 then (k : ℝ) + (z + 1) else (1 : ℝ)) * u (z + 1)
theorem psletKetX_def (k : ℕ) (u : ℤ → ℝ) (z : ℤ) : psletKetX k u z =
    (if 0 ≤ z - 1 then (1 : ℝ) else (k : ℝ) + (z - 1) + 1) * u (z - 1) +
      (if 0 < z + 1 then (k : ℝ) + (z + 1) else (1 : ℝ)) * u (z + 1) := psletKetX.eq_1 k u z

/-- Scaled Fock ket `psletKetScale k z · w_{(k + z).toNat}(x)`. -/
def psletKetBasis (ω : ℝ) (k : ℕ) (z : ℤ) (x : ℝ) : ℝ :=
  psletKetScale k z * psletBasis ω ((k : ℤ) + z).toNat x
theorem psletKetBasis_def (ω : ℝ) (k : ℕ) (z : ℤ) (x : ℝ) :
    psletKetBasis ω k z x = psletKetScale k z * psletBasis ω ((k : ℤ) + z).toNat x :=
  psletKetBasis.eq_1 ω k z x

/-- Finite Fock-state expansion `∑_{z=-N}^N u(z) |k + z⟩_∼(x)`. -/
def psletKetEval (ω : ℝ) (k N : ℕ) (u : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ z ∈ Finset.Icc (-(N : ℤ)) N, u z * psletKetBasis ω k z x
theorem psletKetEval_def (ω : ℝ) (k N : ℕ) (u : ℤ → ℝ) (x : ℝ) :
    psletKetEval ω k N u x = ∑ z ∈ Finset.Icc (-(N : ℤ)) N, u z * psletKetBasis ω k z x :=
  psletKetEval.eq_1 ω k N u x

/-- Resolvent operator `(H₀ - E₀)⁻¹ Q_k` on `ℤ`-indexed Fock ket coefficients. -/
def psletKetRQ (ω : ℝ) (u : ℤ → ℝ) (z : ℤ) : ℝ := if z = 0 then 0 else u z / ((z : ℝ) * ω)
theorem psletKetRQ_def (ω : ℝ) (u : ℤ → ℝ) (z : ℤ) :
    psletKetRQ ω u z = if z = 0 then 0 else u z / ((z : ℝ) * ω) := psletKetRQ.eq_1 ω u z

/-- Support bound `|z| ≤ N` for `ℤ`-indexed Fock coefficient sequences. -/
def psletKetSupp (N : ℕ) (u : ℤ → ℝ) : Prop :=
  ∀ z : ℤ, z < -(N : ℤ) ∨ (N : ℤ) < z → u z = 0
theorem psletKetSupp_def (N : ℕ) (u : ℤ → ℝ) :
    psletKetSupp N u = (∀ z : ℤ, z < -(N : ℤ) ∨ (N : ℤ) < z → u z = 0) :=
  psletKetSupp.eq_1 N u

/-- The Fock ket scaling vanishes whenever `k + z < 0`. -/
theorem psletKetScale_neg_eq_zero {k : ℕ} {z : ℤ} (hz : (k : ℤ) + z < 0) :
    psletKetScale k z = 0 := by
  simp only [psletKetScale_def, show ¬ (0 ≤ z) by omega, ↓reduceIte]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k < (-z).toNat)) (by simp)

private lemma ketScale_up (k : ℕ) (z : ℤ) :
    (if 0 ≤ z then (1 : ℝ) else (k : ℝ) + z + 1) * psletKetScale k (z + 1) =
      psletKetScale k z * Real.sqrt ((k : ℝ) + z + 1) := by
  by_cases hz : 0 ≤ z
  · have hc : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
    simp only [psletKetScale_def, hz, show 0 ≤ z + 1 by omega, ↓reduceIte,
      show (z + 1).toNat = z.toNat + 1 by omega, Finset.prod_range_succ, hc]; ring
  · by_cases hk : (k : ℤ) + z + 1 < 0
    · rw [psletKetScale_neg_eq_zero (by omega), psletKetScale_neg_eq_zero (by omega)]; simp
    · have hstep : psletKetScale k z = psletKetScale k (z + 1) * Real.sqrt ((k : ℝ) + z + 1) := by
        rcases eq_or_lt_of_le (by omega : z + 1 ≤ 0) with _ | hlt
        · have hz1 : z = -1 := by omega
          subst hz1; simp [psletKetScale_def]
        · have hc : ((-(z + 1)).toNat : ℝ) = -((z + 1 : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -(z + 1))
          simp only [psletKetScale_def, hz, show ¬ (0 ≤ z + 1) by omega, ↓reduceIte,
            show (-z).toNat = (-(z + 1)).toNat + 1 by omega, Finset.prod_range_succ, hc]
          rw [show (k : ℝ) - -((z + 1 : ℤ) : ℝ) = (k : ℝ) + z + 1 by push_cast; ring]
      simp only [hz, ↓reduceIte, hstep, mul_assoc, Real.mul_self_sqrt
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ k + z + 1) : (0 : ℝ) ≤ (k : ℝ) + z + 1)]; ring

private lemma ketScale_dn (k : ℕ) (z : ℤ) :
    (if 0 < z then (k : ℝ) + z else (1 : ℝ)) * psletKetScale k (z - 1) =
      psletKetScale k z * Real.sqrt ((k : ℝ) + z) := by
  by_cases hk : (k : ℤ) + z < 0
  · rw [psletKetScale_neg_eq_zero (by omega), psletKetScale_neg_eq_zero hk]; simp
  · have h := ketScale_up k (z - 1)
    rw [sub_add_cancel, show (k : ℝ) + ((z - 1 : ℤ) : ℝ) + 1 = (k : ℝ) + z by push_cast; ring] at h
    have hnn : (0 : ℝ) ≤ (k : ℝ) + z := by exact_mod_cast (by omega : (0 : ℤ) ≤ k + z)
    by_cases hz : 0 < z
    · simp only [hz, ↓reduceIte, show 0 ≤ z - 1 by omega, one_mul] at h ⊢
      rw [h, mul_assoc, Real.mul_self_sqrt hnn]; ring
    · simp only [hz, ↓reduceIte, show ¬ (0 ≤ z - 1) by omega, one_mul] at h ⊢
      rcases eq_or_lt_of_le (by omega : (0 : ℤ) ≤ k + z) with he | hpos
      · have h0 : (k : ℝ) + z = 0 := by exact_mod_cast he.symm
        rw [h0, Real.sqrt_zero, mul_zero,
          psletKetScale_neg_eq_zero (by omega : (k : ℤ) + (z - 1) < 0)]
      · have hpos' : (0 : ℝ) < (k : ℝ) + z := by exact_mod_cast hpos
        have hsq := congrArg (· * Real.sqrt ((k : ℝ) + z)) h
        rw [mul_assoc (psletKetScale k (z - 1)), Real.mul_self_sqrt hnn, mul_assoc] at hsq
        exact mul_left_cancel₀ hpos'.ne' (by linear_combination -hsq)

private lemma mul_psletKetBasis {ω : ℝ} (hω : 0 < ω) (k : ℕ) (z : ℤ) (x : ℝ) :
    Real.sqrt ω * x * psletKetBasis ω k z x =
      (if 0 ≤ z then (1 : ℝ) else (k : ℝ) + z + 1) * psletKetBasis ω k (z + 1) x +
        (if 0 < z then (k : ℝ) + z else (1 : ℝ)) * psletKetBasis ω k (z - 1) x := by
  by_cases hk : (k : ℤ) + z < 0
  · have hs := psletKetScale_neg_eq_zero hk
    have hu := ketScale_up k z; have hd := ketScale_dn k z; rw [hs, zero_mul] at hu hd
    simp only [psletKetBasis_def, hs, zero_mul, mul_zero, ← mul_assoc, hu, hd, add_zero]
  · set n : ℕ := ((k : ℤ) + z).toNat
    have hnr : (n : ℝ) = (k : ℝ) + z := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hdn : (if 0 < z then (k : ℝ) + z else (1 : ℝ)) * psletKetBasis ω k (z - 1) x =
        psletKetScale k z * Real.sqrt (n : ℝ) * psletBasis ω (n - 1) x := by
      by_cases h0 : n = 0
      · have hd := ketScale_dn k z
        rw [hnr.symm, h0, Nat.cast_zero, Real.sqrt_zero, mul_zero] at hd ⊢
        simp only [psletKetBasis_def, ← mul_assoc, hd, zero_mul]
      · simp only [psletKetBasis_def, show ((k : ℤ) + (z - 1)).toNat = n - 1 by omega, ← mul_assoc,
          ketScale_dn, hnr]
    rw [show psletKetBasis ω k z x = psletKetScale k z * psletBasis ω n x from rfl,
      show psletKetBasis ω k (z + 1) x = psletKetScale k (z + 1) * psletBasis ω (n + 1) x by
        simp only [psletKetBasis_def, show ((k : ℤ) + (z + 1)).toNat = n + 1 by omega],
      hdn, mul_left_comm (Real.sqrt ω * x), psletBasis_mul_x hω n x, mul_add,
      ← mul_assoc (psletKetScale k z), ← mul_assoc (psletKetScale k z),
      ← mul_assoc (if 0 ≤ z then (1 : ℝ) else _), ketScale_up, hnr]

/-- Ground-state Fock sequence `psletKet0` has support `|z| ≤ 0`. -/
theorem psletKetSupp_zero : psletKetSupp 0 psletKet0 := fun z hz ↦ by
  simp [psletKet0_def, show z ≠ 0 by omega]
/-- Monotonicity of Fock ket support bounds. -/
theorem psletKetSupp_mono {M N : ℕ} (h : M ≤ N) {u : ℤ → ℝ} (hu : psletKetSupp M u) :
    psletKetSupp N u := fun z hz ↦ hu z (by omega)
/-- Action of `psletKetX` shifts the Fock support bound by `1`. -/
theorem psletKetSupp_x {N k : ℕ} {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp (N + 1) (psletKetX k u) := fun z hz ↦ by
  simp [psletKetX_def, hu (z - 1) (by omega), hu (z + 1) (by omega)]
/-- Iterated action `(psletKetX)^[p]` shifts the Fock support bound by `p`. -/
theorem psletKetSupp_x_iter {N k : ℕ} (p : ℕ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp (N + p) ((psletKetX k)^[p] u) := by
  induction p with
  | zero => simpa using hu
  | succ p ih => rw [Function.iterate_succ_apply', ← Nat.add_assoc]; exact psletKetSupp_x ih
/-- Truncation invariance of `psletKetEval` beyond the support bound `M ≤ N`. -/
theorem psletKetEval_mono {ω : ℝ} {k M N : ℕ} (h : M ≤ N) {u : ℤ → ℝ}
    (hu : psletKetSupp M u) (x : ℝ) : psletKetEval ω k N u x = psletKetEval ω k M u x :=
  (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
    fun z _ hz ↦ by rw [Finset.mem_Icc] at hz; rw [hu z (by omega), zero_mul]).symm

private lemma sum_Icc_shift_up (N : ℕ) (f : ℤ → ℝ) (hf : ∀ z : ℤ, z < -(N : ℤ) → f z = 0) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) N, f z =
      ∑ z ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f (z - 1) := by
  rw [Finset.sum_subset (Finset.Icc_subset_Icc (by omega : -(N : ℤ) - 2 ≤ -N) (le_refl _))
    fun z hz hm ↦ hf z (by rw [Finset.mem_Icc] at hz hm; omega)]
  exact Finset.sum_bij (fun z _ ↦ z + 1)
    (fun z hz ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hz; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun w hw ↦ ⟨w - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hw; omega), by omega⟩)
    (fun z _ ↦ by simp)

private lemma sum_Icc_shift_dn (N : ℕ) (f : ℤ → ℝ) (hf : ∀ z : ℤ, (N : ℤ) < z → f z = 0) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) N, f z =
      ∑ z ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f (z + 1) := by
  rw [Finset.sum_subset (Finset.Icc_subset_Icc (le_refl _) (by omega : (N : ℤ) ≤ N + 2))
    fun z hz hm ↦ hf z (by rw [Finset.mem_Icc] at hz hm; omega)]
  exact Finset.sum_bij (fun z _ ↦ z - 1)
    (fun z hz ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hz; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun w hw ↦ ⟨w + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hw; omega), by omega⟩)
    (fun z _ ↦ by simp)

private lemma mul_psletKetEval {ω : ℝ} (hω : 0 < ω) {k N : ℕ} {u : ℤ → ℝ}
    (hu : psletKetSupp N u) (x : ℝ) :
    Real.sqrt ω * x * psletKetEval ω k N u x = psletKetEval ω k (N + 1) (psletKetX k u) x := by
  simp only [psletKetEval_def, Finset.mul_sum]
  simp_rw [mul_left_comm (Real.sqrt ω * x) (u _), mul_psletKetBasis hω k, mul_add,
    Finset.sum_add_distrib]
  have s1 := sum_Icc_shift_up N
    (fun z ↦ u z * ((if 0 ≤ z then (1 : ℝ) else (k : ℝ) + z + 1) * psletKetBasis ω k (z + 1) x))
    fun z hz ↦ by simp [hu z (Or.inl hz)]
  have s2 := sum_Icc_shift_dn N
    (fun z ↦ u z * ((if 0 < z then (k : ℝ) + z else (1 : ℝ)) * psletKetBasis ω k (z - 1) x))
    fun z hz ↦ by simp [hu z (Or.inr hz)]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel,
    add_sub_cancel_right] at s1 s2
  rw [s1, s2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [psletKetX_def, add_mul]; ring

/-- Action of `(√ω · x)^p` on a finitely supported Fock state expansion. -/
theorem pow_mul_psletKetEval {ω : ℝ} (hω : 0 < ω) (p : ℕ) {k N : ℕ} {u : ℤ → ℝ}
    (hu : psletKetSupp N u) (x : ℝ) :
    (Real.sqrt ω * x) ^ p * psletKetEval ω k N u x =
      psletKetEval ω k (N + p) ((psletKetX k)^[p] u) x := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ', mul_assoc, ih, mul_psletKetEval hω (psletKetSupp_x_iter p hu) x,
      Function.iterate_succ_apply', Nat.add_assoc]

private lemma integral_finset_sum' {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Integrable (f a)) :
    Integrable (fun x ↦ ∑ a ∈ s, f a x) ∧ ∫ x : ℝ, ∑ a ∈ s, f a x = ∑ a ∈ s, ∫ x : ℝ, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

/-- Extraction of the zero-shift coefficient via `L²(ℝ)` pairing with `w_k`. -/
theorem integral_psletBasis_mul_psletKetEval {ω : ℝ} (hω : 0 < ω) (k N : ℕ) (u : ℤ → ℝ) :
    ∫ x : ℝ, psletBasis ω k x * psletKetEval ω k N u x = u 0 := by
  have hpt : ∀ x : ℝ, psletBasis ω k x * psletKetEval ω k N u x =
      ∑ z ∈ Finset.Icc (-(N : ℤ)) N,
        (u z * psletKetScale k z) * (psletBasis ω k x * psletBasis ω ((k : ℤ) + z).toNat x) := by
    intro x; simp only [psletKetEval_def, psletKetBasis_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  simp_rw [hpt]
  rw [(integral_finset_sum' _ _ fun z _ ↦ ((integrable_pow_mul_psletBasis_mul hω 0 k
    ((k : ℤ) + z).toNat).congr (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul _).2]
  simp_rw [integral_const_mul, integral_psletBasis_mul hω]
  rw [Finset.sum_eq_single 0 (fun z _ hz ↦ by
    by_cases hneg : (k : ℤ) + z < 0
    · simp [psletKetScale_neg_eq_zero hneg]
    · simp [show k ≠ ((k : ℤ) + z).toNat by omega])
    (fun h0 ↦ absurd (Finset.mem_Icc.mpr (by omega)) h0)]; simp [psletKetScale_def]

/-- Exact `L²(ℝ)` matrix element `∫ w_m(x) x^p w_k(x) dx` for all `p, m, k : ℕ`. -/
theorem integral_psletBasis_mul_pow {ω : ℝ} (hω : 0 < ω) (p m k : ℕ) :
    ∫ x : ℝ, psletBasis ω m x * x ^ p * psletBasis ω k x =
      ((psletKetX k)^[p] psletKet0) ((m : ℤ) - k) *
        psletKetScale k ((m : ℤ) - k) / (Real.sqrt ω) ^ p := by
  have hsω : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have h0 : psletKetEval ω k 0 psletKet0 = psletBasis ω k := by
    ext x; simp [psletKetEval_def, psletKetBasis_def, psletKet0_def, psletKetScale_def]
  have hpt : ∀ x : ℝ, psletBasis ω m x * x ^ p * psletBasis ω k x =
      ∑ z ∈ Finset.Icc (-(p : ℤ)) p,
        (((psletKetX k)^[p] psletKet0) z * psletKetScale k z / (Real.sqrt ω) ^ p) *
          (psletBasis ω m x * psletBasis ω ((k : ℤ) + z).toNat x) := fun x ↦ by
    have hp := congrFun h0 x ▸ pow_mul_psletKetEval hω p psletKetSupp_zero x
    rw [show psletBasis ω m x * x ^ p * psletBasis ω k x = ((Real.sqrt ω * x) ^ p *
          psletBasis ω k x) * (psletBasis ω m x / (Real.sqrt ω) ^ p) by
        rw [mul_pow]; field_simp [hsω], hp, Nat.zero_add]
    simp only [psletKetEval_def, psletKetBasis_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  simp_rw [hpt]
  rw [(integral_finset_sum' _ _ fun z _ ↦ ((integrable_pow_mul_psletBasis_mul hω 0 m
    ((k : ℤ) + z).toNat).congr (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul _).2]
  simp_rw [integral_const_mul, integral_psletBasis_mul hω]
  by_cases hm : -(p : ℤ) ≤ (m : ℤ) - k ∧ (m : ℤ) - k ≤ p
  · rw [Finset.sum_eq_single ((m : ℤ) - k) (fun z _ hz ↦ by
      by_cases hneg : (k : ℤ) + z < 0
      · rw [psletKetScale_neg_eq_zero hneg, mul_zero, zero_div, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr (by omega)) hmem),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), mul_one]
  · rw [psletKetSupp_x_iter p psletKetSupp_zero ((m : ℤ) - k) (by omega), zero_mul, zero_div]
    exact Finset.sum_eq_zero fun z hz ↦ by
      have hmz := Finset.mem_Icc.mp hz
      by_cases hneg : (k : ℤ) + z < 0
      · rw [psletKetScale_neg_eq_zero hneg, mul_zero, zero_div, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]

/-- Diagonal second, fourth, and sixth position moments `⟨k | x^{2,4,6} | k⟩`. -/
theorem integral_psletBasis_mul_pow_even {ω : ℝ} (hω : 0 < ω) (k : ℕ) :
    (∫ x : ℝ, psletBasis ω k x * x ^ 2 * psletBasis ω k x = (1 + 2 * (k : ℝ)) / ω) ∧
      (∫ x : ℝ, psletBasis ω k x * x ^ 4 * psletBasis ω k x =
        3 * (1 + 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2) / ω ^ 2) ∧
      (∫ x : ℝ, psletBasis ω k x * x ^ 6 * psletBasis ω k x =
        5 * (3 + 8 * (k : ℝ) + 6 * (k : ℝ) ^ 2 + 4 * (k : ℝ) ^ 3) / ω ^ 3) := by
  have hs2 : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hω.le
  have hk0 : psletKetScale k 0 = 1 := by simp [psletKetScale_def]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [integral_psletBasis_mul_pow hω _ k k, sub_self, hk0, mul_one]
    try rw [show Real.sqrt ω ^ 4 = ω ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]]
    try rw [show Real.sqrt ω ^ 6 = ω ^ 3 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hs2]]
    try rw [hs2]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, psletKetX_def,
      psletKet0_def]
    norm_num; ring

/-- Odd position moments `⟨k | x^p | k⟩` vanish identically by parity. -/
theorem integral_psletBasis_mul_pow_odd {ω : ℝ} (_hω : 0 < ω) {p : ℕ} (hp : Odd p) (k : ℕ) :
    ∫ x : ℝ, psletBasis ω k x * x ^ p * psletBasis ω k x = 0 := by
  have hneg : ∀ x : ℝ, psletBasis ω k (-x) * (-x) ^ p * psletBasis ω k (-x) =
      -(psletBasis ω k x * x ^ p * psletBasis ω k x) := fun x ↦ by
    simp only [psletBasis_def, Real.harmonicOscillatorEigenfun_neg, hp.neg_pow]
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination -(Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) k x * x ^ p *
      Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) k x) * h1
  have h_eq : (∫ x : ℝ, psletBasis ω k (-x) * (-x) ^ p * psletBasis ω k (-x)) =
      ∫ x : ℝ, psletBasis ω k x * x ^ p * psletBasis ω k x := by
    simpa [neg_one_mul] using Measure.integral_comp_mul_left
      (fun x : ℝ ↦ psletBasis ω k x * x ^ p * psletBasis ω k x) (-1)
  have h_opp : (∫ x : ℝ, psletBasis ω k (-x) * (-x) ^ p * psletBasis ω k (-x)) =
      -(∫ x : ℝ, psletBasis ω k x * x ^ p * psletBasis ω k x) := by simp_rw [hneg, integral_neg]
  linarith

end Papers.arxiv_2208_00171

end
