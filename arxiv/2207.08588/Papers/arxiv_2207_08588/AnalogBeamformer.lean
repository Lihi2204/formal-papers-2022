/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08588.SystemModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Analog RF Beamformer Design and Inter-Group Interference Suppression

Formalization of Section IV.A and Example 1 of Asil Koc and Tho Le-Ngoc,
*Nature-Inspired Intelligent $\alpha$-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
Multiple-Output Systems* (`arXiv:2207.08588v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08588.norm_steeringVec_apply`,
  `Papers.arxiv_2207_08588.sum_norm_sq_steeringVec`:
  constant-modulus and unit-norm properties of the 3D URA steering vector
  `\eqref{eq_steering_vec}`.
- `Papers.arxiv_2207_08588.quantAngle`, `Papers.arxiv_2207_08588.quantAngle_mem_Icc`,
  `Papers.arxiv_2207_08588.exp_sum_quantAngle_eq`,
  `Papers.arxiv_2207_08588.dotProduct_star_steeringVec_quantAngle`:
  quantized directional-cosine grid `\lambda_m^x, \lambda_n^y \in [-1, 1]` and exact 2D Kronecker
  orthogonality of quantized steering vectors.
- `Papers.arxiv_2207_08588.aodSupport`, `Papers.arxiv_2207_08588.quantTile`,
  `Papers.arxiv_2207_08588.exists_mem_quantTile`,
  `Papers.arxiv_2207_08588.IsGroupQuantPair`:
  group angular support `\mathcal{A}_g` (`\eqref{eq_AoD_Supp}`), quantization cells
  `\boldsymbol{\lambda}_m^x, \boldsymbol{\lambda}_n^y`, complete `[-1, 1]` tile coverage, and
  quantized angle-pair selection `\eqref{eq_AOD_quantized_angles}`.
- `Papers.arxiv_2207_08588.rfBeamformer`, `Papers.arxiv_2207_08588.concatPairs`,
  `Papers.arxiv_2207_08588.rfBeamformer_isConstantModulus`,
  `Papers.arxiv_2207_08588.rfBeamformer_conjTranspose_mul_self`,
  `Papers.arxiv_2207_08588.rfBeamformer_transmitPower_eq`,
  `Papers.arxiv_2207_08588.effectiveChannelBlock_eq`:
  analog RF beamformer `\mathbf{F} = [\mathbf{F}_1, \dots, \mathbf{F}_G]` (`\eqref{eq_F}`,
  `\eqref{eq_F_g}`), constant-modulus (`C_5`),
  semi-unitarity `\mathbf{F}^H \mathbf{F} = \mathbf{I}`,
  and effective block channel `\boldsymbol{\mathcal{H}} = \mathbf{H}\mathbf{F}`
  (`\eqref{eq_H_eff}`).
- `Papers.arxiv_2207_08588.norm_phaseResponseVec_dot_steeringVec_le`,
  `Papers.arxiv_2207_08588.tendsto_phaseResponseVec_dot_steeringVec_zero`,
  `Papers.arxiv_2207_08588.tendsto_phaseMatrix_mulVec_steeringVec_zero`,
  `Papers.arxiv_2207_08588.tendsto_inv_sqrt_mul_phaseResponseVec_dot_steeringVec_zero`,
  `Papers.arxiv_2207_08588.exists_phaseResponseVec_dot_steeringVec_norm_eq_one`:
  Dirichlet-kernel bound, asymptotic inter-group interference suppression
  `\eqref{eq_approx_zero_proof}`, single-coordinate normalized limit, and counterexample witness
  when one coordinate coincides.
- `Papers.arxiv_2207_08588.exampleOne_rfBeamformer_witness`:
  concrete non-vacuity witness for Example 1 (`M = 16` and `M = 64` ULA, `K = G = 3` UEs at
  `55°`, `85°`, `135°` with `2°` spread).

## Source correspondence

- `\eqref{eq_steering_vec}` (`L556–560`): `norm_steeringVec_apply`, `sum_norm_sq_steeringVec`.
- `L562–574`: `quantAngle`, `quantAngle_mem_Icc`, `exp_sum_quantAngle_eq`,
  `dotProduct_star_steeringVec_quantAngle`.
- `\eqref{eq_AoD_Supp}` (`L578–595`): `aodSupport`, `aodSupport_subset_Icc`.
- `\eqref{eq_H_g}` & `\eqref{eq_H_eff}` (`L598–638`): `phaseResponseMatrix`, `concatChannelVecs`,
  `effectiveChannelBlock_eq`.
- `\eqref{eq_AOD_quantized_angles}` (`L650–666`): `quantTile`, `exists_mem_quantTile`,
  `IsGroupQuantPair`, `tendsto_quantAngle_of_mem_quantTile`.
- `\eqref{eq_approx_zero_proof}` (`L672–679`): `norm_phaseResponseVec_dot_steeringVec_le`,
  `tendsto_phaseResponseVec_dot_steeringVec_zero`, `tendsto_phaseMatrix_mulVec_steeringVec_zero`.
- `\eqref{eq_F_g}` & `\eqref{eq_F}` (`L682–692`): `rfBeamformer`, `concatPairs`,
  `rfBeamformer_isConstantModulus`, `rfBeamformer_conjTranspose_mul_self`.
- Example 1 (`L696–715`): `exampleOnePairs16`, `exampleOnePairs64`,
  `exampleOne_rfBeamformer_witness`.

## Formalization Notes

In `\eqref{eq_approx_zero_proof}` (`L672–679`), the asymptotic limit
`\lim_{M \to \infty} \mathbf{\Phi}_t \mathbf{e}(\hat{\lambda}_{m_g}^x, \hat{\lambda}_{n_g}^y) = 0`
is stated without normalizing `\mathbf{\Phi}_t` by `1 / \sqrt{M}` and without requiring separation
in both directional-cosine coordinates (`\gamma_x \neq \lambda_x \pmod 2` and
`\gamma_y \neq \lambda_y \pmod 2`). When one coordinate coincides (for instance
`(\gamma_x, \gamma_y) = (0, 1)` and `(\hat{\lambda}^x, \hat{\lambda}^y) = (0, 0)` on an odd square
URA `M_x = M_y = 2k + 1`),
`\|\boldsymbol{\phi}(\gamma_x, \gamma_y)^T \mathbf{e}(\hat{\lambda}^x, \hat{\lambda}^y)\| = 1` for
all `k \in \mathbb{N}` (`exists_quantized_phaseResponseVec_dot_steeringVec_norm_eq_one`). Both the
two-coordinate unnormalized limit and the single-coordinate `1 / \sqrt{M}`-normalized limit are
proved below.
-/

public section

namespace Papers.arxiv_2207_08588

open Complex Filter Matrix Topology
open scoped InnerProductSpace

/-! ### Steering vector modulus and unit-norm properties -/

section SteeringNorm

/-- Entrywise modulus of `steeringVec` at a 2D URA index `(m, n)`. -/
theorem norm_steeringVec_apply_pair (Mx My : ℕ) (d γx γy : ℝ) (m : Fin Mx) (n : Fin My) :
    ‖steeringVec Mx My d γx γy (finProdFinEquiv (m, n))‖ = (Real.sqrt (Mx * My))⁻¹ := by
  rw [steeringVec_apply_pair, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hx : ‖Complex.exp (Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ))‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have hy : ‖Complex.exp (Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ))‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  rw [hx, hy, mul_one, mul_one]

/-- Every entry of `steeringVec Mx My d γx γy` has modulus `(Real.sqrt (Mx * My))⁻¹`. -/
@[simp]
theorem norm_steeringVec_apply (Mx My : ℕ) (d γx γy : ℝ) (idx : Fin (Mx * My)) :
    ‖steeringVec Mx My d γx γy idx‖ = (Real.sqrt (Mx * My))⁻¹ := by
  rw [← finProdFinEquiv.apply_symm_apply idx]
  exact norm_steeringVec_apply_pair Mx My d γx γy
    (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unit-power property `\Vert e(\gamma_x, \gamma_y)\Vert_2^2 = 1` (`\eqref{eq_steering_vec}`). -/
theorem sum_norm_sq_steeringVec {Mx My : ℕ} (hMx : 0 < Mx) (hMy : 0 < My) (d γx γy : ℝ) :
    ∑ idx : Fin (Mx * My), ‖steeringVec Mx My d γx γy idx‖ ^ 2 = 1 := by
  simp only [norm_steeringVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  have hpos : (0 : ℝ) < (Mx : ℝ) * (My : ℝ) := by positivity
  rw [inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

end SteeringNorm

/-! ### Quantized angle-pairs and discrete Kronecker orthogonality -/

section QuantizedAngles

/-- Quantized directional-cosine angle `\lambda_m = -1 + (2m + 1) / N` for 0-indexed `m : Fin N`
(matching `-1 + (2m_{1\text{-idx}} - 1) / N` in `L562–568`). -/
noncomputable def quantAngle (N : ℕ) (m : Fin N) : ℝ :=
  -1 + (2 * (m : ℝ) + 1) / (N : ℝ)

/-- Definitional unfolding of `quantAngle`. -/
theorem quantAngle_def (N : ℕ) (m : Fin N) :
    quantAngle N m = -1 + (2 * (m : ℝ) + 1) / (N : ℝ) := by
  rw [quantAngle]

/-- Every quantized angle `quantAngle N m` lies in `[-1, 1]`. -/
theorem quantAngle_mem_Icc (N : ℕ) (m : Fin N) :
    quantAngle N m ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [quantAngle_def, Set.mem_Icc]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr m.pos
  have hm : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast m.isLt
  have h0 : 0 ≤ (2 * (m : ℝ) + 1) / (N : ℝ) := by positivity
  have h2 : (2 * (m : ℝ) + 1) / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- 1D geometric exponential orthogonality on the quantized angle grid. -/
theorem exp_sum_quantAngle_eq (N : ℕ) (m m' : Fin N) :
    ∑ p : Fin N,
      Complex.exp (Complex.I * (Real.pi * (p : ℝ) * (quantAngle N m - quantAngle N m'))) =
      if m = m' then (N : ℂ) else 0 := by
  split_ifs with hmm
  · subst hmm
    simp
  · have hNpos : 0 < N := m.pos
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hNcomplex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    let r : ℂ :=
      Complex.exp (Complex.I * ((Real.pi * (quantAngle N m - quantAngle N m') : ℝ) : ℂ))
    have hterm : ∀ p : Fin N,
        Complex.exp (Complex.I * (Real.pi * (p : ℝ) * (quantAngle N m - quantAngle N m'))) =
          r ^ (p : ℕ) := by
      intro p
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range]
    have hdiff : quantAngle N m - quantAngle N m' = 2 * ((m : ℝ) - (m' : ℝ)) / (N : ℝ) := by
      rw [quantAngle_def, quantAngle_def]
      field_simp [hNreal]
      ring
    have hr_ne : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨k, hk⟩ := hr1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hk' : ((quantAngle N m - quantAngle N m' : ℝ) : ℂ) = 2 * (k : ℂ) := by
        have hmul : Complex.I * (Real.pi : ℂ) * ((quantAngle N m - quantAngle N m' : ℝ) : ℂ) =
            Complex.I * (Real.pi : ℂ) * (2 * (k : ℂ)) := by
          calc Complex.I * (Real.pi : ℂ) * ((quantAngle N m - quantAngle N m' : ℝ) : ℂ)
            _ = Complex.I * ((Real.pi * (quantAngle N m - quantAngle N m') : ℝ) : ℂ) := by
                push_cast; ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = Complex.I * (Real.pi : ℂ) * (2 * (k : ℂ)) := by ring
        exact mul_left_cancel₀ (mul_ne_zero hI hpi) hmul
      have hk_real : quantAngle N m - quantAngle N m' = 2 * (k : ℝ) := by
        exact_mod_cast hk'
      rw [hdiff, div_eq_iff hNreal] at hk_real
      have hk_int : (m : ℤ) - (m' : ℤ) = k * (N : ℤ) := by
        have h2 : (m : ℝ) - (m' : ℝ) = (k : ℝ) * (N : ℝ) := by linarith
        exact_mod_cast h2
      have hm_lt : (m : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m.isLt
      have hm'_lt : (m' : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m'.isLt
      have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg _
      have hm'_nn : (0 : ℤ) ≤ (m' : ℤ) := Nat.cast_nonneg _
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have : k ≤ -1 := by omega
          nlinarith
        · rfl
        · have : 1 ≤ k := by omega
          nlinarith
      subst hk0
      simp only [zero_mul, sub_eq_zero] at hk_int
      exact hmm (Fin.ext (by exact_mod_cast hk_int))
    rw [geom_sum_eq hr_ne N]
    have hrN : r ^ N = 1 := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(m : ℤ) - (m' : ℤ), ?_⟩
      rw [hdiff]
      push_cast
      field_simp [hNcomplex]
    rw [hrN, sub_self, zero_div]

/-- Exact 2D Kronecker factorization of `phaseResponseVec ⬝ᵥ steeringVec`. -/
theorem phaseResponseVec_dot_steeringVec_eq (Mx My : ℕ) (d γx γy lamX lamY : ℝ) :
    phaseResponseVec Mx My d γx γy ⬝ᵥ steeringVec Mx My d lamX lamY =
      (Real.sqrt (Mx * My) : ℂ)⁻¹ *
        (∑ m : Fin Mx,
          Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * (γx - lamX) : ℝ) : ℂ))) *
        (∑ n : Fin My,
          Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * (γy - lamY) : ℝ) : ℂ))) := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [phaseResponseVec_apply_pair, steeringVec_apply_pair]
  have hterm : ∀ (m : Fin Mx) (n : Fin My),
      Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ)) *
        ((Real.sqrt (Mx * My) : ℂ)⁻¹ *
          (Complex.exp (Complex.I * ((2 * Real.pi * d * (m : ℝ) * lamX : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi * d * (n : ℝ) * lamY : ℝ) : ℂ)))) =
      (Real.sqrt (Mx * My) : ℂ)⁻¹ *
        (Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * (γx - lamX) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * (γy - lamY) : ℝ) : ℂ))) := by
    intro m n
    have hex : Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * d * (m : ℝ) * lamX : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * (γx - lamX) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hey : Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * d * (n : ℝ) * lamY : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * (γy - lamY) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ)) *
          ((Real.sqrt (Mx * My) : ℂ)⁻¹ *
            (Complex.exp (Complex.I * ((2 * Real.pi * d * (m : ℝ) * lamX : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * d * (n : ℝ) * lamY : ℝ) : ℂ))))
      _ = (Real.sqrt (Mx * My) : ℂ)⁻¹ *
          ((Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * γx : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * d * (m : ℝ) * lamX : ℝ) : ℂ))) *
            (Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * γy : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * d * (n : ℝ) * lamY : ℝ) : ℂ)))) := by
          ring
      _ = _ := by rw [hex, hey]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Exact 2D Kronecker factorization of `star (steeringVec ...) ⬝ᵥ steeringVec ...`. -/
theorem star_steeringVec_dot_steeringVec_eq (Mx My : ℕ) (d γx γy lamX lamY : ℝ) :
    star (steeringVec Mx My d γx γy) ⬝ᵥ steeringVec Mx My d lamX lamY =
      ((Mx * My : ℝ) : ℂ)⁻¹ *
        (∑ m : Fin Mx,
          Complex.exp (-Complex.I * ((2 * Real.pi * d * (m : ℝ) * (γx - lamX) : ℝ) : ℂ))) *
        (∑ n : Fin My,
          Complex.exp (-Complex.I * ((2 * Real.pi * d * (n : ℝ) * (γy - lamY) : ℝ) : ℂ))) := by
  have hstar : star (steeringVec Mx My d γx γy) =
      (Real.sqrt (Mx * My) : ℂ)⁻¹ • phaseResponseVec Mx My d γx γy := by
    rw [steeringVec_def, star_smul, star_star]
    simp
  rw [hstar, smul_dotProduct, smul_eq_mul, phaseResponseVec_dot_steeringVec_eq]
  have hsq : (Real.sqrt (Mx * My) : ℂ)⁻¹ * (Real.sqrt (Mx * My) : ℂ)⁻¹ =
      ((Mx * My : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [← mul_assoc, ← mul_assoc, hsq]

/-- Full 2D discrete Kronecker orthogonality of half-wavelength quantized steering vectors
(`L570–574`):
`e^H(λ_m^x, λ_n^y) e(λ_{m'}^x, λ_{n'}^y) = δ_{(m, n), (m', n')}`. -/
theorem dotProduct_star_steeringVec_quantAngle {Mx My : ℕ} (hMx : 0 < Mx) (hMy : 0 < My)
    (m : Fin Mx) (n : Fin My) (m' : Fin Mx) (n' : Fin My) :
    star (steeringVec Mx My (1 / 2) (quantAngle Mx m) (quantAngle My n)) ⬝ᵥ
      steeringVec Mx My (1 / 2) (quantAngle Mx m') (quantAngle My n') =
      if (m, n) = (m', n') then 1 else 0 := by
  rw [star_steeringVec_dot_steeringVec_eq]
  have hex : ∑ p : Fin Mx,
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (p : ℝ) *
        (quantAngle Mx m - quantAngle Mx m') : ℝ) : ℂ)) =
      if m' = m then (Mx : ℂ) else 0 := by
    rw [← exp_sum_quantAngle_eq Mx m' m]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    push_cast
    ring
  have hey : ∑ q : Fin My,
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (q : ℝ) *
        (quantAngle My n - quantAngle My n') : ℝ) : ℂ)) =
      if n' = n then (My : ℂ) else 0 := by
    rw [← exp_sum_quantAngle_eq My n' n]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hex, hey]
  have hMx' : (Mx : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMx.ne'
  have hMy' : (My : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMy.ne'
  by_cases hm : m = m' <;> by_cases hn : n = n'
  · subst hm; subst hn
    simp only [↓reduceIte]
    push_cast
    field_simp [hMx', hMy']
  · subst hm
    simp [Ne.symm hn, hn]
  · simp [Ne.symm hm, hm]
  · simp [Ne.symm hm, hm]

end QuantizedAngles

/-! ### AoD angular support, quantization tiles, and analog RF beamformer -/

section RFBeamformer

/-- Angular support `\mathcal{A}_g` of a UE group with mean angles `(\theta, \psi)` and spreads
`(\delta_\theta, \delta_\psi)` (`\eqref{eq_AoD_Supp}`). -/
noncomputable def aodSupport (θ δθ ψ δψ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ θ' ∈ Set.Icc (θ - δθ) (θ + δθ), ∃ ψ' ∈ Set.Icc (ψ - δψ) (ψ + δψ),
    p = (dirCosX θ' ψ', dirCosY θ' ψ')}

/-- Definitional unfolding of `aodSupport`. -/
theorem aodSupport_def (θ δθ ψ δψ : ℝ) :
    aodSupport θ δθ ψ δψ =
      {p : ℝ × ℝ | ∃ θ' ∈ Set.Icc (θ - δθ) (θ + δθ), ∃ ψ' ∈ Set.Icc (ψ - δψ) (ψ + δψ),
        p = (dirCosX θ' ψ', dirCosY θ' ψ')} := by
  rw [aodSupport]

/-- Membership characterization for `aodSupport`. -/
theorem mem_aodSupport_iff (θ δθ ψ δψ : ℝ) (p : ℝ × ℝ) :
    p ∈ aodSupport θ δθ ψ δψ ↔
      ∃ θ' ∈ Set.Icc (θ - δθ) (θ + δθ), ∃ ψ' ∈ Set.Icc (ψ - δψ) (ψ + δψ),
        p = (dirCosX θ' ψ', dirCosY θ' ψ') := by
  rw [aodSupport_def]
  rfl

/-- Every point of `aodSupport` lies in the directional-cosine square `[-1, 1] × [-1, 1]`. -/
theorem aodSupport_subset_Icc (θ δθ ψ δψ : ℝ) :
    aodSupport θ δθ ψ δψ ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  intro p hp
  rw [mem_aodSupport_iff] at hp
  obtain ⟨θ', _, ψ', _, rfl⟩ := hp
  exact Set.mk_mem_prod (dirCos_mem_Icc θ' ψ').1 (dirCos_mem_Icc θ' ψ').2

/-- Quantization boundary interval `\boldsymbol{\lambda}_m = [\lambda_m - 1/N, \lambda_m + 1/N]`
(`L664–666`). -/
noncomputable def quantTile (N : ℕ) (m : Fin N) : Set ℝ :=
  Set.Icc (quantAngle N m - (N : ℝ)⁻¹) (quantAngle N m + (N : ℝ)⁻¹)

/-- Definitional unfolding of `quantTile`. -/
theorem quantTile_def (N : ℕ) (m : Fin N) :
    quantTile N m = Set.Icc (quantAngle N m - (N : ℝ)⁻¹) (quantAngle N m + (N : ℝ)⁻¹) := by
  rw [quantTile]

/-- Membership characterization for `quantTile`. -/
@[simp]
theorem mem_quantTile_iff (N : ℕ) (m : Fin N) (γ : ℝ) :
    γ ∈ quantTile N m ↔ quantAngle N m - (N : ℝ)⁻¹ ≤ γ ∧ γ ≤ quantAngle N m + (N : ℝ)⁻¹ := by
  rw [quantTile_def, Set.mem_Icc]

/-- The quantized angle `quantAngle N m` lies in its own tile `quantTile N m`. -/
theorem quantAngle_mem_quantTile (N : ℕ) (m : Fin N) :
    quantAngle N m ∈ quantTile N m := by
  rw [mem_quantTile_iff]
  have h : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  exact ⟨by linarith, by linarith⟩

/-- Complete interval coverage (`L568`): for `0 < N`, the `N` quantization tiles `quantTile N m`
cover `[-1, 1]`. -/
theorem exists_mem_quantTile {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ m : Fin N, γ ∈ quantTile N m := by
  rw [Set.mem_Icc] at hγ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
    rw [mem_quantTile_iff, quantAngle_def]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    have hlow : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
    constructor
    · field_simp [hNne]
      linarith
    · field_simp [hNne]
      linarith
  · set x : ℝ := (γ + 1) * (N : ℝ) / 2
    have hx_nn : 0 ≤ x := by
      dsimp only [x]
      have : 0 ≤ (γ + 1) * (N : ℝ) := mul_nonneg (by linarith) hNpos.le
      linarith
    have hx_lt : x < (N : ℝ) := by
      dsimp only [x]
      rw [div_lt_iff₀ two_pos]
      nlinarith
    have hk_lt : ⌊x⌋₊ < N := (Nat.floor_lt hx_nn).mpr hx_lt
    refine ⟨⟨⌊x⌋₊, hk_lt⟩, ?_⟩
    rw [mem_quantTile_iff, quantAngle_def]
    have hk_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nn
    have hlt_k : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    dsimp only [x] at hk_le hlt_k
    have h1 : 2 * (⌊x⌋₊ : ℝ) ≤ (γ + 1) * (N : ℝ) := by linarith
    have h2 : (γ + 1) * (N : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) + 2 := by linarith
    constructor
    · calc -1 + (2 * (⌊x⌋₊ : ℝ) + 1) / (N : ℝ) - (N : ℝ)⁻¹
        _ = (-1 * (N : ℝ) + 2 * (⌊x⌋₊ : ℝ)) / (N : ℝ) := by field_simp [hNne]; ring
        _ ≤ γ := by rw [div_le_iff₀ hNpos]; linarith
    · calc γ
        _ ≤ (-1 * (N : ℝ) + (2 * (⌊x⌋₊ : ℝ) + 2)) / (N : ℝ) := by
            rw [le_div_iff₀ hNpos]
            linarith
        _ = -1 + (2 * (⌊x⌋₊ : ℝ) + 1) / (N : ℝ) + (N : ℝ)⁻¹ := by
            field_simp [hNne]
            ring

/-- Group quantized angle-pair selection predicate (`\eqref{eq_AOD_quantized_angles}`):
`(\gamma_x, \gamma_y)` lies in `quantTile Mx m ×ˢ quantTile My n`, belongs to group `g`'s angular
support `\mathcal{A}_g`, and lies outside `\mathcal{A}_t` for every `t ≠ g`. -/
def IsGroupQuantPair {G : ℕ} (Mx My : ℕ)
    (θ δθ ψ δψ : Fin G → ℝ) (g : Fin G)
    (m : Fin Mx) (n : Fin My) (γx γy : ℝ) : Prop :=
  (γx, γy) ∈ quantTile Mx m ×ˢ quantTile My n ∧
    (γx, γy) ∈ aodSupport (θ g) (δθ g) (ψ g) (δψ g) ∧
    ∀ t : Fin G, t ≠ g → (γx, γy) ∉ aodSupport (θ t) (δθ t) (ψ t) (δψ t)

/-- Definitional unfolding of `IsGroupQuantPair`. -/
theorem isGroupQuantPair_def {G : ℕ} (Mx My : ℕ)
    (θ δθ ψ δψ : Fin G → ℝ) (g : Fin G)
    (m : Fin Mx) (n : Fin My) (γx γy : ℝ) :
    IsGroupQuantPair Mx My θ δθ ψ δψ g m n γx γy =
      ((γx, γy) ∈ quantTile Mx m ×ˢ quantTile My n ∧
        (γx, γy) ∈ aodSupport (θ g) (δθ g) (ψ g) (δψ g) ∧
        ∀ t : Fin G, t ≠ g → (γx, γy) ∉ aodSupport (θ t) (δθ t) (ψ t) (δψ t)) := by
  rw [IsGroupQuantPair]

/-- Equivalence characterization for `IsGroupQuantPair`. -/
theorem isGroupQuantPair_iff {G : ℕ} (Mx My : ℕ)
    (θ δθ ψ δψ : Fin G → ℝ) (g : Fin G)
    (m : Fin Mx) (n : Fin My) (γx γy : ℝ) :
    IsGroupQuantPair Mx My θ δθ ψ δψ g m n γx γy ↔
      (γx, γy) ∈ quantTile Mx m ×ˢ quantTile My n ∧
        (γx, γy) ∈ aodSupport (θ g) (δθ g) (ψ g) (δψ g) ∧
        ∀ t : Fin G, t ≠ g → (γx, γy) ∉ aodSupport (θ t) (δθ t) (ψ t) (δψ t) := by
  rw [isGroupQuantPair_def]

/-- Analog RF beamformer matrix `\mathbf{F} \in \mathbb{C}^{(M_x M_y) \times N_{RF}}`
whose `j`-th column is the quantized steering vector
`\mathbf{e}(\lambda_{m_j}^x, \lambda_{n_j}^y)`
(`\eqref{eq_F_g}`, `\eqref{eq_F}`). -/
noncomputable def rfBeamformer (Mx My : ℕ) (d : ℝ) {N_RF : ℕ}
    (pairs : Fin N_RF → Fin Mx × Fin My) : Matrix (Fin (Mx * My)) (Fin N_RF) ℂ :=
  Matrix.of fun i j ↦
    steeringVec Mx My d (quantAngle Mx (pairs j).1) (quantAngle My (pairs j).2) i

/-- Definitional unfolding of `rfBeamformer`. -/
theorem rfBeamformer_def (Mx My : ℕ) (d : ℝ) {N_RF : ℕ}
    (pairs : Fin N_RF → Fin Mx × Fin My) :
    rfBeamformer Mx My d pairs =
      Matrix.of fun i j ↦
        steeringVec Mx My d (quantAngle Mx (pairs j).1) (quantAngle My (pairs j).2) i := by
  rw [rfBeamformer]

/-- Entrywise evaluation of `rfBeamformer`. -/
@[simp]
theorem rfBeamformer_apply (Mx My : ℕ) (d : ℝ) {N_RF : ℕ}
    (pairs : Fin N_RF → Fin Mx × Fin My) (i : Fin (Mx * My)) (j : Fin N_RF) :
    rfBeamformer Mx My d pairs i j =
      steeringVec Mx My d (quantAngle Mx (pairs j).1) (quantAngle My (pairs j).2) i := by
  rw [rfBeamformer_def, Matrix.of_apply]

/-- Concatenation of per-group quantized angle-pair lists into a global list indexed by
`Fin (\sum_g N_{RF, g})` (`\eqref{eq_F}`). -/
def concatPairs {G Mx My : ℕ} {N_RF : Fin G → ℕ}
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (j : Fin (∑ g : Fin G, N_RF g)) : Fin Mx × Fin My :=
  groupPairs (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

/-- Definitional unfolding of `concatPairs`. -/
theorem concatPairs_def {G Mx My : ℕ} {N_RF : Fin G → ℕ}
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My) :
    concatPairs groupPairs =
      fun j ↦ groupPairs (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 := by
  funext j
  rw [concatPairs]

/-- Evaluation of `concatPairs` at a group-local block index `finSigmaFinEquiv ⟨g, j⟩`. -/
@[simp]
theorem concatPairs_apply_sigma {G Mx My : ℕ} {N_RF : Fin G → ℕ}
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (g : Fin G) (j : Fin (N_RF g)) :
    concatPairs groupPairs (finSigmaFinEquiv ⟨g, j⟩) = groupPairs g j := by
  rw [concatPairs_def]
  dsimp only
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- `concatPairs` is injective whenever each group's angle-pair list is injective and distinct
groups select disjoint angle-pairs. -/
theorem concatPairs_injective {G Mx My : ℕ} {N_RF : Fin G → ℕ}
    {groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My}
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂) :
    Function.Injective (concatPairs groupPairs) := by
  intro a b hab
  rw [concatPairs_def] at hab
  dsimp only at hab
  set pa := finSigmaFinEquiv.symm a with hpa
  set pb := finSigmaFinEquiv.symm b with hpb
  have hg : pa.1 = pb.1 := by
    by_contra hne
    exact hdisj pa.1 pb.1 hne pa.2 pb.2 hab
  rcases pa with ⟨ga, ja⟩
  rcases pb with ⟨gb, jb⟩
  dsimp only at hg hab
  subst hg
  have hj : ja = jb := hinj ga hab
  subst hj
  exact finSigmaFinEquiv.symm.injective (hpa.symm.trans hpb)

/-- Constant-modulus property `C_5` (`L691`): every entry of `rfBeamformer Mx My d pairs` has
modulus `(Real.sqrt (Mx * My))⁻¹`. -/
theorem rfBeamformer_isConstantModulus {Mx My : ℕ} (d : ℝ) {N_RF : ℕ}
    (pairs : Fin N_RF → Fin Mx × Fin My) :
    IsConstantModulus (rfBeamformer Mx My d pairs) := by
  rw [isConstantModulus_def]
  intro i j
  rw [rfBeamformer_apply, norm_steeringVec_apply, Nat.cast_mul]

/-- Semi-unitarity `\mathbf{F}^H \mathbf{F} = \mathbf{I}_{N_{RF}}` (`L692`) of the half-wavelength
analog RF beamformer whenever the selected quantized angle-pairs are distinct. -/
theorem rfBeamformer_conjTranspose_mul_self {Mx My : ℕ} (hMx : 0 < Mx) (hMy : 0 < My)
    {N_RF : ℕ} {pairs : Fin N_RF → Fin Mx × Fin My} (hp : Function.Injective pairs) :
    (rfBeamformer Mx My (1 / 2) pairs)ᴴ * rfBeamformer Mx My (1 / 2) pairs = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol : ∑ i : Fin (Mx * My),
      (rfBeamformer Mx My (1 / 2) pairs)ᴴ j i * rfBeamformer Mx My (1 / 2) pairs i k =
      star (steeringVec Mx My (1 / 2) (quantAngle Mx (pairs j).1) (quantAngle My (pairs j).2)) ⬝ᵥ
        steeringVec Mx My (1 / 2) (quantAngle Mx (pairs k).1) (quantAngle My (pairs k).2) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, rfBeamformer_apply, rfBeamformer_apply, Pi.star_apply]
  rw [hcol, dotProduct_star_steeringVec_quantAngle hMx hMy]
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hpair : (pairs j) ≠ (pairs k) := fun h ↦ hjk (hp h)
    have hprod : ((pairs j).1, (pairs j).2) ≠ ((pairs k).1, (pairs k).2) := by
      intro h
      exact hpair (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    simp [hjk, hprod]

/-- Transmit power simplification `transmitPower F B = \sum_k \Vert b_k\Vert^2` (`C_3` in
`\eqref{eq_obj_2_BB}`) for the semi-unitary analog RF beamformer. -/
theorem rfBeamformer_transmitPower_eq {Mx My K N_RF : ℕ} (hMx : 0 < Mx) (hMy : 0 < My)
    {pairs : Fin N_RF → Fin Mx × Fin My} (hp : Function.Injective pairs)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) :
    transmitPower (rfBeamformer Mx My (1 / 2) pairs) B = ∑ k : Fin K, ‖B k‖ ^ 2 :=
  transmitPower_eq_sum_norm_sq_of_semiUnitary
    (rfBeamformer_conjTranspose_mul_self hMx hMy hp) B

/-- Concatenation of group-indexed UE channel vectors
`\mathbf{H} = [\mathbf{H}_1^T, \dots, \mathbf{H}_G^T]^T` (`L618–624`). -/
def concatChannelVecs {G M : ℕ} {K_grp : Fin G → ℕ}
    (h_grp : ∀ t : Fin G, Fin (K_grp t) → Fin M → ℂ)
    (idx : Fin (∑ t : Fin G, K_grp t)) : Fin M → ℂ :=
  h_grp (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2

/-- Definitional unfolding of `concatChannelVecs`. -/
theorem concatChannelVecs_def {G M : ℕ} {K_grp : Fin G → ℕ}
    (h_grp : ∀ t : Fin G, Fin (K_grp t) → Fin M → ℂ) :
    concatChannelVecs h_grp =
      fun idx ↦ h_grp (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 := by
  funext idx
  rw [concatChannelVecs]

/-- Row evaluation of `concatChannelVecs` at a group-local UE index `finSigmaFinEquiv ⟨t, k⟩`. -/
@[simp]
theorem concatChannelVecs_apply_sigma {G M : ℕ} {K_grp : Fin G → ℕ}
    (h_grp : ∀ t : Fin G, Fin (K_grp t) → Fin M → ℂ) (t : Fin G) (k : Fin (K_grp t)) :
    concatChannelVecs h_grp (finSigmaFinEquiv ⟨t, k⟩) = h_grp t k := by
  rw [concatChannelVecs_def]
  dsimp only
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Block-matrix identity `\boldsymbol{\mathcal{H}}_{t, g} = \mathbf{H}_t \mathbf{F}_g`
for the effective baseband channel `\boldsymbol{\mathcal{H}} = \mathbf{H} \mathbf{F}`
(`\eqref{eq_H_eff}`). -/
theorem effectiveChannelBlock_eq {G Mx My : ℕ} {K_grp N_RF : Fin G → ℕ} (d : ℝ)
    (h_grp : ∀ t : Fin G, Fin (K_grp t) → Fin (Mx * My) → ℂ)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (t g : Fin G) (k : Fin (K_grp t)) (j : Fin (N_RF g)) :
    (channelMatrix (concatChannelVecs h_grp) * rfBeamformer Mx My d (concatPairs groupPairs))
        (finSigmaFinEquiv ⟨t, k⟩) (finSigmaFinEquiv ⟨g, j⟩) =
      (channelMatrix (h_grp t) * rfBeamformer Mx My d (groupPairs g)) k j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [channelMatrix_apply, concatChannelVecs_apply_sigma, channelMatrix_apply,
    rfBeamformer_apply, concatPairs_apply_sigma, rfBeamformer_apply]

end RFBeamformer

/-! ### Asymptotic inter-group interference suppression and counterexample -/

section AsymptoticInterference

private lemma norm_geom_exp_sum_le (N : ℕ) {θ : ℝ}
    (hθ : Complex.exp (-Complex.I * (θ : ℂ)) ≠ 1) :
    ‖∑ p : Fin N, Complex.exp (-Complex.I * (((p : ℝ) * θ : ℝ) : ℂ))‖ ≤
      2 / ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ := by
  let r : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hterm : ∀ p : Fin N,
      Complex.exp (-Complex.I * (((p : ℝ) * θ : ℝ) : ℂ)) = r ^ (p : ℕ) := by
    intro p
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hθ N, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hr_norm : ‖r‖ = 1 := by
    dsimp only [r]
    have hre : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hre, Complex.norm_exp_I_mul_ofReal]
  calc ‖r ^ N - 1‖
    _ ≤ ‖r ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖r‖ ^ N + 1 := by rw [norm_pow, norm_one]
    _ = 2 := by rw [hr_norm, one_pow]; norm_num

/-- Exact Dirichlet-kernel / geometric-sum modulus bound for the inner product between a path
phase response vector `\boldsymbol{\phi}(\gamma_x, \gamma_y)` and a half-wavelength steering
vector
`\mathbf{e}(\lambda_x, \lambda_y)`. -/
theorem norm_phaseResponseVec_dot_steeringVec_le {Mx My : ℕ} {γx γy lamX lamY : ℝ}
    (hx : Complex.exp (-Complex.I * ((Real.pi * (γx - lamX) : ℝ) : ℂ)) ≠ 1)
    (hy : Complex.exp (-Complex.I * ((Real.pi * (γy - lamY) : ℝ) : ℂ)) ≠ 1) :
    ‖phaseResponseVec Mx My (1 / 2) γx γy ⬝ᵥ steeringVec Mx My (1 / 2) lamX lamY‖ ≤
      (Real.sqrt (Mx * My))⁻¹ *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γx - lamX) : ℝ) : ℂ)) - 1‖) *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γy - lamY) : ℝ) : ℂ)) - 1‖) := by
  rw [phaseResponseVec_dot_steeringVec_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hex : ∑ m : Fin Mx,
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX) : ℝ) : ℂ)) =
      ∑ m : Fin Mx, Complex.exp (-Complex.I * (((m : ℝ) * (Real.pi * (γx - lamX)) : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    push_cast
    ring
  have hey : ∑ n : Fin My,
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (γy - lamY) : ℝ) : ℂ)) =
      ∑ n : Fin My, Complex.exp (-Complex.I * (((n : ℝ) * (Real.pi * (γy - lamY)) : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hex, hey]
  have bx := norm_geom_exp_sum_le Mx hx
  have by_ := norm_geom_exp_sum_le My hy
  have h1 : (Real.sqrt (Mx * My))⁻¹ *
      ‖∑ m : Fin Mx, Complex.exp (-Complex.I * (((m : ℝ) * (Real.pi * (γx - lamX)) : ℝ) : ℂ))‖ ≤
      (Real.sqrt (Mx * My))⁻¹ *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γx - lamX) : ℝ) : ℂ)) - 1‖) :=
    mul_le_mul_of_nonneg_left bx (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact mul_le_mul h1 by_ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (div_nonneg (by norm_num) (norm_nonneg _)))

private lemma tendsto_geom_bound_factor {γ lam₀ : ℝ} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hsep : Complex.exp (-Complex.I * ((Real.pi * (γ - lam₀) : ℝ) : ℂ)) ≠ 1) :
    Tendsto
      (fun k ↦ 2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γ - lam k) : ℝ) : ℂ)) - 1‖)
      atTop
      (𝓝 (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γ - lam₀) : ℝ) : ℂ)) - 1‖)) := by
  have hcont : Continuous
      (fun t : ℝ ↦ ‖Complex.exp (-Complex.I * ((Real.pi * (γ - t) : ℝ) : ℂ)) - 1‖) := by
    fun_prop
  have hden : Tendsto
      (fun k ↦ ‖Complex.exp (-Complex.I * ((Real.pi * (γ - lam k) : ℝ) : ℂ)) - 1‖)
      atTop
      (𝓝 ‖Complex.exp (-Complex.I * ((Real.pi * (γ - lam₀) : ℝ) : ℂ)) - 1‖) :=
    (hcont.tendsto lam₀).comp hlam
  have hne : ‖Complex.exp (-Complex.I * ((Real.pi * (γ - lam₀) : ℝ) : ℂ)) - 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsep)
  exact tendsto_const_nhds.div hden hne

private lemma eventually_exp_ne_one {γ lam₀ : ℝ} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hsep : Complex.exp (-Complex.I * ((Real.pi * (γ - lam₀) : ℝ) : ℂ)) ≠ 1) :
    ∀ᶠ k in atTop, Complex.exp (-Complex.I * ((Real.pi * (γ - lam k) : ℝ) : ℂ)) ≠ 1 := by
  have hcont : Continuous
      (fun t : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi * (γ - t) : ℝ) : ℂ))) := by
    fun_prop
  have htend : Tendsto
      (fun k ↦ Complex.exp (-Complex.I * ((Real.pi * (γ - lam k) : ℝ) : ℂ)))
      atTop
      (𝓝 (Complex.exp (-Complex.I * ((Real.pi * (γ - lam₀) : ℝ) : ℂ)))) :=
    (hcont.tendsto lam₀).comp hlam
  exact htend.eventually_ne hsep

/-- Asymptotic vanishing of
`\boldsymbol{\phi}(\gamma_x, \gamma_y)^T \mathbf{e}(\lambda_x, \lambda_y)`
as `M_x, M_y \to \infty` when both directional-cosine coordinates remain separated modulo `2` from
the limit `(\lambda_x^*, \lambda_y^*)`. -/
theorem tendsto_phaseResponseVec_dot_steeringVec_zero {Mx My : ℕ → ℕ}
    (hMx : Tendsto Mx atTop atTop) (hMy : Tendsto My atTop atTop)
    {γx γy lamX₀ lamY₀ : ℝ} {lamX lamY : ℕ → ℝ}
    (hlamX : Tendsto lamX atTop (𝓝 lamX₀)) (hlamY : Tendsto lamY atTop (𝓝 lamY₀))
    (hx : Complex.exp (-Complex.I * ((Real.pi * (γx - lamX₀) : ℝ) : ℂ)) ≠ 1)
    (hy : Complex.exp (-Complex.I * ((Real.pi * (γy - lamY₀) : ℝ) : ℂ)) ≠ 1) :
    Tendsto
      (fun k ↦ phaseResponseVec (Mx k) (My k) (1 / 2) γx γy ⬝ᵥ
        steeringVec (Mx k) (My k) (1 / 2) (lamX k) (lamY k))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hMxR : Tendsto (fun k ↦ (Mx k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hMx
  have hMyR : Tendsto (fun k ↦ (My k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hMy
  have hprod : Tendsto (fun k ↦ (Mx k : ℝ) * (My k : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ hMxR hMyR
  have hsqrt : Tendsto (fun k ↦ Real.sqrt ((Mx k : ℝ) * (My k : ℝ))) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.tendsto_atTop.mp hprod (max b 0 ^ 2)] with k hk
    exact le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le hk)
  have hinv : Tendsto (fun k ↦ (Real.sqrt ((Mx k : ℝ) * (My k : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hbx := tendsto_geom_bound_factor hlamX hx
  have hby := tendsto_geom_bound_factor hlamY hy
  have hrhs : Tendsto
      (fun k ↦ (Real.sqrt ((Mx k : ℝ) * (My k : ℝ)))⁻¹ *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γx - lamX k) : ℝ) : ℂ)) - 1‖) *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γy - lamY k) : ℝ) : ℂ)) - 1‖))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γx - lamX₀) : ℝ) : ℂ)) - 1‖) *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γy - lamY₀) : ℝ) : ℂ)) - 1‖) = 0 := by
      ring
    rw [← h0]
    exact (hinv.mul hbx).mul hby
  have hev_x := eventually_exp_ne_one hlamX hx
  have hev_y := eventually_exp_ne_one hlamY hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hev_x, hev_y] with k hxk hyk
  exact norm_phaseResponseVec_dot_steeringVec_le hxk hyk

/-- Slow time-varying phase response matrix `\mathbf{\Phi} \in \mathbb{C}^{L \times M}`
(`L388`, `L614`) with `l`-th row `\boldsymbol{\phi}(\gamma_{x, l}, \gamma_{y, l})`. -/
noncomputable def phaseResponseMatrix {L : ℕ} (Mx My : ℕ) (d : ℝ)
    (γx γy : Fin L → ℝ) : Matrix (Fin L) (Fin (Mx * My)) ℂ :=
  Matrix.of fun l ↦ phaseResponseVec Mx My d (γx l) (γy l)

/-- Definitional unfolding of `phaseResponseMatrix`. -/
theorem phaseResponseMatrix_def {L : ℕ} (Mx My : ℕ) (d : ℝ) (γx γy : Fin L → ℝ) :
    phaseResponseMatrix Mx My d γx γy =
      Matrix.of fun l ↦ phaseResponseVec Mx My d (γx l) (γy l) := by
  rw [phaseResponseMatrix]

/-- Row evaluation of `phaseResponseMatrix`. -/
@[simp]
theorem phaseResponseMatrix_apply {L : ℕ} (Mx My : ℕ) (d : ℝ)
    (γx γy : Fin L → ℝ) (l : Fin L) (i : Fin (Mx * My)) :
    phaseResponseMatrix Mx My d γx γy l i = phaseResponseVec Mx My d (γx l) (γy l) i := by
  rw [phaseResponseMatrix_def, Matrix.of_apply]

/-- Matrix limit `\lim_{M \to \infty} \mathbf{\Phi}_t \mathbf{e}(\lambda_x, \lambda_y) = 0`
(`\eqref{eq_approx_zero_proof}`) under two-coordinate directional-cosine separation for each
path. -/
theorem tendsto_phaseMatrix_mulVec_steeringVec_zero {L : ℕ} {Mx My : ℕ → ℕ}
    (hMx : Tendsto Mx atTop atTop) (hMy : Tendsto My atTop atTop)
    {γx γy : Fin L → ℝ} {lamX₀ lamY₀ : ℝ} {lamX lamY : ℕ → ℝ}
    (hlamX : Tendsto lamX atTop (𝓝 lamX₀)) (hlamY : Tendsto lamY atTop (𝓝 lamY₀))
    (hx : ∀ l : Fin L, Complex.exp (-Complex.I * ((Real.pi * (γx l - lamX₀) : ℝ) : ℂ)) ≠ 1)
    (hy : ∀ l : Fin L, Complex.exp (-Complex.I * ((Real.pi * (γy l - lamY₀) : ℝ) : ℂ)) ≠ 1) :
    Tendsto
      (fun k ↦ phaseResponseMatrix (Mx k) (My k) (1 / 2) γx γy *ᵥ
        steeringVec (Mx k) (My k) (1 / 2) (lamX k) (lamY k))
      atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro l
  have hrow : ∀ k, (phaseResponseMatrix (Mx k) (My k) (1 / 2) γx γy *ᵥ
      steeringVec (Mx k) (My k) (1 / 2) (lamX k) (lamY k)) l =
      phaseResponseVec (Mx k) (My k) (1 / 2) (γx l) (γy l) ⬝ᵥ
        steeringVec (Mx k) (My k) (1 / 2) (lamX k) (lamY k) := by
    intro k
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phaseResponseMatrix_apply]
  simp_rw [hrow]
  exact tendsto_phaseResponseVec_dot_steeringVec_zero hMx hMy hlamX hlamY (hx l) (hy l)

/-- Any sequence of quantized angles `quantAngle (M k) (m k)` whose tiles `quantTile (M k) (m k)`
contain `\gamma(k) \to \gamma_0` converges to `\gamma_0` as `M(k) \to \infty`. -/
theorem tendsto_quantAngle_of_mem_quantTile {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {m : ∀ k, Fin (M k)} {γ : ℕ → ℝ} {γ₀ : ℝ}
    (hγ : Tendsto γ atTop (𝓝 γ₀))
    (hmem : ∀ k, γ k ∈ quantTile (M k) (m k)) :
    Tendsto (fun k ↦ quantAngle (M k) (m k)) atTop (𝓝 γ₀) := by
  have hMR : Tendsto (fun k ↦ (M k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hinv : Tendsto (fun k ↦ (M k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hMR
  have hlow : Tendsto (fun k ↦ γ k - (M k : ℝ)⁻¹) atTop (𝓝 γ₀) := by
    simpa only [sub_zero] using hγ.sub hinv
  have hhigh : Tendsto (fun k ↦ γ k + (M k : ℝ)⁻¹) atTop (𝓝 γ₀) := by
    simpa only [add_zero] using hγ.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk := (mem_quantTile_iff (M k) (m k) (γ k)).mp (hmem k)
    linarith
  · have hk := (mem_quantTile_iff (M k) (m k) (γ k)).mp (hmem k)
    linarith

/-- Normalized interference inner product
`(M_x M_y)^{-1/2} \boldsymbol{\phi}(\gamma_x, \gamma_y)^T
\mathbf{e}(\lambda_x, \lambda_y)` vanishes as `M_y \to \infty` even when only the `y`-coordinate
remains separated modulo `2` (and for arbitrary `M_x` and `\lambda_x`). -/
theorem tendsto_inv_sqrt_mul_phaseResponseVec_dot_steeringVec_zero {Mx My : ℕ → ℕ}
    (hMy : Tendsto My atTop atTop)
    {γx γy lamY₀ : ℝ} {lamX lamY : ℕ → ℝ}
    (hlamY : Tendsto lamY atTop (𝓝 lamY₀))
    (hy : Complex.exp (-Complex.I * ((Real.pi * (γy - lamY₀) : ℝ) : ℂ)) ≠ 1) :
    Tendsto
      (fun k ↦ ((Real.sqrt (Mx k * My k) : ℂ)⁻¹ •
        phaseResponseVec (Mx k) (My k) (1 / 2) γx γy) ⬝ᵥ
          steeringVec (Mx k) (My k) (1 / 2) (lamX k) (lamY k))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hMyR : Tendsto (fun k ↦ (My k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hMy
  have hinv_y : Tendsto (fun k ↦ (My k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hMyR
  have hby := tendsto_geom_bound_factor hlamY hy
  have hrhs : Tendsto
      (fun k ↦ (My k : ℝ)⁻¹ *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γy - lamY k) : ℝ) : ℂ)) - 1‖))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) *
        (2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γy - lamY₀) : ℝ) : ℂ)) - 1‖) = 0 := by ring
    rw [← h0]
    exact hinv_y.mul hby
  have hev_y := eventually_exp_ne_one hlamY hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hev_y] with k hyk
  rw [smul_dotProduct, smul_eq_mul, phaseResponseVec_dot_steeringVec_eq]
  have hsq : (Real.sqrt (Mx k * My k) : ℂ)⁻¹ * (Real.sqrt (Mx k * My k) : ℂ)⁻¹ =
      (((Mx k : ℝ) * (My k : ℝ)) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hrearr : (Real.sqrt (Mx k * My k) : ℂ)⁻¹ *
      ((Real.sqrt (Mx k * My k) : ℂ)⁻¹ *
        (∑ m : Fin (Mx k), Complex.exp
          (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))) *
        (∑ n : Fin (My k), Complex.exp
          (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (γy - lamY k) : ℝ) : ℂ)))) =
      (((Mx k : ℝ) * (My k : ℝ)) : ℂ)⁻¹ *
        (∑ m : Fin (Mx k), Complex.exp
          (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))) *
        (∑ n : Fin (My k), Complex.exp
          (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (γy - lamY k) : ℝ) : ℂ))) := by
    rw [← mul_assoc, ← mul_assoc, hsq]
  rw [hrearr, norm_mul, norm_mul, norm_inv, Complex.norm_mul]
  simp only [Complex.norm_real, Real.norm_natCast]
  have hx_bound : ‖∑ m : Fin (Mx k),
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))‖ ≤
      (Mx k : ℝ) := by
    calc ‖∑ m : Fin (Mx k),
          Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))‖
      _ ≤ ∑ m : Fin (Mx k), ‖Complex.exp
          (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = (Mx k : ℝ) := by
          have h1 : ∀ m : Fin (Mx k),
              ‖Complex.exp
                (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))‖ =
                1 := by
            intro m
            have hre :
                -Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ) =
                Complex.I * ((-(2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k)) : ℝ) : ℂ) := by
              push_cast
              ring
            rw [hre, Complex.norm_exp_I_mul_ofReal]
          simp_rw [h1]
          simp
  have hy_bound : ‖∑ n : Fin (My k),
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (γy - lamY k) : ℝ) : ℂ))‖ ≤
      2 / ‖Complex.exp (-Complex.I * ((Real.pi * (γy - lamY k) : ℝ) : ℂ)) - 1‖ := by
    have hey : ∑ n : Fin (My k),
        Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (γy - lamY k) : ℝ) : ℂ)) =
        ∑ n : Fin (My k),
          Complex.exp (-Complex.I * (((n : ℝ) * (Real.pi * (γy - lamY k)) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      push_cast
      ring
    rw [hey]
    exact norm_geom_exp_sum_le (My k) hyk
  have hprod_le : ((Mx k : ℝ) * (My k : ℝ))⁻¹ *
      ‖∑ m : Fin (Mx k),
        Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))‖ ≤
      (My k : ℝ)⁻¹ := by
    by_cases hMx0 : Mx k = 0
    · simp [hMx0]
    · have hMx_ne : (Mx k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMx0
      calc ((Mx k : ℝ) * (My k : ℝ))⁻¹ *
          ‖∑ m : Fin (Mx k), Complex.exp
            (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (γx - lamX k) : ℝ) : ℂ))‖
        _ ≤ ((Mx k : ℝ) * (My k : ℝ))⁻¹ * (Mx k : ℝ) :=
            mul_le_mul_of_nonneg_left hx_bound (by positivity)
        _ = (My k : ℝ)⁻¹ := by
            rw [mul_inv, mul_comm (Mx k : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hMx_ne, mul_one]
  exact mul_le_mul hprod_le hy_bound (norm_nonneg _) (by positivity)

private lemma alt_sum_odd_eq_one (k : ℕ) :
    (∑ n : Fin (2 * k + 1), (-1 : ℂ) ^ (n : ℕ)) = 1 := by
  rw [Fin.sum_univ_castSucc]
  have heven : (∑ n : Fin (2 * k), (-1 : ℂ) ^ ((Fin.castSucc n : Fin (2 * k + 1)) : ℕ)) = 0 := by
    simp only [Fin.val_castSucc]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1) (2 * k)]
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, sub_self, zero_div]
  have hlast : (-1 : ℂ) ^ ((Fin.last (2 * k) : Fin (2 * k + 1)) : ℕ) = 1 := by
    simp only [Fin.val_last]
    rw [pow_mul]
    norm_num
  rw [heven, hlast, zero_add]

/-- Counterexample witness to `\eqref{eq_approx_zero_proof}` when one directional-cosine
coordinate coincides: for `\gamma_x = \lambda_x = 0`, `\gamma_y = 0`, `\lambda_y = 1`, and
`M_x = M_y = 2k + 1`, the unnormalized inner product has modulus `1` for every
`k : \mathbb{N}`. -/
theorem exists_phaseResponseVec_dot_steeringVec_norm_eq_one (k : ℕ) :
    ‖phaseResponseVec (2 * k + 1) (2 * k + 1) (1 / 2) 0 0 ⬝ᵥ
      steeringVec (2 * k + 1) (2 * k + 1) (1 / 2) 0 1‖ = 1 := by
  rw [phaseResponseVec_dot_steeringVec_eq]
  have hx : (∑ m : Fin (2 * k + 1),
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (0 - 0) : ℝ) : ℂ))) =
      ((2 * k + 1 : ℕ) : ℂ) := by
    simp
  have hy : (∑ n : Fin (2 * k + 1),
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (0 - 1) : ℝ) : ℂ))) = 1 := by
    have hterm : ∀ n : Fin (2 * k + 1),
        Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (0 - 1) : ℝ) : ℂ)) =
          (-1 : ℂ) ^ (n : ℕ) := by
      intro n
      have hexp : -Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (0 - 1) : ℝ) : ℂ) =
          (n : ℕ) * ((Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp_rw [hterm]
    exact alt_sum_odd_eq_one k
  rw [hx, hy, mul_one]
  have hsqrt : (Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) : ℂ) =
      ((2 * k + 1 : ℕ) : ℂ) := by
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsqrt, inv_mul_cancel₀ hne, norm_one]

/-- Strengthened counterexample witness using an exact AoD directional cosine `(0, 1)` and an
exact quantized angle-pair `(quantAngle M idx, quantAngle M idx) = (0, 0)` on
`M_x = M_y = 2k + 1`:
the unnormalized inner product still has modulus `1` for every `k : \mathbb{N}`. -/
theorem exists_quantized_phaseResponseVec_dot_steeringVec_norm_eq_one (k : ℕ) :
    let M := 2 * k + 1
    let idx : Fin M := ⟨k, by omega⟩
    (dirCosX (Real.pi / 2) (Real.pi / 2), dirCosY (Real.pi / 2) (Real.pi / 2)) = (0, 1) ∧
      (0, 0) ∈ quantTile M idx ×ˢ quantTile M idx ∧
      ‖phaseResponseVec M M (1 / 2)
          (dirCosX (Real.pi / 2) (Real.pi / 2)) (dirCosY (Real.pi / 2) (Real.pi / 2)) ⬝ᵥ
        steeringVec M M (1 / 2) (quantAngle M idx) (quantAngle M idx)‖ = 1 := by
  intro M idx
  have hdir : (dirCosX (Real.pi / 2) (Real.pi / 2), dirCosY (Real.pi / 2) (Real.pi / 2)) =
      (0, 1) := by
    simp [dirCosX_def, dirCosY_def]
  have hq : quantAngle M idx = 0 := by
    rw [quantAngle_def]
    have hval : (idx : ℝ) = (k : ℝ) := rfl
    rw [hval]
    have hcast : (M : ℝ) = 2 * (k : ℝ) + 1 := by
      dsimp only [M]
      push_cast
      ring
    rw [hcast, div_self (by positivity), neg_add_cancel]
  have htile : (0, 0) ∈ quantTile M idx ×ˢ quantTile M idx := by
    rw [← hq]
    exact Set.mk_mem_prod (quantAngle_mem_quantTile M idx) (quantAngle_mem_quantTile M idx)
  refine ⟨hdir, htile, ?_⟩
  rw [Prod.mk.injEq] at hdir
  rw [hdir.1, hdir.2, hq, phaseResponseVec_dot_steeringVec_eq]
  have hx : (∑ m : Fin M,
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (m : ℝ) * (0 - 0) : ℝ) : ℂ))) =
      (M : ℂ) := by
    simp
  have hy : (∑ n : Fin M,
      Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (1 - 0) : ℝ) : ℂ))) = 1 := by
    have hterm : ∀ n : Fin M,
        Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (1 - 0) : ℝ) : ℂ)) =
          (-1 : ℂ) ^ (n : ℕ) := by
      intro n
      have hconj :
          Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) * (n : ℝ) * (1 - 0) : ℝ) : ℂ)) =
          Complex.exp ((n : ℕ) * ((Real.pi : ℂ) * Complex.I)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-(n : ℤ), ?_⟩
        push_cast
        ring
      rw [hconj, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp_rw [hterm]
    exact alt_sum_odd_eq_one k
  rw [hx, hy, mul_one]
  have hsqrt : (Real.sqrt ((M : ℝ) * (M : ℝ)) : ℂ) = (M : ℂ) := by
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsqrt, inv_mul_cancel₀ hne, norm_one]

end AsymptoticInterference

/-! ### Example 1 non-vacuity witness (`M = 16` and `M = 64` ULA, `K = G = 3`) -/

section ExampleOne

/-- Quantized angle-pairs for Example 1 (`L696–715`) with `M_x = 16, M_y = 1` ULA
covering `\psi_1 = 55^\circ`, `\psi_2 = 85^\circ`, `\psi_3 = 135^\circ`. -/
def exampleOnePairs16 : Fin 3 → Fin 16 × Fin 1
  | ⟨0, _⟩ => (⟨12, by omega⟩, 0)
  | ⟨1, _⟩ => (⟨8, by omega⟩, 0)
  | ⟨2, _⟩ => (⟨2, by omega⟩, 0)

/-- Quantized angle-pairs for Example 1 (`L696–715`) with `M_x = 64, M_y = 1` ULA
covering `\psi_1 = 55^\circ`, `\psi_2 = 85^\circ`, `\psi_3 = 135^\circ`. -/
def exampleOnePairs64 : Fin 3 → Fin 64 × Fin 1
  | ⟨0, _⟩ => (⟨50, by omega⟩, 0)
  | ⟨1, _⟩ => (⟨34, by omega⟩, 0)
  | ⟨2, _⟩ => (⟨9, by omega⟩, 0)

private lemma sqrt_two_bounds : (11 / 8 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 23 / 16 := by
  refine ⟨?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

private lemma sqrt_two_decimal_bounds :
    (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 := by
  refine ⟨?_, ?_⟩
  · refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma sqrt_three_decimal_bounds :
    (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  refine ⟨?_, ?_⟩
  · refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma cos_pi_div_three_sub_bounds {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1) :
    (1 / 2 : ℝ) * (1 - u ^ 2 / 2) + (173 / 200) * (u - u ^ 3 / 6) <
      Real.cos (Real.pi / 3 - u) ∧
    Real.cos (Real.pi / 3 - u) ≤ 1 / 2 + (174 / 200) * u := by
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := sqrt_three_decimal_bounds.1
  have h3_hi : Real.sqrt 3 < (174 / 100 : ℝ) := sqrt_three_decimal_bounds.2
  rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hcos_lo : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  have hcos_hi : Real.cos u ≤ 1 := Real.cos_le_one u
  have hsin_lo : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
  have hsin_hi : Real.sin u ≤ u := Real.sin_le hu_pos.le
  have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith)
  have hu3 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
  have hsin_diff_nn : 0 ≤ u - u ^ 3 / 6 := by linarith
  refine ⟨?_, ?_⟩
  · have hmul3 : (173 / 100 : ℝ) * (u - u ^ 3 / 6) < Real.sqrt 3 * Real.sin u :=
      mul_lt_mul'' h3_lo hsin_lo (by norm_num) hsin_diff_nn
    linarith
  · have hmul3 : Real.sqrt 3 * Real.sin u ≤ (174 / 100 : ℝ) * u :=
      mul_le_mul h3_hi.le hsin_hi hsin_nn (by norm_num)
    linarith

private lemma cos_pi_div_two_sub_bounds {u : ℝ} (hu_pos : 0 < u) :
    u - u ^ 3 / 6 < Real.cos (Real.pi / 2 - u) ∧ Real.cos (Real.pi / 2 - u) ≤ u := by
  rw [Real.cos_pi_div_two_sub]
  exact ⟨Real.sin_gt_sub_cube hu_pos, Real.sin_le hu_pos.le⟩

private lemma cos_bounds_of_Icc (a b : ℝ) {ψ lo hi : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hlo : a ≤ ψ) (hhi : ψ ≤ b)
    (hcos_b : lo < Real.cos b) (hcos_a : Real.cos a < hi) :
    lo < Real.cos ψ ∧ Real.cos ψ < hi := by
  have hge : Real.cos b ≤ Real.cos ψ := by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · exact le_rfl
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hb hlt).le
  have hle : Real.cos ψ ≤ Real.cos a := by
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact le_rfl
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) hlt).le
  exact ⟨lt_of_lt_of_le hcos_b hge, lt_of_le_of_lt hle hcos_a⟩

private lemma cos_deg55_bounds :
    (9 / 16 : ℝ) ≤ Real.cos (55 * Real.pi / 180) ∧ Real.cos (55 * Real.pi / 180) ≤ 19 / 32 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hang : 55 * Real.pi / 180 = Real.pi / 3 - Real.pi / 36 := by ring
  rw [hang]
  set u := Real.pi / 36
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_hi : u < 7 / 80 := by dsimp only [u]; linarith
  have hu_lo : 157 / 1800 < u := by dsimp only [u]; linarith
  have hu2 : u ^ 2 < (7 / 80) ^ 2 := by nlinarith
  have hu3 : u ^ 3 < (7 / 80) ^ 3 := by nlinarith [sq_nonneg u]
  obtain ⟨hb_lo, hb_hi⟩ := cos_pi_div_three_sub_bounds hu_pos (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma cos_deg53_57_bounds {ψ : ℝ}
    (hlo : 55 * Real.pi / 180 - 2 * Real.pi / 180 ≤ ψ)
    (hhi : ψ ≤ 55 * Real.pi / 180 + 2 * Real.pi / 180) :
    (1 / 2 : ℝ) < Real.cos ψ ∧ Real.cos ψ < 5 / 8 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  refine cos_bounds_of_Icc (53 * Real.pi / 180) (57 * Real.pi / 180)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · have hang : 57 * Real.pi / 180 = Real.pi / 3 - Real.pi / 60 := by ring
    rw [hang]
    set u := Real.pi / 60
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hu_hi : u < 21 / 400 := by dsimp only [u]; linarith
    have hu_lo : 157 / 3000 < u := by dsimp only [u]; linarith
    have hu2 : u ^ 2 < (21 / 400) ^ 2 := by nlinarith
    have hu3 : u ^ 3 < (21 / 400) ^ 3 := by nlinarith [sq_nonneg u]
    obtain ⟨hb_lo, _⟩ := cos_pi_div_three_sub_bounds hu_pos (by linarith)
    linarith
  · have hang : 53 * Real.pi / 180 = Real.pi / 3 - 7 * Real.pi / 180 := by ring
    rw [hang]
    set v := 7 * Real.pi / 180
    have hv_pos : 0 < v := by dsimp only [v]; linarith
    have hv_hi : v < 49 / 400 := by dsimp only [v]; linarith
    obtain ⟨_, hb_hi⟩ := cos_pi_div_three_sub_bounds hv_pos (by linarith)
    linarith

private lemma cos_deg85_bounds :
    (1 / 16 : ℝ) ≤ Real.cos (85 * Real.pi / 180) ∧ Real.cos (85 * Real.pi / 180) ≤ 3 / 32 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hang : 85 * Real.pi / 180 = Real.pi / 2 - Real.pi / 36 := by ring
  rw [hang]
  set u := Real.pi / 36
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_hi : u < 7 / 80 := by dsimp only [u]; linarith
  have hu_lo : 157 / 1800 < u := by dsimp only [u]; linarith
  have hu2 : u ^ 2 < (7 / 80) ^ 2 := by nlinarith
  have hu3 : u ^ 3 < (7 / 80) ^ 3 := by nlinarith [sq_nonneg u]
  obtain ⟨hb_lo, hb_hi⟩ := cos_pi_div_two_sub_bounds hu_pos
  exact ⟨by linarith, by linarith⟩

private lemma cos_deg83_87_bounds {ψ : ℝ}
    (hlo : 85 * Real.pi / 180 - 2 * Real.pi / 180 ≤ ψ)
    (hhi : ψ ≤ 85 * Real.pi / 180 + 2 * Real.pi / 180) :
    (0 : ℝ) < Real.cos ψ ∧ Real.cos ψ < 1 / 8 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  refine cos_bounds_of_Icc (83 * Real.pi / 180) (87 * Real.pi / 180)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · have hang : 87 * Real.pi / 180 = Real.pi / 2 - Real.pi / 60 := by ring
    rw [hang]
    set u := Real.pi / 60
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hu_hi : u < 21 / 400 := by dsimp only [u]; linarith
    have hu_lo : 157 / 3000 < u := by dsimp only [u]; linarith
    have hu2 : u ^ 2 < (21 / 400) ^ 2 := by nlinarith
    have hu3 : u ^ 3 < (21 / 400) ^ 3 := by nlinarith [sq_nonneg u]
    obtain ⟨hb_lo, _⟩ := cos_pi_div_two_sub_bounds hu_pos
    linarith
  · have hang : 83 * Real.pi / 180 = Real.pi / 2 - 7 * Real.pi / 180 := by ring
    rw [hang]
    set v := 7 * Real.pi / 180
    have hv_pos : 0 < v := by dsimp only [v]; linarith
    have hv_hi : v < 49 / 400 := by dsimp only [v]; linarith
    obtain ⟨_, hb_hi⟩ := cos_pi_div_two_sub_bounds hv_pos
    linarith

private lemma cos_deg135_bounds :
    -(23 / 32 : ℝ) ≤ Real.cos (135 * Real.pi / 180) ∧
      Real.cos (135 * Real.pi / 180) ≤ -(11 / 16 : ℝ) := by
  have hang : 135 * Real.pi / 180 = Real.pi - Real.pi / 4 := by ring
  rw [hang, Real.cos_pi_sub, Real.cos_pi_div_four]
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  exact ⟨by linarith, by linarith⟩

private lemma cos_deg133_137_bounds {ψ : ℝ}
    (hlo : 135 * Real.pi / 180 - 2 * Real.pi / 180 ≤ ψ)
    (hhi : ψ ≤ 135 * Real.pi / 180 + 2 * Real.pi / 180) :
    (-3 / 4 : ℝ) < Real.cos ψ ∧ Real.cos ψ < -5 / 8 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := sqrt_two_decimal_bounds.1
  have h2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := sqrt_two_decimal_bounds.2
  refine cos_bounds_of_Icc (133 * Real.pi / 180) (137 * Real.pi / 180)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · set y := Real.pi / 90
    have hy_pos : 0 < y := by dsimp only [y]; linarith
    have hy_hi : y < 7 / 200 := by dsimp only [y]; linarith
    have hang : 137 * Real.pi / 180 = Real.pi - (Real.pi / 4 - y) := by dsimp only [y]; ring
    rw [hang, Real.cos_pi_sub, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hcos_y_nn : 0 ≤ Real.cos y := by
      have : y ^ 2 < (7 / 200) ^ 2 := by nlinarith
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    have hsin_y_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy_pos.le (by linarith)
    have hmul_c : Real.sqrt 2 * Real.cos y ≤ (142 / 100 : ℝ) * 1 :=
      mul_le_mul h2_hi.le (Real.cos_le_one y) hcos_y_nn (by norm_num)
    have hmul_s : Real.sqrt 2 * Real.sin y ≤ (142 / 100 : ℝ) * y :=
      mul_le_mul h2_hi.le (Real.sin_le hy_pos.le) hsin_y_nn (by norm_num)
    linarith
  · set y := Real.pi / 90
    have hy_pos : 0 < y := by dsimp only [y]; linarith
    have hy_hi : y < 7 / 200 := by dsimp only [y]; linarith
    have hang : 133 * Real.pi / 180 = Real.pi - (Real.pi / 4 + y) := by dsimp only [y]; ring
    rw [hang, Real.cos_pi_sub, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hy2 : y ^ 2 < (7 / 200) ^ 2 := by nlinarith
    have hcos_diff_nn : 0 ≤ 1 - y ^ 2 / 2 := by linarith [pow_nonneg hy_pos.le 2]
    have hsin_y_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy_pos.le (by linarith)
    have hmul_c : (141 / 100 : ℝ) * (1 - y ^ 2 / 2) ≤ Real.sqrt 2 * Real.cos y :=
      mul_le_mul h2_lo.le Real.one_sub_sq_div_two_le_cos hcos_diff_nn (by norm_num)
    have hmul_s : Real.sqrt 2 * Real.sin y ≤ (142 / 100 : ℝ) * y :=
      mul_le_mul h2_hi.le (Real.sin_le hy_pos.le) hsin_y_nn (by norm_num)
    linarith

/-- Non-vacuity and faithfulness witness for Example 1 (`L696–715`): for `K = G = 3` UEs at
azimuths `\psi_1 = 55^\circ`, `\psi_2 = 85^\circ`, `\psi_3 = 135^\circ` with `2^\circ` spread and
`M = 16` (`exampleOnePairs16`) or `M = 64` (`exampleOnePairs64`) ULA antennas, the selected
quantized angle-pairs satisfy `IsGroupQuantPair`, constant-modulus `C_5`, and semi-unitarity
`\mathbf{F}^H \mathbf{F} = \mathbf{I}_3`. -/
theorem exampleOne_rfBeamformer_witness :
    let θ : Fin 3 → ℝ := fun _ ↦ Real.pi / 2
    let δθ : Fin 3 → ℝ := fun _ ↦ 0
    let ψ : Fin 3 → ℝ := fun g ↦
      match g with
      | ⟨0, _⟩ => 55 * Real.pi / 180
      | ⟨1, _⟩ => 85 * Real.pi / 180
      | ⟨2, _⟩ => 135 * Real.pi / 180
    let δψ : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi / 180
    (∀ g : Fin 3,
      IsGroupQuantPair 16 1 θ δθ ψ δψ g
        (exampleOnePairs16 g).1 (exampleOnePairs16 g).2
        (dirCosX (θ g) (ψ g)) (dirCosY (θ g) (ψ g))) ∧
    (∀ g : Fin 3,
      IsGroupQuantPair 64 1 θ δθ ψ δψ g
        (exampleOnePairs64 g).1 (exampleOnePairs64 g).2
        (dirCosX (θ g) (ψ g)) (dirCosY (θ g) (ψ g))) ∧
    IsConstantModulus (rfBeamformer 16 1 (1 / 2) exampleOnePairs16) ∧
    (rfBeamformer 16 1 (1 / 2) exampleOnePairs16)ᴴ *
      rfBeamformer 16 1 (1 / 2) exampleOnePairs16 = 1 ∧
    IsConstantModulus (rfBeamformer 64 1 (1 / 2) exampleOnePairs64) ∧
    (rfBeamformer 64 1 (1 / 2) exampleOnePairs64)ᴴ *
      rfBeamformer 64 1 (1 / 2) exampleOnePairs64 = 1 := by
  intro θ δθ ψ δψ
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hown_mem : ∀ g : Fin 3,
      (dirCosX (θ g) (ψ g), dirCosY (θ g) (ψ g)) ∈ aodSupport (θ g) (δθ g) (ψ g) (δψ g) := by
    intro g
    rw [mem_aodSupport_iff]
    refine ⟨θ g, ?_, ψ g, ?_, rfl⟩
    · simp only [θ, δθ, sub_zero, add_zero, Set.mem_Icc, le_rfl, and_self]
    · simp only [δψ, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
  have hdisj : ∀ (g t : Fin 3), t ≠ g →
      (dirCosX (θ g) (ψ g), dirCosY (θ g) (ψ g)) ∉ aodSupport (θ t) (δθ t) (ψ t) (δψ t) := by
    intro g t htg hmem
    rw [mem_aodSupport_iff] at hmem
    obtain ⟨θ', hθ', ψ', hψ', heq⟩ := hmem
    have hx_eq : dirCosX (θ g) (ψ g) = dirCosX θ' ψ' := congrArg Prod.fst heq
    have hθ_eq : θ' = Real.pi / 2 := by
      simp only [θ, δθ, sub_zero, add_zero, Set.mem_Icc] at hθ'
      linarith
    have hx_cos : Real.cos (ψ g) = Real.cos ψ' := by
      simpa only [dirCosX_def, θ, hθ_eq, Real.sin_pi_div_two, one_mul] using hx_eq
    have hψ_bounds : ψ t - 2 * Real.pi / 180 ≤ ψ' ∧ ψ' ≤ ψ t + 2 * Real.pi / 180 := by
      simpa only [δψ, Set.mem_Icc] using hψ'
    fin_cases g <;> fin_cases t
    · exact htg rfl
    · have hg := cos_deg55_bounds
      have ht := cos_deg83_87_bounds hψ_bounds.1 hψ_bounds.2
      dsimp only [ψ] at hx_cos
      linarith
    · have hg := cos_deg55_bounds
      have ht := cos_deg133_137_bounds hψ_bounds.1 hψ_bounds.2
      dsimp only [ψ] at hx_cos
      linarith
    · have hg := cos_deg85_bounds
      have ht := cos_deg53_57_bounds hψ_bounds.1 hψ_bounds.2
      dsimp only [ψ] at hx_cos
      linarith
    · exact htg rfl
    · have hg := cos_deg85_bounds
      have ht := cos_deg133_137_bounds hψ_bounds.1 hψ_bounds.2
      dsimp only [ψ] at hx_cos
      linarith
    · have hg := cos_deg135_bounds
      have ht := cos_deg53_57_bounds hψ_bounds.1 hψ_bounds.2
      dsimp only [ψ] at hx_cos
      linarith
    · have hg := cos_deg135_bounds
      have ht := cos_deg83_87_bounds hψ_bounds.1 hψ_bounds.2
      dsimp only [ψ] at hx_cos
      linarith
    · exact htg rfl
  have hy_tile : ∀ g : Fin 3, dirCosY (θ g) (ψ g) ∈ quantTile 1 (0 : Fin 1) := by
    intro g
    rw [mem_quantTile_iff, quantAngle_def]
    have hy_icc := (dirCos_mem_Icc (θ g) (ψ g)).2
    rw [Set.mem_Icc] at hy_icc
    norm_num
    exact hy_icc
  have hp16_2 : ∀ g : Fin 3, (exampleOnePairs16 g).2 = 0 := by
    intro g
    fin_cases g <;> rfl
  have hp64_2 : ∀ g : Fin 3, (exampleOnePairs64 g).2 = 0 := by
    intro g
    fin_cases g <;> rfl
  have h16 : ∀ g : Fin 3,
      IsGroupQuantPair 16 1 θ δθ ψ δψ g
        (exampleOnePairs16 g).1 (exampleOnePairs16 g).2
        (dirCosX (θ g) (ψ g)) (dirCosY (θ g) (ψ g)) := by
    intro g
    rw [isGroupQuantPair_iff]
    refine ⟨?_, hown_mem g, hdisj g⟩
    rw [hp16_2 g]
    refine Set.mk_mem_prod ?_ (hy_tile g)
    fin_cases g <;>
      simp only [exampleOnePairs16, mem_quantTile_iff, quantAngle_def, dirCosX_def, θ, ψ,
        Real.sin_pi_div_two, one_mul]
    · have hb := cos_deg55_bounds
      norm_num
      exact ⟨by linarith, by linarith⟩
    · have hb := cos_deg85_bounds
      norm_num
      exact ⟨by linarith, by linarith⟩
    · have hb := cos_deg135_bounds
      norm_num
      exact ⟨by linarith, by linarith⟩
  have h64 : ∀ g : Fin 3,
      IsGroupQuantPair 64 1 θ δθ ψ δψ g
        (exampleOnePairs64 g).1 (exampleOnePairs64 g).2
        (dirCosX (θ g) (ψ g)) (dirCosY (θ g) (ψ g)) := by
    intro g
    rw [isGroupQuantPair_iff]
    refine ⟨?_, hown_mem g, hdisj g⟩
    rw [hp64_2 g]
    refine Set.mk_mem_prod ?_ (hy_tile g)
    fin_cases g <;>
      simp only [exampleOnePairs64, mem_quantTile_iff, quantAngle_def, dirCosX_def, θ, ψ,
        Real.sin_pi_div_two, one_mul]
    · have hb := cos_deg55_bounds
      norm_num
      exact hb
    · have hb := cos_deg85_bounds
      norm_num
      exact hb
    · have hb := cos_deg135_bounds
      norm_num
      exact hb
  have hinj16 : Function.Injective exampleOnePairs16 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [exampleOnePairs16]
  have hinj64 : Function.Injective exampleOnePairs64 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [exampleOnePairs64]
  exact ⟨h16, h64,
    rfBeamformer_isConstantModulus (1 / 2) exampleOnePairs16,
    rfBeamformer_conjTranspose_mul_self (by norm_num) (by norm_num) hinj16,
    rfBeamformer_isConstantModulus (1 / 2) exampleOnePairs64,
    rfBeamformer_conjTranspose_mul_self (by norm_num) (by norm_num) hinj64⟩

end ExampleOne

end Papers.arxiv_2207_08588
