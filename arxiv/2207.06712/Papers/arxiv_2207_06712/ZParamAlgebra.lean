module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v1), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_06712.ThetaIdentities

import Mathlib.Tactic.Ring

/-!
# $z$-Parameterization Algebra and Computable $U_4$-Dissection for `arXiv:2207.06712`

Exact polynomial $z$-relations for the multiplier $\mathcal{A}$ and the generating series
$q \mathrm{pref}(q^4) D_7(q)$, together with a computable `List ℤ` polynomial evaluator and the
explicit $U_4$-dissection formula on polynomials in $z$.

## Main declarations

- `Papers.arxiv_2207_06712.ASeries_mul_eq_zSeries`:
  $\mathcal{A} (1 - 2z)^{13} (1 + 2 z_4)^{12} = z (1 - 2 z_4)^{12}$.
- `Papers.arxiv_2207_06712.prefactorLSeries_four_mul_q_diamondSeries_seven`:
  exact $z$-relation for $q \mathrm{pref}(q^4) D_7(q)$.
- `Papers.arxiv_2207_06712.U4Op_evalIntList_zSeries`:
  explicit $U_4$-projection formula on polynomials in $z$.
- `Papers.arxiv_2207_06712.evalIntList`, `Papers.arxiv_2207_06712.everyFourth`,
  `Papers.arxiv_2207_06712.listAdd`, `Papers.arxiv_2207_06712.listScale`,
  `Papers.arxiv_2207_06712.listMul`, `Papers.arxiv_2207_06712.listPow`,
  `Papers.arxiv_2207_06712.listTrim`, `Papers.arxiv_2207_06712.evalIntList_eq_of_listTrim_eq`:
  computable $\mathbb{Z}[Z]$ polynomial normalizer.

## Source correspondence

Supports the formalization of `main.tex` (`arXiv:2207.06712v2`)
Theorem `modeqntheorem`, equation `L1inx`, and Appendix `relationapu1`–`relationapux3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06712

open PowerSeries

/-! ### 1. $z$-Parameterization of $\mathcal{A}$ and $q \mathrm{pref}(q^4) D_7(q)$ -/

/-- Exact $z$-identity for $\mathcal{A}$:
$\mathcal{A} (1 - 2z)^{13} (1 + 2 z_4)^{12} = z (1 - 2 z_4)^{12}$. -/
theorem ASeries_mul_eq_zSeries :
    ASeries * (1 - 2 * zSeries) ^ 13 *
        (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 =
      zSeries * (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 := by
  set E1 := eulerProd 1 one_ne_zero
  set E2 := eulerProd 2 (NeZero.ne 2)
  set E4 := eulerProd 4 (NeZero.ne 4)
  set E8 := eulerProd 8 (NeZero.ne 8)
  set E16 := eulerProd 16 (NeZero.ne 16)
  set P4 := PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)
  set P16 := PowerSeries.expand 16 (NeZero.ne 16) (ramanujanPhi ℤ)
  set psi8 := PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)
  set z4 := PowerSeries.expand 4 (NeZero.ne 4) zSeries
  have huE1 : IsUnit E1 := isUnit_eulerProd 1 one_ne_zero
  have huE8 : IsUnit E8 := isUnit_eulerProd 8 (NeZero.ne 8)
  have huP4 : IsUnit P4 := isUnit_expand_ramanujanPhi 4 (NeZero.ne 4)
  have huP16 : IsUnit P16 := isUnit_expand_ramanujanPhi 16 (NeZero.ne 16)
  have hphi_neg : rescale (-1) (ramanujanPhi ℤ) * E2 = E1 ^ 2 := phiNegSeries_mul_eulerProd_two
  have hphi_neg4 : PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ)) * E8 =
      E4 ^ 2 := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4)) hphi_neg
    rw [map_mul, map_pow, expand_eulerProd (NeZero.ne 4) (NeZero.ne 2),
      expand_eulerProd (NeZero.ne 4) one_ne_zero] at h
    simpa [E4, E8] using h
  have hpsi8_eq : E8 * psi8 = E16 ^ 2 := by
    have h := congrArg (PowerSeries.expand 8 (NeZero.ne 8))
      (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_pow, expand_comp_expand (NeZero.ne 8) (NeZero.ne 2)] at h
    simpa [E8, E16, psi8, eulerProd_def, show (8 : ℕ) * 2 = 16 by norm_num] using h
  have hphi4 : PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) = P16 * (1 + 2 * z4) := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      phiSeries_eq_expand_four_phi_mul_one_add_two_z
    rw [map_mul, expand_comp_expand (NeZero.ne 4) (NeZero.ne 4), map_add, map_one, map_mul,
      map_ofNat] at h
    simpa [P16, z4, show (4 : ℕ) * 4 = 16 by norm_num] using h
  have hphi_neg4_z : PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ)) =
      P16 * (1 - 2 * z4) := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z
    rw [map_mul, expand_comp_expand (NeZero.ne 4) (NeZero.ne 4), map_sub, map_one, map_mul,
      map_ofNat] at h
    simpa [P16, z4, show (4 : ℕ) * 4 = 16 by norm_num] using h
  have hA_mul : E1 ^ 26 * E8 ^ 13 * ASeries =
      PowerSeries.X * E2 ^ 13 * E4 ^ 24 * E16 ^ 2 := by
    have h1 : E1 * PowerSeries.invOfUnit E1 1 = 1 := PowerSeries.mul_invOfUnit E1 1 (by simp [E1])
    have h8 : E8 * PowerSeries.invOfUnit E8 1 = 1 := PowerSeries.mul_invOfUnit E8 1 (by simp [E8])
    calc E1 ^ 26 * E8 ^ 13 * ASeries
        = PowerSeries.X * E2 ^ 13 * E4 ^ 24 * E16 ^ 2 *
            ((E1 * PowerSeries.invOfUnit E1 1) ^ 26 * (E8 * PowerSeries.invOfUnit E8 1) ^ 13) := by
          rw [ASeries_def]; ring
      _ = PowerSeries.X * E2 ^ 13 * E4 ^ 24 * E16 ^ 2 := by rw [h1, h8]; ring
  have hkey : (E1 ^ 26 * E8 ^ 13 * P4 ^ 13 * P16 ^ 12) *
      (ASeries * (1 - 2 * zSeries) ^ 13 * (1 + 2 * z4) ^ 12) =
      (E1 ^ 26 * E8 ^ 13 * P4 ^ 13 * P16 ^ 12) * (zSeries * (1 - 2 * z4) ^ 12) := by
    calc (E1 ^ 26 * E8 ^ 13 * P4 ^ 13 * P16 ^ 12) *
          (ASeries * (1 - 2 * zSeries) ^ 13 * (1 + 2 * z4) ^ 12)
        = (P4 * (1 - 2 * zSeries)) ^ 13 * (P16 * (1 + 2 * z4)) ^ 12 *
            (E1 ^ 26 * E8 ^ 13 * ASeries) := by ring
      _ = rescale (-1) (ramanujanPhi ℤ) ^ 13 * P4 ^ 12 *
            (PowerSeries.X * E2 ^ 13 * E4 ^ 24 * E16 ^ 2) := by
          rw [← phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z, ← hphi4, hA_mul]
      _ = (rescale (-1) (ramanujanPhi ℤ) * E2) ^ 13 * P4 ^ 12 * PowerSeries.X *
            ((E4 ^ 2) ^ 12 * E16 ^ 2) := by ring
      _ = (E1 ^ 2) ^ 13 * P4 ^ 12 * PowerSeries.X *
            ((PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ)) * E8) ^ 12 *
              (E8 * psi8)) := by
          rw [hphi_neg, hphi_neg4, hpsi8_eq]
      _ = E1 ^ 26 * E8 ^ 13 * P4 ^ 12 *
            (PowerSeries.X * psi8) *
            (PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ))) ^ 12 := by ring
      _ = E1 ^ 26 * E8 ^ 13 * P4 ^ 12 * (P4 * zSeries) * (P16 * (1 - 2 * z4)) ^ 12 := by
          rw [expand_four_phi_mul_zSeries, hphi_neg4_z]
      _ = (E1 ^ 26 * E8 ^ 13 * P4 ^ 13 * P16 ^ 12) * (zSeries * (1 - 2 * z4) ^ 12) := by ring
  exact (((((huE1.pow 26).mul (huE8.pow 13)).mul (huP4.pow 13)).mul
    (huP16.pow 12))).mul_left_cancel hkey

/-- Exact $z$-identity for $q \mathrm{pref}(q^4) D_7(q)$:
$\mathrm{pref}(q^4) \cdot q D_7(q) \cdot (1 + 2 z_4)^{12} (1 - 16 z^4)^{12} =
(1 - 2 z_4)^{12} z (1 + 2z)^{11} (1 + 4 z^2)^{12}$. -/
theorem prefactorLSeries_four_mul_q_diamondSeries_seven :
    PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries *
        (PowerSeries.X * diamondSeries 7) *
        (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        (1 - 16 * zSeries ^ 4) ^ 12 =
      (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        zSeries * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
  set E1 := eulerProd 1 one_ne_zero
  set E2 := eulerProd 2 (NeZero.ne 2)
  set E4 := eulerProd 4 (NeZero.ne 4)
  set E8 := eulerProd 8 (NeZero.ne 8)
  set E16 := eulerProd 16 (NeZero.ne 16)
  set P4 := PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)
  set P16 := PowerSeries.expand 16 (NeZero.ne 16) (ramanujanPhi ℤ)
  set psi8 := PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)
  set z4 := PowerSeries.expand 4 (NeZero.ne 4) zSeries
  have huE1 : IsUnit E1 := isUnit_eulerProd 1 one_ne_zero
  have huE8 : IsUnit E8 := isUnit_eulerProd 8 (NeZero.ne 8)
  have huP4 : IsUnit P4 := isUnit_expand_ramanujanPhi 4 (NeZero.ne 4)
  have huP16 : IsUnit P16 := isUnit_expand_ramanujanPhi 16 (NeZero.ne 16)
  have hpref4 : PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries * E8 ^ 13 =
      E4 ^ 26 * E16 ^ 2 := by
    have h8 : E8 * PowerSeries.invOfUnit E8 1 = 1 := PowerSeries.mul_invOfUnit E8 1 (by simp [E8])
    have hexp2 : PowerSeries.expand 4 (NeZero.ne 4) E2 = E8 := by
      simpa [E2, E8] using expand_eulerProd (NeZero.ne 4) (NeZero.ne 2)
    have hexp_inv : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit E2 1) =
        PowerSeries.invOfUnit E8 1 := by
      have hmul : E8 * PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit E2 1) = 1 := by
        rw [← hexp2, ← map_mul, PowerSeries.mul_invOfUnit E2 1 (by simp [E2]), map_one]
      calc PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit E2 1)
          = (PowerSeries.invOfUnit E8 1 * E8) *
              PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit E2 1) := by
            rw [PowerSeries.invOfUnit_mul E8 1 (by simp [E8]), one_mul]
        _ = PowerSeries.invOfUnit E8 1 := by rw [mul_assoc, hmul, mul_one]
    rw [prefactorLSeries_def, map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_eulerProd (NeZero.ne 4) one_ne_zero, expand_eulerProd (NeZero.ne 4) (NeZero.ne 4),
      hexp_inv]
    calc (E4 ^ 26 * E16 ^ 2 * PowerSeries.invOfUnit E8 1 ^ 13) * E8 ^ 13
        = E4 ^ 26 * E16 ^ 2 * (E8 * PowerSeries.invOfUnit E8 1) ^ 13 := by ring
      _ = E4 ^ 26 * E16 ^ 2 := by rw [h8, one_pow, mul_one]
  have hd7_mul : E1 ^ 22 * diamondSeries 7 = E2 ^ 7 := by
    have h1 : E1 * PowerSeries.invOfUnit E1 1 = 1 := PowerSeries.mul_invOfUnit E1 1 (by simp [E1])
    calc E1 ^ 22 * diamondSeries 7
        = E2 ^ 7 * (E1 * PowerSeries.invOfUnit E1 1) ^ 22 := by
          rw [diamondSeries_def]; ring
      _ = E2 ^ 7 := by rw [h1, one_pow, mul_one]
  have hphi_neg : rescale (-1) (ramanujanPhi ℤ) * E2 = E1 ^ 2 := phiNegSeries_mul_eulerProd_two
  have hphi_neg2 : PowerSeries.expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi ℤ)) * E4 =
      E2 ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) hphi_neg
    rw [map_mul, map_pow, expand_eulerProd (NeZero.ne 2) (NeZero.ne 2),
      expand_eulerProd (NeZero.ne 2) one_ne_zero] at h
    simpa [E2, E4] using h
  have hphi_neg4 : PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ)) * E8 =
      E4 ^ 2 := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4)) hphi_neg
    rw [map_mul, map_pow, expand_eulerProd (NeZero.ne 4) (NeZero.ne 2),
      expand_eulerProd (NeZero.ne 4) one_ne_zero] at h
    simpa [E4, E8] using h
  have hpsi8_eq : E8 * psi8 = E16 ^ 2 := by
    have h := congrArg (PowerSeries.expand 8 (NeZero.ne 8))
      (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_pow, expand_comp_expand (NeZero.ne 8) (NeZero.ne 2)] at h
    simpa [E8, E16, psi8, eulerProd_def, show (8 : ℕ) * 2 = 16 by norm_num] using h
  have hphi4 : P4 = P16 * (1 + 2 * z4) := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      phiSeries_eq_expand_four_phi_mul_one_add_two_z
    rw [map_mul, expand_comp_expand (NeZero.ne 4) (NeZero.ne 4), map_add, map_one, map_mul,
      map_ofNat] at h
    simpa [P4, P16, z4, show (4 : ℕ) * 4 = 16 by norm_num] using h
  have hphi_neg4_z : PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ)) =
      P16 * (1 - 2 * z4) := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4))
      phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z
    rw [map_mul, expand_comp_expand (NeZero.ne 4) (NeZero.ne 4), map_sub, map_one, map_mul,
      map_ofNat] at h
    simpa [P16, z4, show (4 : ℕ) * 4 = 16 by norm_num] using h
  have h16_fac : (1 - 16 * zSeries ^ 4) ^ 12 =
      (1 - 2 * zSeries) ^ 12 * (1 + 2 * zSeries) ^ 12 * (1 + 4 * zSeries ^ 2) ^ 12 := by
    rw [← one_sub_two_z_mul_one_add_two_z_mul_one_add_four_z_sq]; ring
  have hkey : (E1 ^ 22 * E8 ^ 13 * P4 ^ 12 * P16 ^ 12) *
      (PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries *
        (PowerSeries.X * diamondSeries 7) * (1 + 2 * z4) ^ 12 * (1 - 16 * zSeries ^ 4) ^ 12) =
      (E1 ^ 22 * E8 ^ 13 * P4 ^ 12 * P16 ^ 12) *
        ((1 - 2 * z4) ^ 12 * zSeries * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12) := by
    have hE2_4 : (P4 * (1 - 2 * zSeries)) * (P4 * (1 + 2 * zSeries)) * E4 ^ 2 = E2 ^ 4 := by
      calc (P4 * (1 - 2 * zSeries)) * (P4 * (1 + 2 * zSeries)) * E4 ^ 2
          = (ramanujanPhi ℤ * rescale (-1) (ramanujanPhi ℤ)) * E4 ^ 2 := by
            rw [← phiSeries_eq_expand_four_phi_mul_one_add_two_z,
              ← phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z]; ring
        _ = (PowerSeries.expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi ℤ)) * E4) ^ 2 := by
            rw [phiSeries_mul_phiNegSeries]; ring
        _ = (E2 ^ 2) ^ 2 := by rw [hphi_neg2]
        _ = E2 ^ 4 := by ring
    have hE2_11 : (E1 ^ 2) ^ 11 = (P4 * (1 - 2 * zSeries)) ^ 11 * E2 ^ 11 := by
      rw [← phiNegSeries_eq_expand_four_phi_mul_one_sub_two_z, ← hphi_neg]; ring
    calc (E1 ^ 22 * E8 ^ 13 * P4 ^ 12 * P16 ^ 12) *
          (PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries *
            (PowerSeries.X * diamondSeries 7) * (1 + 2 * z4) ^ 12 * (1 - 16 * zSeries ^ 4) ^ 12)
        = (PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries * E8 ^ 13) *
            (E1 ^ 22 * diamondSeries 7) * (P16 * (1 + 2 * z4)) ^ 12 * P4 ^ 12 * PowerSeries.X *
            (1 - 16 * zSeries ^ 4) ^ 12 := by ring
      _ = (E4 ^ 26 * E16 ^ 2) * E2 ^ 7 * P4 ^ 12 * P4 ^ 12 * PowerSeries.X *
            ((1 - 2 * zSeries) ^ 12 * (1 + 2 * zSeries) ^ 12 * (1 + 4 * zSeries ^ 2) ^ 12) := by
          rw [hpref4, hd7_mul, ← hphi4, h16_fac]
      _ = E4 ^ 24 * E16 ^ 2 * E2 ^ 7 * P4 ^ 22 *
            ((P4 * (1 - 2 * zSeries)) * (P4 * (1 + 2 * zSeries)) * E4 ^ 2) * PowerSeries.X *
            (1 - 2 * zSeries) ^ 11 * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
          ring
      _ = E4 ^ 24 * E16 ^ 2 * E2 ^ 11 * P4 ^ 22 * PowerSeries.X *
            (1 - 2 * zSeries) ^ 11 * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
          rw [hE2_4]; ring
      _ = E4 ^ 24 * E16 ^ 2 * P4 ^ 11 * ((P4 * (1 - 2 * zSeries)) ^ 11 * E2 ^ 11) *
            PowerSeries.X * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by ring
      _ = E4 ^ 24 * E16 ^ 2 * P4 ^ 11 * (E1 ^ 2) ^ 11 *
            PowerSeries.X * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
          rw [← hE2_11]
      _ = E1 ^ 22 * (E4 ^ 2) ^ 12 * E16 ^ 2 * P4 ^ 11 * PowerSeries.X *
            (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by ring
      _ = E1 ^ 22 *
            (PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ)) * E8) ^ 12 *
            (E8 * psi8) * P4 ^ 11 * PowerSeries.X *
            (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
          rw [hphi_neg4, hpsi8_eq]
      _ = E1 ^ 22 * E8 ^ 13 * P4 ^ 11 *
            (PowerSeries.expand 4 (NeZero.ne 4) (rescale (-1) (ramanujanPhi ℤ))) ^ 12 *
            (PowerSeries.X * psi8) * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
          ring
      _ = E1 ^ 22 * E8 ^ 13 * P4 ^ 11 * (P16 * (1 - 2 * z4)) ^ 12 * (P4 * zSeries) *
            (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
          rw [hphi_neg4_z, ← expand_four_phi_mul_zSeries]
      _ = (E1 ^ 22 * E8 ^ 13 * P4 ^ 12 * P16 ^ 12) *
            ((1 - 2 * z4) ^ 12 * zSeries * (1 + 2 * zSeries) ^ 11 *
              (1 + 4 * zSeries ^ 2) ^ 12) := by
          ring
  exact ((((huE1.pow 22).mul (huE8.pow 13)).mul (huP4.pow 12)).mul
    (huP16.pow 12)).mul_left_cancel hkey

/-! ### 2. Computable $\mathbb{Z}[Z]$ Polynomial Algebra and $U_4$-Dissection -/

/-- Evaluates an integer coefficient list `[c₀, c₁, ...]` at a formal power series `s`. -/
noncomputable def evalIntList (p : List ℤ) (s : PowerSeries ℤ) : PowerSeries ℤ :=
  match p with
  | [] => 0
  | c :: cs => PowerSeries.C c + s * evalIntList cs s

@[simp]
theorem evalIntList_nil (s : PowerSeries ℤ) : evalIntList [] s = 0 := by rfl

@[simp]
theorem evalIntList_cons (c : ℤ) (cs : List ℤ) (s : PowerSeries ℤ) :
    evalIntList (c :: cs) s = PowerSeries.C c + s * evalIntList cs s := by rfl

/-- Computes the $U_4$-projection `[p[0], p[4], p[8], ...]` of a coefficient list `p`. -/
@[expose] def everyFourth : List ℤ → List ℤ
  | [] => []
  | c :: [] => [c]
  | c :: _ :: [] => [c]
  | c :: _ :: _ :: [] => [c]
  | c :: _ :: _ :: _ :: rest => c :: everyFourth rest

private theorem U4Op_X_pow_mul_expand_four {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r < 4)
    (g : PowerSeries ℤ) :
    U4Op (PowerSeries.X ^ r * PowerSeries.expand 4 (NeZero.ne 4) g) = 0 := by
  ext n
  rw [coeff_U4Op, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · refine PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) g fun ⟨k, hk⟩ ↦ ?_
    omega
  · rfl

private lemma zSeries_eq_X_mul_expand_four :
    let z0 := PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) *
      PowerSeries.invOfUnit (ramanujanPhi ℤ) 1
    zSeries = PowerSeries.X * PowerSeries.expand 4 (NeZero.ne 4) z0 := by
  intro z0
  dsimp [z0]
  rw [zSeries_def, map_mul]
  have hexp8 : PowerSeries.expand 4 (NeZero.ne 4)
      (PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) =
      PowerSeries.expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by
    simpa [show (4 : ℕ) * 2 = 8 by norm_num] using
      expand_comp_expand (NeZero.ne 4) (NeZero.ne 2) (ramanujanPsi ℤ)
  have hinv : PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit (ramanujanPhi ℤ) 1) =
      PowerSeries.invOfUnit (PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)) 1 := by
    set P4 := PowerSeries.expand 4 (NeZero.ne 4) (ramanujanPhi ℤ)
    have hmul : P4 * PowerSeries.expand 4 (NeZero.ne 4)
        (PowerSeries.invOfUnit (ramanujanPhi ℤ) 1) = 1 := by
      rw [← map_mul, PowerSeries.mul_invOfUnit (ramanujanPhi ℤ) 1 (by simp), map_one]
    calc PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit (ramanujanPhi ℤ) 1)
        = (PowerSeries.invOfUnit P4 1 * P4) *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.invOfUnit (ramanujanPhi ℤ) 1) := by
          rw [PowerSeries.invOfUnit_mul P4 1 (by simp [P4]), one_mul]
      _ = PowerSeries.invOfUnit P4 1 := by rw [mul_assoc, hmul, mul_one]
  rw [hexp8, hinv]
  ring

private lemma U4Op_zSeries_pow_four_mul_C (k : ℕ) (c : ℤ) :
    U4Op (zSeries ^ (4 * k) * PowerSeries.C c) = PowerSeries.C c * ySeries ^ k := by
  have hexp : zSeries ^ (4 * k) * PowerSeries.C c =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.C c * ySeries ^ k) * 1 := by
    rw [mul_one, pow_mul, zSeries_pow_four_eq_expand_four_ySeries, map_mul, map_pow,
      PowerSeries.expand_C]
    ring
  rw [hexp, U4Op_expand_four_mul, show U4Op (1 : PowerSeries ℤ) = 1 by
    ext n; simp [PowerSeries.coeff_one]]
  rw [mul_one]

private lemma U4Op_zSeries_pow_four_mul_add (k r : ℕ) (hr1 : 1 ≤ r) (hr4 : r < 4) (c : ℤ) :
    U4Op (zSeries ^ (4 * k) * (zSeries ^ r * PowerSeries.C c)) = 0 := by
  set z0 := PowerSeries.expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) *
    PowerSeries.invOfUnit (ramanujanPhi ℤ) 1
  have hz : zSeries = PowerSeries.X * PowerSeries.expand 4 (NeZero.ne 4) z0 :=
    zSeries_eq_X_mul_expand_four
  have hexp : PowerSeries.expand 4 (NeZero.ne 4) (ySeries ^ k * z0 ^ r * PowerSeries.C c) =
      PowerSeries.expand 4 (NeZero.ne 4) ySeries ^ k *
        PowerSeries.expand 4 (NeZero.ne 4) z0 ^ r * PowerSeries.C c := by
    rw [map_mul, map_mul, map_pow, map_pow, PowerSeries.expand_C]
  have hpow : zSeries ^ (4 * k) * (zSeries ^ r * PowerSeries.C c) =
      PowerSeries.X ^ r *
        PowerSeries.expand 4 (NeZero.ne 4) (ySeries ^ k * z0 ^ r * PowerSeries.C c) := by
    calc zSeries ^ (4 * k) * (zSeries ^ r * PowerSeries.C c)
        = (zSeries ^ 4) ^ k * (PowerSeries.X * PowerSeries.expand 4 (NeZero.ne 4) z0) ^ r *
            PowerSeries.C c := by rw [pow_mul, ← hz]; ring
      _ = PowerSeries.X ^ r * (PowerSeries.expand 4 (NeZero.ne 4) ySeries ^ k *
            PowerSeries.expand 4 (NeZero.ne 4) z0 ^ r * PowerSeries.C c) := by
          rw [zSeries_pow_four_eq_expand_four_ySeries, mul_pow]; ring
      _ = PowerSeries.X ^ r *
            PowerSeries.expand 4 (NeZero.ne 4) (ySeries ^ k * z0 ^ r * PowerSeries.C c) := by
          rw [← hexp]
  rw [hpow]
  exact U4Op_X_pow_mul_expand_four hr1 hr4 _

private lemma U4Op_evalIntList_aux : ∀ (n : ℕ) (p : List ℤ), p.length ≤ n → ∀ (k : ℕ),
    U4Op (zSeries ^ (4 * k) * evalIntList p zSeries) =
      ySeries ^ k * evalIntList (everyFourth p) ySeries
  | _, [], _, _ => by simp [everyFourth]
  | _, [a], _, k => by
    simp only [everyFourth, evalIntList, mul_zero, add_zero]
    rw [U4Op_zSeries_pow_four_mul_C, mul_comm]
  | _, [a, b], _, k => by
    simp only [everyFourth, evalIntList, mul_zero, add_zero]
    rw [mul_add, map_add, U4Op_zSeries_pow_four_mul_C,
      show zSeries ^ (4 * k) * (zSeries * PowerSeries.C b) =
        zSeries ^ (4 * k) * (zSeries ^ 1 * PowerSeries.C b) by ring,
      U4Op_zSeries_pow_four_mul_add k 1 (by decide) (by decide) b, add_zero, mul_comm]
  | _, [a, b, c], _, k => by
    simp only [everyFourth, evalIntList, mul_zero, add_zero]
    rw [show zSeries ^ (4 * k) * (PowerSeries.C a + zSeries * (PowerSeries.C b +
          zSeries * PowerSeries.C c)) =
        zSeries ^ (4 * k) * PowerSeries.C a +
          zSeries ^ (4 * k) * (zSeries ^ 1 * PowerSeries.C b) +
          zSeries ^ (4 * k) * (zSeries ^ 2 * PowerSeries.C c) by ring,
      map_add, map_add, U4Op_zSeries_pow_four_mul_C,
      U4Op_zSeries_pow_four_mul_add k 1 (by decide) (by decide) b,
      U4Op_zSeries_pow_four_mul_add k 2 (by decide) (by decide) c, add_zero, add_zero, mul_comm]
  | n + 4, a :: b :: c :: d :: rest, hlen, k => by
    have hrest : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
    have ih := U4Op_evalIntList_aux n rest hrest (k + 1)
    simp only [everyFourth, evalIntList]
    have hsplit : zSeries ^ (4 * k) *
        (PowerSeries.C a + zSeries * (PowerSeries.C b + zSeries * (PowerSeries.C c +
          zSeries * (PowerSeries.C d + zSeries * evalIntList rest zSeries)))) =
        zSeries ^ (4 * k) * PowerSeries.C a +
          zSeries ^ (4 * k) * (zSeries ^ 1 * PowerSeries.C b) +
          zSeries ^ (4 * k) * (zSeries ^ 2 * PowerSeries.C c) +
          zSeries ^ (4 * k) * (zSeries ^ 3 * PowerSeries.C d) +
          zSeries ^ (4 * (k + 1)) * evalIntList rest zSeries := by
      rw [mul_add 4 k 1, pow_add]; ring
    rw [hsplit, map_add, map_add, map_add, map_add,
      U4Op_zSeries_pow_four_mul_C,
      U4Op_zSeries_pow_four_mul_add k 1 (by decide) (by decide) b,
      U4Op_zSeries_pow_four_mul_add k 2 (by decide) (by decide) c,
      U4Op_zSeries_pow_four_mul_add k 3 (by decide) (by decide) d,
      ih, add_zero, add_zero, add_zero, pow_succ]
    ring
  | 0, _ :: _ :: _ :: _ :: _, hlen, _ => by simp at hlen
  | 1, _ :: _ :: _ :: _ :: _, hlen, _ => by simp at hlen
  | 2, _ :: _ :: _ :: _ :: _, hlen, _ => by simp at hlen
  | 3, _ :: _ :: _ :: _ :: _, hlen, _ => by simp at hlen; omega

/-- Explicit $U_4$-projection formula on any polynomial in $z$:
`U4Op (evalIntList p zSeries) = evalIntList (everyFourth p) ySeries`. -/
theorem U4Op_evalIntList_zSeries (p : List ℤ) :
    U4Op (evalIntList p zSeries) = evalIntList (everyFourth p) ySeries := by
  have h := U4Op_evalIntList_aux p.length p le_rfl 0
  simpa using h

/-- List-level addition of integer polynomials. -/
@[expose] def listAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: listAdd p q

/-- List-level scalar multiplication of an integer polynomial. -/
@[expose] def listScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: listScale c p

/-- List-level multiplication of integer polynomials. -/
@[expose] def listMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => listAdd (listScale a q) (0 :: listMul p q)

/-- List-level exponentiation of integer polynomials. -/
@[expose] def listPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => listMul p (listPow p n)

/-- Drop trailing zeros from an integer polynomial list. -/
@[expose] def listTrim (p : List ℤ) : List ℤ :=
  p.foldr (fun c acc ↦ if c = 0 ∧ acc.isEmpty then [] else c :: acc) []

@[simp]
theorem evalIntList_listAdd (p q : List ℤ) (s : PowerSeries ℤ) :
    evalIntList (listAdd p q) s = evalIntList p s + evalIntList q s := by
  induction p generalizing q with
  | nil => cases q <;> simp [listAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [listAdd]
    | cons b q =>
      simp only [listAdd, evalIntList_cons, map_add, ih]
      ring

@[simp]
theorem evalIntList_listScale (c : ℤ) (p : List ℤ) (s : PowerSeries ℤ) :
    evalIntList (listScale c p) s = PowerSeries.C c * evalIntList p s := by
  induction p with
  | nil => simp [listScale]
  | cons a p ih =>
    simp only [listScale, evalIntList_cons, map_mul, ih]
    ring

@[simp]
theorem evalIntList_listMul (p q : List ℤ) (s : PowerSeries ℤ) :
    evalIntList (listMul p q) s = evalIntList p s * evalIntList q s := by
  induction p with
  | nil => simp [listMul]
  | cons a p ih =>
    simp only [listMul, evalIntList_listAdd, evalIntList_listScale, evalIntList_cons,
      map_zero, zero_add, ih]
    ring

@[simp]
theorem evalIntList_listPow (p : List ℤ) (n : ℕ) (s : PowerSeries ℤ) :
    evalIntList (listPow p n) s = evalIntList p s ^ n := by
  induction n with
  | zero => simp [listPow]
  | succ n ih => simp [listPow, pow_succ', ih]

@[simp]
theorem evalIntList_listTrim (p : List ℤ) (s : PowerSeries ℤ) :
    evalIntList (listTrim p) s = evalIntList p s := by
  induction p with
  | nil => simp [listTrim]
  | cons a p ih =>
    rw [listTrim, List.foldr_cons]
    change evalIntList (if a = 0 ∧ (listTrim p).isEmpty then [] else a :: listTrim p) s =
      evalIntList (a :: p) s
    by_cases h : a = 0 ∧ (listTrim p).isEmpty
    · simp only [h, and_self, ↓reduceIte]
      have hemp : listTrim p = [] := List.isEmpty_iff.mp h.2
      rw [evalIntList_nil, evalIntList_cons, map_zero, zero_add, ← ih, hemp, evalIntList_nil,
        mul_zero]
    · simp only [h, ↓reduceIte, evalIntList_cons, ih]

/-- Two polynomial lists with identical trimmed normal forms evaluate to identical power series. -/
theorem evalIntList_eq_of_listTrim_eq {p q : List ℤ} (h : listTrim p = listTrim q)
    (s : PowerSeries ℤ) : evalIntList p s = evalIntList q s := by
  rw [← evalIntList_listTrim p s, ← evalIntList_listTrim q s, h]

end Papers.arxiv_2207_06712
