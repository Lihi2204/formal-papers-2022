module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.MockThetaZwegersShift
public import Papers.arxiv_2210_02280.ThetaModular

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Elliptic, Parity, and $T$-Shift Identities for $\widetilde{\Phi}^{[m,0]\,\ast}$

This module establishes the elliptic, $T$-shift, oddness, and period-lattice properties of
Zwegers's modified Appell--Lerch sum $\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$
needed for its $S$-transformation (`\cite{W2022c}`, Lemma 2.1, cited in Section 8.1 of Minoru
Wakimoto, *Mock theta functions and indefinite modular forms II*, `arXiv:2210.02280v1`):

- **Unconditional $T$-invariance**: `phiTildeAst_add_one_tau`.
- **Unconditional $1$-periodicity**: `phiTildeAst_add_one_fst`, `phiTildeAst_add_one_snd`.
- **Oddness** off $\mathbb{Z}\tau + \mathbb{Z}$: `phiTildeAst_neg`.
- **Quasi-periodicity under $z_1, z_2 \mapsto z_1 + \tau, z_2 + \tau$** off
  $\mathbb{Z}\tau + \mathbb{Z}$: `phiTildeAst_add_tau_snd`, `phiTildeAst_add_tau_fst`.
- **Period-lattice topology**: `inv_neg_im_pos`, `notMem_lattice_div_iff`, `mem_lattice_norm_ge`,
  `isOpen_compl_lattice`, `countable_lattice`, `isPathConnected_compl_lattice`.

## Source correspondence

Corresponds to the Zwegers completion properties cited from `\cite{W2022c}`, Lemma 2.1, in
`main.tex` (`arXiv:2210.02280v1`), Section 8.1, lines 4036--4091.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Unconditional $T$-invariance: $\tau \mapsto \tau + 1$ -/

/-- $T$-shift of Zwegers's $R_{j,m}$: $R_{j,m}(\tau+1, u) = e^{-\pi i j^2/(2m)} R_{j,m}(\tau, u)$.
-/
theorem zwegersR_add_one_tau {m : ℕ} (hm : 0 < m) (j : ℤ) (τ u : ℂ) :
    zwegersR j m (τ + 1) u = cexp (-π * I * j ^ 2 / (2 * m)) * zwegersR j m τ u := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [zwegersR_def, zwegersR_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [zwegersRTerm_def, zwegersRTerm_def, Complex.add_im, Complex.one_im, add_zero,
    mul_left_comm, ← Complex.exp_add]
  congr 1
  refine cexp_eq_cexp_of_add_int (-(m * n ^ 2 + j * n)) ?_
  push_cast
  field_simp [hmC]
  ring

/-- $T$-invariance of $\Phi_1^{(\varepsilon)[m,0]}(\tau, z_1, z_2, 0)$ for $m \in \mathbb{N}$. -/
theorem phi1_add_one_tau (eps : ℂ) (m : ℕ) (τ z1 z2 : ℂ) :
    phi1 eps m 0 (τ + 1) z1 z2 0 = phi1 eps m 0 τ z1 z2 0 := by
  rw [phi1_def, phi1_def]
  refine tsum_congr fun n ↦ ?_
  simp only [phi1Term_def, Complex.ofReal_natCast, Complex.ofReal_zero, zero_mul, add_zero,
    mul_zero, Complex.exp_zero, one_mul]
  have hnum : cexp (2 * π * I * ((τ + 1) * (m * (n : ℂ) ^ 2) + m * n * (z1 + z2))) =
      cexp (2 * π * I * (τ * (m * (n : ℂ) ^ 2) + m * n * (z1 + z2))) :=
    cexp_eq_cexp_of_add_int (m * n ^ 2) (by push_cast; ring)
  have hden : cexp (2 * π * I * ((n : ℂ) * (τ + 1) + z1)) =
      cexp (2 * π * I * ((n : ℂ) * τ + z1)) :=
    cexp_eq_cexp_of_add_int n (by ring)
  rw [hnum, hden]

/-- $T$-invariance of $\Phi^{(\varepsilon)[m,0]\,\ast}(\tau, z_1, z_2, 0)$ for $m \in \mathbb{N}$.
-/
theorem phiAst_add_one_tau (eps : ℂ) (m : ℕ) (τ z1 z2 : ℂ) :
    phiAst eps m 0 (τ + 1) z1 z2 0 = phiAst eps m 0 τ z1 z2 0 := by
  rw [phiAst_def, phiAst_def, phi2_def, phi2_def, phi1_add_one_tau, phi1_add_one_tau]

/-- $T$-invariance of $\Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ for $m \in \mathbb{N}_+$.
-/
theorem phiAdd_add_one_tau {m : ℕ} (hm : 0 < m) (τ z1 z2 : ℂ) :
    phiAdd m (τ + 1) z1 z2 = phiAdd m τ z1 z2 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [phiAdd_def, phiAdd_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hth := thetaPlus_nat_symm_add_one_tau hm j τ (z1 + z2)
  have hzr := zwegersR_add_one_tau hm j τ ((z1 - z2) / 2)
  push_cast at hth hzr ⊢
  rw [hzr, hth]
  have hphase : cexp (-π * I * (j : ℂ) ^ 2 / (2 * m)) *
      cexp (π * I / (2 * m) * (j : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add, show -π * I * (j : ℂ) ^ 2 / (2 * m) +
      π * I / (2 * m) * (j : ℂ) ^ 2 = 0 by ring, Complex.exp_zero]
  rw [mul_assoc (cexp _) (zwegersR _ _ _ _), mul_left_comm (zwegersR _ _ _ _) (cexp _),
    ← mul_assoc (cexp _), hphase, one_mul]

/-- Unconditional $T$-invariance of $\widetilde{\Phi}^{[m,0]\,\ast}$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau + 1, z_1, z_2, 0) =
\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_add_one_tau {m : ℕ} (hm : 0 < m) (τ z1 z2 : ℂ) :
    phiTildeAst m (τ + 1) z1 z2 = phiTildeAst m τ z1 z2 := by
  rw [phiTildeAst_def, phiTildeAst_def, phiAst_add_one_tau, phiAdd_add_one_tau hm]

/-! ### Unconditional $1$-periodicity: $z_1 \mapsto z_1 + 1$ and $z_2 \mapsto z_2 + 1$ -/

/-- Half-integer elliptic shift of Zwegers's $R_{j,m}$:
$R_{j,m}(\tau, u + \frac12) = (-1)^j R_{j,m}(\tau, u)$. -/
theorem zwegersR_add_half {m : ℕ} (hm : 0 < m) (j : ℤ) (τ u : ℂ) :
    zwegersR j m τ (u + 1 / 2) = (-1 : ℂ) ^ j * zwegersR j m τ u := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hj1 : (-1 : ℂ) ^ j = cexp (π * I * j) := by
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [zwegersR_def, zwegersR_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [zwegersRTerm_def, zwegersRTerm_def, show (u + 1 / 2 : ℂ).im = u.im by simp,
    mul_left_comm]
  congr 1
  rw [hj1, ← Complex.exp_add]
  refine cexp_eq_cexp_of_add_int (m * n) ?_
  push_cast; field_simp [hmC]; ring

/-- $1$-periodicity of $\Phi_1^{(\varepsilon)[m,0]}(\tau, z_1, z_2, 0)$ in $z_1$. -/
theorem phi1_add_one_fst (eps : ℂ) (m : ℕ) (τ z1 z2 : ℂ) :
    phi1 eps m 0 τ (z1 + 1) z2 0 = phi1 eps m 0 τ z1 z2 0 := by
  rw [phi1_def, phi1_def]
  refine tsum_congr fun n ↦ ?_
  simp only [phi1Term_def, Complex.ofReal_natCast, Complex.ofReal_zero, zero_mul, add_zero,
    mul_zero, Complex.exp_zero, one_mul]
  have hnum : cexp (2 * π * I * (τ * (m * (n : ℂ) ^ 2) + m * n * (z1 + 1 + z2))) =
      cexp (2 * π * I * (τ * (m * (n : ℂ) ^ 2) + m * n * (z1 + z2))) :=
    cexp_eq_cexp_of_add_int (m * n) (by push_cast; ring)
  have hden : cexp (2 * π * I * ((n : ℂ) * τ + (z1 + 1))) =
      cexp (2 * π * I * ((n : ℂ) * τ + z1)) :=
    cexp_eq_cexp_of_add_int 1 (by push_cast; ring)
  rw [hnum, hden]

/-- $1$-periodicity of $\Phi_1^{(\varepsilon)[m,0]}(\tau, z_1, z_2, 0)$ in $z_2$. -/
theorem phi1_add_one_snd (eps : ℂ) (m : ℕ) (τ z1 z2 : ℂ) :
    phi1 eps m 0 τ z1 (z2 + 1) 0 = phi1 eps m 0 τ z1 z2 0 := by
  rw [phi1_def, phi1_def]
  refine tsum_congr fun n ↦ ?_
  simp only [phi1Term_def, Complex.ofReal_natCast, Complex.ofReal_zero, zero_mul, add_zero,
    mul_zero, Complex.exp_zero, one_mul]
  have hnum : cexp (2 * π * I * (τ * (m * (n : ℂ) ^ 2) + m * n * (z1 + (z2 + 1)))) =
      cexp (2 * π * I * (τ * (m * (n : ℂ) ^ 2) + m * n * (z1 + z2))) :=
    cexp_eq_cexp_of_add_int (m * n) (by push_cast; ring)
  rw [hnum]

/-- $1$-periodicity of $\Phi^{(\varepsilon)[m,0]\,\ast}(\tau, z_1, z_2, 0)$ in $z_1$. -/
theorem phiAst_add_one_fst (eps : ℂ) (m : ℕ) (τ z1 z2 : ℂ) :
    phiAst eps m 0 τ (z1 + 1) z2 0 = phiAst eps m 0 τ z1 z2 0 := by
  rw [phiAst_def, phiAst_def, phi2_def, phi2_def, phi1_add_one_fst,
    show -(z1 + 1 : ℂ) = -z1 - 1 by ring]
  congr 1
  exact (phi1_add_one_snd eps m τ (-z2) (-z1 - 1)).symm.trans (by
    rw [show -z1 - 1 + 1 = -z1 by ring])

/-- $1$-periodicity of $\Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ in $z_1$. -/
theorem phiAdd_add_one_fst {m : ℕ} (hm : 0 < m) (τ z1 z2 : ℂ) :
    phiAdd m τ (z1 + 1) z2 = phiAdd m τ z1 z2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [phiAdd_def, phiAdd_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz1 : (z1 + 1 - z2) / 2 = (z1 - z2) / 2 + 1 / 2 := by ring
  have hz2 : z1 + 1 + z2 = (z1 + z2) + ((m : ℤ) : ℂ) / (m : ℝ) := by
    push_cast; rw [div_self hmC]; ring
  have hzR := zwegersR_add_half hm (j : ℤ) τ ((z1 - z2) / 2)
  have h1 := thetaPlus_add_even_div (j : ℝ) hm_ne (m : ℤ) τ (z1 + z2)
  have h2 := thetaPlus_add_even_div (-j : ℝ) hm_ne (m : ℤ) τ (z1 + z2)
  have hexp1 : cexp (π * I * (j : ℂ) * m / m) = (-1 : ℂ) ^ (j : ℤ) := by
    rw [show π * I * (j : ℂ) * m / m = ((j : ℤ) : ℂ) * (π * I) by
      push_cast; field_simp [hmC], Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hexp2 : cexp (π * I * (-j : ℂ) * m / m) = (-1 : ℂ) ^ (j : ℤ) := by
    rw [show π * I * (-j : ℂ) * m / m = ((-j : ℤ) : ℂ) * (π * I) by
      push_cast; field_simp [hmC], Complex.exp_int_mul, Complex.exp_pi_mul_I,
      zpow_neg, ← inv_zpow, inv_neg, inv_one]
  push_cast at hzR h1 h2 hz2 ⊢
  rw [hz1, hzR, hz2, h1, h2, hexp1, hexp2]
  have hsq : (-1 : ℂ) ^ (j : ℤ) * (-1 : ℂ) ^ (j : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show (j : ℤ) + j = 2 * j by ring, zpow_mul]
    norm_num
  calc
    (-1 : ℂ) ^ (j : ℤ) * zwegersR j m τ ((z1 - z2) / 2) *
        ((-1 : ℂ) ^ (j : ℤ) * thetaPlus j m τ (z1 + z2) +
          (-1 : ℂ) ^ (j : ℤ) * thetaPlus (-j) m τ (z1 + z2))
      = ((-1 : ℂ) ^ (j : ℤ) * (-1 : ℂ) ^ (j : ℤ)) * zwegersR j m τ ((z1 - z2) / 2) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by ring
    _ = zwegersR j m τ ((z1 - z2) / 2) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by rw [hsq, one_mul]

/-- Unconditional $1$-periodicity of $\widetilde{\Phi}^{[m,0]\,\ast}$ in $z_1$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1 + 1, z_2, 0) =
\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_add_one_fst {m : ℕ} (hm : 0 < m) (τ z1 z2 : ℂ) :
    phiTildeAst m τ (z1 + 1) z2 = phiTildeAst m τ z1 z2 := by
  rw [phiTildeAst_def, phiTildeAst_def, phiAst_add_one_fst, phiAdd_add_one_fst hm]

/-- Unconditional $1$-periodicity of $\widetilde{\Phi}^{[m,0]\,\ast}$ in $z_2$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2 + 1, 0) =
\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_add_one_snd {m : ℕ} (hm : 0 < m) (τ z1 z2 : ℂ) :
    phiTildeAst m τ z1 (z2 + 1) = phiTildeAst m τ z1 z2 := by
  rw [← phiTildeAst_neg_swap m τ z1 (z2 + 1), show -(z2 + 1 : ℂ) = (-z2 - 1) by ring,
    ← phiTildeAst_add_one_fst hm τ (-z2 - 1) (-z1), sub_add_cancel, phiTildeAst_neg_swap]

/-! ### Oddness under $(z_1, z_2) \mapsto (-z_1, -z_2)$ -/

/-- Pairing identity for $\Phi_1^{(+)}$ under negation: for $z_1 \notin \mathbb{Z}\tau +
\mathbb{Z}$, $\Phi_1^{(+)[m,0]}(\tau, -z_1, -z_2, 0) + \Phi_1^{(+)[m,0]}(\tau, z_1, z_2, 0) =
\theta_{0,m}(\tau, z_1 + z_2)$. -/
theorem phi1_neg_add_self {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z2 : ℂ) :
    phi1 1 m 0 τ (-z1) (-z2) 0 + phi1 1 m 0 τ z1 z2 0 = thetaPlus 0 m τ (z1 + z2) := by
  have hz1' : -z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz1 (by simpa using neg_mem h)
  have hs1 : Summable fun n : ℤ ↦ phi1Term 1 m 0 τ (-z1) (-z2) 0 (-n) :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_phi1Term (by norm_num) hm 0 hτ (-z1) (-z2) 0)
  have hs2 : Summable fun n : ℤ ↦ phi1Term 1 m 0 τ z1 z2 0 n :=
    summable_phi1Term (by norm_num) hm 0 hτ z1 z2 0
  rw [phi1_def, phi1_def, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply]
  rw [← hs1.tsum_add hs2, thetaPlus_def]
  refine tsum_congr fun n ↦ ?_
  have hden : 1 - cexp (2 * π * I * (n * τ + z1)) ≠ 0 :=
    one_sub_cexp_ne_zero_of_notMem_lattice hτ hz1 n
  have hden' : 1 - cexp (2 * π * I * ((-n : ℤ) * τ + -z1)) ≠ 0 :=
    one_sub_cexp_ne_zero_of_notMem_lattice hτ hz1' (-n)
  simp only [phi1Term_def, thetaPlusTerm_def, Complex.ofReal_zero, zero_mul,
    zero_div, add_zero, mul_zero, Complex.exp_zero, one_mul, one_zpow, Int.cast_neg]
  set X : ℂ := cexp (2 * π * I * (n * τ + z1))
  have hXinv : cexp (2 * π * I * (-(n : ℂ) * τ + -z1)) = X⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hXne : X ≠ 0 := Complex.exp_ne_zero _
  have hdenX : 1 - X ≠ 0 := hden
  have hXsub : X - 1 ≠ 0 := fun h ↦ hdenX (by linear_combination -h)
  have hfrac : (1 : ℂ) / (1 - X⁻¹) + (1 : ℂ) / (1 - X) = 1 := by
    rw [show (1 - X⁻¹ : ℂ) = (X - 1) / X by field_simp [hXne],
      show (1 - X : ℂ) = -(X - 1) by ring]
    field_simp [hXsub, hXne]; ring
  have hnum1 : cexp (2 * π * I * (τ * (m * (-(n : ℂ)) ^ 2) + m * -(n : ℂ) * (-z1 + -z2))) =
      cexp (2 * π * I * τ * m * (n : ℂ) ^ 2 + 2 * π * I * m * (n : ℂ) * (z1 + z2)) := by
    congr 1; ring
  have hnum2 : cexp (2 * π * I * (τ * (m * (n : ℂ) ^ 2) + m * (n : ℂ) * (z1 + z2))) =
      cexp (2 * π * I * τ * m * (n : ℂ) ^ 2 + 2 * π * I * m * (n : ℂ) * (z1 + z2)) := by
    congr 1; ring
  rw [hXinv, hnum1, hnum2]
  calc
    cexp (2 * π * I * τ * m * (n : ℂ) ^ 2 + 2 * π * I * m * (n : ℂ) * (z1 + z2)) / (1 - X⁻¹) +
        cexp (2 * π * I * τ * m * (n : ℂ) ^ 2 + 2 * π * I * m * (n : ℂ) * (z1 + z2)) / (1 - X)
      = cexp (2 * π * I * τ * m * (n : ℂ) ^ 2 + 2 * π * I * m * (n : ℂ) * (z1 + z2)) *
          ((1 : ℂ) / (1 - X⁻¹) + (1 : ℂ) / (1 - X)) := by ring
    _ = _ := by rw [hfrac, mul_one]

/-- Pairing identity for $\Phi^{(+)[m,0]\,\ast}$ under negation off
$\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem phiAst_neg_add_self {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiAst 1 m 0 τ (-z1) (-z2) 0 + phiAst 1 m 0 τ z1 z2 0 = 2 * thetaPlus 0 m τ (z1 + z2) := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have h1 := phi1_neg_add_self hm hτ hz1 z2
  have h2 := phi1_neg_add_self hm hτ hz2' (-z1)
  have hth : thetaPlus 0 m τ (-z2 + -z1) = thetaPlus 0 m τ (z1 + z2) := by
    rw [show -z2 + -z1 = -(z1 + z2) by ring, ← thetaPlus_neg_index, neg_zero]
  rw [phiAst_def, phiAst_def, phi2_def, phi2_def, neg_neg, neg_neg]
  rw [hth] at h2
  simp only [neg_neg] at h2
  linear_combination h1 + h2

/-- Pairing identity for Zwegers's $R_{j,m}$ under sign flip:
$R_{j,m}(\tau, -u) + R_{-j,m}(\tau, u) = 2 e^{-2\pi i\tau m (-j/(2m))^2 + 4\pi i m (-j/(2m)) u}$. -/
theorem zwegersR_neg_add_neg_index {m : ℝ} (hm : 0 < m) (j : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (u : ℂ) :
    zwegersR j m τ (-u) + zwegersR (-j) m τ u =
      2 * cexp (-2 * π * I * τ * m * (-j / (2 * m)) ^ 2 +
        4 * π * I * m * (-j / (2 * m)) * u) := by
  have hs1 : Summable fun n : ℤ ↦ zwegersRTerm j m τ (-u) (-n) :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_zwegersRTerm j hm hτ (-u))
  have hs2 : Summable fun n : ℤ ↦ zwegersRTerm (-j) m τ u n :=
    summable_zwegersRTerm (-j) hm hτ u
  rw [zwegersR_def, zwegersR_def, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply]
  rw [← hs1.tsum_add hs2]
  let C : ℂ := 2 * cexp (-2 * π * I * τ * m * (-j / (2 * m)) ^ 2 +
    4 * π * I * m * (-j / (2 * m)) * u)
  have hterm : ∀ n : ℤ, zwegersRTerm j m τ (-u) (-n) + zwegersRTerm (-j) m τ u n =
      if n = 0 then C else 0 := by
    intro n
    simp only [zwegersRTerm_def, Int.cast_neg]
    have harg : ((-(n : ℝ)) + j / (2 * m) - (-u).im / τ.im) * Real.sqrt (4 * m * τ.im) =
        -((n : ℝ) + (-j) / (2 * m) - u.im / τ.im) * Real.sqrt (4 * m * τ.im) := by
      simp only [Complex.neg_im]; ring
    have hexp :
        cexp (-2 * π * I * τ * m * ((-(n : ℂ)) + j / (2 * m)) ^ 2 +
            4 * π * I * m * ((-(n : ℂ)) + j / (2 * m)) * (-u)) =
          cexp (-2 * π * I * τ * m * ((n : ℂ) + (-j : ℝ) / (2 * m)) ^ 2 +
            4 * π * I * m * ((n : ℂ) + (-j : ℝ) / (2 * m)) * u) := by
      congr 1; push_cast; ring
    rw [harg, neg_mul, zwegersE_neg, Complex.ofReal_sub, Complex.ofReal_sub, hexp]
    push_cast
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      simp only [hn.ne, ↓reduceIte]
      rw [Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)]
      push_cast; ring
    · simp only [↓reduceIte, Int.cast_zero, neg_zero, zero_add]
      rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      push_cast; dsimp only [C]; ring
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simp only [hn.ne', ↓reduceIte]
      rw [Real.sign_of_neg (by linarith), Real.sign_of_pos (by linarith)]
      push_cast; ring
  rw [tsum_congr hterm, tsum_ite_eq]

/-- $2m$-index step for Zwegers's $R_{j,m}$. -/
theorem zwegersR_add_two_mul {m : ℕ} (hm : 0 < m) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    zwegersR (j + 2 * m : ℝ) m τ u =
      zwegersR j m τ u -
        2 * cexp (-2 * π * I * τ * (m : ℂ) * (j / (2 * m)) ^ 2 +
          4 * π * I * (m : ℂ) * (j / (2 * m)) * u) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs2 := summable_zwegersRTerm (j : ℝ) (by positivity : (0 : ℝ) < m) hτ u
  have hshift : zwegersR (j + 2 * m : ℝ) m τ u =
      ∑' n' : ℤ, zwegersRTerm (j + 2 * m : ℝ) m τ u (n' - 1) := by
    rw [zwegersR_def]
    exact ((Equiv.subRight (1 : ℤ)).tsum_eq
      (fun n ↦ zwegersRTerm (j + 2 * m : ℝ) m τ u n)).symm
  let d : ℤ → ℂ := fun n' ↦ if n' = 0 then
    -2 * cexp (-2 * π * I * τ * (m : ℂ) * (j / (2 * m)) ^ 2 +
      4 * π * I * (m : ℂ) * (j / (2 * m)) * u) else 0
  have hterm : ∀ n' : ℤ,
      zwegersRTerm (j + 2 * m : ℝ) m τ u (n' - 1) = zwegersRTerm j m τ u n' + d n' := by
    intro n'
    have hidx : ((n' - 1 : ℤ) : ℝ) + ((j + 2 * (m : ℝ)) / (2 * m)) = (n' : ℝ) + j / (2 * m) := by
      push_cast; field_simp [hm0]; ring
    have hidxC : (((n' - 1 : ℤ) : ℂ) + ((j + 2 * (m : ℝ) : ℝ) : ℂ) / (2 * m)) =
        (n' : ℂ) + (j : ℂ) / (2 * m) := by
      exact_mod_cast hidx
    rw [zwegersRTerm_def, zwegersRTerm_def]
    push_cast at hidx hidxC ⊢
    rw [hidx, hidxC]
    rcases lt_trichotomy n' 0 with hn | rfl | hn
    · have hn1 : (n' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      simp only [d, hn.ne, ↓reduceIte, add_zero]
      rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]
    · simp only [d, ↓reduceIte, Int.cast_zero, zero_sub, zero_add]
      rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) + 1 / 2 < 0),
        Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      push_cast; ring
    · have hn1 : (1 : ℝ) ≤ n' := by exact_mod_cast hn
      simp only [d, hn.ne', ↓reduceIte, add_zero]
      rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]
  have hsd : Summable d :=
    (hasSum_ite_eq (0 : ℤ) (-2 * cexp (-2 * π * I * τ * (m : ℂ) * (j / (2 * m)) ^ 2 +
      4 * π * I * (m : ℂ) * (j / (2 * m)) * u))).summable
  rw [hshift, tsum_congr hterm, hs2.tsum_add hsd, tsum_ite_eq, zwegersR_def]
  ring

/-- Reflection symmetry of Zwegers's $R_{j,m}$:
$R_{2m - j, m}(\tau, -u) = -R_{j,m}(\tau, u)$. -/
theorem zwegersR_two_mul_sub_neg {m : ℕ} (hm : 0 < m) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    zwegersR (2 * m - j : ℝ) m τ (-u) = -zwegersR j m τ u := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := zwegersR_add_two_mul hm (-j) hτ (-u)
  have h2 := zwegersR_neg_add_neg_index hm_pos (-j : ℝ) hτ u
  push_cast at h1 h2
  rw [show -(j : ℝ) + 2 * (m : ℝ) = 2 * m - j by ring] at h1
  rw [neg_neg, neg_neg] at h2
  have hexp :
      cexp (-2 * π * I * τ * (m : ℂ) * (-(j : ℂ) / (2 * m)) ^ 2 +
          4 * π * I * (m : ℂ) * (-(j : ℂ) / (2 * m)) * (-u)) =
        cexp (-2 * π * I * τ * (m : ℂ) * ((j : ℂ) / (2 * m)) ^ 2 +
          4 * π * I * (m : ℂ) * ((j : ℂ) / (2 * m)) * u) := by
    congr 1; ring
  rw [hexp] at h1
  linear_combination h1 + h2

/-- Pairing identity for $\Phi_{\rm add}^{[m,0]\,\ast}$ under negation:
$\Phi_{\rm add}^{[m,0]\,\ast}(\tau, -z_1, -z_2, 0) + \Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2,
0) = -2\,\theta_{0,m}(\tau, z_1 + z_2)$. -/
theorem phiAdd_neg_add_self {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 : ℂ) :
    phiAdd m τ (-z1) (-z2) + phiAdd m τ z1 z2 = -2 * thetaPlus 0 m τ (z1 + z2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu : (-z1 - -z2) / 2 = -((z1 - z2) / 2) := by ring
  have hsplit : Finset.range (2 * m) = insert 0 (Finset.Ioo 0 (2 * m)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hth_even : ∀ j : ℝ,
      thetaPlus j m τ (-(z1 + z2)) + thetaPlus (-j) m τ (-(z1 + z2)) =
        thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2) := fun j ↦ by
    rw [← thetaPlus_neg_index j m τ (z1 + z2), ← thetaPlus_neg_index (-j) m τ (z1 + z2), neg_neg,
      add_comm (thetaPlus (-j) _ _ _)]
  have hcancel :
      (∑ j ∈ Finset.Ioo 0 (2 * m),
          zwegersR j m τ (-((z1 - z2) / 2)) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) +
        ∑ j ∈ Finset.Ioo 0 (2 * m),
          zwegersR j m τ ((z1 - z2) / 2) *
            (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) = 0 := by
    have hbij :
        (∑ j ∈ Finset.Ioo 0 (2 * m),
            zwegersR j m τ (-((z1 - z2) / 2)) *
              (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2))) =
          ∑ j ∈ Finset.Ioo 0 (2 * m),
            -zwegersR j m τ ((z1 - z2) / 2) *
              (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) := by
      refine Finset.sum_bij (fun j _ ↦ 2 * m - j) (fun j hj ↦ ?_) ?_ ?_ (fun j hj ↦ ?_)
      · simp only [Finset.mem_Ioo] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ioo] at hj₁ hj₂; omega
      · intro j hj; simp only [Finset.mem_Ioo] at hj
        exact ⟨2 * m - j, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Finset.mem_Ioo] at hj
        have hjm : j ≤ 2 * m := hj.2.le
        have h1 : thetaPlus (j : ℝ) m τ (z1 + z2) =
            thetaPlus (-((2 * m - j : ℕ) : ℝ)) m τ (z1 + z2) := by
          rw [show -((2 * m - j : ℕ) : ℝ) = (j : ℝ) + 2 * (-1 : ℤ) * m by
            rw [Nat.cast_sub hjm]; push_cast; ring, thetaPlus_shift_index (j : ℝ) hm0 (-1)]
        have h2 : thetaPlus (-j : ℝ) m τ (z1 + z2) =
            thetaPlus ((2 * m - j : ℕ) : ℝ) m τ (z1 + z2) := by
          rw [show ((2 * m - j : ℕ) : ℝ) = (-j : ℝ) + 2 * (1 : ℤ) * m by
            rw [Nat.cast_sub hjm]; push_cast; ring, thetaPlus_shift_index (-j : ℝ) hm0 1]
        have hr : zwegersR (j : ℝ) m τ (-((z1 - z2) / 2)) =
            -zwegersR ((2 * m - j : ℕ) : ℝ) m τ ((z1 - z2) / 2) := by
          have hz := zwegersR_two_mul_sub_neg hm (2 * (m : ℤ) - j) hτ ((z1 - z2) / 2)
          have hsub : (2 * (m : ℝ) - ((2 * (m : ℤ) - j : ℤ) : ℝ)) = j := by push_cast; ring
          have hsub' : ((2 * (m : ℤ) - j : ℤ) : ℝ) = ((2 * m - j : ℕ) : ℝ) := by
            rw [Nat.cast_sub hjm]; push_cast; ring
          rw [hsub, hsub'] at hz; exact hz
        rw [hr, h1, h2, add_comm (thetaPlus (-((2 * m - j : ℕ) : ℝ)) _ _ _)]
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by ring
  have hr0 := zwegersR_neg_add_neg_index hm_pos 0 hτ ((z1 - z2) / 2)
  simp only [Complex.ofReal_zero, neg_zero, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_mul, add_zero, Complex.exp_zero, mul_one] at hr0
  rw [phiAdd_def, phiAdd_def, hu, show -z1 + -z2 = -(z1 + z2) by ring]
  have hth_eq :
      (∑ j ∈ Finset.range (2 * m), zwegersR j m τ (-((z1 - z2) / 2)) *
          (thetaPlus j m τ (-(z1 + z2)) + thetaPlus (-j) m τ (-(z1 + z2)))) =
        ∑ j ∈ Finset.range (2 * m), zwegersR j m τ (-((z1 - z2) / 2)) *
          (thetaPlus j m τ (z1 + z2) + thetaPlus (-j) m τ (z1 + z2)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hth_even]
  rw [hth_eq, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, neg_zero]
  linear_combination -(1 / 2 : ℂ) * hcancel - (thetaPlus 0 m τ (z1 + z2)) * hr0

/-- Oddness of $\widetilde{\Phi}^{[m,0]\,\ast}$ off $\mathbb{Z}\tau + \mathbb{Z}$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, -z_1, -z_2, 0) =
-\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_neg {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiTildeAst m τ (-z1) (-z2) = -phiTildeAst m τ z1 z2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := phiAst_neg_add_self hm_pos hτ hz1 hz2
  have h2 := phiAdd_neg_add_self hm hτ z1 z2
  rw [phiTildeAst_def, phiTildeAst_def]
  linear_combination h1 + h2

/-! ### $\tau$-quasi-periodicity: $z_2 \mapsto z_2 + \tau$ and $z_1 \mapsto z_1 + \tau$ -/

/-- Index-shifting step of $R_{j,m}$ under $u \mapsto u - \tau/2$. -/
theorem zwegersR_sub_half_tau {m : ℕ} (hm : 0 < m) (j : ℤ) (τ z1 z2 : ℂ) :
    cexp (-π * I * m * τ / 2 - π * I * m * (z1 + z2)) *
        zwegersR j m τ ((z1 - (z2 + τ)) / 2) =
      cexp (-2 * π * I * m * z1) * zwegersR (j + m : ℤ) m τ ((z1 - z2) / 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [zwegersR_def, zwegersR_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [zwegersRTerm_def, zwegersRTerm_def]
  have him : ((z1 - (z2 + τ)) / 2).im = ((z1 - z2) / 2).im - τ.im / 2 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.div_im, Complex.im_ofNat, Complex.re_ofNat]
    norm_num [Complex.normSq]; ring
  have harg : ∀ hτ0 : τ.im ≠ 0,
      ((n : ℝ) + j / (2 * m) - ((z1 - (z2 + τ)) / 2).im / τ.im) =
        ((n : ℝ) + ((j + m : ℤ) : ℝ) / (2 * m) - ((z1 - z2) / 2).im / τ.im) := fun hτ0 ↦ by
    rw [him]; push_cast; field_simp [hm0, hτ0]; ring
  have hexp :
      cexp (-π * I * m * τ / 2 - π * I * m * (z1 + z2)) *
          cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
            4 * π * I * m * ((n : ℂ) + j / (2 * m)) * ((z1 - (z2 + τ)) / 2)) =
        cexp (-2 * π * I * m * z1) *
          cexp (-2 * π * I * τ * m * ((n : ℂ) + ((j + m : ℤ) : ℝ) / (2 * m)) ^ 2 +
            4 * π * I * m * ((n : ℂ) + ((j + m : ℤ) : ℝ) / (2 * m)) * ((z1 - z2) / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp [hmC]; ring
  by_cases hτ0 : τ.im = 0
  · simp only [hτ0, mul_zero, Real.sqrt_zero, div_zero, zwegersE_zero, sub_zero]
    push_cast at hexp ⊢
    rw [mul_left_comm _ _ (cexp _), hexp]; ring
  · rw [harg hτ0]
    push_cast at hexp ⊢
    rw [mul_left_comm _ _ (cexp _), hexp]; ring

/-- $\tau$-shift formula for $\Phi_{\rm add}^{[m,0]\,\ast}$ in $z_2$. -/
theorem phiAdd_add_tau_snd {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 : ℂ) :
    phiAdd m τ z1 (z2 + τ) =
      cexp (-2 * π * I * m * z1) * phiAdd m τ z1 z2 +
        cexp (-2 * π * I * m * z1) *
          ∑ k ∈ Finset.range m,
            cexp (π * I * k * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ j ∈ Finset.range (2 * m),
      zwegersR j m τ ((z1 - (z2 + τ)) / 2) *
          (thetaPlus j m τ (z1 + (z2 + τ)) + thetaPlus (-j) m τ (z1 + (z2 + τ))) =
        cexp (-2 * π * I * m * z1) *
          (zwegersR (j + m : ℤ) m τ ((z1 - z2) / 2) *
            (thetaPlus ((j + m : ℤ) : ℝ) m τ (z1 + z2) +
              thetaPlus (-((j + m : ℤ) : ℝ)) m τ (z1 + z2))) := by
    intro j _
    rw [show z1 + (z2 + τ) = (z1 + z2) + (1 : ℝ) * τ by push_cast; ring]
    have h1 := thetaPlus_add_real_mul_tau (j : ℝ) hm0 1 τ (z1 + z2)
    have h2 := thetaPlus_add_real_mul_tau (-j : ℝ) hm0 1 τ (z1 + z2)
    rw [show (j : ℝ) + m * 1 = ((j + m : ℤ) : ℝ) by push_cast; ring] at h1
    rw [show (-j : ℝ) + m * 1 = -((j + m : ℤ) : ℝ) + 2 * (1 : ℤ) * m by push_cast; ring,
      thetaPlus_shift_index (-((j + m : ℤ) : ℝ)) hm0 1] at h2
    have hz := zwegersR_sub_half_tau hm (j : ℤ) τ z1 z2
    push_cast at h1 h2 hz ⊢
    rw [h1, h2]
    have hm1 : cexp (-π * I * m * 1 ^ 2 * τ / 2 - π * I * m * 1 * (z1 + z2)) =
        cexp (-π * I * m * τ / 2 - π * I * m * (z1 + z2)) := by congr 1; ring
    rw [hm1, ← mul_add, mul_left_comm (zwegersR _ _ _ _), ← mul_assoc (cexp _), hz]
    ring
  rw [phiAdd_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsplit : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow :
      (∑ j ∈ Finset.range m, zwegersR (j + m : ℤ) m τ ((z1 - z2) / 2) *
          (thetaPlus ((j + m : ℤ) : ℝ) m τ (z1 + z2) +
            thetaPlus (-((j + m : ℤ) : ℝ)) m τ (z1 + z2))) =
        ∑ k ∈ Finset.Ico m (2 * m), zwegersR k m τ ((z1 - z2) / 2) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
    refine Finset.sum_bij (fun j _ ↦ j + m) (fun j hj ↦ ?_) ?_ ?_ (fun j _ ↦ ?_)
    · simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
    · push_cast; rfl
  have hhigh :
      (∑ j ∈ Finset.Ico m (2 * m), zwegersR (j + m : ℤ) m τ ((z1 - z2) / 2) *
          (thetaPlus ((j + m : ℤ) : ℝ) m τ (z1 + z2) +
            thetaPlus (-((j + m : ℤ) : ℝ)) m τ (z1 + z2))) =
        (∑ k ∈ Finset.range m, zwegersR k m τ ((z1 - z2) / 2) *
            (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))) -
          2 * ∑ k ∈ Finset.range m,
            cexp (π * I * k * (z1 - z2)) *
              cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
    have hbij :
        (∑ j ∈ Finset.Ico m (2 * m), zwegersR (j + m : ℤ) m τ ((z1 - z2) / 2) *
            (thetaPlus ((j + m : ℤ) : ℝ) m τ (z1 + z2) +
              thetaPlus (-((j + m : ℤ) : ℝ)) m τ (z1 + z2))) =
          ∑ k ∈ Finset.range m,
            (zwegersR k m τ ((z1 - z2) / 2) -
              2 * cexp (π * I * k * (z1 - z2)) *
                cexp (2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * m)))) *
              (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
      refine Finset.sum_bij (fun j _ ↦ j - m) (fun j hj ↦ ?_) ?_ ?_ (fun j hj ↦ ?_)
      · simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Finset.mem_Ico] at hj
        have hmk : m ≤ j := hj.1
        have hth1 : thetaPlus ((j + m : ℤ) : ℝ) m τ (z1 + z2) =
            thetaPlus ((j - m : ℕ) : ℝ) m τ (z1 + z2) := by
          rw [show ((j + m : ℤ) : ℝ) = ((j - m : ℕ) : ℝ) + 2 * (1 : ℤ) * m by
            rw [Nat.cast_sub hmk]; push_cast; ring, thetaPlus_shift_index _ hm0 1]
        have hth2 : thetaPlus (-((j + m : ℤ) : ℝ)) m τ (z1 + z2) =
            thetaPlus (-((j - m : ℕ) : ℝ)) m τ (z1 + z2) := by
          rw [show -((j + m : ℤ) : ℝ) = -((j - m : ℕ) : ℝ) + 2 * (-1 : ℤ) * m by
            rw [Nat.cast_sub hmk]; push_cast; ring, thetaPlus_shift_index _ hm0 (-1)]
        have hzr := zwegersR_add_two_mul hm ((j - m : ℕ) : ℤ) hτ ((z1 - z2) / 2)
        push_cast at hzr
        rw [show ((j - m : ℕ) : ℝ) + 2 * (m : ℝ) = ((j + m : ℤ) : ℝ) by
          rw [Nat.cast_sub hmk]; push_cast; ring] at hzr
        have hexp_eq :
            cexp (-2 * π * I * τ * (m : ℂ) * (((j - m : ℕ) : ℂ) / (2 * m)) ^ 2 +
                4 * π * I * (m : ℂ) * (((j - m : ℕ) : ℂ) / (2 * m)) * ((z1 - z2) / 2)) =
              cexp (π * I * ((j - m : ℕ) : ℂ) * (z1 - z2)) *
                cexp (2 * π * I * τ * (-(((j - m : ℕ) : ℂ) ^ 2) / (4 * m))) := by
          rw [← Complex.exp_add]; congr 1; field_simp [hmC]; ring
        rw [hth1, hth2, hzr, hexp_eq]; ring
    rw [hbij]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlow, hhigh, phiAdd_def]
  have hsum_combine :
      (∑ k ∈ Finset.Ico m (2 * m), zwegersR k m τ ((z1 - z2) / 2) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2))) +
        ∑ k ∈ Finset.range m, zwegersR k m τ ((z1 - z2) / 2) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) =
        ∑ k ∈ Finset.range (2 * m), zwegersR k m τ ((z1 - z2) / 2) *
          (thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)) := by
    rw [hsplit, Finset.sum_union hdisj, add_comm]
  linear_combination (-(1 / 2 : ℂ) * cexp (-2 * π * I * m * z1)) * hsum_combine

/-- Quasi-periodicity of $\widetilde{\Phi}^{[m,0]\,\ast}$ under $z_2 \mapsto z_2 + \tau$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2 + \tau, 0) =
e^{-2\pi i m z_1} \widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_add_tau_snd {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiTildeAst m τ z1 (z2 + τ) = cexp (-2 * π * I * m * z1) * phiTildeAst m τ z1 z2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := phiAst_pos_add_tau_mul_nonneg hm_pos 0 (p := 1) (by omega : (0 : ℤ) ≤ 1) (m : ℤ)
    (by simp) hτ hz1 hz2
  have h2 := phiAdd_add_tau_snd hm hτ z1 z2
  push_cast at h1
  simp only [one_mul, Int.toNat_natCast, zero_add] at h1
  rw [show -2 * π * I * (m : ℂ) * 1 * z1 = -2 * π * I * m * z1 by ring] at h1
  rw [phiTildeAst_def, phiTildeAst_def, h1, h2]
  ring

/-- Quasi-periodicity of $\widetilde{\Phi}^{[m,0]\,\ast}$ under $z_1 \mapsto z_1 + \tau$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1 + \tau, z_2, 0) =
e^{-2\pi i m z_2} \widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_add_tau_fst {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiTildeAst m τ (z1 + τ) z2 = cexp (-2 * π * I * m * z2) * phiTildeAst m τ z1 z2 := by
  have hτL : τ ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
    simpa [UpperHalfPlane.periodPair_ω₁] using (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₁_mem_lattice
  have hz1' : -(z1 + τ) ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun h ↦ by
    apply hz1; simpa using sub_mem (neg_mem h) hτL
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have hshift := phiTildeAst_add_tau_snd hm hτ hz2' hz1'
  rw [show -(z1 + τ) + τ = -z1 by ring, phiTildeAst_neg_swap m τ z1 z2,
    phiTildeAst_neg_swap m τ (z1 + τ) z2] at hshift
  have hcexp : cexp (-2 * π * I * m * z2) * cexp (-2 * π * I * m * (-z2)) = 1 := by
    rw [← Complex.exp_add, show -2 * π * I * m * z2 + -2 * π * I * m * (-z2) = 0 by ring,
      Complex.exp_zero]
  linear_combination -cexp (-2 * π * I * m * z2) * hshift -
    phiTildeAst m τ (z1 + τ) z2 * hcexp

/-! ### Period-lattice topology and $S$-inversion invariance -/

/-- $\mathrm{Im}(-1/\tau) > 0$ whenever $\mathrm{Im}\,\tau > 0$. -/
theorem inv_neg_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  rw [neg_div, Complex.neg_im, Complex.div_im, Complex.one_im, Complex.one_re, zero_mul, one_mul,
    zero_div, zero_sub, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr hτ0)

/-- $z / \tau \in \Lambda_{-1/\tau} \iff z \in \Lambda_\tau$. -/
theorem mem_lattice_div_neg_inv_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    z / τ ∈ (UpperHalfPlane.periodPair ⟨-1 / τ, inv_neg_im_pos hτ⟩).lattice ↔
      z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  constructor
  · intro hz
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
    refine PeriodPair.mem_lattice.mpr ⟨b, -a, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Int.cast_neg, mul_one]
    have h := congrArg (· * τ) hab
    field_simp [hτ0] at h
    linear_combination h
  · intro hz
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
    refine PeriodPair.mem_lattice.mpr ⟨-b, a, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Int.cast_neg, mul_one]
    have h := congrArg (· / τ) hab
    field_simp [hτ0] at h ⊢
    linear_combination h

/-- $z / \tau \notin \Lambda_{-1/\tau} \iff z \notin \Lambda_\tau$. -/
theorem notMem_lattice_div_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    z / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, inv_neg_im_pos hτ⟩).lattice ↔
      z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
  not_congr (mem_lattice_div_neg_inv_iff hτ z)

/-- Every nonzero point of $\mathbb{Z}\tau + \mathbb{Z}$ has norm at least $\min(\mathrm{Im}\,\tau,
1)$. -/
theorem mem_lattice_norm_ge {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ}
    (hw : w ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (hw0 : w ≠ 0) :
    min τ.im 1 ≤ ‖w‖ := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hw
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb0 ↦ hw0 (by rw [← hab, ha, hb0]; simp)
    have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
    have hw_eq : w = (b : ℂ) := by rw [← hab, ha]; simp
    rw [hw_eq, Complex.norm_intCast]
    exact (min_le_right τ.im 1).trans hb1
  · have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
    have him : w.im = (a : ℝ) * τ.im := by
      rw [← hab, Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    calc
      min τ.im 1 ≤ τ.im := min_le_left τ.im 1
      _ ≤ |(a : ℝ)| * τ.im := le_mul_of_one_le_left hτ.le ha1
      _ = |w.im| := by rw [him, abs_mul, abs_of_pos hτ]
      _ ≤ ‖w‖ := Complex.abs_im_le_norm w

/-- The complement $\mathbb{C} \setminus (\mathbb{Z}\tau + \mathbb{Z})$ is open. -/
theorem isOpen_compl_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    IsOpen ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ)ᶜ := by
  rw [Metric.isOpen_iff]
  intro z hz
  let A : ℤ := Nat.ceil ((|z.im| + 1) / τ.im)
  let B : ℤ := Nat.ceil (|z.re| + 1 + (A : ℝ) * |τ.re|)
  let S : Finset (ℤ × ℤ) := (Finset.Icc (-A) A) ×ˢ (Finset.Icc (-B) B)
  let F : Finset ℂ := S.image fun p : ℤ × ℤ ↦ (p.1 : ℂ) * τ + p.2
  have hzF : z ∉ (F : Set ℂ) := fun hmem ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨p, _, hp⟩ := hmem
    exact hz (PeriodPair.mem_lattice.mpr ⟨p.1, p.2, by simpa [UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂] using hp⟩)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp F.finite_toSet.isClosed.isOpen_compl z hzF
  refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, fun w hw hlat ↦ ?_⟩
  have hw1 : dist w z < 1 := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
  apply hr₀_sub ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hlat
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  have ha_bound : |(a : ℝ)| ≤ (A : ℝ) := by
    have him : |w.im - z.im| < 1 := by
      have h1 := Complex.abs_im_le_norm (w - z); rw [Complex.sub_im] at h1
      exact h1.trans_lt (by simpa [Complex.dist_eq] using hw1)
    have himw : |(a : ℝ)| * τ.im = |w.im| := by
      have : w.im = (a : ℝ) * τ.im := by
        rw [← hab, Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
      rw [this, abs_mul, abs_of_pos hτ]
    have htri : |w.im| ≤ |z.im| + 1 := by
      have := abs_add_le (w.im - z.im) z.im; rw [sub_add_cancel] at this; linarith
    have hdiv : |(a : ℝ)| ≤ (|z.im| + 1) / τ.im := by rw [le_div_iff₀ hτ]; linarith
    exact hdiv.trans (by exact_mod_cast Nat.le_ceil _)
  have hb_bound : |(b : ℝ)| ≤ (B : ℝ) := by
    have hre : |w.re - z.re| < 1 := by
      have h1 := Complex.abs_re_le_norm (w - z); rw [Complex.sub_re] at h1
      exact h1.trans_lt (by simpa [Complex.dist_eq] using hw1)
    have hrew : (b : ℝ) = w.re - (a : ℝ) * τ.re := by
      have : w.re = (a : ℝ) * τ.re + (b : ℝ) := by
        rw [← hab, Complex.add_re, Complex.intCast_re, Complex.mul_re,
          Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
      linarith
    have htri1 : |w.re| ≤ |z.re| + 1 := by
      have := abs_add_le (w.re - z.re) z.re; rw [sub_add_cancel] at this; linarith
    have htri2 : |(b : ℝ)| ≤ |w.re| + |(a : ℝ)| * |τ.re| := by
      rw [hrew, abs_sub_comm]
      calc |(a : ℝ) * τ.re - w.re| ≤ |(a : ℝ) * τ.re| + |w.re| := abs_sub _ _
        _ = |(a : ℝ)| * |τ.re| + |w.re| := by rw [abs_mul]
        _ = |w.re| + |(a : ℝ)| * |τ.re| := add_comm _ _
    have hmul : |(a : ℝ)| * |τ.re| ≤ (A : ℝ) * |τ.re| :=
      mul_le_mul_of_nonneg_right ha_bound (abs_nonneg _)
    exact (htri2.trans (by linarith : |w.re| + |(a : ℝ)| * |τ.re| ≤
      |z.re| + 1 + (A : ℝ) * |τ.re|)).trans (by exact_mod_cast Nat.le_ceil _)
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(a, b), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast ha_bound)),
      Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hb_bound))⟩, hab⟩

/-- The period lattice $\mathbb{Z}\tau + \mathbb{Z}$ is countable. -/
theorem countable_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ).Countable := by
  refine (Set.countable_range fun p : ℤ × ℤ ↦ (p.1 : ℂ) * τ + p.2).mono fun z hz ↦ ?_
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  exact ⟨(a, b), hab⟩

/-- The complement $\mathbb{C} \setminus (\mathbb{Z}\tau + \mathbb{Z})$ is path-connected. -/
theorem isPathConnected_compl_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    IsPathConnected ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ)ᶜ :=
  (countable_lattice hτ).isPathConnected_compl_of_one_lt_rank (by
    simp only [Complex.rank_real_complex, Nat.one_lt_ofNat])

end Papers.arxiv_2210_02280
