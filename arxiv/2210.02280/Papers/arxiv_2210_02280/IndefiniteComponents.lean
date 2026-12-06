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
public import Papers.arxiv_2210_02280.ZwegersCompletion

import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Components $\widetilde{\psi}^{(i)}$, $\Xi^{(i)}$, and $\Upsilon^{(i)}$ (Section 8)

This module formalizes Section 8 of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`):

- **Dedekind $\eta$ and $\theta_{0,\frac12}$ modular identities**: `eta_S_transform`,
  `eta_S_transform_cube`, `eta_add_one_tau_cube`, `thetaPlus_zero_half_S_transform`, and
  `thetaPlus_zero_half_add_one_tau`.
- **Section 8.1**: `psiTilde1`, `psiTilde2`, `psiTilde1_eq_add_half`, and **Lemma 8.1**.
- **Section 8.2**: `Xi1`, `Xi2`, `Upsilon1`, `Upsilon2`, **Lemma 8.2**, and **Lemma 8.3**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 8,
lines 3983--4394.

## Formalization Notes

- Lemma 8.2(2) proof (`main.tex` line 4291) prints $(\tau, z)$ in an underbrace where both the
  statement and line 4274 have $(\tau, 0)$; the theorem itself is unaffected.
- Lemma 8.3(2) proof (`main.tex` line 4384) prints `-` instead of `+` in an underbrace where both
  the statement and line 4376 have `+`; the theorem itself is unaffected.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Dedekind $\eta$ and $\theta_{0,\frac12}$ modular transformation helpers -/

private lemma eq_of_sq_eq_of_re_pos {w₁ w₂ : ℂ} (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) : w₁ = w₂ := by
  have hprod : (w₁ - w₂) * (w₁ + w₂) = 0 := by linear_combination hsq
  have hne : w₁ + w₂ ≠ 0 := by
    intro h0
    have hre : (w₁ + w₂).re = 0 := by rw [h0, Complex.zero_re]
    rw [Complex.add_re] at hre
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

private lemma csqrt_I_inv_mul_csqrt_eq_cpow_neg_I_mul {τ : ℂ} (hτ : 0 < τ.im) :
    (Complex.sqrt I)⁻¹ * Complex.sqrt τ = (-I * τ) ^ (1 / 2 : ℂ) := by
  have hre_negI : 0 < (-I * τ).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    exact hτ
  have hcpow : (-I * τ) ^ (1 / 2 : ℂ) = Complex.sqrt (-I * τ) := by rw [one_div]; rfl
  have hre_cpow : 0 < ((-I * τ) ^ (1 / 2 : ℂ)).re := by
    rw [hcpow]
    exact (Complex.sqrt_re_pos_iff (-I * τ)).mpr (Or.inl hre_negI)
  have hre_sqrtI : (Complex.sqrt I).re = 1 / √2 := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
    simp only [Complex.norm_I, Complex.I_re, add_zero]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have him_sqrtI : (Complex.sqrt I).im = 1 / √2 := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt (by simp)]
    simp only [Complex.norm_I, Complex.I_re, sub_zero]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hre_sqrtτ : 0 < (Complex.sqrt τ).re :=
    (Complex.sqrt_re_pos_iff τ).mpr (UpperHalfPlane.mem_slitPlane ⟨τ, hτ⟩)
  have him_sqrtτ : 0 ≤ (Complex.sqrt τ).im := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hτ.le]
    exact Real.sqrt_nonneg _
  have hre_w : 0 < ((Complex.sqrt I)⁻¹ * Complex.sqrt τ).re := by
    have hnormI : Complex.normSq (Complex.sqrt I) = 1 := by
      rw [Complex.normSq_apply, hre_sqrtI, him_sqrtI]; ring_nf; norm_num
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hnormI, div_one, div_one,
      hre_sqrtI, him_sqrtI]
    have h2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    have ha : 0 < 1 / √2 * (Complex.sqrt τ).re := mul_pos (one_div_pos.mpr h2) hre_sqrtτ
    have hb : 0 ≤ 1 / √2 * (Complex.sqrt τ).im := mul_nonneg (one_div_pos.mpr h2).le him_sqrtτ
    linarith
  refine eq_of_sq_eq_of_re_pos ?_ hre_w hre_cpow
  rw [mul_pow, inv_pow, Complex.sq_sqrt, Complex.sq_sqrt, hcpow, Complex.sq_sqrt, inv_I]

/-- $(-i\tau)^{1/2} \neq 0$ for $\mathrm{Im}\,\tau > 0$. -/
theorem cpow_neg_I_mul_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hre : 0 < (-I * τ).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    exact hτ
  have hre_cpow : 0 < ((-I * τ) ^ (1 / 2 : ℂ)).re := by
    rw [show (-I * τ) ^ (1 / 2 : ℂ) = Complex.sqrt (-I * τ) by rw [one_div]; rfl]
    exact (Complex.sqrt_re_pos_iff (-I * τ)).mpr (Or.inl hre)
  intro h0
  rw [h0, Complex.zero_re] at hre_cpow
  exact lt_irrefl _ hre_cpow

/-- $(-i\tau) (-i\tau)^{1/2} = (-i\tau)^{3/2}$ for $\mathrm{Im}\,\tau > 0$. -/
theorem neg_I_mul_cpow_half_eq_cpow_three_halves {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) * (-I * τ) ^ (1 / 2 : ℂ) = (-I * τ) ^ (3 / 2 : ℂ) := by
  have hne : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (UpperHalfPlane.ne_zero ⟨τ, hτ⟩)
  rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ hne, Complex.cpow_one]

/-- $((-i\tau)^{1/2})^3 = (-i\tau)^{3/2}$ for $\mathrm{Im}\,\tau > 0$. -/
theorem cpow_neg_I_mul_half_cube {τ : ℂ} (hτ : 0 < τ.im) :
    ((-I * τ) ^ (1 / 2 : ℂ)) ^ 3 = (-I * τ) ^ (3 / 2 : ℂ) := by
  have hsq : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [show (-I * τ) ^ (1 / 2 : ℂ) = Complex.sqrt (-I * τ) by rw [one_div]; rfl, Complex.sq_sqrt]
  calc
    ((-I * τ) ^ (1 / 2 : ℂ)) ^ 3
      = ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 * (-I * τ) ^ (1 / 2 : ℂ) := by ring
    _ = (-I * τ) * (-I * τ) ^ (1 / 2 : ℂ) := by rw [hsq]
    _ = (-I * τ) ^ (3 / 2 : ℂ) := neg_I_mul_cpow_half_eq_cpow_three_halves hτ

/-- $S$-transformation of Dedekind's $\eta$: $\eta(-1/\tau) = (-i\tau)^{1/2} \eta(\tau)$. -/
theorem eta_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hτ
  change ModularForm.eta (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) at h
  rw [h, ← mul_assoc, csqrt_I_inv_mul_csqrt_eq_cpow_neg_I_mul hτ]

/-- $S$-transformation of $\eta(\tau)^3$: $\eta(-1/\tau)^3 = (-i\tau)^{3/2} \eta(\tau)^3$. -/
theorem eta_S_transform_cube {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) ^ 3 = (-I * τ) ^ (3 / 2 : ℂ) * ModularForm.eta τ ^ 3 := by
  rw [eta_S_transform hτ, mul_pow, cpow_neg_I_mul_half_cube hτ]

/-- $T$-transformation of $\eta(\tau)^3$: $\eta(\tau + 1)^3 = e^{\pi i / 4} \eta(\tau)^3$. -/
theorem eta_add_one_tau_cube (τ : ℂ) :
    ModularForm.eta (τ + 1) ^ 3 = cexp (π * I / 4) * ModularForm.eta τ ^ 3 := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ + 1),
    TauCeti.ModularForm.eta_eq_exp_mul_tprod τ, mul_pow, mul_pow]
  have hq : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp : cexp (2 * π * I * (τ + 1) / 24) ^ 3 =
      cexp (π * I / 4) * cexp (2 * π * I * τ / 24) ^ 3 := by
    simp only [← Complex.exp_nat_mul, Nat.cast_ofNat]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hq, hexp, mul_assoc]

/-- $S$-transformation of $\theta_{0, \frac12}$:
$\theta_{0,\frac12}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\frac{\pi i z^2}{4\tau}}
\theta_{0,\frac12}(\tau, z)$. -/
theorem thetaPlus_zero_half_S_transform {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaPlus 0 (1 / 2) (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / (4 * τ)) * thetaPlus 0 (1 / 2) τ z := by
  have h := thetaPlus_S_transform_int (N := 1) one_pos 0 hτ z
  simp only [Int.cast_zero, Nat.cast_one, Nat.cast_zero, Finset.range_one, Finset.sum_singleton,
    mul_zero, zero_mul, Complex.exp_zero, one_mul, Real.sqrt_one, Complex.ofReal_one,
    div_one] at h
  rw [h]
  congr 2
  congr 1
  ring

/-- $T$-transformation of $\theta_{0, \frac12}$:
$\theta_{0,\frac12}(\tau+1, z) = \theta_{0,\frac12}^{(-)}(\tau, z)$. -/
theorem thetaPlus_zero_half_add_one_tau (τ z : ℂ) :
    thetaPlus 0 (1 / 2) (τ + 1) z = thetaMinus 0 (1 / 2) τ z := by
  have h := thetaPlus_half_symm_add_one_tau 0 0 τ z
  simp only [Nat.cast_zero, zero_add, Int.cast_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Complex.exp_zero, one_mul] at h
  linear_combination (1 / 2 : ℂ) * h

/-! ### Section 8.1: $\widetilde{\psi}^{(i)[m]\,\ast}$ and Lemma 8.1 -/

/-- The auxiliary function $\widetilde{\psi}^{(1)[m]\,\ast}(\tau, z) :=
\widetilde{\Phi}^{[m,0]\,\ast}\bigl(\tau, \frac{z+\tau-1}{2}, \frac{z-\tau+1}{2}, 0\bigr)$. -/
noncomputable def psiTilde1 (m : ℕ) (τ z : ℂ) : ℂ :=
  phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2)

theorem psiTilde1_def (m : ℕ) (τ z : ℂ) :
    psiTilde1 m τ z = phiTildeAst m τ (z / 2 + τ / 2 - 1 / 2) (z / 2 - τ / 2 + 1 / 2) := by
  rfl

/-- Alternative representation $\widetilde{\psi}^{(1)[m]\,\ast}(\tau, z) =
\widetilde{\Phi}^{[m,0]\,\ast}\bigl(\tau, \frac{z+\tau+1}{2}, \frac{z-\tau-1}{2}, 0\bigr)$
from $1$-periodicity of $\widetilde{\Phi}^{[m,0]\,\ast}$. -/
theorem psiTilde1_eq_add_half {m : ℕ} (hm : 0 < m) (τ z : ℂ) :
    psiTilde1 m τ z = phiTildeAst m τ (z / 2 + τ / 2 + 1 / 2) (z / 2 - τ / 2 - 1 / 2) := by
  rw [psiTilde1_def, show z / 2 + τ / 2 + 1 / 2 = (z / 2 + τ / 2 - 1 / 2) + 1 by ring,
    phiTildeAst_add_one_fst hm,
    show z / 2 - τ / 2 + 1 / 2 = (z / 2 - τ / 2 - 1 / 2) + 1 by ring,
    phiTildeAst_add_one_snd hm]

/-- The auxiliary function $\widetilde{\psi}^{(2)[m]\,\ast}(\tau, z) :=
\widetilde{\Phi}^{[m,0]\,\ast}\bigl(\tau, \frac{z+\tau}{2}, \frac{z-\tau}{2}, 0\bigr)$. -/
noncomputable def psiTilde2 (m : ℕ) (τ z : ℂ) : ℂ :=
  phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2)

theorem psiTilde2_def (m : ℕ) (τ z : ℂ) :
    psiTilde2 m τ z = phiTildeAst m τ (z / 2 + τ / 2) (z / 2 - τ / 2) := by
  rfl

/-- **Lemma 8.1, part 1**: for $m \in \mathbb{N}_+$,
$\mathrm{Im}\,\tau > 0$, and $\theta_{0,\frac12}(\tau, z) \neq 0$,
$$\widetilde{\psi}^{(1)[m]\,\ast}\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
(-1)^m \tau \, e^{\frac{\pi i m}{2\tau} z^2} e^{-\frac{\pi i m}{2\tau}} q^{-\frac{m}{4}}
\widetilde{\psi}^{(1)[m]\,\ast}(\tau, z).$$ -/
theorem lemma_8_1_part1 {m : ℕ} (hm : 0 < m) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    psiTilde1 m (-1 / τ) (z / τ) =
      (-1 : ℂ) ^ m * τ * cexp (π * I * m * z ^ 2 / (2 * τ)) *
        cexp (-π * I * m / (2 * τ)) * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        psiTilde1 m τ z := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  let z1 : ℂ := z / 2 + τ / 2 - 1 / 2
  let z2 : ℂ := z / 2 - τ / 2 + 1 / 2
  have hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lattice_half_add_sub_one_of_thetaPlus_ne_zero hτ hz
  have hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lattice_half_sub_add_one_of_thetaPlus_ne_zero hτ hz
  have hz1_div : z1 / τ = (z / τ) / 2 + (-1 / τ) / 2 + 1 / 2 := by
    dsimp [z1]; field_simp [hτ0]; ring
  have hz2_div : z2 / τ = (z / τ) / 2 - (-1 / τ) / 2 - 1 / 2 := by
    dsimp [z2]; field_simp [hτ0]; ring
  rw [psiTilde1_eq_add_half hm, ← hz1_div, ← hz2_div, phiTildeAst_S_transform hm hτ hz1 hz2,
    ← psiTilde1_def m τ z]
  have hm1 : (-1 : ℂ) ^ m = cexp (π * I * m) := by
    rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hexp :
      cexp (2 * π * I * m * z1 * z2 / τ) =
        (-1 : ℂ) ^ m * cexp (π * I * m * z ^ 2 / (2 * τ)) *
          cexp (-π * I * m / (2 * τ)) * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) := by
    rw [hm1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [z1, z2]
    field_simp [hτ0]
    ring
  rw [hexp]
  ring

/-- **Lemma 8.1, part 2**:
$\widetilde{\psi}^{(1)[m]\,\ast}(\tau + 1, z) = \widetilde{\psi}^{(2)[m]\,\ast}(\tau, z)$. -/
theorem lemma_8_1_part2 {m : ℕ} (hm : 0 < m) (τ z : ℂ) :
    psiTilde1 m (τ + 1) z = psiTilde2 m τ z := by
  rw [psiTilde1_def, psiTilde2_def,
    show z / 2 + (τ + 1) / 2 - 1 / 2 = z / 2 + τ / 2 by ring,
    show z / 2 - (τ + 1) / 2 + 1 / 2 = z / 2 - τ / 2 by ring,
    phiTildeAst_add_one_tau hm]

/-! ### Section 8.2: $\Xi^{(i)[m,p]\,\ast}$, $\Upsilon^{(i)[m,p]\,\ast}$, Lemmas 8.2--8.3 -/

/-- $\Xi^{(1)[m,p]\,\ast}(\tau, z) := (-1)^p q^{-\frac{m}{4}}
\theta_{p-m-\frac12, m+\frac12}^{(-)}(\tau, 0) \,
\widetilde{\psi}^{(1)[m]\,\ast}(\tau, z)$. -/
noncomputable def Xi1 (m : ℕ) (p : ℤ) (τ z : ℂ) : ℂ :=
  (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
    thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 * psiTilde1 m τ z

theorem Xi1_def (m : ℕ) (p : ℤ) (τ z : ℂ) :
    Xi1 m p τ z =
      (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 * psiTilde1 m τ z := by
  rfl

/-- $\Xi^{(2)[m,p]\,\ast}(\tau, z) := q^{-\frac{m}{4}}
\theta_{p-m-\frac12, m+\frac12}^{(-)}(\tau, 0) \,
\widetilde{\psi}^{(2)[m]\,\ast}(\tau, z)$. -/
noncomputable def Xi2 (m : ℕ) (p : ℤ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
    thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 * psiTilde2 m τ z

theorem Xi2_def (m : ℕ) (p : ℤ) (τ z : ℂ) :
    Xi2 m p τ z =
      cexp (2 * π * I * τ * (-(m : ℂ) / 4)) *
        thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 * psiTilde2 m τ z := by
  rfl

/-- $\Upsilon^{(1)[m,p]\,\ast}(\tau, z) := \eta(\tau)^3 \cdot
\dfrac{\theta_{p, m+\frac12}(\tau, z) + \theta_{-p, m+\frac12}(\tau, z)}{
\theta_{0, \frac12}(\tau, z)}$. -/
noncomputable def Upsilon1 (m : ℕ) (p : ℤ) (τ z : ℂ) : ℂ :=
  ModularForm.eta τ ^ 3 *
    ((thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) /
      thetaPlus 0 (1 / 2) τ z)

theorem Upsilon1_def (m : ℕ) (p : ℤ) (τ z : ℂ) :
    Upsilon1 m p τ z =
      ModularForm.eta τ ^ 3 *
        ((thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) /
          thetaPlus 0 (1 / 2) τ z) := by
  rfl

/-- $\Upsilon^{(2)[m,p]\,\ast}(\tau, z) := \eta(\tau)^3 \cdot
\dfrac{\theta_{p, m+\frac12}^{(-)}(\tau, z) + \theta_{-p, m+\frac12}^{(-)}(\tau, z)}{
\theta_{0, \frac12}^{(-)}(\tau, z)}$. -/
noncomputable def Upsilon2 (m : ℕ) (p : ℤ) (τ z : ℂ) : ℂ :=
  ModularForm.eta τ ^ 3 *
    ((thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) /
      thetaMinus 0 (1 / 2) τ z)

theorem Upsilon2_def (m : ℕ) (p : ℤ) (τ z : ℂ) :
    Upsilon2 m p τ z =
      ModularForm.eta τ ^ 3 *
        ((thetaMinus p ((m : ℝ) + 1 / 2) τ z + thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) /
          thetaMinus 0 (1 / 2) τ z) := by
  rfl

/-- **Lemma 8.2, part 1**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{Z}$, $\mathrm{Im}\,\tau > 0$, and $\theta_{0,\frac12}(\tau, z) \neq 0$,
$$\Xi^{(1)[m,p]\,\ast}\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
\frac{(-i\tau)^{3/2}}{\sqrt{2m+1}} e^{\frac{\pi i m}{2\tau} z^2}
\sum_{p'=0}^{2m} e^{-\frac{2\pi i}{2m+1} p p'} \Xi^{(1)[m,p']\,\ast}(\tau, z).$$ -/
theorem lemma_8_2_part1 {m : ℕ} (hm : 0 < m) (p : ℤ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    Xi1 m p (-1 / τ) (z / τ) =
      (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ∑ p' ∈ Finset.range (2 * m + 1),
          cexp (-2 * π * I * p * p' / (2 * m + 1)) * Xi1 m p' τ z := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  rw [Xi1_def, thetaMinus_half_S_transform m p hτ, lemma_8_1_part1 hm hτ hz]
  have hqS : cexp (2 * π * I * (-1 / τ) * (-(m : ℂ) / 4)) * cexp (-π * I * m / (2 * τ)) = 1 := by
    rw [← Complex.exp_add,
      show 2 * π * I * (-1 / τ) * (-(m : ℂ) / 4) + -π * I * m / (2 * τ) = 0 by
        field_simp [hτ0]; ring,
      Complex.exp_zero]
  have hpow1 : (-1 : ℂ) ^ p * (-1 : ℂ) ^ (m + p : ℤ) * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_natCast (-1 : ℂ) m, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show p + (m + p) + (m : ℤ) = 2 * (p + m) by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hcpow : -I * τ * (-I * τ) ^ (1 / 2 : ℂ) = (-I * τ) ^ (3 / 2 : ℂ) :=
    neg_I_mul_cpow_half_eq_cpow_three_halves hτ
  have hmul :
      ((-1 : ℂ) ^ p * cexp (2 * π * I * (-1 / τ) * (-(m : ℂ) / 4)) *
        (-I * (-1 : ℂ) ^ (m + p : ℤ) * (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ))) *
        ((-1 : ℂ) ^ m * τ * cexp (π * I * m * z ^ 2 / (2 * τ)) * cexp (-π * I * m / (2 * τ))) =
      ((-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ)) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) := by
    calc
      _ = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ (m + p : ℤ) * (-1 : ℂ) ^ m) *
            (cexp (2 * π * I * (-1 / τ) * (-(m : ℂ) / 4)) * cexp (-π * I * m / (2 * τ))) *
            ((-I * τ * (-I * τ) ^ (1 / 2 : ℂ)) / (Real.sqrt (2 * m + 1) : ℂ)) *
            cexp (π * I * m * z ^ 2 / (2 * τ)) := by ring
      _ = _ := by rw [hpow1, hqS, hcpow]; ring
  calc
    (-1 : ℂ) ^ p * cexp (2 * π * I * (-1 / τ) * (-(m : ℂ) / 4)) *
        (-I * (-1 : ℂ) ^ (m + p : ℤ) * (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
          ∑ p' ∈ Finset.range (2 * m + 1),
            (-1 : ℂ) ^ p' * cexp (-2 * π * I * p * p' / (2 * m + 1)) *
              thetaMinus (p' - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) *
        ((-1 : ℂ) ^ m * τ * cexp (π * I * m * z ^ 2 / (2 * τ)) * cexp (-π * I * m / (2 * τ)) *
          cexp (2 * π * I * τ * (-(m : ℂ) / 4)) * psiTilde1 m τ z)
      = ((-1 : ℂ) ^ p * cexp (2 * π * I * (-1 / τ) * (-(m : ℂ) / 4)) *
            (-I * (-1 : ℂ) ^ (m + p : ℤ) * (-I * τ) ^ (1 / 2 : ℂ) /
              (Real.sqrt (2 * m + 1) : ℂ)) *
            ((-1 : ℂ) ^ m * τ * cexp (π * I * m * z ^ 2 / (2 * τ)) *
              cexp (-π * I * m / (2 * τ)))) *
          ((cexp (2 * π * I * τ * (-(m : ℂ) / 4)) * psiTilde1 m τ z) *
            ∑ p' ∈ Finset.range (2 * m + 1),
              (-1 : ℂ) ^ p' * cexp (-2 * π * I * p * p' / (2 * m + 1)) *
                thetaMinus (p' - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) := by ring
    _ = (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ∑ p' ∈ Finset.range (2 * m + 1),
            cexp (-2 * π * I * p * p' / (2 * m + 1)) * Xi1 m p' τ z := by
        rw [hmul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [Xi1_def, zpow_natCast]
        push_cast
        ring

/-- **Lemma 8.2, part 2**: for $m \in \mathbb{N}_+$ and
$p \in \mathbb{Z}$,
$$\Xi^{(1)[m,p]\,\ast}(\tau + 1, z) = e^{\frac{\pi i}{4}} e^{\frac{\pi i}{2m+1} p^2}
\Xi^{(2)[m,p]\,\ast}(\tau, z).$$ -/
theorem lemma_8_2_part2 {m : ℕ} (hm : 0 < m) (p : ℤ) (τ z : ℂ) :
    Xi1 m p (τ + 1) z =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * Xi2 m p τ z := by
  rw [Xi1_def, thetaMinus_half_add_one_tau m p τ 0, lemma_8_1_part2 hm τ z, Xi2_def]
  have hp2 : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show p + p = 2 * p by ring, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hphase :
      cexp (2 * π * I * (τ + 1) * (-(m : ℂ) / 4)) * cexp (π * I / 2 * ((m : ℝ) + 1 / 2)) *
        cexp (π * I / (2 * m + 1) * p ^ 2) =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) *
        cexp (2 * π * I * τ * (-(m : ℂ) / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (-1 : ℂ) ^ p * cexp (2 * π * I * (τ + 1) * (-(m : ℂ) / 4)) *
        ((-1 : ℂ) ^ p * cexp (π * I / 2 * ((m : ℝ) + 1 / 2)) *
          cexp (π * I / (2 * m + 1) * p ^ 2) *
          thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) * psiTilde2 m τ z
      = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) *
          (cexp (2 * π * I * (τ + 1) * (-(m : ℂ) / 4)) *
            cexp (π * I / 2 * ((m : ℝ) + 1 / 2)) * cexp (π * I / (2 * m + 1) * p ^ 2)) *
          thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 * psiTilde2 m τ z := by ring
    _ = _ := by rw [hp2, one_mul, hphase]; ring

/-- **Lemma 8.3, part 1**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{Z}$, $\mathrm{Im}\,\tau > 0$, and $\theta_{0,\frac12}(\tau, z) \neq 0$,
$$\Upsilon^{(1)[m,p]\,\ast}\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
\frac{(-i\tau)^{3/2}}{\sqrt{2m+1}} e^{\frac{\pi i m}{2\tau} z^2}
\sum_{p'=0}^{2m} e^{-\frac{2\pi i}{2m+1} p p'} \Upsilon^{(1)[m,p']\,\ast}(\tau, z).$$ -/
theorem lemma_8_3_part1 (m : ℕ) (p : ℤ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    Upsilon1 m p (-1 / τ) (z / τ) =
      (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ∑ p' ∈ Finset.range (2 * m + 1),
          cexp (-2 * π * I * p * p' / (2 * m + 1)) * Upsilon1 m p' τ z := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hrt : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_neg_I_mul_half_ne_zero hτ
  have hexp0 : cexp (π * I * z ^ 2 / (4 * τ)) ≠ 0 := Complex.exp_ne_zero _
  have hS_num := thetaPlus_half_symm_S_transform m p hτ z
  have hS_den := thetaPlus_zero_half_S_transform hτ z
  rw [Upsilon1_def, eta_S_transform_cube hτ, hS_num, hS_den]
  have hratio :
      cexp (π * I * ((m : ℝ) + 1 / 2 : ℂ) * z ^ 2 / (2 * τ)) /
          cexp (π * I * z ^ 2 / (4 * τ)) =
        cexp (π * I * m * z ^ 2 / (2 * τ)) := by
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    field_simp [hτ0]
    ring
  have hden_cancel :
      (-I * τ) ^ (3 / 2 : ℂ) * ModularForm.eta τ ^ 3 *
          (((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
              cexp (π * I * ((m : ℝ) + 1 / 2 : ℂ) * z ^ 2 / (2 * τ)) *
              ∑ p' ∈ Finset.range (2 * m + 1),
                cexp (-2 * π * I * p * p' / (2 * m + 1)) *
                  (thetaPlus (p' : ℝ) ((m : ℝ) + 1 / 2) τ z +
                    thetaPlus (-p' : ℝ) ((m : ℝ) + 1 / 2) τ z)) /
            ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / (4 * τ)) *
              thetaPlus 0 (1 / 2) τ z)) =
        (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
          (cexp (π * I * ((m : ℝ) + 1 / 2 : ℂ) * z ^ 2 / (2 * τ)) /
            cexp (π * I * z ^ 2 / (4 * τ))) *
          (ModularForm.eta τ ^ 3 *
            ((∑ p' ∈ Finset.range (2 * m + 1),
                cexp (-2 * π * I * p * p' / (2 * m + 1)) *
                  (thetaPlus (p' : ℝ) ((m : ℝ) + 1 / 2) τ z +
                    thetaPlus (-p' : ℝ) ((m : ℝ) + 1 / 2) τ z)) /
              thetaPlus 0 (1 / 2) τ z)) := by
    field_simp [hrt, hexp0, hz]
  rw [hden_cancel, hratio]
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Upsilon1_def]
  push_cast
  ring

/-- **Lemma 8.3, part 2**: for $m \in \mathbb{N}$ and
$p \in \mathbb{Z}$,
$$\Upsilon^{(1)[m,p]\,\ast}(\tau + 1, z) = e^{\frac{\pi i}{2m+1} p^2 + \frac{\pi i}{4}}
\Upsilon^{(2)[m,p]\,\ast}(\tau, z).$$ -/
theorem lemma_8_3_part2 (m : ℕ) (p : ℤ) (τ z : ℂ) :
    Upsilon1 m p (τ + 1) z =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * Upsilon2 m p τ z := by
  rw [Upsilon1_def, eta_add_one_tau_cube, thetaPlus_half_symm_add_one_tau m p τ z,
    thetaPlus_zero_half_add_one_tau, Upsilon2_def,
    show cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) =
      cexp (π * I / 4) * cexp (π * I / (2 * m + 1) * p ^ 2) by
      rw [← Complex.exp_add]; congr 1; ring]
  ring

end Papers.arxiv_2210_02280
