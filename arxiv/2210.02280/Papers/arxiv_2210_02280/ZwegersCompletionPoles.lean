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

public import Papers.arxiv_2210_02280.ZwegersCompletionHolo
public import Papers.arxiv_2210_02280.ZwegersCompletionShifts

import Mathlib.Analysis.Complex.Exponential

/-!
# Antisymmetry, Lattice Shifts, and Pole Cancellation for `completionDiff` (Section 8.1)

This module establishes the symmetries, period-lattice quasi-periodicity, and $z_1 = 0$ pole
cancellation needed for the modular $S$-transformation of $\widetilde{\Phi}^{[m,0]\,\ast}$
(`\cite{W2022c}`, Lemma 2.1, cited in Section 8.1 of Minoru Wakimoto, *Mock theta functions and
indefinite modular forms II*, `arXiv:2210.02280v1`):

- `phiTildeAst_antisymm`, `completionDiff_antisymm`: antisymmetry under $z_1 \leftrightarrow z_2$.
- `completionDiff_add_one_fst`, `completionDiff_add_tau_fst`, `completionDiff_add_lattice`:
  periodicity under $z_1 \mapsto z_1 + 1$ and quasi-periodicity under $z_1 \mapsto z_1 + \tau$.
- `completionDiff_bddAbove_near_zero`: cancellation of the simple poles at $z_1 = 0$ between
  $\tau^{-1}\Phi_1^{(+)}(-1/\tau, z_1/\tau, z_2/\tau, 0)$ and $\Phi_1^{(+)}(\tau, z_1, z_2, 0)$,
  yielding local boundedness on a punctured neighborhood of $0$.

## Source correspondence

Corresponds to the pole-cancellation and periodicity steps of `\cite{W2022c}`, Lemma 2.1, cited
in `main.tex` (`arXiv:2210.02280v1`), Section 8.1, lines
4036--4091.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Antisymmetry and elliptic lattice shifts for `completionDiff` -/

/-- Antisymmetry of $\widetilde{\Phi}^{[m,0]\,\ast}$ in $(z_1, z_2)$ away from
$\mathbb{Z}\tau + \mathbb{Z}$:
$\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_2, z_1, 0) =
-\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
theorem phiTildeAst_antisymm {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiTildeAst m τ z2 z1 = -phiTildeAst m τ z1 z2 := by
  have h1 := phiTildeAst_neg_swap m τ z1 z2
  have h2 := phiTildeAst_neg hm hτ hz2 hz1
  rw [h1] at h2
  linear_combination h2

/-- Antisymmetry of `completionDiff` in $(z_1, z_2)$ away from
$\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem completionDiff_antisymm {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionDiff m τ z2 z1 = -completionDiff m τ z1 z2 := by
  have hτ₁ : 0 < (-1 / τ).im := inv_neg_im_pos hτ
  have hz1' : z1 / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ z1).mpr hz1
  have hz2' : z2 / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ z2).mpr hz2
  rw [completionDiff_def, completionDiff_def, phiTildeAst_antisymm hm hτ₁ hz1' hz2',
    phiTildeAst_antisymm hm hτ hz1 hz2]
  rw [show -2 * π * I * m * z2 * z1 / τ = -2 * π * I * m * z1 * z2 / τ by ring]
  ring

private lemma notMem_lattice_add_one {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    z + 1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun h ↦ by
  have h1 : (1 : ℂ) ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
    simpa [UpperHalfPlane.periodPair_ω₂] using (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₂_mem_lattice
  exact hz (by simpa using sub_mem h h1)

/-- $1$-periodicity of `completionDiff` in $z_1$ away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem completionDiff_add_one_fst {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionDiff m τ (z1 + 1) z2 = completionDiff m τ z1 z2 := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hτ₁ : 0 < (-1 / τ).im := inv_neg_im_pos hτ
  have hz1_plus' : (z1 + 1) / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ (z1 + 1)).mpr (notMem_lattice_add_one hτ hz1)
  have hz2' : z2 / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ z2).mpr hz2
  have hsh := phiTildeAst_add_tau_fst hm hτ₁ hz1_plus' hz2'
  rw [show (z1 + 1) / τ + -1 / τ = z1 / τ by field_simp [hτ0]; ring] at hsh
  have hS : cexp (-2 * π * I * m * (z1 + 1) * z2 / τ) *
        phiTildeAst m (-1 / τ) ((z1 + 1) / τ) (z2 / τ) =
      cexp (-2 * π * I * m * z1 * z2 / τ) * phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ) := by
    have hex : cexp (-2 * π * I * m * z1 * z2 / τ) * cexp (-2 * π * I * m * (z2 / τ)) =
        cexp (-2 * π * I * m * (z1 + 1) * z2 / τ) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsh, ← mul_assoc, hex]
  rw [completionDiff_def, completionDiff_def, mul_assoc, hS, ← mul_assoc,
    phiTildeAst_add_one_fst hm τ z1 z2]

/-- $\tau$-quasi-periodicity of `completionDiff` in $z_1$ away from
$\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem completionDiff_add_tau_fst {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionDiff m τ (z1 + τ) z2 = cexp (-2 * π * I * m * z2) * completionDiff m τ z1 z2 := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have h1 : (z1 + τ) / τ = z1 / τ + 1 := by field_simp [hτ0]
  have hex : cexp (-2 * π * I * m * (z1 + τ) * z2 / τ) =
      cexp (-2 * π * I * m * z2) * cexp (-2 * π * I * m * z1 * z2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
  rw [completionDiff_def, completionDiff_def, h1, phiTildeAst_add_one_fst hm (-1 / τ), hex,
    phiTildeAst_add_tau_fst hm hτ hz1 hz2]
  ring

private lemma completionDiff_add_int_fst {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (b : ℤ) :
    completionDiff m τ (z1 + b) z2 = completionDiff m τ z1 z2 := by
  have hmem : ∀ k : ℤ, z1 + k ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun k hk ↦ by
    have hkL : (k : ℂ) ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
      refine PeriodPair.mem_lattice.mpr ⟨0, k, ?_⟩
      simp [UpperHalfPlane.periodPair_ω₂]
    exact hz1 (by simpa using sub_mem hk hkL)
  induction b using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc,
      completionDiff_add_one_fst hm hτ (hmem (k : ℤ)) hz2, ih]
  | pred k ih =>
    have hstep := completionDiff_add_one_fst hm hτ (hmem (-(k : ℤ) - 1)) hz2
    push_cast at hstep ih ⊢
    rw [show z1 + (-(k : ℂ) - 1) + 1 = z1 + -(k : ℂ) by ring] at hstep
    rw [← hstep, ih]

/-- Lattice-shift quasi-periodicity of `completionDiff`: for $a, b \in \mathbb{Z}$ and
$z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
`completionDiff m τ (z1 + a * τ + b) z2 = cexp (-2π i m a z2) * completionDiff m τ z1 z2`. -/
theorem completionDiff_add_lattice {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (a b : ℤ) :
    completionDiff m τ (z1 + a * τ + b) z2 =
      cexp (-2 * π * I * m * a * z2) * completionDiff m τ z1 z2 := by
  have hmem : ∀ k : ℤ, z1 + k * τ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun k hk ↦ by
    have hkL : (k : ℂ) * τ ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
      refine PeriodPair.mem_lattice.mpr ⟨k, 0, ?_⟩
      simp [UpperHalfPlane.periodPair_ω₁]
    exact hz1 (by simpa using sub_mem hk hkL)
  rw [show z1 + (a : ℂ) * τ + (b : ℂ) = (z1 + a * τ) + b by ring,
    completionDiff_add_int_fst hm hτ (hmem a) hz2 b]
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep := completionDiff_add_tau_fst hm hτ (hmem (k : ℤ)) hz2
    push_cast at hstep ih ⊢
    rw [show z1 + ((k : ℂ) + 1) * τ = (z1 + k * τ) + τ by ring, hstep, ih, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  | pred k ih =>
    have hstep := completionDiff_add_tau_fst hm hτ (hmem (-(k : ℤ) - 1)) hz2
    push_cast at hstep ih ⊢
    rw [show z1 + (-(k : ℂ) - 1) * τ + τ = z1 + -(k : ℂ) * τ by ring] at hstep
    rw [ih] at hstep
    have hinv : cexp (-2 * π * I * m * (-(k : ℂ) - 1) * z2) =
        cexp (-(-2 * π * I * m * z2)) * cexp (-2 * π * I * m * (-(k : ℂ)) * z2) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hmul : completionDiff m τ (z1 + (-(k : ℂ) - 1) * τ) z2 =
        cexp (-(-2 * π * I * m * z2)) *
          (cexp (-2 * π * I * m * z2) *
            completionDiff m τ (z1 + (-(k : ℂ) - 1) * τ) z2) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hmul, ← hstep, ← mul_assoc, hinv]

/-! ### Pole cancellation and local boundedness near $z_1 = 0$ -/

private lemma norm_one_sub_exp_ge_half {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ‖x‖ / 2 ≤ ‖1 - cexp x‖ := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (hx.trans (by norm_num))
  have h2 : ‖x‖ ^ 2 ≤ (1 / 2) * ‖x‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have htri : ‖x‖ ≤ ‖1 - cexp x‖ + ‖cexp x - 1 - x‖ := by
    calc ‖x‖ = ‖-x‖ := (norm_neg x).symm
      _ = ‖(1 - cexp x) + (cexp x - 1 - x)‖ := by congr 1; ring
      _ ≤ ‖1 - cexp x‖ + ‖cexp x - 1 - x‖ := norm_add_le _ _
  linarith

private lemma norm_inv_one_sub_exp_add_inv_le {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 2) :
    ‖1 / (1 - cexp x) + 1 / x‖ ≤ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (hx.trans (by norm_num))
  have hden : ‖x‖ / 2 ≤ ‖1 - cexp x‖ := norm_one_sub_exp_ge_half hx
  have hne : 1 - cexp x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden
    exact (norm_pos_iff.mpr hx0).not_ge (by linarith)
  have heq : 1 / (1 - cexp x) + 1 / x = -(cexp x - 1 - x) / (x * (1 - cexp x)) := by
    field_simp [hne, hx0]; ring
  rw [heq, norm_div, norm_neg, norm_mul]
  have hpos : 0 < ‖x‖ * (‖x‖ / 2) := mul_pos (norm_pos_iff.mpr hx0) (by positivity)
  calc
    ‖cexp x - 1 - x‖ / (‖x‖ * ‖1 - cexp x‖)
      ≤ ‖x‖ ^ 2 / (‖x‖ * (‖x‖ / 2)) :=
        div_le_div₀ (sq_nonneg _) h1 hpos (mul_le_mul_of_nonneg_left hden (norm_nonneg _))
    _ = 2 := by
        have hxn : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx0).ne'
        field_simp [hxn]

private lemma local_bounded_pole_cancel (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z2 : ℂ) :
    ∃ C r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball (0 : ℂ) r \ {0},
      ‖τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) / (1 - cexp (2 * π * I * w / τ)) -
          1 / (1 - cexp (2 * π * I * w))‖ ≤ C := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hτnorm : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have h2pi : 0 < 2 * π := by positivity
  let r : ℝ :=
    min (1 / (4 * π)) (min (‖τ‖ / (4 * π)) (‖τ‖ / (4 * π * ((m : ℝ) + 1) * (‖z2‖ + 1))))
  have hr : 0 < r := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let C : ℝ := ‖τ⁻¹‖ * (4 * (m : ℝ) * ‖z2‖ + 2) + 2
  refine ⟨C, r, hr, fun w ⟨hw_ball, hw0⟩ ↦ ?_⟩
  have hw0' : w ≠ 0 := hw0
  have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hw_ball
  let a : ℂ := 2 * π * I * w / τ
  let b : ℂ := 2 * π * I * w
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hw0') hτ0
  have hb0 : b ≠ 0 := by
    dsimp [b]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hw0'
  have hnorm_b : ‖b‖ = 2 * π * ‖w‖ := by
    dsimp [b]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hb_le : ‖b‖ ≤ 1 / 2 := by
    rw [hnorm_b]
    have hwr : ‖w‖ ≤ 1 / (4 * π) := hw_lt.le.trans (min_le_left _ _)
    calc 2 * π * ‖w‖ ≤ 2 * π * (1 / (4 * π)) := by gcongr
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
  have hnorm_a : ‖a‖ = 2 * π * ‖w‖ / ‖τ‖ := by
    dsimp [a]; rw [norm_div, ← hnorm_b]
  have ha_le : ‖a‖ ≤ 1 / 2 := by
    rw [hnorm_a]
    have hwr : ‖w‖ ≤ ‖τ‖ / (4 * π) := hw_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [div_le_iff₀ hτnorm]
    calc 2 * π * ‖w‖ ≤ 2 * π * (‖τ‖ / (4 * π)) := by gcongr
      _ = 1 / 2 * ‖τ‖ := by field_simp [Real.pi_ne_zero]; ring
  let e : ℂ := -2 * π * I * m * w * z2 / τ
  have hnorm_e : ‖e‖ = (m : ℝ) * ‖z2‖ * ‖a‖ := by
    dsimp [e, a]
    rw [show -2 * π * I * (m : ℂ) * w * z2 / τ =
        -((m : ℂ) * z2) * (2 * π * I * w / τ) by ring,
      norm_mul, norm_neg, norm_mul, Complex.norm_natCast]
  have he_le : ‖e‖ ≤ 1 := by
    rw [hnorm_e, hnorm_a]
    have hwr : ‖w‖ ≤ ‖τ‖ / (4 * π * ((m : ℝ) + 1) * (‖z2‖ + 1)) :=
      hw_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hz1 : ‖z2‖ ≤ ‖z2‖ + 1 := by linarith
    calc
      (m : ℝ) * ‖z2‖ * (2 * π * ‖w‖ / ‖τ‖)
        ≤ ((m : ℝ) + 1) * (‖z2‖ + 1) * (2 * π * ‖w‖ / ‖τ‖) := by gcongr
      _ ≤ ((m : ℝ) + 1) * (‖z2‖ + 1) *
            (2 * π * (‖τ‖ / (4 * π * ((m : ℝ) + 1) * (‖z2‖ + 1))) / ‖τ‖) := by gcongr
      _ = 1 / 2 := by
          have hmpos : (m : ℝ) + 1 ≠ 0 := by positivity
          have hzpos : ‖z2‖ + 1 ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, hτnorm.ne', hmpos, hzpos]
          ring
      _ ≤ 1 := by norm_num
  have hden_a : ‖a‖ / 2 ≤ ‖1 - cexp a‖ := norm_one_sub_exp_ge_half ha_le
  have hcexp_e : ‖cexp e - 1‖ ≤ 2 * (m : ℝ) * ‖z2‖ * ‖a‖ := by
    calc ‖cexp e - 1‖ ≤ 2 * ‖e‖ := Complex.norm_exp_sub_one_le he_le
      _ = 2 * (m : ℝ) * ‖z2‖ * ‖a‖ := by rw [hnorm_e]; ring
  have hterm1 : ‖(cexp e - 1) / (1 - cexp a)‖ ≤ 4 * (m : ℝ) * ‖z2‖ := by
    rw [norm_div]
    calc
      ‖cexp e - 1‖ / ‖1 - cexp a‖
        ≤ (2 * (m : ℝ) * ‖z2‖ * ‖a‖) / (‖a‖ / 2) :=
          div_le_div₀ (by positivity) hcexp_e (by positivity [norm_pos_iff.mpr ha0]) hden_a
      _ = 4 * (m : ℝ) * ‖z2‖ := by
          have han : ‖a‖ ≠ 0 := (norm_pos_iff.mpr ha0).ne'
          field_simp [han]
          ring
  have hterm2 := norm_inv_one_sub_exp_add_inv_le ha0 ha_le
  have hterm3 := norm_inv_one_sub_exp_add_inv_le hb0 hb_le
  have hid : τ⁻¹ * cexp e / (1 - cexp a) - 1 / (1 - cexp b) =
      τ⁻¹ * ((cexp e - 1) / (1 - cexp a)) +
        (τ⁻¹ * (1 / (1 - cexp a) + 1 / a) - (1 / (1 - cexp b) + 1 / b)) := by
    have hpole : τ⁻¹ * (1 / a) = 1 / b := by
      dsimp [a, b]; field_simp [hτ0, hb0]
    linear_combination -hpole
  calc
    ‖τ⁻¹ * cexp e / (1 - cexp a) - 1 / (1 - cexp b)‖
      = ‖τ⁻¹ * ((cexp e - 1) / (1 - cexp a)) +
          (τ⁻¹ * (1 / (1 - cexp a) + 1 / a) - (1 / (1 - cexp b) + 1 / b))‖ := by rw [hid]
    _ ≤ ‖τ⁻¹ * ((cexp e - 1) / (1 - cexp a))‖ +
          ‖τ⁻¹ * (1 / (1 - cexp a) + 1 / a) - (1 / (1 - cexp b) + 1 / b)‖ := norm_add_le _ _
    _ ≤ ‖τ⁻¹‖ * ‖(cexp e - 1) / (1 - cexp a)‖ +
          (‖τ⁻¹‖ * ‖1 / (1 - cexp a) + 1 / a‖ + ‖1 / (1 - cexp b) + 1 / b‖) := by
          rw [norm_mul]; gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul])
    _ ≤ ‖τ⁻¹‖ * (4 * (m : ℝ) * ‖z2‖) + (‖τ⁻¹‖ * 2 + 2) := by gcongr
    _ = C := by dsimp [C]; ring

private lemma phi1_nonZero_bddNear_zero {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : 0 < s.im)
    (v : ℂ) :
    ∃ C r : ℝ, 0 < r ∧ ∀ u ∈ Metric.ball (0 : ℂ) r,
      ‖∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n‖ ≤ C := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let N : ℕ := Nat.ceil (2 / s.im)
  let S : Finset ℤ := Finset.Icc (-N : ℤ) N
  let S0 : Finset ℤ := S.erase 0
  let fFin : ℂ → ℂ := fun u ↦ ∑ n ∈ S0, phi1Term 1 m 0 s u v 0 n
  let fTail : ℂ → ℂ := fun u ↦ ∑' n : ℤ, if n ∈ S then 0 else phi1Term 1 m 0 s u v 0 n
  have hden0 : ∀ n ∈ S0, 1 - cexp (2 * π * I * ((n : ℂ) * s + 0)) ≠ 0 := by
    intro n hn h0
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hexp : cexp (2 * π * I * ((n : ℂ) * s + 0)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖cexp (2 * π * I * ((n : ℂ) * s + 0))‖ = 1 := by rw [hexp, norm_one]
    have him : (2 * π * I * ((n : ℂ) * s + 0)).re = -2 * π * (n : ℝ) * s.im := by
      rw [add_zero, show 2 * π * I * ((n : ℂ) * s) = (((2 * π * (n : ℝ) : ℝ) : ℂ) * s) * I by
        push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
      ring
    rw [Complex.norm_exp, him, Real.exp_eq_one_iff] at hnorm
    have hnR : (n : ℝ) = 0 := by
      have hpos : 0 < 2 * π * s.im := by positivity [Real.pi_pos]
      have hmul : (n : ℝ) * (2 * π * s.im) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
    exact hn0 (by exact_mod_cast hnR)
  have hcont : ContinuousAt fFin 0 := by
    refine (DifferentiableAt.fun_sum (𝕜 := ℂ) fun n hn ↦ ?_).continuousAt
    have hne := hden0 n hn
    change DifferentiableAt ℂ (fun u ↦ phi1Term 1 m 0 s u v 0 n) 0
    simp_rw [phi1Term_def]
    fun_prop (disch := exact hne)
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let a₀ : ℝ := 2 * π * m * s.im
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  let C_lin : ℝ := 2 * π * m * (1 + |v.im|)
  have hbound : Summable fun n : ℤ ↦ (2 : ℝ) * Real.exp (-a₀ * (n : ℝ) ^ 2 + C_lin * |(n : ℝ)|) :=
    (summable_exp_neg_quad_abs ha₀ C_lin).mul_left 2
  let C_tail : ℝ := ∑' n : ℤ, (2 : ℝ) * Real.exp (-a₀ * (n : ℝ) ^ 2 + C_lin * |(n : ℝ)|)
  let r : ℝ := min r₁ 1
  have hr : 0 < r := lt_min hr₁ zero_lt_one
  refine ⟨‖fFin 0‖ + 1 + C_tail, r, hr, fun u hu ↦ ?_⟩
  have hu_r1 : dist u 0 < r₁ := (Metric.mem_ball.mp hu).trans_le (min_le_left _ _)
  have hu_1 : ‖u‖ < 1 := by
    simpa [Metric.mem_ball, Complex.dist_eq] using
      (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
  have hu_im : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans hu_1.le
  have hfin_le : ‖fFin u‖ ≤ ‖fFin 0‖ + 1 := by
    have hd : ‖fFin u - fFin 0‖ < 1 := by simpa [Complex.dist_eq] using hr₁_bd hu_r1
    have htri := norm_add_le (fFin u - fFin 0) (fFin 0)
    rw [sub_add_cancel] at htri
    linarith
  have hN_ge : (|u.im| + 1) / s.im ≤ N := by
    calc (|u.im| + 1) / s.im ≤ 2 / s.im := by gcongr; linarith
      _ ≤ N := Nat.le_ceil _
  have htail_le : ∀ n : ℤ,
      ‖if n ∈ S then (0 : ℂ) else phi1Term 1 m 0 s u v 0 n‖ ≤
        2 * Real.exp (-a₀ * (n : ℝ) ^ 2 + C_lin * |(n : ℝ)|) := fun n ↦ by
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte, norm_zero]; positivity
    · simp only [hn, ↓reduceIte]
      have hlt : N < n.natAbs := by
        simp only [S, Finset.mem_Icc, not_and, not_le] at hn; omega
      have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h1 : (|u.im| + 1) < |(n : ℝ)| * s.im := by
        have hltR : (|u.im| + 1) / s.im < (n.natAbs : ℝ) := hN_ge.trans_lt (by exact_mod_cast hlt)
        rw [← hnat]; exact (div_lt_iff₀ hs).mp hltR
      have h2 : |(n : ℝ)| * s.im - |u.im| ≤ |(n : ℝ) * s.im + u.im| := by
        have htri := abs_sub_abs_le_abs_add ((n : ℝ) * s.im) u.im
        rwa [abs_mul, abs_of_pos hs] at htri
      have hden := norm_one_sub_cexp_ge_half n (by linarith)
      rw [phi1Term_def, norm_div]
      have hnum := phi1Term_num_norm (norm_one : ‖(1 : ℂ)‖ = 1) m 0 s u v 0 n
      have hnum' : ‖cexp (2 * π * I * (m : ℂ) * 0) * (1 : ℂ) ^ n *
          cexp (2 * π * I * (s * ((m : ℂ) * n ^ 2 + 0 * n) + m * n * (u + v) + 0 * u))‖ =
          Real.exp (-2 * π * m * s.im * (n : ℝ) ^ 2 + -2 * π * (m * (u.im + v.im)) * n) := by
        simpa [Complex.zero_im] using hnum
      have hnum_le : ‖cexp (2 * π * I * (m : ℂ) * 0) * (1 : ℂ) ^ n *
          cexp (2 * π * I * (s * ((m : ℂ) * n ^ 2 + 0 * n) + m * n * (u + v) + 0 * u))‖ ≤
          Real.exp (-a₀ * (n : ℝ) ^ 2 + C_lin * |(n : ℝ)|) := by
        rw [hnum', Real.exp_le_exp]
        have hlin : -2 * π * ((m : ℝ) * (u.im + v.im)) * (n : ℝ) ≤ C_lin * |(n : ℝ)| := by
          calc -2 * π * ((m : ℝ) * (u.im + v.im)) * (n : ℝ)
              ≤ |-2 * π * ((m : ℝ) * (u.im + v.im)) * (n : ℝ)| := le_abs_self _
            _ = (2 * π * m * |u.im + v.im|) * |(n : ℝ)| := by
                rw [show -2 * π * ((m : ℝ) * (u.im + v.im)) * (n : ℝ) =
                  -((2 * π * m) * (u.im + v.im) * (n : ℝ)) by ring,
                  abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
            _ ≤ (2 * π * m * (|u.im| + |v.im|)) * |(n : ℝ)| := by
                gcongr; exact abs_add_le _ _
            _ ≤ C_lin * |(n : ℝ)| := by dsimp [C_lin]; gcongr
        dsimp [a₀]; linarith
      calc
        ‖cexp (2 * π * I * (m : ℂ) * 0) * (1 : ℂ) ^ n *
            cexp (2 * π * I * (s * ((m : ℂ) * n ^ 2 + 0 * n) + m * n * (u + v) + 0 * u))‖ /
            ‖1 - cexp (2 * π * I * (n * s + u))‖
          ≤ Real.exp (-a₀ * (n : ℝ) ^ 2 + C_lin * |(n : ℝ)|) / (1 / 2) :=
            div_le_div₀ (Real.exp_pos _).le hnum_le (by norm_num) hden
        _ = 2 * Real.exp (-a₀ * (n : ℝ) ^ 2 + C_lin * |(n : ℝ)|) := by ring
  have hs_all := summable_phi1Term (norm_one : ‖(1 : ℂ)‖ = 1) hm_pos 0 hs u v 0
  have hs_fin : Summable fun n : ℤ ↦ if n ∈ S0 then phi1Term 1 m 0 s u v 0 n else 0 :=
    summable_of_ne_finset_zero (s := S0) fun n hn ↦ by simp only [hn, ↓reduceIte]
  have hs_nz : Summable fun n : ℤ ↦ if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n := by
    have heq : (fun n : ℤ ↦ if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n) =
        fun n ↦ phi1Term 1 m 0 s u v 0 n - if n = 0 then phi1Term 1 m 0 s u v 0 0 else 0 := by
      ext n; split_ifs with h0 <;> simp [h0]
    rw [heq]
    exact hs_all.sub (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn])
  have hsplit_eq : (fun n : ℤ ↦ if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n) =
      fun n ↦ (if n ∈ S0 then phi1Term 1 m 0 s u v 0 n else 0) +
        (if n ∈ S then 0 else phi1Term 1 m 0 s u v 0 n) := by
    ext n
    by_cases h0 : n = 0
    · subst h0
      have hn0 : (0 : ℤ) ∉ S0 := by simp [S0]
      have hnS : (0 : ℤ) ∈ S := by simp [S]
      simp [hn0, hnS]
    · by_cases hnS : n ∈ S
      · have hnS0 : n ∈ S0 := Finset.mem_erase.mpr ⟨h0, hnS⟩
        simp [h0, hnS, hnS0]
      · have hnS0 : n ∉ S0 := fun h ↦ hnS (Finset.mem_erase.mp h).2
        simp [h0, hnS, hnS0]
  have hs_tail : Summable fun n : ℤ ↦ if n ∈ S then (0 : ℂ) else phi1Term 1 m 0 s u v 0 n := by
    have heq : (fun n : ℤ ↦ if n ∈ S then (0 : ℂ) else phi1Term 1 m 0 s u v 0 n) =
        fun n ↦ (if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n) -
          (if n ∈ S0 then phi1Term 1 m 0 s u v 0 n else 0) := by
      ext n; have hn := congrFun hsplit_eq n; rw [hn]; ring
    rw [heq]
    exact hs_nz.sub hs_fin
  have hsum_fin : (∑' n : ℤ, if n ∈ S0 then phi1Term 1 m 0 s u v 0 n else 0) = fFin u := by
    rw [tsum_eq_sum (s := S0) fun n hn ↦ by simp [hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  have htail_norm : ‖fTail u‖ ≤ C_tail := by
    refine (norm_tsum_le_tsum_norm hs_tail.norm).trans ?_
    exact Summable.tsum_le_tsum htail_le hs_tail.norm hbound
  rw [hsplit_eq, hs_fin.tsum_add hs_tail, hsum_fin]
  calc ‖fFin u + fTail u‖ ≤ ‖fFin u‖ + ‖fTail u‖ := norm_add_le _ _
    _ ≤ (‖fFin 0‖ + 1) + C_tail := add_le_add hfin_le htail_norm
    _ = ‖fFin 0‖ + 1 + C_tail := by ring

private lemma phi1_eq_zero_add_nonZero {m : ℝ} (hm : 0 < m) {s : ℂ} (hs_im : 0 < s.im)
    (u v : ℂ) :
    phi1 1 m 0 s u v 0 =
      1 / (1 - cexp (2 * π * I * u)) +
        ∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n := by
  have hs := summable_phi1Term (norm_one : ‖(1 : ℂ)‖ = 1) hm 0 hs_im u v 0
  have h0 : (∑' n : ℤ, if n = 0 then phi1Term 1 m 0 s u v 0 n else 0) =
      1 / (1 - cexp (2 * π * I * u)) := by
    rw [tsum_ite_eq, phi1Term_def]
    simp
  have hs0 : Summable fun n : ℤ ↦ if n = 0 then phi1Term 1 m 0 s u v 0 n else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn]
  have hs1 : Summable fun n : ℤ ↦ if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n := by
    have heq : (fun n : ℤ ↦ if n = 0 then 0 else phi1Term 1 m 0 s u v 0 n) =
        fun n ↦ phi1Term 1 m 0 s u v 0 n -
          if n = 0 then phi1Term 1 m 0 s u v 0 n else 0 := by
      ext n; split_ifs <;> simp
    rw [heq]; exact hs.sub hs0
  rw [phi1_def, ← h0, ← hs0.tsum_add hs1]
  congr 1; ext n; split_ifs <;> simp

/-- Local boundedness of $z_1 \mapsto \mathrm{completionDiff}(m, \tau, z_1, z_2)$ on a punctured
disk around $z_1 = 0$ (for $m \in \mathbb{N}_+$, $\mathrm{Im}\,\tau > 0$,
$z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$). -/
theorem completionDiff_bddAbove_near_zero {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z2 : ℂ} (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ min τ.im 1 / 2 ∧ 0 ≤ C ∧
      ∀ w ∈ Metric.ball (0 : ℂ) δ \ {0}, ‖completionDiff m τ w z2‖ ≤ C := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hτnorm : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have hτ₁ : 0 < (-1 / τ).im := inv_neg_im_pos hτ
  have hz2' : z2 / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ z2).mpr hz2
  have hneg_z2 : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have hneg_z2' : -(z2 / τ) ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    fun h ↦ hz2' (by simpa using neg_mem h)
  obtain ⟨C₁, r₁, hr₁, h₁⟩ := local_bounded_pole_cancel m hτ z2
  obtain ⟨C₂, r₂, hr₂, h₂⟩ := phi1_nonZero_bddNear_zero hm hτ₁ (z2 / τ)
  obtain ⟨C₃, r₃, hr₃, h₃⟩ := phi1_nonZero_bddNear_zero hm hτ z2
  let E : ℂ → ℂ := fun w ↦ τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ)
  have hE_cont : ContinuousAt E 0 := by dsimp [E]; fun_prop
  obtain ⟨rE, hrE, hrE_bd⟩ := Metric.continuousAt_iff.mp hE_cont 1 zero_lt_one
  let rem : ℂ → ℂ := fun w ↦
    E w * phi1 1 m 0 (-1 / τ) (-(z2 / τ)) (-(w / τ)) 0 -
      phi1 1 m 0 τ (-z2) (-w) 0 + (S_phiAdd m τ w z2 - phiAdd m τ w z2)
  have hrem_diff : DifferentiableAt ℂ rem 0 := by
    have hg1 : DifferentiableAt ℂ (fun w : ℂ ↦ -(w / τ)) 0 :=
      (differentiable_id.div_const τ).neg 0
    have h1_eq : (fun w ↦ phi1 1 m 0 (-1 / τ) (-(z2 / τ)) (-(w / τ)) 0) =
        (fun u ↦ phi1 1 m 0 (-1 / τ) (-(z2 / τ)) u 0) ∘ (fun w : ℂ ↦ -(w / τ)) := rfl
    have h1 : DifferentiableAt ℂ (fun w ↦ phi1 1 m 0 (-1 / τ) (-(z2 / τ)) (-(w / τ)) 0) 0 := by
      rw [h1_eq]
      exact (differentiableAt_phi1_z2 (norm_one : ‖(1 : ℂ)‖ = 1) hm_pos 0 hτ₁ hneg_z2'
        (-(0 / τ)) 0).comp 0 hg1
    have h2_eq : (fun w ↦ phi1 1 m 0 τ (-z2) (-w) 0) =
        (fun u ↦ phi1 1 m 0 τ (-z2) u 0) ∘ (fun w : ℂ ↦ -w) := rfl
    have h2 : DifferentiableAt ℂ (fun w ↦ phi1 1 m 0 τ (-z2) (-w) 0) 0 := by
      rw [h2_eq]
      exact (differentiableAt_phi1_z2 (norm_one : ‖(1 : ℂ)‖ = 1) hm_pos 0 hτ hneg_z2
        (-0) 0).comp 0 (differentiable_neg 0)
    have h3 : DifferentiableAt ℂ (fun w ↦ S_phiAdd m τ w z2 - phiAdd m τ w z2) 0 :=
      differentiable_S_phiAdd_sub_phiAdd hm hτ z2 0
    have hE_diff : DifferentiableAt ℂ E 0 := by dsimp [E]; fun_prop
    exact ((hE_diff.mul h1).sub h2).add h3
  obtain ⟨r₄, hr₄, hr₄_bd⟩ := Metric.continuousAt_iff.mp hrem_diff.continuousAt 1 zero_lt_one
  let δ : ℝ := min (min τ.im 1 / 2) (min r₁ (min (r₂ * ‖τ‖) (min rE (min r₃ r₄))))
  have hδ : 0 < δ :=
    lt_min (by positivity) (lt_min hr₁ (lt_min (mul_pos hr₂ hτnorm) (lt_min hrE (lt_min hr₃ hr₄))))
  have hδ_half : δ ≤ min τ.im 1 / 2 := min_le_left _ _
  let CE : ℝ := ‖E 0‖ + 1
  let Crem : ℝ := ‖rem 0‖ + 1
  let C : ℝ := max 0 (C₁ + CE * max 0 C₂ + max 0 C₃ + Crem)
  refine ⟨δ, C, hδ, hδ_half, le_max_left _ _, fun w hw ↦ ?_⟩
  have hw_ball : dist w 0 < δ := Metric.mem_ball.mp hw.1
  have hw_r1 : w ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
    ⟨Metric.mem_ball.mpr (hw_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))), hw.2⟩
  have hw_r2 : w / τ ∈ Metric.ball (0 : ℂ) r₂ := by
    have hw_lt : ‖w‖ < r₂ * ‖τ‖ := by
      simpa [Complex.dist_eq] using
        hw_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Metric.mem_ball, Complex.dist_eq, sub_zero, norm_div]
    exact (div_lt_iff₀ hτnorm).mpr hw_lt
  have hw_rE : dist w 0 < rE :=
    hw_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hw_r3 : w ∈ Metric.ball (0 : ℂ) r₃ :=
    Metric.mem_ball.mpr (hw_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hw_r4 : dist w 0 < r₄ :=
    hw_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hE_le : ‖E w‖ ≤ CE := by
    have htri := norm_add_le (E w - E 0) (E 0)
    rw [sub_add_cancel] at htri
    have hd : ‖E w - E 0‖ < 1 := by simpa [Complex.dist_eq] using hrE_bd hw_rE
    dsimp [CE]; linarith
  have hrem_le : ‖rem w‖ ≤ Crem := by
    have htri := norm_add_le (rem w - rem 0) (rem 0)
    rw [sub_add_cancel] at htri
    have hd : ‖rem w - rem 0‖ < 1 := by simpa [Complex.dist_eq] using hr₄_bd hw_r4
    dsimp [Crem]; linarith
  have hpole := h₁ w hw_r1
  have hnz1 := h₂ (w / τ) hw_r2
  have hnz2 := h₃ w hw_r3
  have heq : completionDiff m τ w z2 =
      (τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) / (1 - cexp (2 * π * I * w / τ)) -
          1 / (1 - cexp (2 * π * I * w))) +
        E w * (∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 n) -
        (∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 τ w z2 0 n) + rem w := by
    rw [completionDiff_def, phiTildeAst_def, phiTildeAst_def, phiAst_def, phiAst_def, phi2_def,
      phi2_def, phi1_eq_zero_add_nonZero hm_pos hτ₁ (w / τ) (z2 / τ),
      phi1_eq_zero_add_nonZero hm_pos hτ w z2]
    dsimp [E, rem]
    rw [S_phiAdd_def, show 2 * π * I * (w / τ) = 2 * π * I * w / τ by ring]
    ring
  rw [heq]
  have hp1 : ‖E w * ∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 n‖ ≤
      CE * max 0 C₂ := by
    rw [norm_mul]
    exact mul_le_mul hE_le (hnz1.trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
  have hp2 : ‖∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 τ w z2 0 n‖ ≤ max 0 C₃ :=
    hnz2.trans (le_max_right _ _)
  calc
    ‖(τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) / (1 - cexp (2 * π * I * w / τ)) -
          1 / (1 - cexp (2 * π * I * w))) +
        E w * (∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 n) -
        (∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 τ w z2 0 n) + rem w‖
      ≤ ‖(τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) / (1 - cexp (2 * π * I * w / τ)) -
            1 / (1 - cexp (2 * π * I * w))) +
          E w * (∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 n) -
          (∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 τ w z2 0 n)‖ + ‖rem w‖ :=
          norm_add_le _ _
    _ ≤ (‖(τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) / (1 - cexp (2 * π * I * w / τ)) -
              1 / (1 - cexp (2 * π * I * w))) +
            E w * (∑' n : ℤ, if n = 0 then 0 else
              phi1Term 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 n)‖ +
          ‖∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 τ w z2 0 n‖) + ‖rem w‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ ((‖τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) / (1 - cexp (2 * π * I * w / τ)) -
              1 / (1 - cexp (2 * π * I * w))‖ +
            ‖E w * (∑' n : ℤ, if n = 0 then 0 else
              phi1Term 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 n)‖) +
          ‖∑' n : ℤ, if n = 0 then 0 else phi1Term 1 m 0 τ w z2 0 n‖) + ‖rem w‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ C₁ + CE * max 0 C₂ + max 0 C₃ + Crem := by gcongr
    _ ≤ C := le_max_right _ _

end Papers.arxiv_2210_02280
