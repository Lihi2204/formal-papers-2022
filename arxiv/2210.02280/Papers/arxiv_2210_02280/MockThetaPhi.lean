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

public import Papers.arxiv_2210_02280.ThetaDerivative

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Appell--Lerch Mock Theta Series $\Phi_1$, $\Phi_2$, and $\Phi^{\ast}$

This module defines Wakimoto's two-variable Appell--Lerch mock theta series $\Phi_1$, $\Phi_2$,
and their symmetrization $\Phi^{(\varepsilon)[m,s]\,\ast} = \Phi_1 + \Phi_2$ for Minoru Wakimoto,
*Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v2`).

We establish absolute convergence on $\mathbb{H} \times \mathbb{C}^3$ (for $\|\varepsilon\| = 1$
and $m > 0$), characterize denominator zeros on the period lattice $\mathbb{Z}\tau + \mathbb{Z}$,
and prove holomorphy in both arguments and under arbitrary holomorphic substitutions away from
$\mathbb{Z}\tau + \mathbb{Z}$.

## Main declarations

- `phi1Term`, `phi1`, `phi2`, `phiAst`: the Appell--Lerch series $\Phi_1$, $\Phi_2$, $\Phi^{\ast}$.
- `phi1_shift_t`, `phiAst_shift_t`, `phiAst_neg_swap`: $t$-scaling and $(z_1, z_2)$ symmetry.
- `one_sub_cexp_ne_zero_of_notMem_lattice`: nonvanishing of denominators off
  $\mathbb{Z}\tau + \mathbb{Z}$.
- `summable_norm_phi1Term`, `summable_phi1Term`, `summable_phi2Term`: absolute convergence.
- `differentiableAt_phi1_comp`, `differentiableAt_phi1_z1`, `differentiableAt_phi1_z2`,
  `differentiableAt_phiAst_z1`: holomorphy away from $\mathbb{Z}\tau + \mathbb{Z}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`):
- Section 1, equation (1.1): `phiAst`.

## Formalization Notes

None in this module; see `MockThetaShifts` and `Errata` for Lemma 2.3.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Definitions and basic shift symmetries -/

/-- The `n`-th summand of Wakimoto's Appell--Lerch series
$\Phi_1^{(\varepsilon)[m,s]}(\tau, z_1, z_2, t)$. -/
noncomputable def phi1Term (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) (n : ℤ) : ℂ :=
  cexp (2 * π * I * m * t) * eps ^ n *
    cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) + m * n * (z1 + z2) + s * z1)) /
    (1 - cexp (2 * π * I * (n * τ + z1)))

theorem phi1Term_def (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) (n : ℤ) :
    phi1Term eps m s τ z1 z2 t n =
      cexp (2 * π * I * m * t) * eps ^ n *
        cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) + m * n * (z1 + z2) + s * z1)) /
        (1 - cexp (2 * π * I * (n * τ + z1))) := by rfl

/-- Wakimoto's Appell--Lerch series $\Phi_1^{(\varepsilon)[m,s]}(\tau, z_1, z_2, t)$. -/
noncomputable def phi1 (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) : ℂ :=
  ∑' n : ℤ, phi1Term eps m s τ z1 z2 t n

theorem phi1_def (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) :
    phi1 eps m s τ z1 z2 t = ∑' n : ℤ, phi1Term eps m s τ z1 z2 t n := by rfl

/-- The companion series $\Phi_2^{(\varepsilon)[m,s]}(\tau, z_1, z_2, t) :=
\Phi_1^{(\varepsilon)[m,s]}(\tau, -z_2, -z_1, t)$. -/
noncomputable def phi2 (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) : ℂ :=
  phi1 eps m s τ (-z2) (-z1) t

theorem phi2_def (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) :
    phi2 eps m s τ z1 z2 t = phi1 eps m s τ (-z2) (-z1) t := by rfl

/-- The symmetrized Appell--Lerch series
$\Phi^{(\varepsilon)[m,s]\,\ast} = \Phi_1^{(\varepsilon)[m,s]} + \Phi_2^{(\varepsilon)[m,s]}$. -/
noncomputable def phiAst (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) : ℂ :=
  phi1 eps m s τ z1 z2 t + phi2 eps m s τ z1 z2 t

theorem phiAst_def (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) :
    phiAst eps m s τ z1 z2 t = phi1 eps m s τ z1 z2 t + phi2 eps m s τ z1 z2 t := by rfl

theorem phi1_shift_t (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) :
    phi1 eps m s τ z1 z2 t = cexp (2 * π * I * m * t) * phi1 eps m s τ z1 z2 0 := by
  rw [phi1_def, phi1_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [phi1Term_def, mul_zero, Complex.exp_zero, one_mul]
  ring

theorem phiAst_shift_t (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) :
    phiAst eps m s τ z1 z2 t = cexp (2 * π * I * m * t) * phiAst eps m s τ z1 z2 0 := by
  rw [phiAst_def, phiAst_def, phi2_def, phi2_def, phi1_shift_t eps m s τ z1 z2 t,
    phi1_shift_t eps m s τ (-z2) (-z1) t, mul_add]

theorem phiAst_neg_swap (eps : ℂ) (m s : ℝ) (τ z1 z2 t : ℂ) :
    phiAst eps m s τ (-z2) (-z1) t = phiAst eps m s τ z1 z2 t := by
  rw [phiAst_def, phi2_def, neg_neg, neg_neg, ← phi2_def, add_comm, ← phiAst_def]

/-- The Appell denominator $1 - e^{2\pi i (n \tau + z)}$ is nonzero for all $n \in \mathbb{Z}$
whenever $z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem one_sub_cexp_ne_zero_of_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (n : ℤ) :
    1 - cexp (2 * π * I * (n * τ + z)) ≠ 0 := by
  intro h0
  have hexp : cexp (2 * π * I * (n * τ + z)) = cexp 0 := by
    rw [Complex.exp_zero]; exact (sub_eq_zero.mp h0).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hpi : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hlin : n * τ + z = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hk
  refine hz (PeriodPair.mem_lattice.mpr ⟨-n, k, ?_⟩)
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, Int.cast_neg, mul_one]
  linear_combination -hlin

/-! ### Absolute convergence and regularity away from $\mathbb{Z}\tau + \mathbb{Z}$ -/

theorem summable_exp_neg_quad_lin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2 + b * n) := by
  have hr : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ ↦
      Real.exp (b ^ 2 / (2 * a)) * (Real.exp (-(a / 2))) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  have hbound : Summable fun n : ℤ ↦
      Real.exp (b ^ 2 / (2 * a)) * (Real.exp (-(a / 2))) ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom.congr fun n ↦ by simp, hgeom.congr fun n ↦ by simp⟩
  refine hbound.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hle : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hnat]
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | hpos
    · have hn0 : n = 0 := Int.natAbs_eq_zero.mp h0; simp [hn0]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← hnat]; exact_mod_cast hpos
      nlinarith [sq_abs (n : ℝ)]
  have hsq : 0 ≤ a / 2 * ((n : ℝ) - b / a) ^ 2 := by positivity
  have hdiff : (b ^ 2 / (2 * a) + -(a / 2) * (n.natAbs : ℝ)) - (-a * (n : ℝ) ^ 2 + b * n) =
      (a / 2) * ((n : ℝ) ^ 2 - n.natAbs) + (a / 2) * ((n : ℝ) - b / a) ^ 2 := by
    field_simp [ha.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ a / 2) (sub_nonneg.mpr hle)]

theorem summable_exp_neg_quad_abs {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by
  have hs1 := summable_exp_neg_quad_lin ha C
  have hs2 := summable_exp_neg_quad_lin ha (-C)
  refine (hs1.add hs2).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  change _ ≤ Real.exp (-a * (n : ℝ) ^ 2 + C * n) + Real.exp (-a * (n : ℝ) ^ 2 + -C * n)
  rcases le_or_gt 0 (n : ℝ) with hn | hn
  · rw [abs_of_nonneg hn]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg hn, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem norm_one_sub_cexp_ge_half {τ w : ℂ} (n : ℤ) (hw : 1 ≤ |n * τ.im + w.im|) :
    (1 / 2 : ℝ) ≤ ‖1 - cexp (2 * π * I * (n * τ + w))‖ := by
  have him : (2 * π * I * ((n : ℂ) * τ + w)).re = -2 * π * (n * τ.im + w.im) := by
    rw [show 2 * π * I * ((n : ℂ) * τ + w) =
        (((2 * π : ℝ) : ℂ) * ((n : ℂ) * τ + w)) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    ring
  have hnorm : ‖cexp (2 * π * I * ((n : ℂ) * τ + w))‖ =
      Real.exp (-2 * π * (n * τ.im + w.im)) := by
    rw [Complex.norm_exp, him]
  rcases le_abs.mp hw with hpos | hneg
  · have hexp : Real.exp (-2 * π * (n * τ.im + w.im)) ≤ Real.exp (-2 * π) := by
      rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
    have hlt : Real.exp (-2 * π) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp (2 * π) := by
        linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
      rw [show (-2 * π : ℝ) = -(2 * π) by ring, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    have htri := norm_sub_norm_le (1 : ℂ) (cexp (2 * π * I * ((n : ℂ) * τ + w)))
    rw [norm_one, hnorm] at htri
    linarith
  · have hge : (2 : ℝ) ≤ Real.exp (-2 * π * (n * τ.im + w.im)) := by
      have h1 : (2 : ℝ) ≤ Real.exp (2 * π) := by
        linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
      have h2 : Real.exp (2 * π) ≤ Real.exp (-2 * π * (n * τ.im + w.im)) := by
        rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
      linarith
    have htri := norm_sub_norm_le (cexp (2 * π * I * ((n : ℂ) * τ + w))) (1 : ℂ)
    rw [norm_sub_rev, norm_one, hnorm] at htri
    linarith

theorem phi1Term_num_norm {eps : ℂ} (heps : ‖eps‖ = 1) (m s : ℝ) (τ z1 z2 t : ℂ) (n : ℤ) :
    ‖cexp (2 * π * I * m * t) * eps ^ n *
        cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) + m * n * (z1 + z2) + s * z1))‖ =
      Real.exp (-2 * π * m * t.im - 2 * π * s * z1.im) *
        Real.exp (-2 * π * m * τ.im * (n : ℝ) ^ 2 +
          (-2 * π * (s * τ.im + m * (z1.im + z2.im))) * n) := by
  rw [norm_mul, norm_mul, norm_zpow, heps, one_zpow, mul_one, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 : (2 * π * I * (m : ℂ) * t).re = -2 * π * m * t.im := by
    rw [show 2 * π * I * (m : ℂ) * t = (((2 * π * m : ℝ) : ℂ) * t) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  have h2 : (2 * π * I * (τ * (m * (n : ℂ) ^ 2 + s * n) + m * n * (z1 + z2) + s * z1)).re =
      -2 * π * (τ.im * (m * (n : ℝ) ^ 2 + s * n) + m * n * (z1.im + z2.im) + s * z1.im) := by
    have hr1 : (τ * (((m * (n : ℝ) ^ 2 + s * n : ℝ) : ℂ))).im =
        (m * (n : ℝ) ^ 2 + s * n) * τ.im := by
      rw [mul_comm, Complex.im_ofReal_mul]
    have hr2 : ((((m * (n : ℝ) : ℝ) : ℂ) * (z1 + z2))).im =
        (m * (n : ℝ)) * (z1.im + z2.im) := by
      rw [Complex.im_ofReal_mul, Complex.add_im]
    have hr3 : ((s : ℂ) * z1).im = s * z1.im := Complex.im_ofReal_mul s z1
    rw [show 2 * π * I * (τ * (m * (n : ℂ) ^ 2 + s * n) + m * n * (z1 + z2) + s * z1) =
        (((2 * π : ℝ) : ℂ) *
          (τ * (((m * (n : ℝ) ^ 2 + s * n : ℝ) : ℂ)) +
            (((m * (n : ℝ) : ℝ) : ℂ) * (z1 + z2)) + (s : ℂ) * z1)) * I by
          push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, Complex.add_im, Complex.add_im, hr1, hr2, hr3]
    ring
  rw [h1, h2]
  ring

private lemma abs_add_ge_one_of_natAbs_gt {z τ : ℂ} (hτ : 0 < τ.im) (C : ℝ)
    (hC : |z.im| + 1 ≤ C) (n : ℤ) (hn : C / τ.im < (n.natAbs : ℝ)) :
    1 ≤ |(n : ℝ) * τ.im + z.im| := by
  have h1 : C < |(n : ℝ)| * τ.im := by
    have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← hnat]
    exact (div_lt_iff₀ hτ).mp hn
  have h2 : |(n : ℝ)| * τ.im - |z.im| ≤ |(n : ℝ) * τ.im + z.im| := by
    have htri := abs_sub_abs_le_abs_add ((n : ℝ) * τ.im) z.im
    rw [abs_mul, abs_of_pos hτ] at htri
    exact htri
  linarith

private lemma tsum_split_Icc (f : ℤ → ℂ) (hf : Summable f) (N : ℕ) :
    (∑' n : ℤ, f n) = (∑ n ∈ Finset.Icc (-N : ℤ) N, f n) +
      ∑' n : ℤ, if n ∈ Finset.Icc (-N : ℤ) N then 0 else f n := by
  let S : Finset ℤ := Finset.Icc (-N : ℤ) N
  let f1 : ℤ → ℂ := fun n ↦ if n ∈ S then f n else 0
  let f2 : ℤ → ℂ := fun n ↦ if n ∈ S then 0 else f n
  have hf1 : Summable f1 := summable_of_ne_finset_zero (s := S) fun n hn ↦ by
    simp only [f1, hn, ↓reduceIte]
  have hf2_eq : f2 = fun n ↦ f n - f1 n := funext fun n ↦ by
    dsimp only [f1, f2]; split_ifs <;> ring
  have hf2 : Summable f2 := hf2_eq ▸ hf.sub hf1
  have hsum_f1 : (∑' n : ℤ, f1 n) = ∑ n ∈ S, f n := by
    rw [tsum_eq_sum (s := S) fun n hn ↦ by simp only [f1, hn, ↓reduceIte]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp only [f1, hn, ↓reduceIte]
  have hadd : (fun n : ℤ ↦ f1 n + f2 n) = f := funext fun n ↦ by
    dsimp only [f1, f2]; split_ifs <;> ring
  rw [← hsum_f1, ← hf1.tsum_add hf2, hadd]

/-- Absolute summability of `‖phi1Term‖` for $m > 0$, $\mathrm{Im}\,\tau > 0$,
$\|\varepsilon\| = 1$. -/
theorem summable_norm_phi1Term {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 t : ℂ) :
    Summable fun n : ℤ ↦ ‖phi1Term eps m s τ z1 z2 t n‖ := by
  let num : ℤ → ℂ := fun n ↦
    cexp (2 * π * I * m * t) * eps ^ n *
      cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) + m * n * (z1 + z2) + s * z1))
  let c₀ : ℝ := Real.exp (-2 * π * m * t.im - 2 * π * s * z1.im)
  let a₀ : ℝ := 2 * π * m * τ.im
  let b₀ : ℝ := -2 * π * (s * τ.im + m * (z1.im + z2.im))
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hnum_eq : (fun n : ℤ ↦ ‖num n‖) =
      fun n : ℤ ↦ c₀ * Real.exp (-a₀ * (n : ℝ) ^ 2 + b₀ * n) := by
    ext n; dsimp only [num, c₀, a₀, b₀]
    rw [phi1Term_num_norm heps m s τ z1 z2 t n]
    congr 2
    ring
  have hnum : Summable fun n : ℤ ↦ ‖num n‖ := by
    rw [hnum_eq]
    exact (summable_exp_neg_quad_lin ha₀ b₀).mul_left c₀
  let N : ℕ := Nat.ceil ((|z1.im| + 1) / τ.im)
  let corr : ℤ → ℝ := fun n ↦ if n.natAbs ≤ N then ‖phi1Term eps m s τ z1 z2 t n‖ else 0
  have hcorr : Summable corr := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-N : ℤ) N) fun n hn ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hn
    have hgt : N < n.natAbs := by omega
    simp [corr, not_le.mpr hgt]
  refine ((hnum.mul_left 2).add hcorr).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  change _ ≤ 2 * ‖num n‖ + corr n
  by_cases hn : n.natAbs ≤ N
  · simp only [corr, hn, ↓reduceIte]
    exact le_add_of_nonneg_left (mul_nonneg zero_le_two (norm_nonneg _))
  · have hN : ((|z1.im| + 1) / τ.im) < (n.natAbs : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (not_le.mp hn))
    have hden := norm_one_sub_cexp_ge_half n (abs_add_ge_one_of_natAbs_gt hτ _ le_rfl n hN)
    have hle : ‖phi1Term eps m s τ z1 z2 t n‖ ≤ 2 * ‖num n‖ := by
      rw [phi1Term_def, norm_div]
      calc
        ‖num n‖ / ‖1 - cexp (2 * π * I * (n * τ + z1))‖
          ≤ ‖num n‖ / (1 / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
        _ = 2 * ‖num n‖ := by ring
    simp only [corr, hn, ↓reduceIte, add_zero]
    exact hle

/-- Summability of `phi1Term` for $m > 0$, $\mathrm{Im}\,\tau > 0$, $\|\varepsilon\| = 1$. -/
theorem summable_phi1Term {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 t : ℂ) :
    Summable fun n : ℤ ↦ phi1Term eps m s τ z1 z2 t n :=
  (summable_norm_phi1Term heps hm s hτ z1 z2 t).of_norm

/-- Summability of `phi1Term eps m s τ (-z2) (-z1) t` (the `phi2` summand). -/
theorem summable_phi2Term {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 t : ℂ) :
    Summable fun n : ℤ ↦ phi1Term eps m s τ (-z2) (-z1) t n :=
  summable_phi1Term heps hm s hτ (-z2) (-z1) t

private lemma differentiableOn_phi1Tail_comp {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m)
    (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) (f g : ℂ → ℂ) {w₀ : ℂ} {δ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball w₀ δ))
    (hg : DifferentiableOn ℂ g (Metric.ball w₀ δ))
    (hfb : ∀ w ∈ Metric.ball w₀ δ, ‖f w - f w₀‖ < 1)
    (hgb : ∀ w ∈ Metric.ball w₀ δ, ‖g w - g w₀‖ < 1)
    (N : ℕ) (hN_ge : (|(f w₀).im| + 2) / τ.im ≤ N) :
    DifferentiableOn ℂ
      (fun w ↦ ∑' n : ℤ, if n ∈ Finset.Icc (-N : ℤ) N then 0
        else phi1Term eps m s τ (f w) (g w) t n)
      (Metric.ball w₀ δ) := by
  let B : ℝ := 2 * Real.exp (-2 * π * m * t.im + 2 * π * |s| * (|(f w₀).im| + 1))
  let C : ℝ := 2 * π * (|s| * τ.im + m * (|(f w₀).im| + 1 + (|(g w₀).im| + 1)))
  let a₀ : ℝ := 2 * π * m * τ.im
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hbound : Summable fun n : ℤ ↦ B * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|) :=
    (summable_exp_neg_quad_abs ha₀ C).mul_left B
  have hfim : ∀ {w : ℂ}, w ∈ Metric.ball w₀ δ → |(f w).im| ≤ |(f w₀).im| + 1 := fun {w} hw ↦ by
    have hsub : |(f w).im - (f w₀).im| ≤ ‖f w - f w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (f w - f w₀)
    have htri := abs_add_le ((f w).im - (f w₀).im) (f w₀).im
    rw [sub_add_cancel] at htri
    linarith [hfb w hw]
  have hgim : ∀ {w : ℂ}, w ∈ Metric.ball w₀ δ → |(g w).im| ≤ |(g w₀).im| + 1 := fun {w} hw ↦ by
    have hsub : |(g w).im - (g w₀).im| ≤ ‖g w - g w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (g w - g w₀)
    have htri := abs_add_le ((g w).im - (g w₀).im) (g w₀).im
    rw [sub_add_cancel] at htri
    linarith [hgb w hw]
  refine Complex.differentiableOn_tsum_of_summable_norm hbound (fun n ↦ ?_)
    Metric.isOpen_ball (fun n w hw ↦ ?_)
  · by_cases hn : n ∈ Finset.Icc (-N : ℤ) N
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      intro w hw
      have hlt : N < n.natAbs := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn; omega
      have hN : (|(f w₀).im| + 2) / τ.im < (n.natAbs : ℝ) :=
        hN_ge.trans_lt (by exact_mod_cast hlt)
      have hden := norm_one_sub_cexp_ge_half n
        (abs_add_ge_one_of_natAbs_gt (z := f w) hτ (|(f w₀).im| + 2) (by linarith [hfim hw]) n hN)
      have hne : 1 - cexp (2 * π * I * (n * τ + f w)) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hden; linarith
      have hfw : DifferentiableAt ℂ f w := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
      have hgw : DifferentiableAt ℂ g w := hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold phi1Term
      fun_prop (disch := exact hne)
  · by_cases hn : n ∈ Finset.Icc (-N : ℤ) N
    · simp only [hn, ↓reduceIte, norm_zero]; positivity
    · simp only [hn, ↓reduceIte]
      have hlt : N < n.natAbs := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn; omega
      have hN : (|(f w₀).im| + 2) / τ.im < (n.natAbs : ℝ) :=
        hN_ge.trans_lt (by exact_mod_cast hlt)
      have hfwim := hfim hw
      have hgwim := hgim hw
      have hden := norm_one_sub_cexp_ge_half n
        (abs_add_ge_one_of_natAbs_gt (z := f w) hτ (|(f w₀).im| + 2) (by linarith) n hN)
      rw [phi1Term_def, norm_div]
      have hnum_norm := phi1Term_num_norm heps m s τ (f w) (g w) t n
      have hle_num : ‖cexp (2 * π * I * m * t) * eps ^ n *
          cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) +
            m * n * (f w + g w) + s * f w))‖ ≤
          (B / 2) * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by
        rw [hnum_norm,
          show B / 2 = Real.exp (-2 * π * m * t.im + 2 * π * |s| * (|(f w₀).im| + 1)) by
            dsimp [B]; ring, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hs_w : -s * (f w).im ≤ |s| * (|(f w₀).im| + 1) := by
          calc
            -s * (f w).im ≤ |-s * (f w).im| := le_abs_self _
            _ = |s| * |(f w).im| := by rw [abs_mul, abs_neg]
            _ ≤ |s| * (|(f w₀).im| + 1) := by gcongr
        have hn_lin : -(s * τ.im + m * ((f w).im + (g w).im)) * (n : ℝ) ≤
            (|s| * τ.im + m * (|(f w₀).im| + 1 + (|(g w₀).im| + 1))) * |(n : ℝ)| := by
          calc
            -(s * τ.im + m * ((f w).im + (g w).im)) * (n : ℝ)
              ≤ |-(s * τ.im + m * ((f w).im + (g w).im)) * (n : ℝ)| := le_abs_self _
            _ = |s * τ.im + m * ((f w).im + (g w).im)| * |(n : ℝ)| := by rw [abs_mul, abs_neg]
            _ ≤ (|s| * τ.im + m * (|(f w).im| + |(g w).im|)) * |(n : ℝ)| := by
                gcongr
                calc
                  |s * τ.im + m * ((f w).im + (g w).im)|
                    ≤ |s * τ.im| + |m * ((f w).im + (g w).im)| := abs_add_le _ _
                  _ = |s| * τ.im + m * |(f w).im + (g w).im| := by
                      rw [abs_mul, abs_of_pos hτ, abs_mul, abs_of_pos hm]
                  _ ≤ |s| * τ.im + m * (|(f w).im| + |(g w).im|) := by
                      gcongr; exact abs_add_le _ _
            _ ≤ (|s| * τ.im + m * (|(f w₀).im| + 1 + (|(g w₀).im| + 1))) * |(n : ℝ)| := by
                gcongr
        have hpi := Real.pi_pos.le
        dsimp only [a₀, C]
        nlinarith [show 0 ≤ 2 * π by linarith]
      calc
        ‖cexp (2 * π * I * m * t) * eps ^ n *
            cexp (2 * π * I * (τ * (m * n ^ 2 + s * n) +
              m * n * (f w + g w) + s * f w))‖ /
            ‖1 - cexp (2 * π * I * (n * τ + f w))‖
          ≤ ((B / 2) * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|)) / (1 / 2) :=
            div_le_div₀ (by positivity) hle_num (by norm_num) hden
        _ = B * Real.exp (-a₀ * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by ring

/-- Holomorphy of `w ↦ phi1 eps m s τ (f w) (g w) t` at `w₀` when `f`, `g` are holomorphic on an
open neighborhood of `w₀` and $f(w_0) \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableAt_phi1_comp {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {w₀ : ℂ}
    (hw₀ : w₀ ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfw : f w₀ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (t : ℂ) :
    DifferentiableAt ℂ (fun w ↦ phi1 eps m s τ (f w) (g w) t) w₀ := by
  have hfc : ContinuousAt f w₀ := hf.continuousOn.continuousAt (hU.mem_nhds hw₀)
  have hgc : ContinuousAt g w₀ := hg.continuousOn.continuousAt (hU.mem_nhds hw₀)
  obtain ⟨δ₀, hδ₀, hU₀⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hw₀)
  obtain ⟨δ₁, hδ₁, hf₁⟩ := Metric.continuousAt_iff.mp hfc 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hg₂⟩ := Metric.continuousAt_iff.mp hgc 1 zero_lt_one
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hsub : ∀ w ∈ Metric.ball w₀ δ, w ∈ U ∧ ‖f w - f w₀‖ < 1 ∧ ‖g w - g w₀‖ < 1 := by
    intro w hw
    have hw_dist : dist w w₀ < δ := Metric.mem_ball.mp hw
    refine ⟨hU₀ (Metric.mem_ball.mpr (hw_dist.trans_le (min_le_left _ _))), ?_, ?_⟩
    · simpa [Complex.dist_eq] using
        hf₁ (hw_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · simpa [Complex.dist_eq] using
        hg₂ (hw_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let N : ℕ := Nat.ceil ((|(f w₀).im| + 2) / τ.im)
  let S : Finset ℤ := Finset.Icc (-N : ℤ) N
  let tail : ℂ → ℂ := fun w ↦ ∑' n : ℤ, if n ∈ S then 0 else phi1Term eps m s τ (f w) (g w) t n
  have hfw₀ : DifferentiableAt ℂ f w₀ := hf.differentiableAt (hU.mem_nhds hw₀)
  have hgw₀ : DifferentiableAt ℂ g w₀ := hg.differentiableAt (hU.mem_nhds hw₀)
  have hfin : DifferentiableAt ℂ (fun w ↦ ∑ n ∈ S, phi1Term eps m s τ (f w) (g w) t n) w₀ := by
    refine DifferentiableAt.fun_sum fun n _ ↦ ?_
    have hden : 1 - cexp (2 * π * I * (n * τ + f w₀)) ≠ 0 :=
      one_sub_cexp_ne_zero_of_notMem_lattice hτ hfw n
    unfold phi1Term
    fun_prop (disch := exact hden)
  have htail_on : DifferentiableOn ℂ tail (Metric.ball w₀ δ) :=
    differentiableOn_phi1Tail_comp heps hm s hτ t f g
      (hf.mono fun w hw ↦ (hsub w hw).1) (hg.mono fun w hw ↦ (hsub w hw).1)
      (fun w hw ↦ (hsub w hw).2.1) (fun w hw ↦ (hsub w hw).2.2) N (Nat.le_ceil _)
  have hsum_eq : (fun w ↦ phi1 eps m s τ (f w) (g w) t) =
      fun w ↦ (∑ n ∈ S, phi1Term eps m s τ (f w) (g w) t n) + tail w := by
    ext w
    exact tsum_split_Icc _ (summable_phi1Term heps hm s hτ (f w) (g w) t) N
  rw [hsum_eq]
  exact hfin.add (htail_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))

/-- Holomorphy of `z1 ↦ phi1 eps m s τ z1 z2 t` on
$\mathbb{C} \setminus (\mathbb{Z}\tau + \mathbb{Z})$. -/
theorem differentiableAt_phi1_z1 {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) {z1 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z2 t : ℂ) :
    DifferentiableAt ℂ (fun w ↦ phi1 eps m s τ w z2 t) z1 :=
  differentiableAt_phi1_comp heps hm s hτ isOpen_univ (Set.mem_univ z1)
    differentiable_id.differentiableOn (differentiable_const z2).differentiableOn hz1 t

/-- Holomorphy of `z2 ↦ phi1 eps m s τ z1 z2 t` on all of $\mathbb{C}$ when
$z_1 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableAt_phi1_z2 {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) {z1 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z2 t : ℂ) :
    DifferentiableAt ℂ (fun w ↦ phi1 eps m s τ z1 w t) z2 :=
  differentiableAt_phi1_comp heps hm s hτ isOpen_univ (Set.mem_univ z2)
    (differentiable_const z1).differentiableOn differentiable_id.differentiableOn hz1 t

/-- Holomorphy of `z1 ↦ phiAst eps m s τ z1 z2 t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableAt_phiAst_z1 {eps : ℂ} (heps : ‖eps‖ = 1) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) {z1 z2 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (t : ℂ) :
    DifferentiableAt ℂ (fun w ↦ phiAst eps m s τ w z2 t) z1 := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have h1 := differentiableAt_phi1_z1 heps hm s hτ hz1 z2 t
  have h2 := (differentiableAt_phi1_z2 heps hm s hτ hz2' (-z1) t).comp z1
    (differentiable_neg z1)
  have heq : (fun w ↦ phiAst eps m s τ w z2 t) =
      fun w ↦ phi1 eps m s τ w z2 t + phi1 eps m s τ (-z2) (-w) t := by
    ext w; rw [phiAst_def, phi2_def]
  rw [heq]
  exact h1.fun_add h2

end Papers.arxiv_2210_02280
