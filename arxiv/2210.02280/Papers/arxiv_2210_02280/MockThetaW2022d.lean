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

public import Papers.arxiv_2210_02280.MockThetaPhi

/-!
# Double-Series Identities (3.1a)--(3.1b) of `W2022d` and Eq. (3.2)

This module proves the two `\cite{W2022d}` identities (3.1a) and (3.1b) at $z_1 = z_2$ directly
from uniform denominator bounds and absolutely convergent 2D `Equiv` reindexings (`w2022d_3_1a`,
`w2022d_3_1b`), together with equation (3.2) (`\label{m1:eqn:2022-917e}`,
`phiAst_sum_eq_phi1_half_sum`) of Minoru Wakimoto, *Mock theta functions and indefinite modular
forms II* (`arXiv:2210.02280v1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 3,
lines 499--570.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Uniform denominator bounds and product summability helpers -/

private lemma exists_pos_le_norm_one_sub_cexp {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, c ≤ ‖1 - cexp (2 * π * I * (n * τ + z))‖ := by
  let N : ℕ := Nat.ceil ((|z.im| + 1) / τ.im)
  let S : Finset ℤ := Finset.Icc (-N : ℤ) N
  have hSne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let c0 : ℝ := S.inf' hSne fun n ↦ ‖1 - cexp (2 * π * I * (n * τ + z))‖
  have hc0 : 0 < c0 := (Finset.lt_inf'_iff hSne).mpr fun n _ ↦
    norm_pos_iff.mpr (one_sub_cexp_ne_zero_of_notMem_lattice hτ hz n)
  refine ⟨min (1 / 2) c0, lt_min (by norm_num) hc0, fun n ↦ ?_⟩
  by_cases hn : n ∈ S
  · exact (min_le_right _ _).trans (Finset.inf'_le _ hn)
  · have hlt : N < n.natAbs := by
      simp only [S, Finset.mem_Icc, not_and, not_le] at hn
      omega
    have hN : (|z.im| + 1) / τ.im < (n.natAbs : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hlt)
    have h1 : |z.im| + 1 < |(n : ℝ)| * τ.im := by
      have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hnat]
      exact (div_lt_iff₀ hτ).mp hN
    have h2 : |(n : ℝ)| * τ.im - |z.im| ≤ |(n : ℝ) * τ.im + z.im| := by
      have htri := abs_sub_abs_le_abs_add ((n : ℝ) * τ.im) z.im
      rwa [abs_mul, abs_of_pos hτ] at htri
    exact (min_le_left _ _).trans (norm_one_sub_cexp_ge_half n (by linarith))

private lemma summable_prod_mul_of_nonneg {f g : ℤ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable fun p : ℤ × ℤ ↦ f p.1 * g p.2 := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)).mpr
    ⟨fun x ↦ hg.mul_left (f x), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' y : ℤ, g y)

private lemma cexp_two_pi_I_mul_im_re (w : ℂ) : (2 * π * I * w).re = -2 * π * w.im := by
  rw [show 2 * π * I * w = (((2 * π : ℝ) : ℂ) * w) * I by push_cast; ring,
    Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

private lemma summable_norm_cexp_prod_quad {a1 a2 : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2)
    (b1 b2 : ℝ) (C : ℝ) (f : ℤ × ℤ → ℂ)
    (hf : ∀ p : ℤ × ℤ, ‖f p‖ ≤ C * Real.exp (-a1 * (p.1 : ℝ) ^ 2 + b1 * p.1) *
      Real.exp (-a2 * (p.2 : ℝ) ^ 2 + b2 * p.2)) :
    Summable (fun p : ℤ × ℤ ↦ ‖f p‖) := by
  have h1 := summable_exp_neg_quad_lin ha1 b1
  have h2 := summable_exp_neg_quad_lin ha2 b2
  have hp : Summable fun p : ℤ × ℤ ↦
      Real.exp (-a1 * (p.1 : ℝ) ^ 2 + b1 * p.1) *
        Real.exp (-a2 * (p.2 : ℝ) ^ 2 + b2 * p.2) :=
    summable_prod_mul_of_nonneg (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) h1 h2
  refine (hp.mul_left (max C 0)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  calc
    ‖f p‖ ≤ C * Real.exp (-a1 * (p.1 : ℝ) ^ 2 + b1 * p.1) *
        Real.exp (-a2 * (p.2 : ℝ) ^ 2 + b2 * p.2) := hf p
    _ ≤ max C 0 * (Real.exp (-a1 * (p.1 : ℝ) ^ 2 + b1 * p.1) *
        Real.exp (-a2 * (p.2 : ℝ) ^ 2 + b2 * p.2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)

/-! ### Identities (3.1a), (3.1b) of `W2022d` and Eq. (3.2) -/

private noncomputable def lhs31aTerm (m : ℝ) (τ z1 z3 : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ p.1 * cexp (2 * π * I * τ * ((m + 1 / 2) * p.1 ^ 2 + 1 / 2 * p.1)) *
    cexp (-2 * π * I * p.1 * m * (z1 - z3)) *
    phi1Term 1 m 0 τ z1 (-z3 - 2 * p.1 * τ) 0 p.2

private noncomputable def rhs31aTerm (m : ℝ) (τ z1 z3 : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (-π * I * z1) * ((-1 : ℂ) ^ p.1 *
    cexp (2 * π * I * τ * ((m + 1 / 2) * p.1 ^ 2 - 1 / 2 * p.1)) *
    cexp (2 * π * I * p.1 * m * (z1 - z3)) *
    phi1Term (-1) (1 / 2) (1 / 2) τ z1 (-z1 - 2 * p.1 * τ) 0 p.2)

private lemma lhs31a_diag_eq_rhs31a_diag (m : ℝ) (τ z1 z3 : ℂ) (j k : ℤ) :
    lhs31aTerm m τ z1 z3 (j, j + k) = rhs31aTerm m τ z1 z3 (k, j + k) := by
  simp only [lhs31aTerm, rhs31aTerm, phi1Term_def, one_zpow, one_mul, mul_zero,
    Complex.exp_zero, Complex.ofReal_zero, zero_mul, add_zero]
  have hpow : (-1 : ℂ) ^ j = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (j + k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_left_comm, ← mul_zpow,
      show (-1 : ℂ) * (-1) = 1 by ring, one_zpow, mul_one]
  have hnum : cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
      cexp (-2 * π * I * j * m * (z1 - z3)) *
      cexp (2 * π * I * (τ * (m * (j + k : ℤ) ^ 2) +
        m * (j + k : ℤ) * (z1 + (-z3 - 2 * j * τ)))) =
      cexp (-π * I * z1) * (cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 - 1 / 2 * k)) *
        cexp (2 * π * I * k * m * (z1 - z3)) *
        cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * (j + k : ℤ) ^ 2 + (1 / 2 : ℝ) * (j + k : ℤ)) +
          (1 / 2 : ℝ) * (j + k : ℤ) * (z1 + (-z1 - 2 * k * τ)) + (1 / 2 : ℝ) * z1))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow]
  calc
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ (j + k) *
        cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) *
        (cexp (2 * π * I * (τ * (m * (j + k : ℤ) ^ 2) +
            m * (j + k : ℤ) * (z1 + (-z3 - 2 * j * τ)))) /
          (1 - cexp (2 * π * I * ((j + k : ℤ) * τ + z1))))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (j + k)) *
          (cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
            cexp (-2 * π * I * j * m * (z1 - z3)) *
            cexp (2 * π * I * (τ * (m * (j + k : ℤ) ^ 2) +
              m * (j + k : ℤ) * (z1 + (-z3 - 2 * j * τ))))) /
          (1 - cexp (2 * π * I * ((j + k : ℤ) * τ + z1))) := by ring
    _ = _ := by rw [hnum]; push_cast; ring

private lemma summable_lhs31a_diag {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z3 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    Summable fun p : ℤ × ℤ ↦ lhs31aTerm m τ z1 z3 (p.1, p.1 + p.2) := by
  obtain ⟨c, hc, hden⟩ := exists_pos_le_norm_one_sub_cexp hτ hz1
  refine Summable.of_norm ?_
  refine summable_norm_cexp_prod_quad (a1 := π * τ.im) (a2 := 2 * π * m * τ.im)
    (by positivity) (by positivity) (-π * τ.im) (-2 * π * m * (z1.im - z3.im)) c⁻¹ _ fun p ↦ ?_
  have hexp : lhs31aTerm m τ z1 z3 (p.1, p.1 + p.2) =
      (-1 : ℂ) ^ p.1 * cexp (2 * π * I * (τ * (1 / 2 * p.1 ^ 2 + 1 / 2 * p.1) +
        τ * (m * p.2 ^ 2) + m * p.2 * (z1 - z3))) /
        (1 - cexp (2 * π * I * ((p.1 + p.2 : ℤ) * τ + z1))) := by
    simp only [lhs31aTerm, phi1Term_def, one_zpow, one_mul, mul_zero, Complex.exp_zero,
      Complex.ofReal_zero, zero_mul, add_zero]
    rw [mul_div_assoc']
    congr 1
    rw [mul_assoc ((-1 : ℂ) ^ p.1), mul_assoc ((-1 : ℂ) ^ p.1), ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
    cexp_two_pi_I_mul_im_re]
  have him : (τ * (1 / 2 * (p.1 : ℂ) ^ 2 + 1 / 2 * p.1) + τ * (m * p.2 ^ 2) +
      m * p.2 * (z1 - z3)).im =
      (1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1) * τ.im + m * (p.2 : ℝ) ^ 2 * τ.im +
        m * p.2 * (z1.im - z3.im) := by
    have h1 : (τ * (((1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1 : ℝ) : ℂ))).im =
        (1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1) * τ.im := by
      rw [mul_comm, Complex.im_ofReal_mul]
    have h2 : (τ * (((m * (p.2 : ℝ) ^ 2 : ℝ) : ℂ))).im = (m * (p.2 : ℝ) ^ 2) * τ.im := by
      rw [mul_comm, Complex.im_ofReal_mul]
    have h3 : (((m * (p.2 : ℝ) : ℝ) : ℂ) * (z1 - z3)).im = m * p.2 * (z1.im - z3.im) := by
      rw [Complex.im_ofReal_mul, Complex.sub_im]
    push_cast at h1 h2 h3
    rw [Complex.add_im, Complex.add_im, h1, h2, h3]
  rw [him, show -2 * π * ((1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1) * τ.im +
      m * (p.2 : ℝ) ^ 2 * τ.im + m * p.2 * (z1.im - z3.im)) =
      (-(π * τ.im) * (p.1 : ℝ) ^ 2 + (-π * τ.im) * p.1) +
        (-(2 * π * m * τ.im) * (p.2 : ℝ) ^ 2 + (-2 * π * m * (z1.im - z3.im)) * p.2) by ring,
    Real.exp_add, div_eq_mul_inv]
  calc
    Real.exp (-(π * τ.im) * (p.1 : ℝ) ^ 2 + (-π * τ.im) * p.1) *
        Real.exp (-(2 * π * m * τ.im) * (p.2 : ℝ) ^ 2 + (-2 * π * m * (z1.im - z3.im)) * p.2) *
        ‖1 - cexp (2 * π * I * ((p.1 + p.2 : ℤ) * τ + z1))‖⁻¹
      ≤ Real.exp (-(π * τ.im) * (p.1 : ℝ) ^ 2 + (-π * τ.im) * p.1) *
          Real.exp (-(2 * π * m * τ.im) * (p.2 : ℝ) ^ 2 +
            (-2 * π * m * (z1.im - z3.im)) * p.2) * c⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ hc (hden (p.1 + p.2))
    _ = _ := by ring

private lemma summable_outer_31a_lhs {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z3 : ℂ) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) * phi1 1 m 0 τ z1 (-z3 - 2 * j * τ) 0 := by
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.2 - p.1),
      fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hs_lhs : Summable (lhs31aTerm m τ z1 z3) :=
    e1.summable_iff.mp (summable_lhs31a_diag hm hτ hz1)
  refine hs_lhs.prod.congr fun j ↦ ?_
  rw [phi1_def, ← tsum_mul_left]
  rfl

/-- **Identity (3.1a) of `\cite{W2022d}`** at $z_1 = z_2$ (used in Section 3, eq. (3.2)):
$$\sum_{j \in \mathbb{Z}} (-1)^j q^{(m+\frac12)j^2+\frac12 j} e^{-2\pi ijm(z_1-z_3)}
\Phi_1^{[m,0]}(\tau, z_1, -z_3-2j\tau, 0) =
e^{-\pi i z_1} \sum_{k \in \mathbb{Z}} (-1)^k q^{(m+\frac12)k^2-\frac12 k} e^{2\pi ikm(z_1-z_3)}
\Phi_1^{(-)[1/2,1/2]}(\tau, z_1, -z_1-2k\tau, 0).$$ -/
theorem w2022d_3_1a {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z3 : ℂ) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) * phi1 1 m 0 τ z1 (-z3 - 2 * j * τ) 0) =
      cexp (-π * I * z1) *
        ∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 - 1 / 2 * k)) *
          cexp (2 * π * I * k * m * (z1 - z3)) *
          phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 - 2 * k * τ) 0 := by
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.2 - p.1),
      fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  let e2 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.2, p.1 + p.2), fun p ↦ (p.2 - p.1, p.1),
      fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hs_diag : Summable fun p : ℤ × ℤ ↦ lhs31aTerm m τ z1 z3 (e1 p) :=
    summable_lhs31a_diag hm hτ hz1
  have hs_lhs : Summable (lhs31aTerm m τ z1 z3) := e1.summable_iff.mp hs_diag
  have hs_rhs_diag : Summable fun p : ℤ × ℤ ↦ rhs31aTerm m τ z1 z3 (e2 p) :=
    hs_diag.congr fun p ↦ lhs31a_diag_eq_rhs31a_diag m τ z1 z3 p.1 p.2
  have hs_rhs : Summable (rhs31aTerm m τ z1 z3) := e2.summable_iff.mp hs_rhs_diag
  have hL : (∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) * phi1 1 m 0 τ z1 (-z3 - 2 * j * τ) 0) =
      ∑' p : ℤ × ℤ, lhs31aTerm m τ z1 z3 (e1 p) := by
    rw [e1.tsum_eq, hs_lhs.tsum_prod]
    refine tsum_congr fun j ↦ ?_
    rw [phi1_def, ← tsum_mul_left]
    rfl
  have hR : cexp (-π * I * z1) *
        (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 - 1 / 2 * k)) *
          cexp (2 * π * I * k * m * (z1 - z3)) *
          phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 - 2 * k * τ) 0) =
      ∑' p : ℤ × ℤ, rhs31aTerm m τ z1 z3 (e2 p) := by
    rw [e2.tsum_eq, hs_rhs.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [phi1_def, ← tsum_mul_left, ← tsum_mul_left]
    rfl
  rw [hL, hR]
  exact tsum_congr fun p ↦ lhs31a_diag_eq_rhs31a_diag m τ z1 z3 p.1 p.2

private noncomputable def lhs31bTerm (m : ℝ) (τ z1 z3 : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ p.1 * cexp (2 * π * I * τ * ((m + 1 / 2) * p.1 ^ 2 + 1 / 2 * p.1)) *
    cexp (-2 * π * I * p.1 * m * (z1 - z3)) *
    phi1Term 1 m 0 τ (z3 + 2 * p.1 * τ) (-z1) 0 p.2

private noncomputable def rhs31bTerm (m : ℝ) (τ z1 z3 : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (-π * I * z3) * ((-1 : ℂ) ^ p.1 *
    cexp (2 * π * I * τ * ((m + 1 / 2) * p.1 ^ 2 - 1 / 2 * p.1)) *
    cexp (-2 * π * I * p.1 * m * (z1 - z3)) *
    phi1Term (-1) (1 / 2) (1 / 2) τ z3 (-z3 - 2 * p.1 * τ) 0 p.2)

private lemma lhs31b_diag_eq_rhs31b_diag (m : ℝ) (τ z1 z3 : ℂ) (j k : ℤ) :
    lhs31bTerm m τ z1 z3 (j, k - j) = rhs31bTerm m τ z1 z3 (k, k + j) := by
  simp only [lhs31bTerm, rhs31bTerm, phi1Term_def, one_zpow, one_mul, mul_zero,
    Complex.exp_zero, Complex.ofReal_zero, zero_mul, add_zero]
  have hpow : (-1 : ℂ) ^ j = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + j) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← mul_assoc, ← mul_zpow,
      show (-1 : ℂ) * (-1) = 1 by ring, one_zpow, one_mul]
  have hden : cexp (2 * π * I * ((k - j : ℤ) * τ + (z3 + 2 * j * τ))) =
      cexp (2 * π * I * ((k + j : ℤ) * τ + z3)) := by
    congr 2; push_cast; ring
  have hnum : cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
      cexp (-2 * π * I * j * m * (z1 - z3)) *
      cexp (2 * π * I * (τ * (m * (k - j : ℤ) ^ 2) +
        m * (k - j : ℤ) * ((z3 + 2 * j * τ) + -z1))) =
      cexp (-π * I * z3) * (cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 - 1 / 2 * k)) *
        cexp (-2 * π * I * k * m * (z1 - z3)) *
        cexp (2 * π * I * (τ * ((1 / 2 : ℝ) * (k + j : ℤ) ^ 2 + (1 / 2 : ℝ) * (k + j : ℤ)) +
          (1 / 2 : ℝ) * (k + j : ℤ) * (z3 + (-z3 - 2 * k * τ)) + (1 / 2 : ℝ) * z3))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow, hden]
  calc
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + j) *
        cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) *
        (cexp (2 * π * I * (τ * (m * (k - j : ℤ) ^ 2) +
            m * (k - j : ℤ) * ((z3 + 2 * j * τ) + -z1))) /
          (1 - cexp (2 * π * I * ((k + j : ℤ) * τ + z3))))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + j)) *
          (cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
            cexp (-2 * π * I * j * m * (z1 - z3)) *
            cexp (2 * π * I * (τ * (m * (k - j : ℤ) ^ 2) +
              m * (k - j : ℤ) * ((z3 + 2 * j * τ) + -z1)))) /
          (1 - cexp (2 * π * I * ((k + j : ℤ) * τ + z3))) := by ring
    _ = _ := by rw [hnum]; push_cast; ring

private lemma summable_lhs31b_diag {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z3 : ℂ} (hz3 : z3 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (z1 : ℂ) :
    Summable fun p : ℤ × ℤ ↦ lhs31bTerm m τ z1 z3 (p.1, p.2 - p.1) := by
  obtain ⟨c, hc, hden⟩ := exists_pos_le_norm_one_sub_cexp hτ hz3
  refine Summable.of_norm ?_
  refine summable_norm_cexp_prod_quad (a1 := π * τ.im) (a2 := 2 * π * m * τ.im)
    (by positivity) (by positivity) (-π * τ.im) (2 * π * m * (z1.im - z3.im)) c⁻¹ _ fun p ↦ ?_
  have hexp : lhs31bTerm m τ z1 z3 (p.1, p.2 - p.1) =
      (-1 : ℂ) ^ p.1 * cexp (2 * π * I * (τ * (1 / 2 * p.1 ^ 2 + 1 / 2 * p.1) +
        τ * (m * p.2 ^ 2) - m * p.2 * (z1 - z3))) /
        (1 - cexp (2 * π * I * ((p.2 + p.1 : ℤ) * τ + z3))) := by
    simp only [lhs31bTerm, phi1Term_def, one_zpow, one_mul, mul_zero, Complex.exp_zero,
      Complex.ofReal_zero, zero_mul, add_zero]
    have hden_eq : cexp (2 * π * I * ((p.2 - p.1 : ℤ) * τ + (z3 + 2 * p.1 * τ))) =
        cexp (2 * π * I * ((p.2 + p.1 : ℤ) * τ + z3)) := by
      congr 2; push_cast; ring
    rw [hden_eq, mul_div_assoc']
    congr 1
    rw [mul_assoc ((-1 : ℂ) ^ p.1), mul_assoc ((-1 : ℂ) ^ p.1), ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
    cexp_two_pi_I_mul_im_re]
  have him : (τ * (1 / 2 * (p.1 : ℂ) ^ 2 + 1 / 2 * p.1) + τ * (m * p.2 ^ 2) -
      m * p.2 * (z1 - z3)).im =
      (1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1) * τ.im + m * (p.2 : ℝ) ^ 2 * τ.im -
        m * p.2 * (z1.im - z3.im) := by
    have h1 : (τ * (((1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1 : ℝ) : ℂ))).im =
        (1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1) * τ.im := by
      rw [mul_comm, Complex.im_ofReal_mul]
    have h2 : (τ * (((m * (p.2 : ℝ) ^ 2 : ℝ) : ℂ))).im = (m * (p.2 : ℝ) ^ 2) * τ.im := by
      rw [mul_comm, Complex.im_ofReal_mul]
    have h3 : (((m * (p.2 : ℝ) : ℝ) : ℂ) * (z1 - z3)).im = m * p.2 * (z1.im - z3.im) := by
      rw [Complex.im_ofReal_mul, Complex.sub_im]
    push_cast at h1 h2 h3
    rw [Complex.sub_im, Complex.add_im, h1, h2, h3]
  rw [him, show -2 * π * ((1 / 2 * (p.1 : ℝ) ^ 2 + 1 / 2 * p.1) * τ.im +
      m * (p.2 : ℝ) ^ 2 * τ.im - m * p.2 * (z1.im - z3.im)) =
      (-(π * τ.im) * (p.1 : ℝ) ^ 2 + (-π * τ.im) * p.1) +
        (-(2 * π * m * τ.im) * (p.2 : ℝ) ^ 2 + (2 * π * m * (z1.im - z3.im)) * p.2) by ring,
    Real.exp_add, div_eq_mul_inv]
  calc
    Real.exp (-(π * τ.im) * (p.1 : ℝ) ^ 2 + (-π * τ.im) * p.1) *
        Real.exp (-(2 * π * m * τ.im) * (p.2 : ℝ) ^ 2 + (2 * π * m * (z1.im - z3.im)) * p.2) *
        ‖1 - cexp (2 * π * I * ((p.2 + p.1 : ℤ) * τ + z3))‖⁻¹
      ≤ Real.exp (-(π * τ.im) * (p.1 : ℝ) ^ 2 + (-π * τ.im) * p.1) *
          Real.exp (-(2 * π * m * τ.im) * (p.2 : ℝ) ^ 2 +
            (2 * π * m * (z1.im - z3.im)) * p.2) * c⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ hc (hden (p.2 + p.1))
    _ = _ := by ring

private lemma summable_outer_31b_lhs {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z1 : ℂ) {z3 : ℂ} (hz3 : z3 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) * phi2 1 m 0 τ z1 (-z3 - 2 * j * τ) 0 := by
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1, p.2 - p.1), fun p ↦ (p.1, p.1 + p.2),
      fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hs_lhs : Summable (lhs31bTerm m τ z1 z3) :=
    e1.summable_iff.mp (summable_lhs31b_diag hm hτ hz3 z1)
  refine hs_lhs.prod.congr fun j ↦ ?_
  rw [phi2_def, phi1_def, ← tsum_mul_left]
  simp only [lhs31bTerm]
  rw [show -(-z3 - 2 * (j : ℂ) * τ) = z3 + 2 * j * τ by ring]

/-- **Identity (3.1b) of `\cite{W2022d}`** at $z_1 = z_2$ (used in Section 3, eq. (3.2)):
$$\sum_{j \in \mathbb{Z}} (-1)^j q^{(m+\frac12)j^2+\frac12 j} e^{-2\pi ijm(z_1-z_3)}
\Phi_2^{[m,0]}(\tau, z_1, -z_3-2j\tau, 0) =
e^{-\pi i z_3} \sum_{k \in \mathbb{Z}} (-1)^k q^{(m+\frac12)k^2-\frac12 k} e^{-2\pi ikm(z_1-z_3)}
\Phi_1^{(-)[1/2,1/2]}(\tau, z_3, -z_3-2k\tau, 0).$$ -/
theorem w2022d_3_1b {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z1 : ℂ)
    {z3 : ℂ} (hz3 : z3 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) * phi2 1 m 0 τ z1 (-z3 - 2 * j * τ) 0) =
      cexp (-π * I * z3) *
        ∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 - 1 / 2 * k)) *
          cexp (-2 * π * I * k * m * (z1 - z3)) *
          phi1 (-1) (1 / 2) (1 / 2) τ z3 (-z3 - 2 * k * τ) 0 := by
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1, p.2 - p.1), fun p ↦ (p.1, p.1 + p.2),
      fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  let e2 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.2, p.2 + p.1), fun p ↦ (p.2 - p.1, p.1),
      fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  have hs_diag : Summable fun p : ℤ × ℤ ↦ lhs31bTerm m τ z1 z3 (e1 p) :=
    summable_lhs31b_diag hm hτ hz3 z1
  have hs_lhs : Summable (lhs31bTerm m τ z1 z3) := e1.summable_iff.mp hs_diag
  have hs_rhs_diag : Summable fun p : ℤ × ℤ ↦ rhs31bTerm m τ z1 z3 (e2 p) :=
    hs_diag.congr fun p ↦ lhs31b_diag_eq_rhs31b_diag m τ z1 z3 p.1 p.2
  have hs_rhs : Summable (rhs31bTerm m τ z1 z3) := e2.summable_iff.mp hs_rhs_diag
  have hL : (∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 + 1 / 2 * j)) *
        cexp (-2 * π * I * j * m * (z1 - z3)) * phi2 1 m 0 τ z1 (-z3 - 2 * j * τ) 0) =
      ∑' p : ℤ × ℤ, lhs31bTerm m τ z1 z3 (e1 p) := by
    rw [e1.tsum_eq, hs_lhs.tsum_prod]
    refine tsum_congr fun j ↦ ?_
    rw [phi2_def, phi1_def, ← tsum_mul_left]
    simp only [lhs31bTerm]
    rw [show -(-z3 - 2 * (j : ℂ) * τ) = z3 + 2 * j * τ by ring]
  have hR : cexp (-π * I * z3) *
        (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 - 1 / 2 * k)) *
          cexp (-2 * π * I * k * m * (z1 - z3)) *
          phi1 (-1) (1 / 2) (1 / 2) τ z3 (-z3 - 2 * k * τ) 0) =
      ∑' p : ℤ × ℤ, rhs31bTerm m τ z1 z3 (e2 p) := by
    rw [e2.tsum_eq, hs_rhs.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [phi1_def, ← tsum_mul_left, ← tsum_mul_left]
    rfl
  rw [hL, hR]
  exact tsum_congr fun p ↦ lhs31b_diag_eq_rhs31b_diag m τ z1 z3 p.1 p.2

/-- Outer summability of the LHS series in equation (3.2). -/
theorem summable_eq_3_2_lhs {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
        cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0 := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have hsum := (summable_outer_31a_lhs hm hτ hz1 (-z2)).add
    (summable_outer_31b_lhs hm hτ z1 hz2')
  have hneg := (Equiv.neg ℤ).summable_iff.mpr hsum
  refine hneg.congr fun j ↦ ?_
  simp only [Function.comp_def, Equiv.neg_apply]
  have hpow : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  push_cast
  rw [hpow, phiAst_def]
  have he1 : 2 * π * I * τ * ((m + 1 / 2) * (-j : ℂ) ^ 2 + 1 / 2 * (-j : ℂ)) =
      2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j) := by ring
  have he2 : -2 * π * I * (-j : ℂ) * m * (z1 - -z2) = 2 * π * I * j * m * (z1 + z2) := by ring
  have he3 : -(-z2) - 2 * (-j : ℂ) * τ = z2 + 2 * j * τ := by ring
  rw [he1, he2, he3]
  ring

/-- **Equation (3.2)**: for $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$$\sum_{j \in \mathbb{Z}} (-1)^j q^{(m+\frac12)j^2-\frac12 j} e^{2\pi ijm(z_1+z_2)}
\Phi^{[m,0]\,\ast}(\tau, z_1, z_2+2j\tau, 0) =$$
$$e^{-\pi i z_1}\sum_{k \in \mathbb{Z}} (-1)^k q^{(m+\frac12)k^2+\frac12 k}
e^{-2\pi ikm(z_1+z_2)}\Phi_1^{(-)[1/2,1/2]}(\tau, z_1, -z_1+2k\tau, 0)$$
$$+ e^{\pi i z_2}\sum_{k \in \mathbb{Z}} (-1)^k q^{(m+\frac12)k^2+\frac12 k}
e^{2\pi ikm(z_1+z_2)}\Phi_1^{(-)[1/2,1/2]}(\tau, -z_2, z_2+2k\tau, 0).$$ -/
theorem phiAst_sum_eq_phi1_half_sum {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
        cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0) =
      cexp (-π * I * z1) *
          (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
            cexp (-2 * π * I * k * m * (z1 + z2)) *
            phi1 (-1) (1 / 2) (1 / 2) τ z1 (-z1 + 2 * k * τ) 0) +
        cexp (π * I * z2) *
          (∑' k : ℤ, (-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k)) *
            cexp (2 * π * I * k * m * (z1 + z2)) *
            phi1 (-1) (1 / 2) (1 / 2) τ (-z2) (z2 + 2 * k * τ) 0) := by
  have hz2' : -z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    fun h ↦ hz2 (by simpa using neg_mem h)
  have ha := w2022d_3_1a hm hτ hz1 (-z2)
  have hb := w2022d_3_1b hm hτ z1 hz2'
  have hsa := summable_outer_31a_lhs hm hτ hz1 (-z2)
  have hsb := summable_outer_31b_lhs hm hτ z1 hz2'
  have hsum := congrArg₂ (· + ·) ha hb
  rw [← hsa.tsum_add hsb] at hsum
  have reindex_neg {f : ℤ → ℂ} : (∑' n : ℤ, f n) = ∑' n : ℤ, f (-n) :=
    ((Equiv.neg ℤ).tsum_eq f).symm
  rw [reindex_neg] at hsum
  have hpow : ∀ n : ℤ, (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := fun n ↦ by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hL : (∑' j : ℤ, ((-1 : ℂ) ^ (-j) *
        cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 + 1 / 2 * (-j : ℤ))) *
        cexp (-2 * π * I * (-j : ℤ) * m * (z1 - -z2)) *
        phi1 1 m 0 τ z1 (- -z2 - 2 * (-j : ℤ) * τ) 0 +
        (-1 : ℂ) ^ (-j) *
          cexp (2 * π * I * τ * ((m + 1 / 2) * (-j : ℤ) ^ 2 + 1 / 2 * (-j : ℤ))) *
          cexp (-2 * π * I * (-j : ℤ) * m * (z1 - -z2)) *
          phi2 1 m 0 τ z1 (- -z2 - 2 * (-j : ℤ) * τ) 0)) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j)) *
        cexp (2 * π * I * j * m * (z1 + z2)) * phiAst 1 m 0 τ z1 (z2 + 2 * j * τ) 0 := by
    refine tsum_congr fun j ↦ ?_
    push_cast
    rw [hpow j, phiAst_def]
    have he1 : 2 * π * I * τ * ((m + 1 / 2) * (-j : ℂ) ^ 2 + 1 / 2 * (-j : ℂ)) =
        2 * π * I * τ * ((m + 1 / 2) * j ^ 2 - 1 / 2 * j) := by ring
    have he2 : -2 * π * I * (-j : ℂ) * m * (z1 - -z2) = 2 * π * I * j * m * (z1 + z2) := by ring
    have he3 : -(-z2) - 2 * (-j : ℂ) * τ = z2 + 2 * j * τ := by ring
    rw [he1, he2, he3]
    ring
  rw [hL] at hsum
  rw [hsum]
  congr 1
  · rw [reindex_neg]
    congr 1
    refine tsum_congr fun k ↦ ?_
    push_cast
    rw [hpow k]
    have he1 : 2 * π * I * τ * ((m + 1 / 2) * (-k : ℂ) ^ 2 - 1 / 2 * (-k : ℂ)) =
        2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k) := by ring
    have he2 : 2 * π * I * (-k : ℂ) * m * (z1 - -z2) = -2 * π * I * k * m * (z1 + z2) := by ring
    have he3 : -z1 - 2 * (-k : ℂ) * τ = -z1 + 2 * k * τ := by ring
    rw [he1, he2, he3]
  · rw [reindex_neg, show -π * I * -z2 = π * I * z2 by ring]
    congr 1
    refine tsum_congr fun k ↦ ?_
    push_cast
    rw [hpow k]
    have he1 : 2 * π * I * τ * ((m + 1 / 2) * (-k : ℂ) ^ 2 - 1 / 2 * (-k : ℂ)) =
        2 * π * I * τ * ((m + 1 / 2) * k ^ 2 + 1 / 2 * k) := by ring
    have he2 : -2 * π * I * (-k : ℂ) * m * (z1 - -z2) = 2 * π * I * k * m * (z1 + z2) := by ring
    have he3 : -(-z2) - 2 * (-k : ℂ) * τ = z2 + 2 * k * τ := by ring
    rw [he1, he2, he3]

end Papers.arxiv_2210_02280
